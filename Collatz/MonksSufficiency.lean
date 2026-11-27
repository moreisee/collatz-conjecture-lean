module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert
public import Collatz.UniversalBasin
public import Collatz.TaoDivergence
public import Collatz.TwoAdic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monks (2006) Arithmetic-Progression Sufficiency, Sparse Odd Sufficient Sets, and Sharp `X^{0.852}` AP Zero-One Dichotomies

This module establishes four unconditional results in pure finite arithmetic and `2`-adic
dynamics, built cleanly on top of the audited Collatz library using purely finite `Finset`
sums and strictly standard Lean foundations `{propext, Classical.choice, Quot.sound}`:

1. **Exact `2^k`-Divisibility Characterization of `compIter k`**:
   - `monksWordConst` and `compConst_eq_monksWordConst`: expresses `compConst k n` directly from the
     strictly increasing positions `d_0 < ... < d_{s-1} < k` of odd steps in `compParityVec k n`.
   - `compIter_eq_of_two_pow_mul_eq`: any `x, y : ℕ` satisfying `2^k * y = 3^s * x + monksWordConst s d`
     obeys `compIter k x = y`.
2. **Constructive Pure-`ℕ` Proof of Monks (2006) for EVERY Arithmetic Progression `A + B ℕ`**
   (`A ≥ 0`, `B ≥ 1`, zero coprimality assumptions — even `2 ∣ B`, `3 ∣ B`, or `A = 0`):
   - `monks_odd_modulus_affine_family`: uniform affine lifting family `z ↦ A₁ + M * t(z)`
     mapping every `z ≡ z₀ [MOD 3^s * M]` (`3 ∤ z₀`) back to `z` in a fixed `N` compressed steps,
     via `s = (v + 1 + Q) * φ(Q)` decoupling `mod 3^(v + 1)` from `mod Q`.
   - `monks_ap_hits_forward_orbit`, `monks_ap_strongly_sufficient`,
     `monks_ap_sufficient_collatz`, `monks_ap_sufficient_no_divergence`,
     `monks_ap_sufficient_no_nontrivial_cycles`, `monks_ap_sufficient_bounded`.
   - `twoAdic_ball_strongly_sufficient`, `twoAdic_ball_sufficient_collatz`: every nonempty
     `2`-adic clopen ball `(b + 2^k ℤ_[2]) ∩ ℕ_{>0}` is strongly sufficient.
3. **Arbitrarily Sparse Odd Strongly Sufficient Sets**:
   - `exists_odd_strongly_sufficient_le_bound`: for every diverging `g : ℕ → ℝ`, there exists
     an odd strongly sufficient set `S` with `|S ∩ [1, X]| ≤ g X` for all large `X`.
   - `exists_odd_strongly_sufficient_div_f` and computable `O(√(log X))` witness
     `explicit_sublog_odd_strongly_sufficient`.
4. **Sharp Pointwise `X^{213/250}` (`0.852`) Zero-One Power-Law Dichotomy on EVERY AP `A + B ℕ`**:
   - `piStarNoThree_lower_bound_cycleFree_0852`: reuses audited `cert12_checkSubW` with zero
     new certificates to prove `piStarNoThree a X ≥ (4000 / (4 * 582404)) * (X / a)^(213/250)`.
   - `orbit_invariant_ap_zero_one_0852` and the four AP contrapositive reductions
     (`collatzConjecture_of_ap_little_o_0852`, `no_divergentOrbit_of_ap_little_o_0852`,
     `no_nontrivialCycle_of_ap_little_o_0852`, `no_oscillatingUnbounded_of_ap_little_o_0852`).
-/

@[expose] public section

/-!
## 1. Fundamental `2^k`-Divisibility Characterization of `compIter k`
-/

/-- The exact Terras affine constant `∑_{i < s} 3^{s - 1 - i} * 2^{d i}` associated to
a sequence of odd-step positions `d : Fin s → ℕ`. -/
def monksWordConst (s : ℕ) (d : Fin s → ℕ) : ℕ :=
  ∑ i : Fin s, 3 ^ (s - 1 - i.1) * 2 ^ (d i)

section WordConstSection

/-- If `d : Fin s → ℕ` strictly increases inside `[0, k)` and marks exactly the odd positions
of `compParityVec k n`, then `compOddCount k n = s` and `compConst k n = monksWordConst s d`. -/
theorem compConst_eq_monksWordConst :
    ∀ (k s n : ℕ) (d : Fin s → ℕ),
      StrictMono d →
      (∀ i : Fin s, d i < k) →
      (∀ j : Fin k, compParityVec k n j = decide (∃ i : Fin s, d i = j.1)) →
      compOddCount k n = s ∧ compConst k n = monksWordConst s d := by
  intro k
  induction k with
  | zero =>
    intro s n d _ hlt _
    have hs0 : s = 0 := by
      by_contra hne
      have h0 : 0 < s := Nat.pos_of_ne_zero hne
      have := hlt ⟨0, h0⟩
      omega
    subst hs0
    simp [compOddCount, compConst, monksWordConst]
  | succ k ih =>
    intro s n d hmono hlt hvec
    have h0 := hvec ⟨0, Nat.succ_pos k⟩
    simp only [compParityVec, compIter_zero] at h0
    by_cases heven : n % 2 = 0
    · have hfalse : decide (∃ i : Fin s, d i = 0) = false := by
        rw [← h0]; simp [heven]
      have hne0 : ∀ i : Fin s, 1 ≤ d i := by
        intro i
        by_contra hle
        have hdi : d i = 0 := by omega
        have htrue : decide (∃ i : Fin s, d i = 0) = true := decide_eq_true ⟨i, hdi⟩
        rw [htrue] at hfalse; cases hfalse
      let d' : Fin s → ℕ := fun i => d i - 1
      have hmono' : StrictMono d' := by
        intro a b hab
        have ha := hne0 a
        have hlt_ab := hmono hab
        dsimp only [d']; omega
      have hlt' : ∀ i : Fin s, d' i < k := by
        intro i
        have := hlt i; have := hne0 i
        dsimp only [d']; omega
      have hvec' : ∀ j : Fin k, compParityVec k (compStep n) j = decide (∃ i : Fin s, d' i = j.1) := by
        intro j
        have hj := hvec j.succ
        simp only [compParityVec, Fin.val_succ, compIter_succ] at hj ⊢
        rw [hj]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, by dsimp only [d']; omega⟩
        · rintro ⟨i, hi⟩; exact ⟨i, by have := hne0 i; dsimp only [d'] at hi; omega⟩
      rcases ih s (compStep n) d' hmono' hlt' hvec' with ⟨hodd, hconst⟩
      simp only [compOddCount, compConst, heven, ↓reduceIte, zero_add]
      refine ⟨hodd, ?_⟩
      rw [hconst]
      unfold monksWordConst
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : 1 ≤ d i := hne0 i
      have hpow : 2 * 2 ^ (d i - 1) = 2 ^ (d i) := by
        conv_rhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
      dsimp only [d']
      calc
        2 * (3 ^ (s - 1 - i.1) * 2 ^ (d i - 1)) = 3 ^ (s - 1 - i.1) * (2 * 2 ^ (d i - 1)) := by ring
        _ = 3 ^ (s - 1 - i.1) * 2 ^ (d i) := by rw [hpow]
    · have hoddn : n % 2 = 1 := by omega
      have hex0 : ∃ i : Fin s, d i = 0 := by
        have htrue : decide (∃ i : Fin s, d i = 0) = true := by
          rw [← h0]; simp [hoddn]
        exact of_decide_eq_true htrue
      rcases hex0 with ⟨i₀, hi₀⟩
      cases s with
      | zero => exact Fin.elim0 i₀
      | succ s' =>
        have hd0 : d 0 = 0 := by
          by_cases hi0 : i₀ = 0
          · rwa [hi0] at hi₀
          · have hlt0 : (0 : Fin (s' + 1)) < i₀ := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
            have := hmono hlt0
            omega
        have hpos_succ : ∀ i : Fin s', 1 ≤ d i.succ := by
          intro i
          have hlt0 : (0 : Fin (s' + 1)) < i.succ := Fin.succ_pos i
          have := hmono hlt0
          omega
        let d' : Fin s' → ℕ := fun i => d i.succ - 1
        have hmono' : StrictMono d' := by
          intro a b hab
          have ha := hpos_succ a
          have hlt_ab : d a.succ < d b.succ := hmono (Fin.succ_lt_succ_iff.mpr hab)
          dsimp only [d']; omega
        have hlt' : ∀ i : Fin s', d' i < k := by
          intro i
          have := hlt i.succ; have := hpos_succ i
          dsimp only [d']; omega
        have hvec' : ∀ j : Fin k, compParityVec k (compStep n) j = decide (∃ i : Fin s', d' i = j.1) := by
          intro j
          have hj := hvec j.succ
          simp only [compParityVec, Fin.val_succ, compIter_succ] at hj ⊢
          rw [hj]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨i, hi⟩
            refine Fin.cases ?_ (fun i' hi' => ⟨i', by dsimp only [d']; omega⟩) i hi
            intro h0'; rw [hd0] at h0'; omega
          · rintro ⟨i, hi⟩
            exact ⟨i.succ, by have := hpos_succ i; dsimp only [d'] at hi; omega⟩
        rcases ih s' (compStep n) d' hmono' hlt' hvec' with ⟨hodd, hconst⟩
        simp only [compOddCount, compConst, heven, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rw [hodd, hconst]
        unfold monksWordConst
        rw [Fin.sum_univ_succ, hd0, pow_zero, mul_one]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi1 : 1 ≤ d i.succ := hpos_succ i
        have hpow : 2 * 2 ^ (d i.succ - 1) = 2 ^ (d i.succ) := by
          conv_rhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
        have hsub_eq : s' - (i.1 + 1) = s' - 1 - i.1 := by omega
        rw [hsub_eq]
        dsimp only [d']
        calc
          2 * (3 ^ (s' - 1 - i.1) * 2 ^ (d i.succ - 1)) =
              3 ^ (s' - 1 - i.1) * (2 * 2 ^ (d i.succ - 1)) := by ring
          _ = 3 ^ (s' - 1 - i.1) * 2 ^ (d i.succ) := by rw [hpow]

/-- **Fundamental `2^k`-Divisibility Characterization of `compIter k`**:
if `d : Fin s → ℕ` strictly increases inside `[0, k)` and `2^k * y = 3^s * x + monksWordConst s d`,
then `compIter k x = y`. -/
theorem compIter_eq_of_two_pow_mul_eq {k s x y : ℕ} {d : Fin s → ℕ}
    (hmono : StrictMono d) (hlt : ∀ i : Fin s, d i < k)
    (heq : 2 ^ k * y = 3 ^ s * x + monksWordConst s d) :
    compIter k x = y := by
  let v : Fin k → Bool := fun j => decide (∃ i : Fin s, d i = j.1)
  rcases (compParityVec_bijective k).2 v with ⟨r, hr⟩
  have hr_spec := compConst_eq_monksWordConst k s r.1 d hmono hlt (fun j => congrFun hr j)
  have haff_r := comp_affine k r.1
  rw [hr_spec.1, hr_spec.2] at haff_r
  have hmod_sum : 3 ^ s * x + monksWordConst s d ≡ 3 ^ s * r.1 + monksWordConst s d [MOD 2 ^ k] := by
    rw [← heq, ← haff_r]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2 ^ k) y)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2 ^ k) ((compStep^[k]) r.1))).symm
  have hmod_mul : 3 ^ s * x ≡ 3 ^ s * r.1 [MOD 2 ^ k] :=
    Nat.ModEq.add_right_cancel' (monksWordConst s d) hmod_sum
  have hcop : Nat.Coprime (3 ^ s) (2 ^ k) := (by decide : Nat.Coprime 3 2).pow s k
  have hmod_xr : x ≡ r.1 [MOD 2 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_mul
  have hvec_x : compParityVec k x = v := by
    dsimp only at hr
    rw [← compParityVec_mod k x, hmod_xr, compParityVec_mod k r.1, hr]
  have hx_spec := compConst_eq_monksWordConst k s x d hmono hlt (fun j => congrFun hvec_x j)
  have haff_x := comp_affine k x
  rw [hx_spec.1, hx_spec.2] at haff_x
  have h2k_eq : 2 ^ k * compIter k x = 2 ^ k * y := by
    change 2 ^ k * (compStep^[k]) x = 2 ^ k * y
    rw [haff_x, heq]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h2k_eq

end WordConstSection

/-!
## 2. Pure-`ℕ` Constructive Proof of Monks (2006) for Arbitrary `(A, B)`
-/

section MonksCore

/-- Euler's theorem for `2 (mod 3^k)`: `2 ^ (2 * 3^(k - 1)) ≡ 1 [MOD 3^k]` for all `k ≥ 1`. -/
theorem two_pow_totient_three_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * 3 ^ (k - 1)) ≡ 1 [MOD 3 ^ k] := by
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have htot : (3 ^ k).totient = 2 * 3 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega : 0 < k)]; ring
  rw [← htot]
  exact Nat.ModEq.pow_totient hcop

/-- Exact multiplicative order of `2 (mod 3^k)`: `2^r ≡ 1 [MOD 3^k] → 2 * 3^(k - 1) ∣ r`. -/
theorem two_pow_mod_three_pow_eq_one_dvd {k r : ℕ} (hk : 1 ≤ k)
    (h1 : 2 ^ r ≡ 1 [MOD 3 ^ k]) :
    2 * 3 ^ (k - 1) ∣ r := by
  set ord := 2 * 3 ^ (k - 1)
  have hord_pos : 0 < ord := by dsimp only [ord]; positivity
  set rem := r % ord
  have hrem_lt : rem < ord := Nat.mod_lt r hord_pos
  have hdiv : r = ord * (r / ord) + rem := (Nat.div_add_mod r ord).symm
  have hord_mod : 2 ^ ord ≡ 1 [MOD 3 ^ k] := two_pow_totient_three_pow hk
  have hrem_mod : 2 ^ rem ≡ 1 [MOD 3 ^ k] := by
    have hq : 2 ^ (ord * (r / ord)) ≡ 1 [MOD 3 ^ k] := by
      rw [pow_mul]; simpa [one_pow] using hord_mod.pow (r / ord)
    have hmul : 2 ^ (ord * (r / ord)) * 2 ^ rem ≡ 1 * 2 ^ rem [MOD 3 ^ k] :=
      hq.mul_right (2 ^ rem)
    rw [← pow_add, ← hdiv, one_mul] at hmul
    exact hmul.symm.trans h1
  by_contra hndvd
  have hrem_pos : 0 < rem := by
    have hne : rem ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  -- Every residue `m < 3^k` with `3 ∤ m` is of the form `2^j % 3^k` for some `j < rem`.
  let U : Finset ℕ := (Finset.range (3 ^ k)).filter (fun n : ℕ => n % 3 ≠ 0)
  have hsub : U ⊆ (Finset.range rem).image (fun j => 2 ^ j % 3 ^ k) := by
    intro m hm
    simp only [U, Finset.mem_filter, Finset.mem_range] at hm
    rcases two_primitive_root_three_pow hk hm.1 hm.2 with ⟨j, _, hj⟩
    rw [Finset.mem_image]
    refine ⟨j % rem, Finset.mem_range.mpr (Nat.mod_lt j hrem_pos), ?_⟩
    have hj_split : j = rem * (j / rem) + j % rem := (Nat.div_add_mod j rem).symm
    have hpow_j : 2 ^ j ≡ 2 ^ (j % rem) [MOD 3 ^ k] := by
      rw [hj_split, pow_add, pow_mul]
      have hq : (2 ^ rem) ^ (j / rem) ≡ 1 [MOD 3 ^ k] := by
        simpa [one_pow] using hrem_mod.pow (j / rem)
      simpa [one_mul] using hq.mul_right (2 ^ (j % rem))
    change 2 ^ (j % rem) % 3 ^ k = m
    rw [← hj]
    exact hpow_j.symm
  -- Compute `U.card = 2 * 3^(k - 1) = ord` via `x ↦ 3 * (x / 2) + (x % 2 + 1)`.
  have hcard_U : ord ≤ U.card := by
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    let f : ℕ → ℕ := fun x => 3 * (x / 2) + (x % 2 + 1)
    have himg : (Finset.range ord).image f ⊆ U := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx_lt : x < 2 * 3 ^ (k - 1) := Finset.mem_range.mp hx
      simp only [U, Finset.mem_filter, Finset.mem_range, f]
      omega
    have hinj : Set.InjOn f (Finset.range ord : Set ℕ) := by
      intro x₁ _ x₂ _ hfx
      dsimp only [f] at hfx; omega
    calc
      ord = (Finset.range ord).card := (Finset.card_range ord).symm
      _ = ((Finset.range ord).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card himg
  have hcard_le : U.card ≤ rem :=
    le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_range]))
  omega

/-- Pure-`ℕ` CRT helper: given `Nat.Coprime a b` and `b ≥ 1`, there exists `k` with `a * k ≡ c [MOD b]`. -/
private theorem exists_mul_modEq_of_coprime {a b c : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ k : ℕ, a * k ≡ c [MOD b] := by
  by_cases hb1 : b = 1
  · subst hb1; exact ⟨0, Nat.modEq_one⟩
  · have htot_pos : 1 ≤ b.totient := Nat.totient_pos.mpr hb
    refine ⟨a ^ (b.totient - 1) * c, ?_⟩
    have hpow : a * a ^ (b.totient - 1) = a ^ b.totient := by
      conv_rhs => rw [← Nat.sub_add_cancel htot_pos, pow_succ']
    rw [← mul_assoc, hpow]
    simpa [one_mul] using (Nat.ModEq.pow_totient hcop).mul_right c

/-- Helper: `2^k % 3 ≠ 0` for all `k`. -/
private theorem two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod]; omega

/-- Helper: `Nat.Coprime (2^a) (3^b)` and `Nat.Coprime 3 Q` utilities. -/
private theorem three_pow_modEq_one_of_totient {Q : ℕ} (hQ3 : Q % 3 ≠ 0) (u : ℕ) :
    3 ^ (u * Q.totient) ≡ 1 [MOD Q] := by
  have hcop : Nat.Coprime 3 Q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hdvd; exact hQ3 (Nat.mod_eq_zero_of_dvd hdvd)
  rw [mul_comm, pow_mul]
  simpa [one_pow] using (Nat.ModEq.pow_totient hcop).pow u

private theorem two_pow_modEq_one_of_totient {Q : ℕ} (hQ2 : Q % 2 = 1) (u : ℕ) :
    2 ^ (u * Q.totient) ≡ 1 [MOD Q] := by
  have hcop : Nat.Coprime 2 Q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd; have := Nat.mod_eq_zero_of_dvd hdvd; omega
  rw [mul_comm, pow_mul]
  simpa [one_pow] using (Nat.ModEq.pow_totient hcop).pow u

/-- Helper for `monks_odd_modulus_affine_family`: constructs a strictly increasing odd-step position
word `d : Fin s → ℕ` (bounded by `d_last`) whose `monksWordConst s d` simultaneously hits
`z₀ (mod 3^(v + 1))` and `z₀ - A₁ (mod Q)`. -/
private theorem monks_word_exists (A₁ Q E_Q v s z₀ : ℕ)
    (hQ_pos : 1 ≤ Q) (hQ3 : Q % 3 ≠ 0) (hQ2 : Q % 2 = 1)
    (hEQ_tot : E_Q = Q.totient) (hEQ_pos : 1 ≤ E_Q)
    (hs_def : s = (v + 1 + Q) * E_Q) (hz₀ : z₀ % 3 ≠ 0) :
    ∃ (d : Fin s → ℕ) (d_last : ℕ),
      StrictMono d ∧
      (∀ i : Fin s, d i ≤ d_last) ∧
      monksWordConst s d ≡ z₀ [MOD 3 ^ (v + 1)] ∧
      monksWordConst s d + A₁ ≡ z₀ [MOD Q] := by
  have hs_ge_v2 : v + 2 ≤ s := by
    have h1 : v + 2 ≤ v + 1 + Q := by omega
    have h2 : (v + 1 + Q) * 1 ≤ (v + 1 + Q) * E_Q := Nat.mul_le_mul_left _ hEQ_pos
    omega
  have hs_ge2 : 2 ≤ s := by omega
  -- Step 1: Pin `mod 3^(v + 1)` via `d_last`.
  let P_top : ℕ := ∑ j ∈ Finset.Icc 1 v, 3 ^ j * 2 ^ (2 * (s - 1 - j) * E_Q)
  have h3_dvd_Ptop : 3 ∣ P_top := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  have h3v1_pos : 0 < 3 ^ (v + 1) := Nat.pow_pos (by decide)
  let w : ℕ := (z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) - P_top % 3 ^ (v + 1)) % 3 ^ (v + 1)
  have hw_lt : w < 3 ^ (v + 1) := Nat.mod_lt _ h3v1_pos
  have hw_mod3 : w % 3 ≠ 0 := by
    have h3dvd_pow : 3 ∣ 3 ^ (v + 1) := dvd_pow_self 3 (by omega)
    have hP_mod3 : (P_top % 3 ^ (v + 1)) % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd _ h3dvd_pow]; exact Nat.mod_eq_zero_of_dvd h3_dvd_Ptop
    have hz_mod3 : (z₀ % 3 ^ (v + 1)) % 3 = z₀ % 3 := Nat.mod_mod_of_dvd _ h3dvd_pow
    have hle_sub : P_top % 3 ^ (v + 1) ≤ z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) := by
      have := Nat.mod_lt P_top h3v1_pos; omega
    dsimp only [w]
    rw [Nat.mod_mod_of_dvd _ h3dvd_pow]
    have hpow3 : 3 ^ (v + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd_pow
    omega
  rcases two_primitive_root_three_pow (k := v + 1) (by omega) hw_lt hw_mod3 with ⟨e₀, _, he₀⟩
  let d_last : ℕ := e₀ + (2 * 3 ^ v) * (2 * (s - 1) * E_Q + 2)
  have hd_last_gt : 2 * (s - 2) * E_Q + 1 < d_last := by
    have h3v_ge1 : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by decide)
    have hs_step : s - 2 ≤ s - 1 := by omega
    have hmul_le : 2 * (s - 2) * E_Q ≤ 2 * (s - 1) * E_Q :=
      Nat.mul_le_mul_right E_Q (Nat.mul_le_mul_left 2 hs_step)
    have hscale : 2 * (s - 1) * E_Q + 2 ≤ 2 * 3 ^ v * (2 * (s - 1) * E_Q + 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    dsimp only [d_last]
    omega
  have hd_last_mod : 2 ^ d_last ≡ w [MOD 3 ^ (v + 1)] := by
    dsimp only [d_last]
    rw [pow_add 2, pow_mul 2]
    have hper : 2 ^ (2 * 3 ^ v) ≡ 1 [MOD 3 ^ (v + 1)] := by
      simpa using two_pow_totient_three_pow (k := v + 1) (by omega)
    have hq : (2 ^ (2 * 3 ^ v)) ^ (2 * (s - 1) * E_Q + 2) ≡ 1 [MOD 3 ^ (v + 1)] := by
      simpa [one_pow] using hper.pow _
    have he₀' : 2 ^ e₀ ≡ w [MOD 3 ^ (v + 1)] := by
      change 2 ^ e₀ % 3 ^ (v + 1) = w % 3 ^ (v + 1)
      rw [he₀, Nat.mod_eq_of_lt hw_lt]
    simpa [mul_one] using he₀'.mul hq
  have hPtop_add_dlast : P_top + 2 ^ d_last ≡ z₀ [MOD 3 ^ (v + 1)] := by
    have h1 : P_top + 2 ^ d_last ≡ P_top % 3 ^ (v + 1) + w [MOD 3 ^ (v + 1)] :=
      (Nat.mod_modEq P_top (3 ^ (v + 1))).symm.add hd_last_mod
    have h2 : P_top % 3 ^ (v + 1) + w ≡ z₀ [MOD 3 ^ (v + 1)] := by
      have hP_lt : P_top % 3 ^ (v + 1) < 3 ^ (v + 1) := Nat.mod_lt P_top h3v1_pos
      have hsum_eq : P_top % 3 ^ (v + 1) + (z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) - P_top % 3 ^ (v + 1)) =
          z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) := by omega
      calc
        P_top % 3 ^ (v + 1) + w
            ≡ P_top % 3 ^ (v + 1) + (z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) - P_top % 3 ^ (v + 1)) [MOD 3 ^ (v + 1)] :=
              Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
        _ = z₀ % 3 ^ (v + 1) + 3 ^ (v + 1) := hsum_eq
        _ ≡ z₀ % 3 ^ (v + 1) + 0 [MOD 3 ^ (v + 1)] :=
              Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
        _ = z₀ % 3 ^ (v + 1) := by rw [add_zero]
        _ ≡ z₀ [MOD 3 ^ (v + 1)] := Nat.mod_modEq z₀ (3 ^ (v + 1))
    exact h1.trans h2
  -- Step 2: Pin `mod Q` without touching indices `{s - 1 - v, ..., s - 1}`.
  let S_base : ℕ := ∑ i ∈ Finset.range (s - 1), 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q)
  let C₀ : ℕ := (S_base + 2 ^ d_last) % Q
  let r : ℕ := (z₀ % Q + 2 * Q - A₁ % Q - C₀) % Q
  have hr_lt : r < Q := Nat.mod_lt _ hQ_pos
  let bumpIdx : ℕ → ℕ := fun u => s - 1 - (v + 1 + u) * E_Q
  let bumpedSet : Finset ℕ := (Finset.range r).image bumpIdx
  have hbump_bound : ∀ u < r, (v + 1 + u) * E_Q ≤ s - 1 ∧ v + 1 ≤ (v + 1 + u) * E_Q := by
    intro u hu
    have huQ : u + 1 ≤ Q := by omega
    have h1 : (v + 1 + u) * E_Q ≤ (v + Q) * E_Q := Nat.mul_le_mul_right E_Q (by omega)
    have h2 : (v + Q) * E_Q + E_Q = s := by rw [hs_def]; ring
    have h3 : (v + 1) * 1 ≤ (v + 1 + u) * E_Q := Nat.mul_le_mul (by omega) hEQ_pos
    omega
  have hbump_lt : ∀ i ∈ bumpedSet, i < s - 1 - v := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
    have hb := hbump_bound u (Finset.mem_range.mp hu)
    dsimp only [bumpIdx]; omega
  have hbump_inj : Set.InjOn bumpIdx (Finset.range r : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hb1 := hbump_bound u₁ (Finset.mem_range.mp hu₁)
    have hb2 := hbump_bound u₂ (Finset.mem_range.mp hu₂)
    dsimp only [bumpIdx] at heq
    have hmul : (v + 1 + u₁) * E_Q = (v + 1 + u₂) * E_Q := by omega
    have hadd := Nat.eq_of_mul_eq_mul_right hEQ_pos hmul
    omega
  have hbump_card : bumpedSet.card = r := by
    rw [Finset.card_image_of_injOn hbump_inj, Finset.card_range]
  let d : Fin s → ℕ := fun i =>
    if i.1 = s - 1 then d_last
    else if i.1 ∈ bumpedSet then 2 * i.1 * E_Q + 1
    else 2 * i.1 * E_Q
  have hd_mono : StrictMono d := by
    intro a b hab
    have hab_lt : a.1 < b.1 := hab
    by_cases hbs : b.1 = s - 1
    · have ha_ne : a.1 ≠ s - 1 := by omega
      have ha_le : a.1 ≤ s - 2 := by omega
      have hda_le : d a ≤ 2 * (s - 2) * E_Q + 1 := by
        dsimp only [d]; simp only [ha_ne, ↓reduceIte]
        have hm : 2 * a.1 * E_Q ≤ 2 * (s - 2) * E_Q :=
          Nat.mul_le_mul_right E_Q (Nat.mul_le_mul_left 2 ha_le)
        split_ifs <;> omega
      have hdb : d b = d_last := by dsimp only [d]; simp [hbs]
      omega
    · have ha_ne : a.1 ≠ s - 1 := by omega
      have hda_le : d a ≤ 2 * a.1 * E_Q + 1 := by
        dsimp only [d]; simp only [ha_ne, ↓reduceIte]; split_ifs <;> omega
      have hdb_ge : 2 * b.1 * E_Q ≤ d b := by
        dsimp only [d]; simp only [hbs, ↓reduceIte]; split_ifs <;> omega
      have hstep : 2 * a.1 * E_Q + 2 * E_Q ≤ 2 * b.1 * E_Q := by
        have : 2 * (a.1 + 1) * E_Q ≤ 2 * b.1 * E_Q :=
          Nat.mul_le_mul_right E_Q (Nat.mul_le_mul_left 2 hab_lt)
        linarith
      omega
  have hd_le_last : ∀ i : Fin s, d i ≤ d_last := by
    intro i
    have hle : i ≤ ⟨s - 1, by omega⟩ := by change i.1 ≤ s - 1; omega
    have hmon := hd_mono.monotone hle
    have hlast : d ⟨s - 1, by omega⟩ = d_last := by dsimp only [d]; simp
    rwa [hlast] at hmon
  let c_v : ℕ := monksWordConst s d
  have hcv_eq :
      c_v = (∑ i ∈ Finset.range (s - 1),
              3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q)) +
            2 ^ d_last := by
    dsimp only [c_v, monksWordConst]
    have hfin_eq : (∑ i : Fin s, 3 ^ (s - 1 - i.1) * 2 ^ d i) =
        ∑ i : Fin s, 3 ^ (s - 1 - i.1) * 2 ^ (if h : i.1 < s then d ⟨i.1, h⟩ else 0) :=
      Finset.sum_congr rfl fun i _ => by simp [i.2]
    rw [hfin_eq, Fin.sum_univ_eq_sum_range (fun i => 3 ^ (s - 1 - i) * 2 ^ (if h : i < s then d ⟨i, h⟩ else 0)) s]
    have hrange_eq : Finset.range s = Finset.range ((s - 1) + 1) := by congr 1; omega
    rw [hrange_eq, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < s - 1 := Finset.mem_range.mp hi
      have hi_s : i < s := by omega
      have hi_ne : i ≠ s - 1 := by omega
      simp only [hi_s, ↓reduceDIte, d, hi_ne, ↓reduceIte]
    · have hlt_s : s - 1 < s := by omega
      simp only [hlt_s, ↓reduceDIte, d, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
  have hcv_mod3v1 : c_v ≡ z₀ [MOD 3 ^ (v + 1)] := by
    have hpart : Finset.range (s - 1) =
        Finset.range (s - 1 - v) ∪ Finset.Icc (s - 1 - v) (s - 2) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (s - 1 - v)) (Finset.Icc (s - 1 - v) (s - 2)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hcv_split :
        c_v = (∑ i ∈ Finset.range (s - 1 - v),
                3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q)) +
              (P_top + 2 ^ d_last) := by
      rw [hcv_eq, hpart, Finset.sum_union hdisj, add_assoc]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
      dsimp only [P_top]
      symm
      refine Finset.sum_bij (fun j _ => s - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ⟨s - 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hnot : s - 1 - j ∉ bumpedSet := by
          intro hmem; have := hbump_lt _ hmem; omega
        have hsub : s - 1 - (s - 1 - j) = j := by omega
        simp only [hnot, ↓reduceIte, hsub]
    have hdvd_low : 3 ^ (v + 1) ∣
        ∑ i ∈ Finset.range (s - 1 - v),
          3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < s - 1 - v := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega : v + 1 ≤ s - 1 - i)) _
    rw [hcv_split]
    have hzero : (∑ i ∈ Finset.range (s - 1 - v),
        3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q)) ≡
        0 [MOD 3 ^ (v + 1)] := Nat.modEq_zero_iff_dvd.mpr hdvd_low
    simpa [zero_add] using hzero.add hPtop_add_dlast
  have hcv_modQ : c_v + A₁ ≡ z₀ [MOD Q] := by
    have hbump_sub : bumpedSet ⊆ Finset.range (s - 1) := fun i hi =>
      Finset.mem_range.mpr (by have := hbump_lt i hi; omega)
    have hcv_bump :
        c_v = (S_base + 2 ^ d_last) + ∑ i ∈ bumpedSet, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) := by
      rw [hcv_eq]
      have hsum_diff :
          ∑ i ∈ Finset.range (s - 1),
            3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q) =
          S_base + ∑ i ∈ bumpedSet, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) := by
        have hterm : ∀ i ∈ Finset.range (s - 1),
            3 ^ (s - 1 - i) * 2 ^ (if i ∈ bumpedSet then 2 * i * E_Q + 1 else 2 * i * E_Q) =
            3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) +
              (if i ∈ bumpedSet then 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) else 0) := by
          intro i _
          by_cases hmem : i ∈ bumpedSet
          · simp only [hmem, ↓reduceIte, pow_succ]; ring
          · simp only [hmem, ↓reduceIte, add_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
        refine congrArg₂ (· + ·) rfl ?_
        have hflt : (Finset.range (s - 1)).filter (fun i : ℕ => i ∈ bumpedSet) = bumpedSet := by
          ext i; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hbump_sub h, h⟩⟩
        rw [hflt]
      rw [hsum_diff]; ring
    have hbump_sum_mod : (∑ i ∈ bumpedSet, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q)) ≡ r [MOD Q] := by
      have heach : ∀ i ∈ bumpedSet, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) ≡ 1 [MOD Q] := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
        have hb := hbump_bound u (Finset.mem_range.mp hu)
        have hexp3 : s - 1 - bumpIdx u = (v + 1 + u) * E_Q := by dsimp only [bumpIdx]; omega
        rw [hexp3, hEQ_tot]
        have h3 := three_pow_modEq_one_of_totient hQ3 (v + 1 + u)
        have h2 := two_pow_modEq_one_of_totient hQ2 (2 * bumpIdx u)
        simpa [mul_one] using h3.mul h2
      have hsum : ∀ T : Finset ℕ, (∀ i ∈ T, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) ≡ 1 [MOD Q]) →
          ∑ i ∈ T, 3 ^ (s - 1 - i) * 2 ^ (2 * i * E_Q) ≡ ∑ _i ∈ T, 1 [MOD Q] := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp [Nat.ModEq]
        | insert a S ha ih =>
          intro hT
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hT a (Finset.mem_insert_self a S)).add
            (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_const, smul_eq_mul, mul_one, hbump_card] using hsum bumpedSet heach
    have h1 : c_v + A₁ ≡ C₀ + r + A₁ % Q [MOD Q] := by
      rw [hcv_bump]
      have hbase : S_base + 2 ^ d_last ≡ C₀ [MOD Q] := (Nat.mod_modEq _ Q).symm
      have hA : A₁ ≡ A₁ % Q [MOD Q] := (Nat.mod_modEq A₁ Q).symm
      exact (hbase.add hbump_sum_mod).add hA
    have h2 : C₀ + r + A₁ % Q ≡ z₀ [MOD Q] := by
      have hC₀_lt : C₀ < Q := Nat.mod_lt _ hQ_pos
      have hA_lt : A₁ % Q < Q := Nat.mod_lt A₁ hQ_pos
      have hsum_eq : C₀ + (z₀ % Q + 2 * Q - A₁ % Q - C₀) + A₁ % Q = z₀ % Q + 2 * Q := by omega
      calc
        C₀ + r + A₁ % Q
            ≡ C₀ + (z₀ % Q + 2 * Q - A₁ % Q - C₀) + A₁ % Q [MOD Q] :=
              (Nat.ModEq.add_left C₀ (Nat.mod_modEq _ Q)).add_right (A₁ % Q)
        _ = z₀ % Q + 2 * Q := hsum_eq
        _ ≡ z₀ % Q + 0 [MOD Q] := Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left Q 2))
        _ = z₀ % Q := by rw [add_zero]
        _ ≡ z₀ [MOD Q] := Nat.mod_modEq z₀ Q
    exact h1.trans h2
  exact ⟨d, d_last, hd_mono, hd_le_last, hcv_mod3v1, hcv_modQ⟩

/-- **Lemma 1.4 (`monks_odd_modulus_affine_family`) — Uniform Affine Lifting Family for Any Odd Modulus `M`**:
for every `A₁ : ℕ`, odd `M ≥ 1`, let `g := M.factorization 3`, `Q := M / 3^g`, `E_Q := Q.totient`,
`v := E_Q.factorization 3`, `s := (v + 1 + Q) * E_Q`, and `M_tot := 3^s * M`.
Then for EVERY residue `z₀ : ℕ` with `z₀ % 3 ≠ 0`, there exist `N : ℕ` and `c_v : ℕ`
(depending only on `A₁`, `M`, `z₀`) such that:
1. `c_v + 3^s * A₁ < 2^N`,
2. for EVERY `z ≥ 1` with `z % M_tot = z₀ % M_tot`, setting
   `t := (2^N * z - (c_v + 3^s * A₁)) / M_tot`, we have
   `1 ≤ t`, `t ≤ 2^N * z`, `M_tot * t + (c_v + 3^s * A₁) = 2^N * z`, and
   `compIter N (A₁ + M * t) = z`! -/
theorem monks_odd_modulus_affine_family (A₁ M : ℕ) (hM : M % 2 = 1) :
    let g := M.factorization 3
    let Q := M / 3 ^ g
    let E_Q := Q.totient
    let v := E_Q.factorization 3
    let s := (v + 1 + Q) * E_Q
    let M_tot := 3 ^ s * M
    ∀ z₀ : ℕ, z₀ % 3 ≠ 0 →
      ∃ N c_v : ℕ,
        c_v + 3 ^ s * A₁ < 2 ^ N ∧
        ∀ z : ℕ, 1 ≤ z → z % M_tot = z₀ % M_tot →
          let t := (2 ^ N * z - (c_v + 3 ^ s * A₁)) / M_tot
          1 ≤ t ∧ t ≤ 2 ^ N * z ∧
          M_tot * t + (c_v + 3 ^ s * A₁) = 2 ^ N * z ∧
          compIter N (A₁ + M * t) = z := by
  intro g Q E_Q v s M_tot z₀ hz₀
  have hM_pos : 1 ≤ M := by omega
  have hM_ne : M ≠ 0 := by omega
  have h3g_dvd : 3 ^ g ∣ M := Nat.ordProj_dvd M 3
  have hMQ : 3 ^ g * Q = M := Nat.mul_div_cancel' h3g_dvd
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun hQ0 => by
    rw [hQ0, mul_zero] at hMQ; omega
  have hQ_ne : Q ≠ 0 := by omega
  have hQ3 : Q % 3 ≠ 0 := by
    intro hdiv3
    have h3dvd : 3 ∣ Q := Nat.dvd_of_mod_eq_zero hdiv3
    have h3g1_dvd : 3 ^ (g + 1) ∣ M := by
      rw [← hMQ, pow_succ]
      exact Nat.mul_dvd_mul_left (3 ^ g) h3dvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hM_ne).mp h3g1_dvd
    omega
  have hQ2 : Q % 2 = 1 := by
    have h3g_odd : 3 ^ g % 2 = 1 := by
      induction g with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have : (3 ^ g * Q) % 2 = 1 := by rw [hMQ]; exact hM
    rw [Nat.mul_mod, h3g_odd] at this; omega
  have hEQ_pos : 1 ≤ E_Q := Nat.totient_pos.mpr hQ_pos
  have hEQ_ne : E_Q ≠ 0 := by omega
  have h3v_dvd : 3 ^ v ∣ E_Q := Nat.ordProj_dvd E_Q 3
  set E' := E_Q / 3 ^ v
  have hEQ_eq : 3 ^ v * E' = E_Q := Nat.mul_div_cancel' h3v_dvd
  have hcop3E' : Nat.Coprime 3 E' := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3dvd
    have h3v1 : 3 ^ (v + 1) ∣ E_Q := by
      rw [← hEQ_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (3 ^ v) h3dvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hEQ_ne).mp h3v1
    omega
  have hs_ge_v2 : v + 2 ≤ s := by
    have h1 : v + 2 ≤ v + 1 + Q := by omega
    have h2 : (v + 1 + Q) * 1 ≤ (v + 1 + Q) * E_Q := Nat.mul_le_mul_left _ hEQ_pos
    dsimp only [s]; omega
  have hs_ge2 : 2 ≤ s := by omega
  have hM_tot_eq : M_tot = 3 ^ (s + g) * Q := by
    dsimp only [M_tot]; rw [← hMQ, pow_add, mul_assoc]
  -- Steps 1–2: Construct word `d : Fin s → ℕ` pinning `monksWordConst s d` mod `3^(v + 1)` and mod `Q`.
  rcases monks_word_exists A₁ Q E_Q v s z₀ hQ_pos hQ3 hQ2 rfl hEQ_pos rfl hz₀ with
    ⟨d, d_last, hd_mono, hd_le_last, hcv_mod3v1, hcv_modQ⟩
  set c_v : ℕ := monksWordConst s d
  -- Step 3: Solve `2^N₀ * z₀ ≡ c_v + 3^s * A₁ [MOD 3^(s + g)]`, deduce `2 * 3^v ∣ N₀`, lift via CRT.
  have hsg_pos : 1 ≤ s + g := by omega
  have h3sg_pos : 0 < 3 ^ (s + g) := Nat.pow_pos (by decide)
  have htarget_mod3 : (c_v + 3 ^ s * A₁) % 3 ≠ 0 := by
    have h3dvd_pow : 3 ∣ 3 ^ (v + 1) := dvd_pow_self 3 (by omega)
    have hcv_m3 : c_v % 3 = z₀ % 3 := by
      have h := hcv_mod3v1.of_dvd h3dvd_pow
      exact h
    have h3s_dvd : 3 ∣ 3 ^ s * A₁ := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) A₁
    have h3s_m3 : (3 ^ s * A₁) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3s_dvd
    omega
  have hz₀_mod_m3 : (z₀ % 3 ^ (s + g)) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hz₀
  have htgt_mod_m3 : ((c_v + 3 ^ s * A₁) % 3 ^ (s + g)) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact htarget_mod3
  rcases two_primitive_root_three_pow hsg_pos (Nat.mod_lt _ h3sg_pos) hz₀_mod_m3 with ⟨a_exp, ha_lt, ha_eq⟩
  rcases two_primitive_root_three_pow hsg_pos (Nat.mod_lt _ h3sg_pos) htgt_mod_m3 with ⟨b_exp, hb_lt, hb_eq⟩
  let m_A : ℕ := 2 * 3 ^ (s + g - 1)
  have hmA_pos : 1 ≤ m_A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  let N₀ : ℕ := (b_exp + m_A - a_exp) % m_A
  have hN₀_mod : 2 ^ N₀ * z₀ ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ (s + g)] := by
    have ha_mod : 2 ^ a_exp ≡ z₀ [MOD 3 ^ (s + g)] := by
      change 2 ^ a_exp % 3 ^ (s + g) = z₀ % 3 ^ (s + g); exact ha_eq
    have hb_mod : 2 ^ b_exp ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ (s + g)] := by
      change 2 ^ b_exp % 3 ^ (s + g) = (c_v + 3 ^ s * A₁) % 3 ^ (s + g); exact hb_eq
    have hNa_mod : N₀ + a_exp ≡ b_exp [MOD m_A] := by
      have hsum : b_exp + m_A - a_exp + a_exp = b_exp + m_A := by omega
      calc
        N₀ + a_exp ≡ (b_exp + m_A - a_exp) + a_exp [MOD m_A] :=
          Nat.ModEq.add_right a_exp (Nat.mod_modEq _ m_A)
        _ = b_exp + m_A := hsum
        _ ≡ b_exp + 0 [MOD m_A] := Nat.ModEq.add_left b_exp (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
        _ = b_exp := by rw [add_zero]
    have hpow_Na : 2 ^ (N₀ + a_exp) ≡ 2 ^ b_exp [MOD 3 ^ (s + g)] := by
      have htot := two_pow_totient_three_pow hsg_pos
      have hdiv1 : N₀ + a_exp = m_A * ((N₀ + a_exp) / m_A) + (N₀ + a_exp) % m_A :=
        (Nat.div_add_mod _ m_A).symm
      have hdiv2 : b_exp = m_A * (b_exp / m_A) + b_exp % m_A := (Nat.div_add_mod _ m_A).symm
      have h1 : 2 ^ (N₀ + a_exp) ≡ 2 ^ ((N₀ + a_exp) % m_A) [MOD 3 ^ (s + g)] := by
        conv_lhs => rw [hdiv1, pow_add, pow_mul]
        have hq : (2 ^ m_A) ^ ((N₀ + a_exp) / m_A) ≡ 1 [MOD 3 ^ (s + g)] := by
          simpa [one_pow] using htot.pow _
        simpa [one_mul] using hq.mul_right _
      have h2 : 2 ^ b_exp ≡ 2 ^ (b_exp % m_A) [MOD 3 ^ (s + g)] := by
        conv_lhs => rw [hdiv2, pow_add, pow_mul]
        have hq : (2 ^ m_A) ^ (b_exp / m_A) ≡ 1 [MOD 3 ^ (s + g)] := by
          simpa [one_pow] using htot.pow _
        simpa [one_mul] using hq.mul_right _
      have hrem_eq : (N₀ + a_exp) % m_A = b_exp % m_A := hNa_mod
      rw [hrem_eq] at h1
      exact h1.trans h2.symm
    calc
      2 ^ N₀ * z₀ ≡ 2 ^ N₀ * 2 ^ a_exp [MOD 3 ^ (s + g)] := Nat.ModEq.mul_left _ ha_mod.symm
      _ = 2 ^ (N₀ + a_exp) := (pow_add 2 N₀ a_exp).symm
      _ ≡ 2 ^ b_exp [MOD 3 ^ (s + g)] := hpow_Na
      _ ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ (s + g)] := hb_mod
  have h23v_dvd_N₀ : 2 * 3 ^ v ∣ N₀ := by
    have hdvd_v1 : 3 ^ (v + 1) ∣ 3 ^ (s + g) := Nat.pow_dvd_pow 3 (by omega)
    have hred := hN₀_mod.of_dvd hdvd_v1
    have h3s_zero : 3 ^ s * A₁ ≡ 0 [MOD 3 ^ (v + 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) A₁)
    have h2N₀z : 2 ^ N₀ * z₀ ≡ 1 * z₀ [MOD 3 ^ (v + 1)] := by
      rw [one_mul]
      calc
        2 ^ N₀ * z₀ ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ (v + 1)] := hred
        _ ≡ c_v + 0 [MOD 3 ^ (v + 1)] := Nat.ModEq.add_left c_v h3s_zero
        _ = c_v := by rw [add_zero]
        _ ≡ z₀ [MOD 3 ^ (v + 1)] := hcv_mod3v1
    have hcop_z : Nat.Coprime z₀ (3 ^ (v + 1)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro hdvd; exact hz₀ (Nat.mod_eq_zero_of_dvd hdvd)
    have h2N₀_one : 2 ^ N₀ ≡ 1 [MOD 3 ^ (v + 1)] :=
      Nat.ModEq.cancel_right_of_coprime hcop_z.symm h2N₀z
    simpa using two_pow_mod_three_pow_eq_one_dvd (k := v + 1) (by omega) h2N₀_one
  -- Prove `D = Nat.gcd m_A E_Q ∣ 2 * 3^v ∣ N₀`.
  let D : ℕ := Nat.gcd m_A E_Q
  have hD_pos : 1 ≤ D := Nat.gcd_pos_of_pos_left E_Q hmA_pos
  have hD_dvd_23v : D ∣ 2 * 3 ^ v := by
    have hcop23 : Nat.Coprime 2 (3 ^ (s + g - 1)) := (by decide : Nat.Coprime 2 3).pow_right _
    have hD_split : D = Nat.gcd 2 E_Q * Nat.gcd (3 ^ (s + g - 1)) E_Q := by
      dsimp only [D, m_A]
      rw [Nat.gcd_comm (2 * 3 ^ (s + g - 1)) E_Q, Nat.gcd_comm 2 E_Q, Nat.gcd_comm (3 ^ (s + g - 1)) E_Q]
      exact hcop23.gcd_mul E_Q
    have h1 : Nat.gcd 2 E_Q ∣ 2 := Nat.gcd_dvd_left 2 E_Q
    have h2 : Nat.gcd (3 ^ (s + g - 1)) E_Q ∣ 3 ^ v := by
      rw [← hEQ_eq, Nat.gcd_comm]
      have hcopE3 : Nat.Coprime E' (3 ^ (s + g - 1)) := hcop3E'.symm.pow_right _
      rw [hcopE3.gcd_mul_right_cancel (3 ^ v)]
      exact Nat.gcd_dvd_left _ _
    rw [hD_split]
    exact Nat.mul_dvd_mul h1 h2
  have hD_dvd_N₀ : D ∣ N₀ := dvd_trans hD_dvd_23v h23v_dvd_N₀
  have hcop_div : Nat.Coprime (E_Q / D) (m_A / D) := by
    have h := Nat.coprime_div_gcd_div_gcd (m := m_A) (n := E_Q) hD_pos
    exact h.symm
  have hmAD_pos : 1 ≤ m_A / D := Nat.div_pos (Nat.le_of_dvd hmA_pos (Nat.gcd_dvd_left m_A E_Q)) hD_pos
  rcases exists_mul_modEq_of_coprime hmAD_pos hcop_div (c := N₀ / D) with ⟨k_crt, hk_crt⟩
  let N_base : ℕ := E_Q * k_crt
  have hNbase_mod : N_base ≡ N₀ [MOD m_A] := by
    have hmul : D * (E_Q / D * k_crt) ≡ D * (N₀ / D) [MOD D * (m_A / D)] := by
      change (D * (E_Q / D * k_crt)) % (D * (m_A / D)) = (D * (N₀ / D)) % (D * (m_A / D))
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (D * ·) hk_crt
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m_A E_Q),
      Nat.mul_div_cancel' hD_dvd_N₀, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m_A E_Q)] at hmul
    exact hmul
  let L_step : ℕ := (m_A / D) * E_Q
  have hLstep_pos : 1 ≤ L_step := Nat.mul_pos hmAD_pos hEQ_pos
  have hmA_dvd_Lstep : m_A ∣ L_step := by
    dsimp only [L_step]
    have h1 : m_A = (m_A / D) * D := (Nat.div_mul_cancel (Nat.gcd_dvd_left m_A E_Q)).symm
    conv_lhs => rw [h1]
    exact Nat.mul_dvd_mul_left (m_A / D) (Nat.gcd_dvd_right m_A E_Q)
  have hEQ_dvd_Lstep : E_Q ∣ L_step := dvd_mul_left E_Q (m_A / D)
  let N : ℕ := N_base + L_step * (d_last + c_v + 3 ^ s * A₁ + 1)
  have hN_gt : d_last + c_v + 3 ^ s * A₁ < N := by
    have h1 : d_last + c_v + 3 ^ s * A₁ + 1 ≤ L_step * (d_last + c_v + 3 ^ s * A₁ + 1) :=
      Nat.le_mul_of_pos_left _ hLstep_pos
    dsimp only [N]; omega
  have hd_lt_N : ∀ i : Fin s, d i < N := fun i => lt_of_le_of_lt (hd_le_last i) (by omega)
  have hcv_lt_2N : c_v + 3 ^ s * A₁ < 2 ^ N := lt_trans (by omega) Nat.lt_two_pow_self
  have hN_mod_mA : N ≡ N₀ [MOD m_A] := by
    dsimp only [N]
    have h0 : L_step * (d_last + c_v + 3 ^ s * A₁ + 1) ≡ 0 [MOD m_A] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hmA_dvd_Lstep _)
    simpa [add_zero] using hNbase_mod.add h0
  have hEQ_dvd_N : E_Q ∣ N :=
    dvd_add (dvd_mul_right E_Q k_crt) (dvd_mul_of_dvd_left hEQ_dvd_Lstep _)
  -- Verify `2^N * z₀ ≡ c_v + 3^s * A₁` modulo BOTH `3^(s + g)` and `Q`, hence modulo `M_tot`.
  have h2N_mod_3sg : 2 ^ N * z₀ ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ (s + g)] := by
    have htot := two_pow_totient_three_pow hsg_pos
    have hdiv1 : N = m_A * (N / m_A) + N % m_A := (Nat.div_add_mod N m_A).symm
    have hdiv2 : N₀ = m_A * (N₀ / m_A) + N₀ % m_A := (Nat.div_add_mod N₀ m_A).symm
    have h1 : 2 ^ N ≡ 2 ^ (N % m_A) [MOD 3 ^ (s + g)] := by
      conv_lhs => rw [hdiv1, pow_add, pow_mul]
      have hq : (2 ^ m_A) ^ (N / m_A) ≡ 1 [MOD 3 ^ (s + g)] := by
        simpa [one_pow] using htot.pow _
      simpa [one_mul] using hq.mul_right _
    have h2 : 2 ^ N₀ ≡ 2 ^ (N₀ % m_A) [MOD 3 ^ (s + g)] := by
      conv_lhs => rw [hdiv2, pow_add, pow_mul]
      have hq : (2 ^ m_A) ^ (N₀ / m_A) ≡ 1 [MOD 3 ^ (s + g)] := by
        simpa [one_pow] using htot.pow _
      simpa [one_mul] using hq.mul_right _
    have hrem : N % m_A = N₀ % m_A := hN_mod_mA
    rw [hrem] at h1
    exact ((h1.trans h2.symm).mul_right z₀).trans hN₀_mod
  have h2N_mod_Q : 2 ^ N * z₀ ≡ c_v + 3 ^ s * A₁ [MOD Q] := by
    rcases hEQ_dvd_N with ⟨qN, hqN⟩
    have h2N_one : 2 ^ N ≡ 1 [MOD Q] := by
      rw [hqN, mul_comm]; exact two_pow_modEq_one_of_totient hQ2 qN
    have h3s_one : 3 ^ s ≡ 1 [MOD Q] := three_pow_modEq_one_of_totient hQ3 (v + 1 + Q)
    calc
      2 ^ N * z₀ ≡ 1 * z₀ [MOD Q] := h2N_one.mul_right z₀
      _ = z₀ := one_mul z₀
      _ ≡ c_v + A₁ [MOD Q] := hcv_modQ.symm
      _ = c_v + 1 * A₁ := by rw [one_mul]
      _ ≡ c_v + 3 ^ s * A₁ [MOD Q] := Nat.ModEq.add_left c_v (h3s_one.symm.mul_right A₁)
  have hcop_3sg_Q : Nat.Coprime (3 ^ (s + g)) Q := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hdvd; exact hQ3 (Nat.mod_eq_zero_of_dvd hdvd)
  have h2N_mod_Mtot : 2 ^ N * z₀ ≡ c_v + 3 ^ s * A₁ [MOD M_tot] := by
    rw [hM_tot_eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_3sg_Q).mp ⟨h2N_mod_3sg, h2N_mod_Q⟩
  refine ⟨N, c_v, hcv_lt_2N, fun z hz1 hz_mod => ?_⟩
  have h2Nz_gt : c_v + 3 ^ s * A₁ < 2 ^ N * z :=
    lt_of_lt_of_le hcv_lt_2N (Nat.le_mul_of_pos_right _ hz1)
  have hz_modEq : z ≡ z₀ [MOD M_tot] := hz_mod
  have h2Nz_mod : 2 ^ N * z ≡ c_v + 3 ^ s * A₁ [MOD M_tot] :=
    (hz_modEq.mul_left (2 ^ N)).trans h2N_mod_Mtot
  have hdvd_diff : M_tot ∣ 2 ^ N * z - (c_v + 3 ^ s * A₁) :=
    (Nat.modEq_iff_dvd' (le_of_lt h2Nz_gt)).mp h2Nz_mod.symm
  set t := (2 ^ N * z - (c_v + 3 ^ s * A₁)) / M_tot
  have hM_tot_pos : 1 ≤ M_tot := Nat.mul_pos (Nat.pow_pos (by decide)) hM_pos
  have hMt_eq : M_tot * t = 2 ^ N * z - (c_v + 3 ^ s * A₁) :=
    Nat.mul_div_cancel' hdvd_diff
  have hMt_add : M_tot * t + (c_v + 3 ^ s * A₁) = 2 ^ N * z := by omega
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 => by
    rw [ht0, mul_zero] at hMt_eq; omega
  have ht_le : t ≤ 2 ^ N * z := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have haff_eq : 2 ^ N * z = 3 ^ s * (A₁ + M * t) + monksWordConst s d := by
    dsimp only [c_v, M_tot] at hMt_add
    linarith
  exact ⟨ht1, ht_le, hMt_add, compIter_eq_of_two_pow_mul_eq hd_mono hd_lt_N haff_eq⟩

/-- **Theorem 1.5 (Monks 2006 — Exact Constructive Forward-Orbit Intersection)**:
for EVERY `A : ℕ`, `B ≥ 1` (zero coprimality!), and EVERY `m ≥ 1`, there exist `t ≥ 1`, `j`, `k`
such that `collatzIter j (A + B * t) = collatzIter k m`. -/
theorem monks_ap_hits_forward_orbit (A B : ℕ) (hB : 1 ≤ B) (m : ℕ) (hm : 1 ≤ m) :
    ∃ t j k : ℕ, 1 ≤ t ∧ collatzIter j (A + B * t) = collatzIter k m := by
  set e := twoVal B
  set B_odd := stripTwos B
  have hB_eq : 2 ^ e * B_odd = B := twoVal_mul_stripTwos B
  have hB_odd_m2 : B_odd % 2 = 1 := stripTwos_mod_two (by omega)
  set A₁ := compIter e A
  set M := 3 ^ compOddCount e A * B_odd
  have hM_odd : M % 2 = 1 := by
    have h3 : 3 ^ compOddCount e A % 2 = 1 := by
      induction compOddCount e A with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    dsimp only [M]; rw [Nat.mul_mod, h3, hB_odd_m2]
  have hst_odd : stripTwos m % 2 = 1 := stripTwos_mod_two (by omega)
  set m₁ := compStep (stripTwos m)
  have hm₁_pos : 1 ≤ m₁ := compStep_pos (stripTwos_pos (by omega))
  have hm₁_mod3 : m₁ % 3 ≠ 0 := by
    have heq : m₁ = (3 * stripTwos m + 1) / 2 := compStep_odd hst_odd
    omega
  rcases monks_odd_modulus_affine_family A₁ M hM_odd m₁ hm₁_mod3 with ⟨N, c_v, _, hfam⟩
  rcases hfam m₁ hm₁_pos rfl with ⟨ht1, _, _, hcompN⟩
  set s_exp := ((M / 3 ^ M.factorization 3).totient.factorization 3 + 1 +
    M / 3 ^ M.factorization 3) * (M / 3 ^ M.factorization 3).totient
  set t₀ := (2 ^ N * m₁ - (c_v + 3 ^ s_exp * A₁)) / (3 ^ s_exp * M)
  have hcomp_e : compIter e (A + B * t₀) = A₁ + M * t₀ := by
    have hBt : A + B * t₀ = A + 2 ^ e * (B_odd * t₀) := by rw [← hB_eq]; ring
    rw [hBt]
    change (compStep^[e]) (A + 2 ^ e * (B_odd * t₀)) = A₁ + M * t₀
    rw [compIter_add_pow_two]
    dsimp only [A₁, M, compIter]; ring
  have hcomp_tot : compIter (N + e) (A + B * t₀) = m₁ := by
    rw [compIter_add, hcomp_e, hcompN]
  have hcol_lhs : collatzIter (N + e + compOddCount (N + e) (A + B * t₀)) (A + B * t₀) = m₁ := by
    rw [collatzIter_compIter, hcomp_tot]
  have hcol_rhs : collatzIter (2 + twoVal m) m = m₁ := by
    rw [collatzIter_add, collatzIter_twoVal, ← compStep_eq_collatzIter_two_of_odd hst_odd]
  exact ⟨t₀, N + e + compOddCount (N + e) (A + B * t₀), 2 + twoVal m, ht1,
    hcol_lhs.trans hcol_rhs.symm⟩

/-- Full `collatzIter`-invariance of a predicate `P : ℕ → Prop`. -/
def IsCollatzInvariant (P : ℕ → Prop) : Prop :=
  ∀ k n : ℕ, P (collatzIter k n) ↔ P n

/-- **Corollary 1.6(1) (Monks 2006 — Strong Sufficiency of Every AP `A + B ℕ`)**:
for every `A : ℕ`, `B ≥ 1`, and every `IsCollatzInvariant P`, if `P` holds on all positive
elements of `A + B ℕ`, then `P` holds on all positive integers. -/
theorem monks_ap_strongly_sufficient (A B : ℕ) (hB : 1 ≤ B) {P : ℕ → Prop}
    (hinv : IsCollatzInvariant P)
    (hAP : ∀ n : ℕ, 0 < A + B * n → P (A + B * n)) :
    ∀ m : ℕ, 0 < m → P m := by
  intro m hm
  rcases monks_ap_hits_forward_orbit A B hB m hm with ⟨t, j, k, ht1, hhit⟩
  have hpos : 0 < A + B * t := by nlinarith
  have hPt : P (A + B * t) := hAP t hpos
  have hPj : P (collatzIter j (A + B * t)) := (hinv j (A + B * t)).mpr hPt
  rw [hhit] at hPj
  exact (hinv k m).mp hPj

/-- **Corollary 1.6(2) (Monks 2006 — Sufficiency for `CollatzConjecture`)**:
proving `ReachesOne` on any single arithmetic progression `A + B ℕ` (`B ≥ 1`) proves full `CollatzConjecture`. -/
theorem monks_ap_sufficient_collatz (A B : ℕ) (hB : 1 ≤ B)
    (hAP : ∀ n : ℕ, 0 < A + B * n → ReachesOne (A + B * n)) :
    CollatzConjecture :=
  monks_ap_strongly_sufficient A B hB reachesOne_collatzIter_iff hAP

/-- **Corollary 1.6(3) (Monks 2006 — Sufficiency for `NoDivergentOrbits`)**. -/
theorem monks_ap_sufficient_no_divergence (A B : ℕ) (hB : 1 ≤ B)
    (hAP : ∀ n : ℕ, 0 < A + B * n → ¬ DivergentOrbit (A + B * n)) :
    ∀ m : ℕ, 0 < m → ¬ DivergentOrbit m :=
  monks_ap_strongly_sufficient A B hB (fun k n => not_congr (divergentOrbit_collatzIter_iff k n)) hAP

/-- **Corollary 1.6(4) (Monks 2006 — Sufficiency for `NoNontrivialCycles`)**. -/
theorem monks_ap_sufficient_no_nontrivial_cycles (A B : ℕ) (hB : 1 ≤ B)
    (hAP : ∀ n : ℕ, 0 < A + B * n → ¬ ReachesNontrivialCycle (A + B * n)) :
    ∀ m : ℕ, 0 < m → ¬ ReachesNontrivialCycle m := by
  have hinv : IsCollatzInvariant (fun n => ¬ ReachesNontrivialCycle n) := by
    intro k n
    dsimp only
    rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
      reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
      isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]
  exact monks_ap_strongly_sufficient A B hB hinv hAP

/-- **Corollary 1.6(4b) (Monks 2006 — Sufficiency for `IsBoundedOrbit`)**. -/
theorem monks_ap_sufficient_bounded (A B : ℕ) (hB : 1 ≤ B)
    (hAP : ∀ n : ℕ, 0 < A + B * n → IsBoundedOrbit (A + B * n)) :
    ∀ m : ℕ, 0 < m → IsBoundedOrbit m :=
  monks_ap_strongly_sufficient A B hB isBoundedOrbit_collatzIter_iff hAP

/-- **Corollary 1.6(5) (`2`-Adic Clopen-Ball Strong Sufficiency)**:
every nonempty `2`-adic clopen ball `(b + 2^k ℤ_[2]) ∩ ℕ_{>0}` is strongly sufficient
for every `collatzIter`-invariant predicate `P`. -/
theorem twoAdic_ball_strongly_sufficient (b : ℤ_[2]) (k : ℕ) {P : ℕ → Prop}
    (hinv : IsCollatzInvariant P)
    (hball : ∀ n : ℕ, 0 < n → (2 : ℤ_[2]) ^ k ∣ ((n : ℤ_[2]) - b) → P n) :
    ∀ m : ℕ, 0 < m → P m := by
  refine monks_ap_strongly_sufficient (b.appr k) (2 ^ k) (Nat.two_pow_pos k) hinv ?_
  intro n hpos
  refine hball (b.appr k + 2 ^ k * n) hpos ?_
  have hsub : ((b.appr k + 2 ^ k * n : ℕ) : ℤ_[2]) - b =
      -(b - (b.appr k : ℤ_[2])) + (2 : ℤ_[2]) ^ k * (n : ℤ_[2]) := by
    push_cast; ring
  rw [hsub]
  exact dvd_add (dvd_neg.mpr (two_dvd_sub_appr b k)) (dvd_mul_right _ _)

/-- Every nonempty `2`-adic clopen ball `(b + 2^k ℤ_[2]) ∩ ℕ_{>0}` is sufficient for `CollatzConjecture`. -/
theorem twoAdic_ball_sufficient_collatz (b : ℤ_[2]) (k : ℕ)
    (hball : ∀ n : ℕ, 0 < n → (2 : ℤ_[2]) ^ k ∣ ((n : ℤ_[2]) - b) → ReachesOne n) :
    CollatzConjecture :=
  twoAdic_ball_strongly_sufficient b k reachesOne_collatzIter_iff hball

end MonksCore

/-!
## 3. Arbitrarily Sparse Odd Strongly Sufficient Sets
-/

section SparseSufficient

open scoped Classical

private theorem two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    rw [hpow, Nat.mul_mod, ih]

private theorem collatzIter_two_pow_mul (t y : ℕ) : collatzIter t (2 ^ t * y) = y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_even (by omega),
      Nat.mul_div_cancel_left _ (by decide)]
    exact ih y

/-- Construct an odd integer `x = (2^(2k+1) * compStep(stripTwos m) - 1) / 3` hitting the orbit of `m`. -/
private theorem odd_witness_props {m k : ℕ} (hm : 1 ≤ m) :
    let x := (2 ^ (2 * k + 1) * compStep (stripTwos m) - 1) / 3
    1 ≤ x ∧ x % 2 = 1 ∧ 2 ^ (2 * k) ≤ x ∧
    collatzIter (2 * k + 2) x = collatzIter (2 + twoVal m) m := by
  intro x
  have hst_odd : stripTwos m % 2 = 1 := stripTwos_mod_two (by omega)
  have hst_pos : 1 ≤ stripTwos m := stripTwos_pos (by omega)
  set m₁ := compStep (stripTwos m)
  have hm₁_eq : m₁ = (3 * stripTwos m + 1) / 2 := compStep_odd hst_odd
  have hm₁_ge2 : 2 ≤ m₁ := by omega
  have hm₁_mod3 : m₁ % 3 = 2 := by omega
  have hpow_mod3 : 2 ^ (2 * k + 1) % 3 = 2 := two_pow_odd_mod_three k
  have hprod_mod3 : (2 ^ (2 * k + 1) * m₁) % 3 = 1 := by
    rw [Nat.mul_mod, hpow_mod3, hm₁_mod3]
  have hpow_ge2 : 2 ≤ 2 ^ (2 * k + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow (2 * k) 2 (by decide); omega
  have h3x : 3 * x + 1 = 2 ^ (2 * k + 1) * m₁ := by
    have hprod_ge1 : 1 ≤ 2 ^ (2 * k + 1) * m₁ := Nat.mul_pos (by omega) (by omega)
    change 3 * ((2 ^ (2 * k + 1) * m₁ - 1) / 3) + 1 = 2 ^ (2 * k + 1) * m₁
    omega
  have hpow_even : (2 ^ (2 * k + 1) * m₁) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁)
  have hx_odd : x % 2 = 1 := by omega
  have hx_pos : 1 ≤ x := by omega
  have hx_lb : 2 ^ (2 * k) ≤ x := by
    have h1 : 2 ^ (2 * k + 1) * m₁ = 2 * 2 ^ (2 * k) * m₁ := by rw [pow_succ]; ring
    have h2 : 4 * 2 ^ (2 * k) ≤ 2 ^ (2 * k + 1) * m₁ := by rw [h1]; nlinarith
    have h3 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by decide)
    omega
  have hcol_x : collatzIter (2 * k + 2) x = m₁ := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, collatzIter_succ,
      collatzStep_odd hx_odd, h3x, collatzIter_two_pow_mul]
  have hcol_m : collatzIter (2 + twoVal m) m = m₁ := by
    rw [collatzIter_add, collatzIter_twoVal, ← compStep_eq_collatzIter_two_of_odd hst_odd]
  exact ⟨hx_pos, hx_odd, hx_lb, hcol_x.trans hcol_m.symm⟩

/-- **Theorem 1.7 (`exists_odd_strongly_sufficient_le_bound`)**:
for EVERY diverging function `g : ℕ → ℝ`, there exists a set `S : Set ℕ` of odd positive
integers that is strongly sufficient (`∀ m > 0, ∃ x ∈ S, ∃ j k, collatzIter j x = collatzIter k m`)
and obeys `|S ∩ [1, X]| ≤ g X` for all sufficiently large `X`. -/
theorem exists_odd_strongly_sufficient_le_bound {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ,
      (∀ x ∈ S, 0 < x ∧ x % 2 = 1) ∧
      (∀ m : ℕ, 0 < m → ∃ x ∈ S, ∃ j k : ℕ, collatzIter j x = collatzIter k m) ∧
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ S)).card : ℝ) ≤ g X := by
  classical
  -- For each `m : ℕ`, pick `N_m` such that `∀ X ≥ N_m, (m : ℝ) ≤ g X`.
  have hexN : ∀ m : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (m : ℝ) ≤ g X := fun m => by
    have h := (Filter.tendsto_atTop_atTop.mp hg) (m : ℝ)
    exact h
  let Nseq : ℕ → ℕ := fun m => Classical.choose (hexN m)
  have hNseq : ∀ m X : ℕ, Nseq m ≤ X → (m : ℝ) ≤ g X :=
    fun m => Classical.choose_spec (hexN m)
  -- Recursively define strictly increasing odd witnesses `xSeq (m + 1) > max (Nseq (m + 1)) (xSeq m)`.
  let xSeq : ℕ → ℕ := Nat.rec 0 (fun m prev =>
    let k := max (Nseq (m + 1)) prev + 1
    (2 ^ (2 * k + 1) * compStep (stripTwos (m + 1)) - 1) / 3)
  have hx_step : ∀ m : ℕ,
      let k := max (Nseq (m + 1)) (xSeq m) + 1
      xSeq (m + 1) = (2 ^ (2 * k + 1) * compStep (stripTwos (m + 1)) - 1) / 3 := fun _ => rfl
  have hx_gt : ∀ m : ℕ, max (Nseq (m + 1)) (xSeq m) < xSeq (m + 1) := by
    intro m
    set k := max (Nseq (m + 1)) (xSeq m) + 1
    have hp := odd_witness_props (m := m + 1) (k := k) (Nat.succ_pos m)
    have hlt2 : k < 2 ^ (2 * k) := by
      have h1 : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
      omega
    have hle : 2 ^ (2 * k) ≤ xSeq (m + 1) := hp.2.2.1
    omega
  have hx_strict : StrictMono xSeq :=
    strictMono_nat_of_lt_succ fun m => lt_of_le_of_lt (le_max_right _ _) (hx_gt m)
  let S : Set ℕ := Set.range (fun m : ℕ => xSeq (m + 1))
  refine ⟨S, ?_, ?_, max (xSeq 1) (Nseq 0), fun X hX => ?_⟩
  · intro x hx
    rcases hx with ⟨m, rfl⟩
    have hp := odd_witness_props (m := m + 1) (k := max (Nseq (m + 1)) (xSeq m) + 1) (Nat.succ_pos m)
    exact ⟨hp.1, hp.2.1⟩
  · intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hp := odd_witness_props (m := m' + 1) (k := max (Nseq (m' + 1)) (xSeq m') + 1) (Nat.succ_pos m')
    exact ⟨xSeq (m' + 1), ⟨m', rfl⟩, 2 * (max (Nseq (m' + 1)) (xSeq m') + 1) + 2,
      2 + twoVal (m' + 1), hp.2.2.2⟩
  · set F := (Finset.Icc 1 X).filter (fun n : ℕ => n ∈ S)
    set r := F.card
    by_cases hr0 : r = 0
    · rw [hr0, Nat.cast_zero]
      simpa using hNseq 0 X (le_trans (le_max_right _ _) hX)
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hxr_le : xSeq r ≤ X := by
        apply Nat.le_of_not_lt
        intro hgt
        -- Every `n ∈ F` is `xSeq (m + 1) ≤ X < xSeq r`, hence `m < r - 1`, giving `F.card ≤ r - 1`.
        have hsub : F ⊆ (Finset.range (r - 1)).image (fun m => xSeq (m + 1)) := by
          intro n hn
          simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
          rcases hn.2 with ⟨m, rfl⟩
          rw [Finset.mem_image]
          refine ⟨m, Finset.mem_range.mpr ?_, rfl⟩
          have hlt : xSeq (m + 1) < xSeq r := lt_of_le_of_lt hn.1.2 hgt
          have hmlt : m + 1 < r := hx_strict.lt_iff_lt.mp hlt
          omega
        have hle := le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by rw [Finset.card_range]))
        omega
      have hNr_lt : Nseq r < xSeq r := by
        obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hr']
        exact lt_of_le_of_lt (le_max_left _ _) (hx_gt r')
      exact hNseq r X (le_trans (le_of_lt hNr_lt) hxr_le)

/-- Corollary: for any `f : ℕ → ℝ` with `X / f(X) → ∞`, there exists an odd strongly sufficient
set `S` with `|S ∩ [1, X]| ≤ X / f(X)` for all sufficiently large `X`. -/
theorem exists_odd_strongly_sufficient_div_f {f : ℕ → ℝ}
    (hf : Filter.Tendsto (fun X : ℕ => (X : ℝ) / f X) Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ,
      (∀ x ∈ S, 0 < x ∧ x % 2 = 1) ∧
      (∀ m : ℕ, 0 < m → ∃ x ∈ S, ∃ j k : ℕ, collatzIter j x = collatzIter k m) ∧
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ S)).card : ℝ) ≤ (X : ℝ) / f X :=
  exists_odd_strongly_sufficient_le_bound hf

/-- Explicit computable `O(√(log X))` odd strongly sufficient sequence. -/
def explicitSublogWitness (m : ℕ) : ℕ :=
  (2 ^ (2 * (m ^ 2 + 1) + 1) * compStep (stripTwos m) - 1) / 3

/-- **Explicit Computable `O(√(log X))` Odd Strongly Sufficient Set**:
every `explicitSublogWitness m` (`m ≥ 1`) is odd, hits the forward orbit of `m`, and the set
of witnesses in `[1, X]` has cardinality at most `Nat.sqrt (Nat.log 2 X) + 1`. -/
theorem explicit_sublog_odd_strongly_sufficient :
    (∀ m : ℕ, 1 ≤ m → 0 < explicitSublogWitness m ∧ explicitSublogWitness m % 2 = 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      collatzIter (2 * (m ^ 2 + 1) + 2) (explicitSublogWitness m) = collatzIter (2 + twoVal m) m) ∧
    (∀ X : ℕ, 1 ≤ X →
      ((Finset.Icc 1 X).filter
        (fun n : ℕ => ∃ m : ℕ, 1 ≤ m ∧ n = explicitSublogWitness m)).card ≤
      Nat.sqrt (Nat.log 2 X) + 1) := by
  classical
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun X hX => ?_⟩
  · have hp := odd_witness_props (m := m) (k := m ^ 2 + 1) hm
    exact ⟨hp.1, hp.2.1⟩
  · exact (odd_witness_props (m := m) (k := m ^ 2 + 1) hm).2.2.2
  · have hsub :
        (Finset.Icc 1 X).filter (fun n : ℕ => ∃ m : ℕ, 1 ≤ m ∧ n = explicitSublogWitness m) ⊆
        (Finset.Icc 1 (Nat.sqrt (Nat.log 2 X))).image explicitSublogWitness := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨m, hm1, rfl⟩
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, ?_⟩, rfl⟩
      have hp := odd_witness_props (m := m) (k := m ^ 2 + 1) hm1
      have h2m2 : 2 ^ (m ^ 2) ≤ X := by
        have h1 : 2 ^ (m ^ 2) ≤ 2 ^ (2 * (m ^ 2 + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans h1 (le_trans hp.2.2.1 hn.1.2)
      have hlog : m ^ 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) h2m2
      exact Nat.le_sqrt.mpr (by simpa [sq] using hlog)
    calc
      ((Finset.Icc 1 X).filter
          (fun n : ℕ => ∃ m : ℕ, 1 ≤ m ∧ n = explicitSublogWitness m)).card
          ≤ ((Finset.Icc 1 (Nat.sqrt (Nat.log 2 X))).image explicitSublogWitness).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt (Nat.log 2 X))).card := Finset.card_image_le
      _ ≤ Nat.sqrt (Nat.log 2 X) + 1 := by rw [Nat.card_Icc]; omega

end SparseSufficient

/-!
## 4. Sharp Pointwise `X^{213/250}` (`0.852`) Zero-One Power-Law Dichotomy on EVERY AP `A + B ℕ`
-/

/-- The subset of `piStarSet a x` consisting of integers not divisible by `3`. -/
noncomputable def piStarNoThreeSet (a : ℕ) (x : ℝ) : Finset ℕ :=
  (piStarSet a x).filter (fun n : ℕ => n % 3 ≠ 0)

/-- Cardinality of `piStarNoThreeSet a x`. -/
noncomputable def piStarNoThree (a : ℕ) (x : ℝ) : ℕ :=
  (piStarNoThreeSet a x).card

/-- Infimum of `piStarNoThree a (2^y * a)` over all cycle-free roots `a ∈ cycleFreeClass k i`. -/
noncomputable def phiKCycleFreeNoThree (k i : ℕ) (y : ℝ) : ℕ :=
  sInf ((fun a : ℕ => piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i)

section APZeroOne0852

open scoped Classical

private theorem three_mul_pow_sub_one_ms {k : ℕ} (hk : 1 ≤ k) :
    3 * 3 ^ (k - 1) = 3 ^ k := by
  cases k with
  | zero => omega
  | succ m => simp [pow_succ']

private theorem three_mul_pow_sub_two_ms {k : ℕ} (hk : 2 ≤ k) :
    3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h := three_mul_pow_sub_one_ms hk1
  rwa [show k - 1 - 1 = k - 2 by omega] at h

private theorem phiKCycleFreeNoThree_attained {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (y : ℝ) :
    ∃ a ∈ cycleFreeClass k i, piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) = phiKCycleFreeNoThree k i y := by
  have hne : ((fun a : ℕ => piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i).Nonempty :=
    (cycleFreeClass_nonempty hk hi).image _
  rcases Nat.sInf_mem hne with ⟨a, ha, haeq⟩
  exact ⟨a, ha, haeq⟩

private theorem phiKCycleFreeNoThree_le {k i a : ℕ} (ha : a ∈ cycleFreeClass k i) (y : ℝ) :
    phiKCycleFreeNoThree k i y ≤ piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

private theorem phiKCycleFreeNoThree_pos {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ phiKCycleFreeNoThree k i y := by
  rcases phiKCycleFreeNoThree_attained hk hi y with ⟨a, ⟨ha5, hamod, _⟩, haeq⟩
  rw [← haeq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ y * (a : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (Nat.cast_nonneg a)
  have ha3 : a % 3 ≠ 0 := by
    have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd a hdvd, hamod]; omega
  have hmem : a ∈ piStarNoThreeSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    rw [piStarNoThreeSet, Finset.mem_filter]
    refine ⟨?_, ha3⟩
    unfold piStarSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, Nat.le_floor hle⟩, 0, rfl, fun u hu => ?_⟩
    have hu0 : u = 0 := by omega
    subst hu0; simpa using hle
  exact Finset.card_pos.mpr ⟨a, hmem⟩

private theorem ms_piStarSet_subset_of_compIter {a b s : ℕ} {x' x : ℝ}
    (hstep : compIter s b = a) (hxx : x' ≤ x)
    (hprefix : ∀ t ≤ s, (compIter t b : ℝ) ≤ x) :
    piStarSet b x' ⊆ piStarSet a x := by
  intro n hn
  unfold piStarSet at hn ⊢
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨h1, hfl⟩, j, hj, hle⟩
  refine ⟨⟨h1, le_trans hfl (Nat.floor_mono hxx)⟩, s + j, by rw [compIter_add, hj, hstep], fun u hu => ?_⟩
  by_cases huj : u ≤ j
  · exact le_trans (hle u huj) hxx
  · have hsub : u - j + j = u := by omega
    rw [← hsub, compIter_add, hj]
    exact hprefix (u - j) (by omega)

private theorem phiKCycleFreeNoThree_diff_ineq_D2 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    {y : ℝ} (hy : 2 ≤ y) :
    phiKCycleFreeNoThree k (next4 k i) (y - 2) ≤ phiKCycleFreeNoThree k i y := by
  rcases phiKCycleFreeNoThree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  let b0 : ℕ := 4 * a
  have hcomp2 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ms (by omega)
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp2 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two (by omega)]
  have h2eq : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have hsub : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ms_piStarSet_subset_of_compIter hcomp2 (le_of_eq h2eq)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp2]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact le_trans (phiKCycleFreeNoThree_le hb0_mem (y - 2))
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

private theorem phiKCycleFreeNoThree_diff_ineq_D1 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    (hi3 : i % 3 = 0) {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFreeNoThree k (next4 k i) (y - 2) +
        phiKCycleFreeNoThree k (r1 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 2) ≤
        phiKCycleFreeNoThree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ms hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ms hk
  rcases phiKCycleFreeNoThree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 2 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b1 : ℕ := (4 * a - 2) / 3
  have hb1_eq : 3 * b1 = 4 * a - 2 := by dsimp only [b1]; omega
  have hb1_ge5 : 5 ≤ b1 := by omega
  have hb1_even : b1 % 2 = 0 := by omega
  have hb1_half_odd : (b1 / 2) % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hcomp_b1 : compIter 2 b1 = a := by
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even hb1_even, compStep_odd hb1_half_odd]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb1_mod_prev : b1 % 3 ^ (k - 1) = 3 * r1 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi := by omega
    have hb1_form : b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h4a : 4 * a = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by
        calc 4 * a = 4 * (3 ^ k * qa + (3 * (3 * qi) + 2)) := by rw [ha_div, hi_eq]
          _ = 4 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by ring
      omega
    let q4 := (4 * qi) / 3 ^ (k - 2)
    have h4div : 4 * qi = 3 ^ (k - 2) * q4 + r1 k i := by
      simpa [r1, qi, q4] using (Nat.div_add_mod (4 * qi) (3 ^ (k - 2))).symm
    have hb1_full : b1 = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by
      calc b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (3 ^ (k - 2) * q4 + r1 k i) + 2) := by
                rw [hb1_form, h4div]
        _ = 3 ^ (k - 1) * (4 * qa) + (3 * 3 ^ (k - 2)) * q4 + (3 * r1 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (4 * qa) + 3 ^ (k - 1) * q4 + (3 * r1 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by ring
    have hlt_r : 3 * r1 k i + 2 < 3 ^ (k - 1) := by have := r1_lt k i; omega
    rw [hb1_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b1 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b1 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb1_mod_k : b1 % 3 ^ k = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b1 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b1 hdvd, hb1_mod_prev] at hdm
    calc b1 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r1 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r1 k i + 2) := by rw [hpow2]
      _ = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb1_mem : b1 ∈ cycleFreeClass k (r1 k i + j * 3 ^ (k - 2)) :=
    ⟨hb1_ge5, hb1_mod_k, cycleFree_of_compIter hcomp_b1 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le1 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) = (2 : ℝ) ^ y * (3 / 4) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb1R : (3 : ℝ) * (b1 : ℝ) = 4 * (a : ℝ) - 2 := by
      have : 3 * b1 + 2 = 4 * a := by omega
      have hR : ((3 * b1 + 2 : ℕ) : ℝ) = ((4 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ms_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub1 : piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ms_piStarSet_subset_of_compIter hcomp_b1 h2le1
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero]
      have : (b1 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even hb1_even]
      have : ((b1 / 2 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 / 2 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b1]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    unfold piStarSet at hn0 hn1
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn1).2 with ⟨j1, hj1, _⟩
    rcases lt_trichotomy j0 j1 with hlt | rfl | hgt
    · have hd : j1 - j0 = 1 ∨ 2 ≤ j1 - j0 := by omega
      have hstep : compIter (j1 - j0) b0 = b1 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj1]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j1 - j0 = (j1 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j1 - j0) a = a := by
          rw [show j1 - j0 = 2 + (j1 - j0 - 2) by omega, compIter_add, hstep, hcomp_b1]
        exact hcf (j1 - j0) (by omega) hcyc
    · rw [hj0] at hj1; dsimp only [b0] at hj1; omega
    · have hd : j0 - j1 = 1 ∨ 2 ≤ j0 - j1 := by omega
      have hstep : compIter (j0 - j1) b1 = b0 := by
        rw [← hj1, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even hb1_even] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j0 - j1 = (j0 - j1 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b1] at hstep
        have hcyc : compIter (j0 - j1) a = a := by
          rw [show j0 - j1 = 2 + (j0 - j1 - 2) by omega, compIter_add, hstep, hcomp_b0]
        exact hcf (j0 - j1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStarNoThree b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStarNoThree b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ≤
      piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStarNoThree piStarNoThreeSet
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset_filter _ hsub0) (Finset.filter_subset_filter _ hsub1))
  have h1 := phiKCycleFreeNoThree_le hb0_mem (y - 2)
  have h2 := phiKCycleFreeNoThree_le hb1_mem (y + Real.log 3 / Real.log 2 - 2)
  omega

private theorem phiKCycleFreeNoThree_diff_ineq_D3 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    (hi3 : i % 3 = 2) {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFreeNoThree k (next4 k i) (y - 2) +
        phiKCycleFreeNoThree k (r3 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 1) ≤
        phiKCycleFreeNoThree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ms hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ms hk
  rcases phiKCycleFreeNoThree_attained hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 8 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b3 : ℕ := (2 * a - 1) / 3
  have hb3_eq : 3 * b3 = 2 * a - 1 := by dsimp only [b3]; omega
  have hb3_ge5 : 5 ≤ b3 := by omega
  have hb3_odd : b3 % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hcomp_b3 : compIter 1 b3 = a := by
    rw [compIter_succ, compIter_zero, compStep_odd hb3_odd]; omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb3_mod_prev : b3 % 3 ^ (k - 1) = 3 * r3 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi + 2 := by omega
    have hb3_form : b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h2a : 2 * a = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by
        calc 2 * a = 2 * (3 ^ k * qa + (3 * (3 * qi + 2) + 2)) := by rw [ha_div, hi_eq]
          _ = 2 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi + 2) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by ring
      omega
    let q2 := (2 * qi + 1) / 3 ^ (k - 2)
    have h2div : 2 * qi + 1 = 3 ^ (k - 2) * q2 + r3 k i := by
      simpa [r3, qi, q2] using (Nat.div_add_mod (2 * qi + 1) (3 ^ (k - 2))).symm
    have hb3_full : b3 = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by
      calc b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (3 ^ (k - 2) * q2 + r3 k i) + 2) := by
                rw [hb3_form, h2div]
        _ = 3 ^ (k - 1) * (2 * qa) + (3 * 3 ^ (k - 2)) * q2 + (3 * r3 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (2 * qa) + 3 ^ (k - 1) * q2 + (3 * r3 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by ring
    have hlt_r : 3 * r3 k i + 2 < 3 ^ (k - 1) := by have := r3_lt k i; omega
    rw [hb3_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b3 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b3 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb3_mod_k : b3 % 3 ^ k = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b3 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b3 hdvd, hb3_mod_prev] at hdm
    calc b3 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r3 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r3 k i + 2) := by rw [hpow2]
      _ = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb3_mem : b3 ∈ cycleFreeClass k (r3 k i + j * 3 ^ (k - 2)) :=
    ⟨hb3_ge5, hb3_mod_k, cycleFree_of_compIter hcomp_b3 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le3 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) = (2 : ℝ) ^ y * (3 / 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb3R : (3 : ℝ) * (b3 : ℝ) = 2 * (a : ℝ) - 1 := by
      have : 3 * b3 + 1 = 2 * a := by omega
      have hR : ((3 * b3 + 1 : ℕ) : ℝ) = ((2 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ms_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub3 : piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ms_piStarSet_subset_of_compIter hcomp_b3 h2le3
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [compIter_zero]
      have : (b3 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b3 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b3]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn3
    unfold piStarSet at hn0 hn3
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn3).2 with ⟨j3, hj3, _⟩
    rcases lt_trichotomy j0 j3 with hlt | rfl | hgt
    · have hd : j3 - j0 = 1 ∨ 2 ≤ j3 - j0 := by omega
      have hstep : compIter (j3 - j0) b0 = b3 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj3]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j3 - j0 = (j3 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j3 - j0 - 1) a = a := by
          rw [show j3 - j0 - 1 = 1 + (j3 - j0 - 2) by omega, compIter_add, hstep, hcomp_b3]
        exact hcf (j3 - j0 - 1) (by omega) hcyc
    · rw [hj0] at hj3; dsimp only [b0] at hj3; omega
    · have hstep : compIter (j0 - j3) b3 = b0 := by
        rw [← hj3, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      have hsplit : j0 - j3 = (j0 - j3 - 1) + 1 := by omega
      rw [hsplit, compIter_add, hcomp_b3] at hstep
      have hcyc : compIter (j0 - j3 + 1) a = a := by
        rw [show j0 - j3 + 1 = 2 + (j0 - j3 - 1) by omega, compIter_add, hstep, hcomp_b0]
      exact hcf (j0 - j3 + 1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStarNoThree b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStarNoThree b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ≤
      piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStarNoThree piStarNoThreeSet
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset_filter _ hsub0) (Finset.filter_subset_filter _ hsub3))
  have h1 := phiKCycleFreeNoThree_le hb0_mem (y - 2)
  have h2 := phiKCycleFreeNoThree_le hb3_mem (y + Real.log 3 / Real.log 2 - 1)
  omega

private theorem krasikov_lagarias_cycleFreeNoThree_thm21 {k : ℕ} (hk : 2 ≤ k)
    {lam C_max : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      (1 / (4 * C_max)) * c i * lam ^ y ≤ (phiKCycleFreeNoThree k i.val y : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ms hk
  let Δ : ℝ := 1 / (4 * C_max)
  have hΔ_pos : 0 < Δ := by positivity
  have hobs : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
      (phiKCycleFreeNoThree k i'.val y' : ℝ) < Δ * c i' * lam ^ y' → 2 < y' := by
    intro i' y' hy' hlt
    by_contra hle2
    push Not at hle2
    have hlam_y : lam ^ y' ≤ 4 := by
      calc lam ^ y' ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam2 (by norm_num)
        _ = 4 := by norm_num
    have hbound : Δ * c i' * lam ^ y' ≤ 1 := by
      have h1 : Δ * c i' ≤ 1 / 4 := by
        dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hc_le i']
      have hlam_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le y'
      calc Δ * c i' * lam ^ y' ≤ (1 / 4) * lam ^ y' := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ ≤ (1 / 4) * 4 := by linarith
        _ = 1 := by norm_num
    have hphi1 : (1 : ℝ) ≤ (phiKCycleFreeNoThree k i'.val y' : ℝ) := by
      exact_mod_cast phiKCycleFreeNoThree_pos hk i'.isLt hy'
    linarith
  have hα_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  suffices hstrong : ∀ N : ℕ, ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      phiKCycleFreeNoThree k i.val y = N → Δ * c i * lam ^ y ≤ (phiKCycleFreeNoThree k i.val y : ℝ) by
    intro i y hy
    exact hstrong (phiKCycleFreeNoThree k i.val y) i y hy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hno_branch : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
        phiKCycleFreeNoThree k i'.val y' ≤ N → (i'.val % 3 = 0 ∨ i'.val % 3 = 2) →
        ¬ ((phiKCycleFreeNoThree k i'.val y' : ℝ) < Δ * c i' * lam ^ y') := by
      intro i' y' hy' hleN hmod hlt
      have hy2 : 2 < y' := hobs i' y' hy' hlt
      rcases hmod with hm0 | hm2
      · rcases phiKCycleFreeNoThree_diff_ineq_D1 hk i'.isLt hm0 hy2.le with ⟨j, hj, hD1⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i1 : Fin (3 ^ (k - 1)) := ⟨r1 k i'.val + j * 3 ^ (k - 2), by have := r1_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFreeNoThree k i0.val (y' - 2) :=
          phiKCycleFreeNoThree_pos hk i0.isLt (by linarith)
        have hpos1 : 1 ≤ phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) :=
          phiKCycleFreeNoThree_pos hk i1.isLt (by linarith)
        have hD1' : phiKCycleFreeNoThree k i0.val (y' - 2) +
            phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) ≤
            phiKCycleFreeNoThree k i'.val y' := hD1
        have hih0 := ih (phiKCycleFreeNoThree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih1 := ih (phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2)) (by omega)
          i1 (y' + Real.log 3 / Real.log 2 - 2) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ≤ c i1 :=
          liftMin3_le hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ⟨j, hj⟩
        have hD1R : (phiKCycleFreeNoThree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) : ℝ) ≤
            (phiKCycleFreeNoThree k i'.val y' : ℝ) := by exact_mod_cast hD1
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a2 : lam ^ (y' + Real.log 3 / Real.log 2 - 2) =
            lam ^ (Real.log 3 / Real.log 2 - 2) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i1 * lam ^ (y' + Real.log 3 / Real.log 2 - 2) := by
          rw [hpow_m2, hpow_a2]
          have hlam_a2_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 2) * c i1) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a2_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
      · rcases phiKCycleFreeNoThree_diff_ineq_D3 hk i'.isLt hm2 hy2.le with ⟨j, hj, hD3⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i3 : Fin (3 ^ (k - 1)) := ⟨r3 k i'.val + j * 3 ^ (k - 2), by have := r3_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFreeNoThree k i0.val (y' - 2) :=
          phiKCycleFreeNoThree_pos hk i0.isLt (by linarith)
        have hpos3 : 1 ≤ phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) :=
          phiKCycleFreeNoThree_pos hk i3.isLt (by linarith)
        have hD3' : phiKCycleFreeNoThree k i0.val (y' - 2) +
            phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) ≤
            phiKCycleFreeNoThree k i'.val y' := hD3
        have hih0 := ih (phiKCycleFreeNoThree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih3 := ih (phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1)) (by omega)
          i3 (y' + Real.log 3 / Real.log 2 - 1) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ≤ c i3 :=
          liftMin3_le hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ⟨j, hj⟩
        have hD3R : (phiKCycleFreeNoThree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) : ℝ) ≤
            (phiKCycleFreeNoThree k i'.val y' : ℝ) := by exact_mod_cast hD3
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a1 : lam ^ (y' + Real.log 3 / Real.log 2 - 1) =
            lam ^ (Real.log 3 / Real.log 2 - 1) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i3 * lam ^ (y' + Real.log 3 / Real.log 2 - 1) := by
          rw [hpow_m2, hpow_a1]
          have hlam_a1_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 1) * c i3) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a1_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
    intro i y hy hN
    by_contra hlt
    push Not at hlt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact hno_branch i y hy (le_of_eq hN) (Or.inl hm0) hlt
    · have hy2 : 2 < y := hobs i y hy hlt
      let i1 : Fin (3 ^ (k - 1)) := ⟨next4 k i.val, next4_lt k i.val⟩
      have hD2 : phiKCycleFreeNoThree k i1.val (y - 2) ≤ phiKCycleFreeNoThree k i.val y :=
        phiKCycleFreeNoThree_diff_ineq_D2 hk i.isLt hy2.le
      have hD2R : (phiKCycleFreeNoThree k i1.val (y - 2) : ℝ) ≤ (phiKCycleFreeNoThree k i.val y : ℝ) := by
        exact_mod_cast hD2
      have hi_ineq := hineq i
      simp only [hm1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] at hi_ineq
      have hpow_m2 : lam ^ (y - 2) = lam ^ (-2 : ℝ) * lam ^ y := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have hlam_y_nn : 0 ≤ lam ^ y := Real.rpow_nonneg hlam_pos.le y
      have hstep : Δ * c i * lam ^ y ≤ Δ * c i1 * lam ^ (y - 2) := by
        rw [hpow_m2]
        have h1 := mul_le_mul_of_nonneg_left hi_ineq hΔ_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hlam_y_nn
        linarith
      have hi1_mod : i1.val % 3 = 0 := next4_mod_three_of_mod_three_eq_one hk hm1
      exact hno_branch i1 (y - 2) (by linarith) (by omega) (Or.inl hi1_mod)
        (lt_of_le_of_lt hD2R (lt_of_lt_of_le hlt hstep))
    · exact hno_branch i y hy (le_of_eq hN) (Or.inr hm2) hlt

private theorem ms_cert_param_rpow_bounds (cert : KrasikovCert)
    (hparams : cert.checkParams = true) :
    2 ≤ cert.k ∧ 0 < cert.q_lam ∧ cert.q_lam < cert.p_lam ∧ cert.p_lam ≤ 2 * cert.q_lam ∧
    0 < cert.q_a ∧ cert.q_a < cert.p_a ∧ cert.p_a < 2 * cert.q_a ∧ 2 ^ cert.p_a ≤ 3 ^ cert.q_a ∧
    0 < cert.g_den ∧ 0 < cert.W_lhs ∧ 1 ≤ cert.c_min ∧ cert.c_min ≤ cert.c_max ∧
    (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ∧
    (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) ∧
    (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ∧
    (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
  unfold KrasikovCert.checkParams at hparams
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hparams
  rcases hparams with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hq_lam⟩, hlam_gt⟩, hlam_le2⟩, hq_a⟩, hqp_a⟩, hp2q_a⟩, h23⟩,
      hg_den⟩, hW_lhs⟩, hc_min⟩, hc_minmax⟩, hγ_pow⟩, hW4_pow⟩, hW34_pow⟩, hW32_pow⟩
  have hql_pos : (0 : ℝ) < (cert.q_lam : ℝ) := Nat.cast_pos.mpr hq_lam
  have hpl_pos : (0 : ℝ) < (cert.p_lam : ℝ) := Nat.cast_pos.mpr (lt_trans hq_lam hlam_gt)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  have hgd_pos : (0 : ℝ) < (cert.g_den : ℝ) := Nat.cast_pos.mpr hg_den
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam_pos : 0 < lam := div_pos hpl_pos hql_pos
  have hγ_bound : (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam := by
    have hpow : ((2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ))) ^ cert.g_den ≤ lam ^ cert.g_den := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (ne_of_gt hgd_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, le_div_iff₀ (pow_pos hql_pos _)]
      exact_mod_cast hγ_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.g_den : ℝ))
    rw [← Real.rpow_natCast _ cert.g_den, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one,
      ← Real.rpow_natCast lam cert.g_den, ← Real.rpow_mul hlam_pos.le,
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one] at hle
    exact hle
  have hW4_bound : (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hlam_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [lam]
    rw [div_pow, inv_div, div_le_div_iff₀ hWl_pos (pow_pos hpl_pos 2), mul_comm ((cert.q_lam : ℝ) ^ 2)]
    exact_mod_cast hW4_pow
  have hW34_bound : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) := by
    have hpow : ((cert.W_34 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        show -(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)) * (cert.q_a : ℝ) =
          -((2 * cert.q_a - cert.p_a : ℕ) : ℝ) by field_simp [ne_of_gt hqa_pos],
        Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, inv_div, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hpl_pos _)]
      rw [mul_comm ((cert.q_lam : ℝ) ^ _)]
      exact_mod_cast hW34_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  have hW32_bound : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
    have hpow : ((cert.W_32 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        div_mul_cancel₀ _ (ne_of_gt hqa_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hql_pos _)]
      rw [mul_comm ((cert.p_lam : ℝ) ^ _)]
      exact_mod_cast hW32_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  exact ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
    hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩

private theorem ms_cert_checkIdx_extract (cert : KrasikovCert)
    (hk : 2 ≤ cert.k) (hc_min : 1 ≤ cert.c_min)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    (∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2) ∧
    (∀ i : Fin (3 ^ (cert.k - 1)),
      cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val ∧
      TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max ∧
      TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 ≤
        TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
        (if i.val % 3 = 0 then
          TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
        else 0) +
        (if i.val % 3 = 2 then
          TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
        else 0)) := by
  have h3k1_pos : 0 < 3 ^ (cert.k - 1) := Nat.pow_pos (by decide)
  have hnode : ∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2 := by
    have h0 := hidx 0 h3k1_pos
    dsimp only [checkIdx] at h0
    cases htree : cert.cTree with
    | leaf v =>
      have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
      rw [htree, hd_eq, TriTree.get_succ_leaf] at h0
      have hble : Nat.ble cert.c_min 0 = false := by
        cases hb : Nat.ble cert.c_min 0 with
        | true => have := Nat.ble_eq.mp hb; omega
        | false => rfl
      rw [hble] at h0; cases h0
    | node t0 t1 t2 => exact ⟨t0, t1, t2, rfl⟩
  refine ⟨hnode, fun i => ?_⟩
  have hi := hidx i.val i.isLt
  dsimp only [checkIdx] at hi
  cases hlo : Nat.ble cert.c_min (TriTree.get (cert.k - 1) cert.cTree i.val) with
  | false => rw [hlo] at hi; cases hi
  | true =>
    cases hhi : Nat.ble (TriTree.get (cert.k - 1) cert.cTree i.val) cert.c_max with
    | false => rw [hlo, hhi] at hi; cases hi
    | true =>
      rw [hlo, hhi] at hi
      have hc1 : cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val := Nat.ble_eq.mp hlo
      have hc2 : TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max := Nat.ble_eq.mp hhi
      have hlt : TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs <
          (match i.val % 3 with
          | 0 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
          | 2 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
          | _ => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4) :=
        Nat.blt_eq.mp hi
      refine ⟨hc1, hc2, ?_⟩
      have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt

private theorem piStarNoThree_lower_bound_cycleFree_of_cert_forall (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStarNoThree a X : ℝ) := by
  rcases ms_cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
      hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩
  rcases ms_cert_checkIdx_extract cert hk hc_min hidx with ⟨⟨t0, t1, t2, htree⟩, hall⟩
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam1 : (1 : ℝ) < lam := by
    dsimp only [lam]; rw [one_lt_div (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_gt
  have hlam2 : lam ≤ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpa_le_α : (cert.p_a : ℝ) / (cert.q_a : ℝ) ≤ Real.log 3 / Real.log 2 := by
    have h23R : (2 : ℝ) ^ cert.p_a ≤ (3 : ℝ) ^ cert.q_a := by exact_mod_cast h23
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ cert.p_a) h23R
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_div_iff₀ hqa_pos hlog2_pos]
    linarith
  have hW34_α : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := by
    refine le_trans hW34_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((2 * cert.q_a - cert.p_a : ℕ) : ℝ) = 2 * (cert.q_a : ℝ) - (cert.p_a : ℝ) := by
      rw [Nat.cast_sub hp2q_a.le]; push_cast; ring
    rw [hsub, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hqa_pos)]
    linarith
  have hW32_α : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := by
    refine le_trans hW32_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((cert.p_a - cert.q_a : ℕ) : ℝ) = (cert.p_a : ℝ) - (cert.q_a : ℝ) := by
      rw [Nat.cast_sub hqp_a.le]
    rw [hsub, sub_div, div_self (ne_of_gt hqa_pos)]
    linarith
  let cR (i : Fin (3 ^ (cert.k - 1))) : ℝ := (TriTree.get (cert.k - 1) cert.cTree i.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ (cert.k - 2)),
      (TriTree.min3 (cert.k - 1) cert.cTree r.val : ℝ) = liftMin3 hk cR r := by
    intro r
    have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
    have hnat : TriTree.min3 (cert.k - 1) cert.cTree r.val =
        min (TriTree.get (cert.k - 1) cert.cTree r.val)
          (min (TriTree.get (cert.k - 1) cert.cTree (r.val + 3 ^ (cert.k - 2)))
               (TriTree.get (cert.k - 1) cert.cTree (r.val + 2 * 3 ^ (cert.k - 2)))) := by
      rw [htree, hd_eq]
      exact TriTree.min3_eq_min_get (cert.k - 2) t0 t1 t2 r.isLt
    rw [hnat]; unfold liftMin3; dsimp only [cR]; simp only [Nat.cast_min]
  have hineq : ∀ i : Fin (3 ^ (cert.k - 1)),
      cR i ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
    intro i
    have hnat := (hall i).2.2
    have hR0 : ((TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 : ℕ) : ℝ) ≤
        ((TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
          (if i.val % 3 = 0 then TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34 else 0) +
          (if i.val % 3 = 2 then TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32 else 0) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR0
    have h1 := hmin3_eq ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
    have h3 := hmin3_eq ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
    have hR : cR i * (cert.W_lhs : ℝ) ≤
        cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) +
        (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) +
        (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) := by
      dsimp only [cR]
      split_ifs at hR0 ⊢
      · omega
      · rw [← h1]; linarith
      · rw [← h3]; linarith
      · linarith
    have hdiv := div_le_div_of_nonneg_right hR hWl_pos.le
    rw [mul_div_cancel_right₀ _ (ne_of_gt hWl_pos), add_div, add_div] at hdiv
    have ht1 : cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ := by
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hW4_bound (Nat.cast_nonneg _)
    have ht2 : (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW34_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    have ht3 : (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW32_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    linarith
  have hthm21 := krasikov_lagarias_cycleFreeNoThree_thm21 hk hlam1.le hlam2 hC_pos cR
    (fun i => Nat.cast_le.mpr (hall i).2.1) hineq
  intro i hi a ha5 hamod hcf X haX
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  let y : ℝ := Real.log (X / (a : ℝ)) / Real.log 2
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have h2y : (2 : ℝ) ^ y * (a : ℝ) = X := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1),
      div_mul_cancel₀ _ (ne_of_gt ha_pos)]
  have hγ_le_lam : (cert.g_num : ℝ) / (cert.g_den : ℝ) ≤ Real.log lam / Real.log 2 := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hγ_bound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hpow_le : (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam ^ y := by
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
    have hXa_pos : 0 < X / (a : ℝ) := lt_of_lt_of_le zero_lt_one hratio_ge1
    have hlam_y_eq : lam ^ y = (X / (a : ℝ)) ^ (Real.log lam / Real.log 2) := by
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos hXa_pos]
      dsimp only [y]; congr 1; ring
    rw [hlam_y_eq]
    exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hγ_le_lam
  have hphi_le : (phiKCycleFreeNoThree cert.k i y : ℝ) ≤ (piStarNoThree a X : ℝ) := by
    have hnat := phiKCycleFreeNoThree_le (k := cert.k) (i := i) ⟨ha5, hamod, hcf⟩ y
    rw [h2y] at hnat
    exact_mod_cast hnat
  have hphi_lb := hthm21 ⟨i, hi⟩ y hy_nn
  have hc_ge : (cert.c_min : ℝ) ≤ cR ⟨i, hi⟩ := Nat.cast_le.mpr (hall ⟨i, hi⟩).1
  have hfac_le : (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) ≤
      (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hc_ge (by positivity)
  have hrpow_nn : 0 ≤ (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hfac_le hrpow_nn
  have h2 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩)
  exact le_trans h1 (le_trans h2 (le_trans hphi_lb hphi_le))

/-- **Theorem 1.8 (`piStarNoThree_lower_bound_cycleFree_0852`)**:
reusing audited `cert12_checkSubW` with zero new certificates, EVERY cycle-free `a ≥ 5` with
`a % 3 = 2` and EVERY `X ≥ a` satisfies
`(4000 / (4 * 582404)) * (X / a)^(213/250) ≤ piStarNoThree a X`. -/
theorem piStarNoThree_lower_bound_cycleFree_0852 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (4000 : ℝ) / (4 * 582404) * (X / (a : ℝ)) ^ ((213 : ℝ) / 250) ≤ (piStarNoThree a X : ℝ) := by
  have hk : 2 ≤ cert12.k := (ms_cert_param_rpow_bounds cert12 cert12_checkParams).1
  have hidx := checkIdx_forall_of_checkSubW cert12 hk t12_0 t12_1 t12_2 cTree12 wTree12
    rfl rfl cert12_checkZip cert12_checkSubW
  have hcert := piStarNoThree_lower_bound_cycleFree_of_cert_forall cert12 cert12_checkParams hidx
  intro a ha5 ha3 hcf X haX
  let i : ℕ := (a % 531441) / 3
  have hi_lt : i < 177147 := by
    have hlt : a % 531441 < 531441 := Nat.mod_lt a (by decide)
    dsimp only [i]; omega
  have ha_mod3 : (a % 531441) % 3 = 2 := by
    have hdvd : 3 ∣ 531441 := by decide
    rw [Nat.mod_mod_of_dvd a hdvd]; exact ha3
  have hamod : a % 531441 = 3 * i + 2 := by dsimp only [i]; omega
  simpa [cert12] using hcert i hi_lt a ha5 hamod hcf X haX

/-- **Theorem 1.9 (`orbit_invariant_ap_zero_one_0852` — Master Sharp Pointwise `X^{213/250}`
Zero-One Power-Law Dichotomy on EVERY AP `A + B ℕ`)**:
for EVERY `A : ℕ`, EVERY `B ≥ 1` (zero coprimality), and EVERY `collatzIter`-invariant
predicate `P` with `¬ P 1`, if `∃ m > 0, P m`, then there exist `c > 0` and `X₀ : ℕ` such that
for ALL `X ≥ X₀`,
`c * X^(213/250) ≤ #{n ∈ Finset.Icc 1 X | P (A + B * n)}`. -/
theorem orbit_invariant_ap_zero_one_0852 (A B : ℕ) (hB : 1 ≤ B) {P : ℕ → Prop}
    (hinv : IsCollatzInvariant P) (hnot1 : ¬ P 1)
    (hex : ∃ m : ℕ, 0 < m ∧ P m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card : ℝ) := by
  rcases exists_cycleFree_seed_of_collatz_invariant hinv hnot1 hex with ⟨b, hb5, hb3, hcf, hPb⟩
  set e := twoVal B
  set B_odd := stripTwos B
  have hB_eq : 2 ^ e * B_odd = B := twoVal_mul_stripTwos B
  have hB_odd_m2 : B_odd % 2 = 1 := stripTwos_mod_two (by omega)
  set A₁ := compIter e A
  set M := 3 ^ compOddCount e A * B_odd
  have hM_odd : M % 2 = 1 := by
    have h3 : 3 ^ compOddCount e A % 2 = 1 := by
      induction compOddCount e A with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    dsimp only [M]; rw [Nat.mul_mod, h3, hB_odd_m2]
  set g := M.factorization 3
  set Q := M / 3 ^ g
  set E_Q := Q.totient
  set v := E_Q.factorization 3
  set s := (v + 1 + Q) * E_Q
  set M_tot := 3 ^ s * M
  have hM_tot_pos : 1 ≤ M_tot := by
    have hM1 : 1 ≤ M := by omega
    exact Nat.mul_pos (Nat.pow_pos (by decide)) hM1
  -- Collect the uniform finite family of `(N(z₀), c_v(z₀))` over `U = {z₀ < M_tot | z₀ % 3 ≠ 0}`.
  let U : Finset ℕ := (Finset.range M_tot).filter (fun z₀ : ℕ => z₀ % 3 ≠ 0)
  have hU_le : U.card ≤ M_tot := by
    calc U.card ≤ (Finset.range M_tot).card := Finset.card_filter_le _ _
      _ = M_tot := Finset.card_range M_tot
  have hfam_raw := monks_odd_modulus_affine_family A₁ M hM_odd
  let N_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (hfam_raw z₀ hz) else 0
  let cv_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (Classical.choose_spec (hfam_raw z₀ hz)) else 0
  have hfam_spec : ∀ z₀ : ℕ, z₀ % 3 ≠ 0 →
      cv_fn z₀ + 3 ^ s * A₁ < 2 ^ N_fn z₀ ∧
      ∀ z : ℕ, 1 ≤ z → z % M_tot = z₀ % M_tot →
        let t := (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
        1 ≤ t ∧ t ≤ 2 ^ N_fn z₀ * z ∧
        M_tot * t + (cv_fn z₀ + 3 ^ s * A₁) = 2 ^ N_fn z₀ * z ∧
        compIter (N_fn z₀) (A₁ + M * t) = z := by
    intro z₀ hz₀
    have hsp := Classical.choose_spec (Classical.choose_spec (hfam_raw z₀ hz₀))
    simpa [N_fn, cv_fn, hz₀] using hsp
  let C_max : ℕ := U.sup (fun z₀ => 2 ^ N_fn z₀) + 1
  have hCmax_pos : 1 ≤ C_max := Nat.succ_pos _
  have hpow_le_Cmax : ∀ z₀ ∈ U, 2 ^ N_fn z₀ ≤ C_max := fun z₀ hz₀ =>
    le_trans (Finset.le_sup (f := fun z₀ => 2 ^ N_fn z₀) hz₀) (Nat.le_succ _)
  let X₀ : ℕ := max (2 * C_max) (C_max * b + C_max)
  let c : ℝ := ((4000 : ℝ) / (4 * 582404)) /
    ((M_tot : ℝ) * (2 * (C_max : ℝ) * (b : ℝ)) ^ ((213 : ℝ) / 250))
  have hc_pos : 0 < c := by
    have hMtotR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
    have hCmaxR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [c]; positivity
  refine ⟨c, hc_pos, X₀, fun X hX => ?_⟩
  have hX_2C : 2 * C_max ≤ X := le_trans (le_max_left _ _) hX
  have hX_Cb : C_max * b + C_max ≤ X := le_trans (le_max_right _ _) hX
  set Y : ℕ := X / C_max
  have hb_le_Y : b ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr (by rw [mul_comm]; omega)
  have hY_ge2 : 2 ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr hX_2C
  have hCY_le_X : C_max * Y ≤ X := Nat.mul_div_le X C_max
  have hX_le_2CY : X ≤ 2 * C_max * Y := by
    have hdm : C_max * Y + X % C_max = X := Nat.div_add_mod X C_max
    have hml : X % C_max < C_max := Nat.mod_lt X hCmax_pos
    have h1 : C_max ≤ C_max * Y := Nat.le_mul_of_pos_right C_max (by omega)
    have h2 : C_max * Y + C_max * Y = 2 * C_max * Y := by ring
    omega
  -- Apply Theorem 1.8 (`piStarNoThree_lower_bound_cycleFree_0852`) at scale `Y`.
  have hpi_lb := piStarNoThree_lower_bound_cycleFree_0852 b hb5 hb3 hcf (Y : ℝ) (by exact_mod_cast hb_le_Y)
  -- Partition `piStarNoThreeSet b Y` by `z ↦ z % M_tot ∈ U` and pick a large fiber.
  have hmaps_U : ∀ z ∈ piStarNoThreeSet b Y, z % M_tot ∈ U := by
    intro z hz
    simp only [piStarNoThreeSet, Finset.mem_filter] at hz
    simp only [U, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt z hM_tot_pos, ?_⟩
    have h3dvd : 3 ∣ M_tot := by
      have hs1 : 1 ≤ s := by
        have hM1 : 1 ≤ M := by omega
        have hMQ : 3 ^ g * Q = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M 3)
        have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 => by rw [hQ0, mul_zero] at hMQ; omega
        have hEQ1 : 1 ≤ E_Q := Nat.totient_pos.mpr hQ_pos
        exact Nat.mul_pos (by omega : 0 < v + 1 + Q) hEQ1
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
    rw [Nat.mod_mod_of_dvd z h3dvd]
    exact hz.2
  have hU_nonempty : U.Nonempty := by
    have hpos : 0 < (piStarNoThreeSet b Y).card := by
      have h0 : (0 : ℝ) < (piStarNoThree b Y : ℝ) := by
        have hlb_pos : (0 : ℝ) < (4000 : ℝ) / (4 * 582404) * ((Y : ℝ) / (b : ℝ)) ^ ((213 : ℝ) / 250) := by
          have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
          have hYR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        linarith
      exact Nat.cast_pos.mp h0
    rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
    exact ⟨z % M_tot, hmaps_U z hz⟩
  have hsum_fib : (piStarNoThreeSet b Y).card =
      ∑ z₀ ∈ U, ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_U
  have hex_fib : ∃ z₀ ∈ U,
      (piStarNoThreeSet b Y).card ≤
        M_tot * ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card := by
    by_contra hlt_all
    push Not at hlt_all
    have hsum_lt :
        ∑ z₀ ∈ U, M_tot * ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card <
        ∑ _z₀ ∈ U, (piStarNoThreeSet b Y).card :=
      Finset.sum_lt_sum_of_nonempty hU_nonempty fun z₀ hz₀ => hlt_all z₀ hz₀
    rw [← Finset.mul_sum, ← hsum_fib, Finset.sum_const, smul_eq_mul] at hsum_lt
    have hle_mul : U.card * (piStarNoThreeSet b Y).card ≤ M_tot * (piStarNoThreeSet b Y).card :=
      Nat.mul_le_mul_right _ hU_le
    omega
  rcases hex_fib with ⟨z₀, hz₀U, hfib_ge⟩
  have hz₀_lt : z₀ < M_tot := (Finset.mem_range.mp (Finset.mem_filter.mp hz₀U).1)
  have hz₀_m3 : z₀ % 3 ≠ 0 := (Finset.mem_filter.mp hz₀U).2
  set F := (piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)
  let tMap : ℕ → ℕ := fun z => (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
  -- Show `tMap` injects `F` into `(Finset.Icc 1 X).filter (fun n => P (A + B * n))`.
  have hcard_le : F.card ≤ ((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card := by
    refine Finset.card_le_card_of_injOn tMap ?_ ?_
    · intro z hz
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz
      have hz_pi := hz.1.1
      unfold piStarSet at hz_pi
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast] at hz_pi
      have hz1 : 1 ≤ z := hz_pi.1.1
      have hzY : z ≤ Y := hz_pi.1.2
      have hz_mod : z % M_tot = z₀ % M_tot := by rw [hz.2, Nat.mod_eq_of_lt hz₀_lt]
      rcases (hfam_spec z₀ hz₀_m3).2 z hz1 hz_mod with ⟨ht1, ht_le, _, hcompN⟩
      have ht_leX : tMap z ≤ X := by
        have h1 : 2 ^ N_fn z₀ * z ≤ C_max * Y :=
          Nat.mul_le_mul (hpow_le_Cmax z₀ hz₀U) hzY
        exact le_trans ht_le (le_trans h1 hCY_le_X)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht1, ht_leX⟩, ?_⟩
      -- Connect `A + B * tMap z` → `z` → `b` under `collatzIter`.
      have hcomp_e : compIter e (A + B * tMap z) = A₁ + M * tMap z := by
        have hBt : A + B * tMap z = A + 2 ^ e * (B_odd * tMap z) := by rw [← hB_eq]; ring
        rw [hBt]
        change (compStep^[e]) (A + 2 ^ e * (B_odd * tMap z)) = A₁ + M * tMap z
        rw [compIter_add_pow_two]
        dsimp only [A₁, M, compIter]; ring
      have hcomp_tot : compIter (N_fn z₀ + e) (A + B * tMap z) = z := by
        rw [compIter_add, hcomp_e, hcompN]
      rcases hz_pi.2 with ⟨j, hj, _⟩
      have hcomp_b : compIter (j + (N_fn z₀ + e)) (A + B * tMap z) = b := by
        rw [compIter_add, hcomp_tot, hj]
      have hcol_b : collatzIter (j + (N_fn z₀ + e) + compOddCount (j + (N_fn z₀ + e)) (A + B * tMap z))
          (A + B * tMap z) = b := by
        rw [collatzIter_compIter, hcomp_b]
      exact (hinv _ _).mp (hcol_b.symm ▸ hPb)
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hz₁1 : 1 ≤ z₁ := by
        have h := hz₁.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hz₂1 : 1 ≤ z₂ := by
        have h := hz₂.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hm1 : z₁ % M_tot = z₀ % M_tot := by rw [hz₁.2, Nat.mod_eq_of_lt hz₀_lt]
      have hm2 : z₂ % M_tot = z₀ % M_tot := by rw [hz₂.2, Nat.mod_eq_of_lt hz₀_lt]
      have heq1 := ((hfam_spec z₀ hz₀_m3).2 z₁ hz₁1 hm1).2.2.1
      have heq2 := ((hfam_spec z₀ hz₀_m3).2 z₂ hz₂1 hm2).2.2.1
      dsimp only [tMap] at heq
      have h2N_eq : 2 ^ N_fn z₀ * z₁ = 2 ^ N_fn z₀ * z₂ := by
        rw [← heq1, ← heq2, heq]
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (N_fn z₀)) h2N_eq
  -- Combine the algebraic lower bounds.
  have hMtot_posR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
  have hCmax_posR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge : (X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ)) ≤ (Y : ℝ) / (b : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hb_posR]
    have hXR : (X : ℝ) ≤ 2 * (C_max : ℝ) * (Y : ℝ) := by exact_mod_cast hX_le_2CY
    nlinarith only [hXR, hb_posR]
  have hrpow_ge : ((X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ))) ^ ((213 : ℝ) / 250) ≤
      ((Y : ℝ) / (b : ℝ)) ^ ((213 : ℝ) / 250) :=
    Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num)
  have hfib_geR : (piStarNoThree b (Y : ℝ) : ℝ) / (M_tot : ℝ) ≤ (F.card : ℝ) := by
    rw [div_le_iff₀ hMtot_posR, mul_comm]
    exact_mod_cast hfib_ge
  have hcard_leR : (F.card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card : ℝ) := Nat.cast_le.mpr hcard_le
  have hstep1 : c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
      (4000 : ℝ) / (4 * 582404) * ((Y : ℝ) / (b : ℝ)) ^ ((213 : ℝ) / 250) / (M_tot : ℝ) := by
    have hrew : c * (X : ℝ) ^ ((213 : ℝ) / 250) =
        (4000 : ℝ) / (4 * 582404) *
          ((X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ))) ^ ((213 : ℝ) / 250) / (M_tot : ℝ) := by
      dsimp only [c]
      rw [Real.div_rpow (Nat.cast_nonneg X) (by positivity)]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)) hMtot_posR.le
  exact le_trans hstep1 (le_trans (div_le_div_of_nonneg_right hpi_lb hMtot_posR.le)
    (le_trans hfib_geR hcard_leR))

/-- **AP Zero-One Law #1 (`¬ ReachesOne` on `A + B ℕ`)**. -/
theorem not_reachesOne_ap_zero_one_0852 (A B : ℕ) (hB : 1 ≤ B) (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n))).card : ℝ) := by
  have hex : ∃ m : ℕ, 0 < m ∧ ¬ ReachesOne m := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_ap_zero_one_0852 A B hB
      (fun k n => not_congr (reachesOne_collatzIter_iff k n)) (not_not.mpr reachesOne_one) hex with
    ⟨c, hc, X₀, hlb⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hfeq :
      @Finset.filter ℕ (fun n : ℕ => ¬ ReachesOne (A + B * n))
        (Classical.decPred _) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n)) := by
    ext n; simp only [Finset.mem_filter]
  simpa only [hfeq] using hlb X hX

/-- **Corollary 1.10(1) (`collatzConjecture_of_ap_little_o_0852`)**:
if on ANY single arithmetic progression `A + B ℕ` (`B ≥ 1`),
`liminf #{n ∈ [1, X] | ¬ ReachesOne (A + B * n)} / X^(213/250) = 0`, then full `CollatzConjecture` holds! -/
theorem collatzConjecture_of_ap_little_o_0852 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_ap_zero_one_0852 A B hB hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #2 (`DivergentOrbit` on `A + B ℕ`)**. -/
theorem divergentOrbit_ap_zero_one_0852 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ DivergentOrbit m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => DivergentOrbit (A + B * n))).card : ℝ) :=
  orbit_invariant_ap_zero_one_0852 A B hB divergentOrbit_collatzIter_iff
    (fun h => divergentOrbit_not_reachesOne h reachesOne_one) hex

/-- **Corollary 1.10(2) (`no_divergentOrbit_of_ap_little_o_0852`)**. -/
theorem no_divergentOrbit_of_ap_little_o_0852 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => DivergentOrbit (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ m : ℕ, 0 < m → ¬ DivergentOrbit m := by
  intro m hm hdiv
  rcases divergentOrbit_ap_zero_one_0852 A B hB ⟨m, hm, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #3 (`ReachesNontrivialCycle` on `A + B ℕ`)**. -/
theorem reachesNontrivialCycle_ap_zero_one_0852 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ ReachesNontrivialCycle m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesNontrivialCycle (A + B * n))).card : ℝ) := by
  have hinv : IsCollatzInvariant ReachesNontrivialCycle := by
    intro k n
    rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
      reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
      isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]
  exact orbit_invariant_ap_zero_one_0852 A B hB hinv
    (fun h => (reachesNontrivialCycle_iff_bounded_and_not_reachesOne.mp h).2 reachesOne_one) hex

/-- **Corollary 1.10(3) (`no_nontrivialCycle_of_ap_little_o_0852`)**. -/
theorem no_nontrivialCycle_of_ap_little_o_0852 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesNontrivialCycle (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ m : ℕ, 0 < m → ¬ ReachesNontrivialCycle m := by
  intro m hm hrc
  rcases reachesNontrivialCycle_ap_zero_one_0852 A B hB ⟨m, hm, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #4 (`OscillatingUnboundedOrbit` on `A + B ℕ`)**. -/
theorem oscillatingUnboundedOrbit_ap_zero_one_0852 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ OscillatingUnboundedOrbit m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => OscillatingUnboundedOrbit (A + B * n))).card : ℝ) :=
  orbit_invariant_ap_zero_one_0852 A B hB oscillatingUnboundedOrbit_collatzIter_iff
    (fun h => h.1 (isBoundedOrbit_of_reachesOne reachesOne_one)) hex

/-- **Corollary 1.10(4) (`no_oscillatingUnbounded_of_ap_little_o_0852`)**. -/
theorem no_oscillatingUnbounded_of_ap_little_o_0852 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => OscillatingUnboundedOrbit (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ m : ℕ, 0 < m → ¬ OscillatingUnboundedOrbit m := by
  intro m hm hosc
  rcases oscillatingUnboundedOrbit_ap_zero_one_0852 A B hB ⟨m, hm, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end APZeroOne0852
