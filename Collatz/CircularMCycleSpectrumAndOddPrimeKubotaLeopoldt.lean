module

public import Collatz.Basic
public import Collatz.Terras
public import Collatz.TwoAdic
public import Collatz.StoppingTimePowerSaving
public import Collatz.StoppingTimeSpectrum
public import Collatz.CollatzStoppingTimeMoments
public import Collatz.FussCatalanStoppingTimeAndWald
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.TwoAdicVolkenbornIntegrals
public import Collatz.TwoAdicMahlerAndVanDerPut
public import Collatz.CollatzBernoulliVolkenbornMoments
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Circular `m`-Cycle Spectrum, `J`-Self-Dual Möbius Law, Odd-Prime Kubota–Leopoldt `C^ω` Analyticity,
# Universal Odd-`a` Mahler/Volkenborn Dichotomy, & Exact `mod 3/4/6` Biases + `p_∞(7)`

This standalone module formalizes four unconditional pillars across circular rational-cycle
combinatorics, odd-prime `p`-adic Kubota–Leopoldt analyticity, universal odd-`a` Mahler/Volkenborn
theory, and pure-kernel stopping-time DP certifications:

1. **§1 — Exact Circular `m`-Cycle Spectrum, Circular Wald–Wolfowitz, Regularized Beta CDF Limit,
   & `J`-Self-Dual Möbius Theorem (`[CG4]` + `[CO4]`)**:
   - Exact count `#{w ∈ {0,1}^p : m(w) = m} = 2 * C(p, 2m)` (`∀ p ≥ 1, m`), exact moments
     `𝔼[m] = p / 4` (`p ≥ 2`) and `Var(m) = p / 16` (`p ≥ 3`, with explicit `p = 2` trap `Var = 1/4 ≠ 2/16`).
   - Exact Circular Wald–Wolfowitz joint law `m * #{w : o(w) = k ∧ m(w) = m} = p * C(k-1, m-1) * C(p-k-1, m-1)`.
   - Exact Möbius primitive cycle formulas `N_prim(p, m)` and `N_prim^+(p, m)`.
   - Exact Regularized Beta CDF polynomial `betaPoly m x` (`m = 1..5` closed forms, exact derivative,
     and `lim_{p → ∞} P^+(p, m) / (2 * C(p, 2m)) = betaPoly m (log 2 / log 3)` for every `m ≥ 1`).
   - Exact `J`-Self-Dual Primitive Rational `p`-Cycle Möbius Theorem: `J(C) = C` iff `p = 2q` is even
     and half-period anti-periodic (`w(i + q) = !w(i)`), forcing `2o = p` and `0 < bsRat w`, with exact
     odd-divisor Möbius count `∑_{d | q, d odd} μ(d) * 2^{q/d}` (`0` for odd `p`; `{1, 2}` unique at `p = 2`;
     cycle counts `1, 1, 1, 2, 3, 5, 9` for `p = 2, 4, 6, 8, 10, 12, 14`).
2. **§2 — Odd-Prime (`p ≥ 3`) Matthews–Watts Kubota–Leopoldt `C^ω(ℤ_p)` Analyticity (`[BW4]`)**:
   - Exact odd-prime von Staudt–Clausen moment law (`v_p(μ_n) = -1` and `p · μ_n ≡ -1 (mod p)` iff
     `(p - 1) ∣ n, n ≥ 1`, else `v_p(μ_n) ≥ 0`), raw discontinuity trap (`v_p(Δ^k (p · μ_{(p-1)·})(0)) = 0`),
     exact Clausen–von Staudt Mahler law for Euler-removed `f_p^*(m) = (p - p^{(p-1)m}) μ_{(p-1)m}`
     (`v_p(Δ^k f_p^*(0)) = k - 1` iff `(p - 1) ∣ k`, `≥ k` otherwise, for ALL odd primes `p ≥ 3` and ALL `k ≥ 1`!),
     and Amice `C^ω(ℤ_p)` analyticity margin `v_p(Δ^k f_p^*(0)) - v_p(k!) ≥ ((p - 2) / (p - 1)) (k - 1) → +∞`.
3. **§3 — Universal Odd-`a` Closed-Form Mahler & Volkenborn Valuation Dichotomy (`[CM3]`)**:
   - Exact `ℤ_[2]` formula `a_n(T_{a,1}) = (-1)^{n-1} * 2^{n-2} * (n * ((a - 1)/2) + 1)` (`∀` odd `a, n ≥ 2`),
     complete sharp `mod 4` valuation dichotomy (`a ≡ 1 (4)` flat `v_2 = n - 2` vs `a ≡ 3 (4)` even-`n` envelope
     plus odd-`n` spikes, certified `a = 11, n = 3` spike `‖a_3(T_{11,1})‖ = (1/2)^5`), and universal Volkenborn
     closed form `V_N(T_{a,1}) = (a + 1) * 2^{N - 3} → 0` (`∫_{ℤ_2} T_{a,1} = 0` for EVERY odd `a`).
4. **§4 — Exact `mod 3/4/6` Stopping-Time Biases, `3·Φ mod 2^k` Uniformity, & `p_∞(7)` Bracket (`[CN3]/[CM4]`)**:
   - Pure-`ℕ` `O(K^2)` `mod 12` DP certifying tight `< 0.01`-width rational brackets and complete strict
     orderings for `σ_coeff mod 3` (`[1, 2, 0]`), `mod 4` (`[1, 2, 0, 3]`), and `mod 6` (`[1, 2, 4, 5, 0, 3]`).
   - Exact `3·Φ(n) mod 2^k` bijection uniformity theorem on every `2^k`-block.
   - Exact `K = 32` DP + pure-rational `(33/25, 23/50)` supermartingale certifying `29/100 < p_∞(7) < 31/100`.
5. **§5 — Master Capstone**: `circular_m_cycle_spectrum_and_odd_prime_kubota_leopoldt_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology
open TwoAdicBitFlipInvolutionAndLocalization
open CollatzBernoulliVolkenbornMoments

namespace CircularMCycleSpectrumAndOddPrimeKubotaLeopoldt

/-!
===============================================================================
PART 1: EXACT CIRCULAR `m`-CYCLE SPECTRUM, WALD–WOLFOWITZ, BETA LIMIT, &
        `J`-SELF-DUAL MÖBIUS THEOREM
===============================================================================
-/

section CircularMCycleSpectrumAndJDuality

/-! ### Exact Circular Run-Block Count & `2 * C(p, 2m)` Identity -/

/-- Number of cyclic `1 → 0` transitions (= number of maximal `1`-blocks) in a circular word `w : Fin p → Bool`. -/
def circBlockCount {p : ℕ} (w : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin p =>
    w i = true ∧ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩ = false).card

/-- Number of cyclic `0 → 1` transitions in a circular word `w : Fin p → Bool`. -/
def circRiseCount {p : ℕ} (w : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin p =>
    w i = false ∧ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩ = true).card

/-- Number of cyclic bit-switches `w i ≠ w ((i + 1) % p)` in a circular word `w : Fin p → Bool`. -/
def circSwitchCount {p : ℕ} (w : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin p =>
    w i ≠ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩).card

/-- Cyclic successor index `(i + 1) % p` as an equivalence on `Fin p`. -/
private def finSuccModEquiv (p : ℕ) : Fin p ≃ Fin p where
  toFun i := ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨(i.1 + p - 1) % p, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hp : 0 < p := Fin.pos i
    have hi : i.1 < p := i.2
    by_cases h : i.1 + 1 < p
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + p - 1 = i.1 + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.1 + 1 = p := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hp : 0 < p := Fin.pos i
    have hi : i.1 < p := i.2
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega),
        show p - 1 + 1 = p by omega, Nat.mod_self]
    · rw [show i.1 + p - 1 = (i.1 - 1) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.1 - 1 < p by omega),
        show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

theorem circBlockCount_eq_circRiseCount {p : ℕ} (w : Fin p → Bool) :
    circBlockCount w = circRiseCount w := by
  let f : Fin p → ℤ := fun i => if w i = true then 1 else 0
  have hsum0 : ∑ i : Fin p, (f i - f (finSuccModEquiv p i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finSuccModEquiv p) f, sub_self]
  have hterm : ∀ i : Fin p,
      f i - f (finSuccModEquiv p i) =
        (if w i = true ∧ w (finSuccModEquiv p i) = false then (1 : ℤ) else 0) -
        (if w i = false ∧ w (finSuccModEquiv p i) = true then (1 : ℤ) else 0) := by
    intro i; dsimp only [f]
    cases w i <;> cases w (finSuccModEquiv p i) <;> simp
  simp_rw [hterm] at hsum0
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hsum0
  have heqZ : ((circBlockCount w : ℕ) : ℤ) = ((circRiseCount w : ℕ) : ℤ) := by
    change (((Finset.univ.filter fun i : Fin p => w i = true ∧ w (finSuccModEquiv p i) = false).card : ℕ) : ℤ) =
      (((Finset.univ.filter fun i : Fin p => w i = false ∧ w (finSuccModEquiv p i) = true).card : ℕ) : ℤ)
    linarith only [hsum0]
  exact_mod_cast heqZ

theorem circSwitchCount_eq_two_mul_circBlockCount {p : ℕ} (w : Fin p → Bool) :
    circSwitchCount w = 2 * circBlockCount w := by
  unfold circSwitchCount
  have hunion : (Finset.univ.filter fun i : Fin p => w i ≠ w (finSuccModEquiv p i)) =
      (Finset.univ.filter fun i : Fin p => w i = true ∧ w (finSuccModEquiv p i) = false) ∪
      (Finset.univ.filter fun i : Fin p => w i = false ∧ w (finSuccModEquiv p i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases w i <;> cases w (finSuccModEquiv p i) <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin p => w i = true ∧ w (finSuccModEquiv p i) = false)
      (Finset.univ.filter fun i : Fin p => w i = false ∧ w (finSuccModEquiv p i) = true) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact Bool.noConfusion h2.1
  change (Finset.univ.filter fun i : Fin p => w i ≠ w (finSuccModEquiv p i)).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  change circBlockCount w + circRiseCount w = 2 * circBlockCount w
  rw [circBlockCount_eq_circRiseCount]; omega

/-- Helper: reconstruct a circular word from starting bit `b₀` and switch set `S ⊆ Fin p` of even cardinality. -/
private def wordFromSwitch {p : ℕ} (b₀ : Bool) (S : Finset (Fin p)) : Fin p → Bool :=
  fun i => xor b₀ (decide ((S.filter fun j : Fin p => j.1 < i.1).card % 2 = 1))

private theorem wordFromSwitch_zero {p : ℕ} (hp : 0 < p) (b₀ : Bool) (S : Finset (Fin p)) :
    wordFromSwitch b₀ S ⟨0, hp⟩ = b₀ := by
  unfold wordFromSwitch
  have hemp : S.filter (fun j : Fin p => j.1 < 0) = ∅ := by ext j; simp
  rw [hemp]; simp

private theorem wordFromSwitch_step_lt {p : ℕ} (b₀ : Bool) (S : Finset (Fin p))
    (i : Fin p) (hlt : i.1 + 1 < p) :
    (wordFromSwitch b₀ S i ≠ wordFromSwitch b₀ S ⟨i.1 + 1, hlt⟩) ↔ i ∈ S := by
  unfold wordFromSwitch
  have hfilt : (S.filter fun j : Fin p => j.1 < i.1 + 1) =
      if i ∈ S then insert i (S.filter fun j : Fin p => j.1 < i.1)
      else S.filter fun j : Fin p => j.1 < i.1 := by
    split_ifs with hi
    · ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hjS, hjlt⟩
        by_cases heq : j.1 = i.1
        · exact Or.inl heq
        · exact Or.inr ⟨hjS, by omega⟩
      · rintro (heq | ⟨hjS, hjlt⟩)
        · have : j = i := Fin.ext heq; subst this; exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨hjS, by omega⟩
    · ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjS, hjlt⟩
        refine ⟨hjS, ?_⟩
        by_contra hge
        have : j = i := Fin.ext (by omega)
        exact hi (this ▸ hjS)
      · rintro ⟨hjS, hjlt⟩; exact ⟨hjS, by omega⟩
  rw [hfilt]
  split_ifs with hi
  · have hnot : i ∉ S.filter (fun j : Fin p => j.1 < i.1) := by simp
    rw [Finset.card_insert_of_notMem hnot]
    set c := (S.filter fun j : Fin p => j.1 < i.1).card
    have hpar : (c + 1) % 2 = 1 ↔ ¬ c % 2 = 1 := by omega
    cases b₀ <;> by_cases hc : c % 2 = 1 <;> simp [hc, show (c + 1) % 2 = 1 ↔ ¬ c % 2 = 1 from hpar, hi]
  · simp [hi]

private theorem wordFromSwitch_step_last {p : ℕ} (hp : 0 < p) (b₀ : Bool) (S : Finset (Fin p))
    (heven : Even S.card) :
    (wordFromSwitch b₀ S ⟨p - 1, by omega⟩ ≠ wordFromSwitch b₀ S ⟨0, hp⟩) ↔
      (⟨p - 1, by omega⟩ : Fin p) ∈ S := by
  rw [wordFromSwitch_zero hp]
  unfold wordFromSwitch
  set last : Fin p := ⟨p - 1, by omega⟩
  have hfilt : S = if last ∈ S then insert last (S.filter fun j : Fin p => j.1 < p - 1)
      else S.filter fun j : Fin p => j.1 < p - 1 := by
    split_ifs with hl
    · ext j; simp only [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff, last]
      constructor
      · intro hjS
        by_cases heq : j.1 = p - 1
        · exact Or.inl heq
        · exact Or.inr ⟨hjS, by have := j.2; omega⟩
      · rintro (heq | ⟨hjS, _⟩)
        · have : j = last := Fin.ext heq; rwa [this]
        · exact hjS
    · ext j; simp only [Finset.mem_filter]
      constructor
      · intro hjS
        refine ⟨hjS, ?_⟩
        by_contra hge
        have : j = last := Fin.ext (by dsimp only [last]; have := j.2; omega)
        exact hl (this ▸ hjS)
      · exact fun h => h.1
  have hcard : S.card = (if last ∈ S then 1 else 0) + (S.filter fun j : Fin p => j.1 < p - 1).card := by
    conv_lhs => rw [hfilt]
    split_ifs with hl
    · have hnot : last ∉ S.filter (fun j : Fin p => j.1 < p - 1) := by simp [last]
      rw [Finset.card_insert_of_notMem hnot]; omega
    · simp
  have hev_mod : S.card % 2 = 0 := Nat.even_iff.mp heven
  have hsub_eq : (S.filter fun j : Fin p => j.1 < last.1) = (S.filter fun j : Fin p => j.1 < p - 1) := rfl
  by_cases hl : last ∈ S
  · simp only [hl, ↓reduceIte] at hcard
    have hodd : (S.filter fun j : Fin p => j.1 < p - 1).card % 2 = 1 := by omega
    change (xor b₀ (decide ((S.filter fun j : Fin p => j.1 < p - 1).card % 2 = 1)) ≠ b₀) ↔ last ∈ S
    cases b₀ <;> simp [hodd, hl]
  · simp only [hl, ↓reduceIte, zero_add] at hcard
    have hev' : (S.filter fun j : Fin p => j.1 < p - 1).card % 2 = 0 := by omega
    have hnot1 : ¬ (S.filter fun j : Fin p => j.1 < p - 1).card % 2 = 1 := by omega
    change (xor b₀ (decide ((S.filter fun j : Fin p => j.1 < p - 1).card % 2 = 1)) ≠ b₀) ↔ last ∈ S
    cases b₀ <;> simp [hnot1, hl]

private theorem wordFromSwitch_switches {p : ℕ} (hp : 0 < p) (b₀ : Bool) (S : Finset (Fin p))
    (heven : Even S.card) :
    (Finset.univ.filter fun i : Fin p =>
      wordFromSwitch b₀ S i ≠ wordFromSwitch b₀ S ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩) = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hlt : i.1 + 1 < p
  · have heq : (⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩ : Fin p) = ⟨i.1 + 1, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [heq]
    exact wordFromSwitch_step_lt b₀ S i hlt
  · have hi_eq : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
    rw [hi_eq]
    have heq : (⟨((⟨p - 1, by omega⟩ : Fin p).1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := by
      apply Fin.ext; dsimp only; rw [show p - 1 + 1 = p by omega, Nat.mod_self]
    rw [heq]
    exact wordFromSwitch_step_last hp b₀ S heven

private theorem wordFromSwitch_of_word {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) :
    wordFromSwitch (w ⟨0, hp⟩)
      (Finset.univ.filter fun i : Fin p =>
        w i ≠ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩) = w := by
  set S := Finset.univ.filter fun i : Fin p =>
    w i ≠ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩
  have hS_even : Even S.card := by
    change Even (circSwitchCount w)
    rw [circSwitchCount_eq_two_mul_circBlockCount]
    exact ⟨circBlockCount w, by ring⟩
  have hsw := wordFromSwitch_switches hp (w ⟨0, hp⟩) S hS_even
  funext ⟨k, hk⟩
  induction k with
  | zero => exact wordFromSwitch_zero hp (w ⟨0, hp⟩) S
  | succ k ih =>
    have hk' : k < p := by omega
    have hprev := ih hk'
    have hmem : (⟨k, hk'⟩ : Fin p) ∈ S ↔ w ⟨k, hk'⟩ ≠ w ⟨k + 1, hk⟩ := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (⟨(k + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨k + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [this]
    have hstep := wordFromSwitch_step_lt (w ⟨0, hp⟩) S ⟨k, hk'⟩ hk
    rw [hprev] at hstep
    cases hw1 : w ⟨k, hk'⟩ <;> cases hw2 : w ⟨k + 1, hk⟩ <;>
      cases hw3 : wordFromSwitch (w ⟨0, hp⟩) S ⟨k + 1, hk⟩ <;>
      simp_all

/-- **Exact Circular `m`-Cycle Spectrum Identity (`[CG4.1]`)**:
For EVERY `p ≥ 1` and EVERY `m : ℕ`:
`#{w ∈ {0, 1}^p : circBlockCount w = m} = 2 * Nat.choose p (2 * m)`! -/
theorem card_circBlockCount_eq {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (Finset.univ.filter fun w : Fin p → Bool => circBlockCount w = m).card =
      2 * Nat.choose p (2 * m) := by
  have hp0 : 0 < p := hp
  have hpow_card : (Finset.powersetCard (2 * m) (Finset.univ : Finset (Fin p))).card =
      Nat.choose p (2 * m) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hprod_card : ((Finset.univ : Finset Bool) ×ˢ
      Finset.powersetCard (2 * m) (Finset.univ : Finset (Fin p))).card =
      2 * Nat.choose p (2 * m) := by
    rw [Finset.card_product, hpow_card, Finset.card_univ, Fintype.card_bool]
  rw [← hprod_card]
  refine Finset.card_bij
    (fun w _ => (w ⟨0, hp0⟩,
      Finset.univ.filter fun i : Fin p =>
        w i ≠ w ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩)) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_powersetCard, Finset.subset_univ] at hw ⊢
    change circSwitchCount w = 2 * m
    rw [circSwitchCount_eq_two_mul_circBlockCount, hw]
  · intro w1 _ w2 _ h
    have h0 : w1 ⟨0, hp0⟩ = w2 ⟨0, hp0⟩ := congrArg Prod.fst h
    have hS : (Finset.univ.filter fun i : Fin p =>
        w1 i ≠ w1 ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩) =
        (Finset.univ.filter fun i : Fin p =>
          w2 i ≠ w2 ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fin.pos i)⟩) := congrArg Prod.snd h
    rw [← wordFromSwitch_of_word hp0 w1, ← wordFromSwitch_of_word hp0 w2, h0, hS]
  · rintro ⟨b₀, S⟩ hmem
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ] at hmem
    have hSev : Even S.card := ⟨m, by omega⟩
    refine ⟨wordFromSwitch b₀ S, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsw := wordFromSwitch_switches hp0 b₀ S hSev
      have h2m : circSwitchCount (wordFromSwitch b₀ S) = 2 * m := by
        unfold circSwitchCount; rw [hsw, hmem]
      rw [circSwitchCount_eq_two_mul_circBlockCount] at h2m; omega
    · exact Prod.ext (wordFromSwitch_zero hp0 b₀ S) (wordFromSwitch_switches hp0 b₀ S hSev)

/-! ### Exact Mean `𝔼[m] = p / 4` (`p ≥ 2`) & Variance `Var(m) = p / 16` (`p ≥ 3`; `p = 2` Trap!) -/

/-- Exact uniform expectation `𝔼[circBlockCount]` over `Fin p → Bool`. -/
noncomputable def circBlockMean (p : ℕ) : ℝ :=
  (∑ w : Fin p → Bool, (circBlockCount w : ℝ)) / (2 : ℝ) ^ p

/-- Exact uniform variance `Var(circBlockCount)` over `Fin p → Bool`. -/
noncomputable def circBlockVar (p : ℕ) : ℝ :=
  (∑ w : Fin p → Bool, ((circBlockCount w : ℝ) - circBlockMean p) ^ 2) / (2 : ℝ) ^ p

private theorem card_words_eq_at_two_distinct {p : ℕ} {i j : Fin p} (hne : i ≠ j) (b1 b2 : Bool) :
    (Finset.univ.filter fun w : Fin p → Bool => w i = b1 ∧ w j = b2).card = 2 ^ (p - 2) := by
  let T : Finset (Fin p) := Finset.univ \ {i, j}
  have hTcard : T.card = p - 2 := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  have hfun_card : (Finset.univ : Finset (T → Bool)).card = 2 ^ (p - 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hTcard]
  rw [← hfun_card]
  refine Finset.card_bij (fun w _ => fun x : T => w x.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w1 hw1 w2 hw2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    funext x
    by_cases hxi : x = i
    · rw [hxi, hw1.1, hw2.1]
    · by_cases hxj : x = j
      · rw [hxj, hw1.2, hw2.2]
      · have hxT : x ∈ T := by simp [T, hxi, hxj]
        exact congrFun h ⟨x, hxT⟩
  · intro g _
    let w : Fin p → Bool := fun x =>
      if h : x ∈ T then g ⟨x, h⟩ else if x = i then b1 else b2
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      have hiT : i ∉ T := by simp [T]
      have hjT : j ∉ T := by simp [T]
      simp [hiT, hjT, Ne.symm hne]
    · funext ⟨x, hx⟩; simp [w, hx]

private theorem card_words_eq_at_four_distinct {p : ℕ} {i1 i2 j1 j2 : Fin p}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ j1) (h14 : i1 ≠ j2)
    (h23 : i2 ≠ j1) (h24 : i2 ≠ j2) (h34 : j1 ≠ j2)
    (b1 b2 b3 b4 : Bool) :
    (Finset.univ.filter fun w : Fin p → Bool =>
      w i1 = b1 ∧ w i2 = b2 ∧ w j1 = b3 ∧ w j2 = b4).card = 2 ^ (p - 4) := by
  let S : Finset (Fin p) := {i1, i2, j1, j2}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  let T : Finset (Fin p) := Finset.univ \ S
  have hTcard : T.card = p - 4 := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  have hfun_card : (Finset.univ : Finset (T → Bool)).card = 2 ^ (p - 4) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hTcard]
  rw [← hfun_card]
  refine Finset.card_bij (fun w _ => fun x : T => w x.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w1 hw1 w2 hw2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    funext x
    by_cases hx1 : x = i1
    · rw [hx1, hw1.1, hw2.1]
    · by_cases hx2 : x = i2
      · rw [hx2, hw1.2.1, hw2.2.1]
      · by_cases hx3 : x = j1
        · rw [hx3, hw1.2.2.1, hw2.2.2.1]
        · by_cases hx4 : x = j2
          · rw [hx4, hw1.2.2.2, hw2.2.2.2]
          · have hxT : x ∈ T := by simp [T, S, hx1, hx2, hx3, hx4]
            exact congrFun h ⟨x, hxT⟩
  · intro g _
    let w : Fin p → Bool := fun x =>
      if h : x ∈ T then g ⟨x, h⟩
      else if x = i1 then b1
      else if x = i2 then b2
      else if x = j1 then b3
      else b4
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      have h1T : i1 ∉ T := by simp [T, S]
      have h2T : i2 ∉ T := by simp [T, S]
      have h3T : j1 ∉ T := by simp [T, S]
      have h4T : j2 ∉ T := by simp [T, S]
      simp [h1T, h2T, h3T, h4T, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
    · funext ⟨x, hx⟩; simp [w, hx]

/-- **Exact Circular `m`-Cycle Mean (`[CG4.2]`)**: `𝔼[circBlockCount] = p / 4` for ALL `p ≥ 2`! -/
theorem circBlockMean_eq {p : ℕ} (hp : 2 ≤ p) :
    circBlockMean p = (p : ℝ) / 4 := by
  unfold circBlockMean
  have hsum : ∑ w : Fin p → Bool, (circBlockCount w : ℝ) =
      ∑ i : Fin p, ((Finset.univ.filter fun w : Fin p → Bool =>
        w i = true ∧ w (finSuccModEquiv p i) = false).card : ℝ) := by
    have hrew : ∀ w : Fin p → Bool, (circBlockCount w : ℝ) =
        ∑ i : Fin p, if w i = true ∧ w (finSuccModEquiv p i) = false then (1 : ℝ) else 0 := by
      intro w; unfold circBlockCount
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : ∀ i : Fin p,
      ((Finset.univ.filter fun w : Fin p → Bool =>
        w i = true ∧ w (finSuccModEquiv p i) = false).card : ℝ) = (2 : ℝ) ^ (p - 2) := by
    intro i
    have hne : i ≠ finSuccModEquiv p i := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [finSuccModEquiv, Equiv.coe_fn_mk] at hv
      have hi := i.2
      by_cases hlt : i.1 + 1 < p
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.1 + 1 = p := by omega
        rw [this, Nat.mod_self] at hv; omega
    exact_mod_cast card_words_eq_at_two_distinct hne true false
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hp]
  rw [hpow]
  have hpos : (2 : ℝ) ^ (p - 2) ≠ 0 := by positivity
  field_simp [hpos]

/-- **Exact Circular `m`-Cycle Variance (`[CG4.2]`)**:
1. For EVERY `p ≥ 3`: `Var(circBlockCount) = p / 16`!
2. Explicit edge-case trap at `p = 2`: `circBlockVar 2 = 1 / 4 ≠ 2 / 16`! -/
theorem circBlockVar_eq :
    (∀ p : ℕ, 3 ≤ p → circBlockVar p = (p : ℝ) / 16) ∧
    (circBlockVar 2 = (1 / 4 : ℝ) ∧ circBlockVar 2 ≠ (2 : ℝ) / 16) := by
  have hvar_eq : ∀ p : ℕ, 2 ≤ p →
      circBlockVar p = (∑ w : Fin p → Bool, (circBlockCount w : ℝ) ^ 2) / (2 : ℝ) ^ p -
        (circBlockMean p) ^ 2 := by
    intro p hp
    unfold circBlockVar
    have hcard : ((Finset.univ : Finset (Fin p → Bool)).card : ℝ) = (2 : ℝ) ^ p := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    have hexp : ∑ w : Fin p → Bool, ((circBlockCount w : ℝ) - circBlockMean p) ^ 2 =
        (∑ w : Fin p → Bool, (circBlockCount w : ℝ) ^ 2) -
        2 * circBlockMean p * (∑ w : Fin p → Bool, (circBlockCount w : ℝ)) +
        (2 : ℝ) ^ p * (circBlockMean p) ^ 2 := by
      have h1 : ∀ w : Fin p → Bool, ((circBlockCount w : ℝ) - circBlockMean p) ^ 2 =
          (circBlockCount w : ℝ) ^ 2 - 2 * circBlockMean p * (circBlockCount w : ℝ) +
          (circBlockMean p) ^ 2 := fun _ => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, hcard]
    have hmean_mul : ∑ w : Fin p → Bool, (circBlockCount w : ℝ) = (2 : ℝ) ^ p * circBlockMean p := by
      unfold circBlockMean
      have hne : (2 : ℝ) ^ p ≠ 0 := by positivity
      field_simp [hne]
    rw [hexp, hmean_mul]
    have hne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hne]; ring
  constructor
  · intro p hp3
    rw [hvar_eq p (by omega), circBlockMean_eq (by omega)]
    -- Compute ∑_w (circBlockCount w)^2 = ∑_i ∑_j card {w : A_i w ∧ A_j w}
    let A : Fin p → (Fin p → Bool) → Prop := fun i w =>
      w i = true ∧ w (finSuccModEquiv p i) = false
    have hsq : ∑ w : Fin p → Bool, (circBlockCount w : ℝ) ^ 2 =
        ∑ i : Fin p, ∑ j : Fin p, ((Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card : ℝ) := by
      have hrew : ∀ w : Fin p → Bool, (circBlockCount w : ℝ) ^ 2 =
          ∑ i : Fin p, ∑ j : Fin p, if A i w ∧ A j w then (1 : ℝ) else 0 := by
        intro w
        have hlin : (circBlockCount w : ℝ) = ∑ i : Fin p, if A i w then (1 : ℝ) else 0 := by
          unfold circBlockCount
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        rw [sq, hlin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsq]
    -- For each fixed i : Fin p, evaluate ∑_j card {w : A i w ∧ A j w}
    have hinner : ∀ i : Fin p,
        ∑ j : Fin p, ((Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card : ℝ) =
          (2 : ℝ) ^ p * (1 / 4 : ℝ) + (p - 3 : ℕ) * ((2 : ℝ) ^ p * (1 / 16 : ℝ)) := by
      intro i
      let si := finSuccModEquiv p i
      let pi := (finSuccModEquiv p).symm i
      have hne_i_si : i ≠ si := by
        intro heq; have hv := congrArg Fin.val heq; simp only [si, finSuccModEquiv, Equiv.coe_fn_mk] at hv
        have hi := i.2
        by_cases hlt : i.1 + 1 < p
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i.1 + 1 = p := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hne_i_pi : i ≠ pi := by
        intro heq
        have := congrArg (finSuccModEquiv p) heq
        simp only [pi, Equiv.apply_symm_apply] at this
        exact hne_i_si this.symm
      have hne_si_pi : si ≠ pi := by
        intro heq
        have h2 : finSuccModEquiv p (finSuccModEquiv p i) = i := by
          have := congrArg (finSuccModEquiv p) heq
          simpa only [pi, Equiv.apply_symm_apply] using this
        have hv := congrArg Fin.val h2
        simp only [finSuccModEquiv, Equiv.coe_fn_mk] at hv
        have hi := i.2
        have hmod : ((i.1 + 1) % p + 1) % p = (i.1 + 2) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hmod] at hv
        by_cases hlt : i.1 + 2 < p
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hadd : i.1 + 2 = (i.1 + 2 - p) + p := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      let near : Finset (Fin p) := {i, si, pi}
      have hnear_card : near.card = 3 := by
        dsimp only [near]
        rw [Finset.card_insert_of_notMem (by simp [hne_i_si, hne_i_pi]),
          Finset.card_pair hne_si_pi]
      have hsplit : (Finset.univ : Finset (Fin p)) = near ∪ (Finset.univ \ near) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
      have hdisj : Disjoint near (Finset.univ \ near) := disjoint_sdiff_self_right
      rw [hsplit, Finset.sum_union hdisj]
      have hnear_sum : ∑ j ∈ near, ((Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card : ℝ) =
          (2 : ℝ) ^ p * (1 / 4 : ℝ) := by
        dsimp only [near]
        rw [Finset.sum_insert (by simp [hne_i_si, hne_i_pi]),
          Finset.sum_pair hne_si_pi]
        have hdiag : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A i w).card = 2 ^ (p - 2) := by
          have heq : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A i w) =
              Finset.univ.filter fun w : Fin p → Bool => w i = true ∧ w si = false := by
            ext w; simp [A, si]
          rw [heq]; exact card_words_eq_at_two_distinct hne_i_si true false
        have hsi0 : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A si w).card = 0 := by
          rw [Finset.card_eq_zero]; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, A, si]
          rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; rw [h1] at h2; exact Bool.noConfusion h2
        have hpi0 : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A pi w).card = 0 := by
          rw [Finset.card_eq_zero]; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, A, pi, Equiv.apply_symm_apply]
          rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; rw [h1] at h2; exact Bool.noConfusion h2
        rw [hdiag, hsi0, hpi0]
        have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow]; push_cast; ring
      have hfar_sum : ∑ j ∈ Finset.univ \ near,
            ((Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card : ℝ) =
          (p - 3 : ℕ) * ((2 : ℝ) ^ p * (1 / 16 : ℝ)) := by
        have hfar_card : (Finset.univ \ near).card = p - 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hnear_card]
        by_cases hp4 : 4 ≤ p
        · have hterm : ∀ j ∈ Finset.univ \ near,
              ((Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card : ℝ) =
                (2 : ℝ) ^ p * (1 / 16 : ℝ) := by
            intro j hj
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, near, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hj
            rcases hj with ⟨hji, hjsi, hjpi⟩
            let sj := finSuccModEquiv p j
            have h13 : i ≠ j := Ne.symm hji
            have h14 : i ≠ sj := fun h => hjpi ((finSuccModEquiv p).injective (by
              simpa only [pi, Equiv.apply_symm_apply] using h.symm))
            have h23 : si ≠ j := Ne.symm hjsi
            have h24 : si ≠ sj := fun h => h13 ((finSuccModEquiv p).injective h)
            have h34 : j ≠ sj := fun h => by
              have hv := congrArg Fin.val h; simp only [sj, finSuccModEquiv, Equiv.coe_fn_mk] at hv
              have hjlt := j.2
              by_cases hlt : j.1 + 1 < p
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have : j.1 + 1 = p := by omega
                rw [this, Nat.mod_self] at hv; omega
            have h4c : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w).card = 2 ^ (p - 4) := by
              have heq : (Finset.univ.filter fun w : Fin p → Bool => A i w ∧ A j w) =
                  Finset.univ.filter fun w : Fin p → Bool =>
                    w i = true ∧ w si = false ∧ w j = true ∧ w sj = false := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, si, sj]; tauto
              rw [heq]
              exact card_words_eq_at_four_distinct hne_i_si h13 h14 h23 h24 h34 true false true false
            rw [h4c]
            have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 4) * 16 := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel hp4]
            rw [hpow]; push_cast; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfar_card, nsmul_eq_mul]
        · have hp3_eq : p = 3 := by omega
          have h0 : p - 3 = 0 := by omega
          have hemp : Finset.univ \ near = ∅ := Finset.card_eq_zero.mp (by rw [hfar_card, h0])
          rw [hemp, h0]; simp
      rw [hnear_sum, hfar_sum]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub3 : ((p - 3 : ℕ) : ℝ) = (p : ℝ) - 3 := Nat.cast_sub hp3
    rw [hsub3]
    have hne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hne]; ring
  · -- Explicit edge-case trap at p = 2: Var(m) = 1 / 4 ≠ 2 / 16
    have hvar2 : circBlockVar 2 = (1 / 4 : ℝ) := by
      rw [hvar_eq 2 le_rfl, circBlockMean_eq le_rfl]
      have hsq2 : ∑ w : Fin 2 → Bool, (circBlockCount w : ℝ) ^ 2 = 2 := by
        have hnat : ∑ w : Fin 2 → Bool, (circBlockCount w) ^ 2 = 2 := by decide
        exact_mod_cast hnat
      rw [hsq2]; norm_num
    exact ⟨hvar2, by rw [hvar2]; norm_num⟩

/-! ### Exact Circular Wald–Wolfowitz Joint Law (`[CG4.3]`) -/

/-- Linear words of length `p` starting with `0` (`w 0 = false`), ending with `1` (`w (p - 1) = true`),
having `k` ones and `m` cyclic `1 → 0` transitions (equivalently `m - 1` internal `1 → 0` transitions). -/
private def linEndOneCount (p k m : ℕ) : ℕ :=
  if hp : 0 < p then
    (Finset.univ.filter fun w : Fin p → Bool =>
      w ⟨0, hp⟩ = false ∧ w ⟨p - 1, by omega⟩ = true ∧
      bsWordWeight w = k ∧ circBlockCount w = m).card
  else 0

/-- Linear words of length `p` starting with `0` (`w 0 = false`), ending with `0` (`w (p - 1) = false`),
having `k` ones and `m` cyclic `1 → 0` transitions. -/
private def linEndZeroCount (p k m : ℕ) : ℕ :=
  if hp : 0 < p then
    (Finset.univ.filter fun w : Fin p → Bool =>
      w ⟨0, hp⟩ = false ∧ w ⟨p - 1, by omega⟩ = false ∧
      bsWordWeight w = k ∧ circBlockCount w = m).card
  else 0

private def boolSnoc {p : ℕ} (w : Fin p → Bool) (b : Bool) : Fin (p + 1) → Bool :=
  fun i => if h : i.1 < p then w ⟨i.1, h⟩ else b

private theorem boolSnoc_castSucc {p : ℕ} (w : Fin p → Bool) (b : Bool) (i : Fin p) :
    boolSnoc w b i.castSucc = w i := by
  simp [boolSnoc, i.2]

private theorem boolSnoc_last {p : ℕ} (w : Fin p → Bool) (b : Bool) :
    boolSnoc w b (Fin.last p) = b := by
  simp [boolSnoc]

private theorem boolSnoc_init_self {p : ℕ} (w : Fin (p + 1) → Bool) :
    boolSnoc (Fin.init w) (w (Fin.last p)) = w := by
  funext i
  unfold boolSnoc
  by_cases h : i.1 < p
  · simp only [h, ↓reduceDIte, Fin.init]; congr 1
  · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only [Fin.last]; have := i.2; omega)

private theorem bsWordWeight_snoc {p : ℕ} (w : Fin p → Bool) (b : Bool) :
    bsWordWeight (boolSnoc w b) = bsWordWeight w + if b = true then 1 else 0 := by
  unfold bsWordWeight
  have hcast : (Finset.univ.filter fun i : Fin (p + 1) => boolSnoc w b i = true).card =
      (Finset.univ.filter fun i : Fin p => w i = true).card + if b = true then 1 else 0 := by
    let S := Finset.univ.filter fun i : Fin (p + 1) => boolSnoc w b i = true
    have hpart : S.card = (S.filter fun i : Fin (p + 1) => i ≠ Fin.last p).card +
        (S.filter fun i : Fin (p + 1) => i = Fin.last p).card := by
      have h := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (fun i : Fin (p + 1) => i ≠ Fin.last p))
      rw [Finset.filter_union_filter_not_eq] at h
      have hnn : (S.filter fun i : Fin (p + 1) => ¬ i ≠ Fin.last p) =
          (S.filter fun i : Fin (p + 1) => i = Fin.last p) := by
        ext i; simp only [Finset.mem_filter, not_not]
      rw [hnn] at h; exact h
    rw [show (Finset.univ.filter fun i : Fin (p + 1) => boolSnoc w b i = true).card = S.card from rfl, hpart]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i.1, by
          have hne : i ≠ Fin.last p := (Finset.mem_filter.mp hi).2
          have := i.2
          by_contra hge
          exact hne (Fin.ext (by dsimp only [Fin.last]; omega))⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hi_lt : i.1 < p := by
          have := i.2; by_contra hge; exact hi.2 (Fin.ext (by dsimp only [Fin.last]; omega))
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin p).castSucc := Fin.ext rfl
        rw [hi_eq, boolSnoc_castSucc] at hi; exact hi.1
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, ?_, Fin.ext rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, boolSnoc_castSucc]
        exact ⟨hj, Fin.castSucc_ne_last j⟩
    · by_cases hb : b = true
      · subst hb; simp only [↓reduceIte]
        have hsing : S.filter (fun i : Fin (p + 1) => i = Fin.last p) = {Fin.last p} := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨boolSnoc_last w true, rfl⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : S.filter (fun i : Fin (p + 1) => i = Fin.last p) = ∅ := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hw, rfl⟩; rw [boolSnoc_last] at hw; exact hb hw
        rw [hemp, Finset.card_empty]; simp [hb]
  exact hcast

private theorem circBlockCount_snoc_of_zero {p : ℕ} (hp : 0 < p) (w : Fin p → Bool)
    (h0 : w ⟨0, hp⟩ = false) (b : Bool) :
    circBlockCount (boolSnoc w b) =
      circBlockCount w + if w ⟨p - 1, by omega⟩ = false ∧ b = true then 1 else 0 := by
  let P : Fin (p + 1) → Prop := fun i =>
    boolSnoc w b i = true ∧ boolSnoc w b ⟨(i.1 + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ = false
  let Q : Fin p → Prop := fun i =>
    w i = true ∧ w ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = false
  have hlt_iff : ∀ i : Fin p, i.1 < p - 1 → (P i.castSucc ↔ Q i) := by
    intro i hilt
    dsimp only [P, Q]
    have h1 : boolSnoc w b i.castSucc = w i := boolSnoc_castSucc w b i
    have h2 : (⟨(i.castSucc.1 + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1)) =
        (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p).castSucc := by
      apply Fin.ext; simp only [Fin.val_castSucc]
      rw [Nat.mod_eq_of_lt (show i.1 + 1 < p + 1 by omega), Nat.mod_eq_of_lt (show i.1 + 1 < p by omega)]
    rw [h1, h2, boolSnoc_castSucc]
  have hlast_p : Q ⟨p - 1, by omega⟩ ↔ w ⟨p - 1, by omega⟩ = true := by
    dsimp only [Q]
    have h0idx : (⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := by
      apply Fin.ext; dsimp only; rw [show p - 1 + 1 = p by omega, Nat.mod_self]
    rw [h0idx, h0]; simp
  have hmid_p1 : P (⟨p - 1, by omega⟩ : Fin p).castSucc ↔
      w ⟨p - 1, by omega⟩ = true ∧ b = false := by
    dsimp only [P]
    rw [boolSnoc_castSucc]
    have hnext : (⟨(((⟨p - 1, by omega⟩ : Fin p).castSucc).1 + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1)) =
        Fin.last p := by
      apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_last]
      rw [show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self p)]
    rw [hnext, boolSnoc_last]
  have htop_p1 : P (Fin.last p) ↔ b = true := by
    dsimp only [P]
    rw [boolSnoc_last]
    have hnext : (⟨((Fin.last p).1 + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1)) =
        (⟨0, hp⟩ : Fin p).castSucc := by
      apply Fin.ext; simp only [Fin.val_last, Fin.val_castSucc, Nat.mod_self]
    rw [hnext, boolSnoc_castSucc, h0]; simp
  have hQ_split : circBlockCount w =
      (Finset.univ.filter fun i : Fin p => i.1 < p - 1 ∧ Q i).card +
      (if w ⟨p - 1, by omega⟩ = true then 1 else 0) := by
    unfold circBlockCount
    change (Finset.univ.filter Q).card = _
    have hpart : (Finset.univ.filter Q).card =
        ((Finset.univ.filter Q).filter fun i : Fin p => i.1 < p - 1).card +
        ((Finset.univ.filter Q).filter fun i : Fin p => ¬ i.1 < p - 1).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    rw [hpart]; congr 1
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · by_cases hw : w ⟨p - 1, by omega⟩ = true
      · simp only [hw, ↓reduceIte]
        have hsing : ((Finset.univ.filter Q).filter fun i : Fin p => ¬ i.1 < p - 1) =
            {⟨p - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hge⟩; exact Fin.ext (by dsimp only; have := i.2; omega)
          · rintro rfl; exact ⟨hlast_p.mpr hw, by dsimp only; omega⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : ((Finset.univ.filter Q).filter fun i : Fin p => ¬ i.1 < p - 1) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hQi, hge⟩
          have : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
          rw [this] at hQi; exact hw (hlast_p.mp hQi)
        rw [hemp, Finset.card_empty]; simp [hw]
  have hP_split : circBlockCount (boolSnoc w b) =
      (Finset.univ.filter fun i : Fin p => i.1 < p - 1 ∧ Q i).card +
      (if w ⟨p - 1, by omega⟩ = true ∧ b = false then 1 else 0) +
      (if b = true then 1 else 0) := by
    unfold circBlockCount
    change (Finset.univ.filter P).card = _
    have h1 : (Finset.univ.filter P).card =
        ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 < p - 1).card +
        ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1).card +
        ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p).card := by
      have hdisj12 : Disjoint ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 < p - 1)
          ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hdisj123 : Disjoint
          (((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 < p - 1) ∪
            ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1))
          ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p) := by
        rw [Finset.disjoint_left]; intro i h12 h3
        simp only [Finset.mem_union, Finset.mem_filter] at h12 h3; omega
      rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.2; by_cases hP : P i <;> simp [hP]; omega
    rw [h1]
    have hc1 : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 < p - 1).card =
        (Finset.univ.filter fun i : Fin p => i.1 < p - 1 ∧ Q i).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, by have hlt : i.1 < p - 1 := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨hi.2, (hlt_iff ⟨i.1, by omega⟩ hi.2).mp ?_⟩
        have heq : (⟨i.1, by omega⟩ : Fin p).castSucc = i := Fin.ext rfl
        rw [heq]; exact hi.1
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨(hlt_iff i hi.1).mpr hi.2, hi.1⟩
    have hc2 : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1).card =
        if w ⟨p - 1, by omega⟩ = true ∧ b = false then 1 else 0 := by
      by_cases hwb : w ⟨p - 1, by omega⟩ = true ∧ b = false
      · have hsing : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1) =
            {(⟨p - 1, by omega⟩ : Fin p).castSucc} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hi⟩; exact Fin.ext hi
          · rintro rfl; exact ⟨hmid_p1.mpr hwb, rfl⟩
        rw [hsing, Finset.card_singleton]; simp [hwb]
      · simp only [hwb, ↓reduceIte]
        have hemp : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p - 1) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hPi, hi⟩
          have : i = (⟨p - 1, by omega⟩ : Fin p).castSucc := Fin.ext hi
          rw [this] at hPi; exact hwb (hmid_p1.mp hPi)
        rw [hemp, Finset.card_empty]
    have hc3 : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p).card =
        if b = true then 1 else 0 := by
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte]
        have hsing : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p) =
            {Fin.last p} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hi⟩; exact Fin.ext hi
          · rintro rfl; exact ⟨htop_p1.mpr hb, rfl⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : ((Finset.univ.filter P).filter fun i : Fin (p + 1) => i.1 = p) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hPi, hi⟩
          have : i = Fin.last p := Fin.ext hi
          rw [this] at hPi; exact hb (htop_p1.mp hPi)
        rw [hemp, Finset.card_empty]; simp [hb]
    rw [hc1, hc2, hc3]
  rw [hQ_split, hP_split]
  cases w ⟨p - 1, by omega⟩ <;> cases b <;> simp

private theorem linEnd_pascal_recurrence {p : ℕ} (hp : 1 ≤ p) (k m : ℕ) :
    linEndOneCount (p + 1) k m =
      (if k = 0 then 0 else linEndOneCount p (k - 1) m +
        if m = 0 then 0 else linEndZeroCount p (k - 1) (m - 1)) ∧
    linEndZeroCount (p + 1) k m = linEndZeroCount p k m + linEndOneCount p k m := by
  have hp0 : 0 < p := hp
  constructor
  · unfold linEndOneCount linEndZeroCount
    simp only [Nat.succ_pos, hp0, ↓reduceDIte]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      rw [Finset.card_eq_zero]; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hlast, hwt, _⟩
      have hpos : 0 < bsWordWeight w := Finset.card_pos.mpr ⟨⟨p, Nat.lt_succ_self p⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlast⟩
      omega
    · simp only [hk0, ↓reduceIte]
      set S := Finset.univ.filter fun w : Fin (p + 1) → Bool =>
        w ⟨0, Nat.succ_pos p⟩ = false ∧ w ⟨p, Nat.lt_succ_self p⟩ = true ∧
        bsWordWeight w = k ∧ circBlockCount w = m
      have hsplit : S.card = (S.filter fun w => w ⟨p - 1, by omega⟩ = true).card +
          (S.filter fun w => w ⟨p - 1, by omega⟩ = false).card := by
        have h := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S
          (fun w : Fin (p + 1) → Bool => w ⟨p - 1, by omega⟩ = true))
        rw [Finset.filter_union_filter_not_eq] at h
        have hneg : (S.filter fun w => ¬ w ⟨p - 1, by omega⟩ = true) =
            (S.filter fun w => w ⟨p - 1, by omega⟩ = false) := by
          ext w; simp only [Finset.mem_filter]; cases w ⟨p - 1, by omega⟩ <;> simp
        rw [hneg] at h; exact h
      change S.card = _
      rw [hsplit]
      congr 1
      · refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
        · intro w hw
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hw_snoc : w = boolSnoc (Fin.init w) true := by
            have hlast : w (Fin.last p) = true := hw.1.2.1
            rw [← hlast]; exact (boolSnoc_init_self w).symm
          have h0 : Fin.init w ⟨0, hp0⟩ = false := by
            simpa [Fin.init] using hw.1.1
          have hprev : Fin.init w ⟨p - 1, by omega⟩ = true := by
            simpa [Fin.init] using hw.2
          have hwt := bsWordWeight_snoc (Fin.init w) true
          rw [← hw_snoc, hw.1.2.2.1] at hwt; simp only [↓reduceIte] at hwt
          have hblk := circBlockCount_snoc_of_zero hp0 (Fin.init w) h0 true
          rw [← hw_snoc, hw.1.2.2.2, hprev] at hblk; simp at hblk
          exact ⟨h0, hprev, by omega, hblk.symm⟩
        · intro w1 hw1 w2 hw2 hinit
          have h1 : w1 (Fin.last p) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2.2.1
          have h2 : w2 (Fin.last p) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2.2.1
          rw [← boolSnoc_init_self w1, ← boolSnoc_init_self w2, h1, h2, hinit]
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨boolSnoc u true, ?_, by funext i; simp [Fin.init, boolSnoc_castSucc]⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have h0' : boolSnoc u true ⟨0, Nat.succ_pos p⟩ = false := by
            have : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = (⟨0, hp0⟩ : Fin p).castSucc := rfl
            rw [this, boolSnoc_castSucc]; exact hu.1
          have hprev' : boolSnoc u true ⟨p - 1, by omega⟩ = true := by
            have : (⟨p - 1, by omega⟩ : Fin (p + 1)) = (⟨p - 1, by omega⟩ : Fin p).castSucc := rfl
            rw [this, boolSnoc_castSucc]; exact hu.2.1
          have hwt : bsWordWeight (boolSnoc u true) = k := by
            rw [bsWordWeight_snoc, hu.2.2.1]; simp; omega
          have hblk : circBlockCount (boolSnoc u true) = m := by
            rw [circBlockCount_snoc_of_zero hp0 u hu.1 true, hu.2.1, hu.2.2.2]; simp
          exact ⟨⟨h0', boolSnoc_last u true, hwt, hblk⟩, hprev'⟩
      · by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte]
          rw [Finset.card_eq_zero]; ext w
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h0, hlast, _, hblk⟩, _⟩
          have hpos : 0 < circBlockCount w := Finset.card_pos.mpr ⟨⟨p, Nat.lt_succ_self p⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hlast, ?_⟩
            have : (⟨(p + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1)) = ⟨0, Nat.succ_pos p⟩ :=
              Fin.ext (Nat.mod_self _)
            rw [this]; exact h0⟩
          omega
        · simp only [hm0, ↓reduceIte]
          refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
          · intro w hw
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hw_snoc : w = boolSnoc (Fin.init w) true := by
              have hlast : w (Fin.last p) = true := hw.1.2.1
              rw [← hlast]; exact (boolSnoc_init_self w).symm
            have h0 : Fin.init w ⟨0, hp0⟩ = false := by simpa [Fin.init] using hw.1.1
            have hprev : Fin.init w ⟨p - 1, by omega⟩ = false := by simpa [Fin.init] using hw.2
            have hwt := bsWordWeight_snoc (Fin.init w) true
            rw [← hw_snoc, hw.1.2.2.1] at hwt; simp only [↓reduceIte] at hwt
            have hblk := circBlockCount_snoc_of_zero hp0 (Fin.init w) h0 true
            rw [← hw_snoc, hw.1.2.2.2, hprev] at hblk; simp at hblk
            exact ⟨h0, hprev, by omega, by omega⟩
          · intro w1 hw1 w2 hw2 hinit
            have h1 : w1 (Fin.last p) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2.2.1
            have h2 : w2 (Fin.last p) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2.2.1
            rw [← boolSnoc_init_self w1, ← boolSnoc_init_self w2, h1, h2, hinit]
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨boolSnoc u true, ?_, by funext i; simp [Fin.init, boolSnoc_castSucc]⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have h0' : boolSnoc u true ⟨0, Nat.succ_pos p⟩ = false := by
              have : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = (⟨0, hp0⟩ : Fin p).castSucc := rfl
              rw [this, boolSnoc_castSucc]; exact hu.1
            have hprev' : boolSnoc u true ⟨p - 1, by omega⟩ = false := by
              have : (⟨p - 1, by omega⟩ : Fin (p + 1)) = (⟨p - 1, by omega⟩ : Fin p).castSucc := rfl
              rw [this, boolSnoc_castSucc]; exact hu.2.1
            have hwt : bsWordWeight (boolSnoc u true) = k := by
              rw [bsWordWeight_snoc, hu.2.2.1]; simp; omega
            have hblk : circBlockCount (boolSnoc u true) = m := by
              rw [circBlockCount_snoc_of_zero hp0 u hu.1 true, hu.2.1, hu.2.2.2]; simp; omega
            exact ⟨⟨h0', boolSnoc_last u true, hwt, hblk⟩, hprev'⟩
  · unfold linEndZeroCount linEndOneCount
    simp only [Nat.succ_pos, hp0, ↓reduceDIte]
    set S := Finset.univ.filter fun w : Fin (p + 1) → Bool =>
      w ⟨0, Nat.succ_pos p⟩ = false ∧ w ⟨p, Nat.lt_succ_self p⟩ = false ∧
      bsWordWeight w = k ∧ circBlockCount w = m
    have hsplit : S.card = (S.filter fun w => w ⟨p - 1, by omega⟩ = false).card +
        (S.filter fun w => w ⟨p - 1, by omega⟩ = true).card := by
      have h := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S
        (fun w : Fin (p + 1) → Bool => w ⟨p - 1, by omega⟩ = false))
      rw [Finset.filter_union_filter_not_eq] at h
      have hneg : (S.filter fun w => ¬ w ⟨p - 1, by omega⟩ = false) =
          (S.filter fun w => w ⟨p - 1, by omega⟩ = true) := by
        ext w; simp only [Finset.mem_filter]; cases w ⟨p - 1, by omega⟩ <;> simp
      rw [hneg] at h; exact h
    change S.card = _
    rw [hsplit]
    congr 1
    · refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hw_snoc : w = boolSnoc (Fin.init w) false := by
          have hlast : w (Fin.last p) = false := hw.1.2.1
          rw [← hlast]; exact (boolSnoc_init_self w).symm
        have h0 : Fin.init w ⟨0, hp0⟩ = false := by simpa [Fin.init] using hw.1.1
        have hprev : Fin.init w ⟨p - 1, by omega⟩ = false := by simpa [Fin.init] using hw.2
        have hwt := bsWordWeight_snoc (Fin.init w) false
        rw [← hw_snoc, hw.1.2.2.1] at hwt; simp at hwt
        have hblk := circBlockCount_snoc_of_zero hp0 (Fin.init w) h0 false
        rw [← hw_snoc, hw.1.2.2.2] at hblk; simp at hblk
        exact ⟨h0, hprev, hwt.symm, hblk.symm⟩
      · intro w1 hw1 w2 hw2 hinit
        have h1 : w1 (Fin.last p) = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2.2.1
        have h2 : w2 (Fin.last p) = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2.2.1
        rw [← boolSnoc_init_self w1, ← boolSnoc_init_self w2, h1, h2, hinit]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨boolSnoc u false, ?_, by funext i; simp [Fin.init, boolSnoc_castSucc]⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0' : boolSnoc u false ⟨0, Nat.succ_pos p⟩ = false := by
          have : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = (⟨0, hp0⟩ : Fin p).castSucc := rfl
          rw [this, boolSnoc_castSucc]; exact hu.1
        have hprev' : boolSnoc u false ⟨p - 1, by omega⟩ = false := by
          have : (⟨p - 1, by omega⟩ : Fin (p + 1)) = (⟨p - 1, by omega⟩ : Fin p).castSucc := rfl
          rw [this, boolSnoc_castSucc]; exact hu.2.1
        have hwt : bsWordWeight (boolSnoc u false) = k := by
          rw [bsWordWeight_snoc, hu.2.2.1]; simp
        have hblk : circBlockCount (boolSnoc u false) = m := by
          rw [circBlockCount_snoc_of_zero hp0 u hu.1 false, hu.2.2.2]; simp
        exact ⟨⟨h0', boolSnoc_last u false, hwt, hblk⟩, hprev'⟩
    · refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hw_snoc : w = boolSnoc (Fin.init w) false := by
          have hlast : w (Fin.last p) = false := hw.1.2.1
          rw [← hlast]; exact (boolSnoc_init_self w).symm
        have h0 : Fin.init w ⟨0, hp0⟩ = false := by simpa [Fin.init] using hw.1.1
        have hprev : Fin.init w ⟨p - 1, by omega⟩ = true := by simpa [Fin.init] using hw.2
        have hwt := bsWordWeight_snoc (Fin.init w) false
        rw [← hw_snoc, hw.1.2.2.1] at hwt; simp at hwt
        have hblk := circBlockCount_snoc_of_zero hp0 (Fin.init w) h0 false
        rw [← hw_snoc, hw.1.2.2.2] at hblk; simp at hblk
        exact ⟨h0, hprev, hwt.symm, hblk.symm⟩
      · intro w1 hw1 w2 hw2 hinit
        have h1 : w1 (Fin.last p) = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2.2.1
        have h2 : w2 (Fin.last p) = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2.2.1
        rw [← boolSnoc_init_self w1, ← boolSnoc_init_self w2, h1, h2, hinit]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨boolSnoc u false, ?_, by funext i; simp [Fin.init, boolSnoc_castSucc]⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0' : boolSnoc u false ⟨0, Nat.succ_pos p⟩ = false := by
          have : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = (⟨0, hp0⟩ : Fin p).castSucc := rfl
          rw [this, boolSnoc_castSucc]; exact hu.1
        have hprev' : boolSnoc u false ⟨p - 1, by omega⟩ = true := by
          have : (⟨p - 1, by omega⟩ : Fin (p + 1)) = (⟨p - 1, by omega⟩ : Fin p).castSucc := rfl
          rw [this, boolSnoc_castSucc]; exact hu.2.1
        have hwt : bsWordWeight (boolSnoc u false) = k := by
          rw [bsWordWeight_snoc, hu.2.2.1]; simp
        have hblk : circBlockCount (boolSnoc u false) = m := by
          rw [circBlockCount_snoc_of_zero hp0 u hu.1 false, hu.2.2.2]; simp
        exact ⟨⟨h0', boolSnoc_last u false, hwt, hblk⟩, hprev'⟩

private theorem linEnd_closed_form (p : ℕ) (hp : 1 ≤ p) :
    ∀ k m : ℕ,
      linEndOneCount p k m =
        (if 1 ≤ m ∧ m ≤ k ∧ k < p then Nat.choose (k - 1) (m - 1) * Nat.choose (p - k - 1) (m - 1) else 0) ∧
      linEndZeroCount p k m =
        (if k = 0 ∧ m = 0 then 1
         else if 1 ≤ m ∧ m ≤ k ∧ k < p then Nat.choose (k - 1) (m - 1) * Nat.choose (p - k - 1) m else 0) := by
  induction p, hp using Nat.le_induction with
  | base =>
    intro k m
    constructor
    · unfold linEndOneCount
      simp only [Nat.one_pos, ↓reduceDIte, Nat.sub_self]
      have hcond : ¬ (1 ≤ m ∧ m ≤ k ∧ k < 1) := by omega
      simp only [hcond, ↓reduceIte]
      rw [Finset.card_eq_zero]; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h0, h1, _, _⟩; rw [h0] at h1; exact Bool.noConfusion h1
    · unfold linEndZeroCount
      simp only [Nat.one_pos, ↓reduceDIte, Nat.sub_self]
      have hcond2 : ¬ (1 ≤ m ∧ m ≤ k ∧ k < 1) := by omega
      simp only [hcond2, ↓reduceIte]
      by_cases h00 : k = 0 ∧ m = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
        have hsing : (Finset.univ.filter fun w : Fin 1 → Bool =>
            w ⟨0, Nat.one_pos⟩ = false ∧ w ⟨0, Nat.one_pos⟩ = false ∧
            bsWordWeight w = 0 ∧ circBlockCount w = 0) = {fun _ => false} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h0, _, _, _⟩; funext i; have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.2; omega)
            rw [this, h0]
          · rintro rfl; refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide
        rw [hsing, Finset.card_singleton]
      · simp only [h00, ↓reduceIte]
        rw [Finset.card_eq_zero]; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, _, hwt, hblk⟩
        have hw : w = fun _ => false := by
          funext i; have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.2; omega); rw [this, h0]
        subst hw
        have h1 : bsWordWeight (fun _ : Fin 1 => false) = 0 := by decide
        have h2 : circBlockCount (fun _ : Fin 1 => false) = 0 := by decide
        exact h00 ⟨by omega, by omega⟩
  | succ p hp ih =>
    intro k m
    have hrec := linEnd_pascal_recurrence hp k m
    constructor
    · rw [hrec.1]
      by_cases hk0 : k = 0
      · subst hk0
        have hnot : ¬ (1 ≤ m ∧ m ≤ 0 ∧ 0 < p + 1) := by omega
        simp only [eq_false hnot, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        rw [(ih (k - 1) m).1]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · simp only [hm0, ↓reduceIte]
          rw [(ih (k - 1) (m - 1)).2]
          by_cases hvalid : 1 ≤ m ∧ m ≤ k ∧ k < p + 1
          · simp only [eq_true hvalid, ↓reduceIte]
            by_cases hk1 : k = 1
            · subst hk1
              have hm1 : m = 1 := by omega
              subst hm1
              simp
            · by_cases hm1 : m = 1
              · subst hm1
                have hc1 : 1 ≤ 1 ∧ 1 ≤ k - 1 ∧ k - 1 < p := by omega
                have hne1 : k - 1 ≠ 0 := by omega
                have hnot3 : ¬ (1 ≤ 0 ∧ 0 ≤ k - 1 ∧ k - 1 < p) := by omega
                rw [show (1 - 1 : ℕ) = 0 from rfl]
                simp only [eq_true hc1, hne1, false_and, eq_false hnot3, ↓reduceIte,
                  Nat.choose_zero_right, mul_one, add_zero]
              · have hc2 : 1 ≤ m - 1 ∧ m - 1 ≤ k - 1 ∧ k - 1 < p := by omega
                have hnot0 : ¬ (k - 1 = 0 ∧ m - 1 = 0) := by omega
                have hsubp : p + 1 - k - 1 = p - (k - 1) - 1 := by omega
                rw [hsubp]
                simp only [eq_false hnot0, eq_true hc2, ↓reduceIte]
                by_cases hmk : m = k
                · subst hmk
                  have hnot1 : ¬ (1 ≤ m ∧ m ≤ m - 1 ∧ m - 1 < p) := by omega
                  simp only [eq_false hnot1, ↓reduceIte, zero_add]
                  rw [Nat.choose_self, Nat.choose_self]
                · have hc1 : 1 ≤ m ∧ m ≤ k - 1 ∧ k - 1 < p := by omega
                  simp only [eq_true hc1, ↓reduceIte]
                  rw [← add_mul]
                  congr 1
                  have hks : k - 1 = (k - 2) + 1 := by omega
                  have hms : m - 1 = (m - 2) + 1 := by omega
                  have hk1s : k - 1 - 1 = k - 2 := by omega
                  have hm1s : m - 1 - 1 = m - 2 := by omega
                  rw [hk1s, hm1s, hks, hms, Nat.choose_succ_succ, add_comm]
          · simp only [eq_false hvalid, ↓reduceIte]
            have h1 : ¬ (1 ≤ m ∧ m ≤ k - 1 ∧ k - 1 < p) := by omega
            have h2 : ¬ (k - 1 = 0 ∧ m - 1 = 0) := by omega
            have h3 : ¬ (1 ≤ m - 1 ∧ m - 1 ≤ k - 1 ∧ k - 1 < p) := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]
    · rw [hrec.2, (ih k m).2, (ih k m).1]
      by_cases h00 : k = 0 ∧ m = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp
      · simp only [eq_false h00, ↓reduceIte]
        by_cases hvalid : 1 ≤ m ∧ m ≤ k ∧ k < p + 1
        · simp only [eq_true hvalid, ↓reduceIte]
          by_cases hkp : k = p
          · subst hkp
            have hnot : ¬ (1 ≤ m ∧ m ≤ k ∧ k < k) := by omega
            simp only [eq_false hnot, ↓reduceIte, add_zero]
            have h0 : k + 1 - k - 1 = 0 := by omega
            rw [h0, Nat.choose_eq_zero_of_lt (show 0 < m by omega), mul_zero]
          · have hc : 1 ≤ m ∧ m ≤ k ∧ k < p := by omega
            simp only [eq_true hc, ↓reduceIte]
            rw [← mul_add]
            congr 1
            have hsp : p + 1 - k - 1 = (p - k - 1) + 1 := by omega
            have hms : m = (m - 1) + 1 := by omega
            rw [hsp]
            conv_rhs => rw [hms]
            rw [Nat.choose_succ_succ, add_comm]
            conv_lhs => rw [hms]
            rfl
        · simp only [eq_false hvalid, ↓reduceIte]
          have hnot : ¬ (1 ≤ m ∧ m ≤ k ∧ k < p) := by omega
          simp only [eq_false hnot, ↓reduceIte]

private theorem bsWordWeight_bsRot1 {p : ℕ} (w : Fin p → Bool) :
    bsWordWeight (bsRot1 w) = bsWordWeight w := by
  unfold bsWordWeight bsRot1
  refine Finset.card_bij (fun i _ => finSuccModEquiv p i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ h; exact (finSuccModEquiv p).injective h
  · intro j hj
    refine ⟨(finSuccModEquiv p).symm j, ?_, (finSuccModEquiv p).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change w (finSuccModEquiv p ((finSuccModEquiv p).symm j)) = true
    rwa [Equiv.apply_symm_apply]

private theorem circBlockCount_bsRot1 {p : ℕ} (w : Fin p → Bool) :
    circBlockCount (bsRot1 w) = circBlockCount w := by
  unfold circBlockCount bsRot1
  refine Finset.card_bij (fun i _ => finSuccModEquiv p i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ h; exact (finSuccModEquiv p).injective h
  · intro j hj
    refine ⟨(finSuccModEquiv p).symm j, ?_, (finSuccModEquiv p).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change w (finSuccModEquiv p ((finSuccModEquiv p).symm j)) = true ∧
      w (finSuccModEquiv p (finSuccModEquiv p ((finSuccModEquiv p).symm j))) = false
    rw [Equiv.apply_symm_apply]
    exact hj

private theorem bsRot1_iter_apply {p : ℕ} (hp : 0 < p) (t : ℕ) (w : Fin p → Bool) (i : Fin p) :
    ((bsRot1^[t]) w) i = w ⟨(i.1 + t) % p, Nat.mod_lt _ hp⟩ := by
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (bsRot1 w)]
    unfold bsRot1; congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private theorem bsWordWeight_bsRot1_iter {p : ℕ} (t : ℕ) (w : Fin p → Bool) :
    bsWordWeight ((bsRot1^[t]) w) = bsWordWeight w := by
  induction t generalizing w with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, ih, bsWordWeight_bsRot1]

private theorem circBlockCount_bsRot1_iter {p : ℕ} (t : ℕ) (w : Fin p → Bool) :
    circBlockCount ((bsRot1^[t]) w) = circBlockCount w := by
  induction t generalizing w with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, ih, circBlockCount_bsRot1]

/-- **Exact Circular Wald–Wolfowitz Joint Law (`[CG4.3]`)**:
For EVERY `p ≥ 1`, `1 ≤ m`, `m ≤ k`, `k + m ≤ p`:
1. `m * #{w ∈ {0,1}^p : o(w) = k ∧ m(w) = m} = p * C(k - 1, m - 1) * C(p - k - 1, m - 1)`,
2. `#{w ∈ {0,1}^p : o(w) = k ∧ m(w) = m} = (p * C(k - 1, m - 1) * C(p - k - 1, m - 1)) / m`! -/
theorem card_circWeight_and_blockCount_eq {p k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hkp : k + m ≤ p) :
    m * (Finset.univ.filter fun w : Fin p → Bool => bsWordWeight w = k ∧ circBlockCount w = m).card =
      p * Nat.choose (k - 1) (m - 1) * Nat.choose (p - k - 1) (m - 1) ∧
    (Finset.univ.filter fun w : Fin p → Bool => bsWordWeight w = k ∧ circBlockCount w = m).card =
      (p * Nat.choose (k - 1) (m - 1) * Nat.choose (p - k - 1) (m - 1)) / m := by
  have hp0 : 0 < p := by omega
  set W := Finset.univ.filter fun w : Fin p → Bool => bsWordWeight w = k ∧ circBlockCount w = m
  -- Double count pairs (w, i) ∈ W × Fin p with w i = true ∧ w ((i+1)%p) = false
  let pairs : Finset ((Fin p → Bool) × Fin p) :=
    (W ×ˢ (Finset.univ : Finset (Fin p))).filter fun wi =>
      wi.1 wi.2 = true ∧ wi.1 (finSuccModEquiv p wi.2) = false
  have hcount1 : pairs.card = m * W.card := by
    have hfib : pairs.card = ∑ w ∈ W, (pairs.filter fun wi => wi.1 = w).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := W)]
      intro wi hwi; exact (Finset.mem_product.mp (Finset.mem_filter.mp hwi).1).1
    rw [hfib]
    have hterm : ∀ w ∈ W, (pairs.filter fun wi => wi.1 = w).card = m := by
      intro w hw
      have hm_eq : circBlockCount w = m := (Finset.mem_filter.mp hw).2.2
      rw [← hm_eq]; unfold circBlockCount
      refine Finset.card_bij (fun wi _ => wi.2) ?_ ?_ ?_
      · intro wi hwi
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hwi ⊢
        rcases hwi with ⟨⟨_, htr⟩, rfl⟩; exact htr
      · intro wi1 h1 wi2 h2 h
        have e1 : wi1.1 = w := (Finset.mem_filter.mp h1).2
        have e2 : wi2.1 = w := (Finset.mem_filter.mp h2).2
        exact Prod.ext (e1.trans e2.symm) h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(w, i), ?_, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hw, hi⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount2 : pairs.card = p * linEndOneCount p k m := by
    have hfib : pairs.card = ∑ i : Fin p, (pairs.filter fun wi => wi.2 = i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)]
      intro _ _; exact Finset.mem_univ _
    rw [hfib]
    have hterm : ∀ i : Fin p, (pairs.filter fun wi => wi.2 = i).card = linEndOneCount p k m := by
      intro i
      unfold linEndOneCount; simp only [hp0, ↓reduceDIte]
      let t := (i.1 + 1) % p
      refine Finset.card_bij (fun wi _ => (bsRot1^[t]) wi.1) ?_ ?_ ?_
      · intro wi hwi
        simp only [pairs, W, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hwi ⊢
        rcases hwi with ⟨⟨⟨hwt, hblk⟩, htr⟩, rfl⟩
        have h0_eq : ((bsRot1^[t]) wi.1) ⟨0, hp0⟩ = false := by
          rw [bsRot1_iter_apply hp0]; dsimp only [t]
          have : (⟨(0 + (wi.2.1 + 1) % p) % p, Nat.mod_lt _ hp0⟩ : Fin p) = finSuccModEquiv p wi.2 := by
            apply Fin.ext; simp only [finSuccModEquiv, Equiv.coe_fn_mk, zero_add, Nat.mod_mod]
          rw [this]; exact htr.2
        have hl_eq : ((bsRot1^[t]) wi.1) ⟨p - 1, by omega⟩ = true := by
          rw [bsRot1_iter_apply hp0]; dsimp only [t]
          have : (⟨(p - 1 + (wi.2.1 + 1) % p) % p, Nat.mod_lt _ hp0⟩ : Fin p) = wi.2 := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show p - 1 + (wi.2.1 + 1) = wi.2.1 + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt wi.2.2]
          rw [this]; exact htr.1
        exact ⟨h0_eq, hl_eq, by rw [bsWordWeight_bsRot1_iter, hwt], by rw [circBlockCount_bsRot1_iter, hblk]⟩
      · intro wi1 h1 wi2 h2 heq
        have e1 : wi1.2 = i := (Finset.mem_filter.mp h1).2
        have e2 : wi2.2 = i := (Finset.mem_filter.mp h2).2
        have hw_eq : wi1.1 = wi2.1 := by
          funext j
          have happly := congrFun heq ⟨(j.1 + p - t) % p, Nat.mod_lt _ hp0⟩
          rw [bsRot1_iter_apply hp0, bsRot1_iter_apply hp0] at happly
          have hidx : (⟨((j.1 + p - t) % p + t) % p, Nat.mod_lt _ hp0⟩ : Fin p) = j := by
            apply Fin.ext; dsimp only
            have ht_lt : t < p := Nat.mod_lt _ hp0
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show j.1 + p - t + t = j.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
          rwa [hidx] at happly
        exact Prod.ext hw_eq (e1.trans e2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let s := (p - t) % p
        let w : Fin p → Bool := (bsRot1^[s]) u
        have hrot_back : (bsRot1^[t]) w = u := by
          funext j
          dsimp only [w]
          rw [bsRot1_iter_apply hp0, bsRot1_iter_apply hp0]
          congr 1; apply Fin.ext; dsimp only
          have ht_lt : t < p := Nat.mod_lt _ hp0
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.1 + t + s = j.1 + (t + (p - t) % p) by omega]
          by_cases ht0 : t = 0
          · simp [ht0, Nat.mod_eq_of_lt j.2]
          · rw [Nat.mod_eq_of_lt (by omega : p - t < p), show t + (p - t) = p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        refine ⟨(w, i), ?_, hrot_back⟩
        simp only [pairs, W, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
        refine ⟨⟨by rw [bsWordWeight_bsRot1_iter, hu.2.2.1],
            by rw [circBlockCount_bsRot1_iter, hu.2.2.2]⟩, ?_, ?_⟩
        · have h1 := congrFun hrot_back ⟨p - 1, by omega⟩
          rw [bsRot1_iter_apply hp0] at h1
          have hidx : (⟨(p - 1 + t) % p, Nat.mod_lt _ hp0⟩ : Fin p) = i := by
            apply Fin.ext; dsimp only [t]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show p - 1 + (i.1 + 1) = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          rw [hidx] at h1; exact h1.trans hu.2.1
        · have h2 := congrFun hrot_back ⟨0, hp0⟩
          rw [bsRot1_iter_apply hp0] at h2
          have hidx : (⟨(0 + t) % p, Nat.mod_lt _ hp0⟩ : Fin p) = finSuccModEquiv p i := by
            apply Fin.ext; simp only [t, finSuccModEquiv, Equiv.coe_fn_mk, zero_add, Nat.mod_mod]
          rw [hidx] at h2; exact h2.trans hu.1
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlin := (linEnd_closed_form p hp0 k m).1
  have hvalid : 1 ≤ m ∧ m ≤ k ∧ k < p := by omega
  simp only [eq_true hvalid, ↓reduceIte] at hlin
  have hmul : m * W.card = p * Nat.choose (k - 1) (m - 1) * Nat.choose (p - k - 1) (m - 1) := by
    rw [← hcount1, hcount2, hlin]; ring
  refine ⟨hmul, ?_⟩
  rw [← hmul, Nat.mul_div_right _ (by omega : 0 < m)]

/-! ### Exact Möbius Primitive Total & Positive `m`-Cycle Formulas (`[CG4.4]`) -/

/-- Minimal-period (primitive) circular word predicate on `Fin p → Bool`. -/
def IsPrimCircWord {p : ℕ} (w : Fin p → Bool) : Prop :=
  1 ≤ p ∧ ∀ d : ℕ, 1 ≤ d → d < p → d ∣ p → (bsRot1^[d]) w ≠ w

/-- Primitive circular words of length `p` with `m` `1`-blocks. -/
noncomputable def primCircBlockWords (p m : ℕ) : Finset (Fin p → Bool) :=
  Finset.univ.filter fun w : Fin p → Bool => IsPrimCircWord w ∧ circBlockCount w = m

/-- Positive circular words of length `p` with `m` `1`-blocks (`1 ≤ o(w)` and `3^{o(w)} < 2^p`,
equivalent to `0 < bsRat w` by `bsRat_sign_trichotomy`). -/
noncomputable def posCircBlockWords (p m : ℕ) : Finset (Fin p → Bool) :=
  Finset.univ.filter fun w : Fin p → Bool =>
    circBlockCount w = m ∧ 1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ p

/-- Primitive positive circular words of length `p` with `m` `1`-blocks. -/
noncomputable def primPosCircBlockWords (p m : ℕ) : Finset (Fin p → Bool) :=
  Finset.univ.filter fun w : Fin p → Bool =>
    IsPrimCircWord w ∧ circBlockCount w = m ∧ 1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ p

/-- Repeat a word `u : Fin d → Bool` periodically to length `p` (when `d ∣ p`, `0 < d`). -/
private def repeatCircWord {d p : ℕ} (hd : 0 < d) (u : Fin d → Bool) : Fin p → Bool :=
  fun i => u ⟨i.1 % d, Nat.mod_lt _ hd⟩

private theorem bsWordWeight_repeatCircWord {d p : ℕ} (hd : 0 < d) (hdvd : d ∣ p)
    (u : Fin d → Bool) :
    bsWordWeight (repeatCircWord (p := p) hd u) = (p / d) * bsWordWeight u := by
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : d * q / d = q := Nat.mul_div_right q hd
  rw [hdiv]
  unfold bsWordWeight repeatCircWord
  have hcard : (Finset.univ.filter fun i : Fin (d * q) => u ⟨i.1 % d, Nat.mod_lt _ hd⟩ = true).card =
      ((Finset.univ : Finset (Fin q)) ×ˢ
        (Finset.univ.filter fun r : Fin d => u r = true)).card := by
    refine Finset.card_bij
      (fun i _ => (⟨i.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (by have := i.2; nlinarith)⟩,
        ⟨i.1 % d, Nat.mod_lt _ hd⟩)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hi ⊢
      exact hi
    · intro i1 _ i2 _ h
      have hq := congrArg (fun x : Fin q × Fin d => x.1.1) h
      have hr := congrArg (fun x : Fin q × Fin d => x.2.1) h
      dsimp only at hq hr
      have e1 := Nat.div_add_mod i1.1 d
      have e2 := Nat.div_add_mod i2.1 d
      rw [hq] at e1
      exact Fin.ext (by omega)
    · rintro ⟨a, r⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
      have hlt : d * a.1 + r.1 < d * q := by
        have ha : a.1 + 1 ≤ q := a.2
        have hr : r.1 < d := r.2
        nlinarith
      refine ⟨⟨d * a.1 + r.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (d * a.1 + r.1) % d = r.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        have : (⟨(d * a.1 + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
        rwa [this]
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private theorem circBlockCount_repeatCircWord {d p : ℕ} (hd : 0 < d) (hdvd : d ∣ p)
    (u : Fin d → Bool) :
    circBlockCount (repeatCircWord (p := p) hd u) = (p / d) * circBlockCount u := by
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : d * q / d = q := Nat.mul_div_right q hd
  rw [hdiv]
  unfold circBlockCount repeatCircWord
  have hmod_next : ∀ i : Fin (d * q), ((i.1 + 1) % (d * q)) % d = (i.1 % d + 1) % d := by
    intro i
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d q), Nat.mod_add_mod]
  have hcard : (Finset.univ.filter fun i : Fin (d * q) =>
        u ⟨i.1 % d, Nat.mod_lt _ hd⟩ = true ∧
        u ⟨((i.1 + 1) % (d * q)) % d, Nat.mod_lt _ hd⟩ = false).card =
      ((Finset.univ : Finset (Fin q)) ×ˢ
        (Finset.univ.filter fun r : Fin d =>
          u r = true ∧ u ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ = false)).card := by
    refine Finset.card_bij
      (fun i _ => (⟨i.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (by have := i.2; nlinarith)⟩,
        ⟨i.1 % d, Nat.mod_lt _ hd⟩)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hidx : (⟨((i.1 + 1) % (d * q)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
          ⟨(i.1 % d + 1) % d, Nat.mod_lt _ hd⟩ := Fin.ext (hmod_next i)
      rw [hidx] at hi; exact hi.2
    · intro i1 _ i2 _ h
      have hq := congrArg (fun x : Fin q × Fin d => x.1.1) h
      have hr := congrArg (fun x : Fin q × Fin d => x.2.1) h
      dsimp only at hq hr
      have e1 := Nat.div_add_mod i1.1 d
      have e2 := Nat.div_add_mod i2.1 d
      rw [hq] at e1
      exact Fin.ext (by omega)
    · rintro ⟨a, r⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
      have hlt : d * a.1 + r.1 < d * q := by
        have ha : a.1 + 1 ≤ q := a.2
        have hr : r.1 < d := r.2
        nlinarith
      refine ⟨⟨d * a.1 + r.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (d * a.1 + r.1) % d = r.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        have hidx1 : (⟨(d * a.1 + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
        have hidx2 : (⟨((d * a.1 + r.1 + 1) % (d * q)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ := by
          apply Fin.ext; dsimp only
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d q), add_assoc, Nat.mul_add_mod]
        rw [hidx1, hidx2]; exact hmem
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
        · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Exact positivity invariance under period repetition: `3^(q * o) < 2^(q * d) ↔ 3^o < 2^d` (`q ≥ 1`). -/
theorem pow_three_lt_pow_two_mul_iff {q o d : ℕ} (hq : 1 ≤ q) :
    3 ^ (q * o) < 2 ^ (q * d) ↔ 3 ^ o < 2 ^ d := by
  rw [mul_comm q o, mul_comm q d, pow_mul, pow_mul]
  constructor
  · intro h; by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge q; omega
  · intro h; exact Nat.pow_lt_pow_left h (by omega)

/-- Minimal positive period of a circular word `w : Fin p → Bool` (`p ≥ 1`). -/
private noncomputable def circMinPeriod {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) : ℕ :=
  Nat.find (⟨p, hp, by
    funext i; rw [bsRot1_iter_apply hp]
    congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])⟩ :
      ∃ d : ℕ, 0 < d ∧ (bsRot1^[d]) w = w)

private theorem circMinPeriod_spec {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) :
    0 < circMinPeriod hp w ∧ (bsRot1^[circMinPeriod hp w]) w = w ∧
    ∀ k : ℕ, 0 < k → (bsRot1^[k]) w = w → circMinPeriod hp w ∣ k := by
  have hex : ∃ t : ℕ, 0 < t ∧ (bsRot1^[t]) w = w := ⟨p, hp, by
    funext i; rw [bsRot1_iter_apply hp]
    congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])⟩
  have hsp : 0 < circMinPeriod hp w ∧ (bsRot1^[circMinPeriod hp w]) w = w := Nat.find_spec hex
  set d := circMinPeriod hp w
  refine ⟨hsp.1, hsp.2, fun k hk hfix => ?_⟩
  have hrem : (bsRot1^[k % d]) w = w := by
    have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
    have hmul : ∀ q : ℕ, (bsRot1^[d * q]) w = w := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hsp.2]
    have h := hfix
    rw [hdiv, add_comm, Function.iterate_add_apply, hmul (k / d)] at h
    exact h
  by_contra hndvd
  have hrpos : 0 < k % d := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hrlt : k % d < d := Nat.mod_lt k hsp.1
  exact Nat.find_min hex hrlt ⟨hrpos, hrem⟩

private theorem circMinPeriod_dvd_p {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) :
    circMinPeriod hp w ∣ p :=
  (circMinPeriod_spec hp w).2.2 p hp (by
    funext i; rw [bsRot1_iter_apply hp]
    congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]))

private theorem isPrimCircWord_iff_minPeriod {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) :
    IsPrimCircWord w ↔ circMinPeriod hp w = p := by
  have hsp := circMinPeriod_spec hp w
  have hdvd := circMinPeriod_dvd_p hp w
  have hle : circMinPeriod hp w ≤ p := Nat.le_of_dvd hp hdvd
  constructor
  · rintro ⟨_, hprim⟩
    by_contra hne
    exact hprim (circMinPeriod hp w) hsp.1 (by omega) hdvd hsp.2.1
  · intro heq
    refine ⟨hp, fun d hd1 hdlt _ hfix => ?_⟩
    have hdiv := hsp.2.2 d hd1 hfix
    rw [heq] at hdiv
    have := Nat.le_of_dvd hd1 hdiv; omega

private theorem circWord_unique_prim_decomp {p : ℕ} (hp : 0 < p) (w : Fin p → Bool) :
    ∃! du : Σ d : {d : ℕ // d ∣ p ∧ 0 < d}, {u : Fin d.1 → Bool // IsPrimCircWord u},
      repeatCircWord (p := p) du.1.2.2 du.2.1 = w := by
  set d := circMinPeriod hp w
  have hsp := circMinPeriod_spec hp w
  have hdvd := circMinPeriod_dvd_p hp w
  have hd_le : d ≤ p := Nat.le_of_dvd hp hdvd
  let u : Fin d → Bool := fun j => w ⟨j.1, by omega⟩
  have hrep : repeatCircWord (p := p) hsp.1 u = w := by
    funext i
    dsimp only [repeatCircWord, u]
    have hmul : ∀ q : ℕ, (bsRot1^[d * q]) w = w := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hsp.2.1]
    have hdiv := Nat.div_add_mod i.1 d
    have happly := congrFun (hmul (i.1 / d)) ⟨i.1 % d, by have := Nat.mod_lt i.1 hsp.1; omega⟩
    rw [bsRot1_iter_apply hp] at happly
    have hidx : (⟨(i.1 % d + d * (i.1 / d)) % p, Nat.mod_lt _ hp⟩ : Fin p) = i := by
      apply Fin.ext; dsimp only; rw [add_comm, hdiv, Nat.mod_eq_of_lt i.2]
    rw [hidx] at happly; exact happly.symm
  have hu_prim : IsPrimCircWord u := by
    refine ⟨hsp.1, fun e he1 helt hedvd hfix => ?_⟩
    have hw_e : (bsRot1^[e]) w = w := by
      funext i
      rw [bsRot1_iter_apply hp, ← hrep]
      dsimp only [repeatCircWord]
      have hmod1 : ((i.1 + e) % p) % d = (i.1 % d + e) % d := by
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
      have hidx : (⟨((i.1 + e) % p) % d, Nat.mod_lt _ hsp.1⟩ : Fin d) =
          ⟨(i.1 % d + e) % d, Nat.mod_lt _ hsp.1⟩ := Fin.ext hmod1
      rw [hidx, ← bsRot1_iter_apply hsp.1 e u ⟨i.1 % d, Nat.mod_lt _ hsp.1⟩, hfix]
    have hdiv := hsp.2.2 e he1 hw_e
    have := Nat.le_of_dvd he1 hdiv; omega
  refine ⟨⟨⟨d, hdvd, hsp.1⟩, ⟨u, hu_prim⟩⟩, hrep, ?_⟩
  rintro ⟨⟨d', hdvd', hd'pos⟩, ⟨u', hu'prim⟩⟩ hrep'
  dsimp only at u' hu'prim hrep'
  have hw_d' : (bsRot1^[d']) w = w := by
    funext i; rw [bsRot1_iter_apply hp, ← hrep']
    dsimp only [repeatCircWord]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_mod_of_dvd _ hdvd', Nat.add_mod_right]
  have hd_dvd_d' : d ∣ d' := hsp.2.2 d' hd'pos hw_d'
  have hd_eq : d' = d := by
    by_contra hne
    have hlt : d < d' := lt_of_le_of_ne (Nat.le_of_dvd hd'pos hd_dvd_d') (Ne.symm hne)
    have hu'_d : (bsRot1^[d]) u' = u' := by
      funext j
      rw [bsRot1_iter_apply hd'pos]
      have hd'_le : d' ≤ p := Nat.le_of_dvd hp hdvd'
      have hj_lt : j.1 < d' := j.2
      have h1 := congrFun hrep' ⟨(j.1 + d) % d', by have := Nat.mod_lt (j.1 + d) hd'pos; omega⟩
      have h2 := congrFun hrep' ⟨j.1, by omega⟩
      dsimp only [repeatCircWord] at h1 h2
      have h1idx : (⟨((j.1 + d) % d') % d', Nat.mod_lt _ hd'pos⟩ : Fin d') =
          ⟨(j.1 + d) % d', Nat.mod_lt _ hd'pos⟩ := Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hd'pos))
      have h2idx : (⟨j.1 % d', Nat.mod_lt _ hd'pos⟩ : Fin d') = j := Fin.ext (Nat.mod_eq_of_lt hj_lt)
      rw [h1idx] at h1; rw [h2idx] at h2
      have h3 := congrFun hsp.2.1 ⟨j.1, by omega⟩
      rw [bsRot1_iter_apply hp] at h3
      have h4 := congrFun hrep' ⟨(j.1 + d) % p, Nat.mod_lt _ hp⟩
      dsimp only [repeatCircWord] at h4
      have h4idx : (⟨((j.1 + d) % p) % d', Nat.mod_lt _ hd'pos⟩ : Fin d') =
          ⟨(j.1 + d) % d', Nat.mod_lt _ hd'pos⟩ := Fin.ext (Nat.mod_mod_of_dvd _ hdvd')
      rw [h4idx] at h4
      rw [h4, h3, ← h2]
    exact hu'prim.2 d hsp.1 hlt hd_dvd_d' hu'_d
  subst hd_eq
  have hu_eq : u' = u := by
    funext j
    have hj_lt : j.1 < d := j.2
    have h1 := congrFun hrep' ⟨j.1, by omega⟩
    dsimp only [repeatCircWord] at h1
    have hidx : (⟨j.1 % d, Nat.mod_lt _ hsp.1⟩ : Fin d) = j := Fin.ext (Nat.mod_eq_of_lt hj_lt)
    rw [hidx] at h1; exact h1
  subst hu_eq; rfl

/-- Exact divisor-sum decomposition for BOTH total and positive circular `m`-block words:
for all `p ≥ 1, m ≥ 1`:
1. `2 * C(p, 2m) = ∑_{q ∣ gcd(p, m)} (primCircBlockWords (p / q) (m / q)).card`,
2. `(posCircBlockWords p m).card = ∑_{q ∣ gcd(p, m)} (primPosCircBlockWords (p / q) (m / q)).card`! -/
theorem divisor_sum_primCircBlockWords {p m : ℕ} (hp : 1 ≤ p) (_hm : 1 ≤ m) :
    2 * Nat.choose p (2 * m) =
      ∑ q ∈ (Nat.gcd p m).divisors, (primCircBlockWords (p / q) (m / q)).card ∧
    (posCircBlockWords p m).card =
      ∑ q ∈ (Nat.gcd p m).divisors, (primPosCircBlockWords (p / q) (m / q)).card := by
  have hp0 : 0 < p := hp
  have hgpos : 0 < Nat.gcd p m := Nat.gcd_pos_of_pos_left m hp0
  have hgen : ∀ (P_pos : Bool),
      (Finset.univ.filter fun w : Fin p → Bool =>
        circBlockCount w = m ∧ (P_pos = false ∨ (1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ p))).card =
      ∑ q ∈ (Nat.gcd p m).divisors,
        (Finset.univ.filter fun u : Fin (p / q) → Bool =>
          IsPrimCircWord u ∧ circBlockCount u = m / q ∧
            (P_pos = false ∨ (1 ≤ bsWordWeight u ∧ 3 ^ bsWordWeight u < 2 ^ (p / q)))).card := by
    intro P_pos
    set W := Finset.univ.filter fun w : Fin p → Bool =>
      circBlockCount w = m ∧ (P_pos = false ∨ (1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ p))
    let F : ℕ → Finset (Fin p → Bool) := fun q =>
      W.filter fun w => p / circMinPeriod hp0 w = q
    have hdisj : ((Nat.gcd p m).divisors : Set ℕ).PairwiseDisjoint F := by
      intro q1 _ q2 _ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro w _ h1 h2; exact hne (h1.symm.trans h2)
    have hunion : (Nat.gcd p m).divisors.biUnion F = W := by
      ext w; simp only [Finset.mem_biUnion, F, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hw, _⟩; exact hw
      · intro hw
        set d := circMinPeriod hp0 w
        have hd_pos := (circMinPeriod_spec hp0 w).1
        have hd_dvd := circMinPeriod_dvd_p hp0 w
        set q := p / d
        have hqp : q ∣ p := Nat.div_dvd_of_dvd hd_dvd
        obtain ⟨⟨⟨d', hdiv1, hd'pos⟩, ⟨u, hprim_u⟩⟩, hrep, _⟩ := circWord_unique_prim_decomp hp0 w
        dsimp only at u hprim_u hrep
        have hd_eq : d' = d := by
          have h1 := circMinPeriod_spec hp0 w
          have hd_dvd_d' : d ∣ d' := h1.2.2 d' hd'pos (by
            funext i; rw [bsRot1_iter_apply hp0, ← hrep]
            dsimp only [repeatCircWord]; congr 1; apply Fin.ext; dsimp only
            rw [Nat.mod_mod_of_dvd _ hdiv1, Nat.add_mod_right])
          by_contra hne
          have hlt : d < d' := lt_of_le_of_ne (Nat.le_of_dvd hd'pos hd_dvd_d') (Ne.symm hne)
          have hu_d : (bsRot1^[d]) u = u := by
            funext j; rw [bsRot1_iter_apply hd'pos]
            have hd'_le : d' ≤ p := Nat.le_of_dvd hp0 hdiv1
            have hj_lt : j.1 < d' := j.2
            have hb := congrFun hrep ⟨j.1, by omega⟩
            dsimp only [repeatCircWord] at hb
            have hbidx : (⟨j.1 % d', Nat.mod_lt _ hd'pos⟩ : Fin d') = j := Fin.ext (Nat.mod_eq_of_lt hj_lt)
            rw [hbidx] at hb
            have hc := congrFun h1.2.1 ⟨j.1, by omega⟩
            rw [bsRot1_iter_apply hp0] at hc
            have hd4 := congrFun hrep ⟨(j.1 + d) % p, Nat.mod_lt _ hp0⟩
            dsimp only [repeatCircWord] at hd4
            have h4idx : (⟨((j.1 + d) % p) % d', Nat.mod_lt _ hd'pos⟩ : Fin d') =
                ⟨(j.1 + d) % d', Nat.mod_lt _ hd'pos⟩ := Fin.ext (Nat.mod_mod_of_dvd _ hdiv1)
            rw [h4idx] at hd4
            rw [hd4, hc, ← hb]
          exact hprim_u.2 d hd_pos hlt hd_dvd_d' hu_d
        subst hd_eq
        have hblk := circBlockCount_repeatCircWord hd'pos hd_dvd u
        rw [hrep, (Finset.mem_filter.mp hw).2.1] at hblk
        have hqm : q ∣ m := ⟨circBlockCount u, by dsimp only [q]; omega⟩
        exact ⟨q, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hqp hqm, hgpos.ne'⟩, hw, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_dvd_g : q ∣ Nat.gcd p m := (Nat.mem_divisors.mp hq).1
    have hqp : q ∣ p := dvd_trans hq_dvd_g (Nat.gcd_dvd_left p m)
    have hqm : q ∣ m := dvd_trans hq_dvd_g (Nat.gcd_dvd_right p m)
    have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
    have hd_pos : 0 < p / q := Nat.div_pos (Nat.le_of_dvd hp0 hqp) hq_pos
    have hd_dvd : p / q ∣ p := Nat.div_dvd_of_dvd hqp
    have hp_div_d : p / (p / q) = q := Nat.div_div_self hqp hp0.ne'
    have hmul_q : q * (p / q) = p := Nat.mul_div_cancel' hqp
    have hmul_m : q * (m / q) = m := Nat.mul_div_cancel' hqm
    symm
    refine Finset.card_bij (fun u _ => repeatCircWord (p := p) hd_pos u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [F, W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hblk : circBlockCount (repeatCircWord (p := p) hd_pos u) = m := by
        rw [circBlockCount_repeatCircWord hd_pos hd_dvd u, hp_div_d, hu.2.1, hmul_m]
      have hpos_cond : P_pos = false ∨
          (1 ≤ bsWordWeight (repeatCircWord (p := p) hd_pos u) ∧
            3 ^ bsWordWeight (repeatCircWord (p := p) hd_pos u) < 2 ^ p) := by
        rcases hu.2.2 with hF | ⟨hwt1, hlt⟩
        · exact Or.inl hF
        · right
          rw [bsWordWeight_repeatCircWord hd_pos hd_dvd u, hp_div_d]
          refine ⟨by nlinarith, ?_⟩
          conv_rhs => rw [← hmul_q]
          exact (pow_three_lt_pow_two_mul_iff hq_pos).mpr hlt
      have hmin_eq : circMinPeriod hp0 (repeatCircWord (p := p) hd_pos u) = p / q := by
        have hsp := circMinPeriod_spec hp0 (repeatCircWord (p := p) hd_pos u)
        have hfix_d : (bsRot1^[p / q]) (repeatCircWord (p := p) hd_pos u) =
            repeatCircWord (p := p) hd_pos u := by
          funext i; rw [bsRot1_iter_apply hp0]; dsimp only [repeatCircWord]
          congr 1; apply Fin.ext; dsimp only
          rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.add_mod_right]
        have hdvd1 := hsp.2.2 (p / q) hd_pos hfix_d
        apply le_antisymm (Nat.le_of_dvd hd_pos hdvd1)
        by_contra hlt; push Not at hlt
        have hu_per : (bsRot1^[circMinPeriod hp0 (repeatCircWord (p := p) hd_pos u)]) u = u := by
          funext j; rw [bsRot1_iter_apply hd_pos]
          have hd_le : p / q ≤ p := Nat.le_of_dvd hp0 hd_dvd
          have h := congrFun hsp.2.1 ⟨j.1, by omega⟩
          rw [bsRot1_iter_apply hp0] at h
          dsimp only [repeatCircWord] at h
          have hidx1 : (⟨((j.1 + circMinPeriod hp0 (repeatCircWord (p := p) hd_pos u)) % p) % (p / q),
              Nat.mod_lt _ hd_pos⟩ : Fin (p / q)) =
              ⟨(j.1 + circMinPeriod hp0 (repeatCircWord (p := p) hd_pos u)) % (p / q),
                Nat.mod_lt _ hd_pos⟩ := Fin.ext (Nat.mod_mod_of_dvd _ hd_dvd)
          have hidx2 : (⟨j.1 % (p / q), Nat.mod_lt _ hd_pos⟩ : Fin (p / q)) = j :=
            Fin.ext (Nat.mod_eq_of_lt j.2)
          rw [hidx1, hidx2] at h; exact h
        exact hu.1.2 _ hsp.1 hlt hdvd1 hu_per
      exact ⟨⟨hblk, hpos_cond⟩, by rw [hmin_eq, hp_div_d]⟩
    · intro u1 _ u2 _ heq
      funext j
      have hd_le : p / q ≤ p := Nat.le_of_dvd hp0 hd_dvd
      have h := congrFun heq ⟨j.1, by omega⟩
      dsimp only [repeatCircWord] at h
      have hidx : (⟨j.1 % (p / q), Nat.mod_lt _ hd_pos⟩ : Fin (p / q)) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hidx] at h; exact h
    · intro w hw
      simp only [F, W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨⟨hblk, hpos_cond⟩, hq_eq⟩
      have hd_eq : circMinPeriod hp0 w = p / q := by
        have hd_dvd' := circMinPeriod_dvd_p hp0 w
        have hmul := Nat.mul_div_cancel' hd_dvd'
        rw [hq_eq] at hmul
        have := Nat.mul_div_cancel' hqp
        nlinarith
      have hd_le : p / q ≤ p := Nat.le_of_dvd hp0 hd_dvd
      let u : Fin (p / q) → Bool := fun j => w ⟨j.1, by omega⟩
      have hsp := circMinPeriod_spec hp0 w
      have hrep : repeatCircWord (p := p) hd_pos u = w := by
        funext i; dsimp only [repeatCircWord, u]
        have hmul_it : ∀ t : ℕ, (bsRot1^[circMinPeriod hp0 w * t]) w = w := by
          intro t; induction t with
          | zero => simp
          | succ t ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hsp.2.1]
        have hdiv := Nat.div_add_mod i.1 (p / q)
        have happly := congrFun (hmul_it (i.1 / (p / q))) ⟨i.1 % (p / q), by
          have := Nat.mod_lt i.1 hd_pos; omega⟩
        rw [bsRot1_iter_apply hp0, hd_eq] at happly
        have hidx : (⟨(i.1 % (p / q) + p / q * (i.1 / (p / q))) % p, Nat.mod_lt _ hp0⟩ : Fin p) = i := by
          apply Fin.ext; dsimp only; rw [add_comm, hdiv, Nat.mod_eq_of_lt i.2]
        rw [hidx] at happly; exact happly.symm
      have hu_prim : IsPrimCircWord u := by
        refine ⟨hd_pos, fun e he1 helt hedvd hfix => ?_⟩
        have hw_e : (bsRot1^[e]) w = w := by
          funext i; rw [bsRot1_iter_apply hp0, ← hrep]; dsimp only [repeatCircWord]
          have hmod1 : ((i.1 + e) % p) % (p / q) = (i.1 % (p / q) + e) % (p / q) := by
            rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_add_mod]
          have hidx : (⟨((i.1 + e) % p) % (p / q), Nat.mod_lt _ hd_pos⟩ : Fin (p / q)) =
              ⟨(i.1 % (p / q) + e) % (p / q), Nat.mod_lt _ hd_pos⟩ := Fin.ext hmod1
          rw [hidx, ← bsRot1_iter_apply hd_pos e u ⟨i.1 % (p / q), Nat.mod_lt _ hd_pos⟩, hfix]
        have hdiv := hsp.2.2 e he1 hw_e
        rw [hd_eq] at hdiv
        have := Nat.le_of_dvd he1 hdiv; omega
      have hu_blk : circBlockCount u = m / q := by
        have h := circBlockCount_repeatCircWord hd_pos hd_dvd u
        rw [hrep, hblk, hp_div_d] at h
        have := Nat.mul_div_cancel' hqm; nlinarith
      have hu_pos : P_pos = false ∨ (1 ≤ bsWordWeight u ∧ 3 ^ bsWordWeight u < 2 ^ (p / q)) := by
        rcases hpos_cond with hF | ⟨hwt1, hlt⟩
        · exact Or.inl hF
        · right
          have hw_wt := bsWordWeight_repeatCircWord hd_pos hd_dvd u
          rw [hrep, hp_div_d] at hw_wt
          rw [hw_wt] at hwt1 hlt
          have hu_wt1 : 1 ≤ bsWordWeight u := by
            by_contra h0
            have h0' : bsWordWeight u = 0 := by omega
            rw [h0', mul_zero] at hwt1; omega
          refine ⟨hu_wt1, ?_⟩
          conv_rhs at hlt => rw [← hmul_q]
          exact (pow_three_lt_pow_two_mul_iff hq_pos).mp hlt
      refine ⟨u, ?_, hrep⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu_prim, hu_blk, hu_pos⟩
  constructor
  · have hF := hgen false
    simp only [true_or, and_true] at hF
    rw [← card_circBlockCount_eq hp m]; exact hF
  · have hT := hgen true
    simp only [Bool.true_eq_false, false_or] at hT
    exact hT

/-- **Exact Möbius Primitive Total & Positive `m`-Cycle Formulas (`[CG4.4]`)**:
For EVERY `p ≥ 1` and `m ≥ 1`:
1. `((primCircBlockWords p m).card : ℤ) = ∑ d ∈ (Nat.gcd p m).divisors, μ(d) * (2 * C(p / d, 2 * (m / d)))`,
2. `((primPosCircBlockWords p m).card : ℤ) = ∑ d ∈ (Nat.gcd p m).divisors, μ(d) * (posCircBlockWords (p / d) (m / d)).card`! -/
theorem card_primCircBlockWords_moebius {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ((primCircBlockWords p m).card : ℤ) =
      ∑ d ∈ (Nat.gcd p m).divisors,
        (ArithmeticFunction.moebius d : ℤ) * ((2 * Nat.choose (p / d) (2 * (m / d)) : ℕ) : ℤ) ∧
    ((primPosCircBlockWords p m).card : ℤ) =
      ∑ d ∈ (Nat.gcd p m).divisors,
        (ArithmeticFunction.moebius d : ℤ) * ((posCircBlockWords (p / d) (m / d)).card : ℤ) := by
  have hgpos : 0 < Nat.gcd p m := Nat.gcd_pos_of_pos_left m hp
  set g := Nat.gcd p m
  set p0 := p / g
  set m0 := m / g
  have hp_eq : p = g * p0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p m)).symm
  have hm_eq : m = g * m0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p m)).symm
  have hp0_pos : 1 ≤ p0 := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p m)) hgpos
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right p m)) hgpos
  have hcop : Nat.Coprime p0 m0 := Nat.coprime_div_gcd_div_gcd hgpos
  have hgcd_mul : ∀ n : ℕ, Nat.gcd (n * p0) (n * m0) = n := fun n => by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  -- Apply standard 1-variable Möbius inversion on n ↦ (n * p0, n * m0)!
  have hinv_gen : ∀ (f gfun : ℕ → ℤ),
      (∀ n > 0, ∑ d ∈ n.divisors, f d = gfun n) →
      f g = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ) * gfun (g / d) := by
    intro f gfun hfg
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := gfun)).mp hfg g hgpos
    rw [← hinv]
    simp only [Int.cast_id]
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * gfun b)]
  constructor
  · let f : ℕ → ℤ := fun n => if n = 0 then 0 else ((primCircBlockWords (n * p0) (n * m0)).card : ℤ)
    let gfun : ℕ → ℤ := fun n => if n = 0 then 0 else ((2 * Nat.choose (n * p0) (2 * (n * m0)) : ℕ) : ℤ)
    have hfg : ∀ n > 0, ∑ d ∈ n.divisors, f d = gfun n := by
      intro n hn
      have hdiv_sum := (divisor_sum_primCircBlockWords (p := n * p0) (m := n * m0)
        (by nlinarith) (by nlinarith)).1
      rw [hgcd_mul n] at hdiv_sum
      simp only [gfun, hn.ne', ↓reduceIte]
      rw [hdiv_sum, Nat.cast_sum]
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn.ne'⟩
      · intro d1 h1 d2 h2 heq
        have e1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h1).1
        have e2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h2).1
        have hpos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp h1).1)
          (Nat.pos_of_mem_divisors h1)
        rw [heq] at e1; nlinarith
      · intro q hq
        refine ⟨n / q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, hn.ne'⟩,
          Nat.div_div_self (Nat.mem_divisors.mp hq).1 hn.ne'⟩
      · intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hp_rew : n * p0 / (n / d) = d * p0 := by
          rw [show n * p0 = (n / d) * (d * p0) by
            rw [← mul_assoc, Nat.div_mul_cancel hd_dvd],
            Nat.mul_div_right _ (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd))]
        have hm_rew : n * m0 / (n / d) = d * m0 := by
          rw [show n * m0 = (n / d) * (d * m0) by
            rw [← mul_assoc, Nat.div_mul_cancel hd_dvd],
            Nat.mul_div_right _ (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd))]
        simp only [f, hd0, ↓reduceIte]; rw [hp_rew, hm_rew]
    have hres := hinv_gen f gfun hfg
    simp only [f, hgpos.ne', ↓reduceIte] at hres
    rw [← hp_eq, ← hm_eq] at hres
    rw [hres]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hgd0 : g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hgpos (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_mem_divisors hd)).ne'
    have hpd : g / d * p0 = p / d := by
      have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [hp_eq, mul_comm g p0, Nat.mul_div_assoc p0 hd_dvd, mul_comm]
    have hmd : g / d * m0 = m / d := by
      have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [hm_eq, mul_comm g m0, Nat.mul_div_assoc m0 hd_dvd, mul_comm]
    simp only [gfun, hgd0, ↓reduceIte]; rw [hpd, hmd]
  · let f : ℕ → ℤ := fun n => if n = 0 then 0 else ((primPosCircBlockWords (n * p0) (n * m0)).card : ℤ)
    let gfun : ℕ → ℤ := fun n => if n = 0 then 0 else ((posCircBlockWords (n * p0) (n * m0)).card : ℤ)
    have hfg : ∀ n > 0, ∑ d ∈ n.divisors, f d = gfun n := by
      intro n hn
      have hdiv_sum := (divisor_sum_primCircBlockWords (p := n * p0) (m := n * m0)
        (by nlinarith) (by nlinarith)).2
      rw [hgcd_mul n] at hdiv_sum
      simp only [gfun, hn.ne', ↓reduceIte]
      rw [hdiv_sum, Nat.cast_sum]
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn.ne'⟩
      · intro d1 h1 d2 h2 heq
        have e1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h1).1
        have e2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h2).1
        have hpos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp h1).1)
          (Nat.pos_of_mem_divisors h1)
        rw [heq] at e1; nlinarith
      · intro q hq
        refine ⟨n / q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, hn.ne'⟩,
          Nat.div_div_self (Nat.mem_divisors.mp hq).1 hn.ne'⟩
      · intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hp_rew : n * p0 / (n / d) = d * p0 := by
          rw [show n * p0 = (n / d) * (d * p0) by
            rw [← mul_assoc, Nat.div_mul_cancel hd_dvd],
            Nat.mul_div_right _ (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd))]
        have hm_rew : n * m0 / (n / d) = d * m0 := by
          rw [show n * m0 = (n / d) * (d * m0) by
            rw [← mul_assoc, Nat.div_mul_cancel hd_dvd],
            Nat.mul_div_right _ (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd))]
        simp only [f, hd0, ↓reduceIte]; rw [hp_rew, hm_rew]
    have hres := hinv_gen f gfun hfg
    simp only [f, hgpos.ne', ↓reduceIte] at hres
    rw [← hp_eq, ← hm_eq] at hres
    rw [hres]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hgd0 : g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hgpos (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_mem_divisors hd)).ne'
    have hpd : g / d * p0 = p / d := by
      have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [hp_eq, mul_comm g p0, Nat.mul_div_assoc p0 hd_dvd, mul_comm]
    have hmd : g / d * m0 = m / d := by
      have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [hm_eq, mul_comm g m0, Nat.mul_div_assoc m0 hd_dvd, mul_comm]
    simp only [gfun, hgd0, ↓reduceIte]; rw [hpd, hmd]

/-! ### Exact Regularized Beta CDF Polynomial & Limit `P^+(p, m) / (2 C(p, 2m)) → I_{log_3 2}(m, m)` -/

/-- Exact closed-form Regularized Incomplete Beta polynomial `I_x(m, m)`:
`betaPoly m x = ∑_{j = m}^{2m - 1} C(2m - 1, j) * x^j * (1 - x)^{2m - 1 - j}` (ZERO integral library!). -/
def betaPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico m (2 * m), (Nat.choose (2 * m - 1) j : ℝ) * x ^ j * (1 - x) ^ (2 * m - 1 - j)

/-- Exact closed-form polynomials for `m = 1, 2, 3, 4, 5` (`[CG4.3]`). -/
theorem betaPoly_one_to_five (x : ℝ) :
    betaPoly 1 x = x ∧
    betaPoly 2 x = 3 * x ^ 2 - 2 * x ^ 3 ∧
    betaPoly 3 x = 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 ∧
    betaPoly 4 x = 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 ∧
    betaPoly 5 x = 126 * x ^ 5 - 420 * x ^ 6 + 540 * x ^ 7 - 315 * x ^ 8 + 70 * x ^ 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold betaPoly; simp
  · unfold betaPoly
    rw [show Finset.Ico 2 4 = {2, 3} by decide, Finset.sum_pair (by decide)]
    norm_num; ring
  · unfold betaPoly
    rw [show Finset.Ico 3 6 = {3, 4, 5} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have c1 : Nat.choose 5 3 = 10 := by decide
    have c2 : Nat.choose 5 4 = 5 := by decide
    have c3 : Nat.choose 5 5 = 1 := by decide
    rw [show 2 * 3 - 1 = 5 from rfl, c1, c2, c3]; norm_num; ring
  · unfold betaPoly
    rw [show Finset.Ico 4 8 = {4, 5, 6, 7} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have c1 : Nat.choose 7 4 = 35 := by decide
    have c2 : Nat.choose 7 5 = 21 := by decide
    have c3 : Nat.choose 7 6 = 7 := by decide
    have c4 : Nat.choose 7 7 = 1 := by decide
    rw [show 2 * 4 - 1 = 7 from rfl, c1, c2, c3, c4]; norm_num; ring
  · unfold betaPoly
    rw [show Finset.Ico 5 10 = {5, 6, 7, 8, 9} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have c1 : Nat.choose 9 5 = 126 := by decide
    have c2 : Nat.choose 9 6 = 84 := by decide
    have c3 : Nat.choose 9 7 = 36 := by decide
    have c4 : Nat.choose 9 8 = 9 := by decide
    have c5 : Nat.choose 9 9 = 1 := by decide
    rw [show 2 * 5 - 1 = 9 from rfl, c1, c2, c3, c4, c5]; norm_num; ring

theorem betaPoly_zero {m : ℕ} (hm : 1 ≤ m) : betaPoly m 0 = 0 := by
  unfold betaPoly
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
  rw [zero_pow (by omega), mul_zero, zero_mul]

theorem betaPoly_one {m : ℕ} (hm : 1 ≤ m) : betaPoly m 1 = 1 := by
  unfold betaPoly
  rw [Finset.sum_eq_single (2 * m - 1)]
  · simp [Nat.choose_self]
  · intro j hj hne
    have hlt : j < 2 * m - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
    have hsub : 2 * m - 1 - j ≠ 0 := by omega
    rw [sub_self, zero_pow hsub, mul_zero]
  · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h

/-- Exact derivative of `betaPoly m`:
`(betaPoly m)'(x) = ((2m - 1)! / ((m - 1)!)^2) * x^{m - 1} * (1 - x)^{m - 1}`! -/
theorem hasDerivAt_betaPoly {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (betaPoly m)
      (((Nat.factorial (2 * m - 1) : ℝ) / ((Nat.factorial (m - 1) : ℝ) ^ 2)) *
        x ^ (m - 1) * (1 - x) ^ (m - 1)) x := by
  set N := 2 * m - 1
  have hN : N = 2 * m - 1 := rfl
  -- Differentiate each term j ∈ [m, N]
  have hterm : ∀ j ∈ Finset.Ico m (2 * m),
      HasDerivAt (fun t : ℝ => (Nat.choose N j : ℝ) * t ^ j * (1 - t) ^ (N - j))
        ((Nat.choose N j : ℝ) * ((j : ℝ) * x ^ (j - 1) * (1 - x) ^ (N - j) -
          ((N - j : ℕ) : ℝ) * x ^ j * (1 - x) ^ (N - j - 1))) x := by
    intro j hj
    have h1 : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * x ^ (j - 1)) x := hasDerivAt_pow j x
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (N - j))
        (((N - j : ℕ) : ℝ) * (1 - x) ^ (N - j - 1) * (-1)) x := by
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      exact (hasDerivAt_pow (N - j) (1 - x)).comp x hsub
    have hprod := (h1.const_mul (Nat.choose N j : ℝ)).mul h2
    convert hprod using 1; ring
  have hsum := HasDerivAt.sum hterm
  have htele :
      (∑ j ∈ Finset.Ico m (2 * m),
        (Nat.choose N j : ℝ) * ((j : ℝ) * x ^ (j - 1) * (1 - x) ^ (N - j) -
          ((N - j : ℕ) : ℝ) * x ^ j * (1 - x) ^ (N - j - 1))) =
      (Nat.choose N m : ℝ) * (m : ℝ) * x ^ (m - 1) * (1 - x) ^ (m - 1) := by
    let F : ℕ → ℝ := fun j =>
      if j ≤ N then (Nat.choose N j : ℝ) * (j : ℝ) * x ^ (j - 1) * (1 - x) ^ (N - j) else 0
    have hdiff : ∀ j ∈ Finset.Ico m (2 * m),
        (Nat.choose N j : ℝ) * ((j : ℝ) * x ^ (j - 1) * (1 - x) ^ (N - j) -
          ((N - j : ℕ) : ℝ) * x ^ j * (1 - x) ^ (N - j - 1)) = F j - F (j + 1) := by
      intro j hj
      have hjle : j ≤ N := by have := (Finset.mem_Ico.mp hj).2; omega
      dsimp only [F]
      simp only [hjle, ↓reduceIte]
      by_cases hjN : j = N
      · subst hjN; simp only [show ¬ N + 1 ≤ N by omega, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
          zero_mul, sub_zero]; ring
      · have hj1le : j + 1 ≤ N := by omega
        simp only [hj1le, ↓reduceIte, Nat.add_sub_cancel]
        have hch : Nat.choose N j * (N - j) = Nat.choose N (j + 1) * (j + 1) := by
          have := Nat.choose_succ_right_eq N j; omega
        have hchR : (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) =
            (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hch
        have hsub : N - j - 1 = N - (j + 1) := by omega
        rw [hsub]; push_cast at hchR ⊢; linear_combination -hchR * (x ^ j * (1 - x) ^ (N - (j + 1)))
    rw [Finset.sum_congr rfl hdiff]
    have htel_sum : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Finset.Ico a b, (F j - F (j + 1)) = F a - F b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring
    rw [htel_sum m (2 * m) (by omega)]
    dsimp only [F]
    have hmle : m ≤ N := by omega
    have h2mgt : ¬ 2 * m ≤ N := by omega
    have hNm : N - m = m - 1 := by omega
    simp only [hmle, h2mgt, ↓reduceIte, sub_zero, hNm]
  have hcoef : (Nat.choose N m : ℝ) * (m : ℝ) =
      (Nat.factorial (2 * m - 1) : ℝ) / ((Nat.factorial (m - 1) : ℝ) ^ 2) := by
    have hfact := Nat.choose_mul_factorial_mul_factorial (show m ≤ N by omega)
    have hNm : N - m = m - 1 := by omega
    have hmf : Nat.factorial m = m * Nat.factorial (m - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [Nat.factorial_succ]
    rw [hNm, hmf] at hfact
    have hfactR : (Nat.choose N m : ℝ) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
        (Nat.factorial (m - 1) : ℝ) = (Nat.factorial N : ℝ) := by exact_mod_cast hfact
    have hne : (Nat.factorial (m - 1) : ℝ) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hne]
    linarith only [hfactR]
  rw [htele, hcoef] at hsum
  have hfun : (fun t : ℝ => ∑ i ∈ Finset.Ico m (2 * m),
      (Nat.choose N i : ℝ) * t ^ i * (1 - t) ^ (N - i)) = betaPoly m := by
    funext t; rfl
  convert hsum using 1
  ext t; simp [betaPoly, N]

/-- Elementary falling-factorial asymptotic: for fixed `r : ℕ`,
`|C(k, r) - k^r / r!| ≤ C_r * p^{r - 1}`? Even simpler: `|C(k, r) / p^r - (k / p)^r / r!| → 0`
uniformly in `k ≤ p` as `p → ∞`! -/
private theorem choose_div_pow_sub_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p k : ℕ, 1 ≤ p → k ≤ p →
      |(Nat.choose k r : ℝ) / (p : ℝ) ^ r - ((k : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)| ≤
        C / (p : ℝ) := by
  induction r with
  | zero =>
    refine ⟨0, le_rfl, fun p k _ _ => by simp⟩
  | succ r ih =>
    rcases ih with ⟨C, hC0, hC⟩
    refine ⟨C + (r + 1 : ℝ), by positivity, fun p k hp hkp => ?_⟩
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hkpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
    have hkp_div : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr hkpR
    have hfact_pos : (0 : ℝ) < (Nat.factorial (r + 1) : ℝ) := by positivity
    -- Identity: (r + 1) * C(k, r + 1) = (k - r) * C(k, r)
    have hch_id : ((Nat.choose k (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) =
        (if r ≤ k then ((k - r : ℕ) : ℝ) else 0) * (Nat.choose k r : ℝ) := by
      by_cases hrk : r ≤ k
      · simp only [hrk, ↓reduceIte]
        have h := Nat.choose_succ_right_eq k r
        have hR : (Nat.choose k (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            (Nat.choose k r : ℝ) * ((k - r : ℕ) : ℝ) := by exact_mod_cast h
        linarith only [hR]
      · simp only [hrk, ↓reduceIte, zero_mul]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    by_cases hrk : r ≤ k
    · simp only [hrk, ↓reduceIte] at hch_id
      have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
      rw [hsub] at hch_id
      have hLHS : (Nat.choose k (r + 1) : ℝ) / (p : ℝ) ^ (r + 1) =
          (((k : ℝ) / (p : ℝ)) - (r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
            ((Nat.choose k r : ℝ) / (p : ℝ) ^ r) := by
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hp_ne : (p : ℝ) ≠ 0 := hpR.ne'
        have hpr_ne : (p : ℝ) ^ r ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hr1, hp_ne, hpr_ne]
        linarith only [hch_id]
      have hRHS : ((k : ℝ) / (p : ℝ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) =
          ((k : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
            (((k : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      have hsplit : (Nat.choose k (r + 1) : ℝ) / (p : ℝ) ^ (r + 1) -
          ((k : ℝ) / (p : ℝ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) =
          ((k : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
            ((Nat.choose k r : ℝ) / (p : ℝ) ^ r - ((k : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)) -
          ((r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) * ((Nat.choose k r : ℝ) / (p : ℝ) ^ r) := by
        rw [hLHS, hRHS]; ring
      rw [hsplit]
      have hch_le : (Nat.choose k r : ℝ) / (p : ℝ) ^ r ≤ 1 := by
        have h1 : (Nat.choose k r : ℝ) ≤ (k : ℝ) ^ r := by
          have : Nat.choose k r ≤ k ^ r := by
            have := Nat.descFactorial_le_pow k r
            have h2 := Nat.descFactorial_eq_factorial_mul_choose k r
            have h3 : 1 ≤ Nat.factorial r := Nat.factorial_pos r
            nlinarith
          exact_mod_cast this
        have h2 : (k : ℝ) ^ r ≤ (p : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hkpR r
        exact (div_le_one (by positivity)).mpr (le_trans h1 h2)
      have hterm1 : |((k : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
          ((Nat.choose k r : ℝ) / (p : ℝ) ^ r - ((k : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ))| ≤
          C / (p : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hfac_le : ((k : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) ≤ 1 := by
          have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          exact (div_le_one (by positivity)).mpr (le_trans hkp_div h1)
        calc ((k : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
                |(Nat.choose k r : ℝ) / (p : ℝ) ^ r - ((k : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)|
            ≤ 1 * (C / (p : ℝ)) := mul_le_mul hfac_le (hC p k hp hkp) (abs_nonneg _) zero_le_one
          _ = C / (p : ℝ) := one_mul _
      have hterm2 : |((r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) *
          ((Nat.choose k r : ℝ) / (p : ℝ) ^ r)| ≤ (r + 1 : ℝ) / (p : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hfac : ((r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) ≤ (r + 1 : ℝ) / (p : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          calc ((r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ)
              ≤ (r : ℝ) / (p : ℝ) := div_le_self (by positivity) h1
            _ ≤ (r + 1 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hpR.le
        calc ((r : ℝ) / (p : ℝ)) / ((r + 1 : ℕ) : ℝ) * ((Nat.choose k r : ℝ) / (p : ℝ) ^ r)
            ≤ ((r + 1 : ℝ) / (p : ℝ)) * 1 := mul_le_mul hfac hch_le (by positivity) (by positivity)
          _ = (r + 1 : ℝ) / (p : ℝ) := mul_one _
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ C / (p : ℝ) + (r + 1 : ℝ) / (p : ℝ) := add_le_add hterm1 hterm2
        _ = (C + (r + 1 : ℝ)) / (p : ℝ) := by ring
    · -- k < r: C(k, r + 1) = 0 and (k / p)^(r + 1) / (r + 1)! ≤ k / p ≤ r / p!
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      have hk_lt : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show k ≤ r by omega)
      have h1 : ((k : ℝ) / (p : ℝ)) ^ (r + 1) ≤ (k : ℝ) / (p : ℝ) := by
        rw [pow_succ]
        calc ((k : ℝ) / (p : ℝ)) ^ r * ((k : ℝ) / (p : ℝ))
            ≤ 1 ^ r * ((k : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hkp_div r) (by positivity)
          _ = (k : ℝ) / (p : ℝ) := by simp
      have h2 : (1 : ℝ) ≤ (Nat.factorial (r + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (r + 1)
      calc ((k : ℝ) / (p : ℝ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ)
          ≤ ((k : ℝ) / (p : ℝ)) ^ (r + 1) := div_le_self (by positivity) h2
        _ ≤ (k : ℝ) / (p : ℝ) := h1
        _ ≤ (C + (r + 1 : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hpR.le

/-- **Exact Regularized Beta CDF Limit for Fixed-`m` Positive Rational Cycles (`[CG4.3]`)**:
For EVERY `m ≥ 1`:
`lim_{p → ∞} (posCircBlockWords p m).card / (2 * Nat.choose p (2 * m)) = betaPoly m (Real.log 2 / Real.log 3)`! -/
theorem tendsto_posCircBlock_ratio_betaPoly {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun p : ℕ => ((posCircBlockWords p m).card : ℝ) / (2 * (Nat.choose p (2 * m) : ℝ)))
      atTop (nhds (betaPoly m (Real.log 2 / Real.log 3))) := by
  set x : ℝ := Real.log 2 / Real.log 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := div_pos hlog2 hlog3
  have hx1 : x < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  set cm : ℝ := (Nat.factorial (2 * m - 1) : ℝ) / ((Nat.factorial (m - 1) : ℝ) ^ 2)
  have hcm_pos : 0 < cm := by positivity
  -- Express (posCircBlockWords p m).card via Circular Wald–Wolfowitz for p ≥ 4 * m + 10
  let K : ℕ → ℕ := fun p => Nat.floor ((p : ℝ) * x)
  have hK_iff : ∀ p k : ℕ, 1 ≤ p → (3 ^ k < 2 ^ p ↔ k ≤ K p) := by
    intro p k hp
    have hlog_iff : 3 ^ k < 2 ^ p ↔ (k : ℝ) < (p : ℝ) * x := by
      constructor
      · intro h
        have hR : (3 : ℝ) ^ k < (2 : ℝ) ^ p := by exact_mod_cast h
        have hl := Real.log_lt_log (by positivity) hR
        rw [Real.log_pow, Real.log_pow] at hl
        dsimp only [x]; rw [mul_div_assoc', lt_div_iff₀ hlog3]; linarith only [hl]
      · intro h
        dsimp only [x] at h; rw [mul_div_assoc', lt_div_iff₀ hlog3] at h
        have hl : Real.log ((3 : ℝ) ^ k) < Real.log ((2 : ℝ) ^ p) := by
          rw [Real.log_pow, Real.log_pow]; linarith only [h]
        have hR : (3 : ℝ) ^ k < (2 : ℝ) ^ p := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hl
        exact_mod_cast hR
    rw [hlog_iff]
    constructor
    · intro hlt; exact Nat.le_floor (le_of_lt hlt)
    · intro hle
      have hleR : (k : ℝ) ≤ (p : ℝ) * x := le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
      rcases lt_or_eq_of_le hleR with hlt | heq
      · exact hlt
      · exfalso
        have hl : Real.log ((3 : ℝ) ^ k) = Real.log ((2 : ℝ) ^ p) := by
          rw [Real.log_pow, Real.log_pow]; dsimp only [x] at heq
          rw [← mul_div_assoc] at heq
          exact (eq_div_iff hlog3.ne').mp heq
        have hpowR : (3 : ℝ) ^ k = (2 : ℝ) ^ p :=
          Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hl
        have hpowN : 3 ^ k = 2 ^ p := by exact_mod_cast hpowR
        have hodd : Odd (3 ^ k) := Odd.pow (by decide)
        have hev : Even (2 ^ p) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        rw [hpowN] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hK_tendsto : Tendsto (fun p : ℕ => (K p : ℝ) / (p : ℝ)) atTop (nhds x) := by
    have hlo : Tendsto (fun p : ℕ => x - 1 / (p : ℝ)) atTop (nhds x) := by
      have h0 : Tendsto (fun p : ℕ => (1 : ℝ) / (p : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun p hp => ?_⟩
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have h1 : (p : ℝ) * x - 1 < (K p : ℝ) := Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hpR]; field_simp [hpR.ne']; linarith only [h1]
    · refine eventually_atTop.mpr ⟨1, fun p hp => ?_⟩
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      rw [div_le_iff₀ hpR]; linarith only [Nat.floor_le (by positivity : 0 ≤ (p : ℝ) * x)]
  have hbeta_cont : Continuous (betaPoly m) := by
    unfold betaPoly; fun_prop
  have hbeta_lim : Tendsto (fun p : ℕ => betaPoly m ((K p : ℝ) / (p : ℝ))) atTop (nhds (betaPoly m x)) :=
    (hbeta_cont.tendsto x).comp hK_tendsto
  let g : ℝ → ℝ := fun t => cm * t ^ (m - 1) * (1 - t) ^ (m - 1)
  have hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |g a - g b| ≤ L * |a - b| := by
    let g' : ℝ → ℝ := fun t => cm * (((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ (m - 1) -
      t ^ (m - 1) * (((m - 1 : ℕ) : ℝ) * (1 - t) ^ (m - 2)))
    have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s ^ (m - 1)) (((m - 1 : ℕ) : ℝ) * t ^ (m - 2)) t :=
        hasDerivAt_pow (m - 1) t
      have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m - 1))
          (((m - 1 : ℕ) : ℝ) * (1 - t) ^ (m - 2) * (-1)) t :=
        (hasDerivAt_pow (m - 1) (1 - t)).comp t hsub
      have hprod := (h1.const_mul cm).mul h2
      convert hprod using 1; dsimp only [g']; ring
    have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ cm * (2 * (m : ℝ)) := by
      intro t ⟨ht0, ht1⟩
      rw [Real.norm_eq_abs]; dsimp only [g']
      rw [abs_mul, abs_of_pos hcm_pos]
      have h1t : 0 ≤ 1 - t := by linarith
      have h1t1 : 1 - t ≤ 1 := by linarith
      have hp1 : t ^ (m - 2) ≤ 1 := pow_le_one₀ ht0 ht1
      have hp2 : (1 - t) ^ (m - 1) ≤ 1 := pow_le_one₀ h1t h1t1
      have hp3 : t ^ (m - 1) ≤ 1 := pow_le_one₀ ht0 ht1
      have hp4 : (1 - t) ^ (m - 2) ≤ 1 := pow_le_one₀ h1t h1t1
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have ha1 : |((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ (m - 1)| ≤ (m : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        calc ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ (m - 1)
            ≤ (m : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul hm1 hp1 (by positivity) (by positivity))
              hp2 (by positivity) (by positivity)
          _ = (m : ℝ) := by ring
      have ha2 : |t ^ (m - 1) * (((m - 1 : ℕ) : ℝ) * (1 - t) ^ (m - 2))| ≤ (m : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        calc t ^ (m - 1) * (((m - 1 : ℕ) : ℝ) * (1 - t) ^ (m - 2))
            ≤ 1 * ((m : ℝ) * 1) := mul_le_mul hp3 (mul_le_mul hm1 hp4 (by positivity) (by positivity))
              (by positivity) zero_le_one
          _ = (m : ℝ) := by ring
      have htr : |_| ≤ (m : ℝ) + (m : ℝ) := le_trans (abs_sub _ _) (add_le_add ha1 ha2)
      nlinarith only [hcm_pos, htr]
    refine ⟨cm * (2 * (m : ℝ)), by positivity, fun a b ha0 ha1 hb0 hb1 => ?_⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (s := Set.Icc (0 : ℝ) 1) (C := cm * (2 * (m : ℝ)))
      (fun t _ => (hdg t).hasDerivWithinAt) hg'_bd (convex_Icc 0 1) ⟨hb0, hb1⟩ ⟨ha0, ha1⟩
    simpa only [Real.norm_eq_abs] using hmv
  rcases hg_lip with ⟨L, hL0, hL⟩
  have hriemann : Tendsto (fun p : ℕ =>
      (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ)))
      atTop (nhds (betaPoly m x)) := by
    have hdiff_le : ∀ᶠ p : ℕ in atTop,
        |betaPoly m ((K p : ℝ) / (p : ℝ)) -
          (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ))| ≤ L / (p : ℝ) := by
      refine eventually_atTop.mpr ⟨1, fun p hp => ?_⟩
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have hKp_le : K p ≤ p := by
        have hlt : (p : ℝ) * x ≤ (p : ℝ) := by nlinarith
        exact Nat.floor_le_of_le (by exact_mod_cast hlt)
      have htel : betaPoly m ((K p : ℝ) / (p : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (K p),
            (betaPoly m ((k : ℝ) / (p : ℝ)) - betaPoly m (((k - 1 : ℕ) : ℝ) / (p : ℝ))) := by
        have hgen : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
            (betaPoly m ((k : ℝ) / (p : ℝ)) - betaPoly m (((k - 1 : ℕ) : ℝ) / (p : ℝ))) =
            betaPoly m ((n : ℝ) / (p : ℝ)) := by
          intro n; induction n with
          | zero => simp [betaPoly_zero hm]
          | succ n ih =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
        exact (hgen (K p)).symm
      rw [htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.Icc 1 (K p), _|
          ≤ ∑ k ∈ Finset.Icc 1 (K p),
              |betaPoly m ((k : ℝ) / (p : ℝ)) - betaPoly m (((k - 1 : ℕ) : ℝ) / (p : ℝ)) -
                1 / (p : ℝ) * g ((k : ℝ) / (p : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 (K p), L / ((p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hkK := (Finset.mem_Icc.mp hk).2
            have ha_lt_b : ((k - 1 : ℕ) : ℝ) / (p : ℝ) < (k : ℝ) / (p : ℝ) := by
              rw [div_lt_div_iff_of_pos_right hpR]; exact_mod_cast (show k - 1 < k by omega)
            obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope (betaPoly m) g ha_lt_b
              (fun t _ => (hasDerivAt_betaPoly hm t).continuousAt.continuousWithinAt)
              (fun t _ => hasDerivAt_betaPoly hm t)
            have hstep : (k : ℝ) / (p : ℝ) - ((k - 1 : ℕ) : ℝ) / (p : ℝ) = 1 / (p : ℝ) := by
              rw [← sub_div, Nat.cast_sub hk1]; push_cast; ring
            have heq_mv : betaPoly m ((k : ℝ) / (p : ℝ)) - betaPoly m (((k - 1 : ℕ) : ℝ) / (p : ℝ)) =
                1 / (p : ℝ) * g c := by
              rw [hstep] at hmv
              have hne : (1 / (p : ℝ)) ≠ 0 := by positivity
              have := (eq_div_iff hne).mp hmv
              linarith only [this]
            rw [heq_mv, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))]
            have hc0 : 0 ≤ c := le_trans (by positivity) hc1.le
            have hkp1 : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (le_trans hkK hKp_le))
            have hc1' : c ≤ 1 := le_trans hc2.le hkp1
            have hdist : |c - (k : ℝ) / (p : ℝ)| ≤ 1 / (p : ℝ) := by
              rw [abs_le]; constructor <;> linarith only [hc1, hc2, hstep]
            calc 1 / (p : ℝ) * |g c - g ((k : ℝ) / (p : ℝ))|
                ≤ 1 / (p : ℝ) * (L * |c - (k : ℝ) / (p : ℝ)|) :=
                  mul_le_mul_of_nonneg_left (hL c _ hc0 hc1' (by positivity) hkp1) (by positivity)
              _ ≤ 1 / (p : ℝ) * (L * (1 / (p : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hL0) (by positivity)
              _ = L / (p : ℝ) ^ 2 := by ring
        _ = (K p : ℝ) * (L / (p : ℝ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (p : ℝ) * (L / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hKp_le) (by positivity)
        _ = L / (p : ℝ) := by field_simp [hpR.ne']
    have hzero : Tendsto (fun p : ℕ => L / (p : ℝ)) atTop (nhds 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul L
      simpa [div_eq_mul_inv] using this
    have hdiff0 : Tendsto (fun p : ℕ =>
        betaPoly m ((K p : ℝ) / (p : ℝ)) -
          (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ))) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N1, hN1⟩ := hzero ε hε
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hdiff_le
      refine ⟨max N1 N2, fun p hp => ?_⟩
      have h1 := hN1 p (le_trans (le_max_left _ _) hp)
      have h2 := hN2 p (le_trans (le_max_right _ _) hp)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt h2 h1
    have hsub := hbeta_lim.sub hdiff0
    simp only [sub_zero] at hsub
    exact hsub.congr fun p => by ring
  -- Step 3: Compare (posCircBlockWords p m).card / (2 * C(p, 2m)) with R(p) via choose_div_pow_sub_le!
  -- First prove (posCircBlockWords p m).card / p^(2m - 1) → (1 / (m * (2m - 1)!)) * betaPoly m x,
  -- and (2 * C(p, 2m)) / p^(2m) → 2 / (2m)! = 1 / (m * (2m - 1)!)!
  obtain ⟨C1, hC1_nn, hC1⟩ := choose_div_pow_sub_le (m - 1)
  obtain ⟨C2, hC2_nn, hC2⟩ := choose_div_pow_sub_le (2 * m)
  have hden_lim : Tendsto (fun p : ℕ => (2 * (Nat.choose p (2 * m) : ℝ)) / (p : ℝ) ^ (2 * m))
      atTop (nhds (2 / (Nat.factorial (2 * m) : ℝ))) := by
    have h0 : Tendsto (fun p : ℕ => 2 * (C2 / (p : ℝ))) atTop (nhds 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 * C2)
      simpa [div_eq_mul_inv, mul_assoc] using this
    rw [Metric.tendsto_atTop] at h0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h0 ε hε
    refine ⟨max N 1, fun p hp => ?_⟩
    have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hbd := hC2 p p hp1 le_rfl
    rw [div_self hpR.ne', one_pow] at hbd
    have hdist : |2 * (Nat.choose p (2 * m) : ℝ) / (p : ℝ) ^ (2 * m) - 2 / (Nat.factorial (2 * m) : ℝ)| ≤
        2 * (C2 / (p : ℝ)) := by
      have heq : 2 * (Nat.choose p (2 * m) : ℝ) / (p : ℝ) ^ (2 * m) - 2 / (Nat.factorial (2 * m) : ℝ) =
          2 * ((Nat.choose p (2 * m) : ℝ) / (p : ℝ) ^ (2 * m) - 1 / (Nat.factorial (2 * m) : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hbd (by norm_num)
    have hlt := hN p (le_trans (le_max_left _ _) hp)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [Real.dist_eq]; exact lt_of_le_of_lt hdist hlt
  have hnum_lim : Tendsto (fun p : ℕ =>
      ((posCircBlockWords p m).card : ℝ) / (p : ℝ) ^ (2 * m))
      atTop (nhds ((2 / (Nat.factorial (2 * m) : ℝ)) * betaPoly m x)) := by
    -- Express (posCircBlockWords p m).card = ∑_{k = m}^{K p} (p/m) * C(k-1, m-1) * C(p-k-1, m-1)
    -- for all large p (where K p ≤ p - m)!
    have hKp_ev : ∀ᶠ p : ℕ in atTop, m + 1 ≤ K p ∧ K p + m ≤ p := by
      have h1 : ∀ᶠ p : ℕ in atTop, (m + 2 : ℝ) / x ≤ (p : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      have h2 : ∀ᶠ p : ℕ in atTop, (m : ℝ) / (1 - x) ≤ (p : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      filter_upwards [h1, h2] with p hp1 hp2
      have hpx1 : (m + 2 : ℝ) ≤ (p : ℝ) * x := by
        have := (div_le_iff₀ hx0).mp hp1; linarith only [this]
      have hpx2 : (p : ℝ) * x + (m : ℝ) ≤ (p : ℝ) := by
        have := (div_le_iff₀ (sub_pos.mpr hx1)).mp hp2; linarith only [this]
      constructor
      · have : (m + 1 : ℕ) ≤ K p := Nat.le_floor (by push_cast; linarith only [hpx1])
        exact this
      · have hle : (K p : ℝ) ≤ (p : ℝ) * x := Nat.floor_le (by positivity)
        have hle2 : (K p + m : ℝ) ≤ (p : ℝ) := by linarith only [hle, hpx2]
        exact_mod_cast hle2
    have hcm_scale : (2 / (Nat.factorial (2 * m) : ℝ)) * cm =
        1 / ((m : ℝ) * (Nat.factorial (m - 1) : ℝ) ^ 2) := by
      dsimp only [cm]
      have h2mf : Nat.factorial (2 * m) = (2 * m) * Nat.factorial (2 * m - 1) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
        rw [hr, Nat.factorial_succ, Nat.succ_sub_one]
      have h2mfR : (Nat.factorial (2 * m) : ℝ) = 2 * (m : ℝ) * (Nat.factorial (2 * m - 1) : ℝ) := by
        exact_mod_cast h2mf
      rw [h2mfR]
      have hne1 : (m : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * m - 1) : ℝ) ≠ 0 := by positivity
      have hne3 : (Nat.factorial (m - 1) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
    have hR_scaled : Tendsto (fun p : ℕ =>
        (2 / (Nat.factorial (2 * m) : ℝ)) *
          ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ))))
        atTop (nhds ((2 / (Nat.factorial (2 * m) : ℝ)) * betaPoly m x)) :=
      hriemann.const_mul _
    -- Show difference between scaled posCircBlockWords and scaled Riemann sum is O(1 / p) → 0!
    set B : ℝ := (2 * C1 + 2 * (m : ℝ) + (m : ℝ) + 1) / (m : ℝ) +
      (2 / (Nat.factorial (2 * m) : ℝ)) * cm * (m : ℝ)
    have hdiff_ev : ∀ᶠ p : ℕ in atTop,
        |((posCircBlockWords p m).card : ℝ) / (p : ℝ) ^ (2 * m) -
          (2 / (Nat.factorial (2 * m) : ℝ)) *
            ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ)))| ≤
          B / (p : ℝ) := by
      filter_upwards [hKp_ev, eventually_ge_atTop (max 2 (2 * m))] with p ⟨hKlo, hKhi⟩ hp_ge
      have hp1 : 1 ≤ p := by omega
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hfib : ((posCircBlockWords p m).card : ℝ) =
          ∑ k ∈ Finset.Icc m (K p),
            ((p : ℝ) / (m : ℝ)) * (Nat.choose (k - 1) (m - 1) : ℝ) * (Nat.choose (p - k - 1) (m - 1) : ℝ) := by
        have hmaps : ∀ w ∈ posCircBlockWords p m, bsWordWeight w ∈ Finset.Icc m (K p) := by
          intro w hw
          simp only [posCircBlockWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_Icc.mpr ⟨?_, (hK_iff p _ hp1).mp hw.2.2⟩
          -- circBlockCount w ≤ bsWordWeight w (each 1→0 transition sits at a 1-position!)
          have hle : circBlockCount w ≤ bsWordWeight w := by
            unfold circBlockCount bsWordWeight
            exact Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
          omega
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := (Finset.mem_Icc.mp hk).1
        have hkK := (Finset.mem_Icc.mp hk).2
        have hww := (card_circWeight_and_blockCount_eq hm hkm (by omega : k + m ≤ p)).1
        have hfilt_eq : (posCircBlockWords p m).filter (fun w => bsWordWeight w = k) =
            Finset.univ.filter fun w : Fin p → Bool => bsWordWeight w = k ∧ circBlockCount w = m := by
          ext w; simp only [posCircBlockWords, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hblk, _, _⟩, rfl⟩; exact ⟨rfl, hblk⟩
          · rintro ⟨hwk, hblk⟩; rw [hwk]; exact ⟨⟨hblk, by omega, (hK_iff p k hp1).mpr hkK⟩, rfl⟩
        rw [hfilt_eq]
        have hwwR : (m : ℝ) * ((Finset.univ.filter fun w : Fin p → Bool =>
            bsWordWeight w = k ∧ circBlockCount w = m).card : ℝ) =
            (p : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ) * (Nat.choose (p - k - 1) (m - 1) : ℝ) := by
          exact_mod_cast hww
        have hmne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hmne]; linarith only [hwwR]
      have hsplit_R : (2 / (Nat.factorial (2 * m) : ℝ)) *
          ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ))) =
          (2 / (Nat.factorial (2 * m) : ℝ)) *
            ((1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ))) +
          (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
            (1 / (m : ℝ)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
              ((1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) := by
        have hIcc : Finset.Icc 1 (K p) = Finset.Ico 1 m ∪ Finset.Icc m (K p) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Icc m (K p)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
        rw [hIcc, Finset.sum_union hdisj, mul_add, mul_add]
        congr 1
        rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g]
        calc 2 / (Nat.factorial (2 * m) : ℝ) * (cm * ((k : ℝ) / (p : ℝ)) ^ (m - 1) * (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1))
            = (2 / (Nat.factorial (2 * m) : ℝ) * cm) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) * (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1)) := by ring
          _ = (1 / ((m : ℝ) * (Nat.factorial (m - 1) : ℝ) ^ 2)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) * (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1)) := by rw [hcm_scale]
          _ = _ := by ring
      have hLHS_rew : ((posCircBlockWords p m).card : ℝ) / (p : ℝ) ^ (2 * m) =
          (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
            (1 / (m : ℝ)) * ((Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) *
              ((Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) := by
        rw [hfib, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : (p : ℝ) ^ (2 * m) = (p : ℝ) * (p : ℝ) * (p : ℝ) ^ (m - 1) * (p : ℝ) ^ (m - 1) := by
          calc (p : ℝ) ^ (2 * m) = (p : ℝ) ^ (1 + 1 + (m - 1) + (m - 1)) := by congr 1; omega
            _ = (p : ℝ) * (p : ℝ) * (p : ℝ) ^ (m - 1) * (p : ℝ) ^ (m - 1) := by simp only [pow_add, pow_one]
        rw [hpow]; field_simp [hpR.ne']
      rw [hLHS_rew, hsplit_R]
      have hbd1 : |(2 / (Nat.factorial (2 * m) : ℝ)) *
          ((1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ)))| ≤
          ((2 / (Nat.factorial (2 * m) : ℝ)) * cm * (m : ℝ)) / (p : ℝ) := by
        rw [abs_of_nonneg (by
          refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_))
          dsimp only [g]; have hkm := (Finset.mem_Ico.mp hk).2
          have hle1 : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (show k ≤ p by omega))
          exact mul_nonneg (mul_nonneg hcm_pos.le (by positivity)) (pow_nonneg (by linarith) _))]
        have hsum_le : ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ)) ≤ (m : ℝ) * cm := by
          calc ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ))
              ≤ ∑ _k ∈ Finset.Ico 1 m, cm := Finset.sum_le_sum fun k hk => by
                dsimp only [g]
                have hkm := (Finset.mem_Ico.mp hk).2
                have hnn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
                have hle1 : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (show k ≤ p by omega))
                have hp1' : ((k : ℝ) / (p : ℝ)) ^ (m - 1) ≤ 1 := pow_le_one₀ hnn hle1
                have hp2' : (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
                nlinarith [mul_le_mul hp1' hp2' (by positivity) zero_le_one]
            _ = ((m - 1 : ℕ) : ℝ) * cm := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ (m : ℝ) * cm := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hcm_pos.le
        have hfac_nn : 0 ≤ (2 / (Nat.factorial (2 * m) : ℝ)) * (1 / (p : ℝ)) := by positivity
        calc (2 / (Nat.factorial (2 * m) : ℝ)) * ((1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ)))
            = ((2 / (Nat.factorial (2 * m) : ℝ)) * (1 / (p : ℝ))) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ)) := by ring
          _ ≤ ((2 / (Nat.factorial (2 * m) : ℝ)) * (1 / (p : ℝ))) * ((m : ℝ) * cm) :=
              mul_le_mul_of_nonneg_left hsum_le hfac_nn
          _ = ((2 / (Nat.factorial (2 * m) : ℝ)) * cm * (m : ℝ)) / (p : ℝ) := by ring
      have hbd2 : |(1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
            ((1 / (m : ℝ)) * ((Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) *
              ((Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) -
            (1 / (m : ℝ)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
              ((1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)))| ≤
          ((2 * C1 + 2 * (m : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (p : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))]
        have hterm_bd : ∀ k ∈ Finset.Icc m (K p),
            |(1 / (m : ℝ)) * ((Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) *
              ((Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) -
            (1 / (m : ℝ)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
              ((1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))| ≤
            ((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ) := by
          intro k hk
          have hkm := (Finset.mem_Icc.mp hk).1
          have hkK := (Finset.mem_Icc.mp hk).2
          have hkp : k ≤ p := by omega
          set A1 := (Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)
          set B1 := ((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)
          set A2 := (Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)
          set B2 := (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)
          have hA1_le : A1 ≤ 1 := by
            dsimp only [A1]
            have h1 : Nat.choose (k - 1) (m - 1) ≤ (k - 1) ^ (m - 1) := by
              have := Nat.descFactorial_le_pow (k - 1) (m - 1)
              have h2 := Nat.descFactorial_eq_factorial_mul_choose (k - 1) (m - 1)
              have h3 := Nat.factorial_pos (m - 1); nlinarith
            have h2 : (k - 1) ^ (m - 1) ≤ p ^ (m - 1) := Nat.pow_le_pow_left (by omega) _
            exact (div_le_one (by positivity)).mpr (by exact_mod_cast le_trans h1 h2)
          have hB2_le : B2 ≤ 1 := by
            dsimp only [B2]
            have hnn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
            have hle1 : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast hkp)
            have h1 : (1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) ≤ 1 :=
              pow_le_one₀ (by linarith) (by linarith)
            have h2 : (1 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 1)
            exact le_trans (div_le_self (pow_nonneg (by linarith) _) h2) h1
          -- Power shift bound: |t^(m-1) - s^(m-1)| ≤ (m - 1) * |t - s| ≤ m * |t - s| for s, t ∈ [0, 1]
          have hpow_shift : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
              |s ^ (m - 1) - t ^ (m - 1)| ≤ (m : ℝ) * |s - t| := by
            intro s t hs0 hs1 ht0 ht1
            have hgen : ∀ n : ℕ, |s ^ n - t ^ n| ≤ (n : ℝ) * |s - t| := by
              intro n; induction n with
              | zero => simp
              | succ n ihn =>
                have hid : s ^ (n + 1) - t ^ (n + 1) = s * (s ^ n - t ^ n) + (s - t) * t ^ n := by
                  rw [pow_succ', pow_succ']; ring
                rw [hid]
                calc |s * (s ^ n - t ^ n) + (s - t) * t ^ n|
                    ≤ |s * (s ^ n - t ^ n)| + |(s - t) * t ^ n| := abs_add_le _ _
                  _ = s * |s ^ n - t ^ n| + |s - t| * t ^ n := by
                      rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (pow_nonneg ht0 n)]
                  _ ≤ 1 * ((n : ℝ) * |s - t|) + |s - t| * 1 :=
                      add_le_add (mul_le_mul hs1 ihn (abs_nonneg _) zero_le_one)
                        (mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) (abs_nonneg _))
                  _ = ((n + 1 : ℕ) : ℝ) * |s - t| := by push_cast; ring
            exact le_trans (hgen (m - 1))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (abs_nonneg _))
          have hA1B1 : |A1 - B1| ≤ (C1 + (m : ℝ)) / (p : ℝ) := by
            have h1 := hC1 p (k - 1) hp1 (by omega)
            have h2 : |(((k - 1 : ℕ) : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) - B1| ≤
                (m : ℝ) / (p : ℝ) := by
              dsimp only [B1]
              rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ))]
              have hsh := hpow_shift (((k - 1 : ℕ) : ℝ) / (p : ℝ)) ((k : ℝ) / (p : ℝ))
                (by positivity) ((div_le_one hpR).mpr (by exact_mod_cast (show k - 1 ≤ p by omega)))
                (by positivity) ((div_le_one hpR).mpr (by exact_mod_cast hkp))
              have hdiff_t : |((k - 1 : ℕ) : ℝ) / (p : ℝ) - (k : ℝ) / (p : ℝ)| = 1 / (p : ℝ) := by
                rw [← sub_div, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast
                rw [show ((k : ℝ) - 1 - (k : ℝ)) / (p : ℝ) = -(1 / (p : ℝ)) by ring, abs_neg,
                  abs_of_pos (by positivity)]
              rw [hdiff_t] at hsh
              have h1f : (1 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 1)
              calc |_| / (Nat.factorial (m - 1) : ℝ)
                  ≤ |_| := div_le_self (abs_nonneg _) h1f
                _ ≤ (m : ℝ) * (1 / (p : ℝ)) := hsh
                _ = (m : ℝ) / (p : ℝ) := by ring
            have htri := abs_sub_le A1 ((((k - 1 : ℕ) : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) B1
            dsimp only [A1] at htri ⊢
            have hadd_div : C1 / (p : ℝ) + (m : ℝ) / (p : ℝ) = (C1 + (m : ℝ)) / (p : ℝ) := by ring
            linarith only [htri, h1, h2, hadd_div]
          have hA2B2 : |A2 - B2| ≤ (C1 + (m : ℝ)) / (p : ℝ) := by
            have h1 := hC1 p (p - k - 1) hp1 (by omega)
            have h2 : |(((p - k - 1 : ℕ) : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) - B2| ≤
                (m : ℝ) / (p : ℝ) := by
              dsimp only [B2]
              rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ))]
              have hnn_kp : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
              have h1kp : 0 ≤ 1 - (k : ℝ) / (p : ℝ) := by
                have := (div_le_one hpR).mpr (Nat.cast_le.mpr hkp); linarith
              have hsh := hpow_shift (((p - k - 1 : ℕ) : ℝ) / (p : ℝ)) (1 - (k : ℝ) / (p : ℝ))
                (by positivity) ((div_le_one hpR).mpr (Nat.cast_le.mpr (show p - k - 1 ≤ p by omega)))
                h1kp (by linarith)
              have hdiff_t : |((p - k - 1 : ℕ) : ℝ) / (p : ℝ) - (1 - (k : ℝ) / (p : ℝ))| = 1 / (p : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ p - k), Nat.cast_sub hkp]; push_cast
                have heq : ((p : ℝ) - (k : ℝ) - 1) / (p : ℝ) - (1 - (k : ℝ) / (p : ℝ)) = -(1 / (p : ℝ)) := by
                  field_simp [hpR.ne']; ring
                rw [heq, abs_neg, abs_of_pos (by positivity)]
              rw [hdiff_t] at hsh
              have h1f : (1 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 1)
              calc |_| / (Nat.factorial (m - 1) : ℝ)
                  ≤ |_| := div_le_self (abs_nonneg _) h1f
                _ ≤ (m : ℝ) * (1 / (p : ℝ)) := hsh
                _ = (m : ℝ) / (p : ℝ) := by ring
            have htri := abs_sub_le A2 ((((p - k - 1 : ℕ) : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) B2
            dsimp only [A2] at htri ⊢
            have hadd_div : C1 / (p : ℝ) + (m : ℝ) / (p : ℝ) = (C1 + (m : ℝ)) / (p : ℝ) := by ring
            linarith only [htri, h1, h2, hadd_div]
          have hprod_diff : |(1 / (m : ℝ)) * A1 * A2 - (1 / (m : ℝ)) * B1 * B2| =
              (1 / (m : ℝ)) * |A1 * (A2 - B2) + (A1 - B1) * B2| := by
            rw [show (1 / (m : ℝ)) * A1 * A2 - (1 / (m : ℝ)) * B1 * B2 =
                (1 / (m : ℝ)) * (A1 * (A2 - B2) + (A1 - B1) * B2) by ring,
              abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
          rw [hprod_diff]
          have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
          have hB2_nn : 0 ≤ B2 := by
            dsimp only [B2]
            have := (div_le_one hpR).mpr (Nat.cast_le.mpr hkp)
            exact div_nonneg (pow_nonneg (by linarith) _) (by positivity)
          have hcomb : |A1 * (A2 - B2) + (A1 - B1) * B2| ≤ (2 * C1 + 2 * (m : ℝ)) / (p : ℝ) := by
            calc |A1 * (A2 - B2) + (A1 - B1) * B2|
                ≤ |A1 * (A2 - B2)| + |(A1 - B1) * B2| := abs_add_le _ _
              _ = A1 * |A2 - B2| + |A1 - B1| * B2 := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hA1_nn, abs_of_nonneg hB2_nn]
              _ ≤ 1 * ((C1 + (m : ℝ)) / (p : ℝ)) + ((C1 + (m : ℝ)) / (p : ℝ)) * 1 :=
                  add_le_add (mul_le_mul hA1_le hA2B2 (abs_nonneg _) zero_le_one)
                    (mul_le_mul hA1B1 hB2_le hB2_nn (by positivity))
              _ = (2 * C1 + 2 * (m : ℝ)) / (p : ℝ) := by ring
          calc (1 / (m : ℝ)) * |A1 * (A2 - B2) + (A1 - B1) * B2|
              ≤ (1 / (m : ℝ)) * ((2 * C1 + 2 * (m : ℝ)) / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = ((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ) := by ring
        have hcard_le : ((Finset.Icc m (K p)).card : ℝ) ≤ (p : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (show K p + 1 - m ≤ p by omega)
        calc 1 / (p : ℝ) * |∑ k ∈ Finset.Icc m (K p), _|
            ≤ 1 / (p : ℝ) * ∑ k ∈ Finset.Icc m (K p), |_| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ 1 / (p : ℝ) * ∑ _k ∈ Finset.Icc m (K p), (((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (by positivity)
          _ = 1 / (p : ℝ) * (((Finset.Icc m (K p)).card : ℝ) * (((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 / (p : ℝ) * ((p : ℝ) * (((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
          _ = ((2 * C1 + 2 * (m : ℝ)) / (m : ℝ)) / (p : ℝ) := by field_simp [hpR.ne']
          _ ≤ ((2 * C1 + 2 * (m : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (p : ℝ) := by
              refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) hpR.le
      have hrew : ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
            (1 / (m : ℝ)) * ((Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) *
              ((Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1))) -
          ((2 / (Nat.factorial (2 * m) : ℝ)) * ((1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ))) +
            (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
              (1 / (m : ℝ)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
                ((1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))) =
          ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc m (K p),
            ((1 / (m : ℝ)) * ((Nat.choose (k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) *
              ((Nat.choose (p - k - 1) (m - 1) : ℝ) / (p : ℝ) ^ (m - 1)) -
            (1 / (m : ℝ)) * (((k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
              ((1 - (k : ℝ) / (p : ℝ)) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)))) -
          ((2 / (Nat.factorial (2 * m) : ℝ)) * ((1 / (p : ℝ)) * ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / (p : ℝ)))) := by
        rw [Finset.sum_sub_distrib, mul_sub]; ring
      rw [hrew]
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ ((2 * C1 + 2 * (m : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (p : ℝ) +
            ((2 / (Nat.factorial (2 * m) : ℝ)) * cm * (m : ℝ)) / (p : ℝ) := add_le_add hbd2 hbd1
        _ = B / (p : ℝ) := by dsimp only [B]; ring
    have hzero : Tendsto (fun p : ℕ => B / (p : ℝ)) atTop (nhds 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul B
      simpa [div_eq_mul_inv] using this
    have hdiff0 : Tendsto (fun p : ℕ =>
        ((posCircBlockWords p m).card : ℝ) / (p : ℝ) ^ (2 * m) -
          (2 / (Nat.factorial (2 * m) : ℝ)) *
            ((1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (K p), g ((k : ℝ) / (p : ℝ)))) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N1, hN1⟩ := hzero ε hε
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hdiff_ev
      refine ⟨max N1 N2, fun p hp => ?_⟩
      have h1 := hN1 p (le_trans (le_max_left _ _) hp)
      have h2 := hN2 p (le_trans (le_max_right _ _) hp)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt h2 h1
    have hadd := hR_scaled.add hdiff0
    simp only [add_zero] at hadd
    exact hadd.congr fun p => by ring
  -- Divide hnum_lim by hden_lim!
  have hden_ne : (2 : ℝ) / (Nat.factorial (2 * m) : ℝ) ≠ 0 := by positivity
  have hdiv := hnum_lim.div hden_lim hden_ne
  rw [mul_div_cancel_left₀ _ hden_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * m))] with p hp
  have hpR : (p : ℝ) ^ (2 * m) ≠ 0 := by
    have : 0 < p := by omega
    positivity
  dsimp only [Pi.div_apply]
  field_simp [hpR]

/-! ### Exact `J`-Self-Dual Primitive Rational `p`-Cycle Möbius Theorem (`[CO4]`) -/

/-- Bitwise complement of a circular word `w : Fin p → Bool`, representing the action of
`bitFlipInvolution` `J` on Böhm–Sontacchi periodic rational orbits (`J(bsRat w) = bsRat (!w)`). -/
def flipCircWord {p : ℕ} (w : Fin p → Bool) : Fin p → Bool :=
  fun i => !(w i)

/-- A primitive circular word `w : Fin p → Bool` is `J`-self-dual if its bitwise complement `!w`
lies in its cyclic orbit (`∃ r, (bsRot1^[r]) w = !w`), equivalently `J(bsRat w)` lies in the
forward `collatzQ`-orbit of `bsRat w`! -/
def IsJSelfDualPrimWord {p : ℕ} (w : Fin p → Bool) : Prop :=
  IsPrimCircWord w ∧ ∃ r : ℕ, (bsRot1^[r]) w = flipCircWord w

/-- Finset of all `J`-self-dual primitive circular words of length `p`. -/
noncomputable def jSelfDualPrimWords (p : ℕ) : Finset (Fin p → Bool) :=
  Finset.univ.filter fun w : Fin p → Bool => IsJSelfDualPrimWord w

/-- Exact equivalence between `IsJSelfDualPrimWord` and `J(bsRat w)` belonging to the forward
`collatzQ`-orbit of `bsRat w`! -/
theorem isJSelfDualPrimWord_orbit_equiv {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    IsJSelfDualPrimWord w ↔
      IsPrimCircWord w ∧ ∃ r : ℕ,
        bitFlipInvolution (ratToPadicInt (bsRat w)) =
          ratToPadicInt (collatzQIter r (bsRat w)) := by
  constructor
  · rintro ⟨hprim, r, hr⟩
    refine ⟨hprim, r, ?_⟩
    rw [bitFlipInvolution_bsRat hp w, collatzQIter_bsRat hp r w]
    change ratToPadicInt (bsRat (flipCircWord w)) = ratToPadicInt (bsRat ((bsRot1^[r]) w))
    rw [hr]
  · rintro ⟨hprim, r, hr⟩
    refine ⟨hprim, r, ?_⟩
    rw [bitFlipInvolution_bsRat hp w, collatzQIter_bsRat hp r w] at hr
    have hloc1 : IsTwoLocal (bsRat (flipCircWord w)) :=
      (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1
    have hloc2 : IsTwoLocal (bsRat ((bsRot1^[r]) w)) :=
      (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1
    have hrat_eq : bsRat (flipCircWord w) = bsRat ((bsRot1^[r]) w) :=
      ratToPadicInt_injective hloc1 hloc2 hr
    -- Use collatzQ_periodic_equiv_words injectivity (same rational periodic point ⇒ same parity word)!
    have heq_w : (bsRot1^[r]) w = flipCircWord w := by
      funext i
      have h1 := collatzQWord_bsRat hp ((bsRot1^[r]) w)
      have h2 := collatzQWord_bsRat hp (flipCircWord w)
      rw [← h1, ← h2, hrat_eq]
    exact heq_w

/-- **Exact Half-Period Anti-Periodicity & Strict Positivity Characterization (`[CO4]`)**:
For EVERY `p ≥ 1` and `w : Fin p → Bool`:
1. `IsJSelfDualPrimWord w` forces `Even p` (`p = 2 * q`) and half-period anti-periodicity
   `∀ i : Fin p, w ⟨(i.1 + p / 2) % p, _⟩ = !(w i)`.
2. Every `J`-self-dual primitive word has balanced weight `2 * bsWordWeight w = p` and is
   **strictly positive** (`0 < bsRat w`, since `3 ^ q < 4 ^ q = 2 ^ (2 * q)`)! -/
theorem isJSelfDualPrimWord_iff_halfPeriodAnti {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    (IsJSelfDualPrimWord w ↔
      IsPrimCircWord w ∧ Even p ∧
        ∀ i : Fin p, w ⟨(i.1 + p / 2) % p, Nat.mod_lt _ hp⟩ = !(w i)) ∧
    (IsJSelfDualPrimWord w → 2 * bsWordWeight w = p ∧ 0 < bsRat w) := by
  have hp0 : 0 < p := hp
  have hiff : IsJSelfDualPrimWord w ↔
      IsPrimCircWord w ∧ Even p ∧
        ∀ i : Fin p, w ⟨(i.1 + p / 2) % p, Nat.mod_lt _ hp0⟩ = !(w i) := by
    constructor
    · rintro ⟨hprim, r, hr⟩
      set r0 := r % p
      have hr0_eq : (bsRot1^[r0]) w = flipCircWord w := by
        funext i
        have h1 := congrFun hr i
        rw [bsRot1_iter_apply hp0] at h1 ⊢
        have hmod : (i.1 + r0) % p = (i.1 + r) % p := by
          dsimp only [r0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : (⟨(i.1 + r0) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨(i.1 + r) % p, Nat.mod_lt _ hp0⟩ :=
          Fin.ext hmod
        rw [this]; exact h1
      have hr0_pos : 0 < r0 := by
        by_contra h0
        have hr0z : r0 = 0 := by omega
        rw [hr0z, Function.iterate_zero, id_eq] at hr0_eq
        have hcontra := congrFun hr0_eq ⟨0, hp0⟩
        dsimp only [flipCircWord] at hcontra
        cases w ⟨0, hp0⟩ <;> simp at hcontra
      have hrot2 : (bsRot1^[2 * r0]) w = w := by
        rw [show 2 * r0 = r0 + r0 by omega, Function.iterate_add_apply, hr0_eq]
        funext i
        have hflip : (bsRot1^[r0]) (flipCircWord w) = flipCircWord ((bsRot1^[r0]) w) := by
          funext j; rw [bsRot1_iter_apply hp0]; dsimp only [flipCircWord]
          rw [bsRot1_iter_apply hp0]
        rw [hflip, hr0_eq]; dsimp only [flipCircWord]; simp
      have hmin_p : circMinPeriod hp0 w = p := (isPrimCircWord_iff_minPeriod hp0 w).mp hprim
      have hp_dvd : p ∣ 2 * r0 := by
        have := (circMinPeriod_spec hp0 w).2.2 (2 * r0) (by omega) hrot2
        rwa [hmin_p] at this
      have hr0_lt : r0 < p := Nat.mod_lt r hp0
      have h2r0_eq : 2 * r0 = p := by
        rcases hp_dvd with ⟨k, hk⟩
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk; exact hk
      refine ⟨hprim, ⟨r0, by omega⟩, fun i => ?_⟩
      have hhalf : p / 2 = r0 := by omega
      rw [hhalf]
      have := congrFun hr0_eq i
      rwa [bsRot1_iter_apply hp0] at this
    · rintro ⟨hprim, _, hanti⟩
      refine ⟨hprim, p / 2, ?_⟩
      funext i; rw [bsRot1_iter_apply hp0]; exact hanti i
  refine ⟨hiff, fun hsd => ?_⟩
  obtain ⟨_, ⟨q, hq⟩, hanti⟩ := hiff.mp hsd
  have hwt_flip : bsWordWeight (flipCircWord w) = bsWordWeight w := by
    obtain ⟨_, r, hr⟩ := hsd
    rw [← hr, bsWordWeight_bsRot1_iter]
  have hsum_wt : bsWordWeight w + bsWordWeight (flipCircWord w) = p := by
    unfold bsWordWeight flipCircWord
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin p => w i = true)
        (Finset.univ.filter fun i : Fin p => (!(w i)) = true) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; simp at h2
    have hunion : (Finset.univ.filter fun i : Fin p => w i = true) ∪
        (Finset.univ.filter fun i : Fin p => (!(w i)) = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases w i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbal : 2 * bsWordWeight w = p := by omega
  refine ⟨hbal, ?_⟩
  have hwt_q : bsWordWeight w = q := by omega
  have hq1 : 1 ≤ q := by omega
  have hlt : 3 ^ bsWordWeight w < 2 ^ p := by
    rw [hwt_q, show p = 2 * q by omega, pow_mul]
    have h4 : (2 ^ 2) ^ q = 4 ^ q := rfl
    rw [h4]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  exact (bsRat_sign_trichotomy hp w).2.1.mpr ⟨by omega, hlt⟩

/-- For EVERY odd `p`, ZERO `J`-self-dual primitive rational `p`-cycles exist (`[CO4]`)! -/
theorem card_jSelfDualPrimWords_odd_eq_zero {p : ℕ} (hodd : Odd p) :
    (jSelfDualPrimWords p).card = 0 := by
  have hp1 : 1 ≤ p := by rcases hodd with ⟨k, rfl⟩; omega
  rw [Finset.card_eq_zero]; ext w
  simp only [jSelfDualPrimWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hsd
  have hev := ((isJSelfDualPrimWord_iff_halfPeriodAnti hp1 w).1.mp hsd).2.1
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Construct the half-period anti-periodic word on `Fin (2 * q)` from its first half `v : Fin q → Bool`. -/
private def antiWordOfHalf {q : ℕ} (v : Fin q → Bool) : Fin (2 * q) → Bool :=
  fun i => if h : i.1 < q then v ⟨i.1, h⟩ else !(v ⟨i.1 - q, by omega⟩)

private theorem antiWordOfHalf_anti {q : ℕ} (hq : 0 < q) (v : Fin q → Bool) (i : Fin (2 * q)) :
    antiWordOfHalf v ⟨(i.1 + q) % (2 * q), Nat.mod_lt _ (by omega)⟩ = !(antiWordOfHalf v i) := by
  unfold antiWordOfHalf
  by_cases hi : i.1 < q
  · have hmod : (i.1 + q) % (2 * q) = i.1 + q := Nat.mod_eq_of_lt (by omega)
    have hnot : ¬ (i.1 + q) % (2 * q) < q := by omega
    simp only [hi, hnot, ↓reduceDIte]
    congr 2; apply Fin.ext; dsimp only; omega
  · have hmod : (i.1 + q) % (2 * q) = i.1 - q := by
      have hadd : i.1 + q = (i.1 - q) + 2 * q := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : (i.1 + q) % (2 * q) < q := by omega
    simp only [hi, hlt, ↓reduceDIte, Bool.not_not]
    congr 1; apply Fin.ext; dsimp only; exact hmod

/-- **Exact Odd-Divisor Möbius Formula for `J`-Self-Dual Primitive Rational `(2q)`-Cycles (`[CO4]`)**:
For EVERY `q ≥ 1`:
1. `2 ^ q = ∑ d ∈ q.divisors.filter Odd, (jSelfDualPrimWords (2 * (q / d))).card`,
2. `((jSelfDualPrimWords (2 * q)).card : ℤ) = ∑ d ∈ q.divisors.filter Odd, μ(d) * 2 ^ (q / d)`! -/
theorem card_jSelfDualPrimWords_even_moebius {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q = ∑ d ∈ q.divisors.filter Odd, (jSelfDualPrimWords (2 * (q / d))).card ∧
    ((jSelfDualPrimWords (2 * q)).card : ℤ) =
      ∑ d ∈ q.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (q / d) := by
  have hdiv_sum : ∀ m : ℕ, 1 ≤ m →
      2 ^ m = ∑ d ∈ m.divisors.filter Odd, (jSelfDualPrimWords (2 * (m / d))).card := by
    intro m hm
    have h2m : 0 < 2 * m := by omega
    -- Biject Fin m → Bool with half-period anti-periodic words on Fin (2 * m)
    set Anti := Finset.univ.filter fun w : Fin (2 * m) → Bool =>
      ∀ i : Fin (2 * m), w ⟨(i.1 + m) % (2 * m), Nat.mod_lt _ h2m⟩ = !(w i)
    have hAnti_card : Anti.card = 2 ^ m := by
      have hcard_half : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
      rw [← hcard_half]
      refine Finset.card_bij (fun w _ => fun j : Fin m => w ⟨j.1, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 h1 w2 h2 heq
        have ha1 := (Finset.mem_filter.mp h1).2
        have ha2 := (Finset.mem_filter.mp h2).2
        funext i
        by_cases hi : i.1 < m
        · exact congrFun heq ⟨i.1, hi⟩
        · have hidx : (⟨(i.1 - m + m) % (2 * m), Nat.mod_lt _ h2m⟩ : Fin (2 * m)) = i := by
            apply Fin.ext; dsimp only; rw [show i.1 - m + m = i.1 by omega, Nat.mod_eq_of_lt i.2]
          have e1 := ha1 ⟨i.1 - m, by omega⟩
          have e2 := ha2 ⟨i.1 - m, by omega⟩
          rw [hidx] at e1 e2
          rw [e1, e2, congrFun heq ⟨i.1 - m, by omega⟩]
      · intro v _
        refine ⟨antiWordOfHalf v, ?_, ?_⟩
        · simp only [Anti, Finset.mem_filter, Finset.mem_univ, true_and]
          exact antiWordOfHalf_anti hm v
        · funext j; simp [antiWordOfHalf, j.2]
    rw [← hAnti_card]
    -- Partition Anti by k := (2 * m) / circMinPeriod w: k MUST be an odd divisor of m!
    let F : ℕ → Finset (Fin (2 * m) → Bool) := fun d =>
      Anti.filter fun w => 2 * m / circMinPeriod h2m w = d
    have hdisj : (m.divisors.filter Odd : Set ℕ).PairwiseDisjoint F := by
      intro d1 _ d2 _ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro w _ h1 h2; exact hne (h1.symm.trans h2)
    have hunion : (m.divisors.filter Odd).biUnion F = Anti := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, F]
      constructor
      · rintro ⟨_, _, hw, _⟩; exact hw
      · intro hw
        have hanti := (Finset.mem_filter.mp hw).2
        set t := circMinPeriod h2m w
        have ht_pos := (circMinPeriod_spec h2m w).1
        have ht_dvd := circMinPeriod_dvd_p h2m w
        set d := 2 * m / t
        have hd_mul : d * t = 2 * m := Nat.div_mul_cancel ht_dvd
        have hd_odd : Odd d := by
          by_contra hnot
          have hev : Even d := Nat.not_odd_iff_even.mp hnot
          rcases hev with ⟨r, hr⟩
          have ht_dvd_m : t ∣ m := ⟨r, by rw [hr] at hd_mul; nlinarith⟩
          have hmul_it : ∀ s : ℕ, (bsRot1^[t * s]) w = w := by
            intro s; induction s with
            | zero => simp
            | succ s ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih,
                (circMinPeriod_spec h2m w).2.1]
          have hm_eq : (bsRot1^[m]) w = w := by
            rcases ht_dvd_m with ⟨s, hs⟩
            have h := hmul_it s
            rwa [← hs] at h
          have h0 := congrFun hm_eq ⟨0, h2m⟩
          rw [bsRot1_iter_apply h2m, hanti ⟨0, h2m⟩] at h0
          cases w ⟨0, h2m⟩ <;> simp at h0
        have hd_dvd_m : d ∣ m := by
          have hd_dvd_2m : d ∣ 2 * m := ⟨t, by omega⟩
          have hcop : Nat.Coprime d 2 := by rw [Nat.coprime_comm, Nat.coprime_two_left]; exact hd_odd
          exact hcop.dvd_of_dvd_mul_left hd_dvd_2m
        exact ⟨d, ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m, by omega⟩, hd_odd⟩, hw, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hd_odd := (Finset.mem_filter.mp hd).2
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
    have h2q_pos : 0 < 2 * (m / d) := by omega
    have h2q_dvd : 2 * (m / d) ∣ 2 * m := ⟨d, by rw [mul_assoc, Nat.div_mul_cancel hd_dvd]⟩
    have h2m_div_2q : 2 * m / (2 * (m / d)) = d := by
      rw [show 2 * m = (2 * (m / d)) * d by
        rw [mul_assoc, Nat.div_mul_cancel hd_dvd], Nat.mul_div_right d h2q_pos]
    symm
    refine Finset.card_bij (fun u _ => repeatCircWord (p := 2 * m) h2q_pos u) ?_ ?_ ?_
    · intro u hu
      simp only [jSelfDualPrimWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hu_prim, _, hu_anti⟩ := (isJSelfDualPrimWord_iff_halfPeriodAnti h2q_pos u).1.mp hu
      have hhalf_u : 2 * (m / d) / 2 = m / d := by omega
      simp only [hhalf_u] at hu_anti
      simp only [F, Anti, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrep_anti : ∀ i : Fin (2 * m),
          repeatCircWord (p := 2 * m) h2q_pos u ⟨(i.1 + m) % (2 * m), Nat.mod_lt _ h2m⟩ =
            !(repeatCircWord (p := 2 * m) h2q_pos u i) := by
        intro i; unfold repeatCircWord
        have hmod : ((i.1 + m) % (2 * m)) % (2 * (m / d)) = (i.1 % (2 * (m / d)) + m / d) % (2 * (m / d)) := by
          rw [Nat.mod_mod_of_dvd _ h2q_dvd]
          rcases hd_odd with ⟨k, hk⟩
          have hm_rew : m = 2 * (m / d) * k + m / d := by
            have hdm := Nat.mul_div_cancel' hd_dvd
            have : (2 * k + 1) * (m / d) = m := by rwa [← hk]
            linarith
          have hadd : i.1 + m = (i.1 + m / d) + 2 * (m / d) * k := by omega
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_add_mod]
        have hidx : (⟨((i.1 + m) % (2 * m)) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) =
            ⟨(i.1 % (2 * (m / d)) + m / d) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ := Fin.ext hmod
        rw [hidx]; exact hu_anti ⟨i.1 % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩
      have hmin_eq : circMinPeriod h2m (repeatCircWord (p := 2 * m) h2q_pos u) = 2 * (m / d) := by
        have hsp := circMinPeriod_spec h2m (repeatCircWord (p := 2 * m) h2q_pos u)
        have hfix_d : (bsRot1^[2 * (m / d)]) (repeatCircWord (p := 2 * m) h2q_pos u) =
            repeatCircWord (p := 2 * m) h2q_pos u := by
          funext i; rw [bsRot1_iter_apply h2m]; dsimp only [repeatCircWord]
          congr 1; apply Fin.ext; dsimp only
          rw [Nat.mod_mod_of_dvd _ h2q_dvd, Nat.add_mod_right]
        have hdvd1 := hsp.2.2 (2 * (m / d)) h2q_pos hfix_d
        apply le_antisymm (Nat.le_of_dvd h2q_pos hdvd1)
        by_contra hlt; push Not at hlt
        have hu_per : (bsRot1^[circMinPeriod h2m (repeatCircWord (p := 2 * m) h2q_pos u)]) u = u := by
          funext j; rw [bsRot1_iter_apply h2q_pos]
          have hle : 2 * (m / d) ≤ 2 * m := Nat.le_of_dvd h2m h2q_dvd
          have h := congrFun hsp.2.1 ⟨j.1, by omega⟩
          rw [bsRot1_iter_apply h2m] at h; dsimp only [repeatCircWord] at h
          have hidx1 : (⟨((j.1 + circMinPeriod h2m (repeatCircWord (p := 2 * m) h2q_pos u)) % (2 * m)) % (2 * (m / d)),
              Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) =
              ⟨(j.1 + circMinPeriod h2m (repeatCircWord (p := 2 * m) h2q_pos u)) % (2 * (m / d)),
                Nat.mod_lt _ h2q_pos⟩ := Fin.ext (Nat.mod_mod_of_dvd _ h2q_dvd)
          have hidx2 : (⟨j.1 % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) = j :=
            Fin.ext (Nat.mod_eq_of_lt j.2)
          rw [hidx1, hidx2] at h; exact h
        exact hu_prim.2 _ hsp.1 hlt hdvd1 hu_per
      exact ⟨hrep_anti, by rw [hmin_eq, h2m_div_2q]⟩
    · intro u1 _ u2 _ heq
      funext j
      have hle : 2 * (m / d) ≤ 2 * m := Nat.le_of_dvd h2m h2q_dvd
      have h := congrFun heq ⟨j.1, by omega⟩
      dsimp only [repeatCircWord] at h
      have hidx : (⟨j.1 % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hidx] at h; exact h
    · intro w hw
      simp only [F, Anti, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hanti, hd_eq⟩
      have ht_eq : circMinPeriod h2m w = 2 * (m / d) := by
        have ht_dvd := circMinPeriod_dvd_p h2m w
        have hmul := Nat.mul_div_cancel' ht_dvd
        rw [hd_eq] at hmul
        have hdm := Nat.mul_div_cancel' hd_dvd
        nlinarith
      have hle : 2 * (m / d) ≤ 2 * m := Nat.le_of_dvd h2m h2q_dvd
      let u : Fin (2 * (m / d)) → Bool := fun j => w ⟨j.1, by omega⟩
      have hsp := circMinPeriod_spec h2m w
      have hrep : repeatCircWord (p := 2 * m) h2q_pos u = w := by
        funext i; dsimp only [repeatCircWord, u]
        have hmul_it : ∀ t : ℕ, (bsRot1^[circMinPeriod h2m w * t]) w = w := by
          intro t; induction t with
          | zero => simp
          | succ t ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hsp.2.1]
        have hdiv := Nat.div_add_mod i.1 (2 * (m / d))
        have happly := congrFun (hmul_it (i.1 / (2 * (m / d)))) ⟨i.1 % (2 * (m / d)), by
          have := Nat.mod_lt i.1 h2q_pos; omega⟩
        rw [bsRot1_iter_apply h2m, ht_eq] at happly
        have hidx : (⟨(i.1 % (2 * (m / d)) + 2 * (m / d) * (i.1 / (2 * (m / d)))) % (2 * m),
            Nat.mod_lt _ h2m⟩ : Fin (2 * m)) = i := by
          apply Fin.ext; dsimp only; rw [add_comm, hdiv, Nat.mod_eq_of_lt i.2]
        rw [hidx] at happly; exact happly.symm
      have hu_prim : IsPrimCircWord u := by
        refine ⟨h2q_pos, fun e he1 helt hedvd hfix => ?_⟩
        have hw_e : (bsRot1^[e]) w = w := by
          funext i; rw [bsRot1_iter_apply h2m, ← hrep]; dsimp only [repeatCircWord]
          have hmod1 : ((i.1 + e) % (2 * m)) % (2 * (m / d)) = (i.1 % (2 * (m / d)) + e) % (2 * (m / d)) := by
            rw [Nat.mod_mod_of_dvd _ h2q_dvd, Nat.mod_add_mod]
          have hidx : (⟨((i.1 + e) % (2 * m)) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) =
              ⟨(i.1 % (2 * (m / d)) + e) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ := Fin.ext hmod1
          rw [hidx, ← bsRot1_iter_apply h2q_pos e u ⟨i.1 % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩, hfix]
        have hdiv := hsp.2.2 e he1 hw_e
        rw [ht_eq] at hdiv
        have := Nat.le_of_dvd he1 hdiv; omega
      have hu_anti : ∀ j : Fin (2 * (m / d)),
          u ⟨(j.1 + 2 * (m / d) / 2) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ = !(u j) := by
        intro j
        have hhalf : 2 * (m / d) / 2 = m / d := by omega
        rw [hhalf]
        have hwi := hanti ⟨j.1, by omega⟩
        rw [← hrep] at hwi; dsimp only [repeatCircWord] at hwi
        have hmod : ((j.1 + m) % (2 * m)) % (2 * (m / d)) = (j.1 + m / d) % (2 * (m / d)) := by
          rw [Nat.mod_mod_of_dvd _ h2q_dvd]
          rcases hd_odd with ⟨k, hk⟩
          have hm_rew : m = 2 * (m / d) * k + m / d := by
            have hdm := Nat.mul_div_cancel' hd_dvd
            have : (2 * k + 1) * (m / d) = m := by rwa [← hk]
            linarith
          have hadd : j.1 + m = (j.1 + m / d) + 2 * (m / d) * k := by omega
          rw [hadd, Nat.add_mul_mod_self_left]
        have hidx1 : (⟨((j.1 + m) % (2 * m)) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) =
            ⟨(j.1 + m / d) % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ := Fin.ext hmod
        have hidx2 : (⟨j.1 % (2 * (m / d)), Nat.mod_lt _ h2q_pos⟩ : Fin (2 * (m / d))) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hidx1, hidx2] at hwi; exact hwi
      refine ⟨u, ?_, hrep⟩
      simp only [jSelfDualPrimWords, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isJSelfDualPrimWord_iff_halfPeriodAnti h2q_pos u).1.mpr
        ⟨hu_prim, ⟨m / d, by omega⟩, hu_anti⟩
  refine ⟨hdiv_sum q hq, ?_⟩
  set a := multiplicity 2 q
  set s := q / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ q := pow_multiplicity_dvd 2 q
  have hq_eq : q = 2 ^ a * s := (Nat.mul_div_cancel' h2a_dvd).symm
  have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hq h2a_dvd) (Nat.two_pow_pos a)
  have hs_odd : Odd s := by
    by_contra hnot
    have h2s : 2 ∣ s := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have h2a1 : 2 ^ (a + 1) ∣ q := by
      rcases h2s with ⟨r, hr⟩; refine ⟨r, ?_⟩; rw [hq_eq, hr, pow_succ]; ring
    have hfin : FiniteMultiplicity 2 q := Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
    have hle := hfin.le_multiplicity_of_pow_dvd h2a1
    omega
  have hodd_div_eq : ∀ n : ℕ, Odd n → (2 ^ a * n).divisors.filter Odd = n.divisors := by
    intro n hn_odd
    have hn_pos : 0 < n := by rcases hn_odd with ⟨k, rfl⟩; omega
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hd_odd⟩
      have hcop : Nat.Coprime d (2 ^ a) :=
        Nat.Coprime.pow_right a (by rw [Nat.coprime_comm, Nat.coprime_two_left]; exact hd_odd)
      exact ⟨hcop.dvd_of_dvd_mul_left hd_dvd, hn_pos.ne'⟩
    · rintro ⟨hd_dvd, _⟩
      have hd_odd : Odd d := by
        by_contra hnot; have h2d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr (dvd_trans h2d hd_dvd))
      exact ⟨⟨dvd_mul_of_dvd_right hd_dvd (2 ^ a), by positivity⟩, hd_odd⟩
  let f : ℕ → ℤ := fun n =>
    if n = 0 then 0 else ((jSelfDualPrimWords (2 * (2 ^ a * n))).card : ℤ)
  let gfun : ℕ → ℤ := fun n =>
    if n = 0 then 0 else (2 : ℤ) ^ (2 ^ a * n)
  have hfg : ∀ n : ℕ, 0 < n → Odd n → ∑ d ∈ n.divisors, f d = gfun n := by
    intro n hn hn_odd
    have hsum := hdiv_sum (2 ^ a * n) (Nat.mul_pos (Nat.two_pow_pos a) hn)
    rw [hodd_div_eq n hn_odd] at hsum
    simp only [gfun, hn.ne', ↓reduceIte]
    have hcast : ((2 : ℤ) ^ (2 ^ a * n)) =
        ∑ d ∈ n.divisors, ((jSelfDualPrimWords (2 * (2 ^ a * n / d))).card : ℤ) := by
      exact_mod_cast hsum
    rw [hcast]
    refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn.ne'⟩
    · intro d1 h1 d2 h2 heq
      have e1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h1).1
      have e2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp h2).1
      have hpos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp h1).1)
        (Nat.pos_of_mem_divisors h1)
      rw [heq] at e1; nlinarith
    · intro d hd
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn.ne'⟩,
        Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne'⟩
    · intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hrew : 2 ^ a * n / (n / d) = 2 ^ a * d := by
        rw [show 2 ^ a * n = (n / d) * (2 ^ a * d) by
          rw [mul_left_comm, Nat.div_mul_cancel hd_dvd],
          Nat.mul_div_right _ (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd))]
      simp only [f, hd0, ↓reduceIte]; rw [hrew]
  have hmob : f s = ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * gfun (s / d) := by
    have hcalc : ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * gfun (s / d) =
        ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * ∑ e ∈ (s / d).divisors, f e := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ s := (Nat.mem_divisors.mp hd).1
      have hsd_pos : 0 < s / d := Nat.div_pos (Nat.le_of_dvd hs_pos hd_dvd) (Nat.pos_of_mem_divisors hd)
      have hsd_odd : Odd (s / d) := by
        by_contra hnot
        have h2 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        have hsd_dvd : s / d ∣ s := Nat.div_dvd_of_dvd hd_dvd
        exact (Nat.not_even_iff_odd.mpr hs_odd) (even_iff_two_dvd.mpr (dvd_trans h2 hsd_dvd))
      rw [hfg (s / d) hsd_pos hsd_odd]
    rw [hcalc]
    let f' : ℕ → ℤ := fun n => if Odd n then f n else 0
    let g' : ℕ → ℤ := fun n => ∑ d ∈ n.divisors, f' d
    have hfg' : ∀ n > 0, ∑ d ∈ n.divisors, f' d = g' n := fun _ _ => rfl
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f') (g := g')).mp hfg' s hs_pos
    have hfs : f' s = f s := by simp [f', hs_odd]
    rw [← hfs, ← hinv]
    simp only [Int.cast_id]
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * g' b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1; dsimp only [g']
    refine Finset.sum_congr rfl fun e he => ?_
    have he_dvd_s : e ∣ s := dvd_trans (Nat.mem_divisors.mp he).1
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    have he_odd : Odd e := by
      by_contra hnot
      have h2 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      exact (Nat.not_even_iff_odd.mpr hs_odd) (even_iff_two_dvd.mpr (dvd_trans h2 he_dvd_s))
    simp [f', he_odd]
  rw [hq_eq, hodd_div_eq s hs_odd]
  simp only [f, hs_pos.ne', ↓reduceIte] at hmob
  rw [hmob]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ s := (Nat.mem_divisors.mp hd).1
  have hsd0 : s / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hs_pos hd_dvd) (Nat.pos_of_mem_divisors hd)).ne'
  have hrew : 2 ^ a * (s / d) = 2 ^ a * s / d := (Nat.mul_div_assoc (2 ^ a) hd_dvd).symm
  simp only [gfun, hsd0, ↓reduceIte, hrew]

/-- **Certified `J`-Self-Dual Primitive Cycle Counts (`p = 2, 4, 6, 8, 10, 12, 14`, `[CO4]`)**:
Exact primitive cycle counts `(jSelfDualPrimWords (2 * q)).card / (2 * q) = [1, 1, 1, 2, 3, 5, 9]`,
with `p = 2` uniquely the classical `{1, 2}` cycle (`2` words: `01, 10`)! -/
theorem jSelfDualPrimCycles_certified_table :
    (jSelfDualPrimWords 2).card = 2 ∧
    (jSelfDualPrimWords 4).card = 4 ∧
    (jSelfDualPrimWords 6).card = 6 ∧
    (jSelfDualPrimWords 8).card = 16 ∧
    (jSelfDualPrimWords 10).card = 30 ∧
    (jSelfDualPrimWords 12).card = 60 ∧
    (jSelfDualPrimWords 14).card = 126 := by
  have hq : ∀ q c : ℕ, 1 ≤ q →
      (∑ d ∈ q.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (q / d)) = (c : ℤ) →
      (jSelfDualPrimWords (2 * q)).card = c := by
    intro q c hq1 hsum
    have h := (card_jSelfDualPrimWords_even_moebius hq1).2
    rw [hsum] at h; exact_mod_cast h
  have hmu1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by simp
  have hmu3 : (ArithmeticFunction.moebius 3 : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime (by decide)]
  have hmu5 : (ArithmeticFunction.moebius 5 : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime (by decide)]
  have hmu7 : (ArithmeticFunction.moebius 7 : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq 1 2 le_rfl (by
      rw [show (1 : ℕ).divisors.filter Odd = {1} by decide, Finset.sum_singleton, hmu1]; norm_num)
  · exact hq 2 4 (by omega) (by
      rw [show (2 : ℕ).divisors.filter Odd = {1} by decide, Finset.sum_singleton, hmu1]; norm_num)
  · exact hq 3 6 (by omega) (by
      rw [show (3 : ℕ).divisors.filter Odd = {1, 3} by decide, Finset.sum_pair (by decide),
        hmu1, hmu3]; norm_num)
  · exact hq 4 16 (by omega) (by
      rw [show (4 : ℕ).divisors.filter Odd = {1} by decide, Finset.sum_singleton, hmu1]; norm_num)
  · exact hq 5 30 (by omega) (by
      rw [show (5 : ℕ).divisors.filter Odd = {1, 5} by decide, Finset.sum_pair (by decide),
        hmu1, hmu5]; norm_num)
  · exact hq 6 60 (by omega) (by
      rw [show (6 : ℕ).divisors.filter Odd = {1, 3} by decide, Finset.sum_pair (by decide),
        hmu1, hmu3]; norm_num)
  · exact hq 7 126 (by omega) (by
      rw [show (7 : ℕ).divisors.filter Odd = {1, 7} by decide, Finset.sum_pair (by decide),
        hmu1, hmu7]; norm_num)

end CircularMCycleSpectrumAndJDuality

/-!
===============================================================================
PART 2: ODD-PRIME (`p ≥ 3`) MATTHEWS–WATTS KUBOTA–LEOPOLDT `C^ω(ℤ_p)` ANALYTICITY
        (`[BW4]`)
===============================================================================
-/

section OddPrimeKubotaLeopoldtAnalyticity

/-! ### General Prime `p`-Adic Valuation Lower-Bound Predicate `vpGe` -/

/-- `vpGe p k q` means `q = 0` or `k ≤ padicValRat p q` (handling Mathlib's `padicValRat p 0 = 0`). -/
def vpGe (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

private theorem vpGe_zero (p : ℕ) (k : ℤ) : vpGe p k 0 := Or.inl rfl

private theorem vpGe_of_eq {p : ℕ} {k : ℤ} {q : ℚ} (h : padicValRat p q = k) : vpGe p k q :=
  Or.inr (le_of_eq h.symm)

private theorem vpGe_mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (hle : k₁ ≤ k₂) (h : vpGe p k₂ q) :
    vpGe p k₁ q :=
  h.elim Or.inl (fun h2 => Or.inr (le_trans hle h2))

private theorem vpGe_neg {p : ℕ} {k : ℤ} {q : ℚ} (h : vpGe p k q) : vpGe p k (-q) := by
  rcases h with rfl | hq
  · exact Or.inl (by simp)
  · right; rwa [padicValRat.neg]

private theorem vpGe_add {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq : vpGe p k q) (hr : vpGe p k r) : vpGe p k (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  · right
    rcases hq with rfl | hq'
    · simpa using hr.resolve_left (by simpa using hqr)
    · rcases hr with rfl | hr'
      · simpa using hq'
      · exact le_trans (le_min hq' hr') (padicValRat.min_le_padicValRat_add hqr)

private theorem vpGe_sub {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq : vpGe p k q) (hr : vpGe p k r) : vpGe p k (q - r) := by
  rw [sub_eq_add_neg]; exact vpGe_add hq (vpGe_neg hr)

private theorem vpGe_mul {p : ℕ} [Fact (Nat.Prime p)] {k₁ k₂ : ℤ} {q r : ℚ}
    (hq : vpGe p k₁ q) (hr : vpGe p k₂ r) : vpGe p (k₁ + k₂) (q * r) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [vpGe_zero]
  · by_cases hr0 : r = 0
    · subst hr0; simp [vpGe_zero]
    · right
      rw [padicValRat.mul hq0 hr0]
      exact add_le_add (hq.resolve_left hq0) (hr.resolve_left hr0)

private theorem vpGe_pow {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q : ℚ} (hq : vpGe p k q) (n : ℕ) :
    vpGe p ((n : ℤ) * k) (q ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    right; simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact vpGe_mul ih hq

private theorem vpGe_sum {p : ℕ} [Fact (Nat.Prime p)] {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, vpGe p k (f i)) : vpGe p k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vpGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact vpGe_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem vpGe_intCast_zero (p : ℕ) [Fact (Nat.Prime p)] (z : ℤ) : vpGe p 0 (z : ℚ) := by
  right; rw [padicValRat.of_int]; exact Nat.cast_nonneg _

private theorem vpGe_natCast_zero (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) : vpGe p 0 (n : ℚ) := by
  have : (n : ℚ) = ((n : ℤ) : ℚ) := by push_cast; rfl
  rw [this]; exact vpGe_intCast_zero p (n : ℤ)

private theorem padicValRat_prime_pow (p : ℕ) [hp : Fact (Nat.Prime p)] (n : ℕ) :
    padicValRat p ((p : ℚ) ^ n) = (n : ℤ) := by
  have hp1 : 1 < p := hp.out.one_lt
  rw [padicValRat.pow, padicValRat.self hp1, mul_one]

private theorem vpGe_prime_pow (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    vpGe p (n : ℤ) ((p : ℚ) ^ n) :=
  vpGe_of_eq (padicValRat_prime_pow p n)

private theorem padicValRat_intCast_of_not_dvd {p : ℕ} [Fact (Nat.Prime p)] {z : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ z) : padicValRat p (z : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hv : padicValInt p z = 0 := by
    rw [padicValInt, Nat.multiplicity_eq_zero_iff]
    right; right
    intro hdvd
    exact hndvd (Int.natCast_dvd.mpr hdvd)
  simp [hv]

private theorem padicValRat_natCast_of_not_dvd {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (hndvd : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  have h : (n : ℚ) = ((n : ℤ) : ℚ) := by push_cast; rfl
  rw [h]
  exact padicValRat_intCast_of_not_dvd (fun hd => hndvd (Int.natCast_dvd_natCast.mp hd))

private theorem vpGe_intCast_of_dvd {p : ℕ} [Fact (Nat.Prime p)] {k : ℕ} {z : ℤ}
    (hdvd : (p : ℤ) ^ k ∣ z) : vpGe p (k : ℤ) (z : ℚ) := by
  rcases hdvd with ⟨c, rfl⟩
  push_cast
  have h := vpGe_mul (vpGe_prime_pow p k) (vpGe_intCast_zero p c)
  simpa using h

private theorem vpGe_one_of_zmod_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {z : ℤ}
    (hz : (z : ZMod p) = 0) : vpGe p 1 (z : ℚ) := by
  have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz
  simpa using vpGe_intCast_of_dvd (k := 1) (by simpa using hdvd)

private theorem vpGe_div_of_val_eq {p : ℕ} [Fact (Nat.Prime p)] {k m : ℤ} {q r : ℚ}
    (hq : vpGe p k q) (hr0 : r ≠ 0) (hr : padicValRat p r = m) :
    vpGe p (k - m) (q / r) := by
  rcases hq with rfl | hq'
  · simp [vpGe_zero]
  · by_cases hq0 : q = 0
    · subst hq0; simp [vpGe_zero]
    · right
      rw [padicValRat.div hq0 hr0, hr]
      omega

private theorem vp_add_of_gt {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq0 : q ≠ 0) (hq : padicValRat p q = k) (hr : vpGe p (k + 1) r) :
    q + r ≠ 0 ∧ padicValRat p (q + r) = k := by
  rcases hr with rfl | hr'
  · simpa using ⟨hq0, hq⟩
  · by_cases hr0 : r = 0
    · subst hr0; simpa using ⟨hq0, hq⟩
    · have hne_val : padicValRat p q ≠ padicValRat p r := by omega
      have hqr0 : q + r ≠ 0 := by
        intro hsum
        have heq : r = -q := by linarith
        rw [heq, padicValRat.neg] at hne_val
        exact hne_val rfl
      refine ⟨hqr0, ?_⟩
      rw [padicValRat.add_eq_min hqr0 hq0 hr0 hne_val]
      omega

private theorem vp_sub_of_gt {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ} {q r : ℚ}
    (hq0 : q ≠ 0) (hq : padicValRat p q = k) (hr : vpGe p (k + 1) r) :
    q - r ≠ 0 ∧ padicValRat p (q - r) = k := by
  rw [sub_eq_add_neg]; exact vp_add_of_gt hq0 hq (vpGe_neg hr)

private theorem vpGe_iff_norm_Qp {p : ℕ} [hp : Fact (Nat.Prime p)] {k : ℤ} {q : ℚ} :
    vpGe p k q ↔ ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  by_cases hq : q = 0
  · subst hq; simp [vpGe_zero]; positivity
  · have hqQ : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq
    rw [Padic.norm_eq_zpow_neg_valuation hqQ, Padic.valuation_ratCast]
    unfold vpGe; simp only [hq, false_or]
    constructor
    · intro h; exact zpow_le_zpow_right₀ hp1.le (neg_le_neg h)
    · intro h; have hle := (zpow_le_zpow_iff_right₀ hp1).mp h; omega

/-- Every `p`-local rational (`vpGe p 0 q`) is congruent mod `p` to an integer `z : ℤ`. -/
private theorem vpGe_zero_exists_int_congr {p : ℕ} [hp : Fact (Nat.Prime p)] {q : ℚ}
    (hq : vpGe p 0 q) : ∃ z : ℤ, vpGe p 1 (q - (z : ℚ)) := by
  by_cases hq0 : q = 0
  · exact ⟨0, by subst hq0; simp [vpGe_zero]⟩
  · have hndvd_den : ¬ p ∣ q.den := by
      intro hdvd
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hndvd_num : ¬ (p : ℤ) ∣ q.num := by
        intro hnum
        have hnat : p ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
        have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnat hdvd
        rw [hcop.gcd_eq_one] at h1
        exact hp.out.not_dvd_one h1
      have hnum_ne : (q.num : ℚ) ≠ 0 := by
        intro h0; exact hq0 (by rw [← Rat.num_div_den q, h0, zero_div])
      have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hval : padicValRat p q = padicValRat p (q.num : ℚ) - padicValRat p (q.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q]
        exact padicValRat.div hnum_ne hden_ne
      have hv_num : padicValRat p (q.num : ℚ) = 0 := padicValRat_intCast_of_not_dvd hndvd_num
      have hv_den : (1 : ℤ) ≤ padicValRat p (q.den : ℚ) := by
        have hv1 : vpGe p 1 ((q.den : ℤ) : ℚ) :=
          vpGe_intCast_of_dvd (k := 1) (by simpa using Int.natCast_dvd_natCast.mpr hdvd)
        have hneZ : ((q.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
        simpa using hv1.resolve_left hneZ
      have hle := hq.resolve_left hq0
      omega
    have hden_zmod : (q.den : ZMod p) ≠ 0 := by
      intro h0
      exact hndvd_den ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
    let r : ZMod p := (q.num : ZMod p) * (q.den : ZMod p)⁻¹
    let z : ℤ := (r.val : ℤ)
    have hz_cast : (z : ZMod p) = r := by
      dsimp only [z]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcong : ((q.num - z * (q.den : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast; rw [hz_cast]; dsimp only [r]
      rw [mul_assoc, inv_mul_cancel₀ hden_zmod, mul_one, sub_self]
    have hnum_vp : vpGe p 1 ((q.num - z * (q.den : ℤ) : ℤ) : ℚ) :=
      vpGe_one_of_zmod_eq_zero hcong
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hden_val : padicValRat p (q.den : ℚ) = 0 := padicValRat_natCast_of_not_dvd hndvd_den
    refine ⟨z, ?_⟩
    have hrew : q - (z : ℚ) = ((q.num - z * (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; field_simp [hden_ne]
    rw [hrew]
    simpa using vpGe_div_of_val_eq hnum_vp hden_ne hden_val

/-- Power congruence in `ℤ_{(p)}`: if `vpGe p 0 x`, `vpGe p 0 y`, `vpGe p 1 (x - y)`,
then `vpGe p 1 (x^n - y^n)`. -/
private theorem vpGe_one_pow_sub_pow {p : ℕ} [Fact (Nat.Prime p)] {x y : ℚ}
    (hx : vpGe p 0 x) (hy : vpGe p 0 y) (hxy : vpGe p 1 (x - y)) (n : ℕ) :
    vpGe p 1 (x ^ n - y ^ n) := by
  induction n with
  | zero => simp [vpGe_zero]
  | succ n ih =>
    have hid : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by
      rw [pow_succ', pow_succ']; ring
    rw [hid]
    have h1 := vpGe_mul hx ih
    have h2 := vpGe_mul hxy (vpGe_pow hy n)
    simp only [zero_add, mul_zero, add_zero] at h1 h2
    exact vpGe_add h1 h2

/-- Fermat's Little Theorem in `ℤ_{(p)}`: if `q ≠ 0` and `padicValRat p q = 0`,
then `vpGe p 1 (q ^ (p - 1) - 1)`. -/
private theorem vpGe_fermat_unit {p : ℕ} [Fact (Nat.Prime p)] {q : ℚ}
    (hq0 : q ≠ 0) (hqv : padicValRat p q = 0) :
    vpGe p 1 (q ^ (p - 1) - 1) := by
  have hq_ge0 : vpGe p 0 q := vpGe_of_eq hqv
  obtain ⟨z, hz⟩ := vpGe_zero_exists_int_congr hq_ge0
  have hz_ge0 : vpGe p 0 (z : ℚ) := vpGe_intCast_zero p z
  have hz_nz : (z : ZMod p) ≠ 0 := by
    intro h0
    have hz1 : vpGe p 1 (z : ℚ) := vpGe_one_of_zmod_eq_zero h0
    have hq1 : vpGe p 1 q := by
      have := vpGe_add hz hz1
      simpa using this
    have := hq1.resolve_left hq0
    omega
  have hferm : ((z ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hz_nz, sub_self]
  have h1 : vpGe p 1 ((z : ℚ) ^ (p - 1) - 1) := by
    simpa using vpGe_one_of_zmod_eq_zero hferm
  have h2 : vpGe p 1 (q ^ (p - 1) - (z : ℚ) ^ (p - 1)) :=
    vpGe_one_pow_sub_pow hq_ge0 hz_ge0 hz (p - 1)
  have hsum := vpGe_add h2 h1
  simpa using hsum

/-! ### Exact `ZMod p` Power-Sum & Binomial-Filter Identities -/

/-- Exact power-sum over `(ZMod p)ˣ`: `∑ u : (ZMod p)ˣ, u^n = -1` if `(p - 1) ∣ n`, else `0`. -/
theorem sum_units_pow_zmod (p : ℕ) [hp : Fact (Nat.Prime p)] (n : ℕ) :
    (∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ n)) = if (p - 1) ∣ n then (-1 : ZMod p) else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hdvd : (p - 1) ∣ n
  · simp only [hdvd, ↓reduceIte]
    have hterm : ∀ u : (ZMod p)ˣ, (u : ZMod p) ^ n = 1 := by
      intro u
      rcases hdvd with ⟨k, rfl⟩
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one u.ne_zero, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul, mul_one]
    have hcast : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hcast
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hg_ne1 : (g : ZMod p) ^ n ≠ 1 := by
      intro h1
      have hu1 : g ^ n = 1 := Units.ext (by simpa using h1)
      have hd : orderOf g ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hu1
      rw [hord] at hd
      exact hdvd hd
    set S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ n
    have hmul : (g : ZMod p) ^ n * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hterm : ∀ u : (ZMod p)ˣ, (g : ZMod p) ^ n * (u : ZMod p) ^ n =
          (((g * u : (ZMod p)ˣ) : ZMod p) ^ n) := fun u => by
        rw [Units.val_mul, mul_pow]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun u : (ZMod p)ˣ => (u : ZMod p) ^ n)
    have hzero : ((g : ZMod p) ^ n - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hg_ne1
    · exact h2

private theorem sum_Ico_pow_zmod (p : ℕ) [hp : Fact (Nat.Prime p)] (n : ℕ) :
    (∑ u ∈ Finset.Ico 1 p, (u : ZMod p) ^ n) = if (p - 1) ∣ n then (-1 : ZMod p) else 0 := by
  rw [← sum_units_pow_zmod p n]
  refine Finset.sum_bij (fun u hu => Units.mk0 (u : ZMod p) (by
      have h1 := (Finset.mem_Ico.mp hu).1
      have h2 := (Finset.mem_Ico.mp hu).2
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff u p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u1 h1 u2 h2 heq
    have hval := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) heq
    simp only [Units.val_mk0, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ico.mp h1).2,
      Nat.mod_eq_of_lt (Finset.mem_Ico.mp h2).2] at hval
    exact hval
  · intro u _
    have hv_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
    have hv_pos : 1 ≤ (u : ZMod p).val := by
      by_contra h0
      have hz : (u : ZMod p).val = 0 := by omega
      exact u.ne_zero ((ZMod.val_eq_zero _).mp hz)
    refine ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨hv_pos, hv_lt⟩, ?_⟩
    exact Units.ext (by simp)
  · intro u _; simp

/-- **Exact `ZMod p` Binomial-Filter Miracle**:
For EVERY prime `p`, EVERY `c : ZMod p` (zero or nonzero!), and EVERY `k ≥ 1`:
`∑_{1 ≤ j ≤ k, (p - 1) ∣ j} C(k, j) * c^{k - j} = 1` if `(p - 1) ∣ k`, and `0` otherwise! -/
theorem sum_choose_filter_dvd_zmod (p : ℕ) [hp : Fact (Nat.Prime p)] (c : ZMod p)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
      (Nat.choose k j : ZMod p) * c ^ (k - j)) =
      if (p - 1) ∣ k then (1 : ZMod p) else 0 := by
  by_cases hc : c = 0
  · subst hc
    have hzero : ∀ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
        j ≠ k → (Nat.choose k j : ZMod p) * (0 : ZMod p) ^ (k - j) = 0 := by
      intro j hj hne
      have hjle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      rw [zero_pow (by omega), mul_zero]
    by_cases hdvd : (p - 1) ∣ k
    · simp only [hdvd, ↓reduceIte]
      rw [Finset.sum_eq_single k hzero]
      · simp [Nat.choose_self]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hdvd⟩) hnot
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => hzero j hj ?_
      rintro rfl; exact hdvd (Finset.mem_filter.mp hj).2
  · -- Nonzero c: evaluate S = ∑_{u : (ZMod p)ˣ} (c + u)^k in two ways!
    have hS1 : (∑ u : (ZMod p)ˣ, (c + (u : ZMod p)) ^ k) =
        (if (p - 1) ∣ k then (-1 : ZMod p) else 0) - c ^ k := by
      have hfull : (∑ x : ZMod p, x ^ k) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
        have hsplit : (Finset.univ : Finset (ZMod p)) =
            insert 0 (Finset.univ.filter fun x : ZMod p => x ≠ 0) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          exact eq_or_ne x 0
        rw [hsplit, Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
        refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.mem_filter.mp hx).2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 _ x2 _ h; simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
        · intro u _; exact ⟨(u : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩,
            Units.ext rfl⟩
        · intro x _; simp
      have hshift : (∑ x : ZMod p, (c + x) ^ k) = ∑ x : ZMod p, x ^ k :=
        Equiv.sum_comp (Equiv.addLeft c) (fun x : ZMod p => x ^ k)
      have hsplit0 : (∑ x : ZMod p, (c + x) ^ k) =
          c ^ k + ∑ u : (ZMod p)ˣ, (c + (u : ZMod p)) ^ k := by
        have hsplit : (Finset.univ : Finset (ZMod p)) =
            insert 0 (Finset.univ.filter fun x : ZMod p => x ≠ 0) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          exact eq_or_ne x 0
        rw [hsplit, Finset.sum_insert (by simp), add_zero]
        congr 1
        refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.mem_filter.mp hx).2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 _ x2 _ h; simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
        · intro u _; exact ⟨(u : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩,
            Units.ext rfl⟩
        · intro x _; simp
      rw [hfull, sum_units_pow_zmod p k] at hshift
      rw [hsplit0] at hshift
      exact eq_sub_of_add_eq' hshift
    have hS2 : (∑ u : (ZMod p)ˣ, (c + (u : ZMod p)) ^ k) =
        -c ^ k - ∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
          (Nat.choose k j : ZMod p) * c ^ (k - j) := by
      have hexp : ∀ u : (ZMod p)ˣ, (c + (u : ZMod p)) ^ k =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * c ^ (k - j) * (u : ZMod p) ^ j := by
        intro u
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hfactor : ∀ j ∈ Finset.range (k + 1),
          (∑ u : (ZMod p)ˣ, (Nat.choose k j : ZMod p) * c ^ (k - j) * (u : ZMod p) ^ j) =
            (Nat.choose k j : ZMod p) * c ^ (k - j) * (if (p - 1) ∣ j then (-1 : ZMod p) else 0) := by
        intro j _
        rw [← Finset.mul_sum, sum_units_pow_zmod p j]
      rw [Finset.sum_congr rfl hfactor]
      have hsplit0 : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit0, Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, dvd_zero, ↓reduceIte,
        mul_neg, mul_one]
      have hfilt : (∑ j ∈ Finset.Icc 1 k,
            (Nat.choose k j : ZMod p) * c ^ (k - j) * (if (p - 1) ∣ j then (-1 : ZMod p) else 0)) =
          -(∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ZMod p) * c ^ (k - j)) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hfilt, sub_eq_add_neg]
    have heq : -c ^ k - ∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
          (Nat.choose k j : ZMod p) * c ^ (k - j) =
        (if (p - 1) ∣ k then (-1 : ZMod p) else 0) - c ^ k := hS2.symm.trans hS1
    split_ifs at heq ⊢
    · exact eq_of_sub_eq_zero (by linear_combination -heq)
    · exact eq_of_sub_eq_zero (by linear_combination -heq)

/-! ### Odd-Prime Matthews–Watts Moments, Denominators, & Clausen–von Staudt Law -/

/-- Odd-prime Matthews–Watts moment denominator `D_n(p, a) = p - p^n - (p - 1) * (p / a)^n`. -/
def mwDenom (p : ℕ) (a : ℚ) (n : ℕ) : ℚ :=
  (p : ℚ) - (p : ℚ) ^ n - ((p - 1 : ℕ) : ℚ) * ((p : ℚ) / a) ^ n

/-- Branch constant power sum `S_k = ∑_{r=0}^{p-2} (-b_r / a)^k`. -/
def mwBranchPowerSum (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (k : ℕ) : ℚ :=
  ∑ r : Fin (p - 1), (-(b r) / a) ^ k

/-- Odd-prime Matthews–Watts invariant moments `μ_n` defined by the exact transfer recurrence. -/
def mwMoment (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (∑ j : Fin (n + 1),
      (Nat.choose (n + 1) j.1 : ℚ) * mwBranchPowerSum p a b (n + 1 - j.1) *
        ((p : ℚ) / a) ^ j.1 * mwMoment p a b j.1) / mwDenom p a (n + 1)

theorem mwMoment_zero (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) : mwMoment p a b 0 = 1 := by
  rw [mwMoment]

theorem mwDenom_neg {p : ℕ} (hp3 : 3 ≤ p) {a : ℚ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    mwDenom p a n < 0 := by
  unfold mwDenom
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hpa : (0 : ℚ) < ((p : ℚ) / a) ^ n := by positivity
  have hpn : (p : ℚ) ≤ (p : ℚ) ^ n := by
    have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using (by exact_mod_cast this : ((p ^ 1 : ℕ) : ℚ) ≤ ((p ^ n : ℕ) : ℚ))
  nlinarith

theorem mwDenom_ne_zero {p : ℕ} (hp3 : 3 ≤ p) {a : ℚ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    mwDenom p a n ≠ 0 :=
  ne_of_lt (mwDenom_neg hp3 ha hn)

theorem mwMoment_recurrence {p : ℕ} (hp3 : 3 ≤ p) {a : ℚ} (ha : 0 < a) (b : Fin (p - 1) → ℚ)
    {n : ℕ} (hn : 1 ≤ n) :
    mwDenom p a n * mwMoment p a b n =
      ∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * mwBranchPowerSum p a b (n - j) *
          ((p : ℚ) / a) ^ j * mwMoment p a b j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [mwMoment]
  have hne := mwDenom_ne_zero hp3 ha (Nat.succ_pos m)
  rw [mul_div_cancel₀ _ hne]
  simp only [Nat.succ_eq_add_one]
  exact Fin.sum_univ_eq_sum_range
    (fun j => (Nat.choose (m + 1) j : ℚ) * mwBranchPowerSum p a b (m + 1 - j) *
      ((p : ℚ) / a) ^ j * mwMoment p a b j) (m + 1)

private theorem padicValRat_mwDenom_one {p : ℕ} [hp : Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a) :
    padicValRat p (mwDenom p (a : ℚ) 1) = 1 := by
  have heq : mwDenom p (a : ℚ) 1 = -((p - 1 : ℕ) : ℚ) * (p : ℚ) / (a : ℚ) := by
    unfold mwDenom; ring
  rw [heq]
  have hpm1_ndvd : ¬ p ∣ (p - 1) := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd; omega
  have hpm1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [padicValRat.div (mul_ne_zero (neg_ne_zero.mpr hpm1_ne) hp_ne) ha_ne,
    padicValRat.mul (neg_ne_zero.mpr hpm1_ne) hp_ne, padicValRat.neg,
    padicValRat_natCast_of_not_dvd hpm1_ndvd, padicValRat.self hp.out.one_lt,
    padicValRat_intCast_of_not_dvd ha_ndvd]
  ring

private theorem mwDenom_div_p_ge_two {p : ℕ} [hp : Fact (Nat.Prime p)] (_hp3 : 3 ≤ p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a) {n : ℕ} (hn : 2 ≤ n) :
    vpGe p 1 (mwDenom p (a : ℚ) n / (p : ℚ) - 1) ∧
    mwDenom p (a : ℚ) n / (p : ℚ) ≠ 0 ∧
    padicValRat p (mwDenom p (a : ℚ) n / (p : ℚ)) = 0 := by
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hrew : mwDenom p (a : ℚ) n / (p : ℚ) - 1 =
      -(p : ℚ) ^ (n - 1) - ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ (n - 1) / (a : ℚ) ^ n := by
    unfold mwDenom
    have hpow : (p : ℚ) ^ n = (p : ℚ) * (p : ℚ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [div_pow, hpow]; field_simp [hp_ne, ha_ne]; ring
  have hvp : vpGe p 1 (mwDenom p (a : ℚ) n / (p : ℚ) - 1) := by
    rw [hrew]
    have h1 : vpGe p 1 (-(p : ℚ) ^ (n - 1)) :=
      vpGe_neg (vpGe_mono (by omega : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ)) (vpGe_prime_pow p (n - 1)))
    have han_val : padicValRat p ((a : ℚ) ^ n) = 0 := by
      rw [padicValRat.pow, padicValRat_intCast_of_not_dvd ha_ndvd, mul_zero]
    have hnum_vp : vpGe p 1 (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ (n - 1)) := by
      have h := vpGe_mul (vpGe_natCast_zero p (p - 1))
        (vpGe_mono (by omega : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ)) (vpGe_prime_pow p (n - 1)))
      simpa using h
    have h2 : vpGe p 1 (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ (n - 1) / (a : ℚ) ^ n) := by
      simpa using vpGe_div_of_val_eq hnum_vp (pow_ne_zero n ha_ne) han_val
    exact vpGe_sub h1 h2
  have hadd := vp_add_of_gt (p := p) (k := 0) (q := 1) (r := mwDenom p (a : ℚ) n / (p : ℚ) - 1)
    one_ne_zero (by simp) (by simpa using hvp)
  have heq1 : (1 : ℚ) + (mwDenom p (a : ℚ) n / (p : ℚ) - 1) = mwDenom p (a : ℚ) n / (p : ℚ) := by ring
  rw [heq1] at hadd
  exact ⟨hvp, hadd.1, hadd.2⟩

/-- **Exact Odd-Prime Clausen–von Staudt Moment Law (`[BW4]`)**:
For EVERY odd prime `p`, EVERY `a ≥ 2` with `p ∤ a`, EVERY `b : Fin (p - 1) → ℤ` satisfying
`b_r ≡ -a(r + 1) (mod p)`, and EVERY `n ≥ 1`:
1. If `(p - 1) ∤ n`: `vpGe p 0 (mwMoment p a b n)` (`p`-integral!).
2. If `(p - 1) ∣ n`: `mwMoment p a b n ≠ 0`, `padicValRat p (mwMoment p a b n) = -1`, AND
   `vpGe p 1 ((p : ℚ) * mwMoment p a b n + 1)` (i.e. `p * μ_n ≡ -1 (mod p)`!)! -/
theorem mwMoment_oddPrime_clausen_von_staudt {p : ℕ} [hp : Fact (Nat.Prime p)] (hp_odd : Odd p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a)
    (b : Fin (p - 1) → ℤ) (hb_cong : ∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r)) :
    ∀ n : ℕ, 1 ≤ n →
      (¬ (p - 1) ∣ n → vpGe p 0 (mwMoment p (a : ℚ) (fun r => (b r : ℚ)) n)) ∧
      ((p - 1) ∣ n →
        mwMoment p (a : ℚ) (fun r => (b r : ℚ)) n ≠ 0 ∧
        padicValRat p (mwMoment p (a : ℚ) (fun r => (b r : ℚ)) n) = -1 ∧
        vpGe p 1 ((p : ℚ) * mwMoment p (a : ℚ) (fun r => (b r : ℚ)) n + 1)) := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.out.two_le
    rcases hp_odd with ⟨t, ht⟩; omega
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have ha_ne : (a : ℚ) ≠ 0 := haQ.ne'
  have ha_val : padicValRat p (a : ℚ) = 0 := padicValRat_intCast_of_not_dvd ha_ndvd
  let bQ : Fin (p - 1) → ℚ := fun r => (b r : ℚ)
  -- Each branch root -b_r / a is congruent mod p to r + 1
  have hroot_cong : ∀ r : Fin (p - 1), vpGe p 1 (-(bQ r) / (a : ℚ) - ((r.1 + 1 : ℕ) : ℚ)) := by
    intro r
    have hrew : -(bQ r) / (a : ℚ) - ((r.1 + 1 : ℕ) : ℚ) =
        -((a * (r.1 + 1 : ℤ) + b r : ℤ) : ℚ) / (a : ℚ) := by
      dsimp only [bQ]; push_cast; field_simp [ha_ne]; ring
    rw [hrew]
    have hnum : vpGe p 1 (-((a * (r.1 + 1 : ℤ) + b r : ℤ) : ℚ)) :=
      vpGe_neg (vpGe_intCast_of_dvd (k := 1) (by simpa using hb_cong r))
    simpa using vpGe_div_of_val_eq hnum ha_ne ha_val
  have hroot_ge0 : ∀ r : Fin (p - 1), vpGe p 0 (-(bQ r) / (a : ℚ)) := by
    intro r
    simpa using vpGe_div_of_val_eq (vpGe_neg (vpGe_intCast_zero p (b r))) ha_ne ha_val
  have hS_cong : ∀ k : ℕ,
      vpGe p 1 (mwBranchPowerSum p (a : ℚ) bQ k - (if (p - 1) ∣ k then (-1 : ℚ) else 0)) := by
    intro k
    have hdiff1 : vpGe p 1 (mwBranchPowerSum p (a : ℚ) bQ k -
        ∑ r : Fin (p - 1), ((r.1 + 1 : ℕ) : ℚ) ^ k) := by
      unfold mwBranchPowerSum
      rw [← Finset.sum_sub_distrib]
      refine vpGe_sum _ 1 _ fun r _ =>
        vpGe_one_pow_sub_pow (hroot_ge0 r) (vpGe_natCast_zero p (r.1 + 1)) (hroot_cong r) k
    have hsum_Ico : (∑ r : Fin (p - 1), ((r.1 + 1 : ℕ) : ℚ) ^ k) =
        ∑ u ∈ Finset.Ico 1 p, (u : ℚ) ^ k := by
      refine Finset.sum_bij (fun r _ => r.1 + 1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_Ico.mpr ⟨by omega, by have := r.2; omega⟩
      · intro r1 _ r2 _ h; exact Fin.ext (by omega)
      · intro u hu
        exact ⟨⟨u - 1, by have := Finset.mem_Ico.mp hu; omega⟩, Finset.mem_univ _,
          by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩
      · intro _ _; rfl
    have hdiff2 : vpGe p 1 ((∑ u ∈ Finset.Ico 1 p, (u : ℚ) ^ k) -
        (if (p - 1) ∣ k then (-1 : ℚ) else 0)) := by
      let Zsum : ℤ := (∑ u ∈ Finset.Ico 1 p, (u : ℤ) ^ k) - (if (p - 1) ∣ k then (-1 : ℤ) else 0)
      have hcast : (Zsum : ℚ) = (∑ u ∈ Finset.Ico 1 p, (u : ℚ) ^ k) -
          (if (p - 1) ∣ k then (-1 : ℚ) else 0) := by
        dsimp only [Zsum]; push_cast; split_ifs <;> simp
      rw [← hcast]
      refine vpGe_one_of_zmod_eq_zero ?_
      dsimp only [Zsum]; push_cast
      rw [sum_Ico_pow_zmod p k]
      split_ifs <;> simp
    rw [hsum_Ico] at hdiff1
    simpa using vpGe_add hdiff1 hdiff2
  have hS_ge0 : ∀ k : ℕ, vpGe p 0 (mwBranchPowerSum p (a : ℚ) bQ k) := by
    intro k; unfold mwBranchPowerSum
    exact vpGe_sum _ 0 _ fun r _ => by simpa using vpGe_pow (hroot_ge0 r) k
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    have hrec := mwMoment_recurrence hp3 haQ bQ hn1
    -- Split j = 0 from 1 ≤ j < n in the recurrence RHS
    have hsplit : (∑ j ∈ Finset.range n,
        (Nat.choose n j : ℚ) * mwBranchPowerSum p (a : ℚ) bQ (n - j) *
          ((p : ℚ) / (a : ℚ)) ^ j * mwMoment p (a : ℚ) bQ j) =
        mwBranchPowerSum p (a : ℚ) bQ n +
        ∑ j ∈ Finset.Ico 1 n,
          (Nat.choose n j : ℚ) * mwBranchPowerSum p (a : ℚ) bQ (n - j) *
            ((p : ℚ) / (a : ℚ)) ^ j * mwMoment p (a : ℚ) bQ j := by
      have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp [mwMoment_zero]
    rw [hsplit] at hrec
    -- Every term j ∈ Ico 1 n has vpGe p 1!
    have htail_vp : vpGe p 1 (∑ j ∈ Finset.Ico 1 n,
        (Nat.choose n j : ℚ) * mwBranchPowerSum p (a : ℚ) bQ (n - j) *
          ((p : ℚ) / (a : ℚ)) ^ j * mwMoment p (a : ℚ) bQ j) := by
      refine vpGe_sum _ 1 _ fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjn := (Finset.mem_Ico.mp hj).2
      have hpa_vp : vpGe p (j : ℤ) (((p : ℚ) / (a : ℚ)) ^ j) := by
        have h1 : vpGe p 1 ((p : ℚ) / (a : ℚ)) := by
          simpa using vpGe_div_of_val_eq (vpGe_prime_pow p 1) ha_ne ha_val
        simpa using vpGe_pow h1 j
      have hmj_vp : vpGe p (1 - (j : ℤ)) (mwMoment p (a : ℚ) bQ j) := by
        have hih := ih j hjn hj1
        by_cases hj1_eq : j = 1
        · subst hj1_eq
          have hnd : ¬ (p - 1) ∣ 1 := by intro hd; have := Nat.le_of_dvd Nat.one_pos hd; omega
          simpa using hih.1 hnd
        · by_cases hd : (p - 1) ∣ j
          · exact vpGe_mono (by omega : 1 - (j : ℤ) ≤ -1) (vpGe_of_eq (hih.2 hd).2.1)
          · exact vpGe_mono (by omega : 1 - (j : ℤ) ≤ 0) (hih.1 hd)
      have hcoef : vpGe p 0 ((Nat.choose n j : ℚ) * mwBranchPowerSum p (a : ℚ) bQ (n - j)) := by
        simpa using vpGe_mul (vpGe_natCast_zero p (Nat.choose n j)) (hS_ge0 (n - j))
      have h12 := vpGe_mul hcoef hpa_vp
      have h123 := vpGe_mul h12 hmj_vp
      simpa using h123
    -- Now separate n = 1 vs n ≥ 2!
    by_cases hn1_eq : n = 1
    · subst hn1_eq
      have hnd : ¬ (p - 1) ∣ 1 := by intro hd; have := Nat.le_of_dvd Nat.one_pos hd; omega
      refine ⟨fun _ => ?_, fun hd => absurd hd hnd⟩
      have hS1 : vpGe p 1 (mwBranchPowerSum p (a : ℚ) bQ 1) := by
        simpa [hnd] using hS_cong 1
      have hrhs : vpGe p 1 (mwDenom p (a : ℚ) 1 * mwMoment p (a : ℚ) bQ 1) := by
        rw [hrec]; exact vpGe_add hS1 htail_vp
      have hd_ne := mwDenom_ne_zero hp3 haQ le_rfl
      have hd_val := padicValRat_mwDenom_one hp3 ha ha_ndvd
      have hdiv := vpGe_div_of_val_eq hrhs hd_ne hd_val
      have heq : mwDenom p (a : ℚ) 1 * mwMoment p (a : ℚ) bQ 1 / mwDenom p (a : ℚ) 1 =
          mwMoment p (a : ℚ) bQ 1 := by field_simp [hd_ne]
      rw [heq] at hdiv; simpa using hdiv
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨hD_cong, hD_ne, hD_val⟩ := mwDenom_div_p_ge_two hp3 ha ha_ndvd hn2
      have hrec' : (mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) =
          mwBranchPowerSum p (a : ℚ) bQ n +
          ∑ j ∈ Finset.Ico 1 n,
            (Nat.choose n j : ℚ) * mwBranchPowerSum p (a : ℚ) bQ (n - j) *
              ((p : ℚ) / (a : ℚ)) ^ j * mwMoment p (a : ℚ) bQ j := by
        rw [← hrec]; field_simp [hp_ne]
      constructor
      · intro hnd
        have hSn : vpGe p 1 (mwBranchPowerSum p (a : ℚ) bQ n) := by
          simpa [hnd] using hS_cong n
        have hprod : vpGe p 1 ((mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n)) := by
          rw [hrec']; exact vpGe_add hSn htail_vp
        have hpmu : vpGe p 1 ((p : ℚ) * mwMoment p (a : ℚ) bQ n) := by
          have h := vpGe_div_of_val_eq hprod hD_ne hD_val
          have heq : (mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) /
              (mwDenom p (a : ℚ) n / (p : ℚ)) = (p : ℚ) * mwMoment p (a : ℚ) bQ n :=
            mul_div_cancel_left₀ _ hD_ne
          rw [heq] at h; simpa using h
        have hmu := vpGe_div_of_val_eq hpmu hp_ne (padicValRat.self hp.out.one_lt)
        have heq : (p : ℚ) * mwMoment p (a : ℚ) bQ n / (p : ℚ) = mwMoment p (a : ℚ) bQ n := by
          field_simp [hp_ne]
        rw [heq] at hmu; simpa using hmu
      · intro hdvd
        have hSn : vpGe p 1 (mwBranchPowerSum p (a : ℚ) bQ n + 1) := by
          have h := hS_cong n
          simp only [hdvd, ↓reduceIte, sub_neg_eq_add] at h; exact h
        have hrhs_p1 : vpGe p 1 ((mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) + 1) := by
          rw [hrec', add_right_comm]
          exact vpGe_add hSn htail_vp
        -- Deduce p * μ_n ≠ 0 and padicValRat p (p * μ_n) = 0
        have hprod_val := vp_add_of_gt (p := p) (k := 0) (q := -1)
          (r := (mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) + 1)
          (by norm_num) (by simp) (by simpa using hrhs_p1)
        have hrew_p : (-1 : ℚ) + ((mwDenom p (a : ℚ) n / (p : ℚ)) *
            ((p : ℚ) * mwMoment p (a : ℚ) bQ n) + 1) =
            (mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) := by ring
        rw [hrew_p] at hprod_val
        have hpmu_ne : (p : ℚ) * mwMoment p (a : ℚ) bQ n ≠ 0 := right_ne_zero_of_mul hprod_val.1
        have hmu_ne : mwMoment p (a : ℚ) bQ n ≠ 0 := right_ne_zero_of_mul hpmu_ne
        have hpmu_val : padicValRat p ((p : ℚ) * mwMoment p (a : ℚ) bQ n) = 0 := by
          have h := hprod_val.2
          rw [padicValRat.mul hD_ne hpmu_ne, hD_val, zero_add] at h
          exact h
        have hmu_val : padicValRat p (mwMoment p (a : ℚ) bQ n) = -1 := by
          rw [padicValRat.mul hp_ne hmu_ne, padicValRat.self hp.out.one_lt] at hpmu_val
          omega
        have hpmu_cong : vpGe p 1 ((p : ℚ) * mwMoment p (a : ℚ) bQ n + 1) := by
          have hid : (p : ℚ) * mwMoment p (a : ℚ) bQ n + 1 =
              ((mwDenom p (a : ℚ) n / (p : ℚ)) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) + 1) -
              (mwDenom p (a : ℚ) n / (p : ℚ) - 1) * ((p : ℚ) * mwMoment p (a : ℚ) bQ n) := by ring
          rw [hid]
          exact vpGe_sub hrhs_p1 (by simpa using vpGe_mul hD_cong (vpGe_of_eq hpmu_val))
        exact ⟨hmu_ne, hmu_val, hpmu_cong⟩

/-! ### Raw Odd-Prime Discontinuity Trap (`v_p(Δ^k (p · μ_{(p-1)·})(0)) = 0`) -/

/-- Raw (non-Euler-removed) odd-prime moment sequence `m ↦ p * μ_{(p-1)m}` (`[BW4]`). -/
def mwRawKL (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (m : ℕ) : ℚ :=
  (p : ℚ) * mwMoment p a b ((p - 1) * m)

/-- **Raw Discontinuity Trap (`[BW4]`)**:
Without the Euler factor `(1 - p^{(p-1)m - 1})`, EVERY Mahler difference `k ≥ 1` of `mwRawKL`
has `padicValRat p = 0` (`ℚ_[p]` norm `= 1`), so `mwRawKL` fails even `C^0(ℤ_p)` continuity! -/
theorem mwRawKL_not_continuous_trap {p : ℕ} [hp : Fact (Nat.Prime p)] (hp_odd : Odd p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a)
    (b : Fin (p - 1) → ℤ) (hb_cong : ∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r))
    {k : ℕ} (hk : 1 ≤ k) :
    mahlerDiff (mwRawKL p (a : ℚ) (fun r => (b r : ℚ))) k ≠ 0 ∧
    padicValRat p (mahlerDiff (mwRawKL p (a : ℚ) (fun r => (b r : ℚ))) k) = 0 ∧
    ‖(mahlerDiff (mwRawKL p (a : ℚ) (fun r => (b r : ℚ))) k : ℚ_[p])‖ = 1 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; rcases hp_odd with ⟨t, ht⟩; omega
  let bQ : Fin (p - 1) → ℚ := fun r => (b r : ℚ)
  have hcvs := mwMoment_oddPrime_clausen_von_staudt hp_odd ha ha_ndvd b hb_cong
  -- Show mahlerDiff (mwRawKL ...) k - (-1)^k has vpGe p 1!
  have hdiff : vpGe p 1 (mahlerDiff (mwRawKL p (a : ℚ) bQ) k - (-1 : ℚ) ^ k) := by
    unfold mahlerDiff
    have hbin0 : (∑ m ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ)) = 0 := by
      have h := add_pow (1 : ℚ) (-1 : ℚ) k
      rw [add_neg_cancel, zero_pow (by omega)] at h
      rw [h]; refine Finset.sum_congr rfl fun m _ => by ring
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hbin0 ⊢
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin0 ⊢
    have hsum_neg : (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (-1)) =
        (-1 : ℚ) ^ k := by
      have : (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (-1)) =
          -(∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [this]; linarith only [hbin0]
    have hrew : (-1 : ℚ) ^ k * mwRawKL p (a : ℚ) bQ 0 +
          (∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * mwRawKL p (a : ℚ) bQ m) -
          (-1 : ℚ) ^ k =
        (-1 : ℚ) ^ k * (p : ℚ) +
        ∑ m ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) *
          (mwRawKL p (a : ℚ) bQ m + 1) := by
      have h0 : mwRawKL p (a : ℚ) bQ 0 = (p : ℚ) := by simp [mwRawKL, mwMoment_zero]
      rw [h0, add_sub_assoc]
      congr 1
      rw [← hsum_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hrew]
    refine vpGe_add ?_ (vpGe_sum _ 1 _ fun m hm => ?_)
    · have h1 := vpGe_mul (vpGe_pow (vpGe_intCast_zero p (-1)) k) (vpGe_prime_pow p 1)
      simpa using h1
    · have hm1 := (Finset.mem_Icc.mp hm).1
      have hpm_pos : 1 ≤ (p - 1) * m := Nat.mul_pos (by omega) hm1
      have hcong := (hcvs ((p - 1) * m) hpm_pos).2 (dvd_mul_right (p - 1) m)
      have hcoef : vpGe p 0 ((-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ)) := by
        simpa using vpGe_mul (vpGe_pow (vpGe_intCast_zero p (-1)) (k - m)) (vpGe_natCast_zero p _)
      simpa [mwRawKL] using vpGe_mul hcoef hcong.2.2
  have hbase_ne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hbase_val : padicValRat p ((-1 : ℚ) ^ k) = 0 := by
    rw [padicValRat.pow, padicValRat.neg, padicValRat.one, mul_zero]
  have hres := vp_add_of_gt hbase_ne hbase_val (by simpa using hdiff)
  have heq : (-1 : ℚ) ^ k + (mahlerDiff (mwRawKL p (a : ℚ) bQ) k - (-1 : ℚ) ^ k) =
      mahlerDiff (mwRawKL p (a : ℚ) bQ) k := by ring
  rw [heq] at hres
  refine ⟨hres.1, hres.2, ?_⟩
  have hQne : (mahlerDiff (mwRawKL p (a : ℚ) bQ) k : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hres.1
  rw [Padic.norm_eq_zpow_neg_valuation hQne, Padic.valuation_ratCast, hres.2, neg_zero, zpow_zero]

/-! ### Euler-Removed Kubota–Leopoldt `mwKL`, Sharp Mahler Law, & Amice `C^ω(ℤ_p)` Analyticity -/

/-- Euler-removed odd-prime Kubota–Leopoldt function:
`mwKL p a b m = (p - p^{(p-1)m}) * μ_{(p-1)m}` (`= p - 1` at `m = 0`;
`= (1 - p^{(p-1)m - 1}) * p * μ_{(p-1)m}` for `m ≥ 1`, with ZERO negative exponents!). -/
def mwKL (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (m : ℕ) : ℚ :=
  ((p : ℚ) - (p : ℚ) ^ ((p - 1) * m)) * mwMoment p a b ((p - 1) * m)

theorem mwKL_zero (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) :
    mwKL p a b 0 = (p : ℚ) - 1 := by
  simp [mwKL, mwMoment_zero]

/-- Polynomial transfer operator for the odd-prime Matthews–Watts map. -/
noncomputable def mwPolyTransfer (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (P : Polynomial ℚ) :
    Polynomial ℚ :=
  ((1 / (p : ℚ)) • P.comp (Polynomial.C (p : ℚ) * Polynomial.X)) +
  ∑ r : Fin (p - 1),
    (1 / (p : ℚ)) • P.comp (Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a))

/-- Invariant moment linear functional `Λ_p(∑ c_n X^n) = ∑ c_n μ_n`. -/
noncomputable def mwInvFunctional (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (P : Polynomial ℚ) : ℚ :=
  P.sum fun n c => c * mwMoment p a b n

private theorem mwInvFunctional_zero (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) :
    mwInvFunctional p a b 0 = 0 := by
  simp [mwInvFunctional]

private theorem mwInvFunctional_add (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (P Q : Polynomial ℚ) :
    mwInvFunctional p a b (P + Q) = mwInvFunctional p a b P + mwInvFunctional p a b Q := by
  unfold mwInvFunctional
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; ring

private theorem mwInvFunctional_sub (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (P Q : Polynomial ℚ) :
    mwInvFunctional p a b (P - Q) = mwInvFunctional p a b P - mwInvFunctional p a b Q := by
  have h := mwInvFunctional_add p a b (P - Q) Q
  rw [sub_add_cancel] at h; linarith

private theorem mwInvFunctional_smul (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (c : ℚ)
    (P : Polynomial ℚ) :
    mwInvFunctional p a b (c • P) = c * mwInvFunctional p a b P := by
  unfold mwInvFunctional
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  have hsub : (c • P).support ⊆ P.support := Polynomial.support_smul c P
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n _ => by simp; ring
  · intro n _ hnot
    simp only [Polynomial.mem_support_iff, not_not] at hnot
    rw [hnot, zero_mul]

private theorem mwInvFunctional_C_mul (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (c : ℚ)
    (P : Polynomial ℚ) :
    mwInvFunctional p a b (Polynomial.C c * P) = c * mwInvFunctional p a b P := by
  rw [← Polynomial.smul_eq_C_mul, mwInvFunctional_smul]

private theorem mwInvFunctional_finset_sum {ι : Type*} (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ)
    (s : Finset ι) (f : ι → Polynomial ℚ) :
    mwInvFunctional p a b (∑ i ∈ s, f i) = ∑ i ∈ s, mwInvFunctional p a b (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mwInvFunctional_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mwInvFunctional_add, ih]

private theorem mwInvFunctional_monomial (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (n : ℕ) (c : ℚ) :
    mwInvFunctional p a b (Polynomial.monomial n c) = c * mwMoment p a b n := by
  unfold mwInvFunctional
  rw [Polynomial.sum_monomial_index]; simp

private theorem mwInvFunctional_X_pow (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (n : ℕ) :
    mwInvFunctional p a b (Polynomial.X ^ n) = mwMoment p a b n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, mwInvFunctional_monomial, one_mul]

private theorem mwPolyTransfer_add (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (P Q : Polynomial ℚ) :
    mwPolyTransfer p a b (P + Q) = mwPolyTransfer p a b P + mwPolyTransfer p a b Q := by
  unfold mwPolyTransfer
  simp only [Polynomial.add_comp, smul_add, Finset.sum_add_distrib]
  abel

private theorem mwPolyTransfer_smul (p : ℕ) (a : ℚ) (b : Fin (p - 1) → ℚ) (c : ℚ)
    (P : Polynomial ℚ) :
    mwPolyTransfer p a b (c • P) = c • mwPolyTransfer p a b P := by
  unfold mwPolyTransfer
  simp only [Polynomial.smul_comp, smul_comm (1 / (p : ℚ)) c, Finset.smul_sum, smul_add]

/-- Exact transfer-operator invariance `Λ_p(L_p(P)) = Λ_p(P)` for EVERY polynomial `P : Polynomial ℚ`! -/
theorem mwInvFunctional_mwPolyTransfer {p : ℕ} (hp3 : 3 ≤ p) {a : ℚ} (ha : 0 < a)
    (b : Fin (p - 1) → ℚ) (P : Polynomial ℚ) :
    mwInvFunctional p a b (mwPolyTransfer p a b P) = mwInvFunctional p a b P := by
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  -- First verify on monomials X^n
  have hpow : ∀ n : ℕ, mwInvFunctional p a b (mwPolyTransfer p a b (Polynomial.X ^ n)) =
      mwMoment p a b n := by
    intro n
    unfold mwPolyTransfer
    rw [mwInvFunctional_add, mwInvFunctional_smul, mwInvFunctional_finset_sum]
    simp_rw [mwInvFunctional_smul]
    have hcomp1 : (Polynomial.X ^ n : Polynomial ℚ).comp (Polynomial.C (p : ℚ) * Polynomial.X) =
        Polynomial.C ((p : ℚ) ^ n) * Polynomial.X ^ n := by
      rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow]
    rw [hcomp1, mwInvFunctional_C_mul, mwInvFunctional_X_pow]
    have hcomp2 : ∀ r : Fin (p - 1),
        mwInvFunctional p a b
          ((Polynomial.X ^ n : Polynomial ℚ).comp
            (Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a))) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℚ) * (-(b r) / a) ^ (n - j) * ((p : ℚ) / a) ^ j * mwMoment p a b j := by
      intro r
      rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, mwInvFunctional_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : (Polynomial.C ((p : ℚ) / a) * Polynomial.X) ^ j *
          Polynomial.C (-(b r) / a) ^ (n - j) * (Nat.choose n j : Polynomial ℚ) =
          Polynomial.C ((Nat.choose n j : ℚ) * (-(b r) / a) ^ (n - j) * ((p : ℚ) / a) ^ j) *
            Polynomial.X ^ j := by
        rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast, map_mul, map_mul]; ring
      rw [hterm, mwInvFunctional_C_mul, mwInvFunctional_X_pow]
    simp_rw [hcomp2, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ j ∈ Finset.range (n + 1),
        ∑ r : Fin (p - 1),
          (Nat.choose n j : ℚ) * (-(b r) / a) ^ (n - j) * ((p : ℚ) / a) ^ j * mwMoment p a b j) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℚ) * mwBranchPowerSum p a b (n - j) *
            ((p : ℚ) / a) ^ j * mwMoment p a b j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold mwBranchPowerSum
      calc (∑ r : Fin (p - 1), (Nat.choose n j : ℚ) * (-(b r) / a) ^ (n - j) * ((p : ℚ) / a) ^ j * mwMoment p a b j)
          = ∑ r : Fin (p - 1), (-(b r) / a) ^ (n - j) * ((Nat.choose n j : ℚ) * ((p : ℚ) / a) ^ j * mwMoment p a b j) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ r : Fin (p - 1), (-(b r) / a) ^ (n - j)) * ((Nat.choose n j : ℚ) * ((p : ℚ) / a) ^ j * mwMoment p a b j) :=
            (Finset.sum_mul _ _ _).symm
        _ = _ := by ring
    rw [hswap]
    cases n with
    | zero =>
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, mwMoment_zero, mul_one]
      have hS0 : mwBranchPowerSum p a b 0 = ((p - 1 : ℕ) : ℚ) := by
        simp [mwBranchPowerSum]
      rw [hS0, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hp_ne]; ring
    | succ m =>
      rw [Finset.sum_range_succ]
      have hS0 : mwBranchPowerSum p a b 0 = ((p - 1 : ℕ) : ℚ) := by
        simp [mwBranchPowerSum]
      rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, hS0]
      rw [← mwMoment_recurrence hp3 ha b (Nat.succ_pos m)]
      unfold mwDenom
      field_simp [hp_ne]; ring
  -- Extend from X^n to all P : Polynomial ℚ by Polynomial.induction_on'
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mwPolyTransfer_add, mwInvFunctional_add, mwInvFunctional_add, ihP, ihQ]
  | monomial n c =>
    rw [← Polynomial.smul_X_eq_monomial, mwPolyTransfer_smul, mwInvFunctional_smul,
      mwInvFunctional_smul, hpow n, mwInvFunctional_X_pow]

/-- Exact branch-sum formula for `mahlerDiff (mwKL p a b) k` (`k ≥ 1`):
`Δ^k f_p^*(0) = ∑_{r=0}^{p-2} Λ_p((((p/a) X - b_r/a)^{p-1} - 1)^k)`! -/
theorem mahlerDiff_mwKL_eq_sum_branches {p : ℕ} (hp3 : 3 ≤ p) {a : ℚ} (ha : 0 < a)
    (b : Fin (p - 1) → ℚ) (k : ℕ) :
    mahlerDiff (mwKL p a b) k =
      ∑ r : Fin (p - 1),
        mwInvFunctional p a b
          (((Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a)) ^ (p - 1) - 1) ^ k) := by
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let Pk : Polynomial ℚ := (Polynomial.X ^ (p - 1) - 1) ^ k
  have hinv := mwInvFunctional_mwPolyTransfer hp3 ha b Pk
  unfold mwPolyTransfer at hinv
  rw [mwInvFunctional_add, mwInvFunctional_smul, mwInvFunctional_finset_sum] at hinv
  simp_rw [mwInvFunctional_smul] at hinv
  have hbranch : (∑ r : Fin (p - 1),
      mwInvFunctional p a b
        (Pk.comp (Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a)))) =
      (p : ℚ) * (mwInvFunctional p a b Pk -
        (1 / (p : ℚ)) * mwInvFunctional p a b (Pk.comp (Polynomial.C (p : ℚ) * Polynomial.X))) := by
    rw [← Finset.mul_sum] at hinv
    field_simp [hp_ne] at hinv ⊢
    linarith only [hinv]
  have hcomp_r : ∀ r : Fin (p - 1),
      Pk.comp (Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a)) =
        ((Polynomial.C ((p : ℚ) / a) * Polynomial.X + Polynomial.C (-(b r) / a)) ^ (p - 1) - 1) ^ k := by
    intro r; dsimp only [Pk]
    simp [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
  simp_rw [← hcomp_r]
  rw [hbranch]
  -- Evaluate LHS = mahlerDiff (mwKL p a b) k from binomial expansion of Pk = (X^(p-1) - 1)^k!
  have hPk_exp : Pk = ∑ m ∈ Finset.range (k + 1),
      Polynomial.C ((-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ)) * Polynomial.X ^ ((p - 1) * m) := by
    dsimp only [Pk]
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← pow_mul, ← Polynomial.C_eq_natCast, show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp,
      ← map_pow, map_mul]; ring
  have hLPk : mwInvFunctional p a b Pk =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * mwMoment p a b ((p - 1) * m) := by
    rw [hPk_exp, mwInvFunctional_finset_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [mwInvFunctional_C_mul, mwInvFunctional_X_pow]
  have hLPk_comp : mwInvFunctional p a b (Pk.comp (Polynomial.C (p : ℚ) * Polynomial.X)) =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - m) * (Nat.choose k m : ℚ) * (p : ℚ) ^ ((p - 1) * m) *
          mwMoment p a b ((p - 1) * m) := by
    rw [hPk_exp, Polynomial.sum_comp, mwInvFunctional_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mwInvFunctional_C_mul, mwInvFunctional_X_pow]
  have hpc : (p : ℚ) * (1 / (p : ℚ) *
      mwInvFunctional p a b (Pk.comp (Polynomial.C (p : ℚ) * Polynomial.X))) =
      mwInvFunctional p a b (Pk.comp (Polynomial.C (p : ℚ) * Polynomial.X)) := by
    field_simp [hp_ne]
  rw [mul_sub, hpc, hLPk, hLPk_comp]
  unfold mahlerDiff mwKL
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- **Exact Sharp Clausen–von Staudt Mahler Law for ALL Odd Primes `p ≥ 3` (`[BW4]`)**:
For EVERY odd prime `p`, EVERY `a ≥ 2` with `p ∤ a`, EVERY `b : Fin (p - 1) → ℤ` with
`b_r ≡ -a(r + 1) (mod p)`, and EVERY `k ≥ 1`:
1. If `(p - 1) ∣ k`: `mahlerDiff (mwKL p a b) k ≠ 0` AND
   `padicValRat p (mahlerDiff (mwKL p a b) k) = (k : ℤ) - 1` (EXACT!),
2. If `¬ (p - 1) ∣ k`: `vpGe p (k : ℤ) (mahlerDiff (mwKL p a b) k)`! -/
theorem mahlerDiff_mwKL_sharp_clausen_von_staudt {p : ℕ} [hp : Fact (Nat.Prime p)] (hp_odd : Odd p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a)
    (b : Fin (p - 1) → ℤ) (hb_cong : ∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r))
    {k : ℕ} (hk : 1 ≤ k) :
    ((p - 1) ∣ k →
      mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k ≠ 0 ∧
      padicValRat p (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k) = (k : ℤ) - 1) ∧
    (¬ (p - 1) ∣ k →
      vpGe p (k : ℤ) (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k)) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; rcases hp_odd with ⟨t, ht⟩; omega
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have ha_ne : (a : ℚ) ≠ 0 := haQ.ne'
  have ha_val : padicValRat p (a : ℚ) = 0 := padicValRat_intCast_of_not_dvd ha_ndvd
  let bQ : Fin (p - 1) → ℚ := fun r => (b r : ℚ)
  have hcvs := mwMoment_oddPrime_clausen_von_staudt hp_odd ha ha_ndvd b hb_cong
  -- Helper: any polynomial whose coefficients all satisfy vpGe p 0 has vpGe p (-1) (Λ_p P)
  have hpoly_int_vp : ∀ P : Polynomial ℚ, (∀ n, vpGe p 0 (P.coeff n)) →
      vpGe p (-1) (mwInvFunctional p (a : ℚ) bQ P) := by
    intro P hP
    unfold mwInvFunctional
    rw [Polynomial.sum_def]
    refine vpGe_sum _ (-1) _ fun n _ => ?_
    have hmn : vpGe p (-1) (mwMoment p (a : ℚ) bQ n) := by
      cases n with
      | zero => rw [mwMoment_zero]; right; simp
      | succ m =>
        by_cases hd : (p - 1) ∣ (m + 1)
        · exact vpGe_of_eq ((hcvs (m + 1) (Nat.succ_pos m)).2 hd).2.1
        · exact vpGe_mono (by omega : (-1 : ℤ) ≤ 0) ((hcvs (m + 1) (Nat.succ_pos m)).1 hd)
    simpa using vpGe_mul (hP n) hmn
  -- Helper: p-integral polynomials are closed under add, sub, mul, pow
  have hpoly_add : ∀ P Q : Polynomial ℚ, (∀ n, vpGe p 0 (P.coeff n)) → (∀ n, vpGe p 0 (Q.coeff n)) →
      ∀ n, vpGe p 0 ((P + Q).coeff n) := fun P Q hP hQ n => by
    rw [Polynomial.coeff_add]; exact vpGe_add (hP n) (hQ n)
  have hpoly_mul : ∀ P Q : Polynomial ℚ, (∀ n, vpGe p 0 (P.coeff n)) → (∀ n, vpGe p 0 (Q.coeff n)) →
      ∀ n, vpGe p 0 ((P * Q).coeff n) := fun P Q hP hQ n => by
    rw [Polynomial.coeff_mul]
    exact vpGe_sum _ 0 _ fun x _ => by simpa using vpGe_mul (hP x.1) (hQ x.2)
  have hpoly_pow : ∀ P : Polynomial ℚ, (∀ n, vpGe p 0 (P.coeff n)) → ∀ m n, vpGe p 0 ((P ^ m).coeff n) := by
    intro P hP m
    induction m with
    | zero =>
      intro n; rw [pow_zero, Polynomial.coeff_one]; split_ifs
      · right; simp
      · exact vpGe_zero p 0
    | succ m ih =>
      rw [pow_succ]; exact hpoly_mul (P ^ m) P ih hP
  -- Helper: if P - Q = C p * R with P, Q, R p-integral, then P^k - Q^k = C p * S with S p-integral!
  have hpow_congr_p : ∀ P Q R : Polynomial ℚ,
      (∀ n, vpGe p 0 (P.coeff n)) → (∀ n, vpGe p 0 (Q.coeff n)) → (∀ n, vpGe p 0 (R.coeff n)) →
      P = Q + Polynomial.C (p : ℚ) * R →
      ∀ m : ℕ, ∃ S : Polynomial ℚ, (∀ n, vpGe p 0 (S.coeff n)) ∧
        P ^ m = Q ^ m + Polynomial.C (p : ℚ) * S := by
    intro P Q R hP hQ hR hPeq m
    induction m with
    | zero => exact ⟨0, fun _ => by simp [vpGe_zero], by simp⟩
    | succ m ih =>
      rcases ih with ⟨S, hS, hPm⟩
      refine ⟨S * P + Q ^ m * R, ?_, ?_⟩
      · exact hpoly_add _ _ (hpoly_mul S P hS hP) (hpoly_mul (Q ^ m) R (hpoly_pow Q hQ m) hR)
      · rw [pow_succ, hPm, pow_succ, hPeq]; ring
  -- Evaluate each branch r : Fin (p - 1):
  -- Define Q_r := (1/p) • (((p/a) X - b_r/a)^(p-1) - 1) and prove:
  -- vpGe p 1 ((p : ℚ) * Λ_p(Q_r ^ k) + (if (p - 1) ∣ k then 1 else 0))!
  let Ar : Fin (p - 1) → Polynomial ℚ := fun r =>
    Polynomial.C ((p : ℚ) / (a : ℚ)) * Polynomial.X + Polynomial.C (-(bQ r) / (a : ℚ))
  let Qr : Fin (p - 1) → Polynomial ℚ := fun r =>
    (1 / (p : ℚ)) • (Ar r ^ (p - 1) - 1)
  have hbranch_cong : ∀ r : Fin (p - 1),
      vpGe p 1 ((p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Qr r ^ k) +
        (if (p - 1) ∣ k then (1 : ℚ) else 0)) := by
    intro r
    set v : ℚ := -(bQ r) / (a : ℚ)
    -- Show v ≠ 0 and padicValRat p v = 0 (since v ≡ r + 1 mod p and 1 ≤ r + 1 < p)
    have hv_cong : vpGe p 1 (v - ((r.1 + 1 : ℕ) : ℚ)) := by
      have hrew : v - ((r.1 + 1 : ℕ) : ℚ) =
          -((a * (r.1 + 1 : ℤ) + b r : ℤ) : ℚ) / (a : ℚ) := by
        dsimp only [v, bQ]; push_cast; field_simp [ha_ne]; ring
      rw [hrew]
      have hdiv := vpGe_div_of_val_eq
        (vpGe_neg (vpGe_intCast_of_dvd (k := 1) (by simpa using hb_cong r))) ha_ne ha_val
      simpa only [sub_zero, Nat.cast_one] using hdiv
    have hr1_ne : ((r.1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hr1_val : padicValRat p ((r.1 + 1 : ℕ) : ℚ) = 0 :=
      padicValRat_natCast_of_not_dvd (fun hd => by
        have := Nat.le_of_dvd (Nat.succ_pos r.1) hd; have := r.2; omega)
    have hv_val_pair := vp_add_of_gt hr1_ne hr1_val (by simpa only [zero_add] using hv_cong)
    have hv_rew : ((r.1 + 1 : ℕ) : ℚ) + (v - ((r.1 + 1 : ℕ) : ℚ)) = v := by ring
    rw [hv_rew] at hv_val_pair
    have hv_ne : v ≠ 0 := hv_val_pair.1
    have hv_val : padicValRat p v = 0 := hv_val_pair.2
    have hv_ge0 : vpGe p 0 v := vpGe_of_eq hv_val
    -- Decompose Qr r = (C c_r + C d_r * X) + C p * R_r!
    let cr : ℚ := (v ^ (p - 1) - 1) / (p : ℚ)
    let dr : ℚ := ((p - 1 : ℕ) : ℚ) * v ^ (p - 2) / (a : ℚ)
    let Lr : Polynomial ℚ := Polynomial.C cr + Polynomial.C dr * Polynomial.X
    let Rr : Polynomial ℚ := ∑ j ∈ Finset.Icc 2 (p - 1),
      Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) *
        ((p : ℚ) ^ (j - 2) / (a : ℚ) ^ j)) * Polynomial.X ^ j
    have hcr_ge0 : vpGe p 0 cr := by
      simpa [cr] using vpGe_div_of_val_eq (vpGe_fermat_unit hv_ne hv_val) hp_ne
        (padicValRat.self hp.out.one_lt)
    have hdr_val_pair : dr ≠ 0 ∧ padicValRat p dr = 0 := by
      have hpm1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
      have hpm1_val : padicValRat p ((p - 1 : ℕ) : ℚ) = 0 :=
        padicValRat_natCast_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
      have hvp_ne : v ^ (p - 2) ≠ 0 := pow_ne_zero _ hv_ne
      have hvp_val : padicValRat p (v ^ (p - 2)) = 0 := by rw [padicValRat.pow, hv_val, mul_zero]
      refine ⟨div_ne_zero (mul_ne_zero hpm1_ne hvp_ne) ha_ne, ?_⟩
      rw [padicValRat.div (mul_ne_zero hpm1_ne hvp_ne) ha_ne, padicValRat.mul hpm1_ne hvp_ne,
        hpm1_val, hvp_val, ha_val]; ring
    have hdr_ge0 : vpGe p 0 dr := vpGe_of_eq hdr_val_pair.2
    have hQr_decomp : Qr r = Lr + Polynomial.C (p : ℚ) * Rr := by
      have hAr_exp : Ar r ^ (p - 1) - 1 =
          Polynomial.C (v ^ (p - 1) - 1) +
          Polynomial.C (((p - 1 : ℕ) : ℚ) * v ^ (p - 2) * ((p : ℚ) / (a : ℚ))) * Polynomial.X +
          ∑ j ∈ Finset.Icc 2 (p - 1),
            Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) * ((p : ℚ) / (a : ℚ)) ^ j) *
              Polynomial.X ^ j := by
        dsimp only [Ar]
        rw [add_pow]
        have hrange : Finset.range (p - 1 + 1) = insert 0 (insert 1 (Finset.Icc 2 (p - 1))) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hterm0 : (Polynomial.C ((p : ℚ) / (a : ℚ)) * Polynomial.X) ^ 0 *
            Polynomial.C v ^ (p - 1 - 0) * ((p - 1).choose 0 : Polynomial ℚ) =
            Polynomial.C (v ^ (p - 1)) := by simp [← map_pow]
        have hterm1 : (Polynomial.C ((p : ℚ) / (a : ℚ)) * Polynomial.X) ^ 1 *
            Polynomial.C v ^ (p - 1 - 1) * ((p - 1).choose 1 : Polynomial ℚ) =
            Polynomial.C (((p - 1 : ℕ) : ℚ) * v ^ (p - 2) * ((p : ℚ) / (a : ℚ))) * Polynomial.X := by
          rw [pow_one, Nat.choose_one_right, ← Polynomial.C_eq_natCast,
            show p - 1 - 1 = p - 2 by omega, ← map_pow, map_mul, map_mul]; ring
        have htermj : ∀ j ∈ Finset.Icc 2 (p - 1),
            (Polynomial.C ((p : ℚ) / (a : ℚ)) * Polynomial.X) ^ j *
              Polynomial.C v ^ (p - 1 - j) * ((p - 1).choose j : Polynomial ℚ) =
            Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) * ((p : ℚ) / (a : ℚ)) ^ j) *
              Polynomial.X ^ j := fun j _ => by
          rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast, map_mul, map_mul]; ring
        rw [hterm0, hterm1, Finset.sum_congr rfl htermj, map_sub, map_one]; ring
      dsimp only [Qr, Lr, Rr, cr, dr]
      rw [hAr_exp, Polynomial.smul_eq_C_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have h1 : Polynomial.C (1 / (p : ℚ)) * Polynomial.C (v ^ (p - 1) - 1) =
          Polynomial.C ((v ^ (p - 1) - 1) / (p : ℚ)) := by
        rw [← map_mul]; congr 1; ring
      have h2 : Polynomial.C (1 / (p : ℚ)) *
          (Polynomial.C (((p - 1 : ℕ) : ℚ) * v ^ (p - 2) * ((p : ℚ) / (a : ℚ))) * Polynomial.X) =
          Polynomial.C (((p - 1 : ℕ) : ℚ) * v ^ (p - 2) / (a : ℚ)) * Polynomial.X := by
        rw [← mul_assoc, ← map_mul]; congr 2; field_simp [hp_ne]
      have h3 : ∀ j ∈ Finset.Icc 2 (p - 1),
          Polynomial.C (1 / (p : ℚ)) *
            (Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) * ((p : ℚ) / (a : ℚ)) ^ j) *
              Polynomial.X ^ j) =
          Polynomial.C (p : ℚ) *
            (Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) *
              ((p : ℚ) ^ (j - 2) / (a : ℚ) ^ j)) * Polynomial.X ^ j) := by
        intro j hj
        have hj2 := (Finset.mem_Icc.mp hj).1
        calc Polynomial.C (1 / (p : ℚ)) *
                (Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) * ((p : ℚ) / (a : ℚ)) ^ j) *
                  Polynomial.X ^ j)
            = Polynomial.C (1 / (p : ℚ) * ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) *
                ((p : ℚ) / (a : ℚ)) ^ j)) * Polynomial.X ^ j := by rw [← mul_assoc, ← map_mul]
          _ = Polynomial.C ((p : ℚ) * ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) *
                ((p : ℚ) ^ (j - 2) / (a : ℚ) ^ j))) * Polynomial.X ^ j := by
              congr 2
              have hpow : (p : ℚ) ^ j = (p : ℚ) * (p : ℚ) * (p : ℚ) ^ (j - 2) := by
                calc (p : ℚ) ^ j = (p : ℚ) ^ (1 + 1 + (j - 2)) := by congr 1; omega
                  _ = (p : ℚ) * (p : ℚ) * (p : ℚ) ^ (j - 2) := by simp only [pow_add, pow_one]
              rw [div_pow (p : ℚ) (a : ℚ) j, hpow]; field_simp [hp_ne, ha_ne]
          _ = Polynomial.C (p : ℚ) *
                (Polynomial.C ((Nat.choose (p - 1) j : ℚ) * v ^ (p - 1 - j) *
                  ((p : ℚ) ^ (j - 2) / (a : ℚ) ^ j)) * Polynomial.X ^ j) := by
              rw [map_mul, mul_assoc]
      rw [h1, h2, Finset.sum_congr rfl h3]
    have hLr_int : ∀ n, vpGe p 0 (Lr.coeff n) := by
      intro n; dsimp only [Lr]
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      refine vpGe_add ?_ ?_
      · split_ifs; exact hcr_ge0; exact vpGe_zero p 0
      · split_ifs; exact hdr_ge0; exact vpGe_zero p 0
    have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ) (n : ℕ),
        (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
      intro s f n
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    have hRr_int : ∀ n, vpGe p 0 (Rr.coeff n) := by
      intro n; dsimp only [Rr]
      rw [hsum_coeff]
      refine vpGe_sum _ 0 _ fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · have h1 := vpGe_mul (vpGe_natCast_zero p (Nat.choose (p - 1) j))
          (by simpa using vpGe_pow hv_ge0 (p - 1 - j))
        have h2 : vpGe p 0 ((p : ℚ) ^ (j - 2) / (a : ℚ) ^ j) := by
          have haj_val : padicValRat p ((a : ℚ) ^ j) = 0 := by
            rw [padicValRat.pow, ha_val, mul_zero]
          have h := vpGe_div_of_val_eq (vpGe_mono (Nat.cast_nonneg (j - 2)) (vpGe_prime_pow p (j - 2)))
            (pow_ne_zero j ha_ne) haj_val
          simpa using h
        simpa using vpGe_mul h1 h2
      · rw [mul_zero]; exact vpGe_zero p 0
    have hQr_int : ∀ n, vpGe p 0 ((Qr r).coeff n) := by
      rw [hQr_decomp]
      refine hpoly_add _ _ hLr_int (hpoly_mul _ _ (fun n => by
        rw [Polynomial.coeff_C]; split_ifs
        · exact vpGe_natCast_zero p p
        · exact vpGe_zero p 0) hRr_int)
    obtain ⟨Sr, hSr_int, hQr_pow⟩ := hpow_congr_p (Qr r) Lr Rr hQr_int hLr_int hRr_int hQr_decomp k
    -- Reduce Λ_p(Qr^k) to Λ_p(Lr^k) up to p-integral error!
    have hstep1 : vpGe p 1 ((p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Qr r ^ k) -
        (p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k)) := by
      rw [hQr_pow, mwInvFunctional_add, mwInvFunctional_C_mul]
      have hrew : (p : ℚ) * (mwInvFunctional p (a : ℚ) bQ (Lr ^ k) +
          (p : ℚ) * mwInvFunctional p (a : ℚ) bQ Sr) -
          (p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k) =
          (p : ℚ) ^ 2 * mwInvFunctional p (a : ℚ) bQ Sr := by ring
      rw [hrew]
      have h := vpGe_mul (vpGe_prime_pow p 2) (hpoly_int_vp Sr hSr_int)
      simpa using h
    -- Now evaluate (p : ℚ) * Λ_p(Lr^k) mod p!
    have hLr_eval : (p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℚ) * cr ^ (k - j) * dr ^ j * ((p : ℚ) * mwMoment p (a : ℚ) bQ j) := by
      dsimp only [Lr]
      rw [add_comm, add_pow, mwInvFunctional_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : (Polynomial.C dr * Polynomial.X) ^ j * Polynomial.C cr ^ (k - j) *
          (Nat.choose k j : Polynomial ℚ) =
          Polynomial.C ((Nat.choose k j : ℚ) * cr ^ (k - j) * dr ^ j) * Polynomial.X ^ j := by
        rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast, map_mul, map_mul]; ring
      rw [hterm, mwInvFunctional_C_mul, mwInvFunctional_X_pow]; ring
    -- Compare each j ∈ range (k + 1) with -(if 1 ≤ j ∧ (p - 1) ∣ j then C(k, j) * cr^(k-j) else 0)
    have hLr_mod : vpGe p 1 ((p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k) +
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
          (Nat.choose k j : ℚ) * cr ^ (k - j)) := by
      rw [hLr_eval]
      have hfilt_rew : (∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℚ) * cr ^ (k - j)) =
          ∑ j ∈ Finset.range (k + 1),
            if 1 ≤ j ∧ (p - 1) ∣ j then (Nat.choose k j : ℚ) * cr ^ (k - j) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
      rw [hfilt_rew, ← Finset.sum_add_distrib]
      refine vpGe_sum _ 1 _ fun j _ => ?_
      have hcr_pow : vpGe p 0 (cr ^ (k - j)) := by simpa using vpGe_pow hcr_ge0 (k - j)
      have hdr_pow : vpGe p 0 (dr ^ j) := by simpa using vpGe_pow hdr_ge0 j
      by_cases hcond : 1 ≤ j ∧ (p - 1) ∣ j
      · simp only [eq_true hcond, ↓reduceIte]
        have hpm_cong := ((hcvs j hcond.1).2 hcond.2).2.2
        have hdr_ferm : vpGe p 1 (dr ^ j - 1) := by
          rcases hcond.2 with ⟨t, rfl⟩
          rw [pow_mul]
          have h1 := vpGe_fermat_unit hdr_val_pair.1 hdr_val_pair.2
          have hpow1 : vpGe p 0 (dr ^ (p - 1)) := by simpa using vpGe_pow hdr_ge0 (p - 1)
          simpa using vpGe_one_pow_sub_pow hpow1 (vpGe_natCast_zero p 1) h1 t
        have hterm_rew : (Nat.choose k j : ℚ) * cr ^ (k - j) * dr ^ j *
              ((p : ℚ) * mwMoment p (a : ℚ) bQ j) + (Nat.choose k j : ℚ) * cr ^ (k - j) =
            (Nat.choose k j : ℚ) * cr ^ (k - j) *
              (dr ^ j * ((p : ℚ) * mwMoment p (a : ℚ) bQ j + 1) - (dr ^ j - 1)) := by ring
        rw [hterm_rew]
        have hcoef := vpGe_mul (vpGe_natCast_zero p (Nat.choose k j)) hcr_pow
        have hinner := vpGe_sub (by simpa using vpGe_mul hdr_pow hpm_cong) hdr_ferm
        simpa using vpGe_mul hcoef hinner
      · simp only [eq_false hcond, ↓reduceIte, add_zero]
        have hpm_vp : vpGe p 1 ((p : ℚ) * mwMoment p (a : ℚ) bQ j) := by
          cases j with
          | zero => rw [mwMoment_zero, mul_one]; simpa using vpGe_prime_pow p 1
          | succ j' =>
            have hnd : ¬ (p - 1) ∣ (j' + 1) := fun hd => hcond ⟨Nat.succ_pos j', hd⟩
            simpa using vpGe_mul (vpGe_prime_pow p 1) ((hcvs (j' + 1) (Nat.succ_pos j')).1 hnd)
        have hcoef := vpGe_mul (vpGe_mul (vpGe_natCast_zero p (Nat.choose k j)) hcr_pow) hdr_pow
        simpa using vpGe_mul hcoef hpm_vp
    -- Apply our 10-line ZMod p binomial-filter miracle to cr!
    obtain ⟨zc, hzc⟩ := vpGe_zero_exists_int_congr hcr_ge0
    have hbin_cr : vpGe p 1 ((∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
          (Nat.choose k j : ℚ) * cr ^ (k - j)) -
        (if (p - 1) ∣ k then (1 : ℚ) else 0)) := by
      have h1 : vpGe p 1 ((∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℚ) * cr ^ (k - j)) -
          (∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℚ) * (zc : ℚ) ^ (k - j))) := by
        rw [← Finset.sum_sub_distrib]
        refine vpGe_sum _ 1 _ fun j _ => ?_
        rw [← mul_sub]
        simpa using vpGe_mul (vpGe_natCast_zero p (Nat.choose k j))
          (vpGe_one_pow_sub_pow hcr_ge0 (vpGe_intCast_zero p zc) hzc (k - j))
      have h2 : vpGe p 1 ((∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℚ) * (zc : ℚ) ^ (k - j)) -
          (if (p - 1) ∣ k then (1 : ℚ) else 0)) := by
        let Zb : ℤ := (∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℤ) * zc ^ (k - j)) - (if (p - 1) ∣ k then (1 : ℤ) else 0)
        have hcast : (Zb : ℚ) = (∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
              (Nat.choose k j : ℚ) * (zc : ℚ) ^ (k - j)) -
            (if (p - 1) ∣ k then (1 : ℚ) else 0) := by
          dsimp only [Zb]; push_cast; split_ifs <;> simp
        rw [← hcast]
        refine vpGe_one_of_zmod_eq_zero ?_
        dsimp only [Zb]; push_cast
        rw [sum_choose_filter_dvd_zmod p (zc : ZMod p) hk]
        split_ifs <;> simp
      simpa using vpGe_add h1 h2
    -- Combine hstep1, hLr_mod, hbin_cr!
    have hcomb := vpGe_sub (vpGe_add hstep1 hLr_mod) hbin_cr
    have hrew : ((p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Qr r ^ k) -
          (p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k) +
          ((p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Lr ^ k) +
            ∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
              (Nat.choose k j : ℚ) * cr ^ (k - j))) -
        ((∑ j ∈ (Finset.Icc 1 k).filter (fun j => (p - 1) ∣ j),
            (Nat.choose k j : ℚ) * cr ^ (k - j)) -
          (if (p - 1) ∣ k then (1 : ℚ) else 0)) =
        (p : ℚ) * mwInvFunctional p (a : ℚ) bQ (Qr r ^ k) +
          (if (p - 1) ∣ k then (1 : ℚ) else 0) := by ring
    rwa [hrew] at hcomb
  -- Sum over all (p - 1) branches and multiply by p^(k - 1)!
  have hsum_branches : vpGe p 1 ((p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) -
      (if (p - 1) ∣ k then (1 : ℚ) else 0)) := by
    have hsum_all := vpGe_sum (Finset.univ : Finset (Fin (p - 1))) 1 _ (fun r _ => hbranch_cong r)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_all
    have hpm1_mod : vpGe p 1 (((p - 1 : ℕ) : ℚ) * (if (p - 1) ∣ k then (1 : ℚ) else 0) +
        (if (p - 1) ∣ k then (1 : ℚ) else 0)) := by
      have hrew : ((p - 1 : ℕ) : ℚ) * (if (p - 1) ∣ k then (1 : ℚ) else 0) +
          (if (p - 1) ∣ k then (1 : ℚ) else 0) =
          (p : ℚ) * (if (p - 1) ∣ k then (1 : ℚ) else 0) := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
      rw [hrew]
      split_ifs
      · simpa using vpGe_prime_pow p 1
      · simp [vpGe_zero]
    have hsub := vpGe_sub hsum_all hpm1_mod
    have hrew : (p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) +
          ((p - 1 : ℕ) : ℚ) * (if (p - 1) ∣ k then (1 : ℚ) else 0) -
        (((p - 1 : ℕ) : ℚ) * (if (p - 1) ∣ k then (1 : ℚ) else 0) +
          (if (p - 1) ∣ k then (1 : ℚ) else 0)) =
        (p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) -
          (if (p - 1) ∣ k then (1 : ℚ) else 0) := by ring
    rwa [hrew] at hsub
  -- Connect mahlerDiff (mwKL ...) k = p^(k - 1) * (p * ∑_r Λ_p(Qr^k))
  have hmahler_eq : mahlerDiff (mwKL p (a : ℚ) bQ) k =
      (p : ℚ) ^ (k - 1) * ((p : ℚ) * ∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) := by
    rw [mahlerDiff_mwKL_eq_sum_branches hp3 haQ bQ k]
    have hbranch_pow : ∀ r : Fin (p - 1),
        mwInvFunctional p (a : ℚ) bQ ((Ar r ^ (p - 1) - 1) ^ k) =
          (p : ℚ) ^ k * mwInvFunctional p (a : ℚ) bQ (Qr r ^ k) := by
      intro r
      have hAr_eq : Ar r ^ (p - 1) - 1 = Polynomial.C (p : ℚ) * Qr r := by
        dsimp only [Qr]
        rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
        have : (p : ℚ) * (1 / (p : ℚ)) = 1 := by field_simp [hp_ne]
        rw [this, map_one, one_mul]
      rw [hAr_eq, mul_pow, ← map_pow, mwInvFunctional_C_mul]
    rw [Finset.sum_congr rfl fun r _ => hbranch_pow r, ← Finset.mul_sum, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hk]
  constructor
  · intro hdvd
    simp only [hdvd, ↓reduceIte] at hsum_branches
    have hval1 := vp_add_of_gt (p := p) (k := 0) (q := 1)
      (r := (p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) - 1)
      one_ne_zero padicValRat.one (by simpa only [zero_add] using hsum_branches)
    have hrew1 : (1 : ℚ) + ((p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) - 1) =
        (p : ℚ) * (∑ r : Fin (p - 1), mwInvFunctional p (a : ℚ) bQ (Qr r ^ k)) := by ring
    rw [hrew1] at hval1
    rw [hmahler_eq]
    have hpk_ne : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp_ne
    refine ⟨mul_ne_zero hpk_ne hval1.1, ?_⟩
    rw [padicValRat.mul hpk_ne hval1.1, padicValRat_prime_pow p (k - 1), hval1.2, add_zero]
    omega
  · intro hndvd
    simp only [hndvd, ↓reduceIte, sub_zero] at hsum_branches
    rw [hmahler_eq]
    have hmul := vpGe_mul (vpGe_prime_pow p (k - 1)) hsum_branches
    have hexp : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
    rwa [hexp] at hmul

/-! ### Exact Base-`p` Legendre Formula & Amice `C^ω(ℤ_p)` Analyticity (`[BW4]`) -/

/-- Sum of base-`p` digits of `n` (`0` for `p < 2`). -/
def sumBasePDigits (p : ℕ) : ℕ → ℕ
  | n =>
    if _hp : 2 ≤ p then
      if _hn : n = 0 then 0
      else n % p + sumBasePDigits p (n / p)
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by omega)

private theorem sumBasePDigits_pos {p : ℕ} (hp : 2 ≤ p) : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ sumBasePDigits p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [sumBasePDigits]
    simp only [hp, show n ≠ 0 by omega, ↓reduceDIte]
    by_cases hlt : n < p
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hdiv_pos : 1 ≤ n / p := Nat.div_pos (by omega) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have := ih (n / p) hdiv_lt hdiv_pos
      omega

private theorem sumBasePDigits_succ {p : ℕ} [hp : Fact (Nat.Prime p)] :
    ∀ n : ℕ, sumBasePDigits p (n + 1) + (p - 1) * padicValNat p (n + 1) =
      sumBasePDigits p n + 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmod : n % p < p - 1
    · have hmod1 : (n + 1) % p = n % p + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p),
          Nat.mod_eq_of_lt (by omega : n % p + 1 < p)]
      have hndvd : ¬ p ∣ (n + 1) := fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd; omega
      have hv0 : padicValNat p (n + 1) = 0 := by
        rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]; right; right; exact hndvd
      rw [hv0, mul_zero, add_zero]
      have hdiv1 : (n + 1) / p = n / p := by
        have e1 := Nat.div_add_mod n p
        have e2 := Nat.div_add_mod (n + 1) p
        rw [hmod1] at e2; nlinarith
      rw [sumBasePDigits]
      simp only [hp2, Nat.succ_ne_zero, ↓reduceDIte, hmod1, hdiv1]
      by_cases hn0 : n = 0
      · subst hn0; simp [sumBasePDigits]
      · conv_rhs => rw [sumBasePDigits]
        simp only [hp2, hn0, ↓reduceDIte]; omega
    · have hmod_eq : n % p = p - 1 := by have := Nat.mod_lt n (by omega : 0 < p); omega
      have hnp1 : n + 1 = p * (n / p + 1) := by
        have := Nat.div_add_mod n p; rw [hmod_eq] at this; rw [mul_add, mul_one]; omega
      have hmod1 : (n + 1) % p = 0 := by rw [hnp1, Nat.mul_mod_right]
      have hdiv1 : (n + 1) / p = n / p + 1 := by
        rw [hnp1, Nat.mul_div_right _ (by omega : 0 < p)]
      have hv_succ : padicValNat p (n + 1) = 1 + padicValNat p (n / p + 1) := by
        simp only [Nat.padicValNat_def]
        rw [hnp1, Nat.multiplicity_mul hp.out.ne_zero (Nat.succ_ne_zero _),
          Nat.multiplicity_self hp.out.one_lt]
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hmod_eq
        omega
      have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos (by omega)
      have hih := ih (n / p) hdiv_lt
      rw [sumBasePDigits]
      simp only [hp2, Nat.succ_ne_zero, ↓reduceDIte, hmod1, hdiv1, zero_add, hv_succ]
      conv_rhs => rw [sumBasePDigits]
      simp only [hp2, hn_pos.ne', ↓reduceDIte, hmod_eq]
      linarith

/-- **Exact Base-`p` Legendre Identity**:
For EVERY prime `p` and EVERY `k : ℕ`,
`(p - 1) * padicValNat p (Nat.factorial k) + sumBasePDigits p k = k`! -/
theorem legendre_exact_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (k : ℕ) :
    (p - 1) * padicValNat p (Nat.factorial k) + sumBasePDigits p k = k := by
  induction k with
  | zero =>
    rw [Nat.factorial_zero, sumBasePDigits]
    have hv1 : padicValNat p 1 = 0 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]; right; right; exact hp.out.not_dvd_one
    simp [hv1]
  | succ k ih =>
    have hmul : padicValNat p (Nat.factorial (k + 1)) =
        padicValNat p (k + 1) + padicValNat p (Nat.factorial k) := by
      simp only [Nat.padicValNat_def]
      rw [Nat.factorial_succ, Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
    rw [hmul]
    have hstep := sumBasePDigits_succ (p := p) k
    linarith

/-- Sharp Legendre upper bound: for EVERY prime `p` and `k ≥ 1`,
`(p - 1) * padicValNat p (Nat.factorial k) ≤ k - 1`. -/
theorem legendre_prime_le (p : ℕ) [hp : Fact (Nat.Prime p)] {k : ℕ} (hk : 1 ≤ k) :
    (p - 1) * padicValNat p (Nat.factorial k) ≤ k - 1 := by
  have h1 := legendre_exact_prime p k
  have h2 := sumBasePDigits_pos hp.out.two_le hk
  omega

/-- **Odd-Prime (`p ≥ 3`) Amice `C^ω(ℤ_p)` Analyticity Theorem (`[BW4]`)**:
For EVERY odd prime `p`, EVERY `a ≥ 2` with `p ∤ a`, and EVERY `b : Fin (p - 1) → ℤ` with
`b_r ≡ -a(r + 1) (mod p)`:
1. For EVERY `k ≥ 1`, the Taylor coefficient `a_k / k!` satisfies the sharp valuation margin
   `(p - 1) * (v_p(Δ^k f_p^*(0)) - v_p(k!)) ≥ (p - 2) * (k - 1)` (whenever `Δ^k f_p^*(0) ≠ 0`),
   and the unconditional `ℚ_[p]` norm bound
   `‖(Δ^k f_p^*(0) : ℚ_[p]) / (k! : ℚ_[p])‖ ^ (p - 1) ≤ (p : ℝ) ^ (p - 2) * ((1 / (p : ℝ)) ^ (p - 2)) ^ k`.
2. For EVERY radius `0 ≤ r` with `r ^ (p - 1) < (p : ℝ) ^ (p - 2)` (in particular `r = 1`,
   strictly containing the closed unit disk `ℤ_p` since `p - 2 ≥ 1`!):
   `‖(Δ^k f_p^*(0) : ℚ_[p]) / (k! : ℚ_[p])‖ * r ^ k → 0` as `k → ∞`! -/
theorem mwKL_amice_analytic {p : ℕ} [hp : Fact (Nat.Prime p)] (hp_odd : Odd p)
    {a : ℤ} (ha : 2 ≤ a) (ha_ndvd : ¬ (p : ℤ) ∣ a)
    (b : Fin (p - 1) → ℤ) (hb_cong : ∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r)) :
    (∀ k : ℕ, 1 ≤ k →
      (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k ≠ 0 →
        ((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) ≤
          ((p - 1 : ℕ) : ℤ) *
            (padicValRat p (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k) -
              (padicValNat p (Nat.factorial k) : ℤ))) ∧
      ‖(mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k : ℚ_[p]) /
          (Nat.factorial k : ℚ_[p])‖ ^ (p - 1) ≤
        (p : ℝ) ^ (p - 2) * ((1 / (p : ℝ)) ^ (p - 2)) ^ k) ∧
    (∀ r : ℝ, 0 ≤ r → r ^ (p - 1) < (p : ℝ) ^ (p - 2) →
      Tendsto (fun k : ℕ =>
        ‖(mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k : ℚ_[p]) /
          (Nat.factorial k : ℚ_[p])‖ * r ^ k) atTop (nhds 0)) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; rcases hp_odd with ⟨t, ht⟩; omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  let bQ : Fin (p - 1) → ℚ := fun r => (b r : ℚ)
  have hmain : ∀ k : ℕ, 1 ≤ k →
      (mahlerDiff (mwKL p (a : ℚ) bQ) k ≠ 0 →
        ((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) ≤
          ((p - 1 : ℕ) : ℤ) *
            (padicValRat p (mahlerDiff (mwKL p (a : ℚ) bQ) k) -
              (padicValNat p (Nat.factorial k) : ℤ))) ∧
      ‖(mahlerDiff (mwKL p (a : ℚ) bQ) k : ℚ_[p]) / (Nat.factorial k : ℚ_[p])‖ ^ (p - 1) ≤
        (p : ℝ) ^ (p - 2) * ((1 / (p : ℝ)) ^ (p - 2)) ^ k := by
    intro k hk
    have hsharp := mahlerDiff_mwKL_sharp_clausen_von_staudt hp_odd ha ha_ndvd b hb_cong hk
    have hvp_ge : vpGe p ((k : ℤ) - 1) (mahlerDiff (mwKL p (a : ℚ) bQ) k) := by
      by_cases hd : (p - 1) ∣ k
      · exact vpGe_of_eq (hsharp.1 hd).2
      · exact vpGe_mono (by omega : (k : ℤ) - 1 ≤ (k : ℤ)) (hsharp.2 hd)
    have hleg := legendre_prime_le p hk
    have hmargin : mahlerDiff (mwKL p (a : ℚ) bQ) k ≠ 0 →
        ((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) ≤
          ((p - 1 : ℕ) : ℤ) *
            (padicValRat p (mahlerDiff (mwKL p (a : ℚ) bQ) k) -
              (padicValNat p (Nat.factorial k) : ℤ)) := by
      intro hne
      have hge := hvp_ge.resolve_left hne
      have hlegZ : ((p - 1 : ℕ) : ℤ) * (padicValNat p (Nat.factorial k) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by
        exact_mod_cast hleg
      have hpm1Z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hpm2Z : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      have hk1Z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      nlinarith
    refine ⟨hmargin, ?_⟩
    by_cases h0 : mahlerDiff (mwKL p (a : ℚ) bQ) k = 0
    · rw [h0, Rat.cast_zero, zero_div, norm_zero, zero_pow (by omega : p - 1 ≠ 0)]
      positivity
    · have hfac_neQ : ((Nat.factorial k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hquot_ne : mahlerDiff (mwKL p (a : ℚ) bQ) k / ((Nat.factorial k : ℕ) : ℚ) ≠ 0 :=
        div_ne_zero h0 hfac_neQ
      have hquot_cast : ((mahlerDiff (mwKL p (a : ℚ) bQ) k / ((Nat.factorial k : ℕ) : ℚ) : ℚ) : ℚ_[p]) =
          (mahlerDiff (mwKL p (a : ℚ) bQ) k : ℚ_[p]) / (Nat.factorial k : ℚ_[p]) := by
        push_cast; rfl
      rw [← hquot_cast]
      have hQp_ne : ((mahlerDiff (mwKL p (a : ℚ) bQ) k / ((Nat.factorial k : ℕ) : ℚ) : ℚ) : ℚ_[p]) ≠ 0 :=
        Rat.cast_ne_zero.mpr hquot_ne
      rw [Padic.norm_eq_zpow_neg_valuation hQp_ne, Padic.valuation_ratCast,
        padicValRat.div h0 hfac_neQ, padicValRat.of_nat, ← Nat.padicValNat_def]
      rw [← zpow_natCast, ← zpow_mul]
      have hmarg := hmargin h0
      have hexp_le : -(padicValRat p (mahlerDiff (mwKL p (a : ℚ) bQ) k) -
          (padicValNat p (Nat.factorial k) : ℤ)) * ((p - 1 : ℕ) : ℤ) ≤
          -(((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) := by linarith
      calc ((p : ℝ) ^ (-(padicValRat p (mahlerDiff (mwKL p (a : ℚ) bQ) k) -
              (padicValNat p (Nat.factorial k) : ℤ)) * ((p - 1 : ℕ) : ℤ)))
          ≤ (p : ℝ) ^ (-(((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ))) :=
            zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) hexp_le
        _ = (p : ℝ) ^ (p - 2) * ((1 / (p : ℝ)) ^ (p - 2)) ^ k := by
            have heq_exp : -(((p - 2 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) =
                ((p - 2 : ℕ) : ℤ) - ((p - 2 : ℕ) : ℤ) * (k : ℤ) := by
              have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [this]; ring
            rw [heq_exp, zpow_sub₀ hpR.ne', zpow_natCast, zpow_mul, zpow_natCast, zpow_natCast]
            rw [div_eq_mul_inv, one_div, inv_pow, inv_pow]
  refine ⟨hmain, fun r hr0 hr_lt => ?_⟩
  -- Raise to power (p - 1) ≥ 2: (‖a_k / k!‖ * r^k)^(p - 1) ≤ p^(p - 2) * (r^(p - 1) / p^(p - 2))^k → 0!
  set ρ : ℝ := r ^ (p - 1) / (p : ℝ) ^ (p - 2)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by positivity)).mpr hr_lt
  have hpow_lim : Tendsto (fun k : ℕ => (p : ℝ) ^ (p - 2) * ρ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ((p : ℝ) ^ (p - 2))
  rw [Metric.tendsto_atTop] at hpow_lim ⊢
  intro ε hε
  have hεp : 0 < ε ^ (p - 1) := pow_pos hε (p - 1)
  obtain ⟨N, hN⟩ := hpow_lim (ε ^ (p - 1)) hεp
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hN' := hN k (le_trans (le_max_left _ _) hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbd := (hmain k hk1).2
  have hpow_bd : (‖(mahlerDiff (mwKL p (a : ℚ) bQ) k : ℚ_[p]) /
      (Nat.factorial k : ℚ_[p])‖ * r ^ k) ^ (p - 1) < ε ^ (p - 1) := by
    calc (‖(mahlerDiff (mwKL p (a : ℚ) bQ) k : ℚ_[p]) /
            (Nat.factorial k : ℚ_[p])‖ * r ^ k) ^ (p - 1)
        = ‖(mahlerDiff (mwKL p (a : ℚ) bQ) k : ℚ_[p]) /
            (Nat.factorial k : ℚ_[p])‖ ^ (p - 1) * (r ^ (p - 1)) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (p - 1)]
      _ ≤ ((p : ℝ) ^ (p - 2) * ((1 / (p : ℝ)) ^ (p - 2)) ^ k) * (r ^ (p - 1)) ^ k :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (p : ℝ) ^ (p - 2) * ρ ^ k := by
          dsimp only [ρ]
          rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ < ε ^ (p - 1) := hN'
  by_contra hge; push Not at hge
  have := pow_le_pow_left₀ hε.le hge (p - 1)
  linarith

end OddPrimeKubotaLeopoldtAnalyticity

/-!
===============================================================================
PART 3: UNIVERSAL ODD-`a` CLOSED-FORM MAHLER & VOLKENBORN VALUATION DICHOTOMY
===============================================================================
-/

section UniversalOddAMahlerAndVolkenborn

open TwoAdicMahlerAndVanDerPut

private theorem norm_two_padicInt_s3 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  have h : ‖((2 : ℕ) : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  simpa only [Nat.cast_ofNat, one_div] using h

private theorem odd_int_isUnit_padicInt {m : ℤ} (hm : Odd m) : IsUnit (m : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have hndvd : ¬ (2 : ℤ) ∣ m := by
    rcases hm with ⟨k, rfl⟩
    intro ⟨t, ht⟩; omega
  have h2nd : ¬ (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := by
    intro hd
    have := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 m).mp (by simpa using hd)
    exact hndvd (by simpa using this)
  have hnorm_le : ‖(m : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
  have hne0 : (m : ℤ_[2]) ≠ 0 := by
    intro h0; exact h2nd (h0 ▸ dvd_zero _)
  have hval0 : (m : ℤ_[2]).valuation = 0 := by
    by_contra hv
    have hv1 : 1 ≤ (m : ℤ_[2]).valuation := Nat.pos_of_ne_zero hv
    have hdvd : (2 : ℤ_[2]) ∣ (m : ℤ_[2]) := by
      have hspan := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (m : ℤ_[2]) 1).mp
      have hnorm : ‖(m : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hne0]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hmem := hspan (by simpa using hnorm)
      rw [Ideal.mem_span_singleton] at hmem
      simpa using hmem
    exact h2nd hdvd
  rw [PadicInt.norm_eq_zpow_neg_valuation hne0, hval0]; simp

/-- **Universal Odd-`a` Exact `ℤ_[2]` Mahler Closed Form (`[CM3]`)**:
For EVERY odd `a : ℤ` and EVERY `n ≥ 2`,
`a_n(T_{a,1}) = (-1)^{n - 1} * 2^{n - 2} * (n * ((a - 1) / 2) + 1)` in `ℤ_[2]`! -/
theorem mahlerCoeff_affStep2_one_exact {a : ℤ} (ha : Odd a) {n : ℕ} (hn : 2 ≤ n) :
    mahlerCoeff (affStep2 a 1 ha (by decide)) n =
      (-1 : ℤ_[2]) ^ (n - 1) * (2 : ℤ_[2]) ^ (n - 2) *
        ((((n : ℤ) * ((a - 1) / 2) + 1 : ℤ) : ℤ_[2])) := by
  have h2eq := (mahlerCoeff_affStep2_closed_form ha (b := 1) (by decide) hn).1
  have hdiv : 2 * ((a - 1) / 2) = a - 1 := by
    rcases ha with ⟨k, rfl⟩
    omega
  have hsign : (-1 : ℤ_[2]) ^ (n + 1) = (-1 : ℤ_[2]) ^ (n - 1) := by
    have he : n + 1 = (n - 1) + 2 := by omega
    rw [he, pow_add]; ring
  apply mul_left_cancel₀ two_ne_zero_padic
  conv_lhs => rw [h2eq, hsign, ← hdiv]
  push_cast
  ring

/-- **Complete Sharp `mod 4` Valuation Dichotomy for `a_n(T_{a,1})` (`[CM3]`)**:
For EVERY odd `a : ℤ` and EVERY `n ≥ 2`:
1. **`a % 4 = 1` (Flat Envelope)**: `‖a_n(T_{a,1})‖_2 = (1 / 2)^{n - 2}` identically for ALL `n ≥ 2`
   (no odd-`n` valuation spikes!).
2. **`a % 4 = 3` (Even-`n` Envelope + Odd-`n` Spikes)**:
   - `‖a_n(T_{a,1})‖_2 = (1 / 2)^{n - 2} ↔ Even n`,
   - `Odd n → ‖a_n(T_{a,1})‖_2 ≤ (1 / 2)^{n - 1}` (strict valuation spike at every odd `n`).
3. **Certified Deep Spike (`a = 11, n = 3`)**: `‖a_3(T_{11,1})‖_2 = (1 / 2)^5`! -/
theorem mahlerCoeff_affStep2_mod4_dichotomy :
    (∀ {a : ℤ} (ha : Odd a), a % 4 = 1 → ∀ {n : ℕ}, 2 ≤ n →
      ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2)) ∧
    (∀ {a : ℤ} (ha : Odd a), a % 4 = 3 → ∀ {n : ℕ}, 2 ≤ n →
      (‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2) ↔ Even n) ∧
      (Odd n → ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ ≤ (1 / 2 : ℝ) ^ (n - 1))) ∧
    ‖mahlerCoeff (affStep2 11 1 (by decide) (by decide)) 3‖ = (1 / 2 : ℝ) ^ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha ha1 n hn
    have h4 : (4 : ℤ) ∣ (a - 1) := by omega
    exact norm_mahlerCoeff_affStep2_of_four_dvd ha (by decide) h4 hn
  · intro a ha ha3 n hn
    set M : ℤ := (n : ℤ) * ((a - 1) / 2) + 1
    have hnorm_eq : ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ =
        (1 / 2 : ℝ) ^ (n - 2) * ‖(M : ℤ_[2])‖ := by
      rw [mahlerCoeff_affStep2_one_exact ha hn, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, norm_two_padicInt_s3]
    have hq_odd : Odd ((a - 1) / 2) := by
      refine ⟨(a - 3) / 4, ?_⟩
      omega
    have hodd_spike : Odd n → ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ ≤ (1 / 2 : ℝ) ^ (n - 1) := by
      intro hno
      have hM_even : (2 : ℤ) ∣ M := by
        rcases hno with ⟨k, rfl⟩
        rcases hq_odd with ⟨q, hq⟩
        refine ⟨(k : ℤ) * (2 * q + 1) + q + 1, ?_⟩
        dsimp only [M]; rw [hq]; push_cast; ring
      rcases hM_even with ⟨t, ht⟩
      have hM_norm : ‖(M : ℤ_[2])‖ ≤ (1 / 2 : ℝ) := by
        rw [ht, Int.cast_mul, Int.cast_ofNat, norm_mul, norm_two_padicInt_s3]
        have h1 : ‖(t : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
        nlinarith
      rw [hnorm_eq]
      calc (1 / 2 : ℝ) ^ (n - 2) * ‖(M : ℤ_[2])‖
          ≤ (1 / 2 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_norm (by positivity)
        _ = (1 / 2 : ℝ) ^ (n - 1) := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    refine ⟨⟨?_, ?_⟩, hodd_spike⟩
    · intro heq
      by_contra hnot_even
      have hno : Odd n := Nat.not_even_iff_odd.mp hnot_even
      have hle := hodd_spike hno
      have hlt : (1 / 2 : ℝ) ^ (n - 1) < (1 / 2 : ℝ) ^ (n - 2) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    · intro hev
      have hM_odd : Odd M := by
        rcases hev with ⟨k, rfl⟩
        refine ⟨(k : ℤ) * ((a - 1) / 2), ?_⟩
        dsimp only [M]; push_cast; ring
      have hu : ‖(M : ℤ_[2])‖ = 1 := (PadicInt.isUnit_iff).mp (odd_int_isUnit_padicInt hM_odd)
      rw [hnorm_eq, hu, mul_one]
  · rw [mahlerCoeff_affStep2_one_exact (a := 11) (by decide) (n := 3) (by decide)]
    have heq : (-1 : ℤ_[2]) ^ (3 - 1) * (2 : ℤ_[2]) ^ (3 - 2) *
        ((((3 : ℕ) : ℤ) * ((11 - 1 : ℤ) / 2) + 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ 5 := by
      norm_num
    rw [heq, norm_pow, norm_two_padicInt_s3]

/-- **Universal Odd-`(a, b)` Exact Finite-Level Volkenborn Closed Form (`[CM3]`)**:
For EVERY odd `a, b : ℤ` and EVERY `N ≥ 1`:
`volkSum (fun z => (affStep2 a b ha hb z : ℚ_[2])) N = ((a + 1 : ℤ) : ℚ_[2]) * 2^(N - 3) + ((b - 1 : ℤ) : ℚ_[2]) / 4`! -/
theorem volkSum_affStep2_closed_form {a b : ℤ} (ha : Odd a) (hb : Odd b) {N : ℕ} (hN : 1 ≤ N) :
    volkSum (fun z : ℤ_[2] => (affStep2 a b ha hb z : ℚ_[2])) N =
      ((a + 1 : ℤ) : ℚ_[2]) * (2 : ℚ_[2]) ^ ((N : ℤ) - 3) +
        ((b - 1 : ℤ) : ℚ_[2]) / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [volkSum_even_odd_split]
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hev_fn : (fun x : ℤ_[2] => (affStep2 a b ha hb (2 * x) : ℚ_[2])) =
      fun x : ℤ_[2] => (x : ℚ_[2]) := by
    funext x
    have h := affStep2_even ha hb (dvd_mul_right (2 : ℤ_[2]) x)
    have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    simp only [PadicInt.coe_mul, h2c] at hQ
    exact mul_left_cancel₀ h2ne hQ
  have hodd_fn : (fun x : ℤ_[2] => (affStep2 a b ha hb (2 * x + 1) : ℚ_[2])) =
      fun x : ℤ_[2] => (a : ℚ_[2]) * (x : ℚ_[2]) + ((a : ℚ_[2]) + (b : ℚ_[2])) / 2 := by
    funext x
    have hndvd : ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := by
      intro hd
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have : (1 : ℤ_[2]) = (2 * x + 1) - 2 * x := by ring
        rw [this]; exact dvd_sub hd (dvd_mul_right 2 x)
      have hnorm := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (1 : ℤ_[2]) 1
      have hle : ‖(1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
        have hmem : (1 : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
          rw [Ideal.mem_span_singleton]; simpa using h1
        exact hnorm.mpr hmem
      norm_num at hle
    have h := affStep2_odd ha hb hndvd
    have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_intCast, h2c] at hQ
    apply mul_left_cancel₀ h2ne
    rw [hQ]; field_simp [h2ne]; ring
  rw [hev_fn, hodd_fn, volkSum_add, volkSum_const_mul, volkSum_const, volkSum_id]
  have hzpow : (2 : ℚ_[2]) ^ (((k + 1 : ℕ) : ℤ) - 3) = (2 : ℚ_[2]) ^ k / 4 := by
    have hexp : (((k + 1 : ℕ) : ℤ) - 3) = (k : ℤ) - 2 := by omega
    rw [hexp, zpow_sub₀ h2ne, zpow_natCast]
    norm_num
  rw [hzpow]
  push_cast
  field_simp [h2ne]
  ring

/-- **Universal Odd-`a` Volkenborn Closed Form for `b = 1`**:
`volkSum (T_{a,1}) N = (a + 1) * 2^(N - 3)` for EVERY odd `a : ℤ` and EVERY `N ≥ 1`. -/
theorem volkSum_affStep2_one_closed_form {a : ℤ} (ha : Odd a) {N : ℕ} (hN : 1 ≤ N) :
    volkSum (fun z : ℤ_[2] => (affStep2 a 1 ha (by decide) z : ℚ_[2])) N =
      ((a + 1 : ℤ) : ℚ_[2]) * (2 : ℚ_[2]) ^ ((N : ℤ) - 3) := by
  simpa using volkSum_affStep2_closed_form ha (b := 1) (by decide) hN

/-- **Universal Odd-`(a, b)` Volkenborn Integral**:
For EVERY odd `a, b : ℤ`, `∫_{ℤ_2} T_{a,b}(x) dμ_Volk(x) = (b - 1) / 4` (independent of `a`!) -/
theorem hasVolkenbornIntegral_affStep2 {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    HasVolkenbornIntegral (fun z : ℤ_[2] => (affStep2 a b ha hb z : ℚ_[2]))
      (((b - 1 : ℤ) : ℚ_[2]) / 4) := by
  unfold HasVolkenbornIntegral
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hlim : Tendsto (fun N : ℕ =>
      ((a + 1 : ℤ) : ℚ_[2]) * ((2 : ℚ_[2]) ^ (-3 : ℤ) * (2 : ℚ_[2]) ^ N) +
        ((b - 1 : ℤ) : ℚ_[2]) / 4)
      atTop (nhds (((b - 1 : ℤ) : ℚ_[2]) / 4)) := by
    have h1 := (tendsto_two_pow_Q2_zero.const_mul ((2 : ℚ_[2]) ^ (-3 : ℤ))).const_mul ((a + 1 : ℤ) : ℚ_[2])
    have h2 := h1.add (tendsto_const_nhds (x := ((b - 1 : ℤ) : ℚ_[2]) / 4))
    simpa only [mul_zero, zero_add] using h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [volkSum_affStep2_closed_form ha hb hN]
  have hz : (2 : ℚ_[2]) ^ ((N : ℤ) - 3) = (2 : ℚ_[2]) ^ (-3 : ℤ) * (2 : ℚ_[2]) ^ N := by
    rw [sub_eq_neg_add, zpow_add₀ h2ne, zpow_natCast]
  rw [hz]

/-- **Universal Odd-`a` Vanishing Volkenborn Integral (`[CM3]`)**:
For EVERY odd `a : ℤ` (whether `a ≡ 1 mod 4` or `a ≡ 3 mod 4`, positive or negative!),
`∫_{ℤ_2} T_{a,1}(x) dμ_Volk(x) = 0`! -/
theorem hasVolkenbornIntegral_affStep2_one_zero {a : ℤ} (ha : Odd a) :
    HasVolkenbornIntegral (fun z : ℤ_[2] => (affStep2 a 1 ha (by decide) z : ℚ_[2])) 0 := by
  simpa using hasVolkenbornIntegral_affStep2 ha (b := 1) (by decide)

end UniversalOddAMahlerAndVolkenborn

/-!
===============================================================================
PART 4: EXACT `mod 3/4/6` STOPPING-TIME BIASES, `3·Φ(n) mod 2^k` UNIFORMITY,
        & PURE-KERNEL `7x + 1` SURVIVAL PROBABILITY BRACKET `29/100 < p_∞(7) < 31/100`
===============================================================================
-/

section ModResidueBiasesPhiUniformityAndSevenSurv

/-! ### Shared Boolean-Word Prefix-Weight & Snoc/Cons/Append Primitives -/

/-- Number of `true` bits among the first `j` positions of a Boolean word `w : Fin K → Bool`. -/
def prefixWeight {K : ℕ} (w : Fin K → Bool) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin K)).filter (fun i => i.1 < j ∧ w i = true)).card

private def wordSnoc {k : ℕ} (w : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.1 < k then w ⟨i.1, h⟩ else b

private def wordCons {k : ℕ} (b : Bool) (w : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.1 = 0 then b else w ⟨i.1 - 1, by omega⟩

private def wordAppend {K d : ℕ} (w : Fin K → Bool) (v : Fin d → Bool) : Fin (K + d) → Bool :=
  fun i => if h : i.1 < K then w ⟨i.1, h⟩ else v ⟨i.1 - K, by omega⟩

private def wordSnocEquiv (k : ℕ) : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := wordSnoc p.1 p.2
  invFun w := (fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩, w ⟨k, Nat.lt_succ_self k⟩)
  left_inv p := by
    rcases p with ⟨w, b⟩
    apply Prod.ext
    · funext i; simp [wordSnoc, i.2]
    · simp [wordSnoc]
  right_inv w := by
    funext i
    dsimp only [wordSnoc]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega

private def wordConsEquiv (k : ℕ) : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) where
  toFun p := wordCons p.1 p.2
  invFun w := (w ⟨0, Nat.succ_pos k⟩, fun i => w ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  left_inv p := by
    rcases p with ⟨b, w⟩
    apply Prod.ext
    · simp [wordCons]
    · funext i; simp [wordCons]
  right_inv w := by
    funext i
    dsimp only [wordCons]
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp only; omega
    · congr 1; apply Fin.ext; dsimp only; omega

private def wordAppendEquiv (K d : ℕ) : ((Fin K → Bool) × (Fin d → Bool)) ≃ (Fin (K + d) → Bool) where
  toFun p := wordAppend p.1 p.2
  invFun u := (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨K + j.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨w, v⟩
    apply Prod.ext
    · funext i; simp [wordAppend, i.2]
    · funext j; simp [wordAppend]
  right_inv u := by
    funext i
    dsimp only [wordAppend]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega

private theorem prefixWeight_zero {K : ℕ} (w : Fin K → Bool) : prefixWeight w 0 = 0 := by
  unfold prefixWeight
  have : (Finset.univ : Finset (Fin K)).filter (fun i => i.1 < 0 ∧ w i = true) = ∅ := by
    ext i; simp
  rw [this, Finset.card_empty]

private theorem prefixWeight_le {K : ℕ} (w : Fin K → Bool) (j : ℕ) : prefixWeight w j ≤ K := by
  unfold prefixWeight
  calc ((Finset.univ : Finset (Fin K)).filter _).card
      ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
    _ = K := by simp

private theorem prefixWeight_wordSnoc_of_le {k : ℕ} (w : Fin k → Bool) (b : Bool) {j : ℕ} (hj : j ≤ k) :
    prefixWeight (wordSnoc w b) j = prefixWeight w j := by
  unfold prefixWeight
  refine Finset.card_bij (fun i hi => ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hlt : i.1 < k := by omega
    simpa [wordSnoc, hlt] using hi.2
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.1, by simpa [wordSnoc, i.2] using hi.2⟩

private theorem prefixWeight_wordSnoc_succ {k : ℕ} (w : Fin k → Bool) (b : Bool) :
    prefixWeight (wordSnoc w b) (k + 1) = prefixWeight w k + if b = true then 1 else 0 := by
  unfold prefixWeight
  have hpart : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 < k + 1 ∧ wordSnoc w b i = true) =
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 < k ∧ wordSnoc w b i = true)) ∪
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = k ∧ wordSnoc w b i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have := i.2
    constructor
    · intro ⟨_, hw⟩
      by_cases h : i.1 < k
      · left; exact ⟨h, hw⟩
      · right; exact ⟨by omega, hw⟩
    · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact ⟨by omega, hw⟩
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 < k ∧ wordSnoc w b i = true))
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = k ∧ wordSnoc w b i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hleft : ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 < k ∧ wordSnoc w b i = true)).card =
      prefixWeight w k := by
    simpa [prefixWeight] using prefixWeight_wordSnoc_of_le w b le_rfl
  have hright : ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = k ∧ wordSnoc w b i = true)).card =
      if b = true then 1 else 0 := by
    cases b with
    | false =>
      have : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = k ∧ wordSnoc w false i = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hik, hw⟩
        have hnl : ¬ i.1 < k := by omega
        simp [wordSnoc, hnl] at hw
      rw [this]; simp
    | true =>
      have : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = k ∧ wordSnoc w true i = true) =
          {⟨k, Nat.lt_succ_self k⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro h; exact h.1
        · intro h; refine ⟨h, ?_⟩; dsimp only [wordSnoc]; exact dite_eq_right_iff.mpr fun hlt => by omega
      rw [this]; simp
  rw [hleft, hright]; rfl

private theorem prefixWeight_wordCons_succ {k : ℕ} (b : Bool) (w : Fin k → Bool) (j : ℕ) :
    prefixWeight (wordCons b w) (j + 1) = (if b = true then 1 else 0) + prefixWeight w j := by
  unfold prefixWeight
  have hpart : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 < j + 1 ∧ wordCons b w i = true) =
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = 0 ∧ wordCons b w i = true)) ∪
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => 0 < i.1 ∧ i.1 < j + 1 ∧ wordCons b w i = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro ⟨hlt, hw⟩
      by_cases h0 : i.1 = 0
      · left; exact ⟨h0, hw⟩
      · right; exact ⟨by omega, hlt, hw⟩
    · rintro (⟨h0, hw⟩ | ⟨_, hlt, hw⟩)
      · exact ⟨by omega, hw⟩
      · exact ⟨hlt, hw⟩
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = 0 ∧ wordCons b w i = true))
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => 0 < i.1 ∧ i.1 < j + 1 ∧ wordCons b w i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have h0 : ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = 0 ∧ wordCons b w i = true)).card =
      if b = true then 1 else 0 := by
    cases b with
    | false =>
      have : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = 0 ∧ wordCons false w i = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hw⟩; simp [wordCons, h0] at hw
      rw [this]; simp
    | true =>
      have : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.1 = 0 ∧ wordCons true w i = true) =
          {⟨0, Nat.succ_pos k⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, by simp [wordCons, h]⟩
      rw [this]; simp
  have hrest : ((Finset.univ : Finset (Fin (k + 1))).filter
        (fun i => 0 < i.1 ∧ i.1 < j + 1 ∧ wordCons b w i = true)).card =
      ((Finset.univ : Finset (Fin k)).filter (fun i => i.1 < j ∧ w i = true)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; have := i.2; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hne0 : i.1 ≠ 0 := by omega
      exact ⟨by omega, by simpa [wordCons, hne0] using hi.2.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by simpa [wordCons] using hi.2⟩
  rw [h0, hrest]

private theorem prefixWeight_wordAppend_of_le {K d : ℕ} (w : Fin K → Bool) (v : Fin d → Bool)
    {j : ℕ} (hj : j ≤ K) :
    prefixWeight (wordAppend w v) j = prefixWeight w j := by
  unfold prefixWeight
  refine Finset.card_bij (fun i hi => ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < K := by omega
    exact ⟨hi.1, by simpa [wordAppend, hlt] using hi.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.1, by simpa [wordAppend, i.2] using hi.2⟩

private theorem prefixWeight_wordAppend_add {K d : ℕ} (w : Fin K → Bool) (v : Fin d → Bool) (j : ℕ) :
    prefixWeight (wordAppend w v) (K + j) = prefixWeight w K + prefixWeight v j := by
  unfold prefixWeight
  have hpart : (Finset.univ : Finset (Fin (K + d))).filter (fun i => i.1 < K + j ∧ wordAppend w v i = true) =
      ((Finset.univ : Finset (Fin (K + d))).filter (fun i => i.1 < K ∧ wordAppend w v i = true)) ∪
      ((Finset.univ : Finset (Fin (K + d))).filter (fun i => K ≤ i.1 ∧ i.1 < K + j ∧ wordAppend w v i = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro ⟨hlt, hw⟩
      by_cases h : i.1 < K
      · left; exact ⟨h, hw⟩
      · right; exact ⟨by omega, hlt, hw⟩
    · rintro (⟨h, hw⟩ | ⟨_, hlt, hw⟩)
      · exact ⟨by omega, hw⟩
      · exact ⟨hlt, hw⟩
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (K + d))).filter (fun i => i.1 < K ∧ wordAppend w v i = true))
      ((Finset.univ : Finset (Fin (K + d))).filter (fun i => K ≤ i.1 ∧ i.1 < K + j ∧ wordAppend w v i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hleft : ((Finset.univ : Finset (Fin (K + d))).filter (fun i => i.1 < K ∧ wordAppend w v i = true)).card =
      prefixWeight w K := by
    simpa [prefixWeight] using prefixWeight_wordAppend_of_le w v le_rfl
  have hright : ((Finset.univ : Finset (Fin (K + d))).filter
        (fun i => K ≤ i.1 ∧ i.1 < K + j ∧ wordAppend w v i = true)).card =
      ((Finset.univ : Finset (Fin d)).filter (fun i => i.1 < j ∧ v i = true)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.1 - K, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; have := i.2; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hnl : ¬ i.1 < K := by omega
      exact ⟨by omega, by simpa [wordAppend, hnl] using hi.2.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨K + i.1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnl : ¬ K + i.1 < K := by omega
      exact ⟨by omega, by omega, by simpa [wordAppend, hnl] using hi.2⟩
  rw [hleft, hright]; rfl

private theorem prefixWeight_compParityVec {K j : ℕ} (hj : j ≤ K) (n : ℕ) :
    prefixWeight (compParityVec K n) j = compOddCount j n := by
  rw [compOddCount_eq_card_true]
  unfold prefixWeight
  refine Finset.card_bij (fun i hi => ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hj⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i.2, hi⟩

/-- Pure-`ℕ` list addition helper (for kernel DP totals). -/
def foldAddNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + foldAddNat xs

private theorem foldAddNat_eq_sum_getD (cs : List ℕ) :
    foldAddNat cs = ∑ i ∈ Finset.range cs.length, cs.getD i 0 := by
  induction cs with
  | nil => simp [foldAddNat]
  | cons x xs ih =>
    simp only [foldAddNat, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih]
    omega

/-! ### Part 4a: Exact `mod 3/4/6` Stopping-Time Biases via Pure-`ℕ` `O(K^2)` `mod 12` DP (`K = 64`) -/

/-- Truncated probability mass of `σ_c(n) ≡ r (mod m)` for `1 ≤ σ_c(n) ≤ K`. -/
noncomputable def terrasModDensityTrunc (m r K : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 K).filter (fun k => k % m = r), terrasDensity k

/-- Exact asymptotic probability `P(σ_c(n) ≡ r (mod m))`, defined order-theoretically via `sSup`. -/
noncomputable def terrasModProb (m r : ℕ) : ℝ :=
  sSup (Set.range (terrasModDensityTrunc m r))

theorem terrasModDensityTrunc_zero (m r : ℕ) : terrasModDensityTrunc m r 0 = 0 := by
  simp [terrasModDensityTrunc]

theorem terrasModDensityTrunc_succ (m r K : ℕ) :
    terrasModDensityTrunc m r (K + 1) =
      terrasModDensityTrunc m r K + if (K + 1) % m = r then terrasDensity (K + 1) else 0 := by
  unfold terrasModDensityTrunc
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    ring
  · rw [add_zero]

theorem terrasModDensityTrunc_mono (m r : ℕ) : Monotone (terrasModDensityTrunc m r) := by
  refine monotone_nat_of_le_succ fun K => ?_
  rw [terrasModDensityTrunc_succ]
  split_ifs
  · linarith only [terrasDensity_nonneg (K + 1)]
  · linarith

theorem terrasModDensityTrunc_le_cum (m r K : ℕ) :
    terrasModDensityTrunc m r K ≤ terrasCumDensity K := by
  unfold terrasModDensityTrunc terrasCumDensity
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
    terrasDensity_nonneg k

theorem terrasModDensityTrunc_bddAbove (m r : ℕ) :
    BddAbove (Set.range (terrasModDensityTrunc m r)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨K, rfl⟩
  have hle := terrasModDensityTrunc_le_cum m r K
  have hcum : terrasCumDensity K ≤ 1 := by
    have := (one_sub_terrasCumDensity_le K).1
    linarith
  linarith

theorem tendsto_terrasModDensityTrunc (m r : ℕ) :
    Tendsto (terrasModDensityTrunc m r) atTop (nhds (terrasModProb m r)) := by
  have h := tendsto_atTop_ciSup (terrasModDensityTrunc_mono m r) (terrasModDensityTrunc_bddAbove m r)
  simpa only [terrasModProb, iSup] using h

/-- **Exact Two-Sided Tail Sandwich for `terrasModProb m r`**:
For EVERY modulus `m`, residue `r`, and truncation depth `K`:
`terrasModDensityTrunc m r K ≤ terrasModProb m r ≤ terrasModDensityTrunc m r K + terrasTailDensity K`! -/
theorem terrasModProb_sandwich (m r K : ℕ) :
    terrasModDensityTrunc m r K ≤ terrasModProb m r ∧
    terrasModProb m r ≤ terrasModDensityTrunc m r K + terrasTailDensity K := by
  refine ⟨le_csSup (terrasModDensityTrunc_bddAbove m r) (Set.mem_range_self K), ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨M, rfl⟩
  by_cases hMK : M ≤ K
  · have h1 := terrasModDensityTrunc_mono m r hMK
    have h2 := terrasTailDensity_nonneg K
    linarith
  · have hKM : K ≤ M := by omega
    have hdiff : terrasModDensityTrunc m r M - terrasModDensityTrunc m r K ≤
        terrasCumDensity M - terrasCumDensity K := by
      unfold terrasModDensityTrunc terrasCumDensity
      have hsub1 : (Finset.Icc 1 K).filter (fun k => k % m = r) ⊆
          (Finset.Icc 1 M).filter (fun k => k % m = r) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hKM)
      have hsub2 : Finset.Icc 1 K ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hKM
      have hs1 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k % m = r), terrasDensity k -
          ∑ k ∈ (Finset.Icc 1 K).filter (fun k => k % m = r), terrasDensity k =
          ∑ k ∈ ((Finset.Icc 1 M).filter (fun k => k % m = r)) \
            ((Finset.Icc 1 K).filter (fun k => k % m = r)), terrasDensity k := by
        rw [sub_eq_iff_eq_add, Finset.sum_sdiff hsub1]
      have hs2 : ∑ k ∈ Finset.Icc 1 M, terrasDensity k - ∑ k ∈ Finset.Icc 1 K, terrasDensity k =
          ∑ k ∈ Finset.Icc 1 M \ Finset.Icc 1 K, terrasDensity k := by
        rw [sub_eq_iff_eq_add, Finset.sum_sdiff hsub2]
      rw [hs1, hs2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => terrasDensity_nonneg k
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1.1, fun hK => hk.2 ⟨hK, hk.1.2⟩⟩
    have hM1 : terrasCumDensity M ≤ 1 := by
      have := (one_sub_terrasCumDensity_le M).1
      linarith
    have htail : terrasTailDensity K = 1 - terrasCumDensity K := rfl
    linarith

/-- Active words of length `k` with exact weight `o` (no drop in `1..k`). -/
def collatzActiveWords (k o : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun w =>
    (∀ j ∈ Finset.Icc 1 k, 2 ^ j ≤ 3 ^ prefixWeight w j) ∧ prefixWeight w k = o

/-- Words of length `k` that drop for the FIRST time at step `k`. -/
def collatzDropWords (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun w =>
    1 ≤ k ∧ 3 ^ prefixWeight w k < 2 ^ k ∧
      ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ prefixWeight w j

private theorem card_collatzDropWords_eq_terrasStopClasses (k : ℕ) :
    (collatzDropWords k).card = (terrasStopClasses k).card := by
  have hbij := compParityVec_bijective k
  symm
  refine Finset.card_bij (fun r _ => compParityVec k r.1) ?_ ?_ ?_
  · intro r hr
    simp only [terrasStopClasses, collatzDropWords, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr.1, ?_, fun j hj1 hjk => ?_⟩
    · rw [prefixWeight_compParityVec le_rfl]; exact hr.2.1
    · rw [prefixWeight_compParityVec (le_of_lt hjk)]; exact hr.2.2 j hj1 hjk
  · intro r₁ _ r₂ _ h; exact hbij.1 h
  · intro w hw
    simp only [collatzDropWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hbij.2 w with ⟨r, hr⟩
    dsimp only at hr
    refine ⟨r, ?_, hr⟩
    simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw.1, ?_, fun j hj1 hjk => ?_⟩
    · rw [← prefixWeight_compParityVec le_rfl, hr]; exact hw.2.1
    · rw [← prefixWeight_compParityVec (le_of_lt hjk), hr]; exact hw.2.2 j hj1 hjk

private def collatzPreWords (k o : ℕ) : Finset (Fin (k + 1) → Bool) :=
  Finset.univ.filter fun w =>
    (∀ j ∈ Finset.Icc 1 k, 2 ^ j ≤ 3 ^ prefixWeight w j) ∧ prefixWeight w (k + 1) = o

private theorem card_collatzPreWords (k o : ℕ) :
    (collatzPreWords k o).card =
      (if o = 0 then 0 else (collatzActiveWords k (o - 1)).card) + (collatzActiveWords k o).card := by
  have hsplit : collatzPreWords k o =
      ((collatzActiveWords k o).image (fun w => wordSnoc w false)) ∪
      (if o = 0 then ∅ else (collatzActiveWords k (o - 1)).image (fun w => wordSnoc w true)) := by
    ext u
    simp only [collatzPreWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    set w : Fin k → Bool := (wordSnocEquiv k).symm u |>.1
    set b : Bool := (wordSnocEquiv k).symm u |>.2
    have hu : u = wordSnoc w b := ((wordSnocEquiv k).apply_symm_apply u).symm
    have hpre_eq : ∀ j ∈ Finset.Icc 1 k, prefixWeight u j = prefixWeight w j := fun j hj => by
      rw [hu]; exact prefixWeight_wordSnoc_of_le w b (Finset.mem_Icc.mp hj).2
    have hwt_eq : prefixWeight u (k + 1) = prefixWeight w k + if b = true then 1 else 0 := by
      rw [hu]; exact prefixWeight_wordSnoc_succ w b
    constructor
    · rintro ⟨hact, hwt⟩
      cases hb : b
      · left
        rw [Finset.mem_image]
        refine ⟨w, ?_, by rw [hu, hb]⟩
        simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j hj => by rw [← hpre_eq j hj]; exact hact j hj, ?_⟩
        rw [hb] at hwt_eq; simp at hwt_eq; omega
      · right
        have ho : o ≠ 0 := by rw [hb] at hwt_eq; simp at hwt_eq; omega
        simp only [eq_false ho, ↓reduceIte, Finset.mem_image]
        refine ⟨w, ?_, by rw [hu, hb]⟩
        simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j hj => by rw [← hpre_eq j hj]; exact hact j hj, ?_⟩
        rw [hb] at hwt_eq; simp at hwt_eq; omega
    · intro h
      rcases h with hF | hT
      · rw [Finset.mem_image] at hF
        rcases hF with ⟨w', hw', rfl⟩
        simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [prefixWeight_wordSnoc_of_le w' false (Finset.mem_Icc.mp hj).2]; exact hw'.1 j hj
        · rw [prefixWeight_wordSnoc_succ]; simp [hw'.2]
      · split_ifs at hT with ho
        · simp at hT
        · rw [Finset.mem_image] at hT
          rcases hT with ⟨w', hw', rfl⟩
          simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
          refine ⟨fun j hj => ?_, ?_⟩
          · rw [prefixWeight_wordSnoc_of_le w' true (Finset.mem_Icc.mp hj).2]; exact hw'.1 j hj
          · rw [prefixWeight_wordSnoc_succ]; simp [hw'.2]; omega
  have hdisj : Disjoint
      ((collatzActiveWords k o).image (fun w => wordSnoc w false))
      (if o = 0 then ∅ else (collatzActiveWords k (o - 1)).image (fun w => wordSnoc w true)) := by
    split_ifs
    · exact Finset.disjoint_empty_right _
    · rw [Finset.disjoint_left]
      intro u huF huT
      rw [Finset.mem_image] at huF huT
      rcases huF with ⟨w₁, _, rfl⟩
      rcases huT with ⟨w₂, _, heq⟩
      have hlast := congrFun heq ⟨k, Nat.lt_succ_self k⟩
      simp [wordSnoc] at hlast
  have hinjF : Function.Injective (fun w : Fin k → Bool => wordSnoc w false) := fun w₁ w₂ h => by
    have := (wordSnocEquiv k).injective (show wordSnocEquiv k (w₁, false) = wordSnocEquiv k (w₂, false) from h)
    exact (Prod.mk.inj this).1
  have hinjT : Function.Injective (fun w : Fin k → Bool => wordSnoc w true) := fun w₁ w₂ h => by
    have := (wordSnocEquiv k).injective (show wordSnocEquiv k (w₁, true) = wordSnocEquiv k (w₂, true) from h)
    exact (Prod.mk.inj this).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjF]
  split_ifs with ho
  · simp
  · rw [Finset.card_image_of_injective _ hinjT]; omega

private theorem collatzActiveWords_succ_eq (k o : ℕ) :
    collatzActiveWords (k + 1) o =
      if 3 ^ o < 2 ^ (k + 1) then ∅ else collatzPreWords k o := by
  ext w
  split_ifs with hlt
  · simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨hact, hwt⟩
    have := hact (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hwt] at this; omega
  · simp only [collatzActiveWords, collatzPreWords, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hact, hwt⟩
      exact ⟨fun j hj => hact j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩), hwt⟩
    · rintro ⟨hact, hwt⟩
      refine ⟨fun j hj => ?_, hwt⟩
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjk := (Finset.mem_Icc.mp hj).2
      by_cases heq : j = k + 1
      · subst heq; rw [hwt]; omega
      · exact hact j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)

private theorem card_collatzDropWords_succ (k : ℕ) :
    (collatzDropWords (k + 1)).card =
      ∑ o ∈ Finset.range (k + 2),
        if 3 ^ o < 2 ^ (k + 1) then (collatzPreWords k o).card else 0 := by
  have hunion : collatzDropWords (k + 1) =
      ((Finset.range (k + 2)).filter (fun o => 3 ^ o < 2 ^ (k + 1))).biUnion (collatzPreWords k) := by
    ext w
    simp only [collatzDropWords, collatzPreWords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨_, hlt, hpre⟩
      refine ⟨prefixWeight w (k + 1), ⟨?_, hlt⟩, ⟨fun j hj => ?_, rfl⟩⟩
      · have := prefixWeight_le w (k + 1); omega
      · exact hpre j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)
    · rintro ⟨o, ⟨_, hlt⟩, ⟨hpre, hwt⟩⟩
      refine ⟨by omega, by rw [hwt]; exact hlt, fun j hj1 hjk =>
        hpre j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)⟩
  have hdisj : Set.PairwiseDisjoint
      (((Finset.range (k + 2)).filter (fun o => 3 ^ o < 2 ^ (k + 1)) : Finset ℕ) : Set ℕ)
      (collatzPreWords k) := by
    intro o₁ _ o₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [collatzPreWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact hne (hw1.2.symm.trans hw2.2)
  rw [hunion, Finset.card_biUnion hdisj, Finset.sum_filter]

private theorem sum_collatzActiveWords_eq_tail (K : ℕ) :
    ((∑ o ∈ Finset.range (K + 1), (collatzActiveWords K o).card : ℕ) : ℝ) / (2 : ℝ) ^ K =
      terrasTailDensity K := by
  have hnat : ∀ k : ℕ,
      (∑ o ∈ Finset.range (k + 2), (collatzActiveWords (k + 1) o).card) +
        (collatzDropWords (k + 1)).card =
      2 * ∑ o ∈ Finset.range (k + 1), (collatzActiveWords k o).card := by
    intro k
    have hact_sum : ∑ o ∈ Finset.range (k + 2), (collatzActiveWords (k + 1) o).card =
        ∑ o ∈ Finset.range (k + 2), if 3 ^ o < 2 ^ (k + 1) then 0 else (collatzPreWords k o).card := by
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [collatzActiveWords_succ_eq]; split_ifs <;> simp
    rw [hact_sum, card_collatzDropWords_succ, ← Finset.sum_add_distrib]
    have hpre_sum : ∑ o ∈ Finset.range (k + 2),
          ((if 3 ^ o < 2 ^ (k + 1) then 0 else (collatzPreWords k o).card) +
            if 3 ^ o < 2 ^ (k + 1) then (collatzPreWords k o).card else 0) =
        ∑ o ∈ Finset.range (k + 2), (collatzPreWords k o).card := by
      refine Finset.sum_congr rfl fun o _ => by split_ifs <;> omega
    rw [hpre_sum]
    have hexp : ∑ o ∈ Finset.range (k + 2), (collatzPreWords k o).card =
        (∑ o ∈ Finset.range (k + 2), if o = 0 then 0 else (collatzActiveWords k (o - 1)).card) +
        (∑ o ∈ Finset.range (k + 2), (collatzActiveWords k o).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ => card_collatzPreWords k o
    rw [hexp]
    have h1 : ∑ o ∈ Finset.range (k + 2), (if o = 0 then 0 else (collatzActiveWords k (o - 1)).card) =
        ∑ o ∈ Finset.range (k + 1), (collatzActiveWords k o).card := by
      rw [Finset.sum_range_succ']; simp
    have h2 : (collatzActiveWords k (k + 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have := prefixWeight_le w k; omega
    rw [h1, Finset.sum_range_succ (fun o => (collatzActiveWords k o).card) (k + 1), h2, add_zero]
    omega
  induction K with
  | zero =>
    rw [terrasTailDensity_zero]
    have h0 : (collatzActiveWords 0 0).card = 1 := by
      have : collatzActiveWords 0 0 = {Fin.elim0} := by
        ext w; simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨fun j hj => by simp at hj, prefixWeight_zero _⟩
      rw [this]; simp
    simp [h0]
  | succ K ih =>
    have hcum : terrasCumDensity (K + 1) = terrasCumDensity K + terrasDensity (K + 1) := by
      unfold terrasCumDensity
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    have htail_step : terrasTailDensity (K + 1) = terrasTailDensity K - terrasDensity (K + 1) := by
      unfold terrasTailDensity; rw [hcum]; ring
    have hdens : terrasDensity (K + 1) = ((collatzDropWords (K + 1)).card : ℝ) / (2 : ℝ) ^ (K + 1) := by
      unfold terrasDensity; rw [card_collatzDropWords_eq_terrasStopClasses]
    have hstepR : (((∑ o ∈ Finset.range (K + 2), (collatzActiveWords (K + 1) o).card : ℕ) : ℝ) +
        ((collatzDropWords (K + 1)).card : ℝ)) =
        2 * ((∑ o ∈ Finset.range (K + 1), (collatzActiveWords K o).card : ℕ) : ℝ) := by
      exact_mod_cast hnat K
    rw [htail_step, ← ih, hdens]
    have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [h2ne]
    linarith

/-- One-pass `O(k)` pure-`ℕ` update computing next-step active counts and total dropped count. -/
def nextMod12Counts (p2 : ℕ) : List ℕ → ℕ → ℕ → (List ℕ × ℕ)
  | [], prev, p3 =>
    if p3 < p2 then ([0], prev) else ([prev], 0)
  | c :: rest, prev, p3 =>
    let cur := prev + c
    let res := nextMod12Counts p2 rest c (3 * p3)
    if p3 < p2 then (0 :: res.1, cur + res.2) else (cur :: res.1, res.2)

private theorem nextMod12Counts_spec (p2 : ℕ) (cs : List ℕ) (prev base : ℕ) :
    (nextMod12Counts p2 cs prev (3 ^ base)).1.length = cs.length + 1 ∧
    (∀ i : ℕ, (nextMod12Counts p2 cs prev (3 ^ base)).1.getD i 0 =
      if 3 ^ (base + i) < p2 then 0 else (if i = 0 then prev else cs.getD (i - 1) 0) + cs.getD i 0) ∧
    (nextMod12Counts p2 cs prev (3 ^ base)).2 =
      ∑ i ∈ Finset.range (cs.length + 1),
        if 3 ^ (base + i) < p2 then ((if i = 0 then prev else cs.getD (i - 1) 0) + cs.getD i 0) else 0 := by
  induction cs generalizing prev base with
  | nil =>
    simp only [nextMod12Counts, List.length_nil, add_zero, List.getD_nil]
    refine ⟨by by_cases h : 3 ^ base < p2 <;> simp [h], fun i => ?_,
      by by_cases h : 3 ^ base < p2 <;> simp [h]⟩
    cases i with
    | zero => by_cases h : 3 ^ base < p2 <;> simp [h]
    | succ i => by_cases h : 3 ^ base < p2 <;> simp [h]
  | cons c rest ih =>
    have hpow : 3 * 3 ^ base = 3 ^ (base + 1) := by rw [pow_succ']
    have hih := ih c (base + 1)
    dsimp only [nextMod12Counts]
    rw [hpow]
    refine ⟨by by_cases h : 3 ^ base < p2 <;> simp [h, hih.1], ?_, ?_⟩
    · intro i
      cases i with
      | zero =>
        by_cases h : 3 ^ base < p2 <;> simp [h]
      | succ i =>
        have hi := hih.2.1 i
        have hba : base + 1 + i = base + (i + 1) := by omega
        rw [hba] at hi
        by_cases h0 : 3 ^ base < p2
        · simp only [h0, ↓reduceIte, List.getD_cons_succ, hi]
          cases i <;> simp
        · simp only [h0, ↓reduceIte, List.getD_cons_succ, hi]
          cases i <;> simp
    · rw [List.length_cons, Finset.sum_range_succ']
      simp only [add_zero, ↓reduceIte, List.getD_cons_zero]
      have hsum_eq : ∑ x ∈ Finset.range (rest.length + 1),
            (if 3 ^ (base + (x + 1)) < p2 then
              (if x + 1 = 0 then prev else (c :: rest).getD (x + 1 - 1) 0) + (c :: rest).getD (x + 1) 0
            else 0) =
          (nextMod12Counts p2 rest c (3 ^ (base + 1))).2 := by
        rw [hih.2.2]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hba : base + (x + 1) = base + 1 + x := by omega
        rw [hba]
        cases x <;> simp
      rw [hsum_eq]
      by_cases h0 : 3 ^ base < p2 <;> simp [h0, add_comm]

/-- Strict forcing helper so pure-kernel DP evaluation stays `O(log K)` in WHNF recursion depth. -/
def forceListNat : List ℕ → Bool
  | [] => true
  | x :: xs => (x == 0 || true) && forceListNat xs

/-- Pure-`ℕ` state for the exact `mod 12` stopping-time DP (12 explicit residue buckets). -/
structure Mod12DPSt where
  step : ℕ
  pow2 : ℕ
  counts : List ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ

def Mod12DPSt.getMod (st : Mod12DPSt) : ℕ → ℕ
  | 0 => st.c0
  | 1 => st.c1
  | 2 => st.c2
  | 3 => st.c3
  | 4 => st.c4
  | 5 => st.c5
  | 6 => st.c6
  | 7 => st.c7
  | 8 => st.c8
  | 9 => st.c9
  | 10 => st.c10
  | 11 => st.c11
  | _ => 0

def addAtMod12 (st : Mod12DPSt) (r d : ℕ) : Mod12DPSt :=
  { st with
    c0 := 2 * st.c0 + if r = 0 then d else 0
    c1 := 2 * st.c1 + if r = 1 then d else 0
    c2 := 2 * st.c2 + if r = 2 then d else 0
    c3 := 2 * st.c3 + if r = 3 then d else 0
    c4 := 2 * st.c4 + if r = 4 then d else 0
    c5 := 2 * st.c5 + if r = 5 then d else 0
    c6 := 2 * st.c6 + if r = 6 then d else 0
    c7 := 2 * st.c7 + if r = 7 then d else 0
    c8 := 2 * st.c8 + if r = 8 then d else 0
    c9 := 2 * st.c9 + if r = 9 then d else 0
    c10 := 2 * st.c10 + if r = 10 then d else 0
    c11 := 2 * st.c11 + if r = 11 then d else 0 }

private theorem getMod_addAtMod12 (st : Mod12DPSt) (r d : ℕ) {s : ℕ} (hs : s < 12) :
    (addAtMod12 st r d).getMod s = 2 * st.getMod s + if r = s then d else 0 := by
  interval_cases s <;> rfl

def initMod12DP : Mod12DPSt :=
  { step := 0, pow2 := 1, counts := [1],
    c0 := 0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0,
    c6 := 0, c7 := 0, c8 := 0, c9 := 0, c10 := 0, c11 := 0 }

def stepMod12DPClean (st : Mod12DPSt) : Mod12DPSt :=
  let p2 := 2 * st.pow2
  let res := nextMod12Counts p2 st.counts 0 1
  let st' := addAtMod12 st ((st.step + 1) % 12) res.2
  Mod12DPSt.mk (st.step + 1) p2 res.1 st'.c0 st'.c1 st'.c2 st'.c3 st'.c4 st'.c5
    st'.c6 st'.c7 st'.c8 st'.c9 st'.c10 st'.c11

def stepMod12DP (st : Mod12DPSt) : Mod12DPSt :=
  match stepMod12DPClean st with
  | .mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
    if forceListNat cs && (s == 0 || true) && (p2 == 0 || true) &&
        (c0 == 0 || true) && (c1 == 0 || true) && (c2 == 0 || true) && (c3 == 0 || true) &&
        (c4 == 0 || true) && (c5 == 0 || true) && (c6 == 0 || true) && (c7 == 0 || true) &&
        (c8 == 0 || true) && (c9 == 0 || true) && (c10 == 0 || true) && (c11 == 0 || true) then
      .mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    else
      .mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11

private theorem stepMod12DP_eq_clean (st : Mod12DPSt) :
    stepMod12DP st = stepMod12DPClean st := by
  unfold stepMod12DP
  cases stepMod12DPClean st with
  | mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
    dsimp only; split_ifs <;> rfl

def runMod12Pow : ℕ → Mod12DPSt → Mod12DPSt
  | 0, st => stepMod12DP st
  | n + 1, st =>
    match runMod12Pow n st with
    | .mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      runMod12Pow n (.mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11)

/-- Certified DP state invariant (defined as a `structure` so projections never unfold `runMod12Pow`). -/
structure Mod12DPInv (st : Mod12DPSt) : Prop where
  pow2_eq : st.pow2 = 2 ^ st.step
  len_eq : st.counts.length = st.step + 1
  counts_eq : ∀ o : ℕ, st.counts.getD o 0 = (collatzActiveWords st.step o).card
  mod12_eq : ∀ r : ℕ, r < 12 →
    (st.getMod r : ℝ) / (2 : ℝ) ^ st.step = terrasModDensityTrunc 12 r st.step

private theorem mod12DPInv_init : Mod12DPInv initMod12DP where
  pow2_eq := rfl
  len_eq := rfl
  counts_eq := fun o => by
    cases o with
    | zero =>
      have h0 : (collatzActiveWords 0 0).card = 1 := by
        have : collatzActiveWords 0 0 = {Fin.elim0} := by
          ext w; simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro _; funext i; exact Fin.elim0 i
          · rintro rfl; exact ⟨fun j hj => by simp at hj, prefixWeight_zero _⟩
        rw [this]; simp
      simp [initMod12DP, h0]
    | succ o =>
      have h0 : (collatzActiveWords 0 (o + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [collatzActiveWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have := prefixWeight_le w 0; omega
      simp [initMod12DP, h0]
  mod12_eq := fun r hr => by
    have h0 : initMod12DP.getMod r = 0 := by interval_cases r <;> rfl
    change (initMod12DP.getMod r : ℝ) / (2 : ℝ) ^ 0 = terrasModDensityTrunc 12 r 0
    rw [h0, terrasModDensityTrunc_zero]; simp

private theorem mod12DPInv_stepClean {st : Mod12DPSt} (h : Mod12DPInv st) :
    Mod12DPInv (stepMod12DPClean st) := by
  have hspec := nextMod12Counts_spec (2 * st.pow2) st.counts 0 0
  simp only [pow_zero, zero_add] at hspec
  have hp2 : 2 * st.pow2 = 2 ^ (st.step + 1) := by rw [h.pow2_eq, pow_succ']
  have hpre_cnt : ∀ o : ℕ, (if o = 0 then 0 else st.counts.getD (o - 1) 0) + st.counts.getD o 0 =
      (collatzPreWords st.step o).card := by
    intro o
    rw [card_collatzPreWords, h.counts_eq o]
    cases o with
    | zero => simp
    | succ o => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h.counts_eq o]
  have hdr : (nextMod12Counts (2 * st.pow2) st.counts 0 1).2 =
      (collatzDropWords (st.step + 1)).card := by
    rw [hspec.2.2, h.len_eq, card_collatzDropWords_succ]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hp2, hpre_cnt o]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hp2
  · dsimp only [stepMod12DPClean]; rw [hspec.1, h.len_eq]
  · intro o
    dsimp only [stepMod12DPClean]
    rw [hspec.2.1 o, hp2, collatzActiveWords_succ_eq]
    by_cases hlt : 3 ^ o < 2 ^ (st.step + 1)
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, hpre_cnt o]
  · intro r hr
    dsimp only [stepMod12DPClean]
    have hget : (Mod12DPSt.mk (st.step + 1) (2 * st.pow2)
          (nextMod12Counts (2 * st.pow2) st.counts 0 1).1
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c0
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c1
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c2
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c3
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c4
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c5
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c6
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c7
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c8
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c9
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c10
          (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).c11).getMod r =
        (addAtMod12 st ((st.step + 1) % 12) (nextMod12Counts (2 * st.pow2) st.counts 0 1).2).getMod r := by
      interval_cases r <;> rfl
    rw [hget, getMod_addAtMod12 _ _ _ hr, hdr, terrasModDensityTrunc_succ]
    rw [← h.mod12_eq r hr]
    have hdens : terrasDensity (st.step + 1) =
        ((collatzDropWords (st.step + 1)).card : ℝ) / (2 : ℝ) ^ (st.step + 1) := by
      unfold terrasDensity; rw [card_collatzDropWords_eq_terrasStopClasses]
    rw [hdens, pow_succ]
    have h2ne : (2 : ℝ) ^ st.step ≠ 0 := by positivity
    split_ifs
    · push_cast; field_simp [h2ne]
    · push_cast; field_simp [h2ne]; ring

private theorem mod12DPInv_runPow (n : ℕ) :
    ∀ st : Mod12DPSt, Mod12DPInv st → Mod12DPInv (runMod12Pow n st) := by
  induction n with
  | zero => intro st h; dsimp only [runMod12Pow]; rw [stepMod12DP_eq_clean]; exact mod12DPInv_stepClean h
  | succ n ih =>
    intro st h
    dsimp only [runMod12Pow]
    cases h1 : runMod12Pow n st with
    | mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      dsimp only
      exact ih _ (h1 ▸ ih st h)

private theorem step_runMod12Pow (n : ℕ) :
    ∀ st : Mod12DPSt, (runMod12Pow n st).step = st.step + 2 ^ n := by
  induction n with
  | zero => intro st; dsimp only [runMod12Pow]; rw [stepMod12DP_eq_clean]; rfl
  | succ n ih =>
    intro st
    dsimp only [runMod12Pow]
    cases h1 : runMod12Pow n st with
    | mk s p2 cs c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 =>
      dsimp only
      have hs := ih st
      rw [h1] at hs
      rw [ih, hs, pow_succ]; omega

/-- Depth-`64` (`2^6`) certified `mod 12` DP state. -/
def stMod12_64 : Mod12DPSt := runMod12Pow 6 initMod12DP

private theorem stMod12_64_inv : Mod12DPInv stMod12_64 := by
  unfold stMod12_64
  exact mod12DPInv_runPow 6 initMod12DP mod12DPInv_init

private theorem stMod12_64_step : stMod12_64.step = 64 := by
  unfold stMod12_64
  rw [step_runMod12Pow]; rfl

private theorem stMod12_64_pow2 : stMod12_64.pow2 = 2 ^ 64 := by
  have := stMod12_64_inv.pow2_eq
  rwa [stMod12_64_step] at this

private theorem stMod12_64_tail_eq :
    (foldAddNat stMod12_64.counts : ℝ) / (2 : ℝ) ^ (64 : ℕ) = terrasTailDensity 64 := by
  have hinv := stMod12_64_inv
  have hst := stMod12_64_step
  rw [foldAddNat_eq_sum_getD, hinv.len_eq, hst]
  have hsum : ∑ i ∈ Finset.range (64 + 1), stMod12_64.counts.getD i 0 =
      ∑ o ∈ Finset.range (64 + 1), (collatzActiveWords 64 o).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hinv.counts_eq i
    rwa [hst] at this
  rw [hsum]
  exact sum_collatzActiveWords_eq_tail 64

private theorem terrasModDensityTrunc_dvd12 {m r : ℕ} (hm : m ∣ 12) (_hr : r < m) (K : ℕ) :
    terrasModDensityTrunc m r K =
      ∑ s ∈ (Finset.range 12).filter (fun s => s % m = r), terrasModDensityTrunc 12 s K := by
  unfold terrasModDensityTrunc
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkm⟩
      refine ⟨k % 12, ⟨Nat.mod_lt k (by decide), ?_⟩, hk, rfl⟩
      rw [Nat.mod_mod_of_dvd k hm, hkm]
    · rintro ⟨s, ⟨_, hsm⟩, hk, hks⟩
      exact ⟨hk, by rw [← Nat.mod_mod_of_dvd k hm, hks, hsm]⟩
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    exact hne (hk1.2.symm.trans hk2.2)

private theorem bracket_from_nat {P trunc tail : ℝ} {cnt tailCnt lo hi D : ℕ}
    (hlo_s : trunc ≤ P) (hhi_s : P ≤ trunc + tail)
    (htrunc : (cnt : ℝ) / (2 : ℝ) ^ (64 : ℕ) = trunc)
    (htail : (tailCnt : ℝ) / (2 : ℝ) ^ (64 : ℕ) = tail)
    (hD : 0 < D)
    (h1 : lo * 2 ^ 64 < D * cnt)
    (h2 : D * (cnt + tailCnt) < hi * 2 ^ 64) :
    (lo : ℝ) / (D : ℝ) < P ∧ P < (hi : ℝ) / (D : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (64 : ℕ) := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have h1R : (lo : ℝ) * (2 : ℝ) ^ (64 : ℕ) < (D : ℝ) * (cnt : ℝ) := by exact_mod_cast h1
  have h2R : (D : ℝ) * ((cnt : ℝ) + (tailCnt : ℝ)) < (hi : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
    exact_mod_cast h2
  have hlo : (lo : ℝ) / (D : ℝ) < trunc := by
    rw [← htrunc, div_lt_div_iff₀ hDpos h2pos]; linarith
  have hhi : trunc + tail < (hi : ℝ) / (D : ℝ) := by
    rw [← htrunc, ← htail, ← add_div, div_lt_div_iff₀ h2pos hDpos]; linarith
  exact ⟨lt_of_lt_of_le hlo hlo_s, lt_of_le_of_lt hhi_s hhi⟩

private theorem stMod12_64_mod12 (r : ℕ) (hr : r < 12) :
    (stMod12_64.getMod r : ℝ) / (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 12 r 64 := by
  have := stMod12_64_inv.mod12_eq r hr
  rwa [stMod12_64_step] at this

/-- Single-pass boolean verifier checking all 26 `mod 3/4/6` rational inequalities on `stMod12_64`. -/
def checkMod12Bounds (st : Mod12DPSt) : Bool :=
  let t := foldAddNat st.counts
  let p := st.pow2
  let m3_0 := st.c0 + st.c3 + st.c6 + st.c9
  let m3_1 := st.c1 + st.c4 + st.c7 + st.c10
  let m3_2 := st.c2 + st.c5 + st.c8 + st.c11
  let m4_0 := st.c0 + st.c4 + st.c8
  let m4_1 := st.c1 + st.c5 + st.c9
  let m4_2 := st.c2 + st.c6 + st.c10
  let m4_3 := st.c3 + st.c7 + st.c11
  let m6_0 := st.c0 + st.c6
  let m6_1 := st.c1 + st.c7
  let m6_2 := st.c2 + st.c8
  let m6_3 := st.c3 + st.c9
  let m6_4 := st.c4 + st.c10
  let m6_5 := st.c5 + st.c11
  decide (619 * p < 1000 * m3_1) && decide (1000 * (m3_1 + t) < 622 * p) &&
  decide (350 * p < 1000 * m3_2) && decide (1000 * (m3_2 + t) < 353 * p) &&
  decide (27 * p < 1000 * m3_0) && decide (1000 * (m3_0 + t) < 30 * p) &&
  decide (579 * p < 1000 * m4_1) && decide (1000 * (m4_1 + t) < 581 * p) &&
  decide (269 * p < 1000 * m4_2) && decide (1000 * (m4_2 + t) < 272 * p) &&
  decide (112 * p < 1000 * m4_0) && decide (1000 * (m4_0 + t) < 115 * p) &&
  decide (36 * p < 1000 * m4_3) && decide (1000 * (m4_3 + t) < 39 * p) &&
  decide (536 * p < 1000 * m6_1) && decide (1000 * (m6_1 + t) < 538 * p) &&
  decide (283 * p < 1000 * m6_2) && decide (1000 * (m6_2 + t) < 285 * p) &&
  decide (83 * p < 1000 * m6_4) && decide (1000 * (m6_4 + t) < 86 * p) &&
  decide (67 * p < 1000 * m6_5) && decide (1000 * (m6_5 + t) < 69 * p) &&
  decide (15 * p < 1000 * m6_0) && decide (1000 * (m6_0 + t) < 17 * p) &&
  decide (120 * p < 10000 * m6_3) && decide (10000 * (m6_3 + t) < 145 * p)

private theorem stMod12_64_check_true : checkMod12Bounds stMod12_64 = true := by decide

/-- **Certified Exact `mod 3` Stopping-Time Biases (`< 0.003` Brackets & Strict Order `[1, 2, 0]`)**:
- `619 / 1000 < P(σ_c ≡ 1 mod 3) < 622 / 1000`,
- `350 / 1000 < P(σ_c ≡ 2 mod 3) < 353 / 1000`,
- `27 / 1000 < P(σ_c ≡ 0 mod 3) < 30 / 1000`,
- `P(σ_c ≡ 0 mod 3) < P(σ_c ≡ 2 mod 3) < P(σ_c ≡ 1 mod 3)`. -/
theorem terrasModProb_mod3_certified :
    ((619 / 1000 : ℝ) < terrasModProb 3 1 ∧ terrasModProb 3 1 < 622 / 1000) ∧
    ((350 / 1000 : ℝ) < terrasModProb 3 2 ∧ terrasModProb 3 2 < 353 / 1000) ∧
    ((27 / 1000 : ℝ) < terrasModProb 3 0 ∧ terrasModProb 3 0 < 30 / 1000) ∧
    (terrasModProb 3 0 < terrasModProb 3 2 ∧ terrasModProb 3 2 < terrasModProb 3 1) := by
  have hc := stMod12_64_check_true
  simp only [checkMod12Bounds, Bool.and_eq_true, decide_eq_true_eq, stMod12_64_pow2] at hc
  have h0_eq : ((stMod12_64.c0 + stMod12_64.c3 + stMod12_64.c6 + stMod12_64.c9 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 3 0 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 3 = 0) = {0, 3, 6, 9} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 0 (by decide), ← stMod12_64_mod12 3 (by decide),
      ← stMod12_64_mod12 6 (by decide), ← stMod12_64_mod12 9 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h1_eq : ((stMod12_64.c1 + stMod12_64.c4 + stMod12_64.c7 + stMod12_64.c10 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 3 1 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 3 = 1) = {1, 4, 7, 10} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 1 (by decide), ← stMod12_64_mod12 4 (by decide),
      ← stMod12_64_mod12 7 (by decide), ← stMod12_64_mod12 10 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h2_eq : ((stMod12_64.c2 + stMod12_64.c5 + stMod12_64.c8 + stMod12_64.c11 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 3 2 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 3 = 2) = {2, 5, 8, 11} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 2 (by decide), ← stMod12_64_mod12 5 (by decide),
      ← stMod12_64_mod12 8 (by decide), ← stMod12_64_mod12 11 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have b1 : (619 / 1000 : ℝ) < terrasModProb 3 1 ∧ terrasModProb 3 1 < 622 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 3 1 64).1 (terrasModProb_sandwich 3 1 64).2
      h1_eq stMod12_64_tail_eq (D := 1000) (lo := 619) (hi := 622) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b2 : (350 / 1000 : ℝ) < terrasModProb 3 2 ∧ terrasModProb 3 2 < 353 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 3 2 64).1 (terrasModProb_sandwich 3 2 64).2
      h2_eq stMod12_64_tail_eq (D := 1000) (lo := 350) (hi := 353) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b0 : (27 / 1000 : ℝ) < terrasModProb 3 0 ∧ terrasModProb 3 0 < 30 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 3 0 64).1 (terrasModProb_sandwich 3 0 64).2
      h0_eq stMod12_64_tail_eq (D := 1000) (lo := 27) (hi := 30) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨b1, b2, b0, ⟨by linarith, by linarith⟩⟩

/-- **Certified Exact `mod 4` Stopping-Time Biases (`< 0.003` Brackets & Strict Order `[1, 2, 0, 3]`)**:
- `579 / 1000 < P(σ_c ≡ 1 mod 4) < 581 / 1000`,
- `269 / 1000 < P(σ_c ≡ 2 mod 4) < 272 / 1000`,
- `112 / 1000 < P(σ_c ≡ 0 mod 4) < 115 / 1000`,
- `36 / 1000 < P(σ_c ≡ 3 mod 4) < 39 / 1000`,
- `P(σ_c ≡ 3 mod 4) < P(σ_c ≡ 0 mod 4) < P(σ_c ≡ 2 mod 4) < P(σ_c ≡ 1 mod 4)`. -/
theorem terrasModProb_mod4_certified :
    ((579 / 1000 : ℝ) < terrasModProb 4 1 ∧ terrasModProb 4 1 < 581 / 1000) ∧
    ((269 / 1000 : ℝ) < terrasModProb 4 2 ∧ terrasModProb 4 2 < 272 / 1000) ∧
    ((112 / 1000 : ℝ) < terrasModProb 4 0 ∧ terrasModProb 4 0 < 115 / 1000) ∧
    ((36 / 1000 : ℝ) < terrasModProb 4 3 ∧ terrasModProb 4 3 < 39 / 1000) ∧
    (terrasModProb 4 3 < terrasModProb 4 0 ∧ terrasModProb 4 0 < terrasModProb 4 2 ∧
      terrasModProb 4 2 < terrasModProb 4 1) := by
  have hc := stMod12_64_check_true
  simp only [checkMod12Bounds, Bool.and_eq_true, decide_eq_true_eq, stMod12_64_pow2] at hc
  have h0_eq : ((stMod12_64.c0 + stMod12_64.c4 + stMod12_64.c8 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 4 0 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 4 = 0) = {0, 4, 8} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 0 (by decide), ← stMod12_64_mod12 4 (by decide),
      ← stMod12_64_mod12 8 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h1_eq : ((stMod12_64.c1 + stMod12_64.c5 + stMod12_64.c9 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 4 1 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 4 = 1) = {1, 5, 9} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 1 (by decide), ← stMod12_64_mod12 5 (by decide),
      ← stMod12_64_mod12 9 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h2_eq : ((stMod12_64.c2 + stMod12_64.c6 + stMod12_64.c10 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 4 2 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 4 = 2) = {2, 6, 10} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 2 (by decide), ← stMod12_64_mod12 6 (by decide),
      ← stMod12_64_mod12 10 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h3_eq : ((stMod12_64.c3 + stMod12_64.c7 + stMod12_64.c11 : ℕ) : ℝ) /
      (2 : ℝ) ^ (64 : ℕ) = terrasModDensityTrunc 4 3 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 4 = 3) = {3, 7, 11} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [← stMod12_64_mod12 3 (by decide), ← stMod12_64_mod12 7 (by decide),
      ← stMod12_64_mod12 11 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have b1 : (579 / 1000 : ℝ) < terrasModProb 4 1 ∧ terrasModProb 4 1 < 581 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 4 1 64).1 (terrasModProb_sandwich 4 1 64).2
      h1_eq stMod12_64_tail_eq (D := 1000) (lo := 579) (hi := 581) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b2 : (269 / 1000 : ℝ) < terrasModProb 4 2 ∧ terrasModProb 4 2 < 272 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 4 2 64).1 (terrasModProb_sandwich 4 2 64).2
      h2_eq stMod12_64_tail_eq (D := 1000) (lo := 269) (hi := 272) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b0 : (112 / 1000 : ℝ) < terrasModProb 4 0 ∧ terrasModProb 4 0 < 115 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 4 0 64).1 (terrasModProb_sandwich 4 0 64).2
      h0_eq stMod12_64_tail_eq (D := 1000) (lo := 112) (hi := 115) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b3 : (36 / 1000 : ℝ) < terrasModProb 4 3 ∧ terrasModProb 4 3 < 39 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 4 3 64).1 (terrasModProb_sandwich 4 3 64).2
      h3_eq stMod12_64_tail_eq (D := 1000) (lo := 36) (hi := 39) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨b1, b2, b0, b3, ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Certified Exact `mod 6` Stopping-Time Biases (`< 0.003` Brackets & Full 6-Way Strict Order `[1, 2, 4, 5, 0, 3]`)**:
- `536 / 1000 < P(σ_c ≡ 1 mod 6) < 538 / 1000`,
- `283 / 1000 < P(σ_c ≡ 2 mod 6) < 285 / 1000`,
- `83 / 1000 < P(σ_c ≡ 4 mod 6) < 86 / 1000`,
- `67 / 1000 < P(σ_c ≡ 5 mod 6) < 69 / 1000`,
- `15 / 1000 < P(σ_c ≡ 0 mod 6) < 17 / 1000`,
- `12 / 1000 < P(σ_c ≡ 3 mod 6) < 145 / 10000`,
- Complete strict order:
  `P(σ_c ≡ 3 mod 6) < P(σ_c ≡ 0 mod 6) < P(σ_c ≡ 5 mod 6) < P(σ_c ≡ 4 mod 6) < P(σ_c ≡ 2 mod 6) < P(σ_c ≡ 1 mod 6)`. -/
theorem terrasModProb_mod6_certified :
    ((536 / 1000 : ℝ) < terrasModProb 6 1 ∧ terrasModProb 6 1 < 538 / 1000) ∧
    ((283 / 1000 : ℝ) < terrasModProb 6 2 ∧ terrasModProb 6 2 < 285 / 1000) ∧
    ((83 / 1000 : ℝ) < terrasModProb 6 4 ∧ terrasModProb 6 4 < 86 / 1000) ∧
    ((67 / 1000 : ℝ) < terrasModProb 6 5 ∧ terrasModProb 6 5 < 69 / 1000) ∧
    ((15 / 1000 : ℝ) < terrasModProb 6 0 ∧ terrasModProb 6 0 < 17 / 1000) ∧
    ((12 / 1000 : ℝ) < terrasModProb 6 3 ∧ terrasModProb 6 3 < 145 / 10000) ∧
    (terrasModProb 6 3 < terrasModProb 6 0 ∧ terrasModProb 6 0 < terrasModProb 6 5 ∧
      terrasModProb 6 5 < terrasModProb 6 4 ∧ terrasModProb 6 4 < terrasModProb 6 2 ∧
      terrasModProb 6 2 < terrasModProb 6 1) := by
  have hc := stMod12_64_check_true
  simp only [checkMod12Bounds, Bool.and_eq_true, decide_eq_true_eq, stMod12_64_pow2] at hc
  have h0_eq : ((stMod12_64.c0 + stMod12_64.c6 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 0 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 0) = {0, 6} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, not_false_eq_true]
    rw [← stMod12_64_mod12 0 (by decide), ← stMod12_64_mod12 6 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h1_eq : ((stMod12_64.c1 + stMod12_64.c7 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 1 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 1) = {1, 7} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [← stMod12_64_mod12 1 (by decide), ← stMod12_64_mod12 7 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h2_eq : ((stMod12_64.c2 + stMod12_64.c8 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 2 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 2) = {2, 8} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [← stMod12_64_mod12 2 (by decide), ← stMod12_64_mod12 8 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h3_eq : ((stMod12_64.c3 + stMod12_64.c9 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 3 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 3) = {3, 9} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [← stMod12_64_mod12 3 (by decide), ← stMod12_64_mod12 9 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h4_eq : ((stMod12_64.c4 + stMod12_64.c10 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 4 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 4) = {4, 10} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [← stMod12_64_mod12 4 (by decide), ← stMod12_64_mod12 10 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have h5_eq : ((stMod12_64.c5 + stMod12_64.c11 : ℕ) : ℝ) / (2 : ℝ) ^ (64 : ℕ) =
      terrasModDensityTrunc 6 5 64 := by
    rw [terrasModDensityTrunc_dvd12 (by decide) (by decide)]
    have hfilt : (Finset.range 12).filter (fun s => s % 6 = 5) = {5, 11} := by decide
    rw [hfilt]; simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [← stMod12_64_mod12 5 (by decide), ← stMod12_64_mod12 11 (by decide)]
    simp only [Mod12DPSt.getMod]; push_cast; ring
  have b1 : (536 / 1000 : ℝ) < terrasModProb 6 1 ∧ terrasModProb 6 1 < 538 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 6 1 64).1 (terrasModProb_sandwich 6 1 64).2
      h1_eq stMod12_64_tail_eq (D := 1000) (lo := 536) (hi := 538) (by decide)
      hc.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.2
  have b2 : (283 / 1000 : ℝ) < terrasModProb 6 2 ∧ terrasModProb 6 2 < 285 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 6 2 64).1 (terrasModProb_sandwich 6 2 64).2
      h2_eq stMod12_64_tail_eq (D := 1000) (lo := 283) (hi := 285) (by decide)
      hc.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.2
  have b4 : (83 / 1000 : ℝ) < terrasModProb 6 4 ∧ terrasModProb 6 4 < 86 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 6 4 64).1 (terrasModProb_sandwich 6 4 64).2
      h4_eq stMod12_64_tail_eq (D := 1000) (lo := 83) (hi := 86) (by decide)
      hc.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.2
  have b5 : (67 / 1000 : ℝ) < terrasModProb 6 5 ∧ terrasModProb 6 5 < 69 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 6 5 64).1 (terrasModProb_sandwich 6 5 64).2
      h5_eq stMod12_64_tail_eq (D := 1000) (lo := 67) (hi := 69) (by decide)
      hc.1.1.1.1.1.2 hc.1.1.1.1.2
  have b0 : (15 / 1000 : ℝ) < terrasModProb 6 0 ∧ terrasModProb 6 0 < 17 / 1000 := by
    simpa using bracket_from_nat (terrasModProb_sandwich 6 0 64).1 (terrasModProb_sandwich 6 0 64).2
      h0_eq stMod12_64_tail_eq (D := 1000) (lo := 15) (hi := 17) (by decide)
      hc.1.1.1.2 hc.1.1.2
  have b3 : (12 / 1000 : ℝ) < terrasModProb 6 3 ∧ terrasModProb 6 3 < 145 / 10000 := by
    have h3 := bracket_from_nat (terrasModProb_sandwich 6 3 64).1 (terrasModProb_sandwich 6 3 64).2
      h3_eq stMod12_64_tail_eq (D := 10000) (lo := 120) (hi := 145) (by decide)
      hc.1.2 hc.2
    exact ⟨by linarith only [h3.1], by linarith only [h3.2]⟩
  exact ⟨b1, b2, b4, b5, b0, b3,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ### Part 4b: Exact `3 · Φ(n) mod 2^k` Bijection Uniformity (`[CN3]`) -/

/-- Exact residue `(3 * Φ(n)) mod 2^k` in `{0, …, 2^k - 1}`. -/
noncomputable def threePhiMod (k n : ℕ) : ℕ :=
  (3 * phiNat (n : ℤ_[2]) k) % 2 ^ k

theorem threePhiMod_add_pow_two (k n q : ℕ) :
    threePhiMod k (n + 2 ^ k * q) = threePhiMod k n := by
  unfold threePhiMod
  have hdvd : (2 : ℤ_[2]) ^ k ∣ (((n + 2 ^ k * q : ℕ) : ℤ_[2]) - (n : ℤ_[2])) := by
    refine ⟨(q : ℤ_[2]), ?_⟩; push_cast; ring
  have hPhi := (Phi_dvd_iff k ((n + 2 ^ k * q : ℕ) : ℤ_[2]) (n : ℤ_[2])).mpr hdvd
  rw [two_pow_dvd_iff_toZModPow, toZModPow_Phi, toZModPow_Phi] at hPhi
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ k)).mp hPhi
  rw [Nat.mod_eq_of_lt (phiNat_lt _ k), Nat.mod_eq_of_lt (phiNat_lt _ k)] at hmod
  rw [hmod]

theorem threePhiMod_mod (k n : ℕ) :
    threePhiMod k (n % 2 ^ k) = threePhiMod k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (threePhiMod_add_pow_two k (n % 2 ^ k) (n / 2 ^ k)).symm

/-- **Exact `3 · Φ(n) mod 2^k` Bijection & Block Uniformity Theorem (`[CN3]`)**:
For EVERY `k : ℕ`:
1. `r ↦ (3 * Φ(r)) mod 2^k` is a BIJECTION `Fin (2^k) → Fin (2^k)`.
2. On EVERY aligned `2^k`-block `[M * 2^k, (M + 1) * 2^k)` (`M : ℕ`), EVERY residue `r < 2^k`
   occurs **EXACTLY ONCE**.
3. On EVERY `Finset.range (Q * 2^k)` and `Finset.Icc 1 (Q * 2^k)` (`Q : ℕ`), EVERY residue `r < 2^k`
   occurs **EXACTLY `Q` TIMES**! -/
theorem three_mul_phi_mod_two_pow_uniform (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) =>
      (⟨threePhiMod k r.1, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) ∧
    (∀ (M r : ℕ), r < 2 ^ k →
      ((Finset.Ico (M * 2 ^ k) ((M + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = 1) ∧
    (∀ (Q r : ℕ), r < 2 ^ k →
      ((Finset.range (Q * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = Q ∧
      ((Finset.Icc 1 (Q * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = Q) := by
  have hbij : Function.Bijective (fun r : Fin (2 ^ k) =>
      (⟨threePhiMod k r.1, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro r₁ r₂ heq
    have hval : threePhiMod k r₁.1 = threePhiMod k r₂.1 := congrArg Fin.val heq
    have hZ : ((3 * phiNat (r₁.1 : ℤ_[2]) k : ℕ) : ZMod (2 ^ k)) =
        ((3 * phiNat (r₂.1 : ℤ_[2]) k : ℕ) : ZMod (2 ^ k)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ k)).mpr hval
    have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
    have hu3 : IsUnit ((3 : ℕ) : ZMod (2 ^ k)) := (ZMod.isUnit_iff_coprime 3 (2 ^ k)).mpr hcop
    rw [Nat.cast_mul, Nat.cast_mul] at hZ
    have hphiZ : (phiNat (r₁.1 : ℤ_[2]) k : ZMod (2 ^ k)) = (phiNat (r₂.1 : ℤ_[2]) k : ZMod (2 ^ k)) :=
      hu3.mul_left_cancel hZ
    rw [← toZModPow_Phi, ← toZModPow_Phi, ← two_pow_dvd_iff_toZModPow, Phi_dvd_iff,
      two_pow_dvd_iff_toZModPow, map_natCast, map_natCast] at hphiZ
    have hmod := (ZMod.natCast_eq_natCast_iff' r₁.1 r₂.1 (2 ^ k)).mp hphiZ
    rw [Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
    exact Fin.ext hmod
  have hblock : ∀ (M r : ℕ), r < 2 ^ k →
      ((Finset.Ico (M * 2 ^ k) ((M + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = 1 := by
    intro M r hr
    rcases hbij.2 ⟨r, hr⟩ with ⟨u, hu⟩
    have hu_val : threePhiMod k u.1 = r := congrArg Fin.val hu
    have heq : (Finset.Ico (M * 2 ^ k) ((M + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r) =
        {M * 2 ^ k + u.1} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        set d : ℕ := n - M * 2 ^ k
        have hd_lt : d < 2 ^ k := by rw [add_mul, one_mul] at hhi; omega
        have hn_eq : n = d + 2 ^ k * M := by rw [mul_comm (2 ^ k) M]; omega
        have hd_mod : threePhiMod k d = r := by
          rw [hn_eq, threePhiMod_add_pow_two] at hmod; exact hmod
        have hfin : (⟨d, hd_lt⟩ : Fin (2 ^ k)) = u :=
          hbij.1 (Fin.ext (hd_mod.trans hu_val.symm))
        have hdu : d = u.1 := congrArg Fin.val hfin
        omega
      · rintro rfl
        refine ⟨⟨by omega, by rw [add_mul, one_mul]; have := u.2; omega⟩, ?_⟩
        rw [add_comm, mul_comm M (2 ^ k), threePhiMod_add_pow_two, hu_val]
    rw [heq, Finset.card_singleton]
  have hrange : ∀ (Q r : ℕ), r < 2 ^ k →
      ((Finset.range (Q * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = Q := by
    intro Q r hr
    induction Q with
    | zero => simp
    | succ Q ih =>
      have hpart : Finset.range ((Q + 1) * 2 ^ k) =
          Finset.range (Q * 2 ^ k) ∪ Finset.Ico (Q * 2 ^ k) ((Q + 1) * 2 ^ k) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        rw [add_mul, one_mul]; omega
      have hdisj : Disjoint
          ((Finset.range (Q * 2 ^ k)).filter (fun n => threePhiMod k n = r))
          ((Finset.Ico (Q * 2 ^ k) ((Q + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
        omega
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblock Q r hr]
  refine ⟨hbij, hblock, fun Q r hr => ⟨hrange Q r hr, ?_⟩⟩
  cases Q with
  | zero => simp
  | succ Q =>
    have hpos : 0 < (Q + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos Q) (Nat.two_pow_pos k)
    have hswap : (Finset.Icc 1 ((Q + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r) =
        ((Finset.range ((Q + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r) |>.erase 0) ∪
        (if threePhiMod k ((Q + 1) * 2 ^ k) = r then {(Q + 1) * 2 ^ k} else ∅) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_erase,
        Finset.mem_range]
      split_ifs with htop
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, hle⟩, hmod⟩
          by_cases heq : n = (Q + 1) * 2 ^ k
          · right; exact heq
          · left; exact ⟨by omega, by omega, hmod⟩
        · rintro (⟨h0, hlt, hmod⟩ | rfl)
          · exact ⟨⟨by omega, by omega⟩, hmod⟩
          · exact ⟨⟨by omega, le_rfl⟩, htop⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨h1, hle⟩, hmod⟩
          have hne : n ≠ (Q + 1) * 2 ^ k := fun h => htop (h ▸ hmod)
          exact ⟨by omega, by omega, hmod⟩
        · rintro ⟨h0, hlt, hmod⟩
          exact ⟨⟨by omega, by omega⟩, hmod⟩
    have htop_eq : threePhiMod k ((Q + 1) * 2 ^ k) = threePhiMod k 0 := by
      have : (Q + 1) * 2 ^ k = 0 + 2 ^ k * (Q + 1) := by ring
      rw [this, threePhiMod_add_pow_two]
    rw [hswap, htop_eq]
    have h0mem : 0 ∈ (Finset.range ((Q + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r) ↔
        threePhiMod k 0 = r := by
      simp [hpos]
    by_cases h0r : threePhiMod k 0 = r
    · simp only [eq_true h0r, ↓reduceIte]
      have hdisj : Disjoint
          (((Finset.range ((Q + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r)).erase 0)
          {(Q + 1) * 2 ^ k} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, not_and]
        intro _ hlt; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_erase_of_mem (h0mem.mpr h0r), hrange (Q + 1) r hr]
      omega
    · simp only [eq_false h0r, ↓reduceIte, Finset.union_empty,
        Finset.erase_eq_of_notMem (mt h0mem.mp h0r)]
      exact hrange (Q + 1) r hr

/-! ### Part 4c: Exact `7x + 1` Survival Probability Bracket `29/100 < p_∞(7) < 31/100` (`[CM4]`) -/

/-- Words of length `K` surviving the `7x + 1` coefficient barrier `2^j ≤ 7^(o_j)` for all `1 ≤ j ≤ K`. -/
def surv7Words (K : ℕ) : Finset (Fin K → Bool) :=
  Finset.univ.filter fun w => ∀ j ∈ Finset.Icc 1 K, 2 ^ j ≤ 7 ^ prefixWeight w j

/-- Words of length `K` surviving the `7x + 1` barrier with exact final weight `o`. -/
def surv7ActiveWords (K o : ℕ) : Finset (Fin K → Bool) :=
  (surv7Words K).filter fun w => prefixWeight w K = o

/-- Level-`K` survival probability `|surv7Words K| / 2^K` for the `7x + 1` process. -/
noncomputable def surv7ProbTrunc (K : ℕ) : ℝ :=
  ((surv7Words K).card : ℝ) / (2 : ℝ) ^ K

/-- Exact asymptotic `7x + 1` survival probability `p_∞(7) := inf_K surv7ProbTrunc K`. -/
noncomputable def surv7Prob : ℝ :=
  sInf (Set.range surv7ProbTrunc)

theorem surv7ProbTrunc_nonneg (K : ℕ) : 0 ≤ surv7ProbTrunc K := by
  unfold surv7ProbTrunc; positivity

theorem surv7ProbTrunc_antitone : Antitone surv7ProbTrunc := by
  refine antitone_nat_of_succ_le fun K => ?_
  have hcard : (surv7Words (K + 1)).card ≤ 2 * (surv7Words K).card := by
    have hsub : surv7Words (K + 1) ⊆
        ((surv7Words K).image (fun w => wordSnoc w false)) ∪
        ((surv7Words K).image (fun w => wordSnoc w true)) := by
      intro u hu
      simp only [surv7Words, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      set w : Fin K → Bool := ((wordSnocEquiv K).symm u).1
      set b : Bool := ((wordSnocEquiv K).symm u).2
      have hu_eq : u = wordSnoc w b := ((wordSnocEquiv K).apply_symm_apply u).symm
      have hw : w ∈ surv7Words K := by
        simp only [surv7Words, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        have h1 := hu j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)
        rw [hu_eq, prefixWeight_wordSnoc_of_le w b (Finset.mem_Icc.mp hj).2] at h1
        exact h1
      rw [Finset.mem_union]
      cases hb : b
      · left; exact Finset.mem_image.mpr ⟨w, hw, by rw [hu_eq, hb]⟩
      · right; exact Finset.mem_image.mpr ⟨w, hw, by rw [hu_eq, hb]⟩
    calc (surv7Words (K + 1)).card
        ≤ (((surv7Words K).image (fun w => wordSnoc w false)) ∪
            ((surv7Words K).image (fun w => wordSnoc w true))).card := Finset.card_le_card hsub
      _ ≤ ((surv7Words K).image (fun w => wordSnoc w false)).card +
            ((surv7Words K).image (fun w => wordSnoc w true)).card := Finset.card_union_le _ _
      _ ≤ (surv7Words K).card + (surv7Words K).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (surv7Words K).card := by omega
  unfold surv7ProbTrunc
  have hcardR : ((surv7Words (K + 1)).card : ℝ) ≤ 2 * ((surv7Words K).card : ℝ) := by
    exact_mod_cast hcard
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]

theorem surv7ProbTrunc_bddBelow : BddBelow (Set.range surv7ProbTrunc) := by
  refine ⟨0, ?_⟩; rintro _ ⟨K, rfl⟩; exact surv7ProbTrunc_nonneg K

theorem surv7Prob_le_trunc (K : ℕ) : surv7Prob ≤ surv7ProbTrunc K :=
  csInf_le surv7ProbTrunc_bddBelow (Set.mem_range_self K)

theorem tendsto_surv7ProbTrunc : Tendsto surv7ProbTrunc atTop (nhds surv7Prob) := by
  have h := tendsto_atTop_ciInf surv7ProbTrunc_antitone surv7ProbTrunc_bddBelow
  simpa only [surv7Prob, iInf] using h

private theorem card_surv7Words_eq_sum (K : ℕ) :
    (surv7Words K).card = ∑ o ∈ Finset.range (K + 1), (surv7ActiveWords K o).card := by
  have hunion : surv7Words K = (Finset.range (K + 1)).biUnion (surv7ActiveWords K) := by
    ext w
    simp only [surv7ActiveWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hw; exact ⟨prefixWeight w K, by have := prefixWeight_le w K; omega, hw, rfl⟩
    · rintro ⟨_, _, hw, _⟩; exact hw
  have hdisj : Set.PairwiseDisjoint ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) (surv7ActiveWords K) := by
    intro o₁ _ o₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [surv7ActiveWords, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hunion, Finset.card_biUnion hdisj]

/-- One-pass `O(k)` pure-`ℕ` update for the exact `7x + 1` survival DP. -/
def next7Counts (p2 : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], prev, p7 => if p7 < p2 then [0] else [prev]
  | c :: rest, prev, p7 =>
    let cur := prev + c
    let tl := next7Counts p2 rest c (7 * p7)
    if p7 < p2 then 0 :: tl else cur :: tl

private theorem next7Counts_spec (p2 : ℕ) (cs : List ℕ) (prev base : ℕ) :
    (next7Counts p2 cs prev (7 ^ base)).length = cs.length + 1 ∧
    ∀ i : ℕ, (next7Counts p2 cs prev (7 ^ base)).getD i 0 =
      if 7 ^ (base + i) < p2 then 0 else (if i = 0 then prev else cs.getD (i - 1) 0) + cs.getD i 0 := by
  induction cs generalizing prev base with
  | nil =>
    simp only [next7Counts, List.length_nil, List.getD_nil]
    refine ⟨by by_cases h : 7 ^ base < p2 <;> simp [h], fun i => ?_⟩
    cases i with
    | zero => by_cases h : 7 ^ base < p2 <;> simp [h]
    | succ i => by_cases h : 7 ^ base < p2 <;> simp [h]
  | cons c rest ih =>
    have hpow : 7 * 7 ^ base = 7 ^ (base + 1) := by rw [pow_succ']
    have hih := ih c (base + 1)
    dsimp only [next7Counts]
    rw [hpow]
    refine ⟨by by_cases h : 7 ^ base < p2 <;> simp [h, hih.1], fun i => ?_⟩
    cases i with
    | zero => by_cases h : 7 ^ base < p2 <;> simp [h]
    | succ i =>
      have hi := hih.2 i
      have hba : base + 1 + i = base + (i + 1) := by omega
      rw [hba] at hi
      by_cases h0 : 7 ^ base < p2
      · simp only [h0, ↓reduceIte, List.getD_cons_succ, hi]
        cases i <;> simp
      · simp only [h0, ↓reduceIte, List.getD_cons_succ, hi]
        cases i <;> simp

structure Exact7DPSt where
  step : ℕ
  pow2 : ℕ
  counts : List ℕ

def initExact7DP : Exact7DPSt := { step := 0, pow2 := 1, counts := [1] }

def stepExact7DPClean (st : Exact7DPSt) : Exact7DPSt :=
  let p2 := 2 * st.pow2
  Exact7DPSt.mk (st.step + 1) p2 (next7Counts p2 st.counts 0 1)

def stepExact7DP (st : Exact7DPSt) : Exact7DPSt :=
  match stepExact7DPClean st with
  | .mk s p2 cs =>
    if forceListNat cs && (s == 0 || true) && (p2 == 0 || true) then
      .mk s p2 cs
    else
      .mk s p2 cs

private theorem stepExact7DP_eq_clean (st : Exact7DPSt) :
    stepExact7DP st = stepExact7DPClean st := by
  unfold stepExact7DP
  cases stepExact7DPClean st with
  | mk s p2 cs => dsimp only; split_ifs <;> rfl

def runExact7Pow : ℕ → Exact7DPSt → Exact7DPSt
  | 0, st => stepExact7DP st
  | n + 1, st =>
    match runExact7Pow n st with
    | .mk s p2 cs => runExact7Pow n (.mk s p2 cs)

/-- Certified DP invariant for `7x + 1` (defined as a `structure`). -/
structure Exact7DPInv (st : Exact7DPSt) : Prop where
  pow2_eq : st.pow2 = 2 ^ st.step
  len_eq : st.counts.length = st.step + 1
  counts_eq : ∀ o : ℕ, st.counts.getD o 0 = (surv7ActiveWords st.step o).card

private theorem card_surv7ActiveWords_succ (k o : ℕ) :
    (surv7ActiveWords (k + 1) o).card =
      if 7 ^ o < 2 ^ (k + 1) then 0
      else (if o = 0 then 0 else (surv7ActiveWords k (o - 1)).card) + (surv7ActiveWords k o).card := by
  by_cases hlt : 7 ^ o < 2 ^ (k + 1)
  · simp only [hlt, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [surv7ActiveWords, surv7Words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have := hw.1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hw.2] at this; omega
  · simp only [hlt, ↓reduceIte]
    have hsplit : surv7ActiveWords (k + 1) o =
        ((surv7ActiveWords k o).image (fun w => wordSnoc w false)) ∪
        (if o = 0 then ∅ else (surv7ActiveWords k (o - 1)).image (fun w => wordSnoc w true)) := by
      ext u
      simp only [surv7ActiveWords, surv7Words, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      set w : Fin k → Bool := ((wordSnocEquiv k).symm u).1
      set b : Bool := ((wordSnocEquiv k).symm u).2
      have hu : u = wordSnoc w b := ((wordSnocEquiv k).apply_symm_apply u).symm
      have hpre_eq : ∀ j ∈ Finset.Icc 1 k, prefixWeight u j = prefixWeight w j := fun j hj => by
        rw [hu]; exact prefixWeight_wordSnoc_of_le w b (Finset.mem_Icc.mp hj).2
      have hwt_eq : prefixWeight u (k + 1) = prefixWeight w k + if b = true then 1 else 0 := by
        rw [hu]; exact prefixWeight_wordSnoc_succ w b
      constructor
      · rintro ⟨hact, hwt⟩
        cases hb : b
        · left
          rw [Finset.mem_image]
          refine ⟨w, ?_, by rw [hu, hb]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun j hj => by
            rw [← hpre_eq j hj]
            exact hact j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
              have := (Finset.mem_Icc.mp hj).2; omega⟩), ?_⟩
          rw [hb] at hwt_eq; simp at hwt_eq; omega
        · right
          have ho : o ≠ 0 := by rw [hb] at hwt_eq; simp at hwt_eq; omega
          simp only [eq_false ho, ↓reduceIte, Finset.mem_image]
          refine ⟨w, ?_, by rw [hu, hb]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun j hj => by
            rw [← hpre_eq j hj]
            exact hact j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
              have := (Finset.mem_Icc.mp hj).2; omega⟩), ?_⟩
          rw [hb] at hwt_eq; simp at hwt_eq; omega
      · intro h
        rcases h with hF | hT
        · rw [Finset.mem_image] at hF
          rcases hF with ⟨w', hw', rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
          refine ⟨fun j hj => ?_, ?_⟩
          · by_cases heq : j = k + 1
            · subst heq; rw [prefixWeight_wordSnoc_succ]; simp [hw'.2]; omega
            · rw [prefixWeight_wordSnoc_of_le w' false (by have := (Finset.mem_Icc.mp hj).2; omega)]
              exact hw'.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
                have := (Finset.mem_Icc.mp hj).2; omega⟩)
          · rw [prefixWeight_wordSnoc_succ]; simp [hw'.2]
        · split_ifs at hT with ho
          · simp at hT
          · rw [Finset.mem_image] at hT
            rcases hT with ⟨w', hw', rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
            refine ⟨fun j hj => ?_, ?_⟩
            · by_cases heq : j = k + 1
              · subst heq; rw [prefixWeight_wordSnoc_succ]
                simp only [↓reduceIte, hw'.2, show o - 1 + 1 = o by omega]; omega
              · rw [prefixWeight_wordSnoc_of_le w' true (by have := (Finset.mem_Icc.mp hj).2; omega)]
                exact hw'.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
                  have := (Finset.mem_Icc.mp hj).2; omega⟩)
            · rw [prefixWeight_wordSnoc_succ]; simp [hw'.2]; omega
    have hdisj : Disjoint
        ((surv7ActiveWords k o).image (fun w => wordSnoc w false))
        (if o = 0 then ∅ else (surv7ActiveWords k (o - 1)).image (fun w => wordSnoc w true)) := by
      split_ifs
      · exact Finset.disjoint_empty_right _
      · rw [Finset.disjoint_left]
        intro u huF huT
        rw [Finset.mem_image] at huF huT
        rcases huF with ⟨w₁, _, rfl⟩
        rcases huT with ⟨w₂, _, heq⟩
        have hlast := congrFun heq ⟨k, Nat.lt_succ_self k⟩
        simp [wordSnoc] at hlast
    have hinjF : Function.Injective (fun w : Fin k → Bool => wordSnoc w false) := fun w₁ w₂ h =>
      (Prod.mk.inj ((wordSnocEquiv k).injective
        (show wordSnocEquiv k (w₁, false) = wordSnocEquiv k (w₂, false) from h))).1
    have hinjT : Function.Injective (fun w : Fin k → Bool => wordSnoc w true) := fun w₁ w₂ h =>
      (Prod.mk.inj ((wordSnocEquiv k).injective
        (show wordSnocEquiv k (w₁, true) = wordSnocEquiv k (w₂, true) from h))).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjF]
    split_ifs with ho
    · simp
    · rw [Finset.card_image_of_injective _ hinjT]; omega

private theorem exact7DPInv_init : Exact7DPInv initExact7DP where
  pow2_eq := rfl
  len_eq := rfl
  counts_eq := fun o => by
    cases o with
    | zero =>
      have h0 : (surv7ActiveWords 0 0).card = 1 := by
        have : surv7ActiveWords 0 0 = {Fin.elim0} := by
          ext w; simp only [surv7ActiveWords, surv7Words, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          constructor
          · intro _; funext i; exact Fin.elim0 i
          · rintro rfl; exact ⟨fun j hj => by simp at hj, prefixWeight_zero _⟩
        rw [this]; simp
      simp [initExact7DP, h0]
    | succ o =>
      have h0 : (surv7ActiveWords 0 (o + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [surv7ActiveWords, Finset.mem_filter] at hw
        have := prefixWeight_le w 0; omega
      simp [initExact7DP, h0]

private theorem exact7DPInv_stepClean {st : Exact7DPSt} (h : Exact7DPInv st) :
    Exact7DPInv (stepExact7DPClean st) := by
  have hspec := next7Counts_spec (2 * st.pow2) st.counts 0 0
  simp only [pow_zero, zero_add] at hspec
  have hp2 : 2 * st.pow2 = 2 ^ (st.step + 1) := by rw [h.pow2_eq, pow_succ']
  refine ⟨hp2, by dsimp only [stepExact7DPClean]; rw [hspec.1, h.len_eq], fun o => ?_⟩
  dsimp only [stepExact7DPClean]
  rw [hspec.2 o, hp2, card_surv7ActiveWords_succ]
  by_cases hlt : 7 ^ o < 2 ^ (st.step + 1)
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, h.counts_eq o]
    cases o with
    | zero => simp
    | succ o => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h.counts_eq o]

private theorem exact7DPInv_runPow (n : ℕ) :
    ∀ st : Exact7DPSt, Exact7DPInv st → Exact7DPInv (runExact7Pow n st) := by
  induction n with
  | zero => intro st h; dsimp only [runExact7Pow]; rw [stepExact7DP_eq_clean]; exact exact7DPInv_stepClean h
  | succ n ih =>
    intro st h
    dsimp only [runExact7Pow]
    cases h1 : runExact7Pow n st with
    | mk s p2 cs => dsimp only; exact ih _ (h1 ▸ ih st h)

private theorem step_runExact7Pow (n : ℕ) :
    ∀ st : Exact7DPSt, (runExact7Pow n st).step = st.step + 2 ^ n := by
  induction n with
  | zero => intro st; dsimp only [runExact7Pow]; rw [stepExact7DP_eq_clean]; rfl
  | succ n ih =>
    intro st
    dsimp only [runExact7Pow]
    cases h1 : runExact7Pow n st with
    | mk s p2 cs =>
      dsimp only
      have hs := ih st
      rw [h1] at hs
      rw [ih, hs, pow_succ]; omega

/-- Depth-`32` (`2^5`) exact `7x + 1` survival DP state. -/
def stExact7_32 : Exact7DPSt := runExact7Pow 5 initExact7DP

private theorem stExact7_32_inv : Exact7DPInv stExact7_32 := by
  unfold stExact7_32; exact exact7DPInv_runPow 5 initExact7DP exact7DPInv_init

private theorem stExact7_32_step : stExact7_32.step = 32 := by
  unfold stExact7_32; rw [step_runExact7Pow]; rfl

/-- Extensions of length `d` from `(k, o)` that drop below the `7x + 1` barrier in `1..d`. -/
def dropExt7 (d k o : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun v => ∃ j ∈ Finset.Icc 1 d, 7 ^ (o + prefixWeight v j) < 2 ^ (k + j)

/-- Conditional drop probability within `d` steps starting from state `(k, o)`. -/
noncomputable def dropProb7 (d k o : ℕ) : ℝ :=
  ((dropExt7 d k o).card : ℝ) / (2 : ℝ) ^ d

/-- **Pure-Rational `(33/25, 23/50)` Supermartingale Barrier Inequality**:
For EVERY horizon `d : ℕ` and EVERY state `(k, o)`:
`dropProb7 d k o ≤ (33 / 25) ^ k * (23 / 50) ^ o`! -/
theorem dropProb7_le_supermartingale (d : ℕ) :
    ∀ k o : ℕ, dropProb7 d k o ≤ (33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o := by
  have hu5 : (4 : ℝ) ≤ (33 / 25 : ℝ) ^ 5 := by norm_num
  have hw5 : (1 : ℝ) ≤ 49 * (23 / 50 : ℝ) ^ 5 := by norm_num
  have hmart : (33 / 25 : ℝ) * (1 + (23 / 50 : ℝ)) ≤ 2 := by norm_num
  have hbar : ∀ k o : ℕ, 7 ^ o < 2 ^ k → (1 : ℝ) ≤ (33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o := by
    intro k o hlt
    have hpow5 : (1 : ℝ) ≤ ((33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o) ^ 5 := by
      have h1 : (4 : ℝ) ^ k ≤ ((33 / 25 : ℝ) ^ 5) ^ k :=
        pow_le_pow_left₀ (by norm_num) hu5 k
      have h2 : (1 / 49 : ℝ) ^ o ≤ ((23 / 50 : ℝ) ^ 5) ^ o := by
        refine pow_le_pow_left₀ (by norm_num) ?_ o
        linarith
      have h27 : ((7 : ℝ) ^ o) ≤ (2 : ℝ) ^ k := by exact_mod_cast le_of_lt hlt
      have hsq : (1 : ℝ) ≤ (4 : ℝ) ^ k * (1 / 49 : ℝ) ^ o := by
        have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h49 : (1 / 49 : ℝ) ^ o = 1 / ((7 : ℝ) ^ o) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4, h49, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) h27 2
      calc (1 : ℝ)
          ≤ (4 : ℝ) ^ k * (1 / 49 : ℝ) ^ o := hsq
        _ ≤ ((33 / 25 : ℝ) ^ 5) ^ k * ((23 / 50 : ℝ) ^ 5) ^ o :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o) ^ 5 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 5 k, mul_comm 5 o]
    by_contra hlt1; push Not at hlt1
    have := pow_lt_pow_left₀ hlt1 (by positivity) (by decide : 5 ≠ 0)
    rw [one_pow] at this; linarith
  induction d with
  | zero =>
    intro k o
    have hemp : dropExt7 0 k o = ∅ := by
      ext v; simp [dropExt7]
    rw [dropProb7, hemp]; simp; positivity
  | succ d ih =>
    intro k o
    have hbranch : ∀ b : Bool,
        (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons b v ∈ dropExt7 (d + 1) k o)).card : ℝ) / (2 : ℝ) ^ d ≤
          (33 / 25 : ℝ) ^ (k + 1) * (23 / 50 : ℝ) ^ (o + if b = true then 1 else 0) := by
      intro b
      set o' := o + if b = true then 1 else 0
      by_cases hdrop1 : 7 ^ o' < 2 ^ (k + 1)
      · have hle1 : (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons b v ∈ dropExt7 (d + 1) k o)).card : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hle := Finset.card_filter_le (Finset.univ : Finset (Fin d → Bool))
            (fun v => wordCons b v ∈ dropExt7 (d + 1) k o)
          have hcard_univ : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
          rw [hcard_univ] at hle
          exact_mod_cast hle
        exact le_trans hle1 (hbar (k + 1) o' hdrop1)
      · have heq_filt : (Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons b v ∈ dropExt7 (d + 1) k o) = dropExt7 d (k + 1) o' := by
          ext v
          simp only [dropExt7, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, hlt⟩
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hjd := (Finset.mem_Icc.mp hj).2
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            rw [prefixWeight_wordCons_succ] at hlt
            by_cases hj'0 : j' = 0
            · subst hj'0
              rw [prefixWeight_zero, add_zero] at hlt
              exfalso; exact hdrop1 (by simpa [o', add_assoc] using hlt)
            · refine ⟨j', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
              have ha1 : o' + prefixWeight v j' = o + ((if b = true then 1 else 0) + prefixWeight v j') := by
                dsimp only [o']; omega
              have ha2 : k + 1 + j' = k + (j' + 1) := by omega
              rw [ha1, ha2]; exact hlt
          · rintro ⟨j', hj', hlt⟩
            refine ⟨j' + 1, Finset.mem_Icc.mpr ⟨by omega, by
              have := (Finset.mem_Icc.mp hj').2; omega⟩, ?_⟩
            rw [prefixWeight_wordCons_succ]
            have ha1 : o + ((if b = true then 1 else 0) + prefixWeight v j') = o' + prefixWeight v j' := by
              dsimp only [o']; omega
            have ha2 : k + (j' + 1) = k + 1 + j' := by omega
            rw [ha1, ha2]; exact hlt
        rw [heq_filt]
        exact ih (k + 1) o'
    have hcard_split : (dropExt7 (d + 1) k o).card =
        ((Finset.univ : Finset (Fin d → Bool)).filter (fun v => wordCons false v ∈ dropExt7 (d + 1) k o)).card +
        ((Finset.univ : Finset (Fin d → Bool)).filter (fun v => wordCons true v ∈ dropExt7 (d + 1) k o)).card := by
      have hunion : dropExt7 (d + 1) k o =
          (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons false v ∈ dropExt7 (d + 1) k o)).image (wordCons false)) ∪
          (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons true v ∈ dropExt7 (d + 1) k o)).image (wordCons true)) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        set b := ((wordConsEquiv d).symm u).1
        set v := ((wordConsEquiv d).symm u).2
        have hu : u = wordCons b v := ((wordConsEquiv d).apply_symm_apply u).symm
        constructor
        · intro hmem
          cases hb : b
          · left; exact ⟨v, by rwa [← hb, ← hu], by rw [hu, hb]⟩
          · right; exact ⟨v, by rwa [← hb, ← hu], by rw [hu, hb]⟩
        · rintro (⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩) <;> exact hv'
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons false v ∈ dropExt7 (d + 1) k o)).image (wordCons false))
          (((Finset.univ : Finset (Fin d → Bool)).filter
            (fun v => wordCons true v ∈ dropExt7 (d + 1) k o)).image (wordCons true)) := by
        rw [Finset.disjoint_left]
        intro u hF hT
        rw [Finset.mem_image] at hF hT
        rcases hF with ⟨v₁, _, rfl⟩
        rcases hT with ⟨v₂, _, heq⟩
        have h0 := congrFun heq ⟨0, Nat.succ_pos d⟩
        simp [wordCons] at h0
      have hinjF : Function.Injective (wordCons (k := d) false) := fun v₁ v₂ h =>
        (Prod.mk.inj ((wordConsEquiv d).injective
          (show wordConsEquiv d (false, v₁) = wordConsEquiv d (false, v₂) from h))).2
      have hinjT : Function.Injective (wordCons (k := d) true) := fun v₁ v₂ h =>
        (Prod.mk.inj ((wordConsEquiv d).injective
          (show wordConsEquiv d (true, v₁) = wordConsEquiv d (true, v₂) from h))).2
      conv_lhs => rw [hunion]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinjF, Finset.card_image_of_injective _ hinjT]
    have hprob_eq : dropProb7 (d + 1) k o =
        (1 / 2 : ℝ) *
          ((((Finset.univ : Finset (Fin d → Bool)).filter
              (fun v => wordCons false v ∈ dropExt7 (d + 1) k o)).card : ℝ) / (2 : ℝ) ^ d +
           (((Finset.univ : Finset (Fin d → Bool)).filter
              (fun v => wordCons true v ∈ dropExt7 (d + 1) k o)).card : ℝ) / (2 : ℝ) ^ d) := by
      unfold dropProb7
      rw [hcard_split, pow_succ]
      push_cast; ring
    have hF := hbranch false
    have hT := hbranch true
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hF
    simp only [↓reduceIte] at hT
    calc dropProb7 (d + 1) k o
        ≤ (1 / 2 : ℝ) * ((33 / 25 : ℝ) ^ (k + 1) * (23 / 50 : ℝ) ^ o +
            (33 / 25 : ℝ) ^ (k + 1) * (23 / 50 : ℝ) ^ (o + 1)) := by
          rw [hprob_eq]; linarith
      _ = ((33 / 25 : ℝ) * (1 + (23 / 50 : ℝ)) / 2) *
            ((33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o) := by
          rw [pow_succ, pow_succ]; ring
      _ ≤ 1 * ((33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = (33 / 25 : ℝ) ^ k * (23 / 50 : ℝ) ^ o := one_mul _

/-- Exact decomposition of `surv7ProbTrunc (K + d)` across depth-`K` active weight fibers. -/
private theorem surv7ProbTrunc_add_ge_supermartingale (K d : ℕ) :
    ((∑ o ∈ Finset.range (K + 1),
      ((surv7ActiveWords K o).card : ℝ) *
        max (0 : ℝ) (1 - (33 / 25 : ℝ) ^ K * (23 / 50 : ℝ) ^ o)) / (2 : ℝ) ^ K) ≤
      surv7ProbTrunc (K + d) := by
  have hcard_eq : (surv7Words (K + d)).card =
      ∑ o ∈ Finset.range (K + 1),
        (surv7ActiveWords K o).card * (2 ^ d - (dropExt7 d K o).card) := by
    have hsurv_split : surv7Words (K + d) =
        (Finset.range (K + 1)).biUnion fun o =>
          ((surv7ActiveWords K o) ×ˢ ((Finset.univ : Finset (Fin d → Bool)) \ dropExt7 d K o)).image
            (fun p => wordAppend p.1 p.2) := by
      ext u
      simp only [surv7Words, surv7ActiveWords, dropExt7, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
        Finset.mem_sdiff, not_exists, not_and, not_lt]
      set w := ((wordAppendEquiv K d).symm u).1
      set v := ((wordAppendEquiv K d).symm u).2
      have hu : u = wordAppend w v := ((wordAppendEquiv K d).apply_symm_apply u).symm
      constructor
      · intro hact
        refine ⟨prefixWeight w K, by have := prefixWeight_le w K; omega, (w, v), ⟨⟨⟨?_, rfl⟩, ?_⟩, hu.symm⟩⟩
        · intro j hj
          have h1 := hact j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)
          rwa [hu, prefixWeight_wordAppend_of_le w v (Finset.mem_Icc.mp hj).2] at h1
        · intro j hj
          have h1 := hact (K + j) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)
          rwa [hu, prefixWeight_wordAppend_add w v j] at h1
      · rintro ⟨o, _, ⟨w', v'⟩, ⟨⟨⟨hw, hwt⟩, hv⟩, rfl⟩⟩
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj2 := (Finset.mem_Icc.mp hj).2
        by_cases hle : j ≤ K
        · rw [prefixWeight_wordAppend_of_le w' v' hle]
          exact hw j (Finset.mem_Icc.mpr ⟨hj1, hle⟩)
        · have hj' : j = K + (j - K) := by omega
          rw [hj', prefixWeight_wordAppend_add w' v' (j - K), hwt]
          exact hv (j - K) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdisj : Set.PairwiseDisjoint ((Finset.range (K + 1) : Finset ℕ) : Set ℕ)
        (fun o => ((surv7ActiveWords K o) ×ˢ
            ((Finset.univ : Finset (Fin d → Bool)) \ dropExt7 d K o)).image
          (fun p => wordAppend p.1 p.2)) := by
      intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨⟨w₁, v₁⟩, hp1, rfl⟩
      rcases h2 with ⟨⟨w₂, v₂⟩, hp2, heq⟩
      have hpair := (wordAppendEquiv K d).injective heq
      have hw : w₁ = w₂ := (Prod.mk.inj hpair).1.symm
      rw [Finset.mem_product] at hp1 hp2
      simp only [surv7ActiveWords, Finset.mem_filter] at hp1 hp2
      subst hw
      exact hne (hp1.1.2.symm.trans hp2.1.2)
    rw [hsurv_split, Finset.card_biUnion hdisj]
    have hinjA : Function.Injective (fun p : (Fin K → Bool) × (Fin d → Bool) => wordAppend p.1 p.2) :=
      (wordAppendEquiv K d).injective
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.card_image_of_injective _ hinjA, Finset.card_product,
      Finset.card_sdiff, Finset.inter_univ]
    have hcard_u : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
    rw [hcard_u]
  unfold surv7ProbTrunc
  rw [hcard_eq, Nat.cast_sum, pow_add, ← div_div, div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun o _ => ?_
  have hle_2d : (dropExt7 d K o).card ≤ 2 ^ d := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin d → Bool))
      (fun v => ∃ j ∈ Finset.Icc 1 d, 7 ^ (o + prefixWeight v j) < 2 ^ (K + j))
    simpa [dropExt7] using h
  rw [Nat.cast_mul, Nat.cast_sub hle_2d, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, sub_div,
    div_self (by positivity : (2 : ℝ) ^ d ≠ 0)]
  change ((surv7ActiveWords K o).card : ℝ) * max 0 (1 - (33 / 25 : ℝ) ^ K * (23 / 50 : ℝ) ^ o) ≤
    ((surv7ActiveWords K o).card : ℝ) * (1 - dropProb7 d K o)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine max_le ?_ ?_
  · have : dropProb7 d K o ≤ 1 := by
      unfold dropProb7; rw [div_le_one (by positivity)]; exact_mod_cast hle_2d
    linarith
  · linarith only [dropProb7_le_supermartingale d K o]

/-- Pure-`ℕ` Horner pass computing `∑ o ∈ range L, cs[o] * (P25 * 50^o - P33 * 23^o) * 50^(L - 1 - o)`. -/
def hornerLower7Step (P25 P33 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | c :: rest, p50, p23, acc =>
    hornerLower7Step P25 P33 rest (50 * p50) (23 * p23) (50 * acc + c * (P25 * p50 - P33 * p23))

private theorem hornerLower7Step_spec (P25 P33 : ℕ) (cs : List ℕ) (base acc : ℕ) :
    hornerLower7Step P25 P33 cs (50 ^ base) (23 ^ base) acc =
      acc * 50 ^ cs.length +
        ∑ i ∈ Finset.range cs.length,
          cs.getD i 0 * (P25 * 50 ^ (base + i) - P33 * 23 ^ (base + i)) * 50 ^ (cs.length - 1 - i) := by
  induction cs generalizing base acc with
  | nil => simp [hornerLower7Step]
  | cons c rest ih =>
    dsimp only [hornerLower7Step]
    have h50 : 50 * 50 ^ base = 50 ^ (base + 1) := by rw [pow_succ']
    have h23 : 23 * 23 ^ base = 23 ^ (base + 1) := by rw [pow_succ']
    rw [h50, h23, ih (base + 1), List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have htail : ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * (P25 * 50 ^ (base + 1 + x) - P33 * 23 ^ (base + 1 + x)) *
            50 ^ (rest.length - 1 - x) =
        ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * (P25 * 50 ^ (base + (x + 1)) - P33 * 23 ^ (base + (x + 1))) *
            50 ^ (rest.length - (x + 1)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : base + 1 + x = base + (x + 1) := by omega
      have h2 : rest.length - 1 - x = rest.length - (x + 1) := by omega
      rw [h1, h2]
    rw [htail, pow_succ]
    ring

/-- Single-pass boolean verifier checking both exact `K = 32` `7x + 1` bracket bounds. -/
def checkExact7Bounds (st : Exact7DPSt) : Bool :=
  let p := st.pow2
  let tot := foldAddNat st.counts
  let num := hornerLower7Step (25 ^ 32) (33 ^ 32) st.counts 1 1 0
  decide (100 * tot < 31 * p) && decide (29 * (p * (25 ^ 32 * 50 ^ 32)) < 100 * num)

private theorem stExact7_32_check_true : checkExact7Bounds stExact7_32 = true := by decide

private theorem stExact7_32_pow2 : stExact7_32.pow2 = 2 ^ 32 := by
  have := stExact7_32_inv.pow2_eq
  rwa [stExact7_32_step] at this

/-- **Certified Exact `7x + 1` Survival Probability Bracket (`[CM4]`)**:
Combining the exact `K = 32` DP with the pure-rational `(33/25, 23/50)` supermartingale:
- `29 / 100 < surv7Prob < 31 / 100`, AND
- `surv7Prob ≤ (3 - Real.sqrt 5) / 2`! -/
theorem seven_survProb_bracket :
    (29 / 100 : ℝ) < surv7Prob ∧ surv7Prob < (31 / 100 : ℝ) ∧
    surv7Prob ≤ (3 - Real.sqrt 5) / 2 := by
  have hinv := stExact7_32_inv
  have hst := stExact7_32_step
  have hlen : stExact7_32.counts.length = 33 := by rw [hinv.len_eq, hst]
  have hchk := stExact7_32_check_true
  simp only [checkExact7Bounds, Bool.and_eq_true, decide_eq_true_eq, stExact7_32_pow2] at hchk
  -- Upper bound from exact K = 32 DP:
  have hhi_trunc : surv7ProbTrunc 32 < (31 / 100 : ℝ) := by
    unfold surv7ProbTrunc
    have hcard : (surv7Words 32).card = foldAddNat stExact7_32.counts := by
      rw [card_surv7Words_eq_sum 32, foldAddNat_eq_sum_getD, hlen]
      refine Finset.sum_congr rfl fun o _ => ?_
      have := hinv.counts_eq o
      rw [hst] at this
      exact this.symm
    rw [hcard, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hR : ((100 * foldAddNat stExact7_32.counts : ℕ) : ℝ) < ((31 * 2 ^ 32 : ℕ) : ℝ) := by
      exact_mod_cast hchk.1
    push_cast at hR; linarith
  have hhi : surv7Prob < (31 / 100 : ℝ) := lt_of_le_of_lt (surv7Prob_le_trunc 32) hhi_trunc
  -- Golden ratio upper bound (31/100 < (3 - √5)/2):
  have hgolden : surv7Prob ≤ (3 - Real.sqrt 5) / 2 := by
    have hsq5 : Real.sqrt 5 < (238 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  -- Lower bound from K = 32 DP + (33/25, 23/50) supermartingale:
  have hlo : (29 / 100 : ℝ) < surv7Prob := by
    set num : ℕ := hornerLower7Step (25 ^ 32) (33 ^ 32) stExact7_32.counts 1 1 0
    have hnum_eq : (num : ℝ) / ((2 : ℝ) ^ (32 : ℕ) * ((25 : ℝ) ^ (32 : ℕ) * (50 : ℝ) ^ (32 : ℕ))) =
        (∑ o ∈ Finset.range 33,
          ((surv7ActiveWords 32 o).card : ℝ) *
            max (0 : ℝ) (1 - (33 / 25 : ℝ) ^ (32 : ℕ) * (23 / 50 : ℝ) ^ o)) /
          (2 : ℝ) ^ (32 : ℕ) := by
      have hspec := hornerLower7Step_spec (25 ^ 32) (33 ^ 32) stExact7_32.counts 0 0
      simp only [pow_zero, zero_mul, zero_add, hlen] at hspec
      have hnum_val : num = ∑ o ∈ Finset.range 33,
          (surv7ActiveWords 32 o).card * (25 ^ 32 * 50 ^ o - 33 ^ 32 * 23 ^ o) * 50 ^ (32 - o) := by
        dsimp only [num]; rw [hspec]
        refine Finset.sum_congr rfl fun o _ => ?_
        have hc := hinv.counts_eq o
        rw [hst] at hc
        rw [hc]
      rw [hnum_val, Nat.cast_sum, div_mul_eq_div_div, div_right_comm]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun o ho => ?_
      have ho32 : o ≤ 32 := by have := Finset.mem_range.mp ho; omega
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_div_assoc]
      congr 1
      by_cases hle : 33 ^ 32 * 23 ^ o ≤ 25 ^ 32 * 50 ^ o
      · have hleR : (33 / 25 : ℝ) ^ (32 : ℕ) * (23 / 50 : ℝ) ^ o ≤ 1 := by
          rw [div_pow, div_pow, ← mul_div_mul_comm, div_le_one (by positivity)]
          exact_mod_cast hle
        rw [max_eq_right (by linarith), Nat.cast_sub hle]
        have h50 : (50 : ℝ) ^ (32 : ℕ) = (50 : ℝ) ^ o * (50 : ℝ) ^ (32 - o) := by
          rw [← pow_add, Nat.add_sub_of_le ho32]
        rw [h50, div_pow, div_pow]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h25ne : (25 : ℝ) ^ (32 : ℕ) ≠ 0 := by positivity
        have h50o : (50 : ℝ) ^ o ≠ 0 := by positivity
        have h50r : (50 : ℝ) ^ (32 - o) ≠ 0 := by positivity
        field_simp [h25ne, h50o, h50r]
      · have hgt : 25 ^ 32 * 50 ^ o < 33 ^ 32 * 23 ^ o := by omega
        have hgtR : (1 : ℝ) < (33 / 25 : ℝ) ^ (32 : ℕ) * (23 / 50 : ℝ) ^ o := by
          rw [div_pow, div_pow, ← mul_div_mul_comm, one_lt_div (by positivity)]
          exact_mod_cast hgt
        rw [max_eq_left (by linarith), Nat.sub_eq_zero_of_le (le_of_lt hgt)]
        simp
    have hlo_lt : (29 / 100 : ℝ) <
        (num : ℝ) / ((2 : ℝ) ^ (32 : ℕ) * ((25 : ℝ) ^ (32 : ℕ) * (50 : ℝ) ^ (32 : ℕ))) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have hR : ((29 * (2 ^ 32 * (25 ^ 32 * 50 ^ 32)) : ℕ) : ℝ) < ((100 * num : ℕ) : ℝ) := by
        exact_mod_cast hchk.2
      push_cast at hR; linarith
    have hle_inf : (num : ℝ) / ((2 : ℝ) ^ (32 : ℕ) * ((25 : ℝ) ^ (32 : ℕ) * (50 : ℝ) ^ (32 : ℕ))) ≤
        surv7Prob := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨M, rfl⟩
      rw [hnum_eq]
      by_cases hM : M ≤ 32
      · exact le_trans (surv7ProbTrunc_add_ge_supermartingale 32 0)
          (surv7ProbTrunc_antitone hM)
      · have hMd : M = 32 + (M - 32) := by omega
        rw [hMd]
        exact surv7ProbTrunc_add_ge_supermartingale 32 (M - 32)
    exact lt_of_lt_of_le hlo_lt hle_inf
  exact ⟨hlo, hhi, hgolden⟩

end ModResidueBiasesPhiUniformityAndSevenSurv

/-!
===============================================================================
PART 5: MASTER CAPSTONE
===============================================================================
-/

section MasterCapstone

open TwoAdicMahlerAndVanDerPut

/-- **Master Capstone Theorem**:
Unifies all four unconditional pillars of this module:
1. **§1 Circular `m`-Cycle Spectrum & `J`-Self-Dual Möbius Law**:
   - Exact count `2 * C(p, 2m)`, mean `p/4`, variance `p/16` (`p ≥ 3`) + `p = 2` trap `1/4`,
   - Exact Circular Wald–Wolfowitz joint law & Möbius primitive cycle formulas,
   - Regularized Beta CDF `betaPoly m x` (`m = 1..5`) & asymptotic limit
     `P^+(p, m) / (2 * C(p, 2m)) → betaPoly m (log 2 / log 3)`,
   - Exact `J`-self-dual primitive rational `p`-cycle Möbius theorem (`0` for odd `p`,
     `∑_{d|q, d odd} μ(d) 2^{q/d}` for `p = 2q`, certified table `p = 2..14`).
2. **§2 Odd-Prime (`p ≥ 3`) Matthews–Watts Kubota–Leopoldt `C^ω(ℤ_p)` Analyticity**:
   - Exact odd-prime von Staudt–Clausen moment law & raw discontinuity trap,
   - Exact sharp Clausen–von Staudt Mahler law for Euler-removed `mwKL`,
   - Exact base-`p` Legendre identity & Amice `C^ω(ℤ_p)` analyticity for all `r^{p-1} < p^{p-2}`.
3. **§3 Universal Odd-`a` Closed-Form Mahler & Volkenborn Valuation Dichotomy**:
   - Exact `ℤ_[2]` Mahler closed form `a_n(T_{a,1}) = (-1)^{n-1} 2^{n-2} (n * ((a-1)/2) + 1)`,
   - Complete sharp `mod 4` valuation dichotomy + certified `a = 11, n = 3` spike `(1/2)^5`,
   - Universal Volkenborn closed form `V_N(T_{a,b}) = (a + 1) * 2^{N - 3} + (b - 1) / 4` and
     `HasVolkenbornIntegral (T_{a,1}) 0` for EVERY odd `a : ℤ`.
4. **§4 Exact `mod 3/4/6` Biases, `3·Φ mod 2^k` Uniformity, & `p_∞(7)` Bracket**:
   - Certified `< 0.003` brackets & strict orderings for `mod 3` (`[1, 2, 0]`),
     `mod 4` (`[1, 2, 0, 3]`), and `mod 6` (`[1, 2, 4, 5, 0, 3]`),
   - Exact `3 · Φ(n) mod 2^k` bijection & block uniformity on every `2^k`-block,
   - Certified `7x + 1` survival bracket `29/100 < surv7Prob < 31/100` & `≤ (3 - √5)/2`. -/
theorem circular_m_cycle_spectrum_and_odd_prime_kubota_leopoldt_master :
    -- Pillar 1: Circular m-cycle spectrum, Beta limit, and J-self-dual Möbius law
    ((∀ {p : ℕ}, 1 ≤ p → ∀ m : ℕ,
        ((Finset.univ : Finset (Fin p → Bool)).filter (fun w => circBlockCount w = m)).card =
          2 * Nat.choose p (2 * m)) ∧
      (∀ {p : ℕ}, 2 ≤ p → circBlockMean p = (p : ℝ) / 4) ∧
      ((∀ {p : ℕ}, 3 ≤ p → circBlockVar p = (p : ℝ) / 16) ∧
        circBlockVar 2 = (1 / 4 : ℝ) ∧ circBlockVar 2 ≠ (2 : ℝ) / 16) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        Tendsto (fun p : ℕ =>
          ((posCircBlockWords p m).card : ℝ) / (2 * (Nat.choose p (2 * m) : ℝ)))
          atTop (nhds (betaPoly m (Real.log 2 / Real.log 3)))) ∧
      (∀ {p : ℕ}, Odd p → (jSelfDualPrimWords p).card = 0) ∧
      (∀ {q : ℕ}, 1 ≤ q →
        ((jSelfDualPrimWords (2 * q)).card : ℤ) =
          ∑ d ∈ (Nat.divisors q).filter Odd,
            (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (q / d)) ∧
      ((jSelfDualPrimWords 2).card = 2 ∧ (jSelfDualPrimWords 4).card = 4 ∧
        (jSelfDualPrimWords 6).card = 6 ∧ (jSelfDualPrimWords 8).card = 16 ∧
        (jSelfDualPrimWords 10).card = 30 ∧ (jSelfDualPrimWords 12).card = 60 ∧
        (jSelfDualPrimWords 14).card = 126)) ∧
    -- Pillar 2: Odd-prime (p ≥ 3) Kubota-Leopoldt C^ω(ℤ_p) analyticity
    ((∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p →
        ∀ {a : ℤ}, 2 ≤ a → ¬ (p : ℤ) ∣ a →
        ∀ (b : Fin (p - 1) → ℤ),
          (∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r)) →
          ∀ {k : ℕ}, 1 ≤ k →
            ((p - 1) ∣ k →
              mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k ≠ 0 ∧
              padicValRat p (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k) = (k : ℤ) - 1) ∧
            (¬ (p - 1) ∣ k →
              vpGe p (k : ℤ) (mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k))) ∧
      (∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p →
        ∀ {a : ℤ}, 2 ≤ a → ¬ (p : ℤ) ∣ a →
        ∀ (b : Fin (p - 1) → ℤ),
          (∀ r : Fin (p - 1), (p : ℤ) ∣ (a * (r.1 + 1 : ℤ) + b r)) →
          ∀ r : ℝ, 0 ≤ r → r ^ (p - 1) < (p : ℝ) ^ (p - 2) →
            Tendsto (fun k : ℕ =>
              ‖(mahlerDiff (mwKL p (a : ℚ) (fun r => (b r : ℚ))) k : ℚ_[p]) /
                (Nat.factorial k : ℚ_[p])‖ * r ^ k) atTop (nhds 0))) ∧
    -- Pillar 3: Universal odd-a Mahler dichotomy & Volkenborn closed form
    ((∀ {a : ℤ} (ha : Odd a) {n : ℕ}, 2 ≤ n →
        mahlerCoeff (affStep2 a 1 ha (by decide)) n =
          (-1 : ℤ_[2]) ^ (n - 1) * (2 : ℤ_[2]) ^ (n - 2) *
            ((((n : ℤ) * ((a - 1) / 2) + 1 : ℤ) : ℤ_[2]))) ∧
      (∀ {a : ℤ} (ha : Odd a), a % 4 = 1 → ∀ {n : ℕ}, 2 ≤ n →
        ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2)) ∧
      (∀ {a : ℤ} (ha : Odd a), a % 4 = 3 → ∀ {n : ℕ}, 2 ≤ n →
        (‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2) ↔ Even n) ∧
        (Odd n → ‖mahlerCoeff (affStep2 a 1 ha (by decide)) n‖ ≤ (1 / 2 : ℝ) ^ (n - 1))) ∧
      ‖mahlerCoeff (affStep2 11 1 (by decide) (by decide)) 3‖ = (1 / 2 : ℝ) ^ 5 ∧
      (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b) {N : ℕ}, 1 ≤ N →
        volkSum (fun z : ℤ_[2] => (affStep2 a b ha hb z : ℚ_[2])) N =
          ((a + 1 : ℤ) : ℚ_[2]) * (2 : ℚ_[2]) ^ ((N : ℤ) - 3) +
            ((b - 1 : ℤ) : ℚ_[2]) / 4) ∧
      (∀ {a : ℤ} (ha : Odd a),
        HasVolkenbornIntegral (fun z : ℤ_[2] => (affStep2 a 1 ha (by decide) z : ℚ_[2])) 0)) ∧
    -- Pillar 4: Certified mod 3/4/6 biases, 3·Φ mod 2^k uniformity, and 7x+1 survival bracket
    (((terrasModProb 3 0 < terrasModProb 3 2 ∧ terrasModProb 3 2 < terrasModProb 3 1) ∧
      (terrasModProb 4 3 < terrasModProb 4 0 ∧ terrasModProb 4 0 < terrasModProb 4 2 ∧
        terrasModProb 4 2 < terrasModProb 4 1) ∧
      (terrasModProb 6 3 < terrasModProb 6 0 ∧ terrasModProb 6 0 < terrasModProb 6 5 ∧
        terrasModProb 6 5 < terrasModProb 6 4 ∧ terrasModProb 6 4 < terrasModProb 6 2 ∧
        terrasModProb 6 2 < terrasModProb 6 1)) ∧
      (∀ k : ℕ, Function.Bijective (fun r : Fin (2 ^ k) =>
          (⟨threePhiMod k r.1, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) ∧
        (∀ M r : ℕ, r < 2 ^ k →
          ((Finset.Ico (M * 2 ^ k) ((M + 1) * 2 ^ k)).filter (fun n => threePhiMod k n = r)).card = 1)) ∧
      ((29 / 100 : ℝ) < surv7Prob ∧ surv7Prob < (31 / 100 : ℝ) ∧
        surv7Prob ≤ (3 - Real.sqrt 5) / 2)) := by
  refine ⟨⟨fun {_} hp m => card_circBlockCount_eq hp m,
           fun {_} hp => circBlockMean_eq hp,
           circBlockVar_eq,
           fun {_} hm => tendsto_posCircBlock_ratio_betaPoly hm,
           fun {_} hodd => card_jSelfDualPrimWords_odd_eq_zero hodd,
           fun {_} hq => (card_jSelfDualPrimWords_even_moebius hq).2,
           jSelfDualPrimCycles_certified_table⟩,
          ⟨fun {_} _ hp_odd {_} ha ha_ndvd b hb {_} hk =>
             mahlerDiff_mwKL_sharp_clausen_von_staudt hp_odd ha ha_ndvd b hb hk,
           fun {_} _ hp_odd {_} ha ha_ndvd b hb r hr0 hr =>
             (mwKL_amice_analytic hp_odd ha ha_ndvd b hb).2 r hr0 hr⟩,
          ⟨fun {_} ha {_} hn => mahlerCoeff_affStep2_one_exact ha hn,
           mahlerCoeff_affStep2_mod4_dichotomy.1,
           mahlerCoeff_affStep2_mod4_dichotomy.2.1,
           mahlerCoeff_affStep2_mod4_dichotomy.2.2,
           fun {_ _} ha hb {_} hN => volkSum_affStep2_closed_form ha hb hN,
           fun {_} ha => hasVolkenbornIntegral_affStep2_one_zero ha⟩,
          ⟨⟨terrasModProb_mod3_certified.2.2.2,
            terrasModProb_mod4_certified.2.2.2.2,
            terrasModProb_mod6_certified.2.2.2.2.2.2⟩,
           fun k => ⟨(three_mul_phi_mod_two_pow_uniform k).1,
             (three_mul_phi_mod_two_pow_uniform k).2.1⟩,
           seven_survProb_bracket⟩⟩

end MasterCapstone

end CircularMCycleSpectrumAndOddPrimeKubotaLeopoldt

end
