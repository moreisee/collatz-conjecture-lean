module

public import Collatz.FareyCycles
public import Collatz.SturmianCycles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Steiner's 1-Cycle Theorem, Unconditional Infinite Families, and Zero-Orbit Bootstrap

This file formalizes the exact Diophantine theory of Steiner 1-cycles (circuits: all rising steps
precede all falling steps) for the Collatz map, strictly separating unconditional theorems from
conditional theorems parameterized by an explicit linear-form-in-logarithms hypothesis:

1. **Canonical Definition & Compressed-Map Equivalence** (`IsSteinerOneCycle`,
   `isSteinerOneCycle_iff_comp`).
2. **Exact Steiner Equations & Mersenne Multiplier** (`steiner_equations`):
   `n₀ * (2 ^ (m + ℓ) - 3 ^ m) = 3 ^ m - 2 ^ m` and `∃ h, Odd h ∧ n₀ + 1 = h * 2 ^ m ∧
   h * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ ℓ - 1 ∧ 2 ^ ℓ * (2 ^ m - 1) < 3 ^ m`.
3. **Three Unconditional Zero-Baker Infinite Families**:
   - `steiner_coprime`: `Nat.Coprime m ℓ` for every positive Steiner 1-cycle.
   - `twoVal_three_pow_sub_one` & `no_nontrivial_steiner_pow_three`: elementary 2-adic Lifting the
     Exponent lemma eliminating all nontrivial 1-cycles with `h = 3 ^ c` (including pure Mersenne
     1-cycles `n₀ = 2 ^ m - 1`, `c = 0`).
   - `no_steiner_mersenne_prime`: no Steiner 1-cycle exists whenever `2 ^ ℓ - 1` is prime.
4. **Unconditional Zero-Orbit Farey Bootstrap** (`steiner_m_ge_971`):
   every nontrivial 1-cycle satisfies `971 ≤ m` (proved in pure `ℕ` with zero orbit verification).
5. **Conditional Full Steiner Theorem** (`steiner_theorem_of_rhin` + `rhinLogBoundNat_of_real`):
   takes `RhinLogBoundNat` explicitly as a theorem hypothesis (strictly implied by Rhin 1987) and
   proves `(n₀, m, ℓ) = (1, 1, 1)`.
-/

@[expose] public section

/-!
## 1. Canonical Definition and Equivalence with `compStep`
-/

section SteinerDef

/-- A Steiner 1-cycle (circuit) of rising length `m ≥ 1` and falling length `ℓ ≥ 1` starting at
odd `n₀ > 0`: the first `m - 1` Syracuse steps each have valuation `1` (pure rising compressed
steps), and the `m`-th step has valuation `ℓ + 1` returning to `n₀`. -/
def IsSteinerOneCycle (n₀ m ℓ : ℕ) : Prop :=
  0 < n₀ ∧ Odd n₀ ∧ 0 < m ∧ 0 < ℓ ∧
  syracuseIter m n₀ = n₀ ∧
  (∀ j < m - 1, syracuseVal (syracuseIter j n₀) = 1) ∧
  syracuseVal (syracuseIter (m - 1) n₀) = ℓ + 1

private theorem twoVal_mul_pow_two_odd {k x : ℕ} (hodd : x % 2 = 1) :
    twoVal (2 ^ k * x) = k := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact twoVal_odd hodd
  | succ k ih =>
    have hne : 2 ^ (k + 1) * x ≠ 0 := by
      have : 0 < x := by omega
      have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      positivity
    have heven : (2 ^ (k + 1) * x) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
    rw [twoVal_even hne heven]
    have hdiv : 2 ^ (k + 1) * x / 2 = 2 ^ k * x := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv, ih]

private theorem stripTwos_mul_pow_two_odd {k x : ℕ} (hodd : x % 2 = 1) :
    stripTwos (2 ^ k * x) = x := by
  have h1 := twoVal_mul_stripTwos (2 ^ k * x)
  rw [twoVal_mul_pow_two_odd hodd] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h1

private theorem syracuseVal_eq_one_iff_compStep_odd {x : ℕ} (hodd : x % 2 = 1) :
    syracuseVal x = 1 ↔ compStep x % 2 = 1 := by
  have h2comp : 2 * compStep x = 3 * x + 1 := by
    rw [compStep_odd hodd]; omega
  constructor
  · intro hv
    have hmul := syracuseVal_mul_syracuseStep x
    rw [hv, pow_one] at hmul
    have heq : compStep x = syracuseStep x := by omega
    rw [heq]
    exact syracuseStep_mod_two x
  · intro hcomp_odd
    unfold syracuseVal
    rw [← h2comp]
    have h1 : 2 * compStep x = 2 ^ 1 * compStep x := by ring
    rw [h1]
    exact twoVal_mul_pow_two_odd hcomp_odd

private theorem syracuseStep_eq_compStep_of_val_one {x : ℕ} (hodd : x % 2 = 1)
    (hv : syracuseVal x = 1) : syracuseStep x = compStep x := by
  have hmul := syracuseVal_mul_syracuseStep x
  rw [hv, pow_one] at hmul
  rw [compStep_odd hodd]
  omega

/-- Equivalence between `IsSteinerOneCycle n₀ m ℓ` and the compressed-map block definition:
`m` consecutive odd `compStep` iterations followed by `ℓ` consecutive even `compStep` iterations
returning to `n₀`. -/
theorem isSteinerOneCycle_iff_comp {n₀ m ℓ : ℕ} (hn : 0 < n₀) (hm : 0 < m) (hℓ : 0 < ℓ) :
    IsSteinerOneCycle n₀ m ℓ ↔
      compIter (m + ℓ) n₀ = n₀ ∧
      (∀ j < m, compIter j n₀ % 2 = 1) ∧
      (∀ j < ℓ, compIter (m + j) n₀ % 2 = 0) := by
  constructor
  · rintro ⟨_, hodd, _, _, hcyc, hvals, hlast⟩
    have hodd0 : n₀ % 2 = 1 := Nat.odd_iff.mp hodd
    have hprefix : ∀ j ≤ m - 1, compIter j n₀ = syracuseIter j n₀ := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj_lt : j < m - 1 := by omega
        rw [compIter_succ', syracuseIter_succ', ih (by omega)]
        exact (syracuseStep_eq_compStep_of_val_one
          (syracuseIter_mod_two hodd0 j) (hvals j hj_lt)).symm
    have hcomp_m : compIter m n₀ = 2 ^ ℓ * n₀ := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter (m - 1) n₀)
      rw [hlast, ← syracuseIter_succ', ← hm_eq, hcyc, pow_succ', mul_assoc] at hmul
      conv_lhs => rw [hm_eq, compIter_succ', hprefix (m - 1) le_rfl]
      rw [compStep_odd (syracuseIter_mod_two hodd0 (m - 1)), ← hmul]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hfall : ∀ j ≤ ℓ, compIter (m + j) n₀ = 2 ^ (ℓ - j) * n₀ := by
      intro j hj
      induction j with
      | zero => simpa using hcomp_m
      | succ j ih =>
        rw [show m + (j + 1) = (m + j) + 1 by omega, compIter_succ', ih (by omega)]
        have hsub : ℓ - j = (ℓ - (j + 1)) + 1 := by omega
        have heven : (2 ^ (ℓ - j) * n₀) % 2 = 0 := by
          rw [hsub, pow_succ', mul_assoc]
          exact Nat.mul_mod_right 2 _
        rw [compStep_even heven, hsub, pow_succ', mul_assoc]
        exact Nat.mul_div_cancel_left _ (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simpa using hfall ℓ le_rfl
    · intro j hj
      rw [hprefix j (by omega)]
      exact syracuseIter_mod_two hodd0 j
    · intro j hj
      rw [hfall j (le_of_lt hj)]
      have hsub : ℓ - j = (ℓ - j - 1) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
  · rintro ⟨hcomp_cyc, hup, hdown⟩
    have hodd0 : n₀ % 2 = 1 := hup 0 hm
    have hprefix : ∀ j < m, syracuseIter j n₀ = compIter j n₀ ∧
        (j < m - 1 → syracuseVal (syracuseIter j n₀) = 1) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨rfl, fun hlt => ?_⟩
        rw [syracuseIter_zero, syracuseVal_eq_one_iff_compStep_odd hodd0]
        simpa [compIter_succ, compIter_zero] using hup 1 (by omega)
      | succ j ih =>
        rcases ih (by omega) with ⟨heq, hval⟩
        have hv : syracuseVal (syracuseIter j n₀) = 1 := hval (by omega)
        have hstep_eq : syracuseIter (j + 1) n₀ = compIter (j + 1) n₀ := by
          rw [syracuseIter_succ', compIter_succ', heq]
          exact syracuseStep_eq_compStep_of_val_one (hup j (by omega)) (by rwa [← heq])
        refine ⟨hstep_eq, fun hlt => ?_⟩
        rw [hstep_eq, syracuseVal_eq_one_iff_compStep_odd (hup (j + 1) hj)]
        simpa [compIter_succ'] using hup (j + 2) (by omega)
    have hfall_mul : ∀ t ≤ ℓ, 2 ^ t * compIter (m + t) n₀ = compIter m n₀ := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hprev := ih (by omega)
        have heven : compIter (m + t) n₀ % 2 = 0 := hdown t (by omega)
        have hstep : 2 * compIter (m + (t + 1)) n₀ = compIter (m + t) n₀ := by
          rw [show m + (t + 1) = (m + t) + 1 by omega, compIter_succ', compStep_even heven]
          omega
        calc
          2 ^ (t + 1) * compIter (m + (t + 1)) n₀
              = 2 ^ t * (2 * compIter (m + (t + 1)) n₀) := by rw [pow_succ]; ring
          _ = 2 ^ t * compIter (m + t) n₀ := by rw [hstep]
          _ = compIter m n₀ := hprev
    have hcomp_m : 2 * compIter m n₀ = 3 * syracuseIter (m - 1) n₀ + 1 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hlast_eq : syracuseIter (m - 1) n₀ = compIter (m - 1) n₀ := (hprefix (m - 1) (by omega)).1
      conv_lhs => rw [hm_eq, compIter_succ', compStep_odd (hup (m - 1) (by omega))]
      rw [hlast_eq]
      have hodd_last := hup (m - 1) (by omega)
      omega
    have hpow_eq : 3 * syracuseIter (m - 1) n₀ + 1 = 2 ^ (ℓ + 1) * n₀ := by
      have hℓ_mul := hfall_mul ℓ le_rfl
      rw [hcomp_cyc] at hℓ_mul
      calc
        3 * syracuseIter (m - 1) n₀ + 1 = 2 * compIter m n₀ := hcomp_m.symm
        _ = 2 * (2 ^ ℓ * n₀) := by rw [← hℓ_mul]
        _ = 2 ^ (ℓ + 1) * n₀ := by rw [pow_succ']; ring
    have hlast_val : syracuseVal (syracuseIter (m - 1) n₀) = ℓ + 1 := by
      unfold syracuseVal
      rw [hpow_eq]
      exact twoVal_mul_pow_two_odd hodd0
    have hcyc : syracuseIter m n₀ = n₀ := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, syracuseIter_succ']
      unfold syracuseStep
      rw [hpow_eq]
      exact stripTwos_mul_pow_two_odd hodd0
    exact ⟨hn, Nat.odd_iff.mpr hodd0, hm, hℓ, hcyc,
      fun j hj => (hprefix j (by omega)).2 hj, hlast_val⟩

end SteinerDef

/-!
## 2. Exact Steiner Equations and Mersenne Multiplier
-/

section SteinerEquations

private theorem geom_three_two_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ j) = 3 ^ m - 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        (∑ j ∈ Finset.range m, 3 ^ (m - j) * 2 ^ j) =
          3 * ∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hshift, ih]
    have hle : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
    have hle' : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    zify [hle, hle']
    rw [pow_succ', pow_succ']
    ring

/-- **Exact Steiner 1-Cycle Equations & Mersenne Multiplier Identity**:
For any Steiner 1-cycle `(n₀, m, ℓ)`:
- `3 ^ m < 2 ^ (m + ℓ)` and `n₀ * (2 ^ (m + ℓ) - 3 ^ m) = 3 ^ m - 2 ^ m`;
- there exists an odd integer `h ≥ 1` with `n₀ + 1 = h * 2 ^ m`,
  `h * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ ℓ - 1`, `2 ^ ℓ * n₀ = h * 3 ^ m - 1`,
  `2 ^ ℓ * (2 ^ m - 1) < 3 ^ m`, and `(2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 3 ^ m`. -/
theorem steiner_equations {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    3 ^ m < 2 ^ (m + ℓ) ∧
    n₀ * (2 ^ (m + ℓ) - 3 ^ m) = 3 ^ m - 2 ^ m ∧
    ∃ h : ℕ, 0 < h ∧ Odd h ∧ n₀ + 1 = h * 2 ^ m ∧
      h * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ ℓ - 1 ∧
      2 ^ ℓ * n₀ = h * 3 ^ m - 1 ∧
      2 ^ ℓ * (2 ^ m - 1) < 3 ^ m ∧
      (2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 3 ^ m := by
  rcases hcyc with ⟨hn, hodd, hm, hℓ, hiter, hvals, hlast⟩
  have hexp_pre : ∀ j ≤ m - 1, syracuseExpSum j n₀ = j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [syracuseExpSum, ih (by omega), hvals j (by omega)]
  have hexp_m : syracuseExpSum m n₀ = m + ℓ := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, syracuseExpSum, hexp_pre (m - 1) le_rfl, hlast]
    omega
  have hnum_m : syracuseNum m n₀ = 3 ^ m - 2 ^ m := by
    rw [syracuseNum_eq_sum]
    calc
      (∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ syracuseExpSum j n₀)
          = ∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hexp_pre j (by have := Finset.mem_range.mp hj; omega)]
      _ = 3 ^ m - 2 ^ m := geom_three_two_sum m
  have hbase := syracuse_cycle_equation hn hodd hm hiter
  rw [hexp_m, hnum_m] at hbase
  rcases hbase with ⟨hpow, heq⟩
  -- Mersenne multiplier identity: `(n₀ + 1) * (2^(m+ℓ) - 3^m) = 2^m * (2^ℓ - 1)`.
  have hmers : (n₀ + 1) * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ m * (2 ^ ℓ - 1) := by
    have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    zify [le_of_lt hpow, h23, h1] at heq ⊢
    rw [pow_add] at heq ⊢
    linarith
  have hD_odd : (2 ^ (m + ℓ) - 3 ^ m) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (m + ℓ) := dvd_pow_self 2 (by omega)
    have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ]; omega
    have h3 := h3odd m
    omega
  have hcop : Nat.Coprime (2 ^ m) (2 ^ (m + ℓ) - 3 ^ m) := by
    apply Nat.Coprime.pow_left m
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hD_odd
  have hdvd : 2 ^ m ∣ (n₀ + 1) := by
    have hdvd_prod : 2 ^ m ∣ (n₀ + 1) * (2 ^ (m + ℓ) - 3 ^ m) := ⟨2 ^ ℓ - 1, hmers⟩
    exact hcop.dvd_of_dvd_mul_right hdvd_prod
  rcases hdvd with ⟨h, hh_eq⟩
  have hh_eq' : n₀ + 1 = h * 2 ^ m := by rw [hh_eq, mul_comm]
  have hh_pos : 0 < h := by
    by_contra h0
    have : h = 0 := by omega
    rw [this, zero_mul] at hh_eq'
    omega
  have hh_mul : h * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ ℓ - 1 := by
    have h1 : 2 ^ m * (h * (2 ^ (m + ℓ) - 3 ^ m)) = 2 ^ m * (2 ^ ℓ - 1) := by
      calc
        2 ^ m * (h * (2 ^ (m + ℓ) - 3 ^ m)) = (h * 2 ^ m) * (2 ^ (m + ℓ) - 3 ^ m) := by ring
        _ = (n₀ + 1) * (2 ^ (m + ℓ) - 3 ^ m) := by rw [← hh_eq']
        _ = 2 ^ m * (2 ^ ℓ - 1) := hmers
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) h1
  have h2l_odd : (2 ^ ℓ - 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ ℓ := dvd_pow_self 2 (by omega)
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  have hh_odd : Odd h := by
    rw [Nat.odd_iff]
    by_contra hne
    have heven : h % 2 = 0 := by omega
    have hprod_ev : (h * (2 ^ (m + ℓ) - 3 ^ m)) % 2 = 0 := by
      rw [Nat.mul_mod, heven]
      simp
    rw [hh_mul] at hprod_ev
    omega
  have h2l_n0 : 2 ^ ℓ * n₀ = h * 3 ^ m - 1 := by
    have h1 : 1 ≤ h * 3 ^ m := Nat.mul_pos hh_pos (Nat.pow_pos (by omega))
    have h2l1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    zify [le_of_lt hpow, h2l1, h1] at hh_mul hh_eq' ⊢
    rw [pow_add] at hh_mul
    nlinarith
  have hD_lt : 2 ^ (m + ℓ) - 3 ^ m < 2 ^ ℓ := by
    have hle : 2 ^ (m + ℓ) - 3 ^ m ≤ h * (2 ^ (m + ℓ) - 3 ^ m) :=
      Nat.le_mul_of_pos_left _ hh_pos
    have h2l1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  have hsand1 : 2 ^ ℓ * (2 ^ m - 1) < 3 ^ m := by
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    zify [le_of_lt hpow, h2m1] at hD_lt ⊢
    rw [pow_add] at hD_lt
    linarith
  have hsand2 : (2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 3 ^ m := by
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hmul : 2 ^ m * (2 ^ (m + ℓ) - 3 ^ m) < 2 ^ m * 2 ^ ℓ :=
      Nat.mul_lt_mul_of_pos_left hD_lt (Nat.two_pow_pos m)
    zify [le_of_lt hpow, h2m1] at hmul ⊢
    rw [pow_add] at hmul ⊢
    linarith
  exact ⟨hpow, heq, h, hh_pos, hh_odd, hh_eq', hh_mul, h2l_n0, hsand1, hsand2⟩

end SteinerEquations

/-!
## 3. Three Unconditional Zero-Baker Infinite Families
-/

section ZeroBakerFamilies

private theorem geom_diff_identity {d a b : ℕ} (hab : b ≤ a) :
    (∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) * (a - b) + b ^ d = a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hG : (∑ q ∈ Finset.range (d + 1), b ^ (d + 1 - 1 - q) * a ^ q) =
        b * (∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) + a ^ d := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      have hq_lt : q < d := Finset.mem_range.mp hq
      have hexp : d - q = (d - 1 - q) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hG, add_mul, mul_assoc, pow_succ' b d]
    have h1 : b * ((∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) * (a - b)) + b * b ^ d =
        b * a ^ d := by
      rw [← mul_add, ih]
    have h2 : a ^ d * (a - b) + b * a ^ d = a ^ (d + 1) := by
      zify [hab]
      rw [pow_succ]
      ring
    omega

/-- **Unconditional Infinite Family 1 (Zero Baker)**:
Every positive Steiner 1-cycle satisfies `Nat.Coprime m ℓ`. -/
theorem steiner_coprime {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    Nat.Coprime m ℓ := by
  rcases steiner_equations hcyc with ⟨hpow, _, _, _, _, _, _, _, hsand1, _⟩
  have hm : 0 < m := hcyc.2.2.1
  have hℓ : 0 < ℓ := hcyc.2.2.2.1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set d := Nat.gcd m ℓ
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left ℓ hm
  have hd_ge2 : 2 ≤ d := by omega
  set r := m / d
  set t := ℓ / d
  have hm_eq : m = d * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ)).symm
  have hℓ_eq : ℓ = d * t := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m ℓ)).symm
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hm_eq ▸ hm)
  have ht_pos : 0 < t := Nat.pos_of_mul_pos_left (hℓ_eq ▸ hℓ)
  have hpow_rt : 3 ^ r < 2 ^ (r + t) := by
    by_contra hle
    push Not at hle
    have hd_pow : (2 ^ (r + t)) ^ d ≤ (3 ^ r) ^ d := Nat.pow_le_pow_left hle d
    have h1 : (2 ^ (r + t)) ^ d = 2 ^ (m + ℓ) := by
      rw [← pow_mul, hm_eq, hℓ_eq]
      congr 1; ring
    have h2 : (3 ^ r) ^ d = 3 ^ m := by
      rw [← pow_mul, mul_comm, ← hm_eq]
    rw [h1, h2] at hd_pow
    omega
  have hgeom := geom_diff_identity (d := d) (a := 2 ^ (r + t)) (b := 3 ^ r) (le_of_lt hpow_rt)
  have h1 : (2 ^ (r + t)) ^ d = 2 ^ (m + ℓ) := by
    rw [← pow_mul, hm_eq, hℓ_eq]; congr 1; ring
  have h2 : (3 ^ r) ^ d = 3 ^ m := by rw [← pow_mul, mul_comm, ← hm_eq]
  rw [h1, h2] at hgeom
  have hD_eq : 2 ^ (m + ℓ) - 3 ^ m =
      (∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ (r + t)) ^ q) *
        (2 ^ (r + t) - 3 ^ r) := (Nat.eq_sub_of_add_eq hgeom).symm
  have hterm_le : (2 ^ (r + t)) ^ (d - 1) ≤
      ∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ (r + t)) ^ q := by
    have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun q => (3 ^ r) ^ (d - 1 - q) * (2 ^ (r + t)) ^ q)
      (fun _ _ => Nat.zero_le _) hmem
    simpa [Nat.sub_self] using hle
  have hD_ge : 2 ^ ((d - 1) * (r + t)) ≤ 2 ^ (m + ℓ) - 3 ^ m := by
    rw [hD_eq]
    calc
      2 ^ ((d - 1) * (r + t)) = (2 ^ (r + t)) ^ (d - 1) := by rw [← pow_mul, mul_comm]
      _ ≤ (∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ (r + t)) ^ q) * 1 := by
            rw [mul_one]; exact hterm_le
      _ ≤ (∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ (r + t)) ^ q) *
            (2 ^ (r + t) - 3 ^ r) := Nat.mul_le_mul_left _ (by omega)
  have hD_lt : 2 ^ (m + ℓ) - 3 ^ m < 2 ^ ℓ := by
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    zify [le_of_lt hpow, h2m1] at hsand1 ⊢
    rw [pow_add]
    linarith
  have hpow_lt : 2 ^ ((d - 1) * (r + t)) < 2 ^ ℓ := lt_of_le_of_lt hD_ge hD_lt
  have hexp_lt : (d - 1) * (r + t) < ℓ :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  rw [hℓ_eq] at hexp_lt
  have hr_lt_t : r + 1 ≤ t := by
    zify [show 1 ≤ d by omega] at hexp_lt
    nlinarith
  -- Since `t ≥ r + 1`, `2 ^ (d * t) * (2 ^ (d * r) - 1) > 3 ^ (d * r)`, contradicting `hsand1`!
  have h2m_half : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm1, pow_succ']
    have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  have h2l_ge : 2 ^ (d + m) ≤ 2 ^ ℓ := by
    apply Nat.pow_le_pow_right (by omega)
    rw [hℓ_eq, hm_eq]
    nlinarith
  have hcontra : 3 ^ m < 2 ^ ℓ * (2 ^ m - 1) := by
    have h4gt3 : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
    have h4eq : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hexp_ge : 2 * m ≤ (d + m) + (m - 1) := by omega
    calc
      3 ^ m < 4 ^ m := h4gt3
      _ = 2 ^ (2 * m) := h4eq
      _ ≤ 2 ^ ((d + m) + (m - 1)) := Nat.pow_le_pow_right (by omega) hexp_ge
      _ = 2 ^ (d + m) * 2 ^ (m - 1) := pow_add 2 _ _
      _ ≤ 2 ^ ℓ * (2 ^ m - 1) := Nat.mul_le_mul h2l_ge h2m_half
  omega

private theorem twoVal_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoVal (a * b) = twoVal a + twoVal b := by
  rw [twoVal_eq_factorization, twoVal_eq_factorization, twoVal_eq_factorization,
    Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]

private theorem three_pow_odd_mod_eight (t : ℕ) : 3 ^ (2 * t + 1) % 8 = 3 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 3 ^ (2 * (t + 1) + 1) = 9 * 3 ^ (2 * t + 1) := by ring
    rw [h]; omega

private theorem three_pow_even_mod_four (t : ℕ) : 3 ^ (2 * t) % 4 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 3 ^ (2 * (t + 1)) = 9 * 3 ^ (2 * t) := by ring
    rw [h]; omega

private theorem twoVal_of_mod_four_eq_two {x : ℕ} (h : x % 4 = 2) : twoVal x = 1 := by
  have hne : x ≠ 0 := by omega
  have hev : x % 2 = 0 := by omega
  rw [twoVal_even hne hev, twoVal_odd (by omega)]

private theorem twoVal_of_mod_eight_eq_four {x : ℕ} (h : x % 8 = 4) : twoVal x = 2 := by
  have hne : x ≠ 0 := by omega
  have hev : x % 2 = 0 := by omega
  rw [twoVal_even hne hev, twoVal_of_mod_four_eq_two (by omega)]

/-- **Elementary 2-adic Lifting the Exponent Lemma for `3 ^ M - 1`**:
- if `Odd M`, `twoVal (3 ^ M - 1) = 1`;
- if `Even M` (`M > 0`), `twoVal (3 ^ M - 1) = 2 + twoVal M`. -/
theorem twoVal_three_pow_sub_one {M : ℕ} (hM : 0 < M) :
    (Odd M → twoVal (3 ^ M - 1) = 1) ∧
    (Even M → twoVal (3 ^ M - 1) = 2 + twoVal M) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    constructor
    · rintro ⟨t, rfl⟩
      have h8 := three_pow_odd_mod_eight t
      have hge : 1 ≤ 3 ^ (2 * t + 1) := Nat.one_le_pow _ _ (by omega)
      set N := 3 ^ (2 * t + 1)
      exact twoVal_of_mod_four_eq_two (by omega)
    · intro hEv
      rcases hEv with ⟨r, rfl⟩
      have hr_pos : 0 < r := by omega
      have hr_lt : r < r + r := by omega
      have hfac : 3 ^ (r + r) - 1 = (3 ^ r - 1) * (3 ^ r + 1) := by
        have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ 3 ^ (r + r) := Nat.one_le_pow _ _ (by omega)
        zify [h1, h2]
        rw [pow_add]
        ring
      have h3r_gt1 : 1 < 3 ^ r := by
        calc
          1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
      have h2r : twoVal (r + r) = twoVal r + 1 := by
        rw [show r + r = 2 * r by ring]
        rw [twoVal_even (by omega) (by omega)]
        have : 2 * r / 2 = r := by omega
        rw [this]
      rw [hfac, twoVal_mul (by omega) (by omega), h2r]
      rcases Nat.even_or_odd r with hr_ev | hr_odd
      · have hih_ev := (ih r hr_lt hr_pos).2 hr_ev
        rcases hr_ev with ⟨t, rfl⟩
        have h4 := three_pow_even_mod_four t
        rw [show t + t = 2 * t by ring] at hih_ev ⊢
        have hv_plus : twoVal (3 ^ (2 * t) + 1) = 1 := twoVal_of_mod_four_eq_two (by omega)
        rw [hih_ev, hv_plus]
        omega
      · have hih_odd := (ih r hr_lt hr_pos).1 hr_odd
        have hvr0 : twoVal r = 0 := twoVal_odd (Nat.odd_iff.mp hr_odd)
        rcases hr_odd with ⟨t, rfl⟩
        have h8 := three_pow_odd_mod_eight t
        have hv_plus : twoVal (3 ^ (2 * t + 1) + 1) = 2 := twoVal_of_mod_eight_eq_four (by omega)
        rw [hih_odd, hv_plus, hvr0]

private theorem two_pow_le_of_dvd_twoVal {ℓ x : ℕ} (hx : 0 < x) (hdvd : 2 ^ ℓ ∣ x) :
    ℓ ≤ twoVal x := by
  have hfac : 2 ^ ℓ ∣ 2 ^ twoVal x * stripTwos x := by rwa [twoVal_mul_stripTwos]
  have hcop : Nat.Coprime (2 ^ ℓ) (stripTwos x) := by
    apply Nat.Coprime.pow_left ℓ
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr (stripTwos_mod_two hx)
  have hdvd2 : 2 ^ ℓ ∣ 2 ^ twoVal x := hcop.dvd_of_dvd_mul_right hfac
  have hle : 2 ^ ℓ ≤ 2 ^ twoVal x := Nat.le_of_dvd (Nat.two_pow_pos _) hdvd2
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

private theorem no_steiner_at_m {m L : ℕ}
    (hlow : 2 ^ (m + L) ≤ 3 ^ m) (hhigh : 3 ^ m ≤ 2 ^ (L + 1) * (2 ^ m - 1)) :
    ∀ ℓ : ℕ, ¬ (2 ^ ℓ * (2 ^ m - 1) < 3 ^ m ∧ 3 ^ m < 2 ^ (m + ℓ)) := by
  intro ℓ ⟨h1, h2⟩
  by_cases hle : ℓ ≤ L
  · have : 2 ^ (m + ℓ) ≤ 2 ^ (m + L) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hge : L + 1 ≤ ℓ := by omega
    have : 2 ^ (L + 1) * (2 ^ m - 1) ≤ 2 ^ ℓ * (2 ^ m - 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hge)
    omega

private theorem eight_mul_two_pow_le_three_pow : ∀ m, 12 ≤ m → 8 * m * 2 ^ m ≤ 3 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc
      8 * (m + 1) * 2 ^ (m + 1) = 16 * (m + 1) * 2 ^ m := by rw [pow_succ]; ring
      _ ≤ 24 * m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (8 * m * 2 ^ m) := by ring
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by rw [pow_succ']

private theorem steiner_no_small_m {m ℓ : ℕ} (hm2 : 2 ≤ m) (hm11 : m ≤ 11)
    (h1 : 2 ^ ℓ * (2 ^ m - 1) < 3 ^ m) (h2 : 3 ^ m < 2 ^ (m + ℓ)) : False := by
  have hcases :
      m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_steiner_at_m (L := 1) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 1) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 2) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 2) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 3) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 4) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 4) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 5) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 5) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩
  · exact no_steiner_at_m (L := 6) (by norm_num) (by norm_num) ℓ ⟨h1, h2⟩

private theorem steiner_m_eq_one {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm1 : m = 1) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1 := by
  subst hm1
  rcases steiner_equations hcyc with ⟨hpow, heq, _, _, _, _, _, _, hsand1, _⟩
  have hℓ : 0 < ℓ := hcyc.2.2.2.1
  have hℓ_lt2 : ℓ < 2 := by
    by_contra hge2
    push Not at hge2
    have h4 : 4 ≤ 2 ^ ℓ := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hge2
    simp at hsand1
    omega
  have hℓ1 : ℓ = 1 := by omega
  subst hℓ1
  norm_num at heq
  exact ⟨heq, rfl, rfl⟩

/-- **Unconditional Infinite Family 2 (Zero Baker)**:
No nontrivial Steiner 1-cycle has multiplier `h = 3 ^ c` (i.e. `n₀ + 1 = 3 ^ c * 2 ^ m`);
in particular (`c = 0`), no nontrivial pure-Mersenne 1-cycle (`n₀ = 2 ^ m - 1`) exists. -/
theorem no_nontrivial_steiner_pow_three {n₀ m ℓ c : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) (hmult : n₀ + 1 = 3 ^ c * 2 ^ m) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1 := by
  have hm_pos : 0 < m := hcyc.2.2.1
  by_cases hm1 : m = 1
  · exact steiner_m_eq_one hcyc hm1
  · exfalso
    have hm2 : 2 ≤ m := by omega
    rcases steiner_equations hcyc with
      ⟨hpow, _, h, _, _, hh_eq, hh_mul, h2l_n0, hsand1, _⟩
    have hh_c : h = 3 ^ c := by
      have : h * 2 ^ m = 3 ^ c * 2 ^ m := hh_eq.symm.trans hmult
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) this
    rw [hh_c, ← pow_add] at h2l_n0
    have hpos3 : 0 < 3 ^ (c + m) - 1 := by
      have : 1 < 3 ^ (c + m) := by
        calc
          1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (c + m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdvd : 2 ^ ℓ ∣ (3 ^ (c + m) - 1) := ⟨n₀, h2l_n0.symm⟩
    have hℓ_le : ℓ ≤ twoVal (3 ^ (c + m) - 1) := two_pow_le_of_dvd_twoVal hpos3 hdvd
    rcases Nat.even_or_odd (c + m) with hEv | hOdd
    · have hlte := (twoVal_three_pow_sub_one (by omega)).2 hEv
      rw [hlte] at hℓ_le
      have h2l_le : 2 ^ ℓ ≤ 4 * (c + m) := by
        have hv_le : 2 ^ twoVal (c + m) ≤ c + m := by
          have h1 := twoVal_mul_stripTwos (c + m)
          have hst : 1 ≤ stripTwos (c + m) := stripTwos_pos (by omega)
          calc
            2 ^ twoVal (c + m) = 2 ^ twoVal (c + m) * 1 := (mul_one _).symm
            _ ≤ 2 ^ twoVal (c + m) * stripTwos (c + m) := Nat.mul_le_mul_left _ hst
            _ = c + m := h1
        calc
          2 ^ ℓ ≤ 2 ^ (2 + twoVal (c + m)) := Nat.pow_le_pow_right (by omega) hℓ_le
          _ = 4 * 2 ^ twoVal (c + m) := by rw [pow_add]; norm_num
          _ ≤ 4 * (c + m) := Nat.mul_le_mul_left 4 hv_le
      -- Show `c < m` from `3 * 3^c ≤ (2^m - 1) * h < (2^m - 1) * 2^ℓ < 3^m`.
      have hc_lt_m : c < m := by
        have h3c_lt : 3 ^ c < 2 ^ ℓ := by
          have h1 : 3 ^ c ≤ 2 ^ ℓ - 1 := by
            rw [← hh_c, ← hh_mul]
            exact Nat.le_mul_of_pos_right h (by omega)
          have h2l1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          omega
        have h2m_ge3 : 3 ≤ 2 ^ m - 1 := by
          have : 4 ≤ 2 ^ m := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
          omega
        have hpow_lt : 3 ^ (c + 1) < 3 ^ m := by
          calc
            3 ^ (c + 1) = 3 ^ c * 3 := by rw [pow_succ]
            _ < 2 ^ ℓ * 3 := Nat.mul_lt_mul_of_pos_right h3c_lt (by omega)
            _ ≤ 2 ^ ℓ * (2 ^ m - 1) := Nat.mul_le_mul_left _ h2m_ge3
            _ < 3 ^ m := hsand1
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp hpow_lt
        omega
      have h3m_lt : 3 ^ m < 8 * m * 2 ^ m := by
        calc
          3 ^ m < 2 ^ (m + ℓ) := hpow
          _ = 2 ^ ℓ * 2 ^ m := by rw [pow_add, mul_comm]
          _ ≤ 4 * (c + m) * 2 ^ m := Nat.mul_le_mul_right _ h2l_le
          _ < 8 * m * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos m)
      by_cases hm12 : 12 ≤ m
      · have hge := eight_mul_two_pow_le_three_pow m hm12
        omega
      · exact steiner_no_small_m hm2 (by omega) hsand1 hpow
    · have hlte := (twoVal_three_pow_sub_one (by omega)).1 hOdd
      rw [hlte] at hℓ_le
      have hℓ1 : ℓ = 1 := by have := hcyc.2.2.2.1; omega
      subst hℓ1
      -- For `m ≥ 2`, `2 ^ (m + 1) < 3 ^ m`, contradicting `hpow`!
      have h23 : ∀ k, 2 ≤ k → 2 ^ (k + 1) < 3 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k _ ih =>
          calc
            2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
            _ < 2 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
            _ = 3 ^ (k + 1) := by rw [pow_succ']
      have := h23 m hm2
      omega

/-- **Unconditional Infinite Family 3 (Zero Baker)**:
No Steiner 1-cycle exists whenever `2 ^ ℓ - 1` is prime (any Mersenne-prime falling length). -/
theorem no_steiner_mersenne_prime {n₀ m ℓ : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) (hprime : Nat.Prime (2 ^ ℓ - 1)) : False := by
  rcases steiner_equations hcyc with ⟨hpow, _, h, _, _, hh_eq, hh_mul, _, _, _⟩
  have hdvd : (2 ^ (m + ℓ) - 3 ^ m) ∣ (2 ^ ℓ - 1) := ⟨h, by rw [mul_comm, hh_mul]⟩
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with hD1 | hDself
  · have h2eq : 2 ^ (m + ℓ) = 3 ^ m + 1 := by omega
    have hsol := two_pow_sub_three_pow_eq_one hcyc.2.2.1 h2eq
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    exact hprime.ne_one (by norm_num)
  · have hh1 : h = 1 := by
      have hpos : 0 < 2 ^ ℓ - 1 := hprime.pos
      have : h * (2 ^ ℓ - 1) = 1 * (2 ^ ℓ - 1) := by rw [← hDself, hh_mul, one_mul, hDself]
      exact Nat.eq_of_mul_eq_mul_right hpos this
    have hmult : n₀ + 1 = 3 ^ 0 * 2 ^ m := by simpa [hh1] using hh_eq
    have htriv := no_nontrivial_steiner_pow_three hcyc hmult
    rw [htriv.2.2] at hprime
    exact hprime.ne_one (by norm_num)

end ZeroBakerFamilies

/-!
## 4. Unconditional Zero-Orbit Pure-ℕ Farey Bootstrap (`m ≥ 971`)
-/

section ZeroOrbitBootstrap

private theorem steiner_farey_step_pow {m S p₀ q₀ p₁ q₁ M : ℕ}
    (hm : 0 < m) (hM_pos : 0 < M) (hM : M ≤ m) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hpow : 3 ^ m < 2 ^ S) (hsand : 2 ^ S * (2 ^ m - 1) < 3 ^ m * 2 ^ m)
    (hthresh : (3 ^ q₁) ^ M * (2 ^ M) ^ q₁ ≤ (2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ m = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀ := by
  have h1 : m * p₀ < S * q₀ := by
    have hlt1 : (2 ^ p₀) ^ m < (3 ^ q₀) ^ m := Nat.pow_lt_pow_left hlow (by omega)
    have hlt2 : (3 ^ m) ^ q₀ < (2 ^ S) ^ q₀ := Nat.pow_lt_pow_left hpow (by omega)
    have hpow_lt : 2 ^ (m * p₀) < 2 ^ (S * q₀) := by
      calc
        2 ^ (m * p₀) = (2 ^ p₀) ^ m := by rw [← pow_mul, mul_comm]
        _ < (3 ^ q₀) ^ m := hlt1
        _ = (3 ^ m) ^ q₀ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ S) ^ q₀ := hlt2
        _ = 2 ^ (S * q₀) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  have h2 : S * q₁ < m * p₁ := by
    by_contra hle
    push Not at hle
    have h2pow : (2 ^ p₁) ^ m ≤ (2 ^ S) ^ q₁ := by
      rw [← pow_mul, ← pow_mul, mul_comm p₁ m]
      exact Nat.pow_le_pow_right (by omega) hle
    have hsand_q1 : (2 ^ S * (2 ^ m - 1)) ^ q₁ < (3 ^ m * 2 ^ m) ^ q₁ :=
      Nat.pow_lt_pow_left hsand (by omega)
    have hlt_m : (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ < (3 ^ q₁) ^ m * (2 ^ m) ^ q₁ := by
      calc
        (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ ≤ (2 ^ S) ^ q₁ * (2 ^ m - 1) ^ q₁ :=
          Nat.mul_le_mul_right _ h2pow
        _ = (2 ^ S * (2 ^ m - 1)) ^ q₁ := (mul_pow _ _ _).symm
        _ < (3 ^ m * 2 ^ m) ^ q₁ := hsand_q1
        _ = (3 ^ q₁) ^ m * (2 ^ m) ^ q₁ := by
            rw [mul_pow, ← pow_mul 3 m q₁, mul_comm m q₁, pow_mul 3 q₁ m]
    -- Monotonicity from `M` to `m`:
    have hmono1 : (3 ^ q₁) ^ m * (2 ^ p₁) ^ M ≤ (2 ^ p₁) ^ m * (3 ^ q₁) ^ M := by
      have hsplit : M + (m - M) = m := Nat.add_sub_cancel' hM
      have hpow_diff : (3 ^ q₁) ^ (m - M) ≤ (2 ^ p₁) ^ (m - M) :=
        Nat.pow_le_pow_left (le_of_lt hhigh) _
      have h3m : (3 ^ q₁) ^ m = (3 ^ q₁) ^ M * (3 ^ q₁) ^ (m - M) := by
        nth_rw 1 [← hsplit]; exact pow_add _ _ _
      have h2m : (2 ^ p₁) ^ m = (2 ^ p₁) ^ M * (2 ^ p₁) ^ (m - M) := by
        nth_rw 1 [← hsplit]; exact pow_add _ _ _
      rw [h3m, h2m]
      calc
        (3 ^ q₁) ^ M * (3 ^ q₁) ^ (m - M) * (2 ^ p₁) ^ M
            = ((3 ^ q₁) ^ M * (2 ^ p₁) ^ M) * (3 ^ q₁) ^ (m - M) := by ring
        _ ≤ ((3 ^ q₁) ^ M * (2 ^ p₁) ^ M) * (2 ^ p₁) ^ (m - M) :=
            Nat.mul_le_mul_left _ hpow_diff
        _ = (2 ^ p₁) ^ M * (2 ^ p₁) ^ (m - M) * (3 ^ q₁) ^ M := by ring
    have hmono2 : (2 ^ M - 1) * 2 ^ m ≤ (2 ^ m - 1) * 2 ^ M := by
      have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hle2 : 2 ^ M ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hM
      zify [h2M, h2m]
      linarith
    have hmono2_q1 : (2 ^ M - 1) ^ q₁ * (2 ^ m) ^ q₁ ≤ (2 ^ m - 1) ^ q₁ * (2 ^ M) ^ q₁ := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hmono2 q₁
    have hpos_factor : 0 < (2 ^ p₁) ^ M * (2 ^ M) ^ q₁ * (2 ^ M - 1) ^ q₁ := by
      have h2M_gt1 : 1 < 2 ^ M := by
        calc
          1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM_pos
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (Nat.two_pow_pos _)))
        (Nat.pow_pos (by omega))
    have hcontra :
        (3 ^ q₁) ^ m * (2 ^ m) ^ q₁ * ((2 ^ p₁) ^ M * (2 ^ M) ^ q₁ * (2 ^ M - 1) ^ q₁) ≤
          (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ * ((2 ^ p₁) ^ M * (2 ^ M) ^ q₁ * (2 ^ M - 1) ^ q₁) := by
      calc
        (3 ^ q₁) ^ m * (2 ^ m) ^ q₁ * ((2 ^ p₁) ^ M * (2 ^ M) ^ q₁ * (2 ^ M - 1) ^ q₁)
            = ((3 ^ q₁) ^ m * (2 ^ p₁) ^ M) * ((2 ^ M - 1) ^ q₁ * (2 ^ m) ^ q₁) * (2 ^ M) ^ q₁ := by
              ring
        _ ≤ ((2 ^ p₁) ^ m * (3 ^ q₁) ^ M) * ((2 ^ m - 1) ^ q₁ * (2 ^ M) ^ q₁) * (2 ^ M) ^ q₁ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hmono1 hmono2_q1)
        _ = (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ * (2 ^ M) ^ q₁ * ((3 ^ q₁) ^ M * (2 ^ M) ^ q₁) := by
              ring
        _ ≤ (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ * (2 ^ M) ^ q₁ * ((2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁) :=
              Nat.mul_le_mul_left _ hthresh
        _ = (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ * ((2 ^ p₁) ^ M * (2 ^ M) ^ q₁ * (2 ^ M - 1) ^ q₁) := by
              ring
    have hge_m : (3 ^ q₁) ^ m * (2 ^ m) ^ q₁ ≤ (2 ^ p₁) ^ m * (2 ^ m - 1) ^ q₁ :=
      Nat.le_of_mul_le_mul_right hcontra hpos_factor
    omega
  refine ⟨S * q₀ - m * p₀, m * p₁ - S * q₁, by omega, by omega, ?_, ?_⟩
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith
  · zify [le_of_lt h1, le_of_lt h2] at hdet ⊢
    nlinarith

/-- Bernoulli-accelerated Farey step avoiding large powers `(2^M - 1)^q₁`:
a single small check `q₁ * 2 ^ p₁ ≤ 2 ^ M * (2 ^ p₁ - 3 ^ q₁)` suffices! -/
private theorem steiner_farey_step_bernoulli {m S p₀ q₀ p₁ q₁ M : ℕ}
    (hm : 0 < m) (hM_pos : 0 < M) (hM : M ≤ m) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hpow : 3 ^ m < 2 ^ S) (hsand : 2 ^ S * (2 ^ m - 1) < 3 ^ m * 2 ^ m)
    (hsmall : q₁ * 2 ^ p₁ ≤ 2 ^ M * (2 ^ p₁ - 3 ^ q₁)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ m = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀ := by
  -- First show `3 ^ q₁ * (2 ^ M) ^ q₁ ≤ 2 ^ p₁ * (2 ^ M - 1) ^ q₁` via `nat_bernoulli_sub`.
  have hbern := nat_bernoulli_sub (m := 2 ^ M) (k := q₁) Nat.one_le_two_pow hq₁
  have hq1_le_2M : q₁ ≤ 2 ^ M := by
    have hlt : 0 < 2 ^ p₁ - 3 ^ q₁ := by omega
    have h1 : q₁ * 2 ^ p₁ ≤ 2 ^ M * 2 ^ p₁ :=
      le_trans hsmall (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos p₁)
  have hbern_sub : (2 ^ M - q₁) * (2 ^ M) ^ q₁ ≤ 2 ^ M * (2 ^ M - 1) ^ q₁ := by
    have hsplit : (2 ^ M - q₁) * (2 ^ M) ^ q₁ + q₁ * (2 ^ M) ^ q₁ = (2 ^ M) ^ (q₁ + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le_2M, pow_succ']
    omega
  have h2M_3q : 2 ^ M * 3 ^ q₁ ≤ 2 ^ p₁ * (2 ^ M - q₁) := by
    zify [le_of_lt hhigh, hq1_le_2M] at hsmall ⊢
    linarith
  have hexp1 : 3 ^ q₁ * (2 ^ M) ^ q₁ ≤ 2 ^ p₁ * (2 ^ M - 1) ^ q₁ := by
    have hmul : 2 ^ M * (3 ^ q₁ * (2 ^ M) ^ q₁) ≤ 2 ^ M * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := by
      calc
        2 ^ M * (3 ^ q₁ * (2 ^ M) ^ q₁) = (2 ^ M * 3 ^ q₁) * (2 ^ M) ^ q₁ := by ring
        _ ≤ (2 ^ p₁ * (2 ^ M - q₁)) * (2 ^ M) ^ q₁ := Nat.mul_le_mul_right _ h2M_3q
        _ = 2 ^ p₁ * ((2 ^ M - q₁) * (2 ^ M) ^ q₁) := by ring
        _ ≤ 2 ^ p₁ * (2 ^ M * (2 ^ M - 1) ^ q₁) := Nat.mul_le_mul_left _ hbern_sub
        _ = 2 ^ M * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos M)
  have hthresh : (3 ^ q₁) ^ M * (2 ^ M) ^ q₁ ≤ (2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁ := by
    have hM1 : M = (M - 1) + 1 := by omega
    have hpow_le : (3 ^ q₁) ^ (M - 1) ≤ (2 ^ p₁) ^ (M - 1) :=
      Nat.pow_le_pow_left (le_of_lt hhigh) _
    have h3M : (3 ^ q₁) ^ M = (3 ^ q₁) ^ (M - 1) * 3 ^ q₁ := by
      nth_rw 1 [hM1]; exact pow_succ _ _
    have h2M : (2 ^ p₁) ^ M = (2 ^ p₁) ^ (M - 1) * 2 ^ p₁ := by
      nth_rw 1 [hM1]; exact pow_succ _ _
    rw [h3M, h2M]
    calc
      (3 ^ q₁) ^ (M - 1) * 3 ^ q₁ * (2 ^ M) ^ q₁
          = (3 ^ q₁) ^ (M - 1) * (3 ^ q₁ * (2 ^ M) ^ q₁) := by ring
      _ ≤ (2 ^ p₁) ^ (M - 1) * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := Nat.mul_le_mul hpow_le hexp1
      _ = (2 ^ p₁) ^ (M - 1) * 2 ^ p₁ * (2 ^ M - 1) ^ q₁ := by ring
  exact steiner_farey_step_pow hm hM_pos hM hq₀ hq₁ hlow hhigh hdet hpow hsand hthresh

set_option exponentiation.threshold 2048 in
private theorem steiner_step1_thresh : (3 ^ 5) ^ 5 * (2 ^ 5) ^ 5 ≤ (2 ^ 8) ^ 5 * (2 ^ 5 - 1) ^ 5 := by
  norm_num

set_option exponentiation.threshold 2048 in
private theorem steiner_step2_small : 41 * 2 ^ 65 ≤ 2 ^ 17 * (2 ^ 65 - 3 ^ 41) := by norm_num

set_option exponentiation.threshold 2048 in
private theorem steiner_step3_low : 2 ^ 1054 < 3 ^ 665 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem steiner_step3_high : 3 ^ 306 < 2 ^ 485 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem steiner_step3_small : 306 * 2 ^ 485 ≤ 2 ^ 94 * (2 ^ 485 - 3 ^ 306) := by norm_num

/-- **Unconditional Zero-Orbit Farey Bootstrap (Zero Baker, Zero Orbit Checks)**:
Every nontrivial Steiner 1-cycle (`m ≥ 2`) satisfies `971 ≤ m` (and `1539 ≤ m + ℓ`). -/
theorem steiner_m_ge_971 {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm2 : 2 ≤ m) :
    971 ≤ m := by
  rcases steiner_equations hcyc with ⟨hpow, _, _, _, _, _, _, _, hsand1, _⟩
  have hsand : 2 ^ (m + ℓ) * (2 ^ m - 1) < 3 ^ m * 2 ^ m := by
    rw [pow_add, mul_comm (2 ^ m) (2 ^ ℓ), mul_assoc]
    calc
      2 ^ ℓ * (2 ^ m * (2 ^ m - 1)) = 2 ^ ℓ * (2 ^ m - 1) * 2 ^ m := by ring
      _ < 3 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hsand1 (Nat.two_pow_pos m)
  -- Eliminate `m ∈ {2, 3, 4}` directly to reach `5 ≤ m`.
  have hm5 : 5 ≤ m := by
    by_contra hlt5
    exact steiner_no_small_m hm2 (by omega) hsand1 hpow
  -- Step 1: `M = 5`, `(p₀, q₀) = (19, 12)`, `(p₁, q₁) = (8, 5)` ⇒ `17 ≤ m`.
  have hm17 : 17 ≤ m := by
    rcases steiner_farey_step_pow (p₀ := 19) (q₀ := 12) (p₁ := 8) (q₁ := 5) (M := 5)
        (by omega) (by omega) hm5 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        hpow hsand steiner_step1_thresh with ⟨a, b, ha, hb, hm_eq, _⟩
    nlinarith
  -- Step 2: `M = 17`, `(p₀, q₀) = (84, 53)`, `(p₁, q₁) = (65, 41)` ⇒ `94 ≤ m`.
  have hm94 : 94 ≤ m := by
    rcases steiner_farey_step_bernoulli (p₀ := 84) (q₀ := 53) (p₁ := 65) (q₁ := 41) (M := 17)
        (by omega) (by omega) hm17 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        hpow hsand steiner_step2_small with ⟨a, b, ha, hb, hm_eq, _⟩
    nlinarith
  -- Step 3: `M = 94`, `(p₀, q₀) = (1054, 665)`, `(p₁, q₁) = (485, 306)` ⇒ `971 ≤ m`.
  rcases steiner_farey_step_bernoulli (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (M := 94)
      (by omega) (by omega) hm94 (by omega) (by omega) steiner_step3_low steiner_step3_high
      (by norm_num) hpow hsand steiner_step3_small with ⟨a, b, ha, hb, hm_eq, _⟩
  nlinarith

end ZeroOrbitBootstrap

/-!
## 5. Conditional Full Steiner Theorem (Explicit Rhin 1987 Parameter)
-/

section ConditionalSteiner

/-- Pure-ℕ linear-form-in-logarithms hypothesis (strictly implied by Rhin 1987,
`|S ln 2 - m ln 3| > 457.42⁻¹ m⁻¹³·³`). Passed strictly as an explicit theorem parameter. -/
def RhinLogBoundNat : Prop :=
  ∀ m S : ℕ, 2 ≤ m → 3 ^ m < 2 ^ S → 3 ^ m < 500 * m ^ 14 * (2 ^ S - 3 ^ m)

/-- Real-to-ℕ bridge proving that Rhin's (1987) real logarithmic bound implies `RhinLogBoundNat`. -/
theorem rhinLogBoundNat_of_real
    (hRhin : ∀ m S : ℕ, 2 ≤ m → 3 ^ m < 2 ^ S →
      (1 : ℝ) / (500 * (m : ℝ) ^ 14) < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) :
    RhinLogBoundNat := by
  intro m S hm hpow
  have hlog := hRhin m S hm hpow
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hden_pos : (0 : ℝ) < 500 * (m : ℝ) ^ 14 := by positivity
  have hexp_eq : Real.exp ((S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) =
      (2 : ℝ) ^ S / (3 : ℝ) ^ m := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp_gt : 1 + (1 : ℝ) / (500 * (m : ℝ) ^ 14) < (2 : ℝ) ^ S / (3 : ℝ) ^ m := by
    have h1 := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)
    rw [hexp_eq] at h1
    linarith
  have hmul : (3 : ℝ) ^ m * (1 + (1 : ℝ) / (500 * (m : ℝ) ^ 14)) < (2 : ℝ) ^ S := by
    have := (lt_div_iff₀ h3pos).mp hexp_gt
    linarith
  have hclear : (3 : ℝ) ^ m < (500 * (m : ℝ) ^ 14) * ((2 : ℝ) ^ S - (3 : ℝ) ^ m) := by
    have hsub : (3 : ℝ) ^ m / (500 * (m : ℝ) ^ 14) < (2 : ℝ) ^ S - (3 : ℝ) ^ m := by
      have : (3 : ℝ) ^ m * (1 + 1 / (500 * (m : ℝ) ^ 14)) =
          (3 : ℝ) ^ m + (3 : ℝ) ^ m / (500 * (m : ℝ) ^ 14) := by ring
      linarith
    have := (div_lt_iff₀ hden_pos).mp hsub
    linarith
  have hnat_real : ((3 ^ m : ℕ) : ℝ) < ((500 * m ^ 14 * (2 ^ S - 3 ^ m) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (le_of_lt hpow),
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
    simpa using hclear
  exact Nat.cast_lt.mp hnat_real

private theorem steiner_poly_le_two_pow : ∀ m, 110 ≤ m → 500 * m ^ 14 ≤ 2 ^ m - 1 := by
  intro m hm
  have haux : ∀ k, 110 ≤ k → 500 * k ^ 14 + 1 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep_pow : (k + 1) ^ 14 ≤ 2 * k ^ 14 := by
        have hlin : 110 * (k + 1) ≤ 111 * k := by omega
        have h14 : (110 * (k + 1)) ^ 14 ≤ (111 * k) ^ 14 := Nat.pow_le_pow_left hlin 14
        have hratio : 111 ^ 14 ≤ 2 * 110 ^ 14 := by norm_num
        have hmul : 110 ^ 14 * (k + 1) ^ 14 ≤ 110 ^ 14 * (2 * k ^ 14) := by
          calc
            110 ^ 14 * (k + 1) ^ 14 = (110 * (k + 1)) ^ 14 := (mul_pow _ _ _).symm
            _ ≤ (111 * k) ^ 14 := h14
            _ = 111 ^ 14 * k ^ 14 := mul_pow _ _ _
            _ ≤ (2 * 110 ^ 14) * k ^ 14 := Nat.mul_le_mul_right _ hratio
            _ = 110 ^ 14 * (2 * k ^ 14) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc
        500 * (k + 1) ^ 14 + 1 ≤ 500 * (2 * k ^ 14) + 1 := by
          have := Nat.mul_le_mul_left 500 hstep_pow
          omega
        _ ≤ 2 * (500 * k ^ 14 + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  have := haux m hm
  omega

/-- **Conditional Full Steiner 1-Cycle Theorem (Explicit Rhin Parameter)**:
Assuming `RhinLogBoundNat` (strictly implied by Rhin 1987), the unique Steiner 1-cycle of the
Collatz map is the trivial cycle `(n₀, m, ℓ) = (1, 1, 1)`. -/
theorem steiner_theorem_of_rhin (hRhin : RhinLogBoundNat)
    {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1 := by
  have hm_pos : 0 < m := hcyc.2.2.1
  by_cases hm1 : m = 1
  · exact steiner_m_eq_one hcyc hm1
  · exfalso
    have hm2 : 2 ≤ m := by omega
    have hm971 : 971 ≤ m := steiner_m_ge_971 hcyc hm2
    rcases steiner_equations hcyc with ⟨hpow, _, _, _, _, _, _, _, _, hsand2⟩
    have hrhin := hRhin m (m + ℓ) hm2 hpow
    have hlt : (2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 500 * m ^ 14 * (2 ^ (m + ℓ) - 3 ^ m) :=
      lt_trans hsand2 hrhin
    have hcancel : 2 ^ m - 1 < 500 * m ^ 14 := Nat.lt_of_mul_lt_mul_right hlt
    have hge : 500 * m ^ 14 ≤ 2 ^ m - 1 := steiner_poly_le_two_pow m (by omega)
    omega

end ConditionalSteiner

end
