module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Collatz.ChebyshevLcm

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Number Theorem Bridge, Prime-Band Products (`Φ_n`), and Legendre–Kummer Divisibility

This module connects Mathlib's built-in Prime Number Theorem (`Mathlib.NumberTheory.LSeries.WeakPNT`)
to `Collatz/ChebyshevLcm.lean` and provides a reusable prime-band cancellation toolkit (`Φ_n`) for
sharp Padé / Rodrigues / hypergeometric linear-form bounds on `{1, log 2, log 3}`:

1. **Exact Bridge `lcmUpTo = Nat.lcmUpto` & PNT Asymptotics**:
   - `lcmUpTo_eq_nat_lcmUpto : lcmUpTo = Nat.lcmUpto` (`rfl`).
   - `tendsto_log_lcmUpTo_div_one : Real.log (lcmUpTo n) / n → 1`.
   - `eventually_log_lcmUpTo_le`, `eventually_lcmUpTo_le_exp`, `eventually_log_lcmUpTo_mul_le`.
2. **Prime-Band Products `primeBandProd n a b` and Exact `Chebyshev.theta` Identity**:
   - `primeBandSet n a b`: finset of primes `p` in `((n : ℝ) / b, (n : ℝ) / a]`, equivalently
     `a ≤ n / p < b`.
   - `primeBandProd n a b := ∏ p ∈ primeBandSet n a b, p`.
   - `log_primeBandProd_eq_theta_sub`: exact identity
     `Real.log (primeBandProd n a b) = Chebyshev.theta (n / a) - Chebyshev.theta (n / b)`.
   - `tendsto_log_primeBandProd_div`: `Real.log (primeBandProd n a b) / n → 1 / a - 1 / b`.
3. **Disjoint Prime-Band Families, Fractional-Part Bands, and `d_{M n} / Φ_n` Asymptotics**:
   - `primeBandSet_disjoint_of_le`, `primeBandProd_coprime_of_disjoint`,
     `prod_primeBandProd_dvd_of_prime_dvd`, `tendsto_log_primeBandProd_finset_div`.
   - `fracPrimeBandProd n k₀ K α β`: product of primes `p` with `n / p ∈ [k + α, k + β)` for
     `k ∈ Icc k₀ K`, with `mem_fracPrimeBand_nat_div`, `mul_div_eq_of_div_eq`,
     `mul_mod_div_bounds`, `mul_div_eq_of_fracPrimeBand`, `eventually_sq_gt_of_mem_primeBandSet`,
     and `tendsto_log_fracPrimeBandProd_div`.
   - `primeBandProd_dvd_lcmUpTo`, `prod_primeBandProd_dvd_lcmUpTo`,
     `tendsto_log_lcmUpTo_div_prod_primeBandProd`, and
     `eventually_lcmUpTo_div_prod_primeBandProd_le_exp`: exact asymptotic
     `Real.log (lcmUpTo (M * n) / Φ_n) / n → M - ∑_i (1 / a_i - 1 / b_i)`.
4. **Exact Legendre & Kummer Divisibility Bridges**:
   - `factorization_factorial_eq_div_of_lt_sq`: `m < p^2 → (m!).factorization p = m / p`.
   - `prime_dvd_choose_of_div_gt` & `primeBandProd_dvd_choose`: Kummer carry criterion
     `u / p + v / p < (u + v) / p → p ∣ choose (u + v) u`.
   - `prime_dvd_div_of_factorization_lt`, `prime_dvd_factorial_prod_div_of_sum_div_lt`,
     `prime_dvd_signed_factorial_ratio_of_sum_pos`, `fracPrimeBandProd_dvd_signed_factorial_ratio`,
     and `eventually_fracPrimeBandProd_dvd_signed_factorial_ratio`.
-/

@[expose] public section

/-!
## 1. Exact `lcmUpTo` Bridge and PNT Asymptotics
-/

section LcmUpToPNT

/-- `Collatz.ChebyshevLcm.lcmUpTo` is definitionally equal to Mathlib's `Nat.lcmUpto`. -/
theorem lcmUpTo_eq_nat_lcmUpto : lcmUpTo = Nat.lcmUpto := rfl

theorem lcmUpTo_eq_nat_lcmUpto_apply (n : ℕ) : lcmUpTo n = Nat.lcmUpto n := rfl

/-- **PNT `lcm` Asymptotic**: `Real.log (lcmUpTo n) / n → 1` as `n → ∞`. -/
theorem tendsto_log_lcmUpTo_div_one :
    Filter.Tendsto (fun n : ℕ => Real.log (lcmUpTo n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  simpa [lcmUpTo_eq_nat_lcmUpto] using Nat.tendsto_log_lcmUpto_div_atTop

/-- For every `α > 1`, eventually `Real.log (lcmUpTo n) ≤ α * n`. -/
theorem eventually_log_lcmUpTo_le {α : ℝ} (hα : 1 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (lcmUpTo n : ℝ) ≤ α * (n : ℝ) := by
  filter_upwards [tendsto_log_lcmUpTo_div_one.eventually (gt_mem_nhds hα),
    Filter.eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  exact le_of_lt ((div_lt_iff₀ hn_pos).mp hn)

/-- For every `α > 1`, eventually `(lcmUpTo n : ℝ) ≤ Real.exp (α * n)`. -/
theorem eventually_lcmUpTo_le_exp {α : ℝ} (hα : 1 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, (lcmUpTo n : ℝ) ≤ Real.exp (α * (n : ℝ)) := by
  filter_upwards [eventually_log_lcmUpTo_le hα] with n hn
  have hpos : (0 : ℝ) < (lcmUpTo n : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos n)
  calc
    (lcmUpTo n : ℝ) = Real.exp (Real.log (lcmUpTo n : ℝ)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (α * (n : ℝ)) := Real.exp_le_exp.mpr hn

/-- Scaled PNT `lcm` asymptotic: for every `M ≥ 1`, `Real.log (lcmUpTo (M * n)) / n → M`. -/
theorem tendsto_log_lcmUpTo_mul_div (M : ℕ) (hM : 0 < M) :
    Filter.Tendsto (fun n : ℕ => Real.log (lcmUpTo (M * n) : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcomp : Filter.Tendsto (fun n : ℕ => Real.log (lcmUpTo (M * n) : ℝ) / ((M * n : ℕ) : ℝ))
      Filter.atTop (nhds 1) :=
    tendsto_log_lcmUpTo_div_one.comp (Filter.tendsto_id.const_mul_atTop' hM)
  have hmul : Filter.Tendsto
      (fun n : ℕ => (Real.log (lcmUpTo (M * n) : ℝ) / ((M * n : ℕ) : ℝ)) * (M : ℝ))
      Filter.atTop (nhds (1 * (M : ℝ))) := hcomp.mul_const (M : ℝ)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  push_cast
  field_simp [hM_ne, hn_ne]

/-- For every `M ≥ 1` and `α > 1`, eventually `Real.log (lcmUpTo (M * n)) ≤ α * M * n`. -/
theorem eventually_log_lcmUpTo_mul_le (M : ℕ) (hM : 0 < M) {α : ℝ} (hα : 1 < α) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (lcmUpTo (M * n) : ℝ) ≤ α * (M : ℝ) * (n : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : (M : ℝ) < α * (M : ℝ) := by nlinarith
  filter_upwards [(tendsto_log_lcmUpTo_mul_div M hM).eventually (gt_mem_nhds hlt),
    Filter.eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  exact le_of_lt ((div_lt_iff₀ hn_pos).mp hn)

end LcmUpToPNT

/-!
## 2. Prime-Band Sets, Products, and Exact `Chebyshev.theta` PNT Asymptotics
-/

section PrimeBands

/-- Finset of all primes `p` in `((n : ℝ) / b, (n : ℝ) / a]` (equivalently `a ≤ n / p < b`). -/
noncomputable def primeBandSet (n : ℕ) (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime

/-- Product `∏_{n/b < p ≤ n/a} p` over primes `p` in `primeBandSet n a b`. -/
noncomputable def primeBandProd (n : ℕ) (a b : ℝ) : ℕ :=
  ∏ p ∈ primeBandSet n a b, p

theorem prime_of_mem_primeBandSet {n p : ℕ} {a b : ℝ} (hp : p ∈ primeBandSet n a b) :
    p.Prime :=
  (Finset.mem_filter.mp hp).2

/-- Exact real-interval characterization of `primeBandSet n a b` for `a > 0`, `b > 0`. -/
theorem mem_primeBandSet_iff {n p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p ∈ primeBandSet n a b ↔ p.Prime ∧ (n : ℝ) / b < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) / a := by
  unfold primeBandSet
  rw [Finset.mem_filter, Finset.mem_Ioc]
  have hnb_nn : 0 ≤ (n : ℝ) / b := div_nonneg (Nat.cast_nonneg n) hb.le
  have hna_nn : 0 ≤ (n : ℝ) / a := div_nonneg (Nat.cast_nonneg n) ha.le
  constructor
  · rintro ⟨⟨hlt, hle⟩, hp⟩
    refine ⟨hp, ?_, (Nat.le_floor_iff hna_nn).mp hle⟩
    exact (Nat.floor_lt hnb_nn).mp hlt
  · rintro ⟨hp, hlt, hle⟩
    exact ⟨⟨(Nat.floor_lt hnb_nn).mpr hlt, (Nat.le_floor_iff hna_nn).mpr hle⟩, hp⟩

/-- Ratio characterization: `p ∈ primeBandSet n a b ↔ p.Prime ∧ a ≤ n / p < b`. -/
theorem mem_primeBandSet_iff_ratio {n p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p ∈ primeBandSet n a b ↔ p.Prime ∧ a ≤ (n : ℝ) / (p : ℝ) ∧ (n : ℝ) / (p : ℝ) < b := by
  rw [mem_primeBandSet_iff ha hb]
  constructor
  · rintro ⟨hp, hlt, hle⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    refine ⟨hp, ?_, ?_⟩
    · rw [le_div_iff₀ hp_pos]
      have := (le_div_iff₀ ha).mp hle
      linarith
    · rw [div_lt_iff₀ hp_pos]
      have := (div_lt_iff₀ hb).mp hlt
      linarith
  · rintro ⟨hp, hle, hlt⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    refine ⟨hp, ?_, ?_⟩
    · rw [div_lt_iff₀ hb]
      have := (div_lt_iff₀ hp_pos).mp hlt
      linarith
    · rw [le_div_iff₀ ha]
      have := (le_div_iff₀ hp_pos).mp hle
      linarith

theorem primeBandProd_pos (n : ℕ) (a b : ℝ) : 0 < primeBandProd n a b := by
  unfold primeBandProd
  exact Finset.prod_pos fun p hp => (prime_of_mem_primeBandSet hp).pos

theorem primeBandProd_ne_zero (n : ℕ) (a b : ℝ) : primeBandProd n a b ≠ 0 :=
  ne_of_gt (primeBandProd_pos n a b)

/-- **Exact `Chebyshev.theta` Identity**: for all `0 < a ≤ b` and all `n : ℕ`,
`Real.log (primeBandProd n a b) = Chebyshev.theta (n / a) - Chebyshev.theta (n / b)`. -/
theorem log_primeBandProd_eq_theta_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    Real.log (primeBandProd n a b : ℝ) =
      Chebyshev.theta ((n : ℝ) / a) - Chebyshev.theta ((n : ℝ) / b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hdiv_le : (n : ℝ) / b ≤ (n : ℝ) / a := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha hab
  have hfl_le : ⌊(n : ℝ) / b⌋₊ ≤ ⌊(n : ℝ) / a⌋₊ := Nat.floor_mono hdiv_le
  have hlog_prod : Real.log (primeBandProd n a b : ℝ) =
      ∑ p ∈ primeBandSet n a b, Real.log (p : ℝ) := by
    unfold primeBandProd
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (prime_of_mem_primeBandSet hp).ne_zero
  rw [hlog_prod]
  unfold Chebyshev.theta primeBandSet
  have hunion :
      (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊(n : ℝ) / b⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpa⟩, hpr⟩
      by_cases hpb : p ≤ ⌊(n : ℝ) / b⌋₊
      · left; exact ⟨⟨hp0, hpb⟩, hpr⟩
      · right; exact ⟨⟨by omega, hpa⟩, hpr⟩
    · rintro (⟨⟨hp0, hpb⟩, hpr⟩ | ⟨⟨hpb, hpa⟩, hpr⟩)
      · exact ⟨⟨hp0, le_trans hpb hfl_le⟩, hpr⟩
      · exact ⟨⟨by omega, hpa⟩, hpr⟩
  have hdisj : Disjoint
      ((Finset.Ioc 0 ⌊(n : ℝ) / b⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have hgt2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private theorem tendsto_theta_div_const_div {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => Chebyshev.theta ((n : ℝ) / c) / (n : ℝ)) Filter.atTop
      (nhds (1 / c)) := by
  have hdiv_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ) / c) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => x * (1 / c)) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const (by positivity)
    exact (h1.comp tendsto_natCast_atTop_atTop).congr (fun n => by dsimp; ring)
  have hcomp : Filter.Tendsto (fun n : ℕ => Chebyshev.theta ((n : ℝ) / c) / ((n : ℝ) / c))
      Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp hdiv_atTop
  have hmul : Filter.Tendsto
      (fun n : ℕ => (Chebyshev.theta ((n : ℝ) / c) / ((n : ℝ) / c)) * (1 / c))
      Filter.atTop (nhds (1 * (1 / c))) := hcomp.mul_const (1 / c)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  field_simp [hn_ne, hc_ne]

/-- **PNT Prime-Band Asymptotic**: for any `0 < a ≤ b`,
`Real.log (primeBandProd n a b) / n → 1 / a - 1 / b` as `n → ∞`. -/
theorem tendsto_log_primeBandProd_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun n : ℕ => Real.log (primeBandProd n a b : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / a - 1 / b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsub := (tendsto_theta_div_const_div ha).sub (tendsto_theta_div_const_div hb)
  refine hsub.congr fun n => ?_
  rw [log_primeBandProd_eq_theta_sub ha hab n, sub_div]

end PrimeBands

/-!
## 3. Finite Disjoint Prime-Band Families, Fractional-Part Bands, and `d_{M n} / Φ_n`
-/

section PrimeBandFamilies

/-- Two prime bands with `b₁ ≤ a₂` are disjoint (even when `b₁ = a₂`). -/
theorem primeBandSet_disjoint_of_le {n : ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (h : b₁ ≤ a₂) :
    Disjoint (primeBandSet n a₁ b₁) (primeBandSet n a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := ((mem_primeBandSet_iff_ratio ha₁ hb₁).mp hp₁).2.2
  have h2 := ((mem_primeBandSet_iff_ratio ha₂ hb₂).mp hp₂).2.1
  linarith

private theorem nat_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {M : ℕ}
    (hcop : Set.Pairwise (↑s : Set ι) fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ M) :
    (∏ i ∈ s, f i) ∣ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hdvd_a : f a ∣ M := hdvd a (Finset.mem_insert_self a s)
    have hdvd_s : (∏ i ∈ s, f i) ∣ M :=
      ih (fun i hi j hj hij => hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_s

/-- Products of distinct primes in any finset divide `M` whenever every member divides `M`. -/
theorem prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ M) :
    (∏ p ∈ s, p) ∣ M := by
  refine nat_prod_dvd_of_coprime s id ?_ hdvd
  intro p hp q hq hpq
  exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq

/-- `primeBandProd n a b ∣ M` whenever every prime in `primeBandSet n a b` divides `M`. -/
theorem primeBandProd_dvd_of_prime_dvd {n M : ℕ} {a b : ℝ}
    (hdvd : ∀ p ∈ primeBandSet n a b, p ∣ M) :
    primeBandProd n a b ∣ M :=
  prod_primes_dvd_of_forall_dvd (fun _ hp => prime_of_mem_primeBandSet hp) hdvd

/-- Disjoint prime bands yield coprime `primeBandProd`s. -/
theorem primeBandProd_coprime_of_disjoint {n : ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (hdisj : Disjoint (primeBandSet n a₁ b₁) (primeBandSet n a₂ b₂)) :
    Nat.Coprime (primeBandProd n a₁ b₁) (primeBandProd n a₂ b₂) := by
  unfold primeBandProd
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
  exact (Nat.coprime_primes (prime_of_mem_primeBandSet hp) (prime_of_mem_primeBandSet hq)).mpr hne

/-- Any finite pairwise-disjoint product of prime bands divides `M` whenever every prime in each
band divides `M`. -/
theorem prod_primeBandProd_dvd_of_prime_dvd {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (n M : ℕ)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) (fun i => primeBandSet n (a i) (b i)))
    (hdvd : ∀ i ∈ s, ∀ p ∈ primeBandSet n (a i) (b i), p ∣ M) :
    (∏ i ∈ s, primeBandProd n (a i) (b i)) ∣ M := by
  refine nat_prod_dvd_of_coprime s (fun i => primeBandProd n (a i) (b i)) ?_
    (fun i hi => primeBandProd_dvd_of_prime_dvd (hdvd i hi))
  intro i hi j hj hij
  exact primeBandProd_coprime_of_disjoint (hdisj hi hj hij)

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- **PNT Finite-Family Prime-Band Asymptotic**:
for any finite family of bands `(a i, b i]` with `0 < a i ≤ b i`,
`Real.log (∏ i ∈ s, primeBandProd n (a i) (b i)) / n → ∑ i ∈ s, (1 / a i - 1 / b i)`. -/
theorem tendsto_log_primeBandProd_finset_div {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    Filter.Tendsto
      (fun n : ℕ => Real.log ((∏ i ∈ s, primeBandProd n (a i) (b i) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (∑ i ∈ s, (1 / a i - 1 / b i))) := by
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ s, Real.log (primeBandProd n (a i) (b i) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (∑ i ∈ s, (1 / a i - 1 / b i))) :=
    tendsto_finset_sum_real s (fun i n => Real.log (primeBandProd n (a i) (b i) : ℝ) / (n : ℝ))
      (fun i => 1 / a i - 1 / b i)
      (fun i hi => tendsto_log_primeBandProd_div (ha i hi) (hab i hi))
  refine hsum.congr fun n => ?_
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (primeBandProd_ne_zero n (a i) (b i))),
      Finset.sum_div]

/-- Every prime band with `1 / a ≤ M` divides `lcmUpTo (M * n)`. -/
theorem primeBandProd_dvd_lcmUpTo {n M : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM : 1 / a ≤ (M : ℝ)) :
    primeBandProd n a b ∣ lcmUpTo (M * n) := by
  refine primeBandProd_dvd_of_prime_dvd fun p hp => ?_
  rcases (mem_primeBandSet_iff ha hb).mp hp with ⟨hpr, _, hle⟩
  have hp_le : p ≤ M * n := by
    have hR : (p : ℝ) ≤ (M : ℝ) * (n : ℝ) := by
      calc
        (p : ℝ) ≤ (n : ℝ) / a := hle
        _ = (1 / a) * (n : ℝ) := by ring
        _ ≤ (M : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg n)
    have hcast : (p : ℝ) ≤ ((M * n : ℕ) : ℝ) := by push_cast; exact hR
    exact Nat.cast_le.mp hcast
  exact dvd_lcmUpTo hpr.one_lt.le hp_le

/-- Every finite pairwise-disjoint prime-band product with `1 / a i ≤ M` divides `lcmUpTo (M * n)`. -/
theorem prod_primeBandProd_dvd_lcmUpTo {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (n M : ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hM : ∀ i ∈ s, 1 / a i ≤ (M : ℝ))
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) (fun i => primeBandSet n (a i) (b i))) :
    (∏ i ∈ s, primeBandProd n (a i) (b i)) ∣ lcmUpTo (M * n) := by
  refine nat_prod_dvd_of_coprime s (fun i => primeBandProd n (a i) (b i)) ?_
    (fun i hi => primeBandProd_dvd_lcmUpTo (ha i hi) (hb i hi) (hM i hi))
  intro i hi j hj hij
  exact primeBandProd_coprime_of_disjoint (hdisj hi hj hij)

/-- **Master `d_{M n} / Φ_n` Denominator-Cancellation Asymptotic**:
for any finite pairwise-disjoint family of prime bands `(a i, b i]` with `1 / a i ≤ M`,
`Real.log (lcmUpTo (M * n) / ∏ i ∈ s, primeBandProd n (a i) (b i)) / n → M - ∑ i ∈ s, (1 / a i - 1 / b i)`. -/
theorem tendsto_log_lcmUpTo_div_prod_primeBandProd {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) (M : ℕ) (hM : 0 < M)
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hbound : ∀ i ∈ s, 1 / a i ≤ (M : ℝ))
    (hdisj : ∀ n : ℕ, Set.PairwiseDisjoint (↑s : Set ι) (fun i => primeBandSet n (a i) (b i))) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.log ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((M : ℝ) - ∑ i ∈ s, (1 / a i - 1 / b i))) := by
  have hb : ∀ i ∈ s, 0 < b i := fun i hi => lt_of_lt_of_le (ha i hi) (hab i hi)
  have hsub := (tendsto_log_lcmUpTo_mul_div M hM).sub (tendsto_log_primeBandProd_finset_div s a b ha hab)
  refine hsub.congr fun n => ?_
  have hdvd : (∏ i ∈ s, primeBandProd n (a i) (b i)) ∣ lcmUpTo (M * n) :=
    prod_primeBandProd_dvd_lcmUpTo s a b n M ha hb hbound (hdisj n)
  have hΦ_ne : ((∏ i ∈ s, primeBandProd n (a i) (b i) : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => primeBandProd_ne_zero n (a i) (b i))
  have hL_ne : (lcmUpTo (M * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmUpTo_ne_zero (M * n))
  rw [Nat.cast_div hdvd hΦ_ne, Real.log_div hL_ne hΦ_ne, sub_div]

/-- Exponential upper bound on the cancelled denominator `d_{M n} / Φ_n`: for every
`L > M - ∑ i ∈ s, (1 / a i - 1 / b i)`, eventually `(d_{M n} / Φ_n : ℝ) ≤ Real.exp (L * n)`. -/
theorem eventually_lcmUpTo_div_prod_primeBandProd_le_exp {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) (M : ℕ) (hM : 0 < M)
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hbound : ∀ i ∈ s, 1 / a i ≤ (M : ℝ))
    (hdisj : ∀ n : ℕ, Set.PairwiseDisjoint (↑s : Set ι) (fun i => primeBandSet n (a i) (b i)))
    {L : ℝ} (hL : (M : ℝ) - ∑ i ∈ s, (1 / a i - 1 / b i) < L) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ) ≤
        Real.exp (L * (n : ℝ)) := by
  have hb : ∀ i ∈ s, 0 < b i := fun i hi => lt_of_lt_of_le (ha i hi) (hab i hi)
  have ht := tendsto_log_lcmUpTo_div_prod_primeBandProd s a b M hM ha hab hbound hdisj
  filter_upwards [ht.eventually (gt_mem_nhds hL), Filter.eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hdvd : (∏ i ∈ s, primeBandProd n (a i) (b i)) ∣ lcmUpTo (M * n) :=
    prod_primeBandProd_dvd_lcmUpTo s a b n M ha hb hbound (hdisj n)
  have hΦ_pos : 0 < ∏ i ∈ s, primeBandProd n (a i) (b i) :=
    Finset.prod_pos fun i _ => primeBandProd_pos n (a i) (b i)
  have hdiv_pos : 0 < lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) :=
    Nat.div_pos (Nat.le_of_dvd (lcmUpTo_pos _) hdvd) hΦ_pos
  have hdiv_R_pos : (0 : ℝ) < ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hdiv_pos
  have hlog_le : Real.log ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ) ≤
      L * (n : ℝ) := le_of_lt ((div_lt_iff₀ hn_pos).mp hn)
  calc
    ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ)
        = Real.exp (Real.log ((lcmUpTo (M * n) / (∏ i ∈ s, primeBandProd n (a i) (b i)) : ℕ) : ℝ)) :=
          (Real.exp_log hdiv_R_pos).symm
    _ ≤ Real.exp (L * (n : ℝ)) := Real.exp_le_exp.mpr hlog_le

/-- Fractional-part prime-band product `∏_{k ∈ [k₀, K]} primeBandProd n (k + α) (k + β)`
collecting all primes `p` with `n / p ∈ [k + α, k + β)` for `k₀ ≤ k ≤ K`. -/
noncomputable def fracPrimeBandProd (n k₀ K : ℕ) (α β : ℝ) : ℕ :=
  ∏ k ∈ Finset.Icc k₀ K, primeBandProd n ((k : ℝ) + α) ((k : ℝ) + β)

/-- Pairwise disjointness of the bands `[k + α, k + β)` for `k ∈ Icc k₀ K` whenever `0 < k₀ + α`
and `α ≤ β ≤ α + 1`. -/
theorem fracPrimeBand_pairwiseDisjoint {n k₀ K : ℕ} {α β : ℝ}
    (hpos : 0 < (k₀ : ℝ) + α) (hαβ : α ≤ β) (hβ : β ≤ α + 1) :
    Set.PairwiseDisjoint (↑(Finset.Icc k₀ K) : Set ℕ)
      (fun k => primeBandSet n ((k : ℝ) + α) ((k : ℝ) + β)) := by
  intro k₁ hk₁ k₂ hk₂ hne
  have hk₁_ge : (k₀ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk₁).1
  have hk₂_ge : (k₀ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk₂).1
  have ha₁ : 0 < (k₁ : ℝ) + α := by linarith
  have hb₁ : 0 < (k₁ : ℝ) + β := by linarith
  have ha₂ : 0 < (k₂ : ℝ) + α := by linarith
  have hb₂ : 0 < (k₂ : ℝ) + β := by linarith
  dsimp only [Function.onFun]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    exact primeBandSet_disjoint_of_le ha₁ hb₁ ha₂ hb₂ (by linarith)
  · have hstep : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    exact (primeBandSet_disjoint_of_le ha₂ hb₂ ha₁ hb₁ (by linarith)).symm

/-- **PNT Fractional-Part Prime-Band Asymptotic**:
`Real.log (fracPrimeBandProd n k₀ K α β) / n → ∑ k ∈ Icc k₀ K, (1 / (k + α) - 1 / (k + β))`. -/
theorem tendsto_log_fracPrimeBandProd_div {k₀ K : ℕ} {α β : ℝ}
    (hpos : 0 < (k₀ : ℝ) + α) (hαβ : α ≤ β) :
    Filter.Tendsto (fun n : ℕ => Real.log (fracPrimeBandProd n k₀ K α β : ℝ) / (n : ℝ))
      Filter.atTop (nhds (∑ k ∈ Finset.Icc k₀ K, (1 / ((k : ℝ) + α) - 1 / ((k : ℝ) + β)))) := by
  unfold fracPrimeBandProd
  exact tendsto_log_primeBandProd_finset_div (Finset.Icc k₀ K)
    (fun k => (k : ℝ) + α) (fun k => (k : ℝ) + β)
    (fun k hk => by have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1; linarith)
    (fun k _ => by linarith)

/-- Exact Euclidean quotient and remainder bounds for any prime `p` in the fractional-part band
`[k + α, k + β)` (`0 ≤ α ≤ β ≤ 1`, `0 < k + α`): `n / p = k` and `α * p ≤ n % p < β * p`. -/
theorem mem_fracPrimeBand_nat_div {n p k : ℕ} {α β : ℝ}
    (hpos : 0 < (k : ℝ) + α) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hp : p ∈ primeBandSet n ((k : ℝ) + α) ((k : ℝ) + β)) :
    p.Prime ∧ n / p = k ∧ α * (p : ℝ) ≤ ((n % p : ℕ) : ℝ) ∧ ((n % p : ℕ) : ℝ) < β * (p : ℝ) := by
  have hb : 0 < (k : ℝ) + β := by linarith
  rcases (mem_primeBandSet_iff_ratio hpos hb).mp hp with ⟨hpr, hlo, hhi⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hn_lo : ((k : ℝ) + α) * (p : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hp_pos).mp hlo
  have hn_hi : (n : ℝ) < ((k : ℝ) + β) * (p : ℝ) := (div_lt_iff₀ hp_pos).mp hhi
  have hkp_le : k * p ≤ n := by
    have hR : ((k * p : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
    exact Nat.cast_le.mp hR
  have hn_lt : n < (k + 1) * p := by
    have hR : (n : ℝ) < (((k + 1) * p : ℕ) : ℝ) := by push_cast; nlinarith
    exact Nat.cast_lt.mp hR
  have hdiv : n / p = k := by
    have hdm := Nat.div_add_mod n p
    have hml := Nat.mod_lt n hpr.pos
    have hge : k ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hkp_le
    have hlt : n / p < k + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  have hdmR : (p : ℝ) * (k : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
    have hdm : p * k + n % p = n := by rw [← hdiv]; exact Nat.div_add_mod n p
    have hR : ((p * k + n % p : ℕ) : ℝ) = (n : ℝ) := Nat.cast_inj.mpr hdm
    push_cast at hR; exact hR
  exact ⟨hpr, hdiv, by nlinarith, by nlinarith⟩

/-- Exact Euclidean quotient of `a * n / p` when `n / p = k`: `(a * n) / p = a * k + (a * (n % p)) / p`. -/
theorem mul_div_eq_of_div_eq {n p k a : ℕ} (hp : 0 < p) (hdiv : n / p = k) :
    (a * n) / p = a * k + (a * (n % p)) / p := by
  have hdm : n = p * k + n % p := by rw [← hdiv]; exact (Nat.div_add_mod n p).symm
  have hrew : a * n = p * (a * k) + a * (n % p) := by
    calc a * n = a * (p * k + n % p) := congrArg (a * ·) hdm
    _ = p * (a * k) + a * (n % p) := by ring
  rw [hrew, Nat.mul_add_div hp]

/-- Lower and upper bounds on `(a * (n % p)) / p` from `α * p ≤ n % p < β * p` (`0 < a`). -/
theorem mul_mod_div_bounds {n p a : ℕ} {α β : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hlo : α * (p : ℝ) ≤ ((n % p : ℕ) : ℝ)) (hhi : ((n % p : ℕ) : ℝ) < β * (p : ℝ)) :
    ⌊(a : ℝ) * α⌋₊ ≤ (a * (n % p)) / p ∧ (((a * (n % p)) / p : ℕ) : ℝ) < (a : ℝ) * β := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  constructor
  · by_cases hα : (a : ℝ) * α < 0
    · rw [Nat.floor_eq_zero.mpr (lt_trans hα zero_lt_one)]; exact Nat.zero_le _
    · push Not at hα
      have hfl_le : (⌊(a : ℝ) * α⌋₊ : ℝ) ≤ (a : ℝ) * α := Nat.floor_le hα
      have hmul : (⌊(a : ℝ) * α⌋₊ : ℝ) * (p : ℝ) ≤ ((a * (n % p) : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hnat : ⌊(a : ℝ) * α⌋₊ * p ≤ a * (n % p) := by
        have hcast : ((⌊(a : ℝ) * α⌋₊ * p : ℕ) : ℝ) ≤ ((a * (n % p) : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; exact hmul
        exact Nat.cast_le.mp hcast
      exact (Nat.le_div_iff_mul_le hp).mpr hnat
  · have hstrict : ((a * (n % p) : ℕ) : ℝ) < (a : ℝ) * β * (p : ℝ) := by
      push_cast; nlinarith
    have hle_nat : p * ((a * (n % p)) / p) ≤ a * (n % p) := Nat.mul_div_le _ _
    have hle_R : (p : ℝ) * (((a * (n % p)) / p : ℕ) : ℝ) ≤ ((a * (n % p) : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    nlinarith

/-- **Piecewise-Constant Floor Identity on Fractional Prime Bands**: if
`p ∈ primeBandSet n (k + α) (k + β)` (`0 ≤ α ≤ β ≤ 1`, `0 < k + α`) and the scaled interval
`a * [α, β)` lies inside `[m, m + 1)`, then `(a * n) / p = a * k + m` identically. -/
theorem mul_div_eq_of_fracPrimeBand {n p k a m : ℕ} {α β : ℝ}
    (hpos : 0 < (k : ℝ) + α) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hp : p ∈ primeBandSet n ((k : ℝ) + α) ((k : ℝ) + β))
    (hmlo : (m : ℝ) ≤ (a : ℝ) * α) (hmhi : (a : ℝ) * β ≤ (m : ℝ) + 1) :
    (a * n) / p = a * k + m := by
  rcases mem_fracPrimeBand_nat_div hpos hα0 hαβ hβ1 hp with ⟨hpr, hdiv, hlo, hhi⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hm0 : m = 0 := by simpa using hmlo
    subst hm0
    simp
  · rw [mul_div_eq_of_div_eq hpr.pos hdiv]
    rcases mul_mod_div_bounds hpr.pos ha hlo hhi with ⟨hge_fl, hlt_ab⟩
    have hm_le : m ≤ ⌊(a : ℝ) * α⌋₊ := Nat.le_floor hmlo
    have hlt_m1 : (a * (n % p)) / p < m + 1 := by
      have hR : (((a * (n % p)) / p : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_lt.mp hR
    have heq : (a * (n % p)) / p = m := by omega
    rw [heq]

/-- **Square-Root Cutoff**: for any prime band `(n/b, n/a]` (`0 < a, b`) and any constant `C : ℕ`,
for all sufficiently large `n`, every prime `p ∈ primeBandSet n a b` satisfies `C * n < p^2`. -/
theorem eventually_sq_gt_of_mem_primeBandSet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ primeBandSet n a b, C * n < p ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C : ℝ) * b ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn p hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hn))
  have hn_gt : (C : ℝ) * b ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
  have hlt : (n : ℝ) / b < (p : ℝ) := ((mem_primeBandSet_iff ha hb).mp hp).2.1
  have hsq : ((n : ℝ) / b) ^ 2 < (p : ℝ) ^ 2 := by nlinarith [div_pos hn_pos hb]
  have hcmp : (C : ℝ) * (n : ℝ) < ((n : ℝ) / b) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (pow_pos hb 2)]
    nlinarith
  have hR : ((C * n : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_lt.mp hR

end PrimeBandFamilies

/-!
## 4. Exact Legendre and Kummer Divisibility Bridges
-/

section LegendreKummerBridges

/-- **Single-Term Legendre Formula**: if `p` is prime and `m < p^2`, then
`(m!).factorization p = m / p`. -/
theorem factorization_factorial_eq_div_of_lt_sq {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (m.factorial).factorization p = m / p := by
  have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow' (by omega) hm
  rw [Nat.factorization_factorial hp hlog, show Finset.Ico 1 2 = {1} by decide]
  simp

/-- **Kummer Single-Carry Divisibility Criterion**: if `p` is prime and
`u / p + v / p < (u + v) / p`, then `p ∣ Nat.choose (u + v) u`. -/
theorem prime_dvd_choose_of_div_gt {p u v : ℕ} (hp : p.Prime)
    (h : u / p + v / p < (u + v) / p) :
    p ∣ Nat.choose (u + v) u := by
  have hcarry : p ≤ u % p + v % p := by
    have hdiv := Nat.add_div hp.pos (a := u) (b := v)
    split_ifs at hdiv with hle
    · exact hle
    · omega
  have hpos_val : 0 < (Nat.choose (v + u) u).factorization p := by
    let b := Nat.log p (v + u) + 1
    have hb2 : 2 ≤ b := by
      have hge_p : p ≤ v + u := by
        have h1 := Nat.mod_le u p
        have h2 := Nat.mod_le v p
        omega
      have hlog1 : 1 ≤ Nat.log p (v + u) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hge_p)
      omega
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, pow_one]
    exact ⟨⟨le_rfl, hb2⟩, hcarry⟩
  rw [add_comm u v]
  exact hp.dvd_iff_one_le_factorization (Nat.choose_pos (Nat.le_add_left u v)).ne' |>.mpr hpos_val

/-- **Prime-Band Kummer Divisibility**: if every `p ∈ primeBandSet n a b` triggers a base-`p`
carry in `u + v`, then `primeBandProd n a b ∣ Nat.choose (u + v) u`. -/
theorem primeBandProd_dvd_choose {n u v : ℕ} {a b : ℝ}
    (h : ∀ p ∈ primeBandSet n a b, u / p + v / p < (u + v) / p) :
    primeBandProd n a b ∣ Nat.choose (u + v) u :=
  primeBandProd_dvd_of_prime_dvd fun p hp =>
    prime_dvd_choose_of_div_gt (prime_of_mem_primeBandSet hp) (h p hp)

/-- If `B ∣ A` (`A ≠ 0`) and `B.factorization p < A.factorization p`, then `p ∣ A / B`. -/
theorem prime_dvd_div_of_factorization_lt {p A B : ℕ} (hp : p.Prime)
    (hA : A ≠ 0) (hdvd : B ∣ A) (hlt : B.factorization p < A.factorization p) :
    p ∣ A / B := by
  have hdiv_ne : A / B ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at this
    exact hA this.symm
  have hfac : (A / B).factorization p = A.factorization p - B.factorization p := by
    rw [Nat.factorization_div hdvd]
    rfl
  rw [hp.dvd_iff_one_le_factorization hdiv_ne, hfac]
  omega

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

/-- Exact `p`-adic valuation of a product of factorials `∏ i ∈ s, (f i).factorial` when `f i < p^2`. -/
theorem factorization_prod_factorial_of_lt_sq {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hsq : ∀ i ∈ s, f i < p ^ 2) :
    (∏ i ∈ s, (f i).factorial).factorization p = ∑ i ∈ s, f i / p := by
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (f i)), finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun i hi => factorization_factorial_eq_div_of_lt_sq hp (hsq i hi)

/-- **Legendre Factorial-Ratio Divisibility**: if `(∏ j ∈ t, (g j)!) ∣ (∏ i ∈ s, (f i)!)`,
all arguments are `< p^2`, and `∑ j ∈ t, g j / p < ∑ i ∈ s, f i / p`, then `p` divides the
integer quotient `(∏ i ∈ s, (f i)!) / (∏ j ∈ t, (g j)!)`. -/
theorem prime_dvd_factorial_prod_div_of_sum_div_lt {p : ℕ} (hp : p.Prime) {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι → ℕ) (g : κ → ℕ)
    (hdvd : (∏ j ∈ t, (g j).factorial) ∣ (∏ i ∈ s, (f i).factorial))
    (hf_sq : ∀ i ∈ s, f i < p ^ 2) (hg_sq : ∀ j ∈ t, g j < p ^ 2)
    (hsum : ∑ j ∈ t, g j / p < ∑ i ∈ s, f i / p) :
    p ∣ (∏ i ∈ s, (f i).factorial) / (∏ j ∈ t, (g j).factorial) := by
  have hA : (∏ i ∈ s, (f i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  refine prime_dvd_div_of_factorization_lt hp hA hdvd ?_
  rw [factorization_prod_factorial_of_lt_sq hp s f hf_sq,
      factorization_prod_factorial_of_lt_sq hp t g hg_sq]
  exact hsum

/-- **Signed-Weight Legendre Divisibility**: for any integer weights `c : ι → ℤ` and factorial
arguments `a : ι → ℕ` with `a i * n < p^2` and `1 ≤ ∑ i ∈ s, c i * ((a i * n / p : ℕ) : ℤ)`,
`p` divides the integer factorial ratio
`(∏ i ∈ s with 0 < c i, ((a i * n)!) ^ (c i).toNat) / (∏ i ∈ s with c i < 0, ((a i * n)!) ^ (-c i).toNat)`
whenever the denominator divides the numerator. -/
theorem prime_dvd_signed_factorial_ratio_of_sum_pos {p n : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (c : ι → ℤ) (a : ι → ℕ)
    (hsq : ∀ i ∈ s, a i * n < p ^ 2)
    (hdvd : (∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) ∣
      (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat))
    (hsum : (1 : ℤ) ≤ ∑ i ∈ s, c i * ((a i * n / p : ℕ) : ℤ)) :
    p ∣ (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat) /
      (∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) := by
  let sPos := s.filter (fun i => 0 < c i)
  let sNeg := s.filter (fun i => c i < 0)
  have hA_ne : (∏ i ∈ sPos, ((a i * n).factorial) ^ (c i).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hfac_pos : (∏ i ∈ sPos, ((a i * n).factorial) ^ (c i).toNat).factorization p =
      ∑ i ∈ sPos, (c i).toNat * (a i * n / p) := by
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _)),
      finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      factorization_factorial_eq_div_of_lt_sq hp (hsq i (Finset.mem_filter.mp hi).1)]
  have hfac_neg : (∏ i ∈ sNeg, ((a i * n).factorial) ^ (-c i).toNat).factorization p =
      ∑ i ∈ sNeg, (-c i).toNat * (a i * n / p) := by
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _)),
      finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      factorization_factorial_eq_div_of_lt_sq hp (hsq i (Finset.mem_filter.mp hi).1)]
  have hsum_split :
      (∑ i ∈ s, c i * ((a i * n / p : ℕ) : ℤ)) =
      ((∑ i ∈ sPos, (c i).toNat * (a i * n / p) : ℕ) : ℤ) -
      ((∑ i ∈ sNeg, (-c i).toNat * (a i * n / p) : ℕ) : ℤ) := by
    classical
    have hZ_pos : ((∑ i ∈ sPos, (c i).toNat * (a i * n / p) : ℕ) : ℤ) =
        ∑ i ∈ sPos, c i * ((a i * n / p : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hc : 0 < c i := (Finset.mem_filter.mp hi).2
      rw [Nat.cast_mul, Int.toNat_of_nonneg hc.le]
    have hZ_neg : ((∑ i ∈ sNeg, (-c i).toNat * (a i * n / p) : ℕ) : ℤ) =
        -(∑ i ∈ sNeg, c i * ((a i * n / p : ℕ) : ℤ)) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hc : c i < 0 := (Finset.mem_filter.mp hi).2
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -c i)]
      ring
    rw [hZ_pos, hZ_neg, sub_neg_eq_add]
    have hdisj : Disjoint sPos sNeg := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter] at hi
      rcases hi with h | h <;> exact h.1
    · intro i hi hnot
      have h1 : ¬ (0 < c i) := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      have h2 : ¬ (c i < 0) := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hc0 : c i = 0 := by omega
      simp [hc0]
  have hlt : (∏ i ∈ sNeg, ((a i * n).factorial) ^ (-c i).toNat).factorization p <
      (∏ i ∈ sPos, ((a i * n).factorial) ^ (c i).toNat).factorization p := by
    rw [hfac_pos, hfac_neg]
    omega
  exact prime_dvd_div_of_factorization_lt hp hA_ne hdvd hlt

/-- **Fractional Prime-Band Signed Factorial-Ratio Cancellation**:
if `a i * [α, β) ⊆ [m i, m i + 1)` for all `i ∈ s`, the balance sum `∑ c i * a i ≥ 0`,
and the floor-value sum `∑ c i * m i ≥ 1`, then `fracPrimeBandProd n k₀ K α β` divides the
integer factorial ratio whenever `a i * n < p^2` on every band `k ∈ [k₀, K]`. -/
theorem fracPrimeBandProd_dvd_signed_factorial_ratio {n k₀ K : ℕ} {α β : ℝ}
    (hpos : 0 < (k₀ : ℝ) + α) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {ι : Type*} (s : Finset ι) (c : ι → ℤ) (a m : ι → ℕ)
    (hm : ∀ i ∈ s, (m i : ℝ) ≤ (a i : ℝ) * α ∧ (a i : ℝ) * β ≤ (m i : ℝ) + 1)
    (hbal : (0 : ℤ) ≤ ∑ i ∈ s, c i * (a i : ℤ))
    (hfloor : (1 : ℤ) ≤ ∑ i ∈ s, c i * (m i : ℤ))
    (hsq : ∀ k ∈ Finset.Icc k₀ K, ∀ p ∈ primeBandSet n ((k : ℝ) + α) ((k : ℝ) + β),
      ∀ i ∈ s, a i * n < p ^ 2)
    (hdvd : (∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) ∣
      (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat)) :
    fracPrimeBandProd n k₀ K α β ∣
      (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat) /
      (∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) := by
  unfold fracPrimeBandProd
  refine prod_primeBandProd_dvd_of_prime_dvd (Finset.Icc k₀ K)
    (fun k => (k : ℝ) + α) (fun k => (k : ℝ) + β) n _
    (fracPrimeBand_pairwiseDisjoint hpos hαβ (by linarith)) ?_
  intro k hk p hp
  have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
  have hk_pos : 0 < (k : ℝ) + α := by linarith
  have hpr : p.Prime := prime_of_mem_primeBandSet hp
  refine prime_dvd_signed_factorial_ratio_of_sum_pos hpr s c a (hsq k hk p hp) hdvd ?_
  have heval : (∑ i ∈ s, c i * ((a i * n / p : ℕ) : ℤ)) =
      (k : ℤ) * (∑ i ∈ s, c i * (a i : ℤ)) + ∑ i ∈ s, c i * (m i : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_div_eq_of_fracPrimeBand hk_pos hα0 hαβ hβ1 hp (hm i hi).1 (hm i hi).2]
    push_cast
    ring
  rw [heval]
  have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  nlinarith

/-- **Asymptotic Fractional Prime-Band Signed Factorial-Ratio Cancellation**:
for all sufficiently large `n`, `fracPrimeBandProd n k₀ K α β` automatically clears the `p^2`
threshold and divides the integer factorial ratio whenever the denominator divides the numerator. -/
theorem eventually_fracPrimeBandProd_dvd_signed_factorial_ratio {k₀ K : ℕ} {α β : ℝ}
    (hpos : 0 < (k₀ : ℝ) + α) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {ι : Type*} (s : Finset ι) (c : ι → ℤ) (a m : ι → ℕ)
    (hm : ∀ i ∈ s, (m i : ℝ) ≤ (a i : ℝ) * α ∧ (a i : ℝ) * β ≤ (m i : ℝ) + 1)
    (hbal : (0 : ℤ) ≤ ∑ i ∈ s, c i * (a i : ℤ))
    (hfloor : (1 : ℤ) ≤ ∑ i ∈ s, c i * (m i : ℤ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) ∣
        (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat)) →
      fracPrimeBandProd n k₀ K α β ∣
        (∏ i ∈ s.filter (fun i => 0 < c i), ((a i * n).factorial) ^ (c i).toNat) /
        (∏ i ∈ s.filter (fun i => c i < 0), ((a i * n).factorial) ^ (-c i).toNat) := by
  let C : ℕ := s.sup a
  have hsq_all : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc k₀ K, ∀ p ∈ primeBandSet n ((k : ℝ) + α) ((k : ℝ) + β),
        C * n < p ^ 2 := by
    by_cases hle : k₀ ≤ K
    · have hK_ge : (k₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hle
      have hK_pos : 0 < (K : ℝ) + β := by linarith
      have hev := eventually_sq_gt_of_mem_primeBandSet hpos hK_pos C
      filter_upwards [hev] with n hn k hk p hp
      have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
      have hka : 0 < (k : ℝ) + α := by linarith
      have hkb : 0 < (k : ℝ) + β := by linarith
      have hmem : p ∈ primeBandSet n ((k₀ : ℝ) + α) ((K : ℝ) + β) := by
        rcases (mem_primeBandSet_iff_ratio hka hkb).mp hp with ⟨hpr, hlo, hhi⟩
        exact (mem_primeBandSet_iff_ratio hpos hK_pos).mpr ⟨hpr, by linarith, by linarith⟩
      exact hn p hmem
    · refine Filter.Eventually.of_forall fun _ k hk => ?_
      have := Finset.mem_Icc.mp hk
      omega
  filter_upwards [hsq_all] with n hsq hdvd
  refine fracPrimeBandProd_dvd_signed_factorial_ratio hpos hα0 hαβ hβ1 s c a m hm hbal hfloor
    ?_ hdvd
  intro k hk p hp i hi
  have hle : a i ≤ C := Finset.le_sup hi
  exact lt_of_le_of_lt (Nat.mul_le_mul_right n hle) (hsq k hk p hp)

end LegendreKummerBridges

end
