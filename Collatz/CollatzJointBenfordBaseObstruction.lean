module

public import Collatz.EnsembleBenfordLaw
public import Collatz.CollatzRenewalAndInspectionParadox
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT
public import Collatz.CollatzBenford
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Exact Three-Way Base-`B` Ensemble-Benford Obstruction Trichotomy (`3^m`, `2^m`, `6^m`),
# Permanent Non-Vanishing Weyl Harmonics, and Multidimensional Joint Benford Independence

This module establishes the complete base-`B` (`B ≥ 2`) ensemble-Benford classification across all
three canonical Collatz dynamics — Compressed `T^k`, Syracuse `S^k`, and Standard `C^k` — at the
full `4.82×`-past-Terras horizon (`0 < c < 2 / log(4/3)` for `T`, `0 < c < 1 / log(4/3)` for `S`,
`0 < c < 3 / log(4/3)` for `C`), together with multidimensional joint Benford independence for
`(T^{k_1}, ..., T^{k_r})` and the exact lag-`1` correlation obstruction:

1. **Part 1 — Exact Log-Rationality & Three-Map Characteristic-Function Contraction Dichotomies**:
   - Pure prime-factorization equivalence: for `a ∈ {2, 3, 6}` and `B ≥ 2`,
     `Real.log a / Real.log B ∈ ℚ` (equivalently `∃ p q : ℤ, q ≠ 0 ∧ p * log B = q * log a`)
     holds iff `∃ m ≥ 1, B = a ^ m`.
   - Exact characteristic-function contraction iff theorems across all nonzero harmonics `h ≠ 0`:
     * Compressed `T^k`: `‖(1 + eUnit(h log_B 3)) / 2‖ = |cos(π h log_B 3)| < 1` ∀ `h ≠ 0`
       iff `¬ ∃ m ≥ 1, B = 3 ^ m`.
     * Syracuse `S^k`: `‖1 / (2 - eUnit(-h log_B 2))‖ < 1` ∀ `h ≠ 0`
       iff `¬ ∃ m ≥ 1, B = 2 ^ m`.
     * Standard `C^k` Golden-Mean transfer matrix `M_C(θ) = !![1/2, (1/2) eUnit θ; 1, 0]`:
       `matInfNorm (M_C(h log_B 6) ^ 3) < 1` ∀ `h ≠ 0` (and every eigenvalue `‖λ‖ < 1`)
       iff `¬ ∃ m ≥ 1, B = 6 ^ m`.

2. **Part 2 — Elementary 1D Euler–Maclaurin Weyl Asymptotics & Exact Three-Way Obstructions**:
   - Elementary telescoping proof (zero Lebesgue integration, zero Riemann integrals, zero infinite
     series): for every `α ≠ 0`,
     `(1/X) ∑_{n=1}^X exp(2π i α log n) - exp(2π i α log X) / (1 + 2π i α) → 0`,
     hence `‖(1/X) ∑_{n=1}^X exp(2π i α log n)‖ → 1 / √(1 + (2π α)^2) > 0`.
   - Exact renewal log-linearization (`4.82×` past Terras) for `T^k` (`0 < c < 2/log(4/3)`) and
     `C^k` (`0 < c < 3/log(4/3)`), yielding exact Weyl-norm convergence:
     * `T^k` at `B = 3^m`: `‖W_T(X, k; 3^m, m)‖ → 1 / √(1 + (2π / log 3)^2) > 17 / 100`,
     * `S^k` at `B = 2^m`: `‖W_S(X, k; 2^m, m)‖ → 1 / √(1 + (2π / log 2)^2) > 10 / 100`,
     * `C^k` at `B = 6^m`: `‖W_C(X, k; 6^m, m)‖ → 1 / √(1 + (2π / log 6)^2) > 27 / 100`.

3. **Part 3 — Complete IFF Classification Across All 3 Maps & Concrete Base-Separation Corollaries**:
   - Exact truncated Abel-telescoping renewal coupling (`tv_fixed_horizon_odd_Icc` + exact binomial
     and Golden-Mean matrix generating identities) proving Weyl decay and mantissa equidistribution
     up to the full `4.82×`-past-Terras horizon iff `B ≠ 3^m` (`T^k`), `B ≠ 2^m` (`S^k`), `B ≠ 6^m`
     (`C^k`).
   - Stark base-separation corollaries: `B = 3` (Benford for `S^k, C^k`, fails `T^k`), `B = 4`
     (Benford for `T^k, C^k`, fails `S^k`), `B = 6` (Benford for `T^k, S^k`, fails `C^k`), and
     `B = 10` (Benford for all three maps simultaneously).

4. **Part 4 — Multidimensional Joint Benford Independence vs Exact Lag-`1` Obstruction**:
   - Exact lag-`1` two-line concentration (`y - x ≡ -log_B 2` or `log_B(3/2) (mod 1)`) and exact
     cross-harmonic limit `(1/2)(eUnit(-log_B 2) + eUnit(log_B(3/2)))` (nonzero iff `B ≠ 9` for
     `B ≥ 3`, with `h = 2` harmonic of norm `1` at `B = 9`), refuting lag-`1` 2D independence for
     every `B ≥ 2`.
   - Full `r`-dimensional joint Benford independence (`r ≥ 1`, `B ≠ 3^m`,
     `0 < c_0 < ... < c_{r-1} < 2 / log(4/3)`): joint `r`-D Weyl vanishing via `tv_donsker_increments`
     and nested Abel telescoping, joint `r`-D half-open/closed box equidistribution, and joint `r`-D
     leading-digit independence `→ ∏ log_B(1 + 1 / d_j)`.

5. **Part 5 — Master Capstone**: `collatz_joint_benford_base_obstruction_master`.
-/

namespace CollatzJointBenfordBaseObstruction

open Matrix

private theorem filter_card_eq_of_iff {α : Type*} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card :=
  congrArg Finset.card (Finset.ext fun x => by
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).mp hp⟩, fun ⟨hx, hq⟩ => ⟨hx, (h x hx).mpr hq⟩⟩)

private theorem syrSumLaw_le_eq_sum_range (m D : ℕ) :
    syrSumLaw m (fun S => S ≤ D) = ∑ S ∈ Finset.range (D + 1), syrSumProb m S := by
  rw [syrSumLaw_eq_trunc_of_bdd (L := D + 1) (fun S hS => by omega)]
  unfold syrSumLawTrunc
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.lt_succ_iff.mp h⟩⟩

private theorem syrSumLaw_not_gt_eq_sum_range (m D : ℕ) :
    syrSumLaw m (fun S => ¬ D < S) = ∑ S ∈ Finset.range (D + 1), syrSumProb m S := by
  rw [syrSumLaw_congr m (fun S => not_lt)]
  exact syrSumLaw_le_eq_sum_range m D

private theorem probOddIcc_or_le (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun n => P n ∨ Q n) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : @Finset.filter _ (fun n => P n ∨ Q n) (Classical.decPred _) (oddIcc X) ⊆
      @Finset.filter _ P (Classical.decPred _) (oddIcc X) ∪
      @Finset.filter _ Q (Classical.decPred _) (oddIcc X) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases hn.2 with h | h <;> [exact Or.inl ⟨hn.1, h⟩; exact Or.inr ⟨hn.1, h⟩]
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem real_prod_le_prod_jb {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-!
## Part 1: Exact Log-Rationality & Three-Map Characteristic-Function Contraction Dichotomies
-/

section Part1LogRationalityAndContraction

/-- Compressed-Collatz single-step characteristic multiplier `(1 + e^{2π i h log_B 3}) / 2`. -/
noncomputable def compCharFun (B : ℕ) (h : ℤ) : ℂ :=
  ((1 : ℂ) + eUnit ((h : ℝ) * logBase B 3)) / 2

/-- Golden-Mean `2 × 2` transfer matrix `M_C(θ) = [[1/2, (1/2) e^{2π i θ}], [1, 0]]` governing
standard uncompressed Collatz odd-step counting on parity states. -/
noncomputable def stdTransferMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ) * eUnit θ; (1 : ℂ), (0 : ℂ)]

/-- Row-sum `ℓ^∞` operator norm `max_i ∑_j ‖A i j‖` on `2 × 2` complex matrices. -/
noncomputable def matInfNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)

/-- Standard uncompressed Collatz ensemble Weyl exponential sum on `S : Finset ℕ`. -/
noncomputable def stdEnsembleWeyl (S : Finset ℕ) (b m : ℕ) (h : ℤ) : ℂ :=
  (((1 / (S.card : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ S, eUnit ((h : ℝ) * logBase b (collatzIter m n : ℝ))

/-- Multidimensional `r`-tuple compressed-Collatz ensemble Weyl exponential sum on `S : Finset ℕ`. -/
noncomputable def jointCompEnsembleWeyl {r : ℕ} (S : Finset ℕ) (b : ℕ)
    (k : Fin r → ℕ) (h : Fin r → ℤ) : ℂ :=
  (((1 / (S.card : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ S, eUnit (∑ j : Fin r, (h j : ℝ) * logBase b (compIter (k j) n : ℝ))

/-- Universal pure-number-theoretic power-extraction lemma: if `a ≥ 2` has at least one prime `p`
with `a.factorization p = 1` (covering `a = 2, 3, 6` and every squarefree `a ≥ 2`), and
`B ^ u = a ^ v` with `u ≥ 1`, `v ≥ 1`, then `∃ m ≥ 1, B = a ^ m`. -/
theorem exists_pow_eq_of_pow_eq_pow_of_factorization_one {a B p u v : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) (hp : a.factorization p = 1)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (heq : B ^ u = a ^ v) :
    ∃ m : ℕ, 1 ≤ m ∧ B = a ^ m := by
  have _ := ha; have _ := hB
  set g : ℕ := Nat.gcd u v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v (by omega)
  set u' : ℕ := u / g
  set v' : ℕ := v / g
  have hu_eq : u = u' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left u v)).symm
  have hv_eq : v = v' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right u v)).symm
  have hu'_pos : 1 ≤ u' := by
    by_contra h0
    have : u' = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [this, zero_mul] at hu_eq; omega
  have hv'_pos : 1 ≤ v' := by
    by_contra h0
    have : v' = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [this, zero_mul] at hv_eq; omega
  have hcop : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hpow_g : (B ^ u') ^ g = (a ^ v') ^ g := by
    rw [← pow_mul, ← pow_mul, ← hu_eq, ← hv_eq]; exact heq
  have hpow_red : B ^ u' = a ^ v' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)) hpow_g
    · exact ne_of_gt (Nat.pow_lt_pow_left hgt (by omega)) hpow_g
  have hfact := congrArg (fun n : ℕ => n.factorization p) hpow_red
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp, mul_one] at hfact
  have hdvd : u' ∣ v' := ⟨B.factorization p, hfact.symm⟩
  have hu'1 : u' = 1 := by
    have h1 : u' ∣ Nat.gcd u' v' := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at h1
    exact Nat.dvd_one.mp h1
  refine ⟨v', hv'_pos, ?_⟩
  simpa [hu'1] using hpow_red

/-- Exact log-rationality equivalence (integer-linear and rational-ratio forms) for any `a ≥ 2`
having a prime factor of multiplicity `1` and any base `B ≥ 2`. -/
theorem log_ratio_rat_iff_exists_pow {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B)
    (hfac : ∃ p : ℕ, a.factorization p = 1) :
    ((∃ p q : ℤ, q ≠ 0 ∧ (p : ℝ) * Real.log (B : ℝ) = (q : ℝ) * Real.log (a : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = a ^ m) ∧
    ((∃ r : ℚ, Real.log (a : ℝ) / Real.log (B : ℝ) = (r : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = a ^ m) := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have h1 : (∃ p q : ℤ, q ≠ 0 ∧ (p : ℝ) * Real.log (B : ℝ) = (q : ℝ) * Real.log (a : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = a ^ m := by
    constructor
    · rintro ⟨p, q, hq, heq⟩
      have hp_ne : p ≠ 0 := by
        intro hp0; rw [hp0, Int.cast_zero, zero_mul] at heq
        have hq0 : (q : ℝ) = 0 := (mul_eq_zero.mp heq.symm).resolve_right hloga.ne'
        exact hq (Int.cast_eq_zero.mp hq0)
      have hpos_pair : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ (u : ℝ) * Real.log (B : ℝ) = (v : ℝ) * Real.log (a : ℝ) := by
        rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
        · have hp_neg : p < 0 := by
            by_contra hp_nn
            have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 0 ≤ p by omega)
            have hqR : (q : ℝ) < 0 := by exact_mod_cast hq_neg
            nlinarith only [hpR, hqR, hloga, hlogB, heq]
          refine ⟨(-p).toNat, (-q).toNat, by omega, by omega, ?_⟩
          have huR : (((-p).toNat : ℕ) : ℝ) = -(p : ℝ) := by
            have : ((-p).toNat : ℤ) = -p := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have hvR : (((-q).toNat : ℕ) : ℝ) = -(q : ℝ) := by
            have : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [huR, hvR]; linarith only [heq]
        · have hp_pos : 0 < p := by
            by_contra hp_np
            have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast (show p ≤ 0 by omega)
            have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
            nlinarith only [hpR, hqR, hloga, hlogB, heq]
          refine ⟨p.toNat, q.toNat, by omega, by omega, ?_⟩
          have huR : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by
            have : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have hvR : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
            have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [huR, hvR]; exact heq
      rcases hpos_pair with ⟨u, v, hu, hv, huv⟩
      have hpowR : ((B ^ u : ℕ) : ℝ) = ((a ^ v : ℕ) : ℝ) := by
        have h1 : Real.log ((B ^ u : ℕ) : ℝ) = Real.log ((a ^ v : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]; exact huv
        have hexp := congrArg Real.exp h1
        rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
      have hpow : B ^ u = a ^ v := by exact_mod_cast hpowR
      rcases hfac with ⟨pr, hpr⟩
      exact exists_pow_eq_of_pow_eq_pow_of_factorization_one ha hB hpr hu hv hpow
    · rintro ⟨m, hm, rfl⟩
      refine ⟨1, (m : ℤ), by omega, ?_⟩
      push_cast; rw [Real.log_pow]; ring
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    apply h1.mp
    refine ⟨r.num, (r.den : ℤ), by exact_mod_cast r.den_nz, ?_⟩
    have hr' : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    rw [hr'] at hr
    have hden_ne : ((r.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmul := (div_eq_div_iff hlogB.ne' hden_ne).mp hr
    push_cast; linarith only [hmul]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨1 / (m : ℚ), ?_⟩
    push_cast
    rw [Real.log_pow]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hloga.ne', hm_ne]

/-- Exact Base-`2` log-rationality equivalence: `log 2 / log B ∈ ℚ ↔ ∃ m ≥ 1, B = 2^m`. -/
theorem log_two_ratio_rat_iff_pow_two {B : ℕ} (hB : 2 ≤ B) :
    ((∃ p q : ℤ, q ≠ 0 ∧ (p : ℝ) * Real.log (B : ℝ) = (q : ℝ) * Real.log 2) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m) ∧
    ((∃ r : ℚ, Real.log 2 / Real.log (B : ℝ) = (r : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m) := by
  have h := log_ratio_rat_iff_exists_pow (a := 2) (B := B) (by decide) hB
    ⟨2, by rw [Nat.Prime.factorization_self Nat.prime_two]⟩
  simpa using h

/-- Exact Base-`3` log-rationality equivalence: `log 3 / log B ∈ ℚ ↔ ∃ m ≥ 1, B = 3^m`. -/
theorem log_three_ratio_rat_iff_pow_three {B : ℕ} (hB : 2 ≤ B) :
    ((∃ p q : ℤ, q ≠ 0 ∧ (p : ℝ) * Real.log (B : ℝ) = (q : ℝ) * Real.log 3) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m) ∧
    ((∃ r : ℚ, Real.log 3 / Real.log (B : ℝ) = (r : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m) := by
  have h := log_ratio_rat_iff_exists_pow (a := 3) (B := B) (by decide) hB
    ⟨3, by rw [Nat.Prime.factorization_self Nat.prime_three]⟩
  simpa using h

/-- Exact Base-`6` log-rationality equivalence: `log 6 / log B ∈ ℚ ↔ ∃ m ≥ 1, B = 6^m`. -/
theorem log_six_ratio_rat_iff_pow_six {B : ℕ} (hB : 2 ≤ B) :
    ((∃ p q : ℤ, q ≠ 0 ∧ (p : ℝ) * Real.log (B : ℝ) = (q : ℝ) * Real.log 6) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m) ∧
    ((∃ r : ℚ, Real.log 6 / Real.log (B : ℝ) = (r : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m) := by
  have hfac6 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have h := log_ratio_rat_iff_exists_pow (a := 6) (B := B) (by decide) hB ⟨2, hfac6⟩
  simpa using h

/-- Unit-circle triviality criterion: `eUnit x = 1 ↔ ∃ k : ℤ, x = k`. -/
theorem eUnit_eq_one_iff_exists_int (x : ℝ) :
    eUnit x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  unfold eUnit
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hmul : (x : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) =
        (k : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      push_cast at hk; linear_combination hk
    have hcx : (x : ℂ) = (k : ℂ) := mul_right_cancel₀ hne hmul
    exact_mod_cast hcx
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

/-- Exact harmonic resonance criterion: for `a ≥ 2` with a multiplicity-`1` prime factor and `B ≥ 2`,
there exists a nonzero integer harmonic `h` with `eUnit (h * logBase B a) = 1` iff `∃ m ≥ 1, B = a^m`. -/
theorem exists_nz_eUnit_logBase_eq_one_iff {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B)
    (hfac : ∃ p : ℕ, a.factorization p = 1) :
    (∃ h : ℤ, h ≠ 0 ∧ eUnit ((h : ℝ) * logBase B (a : ℝ)) = 1) ↔
      ∃ m : ℕ, 1 ≤ m ∧ B = a ^ m := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  rw [← (log_ratio_rat_iff_exists_pow ha hB hfac).1]
  constructor
  · rintro ⟨h, hh, he1⟩
    rcases (eUnit_eq_one_iff_exists_int _).mp he1 with ⟨k, hk⟩
    refine ⟨k, h, hh, ?_⟩
    unfold logBase at hk
    have h1 := congrArg (· * Real.log (B : ℝ)) hk
    rw [mul_div_assoc', div_mul_cancel₀ _ hlogB.ne'] at h1
    linarith only [h1]
  · rintro ⟨p, q, hq, heq⟩
    refine ⟨q, hq, (eUnit_eq_one_iff_exists_int _).mpr ⟨p, ?_⟩⟩
    unfold logBase
    rw [mul_div_assoc', div_eq_iff hlogB.ne']
    linarith only [heq]

/-- Compressed-Collatz characteristic-function modulus identity. -/
theorem compCharFun_norm_eq_abs_cos (B : ℕ) (h : ℤ) :
    ‖compCharFun B h‖ = |Real.cos (Real.pi * ((h : ℝ) * logBase B 3))| :=
  norm_half_one_add_eUnit_eq_abs_cos _

/-- **Part 1(a) — Exact Compressed `T^k` Characteristic-Function Contraction Dichotomy**:
`‖(1 + e^{2π i h log_B 3}) / 2‖ = |cos(π h log_B 3)| < 1` for EVERY `h ≠ 0` iff `¬ ∃ m ≥ 1, B = 3^m`. -/
theorem compCharFun_all_lt_one_iff_not_pow_three {B : ℕ} (hB : 2 ≤ B) :
    (∀ h : ℤ, h ≠ 0 → ‖compCharFun B h‖ < 1) ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m := by
  have hfac3 : ∃ p : ℕ, (3 : ℕ).factorization p = 1 :=
    ⟨3, by rw [Nat.Prime.factorization_self Nat.prime_three]⟩
  rw [← exists_nz_eUnit_logBase_eq_one_iff (a := 3) (by decide) hB hfac3]
  have hpt : ∀ x : ℝ, ‖((1 : ℂ) + eUnit x) / 2‖ < 1 ↔ eUnit x ≠ 1 := fun x => by
    rw [norm_half_one_add_eUnit_eq_abs_cos]
    constructor
    · intro hlt he1
      rcases (eUnit_eq_one_iff_exists_int x).mp he1 with ⟨k, rfl⟩
      have hcos : |Real.cos (Real.pi * (k : ℝ))| = 1 := by
        rw [mul_comm, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, _root_.one_zpow]
      linarith only [hlt, hcos]
    · intro hne
      refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun heq => hne ?_
      have hcsq : Real.cos (Real.pi * x) ^ 2 = 1 := by
        have := congrArg (· ^ 2) heq; rwa [sq_abs, one_pow] at this
      have hcos2 : Real.cos (2 * Real.pi * x) = 1 := by
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, hcsq]; ring
      have hsin2 : Real.sin (2 * Real.pi * x) = 0 := by
        have h := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
        rw [hcos2] at h; nlinarith only [h]
      apply Complex.ext
      · rw [eUnit_re, Complex.one_re, hcos2]
      · rw [eUnit_im, Complex.one_im, hsin2]
  constructor
  · rintro hall ⟨h, hh, he1⟩
    exact (hpt _).mp (hall h hh) (by simpa using he1)
  · intro hno h hh
    refine (hpt _).mpr fun he1 => hno ⟨h, hh, by simpa using he1⟩

/-- **Part 1(b) — Exact Syracuse `S^k` Characteristic-Function Contraction Dichotomy**:
`‖1 / (2 - e^{-2π i h log_B 2})‖ < 1` for EVERY `h ≠ 0` iff `¬ ∃ m ≥ 1, B = 2^m`. -/
theorem geomCharInf_all_lt_one_iff_not_pow_two {B : ℕ} (hB : 2 ≤ B) :
    (∀ h : ℤ, h ≠ 0 → ‖geomCharInf B h‖ < 1) ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m := by
  have hfac2 : ∃ p : ℕ, (2 : ℕ).factorization p = 1 :=
    ⟨2, by rw [Nat.Prime.factorization_self Nat.prime_two]⟩
  rw [← exists_nz_eUnit_logBase_eq_one_iff (a := 2) (by decide) hB hfac2]
  have hpt : ∀ x : ℝ, ‖(1 : ℂ) / (2 - eUnit (-x))‖ < 1 ↔ eUnit x ≠ 1 := fun x => by
    have hnorm_sq : ‖(2 : ℂ) - eUnit (-x)‖ ^ 2 = 5 - 4 * Real.cos (2 * Real.pi * x) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, eUnit_re, eUnit_im]
      have h2re : (2 : ℂ).re = 2 := rfl
      have h2im : (2 : ℂ).im = 0 := rfl
      rw [h2re, h2im, show 2 * Real.pi * -x = -(2 * Real.pi * x) by ring,
        Real.cos_neg, Real.sin_neg]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      nlinarith only [hcs]
    have hden_ge1 : (1 : ℝ) ≤ ‖(2 : ℂ) - eUnit (-x)‖ := by
      have h1 : (1 : ℝ) ≤ ‖(2 : ℂ) - eUnit (-x)‖ ^ 2 := by
        rw [hnorm_sq]; linarith only [Real.cos_le_one (2 * Real.pi * x)]
      have hnn : 0 ≤ ‖(2 : ℂ) - eUnit (-x)‖ := norm_nonneg _
      nlinarith only [h1, hnn]
    have hden_pos : 0 < ‖(2 : ℂ) - eUnit (-x)‖ := by linarith only [hden_ge1]
    rw [norm_div, norm_one, div_lt_one hden_pos]
    constructor
    · intro hgt he1
      have hcos : Real.cos (2 * Real.pi * x) = 1 := by
        have := congrArg Complex.re he1; rwa [eUnit_re, Complex.one_re] at this
      rw [hcos] at hnorm_sq
      nlinarith only [hgt, hnorm_sq]
    · intro hne
      have hcos_lt : Real.cos (2 * Real.pi * x) < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos => hne ?_
        have hsin : Real.sin (2 * Real.pi * x) = 0 := by
          have h := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
          rw [hcos] at h; nlinarith only [h]
        apply Complex.ext
        · rw [eUnit_re, Complex.one_re, hcos]
        · rw [eUnit_im, Complex.one_im, hsin]
      have hsq : (1 : ℝ) < ‖(2 : ℂ) - eUnit (-x)‖ ^ 2 := by rw [hnorm_sq]; linarith only [hcos_lt]
      have hnn : 0 ≤ ‖(2 : ℂ) - eUnit (-x)‖ := norm_nonneg _
      nlinarith only [hsq, hnn]
  have hnorm_g : ∀ h : ℤ,
      ‖geomCharInf B h‖ = ‖(1 : ℂ) / (2 - eUnit (-((h : ℝ) * logBase B 2)))‖ := fun h => by
    unfold geomCharInf
    rw [norm_mul, eUnit_norm, one_mul, norm_div, eUnit_norm, norm_div, norm_one]
    have hneg : -((h : ℝ) * logBase B 2) = -(h : ℝ) * logBase B 2 := by ring
    rw [hneg]
  constructor
  · rintro hall ⟨h, hh, he1⟩
    have hlt := hall h hh
    rw [hnorm_g h] at hlt
    exact (hpt _).mp hlt (by simpa using he1)
  · intro hno h hh
    rw [hnorm_g h]
    refine (hpt _).mpr fun he1 => hno ⟨h, hh, by simpa using he1⟩

/-! ### 1.2 Golden-Mean `2 × 2` Transfer Matrix Contraction (`stdTransferMat`) -/

theorem matInfNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ matInfNorm A := by
  unfold matInfNorm
  exact le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_left _ _)

theorem matInfNorm_one : matInfNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  unfold matInfNorm
  simp

theorem matInfNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  have hrow : ∀ i : Fin 2, ‖(A * B) i 0‖ + ‖(A * B) i 1‖ ≤ matInfNorm A * matInfNorm B := by
    intro i
    have h0 : ‖(A * B) i 0‖ ≤ ‖A i 0‖ * ‖B 0 0‖ + ‖A i 1‖ * ‖B 1 0‖ := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul])
    have h1 : ‖(A * B) i 1‖ ≤ ‖A i 0‖ * ‖B 0 1‖ + ‖A i 1‖ * ‖B 1 1‖ := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul])
    have hB0 : ‖B 0 0‖ + ‖B 0 1‖ ≤ matInfNorm B := le_max_left _ _
    have hB1 : ‖B 1 0‖ + ‖B 1 1‖ ≤ matInfNorm B := le_max_right _ _
    have hAi : ‖A i 0‖ + ‖A i 1‖ ≤ matInfNorm A := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hcomb :
        ‖A i 0‖ * (‖B 0 0‖ + ‖B 0 1‖) + ‖A i 1‖ * (‖B 1 0‖ + ‖B 1 1‖) ≤
          (‖A i 0‖ + ‖A i 1‖) * matInfNorm B := by
      have ha := mul_le_mul_of_nonneg_left hB0 (norm_nonneg (A i 0))
      have hb := mul_le_mul_of_nonneg_left hB1 (norm_nonneg (A i 1))
      linarith only [ha, hb]
    have hfin := mul_le_mul_of_nonneg_right hAi (matInfNorm_nonneg B)
    linarith only [h0, h1, hcomb, hfin]
  unfold matInfNorm
  exact max_le (hrow 0) (hrow 1)

theorem matInfNorm_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (i : Fin 2) :
    ‖(A *ᵥ v) i‖ ≤ matInfNorm A * max ‖v 0‖ ‖v 1‖ := by
  have h1 : ‖(A *ᵥ v) i‖ ≤ ‖A i 0‖ * ‖v 0‖ + ‖A i 1‖ * ‖v 1‖ := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul])
  have hv0 : ‖v 0‖ ≤ max ‖v 0‖ ‖v 1‖ := le_max_left _ _
  have hv1 : ‖v 1‖ ≤ max ‖v 0‖ ‖v 1‖ := le_max_right _ _
  have hAi : ‖A i 0‖ + ‖A i 1‖ ≤ matInfNorm A := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv_nn : 0 ≤ max ‖v 0‖ ‖v 1‖ := le_trans (norm_nonneg _) hv0
  have ha := mul_le_mul_of_nonneg_left hv0 (norm_nonneg (A i 0))
  have hb := mul_le_mul_of_nonneg_left hv1 (norm_nonneg (A i 1))
  have hc := mul_le_mul_of_nonneg_right hAi hv_nn
  linarith only [h1, ha, hb, hc]

theorem matInfNorm_stdTransferMat_eq_one (θ : ℝ) :
    matInfNorm (stdTransferMat θ) = 1 := by
  unfold matInfNorm stdTransferMat
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, eUnit_norm, mul_one, norm_one, norm_zero, add_zero]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]; norm_num

theorem matInfNorm_stdTransferMat_pow_le (θ : ℝ) (k : ℕ) :
    matInfNorm (stdTransferMat θ ^ k) ≤ (matInfNorm (stdTransferMat θ ^ 3)) ^ (k / 3) := by
  have hpow_le : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ), matInfNorm (A ^ n) ≤ matInfNorm A ^ n := by
    intro A n
    induction n with
    | zero => simp [matInfNorm_one]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (matInfNorm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (matInfNorm_nonneg A))
  have hdiv := (Nat.div_add_mod k 3).symm
  have hsplit : stdTransferMat θ ^ k = (stdTransferMat θ ^ 3) ^ (k / 3) * stdTransferMat θ ^ (k % 3) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [hsplit]
  have hrem : matInfNorm (stdTransferMat θ ^ (k % 3)) ≤ 1 := by
    calc matInfNorm (stdTransferMat θ ^ (k % 3))
        ≤ matInfNorm (stdTransferMat θ) ^ (k % 3) := hpow_le _ _
      _ = 1 := by rw [matInfNorm_stdTransferMat_eq_one, one_pow]
  calc matInfNorm ((stdTransferMat θ ^ 3) ^ (k / 3) * stdTransferMat θ ^ (k % 3))
      ≤ matInfNorm ((stdTransferMat θ ^ 3) ^ (k / 3)) * matInfNorm (stdTransferMat θ ^ (k % 3)) :=
        matInfNorm_mul_le _ _
    _ ≤ (matInfNorm (stdTransferMat θ ^ 3)) ^ (k / 3) * 1 :=
        mul_le_mul (hpow_le _ _) hrem (matInfNorm_nonneg _) (pow_nonneg (matInfNorm_nonneg _) _)
    _ = (matInfNorm (stdTransferMat θ ^ 3)) ^ (k / 3) := mul_one _

/-- Exact explicit entries of `stdTransferMat θ ^ 3`. -/
theorem stdTransferMat_cube_eq (θ : ℝ) :
    stdTransferMat θ ^ 3 =
      !![(1 / 8 : ℂ) + (1 / 2 : ℂ) * eUnit θ,
         (1 / 8 : ℂ) * eUnit θ + (1 / 4 : ℂ) * eUnit θ ^ 2;
         (1 / 4 : ℂ) + (1 / 2 : ℂ) * eUnit θ,
         (1 / 4 : ℂ) * eUnit θ] := by
  set z : ℂ := eUnit θ
  have h3 : stdTransferMat θ ^ 3 = stdTransferMat θ * (stdTransferMat θ * stdTransferMat θ) := by
    rw [pow_succ, pow_succ, pow_one, mul_assoc]
  rw [h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdTransferMat, z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Golden-Mean Cube Contraction Equivalence**:
`matInfNorm (stdTransferMat θ ^ 3) < 1 ↔ eUnit θ ≠ 1`. -/
theorem stdTransferMat_cube_infNorm_lt_one_iff (θ : ℝ) :
    matInfNorm (stdTransferMat θ ^ 3) < 1 ↔ eUnit θ ≠ 1 := by
  set z : ℂ := eUnit θ
  have hz_norm : ‖z‖ = 1 := eUnit_norm θ
  rw [stdTransferMat_cube_eq θ]
  unfold matInfNorm
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnorm_ab : ∀ a b : ℝ, 0 < a → 0 < b →
      (‖(a : ℂ) + (b : ℂ) * z‖ < a + b ↔ z ≠ 1) := by
    intro a b ha hb
    have hsq : ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (2 * Real.pi * θ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
      have hre : z.re = Real.cos (2 * Real.pi * θ) := eUnit_re θ
      have him : z.im = Real.sin (2 * Real.pi * θ) := eUnit_im θ
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
      nlinarith only [hcs]
    have hnn : 0 ≤ ‖(a : ℂ) + (b : ℂ) * z‖ := norm_nonneg _
    constructor
    · intro hlt hz1
      have hcos : Real.cos (2 * Real.pi * θ) = 1 := by
        have := congrArg Complex.re hz1; rwa [eUnit_re, Complex.one_re] at this
      rw [hcos] at hsq
      nlinarith only [hlt, hsq, ha, hb, hnn]
    · intro hne
      have hcos_lt : Real.cos (2 * Real.pi * θ) < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos => hne ?_
        have hsin : Real.sin (2 * Real.pi * θ) = 0 := by
          have h := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
          rw [hcos] at h; nlinarith only [h]
        apply Complex.ext
        · rw [eUnit_re, Complex.one_re, hcos]
        · rw [eUnit_im, Complex.one_im, hsin]
      have hsq_lt : ‖(a : ℂ) + (b : ℂ) * z‖ ^ 2 < (a + b) ^ 2 := by
        have hab2 : 0 < 2 * a * b := by positivity
        rw [hsq]; nlinarith only [hcos_lt, hab2]
      nlinarith only [hsq_lt, ha, hb, hnn]
  have h14_eq : ‖(1 / 4 : ℂ) * z‖ = (1 / 4 : ℝ) := by
    rw [norm_mul, hz_norm, mul_one]; norm_num
  have hrow0_b : ‖(1 / 8 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2‖ = ‖((1 / 8 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * z‖ := by
    have hfac : (1 / 8 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2 = z * (((1 / 8 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * z) := by
      push_cast; ring
    rw [hfac, norm_mul, hz_norm, one_mul]
  rw [h14_eq, hrow0_b, max_lt_iff]
  constructor
  · rintro ⟨_, hrow1⟩
    have hlt : ‖((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z‖ < (1 / 4 : ℝ) + (1 / 2 : ℝ) := by
      have : ((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z = (1 / 4 : ℂ) + (1 / 2 : ℂ) * z := by push_cast; ring
      rw [this]; linarith only [hrow1]
    exact (hnorm_ab (1 / 4) (1 / 2) (by norm_num) (by norm_num)).mp hlt
  · intro hne
    have ha := (hnorm_ab (1 / 8) (1 / 2) (by norm_num) (by norm_num)).mpr hne
    have hb := (hnorm_ab (1 / 8) (1 / 4) (by norm_num) (by norm_num)).mpr hne
    have hc := (hnorm_ab (1 / 4) (1 / 2) (by norm_num) (by norm_num)).mpr hne
    have hca : ((1 / 8 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z = (1 / 8 : ℂ) + (1 / 2 : ℂ) * z := by push_cast; ring
    have hcc : ((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z = (1 / 4 : ℂ) + (1 / 2 : ℂ) * z := by push_cast; ring
    rw [hca] at ha; rw [hcc] at hc
    constructor <;> linarith only [ha, hb, hc]

/-- **Golden-Mean Eigenvalue Spectral-Radius Dichotomy**:
every root `lam` of `lam^2 - (1/2) lam - (1/2) eUnit θ = 0` satisfies `‖lam‖ < 1` iff `eUnit θ ≠ 1`. -/
theorem stdTransferMat_eig_norm_lt_one_iff (θ : ℝ) :
    (∀ lam : ℂ, lam ^ 2 - (1 / 2 : ℂ) * lam - (1 / 2 : ℂ) * eUnit θ = 0 → ‖lam‖ < 1) ↔
      eUnit θ ≠ 1 := by
  constructor
  · intro hall he1
    have h1 := hall 1 (by rw [he1]; ring)
    norm_num at h1
  · intro hne lam hroot
    by_contra hge
    have hge1 : 1 ≤ ‖lam‖ := not_lt.mp hge
    have hlam2 : lam ^ 2 = (1 / 2 : ℂ) * lam + (1 / 2 : ℂ) * eUnit θ := by linear_combination hroot
    have htri : ‖lam‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖lam‖ + (1 / 2 : ℝ) := by
      calc ‖lam‖ ^ 2 = ‖lam ^ 2‖ := (norm_pow lam 2).symm
        _ = ‖(1 / 2 : ℂ) * lam + (1 / 2 : ℂ) * eUnit θ‖ := by rw [hlam2]
        _ ≤ ‖(1 / 2 : ℂ) * lam‖ + ‖(1 / 2 : ℂ) * eUnit θ‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖lam‖ + (1 / 2 : ℝ) := by
          rw [norm_mul, norm_mul, eUnit_norm, mul_one, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hnorm1 : ‖lam‖ = 1 := by nlinarith only [hge1, htri]
    have hsum2 : ‖lam + eUnit θ‖ = 2 := by
      have h1 : lam + eUnit θ = (2 : ℂ) * lam ^ 2 := by linear_combination -2 * hroot
      rw [h1, norm_mul, Complex.norm_ofNat, norm_pow, hnorm1]; norm_num
    have hpar : ‖lam - eUnit θ‖ ^ 2 = 0 := by
      have h1 : ‖lam + eUnit θ‖ ^ 2 + ‖lam - eUnit θ‖ ^ 2 = 2 * (‖lam‖ ^ 2 + ‖eUnit θ‖ ^ 2) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im]
        ring
      rw [hsum2, hnorm1, eUnit_norm] at h1
      nlinarith only [h1]
    have hlam_eq : lam = eUnit θ := by
      have h0 : ‖lam - eUnit θ‖ = 0 := by nlinarith only [hpar, norm_nonneg (lam - eUnit θ)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [hlam_eq] at hroot
    have hquad : eUnit θ * (eUnit θ - 1) = 0 := by linear_combination hroot
    have hz_ne0 : eUnit θ ≠ 0 := by
      intro h0; have := eUnit_norm θ; rw [h0, norm_zero] at this; norm_num at this
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left hz_ne0))

/-- **Part 1(c) — Exact Standard `C^k` Golden-Mean Contraction Dichotomy**:
`matInfNorm (stdTransferMat (h * logBase B 6) ^ 3) < 1` for EVERY `h ≠ 0`
iff `¬ ∃ m ≥ 1, B = 6^m`. -/
theorem stdTransferMat_all_lt_one_iff_not_pow_six {B : ℕ} (hB : 2 ≤ B) :
    (∀ h : ℤ, h ≠ 0 → matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3) < 1) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m := by
  have hfac6 : ∃ p : ℕ, (6 : ℕ).factorization p = 1 :=
    ⟨2, by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]⟩
  rw [← exists_nz_eUnit_logBase_eq_one_iff (a := 6) (by decide) hB hfac6]
  constructor
  · rintro hall ⟨h, hh, he1⟩
    exact (stdTransferMat_cube_infNorm_lt_one_iff _).mp (hall h hh) (by simpa using he1)
  · intro hno h hh
    refine (stdTransferMat_cube_infNorm_lt_one_iff _).mpr fun he1 => hno ⟨h, hh, by simpa using he1⟩

end Part1LogRationalityAndContraction

/-!
## Part 2: Elementary 1D Euler–Maclaurin Weyl Asymptotics & Exact Three-Way Base Obstructions
-/

section Part2WeylAsymptoticsAndBaseObstructions

/-- Elementary complex-exponential quadratic error bound for ALL real `t`:
`‖exp (I * t) - (1 + I * t)‖ ≤ 3 * t^2`. -/
private theorem norm_exp_I_sub_one_add_le_all (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ))‖ ≤ 3 * t ^ 2 := by
  have hre : (Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ))).re = Real.cos t - 1 := by
    rw [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ))).im = Real.sin t - t := by
    rw [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hcos : |Real.cos t - 1| ≤ t ^ 2 := by
    have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      have hcs := Real.cos_sq_add_sin_sq (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at this
      linarith only [this, hcs]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      simpa [sq_abs] using this
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [Real.cos_le_one t])]
    nlinarith only [h1, hsq]
  have hsin : |Real.sin t - t| ≤ 2 * t ^ 2 := by
    by_cases h1 : |t| ≤ 1
    · have hpos_case : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |Real.sin u - u| ≤ u ^ 2 := by
        intro u hu0 hu1
        by_cases h0 : u = 0
        · subst h0; simp
        · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
          have hle : Real.sin u ≤ u := Real.sin_le hu0
          have hgt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
          have hcub : u ^ 3 / 6 ≤ u ^ 2 := by nlinarith only [hu0, hu1]
          linarith only [hgt, hcub]
      rcases le_or_gt 0 t with ht0 | ht0
      · have hle := hpos_case t ht0 (by rwa [abs_of_nonneg ht0] at h1)
        linarith only [hle, sq_nonneg t]
      · have hle := hpos_case (-t) (by linarith only [ht0]) (by rwa [abs_of_neg ht0] at h1)
        rw [Real.sin_neg, show -Real.sin t - -t = -(Real.sin t - t) by ring, abs_neg, neg_sq] at hle
        linarith only [hle, sq_nonneg t]
    · have hgt : 1 < |t| := not_le.mp h1
      have htri : |Real.sin t - t| ≤ |Real.sin t| + |t| := by
        simpa [sub_eq_add_neg] using abs_add_le (Real.sin t) (-t)
      have hle : |Real.sin t| + |t| ≤ 1 + |t| := by linarith only [Real.abs_sin_le_one t]
      have hsq : 1 + |t| ≤ 2 * t ^ 2 := by
        have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith only [hgt, htsq]
      linarith only [htri, hle, hsq]
  have hnorm_le : ‖Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ))‖ ≤
      |Real.cos t - 1| + |Real.sin t - t| := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ)))
    rwa [hre, him] at h
  linarith only [hnorm_le, hcos, hsin]

/-- Elementary harmonic-sum upper bound `∑_{n=1}^X (1 / n) ≤ 1 + log X` for `X ≥ 1`. -/
private theorem sum_inv_Icc_le_one_add_log_jb {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  induction X with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hle
        have heq : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp [hpos2.ne']; ring
        linarith only [hle, heq]
      linarith only [ih hm1, hstep]

/-- **Part 2(a) — Quantitative Elementary 1D Euler–Maclaurin Weyl-Harmonic Asymptotic**:
for EVERY nonzero real `α ≠ 0` and EVERY `X ≥ 1`, letting `ω = 2π α`,
`‖(1/X) ∑_{n=1}^X exp(2π i α log n) - exp(2π i α log X) / (1 + 2π i α)‖ ≤ (6 ω^2 + 3 |ω| + 2) * (1 + log X) / X`. -/
theorem weyl_log_Icc_asymptotic_quant {α : ℝ} (hα : α ≠ 0) {X : ℕ} (hX : 1 ≤ X) :
    ‖(((1 / (X : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 X, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (n : ℝ))) -
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (X : ℝ)) /
        ((1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ))‖ ≤
      (6 * (2 * Real.pi * α) ^ 2 + 3 * |2 * Real.pi * α| + 2) *
        (1 + Real.log (X : ℝ)) / (X : ℝ) := by
  set ω : ℝ := 2 * Real.pi * α
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have harg_eq : ∀ n : ℕ, 2 * Real.pi * Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ) =
      Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ) := fun n => by
    dsimp only [ω]; push_cast; ring
  have h1iω_eq : (1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ) = (1 : ℂ) + Complex.I * (ω : ℂ) := by
    dsimp only [ω]; push_cast; ring
  have h1iω_norm : ‖(1 : ℂ) + Complex.I * (ω : ℂ)‖ = Real.sqrt (1 + ω ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero, zero_add]
    congr 1; ring
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + ω ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ω ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg ω])
  have h1iω_ne0 : (1 : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := h1iω_norm; rw [h0, norm_zero] at this; linarith only [this, hsqrt_ge1]
  have hX_neC : ((X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  let f : ℕ → ℂ := fun n => (n : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ))
  have htele : ∑ n ∈ Finset.Icc 1 X, (f (n + 1) - f n) = f (X + 1) - f 1 := by
    have hbij : ∑ n ∈ Finset.Icc 1 X, (f (n + 1) - f n) =
        ∑ k ∈ Finset.range X, (f (k + 2) - f (k + 1)) := by
      refine (Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    rw [hbij]
    clear hbij hX hX_pos hlogX_nn hX_neC
    induction X with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hstep : ∀ n ∈ Finset.Icc 1 X,
      ‖(f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ))‖ ≤
        (6 * ω ^ 2 + 2 * |ω|) * ((1 : ℝ) / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set δ : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
    have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hn_pos).mpr (by push_cast; linarith only [hn_pos]))
    have hδ_le : δ ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
    have hδ_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
      have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      have h3 : δ = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := Real.log_div hn1_pos.ne' hn_pos.ne'
      linarith only [h1, h2, h3]
    have hδ_diff : |δ - 1 / (n : ℝ)| ≤ 1 / (n : ℝ) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hδ_le])]
      have h1 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      have h2 : 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith only [hn_pos])
      linarith only [hδ_ge, h1, h2]
    have hexp_next : Complex.exp (Complex.I * (ω : ℂ) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hlog_add : Real.log ((n + 1 : ℕ) : ℝ) = Real.log (n : ℝ) + δ := by
        dsimp only [δ]; rw [Real.log_div hn1_pos.ne' hn_pos.ne']; ring
      rw [hlog_add]; push_cast; ring
    have hexp_norm : ‖Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ))‖ = 1 := by
      have hrew : Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ) = ((ω * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]; exact Complex.norm_exp_ofReal_mul_I _
    have hid : (f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          (((n + 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ))) +
           (n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ) +
           Complex.I * (ω : ℂ) * (δ : ℂ)) := by
      dsimp only [f]; rw [hexp_next]
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hnc]; ring
    rw [hid, norm_mul, hexp_norm, one_mul]
    have hT1 : ‖((n + 1 : ℕ) : ℂ) *
        (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))‖ ≤
        6 * ω ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, Complex.norm_natCast]
      have h1 := norm_exp_I_sub_one_add_le_all (ω * δ)
      have hδ2 : δ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
      have h2 : 3 * (ω * δ) ^ 2 ≤ 3 * ω ^ 2 * (1 / (n : ℝ) ^ 2) := by
        rw [one_div, inv_pow, ← one_div] at hδ2
        rw [mul_pow]
        nlinarith only [hδ2, sq_nonneg ω]
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * n by omega)
      have h4 : ((n + 1 : ℕ) : ℝ) * (3 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) ≤ 6 * ω ^ 2 * (1 / (n : ℝ)) := by
        have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 3 * ω ^ 2 * (1 / (n : ℝ) ^ 2))
        have hrew : 2 * (n : ℝ) * (3 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) = 6 * ω ^ 2 * (1 / (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith only [h5, hrew]
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)) h4
    have hT2 : ‖(n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ)‖ ≤ |ω| * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left hδ_diff (by positivity : 0 ≤ (n : ℝ) * |ω|)
      have hrew : (n : ℝ) * |ω| * (1 / (n : ℝ) ^ 2) = |ω| * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      linarith only [h1, hrew]
    have hT3 : ‖Complex.I * (ω : ℂ) * (δ : ℂ)‖ ≤ |ω| * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg hδ_nn]
      exact mul_le_mul_of_nonneg_left hδ_le (abs_nonneg ω)
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (6 * ω ^ 2 + 2 * |ω|) * ((1 : ℝ) / (n : ℝ)) := by linarith only [hT1, hT2, hT3]
  have hsum_err : ‖(f (X + 1) - f 1) - ((1 : ℂ) + Complex.I * (ω : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ))‖ ≤
      (6 * ω ^ 2 + 2 * |ω|) * (1 + Real.log (X : ℝ)) := by
    rw [← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 X,
          ‖(f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, ((6 * ω ^ 2 + 2 * |ω|) * ((1 : ℝ) / (n : ℝ))) := Finset.sum_le_sum hstep
      _ = (6 * ω ^ 2 + 2 * |ω|) * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (6 * ω ^ 2 + 2 * |ω|) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log_jb hX) (by positivity)
  -- Bound `‖(f (X + 1) - f 1) - f X‖ ≤ |ω| + 2`.
  have hbdry : ‖(f (X + 1) - f 1) - f X‖ ≤ |ω| + 2 := by
    have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
    set δX : ℝ := Real.log (((X + 1 : ℕ) : ℝ) / (X : ℝ))
    have hδX_nn : 0 ≤ δX := Real.log_nonneg ((one_le_div hX_pos).mpr (by push_cast; linarith only [hX_pos]))
    have hδX_le : δX ≤ 1 / (X : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hX1_pos hX_pos)
      have h2 : ((X + 1 : ℕ) : ℝ) / (X : ℝ) - 1 = 1 / (X : ℝ) := by push_cast; field_simp [hX_pos.ne']; ring
      linarith only [h1, h2]
    have hexp_X : Complex.exp (Complex.I * (ω : ℂ) * (Real.log ((X + 1 : ℕ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (Real.log (X : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hlog_add : Real.log ((X + 1 : ℕ) : ℝ) = Real.log (X : ℝ) + δX := by
        dsimp only [δX]; rw [Real.log_div hX1_pos.ne' hX_pos.ne']; ring
      rw [hlog_add]; push_cast; ring
    have hexp_normX : ‖Complex.exp (Complex.I * (ω : ℂ) * (Real.log (X : ℝ) : ℂ))‖ = 1 := by
      have hrew : Complex.I * (ω : ℂ) * (Real.log (X : ℝ) : ℂ) = ((ω * Real.log (X : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]; exact Complex.norm_exp_ofReal_mul_I _
    have hexp_normδ : ‖Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hexp_diff : ‖Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) - 1‖ ≤ |ω * δX| := by
      have h1 : Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) - 1 =
          eUnit (ω * δX / (2 * Real.pi)) - eUnit 0 := by
        unfold eUnit; rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        congr 2; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]
      rw [h1]
      have h2 := norm_eUnit_sub_eUnit_le (ω * δX / (2 * Real.pi)) 0
      rw [sub_zero, abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at h2
      have hrew : 2 * Real.pi * (|ω * δX| / (2 * Real.pi)) = |ω * δX| := by
        field_simp [(show 2 * Real.pi ≠ 0 by positivity)]
      linarith only [h2, hrew]
    have hdiff_X : ‖f (X + 1) - f X‖ ≤ |ω| + 1 := by
      have hid : f (X + 1) - f X =
          Complex.exp (Complex.I * (ω : ℂ) * (Real.log (X : ℝ) : ℂ)) *
            ((X : ℂ) * (Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) - 1) +
              Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ))) := by
        dsimp only [f]; rw [hexp_X]; push_cast; ring
      rw [hid, norm_mul, hexp_normX, one_mul]
      calc _ ≤ ‖(X : ℂ) * (Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) - 1)‖ +
            ‖Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ))‖ := norm_add_le _ _
        _ = (X : ℝ) * ‖Complex.exp (Complex.I * ((ω * δX : ℝ) : ℂ)) - 1‖ + 1 := by
            rw [norm_mul, Complex.norm_natCast, hexp_normδ]
        _ ≤ (X : ℝ) * (|ω| * δX) + 1 := by
            have := mul_le_mul_of_nonneg_left hexp_diff hX_pos.le
            rw [abs_mul, abs_of_nonneg hδX_nn] at this; linarith only [this]
        _ ≤ (X : ℝ) * (|ω| * (1 / (X : ℝ))) + 1 := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδX_le (abs_nonneg ω)) hX_pos.le
            linarith only [this]
        _ = |ω| + 1 := by field_simp [hX_pos.ne']
    have hf1 : ‖f 1‖ = 1 := by
      dsimp only [f]; simp
    have hrew : (f (X + 1) - f 1) - f X = (f (X + 1) - f X) - f 1 := by ring
    rw [hrew]
    calc ‖(f (X + 1) - f X) - f 1‖ ≤ ‖f (X + 1) - f X‖ + ‖f 1‖ := norm_sub_le _ _
      _ ≤ |ω| + 2 := by linarith only [hdiff_X, hf1]
  have htot_num : ‖((1 : ℂ) + Complex.I * (ω : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) - f X‖ ≤
      (6 * ω ^ 2 + 3 * |ω| + 2) * (1 + Real.log (X : ℝ)) := by
    have hsplit : ((1 : ℂ) + Complex.I * (ω : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) - f X =
        (((1 : ℂ) + Complex.I * (ω : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) - (f (X + 1) - f 1)) +
        ((f (X + 1) - f 1) - f X) := by ring
    rw [hsplit]
    have h1 := norm_add_le
      (((1 : ℂ) + Complex.I * (ω : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) - (f (X + 1) - f 1))
      ((f (X + 1) - f 1) - f X)
    rw [norm_sub_rev] at h1
    have hbdry_log : |ω| + 2 ≤ (|ω| + 2) * (1 + Real.log (X : ℝ)) := by nlinarith only [hlogX_nn, abs_nonneg ω]
    linarith only [h1, hsum_err, hbdry, hbdry_log]
  have hfac : (((1 / (X : ℝ) : ℝ) : ℂ) *
      ∑ n ∈ Finset.Icc 1 X, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))) -
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (Real.log (X : ℝ) : ℂ)) /
        ((1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ)) =
      (((1 : ℂ) + Complex.I * (ω : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) - f X) /
        (((X : ℝ) : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ))) := by
    have hsum_eq : ∑ n ∈ Finset.Icc 1 X, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 X, Complex.exp (Complex.I * (ω : ℂ) * (Real.log (n : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun n _ => by rw [harg_eq n]
    rw [hsum_eq, harg_eq X, h1iω_eq]
    dsimp only [f]
    have hX_neC' : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hX_neC', h1iω_ne0]
  rw [hfac, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le, h1iω_norm]
  calc _ ≤ ((6 * ω ^ 2 + 3 * |ω| + 2) * (1 + Real.log (X : ℝ))) / ((X : ℝ) * Real.sqrt (1 + ω ^ 2)) :=
        div_le_div_of_nonneg_right htot_num (by positivity)
    _ ≤ ((6 * ω ^ 2 + 3 * |ω| + 2) * (1 + Real.log (X : ℝ))) / (X : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hX_pos (by nlinarith only [hX_pos, hsqrt_ge1])

/-- Elementary exponential-vs-polynomial decay: for every `A : ℕ` and `c > 0`, there exists `K > 0`
such that `exp(-c * x) ≤ K * x ^ (-(A : ℝ))` for all `x > 0`. -/
private theorem exp_neg_mul_le_rpow_neg_jb (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → Real.exp (-c * x) ≤ K * x ^ (-(A : ℝ)) := by
  refine ⟨(Nat.factorial A : ℝ) / c ^ A, by positivity, fun x hx => ?_⟩
  have hcx_nn : 0 ≤ c * x := mul_nonneg hc.le hx.le
  have hsum := Real.sum_le_exp_of_nonneg hcx_nn (A + 1)
  have hterm : (c * x) ^ A / (Nat.factorial A : ℝ) ≤
      ∑ i ∈ Finset.range (A + 1), (c * x) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (c * x) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self A))
  have hge : (c * x) ^ A / (Nat.factorial A : ℝ) ≤ Real.exp (c * x) := le_trans hterm hsum
  rw [neg_mul, Real.exp_neg, Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hfac_pos : (0 : ℝ) < (Nat.factorial A : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have h1 := (div_le_iff₀ hfac_pos).mp hge
  rw [mul_pow] at h1
  have hcA_pos : 0 < c ^ A := pow_pos hc A
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcA_pos.le)
  have hrew1 : (c ^ A)⁻¹ * (c ^ A * x ^ A) = x ^ A := by field_simp [hcA_pos.ne']
  have hrew2 : (c ^ A)⁻¹ * (Real.exp (c * x) * (Nat.factorial A : ℝ)) =
      (Nat.factorial A : ℝ) * Real.exp (c * x) / c ^ A := by ring
  linarith only [h2, hrew1, hrew2]

/-- **Part 2(b) — Exact Elementary 1D Weyl-Harmonic Asymptotic (`α ≠ 0`)**:
`(1/X) ∑_{n=1}^X exp(2π i α log n) - exp(2π i α log X) / (1 + 2π i α) → 0`. -/
theorem weyl_log_Icc_asymptotic {α : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((1 / (X : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 X, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (n : ℝ))) -
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (X : ℝ)) /
          ((1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ)))
      Filter.atTop (nhds 0) := by
  set C : ℝ := 6 * (2 * Real.pi * α) ^ 2 + 3 * |2 * Real.pi * α| + 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K_x, hKx_pos, hKx⟩ := exp_neg_mul_le_rpow_neg_jb 2 (c := 1) one_pos
  set X₀ : ℕ := max 4 (⌈Real.exp (2 * C * K_x / ε)⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have : Real.exp 1 ≤ (X : ℝ) := by
      have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
      linarith only [Real.exp_one_lt_d9, h4]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  have hlogX_gt : 2 * C * K_x / ε < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp (2 * C * K_x / ε)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp (2 * C * K_x / ε) < (X : ℝ) := by
      have hR : (⌈Real.exp (2 * C * K_x / ε)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [Nat.le_ceil (Real.exp (2 * C * K_x / ε)), hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hinvX : (X : ℝ)⁻¹ ≤ K_x / (Real.log (X : ℝ)) ^ 2 := by
    have h1 : (X : ℝ)⁻¹ = Real.exp (-(1 : ℝ) * Real.log (X : ℝ)) := by
      rw [neg_mul, one_mul, Real.exp_neg, Real.exp_log hX_pos]
    rw [h1]
    have h2 := hKx (Real.log (X : ℝ)) hlogX_pos
    rwa [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
  rw [dist_zero_right]
  calc _ ≤ C * (1 + Real.log (X : ℝ)) / (X : ℝ) := weyl_log_Icc_asymptotic_quant hα hX1
    _ ≤ C * (2 * Real.log (X : ℝ)) * (X : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hlogX_ge1]) hC_pos.le) (by positivity)
    _ ≤ C * (2 * Real.log (X : ℝ)) * (K_x / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hinvX (by positivity)
    _ = 2 * C * K_x / Real.log (X : ℝ) := by field_simp [hlogX_pos.ne']
    _ < ε := (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hε).mp hlogX_gt; linarith only [this])

/-- **Part 2(c) — Exact Limit Norm of 1D Weyl Log-Harmonics (`α ≠ 0`)**:
`‖(1/X) ∑_{n=1}^X exp(2π i α log n)‖ → 1 / √(1 + (2π α)^2) > 0`. -/
theorem weyl_log_Icc_norm_tendsto {α : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ =>
        ‖(((1 / (X : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 X, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (n : ℝ)))‖)
      Filter.atTop (nhds (1 / Real.sqrt (1 + (2 * Real.pi * α) ^ 2))) := by
  have hasym := weyl_log_Icc_asymptotic hα
  rw [Metric.tendsto_atTop] at hasym ⊢
  intro ε hε
  rcases hasym ε hε with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun X hX => ?_⟩
  have hlt := hX₀ X hX
  rw [dist_zero_right] at hlt
  have hmain_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (X : ℝ)) /
          ((1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ))‖ =
        1 / Real.sqrt (1 + (2 * Real.pi * α) ^ 2) := by
    rw [norm_div]
    have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * Real.log (X : ℝ))‖ = 1 := by
      have hrew : 2 * Real.pi * Complex.I * (α : ℂ) * (Real.log (X : ℝ) : ℂ) =
          ((2 * Real.pi * α * Real.log (X : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]; exact Complex.norm_exp_ofReal_mul_I _
    have hden : ‖(1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ)‖ = Real.sqrt (1 + (2 * Real.pi * α) ^ 2) := by
      have hrew : (1 : ℂ) + 2 * Real.pi * Complex.I * (α : ℂ) =
          (1 : ℂ) + Complex.I * ((2 * Real.pi * α : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_add]
      congr 1; ring
    rw [hnum, hden]
  rw [Real.dist_eq, ← hmain_norm]
  exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) hlt

/-- Specialization of `weyl_log_Icc_norm_tendsto` to `eUnit (logBase a n)` (`a ≥ 2`):
`‖(1/X) ∑_{n=1}^X eUnit (logBase a n)‖ → 1 / √(1 + (2π / log a)^2)`. -/
theorem weyl_logBase_Icc_norm_tendsto {a : ℕ} (ha : 2 ≤ a) :
    Filter.Tendsto
      (fun X : ℕ =>
        ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase a (n : ℝ)))‖)
      Filter.atTop (nhds (1 / Real.sqrt (1 + (2 * Real.pi / Real.log (a : ℝ)) ^ 2))) := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hα : (1 / Real.log (a : ℝ)) ≠ 0 := (div_pos one_pos hloga).ne'
  have ht := weyl_log_Icc_norm_tendsto hα
  have heq_lim : 1 / Real.sqrt (1 + (2 * Real.pi * (1 / Real.log (a : ℝ))) ^ 2) =
      1 / Real.sqrt (1 + (2 * Real.pi / Real.log (a : ℝ)) ^ 2) := by
    congr 2; congr 1; ring
  rw [heq_lim] at ht
  refine ht.congr fun X => ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold eUnit logBase
  congr 1; push_cast; ring

/-! ### 2.1 Exact Numerical Lower Bounds for Bases `3, 2, 6` -/

theorem inv_sqrt_base3_gt_17_100 :
    (17 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 3) ^ 2) := by
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpow : ((2 : ℝ) ^ (19 : ℕ)) < ((3 : ℝ) ^ (12 : ℕ)) := by norm_num
  have hlog3_gt : (1097 / 1000 : ℝ) < Real.log 3 := by
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, hlog2]
  have hlog3_pos : (0 : ℝ) < Real.log 3 := lt_trans (by norm_num) hlog3_gt
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
  have hω_lt : 2 * Real.pi / Real.log 3 < 573 / 100 := by
    rw [div_lt_iff₀ hlog3_pos]; nlinarith only [hpi_lt, hlog3_gt]
  have hω_nn : 0 ≤ 2 * Real.pi / Real.log 3 := by positivity
  have hsq : 1 + (2 * Real.pi / Real.log 3) ^ 2 < (100 / 17 : ℝ) ^ 2 := by
    nlinarith only [hω_lt, hω_nn]
  have hsqrt : Real.sqrt (1 + (2 * Real.pi / Real.log 3) ^ 2) < 100 / 17 := by
    have h1 : (100 / 17 : ℝ) = Real.sqrt ((100 / 17 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h1]; exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hdiv := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt
  linarith only [hdiv, show (1 : ℝ) / (100 / 17 : ℝ) = 17 / 100 by norm_num]

theorem inv_sqrt_base2_gt_10_100 :
    (10 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 2) ^ 2) := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) hlog2
  have hpi_lt : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d2]
  have hω_lt : 2 * Real.pi / Real.log 2 < 92 / 10 := by
    rw [div_lt_iff₀ hlog2_pos]; nlinarith only [hpi_lt, hlog2]
  have hω_nn : 0 ≤ 2 * Real.pi / Real.log 2 := by positivity
  have hsq : 1 + (2 * Real.pi / Real.log 2) ^ 2 < (10 : ℝ) ^ 2 := by nlinarith only [hω_lt, hω_nn]
  have hsqrt : Real.sqrt (1 + (2 * Real.pi / Real.log 2) ^ 2) < 10 := by
    have h1 : (10 : ℝ) = Real.sqrt ((10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h1]; exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hdiv := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt
  linarith only [hdiv, show (1 : ℝ) / (10 : ℝ) = 10 / 100 by norm_num]

theorem inv_sqrt_base6_gt_27_100 :
    (27 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 6) ^ 2) := by
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_d9 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpow : ((2 : ℝ) ^ (19 : ℕ)) < ((3 : ℝ) ^ (12 : ℕ)) := by norm_num
  have hlog3 : (1097 / 1000 : ℝ) < Real.log 3 := by
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1, hlog2_d9]
  have hlog6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog6 : (1790 / 1000 : ℝ) < Real.log 6 := by linarith only [hlog6_eq, hlog2, hlog3]
  have hlog6_pos : (0 : ℝ) < Real.log 6 := lt_trans (by norm_num) hlog6
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
  have hω_lt : 2 * Real.pi / Real.log 6 < 352 / 100 := by
    rw [div_lt_iff₀ hlog6_pos]; nlinarith only [hpi_lt, hlog6]
  have hω_nn : 0 ≤ 2 * Real.pi / Real.log 6 := by positivity
  have hsq : 1 + (2 * Real.pi / Real.log 6) ^ 2 < (100 / 27 : ℝ) ^ 2 := by nlinarith only [hω_lt, hω_nn]
  have hsqrt : Real.sqrt (1 + (2 * Real.pi / Real.log 6) ^ 2) < 100 / 27 := by
    have h1 : (100 / 27 : ℝ) = Real.sqrt ((100 / 27 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h1]; exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hdiv := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt
  linarith only [hdiv, show (1 : ℝ) / (100 / 27 : ℝ) = 27 / 100 by norm_num]

/-! ### 2.2 Exact Renewal Log-Linearization (`4.82×` Past Terras) for `T^k` and `C^k` -/

/-- Exact compressed-Collatz division helper: `compIter k (2^k * m) = m`. -/
private theorem compIter_two_pow_mul_jb (k m : ℕ) : compIter k (2 ^ k * m) = m := by
  induction k with
  | zero => simp [compIter_zero]
  | succ k ih =>
    rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega),
      Nat.mul_div_cancel_left _ (by decide)]
    exact ih

/-- Exact standard-Collatz division helper: `collatzIter k (2^k * m) = m`. -/
private theorem collatzIter_two_pow_mul_jb (k m : ℕ) : collatzIter k (2 ^ k * m) = m := by
  induction k with
  | zero => simp [collatzIter_zero]
  | succ k ih =>
    rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_even (by omega),
      Nat.mul_div_cancel_left _ (by decide)]
    exact ih

/-- For `r ≤ v`, `compIter r (2^v * q) = 2^(v - r) * q` and `compOddCount r (2^v * q) = 0`. -/
private theorem compIter_and_oddCount_two_pow_mul_le {v r q : ℕ} (hrv : r ≤ v) :
    compIter r (2 ^ v * q) = 2 ^ (v - r) * q ∧ compOddCount r (2 ^ v * q) = 0 := by
  induction r generalizing v with
  | zero => simp [compIter_zero, compOddCount]
  | succ r ih =>
    have hv1 : 1 ≤ v := by omega
    have hsplit : 2 ^ v * q = 2 * (2 ^ (v - 1) * q) := by
      have hv_eq : v = (v - 1) + 1 := by omega
      conv_lhs => rw [hv_eq, pow_succ', mul_assoc]
    have hev : (2 ^ v * q) % 2 = 0 := by rw [hsplit]; omega
    have hdiv : 2 ^ v * q / 2 = 2 ^ (v - 1) * q := by
      rw [hsplit, Nat.mul_div_cancel_left _ (by decide)]
    have hsub := ih (v := v - 1) (by omega)
    constructor
    · rw [compIter_succ, compStep_even hev, hdiv, hsub.1]; congr 2; omega
    · rw [compOddCount]; simp only [hev, ↓reduceIte, zero_add, compStep_even hev, hdiv]
      exact hsub.2

/-- For `r ≤ v`, `collatzIter r (2^v * q) = 2^(v - r) * q` and `stdOddCount r (2^v * q) = 0`. -/
private theorem collatzIter_and_stdOddCount_two_pow_mul_le {v r q : ℕ} (hrv : r ≤ v) :
    collatzIter r (2 ^ v * q) = 2 ^ (v - r) * q ∧ stdOddCount r (2 ^ v * q) = 0 := by
  induction r generalizing v with
  | zero => simp [collatzIter_zero, stdOddCount]
  | succ r ih =>
    have hv1 : 1 ≤ v := by omega
    have hsplit : 2 ^ v * q = 2 * (2 ^ (v - 1) * q) := by
      have hv_eq : v = (v - 1) + 1 := by omega
      conv_lhs => rw [hv_eq, pow_succ', mul_assoc]
    have hev : (2 ^ v * q) % 2 = 0 := by rw [hsplit]; omega
    have hdiv : 2 ^ v * q / 2 = 2 ^ (v - 1) * q := by
      rw [hsplit, Nat.mul_div_cancel_left _ (by decide)]
    have hsub := ih (v := v - 1) (by omega)
    constructor
    · rw [collatzIter_succ, collatzStep_even hev, hdiv, hsub.1]; congr 2; omega
    · rw [stdOddCount]; simp only [show (2 ^ v * q) % 2 ≠ 1 by omega, ↓reduceIte, zero_add,
        collatzStep_even hev, hdiv]
      exact hsub.2

/-- Standard-Collatz odd-count additivity. -/
private theorem stdOddCount_add_jb (j l n : ℕ) :
    stdOddCount (j + l) n = stdOddCount j n + stdOddCount l (collatzIter j n) := by
  induction j generalizing n with
  | zero => simp [stdOddCount, collatzIter_zero]
  | succ j ih =>
    rw [Nat.succ_add, stdOddCount, stdOddCount, collatzIter_succ, ih (collatzStep n)]
    omega

/-- Exact compressed-Collatz iterate formula between consecutive Syracuse renewals:
for every odd `n`, `k : ℕ`, and `t` with `syracuseExpSum k n < t ≤ syracuseExpSum (k + 1) n`,
`compIter t n = 2 ^ (syracuseExpSum (k + 1) n - t) * syracuseIter (k + 1) n`
and `compOddCount t n = k + 1`. -/
theorem compIter_eq_pow_two_mul_syracuseIter_between {n k t : ℕ} (hodd : Odd n)
    (hlt : syracuseExpSum k n < t) (hle : t ≤ syracuseExpSum (k + 1) n) :
    compIter t n = 2 ^ (syracuseExpSum (k + 1) n - t) * syracuseIter (k + 1) n ∧
    compOddCount t n = k + 1 := by
  have hsync := compIter_and_oddCount_syracuseExpSum hodd k
  have hodd_k : Odd (syracuseIter k n) :=
    Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
  have hmod_k : syracuseIter k n % 2 = 1 := Nat.odd_iff.mp hodd_k
  set a : ℕ := syracuseVal (syracuseIter k n)
  have ha1 : 1 ≤ a := syracuseVal_pos hmod_k
  have hSk1 : syracuseExpSum (k + 1) n = syracuseExpSum k n + a := rfl
  have hfac : 2 ^ a * syracuseStep (syracuseIter k n) = 3 * syracuseIter k n + 1 :=
    syracuseVal_mul_syracuseStep (syracuseIter k n)
  have hstep : compStep (syracuseIter k n) = 2 ^ (a - 1) * syracuseIter (k + 1) n := by
    rw [compStep_odd hmod_k, ← hfac, syracuseIter_succ']
    have hsplit : 2 ^ a * syracuseStep (syracuseIter k n) =
        2 * (2 ^ (a - 1) * syracuseStep (syracuseIter k n)) := by
      have ha_eq : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha_eq, pow_succ', mul_assoc]
    rw [hsplit, Nat.mul_div_cancel_left _ (by decide)]
  set d : ℕ := t - (syracuseExpSum k n + 1)
  have ht_eq : t = syracuseExpSum k n + (d + 1) := by omega
  have hd_le : d ≤ a - 1 := by omega
  have hsub := compIter_and_oddCount_two_pow_mul_le (v := a - 1) (r := d) (q := syracuseIter (k + 1) n) hd_le
  constructor
  · rw [ht_eq, add_comm (syracuseExpSum k n), compIter_add, hsync.1,
      show d + 1 = d + 1 from rfl, compIter_succ, hstep, hsub.1]
    congr 2; omega
  · rw [ht_eq, compOddCount_add, hsync.1, hsync.2, compOddCount]
    simp only [hmod_k, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hstep, hsub.2]

/-- Exact standard-Collatz iterate formula between consecutive Syracuse renewals:
for every odd `n`, `k : ℕ`, and `t` with `k + syracuseExpSum k n < t ≤ (k + 1) + syracuseExpSum (k + 1) n`,
`collatzIter t n = 2 ^ ((k + 1) + syracuseExpSum (k + 1) n - t) * syracuseIter (k + 1) n`
and `stdOddCount t n = k + 1`. -/
theorem collatzIter_eq_pow_two_mul_syracuseIter_between {n k t : ℕ} (hodd : Odd n)
    (hlt : k + syracuseExpSum k n < t) (hle : t ≤ (k + 1) + syracuseExpSum (k + 1) n) :
    collatzIter t n = 2 ^ ((k + 1) + syracuseExpSum (k + 1) n - t) * syracuseIter (k + 1) n ∧
    stdOddCount t n = k + 1 := by
  have hsync := collatzIter_and_stdOddCount_syracuseExpSum hodd k
  have hodd_k : Odd (syracuseIter k n) :=
    Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
  have hmod_k : syracuseIter k n % 2 = 1 := Nat.odd_iff.mp hodd_k
  set a : ℕ := syracuseVal (syracuseIter k n)
  have hSk1 : syracuseExpSum (k + 1) n = syracuseExpSum k n + a := rfl
  have hstep : collatzStep (syracuseIter k n) = 2 ^ a * syracuseIter (k + 1) n := by
    rw [collatzStep_odd hmod_k, syracuseIter_succ', ← syracuseVal_mul_syracuseStep (syracuseIter k n)]
  set d : ℕ := t - (k + syracuseExpSum k n + 1)
  have ht_eq : t = (k + syracuseExpSum k n) + (d + 1) := by omega
  have hd_le : d ≤ a := by omega
  have hsub := collatzIter_and_stdOddCount_two_pow_mul_le (v := a) (r := d) (q := syracuseIter (k + 1) n) hd_le
  constructor
  · rw [ht_eq, add_comm (k + syracuseExpSum k n), collatzIter_add, hsync.1,
      collatzIter_succ, hstep, hsub.1]
    congr 2; omega
  · rw [ht_eq, stdOddCount_add_jb, hsync.1, hsync.2.1, stdOddCount]
    simp only [hmod_k, ↓reduceIte, hstep, hsub.2]

/-- **Exact Compressed-Collatz Renewal Log-Error Identity**:
for every odd `n` and every `t : ℕ`, letting `j := compOddCount t n`,
`log(T^t n) - (log n + j log 3 - t log 2) = log(S^j n) - (log n + j log 3 - S_j(n) log 2)`! -/
theorem log_compIter_sub_linear_eq_syracuse {n t : ℕ} (hodd : Odd n) :
    Real.log (compIter t n : ℝ) -
      (Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2) =
    Real.log (syracuseIter (compOddCount t n) n : ℝ) -
      (Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 -
        ((syracuseVals (compOddCount t n) n).sum : ℝ) * Real.log 2) := by
  cases t with
  | zero =>
    simp [compIter_zero, compOddCount, syracuseIter_zero, syracuseVals]
  | succ t' =>
    have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t') hodd
    set k : ℕ := syrRenewalCount t' n
    have hbet := compIter_eq_pow_two_mul_syracuseIter_between (k := k) (t := t' + 1) hodd
      (by omega) (by omega)
    rw [hbet.1, hbet.2, syracuseVals_sum_eq_expSum]
    have hsyr_pos : (0 : ℝ) < (syracuseIter (k + 1) n : ℝ) :=
      Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hsyr_pos.ne',
      Real.log_pow, Nat.cast_sub (by omega : t' + 1 ≤ syracuseExpSum (k + 1) n)]
    ring

/-- **Exact Standard-Collatz Renewal Log-Error Identity**:
for every odd `n` and every `t : ℕ`, letting `j := stdOddCount t n`,
`log(C^t n) - (log n + j log 6 - t log 2) = log(S^j n) - (log n + j log 3 - S_j(n) log 2)`! -/
theorem log_collatzIter_sub_linear_eq_syracuse {n t : ℕ} (hodd : Odd n) :
    Real.log (collatzIter t n : ℝ) -
      (Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2) =
    Real.log (syracuseIter (stdOddCount t n) n : ℝ) -
      (Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 3 -
        ((syracuseVals (stdOddCount t n) n).sum : ℝ) * Real.log 2) := by
  cases t with
  | zero =>
    simp [collatzIter_zero, stdOddCount, syracuseIter_zero, syracuseVals]
  | succ t' =>
    -- Find unique `k` with `k + syracuseExpSum k n ≤ t' < (k + 1) + syracuseExpSum (k + 1) n`.
    have hmono : StrictMono (fun k => k + syracuseExpSum k n) := fun a b hab => by
      have h1 := syracuseExpSum_strictMono_of_odd hodd hab
      dsimp only at h1 ⊢; omega
    have h0 : 0 + syracuseExpSum 0 n ≤ t' := by simp [syracuseExpSum]
    have htop : t' < (t' + 1) + syracuseExpSum (t' + 1) n := by omega
    set S : Finset ℕ := (Finset.range (t' + 1)).filter (fun k => k + syracuseExpSum k n ≤ t')
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t'), h0⟩⟩
    set k : ℕ := S.max' hSne
    have hk_le : k + syracuseExpSum k n ≤ t' := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hk_gt : t' < (k + 1) + syracuseExpSum (k + 1) n := by
      by_contra hnot
      have hle' : (k + 1) + syracuseExpSum (k + 1) n ≤ t' := Nat.le_of_not_lt hnot
      have hk1_lt : k + 1 < t' + 1 := by omega
      have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hle'⟩
      have hle_max := Finset.le_max' S (k + 1) hmem
      omega
    have hbet := collatzIter_eq_pow_two_mul_syracuseIter_between (k := k) (t := t' + 1) hodd
      (by omega) (by omega)
    rw [hbet.1, hbet.2, syracuseVals_sum_eq_expSum]
    have hsyr_pos : (0 : ℝ) < (syracuseIter (k + 1) n : ℝ) :=
      Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
    have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hsyr_pos.ne',
      Real.log_pow, Nat.cast_sub (by omega : t' + 1 ≤ (k + 1) + syracuseExpSum (k + 1) n), hlog6]
    push_cast; ring

/-- Exact nonnegativity of the compressed-Collatz linearized log error for odd `n`. -/
theorem log_compIter_ge_linear_of_odd {n t : ℕ} (hodd : Odd n) :
    Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 ≤
      Real.log (compIter t n : ℝ) := by
  have h1 := log_compIter_sub_linear_eq_syracuse (t := t) hodd
  have h2 := log_syracuseIter_ge_linear (k := compOddCount t n) hodd
  linarith only [h1, h2]

/-- Exact nonnegativity of the standard-Collatz linearized log error for odd `n`. -/
theorem log_collatzIter_ge_linear_of_odd {n t : ℕ} (hodd : Odd n) :
    Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2 ≤
      Real.log (collatzIter t n : ℝ) := by
  have h1 := log_collatzIter_sub_linear_eq_syracuse (t := t) hodd
  have h2 := log_syracuseIter_ge_linear (k := stdOddCount t n) hodd
  linarith only [h1, h2]

/-- Convenience exponential-rate wrapper around `syrSumLaw_chernoff_two_sided`:
for every `δ > 0`, there exists `γ > 0` such that for all `m ≥ 1`,
`syrSumLaw m (fun S => |(S : ℝ) - 2 * m| ≥ δ * m) ≤ 2 * Real.exp (-γ * m)`. -/
private theorem syrSumLaw_chernoff_exp {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {m : ℕ}, 1 ≤ m →
      syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ δ * (m : ℝ)) ≤ 2 * Real.exp (-γ * (m : ℝ)) := by
  obtain ⟨ρ, hρ0, hρ1, hch⟩ := syrSumLaw_chernoff_two_sided (half_pos hδ)
  refine ⟨1 - ρ, by linarith only [hρ1], fun {m} hm => ?_⟩
  have h1 := (hch hm).1
  have h2 := (hch hm).2
  have hpow : ρ ^ m ≤ Real.exp (-(1 - ρ) * (m : ℝ)) := by
    have hexp : ρ ≤ Real.exp (-(1 - ρ)) := by
      have := Real.add_one_le_exp (-(1 - ρ)); linarith only [this]
    calc ρ ^ m ≤ Real.exp (-(1 - ρ)) ^ m := pow_le_pow_left₀ hρ0.le hexp m
      _ = Real.exp (-(1 - ρ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hor : syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ δ * (m : ℝ)) ≤
      syrSumLaw m (fun S => (2 + δ / 2) * (m : ℝ) < (S : ℝ)) +
      syrSumLaw m (fun S => (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ δ * (m : ℝ)) ≤
        syrSumLaw m (fun S => (2 + δ / 2) * (m : ℝ) < (S : ℝ) ∨ (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ)) := by
      refine syrSumLaw_mono m fun S hS => ?_
      rcases le_or_gt (2 * (m : ℝ)) (S : ℝ) with hge | hlt
      · left; rw [abs_of_nonneg (by linarith only [hge])] at hS; nlinarith only [hS, hδ, hm_pos]
      · right; rw [abs_of_neg (by linarith only [hlt])] at hS; nlinarith only [hS, hδ, hm_pos]
    refine le_trans hsub ?_
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have htrunc : syrSumLawTrunc m (fun S => (2 + δ / 2) * (m : ℝ) < (S : ℝ) ∨ (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ)) L ≤
        syrSumLawTrunc m (fun S => (2 + δ / 2) * (m : ℝ) < (S : ℝ)) L +
        syrSumLawTrunc m (fun S => (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ)) L := by
      unfold syrSumLawTrunc
      set A1 := @Finset.filter ℕ (fun S : ℕ => (2 + δ / 2) * (m : ℝ) < (S : ℝ)) (Classical.decPred _) (Finset.range L)
      set A2 := @Finset.filter ℕ (fun S : ℕ => (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ)) (Classical.decPred _) (Finset.range L)
      have hsub_u : @Finset.filter ℕ (fun S : ℕ => (2 + δ / 2) * (m : ℝ) < (S : ℝ) ∨ (S : ℝ) ≤ (2 - δ / 2) * (m : ℝ))
          (Classical.decPred _) (Finset.range L) ⊆ A1 ∪ A2 := by
        intro S hS; simp only [A1, A2, Finset.mem_filter, Finset.mem_union] at hS ⊢
        rcases hS.2 with h | h <;> [exact Or.inl ⟨hS.1, h⟩; exact Or.inr ⟨hS.1, h⟩]
      have h1' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => syrSumProb m S) hsub_u fun S _ _ => syrSumProb_nonneg m S
      have h2' := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun S => syrSumProb m S)
      have hnn : 0 ≤ ∑ S ∈ A1 ∩ A2, syrSumProb m S := Finset.sum_nonneg fun S _ => syrSumProb_nonneg m S
      linarith only [h1', h2', hnn]
    exact le_trans htrunc (add_le_add (syrSumLawTrunc_le_syrSumLaw m _ L) (syrSumLawTrunc_le_syrSumLaw m _ L))
  linarith only [hor, h1, h2, hpow]

/-- **Unconditional `4.82×`-Past-Terras Compressed-Collatz Log-Orbit Linearization on `oddIcc X`**:
for EVERY `A ≥ 1` and `0 < c < 2 / log(4/3)`, there exist `ε > 0` and `K > 0` such that for ALL
`X ≥ 2` and ALL `t ≤ ⌊c * log X⌋₊`, off probability `≤ K * (log X)^(-A)` on `oddIcc X`:
`0 ≤ log(T^t n) - (log n + compOddCount t n * log 3 - t * log 2) ≤ X ^ (-ε)`! -/
theorem probOddIcc_compIter_log_approx (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      ∀ {X t : ℕ}, 2 ≤ X → t ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X (fun n =>
          (X : ℝ) ^ (-ε) < Real.log (compIter t n : ℝ) -
            (Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_S : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c / 2 < c_S := by
    dsimp only [c_S]
    have h : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]
      have := (lt_div_iff₀ hlog43).mp hclt; linarith only [this]
    linarith only [h]
  have hcS_pos : 0 < c_S := lt_trans (by positivity) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have h : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]
      have := (lt_div_iff₀ hlog43).mp hclt; linarith only [this]
    linarith only [h]
  set δ : ℝ := (2 * c_S - c) / (4 * c_S)
  have hδ_pos : 0 < δ := div_pos (by linarith only [hcS_gt]) (by positivity)
  set ε : ℝ := (1 - c_S * Real.log (4 / 3 : ℝ)) / 4
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ hlog43).mp hcS_lt; linarith only [this]
  obtain ⟨K_lin, hK_lin, hlin⟩ := probOddIcc_log_orbit_approx A hA hcS_pos hcS_lt
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc A hA hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδ_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb A (c := γ_ch * c_S / 2) (by positivity)
  set L_thr : ℝ := max 4 (max (2 / c_S) (4 / (2 * c_S - c)))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_thr ^ (A : ℝ)) (K_lin + K_tv + 2 * K_ch)
  refine ⟨ε, K, hε_pos, lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) (le_max_left _ _),
    fun {X t} hX2 ht => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL_cS : 2 / c_S ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_gap : 4 / (2 * c_S - c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set M : ℕ := ⌊c_S * Real.log (X : ℝ)⌋₊
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by
      have := (div_le_iff₀ hcS_pos).mp hL_cS; push_cast; linarith only [this])
    have hM_ge_half : (c_S / 2) * Real.log (X : ℝ) ≤ (M : ℝ) := by
      have h1 := Nat.lt_floor_add_one (c_S * Real.log (X : ℝ))
      have h2 := (div_le_iff₀ hcS_pos).mp hL_cS
      linarith only [h1, h2]
    have hM_le : (M : ℝ) ≤ c_S * Real.log (X : ℝ) := Nat.floor_le (by positivity)
    -- Show `t < (2 - 2 * δ) * M` so `syracuseExpSum M n < t` lies in the two-sided Chernoff tail!
    have ht_lt_M : (t : ℝ) < (2 - 2 * δ) * (M : ℝ) := by
      have ht_le : (t : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr ht) (Nat.floor_le (by positivity))
      have h1 : 2 - 2 * δ = (2 * c_S + c) / (2 * c_S) := by dsimp only [δ]; field_simp [hcS_pos.ne']; ring
      have h2 : c_S * Real.log (X : ℝ) - 1 < (M : ℝ) := by
        have := Nat.lt_floor_add_one (c_S * Real.log (X : ℝ)); linarith only [this]
      have h3 : (4 : ℝ) ≤ (2 * c_S - c) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (show 0 < 2 * c_S - c by linarith only [hcS_gt])).mp hL_gap
        linarith only [this]
      have h4 : (2 * c_S + c) / (2 * c_S) * (c_S * Real.log (X : ℝ) - 1) =
          (c + (2 * c_S - c) / 2) * Real.log (X : ℝ) - (2 * c_S + c) / (2 * c_S) := by
        field_simp [hcS_pos.ne']; ring
      have h5 : (2 * c_S + c) / (2 * c_S) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hcS_gt]
      have hpos_coef : 0 < (2 * c_S + c) / (2 * c_S) := by positivity
      rw [h1]
      have hmul := mul_lt_mul_of_pos_left h2 hpos_coef
      linarith only [ht_le, h3, h4, h5, hmul]
    have hsub_ev : ∀ n ∈ oddIcc X,
        ((X : ℝ) ^ (-ε) < Real.log (compIter t n : ℝ) -
          (Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) →
        ((syracuseVals M n).sum < t) ∨
        (∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
          (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)) := by
      intro n hn hbad
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      by_cases hSt : (syracuseVals M n).sum < t
      · exact Or.inl hSt
      · right
        have hge : t ≤ syracuseExpSum M n := by
          rw [← syracuseVals_sum_eq_expSum]; omega
        have hj_le : compOddCount t n ≤ M := by
          cases t with
          | zero => simp [compOddCount]
          | succ t' =>
            have h1 : compOddCount (t' + 1) n ≤ M := by
              by_contra hgt_M
              have hM1 : M + 1 ≤ compOddCount (t' + 1) n := by omega
              have := (syracuseExpSum_le_iff_compOddCount hodd).mpr hM1
              omega
            exact h1
        refine ⟨compOddCount t n, hj_le, ?_⟩
        rwa [← log_compIter_sub_linear_eq_syracuse hodd]
    have hunion : probOddIcc X (fun n =>
          (X : ℝ) ^ (-ε) < Real.log (compIter t n : ℝ) -
            (Real.log (n : ℝ) + (compOddCount t n : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) ≤
        probOddIcc X (fun n => (syracuseVals M n).sum < t) +
        probOddIcc X (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)) := by
      have h1 := probOddIcc_mono X hsub_ev
      unfold probOddIcc at h1 ⊢
      rw [← add_div]
      refine le_trans h1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hfilt : ((@Finset.filter _ (fun n => (syracuseVals M n).sum < t ∨
          ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc X)).card : ℝ) ≤
          ((@Finset.filter _ (fun n => (syracuseVals M n).sum < t) (Classical.decPred _) (oddIcc X)).card : ℝ) +
          ((@Finset.filter _ (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc X)).card : ℝ) := by
        have hsub_u : @Finset.filter _ (fun n => (syracuseVals M n).sum < t ∨
            ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
              (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc X) ⊆
            @Finset.filter _ (fun n => (syracuseVals M n).sum < t) (Classical.decPred _) (oddIcc X) ∪
            @Finset.filter _ (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
              (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc X) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
          rcases hn.2 with h | h <;> [exact Or.inl ⟨hn.1, h⟩; exact Or.inr ⟨hn.1, h⟩]
        exact_mod_cast le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
      exact hfilt
    have htail : probOddIcc X (fun n => (syracuseVals M n).sum < t) ≤
        (K_tv + 2 * K_ch) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have htv_b := htv hX2 le_rfl (fun S => S < t)
      have hlaw_le : syrSumLaw M (fun S => S < t) ≤ 2 * K_ch * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hmono_law : syrSumLaw M (fun S => S < t) ≤
            syrSumLaw M (fun S => |(S : ℝ) - 2 * (M : ℝ)| ≥ δ * (M : ℝ)) := by
          apply syrSumLaw_mono M
          intro S hS
          have hSR : (S : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hS
          have hdiff : δ * (M : ℝ) ≤ 2 * (M : ℝ) - (S : ℝ) := by
            have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith only [hSR, ht_lt_M, hδ_pos, hMnn]
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith only [hdiff, hδ_pos, Nat.cast_nonneg (α := ℝ) M])]
          exact hdiff
        have hch_b := hch hM_ge1
        have hexp_le : Real.exp (-γ_ch * (M : ℝ)) ≤ K_ch * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          have harg : -γ_ch * (M : ℝ) ≤ -(γ_ch * c_S / 2) * Real.log (X : ℝ) := by
            nlinarith only [hM_ge_half, hγ_pos]
          exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (X : ℝ)) hlogX_pos)
        have hcongr : syrSumLaw M (fun S => |(S : ℝ) - 2 * (M : ℝ)| ≥ δ * (M : ℝ)) =
            syrSumLaw M (fun S => δ * (M : ℝ) ≤ |(S : ℝ) - 2 * (M : ℝ)|) := rfl
        linarith only [hmono_law, hch_b, hexp_le]
      have habs := (abs_le.mp htv_b).2
      linarith only [habs, hlaw_le]
    have hlin_b := hlin hX2 (le_rfl : M ≤ ⌊c_S * Real.log (X : ℝ)⌋₊)
    have hK_ge : K_lin + K_tv + 2 * K_ch ≤ K := le_max_right _ _
    have hmul_K := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
    linarith only [hunion, htail, hlin_b, hmul_K]
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow hlogX_pos.le hlt.le (Nat.cast_nonneg A)
      have hm := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
      rwa [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hm
    have hK_ge := mul_le_mul_of_nonneg_right (show L_thr ^ (A : ℝ) ≤ K from le_max_left _ _)
      (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
    exact le_trans (probOddIcc_le_one X _) (le_trans h1 hK_ge)

/-- **Unconditional `4.82×`-Past-Terras Standard-Collatz Log-Orbit Linearization on `oddIcc X`**:
for EVERY `A ≥ 1` and `0 < c < 3 / log(4/3)`, there exist `ε > 0` and `K > 0` such that for ALL
`X ≥ 2` and ALL `t ≤ ⌊c * log X⌋₊`, off probability `≤ K * (log X)^(-A)` on `oddIcc X`:
`0 ≤ log(C^t n) - (log n + stdOddCount t n * log 6 - t * log 2) ≤ X ^ (-ε)`! -/
theorem probOddIcc_collatzIter_log_approx (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      ∀ {X t : ℕ}, 2 ≤ X → t ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X (fun n =>
          (X : ℝ) ^ (-ε) < Real.log (collatzIter t n : ℝ) -
            (Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_S : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c / 3 < c_S := by
    dsimp only [c_S]
    have h : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]
      have := (lt_div_iff₀ hlog43).mp hclt; linarith only [this]
    linarith only [h]
  have hcS_pos : 0 < c_S := lt_trans (by positivity) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have h : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]
      have := (lt_div_iff₀ hlog43).mp hclt; linarith only [this]
    linarith only [h]
  set δ : ℝ := (3 * c_S - c) / (4 * c_S)
  have hδ_pos : 0 < δ := div_pos (by linarith only [hcS_gt]) (by positivity)
  set ε : ℝ := (1 - c_S * Real.log (4 / 3 : ℝ)) / 4
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ hlog43).mp hcS_lt; linarith only [this]
  obtain ⟨K_lin, hK_lin, hlin⟩ := probOddIcc_log_orbit_approx A hA hcS_pos hcS_lt
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc A hA hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδ_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb A (c := γ_ch * c_S / 2) (by positivity)
  set L_thr : ℝ := max 4 (max (2 / c_S) (6 / (3 * c_S - c)))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_thr ^ (A : ℝ)) (K_lin + K_tv + 2 * K_ch)
  refine ⟨ε, K, hε_pos, lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) (le_max_left _ _),
    fun {X t} hX2 ht => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL_cS : 2 / c_S ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_gap : 6 / (3 * c_S - c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set M : ℕ := ⌊c_S * Real.log (X : ℝ)⌋₊
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by
      have := (div_le_iff₀ hcS_pos).mp hL_cS; push_cast; linarith only [this])
    have hM_ge_half : (c_S / 2) * Real.log (X : ℝ) ≤ (M : ℝ) := by
      have h1 := Nat.lt_floor_add_one (c_S * Real.log (X : ℝ))
      have h2 := (div_le_iff₀ hcS_pos).mp hL_cS
      linarith only [h1, h2]
    have ht_lt_M : (t : ℝ) < (3 - 2 * δ) * (M : ℝ) := by
      have ht_le : (t : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr ht) (Nat.floor_le (by positivity))
      have h1 : 3 - 2 * δ = (3 * c_S + c) / (2 * c_S) := by dsimp only [δ]; field_simp [hcS_pos.ne']; ring
      have h2 : c_S * Real.log (X : ℝ) - 1 < (M : ℝ) := by
        have := Nat.lt_floor_add_one (c_S * Real.log (X : ℝ)); linarith only [this]
      have h3 : (6 : ℝ) ≤ (3 * c_S - c) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (show 0 < 3 * c_S - c by linarith only [hcS_gt])).mp hL_gap
        linarith only [this]
      have h4 : (3 * c_S + c) / (2 * c_S) * (c_S * Real.log (X : ℝ) - 1) =
          (c + (3 * c_S - c) / 2) * Real.log (X : ℝ) - (3 * c_S + c) / (2 * c_S) := by
        field_simp [hcS_pos.ne']; ring
      have h5 : (3 * c_S + c) / (2 * c_S) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hcS_gt]
      have hpos_coef : 0 < (3 * c_S + c) / (2 * c_S) := by positivity
      rw [h1]
      have hmul := mul_lt_mul_of_pos_left h2 hpos_coef
      linarith only [ht_le, h3, h4, h5, hmul]
    have hsub_ev : ∀ n ∈ oddIcc X,
        ((X : ℝ) ^ (-ε) < Real.log (collatzIter t n : ℝ) -
          (Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) →
        (M + (syracuseVals M n).sum < t) ∨
        (∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
          (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)) := by
      intro n hn hbad
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      by_cases hSt : M + (syracuseVals M n).sum < t
      · exact Or.inl hSt
      · right
        have hge : t ≤ M + syracuseExpSum M n := by
          rw [← syracuseVals_sum_eq_expSum]; omega
        have hj_le : stdOddCount t n ≤ M := by
          by_contra hgt_M
          have hM1 : M + 1 ≤ stdOddCount t n := by omega
          have := (le_stdOddCount_iff_syracuseExpSum hodd).mp hM1
          omega
        refine ⟨stdOddCount t n, hj_le, ?_⟩
        rwa [← log_collatzIter_sub_linear_eq_syracuse hodd]
    have hunion : probOddIcc X (fun n =>
          (X : ℝ) ^ (-ε) < Real.log (collatzIter t n : ℝ) -
            (Real.log (n : ℝ) + (stdOddCount t n : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) ≤
        probOddIcc X (fun n => M + (syracuseVals M n).sum < t) +
        probOddIcc X (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2)) := by
      have h1 := probOddIcc_mono X hsub_ev
      unfold probOddIcc at h1 ⊢
      rw [← add_div]
      refine le_trans h1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hfilt : ((@Finset.filter _ (fun n => M + (syracuseVals M n).sum < t ∨
          ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc X)).card : ℝ) ≤
          ((@Finset.filter _ (fun n => M + (syracuseVals M n).sum < t) (Classical.decPred _) (oddIcc X)).card : ℝ) +
          ((@Finset.filter _ (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
            (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc X)).card : ℝ) := by
        have hsub_u : @Finset.filter _ (fun n => M + (syracuseVals M n).sum < t ∨
            ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
              (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc X) ⊆
            @Finset.filter _ (fun n => M + (syracuseVals M n).sum < t) (Classical.decPred _) (oddIcc X) ∪
            @Finset.filter _ (fun n => ∃ j ≤ M, (X : ℝ) ^ (-ε) < Real.log (syracuseIter j n : ℝ) -
              (Real.log (n : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j n).sum : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc X) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
          rcases hn.2 with h | h <;> [exact Or.inl ⟨hn.1, h⟩; exact Or.inr ⟨hn.1, h⟩]
        exact_mod_cast le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
      exact hfilt
    have htail : probOddIcc X (fun n => M + (syracuseVals M n).sum < t) ≤
        (K_tv + 2 * K_ch) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have htv_b := htv hX2 le_rfl (fun S => M + S < t)
      have hlaw_le : syrSumLaw M (fun S => M + S < t) ≤ 2 * K_ch * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hmono_law : syrSumLaw M (fun S => M + S < t) ≤
            syrSumLaw M (fun S => |(S : ℝ) - 2 * (M : ℝ)| ≥ δ * (M : ℝ)) := by
          apply syrSumLaw_mono M
          intro S hS
          have hSR : (M : ℝ) + (S : ℝ) < (t : ℝ) := by exact_mod_cast hS
          have hdiff : δ * (M : ℝ) ≤ 2 * (M : ℝ) - (S : ℝ) := by
            have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith only [hSR, ht_lt_M, hδ_pos, hMnn]
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith only [hdiff, hδ_pos, Nat.cast_nonneg (α := ℝ) M])]
          exact hdiff
        have hch_b := hch hM_ge1
        have hexp_le : Real.exp (-γ_ch * (M : ℝ)) ≤ K_ch * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          have harg : -γ_ch * (M : ℝ) ≤ -(γ_ch * c_S / 2) * Real.log (X : ℝ) := by
            nlinarith only [hM_ge_half, hγ_pos]
          exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (X : ℝ)) hlogX_pos)
        linarith only [hmono_law, hch_b, hexp_le]
      have habs := (abs_le.mp htv_b).2
      linarith only [habs, hlaw_le]
    have hlin_b := hlin hX2 (le_rfl : M ≤ ⌊c_S * Real.log (X : ℝ)⌋₊)
    have hK_ge : K_lin + K_tv + 2 * K_ch ≤ K := le_max_right _ _
    have hmul_K := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
    linarith only [hunion, htail, hlin_b, hmul_K]
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow hlogX_pos.le hlt.le (Nat.cast_nonneg A)
      have hm := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
      rwa [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hm
    have hK_ge := mul_le_mul_of_nonneg_right (show L_thr ^ (A : ℝ) ≤ K from le_max_left _ _)
      (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)))
    exact le_trans (probOddIcc_le_one X _) (le_trans h1 hK_ge)

/-! ### 2.3 Exact Three-Way Base-`B` Obstruction Theorems (`B = 3^m, 2^m, 6^m`, `4.82×` Past Terras) -/

/-- Shared `2`-adic shell decomposition on `Finset.Icc 1 X`: splits `n = 2^v * q` into shells
`v < V` (`q ∈ oddIcc (X / 2^v)`) and tail `twoVal n ≥ V` (cardinality `≤ X / 2^V`). -/
private theorem sum_Icc_twoVal_decomp (X V : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, f n =
      (∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), f (2 ^ v * q)) +
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), f n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => twoVal n < V)]
  congr 1
  set S_lo := (Finset.Icc 1 X).filter (fun n => twoVal n < V)
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_lo) (t := Finset.range V) (g := twoVal)
    (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) f).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun v hv => ?_
  refine Finset.sum_nbij stripTwos ?_ ?_ ?_ ?_
  · intro n hn
    have hn_lo := (Finset.mem_filter.mp hn).1
    have hv_eq : twoVal n = v := (Finset.mem_filter.mp hn).2
    have hnIcc := (Finset.mem_filter.mp hn_lo).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos (by omega), ?_⟩,
      Nat.odd_iff.mpr (stripTwos_mod_two (by omega))⟩
    have hmul := twoVal_mul_stripTwos n; rw [hv_eq] at hmul
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by rw [mul_comm, hmul]; exact hnX)
  · intro n₁ hn₁ n₂ hn₂ heq
    have hv₁ : twoVal n₁ = v := (Finset.mem_filter.mp hn₁).2
    have hv₂ : twoVal n₂ = v := (Finset.mem_filter.mp hn₂).2
    calc n₁ = 2 ^ twoVal n₁ * stripTwos n₁ := (twoVal_mul_stripTwos n₁).symm
      _ = 2 ^ v * stripTwos n₂ := by rw [hv₁, heq]
      _ = 2 ^ twoVal n₂ * stripTwos n₂ := by rw [hv₂]
      _ = n₂ := twoVal_mul_stripTwos n₂
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqodd⟩
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqIcc).1
    have hqdiv : q ≤ X / 2 ^ v := (Finset.mem_Icc.mp hqIcc).2
    have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
    have hmul_le : 2 ^ v * q ≤ X := by
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hqdiv; linarith only [this]
    have h2v_val : twoVal (2 ^ v * q) = v := by
      have hfact := twoVal_eq_factorization (2 ^ v * q)
      rw [hfact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]
    have hstrip : stripTwos (2 ^ v * q) = q := by
      have h1 := twoVal_mul_stripTwos (2 ^ v * q); rw [h2v_val] at h1
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h1
    refine ⟨2 ^ v * q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hmul_le⟩,
       by rw [h2v_val]; exact Finset.mem_range.mp hv⟩, h2v_val⟩, hstrip⟩
  · intro n hn
    have hv_eq : twoVal n = v := (Finset.mem_filter.mp hn).2
    rw [← hv_eq, twoVal_mul_stripTwos n]

/-- Cardinality upper bound on the high-valuation tail `{n ∈ Icc 1 X : V ≤ twoVal n}`: `≤ X / 2^V`. -/
private theorem card_Icc_twoVal_ge_le (X V : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤ (X : ℝ) / ((2 ^ V : ℕ) : ℝ) := by
  have hsub : (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V) ⊆
      (Finset.Icc 1 (X / 2 ^ V)).image (fun m => 2 ^ V * m) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hge⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
    have hV_le : V ≤ twoVal n := Nat.le_of_not_lt hge
    set m : ℕ := 2 ^ (twoVal n - V) * stripTwos n
    have hmul : 2 ^ V * m = n := by
      dsimp only [m]
      rw [← mul_assoc, ← pow_add, show V + (twoVal n - V) = twoVal n by omega, twoVal_mul_stripTwos n]
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmul⟩
    · dsimp only [m]; exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by positivity) (by
        have := stripTwos_pos (by omega : 0 < n); omega))
    · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos V)).mpr (by rw [mul_comm, hmul]; exact hnX)
  have hcard : ((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card ≤ X / 2 ^ V := by
    calc _ ≤ ((Finset.Icc 1 (X / 2 ^ V)).image (fun m => 2 ^ V * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (X / 2 ^ V)).card := Finset.card_image_le
      _ = X / 2 ^ V := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hR : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤ ((X / 2 ^ V : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  have hdiv : ((X / 2 ^ V : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ V : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ V)
  exact le_trans hR hdiv

/-- Helper: `m * logBase (a ^ m) x = logBase a x` for `a ≥ 2`, `m ≥ 1`. -/
private theorem m_mul_logBase_pow_jb (a m : ℕ) (ha : 2 ≤ a) (hm : 1 ≤ m) (x : ℝ) :
    (m : ℝ) * logBase (a ^ m) x = logBase a x := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold logBase; rw [Nat.cast_pow, Real.log_pow]; field_simp [hm_ne, hloga.ne']

/-- Helper: shell-scale lower bound `log (X / 2^v) ≥ (1 - η / 2) * log X` for `v < V` when `2^V ≤ 2 log X`. -/
private theorem shell_log_lower_jb {X V v : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hL100 : 100 ≤ Real.log (X : ℝ))
    (hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ)) (h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ))
    (hv : v < V) :
    2 ≤ X / 2 ^ v ∧ (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    by_contra h0; push Not at h0
    have hX0 : X = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg X)
    subst hX0; simp at hL100; linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hL100]
  set Y : ℕ := X / 2 ^ v
  have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
    le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (le_of_lt hv))) h2V_le
  have hY_lo : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Y : ℝ) := by
    have h1 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / ((2 ^ v : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) h2v_le
    have h2 : (X : ℝ) / ((2 ^ v : ℕ) : ℝ) - 1 ≤ (Y : ℝ) := by
      have hnat : X < 2 ^ v * (Y + 1) := by
        dsimp only [Y]; have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (Nat.two_pow_pos v); nlinarith
      have hR : (X : ℝ) < ((2 ^ v : ℕ) : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
    have h3 : (4 : ℝ) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
      rw [Real.exp_log hX_pos] at hsq
      simp [Finset.sum_range_succ, Nat.factorial] at hsq
      nlinarith only [hsq, hL100]
    have h4 : (X : ℝ) / (4 * Real.log (X : ℝ)) = ((X : ℝ) / (2 * Real.log (X : ℝ))) / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY_lo
  have hlogY_lo : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have hlog_div : Real.log (X : ℝ) - Real.log (4 * Real.log (X : ℝ)) ≤ Real.log (Y : ℝ) := by
      have := Real.log_le_log (by positivity) hY_lo
      rwa [Real.log_div hX_pos.ne' (by positivity)] at this
    have h4log : Real.log (4 * Real.log (X : ℝ)) ≤ (η / 2) * Real.log (X : ℝ) := by
      have h1 : Real.log (4 * Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
        have ha := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.log (X : ℝ)) by positivity)
        have hb : Real.log (Real.log (X : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (X : ℝ))) := by
          rw [Real.log_sqrt hlogX_pos.le]; ring
        have hc : Real.log 4 ≤ 2 := by
          have h4e : (4 : ℝ) < Real.exp 2 := by
            have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1]
          exact (Real.log_lt_log (by norm_num) h4e).le.trans (le_of_eq (Real.log_exp 2))
        rw [Real.log_mul (by norm_num) hlogX_pos.ne']
        have hsqrt10 : 10 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have h10 : (10 : ℝ) = Real.sqrt 100 := by
            rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h10]; exact Real.sqrt_le_sqrt hL100
        linarith only [ha, hb, hc, hsqrt10]
      have h2 : 4 * Real.sqrt (Real.log (X : ℝ)) ≤ (η / 2) * Real.log (X : ℝ) := by
        have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
          Real.mul_self_sqrt hlogX_pos.le
        have h64 : 64 ≤ Real.log (X : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη0)).mp hLη
        have hsqrt_ge : 8 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
          have hprod : (η * Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) * η ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hlogX_pos.le]; ring
          have hnn : 0 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by positivity
          nlinarith only [h64, hprod, hnn]
        have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (Real.log (X : ℝ)))
        rw [mul_assoc, hsq] at hmul; linarith only [hmul]
      linarith only [h1, h2]
    linarith only [hlog_div, h4log]
  have hY2 : 2 ≤ Y := by
    have h1 : Real.log 2 < Real.log (Y : ℝ) := by
      have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
      have h2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      nlinarith only [hlogY_lo, h1m, hL100, h2]
    exact_mod_cast ((Real.log_lt_log_iff (by norm_num) hY_pos).mp h1).le
  exact ⟨hY2, hlogY_lo⟩

/-- **Part 2(d) — Exact Compressed-Collatz `T^k` Base-`3^m` Obstruction (`4.82×` Past Terras)**:
for EVERY `m ≥ 1`, `0 < c < 2 / log(4/3)`, and `k : ℕ → ℕ` with `k X ≤ ⌊c * log X⌋₊` eventually,
the `m`-th Weyl harmonic in base `3^m` satisfies
`‖compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) m‖ → 1 / √(1 + (2π / log 3)^2) > 17/100`! -/
theorem comp_ensemble_pow3_weyl_norm_tendsto {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) {k : ℕ → ℕ}
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ => ‖compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) (m : ℤ)‖)
      Filter.atTop (nhds (1 / Real.sqrt (1 + (2 * Real.pi / Real.log 3) ^ 2))) := by
  have hlog3 : 0 < Real.log ((3 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  obtain ⟨ε_lin, K_odd, hε_pos, hK_odd, hodd⟩ := probOddIcc_compIter_log_approx 1 le_rfl hc'_pos hc'_lt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
  set K_sh : ℝ := 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp + 2 * K_odd
  -- First show the difference between `compEnsembleWeyl` and the locked base-`3` phase vanishes!
  have hdiff_zero : Filter.Tendsto (fun X : ℕ =>
      ‖compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) (m : ℤ)‖ -
        ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (n : ℝ)))‖)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Filter.eventually_atTop.mp hk_le with ⟨X₁, hX₁⟩
    set K_tot : ℝ := 2 + K_sh / (1 - η / 2)
    have hK_tot_pos : 0 < K_tot := by
      dsimp only [K_tot, K_sh]
      have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
      positivity
    set L_thr : ℝ := max 100 (max (64 / η ^ 2) (K_tot / δ + 1))
    set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog_gt : L_thr < Real.log (X : ℝ) := by
      have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp L_thr < (X : ℝ) := by
        have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
        linarith only [Nat.le_ceil (Real.exp L_thr), hR]
      have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
    have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
    have hLδ : K_tot / δ < Real.log (X : ℝ) :=
      lt_of_le_of_lt (by
        have h1 : K_tot / δ + 1 ≤ L_thr := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith only [h1]) hlog_gt
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have h2 := Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2)
        have h3 := (div_le_iff₀ hlog2).mp h2
        linarith only [h3]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL100])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right h1 hlog2
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    -- Rewrite `compEnsembleWeyl` with `m * logBase (3^m) = logBase 3`.
    have hw_eq : compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) (m : ℤ) =
        (((1 / (X : ℝ) : ℝ) : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (compIter (k X) n : ℝ)) := by
      unfold compEnsembleWeyl
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Int.cast_natCast, m_mul_logBase_pow_jb 3 m (by decide) hm]
    -- Compare against `eUnit (-(k X) * logBase 3 2) * eUnit (logBase 3 n)`!
    let g : ℕ → ℂ := fun n =>
      eUnit (logBase 3 (compIter (k X) n : ℝ)) -
        eUnit (-(k X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))
    have hphase_norm :
        ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ =
          ‖(((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (n : ℝ))‖ := by
      rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 hL100 hLη h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      by_cases hvk : v ≤ k X
      · set t : ℕ := k X - v
        have ht_le_Y : t ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
          apply Nat.le_floor
          have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (by positivity))
          have htR : (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          have hcc' : c ≤ c' * (1 - η / 2) := by
            dsimp only [η]; have : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
            linarith only [this, hc'_gt]
          calc (t : ℝ) ≤ c * Real.log (X : ℝ) := le_trans htR hkR
            _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
            _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
            _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le
        have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
          rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
        set Bad : Finset ℕ := (oddIcc Y).filter (fun q =>
          (Y : ℝ) ^ (-ε_lin) < Real.log (compIter t q : ℝ) -
            (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2))
        have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
          have hb := hodd hY2 ht_le_Y
          unfold probOddIcc at hb
          rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
          have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun q =>
              (Y : ℝ) ^ (-ε_lin) < Real.log (compIter t q : ℝ) -
                (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
            congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          rw [hce]; linarith only [hb]
        have hpt : ∀ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ ≤
            if q ∈ Bad then (2 : ℝ) else 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by
          intro q hq
          by_cases hqb : q ∈ Bad
          · simp only [hqb, ↓reduceIte]
            calc ‖g (2 ^ v * q)‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          · simp only [hqb, ↓reduceIte]
            have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
            have hcomp_eq : compIter (k X) (2 ^ v * q) = compIter t q := by
              rw [show k X = t + v by omega, compIter_add, compIter_two_pow_mul_jb]
            have hle_err : Real.log (compIter t q : ℝ) -
                (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2) ≤
                (Y : ℝ) ^ (-ε_lin) := by
              by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, not_le.mp hgt⟩)
            have hge_err := log_compIter_ge_linear_of_odd (t := t) hq_odd
            have hphase_eq : eUnit (-(k X : ℝ) * logBase 3 2) * eUnit (logBase 3 ((2 ^ v * q : ℕ) : ℝ)) =
                eUnit (logBase 3 (q : ℝ) + (compOddCount t q : ℝ) - (t : ℝ) * logBase 3 2) := by
              rw [← eUnit_add]
              have harg : logBase 3 ((2 ^ v * q : ℕ) : ℝ) = (v : ℝ) * logBase 3 2 + logBase 3 (q : ℝ) := by
                unfold logBase; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                  Real.log_mul (by positivity) hq_pos.ne', Real.log_pow, add_div]; ring
              have hkv : -(k X : ℝ) + (v : ℝ) = -(t : ℝ) := by
                have : (t : ℝ) = (k X : ℝ) - (v : ℝ) := Nat.cast_sub hvk
                linarith only [this]
              have hshift : logBase 3 (q : ℝ) + (compOddCount t q : ℝ) - (t : ℝ) * logBase 3 2 =
                  (-(k X : ℝ) * logBase 3 2 + logBase 3 ((2 ^ v * q : ℕ) : ℝ)) +
                    ((compOddCount t q : ℤ) : ℝ) := by
                rw [harg]; push_cast
                have : -(k X : ℝ) * logBase 3 2 + (v : ℝ) * logBase 3 2 = -(t : ℝ) * logBase 3 2 := by
                  rw [← add_mul, hkv]
                linarith only [this]
              rw [hshift, eUnit_add_int]
            dsimp only [g]
            rw [hcomp_eq, hphase_eq]
            have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
              rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
              have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
              rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
            have hdiff_log : logBase 3 (compIter t q : ℝ) -
                (logBase 3 (q : ℝ) + (compOddCount t q : ℝ) - (t : ℝ) * logBase 3 2) =
                (Real.log (compIter t q : ℝ) -
                  (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) /
                  Real.log ((3 : ℕ) : ℝ) := by
              unfold logBase; rw [Nat.cast_ofNat]
              have h3ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
              field_simp [h3ne]
            calc ‖eUnit _ - eUnit _‖
                ≤ 2 * Real.pi * |logBase 3 (compIter t q : ℝ) -
                    (logBase 3 (q : ℝ) + (compOddCount t q : ℝ) - (t : ℝ) * logBase 3 2)| :=
                  norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) *
                    (Real.log (compIter t q : ℝ) -
                      (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) := by
                  rw [hdiff_log, abs_div, abs_of_pos hlog3, abs_of_nonneg (by linarith only [hge_err])]; ring
              _ ≤ 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_exp / Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hle_err hY_dec) (by positivity)
              _ = 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
        have hY_sum : ‖∑ q ∈ oddIcc Y, g (2 ^ v * q)‖ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
          calc _ ≤ ∑ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad then (2 : ℝ) else
                  2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt
            _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad then (2 : ℝ) else 0) +
                  2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                refine Finset.sum_le_sum fun q _ => ?_
                have hnn : 0 ≤ 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
                split_ifs <;> linarith only [hnn]
            _ = 2 * (Bad.card : ℝ) + ((oddIcc Y).card : ℝ) *
                  (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
                have hrew : ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) =
                    2 * (((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                      ((oddIcc Y).card : ℝ) * (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                  dsimp only [K_sh]; ring
                linarith only [hbad_card, hrew]
        have hdiv_le : K_sh / Real.log (Y : ℝ) ≤ K_sh / (1 - η / 2) / Real.log (X : ℝ) := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (by dsimp only [K_sh]; positivity)
            (mul_pos (by linarith only [hη1]) hlogX_pos) hlogY_lo
        exact le_trans hY_sum (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
      · -- Case `k X < v`: `compIter (k X) (2^v * q) = 2^(v - k X) * q`, so `g (2^v * q) = 0` IDENTICALLY!
        have hzero : ∀ q ∈ oddIcc Y, g (2 ^ v * q) = 0 := by
          intro q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
          have hci := (compIter_and_oddCount_two_pow_mul_le (v := v) (r := k X) (q := q) (by omega)).1
          dsimp only [g]
          rw [hci, ← eUnit_add]
          have harg : logBase 3 ((2 ^ (v - k X) * q : ℕ) : ℝ) =
              -(k X : ℝ) * logBase 3 2 + logBase 3 ((2 ^ v * q : ℕ) : ℝ) := by
            unfold logBase
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul (by positivity) hq_pos.ne', Real.log_mul (by positivity) hq_pos.ne',
              Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : k X ≤ v)]
            simp only [Nat.cast_ofNat]
            ring
          rw [harg, sub_self]
        rw [Finset.sum_eq_zero hzero, norm_zero]
        have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
        have hKsh_nn : 0 ≤ K_sh := by dsimp only [K_sh]; positivity
        positivity
    -- Combine `v < V` shells + `v ≥ V` tail!
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤
        (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    have hdiff_Icc :
        ‖compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) (m : ℤ) -
          (((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ ≤
          K_tot / Real.log (X : ℝ) := by
      rw [hw_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      change (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, g n‖ ≤ _
      rw [sum_Icc_twoVal_decomp X V g]
      have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ := norm_sum_le _ _
          _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
          _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_shells (by
                have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
                have hKsh_nn : 0 ≤ K_sh := by dsimp only [K_sh]; positivity
                positivity)
      have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), g n‖ ≤
          2 * ((X : ℝ) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖g n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), (2 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by
                calc ‖g _‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
                  _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          _ = 2 * (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hcard_hi (by norm_num)
      have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
      have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) +
          2 * ((X : ℝ) / Real.log (X : ℝ))) = K_tot / Real.log (X : ℝ) := by
        dsimp only [K_tot]; field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      linarith only [hm, hrew]
    rw [Real.dist_eq, sub_zero, ← hphase_norm]
    have htri := abs_norm_sub_norm_le
      (compEnsembleWeyl (Finset.Icc 1 X) (3 ^ m) (k X) (m : ℤ))
      ((((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))
    have hltδ : K_tot / Real.log (X : ℝ) < δ :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hδ).mp hLδ; linarith only [this])
    exact lt_of_le_of_lt (le_trans htri hdiff_Icc) hltδ
  have hmain := weyl_logBase_Icc_norm_tendsto (a := 3) (by decide)
  have hcomb := hdiff_zero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => ?_
  ring

/-- **Part 2(e) — Exact Syracuse `S^k` Base-`2^m` Obstruction (`4.82×` Past Terras)**:
for EVERY `m ≥ 1`, `0 < c < 1 / log(4/3)`, and `k : ℕ → ℕ` with `k X ≤ ⌊c * log X⌋₊` eventually,
`‖syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) m‖ → 1 / √(1 + (2π / log 2)^2) > 10/100`! -/
theorem syracuse_ensemble_pow2_weyl_norm_tendsto {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {k : ℕ → ℕ}
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ => ‖syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) (m : ℤ)‖)
      Filter.atTop (nhds (1 / Real.sqrt (1 + (2 * Real.pi / Real.log 2) ^ 2))) := by
  have hlog2 : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  set ε_lin : ℝ := (1 - c' * Real.log (4 / 3 : ℝ)) / 4
  have hε_pos : 0 < ε_lin := by
    dsimp only [ε_lin]; have := (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))).mp hc'_lt
    linarith only [this]
  obtain ⟨K_odd, hK_odd, hodd⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc'_pos hc'_lt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
  set K_sh : ℝ := 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp + 2 * K_odd
  have hdiff_zero : Filter.Tendsto (fun X : ℕ =>
      ‖syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) (m : ℤ)‖ -
        ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (n : ℝ)))‖)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Filter.eventually_atTop.mp hk_le with ⟨X₁, hX₁⟩
    set K_tot : ℝ := 2 + K_sh / (1 - η / 2)
    have hK_tot_pos : 0 < K_tot := by
      dsimp only [K_tot, K_sh]
      have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
      positivity
    set L_thr : ℝ := max 100 (max (64 / η ^ 2) (K_tot / δ + 1))
    set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog_gt : L_thr < Real.log (X : ℝ) := by
      have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp L_thr < (X : ℝ) := by
        have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
        linarith only [Nat.le_ceil (Real.exp L_thr), hR]
      have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
    have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
    have hLδ : K_tot / δ < Real.log (X : ℝ) :=
      lt_of_le_of_lt (by
        have h1 : K_tot / δ + 1 ≤ L_thr := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith only [h1]) hlog_gt
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
          (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL100])) (Real.log_pos (by norm_num)).le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have hlg2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have := mul_lt_mul_of_pos_right h1 hlg2
        rwa [add_mul, div_mul_cancel₀ _ hlg2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    have hw_eq : syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) (m : ℤ) =
        (((1 / (X : ℝ) : ℝ) : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (syracuseIter (k X) (stripTwos n) : ℝ)) := by
      unfold syrStripEnsembleWeyl
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Int.cast_natCast, m_mul_logBase_pow_jb 2 m (by decide) hm]
    let g : ℕ → ℂ := fun n =>
      eUnit (logBase 2 (syracuseIter (k X) (stripTwos n) : ℝ)) -
        eUnit ((k X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))
    have hphase_norm :
        ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit ((k X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))‖ =
          ‖(((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (n : ℝ))‖ := by
      rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 hL100 hLη h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      have hk_le_Y : k X ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (by positivity))
        have hcc' : c ≤ c' * (1 - η / 2) := by
          dsimp only [η]; have : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
          linarith only [this, hc'_gt]
        calc (k X : ℝ) ≤ c * Real.log (X : ℝ) := hkR
          _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
          _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      set Bad : Finset ℕ := (oddIcc Y).filter (fun q => ∃ j ≤ k X,
        (Y : ℝ) ^ (-ε_lin) < Real.log (syracuseIter j q : ℝ) -
          (Real.log (q : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j q).sum : ℝ) * Real.log 2))
      have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
        have hb := hodd hY2 hk_le_Y
        unfold probOddIcc at hb
        rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
        have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun N => ∃ j ≤ k X,
            (Y : ℝ) ^ (-((1 - c' * Real.log (4 / 3 : ℝ)) / 4)) < Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
          congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
        rw [hce]; linarith only [hb]
      have hpt : ∀ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ ≤
          if q ∈ Bad then (2 : ℝ) else 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by
        intro q hq
        by_cases hqb : q ∈ Bad
        · simp only [hqb, ↓reduceIte]
          calc ‖g (2 ^ v * q)‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
        · simp only [hqb, ↓reduceIte]
          have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
          have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2v_val : twoVal (2 ^ v * q) = v := by
            have hfact := twoVal_eq_factorization (2 ^ v * q)
            rw [hfact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]
          have hstrip : stripTwos (2 ^ v * q) = q := by
            have h1 := twoVal_mul_stripTwos (2 ^ v * q); rw [h2v_val] at h1
            exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h1
          have hle_err : Real.log (syracuseIter (k X) q : ℝ) -
              (Real.log (q : ℝ) + (k X : ℝ) * Real.log 3 - ((syracuseVals (k X) q).sum : ℝ) * Real.log 2) ≤
              (Y : ℝ) ^ (-ε_lin) := by
            by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, k X, le_rfl, not_le.mp hgt⟩)
          have hge_err := log_syracuseIter_ge_linear (k := k X) hq_odd
          have hphase_eq : eUnit ((k X : ℝ) * logBase 2 3) * eUnit (logBase 2 ((2 ^ v * q : ℕ) : ℝ)) =
              eUnit (logBase 2 (q : ℝ) + (k X : ℝ) * logBase 2 3 - ((syracuseVals (k X) q).sum : ℝ)) := by
            rw [← eUnit_add]
            have harg : logBase 2 ((2 ^ v * q : ℕ) : ℝ) = (v : ℝ) + logBase 2 (q : ℝ) := by
              unfold logBase; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                Real.log_mul (by positivity) hq_pos.ne', Real.log_pow, add_div]
              have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
              field_simp [h2ne]
            have hshift : logBase 2 (q : ℝ) + (k X : ℝ) * logBase 2 3 - ((syracuseVals (k X) q).sum : ℝ) =
                ((k X : ℝ) * logBase 2 3 + logBase 2 ((2 ^ v * q : ℕ) : ℝ)) +
                  ((-(v : ℤ) - ((syracuseVals (k X) q).sum : ℤ) : ℤ) : ℝ) := by
              rw [harg, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; ring
            rw [hshift, eUnit_add_int]
          dsimp only [g]
          rw [hstrip, hphase_eq]
          have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
            rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
            have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
            rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
          have hdiff_log : logBase 2 (syracuseIter (k X) q : ℝ) -
              (logBase 2 (q : ℝ) + (k X : ℝ) * logBase 2 3 - ((syracuseVals (k X) q).sum : ℝ)) =
              (Real.log (syracuseIter (k X) q : ℝ) -
                (Real.log (q : ℝ) + (k X : ℝ) * Real.log 3 - ((syracuseVals (k X) q).sum : ℝ) * Real.log 2)) /
                Real.log ((2 : ℕ) : ℝ) := by
            unfold logBase; rw [Nat.cast_ofNat]
            have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [h2ne]
          calc ‖eUnit _ - eUnit _‖
              ≤ 2 * Real.pi * |logBase 2 (syracuseIter (k X) q : ℝ) -
                  (logBase 2 (q : ℝ) + (k X : ℝ) * logBase 2 3 - ((syracuseVals (k X) q).sum : ℝ))| :=
                norm_eUnit_sub_eUnit_le _ _
            _ = 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) *
                  (Real.log (syracuseIter (k X) q : ℝ) -
                    (Real.log (q : ℝ) + (k X : ℝ) * Real.log 3 - ((syracuseVals (k X) q).sum : ℝ) * Real.log 2)) := by
                rw [hdiff_log, abs_div, abs_of_pos hlog2, abs_of_nonneg (by linarith only [hge_err])]; ring
            _ ≤ 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * (K_exp / Real.log (Y : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans hle_err hY_dec) (by positivity)
            _ = 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
      have hY_sum : ‖∑ q ∈ oddIcc Y, g (2 ^ v * q)‖ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
        calc _ ≤ ∑ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad then (2 : ℝ) else
                2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt
          _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad then (2 : ℝ) else 0) +
                2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              refine Finset.sum_le_sum fun q _ => ?_
              have hnn : 0 ≤ 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
              split_ifs <;> linarith only [hnn]
          _ = 2 * (Bad.card : ℝ) + ((oddIcc Y).card : ℝ) *
                (2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
              have hrew : ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) =
                  2 * (((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                    ((oddIcc Y).card : ℝ) * (2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                dsimp only [K_sh]; ring
              linarith only [hbad_card, hrew]
      have hdiv_le : K_sh / Real.log (Y : ℝ) ≤ K_sh / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by dsimp only [K_sh]; positivity)
          (mul_pos (by linarith only [hη1]) hlogX_pos) hlogY_lo
      exact le_trans hY_sum (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤
        (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    have hdiff_Icc :
        ‖syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) (m : ℤ) -
          (((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit ((k X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))‖ ≤
          K_tot / Real.log (X : ℝ) := by
      rw [hw_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      change (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, g n‖ ≤ _
      rw [sum_Icc_twoVal_decomp X V g]
      have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ := norm_sum_le _ _
          _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
          _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_shells (by
                have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
                have hKsh_nn : 0 ≤ K_sh := by dsimp only [K_sh]; positivity
                positivity)
      have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), g n‖ ≤
          2 * ((X : ℝ) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖g n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), (2 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by
                calc ‖g _‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
                  _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          _ = 2 * (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hcard_hi (by norm_num)
      have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
      have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) +
          2 * ((X : ℝ) / Real.log (X : ℝ))) = K_tot / Real.log (X : ℝ) := by
        dsimp only [K_tot]; field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      linarith only [hm, hrew]
    rw [Real.dist_eq, sub_zero, ← hphase_norm]
    have htri := abs_norm_sub_norm_le
      (syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ m) (k X) (m : ℤ))
      ((((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit ((k X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ)))
    have hltδ : K_tot / Real.log (X : ℝ) < δ :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hδ).mp hLδ; linarith only [this])
    exact lt_of_le_of_lt (le_trans htri hdiff_Icc) hltδ
  have hmain := weyl_logBase_Icc_norm_tendsto (a := 2) (by decide)
  have hcomb := hdiff_zero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => ?_
  ring

/-- **Part 2(f) — Exact Standard-Collatz `C^k` Base-`6^m` Obstruction (`4.82×` Past Terras)**:
for EVERY `m ≥ 1`, `0 < c < 3 / log(4/3)`, and `k : ℕ → ℕ` with `k X ≤ ⌊c * log X⌋₊` eventually,
`‖stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) m‖ → 1 / √(1 + (2π / log 6)^2) > 27/100`! -/
theorem std_ensemble_pow6_weyl_norm_tendsto {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) {k : ℕ → ℕ}
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ => ‖stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) (m : ℤ)‖)
      Filter.atTop (nhds (1 / Real.sqrt (1 + (2 * Real.pi / Real.log 6) ^ 2))) := by
  have hlog6 : 0 < Real.log ((6 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 3 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 3 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  obtain ⟨ε_lin, K_odd, hε_pos, hK_odd, hodd⟩ := probOddIcc_collatzIter_log_approx 1 le_rfl hc'_pos hc'_lt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
  set K_sh : ℝ := 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp + 2 * K_odd
  have hdiff_zero : Filter.Tendsto (fun X : ℕ =>
      ‖stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) (m : ℤ)‖ -
        ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 6 (n : ℝ)))‖)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Filter.eventually_atTop.mp hk_le with ⟨X₁, hX₁⟩
    set K_tot : ℝ := 2 + K_sh / (1 - η / 2)
    have hK_tot_pos : 0 < K_tot := by
      dsimp only [K_tot, K_sh]
      have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
      positivity
    set L_thr : ℝ := max 100 (max (64 / η ^ 2) (K_tot / δ + 1))
    set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog_gt : L_thr < Real.log (X : ℝ) := by
      have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp L_thr < (X : ℝ) := by
        have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
        linarith only [Nat.le_ceil (Real.exp L_thr), hR]
      have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
    have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
    have hLδ : K_tot / δ < Real.log (X : ℝ) :=
      lt_of_le_of_lt (by
        have h1 : K_tot / δ + 1 ≤ L_thr := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith only [h1]) hlog_gt
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL100])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right h1 hlog2
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    have hw_eq : stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) (m : ℤ) =
        (((1 / (X : ℝ) : ℝ) : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 6 (collatzIter (k X) n : ℝ)) := by
      unfold stdEnsembleWeyl
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Int.cast_natCast, m_mul_logBase_pow_jb 6 m (by decide) hm]
    let g : ℕ → ℂ := fun n =>
      eUnit (logBase 6 (collatzIter (k X) n : ℝ)) -
        eUnit (-(k X : ℝ) * logBase 6 2) * eUnit (logBase 6 (n : ℝ))
    have hphase_norm :
        ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 6 2) * eUnit (logBase 6 (n : ℝ))‖ =
          ‖(((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 6 (n : ℝ))‖ := by
      rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 hL100 hLη h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      by_cases hvk : v ≤ k X
      · set t : ℕ := k X - v
        have ht_le_Y : t ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
          apply Nat.le_floor
          have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (by positivity))
          have htR : (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          have hcc' : c ≤ c' * (1 - η / 2) := by
            dsimp only [η]; have : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
            linarith only [this, hc'_gt]
          calc (t : ℝ) ≤ c * Real.log (X : ℝ) := le_trans htR hkR
            _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
            _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
            _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le
        have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
          rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
        set Bad : Finset ℕ := (oddIcc Y).filter (fun q =>
          (Y : ℝ) ^ (-ε_lin) < Real.log (collatzIter t q : ℝ) -
            (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2))
        have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
          have hb := hodd hY2 ht_le_Y
          unfold probOddIcc at hb
          rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
          have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun q =>
              (Y : ℝ) ^ (-ε_lin) < Real.log (collatzIter t q : ℝ) -
                (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2))
              (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
            congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          rw [hce]; linarith only [hb]
        have hpt : ∀ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ ≤
            if q ∈ Bad then (2 : ℝ) else 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by
          intro q hq
          by_cases hqb : q ∈ Bad
          · simp only [hqb, ↓reduceIte]
            calc ‖g (2 ^ v * q)‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          · simp only [hqb, ↓reduceIte]
            have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
            have hci_eq : collatzIter (k X) (2 ^ v * q) = collatzIter t q := by
              rw [show k X = t + v by omega, collatzIter_add, collatzIter_two_pow_mul_jb]
            have hle_err : Real.log (collatzIter t q : ℝ) -
                (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2) ≤
                (Y : ℝ) ^ (-ε_lin) := by
              by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, not_le.mp hgt⟩)
            have hge_err := log_collatzIter_ge_linear_of_odd (t := t) hq_odd
            have hphase_eq : eUnit (-(k X : ℝ) * logBase 6 2) * eUnit (logBase 6 ((2 ^ v * q : ℕ) : ℝ)) =
                eUnit (logBase 6 (q : ℝ) + (stdOddCount t q : ℝ) - (t : ℝ) * logBase 6 2) := by
              rw [← eUnit_add]
              have harg : logBase 6 ((2 ^ v * q : ℕ) : ℝ) = (v : ℝ) * logBase 6 2 + logBase 6 (q : ℝ) := by
                unfold logBase; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                  Real.log_mul (by positivity) hq_pos.ne', Real.log_pow, add_div]; ring
              have hkv : -(k X : ℝ) + (v : ℝ) = -(t : ℝ) := by
                have : (t : ℝ) = (k X : ℝ) - (v : ℝ) := Nat.cast_sub hvk
                linarith only [this]
              have hshift : logBase 6 (q : ℝ) + (stdOddCount t q : ℝ) - (t : ℝ) * logBase 6 2 =
                  (-(k X : ℝ) * logBase 6 2 + logBase 6 ((2 ^ v * q : ℕ) : ℝ)) +
                    ((stdOddCount t q : ℤ) : ℝ) := by
                rw [harg]; push_cast
                have : -(k X : ℝ) * logBase 6 2 + (v : ℝ) * logBase 6 2 = -(t : ℝ) * logBase 6 2 := by
                  rw [← add_mul, hkv]
                linarith only [this]
              rw [hshift, eUnit_add_int]
            dsimp only [g]
            rw [hci_eq, hphase_eq]
            have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
              rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
              have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
              rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
            have hdiff_log : logBase 6 (collatzIter t q : ℝ) -
                (logBase 6 (q : ℝ) + (stdOddCount t q : ℝ) - (t : ℝ) * logBase 6 2) =
                (Real.log (collatzIter t q : ℝ) -
                  (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) /
                  Real.log ((6 : ℕ) : ℝ) := by
              unfold logBase; rw [Nat.cast_ofNat]
              have h6ne : Real.log 6 ≠ 0 := (Real.log_pos (by norm_num)).ne'
              field_simp [h6ne]
            calc ‖eUnit _ - eUnit _‖
                ≤ 2 * Real.pi * |logBase 6 (collatzIter t q : ℝ) -
                    (logBase 6 (q : ℝ) + (stdOddCount t q : ℝ) - (t : ℝ) * logBase 6 2)| :=
                  norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) *
                    (Real.log (collatzIter t q : ℝ) -
                      (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) := by
                  rw [hdiff_log, abs_div, abs_of_pos hlog6, abs_of_nonneg (by linarith only [hge_err])]; ring
              _ ≤ 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * (K_exp / Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hle_err hY_dec) (by positivity)
              _ = 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
        have hY_sum : ‖∑ q ∈ oddIcc Y, g (2 ^ v * q)‖ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
          calc _ ≤ ∑ q ∈ oddIcc Y, ‖g (2 ^ v * q)‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad then (2 : ℝ) else
                  2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt
            _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad then (2 : ℝ) else 0) +
                  2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                refine Finset.sum_le_sum fun q _ => ?_
                have hnn : 0 ≤ 2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
                split_ifs <;> linarith only [hnn]
            _ = 2 * (Bad.card : ℝ) + ((oddIcc Y).card : ℝ) *
                  (2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) := by
                have hrew : ((oddIcc Y).card : ℝ) * (K_sh / Real.log (Y : ℝ)) =
                    2 * (((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                      ((oddIcc Y).card : ℝ) * (2 * Real.pi / Real.log ((6 : ℕ) : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                  dsimp only [K_sh]; ring
                linarith only [hbad_card, hrew]
        have hdiv_le : K_sh / Real.log (Y : ℝ) ≤ K_sh / (1 - η / 2) / Real.log (X : ℝ) := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (by dsimp only [K_sh]; positivity)
            (mul_pos (by linarith only [hη1]) hlogX_pos) hlogY_lo
        exact le_trans hY_sum (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
      · have hzero : ∀ q ∈ oddIcc Y, g (2 ^ v * q) = 0 := by
          intro q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
          have hci := (collatzIter_and_stdOddCount_two_pow_mul_le (v := v) (r := k X) (q := q) (by omega)).1
          dsimp only [g]
          rw [hci, ← eUnit_add]
          have harg : logBase 6 ((2 ^ (v - k X) * q : ℕ) : ℝ) =
              -(k X : ℝ) * logBase 6 2 + logBase 6 ((2 ^ v * q : ℕ) : ℝ) := by
            unfold logBase
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul (by positivity) hq_pos.ne', Real.log_mul (by positivity) hq_pos.ne',
              Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : k X ≤ v)]
            simp only [Nat.cast_ofNat]
            ring
          rw [harg, sub_self]
        rw [Finset.sum_eq_zero hzero, norm_zero]
        have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
        have hKsh_nn : 0 ≤ K_sh := by dsimp only [K_sh]; positivity
        positivity
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤
        (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    have hdiff_Icc :
        ‖stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) (m : ℤ) -
          (((1 / (X : ℝ) : ℝ) : ℂ)) *
            ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 6 2) * eUnit (logBase 6 (n : ℝ))‖ ≤
          K_tot / Real.log (X : ℝ) := by
      rw [hw_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      change (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, g n‖ ≤ _
      rw [sum_Icc_twoVal_decomp X V g]
      have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ ≤
          (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), g (2 ^ v * q)‖ := norm_sum_le _ _
          _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
          _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
                (K_sh / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_shells (by
                have h1m : 0 < 1 - η / 2 := by linarith only [hη1]
                have hKsh_nn : 0 ≤ K_sh := by dsimp only [K_sh]; positivity
                positivity)
      have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), g n‖ ≤
          2 * ((X : ℝ) / Real.log (X : ℝ)) := by
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖g n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), (2 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by
                calc ‖g _‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
                  _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          _ = 2 * (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hcard_hi (by norm_num)
      have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
      have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_sh / (1 - η / 2) / Real.log (X : ℝ)) +
          2 * ((X : ℝ) / Real.log (X : ℝ))) = K_tot / Real.log (X : ℝ) := by
        dsimp only [K_tot]; field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      linarith only [hm, hrew]
    rw [Real.dist_eq, sub_zero, ← hphase_norm]
    have htri := abs_norm_sub_norm_le
      (stdEnsembleWeyl (Finset.Icc 1 X) (6 ^ m) (k X) (m : ℤ))
      ((((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (-(k X : ℝ) * logBase 6 2) * eUnit (logBase 6 (n : ℝ)))
    have hltδ : K_tot / Real.log (X : ℝ) < δ :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hδ).mp hLδ; linarith only [this])
    exact lt_of_le_of_lt (le_trans htri hdiff_Icc) hltδ
  have hmain := weyl_logBase_Icc_norm_tendsto (a := 6) (by decide)
  have hcomb := hdiff_zero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => ?_
  ring

end Part2WeylAsymptoticsAndBaseObstructions

/-!
## Part 3: Complete IFF Classification of Base-`B` Ensemble Benford's Law Across All 3 Maps
-/

section Part3CompleteIFFClassification

/-! ### 3.1 Exact Binomial & Golden-Mean Abel-Telescoping Generating Identities -/

/-- Exact Pascal recurrence for negative-binomial Syracuse probabilities `syrSumProb`:
for every `1 ≤ m` and every `s : ℕ`,
`syrSumProb m (s + 1) = (1 / 2) * syrSumProb m s + (1 / 2) * syrSumProb (m - 1) s`. -/
theorem syrSumProb_pascal {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    syrSumProb m (s + 1) = (1 / 2 : ℝ) * syrSumProb m s + (1 / 2 : ℝ) * syrSumProb (m - 1) s := by
  have hm0 : m ≠ 0 := by omega
  unfold syrSumProb
  simp only [hm0, ↓reduceIte]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, ↓reduceIte]
    cases s with
    | zero => norm_num
    | succ s' =>
      have h1 : ¬ s' + 1 + 1 < 1 := by omega
      have h2 : ¬ s' + 1 < 1 := by omega
      have h3 : s' + 1 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, add_zero]
      rw [pow_succ']
  · have hm1_ne : m - 1 ≠ 0 := by omega
    simp only [hm1_ne, ↓reduceIte]
    by_cases hlt1 : s + 1 < m
    · have hlt2 : s < m := by omega
      have hlt3 : s < m - 1 := by omega
      simp [hlt1, hlt2, hlt3]
    · by_cases hlt2 : s < m
      · have hs_eq : s = m - 1 := by omega
        have hlt3 : ¬ s < m - 1 := by omega
        simp only [hlt1, hlt2, hlt3, ↓reduceIte, mul_zero, zero_add]
        have hs1 : s + 1 - 1 = m - 1 := by omega
        have hs2 : s - 1 = m - 1 - 1 := by omega
        rw [hs1, hs2, Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul, one_mul, pow_succ']
      · have hlt3 : ¬ s < m - 1 := by omega
        simp only [hlt1, hlt2, hlt3, ↓reduceIte]
        have hch : Nat.choose (s + 1 - 1) (m - 1) =
            Nat.choose (s - 1) (m - 1) + Nat.choose (s - 1) (m - 1 - 1) := by
          have hs_eq : (s - 1).succ = s + 1 - 1 := by omega
          have hm_eq : (m - 1 - 1).succ = m - 1 := by omega
          have h1 := Nat.choose_succ_succ (s - 1) (m - 1 - 1)
          rw [hs_eq, hm_eq] at h1
          linarith only [h1]
        rw [hch, Nat.cast_add, pow_succ']; ring

/-- **Exact Binomial Abel-Telescoping Identity (`ideal_comp_abel_identity`)**:
for EVERY `D : ℕ` and EVERY `z : ℂ`,
`1 + (z - 1) * ∑_{m=1}^D z^(m-1) * (∑_{s=0}^D syrSumProb m s) = ((1 + z) / 2) ^ D`! -/
theorem ideal_comp_abel_identity (D : ℕ) (z : ℂ) :
    (1 : ℂ) + (z - 1) *
      ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (∑ s ∈ Finset.range (D + 1), (syrSumProb m s : ℂ)) =
      (((1 : ℂ) + z) / 2) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hsplit_Icc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : D + 1 ∉ Finset.Icc 1 D := by simp
    have htop_sum : ∑ s ∈ Finset.range (D + 2), (syrSumProb (D + 1) s : ℂ) =
        (syrSumProb (D + 1) (D + 1) : ℂ) := by
      rw [Finset.sum_range_succ]
      have hz0 : ∑ s ∈ Finset.range (D + 1), (syrSumProb (D + 1) s : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hlt : s < D + 1 := Finset.mem_range.mp hs
        simp [syrSumProb, hlt]
      rw [hz0, zero_add]
    have hslice :
        ∑ m ∈ Finset.Icc 1 (D + 1), z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ) =
          (1 / 2 : ℂ) * (((1 : ℂ) + z) / 2) ^ D := by
      have hbij : ∑ m ∈ Finset.Icc 1 (D + 1), z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ) =
          ∑ j ∈ Finset.range (D + 1), z ^ j * ((Nat.choose D j : ℕ) : ℂ) * (1 / 2 : ℂ) ^ (D + 1) := by
        refine (Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_).symm
        · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro j₁ _ j₂ _ heq; dsimp only at heq; omega
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j hj
          have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hnotlt : ¬ D + 1 < j + 1 := by omega
          simp only [syrSumProb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnotlt,
            Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
      rw [hbij, ← Finset.sum_mul]
      have hbin := add_pow z (1 : ℂ) D
      simp only [one_pow, mul_one] at hbin
      rw [← hbin, add_comm z 1, pow_succ, div_pow, div_pow]
      ring
    rw [hsplit_Icc, Finset.sum_insert hnot_mem, htop_sum]
    have hrange_split :
        ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (∑ s ∈ Finset.range (D + 2), (syrSumProb m s : ℂ)) =
          (∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (∑ s ∈ Finset.range (D + 1), (syrSumProb m s : ℂ))) +
          ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_range_succ, mul_add]
    rw [hrange_split]
    have hrecomb :
        z ^ (D + 1 - 1) * (syrSumProb (D + 1) (D + 1) : ℂ) +
          ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ) =
          ∑ m ∈ Finset.Icc 1 (D + 1), z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ) := by
      rw [hsplit_Icc, Finset.sum_insert hnot_mem]
    have hstep :
        (1 : ℂ) + (z - 1) *
          (z ^ (D + 1 - 1) * (syrSumProb (D + 1) (D + 1) : ℂ) +
            ((∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (∑ s ∈ Finset.range (D + 1), (syrSumProb m s : ℂ))) +
             ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ))) =
        ((1 : ℂ) + (z - 1) *
          ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (∑ s ∈ Finset.range (D + 1), (syrSumProb m s : ℂ))) +
        (z - 1) * (z ^ (D + 1 - 1) * (syrSumProb (D + 1) (D + 1) : ℂ) +
          ∑ m ∈ Finset.Icc 1 D, z ^ (m - 1) * (syrSumProb m (D + 1) : ℂ)) := by ring
    rw [hstep, ih, hrecomb, hslice, pow_succ]
    ring

/-- **Exact Golden-Mean Abel-Telescoping Identity (`ideal_std_abel_identity`)**:
for EVERY `t : ℕ` and EVERY `θ : ℝ`,
`eUnit θ + (eUnit θ - 1) * ∑_{m=1}^t eUnit θ ^ m * (∑_{s < t + 1 - m} syrSumProb m s) = eUnit θ * (stdTransferMat θ ^ t *ᵥ ![1, 1]) 1`! -/
theorem ideal_std_abel_identity (t : ℕ) (θ : ℝ) :
    eUnit θ + (eUnit θ - 1) *
      ∑ m ∈ Finset.Icc 1 t, eUnit θ ^ m * (∑ s ∈ Finset.range (t + 1 - m), (syrSumProb m s : ℂ)) =
      eUnit θ * (stdTransferMat θ ^ t *ᵥ ![1, 1]) 1 := by
  set z : ℂ := eUnit θ
  let G : ℕ → ℂ := fun n =>
    z + (z - 1) * ∑ m ∈ Finset.Icc 1 n, z ^ m * (∑ s ∈ Finset.range (n + 1 - m), (syrSumProb m s : ℂ))
  let D : ℕ → ℂ := fun n =>
    (z - 1) * ∑ m ∈ Finset.Icc 1 n, z ^ m * (syrSumProb m (n - m) : ℂ)
  have hG_diff : ∀ n : ℕ, G (n + 1) - G n = D (n + 1) := by
    intro n
    dsimp only [G, D]
    have hsplit_Icc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have htop0 : ∑ s ∈ Finset.range (n + 1 + 1 - (n + 1)), (syrSumProb (n + 1) s : ℂ) = 0 := by
      have : n + 1 + 1 - (n + 1) = 1 := by omega
      rw [this, Finset.sum_range_one]; simp [syrSumProb]
    have htopD0 : (syrSumProb (n + 1) (n + 1 - (n + 1)) : ℂ) = 0 := by simp [syrSumProb]
    rw [hsplit_Icc, Finset.sum_insert hnot, htop0, mul_zero, zero_add,
      Finset.sum_insert hnot, htopD0, mul_zero, zero_add]
    have hsub_sum :
        (∑ m ∈ Finset.Icc 1 n, z ^ m * (∑ s ∈ Finset.range (n + 1 + 1 - m), (syrSumProb m s : ℂ))) -
        (∑ m ∈ Finset.Icc 1 n, z ^ m * (∑ s ∈ Finset.range (n + 1 - m), (syrSumProb m s : ℂ))) =
        ∑ m ∈ Finset.Icc 1 n, z ^ m * (syrSumProb m (n + 1 - m) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      rw [show n + 1 + 1 - m = (n + 1 - m) + 1 by omega, Finset.sum_range_succ]; ring
    linear_combination (z - 1) * hsub_sum
  have hD_rec : ∀ n : ℕ, 1 ≤ n → D (n + 2) = (1 / 2 : ℂ) * D (n + 1) + (1 / 2 : ℂ) * z * D n := by
    intro n hn
    dsimp only [D]
    have htop0 : (syrSumProb (n + 2) (n + 2 - (n + 2)) : ℂ) = 0 := by simp [syrSumProb]
    have hIcc2 : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc2, Finset.sum_insert (by simp), htop0, mul_zero, zero_add]
    have hpas : ∑ m ∈ Finset.Icc 1 (n + 1), z ^ m * (syrSumProb m (n + 2 - m) : ℂ) =
        (1 / 2 : ℂ) * (∑ m ∈ Finset.Icc 1 (n + 1), z ^ m * (syrSumProb m (n + 1 - m) : ℂ)) +
        (1 / 2 : ℂ) * (∑ m ∈ Finset.Icc 1 (n + 1), z ^ m * (syrSumProb (m - 1) (n + 1 - m) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn1⟩
      have hsub_eq : n + 2 - m = (n + 1 - m) + 1 := by omega
      rw [hsub_eq, syrSumProb_pascal hm1 (n + 1 - m)]
      push_cast; ring
    have hshift : ∑ m ∈ Finset.Icc 1 (n + 1), z ^ m * (syrSumProb (m - 1) (n + 1 - m) : ℂ) =
        z * ∑ j ∈ Finset.Icc 1 n, z ^ j * (syrSumProb j (n - j) : ℂ) := by
      have hIcc1 : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h10 : (syrSumProb (1 - 1) (n + 1 - 1) : ℂ) = 0 := by
        have hn0 : n ≠ 0 := by omega
        simp [syrSumProb, hn0]
      rw [hIcc1, Finset.sum_insert (by simp), h10, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; dsimp only at heq; omega
      · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro m hm
        have hm2 := (Finset.mem_Icc.mp hm).1
        have hpow : z ^ m = z * z ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [hpow, show n + 1 - m = n - (m - 1) by omega]; ring
    rw [hpas, hshift]; ring
  have hG0 : G 0 = z := by simp [G]
  have hG1 : G 1 = z := by simp [G, syrSumProb]
  have hG2 : G 2 = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z ^ 2 := by
    have hI : Finset.Icc 1 2 = {1, 2} := by decide
    dsimp only [G]; rw [hI, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h1 : ∑ s ∈ Finset.range (2 + 1 - 1), (syrSumProb 1 s : ℂ) = (1 / 2 : ℂ) := by
      rw [show 2 + 1 - 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
      simp [syrSumProb]
    have h2 : ∑ s ∈ Finset.range (2 + 1 - 2), (syrSumProb 2 s : ℂ) = 0 := by
      rw [show 2 + 1 - 2 = 1 by omega, Finset.sum_range_one]; simp [syrSumProb]
    rw [h1, h2]; ring
  have hG_rec : ∀ n : ℕ, G (n + 2) = (1 / 2 : ℂ) * G (n + 1) + (1 / 2 : ℂ) * z * G n := by
    intro n
    induction n with
    | zero => rw [hG0, hG1, hG2]; ring
    | succ k ih =>
      cases k with
      | zero =>
        -- Verify `G 3 = (1/2) G 2 + (1/2) z G 1`.
        have hD3 : D 3 = (z - 1) * z * (1 / 4 : ℂ) := by
          dsimp only [D]
          have hI : Finset.Icc 1 3 = {1, 2, 3} := by decide
          rw [hI, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
          simp [syrSumProb]; ring
        have hG3 : G 3 = G 2 + D 3 := by linear_combination hG_diff 2
        rw [hG3, hD3, hG2, hG1]; ring
      | succ k' =>
        have h1 := hG_diff (k' + 3)
        have h2 := hG_diff (k' + 2)
        have h3 := hG_diff (k' + 1)
        have h4 := hD_rec (k' + 2) (by omega)
        linear_combination h1 + h4 - (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * z * h3 + ih
  -- Pair-induction showing `![G (n + 1), G n] = stdTransferMat θ ^ n *ᵥ ![z, z]`.
  have hvec : ∀ n : ℕ,
      G (n + 1) = z * (stdTransferMat θ ^ n *ᵥ ![1, 1]) 0 ∧
      G n = z * (stdTransferMat θ ^ n *ᵥ ![1, 1]) 1 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      exact ⟨hG1, hG0⟩
    | succ n ih =>
      have hpow_mv : stdTransferMat θ ^ (n + 1) *ᵥ ![1, 1] =
          stdTransferMat θ *ᵥ (stdTransferMat θ ^ n *ᵥ ![1, 1]) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hpow_mv]
      constructor
      · rw [hG_rec n, ih.1, ih.2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdTransferMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · rw [ih.1]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdTransferMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  exact (hvec t).2

/-! ### 3.2 Exact `2^k`-Block Standard-Collatz Golden-Mean Identity (Terras Regime `k ≤ (1/2) log_2 X`) -/

/-- Congruence invariance of `stdOddCount`: `stdOddCount r n` depends only on `n % 2^r`. -/
private theorem stdOddCount_congr_mod_pow_two : ∀ (r n m : ℕ),
    n % 2 ^ r = m % 2 ^ r → stdOddCount r n = stdOddCount r m
  | 0, _, _, _ => rfl
  | r + 1, n, m, hmod => by
    have hpar : n % 2 = m % 2 := by
      have h1 : n % 2 = (n % 2 ^ (r + 1)) % 2 := by
        rw [Nat.mod_mod_of_dvd n ⟨2 ^ r, by rw [pow_succ']⟩]
      have h2 : m % 2 = (m % 2 ^ (r + 1)) % 2 := by
        rw [Nat.mod_mod_of_dvd m ⟨2 ^ r, by rw [pow_succ']⟩]
      rw [h1, h2, hmod]
    unfold stdOddCount
    rw [hpar]
    split_ifs with h1
    · have hm1 : n % 2 = 1 := by omega
      have hstep : collatzStep n % 2 ^ r = collatzStep m % 2 ^ r := by
        rw [collatzStep_odd hm1, collatzStep_odd h1]
        have hdvd : 2 ^ r ∣ 2 ^ (r + 1) := ⟨2, by rw [pow_succ]⟩
        have hnm : n % 2 ^ r = m % 2 ^ r := by
          rw [← Nat.mod_mod_of_dvd n hdvd, ← Nat.mod_mod_of_dvd m hdvd, hmod]
        rw [Nat.add_mod, Nat.mul_mod, hnm, ← Nat.mul_mod, ← Nat.add_mod]
      rw [stdOddCount_congr_mod_pow_two r _ _ hstep]
    · have hn0 : n % 2 = 0 := by omega
      have hm0 : m % 2 = 0 := by omega
      have hstep : collatzStep n % 2 ^ r = collatzStep m % 2 ^ r := by
        rw [collatzStep_even hn0, collatzStep_even hm0]
        have hdiv2 : ∀ x : ℕ, (x / 2) % 2 ^ r = (x % (2 * 2 ^ r)) / 2 := fun x => by
          have hdm := (Nat.div_add_mod x (2 * 2 ^ r)).symm
          have hlt : x % (2 * 2 ^ r) < 2 * 2 ^ r := Nat.mod_lt x (by positivity)
          have hq : x / 2 = 2 ^ r * (x / (2 * 2 ^ r)) + (x % (2 * 2 ^ r)) / 2 := by
            conv_lhs => rw [hdm, mul_assoc]
            rw [Nat.mul_add_div (by decide : 0 < 2)]
          rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv2 n, hdiv2 m, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], hmod]
      rw [stdOddCount_congr_mod_pow_two r _ _ hstep]

/-- **Exact `2^k`-Block Standard-Collatz Golden-Mean Matrix Identity (`std_block_charfun_eq`)**:
over every complete `2^k`-block `Ioc (j * 2^k) ((j + 1) * 2^k)`,
`(1 / 2^k) * ∑ n ∈ Ioc (j * 2^k) ((j + 1) * 2^k), eUnit θ ^ stdOddCount k n = (stdTransferMat θ ^ k *ᵥ ![1, 1]) 0`! -/
theorem std_block_charfun_eq (j k : ℕ) (θ : ℝ) :
    (((1 / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Ioc (j * 2 ^ k) ((j + 1) * 2 ^ k), eUnit θ ^ stdOddCount k n =
      (stdTransferMat θ ^ k *ᵥ ![1, 1]) 0 := by
  set z : ℂ := eUnit θ
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbij : ∑ n ∈ Finset.Ioc (j * 2 ^ k) ((j + 1) * 2 ^ k), z ^ stdOddCount k n =
      ∑ r ∈ Finset.range (2 ^ k), z ^ stdOddCount k r := by
    refine Finset.sum_nbij (fun n => n % 2 ^ k) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n h2k_pos)
    · intro n₁ hn₁ n₂ hn₂ hmod
      rcases Finset.mem_Ioc.mp hn₁ with ⟨h1lo, h1hi⟩
      rcases Finset.mem_Ioc.mp hn₂ with ⟨h2lo, h2hi⟩
      have hdm1 := Nat.div_add_mod n₁ (2 ^ k)
      have hdm2 := Nat.div_add_mod n₂ (2 ^ k)
      have hlt1 := Nat.mod_lt n₁ h2k_pos
      have hlt2 := Nat.mod_lt n₂ h2k_pos
      dsimp only at hmod
      by_cases h0 : n₁ % 2 ^ k = 0
      · have h0' : n₂ % 2 ^ k = 0 := by omega
        have hq1 : n₁ / 2 ^ k = j + 1 := by nlinarith only [hdm1, h0, h1lo, h1hi, h2k_pos]
        have hq2 : n₂ / 2 ^ k = j + 1 := by nlinarith only [hdm2, h0', h2lo, h2hi, h2k_pos]
        nlinarith only [hdm1, hdm2, h0, h0', hq1, hq2]
      · have hpos1 : 1 ≤ n₁ % 2 ^ k := by omega
        have hpos2 : 1 ≤ n₂ % 2 ^ k := by omega
        have hq1 : n₁ / 2 ^ k = j := by nlinarith only [hdm1, hpos1, hlt1, h1lo, h1hi, h2k_pos]
        have hq2 : n₂ / 2 ^ k = j := by nlinarith only [hdm2, hpos2, hlt2, h2lo, h2hi, h2k_pos]
        rw [hq1] at hdm1; rw [hq2] at hdm2; omega
    · intro r hr
      have hrlt : r < 2 ^ k := Finset.mem_range.mp hr
      by_cases hr0 : r = 0
      · refine ⟨(j + 1) * 2 ^ k, Finset.mem_Ioc.mpr ⟨by nlinarith only [h2k_pos], le_rfl⟩, ?_⟩
        dsimp only; rw [Nat.mul_mod_left, hr0]
      · refine ⟨j * 2 ^ k + r, Finset.mem_Ioc.mpr ⟨by omega, by nlinarith only [hrlt]⟩, ?_⟩
        dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    · intro n _
      rw [stdOddCount_congr_mod_pow_two k n (n % 2 ^ k) (Nat.mod_mod _ _).symm]
  rw [hbij]
  -- Define even and odd averages `E r = (1/2^r) ∑_{m < 2^r} z^(stdOddCount r (2*m))`,
  -- `O r = (1/2^r) ∑_{m < 2^r} z^(stdOddCount r (2*m + 1))`.
  let A : ℕ → ℂ := fun r => (((1 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ)) * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r m
  let E : ℕ → ℂ := fun r => (((1 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ)) * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * m)
  let O : ℕ → ℂ := fun r => (((1 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ)) * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * m + 1)
  have hA_eq : ∀ r : ℕ, A (r + 1) = (1 / 2 : ℂ) * E (r + 1) + (1 / 2 : ℂ) * O (r + 1) := by
    intro r
    dsimp only [A, E, O]
    have hsplit : ∑ m ∈ Finset.range (2 ^ (r + 1)), z ^ stdOddCount (r + 1) m =
        (∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m)) +
        (∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m + 1)) := by
      have hev := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ (r + 1))) (fun m => m % 2 = 0)
        (fun m => z ^ stdOddCount (r + 1) m)).symm
      rw [hev]
      congr 1
      · refine (Finset.sum_nbij (fun m => 2 * m) ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro m hm
          have hlt : m < 2 ^ r := Finset.mem_range.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_succ']; omega), by omega⟩
        · intro m₁ _ m₂ _ h; dsimp only at h; omega
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hlt, hmod⟩
          have hlt' : m < 2 * 2 ^ r := by rw [← pow_succ']; exact Finset.mem_range.mp hlt
          exact ⟨m / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · refine (Finset.sum_nbij (fun m => 2 * m + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro m hm
          have hlt : m < 2 ^ r := Finset.mem_range.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_succ']; omega), by omega⟩
        · intro m₁ _ m₂ _ h; dsimp only at h; omega
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hlt, hmod⟩
          have hlt' : m < 2 * 2 ^ r := by rw [← pow_succ']; exact Finset.mem_range.mp hlt
          exact ⟨m / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    have hE_half : ∑ m ∈ Finset.range (2 ^ (r + 1)), z ^ stdOddCount (r + 1) (2 * m) =
        2 * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m) := by
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ']; ring, Finset.sum_range_add]
      have hper : ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * (2 ^ r + m)) =
          ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [stdOddCount_congr_mod_pow_two (r + 1) (2 * (2 ^ r + m)) (2 * m) (by
          rw [mul_add, ← pow_succ', Nat.add_mod_left])]
      rw [hper]; ring
    have hO_half : ∑ m ∈ Finset.range (2 ^ (r + 1)), z ^ stdOddCount (r + 1) (2 * m + 1) =
        2 * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m + 1) := by
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ']; ring, Finset.sum_range_add]
      have hper : ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * (2 ^ r + m) + 1) =
          ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount (r + 1) (2 * m + 1) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [stdOddCount_congr_mod_pow_two (r + 1) (2 * (2 ^ r + m) + 1) (2 * m + 1) (by
          rw [mul_add, ← pow_succ', add_assoc, Nat.add_mod_left])]
      rw [hper]; ring
    rw [hsplit, hE_half, hO_half]
    push_cast; ring
  have hE_succ : ∀ r : ℕ, E (r + 1) = A r := by
    intro r
    dsimp only [E, A]
    have hstep : ∀ m : ℕ, stdOddCount (r + 1) (2 * m) = stdOddCount r m := fun m => by
      rw [stdOddCount]
      simp only [show (2 * m) % 2 ≠ 1 by omega, ↓reduceIte, zero_add,
        collatzStep_even (show (2 * m) % 2 = 0 by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp_rw [hstep]
    rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ']; ring, Finset.sum_range_add]
    have hper : ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 ^ r + m) =
        ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r m :=
      Finset.sum_congr rfl fun m _ => by
        rw [stdOddCount_congr_mod_pow_two r (2 ^ r + m) m (Nat.add_mod_left _ _)]
    rw [hper]
    have h2r_ne : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    push_cast
    rw [show (2 : ℂ) ^ r + (2 : ℂ) ^ r = 2 * (2 : ℂ) ^ r by ring]
    field_simp [h2r_ne]; ring
  have hO_succ : ∀ r : ℕ, O (r + 1) = z * E r := by
    intro r
    dsimp only [O, E]
    have hstep : ∀ m : ℕ, stdOddCount (r + 1) (2 * m + 1) = 1 + stdOddCount r (2 * (3 * m + 2)) := fun m => by
      rw [stdOddCount]
      simp only [show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
        collatzStep_odd (show (2 * m + 1) % 2 = 1 by omega)]
      congr 1
      have : 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) := by omega
      rw [this]
    have hpow_step : ∀ m : ℕ, z ^ stdOddCount (r + 1) (2 * m + 1) = z * z ^ stdOddCount r (2 * (3 * m + 2)) :=
      fun m => by rw [hstep m, pow_add, pow_one]
    simp_rw [hpow_step]
    rw [← Finset.mul_sum]
    have hbij3 : ∑ m ∈ Finset.range (2 ^ (r + 1)), z ^ stdOddCount r (2 * (3 * m + 2)) =
        2 * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * m) := by
      have hper : ∑ m ∈ Finset.range (2 ^ (r + 1)), z ^ stdOddCount r (2 * (3 * m + 2)) =
          2 * ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * (3 * m + 2)) := by
        rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ']; ring, Finset.sum_range_add]
        have h1 : ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * (3 * (2 ^ r + m) + 2)) =
            ∑ m ∈ Finset.range (2 ^ r), z ^ stdOddCount r (2 * (3 * m + 2)) :=
          Finset.sum_congr rfl fun m _ =>
            congrArg (z ^ ·) (stdOddCount_congr_mod_pow_two r _ _ (by
              rw [show 2 * (3 * (2 ^ r + m) + 2) = 2 ^ r * 6 + 2 * (3 * m + 2) by ring, Nat.mul_add_mod]))
        rw [h1]; ring
      rw [hper]; congr 1
      have hcop : Nat.Coprime 3 (2 ^ r) := Nat.Coprime.pow_right r (by decide)
      -- `m ↦ (3 * m + 2) % 2^r` is a bijection on `Finset.range (2^r)`.
      refine Finset.sum_nbij (fun m => (3 * m + 2) % 2 ^ r) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos r))
      · intro m₁ hm₁ m₂ hm₂ heq
        have hlt1 : m₁ < 2 ^ r := Finset.mem_range.mp hm₁
        have hlt2 : m₂ < 2 ^ r := Finset.mem_range.mp hm₂
        dsimp only at heq
        have hmod3 : (3 * m₁) % 2 ^ r = (3 * m₂) % 2 ^ r := by
          have h1 : (3 * m₁ + 2 : ZMod (2 ^ r)) = (3 * m₂ + 2 : ZMod (2 ^ r)) := by
            have := congrArg (fun x : ℕ => (x : ZMod (2 ^ r))) heq
            simpa [ZMod.natCast_mod] using this
          have h2 : ((3 * m₁ : ℕ) : ZMod (2 ^ r)) = ((3 * m₂ : ℕ) : ZMod (2 ^ r)) := by
            push_cast at h1 ⊢; linear_combination h1
          exact (ZMod.natCast_eq_natCast_iff' (3 * m₁) (3 * m₂) (2 ^ r)).mp h2
        have hmod_m : m₁ % 2 ^ r = m₂ % 2 ^ r := by
          have h1 : Nat.ModEq (2 ^ r) (3 * m₁) (3 * m₂) := hmod3
          exact Nat.ModEq.cancel_left_of_coprime hcop.symm h1
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_m
      · intro u hu
        have hu_lt : u < 2 ^ r := Finset.mem_range.mp hu
        have hunit : IsUnit (3 : ZMod (2 ^ r)) := (ZMod.isUnit_iff_coprime 3 (2 ^ r)).mpr hcop
        rcases hunit with ⟨u3, hu3⟩
        set mZ : ZMod (2 ^ r) := u3⁻¹ * ((u : ZMod (2 ^ r)) - 2)
        have hm_lt : mZ.val < 2 ^ r :=
          @ZMod.val_lt (2 ^ r) ⟨by positivity⟩ mZ
        refine ⟨mZ.val, Finset.mem_range.mpr hm_lt, ?_⟩
        dsimp only
        have hcast : ((3 * mZ.val + 2 : ℕ) : ZMod (2 ^ r)) = (u : ZMod (2 ^ r)) := by
          push_cast
          rw [@ZMod.natCast_zmod_val (2 ^ r) ⟨by positivity⟩ mZ]
          dsimp only [mZ]
          rw [← hu3, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
        have hmod := (ZMod.natCast_eq_natCast_iff' (3 * mZ.val + 2) u (2 ^ r)).mp hcast
        rwa [Nat.mod_eq_of_lt hu_lt] at hmod
      · intro m _
        have hmod2 : (2 * (3 * m + 2)) % 2 ^ r = (2 * ((3 * m + 2) % 2 ^ r)) % 2 ^ r := by
          rw [Nat.mul_mod 2 (3 * m + 2), Nat.mul_mod 2 ((3 * m + 2) % 2 ^ r), Nat.mod_mod]
        exact congrArg (z ^ ·) (stdOddCount_congr_mod_pow_two r _ _ hmod2)
    rw [hbij3]
    have h2r_ne : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    push_cast
    rw [pow_succ']
    field_simp [h2r_ne]
  have hE0 : E 0 = 1 := by simp [E, stdOddCount]
  have hA0 : A 0 = 1 := by simp [A, stdOddCount]
  have hvec : ∀ r : ℕ,
      A r = (stdTransferMat θ ^ r *ᵥ ![1, 1]) 0 ∧
      E r = (stdTransferMat θ ^ r *ᵥ ![1, 1]) 1 := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hA0, hE0⟩
    | succ r ih =>
      have hpow_mv : stdTransferMat θ ^ (r + 1) *ᵥ ![1, 1] =
          stdTransferMat θ *ᵥ (stdTransferMat θ ^ r *ᵥ ![1, 1]) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hpow_mv]
      constructor
      · rw [hA_eq r, hE_succ r, hO_succ r, ih.1, ih.2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdTransferMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · rw [hE_succ r, ih.1]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdTransferMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  exact (hvec k).1

private theorem stdOddCount_le_self : ∀ (k n : ℕ), stdOddCount k n ≤ k
  | 0, _ => by simp [stdOddCount]
  | k + 1, n => by
    rw [stdOddCount]; split_ifs
    · have := stdOddCount_le_self k (collatzStep n); omega
    · have := stdOddCount_le_self k (collatzStep n); omega

/-- Exact affine upper bound `log(C^k n) - (log n + stdOddCount k n * log 6 - k * log 2) ∈ [0, 2^k / n]`
for ALL `n ≥ 1` and `k : ℕ` (used in the small-`k` Terras regime `k ≤ (1/2) log_2 X`). -/
private theorem log_collatzIter_approx_small {k n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (collatzIter k n : ℝ) -
      (Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2) ∧
    Real.log (collatzIter k n : ℝ) -
      (Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2) ≤
      (2 ^ k : ℝ) / (n : ℝ) := by
  -- Track `2^(k - stdOddCount k n) * collatzIter k n = 3^(stdOddCount k n) * n + C` with `C < 2^k * 3^(stdOddCount k n)`.
  have haff : ∀ m x : ℕ, 1 ≤ x →
      ∃ C : ℕ, 2 ^ (m - stdOddCount m x) * collatzIter m x = 3 ^ (stdOddCount m x) * x + C ∧
        C < 2 ^ m * 3 ^ (stdOddCount m x) ∧ 1 ≤ collatzIter m x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      refine ⟨0, by simp [collatzIter_zero, stdOddCount], by positivity, by simpa [collatzIter_zero] using hx⟩
    | succ m ih =>
      intro x hx
      have hstep_pos : 1 ≤ collatzStep x := by
        by_cases hpar : x % 2 = 1
        · rw [collatzStep_odd hpar]; omega
        · rw [collatzStep_even (by omega)]; omega
      obtain ⟨C', hC'_eq, hC'_lt, hpos'⟩ := ih (collatzStep x) hstep_pos
      have hstd_le : stdOddCount m (collatzStep x) ≤ m := stdOddCount_le_self m (collatzStep x)
      by_cases hpar : x % 2 = 1
      · have hstd : stdOddCount (m + 1) x = 1 + stdOddCount m (collatzStep x) := by
          rw [stdOddCount]; simp [hpar]
        have hsub_eq : m + 1 - stdOddCount (m + 1) x = m - stdOddCount m (collatzStep x) := by omega
        refine ⟨3 ^ stdOddCount m (collatzStep x) + C', ?_, ?_, ?_⟩
        · have hstep_eq : collatzStep x = 3 * x + 1 := collatzStep_odd hpar
          rw [collatzIter_succ, hsub_eq, hC'_eq, hstd, pow_add, pow_one]
          calc 3 ^ stdOddCount m (collatzStep x) * collatzStep x + C'
              = 3 ^ stdOddCount m (collatzStep x) * (3 * x + 1) + C' := by rw [hstep_eq]
            _ = 3 * 3 ^ stdOddCount m (collatzStep x) * x + (3 ^ stdOddCount m (collatzStep x) + C') := by ring
        · rw [hstd, pow_succ, pow_add, pow_one]
          have h1 : 3 ^ stdOddCount m (collatzStep x) ≤ 2 ^ m * 3 ^ stdOddCount m (collatzStep x) :=
            Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
          nlinarith only [hC'_lt, h1]
        · rwa [collatzIter_succ]
      · have hev : x % 2 = 0 := by omega
        have hstd : stdOddCount (m + 1) x = stdOddCount m (collatzStep x) := by
          rw [stdOddCount]; simp [hpar]
        have hsub_eq : m + 1 - stdOddCount (m + 1) x = (m - stdOddCount m (collatzStep x)) + 1 := by omega
        refine ⟨2 * C', ?_, ?_, ?_⟩
        · have hstep_eq : collatzStep x = x / 2 := collatzStep_even hev
          have hx2 : 2 * (x / 2) = x := by omega
          rw [collatzIter_succ, hsub_eq, hstd, pow_succ]
          calc 2 ^ (m - stdOddCount m (collatzStep x)) * 2 * collatzIter m (collatzStep x)
              = 2 * (2 ^ (m - stdOddCount m (collatzStep x)) * collatzIter m (collatzStep x)) := by ring
            _ = 2 * (3 ^ stdOddCount m (collatzStep x) * collatzStep x + C') := by rw [hC'_eq]
            _ = 3 ^ stdOddCount m (collatzStep x) * (2 * (x / 2)) + 2 * C' := by rw [hstep_eq]; ring
            _ = 3 ^ stdOddCount m (collatzStep x) * x + 2 * C' := by rw [hx2]
        · rw [hstd, pow_succ]; nlinarith only [hC'_lt]
        · rwa [collatzIter_succ]
  obtain ⟨C, hC_eq, hC_lt, hci_pos⟩ := haff k n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hci_posR : (0 : ℝ) < (collatzIter k n : ℝ) := Nat.cast_pos.mpr (by omega)
  set o : ℕ := stdOddCount k n
  have ho_le : o ≤ k := stdOddCount_le_self k n
  have hC_eqR : ((2 ^ (k - o) : ℕ) : ℝ) * (collatzIter k n : ℝ) =
      ((3 ^ o : ℕ) : ℝ) * (n : ℝ) + (C : ℝ) := by exact_mod_cast hC_eq
  set u : ℝ := (C : ℝ) / (((3 ^ o : ℕ) : ℝ) * (n : ℝ))
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hu_le : u ≤ (2 ^ k : ℝ) / (n : ℝ) := by
    have hltR : (C : ℝ) ≤ (2 ^ k : ℝ) * (3 ^ o : ℝ) := by
      have h1 : (C : ℝ) ≤ ((2 ^ k * 3 ^ o : ℕ) : ℝ) := by exact_mod_cast hC_lt.le
      push_cast at h1; exact h1
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) hn_pos]; push_cast; nlinarith only [hltR, hn_pos]
  have hratio : (((2 ^ (k - o) : ℕ) : ℝ) * (collatzIter k n : ℝ)) / (((3 ^ o : ℕ) : ℝ) * (n : ℝ)) = 1 + u := by
    rw [hC_eqR, add_div, div_self (by positivity)]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_eq : Real.log (1 + u) =
      Real.log (collatzIter k n : ℝ) - (Real.log (n : ℝ) + (o : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2) := by
    rw [← hratio, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hci_posR.ne', Real.log_mul (by positivity) hn_pos.ne',
      Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_sub ho_le, hlog6]
    push_cast; ring
  rw [← hlog_eq]
  refine ⟨Real.log_nonneg (by linarith only [hu_nn]), ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (by linarith only [hu_nn] : 0 < 1 + u)
  linarith only [h1, hu_le]

/-- Quantitative Standard-Collatz Weyl bound in the Terras regime `k ≤ ⌊(1 / 2) * logBase 2 X⌋₊`:
`‖stdEnsembleWeyl (Icc 1 X) B k h‖ ≤ matInfNorm (stdTransferMat (h * logBase B 6) ^ 3) ^ (k / 3) + C * (|h| + 1) / log X`. -/
private theorem std_ensemble_weyl_Icc_small {B : ℕ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X k : ℕ}, 2 ≤ X → k ≤ ⌊(1 / 2 : ℝ) * logBase 2 (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖stdEnsembleWeyl (Finset.Icc 1 X) B k h‖ ≤
            (matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3)) ^ (k / 3) +
              C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_h, hKh_pos, hdec⟩ := exp_neg_mul_le_rpow_neg_jb 2 (c := 1 / 2) (by norm_num)
  set C : ℝ := max 4 (16 + 4 * K_h + 8 * Real.pi / Real.log (B : ℝ) * K_h + 4 * Real.pi / Real.log (B : ℝ))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {X k} hX2 hk h hh => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have habs_h1 : (1 : ℝ) ≤ (|h| : ℝ) := by exact_mod_cast Int.one_le_abs hh
  by_cases hL : 4 ≤ Real.log (X : ℝ)
  · set θ : ℝ := (h : ℝ) * logBase B 6
    set ρ3 : ℝ := matInfNorm (stdTransferMat θ ^ 3)
    have h2k_div : ((2 ^ k : ℕ) : ℝ) / (X : ℝ) ≤ K_h / (Real.log (X : ℝ)) ^ 2 := by
      have hkR : (k : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by
        have hfl := Nat.floor_le (by
          unfold logBase; exact mul_nonneg (by norm_num) (div_nonneg hlogX_pos.le (Real.log_pos (by norm_num)).le) :
          0 ≤ (1 / 2 : ℝ) * logBase 2 (X : ℝ))
        have h1 : (k : ℝ) ≤ (⌊(1 / 2 : ℝ) * logBase 2 (X : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hk
        unfold logBase at h1 hfl; rw [Nat.cast_ofNat] at h1 hfl
        exact le_trans h1 hfl
      have hklog2 : (k : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hkR hlog2.le
        rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2.ne'] at this
      have h2k_eq : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
      have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
      have h1 : ((2 ^ k : ℕ) : ℝ) / (X : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (X : ℝ)) := by
        conv_lhs => rw [h2k_eq, hX_eq, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith only [hklog2])
      have h2 := hdec (Real.log (X : ℝ)) hlogX_pos
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
      exact le_trans h1 h2
    -- Partition `Icc 1 X` into prefix `Icc 1 (j₀ * 2^k)`, blocks `Ioc (j * 2^k) ((j+1) * 2^k)`, and tail `Ioc (K * 2^k) X`.
    set M : ℕ := 2 ^ k
    have hM_pos : 0 < M := Nat.two_pow_pos k
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    set K_bl : ℕ := X / M
    set j₀ : ℕ := min K_bl (⌊(X : ℝ) / (Real.log (X : ℝ) * (M : ℝ))⌋₊ + 1)
    have hj₀_le : j₀ ≤ K_bl := min_le_left _ _
    have hKM_le : K_bl * M ≤ X := Nat.div_mul_le_self X M
    have hpart : ∀ f : ℕ → ℂ, ∑ n ∈ Finset.Icc 1 X, f n =
        (∑ n ∈ Finset.Icc 1 (j₀ * M), f n) +
        (∑ j ∈ Finset.Ico j₀ K_bl, ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), f n) +
        (∑ n ∈ Finset.Ioc (K_bl * M) X, f n) := by
      intro f
      have hU : Finset.Icc 1 X = Finset.Icc 1 (j₀ * M) ∪ Finset.Ioc (j₀ * M) (K_bl * M) ∪ Finset.Ioc (K_bl * M) X := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have := Nat.mul_le_mul_right M hj₀_le; omega
      have hd1 : Disjoint (Finset.Icc 1 (j₀ * M)) (Finset.Ioc (j₀ * M) (K_bl * M)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Icc 1 (j₀ * M) ∪ Finset.Ioc (j₀ * M) (K_bl * M)) (Finset.Ioc (K_bl * M) X) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        have := Nat.mul_le_mul_right M hj₀_le; omega
      rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
      congr 1; congr 1
      have hmid : Finset.Ioc (j₀ * M) (K_bl * M) =
          (Finset.Ico j₀ K_bl).biUnion (fun j => Finset.Ioc (j * M) ((j + 1) * M)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Ico]
        constructor
        · rintro ⟨hlo, hhi⟩
          refine ⟨(n - 1) / M, ⟨(Nat.le_div_iff_mul_le hM_pos).mpr (by omega),
            (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)⟩, ?_, ?_⟩
          · have hdm := Nat.div_add_mod (n - 1) M; have hlt := Nat.mod_lt (n - 1) hM_pos
            have hcm : M * ((n - 1) / M) = (n - 1) / M * M := mul_comm _ _; omega
          · have hdm := Nat.div_add_mod (n - 1) M; have hlt := Nat.mod_lt (n - 1) hM_pos
            have hcm : M * ((n - 1) / M) = (n - 1) / M * M := mul_comm _ _
            have hsub : n - 1 + 1 = n := by omega
            nlinarith only [hdm, hlt, hcm, hsub]
        · rintro ⟨j, ⟨hj1, hj2⟩, hn1, hn2⟩
          exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right M hj1) hn1,
            le_trans hn2 (Nat.mul_le_mul_right M (by omega))⟩
      rw [hmid, Finset.sum_biUnion]
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
      rcases Finset.mem_Ioc.mp h1 with ⟨h1l, h1r⟩; rcases Finset.mem_Ioc.mp h2 with ⟨h2l, h2r⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right M (show j₁ + 1 ≤ j₂ by omega); omega
      · have := Nat.mul_le_mul_right M (show j₂ + 1 ≤ j₁ by omega); omega
    -- Bound each block `j ∈ Ico j₀ K_bl`.
    have hblock : ∀ j ∈ Finset.Ico j₀ K_bl,
        ‖∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ))‖ ≤
          (M : ℝ) * (ρ3 ^ (k / 3) +
            (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) := by
      intro j hj
      have hj_ge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_pos : 1 ≤ j := by
        have hlt : j < K_bl := (Finset.mem_Ico.mp hj).2
        have : j₀ = ⌊(X : ℝ) / (Real.log (X : ℝ) * (M : ℝ))⌋₊ + 1 := by
          dsimp only [j₀]; exact min_eq_right (by omega)
        omega
      have hjM_ge : (X : ℝ) / Real.log (X : ℝ) ≤ ((j * M : ℕ) : ℝ) := by
        have hlt : j < K_bl := (Finset.mem_Ico.mp hj).2
        have hj0_eq : j₀ = ⌊(X : ℝ) / (Real.log (X : ℝ) * (M : ℝ))⌋₊ + 1 :=
          min_eq_right (by omega)
        have h1 : (X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)) ≤ (j : ℝ) := by
          have := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)))
          have h2 : (j₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge
          rw [hj0_eq, Nat.cast_add, Nat.cast_one] at h2; linarith only [this, h2]
        have h2 := mul_le_mul_of_nonneg_right h1 hM_posR.le
        rw [Nat.cast_mul]; have hrew : (X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)) * (M : ℝ) = (X : ℝ) / Real.log (X : ℝ) := by
          field_simp [hM_posR.ne', hlogX_pos.ne']
        linarith only [h2, hrew]
      set basePhase : ℂ := eUnit ((h : ℝ) * logBase B ((j * M : ℕ) : ℝ) - (h : ℝ) * (k : ℝ) * logBase B 2)
      have hbl_main : ‖∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), basePhase * eUnit θ ^ stdOddCount k n‖ ≤
          (M : ℝ) * ρ3 ^ (k / 3) := by
        rw [← Finset.mul_sum, norm_mul, eUnit_norm, one_mul]
        have hbl := std_block_charfun_eq j k θ
        have hsum_eq : ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), eUnit θ ^ stdOddCount k n =
            ((M : ℝ) : ℂ) * (stdTransferMat θ ^ k *ᵥ ![1, 1]) 0 := by
          have hMneC : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_posR.ne'
          dsimp only [M] at hbl ⊢
          calc _ = ((2 ^ k : ℕ) : ℂ) * ((((1 / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)) *
                ∑ n ∈ Finset.Ioc (j * 2 ^ k) ((j + 1) * 2 ^ k), eUnit θ ^ stdOddCount k n) := by
                push_cast; field_simp [hMneC]
            _ = _ := by rw [hbl]; push_cast; rfl
        rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_posR.le]
        have hmv := matInfNorm_mulVec_le (stdTransferMat θ ^ k) ![1, 1] 0
        have h11 : max ‖(![1, 1] : Fin 2 → ℂ) 0‖ ‖(![1, 1] : Fin 2 → ℂ) 1‖ = 1 := by simp
        rw [h11, mul_one] at hmv
        exact mul_le_mul_of_nonneg_left (le_trans hmv (matInfNorm_stdTransferMat_pow_le θ k)) hM_posR.le
      have hbl_err : ∀ n ∈ Finset.Ioc (j * M) ((j + 1) * M),
          ‖eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ)) - basePhase * eUnit θ ^ stdOddCount k n‖ ≤
            (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ)) := by
        intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨hn_lo, hn_hi⟩
        have hn1 : 1 ≤ n := by have : 1 ≤ j * M := Nat.mul_pos hj_pos hM_pos; omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_e : basePhase * eUnit θ ^ stdOddCount k n =
            eUnit ((h : ℝ) * (logBase B ((j * M : ℕ) : ℝ) + (stdOddCount k n : ℝ) * logBase B 6 -
              (k : ℝ) * logBase B 2)) := by
          dsimp only [basePhase, θ]
          have hepow : ∀ r : ℕ, eUnit ((h : ℝ) * logBase B 6) ^ r = eUnit ((r : ℝ) * ((h : ℝ) * logBase B 6)) := by
            intro r; induction r with
            | zero => simp [eUnit_zero]
            | succ r ihr => rw [pow_succ, ihr, ← eUnit_add]; congr 1; push_cast; ring
          rw [hepow, ← eUnit_add]; congr 1; ring
        rw [hpow_e]
        have hlog_ci := log_collatzIter_approx_small (k := k) hn1
        have hlog_n : 0 ≤ Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ) ∧
            Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ) ≤ (M : ℝ) / ((j * M : ℕ) : ℝ) := by
          have hjM_pos : (0 : ℝ) < ((j * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hj_pos hM_pos)
          have h1 : Real.log ((j * M : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log hjM_pos (by exact_mod_cast hn_lo.le)
          have h2 : Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ) = Real.log ((n : ℝ) / ((j * M : ℕ) : ℝ)) :=
            (Real.log_div hn_pos.ne' hjM_pos.ne').symm
          have h3 := Real.log_le_sub_one_of_pos (div_pos hn_pos hjM_pos)
          have h4 : (n : ℝ) / ((j * M : ℕ) : ℝ) - 1 ≤ (M : ℝ) / ((j * M : ℕ) : ℝ) := by
            rw [sub_le_iff_le_add,
              show (1 : ℝ) = ((j * M : ℕ) : ℝ) / ((j * M : ℕ) : ℝ) from (div_self hjM_pos.ne').symm,
              ← add_div, div_le_div_iff_of_pos_right hjM_pos]
            have : (n : ℝ) ≤ (((j + 1) * M : ℕ) : ℝ) := by exact_mod_cast hn_hi
            push_cast at this ⊢; linarith only [this]
          exact ⟨by linarith only [h1], by linarith only [h2, h3, h4]⟩
        have hMn_le : (M : ℝ) / (n : ℝ) ≤ K_h / Real.log (X : ℝ) := by
          have h1 : (M : ℝ) / (n : ℝ) ≤ (M : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left hM_posR.le (div_pos hX_pos hlogX_pos)
              (le_trans hjM_ge (by exact_mod_cast hn_lo.le))
          have h2 : (M : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) = Real.log (X : ℝ) * (((2 ^ k : ℕ) : ℝ) / (X : ℝ)) := by
            dsimp only [M]; field_simp [hX_pos.ne', hlogX_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left h2k_div hlogX_pos.le
          have h4 : Real.log (X : ℝ) * (K_h / (Real.log (X : ℝ)) ^ 2) = K_h / Real.log (X : ℝ) := by
            field_simp [hlogX_pos.ne']
          linarith only [h1, h2, h3, h4]
        have hMjM_le : (M : ℝ) / ((j * M : ℕ) : ℝ) ≤ K_h / Real.log (X : ℝ) := by
          have h1 : (M : ℝ) / ((j * M : ℕ) : ℝ) ≤ (M : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left hM_posR.le (div_pos hX_pos hlogX_pos) hjM_ge
          have h2 : (M : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) = Real.log (X : ℝ) * (((2 ^ k : ℕ) : ℝ) / (X : ℝ)) := by
            dsimp only [M]; field_simp [hX_pos.ne', hlogX_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left h2k_div hlogX_pos.le
          have h4 : Real.log (X : ℝ) * (K_h / (Real.log (X : ℝ)) ^ 2) = K_h / Real.log (X : ℝ) := by
            field_simp [hlogX_pos.ne']
          linarith only [h1, h2, h3, h4]
        have hdiff_eq : (h : ℝ) * logBase B (collatzIter k n : ℝ) -
            (h : ℝ) * (logBase B ((j * M : ℕ) : ℝ) + (stdOddCount k n : ℝ) * logBase B 6 - (k : ℝ) * logBase B 2) =
            (h : ℝ) * ((Real.log (collatzIter k n : ℝ) -
                (Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2)) +
              (Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ))) / Real.log (B : ℝ) := by
          unfold logBase; field_simp [hlogB.ne']; ring
        calc ‖eUnit _ - eUnit _‖
            ≤ 2 * Real.pi * |(h : ℝ) * logBase B (collatzIter k n : ℝ) -
                (h : ℝ) * (logBase B ((j * M : ℕ) : ℝ) + (stdOddCount k n : ℝ) * logBase B 6 -
                  (k : ℝ) * logBase B 2)| := norm_eUnit_sub_eUnit_le _ _
          _ = 2 * Real.pi / Real.log (B : ℝ) * (|h| : ℝ) *
                ((Real.log (collatzIter k n : ℝ) -
                    (Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2)) +
                  (Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ))) := by
                have hsum_nn : 0 ≤ (Real.log (collatzIter k n : ℝ) -
                    (Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2)) +
                    (Real.log (n : ℝ) - Real.log ((j * M : ℕ) : ℝ)) := by
                  linarith only [hlog_ci.1, hlog_n.1]
                rw [hdiff_eq, abs_div, abs_of_pos hlogB, abs_mul, abs_of_nonneg hsum_nn]
                ring
          _ ≤ 2 * Real.pi / Real.log (B : ℝ) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have h2kM : (2 ^ k : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
                rw [h2kM] at hlog_ci
                have h2K : K_h / Real.log (X : ℝ) + K_h / Real.log (X : ℝ) = 2 * K_h / Real.log (X : ℝ) := by ring
                linarith only [hlog_ci.2, hlog_n.2, hMn_le, hMjM_le, h2K]
      have htri := norm_add_le
        (∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M),
          (eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ)) - basePhase * eUnit θ ^ stdOddCount k n))
        (∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), basePhase * eUnit θ ^ stdOddCount k n)
      rw [← Finset.sum_add_distrib] at htri
      have hsimpl : ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M),
          ((eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ)) - basePhase * eUnit θ ^ stdOddCount k n) +
            basePhase * eUnit θ ^ stdOddCount k n) =
          ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => sub_add_cancel _ _
      rw [hsimpl] at htri
      have herr_sum : ‖∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M),
            (eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ)) - basePhase * eUnit θ ^ stdOddCount k n)‖ ≤
          (M : ℝ) * ((2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) := by
        calc _ ≤ ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), _ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc (j * M) ((j + 1) * M), _ := Finset.sum_le_sum hbl_err
          _ = ((Finset.Ioc (j * M) ((j + 1) * M)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (M : ℝ) * _ := by rw [Nat.card_Ioc, show (j + 1) * M - j * M = M by rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
      linarith only [htri, hbl_main, herr_sum]
    -- Combine prefix + complete blocks + tail!
    unfold stdEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hpart]
    have hpre : ‖∑ n ∈ Finset.Icc 1 (j₀ * M), eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ))‖ ≤
        (X : ℝ) / Real.log (X : ℝ) + (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Icc 1 (j₀ * M), ‖eUnit _‖ := norm_sum_le _ _
        _ = ((j₀ * M : ℕ) : ℝ) := by simp [eUnit_norm, Nat.card_Icc]
        _ ≤ (X : ℝ) / Real.log (X : ℝ) + (M : ℝ) := by
            have hj₀_bound : (j₀ : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)) + 1 := by
              have h1 : (j₀ : ℝ) ≤ ((⌊(X : ℝ) / (Real.log (X : ℝ) * (M : ℝ))⌋₊ + 1 : ℕ) : ℝ) :=
                Nat.cast_le.mpr (min_le_right _ _)
              push_cast at h1
              linarith only [h1, Nat.floor_le (by positivity : 0 ≤ (X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)))]
            rw [Nat.cast_mul]
            have h2 := mul_le_mul_of_nonneg_right hj₀_bound hM_posR.le
            have hrew : ((X : ℝ) / (Real.log (X : ℝ) * (M : ℝ)) + 1) * (M : ℝ) =
                (X : ℝ) / Real.log (X : ℝ) + (M : ℝ) := by
              field_simp [hM_posR.ne', hlogX_pos.ne']
            linarith only [h2, hrew]
    have htail : ‖∑ n ∈ Finset.Ioc (K_bl * M) X, eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ))‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc (K_bl * M) X, ‖eUnit _‖ := norm_sum_le _ _
        _ = ((X - K_bl * M : ℕ) : ℝ) := by simp [eUnit_norm, Nat.card_Ioc]
        _ ≤ (M : ℝ) := by
            have h1 : X - K_bl * M < M := by
              have hdm : K_bl * M + X % M = X := by dsimp only [K_bl]; rw [mul_comm]; exact Nat.div_add_mod X M
              have hlt := Nat.mod_lt X hM_pos
              omega
            exact_mod_cast h1.le
    have hmid : ‖∑ j ∈ Finset.Ico j₀ K_bl, ∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M),
          eUnit ((h : ℝ) * logBase B (collatzIter k n : ℝ))‖ ≤
        (X : ℝ) * (ρ3 ^ (k / 3) + (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) := by
      have hcard_le : ((K_bl - j₀ : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) := by
        have h1 : (K_bl - j₀) * M ≤ X := le_trans (Nat.mul_le_mul_right M (Nat.sub_le _ _)) hKM_le
        exact_mod_cast h1
      calc _ ≤ ∑ j ∈ Finset.Ico j₀ K_bl, ‖∑ n ∈ Finset.Ioc (j * M) ((j + 1) * M), _‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Ico j₀ K_bl, ((M : ℝ) * (ρ3 ^ (k / 3) +
              (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ)))) :=
            Finset.sum_le_sum hblock
        _ = ((K_bl - j₀ : ℕ) : ℝ) * (M : ℝ) * (ρ3 ^ (k / 3) +
              (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        _ ≤ (X : ℝ) * (ρ3 ^ (k / 3) + (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by
              have hρ_nn : 0 ≤ ρ3 := matInfNorm_nonneg _
              positivity)
    have hM_divX : (M : ℝ) / (X : ℝ) ≤ K_h / Real.log (X : ℝ) := by
      have h1 : K_h / (Real.log (X : ℝ)) ^ 2 ≤ K_h / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_left hKh_pos.le hlogX_pos (by nlinarith only [hL])
      exact le_trans h2k_div h1
    have htot := le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add hpre hmid)) htail)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * (((X : ℝ) / Real.log (X : ℝ) + (M : ℝ)) +
        (X : ℝ) * (ρ3 ^ (k / 3) + (2 * Real.pi / Real.log (B : ℝ)) * (|h| : ℝ) * (2 * K_h / Real.log (X : ℝ))) +
        (M : ℝ)) =
        ρ3 ^ (k / 3) + (1 / Real.log (X : ℝ) + 2 * ((M : ℝ) / (X : ℝ)) +
          4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hX_pos.ne', hlogX_pos.ne']; ring
    have hC_ge : 1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h ≤ C := by
      have h1 : 16 + 4 * K_h + 8 * Real.pi / Real.log (B : ℝ) * K_h + 4 * Real.pi / Real.log (B : ℝ) ≤ C :=
        le_max_right _ _
      have h2 : 0 ≤ 4 * Real.pi / Real.log (B : ℝ) := by positivity
      have h3 : 0 ≤ 4 * Real.pi / Real.log (B : ℝ) * K_h := by positivity
      have h84 : 8 * Real.pi / Real.log (B : ℝ) * K_h = 2 * (4 * Real.pi / Real.log (B : ℝ) * K_h) := by ring
      linarith only [h1, hKh_pos, h2, h3, h84]
    have hErr : 1 / Real.log (X : ℝ) + 2 * ((M : ℝ) / (X : ℝ)) +
        4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ) / Real.log (X : ℝ) ≤
        C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      have h1 : 1 / Real.log (X : ℝ) + 2 * (K_h / Real.log (X : ℝ)) +
          4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ) / Real.log (X : ℝ) ≤
          (1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
        have hnum : 1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ) ≤
            (1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h) * ((|h| : ℝ) + 1) := by
          have : 0 ≤ 4 * Real.pi / Real.log (B : ℝ) * K_h := by positivity
          nlinarith only [habs_h1, hKh_pos, this]
        have hlhs_eq : 1 / Real.log (X : ℝ) + 2 * (K_h / Real.log (X : ℝ)) +
            4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ) / Real.log (X : ℝ) =
            (1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h * (|h| : ℝ)) / Real.log (X : ℝ) := by ring
        rw [hlhs_eq]
        exact div_le_div_of_nonneg_right hnum hlogX_pos.le
      have h2 : (1 + 2 * K_h + 4 * Real.pi / Real.log (B : ℝ) * K_h) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) ≤
          C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (show 0 ≤ (|h| : ℝ) + 1 by positivity)) hlogX_pos.le
      linarith only [hM_divX, h1, h2]
    linarith only [hm, hrew, hErr]
  · have hlt : Real.log (X : ℝ) < 4 := not_le.mp hL
    have htriv : ‖stdEnsembleWeyl (Finset.Icc 1 X) B k h‖ ≤ 1 := by
      unfold stdEnsembleWeyl
      rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, ‖eUnit _‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 1 := by simp [eUnit_norm, Nat.card_Icc, hX_pos.ne']
    have h1_le : (1 : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      rw [one_le_div hlogX_pos]
      have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
      nlinarith only [hlt, hC4, habs_h1]
    have hρ_nn : 0 ≤ matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3) ^ (k / 3) :=
      pow_nonneg (matInfNorm_nonneg _) _
    linarith only [htriv, h1_le, hρ_nn]

/-! ### 3.3 Universal Thin Multiplicative-Shell Lifting Engine on `oddIcc` -/

/-- **Universal Thin Multiplicative-Shell Lifting Engine**:
if `‖∑_{q ∈ oddIcc Y} eUnit (φ q)‖ ≤ |oddIcc Y| * K_φ / (log Y)^4` uniformly for `Y ≤ X` with
`log Y ≥ (1 - η / 2) * log X`, then twisting by ANY logarithmic phase `α * log q` satisfies
`‖∑_{q ∈ oddIcc X} eUnit (α * log q + φ q)‖ ≤ |oddIcc X| * (16 + 32π |α| + 8 K_φ / (1 - η/2)^4) / log X`! -/
private theorem oddIcc_linear_phase_weyl_bound
    {X : ℕ} {α : ℝ} {φ : ℕ → ℝ} {η K_φ : ℝ}
    (hL400 : 400 ≤ Real.log (X : ℝ)) (hη0 : 0 < η) (hη1 : η < 1)
    (hLη : (16 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ)) (hKφ : 0 ≤ K_φ)
    (hodd_bound : ∀ Y : ℕ, 2 ≤ Y → Y ≤ X → (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) →
      ‖∑ q ∈ oddIcc Y, eUnit (φ q)‖ ≤ ((oddIcc Y).card : ℝ) * (K_φ / (Real.log (Y : ℝ)) ^ (4 : ℕ))) :
    ‖∑ q ∈ oddIcc X, eUnit (α * Real.log (q : ℝ) + φ q)‖ ≤
      ((oddIcc X).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_φ / (1 - η / 2) ^ (4 : ℕ)) / Real.log (X : ℝ)) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hL400]
  have hX_ge2 : 2 ≤ X := by
    by_contra hlt
    have hX1 : (X : ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
    have hlog0 : Real.log (X : ℝ) ≤ 0 := by
      rcases eq_or_ne X 0 with rfl | hne
      · simp
      · exact Real.log_nonpos (Nat.cast_nonneg X) hX1
    linarith only [hL400, hlog0]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mη : 0 < 1 - η / 2 := by linarith only [hη1]
  set M_cut : ℕ := ⌊Real.log (X : ℝ)⌋₊
  have hM_ge400 : 400 ≤ M_cut := Nat.le_floor (by push_cast; linarith only [hL400])
  have hM_le_log : (M_cut : ℝ) ≤ Real.log (X : ℝ) := Nat.floor_le hlogX_pos.le
  have hM_ge_half : Real.log (X : ℝ) / 2 ≤ (M_cut : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (X : ℝ)); linarith only [this, hL400]
  set X₀ : ℕ := X / M_cut
  set J : ℕ := ⌈(Real.log (X : ℝ)) ^ 2⌉₊
  have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hL400]
    have hle := Nat.le_ceil ((Real.log (X : ℝ)) ^ 2)
    dsimp only [J] at h0
    rw [h0, Nat.cast_zero] at hle; linarith only [this, hle])
  have hJ_le : (J : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ 2)
    nlinarith only [this, hL400]
  let Y : ℕ → ℕ := fun j => X₀ + ((X - X₀) * j) / J
  have hY0 : Y 0 = X₀ := by simp [Y]
  have hYJ : Y J = X := by
    dsimp only [Y]; rw [Nat.mul_div_cancel _ (by omega : 0 < J)]
    have := Nat.div_le_self X M_cut; omega
  have hY_mono : ∀ j₁ j₂, j₁ ≤ j₂ → Y j₁ ≤ Y j₂ := fun j₁ j₂ hle =>
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)) X₀
  have hX_ge_4log : 4 * Real.log (X : ℝ) ≤ (X : ℝ) := by
    have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
    rw [Real.exp_log hX_pos] at hsq
    simp [Finset.sum_range_succ, Nat.factorial] at hsq
    nlinarith only [hsq, hL400]
  have hX₀_ge : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X₀ : ℝ) := by
    have h1 : (X : ℝ) / (M_cut : ℝ) - 1 ≤ (X₀ : ℝ) := by
      have hnat : X < M_cut * (X₀ + 1) := by
        dsimp only [X₀]; have := Nat.div_add_mod X M_cut; have := Nat.mod_lt X (by omega : 0 < M_cut); nlinarith
      have hR : (X : ℝ) < (M_cut : ℝ) * ((X₀ : ℝ) + 1) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
    have h2 : (X : ℝ) / Real.log (X : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) hM_le_log
    have h3 : (4 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := (le_div_iff₀ hlogX_pos).mpr hX_ge_4log
    have h4 : (X : ℝ) / (2 * Real.log (X : ℝ)) = ((X : ℝ) / Real.log (X : ℝ)) / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hX₀_ge2 : 2 ≤ X₀ := by
    have h3 : (4 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := (le_div_iff₀ hlogX_pos).mpr hX_ge_4log
    have h4 : (X : ℝ) / (2 * Real.log (X : ℝ)) = ((X : ℝ) / Real.log (X : ℝ)) / 2 := by ring
    exact_mod_cast (show (2 : ℝ) ≤ (X₀ : ℝ) by linarith only [hX₀_ge, h3, h4])
  have hlogX₀_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hX₀_ge
    rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) hlogX_pos.ne'] at hlog
    have hsqrt : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
      rw [Real.log_sqrt hlogX_pos.le] at h1; linarith only [h1]
    have hηrt : 16 / η ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hLη
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hηX : 16 * Real.sqrt (Real.log (X : ℝ)) ≤ η * Real.log (X : ℝ) := by
      have h1 : 16 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
        have := (div_le_iff₀ hη0).mp hηrt; linarith only [this]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      rwa [mul_assoc, Real.mul_self_sqrt hlogX_pos.le] at h2
    have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hrt_ge20 : 20 ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_le_sqrt hL400
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
    linarith only [hlog, hsqrt, hηX, hlog2_lt1, hrt_ge20]
  let Sh : ℕ → Finset ℕ := fun j => oddIcc (Y (j + 1)) \ oddIcc (Y j)
  have hsub_mono : ∀ j₁ j₂, j₁ ≤ j₂ → oddIcc (Y j₁) ⊆ oddIcc (Y j₂) := by
    intro j₁ j₂ hle N hN
    simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    exact ⟨⟨hN.1.1, le_trans hN.1.2 (hY_mono j₁ j₂ hle)⟩, hN.2⟩
  have hsum_shells : ∀ (g : ℕ → ℂ),
      ∑ q ∈ oddIcc X, g q = (∑ q ∈ oddIcc X₀, g q) + ∑ j ∈ Finset.range J, ∑ q ∈ Sh j, g q := by
    intro g
    have hind : ∀ k : ℕ, ∑ q ∈ oddIcc (Y k), g q =
        (∑ q ∈ oddIcc (Y 0), g q) + ∑ j ∈ Finset.range k, ∑ q ∈ Sh j, g q := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        have hsd := Finset.sum_sdiff (hsub_mono k (k + 1) (Nat.le_succ k)) (f := g)
        dsimp only [Sh]; linear_combination -hsd
    have hJ := hind J; rwa [hYJ, hY0] at hJ
  have hcard_shells : ∑ j ∈ Finset.range J, ((Sh j).card : ℝ) ≤ ((oddIcc X).card : ℝ) := by
    have h1 := congrArg Complex.re (hsum_shells (fun _ => (1 : ℂ)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum, Complex.natCast_re] at h1
    have hnn : (0 : ℝ) ≤ ((oddIcc X₀).card : ℝ) := Nat.cast_nonneg _
    linarith only [h1, hnn]
  have hshell : ∀ j < J,
      ‖∑ q ∈ Sh j, eUnit (α * Real.log (q : ℝ) + φ q)‖ ≤
        ((Sh j).card : ℝ) * (32 * Real.pi * |α| / Real.log (X : ℝ)) +
        2 * ((oddIcc X).card : ℝ) * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))) := by
    intro j hj
    have hYj_geX0 : X₀ ≤ Y j := by rw [← hY0]; exact hY_mono 0 j (Nat.zero_le j)
    have hYj1_geX0 : X₀ ≤ Y (j + 1) := by rw [← hY0]; exact hY_mono 0 (j + 1) (Nat.zero_le _)
    have hYj_leX : Y j ≤ X := by rw [← hYJ]; exact hY_mono j J (le_of_lt hj)
    have hYj1_leX : Y (j + 1) ≤ X := by rw [← hYJ]; exact hY_mono (j + 1) J (by omega)
    have hYj_pos : (0 : ℝ) < (Y j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogYj : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y j : ℝ) :=
      le_trans hlogX₀_ge (Real.log_le_log (by exact_mod_cast (show 0 < X₀ by omega)) (by exact_mod_cast hYj_geX0))
    have hlogYj1 : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y (j + 1) : ℝ) :=
      le_trans hlogX₀_ge (Real.log_le_log (by exact_mod_cast (show 0 < X₀ by omega)) (by exact_mod_cast hYj1_geX0))
    have hwidth : ((Y (j + 1) : ℝ) - (Y j : ℝ)) / (Y j : ℝ) ≤ 16 / Real.log (X : ℝ) := by
      have hYj_ge : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Y j : ℝ) :=
        le_trans hX₀_ge (by exact_mod_cast hYj_geX0)
      have hdiff_nat : Y (j + 1) - Y j ≤ (X - X₀) / J + 1 := by
        dsimp only [Y]
        have h1 : (X - X₀) * (j + 1) = (X - X₀) * j + (X - X₀) := by ring
        have h2 : ((X - X₀) * j + (X - X₀)) / J ≤ ((X - X₀) * j) / J + (X - X₀) / J + 1 := by
          have hq1 := Nat.div_add_mod ((X - X₀) * j) J
          have hq2 := Nat.div_add_mod (X - X₀) J
          have hr1 := Nat.mod_lt ((X - X₀) * j) (by omega : 0 < J)
          have hr2 := Nat.mod_lt (X - X₀) (by omega : 0 < J)
          have hlt : (X - X₀) * j + (X - X₀) < (((X - X₀) * j) / J + (X - X₀) / J + 2) * J := by
            nlinarith only [hq1, hq2, hr1, hr2]
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < J)).mpr hlt; omega
        rw [h1, Nat.add_sub_add_left]
        have hle : ((X - X₀) * j) / J ≤ ((X - X₀) * j + (X - X₀)) / J :=
          Nat.div_le_div_right (Nat.le_add_right _ _)
        omega
      have hdiff_R : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 1 := by
        have hsub : ((Y (j + 1) - Y j : ℕ) : ℝ) = (Y (j + 1) : ℝ) - (Y j : ℝ) :=
          Nat.cast_sub (hY_mono j (j + 1) (Nat.le_succ j))
        have h1 : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ (((X - X₀) / J : ℕ) : ℝ) + 1 := by
          rw [← hsub]; exact_mod_cast hdiff_nat
        have h2 : (((X - X₀) / J : ℕ) : ℝ) ≤ (X : ℝ) / (J : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast le_trans (Nat.div_mul_le_self (X - X₀) J) (Nat.sub_le X X₀)
        have h3 : (X : ℝ) / (J : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) (Nat.le_ceil _)
        linarith only [h1, h2, h3]
      have h1_le : (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hcu := Real.sum_le_exp_of_nonneg hlogX_pos.le 4
        rw [Real.exp_log hX_pos] at hcu
        simp [Finset.sum_range_succ, Nat.factorial] at hcu
        have hcub : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 / 6 := by nlinarith only [hL400]
        have hnn1 : 0 ≤ (Real.log (X : ℝ)) ^ 2 / 2 := by positivity
        linarith only [hcu, hcub, hlogX_pos, hnn1]
      rw [div_le_iff₀ hYj_pos]
      have hnum : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        linarith only [hdiff_R, h1_le]
      have hrhs : (16 / Real.log (X : ℝ)) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
      have hmul := mul_le_mul_of_nonneg_left hYj_ge (show 0 ≤ 16 / Real.log (X : ℝ) by positivity)
      have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
      linarith only [hnum, hrhs, hmul, hnn]
    have hfreeze :
        ‖∑ q ∈ Sh j, (eUnit (α * Real.log (q : ℝ) + φ q) -
            eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q))‖ ≤
          ((Sh j).card : ℝ) * (32 * Real.pi * |α| / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ q ∈ Sh j, ‖eUnit (α * Real.log (q : ℝ) + φ q) -
            eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q)‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ Sh j, (32 * Real.pi * |α| / Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : q ∈ oddIcc (Y (j + 1)) := (Finset.mem_sdiff.mp hq).1
            have hqnot : q ∉ oddIcc (Y j) := (Finset.mem_sdiff.mp hq).2
            have hq_odd : Odd q := (Finset.mem_filter.mp hq1).2
            have hq_hi : q ≤ Y (j + 1) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2
            have hq_lo : Y j < q := by
              by_contra hle; exact hqnot (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1, Nat.le_of_not_lt hle⟩,
                 hq_odd⟩)
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [← eUnit_add]
            have hdiff_log : 0 ≤ Real.log (q : ℝ) - Real.log (Y j : ℝ) ∧
                Real.log (q : ℝ) - Real.log (Y j : ℝ) ≤ 16 / Real.log (X : ℝ) := by
              have h1 : Real.log (Y j : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hYj_pos (by exact_mod_cast hq_lo.le)
              have h2 : Real.log (q : ℝ) - Real.log (Y j : ℝ) = Real.log ((q : ℝ) / (Y j : ℝ)) :=
                (Real.log_div hq_pos.ne' hYj_pos.ne').symm
              have h3 := Real.log_le_sub_one_of_pos (div_pos hq_pos hYj_pos)
              have h4 : (q : ℝ) / (Y j : ℝ) - 1 ≤ ((Y (j + 1) : ℝ) - (Y j : ℝ)) / (Y j : ℝ) := by
                rw [sub_div, div_self hYj_pos.ne']
                exact sub_le_sub_right (div_le_div_of_nonneg_right (by exact_mod_cast hq_hi) hYj_pos.le) 1
              exact ⟨by linarith only [h1], by linarith only [h2, h3, h4, hwidth]⟩
            calc ‖eUnit _ - eUnit _‖
                ≤ 2 * Real.pi * |(α * Real.log (q : ℝ) + φ q) - (α * Real.log (Y j : ℝ) + φ q)| :=
                  norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi * |α| * (Real.log (q : ℝ) - Real.log (Y j : ℝ)) := by
                  rw [show (α * Real.log (q : ℝ) + φ q) - (α * Real.log (Y j : ℝ) + φ q) =
                      α * (Real.log (q : ℝ) - Real.log (Y j : ℝ)) by ring,
                    abs_mul, abs_of_nonneg hdiff_log.1]; ring
              _ ≤ 2 * Real.pi * |α| * (16 / Real.log (X : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdiff_log.2 (by positivity)
              _ = 32 * Real.pi * |α| / Real.log (X : ℝ) := by ring
        _ = ((Sh j).card : ℝ) * (32 * Real.pi * |α| / Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmain : ‖∑ q ∈ Sh j, eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q)‖ ≤
        2 * ((oddIcc X).card : ℝ) * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))) := by
      rw [← Finset.mul_sum, norm_mul, eUnit_norm, one_mul]
      have hsdiff := Finset.sum_sdiff (hsub_mono j (j + 1) (Nat.le_succ j)) (f := fun q => eUnit (φ q))
      have heq : ∑ q ∈ Sh j, eUnit (φ q) =
          (∑ q ∈ oddIcc (Y (j + 1)), eUnit (φ q)) - (∑ q ∈ oddIcc (Y j), eUnit (φ q)) := by
        dsimp only [Sh]; linear_combination hsdiff
      rw [heq]
      have hb1 := hodd_bound (Y (j + 1)) (le_trans hX₀_ge2 hYj1_geX0) hYj1_leX hlogYj1
      have hb0 := hodd_bound (Y j) (le_trans hX₀_ge2 hYj_geX0) hYj_leX hlogYj
      have hc1 : ((oddIcc (Y (j + 1))).card : ℝ) ≤ ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq, oddIcc_card_eq]; exact_mod_cast Nat.div_le_div_right (by omega : Y (j + 1) + 1 ≤ X + 1)
      have hc0 : ((oddIcc (Y j)).card : ℝ) ≤ ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq, oddIcc_card_eq]; exact_mod_cast Nat.div_le_div_right (by omega : Y j + 1 ≤ X + 1)
      have hdiv1 : K_φ / (Real.log (Y (j + 1) : ℝ)) ^ (4 : ℕ) ≤
          K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)) := by
        rw [← mul_pow]
        exact div_le_div_of_nonneg_left hKφ (pow_pos (mul_pos h1mη hlogX_pos) 4)
          (pow_le_pow_left₀ (mul_nonneg h1mη.le hlogX_pos.le) hlogYj1 4)
      have hdiv0 : K_φ / (Real.log (Y j : ℝ)) ^ (4 : ℕ) ≤
          K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)) := by
        rw [← mul_pow]
        exact div_le_div_of_nonneg_left hKφ (pow_pos (mul_pos h1mη hlogX_pos) 4)
          (pow_le_pow_left₀ (mul_nonneg h1mη.le hlogX_pos.le) hlogYj 4)
      have h1 : ‖∑ q ∈ oddIcc (Y (j + 1)), eUnit (φ q)‖ ≤
          ((oddIcc X).card : ℝ) * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))) :=
        le_trans hb1 (mul_le_mul hc1 hdiv1 (by positivity) (Nat.cast_nonneg _))
      have h0 : ‖∑ q ∈ oddIcc (Y j), eUnit (φ q)‖ ≤
          ((oddIcc X).card : ℝ) * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))) :=
        le_trans hb0 (mul_le_mul hc0 hdiv0 (by positivity) (Nat.cast_nonneg _))
      have htri := norm_sub_le (∑ q ∈ oddIcc (Y (j + 1)), eUnit (φ q)) (∑ q ∈ oddIcc (Y j), eUnit (φ q))
      linarith only [htri, h1, h0]
    have htri := norm_add_le
      (∑ q ∈ Sh j, (eUnit (α * Real.log (q : ℝ) + φ q) - eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q)))
      (∑ q ∈ Sh j, eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q))
    rw [← Finset.sum_add_distrib] at htri
    have hsimp : ∑ q ∈ Sh j, ((eUnit (α * Real.log (q : ℝ) + φ q) -
          eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q)) +
        eUnit (α * Real.log (Y j : ℝ)) * eUnit (φ q)) =
        ∑ q ∈ Sh j, eUnit (α * Real.log (q : ℝ) + φ q) :=
      Finset.sum_congr rfl fun _ _ => sub_add_cancel _ _
    rw [hsimp] at htri
    linarith only [htri, hfreeze, hmain]
  -- Core cardinality bound: `(oddIcc X₀).card ≤ (oddIcc X).card * (16 / log X)`.
  have hcore_card : ((oddIcc X₀).card : ℝ) ≤ ((oddIcc X).card : ℝ) * (16 / Real.log (X : ℝ)) := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hnum : (((X₀ + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 * (M_cut : ℝ)) + 1 := by
      have h1 : (((X₀ + 1) / 2 : ℕ) : ℝ) ≤ ((X₀ : ℝ) + 1) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (X₀ + 1) 2
      have h2 : (X₀ : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X M_cut
      have h3 : ((X₀ : ℝ) + 1) / 2 ≤ (X : ℝ) / (2 * (M_cut : ℝ)) + 1 / 2 := by
        have := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this, show (X : ℝ) / (M_cut : ℝ) / 2 = (X : ℝ) / (2 * (M_cut : ℝ)) by ring]
      linarith only [h1, h3]
    have hden : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have h1 : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith only [hR, hX_pos]
    have h1_le : (1 : ℝ) ≤ (X : ℝ) / (2 * (M_cut : ℝ)) := by
      rw [one_le_div (by positivity)]
      have hM2 : 2 * (M_cut : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hM_le_log]
      linarith only [hM2, hX_ge_4log, hlogX_pos]
    have hdiv_le : (X : ℝ) / (2 * (M_cut : ℝ)) ≤ (X : ℝ) / Real.log (X : ℝ) :=
      div_le_div_of_nonneg_left hX_pos.le hlogX_pos (by linarith only [hM_ge_half])
    have hrhs : (X : ℝ) / 4 * (16 / Real.log (X : ℝ)) = 4 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hden (show 0 ≤ 16 / Real.log (X : ℝ) by positivity)
    linarith only [hnum, h1_le, hdiv_le, hrhs, hmul, show 0 ≤ (X : ℝ) / Real.log (X : ℝ) by positivity]
  -- Combine core + shells!
  rw [hsum_shells]
  have hcore_norm : ‖∑ q ∈ oddIcc X₀, eUnit (α * Real.log (q : ℝ) + φ q)‖ ≤ ((oddIcc X₀).card : ℝ) := by
    calc _ ≤ ∑ q ∈ oddIcc X₀, ‖eUnit _‖ := norm_sum_le _ _
      _ = ((oddIcc X₀).card : ℝ) := by simp [eUnit_norm]
  have hJ_bound : (J : ℝ) * (2 * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)))) ≤
      8 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ) := by
    have hpow : (Real.log (X : ℝ)) ^ 2 / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)) ≤
        1 / ((1 - η / 2) ^ (4 : ℕ) * Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hL400]
      have h4 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 4 := by nlinarith only [hL400, h3]
      have hc : 0 < (1 - η / 2) ^ (4 : ℕ) := pow_pos h1mη 4
      nlinarith only [h4, hc]
    calc (J : ℝ) * (2 * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))))
        ≤ (2 * (Real.log (X : ℝ)) ^ 2) * (2 * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)))) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * K_φ * ((Real.log (X : ℝ)) ^ 2 / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))) := by ring
      _ ≤ 4 * K_φ * (1 / ((1 - η / 2) ^ (4 : ℕ) * Real.log (X : ℝ))) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 8 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ) := by
          have hrew : 4 * K_φ * (1 / ((1 - η / 2) ^ (4 : ℕ) * Real.log (X : ℝ))) =
              4 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ) := by
            rw [div_div]; ring
          have hnn : 0 ≤ 4 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ) := by positivity
          have h84 : 8 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ) =
              2 * (4 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ)) := by ring
          linarith only [hrew, hnn, h84]
  have hsh_tot : ‖∑ j ∈ Finset.range J, ∑ q ∈ Sh j, eUnit (α * Real.log (q : ℝ) + φ q)‖ ≤
      ((oddIcc X).card : ℝ) * ((32 * Real.pi * |α| + 8 * K_φ / (1 - η / 2) ^ (4 : ℕ)) / Real.log (X : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.range J, ‖∑ q ∈ Sh j, eUnit (α * Real.log (q : ℝ) + φ q)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, (((Sh j).card : ℝ) * (32 * Real.pi * |α| / Real.log (X : ℝ)) +
            2 * ((oddIcc X).card : ℝ) * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ)))) :=
          Finset.sum_le_sum fun j hj => hshell j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range J, ((Sh j).card : ℝ)) * (32 * Real.pi * |α| / Real.log (X : ℝ)) +
            ((oddIcc X).card : ℝ) * ((J : ℝ) * (2 * (K_φ / ((1 - η / 2) ^ (4 : ℕ) * (Real.log (X : ℝ)) ^ (4 : ℕ))))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((oddIcc X).card : ℝ) * (32 * Real.pi * |α| / Real.log (X : ℝ)) +
            ((oddIcc X).card : ℝ) * (8 * K_φ / (1 - η / 2) ^ (4 : ℕ) / Real.log (X : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_shells (by positivity))
            (mul_le_mul_of_nonneg_left hJ_bound (Nat.cast_nonneg _))
      _ = ((oddIcc X).card : ℝ) * ((32 * Real.pi * |α| + 8 * K_φ / (1 - η / 2) ^ (4 : ℕ)) / Real.log (X : ℝ)) := by ring
  have htri := norm_add_le (∑ q ∈ oddIcc X₀, eUnit (α * Real.log (q : ℝ) + φ q))
    (∑ j ∈ Finset.range J, ∑ q ∈ Sh j, eUnit (α * Real.log (q : ℝ) + φ q))
  have hrew : ((oddIcc X).card : ℝ) * (16 / Real.log (X : ℝ)) +
      ((oddIcc X).card : ℝ) * ((32 * Real.pi * |α| + 8 * K_φ / (1 - η / 2) ^ (4 : ℕ)) / Real.log (X : ℝ)) =
      ((oddIcc X).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_φ / (1 - η / 2) ^ (4 : ℕ)) / Real.log (X : ℝ)) := by
    ring
  linarith only [htri, hcore_norm, hcore_card, hsh_tot, hrew]

/-! ### 3.4 `4.82×`-Past-Terras Characteristic-Function Decay for `T^k` and `C^k` on `oddIcc` -/

/-- Exact truncated Abel-telescoping identity on `[a, b]` for `z ^ N` (`a ≤ N ≤ b`). -/
private theorem z_pow_eq_trunc_abel {a b N : ℕ} (ha : a ≤ N) (hb : N ≤ b) (z : ℂ) :
    z ^ N = z ^ a + (z - 1) * ∑ k ∈ Finset.Ioc a b, z ^ (k - 1) * (if k ≤ N then (1 : ℂ) else 0) := by
  have hfilt : ∑ k ∈ Finset.Ioc a b, z ^ (k - 1) * (if k ≤ N then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.Ioc a N, z ^ (k - 1) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hset : (Finset.Ioc a b).filter (fun k => k ≤ N) = Finset.Ioc a N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
  rw [hfilt, Finset.mul_sum]
  have htele : ∑ k ∈ Finset.Ioc a N, (z - 1) * z ^ (k - 1) = z ^ N - z ^ a := by
    clear hfilt hb
    induction N with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ m ih =>
      by_cases ham : a ≤ m
      · have hsplit : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih ham]; simp only [Nat.add_sub_cancel]; ring
      · have : a = m + 1 := by omega
        subst this; simp
  rw [htele]; ring

/-- **`4.82×`-Past-Terras Compressed-Collatz `compOddCount` Exponential Decay on `oddIcc Y`**:
for EVERY `0 < c_lo ≤ c_hi < 2 / log(4/3)` and EVERY `θ : ℝ` with `|cos(π θ)| < 1`, there exists `K > 0`
such that for ALL `Y ≥ 2` and ALL `t` with `c_lo * log Y ≤ t ≤ c_hi * log Y`:
`‖∑ q ∈ oddIcc Y, eUnit (θ * compOddCount t q)‖ ≤ |oddIcc Y| * K / (log Y)^4`! -/
private theorem oddIcc_compOddCount_charfun_past_terras {c_lo c_hi θ : ℝ}
    (hlo : 0 < c_lo) (hle : c_lo ≤ c_hi) (hhi : c_hi < 2 / Real.log (4 / 3 : ℝ))
    (hcos : |Real.cos (Real.pi * θ)| < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Y t : ℕ}, 2 ≤ Y → c_lo * Real.log (Y : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c_hi * Real.log (Y : ℝ) →
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ))‖ ≤
          ((oddIcc Y).card : ℝ) * (K / (Real.log (Y : ℝ)) ^ (4 : ℕ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hlo hle
  set z : ℂ := eUnit θ
  have hz_norm : ‖z‖ = 1 := eUnit_norm θ
  have hrho_eq : ‖((1 : ℂ) + z) / 2‖ = |Real.cos (Real.pi * θ)| := norm_half_one_add_eUnit_eq_abs_cos θ
  set ρ : ℝ := |Real.cos (Real.pi * θ)|
  have hρ_nn : 0 ≤ ρ := abs_nonneg _
  have hρ_lt1 : ρ < 1 := hcos
  -- Choose `c_S` between `c_hi / 2` and `1 / log(4/3)`, and tiny window fraction `δ_w`.
  set c_S : ℝ := (c_hi / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c_hi / 2 < c_S := by
    dsimp only [c_S]
    have : c_hi / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hhi]
    linarith only [this]
  have hcS_pos : 0 < c_S := lt_trans (by linarith only [hlo, hle] : (0 : ℝ) < c_hi / 2) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have : c_hi / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hhi]
    linarith only [this]
  set δ_w : ℝ := min (c_lo / 8) ((c_S - c_hi / 2) / 4)
  have hδw_pos : 0 < δ_w := lt_min (by positivity) (by linarith only [hcS_gt])
  set δ_ch : ℝ := δ_w / (2 * c_S)
  have hδch_pos : 0 < δ_ch := by dsimp only [δ_ch]; positivity
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc 5 (by omega) hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδch_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb 5 (c := γ_ch * c_lo / 8) (by positivity)
  -- Exponential decay for `ρ ^ (t - 1) ≤ K_rho / (log Y)^4`.
  set η_ρ : ℝ := (1 - ρ) * c_lo / 2
  have hηρ_pos : 0 < η_ρ := by
    dsimp only [η_ρ]
    have : 0 < 1 - ρ := by linarith only [hρ_lt1]
    positivity
  obtain ⟨K_ρ, hK_ρ, hρ_dec⟩ := exp_neg_mul_le_rpow_neg_jb 4 hηρ_pos
  set L_thr : ℝ := max 16 (max (16 / c_lo) (16 / δ_w))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_thr ^ (4 : ℕ)) (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2))
  refine ⟨K, lt_of_lt_of_le (pow_pos hL_pos 4) (le_max_left _ _), fun {Y t} hY2 ht_lo ht_hi => ?_⟩
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
  · have hL16 : 16 ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_lo : 16 / c_lo ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_δ : 16 / δ_w ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    have h16_lo : (16 : ℝ) ≤ c_lo * Real.log (Y : ℝ) := by
      have := (div_le_iff₀ hlo).mp hL_lo; linarith only [this]
    have ht_ge16 : 16 ≤ t := by exact_mod_cast le_trans h16_lo ht_lo
    set D : ℕ := t - 1
    have ht_eq : t = D + 1 := by omega
    have hD_ge : (3 * c_lo / 4) * Real.log (Y : ℝ) ≤ (D : ℝ) := by
      have hD_R : (D : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      have hs : (3 * c_lo / 4) * Real.log (Y : ℝ) = c_lo * Real.log (Y : ℝ) - (c_lo * Real.log (Y : ℝ)) / 4 := by ring
      linarith only [hD_R, ht_lo, h16_lo, hs]
    set a : ℕ := ⌊(D : ℝ) / 2 - δ_w * Real.log (Y : ℝ)⌋₊
    set b : ℕ := ⌈(D : ℝ) / 2 + δ_w * Real.log (Y : ℝ)⌉₊
    have hδwL_ge16 : 16 ≤ δ_w * Real.log (Y : ℝ) := by
      have := (div_le_iff₀ hδw_pos).mp hL_δ; linarith only [this]
    have ha_ge : (c_lo / 8) * Real.log (Y : ℝ) ≤ (a : ℝ) := by
      have h1 : δ_w ≤ c_lo / 8 := min_le_left _ _
      have h2 : (D : ℝ) / 2 - δ_w * Real.log (Y : ℝ) ≥ (c_lo / 8) * Real.log (Y : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_right h1 hlogY_pos.le
        have hs1 : (3 * c_lo / 4) * Real.log (Y : ℝ) = 6 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
        have hs2 : c_lo * Real.log (Y : ℝ) = 8 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
        linarith only [hD_ge, hmul, h16_lo, hs1, hs2]
      have hfl := Nat.lt_floor_add_one ((D : ℝ) / 2 - δ_w * Real.log (Y : ℝ))
      linarith only [h2, hfl]
    have ha1 : 1 ≤ a := by
      have hs2 : c_lo * Real.log (Y : ℝ) = 8 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
      exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, h16_lo, hs2])
    have hab : a ≤ b := by
      have h1 : (a : ℝ) ≤ (D : ℝ) / 2 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
        have h1' : δ_w ≤ c_lo / 8 := min_le_left _ _
        have := mul_le_mul_of_nonneg_right h1' hlogY_pos.le
        have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 4 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
        linarith only [hD_ge, this, hs1])
      have h2 : (D : ℝ) / 2 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
      exact_mod_cast (show (a : ℝ) ≤ (b : ℝ) by linarith only [h1, h2, hδwL_ge16])
    have hb_le_D : b ≤ D := by
      have h1 : (b : ℝ) < (D : ℝ) / 2 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : δ_w * Real.log (Y : ℝ) ≤ (c_lo / 8) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le
      have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 4 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
      have hs2 : c_lo * Real.log (Y : ℝ) = 8 * ((c_lo / 8) * Real.log (Y : ℝ)) := by ring
      exact_mod_cast (show (b : ℝ) ≤ (D : ℝ) by linarith only [h1, h2, hD_ge, h16_lo, hs1, hs2])
    have hb1_le_fl : b + 1 ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : (b : ℝ) < (D : ℝ) / 2 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : δ_w ≤ (c_S - c_hi / 2) / 4 := min_le_right _ _
      have h3 : (D : ℝ) ≤ c_hi * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr (Nat.sub_le t 1)) ht_hi
      have h4 : δ_w * Real.log (Y : ℝ) ≤ ((c_S - c_hi / 2) / 4) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hlogY_pos.le
      have h5 : (2 : ℝ) ≤ ((c_S - c_hi / 2) / 4) * Real.log (Y : ℝ) := by
        linarith only [hδwL_ge16, h4]
      push_cast; linarith only [h1, h3, h4, h5]
    -- Chernoff tail bounds for `syrSumLaw a (· > D)` and `syrSumLaw (b + 1) (· ≤ D)`!
    have hch_lo : ∀ m : ℕ, 1 ≤ m → m ≤ a →
        syrSumLaw m (fun S => D < S) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      intro m hm1 hma
      have hmono : syrSumLaw m (fun S => D < S) ≤ syrSumLaw a (fun S => D < S) := by
        -- Monotonicity of `syrSumLaw m (· > D)` in `m` via `syrSumProb_add`!
        have hstep : ∀ n : ℕ, syrSumLaw n (fun S => D < S) ≤ syrSumLaw (n + 1) (fun S => D < S) := by
          intro n
          have hc1 := syrSumLaw_add_compl n (fun S => D < S)
          have hc2 := syrSumLaw_add_compl (n + 1) (fun S => D < S)
          have hle_c : syrSumLaw (n + 1) (fun S => ¬ D < S) ≤ syrSumLaw n (fun S => ¬ D < S) := by
            rw [syrSumLaw_not_gt_eq_sum_range, syrSumLaw_not_gt_eq_sum_range]
            have hconv : ∑ S ∈ Finset.range (D + 1), syrSumProb (n + 1) S ≤
                ∑ S ∈ Finset.range (D + 1), syrSumProb n S := by
              have hsub : ∀ S : ℕ, syrSumProb (n + 1) S =
                  ∑ S₀ ∈ Finset.range (S + 1), syrSumProb n S₀ * syrSumProb 1 (S - S₀) :=
                fun S => syrSumProb_add n 1 S
              simp_rw [hsub]
              have hle_sum : ∑ S ∈ Finset.range (D + 1), ∑ S₀ ∈ Finset.range (S + 1),
                    syrSumProb n S₀ * syrSumProb 1 (S - S₀) ≤
                  ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ *
                    (∑ r ∈ Finset.range (D + 1), syrSumProb 1 r) := by
                have hsw : ∑ S ∈ Finset.range (D + 1), ∑ S₀ ∈ Finset.range (S + 1),
                      syrSumProb n S₀ * syrSumProb 1 (S - S₀) =
                    ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ *
                      ∑ S ∈ Finset.Ico S₀ (D + 1), syrSumProb 1 (S - S₀) := by
                  calc _ = ∑ S ∈ Finset.range (D + 1), ∑ S₀ ∈ Finset.range (D + 1),
                        if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := by
                        refine Finset.sum_congr rfl fun S hS => ?_
                        rw [← Finset.sum_filter]
                        have : (Finset.range (D + 1)).filter (fun S₀ => S₀ ≤ S) = Finset.range (S + 1) := by
                          ext x; simp only [Finset.mem_filter, Finset.mem_range]
                          have := Finset.mem_range.mp hS; omega
                        rw [this]
                    _ = ∑ S₀ ∈ Finset.range (D + 1), ∑ S ∈ Finset.range (D + 1),
                        if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := Finset.sum_comm
                    _ = _ := by
                        refine Finset.sum_congr rfl fun S₀ _ => ?_
                        rw [← Finset.sum_filter, ← Finset.mul_sum]
                        have : (Finset.range (D + 1)).filter (fun S => S₀ ≤ S) = Finset.Ico S₀ (D + 1) := by
                          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                        rw [this]
                rw [hsw]
                refine Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_left ?_ (syrSumProb_nonneg n S₀)
                have hbij : ∑ S ∈ Finset.Ico S₀ (D + 1), syrSumProb 1 (S - S₀) =
                    ∑ r ∈ Finset.range (D + 1 - S₀), syrSumProb 1 r := by
                  refine Finset.sum_nbij (fun S => S - S₀) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro S hS; rcases Finset.mem_Ico.mp hS with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
                  · intro S₁ h1 S₂ h2 heq
                    have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; dsimp only at heq; omega
                  · intro r hr; have := Finset.mem_range.mp hr
                    exact ⟨r + S₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
                rw [hbij]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun _ _ _ => syrSumProb_nonneg 1 _)
              have hone : ∑ r ∈ Finset.range (D + 1), syrSumProb 1 r ≤ 1 := sum_syrSumProb_le_one 1 (D + 1)
              calc _ ≤ ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ * 1 :=
                    le_trans hle_sum (Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_left hone (syrSumProb_nonneg n S₀))
                _ = ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ := by simp
            exact hconv
          linarith only [hc1, hc2, hle_c]
        have hind : ∀ d : ℕ, syrSumLaw m (fun S => D < S) ≤ syrSumLaw (m + d) (fun S => D < S) := by
          intro d; induction d with
          | zero => simp
          | succ d ih => exact le_trans ih (hstep (m + d))
        simpa [Nat.add_sub_of_le hma] using hind (a - m)
      have hdev : syrSumLaw a (fun S => D < S) ≤ syrSumLaw a (fun S => |(S : ℝ) - 2 * (a : ℝ)| ≥ δ_ch * (a : ℝ)) := by
        apply syrSumLaw_mono a
        intro S hS
        have ha_le : (a : ℝ) ≤ (D : ℝ) / 2 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
          have := mul_le_mul_of_nonneg_right (min_le_left (c_lo / 8) ((c_S - c_hi / 2) / 4)) hlogY_pos.le
          linarith only [hD_ge, this])
        have ha_le_cS : (a : ℝ) ≤ c_S * Real.log (Y : ℝ) := by
          have : (a : ℝ) ≤ (b + 1 : ℕ) := by exact_mod_cast (show a ≤ b + 1 by omega)
          exact le_trans this (le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity)))
        have hδ_bound : δ_ch * (a : ℝ) ≤ 2 * δ_w * Real.log (Y : ℝ) := by
          dsimp only [δ_ch]
          have h1 := mul_le_mul_of_nonneg_left ha_le_cS (show 0 ≤ δ_w / (2 * c_S) by positivity)
          have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
            field_simp [hcS_pos.ne']
          linarith only [h1, h2, hδwL_ge16]
        have hSR : (D : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hS
        have hpos_diff : 2 * δ_w * Real.log (Y : ℝ) ≤ (S : ℝ) - 2 * (a : ℝ) := by linarith only [ha_le, hSR]
        rw [abs_of_nonneg (by linarith only [hpos_diff, hδwL_ge16])]
        linarith only [hpos_diff, hδ_bound]
      have hch_b := hch ha1
      have hexp : Real.exp (-γ_ch * (a : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
        have harg : -γ_ch * (a : ℝ) ≤ -(γ_ch * c_lo / 8) * Real.log (Y : ℝ) := by nlinarith only [ha_ge, hγ_pos]
        exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
      linarith only [hmono, hdev, hch_b, hexp]
    have hch_hi : ∀ m : ℕ, b < m →
        syrSumLaw m (fun S => S ≤ D) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      intro m hbm
      -- Use monotonicity `syrSumLaw m (· ≤ D) ≤ syrSumLaw (b + 1) (· ≤ D)`.
      have hmono : syrSumLaw m (fun S => S ≤ D) ≤ syrSumLaw (b + 1) (fun S => S ≤ D) := by
        have hstep : ∀ n : ℕ, syrSumLaw (n + 1) (fun S => S ≤ D) ≤ syrSumLaw n (fun S => S ≤ D) := by
          intro n
          rw [syrSumLaw_le_eq_sum_range, syrSumLaw_le_eq_sum_range]
          have hsub : ∀ S : ℕ, syrSumProb (n + 1) S =
              ∑ S₀ ∈ Finset.range (S + 1), syrSumProb n S₀ * syrSumProb 1 (S - S₀) :=
            fun S => syrSumProb_add n 1 S
          simp_rw [hsub]
          have hsw : ∑ S ∈ Finset.range (D + 1), ∑ S₀ ∈ Finset.range (S + 1),
                syrSumProb n S₀ * syrSumProb 1 (S - S₀) =
              ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ *
                ∑ S ∈ Finset.Ico S₀ (D + 1), syrSumProb 1 (S - S₀) := by
            calc _ = ∑ S ∈ Finset.range (D + 1), ∑ S₀ ∈ Finset.range (D + 1),
                  if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := by
                  refine Finset.sum_congr rfl fun S hS => ?_
                  rw [← Finset.sum_filter]
                  have : (Finset.range (D + 1)).filter (fun S₀ => S₀ ≤ S) = Finset.range (S + 1) := by
                    ext x; simp only [Finset.mem_filter, Finset.mem_range]
                    have := Finset.mem_range.mp hS; omega
                  rw [this]
              _ = ∑ S₀ ∈ Finset.range (D + 1), ∑ S ∈ Finset.range (D + 1),
                  if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun S₀ _ => ?_
                  rw [← Finset.sum_filter, ← Finset.mul_sum]
                  have : (Finset.range (D + 1)).filter (fun S => S₀ ≤ S) = Finset.Ico S₀ (D + 1) := by
                    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                  rw [this]
          rw [hsw]
          calc _ ≤ ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ * 1 := by
                refine Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_left ?_ (syrSumProb_nonneg n S₀)
                have hbij : ∑ S ∈ Finset.Ico S₀ (D + 1), syrSumProb 1 (S - S₀) =
                    ∑ r ∈ Finset.range (D + 1 - S₀), syrSumProb 1 r := by
                  refine Finset.sum_nbij (fun S => S - S₀) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro S hS; rcases Finset.mem_Ico.mp hS with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
                  · intro S₁ h1 S₂ h2 heq
                    have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; dsimp only at heq; omega
                  · intro r hr; have := Finset.mem_range.mp hr
                    exact ⟨r + S₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
                rw [hbij]; exact sum_syrSumProb_le_one 1 (D + 1 - S₀)
            _ = ∑ S₀ ∈ Finset.range (D + 1), syrSumProb n S₀ := by simp
        have hind : ∀ d : ℕ, syrSumLaw (b + 1 + d) (fun S => S ≤ D) ≤ syrSumLaw (b + 1) (fun S => S ≤ D) := by
          intro d; induction d with
          | zero => simp
          | succ d ih => exact le_trans (hstep (b + 1 + d)) ih
        simpa [Nat.add_sub_of_le (show b + 1 ≤ m by omega)] using hind (m - (b + 1))
      have hdev : syrSumLaw (b + 1) (fun S => S ≤ D) ≤
          syrSumLaw (b + 1) (fun S => |(S : ℝ) - 2 * ((b + 1 : ℕ) : ℝ)| ≥ δ_ch * ((b + 1 : ℕ) : ℝ)) := by
        apply syrSumLaw_mono (b + 1)
        intro S hS
        have hb_ge : (D : ℝ) / 2 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
        have hb1_le : ((b + 1 : ℕ) : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
          le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity))
        have hδ_bound : δ_ch * ((b + 1 : ℕ) : ℝ) ≤ 2 * δ_w * Real.log (Y : ℝ) := by
          dsimp only [δ_ch]
          have h1 := mul_le_mul_of_nonneg_left hb1_le (show 0 ≤ δ_w / (2 * c_S) by positivity)
          have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
            field_simp [hcS_pos.ne']
          linarith only [h1, h2, hδwL_ge16]
        have hSR : (S : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hS
        have hdiff : 2 * δ_w * Real.log (Y : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ) - (S : ℝ) := by
          push_cast; linarith only [hb_ge, hSR]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδwL_ge16])]
        linarith only [hdiff, hδ_bound]
      have hch_b := hch (show 1 ≤ b + 1 by omega)
      have hb1_ge : (c_lo / 8) * Real.log (Y : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
        have : (a : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show a ≤ b + 1 by omega)
        linarith only [ha_ge, this]
      have hexp : Real.exp (-γ_ch * ((b + 1 : ℕ) : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
        have harg : -γ_ch * ((b + 1 : ℕ) : ℝ) ≤ -(γ_ch * c_lo / 8) * Real.log (Y : ℝ) := by
          nlinarith only [hb1_ge, hγ_pos]
        exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
      linarith only [hmono, hdev, hch_b, hexp]
    -- Now compare empirical sum on `oddIcc Y` with truncated Abel sum and full ideal sum!
    have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
      rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    set Good : Finset ℕ := (oddIcc Y).filter (fun q => a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b)
    set Bad : Finset ℕ := (oddIcc Y).filter (fun q => ¬ (a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b))
    have hbad_prob : (Bad.card : ℝ) / ((oddIcc Y).card : ℝ) ≤
        (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      have hsub_bad : probOddIcc Y (fun q => ¬ (a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b)) ≤
          probOddIcc Y (fun q => D < (syracuseVals a q).sum) +
          probOddIcc Y (fun q => (syracuseVals (b + 1) q).sum ≤ D) := by
        have h1 : ∀ q ∈ oddIcc Y, ¬ (a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b) →
            D < (syracuseVals a q).sum ∨ (syracuseVals (b + 1) q).sum ≤ D := by
          intro q hq hnot
          have hodd : Odd q := (Finset.mem_filter.mp hq).2
          by_cases h1 : a ≤ syrRenewalCount D q
          · right
            have h2 : b + 1 ≤ syrRenewalCount D q := by omega
            rw [syracuseVals_sum_eq_expSum]; exact (le_syrRenewalCount_iff hodd).mp h2
          · left
            have h2 := mt (le_syrRenewalCount_iff hodd).mpr h1
            rw [syracuseVals_sum_eq_expSum]; omega
        exact le_trans (probOddIcc_mono Y h1) (probOddIcc_or_le Y _ _)
      have htv_a := (abs_le.mp (htv hY2 (le_trans (by omega : a ≤ b + 1) hb1_le_fl) (fun S => D < S))).2
      have htv_b := (abs_le.mp (htv hY2 hb1_le_fl (fun S => S ≤ D))).2
      have hce : (Bad.card : ℝ) / ((oddIcc Y).card : ℝ) =
          probOddIcc Y (fun q => ¬ (a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b)) := by
        unfold probOddIcc; congr 1
        exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
      rw [hce]
      linarith only [hsub_bad, htv_a, htv_b, hch_lo a ha1 le_rfl, hch_hi (b + 1) (Nat.lt_succ_self b)]
    -- Relate `eUnit (θ * compOddCount (D + 1) q)` to `z * z ^ (syrRenewalCount D q)`.
    have hpow_z : ∀ k : ℕ, eUnit (θ * (k : ℝ)) = z ^ k := fun k => by
      induction k with
      | zero => simp [eUnit_zero]
      | succ k ih => rw [pow_succ, ← ih, ← eUnit_add]; congr 1; push_cast; ring
    have havg_eq :
        (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ)) =
        z * ((((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ syrRenewalCount D q) := by
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hodd : Odd q := (Finset.mem_filter.mp hq).2
      have hcnt := (syrRenewalCount_eq_compOddCount_sub_one (t := D) hodd).1
      have hpos_cnt : 1 ≤ compOddCount (D + 1) q := by
        rw [compOddCount_eq_card_odd]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos D), by simpa [compIter_zero] using hodd⟩⟩
      rw [ht_eq, hpow_z, show compOddCount (D + 1) q = syrRenewalCount D q + 1 by omega, pow_succ']
    -- Define the truncated ideal sum `T_id` and compare empirical avg vs `T_id` vs `((1+z)/2)^D`!
    set T_emp : ℂ := z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
      z ^ (m - 1) * ((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D) : ℝ) : ℂ)
    set T_id : ℂ := z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
      z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)
    have hstep1 : ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ syrRenewalCount D q - T_emp‖ ≤
        (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
      have hT_emp_rew : T_emp = (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y,
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0)) := by
        dsimp only [T_emp]
        have hcardC : (((oddIcc Y).card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcard_pos.ne'
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc]
        have h1 : (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ((oddIcc Y).card : ℂ) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          exact one_div_mul_cancel (by exact_mod_cast hcard_pos.ne')
        rw [h1, one_mul]; congr 1
        rw [← Finset.mul_sum, mul_left_comm]; congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, mul_left_comm]; congr 1
        have hfilt_eq : ∑ q ∈ oddIcc Y, (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0) =
            (((@Finset.filter _ (fun q => (syracuseVals m q).sum ≤ D) (Classical.decPred _) (oddIcc Y)).card : ℝ) : ℂ) := by
          rw [Finset.sum_boole]
          congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun q hq => by
            rw [syracuseVals_sum_eq_expSum]; exact le_syrRenewalCount_iff (Finset.mem_filter.mp hq).2)
        rw [hfilt_eq]; unfold probOddIcc
        rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]; ring
      rw [hT_emp_rew, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)]
      rw [← Finset.sum_filter_add_sum_filter_not (oddIcc Y) (fun q => a ≤ syrRenewalCount D q ∧ syrRenewalCount D q ≤ b)]
      have hgood0 : ∑ q ∈ Good, (z ^ syrRenewalCount D q -
            (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
              z ^ (m - 1) * (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0))) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          rcases (Finset.mem_filter.mp hq).2 with ⟨hqa, hqb⟩
          rw [← z_pow_eq_trunc_abel hqa hqb z, sub_self]
      change (1 / ((oddIcc Y).card : ℝ)) * ‖(∑ q ∈ Good, _) + ∑ q ∈ Bad, _‖ ≤ _
      rw [hgood0, zero_add]
      have hbad_pt : ∀ q ∈ Bad,
          ‖z ^ syrRenewalCount D q - (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0))‖ ≤ 2 + 2 * (b - a : ℝ) := by
        intro q _
        have hz1_le : ‖z - 1‖ ≤ 2 := by
          calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [hz_norm, norm_one]; norm_num
        set S_q : ℂ := ∑ m ∈ Finset.Ioc a b, z ^ (m - 1) * (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0)
        have hsum_le : ‖S_q‖ ≤ (b - a : ℝ) := by
          dsimp only [S_q]
          calc _ ≤ ∑ m ∈ Finset.Ioc a b, ‖z ^ (m - 1) * (if m ≤ syrRenewalCount D q then (1 : ℂ) else 0)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Ioc a b, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
                split_ifs <;> simp
            _ = ((b - a : ℕ) : ℝ) := by simp [Nat.card_Ioc]
            _ = (b - a : ℝ) := Nat.cast_sub hab
        calc ‖z ^ syrRenewalCount D q - (z ^ a + (z - 1) * S_q)‖
            ≤ ‖z ^ syrRenewalCount D q‖ + ‖z ^ a + (z - 1) * S_q‖ := norm_sub_le _ _
          _ ≤ 1 + (‖z ^ a‖ + ‖(z - 1) * S_q‖) := by
              rw [norm_pow, hz_norm, one_pow]; exact add_le_add le_rfl (norm_add_le _ _)
          _ = 2 + ‖z - 1‖ * ‖S_q‖ := by rw [norm_pow, hz_norm, one_pow, norm_mul]; ring
          _ ≤ 2 + 2 * (b - a : ℝ) := by
              have := mul_le_mul hz1_le hsum_le (norm_nonneg _) (by norm_num)
              linarith only [this]
      calc (1 / ((oddIcc Y).card : ℝ)) * ‖∑ q ∈ Bad, _‖
          ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ q ∈ Bad, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hcard_pos.le)
        _ ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ _q ∈ Bad, (2 + 2 * (b - a : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_pt) (one_div_nonneg.mpr hcard_pos.le)
        _ = (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hstep2 : ‖T_emp - T_id‖ ≤ 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      dsimp only [T_emp, T_id]
      have hsub_eq :
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * ((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D) : ℝ) : ℂ)) -
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)) =
          (z - 1) * ∑ m ∈ Finset.Ioc a b, z ^ (m - 1) *
            (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D) - syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)) := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun m _ => by rw [Complex.ofReal_sub, mul_sub]
      rw [hsub_eq, norm_mul]
      have hz1 : ‖z - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
      have hsum : ‖∑ m ∈ Finset.Ioc a b, z ^ (m - 1) *
            (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D) - syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ))‖ ≤
          ((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        calc _ ≤ ∑ m ∈ Finset.Ioc a b, ‖z ^ (m - 1) *
              (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D) - syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Ioc a b, (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hm_le : m ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ :=
                le_trans (le_trans (Finset.mem_Ioc.mp hm).2 (Nat.le_succ b)) hb1_le_fl
              exact htv hY2 hm_le (fun S => S ≤ D)
          _ = ((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      calc ‖z - 1‖ * ‖∑ m ∈ Finset.Ioc a b, _‖
          ≤ 2 * (((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
            mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
        _ = 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by ring
    have hstep3 : ‖T_id - (((1 : ℂ) + z) / 2) ^ D‖ ≤
        4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      rw [← ideal_comp_abel_identity D z]
      have hlaw_eq : ∀ m : ℕ, (∑ s ∈ Finset.range (D + 1), (syrSumProb m s : ℂ)) =
          ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ) := fun m => by
        rw [syrSumLaw_le_eq_sum_range, Complex.ofReal_sum]
      simp_rw [hlaw_eq]
      -- Split `Icc 1 D = Icc 1 a ∪ Ioc a b ∪ Ioc b D`!
      have hIcc_split : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.Icc 1 D, f m =
          (∑ m ∈ Finset.Icc 1 a, f m) + (∑ m ∈ Finset.Ioc a b, f m) + (∑ m ∈ Finset.Ioc b D, f m) := by
        intro f
        have hU : Finset.Icc 1 D = Finset.Icc 1 a ∪ Finset.Ioc a b ∪ Finset.Ioc b D := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hd1 : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Icc 1 a ∪ Finset.Ioc a b) (Finset.Ioc b D) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
      have htele_a : (1 : ℂ) + (z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) = z ^ a := by
        have h := (z_pow_eq_trunc_abel (a := 0) (b := a) (N := a) (Nat.zero_le a) le_rfl z).symm
        simp only [pow_zero] at h
        have hset : Finset.Ioc 0 a = Finset.Icc 1 a := by ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hset] at h
        have hcongr : ∑ k ∈ Finset.Icc 1 a, z ^ (k - 1) * (if k ≤ a then (1 : ℂ) else 0) =
            ∑ k ∈ Finset.Icc 1 a, z ^ (k - 1) :=
          Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Icc.mp hk).2]
        rwa [hcongr] at h
      have hdiff_eq : T_id - ((1 : ℂ) + (z - 1) * ∑ m ∈ Finset.Icc 1 D,
            z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)) =
          (z - 1) * (∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ)) -
          (z - 1) * (∑ m ∈ Finset.Ioc b D, z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)) := by
        dsimp only [T_id]
        rw [hIcc_split]
        have hcompl_a : ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) -
            ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ) =
            ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hc := syrSumLaw_add_compl m (fun S => S ≤ D)
          have hcongr : syrSumLaw m (fun S => ¬ S ≤ D) = syrSumLaw m (fun S => D < S) :=
            syrSumLaw_congr m fun S => by omega
          rw [hcongr] at hc
          have hcC : ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ) + ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ) = 1 := by
            exact_mod_cast hc
          linear_combination -z ^ (m - 1) * hcC
        linear_combination -htele_a + (z - 1) * hcompl_a
      rw [hdiff_eq]
      have hz1 : ‖z - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
      have hlo_norm : ‖(z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ)‖ ≤
          2 * (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        rw [norm_mul]
        have hsum : ‖∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ)‖ ≤
            (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Icc 1 a, ‖z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 a, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rcases Finset.mem_Icc.mp hm with ⟨hm1, hma⟩
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_lo m hm1 hma
            _ = (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        calc _ ≤ 2 * ((a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
              mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have hhi_norm : ‖(z - 1) * ∑ m ∈ Finset.Ioc b D, z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)‖ ≤
          2 * ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        rw [norm_mul]
        have hsum : ‖∑ m ∈ Finset.Ioc b D, z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)‖ ≤
            ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Ioc b D, ‖z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Ioc b D, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_hi m (Finset.mem_Ioc.mp hm).1
            _ = ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        calc _ ≤ 2 * (((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
              mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have haDb : (a : ℝ) + ((D - b : ℕ) : ℝ) ≤ (D : ℝ) := by
        have : a + (D - b) ≤ D := by omega
        exact_mod_cast this
      have htri := norm_sub_le
        ((z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ (m - 1) * ((syrSumLaw m (fun S => D < S) : ℝ) : ℂ))
        ((z - 1) * ∑ m ∈ Finset.Ioc b D, z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D) : ℝ) : ℂ))
      have hmul := mul_le_mul_of_nonneg_right haDb (show 0 ≤ 4 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) by positivity)
      linarith only [htri, hlo_norm, hhi_norm, hmul]
    -- Exponential bound on `‖((1 + z) / 2) ^ D‖ = ρ ^ D`.
    have hmain_ρ : ‖(((1 : ℂ) + z) / 2) ^ D‖ ≤ K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [norm_pow, hrho_eq]
      have hρ_exp : ρ ≤ Real.exp (-(1 - ρ)) := by
        have := Real.add_one_le_exp (-(1 - ρ)); linarith only [this]
      have hpow_exp : ρ ^ D ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
        calc ρ ^ D ≤ Real.exp (-(1 - ρ)) ^ D := pow_le_pow_left₀ hρ_nn hρ_exp D
          _ = Real.exp (-(1 - ρ) * (D : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
              apply Real.exp_le_exp.mpr
              dsimp only [η_ρ]
              have : 0 < 1 - ρ := by linarith only [hρ_lt1]
              nlinarith only [hD_ge, this]
      have hdec_b := hρ_dec (Real.log (Y : ℝ)) hlogY_pos
      rw [Real.rpow_neg hlogY_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at hdec_b
      exact le_trans hpow_exp hdec_b
    -- Combine `hstep1`, `hstep2`, `hstep3`, `hmain_ρ`!
    have hD_le_log : (D : ℝ) ≤ c_hi * Real.log (Y : ℝ) :=
      le_trans (Nat.cast_le.mpr (Nat.sub_le t 1)) ht_hi
    have hba_le : (b - a : ℝ) ≤ c_hi * Real.log (Y : ℝ) := by
      have h1 : (b : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hb_le_D
      linarith only [h1, hD_le_log, Nat.cast_nonneg (α := ℝ) a]
    have h2ba_le : 2 + 2 * (b - a : ℝ) ≤ 2 * (c_hi + 2) * Real.log (Y : ℝ) := by
      have h1 : (2 : ℝ) ≤ 4 * Real.log (Y : ℝ) := by linarith only [hL16]
      linarith only [hba_le, h1]
    have hlog_inv : Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) =
        1 / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [Real.rpow_neg hlogY_pos.le, Real.rpow_natCast]
      field_simp [hlogY_pos.ne']
    have htot_avg : ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ))‖ ≤
        K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [havg_eq, norm_mul, hz_norm, one_mul]
      set W_avg : ℂ := (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ syrRenewalCount D q
      have htri : ‖W_avg‖ ≤ ‖W_avg - T_emp‖ + ‖T_emp - T_id‖ + ‖T_id - (((1 : ℂ) + z) / 2) ^ D‖ +
          ‖(((1 : ℂ) + z) / 2) ^ D‖ := by
        have h1 := norm_add_le (W_avg - T_emp) T_emp
        have h2 := norm_add_le (T_emp - T_id) T_id
        have h3 := norm_add_le (T_id - (((1 : ℂ) + z) / 2) ^ D) ((((1 : ℂ) + z) / 2) ^ D)
        rw [sub_add_cancel] at h1 h2 h3; linarith only [h1, h2, h3]
      have hS1 : (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) ≤
          (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        calc _ ≤ (2 * (c_hi + 2) * Real.log (Y : ℝ)) *
              ((2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) :=
              mul_le_mul h2ba_le hbad_prob
                (div_nonneg (Nat.cast_nonneg _) hcard_pos.le)
                (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hchi_pos])) hlogY_pos.le)
          _ = (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) *
              (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hS2 : 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) ≤
          2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have h1 : ((b - a : ℕ) : ℝ) ≤ (c_hi + 2) * Real.log (Y : ℝ) := by
          rw [Nat.cast_sub hab]; linarith only [hba_le, hlogY_pos]
        calc _ ≤ 2 * ((c_hi + 2) * Real.log (Y : ℝ)) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hK_tv.le)
                (Real.rpow_nonneg hlogY_pos.le _)
          _ = 2 * K_tv * (c_hi + 2) * (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hS3 : 4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) ≤
          4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have h1 : (D : ℝ) ≤ (c_hi + 2) * Real.log (Y : ℝ) := by linarith only [hD_le_log, hlogY_pos]
        calc _ ≤ 4 * ((c_hi + 2) * Real.log (Y : ℝ)) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hK_ch.le)
                (Real.rpow_nonneg hlogY_pos.le _)
          _ = 4 * K_ch * (c_hi + 2) * (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hK_ge : K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2) ≤ K := le_max_right _ _
      have hK_div := div_le_div_of_nonneg_right hK_ge (pow_nonneg hlogY_pos.le 4)
      have hsum_num : K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) ≤
          (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have hrew : K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) =
            (K_ρ + 6 * K_tv * (c_hi + 2) + 12 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by
          have h1 : 0 ≤ K_tv * (c_hi + 2) := mul_nonneg hK_tv.le (by linarith only [hchi_pos])
          have h2 : 0 ≤ K_ch * (c_hi + 2) := mul_nonneg hK_ch.le (by linarith only [hchi_pos])
          have hr1 : 6 * K_tv * (c_hi + 2) = 6 * (K_tv * (c_hi + 2)) := by ring
          have hr2 : 16 * K_tv * (c_hi + 2) = 16 * (K_tv * (c_hi + 2)) := by ring
          have hr3 : 12 * K_ch * (c_hi + 2) = 12 * (K_ch * (c_hi + 2)) := by ring
          have hr4 : 32 * K_ch * (c_hi + 2) = 32 * (K_ch * (c_hi + 2)) := by ring
          linarith only [h1, h2, hr1, hr2, hr3, hr4]) (pow_nonneg hlogY_pos.le 4)
      dsimp only [W_avg] at hstep1 htri ⊢
      calc ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ syrRenewalCount D q‖
          ≤ ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ syrRenewalCount D q - T_emp‖ +
              ‖T_emp - T_id‖ + ‖T_id - (((1 : ℂ) + z) / 2) ^ D‖ + ‖(((1 : ℂ) + z) / 2) ^ D‖ := htri
        _ ≤ (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) +
              2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) +
              4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) +
              K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) :=
            add_le_add (add_le_add (add_le_add hstep1 hstep2) hstep3) hmain_ρ
        _ ≤ (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) :=
            add_le_add (add_le_add (add_le_add hS1 hS2) hS3) le_rfl
        _ ≤ (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
            linarith only [hsum_num]
        _ ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := hK_div
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)] at htot_avg
    have hmul := mul_le_mul_of_nonneg_left htot_avg hcard_pos.le
    have hrew : ((oddIcc Y).card : ℝ) * (1 / ((oddIcc Y).card : ℝ) *
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ))‖) =
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ))‖ := by
      rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
    linarith only [hmul, hrew]
  · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
    have htriv : ‖∑ q ∈ oddIcc Y, eUnit (θ * (compOddCount t q : ℝ))‖ ≤ ((oddIcc Y).card : ℝ) := by
      calc _ ≤ ∑ q ∈ oddIcc Y, ‖eUnit _‖ := norm_sum_le _ _
        _ = ((oddIcc Y).card : ℝ) := by simp [eUnit_norm]
    have h1_le : (1 : ℝ) ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [one_le_div (pow_pos hlogY_pos 4)]
      exact le_trans (pow_le_pow_left₀ hlogY_pos.le hlt.le 4) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg (α := ℝ) (oddIcc Y).card)
    linarith only [htriv, hmul]

/-- Reusable antitone lemma for cumulative Syracuse probabilities: if `m₁ ≤ m₂` and `D₂ ≤ D₁`,
then `syrSumLaw m₂ (· ≤ D₂) ≤ syrSumLaw m₁ (· ≤ D₁)`. -/
private theorem syrSumLaw_le_antitone {m₁ m₂ D₁ D₂ : ℕ} (hm : m₁ ≤ m₂) (hD : D₂ ≤ D₁) :
    syrSumLaw m₂ (fun S => S ≤ D₂) ≤ syrSumLaw m₁ (fun S => S ≤ D₁) := by
  have hD_mono : syrSumLaw m₂ (fun S => S ≤ D₂) ≤ syrSumLaw m₂ (fun S => S ≤ D₁) :=
    syrSumLaw_mono m₂ fun S hS => le_trans hS hD
  refine le_trans hD_mono ?_
  have hstep : ∀ n : ℕ, syrSumLaw (n + 1) (fun S => S ≤ D₁) ≤ syrSumLaw n (fun S => S ≤ D₁) := by
    intro n
    rw [syrSumLaw_le_eq_sum_range, syrSumLaw_le_eq_sum_range]
    have hsub : ∀ S : ℕ, syrSumProb (n + 1) S =
        ∑ S₀ ∈ Finset.range (S + 1), syrSumProb n S₀ * syrSumProb 1 (S - S₀) :=
      fun S => syrSumProb_add n 1 S
    simp_rw [hsub]
    have hsw : ∑ S ∈ Finset.range (D₁ + 1), ∑ S₀ ∈ Finset.range (S + 1),
          syrSumProb n S₀ * syrSumProb 1 (S - S₀) =
        ∑ S₀ ∈ Finset.range (D₁ + 1), syrSumProb n S₀ *
          ∑ S ∈ Finset.Ico S₀ (D₁ + 1), syrSumProb 1 (S - S₀) := by
      calc _ = ∑ S ∈ Finset.range (D₁ + 1), ∑ S₀ ∈ Finset.range (D₁ + 1),
            if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_filter]
            have : (Finset.range (D₁ + 1)).filter (fun S₀ => S₀ ≤ S) = Finset.range (S + 1) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_range]
              have := Finset.mem_range.mp hS; omega
            rw [this]
        _ = ∑ S₀ ∈ Finset.range (D₁ + 1), ∑ S ∈ Finset.range (D₁ + 1),
            if S₀ ≤ S then syrSumProb n S₀ * syrSumProb 1 (S - S₀) else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun S₀ _ => ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have : (Finset.range (D₁ + 1)).filter (fun S => S₀ ≤ S) = Finset.Ico S₀ (D₁ + 1) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [this]
    rw [hsw]
    calc _ ≤ ∑ S₀ ∈ Finset.range (D₁ + 1), syrSumProb n S₀ * 1 := by
          refine Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_left ?_ (syrSumProb_nonneg n S₀)
          have hbij : ∑ S ∈ Finset.Ico S₀ (D₁ + 1), syrSumProb 1 (S - S₀) =
              ∑ r ∈ Finset.range (D₁ + 1 - S₀), syrSumProb 1 r := by
            refine Finset.sum_nbij (fun S => S - S₀) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro S hS; rcases Finset.mem_Ico.mp hS with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
            · intro S₁ h1 S₂ h2 heq
              have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; dsimp only at heq; omega
            · intro r hr; have := Finset.mem_range.mp hr
              exact ⟨r + S₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          rw [hbij]; exact sum_syrSumProb_le_one 1 (D₁ + 1 - S₀)
      _ = ∑ S₀ ∈ Finset.range (D₁ + 1), syrSumProb n S₀ := by simp
  have hind : ∀ d : ℕ, syrSumLaw (m₁ + d) (fun S => S ≤ D₁) ≤ syrSumLaw m₁ (fun S => S ≤ D₁) := by
    intro d; induction d with
    | zero => simp
    | succ d ih => exact le_trans (hstep (m₁ + d)) ih
  simpa [Nat.add_sub_of_le hm] using hind (m₂ - m₁)

/-- Monotone complement corollary: if `m₁ ≤ m₂` and `D₂ ≤ D₁`, then
`syrSumLaw m₁ (· > D₁) ≤ syrSumLaw m₂ (· > D₂)`. -/
private theorem syrSumLaw_gt_mono {m₁ m₂ D₁ D₂ : ℕ} (hm : m₁ ≤ m₂) (hD : D₂ ≤ D₁) :
    syrSumLaw m₁ (fun S => D₁ < S) ≤ syrSumLaw m₂ (fun S => D₂ < S) := by
  have hc1 := syrSumLaw_add_compl m₁ (fun S => S ≤ D₁)
  have hc2 := syrSumLaw_add_compl m₂ (fun S => S ≤ D₂)
  have h1 : syrSumLaw m₁ (fun S => ¬ S ≤ D₁) = syrSumLaw m₁ (fun S => D₁ < S) :=
    syrSumLaw_congr m₁ fun _ => by omega
  have h2 : syrSumLaw m₂ (fun S => ¬ S ≤ D₂) = syrSumLaw m₂ (fun S => D₂ < S) :=
    syrSumLaw_congr m₂ fun _ => by omega
  rw [h1] at hc1; rw [h2] at hc2
  linarith only [hc1, hc2, syrSumLaw_le_antitone hm hD]

/-- **`4.82×`-Past-Terras Standard-Collatz `stdOddCount` Exponential Decay on `oddIcc Y`**:
for EVERY `0 < c_lo ≤ c_hi < 3 / log(4/3)` and EVERY `θ : ℝ` with `matInfNorm (stdTransferMat θ ^ 3) < 1`,
there exists `K > 0` such that for ALL `Y ≥ 2` and ALL `t` with `c_lo * log Y ≤ t ≤ c_hi * log Y`:
`‖∑ q ∈ oddIcc Y, eUnit (θ * stdOddCount t q)‖ ≤ |oddIcc Y| * K / (log Y)^4`! -/
private theorem oddIcc_stdOddCount_charfun_past_terras {c_lo c_hi θ : ℝ}
    (hlo : 0 < c_lo) (hle : c_lo ≤ c_hi) (hhi : c_hi < 3 / Real.log (4 / 3 : ℝ))
    (hρ : matInfNorm (stdTransferMat θ ^ 3) < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Y t : ℕ}, 2 ≤ Y → c_lo * Real.log (Y : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c_hi * Real.log (Y : ℝ) →
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ))‖ ≤
          ((oddIcc Y).card : ℝ) * (K / (Real.log (Y : ℝ)) ^ (4 : ℕ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hlo hle
  set z : ℂ := eUnit θ
  have hz_norm : ‖z‖ = 1 := eUnit_norm θ
  set ρ3 : ℝ := matInfNorm (stdTransferMat θ ^ 3)
  have hρ_nn : 0 ≤ ρ3 := matInfNorm_nonneg _
  set c_S : ℝ := (c_hi / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c_hi / 3 < c_S := by
    dsimp only [c_S]
    have : c_hi / 3 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hhi]
    linarith only [this]
  have hcS_pos : 0 < c_S := lt_trans (by linarith only [hlo, hle] : (0 : ℝ) < c_hi / 3) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have : c_hi / 3 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hhi]
    linarith only [this]
  set δ_w : ℝ := min (c_lo / 12) ((c_S - c_hi / 3) / 4)
  have hδw_pos : 0 < δ_w := lt_min (by positivity) (by linarith only [hcS_gt])
  set δ_ch : ℝ := δ_w / (2 * c_S)
  have hδch_pos : 0 < δ_ch := by dsimp only [δ_ch]; positivity
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc 5 (by omega) hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδch_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb 5 (c := γ_ch * c_lo / 12) (by positivity)
  set η_ρ : ℝ := (1 - ρ3) * c_lo / 12
  have hηρ_pos : 0 < η_ρ := by
    dsimp only [η_ρ]
    have : 0 < 1 - ρ3 := by linarith only [hρ]
    positivity
  obtain ⟨K_ρ, hK_ρ, hρ_dec⟩ := exp_neg_mul_le_rpow_neg_jb 4 hηρ_pos
  set L_thr : ℝ := max 24 (max (24 / c_lo) (24 / δ_w))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_thr ^ (4 : ℕ)) (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2))
  refine ⟨K, lt_of_lt_of_le (pow_pos hL_pos 4) (le_max_left _ _), fun {Y t} hY2 ht_lo ht_hi => ?_⟩
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
  · have hL24 : 24 ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_lo : 24 / c_lo ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_δ : 24 / δ_w ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    have hc_lo_L : 24 ≤ c_lo * Real.log (Y : ℝ) := by
      have := (div_le_iff₀ hlo).mp hL_lo; linarith only [this]
    have hδwL : 24 ≤ δ_w * Real.log (Y : ℝ) := by
      have := (div_le_iff₀ hδw_pos).mp hL_δ; linarith only [this]
    have ht_ge24 : 24 ≤ t := by exact_mod_cast le_trans hc_lo_L ht_lo
    set D : ℕ := t - 1
    have ht_eq : t = D + 1 := by omega
    have hD_ge_full : (3 * c_lo / 4) * Real.log (Y : ℝ) ≤ (D : ℝ) := by
      have hD_R : (D : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      have hs : (3 * c_lo / 4) * Real.log (Y : ℝ) = c_lo * Real.log (Y : ℝ) - (c_lo * Real.log (Y : ℝ)) / 4 := by ring
      linarith only [hD_R, ht_lo, hc_lo_L, hs]
    have hD_ge : (c_lo / 2) * Real.log (Y : ℝ) ≤ (D : ℝ) := by
      have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 2 * ((c_lo / 4) * Real.log (Y : ℝ)) := by ring
      have hs2 : (3 * c_lo / 4) * Real.log (Y : ℝ) = 3 * ((c_lo / 4) * Real.log (Y : ℝ)) := by ring
      have hs3 : c_lo * Real.log (Y : ℝ) = 4 * ((c_lo / 4) * Real.log (Y : ℝ)) := by ring
      linarith only [hD_ge_full, hc_lo_L, hs1, hs2, hs3]
    set a : ℕ := ⌊(D : ℝ) / 3 - δ_w * Real.log (Y : ℝ)⌋₊
    set b : ℕ := ⌈(D : ℝ) / 3 + δ_w * Real.log (Y : ℝ)⌉₊
    have ha_ge : (c_lo / 12) * Real.log (Y : ℝ) ≤ (a : ℝ) := by
      have h1 : δ_w * Real.log (Y : ℝ) ≤ (c_lo / 12) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le
      have hfl := Nat.lt_floor_add_one ((D : ℝ) / 3 - δ_w * Real.log (Y : ℝ))
      have hs1 : (3 * c_lo / 4) * Real.log (Y : ℝ) = 9 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
      have hs2 : c_lo * Real.log (Y : ℝ) = 12 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
      linarith only [hD_ge_full, h1, hfl, hc_lo_L, hs1, hs2]
    have ha1 : 1 ≤ a := by
      have hs2 : c_lo * Real.log (Y : ℝ) = 12 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
      exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hc_lo_L, hs2])
    have hab : a ≤ b := by
      have h1 : (a : ℝ) ≤ (D : ℝ) / 3 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
        have := mul_le_mul_of_nonneg_right (min_le_left (c_lo / 12) ((c_S - c_hi / 3) / 4)) hlogY_pos.le
        have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 6 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
        linarith only [hD_ge, this, hs1])
      have h2 : (D : ℝ) / 3 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
      exact_mod_cast (show (a : ℝ) ≤ (b : ℝ) by linarith only [h1, h2, hδwL])
    have hb_le_D : b ≤ D := by
      have h1 : (b : ℝ) < (D : ℝ) / 3 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : δ_w * Real.log (Y : ℝ) ≤ (c_lo / 12) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le
      have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 6 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
      have hs2 : c_lo * Real.log (Y : ℝ) = 12 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
      exact_mod_cast (show (b : ℝ) ≤ (D : ℝ) by linarith only [h1, h2, hD_ge, hc_lo_L, hs1, hs2])
    have hb1_le_fl : b + 1 ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : (b : ℝ) < (D : ℝ) / 3 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : δ_w * Real.log (Y : ℝ) ≤ ((c_S - c_hi / 3) / 4) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hlogY_pos.le
      have h3 : (D : ℝ) ≤ c_hi * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr (Nat.sub_le t 1)) ht_hi
      push_cast; linarith only [h1, h2, h3, hδwL]
    -- Chernoff tail bounds for `syrSumLaw m (· > D - m)` (`m ≤ a`) and `syrSumLaw m (· ≤ D - m)` (`m > b`)!
    have hch_lo : ∀ m : ℕ, 1 ≤ m → m ≤ a →
        syrSumLaw m (fun S => D - m < S) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      intro m hm1 hma
      have hmono : syrSumLaw m (fun S => D - m < S) ≤ syrSumLaw a (fun S => D - a < S) :=
        syrSumLaw_gt_mono hma (Nat.sub_le_sub_left hma D)
      have hdev : syrSumLaw a (fun S => D - a < S) ≤
          syrSumLaw a (fun S => |(S : ℝ) - 2 * (a : ℝ)| ≥ δ_ch * (a : ℝ)) := by
        apply syrSumLaw_mono a
        intro S hS
        have ha_le : (a : ℝ) ≤ (D : ℝ) / 3 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
          have := mul_le_mul_of_nonneg_right (min_le_left (c_lo / 12) ((c_S - c_hi / 3) / 4)) hlogY_pos.le
          linarith only [hD_ge, this])
        have ha_le_cS : (a : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
          le_trans (by exact_mod_cast (show a ≤ b + 1 by omega))
            (le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity)))
        have hδ_bound : δ_ch * (a : ℝ) ≤ 3 * δ_w * Real.log (Y : ℝ) := by
          dsimp only [δ_ch]
          have h1 := mul_le_mul_of_nonneg_left ha_le_cS (show 0 ≤ δ_w / (2 * c_S) by positivity)
          have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
            field_simp [hcS_pos.ne']
          linarith only [h1, h2, hδwL]
        have ha_le_D : a ≤ D := le_trans hab hb_le_D
        have hSR : (D : ℝ) - (a : ℝ) < (S : ℝ) := by
          have : ((D - a : ℕ) : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hS
          rwa [Nat.cast_sub ha_le_D] at this
        have hdiff : 3 * δ_w * Real.log (Y : ℝ) ≤ (S : ℝ) - 2 * (a : ℝ) := by linarith only [ha_le, hSR]
        rw [abs_of_nonneg (by linarith only [hdiff, hδwL])]; linarith only [hdiff, hδ_bound]
      have hch_b := hch ha1
      have hexp : Real.exp (-γ_ch * (a : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
        have harg : -γ_ch * (a : ℝ) ≤ -(γ_ch * c_lo / 12) * Real.log (Y : ℝ) := by nlinarith only [ha_ge, hγ_pos]
        exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
      linarith only [hmono, hdev, hch_b, hexp]
    have hch_hi : ∀ m : ℕ, b < m → m ≤ D →
        syrSumLaw m (fun S => S ≤ D - m) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      intro m hbm hmD
      have hb1_le_D : b + 1 ≤ D := by omega
      have hmono : syrSumLaw m (fun S => S ≤ D - m) ≤ syrSumLaw (b + 1) (fun S => S ≤ D - (b + 1)) :=
        syrSumLaw_le_antitone (by omega) (Nat.sub_le_sub_left (by omega) D)
      have hdev : syrSumLaw (b + 1) (fun S => S ≤ D - (b + 1)) ≤
          syrSumLaw (b + 1) (fun S => |(S : ℝ) - 2 * ((b + 1 : ℕ) : ℝ)| ≥ δ_ch * ((b + 1 : ℕ) : ℝ)) := by
        apply syrSumLaw_mono (b + 1)
        intro S hS
        have hb_ge : (D : ℝ) / 3 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
        have hb1_le : ((b + 1 : ℕ) : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
          le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity))
        have hδ_bound : δ_ch * ((b + 1 : ℕ) : ℝ) ≤ 3 * δ_w * Real.log (Y : ℝ) := by
          dsimp only [δ_ch]
          have h1 := mul_le_mul_of_nonneg_left hb1_le (show 0 ≤ δ_w / (2 * c_S) by positivity)
          have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
            field_simp [hcS_pos.ne']
          linarith only [h1, h2, hδwL]
        have hSR : (S : ℝ) ≤ (D : ℝ) - ((b + 1 : ℕ) : ℝ) := by
          have : (S : ℝ) ≤ ((D - (b + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hS
          rwa [Nat.cast_sub hb1_le_D] at this
        have hdiff : 3 * δ_w * Real.log (Y : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ) - (S : ℝ) := by
          push_cast at hSR ⊢; linarith only [hb_ge, hSR]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδwL])]; linarith only [hdiff, hδ_bound]
      have hch_b := hch (show 1 ≤ b + 1 by omega)
      have hb1_ge : (c_lo / 12) * Real.log (Y : ℝ) ≤ ((b + 1 : ℕ) : ℝ) :=
        le_trans ha_ge (by exact_mod_cast (show a ≤ b + 1 by omega))
      have hexp : Real.exp (-γ_ch * ((b + 1 : ℕ) : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
        have harg : -γ_ch * ((b + 1 : ℕ) : ℝ) ≤ -(γ_ch * c_lo / 12) * Real.log (Y : ℝ) := by
          nlinarith only [hb1_ge, hγ_pos]
        exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
      linarith only [hmono, hdev, hch_b, hexp]
    -- Compare empirical sum on `oddIcc Y` with truncated Abel sum and `ideal_std_abel_identity D θ`!
    have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
      rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    let Nstd : ℕ → ℕ := fun q => stdOddCount (D + 1) q - 1
    have hstd_ge1 : ∀ q ∈ oddIcc Y, 1 ≤ stdOddCount (D + 1) q := fun q hq => by
      have hodd : Odd q := (Finset.mem_filter.mp hq).2
      have hmod : q % 2 = 1 := Nat.odd_iff.mp hodd
      unfold stdOddCount; simp [hmod]
    have hle_Nstd_iff : ∀ q ∈ oddIcc Y, ∀ m : ℕ, m ≤ Nstd q ↔ (syracuseVals m q).sum + m ≤ D := fun q hq m => by
      have hodd : Odd q := (Finset.mem_filter.mp hq).2
      have hge1 := hstd_ge1 q hq
      dsimp only [Nstd]
      rw [show m ≤ stdOddCount (D + 1) q - 1 ↔ m + 1 ≤ stdOddCount (D + 1) q by omega,
        le_stdOddCount_iff_syracuseExpSum hodd, syracuseVals_sum_eq_expSum]
      omega
    set Good : Finset ℕ := (oddIcc Y).filter (fun q => a ≤ Nstd q ∧ Nstd q ≤ b)
    set Bad : Finset ℕ := (oddIcc Y).filter (fun q => ¬ (a ≤ Nstd q ∧ Nstd q ≤ b))
    have hbad_prob : (Bad.card : ℝ) / ((oddIcc Y).card : ℝ) ≤
        (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      have hsub_bad : probOddIcc Y (fun q => ¬ (a ≤ Nstd q ∧ Nstd q ≤ b)) ≤
          probOddIcc Y (fun q => D - a < (syracuseVals a q).sum) +
          probOddIcc Y (fun q => (syracuseVals (b + 1) q).sum + (b + 1) ≤ D) := by
        have h1 : ∀ q ∈ oddIcc Y, ¬ (a ≤ Nstd q ∧ Nstd q ≤ b) →
            D - a < (syracuseVals a q).sum ∨ (syracuseVals (b + 1) q).sum + (b + 1) ≤ D := by
          intro q hq hnot
          by_cases h1 : a ≤ Nstd q
          · right
            have h2 : b + 1 ≤ Nstd q := by omega
            exact (hle_Nstd_iff q hq (b + 1)).mp h2
          · left
            have h2 := mt (hle_Nstd_iff q hq a).mpr h1
            omega
        exact le_trans (probOddIcc_mono Y h1) (probOddIcc_or_le Y _ _)
      have htv_a := (abs_le.mp (htv hY2 (le_trans (by omega : a ≤ b + 1) hb1_le_fl) (fun S => D - a < S))).2
      have htv_b := (abs_le.mp (htv hY2 hb1_le_fl (fun S => S + (b + 1) ≤ D))).2
      have hch_b_rew : syrSumLaw (b + 1) (fun S => S + (b + 1) ≤ D) ≤
          2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
        by_cases hb1D : b + 1 ≤ D
        · have hcongr : syrSumLaw (b + 1) (fun S => S + (b + 1) ≤ D) =
              syrSumLaw (b + 1) (fun S => S ≤ D - (b + 1)) :=
            syrSumLaw_congr (b + 1) fun S => by omega
          rw [hcongr]; exact hch_hi (b + 1) (Nat.lt_succ_self b) hb1D
        · have hcongr : syrSumLaw (b + 1) (fun S => S + (b + 1) ≤ D) = 0 := by
            rw [syrSumLaw_eq_trunc_of_bdd (L := 0) (fun S hS => by omega)]; simp [syrSumLawTrunc]
          rw [hcongr]; positivity
      have hce : (Bad.card : ℝ) / ((oddIcc Y).card : ℝ) =
          probOddIcc Y (fun q => ¬ (a ≤ Nstd q ∧ Nstd q ≤ b)) := by
        unfold probOddIcc; congr 1
        exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
      rw [hce]
      linarith only [hsub_bad, htv_a, htv_b, hch_lo a ha1 le_rfl, hch_b_rew]
    have hpow_z : ∀ k : ℕ, eUnit (θ * (k : ℝ)) = z ^ k := fun k => by
      induction k with
      | zero => simp [eUnit_zero]
      | succ k ih => rw [pow_succ, ← ih, ← eUnit_add]; congr 1; push_cast; ring
    have havg_eq :
        (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ)) =
        z * ((((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ Nstd q) := by
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hge1 := hstd_ge1 q hq
      rw [ht_eq, hpow_z, show stdOddCount (D + 1) q = Nstd q + 1 by dsimp only [Nstd]; omega, pow_succ']
    set T_emp : ℂ := z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
      z ^ (m - 1) * ((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D - m) : ℝ) : ℂ)
    set T_id : ℂ := z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
      z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)
    have hstep1 : ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ Nstd q - T_emp‖ ≤
        (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
      have hT_emp_rew : T_emp = (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y,
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * (if m ≤ Nstd q then (1 : ℂ) else 0)) := by
        dsimp only [T_emp]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc]
        have h1 : (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ((oddIcc Y).card : ℂ) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          exact one_div_mul_cancel (by exact_mod_cast hcard_pos.ne')
        rw [h1, one_mul]; congr 1
        rw [← Finset.mul_sum, mul_left_comm]; congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmD : m ≤ D := le_trans (Finset.mem_Ioc.mp hm).2 hb_le_D
        rw [← Finset.mul_sum, mul_left_comm]; congr 1
        have hfilt_eq : ∑ q ∈ oddIcc Y, (if m ≤ Nstd q then (1 : ℂ) else 0) =
            (((@Finset.filter _ (fun q => (syracuseVals m q).sum ≤ D - m) (Classical.decPred _) (oddIcc Y)).card : ℝ) : ℂ) := by
          rw [Finset.sum_boole]
          congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun q hq => by
            rw [hle_Nstd_iff q hq m]; omega)
        rw [hfilt_eq]; unfold probOddIcc
        rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]; ring
      rw [hT_emp_rew, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)]
      rw [← Finset.sum_filter_add_sum_filter_not (oddIcc Y) (fun q => a ≤ Nstd q ∧ Nstd q ≤ b)]
      have hgood0 : ∑ q ∈ Good, (z ^ Nstd q - (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * (if m ≤ Nstd q then (1 : ℂ) else 0))) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          rcases (Finset.mem_filter.mp hq).2 with ⟨hqa, hqb⟩
          rw [← z_pow_eq_trunc_abel hqa hqb z, sub_self]
      change (1 / ((oddIcc Y).card : ℝ)) * ‖(∑ q ∈ Good, _) + ∑ q ∈ Bad, _‖ ≤ _
      rw [hgood0, zero_add]
      have hbad_pt : ∀ q ∈ Bad,
          ‖z ^ Nstd q - (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * (if m ≤ Nstd q then (1 : ℂ) else 0))‖ ≤ 2 + 2 * (b - a : ℝ) := by
        intro q _
        have hz1 : ‖z - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
        set S_q : ℂ := ∑ m ∈ Finset.Ioc a b, z ^ (m - 1) * (if m ≤ Nstd q then (1 : ℂ) else 0)
        have hsum_le : ‖S_q‖ ≤ (b - a : ℝ) := by
          dsimp only [S_q]
          calc _ ≤ ∑ m ∈ Finset.Ioc a b, ‖z ^ (m - 1) * (if m ≤ Nstd q then (1 : ℂ) else 0)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Ioc a b, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]; split_ifs <;> simp
            _ = ((b - a : ℕ) : ℝ) := by simp [Nat.card_Ioc]
            _ = (b - a : ℝ) := Nat.cast_sub hab
        calc ‖z ^ Nstd q - (z ^ a + (z - 1) * S_q)‖
            ≤ ‖z ^ Nstd q‖ + ‖z ^ a + (z - 1) * S_q‖ := norm_sub_le _ _
          _ ≤ 1 + (‖z ^ a‖ + ‖(z - 1) * S_q‖) := by
              rw [norm_pow, hz_norm, one_pow]; exact add_le_add le_rfl (norm_add_le _ _)
          _ = 2 + ‖z - 1‖ * ‖S_q‖ := by rw [norm_pow, hz_norm, one_pow, norm_mul]; ring
          _ ≤ 2 + 2 * (b - a : ℝ) := by
              have := mul_le_mul hz1 hsum_le (norm_nonneg _) (by norm_num); linarith only [this]
      calc (1 / ((oddIcc Y).card : ℝ)) * ‖∑ q ∈ Bad, _‖
          ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ q ∈ Bad, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hcard_pos.le)
        _ ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ _q ∈ Bad, (2 + 2 * (b - a : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_pt) (one_div_nonneg.mpr hcard_pos.le)
        _ = (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hstep2 : ‖T_emp - T_id‖ ≤ 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      dsimp only [T_emp, T_id]
      have hsub_eq :
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * ((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D - m) : ℝ) : ℂ)) -
          (z ^ a + (z - 1) * ∑ m ∈ Finset.Ioc a b,
            z ^ (m - 1) * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)) =
          (z - 1) * ∑ m ∈ Finset.Ioc a b, z ^ (m - 1) *
            (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D - m) - syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)) := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun m _ => by rw [Complex.ofReal_sub, mul_sub]
      rw [hsub_eq, norm_mul]
      have hz1 : ‖z - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
      have hsum : ‖∑ m ∈ Finset.Ioc a b, z ^ (m - 1) *
            (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D - m) - syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ))‖ ≤
          ((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        calc _ ≤ ∑ m ∈ Finset.Ioc a b, ‖z ^ (m - 1) *
              (((probOddIcc Y (fun q => (syracuseVals m q).sum ≤ D - m) - syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Ioc a b, (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hm_le : m ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ :=
                le_trans (le_trans (Finset.mem_Ioc.mp hm).2 (Nat.le_succ b)) hb1_le_fl
              exact htv hY2 hm_le (fun S => S ≤ D - m)
          _ = ((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      calc ‖z - 1‖ * ‖∑ m ∈ Finset.Ioc a b, _‖
          ≤ 2 * (((b - a : ℕ) : ℝ) * (K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
            mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
        _ = 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by ring
    -- Compare `z * T_id` with `z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1` via `ideal_std_abel_identity D θ`!
    have hstep3 : ‖z * T_id - z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ ≤
        4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) := by
      rw [← ideal_std_abel_identity D θ]
      have hlaw_eq : ∀ m ∈ Finset.Icc 1 D,
          (∑ s ∈ Finset.range (D + 1 - m), (syrSumProb m s : ℂ)) =
            ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ) := fun m hm => by
        have hmD : m ≤ D := (Finset.mem_Icc.mp hm).2
        rw [show D + 1 - m = (D - m) + 1 by omega, syrSumLaw_le_eq_sum_range, Complex.ofReal_sum]
      have hsum_full :
          ∑ m ∈ Finset.Icc 1 D, z ^ m * (∑ s ∈ Finset.range (D + 1 - m), (syrSumProb m s : ℂ)) =
          ∑ m ∈ Finset.Icc 1 D, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun m hm => by rw [hlaw_eq m hm]
      change ‖z * T_id - (z + (z - 1) * ∑ m ∈ Finset.Icc 1 D,
          z ^ m * (∑ s ∈ Finset.range (D + 1 - m), (syrSumProb m s : ℂ)))‖ ≤ _
      rw [hsum_full]
      have hIcc_split : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.Icc 1 D, f m =
          (∑ m ∈ Finset.Icc 1 a, f m) + (∑ m ∈ Finset.Ioc a b, f m) + (∑ m ∈ Finset.Ioc b D, f m) := by
        intro f
        have hU : Finset.Icc 1 D = Finset.Icc 1 a ∪ Finset.Ioc a b ∪ Finset.Ioc b D := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hd1 : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Icc 1 a ∪ Finset.Ioc a b) (Finset.Ioc b D) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
      have htele_a : z + (z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ m = z ^ (a + 1) := by
        have h := (z_pow_eq_trunc_abel (a := 0) (b := a) (N := a) (Nat.zero_le a) le_rfl z).symm
        simp only [pow_zero] at h
        have hset : Finset.Ioc 0 a = Finset.Icc 1 a := by ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hset] at h
        have hcongr : ∑ k ∈ Finset.Icc 1 a, z ^ (k - 1) * (if k ≤ a then (1 : ℂ) else 0) =
            ∑ k ∈ Finset.Icc 1 a, z ^ (k - 1) :=
          Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Icc.mp hk).2]
        rw [hcongr] at h
        have hmul_z : z * ∑ k ∈ Finset.Icc 1 a, z ^ (k - 1) = ∑ k ∈ Finset.Icc 1 a, z ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        rw [pow_succ', ← hmul_z]; linear_combination z * h
      have hzT_eq : z * T_id = z ^ (a + 1) + (z - 1) * ∑ m ∈ Finset.Ioc a b,
          z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ) := by
        dsimp only [T_id]
        rw [mul_add, ← pow_succ', mul_left_comm, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        rw [← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]
      have hdiff_eq : z * T_id - (z + (z - 1) * ∑ m ∈ Finset.Icc 1 D,
            z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)) =
          (z - 1) * (∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ)) -
          (z - 1) * (∑ m ∈ Finset.Ioc b D, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)) := by
        rw [hzT_eq, hIcc_split]
        have hcompl_a : ∑ m ∈ Finset.Icc 1 a, z ^ m -
            ∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ) =
            ∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hc := syrSumLaw_add_compl m (fun S => S ≤ D - m)
          have hcongr : syrSumLaw m (fun S => ¬ S ≤ D - m) = syrSumLaw m (fun S => D - m < S) :=
            syrSumLaw_congr m fun _ => by omega
          rw [hcongr] at hc
          have hcC : ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ) +
              ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
          linear_combination -z ^ m * hcC
        linear_combination -htele_a + (z - 1) * hcompl_a
      rw [hdiff_eq]
      have hz1 : ‖z - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
      have hlo_norm : ‖(z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ)‖ ≤
          2 * (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        rw [norm_mul]
        have hsum : ‖∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ)‖ ≤
            (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Icc 1 a, ‖z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 a, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rcases Finset.mem_Icc.mp hm with ⟨hm1, hma⟩
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_lo m hm1 hma
            _ = (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        calc _ ≤ 2 * ((a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
              mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have hhi_norm : ‖(z - 1) * ∑ m ∈ Finset.Ioc b D, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)‖ ≤
          2 * ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
        rw [norm_mul]
        have hsum : ‖∑ m ∈ Finset.Ioc b D, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)‖ ≤
            ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
          calc _ ≤ ∑ m ∈ Finset.Ioc b D, ‖z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Ioc b D, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rcases Finset.mem_Ioc.mp hm with ⟨hbm, hmD⟩
                rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_hi m hbm hmD
            _ = ((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        calc _ ≤ 2 * (((D - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)))) :=
              mul_le_mul hz1 hsum (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have haDb : (a : ℝ) + ((D - b : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show a + (D - b) ≤ D by omega)
      have htri := norm_sub_le
        ((z - 1) * ∑ m ∈ Finset.Icc 1 a, z ^ m * ((syrSumLaw m (fun S => D - m < S) : ℝ) : ℂ))
        ((z - 1) * ∑ m ∈ Finset.Ioc b D, z ^ m * ((syrSumLaw m (fun S => S ≤ D - m) : ℝ) : ℂ))
      have hmul := mul_le_mul_of_nonneg_right haDb (show 0 ≤ 4 * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) by positivity)
      linarith only [htri, hlo_norm, hhi_norm, hmul]
    -- Exponential bound on `‖z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ ≤ ρ3 ^ (D / 3)`.
    have hmain_ρ : ‖z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ ≤ K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [norm_mul, hz_norm, one_mul]
      have hmv := matInfNorm_mulVec_le (stdTransferMat θ ^ D) ![1, 1] 1
      have h11 : max ‖(![1, 1] : Fin 2 → ℂ) 0‖ ‖(![1, 1] : Fin 2 → ℂ) 1‖ = 1 := by simp
      rw [h11, mul_one] at hmv
      have hpow : ‖(stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ ≤ ρ3 ^ (D / 3) :=
        le_trans hmv (matInfNorm_stdTransferMat_pow_le θ D)
      have hD3_ge : (c_lo / 12) * Real.log (Y : ℝ) ≤ ((D / 3 : ℕ) : ℝ) := by
        have h1 : (D : ℝ) / 3 - 1 ≤ ((D / 3 : ℕ) : ℝ) := by
          have : D < 3 * (D / 3 + 1) := by omega
          have hR : (D : ℝ) < 3 * (((D / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast this
          linarith only [hR]
        have hs1 : (c_lo / 2) * Real.log (Y : ℝ) = 6 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
        have hs2 : c_lo * Real.log (Y : ℝ) = 12 * ((c_lo / 12) * Real.log (Y : ℝ)) := by ring
        linarith only [h1, hD_ge, hc_lo_L, hs1, hs2]
      have hρ_exp : ρ3 ≤ Real.exp (-(1 - ρ3)) := by
        have := Real.add_one_le_exp (-(1 - ρ3)); linarith only [this]
      have hpow_exp : ρ3 ^ (D / 3) ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
        calc ρ3 ^ (D / 3) ≤ Real.exp (-(1 - ρ3)) ^ (D / 3) := pow_le_pow_left₀ hρ_nn hρ_exp _
          _ = Real.exp (-(1 - ρ3) * ((D / 3 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
              apply Real.exp_le_exp.mpr
              dsimp only [η_ρ]
              have : 0 < 1 - ρ3 := by linarith only [hρ]
              nlinarith only [hD3_ge, this]
      have hdec_b := hρ_dec (Real.log (Y : ℝ)) hlogY_pos
      rw [Real.rpow_neg hlogY_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at hdec_b
      exact le_trans hpow (le_trans hpow_exp hdec_b)
    -- Combine all four pieces!
    have hD_le_log : (D : ℝ) ≤ c_hi * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr (Nat.sub_le t 1)) ht_hi
    have hba_le : (b - a : ℝ) ≤ c_hi * Real.log (Y : ℝ) := by
      have h1 : (b : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hb_le_D
      linarith only [h1, hD_le_log, Nat.cast_nonneg (α := ℝ) a]
    have h2ba_le : 2 + 2 * (b - a : ℝ) ≤ 2 * (c_hi + 2) * Real.log (Y : ℝ) := by
      have h1 : (2 : ℝ) ≤ 4 * Real.log (Y : ℝ) := by linarith only [hL24]
      linarith only [hba_le, h1]
    have hlog_inv : Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) =
        1 / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [Real.rpow_neg hlogY_pos.le, Real.rpow_natCast]; field_simp [hlogY_pos.ne']
    have htot_avg : ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ))‖ ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [havg_eq]
      set W_avg : ℂ := (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ Nstd q
      have htri : ‖z * W_avg‖ ≤ ‖W_avg - T_emp‖ + ‖T_emp - T_id‖ +
          ‖z * T_id - z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ + ‖z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ := by
        have h1 := norm_add_le (z * W_avg - z * T_emp) (z * T_emp)
        have h2 := norm_add_le (z * T_emp - z * T_id) (z * T_id)
        have h3 := norm_add_le (z * T_id - z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1)
          (z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1)
        rw [sub_add_cancel] at h1 h2 h3
        have h1' : ‖z * W_avg - z * T_emp‖ = ‖W_avg - T_emp‖ := by rw [← mul_sub, norm_mul, hz_norm, one_mul]
        have h2' : ‖z * T_emp - z * T_id‖ = ‖T_emp - T_id‖ := by rw [← mul_sub, norm_mul, hz_norm, one_mul]
        linarith only [h1, h2, h3, h1', h2']
      have hS1 : (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) ≤
          (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        calc _ ≤ (2 * (c_hi + 2) * Real.log (Y : ℝ)) *
              ((2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) :=
              mul_le_mul h2ba_le hbad_prob
                (div_nonneg (Nat.cast_nonneg _) hcard_pos.le)
                (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hchi_pos])) hlogY_pos.le)
          _ = (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) *
              (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hS2 : 2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) ≤
          2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have h1 : ((b - a : ℕ) : ℝ) ≤ (c_hi + 2) * Real.log (Y : ℝ) := by
          rw [Nat.cast_sub hab]; linarith only [hba_le, hlogY_pos]
        calc _ ≤ 2 * ((c_hi + 2) * Real.log (Y : ℝ)) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hK_tv.le)
                (Real.rpow_nonneg hlogY_pos.le _)
          _ = 2 * K_tv * (c_hi + 2) * (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hS3 : 4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) ≤
          4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have h1 : (D : ℝ) ≤ (c_hi + 2) * Real.log (Y : ℝ) := by linarith only [hD_le_log, hlogY_pos]
        calc _ ≤ 4 * ((c_hi + 2) * Real.log (Y : ℝ)) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hK_ch.le)
                (Real.rpow_nonneg hlogY_pos.le _)
          _ = 4 * K_ch * (c_hi + 2) * (Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hlog_inv]; ring
      have hK_ge : K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2) ≤ K := le_max_right _ _
      have hK_div := div_le_div_of_nonneg_right hK_ge (pow_nonneg hlogY_pos.le 4)
      have hsum_num : K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
          4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) ≤
          (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have hrew : K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
            4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) =
            (K_ρ + 6 * K_tv * (c_hi + 2) + 12 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by
          have h1 : 0 ≤ K_tv * (c_hi + 2) := mul_nonneg hK_tv.le (by linarith only [hchi_pos])
          have h2 : 0 ≤ K_ch * (c_hi + 2) := mul_nonneg hK_ch.le (by linarith only [hchi_pos])
          have hr1 : 6 * K_tv * (c_hi + 2) = 6 * (K_tv * (c_hi + 2)) := by ring
          have hr2 : 16 * K_tv * (c_hi + 2) = 16 * (K_tv * (c_hi + 2)) := by ring
          have hr3 : 12 * K_ch * (c_hi + 2) = 12 * (K_ch * (c_hi + 2)) := by ring
          have hr4 : 32 * K_ch * (c_hi + 2) = 32 * (K_ch * (c_hi + 2)) := by ring
          linarith only [h1, h2, hr1, hr2, hr3, hr4]) (pow_nonneg hlogY_pos.le 4)
      dsimp only [W_avg] at hstep1 htri ⊢
      calc ‖z * ((((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ Nstd q)‖
          ≤ ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y, z ^ Nstd q - T_emp‖ +
              ‖T_emp - T_id‖ + ‖z * T_id - z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ +
              ‖z * (stdTransferMat θ ^ D *ᵥ ![1, 1]) 1‖ := htri
        _ ≤ (2 + 2 * (b - a : ℝ)) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) +
              2 * ((b - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) +
              4 * (D : ℝ) * K_ch * (Real.log (Y : ℝ)) ^ (-((5 : ℕ) : ℝ)) +
              K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) :=
            add_le_add (add_le_add (add_le_add hstep1 hstep2) hstep3) hmain_ρ
        _ ≤ (4 * K_tv * (c_hi + 2) + 8 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              2 * K_tv * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              4 * K_ch * (c_hi + 2) / (Real.log (Y : ℝ)) ^ (4 : ℕ) +
              K_ρ / (Real.log (Y : ℝ)) ^ (4 : ℕ) :=
            add_le_add (add_le_add (add_le_add hS1 hS2) hS3) le_rfl
        _ ≤ (K_ρ + 16 * K_tv * (c_hi + 2) + 32 * K_ch * (c_hi + 2)) / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
            linarith only [hsum_num]
        _ ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := hK_div
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)] at htot_avg
    have hmul := mul_le_mul_of_nonneg_left htot_avg hcard_pos.le
    have hrew : ((oddIcc Y).card : ℝ) * (1 / ((oddIcc Y).card : ℝ) *
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ))‖) =
        ‖∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ))‖ := by
      rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
    linarith only [hmul, hrew]
  · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
    have htriv : ‖∑ q ∈ oddIcc Y, eUnit (θ * (stdOddCount t q : ℝ))‖ ≤ ((oddIcc Y).card : ℝ) := by
      calc _ ≤ ∑ q ∈ oddIcc Y, ‖eUnit _‖ := norm_sum_le _ _
        _ = ((oddIcc Y).card : ℝ) := by simp [eUnit_norm]
    have h1_le : (1 : ℝ) ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
      rw [one_le_div (pow_pos hlogY_pos 4)]
      exact le_trans (pow_le_pow_left₀ hlogY_pos.le hlt.le 4) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg (α := ℝ) (oddIcc Y).card)
    linarith only [htriv, hmul]

/-! ### 3.5 Full `4.82×`-Past-Terras Weyl Vanishing for `T^k` and `C^k` -/

/-- **Part 3(a) — `4.82×`-Past-Terras Compressed-Collatz Weyl Vanishing (`0 < c < 2 / log(4/3)`)**:
for EVERY `B ≥ 2` with `¬ ∃ m ≥ 1, B = 3^m`, EVERY `0 < c < 2 / log(4/3)`, EVERY `k : ℕ → ℕ` with
`k X → ∞` and `k X ≤ ⌊c * log X⌋₊` eventually, and EVERY `h ≠ 0`:
`compEnsembleWeyl (Finset.Icc 1 X) B (k X) h → 0`! -/
theorem comp_ensemble_weyl_past_terras {B : ℕ} (hB : 2 ≤ B)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {h : ℤ} (hh : h ≠ 0) :
    Filter.Tendsto (fun X : ℕ => compEnsembleWeyl (Finset.Icc 1 X) B (k X) h)
      Filter.atTop (nhds 0) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcos_lt : |Real.cos (Real.pi * ((h : ℝ) * logBase B 3))| < 1 := by
    rw [← compCharFun_norm_eq_abs_cos]
    exact (compCharFun_all_lt_one_iff_not_pow_three hB).mpr hnot3 h hh
  -- Small regime (`k X ≤ ⌊(1/2) * logBase 2 X⌋₊`) from `EnsembleBenfordLaw.comp_ensemble_weyl_Icc_quant`.
  obtain ⟨C_sm, hC_sm, hsm⟩ := comp_ensemble_weyl_Icc_quant hB (ε := 1 / 2) (by norm_num) (by norm_num)
  -- Large regime (`k X > ⌊(1/2) * logBase 2 X⌋₊` up to `⌊c * log X⌋₊`).
  set c_hi' : ℝ := max (1 / (2 * Real.log 2)) ((c + 2 / Real.log (4 / 3 : ℝ)) / 2)
  have hc_hi'_lt : c_hi' < 2 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_hi']; refine max_lt ?_ (by linarith only [hclt])
    have h43 : Real.log (4 / 3 : ℝ) < 1 / 3 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ) ≠ 1)
      linarith only [this]
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) hlog43_pos]; nlinarith only [h43, hlog2_gt]
  set c_lo' : ℝ := 1 / (8 * Real.log 2)
  have hclo'_pos : 0 < c_lo' := by dsimp only [c_lo']; positivity
  have hclo'_le : c_lo' ≤ c_hi' := le_trans (by
    dsimp only [c_lo']
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog2])) (le_max_left _ _)
  set c_ext : ℝ := (c_hi' + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hcext_gt : c_hi' < c_ext := by dsimp only [c_ext]; linarith only [hc_hi'_lt]
  have hcext_pos : 0 < c_ext := lt_trans (lt_of_lt_of_le hclo'_pos hclo'_le) hcext_gt
  have hcext_lt : c_ext < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c_ext]; linarith only [hc_hi'_lt]
  set η : ℝ := min (1 / 2) (1 - c_hi' / c_ext)
  have hη0 : 0 < η := lt_min (by norm_num) (by rw [sub_pos, div_lt_one hcext_pos]; exact hcext_gt)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη1]
  obtain ⟨K_char, hK_char, hchar⟩ := oddIcc_compOddCount_charfun_past_terras hclo'_pos
    (le_trans hclo'_le hcext_gt.le) hcext_lt hcos_lt
  obtain ⟨ε_lin, K_odd, hε_pos, hK_odd, hodd⟩ := probOddIcc_compIter_log_approx 1 le_rfl hcext_pos hcext_lt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
  set α : ℝ := (h : ℝ) / Real.log (B : ℝ)
  set K_lin_sh : ℝ := 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp + 2 * K_odd
  set K_shell : ℝ := 16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ) + K_lin_sh
  set K_tot : ℝ := 2 + K_shell / (1 - η / 2)
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot, K_shell, K_lin_sh]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For small `k`: pick `M₀` so `|cos|^M₀ < ε / 2`.
  have hρ_tend : Filter.Tendsto (fun n : ℕ => |Real.cos (Real.pi * ((h : ℝ) * logBase B 3))| ^ n)
      Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hcos_lt
  rcases Metric.tendsto_atTop.mp hρ_tend (ε / 2) (half_pos hε) with ⟨M₀, hM₀⟩
  rcases Filter.eventually_atTop.mp ((hk_top.eventually (Filter.eventually_ge_atTop M₀)).and hk_le) with ⟨X₁, hX₁⟩
  set L_thr : ℝ := max 800 (max ((32 / η) ^ (2 : ℕ))
    (max (64 * Real.log 2) (max (2 * C_sm * ((|h| : ℝ) + 1) / ε + 1) (K_tot / ε + 1))))
  set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [Nat.le_ceil (Real.exp L_thr), hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL800 : 800 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
  have hLη : (32 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
  have hL64 : 64 * Real.log 2 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt.le
  have hLsm : 2 * C_sm * ((|h| : ℝ) + 1) / ε < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : 2 * C_sm * ((|h| : ℝ) + 1) / ε + 1 ≤ L_thr :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h1]) hlog_gt
  have hLtot : K_tot / ε < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : K_tot / ε + 1 ≤ L_thr :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h1]) hlog_gt
  rw [dist_zero_right]
  by_cases hk_sm : k X ≤ ⌊(1 - (1 / 2 : ℝ)) * logBase 2 (X : ℝ)⌋₊
  · have hq := hsm (by omega : 2 ≤ X) hk_sm h hh
    have hm1 : |Real.cos (Real.pi * ((h : ℝ) * logBase B 3))| ^ k X < ε / 2 := by
      have := hM₀ (k X) (hX₁ X hX1).1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)] at this
    have hm2 : C_sm * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hlogX_pos]
      have := (div_lt_iff₀ hε).mp hLsm; linarith only [this]
    linarith only [hq, hm1, hm2]
  · -- Large regime: `(1 / 2) * logBase 2 X < k X ≤ c * log X`!
    have hk_gt_half : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) - 1 < (k X : ℝ) := by
      have h1 : ⌊(1 - (1 / 2 : ℝ)) * logBase 2 (X : ℝ)⌋₊ < k X := not_le.mp hk_sm
      have h2 := Nat.lt_floor_add_one ((1 - (1 / 2 : ℝ)) * logBase 2 (X : ℝ))
      have h3 : (⌊(1 - (1 / 2 : ℝ)) * logBase 2 (X : ℝ)⌋₊ : ℝ) + 1 ≤ (k X : ℝ) := by exact_mod_cast h1
      have hrew : (1 - (1 / 2 : ℝ)) * logBase 2 (X : ℝ) = (1 / (2 * Real.log 2)) * Real.log (X : ℝ) := by
        unfold logBase; rw [Nat.cast_ofNat]; ring
      linarith only [h2, h3, hrew]
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right h1 hlog2
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    have hV_le_k : (V : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) / 8 := by
        have ha := Real.log_le_sub_one_of_pos (show 0 < Real.log (X : ℝ) / 16 by positivity)
        rw [Real.log_div hlogX_pos.ne' (by norm_num)] at ha
        have hlog16 : Real.log 16 ≤ 4 := by
          have h16e : (16 : ℝ) < Real.exp 4 := by
            have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
          exact (Real.log_lt_log (by norm_num) h16e).le.trans (le_of_eq (Real.log_exp 4))
        linarith only [ha, hlog16, hL800]
      have h3 : Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
        rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = (Real.log (X : ℝ) / 8) / Real.log 2 by ring]
        exact div_le_div_of_nonneg_right h2 hlog2.le
      have h4 : (1 : ℝ) ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
        rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (8 * Real.log 2) by ring,
          one_le_div (by positivity)]
        linarith only [hL64, hlog2]
      have h84 : (1 / (8 * Real.log 2)) * Real.log (X : ℝ) + (1 / (8 * Real.log 2)) * Real.log (X : ℝ) =
          (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by ring
      linarith only [h1, h3, h4, h84]
    have hLη64 : 64 / η ^ 2 ≤ Real.log (X : ℝ) := by
      have : 64 / η ^ 2 ≤ (32 / η) ^ (2 : ℕ) := by rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
      linarith only [this, hLη]
    -- Bound each `2^v`-shell (`v < V`) using `oddIcc_linear_phase_weyl_bound` + `oddIcc_compOddCount_charfun_past_terras`!
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), eUnit ((h : ℝ) * logBase B (compIter (k X) (2 ^ v * q) : ℝ))‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 (by linarith only [hL800]) hLη64 h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      have hlogY_le_X : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hY_pos (by exact_mod_cast Nat.div_le_self X (2 ^ v))
      have hvk : v ≤ k X := by
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (le_of_lt hv)
        have h1 : (1 : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by
          rw [show (1 / (4 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (4 * Real.log 2) by ring,
            one_le_div (by positivity)]
          linarith only [hL64, hlog2]
        have h24 : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) =
            (1 / (4 * Real.log 2)) * Real.log (X : ℝ) + (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by ring
        exact_mod_cast (show (v : ℝ) ≤ (k X : ℝ) by linarith only [hvR, hV_le_k, hk_gt_half, h1, h24])
      set t : ℕ := k X - v
      have ht_lo_Y : c_lo' * Real.log (Y : ℝ) ≤ (t : ℝ) := by
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (le_of_lt hv)
        have htR : (t : ℝ) = (k X : ℝ) - (v : ℝ) := Nat.cast_sub hvk
        have h1 : (1 : ℝ) ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
          rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (8 * Real.log 2) by ring,
            one_le_div (by positivity)]
          linarith only [hL64, hlog2]
        have h2 : c_lo' * Real.log (X : ℝ) ≤ (t : ℝ) := by
          dsimp only [c_lo']
          have h248 : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) - (1 / (4 * Real.log 2)) * Real.log (X : ℝ) =
              (1 / (8 * Real.log 2)) * Real.log (X : ℝ) + (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by ring
          linarith only [htR, hk_gt_half, hvR, hV_le_k, h1, h248]
        exact le_trans (mul_le_mul_of_nonneg_left hlogY_le_X hclo'_pos.le) h2
      have ht_hi_Y : (t : ℝ) ≤ c_ext * Real.log (Y : ℝ) := by
        have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr (hX₁ X hX1).2) (Nat.floor_le (by positivity))
        have hc_le_hi : c ≤ c_hi' := le_trans (by linarith only [hclt]) (le_max_right _ _)
        have hcc' : c_hi' ≤ c_ext * (1 - η / 2) := by
          have hη_le : η ≤ 1 - c_hi' / c_ext := min_le_right _ _
          have h1 : 1 - (1 - c_hi' / c_ext) / 2 ≤ 1 - η / 2 := by linarith only [hη_le]
          have h2 : c_ext * (1 - (1 - c_hi' / c_ext) / 2) = (c_ext + c_hi') / 2 := by field_simp [hcext_pos.ne']; ring
          have h3 := mul_le_mul_of_nonneg_left h1 hcext_pos.le
          linarith only [h2, h3, hcext_gt]
        calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ ≤ c_hi' * Real.log (X : ℝ) := le_trans hkR (mul_le_mul_of_nonneg_right hc_le_hi hlogX_pos.le)
          _ ≤ (c_ext * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
          _ = c_ext * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c_ext * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hcext_pos.le
      have ht_fl_Y : t ≤ ⌊c_ext * Real.log (Y : ℝ)⌋₊ := Nat.le_floor ht_hi_Y
      -- Step A: Replace `compIter t q` with its linearized phase!
      let linPhase : ℕ → ℝ := fun q =>
        α * Real.log (q : ℝ) + ((h : ℝ) * logBase B 3) * (compOddCount t q : ℝ)
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      set Bad : Finset ℕ := (oddIcc Y).filter (fun q =>
        (Y : ℝ) ^ (-ε_lin) < Real.log (compIter t q : ℝ) -
          (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2))
      have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
        have hb := hodd hY2 ht_fl_Y
        unfold probOddIcc at hb
        rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
        have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun q =>
            (Y : ℝ) ^ (-ε_lin) < Real.log (compIter t q : ℝ) -
              (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
          congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
        rw [hce]; linarith only [hb]
      have hlin_err :
          ‖∑ q ∈ oddIcc Y, (eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) -
              eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q))‖ ≤
            ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
        have hpt : ∀ q ∈ oddIcc Y,
            ‖eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) -
              eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)‖ ≤
              if q ∈ Bad then (2 : ℝ) else 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by
          intro q hq
          by_cases hqb : q ∈ Bad
          · simp only [hqb, ↓reduceIte]
            calc _ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          · simp only [hqb, ↓reduceIte]
            have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
            have hge := log_compIter_ge_linear_of_odd (t := t) hq_odd
            have hle : Real.log (compIter t q : ℝ) -
                (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2) ≤ (Y : ℝ) ^ (-ε_lin) := by
              by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, not_le.mp hgt⟩)
            have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
              rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
              have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
              rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
            rw [← eUnit_add]
            have hdiff : (h : ℝ) * logBase B (compIter t q : ℝ) -
                (-((h : ℝ) * (t : ℝ) * logBase B 2) + linPhase q) =
                (h : ℝ) * (Real.log (compIter t q : ℝ) -
                  (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) / Real.log (B : ℝ) := by
              dsimp only [linPhase, α]; unfold logBase; field_simp [hlogB.ne']; ring
            calc ‖eUnit _ - eUnit _‖
                ≤ 2 * Real.pi * |(h : ℝ) * logBase B (compIter t q : ℝ) -
                    (-((h : ℝ) * (t : ℝ) * logBase B 2) + linPhase q)| := norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) *
                    (Real.log (compIter t q : ℝ) -
                      (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) := by
                  have hge_nn : 0 ≤ Real.log (compIter t q : ℝ) -
                      (Real.log (q : ℝ) + (compOddCount t q : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2) := by
                    linarith only [hge]
                  rw [hdiff, abs_div, abs_of_pos hlogB, abs_mul, abs_of_nonneg hge_nn]
                  ring
              _ ≤ 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * (K_exp / Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hle hY_dec) (by positivity)
              _ = 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
        calc _ ≤ ∑ q ∈ oddIcc Y, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad then (2 : ℝ) else
                2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt
          _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad then (2 : ℝ) else 0) +
                2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              refine Finset.sum_le_sum fun _ _ => ?_
              have hnn : 0 ≤ 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
              split_ifs <;> linarith only [hnn]
          _ = 2 * (Bad.card : ℝ) + ((oddIcc Y).card : ℝ) *
                (2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
              have hrew : ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) =
                  2 * (((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                    ((oddIcc Y).card : ℝ) * (2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                dsimp only [K_lin_sh]; ring
              linarith only [hbad_card, hrew]
      -- Step B: Apply `oddIcc_linear_phase_weyl_bound` to `linPhase` on `oddIcc Y`!
      have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by
        have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
        nlinarith only [hlogY_lo, h1m, hL800]
      have hlogY_η : (16 / η) ^ (2 : ℕ) ≤ Real.log (Y : ℝ) := by
        have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
        have hsq : (16 / η) ^ (2 : ℕ) = (1 / 4 : ℝ) * (32 / η) ^ (2 : ℕ) := by ring
        nlinarith only [hlogY_lo, h1m, hLη, hsq]
      have hmain_lin : ‖∑ q ∈ oddIcc Y, eUnit (linPhase q)‖ ≤
          ((oddIcc Y).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
        refine oddIcc_linear_phase_weyl_bound hlogY_400 hη0 hη1 hlogY_η hK_char.le ?_
        intro Y' hY'2 hY'le hlogY'
        have hlogY'_le : Real.log (Y' : ℝ) ≤ Real.log (Y : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hY'le)
        have ht_lo' : c_lo' * Real.log (Y' : ℝ) ≤ (t : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlogY'_le hclo'_pos.le) ht_lo_Y
        have ht_hi' : (t : ℝ) ≤ c_ext * Real.log (Y' : ℝ) := by
          -- Careful: `t ≤ c_hi' * log X ≤ c_ext * (1 - η/2)^2 * log X`? Use `(1 - η/2) * log Y ≥ (1 - η) * log X`!
          have hlogY'_X : (1 - η) * Real.log (X : ℝ) ≤ Real.log (Y' : ℝ) := by
            have h1 : (1 - η / 2) ^ 2 ≥ 1 - η := by nlinarith only [sq_nonneg η]
            have h2 := mul_le_mul_of_nonneg_left hlogY_lo h1mη_pos.le
            nlinarith only [hlogY', h2, h1, hlogX_pos]
          have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr (hX₁ X hX1).2) (Nat.floor_le (by positivity))
          have hc_le_hi : c ≤ c_hi' := le_trans (by linarith only [hclt]) (le_max_right _ _)
          have hcc' : c_hi' ≤ c_ext * (1 - η) := by
            have hη_le : η ≤ 1 - c_hi' / c_ext := min_le_right _ _
            have h1 : c_hi' / c_ext ≤ 1 - η := by linarith only [hη_le]
            have := mul_le_mul_of_nonneg_left h1 hcext_pos.le
            rwa [mul_div_cancel₀ _ hcext_pos.ne'] at this
          calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
            _ ≤ c_hi' * Real.log (X : ℝ) := le_trans hkR (mul_le_mul_of_nonneg_right hc_le_hi hlogX_pos.le)
            _ ≤ (c_ext * (1 - η)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
            _ = c_ext * ((1 - η) * Real.log (X : ℝ)) := by ring
            _ ≤ c_ext * Real.log (Y' : ℝ) := mul_le_mul_of_nonneg_left hlogY'_X hcext_pos.le
        exact hchar hY'2 ht_lo' ht_hi'
      -- Combine Steps A + B and transfer `log Y` to `log X`!
      have hcomp_rew : ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (compIter (k X) (2 ^ v * q) : ℝ)) =
          ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) :=
        Finset.sum_congr rfl fun q _ => by
          rw [show k X = t + v by omega, compIter_add, compIter_two_pow_mul_jb]
      rw [hcomp_rew]
      have htri := norm_add_le
        (∑ q ∈ oddIcc Y, (eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) -
          eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)))
        (∑ q ∈ oddIcc Y, eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q))
      rw [← Finset.sum_add_distrib] at htri
      have hsimp : ∑ q ∈ oddIcc Y, ((eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) -
            eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)) +
          eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)) =
          ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (compIter t q : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => sub_add_cancel _ _
      rw [hsimp, ← Finset.mul_sum, norm_mul, eUnit_norm, one_mul] at htri
      have hcomb_Y : ‖∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (compIter t q : ℝ))‖ ≤
          ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) := by
        have hrew : ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) =
            ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) +
            ((oddIcc Y).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
          dsimp only [K_shell]; ring
        linarith only [htri, hlin_err, hmain_lin, hrew]
      have hdiv_le : K_shell / Real.log (Y : ℝ) ≤ K_shell / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by dsimp only [K_shell, K_lin_sh]; positivity)
          (mul_pos h1mη_pos hlogX_pos) hlogY_lo
      exact le_trans hcomb_Y (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
    -- Sum over `v < V` shells + `v ≥ V` tail!
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    unfold compEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [sum_Icc_twoVal_decomp X V]
    have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v),
          eUnit ((h : ℝ) * logBase B (compIter (k X) (2 ^ v * q) : ℝ))‖ ≤
        (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), _‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
        _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_shells (by dsimp only [K_shell, K_lin_sh]; positivity)
    have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V),
          eUnit ((h : ℝ) * logBase B (compIter (k X) n : ℝ))‖ ≤ (X : ℝ) / Real.log (X : ℝ) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖eUnit _‖ := norm_sum_le _ _
        _ = (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by simp [eUnit_norm]
        _ ≤ (X : ℝ) / Real.log (X : ℝ) := hcard_hi
    have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) +
        (X : ℝ) / Real.log (X : ℝ)) ≤ K_tot / Real.log (X : ℝ) := by
      dsimp only [K_tot]
      have h1 : (1 / (X : ℝ)) * ((X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) +
          (X : ℝ) / Real.log (X : ℝ)) = (1 + K_shell / (1 - η / 2)) / Real.log (X : ℝ) := by
        field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith only) hlogX_pos.le
    have hltε : K_tot / Real.log (X : ℝ) < ε :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hε).mp hLtot; linarith only [this])
    linarith only [hm, hrew, hltε]

/-- **Part 3(b) — `4.82×`-Past-Terras Standard-Collatz Weyl Vanishing (`0 < c < 3 / log(4/3)`)**:
for EVERY `B ≥ 2` with `¬ ∃ m ≥ 1, B = 6^m`, EVERY `0 < c < 3 / log(4/3)`, EVERY `k : ℕ → ℕ` with
`k X → ∞` and `k X ≤ ⌊c * log X⌋₊` eventually, and EVERY `h ≠ 0`:
`stdEnsembleWeyl (Finset.Icc 1 X) B (k X) h → 0`! -/
theorem std_ensemble_weyl_past_terras {B : ℕ} (hB : 2 ≤ B)
    (hnot6 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {h : ℤ} (hh : h ≠ 0) :
    Filter.Tendsto (fun X : ℕ => stdEnsembleWeyl (Finset.Icc 1 X) B (k X) h)
      Filter.atTop (nhds 0) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ_lt : matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3) < 1 :=
    (stdTransferMat_all_lt_one_iff_not_pow_six hB).mpr hnot6 h hh
  obtain ⟨C_sm, hC_sm, hsm⟩ := std_ensemble_weyl_Icc_small hB
  set c_hi' : ℝ := max (1 / (2 * Real.log 2)) ((c + 3 / Real.log (4 / 3 : ℝ)) / 2)
  have hc_hi'_lt : c_hi' < 3 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_hi']; refine max_lt ?_ (by linarith only [hclt])
    have h43 : Real.log (4 / 3 : ℝ) < 1 / 3 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ) ≠ 1)
      linarith only [this]
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) hlog43_pos]; nlinarith only [h43, hlog2_gt]
  set c_lo' : ℝ := 1 / (8 * Real.log 2)
  have hclo'_pos : 0 < c_lo' := by dsimp only [c_lo']; positivity
  have hclo'_le : c_lo' ≤ c_hi' := le_trans (by
    dsimp only [c_lo']
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog2])) (le_max_left _ _)
  set c_ext : ℝ := (c_hi' + 3 / Real.log (4 / 3 : ℝ)) / 2
  have hcext_gt : c_hi' < c_ext := by dsimp only [c_ext]; linarith only [hc_hi'_lt]
  have hcext_pos : 0 < c_ext := lt_trans (lt_of_lt_of_le hclo'_pos hclo'_le) hcext_gt
  have hcext_lt : c_ext < 3 / Real.log (4 / 3 : ℝ) := by dsimp only [c_ext]; linarith only [hc_hi'_lt]
  set η : ℝ := min (1 / 2) (1 - c_hi' / c_ext)
  have hη0 : 0 < η := lt_min (by norm_num) (by rw [sub_pos, div_lt_one hcext_pos]; exact hcext_gt)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη1]
  obtain ⟨K_char, hK_char, hchar⟩ := oddIcc_stdOddCount_charfun_past_terras hclo'_pos
    (le_trans hclo'_le hcext_gt.le) hcext_lt hρ_lt
  obtain ⟨ε_lin, K_odd, hε_pos, hK_odd, hodd⟩ := probOddIcc_collatzIter_log_approx 1 le_rfl hcext_pos hcext_lt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
  set α : ℝ := (h : ℝ) / Real.log (B : ℝ)
  set K_lin_sh : ℝ := 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp + 2 * K_odd
  set K_shell : ℝ := 16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ) + K_lin_sh
  set K_tot : ℝ := 2 + K_shell / (1 - η / 2)
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot, K_shell, K_lin_sh]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ_tend : Filter.Tendsto (fun n : ℕ => (matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3)) ^ n)
      Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (matInfNorm_nonneg _) hρ_lt
  rcases Metric.tendsto_atTop.mp hρ_tend (ε / 2) (half_pos hε) with ⟨M₀, hM₀⟩
  rcases Filter.eventually_atTop.mp ((hk_top.eventually (Filter.eventually_ge_atTop (3 * M₀))).and hk_le) with ⟨X₁, hX₁⟩
  set L_thr : ℝ := max 800 (max ((32 / η) ^ (2 : ℕ))
    (max (64 * Real.log 2) (max (2 * C_sm * ((|h| : ℝ) + 1) / ε + 1) (K_tot / ε + 1))))
  set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [Nat.le_ceil (Real.exp L_thr), hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL800 : 800 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
  have hLη : (32 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
  have hL64 : 64 * Real.log 2 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt.le
  have hLsm : 2 * C_sm * ((|h| : ℝ) + 1) / ε < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : 2 * C_sm * ((|h| : ℝ) + 1) / ε + 1 ≤ L_thr :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h1]) hlog_gt
  have hLtot : K_tot / ε < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : K_tot / ε + 1 ≤ L_thr :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h1]) hlog_gt
  rw [dist_zero_right]
  by_cases hk_sm : k X ≤ ⌊(1 / 2 : ℝ) * logBase 2 (X : ℝ)⌋₊
  · have hq := hsm (by omega : 2 ≤ X) hk_sm h hh
    have hm1 : (matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3)) ^ (k X / 3) < ε / 2 := by
      have hkM : M₀ ≤ k X / 3 := by have := (hX₁ X hX1).1; omega
      have := hM₀ (k X / 3) hkM
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (matInfNorm_nonneg _) _)] at this
    have hm2 : C_sm * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hlogX_pos]
      have := (div_lt_iff₀ hε).mp hLsm; linarith only [this]
    linarith only [hq, hm1, hm2]
  · have hk_gt_half : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) - 1 < (k X : ℝ) := by
      have h1 : ⌊(1 / 2 : ℝ) * logBase 2 (X : ℝ)⌋₊ < k X := not_le.mp hk_sm
      have h2 := Nat.lt_floor_add_one ((1 / 2 : ℝ) * logBase 2 (X : ℝ))
      have h3 : (⌊(1 / 2 : ℝ) * logBase 2 (X : ℝ)⌋₊ : ℝ) + 1 ≤ (k X : ℝ) := by exact_mod_cast h1
      have hrew : (1 / 2 : ℝ) * logBase 2 (X : ℝ) = (1 / (2 * Real.log 2)) * Real.log (X : ℝ) := by
        unfold logBase; rw [Nat.cast_ofNat]; ring
      linarith only [h2, h3, hrew]
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right h1 hlog2
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    have hV_le_k : (V : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) / 8 := by
        have ha := Real.log_le_sub_one_of_pos (show 0 < Real.log (X : ℝ) / 16 by positivity)
        rw [Real.log_div hlogX_pos.ne' (by norm_num)] at ha
        have hlog16 : Real.log 16 ≤ 4 := by
          have h16e : (16 : ℝ) < Real.exp 4 := by
            have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
          exact (Real.log_lt_log (by norm_num) h16e).le.trans (le_of_eq (Real.log_exp 4))
        linarith only [ha, hlog16, hL800]
      have h3 : Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
        rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = (Real.log (X : ℝ) / 8) / Real.log 2 by ring]
        exact div_le_div_of_nonneg_right h2 hlog2.le
      have h4 : (1 : ℝ) ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
        rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (8 * Real.log 2) by ring,
          one_le_div (by positivity)]
        linarith only [hL64, hlog2]
      have h84 : (1 / (8 * Real.log 2)) * Real.log (X : ℝ) + (1 / (8 * Real.log 2)) * Real.log (X : ℝ) =
          (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by ring
      linarith only [h1, h3, h4, h84]
    have hLη64 : 64 / η ^ 2 ≤ Real.log (X : ℝ) := by
      have : 64 / η ^ 2 ≤ (32 / η) ^ (2 : ℕ) := by rw [div_pow]; norm_num; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
      linarith only [this, hLη]
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), eUnit ((h : ℝ) * logBase B (collatzIter (k X) (2 ^ v * q) : ℝ))‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 (by linarith only [hL800]) hLη64 h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      have hlogY_le_X : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hY_pos (by exact_mod_cast Nat.div_le_self X (2 ^ v))
      have hvk : v ≤ k X := by
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (le_of_lt hv)
        have h1 : (1 : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by
          rw [show (1 / (4 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (4 * Real.log 2) by ring,
            one_le_div (by positivity)]
          linarith only [hL64, hlog2]
        have h24 : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) =
            (1 / (4 * Real.log 2)) * Real.log (X : ℝ) + (1 / (4 * Real.log 2)) * Real.log (X : ℝ) := by ring
        exact_mod_cast (show (v : ℝ) ≤ (k X : ℝ) by linarith only [hvR, hV_le_k, hk_gt_half, h1, h24])
      set t : ℕ := k X - v
      have ht_lo_Y : c_lo' * Real.log (Y : ℝ) ≤ (t : ℝ) := by
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (le_of_lt hv)
        have htR : (t : ℝ) = (k X : ℝ) - (v : ℝ) := Nat.cast_sub hvk
        have h1 : (1 : ℝ) ≤ (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by
          rw [show (1 / (8 * Real.log 2)) * Real.log (X : ℝ) = Real.log (X : ℝ) / (8 * Real.log 2) by ring,
            one_le_div (by positivity)]
          linarith only [hL64, hlog2]
        have h2 : c_lo' * Real.log (X : ℝ) ≤ (t : ℝ) := by
          dsimp only [c_lo']
          have h248 : (1 / (2 * Real.log 2)) * Real.log (X : ℝ) - (1 / (4 * Real.log 2)) * Real.log (X : ℝ) =
              (1 / (8 * Real.log 2)) * Real.log (X : ℝ) + (1 / (8 * Real.log 2)) * Real.log (X : ℝ) := by ring
          linarith only [htR, hk_gt_half, hvR, hV_le_k, h1, h248]
        exact le_trans (mul_le_mul_of_nonneg_left hlogY_le_X hclo'_pos.le) h2
      have ht_hi_Y : (t : ℝ) ≤ c_ext * Real.log (Y : ℝ) := by
        have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr (hX₁ X hX1).2) (Nat.floor_le (by positivity))
        have hc_le_hi : c ≤ c_hi' := le_trans (by linarith only [hclt]) (le_max_right _ _)
        have hcc' : c_hi' ≤ c_ext * (1 - η / 2) := by
          have hη_le : η ≤ 1 - c_hi' / c_ext := min_le_right _ _
          have h1 : 1 - (1 - c_hi' / c_ext) / 2 ≤ 1 - η / 2 := by linarith only [hη_le]
          have h2 : c_ext * (1 - (1 - c_hi' / c_ext) / 2) = (c_ext + c_hi') / 2 := by field_simp [hcext_pos.ne']; ring
          have h3 := mul_le_mul_of_nonneg_left h1 hcext_pos.le
          linarith only [h2, h3, hcext_gt]
        calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ ≤ c_hi' * Real.log (X : ℝ) := le_trans hkR (mul_le_mul_of_nonneg_right hc_le_hi hlogX_pos.le)
          _ ≤ (c_ext * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
          _ = c_ext * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c_ext * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hcext_pos.le
      have ht_fl_Y : t ≤ ⌊c_ext * Real.log (Y : ℝ)⌋₊ := Nat.le_floor ht_hi_Y
      let linPhase : ℕ → ℝ := fun q =>
        α * Real.log (q : ℝ) + ((h : ℝ) * logBase B 6) * (stdOddCount t q : ℝ)
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      set Bad : Finset ℕ := (oddIcc Y).filter (fun q =>
        (Y : ℝ) ^ (-ε_lin) < Real.log (collatzIter t q : ℝ) -
          (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2))
      have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
        have hb := hodd hY2 ht_fl_Y
        unfold probOddIcc at hb
        rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
        have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun q =>
            (Y : ℝ) ^ (-ε_lin) < Real.log (collatzIter t q : ℝ) -
              (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2))
            (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
          congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
        rw [hce]; linarith only [hb]
      have hlin_err :
          ‖∑ q ∈ oddIcc Y, (eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) -
              eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q))‖ ≤
            ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
        have hpt : ∀ q ∈ oddIcc Y,
            ‖eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) -
              eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)‖ ≤
              if q ∈ Bad then (2 : ℝ) else 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by
          intro q hq
          by_cases hqb : q ∈ Bad
          · simp only [hqb, ↓reduceIte]
            calc _ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
          · simp only [hqb, ↓reduceIte]
            have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
            have hge := log_collatzIter_ge_linear_of_odd (t := t) hq_odd
            have hle : Real.log (collatzIter t q : ℝ) -
                (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2) ≤ (Y : ℝ) ^ (-ε_lin) := by
              by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, not_le.mp hgt⟩)
            have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
              rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
              have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
              rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
            rw [← eUnit_add]
            have hdiff : (h : ℝ) * logBase B (collatzIter t q : ℝ) -
                (-((h : ℝ) * (t : ℝ) * logBase B 2) + linPhase q) =
                (h : ℝ) * (Real.log (collatzIter t q : ℝ) -
                  (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) / Real.log (B : ℝ) := by
              dsimp only [linPhase, α]; unfold logBase; field_simp [hlogB.ne']; ring
            calc ‖eUnit _ - eUnit _‖
                ≤ 2 * Real.pi * |(h : ℝ) * logBase B (collatzIter t q : ℝ) -
                    (-((h : ℝ) * (t : ℝ) * logBase B 2) + linPhase q)| := norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) *
                    (Real.log (collatzIter t q : ℝ) -
                      (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2)) := by
                  have hge_nn : 0 ≤ Real.log (collatzIter t q : ℝ) -
                      (Real.log (q : ℝ) + (stdOddCount t q : ℝ) * Real.log 6 - (t : ℝ) * Real.log 2) := by
                    linarith only [hge]
                  rw [hdiff, abs_div, abs_of_pos hlogB, abs_mul, abs_of_nonneg hge_nn]
                  ring
              _ ≤ 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * (K_exp / Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hle hY_dec) (by positivity)
              _ = 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
        calc _ ≤ ∑ q ∈ oddIcc Y, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad then (2 : ℝ) else
                2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt
          _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad then (2 : ℝ) else 0) +
                2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              refine Finset.sum_le_sum fun _ _ => ?_
              have hnn : 0 ≤ 2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
              split_ifs <;> linarith only [hnn]
          _ = 2 * (Bad.card : ℝ) + ((oddIcc Y).card : ℝ) *
                (2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
              have hrew : ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) =
                  2 * (((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                    ((oddIcc Y).card : ℝ) * (2 * Real.pi * (|h| : ℝ) / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                dsimp only [K_lin_sh]; ring
              linarith only [hbad_card, hrew]
      have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by
        have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
        nlinarith only [hlogY_lo, h1m, hL800]
      have hlogY_η : (16 / η) ^ (2 : ℕ) ≤ Real.log (Y : ℝ) := by
        have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
        have hsq : (16 / η) ^ (2 : ℕ) = (1 / 4 : ℝ) * (32 / η) ^ (2 : ℕ) := by ring
        nlinarith only [hlogY_lo, h1m, hLη, hsq]
      have hmain_lin : ‖∑ q ∈ oddIcc Y, eUnit (linPhase q)‖ ≤
          ((oddIcc Y).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
        refine oddIcc_linear_phase_weyl_bound hlogY_400 hη0 hη1 hlogY_η hK_char.le ?_
        intro Y' hY'2 hY'le hlogY'
        have hlogY'_le : Real.log (Y' : ℝ) ≤ Real.log (Y : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hY'le)
        have ht_lo' : c_lo' * Real.log (Y' : ℝ) ≤ (t : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hlogY'_le hclo'_pos.le) ht_lo_Y
        have ht_hi' : (t : ℝ) ≤ c_ext * Real.log (Y' : ℝ) := by
          have hlogY'_X : (1 - η) * Real.log (X : ℝ) ≤ Real.log (Y' : ℝ) := by
            have h1 : (1 - η / 2) ^ 2 ≥ 1 - η := by nlinarith only [sq_nonneg η]
            have h2 := mul_le_mul_of_nonneg_left hlogY_lo h1mη_pos.le
            nlinarith only [hlogY', h2, h1, hlogX_pos]
          have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr (hX₁ X hX1).2) (Nat.floor_le (by positivity))
          have hc_le_hi : c ≤ c_hi' := le_trans (by linarith only [hclt]) (le_max_right _ _)
          have hcc' : c_hi' ≤ c_ext * (1 - η) := by
            have hη_le : η ≤ 1 - c_hi' / c_ext := min_le_right _ _
            have h1 : c_hi' / c_ext ≤ 1 - η := by linarith only [hη_le]
            have := mul_le_mul_of_nonneg_left h1 hcext_pos.le
            rwa [mul_div_cancel₀ _ hcext_pos.ne'] at this
          calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
            _ ≤ c_hi' * Real.log (X : ℝ) := le_trans hkR (mul_le_mul_of_nonneg_right hc_le_hi hlogX_pos.le)
            _ ≤ (c_ext * (1 - η)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
            _ = c_ext * ((1 - η) * Real.log (X : ℝ)) := by ring
            _ ≤ c_ext * Real.log (Y' : ℝ) := mul_le_mul_of_nonneg_left hlogY'_X hcext_pos.le
        exact hchar hY'2 ht_lo' ht_hi'
      have hci_rew : ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (collatzIter (k X) (2 ^ v * q) : ℝ)) =
          ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) :=
        Finset.sum_congr rfl fun q _ => by
          rw [show k X = t + v by omega, collatzIter_add, collatzIter_two_pow_mul_jb]
      rw [hci_rew]
      have htri := norm_add_le
        (∑ q ∈ oddIcc Y, (eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) -
          eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)))
        (∑ q ∈ oddIcc Y, eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q))
      rw [← Finset.sum_add_distrib] at htri
      have hsimp : ∑ q ∈ oddIcc Y, ((eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) -
            eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)) +
          eUnit (-((h : ℝ) * (t : ℝ) * logBase B 2)) * eUnit (linPhase q)) =
          ∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => sub_add_cancel _ _
      rw [hsimp, ← Finset.mul_sum, norm_mul, eUnit_norm, one_mul] at htri
      have hcomb_Y : ‖∑ q ∈ oddIcc Y, eUnit ((h : ℝ) * logBase B (collatzIter t q : ℝ))‖ ≤
          ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) := by
        have hrew : ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) =
            ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) +
            ((oddIcc Y).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
          dsimp only [K_shell]; ring
        linarith only [htri, hlin_err, hmain_lin, hrew]
      have hdiv_le : K_shell / Real.log (Y : ℝ) ≤ K_shell / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by dsimp only [K_shell, K_lin_sh]; positivity)
          (mul_pos h1mη_pos hlogX_pos) hlogY_lo
      exact le_trans hcomb_Y (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    unfold stdEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [sum_Icc_twoVal_decomp X V]
    have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v),
          eUnit ((h : ℝ) * logBase B (collatzIter (k X) (2 ^ v * q) : ℝ))‖ ≤
        (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), _‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
        _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_shells (by dsimp only [K_shell, K_lin_sh]; positivity)
    have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V),
          eUnit ((h : ℝ) * logBase B (collatzIter (k X) n : ℝ))‖ ≤ (X : ℝ) / Real.log (X : ℝ) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖eUnit _‖ := norm_sum_le _ _
        _ = (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by simp [eUnit_norm]
        _ ≤ (X : ℝ) / Real.log (X : ℝ) := hcard_hi
    have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) +
        (X : ℝ) / Real.log (X : ℝ)) ≤ K_tot / Real.log (X : ℝ) := by
      dsimp only [K_tot]
      have h1 : (1 / (X : ℝ)) * ((X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) +
          (X : ℝ) / Real.log (X : ℝ)) = (1 + K_shell / (1 - η / 2)) / Real.log (X : ℝ) := by
        field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith only) hlogX_pos.le
    have hltε : K_tot / Real.log (X : ℝ) < ε :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hε).mp hLtot; linarith only [this])
    linarith only [hm, hrew, hltε]

/-! ### 3.6 Complete Three-Way Base-`B` Ensemble-Benford IFF Classification & Base-Separation Corollaries -/

/-- Helper: Weyl-to-mantissa equidistribution on `Finset.Icc 1 X` from `finset_interval_freq_error_of_weyl`. -/
private theorem probIcc_mantissa_tendsto_of_weyl {y : ℕ → ℕ → ℝ}
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun X : ℕ => (((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit ((h : ℝ) * y X n)))
        Filter.atTop (nhds 0))
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    Filter.Tendsto (fun X : ℕ => probIcc X (fun n => u ≤ Int.fract (y X n) ∧ Int.fract (y X n) < v))
      Filter.atTop (nhds (v - u)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, η, _, hη, hbridge⟩ := finset_interval_freq_error_of_weyl hu0 huv hv1 hδ
  set H0 : Finset ℤ := (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0
  have hev_all : ∀ᶠ X : ℕ in Filter.atTop, ∀ h ∈ H0,
      ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit ((h : ℝ) * y X n))‖ < η := by
    rw [Filter.eventually_all_finset]
    intro h hh
    rcases Metric.tendsto_atTop.mp (hweyl h (Finset.mem_erase.mp hh).1) η hη with ⟨X₀, hX₀⟩
    exact Filter.eventually_atTop.mpr ⟨X₀, fun X hX => by simpa [dist_zero_right] using hX₀ X hX⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨X₀, hX₀⟩
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hne : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩⟩
  have hcard : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hbr := hbridge (Finset.Icc 1 X) (y X) hne (by
    intro h hh; rw [hcard]; exact hX₀ X (le_trans (le_max_left _ _) hX) h hh)
  rw [Real.dist_eq]
  have hpeq : probIcc X (fun n => u ≤ Int.fract (y X n) ∧ Int.fract (y X n) < v) =
      (((Finset.Icc 1 X).filter (fun n => u ≤ Int.fract (y X n) ∧ Int.fract (y X n) < v)).card : ℝ) /
        ((Finset.Icc 1 X).card : ℝ) := by
    unfold probIcc; rw [hcard]; congr 1
    exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)
  rw [hpeq]; exact hbr

/-- **Part 3(c) — Complete IFF Classification for Compressed `T^k` (`4.82×` Past Terras, `0 < c < 2/log(4/3)`)**:
both Weyl vanishing and mantissa equidistribution hold for `T^{k X}` iff `¬ ∃ m ≥ 1, B = 3^m`! -/
theorem comp_ensemble_benford_iff_not_pow_three {B : ℕ} (hB : 2 ≤ B)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ((∀ h : ℤ, h ≠ 0 →
        Filter.Tendsto (fun X => compEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m) ∧
    ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (compIter (k X) n) ∧
          mantissa B (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m) := by
  have hweyl_iff : (∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun X => compEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m := by
    constructor
    · rintro hall ⟨m, hm, rfl⟩
      have h0 := (hall (m : ℤ) (by omega)).norm
      rw [norm_zero] at h0
      have hpos := comp_ensemble_pow3_weyl_norm_tendsto hm hc0 hclt hk_le
      have heq : (0 : ℝ) = 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 3) ^ 2) :=
        tendsto_nhds_unique h0 hpos
      linarith only [heq, inv_sqrt_base3_gt_17_100]
    · exact fun hnot3 h hh => comp_ensemble_weyl_past_terras hB hnot3 hc0 hclt hk_top hk_le hh
  refine ⟨hweyl_iff, ?_⟩
  constructor
  · rintro hequi ⟨m, hm, rfl⟩
    have hpos := comp_ensemble_pow3_weyl_norm_tendsto hm hc0 hclt hk_le
    have hlow : ∀ᶠ X in Filter.atTop,
        (17 / 100 : ℝ) ≤ ‖(((1 / ((Finset.Icc 1 X).card : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (((m : ℤ) : ℝ) * logBase (3 ^ m) (compIter (k X) n : ℝ)))‖ := by
      have hgt := hpos.eventually (Ioi_mem_nhds inv_sqrt_base3_gt_17_100)
      exact hgt.mono fun X hX => le_of_lt (by simpa [compEnsembleWeyl] using hX)
    have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
      Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
    apply not_mantissa_equidist_of_weyl_lower hne (h := (m : ℤ)) (by omega) (c₀ := 17 / 100) (by norm_num) hlow
    intro u v hu0 huv hv1
    refine (hequi u v hu0 huv hv1).congr fun X => ?_
    unfold probIcc; rw [Nat.card_Icc, Nat.add_sub_cancel]; congr 1
    exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)
  · intro hnot3 u v hu0 huv hv1
    refine probIcc_mantissa_tendsto_of_weyl (fun h hh => ?_) hu0 huv hv1
    refine (hweyl_iff.mpr hnot3 h hh).congr fun X => ?_
    unfold compEnsembleWeyl; rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- **Part 3(d) — Complete IFF Classification for Syracuse `S^k` (`4.82×` Past Terras, `0 < c < 1/log(4/3)`)**:
both Weyl vanishing and mantissa equidistribution hold for `S^{k X}` iff `¬ ∃ m ≥ 1, B = 2^m`! -/
theorem syracuse_ensemble_benford_iff_not_pow_two {B : ℕ} (hB : 2 ≤ B)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ((∀ h : ℤ, h ≠ 0 →
        Filter.Tendsto (fun X => syrStripEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m) ∧
    ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (syracuseIter (k X) (stripTwos n)) ∧
          mantissa B (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m) := by
  have hpow_iff : (∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m) ↔ (∃ r : ℕ, B = 2 ^ r) := by
    constructor
    · rintro ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_, rfl⟩
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hB; omega
  have hweyl_iff : (∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun X => syrStripEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m := by
    constructor
    · rintro hall ⟨m, hm, rfl⟩
      have h0 := (hall (m : ℤ) (by omega)).norm
      rw [norm_zero] at h0
      have hpos := syracuse_ensemble_pow2_weyl_norm_tendsto hm hc0 hclt hk_le
      have heq : (0 : ℝ) = 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 2) ^ 2) :=
        tendsto_nhds_unique h0 hpos
      linarith only [heq, inv_sqrt_base2_gt_10_100]
    · intro hnot2 h hh
      exact syracuse_ensemble_weyl_Icc hB (fun h2 => hnot2 (hpow_iff.mpr h2)) hc0 hclt hh hk_top hk_le
  refine ⟨hweyl_iff, ?_⟩
  rw [hpow_iff]
  exact syracuse_ensemble_mantissa_equidist_iff_not_pow_two hB hc0 hclt hk_top hk_le

/-- **Part 3(e) — Complete IFF Classification for Standard `C^k` (`4.82×` Past Terras, `0 < c < 3/log(4/3)`)**:
both Weyl vanishing and mantissa equidistribution hold for `C^{k X}` iff `¬ ∃ m ≥ 1, B = 6^m`! -/
theorem std_ensemble_benford_iff_not_pow_six {B : ℕ} (hB : 2 ≤ B)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ((∀ h : ℤ, h ≠ 0 →
        Filter.Tendsto (fun X => stdEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m) ∧
    ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (collatzIter (k X) n) ∧
          mantissa B (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m) := by
  have hweyl_iff : (∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun X => stdEnsembleWeyl (Finset.Icc 1 X) B (k X) h) Filter.atTop (nhds 0)) ↔
      ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m := by
    constructor
    · rintro hall ⟨m, hm, rfl⟩
      have h0 := (hall (m : ℤ) (by omega)).norm
      rw [norm_zero] at h0
      have hpos := std_ensemble_pow6_weyl_norm_tendsto hm hc0 hclt hk_le
      have heq : (0 : ℝ) = 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 6) ^ 2) :=
        tendsto_nhds_unique h0 hpos
      linarith only [heq, inv_sqrt_base6_gt_27_100]
    · exact fun hnot6 h hh => std_ensemble_weyl_past_terras hB hnot6 hc0 hclt hk_top hk_le hh
  refine ⟨hweyl_iff, ?_⟩
  constructor
  · rintro hequi ⟨m, hm, rfl⟩
    have hpos := std_ensemble_pow6_weyl_norm_tendsto hm hc0 hclt hk_le
    have hlow : ∀ᶠ X in Filter.atTop,
        (27 / 100 : ℝ) ≤ ‖(((1 / ((Finset.Icc 1 X).card : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (((m : ℤ) : ℝ) * logBase (6 ^ m) (collatzIter (k X) n : ℝ)))‖ := by
      have hgt := hpos.eventually (Ioi_mem_nhds inv_sqrt_base6_gt_27_100)
      exact hgt.mono fun X hX => le_of_lt (by simpa [stdEnsembleWeyl] using hX)
    have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
      Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
    apply not_mantissa_equidist_of_weyl_lower hne (h := (m : ℤ)) (by omega) (c₀ := 27 / 100) (by norm_num) hlow
    intro u v hu0 huv hv1
    refine (hequi u v hu0 huv hv1).congr fun X => ?_
    unfold probIcc; rw [Nat.card_Icc, Nat.add_sub_cancel]; congr 1
    exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)
  · intro hnot6 u v hu0 huv hv1
    refine probIcc_mantissa_tendsto_of_weyl (fun h hh => ?_) hu0 huv hv1
    refine (hweyl_iff.mpr hnot6 h hh).congr fun X => ?_
    unfold stdEnsembleWeyl; rw [Nat.card_Icc, Nat.add_sub_cancel]

/-! ### 3.7 Stark Concrete Base-Separation Corollaries (`B = 3, 4, 6, 10`) -/

private theorem three_not_pow_two : ¬ ∃ m : ℕ, 1 ≤ m ∧ 3 = 2 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 2 ∣ 3 := by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    rwa [← heq] at this
  omega

private theorem three_not_pow_six : ¬ ∃ m : ℕ, 1 ≤ m ∧ 3 = 6 ^ m := by
  rintro ⟨m, hm, heq⟩
  have : 6 ≤ 6 ^ m := le_self_pow₀ (by decide) (by omega)
  omega

private theorem four_not_pow_three : ¬ ∃ m : ℕ, 1 ≤ m ∧ 4 = 3 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 3 ∣ 4 := by
    have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    rwa [← heq] at this
  omega

private theorem four_not_pow_six : ¬ ∃ m : ℕ, 1 ≤ m ∧ 4 = 6 ^ m := by
  rintro ⟨m, hm, heq⟩
  have : 6 ≤ 6 ^ m := le_self_pow₀ (by decide) (by omega)
  omega

private theorem six_not_pow_two : ¬ ∃ m : ℕ, 1 ≤ m ∧ 6 = 2 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 3 ∣ 2 ^ m := by rw [← heq]; decide
  have h2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1
  omega

private theorem six_not_pow_three : ¬ ∃ m : ℕ, 1 ≤ m ∧ 6 = 3 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 2 ∣ 3 ^ m := by rw [← heq]; decide
  have h2 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h1
  omega

private theorem ten_not_pow_two : ¬ ∃ m : ℕ, 1 ≤ m ∧ 10 = 2 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 5 ∣ 2 ^ m := by rw [← heq]; decide
  have h2 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h1
  omega

private theorem ten_not_pow_three : ¬ ∃ m : ℕ, 1 ≤ m ∧ 10 = 3 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 5 ∣ 3 ^ m := by rw [← heq]; decide
  have h2 : 5 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h1
  omega

private theorem ten_not_pow_six : ¬ ∃ m : ℕ, 1 ≤ m ∧ 10 = 6 ^ m := by
  rintro ⟨m, hm, heq⟩
  have h1 : 5 ∣ 6 ^ m := by rw [← heq]; decide
  have h2 : 5 ∣ 6 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h1
  omega

/-- **Base-`3` Separation**: Base `3` obeys Ensemble Benford for Syracuse `S^k` and Standard `C^k`,
while **FAILING** for Compressed `T^k`! -/
theorem base_separation_B3 {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 3 (syracuseIter (k X) (stripTwos n)) ∧
        mantissa 3 (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 3 (collatzIter (k X) n) ∧
        mantissa 3 (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    ¬ (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 3 (compIter (k X) n) ∧
        mantissa 3 (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc2 : c < 2 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  have hc3 : c < 3 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  refine ⟨(syracuse_ensemble_benford_iff_not_pow_two (by decide) hc0 hclt hk_top hk_le).2.mpr three_not_pow_two,
    (std_ensemble_benford_iff_not_pow_six (by decide) hc0 hc3 hk_top hk_le).2.mpr three_not_pow_six, ?_⟩
  intro hequi
  exact (comp_ensemble_benford_iff_not_pow_three (by decide) hc0 hc2 hk_top hk_le).2.mp hequi ⟨1, le_rfl, rfl⟩

/-- **Base-`4` Separation** (nontrivial digits `{1, 2, 3}`): Base `4` obeys Ensemble Benford for
Compressed `T^k` and Standard `C^k`, while **FAILING** for Syracuse `S^k`! -/
theorem base_separation_B4 {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 4 (compIter (k X) n) ∧
        mantissa 4 (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 4 (collatzIter (k X) n) ∧
        mantissa 4 (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    ¬ (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 4 (syracuseIter (k X) (stripTwos n)) ∧
        mantissa 4 (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc2 : c < 2 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  have hc3 : c < 3 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  refine ⟨(comp_ensemble_benford_iff_not_pow_three (by decide) hc0 hc2 hk_top hk_le).2.mpr four_not_pow_three,
    (std_ensemble_benford_iff_not_pow_six (by decide) hc0 hc3 hk_top hk_le).2.mpr four_not_pow_six, ?_⟩
  intro hequi
  exact (syracuse_ensemble_benford_iff_not_pow_two (by decide) hc0 hclt hk_top hk_le).2.mp hequi ⟨2, by omega, rfl⟩

/-- **Base-`6` Separation**: Base `6` obeys Ensemble Benford for Compressed `T^k` and Syracuse `S^k`,
while **FAILING** for Standard `C^k`! -/
theorem base_separation_B6 {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 6 (compIter (k X) n) ∧
        mantissa 6 (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 6 (syracuseIter (k X) (stripTwos n)) ∧
        mantissa 6 (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ∧
    ¬ (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 6 (collatzIter (k X) n) ∧
        mantissa 6 (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc2 : c < 2 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  have hc3 : c < 3 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  refine ⟨(comp_ensemble_benford_iff_not_pow_three (by decide) hc0 hc2 hk_top hk_le).2.mpr six_not_pow_three,
    (syracuse_ensemble_benford_iff_not_pow_two (by decide) hc0 hclt hk_top hk_le).2.mpr six_not_pow_two, ?_⟩
  intro hequi
  exact (std_ensemble_benford_iff_not_pow_six (by decide) hc0 hc3 hk_top hk_le).2.mp hequi ⟨1, le_rfl, rfl⟩

/-- **Simultaneous Universal-Base Benford (`B ∉ {2^m, 3^m, 6^m}`, in particular Base `10`)**:
every base `B ≥ 2` not a positive power of `2`, `3`, or `6` obeys Ensemble Benford for ALL THREE
Collatz dynamics (`T^k, S^k, C^k`) simultaneously! -/
theorem base_all_three_of_not_pow {B : ℕ} (hB : 2 ≤ B)
    (hnot2 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    (hnot6 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (compIter (k X) n) ∧
        mantissa B (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (syracuseIter (k X) (stripTwos n)) ∧
        mantissa B (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa B (collatzIter (k X) n) ∧
        mantissa B (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc2 : c < 2 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  have hc3 : c < 3 / Real.log (4 / 3 : ℝ) := lt_trans hclt (div_lt_div_of_pos_right (by norm_num) hlog43)
  exact ⟨(comp_ensemble_benford_iff_not_pow_three hB hc0 hc2 hk_top hk_le).2.mpr hnot3,
    (syracuse_ensemble_benford_iff_not_pow_two hB hc0 hclt hk_top hk_le).2.mpr hnot2,
    (std_ensemble_benford_iff_not_pow_six hB hc0 hc3 hk_top hk_le).2.mpr hnot6⟩

/-- **Base-`10` Simultaneous Benford Corollary**: decimal mantissas obey Ensemble Benford's Law
for ALL THREE maps (`T^k, S^k, C^k`) simultaneously! -/
theorem base_all_three_B10 {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 10 (compIter (k X) n) ∧
        mantissa 10 (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 10 (syracuseIter (k X) (stripTwos n)) ∧
        mantissa 10 (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ∧
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      Filter.Tendsto (fun X => probIcc X (fun n => u ≤ mantissa 10 (collatzIter (k X) n) ∧
        mantissa 10 (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) :=
  base_all_three_of_not_pow (by decide) ten_not_pow_two ten_not_pow_three ten_not_pow_six hc0 hclt hk_top hk_le

end Part3CompleteIFFClassification

/-!
## Part 4: Multidimensional Joint Benford Independence vs Exact Lag-`1` Correlation Obstruction
-/

section Part4Lag1AndJointIndependence

/-! ### 4.1 Exact Lag-`1` Non-Independence & Two-Line Concentration (`0 < c < 2 / log(4/3)`) -/

/-- Uniform `4.82×`-past-Terras orbit lower bound for compressed Collatz on `oddIcc Y`:
for `0 < c < 2 / log(4/3)` and `t ≤ ⌊c * log Y⌋₊`, `compIter t q ≥ Y ^ ε` off `O(1 / log Y)`
(for `t ≥ 1`; and at `t = 0`, `compIter 0 q = q` is trivially `≥ Y / log Y` off `O(1 / log Y)`). -/
private theorem probOddIcc_compIter_lt_bound {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      ∀ {Y t : ℕ}, 2 ≤ Y → 1 ≤ t → t ≤ ⌊c * Real.log (Y : ℝ)⌋₊ →
        probOddIcc Y (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε) ≤ K / Real.log (Y : ℝ) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_S : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c / 2 < c_S := by
    dsimp only [c_S]
    have : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hclt]
    linarith only [this]
  have hcS_pos : 0 < c_S := lt_trans (by positivity) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hclt]
    linarith only [this]
  set ε : ℝ := (1 - c_S * Real.log (4 / 3 : ℝ)) / 3
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ hlog43).mp hcS_lt; linarith only [this]
  set δ : ℝ := (2 * c_S - c) / (4 * c_S)
  have hδ_pos : 0 < δ := div_pos (by linarith only [hcS_gt]) (by positivity)
  obtain ⟨K_orb, hK_orb, horb⟩ := probOddIcc_min_orbit_ge 1 le_rfl hcS_pos hcS_lt
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδ_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb 1 (c := γ_ch * c_S / 2) (by positivity)
  set L_thr : ℝ := max 4 (max (2 / c_S) (4 / (2 * c_S - c)))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max L_thr (K_orb + K_tv + 2 * K_ch)
  refine ⟨ε, K, hε_pos, lt_of_lt_of_le hL_pos (le_max_left _ _), fun {Y t} hY2 ht1 ht => ?_⟩
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
  · have hL_cS : 2 / c_S ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_gap : 4 / (2 * c_S - c) ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set M : ℕ := ⌊c_S * Real.log (Y : ℝ)⌋₊
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by have := (div_le_iff₀ hcS_pos).mp hL_cS; push_cast; linarith only [this])
    have hM_ge_half : (c_S / 2) * Real.log (Y : ℝ) ≤ (M : ℝ) := by
      have h1 := Nat.lt_floor_add_one (c_S * Real.log (Y : ℝ))
      have h2 := (div_le_iff₀ hcS_pos).mp hL_cS; linarith only [h1, h2]
    have ht_lt_M : (t : ℝ) < (2 - 2 * δ) * (M : ℝ) := by
      have ht_le : (t : ℝ) ≤ c * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr ht) (Nat.floor_le (by positivity))
      have h1 : 2 - 2 * δ = (2 * c_S + c) / (2 * c_S) := by dsimp only [δ]; field_simp [hcS_pos.ne']; ring
      have h2 : c_S * Real.log (Y : ℝ) - 1 < (M : ℝ) := by
        have := Nat.lt_floor_add_one (c_S * Real.log (Y : ℝ)); linarith only [this]
      have h3 : (4 : ℝ) ≤ (2 * c_S - c) * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ (show 0 < 2 * c_S - c by linarith only [hcS_gt])).mp hL_gap
        linarith only [this]
      have h4 : (2 * c_S + c) / (2 * c_S) * (c_S * Real.log (Y : ℝ) - 1) =
          (c + (2 * c_S - c) / 2) * Real.log (Y : ℝ) - (2 * c_S + c) / (2 * c_S) := by field_simp [hcS_pos.ne']; ring
      have h5 : (2 * c_S + c) / (2 * c_S) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hcS_gt]
      rw [h1]
      have hmul := mul_lt_mul_of_pos_left h2 (show 0 < (2 * c_S + c) / (2 * c_S) by positivity)
      linarith only [ht_le, h3, h4, h5, hmul]
    have hsub : ∀ q ∈ oddIcc Y, (compIter t q : ℝ) < (Y : ℝ) ^ ε →
        (syracuseVals M q).sum < t ∨ ∃ j ≤ M, (syracuseIter j q : ℝ) < (Y : ℝ) ^ ε := by
      intro q hq hlt_ci
      have hodd : Odd q := (Finset.mem_filter.mp hq).2
      by_cases hSt : (syracuseVals M q).sum < t
      · exact Or.inl hSt
      · right
        have hge : t ≤ syracuseExpSum M q := by rw [← syracuseVals_sum_eq_expSum]; omega
        set t' : ℕ := t - 1
        have ht_eq : t = t' + 1 := by omega
        have ⟨hle_r, hgt_r⟩ := syrRenewalCount_spec (t := t') hodd
        set k : ℕ := syrRenewalCount t' q
        have hbet := compIter_eq_pow_two_mul_syracuseIter_between (k := k) (t := t) hodd
          (by omega) (by omega)
        have hk1_le : k + 1 ≤ M := by
          by_contra hgt_M
          have hM_le : M ≤ k := by omega
          have := le_trans ((syracuseExpSum_strictMono_of_odd hodd).monotone hM_le) hle_r
          omega
        refine ⟨k + 1, hk1_le, ?_⟩
        have hci_ge : syracuseIter (k + 1) q ≤ compIter t q := by
          rw [hbet.1]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        have hci_geR : (syracuseIter (k + 1) q : ℝ) ≤ (compIter t q : ℝ) := Nat.cast_le.mpr hci_ge
        linarith only [hci_geR, hlt_ci]
    have hunion : probOddIcc Y (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε) ≤
        probOddIcc Y (fun q => (syracuseVals M q).sum < t) +
        probOddIcc Y (fun q => ∃ j ≤ M, (syracuseIter j q : ℝ) < (Y : ℝ) ^ ε) :=
      le_trans (probOddIcc_mono Y hsub) (probOddIcc_or_le Y _ _)
    have htail : probOddIcc Y (fun q => (syracuseVals M q).sum < t) ≤ (K_tv + 2 * K_ch) / Real.log (Y : ℝ) := by
      have htv_b := (abs_le.mp (htv hY2 le_rfl (fun S => S < t))).2
      rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at htv_b
      have hlaw : syrSumLaw M (fun S => S < t) ≤ 2 * K_ch / Real.log (Y : ℝ) := by
        have h1 : syrSumLaw M (fun S => S < t) ≤ syrSumLaw M (fun S => |(S : ℝ) - 2 * (M : ℝ)| ≥ δ * (M : ℝ)) := by
          apply syrSumLaw_mono M; intro S hS
          have hSR : (S : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hS
          have hdiff : δ * (M : ℝ) ≤ 2 * (M : ℝ) - (S : ℝ) := by nlinarith only [hSR, ht_lt_M, hδ_pos, Nat.cast_nonneg (α := ℝ) M]
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith only [hdiff, hδ_pos, Nat.cast_nonneg (α := ℝ) M])]; exact hdiff
        have hch_b := hch hM_ge1
        have hexp : Real.exp (-γ_ch * (M : ℝ)) ≤ K_ch / Real.log (Y : ℝ) := by
          have harg : -γ_ch * (M : ℝ) ≤ -(γ_ch * c_S / 2) * Real.log (Y : ℝ) := by nlinarith only [hM_ge_half, hγ_pos]
          have hdec := hch_dec (Real.log (Y : ℝ)) hlogY_pos
          rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at hdec
          exact le_trans (Real.exp_le_exp.mpr harg) hdec
        have h2e : 2 * (K_ch / Real.log (Y : ℝ)) = 2 * K_ch / Real.log (Y : ℝ) := by ring
        linarith only [h1, hch_b, hexp, h2e]
      have hadd : K_tv / Real.log (Y : ℝ) + 2 * K_ch / Real.log (Y : ℝ) = (K_tv + 2 * K_ch) / Real.log (Y : ℝ) := by ring
      linarith only [htv_b, hlaw, hadd]
    have horb_b := horb hY2 (le_rfl : M ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊)
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at horb_b
    have hK_ge : (K_orb + K_tv + 2 * K_ch) / Real.log (Y : ℝ) ≤ K / Real.log (Y : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hlogY_pos.le
    have hadd_tot : (K_tv + 2 * K_ch) / Real.log (Y : ℝ) + K_orb / Real.log (Y : ℝ) =
        (K_orb + K_tv + 2 * K_ch) / Real.log (Y : ℝ) := by ring
    linarith only [hunion, htail, horb_b, hK_ge, hadd_tot]
  · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ K / Real.log (Y : ℝ) := by
      rw [one_le_div hlogY_pos]; exact le_trans hlt.le (le_max_left _ _)
    exact le_trans (probOddIcc_le_one Y _) h1

/-- **`4.82×`-Past-Terras Compressed-Collatz Orbit Growth on `Finset.Icc 1 X`**:
for ANY fixed cutoff `M_cut : ℕ`, `0 < c < 2 / log(4/3)`, and `k X ≤ ⌊c * log X⌋₊`,
`probIcc X (fun n => compIter (k X) n < M_cut) → 0`! -/
theorem probIcc_compIter_lt_tendsto_zero {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) (M_cut : ℕ) :
    Filter.Tendsto (fun X : ℕ => probIcc X (fun n => compIter (k X) n < M_cut))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  obtain ⟨ε_orb, K_orb, hε_pos, hK_orb, horb⟩ := probOddIcc_compIter_lt_bound hc'_pos hc'_lt
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rcases Filter.eventually_atTop.mp hk_le with ⟨X₁, hX₁⟩
  set K_tot : ℝ := 2 + (K_orb + 1) / (1 - η / 2)
  have h1mη : 0 < 1 - η / 2 := by linarith only [hη1]
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  set L_cut : ℝ := (Real.log ((M_cut + 2 : ℕ) : ℝ) + 1) / (ε_orb * (1 - η / 2))
  set L_thr : ℝ := max 100 (max (64 / η ^ 2) (max L_cut (max (4 * Real.log ((M_cut + 2 : ℕ) : ℝ) + 4) (K_tot / δ + 1))))
  set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [Nat.le_ceil (Real.exp L_thr), hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
  have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
  have hLcut : L_cut ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt.le
  have hLmc : 4 * Real.log ((M_cut + 2 : ℕ) : ℝ) + 4 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlog_gt.le
  have hLδ : K_tot / δ < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : K_tot / δ + 1 ≤ L_thr :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h1]) hlog_gt
  set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
  have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
    have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
      linarith only [this]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
    exact_mod_cast h2
  have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith only [hL100])) hlog2.le
    have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
    have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
      have := mul_lt_mul_of_pos_right h1 hlog2
      rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    have h3 := (Real.exp_lt_exp.mpr h2).le
    rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
      ← Real.log_pow, Real.exp_log (by positivity)] at h3
    have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
    linarith only [h3, h4]
  have hshell : ∀ v < V,
      (((oddIcc (X / 2 ^ v)).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut)).card : ℝ) ≤
        ((oddIcc (X / 2 ^ v)).card : ℝ) * ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) := by
    intro v hv
    obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 hL100 hLη h2V_le hv
    set Y : ℕ := X / 2 ^ v
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
      rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    by_cases hvk : v < k X
    · set t : ℕ := k X - v
      have ht1 : 1 ≤ t := by omega
      have ht_le_Y : t ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (by positivity))
        have hcc' : c ≤ c' * (1 - η / 2) := by
          dsimp only [η]; have : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
          linarith only [this, hc'_gt]
        calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ ≤ c * Real.log (X : ℝ) := hkR
          _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
          _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le
      have hM_le_Yε : (M_cut : ℝ) ≤ (Y : ℝ) ^ ε_orb := by
        have h1 : Real.log ((M_cut + 2 : ℕ) : ℝ) ≤ ε_orb * Real.log (Y : ℝ) := by
          have h2 : Real.log ((M_cut + 2 : ℕ) : ℝ) + 1 ≤ ε_orb * (1 - η / 2) * Real.log (X : ℝ) := by
            have := (div_le_iff₀ (mul_pos hε_pos h1mη)).mp hLcut
            linarith only [this]
          have h3 := mul_le_mul_of_nonneg_left hlogY_lo hε_pos.le
          have hrew : ε_orb * ((1 - η / 2) * Real.log (X : ℝ)) = ε_orb * (1 - η / 2) * Real.log (X : ℝ) := by ring
          linarith only [h2, h3, hrew]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos hY_pos] at h2
        have h3 : (M_cut : ℝ) ≤ ((M_cut + 2 : ℕ) : ℝ) := by exact_mod_cast (show M_cut ≤ M_cut + 2 by omega)
        linarith only [h2, h3]
      have hsub : (oddIcc Y).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut) ⊆
          (oddIcc Y).filter (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε_orb) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqY, hlt⟩
        have hci : compIter (k X) (2 ^ v * q) = compIter t q := by
          rw [show k X = t + v by omega, compIter_add, compIter_two_pow_mul_jb]
        rw [hci] at hlt
        exact Finset.mem_filter.mpr ⟨hqY, lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hM_le_Yε⟩
      have hcard_le : (((oddIcc Y).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut)).card : ℝ) ≤
          ((oddIcc Y).card : ℝ) * (K_orb / Real.log (Y : ℝ)) := by
        have hb := horb hY2 ht1 ht_le_Y
        unfold probOddIcc at hb; rw [div_le_iff₀ hcard_pos] at hb
        have hce : (((oddIcc Y).filter (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε_orb)).card : ℝ) =
            ((@Finset.filter _ (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε_orb) (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
          congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
        have h1 : (((oddIcc Y).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut)).card : ℝ) ≤
            (((oddIcc Y).filter (fun q => (compIter t q : ℝ) < (Y : ℝ) ^ ε_orb)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        linarith only [h1, hce, hb]
      have hdiv : K_orb / Real.log (Y : ℝ) ≤ (K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        have h1 : K_orb / Real.log (Y : ℝ) ≤ (K_orb + 1) / Real.log (Y : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only) hlogY_pos.le
        exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (mul_pos h1mη hlogX_pos) hlogY_lo)
      exact le_trans hcard_le (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _))
    · -- Case `k X ≤ v`: `compIter (k X) (2^v * q) = 2^(v - k X) * q ≥ q`, so `< M_cut` implies `q < M_cut`!
      have hsub : (oddIcc Y).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut) ⊆ Finset.Icc 1 M_cut := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqY, hlt⟩
        have hci := (compIter_and_oddCount_two_pow_mul_le (v := v) (r := k X) (q := q) (by omega)).1
        rw [hci] at hlt
        have hq_le : q ≤ 2 ^ (v - k X) * q := Nat.le_mul_of_pos_left q (Nat.two_pow_pos _)
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hqY).1).1, by omega⟩
      have hcard_le : (((oddIcc Y).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut)).card : ℝ) ≤ (M_cut : ℝ) := by
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; exact_mod_cast h1
      have hM_le : (M_cut : ℝ) ≤ ((oddIcc Y).card : ℝ) * (1 / Real.log (Y : ℝ)) := by
        have hlogM : Real.log ((M_cut + 2 : ℕ) : ℝ) + Real.log (Real.log (Y : ℝ)) + Real.log 4 ≤ Real.log (Y : ℝ) := by
          have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log hY_pos (by exact_mod_cast Nat.div_le_self X (2 ^ v))
          have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη1]
          have hlogY_half : Real.log (X : ℝ) / 2 ≤ Real.log (Y : ℝ) := by nlinarith only [hlogY_lo, h1m, hlogX_pos]
          have hll : Real.log (Real.log (Y : ℝ)) ≤ Real.log (Y : ℝ) / 4 := by
            have ha := Real.log_le_sub_one_of_pos (show 0 < Real.log (Y : ℝ) / 8 by positivity)
            rw [Real.log_div hlogY_pos.ne' (by norm_num)] at ha
            have hlog8 : Real.log 8 ≤ 3 := by
              have h8e : (8 : ℝ) < Real.exp 3 := by
                have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
                simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
              exact (Real.log_lt_log (by norm_num) h8e).le.trans (le_of_eq (Real.log_exp 3))
            linarith only [ha, hlog8, hlogY_half, hL100]
          have hlog4 : Real.log 4 ≤ 2 := by
            have h4e : (4 : ℝ) < Real.exp 2 := by
              have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
            exact (Real.log_lt_log (by norm_num) h4e).le.trans (le_of_eq (Real.log_exp 2))
          linarith only [hLmc, hll, hlog4, hlogY_half, hL100]
        have hexp := Real.exp_le_exp.mpr hlogM
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hlogY_pos,
          Real.exp_log (by norm_num), Real.exp_log hY_pos] at hexp
        have hcardY : (Y : ℝ) / 4 ≤ ((oddIcc Y).card : ℝ) := by
          rw [oddIcc_card_eq]
          have : Y ≤ 2 * ((Y + 1) / 2) := by omega
          have hR : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [hR, hY_pos]
        have hM_le2 : (M_cut : ℝ) ≤ ((M_cut + 2 : ℕ) : ℝ) := by exact_mod_cast (show M_cut ≤ M_cut + 2 by omega)
        rw [mul_one_div, le_div_iff₀ hlogY_pos]
        nlinarith only [hexp, hcardY, hM_le2, hlogY_pos]
      have hdiv : 1 / Real.log (Y : ℝ) ≤ (K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        have h1 : 1 / Real.log (Y : ℝ) ≤ (K_orb + 1) / Real.log (Y : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hK_orb]) hlogY_pos.le
        exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (mul_pos h1mη hlogX_pos) hlogY_lo)
      exact le_trans hcard_le (le_trans hM_le (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)))
  -- Combine over `v < V` and `v ≥ V`!
  have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
    have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
      Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
    have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
    linarith only [h1, hnn]
  have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
  have hprob_eq : probIcc X (fun n => compIter (k X) n < M_cut) =
      (1 / (X : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (if compIter (k X) n < M_cut then (1 : ℂ) else 0)).re := by
    unfold probIcc
    rw [Finset.sum_boole, Complex.natCast_re]
    have hce : ((Finset.Icc 1 X).filter (fun n => compIter (k X) n < M_cut)).card =
        (@Finset.filter _ (fun n => compIter (k X) n < M_cut) (Classical.decPred _) (Finset.Icc 1 X)).card :=
      filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
    rw [hce]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _), hprob_eq]
  rw [sum_Icc_twoVal_decomp X V, Complex.add_re, Complex.re_sum]
  have hlo : ∑ v ∈ Finset.range V, (∑ q ∈ oddIcc (X / 2 ^ v),
        if compIter (k X) (2 ^ v * q) < M_cut then (1 : ℂ) else 0).re ≤
      (X : ℝ) * ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) := by
    have hterm : ∀ v ∈ Finset.range V,
        (∑ q ∈ oddIcc (X / 2 ^ v), if compIter (k X) (2 ^ v * q) < M_cut then (1 : ℂ) else 0).re =
        (((oddIcc (X / 2 ^ v)).filter (fun q => compIter (k X) (2 ^ v * q) < M_cut)).card : ℝ) := by
      intro v _; rw [Finset.sum_boole, Complex.natCast_re]
    rw [Finset.sum_congr rfl hterm]
    calc _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
          ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) :=
          Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
      _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
          ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (X : ℝ) * ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_shells (by positivity)
  have hhi : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V),
        if compIter (k X) n < M_cut then (1 : ℂ) else 0).re ≤ (X : ℝ) / Real.log (X : ℝ) := by
    rw [Finset.sum_boole, Complex.natCast_re]
    exact le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hcard_hi
  have hcomb : (1 / (X : ℝ)) * ((X : ℝ) * ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) +
      (X : ℝ) / Real.log (X : ℝ)) ≤ K_tot / Real.log (X : ℝ) := by
    dsimp only [K_tot]
    have h1 : (1 / (X : ℝ)) * ((X : ℝ) * ((K_orb + 1) / (1 - η / 2) / Real.log (X : ℝ)) +
        (X : ℝ) / Real.log (X : ℝ)) = (1 + (K_orb + 1) / (1 - η / 2)) / Real.log (X : ℝ) := by
      field_simp [hX_pos.ne', hlogX_pos.ne']; ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only) hlogX_pos.le
  have hltδ : K_tot / Real.log (X : ℝ) < δ :=
    (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hδ).mp hLδ; linarith only [this])
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (show 0 ≤ 1 / (X : ℝ) by positivity)
  linarith only [hmul, hcomb, hltδ]

/-- Extended Blackwell renewal on `oddIcc Y` up to full `0 < c < 2 / log(4/3)`:
`|probOddIcc Y (Odd (compIter t q)) - 1 / 2| ≤ K / log Y` for all `1 ≤ t ≤ ⌊c * log Y⌋₊`. -/
private theorem probOddIcc_compIter_odd_half {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Y t : ℕ}, 2 ≤ Y → 1 ≤ t → t ≤ ⌊c * Real.log (Y : ℝ)⌋₊ →
        |probOddIcc Y (fun q => Odd (compIter t q)) - 1 / 2| ≤ K / Real.log (Y : ℝ) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  -- Small `t ≤ ⌊(1 / (2 * log(4/3))) * log Y⌋₊`: use committed `probOddIcc_syrHitsHeight_quant` directly!
  set c_sm : ℝ := 1 / (2 * Real.log (4 / 3 : ℝ))
  have hcsm_pos : 0 < c_sm := by dsimp only [c_sm]; positivity
  have hcsm_lt : c_sm < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_sm]; rw [div_lt_div_iff₀ (by positivity) hlog43]; linarith only [hlog43]
  obtain ⟨K_sm, hK_sm, hsm⟩ := probOddIcc_syrHitsHeight_quant 1 le_rfl hcsm_pos hcsm_lt
  -- Large `t > ⌊c_sm * log Y⌋₊` up to `⌊c * log Y⌋₊`: truncate `∑_{k=1}^t` to `[a, b]` around `t/2`!
  set c_hi : ℝ := max c_sm c
  have hc_hi_lt : c_hi < 2 / Real.log (4 / 3 : ℝ) :=
    max_lt (lt_trans hcsm_lt (div_lt_div_of_pos_right (by norm_num) hlog43)) hclt
  set c_S : ℝ := (c_hi / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS_gt : c_hi / 2 < c_S := by
    dsimp only [c_S]
    have : c_hi / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hc_hi_lt]
    linarith only [this]
  have hcS_pos : 0 < c_S := lt_trans (by positivity) hcS_gt
  have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    have : c_hi / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hc_hi_lt]
    linarith only [this]
  set δ_w : ℝ := min (c_sm / 8) ((c_S - c_hi / 2) / 4)
  have hδw_pos : 0 < δ_w := lt_min (by positivity) (by linarith only [hcS_gt])
  set δ_ch : ℝ := δ_w / (2 * c_S)
  have hδch_pos : 0 < δ_ch := by dsimp only [δ_ch]; positivity
  obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc 2 (by omega) hcS_pos hcS_lt
  obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδch_pos
  obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb 2 (c := γ_ch * c_sm / 8) (by positivity)
  set L_thr : ℝ := max 16 (max (16 / c_sm) (16 / δ_w))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max L_thr (max K_sm (K_tv * (c_hi + 4) + 8 * K_ch * (c_hi + 4)))
  refine ⟨K, lt_of_lt_of_le hL_pos (le_max_left _ _), fun {Y t} hY2 ht1 ht_le => ?_⟩
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcongr_odd : probOddIcc Y (fun q => Odd (compIter t q)) = probOddIcc Y (syrHitsHeight t) :=
    probOddIcc_congr Y fun q hq => (syrHitsHeight_iff_odd_compIter (Finset.mem_filter.mp hq).2 ht1).symm
  rw [hcongr_odd]
  by_cases ht_sm : t ≤ ⌊c_sm * Real.log (Y : ℝ)⌋₊
  · have hb := hsm hY2 ht1 ht_sm
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at hb
    exact le_trans hb (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hlogY_pos.le)
  · by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
    · have hL16 : 16 ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
      have hL_sm : 16 / c_sm ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
      have hL_δ : 16 / δ_w ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
      have hcsmL : 16 ≤ c_sm * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ hcsm_pos).mp hL_sm; linarith only [this]
      have hδwL : 16 ≤ δ_w * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ hδw_pos).mp hL_δ; linarith only [this]
      have ht_lo_full : c_sm * Real.log (Y : ℝ) ≤ (t : ℝ) := by
        have h1 : ⌊c_sm * Real.log (Y : ℝ)⌋₊ < t := not_le.mp ht_sm
        have h2 := Nat.lt_floor_add_one (c_sm * Real.log (Y : ℝ))
        have h3 : (⌊c_sm * Real.log (Y : ℝ)⌋₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h1
        linarith only [h2, h3]
      have ht_lo : (c_sm / 2) * Real.log (Y : ℝ) ≤ (t : ℝ) := by
        have hs : (c_sm / 2) * Real.log (Y : ℝ) = (c_sm * Real.log (Y : ℝ)) / 2 := by ring
        linarith only [ht_lo_full, hcsmL, hs]
      have ht_hi : (t : ℝ) ≤ c_hi * Real.log (Y : ℝ) := by
        have h1 : (t : ℝ) ≤ c * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr ht_le) (Nat.floor_le (by positivity))
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogY_pos.le)
      set a : ℕ := ⌊(t : ℝ) / 2 - δ_w * Real.log (Y : ℝ)⌋₊
      set b : ℕ := ⌈(t : ℝ) / 2 + δ_w * Real.log (Y : ℝ)⌉₊
      have ha_ge : (c_sm / 8) * Real.log (Y : ℝ) ≤ (a : ℝ) := by
        have h1 : δ_w * Real.log (Y : ℝ) ≤ (c_sm / 8) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le
        have hfl := Nat.lt_floor_add_one ((t : ℝ) / 2 - δ_w * Real.log (Y : ℝ))
        have hs : c_sm * Real.log (Y : ℝ) = 8 * ((c_sm / 8) * Real.log (Y : ℝ)) := by ring
        linarith only [ht_lo_full, h1, hfl, hcsmL, hs]
      have ha1 : 1 ≤ a := by
        have hs : c_sm * Real.log (Y : ℝ) = 8 * ((c_sm / 8) * Real.log (Y : ℝ)) := by ring
        exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hcsmL, hs])
      have hab : a ≤ b := by
        have h1 : (a : ℝ) ≤ (t : ℝ) / 2 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
          have := mul_le_mul_of_nonneg_right (min_le_left (c_sm / 8) ((c_S - c_hi / 2) / 4)) hlogY_pos.le
          linarith only [ht_lo, this])
        have h2 : (t : ℝ) / 2 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
        exact_mod_cast (show (a : ℝ) ≤ (b : ℝ) by linarith only [h1, h2, hδwL])
      have hb_le_t : b ≤ t := by
        have h1 : (b : ℝ) < (t : ℝ) / 2 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : δ_w * Real.log (Y : ℝ) ≤ (c_sm / 8) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le
        exact_mod_cast (show (b : ℝ) ≤ (t : ℝ) by linarith only [h1, h2, ht_lo, hcsmL])
      have hb1_le_fl : b + 1 ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := by
        apply Nat.le_floor
        have h1 : (b : ℝ) < (t : ℝ) / 2 + δ_w * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : δ_w * Real.log (Y : ℝ) ≤ ((c_S - c_hi / 2) / 4) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hlogY_pos.le
        push_cast; linarith only [h1, h2, ht_hi, hδwL]
      -- Chernoff tail bounds for `syrSumLaw a (· > t - 1)` and `syrSumLaw (b + 1) (· ≤ t)`!
      have hch_lo : syrSumLaw a (fun S => t - 1 < S) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
        have hdev : syrSumLaw a (fun S => t - 1 < S) ≤
            syrSumLaw a (fun S => |(S : ℝ) - 2 * (a : ℝ)| ≥ δ_ch * (a : ℝ)) := by
          apply syrSumLaw_mono a; intro S hS
          have ha_le : (a : ℝ) ≤ (t : ℝ) / 2 - δ_w * Real.log (Y : ℝ) := Nat.floor_le (by
            have := mul_le_mul_of_nonneg_right (min_le_left (c_sm / 8) ((c_S - c_hi / 2) / 4)) hlogY_pos.le
            linarith only [ht_lo, this])
          have ha_cS : (a : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
            le_trans (by exact_mod_cast (show a ≤ b + 1 by omega))
              (le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity)))
          have hδ_b : δ_ch * (a : ℝ) ≤ δ_w * Real.log (Y : ℝ) := by
            dsimp only [δ_ch]
            have h1 := mul_le_mul_of_nonneg_left ha_cS (show 0 ≤ δ_w / (2 * c_S) by positivity)
            have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
              field_simp [hcS_pos.ne']
            linarith only [h1, h2, hδwL]
          have hSR : (t : ℝ) - 1 < (S : ℝ) := by
            have : ((t - 1 : ℕ) : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hS
            rwa [Nat.cast_sub ht1, Nat.cast_one] at this
          have hdiff : 2 * δ_w * Real.log (Y : ℝ) - 1 ≤ (S : ℝ) - 2 * (a : ℝ) := by linarith only [ha_le, hSR]
          rw [abs_of_nonneg (by linarith only [hdiff, hδwL])]; linarith only [hdiff, hδ_b, hδwL]
        have hch_b := hch ha1
        have hexp : Real.exp (-γ_ch * (a : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
          have harg : -γ_ch * (a : ℝ) ≤ -(γ_ch * c_sm / 8) * Real.log (Y : ℝ) := by nlinarith only [ha_ge, hγ_pos]
          exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
        linarith only [hdev, hch_b, hexp]
      have hch_hi : syrSumLaw (b + 1) (fun S => S ≤ t) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
        have hdev : syrSumLaw (b + 1) (fun S => S ≤ t) ≤
            syrSumLaw (b + 1) (fun S => |(S : ℝ) - 2 * ((b + 1 : ℕ) : ℝ)| ≥ δ_ch * ((b + 1 : ℕ) : ℝ)) := by
          apply syrSumLaw_mono (b + 1); intro S hS
          have hb_ge : (t : ℝ) / 2 + δ_w * Real.log (Y : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
          have hb1_cS : ((b + 1 : ℕ) : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
            le_trans (Nat.cast_le.mpr hb1_le_fl) (Nat.floor_le (by positivity))
          have hδ_b : δ_ch * ((b + 1 : ℕ) : ℝ) ≤ δ_w * Real.log (Y : ℝ) := by
            dsimp only [δ_ch]
            have h1 := mul_le_mul_of_nonneg_left hb1_cS (show 0 ≤ δ_w / (2 * c_S) by positivity)
            have h2 : δ_w / (2 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 2) * Real.log (Y : ℝ) := by
              field_simp [hcS_pos.ne']
            linarith only [h1, h2, hδwL]
          have hSR : (S : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hS
          have hdiff : 2 * δ_w * Real.log (Y : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ) - (S : ℝ) := by
            push_cast; linarith only [hb_ge, hSR]
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδwL])]; linarith only [hdiff, hδ_b, hδwL]
        have hch_b := hch (show 1 ≤ b + 1 by omega)
        have hb1_ge : (c_sm / 8) * Real.log (Y : ℝ) ≤ ((b + 1 : ℕ) : ℝ) :=
          le_trans ha_ge (by exact_mod_cast (show a ≤ b + 1 by omega))
        have hexp : Real.exp (-γ_ch * ((b + 1 : ℕ) : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
          have harg : -γ_ch * ((b + 1 : ℕ) : ℝ) ≤ -(γ_ch * c_sm / 8) * Real.log (Y : ℝ) := by
            nlinarith only [hb1_ge, hγ_pos]
          exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
        linarith only [hdev, hch_b, hexp]
      -- Split `probOddIcc_syrHitsHeight_eq_sum` and `syrSumProb_sum_Icc_eq_half` into `[1, a), [a, b], (b, t]`!
      rw [probOddIcc_syrHitsHeight_eq_sum Y t, ← syrSumProb_sum_Icc_eq_half ht1]
      have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 t, f k =
          (∑ k ∈ Finset.Ico 1 a, f k) + (∑ k ∈ Finset.Icc a b, f k) + (∑ k ∈ Finset.Ioc b t, f k) := by
        intro f
        have hU : Finset.Icc 1 t = Finset.Ico 1 a ∪ Finset.Icc a b ∪ Finset.Ioc b t := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]; omega
        have hd1 : Disjoint (Finset.Ico 1 a) (Finset.Icc a b) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Ico 1 a ∪ Finset.Icc a b) (Finset.Ioc b t) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
      rw [hsplit, hsplit]
      -- Main block `[a, b]` difference via `htv`:
      have hmid : |∑ k ∈ Finset.Icc a b, probOddIcc Y (fun n => (syracuseVals k n).sum = t) -
          ∑ k ∈ Finset.Icc a b, syrSumProb k t| ≤
          ((b + 1 - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ k ∈ Finset.Icc a b, |probOddIcc Y (fun n => (syracuseVals k n).sum = t) - syrSumProb k t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc a b, (K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [← syrSumLaw_eq_syrSumProb k t]
              exact htv hY2 (le_trans (le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ b)) hb1_le_fl) (fun S => S = t)
          _ = ((b + 1 - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
      -- Empirical tails (`k < a` implies `S_a > t`, `k > b` implies `S_{b+1} ≤ t`)!
      have hemp_lo : ∑ k ∈ Finset.Ico 1 a, probOddIcc Y (fun n => (syracuseVals k n).sum = t) ≤
          (K_tv + 2 * K_ch) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
        have hdisj_sum : ∑ k ∈ Finset.Ico 1 a, probOddIcc Y (fun n => (syracuseVals k n).sum = t) ≤
            probOddIcc Y (fun n => t - 1 < (syracuseVals a n).sum) := by
          unfold probOddIcc; rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hpair : Set.PairwiseDisjoint (↑(Finset.Ico 1 a) : Set ℕ)
              (fun k => (oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
            have hodd : Odd n := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have e1 : syracuseExpSum k₁ n = t := by rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp h1).2
            have e2 : syracuseExpSum k₂ n = t := by rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp h2).2
            exact hne ((syracuseExpSum_strictMono_of_odd hodd).injective (e1.trans e2.symm))
          have hsub_biU : (Finset.Ico 1 a).biUnion (fun k => (oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)) ⊆
              (oddIcc Y).filter (fun n => t - 1 < (syracuseVals a n).sum) := by
            intro n hn
            rcases Finset.mem_biUnion.mp hn with ⟨k, hk, hnk⟩
            rcases Finset.mem_filter.mp hnk with ⟨hnY, hSk⟩
            have hodd : Odd n := (Finset.mem_filter.mp hnY).2
            have hka : k < a := (Finset.mem_Ico.mp hk).2
            have hgt : syracuseExpSum k n < syracuseExpSum a n := syracuseExpSum_strictMono_of_odd hodd hka
            rw [← syracuseVals_sum_eq_expSum, ← syracuseVals_sum_eq_expSum] at hgt
            exact Finset.mem_filter.mpr ⟨hnY, by omega⟩
          have hcard := le_trans (le_of_eq (Finset.card_biUnion hpair).symm) (Finset.card_le_card hsub_biU)
          have hR : (∑ k ∈ Finset.Ico 1 a, (((oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)).card : ℝ)) ≤
              (((oddIcc Y).filter (fun n => t - 1 < (syracuseVals a n).sum)).card : ℝ) := by exact_mod_cast hcard
          have hsum_eq : (∑ k ∈ Finset.Ico 1 a,
              ((@Finset.filter _ (fun n => (syracuseVals k n).sum = t) (Classical.decPred _) (oddIcc Y)).card : ℝ)) =
              ∑ k ∈ Finset.Ico 1 a, (((oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)).card : ℝ) :=
            Finset.sum_congr rfl fun k _ => congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          have hrhs_eq : ((@Finset.filter _ (fun n => t - 1 < (syracuseVals a n).sum) (Classical.decPred _) (oddIcc Y)).card : ℝ) =
              (((oddIcc Y).filter (fun n => t - 1 < (syracuseVals a n).sum)).card : ℝ) :=
            congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          rw [hsum_eq, hrhs_eq]; exact hR
        have htv_a := (abs_le.mp (htv hY2 (le_trans (by omega : a ≤ b + 1) hb1_le_fl) (fun S => t - 1 < S))).2
        linarith only [hdisj_sum, htv_a, hch_lo]
      have hemp_hi : ∑ k ∈ Finset.Ioc b t, probOddIcc Y (fun n => (syracuseVals k n).sum = t) ≤
          (K_tv + 2 * K_ch) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
        have hdisj_sum : ∑ k ∈ Finset.Ioc b t, probOddIcc Y (fun n => (syracuseVals k n).sum = t) ≤
            probOddIcc Y (fun n => (syracuseVals (b + 1) n).sum ≤ t) := by
          unfold probOddIcc; rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hpair : Set.PairwiseDisjoint (↑(Finset.Ioc b t) : Set ℕ)
              (fun k => (oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
            have hodd : Odd n := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have e1 : syracuseExpSum k₁ n = t := by rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp h1).2
            have e2 : syracuseExpSum k₂ n = t := by rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp h2).2
            exact hne ((syracuseExpSum_strictMono_of_odd hodd).injective (e1.trans e2.symm))
          have hsub_biU : (Finset.Ioc b t).biUnion (fun k => (oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)) ⊆
              (oddIcc Y).filter (fun n => (syracuseVals (b + 1) n).sum ≤ t) := by
            intro n hn
            rcases Finset.mem_biUnion.mp hn with ⟨k, hk, hnk⟩
            rcases Finset.mem_filter.mp hnk with ⟨hnY, hSk⟩
            have hodd : Odd n := (Finset.mem_filter.mp hnY).2
            have hbk : b + 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            have hle_s : syracuseExpSum (b + 1) n ≤ syracuseExpSum k n :=
              (syracuseExpSum_strictMono_of_odd hodd).monotone hbk
            rw [← syracuseVals_sum_eq_expSum, ← syracuseVals_sum_eq_expSum] at hle_s
            exact Finset.mem_filter.mpr ⟨hnY, by omega⟩
          have hcard := le_trans (le_of_eq (Finset.card_biUnion hpair).symm) (Finset.card_le_card hsub_biU)
          have hR : (∑ k ∈ Finset.Ioc b t, (((oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)).card : ℝ)) ≤
              (((oddIcc Y).filter (fun n => (syracuseVals (b + 1) n).sum ≤ t)).card : ℝ) := by exact_mod_cast hcard
          have hsum_eq : (∑ k ∈ Finset.Ioc b t,
              ((@Finset.filter _ (fun n => (syracuseVals k n).sum = t) (Classical.decPred _) (oddIcc Y)).card : ℝ)) =
              ∑ k ∈ Finset.Ioc b t, (((oddIcc Y).filter (fun n => (syracuseVals k n).sum = t)).card : ℝ) :=
            Finset.sum_congr rfl fun k _ => congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          have hrhs_eq : ((@Finset.filter _ (fun n => (syracuseVals (b + 1) n).sum ≤ t) (Classical.decPred _) (oddIcc Y)).card : ℝ) =
              (((oddIcc Y).filter (fun n => (syracuseVals (b + 1) n).sum ≤ t)).card : ℝ) :=
            congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          rw [hsum_eq, hrhs_eq]; exact hR
        have htv_b := (abs_le.mp (htv hY2 hb1_le_fl (fun S => S ≤ t))).2
        linarith only [hdisj_sum, htv_b, hch_hi]
      -- Ideal tails via `syrSumLaw_gt_mono` and `syrSumLaw_le_antitone`!
      have hid_lo : ∑ k ∈ Finset.Ico 1 a, syrSumProb k t ≤
          (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
        calc _ ≤ ∑ _k ∈ Finset.Ico 1 a, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hka : k ≤ a := le_of_lt (Finset.mem_Ico.mp hk).2
              rw [← syrSumLaw_eq_syrSumProb k t]
              exact le_trans (syrSumLaw_mono k fun S hS => by omega : syrSumLaw k (fun S => S = t) ≤
                syrSumLaw k (fun S => t - 1 < S)) (le_trans (syrSumLaw_gt_mono hka le_rfl) hch_lo)
          _ = ((a - 1 : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (a : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le a 1)) (by positivity)
      have hid_hi : ∑ k ∈ Finset.Ioc b t, syrSumProb k t ≤
          ((t - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
        calc _ ≤ ∑ _k ∈ Finset.Ioc b t, (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hbk : b + 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
              rw [← syrSumLaw_eq_syrSumProb k t]
              exact le_trans (syrSumLaw_mono k fun S hS => by omega : syrSumLaw k (fun S => S = t) ≤
                syrSumLaw k (fun S => S ≤ t)) (le_trans (syrSumLaw_le_antitone hbk le_rfl) hch_hi)
          _ = ((t - b : ℕ) : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have hnn1 : 0 ≤ ∑ k ∈ Finset.Ico 1 a, probOddIcc Y (fun n => (syracuseVals k n).sum = t) :=
        Finset.sum_nonneg fun _ _ => probOddIcc_nonneg _ _
      have hnn2 : 0 ≤ ∑ k ∈ Finset.Ioc b t, probOddIcc Y (fun n => (syracuseVals k n).sum = t) :=
        Finset.sum_nonneg fun _ _ => probOddIcc_nonneg _ _
      have hnn3 : 0 ≤ ∑ k ∈ Finset.Ico 1 a, syrSumProb k t := Finset.sum_nonneg fun _ _ => syrSumProb_nonneg _ _
      have hnn4 : 0 ≤ ∑ k ∈ Finset.Ioc b t, syrSumProb k t := Finset.sum_nonneg fun _ _ => syrSumProb_nonneg _ _
      have htot_abs :
          |((∑ k ∈ Finset.Ico 1 a, probOddIcc Y (fun n => (syracuseVals k n).sum = t)) +
            (∑ k ∈ Finset.Icc a b, probOddIcc Y (fun n => (syracuseVals k n).sum = t)) +
            (∑ k ∈ Finset.Ioc b t, probOddIcc Y (fun n => (syracuseVals k n).sum = t))) -
          ((∑ k ∈ Finset.Ico 1 a, syrSumProb k t) +
            (∑ k ∈ Finset.Icc a b, syrSumProb k t) +
            (∑ k ∈ Finset.Ioc b t, syrSumProb k t))| ≤
          ((b + 1 - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
          2 * (K_tv + 2 * K_ch) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
          ((a : ℝ) + ((t - b : ℕ) : ℝ)) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
        rw [abs_le]
        have hm1 := (abs_le.mp hmid).1; have hm2 := (abs_le.mp hmid).2
        constructor <;> linarith only [hm1, hm2, hemp_lo, hemp_hi, hid_lo, hid_hi, hnn1, hnn2, hnn3, hnn4]
      have hlog_inv : Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) = 1 / Real.log (Y : ℝ) := by
        rw [Real.rpow_neg hlogY_pos.le, Real.rpow_natCast]; field_simp [hlogY_pos.ne']
      have hba1 : ((b + 1 - a : ℕ) : ℝ) + 2 ≤ (c_hi + 4) * Real.log (Y : ℝ) := by
        have h1 : b + 1 - a ≤ t + 1 := by omega
        have hR : ((b + 1 - a : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h1
        linarith only [hR, ht_hi, hL16]
      have hatb : (a : ℝ) + ((t - b : ℕ) : ℝ) + 2 ≤ (c_hi + 4) * Real.log (Y : ℝ) := by
        have h1 : a + (t - b) ≤ t := by omega
        have hR : (a : ℝ) + ((t - b : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
        linarith only [hR, ht_hi, hL16]
      have hfinal :
          ((b + 1 - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
          2 * (K_tv + 2 * K_ch) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
          ((a : ℝ) + ((t - b : ℕ) : ℝ)) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) ≤
          K / Real.log (Y : ℝ) := by
        have hrew : ((b + 1 - a : ℕ) : ℝ) * K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
            2 * (K_tv + 2 * K_ch) * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) +
            ((a : ℝ) + ((t - b : ℕ) : ℝ)) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ))) =
            ((((b + 1 - a : ℕ) : ℝ) + 2) * K_tv + (((a : ℝ) + ((t - b : ℕ) : ℝ)) + 2) * (2 * K_ch)) *
              (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by ring
        rw [hrew]
        have h1 : (((b + 1 - a : ℕ) : ℝ) + 2) * K_tv + (((a : ℝ) + ((t - b : ℕ) : ℝ)) + 2) * (2 * K_ch) ≤
            (K_tv * (c_hi + 4) + 8 * K_ch * (c_hi + 4)) * Real.log (Y : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right hba1 hK_tv.le
          have hb := mul_le_mul_of_nonneg_right hatb (by positivity : 0 ≤ 2 * K_ch)
          have hnn : 0 ≤ K_ch * (c_hi + 4) * Real.log (Y : ℝ) := by positivity
          linarith only [ha, hb, hnn]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)))
        rw [mul_assoc, hlog_inv, mul_one_div] at h2
        have hK_ge : K_tv * (c_hi + 4) + 8 * K_ch * (c_hi + 4) ≤ K :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_trans h2 (div_le_div_of_nonneg_right hK_ge hlogY_pos.le)
      exact le_trans htot_abs hfinal
    · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
      have htriv : |probOddIcc Y (syrHitsHeight t) - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [probOddIcc_nonneg Y (syrHitsHeight t), probOddIcc_le_one Y (syrHitsHeight t)]
      have h1 : (1 : ℝ) ≤ K / Real.log (Y : ℝ) := by
        rw [one_le_div hlogY_pos]; exact le_trans hlt.le (le_max_left _ _)
      linarith only [htriv, h1]

/-- **Universal Odd-Parity Convergence on `Finset.Icc 1 X` (`0 < c < 2 / log(4/3)`)**:
for EVERY `k : ℕ → ℕ` with `k X ≤ ⌊c * log X⌋₊` eventually (even fixed `k X = k₀`!),
`probIcc X (fun n => Odd (compIter (k X) n)) → 1 / 2`! -/
theorem probIcc_compIter_odd_tendsto_half {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X : ℕ => probIcc X (fun n => Odd (compIter (k X) n)))
      Filter.atTop (nhds (1 / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  have h1mη : 0 < 1 - η / 2 := by linarith only [hη1]
  obtain ⟨K_odd, hK_odd, hodd_half⟩ := probOddIcc_compIter_odd_half hc'_pos hc'_lt
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rcases Filter.eventually_atTop.mp hk_le with ⟨X₁, hX₁⟩
  set K_tot : ℝ := 4 + K_odd / (1 - η / 2)
  have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  set L_thr : ℝ := max 100 (max (64 / η ^ 2) (K_tot / δ + 1))
  set X₀ : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [Nat.le_ceil (Real.exp L_thr), hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
  have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
  have hLδ : K_tot / δ < Real.log (X : ℝ) :=
    lt_of_le_of_lt (by
      have h1 : K_tot / δ + 1 ≤ L_thr := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [h1]) hlog_gt
  set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
  have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
    have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
      linarith only [this]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
    exact_mod_cast h2
  have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith only [hL100])) hlog2.le
    have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
    have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
      have := mul_lt_mul_of_pos_right h1 hlog2
      rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
    have h3 := (Real.exp_lt_exp.mpr h2).le
    rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
      ← Real.log_pow, Real.exp_log (by positivity)] at h3
    have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
    linarith only [h3, h4]
  -- Split `Finset.Icc 1 X` at `V' := min (k X) V`!
  -- Wait: use `V` shells directly:
  --  * `v < min (k X) V`: `compIter (k X) (2^v * q) = compIter (k X - v) q`, odd freq `= 1/2 ± K_odd / ((1-η/2) log X)`
  --  * `v = k X` (if `k X < V`): `compIter (k X) (2^(k X) * q) = q` (100% odd, card `(X / 2^(k X) + 1) / 2`)
  --  * `v > k X`: `compIter (k X) (2^v * q) = 2^(v - k X) * q` (0% odd!)
  --  * `twoVal n ≥ V`: card `≤ X / log X`!
  -- Notice the exact cardinality identity:
  -- `∑_{v < min (k X) V} (1/2) * |oddIcc (X/2^v)| + (if k X < V then |oddIcc (X/2^(k X))| else 0) = X/2 ± (X / log X + 1)`!
  set S_hi := (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)
  have hcard_hi : (S_hi.card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
  -- Express `probIcc X (Odd ∘ compIter (k X))` using `sum_Icc_twoVal_decomp X V`!
  have hprob_eq : probIcc X (fun n => Odd (compIter (k X) n)) =
      (1 / (X : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (if Odd (compIter (k X) n) then (1 : ℂ) else 0)).re := by
    unfold probIcc
    rw [Finset.sum_boole, Complex.natCast_re]
    have hce : ((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card =
        (@Finset.filter _ (fun n => Odd (compIter (k X) n)) (Classical.decPred _) (Finset.Icc 1 X)).card :=
      filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
    rw [hce]; ring
  have htot_card : (X : ℝ) = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ) := by
    have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
      Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact h1
  -- Key counting identity when `k X < V`:
  -- `∑_{v = k X + 1}^{V - 1} |oddIcc (X / 2^v)| + |S_hi| = |{n ∈ Icc 1 X : k X + 1 ≤ twoVal n}| = X / 2^(k X + 1)`
  -- and `|oddIcc (X / 2^(k X))| = (X / 2^(k X) + 1) / 2 = X / 2^(k X + 1) + (0 or 1)`!
  have hV_shell_sum : ∀ v < V, v < k X →
      |((oddIcc (X / 2 ^ v)).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card -
        (1 / 2 : ℝ) * ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤
        ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := by
    intro v hv hvk
    obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 hL100 hLη h2V_le hv
    set Y : ℕ := X / 2 ^ v
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
      rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    set t : ℕ := k X - v
    have ht_le_Y : t ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hkR : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (by positivity))
      have hcc' : c ≤ c' * (1 - η / 2) := by
        dsimp only [η]; have : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
        linarith only [this, hc'_gt]
      calc (t : ℝ) ≤ (k X : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ ≤ c * Real.log (X : ℝ) := hkR
        _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogX_pos.le
        _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
        _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le
    have hb := hodd_half hY2 (by omega : 1 ≤ t) ht_le_Y
    have hcongr : (((oddIcc Y).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) / ((oddIcc Y).card : ℝ) =
        probOddIcc Y (fun q => Odd (compIter t q)) := by
      unfold probOddIcc; congr 1
      refine congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun q _ => ?_)
      rw [show k X = t + v by omega, compIter_add, compIter_two_pow_mul_jb]
    rw [← hcongr] at hb
    have hmul := mul_le_mul_of_nonneg_right hb hcard_pos.le
    have hlhs : |(((oddIcc Y).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) / ((oddIcc Y).card : ℝ) - 1 / 2| *
        ((oddIcc Y).card : ℝ) =
        |(((oddIcc Y).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) - (1 / 2 : ℝ) * ((oddIcc Y).card : ℝ)| := by
      conv_lhs => arg 2; rw [← abs_of_pos hcard_pos]
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hcard_pos.ne']
    rw [hlhs] at hmul
    have hdiv : K_odd / Real.log (Y : ℝ) ≤ K_odd / (1 - η / 2) / Real.log (X : ℝ) := by
      rw [div_div]; exact div_le_div_of_nonneg_left hK_odd.le (mul_pos h1mη hlogX_pos) hlogY_lo
    exact le_trans hmul (by
      have := mul_le_mul_of_nonneg_right hdiv hcard_pos.le
      linarith only [this])
  -- Compute exact real count of `Odd (compIter (k X) n)` on `Icc 1 X` via `sum_Icc_twoVal_decomp X V`!
  have hcount_diff :
      |(∑ n ∈ Finset.Icc 1 X, (if Odd (compIter (k X) n) then (1 : ℂ) else 0)).re - (1 / 2 : ℝ) * (X : ℝ)| ≤
        (X : ℝ) * (K_tot / Real.log (X : ℝ)) := by
    rw [sum_Icc_twoVal_decomp X V, Complex.add_re, Complex.re_sum]
    have hterm_re : ∀ v : ℕ, (∑ q ∈ oddIcc (X / 2 ^ v),
          if Odd (compIter (k X) (2 ^ v * q)) then (1 : ℂ) else 0).re =
        (((oddIcc (X / 2 ^ v)).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) := fun v => by
      rw [Finset.sum_boole, Complex.natCast_re]
    simp_rw [hterm_re]
    have hhi_re : 0 ≤ (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re ∧
        (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re ≤ (S_hi.card : ℝ) := by
      rw [Finset.sum_boole, Complex.natCast_re]
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_filter_le _ _)⟩
    by_cases hkV : k X < V
    · -- Split `Finset.range V` into `v < k X`, `v = k X`, and `k X < v < V`!
      have hsplit_V : ∀ f : ℕ → ℝ, ∑ v ∈ Finset.range V, f v =
          (∑ v ∈ Finset.range (k X), f v) + f (k X) + ∑ v ∈ Finset.Ioo (k X) V, f v := by
        intro f
        have hU : Finset.range V = Finset.range (k X) ∪ {k X} ∪ Finset.Ioo (k X) V := by
          ext v; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]; omega
        have hd1 : Disjoint (Finset.range (k X)) {k X} := by simp
        have hd2 : Disjoint (Finset.range (k X) ∪ {k X}) (Finset.Ioo (k X) V) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo] at h1 h2; omega
        rw [hU, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      -- At `v = k X`: all `q ∈ oddIcc (X / 2^(k X))` satisfy `Odd (compIter (k X) (2^(k X) * q))`!
      have hvk_eq : (((oddIcc (X / 2 ^ k X)).filter (fun q => Odd (compIter (k X) (2 ^ k X * q)))).card : ℝ) =
          ((oddIcc (X / 2 ^ k X)).card : ℝ) := by
        congr 1
        rw [Finset.filter_true_of_mem fun q hq => by rw [compIter_two_pow_mul_jb]; exact (Finset.mem_filter.mp hq).2]
      -- For `k X < v`: `compIter (k X) (2^v * q) = 2^(v - k X) * q` is ALWAYS EVEN!
      have hvgt_zero : ∀ v ∈ Finset.Ioo (k X) V,
          (((oddIcc (X / 2 ^ v)).filter (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) = 0 := by
        intro v hv
        have hgt : k X < v := (Finset.mem_Ioo.mp hv).1
        have hemp : (oddIcc (X / 2 ^ v)).filter (fun q => Odd (compIter (k X) (2 ^ v * q))) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hodd_ci⟩
          have hci := (compIter_and_oddCount_two_pow_mul_le (v := v) (r := k X) (q := q) (by omega)).1
          rw [hci] at hodd_ci
          have h2dvd : 2 ∣ 2 ^ (v - k X) * q := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q
          have hmod := Nat.odd_iff.mp hodd_ci
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      -- Compare `|oddIcc (X / 2^(k X))|` with `∑_{v > k X} |oddIcc (X / 2^v)| + |S_hi|`!
      have hge_k1_card : (∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ) =
          ((X / 2 ^ (k X + 1) : ℕ) : ℝ) := by
        have hdecomp1 := congrArg Complex.re (sum_Icc_twoVal_decomp X (k X + 1) (fun _ => (1 : ℂ)))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
          Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at hdecomp1
        have htail_k1 : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < k X + 1)).card : ℝ) =
            ((X / 2 ^ (k X + 1) : ℕ) : ℝ) := by
          congr 1
          rw [show X / 2 ^ (k X + 1) = (Finset.Icc 1 (X / 2 ^ (k X + 1))).card by rw [Nat.card_Icc, Nat.add_sub_cancel]]
          refine Finset.card_bij (fun n _ => n / 2 ^ (k X + 1)) ?_ ?_ ?_
          · intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hnIcc, hge⟩
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
            have h2 : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
            have hdvd : 2 ^ (k X + 1) ∣ n := by
              have hle : k X + 1 ≤ twoVal n := Nat.le_of_not_lt hge
              have hmul := twoVal_mul_stripTwos n
              refine ⟨2 ^ (twoVal n - (k X + 1)) * stripTwos n, ?_⟩
              rw [← mul_assoc, ← pow_add, show k X + 1 + (twoVal n - (k X + 1)) = twoVal n by omega, hmul]
            refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right h2⟩
            rcases hdvd with ⟨m, hm⟩
            have hm1 : 1 ≤ m := by
              by_contra h0; have : m = 0 := by omega
              rw [this, mul_zero] at hm; omega
            rw [hm, Nat.mul_div_cancel_left m (Nat.two_pow_pos _)]; exact hm1
          · intro n₁ hn₁ n₂ hn₂ heq
            have hle1 : k X + 1 ≤ twoVal n₁ := Nat.le_of_not_lt (Finset.mem_filter.mp hn₁).2
            have hle2 : k X + 1 ≤ twoVal n₂ := Nat.le_of_not_lt (Finset.mem_filter.mp hn₂).2
            have hd1 : 2 ^ (k X + 1) ∣ n₁ := ⟨2 ^ (twoVal n₁ - (k X + 1)) * stripTwos n₁, by
              rw [← mul_assoc, ← pow_add, show k X + 1 + (twoVal n₁ - (k X + 1)) = twoVal n₁ by omega, twoVal_mul_stripTwos]⟩
            have hd2 : 2 ^ (k X + 1) ∣ n₂ := ⟨2 ^ (twoVal n₂ - (k X + 1)) * stripTwos n₂, by
              rw [← mul_assoc, ← pow_add, show k X + 1 + (twoVal n₂ - (k X + 1)) = twoVal n₂ by omega, twoVal_mul_stripTwos]⟩
            calc n₁ = 2 ^ (k X + 1) * (n₁ / 2 ^ (k X + 1)) := (Nat.mul_div_cancel' hd1).symm
              _ = 2 ^ (k X + 1) * (n₂ / 2 ^ (k X + 1)) := by rw [heq]
              _ = n₂ := Nat.mul_div_cancel' hd2
          · intro m hm
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmX⟩
            have hle_X : 2 ^ (k X + 1) * m ≤ X := by
              have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (k X + 1))).mp hmX; linarith only [this]
            have hval : k X + 1 ≤ twoVal (2 ^ (k X + 1) * m) := by
              have hfact := twoVal_eq_factorization (2 ^ (k X + 1) * m)
              rw [hfact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; omega
            exact ⟨2 ^ (k X + 1) * m, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by positivity) (by omega)), hle_X⟩,
               by omega⟩, Nat.mul_div_cancel_left m (Nat.two_pow_pos _)⟩
        rw [hsplit_V] at htot_card
        have hrange_k1 : ∑ v ∈ Finset.range (k X + 1), ((oddIcc (X / 2 ^ v)).card : ℝ) =
            (∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)) + ((oddIcc (X / 2 ^ k X)).card : ℝ) :=
          Finset.sum_range_succ _ _
        linarith only [htot_card, hdecomp1, htail_k1, hrange_k1]
      have hbal : |((oddIcc (X / 2 ^ k X)).card : ℝ) -
          ((∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ))| ≤ 1 := by
        rw [hge_k1_card, oddIcc_card_eq]
        have hdiv_eq : X / 2 ^ (k X + 1) = (X / 2 ^ k X) / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hdiv_eq]
        set q := X / 2 ^ k X
        have h1 : q / 2 ≤ (q + 1) / 2 := Nat.div_le_div_right (by omega)
        have h2 : (q + 1) / 2 ≤ q / 2 + 1 := by omega
        have h1R : ((q / 2 : ℕ) : ℝ) ≤ (((q + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
        have h2R : (((q + 1) / 2 : ℕ) : ℝ) ≤ ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        rw [abs_le]; constructor <;> linarith only [h1R, h2R]
      rw [hsplit_V, hvk_eq, Finset.sum_eq_zero hvgt_zero, add_zero]
      rw [hsplit_V] at htot_card
      have hcard_lt : ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
        have hnn1 : 0 ≤ ((oddIcc (X / 2 ^ k X)).card : ℝ) := Nat.cast_nonneg _
        have hnn2 : 0 ≤ ∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hnn3 : 0 ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
        linarith only [htot_card, hnn1, hnn2, hnn3]
      have hlt_diff : |∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) -
          (1 / 2 : ℝ) * ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤
          (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ v ∈ Finset.range (k X), |(((oddIcc (X / 2 ^ v)).filter
              (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) -
              (1 / 2 : ℝ) * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ) *
                (K_odd / (1 - η / 2) / Real.log (X : ℝ)) :=
              Finset.sum_le_sum fun v hv => hV_shell_sum v (lt_trans (Finset.mem_range.mp hv) hkV) (Finset.mem_range.mp hv)
          _ = (∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)) *
                (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_lt (by positivity)
      have h1_le_Xlog : (1 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
        rw [one_le_div hlogX_pos]
        have := Real.add_one_le_exp (Real.log (X : ℝ))
        rw [Real.exp_log hX_pos] at this; linarith only [this]
      have hrew : ((∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) + ((oddIcc (X / 2 ^ k X)).card : ℝ) +
          (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re) - (1 / 2 : ℝ) * (X : ℝ) =
          ((∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
            (1 / 2 : ℝ) * ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)) +
          (1 / 2 : ℝ) * (((oddIcc (X / 2 ^ k X)).card : ℝ) -
            ((∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ))) +
          (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re := by
        linarith only [htot_card]
      rw [hrew]
      have habs_tot :
          |((∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
            (1 / 2 : ℝ) * ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)) +
          (1 / 2 : ℝ) * (((oddIcc (X / 2 ^ k X)).card : ℝ) -
            ((∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ))) +
          (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re| ≤
          (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) + (1 / 2 : ℝ) * 1 + (X : ℝ) / Real.log (X : ℝ) := by
        have h1 := abs_add_le
          (((∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
            (1 / 2 : ℝ) * ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ)) +
          (1 / 2 : ℝ) * (((oddIcc (X / 2 ^ k X)).card : ℝ) -
            ((∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ))))
          ((∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re)
        have h2 := abs_add_le
          ((∑ v ∈ Finset.range (k X), (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
            (1 / 2 : ℝ) * ∑ v ∈ Finset.range (k X), ((oddIcc (X / 2 ^ v)).card : ℝ))
          ((1 / 2 : ℝ) * (((oddIcc (X / 2 ^ k X)).card : ℝ) -
            ((∑ v ∈ Finset.Ioo (k X) V, ((oddIcc (X / 2 ^ v)).card : ℝ)) + (S_hi.card : ℝ))))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
        rw [abs_of_nonneg hhi_re.1] at h1
        linarith only [h1, h2, hlt_diff, hbal, hhi_re.2, hcard_hi]
      have hK_rew : (X : ℝ) * (K_tot / Real.log (X : ℝ)) =
          4 * ((X : ℝ) / Real.log (X : ℝ)) + (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := by
        dsimp only [K_tot]; ring
      linarith only [habs_tot, h1_le_Xlog, hK_rew]
    · -- Case `V ≤ k X`: EVERY `v < V` satisfies `v < k X`!
      have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
        linarith only [htot_card, Nat.cast_nonneg (α := ℝ) S_hi.card]
      have hV_diff : |∑ v ∈ Finset.range V, (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) -
          (1 / 2 : ℝ) * ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤
          (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ v ∈ Finset.range V, |(((oddIcc (X / 2 ^ v)).filter
              (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ) -
              (1 / 2 : ℝ) * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
                (K_odd / (1 - η / 2) / Real.log (X : ℝ)) :=
              Finset.sum_le_sum fun v hv => hV_shell_sum v (Finset.mem_range.mp hv) (by have := Finset.mem_range.mp hv; omega)
          _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
                (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_shells (by positivity)
      have hrew : ((∑ v ∈ Finset.range V, (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) +
          (∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re) - (1 / 2 : ℝ) * (X : ℝ) =
          ((∑ v ∈ Finset.range V, (((oddIcc (X / 2 ^ v)).filter
            (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
            (1 / 2 : ℝ) * ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) +
          ((∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re - (1 / 2 : ℝ) * (S_hi.card : ℝ)) := by
        linarith only [htot_card]
      rw [hrew]
      have hhi_abs : |(∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re - (1 / 2 : ℝ) * (S_hi.card : ℝ)| ≤
          (X : ℝ) / Real.log (X : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hhi_re.1, hhi_re.2, hcard_hi]
      have htri := abs_add_le
        ((∑ v ∈ Finset.range V, (((oddIcc (X / 2 ^ v)).filter
          (fun q => Odd (compIter (k X) (2 ^ v * q)))).card : ℝ)) -
          (1 / 2 : ℝ) * ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ))
        ((∑ n ∈ S_hi, if Odd (compIter (k X) n) then (1 : ℂ) else 0).re - (1 / 2 : ℝ) * (S_hi.card : ℝ))
      have hK_rew : (X : ℝ) * (K_tot / Real.log (X : ℝ)) =
          4 * ((X : ℝ) / Real.log (X : ℝ)) + (X : ℝ) * (K_odd / (1 - η / 2) / Real.log (X : ℝ)) := by
        dsimp only [K_tot]; ring
      have hnn : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
      linarith only [htri, hV_diff, hhi_abs, hK_rew, hnn]
  rw [Real.dist_eq, hprob_eq]
  have hfac : (1 / (X : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (if Odd (compIter (k X) n) then (1 : ℂ) else 0)).re - 1 / 2 =
      (1 / (X : ℝ)) * ((∑ n ∈ Finset.Icc 1 X, (if Odd (compIter (k X) n) then (1 : ℂ) else 0)).re - (1 / 2 : ℝ) * (X : ℝ)) := by
    field_simp [hX_pos.ne']
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (X : ℝ))]
  have hltδ : K_tot / Real.log (X : ℝ) < δ :=
    (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hδ).mp hLδ; linarith only [this])
  calc _ ≤ (1 / (X : ℝ)) * ((X : ℝ) * (K_tot / Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hcount_diff (by positivity)
    _ = K_tot / Real.log (X : ℝ) := by field_simp [hX_pos.ne']
    _ < δ := hltδ

/-- Helper: `distToInt (Int.fract y - Int.fract x - c) = distToInt (y - x - c)`. -/
private theorem distToInt_fract_sub_fract (y x c : ℝ) :
    distToInt (Int.fract y - Int.fract x - c) = distToInt (y - x - c) := by
  have h1 : Int.fract y - Int.fract x - c = (y - x - c) + (((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)) := by
    unfold Int.fract; push_cast; ring
  have hshift : ∀ (u : ℝ) (k : ℤ), distToInt (u + (k : ℝ)) = distToInt u := fun u k => by
    unfold distToInt; rw [Int.fract_add_intCast]
  rw [h1, hshift]

/-- **Part 4(a) — Exact Lag-`1` Two-Line Concentration Theorem**:
for EVERY base `B ≥ 2`, `ε > 0`, `0 < c < 2 / log(4/3)`, and `k X ≤ ⌊c * log X⌋₊` eventually,
the consecutive mantissa pair `(mantissa B (T^{k X} n), mantissa B (T^{k X + 1} n))` concentrates
strictly inside the `ε`-tube around the two 1D lines `y - x ≡ -log_B 2 (mod 1)` and
`y - x ≡ log_B(3/2) (mod 1)`: the probability outside both tubes vanishes (`→ 0`)! -/
theorem comp_lag1_two_line_concentration {B : ℕ} (hB : 2 ≤ B) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ =>
        probIcc X (fun n =>
          ε ≤ distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - (-logBase B 2)) ∧
          ε ≤ distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - logBase B (3 / 2))))
      Filter.atTop (nhds 0) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  set M_cut : ℕ := max 2 (⌈1 / (3 * ε * Real.log (B : ℝ))⌉₊ + 1)
  have hlt0 := probIcc_compIter_lt_tendsto_zero hc0 hclt hk_le M_cut
  refine squeeze_zero (fun X => probIcc_nonneg X _) (fun X => ?_) hlt0
  apply probIcc_mono X
  intro n _ houtside
  by_contra hge
  have hm_ge : M_cut ≤ compIter (k X) n := Nat.le_of_not_lt hge
  set m : ℕ := compIter (k X) n
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_eq : compIter (k X + 1) n = compStep m := by
    rw [show k X + 1 = 1 + k X by omega, compIter_add]; rfl
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- Even `m`: `compStep m = m / 2`, so `log_B(T^{k+1} n) - log_B(T^k n) = -log_B 2` identically!
    have hmod0 : m % 2 = 0 := by omega
    have hcs : compStep m = r := by rw [compStep_even hmod0]; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_eq : logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ) - (-logBase B 2) = 0 := by
      rw [hstep_eq, hcs]
      change logBase B (r : ℝ) - logBase B (m : ℝ) - (-logBase B 2) = 0
      unfold logBase
      have hm2r : (m : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show m = 2 * r by omega)
      rw [hm2r, Real.log_mul (by norm_num) hr_pos.ne']; ring
    have hdist0 : distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - (-logBase B 2)) = 0 := by
      unfold mantissa; rw [distToInt_fract_sub_fract, hlog_eq]; unfold distToInt; simp
    linarith only [houtside.1, hdist0, hε]
  · -- Odd `m`: `compStep m = (3m + 1)/2`, so error `= log(1 + 1/(3m)) / log B < ε`!
    have hmod1 : m % 2 = 1 := by omega
    have hcsR : (compStep m : ℝ) = (3 / 2 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
      have hcsN : 2 * compStep m = 3 * m + 1 := by rw [compStep_odd hmod1]; omega
      have hR : 2 * (compStep m : ℝ) = 3 * (m : ℝ) + 1 := by exact_mod_cast hcsN
      field_simp [hm_pos.ne']; linarith only [hR]
    have hlog_eq : logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ) - logBase B (3 / 2) =
        Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) := by
      rw [hstep_eq, hcsR]
      change logBase B ((3 / 2 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ)))) - logBase B (m : ℝ) - logBase B (3 / 2) = _
      unfold logBase
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm_pos.ne']; ring
    have herr_nn : 0 ≤ Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) :=
      div_nonneg (Real.log_nonneg (by
        have hnn : (0 : ℝ) ≤ 1 / (3 * (m : ℝ)) := by positivity
        linarith only [hnn])) hlogB.le
    have herr_lt : Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) < ε := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (m : ℝ)))
      have h2 : Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) ≤ 1 / (3 * (m : ℝ) * Real.log (B : ℝ)) := by
        calc _ ≤ (1 / (3 * (m : ℝ))) / Real.log (B : ℝ) := div_le_div_of_nonneg_right (by linarith only [h1]) hlogB.le
          _ = 1 / (3 * (m : ℝ) * Real.log (B : ℝ)) := by ring
      have hm_gt : 1 / (3 * ε * Real.log (B : ℝ)) < (m : ℝ) := by
        have h1' : ⌈1 / (3 * ε * Real.log (B : ℝ))⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm_ge
        have hR : (⌈1 / (3 * ε * Real.log (B : ℝ))⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1'
        linarith only [Nat.le_ceil (1 / (3 * ε * Real.log (B : ℝ))), hR]
      have h3 : 1 / (3 * (m : ℝ) * Real.log (B : ℝ)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < 3 * ε * Real.log (B : ℝ))).mp hm_gt
        nlinarith only [this]
      linarith only [h2, h3]
    have hdist_le : distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - logBase B (3 / 2)) ≤
        Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) := by
      unfold mantissa; rw [distToInt_fract_sub_fract, hlog_eq]
      have hle_abs : distToInt (Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ)) ≤
          |Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ)| := by
        set u := Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ)
        by_cases hu1 : u < 1
        · unfold distToInt
          have hfl0 : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨herr_nn, hu1⟩
          have hfr : Int.fract u = u := by unfold Int.fract; rw [hfl0]; simp
          rw [hfr, abs_of_nonneg herr_nn]; exact min_le_left _ _
        · have hu_ge1 : 1 ≤ u := not_lt.mp hu1
          have h1 : distToInt u ≤ 1 := by unfold distToInt; exact le_trans (min_le_left _ _) (Int.fract_lt_one u).le
          rw [abs_of_nonneg herr_nn]; linarith only [h1, hu_ge1]
      rwa [abs_of_nonneg herr_nn] at hle_abs
    linarith only [houtside.2, hdist_le, herr_lt]

/-- **Part 4(b) — Exact Lag-`1` Cross-Harmonic Limit Theorem (ALL `B ≥ 2`, ALL `h : ℤ`)**:
`(1/X) ∑_{n=1}^X eUnit (h * (log_B(T^{k X + 1} n) - log_B(T^{k X} n))) → (1/2) * (eUnit (-h log_B 2) + eUnit (h log_B (3/2)))`! -/
theorem comp_lag1_cross_harmonic_tendsto {B : ℕ} (hB : 2 ≤ B) (h : ℤ)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X,
          eUnit ((h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ))))
      Filter.atTop
      (nhds ((1 / 2 : ℂ) * (eUnit (-((h : ℝ) * logBase B 2)) + eUnit ((h : ℝ) * logBase B (3 / 2))))) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  set zE : ℂ := eUnit (-((h : ℝ) * logBase B 2))
  set zO : ℂ := eUnit ((h : ℝ) * logBase B (3 / 2))
  have hodd_lim := probIcc_compIter_odd_tendsto_half hc0 hclt hk_le
  -- First show the ideal parity average `probIcc(Odd) * zO + (1 - probIcc(Odd)) * zE → (1/2)*(zE + zO)`.
  have hpar_lim : Filter.Tendsto
      (fun X : ℕ =>
        ((probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zO +
        ((1 - probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zE)
      Filter.atTop (nhds ((1 / 2 : ℂ) * (zE + zO))) := by
    have h1 : Filter.Tendsto (fun X : ℕ => ((probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ))
        Filter.atTop (nhds ((1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hodd_lim
    have h2 : Filter.Tendsto (fun X : ℕ => ((1 - probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ))
        Filter.atTop (nhds (((1 - 1 / 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto (1 - 1 / 2 : ℝ)).comp (tendsto_const_nhds.sub hodd_lim)
    have h3 := (h1.mul_const zO).add (h2.mul_const zE)
    have hlim_eq : ((1 / 2 : ℝ) : ℂ) * zO + ((1 - 1 / 2 : ℝ) : ℂ) * zE = (1 / 2 : ℂ) * (zE + zO) := by
      push_cast; ring
    rwa [hlim_eq] at h3
  -- Show the difference between the true cross-harmonic average and the parity average vanishes!
  have hdiff_zero : Filter.Tendsto (fun X : ℕ =>
      ((((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X,
        eUnit ((h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ)))) -
      (((probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zO +
        ((1 - probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zE))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set M_cut : ℕ := max 2 (⌈4 * Real.pi * ((|h| : ℝ) + 1) / (3 * δ * Real.log (B : ℝ))⌉₊ + 1)
    have hlt0 := probIcc_compIter_lt_tendsto_zero hc0 hclt hk_le M_cut
    rcases Metric.tendsto_atTop.mp hlt0 (δ / 4) (by positivity) with ⟨X₁, hX₁⟩
    refine ⟨max X₁ 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpar_rew : ((probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zO +
        ((1 - probIcc X (fun n => Odd (compIter (k X) n)) : ℝ) : ℂ) * zE =
        (((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, (if Odd (compIter (k X) n) then zO else zE) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_add]
      have hcard_tot : ((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card +
          ((Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n))).card = X := by
        have hdisj : Disjoint ((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n)))
            ((Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n))) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n)) ∪
            (Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n)) = Finset.Icc 1 X := by
          ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc, Nat.add_sub_cancel]
      have hce : ((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card =
          (@Finset.filter _ (fun n => Odd (compIter (k X) n)) (Classical.decPred _) (Finset.Icc 1 X)).card :=
        filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
      have hsub_R : ((((Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n))).card : ℝ)) =
          (X : ℝ) - (((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card : ℝ) := by
        have hR : (((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card : ℝ) +
            (((Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n))).card : ℝ) = (X : ℝ) := by
          exact_mod_cast hcard_tot
        linarith only [hR]
      unfold probIcc
      rw [← hce]
      have hXneC : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_C : ((((Finset.Icc 1 X).filter (fun n => ¬ Odd (compIter (k X) n))).card : ℕ) : ℂ) =
          (X : ℂ) - ((((Finset.Icc 1 X).filter (fun n => Odd (compIter (k X) n))).card : ℕ) : ℂ) := by
        exact_mod_cast hsub_R
      rw [hsub_C]; push_cast; field_simp [hXneC]
    rw [dist_zero_right, hpar_rew, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    set Bad : Finset ℕ := (Finset.Icc 1 X).filter (fun n => compIter (k X) n < M_cut)
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        ‖eUnit ((h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ))) -
          (if Odd (compIter (k X) n) then zO else zE)‖ ≤
          if n ∈ Bad then (2 : ℝ) else δ / 2 := by
      intro n hn
      by_cases hnb : n ∈ Bad
      · simp only [hnb, ↓reduceIte]
        have h1 : ‖if Odd (compIter (k X) n) then zO else zE‖ = 1 := by
          split_ifs <;> simp [zO, zE, eUnit_norm]
        calc _ ≤ ‖eUnit _‖ + ‖if Odd (compIter (k X) n) then zO else zE‖ := norm_sub_le _ _
          _ = 2 := by rw [eUnit_norm, h1]; norm_num
      · simp only [hnb, ↓reduceIte]
        have hm_ge : M_cut ≤ compIter (k X) n := by
          by_contra hlt; exact hnb (Finset.mem_filter.mpr ⟨hn, not_le.mp hlt⟩)
        set m : ℕ := compIter (k X) n
        have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep_eq : compIter (k X + 1) n = compStep m := by
          rw [show k X + 1 = 1 + k X by omega, compIter_add]; rfl
        by_cases hodd_m : Odd m
        · change ‖_ - (if Odd m then zO else zE)‖ ≤ _
          simp only [hodd_m, ↓reduceIte]
          have hmod1 : m % 2 = 1 := Nat.odd_iff.mp hodd_m
          have hcsR : (compStep m : ℝ) = (3 / 2 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
            have hcsN : 2 * compStep m = 3 * m + 1 := by rw [compStep_odd hmod1]; omega
            have hR : 2 * (compStep m : ℝ) = 3 * (m : ℝ) + 1 := by exact_mod_cast hcsN
            field_simp [hm_pos.ne']; linarith only [hR]
          have hdiff : (h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ)) -
              (h : ℝ) * logBase B (3 / 2) =
              (h : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) := by
            rw [hstep_eq, hcsR]
            change (h : ℝ) * (logBase B ((3 / 2 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ)))) - logBase B (m : ℝ)) -
              (h : ℝ) * logBase B (3 / 2) = _
            unfold logBase
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm_pos.ne']; ring
          have herr_nn : 0 ≤ Real.log (1 + 1 / (3 * (m : ℝ))) :=
            Real.log_nonneg (by
              have hnn : (0 : ℝ) ≤ 1 / (3 * (m : ℝ)) := by positivity
              linarith only [hnn])
          have herr_le : Real.log (1 + 1 / (3 * (m : ℝ))) ≤ 1 / (3 * (m : ℝ)) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (m : ℝ)))
            linarith only [this]
          have hm_gt : 4 * Real.pi * ((|h| : ℝ) + 1) / (3 * δ * Real.log (B : ℝ)) < (m : ℝ) := by
            have h1' : ⌈4 * Real.pi * ((|h| : ℝ) + 1) / (3 * δ * Real.log (B : ℝ))⌉₊ + 1 ≤ m :=
              le_trans (le_max_right _ _) hm_ge
            have hR : (⌈4 * Real.pi * ((|h| : ℝ) + 1) / (3 * δ * Real.log (B : ℝ))⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
              exact_mod_cast h1'
            linarith only [Nat.le_ceil (4 * Real.pi * ((|h| : ℝ) + 1) / (3 * δ * Real.log (B : ℝ))), hR]
          dsimp only [zO]
          calc ‖eUnit _ - eUnit _‖
              ≤ 2 * Real.pi * |(h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ)) -
                  (h : ℝ) * logBase B (3 / 2)| := norm_eUnit_sub_eUnit_le _ _
            _ = 2 * Real.pi * (|h| : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) := by
                rw [hdiff, abs_div, abs_of_pos hlogB, abs_mul, abs_of_nonneg herr_nn]; ring
            _ ≤ 2 * Real.pi * ((|h| : ℝ) + 1) / (3 * (m : ℝ) * Real.log (B : ℝ)) := by
                have h1 : (|h| : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) ≤ ((|h| : ℝ) + 1) * (1 / (3 * (m : ℝ))) :=
                  mul_le_mul (by linarith only) herr_le herr_nn (by positivity)
                have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)) hlogB.le
                have hrew0 : 2 * Real.pi * (|h| : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) / Real.log (B : ℝ) =
                    2 * Real.pi * ((|h| : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ)))) / Real.log (B : ℝ) := by ring
                have hrew : 2 * Real.pi * (((|h| : ℝ) + 1) * (1 / (3 * (m : ℝ)))) / Real.log (B : ℝ) =
                    2 * Real.pi * ((|h| : ℝ) + 1) / (3 * (m : ℝ) * Real.log (B : ℝ)) := by ring
                linarith only [h2, hrew0, hrew]
            _ ≤ δ / 2 := by
                rw [div_le_iff₀ (by positivity)]
                have h1 := (div_lt_iff₀ (by positivity : 0 < 3 * δ * Real.log (B : ℝ))).mp hm_gt
                nlinarith only [h1]
        · change ‖_ - (if Odd m then zO else zE)‖ ≤ _
          simp only [hodd_m, ↓reduceIte]
          have hmod0 : m % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd_m)
          have hcsR : (compStep m : ℝ) = (m : ℝ) / 2 := by
            have hcsN : 2 * compStep m = m := by rw [compStep_even hmod0]; omega
            have hR : 2 * (compStep m : ℝ) = (m : ℝ) := by exact_mod_cast hcsN
            linarith only [hR]
          have harg_eq : (h : ℝ) * (logBase B (compIter (k X + 1) n : ℝ) - logBase B (compIter (k X) n : ℝ)) =
              -((h : ℝ) * logBase B 2) := by
            rw [hstep_eq, hcsR]
            change (h : ℝ) * (logBase B ((m : ℝ) / 2) - logBase B (m : ℝ)) = _
            unfold logBase; rw [Real.log_div hm_pos.ne' (by norm_num)]; ring
          dsimp only [zE]; rw [harg_eq, sub_self, norm_zero]; positivity
    have hbad_lt : (Bad.card : ℝ) / (X : ℝ) < δ / 4 := by
      have hb := hX₁ X (le_trans (le_max_left _ _) hX)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)] at hb
      unfold probIcc at hb
      have hce : Bad.card = (@Finset.filter _ (fun n => compIter (k X) n < M_cut)
          (Classical.decPred _) (Finset.Icc 1 X)).card :=
        filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
      rwa [← hce] at hb
    calc (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, _‖
        ≤ (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, ‖_‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, (if n ∈ Bad then (2 : ℝ) else δ / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ ≤ (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, ((if n ∈ Bad then (2 : ℝ) else 0) + δ / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith only [hδ]) (by positivity)
      _ = 2 * ((Bad.card : ℝ) / (X : ℝ)) + δ / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.sum_const, nsmul_eq_mul]
          field_simp [hX_pos.ne']; ring
      _ < δ := by linarith only [hbad_lt]
  have hcomb := hdiff_zero.add hpar_lim
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => ?_
  ring

/-- **Exact Non-Vanishing Characterization of the Lag-`1` Cross-Harmonic Limit (`B ≥ 3`)**:
`(1/2)(eUnit(-log_B 2) + eUnit(log_B(3/2))) ≠ 0 ↔ B ≠ 9` (and at `B = 9`, the `h = 2` harmonic
converges to `eUnit(-2 log_9 2)` of norm `1 ≠ 0`!). -/
theorem lag1_limit_ne_zero_iff {B : ℕ} (hB : 3 ≤ B) :
    ((1 / 2 : ℂ) * (eUnit (-logBase B 2) + eUnit (logBase B (3 / 2))) ≠ 0) ↔ B ≠ 9 := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hfac : (1 / 2 : ℂ) * (eUnit (-logBase B 2) + eUnit (logBase B (3 / 2))) =
      eUnit (-logBase B 2) * (((1 : ℂ) + eUnit (logBase B 3)) / 2) := by
    have hsum : -logBase B 2 + logBase B 3 = logBase B (3 / 2) := by
      unfold logBase; rw [Real.log_div (by norm_num) (by norm_num)]; ring
    symm; rw [mul_div_assoc', mul_add, mul_one, ← eUnit_add, hsum]; ring
  rw [hfac]
  have he_ne0 : eUnit (-logBase B 2) ≠ 0 := by
    intro h0; have := eUnit_norm (-logBase B 2); rw [h0, norm_zero] at this; norm_num at this
  have hnorm_iff : eUnit (-logBase B 2) * (((1 : ℂ) + eUnit (logBase B 3)) / 2) ≠ 0 ↔
      Real.cos (Real.pi * logBase B 3) ≠ 0 := by
    rw [ne_eq, mul_eq_zero, not_or]
    have hnorm_z : (((1 : ℂ) + eUnit (logBase B 3)) / 2) ≠ 0 ↔ Real.cos (Real.pi * logBase B 3) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_half_one_add_eUnit_eq_abs_cos, abs_ne_zero]
    exact ⟨fun h => hnorm_z.mp h.2, fun h => ⟨he_ne0, hnorm_z.mpr h⟩⟩
  rw [hnorm_iff]
  have hpos_arg : 0 < logBase B 3 := div_pos hlog3 hlogB
  have hle1_arg : logBase B 3 ≤ 1 := by
    unfold logBase; rw [div_le_one hlogB]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hcos_zero_iff : Real.cos (Real.pi * logBase B 3) = 0 ↔ logBase B 3 = 1 / 2 := by
    constructor
    · intro h0
      rcases Real.cos_eq_zero_iff.mp h0 with ⟨k, hk⟩
      have hpi : 0 < Real.pi := Real.pi_pos
      have hk_eq : logBase B 3 = (k : ℝ) + 1 / 2 := by
        have h1 : Real.pi * logBase B 3 = Real.pi * ((k : ℝ) + 1 / 2) := by linarith only [hk]
        exact mul_left_cancel₀ hpi.ne' h1
      have hk0 : k = 0 := by
        have hlo : (-1 : ℝ) / 2 < (k : ℝ) := by linarith only [hpos_arg, hk_eq]
        have hhi : (k : ℝ) ≤ 1 / 2 := by linarith only [hle1_arg, hk_eq]
        have h1 : (-1 : ℤ) < k := by
          by_contra hnot; have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          linarith only [this, hlo]
        have h2 : k < 1 := by
          by_contra hnot; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          linarith only [this, hhi]
        omega
      rw [hk_eq, hk0]; norm_num
    · intro heq; rw [heq, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hhalf_iff : logBase B 3 = 1 / 2 ↔ B = 9 := by
    unfold logBase
    rw [div_eq_iff hlogB.ne']
    constructor
    · intro h1
      have h2 : Real.log ((3 ^ 2 : ℕ) : ℝ) = Real.log (B : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; linarith only [h1]
      have h3 := congrArg Real.exp h2
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h3
      have h4 : 9 = B := by exact_mod_cast h3
      exact h4.symm
    · rintro rfl
      have h9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by
        rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [h9]; ring
  rw [ne_eq, hcos_zero_iff, hhalf_iff]

/-- **Lag-`1` Harmonic-`2` Obstruction at `B = 9`**: at `B = 9`, the `h = 2` cross-harmonic
converges to `eUnit (-2 * logBase 9 2)`, which has norm `1 ≠ 0`! -/
theorem comp_lag1_base9_harmonic2_tendsto {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X,
          eUnit ((2 : ℝ) * (logBase 9 (compIter (k X + 1) n : ℝ) - logBase 9 (compIter (k X) n : ℝ))))
      Filter.atTop (nhds (eUnit (-(2 * logBase 9 2)))) := by
  have h := comp_lag1_cross_harmonic_tendsto (B := 9) (by decide) 2 hc0 hclt hk_le
  have hlim : (1 / 2 : ℂ) * (eUnit (-((2 : ℝ) * logBase 9 2)) + eUnit ((2 : ℝ) * logBase 9 (3 / 2))) =
      eUnit (-(2 * logBase 9 2)) := by
    have hlog9 : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by
      rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hshift : (2 : ℝ) * logBase 9 (3 / 2) = -(2 * logBase 9 2) + ((1 : ℤ) : ℝ) := by
      unfold logBase; rw [Real.log_div (by norm_num) (by norm_num), hlog9]
      have h3ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      push_cast; field_simp [h3ne]; ring
    rw [hshift, eUnit_add_int]; ring
  rw [Int.cast_ofNat] at h
  rwa [hlim] at h

/-- **Part 4(c) — Universal Refutation of Lag-`1` 2D Joint Benford Independence (`∀ B ≥ 2`)**:
for EVERY base `B ≥ 2` (including `B = 9` and `B = 10`!), the pair `(mantissa B (T^{k X} n), mantissa B (T^{k X + 1} n))`
FAILS 2D box equidistribution on `[0, 1)^2`! -/
theorem comp_lag1_joint_independence_fails {B : ℕ} (hB : 2 ≤ B)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_le : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ¬ (∀ u₁ v₁ u₂ v₂ : ℝ, 0 ≤ u₁ → u₁ < v₁ → v₁ ≤ 1 → 0 ≤ u₂ → u₂ < v₂ → v₂ ≤ 1 →
        Filter.Tendsto (fun X : ℕ =>
          probIcc X (fun n =>
            (u₁ ≤ mantissa B (compIter (k X) n) ∧ mantissa B (compIter (k X) n) < v₁) ∧
            (u₂ ≤ mantissa B (compIter (k X + 1) n) ∧ mantissa B (compIter (k X + 1) n) < v₂)))
          Filter.atTop (nhds ((v₁ - u₁) * (v₂ - u₂)))) := by
  intro hequi
  -- Pick a point `t₀ ∈ [0, 1)` at distance `≥ 1 / 6` (mod 1) from BOTH `-logBase B 2` and `logBase B (3/2)`!
  -- Out of the 3 points `0, 1/3, 2/3` (pairwise `distToInt ≥ 1/3`), at least one has `distToInt ≥ 1/6` from both!
  set a₁ : ℝ := -logBase B 2
  set a₂ : ℝ := logBase B (3 / 2)
  have htri_d : ∀ x y z : ℝ, distToInt (x - z) ≤ distToInt (x - y) + distToInt (y - z) := by
    intro x y z
    have hle : ∀ u : ℝ, ∃ m : ℤ, |u - (m : ℝ)| = distToInt u := fun u => by
      unfold distToInt
      by_cases h : Int.fract u ≤ 1 - Int.fract u
      · refine ⟨⌊u⌋, ?_⟩
        rw [min_eq_left h, show u - (⌊u⌋ : ℝ) = Int.fract u from rfl, abs_of_nonneg (Int.fract_nonneg u)]
      · refine ⟨⌊u⌋ + 1, ?_⟩
        rw [min_eq_right (le_of_not_ge h)]
        have h1 : u - ((⌊u⌋ + 1 : ℤ) : ℝ) = Int.fract u - 1 := by unfold Int.fract; push_cast; ring
        rw [h1, abs_of_nonpos (by linarith only [Int.fract_lt_one u])]; ring
    have hmin : ∀ (u : ℝ) (m : ℤ), distToInt u ≤ |u - (m : ℝ)| := fun u m => by
      have hshift : distToInt u = distToInt (u - (m : ℝ)) := by
        have : u - (m : ℝ) = u + ((-m : ℤ) : ℝ) := by push_cast; ring
        rw [this]; unfold distToInt; rw [Int.fract_add_intCast]
      rw [hshift]
      set v := u - (m : ℝ)
      by_cases hv : |v| < 1
      · rcases le_or_gt 0 v with hv0 | hv0
        · have hfl : ⌊v⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hv0, by rwa [abs_of_nonneg hv0] at hv⟩
          have hfr : Int.fract v = v := by unfold Int.fract; rw [hfl]; simp
          unfold distToInt; rw [hfr, abs_of_nonneg hv0]; exact min_le_left _ _
        · have hfl : ⌊v⌋ = -1 := Int.floor_eq_iff.mpr ⟨by rw [abs_of_neg hv0] at hv; push_cast; linarith only [hv], by push_cast; linarith only [hv0]⟩
          have hfr : Int.fract v = v + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
          unfold distToInt; rw [hfr, abs_of_neg hv0]
          exact le_trans (min_le_right _ _) (by linarith only)
      · have hge1 : 1 ≤ |v| := not_lt.mp hv
        exact le_trans (by unfold distToInt; exact le_trans (min_le_left _ _) (Int.fract_lt_one v).le) hge1
    rcases hle (x - y) with ⟨m₁, hm₁⟩
    rcases hle (y - z) with ⟨m₂, hm₂⟩
    calc distToInt (x - z) ≤ |(x - z) - ((m₁ + m₂ : ℤ) : ℝ)| := hmin (x - z) (m₁ + m₂)
      _ = |((x - y) - (m₁ : ℝ)) + ((y - z) - (m₂ : ℝ))| := by push_cast; ring_nf
      _ ≤ |(x - y) - (m₁ : ℝ)| + |(y - z) - (m₂ : ℝ)| := abs_add_le _ _
      _ = distToInt (x - y) + distToInt (y - z) := by rw [hm₁, hm₂]
  have hd_third : ∀ p q : Fin 3, p ≠ q → (1 / 3 : ℝ) ≤ distToInt (((p.val : ℝ) / 3) - ((q.val : ℝ) / 3)) := by
    have h13 : (1 / 3 : ℝ) ≤ distToInt (1 / 3) := by
      unfold distToInt Int.fract
      rw [Int.floor_eq_zero_iff.mpr (by norm_num : (0 : ℝ) ≤ 1 / 3 ∧ (1 / 3 : ℝ) < 1)]; norm_num
    have h23 : (1 / 3 : ℝ) ≤ distToInt (2 / 3) := by
      unfold distToInt Int.fract
      rw [Int.floor_eq_zero_iff.mpr (by norm_num : (0 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) < 1)]; norm_num
    have hm13 : (1 / 3 : ℝ) ≤ distToInt (-(1 / 3)) := by rw [distToInt_neg]; exact h13
    have hm23 : (1 / 3 : ℝ) ≤ distToInt (-(2 / 3)) := by rw [distToInt_neg]; exact h23
    intro p q hpq
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · simpa using hm13
    · simpa using hm23
    · simpa using h13
    · exact absurd rfl hpq
    · dsimp only; rw [show ((1 : ℕ) : ℝ) / 3 - ((2 : ℕ) : ℝ) / 3 = -(1 / 3) by norm_num]; exact hm13
    · simpa using h23
    · dsimp only; rw [show ((2 : ℕ) : ℝ) / 3 - ((1 : ℕ) : ℝ) / 3 = 1 / 3 by norm_num]; exact h13
    · exact absurd rfl hpq
  have hex_t0 : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ 2 / 3 ∧
      (1 / 6 : ℝ) ≤ distToInt (t₀ - a₁) ∧ (1 / 6 : ℝ) ≤ distToInt (t₀ - a₂) := by
    by_contra hnone
    -- Each `p : Fin 3` fails at least one of `a₁` or `a₂` (`distToInt < 1/6`). By pigeonhole on 3 points & 2 targets, two collide!
    have hfail : ∀ p : Fin 3, distToInt ((p.val : ℝ) / 3 - a₁) < 1 / 6 ∨ distToInt ((p.val : ℝ) / 3 - a₂) < 1 / 6 := by
      intro p
      by_contra hok
      have hge1 : 1 / 6 ≤ distToInt ((p.val : ℝ) / 3 - a₁) := not_lt.mp (fun h => hok (Or.inl h))
      have hge2 : 1 / 6 ≤ distToInt ((p.val : ℝ) / 3 - a₂) := not_lt.mp (fun h => hok (Or.inr h))
      have hle23 : (p.val : ℝ) / 3 ≤ 2 / 3 := by fin_cases p <;> norm_num
      exact hnone ⟨(p.val : ℝ) / 3, by positivity, hle23, hge1, hge2⟩
    have hcol : ∀ p q : Fin 3, p ≠ q →
        ¬ (distToInt ((p.val : ℝ) / 3 - a₁) < 1 / 6 ∧ distToInt ((q.val : ℝ) / 3 - a₁) < 1 / 6) ∧
        ¬ (distToInt ((p.val : ℝ) / 3 - a₂) < 1 / 6 ∧ distToInt ((q.val : ℝ) / 3 - a₂) < 1 / 6) := by
      intro p q hpq
      have hsep := hd_third p q hpq
      constructor
      · rintro ⟨h1, h2⟩
        have hsym : distToInt (a₁ - (q.val : ℝ) / 3) = distToInt ((q.val : ℝ) / 3 - a₁) := by
          rw [show a₁ - (q.val : ℝ) / 3 = -((q.val : ℝ) / 3 - a₁) by ring, distToInt_neg]
        have ht := htri_d ((p.val : ℝ) / 3) a₁ ((q.val : ℝ) / 3)
        rw [hsym] at ht; linarith only [hsep, ht, h1, h2]
      · rintro ⟨h1, h2⟩
        have hsym : distToInt (a₂ - (q.val : ℝ) / 3) = distToInt ((q.val : ℝ) / 3 - a₂) := by
          rw [show a₂ - (q.val : ℝ) / 3 = -((q.val : ℝ) / 3 - a₂) by ring, distToInt_neg]
        have ht := htri_d ((p.val : ℝ) / 3) a₂ ((q.val : ℝ) / 3)
        rw [hsym] at ht; linarith only [hsep, ht, h1, h2]
    rcases hfail 0 with h0 | h0 <;> rcases hfail 1 with h1 | h1 <;> rcases hfail 2 with h2 | h2
    · exact (hcol 0 1 (by decide)).1 ⟨h0, h1⟩
    · exact (hcol 0 1 (by decide)).1 ⟨h0, h1⟩
    · exact (hcol 0 2 (by decide)).1 ⟨h0, h2⟩
    · exact (hcol 1 2 (by decide)).2 ⟨h1, h2⟩
    · exact (hcol 1 2 (by decide)).1 ⟨h1, h2⟩
    · exact (hcol 0 2 (by decide)).2 ⟨h0, h2⟩
    · exact (hcol 0 1 (by decide)).2 ⟨h0, h1⟩
    · exact (hcol 0 1 (by decide)).2 ⟨h0, h1⟩
  rcases hex_t0 with ⟨t₀, ht₀0, ht₀le, hd1, hd2⟩
  -- Construct box `[0, 1/24) × [t₀, t₀ + 1/24)`: every `(x, y)` in it has `distToInt (y - x - aᵢ) ≥ 1/12`!
  have hbox_lim := hequi 0 (1 / 24) t₀ (t₀ + 1 / 24) le_rfl (by norm_num) (by norm_num)
    ht₀0 (by linarith only) (by linarith only [ht₀le])
  have hconc := comp_lag1_two_line_concentration hB (ε := 1 / 12) (by norm_num) hc0 hclt hk_le
  have hbox_le : ∀ X : ℕ,
      probIcc X (fun n =>
        (0 ≤ mantissa B (compIter (k X) n) ∧ mantissa B (compIter (k X) n) < 1 / 24) ∧
        (t₀ ≤ mantissa B (compIter (k X + 1) n) ∧ mantissa B (compIter (k X + 1) n) < t₀ + 1 / 24)) ≤
      probIcc X (fun n =>
        (1 / 12 : ℝ) ≤ distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - a₁) ∧
        (1 / 12 : ℝ) ≤ distToInt (mantissa B (compIter (k X + 1) n) - mantissa B (compIter (k X) n) - a₂)) := by
    intro X
    apply probIcc_mono X
    intro n _ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    set x := mantissa B (compIter (k X) n)
    set y := mantissa B (compIter (k X + 1) n)
    have hdiff_le : distToInt ((y - x) - t₀) ≤ 1 / 24 := by
      have habs : |(y - x) - t₀| ≤ 1 / 24 := abs_le.mpr ⟨by linarith only [hx1, hy0], by linarith only [hx0, hy1]⟩
      set v := (y - x) - t₀
      rcases le_or_gt 0 v with hv0 | hv0
      · have hv1 : v < 1 := by linarith only [(abs_le.mp habs).2]
        have hfl : ⌊v⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hv0, hv1⟩
        unfold distToInt; rw [show Int.fract v = v by unfold Int.fract; rw [hfl]; simp]
        exact le_trans (min_le_left _ _) (abs_le.mp habs).2
      · have hfl : ⌊v⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [(abs_le.mp habs).1], by push_cast; linarith only [hv0]⟩
        unfold distToInt; rw [show Int.fract v = v + 1 by unfold Int.fract; rw [hfl]; push_cast; ring]
        exact le_trans (min_le_right _ _) (by linarith only [(abs_le.mp habs).1])
    have hsym_t : distToInt (t₀ - (y - x)) = distToInt ((y - x) - t₀) := by
      rw [show t₀ - (y - x) = -((y - x) - t₀) by ring, distToInt_neg]
    constructor
    · have ht := htri_d t₀ (y - x) a₁; rw [hsym_t] at ht; linarith only [ht, hd1, hdiff_le]
    · have ht := htri_d t₀ (y - x) a₂; rw [hsym_t] at ht; linarith only [ht, hd2, hdiff_le]
  have hbox_zero : Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        (0 ≤ mantissa B (compIter (k X) n) ∧ mantissa B (compIter (k X) n) < 1 / 24) ∧
        (t₀ ≤ mantissa B (compIter (k X + 1) n) ∧ mantissa B (compIter (k X + 1) n) < t₀ + 1 / 24)))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun X => probIcc_nonneg X _) hbox_le hconc
  have heq : (0 : ℝ) = (1 / 24 - 0) * (t₀ + 1 / 24 - t₀) := tendsto_nhds_unique hbox_zero hbox_lim
  norm_num at heq

/-! ### 4.2 Finite-Support Complex Linear Functional on `syrProcessExp` & List-Difference Helpers -/

/-- Finite-range real nested expectation over `Finset.range B` for i.i.d. negative-binomial blocks. -/
private noncomputable def syrProcessExpR (B : ℕ) : List ℕ → (List ℕ → ℝ) → ℝ
  | [], f => f []
  | d :: ds, f => ∑ s ∈ Finset.range B, syrSumProb d s * syrProcessExpR B ds (fun rest => f (s :: rest))

/-- Finite-range complex nested expectation over `Finset.range B` for i.i.d. negative-binomial blocks. -/
private noncomputable def syrProcessExpC (B : ℕ) : List ℕ → (List ℕ → ℂ) → ℂ
  | [], f => f []
  | d :: ds, f => ∑ s ∈ Finset.range B, (syrSumProb d s : ℂ) * syrProcessExpC B ds (fun rest => f (s :: rest))

private theorem syrSumExp_eq_trunc_of_bdd_jb {m L : ℕ} {v : ℕ → ℝ}
    (hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, v S ≤ 1) (hbdd : ∀ S, L ≤ S → v S = 0) :
    syrSumExp m v = ∑ S ∈ Finset.range L, syrSumProb m S * v S := by
  have hge : ∀ L' : ℕ, L ≤ L' → syrSumExpTrunc m v L' = syrSumExpTrunc m v L := by
    intro L' hLL'
    unfold syrSumExpTrunc
    symm
    refine Finset.sum_subset (Finset.range_mono hLL') fun S _ hnot => ?_
    have hLS : L ≤ S := by
      by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
    rw [hbdd S hLS, mul_zero]
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L', rfl⟩
    by_cases h : L' ≤ L
    · exact syrSumExpTrunc_mono_L m hv0 h
    · rw [hge L' (by omega)]; exact le_rfl
  · exact syrSumExpTrunc_le_syrSumExp m hv1 L

private theorem syrProcessExp_eq_R_of_bdd : ∀ (ds : List ℕ) (B : ℕ) (f : List ℕ → ℝ),
    (∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) → (∀ xs, B ≤ xs.sum → f xs = 0) →
    syrProcessExp ds f = syrProcessExpR B ds f
  | [], _, f, _, _ => rfl
  | d :: ds, B, f, hf, hbdd => by
    simp only [syrProcessExp, syrProcessExpR]
    have hinner : ∀ s : ℕ, 0 ≤ syrProcessExp ds (fun rest => f (s :: rest)) ∧
        syrProcessExp ds (fun rest => f (s :: rest)) ≤ 1 := fun s =>
      syrProcessExp_bounds ds (fun rest => f (s :: rest)) (fun rest => hf (s :: rest))
    have hzero : ∀ s : ℕ, B ≤ s → syrProcessExp ds (fun rest => f (s :: rest)) = 0 := by
      intro s hs
      have hf0 : ∀ rest, f (s :: rest) = 0 := fun rest => hbdd (s :: rest) (by simp; omega)
      have heq : syrProcessExp ds (fun rest => f (s :: rest)) = syrProcessExpR 0 ds (fun rest => f (s :: rest)) :=
        syrProcessExp_eq_R_of_bdd ds 0 (fun rest => f (s :: rest)) (fun rest => hf _) (fun rest _ => hf0 rest)
      rw [heq]
      cases ds with
      | nil => exact hf0 []
      | cons _ _ => simp [syrProcessExpR]
    rw [syrSumExp_eq_trunc_of_bdd_jb (fun s => (hinner s).1) (fun s => (hinner s).2) hzero]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    exact syrProcessExp_eq_R_of_bdd ds B (fun rest => f (s :: rest)) (fun rest => hf _)
      (fun rest hrest => hbdd (s :: rest) (by simp; omega))

private theorem syrProcessExpC_ofReal : ∀ (B : ℕ) (ds : List ℕ) (f : List ℕ → ℝ),
    syrProcessExpC B ds (fun xs => (f xs : ℂ)) = (syrProcessExpR B ds f : ℂ)
  | _, [], _ => rfl
  | B, d :: ds, f => by
    simp only [syrProcessExpC, syrProcessExpR, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [syrProcessExpC_ofReal B ds (fun rest => f (s :: rest))]

private theorem syrProcessExpC_sum {ι : Type*} (I : Finset ι) :
    ∀ (B : ℕ) (ds : List ℕ) (f : ι → List ℕ → ℂ),
      ∑ i ∈ I, syrProcessExpC B ds (f i) = syrProcessExpC B ds (fun xs => ∑ i ∈ I, f i xs)
  | _, [], _ => rfl
  | B, d :: ds, f => by
    simp only [syrProcessExpC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, syrProcessExpC_sum I B ds (fun i rest => f i (s :: rest))]

private theorem syrProcessExpC_const_mul :
    ∀ (B : ℕ) (ds : List ℕ) (c : ℂ) (f : List ℕ → ℂ),
      c * syrProcessExpC B ds f = syrProcessExpC B ds (fun xs => c * f xs)
  | _, [], _, _ => rfl
  | B, d :: ds, c, f => by
    simp only [syrProcessExpC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, syrProcessExpC_const_mul B ds c (fun rest => f (s :: rest))]

private theorem norm_syrProcessExpC_le :
    ∀ (B : ℕ) (ds : List ℕ) (f : List ℕ → ℂ),
      ‖syrProcessExpC B ds f‖ ≤ syrProcessExpR B ds (fun xs => ‖f xs‖)
  | _, [], _ => le_rfl
  | B, d :: ds, f => by
    simp only [syrProcessExpC, syrProcessExpR]
    calc _ ≤ ∑ s ∈ Finset.range B, ‖(syrSumProb d s : ℂ) * syrProcessExpC B ds (fun rest => f (s :: rest))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range B, syrSumProb d s * syrProcessExpR B ds (fun rest => ‖f (s :: rest)‖) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (syrSumProb_nonneg d s)]
          exact mul_le_mul_of_nonneg_left (norm_syrProcessExpC_le B ds _) (syrSumProb_nonneg d s)

private theorem syrProcessExpR_mono :
    ∀ (B : ℕ) (ds : List ℕ) {f g : List ℕ → ℝ}, (∀ xs, f xs ≤ g xs) →
      syrProcessExpR B ds f ≤ syrProcessExpR B ds g
  | _, [], _, _, hfg => hfg []
  | B, d :: ds, f, g, hfg => by
    simp only [syrProcessExpR]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (syrProcessExpR_mono B ds fun rest => hfg (s :: rest)) (syrSumProb_nonneg d s)

private theorem syrProcessExpR_add :
    ∀ (B : ℕ) (ds : List ℕ) (f g : List ℕ → ℝ),
      syrProcessExpR B ds (fun xs => f xs + g xs) = syrProcessExpR B ds f + syrProcessExpR B ds g
  | _, [], _, _ => rfl
  | B, d :: ds, f, g => by
    simp only [syrProcessExpR, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [syrProcessExpR_add B ds, mul_add]

private theorem syrProcessExpR_const_mul :
    ∀ (B : ℕ) (ds : List ℕ) (c : ℝ) (f : List ℕ → ℝ),
      syrProcessExpR B ds (fun xs => c * f xs) = c * syrProcessExpR B ds f
  | _, [], _, _ => rfl
  | B, d :: ds, c, f => by
    simp only [syrProcessExpR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [syrProcessExpR_const_mul B ds]; ring

private theorem syrProcessExpR_one_le :
    ∀ (B : ℕ) (ds : List ℕ), syrProcessExpR B ds (fun _ => 1) ≤ 1
  | _, [] => le_rfl
  | B, d :: ds => by
    simp only [syrProcessExpR]
    calc _ ≤ ∑ s ∈ Finset.range B, syrSumProb d s * 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (syrProcessExpR_one_le B ds) (syrSumProb_nonneg d s)
      _ = ∑ s ∈ Finset.range B, syrSumProb d s := by simp
      _ ≤ 1 := sum_syrSumProb_le_one d B

private theorem syrProcessExpR_le_syrProcessExp :
    ∀ (B : ℕ) (ds : List ℕ) (f : List ℕ → ℝ),
      (∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) → syrProcessExpR B ds f ≤ syrProcessExp ds f
  | _, [], _, _ => le_rfl
  | B, d :: ds, f, hf => by
    simp only [syrProcessExpR, syrProcessExp]
    have hinner : ∀ s, 0 ≤ syrProcessExp ds (fun rest => f (s :: rest)) ∧
        syrProcessExp ds (fun rest => f (s :: rest)) ≤ 1 :=
      fun s => syrProcessExp_bounds ds _ (fun rest => hf (s :: rest))
    calc _ ≤ ∑ s ∈ Finset.range B, syrSumProb d s * syrProcessExp ds (fun rest => f (s :: rest)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (syrProcessExpR_le_syrProcessExp B ds _ (fun rest => hf (s :: rest))) (syrSumProb_nonneg d s)
      _ ≤ syrSumExp d (fun s => syrProcessExp ds (fun rest => f (s :: rest))) :=
          syrSumExpTrunc_le_syrSumExp d (fun s => (hinner s).2) B

private theorem syrProcessExp_append_singleton :
    ∀ (ds : List ℕ) (d : ℕ) (f : List ℕ → ℝ),
      syrProcessExp (ds ++ [d]) f = syrProcessExp ds (fun xs => syrSumExp d (fun s => f (xs ++ [s])))
  | [], _, _ => rfl
  | d₀ :: ds, d, f => by
    simp only [List.cons_append, syrProcessExp]
    congr 1; funext s₀
    exact syrProcessExp_append_singleton ds d (fun rest => f (s₀ :: rest))

private theorem syrSumExp_add_eq (d₁ d₂ : ℕ) {g : ℕ → ℝ} (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) :
    syrSumExp d₁ (fun s => syrSumExp d₂ (fun t => g (s + t))) = syrSumExp (d₁ + d₂) g := by
  let v : ℕ → ℝ := fun s => syrSumExp d₂ (fun t => g (s + t))
  have hv0 : ∀ s, 0 ≤ v s := fun s => syrSumExp_nonneg d₂ (fun t => hg0 _) (fun t => hg1 _)
  have hv1 : ∀ s, v s ≤ 1 := fun s => syrSumExp_le_one d₂ (fun t => hg1 _)
  have hdiff : ∀ ε : ℝ, 0 < ε → |syrSumExp (d₁ + d₂) g - syrSumExp d₁ v| ≤ ε := by
    intro ε hε
    have htrue := syrSumLaw_true d₁
    have hlt := (lt_csSup_iff (syrSumLawTrunc_bddAbove d₁ (fun _ => True)) (Set.range_nonempty _)).mp
      (show 1 - ε / 2 < syrSumLaw d₁ (fun _ => True) by linarith only [htrue, hε])
    rcases hlt with ⟨_, ⟨L, rfl⟩, hL⟩
    have htr : syrSumLawTrunc d₁ (fun _ => True) L = ∑ S ∈ Finset.range L, syrSumProb d₁ S := by
      unfold syrSumLawTrunc; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext S; simp
    rw [htr] at hL
    have hfin := syrSumExp_add_finset d₁ d₂ (Finset.range L) hg0 hg1
    have hle1 : syrSumExpTrunc d₁ v L ≤ syrSumExp d₁ v := syrSumExpTrunc_le_syrSumExp d₁ hv1 L
    have hle2 : syrSumExp d₁ v - syrSumExpTrunc d₁ v L ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb d₁ S := by
      have hsup : syrSumExp d₁ v ≤ syrSumExpTrunc d₁ v L + (1 - ∑ S ∈ Finset.range L, syrSumProb d₁ S) := by
        unfold syrSumExp
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L', rfl⟩
        by_cases hLL' : L' ≤ L
        · have hm := syrSumExpTrunc_mono_L d₁ hv0 hLL'
          have h1 := sum_syrSumProb_le_one d₁ L
          linarith only [hm, h1]
        · have hsub : Finset.range L ⊆ Finset.range L' := Finset.range_mono (by omega)
          have hsd := Finset.sum_sdiff hsub (f := fun S => syrSumProb d₁ S * v S)
          have htail : ∑ S ∈ Finset.range L' \ Finset.range L, syrSumProb d₁ S * v S ≤
              ∑ S ∈ Finset.range L' \ Finset.range L, syrSumProb d₁ S :=
            Finset.sum_le_sum fun S _ => by have := syrSumProb_nonneg d₁ S; have := hv1 S; nlinarith only [this, ‹0 ≤ syrSumProb d₁ S›]
          have hsd2 := Finset.sum_sdiff hsub (f := fun S => syrSumProb d₁ S)
          have h1' := sum_syrSumProb_le_one d₁ L'
          unfold syrSumExpTrunc
          linarith only [hsd, htail, hsd2, h1']
      linarith only [hsup]
    have habs_v : |syrSumExp d₁ v - ∑ S ∈ Finset.range L, syrSumProb d₁ S * v S| ≤
        1 - ∑ S ∈ Finset.range L, syrSumProb d₁ S := by
      rw [abs_of_nonneg (by unfold syrSumExpTrunc at hle1; linarith only [hle1])]
      exact hle2
    have htri := abs_sub_le (syrSumExp (d₁ + d₂) g) (∑ S ∈ Finset.range L, syrSumProb d₁ S * v S) (syrSumExp d₁ v)
    rw [abs_sub_comm (∑ S ∈ Finset.range L, syrSumProb d₁ S * v S) (syrSumExp d₁ v)] at htri
    linarith only [htri, hfin, habs_v, hL]
  by_contra hne
  have hpos : 0 < |syrSumExp (d₁ + d₂) g - syrSumExp d₁ v| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := hdiff (|syrSumExp (d₁ + d₂) g - syrSumExp d₁ v| / 2) (half_pos hpos)
  linarith only [this, hpos]

private theorem syrProcessLaw_sum_eq_syrSumLaw :
    ∀ (ds : List ℕ) (P : ℕ → Prop),
      syrProcessLaw ds (fun xs => P xs.sum) = syrSumLaw ds.sum P
  | [], P => by
    unfold syrProcessLaw syrProcessExp
    rw [List.sum_nil, syrSumLaw_zero]
    by_cases h : P 0 <;> simp [h]
  | d :: ds, P => by
    classical
    unfold syrProcessLaw
    simp only [syrProcessExp, List.sum_cons]
    have hih : ∀ s : ℕ, syrProcessExp ds (fun rest => if P (s + rest.sum) then 1 else 0) =
        syrSumExp ds.sum (fun t => if P (s + t) then 1 else 0) := fun s => by
      have h := syrProcessLaw_sum_eq_syrSumLaw ds (fun t => P (s + t))
      unfold syrProcessLaw at h
      convert h.trans (syrSumExp_indicator ds.sum (fun t => P (s + t))).symm using 2
    trans (syrSumExp d (fun s => syrSumExp ds.sum (fun t => if P (s + t) then 1 else 0)))
    · congr 1; funext s; convert hih s using 2; funext rest; by_cases h : P (s + rest.sum) <;> simp [h]
    · rw [syrSumExp_add_eq d ds.sum (g := fun u => if P u then 1 else 0)
        (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
        ← syrSumExp_indicator]

private theorem list_getLastD_cons_cons {α : Type*} (a b : α) (xs : List α) (d : α) :
    (a :: b :: xs).getLastD d = (b :: xs).getLastD a := rfl

private theorem list_getLastD_cons_any {α : Type*} : ∀ (a : α) (xs : List α) (d₁ d₂ : α),
    (a :: xs).getLastD d₁ = (a :: xs).getLastD d₂
  | _, [], _, _ => rfl
  | _, _ :: _, _, _ => rfl

private theorem list_getLastD_mem_cons {α : Type*} : ∀ (a : α) (xs : List α) (d : α),
    (a :: xs).getLastD d ∈ a :: xs
  | a, [], _ => by simp [List.getLastD]
  | a, b :: xs, _ => by
    rw [list_getLastD_cons_cons]
    exact List.mem_cons_of_mem a (list_getLastD_mem_cons b xs a)

private theorem list_getLastD_map_of_ne_nil {α β : Type*} (f : α → β) :
    ∀ (l : List α) (h : l ≠ []) (d : β), (l.map f).getLastD d = f (l.getLast h)
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | _ :: b :: l, _, _ => by
    simp only [List.map_cons, list_getLastD_cons_cons, List.getLast_cons (List.cons_ne_nil b l)]
    exact list_getLastD_map_of_ne_nil f (b :: l) (List.cons_ne_nil b l) _

private theorem list_forall₂_append_singleton_iff {α β : Type*} {R : α → β → Prop} :
    ∀ (as : List α) (bs : List β) (a : α) (b : β),
      List.Forall₂ R (as ++ [a]) (bs ++ [b]) ↔ List.Forall₂ R as bs ∧ R a b
  | [], [], a, b => by
    constructor
    · intro h; cases h with | cons hab hnil => exact ⟨List.Forall₂.nil, hab⟩
    · rintro ⟨_, hab⟩; exact List.Forall₂.cons hab List.Forall₂.nil
  | [], _ :: bs, _, _ => by
    constructor
    · intro h; have := h.length_eq; simp at this
    · rintro ⟨h, _⟩; cases h
  | _ :: as, [], _, _ => by
    constructor
    · intro h; have := h.length_eq; simp at this
    · rintro ⟨h, _⟩; cases h
  | x :: as, y :: bs, a, b => by
    constructor
    · intro h; cases h with
      | cons hxy htail =>
        rcases (list_forall₂_append_singleton_iff as bs a b).mp htail with ⟨ht, hab⟩
        exact ⟨List.Forall₂.cons hxy ht, hab⟩
    · rintro ⟨h, hab⟩; cases h with
      | cons hxy ht =>
        exact List.Forall₂.cons hxy ((list_forall₂_append_singleton_iff as bs a b).mpr ⟨ht, hab⟩)

/-- Differences `[k_0 - prev, k_1 - k_0, ...]` of a nondecreasing list of indices. -/
private def listDiffs (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => (k - prev) :: listDiffs k ks

private theorem listDiffs_length : ∀ (prev : ℕ) (ks : List ℕ), (listDiffs prev ks).length = ks.length
  | _, [] => rfl
  | prev, k :: ks => by simp [listDiffs, listDiffs_length k ks]

private theorem listPrefixSumsAcc_listDiffs :
    ∀ (ks : List ℕ) (prev : ℕ), List.Pairwise (· ≤ ·) (prev :: ks) →
      listPrefixSumsAcc prev (listDiffs prev ks) = ks
  | [], _, _ => rfl
  | k :: ks, prev, hp => by
    rw [List.pairwise_cons] at hp
    have hpk : prev ≤ k := hp.1 k List.mem_cons_self
    simp only [listDiffs, listPrefixSumsAcc, Nat.add_sub_of_le hpk]
    congr 1
    exact listPrefixSumsAcc_listDiffs ks k hp.2

private theorem listDiffs_sum :
    ∀ (ks : List ℕ) (prev : ℕ), List.Pairwise (· ≤ ·) (prev :: ks) →
      (listDiffs prev ks).sum = (ks.getLastD prev) - prev
  | [], prev, _ => by simp [listDiffs]
  | [k], prev, _ => by simp [listDiffs]
  | k₁ :: k₂ :: ks, prev, hp => by
    rw [List.pairwise_cons] at hp
    have h1 : prev ≤ k₁ := hp.1 k₁ List.mem_cons_self
    have h2 : k₁ ≤ (k₂ :: ks).getLastD k₁ := by
      have hp2 := hp.2
      rw [List.pairwise_cons] at hp2
      exact hp2.1 _ (list_getLastD_mem_cons k₂ ks k₁)
    have hih := listDiffs_sum (k₂ :: ks) k₁ hp.2
    simp only [listDiffs, List.sum_cons] at hih ⊢
    have hlast : (k₁ :: k₂ :: ks).getLastD prev = (k₂ :: ks).getLastD k₁ := list_getLastD_cons_cons k₁ k₂ ks prev
    rw [hih, hlast]; omega

private theorem listDiffs_append_singleton :
    ∀ (ks : List ℕ) (prev k_last : ℕ),
      listDiffs prev (ks ++ [k_last]) = listDiffs prev ks ++ [k_last - ks.getLastD prev]
  | [], prev, k_last => by simp [listDiffs]
  | [k], prev, k_last => by simp [listDiffs]
  | k₁ :: k₂ :: ks, prev, k_last => by
    simp only [List.cons_append, listDiffs, list_getLastD_cons_cons]
    congr 1
    exact listDiffs_append_singleton (k₂ :: ks) k₁ k_last

private theorem listPrefixSumsAcc_append_singleton :
    ∀ (xs : List ℕ) (acc s : ℕ),
      listPrefixSumsAcc acc (xs ++ [s]) = listPrefixSumsAcc acc xs ++ [acc + xs.sum + s]
  | [], acc, s => by simp [listPrefixSumsAcc]
  | x :: xs, acc, s => by
    simp only [List.cons_append, listPrefixSumsAcc, List.sum_cons]
    congr 1
    have h := listPrefixSumsAcc_append_singleton xs (acc + x) s
    rwa [add_assoc acc x xs.sum] at h

private theorem listPrefixSums_append_singleton (xs : List ℕ) (s : ℕ) :
    listPrefixSums (xs ++ [s]) = listPrefixSums xs ++ [xs.sum + s] := by
  unfold listPrefixSums; simpa using listPrefixSumsAcc_append_singleton xs 0 s

private theorem listPrefixSumsAcc_getLast_eq_sum :
    ∀ (xs : List ℕ) (acc : ℕ), xs ≠ [] →
      (listPrefixSumsAcc acc xs).getLastD acc = acc + xs.sum
  | [], _, h => absurd rfl h
  | [x], acc, _ => by simp [listPrefixSumsAcc]
  | x :: y :: xs, acc, _ => by
    simp only [listPrefixSumsAcc, list_getLastD_cons_cons, List.sum_cons]
    have h := listPrefixSumsAcc_getLast_eq_sum (y :: xs) (acc + x) (List.cons_ne_nil _ _)
    simp only [listPrefixSumsAcc] at h
    rw [← add_assoc]; exact h

private theorem list_sum_le_of_forall₂_prefixSums (xs ts : List ℕ)
    (h : List.Forall₂ (· ≤ ·) (listPrefixSums xs) ts) :
    xs.sum ≤ ts.getLastD 0 := by
  cases xs with
  | nil => simp
  | cons x rest =>
    have hne : x :: rest ≠ [] := List.cons_ne_nil _ _
    have hlen : (listPrefixSums (x :: rest)).length = ts.length := h.length_eq
    have hts_ne : ts ≠ [] := by
      intro h0; subst h0; simp [listPrefixSums, listPrefixSumsAcc] at hlen
    have hlast_rel : ∀ (as bs : List ℕ), as ≠ [] → List.Forall₂ (· ≤ ·) as bs →
        as.getLastD 0 ≤ bs.getLastD 0 := by
      intro as bs has hrel
      induction hrel with
      | nil => exact absurd rfl has
      | @cons a b as' bs' hab htail ih =>
        cases as' with
        | nil =>
          cases htail
          simp [hab]
        | cons a' as'' =>
          have hbs_ne : bs' ≠ [] := by intro h0; subst h0; cases htail
          cases bs' with
          | nil => exact absurd rfl hbs_ne
          | cons b' bs'' =>
            rw [list_getLastD_cons_cons, list_getLastD_cons_any a' as'' a 0,
              list_getLastD_cons_cons, list_getLastD_cons_any b' bs'' b 0]
            exact ih (List.cons_ne_nil _ _)
    have h1 := hlast_rel _ ts (by simp [listPrefixSums, listPrefixSumsAcc]) h
    have h2 := listPrefixSumsAcc_getLast_eq_sum (x :: rest) 0 hne
    unfold listPrefixSums at h1; rw [h2, zero_add] at h1
    exact h1

/-- Multi-block TV coupling lifted from `dyadicOddMod3` to `oddIcc Y` for arbitrary increment lists `ds`! -/
private theorem tv_donsker_increments_oddIcc (A K_max : ℕ) (hA : 1 ≤ A) {ρ c_S : ℝ}
    (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta)
    (hcS0 : 0 < c_S) (hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K_d : ℝ, 0 < K_d ∧
      ∀ {Y : ℕ} (ds : List ℕ) (E : List ℕ → Prop),
        2 ≤ Y → ds.length ≤ K_max → (ds.sum : ℝ) ≤ c_S * Real.log (Y : ℝ) →
        (∀ d ∈ ds, d = 0 ∨ ρ * Real.log (Y : ℝ) ≤ (d : ℝ)) →
        |probOddIcc Y (fun q => E (syracuseIncrements ds q)) - syrProcessLaw ds E| ≤
          K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_S' : ℝ := (c_S + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS'_gt : c_S < c_S' := by dsimp only [c_S']; linarith only [hcS_lt]
  have hcS'_pos : 0 < c_S' := lt_trans hcS0 hcS'_gt
  have hcS'_lt : c_S' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_S']; linarith only [hcS_lt]
  set η : ℝ := 1 - c_S / c_S'
  have hη0 : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hcS'_pos]; exact hcS'_gt
  have hη1 : η < 1 := by dsimp only [η]; have : 0 < c_S / c_S' := div_pos hcS0 hcS'_pos; linarith only [this]
  have h1mη : 0 < 1 - η / 2 := by linarith only [hη1]
  set δ_sl : ℝ := 1 - c_S' * Real.log (4 / 3 : ℝ)
  have hδsl_pos : 0 < δ_sl := by dsimp only [δ_sl]; linarith only [(lt_div_iff₀ hlog43).mp hcS'_lt]
  obtain ⟨D_A, L_0, C_dyn, hD_A, hL_0, hC_dyn, hinc⟩ := tv_donsker_increments A hA hρ0 hρle
  set L_thr : ℝ := max 400 (max (4 * L_0 / (δ_sl * (1 - η / 2)))
    (max ((16 * ((A + 1 : ℕ) : ℝ) / η) ^ (4 : ℕ))
      ((4 * (K_max : ℝ) * D_A / (δ_sl * (1 - η / 2))) ^ (4 : ℕ) + 4)))
  have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K_d : ℝ := max (L_thr ^ (A : ℝ))
    ((K_max : ℝ) * C_dyn * ((δ_sl / 2) * (1 - η / 2)) ^ (-(A : ℝ)) + 8)
  refine ⟨K_d, lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) (le_max_left _ _),
    fun {Y} ds E hY2 hlen hsum hd_cond => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
  · have hL400 : 400 ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_L0 : 4 * L_0 / (δ_sl * (1 - η / 2)) ≤ Real.log (Y : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL_η : (16 * ((A + 1 : ℕ) : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (Y : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hL_DA : (4 * (K_max : ℝ) * D_A / (δ_sl * (1 - η / 2))) ^ (4 : ℕ) + 4 ≤ Real.log (Y : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    set K_sh : ℕ := ⌈((A : ℝ) * Real.log (Real.log (Y : ℝ))) / Real.log 2⌉₊
    have h2K_ge : (Real.log (Y : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
      have h1 : (A : ℝ) * Real.log (Real.log (Y : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (((A : ℝ) * Real.log (Real.log (Y : ℝ))) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [mul_comm, ← Real.rpow_def_of_pos hlogY_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have hKsh_log2_le : (K_sh : ℝ) * Real.log 2 ≤ (η / 4) * Real.log (Y : ℝ) := by
      have hnn : 0 ≤ ((A : ℝ) * Real.log (Real.log (Y : ℝ))) / Real.log 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith only [hL400]))) hlog2.le
      have h1 : (K_sh : ℝ) < ((A : ℝ) * Real.log (Real.log (Y : ℝ))) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (Y : ℝ)) + Real.log 2 := by
        have := (mul_lt_mul_of_pos_right h1 hlog2).le
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have hll : Real.log (Real.log (Y : ℝ)) ≤ 4 * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have ha := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogY_pos (1 / 4 : ℝ))
        have hb : Real.log ((Real.log (Y : ℝ)) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (Real.log (Y : ℝ)) := by
          rw [Real.log_rpow hlogY_pos]
        linarith only [ha, hb]
      have hq : 16 * ((A + 1 : ℕ) : ℝ) / η ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL_η (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have hpow_34 : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num)
      have hprod : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Y : ℝ)) ^ (3 / 4 : ℝ) = Real.log (Y : ℝ) := by
        rw [← Real.rpow_add hlogY_pos]; norm_num
      have h4A : 16 * ((A + 1 : ℕ) : ℝ) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ η * Real.log (Y : ℝ) := by
        have h1' : 16 * ((A + 1 : ℕ) : ℝ) ≤ η * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
          have := (div_le_iff₀ hη0).mp hq; linarith only [this]
        have h2' := mul_le_mul h1' hpow_34 (by positivity) (by positivity)
        have hrew : η * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Y : ℝ)) ^ (3 / 4 : ℝ) = η * Real.log (Y : ℝ) := by
          rw [mul_assoc, hprod]
        linarith only [h2', hrew]
      have hlog2_lt : Real.log 2 ≤ 4 * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have h1' : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow (by linarith only [hL400]) (by norm_num)
        linarith only [Real.log_two_lt_d9, h1']
      have hcomb : (A : ℝ) * Real.log (Real.log (Y : ℝ)) + Real.log 2 ≤
          4 * ((A + 1 : ℕ) : ℝ) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg (α := ℝ) A)
        push_cast; linarith only [h1', hlog2_lt]
      linarith only [h2, hcomb, h4A]
    have hY_div_ge8 : (8 : ℝ) ≤ (Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
      have hlog_div : Real.log 8 ≤ Real.log ((Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) := by
        rw [Real.log_div hY_pos.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog8 : Real.log 8 ≤ 3 := by
          have h8e : (8 : ℝ) < Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
          exact (Real.log_lt_log (by norm_num) h8e).le.trans (le_of_eq (Real.log_exp 3))
        have hη4 : (η / 4) * Real.log (Y : ℝ) ≤ (1 / 4 : ℝ) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hη1]) hlogY_pos.le
        linarith only [hL400, hKsh_log2_le, hlog8, hη4]
      exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hlog_div
    -- Apply `hinc` on every dyadic shell `Y / 2^j` (`j < K_sh`)!
    have hshells : ∀ j < K_sh,
        |probDyadicOddMod3 (Y / 2 ^ j) 0 0 (fun q => E (syracuseIncrements ds q)) - syrProcessLaw ds E| ≤
          (K_max : ℝ) * C_dyn * ((δ_sl / 2) * (1 - η / 2)) ^ (-(A : ℝ)) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
      intro j hj
      set Yj : ℕ := Y / 2 ^ j
      have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (le_of_lt hj))
      have hYj_lo : (Y : ℝ) / (2 * ((2 ^ K_sh : ℕ) : ℝ)) ≤ (Yj : ℝ) := by
        have h1 : (Y : ℝ) / ((2 ^ j : ℕ) : ℝ) - 1 ≤ (Yj : ℝ) := by
          have hnat : Y < 2 ^ j * (Yj + 1) := by
            dsimp only [Yj]; have := Nat.div_add_mod Y (2 ^ j); have := Nat.mod_lt Y (Nat.two_pow_pos j); nlinarith
          have hR : (Y : ℝ) < ((2 ^ j : ℕ) : ℝ) * ((Yj : ℝ) + 1) := by exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
        have h2 : (Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) ≤ (Y : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hY_pos.le (by positivity) h2j_le
        have h4 : (Y : ℝ) / (2 * ((2 ^ K_sh : ℕ) : ℝ)) = ((Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) / 2 := by ring
        linarith only [h1, h2, hY_div_ge8, h4]
      have hYj_pos : (0 : ℝ) < (Yj : ℝ) := lt_of_lt_of_le (by positivity) hYj_lo
      have hlogYj_lo : (1 - η / 2) * Real.log (Y : ℝ) ≤ Real.log (Yj : ℝ) := by
        have hlog := Real.log_le_log (by positivity) hYj_lo
        rw [Real.log_div hY_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
        have h1 : Real.log 2 ≤ (η / 4) * Real.log (Y : ℝ) := by
          have hq : 16 * ((A + 1 : ℕ) : ℝ) / η ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hL_η (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
            exact h
          have hpow1 : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (Y : ℝ) :=
            le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num : (1 / 4 : ℝ) ≤ 1))
              (le_of_eq (Real.rpow_one _))
          have h16 : (16 : ℝ) ≤ 16 * ((A + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 by omega)
            linarith only [this]
          have hηY : 16 ≤ η * Real.log (Y : ℝ) := by
            have := (div_le_iff₀ hη0).mp (le_trans (div_le_div_of_nonneg_right h16 hη0.le) (le_trans hq hpow1))
            linarith only [this]
          linarith only [Real.log_two_lt_d9, hηY]
        linarith only [hlog, hKsh_log2_le, h1]
      have hlogYj_le : Real.log (Yj : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log hYj_pos (by exact_mod_cast Nat.div_le_self Y (2 ^ j))
      have hlogYj_pos : 0 < Real.log (Yj : ℝ) := lt_of_lt_of_le (mul_pos h1mη hlogY_pos) hlogYj_lo
      set L_end : ℝ := (δ_sl / 2) * Real.log (Yj : ℝ)
      have hLend_ge : L_0 ≤ L_end := by
        have h1 : 4 * L_0 ≤ δ_sl * (1 - η / 2) * Real.log (Y : ℝ) := by
          have := (div_le_iff₀ (mul_pos hδsl_pos h1mη)).mp hL_L0; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_left hlogYj_lo (show 0 ≤ δ_sl / 2 by positivity)
        have hrew : δ_sl / 2 * ((1 - η / 2) * Real.log (Y : ℝ)) = δ_sl * (1 - η / 2) * Real.log (Y : ℝ) / 2 := by ring
        dsimp only [L_end]; linarith only [h1, h2, hrew, hL_0]
      have hsum_Yj : (ds.sum : ℝ) ≤ c_S' * Real.log (Yj : ℝ) := by
        have hcc' : c_S ≤ c_S' * (1 - η / 2) := by
          dsimp only [η]; have : c_S' * (1 - (1 - c_S / c_S') / 2) = (c_S' + c_S) / 2 := by field_simp [hcS'_pos.ne']; ring
          linarith only [this, hcS'_gt]
        calc (ds.sum : ℝ) ≤ c_S * Real.log (Y : ℝ) := hsum
          _ ≤ (c_S' * (1 - η / 2)) * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_right hcc' hlogY_pos.le
          _ = c_S' * ((1 - η / 2) * Real.log (Y : ℝ)) := by ring
          _ ≤ c_S' * Real.log (Yj : ℝ) := mul_le_mul_of_nonneg_left hlogYj_lo hcS'_pos.le
      have hrt_le : (ds.length : ℝ) * D_A * Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ))) ≤
          (δ_sl / 2) * Real.log (Yj : ℝ) := by
        have hlogYj_ge4 : 4 ≤ Real.log (Yj : ℝ) := by
          have h1 : 2 * L_0 ≤ δ_sl * Real.log (Yj : ℝ) := by dsimp only [L_end] at hLend_ge; linarith only [hLend_ge]
          have hδ1 : δ_sl ≤ 1 := by
            dsimp only [δ_sl]
            have hnn : 0 ≤ c_S' * Real.log (4 / 3 : ℝ) := by positivity
            linarith only [hnn]
          have hmul : δ_sl * Real.log (Yj : ℝ) ≤ 1 * Real.log (Yj : ℝ) :=
            mul_le_mul_of_nonneg_right hδ1 hlogYj_pos.le
          linarith only [h1, hmul, hL_0]
        have hll : Real.log (Real.log (Yj : ℝ)) ≤ 4 * (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ) := by
          have ha := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogYj_pos (1 / 4 : ℝ))
          have hb : Real.log ((Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (Real.log (Yj : ℝ)) := by
            rw [Real.log_rpow hlogYj_pos]
          linarith only [ha, hb]
        have hrt_sq : Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ)) ≤ (2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hll hlogYj_pos.le
          have h2 : Real.log (Yj : ℝ) * (4 * (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ)) = 4 * (Real.log (Yj : ℝ)) ^ (5 / 4 : ℝ) := by
            have : Real.log (Yj : ℝ) * (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ) = (Real.log (Yj : ℝ)) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_one_add' hlogYj_pos.le (by norm_num)]; norm_num
            linarith only [this]
          have h3 : (2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (Real.log (Yj : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hlogYj_pos.le]; norm_num
          have h4 : (Real.log (Yj : ℝ)) ^ (5 / 4 : ℝ) ≤ (Real.log (Yj : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogYj_ge4]) (by norm_num)
          linarith only [h1, h2, h3, h4]
        have hrt_b : Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ))) ≤ 2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ) := by
          calc _ ≤ Real.sqrt ((2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrt_sq
            _ = 2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
        have hq : 4 * (K_max : ℝ) * D_A / (δ_sl * (1 - η / 2)) ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) (by linarith only [hL_DA] : (4 * (K_max : ℝ) * D_A / (δ_sl * (1 - η / 2))) ^ (4 : ℕ) ≤ Real.log (Y : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
          exact h
        have hqY : 4 * (K_max : ℝ) * D_A ≤ δ_sl * (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ) := by
          have h1 : 4 * (K_max : ℝ) * D_A ≤ δ_sl * (1 - η / 2) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
            have := (div_le_iff₀ (mul_pos hδsl_pos h1mη)).mp hq; linarith only [this]
          have h2 : (1 - η / 2) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ) := by
            have ha : 1 - η / 2 ≤ (1 - η / 2) ^ (1 / 4 : ℝ) := by
              have h1m1 : 1 - η / 2 ≤ 1 := by linarith only [hη0]
              have := Real.rpow_le_rpow_of_exponent_ge h1mη h1m1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
              rwa [Real.rpow_one] at this
            have hb := Real.rpow_le_rpow (mul_nonneg h1mη.le hlogY_pos.le) hlogYj_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [Real.mul_rpow h1mη.le hlogY_pos.le] at hb
            exact le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) hb
          exact le_trans h1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hδsl_pos.le)
        have hlenR : (ds.length : ℝ) ≤ (K_max : ℝ) := Nat.cast_le.mpr hlen
        calc (ds.length : ℝ) * D_A * Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ)))
            ≤ (K_max : ℝ) * D_A * (2 * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hlenR hD_A.le) hrt_b (Real.sqrt_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * (4 * (K_max : ℝ) * D_A) * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * (δ_sl * (Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqY (by norm_num)) (by positivity)
          _ = (δ_sl / 2) * ((Real.log (Yj : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Yj : ℝ)) ^ (3 / 4 : ℝ)) := by ring
          _ = (δ_sl / 2) * Real.log (Yj : ℝ) := by rw [← Real.rpow_add hlogYj_pos]; norm_num
      have hslack : L_end + (ds.sum : ℝ) * Real.log (4 / 3 : ℝ) +
          (ds.length : ℝ) * D_A * Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ))) ≤
          Real.log (Yj : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hsum_Yj hlog43.le
        dsimp only [L_end, δ_sl] at hrt_le ⊢
        linarith only [h1, hrt_le]
      have hd_Yj : ∀ d ∈ ds, d = 0 ∨ ρ * Real.log (Yj : ℝ) ≤ (d : ℝ) := fun d hd => by
        rcases hd_cond d hd with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (le_trans (mul_le_mul_of_nonneg_left hlogYj_le hρ0.le) hge)
      have hres := hinc hLend_ge ds hslack hd_Yj (Nat.zero_le _) (0 : ZMod (3 ^ 0)) E
      have hLend_lo : (δ_sl / 2) * (1 - η / 2) * Real.log (Y : ℝ) ≤ L_end := by
        dsimp only [L_end]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogYj_lo (by positivity)
      have hrpow : L_end ^ (-(A : ℝ)) ≤ ((δ_sl / 2) * (1 - η / 2)) ^ (-(A : ℝ)) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -(A : ℝ))
          (mul_pos (mul_pos (half_pos hδsl_pos) h1mη) hlogY_pos) hLend_lo (neg_nonpos.mpr (Nat.cast_nonneg A))
        rwa [Real.mul_rpow (by positivity) hlogY_pos.le] at h
      have hlenR : (ds.length : ℝ) ≤ (K_max : ℝ) := Nat.cast_le.mpr hlen
      calc _ ≤ (ds.length : ℝ) * C_dyn * L_end ^ (-(A : ℝ)) := hres
        _ ≤ (K_max : ℝ) * C_dyn * (((δ_sl / 2) * (1 - η / 2)) ^ (-(A : ℝ)) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlenR hC_dyn.le) hrpow (by positivity) (by positivity)
        _ = _ := by ring
    have hdy := probOddIcc_sub_le_of_dyadic (X := Y) (K := K_sh) (by omega)
      (fun q => E (syracuseIncrements ds q)) (syrProcessLaw_nonneg ds E) (syrProcessLaw_le_one ds E)
      (by positivity) hshells
    have hcore : ((oddIcc (Y / 2 ^ K_sh)).card : ℝ) / ((oddIcc Y).card : ℝ) ≤ 8 * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have hnum : (((Y / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        have h1 : (((Y / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((Y / 2 ^ K_sh : ℕ) : ℝ) / 2 + 1 / 2 := by
          have : 2 * ((Y / 2 ^ K_sh + 1) / 2) ≤ Y / 2 ^ K_sh + 1 := Nat.mul_div_le _ 2
          have hR : 2 * (((Y / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((Y / 2 ^ K_sh : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith only [hR]
        have h2 : ((Y / 2 ^ K_sh : ℕ) : ℝ) ≤ (Y : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Y (2 ^ K_sh)
        linarith only [h1, h2, hY_div_ge8]
      have hden : (Y : ℝ) / 4 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
        have : Y ≤ 2 * ((Y + 1) / 2) := by omega
        have hR : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [hR, hY_pos]
      have hden_pos : 0 < (((Y + 1) / 2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hden
      rw [div_le_iff₀ hden_pos]
      have hinv2K : ((2 ^ K_sh : ℕ) : ℝ)⁻¹ ≤ (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hlogY_pos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hlogY_pos _) h2K_ge
      calc (((Y / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) * ((2 ^ K_sh : ℕ) : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv]; exact hnum
        _ ≤ (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hinv2K hY_pos.le
        _ = 4 * ((Real.log (Y : ℝ)) ^ (-(A : ℝ)) * ((Y : ℝ) / 4)) := by ring
        _ ≤ 8 * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) * (((Y + 1) / 2 : ℕ) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 4 * (Real.log (Y : ℝ)) ^ (-(A : ℝ)))
            have hnn : 0 ≤ 4 * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) * (((Y + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [h1, hnn]
    have hK_ge : ((K_max : ℝ) * C_dyn * ((δ_sl / 2) * (1 - η / 2)) ^ (-(A : ℝ)) + 8) ≤ K_d := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ (Real.log (Y : ℝ)) ^ (-(A : ℝ)))
    linarith only [hdy, hcore, hmul]
  · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
    have htriv : |probOddIcc Y (fun q => E (syracuseIncrements ds q)) - syrProcessLaw ds E| ≤ 1 := by
      rw [abs_le]; constructor <;>
        linarith only [probOddIcc_nonneg Y (fun q => E (syracuseIncrements ds q)),
          probOddIcc_le_one Y (fun q => E (syracuseIncrements ds q)),
          syrProcessLaw_nonneg ds E, syrProcessLaw_le_one ds E]
    have h1 : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow hlogY_pos.le hlt.le (Nat.cast_nonneg A)
      have hm := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (Real.log (Y : ℝ)) ^ (-(A : ℝ)))
      rwa [← Real.rpow_add hlogY_pos, add_neg_cancel, Real.rpow_zero] at hm
    have hK_ge := mul_le_mul_of_nonneg_right (show L_thr ^ (A : ℝ) ≤ K_d from le_max_left _ _)
      (by positivity : 0 ≤ (Real.log (Y : ℝ)) ^ (-(A : ℝ)))
    linarith only [htriv, h1, hK_ge]

/-! ### 4.3 `r`-Dimensional Joint `compOddCount` Decay on `oddIcc Y` (`4.82×` Past Terras) -/

/-- Helper: 1D Abel-telescoping tail bound for a shifted renewal window `Ioc m₀ m₁` at horizon `D_rem`. -/
private theorem abel_tail_window_bound {z_s : ℂ} (hzs_norm : ‖z_s‖ = 1)
    {ρ_cos L K_ρ K_ch c_hi_last : ℝ}
    (hρ_eq : ‖((1 : ℂ) + z_s) / 2‖ = ρ_cos) (hL32 : 32 ≤ L)
    (hK_ρ : 0 < K_ρ) (hK_ch : 0 < K_ch)
    {A D_rem m₀ m₁ : ℕ} (hm0_le_m1 : m₀ ≤ m₁) (hm0_le_Drem : m₀ ≤ D_rem)
    (hDrem_le : (D_rem : ℝ) ≤ (c_hi_last + 2) * L)
    (hmain_pow : ρ_cos ^ D_rem ≤ K_ρ * L ^ (-(A : ℝ)))
    (hch_lo : ∀ m ≤ m₀, syrSumLaw m (fun Δ => D_rem < Δ) ≤ 2 * K_ch * L ^ (-(A : ℝ)))
    (hch_hi : ∀ m, min m₁ D_rem < m → syrSumLaw m (fun Δ => Δ ≤ D_rem) ≤ 2 * K_ch * L ^ (-(A : ℝ))) :
    ‖z_s ^ m₀ + (z_s - 1) * ∑ m ∈ Finset.Ioc m₀ m₁,
        z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)‖ ≤
      (K_ρ + 8 * (c_hi_last + 2) * K_ch) * L * L ^ (-(A : ℝ)) := by
  have hL_pos : 0 < L := by linarith only [hL32]
  have hL_rpow_nn : 0 ≤ L ^ (-(A : ℝ)) := Real.rpow_nonneg hL_pos.le _
  set T_loc : ℂ := z_s ^ m₀ + (z_s - 1) * ∑ m ∈ Finset.Ioc m₀ m₁,
    z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)
  have hlaw_eq : ∀ m : ℕ, (∑ s' ∈ Finset.range (D_rem + 1), (syrSumProb m s' : ℂ)) =
      ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ) := fun m => by
    rw [syrSumLaw_le_eq_sum_range, Complex.ofReal_sum]
  have hm_gt_Drem_zero : ∀ m : ℕ, D_rem < m → syrSumLaw m (fun Δ => Δ ≤ D_rem) = 0 := by
    intro m hm
    rw [syrSumLaw_le_eq_sum_range]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hSlt : S < m := by have := Finset.mem_range.mp hS; omega
    have hmne : m ≠ 0 := by omega
    simp [syrSumProb, hmne, hSlt]
  set m₁' : ℕ := min m₁ D_rem
  have hT_loc_eq : T_loc = z_s ^ m₀ + (z_s - 1) * ∑ m ∈ Finset.Ioc m₀ m₁',
      z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ) := by
    dsimp only [T_loc]; congr 2
    symm
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (min_le_left _ _)) fun m hm hnot => ?_
    have hgt : D_rem < m := by
      rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
      by_contra hle; exact hnot (Finset.mem_Ioc.mpr ⟨h1, le_min h2 (Nat.le_of_not_lt hle)⟩)
    rw [hm_gt_Drem_zero m hgt, Complex.ofReal_zero, mul_zero]
  have htele_m0 : (1 : ℂ) + (z_s - 1) * ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) = z_s ^ m₀ := by
    have h := (z_pow_eq_trunc_abel (a := 0) (b := m₀) (N := m₀) (Nat.zero_le m₀) le_rfl z_s).symm
    simp only [pow_zero] at h
    have hset : Finset.Ioc 0 m₀ = Finset.Icc 1 m₀ := by ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hset] at h
    have hcongr : ∑ k ∈ Finset.Icc 1 m₀, z_s ^ (k - 1) * (if k ≤ m₀ then (1 : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 m₀, z_s ^ (k - 1) :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Icc.mp hk).2]
    rwa [hcongr] at h
  have hdiff_id : T_loc - (((1 : ℂ) + z_s) / 2) ^ D_rem =
      (z_s - 1) * (∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ)) -
      (z_s - 1) * (∑ m ∈ Finset.Ioc m₁' D_rem, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)) := by
    rw [hT_loc_eq, ← ideal_comp_abel_identity D_rem z_s]
    simp_rw [hlaw_eq]
    have hIcc_split : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.Icc 1 D_rem, f m =
        (∑ m ∈ Finset.Icc 1 m₀, f m) + (∑ m ∈ Finset.Ioc m₀ m₁', f m) + (∑ m ∈ Finset.Ioc m₁' D_rem, f m) := by
      intro f
      have hm0_le_m1' : m₀ ≤ m₁' := le_min hm0_le_m1 hm0_le_Drem
      have hm1'_le_D : m₁' ≤ D_rem := min_le_right _ _
      have hU : Finset.Icc 1 D_rem = Finset.Icc 1 m₀ ∪ Finset.Ioc m₀ m₁' ∪ Finset.Ioc m₁' D_rem := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hd1 : Disjoint (Finset.Icc 1 m₀) (Finset.Ioc m₀ m₁') := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Icc 1 m₀ ∪ Finset.Ioc m₀ m₁') (Finset.Ioc m₁' D_rem) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hIcc_split]
    have hcompl : ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) -
        ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc := syrSumLaw_add_compl m (fun Δ => Δ ≤ D_rem)
      have hcongr : syrSumLaw m (fun Δ => ¬ Δ ≤ D_rem) = syrSumLaw m (fun Δ => D_rem < Δ) :=
        syrSumLaw_congr m fun _ => by omega
      rw [hcongr] at hc
      have hcC : ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ) +
          ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
      linear_combination -z_s ^ (m - 1) * hcC
    linear_combination -htele_m0 + (z_s - 1) * hcompl
  have hzs1 : ‖z_s - 1‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [hzs_norm, norm_one]; norm_num)
  have hdiff_norm : ‖T_loc - (((1 : ℂ) + z_s) / 2) ^ D_rem‖ ≤
      4 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
    rw [hdiff_id]
    have h1 : ‖(z_s - 1) * ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ)‖ ≤
        2 * (m₀ : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
      rw [norm_mul]
      have hs1 : ‖∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ)‖ ≤
          (m₀ : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 m₀, ‖z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 m₀, (2 * K_ch * L ^ (-(A : ℝ))) :=
              Finset.sum_le_sum fun m hm => by
                rw [norm_mul, norm_pow, hzs_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_lo m (Finset.mem_Icc.mp hm).2
          _ = (m₀ : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      calc _ ≤ 2 * ((m₀ : ℝ) * (2 * K_ch * L ^ (-(A : ℝ)))) :=
            mul_le_mul hzs1 hs1 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have h2 : ‖(z_s - 1) * ∑ m ∈ Finset.Ioc m₁' D_rem, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)‖ ≤
        2 * ((D_rem - m₁' : ℕ) : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
      rw [norm_mul]
      have hs2 : ‖∑ m ∈ Finset.Ioc m₁' D_rem, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)‖ ≤
          ((D_rem - m₁' : ℕ) : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
        calc _ ≤ ∑ m ∈ Finset.Ioc m₁' D_rem, ‖z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Ioc m₁' D_rem, (2 * K_ch * L ^ (-(A : ℝ))) :=
              Finset.sum_le_sum fun m hm => by
                rw [norm_mul, norm_pow, hzs_norm, one_pow, one_mul, Complex.norm_real,
                  Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                exact hch_hi m (Finset.mem_Ioc.mp hm).1
          _ = ((D_rem - m₁' : ℕ) : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      calc _ ≤ 2 * (((D_rem - m₁' : ℕ) : ℝ) * (2 * K_ch * L ^ (-(A : ℝ)))) :=
            mul_le_mul hzs1 hs2 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    have hm0_le_m1' : m₀ ≤ m₁' := le_min hm0_le_m1 hm0_le_Drem
    have hsum_le : (m₀ : ℝ) + ((D_rem - m₁' : ℕ) : ℝ) ≤ (D_rem : ℝ) := by
      exact_mod_cast (show m₀ + (D_rem - m₁') ≤ D_rem by omega)
    have htri := norm_sub_le
      ((z_s - 1) * ∑ m ∈ Finset.Icc 1 m₀, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => D_rem < Δ) : ℝ) : ℂ))
      ((z_s - 1) * ∑ m ∈ Finset.Ioc m₁' D_rem, z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ))
    have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ 2 * (2 * K_ch * L ^ (-(A : ℝ))))
    have hnn : 0 ≤ 2 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by positivity
    have hrew1 : ((m₀ : ℝ) + ((D_rem - m₁' : ℕ) : ℝ)) * (2 * (2 * K_ch * L ^ (-(A : ℝ)))) =
        2 * (m₀ : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) + 2 * ((D_rem - m₁' : ℕ) : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by ring
    have hrew2 : (D_rem : ℝ) * (2 * (2 * K_ch * L ^ (-(A : ℝ)))) =
        2 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) := by ring
    have hrew3 : 4 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) =
        2 * (2 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ)))) := by ring
    linarith only [htri, h1, h2, hmul, hnn, hrew1, hrew2, hrew3]
  have hmain_ρ : ‖(((1 : ℂ) + z_s) / 2) ^ D_rem‖ ≤ K_ρ * L ^ (-(A : ℝ)) := by
    rw [norm_pow, hρ_eq]; exact hmain_pow
  have htri := norm_add_le (T_loc - (((1 : ℂ) + z_s) / 2) ^ D_rem) ((((1 : ℂ) + z_s) / 2) ^ D_rem)
  rw [sub_add_cancel] at htri
  have hρ_mul : K_ρ * L ^ (-(A : ℝ)) ≤ K_ρ * L * L ^ (-(A : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK_ρ.le (by linarith only [hL32])) hL_rpow_nn
  have hch_mul : 4 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) ≤
      8 * (c_hi_last + 2) * K_ch * L * L ^ (-(A : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hDrem_le (by positivity : 0 ≤ 8 * K_ch * L ^ (-(A : ℝ)))
    have hr1 : 4 * (D_rem : ℝ) * (2 * K_ch * L ^ (-(A : ℝ))) = (D_rem : ℝ) * (8 * K_ch * L ^ (-(A : ℝ))) := by ring
    have hr2 : (c_hi_last + 2) * L * (8 * K_ch * L ^ (-(A : ℝ))) = 8 * (c_hi_last + 2) * K_ch * L * L ^ (-(A : ℝ)) := by ring
    linarith only [h, hr1, hr2]
  have hcomb_r : K_ρ * L * L ^ (-(A : ℝ)) + 8 * (c_hi_last + 2) * K_ch * L * L ^ (-(A : ℝ)) =
      (K_ρ + 8 * (c_hi_last + 2) * K_ch) * L * L ^ (-(A : ℝ)) := by ring
  linarith only [htri, hdiff_norm, hmain_ρ, hρ_mul, hch_mul, hcomb_r]

/-- **Core Multidimensional `compOddCount` Exponential Decay on `oddIcc Y`**:
for EVERY `s ≥ 1`, `c_lo, c_hi : Fin (s + 1) → ℝ` with `0 < c_lo 0`, `c_lo j ≤ c_hi j`,
positive minimum gap `g_min > 0` (`c_lo (j+1) - c_hi j ≥ g_min` — or passed directly as a gap on `t`),
`c_hi (Fin.last s) < 2 / log(4/3)`, and `θ : Fin (s + 1) → ℝ` with `|cos(π * θ (Fin.last s))| < 1`:
there exists `K > 0` such that for ALL `Y ≥ 2` and ALL `t : Fin (s + 1) → ℕ` with
`c_lo j * log Y ≤ t j ≤ c_hi j * log Y` and `g_min * log Y ≤ t (j + 1) - t j`:
`‖∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * compOddCount (t j) q)‖ ≤ |oddIcc Y| * K / (log Y)^4`! -/
private theorem oddIcc_joint_compOddCount_charfun {s : ℕ} (hs : 1 ≤ s)
    {c_lo_0 c_hi_last g_min : ℝ} (hclo0 : 0 < c_lo_0) (hgmin : 0 < g_min)
    (hchilast : c_hi_last < 2 / Real.log (4 / 3 : ℝ))
    {θ : Fin (s + 1) → ℝ} (hcos : |Real.cos (Real.pi * θ (Fin.last s))| < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Y : ℕ} {t : Fin (s + 1) → ℕ}, 2 ≤ Y →
        c_lo_0 * Real.log (Y : ℝ) ≤ (t ⟨0, Nat.succ_pos s⟩ : ℝ) →
        (t (Fin.last s) : ℝ) ≤ c_hi_last * Real.log (Y : ℝ) →
        (∀ j : Fin s, g_min * Real.log (Y : ℝ) ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ)) →
        ‖∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ))‖ ≤
          ((oddIcc Y).card : ℝ) * (K / (Real.log (Y : ℝ)) ^ (4 : ℕ)) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  by_cases horder : c_lo_0 ≤ c_hi_last
  · have hchilast_pos : 0 < c_hi_last := lt_of_lt_of_le hclo0 horder
    set z : Fin (s + 1) → ℂ := fun j => eUnit (θ j)
    have hz_norm : ∀ j, ‖z j‖ = 1 := fun j => eUnit_norm (θ j)
    set ρ_cos : ℝ := |Real.cos (Real.pi * θ (Fin.last s))|
    have hρ_nn : 0 ≤ ρ_cos := abs_nonneg _
    have hρ_eq : ‖((1 : ℂ) + z (Fin.last s)) / 2‖ = ρ_cos := norm_half_one_add_eUnit_eq_abs_cos _
    set c_S : ℝ := (c_hi_last / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
    have hcS_gt : c_hi_last / 2 < c_S := by
      dsimp only [c_S]
      have : c_hi_last / 2 < 1 / Real.log (4 / 3 : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hchilast]
      linarith only [this]
    have hcS_pos : 0 < c_S := lt_trans (by positivity) hcS_gt
    have hcS_lt : c_S < 1 / Real.log (4 / 3 : ℝ) := by
      dsimp only [c_S]
      have : c_hi_last / 2 < 1 / Real.log (4 / 3 : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) hlog43]; linarith only [(lt_div_iff₀ hlog43).mp hchilast]
      linarith only [this]
    set δ_w : ℝ := min (c_lo_0 / 32) (min (g_min / 32) ((c_S - c_hi_last / 2) / 16))
    have hδw_pos : 0 < δ_w := lt_min (by positivity) (lt_min (by positivity) (by linarith only [hcS_gt]))
    set ρ_inc : ℝ := min ((2 / 5 : ℝ) * tvBeta) (min (c_lo_0 / 8) (g_min / 8))
    have htvBeta_pos : (0 : ℝ) < tvBeta := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have hρinc_pos : 0 < ρ_inc := lt_min (mul_pos (by norm_num) htvBeta_pos)
      (lt_min (by positivity) (by positivity))
    have hρinc_le : ρ_inc ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
    set A : ℕ := s + 8
    have hA1 : 1 ≤ A := by omega
    obtain ⟨K_d, hK_d, hdonsk⟩ := tv_donsker_increments_oddIcc A (s + 1) hA1 hρinc_pos hρinc_le hcS_pos hcS_lt
    obtain ⟨K_tv, hK_tv, htv⟩ := tv_fixed_horizon_odd_Icc A hA1 hcS_pos hcS_lt
    set δ_ch : ℝ := δ_w / (4 * c_S)
    have hδch_pos : 0 < δ_ch := by dsimp only [δ_ch]; positivity
    obtain ⟨γ_ch, hγ_pos, hch⟩ := syrSumLaw_chernoff_exp hδch_pos
    set c_min_blk : ℝ := min (c_lo_0 / 8) (g_min / 8)
    have hcmin_pos : 0 < c_min_blk := lt_min (by positivity) (by positivity)
    obtain ⟨K_ch, hK_ch, hch_dec⟩ := exp_neg_mul_le_rpow_neg_jb A (c := γ_ch * c_min_blk) (by positivity)
    set η_ρ : ℝ := (1 - ρ_cos) * min (c_lo_0 / 2) (g_min / 2)
    have hηρ_pos : 0 < η_ρ := by
      dsimp only [η_ρ]; have : 0 < 1 - ρ_cos := by linarith only [hcos]
      exact mul_pos this (lt_min (by positivity) (by positivity))
    obtain ⟨K_ρ, hK_ρ, hρ_dec⟩ := exp_neg_mul_le_rpow_neg_jb A hηρ_pos
    -- Constant packaging:
    set B_box : ℝ := 20 * δ_w + 1
    have hBbox_pos : 0 < B_box := by dsimp only [B_box]; positivity
    set K_bad_wt : ℝ := 1 + (2 * B_box) ^ (s + 1)
    set K_main : ℝ :=
      K_bad_wt * ((s + 1 : ℝ) * (2 * K_tv + 4 * K_ch)) +
      (2 * B_box) ^ (s + 1) * K_d +
      (2 * B_box) ^ s * (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch)
    set L_thr : ℝ := max 32 (max (32 / c_lo_0) (max (32 / g_min) (32 / δ_w)))
    have hL_pos : 0 < L_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    set K : ℝ := max (L_thr ^ (4 : ℕ)) K_main
    refine ⟨K, lt_of_lt_of_le (pow_pos hL_pos 4) (le_max_left _ _), fun {Y t} hY2 ht0 htlast hgap => ?_⟩
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
    · have hL32 : 32 ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
      have hL_c0 : 32 / c_lo_0 ≤ Real.log (Y : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
      have hL_gm : 32 / g_min ≤ Real.log (Y : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
      have hL_δ : 32 / δ_w ≤ Real.log (Y : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
      have hc0L : 32 ≤ c_lo_0 * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ hclo0).mp hL_c0; linarith only [this]
      have hgmL : 32 ≤ g_min * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ hgmin).mp hL_gm; linarith only [this]
      have hδL : 32 ≤ δ_w * Real.log (Y : ℝ) := by
        have := (div_le_iff₀ hδw_pos).mp hL_δ; linarith only [this]
      -- Monotonicity & bounds on `t j` and `D j := t j - 1`:
      have ht_mono : ∀ j₁ j₂ : Fin (s + 1), j₁ < j₂ →
          g_min * Real.log (Y : ℝ) ≤ (t j₂ : ℝ) - (t j₁ : ℝ) := by
        intro j₁ j₂ hlt
        have hstep : ∀ n : ℕ, ∀ (hn : j₁.val + n + 1 < s + 1),
            g_min * Real.log (Y : ℝ) ≤ (t ⟨j₁.val + n + 1, hn⟩ : ℝ) - (t j₁ : ℝ) := by
          intro n
          induction n with
          | zero =>
            intro hn
            have hj1_lt : j₁.val < s := by omega
            have hg := hgap ⟨j₁.val, hj1_lt⟩
            simpa [Fin.succ, Fin.castSucc] using hg
          | succ n ih =>
            intro hn
            have hprev := ih (by omega)
            have hg := hgap ⟨j₁.val + n + 1, by omega⟩
            have hnn : 0 ≤ g_min * Real.log (Y : ℝ) := by positivity
            have hg' : g_min * Real.log (Y : ℝ) ≤ (t ⟨j₁.val + (n + 1) + 1, hn⟩ : ℝ) - (t ⟨j₁.val + n + 1, by omega⟩ : ℝ) := by
              simpa [Fin.succ, Fin.castSucc, Nat.add_assoc] using hg
            linarith only [hprev, hg', hnn]
        have hd : j₁.val + (j₂.val - j₁.val - 1) + 1 = j₂.val := by have : j₁.val < j₂.val := hlt; omega
        have hres := hstep (j₂.val - j₁.val - 1) (by omega)
        have hfin : (⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by omega⟩ : Fin (s + 1)) = j₂ := Fin.ext hd
        rwa [hfin] at hres
      have ht_ge32 : ∀ j : Fin (s + 1), 32 ≤ t j := fun j => by
        by_cases hj0 : j = ⟨0, Nat.succ_pos s⟩
        · subst hj0; exact_mod_cast le_trans hc0L ht0
        · have hlt : (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) < j := by
            rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          have hg := ht_mono _ j hlt
          exact_mod_cast (show (32 : ℝ) ≤ (t j : ℝ) by linarith only [ht0, hc0L, hg, hgmL])
      let D : Fin (s + 1) → ℕ := fun j => t j - 1
      have ht_eq_D : ∀ j, t j = D j + 1 := fun j => by dsimp only [D]; have := ht_ge32 j; omega
      have hD_mono : ∀ j₁ j₂ : Fin (s + 1), j₁ < j₂ →
          g_min * Real.log (Y : ℝ) ≤ (D j₂ : ℝ) - (D j₁ : ℝ) := fun j₁ j₂ hlt => by
        have h1 := ht_mono j₁ j₂ hlt
        have hd1 : (D j₁ : ℝ) = (t j₁ : ℝ) - 1 := by rw [Nat.cast_sub (by have := ht_ge32 j₁; omega : 1 ≤ t j₁), Nat.cast_one]
        have hd2 : (D j₂ : ℝ) = (t j₂ : ℝ) - 1 := by rw [Nat.cast_sub (by have := ht_ge32 j₂; omega : 1 ≤ t j₂), Nat.cast_one]
        linarith only [h1, hd1, hd2]
      have hD0_ge : (3 * c_lo_0 / 4) * Real.log (Y : ℝ) ≤ (D ⟨0, Nat.succ_pos s⟩ : ℝ) := by
        have hd0 : (D ⟨0, Nat.succ_pos s⟩ : ℝ) = (t ⟨0, Nat.succ_pos s⟩ : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := ht_ge32 ⟨0, Nat.succ_pos s⟩; omega : 1 ≤ t ⟨0, Nat.succ_pos s⟩), Nat.cast_one]
        have hs : (3 * c_lo_0 / 4) * Real.log (Y : ℝ) = c_lo_0 * Real.log (Y : ℝ) - (c_lo_0 * Real.log (Y : ℝ)) / 4 := by ring
        linarith only [hd0, ht0, hc0L, hs]
      have hD_le_last : ∀ j : Fin (s + 1), D j ≤ D (Fin.last s) := fun j => by
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
        · exact le_rfl
        · have := hD_mono j (Fin.last s) hlt
          exact_mod_cast (show (D j : ℝ) ≤ (D (Fin.last s) : ℝ) by linarith only [this, hgmL])
      have hDlast_le : (D (Fin.last s) : ℝ) ≤ c_hi_last * Real.log (Y : ℝ) :=
        le_trans (Nat.cast_le.mpr (Nat.sub_le _ 1)) htlast
      -- Window endpoints `a j, b j` (`δ_w` for `j < s`, `4 * δ_w` for `j = s`)!
      let wMult : Fin (s + 1) → ℝ := fun j => if j = Fin.last s then 4 else 1
      let a : Fin (s + 1) → ℕ := fun j => ⌊(D j : ℝ) / 2 - wMult j * δ_w * Real.log (Y : ℝ)⌋₊
      let b : Fin (s + 1) → ℕ := fun j => ⌈(D j : ℝ) / 2 + wMult j * δ_w * Real.log (Y : ℝ)⌉₊
      have hwMult_bounds : ∀ j, 1 ≤ wMult j ∧ wMult j ≤ 4 := fun j => by dsimp only [wMult]; split_ifs <;> norm_num
      have hDj_ge : ∀ j : Fin (s + 1), (3 * c_lo_0 / 4) * Real.log (Y : ℝ) ≤ (D j : ℝ) := fun j => by
        rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hlt
        · exact hD0_ge
        · have := hD_mono ⟨0, Nat.succ_pos s⟩ j hlt; linarith only [hD0_ge, this, hgmL]
      have ha_ge_c0 : ∀ j : Fin (s + 1), (c_lo_0 / 8) * Real.log (Y : ℝ) ≤ (a j : ℝ) := fun j => by
        have hw := (hwMult_bounds j).2
        have hδ1 : δ_w ≤ c_lo_0 / 32 := min_le_left _ _
        have h1 : wMult j * δ_w * Real.log (Y : ℝ) ≤ (c_lo_0 / 8) * Real.log (Y : ℝ) := by
          have hm1 : wMult j * δ_w ≤ 4 * (c_lo_0 / 32) := mul_le_mul hw hδ1 hδw_pos.le (by norm_num)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hlogY_pos.le
          have hr : 4 * (c_lo_0 / 32) * Real.log (Y : ℝ) = (c_lo_0 / 8) * Real.log (Y : ℝ) := by ring
          linarith only [hm2, hr]
        have hfl := Nat.lt_floor_add_one ((D j : ℝ) / 2 - wMult j * δ_w * Real.log (Y : ℝ))
        have hs1 : (3 * c_lo_0 / 4) * Real.log (Y : ℝ) = 6 * ((c_lo_0 / 8) * Real.log (Y : ℝ)) := by ring
        have hs2 : c_lo_0 * Real.log (Y : ℝ) = 8 * ((c_lo_0 / 8) * Real.log (Y : ℝ)) := by ring
        linarith only [hDj_ge j, h1, hfl, hc0L, hs1, hs2]
      have ha1 : ∀ j, 1 ≤ a j := fun j => by
        have hs2 : c_lo_0 * Real.log (Y : ℝ) = 8 * ((c_lo_0 / 8) * Real.log (Y : ℝ)) := by ring
        exact_mod_cast (show (1 : ℝ) ≤ (a j : ℝ) by linarith only [ha_ge_c0 j, hc0L, hs2])
      have ha_le_R : ∀ j, (a j : ℝ) ≤ (D j : ℝ) / 2 - wMult j * δ_w * Real.log (Y : ℝ) := fun j =>
        Nat.floor_le (by
          have hw := (hwMult_bounds j).2; have hδ1 : δ_w ≤ c_lo_0 / 32 := min_le_left _ _
          have hm1 : wMult j * δ_w ≤ 4 * (c_lo_0 / 32) := mul_le_mul hw hδ1 hδw_pos.le (by norm_num)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hlogY_pos.le
          have hr : 4 * (c_lo_0 / 32) * Real.log (Y : ℝ) = (c_lo_0 / 8) * Real.log (Y : ℝ) := by ring
          have hs1 : (3 * c_lo_0 / 4) * Real.log (Y : ℝ) = 6 * ((c_lo_0 / 8) * Real.log (Y : ℝ)) := by ring
          linarith only [hDj_ge j, hm2, hr, hs1])
      have hb_ge_R : ∀ j, (D j : ℝ) / 2 + wMult j * δ_w * Real.log (Y : ℝ) ≤ (b j : ℝ) := fun j => Nat.le_ceil _
      have hb_lt_R : ∀ j, (b j : ℝ) < (D j : ℝ) / 2 + wMult j * δ_w * Real.log (Y : ℝ) + 1 := fun j =>
        Nat.ceil_lt_add_one (by have := (hwMult_bounds j).1; positivity)
      have hab : ∀ j, a j ≤ b j := fun j => by
        have hw := (hwMult_bounds j).1
        have hmw : δ_w * Real.log (Y : ℝ) ≤ wMult j * δ_w * Real.log (Y : ℝ) := by
          have := mul_le_mul_of_nonneg_right hw (mul_nonneg hδw_pos.le hlogY_pos.le)
          rwa [one_mul, ← mul_assoc] at this
        exact_mod_cast (show (a j : ℝ) ≤ (b j : ℝ) by linarith only [ha_le_R j, hb_ge_R j, hδL, hmw])
      have hgap_ab : ∀ j₁ j₂ : Fin (s + 1), j₁ < j₂ →
          (g_min / 8) * Real.log (Y : ℝ) ≤ (a j₂ : ℝ) - (b j₁ : ℝ) := by
        intro j₁ j₂ hlt
        have hDm := hD_mono j₁ j₂ hlt
        have hfl := Nat.lt_floor_add_one ((D j₂ : ℝ) / 2 - wMult j₂ * δ_w * Real.log (Y : ℝ))
        have hcl := hb_lt_R j₁
        have hδ_gm : δ_w ≤ g_min / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hw1 := (hwMult_bounds j₁).2; have hw2 := (hwMult_bounds j₂).2
        have hm1 : (wMult j₁ + wMult j₂) * δ_w ≤ 8 * (g_min / 32) :=
          mul_le_mul (by linarith only [hw1, hw2]) hδ_gm hδw_pos.le (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hlogY_pos.le
        have hr1 : 8 * (g_min / 32) * Real.log (Y : ℝ) = 2 * ((g_min / 8) * Real.log (Y : ℝ)) := by ring
        have hr2 : g_min * Real.log (Y : ℝ) = 8 * ((g_min / 8) * Real.log (Y : ℝ)) := by ring
        have hr3 : (wMult j₁ + wMult j₂) * δ_w * Real.log (Y : ℝ) =
            wMult j₁ * δ_w * Real.log (Y : ℝ) + wMult j₂ * δ_w * Real.log (Y : ℝ) := by ring
        linarith only [hDm, hfl, hcl, hm2, hr1, hr2, hr3, hgmL]
      have hb_lt_a : ∀ j₁ j₂ : Fin (s + 1), j₁ < j₂ → b j₁ < a j₂ := fun j₁ j₂ hlt => by
        have := hgap_ab j₁ j₂ hlt
        have hr2 : g_min * Real.log (Y : ℝ) = 8 * ((g_min / 8) * Real.log (Y : ℝ)) := by ring
        exact_mod_cast (show (b j₁ : ℝ) < (a j₂ : ℝ) by linarith only [this, hgmL, hr2])
      have hb_last_fl : b (Fin.last s) + 1 ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hcl := hb_lt_R (Fin.last s)
        have hδc : δ_w ≤ (c_S - c_hi_last / 2) / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hw := (hwMult_bounds (Fin.last s)).2
        have h1 : wMult (Fin.last s) * δ_w * Real.log (Y : ℝ) ≤ ((c_S - c_hi_last / 2) / 4) * Real.log (Y : ℝ) := by
          have hm1 : wMult (Fin.last s) * δ_w ≤ 4 * ((c_S - c_hi_last / 2) / 16) :=
            mul_le_mul hw hδc hδw_pos.le (by norm_num)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hlogY_pos.le
          have hr : 4 * ((c_S - c_hi_last / 2) / 16) * Real.log (Y : ℝ) =
              ((c_S - c_hi_last / 2) / 4) * Real.log (Y : ℝ) := by ring
          linarith only [hm2, hr]
        have h2 : (2 : ℝ) ≤ ((c_S - c_hi_last / 2) / 4) * Real.log (Y : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hδc hlogY_pos.le
          have hr : ((c_S - c_hi_last / 2) / 16) * Real.log (Y : ℝ) =
              ((c_S - c_hi_last / 2) / 4) * Real.log (Y : ℝ) / 4 := by ring
          linarith only [hm, hr, hδL]
        have hgap_S : 0 < (c_S - c_hi_last / 2) * Real.log (Y : ℝ) := mul_pos (by linarith only [hcS_gt]) hlogY_pos
        have hrtot : (c_hi_last * Real.log (Y : ℝ)) / 2 + 2 * (((c_S - c_hi_last / 2) / 4) * Real.log (Y : ℝ)) =
            c_S * Real.log (Y : ℝ) - ((c_S - c_hi_last / 2) * Real.log (Y : ℝ)) / 2 := by ring
        push_cast; linarith only [hcl, hDlast_le, h1, h2, hrtot, hgap_S]
      have hb_le_fl : ∀ j : Fin (s + 1), b j + 1 ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := fun j => by
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
        · exact hb_last_fl
        · have := hb_lt_a j (Fin.last s) hlt; have := hab (Fin.last s); omega
      -- General Chernoff helper for ANY `m ≥ 1` with `c_min_blk * log Y ≤ m ≤ c_S * log Y`:
      have hch_gen : ∀ (m : ℕ), c_min_blk * Real.log (Y : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ c_S * Real.log (Y : ℝ) →
          syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ (δ_w / 4) * Real.log (Y : ℝ)) ≤
            2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        intro m hm_lo hm_hi
        have hm1 : 1 ≤ m := by
          have : (4 : ℝ) ≤ c_min_blk * Real.log (Y : ℝ) := by
            dsimp only [c_min_blk]; rw [min_mul_of_nonneg _ _ hlogY_pos.le]; exact le_min (by linarith only [hc0L]) (by linarith only [hgmL])
          exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith only [hm_lo, this])
        have hmono : syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ (δ_w / 4) * Real.log (Y : ℝ)) ≤
            syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≥ δ_ch * (m : ℝ)) := by
          apply syrSumLaw_mono m; intro S hS
          have h1 : δ_ch * (m : ℝ) ≤ (δ_w / 4) * Real.log (Y : ℝ) := by
            dsimp only [δ_ch]
            have := mul_le_mul_of_nonneg_left hm_hi (show 0 ≤ δ_w / (4 * c_S) by positivity)
            have hrew : δ_w / (4 * c_S) * (c_S * Real.log (Y : ℝ)) = (δ_w / 4) * Real.log (Y : ℝ) := by
              field_simp [hcS_pos.ne']
            linarith only [this, hrew]
          linarith only [hS, h1]
        have hch_b := hch hm1
        have hexp : Real.exp (-γ_ch * (m : ℝ)) ≤ K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
          have harg : -γ_ch * (m : ℝ) ≤ -(γ_ch * c_min_blk) * Real.log (Y : ℝ) := by nlinarith only [hm_lo, hγ_pos]
          exact le_trans (Real.exp_le_exp.mpr harg) (hch_dec (Real.log (Y : ℝ)) hlogY_pos)
        linarith only [hmono, hch_b, hexp]
      -- Step 1: Bound `Bad = {q ∈ oddIcc Y | ∃ j, ¬ (a j ≤ syrRenewalCount (D j) q ≤ b j)}`.
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      set Good : Finset ℕ := (oddIcc Y).filter (fun q => ∀ j : Fin (s + 1), a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)
      set Bad : Finset ℕ := (oddIcc Y).filter (fun q => ¬ ∀ j : Fin (s + 1), a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)
      have hbad_prob : (Bad.card : ℝ) / ((oddIcc Y).card : ℝ) ≤
          ((s + 1 : ℕ) : ℝ) * (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        have hsub_j : ∀ j : Fin (s + 1),
            probOddIcc Y (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)) ≤
              (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
          intro j
          have hunion : probOddIcc Y (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)) ≤
              probOddIcc Y (fun q => D j < (syracuseVals (a j) q).sum) +
              probOddIcc Y (fun q => (syracuseVals (b j + 1) q).sum ≤ D j) := by
            have h1 : ∀ q ∈ oddIcc Y, ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j) →
                D j < (syracuseVals (a j) q).sum ∨ (syracuseVals (b j + 1) q).sum ≤ D j := by
              intro q hq hnot
              have hodd : Odd q := (Finset.mem_filter.mp hq).2
              by_cases h1 : a j ≤ syrRenewalCount (D j) q
              · right; rw [syracuseVals_sum_eq_expSum]; exact (le_syrRenewalCount_iff hodd).mp (by omega)
              · left; have := mt (le_syrRenewalCount_iff hodd).mpr h1; rw [syracuseVals_sum_eq_expSum]; omega
            exact le_trans (probOddIcc_mono Y h1) (probOddIcc_or_le Y _ _)
          have haj_fl : a j ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ := le_trans (by have := hab j; omega) (hb_le_fl j)
          have htv_a := (abs_le.mp (htv hY2 haj_fl (fun S => D j < S))).2
          have htv_b := (abs_le.mp (htv hY2 (hb_le_fl j) (fun S => S ≤ D j))).2
          have haj_lo : c_min_blk * Real.log (Y : ℝ) ≤ (a j : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le) (ha_ge_c0 j)
          have haj_hi : (a j : ℝ) ≤ c_S * Real.log (Y : ℝ) := le_trans (Nat.cast_le.mpr haj_fl) (Nat.floor_le (by positivity))
          have hbj1_lo : c_min_blk * Real.log (Y : ℝ) ≤ ((b j + 1 : ℕ) : ℝ) :=
            le_trans haj_lo (by exact_mod_cast (show a j ≤ b j + 1 by have := hab j; omega))
          have hbj1_hi : ((b j + 1 : ℕ) : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
            le_trans (Nat.cast_le.mpr (hb_le_fl j)) (Nat.floor_le (by positivity))
          have hch_a : syrSumLaw (a j) (fun S => D j < S) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            refine le_trans (syrSumLaw_mono (a j) fun S hS => ?_) (hch_gen (a j) haj_lo haj_hi)
            have hw := (hwMult_bounds j).1
            have hSR : (D j : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hS
            have hmw : δ_w * Real.log (Y : ℝ) ≤ wMult j * δ_w * Real.log (Y : ℝ) := by
              have := mul_le_mul_of_nonneg_right hw (mul_nonneg hδw_pos.le hlogY_pos.le)
              rwa [one_mul, ← mul_assoc] at this
            have hdiff : 2 * (δ_w * Real.log (Y : ℝ)) ≤ (S : ℝ) - 2 * (a j : ℝ) := by
              linarith only [ha_le_R j, hSR, hmw]
            have hq4 : (δ_w / 4) * Real.log (Y : ℝ) = (δ_w * Real.log (Y : ℝ)) / 4 := by ring
            rw [abs_of_nonneg (by linarith only [hdiff, hδL])]; linarith only [hdiff, hδL, hq4]
          have hch_b : syrSumLaw (b j + 1) (fun S => S ≤ D j) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            refine le_trans (syrSumLaw_mono (b j + 1) fun S hS => ?_) (hch_gen (b j + 1) hbj1_lo hbj1_hi)
            have hw := (hwMult_bounds j).1
            have hSR : (S : ℝ) ≤ (D j : ℝ) := Nat.cast_le.mpr hS
            have hmw : δ_w * Real.log (Y : ℝ) ≤ wMult j * δ_w * Real.log (Y : ℝ) := by
              have := mul_le_mul_of_nonneg_right hw (mul_nonneg hδw_pos.le hlogY_pos.le)
              rwa [one_mul, ← mul_assoc] at this
            have hdiff : 2 * (δ_w * Real.log (Y : ℝ)) ≤ 2 * ((b j + 1 : ℕ) : ℝ) - (S : ℝ) := by
              push_cast; linarith only [hb_ge_R j, hSR, hmw]
            have hq4 : (δ_w / 4) * Real.log (Y : ℝ) = (δ_w * Real.log (Y : ℝ)) / 4 := by ring
            rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδL])]; linarith only [hdiff, hδL, hq4]
          linarith only [hunion, htv_a, htv_b, hch_a, hch_b]
        have hsub_all : Bad ⊆ (Finset.univ : Finset (Fin (s + 1))).biUnion
            (fun j => (oddIcc Y).filter (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j))) := by
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqY, hnot⟩
          have hex : ∃ j : Fin (s + 1), ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j) := by
            by_contra hnone; exact hnot fun j => by by_contra hfj; exact hnone ⟨j, hfj⟩
          rcases hex with ⟨j, hj⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hqY, hj⟩⟩
        have hcard_biU : (Bad.card : ℝ) ≤ ∑ j : Fin (s + 1),
            (((oddIcc Y).filter (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j))).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub_all) Finset.card_biUnion_le
        calc (Bad.card : ℝ) / ((oddIcc Y).card : ℝ)
            ≤ (∑ j : Fin (s + 1), (((oddIcc Y).filter (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j))).card : ℝ)) /
                ((oddIcc Y).card : ℝ) := div_le_div_of_nonneg_right hcard_biU hcard_pos.le
          _ = ∑ j : Fin (s + 1), probOddIcc Y (fun q => ¬ (a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
              unfold probOddIcc; congr 1
              exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
          _ ≤ ∑ _j : Fin (s + 1), ((2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) :=
              Finset.sum_le_sum fun j _ => hsub_j j
          _ = ((s + 1 : ℕ) : ℝ) * (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Step 2: Expand `∏_j z j ^ syrRenewalCount (D j) q` over `Box := Fintype.piFinset (fun j => Icc (a j) (b j))`!
      set Box : Finset (Fin (s + 1) → ℕ) := Fintype.piFinset (fun j => Finset.Icc (a j) (b j))
      let wt : ∀ j : Fin (s + 1), ℕ → ℂ := fun j k =>
        if k = a j then z j ^ a j else (z j - 1) * z j ^ (k - 1)
      let ev : ∀ j : Fin (s + 1), ℕ → ℕ → Prop := fun j k q =>
        if k = a j then True else (syracuseVals k q).sum ≤ D j
      have hwt_norm : ∀ j k, ‖wt j k‖ ≤ 2 := fun j k => by
        dsimp only [wt]; split_ifs
        · rw [norm_pow, hz_norm, one_pow]; norm_num
        · rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one]
          exact le_trans (norm_sub_le _ _) (by rw [hz_norm, norm_one]; norm_num)
      have hprod_wt_norm : ∀ κ : Fin (s + 1) → ℕ, ‖∏ j : Fin (s + 1), wt j (κ j)‖ ≤ 2 ^ (s + 1) := fun κ => by
        rw [norm_prod]
        calc _ ≤ ∏ _j : Fin (s + 1), (2 : ℝ) := real_prod_le_prod_jb Finset.univ (fun _ _ => norm_nonneg _) (fun j _ => hwt_norm j (κ j))
          _ = 2 ^ (s + 1) := by simp
      have hcard_Icc_j : ∀ j : Fin (s + 1), ((Finset.Icc (a j) (b j)).card : ℝ) ≤ B_box * Real.log (Y : ℝ) := fun j => by
        rw [Nat.card_Icc]
        have h1 : ((b j + 1 - a j : ℕ) : ℝ) = (b j : ℝ) + 1 - (a j : ℝ) := by
          rw [Nat.cast_sub (by have := hab j; omega), Nat.cast_add, Nat.cast_one]
        rw [h1]
        have hfl := Nat.lt_floor_add_one ((D j : ℝ) / 2 - wMult j * δ_w * Real.log (Y : ℝ))
        have hcl := hb_lt_R j
        have hw := (hwMult_bounds j).2
        have hdiff : (b j : ℝ) + 1 - (a j : ℝ) ≤ 2 * (wMult j * δ_w * Real.log (Y : ℝ)) + 3 := by linarith only [hfl, hcl]
        have hmw : wMult j * δ_w * Real.log (Y : ℝ) ≤ 4 * (δ_w * Real.log (Y : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hw (mul_nonneg hδw_pos.le hlogY_pos.le)
          rwa [← mul_assoc] at this
        have h3 : (3 : ℝ) ≤ Real.log (Y : ℝ) := by linarith only [hL32]
        have hr : (20 * δ_w + 1) * Real.log (Y : ℝ) = 20 * (δ_w * Real.log (Y : ℝ)) + Real.log (Y : ℝ) := by ring
        dsimp only [B_box]; linarith only [hdiff, hmw, h3, hr, hδL]
      have hBox_card : (Box.card : ℝ) ≤ (B_box * Real.log (Y : ℝ)) ^ (s + 1) := by
        dsimp only [Box]
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc _ ≤ ∏ _j : Fin (s + 1), (B_box * Real.log (Y : ℝ)) :=
              real_prod_le_prod_jb Finset.univ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hcard_Icc_j j)
          _ = (B_box * Real.log (Y : ℝ)) ^ (s + 1) := by simp
      have hgood_expand : ∀ q ∈ Good,
          ∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q =
            ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0) := by
        intro q hq
        have hqY : q ∈ oddIcc Y := (Finset.mem_filter.mp hq).1
        have hodd : Odd q := (Finset.mem_filter.mp hqY).2
        have hgood_q := (Finset.mem_filter.mp hq).2
        have hfac_j : ∀ j : Fin (s + 1),
            z j ^ syrRenewalCount (D j) q =
              ∑ k ∈ Finset.Icc (a j) (b j), wt j k * (if ev j k q then (1 : ℂ) else 0) := by
          intro j
          have h1 := z_pow_eq_trunc_abel (hgood_q j).1 (hgood_q j).2 (z j)
          have hsplit : Finset.Icc (a j) (b j) = insert (a j) (Finset.Ioc (a j) (b j)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; have := hab j; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          dsimp only [wt, ev]
          simp only [↓reduceIte, mul_one]
          rw [h1]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ a j := by have := (Finset.mem_Ioc.mp hk).1; omega
          simp only [hne, ↓reduceIte]
          have hiff : k ≤ syrRenewalCount (D j) q ↔ (syracuseVals k q).sum ≤ D j := by
            rw [syracuseVals_sum_eq_expSum]; exact le_syrRenewalCount_iff hodd
          by_cases hk_le : k ≤ syrRenewalCount (D j) q
          · simp only [hk_le, hiff.mp hk_le, ↓reduceIte]; ring
          · simp only [hk_le, mt hiff.mpr hk_le, ↓reduceIte, mul_zero]
        have hprod_sum : ∏ j : Fin (s + 1), ∑ k ∈ Finset.Icc (a j) (b j), wt j k * (if ev j k q then (1 : ℂ) else 0) =
            ∑ κ ∈ Box, ∏ j : Fin (s + 1), (wt j (κ j) * (if ev j (κ j) q then (1 : ℂ) else 0)) :=
          Finset.prod_univ_sum (t := fun j => Finset.Icc (a j) (b j))
            (f := fun j k => wt j k * (if ev j k q then (1 : ℂ) else 0))
        calc ∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q
            = ∏ j : Fin (s + 1), ∑ k ∈ Finset.Icc (a j) (b j), wt j k * (if ev j k q then (1 : ℂ) else 0) :=
              Finset.prod_congr rfl fun j _ => hfac_j j
          _ = ∑ κ ∈ Box, ∏ j : Fin (s + 1), (wt j (κ j) * (if ev j (κ j) q then (1 : ℂ) else 0)) := hprod_sum
          _ = ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.prod_mul_distrib]; congr 1
              by_cases hall : ∀ j, ev j (κ j) q
              · have h1 : (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0) = 1 := by
                  simp only [show (∀ j, ev j (κ j) q) ↔ True from iff_true_intro hall, ↓reduceIte]
                rw [h1]
                exact Finset.prod_eq_one fun j _ => by simp only [hall j, ↓reduceIte]
              · have h0 : (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0) = 0 := by
                  simp only [show (∀ j, ev j (κ j) q) ↔ False from iff_false_intro hall, ↓reduceIte]
                rw [h0]
                have hex : ∃ j, ¬ ev j (κ j) q := by by_contra hno; exact hall fun j => by by_contra h; exact hno ⟨j, h⟩
                rcases hex with ⟨j₀, hj₀⟩
                exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])
      -- Step 3: Build `act(κ), ks(κ), ds(κ), ts(κ), E(κ)` for each `κ ∈ Box`, and couple to `syrProcessLaw`!
      let act : (Fin (s + 1) → ℕ) → List (Fin (s + 1)) := fun κ => (List.finRange (s + 1)).filter (fun j => decide (κ j ≠ a j))
      let ks : (Fin (s + 1) → ℕ) → List ℕ := fun κ => (act κ).map κ
      let ds : (Fin (s + 1) → ℕ) → List ℕ := fun κ => listDiffs 0 (ks κ)
      let ts : (Fin (s + 1) → ℕ) → List ℕ := fun κ => (act κ).map D
      let E_κ : (Fin (s + 1) → ℕ) → List ℕ → Prop := fun κ xs => List.Forall₂ (· ≤ ·) (listPrefixSums xs) (ts κ)
      have hact_strict : ∀ κ, List.Pairwise (· < ·) (act κ) := fun κ =>
        List.Pairwise.filter _ (List.pairwise_lt_finRange (s + 1))
      have hks_strict : ∀ κ ∈ Box, List.Pairwise (· < ·) (ks κ) := fun κ hκ => by
        have hκ_mem : ∀ j, a j ≤ κ j ∧ κ j ≤ b j := fun j => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hκ j)
        dsimp only [ks]
        rw [List.pairwise_map]
        exact (hact_strict κ).imp fun {j₁ j₂} hlt => lt_of_le_of_lt (hκ_mem j₁).2 (lt_of_lt_of_le (hb_lt_a j₁ j₂ hlt) (hκ_mem j₂).1)
      have h0_ks_pw : ∀ κ ∈ Box, List.Pairwise (· ≤ ·) (0 :: ks κ) := fun κ hκ =>
        List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, (hks_strict κ hκ).imp (fun h => le_of_lt h)⟩
      have hev_iff_E : ∀ κ ∈ Box, ∀ q : ℕ,
          (∀ j : Fin (s + 1), ev j (κ j) q) ↔ E_κ κ (syracuseIncrements (ds κ) q) := by
        intro κ hκ q
        dsimp only [E_κ]
        rw [listPrefixSums_syracuseIncrements, listPrefixSums, listPrefixSumsAcc_listDiffs (ks κ) 0 (h0_ks_pw κ hκ)]
        dsimp only [ks, ts]
        rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        constructor
        · intro hall j hj
          have hne : κ j ≠ a j := of_decide_eq_true (List.mem_filter.mp hj).2
          have hj_ev := hall j
          dsimp only [ev] at hj_ev; simp only [hne, ↓reduceIte] at hj_ev
          exact hj_ev
        · intro hlist j
          dsimp only [ev]
          by_cases heq : κ j = a j
          · simp only [heq, ↓reduceIte]
          · simp only [heq, ↓reduceIte]
            exact hlist j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true heq⟩)
      have hds_props : ∀ κ ∈ Box,
          (ds κ).length ≤ s + 1 ∧ ((ds κ).sum : ℝ) ≤ c_S * Real.log (Y : ℝ) ∧
          (∀ d ∈ ds κ, d = 0 ∨ ρ_inc * Real.log (Y : ℝ) ≤ (d : ℝ)) := by
        intro κ hκ
        have hκ_mem : ∀ j, a j ≤ κ j ∧ κ j ≤ b j := fun j => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hκ j)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [ds, ks, act]; rw [listDiffs_length, List.length_map]
          exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        · dsimp only [ds]; rw [listDiffs_sum (ks κ) 0 (h0_ks_pw κ hκ), Nat.sub_zero]
          cases hks_eq : ks κ with
          | nil => simp; positivity
          | cons k0 rest =>
            have hmem : (k0 :: rest).getLastD 0 ∈ ks κ := by
              rw [hks_eq]; exact list_getLastD_mem_cons k0 rest 0
            rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
            rw [← hj]
            have hle_fl : κ j ≤ ⌊c_S * Real.log (Y : ℝ)⌋₊ :=
              le_trans (hκ_mem j).2 (le_trans (Nat.le_succ _) (hb_le_fl j))
            exact le_trans (Nat.cast_le.mpr hle_fl) (Nat.floor_le (by positivity))
        · -- Every increment in `listDiffs 0 ((act κ).map κ)` is either `κ j₀ ≥ a j₀ ≥ (c_lo_0/8) log Y` or `κ j₂ - κ j₁ ≥ a j₂ - b j₁ ≥ (g_min/8) log Y`!
          have hgen : ∀ (js : List (Fin (s + 1))) (prev : ℕ),
              List.Pairwise (· < ·) js →
              (∀ j ∈ js, prev = 0 ∨ ∃ j_prev : Fin (s + 1), j_prev < j ∧ prev ≤ b j_prev) →
              ∀ d ∈ listDiffs prev (js.map κ), ρ_inc * Real.log (Y : ℝ) ≤ (d : ℝ) := by
            intro js
            induction js with
            | nil => intro _ _ _ _ hd; simp [listDiffs] at hd
            | cons j₀ js' ih =>
              intro prev hpw hprev d hd
              rw [List.pairwise_cons] at hpw
              simp only [List.map_cons, listDiffs, List.mem_cons] at hd
              rcases hd with rfl | htail
              · rcases hprev j₀ List.mem_cons_self with rfl | ⟨jp, hjp, hp_le⟩
                · rw [Nat.sub_zero]
                  have h1 : ρ_inc ≤ c_lo_0 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
                  exact le_trans (mul_le_mul_of_nonneg_right h1 hlogY_pos.le)
                    (le_trans (ha_ge_c0 j₀) (Nat.cast_le.mpr (hκ_mem j₀).1))
                · have h1 : ρ_inc ≤ g_min / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
                  have hlt_b : b jp < a j₀ := hb_lt_a jp j₀ hjp
                  have hle_sub : a j₀ - b jp ≤ κ j₀ - prev := by have := (hκ_mem j₀).1; omega
                  have hsubR : ((a j₀ - b jp : ℕ) : ℝ) = (a j₀ : ℝ) - (b jp : ℝ) := Nat.cast_sub hlt_b.le
                  calc ρ_inc * Real.log (Y : ℝ) ≤ (g_min / 8) * Real.log (Y : ℝ) :=
                        mul_le_mul_of_nonneg_right h1 hlogY_pos.le
                    _ ≤ (a j₀ : ℝ) - (b jp : ℝ) := hgap_ab jp j₀ hjp
                    _ = ((a j₀ - b jp : ℕ) : ℝ) := hsubR.symm
                    _ ≤ ((κ j₀ - prev : ℕ) : ℝ) := Nat.cast_le.mpr hle_sub
              · exact ih (κ j₀) hpw.2 (fun j hj => Or.inr ⟨j₀, hpw.1 j hj, (hκ_mem j₀).2⟩) d htail
          intro d hd
          exact Or.inr (hgen (act κ) 0 (hact_strict κ) (fun _ _ => Or.inl rfl) d hd)
      -- Define empirical and ideal Box sums!
      set W_avg : ℂ := (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc Y, ∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q
      set T_emp : ℂ := ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) *
        ((probOddIcc Y (fun q => ∀ j, ev j (κ j) q) : ℝ) : ℂ)
      set T_id : ℂ := ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) *
        ((syrProcessLaw (ds κ) (E_κ κ) : ℝ) : ℂ)
      have hstep1 : ‖W_avg - T_emp‖ ≤ K_bad_wt * ((Real.log (Y : ℝ)) ^ (s + 1)) *
          ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
        have hT_emp_rew : T_emp = (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) * ∑ q ∈ oddIcc Y,
            ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0) := by
          dsimp only [T_emp]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [← Finset.mul_sum, mul_left_comm]; congr 1
          rw [Finset.sum_boole]
          have hce : ((oddIcc Y).filter (fun q => ∀ j, ev j (κ j) q)).card =
              (@Finset.filter _ (fun q => ∀ j, ev j (κ j) q) (Classical.decPred _) (oddIcc Y)).card :=
            filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl
          rw [hce]; unfold probOddIcc; push_cast; ring
        dsimp only [W_avg]
        rw [hT_emp_rew, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)]
        rw [← Finset.sum_filter_add_sum_filter_not (oddIcc Y)
          (fun q => ∀ j : Fin (s + 1), a j ≤ syrRenewalCount (D j) q ∧ syrRenewalCount (D j) q ≤ b j)]
        have hgood0 : ∑ q ∈ Good, ((∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q) -
              ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0)) = 0 :=
          Finset.sum_eq_zero fun q hq => by rw [hgood_expand q hq, sub_self]
        change (1 / ((oddIcc Y).card : ℝ)) * ‖(∑ q ∈ Good, _) + ∑ q ∈ Bad, _‖ ≤ _
        rw [hgood0, zero_add]
        have hbad_pt : ∀ q ∈ Bad,
            ‖(∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q) -
              ∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0)‖ ≤
              K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1) := by
          intro q _
          have h1 : ‖∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q‖ = 1 := by
            rw [norm_prod]; exact Finset.prod_eq_one fun j _ => by rw [norm_pow, hz_norm, one_pow]
          have h2 : ‖∑ κ ∈ Box, (∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0)‖ ≤
              (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) := by
            calc _ ≤ ∑ κ ∈ Box, ‖(∏ j : Fin (s + 1), wt j (κ j)) * (if ∀ j, ev j (κ j) q then (1 : ℂ) else 0)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _κ ∈ Box, (2 : ℝ) ^ (s + 1) := Finset.sum_le_sum fun κ _ => by
                  rw [norm_mul]; split_ifs
                  · rw [norm_one, mul_one]; exact hprod_wt_norm κ
                  · rw [norm_zero, mul_zero]; positivity
              _ = (Box.card : ℝ) * (2 : ℝ) ^ (s + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (B_box * Real.log (Y : ℝ)) ^ (s + 1) * (2 : ℝ) ^ (s + 1) :=
                  mul_le_mul_of_nonneg_right hBox_card (by positivity)
              _ = (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) := by rw [mul_pow, mul_pow]; ring
          have h1_le : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (s + 1) := one_le_pow₀ (by linarith only [hL32])
          calc _ ≤ ‖∏ j : Fin (s + 1), z j ^ syrRenewalCount (D j) q‖ + ‖∑ κ ∈ Box, _‖ := norm_sub_le _ _
            _ ≤ 1 + (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) := by rw [h1]; linarith only [h2]
            _ ≤ K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1) := by dsimp only [K_bad_wt]; linarith only [h1_le]
        calc _ ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ q ∈ Bad, ‖_‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hcard_pos.le)
          _ ≤ (1 / ((oddIcc Y).card : ℝ)) * ∑ _q ∈ Bad, (K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_pt) (one_div_nonneg.mpr hcard_pos.le)
          _ = K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hstep2 : ‖T_emp - T_id‖ ≤ (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) *
          (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
        dsimp only [T_emp, T_id]
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ κ ∈ Box, ‖(∏ j : Fin (s + 1), wt j (κ j)) *
              (((probOddIcc Y (fun q => ∀ j, ev j (κ j) q) - syrProcessLaw (ds κ) (E_κ κ) : ℝ) : ℂ))‖ := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun κ _ => ?_)
              rw [← mul_sub, Complex.ofReal_sub]
          _ ≤ ∑ _κ ∈ Box, ((2 : ℝ) ^ (s + 1) * (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ)))) := by
              refine Finset.sum_le_sum fun κ hκ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hpr := hds_props κ hκ
              have hcongr : probOddIcc Y (fun q => ∀ j, ev j (κ j) q) =
                  probOddIcc Y (fun q => E_κ κ (syracuseIncrements (ds κ) q)) :=
                probOddIcc_congr Y fun q _ => hev_iff_E κ hκ q
              rw [hcongr]
              exact mul_le_mul (hprod_wt_norm κ) (hdonsk (ds κ) (E_κ κ) hY2 hpr.1 hpr.2.1 hpr.2.2)
                (abs_nonneg _) (by positivity)
          _ = (Box.card : ℝ) * (2 : ℝ) ^ (s + 1) * (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (B_box * Real.log (Y : ℝ)) ^ (s + 1) * (2 : ℝ) ^ (s + 1) * (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBox_card (by positivity)) (by positivity)
          _ = (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) * (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
              rw [mul_pow, mul_pow]; ring
      -- Step 4: Bound `‖T_id‖` by splitting `Box` into `BoxPrefix × Finset.Icc (a (Fin.last s)) (b (Fin.last s))`!
      set BoxPre : Finset (Fin s → ℕ) := Fintype.piFinset (fun j : Fin s => Finset.Icc (a j.castSucc) (b j.castSucc))
      have hBoxPre_card : (BoxPre.card : ℝ) ≤ (B_box * Real.log (Y : ℝ)) ^ s := by
        dsimp only [BoxPre]
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc _ ≤ ∏ _j : Fin s, (B_box * Real.log (Y : ℝ)) :=
              real_prod_le_prod_jb Finset.univ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hcard_Icc_j j.castSucc)
          _ = (B_box * Real.log (Y : ℝ)) ^ s := by simp
      have hT_id_split : T_id = ∑ κ' ∈ BoxPre, (∏ j : Fin s, wt j.castSucc (κ' j)) *
          ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
            wt (Fin.last s) k_last *
              ((syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) : ℝ) : ℂ) := by
        dsimp only [T_id]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij (fun κ => ⟨fun j : Fin s => κ j.castSucc, κ (Fin.last s)⟩) ?_ ?_ ?_ ?_
        · intro κ hκ
          refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hκ j.castSucc,
            Fintype.mem_piFinset.mp hκ (Fin.last s)⟩
        · intro κ₁ _ κ₂ _ heq
          dsimp only at heq
          have h1 := Sigma.mk.inj_iff.mp heq
          have hpre : (fun j : Fin s => κ₁ j.castSucc) = (fun j : Fin s => κ₂ j.castSucc) := h1.1
          have hlast : κ₁ (Fin.last s) = κ₂ (Fin.last s) := eq_of_heq h1.2
          funext j
          refine Fin.lastCases hlast (fun i => congrFun hpre i) j
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
          refine ⟨Fin.snoc p.1 p.2, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa [Fin.snoc_last] using hp2
            · simpa [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hp1 i
          · exact Sigma.ext (by funext i; simp [Fin.snoc_castSucc])
              (by dsimp only; simp [Fin.snoc_last])
        · intro κ _
          dsimp only
          have hsnoc : Fin.snoc (fun j : Fin s => κ j.castSucc) (κ (Fin.last s)) = κ := by
            funext j; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i => by simp [Fin.snoc_castSucc]) j
          rw [hsnoc, Fin.prod_univ_castSucc, mul_assoc]
      -- Fix any `κ' ∈ BoxPre`, and bound the inner sum over `k_last ∈ Icc (a (Fin.last s)) (b (Fin.last s))`!
      have hinner_pre : ∀ κ' ∈ BoxPre,
          ‖∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
              wt (Fin.last s) k_last *
                ((syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) : ℝ) : ℂ)‖ ≤
            (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
              Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        intro κ' hκ'
        have hκ'_mem : ∀ i : Fin s, a i.castSucc ≤ κ' i ∧ κ' i ≤ b i.castSucc :=
          fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hκ' i)
        -- Extract prefix active list `act'` (all indices `< Fin.last s` with `κ' i ≠ a i.castSucc`)!
        let act' : List (Fin s) := (List.finRange s).filter (fun i => decide (κ' i ≠ a i.castSucc))
        let ks' : List ℕ := act'.map κ'
        let ds' : List ℕ := listDiffs 0 ks'
        let ts' : List ℕ := act'.map (fun i => D i.castSucc)
        let E' : List ℕ → Prop := fun xs => List.Forall₂ (· ≤ ·) (listPrefixSums xs) ts'
        set k_prev : ℕ := ks'.getLastD 0
        set B_sup : ℕ := D (Fin.last s) + 1
        have hact_snoc : ∀ k_last : ℕ,
            act (Fin.snoc κ' k_last) =
              act'.map Fin.castSucc ++ if k_last = a (Fin.last s) then [] else [Fin.last s] := by
          intro k_last
          dsimp only [act, act']
          rw [List.finRange_succ_last, List.filter_append, List.filter_map]
          congr 1
          · congr 2; funext i; simp [Fin.snoc_castSucc]
          · simp only [List.filter_cons, List.filter_nil, Fin.snoc_last]
            by_cases hk : k_last = a (Fin.last s) <;> simp [hk]
        have hks_snoc : ∀ k_last : ℕ,
            ks (Fin.snoc κ' k_last) =
              ks' ++ if k_last = a (Fin.last s) then [] else [k_last] := by
          intro k_last
          dsimp only [ks, ks']; rw [hact_snoc k_last, List.map_append, List.map_map]
          congr 1
          · refine List.map_congr_left fun i _ => by simp [Fin.snoc_castSucc]
          · split_ifs <;> simp [Fin.snoc_last]
        have hts_snoc : ∀ k_last : ℕ,
            ts (Fin.snoc κ' k_last) =
              ts' ++ if k_last = a (Fin.last s) then [] else [D (Fin.last s)] := by
          intro k_last
          dsimp only [ts, ts']; rw [hact_snoc k_last, List.map_append, List.map_map]
          congr 1
          split_ifs <;> simp
        -- Express `syrProcessLaw (ds (snoc κ' k_last)) (E_κ ...)` as `syrProcessExpC B_sup ds' ...`!
        have hts'_le : ts'.getLastD 0 ≤ D (Fin.last s) := by
          cases hts_eq : ts' with
          | nil => simp
          | cons t0 rest =>
            have hmem : (t0 :: rest).getLastD 0 ∈ ts' := by
              rw [hts_eq]; exact list_getLastD_mem_cons t0 rest 0
            rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
            rw [← hi]; exact hD_le_last i.castSucc
        have hlaw_as_C : ∀ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
            ((syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) : ℝ) : ℂ) =
              syrProcessExpC B_sup ds' (fun xs =>
                if E' xs then
                  if k_last = a (Fin.last s) then (1 : ℂ)
                  else ((syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) : ℝ) : ℂ)
                else 0) := by
          classical
          intro k_last _
          by_cases hka : k_last = a (Fin.last s)
          · have hds_eq : ds (Fin.snoc κ' k_last) = ds' := by
              dsimp only [ds, ds']; rw [hks_snoc, hka]; simp
            have hE_eq : E_κ (Fin.snoc κ' k_last) = E' := by
              funext xs; dsimp only [E_κ, E']; rw [hts_snoc, hka]; simp
            rw [hds_eq, hE_eq]
            have hl : syrProcessLaw ds' E' = syrProcessExpR B_sup ds' (fun xs => if E' xs then 1 else 0) := by
              unfold syrProcessLaw
              have hfun : (fun xs => @ite ℝ (E' xs) (Classical.propDecidable _) 1 0) =
                  (fun xs => if E' xs then 1 else 0) := by funext xs; by_cases h : E' xs <;> simp [h]
              rw [hfun]
              exact syrProcessExp_eq_R_of_bdd ds' B_sup (fun xs => if E' xs then 1 else 0)
                (fun _ => by split_ifs <;> norm_num)
                (fun xs hxs => by
                  have hnot : ¬ E' xs := fun hE => by
                    have := list_sum_le_of_forall₂_prefixSums xs ts' hE
                    omega
                  simp [hnot])
            rw [hl, ← syrProcessExpC_ofReal]
            congr 1; funext xs; simp only [hka, ↓reduceIte]; split_ifs <;> simp
          · have hds_eq : ds (Fin.snoc κ' k_last) = ds' ++ [k_last - k_prev] := by
              dsimp only [ds, ds', k_prev]; rw [hks_snoc]; simp only [hka, ↓reduceIte]
              exact listDiffs_append_singleton ks' 0 k_last
            have hE_eq : ∀ xs Δ, E_κ (Fin.snoc κ' k_last) (xs ++ [Δ]) ↔
                E' xs ∧ xs.sum + Δ ≤ D (Fin.last s) := fun xs Δ => by
              dsimp only [E_κ, E']; rw [hts_snoc]; simp only [hka, ↓reduceIte]
              rw [listPrefixSums_append_singleton]
              exact list_forall₂_append_singleton_iff (listPrefixSums xs) ts' (xs.sum + Δ) (D (Fin.last s))
            have hl : syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) =
                syrProcessExpR B_sup ds' (fun xs =>
                  if E' xs then syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) else 0) := by
              unfold syrProcessLaw
              rw [hds_eq, syrProcessExp_append_singleton]
              have hinner_eq : ∀ xs : List ℕ,
                  syrSumExp (k_last - k_prev) (fun Δ => @ite ℝ (E_κ (Fin.snoc κ' k_last) (xs ++ [Δ])) (Classical.propDecidable _) 1 0) =
                    if E' xs then syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) else 0 := by
                intro xs
                have hf : (fun Δ => @ite ℝ (E_κ (Fin.snoc κ' k_last) (xs ++ [Δ])) (Classical.propDecidable _) 1 0) =
                    (fun Δ => if E' xs ∧ xs.sum + Δ ≤ D (Fin.last s) then 1 else 0) := by
                  funext Δ; by_cases h : E' xs ∧ xs.sum + Δ ≤ D (Fin.last s)
                  · simp [h, (hE_eq xs Δ).mpr h]
                  · simp [h, mt (hE_eq xs Δ).mp h]
                rw [hf]
                by_cases hEx : E' xs
                · simp only [hEx, true_and, ↓reduceIte]
                  rw [← syrSumExp_indicator]
                  congr 1; funext Δ; by_cases h : xs.sum + Δ ≤ D (Fin.last s) <;> simp [h]
                · simp only [hEx, false_and, ↓reduceIte]
                  exact syrSumExp_const _ le_rfl (by norm_num)
              have hcongr : syrProcessExp ds' (fun xs => syrSumExp (k_last - k_prev) (fun Δ =>
                    @ite ℝ (E_κ (Fin.snoc κ' k_last) (xs ++ [Δ])) (Classical.propDecidable _) 1 0)) =
                  syrProcessExp ds' (fun xs =>
                    if E' xs then syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) else 0) := by
                congr 1; funext xs; exact hinner_eq xs
              rw [hcongr]
              exact syrProcessExp_eq_R_of_bdd ds' B_sup
                (fun xs => if E' xs then syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) else 0)
                (fun xs => by split_ifs <;> [exact ⟨syrSumLaw_nonneg _ _, syrSumLaw_le_one _ _⟩; norm_num])
                (fun xs hxs => by
                  have hnot : ¬ E' xs := fun hE => by
                    have := list_sum_le_of_forall₂_prefixSums xs ts' hE; omega
                  simp [hnot])
            rw [hl, ← syrProcessExpC_ofReal]
            congr 1; funext xs; simp only [hka, ↓reduceIte]; split_ifs <;> simp
        -- Pull `∑ k_last` INSIDE `syrProcessExpC B_sup ds'`!
        have hpull :
            ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
              wt (Fin.last s) k_last *
                ((syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) : ℝ) : ℂ) =
            syrProcessExpC B_sup ds' (fun xs =>
              if E' xs then
                ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                  wt (Fin.last s) k_last *
                    (if k_last = a (Fin.last s) then (1 : ℂ)
                     else ((syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) : ℝ) : ℂ))
              else 0) := by
          calc _ = ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                syrProcessExpC B_sup ds' (fun xs => wt (Fin.last s) k_last *
                  (if E' xs then
                    if k_last = a (Fin.last s) then (1 : ℂ)
                    else ((syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) : ℝ) : ℂ)
                  else 0)) := by
                refine Finset.sum_congr rfl fun k_last hk => ?_
                rw [hlaw_as_C k_last hk, syrProcessExpC_const_mul]
            _ = syrProcessExpC B_sup ds' (fun xs =>
                ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                  wt (Fin.last s) k_last *
                    (if E' xs then
                      if k_last = a (Fin.last s) then (1 : ℂ)
                      else ((syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) : ℝ) : ℂ)
                    else 0)) := syrProcessExpC_sum _ B_sup ds' _
            _ = _ := by
                congr 1; funext xs
                by_cases hEx : E' xs
                · simp only [hEx, ↓reduceIte]
                · simp only [hEx, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hpull]
        -- Now evaluate/bound the inner sum `F_in(xs)` for EVERY `xs`!
        let F_in : List ℕ → ℂ := fun xs =>
          if E' xs then
            ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
              wt (Fin.last s) k_last *
                (if k_last = a (Fin.last s) then (1 : ℂ)
                 else ((syrSumLaw (k_last - k_prev) (fun Δ => xs.sum + Δ ≤ D (Fin.last s)) : ℝ) : ℂ))
          else 0
        -- Crude bound on `‖F_in xs‖`: `≤ 2 * (b_s - a_s + 1) ≤ 2 * (10 * δ_w + 2) * log Y`!
        have hFin_crude : ∀ xs, ‖F_in xs‖ ≤ 2 * (10 * δ_w + 2) * Real.log (Y : ℝ) := fun xs => by
          dsimp only [F_in]; split_ifs
          · calc _ ≤ ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                  ‖wt (Fin.last s) k_last * _‖ := norm_sum_le _ _
              _ ≤ ∑ _k ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)), (2 : ℝ) :=
                  Finset.sum_le_sum fun k _ => by
                    rw [norm_mul]; split_ifs
                    · rw [norm_one, mul_one]; exact hwt_norm _ _
                    · rw [Complex.norm_real, Real.norm_of_nonneg (syrSumLaw_nonneg _ _)]
                      exact le_trans (mul_le_mul_of_nonneg_left (syrSumLaw_le_one _ _) (norm_nonneg _))
                        (by rw [mul_one]; exact hwt_norm _ _)
              _ = 2 * ((Finset.Icc (a (Fin.last s)) (b (Fin.last s))).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ 2 * (10 * δ_w + 2) * Real.log (Y : ℝ) := by
                  rw [Nat.card_Icc]
                  have h1 : ((b (Fin.last s) + 1 - a (Fin.last s) : ℕ) : ℝ) =
                      (b (Fin.last s) : ℝ) + 1 - (a (Fin.last s) : ℝ) := by
                    rw [Nat.cast_sub (by have := hab (Fin.last s); omega), Nat.cast_add, Nat.cast_one]
                  rw [h1]
                  have hfl := Nat.lt_floor_add_one ((D (Fin.last s) : ℝ) / 2 - wMult (Fin.last s) * δ_w * Real.log (Y : ℝ))
                  change (D (Fin.last s) : ℝ) / 2 - wMult (Fin.last s) * δ_w * Real.log (Y : ℝ) < (a (Fin.last s) : ℝ) + 1 at hfl
                  have hcl := hb_lt_R (Fin.last s)
                  have hw : wMult (Fin.last s) = 4 := by simp [wMult]
                  rw [hw] at hfl hcl
                  have hrew : 2 * (10 * δ_w + 2) * Real.log (Y : ℝ) =
                      20 * (δ_w * Real.log (Y : ℝ)) + 4 * Real.log (Y : ℝ) := by ring
                  have hrew2 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
                  linarith only [hfl, hcl, hL32, hδL, hrew, hrew2]
          · rw [norm_zero]; positivity
        -- Properties of `k_prev`, `ds'.sum`, and `t_last := ts'.getLastD 0`!
        have hks'_pw : List.Pairwise (· ≤ ·) (0 :: ks') := by
          have hsub : List.Pairwise (· < ·) ks' := by
            dsimp only [ks']; rw [List.pairwise_map]
            exact (List.Pairwise.filter _ (List.pairwise_lt_finRange s)).imp fun {i₁ i₂} hlt =>
              lt_of_le_of_lt (hκ'_mem i₁).2 (lt_of_lt_of_le (hb_lt_a i₁.castSucc i₂.castSucc hlt) (hκ'_mem i₂).1)
          exact List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hsub.imp fun h => le_of_lt h⟩
        have hds'_sum : ds'.sum = k_prev := by
          dsimp only [ds', k_prev]; rw [listDiffs_sum ks' 0 hks'_pw, Nat.sub_zero]
        -- Helper: exact bound on `‖F_in xs‖` for typical `xs` (`E' xs` and `u := xs.sum` not abnormally small)!
        have hFin_typ_core : ∀ (u : ℕ), u ≤ D (Fin.last s) →
            (k_prev ≤ a (Fin.last s)) →
            ((D (Fin.last s) - u : ℕ) : ℝ) ≥ min (c_lo_0 / 2) (g_min / 2) * Real.log (Y : ℝ) →
            ((D (Fin.last s) - u : ℕ) : ℝ) - 2 * ((a (Fin.last s) - k_prev : ℕ) : ℝ) ≥ 4 * δ_w * Real.log (Y : ℝ) →
            2 * ((b (Fin.last s) - k_prev : ℕ) : ℝ) - ((D (Fin.last s) - u : ℕ) : ℝ) ≥ δ_w * Real.log (Y : ℝ) →
            c_min_blk * Real.log (Y : ℝ) ≤ ((a (Fin.last s) - k_prev : ℕ) : ℝ) →
            ‖∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                wt (Fin.last s) k_last *
                  (if k_last = a (Fin.last s) then (1 : ℂ)
                   else ((syrSumLaw (k_last - k_prev) (fun Δ => u + Δ ≤ D (Fin.last s)) : ℝ) : ℂ))‖ ≤
              (K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
          intro u huD hkp_le hDrem_ge hlo_gap hhi_gap hm0_ge
          set D_rem : ℕ := D (Fin.last s) - u
          set m₀ : ℕ := a (Fin.last s) - k_prev
          set m₁ : ℕ := b (Fin.last s) - k_prev
          have hm0_le_m1 : m₀ ≤ m₁ := Nat.sub_le_sub_right (hab (Fin.last s)) k_prev
          have hm0_le_Drem : m₀ ≤ D_rem := by
            have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
            exact_mod_cast (show (m₀ : ℝ) ≤ (D_rem : ℝ) by linarith only [hlo_gap, hδL, hr4, Nat.cast_nonneg (α := ℝ) m₀])
          set z_s : ℂ := z (Fin.last s)
          have hzs_norm : ‖z_s‖ = 1 := hz_norm (Fin.last s)
          have hshift :
              ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                wt (Fin.last s) k_last *
                  (if k_last = a (Fin.last s) then (1 : ℂ)
                   else ((syrSumLaw (k_last - k_prev) (fun Δ => u + Δ ≤ D (Fin.last s)) : ℝ) : ℂ)) =
              z_s ^ k_prev * (z_s ^ m₀ + (z_s - 1) * ∑ m ∈ Finset.Ioc m₀ m₁,
                z_s ^ (m - 1) * ((syrSumLaw m (fun Δ => Δ ≤ D_rem) : ℝ) : ℂ)) := by
            have hsplit : Finset.Icc (a (Fin.last s)) (b (Fin.last s)) =
                insert (a (Fin.last s)) (Finset.Ioc (a (Fin.last s)) (b (Fin.last s))) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; have := hab (Fin.last s); omega
            rw [hsplit, Finset.sum_insert (by simp)]
            dsimp only [wt]; simp only [↓reduceIte, mul_one]
            rw [mul_add, ← pow_add, Nat.add_sub_of_le hkp_le]
            congr 1
            rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_nbij (fun k => k - k_prev) ?_ ?_ ?_ ?_
            · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
            · intro k₁ h1 k₂ h2 heq
              have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).1; dsimp only at heq; omega
            · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
              exact ⟨m + k_prev, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro k hk
              have hk_gt : a (Fin.last s) < k := (Finset.mem_Ioc.mp hk).1
              have hne : k ≠ a (Fin.last s) := by omega
              simp only [hne, ↓reduceIte]
              have hcongr : syrSumLaw (k - k_prev) (fun Δ => u + Δ ≤ D (Fin.last s)) =
                  syrSumLaw (k - k_prev) (fun Δ => Δ ≤ D_rem) :=
                syrSumLaw_congr _ fun Δ => by dsimp only [D_rem]; omega
              rw [hcongr]
              have hpow : z_s ^ (k - 1) = z_s ^ k_prev * z_s ^ (k - k_prev - 1) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; ring
          rw [hshift, norm_mul, norm_pow, hzs_norm, one_pow, one_mul]
          have hDrem_le : (D_rem : ℝ) ≤ (c_hi_last + 2) * Real.log (Y : ℝ) := by
            have : (D_rem : ℝ) ≤ (D (Fin.last s) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
            linarith only [this, hDlast_le, hlogY_pos]
          have hmain_pow : ρ_cos ^ D_rem ≤ K_ρ * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            have hρ_exp : ρ_cos ≤ Real.exp (-(1 - ρ_cos)) := by
              have := Real.add_one_le_exp (-(1 - ρ_cos)); linarith only [this]
            have hpow_exp : ρ_cos ^ D_rem ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
              calc ρ_cos ^ D_rem ≤ Real.exp (-(1 - ρ_cos)) ^ D_rem := pow_le_pow_left₀ hρ_nn hρ_exp D_rem
                _ = Real.exp (-(1 - ρ_cos) * (D_rem : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
                _ ≤ Real.exp (-η_ρ * Real.log (Y : ℝ)) := by
                    apply Real.exp_le_exp.mpr
                    dsimp only [η_ρ]; have : 0 < 1 - ρ_cos := by linarith only [hcos]
                    nlinarith only [hDrem_ge, this]
            exact le_trans hpow_exp (hρ_dec (Real.log (Y : ℝ)) hlogY_pos)
          have hm0_hi : (m₀ : ℝ) ≤ c_S * Real.log (Y : ℝ) := by
            have : m₀ ≤ b (Fin.last s) + 1 := by have := hab (Fin.last s); omega
            exact le_trans (Nat.cast_le.mpr (le_trans this hb_last_fl)) (Nat.floor_le (by positivity))
          have hch_lo_loc : ∀ m ≤ m₀, syrSumLaw m (fun Δ => D_rem < Δ) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            intro m hmm0
            refine le_trans (syrSumLaw_gt_mono hmm0 le_rfl) ?_
            refine le_trans (syrSumLaw_mono m₀ fun Δ hΔ => ?_) (hch_gen m₀ hm0_ge hm0_hi)
            have hΔR : (D_rem : ℝ) < (Δ : ℝ) := Nat.cast_lt.mpr hΔ
            have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
            have hq4 : (δ_w / 4) * Real.log (Y : ℝ) = (δ_w * Real.log (Y : ℝ)) / 4 := by ring
            have hdiff : 4 * (δ_w * Real.log (Y : ℝ)) ≤ (Δ : ℝ) - 2 * (m₀ : ℝ) := by linarith only [hΔR, hlo_gap, hr4]
            rw [abs_of_nonneg (by linarith only [hdiff, hδL])]; linarith only [hdiff, hδL, hq4]
          have hch_hi_loc : ∀ m, min m₁ D_rem < m → syrSumLaw m (fun Δ => Δ ≤ D_rem) ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            intro m hm_gt
            by_cases hmD : D_rem < m
            · have hz : syrSumLaw m (fun Δ => Δ ≤ D_rem) = 0 := by
                rw [syrSumLaw_le_eq_sum_range]
                refine Finset.sum_eq_zero fun S hS => ?_
                have hSlt : S < m := by have := Finset.mem_range.mp hS; omega
                have hmne : m ≠ 0 := by omega
                simp [syrSumProb, hmne, hSlt]
              rw [hz]; positivity
            · have hm1_lt : m₁ < m := by omega
              have hm1_1_hi : ((m₁ + 1 : ℕ) : ℝ) ≤ c_S * Real.log (Y : ℝ) := by
                have : m₁ + 1 ≤ b (Fin.last s) + 1 := by omega
                exact le_trans (Nat.cast_le.mpr (le_trans this hb_last_fl)) (Nat.floor_le (by positivity))
              have hm1_1_lo : c_min_blk * Real.log (Y : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) :=
                le_trans hm0_ge (by exact_mod_cast (show m₀ ≤ m₁ + 1 by omega))
              refine le_trans (syrSumLaw_le_antitone (by omega : m₁ + 1 ≤ m) le_rfl) ?_
              refine le_trans (syrSumLaw_mono (m₁ + 1) fun Δ hΔ => ?_) (hch_gen (m₁ + 1) hm1_1_lo hm1_1_hi)
              have hΔR : (Δ : ℝ) ≤ (D_rem : ℝ) := Nat.cast_le.mpr hΔ
              have hq4 : (δ_w / 4) * Real.log (Y : ℝ) = (δ_w * Real.log (Y : ℝ)) / 4 := by ring
              have hdiff : δ_w * Real.log (Y : ℝ) ≤ 2 * ((m₁ + 1 : ℕ) : ℝ) - (Δ : ℝ) := by
                push_cast; linarith only [hΔR, hhi_gap]
              rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδL])]; linarith only [hdiff, hδL, hq4]
          exact abel_tail_window_bound hzs_norm hρ_eq hL32 hK_ρ hK_ch
            hm0_le_m1 hm0_le_Drem hDrem_le hmain_pow hch_lo_loc hch_hi_loc
        -- Case split on whether `act' = []` (no active prefix indices!) or `act' ≠ []`!
        by_cases hact_nil : act' = []
        · have hds'_nil : ds' = [] := by dsimp only [ds', ks']; rw [hact_nil]; rfl
          have hkp0 : k_prev = 0 := by dsimp only [k_prev, ks']; rw [hact_nil]; rfl
          change ‖syrProcessExpC B_sup ds' F_in‖ ≤ _
          rw [hds'_nil]; simp only [syrProcessExpC]
          dsimp only [F_in]
          have hE_nil : E' [] := by dsimp only [E', ts']; rw [hact_nil]; simp [listPrefixSums, listPrefixSumsAcc]
          simp only [hE_nil, ↓reduceIte, List.sum_nil]
          have hcore := hFin_typ_core 0 (Nat.zero_le _) (by rw [hkp0]; exact Nat.zero_le _)
            (by rw [Nat.sub_zero]
                exact le_trans (mul_le_mul_of_nonneg_right
                  (le_trans (min_le_left _ _) (by linarith only [hclo0] : c_lo_0 / 2 ≤ 3 * c_lo_0 / 4)) hlogY_pos.le)
                  (hDj_ge _))
            (by rw [hkp0, Nat.sub_zero, Nat.sub_zero]
                have hw : wMult (Fin.last s) = 4 := by simp [wMult]
                have h := ha_le_R (Fin.last s); rw [hw] at h
                have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
                linarith only [h, hδL, hr4])
            (by rw [hkp0, Nat.sub_zero, Nat.sub_zero]
                have hw : wMult (Fin.last s) = 4 := by simp [wMult]
                have h := hb_ge_R (Fin.last s); rw [hw] at h
                have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
                linarith only [h, hδL, hr4])
            (by rw [hkp0, Nat.sub_zero]
                exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le) (ha_ge_c0 _))
          have hnn : 0 ≤ 2 * (10 * δ_w + 2) * (2 * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by positivity
          have hr : (K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) +
              2 * (10 * δ_w + 2) * (2 * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) =
              (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by ring
          linarith only [hcore, hnn, hr]
        · -- `act' ≠ []`: let `j_last : Fin s` be the last element of `act'`!
          set j_last : Fin s := act'.getLast hact_nil
          have hj_last_mem : j_last ∈ act' := List.getLast_mem hact_nil
          have hkp_eq : k_prev = κ' j_last :=
            list_getLastD_map_of_ne_nil κ' act' hact_nil 0
          have hts_last : ts'.getLastD 0 = D j_last.castSucc :=
            list_getLastD_map_of_ne_nil (fun i : Fin s => D i.castSucc) act' hact_nil 0
          have hkp_bounds : a j_last.castSucc ≤ k_prev ∧ k_prev ≤ b j_last.castSucc := by
            rw [hkp_eq]; exact hκ'_mem j_last
          have hkp_lt_as : k_prev < a (Fin.last s) :=
            lt_of_le_of_lt hkp_bounds.2 (hb_lt_a j_last.castSucc (Fin.last s) (Fin.castSucc_lt_last j_last))
          -- Define atypical-low event `Q_low xs : Prop := (xs.sum : ℝ) < (D j_last.castSucc : ℝ) - 4 * δ_w * log Y`!
          let Q_low : List ℕ → Prop := fun xs => (xs.sum : ℝ) < (D j_last.castSucc : ℝ) - 4 * δ_w * Real.log (Y : ℝ)
          have hQ_prob : syrProcessLaw ds' Q_low ≤ 2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
            rw [show syrProcessLaw ds' Q_low = syrSumLaw ds'.sum (fun u => (u : ℝ) < (D j_last.castSucc : ℝ) - 4 * δ_w * Real.log (Y : ℝ)) from
              syrProcessLaw_sum_eq_syrSumLaw ds' (fun u => (u : ℝ) < (D j_last.castSucc : ℝ) - 4 * δ_w * Real.log (Y : ℝ))]
            rw [hds'_sum]
            have hkp_lo : c_min_blk * Real.log (Y : ℝ) ≤ (k_prev : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogY_pos.le)
                (le_trans (ha_ge_c0 j_last.castSucc) (Nat.cast_le.mpr hkp_bounds.1))
            have hkp_hi : (k_prev : ℝ) ≤ c_S * Real.log (Y : ℝ) :=
              le_trans (Nat.cast_le.mpr (le_trans hkp_bounds.2 (le_trans (Nat.le_succ _) (hb_le_fl _))))
                (Nat.floor_le (by positivity))
            refine le_trans (syrSumLaw_mono k_prev fun u hu => ?_) (hch_gen k_prev hkp_lo hkp_hi)
            have hw_ne : j_last.castSucc ≠ Fin.last s := Fin.castSucc_ne_last j_last
            have hw1 : wMult j_last.castSucc = 1 := by simp [wMult, hw_ne]
            have hfl := Nat.lt_floor_add_one ((D j_last.castSucc : ℝ) / 2 - wMult j_last.castSucc * δ_w * Real.log (Y : ℝ))
            change (D j_last.castSucc : ℝ) / 2 - wMult j_last.castSucc * δ_w * Real.log (Y : ℝ) < (a j_last.castSucc : ℝ) + 1 at hfl
            rw [hw1, one_mul] at hfl
            have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
            have hq4 : (δ_w / 4) * Real.log (Y : ℝ) = (δ_w * Real.log (Y : ℝ)) / 4 := by ring
            have h2kp : (D j_last.castSucc : ℝ) - 2 * (δ_w * Real.log (Y : ℝ)) - 2 ≤ 2 * (k_prev : ℝ) := by
              have : (a j_last.castSucc : ℝ) ≤ (k_prev : ℝ) := Nat.cast_le.mpr hkp_bounds.1
              linarith only [hfl, this]
            have hdiff : 2 * (δ_w * Real.log (Y : ℝ)) - 2 ≤ 2 * (k_prev : ℝ) - (u : ℝ) := by linarith only [h2kp, hu, hr4]
            rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hδL])]; linarith only [hdiff, hδL, hq4]
          -- Pointwise bound on `‖F_in xs‖`: if `¬ Q_low xs`, use `hFin_typ_core`; if `Q_low xs`, use `hFin_crude`!
          have hpt_F : ∀ xs, ‖F_in xs‖ ≤
              (K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) +
              (2 * (10 * δ_w + 2) * Real.log (Y : ℝ)) * (if Q_low xs then (1 : ℝ) else 0) := by
            intro xs
            by_cases hq : Q_low xs
            · simp only [hq, ↓reduceIte, mul_one]
              have hnn : 0 ≤ (K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by positivity
              linarith only [hFin_crude xs, hnn]
            · simp only [hq, ↓reduceIte, mul_zero, add_zero]
              by_cases hEx : E' xs
              · have hu_le_jl : xs.sum ≤ D j_last.castSucc := by
                  have := list_sum_le_of_forall₂_prefixSums xs ts' hEx; rwa [hts_last] at this
                have hu_le_last : xs.sum ≤ D (Fin.last s) := le_trans hu_le_jl (hD_le_last _)
                have hu_ge : (D j_last.castSucc : ℝ) - 4 * δ_w * Real.log (Y : ℝ) ≤ (xs.sum : ℝ) := not_lt.mp hq
                have hw_ne : j_last.castSucc ≠ Fin.last s := Fin.castSucc_ne_last j_last
                have hw1 : wMult j_last.castSucc = 1 := by simp [wMult, hw_ne]
                have hws : wMult (Fin.last s) = 4 := by simp [wMult]
                have hsubD : ((D (Fin.last s) - xs.sum : ℕ) : ℝ) = (D (Fin.last s) : ℝ) - (xs.sum : ℝ) :=
                  Nat.cast_sub hu_le_last
                have hsubA : ((a (Fin.last s) - k_prev : ℕ) : ℝ) = (a (Fin.last s) : ℝ) - (k_prev : ℝ) :=
                  Nat.cast_sub hkp_lt_as.le
                have hsubB : ((b (Fin.last s) - k_prev : ℕ) : ℝ) = (b (Fin.last s) : ℝ) - (k_prev : ℝ) :=
                  Nat.cast_sub (le_trans hkp_lt_as.le (hab (Fin.last s)))
                have hDm_gap := hD_mono j_last.castSucc (Fin.last s) (Fin.castSucc_lt_last j_last)
                have hkp_ge_a : (D j_last.castSucc : ℝ) / 2 - δ_w * Real.log (Y : ℝ) - 1 ≤ (k_prev : ℝ) := by
                  have hfl := Nat.lt_floor_add_one ((D j_last.castSucc : ℝ) / 2 - wMult j_last.castSucc * δ_w * Real.log (Y : ℝ))
                  change (D j_last.castSucc : ℝ) / 2 - wMult j_last.castSucc * δ_w * Real.log (Y : ℝ) < (a j_last.castSucc : ℝ) + 1 at hfl
                  rw [hw1, one_mul] at hfl
                  have : (a j_last.castSucc : ℝ) ≤ (k_prev : ℝ) := Nat.cast_le.mpr hkp_bounds.1
                  linarith only [hfl, this]
                have hkp_le_b : (k_prev : ℝ) ≤ (D j_last.castSucc : ℝ) / 2 + δ_w * Real.log (Y : ℝ) + 1 := by
                  have hcl := hb_lt_R j_last.castSucc; rw [hw1, one_mul] at hcl
                  have : (k_prev : ℝ) ≤ (b j_last.castSucc : ℝ) := Nat.cast_le.mpr hkp_bounds.2
                  linarith only [hcl, this]
                have has_le := ha_le_R (Fin.last s); rw [hws] at has_le
                have hbs_ge := hb_ge_R (Fin.last s); rw [hws] at hbs_ge
                have hr4 : 4 * δ_w * Real.log (Y : ℝ) = 4 * (δ_w * Real.log (Y : ℝ)) := by ring
                have hcore := hFin_typ_core xs.sum hu_le_last hkp_lt_as.le
                  (by rw [hsubD]
                      have huR : (xs.sum : ℝ) ≤ (D j_last.castSucc : ℝ) := Nat.cast_le.mpr hu_le_jl
                      have h1 : min (c_lo_0 / 2) (g_min / 2) * Real.log (Y : ℝ) ≤ g_min * Real.log (Y : ℝ) := by
                        have := min_le_right (c_lo_0 / 2) (g_min / 2); nlinarith only [this, hgmin, hlogY_pos]
                      linarith only [hDm_gap, huR, h1])
                  (by rw [hsubD, hsubA]
                      have huR : (xs.sum : ℝ) ≤ (D j_last.castSucc : ℝ) := Nat.cast_le.mpr hu_le_jl
                      linarith only [has_le, hkp_ge_a, huR, hδL, hr4])
                  (by rw [hsubD, hsubB]; linarith only [hbs_ge, hkp_le_b, hu_ge, hδL, hr4])
                  (by rw [hsubA]
                      have h1 : c_min_blk * Real.log (Y : ℝ) ≤ (g_min / 8) * Real.log (Y : ℝ) :=
                        mul_le_mul_of_nonneg_right (min_le_right _ _) hlogY_pos.le
                      have h2 := hgap_ab j_last.castSucc (Fin.last s) (Fin.castSucc_lt_last j_last)
                      have h3 : (k_prev : ℝ) ≤ (b j_last.castSucc : ℝ) := Nat.cast_le.mpr hkp_bounds.2
                      linarith only [h1, h2, h3])
                dsimp only [F_in]; simp only [hEx, ↓reduceIte]; exact hcore
              · dsimp only [F_in]; simp only [hEx, ↓reduceIte, norm_zero]; positivity
          -- Integrate `hpt_F` over `syrProcessExpR B_sup ds'`!
          have hQ_R_le : syrProcessExpR B_sup ds' (fun xs => if Q_low xs then (1 : ℝ) else 0) ≤ syrProcessLaw ds' Q_low := by
            unfold syrProcessLaw
            have hf : (fun xs => if Q_low xs then (1 : ℝ) else 0) =
                (fun xs => @ite ℝ (Q_low xs) (Classical.propDecidable _) 1 0) := by
              funext xs; by_cases h : Q_low xs <;> simp [h]
            rw [hf]
            exact syrProcessExpR_le_syrProcessExp B_sup ds' _ (fun _ => by split_ifs <;> norm_num)
          calc ‖syrProcessExpC B_sup ds' F_in‖
              ≤ syrProcessExpR B_sup ds' (fun xs => ‖F_in xs‖) := norm_syrProcessExpC_le B_sup ds' F_in
            _ ≤ syrProcessExpR B_sup ds' (fun xs =>
                  ((K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) * 1 +
                  (2 * (10 * δ_w + 2) * Real.log (Y : ℝ)) * (if Q_low xs then (1 : ℝ) else 0)) :=
                syrProcessExpR_mono B_sup ds' fun xs => by simpa [mul_one] using hpt_F xs
            _ = ((K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) *
                  syrProcessExpR B_sup ds' (fun _ => 1) +
                (2 * (10 * δ_w + 2) * Real.log (Y : ℝ)) *
                  syrProcessExpR B_sup ds' (fun xs => if Q_low xs then (1 : ℝ) else 0) := by
                rw [syrProcessExpR_add, syrProcessExpR_const_mul, syrProcessExpR_const_mul]
            _ ≤ ((K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) * 1 +
                (2 * (10 * δ_w + 2) * Real.log (Y : ℝ)) * syrProcessLaw ds' Q_low :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (syrProcessExpR_one_le B_sup ds') (by positivity))
                  (mul_le_mul_of_nonneg_left hQ_R_le (by positivity))
            _ ≤ (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                  Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
                have hq := mul_le_mul_of_nonneg_left hQ_prob (by positivity : 0 ≤ 2 * (10 * δ_w + 2) * Real.log (Y : ℝ))
                have hr : ((K_ρ + 8 * (c_hi_last + 2) * K_ch) * Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) * 1 +
                    2 * (10 * δ_w + 2) * Real.log (Y : ℝ) * (2 * K_ch * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) =
                    (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                      Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by ring
                linarith only [hq, hr]
      -- Sum `hinner_pre` over `κ' ∈ BoxPre` to bound `‖T_id‖`!
      have hstep3 : ‖T_id‖ ≤ (2 * B_box) ^ s * (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
          (Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
        rw [hT_id_split]
        calc _ ≤ ∑ κ' ∈ BoxPre, ‖(∏ j : Fin s, wt j.castSucc (κ' j)) *
              ∑ k_last ∈ Finset.Icc (a (Fin.last s)) (b (Fin.last s)),
                wt (Fin.last s) k_last *
                  ((syrProcessLaw (ds (Fin.snoc κ' k_last)) (E_κ (Fin.snoc κ' k_last)) : ℝ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _κ' ∈ BoxPre, ((2 : ℝ) ^ s *
                ((K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                  Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)))) := by
              refine Finset.sum_le_sum fun κ' hκ' => ?_
              rw [norm_mul, norm_prod]
              have hp : ∏ j : Fin s, ‖wt j.castSucc (κ' j)‖ ≤ (2 : ℝ) ^ s := by
                calc _ ≤ ∏ _j : Fin s, (2 : ℝ) := real_prod_le_prod_jb Finset.univ (fun _ _ => norm_nonneg _) (fun j _ => hwt_norm _ _)
                  _ = (2 : ℝ) ^ s := by simp
              exact mul_le_mul hp (hinner_pre κ' hκ') (norm_nonneg _) (by positivity)
          _ = (BoxPre.card : ℝ) * (2 : ℝ) ^ s *
                ((K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                  Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (B_box * Real.log (Y : ℝ)) ^ s * (2 : ℝ) ^ s *
                ((K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                  Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBoxPre_card (by positivity)) (by positivity)
          _ = (2 * B_box) ^ s * (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                (Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := by
              rw [mul_pow, mul_pow, pow_succ]; ring
      -- Step 5: Combine `hstep1`, `hstep2`, `hstep3` (note `(log Y)^(s + 1) * (log Y)^(-(s + 8)) ≤ 1 / (log Y)^4`)!
      have hpow_comb : (Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) ≤
          1 / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (Real.log (Y : ℝ)) (s + 1), ← Real.rpow_add hlogY_pos,
          one_div, ← Real.rpow_natCast (Real.log (Y : ℝ)) 4, ← Real.rpow_neg hlogY_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hL32])
        dsimp only [A]; push_cast; linarith only
      have havg_eq :
          (((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) *
            ∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ)) =
          (∏ j : Fin (s + 1), z j) * W_avg := by
        dsimp only [W_avg]
        rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hodd : Odd q := (Finset.mem_filter.mp hq).2
        have hsum_e : eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ)) =
            ∏ j : Fin (s + 1), z j ^ compOddCount (t j) q := by
          have h1 : ∀ (S : Finset (Fin (s + 1))), eUnit (∑ j ∈ S, θ j * (compOddCount (t j) q : ℝ)) =
              ∏ j ∈ S, eUnit (θ j * (compOddCount (t j) q : ℝ)) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp [eUnit_zero]
            | @insert j S' hj ih => rw [Finset.sum_insert hj, eUnit_add, ih, Finset.prod_insert hj]
          rw [h1]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hpow : ∀ n : ℕ, eUnit (θ j * (n : ℝ)) = z j ^ n := fun n => by
            induction n with
            | zero => simp [eUnit_zero]
            | succ n ih => rw [pow_succ, ← ih, ← eUnit_add]; congr 1; push_cast; ring
          exact hpow _
        rw [hsum_e, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hcnt := (syrRenewalCount_eq_compOddCount_sub_one (t := D j) hodd).1
        have hpos_cnt : 1 ≤ compOddCount (D j + 1) q := by
          rw [compOddCount_eq_card_odd]
          exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa [compIter_zero] using hodd⟩⟩
        rw [ht_eq_D j, show compOddCount (D j + 1) q = syrRenewalCount (D j) q + 1 by omega, pow_succ']
      have hprod_z_norm : ‖∏ j : Fin (s + 1), z j‖ = 1 := by
        rw [norm_prod]; exact Finset.prod_eq_one fun j _ => hz_norm j
      have hW_tot : ‖W_avg‖ ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        have htri : ‖W_avg‖ ≤ ‖W_avg - T_emp‖ + ‖T_emp - T_id‖ + ‖T_id‖ := by
          have h1 := norm_add_le (W_avg - T_emp) T_emp
          have h2 := norm_add_le (T_emp - T_id) T_id
          rw [sub_add_cancel] at h1 h2; linarith only [h1, h2]
        have hS1 : K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1) * ((Bad.card : ℝ) / ((oddIcc Y).card : ℝ)) ≤
            K_bad_wt * (((s + 1 : ℕ) : ℝ) * (2 * K_tv + 4 * K_ch)) *
              ((Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
          have hm := mul_le_mul_of_nonneg_left hbad_prob
            (by dsimp only [K_bad_wt]; positivity : 0 ≤ K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1))
          have hr : K_bad_wt * (Real.log (Y : ℝ)) ^ (s + 1) *
              (((s + 1 : ℕ) : ℝ) * (2 * K_tv + 4 * K_ch) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) =
              K_bad_wt * (((s + 1 : ℕ) : ℝ) * (2 * K_tv + 4 * K_ch)) *
                ((Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by ring
          linarith only [hm, hr]
        have hcomb : ‖W_avg‖ ≤ K_main * ((Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by
          dsimp only [K_main]
          push_cast at hS1
          have hr : K_bad_wt * (((s : ℝ) + 1) * (2 * K_tv + 4 * K_ch)) *
                ((Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) +
              (2 * B_box) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (s + 1) * (K_d * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) +
              (2 * B_box) ^ s * (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch) *
                (Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) =
              (K_bad_wt * (((s : ℝ) + 1) * (2 * K_tv + 4 * K_ch)) + (2 * B_box) ^ (s + 1) * K_d +
                (2 * B_box) ^ s * (K_ρ + 2 * (10 * δ_w + 2) * (2 * K_ch) + 8 * (c_hi_last + 2) * K_ch)) *
                ((Real.log (Y : ℝ)) ^ (s + 1) * (Real.log (Y : ℝ)) ^ (-(A : ℝ))) := by ring
          linarith only [htri, hstep1, hS1, hstep2, hstep3, hr]
        have hK_ge : K_main ≤ K := le_max_right _ _
        have hKmain_nn : 0 ≤ K_main := by dsimp only [K_main, K_bad_wt]; positivity
        calc ‖W_avg‖ ≤ K_main * (1 / (Real.log (Y : ℝ)) ^ (4 : ℕ)) :=
              le_trans hcomb (mul_le_mul_of_nonneg_left hpow_comb hKmain_nn)
          _ = K_main / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by ring
          _ ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := div_le_div_of_nonneg_right hK_ge (pow_nonneg hlogY_pos.le 4)
      have htot_avg : ‖(((1 / ((oddIcc Y).card : ℝ) : ℝ) : ℂ)) *
          ∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ))‖ ≤
          K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        rw [havg_eq, norm_mul, hprod_z_norm, one_mul]; exact hW_tot
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hcard_pos.le)] at htot_avg
      have hmul := mul_le_mul_of_nonneg_left htot_avg hcard_pos.le
      have hrew : ((oddIcc Y).card : ℝ) * (1 / ((oddIcc Y).card : ℝ) *
          ‖∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ))‖) =
          ‖∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ))‖ := by
        rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
      linarith only [hmul, hrew]
    · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
      have htriv : ‖∑ q ∈ oddIcc Y, eUnit (∑ j : Fin (s + 1), θ j * (compOddCount (t j) q : ℝ))‖ ≤ ((oddIcc Y).card : ℝ) := by
        calc _ ≤ ∑ q ∈ oddIcc Y, ‖eUnit _‖ := norm_sum_le _ _
          _ = ((oddIcc Y).card : ℝ) := by simp [eUnit_norm]
      have h1 : (1 : ℝ) ≤ K / (Real.log (Y : ℝ)) ^ (4 : ℕ) := by
        rw [one_le_div (pow_pos hlogY_pos 4)]
        exact le_trans (pow_le_pow_left₀ hlogY_pos.le hlt.le 4) (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (oddIcc Y).card)
      linarith only [htriv, hmul]
  · -- Vacuous case `c_hi_last < c_lo_0` (`t 0 ≤ t last` contradicts `ht0`, `htlast`, `hgap`)!
    refine ⟨1, one_pos, fun {Y t} hY2 ht0 htlast hgap => ?_⟩
    exfalso
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hstep : ∀ n : ℕ, (hn : n < s + 1) → (t ⟨0, Nat.succ_pos s⟩ : ℝ) ≤ (t ⟨n, hn⟩ : ℝ) := by
      intro n; induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have hg := hgap ⟨n, by omega⟩
        have hnn : 0 ≤ g_min * Real.log (Y : ℝ) := by positivity
        simpa [Fin.succ, Fin.castSucc] using (show (t ⟨0, Nat.succ_pos s⟩ : ℝ) ≤ (t ⟨n + 1, hn⟩ : ℝ) by
          have hg' : g_min * Real.log (Y : ℝ) ≤ (t ⟨n + 1, hn⟩ : ℝ) - (t ⟨n, by omega⟩ : ℝ) := by
            simpa [Fin.succ, Fin.castSucc] using hg
          linarith only [h1, hg', hnn])
    have h0le := hstep s (Nat.lt_succ_self s)
    have hlast_eq : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = Fin.last s := rfl
    rw [hlast_eq] at h0le
    have hlt : c_hi_last * Real.log (Y : ℝ) < c_lo_0 * Real.log (Y : ℝ) :=
      mul_lt_mul_of_pos_right (not_le.mp horder) hlogY_pos
    linarith only [ht0, htlast, h0le, hlt]

/-! ### 4.4 Joint `r`-Dimensional Weyl Vanishing & Box / Leading-Digit Independence -/

/-- **Part 4(d) — Joint `r`-Dimensional Weyl Criterion (`4.82×` Past Terras)**:
for EVERY `r ≥ 1`, EVERY base `B ≥ 2` with `¬ ∃ m ≥ 1, B = 3^m`, EVERY strictly increasing
horizon vector `0 < c_0 < ... < c_{r-1} < 2 / log(4/3)`, and EVERY nonzero frequency vector
`h : Fin r → ℤ` (`h ≠ 0`):
`jointCompEnsembleWeyl (Finset.Icc 1 X) B (fun j => ⌊c j * Real.log X⌋₊) h → 0`! -/
theorem joint_comp_ensemble_weyl_tendsto {r : ℕ} (hr : 1 ≤ r) {B : ℕ} (hB : 2 ≤ B)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    {c : Fin r → ℝ} (hc_mono : StrictMono c) (hc0 : 0 < c ⟨0, hr⟩)
    (hclast : c ⟨r - 1, by omega⟩ < 2 / Real.log (4 / 3 : ℝ))
    {h : Fin r → ℤ} (hh : h ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => jointCompEnsembleWeyl (Finset.Icc 1 X) B (fun j => ⌊c j * Real.log (X : ℝ)⌋₊) h)
      Filter.atTop (nhds 0) := by
  -- Find the LARGEST index `j_* : Fin r` with `h j_* ≠ 0`!
  set NZ : Finset (Fin r) := Finset.univ.filter (fun j => h j ≠ 0)
  have hNZ_ne : NZ.Nonempty := by
    by_contra hemp
    apply hh; funext j
    by_contra hj
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  set j_star : Fin r := NZ.max' hNZ_ne
  have hj_star_nz : h j_star ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem NZ hNZ_ne)).2
  have hgt_zero : ∀ j : Fin r, j_star < j → h j = 0 := by
    intro j hgt
    by_contra hnz
    have hle := Finset.le_max' NZ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
    exact not_lt_of_ge hle hgt
  set s : ℕ := j_star.val
  have hs_lt : s < r := j_star.isLt
  -- Restrict to `Fin (s + 1)` via `j ↦ ⟨j.val, by omega⟩`.
  let c' : Fin (s + 1) → ℝ := fun j => c ⟨j.val, by omega⟩
  let h' : Fin (s + 1) → ℤ := fun j => h ⟨j.val, by omega⟩
  have hweyl_red : ∀ X : ℕ,
      jointCompEnsembleWeyl (Finset.Icc 1 X) B (fun j => ⌊c j * Real.log (X : ℝ)⌋₊) h =
      jointCompEnsembleWeyl (Finset.Icc 1 X) B (fun j => ⌊c' j * Real.log (X : ℝ)⌋₊) h' := by
    intro X; unfold jointCompEnsembleWeyl; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_; congr 1
    have hsplit : ∑ j : Fin r, (h j : ℝ) * logBase B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n : ℝ) =
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => j.val ≤ s),
          (h j : ℝ) * logBase B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n : ℝ) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      have hgt : j_star < j := by
        rw [Fin.lt_def]; by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
      rw [hgt_zero j hgt, Int.cast_zero, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (s + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := s + 1)) heq)
    · intro j _
      have hjle : j.val ≤ s := Nat.lt_succ_iff.mp j.isLt
      have hjr : j.val < r := lt_of_le_of_lt hjle hs_lt
      refine ⟨⟨j.val, hjr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  simp_rw [hweyl_red]
  -- Base case `s = 0`: reduces directly to 1D `comp_ensemble_weyl_past_terras`!
  by_cases hs0 : s = 0
  · have hc'0 : 0 < c' ⟨0, Nat.succ_pos s⟩ := hc0
    have hc'lt : c' ⟨0, Nat.succ_pos s⟩ < 2 / Real.log (4 / 3 : ℝ) :=
      lt_of_le_of_lt (hc_mono.monotone (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by simp [Fin.le_def])) hclast
    have hk_top : Filter.Tendsto (fun X : ℕ => ⌊c' ⟨0, Nat.succ_pos s⟩ * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨⌈Real.exp (((M : ℝ) + 1) / c' ⟨0, Nat.succ_pos s⟩)⌉₊ + 1, fun X hX => ?_⟩
      apply Nat.le_floor
      have h1 : Real.exp (((M : ℝ) + 1) / c' ⟨0, Nat.succ_pos s⟩) < (X : ℝ) := by
        have hR : (⌈Real.exp (((M : ℝ) + 1) / c' ⟨0, Nat.succ_pos s⟩)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [Nat.le_ceil (Real.exp (((M : ℝ) + 1) / c' ⟨0, Nat.succ_pos s⟩)), hR]
      have h2 := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      have := (div_lt_iff₀ hc'0).mp h2; linarith only [this]
    have hh'0_nz : h' ⟨0, Nat.succ_pos s⟩ ≠ 0 := by
      dsimp only [h']; convert hj_star_nz using 2; exact Fin.ext hs0.symm
    have h1d := comp_ensemble_weyl_past_terras hB hnot3 hc'0 hc'lt hk_top (Filter.Eventually.of_forall fun _ => le_rfl) hh'0_nz
    refine h1d.congr fun X => ?_
    unfold compEnsembleWeyl jointCompEnsembleWeyl
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; congr 1
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos s⟩ : Fin (s + 1))]
    · intro j _ hne; exact absurd (Fin.ext (by omega : j.val = 0)) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · -- Multidimensional case `s ≥ 1`!
    have hs1 : 1 ≤ s := by omega
    have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc'_mono : StrictMono c' := fun i₁ i₂ hlt => hc_mono hlt
    have hc'0 : 0 < c' ⟨0, Nat.succ_pos s⟩ := hc0
    have hc'last : c' (Fin.last s) < 2 / Real.log (4 / 3 : ℝ) :=
      lt_of_le_of_lt (hc_mono.monotone (show (⟨s, hs_lt⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by simp [Fin.le_def]; omega)) hclast
    have hh'_last_nz : h' (Fin.last s) ≠ 0 := hj_star_nz
    have hcos_lt : |Real.cos (Real.pi * ((h' (Fin.last s) : ℝ) * logBase B 3))| < 1 := by
      rw [← compCharFun_norm_eq_abs_cos]
      exact (compCharFun_all_lt_one_iff_not_pow_three hB).mpr hnot3 _ hh'_last_nz
    -- Minimum consecutive gap `g_raw` of `c'`.
    let gaps : Finset ℝ := Finset.univ.image (fun j : Fin s => c' j.succ - c' j.castSucc)
    have hgaps_ne : gaps.Nonempty := ⟨c' (⟨0, hs1⟩ : Fin s).succ - c' (⟨0, hs1⟩ : Fin s).castSucc,
      Finset.mem_image.mpr ⟨⟨0, hs1⟩, Finset.mem_univ _, rfl⟩⟩
    set g_raw : ℝ := gaps.min' hgaps_ne
    have hgraw_pos : 0 < g_raw := by
      rcases Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne) with ⟨j, _, hj⟩
      dsimp only [g_raw]; rw [← hj]; exact sub_pos.mpr (hc'_mono Fin.castSucc_lt_succ)
    have hgraw_le : ∀ j : Fin s, g_raw ≤ c' j.succ - c' j.castSucc := fun j =>
      Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    -- Choose slack `c_ext` strictly between `c' (Fin.last s)` and `2 / log(4/3)`!
    set c_ext : ℝ := (c' (Fin.last s) + 2 / Real.log (4 / 3 : ℝ)) / 2
    have hcext_gt : c' (Fin.last s) < c_ext := by dsimp only [c_ext]; linarith only [hc'last]
    have hcext_pos : 0 < c_ext := lt_trans (lt_of_lt_of_le hc'0 (hc'_mono.monotone (Fin.zero_le _))) hcext_gt
    have hcext_lt : c_ext < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c_ext]; linarith only [hc'last]
    set η : ℝ := min (1 / 2) (1 - c' (Fin.last s) / c_ext)
    have hη0 : 0 < η := lt_min (by norm_num) (by rw [sub_pos, div_lt_one hcext_pos]; exact hcext_gt)
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1mη : 0 < 1 - η / 2 := by linarith only [hη1]
    set θ : Fin (s + 1) → ℝ := fun j => (h' j : ℝ) * logBase B 3
    obtain ⟨K_char, hK_char, hchar⟩ := oddIcc_joint_compOddCount_charfun hs1
      (c_lo_0 := c' ⟨0, Nat.succ_pos s⟩ / 2) (c_hi_last := c_ext) (g_min := g_raw / 2)
      (half_pos hc'0) (half_pos hgraw_pos) hcext_lt (θ := θ) hcos_lt
    obtain ⟨ε_lin, K_odd, hε_pos, hK_odd, hodd⟩ := probOddIcc_compIter_log_approx 1 le_rfl hcext_pos hcext_lt
    obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_jb 1 hε_pos
    set H_sum : ℝ := ∑ j : Fin (s + 1), (h' j : ℝ)
    set H_abs : ℝ := ∑ j : Fin (s + 1), (|h' j| : ℝ)
    have hHabs_nn : 0 ≤ H_abs := Finset.sum_nonneg fun _ _ => by positivity
    set α : ℝ := H_sum / Real.log (B : ℝ)
    set K_lin_sh : ℝ := 2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp + 2 * ((s + 1 : ℕ) : ℝ) * K_odd
    set K_shell : ℝ := 16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ) + K_lin_sh
    set K_tot : ℝ := 2 + K_shell / (1 - η / 2)
    have hK_tot_pos : 0 < K_tot := by dsimp only [K_tot, K_shell, K_lin_sh]; positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L_thr : ℝ := max 800 (max ((32 / η) ^ (2 : ℕ))
      (max (64 / c' ⟨0, Nat.succ_pos s⟩) (max (64 / g_raw)
        (max ((16 / (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2)) ^ (2 : ℕ)) (K_tot / ε + 1)))))
    set X₀ : ℕ := max 4 (⌈Real.exp L_thr⌉₊ + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog_gt : L_thr < Real.log (X : ℝ) := by
      have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp L_thr < (X : ℝ) := by
        have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
        linarith only [Nat.le_ceil (Real.exp L_thr), hR]
      have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have hL800 : 800 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
    have hLη : (32 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt.le
    have hLη_sh : 64 / η ^ 2 ≤ Real.log (X : ℝ) := by
      have h1 : 64 / η ^ 2 ≤ (32 / η) ^ (2 : ℕ) := by
        rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
      exact le_trans h1 hLη
    have hLc0 : 64 / c' ⟨0, Nat.succ_pos s⟩ ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_gt.le
    have hLgm : 64 / g_raw ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlog_gt.le
    have hLc02sq : (16 / (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2)) ^ (2 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hlog_gt.le
    have hLtot : K_tot / ε < Real.log (X : ℝ) :=
      lt_of_le_of_lt (by
        have h1 : K_tot / ε + 1 ≤ L_thr :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        linarith only [h1]) hlog_gt
    have hc0L : 64 ≤ c' ⟨0, Nat.succ_pos s⟩ * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hc'0).mp hLc0; linarith only [this]
    have hgmL : 64 ≤ g_raw * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hgraw_pos).mp hLgm; linarith only [this]
    set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2))
        linarith only [this]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      exact_mod_cast h2
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have h2 : (V : ℝ) * Real.log 2 < Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right h1 hlog2
        rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
      have h3 := (Real.exp_lt_exp.mpr h2).le
      rw [Real.exp_add, Real.exp_log hlogX_pos, Real.exp_log (by norm_num),
        ← Real.log_pow, Real.exp_log (by positivity)] at h3
      have h4 : ((2 ^ V : ℕ) : ℝ) = (2 : ℝ) ^ V := by push_cast; rfl
      linarith only [h3, h4]
    have hV_le : (V : ℝ) ≤ (c' ⟨0, Nat.succ_pos s⟩ / 4) * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hL800])) hlog2.le
      have h1 : (V : ℝ) < Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
      have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
      have hll_sq : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
        have hsq : Real.log (X : ℝ) = Real.sqrt (Real.log (X : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt hlogX_pos.le).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow, Nat.cast_ofNat]
        linarith only [Real.log_le_sub_one_of_pos hsq_pos]
      have hsqrt_ge : 16 / (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2) ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have h := Real.sqrt_le_sqrt hLc02sq
        rwa [Real.sqrt_sq (by positivity)] at h
      have hll_lin : Real.log (Real.log (X : ℝ)) ≤ (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 / 8) * Real.log (X : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hsqrt_ge
          (by positivity : 0 ≤ c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 * Real.sqrt (Real.log (X : ℝ)) / 8)
        have hL : 16 / (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2) *
            (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 * Real.sqrt (Real.log (X : ℝ)) / 8) =
            2 * Real.sqrt (Real.log (X : ℝ)) := by
          field_simp [hc'0.ne', hlog2.ne']; ring
        have hR : Real.sqrt (Real.log (X : ℝ)) *
            (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 * Real.sqrt (Real.log (X : ℝ)) / 8) =
            (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 / 8) * Real.log (X : ℝ) := by
          have : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
            Real.mul_self_sqrt hlogX_pos.le
          linear_combination (c' ⟨0, Nat.succ_pos s⟩ * Real.log 2 / 8) * this
        linarith only [hll_sq, hm, hL, hR]
      have hdiv : Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (c' ⟨0, Nat.succ_pos s⟩ / 8) * Real.log (X : ℝ) := by
        rw [div_le_iff₀ hlog2]; linarith only [hll_lin]
      linarith only [h1, hdiv, hc0L]
    let f_val : ℕ → ℂ := fun n =>
      eUnit (∑ j : Fin (s + 1), (h' j : ℝ) * logBase B (compIter ⌊c' j * Real.log (X : ℝ)⌋₊ n : ℝ))
    have hshell : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), f_val (2 ^ v * q)‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      intro v hv
      obtain ⟨hY2, hlogY_lo⟩ := shell_log_lower_jb hη0 hη1 (by linarith only [hL800]) hLη_sh h2V_le hv
      set Y : ℕ := X / 2 ^ v
      have hY_le_X : Y ≤ X := Nat.div_le_self X (2 ^ v)
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      have hlogY_le_X : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hY_pos (Nat.cast_le.mpr hY_le_X)
      have h1mη_ge_half : (1 / 2 : ℝ) ≤ 1 - η / 2 := by
        have : η ≤ 1 / 2 := min_le_left _ _; linarith only [this]
      have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by nlinarith only [hlogY_lo, h1mη_ge_half, hL800]
      have hlogY_η : (16 / η) ^ (2 : ℕ) ≤ Real.log (Y : ℝ) := by
        have h1 : (32 / η) ^ (2 : ℕ) = 4 * (16 / η) ^ (2 : ℕ) := by ring
        nlinarith only [hlogY_lo, h1mη_ge_half, hLη, h1]
      let k_X : Fin (s + 1) → ℕ := fun j => ⌊c' j * Real.log (X : ℝ)⌋₊
      have hv_le_k : ∀ j : Fin (s + 1), v ≤ k_X j := fun j => by
        have hcj : c' ⟨0, Nat.succ_pos s⟩ ≤ c' j := hc'_mono.monotone (Fin.zero_le j)
        have hfl := Nat.lt_floor_add_one (c' j * Real.log (X : ℝ))
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hv.le
        have hkj_ge : (v : ℝ) < (k_X j : ℝ) + 1 := by
          have : c' ⟨0, Nat.succ_pos s⟩ * Real.log (X : ℝ) ≤ c' j * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcj hlogX_pos.le
          linarith only [hfl, hvR, hV_le, this, hc0L]
        have : v < k_X j + 1 := by exact_mod_cast hkj_ge
        omega
      let t_v : Fin (s + 1) → ℕ := fun j => k_X j - v
      have ht_lo0 : (c' ⟨0, Nat.succ_pos s⟩ / 2) * Real.log (X : ℝ) ≤ (t_v ⟨0, Nat.succ_pos s⟩ : ℝ) := by
        dsimp only [t_v]
        rw [Nat.cast_sub (hv_le_k _)]
        have hfl := Nat.lt_floor_add_one (c' ⟨0, Nat.succ_pos s⟩ * Real.log (X : ℝ))
        have hvR : (v : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hv.le
        linarith only [hfl, hvR, hV_le, hc0L]
      have ht_gap : ∀ j : Fin s, (g_raw / 2) * Real.log (X : ℝ) ≤ (t_v j.succ : ℝ) - (t_v j.castSucc : ℝ) := by
        intro j
        dsimp only [t_v]
        rw [Nat.cast_sub (hv_le_k j.succ), Nat.cast_sub (hv_le_k j.castSucc)]
        have h1 := Nat.lt_floor_add_one (c' j.succ * Real.log (X : ℝ))
        have h2 := Nat.floor_le (show 0 ≤ c' j.castSucc * Real.log (X : ℝ) by
          have := lt_of_lt_of_le hc'0 (hc'_mono.monotone (Fin.zero_le j.castSucc)); positivity)
        have hg := mul_le_mul_of_nonneg_right (hgraw_le j) hlogX_pos.le
        linarith only [h1, h2, hg, hgmL]
      have hcext_1m : c' (Fin.last s) ≤ c_ext * (1 - η / 2) ^ (2 : ℕ) := by
        have hη_le : η ≤ 1 - c' (Fin.last s) / c_ext := min_le_right _ _
        have h1 : 1 - η ≤ (1 - η / 2) ^ (2 : ℕ) := by nlinarith only [sq_nonneg (η / 2)]
        have h2 : c' (Fin.last s) / c_ext ≤ (1 - η / 2) ^ (2 : ℕ) := by linarith only [hη_le, h1]
        have := mul_le_mul_of_nonneg_left h2 hcext_pos.le
        rwa [mul_div_cancel₀ _ hcext_pos.ne'] at this
      have ht_last_le_Y : (t_v (Fin.last s) : ℝ) ≤ c_ext * Real.log (Y : ℝ) := by
        have h1 : (t_v (Fin.last s) : ℝ) ≤ (k_X (Fin.last s) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        have h2 : (k_X (Fin.last s) : ℝ) ≤ c' (Fin.last s) * Real.log (X : ℝ) :=
          Nat.floor_le (by have := lt_of_lt_of_le hc'0 (hc'_mono.monotone (Fin.zero_le (Fin.last s))); positivity)
        have h3 : (1 - η / 2) ^ (2 : ℕ) ≤ 1 - η / 2 := by nlinarith only [h1mη, hη0]
        calc (t_v (Fin.last s) : ℝ) ≤ c' (Fin.last s) * Real.log (X : ℝ) := le_trans h1 h2
          _ ≤ c_ext * (1 - η / 2) ^ (2 : ℕ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcext_1m hlogX_pos.le
          _ ≤ c_ext * (1 - η / 2) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hcext_pos.le) hlogX_pos.le
          _ = c_ext * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c_ext * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo hcext_pos.le
      have ht_le_fl_Y : ∀ j : Fin (s + 1), t_v j ≤ ⌊c_ext * Real.log (Y : ℝ)⌋₊ := fun j => by
        apply Nat.le_floor
        have hmono_k : k_X j ≤ k_X (Fin.last s) :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right (hc'_mono.monotone (Fin.le_last j)) hlogX_pos.le)
        exact le_trans (Nat.cast_le.mpr (Nat.sub_le_sub_right hmono_k v)) ht_last_le_Y
      -- Step A: Apply `oddIcc_linear_phase_weyl_bound` to `φ q := ∑ j, θ j * compOddCount (t_v j) q`!
      set φ_v : ℕ → ℝ := fun q => ∑ j : Fin (s + 1), θ j * (compOddCount (t_v j) q : ℝ)
      have hlin_bound : ‖∑ q ∈ oddIcc Y, eUnit (α * Real.log (q : ℝ) + φ_v q)‖ ≤
          ((oddIcc Y).card : ℝ) *
            ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
        refine oddIcc_linear_phase_weyl_bound hlogY_400 hη0 hη1 hlogY_η hK_char.le ?_
        intro Z hZ2 hZY hlogZ_lo
        have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogZ_le_X : Real.log (Z : ℝ) ≤ Real.log (X : ℝ) :=
          le_trans (Real.log_le_log hZ_pos (Nat.cast_le.mpr hZY)) hlogY_le_X
        have hlogZ_X_lo : (1 - η / 2) ^ (2 : ℕ) * Real.log (X : ℝ) ≤ Real.log (Z : ℝ) := by
          calc (1 - η / 2) ^ (2 : ℕ) * Real.log (X : ℝ)
              = (1 - η / 2) * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
            _ ≤ (1 - η / 2) * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_lo h1mη.le
            _ ≤ Real.log (Z : ℝ) := hlogZ_lo
        refine hchar hZ2 ?_ ?_ ?_
        · exact le_trans (mul_le_mul_of_nonneg_left hlogZ_le_X (half_pos hc'0).le) ht_lo0
        · have h1 : (t_v (Fin.last s) : ℝ) ≤ (k_X (Fin.last s) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          have h2 : (k_X (Fin.last s) : ℝ) ≤ c' (Fin.last s) * Real.log (X : ℝ) :=
            Nat.floor_le (by have := lt_of_lt_of_le hc'0 (hc'_mono.monotone (Fin.zero_le (Fin.last s))); positivity)
          calc (t_v (Fin.last s) : ℝ) ≤ c' (Fin.last s) * Real.log (X : ℝ) := le_trans h1 h2
            _ ≤ c_ext * (1 - η / 2) ^ (2 : ℕ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcext_1m hlogX_pos.le
            _ = c_ext * ((1 - η / 2) ^ (2 : ℕ) * Real.log (X : ℝ)) := by ring
            _ ≤ c_ext * Real.log (Z : ℝ) := mul_le_mul_of_nonneg_left hlogZ_X_lo hcext_pos.le
        · intro j
          exact le_trans (mul_le_mul_of_nonneg_left hlogZ_le_X (half_pos hgraw_pos).le) (ht_gap j)
      -- Step B: Compare `f_val (2 ^ v * q)` against `P_v * eUnit (α * log q + φ_v q)` on `oddIcc Y`!
      set P_v : ℂ := eUnit (-(∑ j : Fin (s + 1), (h' j : ℝ) * (t_v j : ℝ)) * logBase B 2)
      have hPv_norm : ‖P_v‖ = 1 := eUnit_norm _
      let err_j : Fin (s + 1) → ℕ → ℝ := fun j q =>
        Real.log (compIter (t_v j) q : ℝ) -
          (Real.log (q : ℝ) + (compOddCount (t_v j) q : ℝ) * Real.log 3 - (t_v j : ℝ) * Real.log 2)
      set Bad_all : Finset ℕ := (oddIcc Y).filter (fun q => ∃ j : Fin (s + 1), (Y : ℝ) ^ (-ε_lin) < err_j j q)
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      have hbad_card : (Bad_all.card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
        have hsub : Bad_all ⊆ (Finset.univ : Finset (Fin (s + 1))).biUnion
            (fun j => (oddIcc Y).filter (fun q => (Y : ℝ) ^ (-ε_lin) < err_j j q)) := by
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqY, j, hj⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hqY, hj⟩⟩
        have hle_sum : (Bad_all.card : ℝ) ≤ ∑ j : Fin (s + 1),
            (((oddIcc Y).filter (fun q => (Y : ℝ) ^ (-ε_lin) < err_j j q)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        calc (Bad_all.card : ℝ) ≤ ∑ _j : Fin (s + 1), ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
              refine le_trans hle_sum (Finset.sum_le_sum fun j _ => ?_)
              have hb := hodd hY2 (ht_le_fl_Y j)
              unfold probOddIcc at hb
              rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hcard_pos] at hb
              have hce : (((oddIcc Y).filter (fun q => (Y : ℝ) ^ (-ε_lin) < err_j j q)).card : ℝ) =
                  ((@Finset.filter _ (fun q => (Y : ℝ) ^ (-ε_lin) < err_j j q)
                    (Classical.decPred _) (oddIcc Y)).card : ℝ) :=
                congrArg Nat.cast (filter_card_eq_of_iff (oddIcc Y) fun _ _ => Iff.rfl)
              rw [hce]; linarith only [hb]
          _ = ((s + 1 : ℕ) : ℝ) * ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hpt_lin : ∀ q ∈ oddIcc Y, ‖f_val (2 ^ v * q) - P_v * eUnit (α * Real.log (q : ℝ) + φ_v q)‖ ≤
          if q ∈ Bad_all then (2 : ℝ) else 2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by
        intro q hq
        by_cases hqb : q ∈ Bad_all
        · simp only [hqb, ↓reduceIte]
          calc _ ≤ ‖f_val (2 ^ v * q)‖ + ‖P_v * eUnit _‖ := norm_sub_le _ _
            _ = 2 := by dsimp only [f_val]; rw [norm_mul, hPv_norm, eUnit_norm, eUnit_norm]; norm_num
        · simp only [hqb, ↓reduceIte]
          have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
          have hY_dec : (Y : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (Y : ℝ) := by
            rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log (Y : ℝ))]
            have h1 := hexp (Real.log (Y : ℝ)) hlogY_pos
            rwa [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
          have herr_bd : ∀ j : Fin (s + 1), |err_j j q| ≤ K_exp / Real.log (Y : ℝ) := fun j => by
            have hge := log_compIter_ge_linear_of_odd (t := t_v j) hq_odd
            have hle : err_j j q ≤ (Y : ℝ) ^ (-ε_lin) := by
              by_contra hgt; exact hqb (Finset.mem_filter.mpr ⟨hq, j, not_le.mp hgt⟩)
            rw [abs_of_nonneg (by dsimp only [err_j]; linarith only [hge])]
            exact le_trans hle hY_dec
          have hf_eq : f_val (2 ^ v * q) =
              eUnit (∑ j : Fin (s + 1), (h' j : ℝ) * logBase B (compIter (t_v j) q : ℝ)) := by
            dsimp only [f_val]; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hci : compIter (k_X j) (2 ^ v * q) = compIter (t_v j) q := by
              rw [show k_X j = t_v j + v by dsimp only [t_v]; have := hv_le_k j; omega,
                compIter_add, compIter_two_pow_mul_jb]
            rw [hci]
          have hP_eq : P_v * eUnit (α * Real.log (q : ℝ) + φ_v q) =
              eUnit (-(∑ j : Fin (s + 1), (h' j : ℝ) * (t_v j : ℝ)) * logBase B 2 + (α * Real.log (q : ℝ) + φ_v q)) := by
            dsimp only [P_v]; rw [← eUnit_add]
          rw [hf_eq, hP_eq]
          have hdiff_arg : (∑ j : Fin (s + 1), (h' j : ℝ) * logBase B (compIter (t_v j) q : ℝ)) -
              (-(∑ j : Fin (s + 1), (h' j : ℝ) * (t_v j : ℝ)) * logBase B 2 + (α * Real.log (q : ℝ) + φ_v q)) =
              (∑ j : Fin (s + 1), (h' j : ℝ) * err_j j q) / Real.log (B : ℝ) := by
            dsimp only [α, H_sum, φ_v, θ, err_j, logBase]
            have h1 : ∑ j : Fin (s + 1), (h' j : ℝ) * (Real.log (compIter (t_v j) q : ℝ) / Real.log (B : ℝ)) =
                (∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (compIter (t_v j) q : ℝ)) / Real.log (B : ℝ) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
            have h2 : ∑ j : Fin (s + 1), (h' j : ℝ) * (Real.log 3 / Real.log (B : ℝ)) * (compOddCount (t_v j) q : ℝ) =
                (∑ j : Fin (s + 1), (h' j : ℝ) * ((compOddCount (t_v j) q : ℝ) * Real.log 3)) / Real.log (B : ℝ) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
            have h3 : (∑ j : Fin (s + 1), (h' j : ℝ)) / Real.log (B : ℝ) * Real.log (q : ℝ) =
                (∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (q : ℝ)) / Real.log (B : ℝ) := by
              rw [← Finset.sum_mul]; ring
            have h4 : (∑ j : Fin (s + 1), (h' j : ℝ) * (t_v j : ℝ)) * (Real.log 2 / Real.log (B : ℝ)) =
                (∑ j : Fin (s + 1), (h' j : ℝ) * ((t_v j : ℝ) * Real.log 2)) / Real.log (B : ℝ) := by
              rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [neg_mul, h1, h2, h3, h4]
            have hnum : (∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (compIter (t_v j) q : ℝ)) -
                (-(∑ j : Fin (s + 1), (h' j : ℝ) * ((t_v j : ℝ) * Real.log 2)) +
                  ((∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (q : ℝ)) +
                    ∑ j : Fin (s + 1), (h' j : ℝ) * ((compOddCount (t_v j) q : ℝ) * Real.log 3))) =
                ∑ j : Fin (s + 1), (h' j : ℝ) *
                  (Real.log (compIter (t_v j) q : ℝ) -
                    (Real.log (q : ℝ) + (compOddCount (t_v j) q : ℝ) * Real.log 3 - (t_v j : ℝ) * Real.log 2)) := by
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
            calc (∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (compIter (t_v j) q : ℝ)) / Real.log (B : ℝ) -
                  (-((∑ j : Fin (s + 1), (h' j : ℝ) * ((t_v j : ℝ) * Real.log 2)) / Real.log (B : ℝ)) +
                    ((∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (q : ℝ)) / Real.log (B : ℝ) +
                      (∑ j : Fin (s + 1), (h' j : ℝ) * ((compOddCount (t_v j) q : ℝ) * Real.log 3)) / Real.log (B : ℝ)))
                = ((∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (compIter (t_v j) q : ℝ)) -
                    (-(∑ j : Fin (s + 1), (h' j : ℝ) * ((t_v j : ℝ) * Real.log 2)) +
                      ((∑ j : Fin (s + 1), (h' j : ℝ) * Real.log (q : ℝ)) +
                        ∑ j : Fin (s + 1), (h' j : ℝ) * ((compOddCount (t_v j) q : ℝ) * Real.log 3)))) / Real.log (B : ℝ) := by ring
              _ = _ := by rw [hnum]
          have habs_arg : |(∑ j : Fin (s + 1), (h' j : ℝ) * err_j j q) / Real.log (B : ℝ)| ≤
              H_abs / Real.log (B : ℝ) * (K_exp / Real.log (Y : ℝ)) := by
            rw [abs_div, abs_of_pos hlogB]
            have hsum_abs : |∑ j : Fin (s + 1), (h' j : ℝ) * err_j j q| ≤ H_abs * (K_exp / Real.log (Y : ℝ)) := by
              calc |∑ j : Fin (s + 1), (h' j : ℝ) * err_j j q|
                  ≤ ∑ j : Fin (s + 1), |(h' j : ℝ) * err_j j q| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin (s + 1), (|h' j| : ℝ) * (K_exp / Real.log (Y : ℝ)) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, ← Int.cast_abs]
                    exact mul_le_mul_of_nonneg_left (herr_bd j) (by positivity)
                _ = H_abs * (K_exp / Real.log (Y : ℝ)) := (Finset.sum_mul _ _ _).symm
            calc _ ≤ H_abs * (K_exp / Real.log (Y : ℝ)) / Real.log (B : ℝ) :=
                  div_le_div_of_nonneg_right hsum_abs hlogB.le
              _ = _ := by ring
          calc ‖eUnit _ - eUnit _‖
              ≤ 2 * Real.pi * |(∑ j : Fin (s + 1), (h' j : ℝ) * logBase B (compIter (t_v j) q : ℝ)) -
                  (-(∑ j : Fin (s + 1), (h' j : ℝ) * (t_v j : ℝ)) * logBase B 2 + (α * Real.log (q : ℝ) + φ_v q))| :=
                norm_eUnit_sub_eUnit_le _ _
            _ ≤ 2 * Real.pi * (H_abs / Real.log (B : ℝ) * (K_exp / Real.log (Y : ℝ))) := by
                rw [hdiff_arg]; exact mul_le_mul_of_nonneg_left habs_arg (by positivity)
            _ = 2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by ring
      have hdiff_sum : ‖∑ q ∈ oddIcc Y, f_val (2 ^ v * q) -
          P_v * ∑ q ∈ oddIcc Y, eUnit (α * Real.log (q : ℝ) + φ_v q)‖ ≤
          ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ q ∈ oddIcc Y, ‖f_val (2 ^ v * q) - P_v * eUnit (α * Real.log (q : ℝ) + φ_v q)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ oddIcc Y, (if q ∈ Bad_all then (2 : ℝ) else
                2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := Finset.sum_le_sum hpt_lin
          _ ≤ ∑ q ∈ oddIcc Y, ((if q ∈ Bad_all then (2 : ℝ) else 0) +
                2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              refine Finset.sum_le_sum fun q _ => ?_
              have hnn : 0 ≤ 2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ) := by positivity
              split_ifs <;> linarith only [hnn]
          _ = 2 * (Bad_all.card : ℝ) + ((oddIcc Y).card : ℝ) *
                (2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) := by
              have hrew : ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) =
                  2 * (((s + 1 : ℕ) : ℝ) * ((oddIcc Y).card : ℝ) * (K_odd / Real.log (Y : ℝ))) +
                    ((oddIcc Y).card : ℝ) * (2 * Real.pi * H_abs / Real.log (B : ℝ) * K_exp / Real.log (Y : ℝ)) := by
                dsimp only [K_lin_sh]; ring
              linarith only [hbad_card, hrew]
      have htot_Y : ‖∑ q ∈ oddIcc Y, f_val (2 ^ v * q)‖ ≤ ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) := by
        have htri := norm_add_le
          (∑ q ∈ oddIcc Y, f_val (2 ^ v * q) - P_v * ∑ q ∈ oddIcc Y, eUnit (α * Real.log (q : ℝ) + φ_v q))
          (P_v * ∑ q ∈ oddIcc Y, eUnit (α * Real.log (q : ℝ) + φ_v q))
        rw [sub_add_cancel, norm_mul, hPv_norm, one_mul] at htri
        have hrew : ((oddIcc Y).card : ℝ) * (K_shell / Real.log (Y : ℝ)) =
            ((oddIcc Y).card : ℝ) * (K_lin_sh / Real.log (Y : ℝ)) +
              ((oddIcc Y).card : ℝ) * ((16 + 32 * Real.pi * |α| + 8 * K_char / (1 - η / 2) ^ (4 : ℕ)) / Real.log (Y : ℝ)) := by
          dsimp only [K_shell]; ring
        linarith only [htri, hdiff_sum, hlin_bound, hrew]
      have hdiv_le : K_shell / Real.log (Y : ℝ) ≤ K_shell / (1 - η / 2) / Real.log (X : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by dsimp only [K_shell, K_lin_sh]; positivity)
          (mul_pos h1mη hlogX_pos) hlogY_lo
      exact le_trans htot_Y (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
    -- Combine `v < V` shells + `v ≥ V` tail!
    have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      have h1 := congrArg Complex.re (sum_Icc_twoVal_decomp X V (fun _ => (1 : ℂ)))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.add_re, Complex.re_sum,
        Complex.natCast_re, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := Nat.cast_nonneg _
      linarith only [h1, hnn]
    have hcard_hi : (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) ≤
        (X : ℝ) / Real.log (X : ℝ) :=
      le_trans (card_Icc_twoVal_ge_le X V) (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    rw [dist_zero_right]
    unfold jointCompEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    change (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, f_val n‖ < ε
    rw [sum_Icc_twoVal_decomp X V f_val]
    have hlo : ‖∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), f_val (2 ^ v * q)‖ ≤
        (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), f_val (2 ^ v * q)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
              (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun v hv => hshell v (Finset.mem_range.mp hv)
        _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) *
              (K_shell / (1 - η / 2) / Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_shells (by dsimp only [K_shell, K_lin_sh]; positivity)
    have hhi : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), f_val n‖ ≤
        2 * ((X : ℝ) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), ‖f_val n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V), (2 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by dsimp only [f_val]; rw [eUnit_norm]; norm_num
        _ = 2 * (((Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hcard_hi (by norm_num)
    have htot := le_trans (norm_add_le _ _) (add_le_add hlo hhi)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K_shell / (1 - η / 2) / Real.log (X : ℝ)) +
        2 * ((X : ℝ) / Real.log (X : ℝ))) = K_tot / Real.log (X : ℝ) := by
      dsimp only [K_tot]; field_simp [hX_pos.ne', hlogX_pos.ne']; ring
    have hltε : K_tot / Real.log (X : ℝ) < ε :=
      (div_lt_iff₀ hlogX_pos).mpr (by have := (div_lt_iff₀ hε).mp hLtot; linarith only [this])
    linarith only [hm, hrew, hltε]

/-- Helper: product perturbation bound on `[0, 1]^r`. -/
private theorem prod_add_le_prod_add_three_pow {r : ℕ} {x : Fin r → ℝ} {δ : ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∏ j : Fin r, (x j + δ) ≤ (∏ j : Fin r, x j) + δ * (3 : ℝ) ^ r := by
  suffices hS : ∀ S : Finset (Fin r), ∏ j ∈ S, (x j + δ) ≤ (∏ j ∈ S, x j) + δ * (3 : ℝ) ^ S.card by
    simpa [Fintype.card_fin] using hS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp; positivity
  | @insert i S' hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hprod_le1 : ∏ j ∈ S', x j ≤ 1 := by
      have h := real_prod_le_prod_jb S' (fun j _ => hx0 j) (fun j _ => hx1 j)
      simpa using h
    have hprod_nn : 0 ≤ ∏ j ∈ S', x j := Finset.prod_nonneg fun j _ => hx0 j
    have h1_le_3 : (1 : ℝ) ≤ (3 : ℝ) ^ S'.card := one_le_pow₀ (by norm_num)
    have hmul : (x i + δ) * (∏ j ∈ S', (x j + δ)) ≤ (x i + δ) * ((∏ j ∈ S', x j) + δ * (3 : ℝ) ^ S'.card) :=
      mul_le_mul_of_nonneg_left ih (add_nonneg (hx0 i) hδ0)
    have hxi_d : x i + δ ≤ 2 := by linarith only [hx1 i, hδ1]
    have h1 : δ * (∏ j ∈ S', x j) ≤ δ * (3 : ℝ) ^ S'.card :=
      mul_le_mul_of_nonneg_left (le_trans hprod_le1 h1_le_3) hδ0
    have h2 : (x i + δ) * (δ * (3 : ℝ) ^ S'.card) ≤ 2 * (δ * (3 : ℝ) ^ S'.card) :=
      mul_le_mul_of_nonneg_right hxi_d (by positivity)
    have h3 : δ * (∏ j ∈ S', x j) + x i * (δ * (3 : ℝ) ^ S'.card) + δ * (δ * (3 : ℝ) ^ S'.card) ≤
        δ * ((3 : ℝ) ^ S'.card * 3) := by
      have : x i * (δ * (3 : ℝ) ^ S'.card) + δ * (δ * (3 : ℝ) ^ S'.card) =
          (x i + δ) * (δ * (3 : ℝ) ^ S'.card) := by ring
      linarith only [h1, h2, this]
    linarith only [hmul, h3]

/-- Helper: real-valued nonnegative upper trigonometric polynomial majorizing `1_{[a, b)}(Int.fract x)`
for EVERY `0 ≤ a ≤ b ≤ 1` (including degenerate `a = b`). -/
private theorem exists_real_trigPoly_upper {a b δ : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (d : ℤ → ℂ), 1 ≤ N ∧
      (∀ x : ℝ, (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * x)).im = 0) ∧
      (∀ x : ℝ, (if a ≤ Int.fract x ∧ Int.fract x < b then (1 : ℝ) else 0) ≤
        (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * x)).re) ∧
      (d 0).im = 0 ∧ 0 ≤ (d 0).re ∧ (d 0).re < (b - a) + δ := by
  by_cases hlt : a < b
  · obtain ⟨N, cPos, _, hN1, hup, _, hc0⟩ := exists_trigPoly_interval_approx ha0 hlt hb1 hδ
    let d : ℤ → ℂ := fun h => (cPos h + starRingEnd ℂ (cPos (-h))) / 2
    have hconj_e : ∀ t : ℝ, starRingEnd ℂ (eUnit t) = eUnit (-t) := fun t => by
      unfold eUnit
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hP_eq : ∀ x : ℝ,
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * x) =
        (((∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cPos h * eUnit ((h : ℝ) * x)).re : ℝ) : ℂ) := by
      intro x
      set Q : ℂ := ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), cPos h * eUnit ((h : ℝ) * x)
      have hQconj : starRingEnd ℂ Q =
          ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), starRingEnd ℂ (cPos (-h)) * eUnit ((h : ℝ) * x) := by
        dsimp only [Q]; rw [map_sum]
        refine Finset.sum_nbij (fun h => -h) ?_ ?_ ?_ ?_
        · intro h hh; rcases Finset.mem_Ioo.mp hh with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        · intro h₁ _ h₂ _ heq; exact neg_injective heq
        · intro h hh; rcases Finset.mem_Ioo.mp hh with ⟨h1, h2⟩
          exact ⟨-h, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, neg_neg h⟩
        · intro h _
          rw [map_mul, neg_neg, hconj_e, Int.cast_neg]
          congr 2; ring
      have hsum : ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * x) = (Q + starRingEnd ℂ Q) / 2 := by
        dsimp only [d]
        have h1 : ∀ h : ℤ, (cPos h + starRingEnd ℂ (cPos (-h))) / 2 * eUnit ((h : ℝ) * x) =
            (cPos h * eUnit ((h : ℝ) * x) + starRingEnd ℂ (cPos (-h)) * eUnit ((h : ℝ) * x)) / 2 := fun _ => by ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← hQconj]
        rfl
      rw [hsum, Complex.add_conj]
      push_cast; ring
    have hd0_re : (d 0).re = (cPos 0).re := by
      dsimp only [d]; simp
    have hd0_im : (d 0).im = 0 := by
      dsimp only [d]; simp
    have hd0_nn : 0 ≤ (d 0).re := by
      -- Average `0 ≤ (P (m / (2 * N))).re` over `m ∈ range (2 * N)`!
      set M : ℕ := 2 * N
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have havg : ∑ m ∈ Finset.range M,
          ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * ((m : ℝ) / (M : ℝ))) = (M : ℂ) * d 0 := by
        rw [Finset.sum_comm]
        have h0_mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [eUnit_zero, Finset.sum_const, nsmul_eq_mul]
        · intro h hh hne
          rw [← Finset.mul_sum]
          have hgeom : ∑ m ∈ Finset.range M, eUnit ((h : ℝ) * ((m : ℝ) / (M : ℝ))) = 0 := by
            have hpow : ∀ m : ℕ, eUnit ((h : ℝ) * ((m : ℝ) / (M : ℝ))) = eUnit ((h : ℝ) / (M : ℝ)) ^ m := fun m => by
              induction m with
              | zero => simp [eUnit_zero]
              | succ m ih => rw [pow_succ, ← ih, ← eUnit_add]; congr 1; push_cast; ring
            simp_rw [hpow]
            have hne1 : eUnit ((h : ℝ) / (M : ℝ)) ≠ 1 := by
              intro h1
              obtain ⟨k, hk⟩ := (eUnit_eq_one_iff_exists_int _).mp h1
              have hk' : (h : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff hM_pos.ne').mp hk
              have hkZ : h = k * (M : ℤ) := by exact_mod_cast hk'
              rcases Finset.mem_Ioo.mp hh with ⟨hlo, hhi⟩
              have hM_eq : (M : ℤ) = 2 * (N : ℤ) := by dsimp only [M]; push_cast; ring
              rw [hM_eq] at hkZ
              rcases lt_trichotomy k 0 with hklt | rfl | hkgt
              · nlinarith only [hkZ, hlo, hklt, hN1]
              · simp at hkZ; exact hne hkZ
              · nlinarith only [hkZ, hhi, hkgt, hN1]
            rw [geom_sum_eq hne1]
            have hMpow : eUnit ((h : ℝ) / (M : ℝ)) ^ M = 1 := by
              rw [← hpow M]
              have : (h : ℝ) * ((M : ℝ) / (M : ℝ)) = (h : ℝ) := by field_simp [hM_pos.ne']
              rw [this]; exact (eUnit_eq_one_iff_exists_int _).mpr ⟨h, rfl⟩
            rw [hMpow, sub_self, zero_div]
          rw [hgeom, mul_zero]
        · intro h0; exact absurd h0_mem h0
      have hre := congrArg Complex.re havg
      rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre
      have hnn_sum : 0 ≤ ∑ m ∈ Finset.range M,
          (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), d h * eUnit ((h : ℝ) * ((m : ℝ) / (M : ℝ)))).re := by
        refine Finset.sum_nonneg fun m _ => ?_
        rw [hP_eq, Complex.ofReal_re]
        exact le_trans (by split_ifs <;> norm_num) (hup _)
      nlinarith only [hre, hnn_sum, hM_pos]
    refine ⟨N, d, hN1, fun x => by rw [hP_eq, Complex.ofReal_im],
      fun x => by rw [hP_eq, Complex.ofReal_re]; exact hup x, hd0_im, hd0_nn, by rw [hd0_re]; exact hc0.1⟩
  · have hab_eq : a = b := le_antisymm hab (not_lt.mp hlt)
    refine ⟨1, fun _ => 0, le_rfl, fun _ => by simp, fun x => ?_, by simp, by simp, by simp [hab_eq, hδ]⟩
    have hnot : ¬ (a ≤ Int.fract x ∧ Int.fract x < b) := by intro ⟨h1, h2⟩; linarith only [hab_eq, h1, h2]
    simp [hnot]

/-- **General `r`-Dimensional Weyl Criterion (`Ico` Box Equidistribution)**:
if `y : ℕ → ℕ → Fin r → ℝ` satisfies `(1 / X) ∑_{n=1}^X eUnit(∑_j h j * y X n j) → 0`
for EVERY nonzero `h : Fin r → ℤ`, then for EVERY box `∏_j [u j, v j) ⊆ [0, 1)^r`,
`probIcc X (fun n => ∀ j, u j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < v j) → ∏ j, (v j - u j)`. -/
private theorem tendsto_box_freq_of_tendsto_joint_weyl {r : ℕ}
    {y : ℕ → ℕ → Fin r → ℝ}
    (hweyl : ∀ h : Fin r → ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun X : ℕ => (((1 / (X : ℝ) : ℝ) : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, eUnit (∑ j : Fin r, (h j : ℝ) * y X n j))
        Filter.atTop (nhds 0))
    {u v : Fin r → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) (hv : ∀ j, v j ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ j : Fin r, u j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < v j))
      Filter.atTop (nhds (∏ j : Fin r, (v j - u j))) := by
  -- Step 1: Universal upper bound for EVERY box `∏ [a j, b j) ⊆ [0, 1)^r`!
  have hupper : ∀ (a b : Fin r → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) → (∀ j, b j ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
        probIcc X (fun n => ∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) ≤
          (∏ j : Fin r, (b j - a j)) + ε := by
    intro a b ha hab hb ε hε
    set δ : ℝ := min 1 (ε / (2 * (3 : ℝ) ^ r))
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hprod_δ : ∏ j : Fin r, (b j - a j + δ) ≤ (∏ j : Fin r, (b j - a j)) + ε / 2 := by
      have h1 := prod_add_le_prod_add_three_pow (x := fun j => b j - a j)
        (fun j => sub_nonneg.mpr (hab j)) (fun j => by linarith only [ha j, hb j]) hδ0.le hδ1
      have h2 : δ * (3 : ℝ) ^ r ≤ ε / 2 := by
        have hle : δ ≤ ε / (2 * (3 : ℝ) ^ r) := min_le_right _ _
        calc δ * (3 : ℝ) ^ r ≤ ε / (2 * (3 : ℝ) ^ r) * (3 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 2 := by field_simp [pow_ne_zero r (by norm_num : (3 : ℝ) ≠ 0)]
      linarith only [h1, h2]
    -- Choose real-valued nonnegative majorants `(N j, d j)` for each coordinate `j : Fin r`.
    have hex : ∀ j : Fin r, ∃ p : ℕ × (ℤ → ℂ), 1 ≤ p.1 ∧
        (∀ x : ℝ, (∑ h ∈ Finset.Ioo (-(p.1 : ℤ)) (p.1 : ℤ), p.2 h * eUnit ((h : ℝ) * x)).im = 0) ∧
        (∀ x : ℝ, (if a j ≤ Int.fract x ∧ Int.fract x < b j then (1 : ℝ) else 0) ≤
          (∑ h ∈ Finset.Ioo (-(p.1 : ℤ)) (p.1 : ℤ), p.2 h * eUnit ((h : ℝ) * x)).re) ∧
        (p.2 0).im = 0 ∧ 0 ≤ (p.2 0).re ∧ (p.2 0).re < (b j - a j) + δ := fun j => by
      obtain ⟨N, d, h1, h2, h3, h4, h5, h6⟩ := exists_real_trigPoly_upper (ha j) (hab j) (hb j) hδ0
      exact ⟨(N, d), h1, h2, h3, h4, h5, h6⟩
    choose pf hpf using hex
    let N : Fin r → ℕ := fun j => (pf j).1
    let d : Fin r → ℤ → ℂ := fun j => (pf j).2
    let P : Fin r → ℝ → ℂ := fun j x => ∑ h ∈ Finset.Ioo (-(N j : ℤ)) (N j : ℤ), d j h * eUnit ((h : ℝ) * x)
    let HBox : Finset (Fin r → ℤ) := Fintype.piFinset (fun j : Fin r => Finset.Ioo (-(N j : ℤ)) (N j : ℤ))
    have h0_mem : (0 : Fin r → ℤ) ∈ HBox := Fintype.mem_piFinset.mpr fun j => by
      have hN1 : 1 ≤ N j := (hpf j).1
      simp only [Pi.zero_apply]
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    -- Nonzero frequency sum tends to `0`.
    let W : ℕ → (Fin r → ℤ) → ℂ := fun X h =>
      (((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (∑ j : Fin r, (h j : ℝ) * y X n j)
    have herr_tendsto : Filter.Tendsto
        (fun X : ℕ => ∑ h ∈ HBox.erase 0, (∏ j : Fin r, d j (h j)) * W X h)
        Filter.atTop (nhds 0) := by
      suffices hgen : ∀ S : Finset (Fin r → ℤ), (∀ h ∈ S, h ≠ 0) →
          Filter.Tendsto (fun X : ℕ => ∑ h ∈ S, (∏ j : Fin r, d j (h j)) * W X h) Filter.atTop (nhds 0) from
        hgen (HBox.erase 0) (fun h hh => (Finset.mem_erase.mp hh).1)
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert h₀ S' hh₀ ih =>
        intro hne
        have h1 : Filter.Tendsto (fun X : ℕ => (∏ j : Fin r, d j (h₀ j)) * W X h₀) Filter.atTop (nhds 0) := by
          dsimp only [W]
          have ht := (hweyl h₀ (hne h₀ (Finset.mem_insert_self h₀ S'))).const_mul (∏ j : Fin r, d j (h₀ j))
          rwa [mul_zero] at ht
        have h2 := ih fun h hh => hne h (Finset.mem_insert_of_mem hh)
        have hadd := h1.add h2
        rw [add_zero] at hadd
        refine hadd.congr fun X => (Finset.sum_insert hh₀).symm
    have herr_ev : ∀ᶠ X : ℕ in Filter.atTop,
        ‖∑ h ∈ HBox.erase 0, (∏ j : Fin r, d j (h j)) * W X h‖ < ε / 2 := by
      have h1 := (Metric.tendsto_atTop.mp herr_tendsto) (ε / 2) (half_pos hε)
      filter_upwards [Filter.eventually_atTop.mpr h1] with X hX
      simpa [dist_zero_right] using hX
    filter_upwards [herr_ev, Filter.eventually_ge_atTop 1] with X hXerr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Pointwise real product majorization!
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        (if (∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) then (1 : ℝ) else 0) ≤
        (∏ j : Fin r, P j (y X n j)).re := by
      intro n _
      have hreal_prod : ∏ j : Fin r, P j (y X n j) = (((∏ j : Fin r, (P j (y X n j)).re : ℝ) : ℂ)) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        apply Complex.ext
        · simp
        · rw [Complex.ofReal_im]; exact (hpf j).2.1 (y X n j)
      rw [hreal_prod, Complex.ofReal_re]
      have hprod_ind : (if (∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) then (1 : ℝ) else 0) =
          ∏ j : Fin r, (if a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j then (1 : ℝ) else 0) := by
        by_cases hall : ∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j
        · simp [hall]
        · simp only [hall, ↓reduceIte]
          have hex_not : ∃ j : Fin r, ¬ (a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) := by
            by_contra hnone; exact hall fun j => by by_contra hj; exact hnone ⟨j, hj⟩
          rcases hex_not with ⟨j₀, hj₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hprod_ind]
      exact real_prod_le_prod_jb Finset.univ (fun j _ => by split_ifs <;> norm_num) (fun j _ => (hpf j).2.2.1 (y X n j))
    -- Expand `∏ j, P j (y X n j)` over `HBox`!
    have hexpand : ∀ n : ℕ, ∏ j : Fin r, P j (y X n j) =
        ∑ h ∈ HBox, (∏ j : Fin r, d j (h j)) * eUnit (∑ j : Fin r, (h j : ℝ) * y X n j) := by
      intro n
      dsimp only [P, HBox]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have he_sum : ∀ S : Finset (Fin r),
          ∏ j ∈ S, eUnit ((h j : ℝ) * y X n j) = eUnit (∑ j ∈ S, (h j : ℝ) * y X n j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [eUnit_zero]
        | @insert j S' hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, eUnit_add, ih]
      exact he_sum Finset.univ
    have hprob_le : probIcc X (fun n => ∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) ≤
        (∑ h ∈ HBox, (∏ j : Fin r, d j (h j)) * W X h).re := by
      unfold probIcc
      have hcard_eq : (((@Finset.filter _ (fun n => ∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j)
            (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ)) =
          ∑ n ∈ Finset.Icc 1 X, (if (∀ j : Fin r, a j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < b j) then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
        exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)
      rw [hcard_eq, div_eq_mul_inv, mul_comm, ← one_div]
      calc (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, _
          ≤ (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc 1 X, (∏ j : Fin r, P j (y X n j)).re :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = ((((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, ∏ j : Fin r, P j (y X n j)).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        _ = (∑ h ∈ HBox, (∏ j : Fin r, d j (h j)) * W X h).re := by
            congr 1; simp_rw [hexpand]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            dsimp only [W]; rw [← Finset.mul_sum]; ring
    have hsplit : ∑ h ∈ HBox, (∏ j : Fin r, d j (h j)) * W X h =
        (∏ j : Fin r, d j 0) * W X 0 + ∑ h ∈ HBox.erase 0, (∏ j : Fin r, d j (h j)) * W X h := by
      rw [← Finset.add_sum_erase _ _ h0_mem]; simp only [Pi.zero_apply]
    have hW0 : W X 0 = 1 := by
      dsimp only [W]
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, eUnit_zero,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      have hX_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hX_ne]
    have hd0_prod : (∏ j : Fin r, d j 0).re = ∏ j : Fin r, (d j 0).re := by
      have h1 : ∏ j : Fin r, d j 0 = (((∏ j : Fin r, (d j 0).re : ℝ) : ℂ)) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ => Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (hpf j).2.2.2.1)
      rw [h1, Complex.ofReal_re]
    have hd0_le : ∏ j : Fin r, (d j 0).re ≤ ∏ j : Fin r, (b j - a j + δ) :=
      real_prod_le_prod_jb Finset.univ (fun j _ => (hpf j).2.2.2.2.1) (fun j _ => (hpf j).2.2.2.2.2.le)
    have herr_re : (∑ h ∈ HBox.erase 0, (∏ j : Fin r, d j (h j)) * W X h).re < ε / 2 :=
      lt_of_le_of_lt (Complex.re_le_norm _) hXerr
    rw [hsplit, hW0, mul_one, Complex.add_re, hd0_prod] at hprob_le
    linarith only [hprob_le, hd0_le, hprod_δ, herr_re]
  -- Step 2: Partition `[0, 1)^r` into `3^r` disjoint boxes indexed by `σ : Fin r → Fin 3`!
  let lo : Fin r → Fin 3 → ℝ := fun j k => match k with | 0 => 0 | 1 => u j | 2 => v j
  let hi : Fin r → Fin 3 → ℝ := fun j k => match k with | 0 => u j | 1 => v j | 2 => 1
  have hlo0 : ∀ σ : Fin r → Fin 3, ∀ j, 0 ≤ lo j (σ j) := fun σ j => by
    generalize σ j = k; fin_cases k
    · exact le_rfl
    · exact hu j
    · exact le_trans (hu j) (huv j)
  have hlohi : ∀ σ : Fin r → Fin 3, ∀ j, lo j (σ j) ≤ hi j (σ j) := fun σ j => by
    generalize σ j = k; fin_cases k
    · exact hu j
    · exact huv j
    · exact hv j
  have hhi1 : ∀ σ : Fin r → Fin 3, ∀ j, hi j (σ j) ≤ 1 := fun σ j => by
    generalize σ j = k; fin_cases k
    · exact le_trans (huv j) (hv j)
    · exact hv j
    · exact le_rfl
  let E : (Fin r → Fin 3) → ℕ → ℕ → Prop := fun σ X n =>
    ∀ j : Fin r, lo j (σ j) ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < hi j (σ j)
  let vol : (Fin r → Fin 3) → ℝ := fun σ => ∏ j : Fin r, (hi j (σ j) - lo j (σ j))
  have hvol_sum : ∑ σ : Fin r → Fin 3, vol σ = 1 := by
    dsimp only [vol]
    rw [← Fintype.prod_sum (fun j k => hi j k - lo j k)]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [Fin.sum_univ_three, lo, hi]
  have hprob_sum : ∀ X : ℕ, 1 ≤ X → ∑ σ : Fin r → Fin 3, probIcc X (E σ X) = 1 := by
    intro X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold probIcc
    rw [← Finset.sum_div]
    have hcard_sum : ∑ σ : Fin r → Fin 3,
        ((@Finset.filter _ (E σ X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) = (X : ℝ) := by
      have hnat : ∑ σ : Fin r → Fin 3,
          (@Finset.filter _ (E σ X) (Classical.decPred _) (Finset.Icc 1 X)).card = (Finset.Icc 1 X).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext n
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨_, hn, _⟩; exact hn
          · intro hn
            let σ_n : Fin r → Fin 3 := fun j =>
              if Int.fract (y X n j) < u j then 0
              else if Int.fract (y X n j) < v j then 1
              else 2
            refine ⟨σ_n, hn, fun j => ?_⟩
            dsimp only [σ_n]
            split_ifs with h1 h2
            · exact ⟨Int.fract_nonneg _, h1⟩
            · exact ⟨not_lt.mp h1, h2⟩
            · exact ⟨not_lt.mp h2, Int.fract_lt_one _⟩
        · intro σ₁ _ σ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_filter] at h1 h2
          have he1 := h1.2
          have he2 := h2.2
          apply hne; funext j
          have h1j := he1 j; have h2j := he2 j
          rcases h1j with ⟨h1a, h1b⟩; rcases h2j with ⟨h2a, h2b⟩
          generalize σ₁ j = k1 at h1a h1b ⊢
          generalize σ₂ j = k2 at h2a h2b ⊢
          fin_cases k1 <;> fin_cases k2 <;>
            simp only [lo, hi] at h1a h1b h2a h2b ⊢ <;> linarith only [h1a, h1b, h2a, h2b, huv j]
      rw [← Nat.cast_sum, hnat, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hcard_sum, div_self hX_pos.ne']
  let σ₁ : Fin r → Fin 3 := fun _ => 1
  have hvol_σ₁ : vol σ₁ = ∏ j : Fin r, (v j - u j) := rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := (Fintype.card (Fin r → Fin 3) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hall_up : ∀ᶠ X : ℕ in Filter.atTop, ∀ σ : Fin r → Fin 3,
      probIcc X (E σ X) ≤ vol σ + ε / (2 * M) := by
    rw [Filter.eventually_all]
    intro σ
    exact hupper (fun j => lo j (σ j)) (fun j => hi j (σ j)) (hlo0 σ) (hlohi σ) (hhi1 σ) (ε / (2 * M)) (by positivity)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      |probIcc X (E σ₁ X) - vol σ₁| < ε := by
    filter_upwards [hall_up, Filter.eventually_ge_atTop 1] with X hXup hX1
    have hhi_bd : probIcc X (E σ₁ X) - vol σ₁ ≤ ε / 2 := by
      have h1 := hXup σ₁
      have hM1 : (1 : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Fin r → Fin 3))
      have hdiv : ε / (2 * M) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith only [hM1])
      linarith only [h1, hdiv]
    have hlo_bd : -(ε / 2) ≤ probIcc X (E σ₁ X) - vol σ₁ := by
      have hps := hprob_sum X hX1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₁)] at hps
      have hvs := hvol_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₁)] at hvs
      have hrest : ∑ σ ∈ Finset.univ.erase σ₁, probIcc X (E σ X) ≤
          (∑ σ ∈ Finset.univ.erase σ₁, vol σ) + ((Finset.univ.erase σ₁).card : ℝ) * (ε / (2 * M)) := by
        calc _ ≤ ∑ σ ∈ Finset.univ.erase σ₁, (vol σ + ε / (2 * M)) :=
              Finset.sum_le_sum fun σ _ => hXup σ
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.univ.erase σ₁).card : ℝ) ≤ M := by
        dsimp only [M]; exact_mod_cast (Finset.card_le_card (Finset.erase_subset σ₁ Finset.univ))
      have hmul : ((Finset.univ.erase σ₁).card : ℝ) * (ε / (2 * M)) ≤ ε / 2 := by
        calc _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ε / 2 := by field_simp [hM_pos.ne']
      linarith only [hps, hvs, hrest, hmul]
    rw [abs_lt]; constructor <;> linarith only [hhi_bd, hlo_bd, hε]
  rcases Filter.eventually_atTop.mp hev with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun X hX => ?_⟩
  rw [Real.dist_eq, ← hvol_σ₁]
  have hcongr : probIcc X (fun n => ∀ j : Fin r, u j ≤ Int.fract (y X n j) ∧ Int.fract (y X n j) < v j) =
      probIcc X (E σ₁ X) := by
    unfold probIcc; congr 2
  rw [hcongr]
  exact hX₀ X hX

/-- **Part 4(e) — Multidimensional Joint Benford Mantissa Independence (`Ico` Boxes, `4.82×` Past Terras)**:
for EVERY `r ≥ 1`, EVERY base `B ≥ 2` not a power of `3`, EVERY strictly increasing horizon vector
`0 < c_0 < ... < c_{r-1} < 2 / log(4/3)`, and EVERY box `∏_j [u j, v j) ⊆ [0, 1)^r`,
the joint mantissas `(mantissa B (T^{⌊c_0 log X⌋} n), ..., mantissa B (T^{⌊c_{r-1} log X⌋} n))`
are asymptotically **independent `Uniform[0, 1)`**! -/
theorem joint_comp_ensemble_mantissa_indep_Ico {r : ℕ} (hr : 1 ≤ r) {B : ℕ} (hB : 2 ≤ B)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    {c : Fin r → ℝ} (hc_mono : StrictMono c) (hc0 : 0 < c ⟨0, hr⟩)
    (hclast : c ⟨r - 1, by omega⟩ < 2 / Real.log (4 / 3 : ℝ))
    {u v : Fin r → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) (hv : ∀ j, v j ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ j : Fin r,
        u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) < v j))
      Filter.atTop (nhds (∏ j : Fin r, (v j - u j))) := by
  refine tendsto_box_freq_of_tendsto_joint_weyl
    (y := fun X n j => logBase B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n : ℝ)) ?_ hu huv hv
  intro h hh
  have h1 := joint_comp_ensemble_weyl_tendsto hr hB hnot3 hc_mono hc0 hclast hh
  refine h1.congr fun X => ?_
  unfold jointCompEnsembleWeyl
  rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- **Part 4(f) — Multidimensional Joint Benford Mantissa Independence (`Icc` Closed Boxes, `4.82×` Past Terras)**. -/
theorem joint_comp_ensemble_mantissa_indep_Icc {r : ℕ} (hr : 1 ≤ r) {B : ℕ} (hB : 2 ≤ B)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    {c : Fin r → ℝ} (hc_mono : StrictMono c) (hc0 : 0 < c ⟨0, hr⟩)
    (hclast : c ⟨r - 1, by omega⟩ < 2 / Real.log (4 / 3 : ℝ))
    {u v : Fin r → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) (hv : ∀ j, v j ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ j : Fin r,
        u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ≤ v j))
      Filter.atTop (nhds (∏ j : Fin r, (v j - u j))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (3 : ℝ) ^ r))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let v' : Fin r → ℝ := fun j => min 1 (v j + δ)
  have huv' : ∀ j, u j ≤ v' j := fun j => le_min (le_trans (huv j) (hv j)) (by linarith only [huv j, hδ0])
  have hv'1 : ∀ j, v' j ≤ 1 := fun j => min_le_left _ _
  have hprod_le : ∏ j : Fin r, (v' j - u j) ≤ (∏ j : Fin r, (v j - u j)) + ε / 2 := by
    have h1 : ∏ j : Fin r, (v' j - u j) ≤ ∏ j : Fin r, (v j - u j + δ) :=
      real_prod_le_prod_jb Finset.univ (fun j _ => sub_nonneg.mpr (huv' j))
        (fun j _ => by dsimp only [v']; linarith only [min_le_right (1 : ℝ) (v j + δ)])
    have h2 := prod_add_le_prod_add_three_pow (x := fun j => v j - u j)
      (fun j => sub_nonneg.mpr (huv j)) (fun j => by linarith only [hu j, hv j]) hδ0.le hδ1
    have h3 : δ * (3 : ℝ) ^ r ≤ ε / 2 := by
      have hle : δ ≤ ε / (2 * (3 : ℝ) ^ r) := min_le_right _ _
      calc δ * (3 : ℝ) ^ r ≤ ε / (2 * (3 : ℝ) ^ r) * (3 : ℝ) ^ r := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε / 2 := by field_simp [pow_ne_zero r (by norm_num : (3 : ℝ) ≠ 0)]
    linarith only [h1, h2, h3]
  have hlo := (Metric.tendsto_atTop.mp
    (joint_comp_ensemble_mantissa_indep_Ico hr hB hnot3 hc_mono hc0 hclast hu huv hv)) (ε / 2) (half_pos hε)
  have hhi := (Metric.tendsto_atTop.mp
    (joint_comp_ensemble_mantissa_indep_Ico hr hB hnot3 hc_mono hc0 hclast hu huv' hv'1)) (ε / 2) (half_pos hε)
  rcases hlo with ⟨X₁, hX₁⟩
  rcases hhi with ⟨X₂, hX₂⟩
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hX₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hmono_lo :
      probIcc X (fun n => ∀ j : Fin r, u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) < v j) ≤
      probIcc X (fun n => ∀ j : Fin r, u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ≤ v j) :=
    probIcc_mono X fun n _ h j => ⟨(h j).1, (h j).2.le⟩
  have hmono_hi :
      probIcc X (fun n => ∀ j : Fin r, u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ≤ v j) ≤
      probIcc X (fun n => ∀ j : Fin r, u j ≤ mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) ∧
        mantissa B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) < v' j) :=
    probIcc_mono X fun n _ h j => ⟨(h j).1, by
      dsimp only [v']; exact lt_min (Int.fract_lt_one _) (by linarith only [(h j).2, hδ0])⟩
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h2.2, hmono_lo, hmono_hi, hprod_le, hε]

/-- **Part 4(g) — Multidimensional Joint Benford Leading-Digit Independence (`4.82×` Past Terras)**:
for EVERY `r ≥ 1`, EVERY base `B ≥ 2` not a power of `3`, EVERY strictly increasing horizon vector
`0 < c_0 < ... < c_{r-1} < 2 / log(4/3)`, and EVERY tuple of base-`B` leading digits `d : Fin r → ℕ`
with `1 ≤ d j < B`:
`probIcc X (fun n => ∀ j, leadingDigit B (compIter ⌊c j * log X⌋₊ n) = d j) → ∏ j, logBase B (1 + 1 / d j)`! -/
theorem joint_comp_ensemble_leading_digit_indep {r : ℕ} (hr : 1 ≤ r) {B : ℕ} (hB : 2 ≤ B)
    (hnot3 : ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)
    {c : Fin r → ℝ} (hc_mono : StrictMono c) (hc0 : 0 < c ⟨0, hr⟩)
    (hclast : c ⟨r - 1, by omega⟩ < 2 / Real.log (4 / 3 : ℝ))
    {d : Fin r → ℕ} (hd1 : ∀ j, 1 ≤ d j) (hdB : ∀ j, d j < B) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ j : Fin r,
        leadingDigit B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) = d j))
      Filter.atTop (nhds (∏ j : Fin r, logBase B (1 + 1 / (d j : ℝ)))) := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  let u : Fin r → ℝ := fun j => logBase B (d j : ℝ)
  let v : Fin r → ℝ := fun j => logBase B ((d j + 1 : ℕ) : ℝ)
  have hu : ∀ j, 0 ≤ u j := fun j => by
    dsimp only [u]; unfold logBase
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd1 j)) hlogB.le
  have huv : ∀ j, u j ≤ v j := fun j => by
    dsimp only [u, v]; unfold logBase
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (by have := hd1 j; omega)) (by exact_mod_cast Nat.le_succ (d j)))
      hlogB.le
  have hv : ∀ j, v j ≤ 1 := fun j => by
    dsimp only [v]; unfold logBase
    rw [div_le_one hlogB]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) (by exact_mod_cast (show d j + 1 ≤ B by have := hdB j; omega))
  have hdiff : ∀ j, v j - u j = logBase B (1 + 1 / (d j : ℝ)) := fun j => by
    dsimp only [u, v]; unfold logBase
    have hd_pos : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr (by have := hd1 j; omega)
    rw [← sub_div, ← Real.log_div (by positivity) hd_pos.ne']
    congr 2; push_cast; field_simp [hd_pos.ne']
  have hlim := joint_comp_ensemble_mantissa_indep_Ico hr hB hnot3 hc_mono hc0 hclast hu huv hv
  have hlim' : ∏ j : Fin r, (v j - u j) = ∏ j : Fin r, logBase B (1 + 1 / (d j : ℝ)) :=
    Finset.prod_congr rfl fun j _ => hdiff j
  rw [hlim'] at hlim
  refine hlim.congr fun X => ?_
  unfold probIcc
  congr 2
  refine filter_card_eq_of_iff (Finset.Icc 1 X) fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  refine forall_congr' fun j => ?_
  have hci1 : 1 ≤ compIter ⌊c j * Real.log (X : ℝ)⌋₊ n := by
    have hge := compIter_ge_div_pow_two ⌊c j * Real.log (X : ℝ)⌋₊ n
    by_contra hlt
    have h0 : compIter ⌊c j * Real.log (X : ℝ)⌋₊ n = 0 := by omega
    rw [h0, mul_zero] at hge; omega
  exact (leadingDigit_eq_iff_mantissa_mem hB (hd1 j) hci1).symm

end Part4Lag1AndJointIndependence

/-!
## Part 5: Master Capstone — Exact Three-Way Base-`B` Obstruction Trichotomy & Joint Benford Independence
-/

section Part5MasterCapstone

/-- **Master Theorem — Exact Three-Way Base-`B` Ensemble-Benford Obstruction Trichotomy &
Multidimensional Joint Benford Independence (`4.82×` Past Terras)**:
simultaneously packages all four pillars proved in this module:
1. **Three-Way Spectral Contraction & Base-Power Characterization**:
   `T` contracts all harmonics iff `B ≠ 3^m`; `S` contracts iff `B ≠ 2^m`; `C` contracts iff `B ≠ 6^m`.
2. **Exact Permanent Non-Vanishing Weyl Harmonics (`4.82×` Past Terras)**:
   at the forbidden bases `3^m` (`T`), `2^m` (`S`), `6^m` (`C`), the harmonic `h = m` converges to the
   explicit strictly positive Euler–Maclaurin constants `1/√(1+(2π/log a)^2)` (`> 17/100`, `> 10/100`, `> 27/100`).
3. **Complete Three-Way IFF Ensemble-Benford Classification (`4.82×` Past Terras)**:
   mantissa equidistribution holds for `T^k` iff `B ≠ 3^m`, for `S^k` iff `B ≠ 2^m`, and for `C^k` iff `B ≠ 6^m`,
   with concrete separation at `B = 3, 4, 6, 10`.
4. **Sharp 2D Lag-1 Correlation Breakdown vs `r`-D Joint Benford Independence**:
   adjacent iterates `(T^k, T^{k+1})` fail 2D independence in EVERY base `B ≥ 2` (concentrating on two
   parallel diagonal lines of `𝕋²`), whereas macro-separated `r`-tuples `(T^{⌊c_0 log X⌋}, ..., T^{⌊c_{r-1} log X⌋})`
   (`0 < c_0 < ... < c_{r-1} < 2 / log(4/3)`) satisfy full `r`-dimensional joint Benford mantissa and
   leading-digit independence in every base `B ≠ 3^m`. -/
theorem collatz_joint_benford_base_obstruction_master :
    -- (1) Three-way spectral contraction dichotomy
    ((∀ {B : ℕ}, 2 ≤ B → ((∀ h : ℤ, h ≠ 0 → ‖compCharFun B h‖ < 1) ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)) ∧
     (∀ {B : ℕ}, 2 ≤ B → ((∀ h : ℤ, h ≠ 0 → ‖geomCharInf B h‖ < 1) ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m)) ∧
     (∀ {B : ℕ}, 2 ≤ B → ((∀ h : ℤ, h ≠ 0 → matInfNorm (stdTransferMat ((h : ℝ) * logBase B 6) ^ 3) < 1) ↔
        ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m))) ∧
    -- (2) Quantitative permanent non-vanishing Weyl harmonic lower bounds (`4.82×` past Terras)
    ((17 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 3) ^ 2) ∧
     (10 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 2) ^ 2) ∧
     (27 / 100 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log 6) ^ 2)) ∧
    -- (3) Complete three-way IFF ensemble-Benford classification (`4.82×` past Terras)
    ((∀ {B : ℕ}, 2 ≤ B → ∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        ∀ {k : ℕ → ℕ}, Filter.Tendsto k Filter.atTop Filter.atTop →
          (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
          ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
              Filter.Tendsto (fun X : ℕ => probIcc X (fun n => u ≤ mantissa B (compIter (k X) n) ∧
                mantissa B (compIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ↔
           ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m)) ∧
     (∀ {B : ℕ}, 2 ≤ B → ∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
        ∀ {k : ℕ → ℕ}, Filter.Tendsto k Filter.atTop Filter.atTop →
          (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
          ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
              Filter.Tendsto (fun X : ℕ => probIcc X (fun n => u ≤ mantissa B (syracuseIter (k X) (stripTwos n)) ∧
                mantissa B (syracuseIter (k X) (stripTwos n)) < v)) Filter.atTop (nhds (v - u))) ↔
           ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 2 ^ m)) ∧
     (∀ {B : ℕ}, 2 ≤ B → ∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
        ∀ {k : ℕ → ℕ}, Filter.Tendsto k Filter.atTop Filter.atTop →
          (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
          ((∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
              Filter.Tendsto (fun X : ℕ => probIcc X (fun n => u ≤ mantissa B (collatzIter (k X) n) ∧
                mantissa B (collatzIter (k X) n) < v)) Filter.atTop (nhds (v - u))) ↔
           ¬ ∃ m : ℕ, 1 ≤ m ∧ B = 6 ^ m))) ∧
    -- (4) Sharp lag-1 breakdown (ALL bases `B ≥ 2`) vs `r`-D joint Benford leading-digit independence (`B ≠ 3^m`)
    ((∀ {B : ℕ}, 2 ≤ B → ∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        ∀ {k : ℕ → ℕ}, (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
          ¬ ∀ (u₁ v₁ u₂ v₂ : ℝ), 0 ≤ u₁ → u₁ < v₁ → v₁ ≤ 1 → 0 ≤ u₂ → u₂ < v₂ → v₂ ≤ 1 →
            Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
              (u₁ ≤ mantissa B (compIter (k X) n) ∧ mantissa B (compIter (k X) n) < v₁) ∧
              (u₂ ≤ mantissa B (compIter (k X + 1) n) ∧ mantissa B (compIter (k X + 1) n) < v₂)))
              Filter.atTop (nhds ((v₁ - u₁) * (v₂ - u₂)))) ∧
     (∀ {r : ℕ} (hr : 1 ≤ r) {B : ℕ}, 2 ≤ B → (¬ ∃ m : ℕ, 1 ≤ m ∧ B = 3 ^ m) →
        ∀ {c : Fin r → ℝ}, StrictMono c → 0 < c ⟨0, hr⟩ →
          c ⟨r - 1, by omega⟩ < 2 / Real.log (4 / 3 : ℝ) →
          ∀ {d : Fin r → ℕ}, (∀ j, 1 ≤ d j) → (∀ j, d j < B) →
            Filter.Tendsto (fun X : ℕ => probIcc X (fun n => ∀ j : Fin r,
              leadingDigit B (compIter ⌊c j * Real.log (X : ℝ)⌋₊ n) = d j))
              Filter.atTop (nhds (∏ j : Fin r, logBase B (1 + 1 / (d j : ℝ)))))) :=
  ⟨⟨fun hB => compCharFun_all_lt_one_iff_not_pow_three hB,
    fun hB => geomCharInf_all_lt_one_iff_not_pow_two hB,
    fun hB => stdTransferMat_all_lt_one_iff_not_pow_six hB⟩,
   ⟨inv_sqrt_base3_gt_17_100, inv_sqrt_base2_gt_10_100, inv_sqrt_base6_gt_27_100⟩,
   ⟨fun {_B} hB {_c} hc0 hclt {_k} htop hle => (comp_ensemble_benford_iff_not_pow_three hB hc0 hclt htop hle).2,
    fun {_B} hB {_c} hc0 hclt {_k} htop hle => (syracuse_ensemble_benford_iff_not_pow_two hB hc0 hclt htop hle).2,
    fun {_B} hB {_c} hc0 hclt {_k} htop hle => (std_ensemble_benford_iff_not_pow_six hB hc0 hclt htop hle).2⟩,
   ⟨fun {_B} hB {_c} hc0 hclt {_k} hle => comp_lag1_joint_independence_fails hB hc0 hclt hle,
    fun {_r} hr {_B} hB hnot3 {_c} hc_mono hc0 hclast {_d} hd1 hdB =>
      joint_comp_ensemble_leading_digit_indep hr hB hnot3 hc_mono hc0 hclast hd1 hdB⟩⟩

end Part5MasterCapstone

end CollatzJointBenfordBaseObstruction

end
