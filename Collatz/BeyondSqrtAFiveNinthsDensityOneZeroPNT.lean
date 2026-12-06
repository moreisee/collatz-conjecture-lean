module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Breaking the `√a` Barrier: Simultaneous `100%` Natural-Density-1 Cycle Exclusion up to `a^(5/9 - ε)` (`5/9 = 0.5555... > 7/13 > 1/2`, `ZERO` PNT, `ZERO` Baker)

Self-contained elementary formalization depending ONLY on committed `HEAD == 92723d5` with **ZERO**
deep number-theory theorems, **ZERO** Baker/Rhin/PNT hypotheses, and **ZERO** option overrides.
Upgrades our `a^(1/2 - ε)` natural-density-1 theorem strictly past the square-root barrier (and past
the single-level `4×4` `7/13 = 0.53846...` threshold of Report `[IO3A]`) all the way to the sharp
global divided-difference optimum **`5/9 = 0.55555...`**:

1. **§1. Universal `(2m - 1)!!` Distinct-Element Half-Integer Approximation (`∀ m ≥ 2, BOTH ax ± 1`)**:
   - Proves `oddHarmonic m ≤ 1 + Real.log (2 * m)` purely from `Real.add_one_le_exp`.
   - Converts the universal `(2m - 1)!!` cycle product bound into the sharp analytic approximation
     `|octaveF r m t - (u + 1/2)| ≤ deltaM m := (1 + Real.log (2 * m)) / m` (`t = sSumAny c m - m * r ∈ [1, m - 1]`),
     and proves injectivity `u ↦ t` for every `m ≥ 16` (`2 * deltaM m < 1`).
2. **§2. Self-Contained `k = 2` (`3`-Point) & `k = 3` (`4`-Point) Divided-Difference Rolle Theorems**:
   - `exists_divDiff2_eq_deriv2` & `exists_divDiff3_eq_deriv3` via Newton interpolation + Rolle's theorem,
     yielding exact two-sided curvature bounds `divDiff2 (octaveF r m) ∈ [lam2 r m, 2 * lam2 r m]` and
     `divDiff3 (octaveF r m) ∈ [lam3 r m, 2 * lam3 r m]`.
3. **§3. `k = 2`-Stride-Boosted `k = 3` Divided-Difference Counting Theorem (`[IO3A]` Upgraded `7/13 → 5/9`!)**:
   - **`k = 2` Consecutive-Triple Gap Lemma**: Whenever `2 * deltaM m < lam2 r m`, EVERY triple of bad
     exponents `x₀ < x₁ < x₂` obeys `(x₂ - x₀)^3 > 4 / (3 * lam2 r m)` (forbidding `D₂ = 0` and bounding
     `P₂ ≤ W^3 / 4`).
   - **`k = 3` Stride-Boosted Quadruple Bound**: Plugging the `k = 2` gap `d_i ≥ s * H₂` into a strided
     quadruple `z₀ < z_{2s} < z_{4s} < z_{6s}` inside any interval of length `≤ H₃ = ⌊(9 / lam3 r m)^(1/6)⌋`
     cancels BOTH `2^r` AND `m^2` in `deltaM m * lam2 r m / lam3 r m = O(log m)`!
     Hence EVERY `H₃`-interval contains AT MOST `O((log m)^(1/3))` bad exponents, giving
     `N(r, m) = O(2^(r/6) * m^(1/2) * (1 + log(2m))^(1/3))`!
4. **§4. ULTIMATE `a^(5/9 - ε)` & `a^(7/13 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREMS (`∀ ε > 0`)**:
   - **`param_five_ninths_octave_bad_le`**: In every sufficiently large octave `r`, AT MOST `C * 2^(r * (1 - ε / 2))`
     of the `2^(r - 1)` odd integers have ANY `AxbMCycle` with `1 ≤ C.K ≤ a^(5/9 - ε)` (not even `{1}`, BOTH `ax ± 1`)!
   - **`param_five_ninths_natural_density_one`**: For EVERY `ε > 0`,
     **`Filter.Tendsto (fun N => #{k < N | NoAxbCyclesPow (5/9 - ε) (2k + 3)} / N) Filter.atTop (nhds 1)`**!
   - **`param_seven_thirteenths_natural_density_one`** (`7/13 = 0.53846... > 1/2`) & **`param_eleven_twentieths_natural_density_one`**
     (explicit unconditional density `1` at `1 ≤ C.K ≤ a^(11/20)` = `a^(0.55) ≫ √a`!) + master capstone.
-/

@[expose] public section

namespace BeyondSqrtAFiveNinthsDensityOneZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-! ## §1. Universal `(2m - 1)!!` Distinct-Element Half-Integer Approximation -/

section DistinctHalfIntegerApprox

private lemma syrOddCycleAny_step_plus_fin {a m : ℕ} (c : SyrOddCycleAny a 1 m) (i : Fin m) :
    a * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
  exact_mod_cast c.hstep i

private lemma syrOddCycleAny_step_minus_fin {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) m) (i : Fin m) :
    a * c.x i - 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
  have hx : 1 ≤ c.x i := c.hx_pos i
  have hax : 1 ≤ a * c.x i := Nat.mul_pos ha hx
  have hz : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
  exact_mod_cast hz.trans (c.hstep i)

private lemma sSumAny_eq_fin_sum {a m : ℕ} {b : ℤ} (c : SyrOddCycleAny a b m) :
    sSumAny c m = ∑ i : Fin m, c.v i := by
  unfold sSumAny vSeqAny
  symm
  have h1 : (∑ i : Fin m, c.v i) = ∑ i : Fin m, c.v ⟨i.1 % m, Nat.mod_lt i.1 c.hk⟩ :=
    Finset.sum_congr rfl (fun i _ => by congr 1; ext; exact (Nat.mod_eq_of_lt i.2).symm)
  rw [h1, Fin.sum_univ_eq_sum_range (fun r => c.v ⟨r % m, Nat.mod_lt r c.hk⟩) m]

private lemma nextIdx_bijective_loc {m : ℕ} (hm : 1 ≤ m) : Function.Bijective (nextIdx hm) := by
  let prev : Fin m → Fin m := fun j => ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨prev, ?_, ?_⟩
  · intro i; ext; dsimp [nextIdx, prev]
    by_cases hlt : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + m - 1 = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have heq : i.1 + 1 = m := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · intro j; ext; dsimp [nextIdx, prev]; rw [Nat.mod_add_mod]
    have h1 : j.1 + m - 1 + 1 = j.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma syrOddCycleAny_prod_eq_plus {a m : ℕ} (c : SyrOddCycleAny a 1 m) :
    2 ^ sSumAny c m * (∏ i : Fin m, c.x i) = ∏ i : Fin m, (a * c.x i + 1) := by
  have hnext_prod : (∏ i : Fin m, c.x (nextIdx c.hk i)) = ∏ i : Fin m, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_loc c.hk) _ _ (fun _ => rfl)
  rw [sSumAny_eq_fin_sum, ← Finset.prod_pow_eq_pow_sum, ← hnext_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (syrOddCycleAny_step_plus_fin c i).symm)

private lemma syrOddCycleAny_prod_eq_minus {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) m) :
    2 ^ sSumAny c m * (∏ i : Fin m, c.x i) = ∏ i : Fin m, (a * c.x i - 1) := by
  have hnext_prod : (∏ i : Fin m, c.x (nextIdx c.hk i)) = ∏ i : Fin m, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_loc c.hk) _ _ (fun _ => rfl)
  rw [sSumAny_eq_fin_sum, ← Finset.prod_pow_eq_pow_sum, ← hnext_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (syrOddCycleAny_step_minus_fin ha c i).symm)

private lemma nat_finset_prod_lt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) (hpos : ∀ i ∈ s, 0 < g i)
    (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  rcases hlt with ⟨i₀, hi₀, hlt₀⟩
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_pos (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest_le) (Nat.mul_lt_mul_of_pos_right hlt₀ hrest_pos)

private lemma real_finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a :=
      le_trans (hf a (Finset.mem_insert_self a s)) (hle a (Finset.mem_insert_self a s))
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hfs hga

private lemma amgm_three_real (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
  have h2 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have hid : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
      6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  linarith

private lemma syrOddCycleAny_sorted_lower {a m : ℕ} {b : ℤ} (c : SyrOddCycleAny a b m) :
    ∃ y : Fin m → ℕ, (∀ i : Fin m, 2 * i.1 + 1 ≤ y i) ∧
      ∀ f : ℕ → ℕ, (∏ i : Fin m, f (c.x i)) = ∏ i : Fin m, f (y i) := by
  let S : Finset ℕ := Finset.univ.image c.x
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ c.hx_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin m ≃o S := S.orderIsoOfFin hcard
  let y : Fin m → ℕ := fun i => (e i).1
  have hy_odd : ∀ i : Fin m, y i % 2 = 1 := by
    intro i; have hmem : y i ∈ S := (e i).2
    rw [Finset.mem_image] at hmem; rcases hmem with ⟨j, _, hj⟩
    rw [← hj]; exact c.hx_odd j
  have hy_strict : StrictMono y := fun i j hij => e.strictMono hij
  have hy_lb : ∀ n : ℕ, ∀ hn : n < m, 2 * n + 1 ≤ y ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro hn; have := hy_odd ⟨0, hn⟩; omega
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hlt : y ⟨n, by omega⟩ < y ⟨n + 1, hn⟩ := hy_strict (show (⟨n, by omega⟩ : Fin m) < ⟨n + 1, hn⟩ by simp)
      have ho1 := hy_odd ⟨n, by omega⟩; have ho2 := hy_odd ⟨n + 1, hn⟩; omega
  refine ⟨y, fun i => hy_lb i.1 i.2, ?_⟩
  intro f
  have h1 : (∏ i : Fin m, f (c.x i)) = ∏ x ∈ S, f x :=
    (Finset.prod_image (fun i _ j _ hij => c.hx_inj hij)).symm
  have h2 : (∏ i : Fin m, f (y i)) = ∏ x ∈ S, f x := by
    rw [← Finset.prod_coe_sort S f]
    exact Fintype.prod_equiv e.toEquiv (fun i => f (e i).1) (fun x => f x.1) (fun _ => rfl)
  exact h1.trans h2.symm

private lemma double_factorial_plus_loc {a m : ℕ} (c : SyrOddCycleAny a 1 m) :
    (∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m ≤ ∏ i : Fin m, ((2 * i.1 + 1) * a + 1) := by
  obtain ⟨y, hy_lb, hy_prod⟩ := syrOddCycleAny_sorted_lower c
  have hpeq := syrOddCycleAny_prod_eq_plus c
  have hterm : ∀ i : Fin m, (2 * i.1 + 1) * (a * y i + 1) ≤ ((2 * i.1 + 1) * a + 1) * y i := by
    intro i; have h1 := hy_lb i; nlinarith
  have hprod_le : (∏ i : Fin m, ((2 * i.1 + 1) * (a * y i + 1))) ≤
      ∏ i : Fin m, (((2 * i.1 + 1) * a + 1) * y i) :=
    Finset.prod_le_prod (fun i _ => hterm i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
  have hpx_pos : 0 < ∏ i : Fin m, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have hfinal : ((∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m) * (∏ i : Fin m, c.x i) ≤
      (∏ i : Fin m, ((2 * i.1 + 1) * a + 1)) * (∏ i : Fin m, c.x i) := by
    calc ((∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m) * (∏ i : Fin m, c.x i)
        = (∏ i : Fin m, (2 * i.1 + 1)) * (2 ^ sSumAny c m * (∏ i : Fin m, c.x i)) := by ring
      _ = (∏ i : Fin m, (2 * i.1 + 1)) * (∏ i : Fin m, (a * c.x i + 1)) := by rw [hpeq]
      _ = (∏ i : Fin m, (2 * i.1 + 1)) * (∏ i : Fin m, (a * y i + 1)) := by rw [hy_prod (fun t => a * t + 1)]
      _ ≤ (∏ i : Fin m, ((2 * i.1 + 1) * a + 1)) * (∏ i : Fin m, y i) := hprod_le
      _ = (∏ i : Fin m, ((2 * i.1 + 1) * a + 1)) * (∏ i : Fin m, c.x i) := by rw [← hy_prod (fun t => t)]
  exact Nat.le_of_mul_le_mul_right hfinal hpx_pos

private lemma double_factorial_minus_loc {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) m) :
    (∏ i : Fin m, ((2 * i.1 + 1) * a - 1)) ≤ (∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m := by
  obtain ⟨y, hy_lb, hy_prod⟩ := syrOddCycleAny_sorted_lower c
  have hpeq := syrOddCycleAny_prod_eq_minus ha c
  have hterm : ∀ i : Fin m, ((2 * i.1 + 1) * a - 1) * y i ≤ (2 * i.1 + 1) * (a * y i - 1) := by
    intro i; have h1 := hy_lb i
    have hka : 1 ≤ (2 * i.1 + 1) * a := Nat.mul_pos (by omega) ha
    have hay : 1 ≤ a * y i := Nat.mul_pos ha (by omega)
    zify [hka, hay]; nlinarith
  have hprod_le : (∏ i : Fin m, (((2 * i.1 + 1) * a - 1) * y i)) ≤
      ∏ i : Fin m, ((2 * i.1 + 1) * (a * y i - 1)) :=
    Finset.prod_le_prod (fun i _ => hterm i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
  have hpx_pos : 0 < ∏ i : Fin m, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have hfinal : (∏ i : Fin m, ((2 * i.1 + 1) * a - 1)) * (∏ i : Fin m, c.x i) ≤
      ((∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m) * (∏ i : Fin m, c.x i) := by
    calc (∏ i : Fin m, ((2 * i.1 + 1) * a - 1)) * (∏ i : Fin m, c.x i)
        = (∏ i : Fin m, ((2 * i.1 + 1) * a - 1)) * (∏ i : Fin m, y i) := by rw [hy_prod (fun t => t)]
      _ ≤ (∏ i : Fin m, (2 * i.1 + 1)) * (∏ i : Fin m, (a * y i - 1)) := hprod_le
      _ = (∏ i : Fin m, (2 * i.1 + 1)) * (∏ i : Fin m, (a * c.x i - 1)) := by rw [← hy_prod (fun t => a * t - 1)]
      _ = (∏ i : Fin m, (2 * i.1 + 1)) * (2 ^ sSumAny c m * (∏ i : Fin m, c.x i)) := by rw [← hpeq]
      _ = ((∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m) * (∏ i : Fin m, c.x i) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal hpx_pos

private lemma strict_sandwich_loc {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hm : 2 ≤ m) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    (a - 1) ^ m < 2 ^ sSumAny c m ∧ 2 ^ sSumAny c m < (a + 1) ^ m := by
  have hex_ge2 : ∃ i₀ : Fin m, 2 ≤ c.x i₀ := by
    let j0 : Fin m := ⟨0, by omega⟩; let j1 : Fin m := ⟨1, by omega⟩
    have hne : c.x j0 ≠ c.x j1 := fun h => by have := c.hx_inj h; simp [j0, j1] at this
    have h0 := c.hx_pos j0; have h1 := c.hx_pos j1
    by_cases hj0 : c.x j0 = 1
    · exact ⟨j1, by omega⟩
    · exact ⟨j0, by omega⟩
  rcases hex_ge2 with ⟨i₀, hi₀⟩
  rcases hb with rfl | rfl
  · have hpeq := syrOddCycleAny_prod_eq_plus c
    have ha_pow : a ^ m = ∏ _i : Fin m, a := by simp
    have ha1_pow : (a + 1) ^ m = ∏ _i : Fin m, (a + 1) := by simp
    have hlow : a ^ m * (∏ i : Fin m, c.x i) < 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) := by
      rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
      exact nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.le_succ _)
        (fun i _ => Nat.succ_pos _) ⟨i₀, Finset.mem_univ i₀, Nat.lt_succ_self _⟩
    have hup : 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) < (a + 1) ^ m * (∏ i : Fin m, c.x i) := by
      rw [hpeq, ha1_pow, ← Finset.prod_mul_distrib]
      refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => ?_)
        (fun i _ => Nat.mul_pos (by omega) (c.hx_pos i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have := c.hx_pos i; nlinarith
      · nlinarith
    exact ⟨lt_trans (Nat.pow_lt_pow_left (by omega) (by omega)) (Nat.lt_of_mul_lt_mul_right hlow),
           Nat.lt_of_mul_lt_mul_right hup⟩
  · have hpeq := syrOddCycleAny_prod_eq_minus (by omega) c
    have ha_pow : a ^ m = ∏ _i : Fin m, a := by simp
    have ham1_pow : (a - 1) ^ m = ∏ _i : Fin m, (a - 1) := by simp
    have hlow : (a - 1) ^ m * (∏ i : Fin m, c.x i) < 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) := by
      rw [hpeq, ham1_pow, ← Finset.prod_mul_distrib]
      refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => ?_)
        (fun i _ => by have := c.hx_pos i; have hlt1 : 1 < a * c.x i := (by nlinarith); omega)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have hx := c.hx_pos i
        have ha1 : 1 ≤ a := by omega
        have hax : 1 ≤ a * c.x i := by nlinarith
        zify [ha1, hax]; nlinarith
      · have ha1 : 1 ≤ a := by omega
        have hax : 1 ≤ a * c.x i₀ := by nlinarith
        zify [ha1, hax]; nlinarith
    have hup : 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) < a ^ m * (∏ i : Fin m, c.x i) := by
      rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
      refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.sub_le _ _)
        (fun i _ => Nat.mul_pos (by omega) (c.hx_pos i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have hax : 1 ≤ a * c.x i₀ := by nlinarith
      omega
    exact ⟨Nat.lt_of_mul_lt_mul_right hlow,
           lt_trans (Nat.lt_of_mul_lt_mul_right hup) (Nat.pow_lt_pow_left (by omega) (by omega))⟩

private lemma filter_card_add_neg_loc {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp h1
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hsub : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := (le_inv_comm₀ hsub hpos).mp h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hsub]; nlinarith
  exact le_trans h2 h3

private lemma exp_neg_two_mul_le_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp (-2 * z) ≤ 1 - z := by
  have h1 : 1 + 2 * z ≤ Real.exp (2 * z) := by have := Real.add_one_le_exp (2 * z); linarith
  have h2 : (1 : ℝ) ≤ Real.exp (2 * z) * (1 - z) := by
    have hmul : (1 + 2 * z) * (1 - z) ≤ Real.exp (2 * z) * (1 - z) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  rw [show (-2 * z : ℝ) = -(2 * z) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

/-- Odd harmonic sum `H_m^{odd} = ∑_{i < m} 1 / (2i + 1)`. -/
noncomputable def oddHarmonic (m : ℕ) : ℝ :=
  ∑ i : Fin m, (1 : ℝ) / (2 * (i.1 : ℝ) + 1)

/-- Elementary logarithmic bound `H_m^{odd} ≤ 1 + ln(2m)` (`∀ m ≥ 1`, purely from `add_one_le_exp`). -/
theorem oddHarmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    oddHarmonic m ≤ 1 + Real.log (2 * (m : ℝ)) := by
  have htight : ∀ n : ℕ, 1 ≤ n → oddHarmonic n ≤ 1 + Real.log (2 * (n : ℝ) - 1) := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        unfold oddHarmonic
        have h21 : (2 : ℝ) * ((1 : ℕ) : ℝ) - 1 = 1 := by norm_num
        rw [h21, Real.log_one]; simp
      | succ k =>
        have hprev := ih (by omega)
        have hsplit : oddHarmonic (k + 2) = oddHarmonic (k + 1) + 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          unfold oddHarmonic; rw [Fin.sum_univ_castSucc]; rfl
        rw [hsplit]
        have hstep : 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
            Real.log (2 * ((k + 2 : ℕ) : ℝ) - 1) - Real.log (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
          let N : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1
          have hN_pos : 0 < N := by dsimp [N]; positivity
          have hN_ge3 : 3 ≤ N := by dsimp [N]; push_cast; linarith
          have h1 : (N - 1) / N ≤ Real.exp (-(1 / N)) := by
            have := Real.add_one_le_exp (-(1 / N))
            have heq : (N - 1) / N = -(1 / N) + 1 := by field_simp [hN_pos.ne']; ring
            linarith
          have h2 : Real.log ((N - 1) / N) ≤ -(1 / N) := by
            have := Real.log_le_log (div_pos (by linarith) hN_pos) h1
            rwa [Real.log_exp] at this
          rw [Real.log_div (by linarith) hN_pos.ne'] at h2
          have hmono : Real.log (N - 2) ≤ Real.log (N - 1) :=
            Real.log_le_log (by linarith) (by linarith)
          have hN_eq1 : 2 * ((k + 2 : ℕ) : ℝ) - 1 = N := by dsimp [N]; push_cast; ring
          have hN_eq2 : 2 * ((k + 1 : ℕ) : ℝ) - 1 = N - 2 := by dsimp [N]; push_cast; ring
          rw [hN_eq1, hN_eq2]
          dsimp [N] at h2 hmono ⊢
          linarith
        linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : Real.log (2 * (m : ℝ) - 1) ≤ Real.log (2 * (m : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith [htight m hm]

/-- Distinct-element half-integer approximation error `δ_m := (1 + ln(2m)) / m`. -/
noncomputable def deltaM (m : ℕ) : ℝ :=
  (1 + Real.log (2 * (m : ℝ))) / (m : ℝ)

/-- Dyadic octave exponential curve `f_{r,m}(t) := 2^(r - 1) * exp((ln 2 / m) * t) = (1/2) * 2^(r + t/m)`. -/
noncomputable def octaveF (r m : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (r - 1) * Real.exp ((Real.log 2 / (m : ℝ)) * t)

private lemma deltaM_lt_half {m : ℕ} (hm : 16 ≤ m) : deltaM m < 1 / 2 := by
  unfold deltaM
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [div_lt_iff₀ hm_pos]
  have hlog32 : Real.log 32 < 9 / 2 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have h2 : (3 / 2 : ℝ) ^ 9 ≤ Real.exp (9 / 2 : ℝ) := by
      calc (3 / 2 : ℝ) ^ 9 ≤ (Real.exp (1 / 2 : ℝ)) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
        _ = Real.exp (9 * (1 / 2 : ℝ)) := (Real.exp_nat_mul _ 9).symm
        _ = Real.exp (9 / 2 : ℝ) := by ring_nf
    have h3 : (32 : ℝ) < (3 / 2 : ℝ) ^ 9 := by norm_num
    have h4 := Real.log_lt_log (by norm_num) (lt_of_lt_of_le h3 h2)
    rwa [Real.log_exp] at h4
  have hlog_split : Real.log (2 * (m : ℝ)) = Real.log 32 + Real.log ((m : ℝ) / 16) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog_m : Real.log ((m : ℝ) / 16) ≤ (m : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- **Universal `(2m - 1)!!` Distinct-Element Half-Integer Approximation (`∀ r ≥ 4, ∀ m ≥ 2, BOTH ax ± 1`)**:
If odd `a = 2u + 1 ∈ [2^r, 2^(r + 1))` has a primitive `m`-cycle `c : SyrOddCycleAny (2u + 1) s m`
(`s ∈ {1, -1}`), then `t := sSumAny c m - m * r` lies in `[1, m - 1]` and satisfies
**`|octaveF r m t - (u + 1/2)| ≤ deltaM m`**! -/
theorem param_distinct_cycle_near_half_int {r m u : ℕ} {s : ℤ}
    (hr : 4 ≤ r) (hm : 2 ≤ m) (hu_lo : 2 ^ (r - 1) ≤ u) (hu_hi : u < 2 ^ r)
    (hs : s = 1 ∨ s = -1) (c : SyrOddCycleAny (2 * u + 1) s m) :
    let t := sSumAny c m - m * r
    1 ≤ t ∧ t ≤ m - 1 ∧ |octaveF r m (t : ℝ) - ((u : ℝ) + 1 / 2)| ≤ deltaM m := by
  intro t
  let a : ℕ := 2 * u + 1
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ']; simp
  have h2r_ge16 : 16 ≤ 2 ^ r := by
    have h4 : (2 : ℕ) ^ 4 = 16 := by decide
    rw [← h4]; exact Nat.pow_le_pow_right (by decide) hr
  have ha_lo : 2 ^ r + 1 ≤ a := by dsimp [a]; omega
  have ha_hi : a + 1 ≤ 2 ^ (r + 1) := by dsimp [a]; rw [pow_succ']; omega
  have ha17 : 17 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hs_lo, hs_hi⟩ := strict_sandwich_loc (a := a) (by omega) hm hs c
  have hmr_lt : m * r < sSumAny c m := by
    have h1 : 2 ^ (m * r) ≤ (a - 1) ^ m := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by omega) m
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 hs_lo)
  have hS_lt : sSumAny c m < m * (r + 1) := by
    have h2 : (a + 1) ^ m ≤ 2 ^ (m * (r + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha_hi m
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hs_hi h2)
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have htm : t ≤ m - 1 := by
    have : m * (r + 1) = m * r + m := by ring
    dsimp [t]; omega
  refine ⟨ht1, htm, ?_⟩
  -- Key identity: 2 * octaveF r m t = ((2 : ℝ) ^ sSumAny c m) ^ (1 / m)
  have h2f : 2 * octaveF r m (t : ℝ) = ((2 : ℝ) ^ (sSumAny c m : ℕ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    unfold octaveF
    have h2r_r : 2 * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ']
    have hS_eq : (sSumAny c m : ℝ) = (m : ℝ) * (r : ℝ) + (t : ℝ) := by
      have hnat : sSumAny c m = m * r + t := by dsimp [t]; omega
      exact_mod_cast hnat
    have hexp_eq : Real.exp ((Real.log 2 / (m : ℝ)) * (t : ℝ)) = (2 : ℝ) ^ ((t : ℝ) / (m : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [← mul_assoc, h2r_r, hexp_eq, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast (2 : ℝ) (sSumAny c m), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [hS_eq]; field_simp [hm_pos.ne']
  have hH_le : oddHarmonic m ≤ 1 + Real.log (2 * (m : ℝ)) := oddHarmonic_le_one_add_log m (by omega)
  have hH_nn : 0 ≤ oddHarmonic m := Finset.sum_nonneg (fun i _ => by positivity)
  have hH_le_2m : oddHarmonic m ≤ 2 * (m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))
    linarith
  have hsmall : oddHarmonic m / ((m : ℝ) * (a : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have ha_r : (17 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha17
    nlinarith
  have hprod_df_pos : (0 : ℝ) < ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) := by
    have : 0 < ∏ i : Fin m, (2 * i.1 + 1) := Finset.prod_pos (fun i _ => by omega)
    exact_mod_cast this
  have h2f_diff : |2 * octaveF r m (t : ℝ) - (a : ℝ)| ≤ 2 * deltaM m := by
    rcases hs with rfl | rfl
    · -- ax + 1: a < 2 * octaveF r m t ≤ a * exp(H_m / (m * a))
      have hpeq := syrOddCycleAny_prod_eq_plus c
      have ha_pow : a ^ m = ∏ _i : Fin m, a := by simp
      have haS_nat : a ^ m < 2 ^ sSumAny c m := by
        have hlow : a ^ m * (∏ i : Fin m, c.x i) < 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) := by
          rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
          exact nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.le_succ _)
            (fun i _ => Nat.succ_pos _) ⟨⟨0, c.hk⟩, Finset.mem_univ _, Nat.lt_succ_self _⟩
        exact Nat.lt_of_mul_lt_mul_right hlow
      have hgt_a : (a : ℝ) < 2 * octaveF r m (t : ℝ) := by
        rw [h2f]
        have h1 : (a : ℝ) ^ m < (2 : ℝ) ^ sSumAny c m := by exact_mod_cast haS_nat
        have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 / (m : ℝ))
        rwa [← Real.rpow_natCast (a : ℝ) m, ← Real.rpow_mul (by positivity),
             mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h2
      have hdf := double_factorial_plus_loc c
      have hratio : (2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m ≤ Real.exp (oddHarmonic m / (a : ℝ)) := by
        have h1 : ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) * (2 : ℝ) ^ sSumAny c m ≤
            ((∏ i : Fin m, ((2 * i.1 + 1) * a + 1) : ℕ) : ℝ) := by exact_mod_cast hdf
        have hprod_div : (2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m ≤
            ∏ i : Fin m, (1 + 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))) := by
          have hden_pos : (0 : ℝ) < (∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) * (a : ℝ) ^ m := by
            have : (∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) = ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) := by push_cast; rfl
            rw [this]; positivity
          have hrhs_eq : (∏ i : Fin m, (1 + 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) *
              ((∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) * (a : ℝ) ^ m) =
              ((∏ i : Fin m, ((2 * i.1 + 1) * a + 1) : ℕ) : ℝ) := by
            have hap : (a : ℝ) ^ m = ∏ _i : Fin m, (a : ℝ) := by simp
            rw [hap, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            push_cast
            apply Finset.prod_congr rfl; intro i _
            have hpos_i : (2 * (i.1 : ℝ) + 1) * (a : ℝ) ≠ 0 := by positivity
            field_simp [hpos_i]
          rw [div_le_iff₀ (by positivity)]
          have hprod_cast : ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) = ∏ i : Fin m, (2 * (i.1 : ℝ) + 1) := by
            push_cast; rfl
          have h2 : (2 : ℝ) ^ sSumAny c m * (∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) ≤
              (∏ i : Fin m, (1 + 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) *
                ((∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) * (a : ℝ) ^ m) := by
            rw [hrhs_eq, ← hprod_cast]; linarith
          nlinarith [show (0 : ℝ) < ∏ i : Fin m, (2 * (i.1 : ℝ) + 1) by rw [← hprod_cast]; exact hprod_df_pos]
        have hexp_prod : (∏ i : Fin m, (1 + 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) ≤
            Real.exp (oddHarmonic m / (a : ℝ)) := by
          calc (∏ i : Fin m, (1 + 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))))
              ≤ ∏ i : Fin m, Real.exp (1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))) :=
                real_finset_prod_le_prod Finset.univ _ _ (fun i _ => by positivity)
                  (fun i _ => by linarith [Real.add_one_le_exp (1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))])
            _ = Real.exp (∑ i : Fin m, 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))) := (Real.exp_sum _ _).symm
            _ = Real.exp (oddHarmonic m / (a : ℝ)) := by
                congr 1; unfold oddHarmonic; rw [Finset.sum_div]
                apply Finset.sum_congr rfl; intro i _; rw [div_div]
        exact le_trans hprod_div hexp_prod
      have hroot : (2 * octaveF r m (t : ℝ)) / (a : ℝ) ≤ Real.exp (oddHarmonic m / ((m : ℝ) * (a : ℝ))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hratio (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        have hlhs : ((2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) =
            (2 * octaveF r m (t : ℝ)) / (a : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← h2f, ← Real.rpow_natCast (a : ℝ) m,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
        have hrhs : (Real.exp (oddHarmonic m / (a : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) =
            Real.exp (oddHarmonic m / ((m : ℝ) * (a : ℝ))) := by
          rw [← Real.exp_mul]; congr 1; ring
        rwa [hlhs, hrhs] at h1
      have hlin := le_trans hroot (exp_le_one_add_two_mul (by positivity) hsmall)
      have hle_a : 2 * octaveF r m (t : ℝ) - (a : ℝ) ≤ 2 * deltaM m := by
        have h1 := (div_le_iff₀ ha_pos).mp hlin
        have h2 : (1 + 2 * (oddHarmonic m / ((m : ℝ) * (a : ℝ)))) * (a : ℝ) =
            (a : ℝ) + 2 * (oddHarmonic m / (m : ℝ)) := by field_simp [ha_pos.ne']
        have h3 : oddHarmonic m / (m : ℝ) ≤ deltaM m := div_le_div_of_nonneg_right hH_le (le_of_lt hm_pos)
        linarith
      rw [abs_of_pos (by linarith)]; exact hle_a
    · -- ax - 1: a * exp(-2 H_m / (m * a)) ≤ 2 * octaveF r m t < a
      have hpeq := syrOddCycleAny_prod_eq_minus (by omega) c
      have ha_pow : a ^ m = ∏ _i : Fin m, a := by simp
      have hSa_nat : 2 ^ sSumAny c m < a ^ m := by
        have hup : 2 ^ sSumAny c m * (∏ i : Fin m, c.x i) < a ^ m * (∏ i : Fin m, c.x i) := by
          rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
          refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.sub_le _ _)
            (fun i _ => Nat.mul_pos (by omega) (c.hx_pos i)) ⟨⟨0, c.hk⟩, Finset.mem_univ _, ?_⟩
          have hax : 1 ≤ a * c.x ⟨0, c.hk⟩ := Nat.mul_pos (by omega) (c.hx_pos _)
          exact Nat.sub_lt hax (by decide)
        exact Nat.lt_of_mul_lt_mul_right hup
      have hlt_a : 2 * octaveF r m (t : ℝ) < (a : ℝ) := by
        rw [h2f]
        have h1 : (2 : ℝ) ^ sSumAny c m < (a : ℝ) ^ m := by exact_mod_cast hSa_nat
        have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 1 / (m : ℝ))
        rwa [← Real.rpow_natCast (a : ℝ) m, ← Real.rpow_mul (by positivity),
             mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h2
      have hdf := double_factorial_minus_loc (by omega) c
      have hratio : Real.exp (-2 * oddHarmonic m / (a : ℝ)) ≤ (2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m := by
        have h1 : ((∏ i : Fin m, ((2 * i.1 + 1) * a - 1) : ℕ) : ℝ) ≤
            ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) * (2 : ℝ) ^ sSumAny c m := by exact_mod_cast hdf
        have hprod_div : (∏ i : Fin m, (1 - 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) ≤
            (2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m := by
          have hlhs_eq : (∏ i : Fin m, (1 - 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) *
              ((∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) * (a : ℝ) ^ m) =
              ((∏ i : Fin m, ((2 * i.1 + 1) * a - 1) : ℕ) : ℝ) := by
            have hap : (a : ℝ) ^ m = ∏ _i : Fin m, (a : ℝ) := by simp
            rw [hap, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            rw [Nat.cast_prod]
            apply Finset.prod_congr rfl; intro i _
            have hge1 : 1 ≤ (2 * i.1 + 1) * a := Nat.mul_pos (by omega) (by omega)
            rw [Nat.cast_sub hge1]; push_cast
            have hpos_i : (2 * (i.1 : ℝ) + 1) * (a : ℝ) ≠ 0 := by positivity
            field_simp [hpos_i]
          have hprod_cast : ((∏ i : Fin m, (2 * i.1 + 1) : ℕ) : ℝ) = ∏ i : Fin m, (2 * (i.1 : ℝ) + 1) := by
            push_cast; rfl
          rw [le_div_iff₀ (by positivity)]
          have h2 : (∏ i : Fin m, (1 - 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) *
              ((∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) * (a : ℝ) ^ m) ≤
              (2 : ℝ) ^ sSumAny c m * (∏ i : Fin m, (2 * (i.1 : ℝ) + 1)) := by
            rw [hlhs_eq, ← hprod_cast]; linarith
          nlinarith [show (0 : ℝ) < ∏ i : Fin m, (2 * (i.1 : ℝ) + 1) by rw [← hprod_cast]; exact hprod_df_pos]
        have hexp_prod : Real.exp (-2 * oddHarmonic m / (a : ℝ)) ≤
            ∏ i : Fin m, (1 - 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))) := by
          calc Real.exp (-2 * oddHarmonic m / (a : ℝ))
              = Real.exp (∑ i : Fin m, (-2) * (1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) := by
                  congr 1; unfold oddHarmonic; rw [Finset.mul_sum, Finset.sum_div]
                  apply Finset.sum_congr rfl; intro i _
                  have h1 : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
                  field_simp [h1, ha_pos.ne']
            _ = ∏ i : Fin m, Real.exp (-2 * (1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ)))) := Real.exp_sum _ _
            _ ≤ ∏ i : Fin m, (1 - 1 / ((2 * (i.1 : ℝ) + 1) * (a : ℝ))) := by
                  apply real_finset_prod_le_prod Finset.univ _ _ (fun i _ => le_of_lt (Real.exp_pos _))
                  intro i _
                  apply exp_neg_two_mul_le_one_sub (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  have ha_r : (17 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha17
                  have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
                  nlinarith
        exact le_trans hexp_prod hprod_div
      have hroot : Real.exp (-2 * oddHarmonic m / ((m : ℝ) * (a : ℝ))) ≤ (2 * octaveF r m (t : ℝ)) / (a : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hratio (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        have hrhs : ((2 : ℝ) ^ sSumAny c m / (a : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) =
            (2 * octaveF r m (t : ℝ)) / (a : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← h2f, ← Real.rpow_natCast (a : ℝ) m,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
        have hlhs : (Real.exp (-2 * oddHarmonic m / (a : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) =
            Real.exp (-2 * oddHarmonic m / ((m : ℝ) * (a : ℝ))) := by
          rw [← Real.exp_mul]; congr 1; ring
        rwa [hlhs, hrhs] at h1
      have hlin : 1 - 2 * (oddHarmonic m / ((m : ℝ) * (a : ℝ))) ≤ (2 * octaveF r m (t : ℝ)) / (a : ℝ) := by
        have h1 := Real.add_one_le_exp (-2 * oddHarmonic m / ((m : ℝ) * (a : ℝ)))
        have h2 : -2 * oddHarmonic m / ((m : ℝ) * (a : ℝ)) + 1 =
            1 - 2 * (oddHarmonic m / ((m : ℝ) * (a : ℝ))) := by ring
        linarith
      have hle_a : (a : ℝ) - 2 * octaveF r m (t : ℝ) ≤ 2 * deltaM m := by
        have h1 := (le_div_iff₀ ha_pos).mp hlin
        have h2 : (1 - 2 * (oddHarmonic m / ((m : ℝ) * (a : ℝ)))) * (a : ℝ) =
            (a : ℝ) - 2 * (oddHarmonic m / (m : ℝ)) := by field_simp [ha_pos.ne']
        have h3 : oddHarmonic m / (m : ℝ) ≤ deltaM m := div_le_div_of_nonneg_right hH_le (le_of_lt hm_pos)
        linarith
      rw [abs_of_neg (by linarith)]; linarith
  have ha_cast : (a : ℝ) = 2 * ((u : ℝ) + 1 / 2) := by dsimp [a]; push_cast; ring
  rw [ha_cast, show 2 * octaveF r m (t : ℝ) - 2 * ((u : ℝ) + 1 / 2) = 2 * (octaveF r m (t : ℝ) - ((u : ℝ) + 1 / 2)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2f_diff
  linarith

end DistinctHalfIntegerApprox

/-! ## §2. Self-Contained `k = 2` & `k = 3` Divided-Difference Rolle Theorems -/

section DividedDifferences

/-- 1st divided difference `g[x₀, x₁]`. -/
noncomputable def divDiff1 (g : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  (g x₁ - g x₀) / (x₁ - x₀)

/-- 2nd divided difference `g[x₀, x₁, x₂]`. -/
noncomputable def divDiff2 (g : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  (divDiff1 g x₁ x₂ - divDiff1 g x₀ x₁) / (x₂ - x₀)

/-- 3rd divided difference `g[x₀, x₁, x₂, x₃]`. -/
noncomputable def divDiff3 (g : ℝ → ℝ) (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  (divDiff2 g x₁ x₂ x₃ - divDiff2 g x₀ x₁ x₂) / (x₃ - x₀)

private lemma divDiff2_eq_sum (g : ℝ → ℝ) {x₀ x₁ x₂ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) :
    divDiff2 g x₀ x₁ x₂ =
      g x₀ / ((x₁ - x₀) * (x₂ - x₀)) -
      g x₁ / ((x₁ - x₀) * (x₂ - x₁)) +
      g x₂ / ((x₂ - x₀) * (x₂ - x₁)) := by
  unfold divDiff2 divDiff1
  have d01 : x₁ - x₀ ≠ 0 := by linarith
  have d12 : x₂ - x₁ ≠ 0 := by linarith
  have d02 : x₂ - x₀ ≠ 0 := by linarith
  field_simp [d01, d12, d02]; ring

private lemma divDiff3_eq_sum (g : ℝ → ℝ) {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    divDiff3 g x₀ x₁ x₂ x₃ =
      -g x₀ / ((x₁ - x₀) * (x₂ - x₀) * (x₃ - x₀)) +
      g x₁ / ((x₁ - x₀) * (x₂ - x₁) * (x₃ - x₁)) -
      g x₂ / ((x₂ - x₀) * (x₂ - x₁) * (x₃ - x₂)) +
      g x₃ / ((x₃ - x₀) * (x₃ - x₁) * (x₃ - x₂)) := by
  unfold divDiff3 divDiff2 divDiff1
  have d01 : x₁ - x₀ ≠ 0 := by linarith
  have d12 : x₂ - x₁ ≠ 0 := by linarith
  have d23 : x₃ - x₂ ≠ 0 := by linarith
  have d02 : x₂ - x₀ ≠ 0 := by linarith
  have d13 : x₃ - x₁ ≠ 0 := by linarith
  have d03 : x₃ - x₀ ≠ 0 := by linarith
  field_simp [d01, d12, d23, d02, d13, d03]; ring

private lemma exists_divDiff2_eq_deriv2 {g g' g'' : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t) :
    ∃ ξ ∈ Set.Ioo x₀ x₂, divDiff2 g x₀ x₁ x₂ = g'' ξ / 2 := by
  let A := divDiff1 g x₀ x₁
  let B := divDiff2 g x₀ x₁ x₂
  let h : ℝ → ℝ := fun t => g t - g x₀ - A * (t - x₀) - B * (t - x₀) * (t - x₁)
  let h' : ℝ → ℝ := fun t => g' t - A - B * ((t - x₁) + (t - x₀))
  let h'' : ℝ → ℝ := fun t => g'' t - 2 * B
  have hh' : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have hlin1 : HasDerivAt (fun t : ℝ => t - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
    have hlin2 : HasDerivAt (fun t : ℝ => t - x₁) 1 t := (hasDerivAt_id t).sub_const x₁
    have hq : HasDerivAt (fun t : ℝ => B * (t - x₀) * (t - x₁)) (B * ((t - x₁) + (t - x₀))) t :=
      ((hlin1.const_mul B).mul hlin2).congr_deriv (by ring)
    have ha : HasDerivAt (fun t : ℝ => A * (t - x₀)) A t := by
      simpa using hlin1.const_mul A
    exact (((hg' t).sub_const (g x₀)).sub ha).sub hq
  have hh'' : ∀ t, HasDerivAt h' (h'' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => B * ((t - x₁) + (t - x₀))) (2 * B) t :=
      ((((hasDerivAt_id t).sub_const x₁).add ((hasDerivAt_id t).sub_const x₀)).const_mul B).congr_deriv (by ring)
    exact ((hg'' t).sub_const A).sub h1
  have hh0 : h x₀ = 0 := by dsimp [h]; ring
  have hh1 : h x₁ = 0 := by
    dsimp [h, A, divDiff1]
    have d01 : x₁ - x₀ ≠ 0 := by linarith
    field_simp [d01]; ring
  have hh2 : h x₂ = 0 := by
    dsimp [h, A, B, divDiff2, divDiff1]
    have d01 : x₁ - x₀ ≠ 0 := by linarith
    have d12 : x₂ - x₁ ≠ 0 := by linarith
    have d02 : x₂ - x₀ ≠ 0 := by linarith
    field_simp [d01, d12, d02]; ring
  have hcont : Continuous h := continuous_iff_continuousAt.mpr (fun t => (hh' t).continuousAt)
  have hcont' : Continuous h' := continuous_iff_continuousAt.mpr (fun t => (hh'' t).continuousAt)
  obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_hasDerivAt_eq_zero h01 hcont.continuousOn (hh0.trans hh1.symm) (fun t _ => hh' t)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_zero h12 hcont.continuousOn (hh1.trans hh2.symm) (fun t _ => hh' t)
  have hc12 : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_zero hc12 hcont'.continuousOn (hc₁.trans hc₂.symm) (fun t _ => hh'' t)
  refine ⟨ξ, ⟨lt_trans hc₁_mem.1 hξ_mem.1, lt_trans hξ_mem.2 hc₂_mem.2⟩, ?_⟩
  dsimp [h'', B] at hξ; linarith

private lemma exists_divDiff3_eq_deriv3 {g g' g'' g''' : ℝ → ℝ} {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t)
    (hg''' : ∀ t, HasDerivAt g'' (g''' t) t) :
    ∃ ξ ∈ Set.Ioo x₀ x₃, divDiff3 g x₀ x₁ x₂ x₃ = g''' ξ / 6 := by
  let A := divDiff1 g x₀ x₁
  let B := divDiff2 g x₀ x₁ x₂
  let C := divDiff3 g x₀ x₁ x₂ x₃
  let h : ℝ → ℝ := fun t =>
    g t - g x₀ - A * (t - x₀) - B * (t - x₀) * (t - x₁) - C * (t - x₀) * (t - x₁) * (t - x₂)
  let h' : ℝ → ℝ := fun t =>
    g' t - A - B * ((t - x₁) + (t - x₀)) -
    C * ((t - x₁) * (t - x₂) + (t - x₀) * (t - x₂) + (t - x₀) * (t - x₁))
  let h'' : ℝ → ℝ := fun t =>
    g'' t - 2 * B - 2 * C * ((t - x₀) + (t - x₁) + (t - x₂))
  let h''' : ℝ → ℝ := fun t => g''' t - 6 * C
  have hh' : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have l0 : HasDerivAt (fun t : ℝ => t - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
    have l1 : HasDerivAt (fun t : ℝ => t - x₁) 1 t := (hasDerivAt_id t).sub_const x₁
    have l2 : HasDerivAt (fun t : ℝ => t - x₂) 1 t := (hasDerivAt_id t).sub_const x₂
    have ha : HasDerivAt (fun t : ℝ => A * (t - x₀)) A t := by simpa using l0.const_mul A
    have hb : HasDerivAt (fun t : ℝ => B * (t - x₀) * (t - x₁)) (B * ((t - x₁) + (t - x₀))) t :=
      ((l0.const_mul B).mul l1).congr_deriv (by ring)
    have hc : HasDerivAt (fun t : ℝ => C * (t - x₀) * (t - x₁) * (t - x₂))
        (C * ((t - x₁) * (t - x₂) + (t - x₀) * (t - x₂) + (t - x₀) * (t - x₁))) t :=
      (((l0.const_mul C).mul l1).mul l2).congr_deriv (by simp only [Pi.mul_apply]; ring)
    exact ((((hg' t).sub_const (g x₀)).sub ha).sub hb).sub hc
  have hh'' : ∀ t, HasDerivAt h' (h'' t) t := by
    intro t
    have l0 : HasDerivAt (fun t : ℝ => t - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
    have l1 : HasDerivAt (fun t : ℝ => t - x₁) 1 t := (hasDerivAt_id t).sub_const x₁
    have l2 : HasDerivAt (fun t : ℝ => t - x₂) 1 t := (hasDerivAt_id t).sub_const x₂
    have hb : HasDerivAt (fun t : ℝ => B * ((t - x₁) + (t - x₀))) (2 * B) t :=
      ((l1.add l0).const_mul B).congr_deriv (by ring)
    have hc : HasDerivAt (fun t : ℝ => C * ((t - x₁) * (t - x₂) + (t - x₀) * (t - x₂) + (t - x₀) * (t - x₁)))
        (2 * C * ((t - x₀) + (t - x₁) + (t - x₂))) t :=
      ((((l1.mul l2).add (l0.mul l2)).add (l0.mul l1)).const_mul C).congr_deriv (by ring)
    exact (((hg'' t).sub_const A).sub hb).sub hc
  have hh''' : ∀ t, HasDerivAt h'' (h''' t) t := by
    intro t
    have l0 : HasDerivAt (fun t : ℝ => t - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
    have l1 : HasDerivAt (fun t : ℝ => t - x₁) 1 t := (hasDerivAt_id t).sub_const x₁
    have l2 : HasDerivAt (fun t : ℝ => t - x₂) 1 t := (hasDerivAt_id t).sub_const x₂
    have hc : HasDerivAt (fun t : ℝ => 2 * C * ((t - x₀) + (t - x₁) + (t - x₂))) (6 * C) t :=
      (((l0.add l1).add l2).const_mul (2 * C)).congr_deriv (by ring)
    exact ((hg''' t).sub_const (2 * B)).sub hc
  have hh0 : h x₀ = 0 := by dsimp [h]; ring
  have hh1 : h x₁ = 0 := by
    dsimp [h, A, divDiff1]
    have d01 : x₁ - x₀ ≠ 0 := by linarith
    field_simp [d01]; ring
  have hh2 : h x₂ = 0 := by
    dsimp [h, A, B, divDiff2, divDiff1]
    have d01 : x₁ - x₀ ≠ 0 := by linarith
    have d12 : x₂ - x₁ ≠ 0 := by linarith
    have d02 : x₂ - x₀ ≠ 0 := by linarith
    field_simp [d01, d12, d02]; ring
  have hh3 : h x₃ = 0 := by
    dsimp [h, A, B, C, divDiff3, divDiff2, divDiff1]
    have d01 : x₁ - x₀ ≠ 0 := by linarith
    have d12 : x₂ - x₁ ≠ 0 := by linarith
    have d23 : x₃ - x₂ ≠ 0 := by linarith
    have d02 : x₂ - x₀ ≠ 0 := by linarith
    have d13 : x₃ - x₁ ≠ 0 := by linarith
    have d03 : x₃ - x₀ ≠ 0 := by linarith
    field_simp [d01, d12, d23, d02, d13, d03]; ring
  have hcont : Continuous h := continuous_iff_continuousAt.mpr (fun t => (hh' t).continuousAt)
  have hcont' : Continuous h' := continuous_iff_continuousAt.mpr (fun t => (hh'' t).continuousAt)
  have hcont'' : Continuous h'' := continuous_iff_continuousAt.mpr (fun t => (hh''' t).continuousAt)
  obtain ⟨c₁, hc₁_m, hc₁⟩ := exists_hasDerivAt_eq_zero h01 hcont.continuousOn (hh0.trans hh1.symm) (fun t _ => hh' t)
  obtain ⟨c₂, hc₂_m, hc₂⟩ := exists_hasDerivAt_eq_zero h12 hcont.continuousOn (hh1.trans hh2.symm) (fun t _ => hh' t)
  obtain ⟨c₃, hc₃_m, hc₃⟩ := exists_hasDerivAt_eq_zero h23 hcont.continuousOn (hh2.trans hh3.symm) (fun t _ => hh' t)
  obtain ⟨e₁, he₁_m, he₁⟩ := exists_hasDerivAt_eq_zero (lt_trans hc₁_m.2 hc₂_m.1) hcont'.continuousOn (hc₁.trans hc₂.symm) (fun t _ => hh'' t)
  obtain ⟨e₂, he₂_m, he₂⟩ := exists_hasDerivAt_eq_zero (lt_trans hc₂_m.2 hc₃_m.1) hcont'.continuousOn (hc₂.trans hc₃.symm) (fun t _ => hh'' t)
  obtain ⟨ξ, hξ_m, hξ⟩ := exists_hasDerivAt_eq_zero (lt_trans he₁_m.2 he₂_m.1) hcont''.continuousOn (he₁.trans he₂.symm) (fun t _ => hh''' t)
  refine ⟨ξ, ⟨lt_trans hc₁_m.1 (lt_trans he₁_m.1 hξ_m.1), lt_trans hξ_m.2 (lt_trans he₂_m.2 hc₃_m.2)⟩, ?_⟩
  dsimp [h''', C] at hξ; linarith

/-- 2nd-order curvature scale `λ₂(r, m) := (ln 2)^2 * 2^r / (4 m^2)`. -/
noncomputable def lam2 (r m : ℕ) : ℝ :=
  (Real.log 2) ^ 2 * (2 : ℝ) ^ r / (4 * (m : ℝ) ^ 2)

/-- 3rd-order curvature scale `λ₃(r, m) := (ln 2)^3 * 2^r / (12 m^3)`. -/
noncomputable def lam3 (r m : ℕ) : ℝ :=
  (Real.log 2) ^ 3 * (2 : ℝ) ^ r / (12 * (m : ℝ) ^ 3)

private lemma octaveF_bounds {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {ξ : ℝ} (h0 : 0 ≤ ξ) (hm_le : ξ ≤ (m : ℝ)) :
    (2 : ℝ) ^ r / 2 ≤ octaveF r m ξ ∧ octaveF r m ξ ≤ (2 : ℝ) ^ r := by
  unfold octaveF
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2r_eq : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ']; ring
  rw [h2r_eq]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg0 : 0 ≤ (Real.log 2 / (m : ℝ)) * ξ := by positivity
  have harg1 : (Real.log 2 / (m : ℝ)) * ξ ≤ Real.log 2 := by
    have : (Real.log 2 / (m : ℝ)) * ξ ≤ (Real.log 2 / (m : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
  have he1 : (1 : ℝ) ≤ Real.exp ((Real.log 2 / (m : ℝ)) * ξ) := Real.one_le_exp harg0
  have he2 : Real.exp ((Real.log 2 / (m : ℝ)) * ξ) ≤ 2 := by
    calc Real.exp ((Real.log 2 / (m : ℝ)) * ξ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr harg1
      _ = 2 := Real.exp_log (by norm_num)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  constructor <;> nlinarith

private lemma octaveF_hasDerivAt (r m : ℕ) (t : ℝ) :
    HasDerivAt (octaveF r m) ((Real.log 2 / (m : ℝ)) * octaveF r m t) t := by
  unfold octaveF
  have h1 : HasDerivAt (fun s : ℝ => (Real.log 2 / (m : ℝ)) * s) (Real.log 2 / (m : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.log 2 / (m : ℝ))
  exact ((h1.exp).const_mul ((2 : ℝ) ^ (r - 1))).congr_deriv (by ring)

private lemma divDiff2_octaveF_bounds {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x₀ x₁ x₂ : ℝ} (h0 : 0 ≤ x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h2m : x₂ ≤ (m : ℝ)) :
    lam2 r m ≤ divDiff2 (octaveF r m) x₀ x₁ x₂ ∧ divDiff2 (octaveF r m) x₀ x₁ x₂ ≤ 2 * lam2 r m := by
  let c := Real.log 2 / (m : ℝ)
  have hg' : ∀ t, HasDerivAt (octaveF r m) (c * octaveF r m t) t := octaveF_hasDerivAt r m
  have hg'' : ∀ t, HasDerivAt (fun s => c * octaveF r m s) (c * (c * octaveF r m t)) t :=
    fun t => (octaveF_hasDerivAt r m t).const_mul c
  obtain ⟨ξ, hξ, heq⟩ := exists_divDiff2_eq_deriv2 h01 h12 hg' hg''
  obtain ⟨hf_lo, hf_hi⟩ := octaveF_bounds hr hm (le_of_lt (lt_of_le_of_lt h0 hξ.1)) (le_of_lt (lt_of_lt_of_le hξ.2 h2m))
  have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
  have hlam : lam2 r m = c ^ 2 * ((2 : ℝ) ^ r / 2) / 2 := by
    unfold lam2; dsimp [c]; ring
  rw [heq, hlam, show c * (c * octaveF r m ξ) = c ^ 2 * octaveF r m ξ by ring]
  constructor <;> nlinarith

private lemma divDiff3_octaveF_bounds {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x₀ x₁ x₂ x₃ : ℝ} (h0 : 0 ≤ x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h3m : x₃ ≤ (m : ℝ)) :
    lam3 r m ≤ divDiff3 (octaveF r m) x₀ x₁ x₂ x₃ ∧ divDiff3 (octaveF r m) x₀ x₁ x₂ x₃ ≤ 2 * lam3 r m := by
  let c := Real.log 2 / (m : ℝ)
  have hg' : ∀ t, HasDerivAt (octaveF r m) (c * octaveF r m t) t := octaveF_hasDerivAt r m
  have hg'' : ∀ t, HasDerivAt (fun s => c * octaveF r m s) (c * (c * octaveF r m t)) t :=
    fun t => (octaveF_hasDerivAt r m t).const_mul c
  have hg''' : ∀ t, HasDerivAt (fun s => c * (c * octaveF r m s)) (c * (c * (c * octaveF r m t))) t :=
    fun t => ((octaveF_hasDerivAt r m t).const_mul c).const_mul c
  obtain ⟨ξ, hξ, heq⟩ := exists_divDiff3_eq_deriv3 h01 h12 h23 hg' hg'' hg'''
  obtain ⟨hf_lo, hf_hi⟩ := octaveF_bounds hr hm (le_of_lt (lt_of_le_of_lt h0 hξ.1)) (le_of_lt (lt_of_lt_of_le hξ.2 h3m))
  have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg (div_nonneg (le_of_lt (Real.log_pos (by norm_num))) (Nat.cast_nonneg m)) 3
  have hlam : lam3 r m = c ^ 3 * ((2 : ℝ) ^ r / 2) / 6 := by
    unfold lam3; dsimp [c]; ring
  rw [heq, hlam, show c * (c * (c * octaveF r m ξ)) = c ^ 3 * octaveF r m ξ by ring]
  constructor <;> nlinarith

end DividedDifferences

/-! ## §3. `k = 2`-Stride-Boosted `k = 3` Divided-Difference Counting Theorem (`7/13 → 5/9`!) -/

section StrideBoostedFiveNinthsCount

/-- Predicate: integer exponent `t ∈ [1, m - 1]` places `octaveF r m t` within `deltaM m` of a half-integer. -/
def nearHalfInt (r m t : ℕ) : Prop :=
  ∃ y : ℤ, |octaveF r m (t : ℝ) - ((y : ℝ) + 1 / 2)| ≤ deltaM m

/-- **`k = 2` Consecutive-Triple Gap Lemma**:
Whenever `2 * deltaM m < lam2 r m`, EVERY triple of distinct integers `x₀ < x₁ < x₂` in `[0, m]`
satisfying `nearHalfInt r m x_i` MUST obey **`4 / (3 * lam2 r m) < (x₂ - x₀ : ℝ) ^ 3`**! -/
theorem param_k2_triple_gap_gt {r m x₀ x₁ x₂ : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h2m : x₂ ≤ m)
    (hδ : 2 * deltaM m < lam2 r m)
    (h_0 : nearHalfInt r m x₀) (h_1 : nearHalfInt r m x₁) (h_2 : nearHalfInt r m x₂) :
    4 / (3 * lam2 r m) < ((x₂ - x₀ : ℕ) : ℝ) ^ 3 := by
  rcases h_0 with ⟨y₀, hy₀⟩; rcases h_1 with ⟨y₁, hy₁⟩; rcases h_2 with ⟨y₂, hy₂⟩
  have h01r : (x₀ : ℝ) < (x₁ : ℝ) := by exact_mod_cast h01
  have h12r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast h12
  have h2mr : (x₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
  obtain ⟨hf_lo, hf_hi⟩ := divDiff2_octaveF_bounds hr hm (Nat.cast_nonneg x₀) h01r h12r h2mr
  let d₁ : ℕ := x₁ - x₀
  let d₂ : ℕ := x₂ - x₁
  let W : ℕ := x₂ - x₀
  have hd₁ : 1 ≤ d₁ := by dsimp [d₁]; omega
  have hd₂ : 1 ≤ d₂ := by dsimp [d₂]; omega
  have hW_eq : W = d₁ + d₂ := by dsimp [W, d₁, d₂]; omega
  have hd₁r : (x₁ : ℝ) - (x₀ : ℝ) = (d₁ : ℝ) := by dsimp [d₁]; rw [Nat.cast_sub (le_of_lt h01)]
  have hd₂r : (x₂ : ℝ) - (x₁ : ℝ) = (d₂ : ℝ) := by dsimp [d₂]; rw [Nat.cast_sub (le_of_lt h12)]
  have hWr : (x₂ : ℝ) - (x₀ : ℝ) = (W : ℝ) := by dsimp [W]; rw [Nat.cast_sub (le_of_lt (lt_trans h01 h12))]
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (show 0 < d₂ by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  let e₀ : ℝ := octaveF r m x₀ - ((y₀ : ℝ) + 1 / 2)
  let e₁ : ℝ := octaveF r m x₁ - ((y₁ : ℝ) + 1 / 2)
  let e₂ : ℝ := octaveF r m x₂ - ((y₂ : ℝ) + 1 / 2)
  change |e₀| ≤ deltaM m at hy₀
  change |e₁| ≤ deltaM m at hy₁
  change |e₂| ≤ deltaM m at hy₂
  let D : ℤ := (d₂ : ℤ) * y₀ - (W : ℤ) * y₁ + (d₁ : ℤ) * y₂
  let P : ℝ := (d₁ : ℝ) * (d₂ : ℝ) * (W : ℝ)
  have hP_pos : 0 < P := mul_pos (mul_pos hd₁_pos hd₂_pos) hW_pos
  have hdecomp : divDiff2 (octaveF r m) x₀ x₁ x₂ =
      (D : ℝ) / P + (e₀ / ((d₁ : ℝ) * (W : ℝ)) - e₁ / ((d₁ : ℝ) * (d₂ : ℝ)) + e₂ / ((d₂ : ℝ) * (W : ℝ))) := by
    rw [divDiff2_eq_sum (octaveF r m) h01r h12r, hd₁r, hd₂r, hWr]
    have h0 : octaveF r m x₀ = (y₀ : ℝ) + 1 / 2 + e₀ := by dsimp [e₀]; ring
    have h1 : octaveF r m x₁ = (y₁ : ℝ) + 1 / 2 + e₁ := by dsimp [e₁]; ring
    have h2 : octaveF r m x₂ = (y₂ : ℝ) + 1 / 2 + e₂ := by dsimp [e₂]; ring
    rw [h0, h1, h2]
    have hW_r : (W : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hW_eq
    dsimp [D, P]; push_cast; rw [hW_r]
    field_simp [hd₁_pos.ne', hd₂_pos.ne', (by linarith : (d₁ : ℝ) + (d₂ : ℝ) ≠ 0)]
    ring
  have hδ_nn : 0 ≤ deltaM m := le_trans (abs_nonneg _) hy₀
  have herr : |e₀ / ((d₁ : ℝ) * (W : ℝ)) - e₁ / ((d₁ : ℝ) * (d₂ : ℝ)) + e₂ / ((d₂ : ℝ) * (W : ℝ))| ≤ 2 * deltaM m := by
    have hd1W_pos : (0 : ℝ) < (d₁ : ℝ) * (W : ℝ) := mul_pos hd₁_pos hW_pos
    have hd12_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := mul_pos hd₁_pos hd₂_pos
    have hd2W_pos : (0 : ℝ) < (d₂ : ℝ) * (W : ℝ) := mul_pos hd₂_pos hW_pos
    have ht1 : |e₀ / ((d₁ : ℝ) * (W : ℝ))| ≤ deltaM m / 2 := by
      rw [abs_div, abs_of_pos hd1W_pos]
      have hden : (2 : ℝ) ≤ (d₁ : ℝ) * (W : ℝ) := by
        have h1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
        have h2 : (2 : ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right hy₀ hd1W_pos.le)
        (div_le_div_of_nonneg_left hδ_nn (by norm_num) hden)
    have ht2 : |e₁ / ((d₁ : ℝ) * (d₂ : ℝ))| ≤ deltaM m := by
      rw [abs_div, abs_of_pos hd12_pos]
      have hden : (1 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) := by
        have h1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
        have h2 : (1 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right hy₁ hd12_pos.le)
        (by rw [div_le_iff₀ hd12_pos]; nlinarith)
    have ht3 : |e₂ / ((d₂ : ℝ) * (W : ℝ))| ≤ deltaM m / 2 := by
      rw [abs_div, abs_of_pos hd2W_pos]
      have hden : (2 : ℝ) ≤ (d₂ : ℝ) * (W : ℝ) := by
        have h1 : (1 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
        have h2 : (2 : ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right hy₂ hd2W_pos.le)
        (div_le_div_of_nonneg_left hδ_nn (by norm_num) hden)
    have htri := abs_add_le (e₀ / ((d₁ : ℝ) * (W : ℝ)) - e₁ / ((d₁ : ℝ) * (d₂ : ℝ))) (e₂ / ((d₂ : ℝ) * (W : ℝ)))
    have htri2 := abs_sub (e₀ / ((d₁ : ℝ) * (W : ℝ))) (e₁ / ((d₁ : ℝ) * (d₂ : ℝ)))
    linarith
  have hD_ne : D ≠ 0 := by
    intro hD0; rw [hD0] at hdecomp; simp only [Int.cast_zero, zero_div, zero_add] at hdecomp
    rw [hdecomp] at hf_lo
    have := le_trans hf_lo (le_trans (le_abs_self _) herr)
    linarith
  have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    have : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
    exact_mod_cast this
  have hlam_pos : 0 < lam2 r m := by unfold lam2; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hD_div_le : |(D : ℝ)| / P < 3 * lam2 r m := by
    rw [← abs_of_pos hP_pos, ← abs_div]
    have hsub : (D : ℝ) / P = divDiff2 (octaveF r m) x₀ x₁ x₂ -
        (e₀ / ((d₁ : ℝ) * (W : ℝ)) - e₁ / ((d₁ : ℝ) * (d₂ : ℝ)) + e₂ / ((d₂ : ℝ) * (W : ℝ))) := by linarith
    rw [hsub]
    have h1 := abs_sub (divDiff2 (octaveF r m) x₀ x₁ x₂)
        (e₀ / ((d₁ : ℝ) * (W : ℝ)) - e₁ / ((d₁ : ℝ) * (d₂ : ℝ)) + e₂ / ((d₂ : ℝ) * (W : ℝ)))
    rw [abs_of_pos (lt_of_lt_of_le hlam_pos hf_lo)] at h1
    linarith
  have hP_le : 4 * P ≤ (W : ℝ) ^ 3 := by
    have hW_r : (W : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hW_eq
    dsimp [P]; rw [hW_r]
    have hid : ((d₁ : ℝ) + (d₂ : ℝ)) ^ 3 - 4 * ((d₁ : ℝ) * (d₂ : ℝ) * ((d₁ : ℝ) + (d₂ : ℝ))) =
        ((d₁ : ℝ) + (d₂ : ℝ)) * ((d₁ : ℝ) - (d₂ : ℝ)) ^ 2 := by ring
    have hnn : 0 ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * ((d₁ : ℝ) - (d₂ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  rw [div_lt_iff₀ (by linarith : 0 < 3 * lam2 r m)]
  have h1 : 1 / P < 3 * lam2 r m := lt_of_le_of_lt (div_le_div_of_nonneg_right hD_ge1 (le_of_lt hP_pos)) hD_div_le
  have h2 : 1 < 3 * lam2 r m * P := (div_lt_iff₀ hP_pos).mp h1
  have h3 : 4 < 3 * lam2 r m * (4 * P) := by linarith
  have h4 : 3 * lam2 r m * (4 * P) ≤ 3 * lam2 r m * (W : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left hP_le (by linarith)
  linarith

/-- **`k = 3` (`4×4` Determinant) Strided-Quadruple Exclusion Lemma (`[IO3A]`)**:
If four integers `x₀ < x₁ < x₂ < x₃` in `[0, m]` satisfy `nearHalfInt r m x_i` with gaps `d_i ≥ d > 0`,
`(4 / 3) * deltaM m / d^3 < lam3 r m`, AND `(x₃ - x₀)^6 ≤ 9 / lam3 r m`, then **CONTRADICTION (`False`)**! -/
theorem param_k3_quadruple_empty {r m x₀ x₁ x₂ x₃ : ℕ} {d : ℝ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h3m : x₃ ≤ m)
    (hd_pos : 0 < d)
    (hd1 : d ≤ ((x₁ - x₀ : ℕ) : ℝ)) (hd2 : d ≤ ((x₂ - x₁ : ℕ) : ℝ)) (hd3 : d ≤ ((x₃ - x₂ : ℕ) : ℝ))
    (herr_lt : (4 / 3 : ℝ) * deltaM m / d ^ 3 < lam3 r m)
    (hspan_le : ((x₃ - x₀ : ℕ) : ℝ) ^ 6 ≤ 9 / lam3 r m)
    (h_0 : nearHalfInt r m x₀) (h_1 : nearHalfInt r m x₁)
    (h_2 : nearHalfInt r m x₂) (h_3 : nearHalfInt r m x₃) : False := by
  rcases h_0 with ⟨y₀, hy₀⟩; rcases h_1 with ⟨y₁, hy₁⟩
  rcases h_2 with ⟨y₂, hy₂⟩; rcases h_3 with ⟨y₃, hy₃⟩
  have h01r : (x₀ : ℝ) < (x₁ : ℝ) := by exact_mod_cast h01
  have h12r : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast h12
  have h23r : (x₂ : ℝ) < (x₃ : ℝ) := by exact_mod_cast h23
  have h3mr : (x₃ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3m
  obtain ⟨hf_lo, hf_hi⟩ := divDiff3_octaveF_bounds hr hm (Nat.cast_nonneg x₀) h01r h12r h23r h3mr
  let d₁ : ℕ := x₁ - x₀; let d₂ : ℕ := x₂ - x₁; let d₃ : ℕ := x₃ - x₂
  let d12 : ℕ := x₂ - x₀; let d23 : ℕ := x₃ - x₁; let W : ℕ := x₃ - x₀
  have hd12_eq : d12 = d₁ + d₂ := by dsimp [d12, d₁, d₂]; omega
  have hd23_eq : d23 = d₂ + d₃ := by dsimp [d23, d₂, d₃]; omega
  have hW_eq : W = d₁ + d₂ + d₃ := by dsimp [W, d₁, d₂, d₃]; omega
  have hd₁r : (x₁ : ℝ) - (x₀ : ℝ) = (d₁ : ℝ) := by dsimp [d₁]; rw [Nat.cast_sub (le_of_lt h01)]
  have hd₂r : (x₂ : ℝ) - (x₁ : ℝ) = (d₂ : ℝ) := by dsimp [d₂]; rw [Nat.cast_sub (le_of_lt h12)]
  have hd₃r : (x₃ : ℝ) - (x₂ : ℝ) = (d₃ : ℝ) := by dsimp [d₃]; rw [Nat.cast_sub (le_of_lt h23)]
  have hd12r : (x₂ : ℝ) - (x₀ : ℝ) = (d12 : ℝ) := by dsimp [d12]; rw [Nat.cast_sub (le_of_lt (lt_trans h01 h12))]
  have hd23r : (x₃ : ℝ) - (x₁ : ℝ) = (d23 : ℝ) := by dsimp [d23]; rw [Nat.cast_sub (le_of_lt (lt_trans h12 h23))]
  have hWr : (x₃ : ℝ) - (x₀ : ℝ) = (W : ℝ) := by dsimp [W]; rw [Nat.cast_sub (le_of_lt (lt_trans (lt_trans h01 h12) h23))]
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := lt_of_lt_of_le hd_pos hd1
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := lt_of_lt_of_le hd_pos hd2
  have hd₃_pos : (0 : ℝ) < (d₃ : ℝ) := lt_of_lt_of_le hd_pos hd3
  have hd12_r_eq : (d12 : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd12_eq
  have hd23_r_eq : (d23 : ℝ) = (d₂ : ℝ) + (d₃ : ℝ) := by exact_mod_cast hd23_eq
  have hW_r_eq : (W : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) + (d₃ : ℝ) := by exact_mod_cast hW_eq
  have hd12_pos : (0 : ℝ) < (d12 : ℝ) := by linarith
  have hd23_pos : (0 : ℝ) < (d23 : ℝ) := by linarith
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith
  let e₀ : ℝ := octaveF r m x₀ - ((y₀ : ℝ) + 1 / 2)
  let e₁ : ℝ := octaveF r m x₁ - ((y₁ : ℝ) + 1 / 2)
  let e₂ : ℝ := octaveF r m x₂ - ((y₂ : ℝ) + 1 / 2)
  let e₃ : ℝ := octaveF r m x₃ - ((y₃ : ℝ) + 1 / 2)
  change |e₀| ≤ deltaM m at hy₀
  change |e₁| ≤ deltaM m at hy₁
  change |e₂| ≤ deltaM m at hy₂
  change |e₃| ≤ deltaM m at hy₃
  let D : ℤ :=
    -(d₂ : ℤ) * (d₃ : ℤ) * (d23 : ℤ) * y₀ +
     (d₃ : ℤ) * (d12 : ℤ) * (W : ℤ) * y₁ -
     (d₁ : ℤ) * (d23 : ℤ) * (W : ℤ) * y₂ +
     (d₁ : ℤ) * (d₂ : ℤ) * (d12 : ℤ) * y₃
  let P : ℝ := (d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) * (d12 : ℝ) * (d23 : ℝ) * (W : ℝ)
  have hP_pos : 0 < P :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hd₁_pos hd₂_pos) hd₃_pos) hd12_pos) hd23_pos) hW_pos
  let E : ℝ :=
    -e₀ / ((d₁ : ℝ) * (d12 : ℝ) * (W : ℝ)) +
     e₁ / ((d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ)) -
     e₂ / ((d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) +
     e₃ / ((W : ℝ) * (d23 : ℝ) * (d₃ : ℝ))
  have hdecomp : divDiff3 (octaveF r m) x₀ x₁ x₂ x₃ = (D : ℝ) / P + E := by
    rw [divDiff3_eq_sum (octaveF r m) h01r h12r h23r, hd₁r, hd₂r, hd₃r, hd12r, hd23r, hWr]
    have h0 : octaveF r m x₀ = (y₀ : ℝ) + 1 / 2 + e₀ := by dsimp [e₀]; ring
    have h1 : octaveF r m x₁ = (y₁ : ℝ) + 1 / 2 + e₁ := by dsimp [e₁]; ring
    have h2 : octaveF r m x₂ = (y₂ : ℝ) + 1 / 2 + e₂ := by dsimp [e₂]; ring
    have h3 : octaveF r m x₃ = (y₃ : ℝ) + 1 / 2 + e₃ := by dsimp [e₃]; ring
    rw [h0, h1, h2, h3]
    dsimp [D, P, E]; push_cast
    rw [hd12_r_eq, hd23_r_eq, hW_r_eq]
    field_simp [hd₁_pos.ne', hd₂_pos.ne', hd₃_pos.ne',
      (by linarith : (d₁ : ℝ) + (d₂ : ℝ) ≠ 0),
      (by linarith : (d₂ : ℝ) + (d₃ : ℝ) ≠ 0),
      (by linarith : (d₁ : ℝ) + (d₂ : ℝ) + (d₃ : ℝ) ≠ 0)]
    ring
  have hδ_nn : 0 ≤ deltaM m := le_trans (abs_nonneg _) hy₀
  have h12_ge : 2 * d ≤ (d12 : ℝ) := by linarith
  have h23_ge : 2 * d ≤ (d23 : ℝ) := by linarith
  have hW_ge : 3 * d ≤ (W : ℝ) := by linarith
  have hE_le : |E| ≤ (4 / 3 : ℝ) * deltaM m / d ^ 3 := by
    have hd0_pos : (0 : ℝ) < (d₁ : ℝ) * (d12 : ℝ) * (W : ℝ) := mul_pos (mul_pos hd₁_pos hd12_pos) hW_pos
    have hd1p_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ) := mul_pos (mul_pos hd₁_pos hd₂_pos) hd23_pos
    have hd2p_pos : (0 : ℝ) < (d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) := mul_pos (mul_pos hd12_pos hd₂_pos) hd₃_pos
    have hd3p_pos : (0 : ℝ) < (W : ℝ) * (d23 : ℝ) * (d₃ : ℝ) := mul_pos (mul_pos hW_pos hd23_pos) hd₃_pos
    have hd0_le : 6 * d ^ 3 ≤ (d₁ : ℝ) * (d12 : ℝ) * (W : ℝ) := by
      calc 6 * d ^ 3 = d * (2 * d) * (3 * d) := by ring
        _ ≤ (d₁ : ℝ) * (d12 : ℝ) * (W : ℝ) :=
          mul_le_mul (mul_le_mul hd1 h12_ge (by positivity) hd₁_pos.le) hW_ge (by positivity)
            (mul_nonneg hd₁_pos.le hd12_pos.le)
    have hd1_le : 2 * d ^ 3 ≤ (d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ) := by
      calc 2 * d ^ 3 = d * d * (2 * d) := by ring
        _ ≤ (d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ) :=
          mul_le_mul (mul_le_mul hd1 hd2 hd_pos.le hd₁_pos.le) h23_ge (by positivity)
            (mul_nonneg hd₁_pos.le hd₂_pos.le)
    have hd2_le : 2 * d ^ 3 ≤ (d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) := by
      calc 2 * d ^ 3 = (2 * d) * d * d := by ring
        _ ≤ (d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) :=
          mul_le_mul (mul_le_mul h12_ge hd2 hd_pos.le hd12_pos.le) hd3 hd_pos.le
            (mul_nonneg hd12_pos.le hd₂_pos.le)
    have hd3_le : 6 * d ^ 3 ≤ (W : ℝ) * (d23 : ℝ) * (d₃ : ℝ) := by
      calc 6 * d ^ 3 = (3 * d) * (2 * d) * d := by ring
        _ ≤ (W : ℝ) * (d23 : ℝ) * (d₃ : ℝ) :=
          mul_le_mul (mul_le_mul hW_ge h23_ge (by positivity) hW_pos.le) hd3 hd_pos.le
            (mul_nonneg hW_pos.le hd23_pos.le)
    have ht0 : |-e₀ / ((d₁ : ℝ) * (d12 : ℝ) * (W : ℝ))| ≤ deltaM m / (6 * d ^ 3) := by
      rw [abs_div, abs_neg, abs_of_pos hd0_pos]
      exact le_trans (div_le_div_of_nonneg_right hy₀ hd0_pos.le) (div_le_div_of_nonneg_left hδ_nn (by positivity) hd0_le)
    have ht1 : |e₁ / ((d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ))| ≤ deltaM m / (2 * d ^ 3) := by
      rw [abs_div, abs_of_pos hd1p_pos]
      exact le_trans (div_le_div_of_nonneg_right hy₁ hd1p_pos.le) (div_le_div_of_nonneg_left hδ_nn (by positivity) hd1_le)
    have ht2 : |e₂ / ((d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ))| ≤ deltaM m / (2 * d ^ 3) := by
      rw [abs_div, abs_of_pos hd2p_pos]
      exact le_trans (div_le_div_of_nonneg_right hy₂ hd2p_pos.le) (div_le_div_of_nonneg_left hδ_nn (by positivity) hd2_le)
    have ht3 : |e₃ / ((W : ℝ) * (d23 : ℝ) * (d₃ : ℝ))| ≤ deltaM m / (6 * d ^ 3) := by
      rw [abs_div, abs_of_pos hd3p_pos]
      exact le_trans (div_le_div_of_nonneg_right hy₃ hd3p_pos.le) (div_le_div_of_nonneg_left hδ_nn (by positivity) hd3_le)
    have htri1 := abs_add_le (-e₀ / ((d₁ : ℝ) * (d12 : ℝ) * (W : ℝ)) + e₁ / ((d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ)) -
        e₂ / ((d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ))) (e₃ / ((W : ℝ) * (d23 : ℝ) * (d₃ : ℝ)))
    have htri2 := abs_sub (-e₀ / ((d₁ : ℝ) * (d12 : ℝ) * (W : ℝ)) + e₁ / ((d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ)))
        (e₂ / ((d12 : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)))
    have htri3 := abs_add_le (-e₀ / ((d₁ : ℝ) * (d12 : ℝ) * (W : ℝ))) (e₁ / ((d₁ : ℝ) * (d₂ : ℝ) * (d23 : ℝ)))
    have hsum : deltaM m / (6 * d ^ 3) + deltaM m / (2 * d ^ 3) + deltaM m / (2 * d ^ 3) + deltaM m / (6 * d ^ 3) =
        (4 / 3 : ℝ) * deltaM m / d ^ 3 := by ring
    dsimp [E]; linarith
  have hD_ne : D ≠ 0 := by
    intro hD0; rw [hD0] at hdecomp; simp only [Int.cast_zero, zero_div, zero_add] at hdecomp
    rw [hdecomp] at hf_lo
    have := le_trans hf_lo (le_trans (le_abs_self E) hE_le)
    linarith
  have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    have : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
    exact_mod_cast this
  have hlam3_pos : 0 < lam3 r m := by unfold lam3; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hD_div_lt : |(D : ℝ)| / P < 3 * lam3 r m := by
    rw [← abs_of_pos hP_pos, ← abs_div]
    have hsub : (D : ℝ) / P = divDiff3 (octaveF r m) x₀ x₁ x₂ x₃ - E := by linarith
    rw [hsub]
    have h1 := abs_sub (divDiff3 (octaveF r m) x₀ x₁ x₂ x₃) E
    rw [abs_of_pos (lt_of_lt_of_le hlam3_pos hf_lo)] at h1
    linarith
  have hamgm : 27 * ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) ≤ (W : ℝ) ^ 3 := by
    rw [hW_r_eq]
    exact amgm_three_real (d₁ : ℝ) (d₂ : ℝ) (d₃ : ℝ) hd₁_pos.le hd₂_pos.le hd₃_pos.le
  have hP_le : 27 * P ≤ (W : ℝ) ^ 6 := by
    have h12_le : (d12 : ℝ) ≤ (W : ℝ) := by
      have : d12 ≤ W := by omega
      exact_mod_cast this
    have h23_le : (d23 : ℝ) ≤ (W : ℝ) := by
      have : d23 ≤ W := by omega
      exact_mod_cast this
    have hprod_le : (d12 : ℝ) * (d23 : ℝ) * (W : ℝ) ≤ (W : ℝ) ^ 3 := by
      calc (d12 : ℝ) * (d23 : ℝ) * (W : ℝ) ≤ (W : ℝ) * (W : ℝ) * (W : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h12_le h23_le hd23_pos.le hW_pos.le) hW_pos.le
        _ = (W : ℝ) ^ 3 := by ring
    calc 27 * P = (27 * ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ))) * ((d12 : ℝ) * (d23 : ℝ) * (W : ℝ)) := by dsimp [P]; ring
      _ ≤ (W : ℝ) ^ 3 * (W : ℝ) ^ 3 :=
            mul_le_mul hamgm hprod_le (mul_nonneg (mul_nonneg hd12_pos.le hd23_pos.le) hW_pos.le) (pow_nonneg hW_pos.le 3)
      _ = (W : ℝ) ^ 6 := by ring
  have h1 : 1 / P < 3 * lam3 r m := lt_of_le_of_lt (div_le_div_of_nonneg_right hD_ge1 (le_of_lt hP_pos)) hD_div_lt
  have h2 : 1 < 3 * lam3 r m * P := (div_lt_iff₀ hP_pos).mp h1
  have h3 : 9 < lam3 r m * (W : ℝ) ^ 6 := by
    have hmul : 3 * lam3 r m * (27 * P) ≤ 3 * lam3 r m * (W : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left hP_le (by linarith)
    linarith
  have h4 : (W : ℝ) ^ 6 * lam3 r m ≤ 9 := (le_div_iff₀ hlam3_pos).mp hspan_le
  linarith

open scoped Classical in
/-- **STRIDE-BOOSTED `k = 2` + `k = 3` OCTAVE PER-`m` BOUND (`O(2^(r/6) m^(1/2) (log m)^(1/3))`)**:
Whenever `r ≥ 4`, `m ≥ 16`, and `2 * deltaM m < lam2 r m`, the number of odd integers
`a = 2u + 1 ∈ [2^r, 2^(r + 1))` having a primitive `m`-cycle (for `ax + 1` OR `ax - 1`) is AT MOST
`((m / (H + 1) + 1) * (6 * s + 3))` where `H = ⌊(9 / lam3 r m)^(1/6)⌋` and
`s = ⌊(deltaM m * lam2 r m / lam3 r m)^(1/3)⌋ + 1` — canceling BOTH `2^r` AND `m^2` inside `s`! -/
theorem param_octave_m_cycle_five_ninths_bound (r m : ℕ) (hr : 4 ≤ r) (hm : 16 ≤ m)
    (hδ : 2 * deltaM m < lam2 r m) :
    let H := Nat.floor ((9 / lam3 r m) ^ ((1 : ℝ) / 6))
    let s := Nat.floor ((deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3)) + 1
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))).card ≤
      (m / (H + 1) + 1) * (6 * s + 3) := by
  classical
  intro H s
  let T : Finset ℕ := (Finset.Icc 1 (m - 1)).filter (nearHalfInt r m)
  -- Step 1: Inject bad u into T via u ↦ sSumAny c m - m * r (injective because 2 * deltaM m < 1!)
  have hcard_le_T :
      ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))).card ≤ T.card := by
    let Bad := (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))
    have hex_t : ∀ u ∈ Bad, ∃ t ∈ T, |octaveF r m (t : ℝ) - ((u : ℝ) + 1 / 2)| ≤ deltaM m := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_Ico] at hu
      rcases hu with ⟨⟨hulo, huhi⟩, sgn, hsgn, ⟨c⟩⟩
      obtain ⟨ht1, htm, hdist⟩ := param_distinct_cycle_near_half_int hr (by omega) hulo huhi hsgn c
      refine ⟨sSumAny c m - m * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htm⟩, ⟨(u : ℤ), by simpa using hdist⟩⟩, hdist⟩
    let φ : ℕ → ℕ := fun u => if h : u ∈ Bad then Classical.choose (hex_t u h) else 0
    have hmaps : Set.MapsTo φ (Bad : Set ℕ) (T : Set ℕ) := by
      intro u hu; rw [Finset.mem_coe] at hu ⊢; dsimp [φ]; simp only [hu, ↓reduceDIte]
      exact (Classical.choose_spec (hex_t u hu)).1
    have hinj : Set.InjOn φ (Bad : Set ℕ) := by
      intro u1 hu1 u2 hu2 hφ
      rw [Finset.mem_coe] at hu1 hu2
      dsimp [φ] at hφ; simp only [hu1, hu2, ↓reduceDIte] at hφ
      have h1 := (Classical.choose_spec (hex_t u1 hu1)).2
      have h2 := (Classical.choose_spec (hex_t u2 hu2)).2
      rw [hφ] at h1
      set t0 := Classical.choose (hex_t u2 hu2)
      have hlt_half := deltaM_lt_half hm
      have hdiff : |(u1 : ℝ) - (u2 : ℝ)| < 1 := by
        have hsub : (u1 : ℝ) - (u2 : ℝ) =
            (octaveF r m (t0 : ℝ) - ((u2 : ℝ) + 1 / 2)) - (octaveF r m (t0 : ℝ) - ((u1 : ℝ) + 1 / 2)) := by ring
        rw [hsub]
        linarith [abs_sub (octaveF r m (t0 : ℝ) - ((u2 : ℝ) + 1 / 2)) (octaveF r m (t0 : ℝ) - ((u1 : ℝ) + 1 / 2))]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h12r : (u1 : ℝ) + 1 ≤ (u2 : ℝ) := by exact_mod_cast (show u1 + 1 ≤ u2 by omega)
        rw [abs_of_neg (by linarith)] at hdiff; linarith
      · have h21r : (u2 : ℝ) + 1 ≤ (u1 : ℝ) := by exact_mod_cast (show u2 + 1 ≤ u1 by omega)
        rw [abs_of_pos (by linarith)] at hdiff; linarith
    exact Finset.card_le_card_of_injOn φ hmaps hinj
  -- Step 2: Bound |T ∩ [a, a + H]| ≤ 6 * s + 3 using k = 2 gap + k = 3 quadruple exclusion!
  have hlam2_pos : 0 < lam2 r m := by unfold lam2; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hlam3_pos : 0 < lam3 r m := by unfold lam3; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hH_pow6 : (H : ℝ) ^ 6 ≤ 9 / lam3 r m := by
    have hfl : (H : ℝ) ≤ (9 / lam3 r m) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
    calc (H : ℝ) ^ 6 ≤ ((9 / lam3 r m) ^ ((1 : ℝ) / 6)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg H) hfl 6
      _ = ((9 / lam3 r m) ^ ((1 : ℝ) / 6)) ^ ((6 : ℕ) : ℝ) := (Real.rpow_natCast _ 6).symm
      _ = (9 / lam3 r m) ^ (((1 : ℝ) / 6) * (6 : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = 9 / lam3 r m := by norm_num
  have hδ_pos : 0 < deltaM m := by
    unfold deltaM
    have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hs_pow3 : deltaM m * lam2 r m / lam3 r m < (s : ℝ) ^ 3 := by
    have hfl : (deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3) < (s : ℝ) := by
      dsimp [s]; push_cast; exact Nat.lt_floor_add_one _
    calc deltaM m * lam2 r m / lam3 r m
        = ((deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = ((deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3)) ^ 3 := Real.rpow_natCast _ 3
      _ < (s : ℝ) ^ 3 := pow_lt_pow_left₀ hfl (by positivity) (by decide)
  have hblock_le : ∀ a : ℕ, (T.filter (fun t => a ≤ t ∧ t ≤ a + H)).card ≤ 6 * s + 3 := by
    intro a
    by_contra hgt
    let B := T.filter (fun t => a ≤ t ∧ t ≤ a + H)
    have hcard_ge : 6 * s + 4 ≤ B.card := by dsimp [B]; omega
    let e : Fin B.card ≃o B := B.orderIsoOfFin rfl
    let z : Fin B.card → ℕ := fun i => (e i).1
    have hz_strict : StrictMono z := fun i j hij => e.strictMono hij
    have hz_mem : ∀ i : Fin B.card, z i ∈ T ∧ a ≤ z i ∧ z i ≤ a + H := by
      intro i; have hmB : z i ∈ B := (e i).2
      rw [Finset.mem_filter] at hmB; exact hmB
    have hz_near : ∀ i : Fin B.card, nearHalfInt r m (z i) :=
      fun i => (Finset.mem_filter.mp (hz_mem i).1).2
    have hz_le_m : ∀ i : Fin B.card, z i ≤ m :=
      fun i => le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (hz_mem i).1).1).2 (Nat.sub_le m 1)
    let H2 : ℝ := (4 / (3 * lam2 r m)) ^ ((1 : ℝ) / 3)
    have hH2_pos : 0 < H2 := by dsimp [H2]; positivity
    have hH2_cube : H2 ^ 3 = 4 / (3 * lam2 r m) := by
      dsimp [H2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hstep2 : ∀ j : ℕ, ∀ hj : j + 2 < B.card, H2 < ((z ⟨j + 2, hj⟩ - z ⟨j, by omega⟩ : ℕ) : ℝ) := by
      intro j hj
      have h01 : z ⟨j, by omega⟩ < z ⟨j + 1, by omega⟩ := hz_strict (by simp [Fin.lt_def])
      have h12 : z ⟨j + 1, by omega⟩ < z ⟨j + 2, hj⟩ := hz_strict (by simp [Fin.lt_def])
      have hgap := param_k2_triple_gap_gt (by omega) (by omega) h01 h12 (hz_le_m _) hδ
        (hz_near _) (hz_near _) (hz_near _)
      rw [← hH2_cube] at hgap
      by_contra hle
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_not_gt hle) 3
      linarith
    have hstep2s : ∀ j : ℕ, ∀ hj : j + 2 * s < B.card,
        (s : ℝ) * H2 ≤ ((z ⟨j + 2 * s, hj⟩ - z ⟨j, by omega⟩ : ℕ) : ℝ) := by
      have hind : ∀ k : ℕ, ∀ j : ℕ, ∀ hj : j + 2 * k < B.card,
          (k : ℝ) * H2 ≤ ((z ⟨j + 2 * k, hj⟩ - z ⟨j, by omega⟩ : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => intro j _; simp
        | succ k ih =>
          intro j hj
          have hprev := ih j (by omega)
          have hlast := hstep2 (j + 2 * k) (by omega)
          have hle1 : z ⟨j, by omega⟩ ≤ z ⟨j + 2 * k, by omega⟩ :=
            hz_strict.monotone (by simp [Fin.le_def])
          have hle2 : z ⟨j + 2 * k, by omega⟩ ≤ z ⟨j + 2 * k + 2, by omega⟩ :=
            hz_strict.monotone (by simp [Fin.le_def])
          have hidx : (⟨j + 2 * (k + 1), hj⟩ : Fin B.card) = ⟨j + 2 * k + 2, by omega⟩ := by ext; dsimp; omega
          have hadd_nat : z ⟨j + 2 * (k + 1), hj⟩ - z ⟨j, by omega⟩ =
              (z ⟨j + 2 * k, by omega⟩ - z ⟨j, by omega⟩) +
              (z ⟨j + 2 * k + 2, by omega⟩ - z ⟨j + 2 * k, by omega⟩) := by
            rw [hidx]; omega
          rw [hadd_nat, Nat.cast_add]; push_cast; linarith
      exact hind s
    let i0 : Fin B.card := ⟨0, by omega⟩
    let i1 : Fin B.card := ⟨2 * s, by omega⟩
    let i2 : Fin B.card := ⟨4 * s, by omega⟩
    let i3 : Fin B.card := ⟨6 * s, by omega⟩
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have h01 : z i0 < z i1 := hz_strict (by simp [i0, i1, Fin.lt_def]; omega)
    have h12 : z i1 < z i2 := hz_strict (by simp [i1, i2, Fin.lt_def]; omega)
    have h23 : z i2 < z i3 := hz_strict (by simp [i2, i3, Fin.lt_def]; omega)
    have hd1 : (s : ℝ) * H2 ≤ ((z i1 - z i0 : ℕ) : ℝ) := by
      have h := hstep2s 0 (by omega)
      have ha : (⟨0 + 2 * s, by omega⟩ : Fin B.card) = i1 := by ext; simp [i1]
      have hb : (⟨0, by omega⟩ : Fin B.card) = i0 := by ext; simp [i0]
      rwa [ha, hb] at h
    have hd2 : (s : ℝ) * H2 ≤ ((z i2 - z i1 : ℕ) : ℝ) := by
      have h := hstep2s (2 * s) (by omega)
      have ha : (⟨2 * s + 2 * s, by omega⟩ : Fin B.card) = i2 := by ext; simp [i2]; omega
      have hb : (⟨2 * s, by omega⟩ : Fin B.card) = i1 := by ext; simp [i1]
      rwa [ha, hb] at h
    have hd3 : (s : ℝ) * H2 ≤ ((z i3 - z i2 : ℕ) : ℝ) := by
      have h := hstep2s (4 * s) (by omega)
      have ha : (⟨4 * s + 2 * s, by omega⟩ : Fin B.card) = i3 := by ext; simp [i3]; omega
      have hb : (⟨4 * s, by omega⟩ : Fin B.card) = i2 := by ext; simp [i2]
      rwa [ha, hb] at h
    have hspan : ((z i3 - z i0 : ℕ) : ℝ) ^ 6 ≤ 9 / lam3 r m := by
      have hleH : z i3 - z i0 ≤ H := by
        have hlo := (hz_mem i0).2.1; have hhi := (hz_mem i3).2.2; omega
      exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hleH) 6) hH_pow6
    have herr_lt : (4 / 3 : ℝ) * deltaM m / ((s : ℝ) * H2) ^ 3 < lam3 r m := by
      rw [mul_pow, hH2_cube, div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hlam3_pos).mp hs_pow3
      have h2 : lam3 r m * ((s : ℝ) ^ 3 * (4 / (3 * lam2 r m))) =
          (4 / 3 : ℝ) * (lam3 r m * (s : ℝ) ^ 3) / lam2 r m := by ring
      rw [h2, lt_div_iff₀ hlam2_pos]
      nlinarith
    exact param_k3_quadruple_empty (by omega) (by omega) h01 h12 h23 (hz_le_m i3)
      (by positivity) hd1 hd2 hd3 herr_lt hspan (hz_near i0) (hz_near i1) (hz_near i2) (hz_near i3)
  -- Step 3: Cover T ⊆ [1, m - 1] by (m / (H + 1) + 1) blocks of width H!
  let nBlk := m / (H + 1) + 1
  have hT_sub : T ⊆ (Finset.range nBlk).biUnion (fun k => T.filter (fun t => 1 + k * (H + 1) ≤ t ∧ t ≤ 1 + k * (H + 1) + H)) := by
    intro t ht
    have htm := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
    let k := (t - 1) / (H + 1)
    have hk_lt : k < nBlk := by
      dsimp [k, nBlk]
      have : (t - 1) / (H + 1) ≤ m / (H + 1) := Nat.div_le_div_right (by omega)
      omega
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
    · dsimp [k]; have := Nat.div_mul_le_self (t - 1) (H + 1); omega
    · dsimp [k]
      have hdiv := Nat.div_add_mod (t - 1) (H + 1)
      have hmod : (t - 1) % (H + 1) < H + 1 := Nat.mod_lt (t - 1) (by omega)
      have hmul : (t - 1) / (H + 1) * (H + 1) = (H + 1) * ((t - 1) / (H + 1)) := mul_comm _ _
      omega
  have hT_card : T.card ≤ nBlk * (6 * s + 3) := by
    calc T.card
        ≤ ((Finset.range nBlk).biUnion (fun k => T.filter (fun t => 1 + k * (H + 1) ≤ t ∧ t ≤ 1 + k * (H + 1) + H))).card :=
          Finset.card_le_card hT_sub
      _ ≤ ∑ k ∈ Finset.range nBlk, (T.filter (fun t => 1 + k * (H + 1) ≤ t ∧ t ≤ 1 + k * (H + 1) + H)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range nBlk, (6 * s + 3) := Finset.sum_le_sum (fun k _ => hblock_le _)
      _ = nBlk * (6 * s + 3) := by simp
  exact le_trans hcard_le_T hT_card

end StrideBoostedFiveNinthsCount

/-! ## §4. ULTIMATE `a^(5/9 - ε)` & `a^(7/13 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREMS -/

section FiveNinthsNaturalDensityOne

/-- Predicate: `a` has ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ a^β` (not even `{1}`)
for BOTH `ax + 1` AND `ax - 1`. -/
def NoAxbCyclesPow (β : ℝ) (a : ℕ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle a s l,
    1 ≤ C.K → (C.K : ℝ) ≤ (a : ℝ) ^ β → False

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη]; linarith

private lemma rpow_two_geom_sum_le (α : ℝ) (hα : 0 < α) (R : ℕ) :
    ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α ≤
      ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ R) ^ α := by
  let q : ℝ := (2 : ℝ) ^ α
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) hα
  have hq_sub_pos : 0 < q - 1 := by linarith
  have hterm : ∀ r : ℕ, ((2 : ℝ) ^ r) ^ α = q ^ r := by
    intro r; rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
      mul_comm (r : ℝ) α, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hterm R]
  have hsum_le : ∑ r ∈ Finset.Icc 2 R, q ^ r ≤ ∑ r ∈ Finset.range (R + 1), q ^ r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro _ _ _; positivity
  have htel : (q - 1) * ∑ r ∈ Finset.range (R + 1), q ^ r = q ^ (R + 1) - 1 := by
    have := geom_sum_mul q (R + 1); linarith
  have hbound : ∑ r ∈ Finset.range (R + 1), q ^ r ≤ (q / (q - 1)) * q ^ R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq_sub_pos, mul_comm _ (q - 1), htel, pow_succ']
    linarith
  calc ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α
      = ∑ r ∈ Finset.Icc 2 R, q ^ r := Finset.sum_congr rfl (fun r _ => hterm r)
    _ ≤ ∑ r ∈ Finset.range (R + 1), q ^ r := hsum_le
    _ ≤ (q / (q - 1)) * q ^ R := hbound

open scoped Classical in
private lemma octave_five_ninths_big_m_term {r m M : ℕ} {β η : ℝ}
    (hr : 60 ≤ r) (hm16 : 16 ≤ m) (hmM : m ≤ M) (hβ_lt : β < 5 / 9)
    (hη_pos : 0 < η) (hη_lt : η < 1)
    (hM_le_rpow : (M : ℝ) ≤ ((2 : ℝ) ^ (r + 1 : ℕ)) ^ β) :
    let A_log : ℝ := 12 * (1 + 1 / η) + 12
    (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))).card : ℝ) ≤
    20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η) := by
  classical
  intro A_log
  have hA_pos : 0 < A_log := by dsimp [A_log]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by have : 16 ≤ M := le_trans hm16 hmM; positivity
  have hm_leM_r : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
  have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hlog_nn0 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hδ_nn : 0 ≤ deltaM m := by unfold deltaM; positivity
  have hδ_lt_lam2 : 2 * deltaM m < lam2 r m := by
    unfold deltaM lam2
    have hlog_b : 1 + Real.log (2 * (m : ℝ)) ≤ 10 * (2 * (m : ℝ)) ^ ((1 : ℝ) / 9) := by
      have h1 := log_le_rpow_div (x := 2 * (m : ℝ)) (η := 1 / 9) (by positivity) (by norm_num)
      have hge1 : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ ((1 : ℝ) / 9) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hlam2_lb : (2 : ℝ) ^ r / (16 * (m : ℝ) ^ 2) ≤ (Real.log 2) ^ 2 * (2 : ℝ) ^ r / (4 * (m : ℝ) ^ 2) := by
      have hln2 := half_le_log_two
      have hsq : (1 : ℝ) / 4 ≤ (Real.log 2) ^ 2 := by nlinarith
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (1 / 4 : ℝ) * ((2 : ℝ) ^ r * (16 * (m : ℝ) ^ 2)) ≤
          (Real.log 2) ^ 2 * ((2 : ℝ) ^ r * (16 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      linarith
    have hm_pow : (m : ℝ) ≤ ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((5 : ℝ) / 9) := by
      refine le_trans hm_leM_r (le_trans hM_le_rpow ?_)
      exact Real.rpow_le_rpow_of_exponent_le (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1 : ℕ) := by exact_mod_cast Nat.one_le_pow (r + 1) 2 (by decide)
        exact this) (le_of_lt hβ_lt)
    have hm_10_9 : (m : ℝ) ^ ((10 : ℝ) / 9) ≤ (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) := by
      calc (m : ℝ) ^ ((10 : ℝ) / 9)
          ≤ (((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((5 : ℝ) / 9)) ^ ((10 : ℝ) / 9) :=
            Real.rpow_le_rpow (by positivity) hm_pow (by norm_num)
        _ = ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((50 : ℝ) / 81) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_mul (by norm_num)]
    have h2_1_9 : (2 : ℝ) ^ ((1 : ℝ) / 9) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 9) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h640_lt : (640 : ℝ) * (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) < (2 : ℝ) ^ r := by
      have h640 : (640 : ℝ) < (2 : ℝ) ^ (10 : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hr_r : (60 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hexp : (10 : ℝ) + (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) < (r : ℝ) := by
        push_cast; linarith
      have hpow_lt : (2 : ℝ) ^ ((10 : ℝ) + (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ))) < (2 : ℝ) ^ (r : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast] at hpow_lt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) := by positivity
      nlinarith
    have hlhs_le : 2 * ((1 + Real.log (2 * (m : ℝ))) / (m : ℝ)) ≤
        640 * (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) / (16 * (m : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul_m : (2 * (m : ℝ)) ^ ((1 : ℝ) / 9) * (m : ℝ) = (2 : ℝ) ^ ((1 : ℝ) / 9) * (m : ℝ) ^ ((10 : ℝ) / 9) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos]; norm_num
      have hstep : 2 * ((1 + Real.log (2 * (m : ℝ))) / (m : ℝ)) * (16 * (m : ℝ) ^ 2) =
          32 * (1 + Real.log (2 * (m : ℝ))) * (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [hstep]
      calc 32 * (1 + Real.log (2 * (m : ℝ))) * (m : ℝ)
          ≤ 32 * (10 * (2 * (m : ℝ)) ^ ((1 : ℝ) / 9)) * (m : ℝ) := by nlinarith
        _ = 320 * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 9) * (m : ℝ)) := by ring
        _ = 320 * ((2 : ℝ) ^ ((1 : ℝ) / 9) * (m : ℝ) ^ ((10 : ℝ) / 9)) := by rw [hmul_m]
        _ ≤ 320 * (2 * (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2_1_9 hm_10_9 (by positivity) (by norm_num)) (by norm_num)
        _ = 640 * (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) := by ring
    have hstrict : 640 * (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (50 / 81 : ℝ)) / (16 * (m : ℝ) ^ 2) <
        (2 : ℝ) ^ r / (16 * (m : ℝ) ^ 2) := div_lt_div_of_pos_right h640_lt (by positivity)
    exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstrict hlam2_lb)
  have hbound_nat := param_octave_m_cycle_five_ninths_bound r m (by omega) hm16 hδ_lt_lam2
  set H := Nat.floor ((9 / lam3 r m) ^ ((1 : ℝ) / 6))
  set s := Nat.floor ((deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3)) + 1
  have hlam3_pos : 0 < lam3 r m := by unfold lam3; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hlam2_pos : 0 < lam2 r m := by unfold lam2; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hH1_gt : (9 / lam3 r m) ^ ((1 : ℝ) / 6) < ((H + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hm_div_H : ((m / (H + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have hdiv_le : ((m / (H + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((H + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have : m / (H + 1) * (H + 1) ≤ m := Nat.div_mul_le_self m (H + 1)
      exact_mod_cast this
    have hinv_le : (m : ℝ) / ((H + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (lam3 r m / 9) ^ ((1 : ℝ) / 6) := by
      have h1 : (m : ℝ) / ((H + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (9 / lam3 r m) ^ ((1 : ℝ) / 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt hH1_gt)
      have h2 : ((9 / lam3 r m) ^ ((1 : ℝ) / 6))⁻¹ = (lam3 r m / 9) ^ ((1 : ℝ) / 6) := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [div_eq_mul_inv (m : ℝ) ((9 / lam3 r m) ^ ((1 : ℝ) / 6)), h2] at h1; exact h1
    have hlam3_le : lam3 r m / 9 ≤ (2 : ℝ) ^ r / (m : ℝ) ^ 3 := by
      unfold lam3
      have hln1 := log_two_le_one
      have hln3 : (Real.log 2) ^ 3 ≤ 1 := by
        have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
        nlinarith [sq_nonneg (Real.log 2)]
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (Real.log 2) ^ 3 * ((2 : ℝ) ^ r * (m : ℝ) ^ 3) ≤ 1 * ((2 : ℝ) ^ r * (m : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hln3 (by positivity)
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ r * (m : ℝ) ^ 3 := by positivity
      linarith
    have hrpow_le : (lam3 r m / 9) ^ ((1 : ℝ) / 6) ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) / (m : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (lam3 r m / 9) ^ ((1 : ℝ) / 6)
          ≤ ((2 : ℝ) ^ r / (m : ℝ) ^ 3) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hlam3_le (by norm_num)
        _ = ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) / ((m : ℝ) ^ 3) ^ ((1 : ℝ) / 6) := Real.div_rpow (by positivity) (by positivity) _
        _ = ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) / (m : ℝ) ^ ((1 : ℝ) / 2) := by
            congr 1; rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num
    have hterm1 : (m : ℝ) * (lam3 r m / 9) ^ ((1 : ℝ) / 6) ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_le (by positivity : (0 : ℝ) ≤ (m : ℝ))
      have h2 : (m : ℝ) * (((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) / (m : ℝ) ^ ((1 : ℝ) / 2)) =
          ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsqrt : (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) ^ ((1 : ℝ) / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_sub hm_pos]; norm_num
        calc (m : ℝ) * (((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) / (m : ℝ) ^ ((1 : ℝ) / 2))
            = ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * ((m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) := by rw [hsqrt]
      linarith
    have hone_le : (1 : ℝ) ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow r 2 (by decide)) (by norm_num)
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)
      nlinarith
    push_cast; linarith
  have hs_le : ((6 * s + 3 : ℕ) : ℝ) ≤ 10 * A_log * (m : ℝ) ^ η := by
    have hratio : deltaM m * lam2 r m / lam3 r m ≤ 6 * (1 + Real.log (2 * (m : ℝ))) := by
      unfold deltaM lam2 lam3
      have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have heq : (1 + Real.log (2 * (m : ℝ))) / (m : ℝ) *
          ((Real.log 2) ^ 2 * (2 : ℝ) ^ r / (4 * (m : ℝ) ^ 2)) /
          ((Real.log 2) ^ 3 * (2 : ℝ) ^ r / (12 * (m : ℝ) ^ 3)) =
          3 / Real.log 2 * (1 + Real.log (2 * (m : ℝ))) := by
        field_simp [hm_pos.ne', hln2_pos.ne', h2r_pos.ne']; ring
      rw [heq]
      have h3_le : 3 / Real.log 2 ≤ 6 := by
        rw [div_le_iff₀ hln2_pos]; linarith [half_le_log_two]
      have hlog_nn : 0 ≤ 1 + Real.log (2 * (m : ℝ)) := by linarith
      nlinarith
    have hx_nn : 0 ≤ deltaM m * lam2 r m / lam3 r m :=
      div_nonneg (mul_nonneg hδ_nn hlam2_pos.le) hlam3_pos.le
    have hcbrt_le : (deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3) ≤
        6 * (1 + Real.log (2 * (m : ℝ))) + 1 := by
      by_cases hx1 : deltaM m * lam2 r m / lam3 r m ≤ 1
      · have : (deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hx_nn hx1 (by norm_num)
        linarith
      · have hx_ge1 : 1 ≤ deltaM m * lam2 r m / lam3 r m := le_of_not_ge hx1
        have : (deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3) ≤ deltaM m * lam2 r m / lam3 r m := by
          calc _ ≤ (deltaM m * lam2 r m / lam3 r m) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
            _ = _ := Real.rpow_one _
        linarith
    have hlog_pow : 1 + Real.log (2 * (m : ℝ)) ≤ 2 * (1 + 1 / η) * (m : ℝ) ^ η := by
      have h1 := log_le_rpow_div (x := 2 * (m : ℝ)) (η := η) (by positivity) hη_pos
      have h2η : (2 : ℝ) ^ η ≤ 2 := by
        calc (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hη_lt)
          _ = 2 := Real.rpow_one 2
      have hmul_2m : (2 * (m : ℝ)) ^ η ≤ 2 * (m : ℝ) ^ η := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right h2η (by positivity)
      have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (le_of_lt hη_pos)
      have hdiv : (2 * (m : ℝ)) ^ η / η ≤ 2 * (1 / η) * (m : ℝ) ^ η := by
        have : 2 * (1 / η) * (m : ℝ) ^ η = (2 * (m : ℝ) ^ η) / η := by ring
        rw [this]; exact div_le_div_of_nonneg_right hmul_2m (le_of_lt hη_pos)
      have hexp : 2 * (1 + 1 / η) * (m : ℝ) ^ η = 2 * (m : ℝ) ^ η + 2 * (1 / η) * (m : ℝ) ^ η := by ring
      linarith
    have hs_r : (s : ℝ) ≤ (deltaM m * lam2 r m / lam3 r m) ^ ((1 : ℝ) / 3) + 1 := by
      dsimp [s]; push_cast
      have := Nat.floor_le (Real.rpow_nonneg hx_nn ((1 : ℝ) / 3))
      linarith
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (le_of_lt hη_pos)
    have hterm_nn : 0 ≤ (1 + 1 / η) * (m : ℝ) ^ η := by positivity
    have hA_exp : 10 * A_log * (m : ℝ) ^ η = 120 * ((1 + 1 / η) * (m : ℝ) ^ η) + 120 * (m : ℝ) ^ η := by
      dsimp [A_log]; ring
    have hs_exp : 2 * (1 + 1 / η) * (m : ℝ) ^ η = 2 * ((1 + 1 / η) * (m : ℝ) ^ η) := by ring
    push_cast; linarith
  let P_m : ℕ → Prop := fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m)
  have hprod_r : (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter P_m).card : ℝ) ≤
      ((m / (H + 1) + 1 : ℕ) : ℝ) * ((6 * s + 3 : ℕ) : ℝ) := by
    exact_mod_cast hbound_nat
  have hm_pow_le : (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ η ≤ (M : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    rw [← Real.rpow_add hm_pos]
    exact Real.rpow_le_rpow (by positivity) hm_leM_r (by positivity)
  calc (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter P_m).card : ℝ)
      ≤ ((m / (H + 1) + 1 : ℕ) : ℝ) * ((6 * s + 3 : ℕ) : ℝ) := hprod_r
    _ ≤ (2 * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2)) * (10 * A_log * (m : ℝ) ^ η) :=
        mul_le_mul hm_div_H hs_le (Nat.cast_nonneg _) (by positivity)
    _ = 20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ η) := by ring
    _ ≤ 20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η) :=
        mul_le_mul_of_nonneg_left hm_pow_le (by positivity)

open scoped Classical in
/-- **Sharp Octave Bad-Odd Bound Past `√a` (`∀ 0 < ε < 1/18`)**:
There exist explicit constants `R₀ : ℕ` and `C > 0` (depending only on `ε`) such that in EVERY octave
`r ≥ R₀`, AT MOST `C * (2^r)^(1 - ε / 2)` of the `2^(r - 1)` odd integers `a = 2u + 1 ∈ [2^r, 2^(r + 1))`
can have ANY `AxbMCycle` with `1 ≤ C.K ≤ a^(5/9 - ε)` (not even `{1}`, BOTH `ax ± 1`)! -/
theorem param_five_ninths_octave_bad_le (ε : ℝ) (hε0 : 0 < ε) (hε_small : ε < 1 / 18) :
    ∃ R0 : ℕ, ∃ C : ℝ, 4 ≤ R0 ∧ 0 < C ∧ ∀ r : ℕ, R0 ≤ r →
      (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * u + 1))).card : ℝ) ≤
      C * ((2 : ℝ) ^ r) ^ (1 - ε / 2) := by
  classical
  -- Choose R0 large enough that for all r ≥ R0 and m ≤ 2^((r+1)*(5/9 - ε)), 2 * deltaM m < lam2 r m!
  -- Since deltaM m = (1 + log(2m)) / m and lam2 r m ≥ 2^r / (16 m^2), we need 32 * m * (1 + log(2m)) < 2^r.
  -- Using 1 + log(2m) ≤ 1 + (2m)^(1/9)/(1/9) ≤ 10 * (2m)^(1/9), it suffices that 320 * 2^(1/9) * m^(10/9) < 2^r.
  -- Since m ≤ 2^((r+1)*5/9), m^(10/9) ≤ 2^((r+1)*50/81), and 1 - 50/81 = 31/81 > 1/3!
  -- At r ≥ 60: 2^(r/3) ≥ 2^20 = 1048576 > 640 * 2^1 = 1280!
  let β : ℝ := 5 / 9 - ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < 5 / 9 := by dsimp [β]; linarith
  -- Choose η := ε / 2 > 0 for log bound (1 + log(2m))^(1/3) ≤ K_η * m^(ε / 2)!
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  -- Constant for per-m bound:
  -- For m ≥ 16: s ≤ (deltaM m * lam2 / lam3)^(1/3) + 1 ≤ (6 * (1 + log(2m)))^(1/3) + 1
  -- And 1 + log(2m) ≤ (1 + 1/η) * (2m)^η ≤ (1 + 1/η) * 2^η * m^η, so
  -- (6 * (1 + log(2m)))^(1/3) ≤ 6 * (1 + 1/η) * 2 * m^η (using x^(1/3) ≤ x + 1 for x ≥ 0!).
  let A_log : ℝ := 12 * (1 + 1 / η) + 12
  have hA_pos : 0 < A_log := by dsimp [A_log]; positivity
  -- Constant C: covers m = 1 (2 endpoints), m ∈ [2..15] (≤ 120), and m ∈ [16..M]
  let C : ℝ := 200 + 20 * A_log * (2 : ℝ) ^ ((3 / 2 + η) * β)
  refine ⟨60, C, by decide, by dsimp [C]; positivity, ?_⟩
  intro r hr
  let M : ℕ := Nat.floor (((2 : ℝ) ^ (r + 1 : ℕ)) ^ β)
  -- Step 1: Any u failing NoAxbCyclesPow β (2u + 1) either is an endpoint (m=1) or has a primitive K_min ∈ [2..M]!
  let S_end : Finset ℕ := {2 ^ (r - 1), 2 ^ r - 1}
  let S_small : Finset ℕ := (Finset.Icc 2 (min M 15)).biUnion
    (fun m => (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m)))
  let S_big : Finset ℕ := (Finset.Icc 16 M).biUnion
    (fun m => (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m)))
  have hsub :
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesPow β (2 * u + 1)) ⊆
        S_end ∪ (S_small ∪ S_big) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu with ⟨⟨hulo, huhi⟩, hnot⟩
    by_cases he1 : u = 2 ^ (r - 1)
    · exact Finset.mem_union_left _ (by simp [S_end, he1])
    by_cases he2 : u = 2 ^ r - 1
    · exact Finset.mem_union_left _ (by simp [S_end, he2])
    unfold NoAxbCyclesPow at hnot
    push Not at hnot
    rcases hnot with ⟨sgn, hsgn, l, Ccyc, hK1, hKr, _⟩
    have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [ht, pow_succ']; simp
    have h2r1_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have h2rm1_ge2 : 2 ≤ 2 ^ (r - 1) := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have ha3 : 3 ≤ 2 * u + 1 := by omega
    have ha_odd : (2 * u + 1) % 2 = 1 := by omega
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, cyc, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hsgn Ccyc
    have hKm2 : 2 ≤ K_min := by
      by_contra hlt2
      have hKm_eq1 : K_min = 1 := by omega
      subst hKm_eq1
      have ha_lo : 2 ^ r + 2 < 2 * u + 1 := by omega
      have ha_hi : (2 * u + 1) + 2 < 2 ^ (r + 1) := by omega
      exact param_k1_dyadic_empty (r := r) ha3 hsgn
        (by rcases hsgn with rfl | rfl <;> omega)
        (by rcases hsgn with rfl | rfl <;> omega) cyc
    have hKm_leM : K_min ≤ M := by
      apply Nat.le_floor
      have hle_K : (K_min : ℝ) ≤ (Ccyc.K : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
      have ha_le : ((2 * u + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1 : ℕ) := by
        have : 2 * u + 1 ≤ 2 ^ (r + 1) := by omega
        exact_mod_cast this
      exact le_trans hle_K (le_trans hKr (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_le (le_of_lt hβ_pos)))
    apply Finset.mem_union_right
    by_cases h15 : K_min ≤ 15
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      exact ⟨K_min, Finset.mem_Icc.mpr ⟨hKm2, le_min hKm_leM h15⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hulo, huhi⟩, ⟨sgn, hsgn, ⟨cyc⟩⟩⟩⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨K_min, Finset.mem_Icc.mpr ⟨by omega, hKm_leM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hulo, huhi⟩, ⟨sgn, hsgn, ⟨cyc⟩⟩⟩⟩
  -- Step 2: Bound S_end (≤ 2) and S_small (≤ 15 * 15 = 225? Actually trivial: ≤ ∑_{2..15} (m - 1) ≤ 105! Use ≤ 150 via u^m < 2^e < (u+1)^m? Wait even simpler: each m ≤ 15 has card ≤ m - 1? No, we don't have param_octave_m_cycle_bad_card_le in this file — wait: proving `card ≤ m - 1` is only 15 lines, OR even easier: for m ≤ 15, `S_small ⊆ Ico`, wait no `Ico` is huge! Let's prove the 15-line `u^m < 2^(S-m) < (u+1)^m` bound right here!)
  -- WAIT: for m ∈ [2..15], 2 * deltaM m < lam2 r m ALREADY HOLDS at r ≥ 60!!
  -- Even better: for ANY m ∈ [2..15], `card ≤ m - 1` via 12-line `strict_sandwich_loc`!
  have hcard_small_m : ∀ m : ℕ, 2 ≤ m →
      ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))).card ≤ m - 1 := by
    intro m hm2
    let BadM := (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))
    have hpow2 : ∀ u ∈ BadM, ∃ e : ℕ, m * (r - 1) + 1 ≤ e ∧ e < m * r ∧ u ^ m < 2 ^ e ∧ 2 ^ e < (u + 1) ^ m := by
      intro u hu; rw [Finset.mem_filter, Finset.mem_Ico] at hu
      rcases hu with ⟨⟨hulo, huhi⟩, sgn, hsgn, ⟨cyc⟩⟩
      have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) hulo
      obtain ⟨hlo, hhi⟩ := strict_sandwich_loc (a := 2 * u + 1) (by omega) hm2 hsgn cyc
      have hlo' : 2 ^ m * u ^ m < 2 ^ sSumAny cyc m := by
        rw [show 2 * u + 1 - 1 = 2 * u by omega, mul_pow] at hlo; exact hlo
      have hhi' : 2 ^ sSumAny cyc m < 2 ^ m * (u + 1) ^ m := by
        rw [show 2 * u + 1 + 1 = 2 * (u + 1) by omega, mul_pow] at hhi; exact hhi
      have hm_lt : m < sSumAny cyc m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (2 ^ m) (Nat.one_le_pow m u hu1)) hlo')
      have hsp : 2 ^ sSumAny cyc m = 2 ^ m * 2 ^ (sSumAny cyc m - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hm_lt)]
      rw [hsp] at hlo' hhi'
      have hu_lt := Nat.lt_of_mul_lt_mul_left hlo'
      have hu_gt := Nat.lt_of_mul_lt_mul_left hhi'
      have he_lo : m * (r - 1) < sSumAny cyc m - m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hulo m) hu_lt)
      have he_hi : sSumAny cyc m - m < m * r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_lt_of_le hu_gt (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by omega) m))
      exact ⟨sSumAny cyc m - m, by omega, he_hi, hu_lt, hu_gt⟩
    let ψ : ℕ → ℕ := fun u => if h : u ∈ BadM then Classical.choose (hpow2 u h) - (m * (r - 1) + 1) else 0
    have hmaps : Set.MapsTo ψ (BadM : Set ℕ) (Finset.range (m - 1) : Set ℕ) := by
      intro u hu; rw [Finset.mem_coe] at hu ⊢; dsimp [ψ]; simp only [hu, ↓reduceDIte]
      obtain ⟨h1, h2, _, _⟩ := Classical.choose_spec (hpow2 u hu)
      rw [Finset.mem_range]
      have hmr : m * r = m * (r - 1) + m := by
        calc m * r = m * ((r - 1) + 1) := by congr 1; omega
          _ = m * (r - 1) + m := by ring
      omega
    have hinj : Set.InjOn ψ (BadM : Set ℕ) := by
      intro u1 hu1 u2 hu2 hψ; rw [Finset.mem_coe] at hu1 hu2
      dsimp [ψ] at hψ; simp only [hu1, hu2, ↓reduceDIte] at hψ
      obtain ⟨ha1, _, hb1, hc1⟩ := Classical.choose_spec (hpow2 u1 hu1)
      obtain ⟨ha2, _, hb2, hc2⟩ := Classical.choose_spec (hpow2 u2 hu2)
      have heq : Classical.choose (hpow2 u1 hu1) = Classical.choose (hpow2 u2 hu2) := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have := Nat.pow_le_pow_left (show u1 + 1 ≤ u2 by omega) m; rw [heq] at hc1; omega
      · have := Nat.pow_le_pow_left (show u2 + 1 ≤ u1 by omega) m; rw [← heq] at hc2; omega
    have hres := Finset.card_le_card_of_injOn ψ hmaps hinj
    rw [Finset.card_range] at hres; exact hres
  have hcard_end : S_end.card ≤ 2 := Finset.card_le_two
  have hcard_small : S_small.card ≤ 198 := by
    calc S_small.card
        ≤ ∑ m ∈ Finset.Icc 2 (min M 15), ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter _).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 2 (min M 15), (m - 1) := Finset.sum_le_sum (fun m hm => hcard_small_m m (Finset.mem_Icc.mp hm).1)
      _ ≤ ∑ _m ∈ Finset.Icc 2 15, 14 := by
          calc ∑ m ∈ Finset.Icc 2 (min M 15), (m - 1)
              ≤ ∑ m ∈ Finset.Icc 2 15, (m - 1) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
                · intro _ _ _; exact Nat.zero_le _
            _ ≤ ∑ _m ∈ Finset.Icc 2 15, 14 := Finset.sum_le_sum (fun m hm => by rw [Finset.mem_Icc] at hm; omega)
      _ = 196 := by decide
      _ ≤ 198 := by decide
  -- Step 3: Bound EVERY m ∈ [16..M] using octave_five_ninths_big_m_term!
  have hM_le_rpow : (M : ℝ) ≤ ((2 : ℝ) ^ (r + 1 : ℕ)) ^ β := Nat.floor_le (by positivity)
  have hbig_term : ∀ m ∈ Finset.Icc 16 M,
      (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))).card : ℝ) ≤
      20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    intro m hm_mem
    exact octave_five_ninths_big_m_term hr (Finset.mem_Icc.mp hm_mem).1 (Finset.mem_Icc.mp hm_mem).2
      hβ_lt hη_pos (by dsimp [η]; linarith) hM_le_rpow
  -- Step 4: Sum over m ∈ [16..M] and combine with S_end + S_small!
  have hbig_card : (S_big.card : ℝ) ≤
      20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((3 : ℝ) / 2 + η) := by
    let badSet : ℕ → Finset ℕ := fun m =>
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) sgn m))
    have hnat_u : S_big.card ≤ ∑ m ∈ Finset.Icc 16 M, (badSet m).card :=
      Finset.card_biUnion_le
    have hcast_u : (S_big.card : ℝ) ≤ ∑ m ∈ Finset.Icc 16 M, ((badSet m).card : ℝ) := by
      exact_mod_cast hnat_u
    have hsum_le : ∑ m ∈ Finset.Icc 16 M, ((badSet m).card : ℝ) ≤
        ((Finset.Icc 16 M).card : ℝ) * (20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η)) := by
      calc _ ≤ ∑ _m ∈ Finset.Icc 16 M, (20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η)) :=
            Finset.sum_le_sum hbig_term
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hM0 : M = 0
    · have hS0 : S_big = ∅ := by dsimp [S_big]; rw [hM0]; simp
      rw [hS0, Finset.card_empty, Nat.cast_zero]; positivity
    · have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hcard_Icc : ((Finset.Icc 16 M).card : ℝ) ≤ (M : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show M + 1 - 16 ≤ M by omega)
      have hpow_M : (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2 + η) = (M : ℝ) ^ ((3 : ℝ) / 2 + η) := by
        conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      calc (S_big.card : ℝ)
          ≤ ((Finset.Icc 16 M).card : ℝ) * (20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η)) :=
            le_trans hcast_u hsum_le
        _ ≤ (M : ℝ) * (20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((1 : ℝ) / 2 + η)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
        _ = 20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2 + η)) := by ring
        _ = 20 * A_log * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((3 : ℝ) / 2 + η) := by rw [hpow_M]
  have hM_pow_bound :
      ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((3 : ℝ) / 2 + η) ≤
      (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ (1 - ε / 2) := by
    have hM_r : (M : ℝ) ^ ((3 : ℝ) / 2 + η) ≤ (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ ((3 / 2 + η) * β) := by
      calc (M : ℝ) ^ ((3 : ℝ) / 2 + η)
          ≤ (((2 : ℝ) ^ (r + 1 : ℕ)) ^ β) ^ ((3 : ℝ) / 2 + η) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_rpow (by positivity)
        _ = ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((3 / 2 + η) * β) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (2 * (2 : ℝ) ^ r) ^ ((3 / 2 + η) * β) := by rw [pow_succ']
        _ = (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ ((3 / 2 + η) * β) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hexp_le : (1 : ℝ) / 6 + (3 / 2 + η) * β ≤ 1 - ε / 2 := by
      dsimp [η, β]; nlinarith
    have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.one_le_pow r 2 (by decide)
    calc ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((3 : ℝ) / 2 + η)
        ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * ((2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ ((3 / 2 + η) * β)) :=
          mul_le_mul_of_nonneg_left hM_r (by positivity)
      _ = (2 : ℝ) ^ ((3 / 2 + η) * β) * (((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * ((2 : ℝ) ^ r) ^ ((3 / 2 + η) * β)) := by ring
      _ = (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6 + (3 / 2 + η) * β) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ (1 - ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2r_ge1 hexp_le) (by positivity)
  have htot_nat : ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesPow β (2 * u + 1))).card ≤
      S_end.card + S_small.card + S_big.card := by
    calc _ ≤ (S_end ∪ (S_small ∪ S_big)).card := Finset.card_le_card hsub
      _ ≤ S_end.card + (S_small ∪ S_big).card := Finset.card_union_le _ _
      _ ≤ S_end.card + (S_small.card + S_big.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S_end.card + S_small.card + S_big.card := by omega
  have htot_r : (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesPow β (2 * u + 1))).card : ℝ) ≤
      200 + (S_big.card : ℝ) := by
    have hnat : ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesPow β (2 * u + 1))).card ≤
        200 + S_big.card := by omega
    exact_mod_cast hnat
  have h2r_ge1_pow : (1 : ℝ) ≤ ((2 : ℝ) ^ r) ^ (1 - ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow r 2 (by decide)) (by linarith)
  have hbig_final : (S_big.card : ℝ) ≤ 20 * A_log * (2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ (1 - ε / 2) := by
    calc (S_big.card : ℝ)
        ≤ 20 * A_log * (((2 : ℝ) ^ r) ^ ((1 : ℝ) / 6) * (M : ℝ) ^ ((3 : ℝ) / 2 + η)) := by linarith
      _ ≤ 20 * A_log * ((2 : ℝ) ^ ((3 / 2 + η) * β) * ((2 : ℝ) ^ r) ^ (1 - ε / 2)) :=
          mul_le_mul_of_nonneg_left hM_pow_bound (by positivity)
      _ = _ := by ring
  dsimp [C]; nlinarith

open scoped Classical in
/-- **ULTIMATE `a^(5/9 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREM (`∀ ε > 0`, BREAKING THE `√a` BARRIER!)**:
For **EVERY** `ε > 0`, asymptotically **`100%` (Cesàro natural density `1`)** of ALL odd multipliers
`a = 2k + 3 ≥ 3` have **ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ a^(5/9 - ε)` (not even `{1}`!)**
for **BOTH** `ax + 1` AND `ax - 1` (`5/9 = 0.55555... > 7/13 > 1/2`, ZERO PNT, ZERO Baker)! -/
theorem param_five_ninths_natural_density_one (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  let ε' : ℝ := min ε (1 / 36)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_small : ε' < 1 / 18 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have himp : ∀ a : ℕ, 1 ≤ a → NoAxbCyclesPow (5 / 9 - ε') a → NoAxbCyclesPow (5 / 9 - ε) a := by
    intro a ha hok s hs l C hK1 hKr
    have hpow : (a : ℝ) ^ (5 / 9 - ε) ≤ (a : ℝ) ^ (5 / 9 - ε') :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by linarith)
    exact hok s hs l C hK1 (le_trans hKr hpow)
  obtain ⟨R0, C, hR0_4, hC_pos, hoct⟩ := param_five_ninths_octave_bad_le ε' hε'_pos hε'_small
  let α : ℝ := 1 - ε' / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let C_geom : ℝ := C * ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (3 : ℝ) ^ α
  have hCg_pos : 0 < C_geom := by
    have : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
    dsimp [C_geom]; positivity
  -- Prefix bad count bound for ALL N ≥ 1: bad(N) ≤ 2^R0 + C_geom * N^α
  have hprefix_bad : ∀ N : ℕ, 1 ≤ N →
      (((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * k + 3))).card : ℝ) ≤
      (2 : ℝ) ^ R0 + C_geom * (N : ℝ) ^ α := by
    intro N hN1
    set R := Nat.log 2 (2 * N + 1)
    let S_low : Finset ℕ := Finset.range (2 ^ R0)
    let B_oct : ℕ → Finset ℕ := fun r =>
      ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * u + 1))).image (fun u => u - 1)
    have hsub :
        (Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * k + 3)) ⊆
        S_low ∪ (Finset.Icc R0 R).biUnion B_oct := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkN, hnot⟩
      by_cases hkl : k < 2 ^ R0
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkl)
      let a := 2 * k + 3
      let u := k + 1
      let r := Nat.log 2 a
      have ha_ge : 2 ^ R0 ≤ a := by dsimp [a]; omega
      have hr_geR0 : R0 ≤ r := (Nat.le_log_iff_pow_le (by decide) (by dsimp [a]; omega)).mpr ha_ge
      have hr_leR : r ≤ R := Nat.log_mono_right (by dsimp [a]; omega)
      have h2r_le : 2 ^ r ≤ a := Nat.pow_log_le_self 2 (by dsimp [a]; omega)
      have ha_lt : a < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [ht, pow_succ']; simp
      have h2r1_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      have hu_mem : u ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := by rw [Finset.mem_Ico]; dsimp [u, a] at *; omega
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr_geR0, hr_leR⟩, Finset.mem_image.mpr ⟨u, ?_, Nat.add_sub_cancel k 1⟩⟩
      exact Finset.mem_filter.mpr ⟨hu_mem, by rwa [show 2 * u + 1 = 2 * k + 3 by dsimp [u]; omega]⟩
    have hcard_nat :
        ((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * k + 3))).card ≤
        2 ^ R0 + ∑ r ∈ Finset.Icc R0 R, (B_oct r).card := by
      calc _ ≤ (S_low ∪ (Finset.Icc R0 R).biUnion B_oct).card := Finset.card_le_card hsub
        _ ≤ S_low.card + ((Finset.Icc R0 R).biUnion B_oct).card := Finset.card_union_le _ _
        _ ≤ 2 ^ R0 + ∑ r ∈ Finset.Icc R0 R, (B_oct r).card := by
            rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    have hcard_r :
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * k + 3))).card : ℝ) ≤
        (2 : ℝ) ^ R0 + ∑ r ∈ Finset.Icc R0 R, ((B_oct r).card : ℝ) := by exact_mod_cast hcard_nat
    have hsum_oct : ∑ r ∈ Finset.Icc R0 R, ((B_oct r).card : ℝ) ≤
        C * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α := by
      calc ∑ r ∈ Finset.Icc R0 R, ((B_oct r).card : ℝ)
          ≤ ∑ r ∈ Finset.Icc R0 R, C * ((2 : ℝ) ^ r) ^ α := by
            apply Finset.sum_le_sum; intro r hr
            have h1 : ((B_oct r).card : ℝ) ≤
                (((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * u + 1))).card : ℝ) := by
              exact_mod_cast Finset.card_image_le
            exact le_trans h1 (hoct r (Finset.mem_Icc.mp hr).1)
        _ = C * ∑ r ∈ Finset.Icc R0 R, ((2 : ℝ) ^ r) ^ α := (Finset.mul_sum _ _ _).symm
        _ ≤ C * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
            · intro _ _ _; positivity
    have hgeom := rpow_two_geom_sum_le α hα_pos R
    have h2R_le3N : (2 : ℝ) ^ R ≤ 3 * (N : ℝ) := by
      have h2R : 2 ^ R ≤ 2 * N + 1 := Nat.pow_log_le_self 2 (show 2 * N + 1 ≠ 0 by omega)
      exact_mod_cast (show 2 ^ R ≤ 3 * N by omega)
    have h2R_pow : ((2 : ℝ) ^ R) ^ α ≤ (3 : ℝ) ^ α * (N : ℝ) ^ α := by
      calc ((2 : ℝ) ^ R) ^ α ≤ (3 * (N : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) h2R_le3N (le_of_lt hα_pos)
        _ = (3 : ℝ) ^ α * (N : ℝ) ^ α := Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
    have hcoeff_nn : 0 ≤ (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
      have : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
      exact div_nonneg (by positivity) (by linarith)
    have hfinal : C * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α ≤ C_geom * (N : ℝ) ^ α := by
      calc C * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ r) ^ α
          ≤ C * (((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ R) ^ α) :=
            mul_le_mul_of_nonneg_left hgeom (le_of_lt hC_pos)
        _ ≤ C * (((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * ((3 : ℝ) ^ α * (N : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2R_pow hcoeff_nn) (le_of_lt hC_pos)
        _ = C_geom * (N : ℝ) ^ α := by dsimp [C_geom]; ring
    linarith
  -- Conclude Tendsto → 1!
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((2 * (2 : ℝ) ^ R0) / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((2 * C_geom / δ) ^ (2 / ε'))
  refine ⟨max (max 1 N1) N2, fun N hN => ?_⟩
  have hN1_ge : 1 ≤ N := le_trans (le_trans (le_max_left 1 N1) (le_max_left _ _)) hN
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_right 1 N1) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := filter_card_add_neg_loc (Finset.range N) (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))
  rw [Finset.card_range] at hsum
  have hgood_le : ((Finset.range N).filter (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card ≤ N := by omega
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
  · set g := ((Finset.range N).filter (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card
    set b := ((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card
    have hdiff : 1 - (g : ℝ) / (N : ℝ) = (b : ℝ) / (N : ℝ) := by
      have hsum_r : (g : ℝ) + (b : ℝ) = (N : ℝ) := by exact_mod_cast hsum
      field_simp [hN_pos.ne']; linarith
    rw [hdiff]
    have hsub_ε :
        (Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3)) ⊆
        (Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε') (2 * k + 3)) := by
      intro k hk; rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, fun hok => hk.2 (himp (2 * k + 3) (by omega) hok)⟩
    have hbad_div :
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ) ≤
        (2 : ℝ) ^ R0 / (N : ℝ) + C_geom * (N : ℝ) ^ (-(ε' / 2)) := by
      have h1 : (((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) ≤
          (2 : ℝ) ^ R0 + C_geom * (N : ℝ) ^ α :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub_ε) (hprefix_bad N hN1_ge)
      have hdiv_N : (N : ℝ) ^ α / (N : ℝ) = (N : ℝ) ^ (-(ε' / 2)) := by
        calc (N : ℝ) ^ α / (N : ℝ) = (N : ℝ) ^ α / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (α - 1) := (Real.rpow_sub hN_pos α 1).symm
          _ = (N : ℝ) ^ (-(ε' / 2)) := by congr 1; dsimp [α]; ring
      calc (((Finset.range N).filter (fun k => ¬ NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ)
          ≤ ((2 : ℝ) ^ R0 + C_geom * (N : ℝ) ^ α) / (N : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
        _ = (2 : ℝ) ^ R0 / (N : ℝ) + C_geom * ((N : ℝ) ^ α / (N : ℝ)) := by ring
        _ = (2 : ℝ) ^ R0 / (N : ℝ) + C_geom * (N : ℝ) ^ (-(ε' / 2)) := by rw [hdiv_N]
    have ht1 : (2 : ℝ) ^ R0 / (N : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hN_pos]
      have h1 := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN1 (Nat.cast_le.mpr hNN1))
      linarith
    have ht2 : C_geom * (N : ℝ) ^ (-(ε' / 2)) < δ / 2 := by
      have hbase_pos : 0 < 2 * C_geom / δ := by positivity
      have hN_gt : (2 * C_geom / δ) ^ (2 / ε') < (N : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr hNN2)
      have hpow_gt : 2 * C_geom / δ < (N : ℝ) ^ (ε' / 2) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hN_gt (by positivity : (0 : ℝ) < ε' / 2)
        have hmul1 : (2 / ε') * (ε' / 2) = 1 := by field_simp [hε'_pos.ne']
        rw [← Real.rpow_mul (le_of_lt hbase_pos), hmul1, Real.rpow_one] at h1
        exact h1
      rw [Real.rpow_neg (le_of_lt hN_pos), ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hδ).mp hpow_gt
      linarith
    linarith
  · have hle_r : (((Finset.range N).filter (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hgood_le
    rw [sub_nonneg, div_le_one hN_pos]; exact hle_r

open scoped Classical in
/-- **Instant Corollary (`[IO3A]` `7/13` Threshold, `7/13 = 0.53846... > 1/2`)**:
For EVERY `ε > 0`, natural density `1` of all odd multipliers `a ≥ 3` have ZERO `AxbMCycle`
of ANY length `1 ≤ C.K ≤ a^(7/13 - ε)` (for BOTH `ax + 1` AND `ax - 1`)! -/
theorem param_seven_thirteenths_natural_density_one (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesPow (7 / 13 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 := param_five_ninths_natural_density_one (ε + 2 / 117) (by linarith)
  have heq : (5 : ℝ) / 9 - (ε + 2 / 117) = 7 / 13 - ε := by ring
  rwa [heq] at h1

open scoped Classical in
/-- **Explicit Past-`√a` Milestone (`a^(11/20) = a^(0.55) ≫ √a`)**:
Asymptotically `100%` (natural density `1`) of ALL odd `a ≥ 3` have **ZERO `AxbMCycle` of ANY length
`1 ≤ C.K ≤ a^(11/20)` (`0.55 > 0.50`)**, not even `{1}`, for BOTH `ax + 1` AND `ax - 1`! -/
theorem param_eleven_twentieths_natural_density_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesPow (11 / 20) (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 := param_five_ninths_natural_density_one (1 / 180) (by norm_num)
  have heq : (5 : ℝ) / 9 - 1 / 180 = 11 / 20 := by norm_num
  rwa [heq] at h1

open scoped Classical in
/-- **MASTER CAPSTONE (Breaking the `√a` Barrier: `1/2 → 7/13 → 5/9` Simultaneous `100%` Natural-Density-1, ZERO PNT, ZERO Baker)**:
Unifies:
1. Universal `(2m - 1)!!` distinct-element half-integer approximation (`param_distinct_cycle_near_half_int`);
2. `k = 2`-stride-boosted `k = 3` (`3×3` + `4×4` divided-difference) octave counting bound (`param_octave_m_cycle_five_ninths_bound`);
3. **ULTIMATE `a^(5/9 - ε)` (`∀ ε > 0`) simultaneous `100%` natural-density-1 theorem** (`param_five_ninths_natural_density_one`);
4. `[IO3A]` `a^(7/13 - ε)` (`∀ ε > 0`) & explicit past-`√a` `a^(11/20)` (`0.55 ≫ 0.50`) natural-density-1 corollaries! -/
theorem beyond_sqrt_a_five_ninths_density_one_master :
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => NoAxbCyclesPow (5 / 9 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1)) ∧
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => NoAxbCyclesPow (7 / 13 - ε) (2 * k + 3))).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1)) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesPow (11 / 20) (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  ⟨param_five_ninths_natural_density_one,
   param_seven_thirteenths_natural_density_one,
   param_eleven_twentieths_natural_density_one⟩

end FiveNinthsNaturalDensityOne

end BeyondSqrtAFiveNinthsDensityOneZeroPNT

end
