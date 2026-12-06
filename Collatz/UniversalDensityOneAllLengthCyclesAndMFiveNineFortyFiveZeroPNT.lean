module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal `100%`-Asymptotic Natural-Density-1 Cycle Exclusion (`∀ M ≥ 1`), Universal `(2m - 1)!!` Distinct-Element Bounds, & Sharp `m = 5` `945`-Factor (`[IM3B]`, ZERO PNT)

Depends ONLY on committed `HEAD == 92723d5` with **ZERO** Baker/Rhin/PNT/analytic hypotheses and **ZERO** option overrides:
1. **§1 Universal Strict Sandwich & `(2m - 1)!!` Distinct-Element Product Bounds (`∀ m ≥ 1 / m ≥ 2`)**:
   - `param_general_distinct_double_factorial_plus` & `_minus`: For EVERY `m ≥ 1` and EVERY primitive `m`-cycle of `ax ± 1`,
     `(∏_{i < m} (2i + 1)) * 2^S ≤ ∏_{i < m} ((2i + 1)a + 1)` and `∏_{i < m} ((2i + 1)a - 1) ≤ (∏_{i < m} (2i + 1)) * 2^S`.
   - `param_universal_strict_sandwich`: For EVERY `m ≥ 2` and `a ≥ 3`, `(a - 1)^m < 2^S < (a + 1)^m` for BOTH `ax + 1` and `ax - 1`.
2. **§2 Universal `∀ m ≥ 2` / `∀ M ≥ 1` `100%`-Asymptotic Natural-Density-1 Dyadic-Band Theorem (`[IM3B]`)**:
   - `param_universal_dyadic_slot_empty`: Pure-`ℕ` dyadic slot exclusion (ZERO `r_min`, ZERO logs, BOTH `ax + 1` & `ax - 1` simultaneously!).
   - `param_universal_octave_bad_slots_le`: Exact 10-line injective jump-counting proof that AT MOST `m - 1` of the `2^b` slots in `[2^b, 2^(b+1))` can fail — so **at least `1 - (m - 1) / 2^b`** of EVERY octave `r ≥ b + 1` has ZERO primitive `m`-cycles!
   - `param_universal_bounded_K_octave_bad_le`: Summing across ALL `1 ≤ m ≤ M`, in EVERY octave `r ≥ b + 1`, AT MOST `(M * (M - 1) / 2 + 2) * 2^(r - b - 1)` of the `2^(r - 1)` odd integers can have ANY `AxbMCycle` (`1 ≤ C.K ≤ M`, even `{1}`!) for `ax + 1` OR `ax - 1`!
   - **`param_universal_octave_density_tendsto_one`** & **`param_universal_natural_density_one`**: For EVERY `M ≥ 1`, both the dyadic-octave density (`r → ∞`) AND the **full Cesàro natural density (`N → ∞`)** of odd multipliers `a ≥ 3` having ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ M` (not even `{1}`) for BOTH `ax + 1` and `ax - 1` **converge unconditionally to `1` (`Filter.Tendsto ... Filter.atTop (nhds 1)`)**!
   - Concrete `[IM3B]` verified octave-density ratios: `m = 3@32 (30/32 = 93.75%)`, `m = 4@64 (61/64 = 95.31%)`, `m = 5@64 (60/64 = 93.75%)`, `m = 6@64 (59/64 = 92.19%)`, `m = 10@128 (119/128 = 92.97%)`!
3. **§3 Sharp Distinct-Element `m = 5` (`{1, 3, 5, 7, 9}` `945`-Factor) Theorem (`[IM3B]`)**:
   - `param_m5_distinct_945_plus_empty` & `param_m5_distinct_945_minus_empty`,
   - `checkM5GapPlus945`, `checkM5GapMinus945`, and `param_m5_5_to_2001_distinct_945_corollaries` eliminating **`993/999 (99.40%)` `ax + 1` & `994/999 (99.50%)` `ax - 1`** across `[5..2,001]` with ZERO orbit tracing!
4. **§4 Master Capstone**: `universal_density_one_all_length_cycles_and_m5_945_master`.
-/

@[expose] public section

namespace UniversalDensityOneAllLengthCyclesAndMFiveNineFortyFiveZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-! ## §1. Universal `(2m - 1)!!` Distinct-Element Bounds & Strict `m ≥ 2` Sandwich -/

section UniversalDistinctBounds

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
  apply Finset.prod_congr rfl
  intro i _; exact (syrOddCycleAny_step_plus_fin c i).symm

private lemma syrOddCycleAny_prod_eq_minus {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) m) :
    2 ^ sSumAny c m * (∏ i : Fin m, c.x i) = ∏ i : Fin m, (a * c.x i - 1) := by
  have hnext_prod : (∏ i : Fin m, c.x (nextIdx c.hk i)) = ∏ i : Fin m, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_loc c.hk) _ _ (fun _ => rfl)
  rw [sSumAny_eq_fin_sum, ← Finset.prod_pow_eq_pow_sum, ← hnext_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _; exact (syrOddCycleAny_step_minus_fin ha c i).symm

private lemma syrOddCycleAny_sorted_lower {a m : ℕ} {b : ℤ} (c : SyrOddCycleAny a b m) :
    ∃ y : Fin m → ℕ, (∀ i : Fin m, 2 * i.1 + 1 ≤ y i) ∧
      ∀ f : ℕ → ℕ, (∏ i : Fin m, f (c.x i)) = ∏ i : Fin m, f (y i) := by
  let S : Finset ℕ := Finset.univ.image c.x
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ c.hx_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin m ≃o S := S.orderIsoOfFin hcard
  let y : Fin m → ℕ := fun i => (e i).1
  have hy_odd : ∀ i : Fin m, y i % 2 = 1 := by
    intro i
    have hmem : y i ∈ S := (e i).2
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    rw [← hj]; exact c.hx_odd j
  have hy_strict : StrictMono y := fun i j hij => e.strictMono hij
  have hy_lb : ∀ n : ℕ, ∀ hn : n < m, 2 * n + 1 ≤ y ⟨n, hn⟩ := by
    intro n; induction n with
    | zero =>
      intro hn; have := hy_odd ⟨0, hn⟩; omega
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hlt : y ⟨n, by omega⟩ < y ⟨n + 1, hn⟩ := hy_strict (show (⟨n, by omega⟩ : Fin m) < ⟨n + 1, hn⟩ by simp)
      have ho1 := hy_odd ⟨n, by omega⟩
      have ho2 := hy_odd ⟨n + 1, hn⟩
      omega
  refine ⟨y, fun i => hy_lb i.1 i.2, ?_⟩
  intro f
  have h1 : (∏ i : Fin m, f (c.x i)) = ∏ x ∈ S, f x :=
    (Finset.prod_image (fun i _ j _ hij => c.hx_inj hij)).symm
  have h2 : (∏ i : Fin m, f (y i)) = ∏ x ∈ S, f x := by
    rw [← Finset.prod_coe_sort S f]
    exact Fintype.prod_equiv e.toEquiv (fun i => f (e i).1) (fun x => f x.1) (fun _ => rfl)
  exact h1.trans h2.symm

/-- **Universal `(2m - 1)!!` Distinct-Element Product Bound (`ax + 1`, `∀ m ≥ 1`)**:
For EVERY `m ≥ 1` and EVERY primitive `m`-cycle `c : SyrOddCycleAny a 1 m`,
`(∏_{i < m} (2i + 1)) * 2^S ≤ ∏_{i < m} ((2i + 1) * a + 1)`. -/
theorem param_general_distinct_double_factorial_plus {a m : ℕ} (c : SyrOddCycleAny a 1 m) :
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

/-- **Universal `(2m - 1)!!` Distinct-Element Product Bound (`ax - 1`, `∀ m ≥ 1`)**:
For EVERY `a ≥ 1`, `m ≥ 1`, and EVERY primitive `m`-cycle `c : SyrOddCycleAny a (-1) m`,
`∏_{i < m} ((2i + 1) * a - 1) ≤ (∏_{i < m} (2i + 1)) * 2^S`. -/
theorem param_general_distinct_double_factorial_minus {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) m) :
    (∏ i : Fin m, ((2 * i.1 + 1) * a - 1)) ≤ (∏ i : Fin m, (2 * i.1 + 1)) * 2 ^ sSumAny c m := by
  obtain ⟨y, hy_lb, hy_prod⟩ := syrOddCycleAny_sorted_lower c
  have hpeq := syrOddCycleAny_prod_eq_minus ha c
  have hterm : ∀ i : Fin m, ((2 * i.1 + 1) * a - 1) * y i ≤ (2 * i.1 + 1) * (a * y i - 1) := by
    intro i
    have h1 := hy_lb i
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

/-- **Universal Strict Sandwich (`∀ m ≥ 2, ∀ a ≥ 3, ∀ b ∈ {±1}`)**:
Every primitive `m`-cycle (`m ≥ 2`) of `ax + 1` OR `ax - 1` strictly satisfies
`(a - 1)^m < 2^(sSumAny c m) < (a + 1)^m`. -/
theorem param_universal_strict_sandwich {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hm : 2 ≤ m) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    (a - 1) ^ m < 2 ^ sSumAny c m ∧ 2 ^ sSumAny c m < (a + 1) ^ m := by
  have hpx_pos : 0 < ∏ i : Fin m, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have hex_ge2 : ∃ i₀ : Fin m, 2 ≤ c.x i₀ := by
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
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
      refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => ?_) (fun i _ => Nat.mul_pos (by omega) (c.hx_pos i))
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have := c.hx_pos i; nlinarith
      · nlinarith
    have h1 : a ^ m < 2 ^ sSumAny c m := Nat.lt_of_mul_lt_mul_right hlow
    have h2 : 2 ^ sSumAny c m < (a + 1) ^ m := Nat.lt_of_mul_lt_mul_right hup
    exact ⟨lt_trans (Nat.pow_lt_pow_left (by omega) (by omega)) h1, h2⟩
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
    have h1 : (a - 1) ^ m < 2 ^ sSumAny c m := Nat.lt_of_mul_lt_mul_right hlow
    have h2 : 2 ^ sSumAny c m < a ^ m := Nat.lt_of_mul_lt_mul_right hup
    exact ⟨h1, lt_trans h2 (Nat.pow_lt_pow_left (by omega) (by omega))⟩

end UniversalDistinctBounds

/-! ## §2. Universal `∀ m ≥ 2` / `∀ M ≥ 1` `100%`-Asymptotic Natural-Density-1 Theorem (`[IM3B]`) -/

section UniversalDensityOne

private lemma filter_card_add_neg_loc {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Pure-`ℕ` dyadic slot predicate (`[IM3B]`): `u ∈ [2^b, 2^(b+1))` lies strictly between consecutive
dyadic thresholds `(2^j * (2^b)^m)^{1/m}` and `(2^(j+1) * (2^b)^m)^{1/m}` for some `j < m`. -/
def dyadicSlotGood (m b u : ℕ) : Prop :=
  ∃ j < m, 2 ^ j * (2 ^ b) ^ m ≤ u ^ m ∧ (u + 1) ^ m ≤ 2 ^ (j + 1) * (2 ^ b) ^ m

instance (m b u : ℕ) : Decidable (dyadicSlotGood m b u) := by
  unfold dyadicSlotGood; infer_instance

/-- **Universal Pure-`ℕ` Dyadic Slot Exclusion (`∀ m ≥ 2, ∀ b ≥ 1, ∀ r ≥ b, BOTH ax + 1 & ax - 1`)**:
Whenever `dyadicSlotGood m b u` holds, EVERY `a` with `u * 2^(r - b) < a < (u + 1) * 2^(r - b)`
has ZERO primitive `m`-cycles for BOTH `ax + 1` AND `ax - 1` (ZERO `r_min`, ZERO logs!). -/
theorem param_universal_dyadic_slot_empty {m b r u a : ℕ} {s : ℤ}
    (hm : 2 ≤ m) (hrb : b ≤ r) (ha : 3 ≤ a) (hs : s = 1 ∨ s = -1)
    (hgood : dyadicSlotGood m b u)
    (hlo : u * 2 ^ (r - b) < a) (hhi : a < (u + 1) * 2 ^ (r - b))
    (c : SyrOddCycleAny a s m) : False := by
  rcases hgood with ⟨j, _, hulo, huhi⟩
  let q := 2 ^ (r - b)
  have hbq : (2 ^ b) ^ m * q ^ m = 2 ^ (m * r) := by
    calc (2 ^ b) ^ m * q ^ m = (2 ^ b * 2 ^ (r - b)) ^ m := (mul_pow _ _ m).symm
      _ = (2 ^ (b + (r - b))) ^ m := by rw [← pow_add]
      _ = (2 ^ r) ^ m := by rw [Nat.add_sub_cancel' hrb]
      _ = 2 ^ (r * m) := (pow_mul 2 r m).symm
      _ = 2 ^ (m * r) := by rw [mul_comm]
  have hlo_pow : 2 ^ (m * r + j) ≤ (a - 1) ^ m := by
    have huq : u * q ≤ a - 1 := by dsimp [q]; omega
    calc 2 ^ (m * r + j) = 2 ^ j * 2 ^ (m * r) := by rw [pow_add, mul_comm]
      _ = (2 ^ j * (2 ^ b) ^ m) * q ^ m := by rw [← hbq]; ring
      _ ≤ u ^ m * q ^ m := Nat.mul_le_mul_right (q ^ m) hulo
      _ = (u * q) ^ m := (mul_pow u q m).symm
      _ ≤ (a - 1) ^ m := Nat.pow_le_pow_left huq m
  have hhi_pow : (a + 1) ^ m ≤ 2 ^ (m * r + j + 1) := by
    have haq : a + 1 ≤ (u + 1) * q := by dsimp [q]; omega
    calc (a + 1) ^ m ≤ ((u + 1) * q) ^ m := Nat.pow_le_pow_left haq m
      _ = (u + 1) ^ m * q ^ m := mul_pow (u + 1) q m
      _ ≤ (2 ^ (j + 1) * (2 ^ b) ^ m) * q ^ m := Nat.mul_le_mul_right (q ^ m) huhi
      _ = 2 ^ (j + 1) * 2 ^ (m * r) := by rw [← hbq]; ring
      _ = 2 ^ (m * r + j + 1) := by rw [← pow_add]; congr 1; omega
  obtain ⟨hs_lo, hs_hi⟩ := param_universal_strict_sandwich ha hm hs c
  have hK_lt : m * r + j < sSumAny c m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hlo_pow hs_lo)
  have hS_lt : sSumAny c m < m * r + j + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hs_hi hhi_pow)
  omega

private def slotLevel (m b u : ℕ) : ℕ :=
  Nat.log 2 (u ^ m / (2 ^ b) ^ m)

/-- **Universal Jump-Counting Slot Bound (`∀ m ≥ 2, ∀ b ≥ 1`)**:
Across all `2^b` slots `u ∈ [2^b, 2^(b+1))`, AT MOST `m - 1` slots fail `dyadicSlotGood m b u`
(hence AT LEAST `2^b - (m - 1)` of `2^b` slots — density `≥ 1 - (m - 1) / 2^b` — are 100% cycle-free!). -/
theorem param_universal_octave_bad_slots_le (m b : ℕ) (hm : 2 ≤ m) :
    ((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u)).card ≤ m - 1 := by
  let B := (2 ^ b) ^ m
  have hB_pos : 0 < B := pow_pos (pow_pos (by decide) b) m
  let bad := (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u)
  have hlevel_bounds : ∀ u : ℕ, 2 ^ b ≤ u →
      2 ^ slotLevel m b u * B ≤ u ^ m ∧ u ^ m < 2 ^ (slotLevel m b u + 1) * B := by
    intro u hu
    have hq_pos : 1 ≤ u ^ m / B := Nat.div_pos (Nat.pow_le_pow_left hu m) hB_pos
    have h1 : 2 ^ slotLevel m b u ≤ u ^ m / B := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
    have h2 : u ^ m / B < 2 ^ (slotLevel m b u + 1) := Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨?_, ?_⟩
    · exact le_trans (Nat.mul_le_mul_right B h1) (Nat.div_mul_le_self (u ^ m) B)
    · have hdiv := Nat.div_add_mod (u ^ m) B
      have hmod := Nat.mod_lt (u ^ m) hB_pos
      have hle : (u ^ m / B + 1) * B ≤ 2 ^ (slotLevel m b u + 1) * B := Nat.mul_le_mul_right B h2
      nlinarith
  have hbad_jump : ∀ u ∈ bad, slotLevel m b u < m - 1 ∧ slotLevel m b u < slotLevel m b (u + 1) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu with ⟨⟨hu_lo, hu_hi⟩, hnot⟩
    have ⟨hlo_u, hhi_u⟩ := hlevel_bounds u hu_lo
    have h2b1 : (2 ^ (b + 1)) ^ m = 2 ^ m * B := by
      dsimp [B]; rw [pow_succ', mul_pow]
    have hlu_lt_m : slotLevel m b u < m := by
      have hpow : 2 ^ slotLevel m b u * B < 2 ^ m * B := by
        calc 2 ^ slotLevel m b u * B ≤ u ^ m := hlo_u
          _ < (2 ^ (b + 1)) ^ m := Nat.pow_lt_pow_left hu_hi (by omega)
          _ = 2 ^ m * B := h2b1
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hpow)
    have hfail : 2 ^ (slotLevel m b u + 1) * B < (u + 1) ^ m := by
      by_contra hle; exact hnot ⟨slotLevel m b u, hlu_lt_m, hlo_u, Nat.le_of_not_lt hle⟩
    have hlt_m1 : slotLevel m b u < m - 1 := by
      have hpow : 2 ^ (slotLevel m b u + 1) * B < 2 ^ m * B := by
        calc 2 ^ (slotLevel m b u + 1) * B < (u + 1) ^ m := hfail
          _ ≤ (2 ^ (b + 1)) ^ m := Nat.pow_le_pow_left (by omega) m
          _ = 2 ^ m * B := h2b1
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hpow)
      omega
    have hstep : slotLevel m b u + 1 ≤ slotLevel m b (u + 1) := by
      have hdiv_ge : 2 ^ (slotLevel m b u + 1) ≤ (u + 1) ^ m / B :=
        (Nat.le_div_iff_mul_le hB_pos).mpr (le_of_lt hfail)
      exact Nat.le_log_of_pow_le (by decide) hdiv_ge
    exact ⟨hlt_m1, by omega⟩
  have hmaps : ∀ u ∈ bad, slotLevel m b u ∈ Finset.range (m - 1) := fun u hu =>
    Finset.mem_range.mpr (hbad_jump u hu).1
  have hinj : Set.InjOn (slotLevel m b) bad := by
    intro u1 hu1 u2 hu2 heq
    by_contra hne
    have hmono : ∀ x y : ℕ, x ≤ y → slotLevel m b x ≤ slotLevel m b y := fun x y hxy =>
      Nat.log_mono_right (Nat.div_le_div_right (Nat.pow_le_pow_left hxy m))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := lt_of_lt_of_le (hbad_jump u1 hu1).2 (hmono (u1 + 1) u2 (by omega))
      omega
    · have := lt_of_lt_of_le (hbad_jump u2 hu2).2 (hmono (u2 + 1) u1 (by omega))
      omega
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn (slotLevel m b) hmaps hinj

/-- **Exact Good-Slot Lower Bound (`∀ m ≥ 2, ∀ b ≥ 1`)**:
At least `2^b - (m - 1)` of the `2^b` dyadic slots in `[2^b, 2^(b+1))` satisfy `dyadicSlotGood m b u`. -/
theorem param_universal_octave_good_slots_ge (m b : ℕ) (hm : 2 ≤ m) :
    2 ^ b - (m - 1) ≤ ((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => dyadicSlotGood m b u)).card := by
  have hbad := param_universal_octave_bad_slots_le m b hm
  have hsum := filter_card_add_neg_loc (Finset.Ico (2 ^ b) (2 ^ (b + 1))) (fun u => dyadicSlotGood m b u)
  rw [Nat.card_Ico, show 2 ^ (b + 1) - 2 ^ b = 2 ^ b by rw [pow_succ']; omega] at hsum
  omega

/-- Predicate: `a` has ZERO `AxbMCycle` of any length `1 ≤ C.K ≤ M` (not even `{1}`) for BOTH `ax + 1` and `ax - 1`. -/
def NoAxbCyclesUpTo (M a : ℕ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle a s l, 1 ≤ C.K → C.K ≤ M → False

open scoped Classical in
/-- **Universal Octave Bad-Odd Count (`∀ M ≥ 1, ∀ b ≥ 1, ∀ r ≥ b + 1`)**:
Among all `2^(r - 1)` odd integers `a = 2^r + 2*k + 1 ∈ [2^r, 2^(r + 1))`, AT MOST
`(M * (M - 1) / 2 + 2) * 2^(r - b - 1)` can have ANY `AxbMCycle` of length `1 ≤ C.K ≤ M` (even `{1}`)
for `ax + 1` OR `ax - 1`! -/
theorem param_universal_bounded_K_octave_bad_le (M b r : ℕ) (hb : 1 ≤ b) (hr : b + 1 ≤ r) :
    ((Finset.range (2 ^ (r - 1))).filter (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card ≤
      (M * (M - 1) / 2 + 2) * 2 ^ (r - b - 1) := by
  classical
  let h := r - b - 1
  have h2b_ge2 : 2 ≤ 2 ^ b := by
    have h1 : (2 : ℕ) ^ 1 = 2 := by decide
    rw [← h1]; exact Nat.pow_le_pow_right (by decide) hb
  have hr_ge2 : 2 ≤ r := by omega
  have h2r_ge4 : 4 ≤ 2 ^ r := by
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h2]; exact Nat.pow_le_pow_right (by decide) hr_ge2
  have hpow_split : 2 ^ (r - 1) = 2 ^ b * 2 ^ h := by
    rw [← pow_add]; congr 1; omega
  have hrb_eq : 2 ^ (r - b) = 2 * 2 ^ h := by
    rw [show r - b = h + 1 by omega, pow_succ']
  let S_end : Finset ℕ := {0, 2 ^ (r - 1) - 1}
  let S_m : ℕ → Finset ℕ := fun m =>
    ((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u)).biUnion
      (fun u => (Finset.range (2 ^ h)).image (fun rem => (u - 2 ^ b) * 2 ^ h + rem))
  let Cover : Finset ℕ := S_end ∪ (Finset.Icc 2 M).biUnion S_m
  have hsub : (Finset.range (2 ^ (r - 1))).filter (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1)) ⊆ Cover := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk_lt, hnot⟩
    by_cases hk0 : k = 0
    · exact Finset.mem_union_left _ (by simp [S_end, hk0])
    by_cases hklast : k = 2 ^ (r - 1) - 1
    · exact Finset.mem_union_left _ (by simp [S_end, hklast])
    -- Otherwise 2^r + 1 < a < 2^(r+1) - 1, so m = 1 is empty; cycle must have 2 ≤ K_min ≤ M
    unfold NoAxbCyclesUpTo at hnot
    push Not at hnot
    rcases hnot with ⟨s, hs, l, C, hK1, hKM, _⟩
    let a := 2 ^ r + 2 * k + 1
    have ha3 : 3 ≤ a := by dsimp [a]; omega
    have ha_odd : a % 2 = 1 := by
      have h2r_ev : 2 ^ r % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [ht, pow_succ']; omega
      dsimp [a]; omega
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hs C
    have hKm_le : K_min ≤ M := le_trans (Nat.le_of_dvd (by omega) hdvd) hKM
    have hKm2 : 2 ≤ K_min := by
      by_contra hlt2
      have hKm_eq1 : K_min = 1 := by omega
      subst hKm_eq1
      have h2r_eq2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [ht, pow_succ']; simp
      have h2r1 : 2 ^ (r + 1) = 2 ^ r + 2 * 2 ^ (r - 1) := by rw [pow_succ']; omega
      have h2rm1_ge2 : 2 ≤ 2 ^ (r - 1) := by omega
      have hk_le : k + 2 ≤ 2 ^ (r - 1) := by omega
      have ha_lo : 2 ^ r + 2 < a := by dsimp [a]; omega
      have ha_hi : a + 2 < 2 ^ (r + 1) := by dsimp [a]; omega
      exact param_k1_dyadic_empty (r := r) ha3 hs
        (by rcases hs with rfl | rfl <;> omega)
        (by rcases hs with rfl | rfl <;> omega) c
    let q_idx := k / 2 ^ h
    let rem := k % 2 ^ h
    let u := 2 ^ b + q_idx
    have hq_lt : q_idx < 2 ^ b := by
      dsimp [q_idx]
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) h), ← hpow_split]
      exact hk_lt
    have hu_mem : u ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)) := by
      rw [Finset.mem_Ico]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [pow_succ', two_mul]
      exact Nat.add_lt_add_left hq_lt (2 ^ b)
    have hu_bad : ¬ dyadicSlotGood K_min b u := by
      intro hgood
      have hdiv := Nat.div_add_mod k (2 ^ h)
      have hrem_lt : rem < 2 ^ h := Nat.mod_lt k (pow_pos (by decide) h)
      have h2r_eq : 2 ^ b * 2 ^ (r - b) = 2 ^ r := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hlo_a : u * 2 ^ (r - b) < a := by
        have h1 : u * 2 ^ (r - b) = 2 ^ r + 2 * (q_idx * 2 ^ h) := by
          dsimp [u]; rw [add_mul, h2r_eq, hrb_eq]; ring
        have h2 : q_idx * 2 ^ h ≤ k := by dsimp [q_idx]; rw [mul_comm]; omega
        dsimp [a]; omega
      have hhi_a : a < (u + 1) * 2 ^ (r - b) := by
        have h1 : (u + 1) * 2 ^ (r - b) = 2 ^ r + 2 * (q_idx * 2 ^ h + 2 ^ h) := by
          dsimp [u]; rw [add_assoc, add_mul, h2r_eq, hrb_eq]; ring
        have h2 : k < q_idx * 2 ^ h + 2 ^ h := by dsimp [q_idx, rem] at *; rw [mul_comm]; omega
        dsimp [a]; omega
      exact param_universal_dyadic_slot_empty hKm2 (by omega) ha3 hs hgood hlo_a hhi_a c
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨K_min, Finset.mem_Icc.mpr ⟨hKm2, hKm_le⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_filter.mpr ⟨hu_mem, hu_bad⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨rem, Finset.mem_range.mpr (Nat.mod_lt k (pow_pos (by decide) h)), ?_⟩
    have hdiv := Nat.div_add_mod k (2 ^ h)
    dsimp [u, q_idx, rem]; rw [Nat.add_sub_cancel_left, mul_comm]; exact hdiv
  have hcard_end : S_end.card ≤ 2 := Finset.card_le_two
  have hcard_Sm : ∀ m ∈ Finset.Icc 2 M, (S_m m).card ≤ (m - 1) * 2 ^ h := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    calc (S_m m).card
        ≤ ∑ u ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u),
            ((Finset.range (2 ^ h)).image (fun rem => (u - 2 ^ b) * 2 ^ h + rem)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u), 2 ^ h := by
          apply Finset.sum_le_sum; intro u _
          exact le_trans Finset.card_image_le (by rw [Finset.card_range])
      _ = ((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => ¬ dyadicSlotGood m b u)).card * 2 ^ h := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (m - 1) * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) (param_universal_octave_bad_slots_le m b hm2)
  have hsum_m : (∑ m ∈ Finset.Icc 2 M, (m - 1)) = M * (M - 1) / 2 := by
    clear hsub hcard_Sm S_m Cover
    induction M with
    | zero => simp
    | succ M ih =>
      by_cases hM0 : M = 0
      · subst hM0; simp
      · have hM1 : 1 ≤ M := by omega
        have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hdiv_eq : (M + 1) * M / 2 = M * (M - 1) / 2 + M := by
          have h2 : M * (M - 1) % 2 = 0 := by
            rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · rw [show (t + t) * (t + t - 1) = 2 * (t * (t + t - 1)) by ring]; exact Nat.mul_mod_right 2 _
            · rw [show (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) by
                rw [Nat.add_sub_cancel]; ring]; exact Nat.mul_mod_right 2 _
          have hmul : (M + 1) * M = M * (M - 1) + 2 * M := by
            zify [hM1]; ring
          omega
        simpa [Nat.add_sub_cancel, add_comm] using hdiv_eq.symm
  have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  calc ((Finset.range (2 ^ (r - 1))).filter (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card
      ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ S_end.card + ((Finset.Icc 2 M).biUnion S_m).card := Finset.card_union_le _ _
    _ ≤ 2 + ∑ m ∈ Finset.Icc 2 M, (S_m m).card := Nat.add_le_add hcard_end Finset.card_biUnion_le
    _ ≤ 2 + ∑ m ∈ Finset.Icc 2 M, (m - 1) * 2 ^ h := Nat.add_le_add_left (Finset.sum_le_sum hcard_Sm) 2
    _ = 2 + (∑ m ∈ Finset.Icc 2 M, (m - 1)) * 2 ^ h := by rw [← Finset.sum_mul]
    _ = 2 + (M * (M - 1) / 2) * 2 ^ h := by rw [hsum_m]
    _ ≤ 2 * 2 ^ h + (M * (M - 1) / 2) * 2 ^ h := by nlinarith
    _ = (M * (M - 1) / 2 + 2) * 2 ^ h := by ring

open scoped Classical in
/-- **Universal `100%`-Asymptotic Dyadic-Octave Density-1 Theorem (`∀ M ≥ 1`, ZERO PNT)**:
For EVERY `M ≥ 1`, as `r → ∞`, the fraction of odd integers in `[2^r, 2^(r + 1))` having ZERO
`AxbMCycle` of ANY length `1 ≤ C.K ≤ M` (not even `{1}`) for BOTH `ax + 1` and `ax - 1` converges to `1`! -/
theorem param_universal_octave_density_tendsto_one (M : ℕ) :
    Filter.Tendsto
      (fun r : ℕ =>
        (((Finset.range (2 ^ (r - 1))).filter
          (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) / (2 ^ (r - 1) : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := M * (M - 1) / 2 + 2
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  obtain ⟨b0, hb0⟩ := exists_nat_gt ((C : ℝ) / ε)
  let b := max 1 b0
  have hb1 : 1 ≤ b := le_max_left 1 b0
  have h2b_gt : (C : ℝ) / ε < (2 ^ b : ℝ) := by
    have hlt : (b : ℝ) < (2 ^ b : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := b)
    have hle : (b0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_right 1 b0
    linarith
  have hratio : (C : ℝ) / (2 ^ b : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (C : ℝ) < (2 ^ b : ℝ) * ε := (div_lt_iff₀ hε).mp h2b_gt
    linarith
  refine ⟨b + 1, fun r hr => ?_⟩
  have hbad := param_universal_bounded_K_octave_bad_le M b r hb1 hr
  have hsum := filter_card_add_neg_loc (Finset.range (2 ^ (r - 1)))
    (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))
  rw [Finset.card_range] at hsum
  have hgood_le : ((Finset.range (2 ^ (r - 1))).filter (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card ≤
      2 ^ (r - 1) := by omega
  have hpow_eq : (2 ^ (r - 1) : ℝ) = (2 ^ b : ℝ) * (2 ^ (r - b - 1) : ℝ) := by
    have : 2 ^ (r - 1) = 2 ^ b * 2 ^ (r - b - 1) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (2 ^ (r - 1) : ℝ) := by positivity
  rw [Real.dist_eq, abs_of_nonpos]
  · have hdiff : (1 : ℝ) - (((Finset.range (2 ^ (r - 1))).filter
        (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) / (2 ^ (r - 1) : ℝ) =
        (((Finset.range (2 ^ (r - 1))).filter
          (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) / (2 ^ (r - 1) : ℝ) := by
      have hsum_r : (((Finset.range (2 ^ (r - 1))).filter
          (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) +
          (((Finset.range (2 ^ (r - 1))).filter
          (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) = (2 ^ (r - 1) : ℝ) := by
        exact_mod_cast hsum
      field_simp [hden_pos.ne']
      linarith
    have hbad_r : (((Finset.range (2 ^ (r - 1))).filter
        (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) ≤
        (C : ℝ) * (2 ^ (r - b - 1) : ℝ) := by exact_mod_cast hbad
    have hbound : (((Finset.range (2 ^ (r - 1))).filter
        (fun k => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) / (2 ^ (r - 1) : ℝ) ≤
        (C : ℝ) / (2 ^ b : ℝ) := by
      rw [hpow_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2b_nn : (0 : ℝ) ≤ 2 ^ b := by positivity
      have hmul := mul_le_mul_of_nonneg_right hbad_r h2b_nn
      linarith
    linarith
  · have hle_r : (((Finset.range (2 ^ (r - 1))).filter
        (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) ≤ (2 ^ (r - 1) : ℝ) := by
      exact_mod_cast hgood_le
    rw [sub_nonpos, div_le_one hden_pos]; exact hle_r

open scoped Classical in
/-- **UNIVERSAL `100%` CESÀRO NATURAL DENSITY-1 THEOREM (`∀ M ≥ 1`, ZERO PNT, ZERO BAKER)**:
For EVERY cycle-length bound `M ≥ 1`, asymptotically **`100%` (natural density `1`)** of ALL odd
multipliers `a = 2 * k + 3 ≥ 3` have **ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ M` (not even `{1}`!)**
for **BOTH** `ax + 1` AND `ax - 1`! -/
theorem param_universal_natural_density_one (M : ℕ) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := M * (M - 1) / 2 + 2
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  obtain ⟨b0, hb0⟩ := exists_nat_gt (4 * (C : ℝ) / ε)
  let b := max 1 b0
  have hb1 : 1 ≤ b := le_max_left 1 b0
  have h2b_gt : 4 * (C : ℝ) / ε < (2 ^ b : ℝ) := by
    have hlt : (b : ℝ) < (2 ^ b : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := b)
    have hle : (b0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_right 1 b0
    linarith
  have hC_div_2b : (C : ℝ) / (2 ^ b : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 4 * (C : ℝ) < (2 ^ b : ℝ) * ε := (div_lt_iff₀ hε).mp h2b_gt
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (2 ^ b : ℝ) / ε)
  refine ⟨max 3 N0, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 N0) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let R := Nat.log 2 (2 * N + 3)
  let BadN := (Finset.range N).filter (fun k => ¬ NoAxbCyclesUpTo M (2 * k + 3))
  let Small : Finset ℕ := Finset.range (2 ^ b)
  let OctBad : ℕ → Finset ℕ := fun r =>
    ((Finset.range (2 ^ (r - 1))).filter (fun j => ¬ NoAxbCyclesUpTo M (2 ^ r + 2 * j + 1))).image
      (fun j => (2 ^ r + 2 * j + 1 - 3) / 2)
  have hsub : BadN ⊆ Small ∪ (Finset.Icc (b + 1) R).biUnion OctBad := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    by_cases hsm : k < 2 ^ b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsm)
    · apply Finset.mem_union_right
      let a := 2 * k + 3
      let r := Nat.log 2 a
      have ha_ge : 2 ^ (b + 1) ≤ a := by rw [pow_succ']; dsimp [a]; omega
      have hr_lo : b + 1 ≤ r := Nat.le_log_of_pow_le (by decide) ha_ge
      have hr_hi : r ≤ R := Nat.log_mono_right (show a ≤ 2 * N + 3 by dsimp [a]; omega)
      have h2r_le : 2 ^ r ≤ a := Nat.pow_log_le_self 2 (by dsimp [a]; omega)
      have ha_lt : a < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have h2r_ev : 2 ^ r % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [ht, pow_succ']; exact Nat.mul_mod_right 2 _
      have h2r_split : 2 ^ (r + 1) = 2 ^ r + 2 * 2 ^ (r - 1) := by
        have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
          rw [ht, pow_succ']; simp
        rw [pow_succ']; omega
      let j := (a - 2 ^ r - 1) / 2
      have hj_eq : 2 ^ r + 2 * j + 1 = a := by dsimp [j, a]; omega
      have hj_lt : j < 2 ^ (r - 1) := by omega
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, ?_⟩
      · rwa [hj_eq]
      · rw [hj_eq]; dsimp [a]; omega
  have hbad_card : BadN.card ≤ 2 ^ b + C * 2 ^ (R - b) := by
    have hsum_pow : (∑ r ∈ Finset.Icc (b + 1) R, 2 ^ (r - b - 1)) ≤ 2 ^ (R - b) := by
      have hshift : (∑ r ∈ Finset.Icc (b + 1) R, 2 ^ (r - b - 1)) = ∑ t ∈ Finset.range (R - b), 2 ^ t := by
        apply Finset.sum_bij (fun r _ => r - b - 1)
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_Icc] at hr1 hr2; omega
        · intro t ht; rw [Finset.mem_range] at ht
          refine ⟨t + b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hgeom : ∀ n : ℕ, (∑ t ∈ Finset.range n, 2 ^ t) + 1 = 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have := hgeom (R - b); omega
    calc BadN.card
        ≤ (Small ∪ (Finset.Icc (b + 1) R).biUnion OctBad).card := Finset.card_le_card hsub
      _ ≤ Small.card + ((Finset.Icc (b + 1) R).biUnion OctBad).card := Finset.card_union_le _ _
      _ ≤ 2 ^ b + ∑ r ∈ Finset.Icc (b + 1) R, (OctBad r).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ 2 ^ b + ∑ r ∈ Finset.Icc (b + 1) R, C * 2 ^ (r - b - 1) := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum; intro r hr
          have hr_lo := (Finset.mem_Icc.mp hr).1
          exact le_trans Finset.card_image_le (param_universal_bounded_K_octave_bad_le M b r hb1 hr_lo)
      _ = 2 ^ b + C * ∑ r ∈ Finset.Icc (b + 1) R, 2 ^ (r - b - 1) := by rw [← Finset.mul_sum]
      _ ≤ 2 ^ b + C * 2 ^ (R - b) := Nat.add_le_add_left (Nat.mul_le_mul_left C hsum_pow) _
  have hbad_div_lt : (BadN.card : ℝ) / (N : ℝ) < ε := by
    have h2b_div : (2 ^ b : ℝ) / (N : ℝ) < ε / 4 := by
      rw [div_lt_iff₀ hN_pos]
      have hN_gt : 4 * (2 ^ b : ℝ) / ε < (N : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_right 3 N0) hN)
      have h1 : 4 * (2 ^ b : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
      linarith
    by_cases hRb : b ≤ R
    · have h2R_eq : (2 ^ (R - b) : ℝ) = (2 ^ R : ℝ) / (2 ^ b : ℝ) := by
        rw [eq_div_iff (by positivity)]
        have : 2 ^ (R - b) * 2 ^ b = 2 ^ R := by rw [← pow_add, Nat.sub_add_cancel hRb]
        exact_mod_cast this
      have h2R_le : (2 ^ R : ℝ) ≤ (2 * N + 3 : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (show 2 * N + 3 ≠ 0 by omega)
      have h2N3_le : (2 * N + 3 : ℝ) ≤ 3 * (N : ℝ) := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        linarith
      have hterm2 : (C : ℝ) * (2 ^ (R - b) : ℝ) / (N : ℝ) < 3 * ε / 4 := by
        rw [h2R_eq]
        have h1 : (C : ℝ) * ((2 ^ R : ℝ) / (2 ^ b : ℝ)) / (N : ℝ) =
            ((C : ℝ) / (2 ^ b : ℝ)) * ((2 ^ R : ℝ) / (N : ℝ)) := by ring
        rw [h1]
        have h2 : (2 ^ R : ℝ) / (N : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hN_pos]; linarith
        have hpos1 : (0 : ℝ) ≤ (C : ℝ) / (2 ^ b : ℝ) := by positivity
        have hpos2 : (0 : ℝ) ≤ (2 ^ R : ℝ) / (N : ℝ) := by positivity
        nlinarith
      have hbad_r : (BadN.card : ℝ) ≤ (2 ^ b : ℝ) + (C : ℝ) * (2 ^ (R - b) : ℝ) := by
        exact_mod_cast hbad_card
      calc (BadN.card : ℝ) / (N : ℝ)
          ≤ ((2 ^ b : ℝ) + (C : ℝ) * (2 ^ (R - b) : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hbad_r hN_pos.le
        _ = (2 ^ b : ℝ) / (N : ℝ) + (C : ℝ) * (2 ^ (R - b) : ℝ) / (N : ℝ) := add_div _ _ _
        _ < ε / 4 + 3 * ε / 4 := add_lt_add h2b_div hterm2
        _ = ε := by ring
    · have hempty : Finset.Icc (b + 1) R = ∅ := Finset.Icc_eq_empty (by omega)
      have hle_2b : BadN.card ≤ 2 ^ b := by
        rw [hempty, Finset.biUnion_empty, Finset.union_empty] at hsub
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
      have hbad_r : (BadN.card : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast hle_2b
      calc (BadN.card : ℝ) / (N : ℝ) ≤ (2 ^ b : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hbad_r hN_pos.le
        _ < ε / 4 := h2b_div
        _ < ε := by linarith
  have hsum := filter_card_add_neg_loc (Finset.range N) (fun k => NoAxbCyclesUpTo M (2 * k + 3))
  rw [Finset.card_range] at hsum
  have hgood_le : ((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card ≤ N := by omega
  rw [Real.dist_eq, abs_of_nonpos]
  · have hdiff : (1 : ℝ) - (((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card : ℝ) / (N : ℝ) =
        (BadN.card : ℝ) / (N : ℝ) := by
      have hsum_r : (((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card : ℝ) +
          (BadN.card : ℝ) = (N : ℝ) := by exact_mod_cast hsum
      field_simp [hN_pos.ne']
      linarith
    linarith
  · have hle_r : (((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hgood_le
    rw [sub_nonpos, div_le_one hN_pos]; exact hle_r

/-- **Explicit `[IM3B]` Verified Universal Octave Ratios**:
Instant corollaries of `param_universal_octave_good_slots_ge`:
- `m = 3, b = 5`: `≥ 30/32 (93.75%)` of EVERY octave `r ≥ 6`,
- `m = 4, b = 6`: `≥ 61/64 (95.31%)` of EVERY octave `r ≥ 7`,
- `m = 5, b = 6`: `≥ 60/64 (93.75%)` of EVERY octave `r ≥ 7`,
- `m = 6, b = 6`: `≥ 59/64 (92.19%)` of EVERY octave `r ≥ 7`,
- `m = 10, b = 7`: `≥ 119/128 (92.97%)` of EVERY octave `r ≥ 8`! -/
theorem param_universal_concrete_octave_ratios :
    30 ≤ ((Finset.Ico (2 ^ 5) (2 ^ 6)).filter (fun u => dyadicSlotGood 3 5 u)).card ∧
    61 ≤ ((Finset.Ico (2 ^ 6) (2 ^ 7)).filter (fun u => dyadicSlotGood 4 6 u)).card ∧
    60 ≤ ((Finset.Ico (2 ^ 6) (2 ^ 7)).filter (fun u => dyadicSlotGood 5 6 u)).card ∧
    59 ≤ ((Finset.Ico (2 ^ 6) (2 ^ 7)).filter (fun u => dyadicSlotGood 6 6 u)).card ∧
    119 ≤ ((Finset.Ico (2 ^ 7) (2 ^ 8)).filter (fun u => dyadicSlotGood 10 7 u)).card :=
  ⟨param_universal_octave_good_slots_ge 3 5 (by decide),
   param_universal_octave_good_slots_ge 4 6 (by decide),
   param_universal_octave_good_slots_ge 5 6 (by decide),
   param_universal_octave_good_slots_ge 6 6 (by decide),
   param_universal_octave_good_slots_ge 10 7 (by decide)⟩

end UniversalDensityOne

/-! ## §3. Sharp Distinct-Element `m = 5` (`{1, 3, 5, 7, 9}` `945`-Factor) Theorem (`[IM3B]`) -/

section SharpMFiveNineFortyFive

/-- **Sharp Distinct-Element (`{1, 3, 5, 7, 9}` `945`-Factor) `m = 5` `ax + 1` Exclusion (`[IM3B]`)**:
If `2^(K - 1) ≤ a^5` and `(a+1)(3a+1)(5a+1)(7a+1)(9a+1) < 945 * 2^K`, then `ax + 1` has ZERO `5`-cycles! -/
theorem param_m5_distinct_945_plus_empty {a K : ℕ} (_ha : 3 ≤ a) (hK : 1 ≤ K)
    (hlo : 2 ^ (K - 1) ≤ a ^ 5)
    (hhi : (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (9 * a + 1) < 945 * 2 ^ K)
    (c : SyrOddCycleAny a 1 5) : False := by
  have hprod := param_general_distinct_double_factorial_plus c
  have h945 : (∏ i : Fin 5, (2 * i.1 + 1)) = 945 := by decide
  have hrhs : (∏ i : Fin 5, ((2 * i.1 + 1) * a + 1)) =
      (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (9 * a + 1) := by
    rw [Fin.prod_univ_five]
    change ((2 * 0 + 1) * a + 1) * ((2 * 1 + 1) * a + 1) * ((2 * 2 + 1) * a + 1) *
      ((2 * 3 + 1) * a + 1) * ((2 * 4 + 1) * a + 1) = _
    ring
  rw [h945, hrhs] at hprod
  have hpeq := syrOddCycleAny_prod_eq_plus c
  have hpx_pos : 0 < ∏ i : Fin 5, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have ha_pow : a ^ 5 = ∏ _i : Fin 5, a := by simp
  have haS_mul : a ^ 5 * (∏ i : Fin 5, c.x i) < 2 ^ sSumAny c 5 * (∏ i : Fin 5, c.x i) := by
    rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
    exact nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.le_succ _)
      (fun i _ => Nat.succ_pos _) ⟨⟨0, by decide⟩, Finset.mem_univ _, Nat.lt_succ_self _⟩
  have haS : a ^ 5 < 2 ^ sSumAny c 5 := Nat.lt_of_mul_lt_mul_right haS_mul
  have hK_le_S : K ≤ sSumAny c 5 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hlo haS)
    omega
  have h2K : 2 ^ K ≤ 2 ^ sSumAny c 5 := Nat.pow_le_pow_right (by decide) hK_le_S
  have h945_le : 945 * 2 ^ K ≤ 945 * 2 ^ sSumAny c 5 := Nat.mul_le_mul_left 945 h2K
  omega

/-- **Sharp Distinct-Element (`{1, 3, 5, 7, 9}` `945`-Factor) `m = 5` `ax - 1` Exclusion (`[IM3B]`)**:
If `945 * 2^(K - 1) < (a-1)(3a-1)(5a-1)(7a-1)(9a-1)` and `a^5 ≤ 2^K`, then `ax - 1` has ZERO `5`-cycles! -/
theorem param_m5_distinct_945_minus_empty {a K : ℕ} (ha : 3 ≤ a) (hK : 1 ≤ K)
    (hlo : 945 * 2 ^ (K - 1) < (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (9 * a - 1))
    (hhi : a ^ 5 ≤ 2 ^ K)
    (c : SyrOddCycleAny a (-1) 5) : False := by
  have hprod := param_general_distinct_double_factorial_minus (by omega) c
  have h945 : (∏ i : Fin 5, (2 * i.1 + 1)) = 945 := by decide
  have hlhs : (∏ i : Fin 5, ((2 * i.1 + 1) * a - 1)) =
      (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (9 * a - 1) := by
    rw [Fin.prod_univ_five]
    change ((2 * 0 + 1) * a - 1) * ((2 * 1 + 1) * a - 1) * ((2 * 2 + 1) * a - 1) *
      ((2 * 3 + 1) * a - 1) * ((2 * 4 + 1) * a - 1) = _
    simp only [mul_zero, zero_add, one_mul, show 2 * 1 + 1 = 3 by rfl, show 2 * 2 + 1 = 5 by rfl,
      show 2 * 3 + 1 = 7 by rfl, show 2 * 4 + 1 = 9 by rfl]
  rw [h945, hlhs] at hprod
  have hpeq := syrOddCycleAny_prod_eq_minus (by omega) c
  have hpx_pos : 0 < ∏ i : Fin 5, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have ha_pow : a ^ 5 = ∏ _i : Fin 5, a := by simp
  have hSa_mul : 2 ^ sSumAny c 5 * (∏ i : Fin 5, c.x i) < a ^ 5 * (∏ i : Fin 5, c.x i) := by
    rw [hpeq, ha_pow, ← Finset.prod_mul_distrib]
    refine nat_finset_prod_lt_prod Finset.univ _ _ (fun i _ => Nat.sub_le _ _)
      (fun i _ => Nat.mul_pos (by omega) (c.hx_pos i)) ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
    have hax : 1 ≤ a * c.x ⟨0, by decide⟩ := Nat.mul_pos (by omega) (c.hx_pos ⟨0, by decide⟩)
    omega
  have hSa : 2 ^ sSumAny c 5 < a ^ 5 := Nat.lt_of_mul_lt_mul_right hSa_mul
  have hS_le : sSumAny c 5 ≤ K - 1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hSa hhi)
    omega
  have h2S : 2 ^ sSumAny c 5 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hS_le
  have h945_le : 945 * 2 ^ sSumAny c 5 ≤ 945 * 2 ^ (K - 1) := Nat.mul_le_mul_left 945 h2S
  omega

/-- Sharp `945`-factor distinct-element pure-`ℕ` `m = 5` `ax + 1` predicate (`[IM3B]`). -/
def checkM5GapPlus945 (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 5)).1
  decide (1 ≤ K ∧ 2 ^ (K - 1) ≤ a ^ 5 ∧
    (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (9 * a + 1) < 945 * 2 ^ K)

/-- Sharp `945`-factor distinct-element pure-`ℕ` `m = 5` `ax - 1` predicate (`[IM3B]`). -/
def checkM5GapMinus945 (a : ℕ) : Bool :=
  let K := (ceilLog2Fast (a ^ 5)).1
  decide (1 ≤ K ∧
    945 * 2 ^ (K - 1) < (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (9 * a - 1) ∧
    a ^ 5 ≤ 2 ^ K)

theorem checkM5GapPlus945_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM5GapPlus945 a = true) :
    SyrOddCycleAny a 1 5 → False := by
  unfold checkM5GapPlus945 at hok; simp only [decide_eq_true_eq] at hok
  exact param_m5_distinct_945_plus_empty ha hok.1 hok.2.1 hok.2.2

theorem checkM5GapMinus945_sound {a : ℕ} (ha : 3 ≤ a) (hok : checkM5GapMinus945 a = true) :
    SyrOddCycleAny a (-1) 5 → False := by
  unfold checkM5GapMinus945 at hok; simp only [decide_eq_true_eq] at hok
  exact param_m5_distinct_945_minus_empty ha hok.1 hok.2.1 hok.2.2

private def countTree5 (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, base => if f base then 1 else 0
  | d + 1, base => countTree5 f d base + countTree5 f d (base + 2 ^ d)

private lemma length_filter_range_add_loc (p : ℕ → Bool) (m n : ℕ) :
    ((List.range (m + n)).filter p).length =
      ((List.range m).filter p).length + ((List.range n).filter (fun j => p (m + j))).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]; rfl

private lemma length_filter_range_all_false_loc (p : ℕ → Bool) (n : ℕ) (h : ∀ j < n, p j = false) :
    ((List.range n).filter p).length = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
        ih (fun j hj => h j (by omega)), List.filter_cons, h n (Nat.lt_succ_self n)]
    rfl

private lemma countTree5_eq_length_filter (f : ℕ → Bool) :
    ∀ d base : ℕ, countTree5 f d base = ((List.range (2 ^ d)).filter (fun j => f (base + j))).length := by
  intro d; induction d with
  | zero =>
    intro base
    simp only [countTree5, pow_zero, List.range_one, List.filter_cons, List.filter_nil, add_zero]
    cases f base <;> rfl
  | succ d ih =>
    intro base; unfold countTree5; rw [ih base, ih (base + 2 ^ d)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, length_filter_range_add_loc (fun j => f (base + j)) (2 ^ d) (2 ^ d)]
    congr 2; ext j; simp [Nat.add_assoc]

private lemma countTree5_10_999 (p : ℕ → Bool) :
    countTree5 (fun j => decide (j < 999) && p (2 * j + 5)) 10 0 =
      (((List.range 999).map (fun j => 2 * j + 5)).filter p).length := by
  rw [countTree5_eq_length_filter]
  have h1024 : (2 : ℕ) ^ 10 = 999 + 25 := by decide
  rw [h1024, length_filter_range_add_loc]
  have htail : ((List.range 25).filter (fun j => decide (0 + (999 + j) < 999) && p (2 * (0 + (999 + j)) + 5))).length = 0 := by
    apply length_filter_range_all_false_loc; intro j _; simp
  rw [htail, add_zero]
  have hhead : ((List.range 999).filter (fun j => decide (0 + j < 999) && p (2 * (0 + j) + 5))) =
      (List.range 999).filter (fun j => p (2 * j + 5)) := by
    apply List.filter_congr; intro j hj; have hlt : j < 999 := List.mem_range.mp hj; simp [hlt]
  rw [hhead, List.filter_map, List.length_map]; rfl

private lemma m5_plus945_cnt_993 :
    countTree5 (fun j => decide (j < 999) && checkM5GapPlus945 (2 * j + 5)) 10 0 = 993 := by decide

private lemma m5_minus945_cnt_994 :
    countTree5 (fun j => decide (j < 999) && checkM5GapMinus945 (2 * j + 5)) 10 0 = 994 := by decide

/-- **Sharp `[IM3B]` `[5..2,001]` Distinct-Element (`945`-Factor) `m = 5` Corollary (`99.40%` & `99.50%`)**:
The 1-line distinct-element pure-`ℕ` criterion eliminates **`993/999 (99.40%)`** of `ax + 1` and
**`994/999 (99.50%)`** of `ax - 1` across `[5..2,001]` with ZERO orbit tracing! -/
theorem param_m5_5_to_2001_distinct_945_corollaries :
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapPlus945).length = 993 ∧
    (((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapMinus945).length = 994 ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapPlus945, SyrOddCycleAny a 1 5 → False) ∧
    (∀ a ∈ ((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapMinus945, SyrOddCycleAny a (-1) 5 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← countTree5_10_999, m5_plus945_cnt_993]
  · rw [← countTree5_10_999, m5_minus945_cnt_994]
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM5GapPlus945_sound (by omega) hok
  · intro a ha; rw [List.mem_filter, List.mem_map] at ha; rcases ha with ⟨⟨j, _, rfl⟩, hok⟩
    exact checkM5GapMinus945_sound (by omega) hok

end SharpMFiveNineFortyFive

/-! ## §4. Master Capstone Theorem -/

section Wave3AMaster

open scoped Classical in
/-- **Master Capstone (`[IM3B]` Universal `100%` Natural-Density-1 Cycle Exclusion `∀ M ≥ 1` + Universal `(2m-1)!!` Distinct-Element Bounds + Sharp `m = 5` `945`-Factor, ZERO PNT)**:
Unifies:
1. Universal pure-`ℕ` dyadic slot exclusion (`∀ m ≥ 2, ∀ b ≥ 1, ∀ r ≥ b`) & exact `≤ m - 1` bad-slot bound;
2. **Universal `100%`-Asymptotic Dyadic-Octave Density-1 AND Full Cesàro Natural-Density-1 Theorems (`∀ M ≥ 1`, `Filter.Tendsto → 1`)**: for EVERY fixed bound `M ≥ 1`, density `1` of all odd multipliers `a ≥ 3` have ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ M` (not even `{1}`) for BOTH `ax + 1` and `ax - 1`!;
3. Concrete verified `[IM3B]` octave ratios (`30/32`, `61/64`, `60/64`, `59/64`, `119/128`) & sharp `m = 5` `945`-factor (`993/999 = 99.40%` `ax + 1` & `994/999 = 99.50%` `ax - 1` on `[5..2,001]`). -/
theorem universal_density_one_all_length_cycles_and_m5_945_master :
    (∀ m b : ℕ, 2 ≤ m →
      2 ^ b - (m - 1) ≤ ((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun u => dyadicSlotGood m b u)).card) ∧
    (∀ M : ℕ, Filter.Tendsto
      (fun r : ℕ =>
        (((Finset.range (2 ^ (r - 1))).filter
          (fun k => NoAxbCyclesUpTo M (2 ^ r + 2 * k + 1))).card : ℝ) / (2 ^ (r - 1) : ℝ))
      Filter.atTop (nhds 1)) ∧
    (∀ M : ℕ, Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesUpTo M (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1)) ∧
    ((((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapPlus945).length = 993 ∧
     (((List.range 999).map (fun j => 2 * j + 5)).filter checkM5GapMinus945).length = 994) :=
  ⟨param_universal_octave_good_slots_ge,
   param_universal_octave_density_tendsto_one,
   param_universal_natural_density_one,
   ⟨param_m5_5_to_2001_distinct_945_corollaries.1, param_m5_5_to_2001_distinct_945_corollaries.2.1⟩⟩

end Wave3AMaster

end UniversalDensityOneAllLengthCyclesAndMFiveNineFortyFiveZeroPNT

end
