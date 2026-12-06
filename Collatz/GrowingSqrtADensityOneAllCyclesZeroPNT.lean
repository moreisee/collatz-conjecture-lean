module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Growing-Length `a^(1/2 - ε)` Simultaneous `100%` Natural-Density-1 Cycle Exclusion (`[IN3A]`, `ZERO` PNT, `ZERO` Baker)

Pure-`ℕ` / elementary formalization depending ONLY on committed `HEAD == 92723d5` with **ZERO** Baker/Rhin/PNT
hypotheses and **ZERO** option overrides, upgrading fixed-`M` natural density `1` all the way to **GROWING**
cycle-length ceilings `M(a) = o(√a)` simultaneously across ALL lengths `1 ≤ C.K ≤ a^(1/2 - ε)` for **BOTH**
`ax + 1` AND `ax - 1` (not even `{1}`!):

1. **§1. 4-Line Pure-`ℕ` Octave Injection (`u^m < 2^(S - m) < (u + 1)^m`, `∀ r ≥ 1, ∀ m ≥ 2`)**:
   - `param_odd_octave_m_cycle_pow2_between`: For EVERY odd `a = 2u + 1 ≥ 3`, `m ≥ 2`, `s ∈ {±1}`, and
     primitive `m`-cycle `c : SyrOddCycleAny (2u + 1) s m`, **`u^m < 2^(sSumAny c m - m) < (u + 1)^m`**.
   - `param_octave_m_cycle_bad_card_le`: Across ALL `2^(r - 1)` odd integers `a = 2u + 1 ∈ [2^r, 2^(r + 1))`,
     **AT MOST `m - 1`** odd integers can have a primitive `m`-cycle (for `ax + 1` OR `ax - 1`)!
   - `param_octave_prim_cycles_upto_bad_card_le`: Across ALL `2^(r - 1)` odd integers in `[2^r, 2^(r + 1))`,
     **AT MOST `M * (M - 1) / 2`** can have ANY primitive cycle of length `2 ≤ m ≤ M`!
   - `param_octave_all_cycles_upto_bad_card_le`: Across ALL `2^(r - 1)` odd integers in `[2^r, 2^(r + 1))`
     (`r ≥ 2`), **AT MOST `M * (M - 1) / 2 + 2`** can have ANY `AxbMCycle` of length `1 ≤ C.K ≤ M` (even `{1}`)!
2. **§2. Universal Monotone Growing-`M(a)` Prefix Bound & Explicit Pure-`ℕ` Cube-Root / `p`-th Root Density-1**:
   - `param_prefix_growing_bad_card_le`: For EVERY monotone `f : ℕ → ℕ` and EVERY `N ≥ 1` (`R := Nat.log 2 (2*N + 1)`),
     `#{k < N | ¬ NoAxbCyclesUpToGrowing (f (2k + 3)) (2k + 3)} ≤ 1 + ∑ r ∈ Icc 2 R, (f (2^(r + 1)) * (f (2^(r + 1)) - 1) / 2 + 2)`.
   - `param_cube_root_explicit_bad_le` & `param_cube_root_natural_density_one`: Explicit pure-`ℕ` error bound
     `bad(N) ≤ 1 + 2 * R + 8 * 4 ^ (R / 3)` (`O(N^(2/3))` bad, **`O(N^(-1/3))` density error**) and full
     Cesàro **`Filter.Tendsto → 1`** for **ALL `1 ≤ C.K` with `C.K ^ 3 ≤ a`** simultaneously!
   - `param_critical_sqrt_octave_density_ge`: Even at the **critical `√(a / D)` threshold** (`C.K^2 * D ≤ a`),
     at least `(1 - 2 / D) - 4 / 2^r` of every octave `r ≥ 2` is 100% cycle-free!
3. **§3. ULTIMATE `a^(1/2 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREM (`∀ ε > 0`, `O(N^(-2ε))` ERROR)**:
   - `param_sub_sqrt_quantitative_error`: For EVERY `0 < ε < 1/2`, explicit `O(N^(-2ε))` quantitative density error!
   - `param_sub_sqrt_natural_density_one`: For EVERY `ε > 0`, asymptotically **`100%` (natural density `1`)**
     of ALL odd integers `a ≥ 3` have **ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ a^(1/2 - ε)`** (not even `{1}`)
     for **BOTH** `ax + 1` AND `ax - 1`!
4. **§4. Concrete Exhaustive Octave Witness Certificates (`[IN3A]`) & Master Capstone**.
-/

@[expose] public section

namespace GrowingSqrtADensityOneAllCyclesZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-! ## §1. 4-Line Pure-`ℕ` Octave Injection (`u^m < 2^(S - m) < (u + 1)^m`) -/

section OctaveInjection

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

private lemma strict_sandwich_loc {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hm : 2 ≤ m) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b m) :
    (a - 1) ^ m < 2 ^ sSumAny c m ∧ 2 ^ sSumAny c m < (a + 1) ^ m := by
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

/-- **4-Line Pure-`ℕ` Odd-Multiplier Power-of-2 Sandwich (`[IN3A]`, `∀ u ≥ 1, ∀ m ≥ 2, BOTH ax ± 1`)**:
Every primitive `m`-cycle (`m ≥ 2`) of `(2u + 1)x + 1` OR `(2u + 1)x - 1` strictly satisfies
`m < sSumAny c m` and **`u ^ m < 2 ^ (sSumAny c m - m) < (u + 1) ^ m`**! -/
theorem param_odd_octave_m_cycle_pow2_between {u m : ℕ} {s : ℤ}
    (hu : 1 ≤ u) (hm : 2 ≤ m) (hs : s = 1 ∨ s = -1) (c : SyrOddCycleAny (2 * u + 1) s m) :
    m < sSumAny c m ∧ u ^ m < 2 ^ (sSumAny c m - m) ∧ 2 ^ (sSumAny c m - m) < (u + 1) ^ m := by
  obtain ⟨hlo, hhi⟩ := strict_sandwich_loc (a := 2 * u + 1) (by omega) hm hs c
  have hlo' : 2 ^ m * u ^ m < 2 ^ sSumAny c m := by
    have h1 : 2 * u + 1 - 1 = 2 * u := by omega
    rw [h1, mul_pow] at hlo; exact hlo
  have hhi' : 2 ^ sSumAny c m < 2 ^ m * (u + 1) ^ m := by
    have h1 : 2 * u + 1 + 1 = 2 * (u + 1) := by omega
    rw [h1, mul_pow] at hhi; exact hhi
  have h2m_lt : 2 ^ m < 2 ^ sSumAny c m := by
    have hu1 : 1 ≤ u ^ m := Nat.one_le_pow m u hu
    calc 2 ^ m = 2 ^ m * 1 := (mul_one _).symm
      _ ≤ 2 ^ m * u ^ m := Nat.mul_le_mul_left _ hu1
      _ < 2 ^ sSumAny c m := hlo'
  have hm_lt : m < sSumAny c m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2m_lt
  have hsplit : 2 ^ sSumAny c m = 2 ^ m * 2 ^ (sSumAny c m - m) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hm_lt)]
  rw [hsplit] at hlo' hhi'
  exact ⟨hm_lt, Nat.lt_of_mul_lt_mul_left hlo', Nat.lt_of_mul_lt_mul_left hhi'⟩

/-- Pure-`ℕ` predicate: odd integer `2u + 1` has some power of `2` strictly inside `(u^m, (u + 1)^m)`. -/
def hasPow2Between (m u : ℕ) : Prop :=
  ∃ e : ℕ, u ^ m < 2 ^ e ∧ 2 ^ e < (u + 1) ^ m

theorem hasPow2Between_iff_log (m u : ℕ) (hu : 1 ≤ u) :
    hasPow2Between m u ↔ 2 ^ (Nat.log 2 (u ^ m) + 1) < (u + 1) ^ m := by
  constructor
  · rintro ⟨e, hlo, hhi⟩
    have hlog : Nat.log 2 (u ^ m) < e := by
      have h1 : 2 ^ Nat.log 2 (u ^ m) ≤ u ^ m := Nat.pow_log_le_self 2 (Nat.ne_of_gt (pow_pos hu m))
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 hlo)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlog) hhi
  · intro hlt
    exact ⟨Nat.log 2 (u ^ m) + 1, Nat.lt_pow_succ_log_self (by decide) (u ^ m), hlt⟩

instance (m u : ℕ) : Decidable (hasPow2Between m u) := by
  by_cases hu : 1 ≤ u
  · exact decidable_of_iff (2 ^ (Nat.log 2 (u ^ m) + 1) < (u + 1) ^ m) (hasPow2Between_iff_log m u hu).symm
  · have hu0 : u = 0 := by omega
    subst hu0
    by_cases hm0 : m = 0
    · subst hm0
      exact isFalse (fun ⟨e, h1, h2⟩ => by omega)
    · exact isFalse (fun ⟨e, h1, h2⟩ => by
        rw [zero_add, one_pow] at h2
        have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
        omega)

/-- **Pure-`ℕ` Exact Per-`m` Octave Count Bound (`[IN3A]`, `∀ r ≥ 1, ∀ m ≥ 2`)**:
Among ALL `2^(r - 1)` odd integers `a = 2u + 1 ∈ [2^r, 2^(r + 1))` (`u ∈ [2^(r - 1), 2^r)`),
AT MOST `m - 1` satisfy `hasPow2Between m u`! -/
theorem param_octave_hasPow2Between_card_le (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m)).card ≤ m - 1 := by
  let S := (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m)
  let f : ℕ → ℕ := fun u => Nat.log 2 (u ^ m) + 1 - (m * (r - 1) + 1)
  have hmaps : Set.MapsTo f (S : Set ℕ) (Finset.range (m - 1) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu with ⟨⟨hulo, huhi⟩, hpow⟩
    have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) hulo
    have hlt := (hasPow2Between_iff_log m u hu1).mp hpow
    have hlo_e : m * (r - 1) < Nat.log 2 (u ^ m) + 1 := by
      have h1 : 2 ^ (m * (r - 1)) ≤ u ^ m := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hulo m
      have h2 : u ^ m < 2 ^ (Nat.log 2 (u ^ m) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
    have hhi_e : Nat.log 2 (u ^ m) + 1 < m * r := by
      have h2 : (u + 1) ^ m ≤ 2 ^ (m * r) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by omega) m
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hlt h2)
    rw [Finset.mem_coe, Finset.mem_range]
    have hmr : m * r = m * (r - 1) + m := by
      calc m * r = m * ((r - 1) + 1) := by congr 1; omega
        _ = m * (r - 1) + m := by ring
    dsimp [f]; omega
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro u1 hu1 u2 hu2 hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
    have hu1_pos : 1 ≤ u1 := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) hu1.1.1
    have hu2_pos : 1 ≤ u2 := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) hu2.1.1
    have hlt1 := (hasPow2Between_iff_log m u1 hu1_pos).mp hu1.2
    have hlt2 := (hasPow2Between_iff_log m u2 hu2_pos).mp hu2.2
    have hlo1 : m * (r - 1) + 1 ≤ Nat.log 2 (u1 ^ m) + 1 := by
      have h1 : 2 ^ (m * (r - 1)) ≤ u1 ^ m := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hu1.1.1 m
      have h2 : u1 ^ m < 2 ^ (Nat.log 2 (u1 ^ m) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
      omega
    have hlo2 : m * (r - 1) + 1 ≤ Nat.log 2 (u2 ^ m) + 1 := by
      have h1 : 2 ^ (m * (r - 1)) ≤ u2 ^ m := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hu2.1.1 m
      have h2 : u2 ^ m < 2 ^ (Nat.log 2 (u2 ^ m) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
      omega
    have heq : Nat.log 2 (u1 ^ m) + 1 = Nat.log 2 (u2 ^ m) + 1 := by dsimp [f] at hfeq; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have h1 : (u1 + 1) ^ m ≤ u2 ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : u2 ^ m < 2 ^ (Nat.log 2 (u2 ^ m) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [← heq] at h2; omega
    · have h1 : (u2 + 1) ^ m ≤ u1 ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : u1 ^ m < 2 ^ (Nat.log 2 (u1 ^ m) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [heq] at h2; omega
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn f hmaps hinj

open scoped Classical in
/-- **Sharp Per-`m` Octave Cycle Count Bound (`[IN3A]`, `∀ r ≥ 1, ∀ m ≥ 2, BOTH ax ± 1`)**:
In EVERY dyadic octave `[2^r, 2^(r + 1))` (`r ≥ 1`), **AT MOST `m - 1`** of the `2^(r - 1)` odd
integers `a = 2u + 1` can have a primitive `m`-cycle for `ax + 1` OR `ax - 1`! -/
theorem param_octave_m_cycle_bad_card_le (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) s m))).card ≤ m - 1 := by
  classical
  have hsub :
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) s m)) ⊆
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    rcases hu.2 with ⟨s, hs, ⟨c⟩⟩
    have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) (Finset.mem_Ico.mp hu.1).1
    obtain ⟨_, hlo, hhi⟩ := param_odd_octave_m_cycle_pow2_between hu1 hm hs c
    exact ⟨sSumAny c m - m, hlo, hhi⟩
  exact le_trans (Finset.card_le_card hsub) (param_octave_hasPow2Between_card_le r m hr hm)

private lemma sum_Icc_sub_one_eq (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, (m - 1) = M * (M - 1) / 2 := by
  induction M with
  | zero => decide
  | succ M ih =>
    cases M with
    | zero => decide
    | succ M' =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M' + 2), ih]
      have h1 : (M' + 2) - 1 = M' + 1 := by omega
      have h2 : (M' + 1) - 1 = M' := by omega
      rw [h1, h2]
      have heven : 2 ∣ (M' + 1) * M' := by
        rcases Nat.even_or_odd M' with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(M' + 1) * t, by rw [ht]; ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
      obtain ⟨q, hq⟩ := heven
      have hq2 : (M' + 2) * (M' + 1) = 2 * (q + (M' + 1)) := by linarith
      rw [hq, hq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

open scoped Classical in
/-- **Sharp Simultaneous Primitive-Cycle Octave Count Bound (`[IN3A]`, `∀ r ≥ 1, ∀ M : ℕ`)**:
In EVERY dyadic octave `[2^r, 2^(r + 1))`, **AT MOST `M * (M - 1) / 2`** odd integers `a = 2u + 1`
can have ANY primitive `m`-cycle of length `2 ≤ m ≤ M` (for `ax + 1` OR `ax - 1`)! -/
theorem param_octave_prim_cycles_upto_bad_card_le (r M : ℕ) (hr : 1 ≤ r) :
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ∃ m : ℕ, 2 ≤ m ∧ m ≤ M ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        Nonempty (SyrOddCycleAny (2 * u + 1) s m))).card ≤ M * (M - 1) / 2 := by
  classical
  let Cover : Finset ℕ := (Finset.Icc 2 M).biUnion
    (fun m => (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m))
  have hsub :
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ m : ℕ, 2 ≤ m ∧ m ≤ M ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          Nonempty (SyrOddCycleAny (2 * u + 1) s m)) ⊆ Cover := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu with ⟨hu_mem, m, hm2, hmM, s, hs, ⟨c⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm2, hmM⟩, Finset.mem_filter.mpr ⟨hu_mem, ?_⟩⟩
    have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow (r - 1) 2 (by decide)) (Finset.mem_Ico.mp hu_mem).1
    obtain ⟨_, hlo, hhi⟩ := param_odd_octave_m_cycle_pow2_between hu1 hm2 hs c
    exact ⟨sSumAny c m - m, hlo, hhi⟩
  calc ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter _).card
      ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 2 M, ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 2 M, (m - 1) :=
        Finset.sum_le_sum (fun m hm => param_octave_hasPow2Between_card_le r m hr (Finset.mem_Icc.mp hm).1)
    _ = M * (M - 1) / 2 := sum_Icc_sub_one_eq M

/-- Predicate: `a` has ZERO `AxbMCycle` of any length `1 ≤ C.K ≤ M` (not even `{1}`) for BOTH `ax + 1` and `ax - 1`. -/
def NoAxbCyclesUpToG (M a : ℕ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle a s l, 1 ≤ C.K → C.K ≤ M → False

open scoped Classical in
/-- **Sharp Simultaneous All-Cycle (`1 ≤ C.K ≤ M`, Even `{1}`!) Octave Count Bound (`[IN3A]`, `∀ r ≥ 2, ∀ M : ℕ`)**:
In EVERY dyadic octave `[2^r, 2^(r + 1))` (`r ≥ 2`), **AT MOST `M * (M - 1) / 2 + 2`** of the `2^(r - 1)`
odd integers `a = 2u + 1` can have ANY `AxbMCycle` of length `1 ≤ C.K ≤ M` (not even `{1}`) for `ax + 1` OR `ax - 1`! -/
theorem param_octave_all_cycles_upto_bad_card_le (r M : ℕ) (hr : 2 ≤ r) :
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesUpToG M (2 * u + 1))).card ≤
      M * (M - 1) / 2 + 2 := by
  classical
  let S_end : Finset ℕ := {2 ^ (r - 1), 2 ^ r - 1}
  let S_prim : Finset ℕ := (Finset.Icc 2 M).biUnion
    (fun m => (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m))
  have hsub :
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesUpToG M (2 * u + 1)) ⊆
        S_prim ∪ S_end := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu with ⟨⟨hulo, huhi⟩, hnot⟩
    by_cases he1 : u = 2 ^ (r - 1)
    · exact Finset.mem_union_right _ (by simp [S_end, he1])
    by_cases he2 : u = 2 ^ r - 1
    · exact Finset.mem_union_right _ (by simp [S_end, he2])
    unfold NoAxbCyclesUpToG at hnot
    push Not at hnot
    rcases hnot with ⟨s, hs, l, C, hK1, hKM, _⟩
    have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [ht, pow_succ']; simp
    have h2r1_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have h2rm1_ge2 : 2 ≤ 2 ^ (r - 1) := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have ha3 : 3 ≤ 2 * u + 1 := by omega
    have ha_odd : (2 * u + 1) % 2 = 1 := by omega
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hs C
    have hKm_le : K_min ≤ M := le_trans (Nat.le_of_dvd (by omega) hdvd) hKM
    have hKm2 : 2 ≤ K_min := by
      by_contra hlt2
      have hKm_eq1 : K_min = 1 := by omega
      subst hKm_eq1
      have ha_lo : 2 ^ r + 2 < 2 * u + 1 := by omega
      have ha_hi : (2 * u + 1) + 2 < 2 ^ (r + 1) := by omega
      exact param_k1_dyadic_empty (r := r) ha3 hs
        (by rcases hs with rfl | rfl <;> omega)
        (by rcases hs with rfl | rfl <;> omega) c
    apply Finset.mem_union_left
    rw [Finset.mem_biUnion]
    refine ⟨K_min, Finset.mem_Icc.mpr ⟨hKm2, hKm_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hulo, huhi⟩, ?_⟩⟩
    obtain ⟨_, hlo, hhi⟩ := param_odd_octave_m_cycle_pow2_between (by omega) hKm2 hs c
    exact ⟨sSumAny c K_min - K_min, hlo, hhi⟩
  have hcard_prim : S_prim.card ≤ M * (M - 1) / 2 := by
    calc S_prim.card
        ≤ ∑ m ∈ Finset.Icc 2 M, ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (hasPow2Between m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 2 M, (m - 1) :=
          Finset.sum_le_sum (fun m hm => param_octave_hasPow2Between_card_le r m (by omega) (Finset.mem_Icc.mp hm).1)
      _ = M * (M - 1) / 2 := sum_Icc_sub_one_eq M
  have hcard_end : S_end.card ≤ 2 := Finset.card_le_two
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

end OctaveInjection

/-! ## §2. Universal Monotone Growing-`M(a)` Prefix Bound, Cube-Root `O(N^(-1/3))`, & Critical `√(a / D)` Density -/

section MonotoneGrowingPrefix

open scoped Classical in
/-- **Universal Monotone Growing-`M(a)` Prefix Bound (`∀ f : ℕ → ℕ` monotone, `∀ N ≥ 1`)**:
Among the first `N` odd integers `a = 2 * k + 3` (`k < N`, so `a ≤ 2 * N + 1`), letting
`R := Nat.log 2 (2 * N + 1)`, the number failing `NoAxbCyclesUpToG (f a) a` is AT MOST
`1 + ∑ r ∈ Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2)`! -/
theorem param_prefix_growing_bad_card_le (f : ℕ → ℕ) (hf : Monotone f) (N : ℕ) (_hN : 1 ≤ N) :
    let R := Nat.log 2 (2 * N + 1)
    ((Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3))).card ≤
      1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) := by
  classical
  intro R
  let badN := (Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3))
  let B_oct : ℕ → Finset ℕ := fun r =>
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ¬ NoAxbCyclesUpToG (f (2 ^ (r + 1))) (2 * u + 1))).image (fun u => u - 1)
  let Cover : Finset ℕ := {0} ∪ (Finset.Icc 2 R).biUnion B_oct
  have hsub : badN ⊆ Cover := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    by_cases hk0 : k = 0
    · exact Finset.mem_union_left _ (by simp [hk0])
    let a := 2 * k + 3
    let u := k + 1
    have ha_eq : a = 2 * u + 1 := by dsimp [a, u]; omega
    let r := Nat.log 2 a
    have ha_ge5 : 5 ≤ a := by dsimp [a]; omega
    have hr_ge2 : 2 ≤ r := by
      have h22 : 2 ^ 2 ≤ a := by omega
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h22
    have hr_leR : r ≤ R := Nat.log_mono_right (by dsimp [a]; omega)
    have h2r_le : 2 ^ r ≤ a := Nat.pow_log_le_self 2 (by omega)
    have ha_lt : a < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) a
    have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [ht, pow_succ']; simp
    have h2r1_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have hu_mem : u ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r) := by
      rw [Finset.mem_Ico]; omega
    have hnot_oct : ¬ NoAxbCyclesUpToG (f (2 ^ (r + 1))) (2 * u + 1) := by
      intro hok
      apply hnot
      have ha_rw : 2 * k + 3 = 2 * u + 1 := by dsimp [u]; omega
      have hmono : f (2 * k + 3) ≤ f (2 ^ (r + 1)) := hf (by dsimp [a] at ha_lt; omega)
      rw [ha_rw] at hmono ⊢
      intro s hs l C hK1 hKf
      exact hok s hs l C hK1 (le_trans hKf hmono)
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_ge2, hr_leR⟩, Finset.mem_image.mpr ⟨u, ?_, Nat.add_sub_cancel k 1⟩⟩
    exact Finset.mem_filter.mpr ⟨hu_mem, hnot_oct⟩
  have hcard_oct : ∀ r ∈ Finset.Icc 2 R, (B_oct r).card ≤ f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2 := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    exact le_trans Finset.card_image_le (param_octave_all_cycles_upto_bad_card_le r (f (2 ^ (r + 1))) hr2)
  calc badN.card ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ({0} : Finset ℕ).card + ((Finset.Icc 2 R).biUnion B_oct).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ r ∈ Finset.Icc 2 R, (B_oct r).card := Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) :=
        Nat.add_le_add_left (Finset.sum_le_sum hcard_oct) 1

/-- Pure-`ℕ` predicate: `a` has ZERO `AxbMCycle` of ANY length `1 ≤ C.K` with `C.K ^ 3 ≤ a` (not even `{1}`)
for BOTH `ax + 1` AND `ax - 1`. -/
def NoAxbCyclesCubeRoot (a : ℕ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle a s l, 1 ≤ C.K → C.K ^ 3 ≤ a → False

open scoped Classical in
/-- **Explicit Pure-`ℕ` Cube-Root (`1 ≤ C.K ≤ a^(1/3)`) Error Bound (`[IN3A]`, ZERO `Real.rpow`!)**:
Among the first `N ≥ 1` odd integers `a = 2k + 3`, AT MOST `1 + 2 * R + 8 * 4 ^ (R / 3 + 1)` (where
`R = Nat.log 2 (2 * N + 1)`) can have ANY `AxbMCycle` of length `1 ≤ C.K` with `C.K ^ 3 ≤ a`! -/
theorem param_cube_root_explicit_bad_le (N : ℕ) (hN : 1 ≤ N) :
    let R := Nat.log 2 (2 * N + 1)
    ((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card ≤
      1 + 2 * R + 8 * 4 ^ (R / 3 + 1) := by
  classical
  intro R
  let f : ℕ → ℕ := fun a => 2 ^ (Nat.log 2 a / 3 + 1)
  have hf : Monotone f := by
    intro a b hab
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.div_le_div_right (Nat.log_mono_right hab)) 1)
  have hsub :
      (Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3)) ⊆
      (Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3)) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    intro hok
    apply hk.2
    intro s hs l C hK1 hK3
    have hK_le : C.K ≤ f (2 * k + 3) := by
      have ha_lt : 2 * k + 3 < 2 ^ (Nat.log 2 (2 * k + 3) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hexp : Nat.log 2 (2 * k + 3) + 1 ≤ (Nat.log 2 (2 * k + 3) / 3 + 1) * 3 := by omega
      have hpow : 2 ^ (Nat.log 2 (2 * k + 3) + 1) ≤ (f (2 * k + 3)) ^ 3 := by
        dsimp [f]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hexp
      have hlt3 : C.K ^ 3 < (f (2 * k + 3)) ^ 3 := lt_of_le_of_lt hK3 (lt_of_lt_of_le ha_lt hpow)
      by_contra hgt
      have := Nat.pow_le_pow_left (show f (2 * k + 3) ≤ C.K by omega) 3
      omega
    exact hok s hs l C hK1 hK_le
  have hpre := param_prefix_growing_bad_card_le f hf N hN
  have hf_pow : ∀ r : ℕ, f (2 ^ (r + 1)) = 2 ^ ((r + 1) / 3 + 1) := by
    intro r; dsimp [f]; rw [Nat.log_pow (by decide : 1 < 2)]
  have hsum_le : ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) ≤
      2 * R + 8 * 4 ^ (R / 3 + 1) := by
    rw [Finset.sum_add_distrib]
    have h2R : ∑ _r ∈ Finset.Icc 2 R, 2 ≤ 2 * R := by
      rw [Finset.sum_const, Nat.card_Icc]; simp; omega
    have hsq : ∑ r ∈ Finset.Icc 2 R, f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 ≤
        8 * 4 ^ (R / 3 + 1) := by
      have hstep : ∑ r ∈ Finset.Icc 2 R, f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 ≤
          ∑ r ∈ Finset.range (3 * ((R + 1) / 3 + 1)), 2 * 4 ^ (r / 3) := by
        calc ∑ r ∈ Finset.Icc 2 R, f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2
            ≤ ∑ r ∈ Finset.Icc 2 R, 2 * 4 ^ ((r + 1) / 3) := by
              apply Finset.sum_le_sum; intro r _; rw [hf_pow r]
              have hsq' : (2 ^ ((r + 1) / 3 + 1)) ^ 2 = 4 * 4 ^ ((r + 1) / 3) := by
                rw [← pow_mul, show ((r + 1) / 3 + 1) * 2 = 2 + 2 * ((r + 1) / 3) by omega,
                    pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
              have hm : 2 ^ ((r + 1) / 3 + 1) * (2 ^ ((r + 1) / 3 + 1) - 1) ≤ (2 ^ ((r + 1) / 3 + 1)) ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              rw [hsq'] at hm; omega
          _ = ∑ s ∈ Finset.Icc 3 (R + 1), 2 * 4 ^ (s / 3) := by
              refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
              · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
              · intro r1 _ r2 _ h; omega
              · intro s hs; rw [Finset.mem_Icc] at hs; exact ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro r _; rfl
          _ ≤ ∑ s ∈ Finset.range (3 * ((R + 1) / 3 + 1)), 2 * 4 ^ (s / 3) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
              · intro _ _ _; exact Nat.zero_le _
      have hQ : ∀ Q : ℕ, ∑ s ∈ Finset.range (3 * Q), 2 * 4 ^ (s / 3) ≤ 2 * 4 ^ Q := by
        intro Q; induction Q with
        | zero => simp
        | succ Q ih =>
          rw [show 3 * (Q + 1) = 3 * Q + 3 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          rw [show (3 * Q) / 3 = Q by omega, show (3 * Q + 1) / 3 = Q by omega,
              show (3 * Q + 2) / 3 = Q by omega, pow_succ]
          omega
      have hpow_le : (R + 1) / 3 + 1 ≤ (R / 3 + 1) + 1 := by omega
      have h4le : 2 * 4 ^ ((R + 1) / 3 + 1) ≤ 8 * 4 ^ (R / 3 + 1) := by
        calc 2 * 4 ^ ((R + 1) / 3 + 1)
            ≤ 2 * 4 ^ ((R / 3 + 1) + 1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hpow_le)
          _ = 8 * 4 ^ (R / 3 + 1) := by rw [pow_succ']; ring
      exact le_trans hstep (le_trans (hQ _) h4le)
    omega
  have hpre' : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3))).card ≤
      1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) := hpre
  exact le_trans (Finset.card_le_card hsub) (le_trans hpre' (by rw [add_assoc]; exact Nat.add_le_add_left hsum_le 1))

open scoped Classical in
/-- **CUBE-ROOT GROWING-LENGTH `100%` NATURAL-DENSITY-1 THEOREM (`1 ≤ C.K ≤ a^(1/3)`, ZERO `Real.rpow`!)**:
Asymptotically **`100%` (natural density `1`)** of ALL odd multipliers `a = 2k + 3 ≥ 3` have
**ZERO `AxbMCycle` of ANY length `1 ≤ C.K` with `C.K ^ 3 ≤ a`** (not even `{1}`) for **BOTH** `ax + 1` AND `ax - 1`! -/
theorem param_cube_root_natural_density_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For N ≥ 1, bad(N) / N ≤ (1 + 2R + 8 * 4^(R/3 + 1)) / N ≤ 3 * R / N + 96 / 2^(R/3)
  -- Pick K₀ so that 100 / 2^(K₀) < ε / 2 and 3 * (3 * K₀ + 3) / 2^(3 * K₀) < ε / 2 (or simply 2^K₀ large!)
  obtain ⟨K0, hK0⟩ := exists_nat_gt (256 / ε)
  let N0 := max 4 (2 ^ (3 * (K0 + 4)))
  refine ⟨N0, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set R := Nat.log 2 (2 * N + 1)
  have h2R_le : 2 ^ R ≤ 2 * N + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2R_le3N : 2 ^ R ≤ 3 * N := by omega
  have hN_lt_2R1 : 2 * N + 1 < 2 ^ (R + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hR_ge : 3 * (K0 + 4) ≤ R := by
    have h1 : 2 ^ (3 * (K0 + 4)) ≤ 2 * N + 1 := by
      have : 2 ^ (3 * (K0 + 4)) ≤ N := le_trans (le_max_right _ _) hN
      omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h1
  have hq_ge : K0 + 4 ≤ R / 3 := by omega
  have hbad : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card ≤
      1 + 2 * R + 8 * 4 ^ (R / 3 + 1) := param_cube_root_explicit_bad_le N hN1
  have hsum := filter_card_add_neg_loc (Finset.range N) (fun k => NoAxbCyclesCubeRoot (2 * k + 3))
  rw [Finset.card_range] at hsum
  have hgood_le : ((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card ≤ N := by omega
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
  · have hdiff : 1 - (((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) / (N : ℝ) =
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) / (N : ℝ) := by
      have hsum_r : (((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) +
          (((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum
      field_simp [hN_pos.ne']; linarith
    rw [hdiff]
    -- Show bad(N) * 2^(R/3) ≤ 100 * N (actually 1 + 2R ≤ 2^(R/3) * ..., let's prove cleanly!)
    have h2q_ge : K0 + 4 < 2 ^ (R / 3) := lt_of_le_of_lt hq_ge Nat.lt_two_pow_self
    have hR_le_2q : 1 + 2 * R ≤ 4 ^ (R / 3 + 1) := by
      have hlin : ∀ t : ℕ, 1 ≤ t → 1 + 2 * (3 * t + 2) ≤ 4 * 4 ^ t := by
        intro t ht; induction t with
        | zero => omega
        | succ t ih =>
          by_cases h1 : 1 ≤ t
          · have := ih h1; rw [pow_succ]; omega
          · have ht0 : t = 0 := by omega
            subst ht0; decide
      have h1 : 1 + 2 * R ≤ 1 + 2 * (3 * (R / 3) + 2) := by omega
      have h2 : 4 * 4 ^ (R / 3) = 4 ^ (R / 3 + 1) := by rw [pow_succ']
      exact le_trans h1 (by rw [← h2]; exact hlin (R / 3) (by omega))
    have hbad_le_9 : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card ≤
        9 * 4 ^ (R / 3 + 1) := by omega
    have hmul_bound : 9 * 4 ^ (R / 3 + 1) * 2 ^ (R / 3) ≤ 108 * N := by
      have hpow_eq : 4 ^ (R / 3 + 1) * 2 ^ (R / 3) = 4 * 2 ^ (3 * (R / 3)) := by
        rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_assoc, ← pow_add]
        congr 2; omega
      have h23_le : 2 ^ (3 * (R / 3)) ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) (by omega)
      calc 9 * 4 ^ (R / 3 + 1) * 2 ^ (R / 3)
          = 9 * (4 ^ (R / 3 + 1) * 2 ^ (R / 3)) := by ring
        _ = 36 * 2 ^ (3 * (R / 3)) := by rw [hpow_eq]; ring
        _ ≤ 36 * 2 ^ R := Nat.mul_le_mul_left 36 h23_le
        _ ≤ 36 * (3 * N) := Nat.mul_le_mul_left 36 h2R_le3N
        _ = 108 * N := by ring
    have hbad_r : (((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) *
        (2 ^ (R / 3) : ℝ) ≤ 108 * (N : ℝ) := by
      have hnat : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card *
          2 ^ (R / 3) ≤ 108 * N :=
        le_trans (Nat.mul_le_mul_right _ hbad_le_9) hmul_bound
      exact_mod_cast hnat
    have h2q_pos : (0 : ℝ) < (2 ^ (R / 3) : ℝ) := by positivity
    have hdiv_le : (((Finset.range N).filter (fun k => ¬ NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) / (N : ℝ) ≤
        108 / (2 ^ (R / 3) : ℝ) := by
      rw [div_le_div_iff₀ hN_pos h2q_pos]
      linarith
    have h108_lt : (108 : ℝ) / (2 ^ (R / 3) : ℝ) < ε := by
      rw [div_lt_iff₀ h2q_pos]
      have hK0_lt : (256 : ℝ) < ε * (K0 : ℝ) := by
        have := (div_lt_iff₀ hε).mp hK0; linarith
      have hK0_le_2q : (K0 : ℝ) ≤ (2 ^ (R / 3) : ℝ) := by
        exact_mod_cast (show K0 ≤ 2 ^ (R / 3) by omega)
      nlinarith
    exact lt_of_le_of_lt hdiv_le h108_lt
  · have hle_r : (((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hgood_le
    rw [sub_nonneg, div_le_one hN_pos]; exact hle_r

open scoped Classical in
/-- **Critical `√(a / D)` Octave Positive-Density Theorem (`∀ D ≥ 1, ∀ r ≥ 2`)**:
Even RIGHT AT THE CRITICAL `√a` SCALE (`1 ≤ C.K` with `D * C.K ^ 2 ≤ a`), in EVERY octave `[2^r, 2^(r + 1))`,
AT MOST `2^r / D + 2` of the `2^(r - 1)` odd integers can have ANY cycle (so clean density is `≥ 1 - 2 / D - 4 / 2^r`)! -/
theorem param_critical_sqrt_octave_bad_card_le (D r : ℕ) (hD : 1 ≤ D) (hr : 2 ≤ r) :
    ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
      (fun u => ¬ ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle (2 * u + 1) s l,
        1 ≤ C.K → D * C.K ^ 2 ≤ 2 * u + 1 → False)).card ≤ 2 ^ r / D + 2 := by
  classical
  let M := Nat.sqrt (2 ^ (r + 1) / D)
  have hsub :
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ¬ ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle (2 * u + 1) s l,
          1 ≤ C.K → D * C.K ^ 2 ≤ 2 * u + 1 → False) ⊆
      (Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesUpToG M (2 * u + 1)) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
    refine ⟨hu.1, ?_⟩
    intro hok
    apply hu.2
    intro s hs l C hK1 hDK
    have hu_hi : 2 * u + 1 ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
    have hK2_le : C.K ^ 2 ≤ 2 ^ (r + 1) / D := by
      rw [Nat.le_div_iff_mul_le hD, mul_comm]; exact le_trans hDK hu_hi
    have hK_leM : C.K ≤ M := Nat.le_sqrt.mpr (by simpa [sq] using hK2_le)
    exact hok s hs l C hK1 hK_leM
  have hM2_le : M * (M - 1) / 2 ≤ 2 ^ r / D := by
    have hsq : M * M ≤ 2 ^ (r + 1) / D := Nat.sqrt_le (2 ^ (r + 1) / D)
    have h1 : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
    have h2 : M * (M - 1) / 2 ≤ (2 ^ (r + 1) / D) / 2 := Nat.div_le_div_right (le_trans h1 hsq)
    have h3 : (2 ^ (r + 1) / D) / 2 = 2 ^ r / D := by
      rw [Nat.div_div_eq_div_mul, mul_comm D 2, ← Nat.div_div_eq_div_mul, pow_succ', Nat.mul_div_right _ (by decide)]
    omega
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (param_octave_all_cycles_upto_bad_card_le r M hr) (by omega))

end MonotoneGrowingPrefix

/-! ## §3. ULTIMATE `a^(1/2 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREM (`∀ ε > 0`, `O(N^(-2ε))` ERROR) -/

section SubSqrtDensityOne

/-- Predicate: `a` has ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ a^(1/2 - ε)` (not even `{1}`)
for BOTH `ax + 1` AND `ax - 1`. -/
def NoAxbCyclesSubSqrt (ε : ℝ) (a : ℕ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ l : ℕ, ∀ C : AxbMCycle a s l,
    1 ≤ C.K → (C.K : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 2 - ε) → False

private lemma rpow_two_geom_sum_le (α : ℝ) (hα : 0 < α) (R : ℕ) :
    ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α ≤
      ((2 : ℝ) ^ (2 * α) / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ R) ^ α := by
  let q : ℝ := (2 : ℝ) ^ α
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) hα
  have hq_pos : 0 < q := by linarith
  have hq_sub_pos : 0 < q - 1 := by linarith
  have hterm : ∀ r : ℕ, ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α = q ^ (r + 1) := by
    intro r
    rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_mul (by norm_num),
        mul_comm ((r + 1 : ℕ) : ℝ) α, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hR_eq : ((2 : ℝ) ^ R) ^ α = q ^ R := by
    rw [← Real.rpow_natCast (2 : ℝ) R, ← Real.rpow_mul (by norm_num),
        mul_comm (R : ℝ) α, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hq2_eq : (2 : ℝ) ^ (2 * α) = q ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two]
  rw [hR_eq, hq2_eq]
  have hsum_le : ∑ r ∈ Finset.Icc 2 R, q ^ (r + 1) ≤ ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro _ _ _; positivity
  have hgeom : (q - 1) * ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) = q ^ (R + 2) - q := by
    have h1 : ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) = q * ∑ r ∈ Finset.range (R + 1), q ^ r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [pow_succ']
    rw [h1, show (q - 1) * (q * ∑ r ∈ Finset.range (R + 1), q ^ r) =
        q * ((q - 1) * ∑ r ∈ Finset.range (R + 1), q ^ r) by ring]
    have htel : (q - 1) * ∑ r ∈ Finset.range (R + 1), q ^ r = q ^ (R + 1) - 1 := by
      have := geom_sum_mul q (R + 1)
      linarith
    rw [htel]; rw [pow_succ', pow_succ']; ring
  have hbound : ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) ≤ (q ^ 2 / (q - 1)) * q ^ R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq_sub_pos, mul_comm _ (q - 1), hgeom]
    have : q ^ (R + 2) = q ^ 2 * q ^ R := by rw [pow_add]; ring
    linarith
  calc ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α
      = ∑ r ∈ Finset.Icc 2 R, q ^ (r + 1) := Finset.sum_congr rfl (fun r _ => hterm r)
    _ ≤ ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) := hsum_le
    _ ≤ (q ^ 2 / (q - 1)) * q ^ R := hbound

open scoped Classical in
/-- **EXPLICIT QUANTITATIVE `O(N^(-2ε))` ERROR BOUND FOR `1 ≤ C.K ≤ a^(1/2 - ε)` (`∀ 0 < ε < 1/2`)**:
For EVERY `0 < ε < 1/2` and EVERY `N ≥ 1`, letting `α = 1 - 2ε > 0`, the bad fraction among the first
`N` odd integers `a = 2k + 3` obeys the EXPLICIT power-saving bound:
`#{k < N | ¬ NoAxbCyclesSubSqrt ε (2k + 3)} / N ≤ C_ε * N^(-2ε) + (1 + 2 * Nat.log 2 (2N + 1)) / N`! -/
theorem param_sub_sqrt_quantitative_error (ε : ℝ) (_hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (N : ℕ) (hN : 1 ≤ N) :
    let α : ℝ := 1 - 2 * ε
    let Cε : ℝ := ((2 : ℝ) ^ (2 * α) / (2 * ((2 : ℝ) ^ α - 1))) * (3 : ℝ) ^ α
    (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ) ≤
      Cε * (N : ℝ) ^ (-2 * ε) + ((1 + 2 * Nat.log 2 (2 * N + 1) : ℕ) : ℝ) / (N : ℝ) := by
  classical
  intro α Cε
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set R := Nat.log 2 (2 * N + 1)
  let f : ℕ → ℕ := fun a => Nat.floor ((a : ℝ) ^ ((1 : ℝ) / 2 - ε))
  have hf : Monotone f := by
    intro a b hab
    apply Nat.floor_mono
    exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by linarith)
  have hsub :
      (Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3)) ⊆
      (Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3)) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    intro hok; apply hk.2
    intro s hs l C hK1 hKr
    have hKf : C.K ≤ f (2 * k + 3) := Nat.le_floor hKr
    exact hok s hs l C hK1 hKf
  have hpre : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesUpToG (f (2 * k + 3)) (2 * k + 3))).card ≤
      1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) :=
    param_prefix_growing_bad_card_le f hf N hN
  have hbad_nat : ((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card ≤
      1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) :=
    le_trans (Finset.card_le_card hsub) hpre
  have hbad_real :
      (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) ≤
      ((1 + 2 * R : ℕ) : ℝ) +
      (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α := by
    have hnat_r : (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) ≤
        1 + ∑ r ∈ Finset.Icc 2 R, (((f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 : ℕ) : ℝ) + 2) := by
      have hcast : ((1 + ∑ r ∈ Finset.Icc 2 R, (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 + 2) : ℕ) : ℝ) =
          1 + ∑ r ∈ Finset.Icc 2 R, (((f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 : ℕ) : ℝ) + 2) := by
        push_cast; rfl
      rw [← hcast]; exact_mod_cast hbad_nat
    rw [Finset.sum_add_distrib] at hnat_r
    have h2R : ∑ _r ∈ Finset.Icc 2 R, (2 : ℝ) ≤ (2 * R : ℕ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_cast; omega
    have hterm_le : ∀ r ∈ Finset.Icc 2 R,
        ((f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α := by
      intro r _
      have hdiv : ((f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 : ℕ) : ℝ) ≤
          ((f (2 ^ (r + 1)) * f (2 ^ (r + 1)) : ℕ) : ℝ) / 2 := by
        have h1 : 2 * (f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2) ≤ f (2 ^ (r + 1)) * f (2 ^ (r + 1)) :=
          le_trans (Nat.mul_div_le _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have h1r : (2 : ℝ) * ((f (2 ^ (r + 1)) * (f (2 ^ (r + 1)) - 1) / 2 : ℕ) : ℝ) ≤
            ((f (2 ^ (r + 1)) * f (2 ^ (r + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hfl : (f (2 ^ (r + 1)) : ℝ) ≤ ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((1 : ℝ) / 2 - ε) := by
        dsimp [f]
        have hcast : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1 : ℕ) := by norm_cast
        rw [hcast]
        exact Nat.floor_le (by positivity)
      have hsq : ((f (2 ^ (r + 1)) * f (2 ^ (r + 1)) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α := by
        push_cast
        have hmul := mul_le_mul hfl hfl (Nat.cast_nonneg _) (by positivity)
        have hexp : ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((1 : ℝ) / 2 - ε) *
            ((2 : ℝ) ^ (r + 1 : ℕ)) ^ ((1 : ℝ) / 2 - ε) = ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α := by
          rw [← Real.rpow_add (by positivity)]; congr 1; dsimp [α]; ring
        linarith
      linarith
    have hsum_term := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_term
    push_cast at h2R ⊢
    linarith
  have hgeom := rpow_two_geom_sum_le α hα_pos R
  have h2R_le3N : (2 : ℝ) ^ R ≤ 3 * (N : ℝ) := by
    have hnat : 2 ^ R ≤ 3 * N := by
      have h2R_le : 2 ^ R ≤ 2 * N + 1 := Nat.pow_log_le_self 2 (show 2 * N + 1 ≠ 0 by omega)
      omega
    exact_mod_cast hnat
  have h2R_pow : ((2 : ℝ) ^ R) ^ α ≤ (3 : ℝ) ^ α * (N : ℝ) ^ α := by
    calc ((2 : ℝ) ^ R) ^ α ≤ (3 * (N : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) h2R_le3N (le_of_lt hα_pos)
      _ = (3 : ℝ) ^ α * (N : ℝ) ^ α := Real.mul_rpow (by norm_num) (le_of_lt hN_pos)
  have hcoeff_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * α) / ((2 : ℝ) ^ α - 1) := by
    have : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
    exact div_nonneg (by positivity) (by linarith)
  have hmain_num :
      (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 2 R, ((2 : ℝ) ^ (r + 1 : ℕ)) ^ α ≤ Cε * (N : ℝ) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left h2R_pow hcoeff_nn
    have hden_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by
      have : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
      linarith
    have h3 : (1 / 2 : ℝ) * (((2 : ℝ) ^ (2 * α) / ((2 : ℝ) ^ α - 1)) * ((3 : ℝ) ^ α * (N : ℝ) ^ α)) =
        Cε * (N : ℝ) ^ α := by dsimp [Cε]; field_simp [hden_ne]
    nlinarith
  have hdiv_rpow : (N : ℝ) ^ α / (N : ℝ) = (N : ℝ) ^ (-2 * ε) := by
    calc (N : ℝ) ^ α / (N : ℝ)
        = (N : ℝ) ^ α / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (α - 1) := (Real.rpow_sub hN_pos α 1).symm
      _ = (N : ℝ) ^ (-2 * ε) := by congr 1; dsimp [α]; ring
  calc (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ)
      ≤ (((1 + 2 * R : ℕ) : ℝ) + Cε * (N : ℝ) ^ α) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
    _ = Cε * ((N : ℝ) ^ α / (N : ℝ)) + ((1 + 2 * R : ℕ) : ℝ) / (N : ℝ) := by ring
    _ = Cε * (N : ℝ) ^ (-2 * ε) + ((1 + 2 * R : ℕ) : ℝ) / (N : ℝ) := by rw [hdiv_rpow]

open scoped Classical in
/-- **ULTIMATE `a^(1/2 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREM (`[IN3A]`, `∀ ε > 0`, ZERO PNT, ZERO BAKER)**:
For **EVERY** `ε > 0`, asymptotically **`100%` (Cesàro natural density `1`)** of ALL odd multipliers
`a = 2k + 3 ≥ 3` have **ZERO `AxbMCycle` of ANY length `1 ≤ C.K ≤ a^(1/2 - ε)` (not even `{1}`!)**
for **BOTH** `ax + 1` AND `ax - 1`! -/
theorem param_sub_sqrt_natural_density_one (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  -- Reduce any ε ≥ 1/4 to ε' = min ε (1/4) ∈ (0, 1/2), since NoAxbCyclesSubSqrt ε' → NoAxbCyclesSubSqrt ε!
  let ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_half : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have himp : ∀ a : ℕ, 1 ≤ a → NoAxbCyclesSubSqrt ε' a → NoAxbCyclesSubSqrt ε a := by
    intro a ha hok s hs l C hK1 hKr
    have hpow : (a : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (a : ℝ) ^ ((1 : ℝ) / 2 - ε') :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by linarith)
    exact hok s hs l C hK1 (le_trans hKr hpow)
  let α : ℝ := 1 - 2 * ε'
  let Cε : ℝ := ((2 : ℝ) ^ (2 * α) / (2 * ((2 : ℝ) ^ α - 1))) * (3 : ℝ) ^ α
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hCε_pos : 0 < Cε := by
    have h1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
    dsimp [Cε]; positivity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose N1 directly via (2 * Cε / δ) ^ (1 / (2 * ε')) so Cε * N^(-2ε') < δ / 2!
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((2 * Cε / δ) ^ (1 / (2 * ε')))
  obtain ⟨K2, hK2⟩ := exists_nat_gt (16 / δ)
  let N2 := max 4 (2 ^ (2 * (K2 + 4)))
  refine ⟨max (max 1 N1) N2, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans (le_max_left 1 N1) (le_max_left _ _)) hN
  have hN_geN1 : N1 ≤ N := le_trans (le_trans (le_max_right 1 N1) (le_max_left _ _)) hN
  have hN_geN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := filter_card_add_neg_loc (Finset.range N) (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))
  rw [Finset.card_range] at hsum
  have hgood_le : ((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card ≤ N := by omega
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
  · have hdiff : 1 - (((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ) =
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ) := by
      have hsum_r : (((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) +
          (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum
      field_simp [hN_pos.ne']; linarith
    rw [hdiff]
    have hsub_ε :
        (Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3)) ⊆
        (Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε' (2 * k + 3)) := by
      intro k hk; rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, fun hok => hk.2 (himp (2 * k + 3) (by omega) hok)⟩
    have hle_ε' :
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter (fun k => ¬ NoAxbCyclesSubSqrt ε' (2 * k + 3))).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_ε) (le_of_lt hN_pos)
    have hquant := param_sub_sqrt_quantitative_error ε' hε'_pos hε'_half N hN_ge1
    have hterm1 : Cε * (N : ℝ) ^ (-2 * ε') < δ / 2 := by
      have hbase_pos : 0 < 2 * Cε / δ := by positivity
      have hN_gt : (2 * Cε / δ) ^ (1 / (2 * ε')) < (N : ℝ) :=
        lt_of_lt_of_le hN1 (by exact_mod_cast hN_geN1)
      have hpow_gt : 2 * Cε / δ < (N : ℝ) ^ (2 * ε') := by
        have h1 := Real.rpow_lt_rpow (by positivity) hN_gt (by linarith : (0 : ℝ) < 2 * ε')
        rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (by linarith), Real.rpow_one] at h1
        exact h1
      have hneg : (N : ℝ) ^ (-2 * ε') = ((N : ℝ) ^ (2 * ε'))⁻¹ := by
        rw [show (-2 * ε' : ℝ) = -(2 * ε') by ring, Real.rpow_neg (le_of_lt hN_pos)]
      rw [hneg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hδ).mp hpow_gt
      linarith
    have hterm2 : ((1 + 2 * Nat.log 2 (2 * N + 1) : ℕ) : ℝ) / (N : ℝ) < δ / 2 := by
      set R := Nat.log 2 (2 * N + 1)
      have hR_ge : 2 * (K2 + 4) ≤ R := by
        have h1 : 2 ^ (2 * (K2 + 4)) ≤ N := le_trans (le_max_right _ _) hN_geN2
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have h2R_le3N : 2 ^ R ≤ 3 * N := by
        have h2R_le : 2 ^ R ≤ 2 * N + 1 := Nat.pow_log_le_self 2 (show 2 * N + 1 ≠ 0 by omega); omega
      have h8 : (1 + 2 * R) * 2 ^ (R / 2) ≤ 8 * 2 ^ R := by
        have haux : ∀ t : ℕ, (1 + 2 * (2 * t + 1)) * 2 ^ t ≤ 8 * 2 ^ (2 * t) := by
          intro t; induction t with
          | zero => decide
          | succ t ih =>
            have h1 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
              rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
            have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
            have h3 : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [h1, h2]
            calc (1 + 2 * (2 * (t + 1) + 1)) * (2 * 2 ^ t)
                = 2 * ((1 + 2 * (2 * t + 1)) * 2 ^ t) + 8 * 2 ^ t := by ring
              _ ≤ 2 * (8 * 2 ^ (2 * t)) + 8 * 2 ^ (2 * t) :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (Nat.mul_le_mul_left 8 h3)
              _ ≤ 8 * (4 * 2 ^ (2 * t)) := by omega
        have hle1 : 1 + 2 * R ≤ 1 + 2 * (2 * (R / 2) + 1) := by omega
        have hle2 : 2 ^ (2 * (R / 2)) ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) (by omega)
        exact le_trans (Nat.mul_le_mul_right _ hle1) (le_trans (haux (R / 2)) (Nat.mul_le_mul_left 8 hle2))
      have hmul_N : ((1 + 2 * R : ℕ) : ℝ) * (2 ^ (R / 2) : ℝ) ≤ 24 * (N : ℝ) := by
        have hnat : (1 + 2 * R) * 2 ^ (R / 2) ≤ 24 * N :=
          le_trans h8 (le_trans (Nat.mul_le_mul_left 8 h2R_le3N) (by omega))
        exact_mod_cast hnat
      have h2half_pos : (0 : ℝ) < (2 ^ (R / 2) : ℝ) := by positivity
      have hdiv_le : ((1 + 2 * R : ℕ) : ℝ) / (N : ℝ) ≤ 24 / (2 ^ (R / 2) : ℝ) := by
        rw [div_le_div_iff₀ hN_pos h2half_pos]; linarith
      have h24_lt : (24 : ℝ) / (2 ^ (R / 2) : ℝ) < δ / 2 := by
        rw [div_lt_iff₀ h2half_pos]
        have hK2_lt : (16 : ℝ) < δ * (K2 : ℝ) := by
          have := (div_lt_iff₀ hδ).mp hK2; linarith
        have h2ge : 3 * K2 + 12 ≤ 2 ^ (R / 2) := by
          have h1 : K2 + 4 ≤ R / 2 := by omega
          have hpow : ∀ t : ℕ, 4 ≤ t → 3 * t ≤ 2 ^ t := by
            intro t ht; induction t with
            | zero => omega
            | succ t ih =>
              by_cases h4 : 4 ≤ t
              · rw [pow_succ']; have := ih h4; omega
              · have : t = 3 := by omega
                subst this; decide
          have := hpow (R / 2) (by omega)
          omega
        have h2ge_r : 3 * (K2 : ℝ) + 12 ≤ (2 ^ (R / 2) : ℝ) := by exact_mod_cast h2ge
        nlinarith
      exact lt_of_le_of_lt hdiv_le h24_lt
    exact lt_of_le_of_lt (le_trans hle_ε' hquant) (by linarith)
  · have hle_r : (((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hgood_le
    rw [sub_nonneg, div_le_one hN_pos]; exact hle_r

end SubSqrtDensityOne

/-! ## §4. Exhaustive Concrete Octave Witness Certificates (`[IN3A]`) & Master Capstone -/

section ConcreteOctavesAndMaster

/-- Fast pure-`ℕ` Boolean checker for `∃ m ∈ [2..M], hasPow2Between m u` (`[IN3A]`). -/
def hasPow2BetweenUpTo (M u : ℕ) : Bool :=
  (List.range (M - 1)).any (fun j => let m := j + 2; decide (2 ^ (Nat.log 2 (u ^ m) + 1) < (u + 1) ^ m))

theorem hasPow2BetweenUpTo_eq_true_iff (M u : ℕ) (hu : 1 ≤ u) :
    hasPow2BetweenUpTo M u = true ↔ ∃ m ∈ Finset.Icc 2 M, hasPow2Between m u := by
  unfold hasPow2BetweenUpTo
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, hlt⟩
    exact ⟨j + 2, ⟨by omega, by omega⟩, (hasPow2Between_iff_log (j + 2) u hu).mpr hlt⟩
  · rintro ⟨m, ⟨hm2, hmM⟩, hpow⟩
    exact ⟨m - 2, by omega, by
      have hm_eq : m - 2 + 2 = m := by omega
      rw [hm_eq]; exact (hasPow2Between_iff_log m u hu).mp hpow⟩

/-- Concrete `[IN3A]` octave certificates (simultaneous `2 ≤ m ≤ M`, exact `hasPow2BetweenUpTo` counts):
- `r = 6, M = 5`: `9 / 32` (`71.88%` clean!),
- `r = 8, M = 8`: `21 / 128` (`83.59%` clean!),
- `r = 10, M = 12`: `45 / 512` (`91.21%` clean!). -/
theorem param_in3a_concrete_octave_certificates :
    ((Finset.Ico (2 ^ 5) (2 ^ 6)).filter (fun u => hasPow2BetweenUpTo 5 u = true)).card = 9 ∧
    ((Finset.Ico (2 ^ 7) (2 ^ 8)).filter (fun u => hasPow2BetweenUpTo 8 u = true)).card = 21 ∧
    ((Finset.Ico (2 ^ 9) (2 ^ 10)).filter (fun u => hasPow2BetweenUpTo 12 u = true)).card = 45 := by
  decide

open scoped Classical in
/-- **MASTER CAPSTONE (`[IN3A]` — Growing `a^(1/2 - ε)` Simultaneous `100%` Natural-Density-1 Theorem, ZERO PNT, ZERO Baker)**:
Unifies:
1. Exact per-`m` octave bound (`∀ r ≥ 1, ∀ m ≥ 2`: `≤ m - 1` odd `a` per octave have ANY primitive `m`-cycle);
2. Exact simultaneous all-cycle octave bound (`∀ r ≥ 2, ∀ M`: `≤ M * (M - 1) / 2 + 2` odd `a` per octave have ANY `AxbMCycle` with `1 ≤ C.K ≤ M`);
3. Pure-`ℕ` cube-root (`1 ≤ C.K ≤ a^(1/3)`) `100%` natural density `1` (`param_cube_root_natural_density_one`);
4. Critical `√(a / D)` positive-density octave bound (`≤ 2^r / D + 2`);
5. **ULTIMATE `∀ ε > 0` `a^(1/2 - ε)` SIMULTANEOUS `100%` NATURAL-DENSITY-1 THEOREM** (`param_sub_sqrt_natural_density_one`),
   with explicit `O(N^(-2ε))` error (`param_sub_sqrt_quantitative_error`) and concrete `[IN3A]` octave certificates (`9/32, 21/128, 45/512`)! -/
theorem growing_sqrt_a_density_one_all_cycles_master :
    (∀ r m : ℕ, 1 ≤ r → 2 ≤ m →
      ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter
        (fun u => ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Nonempty (SyrOddCycleAny (2 * u + 1) s m))).card ≤ m - 1) ∧
    (∀ r M : ℕ, 2 ≤ r →
      ((Finset.Ico (2 ^ (r - 1)) (2 ^ r)).filter (fun u => ¬ NoAxbCyclesUpToG M (2 * u + 1))).card ≤
        M * (M - 1) / 2 + 2) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun k => NoAxbCyclesCubeRoot (2 * k + 3))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => NoAxbCyclesSubSqrt ε (2 * k + 3))).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1)) ∧
    (((Finset.Ico (2 ^ 5) (2 ^ 6)).filter (fun u => hasPow2BetweenUpTo 5 u = true)).card = 9 ∧
     ((Finset.Ico (2 ^ 7) (2 ^ 8)).filter (fun u => hasPow2BetweenUpTo 8 u = true)).card = 21 ∧
     ((Finset.Ico (2 ^ 9) (2 ^ 10)).filter (fun u => hasPow2BetweenUpTo 12 u = true)).card = 45) :=
  ⟨param_octave_m_cycle_bad_card_le,
   param_octave_all_cycles_upto_bad_card_le,
   param_cube_root_natural_density_one,
   param_sub_sqrt_natural_density_one,
   param_in3a_concrete_octave_certificates⟩

end ConcreteOctavesAndMaster

end GrowingSqrtADensityOneAllCyclesZeroPNT

end
