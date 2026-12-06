module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TaoDivergence
public import Collatz.UniversalBasin
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.KrasikovLagariasK13TreeAndFirstThirdCert
public import Collatz.KrasikovLagariasEightySixHundredthsPiOneBound
public import Collatz.FiveXSevenXFractalBasinAndThreeXMinusOneMultiBasinBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal `0.860` Basin Bounds and Fractal Zero-One Power-Law Dichotomies (`3x+1`, `5x+1`, `7x+1`, `3x-1`)

This module upgrades our unconditional zero-one power-law dichotomies from `0.852` to our new
`K = 13` record **`γ = 43 / 50 = 0.860`**, and establishes the first-ever unconditional fractal
basin zero-one power-law dichotomies for supercritical `5x + 1` (`3/8`), `7x + 1` (`1/5`), and
negative-Collatz `3x - 1` (`7/10`), reusing all four frozen Phase 22 certificates with zero
certificate duplication:

1. **§1 Universal Backward-Closed `3x + 1` Discrete-Mellin Engine & `γ = 43/50 = 0.860` Zero-One Laws**:
   - Proves that the pure `ℕ`/`ℚ` discrete-Mellin `2`-step difference inequality holds for **every**
     backward-closed predicate `P : ℕ → Prop` (`∀ n ≥ 1, P (collatzStep n) → P n`), using only
     even/odd parity disjointness and backward injectivity of `m ↦ 2 * m` and `m ↦ (2 * m - 1) / 3`.
   - Reuses `klTree13_check` (`531,441` states) to prove `backwardTree_card_lower_bound_0860_nat` /
     `_real` for **every** `a ≥ 1` with `3 ∤ a` (strictly generalizing `CycleFree`), plus all four
     `3x + 1` zero-one power-law dichotomies and contrapositive little-`o` reductions upgraded to
     `43 / 50 = 0.860` (`¬ ReachesOne`, `DivergentOrbit`, `ReachesNontrivialCycle`,
     `OscillatingUnboundedOrbit`).
2. **§2 Supercritical `5x + 1` (`3/8`) and `7x + 1` (`1/5`) Universal Fractal Zero-One Dichotomies**:
   - Generalizes the `(a, ord₂)`-adic discrete-Mellin engine to arbitrary backward-closed predicates
     under `collatzA a`, reusing `kl5K5_cert_witness` (`625` states, `γ = 3/8`) and
     `kl7K4_cert_witness` (`343` states, `γ = 1/5`).
   - Certifies the three pairwise-disjoint `5x + 1` cycle basins `{1}`, `{13}` (`7`-cycle), and
     `{17}` (`7`-cycle) all unconditionally growing at least as `c · X^{3/8}`, alongside universal
     zero-one dichotomies for `collatz5`-invariant and `collatz7`-invariant predicates.
3. **§3 Negative-Collatz `3x - 1` Universal Zero-One Dichotomies (`γ = 7/10 = 0.700`)**:
   - Generalizes the zero-discrepancy `3x - 1` discrete-Mellin engine to arbitrary backward-closed
     predicates on `n ≥ 2`, reusing `kl9_3m_cert_witness` (`6,561` states, `γ = 7/10`) to prove
     universal `3 ∤ a` backward-tree bounds, `orbit_invariant3m_zero_one_seven_tenths`, and
     zero-one laws for escaping all three known basins `{1}, {5, 7}, {17..136}` and for `3x - 1`
     divergent orbits.
4. **§4 Master Capstone**:
   - `universal_basin_eighty_six_hundredths_and_fractal_zero_one_dichotomies_master`.
-/

@[expose] public section

/-!
## 1. Universal Backward-Closed `3x + 1` Engine and `γ = 43 / 50 = 0.860` Zero-One Laws
-/

/-- Counting function `|{n ∈ [1..x] : P n}|` for an arbitrary predicate `P : ℕ → Prop`. -/
noncomputable def piPred (P : ℕ → Prop) (x : ℕ) : ℕ :=
  letI := Classical.decPred P
  ((Finset.Icc 1 x).filter P).card

/-- Residue-class counting function `|{n ∈ [1..x] : n % M = r ∧ P n}|`. -/
noncomputable def piPredMod (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  letI := Classical.decPred P
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ P n)).card

/-- Counting function `|{n ∈ [1..x] : ReachesA a target n}|` for a target basin of `collatzA a`. -/
noncomputable def piBasinA (a target x : ℕ) : ℕ :=
  piPred (ReachesA a target) x

/-- Divergence to `+∞` under `collatzA a`. -/
def DivergentOrbitA (a n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ≤ ((collatzA a)^[k]) n

/-- Divergence to `+∞` under `collatz5`. -/
def DivergentOrbit5 (n : ℕ) : Prop := DivergentOrbitA 5 n

/-- Divergence to `+∞` under `collatz7`. -/
def DivergentOrbit7 (n : ℕ) : Prop := DivergentOrbitA 7 n

/-- Divergence to `+∞` under negative-Collatz `collatz3m`. -/
def DivergentOrbit3m (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ≤ (collatz3m^[k]) n

/-- Escaping all three known positive cycle basins `{1}`, `{5, 7}`, `{17..136}` of `3x - 1`. -/
def EscapesKnown3mBasins (n : ℕ) : Prop :=
  ¬ Reaches3m 1 n ∧ ¬ Reaches3m 5 n ∧ ¬ Reaches3m 17 n

section SharedPredHelpers

open scoped Classical

private noncomputable def piPredEvenMod (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n)).card

private noncomputable def piPredOddMod (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)).card

private theorem piPred_eq_filter_card {P : ℕ → Prop} [DecidablePred P] (x : ℕ) :
    piPred P x = ((Finset.Icc 1 x).filter P).card := by
  unfold piPred; congr 1; ext n; simp

private theorem piPred_mono {P : ℕ → Prop} {x y : ℕ} (h : x ≤ y) : piPred P x ≤ piPred P y := by
  unfold piPred; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredMod_mono {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredMod P M r x ≤ piPredMod P M r y := by
  unfold piPredMod; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredMod_zero_of_lt {P : ℕ → Prop} {M r x : ℕ} (hr : x < r) :
    piPredMod P M r x = 0 := by
  unfold piPredMod; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcond; simp only [Finset.mem_Icc] at hn
  have hmod_le : n % M ≤ n := Nat.mod_le n M
  omega

private theorem piPredMod_split_parity (P : ℕ → Prop) (M r x : ℕ) :
    piPredMod P M r x = piPredEvenMod P M r x + piPredOddMod P M r x := by
  unfold piPredMod piPredEvenMod piPredOddMod
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n))
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hP⟩
    by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hP⟩
    · right; exact ⟨hI, hm, by omega, hP⟩
  · rintro (⟨hI, hm, _, hP⟩ | ⟨hI, hm, _, hP⟩) <;> exact ⟨hI, hm, hP⟩

private theorem mul_mod_eq_cancel_ub {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega

private theorem rat_pow_ge_one_add_mul_ub {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have hq_nn : 0 ≤ q := by linarith
    have hmul : q * (1 + (n : ℚ) * (q - 1)) ≤ q * q ^ n := mul_le_mul_of_nonneg_left ih hq_nn
    have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
    push_cast; nlinarith only [hmul, hsq]

private theorem exists_tSeed_ge_nat {rho : ℚ} (hrho : 1 < rho) (b : ℕ) :
    ∃ tSeed : ℕ, (b : ℚ) ≤ rho ^ tSeed := by
  let tSeed := Nat.ceil ((b : ℚ) / (rho - 1))
  refine ⟨tSeed, ?_⟩
  have h1 : (b : ℚ) / (rho - 1) ≤ (tSeed : ℚ) := Nat.le_ceil _
  have h2 : (b : ℚ) ≤ (tSeed : ℚ) * (rho - 1) := (div_le_iff₀ (by linarith)).mp h1
  have h3 := rat_pow_ge_one_add_mul_ub (le_of_lt hrho) tSeed
  linarith only [h2, h3]

private theorem piPredEvenMod_ge_of_double {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piPredMod P M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piPredEvenMod P M r ⌊q⌋₊ := by
  unfold piPredMod piPredEvenMod
  by_cases hq : 0 ≤ q
  · have hq2 : 0 ≤ q / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => 2 * m) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_le : (m : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hm.1.2
      have h2m_le : ((2 * m : ℕ) : ℚ) ≤ q := by push_cast; linarith only [hm_le]
      exact ⟨⟨by omega, (Nat.le_floor_iff hq).mpr h2m_le⟩,
        (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1, by omega, hdouble m hm.1.1 hm.2.2⟩
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
  · have hq0 : q / 2 ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos hq0]
    simp

private theorem sum_piPredOddMod_fiber_collapse (P : ℕ → Prop) (a M1 : ℕ) (ha : 0 < a) (hM1 : 0 < M1)
    (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ s : Fin a, piPredOddMod P (a * M1) (c0 + s.val * M1) x =
      ((Finset.Icc 1 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a)) : Set (Fin a))
      (fun s : Fin a =>
        (Finset.Icc 1 x).filter (fun n => n % (a * M1) = c0 + s.val * M1 ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + s₁.val * M1 = c0 + s₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piPredOddMod
  rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 a), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hP⟩
  · rintro ⟨hI, hm1, hodd, hP⟩
    have hdiv_lt : (n % (a * M1)) / M1 < a := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by nlinarith)
    refine ⟨⟨(n % (a * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hP⟩
    have hmod2 : (n % (a * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 a)]; exact hm1
    have hq := Nat.mod_add_div (n % (a * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq
    exact hq.symm

end SharedPredHelpers

section UniversalCollatz0860

open scoped Classical

private theorem piPredMod_le_sum_odd_fiber_3 {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {k a : ℕ} (hk : 2 ≤ k) (_ha : a < 3 ^ k) (ha3 : a % 3 = 2) (y : ℚ) :
    piPredMod P (3 ^ k) a ⌊(3 * y + 1) / 2⌋₊ ≤
      ∑ j : Fin 3, piPredOddMod P (3 ^ k) (((2 * a - 1) / 3) % 3 ^ (k - 1) + j.val * 3 ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := 3 ^ (k - 1)
  let c0 := ((2 * a - 1) / 3) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 3 ^ k = 3 * M1 := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have ha2 : 2 ≤ a := by omega
  have hsum_eq :
      ∑ j : Fin 3, piPredOddMod P (3 ^ k) (c0 + j.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
    rw [hM_eq]; exact sum_piPredOddMod_fiber_collapse P 3 M1 (by decide) hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piPredMod
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ (3 * y + 1) / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / 3) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm2 : 2 ≤ m := by
        have hdm : m / 3 ^ k * 3 ^ k + m % 3 ^ k = m := Nat.div_add_mod' m (3 ^ k)
        have hge : a ≤ m := by rw [← hm.2.1]; exact le_of_le_of_eq (Nat.le_add_left _ _) hdm
        omega
      have hm3 : m % 3 = 2 := by
        have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
        rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, ha3]
      let n := (2 * m - 1) / 3
      have h3n : 3 * n + 1 = 2 * m := by dsimp [n]; omega
      have hn_odd : n % 2 = 1 := by omega
      have hm_le : (m : ℚ) ≤ (3 * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have hq : 3 * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast h3n
        linarith only [hm_le, hq]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := M1 * (m / 3 ^ k)
        have h3k_um : 3 ^ k * (m / 3 ^ k) = 3 * um := by dsimp [um]; rw [hM_eq]; ring
        have hm_decomp : m = a + 3 * um := by
          have hdm := (Nat.mod_add_div m (3 ^ k)).symm
          rw [hm.2.1] at hdm; linarith
        have ha3' : 3 * ((2 * a - 1) / 3) = 2 * a - 1 := by omega
        have h2a_sub : 2 * a - 1 + 1 = 2 * a := by omega
        have h2m_sub1 : 2 * m - 1 + 1 = 2 * m := by omega
        have h2m_sub : 2 * m - 1 = 3 * ((2 * a - 1) / 3 + 2 * um) := by linarith
        have hquot : n = (2 * a - 1) / 3 + 2 * M1 * (m / 3 ^ k) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ (by decide)]; dsimp [um]; ring
        rw [hquot, show 2 * M1 * (m / 3 ^ k) = M1 * (2 * (m / 3 ^ k)) by ring, Nat.add_mul_mod_self_left]
      have hP2m : P (2 * m) := hback (2 * m) (by omega)
        (by rw [collatzStep_even (by omega), Nat.mul_div_cancel_left m (by decide)]; exact hm.2.2)
      have hPn : P n := hback n (by omega) (by rw [collatzStep_odd hn_odd, h3n]; exact hP2m)
      exact ⟨⟨by omega, (Nat.le_floor_iff hy).mpr hn_le⟩, hn_mod_c0, hn_odd, hPn⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
      have h1 : m₁ % 3 = 2 := by rw [← Nat.mod_mod_of_dvd m₁ hd, hm₁.2.1, ha3]
      have h2 : m₂ % 3 = 2 := by rw [← Nat.mod_mod_of_dvd m₂ hd, hm₂.2.1, ha3]
      have he1 : 3 * ((2 * m₁ - 1) / 3) + 1 = 2 * m₁ := by omega
      have he2 : 3 * ((2 * m₂ - 1) / 3) + 1 = 2 * m₂ := by omega
      have heq' : (2 * m₁ - 1) / 3 = (2 * m₂ - 1) / 3 := heq
      omega
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hfl : ⌊(3 * y + 1) / 2⌋₊ = 0 := by
      by_cases hneg : (3 * y + 1) / 2 ≤ 0
      · exact Nat.floor_of_nonpos hneg
      · have hlt : ⌊(3 * y + 1) / 2⌋₊ < 1 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr (by linarith)
        omega
    rw [hfl, Finset.Icc_eq_empty (by decide), Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le _

private theorem next4_mod_spec_ub (k i : ℕ) (hk : 2 ≤ k) :
    (4 * (3 * i + 2)) % 3 ^ k = 3 * next4Idx k i + 2 := by
  have hM : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  have hdiv : 4 * i + 2 = next4Idx k i + 3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1)) := by
    dsimp [next4Idx]; exact (Nat.mod_add_div (4 * i + 2) (3 ^ (k - 1))).symm
  have h3_mul : 3 * (3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1))) = 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by
    rw [hM]; ring
  have h4eq : 4 * (3 * i + 2) = 3 * next4Idx k i + 2 + 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by linarith
  have hlt : next4Idx k i < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hM]; omega)]

private theorem next4Idx_bijective_ub (k : ℕ) (hk : 2 ≤ k) :
    ∀ j ∈ Finset.range (3 ^ (k - 1)), ∃! i ∈ Finset.range (3 ^ (k - 1)), next4Idx k i = j := by
  let N := 3 ^ (k - 1)
  have h3k_odd := three_pow_odd k
  intro j hj; rw [Finset.mem_range] at hj
  have hM : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3j_lt : 3 * j + 2 < 3 ^ k := by rw [hM]; omega
  let x := inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2))
  have h4x : (4 * x) % 3 ^ k = 3 * j + 2 := by
    have h1 := two_mul_inv2Mod h3k_odd h3j_lt
    have h2 := two_mul_inv2Mod h3k_odd (inv2Mod_lt h3k_odd h3j_lt)
    calc (4 * x) % 3 ^ k = (2 * (2 * x)) % 3 ^ k := by ring_nf
      _ = (2 * ((2 * x) % 3 ^ k)) % 3 ^ k := (Nat.mul_mod_mod 2 (2 * x) (3 ^ k)).symm
      _ = (2 * inv2Mod (3 ^ k) (3 * j + 2)) % 3 ^ k := by dsimp [x]; rw [h2]
      _ = 3 * j + 2 := h1
  have hx_lt : x < 3 ^ k := inv2Mod_lt h3k_odd (inv2Mod_lt h3k_odd h3j_lt)
  have hx_mod3 : x % 3 = 2 := by
    have hd : 3 ∣ 3 ^ k := by rw [hM]; exact dvd_mul_right 3 N
    have h4mod3 : (4 * x) % 3 = (3 * j + 2) % 3 := by rw [← Nat.mod_mod_of_dvd (4 * x) hd, h4x]
    omega
  let i0 := x / 3
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; omega
  have hx_eq : x = 3 * i0 + 2 := by omega
  have hnxt : next4Idx k i0 = j := by
    have hspec := next4_mod_spec_ub k i0 hk
    rw [← hx_eq, h4x] at hspec; rw [hM] at h3j_lt
    have : 3 * next4Idx k i0 + 2 = 3 * j + 2 := hspec.symm; omega
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩; rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (4 * i₁ + 2) % N = (4 * i0 + 2) % N := hi₁_eq.trans hnxt.symm
  have h4i : (4 * i₁) % N = (4 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 4 * (i0 - i₁) := by
        have hsub : (4 * i0 + 2) - (4 * i₁ + 2) = 4 * (i0 - i₁) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 4 * (i₁ - i0) := by
        have hsub : (4 * i₁ + 2) - (4 * i0 + 2) = 4 * (i₁ - i0) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel_ub (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hi₁_mem hi0_lt h4i

private theorem sum_inv2_triple_eq_fiber_pred (P : ℕ → Prop) (k r c0 x : ℕ) (hk : 2 ≤ k)
    (hr : r < 3 ^ (k - 2)) (hc0 : c0 < 3 ^ (k - 1))
    (hrel : (2 * c0) % 3 ^ (k - 1) = (3 * r + 2) % 3 ^ (k - 1)) :
    ∑ t : Fin 3, piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * 3 ^ (k - 2)) + 2)) x =
      ∑ j : Fin 3, piPredOddMod P (3 ^ k) (c0 + j.val * 3 ^ (k - 1)) x := by
  let N1 := 3 ^ (k - 2)
  let N := 3 ^ (k - 1)
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hN_odd := three_pow_odd (k - 1)
  have h3r2 : 3 * r + 2 < N := by rw [hN_eq]; omega
  rw [h3k_eq, sum_piPredOddMod_fiber_collapse P 3 N (by decide) hN_pos c0 x hc0, ← h3k_eq]
  have hlt_triple : ∀ (t : Fin 3), 3 * (r + t.val * N1) + 2 < 3 ^ k := fun t => by
    have : r + t.val * N1 < N := by rw [hN_eq]; have := t.isLt; nlinarith
    rw [h3k_eq]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun t : Fin 3 =>
        (Finset.Icc 1 x).filter (fun n => n % 3 ^ k = inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2) ∧ n % 2 = 1 ∧ P n)) := by
    intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 * z) % 3 ^ k) (h1.2.1.symm.trans h2.2.1)
    rw [two_mul_inv2Mod h3k_odd (hlt_triple t₁), two_mul_inv2Mod h3k_odd (hlt_triple t₂)] at heq
    have hmulN1 : t₁.val * N1 = t₂.val * N1 := by omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hN1_pos hmulN1))
  unfold piPredOddMod; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨t, hI, hmod, hodd, hP⟩
    have h2n := (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mpr hmod
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have h2n_N : (2 * n) % N = 3 * r + 2 := by
      rw [← Nat.mod_mod_of_dvd (2 * n) hd, h2n]
      rw [show 3 * (r + t.val * N1) + 2 = (3 * r + 2) + N * t.val by rw [hN_eq]; ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
    have hcongr : (2 * (n % N)) % N = (2 * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt h3r2]
    exact ⟨hI, mul_mod_eq_cancel_ub (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))
      (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 * n) % N = 3 * r + 2 := by
      calc (2 * n) % N = (2 * (n % N)) % N := (Nat.mul_mod_mod 2 n N).symm
        _ = (2 * c0) % N := by rw [hn_N]
        _ = (3 * r + 2) % N := hrel
        _ = 3 * r + 2 := Nat.mod_eq_of_lt h3r2
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hdiv : (2 * n) % 3 ^ k = 3 * r + 2 + N * (((2 * n) % 3 ^ k) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 * n) hd
      have hq := (Nat.mod_add_div ((2 * n) % 3 ^ k) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 * n) % 3 ^ k) / N < 3 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← h3k_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let t : Fin 3 := ⟨((2 * n) % 3 ^ k) / N, hq_lt⟩
    refine ⟨t, hI, ?_, hodd, hP⟩
    refine (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mp ?_
    rw [hdiv]; dsimp [t]; rw [hN_eq]; ring

/-- **Universal Backward-Closed `2`-Step Difference Inequality (`3x + 1`)**: holds for EVERY
backward-closed predicate `P : ℕ → Prop` (`∀ n ≥ 1, P (collatzStep n) → P n`), using only
parity disjointness and backward injectivity. -/
theorem two_step_weighted_diff_ineq_pred {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) {q : ℚ} (_hq : 0 ≤ q) :
    ∑ i ∈ Finset.range (3 ^ (k - 1)),
        c (next4Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊q / 4⌋₊
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0)
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piPredMod P (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
  let N := 3 ^ (k - 1)
  let N1 := 3 ^ (k - 2)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hdouble : ∀ m, 1 ≤ m → P m → P (2 * m) := fun m hm hPm =>
    hback (2 * m) (by omega) (by rw [collatzStep_even (by omega), Nat.mul_div_cancel_left m (by decide)]; exact hPm)
  have hsplit_le : ∀ i ∈ Finset.range N,
      piPredMod P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2))) ⌊q / 4⌋₊
      + piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊
      + piPredOddMod P (3 ^ k) (3 * i + 2) ⌊q⌋₊
      ≤ piPredMod P (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
    intro i hi; rw [Finset.mem_range] at hi
    have hlt1 : 3 * i + 2 < 3 ^ k := by rw [h3k_eq]; omega
    have hlt2 : inv2Mod (3 ^ k) (3 * i + 2) < 3 ^ k := inv2Mod_lt h3k_odd hlt1
    have hs1 := piPredMod_split_parity P (3 ^ k) (3 * i + 2) ⌊q⌋₊
    have he1 := piPredEvenMod_ge_of_double hdouble h3k_odd hlt1 q
    have hs2 := piPredMod_split_parity P (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊
    have he2 := piPredEvenMod_ge_of_double hdouble h3k_odd hlt2 (q / 2)
    rw [show q / 2 / 2 = q / 4 by ring] at he2
    omega
  have hrhs_ge :
      (∑ i ∈ Finset.range N, c i * piPredMod P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2))) ⌊q / 4⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddMod P (3 ^ k) (3 * i + 2) ⌊q⌋₊)
      ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmul := Nat.mul_le_mul_left (c i) (hsplit_le i hi)
    linarith only [hmul]
  have hterm1 :
      ∑ i ∈ Finset.range N, c (next4Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊q / 4⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredMod P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2))) ⌊q / 4⌋₊ := by
    refine Finset.sum_bij (fun i _ => next4Idx k i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next4Idx_bijective_ub k hk (next4Idx k i₁) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next4Idx_bijective_ub k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have h3i_lt : 3 * i + 2 < 3 ^ k := by rw [h3k_eq]; omega
      have hinv4_mod : inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * next4Idx k i + 2)) = 3 * i + 2 := by
        have hlt_n : next4Idx k i < N := Nat.mod_lt (4 * i + 2) hN_pos
        have hlt_m : 3 * next4Idx k i + 2 < 3 ^ k := by rw [h3k_eq]; omega
        have h4eq := next4_mod_spec_ub k i hk
        have hstep1 : inv2Mod (3 ^ k) (3 * next4Idx k i + 2) = (2 * (3 * i + 2)) % 3 ^ k :=
          ((two_mul_mod_eq_iff_inv2 h3k_odd hlt_m (m := 2 * (3 * i + 2))).mp (by
            rw [show 2 * (2 * (3 * i + 2)) = 4 * (3 * i + 2) by ring]; exact h4eq)).symm
        rw [hstep1]
        have := (two_mul_mod_eq_iff_inv2 h3k_odd (Nat.mod_lt (2 * (3 * i + 2)) (Nat.pow_pos (by decide))) (m := 3 * i + 2)).mp rfl
        rw [Nat.mod_eq_of_lt h3i_lt] at this; exact this.symm
      rw [hinv4_mod]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range N1, ∑ t : Fin 3, f (r + t.val * N1) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 3) _ => p.1 + p.2.val * N1) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; have := p.2.isLt; rw [hN_eq]; nlinarith
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + t₁.val * N1) / N1 = (r₂ + t₂.val * N1) / N1 := congrArg (· / N1) heq
      have hmod : (r₁ + t₁.val * N1) % N1 = (r₂ + t₂.val * N1) % N1 := congrArg (· % N1) heq
      rw [Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_t : j / N1 < 3 := by rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % N1, ⟨j / N1, hlt_t⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hN1_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / N1) N1, Nat.mod_add_div]
    · intro _ _; rfl
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2)) ⌊q / 2⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((4 * q_idx) % N1) * piPredMod P (3 ^ k) (9 * q_idx + 2) ⌊(3 / 4 : ℚ) * q⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi
        rw [show r1Idx k i = (4 * (i / 3)) % N1 from rfl, show 3 * i + 2 = 9 * (i / 3) + 2 by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2)) ⌊q / 2⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddMod P (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2)) ⌊q / 2⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (4 * q_idx) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      exact mul_mod_eq_cancel_ub (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hq₁ hq₂ heq
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      let r := (4 * q_idx) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := 9 * q_idx + 2
      have ha_lt : a < 3 ^ k := by rw [h3k_eq, hN_eq]; omega
      have hfib := piPredMod_le_sum_odd_fiber_3 hback hk ha_lt (by omega) (q / 2)
      let c0 := ((2 * a - 1) / 3) % N
      have h2a_div : (2 * a - 1) / 3 = 6 * q_idx + 1 := by dsimp [a]; omega
      have hrel : (2 * c0) % N = (3 * r + 2) % N := by
        have h4q : 4 * q_idx = r + N1 * ((4 * q_idx) / N1) := (Nat.mod_add_div (4 * q_idx) N1).symm
        have h2c : 2 * (6 * q_idx + 1) = 3 * r + 2 + N * ((4 * q_idx) / N1) := by
          have : 3 * (N1 * ((4 * q_idx) / N1)) = N * ((4 * q_idx) / N1) := by rw [hN_eq]; ring
          linarith
        calc (2 * c0) % N = (2 * (6 * q_idx + 1)) % N := by dsimp [c0]; rw [h2a_div, Nat.mul_mod_mod]
          _ = (3 * r + 2 + N * ((4 * q_idx) / N1)) % N := by rw [h2c]
          _ = (3 * r + 2) % N := Nat.add_mul_mod_self_left _ _ _
      rw [sum_inv2_triple_eq_fiber_pred P k r c0 ⌊q / 2⌋₊ hk hr_lt (Nat.mod_lt _ hN_pos) hrel]
      refine Nat.mul_le_mul_left _ (le_trans ?_ hfib)
      exact piPredMod_mono (Nat.floor_mono (by linarith))
    · exact fun _ _ _ => Nat.zero_le _
  have hterm3 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddMod P (3 ^ k) (3 * j + 2) ⌊q⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredMod P (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((2 * q_idx + 1) % N1) * piPredMod P (3 ^ k) (9 * q_idx + 8) ⌊(3 / 2 : ℚ) * q⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi
        rw [show r3Idx k i = (2 * (i / 3) + 1) % N1 from rfl, show 3 * i + 2 = 9 * (i / 3) + 8 by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddMod P (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddMod P (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (2 * q_idx + 1) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      have h2q : (2 * q₁) % N1 = (2 * q₂) % N1 := by
        by_cases hle : q₁ ≤ q₂
        · have hd : N1 ∣ 2 * (q₂ - q₁) := by
            have hsub : (2 * q₂ + 1) - (2 * q₁ + 1) = 2 * (q₂ - q₁) := by omega
            rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
          have : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt
            ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₂ = q₁ by omega]
        · have hd : N1 ∣ 2 * (q₁ - q₂) := by
            have hsub : (2 * q₁ + 1) - (2 * q₂ + 1) = 2 * (q₁ - q₂) := by omega
            rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
          have : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt
            ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₁ = q₂ by omega]
      exact mul_mod_eq_cancel_ub (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) hq₁ hq₂ h2q
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      let r := (2 * q_idx + 1) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := 9 * q_idx + 8
      have ha_lt : a < 3 ^ k := by rw [h3k_eq, hN_eq]; omega
      have hfib := piPredMod_le_sum_odd_fiber_3 hback hk ha_lt (by omega) q
      have hc0_eq : ((2 * a - 1) / 3) % N = 3 * r + 2 := by
        have h2a_div : (2 * a - 1) / 3 = 6 * q_idx + 5 := by dsimp [a]; omega
        have h2q : 2 * q_idx + 1 = r + N1 * ((2 * q_idx + 1) / N1) := (Nat.mod_add_div _ N1).symm
        have hrel : 6 * q_idx + 5 = 3 * r + 2 + N * ((2 * q_idx + 1) / N1) := by
          have : 3 * (N1 * ((2 * q_idx + 1) / N1)) = N * ((2 * q_idx + 1) / N1) := by rw [hN_eq]; ring
          linarith
        have h3r2 : 3 * r + 2 < N := by rw [hN_eq]; omega
        rw [h2a_div, hrel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
      rw [hc0_eq] at hfib
      have hr_sum_le :
          piPredMod P (3 ^ k) a ⌊(3 * q + 1) / 2⌋₊ ≤
            ∑ t : Fin 3, piPredOddMod P (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ := by
        refine le_trans hfib (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
        rw [show 3 * r + 2 + t.val * N = 3 * (r + t.val * N1) + 2 by rw [hN_eq]; ring]
      refine Nat.mul_le_mul_left _ (le_trans ?_ hr_sum_le)
      exact piPredMod_mono (Nat.floor_mono (by linarith))
    · exact fun _ _ _ => Nat.zero_le _
  rw [hterm1]
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left hterm2 _) hterm3) hrhs_ge

/-- **Universal Backward-Closed Discrete-Mellin Theorem (`3x + 1`)**: any verified `KLParams` /
`KLTree` certificate yields an unconditional polynomial lower bound
`∃ C > 0, ∀ X ≥ b, X ^ P_cert.a ≤ C * (piPred P X) ^ P_cert.b` for EVERY backward-closed
predicate `P` admitting ANY witness `b ≥ 1` with `b % 3 = 2` and `P b`. -/
theorem piPred_pow_lower_bound_of_cert (Pc : KLParams) (ct wt : KLTree)
    (hok : Pc.ok = true)
    (hzip : ∀ r, r < 3 ^ (Pc.k - 2) →
      KLTree.get (Pc.k - 2) wt r =
        min (KLTree.get (Pc.k - 1) ct r)
          (min (KLTree.get (Pc.k - 1) ct (r + 3 ^ (Pc.k - 2)))
               (KLTree.get (Pc.k - 1) ct (r + 2 * 3 ^ (Pc.k - 2)))))
    (hsub : ∀ i, i < 3 ^ (Pc.k - 1) →
      1 ≤ KLTree.get (Pc.k - 1) ct i ∧ KLTree.get (Pc.k - 1) ct i ≤ Pc.cmx ∧
      Pc.wl * KLTree.get (Pc.k - 1) ct i + 1 ≤
        Pc.w4 * KLTree.get (Pc.k - 1) ct ((4 * i + 2) % 3 ^ (Pc.k - 1)) +
        (if i % 3 = 0 then Pc.w34 * KLTree.get (Pc.k - 2) wt ((4 * (i / 3)) % 3 ^ (Pc.k - 2))
         else if i % 3 = 2 then Pc.w32 * KLTree.get (Pc.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (Pc.k - 2))
         else 0))
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (Pc.rhoN : ℚ) / (Pc.rhoD : ℚ)
  let mu : ℚ := (Pc.muN : ℚ) / (Pc.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (Pc.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (Pc.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hwl_q : (0 : ℚ) < (Pc.wl : ℚ) := by exact_mod_cast hwl_pos
  have hrho_exp_le : rho ^ Pc.a ≤ mu ^ Pc.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ Pc.d4 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity)]
    have : (4 : ℚ) * (Pc.rhoD : ℚ) ^ Pc.d4 ≤ (Pc.rhoN : ℚ) ^ Pc.d4 := by exact_mod_cast h_d4
    linarith only [this]
  have hstep_d34 : 1 ≤ (3 / 4 : ℚ) * rho ^ Pc.d34 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast h_d34
  have hstep_d32 : rho ^ Pc.d32 ≤ (3 / 2 : ℚ) := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by norm_num)]
    rw [mul_comm]; exact_mod_cast h_d32
  have hw4_q : (Pc.w4 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d4 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w4 : ℚ) * (Pc.muN : ℚ) ^ Pc.d4 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d4 := by exact_mod_cast hw4
    linarith only [this]
  have hw34_q : (Pc.w34 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d34 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w34 : ℚ) * (Pc.muN : ℚ) ^ Pc.d34 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d34 := by exact_mod_cast hw34
    linarith only [this]
  have hw32_q : (Pc.w32 : ℚ) / Pc.wl ≤ mu ^ Pc.d32 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (Pc.w32 : ℚ) * (Pc.muD : ℚ) ^ Pc.d32 ≤ (Pc.wl : ℚ) * (Pc.muN : ℚ) ^ Pc.d32 := by exact_mod_cast hw32
    linarith only [this]
  rcases exists_tSeed_ge_nat hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by
    dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := Pc.rhoN ^ Pc.a * (Pc.wl * (Pc.d4 + Pc.d34) * Pc.cmx * Pc.muN ^ tSeed) ^ Pc.b
  let C : ℕ := max Cbig (Xcut ^ Pc.a)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ Pc.b := Nat.one_le_pow Pc.b _ hpi1
    calc X ^ Pc.a ≤ Xcut ^ Pc.a := Nat.pow_le_pow_left (le_of_lt hX_lt) Pc.a
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ Pc.b := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨M, htSeed_le, hM_le, hM_lt⟩
    let N := 3 ^ (Pc.k - 1)
    let N1 := 3 ^ (Pc.k - 2)
    let c : ℕ → ℕ := fun i => KLTree.get (Pc.k - 1) ct i
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmin_eq : ∀ r < N1, KLTree.get (Pc.k - 2) wt r = min3Val N1 c r := fun r hr => hzip r hr
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y₁⌋₊ ≤ piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredMod_mono (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < 2 → piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredMod_zero_of_lt (by omega)
      · have hfl : ⌊y⌋₊ < 2 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piPredMod_zero_of_lt (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (M + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
            + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
            + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := two_step_weighted_diff_ineq_pred hback Pc.k (by omega) c (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c (next4Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊
            + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ else 0)
            + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ else 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv4 : rho ^ t / 4 = (1 / 4 : ℚ) * rho ^ t := by ring
        rw [hdiv4] at hq'
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_zero] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswap3 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswapR : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
      rw [hswap1, hswap2, hswap3, hswapR] at hsum_t; exact hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (c (next4Idx Pc.k i) : ℚ) ≤
        (c (next4Idx Pc.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (1 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d4 M hstep_d4
      have hmul_w : (Pc.w4 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu (3 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d34 M hstep_d34
        have hmul_w : (Pc.w34 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
        linarith only [hsh, hmul_w]
      · exact le_rfl
    have hbd3 : ∀ i ∈ Finset.range N,
        (if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := 2) (fun h => hvanish i _ h)
          rho mu (3 / 2 : ℚ) hrho_gt1 hmu_pos Pc.d32 M (lt_of_le_of_lt hstep_d32 (by norm_num)) hstep_d32
        have hmul_w : (Pc.w32 : ℚ) / Pc.wl * S i ≤ mu ^ Pc.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
        exact le_trans hmul_w hsh
      · exact le_rfl
    have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) (Finset.sum_le_sum hbd3)) hstep_sum
    have hN_pos : 0 < N := Nat.pow_pos (by decide)
    have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
    have hN_eq : N = 3 * N1 := by
      calc N = 3 ^ ((Pc.k - 2) + 1) := by dsimp [N]; congr 1; omega
        _ = 3 ^ (Pc.k - 2) * 3 := pow_succ 3 (Pc.k - 2)
        _ = 3 * N1 := mul_comm _ _
    have h3k_eq : 3 ^ Pc.k = 3 * N := by
      calc 3 ^ Pc.k = 3 ^ ((Pc.k - 1) + 1) := by congr 1; omega
        _ = 3 ^ (Pc.k - 1) * 3 := pow_succ 3 (Pc.k - 1)
        _ = 3 * N := mul_comm _ _
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / Pc.wl * S i ≤
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsub_i := (hsub i hi).2.2
      have hsub_q : (Pc.wl : ℚ) * c i + 1 ≤
          (Pc.w4 : ℚ) * c (next4Idx Pc.k i) +
          (if i % 3 = 0 then (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i) else 0) +
          (if i % 3 = 2 then (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i) else 0) := by
        have h1 : (4 * (i / 3)) % N1 < N1 := Nat.mod_lt _ hN1_pos
        have h3 : (2 * (i / 3) + 1) % N1 < N1 := Nat.mod_lt _ hN1_pos
        rw [hmin_eq _ h1, hmin_eq _ h3] at hsub_i
        have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
          show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hsub_i ⊢
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w34 * min3Val N1 c (r1Idx Pc.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w32 * min3Val N1 c (r3Idx Pc.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (Pc.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hl : ((Pc.wl : ℚ) * c i + 1) / Pc.wl = (c i : ℚ) + 1 / Pc.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hl] at hdiv
      have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
        show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hdiv ⊢
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i)) / Pc.wl = (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
    have hc_le_cmx : ∀ j < N, c j ≤ Pc.cmx := fun j hj => (hsub j hj).2.1
    have hmin_le_cmx : ∀ r < N1, min3Val N1 c r ≤ Pc.cmx := fun r hr =>
      le_trans (min_le_left _ _) (hc_le_cmx r (by rw [hN_eq]; omega))
    have hsum_pi : ∑ i ∈ Finset.range N, piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 1 ⌊rho ^ M⌋₊).filter (fun n => n % 3 ^ Pc.k = 3 * i + 2 ∧ P n)) := by
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hM_le
      unfold piPredMod piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨hni.1.1, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
        (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
        ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
          (if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c (next4Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ hN_pos)
        have hm1 : (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ hN1_pos)
        let qx : ℚ := (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        split_ifs
        · have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ (Pc.d4 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ (Pc.d34 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) +
              (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) + (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) := by
            dsimp [qx]; ring
          have hR : (Pc.d4 : ℚ) * qx * Pc.cmx + (Pc.d34 : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; push_cast; ring
          rw [hL, ← hR]; exact add_le_add h1 h2
        · simp only [add_zero]
          have hd_le : (Pc.d4 : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right Pc.d4 Pc.d34
          have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) := by dsimp [qx]; ring
          have hR : ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; ring
          rw [hL, ← hR]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
              (c (next4Idx Pc.k i) : ℚ))
          + (∑ i ∈ Finset.range N,
              if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          + (∑ i ∈ Finset.range N,
              if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0)
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (c (next4Idx Pc.k i) : ℚ)) +
             (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    let i0 : ℕ := (b % 3 ^ Pc.k) / 3
    have hi0_lt : i0 < N := by
      have hlt : b % 3 ^ Pc.k < 3 ^ Pc.k := Nat.mod_lt b (Nat.pow_pos (by decide))
      dsimp [i0]; rw [h3k_eq] at hlt; omega
    have hb_mod_eq : b % 3 ^ Pc.k = 3 * i0 + 2 := by
      have hd : 3 ∣ 3 ^ Pc.k := by rw [h3k_eq]; exact dvd_mul_right 3 N
      have hm3 : (b % 3 ^ Pc.k) % 3 = 2 := by rw [Nat.mod_mod_of_dvd b hd]; exact hb3
      dsimp [i0]; omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredMod
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_fl⟩, hb_mod_eq, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i := by
      have hstep1 : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ (1 : ℚ) / Pc.wl * S i0 :=
        mul_le_mul_of_nonneg_left hSi0_lb (by positivity)
      have hstep2 : (1 : ℚ) / Pc.wl * S i0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / Pc.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hM_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ Pc.a)))

private theorem klTree13_sub_pred_ub :
    ∀ i, i < 3 ^ (klParams13.k - 1) →
      1 ≤ KLTree.get (klParams13.k - 1) klTree13 i ∧
      KLTree.get (klParams13.k - 1) klTree13 i ≤ klParams13.cmx ∧
      klParams13.wl * KLTree.get (klParams13.k - 1) klTree13 i + 1 ≤
        klParams13.w4 * KLTree.get (klParams13.k - 1) klTree13 ((4 * i + 2) % 3 ^ (klParams13.k - 1)) +
        (if i % 3 = 0 then klParams13.w34 * KLTree.get (klParams13.k - 2) klWt13 ((4 * (i / 3)) % 3 ^ (klParams13.k - 2))
         else if i % 3 = 2 then klParams13.w32 * KLTree.get (klParams13.k - 2) klWt13 ((2 * (i / 3) + 1) % 3 ^ (klParams13.k - 2))
         else 0) := by
  intro i hi
  have hraw := klCheckSub_sound 177147 100000 30341 78058 141711 218043 klTree13 klWt13 13 12 12 0 klTree13
    (le_refl 12) (by decide) (fun _ _ => by simp only [Nat.zero_add]) ?_ i (Nat.zero_le i) (by simpa [klParams13] using hi)
  · exact hraw
  · rw [← klFastCheck_eq_klCheckSub 177147 100000 30341 78058 141711 218043 klTree13 klWt13 13 12 11 rfl]
    exact klTree13_check

/-- **Universal Backward-Closed `3x + 1` Bound (`γ = 43 / 50 = 0.860`, pure `ℕ`)**: reusing
`klTree13_check` with zero extra certificates, every backward-closed predicate `P` admitting a
witness `b ≥ 1` with `b % 3 = 2` satisfies `X ^ 43 ≤ C * (piPred P X) ^ 50` for all `X ≥ b`. -/
theorem piPred_lower_bound_0860_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 43 ≤ C * (piPred P X) ^ 50 :=
  piPred_pow_lower_bound_of_cert klParams13 klTree13 klWt13 klParams13_valid
    (klTree_root_zipMin3 11 klTree13_sub0 klTree13_sub1 klTree13_sub2 klWt13 klTree13_zip_ok)
    klTree13_sub_pred_ub hback hb1 hb3 hPb

/-- **Universal Backward-Closed `3x + 1` Bound (`γ = 43 / 50 = 0.860`, `Real.rpow`)**. -/
theorem piPred_lower_bound_0860_real {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, b ≤ X → c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (piPred P X : ℝ) := by
  rcases piPred_lower_bound_0860_nat hback hb1 hb3 hPb with ⟨C, hC, h⟩
  simpa [show ((43 : ℝ) / (50 : ℕ)) = ((43 : ℝ) / 50) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by decide) hC h

/-- **Universal `3 ∤ a` Backward-Tree Growth Theorem (`γ = 43 / 50 = 0.860`, `ℕ` & `ℝ`)**:
for EVERY positive integer `a ≥ 1` with `a % 3 ≠ 0` (no `CycleFree` assumption needed!),
the backward Collatz tree of `a` grows at least as `c · X^{43/50}`. -/
theorem backwardTree_card_lower_bound_0860_nat {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 2 * a ≤ X → X ^ 43 ≤ C * (((Finset.Icc 1 X).filter (BackwardTree a)).card) ^ 50 := by
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hbt : BackwardTree a (2 * a) := ⟨1, by rw [collatzIter_succ, collatzIter_zero, collatzStep_even (by omega), Nat.mul_div_cancel_left a (by decide)]⟩
    rcases piPred_lower_bound_0860_nat hback (b := 2 * a) (by omega) (by omega) hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card]; exact h X hX
  · have hbt : BackwardTree a a := ⟨0, rfl⟩
    rcases piPred_lower_bound_0860_nat hback (b := a) ha h2 hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card]; exact h X (by omega)

/-- **Universal `3 ∤ a` Backward-Tree Growth (`Real.rpow`, `γ = 43 / 50 = 0.860`)**. -/
theorem backwardTree_card_lower_bound_0860_real {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  rcases backwardTree_card_lower_bound_0860_nat ha ha3 with ⟨C, hC, h⟩
  simpa [show ((43 : ℝ) / (50 : ℕ)) = ((43 : ℝ) / 50) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (fun X => ((Finset.Icc 1 X).filter (BackwardTree a)).card) (by decide) hC h

/-- **Upgraded Cycle-Free Backward-Tree Theorem (`0.852 → 0.860`)**: direct upgrade of
`UniversalBasin.backwardTree_card_lower_bound_cycleFree_0852` to `γ = 43 / 50 = 0.860`. -/
theorem backwardTree_card_lower_bound_cycleFree_0860 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  intro a ha5 ha3 _
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  rcases piPred_lower_bound_0860_real hback (b := a) (by omega) ha3 ⟨0, rfl⟩ with ⟨c, hc, h⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card]; exact h X hX

private theorem exists_odd_of_collatz_inv_ub {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases he : n % 2 = 0
    · have hstep : collatzIter 1 n = n / 2 := by rw [collatzIter_succ, collatzIter_zero, collatzStep_even he]
      exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
    · exact ⟨n, hn, by omega, hP⟩

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 43 / 50 = 0.860`, pure `ℕ`)**:
for any `collatzIter`-invariant predicate `P`, if `P` holds for even ONE positive integer then
`X ^ 43 ≤ C * |{n ∈ [1..X] : P n}| ^ 50` for all `X ≥ X₀`. -/
theorem orbit_invariant_zero_one_0860_nat {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ C : ℕ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      X ^ 43 ≤ C * (((Finset.Icc 1 X).filter P).card) ^ 50 := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz_inv_ub hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (3 * u + 1) / 2
  have hb_step : collatzIter 2 u = b := by
    rw [collatzIter_succ, collatzStep_odd hu_odd, collatzIter_succ, collatzIter_zero,
      collatzStep_even (by omega)]
  have hPb : P b := hb_step ▸ (hinv 2 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa [collatzIter_succ, collatzIter_zero] using h)
  rcases piPred_lower_bound_0860_nat hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  refine ⟨C, hC, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card]; exact h X hX

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 43 / 50 = 0.860`, `Real.rpow`)**. -/
theorem orbit_invariant_zero_one_0860 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases orbit_invariant_zero_one_0860_nat hinv hex with ⟨C, hC, X₀, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (fun X => ((Finset.Icc 1 X).filter P).card) (by decide) hC h with ⟨c, hc, hlb⟩
  exact ⟨c, hc, X₀, fun X hX => by simpa [show ((43 : ℝ) / (50 : ℕ)) = ((43 : ℝ) / 50) by norm_num] using hlb X hX⟩

/-- **Zero-One Law #1 (`¬ ReachesOne`, `0.860`)**: if `CollatzConjecture` fails, at least
`c · X^{43/50}` integers up to `X` fail to reach `1`. -/
theorem not_reachesOne_zero_one_0860 (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
  have hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne n₀ := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_zero_one_0860 (P := fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n)) hex with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

/-- **Contrapositive Reduction of `CollatzConjecture` (`0.860`)**: proving
`liminf |{n ≤ X | ¬ ReachesOne n}| / X^{43/50} = 0` proves the full `CollatzConjecture`. -/
theorem collatzConjecture_of_little_o_0860
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_zero_one_0860 hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #2 (`DivergentOrbit`, `0.860`)**: if even ONE divergent orbit exists, at least
`c · X^{43/50}` integers up to `X` diverge to `+∞`. -/
theorem divergentOrbit_zero_one_0860 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0860 divergentOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoDivergentOrbits` (`0.860`)**. -/
theorem no_divergentOrbit_of_little_o_0860
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → ¬ DivergentOrbit n := by
  intro n hn hdiv
  rcases divergentOrbit_zero_one_0860 ⟨n, hn, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

private theorem reachesNontrivialCycle_collatzIter_iff_ub (k n : ℕ) :
    ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]

/-- **Zero-One Law #3 (`ReachesNontrivialCycle`, `0.860`)**: if even ONE nontrivial positive cycle
exists, its basin has size `≥ c · X^{43/50}`. -/
theorem reachesNontrivialCycle_zero_one_0860 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) :=
  orbit_invariant_zero_one_0860 reachesNontrivialCycle_collatzIter_iff_ub hex

/-- **Contrapositive Reduction of `NoNontrivialCycles` (`0.860`)**. -/
theorem no_nontrivialCycle_of_little_o_0860
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n := by
  intro n hn hper
  by_contra hnr
  have hrc : ReachesNontrivialCycle n := ⟨0, by simpa using hper, by simpa using hnr⟩
  rcases reachesNontrivialCycle_zero_one_0860 ⟨n, hn, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #4 (`OscillatingUnboundedOrbit`, `0.860`)**: if even ONE oscillating unbounded
orbit exists, at least `c · X^{43/50}` integers up to `X` have oscillating unbounded orbits. -/
theorem oscillatingUnboundedOrbit_zero_one_0860
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0860 oscillatingUnboundedOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoOscillatingUnboundedOrbits` (`0.860`)**. -/
theorem no_oscillatingUnboundedOrbit_of_little_o_0860
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n := by
  intro n hn hosc
  rcases oscillatingUnboundedOrbit_zero_one_0860 ⟨n, hn, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end UniversalCollatz0860

/-!
## 2. Universal Supercritical `5x + 1` (`3/8`) and `7x + 1` (`1/5`) Fractal Zero-One Dichotomies
-/

section UniversalAxFractalEngine

open scoped Classical

private theorem pow_odd_ub {a k : ℕ} (ha : a % 2 = 1) : a ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]

private theorem inv2_pow_lt_ub {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    ((inv2Mod M)^[t]) r < M := by
  induction t generalizing r with
  | zero => simpa using hr
  | succ t ih => simp only [Function.iterate_succ_apply']; exact inv2Mod_lt hM (ih hr)

private theorem two_pow_inv2_pow_ub {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * ((inv2Mod M)^[t]) r) % M = r := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ t ih =>
    calc (2 ^ (t + 1) * ((inv2Mod M)^[t + 1]) r) % M
        = (2 ^ t * (2 * inv2Mod M ((inv2Mod M)^[t] r))) % M := by
          rw [pow_succ', Function.iterate_succ_apply']; ring_nf
      _ = ((2 ^ t % M) * ((2 * inv2Mod M ((inv2Mod M)^[t] r)) % M)) % M := Nat.mul_mod _ _ _
      _ = ((2 ^ t % M) * ((((inv2Mod M)^[t]) r) % M)) % M := by
          rw [two_mul_inv2Mod hM (inv2_pow_lt_ub hM hr), Nat.mod_eq_of_lt (inv2_pow_lt_ub hM hr)]
      _ = (2 ^ t * ((inv2Mod M)^[t]) r) % M := (Nat.mul_mod _ _ _).symm
      _ = r := ih

private theorem two_pow_mod_eq_iff_inv2_pow_ub {M r m t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * m) % M = r ↔ m % M = ((inv2Mod M)^[t]) r := by
  have hcop : Nat.Coprime (2 ^ t) M := Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM))
  have hM_pos : 0 < M := by omega
  have hinv_lt : ((inv2Mod M)^[t]) r < M := inv2_pow_lt_ub hM hr
  constructor
  · intro h
    have heq : (2 ^ t * (m % M)) % M = (2 ^ t * ((inv2Mod M)^[t]) r) % M := by
      rw [Nat.mul_mod_mod, h, two_pow_inv2_pow_ub hM hr]
    exact mul_mod_eq_cancel_ub hcop (Nat.mod_lt m hM_pos) hinv_lt heq
  · intro h; rw [← Nat.mul_mod_mod, h, two_pow_inv2_pow_ub hM hr]

private theorem piPredMod_iter_split_ge {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (s : ℕ) (q : ℚ) :
    piPredMod P M ((inv2Mod M)^[s] r) ⌊q / (2 ^ s : ℚ)⌋₊ +
      ∑ t ∈ Finset.range s, piPredOddMod P M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊
      ≤ piPredMod P M r ⌊q⌋₊ := by
  induction s generalizing r q with
  | zero => simp
  | succ s ih =>
    have hsp := piPredMod_split_parity P M r ⌊q⌋₊
    have hev := piPredEvenMod_ge_of_double hdouble hM hr q
    have hrec := ih (inv2Mod_lt hM hr) (q / 2)
    have h_inv_step : ((inv2Mod M)^[s]) (inv2Mod M r) = ((inv2Mod M)^[s + 1]) r :=
      (Function.iterate_succ_apply (inv2Mod M) s r).symm
    have h_q_div : q / 2 / (2 ^ s : ℚ) = q / (2 ^ (s + 1) : ℚ) := by rw [div_div, pow_succ']
    rw [h_inv_step, h_q_div] at hrec
    have hsum_congr :
        ∑ t ∈ Finset.range s, piPredOddMod P M ((inv2Mod M)^[t] (inv2Mod M r)) ⌊q / 2 / (2 ^ t : ℚ)⌋₊ =
        ∑ t ∈ Finset.range s, piPredOddMod P M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply (inv2Mod M) t r, div_div, show (2 : ℚ) * (2 : ℚ) ^ t = (2 ^ (t + 1) : ℚ) by rw [pow_succ']]
    rw [hsum_congr] at hrec
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
    omega

private theorem piPredMod_le_sum_odd_fiber_A {P : ℕ → Prop} {a k r : ℕ}
    (hback : ∀ n, 1 ≤ n → P (collatzA a n) → P n)
    (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk : 2 ≤ k)
    (_hr : r < a ^ k) (hr_mod : r % a = (a + 1) / 2) (y : ℚ) :
    piPredMod P (a ^ k) r ⌊((a : ℚ) * y + 1) / 2⌋₊ ≤
      ∑ s : Fin a, piPredOddMod P (a ^ k) (((2 * r - 1) / a) % a ^ (k - 1) + s.val * a ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := a ^ (k - 1)
  let c0 := ((2 * r - 1) / a) % M1
  have ha_pos : 0 < a := by omega
  have hM1_pos : 0 < M1 := Nat.pow_pos ha_pos
  have hM_eq : a ^ k = a * M1 := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hr_ge : (a + 1) / 2 ≤ r := by have := Nat.mod_le r a; omega
  have hdiv_r : a ∣ 2 * r - 1 := by
    have hr_decomp : r = (a + 1) / 2 + a * (r / a) := by
      have := (Nat.mod_add_div r a).symm; rwa [hr_mod] at this
    refine ⟨2 * (r / a) + 1, ?_⟩
    have h2inv : 2 * ((a + 1) / 2) = a + 1 := by omega
    have h2r : 2 * r = a * (2 * (r / a) + 1) + 1 := by
      calc 2 * r = 2 * ((a + 1) / 2 + a * (r / a)) := by nth_rw 1 [hr_decomp]
        _ = 2 * ((a + 1) / 2) + 2 * (a * (r / a)) := by ring
        _ = (a + 1) + 2 * (a * (r / a)) := by rw [h2inv]
        _ = a * (2 * (r / a) + 1) + 1 := by ring
    omega
  have h_ar_sub : a * ((2 * r - 1) / a) = 2 * r - 1 := Nat.mul_div_cancel' hdiv_r
  have hsum_eq :
      ∑ s : Fin a, piPredOddMod P (a ^ k) (c0 + s.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
    rw [hM_eq]; exact sum_piPredOddMod_fiber_collapse P a M1 ha_pos hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piPredMod
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ ((a : ℚ) * y + 1) / 2 := by positivity
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / a) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_ge : (a + 1) / 2 ≤ m := by have := Nat.mod_le m (a ^ k); rw [hm.2.1] at this; omega
      have hdiv_m : a ∣ 2 * m - 1 := by
        have hm_mod : m % a = (a + 1) / 2 := by
          have hd : a ∣ a ^ k := by rw [hM_eq]; exact dvd_mul_right a M1
          rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, hr_mod]
        have hm_decomp_a : m = (a + 1) / 2 + a * (m / a) := by
          have := (Nat.mod_add_div m a).symm; rwa [hm_mod] at this
        refine ⟨2 * (m / a) + 1, ?_⟩
        have h2inv : 2 * ((a + 1) / 2) = a + 1 := by omega
        have h2m : 2 * m = a * (2 * (m / a) + 1) + 1 := by
          calc 2 * m = 2 * ((a + 1) / 2 + a * (m / a)) := by nth_rw 1 [hm_decomp_a]
            _ = 2 * ((a + 1) / 2) + 2 * (a * (m / a)) := by ring
            _ = (a + 1) + 2 * (a * (m / a)) := by rw [h2inv]
            _ = a * (2 * (m / a) + 1) + 1 := by ring
        omega
      let n := (2 * m - 1) / a
      have han : a * n = 2 * m - 1 := Nat.mul_div_cancel' hdiv_m
      have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 => by rw [hn0, mul_zero] at han; omega
      have hn_odd : n % 2 = 1 := by
        by_contra he; have : n % 2 = 0 := by omega
        have : 2 ∣ a * n := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) a
        rw [han] at this; omega
      have hm_le : (m : ℚ) ≤ ((a : ℚ) * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have hq : (a : ℚ) * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast (show a * n + 1 = 2 * m by omega)
        have ha_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
        nlinarith only [hm_le, hq, ha_q]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := m / a ^ k
        have hm_decomp : m = r + a * (M1 * um) := by
          have hdm := (Nat.mod_add_div m (a ^ k)).symm; rw [hm.2.1] at hdm
          calc m = r + a ^ k * um := hdm
            _ = r + a * (M1 * um) := by rw [hM_eq]; ring
        have h2m_sub : 2 * m - 1 = a * ((2 * r - 1) / a + 2 * M1 * um) := by
          have hr1 : 1 ≤ 2 * r := by omega
          have hm1 : 1 ≤ 2 * m := by omega
          have hsub : 2 * m - 1 = (2 * r - 1) + a * (2 * M1 * um) := by
            zify [hm1, hr1]
            have hmq : (m : ℤ) = (r : ℤ) + (a : ℤ) * ((M1 : ℤ) * (um : ℤ)) := by exact_mod_cast hm_decomp
            linarith only [hmq]
          rw [hsub]; nth_rw 1 [← h_ar_sub]; rw [← mul_add]
        have hquot : n = (2 * r - 1) / a + M1 * (2 * um) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ ha_pos]; ring
        rw [hquot, Nat.add_mul_mod_self_left]
      have hstep : collatzA a n = m := by
        unfold collatzA; split_ifs with he
        · omega
        · rw [han, Nat.sub_add_cancel (by omega)]; exact Nat.mul_div_cancel_left m (by decide)
      have hPn : P n := hback n hn_ge1 (hstep ▸ hm.2.2)
      exact ⟨⟨hn_ge1, (Nat.le_floor_iff hy).mpr hn_le⟩, hn_mod_c0, hn_odd, hPn⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : a ∣ a ^ k := by rw [hM_eq]; exact dvd_mul_right a M1
      have hdiv_of : ∀ m, m % a ^ k = r → a ∣ 2 * m - 1 ∧ 1 ≤ 2 * m := by
        intro m hmr
        have hm_ge : (a + 1) / 2 ≤ m := by have := Nat.mod_le m (a ^ k); rw [hmr] at this; omega
        have hm_mod : m % a = (a + 1) / 2 := by rw [← Nat.mod_mod_of_dvd m hd, hmr, hr_mod]
        have hm_dec : m = (a + 1) / 2 + a * (m / a) := by
          have := (Nat.mod_add_div m a).symm; rwa [hm_mod] at this
        refine ⟨⟨2 * (m / a) + 1, ?_⟩, by omega⟩
        have h2inv : 2 * ((a + 1) / 2) = a + 1 := by omega
        have h2m : 2 * m = a * (2 * (m / a) + 1) + 1 := by
          calc 2 * m = 2 * ((a + 1) / 2 + a * (m / a)) := by nth_rw 1 [hm_dec]
            _ = 2 * ((a + 1) / 2) + 2 * (a * (m / a)) := by ring
            _ = (a + 1) + 2 * (a * (m / a)) := by rw [h2inv]
            _ = a * (2 * (m / a) + 1) + 1 := by ring
        omega
      rcases hdiv_of m₁ hm₁.2.1 with ⟨hd1, hm1_pos⟩
      rcases hdiv_of m₂ hm₂.2.1 with ⟨hd2, hm2_pos⟩
      have h1 : a * ((2 * m₁ - 1) / a) = 2 * m₁ - 1 := Nat.mul_div_cancel' hd1
      have h2 : a * ((2 * m₂ - 1) / a) = 2 * m₂ - 1 := Nat.mul_div_cancel' hd2
      dsimp only at heq
      have hmul : 2 * m₁ - 1 = 2 * m₂ - 1 := by rw [← h1, ← h2, heq]
      omega
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hfl : ⌊((a : ℚ) * y + 1) / 2⌋₊ = 0 := by
      by_cases hneg : ((a : ℚ) * y + 1) / 2 ≤ 0
      · exact Nat.floor_of_nonpos hneg
      · have hlt : ⌊((a : ℚ) * y + 1) / 2⌋₊ < 1 :=
          (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr (by have : (0 : ℚ) ≤ a := Nat.cast_nonneg a; nlinarith)
        omega
    rw [hfl, Finset.Icc_eq_empty (by decide), Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le _

private theorem nextA_mod_spec_ub (a ord2 k i : ℕ) (hk : 2 ≤ k) (ha3 : 3 ≤ a) (hpow2 : 2 ^ ord2 % a = 1) :
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    let N := a ^ (k - 1)
    let nxt := (2 ^ ord2 * i + stepMul) % N
    (2 ^ ord2 * (a * i + inv2a)) % a ^ k = a * nxt + inv2a := by
  intro inv2a stepMul N nxt
  have ha_pos : 0 < a := by omega
  have hM : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have h2o_pos : 1 ≤ 2 ^ ord2 := Nat.one_le_pow ord2 2 (by decide)
  have hdiv_inv2 : a ∣ (2 ^ ord2 - 1) * inv2a := by
    have h1 : a ∣ 2 ^ ord2 - 1 :=
      (Nat.modEq_iff_dvd' h2o_pos).mp (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < a)] using hpow2.symm)
    exact dvd_mul_of_dvd_left h1 inv2a
  have hstep : a * stepMul + inv2a = 2 ^ ord2 * inv2a := by
    dsimp [stepMul]; rw [Nat.mul_div_cancel' hdiv_inv2]
    calc (2 ^ ord2 - 1) * inv2a + inv2a = (2 ^ ord2 - 1 + 1) * inv2a := by ring
      _ = 2 ^ ord2 * inv2a := by rw [Nat.sub_add_cancel h2o_pos]
  have hdiv : 2 ^ ord2 * i + stepMul = nxt + N * ((2 ^ ord2 * i + stepMul) / N) := (Nat.mod_add_div _ N).symm
  have h4eq : 2 ^ ord2 * (a * i + inv2a) = a * nxt + inv2a + a ^ k * ((2 ^ ord2 * i + stepMul) / N) := by
    calc 2 ^ ord2 * (a * i + inv2a) = a * (2 ^ ord2 * i) + 2 ^ ord2 * inv2a := by ring
      _ = a * (2 ^ ord2 * i) + (a * stepMul + inv2a) := by rw [hstep]
      _ = a * (2 ^ ord2 * i + stepMul) + inv2a := by ring
      _ = a * (nxt + N * ((2 ^ ord2 * i + stepMul) / N)) + inv2a := by nth_rw 1 [hdiv]
      _ = a * nxt + inv2a + a * N * ((2 ^ ord2 * i + stepMul) / N) := by ring
      _ = a * nxt + inv2a + a ^ k * ((2 ^ ord2 * i + stepMul) / N) := by rw [← hM]
  have hlt : a * nxt + inv2a < a ^ k := by
    have hnxt_lt : nxt < N := Nat.mod_lt _ (Nat.pow_pos ha_pos)
    have hinv_lt : inv2a < a := by dsimp [inv2a]; omega
    rw [hM]; calc a * nxt + inv2a < a * nxt + a := Nat.add_lt_add_left hinv_lt _
      _ = a * (nxt + 1) := by ring
      _ ≤ a * N := Nat.mul_le_mul_left _ hnxt_lt
  rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem nextA_bijective_ub (a ord2 k : ℕ) (hk : 2 ≤ k) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a)
    (hpow2 : 2 ^ ord2 % a = 1) :
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    let N := a ^ (k - 1)
    ∀ j ∈ Finset.range N, ∃! i ∈ Finset.range N, (2 ^ ord2 * i + stepMul) % N = j := by
  intro inv2a stepMul N j hj; rw [Finset.mem_range] at hj
  have ha_pos : 0 < a := by omega
  have hN_pos : 0 < N := Nat.pow_pos ha_pos
  have hMK_odd : a ^ k % 2 = 1 := pow_odd_ub ha_odd
  have hM : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have hinv_lt : inv2a < a := by dsimp [inv2a]; omega
  have hj_lt_MK : a * j + inv2a < a ^ k := by
    rw [hM]; calc a * j + inv2a < a * j + a := Nat.add_lt_add_left hinv_lt _
      _ = a * (j + 1) := by ring
      _ ≤ a * N := Nat.mul_le_mul_left _ hj
  let x := ((inv2Mod (a ^ k))^[ord2]) (a * j + inv2a)
  have hx_lt : x < a ^ k := inv2_pow_lt_ub hMK_odd hj_lt_MK
  have h2x : (2 ^ ord2 * x) % a ^ k = a * j + inv2a := two_pow_inv2_pow_ub hMK_odd hj_lt_MK
  have hx_mod_a : x % a = inv2a := by
    have hd : a ∣ a ^ k := by rw [hM]; exact dvd_mul_right a N
    have h1 : (2 ^ ord2 * x) % a = (a * j + inv2a) % a := by rw [← Nat.mod_mod_of_dvd (2 ^ ord2 * x) hd, h2x]
    rw [Nat.mul_mod, hpow2, one_mul, Nat.mod_mod, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hinv_lt] at h1
    exact h1
  let i0 := x / a
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; exact (Nat.div_lt_iff_lt_mul ha_pos).mpr (by rw [mul_comm]; exact hx_lt)
  have hx_eq : x = a * i0 + inv2a := by
    have hdm := (Nat.div_add_mod x a).symm; rw [hx_mod_a] at hdm; exact hdm
  have hnxt : (2 ^ ord2 * i0 + stepMul) % N = j := by
    have hspec := nextA_mod_spec_ub a ord2 k i0 hk ha3 hpow2
    dsimp only at hspec; rw [← hx_eq, h2x] at hspec
    change a * j + inv2a = a * ((2 ^ ord2 * i0 + stepMul) % N) + inv2a at hspec
    exact (Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel hspec)).symm
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩; rw [Finset.mem_range] at hi₁_mem
  have hcop : Nat.Coprime (2 ^ ord2) N :=
    Nat.Coprime.pow_left ord2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (pow_odd_ub ha_odd)))
  have hi_eq : (2 ^ ord2 * i₁ + stepMul) % N = (2 ^ ord2 * i0 + stepMul) % N := hi₁_eq.trans hnxt.symm
  have h2i : (2 ^ ord2 * i₁) % N = (2 ^ ord2 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hmul_le : 2 ^ ord2 * i₁ ≤ 2 ^ ord2 * i0 := Nat.mul_le_mul_left _ hle
      have hsub : (2 ^ ord2 * i0 + stepMul) - (2 ^ ord2 * i₁ + stepMul) = 2 ^ ord2 * (i0 - i₁) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub]
      have hd : N ∣ 2 ^ ord2 * (i0 - i₁) := by
        rw [← hsub]; exact (Nat.modEq_iff_dvd' (by omega)).mp hi_eq
      have hlt_sub : i0 - i₁ < N := lt_of_le_of_lt (Nat.sub_le i0 i₁) hi0_lt
      have hz : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) hlt_sub
      rw [show i₁ = i0 by omega]
    · have hmul_le : 2 ^ ord2 * i0 ≤ 2 ^ ord2 * i₁ := Nat.mul_le_mul_left _ (by omega)
      have hsub : (2 ^ ord2 * i₁ + stepMul) - (2 ^ ord2 * i0 + stepMul) = 2 ^ ord2 * (i₁ - i0) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub]
      have hd : N ∣ 2 ^ ord2 * (i₁ - i0) := by
        rw [← hsub]; exact (Nat.modEq_iff_dvd' (by omega)).mp hi_eq.symm
      have hlt_sub : i₁ - i0 < N := lt_of_le_of_lt (Nat.sub_le i₁ i0) hi₁_mem
      have hz : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) hlt_sub
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel_ub hcop hi₁_mem hi0_lt h2i

private theorem sum_inv2Pow_triple_eq_fiber_pred (P : ℕ → Prop) (a k r0 c0 x t : ℕ)
    (hk : 2 ≤ k) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a)
    (hr0 : r0 < a ^ (k - 2)) (hc0 : c0 < a ^ (k - 1))
    (hrel : (2 ^ t * c0) % a ^ (k - 1) = (a * r0 + (a + 1) / 2) % a ^ (k - 1)) :
    ∑ s : Fin a, piPredOddMod P (a ^ k) (((inv2Mod (a ^ k))^[t]) (a * (r0 + s.val * a ^ (k - 2)) + (a + 1) / 2)) x =
      ∑ j : Fin a, piPredOddMod P (a ^ k) (c0 + j.val * a ^ (k - 1)) x := by
  let M := a ^ (k - 2)
  let N := a ^ (k - 1)
  let MK := a ^ k
  let inv2a := (a + 1) / 2
  have ha_pos : 0 < a := by omega
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hM_pos : 0 < M := Nat.pow_pos ha_pos
  have hN_pos : 0 < N := Nat.pow_pos ha_pos
  have hN_eq : N = a * M := by
    calc N = a ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = a ^ (k - 2) * a := pow_succ a (k - 2)
      _ = a * M := mul_comm _ _
  have hMK_eq : MK = a * N := by
    calc MK = a ^ ((k - 1) + 1) := by dsimp [MK]; congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have hMK_odd : MK % 2 = 1 := pow_odd_ub ha_odd
  have hN_odd : N % 2 = 1 := pow_odd_ub ha_odd
  have hr0' : r0 < M := hr0
  have har0 : a * r0 + inv2a < N := by
    rw [hN_eq]; calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
      _ = a * (r0 + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hr0'
  change ∑ s : Fin a, piPredOddMod P MK (((inv2Mod MK)^[t]) (a * (r0 + s.val * M) + inv2a)) x =
      ∑ j : Fin a, piPredOddMod P MK (c0 + j.val * N) x
  rw [hMK_eq, sum_piPredOddMod_fiber_collapse P a N ha_pos hN_pos c0 x hc0, ← hMK_eq]
  have hlt_fib : ∀ (s : Fin a), a * (r0 + s.val * M) + inv2a < MK := fun s => by
    have hsN : r0 + s.val * M < N := by
      rw [hN_eq]; calc r0 + s.val * M < M + s.val * M := Nat.add_lt_add_right hr0' _
        _ = (s.val + 1) * M := by ring
        _ ≤ a * M := Nat.mul_le_mul_right _ s.isLt
    rw [hMK_eq]; calc a * (r0 + s.val * M) + inv2a < a * (r0 + s.val * M) + a := Nat.add_lt_add_left hlt_inv _
      _ = a * (r0 + s.val * M + 1) := by ring
      _ ≤ a * N := Nat.mul_le_mul_left _ hsN
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a)) : Set (Fin a))
      (fun s : Fin a =>
        (Finset.Icc 1 x).filter (fun n => n % MK = ((inv2Mod MK)^[t]) (a * (r0 + s.val * M) + inv2a) ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 ^ t * z) % MK) (h1.2.1.symm.trans h2.2.1)
    rw [two_pow_inv2_pow_ub hMK_odd (hlt_fib s₁), two_pow_inv2_pow_ub hMK_odd (hlt_fib s₂)] at heq
    have : a * (r0 + s₁.val * M) + inv2a = a * (r0 + s₂.val * M) + inv2a := heq
    have hmulM : s₁.val * M = s₂.val * M := by nlinarith
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmulM))
  unfold piPredOddMod; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have h2n := (two_pow_mod_eq_iff_inv2_pow_ub hMK_odd (hlt_fib s)).mpr hmod
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N a
    have h2n_N : (2 ^ t * n) % N = a * r0 + inv2a := by
      rw [← Nat.mod_mod_of_dvd (2 ^ t * n) hd, h2n]
      rw [show a * (r0 + s.val * M) + inv2a = (a * r0 + inv2a) + N * s.val by rw [hN_eq]; ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt har0]
    have hcongr : (2 ^ t * (n % N)) % N = (2 ^ t * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt har0]
    have hcop : Nat.Coprime (2 ^ t) N :=
      Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))
    exact ⟨hI, mul_mod_eq_cancel_ub hcop (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 ^ t * n) % N = a * r0 + inv2a := by
      calc (2 ^ t * n) % N = (2 ^ t * (n % N)) % N := (Nat.mul_mod_mod (2 ^ t) n N).symm
        _ = (2 ^ t * c0) % N := by rw [hn_N]
        _ = (a * r0 + inv2a) % N := hrel
        _ = a * r0 + inv2a := Nat.mod_eq_of_lt har0
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N a
    have hdiv : (2 ^ t * n) % MK = a * r0 + inv2a + N * (((2 ^ t * n) % MK) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 ^ t * n) hd
      have hq := (Nat.mod_add_div ((2 ^ t * n) % MK) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 ^ t * n) % MK) / N < a := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← hMK_eq]; exact Nat.mod_lt _ (Nat.pow_pos ha_pos)
    let s : Fin a := ⟨((2 ^ t * n) % MK) / N, hq_lt⟩
    refine ⟨s, hI, ?_, hodd, hP⟩
    refine (two_pow_mod_eq_iff_inv2_pow_ub hMK_odd (hlt_fib s)).mp ?_
    rw [hdiv]; dsimp [s]; rw [hN_eq]; ring

private theorem coprime_of_all_gcd_ub {a m : ℕ} (ha : 0 < a)
    (hall : ((List.range a).all (fun x => x == 0 || Nat.gcd x a == 1)) = true)
    (hm : m % a ≠ 0) : Nat.Coprime m a := by
  have h1 := List.all_eq_true.mp hall (m % a) (List.mem_range.mpr (Nat.mod_lt m ha))
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | hg
  · exact absurd h0 hm
  · exact (Nat.coprime_iff_gcd_eq_one.mpr (by rwa [Nat.gcd_comm, Nat.gcd_rec]))

private theorem thitOpt_some_iff_ub {a ord2 m t : ℕ}
    (ha3 : 3 ≤ a) (_hord_pos : 0 < ord2)
    (hord_min : ∀ s, 0 < s → s < ord2 → 2 ^ s % a ≠ 1)
    (hall : ((List.range a).all (fun x => x == 0 || Nat.gcd x a == 1)) = true) :
    thitOpt a ord2 m = some t ↔ t < ord2 ∧ (2 ^ t * m) % a = (a + 1) / 2 := by
  unfold thitOpt
  have hinv_ne0 : (a + 1) / 2 % a ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega : (a + 1) / 2 < a)]; omega
  have huniq : ∀ s₁ s₂, s₁ < ord2 → s₂ < ord2 →
      (2 ^ s₁ * m) % a = (a + 1) / 2 → (2 ^ s₂ * m) % a = (a + 1) / 2 → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ h1 h2
    have hm_ne0 : m % a ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at h1; omega
    have hcop_m : Nat.Coprime m a := coprime_of_all_gcd_ub (by omega) hall hm_ne0
    have hcop2 : ∀ e, Nat.Coprime (2 ^ e) a := fun e =>
      Nat.Coprime.pow_left e (coprime_of_all_gcd_ub (by omega) hall (by rw [Nat.mod_eq_of_lt (by omega : 2 < a)]; omega))
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ s₁ hs₂ hs₁ h2 h1 (Ne.symm hne) (by omega)
    have hsplit : 2 ^ s₂ = 2 ^ s₁ * 2 ^ (s₂ - s₁) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have heq : (2 ^ s₁ * m * (2 ^ (s₂ - s₁) % a)) % a = (2 ^ s₁ * m * 1) % a := by
      calc (2 ^ s₁ * m * (2 ^ (s₂ - s₁) % a)) % a
          = (2 ^ s₁ * m * 2 ^ (s₂ - s₁)) % a := by rw [Nat.mul_mod_mod]
        _ = (2 ^ s₂ * m) % a := by rw [hsplit]; ring_nf
        _ = (a + 1) / 2 := h2
        _ = (2 ^ s₁ * m) % a := h1.symm
        _ = (2 ^ s₁ * m * 1) % a := by rw [mul_one]
    have hcop_all : Nat.Coprime (2 ^ s₁ * m) a := (hcop2 s₁).mul_left hcop_m
    have h1eq := mul_mod_eq_cancel_ub hcop_all (Nat.mod_lt _ (by omega)) (by omega : 1 < a) heq
    exact hord_min (s₂ - s₁) (by omega) (by omega) h1eq
  constructor
  · intro h
    have hmem := List.mem_of_find?_eq_some h
    have hsat := List.find?_some h
    exact ⟨List.mem_range.mp hmem, beq_iff_eq.mp hsat⟩
  · rintro ⟨ht, hsat⟩
    cases hf : (List.range ord2).find? (fun t => (2 ^ t * m) % a == (a + 1) / 2) with
    | none =>
      have hnone := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
      exact absurd (beq_iff_eq.mpr hsat) hnone
    | some s =>
      have hs_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hs_sat_b : ((2 ^ s * m) % a == (a + 1) / 2) = true :=
        List.find?_some (p := fun t => (2 ^ t * m) % a == (a + 1) / 2) hf
      have hs_sat : (2 ^ s * m) % a = (a + 1) / 2 := beq_iff_eq.mp hs_sat_b
      rw [huniq s t hs_lt ht hs_sat hsat]

private theorem ax_weighted_diff_ineq_pred {P : ℕ → Prop} (a ord2 k : ℕ)
    (hback : ∀ n, 1 ≤ n → P (collatzA a n) → P n)
    (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk : 2 ≤ k) (hord_pos : 0 < ord2)
    (hpow2 : 2 ^ ord2 % a = 1) (hord_min : ∀ s, 0 < s → s < ord2 → 2 ^ s % a ≠ 1)
    (hall : ((List.range a).all (fun x => x == 0 || Nat.gcd x a == 1)) = true)
    (c wt : ℕ → ℕ)
    (hwt : ∀ r < a ^ (k - 2), ∀ s < a, wt r ≤ c (r + s * a ^ (k - 2)))
    {q : ℚ} (_hq : 0 ≤ q) :
    let inv2a := (a + 1) / 2
    let stepMul := ((2 ^ ord2 - 1) * inv2a) / a
    let N := a ^ (k - 1)
    let M := a ^ (k - 2)
    ∑ i ∈ Finset.range N, c ((2 ^ ord2 * i + stepMul) % N) * piPredMod P (a ^ k) (a * i + inv2a) ⌊q / (2 ^ ord2 : ℚ)⌋₊
    + ∑ i ∈ Finset.range N,
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piPredMod P (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
    ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (a ^ k) (a * i + inv2a) ⌊q⌋₊ := by
  intro inv2a stepMul N M
  have ha_pos : 0 < a := by omega
  have hlt_inv : inv2a < a := by dsimp [inv2a]; omega
  have hM_pos : 0 < M := Nat.pow_pos ha_pos
  have hN_pos : 0 < N := Nat.pow_pos ha_pos
  have hN_eq : N = a * M := by
    calc N = a ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = a ^ (k - 2) * a := pow_succ a (k - 2)
      _ = a * M := mul_comm _ _
  have hMK_eq : a ^ k = a * N := by
    calc a ^ k = a ^ ((k - 1) + 1) := by congr 1; omega
      _ = a ^ (k - 1) * a := pow_succ a (k - 1)
      _ = a * N := mul_comm _ _
  have hMK_odd : a ^ k % 2 = 1 := pow_odd_ub ha_odd
  have hN_odd : N % 2 = 1 := pow_odd_ub ha_odd
  have hdouble : ∀ m, 1 ≤ m → P m → P (2 * m) := fun m hm hPm =>
    hback (2 * m) (by omega) (by rw [show collatzA a (2 * m) = m by simp [collatzA]]; exact hPm)
  have hrhs_ge :
      (∑ i ∈ Finset.range N, c i * piPredMod P (a ^ k) ((inv2Mod (a ^ k))^[ord2] (a * i + inv2a)) ⌊q / (2 ^ ord2 : ℚ)⌋₊)
      + ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
          c j * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊
      ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (a ^ k) (a * i + inv2a) ⌊q⌋₊ := by
    rw [Finset.sum_comm (s := Finset.range ord2), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hlt : a * i + inv2a < a ^ k := by
      rw [hMK_eq]; calc a * i + inv2a < a * i + a := Nat.add_lt_add_left hlt_inv _
        _ = a * (i + 1) := by ring
        _ ≤ a * N := Nat.mul_le_mul_left _ hi
    have h1 := Nat.mul_le_mul_left (c i) (piPredMod_iter_split_ge hdouble hMK_odd hlt ord2 q)
    rw [mul_add, Finset.mul_sum] at h1; exact h1
  have hterm1 :
      ∑ i ∈ Finset.range N, c ((2 ^ ord2 * i + stepMul) % N) * piPredMod P (a ^ k) (a * i + inv2a) ⌊q / (2 ^ ord2 : ℚ)⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredMod P (a ^ k) ((inv2Mod (a ^ k))^[ord2] (a * j + inv2a)) ⌊q / (2 ^ ord2 : ℚ)⌋₊ := by
    refine Finset.sum_bij (fun i _ => (2 ^ ord2 * i + stepMul) % N) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases nextA_bijective_ub a ord2 k hk ha_odd ha3 hpow2 ((2 ^ ord2 * i₁ + stepMul) % N)
        (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases nextA_bijective_ub a ord2 k hk ha_odd ha3 hpow2 j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hlt_i : a * i + inv2a < a ^ k := by
        rw [hMK_eq]; calc a * i + inv2a < a * i + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (i + 1) := by ring
          _ ≤ a * N := Nat.mul_le_mul_left _ hi
      have hnxt_lt : (2 ^ ord2 * i + stepMul) % N < N := Nat.mod_lt _ hN_pos
      have hlt_n : a * ((2 ^ ord2 * i + stepMul) % N) + inv2a < a ^ k := by
        rw [hMK_eq]; calc a * ((2 ^ ord2 * i + stepMul) % N) + inv2a < a * ((2 ^ ord2 * i + stepMul) % N) + a := Nat.add_lt_add_left hlt_inv _
          _ = a * ((2 ^ ord2 * i + stepMul) % N + 1) := by ring
          _ ≤ a * N := Nat.mul_le_mul_left _ hnxt_lt
      have hspec := nextA_mod_spec_ub a ord2 k i hk ha3 hpow2
      dsimp only at hspec
      have hinv := (two_pow_mod_eq_iff_inv2_pow_ub hMK_odd hlt_n (m := a * i + inv2a) (t := ord2)).mp hspec
      rw [Nat.mod_eq_of_lt hlt_i] at hinv; rw [← hinv]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range M, ∑ s : Fin a, f (r + s.val * M) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin a) _ => p.1 + p.2.val * M) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; rw [hN_eq]
      calc p.1 + p.2.val * M < M + p.2.val * M := Nat.add_lt_add_right hp.1 _
        _ = (p.2.val + 1) * M := by ring
        _ ≤ a * M := Nat.mul_le_mul_right _ p.2.isLt
    · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + s₁.val * M) / M = (r₂ + s₂.val * M) / M := congrArg (· / M) heq
      have hmod : (r₁ + s₁.val * M) % M = (r₂ + s₂.val * M) % M := congrArg (· % M) heq
      rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_s : j / M < a := by rw [Nat.div_lt_iff_lt_mul hM_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % M, ⟨j / M, hlt_s⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hM_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / M) M, Nat.mod_add_div]
    · intro _ _; rfl
  let idxMap : (Σ _ : ℕ, ℕ) → ℕ := fun p =>
    let t := p.1; let r0 := p.2
    let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
    inv2Mod N (if w = 0 then N - 1 else w - 1)
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (match thitOpt a ord2 ((2 * i + 1) % a) with
         | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piPredMod P (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
      ≤ ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
          c j * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
    have hrhs_step :
        ∑ t ∈ Finset.range ord2, ∑ j ∈ Finset.range N,
          c j * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * j + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ =
        ∑ t ∈ Finset.range ord2, ∑ r ∈ Finset.range M, ∑ s : Fin a,
          c (r + s.val * M) * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ :=
      Finset.sum_congr rfl fun _ _ => hregroup _
    rw [hrhs_step, Finset.sum_sigma']
    have hpt_le : ∀ p ∈ (Finset.range ord2).sigma (fun _ => Finset.range M),
        (match thitOpt a ord2 ((2 * idxMap p + 1) % a) with
         | some t => wt (((2 ^ t * (2 * idxMap p + 1) - inv2a) / a) % M) * piPredMod P (a ^ k) (a * idxMap p + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
        ≤ ∑ s : Fin a, c (p.2 + s.val * M) * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[p.1] (a * (p.2 + s.val * M) + inv2a)) ⌊q / (2 ^ p.1 : ℚ)⌋₊ := by
      rintro ⟨t, r0⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rcases hp with ⟨ht, hr0⟩
      let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
      have har0 : a * r0 + inv2a < N := by
        rw [hN_eq]; calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r0 + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hr0
      have hw_lt : w < N := inv2_pow_lt_ub hN_odd har0
      have hw_pos : 1 ≤ w := by
        by_contra h0; have hw0 : w = 0 := by omega
        have hp2 := two_pow_inv2_pow_ub hN_odd har0 (t := t)
        change (2 ^ t * w) % N = a * r0 + inv2a at hp2
        rw [hw0, mul_zero, Nat.zero_mod] at hp2; dsimp [inv2a] at hp2; omega
      have hw_ne0 : w ≠ 0 := by omega
      have hidx_eq : idxMap ⟨t, r0⟩ = inv2Mod N (w - 1) := by
        dsimp only [idxMap]; change inv2Mod N (if w = 0 then N - 1 else w - 1) = _; simp only [hw_ne0, ↓reduceIte]
      have hi_lt : idxMap ⟨t, r0⟩ < N := by
        rw [hidx_eq]; exact inv2Mod_lt hN_odd (by omega)
      have hi_21 : (2 * idxMap ⟨t, r0⟩ + 1) % N = w := by
        rw [hidx_eq]
        have h2 := two_mul_inv2Mod hN_odd (by omega : w - 1 < N)
        have hadd : (2 * inv2Mod N (w - 1) + 1) % N = ((2 * inv2Mod N (w - 1)) % N + 1) % N := by
          rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw_pos, Nat.mod_eq_of_lt hw_lt]
      have h2t_rel : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N = a * r0 + inv2a := by
        calc (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N
            = (2 ^ t * ((2 * idxMap ⟨t, r0⟩ + 1) % N)) % N := (Nat.mul_mod_mod _ _ _).symm
          _ = (2 ^ t * w) % N := by rw [hi_21]
          _ = a * r0 + inv2a := two_pow_inv2_pow_ub hN_odd har0
      have h2t_a : (2 ^ t * ((2 * idxMap ⟨t, r0⟩ + 1) % a)) % a = inv2a := by
        have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
        have h1 : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % a = (a * r0 + inv2a) % a := by
          rw [← Nat.mod_mod_of_dvd _ hd, h2t_rel]
        rw [add_comm (a * r0) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv] at h1
        rw [Nat.mul_mod_mod]; exact h1
      have hthit_eq : thitOpt a ord2 ((2 * idxMap ⟨t, r0⟩ + 1) % a) = some t :=
        (thitOpt_some_iff_ub ha3 hord_pos hord_min hall).mpr ⟨ht, h2t_a⟩
      have hinv2_ge : inv2a ≤ 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) := by
        have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
        have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
        have h1 : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % a = inv2a := by rw [← Nat.mul_mod_mod]; exact h2t_a
        have := Nat.mod_le (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) a; omega
      have hdiv_r0 : ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) - inv2a) / a) % M = r0 := by
        let X := 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)
        have hX_decomp : X = a * r0 + inv2a + N * (X / N) := by
          have := (Nat.mod_add_div X N).symm; rwa [h2t_rel] at this
        have hsub : X - inv2a = a * (r0 + M * (X / N)) := by
          have h1 : a * r0 + inv2a + N * (X / N) = a * (r0 + M * (X / N)) + inv2a := by rw [hN_eq]; ring
          omega
        rw [hsub, Nat.mul_div_cancel_left _ ha_pos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      rw [hthit_eq]; dsimp only; rw [hdiv_r0]
      have hfib_lb :
          wt r0 * ∑ s : Fin a, piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r0 + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
          ∑ s : Fin a, c (r0 + s.val * M) * piPredOddMod P (a ^ k) ((inv2Mod (a ^ k))^[t] (a * (r0 + s.val * M) + inv2a)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hwt r0 hr0 s.val s.isLt)
      refine le_trans ?_ hfib_lb
      have hfib_eq := sum_inv2Pow_triple_eq_fiber_pred P a k r0 w ⌊q / (2 ^ t : ℚ)⌋₊ t hk ha_odd ha3 hr0 hw_lt
        (by rw [two_pow_inv2_pow_ub hN_odd har0 (t := t), Nat.mod_eq_of_lt har0])
      have hr_lt : a * idxMap ⟨t, r0⟩ + inv2a < a ^ k := by
        rw [hMK_eq]; calc a * idxMap ⟨t, r0⟩ + inv2a < a * idxMap ⟨t, r0⟩ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (idxMap ⟨t, r0⟩ + 1) := by ring
          _ ≤ a * N := Nat.mul_le_mul_left _ hi_lt
      have hc0_eq : ((2 * (a * idxMap ⟨t, r0⟩ + inv2a) - 1) / a) % N = w := by
        have h2inv : 2 * inv2a = a + 1 := by dsimp [inv2a]; omega
        have hadd : 2 * (a * idxMap ⟨t, r0⟩ + inv2a) = a * (2 * idxMap ⟨t, r0⟩ + 1) + 1 := by
          calc 2 * (a * idxMap ⟨t, r0⟩ + inv2a) = 2 * a * idxMap ⟨t, r0⟩ + 2 * inv2a := by ring
            _ = 2 * a * idxMap ⟨t, r0⟩ + (a + 1) := by rw [h2inv]
            _ = a * (2 * idxMap ⟨t, r0⟩ + 1) + 1 := by ring
        have hnum : 2 * (a * idxMap ⟨t, r0⟩ + inv2a) - 1 = a * (2 * idxMap ⟨t, r0⟩ + 1) := by omega
        rw [hnum, Nat.mul_div_cancel_left _ ha_pos, hi_21]
      have hfib_m := piPredMod_le_sum_odd_fiber_A hback ha_odd ha3 hk hr_lt
        (by rw [add_comm (a * idxMap ⟨t, r0⟩) inv2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]) (q / (2 ^ t : ℚ))
      rw [hfib_eq, ← hc0_eq]
      refine Nat.mul_le_mul_left _ (le_trans ?_ hfib_m)
      refine piPredMod_mono (Nat.floor_mono ?_)
      have hdiv_eq : (a : ℚ) / (2 ^ (t + 1) : ℚ) * q = ((a : ℚ) * (q / (2 ^ t : ℚ))) / 2 := by
        rw [pow_succ']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hinj : Set.InjOn idxMap (↑((Finset.range ord2).sigma (fun _ => Finset.range M)) : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have har1 : a * r₁ + inv2a < N := by
        rw [hN_eq]; calc a * r₁ + inv2a < a * r₁ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r₁ + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hp₁.2
      have har2 : a * r₂ + inv2a < N := by
        rw [hN_eq]; calc a * r₂ + inv2a < a * r₂ + a := Nat.add_lt_add_left hlt_inv _
          _ = a * (r₂ + 1) := by ring
          _ ≤ a * M := Nat.mul_le_mul_left _ hp₂.2
      have hw1_lt : ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) < N := inv2_pow_lt_ub hN_odd har1
      have hw2_lt : ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) < N := inv2_pow_lt_ub hN_odd har2
      have hw_pos_of : ∀ t r0 (har : a * r0 + inv2a < N), 1 ≤ ((inv2Mod N)^[t]) (a * r0 + inv2a) := by
        intro t r0 har; by_contra h0; have hw0 : ((inv2Mod N)^[t]) (a * r0 + inv2a) = 0 := by omega
        have hp := two_pow_inv2_pow_ub hN_odd har (t := t)
        rw [hw0, mul_zero, Nat.zero_mod] at hp; dsimp [inv2a] at hp; omega
      have hw1_pos := hw_pos_of t₁ r₁ har1
      have hw2_pos := hw_pos_of t₂ r₂ har2
      have hi1_21 : (2 * idxMap ⟨t₁, r₁⟩ + 1) % N = ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) := by
        dsimp only [idxMap]; simp only [show ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) ≠ 0 by omega, ↓reduceIte]
        have h2 := two_mul_inv2Mod hN_odd (by omega : ((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1 < N)
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t₁]) (a * r₁ + inv2a) - 1)) % N + 1) % N := by rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw1_pos, Nat.mod_eq_of_lt hw1_lt]
      have hi2_21 : (2 * idxMap ⟨t₂, r₂⟩ + 1) % N = ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) := by
        dsimp only [idxMap]; simp only [show ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) ≠ 0 by omega, ↓reduceIte]
        have h2 := two_mul_inv2Mod hN_odd (by omega : ((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1 < N)
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t₂]) (a * r₂ + inv2a) - 1)) % N + 1) % N := by rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw2_pos, Nat.mod_eq_of_lt hw2_lt]
      have hd : a ∣ N := by rw [hN_eq]; exact dvd_mul_right a M
      have hrel1 : (2 ^ t₁ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) % N = a * r₁ + inv2a := by
        rw [← Nat.mul_mod_mod, hi1_21, two_pow_inv2_pow_ub hN_odd har1]
      have hrel2 : (2 ^ t₂ * (2 * idxMap ⟨t₂, r₂⟩ + 1)) % N = a * r₂ + inv2a := by
        rw [← Nat.mul_mod_mod, hi2_21, two_pow_inv2_pow_ub hN_odd har2]
      have hth1 : thitOpt a ord2 ((2 * idxMap ⟨t₁, r₁⟩ + 1) % a) = some t₁ := by
        refine (thitOpt_some_iff_ub ha3 hord_pos hord_min hall).mpr ⟨hp₁.1, ?_⟩
        rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd _ hd, hrel1, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
      have hth2 : thitOpt a ord2 ((2 * idxMap ⟨t₂, r₂⟩ + 1) % a) = some t₂ := by
        refine (thitOpt_some_iff_ub ha3 hord_pos hord_min hall).mpr ⟨hp₂.1, ?_⟩
        rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd _ hd, hrel2, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_inv]
      rw [heq] at hth1
      have ht_eq : t₁ = t₂ := Option.some.inj (hth1.symm.trans hth2)
      subst ht_eq
      rw [heq] at hrel1
      have har_eq : a * r₁ + inv2a = a * r₂ + inv2a := hrel1.symm.trans hrel2
      have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by omega)
      subst hr_eq; rfl
    have hsum_eq_img :
        ∑ i ∈ Finset.range N,
          (match thitOpt a ord2 ((2 * i + 1) % a) with
           | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piPredMod P (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) =
        ∑ i ∈ ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap,
          (match thitOpt a ord2 ((2 * i + 1) % a) with
           | some t => wt (((2 ^ t * (2 * i + 1) - inv2a) / a) % M) * piPredMod P (a ^ k) (a * i + inv2a) ⌊((a : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) := by
      have himg_sub : ((Finset.range ord2).sigma (fun _ => Finset.range M)).image idxMap ⊆ Finset.range N := by
        intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨⟨t, r0⟩, hp, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have har0 : a * r0 + inv2a < N := by
          rw [hN_eq]; calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
            _ = a * (r0 + 1) := by ring
            _ ≤ a * M := Nat.mul_le_mul_left _ hp.2
        have hw_lt : ((inv2Mod N)^[t]) (a * r0 + inv2a) < N := inv2_pow_lt_ub hN_odd har0
        refine Finset.mem_range.mpr ?_; dsimp only [idxMap]; split_ifs
        · exact inv2Mod_lt hN_odd (by omega)
        · exact inv2Mod_lt hN_odd (by omega)
      symm
      refine Finset.sum_subset himg_sub ?_
      intro i hi hnot
      cases hth : thitOpt a ord2 ((2 * i + 1) % a) with
      | none => rfl
      | some t =>
        exfalso; apply hnot
        have hth_p := (thitOpt_some_iff_ub ha3 hord_pos hord_min hall).mp hth
        have h2ti_a : (2 ^ t * (2 * i + 1)) % a = inv2a := by rw [← Nat.mul_mod_mod]; exact hth_p.2
        have h2ti_ge : inv2a ≤ 2 ^ t * (2 * i + 1) := by have := Nat.mod_le (2 ^ t * (2 * i + 1)) a; omega
        let r0 := ((2 ^ t * (2 * i + 1) - inv2a) / a) % M
        have hr0_lt : r0 < M := Nat.mod_lt _ hM_pos
        rw [Finset.mem_image]
        refine ⟨⟨t, r0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hth_p.1, Finset.mem_range.mpr hr0_lt⟩, ?_⟩
        have har0 : a * r0 + inv2a < N := by
          rw [hN_eq]; calc a * r0 + inv2a < a * r0 + a := Nat.add_lt_add_left hlt_inv _
            _ = a * (r0 + 1) := by ring
            _ ≤ a * M := Nat.mul_le_mul_left _ hr0_lt
        have h2ti_N : (2 ^ t * (2 * i + 1)) % N = a * r0 + inv2a := by
          let X := 2 ^ t * (2 * i + 1)
          have hdiv_a : a ∣ X - inv2a := by
            have := (Nat.mod_add_div X a).symm; rw [h2ti_a] at this; exact ⟨X / a, by omega⟩
          have hX_eq : X = a * ((X - inv2a) / a) + inv2a := by rw [Nat.mul_div_cancel' hdiv_a]; omega
          have hdm : (X - inv2a) / a = r0 + M * (((X - inv2a) / a) / M) := (Nat.mod_add_div _ M).symm
          have hX_full : X = (a * r0 + inv2a) + N * (((X - inv2a) / a) / M) := by
            calc X = a * (r0 + M * (((X - inv2a) / a) / M)) + inv2a := by rw [← hdm]; exact hX_eq
              _ = (a * r0 + inv2a) + (a * M) * (((X - inv2a) / a) / M) := by ring
              _ = (a * r0 + inv2a) + N * (((X - inv2a) / a) / M) := by rw [← hN_eq]
          change X % N = a * r0 + inv2a
          rw [hX_full, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt har0]
        have hrel_w : (2 * i + 1) % N = ((inv2Mod N)^[t]) (a * r0 + inv2a) :=
          (two_pow_mod_eq_iff_inv2_pow_ub hN_odd har0 (m := 2 * i + 1) (t := t)).mp h2ti_N
        let w := ((inv2Mod N)^[t]) (a * r0 + inv2a)
        have hw_lt : w < N := inv2_pow_lt_ub hN_odd har0
        have hw_pos : 1 ≤ w := by
          by_contra h0; have : w = 0 := by omega
          have hp := two_pow_inv2_pow_ub hN_odd har0 (t := t)
          change (2 ^ t * w) % N = a * r0 + inv2a at hp
          rw [this, mul_zero, Nat.zero_mod] at hp; dsimp [inv2a] at hp; omega
        have hne_w : w ≠ 0 := by omega
        have hsub1 : (2 * i) % N = w - 1 := by
          have h2i_sub : (2 * i) % N < N := Nat.mod_lt _ hN_pos
          have hadd : (2 * i + 1) % N = ((2 * i) % N + 1) % N := by rw [Nat.add_mod]; simp
          rw [hadd] at hrel_w; change ((2 * i) % N + 1) % N = w at hrel_w
          by_cases hwrap : (2 * i) % N + 1 < N
          · rw [Nat.mod_eq_of_lt hwrap] at hrel_w; omega
          · have : (2 * i) % N + 1 = N := by omega
            rw [this, Nat.mod_self] at hrel_w; omega
        dsimp only [idxMap]; change inv2Mod N (if w = 0 then N - 1 else w - 1) = i
        simp only [hne_w, ↓reduceIte]
        have hiff := (two_mul_mod_eq_iff_inv2 hN_odd (by omega : w - 1 < N) (m := i)).mp hsub1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at hiff; exact hiff.symm
    rw [hsum_eq_img, Finset.sum_image hinj]
    exact Finset.sum_le_sum hpt_le
  rw [hterm1]
  exact le_trans (Nat.add_le_add_left hterm2 _) hrhs_ge

/-- **Universal Backward-Closed `(a, ord₂)`-Adic Discrete-Mellin Theorem**: any verified
`AxKLParams` + `AxTree` certificate proves `∃ C > 0, ∀ X ≥ b, X ^ Pc.pg ≤ C * (piPred P X) ^ Pc.qg`
for EVERY backward-closed predicate `P` under `collatzA Pc.a` with ANY witness `b ≥ 1`,
`b % Pc.a = (Pc.a + 1) / 2`, `P b`. -/
theorem ax_pred_pow_lower_bound_of_cert (Pc : AxKLParams) (ct wt : AxTree)
    (hok : Pc.ok = true) (hzip : axZipOk Pc.a Pc.k ct wt = true) (hchk : axFullCheckOk Pc ct wt = true)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatzA Pc.a n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hba : b % Pc.a = (Pc.a + 1) / 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ Pc.pg ≤ C * (piPred P X) ^ Pc.qg := by
  have hok' := hok
  unfold AxKLParams.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, ha3⟩, ha_odd⟩, hord_pos⟩, hpow2⟩, hord_min⟩, hcop_all⟩,
    hpg_pos⟩, hpg_lt⟩, ht0_pos⟩, hrhoD_pos⟩, hrho_lt⟩, hinv2_rhoN⟩, hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩,
    hcmx_pos⟩, hexp⟩, hseed_lb⟩, hseed_lt⟩, hdm_pos⟩, hdm_step⟩, hkwm_le⟩, hdt_len⟩, hkw_len⟩, hts_all⟩
  have ha_pos : 0 < Pc.a := by omega
  have hord_min' : ∀ s, 0 < s → s < Pc.ord2 → 2 ^ s % Pc.a ≠ 1 := by
    intro s hs1 hs2
    have h1 := List.all_eq_true.mp hord_min s (List.mem_range.mpr hs2)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    rcases h1 with h0 | hne
    · omega
    · exact hne
  have hzip_fn : ∀ r < Pc.a ^ (Pc.k - 2), ∀ s < Pc.a,
      AxTree.get Pc.a (Pc.k - 2) wt r ≤ AxTree.get Pc.a (Pc.k - 1) ct (r + s * Pc.a ^ (Pc.k - 2)) := by
    simpa only [axPow_eq] using axZipOk_sound ha_pos ct wt hzip
  have hchk_fn : ∀ i < Pc.a ^ (Pc.k - 1), axLeafOk Pc ct wt i = true := by
    simpa only [axPow_eq] using axFullCheckOk_sound Pc ha_pos ct wt hchk
  let rho : ℚ := (Pc.rhoN : ℚ) / (Pc.rhoD : ℚ)
  let mu : ℚ := (Pc.muN : ℚ) / (Pc.muD : ℚ)
  let inv2a : ℕ := (Pc.a + 1) / 2
  let stepMul : ℕ := ((2 ^ Pc.ord2 - 1) * inv2a) / Pc.a
  let N : ℕ := Pc.a ^ (Pc.k - 1)
  let M : ℕ := Pc.a ^ (Pc.k - 2)
  let c : ℕ → ℕ := fun i => AxTree.get Pc.a (Pc.k - 1) ct i
  let wt_fn : ℕ → ℕ := fun r => AxTree.get Pc.a (Pc.k - 2) wt r
  have hrhoD_q : (0 : ℚ) < Pc.rhoD := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < Pc.muD := by exact_mod_cast hmuD_pos
  have hwl_q : (0 : ℚ) < Pc.wl := by exact_mod_cast hwl_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hrho_exp_le : rho ^ Pc.pg ≤ mu ^ Pc.qg := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast hexp
  have hstep_dm : 1 ≤ ((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ Pc.dm := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity)]
    rw [mul_comm]; exact_mod_cast hdm_step
  have hkwm_q : (Pc.kwm : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.dm := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.kwm : ℚ) * (Pc.muN : ℚ) ^ Pc.dm ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.dm := by exact_mod_cast hkwm_le
    linarith only [this]
  let dSum : ℕ := Pc.dm + ∑ s ∈ Finset.range Pc.ord2, if Pc.a < 2 ^ (s + 1) then Pc.dts.getD s 0 else 0
  rcases exists_tSeed_ge_nat hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by
    dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := Pc.rhoN ^ Pc.pg * (Pc.wl * dSum * Pc.cmx * Pc.muN ^ tSeed) ^ Pc.qg
  let C : ℕ := max Cbig (Xcut ^ Pc.pg)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx_pos)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ Pc.qg := Nat.one_le_pow Pc.qg _ hpi1
    calc X ^ Pc.pg ≤ Xcut ^ Pc.pg := Nat.pow_le_pow_left (le_of_lt hX_lt) Pc.pg
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ Pc.qg := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨K_end, htSeed_le, hK_le, hK_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y₁⌋₊ ≤ piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredMod_mono (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < (inv2a : ℚ) → piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredMod_zero_of_lt (by dsimp [inv2a]; omega)
      · have hfl : ⌊y⌋₊ < inv2a := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piPredMod_zero_of_lt (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N,
            (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
             | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
             | none => 0))
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (K_end + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ))
            + (∑ i ∈ Finset.range N,
                (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
                 | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
                 | none => 0)))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := ax_weighted_diff_ineq_pred Pc.a Pc.ord2 Pc.k hback ha_odd ha3 hk2 hord_pos hpow2 hord_min' hcop_all
          c wt_fn hzip_fn (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c ((2 ^ Pc.ord2 * i + stepMul) % N) * piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ t / (2 ^ Pc.ord2 : ℚ)⌋₊
            + ∑ i ∈ Finset.range N,
                (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
                 | some s => wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) * piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊
                 | none => 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv : rho ^ t / (2 ^ Pc.ord2 : ℚ) = ((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t := by ring
        rw [hdiv] at hq'
        have hcast_m : ∀ i,
            ((match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
              | some s => wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) * piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊
              | none => 0 : ℕ) : ℚ) =
            (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
              | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
              | none => 0) := by
          intro i; cases thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) <;> simp
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hcast_m] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N,
              (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
               | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
               | none => 0) =
          ∑ i ∈ Finset.range N,
            (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
             | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
             | none => 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a)
        · simp
        · dsimp only; refine Finset.sum_congr rfl fun t _ => by ring
      have hswapR : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      rw [← hswap1, ← hswap2, ← hswapR, ← Finset.sum_add_distrib]
      simpa only [← mul_add] using hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((Pc.kwm : ℚ) / Pc.wl * S i - (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)) *
          (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) ≤
        (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) *
          ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu ((1 : ℚ) / (2 ^ Pc.ord2 : ℚ)) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) Pc.dm K_end hstep_dm
      have hmul_w : (Pc.kwm : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.dm * S i := mul_le_mul_of_nonneg_right hkwm_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hts_spec : ∀ s ∈ Finset.range Pc.ord2,
        let d := Pc.dts.getD s 0; let kw := Pc.kws.getD s 0
        if Pc.a < 2 ^ (s + 1) then
          (2 ^ (s + 1) * Pc.rhoD ^ d ≤ Pc.a * Pc.rhoN ^ d) ∧ (kw * Pc.muN ^ d ≤ Pc.wl * Pc.muD ^ d)
        else
          (2 ^ (s + 1) * Pc.rhoN ^ d ≤ Pc.a * Pc.rhoD ^ d) ∧ (kw * Pc.muD ^ d ≤ Pc.wl * Pc.muN ^ d) := by
      intro s hs
      have h1 := List.all_eq_true.mp hts_all s (List.mem_range.mpr (Finset.mem_range.mp hs))
      dsimp only at h1 ⊢
      split_ifs at h1 ⊢ <;> simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1
    have hbd2 : ∀ i ∈ Finset.range N,
        (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
         | some s =>
             let d := Pc.dts.getD s 0; let kw := Pc.kws.getD s 0
             let tail := if Pc.a < 2 ^ (s + 1) then (d : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0
             ((kw : ℚ) / Pc.wl * S i - tail) * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ)
         | none => 0)
        ≤ (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
           | some s => (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) *
               ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ t⌋₊ : ℚ)
           | none => 0) := by
      intro i _
      cases hth : thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
      | none => exact le_rfl
      | some s =>
        have hs : s < Pc.ord2 := ((thitOpt_some_iff_ub ha3 hord_pos hord_min' hcop_all).mp hth).1
        have hsp := hts_spec s (Finset.mem_range.mpr hs)
        dsimp only at hsp ⊢
        rw [mul_comm _ (wt_fn _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        split_ifs at hsp ⊢ with hbranch
        · rcases hsp with ⟨hstep_s, hkw_s⟩
          have hstep_q : 1 ≤ ((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) * rho ^ (Pc.dts.getD s 0) := by
            dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]; exact_mod_cast hstep_s
          have hkw_q : (Pc.kws.getD s 0 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ (Pc.dts.getD s 0) := by
            have hmn_q : (0 : ℚ) < Pc.muN := by exact_mod_cast (show 0 < Pc.muN by omega)
            have h1 : (Pc.kws.getD s 0 : ℚ) * Pc.muN ^ (Pc.dts.getD s 0) ≤ Pc.wl * Pc.muD ^ (Pc.dts.getD s 0) := by exact_mod_cast hkw_s
            dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q _)]; linarith only [h1]
          have hsh := mellin_backward_shift_ge (fun y => piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y⌋₊)
            (fun h => hmono_mod i _ _ h) rho mu ((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ))
            (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) (Pc.dts.getD s 0) K_end hstep_q
          have hmul_w : (Pc.kws.getD s 0 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ (Pc.dts.getD s 0) * S i := mul_le_mul_of_nonneg_right hkw_q (hS_nn i)
          linarith only [hsh, hmul_w]
        · rcases hsp with ⟨hstep_s, hkw_s⟩
          simp only [sub_zero]
          have hstep_q : rho ^ (Pc.dts.getD s 0) ≤ (Pc.a : ℚ) / (2 ^ (s + 1) : ℚ) := by
            dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]
            have hq_nat : ((2 ^ (s + 1) : ℕ) : ℚ) * Pc.rhoN ^ (Pc.dts.getD s 0) ≤ Pc.a * Pc.rhoD ^ (Pc.dts.getD s 0) := by exact_mod_cast hstep_s
            push_cast at hq_nat; linarith only [hq_nat]
          have hlt_inv2 : rho ^ (Pc.dts.getD s 0) < (inv2a : ℚ) := by
            have h2ge2 : (2 : ℚ) ≤ (2 ^ (s + 1) : ℚ) := by
              have : 2 ≤ 2 ^ (s + 1) := by calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              exact_mod_cast this
            have ha_div2 : (Pc.a : ℚ) / (2 ^ (s + 1) : ℚ) ≤ (Pc.a : ℚ) / 2 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2ge2
            have ha_lt_inv2 : (Pc.a : ℚ) / 2 < (inv2a : ℚ) := by
              have h2inv : 2 * inv2a = Pc.a + 1 := by dsimp [inv2a]; omega
              have hq : (2 : ℚ) * (inv2a : ℚ) = (Pc.a : ℚ) + 1 := by exact_mod_cast h2inv
              linarith only [hq]
            exact lt_of_le_of_lt (le_trans hstep_q ha_div2) ha_lt_inv2
          have hkw_q : (Pc.kws.getD s 0 : ℚ) / Pc.wl ≤ mu ^ (Pc.dts.getD s 0) := by
            have h1 : (Pc.kws.getD s 0 : ℚ) * Pc.muD ^ (Pc.dts.getD s 0) ≤ Pc.wl * Pc.muN ^ (Pc.dts.getD s 0) := by exact_mod_cast hkw_s
            dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]; linarith only [h1]
          have hsh := mellin_forward_shift_gen (fun y => piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊y⌋₊)
            (fun h => hmono_mod i _ _ h) (y0 := (inv2a : ℚ)) (fun h => hvanish i _ h)
            rho mu ((Pc.a : ℚ) / (2 ^ (s + 1) : ℚ)) hrho_gt1 hmu_pos (Pc.dts.getD s 0) K_end hlt_inv2 hstep_q
          have hmul_w : (Pc.kws.getD s 0 : ℚ) / Pc.wl * S i ≤ mu ^ (Pc.dts.getD s 0) * S i := mul_le_mul_of_nonneg_right hkw_q (hS_nn i)
          exact le_trans hmul_w hsh
    have htot := le_trans (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) hstep_sum
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / Pc.wl * S i ≤
          (((Pc.kwm : ℚ) / Pc.wl * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
            (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
             | some s => (Pc.kws.getD s 0 : ℚ) / Pc.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M)
             | none => 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hli := hchk_fn i hi; unfold axLeafOk at hli
      simp only [axPow_eq, Bool.and_eq_true, decide_eq_true_eq] at hli
      have hsub_nat := hli.2
      have hsub_q : ((Pc.wl : ℚ) * c i + 1) ≤
          (Pc.kwm : ℚ) * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
          ((match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
            | some s => Pc.kws.getD s 0 * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M)
            | none => 0 : ℕ) : ℚ) := by
        have hq' := (by exact_mod_cast hsub_nat :
          ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤
            ((Pc.kwm * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
              (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
               | some s => Pc.kws.getD s 0 * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M)
               | none => 0) : ℕ) : ℚ))
        push_cast at hq'; exact hq'
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      simp only [Nat.cast_one] at hdiv
      have hwl_ne : (Pc.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hc_l : ((Pc.wl : ℚ) * c i + 1) / Pc.wl = (c i : ℚ) + 1 / Pc.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hc_l] at hdiv
      cases hth : thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
      | none =>
        simp only [hth, Nat.cast_zero, add_zero] at hdiv ⊢
        have : (Pc.kwm * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ)) / Pc.wl =
            (Pc.kwm : ℚ) / Pc.wl * c ((2 ^ Pc.ord2 * i + stepMul) % N) := by ring
        linarith only [hdiv, this]
      | some s =>
        simp only [hth, Nat.cast_mul] at hdiv ⊢
        have : ((Pc.kwm : ℚ) * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
              (Pc.kws.getD s 0 : ℚ) * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M)) / Pc.wl =
            (Pc.kwm : ℚ) / Pc.wl * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
            (Pc.kws.getD s 0 : ℚ) / Pc.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) := by ring
        linarith only [hdiv, this]
    have hc_le_cmx : ∀ j < N, c j ≤ Pc.cmx := fun j hj => by
      have hli := hchk_fn j hj; unfold axLeafOk at hli; simp only [axPow_eq, Bool.and_eq_true, decide_eq_true_eq] at hli
      exact hli.1.2
    have hwt_le_cmx : ∀ r < M, wt_fn r ≤ Pc.cmx := fun r hr => by
      have hr_N : r < N := lt_of_lt_of_le hr (by
        have hNM : N = Pc.a * M := by
          calc N = Pc.a ^ ((Pc.k - 2) + 1) := by dsimp [N]; congr 1; omega
            _ = Pc.a ^ (Pc.k - 2) * Pc.a := pow_succ Pc.a (Pc.k - 2)
            _ = Pc.a * M := mul_comm _ _
        rw [hNM]; exact Nat.le_mul_of_pos_left M ha_pos)
      have hz := hzip_fn r hr 0 ha_pos; rw [zero_mul, add_zero] at hz
      exact le_trans hz (hc_le_cmx r hr_N)
    have hsum_pi : ∑ i ∈ Finset.range N, piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 1 ⌊rho ^ K_end⌋₊).filter (fun n => n % Pc.a ^ Pc.k = Pc.a * i + inv2a ∧ P n)) := by
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (Nat.eq_of_mul_eq_mul_left ha_pos (Nat.add_right_cancel (h1.2.1.symm.trans h2.2.1)))
      have hfl_le : ⌊rho ^ K_end⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hK_le
      unfold piPredMod piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨hni.1.1, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
            (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
          (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
           | some s => (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
               (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ)
           | none => 0))
        ≤ (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ)) +
          (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
           | some s => (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
               (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ)
           | none => 0)
          ≤ (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) ≤ Pc.cmx := by
          exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos ha_pos))
        have hw1 : ∀ r, (wt_fn (r % M) : ℚ) ≤ Pc.cmx := fun r => by
          exact_mod_cast hwt_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos ha_pos))
        let qx : ℚ := (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        cases hth : thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
        | none =>
          simp only [add_zero]
          have hd_le : (Pc.dm : ℚ) ≤ dSum := by exact_mod_cast (show Pc.dm ≤ dSum by omega)
          have h1 : (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) ≤ (dSum : ℚ) * qx * Pc.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) = (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) := by dsimp [qx]; ring
          have h3 : (dSum : ℚ) * qx * Pc.cmx = (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by dsimp [qx]; ring
          rw [h2, ← h3]; exact h1
        | some s =>
          dsimp only
          have hs : s < Pc.ord2 := ((thitOpt_some_iff_ub ha3 hord_pos hord_min' hcop_all).mp hth).1
          have hterm_le : (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) else 0) ≤
              ((∑ u ∈ Finset.range Pc.ord2, if Pc.a < 2 ^ (u + 1) then Pc.dts.getD u 0 else 0 : ℕ) : ℚ) := by
            have hle_nat := Finset.single_le_sum (f := fun u => if Pc.a < 2 ^ (u + 1) then Pc.dts.getD u 0 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
            split_ifs at hle_nat ⊢ <;> exact_mod_cast hle_nat
          have hd_sum_le : (Pc.dm : ℚ) + (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) else 0) ≤ dSum := by
            have hd_def : (dSum : ℚ) = (Pc.dm : ℚ) + ((∑ u ∈ Finset.range Pc.ord2, if Pc.a < 2 ^ (u + 1) then Pc.dts.getD u 0 else 0 : ℕ) : ℚ) := by
              dsimp [dSum]; push_cast; rfl
            linarith only [hd_def, hterm_le]
          have hwt_s := hw1 ((2 ^ s * (2 * i + 1) - inv2a) / Pc.a)
          split_ifs at hd_sum_le ⊢
          · have h1 : (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) ≤ (Pc.dm : ℚ) * qx * Pc.cmx :=
              mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h2 : (Pc.dts.getD s 0 : ℚ) * qx * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) ≤ (Pc.dts.getD s 0 : ℚ) * qx * Pc.cmx :=
              mul_le_mul_of_nonneg_left hwt_s (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h3 : ((Pc.dm : ℚ) + Pc.dts.getD s 0) * (qx * Pc.cmx) ≤ (dSum : ℚ) * (qx * Pc.cmx) :=
              mul_le_mul_of_nonneg_right hd_sum_le (mul_nonneg hnn (Nat.cast_nonneg _))
            have hL : (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) +
                (Pc.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) =
                (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) + (Pc.dts.getD s 0 : ℚ) * qx * (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ) := by dsimp [qx]; ring
            have hM : (Pc.dm : ℚ) * qx * Pc.cmx + (Pc.dts.getD s 0 : ℚ) * qx * Pc.cmx = ((Pc.dm : ℚ) + Pc.dts.getD s 0) * (qx * Pc.cmx) := by ring
            have hR : (dSum : ℚ) * (qx * Pc.cmx) = (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by dsimp [qx]; ring
            rw [hL, ← hR]; exact le_trans (add_le_add h1 h2) (hM ▸ h3)
          · simp only [zero_mul, add_zero] at hd_sum_le ⊢
            have h1 : (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) ≤ (dSum : ℚ) * qx * Pc.cmx :=
              mul_le_mul (mul_le_mul_of_nonneg_right hd_sum_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
            have h2 : (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) =
                (Pc.dm : ℚ) * qx * (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ) := by dsimp [qx]; ring
            have h3 : (dSum : ℚ) * qx * Pc.cmx = (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) := by dsimp [qx]; ring
            rw [h2, ← h3]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((Pc.kwm : ℚ) / Pc.wl * c ((2 ^ Pc.ord2 * i + stepMul) % N) +
            (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
             | some s => (Pc.kws.getD s 0 : ℚ) / Pc.wl * wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M)
             | none => 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((Pc.kwm : ℚ) / Pc.wl * S i - (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ)) *
              (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ))
          + (∑ i ∈ Finset.range N,
              (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
               | some s => ((Pc.kws.getD s 0 : ℚ) / Pc.wl * S i -
                   (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0)) *
                   (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ)
               | none => 0))
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (Pc.dm : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) *
                (c ((2 ^ Pc.ord2 * i + stepMul) % N) : ℚ)) +
             (∑ i ∈ Finset.range N,
               (match thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) with
                | some s => (if Pc.a < 2 ^ (s + 1) then (Pc.dts.getD s 0 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i + inv2a) ⌊rho ^ K_end⌋₊ : ℚ) else 0) *
                    (wt_fn (((2 ^ s * (2 * i + 1) - inv2a) / Pc.a) % M) : ℚ)
                | none => 0))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases thitOpt Pc.a Pc.ord2 ((2 * i + 1) % Pc.a) <;> dsimp <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i ≤ (dSum : ℚ) * Pc.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    have hMK_eq : Pc.a ^ Pc.k = Pc.a * N := by
      calc Pc.a ^ Pc.k = Pc.a ^ ((Pc.k - 1) + 1) := by congr 1; omega
        _ = Pc.a ^ (Pc.k - 1) * Pc.a := pow_succ Pc.a (Pc.k - 1)
        _ = Pc.a * N := mul_comm _ _
    let i0 : ℕ := (b % Pc.a ^ Pc.k) / Pc.a
    have hi0_lt : i0 < N := by
      have hlt : b % Pc.a ^ Pc.k < Pc.a ^ Pc.k := Nat.mod_lt b (Nat.pow_pos ha_pos)
      dsimp [i0]; nth_rw 2 [hMK_eq] at hlt
      exact (Nat.div_lt_iff_lt_mul ha_pos).mpr (by rw [mul_comm]; exact hlt)
    have hb_mod_eq : b % Pc.a ^ Pc.k = Pc.a * i0 + inv2a := by
      have hd : Pc.a ∣ Pc.a ^ Pc.k := by rw [hMK_eq]; exact dvd_mul_right Pc.a N
      have hma : (b % Pc.a ^ Pc.k) % Pc.a = inv2a := by rw [Nat.mod_mod_of_dvd b hd]; exact hba
      have hdm := (Nat.div_add_mod (b % Pc.a ^ Pc.k) Pc.a).symm
      rw [hma] at hdm; exact hdm
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (K_end + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i0 + inv2a) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i0 + inv2a) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredMod P (Pc.a ^ Pc.k) (Pc.a * i0 + inv2a) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredMod
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_fl⟩, hb_mod_eq, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i0 + inv2a) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredMod P (Pc.a ^ Pc.k) (Pc.a * i0 + inv2a) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i := by
      have hstep1 : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ (1 : ℚ) / Pc.wl * S i0 :=
        mul_le_mul_of_nonneg_left hSi0_lb (by positivity)
      have hstep2 : (1 : ℚ) / Pc.wl * S i0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / Pc.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hK_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ Pc.pg)))

private theorem exists_odd_of_collatzA_inv {a : ℕ} {P : ℕ → Prop}
    (hinv : ∀ k n, P (((collatzA a)^[k]) n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases he : n % 2 = 0
    · have hstep : ((collatzA a)^[1]) n = n / 2 := by simp [collatzA, he]
      exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
    · exact ⟨n, hn, by omega, hP⟩

private theorem divergentOrbitA_iter_iff (a k n : ℕ) :
    DivergentOrbitA a (((collatzA a)^[k]) n) ↔ DivergentOrbitA a n := by
  constructor
  · intro h B
    rcases h B with ⟨K, hK⟩
    refine ⟨K + k, fun m hm => ?_⟩
    have hsplit : m = (m - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact hK (m - k) (by omega)
  · intro h B
    rcases h B with ⟨K, hK⟩
    refine ⟨K, fun m hm => ?_⟩
    rw [← Function.iterate_add_apply]
    exact hK (m + k) (by omega)

private theorem reachesA_iter_iff_of_cyc {a target : ℕ}
    (hcyc : ReachesA a target (collatzA a target)) (k n : ℕ) :
    ReachesA a target (((collatzA a)^[k]) n) ↔ ReachesA a target n := by
  have hstep_iff : ∀ m, ReachesA a target (collatzA a m) ↔ ReachesA a target m := by
    intro m; constructor
    · rintro ⟨j, hj⟩; exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hj; subst hj; exact hcyc
      | succ j => exact ⟨j, by simpa [Function.iterate_succ_apply] using hj⟩
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]; exact (ih (collatzA a n)).trans (hstep_iff n)

/-!
### `5x + 1` Three Pairwise-Disjoint Cycle Basins (`{1}`, `{13}`, `{17}`) & Universal `γ = 3/8` Zero-One Laws
-/

private def cyc5_1List : List ℕ := [1, 3, 8, 4, 2]
private def cyc5_13List : List ℕ := [13, 33, 83, 208, 104, 52, 26]
private def cyc5_17List : List ℕ := [17, 43, 108, 54, 27, 68, 34]

private theorem cyc5_closed_iter {L : List ℕ} (hinv : ∀ x ∈ L, collatz5 x ∈ L) :
    ∀ k x, x ∈ L → (collatz5^[k]) x ∈ L := by
  intro k; induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (hinv x hx)

private theorem cyc5_1List_inv : ∀ x ∈ cyc5_1List, collatz5 x ∈ cyc5_1List := by decide
private theorem cyc5_13List_inv : ∀ x ∈ cyc5_13List, collatz5 x ∈ cyc5_13List := by decide
private theorem cyc5_17List_inv : ∀ x ∈ cyc5_17List, collatz5 x ∈ cyc5_17List := by decide

/-- Pairwise disjointness of the three known `5x + 1` cycle basins: `{1, 3, 8, 4, 2}`,
`{13, 33, 83, 208, 104, 52, 26}`, and `{17, 43, 108, 54, 27, 68, 34}`. -/
theorem reaches5_disjoint_1_13_17 (n : ℕ) :
    ¬ (ReachesA 5 1 n ∧ ReachesA 5 13 n) ∧
    ¬ (ReachesA 5 1 n ∧ ReachesA 5 17 n) ∧
    ¬ (ReachesA 5 13 n ∧ ReachesA 5 17 n) := by
  have hdisj : ∀ (t₁ t₂ : ℕ) (L₁ L₂ : List ℕ),
      (∀ x ∈ L₁, collatz5 x ∈ L₁) → (∀ x ∈ L₂, collatz5 x ∈ L₂) →
      t₁ ∈ L₁ → t₂ ∈ L₂ → t₁ ∉ L₂ → t₂ ∉ L₁ → ¬ (ReachesA 5 t₁ n ∧ ReachesA 5 t₂ n) := by
    intro t₁ t₂ L₁ L₂ h1 h2 ht1 ht2 h12 h21 ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    change (collatz5^[k₁]) n = t₁ at hk₁; change (collatz5^[k₂]) n = t₂ at hk₂
    by_cases hle : k₁ ≤ k₂
    · have hstep : (collatz5^[k₂ - k₁]) t₁ = t₂ := by
        rw [← hk₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hk₂]
      exact h21 (hstep ▸ cyc5_closed_iter h1 (k₂ - k₁) t₁ ht1)
    · have hstep : (collatz5^[k₁ - k₂]) t₂ = t₁ := by
        rw [← hk₂, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hk₁]
      exact h12 (hstep ▸ cyc5_closed_iter h2 (k₁ - k₂) t₂ ht2)
  refine ⟨hdisj 1 13 cyc5_1List cyc5_13List cyc5_1List_inv cyc5_13List_inv (by decide) (by decide) (by decide) (by decide),
    hdisj 1 17 cyc5_1List cyc5_17List cyc5_1List_inv cyc5_17List_inv (by decide) (by decide) (by decide) (by decide),
    hdisj 13 17 cyc5_13List cyc5_17List cyc5_13List_inv cyc5_17List_inv (by decide) (by decide) (by decide) (by decide)⟩

/-- **Universal Backward-Closed `5x + 1` Bound (`γ = 3/8`, pure `ℕ`)**: reuses `kl5K5_cert_witness`
(`625` states) for ANY backward-closed predicate `P` under `collatz5` with witness `b ≥ 1`, `b % 5 = 3`. -/
theorem piPred5_lower_bound_three_eighths_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb5 : b % 5 = 3) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 3 ≤ C * (piPred P X) ^ 8 := by
  rcases kl5K5_cert_witness with ⟨ct, wt, hok, hzip, hchk⟩
  exact ax_pred_pow_lower_bound_of_cert kl5K5Params ct wt hok hzip hchk hback hb1 hb5 hPb

/-- **Universal `5 ∤ a` Backward-Tree Growth Theorem for `5x + 1` (`γ = 3/8`)**: for EVERY
`a ≥ 1` with `a % 5 ≠ 0`, `|{n ∈ [1..X] : ReachesA 5 a n}|` grows at least as `c · X^{3/8}`. -/
theorem backwardTree5_card_lower_bound_three_eighths {a : ℕ} (ha : 1 ≤ a) (ha5 : a % 5 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 8 * a ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 a X : ℝ) := by
  have hback : ∀ n, 1 ≤ n → ReachesA 5 a (collatz5 n) → ReachesA 5 a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  have hpow2 : ∀ t : ℕ, ReachesA 5 a (2 ^ t * a) := by
    intro t; induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      refine hback (2 ^ (t + 1) * a) (by have := Nat.one_le_pow (t + 1) 2 (by decide); nlinarith) ?_
      have heq : collatz5 (2 ^ (t + 1) * a) = 2 ^ t * a := by
        unfold collatz5 collatzA
        rw [pow_succ', mul_assoc]; simp
      rw [heq]; exact ih
  have hex_b : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 8 * a ∧ b % 5 = 3 ∧ ReachesA 5 a b := by
    have hm : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hm with h | h | h | h
    · exact ⟨8 * a, by omega, le_rfl, by omega, by simpa using hpow2 3⟩
    · exact ⟨4 * a, by omega, by omega, by omega, by simpa using hpow2 2⟩
    · exact ⟨a, ha, by omega, h, ⟨0, rfl⟩⟩
    · exact ⟨2 * a, by omega, by omega, by omega, by simpa using hpow2 1⟩
  rcases hex_b with ⟨b, hb1, hb_le, hb5, hrb⟩
  rcases piPred5_lower_bound_three_eighths_nat hback hb1 hb5 hrb with ⟨C, hC, h⟩
  have h8 : ∀ X : ℕ, 8 * a ≤ X → X ^ 3 ≤ C * (piBasinA 5 a X) ^ 8 := fun X hX => h X (le_trans hb_le hX)
  simpa [show ((3 : ℝ) / (8 : ℕ)) = (3 / 8 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 a) (by decide) hC h8

/-- Unconditional `γ = 3/8` lower bound on the `{13}` `7`-cycle basin of `5x + 1`. -/
theorem piBasin5_thirteen_three_eighths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 13 X : ℝ) := by
  have hback : ∀ n, 1 ≤ n → ReachesA 5 13 (collatz5 n) → ReachesA 5 13 n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  rcases piPred5_lower_bound_three_eighths_nat hback (b := 13) (by decide) (by decide) ⟨0, rfl⟩ with ⟨C, hC, h⟩
  simpa [show ((3 : ℝ) / (8 : ℕ)) = (3 / 8 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 13) (by decide) hC h

/-- Unconditional `γ = 3/8` lower bound on the `{17}` `7`-cycle basin of `5x + 1`. -/
theorem piBasin5_seventeen_three_eighths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 43 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 17 X : ℝ) := by
  have hback : ∀ n, 1 ≤ n → ReachesA 5 17 (collatz5 n) → ReachesA 5 17 n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  have h43 : ReachesA 5 17 43 := ⟨6, rfl⟩
  rcases piPred5_lower_bound_three_eighths_nat hback (b := 43) (by decide) (by decide) h43 with ⟨C, hC, h⟩
  simpa [show ((3 : ℝ) / (8 : ℕ)) = (3 / 8 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 17) (by decide) hC h

/-- **Master `5x + 1` Fractal Zero-One Power-Law Dichotomy (`γ = 3/8`)**: for ANY `collatz5`-invariant
predicate `P`, if `P` holds for even ONE positive integer then `|{n ∈ [1..X] : P n}| ≥ c · X^{3/8}`
for all `X ≥ X₀`. -/
theorem orbit_invariant5_zero_one_three_eighths {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz5^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatzA_inv (a := 5) hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (5 * u + 1) / 2
  have hb_step : (collatz5^[1]) u = b := by simp [collatz5, collatzA, hu_odd, b]
  have hPb : P b := hb_step ▸ (hinv 1 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa using h)
  rcases piPred5_lower_bound_three_eighths_nat hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by decide) hC h with ⟨c, hc, hlb⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card]
  simpa [show ((3 : ℝ) / (8 : ℕ)) = (3 / 8 : ℝ) by norm_num] using hlb X hX

/-- **`5x + 1` Divergent-Orbit Zero-One Law (`γ = 3/8`)**. -/
theorem divergentOrbit5_zero_one_three_eighths (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit5 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit5).card : ℝ) :=
  orbit_invariant5_zero_one_three_eighths (divergentOrbitA_iter_iff 5) hex

/-- **`5x + 1` Non-`{1}` Zero-One Law (`γ = 3/8`)**: unconditionally realized by `n₀ = 13` (and `17`),
so `|{n ∈ [1..X] : ¬ ReachesOne5 n}| ≥ c · X^{3/8}` unconditionally! -/
theorem not_reachesOne5_lower_bound_three_eighths :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card : ℝ) := by
  have hcyc1 : ReachesA 5 1 (collatzA 5 1) := ⟨4, rfl⟩
  have hinv : ∀ k n, (¬ ReachesOne5 ((collatz5^[k]) n)) ↔ ¬ ReachesOne5 n := fun k n =>
    not_congr (reachesA_iter_iff_of_cyc hcyc1 k n)
  have h13 : ¬ ReachesOne5 13 := fun h => (reaches5_disjoint_1_13_17 13).1 ⟨h, ⟨0, rfl⟩⟩
  rcases orbit_invariant5_zero_one_three_eighths (P := fun n => ¬ ReachesOne5 n) hinv ⟨13, by decide, h13⟩ with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne5 n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

/-!
### `7x + 1` Universal `γ = 1/5` Backward-Tree & Zero-One Dichotomies
-/

/-- **Universal Backward-Closed `7x + 1` Bound (`γ = 1/5`, pure `ℕ`)**: reuses `kl7K4_cert_witness`
(`343` states) for ANY backward-closed predicate `P` under `collatz7` with witness `b ≥ 1`, `b % 7 = 4`. -/
theorem piPred7_lower_bound_one_fifth_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb7 : b % 7 = 4) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ≤ C * (piPred P X) ^ 5 := by
  rcases kl7K4_cert_witness with ⟨ct, wt, hok, hzip, hchk⟩
  simpa [kl7K4Params] using ax_pred_pow_lower_bound_of_cert kl7K4Params ct wt hok hzip hchk hback hb1 hb7 hPb

/-- **Universal Quadratic-Residue Backward-Tree Growth Theorem for `7x + 1` (`γ = 1/5`)**:
for EVERY `a ≥ 1` with `a % 7 ∈ {1, 2, 4}`, `|{n ∈ [1..X] : ReachesA 7 a n}| ≥ c · X^{1/5}`. -/
theorem backwardTree7_card_lower_bound_one_fifth {a : ℕ} (ha : 1 ≤ a)
    (ha7 : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (piBasinA 7 a X : ℝ) := by
  have hback : ∀ n, 1 ≤ n → ReachesA 7 a (collatz7 n) → ReachesA 7 a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz7, Function.iterate_succ_apply] using hk⟩
  have h2a : ReachesA 7 a (2 * a) := hback (2 * a) (by omega) (by rw [show collatz7 (2 * a) = a by simp [collatz7, collatzA]]; exact ⟨0, rfl⟩)
  have h4a : ReachesA 7 a (4 * a) := hback (4 * a) (by omega) (by rw [show collatz7 (4 * a) = 2 * a by unfold collatz7 collatzA; simp only [show (4 * a) % 2 = 0 by omega, ↓reduceIte]; omega]; exact h2a)
  have hex_b : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 4 * a ∧ b % 7 = 4 ∧ ReachesA 7 a b := by
    rcases ha7 with h | h | h
    · exact ⟨4 * a, by omega, le_rfl, by omega, h4a⟩
    · exact ⟨2 * a, by omega, by omega, by omega, h2a⟩
    · exact ⟨a, ha, by omega, h, ⟨0, rfl⟩⟩
  rcases hex_b with ⟨b, hb1, hb_le, hb7, hrb⟩
  rcases piPred7_lower_bound_one_fifth_nat hback hb1 hb7 hrb with ⟨C, hC, h⟩
  have h4 : ∀ X : ℕ, 4 * a ≤ X → X ^ 1 ≤ C * (piBasinA 7 a X) ^ 5 := fun X hX => by
    simpa [piBasinA] using h X (le_trans hb_le hX)
  simpa [show ((1 : ℝ) / (5 : ℕ)) = (1 / 5 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasinA 7 a) (by decide) hC h4

/-- **Master `7x + 1` Fractal Zero-One Power-Law Dichotomy (`γ = 1/5`)**: for ANY `collatz7`-invariant
predicate `P`, if `P` holds for even ONE positive integer then `|{n ∈ [1..X] : P n}| ≥ c · X^{1/5}`
for all `X ≥ X₀`. -/
theorem orbit_invariant7_zero_one_one_fifth {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz7^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatzA_inv (a := 7) hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (7 * u + 1) / 2
  have hb_step : (collatz7^[1]) u = b := by simp [collatz7, collatzA, hu_odd, b]
  have hPb : P b := hb_step ▸ (hinv 1 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa using h)
  rcases piPred7_lower_bound_one_fifth_nat hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  have h1 : ∀ X : ℕ, b ≤ X → X ^ 1 ≤ C * (piPred P X) ^ 5 := fun X hX => by simpa using h X hX
  rcases rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by decide) hC h1 with ⟨c, hc, hlb⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card]
  simpa [show ((1 : ℝ) / (5 : ℕ)) = (1 / 5 : ℝ) by norm_num] using hlb X hX

/-- **`7x + 1` Divergent-Orbit Zero-One Law (`γ = 1/5`)**. -/
theorem divergentOrbit7_zero_one_one_fifth (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit7).card : ℝ) :=
  orbit_invariant7_zero_one_one_fifth (divergentOrbitA_iter_iff 7) hex

/-- **`7x + 1` Non-`{1}` Zero-One Law (`γ = 1/5`)**. -/
theorem not_reachesOne7_zero_one_one_fifth (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card : ℝ) := by
  have hcyc1 : ReachesA 7 1 (collatzA 7 1) := ⟨2, rfl⟩
  rcases orbit_invariant7_zero_one_one_fifth (P := fun n => ¬ ReachesOne7 n)
    (fun k n => not_congr (reachesA_iter_iff_of_cyc hcyc1 k n)) hex with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne7 n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

end UniversalAxFractalEngine

/-!
## 3. Universal Negative-Collatz `3x - 1` Zero-One Power-Law Dichotomies (`γ = 7 / 10 = 0.700`)
-/

section UniversalThreeXMinusOne

open scoped Classical

private noncomputable def piPredModGt1 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ P n)).card

private noncomputable def piPredEvenModGt1 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n)).card

private noncomputable def piPredOddModGt1 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)).card

private theorem piPredModGt1_mono {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredModGt1 P M r x ≤ piPredModGt1 P M r y := by
  unfold piPredModGt1; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem negR_mod3_ub (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    negR k i < 3 ^ k ∧ negR k i % 3 = 1 := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  dsimp [negR]; constructor <;> omega

private theorem piPredModGt1_negR_lt4 {P : ℕ → Prop} {k i x : ℕ} (hk : 2 ≤ k)
    (hi : i < 3 ^ (k - 1)) (hx : x < 4) :
    piPredModGt1 P (3 ^ k) (negR k i) x = 0 := by
  unfold piPredModGt1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcond; simp only [Finset.mem_Icc] at hn
  have hm3 : n % 3 = 1 := by
    have hd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _⟩
    rw [← Nat.mod_mod_of_dvd n hd, hcond.1, (negR_mod3_ub k i hk hi).2]
  omega

private theorem piPredModGt1_split_parity (P : ℕ → Prop) (M r x : ℕ) :
    piPredModGt1 P M r x = piPredEvenModGt1 P M r x + piPredOddModGt1 P M r x := by
  unfold piPredModGt1 piPredEvenModGt1 piPredOddModGt1
  have hdisj : Disjoint
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n))
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hP⟩; by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hP⟩
    · right; exact ⟨hI, hm, by omega, hP⟩
  · rintro (⟨hI, hm, _, hP⟩ | ⟨hI, hm, _, hP⟩) <;> exact ⟨hI, hm, hP⟩

private theorem piPredModGt1_le_evenMod {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piPredModGt1 P M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piPredEvenModGt1 P M r ⌊q⌋₊ := by
  unfold piPredModGt1 piPredEvenModGt1
  by_cases hq : 0 ≤ q
  · have hq2 : 0 ≤ q / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => 2 * m) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_le : (m : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hm.1.2
      have h2m_le : ((2 * m : ℕ) : ℚ) ≤ q := by push_cast; linarith only [hm_le]
      have hP2m : P (2 * m) := hback (2 * m) (by omega) (by rw [show collatz3m (2 * m) = m by simp [collatz3m]]; exact hm.2.2)
      exact ⟨⟨by omega, (Nat.le_floor_iff hq).mpr h2m_le⟩,
        (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1, by omega, hP2m⟩
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
  · have hq0 : q / 2 ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos hq0]; simp

private theorem sum_piPredOddModGt1_fiber_collapse (P : ℕ → Prop) (M1 : ℕ) (hM1 : 0 < M1)
    (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ j : Fin 3, piPredOddModGt1 P (3 * M1) (c0 + j.val * M1) x =
      ((Finset.Icc 2 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j : Fin 3 => (Finset.Icc 2 x).filter (fun n => n % (3 * M1) = c0 + j.val * M1 ∧ n % 2 = 1 ∧ P n)) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + j₁.val * M1 = c0 + j₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piPredOddModGt1; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hI, hmod, hodd, hP⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 3), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hP⟩
  · rintro ⟨hI, hm1, hodd, hP⟩
    have hdiv_lt : (n % (3 * M1)) / M1 < 3 := by rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (3 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hP⟩
    have hmod2 : (n % (3 * M1)) % M1 = c0 := by rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 3)]; exact hm1
    have hq := Nat.mod_add_div (n % (3 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq; exact hq.symm

private theorem piPredModGt1_le_sum_odd_fiber_3m {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {k a : ℕ} (hk : 2 ≤ k) (_ha : a < 3 ^ k) (ha3 : a % 3 = 1) (y : ℚ) :
    piPredModGt1 P (3 ^ k) a ⌊(3 * y - 1) / 2⌋₊ ≤
      ∑ j : Fin 3, piPredOddModGt1 P (3 ^ k) (((2 * a + 1) / 3) % 3 ^ (k - 1) + j.val * 3 ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := 3 ^ (k - 1)
  let c0 := ((2 * a + 1) / 3) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 3 ^ k = 3 * M1 := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hsum_eq :
      ∑ j : Fin 3, piPredOddModGt1 P (3 ^ k) (c0 + j.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 2 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
    rw [hM_eq]; exact sum_piPredOddModGt1_fiber_collapse P M1 hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piPredModGt1
  by_cases hy : 3 ≤ y
  · have hy2 : 0 ≤ (3 * y - 1) / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => (2 * m + 1) / 3) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_mod3 : m % 3 = 1 := by
        have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
        rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, ha3]
      have hm4 : 4 ≤ m := by omega
      let n := (2 * m + 1) / 3
      have h3n : 3 * n = 2 * m + 1 := by dsimp [n]; omega
      have hn_ge3 : 3 ≤ n := by omega
      have hn_odd : n % 2 = 1 := by omega
      have hm_le : (m : ℚ) ≤ (3 * y - 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have : 3 * (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast h3n
        linarith only [hm_le, this]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := M1 * (m / 3 ^ k)
        have h3k_um : 3 ^ k * (m / 3 ^ k) = 3 * um := by dsimp [um]; rw [hM_eq]; ring
        have hm_decomp : m = a + 3 * um := by
          have hdm := (Nat.mod_add_div m (3 ^ k)).symm; rw [hm.2.1] at hdm; linarith
        have ha3' : 3 * ((2 * a + 1) / 3) = 2 * a + 1 := by omega
        have h2m_add : 2 * m + 1 = 3 * ((2 * a + 1) / 3 + 2 * um) := by linarith
        have hquot : n = (2 * a + 1) / 3 + 2 * M1 * (m / 3 ^ k) := by
          dsimp [n]; rw [h2m_add, Nat.mul_div_cancel_left _ (by decide)]; dsimp [um]; ring
        rw [hquot, show 2 * M1 * (m / 3 ^ k) = M1 * (2 * (m / 3 ^ k)) by ring, Nat.add_mul_mod_self_left]
      have hstep : collatz3m n = m := by unfold collatz3m; split_ifs with he <;> omega
      have hPn : P n := hback n (by omega) (hstep ▸ hm.2.2)
      exact ⟨⟨by omega, (Nat.le_floor_iff (by linarith)).mpr hn_le⟩, hn_mod_c0, hn_odd, hPn⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
      have h1 : m₁ % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m₁ hd, hm₁.2.1, ha3]
      have h2 : m₂ % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m₂ hd, hm₂.2.1, ha3]
      have he1 : 3 * ((2 * m₁ + 1) / 3) = 2 * m₁ + 1 := by omega
      have he2 : 3 * ((2 * m₂ + 1) / 3) = 2 * m₂ + 1 := by omega
      have heq' : (2 * m₁ + 1) / 3 = (2 * m₂ + 1) / 3 := heq
      omega
  · have hy_lt3 : y < 3 := lt_of_not_ge hy
    have hfl_lt4 : ⌊(3 * y - 1) / 2⌋₊ < 4 := by
      by_cases hneg : (3 * y - 1) / 2 ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; decide
      · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
    have hempty : ((Finset.Icc 2 ⌊(3 * y - 1) / 2⌋₊).filter (fun m => m % 3 ^ k = a ∧ P m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hcond; simp only [Finset.mem_Icc] at hm
      have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
      have hm3 : m % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m hd, hcond.1, ha3]
      omega
    rw [hempty]; exact Nat.zero_le _

private theorem negR_next4_spec_ub (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (4 * negR k i) % 3 ^ k = negR k (next4Idx k i) := by
  have hN_pos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  have hnr_lt : negR k (next4Idx k i) < 3 ^ k := (negR_mod3_ub k _ hk (Nat.mod_lt _ hN_pos)).1
  have hdiv : 4 * i + 2 = next4Idx k i + 3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1)) :=
    (Nat.mod_add_div (4 * i + 2) (3 ^ (k - 1))).symm
  have h4pos : 4 * (3 * i + 2) = 3 * next4Idx k i + 2 + 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by
    have : 3 * (3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1))) = 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by rw [h3k]; ring
    linarith
  have hq_le3 : (4 * i + 2) / 3 ^ (k - 1) ≤ 3 := by rw [Nat.div_le_iff_le_mul_add_pred hN_pos]; omega
  have hnxt_lt : next4Idx k i < 3 ^ (k - 1) := Nat.mod_lt _ hN_pos
  have h1 : 3 * i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  have h2 : 3 * next4Idx k i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  dsimp [negR] at hnr_lt ⊢
  have heq_z : (4 : ℤ) * ((3 ^ k : ℕ) - (3 * i + 2)) - ((3 ^ k : ℕ) - (3 * next4Idx k i + 2)) =
      (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) := by
    have h4z : (4 : ℤ) * (3 * (i : ℤ) + 2) =
        3 * (next4Idx k i : ℤ) + 2 + (3 ^ k : ℤ) * (((4 * i + 2) / 3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast h4pos
    zify [h1, h2, hq_le3]; linarith
  have hge_rhs : 3 ^ k - (3 * next4Idx k i + 2) ≤ 4 * (3 ^ k - (3 * i + 2)) := by
    have hnn : (0 : ℤ) ≤ (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hq_le3))
    zify [h1, h2]; push_cast at heq_z hnn; linarith only [heq_z, hnn]
  have hsub_eq : 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) =
      3 ^ k * (3 - (4 * i + 2) / 3 ^ (k - 1)) := by zify [h1, h2, hge_rhs, hq_le3]; exact heq_z
  have hdvd : 3 ^ k ∣ 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) := by rw [hsub_eq]; exact dvd_mul_right _ _
  have hmod_eq := (Nat.modEq_iff_dvd' hge_rhs).mpr hdvd
  rw [Nat.ModEq, Nat.mod_eq_of_lt hnr_lt] at hmod_eq; exact hmod_eq.symm

private theorem sum_inv2_triple_eq_fiber_3m_pred (P : ℕ → Prop) (k r c0 x : ℕ) (hk : 2 ≤ k)
    (hr : r < 3 ^ (k - 2)) (hc0 : c0 < 3 ^ (k - 1))
    (hrel : (2 * c0) % 3 ^ (k - 1) = (3 ^ (k - 1) - (3 * r + 2)) % 3 ^ (k - 1)) :
    ∑ t : Fin 3, piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * 3 ^ (k - 2)))) x =
      ∑ j : Fin 3, piPredOddModGt1 P (3 ^ k) (c0 + j.val * 3 ^ (k - 1)) x := by
  let N1 := 3 ^ (k - 2)
  let N := 3 ^ (k - 1)
  have hr' : r < N1 := hr
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hN_odd := three_pow_odd (k - 1)
  have har : N - (3 * r + 2) < N := by rw [hN_eq]; omega
  rw [h3k_eq, sum_piPredOddModGt1_fiber_collapse P N hN_pos c0 x hc0, ← h3k_eq]
  have hlt_triple : ∀ (t : Fin 3), negR k (r + t.val * N1) < 3 ^ k := fun t => by
    have : r + t.val * N1 < N := by
      rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
        _ = (t.val + 1) * N1 := by ring
        _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
    exact (negR_mod3_ub k _ hk this).1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun t : Fin 3 =>
        (Finset.Icc 2 x).filter (fun n => n % 3 ^ k = inv2Mod (3 ^ k) (negR k (r + t.val * N1)) ∧ n % 2 = 1 ∧ P n)) := by
    intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 * z) % 3 ^ k) (h1.2.1.symm.trans h2.2.1)
    rw [two_mul_inv2Mod h3k_odd (hlt_triple t₁), two_mul_inv2Mod h3k_odd (hlt_triple t₂)] at heq
    dsimp [negR] at heq
    have hmulN1 : t₁.val * N1 = t₂.val * N1 := by
      have ht1 : r + t₁.val * N1 < N := by
        rw [hN_eq]; calc r + t₁.val * N1 < N1 + t₁.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₁.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₁.isLt
      have ht2 : r + t₂.val * N1 < N := by
        rw [hN_eq]; calc r + t₂.val * N1 < N1 + t₂.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₂.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₂.isLt
      have hle1 : 3 * (r + t₁.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      have hle2 : 3 * (r + t₂.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hN1_pos hmulN1))
  unfold piPredOddModGt1; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨t, hI, hmod, hodd, hP⟩
    have h2n := (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mpr hmod
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hneg_eq : negR k (r + t.val * N1) = (N - (3 * r + 2)) + (2 - t.val) * N := by
      dsimp [negR]
      have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
      have hrN : r + t.val * N1 < N := by
        rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
      have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
      have h3rk : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      zify [h3rN, h3rk, ht_le2]
      have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
      have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
      rw [hz1, hz2]; ring
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      rw [← Nat.mod_mod_of_dvd (2 * n) hd, h2n, hneg_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt har]
    have hcongr : (2 * (n % N)) % N = (2 * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt har]
    exact ⟨hI, mul_mod_eq_cancel_ub (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)) (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      calc (2 * n) % N = (2 * (n % N)) % N := (Nat.mul_mod_mod 2 n N).symm
        _ = (2 * c0) % N := by rw [hn_N]
        _ = (N - (3 * r + 2)) % N := hrel
        _ = N - (3 * r + 2) := Nat.mod_eq_of_lt har
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hdiv : (2 * n) % 3 ^ k = (N - (3 * r + 2)) + N * (((2 * n) % 3 ^ k) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 * n) hd
      have hq := (Nat.mod_add_div ((2 * n) % 3 ^ k) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 * n) % 3 ^ k) / N < 3 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← h3k_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let t : Fin 3 := ⟨2 - ((2 * n) % 3 ^ k) / N, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    refine ⟨t, hI, ?_, hodd, hP⟩
    refine (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mp ?_
    rw [hdiv]; dsimp [t, negR]
    set qdiv : ℕ := ((2 * n) % 3 ^ k) / N
    have hq_le2 : qdiv ≤ 2 := by omega
    have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
    have hsub_N : r + (2 - qdiv) * N1 < N := by
      have hlt3 : r + (2 - qdiv) * N1 < 3 * N1 := by
        calc r + (2 - qdiv) * N1 < N1 + (2 - qdiv) * N1 := Nat.add_lt_add_right hr' _
          _ = (2 - qdiv + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le 2 qdiv))
      rwa [← hN_eq] at hlt3
    have hsub_le : 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 ^ k := by
      calc 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 * N := by omega
        _ = 3 ^ k := h3k_eq.symm
    zify [hq_le2, h3rN, hsub_le]
    have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
    have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
    rw [hz1, hz2]; ring

private theorem two_step_weighted_diff_ineq_3m_pred {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) {q : ℚ} (_hq : 0 ≤ q) :
    ∑ i ∈ Finset.range (3 ^ (k - 1)),
        c (next4Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊q / 4⌋₊
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piPredModGt1 P (3 ^ k) (negR k i) ⌊q⌋₊ := by
  let N := 3 ^ (k - 1)
  let N1 := 3 ^ (k - 2)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hsplit : ∀ i ∈ Finset.range N,
      piPredModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊
      + piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊
      + piPredOddModGt1 P (3 ^ k) (negR k i) ⌊q⌋₊
      ≤ piPredModGt1 P (3 ^ k) (negR k i) ⌊q⌋₊ := by
    intro i hi; rw [Finset.mem_range] at hi
    have hlt1 : negR k i < 3 ^ k := (negR_mod3_ub k i hk hi).1
    have hlt2 : inv2Mod (3 ^ k) (negR k i) < 3 ^ k := inv2Mod_lt h3k_odd hlt1
    have h1 := piPredModGt1_split_parity P (3 ^ k) (negR k i) ⌊q⌋₊
    have h2 := piPredModGt1_le_evenMod hback h3k_odd hlt1 q
    have h3 := piPredModGt1_split_parity P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊
    have h4 := piPredModGt1_le_evenMod hback h3k_odd hlt2 (q / 2)
    rw [show q / 2 / 2 = q / 4 by ring] at h4; omega
  have hrhs_expand :
      (∑ i ∈ Finset.range N, c i * piPredModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddModGt1 P (3 ^ k) (negR k i) ⌊q⌋₊)
      ≤ ∑ i ∈ Finset.range N, c i * piPredModGt1 P (3 ^ k) (negR k i) ⌊q⌋₊ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := Nat.mul_le_mul_left (c i) (hsplit i hi); linarith only [h]
  have hterm1 :
      ∑ i ∈ Finset.range N, c (next4Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊q / 4⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k j))) ⌊q / 4⌋₊ := by
    refine Finset.sum_bij (fun i _ => next4Idx k i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next4Idx_bijective_ub k hk (next4Idx k i₁) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next4Idx_bijective_ub k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hlt_i : negR k i < 3 ^ k := (negR_mod3_ub k i hk hi).1
      have hlt_n : negR k (next4Idx k i) < 3 ^ k := (negR_mod3_ub k _ hk (Nat.mod_lt _ hN_pos)).1
      have h4eq := negR_next4_spec_ub k i hk hi
      have hinv1 : inv2Mod (3 ^ k) (negR k (next4Idx k i)) = (2 * negR k i) % 3 ^ k :=
        ((two_mul_mod_eq_iff_inv2 h3k_odd hlt_n (m := 2 * negR k i)).mp (by rw [show 2 * (2 * negR k i) = 4 * negR k i by ring]; exact h4eq)).symm
      rw [hinv1]
      have hinv2 := (two_mul_mod_eq_iff_inv2 h3k_odd (Nat.mod_lt (2 * negR k i) (Nat.pow_pos (by decide))) (m := negR k i)).mp rfl
      rw [Nat.mod_eq_of_lt hlt_i] at hinv2; rw [← hinv2]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range N1, ∑ t : Fin 3, f (r + t.val * N1) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 3) _ => p.1 + p.2.val * N1) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; have := p.2.isLt; rw [hN_eq]; nlinarith
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + t₁.val * N1) / N1 = (r₂ + t₂.val * N1) / N1 := congrArg (· / N1) heq
      have hmod : (r₁ + t₁.val * N1) % N1 = (r₂ + t₂.val * N1) % N1 := congrArg (· % N1) heq
      rw [Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_t : j / N1 < 3 := by rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % N1, ⟨j / N1, hlt_t⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hN1_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / N1) N1, Nat.mod_add_div]
    · intro _ _; rfl
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k j)) ⌊q / 2⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((4 * q_idx) % N1) * piPredModGt1 P (3 ^ k) (negR k (3 * q_idx)) ⌊(3 * (q / 2) - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r1Idx k i = (4 * (i / 3)) % N1 from rfl, show 3 * (i / 3) = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddModGt1 P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (4 * q_idx) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      exact mul_mod_eq_cancel_ub (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hq₁ hq₂ heq
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      have hq_idx' : q_idx < N1 := hq_idx
      let r := (4 * q_idx) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx)
      have h3q_lt : 3 * q_idx < 3 ^ (k - 1) := by change 3 * q_idx < N; rw [hN_eq]; omega
      have ha_lt : a < 3 ^ k := (negR_mod3_ub k (3 * q_idx) hk h3q_lt).1
      have ha_m3 : a % 3 = 1 := (negR_mod3_ub k (3 * q_idx) hk h3q_lt).2
      have hfib := piPredModGt1_le_sum_odd_fiber_3m hback hk ha_lt ha_m3 (q / 2)
      let c0 := ((2 * a + 1) / 3) % N
      have h2a_div : (2 * a + 1) / 3 = 2 * N - 6 * q_idx - 1 := by dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
      have hrel : (2 * c0) % N = (N - (3 * r + 2)) % N := by
        let d := (4 * q_idx) / N1
        let w := N1 * d
        have h4q : 4 * q_idx = r + w := (Nat.mod_add_div (4 * q_idx) N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 3 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have h3r_le : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
        have hsub_1 : 6 * q_idx ≤ 2 * N := by rw [hN_eq]; omega
        have hsub_2 : 1 ≤ 2 * N - 6 * q_idx := by rw [hN_eq]; omega
        have hsub_z : (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) - ((N - (3 * r + 2) : ℕ) : ℤ) =
            (N : ℤ) * (3 - (d : ℤ)) := by
          zify [hsub_1, hsub_2, h3r_le]
          have h4q_z : (4 * (q_idx : ℤ)) = (r : ℤ) + (w : ℤ) := by exact_mod_cast h4q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h4q_z, h3w_z]
        have hle_rhs : N - (3 * r + 2) ≤ 2 * (2 * N - 6 * q_idx - 1) := by
          have hnn : (0 : ℤ) ≤ (N : ℤ) * (3 - (d : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd_le))
          have hle_z : ((N - (3 * r + 2) : ℕ) : ℤ) ≤ (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) := by
            linarith only [hsub_z, hnn]
          exact_mod_cast hle_z
        have hsub : 2 * (2 * N - 6 * q_idx - 1) - (N - (3 * r + 2)) = N * (3 - d) := by
          zify [hle_rhs, hd_le]; exact hsub_z
        have hc0_eq : (2 * (2 * N - 6 * q_idx - 1)) % N = (N - (3 * r + 2)) % N :=
          ((Nat.modEq_iff_dvd' hle_rhs).mpr (by rw [hsub]; exact dvd_mul_right _ _)).symm
        calc (2 * c0) % N = (2 * (2 * N - 6 * q_idx - 1)) % N := by dsimp [c0]; rw [h2a_div, Nat.mul_mod_mod]
          _ = (N - (3 * r + 2)) % N := hc0_eq
      rw [sum_inv2_triple_eq_fiber_3m_pred P k r c0 ⌊q / 2⌋₊ hk hr_lt (Nat.mod_lt _ hN_pos) hrel]
      exact Nat.mul_le_mul_left _ hfib
    · exact fun _ _ _ => Nat.zero_le _
  have hterm3 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddModGt1 P (3 ^ k) (negR k j) ⌊q⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredModGt1 P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((2 * q_idx + 1) % N1) * piPredModGt1 P (3 ^ k) (negR k (3 * q_idx + 2)) ⌊(3 * q - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r3Idx k i = (2 * (i / 3) + 1) % N1 from rfl, show 3 * (i / 3) + 2 = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddModGt1 P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddModGt1 P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (2 * q_idx + 1) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      have h2q : (2 * q₁) % N1 = (2 * q₂) % N1 := by
        by_cases hle : q₁ ≤ q₂
        · have hsub : (2 * q₂ + 1) - (2 * q₁ + 1) = 2 * (q₂ - q₁) := by omega
          have hd : N1 ∣ 2 * (q₂ - q₁) := hsub ▸ (Nat.modEq_iff_dvd' (by omega)).mp heq
          have : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₂ = q₁ by omega]
        · have hsub : (2 * q₁ + 1) - (2 * q₂ + 1) = 2 * (q₁ - q₂) := by omega
          have hd : N1 ∣ 2 * (q₁ - q₂) := hsub ▸ (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
          have : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₁ = q₂ by omega]
      exact mul_mod_eq_cancel_ub (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) hq₁ hq₂ h2q
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      have hq_idx' : q_idx < N1 := hq_idx
      let r := (2 * q_idx + 1) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx + 2)
      have h3q2_lt : 3 * q_idx + 2 < 3 ^ (k - 1) := by change 3 * q_idx + 2 < N; rw [hN_eq]; omega
      have ha_lt : a < 3 ^ k := (negR_mod3_ub k (3 * q_idx + 2) hk h3q2_lt).1
      have ha_m3 : a % 3 = 1 := (negR_mod3_ub k (3 * q_idx + 2) hk h3q2_lt).2
      have hfib := piPredModGt1_le_sum_odd_fiber_3m hback hk ha_lt ha_m3 q
      have hc0_eq : ((2 * a + 1) / 3) % N = N - (3 * r + 2) := by
        have h2a_div : (2 * a + 1) / 3 = 2 * N - 3 * (2 * q_idx + 1) - 2 := by dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
        let d := (2 * q_idx + 1) / N1
        let w := N1 * d
        have h2q : 2 * q_idx + 1 = r + w := (Nat.mod_add_div _ N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 1 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have hsum_rel : 2 * N - 3 * (2 * q_idx + 1) - 2 = (N - (3 * r + 2)) + N * (1 - d) := by
          have h1 : 3 * (2 * q_idx + 1) ≤ 2 * N := by rw [hN_eq]; omega
          have h1b : 2 ≤ 2 * N - 3 * (2 * q_idx + 1) := by rw [hN_eq]; omega
          have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
          zify [h1, h1b, h2, hd_le]
          have h2q_z : 2 * (q_idx : ℤ) + 1 = (r : ℤ) + (w : ℤ) := by exact_mod_cast h2q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h2q_z, h3w_z]
        have h3r2 : N - (3 * r + 2) < N := by rw [hN_eq]; omega
        rw [h2a_div, hsum_rel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
      rw [hc0_eq] at hfib
      have hbij : ∑ t : Fin 3, piPredOddModGt1 P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ =
          ∑ j : Fin 3, piPredOddModGt1 P (3 ^ k) ((N - (3 * r + 2)) + j.val * N) ⌊q⌋₊ := by
        refine Finset.sum_bij (fun t _ => ⟨2 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ _ t₂ _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
        · intro j _; refine ⟨⟨2 - j.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
        · intro t _; dsimp [negR]
          have hrt_N : r + t.val * N1 < N := by
            rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr_lt _
              _ = (t.val + 1) * N1 := by ring
              _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
          have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
          have h1 : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
          have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
          have heq_sub : 3 ^ k - (3 * (r + t.val * N1) + 2) = (N - (3 * r + 2)) + (2 - t.val) * N := by
            zify [h1, h2, ht_le2]
            have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
            have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
            rw [hz1, hz2]; ring
          rw [heq_sub]
      rw [hbij]; exact Nat.mul_le_mul_left _ hfib
    · exact fun _ _ _ => Nat.zero_le _
  rw [hterm1]
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left hterm2 _) hterm3) hrhs_expand

/-- **Universal Backward-Closed Zero-Discrepancy `3x - 1` Discrete-Mellin Theorem**: reuses any
zero-discrepancy `KLParams` cert (`3 * rhoD^d34 ≤ 2 * rhoN^d34`, `3 * rhoN^d32 ≤ 4 * rhoD^d32`)
to prove `∃ C > 0, ∀ X ≥ b, X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b` for EVERY `n ≥ 2` backward-closed
predicate `P` under `collatz3m` with witness `b ≥ 4`, `b % 3 = 1`, `P b`. -/
theorem piPred3m_pow_lower_bound_zero_disc (Pc : KLParams) (ct wt : KLTree)
    (hok : Pc.ok = true)
    (hzip : ∀ r, r < 3 ^ (Pc.k - 2) →
      KLTree.get (Pc.k - 2) wt r =
        min (KLTree.get (Pc.k - 1) ct r)
          (min (KLTree.get (Pc.k - 1) ct (r + 3 ^ (Pc.k - 2)))
               (KLTree.get (Pc.k - 1) ct (r + 2 * 3 ^ (Pc.k - 2)))))
    (hsub : ∀ i, i < 3 ^ (Pc.k - 1) →
      1 ≤ KLTree.get (Pc.k - 1) ct i ∧ KLTree.get (Pc.k - 1) ct i ≤ Pc.cmx ∧
      Pc.wl * KLTree.get (Pc.k - 1) ct i + 1 ≤
        Pc.w4 * KLTree.get (Pc.k - 1) ct ((4 * i + 2) % 3 ^ (Pc.k - 1)) +
        (if i % 3 = 0 then Pc.w34 * KLTree.get (Pc.k - 2) wt ((4 * (i / 3)) % 3 ^ (Pc.k - 2))
         else if i % 3 = 2 then Pc.w32 * KLTree.get (Pc.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (Pc.k - 2))
         else 0))
    (hzd34 : 3 * Pc.rhoD ^ Pc.d34 ≤ 2 * Pc.rhoN ^ Pc.d34)
    (hzd32 : 3 * Pc.rhoN ^ Pc.d32 ≤ 4 * Pc.rhoD ^ Pc.d32)
    {P : ℕ → Prop} (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {b : ℕ} (hb4 : 4 ≤ b) (hb3 : b % 3 = 1) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (Pc.rhoN : ℚ) / (Pc.rhoD : ℚ)
  let mu : ℚ := (Pc.muN : ℚ) / (Pc.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < Pc.rhoD := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < Pc.muD := by exact_mod_cast hmuD_pos
  have hwl_q : (0 : ℚ) < Pc.wl := by exact_mod_cast hwl_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hrho_exp_le : rho ^ Pc.a ≤ mu ^ Pc.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ Pc.d4 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity)]
    have : (4 : ℚ) * (Pc.rhoD : ℚ) ^ Pc.d4 ≤ (Pc.rhoN : ℚ) ^ Pc.d4 := by exact_mod_cast h_d4
    linarith only [this]
  have hstep_d34_zd : 1 ≤ (2 / 3 : ℚ) * rho ^ Pc.d34 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast hzd34
  have hstep_d32_zd : rho ^ Pc.d32 ≤ (4 / 3 : ℚ) := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by norm_num)]
    rw [mul_comm]; exact_mod_cast hzd32
  have hw4_q : (Pc.w4 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d4 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w4 : ℚ) * (Pc.muN : ℚ) ^ Pc.d4 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d4 := by exact_mod_cast hw4
    linarith only [this]
  have hw34_q : (Pc.w34 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d34 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w34 : ℚ) * (Pc.muN : ℚ) ^ Pc.d34 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d34 := by exact_mod_cast hw34
    linarith only [this]
  have hw32_q : (Pc.w32 : ℚ) / Pc.wl ≤ mu ^ Pc.d32 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (Pc.w32 : ℚ) * (Pc.muD : ℚ) ^ Pc.d32 ≤ (Pc.wl : ℚ) * (Pc.muN : ℚ) ^ Pc.d32 := by exact_mod_cast hw32
    linarith only [this]
  rcases exists_tSeed_ge_nat hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := Pc.rhoN ^ Pc.a * (Pc.wl * (Pc.d4 + Pc.d34) * Pc.cmx * Pc.muN ^ tSeed) ^ Pc.b
  let C : ℕ := max Cbig (Xcut ^ Pc.a)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ Pc.b := Nat.one_le_pow Pc.b _ hpi1
    calc X ^ Pc.a ≤ Xcut ^ Pc.a := Nat.pow_le_pow_left (le_of_lt hX_lt) Pc.a
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ Pc.b := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨M, htSeed_le, hM_le, hM_lt⟩
    let N := 3 ^ (Pc.k - 1)
    let N1 := 3 ^ (Pc.k - 2)
    let c : ℕ → ℕ := fun i => KLTree.get (Pc.k - 1) ct i
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmin_eq : ∀ r < N1, KLTree.get (Pc.k - 2) wt r = min3Val N1 c r := fun r hr => hzip r hr
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y₁⌋₊ ≤ piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredModGt1_mono (Nat.floor_mono hle)
    have hvanish4 : ∀ i < N, ∀ y : ℚ, y < 4 → piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y⌋₊ = 0 := by
      intro i hi y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredModGt1_negR_lt4 (by omega) hi (by decide)
      · exact piPredModGt1_negR_lt4 (by omega) hi ((Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy)
    have hzd_34_pt : ∀ i < N, ∀ q : ℚ,
        piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * q⌋₊ ≤
          piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ := by
      intro i hi q
      by_cases hq6 : 6 ≤ q
      · exact piPredModGt1_mono (Nat.floor_mono (by linarith))
      · rw [hvanish4 i hi ((2 / 3 : ℚ) * q) (by linarith)]; exact Nat.zero_le _
    have hzd_32_pt : ∀ i < N, ∀ q : ℚ,
        piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * q⌋₊ ≤
          piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(3 * q - 1) / 2⌋₊ := by
      intro i hi q
      by_cases hq3 : 3 ≤ q
      · exact piPredModGt1_mono (Nat.floor_mono (by linarith))
      · rw [hvanish4 i hi ((4 / 3 : ℚ) * q) (by linarith)]; exact Nat.zero_le _
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (M + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
            + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
            + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat_ex := two_step_weighted_diff_ineq_3m_pred hback Pc.k (by omega) c (pow_nonneg hrho_nn t)
        have hnat_zd :
            ∑ i ∈ Finset.range N, c (next4Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t / 4⌋₊
            + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ else 0)
            + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ else 0)
            ≤ ∑ i ∈ Finset.range N, c i * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t⌋₊ := by
          refine le_trans (Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_) hnat_ex
          · refine Finset.sum_le_sum fun i hi => ?_; split_ifs
            · exact Nat.mul_le_mul_left _ (hzd_34_pt i (Finset.mem_range.mp hi) (rho ^ t))
            · exact le_rfl
          · refine Finset.sum_le_sum fun i hi => ?_; split_ifs
            · exact Nat.mul_le_mul_left _ (hzd_32_pt i (Finset.mem_range.mp hi) (rho ^ t))
            · exact le_rfl
        have hq' : ((∑ i ∈ Finset.range N, c (next4Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t / 4⌋₊
            + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ else 0)
            + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx Pc.k i) * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ else 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by exact_mod_cast hnat_zd
        have hdiv4 : rho ^ t / 4 = (1 / 4 : ℚ) * rho ^ t := by ring
        rw [hdiv4] at hq'
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_zero] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswap3 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswapR : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
      rw [hswap1, hswap2, hswap3, hswapR] at hsum_t; exact hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ)) *
          (c (next4Idx Pc.k i) : ℚ) ≤
        (c (next4Idx Pc.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (1 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d4 M hstep_d4
      have hmul_w : (Pc.w4 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ)) *
          (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(2 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu (2 / 3 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d34 M hstep_d34_zd
        have hmul_w : (Pc.w34 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
        linarith only [hsh, hmul_w]
      · exact le_rfl
    have hbd3 : ∀ i ∈ Finset.range N,
        (if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊(4 / 3 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i hi; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := 4) (fun h => hvanish4 i (Finset.mem_range.mp hi) _ h)
          rho mu (4 / 3 : ℚ) hrho_gt1 hmu_pos Pc.d32 M (lt_of_le_of_lt hstep_d32_zd (by norm_num)) hstep_d32_zd
        have hmul_w : (Pc.w32 : ℚ) / Pc.wl * S i ≤ mu ^ Pc.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
        exact le_trans hmul_w hsh
      · exact le_rfl
    have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) (Finset.sum_le_sum hbd3)) hstep_sum
    have hN_pos : 0 < N := Nat.pow_pos (by decide)
    have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
    have hN_eq : N = 3 * N1 := by
      calc N = 3 ^ ((Pc.k - 2) + 1) := by dsimp [N]; congr 1; omega
        _ = 3 ^ (Pc.k - 2) * 3 := pow_succ 3 (Pc.k - 2)
        _ = 3 * N1 := mul_comm _ _
    have h3k_eq : 3 ^ Pc.k = 3 * N := by
      calc 3 ^ Pc.k = 3 ^ ((Pc.k - 1) + 1) := by congr 1; omega
        _ = 3 ^ (Pc.k - 1) * 3 := pow_succ 3 (Pc.k - 1)
        _ = 3 * N := mul_comm _ _
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / Pc.wl * S i ≤
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsub_i := (hsub i hi).2.2
      have hsub_q : (Pc.wl : ℚ) * c i + 1 ≤
          (Pc.w4 : ℚ) * c (next4Idx Pc.k i) +
          (if i % 3 = 0 then (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i) else 0) +
          (if i % 3 = 2 then (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i) else 0) := by
        have h1 : (4 * (i / 3)) % N1 < N1 := Nat.mod_lt _ hN1_pos
        have h3 : (2 * (i / 3) + 1) % N1 < N1 := Nat.mod_lt _ hN1_pos
        rw [hmin_eq _ h1, hmin_eq _ h3] at hsub_i
        have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
          show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hsub_i ⊢
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w34 * min3Val N1 c (r1Idx Pc.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w32 * min3Val N1 c (r3Idx Pc.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (Pc.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hl : ((Pc.wl : ℚ) * c i + 1) / Pc.wl = (c i : ℚ) + 1 / Pc.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hl] at hdiv
      have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
        show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hdiv ⊢
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i)) / Pc.wl = (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
    have hc_le_cmx : ∀ j < N, c j ≤ Pc.cmx := fun j hj => (hsub j hj).2.1
    have hmin_le_cmx : ∀ r < N1, min3Val N1 c r ≤ Pc.cmx := fun r hr =>
      le_trans (min_le_left _ _) (hc_le_cmx r (by rw [hN_eq]; omega))
    have hsum_pi : ∑ i ∈ Finset.range N, piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 2 ⌊rho ^ M⌋₊).filter (fun n => n % 3 ^ Pc.k = negR Pc.k i ∧ P n)) := by
        intro i₁ hi₁ i₂ hi₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2
        have heq := h1.2.1.symm.trans h2.2.1; dsimp [negR] at heq
        have hlt1 : 3 * i₁ + 2 ≤ 3 ^ Pc.k := by rw [h3k_eq]; have := Finset.mem_range.mp hi₁; omega
        have hlt2 : 3 * i₂ + 2 ≤ 3 ^ Pc.k := by rw [h3k_eq]; have := Finset.mem_range.mp hi₂; omega
        exact hne (by omega)
      have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hM_le
      unfold piPredModGt1 piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨by omega, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
        (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
        ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
          (if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c (next4Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ hN_pos)
        have hm1 : (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ hN1_pos)
        let qx : ℚ := (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        split_ifs
        · have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ (Pc.d4 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ (Pc.d34 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) +
              (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) + (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) := by dsimp [qx]; ring
          have hR : (Pc.d4 : ℚ) * qx * Pc.cmx + (Pc.d34 : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) := by dsimp [qx]; push_cast; ring
          rw [hL, ← hR]; exact add_le_add h1 h2
        · simp only [add_zero]
          have hd_le : (Pc.d4 : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right Pc.d4 Pc.d34
          have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) := by dsimp [qx]; ring
          have hR : ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) := by dsimp [qx]; ring
          rw [hL, ← hR]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ)) *
              (c (next4Idx Pc.k i) : ℚ))
          + (∑ i ∈ Finset.range N,
              if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ)) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          + (∑ i ∈ Finset.range N,
              if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0)
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) *
                (c (next4Idx Pc.k i) : ℚ)) +
             (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i) ⌊rho ^ M⌋₊ : ℚ) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    let rb : ℕ := b % 3 ^ Pc.k
    have hrb_lt : rb < 3 ^ Pc.k := Nat.mod_lt b (Nat.pow_pos (by decide))
    have hrb_m3 : rb % 3 = 1 := by
      have hd : 3 ∣ 3 ^ Pc.k := by rw [h3k_eq]; exact dvd_mul_right 3 N
      dsimp [rb]; rw [Nat.mod_mod_of_dvd b hd]; exact hb3
    let i0 : ℕ := (3 ^ Pc.k - rb - 2) / 3
    have hi0_lt : i0 < N := by
      dsimp [i0]; rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
    have hi0_negR : negR Pc.k i0 = rb := by
      dsimp [negR, i0]
      have h3k_m3 : 3 ^ Pc.k % 3 = 0 := by rw [h3k_eq]; omega
      have hdiv3 : (3 ^ Pc.k - rb - 2) % 3 = 0 := by omega
      have hq : 3 * ((3 ^ Pc.k - rb - 2) / 3) = 3 ^ Pc.k - rb - 2 := by omega
      omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i0) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i0) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredModGt1
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_le_fl⟩,
          hi0_negR.symm, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredModGt1 P (3 ^ Pc.k) (negR Pc.k i0) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i := by
      have hstep1 : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ (1 : ℚ) / Pc.wl * S i0 :=
        mul_le_mul_of_nonneg_left hSi0_lb (by positivity)
      have hstep2 : (1 : ℚ) / Pc.wl * S i0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / Pc.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hM_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ Pc.a)))

/-- **Universal Backward-Closed `3x - 1` Bound (`γ = 7 / 10 = 0.700`, pure `ℕ`)**: reuses
`kl9_3m_cert_witness` (`6,561` states) for ANY `n ≥ 2` backward-closed predicate `P` under
`collatz3m` with witness `b ≥ 4`, `b % 3 = 1`. -/
theorem piPred3m_lower_bound_seven_tenths_nat {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {b : ℕ} (hb4 : 4 ≤ b) (hb3 : b % 3 = 1) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 7 ≤ C * (piPred P X) ^ 10 := by
  rcases kl9_3m_cert_witness with ⟨ct, wt, hok, hzip, hsub, hzd34, hzd32⟩
  exact piPred3m_pow_lower_bound_zero_disc klParams9_3m ct wt hok hzip hsub hzd34 hzd32 hback hb4 hb3 hPb

/-- **Universal `3 ∤ a` Backward-Tree Growth Theorem for `3x - 1` (`γ = 7 / 10 = 0.700`)**:
for EVERY positive integer `a ≥ 1` with `a % 3 ≠ 0`, `piBasin3m a X ≥ c · X^{7/10}`. -/
theorem backwardTree3m_card_lower_bound_seven_tenths {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m a X : ℝ) := by
  have hback : ∀ n, 2 ≤ n → Reaches3m a (collatz3m n) → Reaches3m a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  have h2a : Reaches3m a (2 * a) := hback (2 * a) (by omega) (by rw [show collatz3m (2 * a) = a by simp [collatz3m]]; exact ⟨0, rfl⟩)
  have h4a : Reaches3m a (4 * a) := hback (4 * a) (by omega) (by rw [show collatz3m (4 * a) = 2 * a by unfold collatz3m; simp only [show (4 * a) % 2 = 0 by omega, ↓reduceIte]; omega]; exact h2a)
  have hex_b : ∃ b : ℕ, 4 ≤ b ∧ b ≤ 4 * a ∧ b % 3 = 1 ∧ Reaches3m a b := by
    have hm : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h1 | h2
    · exact ⟨4 * a, by omega, le_rfl, by omega, h4a⟩
    · exact ⟨2 * a, by omega, by omega, by omega, h2a⟩
  rcases hex_b with ⟨b, hb4, hb_le, hb3, hrb⟩
  rcases piPred3m_lower_bound_seven_tenths_nat hback hb4 hb3 hrb with ⟨C, hC, h⟩
  have h4 : ∀ X : ℕ, 4 * a ≤ X → X ^ 7 ≤ C * (piBasin3m a X) ^ 10 := fun X hX => by
    simpa [piBasin3m, piPred] using h X (le_trans hb_le hX)
  simpa [show ((7 : ℝ) / (10 : ℕ)) = (7 / 10 : ℝ) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piBasin3m a) (by decide) hC h4

private theorem exists_odd_of_collatz3m_inv {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz3m^[k]) n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases he : n % 2 = 0
    · have hstep : (collatz3m^[1]) n = n / 2 := by simp [collatz3m, he]
      exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
    · exact ⟨n, hn, by omega, hP⟩

/-- **Master `3x - 1` Zero-One Power-Law Dichotomy (`γ = 7 / 10 = 0.700`)**: for ANY
`collatz3m`-invariant predicate `P`, if `P` holds for even ONE positive integer then
`|{n ∈ [1..X] : P n}| ≥ c · X^{7/10}` for all `X ≥ X₀`. -/
theorem orbit_invariant3m_zero_one_seven_tenths {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz3m^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  have hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n := fun n _ h => (hinv 1 n).mp (by simpa using h)
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz3m_inv hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  have hex_b : ∃ b : ℕ, 4 ≤ b ∧ b % 3 = 1 ∧ P b := by
    by_cases hu1 : u = 1
    · subst hu1
      have h4 : (collatz3m^[2]) 4 = 1 := rfl
      exact ⟨4, by decide, by decide, (hinv 2 4).mp (by rw [h4]; exact hPu)⟩
    · let b : ℕ := (3 * u - 1) / 2
      have hb_step : (collatz3m^[1]) u = b := by simp [collatz3m, hu_odd, b]
      exact ⟨b, by dsimp [b]; omega, by dsimp [b]; omega, hb_step ▸ (hinv 1 u).mpr hPu⟩
  rcases hex_b with ⟨b, hb4, hb3, hPb⟩
  rcases piPred3m_lower_bound_seven_tenths_nat hback hb4 hb3 hPb with ⟨C, hC, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by decide) hC h with ⟨c, hc, hlb⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card]
  simpa [show ((7 : ℝ) / (10 : ℕ)) = (7 / 10 : ℝ) by norm_num] using hlb X hX

private theorem reaches3m_iter_iff_of_cyc {target : ℕ}
    (hcyc : Reaches3m target (collatz3m target)) (k n : ℕ) :
    Reaches3m target ((collatz3m^[k]) n) ↔ Reaches3m target n := by
  have hstep_iff : ∀ m, Reaches3m target (collatz3m m) ↔ Reaches3m target m := by
    intro m; constructor
    · rintro ⟨j, hj⟩; exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hj; subst hj; exact hcyc
      | succ j => exact ⟨j, by simpa [Function.iterate_succ_apply] using hj⟩
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih (collatz3m n)).trans (hstep_iff n)

/-- **Negative-Collatz `3x - 1` Unknown-Attractor Zero-One Law (`γ = 7 / 10 = 0.700`)**:
if ANY positive integer escapes all three known cycle basins `{1}`, `{5, 7}`, `{17..136}`, then at
least `c · X^{7/10}` integers up to `X` escape all three! -/
theorem escapesKnown3mBasins_zero_one_seven_tenths
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ EscapesKnown3mBasins n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (((Finset.Icc 1 X).filter EscapesKnown3mBasins).card : ℝ) := by
  have h1 : Reaches3m 1 (collatz3m 1) := ⟨0, rfl⟩
  have h5 : Reaches3m 5 (collatz3m 5) := ⟨2, rfl⟩
  have h17 : Reaches3m 17 (collatz3m 17) := ⟨10, rfl⟩
  have hinv : ∀ k n, EscapesKnown3mBasins ((collatz3m^[k]) n) ↔ EscapesKnown3mBasins n := fun k n => by
    unfold EscapesKnown3mBasins
    rw [reaches3m_iter_iff_of_cyc h1 k n, reaches3m_iter_iff_of_cyc h5 k n, reaches3m_iter_iff_of_cyc h17 k n]
  exact orbit_invariant3m_zero_one_seven_tenths hinv hex

/-- **Negative-Collatz `3x - 1` Divergent-Orbit Zero-One Law (`γ = 7 / 10 = 0.700`)**. -/
theorem divergentOrbit3m_zero_one_seven_tenths
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit3m n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit3m).card : ℝ) := by
  have hinv : ∀ k n, DivergentOrbit3m ((collatz3m^[k]) n) ↔ DivergentOrbit3m n := by
    intro k n; constructor
    · intro h B; rcases h B with ⟨K, hK⟩; refine ⟨K + k, fun m hm => ?_⟩
      rw [show m = (m - k) + k by omega, Function.iterate_add_apply]; exact hK (m - k) (by omega)
    · intro h B; rcases h B with ⟨K, hK⟩; refine ⟨K, fun m hm => ?_⟩
      rw [← Function.iterate_add_apply]; exact hK (m + k) (by omega)
  exact orbit_invariant3m_zero_one_seven_tenths hinv hex

end UniversalThreeXMinusOne

/-!
## 4. Master Capstone (`0.860` Universal Dichotomies & Fractal Zero-One Laws)
-/

section MasterCapstone

open scoped Classical

/-- **Master Capstone (`0.860` Universal Dichotomies & Fractal Zero-One Power-Law Suite)**:
Unconditionally bundles:
1. Upgraded `3x + 1` universal `3 ∤ a` backward-tree growth and all four zero-one power-law
   dichotomies at **`γ = 43 / 50 = 0.860`** (`¬ ReachesOne`, `DivergentOrbit`,
   `ReachesNontrivialCycle`, `OscillatingUnboundedOrbit`),
2. First-ever supercritical `5x + 1` (`γ = 3 / 8`) pairwise-disjoint three-basin bounds
   (`{1}`, `{13}`, `{17}`), universal `5 ∤ a` backward-tree bounds, and zero-one laws,
3. First-ever supercritical `7x + 1` (`γ = 1 / 5`) quadratic-residue backward-tree bounds and
   universal zero-one laws, and
4. First-ever negative-Collatz `3x - 1` (`γ = 7 / 10`) universal `3 ∤ a` backward-tree bounds and
   unknown-attractor / divergent-orbit zero-one laws. -/
theorem universal_basin_eighty_six_hundredths_and_fractal_zero_one_dichotomies_master :
    (∀ a : ℕ, 1 ≤ a → a % 3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ)) ∧
    ((¬ CollatzConjecture) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ)) ∧
    (∀ n : ℕ,
      ¬ (ReachesA 5 1 n ∧ ReachesA 5 13 n) ∧
      ¬ (ReachesA 5 1 n ∧ ReachesA 5 17 n) ∧
      ¬ (ReachesA 5 13 n ∧ ReachesA 5 17 n)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 13 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 43 ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 17 X : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → a % 5 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 8 * a ≤ X → c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (piBasinA 5 a X : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit5 n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (3 / 8 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit5).card : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → (a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (piBasinA 7 a X : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit7 n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit7).card : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → a % 3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X → c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (piBasin3m a X : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ EscapesKnown3mBasins n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (((Finset.Icc 1 X).filter EscapesKnown3mBasins).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit3m n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (((Finset.Icc 1 X).filter DivergentOrbit3m).card : ℝ)) :=
  ⟨fun _ ha ha3 => backwardTree_card_lower_bound_0860_real ha ha3,
    not_reachesOne_zero_one_0860,
    divergentOrbit_zero_one_0860,
    reachesNontrivialCycle_zero_one_0860,
    oscillatingUnboundedOrbit_zero_one_0860,
    reaches5_disjoint_1_13_17,
    piBasin5_thirteen_three_eighths_real,
    piBasin5_seventeen_three_eighths_real,
    fun _ ha ha5 => backwardTree5_card_lower_bound_three_eighths ha ha5,
    divergentOrbit5_zero_one_three_eighths,
    fun _ ha ha7 => backwardTree7_card_lower_bound_one_fifth ha ha7,
    divergentOrbit7_zero_one_one_fifth,
    fun _ ha ha3 => backwardTree3m_card_lower_bound_seven_tenths ha ha3,
    escapesKnown3mBasins_zero_one_seven_tenths,
    divergentOrbit3m_zero_one_seven_tenths⟩

end MasterCapstone

end
