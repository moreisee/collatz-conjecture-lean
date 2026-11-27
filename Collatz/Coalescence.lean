module

public import Collatz.Core
public import Collatz.TaoNaturalDensityCore

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Finite-Set Simultaneous `2`-Adic Coalescence & Certified Lower-Density Trees

This module proves three unconditional results on equal-time coalescence of Collatz trajectories
using pure elementary `ℕ`/`ℤ` arithmetic (zero integration, strictly standard Lean foundations):

1. **Exact `2`-Adic Coalescence API & Total Stopping Time**:
   - `compIter_add_two_pow_mul` and `compOddCount_add_two_pow_mul`: exact mod `2^t` affine
     periodicity of compressed Collatz orbits.
   - `collatzIter_eq_of_comp_eq`, `reachesOne_iff_of_collatzIter_eq`, and
     `totalStoppingTime_eq_of_collatzIter_eq`: equal-time compressed coalescence implies identical
     standard Collatz tails, identical `ReachesOne`, and identical `totalStoppingTime`.
   - `lowerNatDensity_ge_of_mod_set`: exact lower natural density `|R| / M` for every periodic
     congruence-class family mod `M`.

2. **Constructive Pair Lemma & Universal Finite-Set Simultaneous Coalescence**:
   - `pair_affine_coalescence`: for every odd `B` and all `a, c₁, b, c₂ : ℕ`, the two affine
     orbits `3^a * B * k + c₁` and `3^b * B * k + c₂` coalesce simultaneously at the same
     compressed time `t` and odd count `o` on a `2`-adic arithmetic progression `2^t * k + r₀`.
   - `universal_finite_set_coalescence_odd`, `universal_finite_set_coalescence`,
     `universal_finite_set_collatz_coalescence`, and `arbitrary_consecutive_run_collatz_coalescence`:
     generalizing Halbeisen–Hungerbühler (1997) and Garner (1985) to **every** finite shift set
     `S : Finset ℕ` (and in particular every consecutive run `{0, ..., L - 1}`), yielding a
     positive-density congruence class where all `{n + d : d ∈ S}` coalesce at a common Collatz
     step `T` and share identical `ReachesOne` and `totalStoppingTime`.

3. **Pure-Kernel Pruned-Tree Lower-Density Certificate (`≥ 385 / 1000 > 3.08×` Classical `1/8`)**:
   - `CoalTree` (reusable binary-tree certificate API) and `coalCount` (zero-literal pure-`Nat`
     pruned recursive counter), verified by pure kernel `rfl` at depth `16` (`K = 3`) to certify
     `25239 / 65536 > 385 / 1000`, proving unconditionally
     `lowerNatDensity {n | ∃ t, collatzIter t n = collatzIter t (n + 1)} ≥ 385 / 1000` (and the
     same lower bound for equal `totalStoppingTime` and `ReachesOne` equivalence of `(n, n + 1)`).

4. **Pure-Kernel Certified Simultaneous Consecutive Runs (`L = 5, 23, 25, 30`)**:
   - Explicit `rfl`-verified infinite congruence-class families for consecutive runs of length
     `5` (`t = 8, r = 98`), `23` (`t = 20, r = 614402`), `25` (`t = 22, r = 819202`), and
     `30` (`t = 36, r = 38487109633`).
-/

@[expose] public section

/-!
## 1. Exact `2`-Adic Affine Coalescence API, Total Stopping Time, & Periodic Density
-/

section CoalescenceAPI

open scoped Classical

/-- Exact `2`-adic affine formula for `compIter t` on `2^t * k + r`. -/
theorem compIter_add_two_pow_mul (t r k : ℕ) :
    compIter t (2 ^ t * k + r) = 3 ^ compOddCount t r * k + compIter t r := by
  rw [add_comm (2 ^ t * k) r]
  change (compStep^[t]) (r + 2 ^ t * k) = 3 ^ compOddCount t r * k + (compStep^[t]) r
  rw [compIter_add_pow_two, add_comm]

/-- Exact `2`-adic periodicity of `compOddCount t` on `2^t * k + r`. -/
theorem compOddCount_add_two_pow_mul (t r k : ℕ) :
    compOddCount t (2 ^ t * k + r) = compOddCount t r := by
  rw [add_comm (2 ^ t * k) r]
  exact compOddCount_add_pow_two t r k

/-- Additivity of `compOddCount` along consecutive trajectory segments:
first `k` steps from `n`, then `j` steps from `compIter k n`. -/
theorem compOddCount_add_right (k j n : ℕ) :
    compOddCount (k + j) n = compOddCount k n + compOddCount j (compIter k n) := by
  induction k generalizing n with
  | zero => simp [compOddCount]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [compOddCount, compIter_succ]
    rw [ih (compStep n)]
    split <;> omega

/-- Equal compressed odd-count and value at step `t` implies equal standard Collatz iterate
at step `t + compOddCount t n₁`. -/
theorem collatzIter_eq_of_comp_eq {t n₁ n₂ : ℕ}
    (ho : compOddCount t n₁ = compOddCount t n₂)
    (hv : compIter t n₁ = compIter t n₂) :
    collatzIter (t + compOddCount t n₁) n₁ = collatzIter (t + compOddCount t n₁) n₂ := by
  rw [collatzIter_compIter, hv, ho, ← collatzIter_compIter]

/-- Once two Collatz orbits meet at step `T`, their entire tails agree identically. -/
theorem collatzIter_tail_eq_of_eq {T n₁ n₂ : ℕ}
    (h : collatzIter T n₁ = collatzIter T n₂) (m : ℕ) :
    collatzIter (m + T) n₁ = collatzIter (m + T) n₂ := by
  rw [collatzIter_add, collatzIter_add, h]

/-- Equal-time Collatz coalescence implies identical `ReachesOne` fate. -/
theorem reachesOne_iff_of_collatzIter_eq {T n₁ n₂ : ℕ}
    (h : collatzIter T n₁ = collatzIter T n₂) :
    ReachesOne n₁ ↔ ReachesOne n₂ := by
  rw [← reachesOne_collatzIter_iff T n₁, h, reachesOne_collatzIter_iff T n₂]

/-- Each standard Collatz step decreases values by at most a factor of `2`:
`n ≤ 2^j * collatzIter j n`. -/
theorem le_two_pow_mul_collatzIter (j n : ℕ) :
    n ≤ 2 ^ j * collatzIter j n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [collatzIter_succ, pow_succ, mul_assoc]
    have hstep : n ≤ 2 * collatzStep n := by
      by_cases he : n % 2 = 0
      · rw [collatzStep_even he]; omega
      · have ho : n % 2 = 1 := by omega
        rw [collatzStep_odd ho]; omega
    have hih := ih (collatzStep n)
    calc
      n ≤ 2 * collatzStep n := hstep
      _ ≤ 2 * (2 ^ j * collatzIter j (collatzStep n)) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ j * (2 * collatzIter j (collatzStep n)) := by ring

/-- If `2^T ≤ n`, then every Collatz iterate before time `T` is at least `2` (in particular `≠ 1`). -/
theorem collatzIter_ge_two_of_two_pow_le {n T j : ℕ} (hn : 2 ^ T ≤ n) (hj : j < T) :
    2 ≤ collatzIter j n := by
  have h1 := le_two_pow_mul_collatzIter j n
  have hpow : 2 ^ j * 2 ≤ 2 ^ T := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) hj
  have h2 : 2 ^ j * 2 ≤ 2 ^ j * collatzIter j n := le_trans (le_trans hpow hn) h1
  exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos j)

/-- Standard Collatz total stopping time: least `k` with `collatzIter k n = 1`
(or `0` if `¬ ReachesOne n`). -/
noncomputable def totalStoppingTime (n : ℕ) : ℕ :=
  if h : ReachesOne n then Nat.find h else 0

/-- Equal-time Collatz coalescence at step `T` for `n₁, n₂ ≥ 2^T` implies identical
`totalStoppingTime` (unconditionally, whether or not the orbits reach `1`). -/
theorem totalStoppingTime_eq_of_collatzIter_eq {T n₁ n₂ : ℕ}
    (h1 : 2 ^ T ≤ n₁) (h2 : 2 ^ T ≤ n₂) (heq : collatzIter T n₁ = collatzIter T n₂) :
    totalStoppingTime n₁ = totalStoppingTime n₂ := by
  have hiff : ReachesOne n₁ ↔ ReachesOne n₂ := reachesOne_iff_of_collatzIter_eq heq
  by_cases hr1 : ReachesOne n₁
  · have hr2 : ReachesOne n₂ := hiff.mp hr1
    unfold totalStoppingTime
    rw [dite_eq_left hr1, dite_eq_left hr2]
    have hpred : ∀ k : ℕ, collatzIter k n₁ = 1 ↔ collatzIter k n₂ = 1 := by
      intro k
      by_cases hlt : k < T
      · have hg1 := collatzIter_ge_two_of_two_pow_le h1 hlt
        have hg2 := collatzIter_ge_two_of_two_pow_le h2 hlt
        constructor <;> (intro hk; omega)
      · have hge : T ≤ k := by omega
        have htail : collatzIter k n₁ = collatzIter k n₂ := by
          have := collatzIter_tail_eq_of_eq heq (k - T)
          rwa [Nat.sub_add_cancel hge] at this
        rw [htail]
    exact le_antisymm
      (Nat.find_min' hr1 ((hpred _).mpr (Nat.find_spec hr2)))
      (Nat.find_min' hr2 ((hpred _).mp (Nat.find_spec hr1)))
  · have hr2 : ¬ ReachesOne n₂ := fun h => hr1 (hiff.mpr h)
    unfold totalStoppingTime
    rw [dite_eq_right hr1, dite_eq_right hr2]

/-- Monotonicity of `lowerNatDensity` under pointwise implication. -/
theorem lowerNatDensity_mono_imp {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) :
    lowerNatDensity P ≤ lowerNatDensity Q := by
  refine Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩)
    (natRatio_isBoundedUnder_ge P) (natRatio_isCoboundedUnder_ge Q)
  unfold natRatio
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact Nat.cast_le.mpr (Finset.card_le_card fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h n (Finset.mem_filter.mp hn).2⟩)

/-- **Periodic Congruence Lower Natural Density**: if `M ≥ 1`, `R ⊆ Finset.range M`, and every
`M * k + r` (`k ≥ k₀, r ∈ R`) satisfies `P`, then `lowerNatDensity P ≥ |R| / M`. -/
theorem lowerNatDensity_ge_of_mod_set {M : ℕ} (hM : 1 ≤ M) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < M) (k₀ : ℕ) {P : ℕ → Prop}
    (hP : ∀ k : ℕ, k₀ ≤ k → ∀ r ∈ R, P (M * k + r)) :
    (R.card : ℝ) / (M : ℝ) ≤ lowerNatDensity P := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  unfold lowerNatDensity
  have hlim : Filter.Tendsto
      (fun N : ℕ => (R.card : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ) * (R.card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((R.card : ℝ) / (M : ℝ))) := by
    have hzero : Filter.Tendsto
        (fun N : ℕ => ((k₀ + 2 : ℕ) : ℝ) * (R.card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hzero
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (R.card : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ) * (R.card : ℝ) / (N : ℝ) ≤ natRatio P N := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (M * (k₀ + 2)), fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNbig : M * (k₀ + 2) ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    set q : ℕ := N / M
    have hq_ge : k₀ + 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hNbig)
    let f : ℕ × ℕ → ℕ := fun p => M * p.1 + p.2
    let dom : Finset (ℕ × ℕ) := Finset.Ico (k₀ + 1) q ×ˢ R
    have hmaps : ∀ p ∈ dom, f p ∈ (Finset.Icc 1 N).filter P := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_Ico.mp hp1 with ⟨hlo, hhi⟩
      have hrM : p.2 < M := hR p.2 hp2
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hP p.1 (by omega) p.2 hp2⟩
      · have h1 : M * 1 ≤ M * p.1 := Nat.mul_le_mul_left M (by omega)
        dsimp only [f]; omega
      · have hmul : M * (p.1 + 1) ≤ M * q := Nat.mul_le_mul_left M (by omega)
        have hqM : M * q ≤ N := Nat.mul_div_le N M
        dsimp only [f]
        have : M * p.1 + p.2 < M * (p.1 + 1) := by rw [mul_add, mul_one]; omega
        omega
    have hinj : Set.InjOn f dom := by
      intro p hp q' hq' heq
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      rcases Finset.mem_product.mp hq' with ⟨_, hq2⟩
      have hpr : p.2 < M := hR p.2 hp2
      have hqr : q'.2 < M := hR q'.2 hq2
      dsimp only [f] at heq
      have hmod : p.2 = q'.2 := by
        have h1 := congrArg (· % M) heq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hpr, Nat.mod_eq_of_lt hqr] at h1
        exact h1
      have hdiv : p.1 = q'.1 := by
        have h1 : M * p.1 = M * q'.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
      exact Prod.ext hdiv hmod
    have hcard_ge : (q - (k₀ + 1)) * R.card ≤ ((Finset.Icc 1 N).filter P).card := by
      have h1 : dom.card ≤ ((Finset.Icc 1 N).filter P).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
      simpa [dom, Finset.card_product, Nat.card_Ico] using h1
    have hq_real : (N : ℝ) / (M : ℝ) - 1 < (q : ℝ) := by
      have hlt : N < M * (q + 1) := by
        have := Nat.lt_mul_div_succ N (by omega : 0 < M)
        simpa [q] using this
      have hltR : (N : ℝ) < (M : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hlt
      have h1 : (N : ℝ) / (M : ℝ) < (q : ℝ) + 1 := (div_lt_iff₀' hMpos).mpr hltR
      linarith
    have hcardR : (((q - (k₀ + 1) : ℕ) : ℝ) * (R.card : ℝ)) ≤
        (((Finset.Icc 1 N).filter P).card : ℝ) := by
      exact_mod_cast hcard_ge
    have hsubR : ((q - (k₀ + 1) : ℕ) : ℝ) = (q : ℝ) - ((k₀ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hdiff_ge : (N : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ) ≤ ((q - (k₀ + 1) : ℕ) : ℝ) := by
      rw [hsubR]
      have hcast : ((k₀ + 2 : ℕ) : ℝ) = ((k₀ + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith
    have hnum_ge : ((N : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ)) * (R.card : ℝ) ≤
        (((Finset.Icc 1 N).filter P).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hdiff_ge (Nat.cast_nonneg _)) hcardR
    unfold natRatio
    have hdiv := div_le_div_of_nonneg_right hnum_ge (le_of_lt hNpos)
    have hrew : ((N : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ)) * (R.card : ℝ) / (N : ℝ) =
        (R.card : ℝ) / (M : ℝ) - ((k₀ + 2 : ℕ) : ℝ) * (R.card : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hMpos, ne_of_gt hNpos]
    linarith
  have hle_liminf := Filter.liminf_le_liminf hev
    (hlim.isBoundedUnder_ge) (natRatio_isCoboundedUnder_ge P)
  rwa [hlim.liminf_eq] at hle_liminf

/-- Single-congruence-class lower natural density `≥ 1 / M`. -/
theorem lowerNatDensity_ge_of_ap {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) (k₀ : ℕ)
    {P : ℕ → Prop} (hP : ∀ k : ℕ, k₀ ≤ k → P (M * k + r)) :
    1 / (M : ℝ) ≤ lowerNatDensity P := by
  have h := lowerNatDensity_ge_of_mod_set hM {r} (fun x hx => by simpa [Finset.mem_singleton.mp hx] using hr)
    k₀ (fun k hk x hx => by rw [Finset.mem_singleton.mp hx]; exact hP k hk)
  simpa using h

end CoalescenceAPI

/-!
## 2. Constructive Pair Lemma & Universal Finite-Set Simultaneous Coalescence

Generalizing Halbeisen–Hungerbühler (1997) and Garner (1985) from pairs to **every** finite shift
set `S : Finset ℕ` (and odd-step progressions `B * k + r + d`), using a constructive 2-phase
strong induction on affine `2`-adic states `(3^a * B * k + c₁, 3^b * B * k + c₂)`.
-/

section UniversalCoalescence

open scoped Classical

/-- One-step `2`-adic specialization of an affine state `(a, c)` representing `k ↦ 3^a * B * k + c`
under `k = 2 * k' + ε` (`ε ∈ {0, 1}`). -/
def affStep (B ε a c : ℕ) : ℕ × ℕ :=
  let v := 3 ^ a * B * ε + c
  if v % 2 = 0 then (a, v / 2) else (a + 1, (3 * v + 1) / 2)

private theorem pow_three_odd (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ]; omega

private theorem compStep_affStep (B ε a c k : ℕ) :
    compStep (3 ^ a * B * (2 * k + ε) + c) =
      3 ^ (affStep B ε a c).1 * B * k + (affStep B ε a c).2 ∧
    a + (if (3 ^ a * B * (2 * k + ε) + c) % 2 = 0 then 0 else 1) = (affStep B ε a c).1 := by
  set v : ℕ := 3 ^ a * B * ε + c
  have hrew : 3 ^ a * B * (2 * k + ε) + c = 2 * (3 ^ a * B * k) + v := by
    dsimp only [v]; ring
  have hmod : (3 ^ a * B * (2 * k + ε) + c) % 2 = v % 2 := by
    rw [hrew]; omega
  unfold affStep
  dsimp only
  change compStep (3 ^ a * B * (2 * k + ε) + c) =
      3 ^ (if v % 2 = 0 then (a, v / 2) else (a + 1, (3 * v + 1) / 2)).1 * B * k +
        (if v % 2 = 0 then (a, v / 2) else (a + 1, (3 * v + 1) / 2)).2 ∧
    a + (if (3 ^ a * B * (2 * k + ε) + c) % 2 = 0 then 0 else 1) =
      (if v % 2 = 0 then (a, v / 2) else (a + 1, (3 * v + 1) / 2)).1
  by_cases hv : v % 2 = 0
  · have hm : (3 ^ a * B * (2 * k + ε) + c) % 2 = 0 := by rw [hmod, hv]
    simp only [hv, hm, ↓reduceIte, add_zero]
    rw [compStep_even hm, hrew]
    exact ⟨by omega, trivial⟩
  · have hm : (3 ^ a * B * (2 * k + ε) + c) % 2 = 1 := by rw [hmod]; omega
    have hmne : ¬ (3 ^ a * B * (2 * k + ε) + c) % 2 = 0 := by omega
    simp only [hv, hmne, ↓reduceIte]
    rw [compStep_odd hm, hrew, pow_succ]
    refine ⟨?_, trivial⟩
    have hmul : 3 * (2 * (3 ^ a * B * k) + v) + 1 =
        2 * (3 ^ a * 3 * B * k) + (3 * v + 1) := by ring
    rw [hmul]
    omega

/-- Two affine orbits `3^a * B * k + c₁` and `3^b * B * k + c₂` coalesce simultaneously at the
same compressed time `t` and odd-count offset `o` on a `2`-adic congruence class `2^t * k + r₀`. -/
def PairCoalesces (B a c₁ b c₂ : ℕ) : Prop :=
  ∃ (t r₀ o c : ℕ), r₀ < 2 ^ t ∧
    ∀ k : ℕ,
      compIter t (3 ^ a * B * (2 ^ t * k + r₀) + c₁) = 3 ^ o * B * k + c ∧
      compIter t (3 ^ b * B * (2 ^ t * k + r₀) + c₂) = 3 ^ o * B * k + c ∧
      a + compOddCount t (3 ^ a * B * (2 ^ t * k + r₀) + c₁) = o ∧
      b + compOddCount t (3 ^ b * B * (2 ^ t * k + r₀) + c₂) = o

theorem pairCoalesces_refl (B a c : ℕ) : PairCoalesces B a c a c :=
  ⟨0, 0, a, c, by norm_num, fun k => by simp [compOddCount]⟩

theorem pairCoalesces_symm {B a c₁ b c₂ : ℕ} (h : PairCoalesces B a c₁ b c₂) :
    PairCoalesces B b c₂ a c₁ := by
  rcases h with ⟨t, r₀, o, c, hr, hk⟩
  exact ⟨t, r₀, o, c, hr, fun k =>
    ⟨(hk k).2.1, (hk k).1, (hk k).2.2.2, (hk k).2.2.1⟩⟩

/-- Prepending a single `2`-adic bit specialization `k = 2 * k' + ε` (`ε < 2`) preserves
`PairCoalesces`. -/
theorem pairCoalesces_of_step {B ε a c₁ b c₂ : ℕ} (hε : ε < 2)
    (h : PairCoalesces B (affStep B ε a c₁).1 (affStep B ε a c₁).2
      (affStep B ε b c₂).1 (affStep B ε b c₂).2) :
    PairCoalesces B a c₁ b c₂ := by
  rcases h with ⟨t, r₀, o, c, hr, hk⟩
  refine ⟨t + 1, 2 * r₀ + ε, o, c, ?_, fun k => ?_⟩
  · rw [pow_succ]; omega
  · set m : ℕ := 2 ^ t * k + r₀
    have hm : 2 ^ (t + 1) * k + (2 * r₀ + ε) = 2 * m + ε := by
      dsimp only [m]; rw [pow_succ]; ring
    rw [hm]
    have hs1 := compStep_affStep B ε a c₁ m
    have hs2 := compStep_affStep B ε b c₂ m
    have hkk := hk k
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [compIter_succ, hs1.1]; exact hkk.1
    · rw [compIter_succ, hs2.1]; exact hkk.2.1
    · simp only [compOddCount]
      rw [hs1.1, ← add_assoc, hs1.2]
      exact hkk.2.2.1
    · simp only [compOddCount]
      rw [hs2.1, ← add_assoc, hs2.2]
      exact hkk.2.2.2

/-- Exact `2`-adic parity of `3^a * B * ε + c` when `B` is odd. -/
private theorem aff_parity {B : ℕ} (hB : B % 2 = 1) (ε a c : ℕ) :
    (3 ^ a * B * ε + c) % 2 = (ε + c) % 2 := by
  have h3 : 3 ^ a % 2 = 1 := pow_three_odd a
  have hmul : (3 ^ a * B) % 2 = 1 := by
    rw [Nat.mul_mod, h3, hB]
  rw [Nat.add_mod, Nat.mul_mod, hmul]
  omega

/-- Unified `d = 1` halving-and-equalization lemma: given odd `B` and `(a, c₁, a + 1, c₂)` with
`D = (c₂ : ℤ) - 3 * (c₁ : ℤ) ≠ 0`, specializing `s` even-even halving steps followed by one
odd-even equalization step reduces `PairCoalesces B a c₁ (a + 1) c₂` to an equal-exponent pair
`(a', x', a', y')` whose difference satisfies `2 * (y' - x') = u - 1` for an odd integer `u`
with `D = (2 ^ s : ℤ) * u`. -/
private theorem exists_halve_d1 {B : ℕ} (hB : B % 2 = 1) (a c₁ c₂ : ℕ)
    (hD : (c₂ : ℤ) - 3 * (c₁ : ℤ) ≠ 0) :
    ∃ (a' x' y' s : ℕ) (u : ℤ),
      u % 2 ≠ 0 ∧
      (c₂ : ℤ) - 3 * (c₁ : ℤ) = (2 ^ s : ℤ) * u ∧
      2 * ((y' : ℤ) - (x' : ℤ)) = u - 1 ∧
      (PairCoalesces B a' x' a' y' → PairCoalesces B a c₁ (a + 1) c₂) := by
  suffices hmain : ∀ (n a c₁ c₂ : ℕ),
      (c₂ : ℤ) - 3 * (c₁ : ℤ) ≠ 0 →
      ((c₂ : ℤ) - 3 * (c₁ : ℤ)).natAbs = n →
      ∃ (a' x' y' s : ℕ) (u : ℤ),
        u % 2 ≠ 0 ∧
        (c₂ : ℤ) - 3 * (c₁ : ℤ) = (2 ^ s : ℤ) * u ∧
        2 * ((y' : ℤ) - (x' : ℤ)) = u - 1 ∧
        (PairCoalesces B a' x' a' y' → PairCoalesces B a c₁ (a + 1) c₂) by
    exact hmain _ a c₁ c₂ hD rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a c₁ c₂ hD hn
    set D : ℤ := (c₂ : ℤ) - 3 * (c₁ : ℤ)
    by_cases hDeven : D % 2 = 0
    · set ε : ℕ := c₁ % 2
      have hε : ε < 2 := Nat.mod_lt c₁ (by omega)
      have hc12 : c₁ % 2 = c₂ % 2 := by dsimp only [D] at hDeven; omega
      have hv1 : (3 ^ a * B * ε + c₁) % 2 = 0 := by
        rw [aff_parity hB]; dsimp only [ε]; omega
      have hv2 : (3 ^ (a + 1) * B * ε + c₂) % 2 = 0 := by
        rw [aff_parity hB]; dsimp only [ε]; omega
      have hst1 : affStep B ε a c₁ = (a, (3 ^ a * B * ε + c₁) / 2) := by
        unfold affStep; simp only [hv1, ↓reduceIte]
      have hst2 : affStep B ε (a + 1) c₂ = (a + 1, (3 ^ (a + 1) * B * ε + c₂) / 2) := by
        unfold affStep; simp only [hv2, ↓reduceIte]
      set c₁' : ℕ := (3 ^ a * B * ε + c₁) / 2
      set c₂' : ℕ := (3 ^ (a + 1) * B * ε + c₂) / 2
      have h2D' : 2 * ((c₂' : ℤ) - 3 * (c₁' : ℤ)) = D := by
        have h1 : 2 * c₁' = 3 ^ a * B * ε + c₁ := by dsimp only [c₁']; omega
        have h2 : 2 * c₂' = 3 ^ (a + 1) * B * ε + c₂ := by dsimp only [c₂']; omega
        have h1Z : 2 * (c₁' : ℤ) = (3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (c₁ : ℤ) := by exact_mod_cast h1
        have h2Z : 2 * (c₂' : ℤ) = (3 ^ (a + 1) : ℤ) * (B : ℤ) * (ε : ℤ) + (c₂ : ℤ) := by exact_mod_cast h2
        dsimp only [D]
        rw [pow_succ] at h2Z
        linear_combination h2Z - 3 * h1Z
      have hD'_ne : (c₂' : ℤ) - 3 * (c₁' : ℤ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2D'; exact hD h2D'.symm
      have hlt : ((c₂' : ℤ) - 3 * (c₁' : ℤ)).natAbs < n := by
        have h1 : 2 * ((c₂' : ℤ) - 3 * (c₁' : ℤ)).natAbs = D.natAbs := by
          have := congrArg Int.natAbs h2D'
          simpa [Int.natAbs_mul] using this
        have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
        rw [← hn]; omega
      obtain ⟨a', x', y', s, u, hu_odd, hD'_eq, hdiff, hred⟩ := ih _ hlt a c₁' c₂' hD'_ne rfl
      refine ⟨a', x', y', s + 1, u, hu_odd, ?_, hdiff, fun hcoal => ?_⟩
      · calc
          D = 2 * ((c₂' : ℤ) - 3 * (c₁' : ℤ)) := h2D'.symm
          _ = 2 * ((2 ^ s : ℤ) * u) := by rw [hD'_eq]
          _ = (2 ^ (s + 1) : ℤ) * u := by rw [pow_succ]; ring
      · refine pairCoalesces_of_step hε ?_
        rw [hst1, hst2]
        exact hred hcoal
    · set ε : ℕ := 1 - c₁ % 2
      have hε : ε < 2 := by dsimp only [ε]; omega
      have hc12 : c₁ % 2 ≠ c₂ % 2 := by dsimp only [D] at hDeven; omega
      have hv1 : (3 ^ a * B * ε + c₁) % 2 = 1 := by
        rw [aff_parity hB]; dsimp only [ε]; omega
      have hv1ne : ¬ (3 ^ a * B * ε + c₁) % 2 = 0 := by omega
      have hv2 : (3 ^ (a + 1) * B * ε + c₂) % 2 = 0 := by
        rw [aff_parity hB]; dsimp only [ε]; omega
      have hst1 : affStep B ε a c₁ = (a + 1, (3 * (3 ^ a * B * ε + c₁) + 1) / 2) := by
        unfold affStep; simp only [hv1ne, ↓reduceIte]
      have hst2 : affStep B ε (a + 1) c₂ = (a + 1, (3 ^ (a + 1) * B * ε + c₂) / 2) := by
        unfold affStep; simp only [hv2, ↓reduceIte]
      set x' : ℕ := (3 * (3 ^ a * B * ε + c₁) + 1) / 2
      set y' : ℕ := (3 ^ (a + 1) * B * ε + c₂) / 2
      have h2diff : 2 * ((y' : ℤ) - (x' : ℤ)) = D - 1 := by
        have h1 : 2 * x' = 3 * (3 ^ a * B * ε + c₁) + 1 := by dsimp only [x']; omega
        have h2 : 2 * y' = 3 ^ (a + 1) * B * ε + c₂ := by dsimp only [y']; omega
        have h1Z : 2 * (x' : ℤ) = 3 * ((3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (c₁ : ℤ)) + 1 := by
          exact_mod_cast h1
        have h2Z : 2 * (y' : ℤ) = (3 ^ (a + 1) : ℤ) * (B : ℤ) * (ε : ℤ) + (c₂ : ℤ) := by
          exact_mod_cast h2
        dsimp only [D]
        rw [pow_succ] at h2Z
        linear_combination h2Z - h1Z
      refine ⟨a + 1, x', y', 0, D, hDeven, by simp, h2diff, fun hcoal => ?_⟩
      refine pairCoalesces_of_step hε ?_
      rw [hst1, hst2]
      exact hcoal

/-- **Phase 2 (`a = b`)**: equal-exponent affine orbits `(3^a * B * k + c₁, 3^a * B * k + c₂)`
always coalesce, by strong induction on `|c₂ - c₁|` via the `4m`, `4m+2`, `4m+1`, `4m+3` descent. -/
private theorem pairCoalesces_phase2 {B : ℕ} (hB : B % 2 = 1) (a c₁ c₂ : ℕ) :
    PairCoalesces B a c₁ a c₂ := by
  suffices hmain : ∀ (Δ a c₁ c₂ : ℕ),
      ((c₂ : ℤ) - (c₁ : ℤ)).natAbs = Δ → PairCoalesces B a c₁ a c₂ by
    exact hmain _ a c₁ c₂ rfl
  intro Δ
  induction Δ using Nat.strongRecOn with
  | ind Δ ih =>
    intro a c₁ c₂ hΔ
    by_cases heq : c₁ = c₂
    · subst heq; exact pairCoalesces_refl B a c₁
    · suffices hlt_case : ∀ x y : ℕ, x < y → y - x = Δ → PairCoalesces B a x a y by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hlt_case c₁ c₂ hlt (by omega)
        · exact pairCoalesces_symm (hlt_case c₂ c₁ hgt (by omega))
      intro x y hxy hΔeq
      by_cases hΔeven : Δ % 2 = 0
      · set ε : ℕ := x % 2
        have hε : ε < 2 := Nat.mod_lt x (by omega)
        have hv1 : (3 ^ a * B * ε + x) % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
        have hv2 : (3 ^ a * B * ε + y) % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
        have hst1 : affStep B ε a x = (a, (3 ^ a * B * ε + x) / 2) := by
          unfold affStep; simp only [hv1, ↓reduceIte]
        have hst2 : affStep B ε a y = (a, (3 ^ a * B * ε + y) / 2) := by
          unfold affStep; simp only [hv2, ↓reduceIte]
        refine pairCoalesces_of_step hε ?_
        rw [hst1, hst2]
        set x' : ℕ := (3 ^ a * B * ε + x) / 2
        set y' : ℕ := (3 ^ a * B * ε + y) / 2
        have h2diff : 2 * ((y' : ℤ) - (x' : ℤ)) = (y : ℤ) - (x : ℤ) := by
          have h1 : 2 * x' = 3 ^ a * B * ε + x := by dsimp only [x']; omega
          have h2 : 2 * y' = 3 ^ a * B * ε + y := by dsimp only [y']; omega
          omega
        have hlt : ((y' : ℤ) - (x' : ℤ)).natAbs < Δ := by omega
        exact ih _ hlt a x' y' rfl
      · by_cases hmod4 : Δ % 4 = 1
        · set m : ℕ := Δ / 4
          have hΔ4 : Δ = 4 * m + 1 := by omega
          set ε : ℕ := x % 2
          have hε : ε < 2 := Nat.mod_lt x (by omega)
          have hv1 : (3 ^ a * B * ε + x) % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
          have hv2 : (3 ^ a * B * ε + y) % 2 = 1 := by rw [aff_parity hB]; dsimp only [ε]; omega
          have hv2ne : ¬ (3 ^ a * B * ε + y) % 2 = 0 := by omega
          have hst1 : affStep B ε a x = (a, (3 ^ a * B * ε + x) / 2) := by
            unfold affStep; simp only [hv1, ↓reduceIte]
          have hst2 : affStep B ε a y = (a + 1, (3 * (3 ^ a * B * ε + y) + 1) / 2) := by
            unfold affStep; simp only [hv2ne, ↓reduceIte]
          set x₁ : ℕ := (3 ^ a * B * ε + x) / 2
          set y₁ : ℕ := (3 * (3 ^ a * B * ε + y) + 1) / 2
          have hD1 : (y₁ : ℤ) - 3 * (x₁ : ℤ) = 2 * (3 * (m : ℤ) + 1) := by
            have h1 : 2 * x₁ = 3 ^ a * B * ε + x := by dsimp only [x₁]; omega
            have h2 : 2 * y₁ = 3 * (3 ^ a * B * ε + y) + 1 := by dsimp only [y₁]; omega
            have h1Z : 2 * (x₁ : ℤ) = (3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (x : ℤ) := by exact_mod_cast h1
            have h2Z : 2 * (y₁ : ℤ) = 3 * ((3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (y : ℤ)) + 1 := by exact_mod_cast h2
            have hxyZ : (y : ℤ) - (x : ℤ) = 4 * (m : ℤ) + 1 := by omega
            have h2eq : 2 * ((y₁ : ℤ) - 3 * (x₁ : ℤ)) = 2 * (2 * (3 * (m : ℤ) + 1)) := by
              linear_combination h2Z - 3 * h1Z + 3 * hxyZ
            linarith
          have hD1_ne : (y₁ : ℤ) - 3 * (x₁ : ℤ) ≠ 0 := by rw [hD1]; omega
          obtain ⟨a', x', y', s, u, hu_odd, hD1_eq, hdiff, hred⟩ := exists_halve_d1 hB a x₁ y₁ hD1_ne
          have hs1 : 1 ≤ s := by
            by_contra hs0
            have hs_eq : s = 0 := by omega
            rw [hs_eq, pow_zero, one_mul, hD1] at hD1_eq
            omega
          have hu_bounds : 1 ≤ u ∧ u ≤ 3 * (m : ℤ) + 1 := by
            rw [hD1] at hD1_eq
            have hpow : (2 ^ s : ℤ) = 2 * (2 ^ (s - 1) : ℤ) := by
              conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
              ring
            rw [hpow, mul_assoc] at hD1_eq
            have hdiv2 : 3 * (m : ℤ) + 1 = (2 ^ (s - 1) : ℤ) * u := by linarith
            have hp_ge1 : (1 : ℤ) ≤ (2 ^ (s - 1) : ℤ) := by
              have : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
              exact_mod_cast this
            have hu_pos : 0 < u := by nlinarith
            exact ⟨by omega, by nlinarith⟩
          have hlt : ((y' : ℤ) - (x' : ℤ)).natAbs < Δ := by omega
          refine pairCoalesces_of_step hε ?_
          rw [hst1, hst2]
          exact hred (ih _ hlt a' x' y' rfl)
        · set m : ℕ := Δ / 4
          have hΔ4 : Δ = 4 * m + 3 := by omega
          set ε : ℕ := 1 - x % 2
          have hε : ε < 2 := by dsimp only [ε]; omega
          have hv1 : (3 ^ a * B * ε + x) % 2 = 1 := by rw [aff_parity hB]; dsimp only [ε]; omega
          have hv1ne : ¬ (3 ^ a * B * ε + x) % 2 = 0 := by omega
          have hv2 : (3 ^ a * B * ε + y) % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
          have hst1 : affStep B ε a x = (a + 1, (3 * (3 ^ a * B * ε + x) + 1) / 2) := by
            unfold affStep; simp only [hv1ne, ↓reduceIte]
          have hst2 : affStep B ε a y = (a, (3 ^ a * B * ε + y) / 2) := by
            unfold affStep; simp only [hv2, ↓reduceIte]
          set x₁ : ℕ := (3 * (3 ^ a * B * ε + x) + 1) / 2
          set y₁ : ℕ := (3 ^ a * B * ε + y) / 2
          have hD1 : (x₁ : ℤ) - 3 * (y₁ : ℤ) = -(2 * (3 * (m : ℤ) + 2)) := by
            have h1 : 2 * x₁ = 3 * (3 ^ a * B * ε + x) + 1 := by dsimp only [x₁]; omega
            have h2 : 2 * y₁ = 3 ^ a * B * ε + y := by dsimp only [y₁]; omega
            have h1Z : 2 * (x₁ : ℤ) = 3 * ((3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (x : ℤ)) + 1 := by exact_mod_cast h1
            have h2Z : 2 * (y₁ : ℤ) = (3 ^ a : ℤ) * (B : ℤ) * (ε : ℤ) + (y : ℤ) := by exact_mod_cast h2
            have hxyZ : (y : ℤ) - (x : ℤ) = 4 * (m : ℤ) + 3 := by omega
            have h2eq : 2 * ((x₁ : ℤ) - 3 * (y₁ : ℤ)) = 2 * (-(2 * (3 * (m : ℤ) + 2))) := by
              linear_combination h1Z - 3 * h2Z - 3 * hxyZ
            linarith
          have hD1_ne : (x₁ : ℤ) - 3 * (y₁ : ℤ) ≠ 0 := by rw [hD1]; omega
          obtain ⟨a', y', x', s, u, hu_odd, hD1_eq, hdiff, hred⟩ := exists_halve_d1 hB a y₁ x₁ hD1_ne
          have hs1 : 1 ≤ s := by
            by_contra hs0
            have hs_eq : s = 0 := by omega
            rw [hs_eq, pow_zero, one_mul, hD1] at hD1_eq
            omega
          have hu_bounds : -(3 * (m : ℤ) + 2) ≤ u ∧ u ≤ -1 := by
            rw [hD1] at hD1_eq
            have hpow : (2 ^ s : ℤ) = 2 * (2 ^ (s - 1) : ℤ) := by
              conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
              ring
            rw [hpow, mul_assoc] at hD1_eq
            have hdiv2 : 3 * (m : ℤ) + 2 = (2 ^ (s - 1) : ℤ) * (-u) := by linarith
            have hp_ge1 : (1 : ℤ) ≤ (2 ^ (s - 1) : ℤ) := by
              have : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
              exact_mod_cast this
            have hu_neg : 0 < -u := by nlinarith
            exact ⟨by nlinarith, by omega⟩
          have hlt : ((x' : ℤ) - (y' : ℤ)).natAbs < Δ := by omega
          refine pairCoalesces_of_step hε ?_
          rw [hst1, hst2]
          exact pairCoalesces_symm (hred (ih _ hlt a' y' x' rfl))

/-- **Phase 1 (`|b - a|` reduction) + Phase 2 (`a = b`) = Full Pair Lemma**:
for every odd `B` (`B % 2 = 1`) and all `a, c₁, b, c₂ : ℕ`, the two affine orbits
`3^a * B * k + c₁` and `3^b * B * k + c₂` coalesce simultaneously on a `2`-adic progression. -/
theorem pair_affine_coalescence {B : ℕ} (hB : B % 2 = 1) (a c₁ b c₂ : ℕ) :
    PairCoalesces B a c₁ b c₂ := by
  suffices hmain : ∀ (d a c₁ b c₂ : ℕ),
      (if a ≤ b then b - a else a - b) = d → PairCoalesces B a c₁ b c₂ by
    exact hmain _ a c₁ b c₂ rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a c₁ b c₂ hd
    by_cases hd0 : d = 0
    · have hab : a = b := by
        by_cases hle : a ≤ b
        · simp only [hle, ↓reduceIte] at hd; omega
        · simp only [hle, ↓reduceIte] at hd; omega
      subst hab
      exact pairCoalesces_phase2 hB a c₁ c₂
    · suffices hdir : ∀ x c₁' c₂' : ℕ, PairCoalesces B x c₁' (x + d) c₂' by
        by_cases hle : a ≤ b
        · simp only [hle, ↓reduceIte] at hd
          have hbeq : b = a + d := by omega
          rw [hbeq]; exact hdir a c₁ c₂
        · simp only [hle, ↓reduceIte] at hd
          have haeq : a = b + d := by omega
          rw [haeq]; exact pairCoalesces_symm (hdir b c₂ c₁)
      have hne_case : ∀ x c₁' c₂' : ℕ, (c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ) ≠ 0 →
          PairCoalesces B x c₁' (x + d) c₂' := by
        suffices hm_main : ∀ (m x c₁' c₂' : ℕ),
            (c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ) ≠ 0 →
            ((c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ)).natAbs = m →
            PairCoalesces B x c₁' (x + d) c₂' by
          intro x c₁' c₂' hDne; exact hm_main _ x c₁' c₂' hDne rfl
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro x c₁' c₂' hDne hm
          set D : ℤ := (c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ)
          have h3d_odd : (3 ^ d : ℤ) % 2 = 1 := by
            have := pow_three_odd d; exact_mod_cast this
          by_cases hDeven : D % 2 = 0
          · set ε : ℕ := c₁' % 2
            have hε : ε < 2 := Nat.mod_lt c₁' (by omega)
            have hc12 : c₁' % 2 = c₂' % 2 := by
              have h1 : ((3 ^ d : ℤ) * (c₁' : ℤ)) % 2 = (c₁' : ℤ) % 2 := by
                rw [Int.mul_emod, h3d_odd, one_mul, Int.emod_emod]
              have h2 : ((c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ)) % 2 = 0 := hDeven
              omega
            have hv1 : (3 ^ x * B * ε + c₁') % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
            have hv2 : (3 ^ (x + d) * B * ε + c₂') % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
            have hst1 : affStep B ε x c₁' = (x, (3 ^ x * B * ε + c₁') / 2) := by
              unfold affStep; simp only [hv1, ↓reduceIte]
            have hst2 : affStep B ε (x + d) c₂' = (x + d, (3 ^ (x + d) * B * ε + c₂') / 2) := by
              unfold affStep; simp only [hv2, ↓reduceIte]
            set y₁ : ℕ := (3 ^ x * B * ε + c₁') / 2
            set y₂ : ℕ := (3 ^ (x + d) * B * ε + c₂') / 2
            have h2D' : 2 * ((y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ)) = D := by
              have h1 : 2 * y₁ = 3 ^ x * B * ε + c₁' := by dsimp only [y₁]; omega
              have h2 : 2 * y₂ = 3 ^ (x + d) * B * ε + c₂' := by dsimp only [y₂]; omega
              have h1Z : 2 * (y₁ : ℤ) = (3 ^ x : ℤ) * (B : ℤ) * (ε : ℤ) + (c₁' : ℤ) := by exact_mod_cast h1
              have h2Z : 2 * (y₂ : ℤ) = (3 ^ (x + d) : ℤ) * (B : ℤ) * (ε : ℤ) + (c₂' : ℤ) := by exact_mod_cast h2
              dsimp only [D]
              rw [pow_add] at h2Z
              linear_combination h2Z - (3 ^ d : ℤ) * h1Z
            have hD'_ne : (y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at h2D'; exact hDne h2D'.symm
            have hlt : ((y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ)).natAbs < m := by
              have h1 : 2 * ((y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ)).natAbs = D.natAbs := by
                have := congrArg Int.natAbs h2D'
                simpa [Int.natAbs_mul] using this
              have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hDne
              rw [← hm]; omega
            refine pairCoalesces_of_step hε ?_
            rw [hst1, hst2]
            exact ihm _ hlt x y₁ y₂ hD'_ne rfl
          · set ε : ℕ := 1 - c₁' % 2
            have hε : ε < 2 := by dsimp only [ε]; omega
            have hc12 : c₁' % 2 ≠ c₂' % 2 := by
              have h1 : ((3 ^ d : ℤ) * (c₁' : ℤ)) % 2 = (c₁' : ℤ) % 2 := by
                rw [Int.mul_emod, h3d_odd, one_mul, Int.emod_emod]
              intro heq
              have h2 : (c₁' : ℤ) % 2 = (c₂' : ℤ) % 2 := by exact_mod_cast heq
              have : D % 2 = 0 := by dsimp only [D]; omega
              exact hDeven this
            have hv1 : (3 ^ x * B * ε + c₁') % 2 = 1 := by rw [aff_parity hB]; dsimp only [ε]; omega
            have hv1ne : ¬ (3 ^ x * B * ε + c₁') % 2 = 0 := by omega
            have hv2 : (3 ^ (x + d) * B * ε + c₂') % 2 = 0 := by rw [aff_parity hB]; dsimp only [ε]; omega
            have hst1 : affStep B ε x c₁' = (x + 1, (3 * (3 ^ x * B * ε + c₁') + 1) / 2) := by
              unfold affStep; simp only [hv1ne, ↓reduceIte]
            have hst2 : affStep B ε (x + d) c₂' = (x + d, (3 ^ (x + d) * B * ε + c₂') / 2) := by
              unfold affStep; simp only [hv2, ↓reduceIte]
            refine pairCoalesces_of_step hε ?_
            rw [hst1, hst2]
            exact ih (d - 1) (by omega) (x + 1) _ (x + d) _
              (by simp only [show x + 1 ≤ x + d by omega, ↓reduceIte]; omega)
      intro x c₁' c₂'
      by_cases hD0 : (c₂' : ℤ) - (3 ^ d : ℤ) * (c₁' : ℤ) = 0
      · set ε : ℕ := 1 - c₁' % 2
        have hε : ε < 2 := by dsimp only [ε]; omega
        have h3d_odd : (3 ^ d : ℤ) % 2 = 1 := by
          have := pow_three_odd d; exact_mod_cast this
        have hc12 : c₁' % 2 = c₂' % 2 := by
          have h1 : ((3 ^ d : ℤ) * (c₁' : ℤ)) % 2 = (c₁' : ℤ) % 2 := by
            rw [Int.mul_emod, h3d_odd, one_mul, Int.emod_emod]
          omega
        have hv1 : (3 ^ x * B * ε + c₁') % 2 = 1 := by rw [aff_parity hB]; dsimp only [ε]; omega
        have hv1ne : ¬ (3 ^ x * B * ε + c₁') % 2 = 0 := by omega
        have hv2 : (3 ^ (x + d) * B * ε + c₂') % 2 = 1 := by rw [aff_parity hB]; dsimp only [ε]; omega
        have hv2ne : ¬ (3 ^ (x + d) * B * ε + c₂') % 2 = 0 := by omega
        have hst1 : affStep B ε x c₁' = (x + 1, (3 * (3 ^ x * B * ε + c₁') + 1) / 2) := by
          unfold affStep; simp only [hv1ne, ↓reduceIte]
        have hst2 : affStep B ε (x + d) c₂' = (x + d + 1, (3 * (3 ^ (x + d) * B * ε + c₂') + 1) / 2) := by
          unfold affStep; simp only [hv2ne, ↓reduceIte]
        set y₁ : ℕ := (3 * (3 ^ x * B * ε + c₁') + 1) / 2
        set y₂ : ℕ := (3 * (3 ^ (x + d) * B * ε + c₂') + 1) / 2
        have h2D' : 2 * ((y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ)) = 1 - (3 ^ d : ℤ) := by
          have h1 : 2 * y₁ = 3 * (3 ^ x * B * ε + c₁') + 1 := by dsimp only [y₁]; omega
          have h2 : 2 * y₂ = 3 * (3 ^ (x + d) * B * ε + c₂') + 1 := by dsimp only [y₂]; omega
          have h1Z : 2 * (y₁ : ℤ) = 3 * ((3 ^ x : ℤ) * (B : ℤ) * (ε : ℤ) + (c₁' : ℤ)) + 1 := by exact_mod_cast h1
          have h2Z : 2 * (y₂ : ℤ) = 3 * ((3 ^ (x + d) : ℤ) * (B : ℤ) * (ε : ℤ) + (c₂' : ℤ)) + 1 := by exact_mod_cast h2
          rw [pow_add] at h2Z
          linear_combination h2Z - (3 ^ d : ℤ) * h1Z + 3 * hD0
        have h3d_ge3 : (3 : ℤ) ≤ (3 ^ d : ℤ) := by
          have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast this
        have hD'_ne : (y₂ : ℤ) - (3 ^ d : ℤ) * (y₁ : ℤ) ≠ 0 := by linarith
        refine pairCoalesces_of_step hε ?_
        rw [hst1, hst2, show x + d + 1 = (x + 1) + d by omega]
        exact hne_case (x + 1) y₁ y₂ hD'_ne
      · exact hne_case x c₁' c₂' hD0

/-- **Universal Finite-Set Simultaneous `2`-Adic Coalescence (Odd-Step AP Generalization)**:
for every odd `B` and **every** finite shift set `S : Finset ℕ`, there exist `(t, r, o, c)` with
`r < 2^t` such that ALL `{B * (2^t * k + r) + d : d ∈ S}` coalesce to `3^o * B * k + c` at
compressed step `t` with identical odd count `o`. -/
theorem universal_finite_set_coalescence_odd {B : ℕ} (hB : B % 2 = 1) (S : Finset ℕ) :
    ∃ (t r o c : ℕ), r < 2 ^ t ∧
      ∀ d ∈ S, ∀ k : ℕ,
        compIter t (B * (2 ^ t * k + r) + d) = 3 ^ o * B * k + c ∧
        compOddCount t (B * (2 ^ t * k + r) + d) = o := by
  induction S using Finset.induction with
  | empty =>
    exact ⟨0, 0, 0, 0, by norm_num, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert d S' hd ih =>
    by_cases hS' : S' = ∅
    · subst hS'
      refine ⟨0, 0, 0, d, by norm_num, fun x hx k => ?_⟩
      have hx' : x = d := by simpa using hx
      subst hx'
      simp [compOddCount]
    · obtain ⟨t₁, r₁, o₁, c₁, hr₁, hS'ok⟩ := ih
      set o₂ : ℕ := compOddCount t₁ (B * r₁ + d)
      set c₂ : ℕ := compIter t₁ (B * r₁ + d)
      have hd_step : ∀ k : ℕ,
          compIter t₁ (B * (2 ^ t₁ * k + r₁) + d) = 3 ^ o₂ * B * k + c₂ ∧
          compOddCount t₁ (B * (2 ^ t₁ * k + r₁) + d) = o₂ := by
        intro k
        have hrew : B * (2 ^ t₁ * k + r₁) + d = 2 ^ t₁ * (B * k) + (B * r₁ + d) := by ring
        rw [hrew, compIter_add_two_pow_mul, compOddCount_add_two_pow_mul]
        exact ⟨by dsimp only [o₂, c₂]; ring, rfl⟩
      obtain ⟨t₂, r₂, o, c, hr₂, hpair⟩ := pair_affine_coalescence hB o₁ c₁ o₂ c₂
      refine ⟨t₁ + t₂, 2 ^ t₁ * r₂ + r₁, o, c, ?_, fun x hx k => ?_⟩
      · have h1 : 2 ^ t₁ * r₂ + r₁ < 2 ^ t₁ * (r₂ + 1) := by rw [mul_add, mul_one]; omega
        have h2 : 2 ^ t₁ * (r₂ + 1) ≤ 2 ^ t₁ * 2 ^ t₂ := Nat.mul_le_mul_left _ hr₂
        rw [pow_add]
        exact lt_of_lt_of_le h1 h2
      · set m : ℕ := 2 ^ t₂ * k + r₂
        have hm : 2 ^ (t₁ + t₂) * k + (2 ^ t₁ * r₂ + r₁) = 2 ^ t₁ * m + r₁ := by
          dsimp only [m]; rw [pow_add]; ring
        rw [hm]
        have hiter : compIter (t₁ + t₂) (B * (2 ^ t₁ * m + r₁) + x) =
            compIter t₂ (compIter t₁ (B * (2 ^ t₁ * m + r₁) + x)) := by
          rw [add_comm t₁ t₂, compIter_add]
        have hodd : compOddCount (t₁ + t₂) (B * (2 ^ t₁ * m + r₁) + x) =
            compOddCount t₁ (B * (2 ^ t₁ * m + r₁) + x) +
              compOddCount t₂ (compIter t₁ (B * (2 ^ t₁ * m + r₁) + x)) :=
          compOddCount_add_right t₁ t₂ _
        rcases Finset.mem_insert.mp hx with rfl | hxS'
        · rw [hiter, hodd, (hd_step m).1, (hd_step m).2]
          exact ⟨(hpair k).2.1, (hpair k).2.2.2⟩
        · rw [hiter, hodd, (hS'ok x hxS' m).1, (hS'ok x hxS' m).2]
          exact ⟨(hpair k).1, (hpair k).2.2.1⟩

/-- **Master Theorem 1 (`universal_finite_set_coalescence`)**: for **every** finite shift set
`S : Finset ℕ`, there exist `(t, r, o, c)` with `r < 2^t` such that ALL `{2^t * k + r + d : d ∈ S}`
coalesce to `3^o * k + c` at compressed step `t` with identical odd count `o`. -/
theorem universal_finite_set_coalescence (S : Finset ℕ) :
    ∃ (t r o c : ℕ), r < 2 ^ t ∧
      ∀ d ∈ S, ∀ k : ℕ,
        compIter t (2 ^ t * k + r + d) = 3 ^ o * k + c ∧
        compOddCount t (2 ^ t * k + r + d) = o := by
  obtain ⟨t, r, o, c, hr, h⟩ := universal_finite_set_coalescence_odd (B := 1) rfl S
  exact ⟨t, r, o, c, hr, fun d hd k => by simpa [one_mul, mul_one] using h d hd k⟩

/-- **Master Theorem 2 (`universal_finite_set_collatz_coalescence`)**: for **every** finite shift
set `S : Finset ℕ`, there exist modulus `M = 2^t ≥ 1`, residue `r < M`, common Collatz step `T`,
and positive lower natural density `≥ 1 / M > 0` of integers `n` where ALL `{n + d : d ∈ S}`
coalesce at exact time `T`, share identical `ReachesOne`, and share identical `totalStoppingTime`. -/
theorem universal_finite_set_collatz_coalescence (S : Finset ℕ) :
    ∃ (M r T : ℕ), 1 ≤ M ∧ r < M ∧
      (∀ d₁ ∈ S, ∀ d₂ ∈ S, ∀ k : ℕ,
        collatzIter T (M * k + r + d₁) = collatzIter T (M * k + r + d₂) ∧
        (ReachesOne (M * k + r + d₁) ↔ ReachesOne (M * k + r + d₂))) ∧
      1 / (M : ℝ) ≤ lowerNatDensity (fun n : ℕ =>
        ∀ d₁ ∈ S, ∀ d₂ ∈ S,
          collatzIter T (n + d₁) = collatzIter T (n + d₂) ∧
          (ReachesOne (n + d₁) ↔ ReachesOne (n + d₂)) ∧
          totalStoppingTime (n + d₁) = totalStoppingTime (n + d₂)) := by
  obtain ⟨t, r, o, c, hr, hS⟩ := universal_finite_set_coalescence S
  set M : ℕ := 2 ^ t
  set T : ℕ := t + o
  have hM1 : 1 ≤ M := Nat.one_le_pow t 2 (by omega)
  have hcol : ∀ d ∈ S, ∀ k : ℕ, collatzIter T (M * k + r + d) = 3 ^ o * k + c := by
    intro d hd k
    have h1 := hS d hd k
    have hbridge := collatzIter_compIter t (M * k + r + d)
    rw [h1.1, h1.2] at hbridge
    exact hbridge
  refine ⟨M, r, T, hM1, hr, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ k
    have heq : collatzIter T (M * k + r + d₁) = collatzIter T (M * k + r + d₂) := by
      rw [hcol d₁ hd₁ k, hcol d₂ hd₂ k]
    exact ⟨heq, reachesOne_iff_of_collatzIter_eq heq⟩
  · refine lowerNatDensity_ge_of_ap hM1 hr (2 ^ o) fun k hk d₁ hd₁ d₂ hd₂ => ?_
    have heq : collatzIter T (M * k + r + d₁) = collatzIter T (M * k + r + d₂) := by
      rw [hcol d₁ hd₁ k, hcol d₂ hd₂ k]
    have h2T : 2 ^ T ≤ M * k := by
      dsimp only [T, M]; rw [pow_add]
      exact Nat.mul_le_mul_left (2 ^ t) hk
    exact ⟨heq, reachesOne_iff_of_collatzIter_eq heq,
      totalStoppingTime_eq_of_collatzIter_eq (by omega) (by omega) heq⟩

/-- **Arbitrarily Long Simultaneous Consecutive Coalescence Runs**: for every `L : ℕ`, there exists
a positive-density congruence class `M * k + r` (`M ≥ 1`) and common step `T` where ALL `L`
consecutive integers `n, n + 1, ..., n + L - 1` coalesce simultaneously under `collatzIter T`,
with `lowerNatDensity ≥ 1 / M > 0` for equal-time coalescence, `ReachesOne`, and `totalStoppingTime`. -/
theorem arbitrary_consecutive_run_collatz_coalescence (L : ℕ) :
    ∃ (M r T : ℕ), 1 ≤ M ∧ r < M ∧
      (∀ d < L, ∀ k : ℕ,
        collatzIter T (M * k + r + d) = collatzIter T (M * k + r)) ∧
      1 / (M : ℝ) ≤ lowerNatDensity (fun n : ℕ =>
        ∀ d < L,
          collatzIter T (n + d) = collatzIter T n ∧
          (ReachesOne (n + d) ↔ ReachesOne n) ∧
          totalStoppingTime (n + d) = totalStoppingTime n) := by
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨1, 0, 0, le_refl 1, Nat.zero_lt_one, fun d hd _ => absurd hd (Nat.not_lt_zero d), ?_⟩
    exact lowerNatDensity_ge_of_ap (le_refl 1) Nat.zero_lt_one 0
      fun _ _ d hd => absurd hd (Nat.not_lt_zero d)
  · obtain ⟨M, r, T, hM1, hr, hpair, hdens⟩ :=
      universal_finite_set_collatz_coalescence (Finset.range L)
    have h0mem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    refine ⟨M, r, T, hM1, hr, ?_, ?_⟩
    · intro d hd k
      have h := (hpair d (Finset.mem_range.mpr hd) 0 h0mem k).1
      simpa using h
    · refine le_trans hdens (lowerNatDensity_mono_imp fun n hok d hd => ?_)
      simpa using hok d (Finset.mem_range.mpr hd) 0 h0mem

end UniversalCoalescence

/-!
## 3. Pure-Kernel Pruned-Tree Equal-Time Coalescence Lower-Density Certificate

We provide both:
1. A reusable explicit binary-tree certificate type `CoalTree` with `CoalTree.check`,
   `CoalTree.mass`, and soundness theorem `CoalTree.sound`; AND
2. A zero-literal pure-`Nat` pruned recursive counter `coalCount` whose kernel `rfl` evaluation
   at depth `16` (`K = 3`, modularized at depth `4` within default heartbeats) certifies
   `25239 / 65536 > 385 / 1000` (`> 3.08×` classical `1/8`), proving unconditionally
   `lowerNatDensity {n | ∃ t, collatzIter t n = collatzIter t (n + 1)} ≥ 385 / 1000` (and the
   same lower bound for equal `totalStoppingTime` and `ReachesOne` equivalence of `(n, n + 1)`).
-/

section PrunedDensityCertificate

open scoped Classical

/-- Single `2`-adic affine bit step on `(a, p = 3^a, c)` at bit `bit ∈ {0, 1}`. -/
def cstep (a p c bit : ℕ) : ℕ × ℕ × ℕ :=
  let v := if bit == 0 then c else c + p
  if v % 2 == 0 then (a, p, v / 2) else (a + 1, 3 * p, (3 * v + 1) / 2)

/-- Binary-tree certificate for `2`-adic equal-time coalescence of `(3^a * r + c₁, 3^b * r + c₂)`. -/
inductive CoalTree where
  | leaf (ok : Bool)
  | branch (even odd : CoalTree)
  deriving DecidableEq

/-- Kernel-decidable checker for a `CoalTree` certificate at depth `fuel` and affine state
`(a, p₁ = 3^a, c₁, b, p₂ = 3^b, c₂)`. -/
def CoalTree.check : CoalTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf false, _, _, _, _, _, _, _ => true
  | .leaf true, _, a, _, c₁, b, _, c₂ => a == b && c₁ == c₂
  | .branch _ _, 0, _, _, _, _, _, _ => false
  | .branch e o, fuel' + 1, a, p₁, c₁, b, p₂, c₂ =>
    let s10 := cstep a p₁ c₁ 0; let s20 := cstep b p₂ c₂ 0
    let s11 := cstep a p₁ c₁ 1; let s21 := cstep b p₂ c₂ 1
    e.check fuel' s10.1 s10.2.1 s10.2.2 s20.1 s20.2.1 s20.2.2 &&
    o.check fuel' s11.1 s11.2.1 s11.2.2 s21.1 s21.2.1 s21.2.2

/-- Number of residues mod `2^fuel` certified by a `CoalTree`. -/
def CoalTree.mass : CoalTree → ℕ → ℕ
  | .leaf false, _ => 0
  | .leaf true, fuel => 2 ^ fuel
  | .branch _ _, 0 => 0
  | .branch e o, fuel' + 1 => e.mass fuel' + o.mass fuel'

private theorem cstep_pow (a c bit : ℕ) :
    (cstep a (3 ^ a) c bit).2.1 = 3 ^ (cstep a (3 ^ a) c bit).1 := by
  unfold cstep
  dsimp only
  by_cases h : ((if bit == 0 then c else c + 3 ^ a) % 2 == 0) = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; simp [pow_succ, mul_comm]

private theorem compStep_cstep_zero (a c k : ℕ) :
    compStep (3 ^ a * (2 * k) + c) =
      3 ^ (cstep a (3 ^ a) c 0).1 * k + (cstep a (3 ^ a) c 0).2.2 ∧
    a + (if (3 ^ a * (2 * k) + c) % 2 = 0 then 0 else 1) = (cstep a (3 ^ a) c 0).1 := by
  have h := compStep_affStep 1 0 a c k
  simp only [mul_one, add_zero] at h
  unfold cstep
  by_cases hc : c % 2 = 0
  · simp only [beq_self_eq_true, ↓reduceIte, hc]
    simpa [affStep, hc] using h
  · have hbeq : (c % 2 == 0) = false := beq_false_of_ne hc
    simp only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true]
    simpa [affStep, hc] using h

private theorem compStep_cstep_one (a c k : ℕ) :
    compStep (3 ^ a * (2 * k + 1) + c) =
      3 ^ (cstep a (3 ^ a) c 1).1 * k + (cstep a (3 ^ a) c 1).2.2 ∧
    a + (if (3 ^ a * (2 * k + 1) + c) % 2 = 0 then 0 else 1) = (cstep a (3 ^ a) c 1).1 := by
  have h := compStep_affStep 1 1 a c k
  simp only [mul_one] at h
  have hcomm : 3 ^ a + c = c + 3 ^ a := add_comm _ _
  unfold cstep
  by_cases hv : (c + 3 ^ a) % 2 = 0
  · simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hv, beq_self_eq_true]
    simpa [affStep, hcomm, hv] using h
  · have hbeq : ((c + 3 ^ a) % 2 == 0) = false := beq_false_of_ne hv
    simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hbeq]
    simpa [affStep, hcomm, hv] using h

private theorem split_range_even_odd_card (fuel' : ℕ) (P Q0 Q1 : ℕ → Prop)
    {dP : DecidablePred P} {dQ0 : DecidablePred Q0} {dQ1 : DecidablePred Q1}
    (h0 : ∀ k < 2 ^ fuel', Q0 k → P (2 * k))
    (h1 : ∀ k < 2 ^ fuel', Q1 k → P (2 * k + 1)) :
    (@Finset.filter ℕ Q0 dQ0 (Finset.range (2 ^ fuel'))).card +
      (@Finset.filter ℕ Q1 dQ1 (Finset.range (2 ^ fuel'))).card ≤
      (@Finset.filter ℕ P dP (Finset.range (2 ^ (fuel' + 1)))).card := by
  let S0 := (@Finset.filter ℕ Q0 dQ0 (Finset.range (2 ^ fuel'))).image (fun k => 2 * k)
  let S1 := (@Finset.filter ℕ Q1 dQ1 (Finset.range (2 ^ fuel'))).image (fun k => 2 * k + 1)
  have hc0 : S0.card = (@Finset.filter ℕ Q0 dQ0 (Finset.range (2 ^ fuel'))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hc1 : S1.card = (@Finset.filter ℕ Q1 dQ1 (Finset.range (2 ^ fuel'))).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨k0, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨k1, _, heq⟩
    omega
  have hsub : S0 ∪ S1 ⊆ @Finset.filter ℕ P dP (Finset.range (2 ^ (fuel' + 1))) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · rcases Finset.mem_image.mp hx0 with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkR, hkQ⟩
      have hklt : k < 2 ^ fuel' := Finset.mem_range.mp hkR
      exact ⟨by rw [pow_succ]; omega, h0 k hklt hkQ⟩
    · rcases Finset.mem_image.mp hx1 with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkR, hkQ⟩
      have hklt : k < 2 ^ fuel' := Finset.mem_range.mp hkR
      exact ⟨by rw [pow_succ]; omega, h1 k hklt hkQ⟩
  calc
    (@Finset.filter ℕ Q0 dQ0 (Finset.range (2 ^ fuel'))).card +
        (@Finset.filter ℕ Q1 dQ1 (Finset.range (2 ^ fuel'))).card
        = S0.card + S1.card := by rw [hc0, hc1]
    _ = (S0 ∪ S1).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (@Finset.filter ℕ P dP (Finset.range (2 ^ (fuel' + 1)))).card := Finset.card_le_card hsub

private theorem card_filter_eq_range_refl (fuel a c₁ : ℕ) :
    2 ^ fuel ≤ ((Finset.range (2 ^ fuel)).filter (fun r =>
      ∃ t ≤ fuel,
        a + compOddCount t (3 ^ a * r + c₁) = a + compOddCount t (3 ^ a * r + c₁) ∧
        compIter t (3 ^ a * r + c₁) = compIter t (3 ^ a * r + c₁))).card := by
  have hall : (Finset.range (2 ^ fuel)).filter (fun r =>
      ∃ t ≤ fuel,
        a + compOddCount t (3 ^ a * r + c₁) = a + compOddCount t (3 ^ a * r + c₁) ∧
        compIter t (3 ^ a * r + c₁) = compIter t (3 ^ a * r + c₁)) =
      Finset.range (2 ^ fuel) := by
    ext r
    rw [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, Nat.zero_le fuel, rfl, rfl⟩⟩
  rw [hall, Finset.card_range]

/-- Soundness of `CoalTree.check`: every verified `CoalTree` certifies at least `T.mass fuel`
coalescing residues in `Finset.range (2 ^ fuel)`. -/
theorem CoalTree.sound (T : CoalTree) (fuel a c₁ b c₂ : ℕ)
    (hchk : T.check fuel a (3 ^ a) c₁ b (3 ^ b) c₂ = true) :
    T.mass fuel ≤
      ((Finset.range (2 ^ fuel)).filter (fun r =>
        ∃ t ≤ fuel,
          a + compOddCount t (3 ^ a * r + c₁) = b + compOddCount t (3 ^ b * r + c₂) ∧
          compIter t (3 ^ a * r + c₁) = compIter t (3 ^ b * r + c₂))).card := by
  induction T generalizing fuel a c₁ b c₂ with
  | leaf ok =>
    cases ok with
    | false => simp [CoalTree.mass]
    | true =>
      simp only [CoalTree.check, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      exact card_filter_eq_range_refl fuel a c₁
  | branch e o ihe iho =>
    cases fuel with
    | zero => simp [CoalTree.check] at hchk
    | succ fuel' =>
      simp only [CoalTree.check, Bool.and_eq_true] at hchk
      simp only [CoalTree.mass]
      have hchk_e := hchk.1
      have hchk_o := hchk.2
      rw [cstep_pow a c₁ 0, cstep_pow b c₂ 0] at hchk_e
      rw [cstep_pow a c₁ 1, cstep_pow b c₂ 1] at hchk_o
      have he := ihe fuel' _ _ _ _ hchk_e
      have ho := iho fuel' _ _ _ _ hchk_o
      refine le_trans (Nat.add_le_add he ho) (split_range_even_odd_card fuel' _ _ _ ?_ ?_)
      · intro k _ ⟨t, ht, hod, hval⟩
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_⟩
        · have hs1 := compStep_cstep_zero a c₁ k
          have hs2 := compStep_cstep_zero b c₂ k
          simp only [compOddCount]
          rw [hs1.1, hs2.1, ← add_assoc, ← add_assoc, hs1.2, hs2.2]
          exact hod
        · have hs1 := compStep_cstep_zero a c₁ k
          have hs2 := compStep_cstep_zero b c₂ k
          rw [compIter_succ, compIter_succ, hs1.1, hs2.1]
          exact hval
      · intro k _ ⟨t, ht, hod, hval⟩
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_⟩
        · have hs1 := compStep_cstep_one a c₁ k
          have hs2 := compStep_cstep_one b c₂ k
          simp only [compOddCount]
          rw [hs1.1, hs2.1, ← add_assoc, ← add_assoc, hs1.2, hs2.2]
          exact hod
        · have hs1 := compStep_cstep_one a c₁ k
          have hs2 := compStep_cstep_one b c₂ k
          rw [compIter_succ, compIter_succ, hs1.1, hs2.1]
          exact hval

/-- Zero-literal pure-`Nat` pruned recursive counter giving a sound lower bound on the number of
residues `r < 2^fuel` where `(3^a * r + c₁, 3^b * r + c₂)` coalesce within `fuel` compressed
steps. Uses raw `Nat` primitives for fast kernel evaluation and prunes any branch with
`|a - b| > K` or `|a - b| > fuel`. -/
def coalCount (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, a, p₁, c₁, b, p₂, c₂ =>
    match Nat.beq a b, Nat.beq c₁ c₂ with
    | true, true => Nat.pow 2 fuel
    | _, _ =>
      match fuel with
      | 0 => 0
      | fuel' + 1 =>
        let diff := match Nat.ble a b with | true => Nat.sub b a | false => Nat.sub a b
        match Nat.ble (Nat.add K 1) diff, Nat.ble (Nat.add fuel' 2) diff with
        | false, false =>
          let v1 := Nat.add c₁ p₁
          let v2 := Nat.add c₂ p₂
          let n0 :=
            match Nat.mod c₁ 2, Nat.mod c₂ 2 with
            | 0, 0 => coalCount K fuel' a p₁ (Nat.div c₁ 2) b p₂ (Nat.div c₂ 2)
            | 0, _ => coalCount K fuel' a p₁ (Nat.div c₁ 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 c₂) 1) 2)
            | _, 0 => coalCount K fuel' (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 c₁) 1) 2) b p₂ (Nat.div c₂ 2)
            | _, _ => coalCount K fuel' (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 c₁) 1) 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 c₂) 1) 2)
          let n1 :=
            match Nat.mod v1 2, Nat.mod v2 2 with
            | 0, 0 => coalCount K fuel' a p₁ (Nat.div v1 2) b p₂ (Nat.div v2 2)
            | 0, _ => coalCount K fuel' a p₁ (Nat.div v1 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 v2) 1) 2)
            | _, 0 => coalCount K fuel' (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 v1) 1) 2) b p₂ (Nat.div v2 2)
            | _, _ => coalCount K fuel' (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 v1) 1) 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 v2) 1) 2)
          Nat.add n0 n1
        | _, _ => 0

private theorem cstep_one_eq_zero (a p c : ℕ) :
    cstep a p c 1 = cstep a p (Nat.add c p) 0 := rfl

private theorem match_mod_eq_cstep (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (a p₁ c₁ b p₂ c₂ : ℕ) :
    (match Nat.mod c₁ 2, Nat.mod c₂ 2 with
      | 0, 0 => f a p₁ (Nat.div c₁ 2) b p₂ (Nat.div c₂ 2)
      | 0, _ => f a p₁ (Nat.div c₁ 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 c₂) 1) 2)
      | _, 0 => f (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 c₁) 1) 2) b p₂ (Nat.div c₂ 2)
      | _, _ => f (Nat.add a 1) (Nat.mul 3 p₁) (Nat.div (Nat.add (Nat.mul 3 c₁) 1) 2) (Nat.add b 1) (Nat.mul 3 p₂) (Nat.div (Nat.add (Nat.mul 3 c₂) 1) 2)) =
    f (cstep a p₁ c₁ 0).1 (cstep a p₁ c₁ 0).2.1 (cstep a p₁ c₁ 0).2.2
      (cstep b p₂ c₂ 0).1 (cstep b p₂ c₂ 0).2.1 (cstep b p₂ c₂ 0).2.2 := by
  unfold cstep
  rcases Nat.mod_two_eq_zero_or_one c₁ with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one c₂ with h2 | h2
  all_goals
    have h1' : Nat.mod c₁ 2 = _ := h1
    have h2' : Nat.mod c₂ 2 = _ := h2
    simp only [h1', h2', h1, h2, beq_self_eq_true, show ((1 : ℕ) == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Soundness of `coalCount`: for all `K, fuel, a, c₁, b, c₂`, `coalCount` lower-bounds the exact
count of coalescing residues mod `2^fuel`. -/
theorem coalCount_le_card (K fuel a c₁ b c₂ : ℕ) :
    coalCount K fuel a (3 ^ a) c₁ b (3 ^ b) c₂ ≤
      ((Finset.range (2 ^ fuel)).filter (fun r =>
        ∃ t ≤ fuel,
          a + compOddCount t (3 ^ a * r + c₁) = b + compOddCount t (3 ^ b * r + c₂) ∧
          compIter t (3 ^ a * r + c₁) = compIter t (3 ^ b * r + c₂))).card := by
  induction fuel generalizing a c₁ b c₂ with
  | zero =>
    unfold coalCount
    cases hab : Nat.beq a b <;> cases hc : Nat.beq c₁ c₂
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have ha : a = b := Nat.eq_of_beq_eq_true hab
      have hcc : c₁ = c₂ := Nat.eq_of_beq_eq_true hc
      subst ha; subst hcc
      exact card_filter_eq_range_refl 0 a c₁
  | succ fuel' ih =>
    unfold coalCount
    cases hab : Nat.beq a b <;> cases hc : Nat.beq c₁ c₂
    all_goals try (
      have ha : a = b := Nat.eq_of_beq_eq_true hab
      have hcc : c₁ = c₂ := Nat.eq_of_beq_eq_true hc
      subst ha; subst hcc
      exact card_filter_eq_range_refl (fuel' + 1) a c₁)
    all_goals (
      dsimp only
      set diff : ℕ := match Nat.ble a b with | true => Nat.sub b a | false => Nat.sub a b
      cases hpr1 : Nat.ble (Nat.add K 1) diff <;> cases hpr2 : Nat.ble (Nat.add fuel' 2) diff
      · dsimp only
        rw [match_mod_eq_cstep (coalCount K fuel'), match_mod_eq_cstep (coalCount K fuel'),
          ← cstep_one_eq_zero, ← cstep_one_eq_zero,
          cstep_pow a c₁ 0, cstep_pow b c₂ 0, cstep_pow a c₁ 1, cstep_pow b c₂ 1]
        have h0 := ih (cstep a (3 ^ a) c₁ 0).1 (cstep a (3 ^ a) c₁ 0).2.2
          (cstep b (3 ^ b) c₂ 0).1 (cstep b (3 ^ b) c₂ 0).2.2
        have h1 := ih (cstep a (3 ^ a) c₁ 1).1 (cstep a (3 ^ a) c₁ 1).2.2
          (cstep b (3 ^ b) c₂ 1).1 (cstep b (3 ^ b) c₂ 1).2.2
        refine le_trans (Nat.add_le_add h0 h1) (split_range_even_odd_card fuel' _ _ _ ?_ ?_)
        · intro k _ ⟨t, ht, hod, hval⟩
          refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_⟩
          · have hs1 := compStep_cstep_zero a c₁ k
            have hs2 := compStep_cstep_zero b c₂ k
            simp only [compOddCount]
            rw [hs1.1, hs2.1, ← add_assoc, ← add_assoc, hs1.2, hs2.2]
            exact hod
          · have hs1 := compStep_cstep_zero a c₁ k
            have hs2 := compStep_cstep_zero b c₂ k
            rw [compIter_succ, compIter_succ, hs1.1, hs2.1]
            exact hval
        · intro k _ ⟨t, ht, hod, hval⟩
          refine ⟨t + 1, Nat.succ_le_succ ht, ?_, ?_⟩
          · have hs1 := compStep_cstep_one a c₁ k
            have hs2 := compStep_cstep_one b c₂ k
            simp only [compOddCount]
            rw [hs1.1, hs2.1, ← add_assoc, ← add_assoc, hs1.2, hs2.2]
            exact hod
          · have hs1 := compStep_cstep_one a c₁ k
            have hs2 := compStep_cstep_one b c₂ k
            rw [compIter_succ, compIter_succ, hs1.1, hs2.1]
            exact hval
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _)

/-- Master bridge: any lower bound `coalCount K D 0 1 0 0 1 1 ≥ C` unconditionally implies
`lowerNatDensity ≥ C / 2^D` for simultaneous equal-time Collatz coalescence, identical
`ReachesOne`, and identical `totalStoppingTime` of consecutive pairs `(n, n + 1)`. -/
theorem lowerNatDensity_coalesce_succ_ge_of_coalCount (K D : ℕ) :
    (coalCount K D 0 1 0 0 1 1 : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        (∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
        (ReachesOne n ↔ ReachesOne (n + 1)) ∧
        totalStoppingTime n = totalStoppingTime (n + 1)) := by
  set R : Finset ℕ := (Finset.range (2 ^ D)).filter (fun r =>
    ∃ t ≤ D, compOddCount t r = compOddCount t (r + 1) ∧ compIter t r = compIter t (r + 1))
  have hcount : coalCount K D 0 1 0 0 1 1 ≤ R.card := by
    have h := coalCount_le_card K D 0 0 0 1
    simpa [R] using h
  have hdens : (R.card : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        (∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
        (ReachesOne n ↔ ReachesOne (n + 1)) ∧
        totalStoppingTime n = totalStoppingTime (n + 1)) := by
    refine lowerNatDensity_ge_of_mod_set (Nat.one_le_pow D 2 (by omega)) R
      (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (2 ^ D) fun k hk r hr => ?_
    rcases (Finset.mem_filter.mp hr).2 with ⟨t, htD, ho, hv⟩
    have hpow : 2 ^ D * k = 2 ^ t * (2 ^ (D - t) * k) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le htD]
    have ho' : compOddCount t (2 ^ D * k + r) = compOddCount t (2 ^ D * k + r + 1) := by
      rw [hpow, add_assoc (2 ^ t * (2 ^ (D - t) * k)) r 1,
        compOddCount_add_two_pow_mul, compOddCount_add_two_pow_mul, ho]
    have hv' : compIter t (2 ^ D * k + r) = compIter t (2 ^ D * k + r + 1) := by
      rw [hpow, add_assoc (2 ^ t * (2 ^ (D - t) * k)) r 1,
        compIter_add_two_pow_mul, compIter_add_two_pow_mul, ho, hv]
    set T : ℕ := t + compOddCount t (2 ^ D * k + r)
    have hcol : collatzIter T (2 ^ D * k + r) = collatzIter T (2 ^ D * k + r + 1) :=
      collatzIter_eq_of_comp_eq ho' hv'
    have hTle : T ≤ 2 * D := by
      have := compOddCount_le t (2 ^ D * k + r)
      dsimp only [T]; omega
    have h2T : 2 ^ T ≤ 2 ^ D * k := by
      calc
        2 ^ T ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by omega) hTle
        _ = 2 ^ D * 2 ^ D := by rw [two_mul, pow_add]
        _ ≤ 2 ^ D * k := Nat.mul_le_mul_left _ hk
    exact ⟨⟨T, hcol⟩, reachesOne_iff_of_collatzIter_eq hcol,
      totalStoppingTime_eq_of_collatzIter_eq (by omega) (by omega) hcol⟩
  have hcast : (coalCount K D 0 1 0 0 1 1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hcount
  exact le_trans (div_le_div_of_nonneg_right hcast (by positivity)) hdens

private theorem coalCount_branch
    {K fuel' a p₁ c₁ b p₂ c₂ a0 p10 c10 b0 p20 c20 a1 p11 c11 b1 p21 c21 v0 v1 v : ℕ}
    (hne : (Nat.beq a b && Nat.beq c₁ c₂) = false)
    (hpr1 : Nat.ble (Nat.add K 1)
      (match Nat.ble a b with | true => Nat.sub b a | false => Nat.sub a b) = false)
    (hpr2 : Nat.ble (Nat.add fuel' 2)
      (match Nat.ble a b with | true => Nat.sub b a | false => Nat.sub a b) = false)
    (h10 : cstep a p₁ c₁ 0 = (a0, p10, c10))
    (h20 : cstep b p₂ c₂ 0 = (b0, p20, c20))
    (h11 : cstep a p₁ c₁ 1 = (a1, p11, c11))
    (h21 : cstep b p₂ c₂ 1 = (b1, p21, c21))
    (hv0 : coalCount K fuel' a0 p10 c10 b0 p20 c20 = v0)
    (hv1 : coalCount K fuel' a1 p11 c11 b1 p21 c21 = v1)
    (hsum : Nat.add v0 v1 = v) :
    coalCount K (fuel' + 1) a p₁ c₁ b p₂ c₂ = v := by
  conv_lhs => unfold coalCount
  cases hab : Nat.beq a b <;> cases hc : Nat.beq c₁ c₂
  · dsimp only
    rw [hpr1, hpr2]
    dsimp only
    rw [match_mod_eq_cstep (coalCount K fuel'), match_mod_eq_cstep (coalCount K fuel'),
      ← cstep_one_eq_zero, ← cstep_one_eq_zero, h10, h20, h11, h21, hv0, hv1, hsum]
  · dsimp only
    rw [hpr1, hpr2]
    dsimp only
    rw [match_mod_eq_cstep (coalCount K fuel'), match_mod_eq_cstep (coalCount K fuel'),
      ← cstep_one_eq_zero, ← cstep_one_eq_zero, h10, h20, h11, h21, hv0, hv1, hsum]
  · dsimp only
    rw [hpr1, hpr2]
    dsimp only
    rw [match_mod_eq_cstep (coalCount K fuel'), match_mod_eq_cstep (coalCount K fuel'),
      ← cstep_one_eq_zero, ← cstep_one_eq_zero, h10, h20, h11, h21, hv0, hv1, hsum]
  · rw [hab, hc] at hne; cases hne

-- Depth-4 modular `rfl` decomposition of `coalCount 3 16 0 1 0 0 1 1 = 25239` (≤ 4,567 nodes/leaf)
private theorem cc0000 : coalCount 3 12 0 1 0 2 9 1 = 414 := rfl
private theorem cc0001 : coalCount 3 12 1 3 2 3 27 17 = 300 := rfl
private theorem cc000 : coalCount 3 13 0 1 0 2 9 2 = 714 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc0000 cc0001 rfl
private theorem cc001 : coalCount 3 13 1 3 2 1 3 2 = 8192 := rfl
private theorem cc00 : coalCount 3 14 0 1 0 1 3 1 = 8906 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc000 cc001 rfl
private theorem cc0100 : coalCount 3 12 2 9 2 2 9 2 = 4096 := rfl
private theorem cc0101 : coalCount 3 12 1 3 2 3 27 20 = 329 := rfl
private theorem cc010 : coalCount 3 13 1 3 1 2 9 4 = 4425 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc0100 cc0101 rfl
private theorem cc0110 : coalCount 3 12 2 9 4 3 27 13 = 2197 := rfl
private theorem cc0111 : coalCount 3 12 3 27 26 4 81 80 = 2157 := rfl
private theorem cc011 : coalCount 3 13 2 9 8 3 27 26 = 4354 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc0110 cc0111 rfl
private theorem cc01 : coalCount 3 14 1 3 2 2 9 8 = 8779 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc010 cc011 rfl
private theorem cc0 : coalCount 3 15 0 1 0 1 3 2 = 17685 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc00 cc01 rfl
private theorem cc1000 : coalCount 3 12 2 9 1 2 9 2 = 1476 := rfl
private theorem cc1001 : coalCount 3 12 3 27 17 1 3 2 = 300 := rfl
private theorem cc100 : coalCount 3 13 2 9 2 1 3 1 = 1776 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc1000 cc1001 rfl
private theorem cc1010 : coalCount 3 12 1 3 1 2 9 4 = 2197 := rfl
private theorem cc1011 : coalCount 3 12 2 9 8 3 27 26 = 2157 := rfl
private theorem cc101 : coalCount 3 13 1 3 2 2 9 8 = 4354 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc1010 cc1011 rfl
private theorem cc10 : coalCount 3 14 1 3 1 1 3 2 = 6130 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc100 cc101 rfl
private theorem cc1100 : coalCount 3 12 2 9 2 1 3 1 = 855 := rfl
private theorem cc1101 : coalCount 3 12 3 27 20 2 9 8 = 391 := rfl
private theorem cc110 : coalCount 3 13 2 9 4 1 3 2 = 1246 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc1100 cc1101 rfl
private theorem cc1110 : coalCount 3 12 3 27 13 1 3 2 = 178 := rfl
private theorem cc1111 : coalCount 3 12 4 81 80 0 1 1 = 0 := rfl
private theorem cc111 : coalCount 3 13 3 27 26 0 1 1 = 178 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc1110 cc1111 rfl
private theorem cc11 : coalCount 3 14 2 9 8 0 1 1 = 1424 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc110 cc111 rfl
private theorem cc1 : coalCount 3 15 1 3 2 0 1 1 = 7554 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc10 cc11 rfl

/-- Pure-kernel `rfl` certificate at depth `D = 16`, pruning cap `K = 3`:
`coalCount 3 16 0 1 0 0 1 1 = 25239` out of `2^16 = 65536` (`> 38.511%`). -/
theorem coalCount_16_3_eq : coalCount 3 16 0 1 0 0 1 1 = 25239 :=
  coalCount_branch rfl rfl rfl rfl rfl rfl rfl cc0 cc1 rfl

/-- **Certified Equal-Time Coalescence & Total-Stopping-Time Lower Natural Density
(`≥ 385 / 1000`, more than `3.08×` the classical `1/8`)**: unconditionally, at least
`25239 / 65536 > 385 / 1000` of all positive integers `n` coalesce with `n + 1` at the exact
same Collatz step, share identical `ReachesOne`, and satisfy
`totalStoppingTime n = totalStoppingTime (n + 1)`. -/
theorem lowerNatDensity_collatz_coalesce_succ_ge_385_1000 :
    (385 : ℝ) / 1000 ≤ lowerNatDensity (fun n : ℕ =>
      (∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) ∧
      (ReachesOne n ↔ ReachesOne (n + 1)) ∧
      totalStoppingTime n = totalStoppingTime (n + 1)) := by
  have h := lowerNatDensity_coalesce_succ_ge_of_coalCount 3 16
  rw [coalCount_16_3_eq] at h
  refine le_trans ?_ h
  norm_num

/-- Direct corollary for equal-time Collatz coalescence of consecutive pairs `(n, n + 1)`
(`lowerNatDensity ≥ 385 / 1000`). -/
theorem lowerNatDensity_collatz_coalesce_succ_ge :
    (385 : ℝ) / 1000 ≤ lowerNatDensity (fun n : ℕ =>
      ∃ t : ℕ, collatzIter t n = collatzIter t (n + 1)) :=
  le_trans lowerNatDensity_collatz_coalesce_succ_ge_385_1000
    (lowerNatDensity_mono_imp fun _ h => h.1)

/-- Direct corollary for equal `totalStoppingTime` of consecutive pairs `(n, n + 1)`
(`lowerNatDensity ≥ 385 / 1000`). -/
theorem lowerNatDensity_totalStoppingTime_eq_succ_ge :
    (385 : ℝ) / 1000 ≤ lowerNatDensity (fun n : ℕ =>
      totalStoppingTime n = totalStoppingTime (n + 1)) :=
  le_trans lowerNatDensity_collatz_coalesce_succ_ge_385_1000
    (lowerNatDensity_mono_imp fun _ h => h.2.2)

end PrunedDensityCertificate

/-!
## 4. Pure-Kernel Certified Simultaneous Consecutive Runs (`L = 5, 23, 25, 30`)
-/

section CertifiedRuns

/-- Tail-recursive compressed Collatz simulator returning `(o + compOddCount t n, compIter t n)`. -/
def compSim : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, o, n => (o, n)
  | t + 1, o, n =>
    if n % 2 == 0 then compSim t o (n / 2)
    else compSim t (o + 1) ((3 * n + 1) / 2)

theorem compSim_eq (t o n : ℕ) : compSim t o n = (o + compOddCount t n, compIter t n) := by
  induction t generalizing o n with
  | zero => simp [compSim, compOddCount]
  | succ t ih =>
    unfold compSim
    simp only [compOddCount, compIter_succ]
    by_cases he : n % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [compStep_even he, ih]
    · have hbeq : (n % 2 == 0) = false := beq_false_of_ne he
      have ho : n % 2 = 1 := by omega
      simp only [hbeq, Bool.false_eq_true, he, ↓reduceIte]
      rw [compStep_odd ho, ih]
      exact Prod.ext (by omega) rfl

/-- Pure-kernel `Bool` verifier for a consecutive run `{r, r + 1, ..., r + L - 1}` all reaching
`(compOddCount t, compIter t) = (o, c)`. -/
def checkRun (t r o c : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    let p := compSim t 0 (r + d)
    (p.1 == o && p.2 == c) && checkRun t r o c d

theorem checkRun_sound {t r o c L : ℕ} (h : checkRun t r o c L = true) :
    ∀ d < L, ∀ k : ℕ,
      compIter t (2 ^ t * k + r + d) = 3 ^ o * k + c ∧
      compOddCount t (2 ^ t * k + r + d) = o ∧
      collatzIter (t + o) (2 ^ t * k + r + d) = 3 ^ o * k + c := by
  have hall : ∀ d < L, compOddCount t (r + d) = o ∧ compIter t (r + d) = c := by
    induction L with
    | zero => intro d hd; omega
    | succ L ih =>
      simp only [checkRun, Bool.and_eq_true, beq_iff_eq] at h
      intro d hd
      by_cases hlast : d = L
      · subst hlast
        have hsim := compSim_eq t 0 (r + d)
        rw [zero_add] at hsim
        rw [hsim] at h
        exact h.1
      · exact ih h.2 d (by omega)
  intro d hd k
  obtain ⟨ho, hv⟩ := hall d hd
  have h1 : compIter t (2 ^ t * k + r + d) = 3 ^ o * k + c := by
    rw [add_assoc (2 ^ t * k) r d, compIter_add_two_pow_mul, ho, hv]
  have h2 : compOddCount t (2 ^ t * k + r + d) = o := by
    rw [add_assoc (2 ^ t * k) r d, compOddCount_add_two_pow_mul, ho]
  have h3 : collatzIter (t + o) (2 ^ t * k + r + d) = 3 ^ o * k + c := by
    have hbridge := collatzIter_compIter t (2 ^ t * k + r + d)
    rw [h1, h2] at hbridge
    exact hbridge
  exact ⟨h1, h2, h3⟩

/-- Certified consecutive run of length **`L = 5`** (`t = 8, r = 98, o = 3, c = 11, T = 11`):
for all `k : ℕ` and `d < 5`, `collatzIter 11 (256 * k + 98 + d) = 27 * k + 11`. -/
theorem certified_run_5 :
    ∀ d < 5, ∀ k : ℕ,
      compIter 8 (2 ^ 8 * k + 98 + d) = 3 ^ 3 * k + 11 ∧
      compOddCount 8 (2 ^ 8 * k + 98 + d) = 3 ∧
      collatzIter 11 (2 ^ 8 * k + 98 + d) = 3 ^ 3 * k + 11 :=
  checkRun_sound (t := 8) (r := 98) (o := 3) (c := 11) (L := 5) rfl

/-- Certified consecutive run of length **`L = 23`** (`t = 20, r = 614402, o = 8, c = 3845, T = 28`):
for all `k : ℕ` and `d < 23`, `collatzIter 28 (2^20 * k + 614402 + d) = 3^8 * k + 3845`. -/
theorem certified_run_23 :
    ∀ d < 23, ∀ k : ℕ,
      compIter 20 (2 ^ 20 * k + 614402 + d) = 3 ^ 8 * k + 3845 ∧
      compOddCount 20 (2 ^ 20 * k + 614402 + d) = 8 ∧
      collatzIter 28 (2 ^ 20 * k + 614402 + d) = 3 ^ 8 * k + 3845 :=
  checkRun_sound (t := 20) (r := 614402) (o := 8) (c := 3845) (L := 23) rfl

/-- Certified consecutive run of length **`L = 25`** (`t = 22, r = 819202, o = 9, c = 3845, T = 31`):
for all `k : ℕ` and `d < 25`, `collatzIter 31 (2^22 * k + 819202 + d) = 3^9 * k + 3845`. -/
theorem certified_run_25 :
    ∀ d < 25, ∀ k : ℕ,
      compIter 22 (2 ^ 22 * k + 819202 + d) = 3 ^ 9 * k + 3845 ∧
      compOddCount 22 (2 ^ 22 * k + 819202 + d) = 9 ∧
      collatzIter 31 (2 ^ 22 * k + 819202 + d) = 3 ^ 9 * k + 3845 :=
  checkRun_sound (t := 22) (r := 819202) (o := 9) (c := 3845) (L := 25) rfl

/-- Certified consecutive run of length **`L = 30`** (`t = 36, r = 38487109633, o = 16, c = 24108797, T = 52`):
for all `k : ℕ` and `d < 30`, `collatzIter 52 (2^36 * k + 38487109633 + d) = 3^16 * k + 24108797`. -/
theorem certified_run_30 :
    ∀ d < 30, ∀ k : ℕ,
      compIter 36 (2 ^ 36 * k + 38487109633 + d) = 3 ^ 16 * k + 24108797 ∧
      compOddCount 36 (2 ^ 36 * k + 38487109633 + d) = 16 ∧
      collatzIter 52 (2 ^ 36 * k + 38487109633 + d) = 3 ^ 16 * k + 24108797 :=
  checkRun_sound (t := 36) (r := 38487109633) (o := 16) (c := 24108797) (L := 30) rfl

end CertifiedRuns

end
