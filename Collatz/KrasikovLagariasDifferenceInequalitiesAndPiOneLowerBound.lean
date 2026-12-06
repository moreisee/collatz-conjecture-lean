module

public import Collatz.Basic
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
# Krasikov–Lagarias Difference Inequalities and Unconditional `π₁(x)` Power-Law Lower Bounds

This module formalizes the Krasikov (1989) / Applegate–Lagarias (1995) / Krasikov–Lagarias (2003)
`3`-adic residue-class difference-inequality system for the canonical Collatz convergence counting
function
`piOne x = |{n ∈ [1..x] : ∃ k, collatzStep^[k] n = 1}|`
with **zero `MeasureTheory`** and a **100% pure `ℕ`/`ℚ` discrete-Mellin algebraic engine** proving
explicit polynomial bounds `X ^ a ≤ C * (piOne X) ^ b` (together with `Real.rpow` corollaries):

1. **§1. Exact `3`-Adic Predecessor Injections & Linear Difference Inequalities (`mod 3`, `9`, `27`, `3^k`)**:
   - Counting functions `piOne`, `piOneMod`, `piOneEvenMod`, `piOneOddMod`, and computable bounded-fuel
     verifier `collatzWithin` / `piOneWithin`.
   - Exact backward-step invariance under `n ↦ 2 * n`, `m ↦ (2 * m - 1) / 3`, and `m ↦ (4 * m - 1) / 3`.
   - Explicit disjoint predecessor inequalities across `mod 3`, `mod 9`, and `mod 27`, plus the general
     compressed `mod 3^k` (`k ≥ 2`) `2`-step weighted difference inequality `two_step_weighted_diff_ineq`.
2. **§2. Pure-`ℚ`/`ℕ` Discrete-Mellin Engine (`KLTree`) & Unconditional Lower Bounds up to `γ = 81/100`**:
   - Pure-`ℕ` / pure-`ℚ` discrete-Mellin theorem `piOne_pow_lower_bound_of_cert` over an explicit
     rational geometric grid `(ρ, μ)` with `ρ ^ a ≤ μ ^ b`.
   - Crisp `γ = 1/2` algebraic baseline (`X ≤ C * (piOne X) ^ 2`), `γ = 3/5` (`mod 27`), `γ = 3/4`
     (`mod 729`), `γ = 4/5` (`mod 6561`), and `γ = 81/100` (`mod 19683`).
3. **§3. Exact Small-`x` Verification & Master Capstone**:
   - Kernel verification of `reachesOne_le_100`, `piOne_eq_self_le_100`, `collatzIter 111 27 = 1`,
     and `krasikov_lagarias_pi_one_lower_bound_master`.
-/

@[expose] public section

/-!
## 1. Counting Functions, Backward Injections, and `3`-Adic Difference Inequalities
-/

/-- Number of positive integers `1 ≤ n ≤ x` reaching `1` under `collatzStep`. -/
noncomputable def piOne (x : ℕ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 x).filter ReachesOne).card

/-- Number of positive integers `1 ≤ n ≤ x` with `n % M = r` reaching `1` under `collatzStep`. -/
noncomputable def piOneMod (M r x : ℕ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ ReachesOne n)).card

/-- Number of even positive integers `1 ≤ n ≤ x` with `n % M = r` reaching `1`. -/
noncomputable def piOneEvenMod (M r x : ℕ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesOne n)).card

/-- Number of odd positive integers `1 ≤ n ≤ x` with `n % M = r` reaching `1`. -/
noncomputable def piOneOddMod (M r x : ℕ) : ℕ :=
  letI := Classical.decPred ReachesOne
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesOne n)).card

/-- Computable bounded-fuel Collatz convergence predicate (`true` implies `ReachesOne n`). -/
def collatzWithin : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else collatzWithin fuel (collatzStep n)

/-- Computable bounded-fuel lower-bound approximant to `piOne x`. -/
def piOneWithin (fuel x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => collatzWithin fuel n)).card

/-- Inverse of `2` modulo odd modulus `M` (`r < M`). -/
def inv2Mod (M r : ℕ) : ℕ :=
  if r % 2 = 0 then r / 2 else (r + M) / 2

/-- Compressed `×4` index transition `i ↦ (4 * i + 2) % 3^(k - 1)` on `3^(k - 1)` states. -/
def next4Idx (k i : ℕ) : ℕ :=
  (4 * i + 2) % 3 ^ (k - 1)

/-- Compressed `(4m - 2)/3` fiber transition for `i ≡ 0 (mod 3)`. -/
def r1Idx (k i : ℕ) : ℕ :=
  (4 * (i / 3)) % 3 ^ (k - 2)

/-- Compressed `(2m - 1)/3` fiber transition for `i ≡ 2 (mod 3)`. -/
def r3Idx (k i : ℕ) : ℕ :=
  (2 * (i / 3) + 1) % 3 ^ (k - 2)

/-- Three-lift minimum of a weight vector `c : ℕ → ℕ` at modulus stride `M1 = 3^(k - 2)`. -/
def min3Val (M1 : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ :=
  min (c r) (min (c (r + M1)) (c (r + 2 * M1)))

section PredecessorFoundations

open scoped Classical

private theorem mul_mod_eq_cancel {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hxy : M ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hsub
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hxy (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hyx : M ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hsub
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hyx (by omega)
    omega

theorem collatzWithin_sound {fuel n : ℕ} (h : collatzWithin fuel n = true) : ReachesOne n := by
  induction fuel generalizing n with
  | zero =>
    simp only [collatzWithin, decide_eq_true_eq] at h
    subst h
    exact reachesOne_one
  | succ fuel ih =>
    unfold collatzWithin at h
    split_ifs at h with h1
    · subst h1; exact reachesOne_one
    · exact reachesOne_of_collatzStep (ih h)

theorem piOneWithin_le_piOne (fuel x : ℕ) : piOneWithin fuel x ≤ piOne x := by
  unfold piOneWithin piOne
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, collatzWithin_sound hn.2⟩

private theorem reachesOne_two : ReachesOne 2 :=
  ⟨1, rfl⟩

theorem piOne_mono {x y : ℕ} (h : x ≤ y) : piOne x ≤ piOne y := by
  unfold piOne
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

theorem piOneMod_mono {M r x y : ℕ} (h : x ≤ y) : piOneMod M r x ≤ piOneMod M r y := by
  unfold piOneMod
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

theorem piOne_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ piOne x := by
  unfold piOne
  exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hx⟩, reachesOne_one⟩⟩

theorem piOneMod_two_pos {k x : ℕ} (hk : 1 ≤ k) (hx : 2 ≤ x) : 1 ≤ piOneMod (3 ^ k) 2 x := by
  unfold piOneMod
  have hlt : 2 < 3 ^ k := by
    calc 2 < 3 ^ 1 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact Finset.card_pos.mpr
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, hx⟩, Nat.mod_eq_of_lt hlt, reachesOne_two⟩⟩

theorem piOneMod_zero_of_lt {M r x : ℕ} (hr : x < r) : piOneMod M r x = 0 := by
  unfold piOneMod
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  intro hcond
  have hmod_le : n % M ≤ n := Nat.mod_le n M
  omega

theorem piOneMod_split_parity (M r x : ℕ) :
    piOneMod M r x = piOneEvenMod M r x + piOneOddMod M r x := by
  unfold piOneMod piOneEvenMod piOneOddMod
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ ReachesOne n))
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ ReachesOne n)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hmod, hreach⟩
    by_cases he : n % 2 = 0
    · left; exact ⟨hI, hmod, he, hreach⟩
    · right; exact ⟨hI, hmod, by omega, hreach⟩
  · rintro (⟨hI, hmod, _, hreach⟩ | ⟨hI, hmod, _, hreach⟩) <;> exact ⟨hI, hmod, hreach⟩

theorem sum_piOneMod_le_piOne (M : ℕ) (S : Finset (Fin M)) (x : ℕ) :
    ∑ r ∈ S, piOneMod M r.val x ≤ piOne x := by
  unfold piOneMod piOne
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin M))
      (fun r : Fin M => (Finset.Icc 1 x).filter (fun n => n % M = r.val ∧ ReachesOne n)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.1.symm.trans h2.2.1))
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨r, _, hnr⟩
  simp only [Finset.mem_filter] at hnr ⊢
  exact ⟨hnr.1, hnr.2.2⟩

theorem sum_piOneMod_univ_eq_piOne {M : ℕ} (hM : 0 < M) (x : ℕ) :
    ∑ r : Fin M, piOneMod M r.val x = piOne x := by
  unfold piOneMod piOne
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)) : Set (Fin M))
      (fun r : Fin M => (Finset.Icc 1 x).filter (fun n => n % M = r.val ∧ ReachesOne n)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.1.symm.trans h2.2.1))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨_, hI, _, hreach⟩; exact ⟨hI, hreach⟩
  · rintro ⟨hI, hreach⟩
    exact ⟨⟨n % M, Nat.mod_lt n hM⟩, hI, rfl, hreach⟩

private theorem reachesOne_two_mul_iff (n : ℕ) : ReachesOne (2 * n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp [collatzIter_zero] at hk
    | succ k =>
      rw [collatzIter_succ, collatzStep_even (by omega), Nat.mul_div_cancel_left n (by decide)] at hk
      exact ⟨k, hk⟩
  · intro h
    refine reachesOne_of_collatzStep ?_
    rwa [collatzStep_even (by omega), Nat.mul_div_cancel_left n (by decide)]

theorem reachesOne_two_mul_sub_one_div_three_iff {m : ℕ} (hm : m % 3 = 2) :
    ReachesOne ((2 * m - 1) / 3) ↔ ReachesOne m := by
  have h3n : 3 * ((2 * m - 1) / 3) + 1 = 2 * m := by omega
  have hn_odd : ((2 * m - 1) / 3) % 2 = 1 := by omega
  have hstep1 : collatzStep ((2 * m - 1) / 3) = 2 * m := by
    rw [collatzStep_odd hn_odd, h3n]
  have hstep2 : collatzStep (2 * m) = m := by
    rw [collatzStep_even (by omega), Nat.mul_div_cancel_left m (by decide)]
  constructor
  · intro hn
    rcases hn with ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp only [collatzIter_zero] at hk
      have hm_eq : m = 2 := by omega
      subst hm_eq
      exact reachesOne_two
    · rw [collatzIter_succ, hstep1, collatzIter_zero] at hk; omega
    · rw [collatzIter_succ, hstep1, collatzIter_succ, hstep2] at hk
      exact ⟨k, hk⟩
  · intro hm_reach
    exact reachesOne_of_collatzStep (by rw [hstep1, reachesOne_two_mul_iff]; exact hm_reach)

theorem reachesOne_four_mul_sub_one_div_three_iff {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m % 3 = 1) :
    ReachesOne ((4 * m - 1) / 3) ↔ ReachesOne m := by
  have h3n : 3 * ((4 * m - 1) / 3) + 1 = 4 * m := by omega
  have hn_odd : ((4 * m - 1) / 3) % 2 = 1 := by omega
  have hstep1 : collatzStep ((4 * m - 1) / 3) = 4 * m := by
    rw [collatzStep_odd hn_odd, h3n]
  have hstep2 : collatzStep (4 * m) = 2 * m := by
    rw [collatzStep_even (by omega)]; omega
  have hstep3 : collatzStep (2 * m) = m := by
    rw [collatzStep_even (by omega), Nat.mul_div_cancel_left m (by decide)]
  have hit3 : collatzIter 3 ((4 * m - 1) / 3) = m := by
    rw [collatzIter_succ, hstep1, collatzIter_succ, hstep2, collatzIter_succ, hstep3, collatzIter_zero]
  constructor
  · intro hn
    rcases hn with ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · simp only [collatzIter_zero] at hk
      have hm_eq : m = 1 := by omega
      subst hm_eq
      exact reachesOne_one
    · rw [collatzIter_succ, hstep1, collatzIter_zero] at hk; omega
    · rw [collatzIter_succ, hstep1, collatzIter_succ, hstep2, collatzIter_zero] at hk; omega
    · rw [collatzIter_succ, hstep1, collatzIter_succ, hstep2, collatzIter_succ, hstep3] at hk
      exact ⟨k, hk⟩
  · intro hm_reach
    exact reachesOne_of_collatzIter (hit3 ▸ hm_reach)

theorem three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem inv2Mod_lt {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) : inv2Mod M r < M := by
  unfold inv2Mod
  split_ifs <;> omega

theorem two_mul_inv2Mod {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) : (2 * inv2Mod M r) % M = r := by
  unfold inv2Mod
  split_ifs with he
  · rw [show 2 * (r / 2) = r by omega, Nat.mod_eq_of_lt hr]
  · rw [show 2 * ((r + M) / 2) = r + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem two_mul_mod_eq_iff_inv2 {M r m : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 * m) % M = r ↔ m % M = inv2Mod M r := by
  have hMpos : 0 < M := by omega
  have hlt := inv2Mod_lt hM hr
  have hinv := two_mul_inv2Mod hM hr
  constructor
  · intro h
    have hcongr : (2 * (m % M)) % M = (2 * inv2Mod M r) % M := by
      rw [Nat.mul_mod_mod, h, hinv]
    exact mul_mod_eq_cancel (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM)) (Nat.mod_lt m hMpos) hlt hcongr
  · intro h
    calc (2 * m) % M = (2 * (m % M)) % M := (Nat.mul_mod_mod 2 m M).symm
      _ = (2 * inv2Mod M r) % M := by rw [h]
      _ = r := hinv

/-- Exact backward `n ↦ 2n` even-branch identity for rational cutoff `q : ℚ`. -/
theorem piOneEvenMod_eq_rat {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piOneEvenMod M r ⌊q⌋₊ = piOneMod M (inv2Mod M r) ⌊q / 2⌋₊ := by
  unfold piOneEvenMod piOneMod
  symm
  by_cases hq : 0 ≤ q
  · refine Finset.card_bij (fun m _ => 2 * m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm2 : ((2 * m : ℕ) : ℚ) ≤ q := by
        have hle := (Nat.le_floor_iff (by positivity : 0 ≤ q / 2)).mp hm.1.2
        push_cast; linarith
      refine ⟨⟨by omega, (Nat.le_floor_iff hq).mpr hm2⟩, ?_, by omega,
        (reachesOne_two_mul_iff m).mpr hm.2.2⟩
      exact (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1
    · intro a _ b _ h; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_, ?_⟩, by omega⟩
      · have hn_le : (n : ℚ) ≤ q := (Nat.le_floor_iff hq).mp hn.1.2
        have hdiv : ((n / 2 : ℕ) : ℚ) ≤ q / 2 := by
          have : 2 * (n / 2) = n := by omega
          have : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
          linarith
        exact (Nat.le_floor_iff (by positivity : 0 ≤ q / 2)).mpr hdiv
      · exact (two_mul_mod_eq_iff_inv2 hM hr).mp (by rw [show 2 * (n / 2) = n by omega]; exact hn.2.1)
      · exact (reachesOne_two_mul_iff (n / 2)).mp (by rw [show 2 * (n / 2) = n by omega]; exact hn.2.2.2)
  · have hq0 : q ≤ 0 := le_of_not_ge hq
    rw [Nat.floor_of_nonpos hq0, Nat.floor_of_nonpos (by linarith)]
    simp

/-- Exact backward `n ↦ 2n` even-branch identity for natural cutoff `x : ℕ`. -/
theorem piOneEvenMod_eq {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (x : ℕ) :
    piOneEvenMod M r x = piOneMod M (inv2Mod M r) (x / 2) := by
  have h1 : ⌊(x : ℚ)⌋₊ = x := Nat.floor_natCast x
  have h2 : ⌊(x : ℚ) / 2⌋₊ = x / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : (2 : ℚ) * ((x / 2 : ℕ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast Nat.mul_div_le x 2
      linarith
    · have : (x : ℚ) < 2 * (((x / 2 + 1 : ℕ) : ℚ)) := by exact_mod_cast (by omega : x < 2 * (x / 2 + 1))
      push_cast at this; linarith
  simpa [h1, h2] using piOneEvenMod_eq_rat hM hr (x : ℚ)

/-- General odd backward-injection lower bound via `m ↦ (4 * m - 1) / 3` (`s % 3 = 1`, `M ≥ 1`). -/
theorem piOneOddMod_ge_four_sub_one_div_three {M s : ℕ} (_hM : 0 < M) (hs3 : s % 3 = 1) (x : ℕ) :
    piOneMod (3 * M) s (3 * x / 4) ≤ piOneOddMod M (((4 * s - 1) / 3) % M) x := by
  unfold piOneMod piOneOddMod
  refine Finset.card_le_card_of_injOn (fun m => (4 * m - 1) / 3) ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hm1 : 1 ≤ m := hm.1.1
    have hm_le_3x : 4 * m ≤ 3 * x := by
      have : m ≤ 3 * x / 4 := hm.1.2
      omega
    have hms : m % (3 * M) = s := hm.2.1
    have hm3 : m % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd m (dvd_mul_right 3 M), hms, hs3]
    have h3n : 3 * ((4 * m - 1) / 3) + 1 = 4 * m := by omega
    have hs1 : 1 ≤ s := by omega
    have hs_eq : 3 * ((4 * s - 1) / 3) + 1 = 4 * s := by omega
    let q := m / (3 * M)
    let u := M * q
    have hm_decomp : m = s + 3 * u := by
      have hdm : m % (3 * M) + 3 * M * q = m := Nat.mod_add_div m (3 * M)
      rw [hms] at hdm
      dsimp [u]
      linarith
    have h4m_sub : 4 * m - 1 = 3 * ((4 * s - 1) / 3 + 4 * u) := by
      have h4m1 : 4 * m - 1 + 1 = 4 * m := by omega
      have h4s1 : 4 * s - 1 + 1 = 4 * s := by omega
      linarith
    have hquot : (4 * m - 1) / 3 = (4 * s - 1) / 3 + 4 * M * q := by
      rw [h4m_sub, Nat.mul_div_cancel_left _ (by decide)]
      dsimp [u]; ring
    have hmod_M : ((4 * m - 1) / 3) % M = ((4 * s - 1) / 3) % M := by
      rw [hquot, show 4 * M * q = M * (4 * q) by ring, Nat.add_mul_mod_self_left]
    refine ⟨⟨by omega, by omega⟩, hmod_M, by omega,
      (reachesOne_four_mul_sub_one_div_three_iff hm1 hm3).mpr hm.2.2⟩
  · intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hm1_mod3 : m₁ % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd m₁ (dvd_mul_right 3 M), hm₁.2.1, hs3]
    have hm2_mod3 : m₂ % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd m₂ (dvd_mul_right 3 M), hm₂.2.1, hs3]
    have h1 : 3 * ((4 * m₁ - 1) / 3) + 1 = 4 * m₁ := by omega
    have h2 : 3 * ((4 * m₂ - 1) / 3) + 1 = 4 * m₂ := by omega
    have hEq' : (4 * m₁ - 1) / 3 = (4 * m₂ - 1) / 3 := hEq
    omega

/-!
### Concrete `mod 3`, `mod 9`, and Global Predecessor Linear Inequalities
-/

theorem piOneMod_three_zero_ineq (x : ℕ) :
    piOneMod 3 0 (x / 2) + piOneMod 9 7 (3 * x / 4) ≤ piOneMod 3 0 x := by
  have hev : piOneEvenMod 3 0 x = piOneMod 3 0 (x / 2) := by
    simpa [inv2Mod] using piOneEvenMod_eq (M := 3) (r := 0) (by decide) (by decide) x
  rw [piOneMod_split_parity 3 0 x, hev]
  have hodd := piOneOddMod_ge_four_sub_one_div_three (M := 3) (s := 7) (by decide) (by decide) x
  norm_num at hodd
  omega

theorem piOneMod_three_one_ineq (x : ℕ) :
    piOneMod 3 2 (x / 2) + piOneMod 9 1 (3 * x / 4) ≤ piOneMod 3 1 x := by
  have hev : piOneEvenMod 3 1 x = piOneMod 3 2 (x / 2) := by
    simpa [inv2Mod] using piOneEvenMod_eq (M := 3) (r := 1) (by decide) (by decide) x
  rw [piOneMod_split_parity 3 1 x, hev]
  have hodd := piOneOddMod_ge_four_sub_one_div_three (M := 3) (s := 1) (by decide) (by decide) x
  norm_num at hodd
  omega

theorem piOneMod_three_two_ineq (x : ℕ) :
    piOneMod 3 1 (x / 2) + piOneMod 9 4 (3 * x / 4) ≤ piOneMod 3 2 x := by
  have hev : piOneEvenMod 3 2 x = piOneMod 3 1 (x / 2) := by
    simpa [inv2Mod] using piOneEvenMod_eq (M := 3) (r := 2) (by decide) (by decide) x
  rw [piOneMod_split_parity 3 2 x, hev]
  have hodd := piOneOddMod_ge_four_sub_one_div_three (M := 3) (s := 4) (by decide) (by decide) x
  norm_num at hodd
  omega

theorem piOneMod_nine_from_three_sub (r s : ℕ) (hr : r < 9) (hs3 : s % 3 = 1)
    (hsr : ((4 * s - 1) / 3) % 9 = r) (x : ℕ) :
    piOneMod 9 (inv2Mod 9 r) (x / 2) + piOneMod 27 s (3 * x / 4) ≤ piOneMod 9 r x := by
  rw [piOneMod_split_parity 9 r x, ← piOneEvenMod_eq (by decide) hr x]
  have hodd := piOneOddMod_ge_four_sub_one_div_three (M := 9) (s := s) (by decide) hs3 x
  rw [show 3 * 9 = 27 by decide, hsr] at hodd
  omega

theorem piOne_three_global_ineq (x : ℕ) :
    piOne (x / 2) + piOneMod 3 1 (3 * x / 4) ≤ piOne x := by
  have h0 := piOneMod_three_zero_ineq x
  have h1 := piOneMod_three_one_ineq x
  have h2 := piOneMod_three_two_ineq x
  have hsum_x : piOne x = piOneMod 3 0 x + piOneMod 3 1 x + piOneMod 3 2 x := by
    have h := (sum_piOneMod_univ_eq_piOne (M := 3) (by decide) x).symm
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hsum_half : piOne (x / 2) = piOneMod 3 0 (x / 2) + piOneMod 3 1 (x / 2) + piOneMod 3 2 (x / 2) := by
    have h := (sum_piOneMod_univ_eq_piOne (M := 3) (by decide) (x / 2)).symm
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hsum_34 : piOneMod 3 1 (3 * x / 4) =
      piOneMod 9 1 (3 * x / 4) + piOneMod 9 4 (3 * x / 4) + piOneMod 9 7 (3 * x / 4) := by
    unfold piOneMod
    have hdisj14 : Disjoint
        ((Finset.Icc 1 (3 * x / 4)).filter (fun n => n % 9 = 1 ∧ ReachesOne n))
        ((Finset.Icc 1 (3 * x / 4)).filter (fun n => n % 9 = 4 ∧ ReachesOne n)) := by
      rw [Finset.disjoint_left]; intro n h₁ h₄; simp only [Finset.mem_filter] at h₁ h₄; omega
    have hdisj147 : Disjoint
        (((Finset.Icc 1 (3 * x / 4)).filter (fun n => n % 9 = 1 ∧ ReachesOne n)) ∪
          ((Finset.Icc 1 (3 * x / 4)).filter (fun n => n % 9 = 4 ∧ ReachesOne n)))
        ((Finset.Icc 1 (3 * x / 4)).filter (fun n => n % 9 = 7 ∧ ReachesOne n)) := by
      rw [Finset.disjoint_left]; intro n h₁₄ h₇
      simp only [Finset.mem_union, Finset.mem_filter] at h₁₄ h₇; rcases h₁₄ with h | h <;> omega
    rw [← Finset.card_union_of_disjoint hdisj14, ← Finset.card_union_of_disjoint hdisj147]
    congr 1; ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hI, hm3, hR⟩
      have hm9 : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by omega
      rcases hm9 with h | h | h
      · left; left; exact ⟨hI, h, hR⟩
      · left; right; exact ⟨hI, h, hR⟩
      · right; exact ⟨hI, h, hR⟩
    · rintro ((⟨hI, h, hR⟩ | ⟨hI, h, hR⟩) | ⟨hI, h, hR⟩) <;> exact ⟨hI, by omega, hR⟩
  omega

/-!
### General Odd-Step Fiber Bijection and `2`-Step Compressed `mod 3^k` Difference Inequality
-/

private theorem sum_piOneOddMod_fiber_collapse (M1 : ℕ) (hM1 : 0 < M1) (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ j : Fin 3, piOneOddMod (3 * M1) (c0 + j.val * M1) x =
      ((Finset.Icc 1 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesOne n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j : Fin 3 =>
        (Finset.Icc 1 x).filter (fun n => n % (3 * M1) = c0 + j.val * M1 ∧ n % 2 = 1 ∧ ReachesOne n)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + j₁.val * M1 = c0 + j₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piOneOddMod
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hI, hmod, hodd, hR⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 3), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hR⟩
  · rintro ⟨hI, hm1, hodd, hR⟩
    have hdiv_lt : (n % (3 * M1)) / M1 < 3 := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]
      exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (3 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hR⟩
    have hmod2 : (n % (3 * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 3)]; exact hm1
    have hq := Nat.mod_add_div (n % (3 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq
    exact hq.symm

theorem sum_piOneOddMod_fiber_eq {k a : ℕ} (hk : 2 ≤ k) (ha : a < 3 ^ k) (ha3 : a % 3 = 2) (y : ℚ) :
    ∑ j : Fin 3, piOneOddMod (3 ^ k) (((2 * a - 1) / 3) % 3 ^ (k - 1) + j.val * 3 ^ (k - 1)) ⌊y⌋₊ =
      piOneMod (3 ^ k) a ⌊(3 * y + 1) / 2⌋₊ := by
  let M1 := 3 ^ (k - 1)
  let c0 := ((2 * a - 1) / 3) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 3 ^ k = 3 * M1 := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have ha2 : 2 ≤ a := by omega
  have h3c0 : (3 * c0 + 1) % 3 ^ k = (2 * a) % 3 ^ k := by
    let q0 := (2 * a - 1) / 3
    have hq0 : 3 * q0 = 2 * a - 1 := by dsimp [q0]; omega
    have h2a_sub : 2 * a - 1 + 1 = 2 * a := by omega
    let z := M1 * (q0 / M1)
    have hdiv : q0 = c0 + z := (Nat.mod_add_div q0 M1).symm
    have h3z : 3 * z = 3 ^ k * (q0 / M1) := by dsimp [z]; rw [hM_eq]; ring
    have h2a : 2 * a = 3 * c0 + 1 + 3 ^ k * (q0 / M1) := by linarith
    rw [h2a, Nat.add_mul_mod_self_left]
  have hsum_eq :
      ∑ j : Fin 3, piOneOddMod (3 ^ k) (c0 + j.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesOne n)).card := by
    rw [hM_eq]
    exact sum_piOneOddMod_fiber_collapse M1 hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]
  unfold piOneMod
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ (3 * y + 1) / 2 := by linarith
    refine Finset.card_bij (fun n _ => (3 * n + 1) / 2) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn1 : 1 ≤ n := hn.1.1
      have hn_le : (n : ℚ) ≤ y := (Nat.le_floor_iff hy).mp hn.1.2
      have hfn_le : (((3 * n + 1) / 2 : ℕ) : ℚ) ≤ (3 * y + 1) / 2 := by
        have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
        have h2q : (2 : ℚ) * (((3 * n + 1) / 2 : ℕ) : ℚ) = 3 * (n : ℚ) + 1 := by exact_mod_cast h2
        linarith
      let zn := M1 * (n / M1)
      have hn_decomp : n = c0 + zn := by
        dsimp [zn]; rw [← hn.2.1]; exact (Nat.mod_add_div n M1).symm
      have h3zn : 3 * zn = 3 ^ k * (n / M1) := by dsimp [zn]; rw [hM_eq]; ring
      have hmod_2m : (2 * ((3 * n + 1) / 2)) % 3 ^ k = (2 * a) % 3 ^ k := by
        rw [show 2 * ((3 * n + 1) / 2) = 3 * n + 1 by omega]
        have hrel : 3 * n + 1 = 3 * c0 + 1 + 3 ^ k * (n / M1) := by linarith
        rw [hrel, Nat.add_mul_mod_self_left, h3c0]
      have hmod_a : ((3 * n + 1) / 2) % 3 ^ k = a := by
        let m := (3 * n + 1) / 2
        have h3k_odd := three_pow_odd k
        have hcongr : (2 * (m % 3 ^ k)) % 3 ^ k = (2 * a) % 3 ^ k := by
          rw [Nat.mul_mod_mod]; exact hmod_2m
        exact mul_mod_eq_cancel (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h3k_odd))
          (Nat.mod_lt m (Nat.pow_pos (by decide))) ha hcongr
      have hreach : ReachesOne ((3 * n + 1) / 2) := by
        have hstep1 : collatzStep n = 3 * n + 1 := collatzStep_odd hn.2.2.1
        have hstep2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := collatzStep_even (by omega)
        rcases hn.2.2.2 with ⟨j, hj⟩
        rcases j with _ | _ | j
        · simp only [collatzIter_zero] at hj
          exact ⟨1, by rw [show (3 * n + 1) / 2 = 2 by omega]; rfl⟩
        · rw [collatzIter_succ, hstep1, collatzIter_zero] at hj; omega
        · rw [collatzIter_succ, hstep1, collatzIter_succ, hstep2] at hj
          exact ⟨j, hj⟩
      exact ⟨⟨by omega, (Nat.le_floor_iff hy2).mpr hfn_le⟩, hmod_a, hreach⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      have h1 : 2 * ((3 * n₁ + 1) / 2) = 3 * n₁ + 1 := by omega
      have h2 : 2 * ((3 * n₂ + 1) / 2) = 3 * n₂ + 1 := by omega
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm2 : 2 ≤ m := by
        have hdiv_add : m / 3 ^ k * 3 ^ k + m % 3 ^ k = m := Nat.div_add_mod' m (3 ^ k)
        have hm_ge_a : a ≤ m := by rw [← hm.2.1]; exact le_of_le_of_eq (Nat.le_add_left _ _) hdiv_add
        omega
      let n := (2 * m - 1) / 3
      have hm_mod3 : m % 3 = 2 := by
        have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
        rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, ha3]
      have h3n : 3 * ((2 * m - 1) / 3) + 1 = 2 * m := by omega
      have hm_le : (m : ℚ) ≤ (3 * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have : 3 * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast h3n
        linarith
      have hn_mod_c0 : n % M1 = c0 := by
        let um := M1 * (m / 3 ^ k)
        have h3k_um : 3 ^ k * (m / 3 ^ k) = 3 * um := by dsimp [um]; rw [hM_eq]; ring
        have hm_decomp : m = a + 3 * um := by
          have hdm := (Nat.mod_add_div m (3 ^ k)).symm
          rw [hm.2.1] at hdm
          linarith
        have h2a_sub : 2 * a - 1 + 1 = 2 * a := by omega
        have h2m_sub1 : 2 * m - 1 + 1 = 2 * m := by omega
        have ha3' : 3 * ((2 * a - 1) / 3) = 2 * a - 1 := by omega
        have h2m_sub : 2 * m - 1 = 3 * ((2 * a - 1) / 3 + 2 * um) := by linarith
        have hquot : n = (2 * a - 1) / 3 + 2 * M1 * (m / 3 ^ k) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ (by decide)]
          dsimp [um]; ring
        rw [hquot, show 2 * M1 * (m / 3 ^ k) = M1 * (2 * (m / 3 ^ k)) by ring, Nat.add_mul_mod_self_left]
      have hn_reach : ReachesOne n :=
        (reachesOne_two_mul_sub_one_div_three_iff hm_mod3).mpr hm.2.2
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hy).mpr hn_le⟩,
        hn_mod_c0, by dsimp [n]; omega, hn_reach⟩, by dsimp [n]; omega⟩
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hf1 : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hy0)
    have hy_empty : ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ ReachesOne n)).card = 0 := by
      rw [hf1, Finset.Icc_eq_empty (by decide), Finset.filter_empty, Finset.card_empty]
    have hm_empty : ((Finset.Icc 1 ⌊(3 * y + 1) / 2⌋₊).filter (fun m => m % 3 ^ k = a ∧ ReachesOne m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm
      simp only [Finset.mem_Icc] at hm
      intro hcond
      have hdiv_add : m / 3 ^ k * 3 ^ k + m % 3 ^ k = m := Nat.div_add_mod' m (3 ^ k)
      have hm2 : 2 ≤ m := by
        have hm_ge_a : a ≤ m := by rw [← hcond.1]; exact le_of_le_of_eq (Nat.le_add_left _ _) hdiv_add
        omega
      have hfloor_lt : ⌊(3 * y + 1) / 2⌋₊ < 1 := by
        by_cases hneg : (3 * y + 1) / 2 ≤ 0
        · rw [Nat.floor_of_nonpos hneg]; decide
        · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
      omega
    rw [hy_empty, hm_empty]

private theorem next4_mod_spec (k i : ℕ) (hk : 2 ≤ k) :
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

private theorem next4Idx_bijective (k : ℕ) (hk : 2 ≤ k) :
    ∀ j ∈ Finset.range (3 ^ (k - 1)), ∃! i ∈ Finset.range (3 ^ (k - 1)), next4Idx k i = j := by
  let N := 3 ^ (k - 1)
  have h3k_odd := three_pow_odd k
  intro j hj
  rw [Finset.mem_range] at hj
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
    have h4mod3 : (4 * x) % 3 = (3 * j + 2) % 3 := by
      rw [← Nat.mod_mod_of_dvd (4 * x) hd, h4x]
    omega
  let i0 := x / 3
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; omega
  have hx_eq : x = 3 * i0 + 2 := by omega
  have hnxt : next4Idx k i0 = j := by
    have hspec := next4_mod_spec k i0 hk
    rw [← hx_eq, h4x] at hspec
    rw [hM] at h3j_lt
    have : 3 * next4Idx k i0 + 2 = 3 * j + 2 := hspec.symm
    omega
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩
  rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (4 * i₁ + 2) % N = (4 * i0 + 2) % N := hi₁_eq.trans hnxt.symm
  have h4i : (4 * i₁) % N = (4 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 4 * (i0 - i₁) := by
        have hsub : (4 * i0 + 2) - (4 * i₁ + 2) = 4 * (i0 - i₁) := by omega
        rw [← hsub]
        exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd)
        (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 4 * (i₁ - i0) := by
        have hsub : (4 * i₁ + 2) - (4 * i0 + 2) = 4 * (i₁ - i0) := by omega
        rw [← hsub]
        exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd)
        (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hi₁_mem hi0_lt h4i

private theorem sum_inv2_triple_eq_fiber (k r c0 x : ℕ) (hk : 2 ≤ k) (hr : r < 3 ^ (k - 2))
    (hc0 : c0 < 3 ^ (k - 1)) (hrel : (2 * c0) % 3 ^ (k - 1) = (3 * r + 2) % 3 ^ (k - 1)) :
    ∑ t : Fin 3, piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * 3 ^ (k - 2)) + 2)) x =
      ∑ j : Fin 3, piOneOddMod (3 ^ k) (c0 + j.val * 3 ^ (k - 1)) x := by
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
  have hN_odd : N % 2 = 1 := three_pow_odd (k - 1)
  have h3r2 : 3 * r + 2 < N := by rw [hN_eq]; omega
  rw [h3k_eq, sum_piOneOddMod_fiber_collapse N hN_pos c0 x hc0, ← h3k_eq]
  have hlt_triple : ∀ (t : Fin 3), 3 * (r + t.val * N1) + 2 < 3 ^ k := fun t => by
    have : r + t.val * N1 < N := by rw [hN_eq]; have := t.isLt; nlinarith
    rw [h3k_eq]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun t : Fin 3 =>
        (Finset.Icc 1 x).filter (fun n => n % 3 ^ k = inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2) ∧ n % 2 = 1 ∧ ReachesOne n)) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have ht1 := hlt_triple t₁
    have ht2 := hlt_triple t₂
    have heq := congrArg (fun z => (2 * z) % 3 ^ k) (h1.2.1.symm.trans h2.2.1)
    rw [two_mul_inv2Mod h3k_odd ht1, two_mul_inv2Mod h3k_odd ht2] at heq
    have hmulN1 : t₁.val * N1 = t₂.val * N1 := by omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hN1_pos hmulN1))
  unfold piOneOddMod
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨t, hI, hmod, hodd, hR⟩
    have hlt := hlt_triple t
    have h2n : (2 * n) % 3 ^ k = 3 * (r + t.val * N1) + 2 := (two_mul_mod_eq_iff_inv2 h3k_odd hlt).mpr hmod
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have h2n_N : (2 * n) % N = 3 * r + 2 := by
      rw [← Nat.mod_mod_of_dvd (2 * n) hd, h2n]
      rw [show 3 * (r + t.val * N1) + 2 = (3 * r + 2) + N * t.val by rw [hN_eq]; ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
    have hcongr : (2 * (n % N)) % N = (2 * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt h3r2]
    have hn_N : n % N = c0 :=
      mul_mod_eq_cancel (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))
        (Nat.mod_lt n hN_pos) hc0 hcongr
    exact ⟨hI, hn_N, hodd, hR⟩
  · rintro ⟨hI, hn_N, hodd, hR⟩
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
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← h3k_eq]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let t : Fin 3 := ⟨((2 * n) % 3 ^ k) / N, hq_lt⟩
    refine ⟨t, hI, ?_, hodd, hR⟩
    refine (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mp ?_
    rw [hdiv]
    dsimp [t]
    rw [hN_eq]
    ring

/-- Generic `3`-adic `2`-step weighted linear difference inequality on `Fin (3^(k - 1))`
for all `k ≥ 2` and all rational cutoffs `q ≥ 0`. -/
theorem two_step_weighted_diff_ineq (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) {q : ℚ} (_hq : 0 ≤ q) :
    ∑ i ∈ Finset.range (3 ^ (k - 1)),
        c (next4Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊q / 4⌋₊
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0)
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piOneMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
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
      piOneMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ =
        piOneMod (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2))) ⌊q / 4⌋₊
        + piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊
        + piOneOddMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt1 : 3 * i + 2 < 3 ^ k := by rw [h3k_eq]; omega
    have hlt2 : inv2Mod (3 ^ k) (3 * i + 2) < 3 ^ k := inv2Mod_lt h3k_odd hlt1
    rw [piOneMod_split_parity (3 ^ k) (3 * i + 2) ⌊q⌋₊,
        piOneEvenMod_eq_rat h3k_odd hlt1 q,
        piOneMod_split_parity (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊,
        piOneEvenMod_eq_rat h3k_odd hlt2 (q / 2),
        show q / 2 / 2 = q / 4 by ring]
  have hrhs_expand :
      ∑ i ∈ Finset.range N, c i * piOneMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ =
        (∑ i ∈ Finset.range N, c i * piOneMod (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2))) ⌊q / 4⌋₊)
        + (∑ i ∈ Finset.range N, c i * piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊)
        + (∑ i ∈ Finset.range N, c i * piOneOddMod (3 ^ k) (3 * i + 2) ⌊q⌋₊) := by
    have h1 : ∀ i ∈ Finset.range N,
        c i * piOneMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ =
          c i * piOneMod (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2))) ⌊q / 4⌋₊
          + c i * piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * i + 2)) ⌊q / 2⌋₊
          + c i * piOneOddMod (3 ^ k) (3 * i + 2) ⌊q⌋₊ := by
      intro i hi; rw [hsplit i hi]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hrhs_expand]
  have hterm1 :
      ∑ i ∈ Finset.range N, c (next4Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊q / 4⌋₊ =
        ∑ j ∈ Finset.range N, c j * piOneMod (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2))) ⌊q / 4⌋₊ := by
    refine Finset.sum_bij (fun i _ => next4Idx k i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next4Idx_bijective k hk (next4Idx k i₁) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next4Idx_bijective k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have h3i_lt : 3 * i + 2 < 3 ^ k := by rw [h3k_eq]; omega
      have hinv4_mod : inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * next4Idx k i + 2)) = 3 * i + 2 := by
        have hlt_n : next4Idx k i < N := Nat.mod_lt (4 * i + 2) hN_pos
        have hlt_m : 3 * next4Idx k i + 2 < 3 ^ k := by rw [h3k_eq]; omega
        have h4eq : (4 * (3 * i + 2)) % 3 ^ k = 3 * next4Idx k i + 2 := next4_mod_spec k i hk
        have hstep1 : inv2Mod (3 ^ k) (3 * next4Idx k i + 2) = (2 * (3 * i + 2)) % 3 ^ k :=
          ((two_mul_mod_eq_iff_inv2 h3k_odd hlt_m (m := 2 * (3 * i + 2))).mp (by
            rw [show 2 * (2 * (3 * i + 2)) = 4 * (3 * i + 2) by ring]; exact h4eq)).symm
        rw [hstep1]
        have := (two_mul_mod_eq_iff_inv2 h3k_odd (Nat.mod_lt (2 * (3 * i + 2)) (Nat.pow_pos (by decide))) (m := 3 * i + 2)).mp rfl
        rw [Nat.mod_eq_of_lt h3i_lt] at this
        exact this.symm
      rw [hinv4_mod]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range N1, ∑ t : Fin 3, f (r + t.val * N1) := by
    intro f
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 3) _ => p.1 + p.2.val * N1) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_
      have : p.2.val < 3 := p.2.isLt
      rw [hN_eq]; nlinarith
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + t₁.val * N1) / N1 = (r₂ + t₂.val * N1) / N1 := congrArg (· / N1) heq
      have hmod : (r₁ + t₁.val * N1) % N1 = (r₂ + t₂.val * N1) % N1 := congrArg (· % N1) heq
      rw [Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod
      congr 1; exact Fin.ext hdiv
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlt_t : j / N1 < 3 := by rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % N1, ⟨j / N1, hlt_t⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hN1_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only
      rw [mul_comm (j / N1) N1, Nat.mod_add_div]
    · intro _ _; rfl
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2)) ⌊q / 2⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((4 * q_idx) % N1) * piOneMod (3 ^ k) (9 * q_idx + 2) ⌊(3 / 4 : ℚ) * q⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx
        rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_filter] at hi
        have hr1 : r1Idx k i = (4 * (i / 3)) % N1 := rfl
        rw [hr1, show 3 * i + 2 = 9 * (i / 3) + 2 by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2)) ⌊q / 2⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piOneOddMod (3 ^ k) (inv2Mod (3 ^ k) (3 * (r + t.val * N1) + 2)) ⌊q / 2⌋₊ := by
      intro r _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (4 * q_idx) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      exact mul_mod_eq_cancel (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hq₁ hq₂ heq
    · intro a ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨q_idx, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx
      rw [Finset.mem_range] at hq_idx
      let r := (4 * q_idx) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := 9 * q_idx + 2
      have ha_lt : a < 3 ^ k := by rw [h3k_eq, hN_eq]; omega
      have hfib := sum_piOneOddMod_fiber_eq hk ha_lt (by omega) (q / 2)
      let c0 := ((2 * a - 1) / 3) % N
      have h2a_div : (2 * a - 1) / 3 = 6 * q_idx + 1 := by dsimp [a]; omega
      have hrel : (2 * c0) % N = (3 * r + 2) % N := by
        let w := N1 * ((4 * q_idx) / N1)
        have h4q : 4 * q_idx = r + w := by dsimp [w]; exact (Nat.mod_add_div (4 * q_idx) N1).symm
        have h3w : 3 * w = N * ((4 * q_idx) / N1) := by dsimp [w]; rw [hN_eq]; ring
        have h2eq : 2 * (6 * q_idx + 1) = (3 * r + 2) + N * ((4 * q_idx) / N1) := by linarith
        calc (2 * c0) % N = (2 * (6 * q_idx + 1)) % N := by
              dsimp [c0]; rw [h2a_div, Nat.mul_mod_mod]
          _ = ((3 * r + 2) + N * ((4 * q_idx) / N1)) % N := by rw [h2eq]
          _ = (3 * r + 2) % N := Nat.add_mul_mod_self_left _ _ _
      rw [sum_inv2_triple_eq_fiber k r c0 ⌊q / 2⌋₊ hk hr_lt (Nat.mod_lt _ hN_pos) hrel]
      rw [hfib]
      exact Nat.mul_le_mul_left _ (piOneMod_mono (Nat.floor_mono (by linarith)))
    · exact fun r _ _ => Nat.zero_le _
  have hterm3 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piOneOddMod (3 ^ k) (3 * j + 2) ⌊q⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((2 * q_idx + 1) % N1) * piOneMod (3 ^ k) (9 * q_idx + 8) ⌊(3 / 2 : ℚ) * q⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx
        rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_filter] at hi
        have hr3 : r3Idx k i = (2 * (i / 3) + 1) % N1 := rfl
        rw [hr3, show 3 * i + 2 = 9 * (i / 3) + 8 by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piOneOddMod (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piOneOddMod (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ := by
      intro r _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (2 * q_idx + 1) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      have h2q : (2 * q₁) % N1 = (2 * q₂) % N1 := by
        by_cases hle : q₁ ≤ q₂
        · have hd : N1 ∣ 2 * (q₂ - q₁) := by
            have hsub : (2 * q₂ + 1) - (2 * q₁ + 1) = 2 * (q₂ - q₁) := by omega
            rw [← hsub]
            exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
          have : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt
            ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd)
            (by omega)
          rw [show q₂ = q₁ by omega]
        · have hd : N1 ∣ 2 * (q₁ - q₂) := by
            have hsub : (2 * q₁ + 1) - (2 * q₂ + 1) = 2 * (q₁ - q₂) := by omega
            rw [← hsub]
            exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
          have : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt
            ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd)
            (by omega)
          rw [show q₁ = q₂ by omega]
      exact mul_mod_eq_cancel (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) hq₁ hq₂ h2q
    · intro a ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨q_idx, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx
      rw [Finset.mem_range] at hq_idx
      let r := (2 * q_idx + 1) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := 9 * q_idx + 8
      have ha_lt : a < 3 ^ k := by rw [h3k_eq, hN_eq]; omega
      have hfib := sum_piOneOddMod_fiber_eq hk ha_lt (by omega) q
      have hc0_eq : ((2 * a - 1) / 3) % N = 3 * r + 2 := by
        have h2a_div : (2 * a - 1) / 3 = 3 * (2 * q_idx + 1) + 2 := by dsimp [a]; omega
        let w := N1 * ((2 * q_idx + 1) / N1)
        have h2q : 2 * q_idx + 1 = r + w := by dsimp [w]; exact (Nat.mod_add_div _ N1).symm
        have h3w : 3 * w = N * ((2 * q_idx + 1) / N1) := by dsimp [w]; rw [hN_eq]; ring
        have hsum_rel : 3 * (2 * q_idx + 1) + 2 = (3 * r + 2) + N * ((2 * q_idx + 1) / N1) := by linarith
        have h3r2 : 3 * r + 2 < N := by rw [hN_eq]; omega
        calc ((2 * a - 1) / 3) % N = ((3 * r + 2) + N * ((2 * q_idx + 1) / N1)) % N := by
              rw [h2a_div, hsum_rel]
          _ = (3 * r + 2) % N := Nat.add_mul_mod_self_left _ _ _
          _ = 3 * r + 2 := Nat.mod_eq_of_lt h3r2
      rw [hc0_eq] at hfib
      have hr_sum_eq :
          ∑ t : Fin 3, piOneOddMod (3 ^ k) (3 * (r + t.val * N1) + 2) ⌊q⌋₊ =
            piOneMod (3 ^ k) a ⌊(3 * q + 1) / 2⌋₊ := by
        rw [← hfib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show 3 * (r + t.val * N1) + 2 = (3 * r + 2) + t.val * N by rw [hN_eq]; ring]
      rw [hr_sum_eq]
      exact Nat.mul_le_mul_left _ (piOneMod_mono (Nat.floor_mono (by linarith)))
    · exact fun r _ _ => Nat.zero_le _
  rw [hterm1]
  exact Nat.add_le_add (Nat.add_le_add_left hterm2 _) hterm3

private theorem floor_mul_div_eq_nat (a b x : ℕ) (hb : 0 < b) :
    ⌊((a : ℚ) / (b : ℚ)) * (x : ℚ)⌋₊ = a * x / b := by
  have hb_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have hle : b * (a * x / b) ≤ a * x := Nat.mul_div_le (a * x) b
    have hle_q : (b : ℚ) * ((a * x / b : ℕ) : ℚ) ≤ (a : ℚ) * (x : ℚ) := by exact_mod_cast hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hb_q]
    linarith
  · have hmod_lt : (a * x) % b < b := Nat.mod_lt (a * x) hb
    have hdiv_mod := Nat.div_add_mod (a * x) b
    have hlt : a * x < b * (a * x / b + 1) := by linarith
    have hlt_q : (a : ℚ) * (x : ℚ) < (b : ℚ) * (((a * x / b + 1 : ℕ) : ℚ)) := by exact_mod_cast hlt
    push_cast at hlt_q ⊢
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb_q]
    linarith

/-- Explicit `mod 9` (`k = 2`) `2`-step weighted difference inequality. -/
theorem mod9_two_step_diff_ineq (c : ℕ → ℕ) (x : ℕ) :
    ∑ i ∈ Finset.range 3, c (next4Idx 2 i) * piOneMod 9 (3 * i + 2) (x / 4)
    + ∑ i ∈ Finset.range 3, (if i % 3 = 0 then min3Val 1 c (r1Idx 2 i) * piOneMod 9 (3 * i + 2) (3 * x / 4) else 0)
    + ∑ i ∈ Finset.range 3, (if i % 3 = 2 then min3Val 1 c (r3Idx 2 i) * piOneMod 9 (3 * i + 2) (3 * x / 2) else 0)
    ≤ ∑ i ∈ Finset.range 3, c i * piOneMod 9 (3 * i + 2) x := by
  have h := two_step_weighted_diff_ineq 2 (by decide) c (q := (x : ℚ)) (by positivity)
  have h1 : ⌊(x : ℚ) / 4⌋₊ = x / 4 := by
    have hq := floor_mul_div_eq_nat 1 4 x (by decide)
    rw [Nat.cast_one, one_div, inv_mul_eq_div, one_mul] at hq
    exact hq
  have h2 : ⌊(3 / 4 : ℚ) * (x : ℚ)⌋₊ = 3 * x / 4 := floor_mul_div_eq_nat 3 4 x (by decide)
  have h3 : ⌊(3 / 2 : ℚ) * (x : ℚ)⌋₊ = 3 * x / 2 := floor_mul_div_eq_nat 3 2 x (by decide)
  simpa [h1, h2, h3, Nat.floor_natCast] using h

/-- Explicit `mod 27` (`k = 3`) `2`-step weighted difference inequality. -/
theorem mod27_two_step_diff_ineq (c : ℕ → ℕ) (x : ℕ) :
    ∑ i ∈ Finset.range 9, c (next4Idx 3 i) * piOneMod 27 (3 * i + 2) (x / 4)
    + ∑ i ∈ Finset.range 9, (if i % 3 = 0 then min3Val 3 c (r1Idx 3 i) * piOneMod 27 (3 * i + 2) (3 * x / 4) else 0)
    + ∑ i ∈ Finset.range 9, (if i % 3 = 2 then min3Val 3 c (r3Idx 3 i) * piOneMod 27 (3 * i + 2) (3 * x / 2) else 0)
    ≤ ∑ i ∈ Finset.range 9, c i * piOneMod 27 (3 * i + 2) x := by
  have h := two_step_weighted_diff_ineq 3 (by decide) c (q := (x : ℚ)) (by positivity)
  have h1 : ⌊(x : ℚ) / 4⌋₊ = x / 4 := by
    have hq := floor_mul_div_eq_nat 1 4 x (by decide)
    rw [Nat.cast_one, one_div, inv_mul_eq_div, one_mul] at hq
    exact hq
  have h2 : ⌊(3 / 4 : ℚ) * (x : ℚ)⌋₊ = 3 * x / 4 := floor_mul_div_eq_nat 3 4 x (by decide)
  have h3 : ⌊(3 / 2 : ℚ) * (x : ℚ)⌋₊ = 3 * x / 2 := floor_mul_div_eq_nat 3 2 x (by decide)
  simpa [h1, h2, h3, Nat.floor_natCast] using h

end PredecessorFoundations

/-!
## 2. Pure-`ℚ`/`ℕ` Discrete-Mellin Engine (`KLTree`) & Unconditional Lower Bounds
-/

/-- MSB-first radix-3 tree storing `3^d` integer weights with `O(d)` kernel lookup. -/
inductive KLTree
  | l (v : ℕ)
  | n (t0 t1 t2 : KLTree)
  deriving Repr

/-- Depth-indexed lookup into a `KLTree`. -/
def KLTree.get : ℕ → KLTree → ℕ → ℕ
  | _, .l v, _ => v
  | 0, .n t0 _ _, _ => KLTree.get 0 t0 0
  | d + 1, .n t0 t1 t2, i =>
      let p := 3 ^ d
      if i < p then KLTree.get d t0 i
      else if i < 2 * p then KLTree.get d t1 (i - p)
      else KLTree.get d t2 (i - 2 * p)

/-- Structural pointwise 3-way minimum across three depth-`d1` subtrees. -/
def KLTree.zipMin3 : KLTree → KLTree → KLTree → KLTree
  | .l a, .l b, .l c => .l (min a (min b c))
  | .n a0 a1 a2, .n b0 b1 b2, .n c0 c1 c2 =>
      .n (zipMin3 a0 b0 c0) (zipMin3 a1 b1 c1) (zipMin3 a2 b2 c2)
  | t, _, _ => t

/-- Exact predicate checking the subtree `zipMin3` structural invariant. -/
def KLTree.checkZip : ℕ → KLTree → KLTree → KLTree → KLTree → Bool
  | 0, .l a, .l b, .l c, .l w => w == min a (min b c)
  | d + 1, .n a0 a1 a2, .n b0 b1 b2, .n c0 c1 c2, .n w0 w1 w2 =>
      checkZip d a0 b0 c0 w0 && checkZip d a1 b1 c1 w1 && checkZip d a2 b2 c2 w2
  | _, _, _, _, _ => false

/-- Linear-time boolean verifier for the `2`-step Krasikov–Lagarias difference inequality across subtrees. -/
def klCheckSub (n1 wl w4 w34 w32 cmx : ℕ) (ct wt : KLTree) (k d : ℕ) : ℕ → ℕ → KLTree → Bool
  | 0, idx, .l v =>
      let n := 3 * n1
      (1 ≤ v) && (v ≤ cmx) &&
      (wl * v + 1 ≤ w4 * KLTree.get d ct ((4 * idx + 2) % n) +
        (if idx % 3 == 0 then w34 * KLTree.get (d - 1) wt ((4 * (idx / 3)) % n1)
         else if idx % 3 == 2 then w32 * KLTree.get (d - 1) wt ((2 * (idx / 3) + 1) % n1)
         else 0))
  | s + 1, idx, .n t0 t1 t2 =>
      let step := 3 ^ s
      klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s idx t0 &&
      klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s (idx + step) t1 &&
      klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s (idx + 2 * step) t2
  | _, _, _ => false

/-- Pure-`ℕ` parameter bundle for the rational discrete-Mellin lower-bound engine. -/
structure KLParams where
  k : ℕ
  a : ℕ
  b : ℕ
  d4 : ℕ
  d34 : ℕ
  d32 : ℕ
  t0 : ℕ
  rhoN : ℕ
  rhoD : ℕ
  muN : ℕ
  muD : ℕ
  wl : ℕ
  w4 : ℕ
  w34 : ℕ
  w32 : ℕ
  cmx : ℕ

/-- Decidable certificate parameter check over pure `ℕ`. -/
def KLParams.ok (P : KLParams) : Bool :=
  (3 ≤ P.k) &&
  (0 < P.a) && (P.a < P.b) &&
  (0 < P.d4) && (0 < P.d34) && (0 < P.d32) && (1 ≤ P.t0) &&
  (0 < P.rhoD) && (P.rhoD < P.rhoN) &&
  (0 < P.muD) && (P.muD < P.muN) &&
  (0 < P.wl) && (1 ≤ P.cmx) &&
  (P.rhoN ^ P.a * P.muD ^ P.b ≤ P.muN ^ P.b * P.rhoD ^ P.a) &&
  (4 * P.rhoD ^ P.d4 ≤ P.rhoN ^ P.d4) &&
  (4 * P.rhoD ^ P.d34 ≤ 3 * P.rhoN ^ P.d34) &&
  (2 * P.rhoN ^ P.d32 ≤ 3 * P.rhoD ^ P.d32) &&
  (2 * P.rhoD ^ P.t0 ≤ P.rhoN ^ P.t0) &&
  (P.rhoN ^ P.t0 < 3 * P.rhoD ^ P.t0) &&
  (P.w4 * P.muN ^ P.d4 ≤ P.wl * P.muD ^ P.d4) &&
  (P.w34 * P.muN ^ P.d34 ≤ P.wl * P.muD ^ P.d34) &&
  (P.w32 * P.muD ^ P.d32 ≤ P.wl * P.muN ^ P.d32)

section DiscreteMellinEngine

open scoped Classical

theorem klTree_checkZip_sound (d : ℕ) (a b c w : KLTree)
    (h : KLTree.checkZip d a b c w = true) :
    ∀ r, r < 3 ^ d →
      KLTree.get d w r = min (KLTree.get d a r) (min (KLTree.get d b r) (KLTree.get d c r)) := by
  induction d generalizing a b c w with
  | zero =>
    cases a <;> cases b <;> cases c <;> cases w <;> simp [KLTree.checkZip] at h
    intro r _; subst h; rfl
  | succ d ih =>
    cases a <;> cases b <;> cases c <;> cases w <;> simp [KLTree.checkZip] at h
    rename_i a0 a1 a2 b0 b1 b2 c0 c1 c2 w0 w1 w2
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    intro r hr
    rw [pow_succ'] at hr
    dsimp only [KLTree.get]
    split_ifs with hr1 hr2
    · exact ih a0 b0 c0 w0 h0 r hr1
    · exact ih a1 b1 c1 w1 h1 (r - 3 ^ d) (by omega)
    · exact ih a2 b2 c2 w2 h2 (r - 2 * 3 ^ d) (by omega)

theorem klTree_root_zipMin3 (d1 : ℕ) (t0 t1 t2 wt : KLTree)
    (h : KLTree.checkZip d1 t0 t1 t2 wt = true) :
    ∀ r, r < 3 ^ d1 →
      KLTree.get d1 wt r =
        min (KLTree.get (d1 + 1) (.n t0 t1 t2) r)
          (min (KLTree.get (d1 + 1) (.n t0 t1 t2) (r + 3 ^ d1))
               (KLTree.get (d1 + 1) (.n t0 t1 t2) (r + 2 * 3 ^ d1))) := by
  intro r hr
  have h1 : KLTree.get (d1 + 1) (.n t0 t1 t2) r = KLTree.get d1 t0 r := by
    simp [KLTree.get, hr]
  have h2 : KLTree.get (d1 + 1) (.n t0 t1 t2) (r + 3 ^ d1) = KLTree.get d1 t1 r := by
    have hlt1 : ¬ (r + 3 ^ d1 < 3 ^ d1) := by omega
    have hlt2 : r + 3 ^ d1 < 2 * 3 ^ d1 := by omega
    simp [KLTree.get, hlt1, hlt2]
  have h3 : KLTree.get (d1 + 1) (.n t0 t1 t2) (r + 2 * 3 ^ d1) = KLTree.get d1 t2 r := by
    have hlt1 : ¬ (r + 2 * 3 ^ d1 < 3 ^ d1) := by omega
    have hlt2 : ¬ (r + 2 * 3 ^ d1 < 2 * 3 ^ d1) := by omega
    simp [KLTree.get, hlt1, hlt2]
  rw [h1, h2, h3]
  exact klTree_checkZip_sound d1 t0 t1 t2 wt h r hr

theorem klTree_checkZip_node {d : ℕ} {a0 a1 a2 b0 b1 b2 c0 c1 c2 w0 w1 w2 : KLTree}
    (h0 : KLTree.checkZip d a0 b0 c0 w0 = true)
    (h1 : KLTree.checkZip d a1 b1 c1 w1 = true)
    (h2 : KLTree.checkZip d a2 b2 c2 w2 = true) :
    KLTree.checkZip (d + 1) (.n a0 a1 a2) (.n b0 b1 b2) (.n c0 c1 c2) (.n w0 w1 w2) = true := by
  simp [KLTree.checkZip, h0, h1, h2]

theorem klCheckSub_node {n1 wl w4 w34 w32 cmx : ℕ} {ct wt : KLTree} {k d s idx : ℕ}
    {t0 t1 t2 : KLTree}
    (h0 : klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s idx t0 = true)
    (h1 : klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s (idx + 3 ^ s) t1 = true)
    (h2 : klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s (idx + 2 * 3 ^ s) t2 = true) :
    klCheckSub n1 wl w4 w34 w32 cmx ct wt k d (s + 1) idx (.n t0 t1 t2) = true := by
  simp [klCheckSub, h0, h1, h2]

theorem klCheckSub_sound (n1 wl w4 w34 w32 cmx : ℕ) (ct wt : KLTree) (k d s : ℕ) :
    ∀ idx sub, s ≤ d → idx + 3 ^ s ≤ 3 ^ d →
      (∀ i < 3 ^ s, KLTree.get s sub i = KLTree.get d ct (idx + i)) →
      klCheckSub n1 wl w4 w34 w32 cmx ct wt k d s idx sub = true →
      ∀ i, idx ≤ i → i < idx + 3 ^ s →
        1 ≤ KLTree.get d ct i ∧ KLTree.get d ct i ≤ cmx ∧
        wl * KLTree.get d ct i + 1 ≤
          w4 * KLTree.get d ct ((4 * i + 2) % (3 * n1)) +
          (if i % 3 = 0 then w34 * KLTree.get (d - 1) wt ((4 * (i / 3)) % n1)
           else if i % 3 = 2 then w32 * KLTree.get (d - 1) wt ((2 * (i / 3) + 1) % n1)
           else 0) := by
  induction s with
  | zero =>
    intro idx sub hs hbound heq hchk i hi1 hi2
    have hi_eq : idx = i := by omega
    subst hi_eq
    cases sub with
    | l v =>
      simp only [klCheckSub, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      have hv_eq : v = KLTree.get d ct idx := by
        simpa [KLTree.get] using heq 0 (by decide)
      rcases hchk with ⟨⟨h1, h2⟩, h3⟩
      rw [← hv_eq]
      exact ⟨h1, h2, h3⟩
    | n _ _ _ => simp [klCheckSub] at hchk
  | succ s ih =>
    intro idx sub hs hbound heq hchk i hi1 hi2
    cases sub with
    | l _ => simp [klCheckSub] at hchk
    | n t0 t1 t2 =>
      simp only [klCheckSub, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨h0, h1⟩, h2⟩
      rw [pow_succ'] at hbound hi2
      by_cases c1 : i < idx + 3 ^ s
      · refine ih idx t0 (by omega) (by omega) ?_ h0 i hi1 c1
        intro j hj
        have := heq j (by rw [pow_succ']; omega)
        simpa [KLTree.get, hj] using this
      · by_cases c2 : i < idx + 2 * 3 ^ s
        · refine ih (idx + 3 ^ s) t1 (by omega) (by omega) ?_ h1 i (by omega) (by omega)
          intro j hj
          have := heq (j + 3 ^ s) (by rw [pow_succ']; omega)
          have hn : ¬ (j + 3 ^ s < 3 ^ s) := by omega
          have hl : j + 3 ^ s < 2 * 3 ^ s := by omega
          have hget : KLTree.get (s + 1) (KLTree.n t0 t1 t2) (j + 3 ^ s) = KLTree.get s t1 j := by
            simp [KLTree.get, hn, hl]
          rw [← hget, this, show idx + 3 ^ s + j = idx + (j + 3 ^ s) by omega]
        · refine ih (idx + 2 * 3 ^ s) t2 (by omega) (by omega) ?_ h2 i (by omega) (by omega)
          intro j hj
          have := heq (j + 2 * 3 ^ s) (by rw [pow_succ']; omega)
          have hn1 : ¬ (j + 2 * 3 ^ s < 3 ^ s) := by omega
          have hn2 : ¬ (j + 2 * 3 ^ s < 2 * 3 ^ s) := by omega
          have hget : KLTree.get (s + 1) (KLTree.n t0 t1 t2) (j + 2 * 3 ^ s) = KLTree.get s t2 j := by
            simp [KLTree.get, hn1, hn2]
          rw [← hget, this, show idx + 2 * 3 ^ s + j = idx + (j + 2 * 3 ^ s) by omega]

private theorem rat_pow_ge_one_add_mul {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
    nlinarith

private theorem exists_grid_bracket {rho : ℚ} (hrho : 1 < rho) {t0 X : ℕ}
    (hX : 3 ≤ X) (ht0_lt : rho ^ t0 < 3) :
    ∃ N : ℕ, t0 ≤ N ∧ rho ^ N ≤ (X : ℚ) ∧ (X : ℚ) < rho ^ (N + 1) := by
  have hex : ∃ M : ℕ, (X : ℚ) < rho ^ M := by
    let K := Nat.ceil ((X : ℚ) / (rho - 1)) + 1
    refine ⟨K, ?_⟩
    have hK_le : (X : ℚ) / (rho - 1) ≤ (K : ℚ) - 1 := by
      have : (X : ℚ) / (rho - 1) ≤ ↑(Nat.ceil ((X : ℚ) / (rho - 1))) := Nat.le_ceil _
      push_cast [K]
      linarith
    have hmul : (X : ℚ) ≤ ((K : ℚ) - 1) * (rho - 1) :=
      (div_le_iff₀ (by linarith : 0 < rho - 1)).mp hK_le
    have hbern := rat_pow_ge_one_add_mul (le_of_lt hrho) K
    nlinarith
  let M := Nat.find hex
  have hM : (X : ℚ) < rho ^ M := Nat.find_spec hex
  have hM_pos : 0 < M := by
    by_contra hm0
    have hz : M = 0 := by omega
    rw [hz, pow_zero] at hM
    have : (3 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX
    linarith
  let N := M - 1
  have hM_eq : M = N + 1 := by omega
  have hN_le : rho ^ N ≤ (X : ℚ) := by
    by_contra hnot
    exact Nat.find_min hex (show N < M by omega) (lt_of_not_ge hnot)
  have ht0_le : t0 ≤ N := by
    by_contra hnot
    have hpow : rho ^ (N + 1) ≤ rho ^ t0 := pow_le_pow_right₀ (le_of_lt hrho) (by omega)
    have hX3 : (3 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX
    linarith [hM_eq ▸ hM]
  exact ⟨N, ht0_le, hN_le, hM_eq ▸ hM⟩

private theorem mellin_backward_shift_ge (f : ℚ → ℕ) (hf_mono : ∀ {a b : ℚ}, a ≤ b → f a ≤ f b)
    (rho mu alpha : ℚ) (hrho : 1 ≤ rho) (hmu : 1 ≤ mu) (_halpha : 0 ≤ alpha)
    (d N : ℕ) (hstep : 1 ≤ alpha * rho ^ d) :
    (mu⁻¹) ^ d * (∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ))
      - (d : ℚ) * (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) ≤
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (alpha * rho ^ t) : ℚ) := by
  have hmu_pos : 0 < mu := by linarith
  have hmu_inv_nn : 0 ≤ mu⁻¹ := by positivity
  have hmu_inv_le1 : mu⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmu
  have hkeep :
      (mu⁻¹) ^ d * ∑ u ∈ Finset.range (N + 1 - d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) ≤
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (alpha * rho ^ t) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun u => u + d) ?_ ?_ ?_ ?_
    · intro u₁ _ u₂ _ heq; exact Nat.add_right_cancel heq
    · intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨v, hv, rfl⟩
      rw [Finset.mem_range] at hv ⊢; omega
    · intro u hu
      rw [Finset.mem_range] at hu
      rw [← mul_assoc, ← pow_add, add_comm d u]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmu_inv_nn _)
      have harg : rho ^ u ≤ alpha * rho ^ (u + d) := by
        rw [pow_add, ← mul_assoc, mul_comm alpha (rho ^ u), mul_assoc]
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) u) hstep
      exact_mod_cast hf_mono harg
    · intro t _ _
      exact mul_nonneg (pow_nonneg hmu_inv_nn _) (Nat.cast_nonneg _)
  have hsplit_full :
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) =
        (∑ u ∈ Finset.range (N + 1 - d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) +
        ∑ u ∈ Finset.Ico (N + 1 - d) (N + 1), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : N + 1 - d ≤ N + 1)).symm
  have htail :
      (mu⁻¹) ^ d * ∑ u ∈ Finset.Ico (N + 1 - d) (N + 1), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) ≤
        (d : ℚ) * (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ u ∈ Finset.Ico (N + 1 - d) (N + 1),
        (mu⁻¹) ^ d * ((mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) ≤ (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      rw [← mul_assoc, ← pow_add]
      have hpow_le : (mu⁻¹) ^ (d + u) ≤ (mu⁻¹) ^ N :=
        pow_le_pow_of_le_one hmu_inv_nn hmu_inv_le1 (by omega)
      have hf_le : (f (rho ^ u) : ℚ) ≤ (f (rho ^ N) : ℚ) :=
        by exact_mod_cast hf_mono (pow_le_pow_right₀ hrho (by omega))
      exact mul_le_mul hpow_le hf_le (Nat.cast_nonneg _) (pow_nonneg hmu_inv_nn _)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum_le
    have hcard : ((N + 1 - (N + 1 - d) : ℕ) : ℚ) ≤ (d : ℚ) := by
      exact_mod_cast (by omega : N + 1 - (N + 1 - d) ≤ d)
    have hnn : 0 ≤ (mu⁻¹) ^ N * (f (rho ^ N) : ℚ) :=
      mul_nonneg (pow_nonneg hmu_inv_nn _) (Nat.cast_nonneg _)
    exact le_trans hsum_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard hnn)
  rw [hsplit_full, mul_add]
  linarith

private theorem mellin_forward_shift_ge (f : ℚ → ℕ) (hf_mono : ∀ {a b : ℚ}, a ≤ b → f a ≤ f b)
    (hf_vanish : ∀ {y : ℚ}, y < 2 → f y = 0)
    (rho mu : ℚ) (hrho : 1 < rho) (hmu : 0 < mu)
    (d N : ℕ) (hd_lt2 : rho ^ d < 2) (hstep : rho ^ d ≤ 3 / 2) :
    mu ^ d * (∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) ≤
      ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f ((3 / 2 : ℚ) * rho ^ t) : ℚ) := by
  have hzero : ∀ u ∈ Finset.range d, (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) = 0 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hlt : rho ^ u < 2 := lt_of_le_of_lt (pow_le_pow_right₀ (le_of_lt hrho) (le_of_lt hu)) hd_lt2
    rw [hf_vanish hlt, Nat.cast_zero, mul_zero]
  have hshift_eq :
      mu ^ d * ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) ≤
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ (t + d)) : ℚ) := by
    have hsplit : ∑ u ∈ Finset.range (N + 1 + d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) =
        (∑ u ∈ Finset.range d, (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) +
        ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ (t + d)) : ℚ) := by
      have h1 := Finset.sum_range_add_sum_Ico (fun u => (mu⁻¹) ^ u * (f (rho ^ u) : ℚ)) (by omega : d ≤ N + 1 + d)
      rw [← h1]
      congr 1
      refine Finset.sum_bij (fun u _ => u - d) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_Ico] at hu₁ hu₂; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨t + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [Finset.mem_Ico] at hu; rw [show u - d + d = u by omega]
    have hle_ext : ∑ t ∈ Finset.range (N + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) ≤
        ∑ u ∈ Finset.range (N + 1 + d), (mu⁻¹) ^ u * (f (rho ^ u) : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
      intro u _ _; exact mul_nonneg (pow_nonneg (by positivity) u) (Nat.cast_nonneg _)
    rw [hsplit, Finset.sum_eq_zero hzero, zero_add] at hle_ext
    have hmul := mul_le_mul_of_nonneg_left hle_ext (pow_nonneg (le_of_lt hmu) d)
    refine le_trans hmul ?_
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun t _ => ?_)
    have hcancel : mu ^ d * (mu⁻¹) ^ (t + d) = (mu⁻¹) ^ t := by
      rw [pow_add, ← mul_assoc, mul_comm (mu ^ d) ((mu⁻¹) ^ t), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (ne_of_gt hmu), one_pow, mul_one]
    rw [← mul_assoc, hcancel]
  refine le_trans hshift_eq (Finset.sum_le_sum fun t _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
  have harg : rho ^ (t + d) ≤ (3 / 2 : ℚ) * rho ^ t := by
    rw [pow_add, mul_comm (rho ^ t) (rho ^ d)]
    exact mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) t)
  exact_mod_cast hf_mono harg

private theorem mellin_base_case (P : KLParams)
    (_ht0 : 1 ≤ P.t0) (hd4 : 0 < P.d4) (hwl_pos : 0 < P.wl) (hcmx : 1 ≤ P.cmx)
    (hrho_lt : P.rhoD < P.rhoN) (hrhoD : 0 < P.rhoD) (hmu_lt : P.muD < P.muN) (hmuD : 0 < P.muD)
    {X : ℕ} (hX1 : 1 ≤ X) (hX3 : X < 3) :
    X ^ P.a ≤ (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b := by
  have hX_le_rhoN : X ≤ P.rhoN := by omega
  have hX_pow : X ^ P.a ≤ P.rhoN ^ P.a := Nat.pow_le_pow_left hX_le_rhoN P.a
  have hK_pos : 1 ≤ (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
      (Nat.pow_pos (by omega)))
  have hpi_pow : 1 ≤ (piOne X) ^ P.b := Nat.one_le_pow P.b (piOne X) (piOne_pos hX1)
  have hprod : 1 ≤ (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b * (piOne X) ^ P.b :=
    Nat.mul_pos hK_pos hpi_pow
  calc X ^ P.a ≤ P.rhoN ^ P.a * 1 := (Nat.mul_one _).symm ▸ hX_pow
    _ ≤ P.rhoN ^ P.a * ((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b * (piOne X) ^ P.b) :=
        Nat.mul_le_mul_left _ hprod
    _ = (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b := by ring

private theorem mellin_finish_nat_pow (P : KLParams) {rho mu : ℚ}
    (hrhoD_pos : 0 < P.rhoD) (hmuD_pos : 0 < P.muD) (hmu_pos : 0 < mu) (hrho_nn : 0 ≤ rho)
    (hwl_pos : 0 < P.wl) (hmu_def : mu = (P.muN : ℚ) / (P.muD : ℚ)) (hrho_def : rho = (P.rhoN : ℚ) / (P.rhoD : ℚ))
    (hrho_exp_le : rho ^ P.a ≤ mu ^ P.b)
    {M X : ℕ} (hM_lt : (X : ℚ) < rho ^ (M + 1))
    (hmain_q : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X) :
    X ^ P.a ≤ (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b := by
  have hmuM_pos : 0 < mu ^ M := pow_pos hmu_pos M
  have hmut0_pos : 0 < mu ^ P.t0 := pow_pos hmu_pos P.t0
  have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
  have hmuM_le : mu ^ M ≤ (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * (P.cmx : ℚ) * mu ^ P.t0 * (piOne X : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hmain_q
      (mul_nonneg (le_of_lt hwl_q) (mul_nonneg (le_of_lt hmuM_pos) (le_of_lt hmut0_pos)))
    have hcancel_l : (P.wl : ℚ) * (mu ^ M * mu ^ P.t0) * ((1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0) = mu ^ M := by
      have hw_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hmt_ne : mu ^ P.t0 ≠ 0 := ne_of_gt hmut0_pos
      calc (P.wl : ℚ) * (mu ^ M * mu ^ P.t0) * ((1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0)
          = ((P.wl : ℚ) * (1 / P.wl)) * (mu ^ P.t0 * (mu⁻¹) ^ P.t0) * mu ^ M := by ring
        _ = 1 * 1 * mu ^ M := by
            rw [mul_one_div_cancel hw_ne, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hmu_pos), one_pow]
        _ = mu ^ M := by ring
    have hcancel_r : (P.wl : ℚ) * (mu ^ M * mu ^ P.t0) * (((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X) =
        (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X := by
      calc (P.wl : ℚ) * (mu ^ M * mu ^ P.t0) * (((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X)
          = ((P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X) * (mu ^ M * (mu⁻¹) ^ M) := by ring
        _ = ((P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X) * 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hmu_pos), one_pow]
        _ = (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X := mul_one _
    rw [hcancel_l, hcancel_r] at hmul
    exact hmul
  have hmut0_le : mu ^ P.t0 ≤ (P.muN : ℚ) ^ P.t0 := by
    rw [hmu_def, div_pow]
    exact div_le_self (pow_nonneg (by positivity) P.t0) (one_le_pow₀ (by exact_mod_cast hmuD_pos))
  have hmuM_le2 : mu ^ M ≤ ((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0 : ℕ) : ℚ) * (piOne X : ℚ) := by
    refine le_trans hmuM_le ?_
    push_cast
    have : (P.wl : ℚ) * ((P.d4 : ℚ) + P.d34) * P.cmx * mu ^ P.t0 * piOne X ≤
        (P.wl : ℚ) * ((P.d4 : ℚ) + P.d34) * P.cmx * (P.muN : ℚ) ^ P.t0 * piOne X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmut0_le (by positivity)) (Nat.cast_nonneg _)
    simpa [mul_assoc] using this
  have hpow_b : (mu ^ P.b) ^ M ≤ ((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0 : ℕ) : ℚ) ^ P.b * (piOne X : ℚ) ^ P.b := by
    rw [← pow_mul, mul_comm P.b M, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (le_of_lt hmu_pos) M) hmuM_le2 P.b
  have hX_pow_q : (X : ℚ) ^ P.a ≤ ((P.rhoN : ℚ) ^ P.a) * (rho ^ P.a) ^ M := by
    have hrho_le_N : rho ^ (M + 1) ≤ (P.rhoN : ℚ) * rho ^ M := by
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho_nn M)
      rw [hrho_def]; exact div_le_self (by positivity) (by exact_mod_cast hrhoD_pos)
    have hXa := pow_le_pow_left₀ (Nat.cast_nonneg X) (le_trans (le_of_lt hM_lt) hrho_le_N) P.a
    rw [mul_pow, ← pow_mul, mul_comm M P.a, pow_mul] at hXa
    exact hXa
  have hmid : (rho ^ P.a) ^ M ≤ (mu ^ P.b) ^ M :=
    pow_le_pow_left₀ (pow_nonneg hrho_nn P.a) hrho_exp_le M
  have h1 : (X : ℚ) ^ P.a ≤ ((P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b * (piOne X) ^ P.b : ℕ) : ℚ) := by
    have hle := le_trans hX_pow_q (mul_le_mul_of_nonneg_left (le_trans hmid hpow_b) (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hle
  exact_mod_cast h1

private theorem mellin_diff_sum_step (P : KLParams) (hk2 : 2 ≤ P.k) (c : ℕ → ℕ)
    {rho mu : ℚ} (hrho_gt1 : 1 < rho) (hmu_gt1 : 1 < mu)
    (hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ P.d4)
    (hstep_d34 : 1 ≤ (3 / 4 : ℚ) * rho ^ P.d34)
    (hstep_d32 : rho ^ P.d32 ≤ 3 / 2)
    (hd32_lt2 : rho ^ P.d32 < 2)
    (hw4_q : (P.w4 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d4)
    (hw34_q : (P.w34 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d34)
    (hw32_q : (P.w32 : ℚ) / P.wl ≤ mu ^ P.d32)
    (M : ℕ) :
    let N := 3 ^ (P.k - 1)
    let N1 := 3 ^ (P.k - 2)
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ)
    ∑ i ∈ Finset.range N,
      (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
        (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i)
         else if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i)
         else 0) - c i) * S i)
    ≤ (mu⁻¹) ^ M * ∑ i ∈ Finset.range N,
        ((P.d4 : ℚ) * c (next4Idx P.k i) + (if i % 3 = 0 then (P.d34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0)) *
          (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
  intro N N1 S
  have hS_nn : ∀ i, 0 ≤ S i := fun i =>
    Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
  have hmono_mod : ∀ i (a b : ℚ), a ≤ b → piOneMod (3 ^ P.k) (3 * i + 2) ⌊a⌋₊ ≤ piOneMod (3 ^ P.k) (3 * i + 2) ⌊b⌋₊ :=
    fun i a b hab => piOneMod_mono (Nat.floor_mono hab)
  have hvanish_mod : ∀ i (y : ℚ), y < 2 → piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊ = 0 := by
    intro i y hy
    by_cases hy0 : y ≤ 0
    · rw [Nat.floor_of_nonpos hy0]; exact piOneMod_zero_of_lt (by omega)
    · exact piOneMod_zero_of_lt (by have : ⌊y⌋₊ < 2 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hy0))).mpr hy; omega)
  have hineq_t : ∀ t ∈ Finset.range (M + 1),
      (mu⁻¹) ^ t * ((∑ i ∈ Finset.range N,
          (c (next4Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N,
          (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0))
        + (∑ i ∈ Finset.range N,
          (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)))
      ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) := by
    intro t _
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
    have hnat := two_step_weighted_diff_ineq P.k hk2 c (q := rho ^ t) (pow_nonneg (by linarith) t)
    have hq : ((∑ i ∈ Finset.range N, c (next4Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊
        + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ else 0)
        + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ else 0) : ℕ) : ℚ)
      ≤ ((∑ i ∈ Finset.range N, c i * piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    exact hq
  have hsum_t := Finset.sum_le_sum hineq_t
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
  have hswap1 :
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊ : ℚ) =
        ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (1 / 4 : ℚ) * rho ^ t = rho ^ t / 4 by ring]; ring
  have hswap2 :
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun t _ => by ring
    · simp
  have hswap3 :
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun t _ => by ring
    · simp
  have hswap_rhs :
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) =
        ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [hswap1, hswap2, hswap3, hswap_rhs] at hsum_t
  have hb1 : ∀ i ∈ Finset.range N,
      ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) * (c (next4Idx P.k i) : ℚ) ≤
        (c (next4Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
    intro i hi
    rw [mul_comm _ (c (next4Idx P.k i) : ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsh := mellin_backward_shift_ge (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
      (fun h => hmono_mod i _ _ h) rho mu (1 / 4) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) P.d4 M hstep_d4
    have hmul_w : (P.w4 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
    linarith
  have hb2 : ∀ i ∈ Finset.range N,
      (if i % 3 = 0 then ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) * (min3Val N1 c (r1Idx P.k i) : ℚ) else 0) ≤
        (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
    intro i hi
    split_ifs
    · rw [mul_comm _ (min3Val N1 c (r1Idx P.k i) : ℚ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (3 / 4) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) P.d34 M hstep_d34
      have hmul_w : (P.w34 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
      linarith
    · exact le_rfl
  have hb3 : ∀ i ∈ Finset.range N,
      (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * (min3Val N1 c (r3Idx P.k i) : ℚ) * S i else 0) ≤
        (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
    intro i hi
    split_ifs
    · rw [mul_comm ((P.w32 : ℚ) / P.wl) _, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_forward_shift_ge (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) (fun h => hvanish_mod i _ h) rho mu hrho_gt1 (by linarith) P.d32 M hd32_lt2 hstep_d32
      have hmul_w : (P.w32 : ℚ) / P.wl * S i ≤ mu ^ P.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
      exact le_trans hmul_w hsh
    · exact le_rfl
  have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hb1) (Finset.sum_le_sum hb2)) (Finset.sum_le_sum hb3)) hsum_t
  have hrearr :
      ∑ i ∈ Finset.range N,
          (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i)
             else if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i)
             else 0) - c i) * S i)
      = ((∑ i ∈ Finset.range N, ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) * (c (next4Idx P.k i) : ℚ))
        + (∑ i ∈ Finset.range N, (if i % 3 = 0 then ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) * (min3Val N1 c (r1Idx P.k i) : ℚ) else 0))
        + (∑ i ∈ Finset.range N, (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * (min3Val N1 c (r3Idx P.k i) : ℚ) * S i else 0))
        - (∑ i ∈ Finset.range N, (c i : ℚ) * S i))
        + (mu⁻¹) ^ M * ∑ i ∈ Finset.range N, ((P.d4 : ℚ) * c (next4Idx P.k i) + (if i % 3 = 0 then (P.d34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0)) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc0 : i % 3 = 0
    · simp [hc0]; ring
    · by_cases hc2 : i % 3 = 2
      · simp [hc2]; ring
      · simp [hc0, hc2]; ring
  rw [hrearr]
  linarith

/-- **Pure-`ℕ`/`ℚ` Discrete-Mellin Lower Bound Theorem**:
Given verified parameters `P : KLParams` (`P.ok = true`) and trees `(ct, wt)`, unconditionally proves
`X ^ P.a ≤ C * (piOne X) ^ P.b` in pure `ℕ` for every `X ≥ 1` (`0` `Real` inside the proof). -/
theorem piOne_pow_lower_bound_of_cert (P : KLParams) (ct wt : KLTree)
    (hok : P.ok = true)
    (hzip : ∀ r, r < 3 ^ (P.k - 2) →
      KLTree.get (P.k - 2) wt r =
        min (KLTree.get (P.k - 1) ct r)
          (min (KLTree.get (P.k - 1) ct (r + 3 ^ (P.k - 2)))
               (KLTree.get (P.k - 1) ct (r + 2 * 3 ^ (P.k - 2)))))
    (hsub : ∀ i, i < 3 ^ (P.k - 1) →
      1 ≤ KLTree.get (P.k - 1) ct i ∧
      KLTree.get (P.k - 1) ct i ≤ P.cmx ∧
      P.wl * KLTree.get (P.k - 1) ct i + 1 ≤
        P.w4 * KLTree.get (P.k - 1) ct ((4 * i + 2) % 3 ^ (P.k - 1)) +
        (if i % 3 = 0 then P.w34 * KLTree.get (P.k - 2) wt ((4 * (i / 3)) % 3 ^ (P.k - 2))
         else if i % 3 = 2 then P.w32 * KLTree.get (P.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (P.k - 2))
         else 0)) :
    ∀ X : ℕ, 1 ≤ X →
      X ^ P.a ≤ (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b := by
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (P.rhoN : ℚ) / (P.rhoD : ℚ)
  let mu : ℚ := (P.muN : ℚ) / (P.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (P.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (P.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hrho_exp_le : rho ^ P.a ≤ mu ^ P.b := by
    dsimp [rho, mu]
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q P.a) (pow_pos hmuD_q P.b)]
    exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ P.d4 := by
    dsimp [rho]
    rw [one_div, div_pow, inv_mul_eq_div, div_div, one_le_div (by positivity)]
    have hq : 4 * (P.rhoD : ℚ) ^ P.d4 ≤ (P.rhoN : ℚ) ^ P.d4 := by exact_mod_cast h_d4
    linarith
  have hstep_d34 : 1 ≤ (3 / 4 : ℚ) * rho ^ P.d34 := by
    dsimp [rho]
    rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast h_d34
  have hstep_d32 : rho ^ P.d32 ≤ 3 / 2 := by
    dsimp [rho]
    rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q P.d32) (by positivity)]
    have hq : 2 * (P.rhoN : ℚ) ^ P.d32 ≤ 3 * (P.rhoD : ℚ) ^ P.d32 := by exact_mod_cast h_d32
    linarith
  have ht0_ge2_q : 2 ≤ rho ^ P.t0 := by
    dsimp [rho]
    rw [div_pow, le_div_iff₀ (pow_pos hrhoD_q P.t0)]
    exact_mod_cast h_t0_ge2
  have ht0_lt3_q : rho ^ P.t0 < 3 := by
    dsimp [rho]
    rw [div_pow, div_lt_iff₀ (pow_pos hrhoD_q P.t0)]
    exact_mod_cast h_t0_lt3
  have hd32_lt2 : rho ^ P.d32 < 2 := lt_of_le_of_lt hstep_d32 (by norm_num)
  have hw4_q : (P.w4 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d4 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q P.d4)]
    have hq : (P.w4 : ℚ) * P.muN ^ P.d4 ≤ P.wl * P.muD ^ P.d4 := by exact_mod_cast hw4
    linarith
  have hw34_q : (P.w34 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d34 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    have hmn_q : (0 : ℚ) < P.muN := by exact_mod_cast (show 0 < P.muN by omega)
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmn_q P.d34)]
    have hq : (P.w34 : ℚ) * P.muN ^ P.d34 ≤ P.wl * P.muD ^ P.d34 := by exact_mod_cast hw34
    linarith
  have hw32_q : (P.w32 : ℚ) / P.wl ≤ mu ^ P.d32 := by
    have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q P.d32)]
    have hq : (P.w32 : ℚ) * P.muD ^ P.d32 ≤ P.wl * P.muN ^ P.d32 := by exact_mod_cast hw32
    linarith
  let N := 3 ^ (P.k - 1)
  let N1 := 3 ^ (P.k - 2)
  have hk2 : 2 ≤ P.k := by omega
  let c : ℕ → ℕ := fun i => KLTree.get (P.k - 1) ct i
  intro X hX1
  by_cases hX3 : X < 3
  · exact mellin_base_case P ht0 hd4 hwl_pos hcmx hrho_lt hrhoD_pos hmu_lt hmuD_pos hX1 hX3
  · have hX_ge3 : 3 ≤ X := by omega
    rcases exists_grid_bracket hrho_gt1 hX_ge3 ht0_lt3_q with ⟨M, hM_ge_t0, hM_le, hM_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hcoeff_comb := mellin_diff_sum_step P hk2 c hrho_gt1 hmu_gt1 hstep_d4 hstep_d34 hstep_d32 hd32_lt2
      hw4_q hw34_q hw32_q M
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / (P.wl : ℚ) * S i ≤
          ((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i)
             else if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i)
             else 0) - c i) * S i := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsub_i := (hsub i hi).2.2
      have hwl_q : (0 : ℚ) < P.wl := by exact_mod_cast hwl_pos
      have hsub_nat : P.wl * c i + 1 ≤ P.w4 * c (next4Idx P.k i) +
          (if i % 3 = 0 then P.w34 * min3Val N1 c (r1Idx P.k i)
           else if i % 3 = 2 then P.w32 * min3Val N1 c (r3Idx P.k i)
           else 0) := by
        dsimp [c, N, N1, min3Val, r1Idx, r3Idx, next4Idx]
        have hz1 := hzip ((4 * (i / 3)) % 3 ^ (P.k - 2)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        have hz3 := hzip ((2 * (i / 3) + 1) % 3 ^ (P.k - 2)) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        rw [← hz1, ← hz3]
        exact hsub_i
      have hsub_q : (P.wl : ℚ) * c i + 1 ≤ P.w4 * c (next4Idx P.k i) +
          (if i % 3 = 0 then (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i)
           else if i % 3 = 2 then (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i)
           else 0) := by
        split_ifs at hsub_nat ⊢ <;> exact_mod_cast hsub_nat
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hc_l : ((P.wl : ℚ) * c i + 1) / P.wl = (c i : ℚ) + 1 / P.wl := by
        rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hc_l] at hdiv
      split_ifs at hdiv ⊢
      · have : (P.w4 * (c (next4Idx P.k i) : ℚ) + P.w34 * min3Val N1 c (r1Idx P.k i)) / P.wl =
            (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) + (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) := by ring
        linarith
      · have : (P.w4 * (c (next4Idx P.k i) : ℚ) + P.w32 * min3Val N1 c (r3Idx P.k i)) / P.wl =
            (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) + (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) := by ring
        linarith
      · have : (P.w4 * (c (next4Idx P.k i) : ℚ) + 0) / P.wl = (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) := by ring
        linarith
    have hcoeff_ub :
        (mu⁻¹) ^ M * ∑ i ∈ Finset.range N,
          ((P.d4 : ℚ) * c (next4Idx P.k i) + (if i % 3 = 0 then (P.d34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0)) *
            (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)
        ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * (P.cmx : ℚ) * (mu⁻¹) ^ M * (piOne X : ℚ) := by
      have hc_le_cmx : ∀ j, j < N → c j ≤ P.cmx := fun j hj => (hsub j hj).2.1
      have hmin_le_cmx : ∀ r, r < N1 → min3Val N1 c r ≤ P.cmx := fun r hr => by
        refine le_trans (min_le_left _ _) (hc_le_cmx r (by
          have : N = 3 * N1 := by dsimp [N, N1]; rw [← pow_succ']; congr 1; omega
          omega))
      have hsum_term :
          ∑ i ∈ Finset.range N,
            ((P.d4 : ℚ) * c (next4Idx P.k i) + (if i % 3 = 0 then (P.d34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0)) *
              (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)
          ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * (P.cmx : ℚ) *
              ∑ i ∈ Finset.range N, (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h1q : (c (next4Idx P.k i) : ℚ) ≤ (P.cmx : ℚ) := by
          exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        have h2q : (min3Val N1 c (r1Idx P.k i) : ℚ) ≤ (P.cmx : ℚ) := by
          exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        push_cast
        split_ifs
        · nlinarith [show (0 : ℚ) ≤ P.d4 from Nat.cast_nonneg _, show (0 : ℚ) ≤ P.d34 from Nat.cast_nonneg _]
        · nlinarith [show (0 : ℚ) ≤ P.d4 from Nat.cast_nonneg _, show (0 : ℚ) ≤ P.d34 from Nat.cast_nonneg _,
            show (0 : ℚ) ≤ P.cmx from Nat.cast_nonneg _]
      have hsum_pi : ∑ i ∈ Finset.range N, piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ ≤ piOne X := by
        have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
            (fun i => (Finset.Icc 1 ⌊rho ^ M⌋₊).filter (fun n => n % 3 ^ P.k = 3 * i + 2 ∧ ReachesOne n)) := by
          intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (by omega)
        have hcard_le : ∑ i ∈ Finset.range N, piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ ≤ piOne ⌊rho ^ M⌋₊ := by
          unfold piOneMod piOne
          rw [← Finset.card_biUnion hdisj_i]
          apply Finset.card_le_card
          intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
          simp only [Finset.mem_filter] at hni ⊢; exact ⟨hni.1, hni.2.2⟩
        have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by
          rw [← Nat.floor_natCast (R := ℚ) X]
          exact Nat.floor_mono hM_le
        exact le_trans hcard_le (piOne_mono hfl_le)
      have hsum_pi_q : ∑ i ∈ Finset.range N, (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) ≤ (piOne X : ℚ) := by
        exact_mod_cast hsum_pi
      have hmul_le := mul_le_mul_of_nonneg_left (le_trans hsum_term (mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)))
        (pow_nonneg (by positivity : 0 ≤ mu⁻¹) M)
      exact le_trans hmul_le (le_of_eq (by ring))
    have hS0_lb : (mu⁻¹) ^ P.t0 ≤ S 0 := by
      have ht0_mem : P.t0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ P.t0 * (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) ≤ S 0 := by
        dsimp only [S]
        rw [show 3 * 0 + 2 = 2 by decide]
        exact Finset.single_le_sum
          (f := fun t => (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) 2 ⌊rho ^ t⌋₊ : ℚ))
          (fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)) ht0_mem
      have hpi2 : 1 ≤ piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ :=
        piOneMod_two_pos (by omega) ((Nat.le_floor_iff (pow_nonneg (by linarith) P.t0)).mpr ht0_ge2_q)
      have hpi2_q : (1 : ℚ) ≤ (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) := by exact_mod_cast hpi2
      calc (mu⁻¹) ^ P.t0 = (mu⁻¹) ^ P.t0 * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ P.t0 * (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi2_q (pow_nonneg (by positivity) P.t0)
        _ ≤ S 0 := hterm_le
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.pow_pos (by decide))
    have hS_sum_lb : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i :=
      le_trans (mul_le_mul_of_nonneg_left hS0_lb (by positivity))
        (Finset.single_le_sum (fun i _ => mul_nonneg (by positivity) (hS_nn i)) h0_mem)
    have hmain_q := le_trans hS_sum_lb (le_trans (Finset.sum_le_sum hcoeff_ge) (le_trans hcoeff_comb hcoeff_ub))
    exact mellin_finish_nat_pow P hrhoD_pos hmuD_pos (by linarith) (by linarith) hwl_pos rfl rfl
      hrho_exp_le hM_lt hmain_q

/-- Convert a pure-`ℕ` polynomial bound `X ^ a ≤ C * (piOne X) ^ b` into a `Real.rpow` lower bound. -/
theorem rpow_lower_bound_of_nat_pow_le {a b C : ℕ} (hb : 0 < b) (hC : 0 < C)
    (h : ∀ X : ℕ, 1 ≤ X → X ^ a ≤ C * (piOne X) ^ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ (piOne X : ℝ) := by
  let c : ℝ := (C : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨c, Real.rpow_pos_of_pos hC_pos _, fun X hX => ?_⟩
  have hR : (X : ℝ) ^ a ≤ (C : ℝ) * (piOne X : ℝ) ^ b := by exact_mod_cast h X hX
  have hc_pow : (c * (X : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b ≤ (piOne X : ℝ) ^ b := by
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (Nat.cast_nonneg X), div_mul_cancel₀ _ (ne_of_gt hb_pos), Real.rpow_natCast,
      ← Real.rpow_natCast c b]
    dsimp [c]
    rw [← Real.rpow_mul (le_of_lt hC_pos), show (-(1 : ℝ) / (b : ℝ)) * (b : ℝ) = -1 by
        field_simp [ne_of_gt hb_pos],
      Real.rpow_neg_one, inv_mul_le_iff₀ hC_pos]
    exact hR
  exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hb) (Nat.cast_nonneg _) hc_pow

end DiscreteMellinEngine


section Certificates


private theorem cert_nat_of_root_chk (P : KLParams) (ct wt : KLTree) {d n1 : ℕ}
    (hok : P.ok = true)
    (hzip : ∀ r, r < 3 ^ (P.k - 2) →
      KLTree.get (P.k - 2) wt r =
        min (KLTree.get (P.k - 1) ct r)
          (min (KLTree.get (P.k - 1) ct (r + 3 ^ (P.k - 2)))
               (KLTree.get (P.k - 1) ct (r + 2 * 3 ^ (P.k - 2)))))
    (hchk : klCheckSub n1 P.wl P.w4 P.w34 P.w32 P.cmx ct wt P.k d d 0 ct = true)
    (hd : d = P.k - 1) (hn1 : n1 = 3 ^ (P.k - 2)) (hd1 : d - 1 = P.k - 2) (h3n1 : 3 * n1 = 3 ^ (P.k - 1)) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ P.a ≤ C * (piOne X) ^ P.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hd4⟩, _⟩, _⟩, _⟩, _⟩, hrho_lt⟩,
    _⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hsub : ∀ i, i < 3 ^ (P.k - 1) →
      1 ≤ KLTree.get (P.k - 1) ct i ∧
      KLTree.get (P.k - 1) ct i ≤ P.cmx ∧
      P.wl * KLTree.get (P.k - 1) ct i + 1 ≤
        P.w4 * KLTree.get (P.k - 1) ct ((4 * i + 2) % 3 ^ (P.k - 1)) +
        (if i % 3 = 0 then P.w34 * KLTree.get (P.k - 2) wt ((4 * (i / 3)) % 3 ^ (P.k - 2))
         else if i % 3 = 2 then P.w32 * KLTree.get (P.k - 2) wt ((2 * (i / 3) + 1) % 3 ^ (P.k - 2))
         else 0) := by
    intro i hi
    have hraw := klCheckSub_sound n1 P.wl P.w4 P.w34 P.w32 P.cmx ct wt P.k d d 0 ct
      (le_refl d) (by simp) (fun i _ => by rw [Nat.zero_add]) hchk i (Nat.zero_le i) (by rw [hd, zero_add]; exact hi)
    have h3n1' : 3 * n1 = 3 ^ d := by rw [hd]; exact h3n1
    rw [← hd, ← hn1, ← hd1, ← h3n1']
    exact hraw
  refine ⟨P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b, ?_,
    piOne_pow_lower_bound_of_cert P ct wt hok hzip hsub⟩
  exact Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
      (Nat.pow_pos (by omega))))

private theorem cert_real_of_nat {a b : ℕ} (hb : 0 < b) (q : ℝ)
    (hq : ((a : ℝ) / (b : ℝ)) = q)
    (h : ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ a ≤ C * (piOne X) ^ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ q ≤ (piOne X : ℝ) := by
  rcases h with ⟨C, hC, hpow⟩
  rw [← hq]
  exact rpow_lower_bound_of_nat_pow_le hb hC hpow

private def k3aParams : KLParams where
  k := 3; a := 1; b := 2; d4 := 130; d34 := 27; d32 := 38; t0 := 65
  rhoN := 377; rhoD := 373; muN := 375; muD := 373
  wl := 100000; w4 := 49898; w34 := 86555; w32 := 122532; cmx := 32387

private def k3ac0 : KLTree := .n (.l 25344) (.l 10000) (.l 15653)
private def k3ac1 : KLTree := .n (.l 23227) (.l 11056) (.l 32387)
private def k3ac2 : KLTree := .n (.l 23227) (.l 10000) (.l 22581)
private def k3act : KLTree := .n k3ac0 k3ac1 k3ac2
private def k3awt : KLTree := .n (.l 23227) (.l 10000) (.l 15653)

/-- Verified `K=3 (mod 27, γ = 1/2)` polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_sqrt_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 1 ≤ C * (piOne X) ^ 2 :=
  cert_nat_of_root_chk k3aParams k3act k3awt (by decide)
    (klTree_root_zipMin3 1 k3ac0 k3ac1 k3ac2 k3awt (by rfl))
    (by rfl) rfl rfl rfl rfl

/-- Verified `K=3 (mod 27, γ = 1/2)` `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_sqrt_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (piOne X : ℝ) :=
  cert_real_of_nat (by decide) (1 / 2 : ℝ) (by norm_num) piOne_lower_bound_sqrt_nat

private def k3bParams : KLParams where
  k := 3; a := 3; b := 5; d4 := 130; d34 := 27; d32 := 38; t0 := 65
  rhoN := 377; rhoD := 373; muN := 470; muD := 467
  wl := 100000; w4 := 43498; w34 := 84122; w32 := 127549; cmx := 34676

private def k3bc0 : KLTree := .n (.l 27079) (.l 11179) (.l 17464)
private def k3bc1 : KLTree := .n (.l 23342) (.l 11625) (.l 34676)
private def k3bc2 : KLTree := .n (.l 26052) (.l 10000) (.l 26472)
private def k3bct : KLTree := .n k3bc0 k3bc1 k3bc2
private def k3bwt : KLTree := .n (.l 23342) (.l 10000) (.l 17464)

/-- Verified `K=3 (mod 27, γ = 3/5)` polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_three_fifths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne X) ^ 5 :=
  cert_nat_of_root_chk k3bParams k3bct k3bwt (by decide)
    (klTree_root_zipMin3 1 k3bc0 k3bc1 k3bc2 k3bwt (by rfl))
    (by rfl) rfl rfl rfl rfl

/-- Verified `K=3 (mod 27, γ = 3/5)` `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_three_fifths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (3 / 5 : ℝ) ≤ (piOne X : ℝ) :=
  cert_real_of_nat (by decide) (3 / 5 : ℝ) (by norm_num) piOne_lower_bound_three_fifths_nat

private def k6Params : KLParams where
  k := 6; a := 3; b := 4; d4 := 130; d34 := 27; d32 := 38; t0 := 65
  rhoN := 377; rhoD := 373; muN := 376; muD := 373
  wl := 100000; w4 := 35296; w34 := 80550; w32 := 135582; cmx := 123777

private def k6c3_0 : KLTree := .n (.n (.n (.l 43462) (.l 23289) (.l 35118)) (.n (.l 29741) (.l 16236) (.l 44223)) (.n (.l 66421) (.l 12143) (.l 62812))) (.n (.n (.l 31706) (.l 15078) (.l 20764)) (.n (.l 40474) (.l 16211) (.l 48407)) (.n (.l 48283) (.l 10714) (.l 30404))) (.n (.n (.l 46438) (.l 23615) (.l 25774)) (.n (.l 34213) (.l 11488) (.l 64082)) (.n (.l 47164) (.l 13684) (.l 45275)))
private def k6c3_1 : KLTree := .n (.n (.n (.l 34810) (.l 22923) (.l 26834)) (.n (.l 34843) (.l 20920) (.l 47542)) (.n (.l 63026) (.l 11630) (.l 90379))) (.n (.n (.l 31895) (.l 17783) (.l 22090)) (.n (.l 31465) (.l 15185) (.l 54788)) (.n (.l 43159) (.l 14131) (.l 40008))) (.n (.n (.l 74401) (.l 16151) (.l 36006)) (.n (.l 28771) (.l 12923) (.l 90657)) (.n (.l 70164) (.l 10208) (.l 122586)))
private def k6c3_2 : KLTree := .n (.n (.n (.l 46368) (.l 33084) (.l 26249)) (.n (.l 33389) (.l 15792) (.l 44223)) (.n (.l 80003) (.l 10342) (.l 78414))) (.n (.n (.l 31131) (.l 16887) (.l 27339)) (.n (.l 30794) (.l 12132) (.l 69942)) (.n (.l 47604) (.l 10951) (.l 44996))) (.n (.n (.l 51445) (.l 24610) (.l 26575)) (.n (.l 30880) (.l 10833) (.l 66764)) (.n (.l 67345) (.l 10744) (.l 123777)))
private def k6c3_3 : KLTree := .n (.n (.n (.l 43462) (.l 23289) (.l 44132)) (.n (.l 29741) (.l 16236) (.l 46958)) (.n (.l 66421) (.l 11766) (.l 62812))) (.n (.n (.l 32987) (.l 17600) (.l 19688)) (.n (.l 44850) (.l 16211) (.l 48407)) (.n (.l 48283) (.l 11831) (.l 34985))) (.n (.n (.l 46438) (.l 30520) (.l 25774)) (.n (.l 39210) (.l 10996) (.l 70110)) (.n (.l 46198) (.l 11921) (.l 45275)))
private def k6c3_4 : KLTree := .n (.n (.n (.l 34810) (.l 23706) (.l 26834)) (.n (.l 33774) (.l 20920) (.l 45631)) (.n (.l 65385) (.l 11630) (.l 94015))) (.n (.n (.l 31895) (.l 16647) (.l 22090)) (.n (.l 32065) (.l 15185) (.l 64502)) (.n (.l 50303) (.l 14131) (.l 51241))) (.n (.n (.l 59710) (.l 16492) (.l 29949)) (.n (.l 28771) (.l 11103) (.l 95259)) (.n (.l 52958) (.l 10000) (.l 88610)))
private def k6c3_5 : KLTree := .n (.n (.n (.l 46368) (.l 28083) (.l 26249)) (.n (.l 33389) (.l 18003) (.l 51068)) (.n (.l 80003) (.l 10342) (.l 69629))) (.n (.n (.l 32764) (.l 16887) (.l 25144)) (.n (.l 33959) (.l 12132) (.l 69942)) (.n (.l 50822) (.l 11162) (.l 39777))) (.n (.n (.l 45180) (.l 18537) (.l 24444)) (.n (.l 30880) (.l 11409) (.l 66764)) (.n (.l 86909) (.l 10744) (.l 65022)))
private def k6c3_6 : KLTree := .n (.n (.n (.l 43462) (.l 26859) (.l 35118)) (.n (.l 29741) (.l 21947) (.l 47439)) (.n (.l 76536) (.l 11225) (.l 62812))) (.n (.n (.l 31706) (.l 15078) (.l 19688)) (.n (.l 40474) (.l 16211) (.l 48662)) (.n (.l 48283) (.l 10714) (.l 30404))) (.n (.n (.l 62618) (.l 23571) (.l 28654)) (.n (.l 34213) (.l 10996) (.l 64082)) (.n (.l 46198) (.l 11581) (.l 58379)))
private def k6c3_7 : KLTree := .n (.n (.n (.l 34810) (.l 22091) (.l 28020)) (.n (.l 32241) (.l 26105) (.l 43415)) (.n (.l 67604) (.l 11630) (.l 87926))) (.n (.n (.l 37053) (.l 16647) (.l 22090)) (.n (.l 31465) (.l 15185) (.l 68442)) (.n (.l 43159) (.l 15675) (.l 39610))) (.n (.n (.l 59710) (.l 16151) (.l 29623)) (.n (.l 29361) (.l 11103) (.l 90657)) (.n (.l 62063) (.l 10000) (.l 97779)))
private def k6c3_8 : KLTree := .n (.n (.n (.l 46368) (.l 28083) (.l 28701)) (.n (.l 33389) (.l 15792) (.l 45624)) (.n (.l 94171) (.l 10342) (.l 81447))) (.n (.n (.l 31131) (.l 16887) (.l 23012)) (.n (.l 30794) (.l 12132) (.l 70315)) (.n (.l 47604) (.l 10951) (.l 38520))) (.n (.n (.l 45180) (.l 21751) (.l 24444)) (.n (.l 30880) (.l 10833) (.l 66764)) (.n (.l 67219) (.l 10744) (.l 78712)))
private def k6c4_0 : KLTree := .n k6c3_0 k6c3_1 k6c3_2
private def k6c4_1 : KLTree := .n k6c3_3 k6c3_4 k6c3_5
private def k6c4_2 : KLTree := .n k6c3_6 k6c3_7 k6c3_8
private def k6c5_0 : KLTree := .n k6c4_0 k6c4_1 k6c4_2
private def k6w3_0 : KLTree := .n (.n (.n (.l 43462) (.l 23289) (.l 35118)) (.n (.l 29741) (.l 16236) (.l 44223)) (.n (.l 66421) (.l 11225) (.l 62812))) (.n (.n (.l 31706) (.l 15078) (.l 19688)) (.n (.l 40474) (.l 16211) (.l 48407)) (.n (.l 48283) (.l 10714) (.l 30404))) (.n (.n (.l 46438) (.l 23571) (.l 25774)) (.n (.l 34213) (.l 10996) (.l 64082)) (.n (.l 46198) (.l 11581) (.l 45275)))
private def k6w3_1 : KLTree := .n (.n (.n (.l 34810) (.l 22091) (.l 26834)) (.n (.l 32241) (.l 20920) (.l 43415)) (.n (.l 63026) (.l 11630) (.l 87926))) (.n (.n (.l 31895) (.l 16647) (.l 22090)) (.n (.l 31465) (.l 15185) (.l 54788)) (.n (.l 43159) (.l 14131) (.l 39610))) (.n (.n (.l 59710) (.l 16151) (.l 29623)) (.n (.l 28771) (.l 11103) (.l 90657)) (.n (.l 52958) (.l 10000) (.l 88610)))
private def k6w3_2 : KLTree := .n (.n (.n (.l 46368) (.l 28083) (.l 26249)) (.n (.l 33389) (.l 15792) (.l 44223)) (.n (.l 80003) (.l 10342) (.l 69629))) (.n (.n (.l 31131) (.l 16887) (.l 23012)) (.n (.l 30794) (.l 12132) (.l 69942)) (.n (.l 47604) (.l 10951) (.l 38520))) (.n (.n (.l 45180) (.l 18537) (.l 24444)) (.n (.l 30880) (.l 10833) (.l 66764)) (.n (.l 67219) (.l 10744) (.l 65022)))
private def k6w4_0 : KLTree := .n k6w3_0 k6w3_1 k6w3_2

private theorem k6zip3_0 : KLTree.checkZip 3 k6c3_0 k6c3_3 k6c3_6 k6w3_0 = true := by rfl
private theorem k6zip3_1 : KLTree.checkZip 3 k6c3_1 k6c3_4 k6c3_7 k6w3_1 = true := by rfl
private theorem k6zip3_2 : KLTree.checkZip 3 k6c3_2 k6c3_5 k6c3_8 k6w3_2 = true := by rfl
private theorem k6zip4_0 : KLTree.checkZip 4 k6c4_0 k6c4_1 k6c4_2 k6w4_0 = true :=
  klTree_checkZip_node k6zip3_0 k6zip3_1 k6zip3_2

private theorem k6chk4_0 : klCheckSub 81 100000 35296 80550 135582 123777 k6c5_0 k6w4_0 6 5 4 0 k6c4_0 = true := by rfl
private theorem k6chk4_1 : klCheckSub 81 100000 35296 80550 135582 123777 k6c5_0 k6w4_0 6 5 4 81 k6c4_1 = true := by rfl
private theorem k6chk4_2 : klCheckSub 81 100000 35296 80550 135582 123777 k6c5_0 k6w4_0 6 5 4 162 k6c4_2 = true := by rfl
private theorem k6chk5_0 : klCheckSub 81 100000 35296 80550 135582 123777 k6c5_0 k6w4_0 6 5 5 0 k6c5_0 = true :=
  klCheckSub_node k6chk4_0 k6chk4_1 k6chk4_2

private theorem k6_ok : k6Params.ok = true := by decide

/-- Verified `K=6 (mod 729, 243 states, γ = 3/4)` polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_three_fourths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne X) ^ 4 :=
  cert_nat_of_root_chk k6Params k6c5_0 k6w4_0 k6_ok
    (klTree_root_zipMin3 4 k6c4_0 k6c4_1 k6c4_2 k6w4_0 k6zip4_0)
    k6chk5_0 rfl rfl rfl rfl

/-- Verified `K=6 (mod 729, 243 states, γ = 3/4)` `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_three_fourths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (piOne X : ℝ) :=
  cert_real_of_nat (by decide) (3 / 4 : ℝ) (by norm_num) piOne_lower_bound_three_fourths_nat

private def k8Params : KLParams where
  k := 8; a := 4; b := 5; d4 := 130; d34 := 27; d32 := 38; t0 := 65
  rhoN := 377; rhoD := 373; muN := 353; muD := 350
  wl := 100000; w4 := 32971; w34 := 79418; w32 := 138309; cmx := 288847

private def k8c3_0 : KLTree := .n (.n (.n (.l 54731) (.l 25400) (.l 40348)) (.n (.l 36018) (.l 17238) (.l 54608)) (.n (.l 77181) (.l 12708) (.l 77471))) (.n (.n (.l 44565) (.l 16462) (.l 23048)) (.n (.l 42961) (.l 19091) (.l 67862)) (.n (.l 61673) (.l 13304) (.l 34205))) (.n (.n (.l 52424) (.l 28398) (.l 39620)) (.n (.l 39916) (.l 14677) (.l 83843)) (.n (.l 58667) (.l 18536) (.l 52107)))
private def k8c3_1 : KLTree := .n (.n (.n (.l 42216) (.l 28838) (.l 46255)) (.n (.l 38684) (.l 33899) (.l 55081)) (.n (.l 82991) (.l 16113) (.l 116795))) (.n (.n (.l 35698) (.l 17830) (.l 31826)) (.n (.l 34074) (.l 23878) (.l 63162)) (.n (.l 50071) (.l 20956) (.l 61657))) (.n (.n (.l 130105) (.l 16739) (.l 39493)) (.n (.l 33163) (.l 14647) (.l 101399)) (.n (.l 120994) (.l 10761) (.l 146382)))
private def k8c3_2 : KLTree := .n (.n (.n (.l 58043) (.l 63303) (.l 31193)) (.n (.l 36573) (.l 19018) (.l 48793)) (.n (.l 198968) (.l 12666) (.l 91760))) (.n (.n (.l 35938) (.l 20625) (.l 32126)) (.n (.l 40494) (.l 13924) (.l 131782)) (.n (.l 58333) (.l 10865) (.l 59119))) (.n (.n (.l 64800) (.l 26263) (.l 29643)) (.n (.l 47344) (.l 11366) (.l 107424)) (.n (.l 86272) (.l 14494) (.l 206290)))
private def k8c3_3 : KLTree := .n (.n (.n (.l 47550) (.l 44800) (.l 57429)) (.n (.l 37571) (.l 24972) (.l 54831)) (.n (.l 119022) (.l 14149) (.l 72189))) (.n (.n (.l 44657) (.l 18925) (.l 22557)) (.n (.l 48942) (.l 17056) (.l 53531)) (.n (.l 54561) (.l 13261) (.l 45401))) (.n (.n (.l 60699) (.l 35143) (.l 31561)) (.n (.l 56361) (.l 12047) (.l 82989)) (.n (.l 63989) (.l 14694) (.l 76383)))
private def k8c3_4 : KLTree := .n (.n (.n (.l 38806) (.l 33920) (.l 43428)) (.n (.l 35860) (.l 23887) (.l 56617)) (.n (.l 87607) (.l 11693) (.l 131578))) (.n (.n (.l 42382) (.l 24925) (.l 24705)) (.n (.l 45733) (.l 20451) (.l 71512)) (.n (.l 57845) (.l 15260) (.l 75661))) (.n (.n (.l 102956) (.l 17558) (.l 40164)) (.n (.l 35743) (.l 11545) (.l 155410)) (.n (.l 62097) (.l 10615) (.l 103336)))
private def k8c3_5 : KLTree := .n (.n (.n (.l 71302) (.l 58596) (.l 32816)) (.n (.l 49012) (.l 20259) (.l 71535)) (.n (.l 119442) (.l 12227) (.l 77874))) (.n (.n (.l 35686) (.l 18745) (.l 32447)) (.n (.l 38312) (.l 12169) (.l 87140)) (.n (.l 54220) (.l 24078) (.l 49011))) (.n (.n (.l 58953) (.l 18912) (.l 33308)) (.n (.l 43524) (.l 11663) (.l 77567)) (.n (.l 131380) (.l 11823) (.l 109708)))
private def k8c3_6 : KLTree := .n (.n (.n (.l 72565) (.l 27728) (.l 40294)) (.n (.l 38396) (.l 28271) (.l 57496)) (.n (.l 114407) (.l 12013) (.l 76870))) (.n (.n (.l 38329) (.l 17612) (.l 21703)) (.n (.l 63702) (.l 20879) (.l 57645)) (.n (.l 60664) (.l 11302) (.l 38667))) (.n (.n (.l 76088) (.l 33648) (.l 36613)) (.n (.l 37244) (.l 14647) (.l 86287)) (.n (.l 50910) (.l 13114) (.l 110710)))
private def k8c3_7 : KLTree := .n (.n (.n (.l 50597) (.l 23553) (.l 29675)) (.n (.l 35820) (.l 40699) (.l 53966)) (.n (.l 81825) (.l 12929) (.l 158792))) (.n (.n (.l 44567) (.l 16929) (.l 22929)) (.n (.l 50093) (.l 15631) (.l 103373)) (.n (.l 61255) (.l 16090) (.l 49686))) (.n (.n (.l 76328) (.l 21051) (.l 39809)) (.n (.l 32780) (.l 12268) (.l 144537)) (.n (.l 88299) (.l 11738) (.l 111319)))
private def k8c3_8 : KLTree := .n (.n (.n (.l 75167) (.l 32663) (.l 32059)) (.n (.l 48517) (.l 18497) (.l 56207)) (.n (.l 192139) (.l 11202) (.l 120592))) (.n (.n (.l 36155) (.l 19955) (.l 37607)) (.n (.l 42511) (.l 18543) (.l 84142)) (.n (.l 81321) (.l 16469) (.l 48837))) (.n (.n (.l 57824) (.l 23706) (.l 26854)) (.n (.l 39343) (.l 11874) (.l 187148)) (.n (.l 101617) (.l 14736) (.l 106710)))
private def k8c3_9 : KLTree := .n (.n (.n (.l 62400) (.l 24986) (.l 43999)) (.n (.l 38558) (.l 17096) (.l 52308)) (.n (.l 77143) (.l 13492) (.l 76283))) (.n (.n (.l 53779) (.l 15977) (.l 22409)) (.n (.l 49873) (.l 16664) (.l 55220)) (.n (.l 62697) (.l 12071) (.l 33486))) (.n (.n (.l 51993) (.l 24884) (.l 41773)) (.n (.l 38932) (.l 12721) (.l 88878)) (.n (.l 53762) (.l 14762) (.l 56529)))
private def k8c3_10 : KLTree := .n (.n (.n (.l 42374) (.l 29694) (.l 55832)) (.n (.l 41064) (.l 24360) (.l 55330)) (.n (.l 83065) (.l 17178) (.l 122732))) (.n (.n (.l 34025) (.l 21208) (.l 24826)) (.n (.l 33096) (.l 17590) (.l 78189)) (.n (.l 48599) (.l 18495) (.l 45602))) (.n (.n (.l 89508) (.l 17935) (.l 65258)) (.n (.l 30475) (.l 17531) (.l 109010)) (.n (.l 79796) (.l 12311) (.l 222874)))
private def k8c3_11 : KLTree := .n (.n (.n (.l 50684) (.l 34985) (.l 30228)) (.n (.l 39734) (.l 18039) (.l 67096)) (.n (.l 153700) (.l 13939) (.l 114684))) (.n (.n (.l 34613) (.l 19703) (.l 30560)) (.n (.l 36711) (.l 14106) (.l 102871)) (.n (.l 56945) (.l 10663) (.l 61906))) (.n (.n (.l 63557) (.l 27020) (.l 30014)) (.n (.l 44101) (.l 11251) (.l 104312)) (.n (.l 75615) (.l 11758) (.l 148684)))
private def k8c3_12 : KLTree := .n (.n (.n (.l 62536) (.l 35231) (.l 51619)) (.n (.l 41814) (.l 24258) (.l 53350)) (.n (.l 136019) (.l 12750) (.l 82483))) (.n (.n (.l 38752) (.l 22383) (.l 21486)) (.n (.l 57596) (.l 21690) (.l 56556)) (.n (.l 54109) (.l 16863) (.l 38206))) (.n (.n (.l 75881) (.l 35718) (.l 34385)) (.n (.l 46454) (.l 13022) (.l 111181)) (.n (.l 55590) (.l 13879) (.l 71751)))
private def k8c3_13 : KLTree := .n (.n (.n (.l 38498) (.l 28320) (.l 38896)) (.n (.l 43055) (.l 22191) (.l 58666)) (.n (.l 91370) (.l 14412) (.l 154966))) (.n (.n (.l 36389) (.l 28332) (.l 25427)) (.n (.l 48640) (.l 20603) (.l 77866)) (.n (.l 57539) (.l 16224) (.l 65194))) (.n (.n (.l 74026) (.l 22381) (.l 32788)) (.n (.l 30472) (.l 11723) (.l 111824)) (.n (.l 65956) (.l 10351) (.l 109008)))
private def k8c3_14 : KLTree := .n (.n (.n (.l 51872) (.l 48975) (.l 27875)) (.n (.l 52241) (.l 19681) (.l 67830)) (.n (.l 108062) (.l 12993) (.l 81372))) (.n (.n (.l 38113) (.l 19501) (.l 27566)) (.n (.l 40362) (.l 12648) (.l 80336)) (.n (.l 68477) (.l 15032) (.l 62752))) (.n (.n (.l 51399) (.l 20724) (.l 34665)) (.n (.l 37950) (.l 11719) (.l 76432)) (.n (.l 106729) (.l 14304) (.l 73674)))
private def k8c3_15 : KLTree := .n (.n (.n (.l 56756) (.l 37455) (.l 43873)) (.n (.l 36046) (.l 29735) (.l 58217)) (.n (.l 111312) (.l 11763) (.l 80440))) (.n (.n (.l 36680) (.l 18656) (.l 30652)) (.n (.l 56494) (.l 35864) (.l 53406)) (.n (.l 63255) (.l 12200) (.l 37933))) (.n (.n (.l 69974) (.l 29489) (.l 32652)) (.n (.l 44707) (.l 15452) (.l 72664)) (.n (.l 53865) (.l 12109) (.l 68060)))
private def k8c3_16 : KLTree := .n (.n (.n (.l 42584) (.l 31600) (.l 31880)) (.n (.l 38060) (.l 29465) (.l 47420)) (.n (.l 103020) (.l 13280) (.l 144793))) (.n (.n (.l 49059) (.l 21688) (.l 25418)) (.n (.l 46840) (.l 20932) (.l 79594)) (.n (.l 51831) (.l 20597) (.l 46736))) (.n (.n (.l 72590) (.l 17683) (.l 35915)) (.n (.l 36448) (.l 11951) (.l 202644)) (.n (.l 78241) (.l 10431) (.l 161985)))
private def k8c3_17 : KLTree := .n (.n (.n (.l 68476) (.l 37728) (.l 33544)) (.n (.l 35605) (.l 16466) (.l 54802)) (.n (.l 106252) (.l 10851) (.l 146185))) (.n (.n (.l 43728) (.l 20809) (.l 23845)) (.n (.l 33622) (.l 13994) (.l 94637)) (.n (.l 75740) (.l 15120) (.l 47711))) (.n (.n (.l 55681) (.l 21492) (.l 27246)) (.n (.l 35632) (.l 12217) (.l 110371)) (.n (.l 75475) (.l 10847) (.l 209173)))
private def k8c3_18 : KLTree := .n (.n (.n (.l 62169) (.l 25282) (.l 53811)) (.n (.l 36188) (.l 17567) (.l 61455)) (.n (.l 76820) (.l 15361) (.l 78526))) (.n (.n (.l 73227) (.l 15560) (.l 23163)) (.n (.l 46424) (.l 17932) (.l 60702)) (.n (.l 61358) (.l 12380) (.l 32397))) (.n (.n (.l 54309) (.l 30058) (.l 36828)) (.n (.l 39247) (.l 11129) (.l 83151)) (.n (.l 53394) (.l 16617) (.l 56925)))
private def k8c3_19 : KLTree := .n (.n (.n (.l 42925) (.l 26000) (.l 57515)) (.n (.l 38603) (.l 26790) (.l 66126)) (.n (.l 69613) (.l 14856) (.l 147805))) (.n (.n (.l 35157) (.l 23100) (.l 26304)) (.n (.l 35137) (.l 18337) (.l 60791)) (.n (.l 47336) (.l 26962) (.l 51326))) (.n (.n (.l 94197) (.l 18146) (.l 38510)) (.n (.l 32336) (.l 12826) (.l 130392)) (.n (.l 82091) (.l 10733) (.l 217882)))
private def k8c3_20 : KLTree := .n (.n (.n (.l 54222) (.l 52829) (.l 48118)) (.n (.l 37007) (.l 21807) (.l 68001)) (.n (.l 177863) (.l 11829) (.l 105950))) (.n (.n (.l 34265) (.l 20287) (.l 28843)) (.n (.l 37689) (.l 13872) (.l 113514)) (.n (.l 56766) (.l 11188) (.l 52211))) (.n (.n (.l 61587) (.l 39846) (.l 37039)) (.n (.l 35803) (.l 11802) (.l 95768)) (.n (.l 76987) (.l 15563) (.l 154211)))
private def k8c3_21 : KLTree := .n (.n (.n (.l 52415) (.l 39196) (.l 71249)) (.n (.l 37227) (.l 19966) (.l 62443)) (.n (.l 106996) (.l 11777) (.l 91108))) (.n (.n (.l 33895) (.l 19025) (.l 22097)) (.n (.l 65882) (.l 23462) (.l 53531)) (.n (.l 56994) (.l 12585) (.l 46018))) (.n (.n (.l 87894) (.l 43270) (.l 26588)) (.n (.l 58673) (.l 12591) (.l 87408)) (.n (.l 51452) (.l 12233) (.l 81755)))
private def k8c3_22 : KLTree := .n (.n (.n (.l 37049) (.l 26932) (.l 31692)) (.n (.l 45095) (.l 25119) (.l 54941)) (.n (.l 83607) (.l 15950) (.l 109359))) (.n (.n (.l 49952) (.l 26766) (.l 24121)) (.n (.l 73168) (.l 20527) (.l 79573)) (.n (.l 68030) (.l 16397) (.l 61904))) (.n (.n (.l 99712) (.l 17679) (.l 41538)) (.n (.l 33226) (.l 11172) (.l 151286)) (.n (.l 57502) (.l 10001) (.l 115210)))
private def k8c3_23 : KLTree := .n (.n (.n (.l 55227) (.l 50630) (.l 32253)) (.n (.l 43438) (.l 20909) (.l 81444)) (.n (.l 108540) (.l 12727) (.l 78023))) (.n (.n (.l 35517) (.l 17793) (.l 28158)) (.n (.l 45897) (.l 12646) (.l 83714)) (.n (.l 56495) (.l 15990) (.l 50463))) (.n (.n (.l 56703) (.l 21700) (.l 37472)) (.n (.l 36000) (.l 12519) (.l 74569)) (.n (.l 144067) (.l 12466) (.l 98802)))
private def k8c3_24 : KLTree := .n (.n (.n (.l 68874) (.l 36654) (.l 39173)) (.n (.l 33651) (.l 23024) (.l 57688)) (.n (.l 84239) (.l 11816) (.l 69918))) (.n (.n (.l 38079) (.l 17043) (.l 22594)) (.n (.l 82018) (.l 22531) (.l 72042)) (.n (.l 73175) (.l 11039) (.l 36743))) (.n (.n (.l 85888) (.l 24838) (.l 29908)) (.n (.l 42236) (.l 24097) (.l 77553)) (.n (.l 56297) (.l 12893) (.l 70071)))
private def k8c3_25 : KLTree := .n (.n (.n (.l 47079) (.l 22905) (.l 32026)) (.n (.l 36578) (.l 31011) (.l 54593)) (.n (.l 101437) (.l 12155) (.l 284128))) (.n (.n (.l 39041) (.l 18669) (.l 26922)) (.n (.l 41944) (.l 15631) (.l 101245)) (.n (.l 53560) (.l 21675) (.l 50066))) (.n (.n (.l 67446) (.l 16917) (.l 31606)) (.n (.l 31512) (.l 16423) (.l 153677)) (.n (.l 83842) (.l 10908) (.l 162341)))
private def k8c3_26 : KLTree := .n (.n (.n (.l 63468) (.l 33643) (.l 34601)) (.n (.l 37276) (.l 18649) (.l 50583)) (.n (.l 120937) (.l 11048) (.l 119449))) (.n (.n (.l 35859) (.l 24080) (.l 25467)) (.n (.l 34419) (.l 15475) (.l 86047)) (.n (.l 118918) (.l 13782) (.l 44241))) (.n (.n (.l 70108) (.l 27597) (.l 27943)) (.n (.l 35458) (.l 11776) (.l 109444)) (.n (.l 102194) (.l 11644) (.l 282560)))
private def k8c3_27 : KLTree := .n (.n (.n (.l 54731) (.l 25400) (.l 40348)) (.n (.l 36018) (.l 17238) (.l 52919)) (.n (.l 77181) (.l 13059) (.l 75609))) (.n (.n (.l 44565) (.l 16462) (.l 23310)) (.n (.l 42961) (.l 19196) (.l 68204)) (.n (.l 61673) (.l 13304) (.l 34442))) (.n (.n (.l 52424) (.l 32785) (.l 41782)) (.n (.l 39916) (.l 11129) (.l 88423)) (.n (.l 58667) (.l 18536) (.l 50484)))
private def k8c3_28 : KLTree := .n (.n (.n (.l 43544) (.l 27872) (.l 41919)) (.n (.l 39751) (.l 24710) (.l 58041)) (.n (.l 71578) (.l 16113) (.l 118990))) (.n (.n (.l 35698) (.l 17875) (.l 26605)) (.n (.l 34282) (.l 19080) (.l 68643)) (.n (.l 50071) (.l 27360) (.l 67175))) (.n (.n (.l 123580) (.l 17645) (.l 44772)) (.n (.l 31538) (.l 13882) (.l 101399)) (.n (.l 96904) (.l 10761) (.l 167657)))
private def k8c3_29 : KLTree := .n (.n (.n (.l 58363) (.l 50067) (.l 32230)) (.n (.l 39355) (.l 17747) (.l 48793)) (.n (.l 148682) (.l 11007) (.l 86589))) (.n (.n (.l 35938) (.l 19413) (.l 46505)) (.n (.l 40494) (.l 13924) (.l 131782)) (.n (.l 51487) (.l 10865) (.l 59119))) (.n (.n (.l 59835) (.l 26263) (.l 29643)) (.n (.l 47344) (.l 11178) (.l 116515)) (.n (.l 99578) (.l 14494) (.l 214311)))
private def k8c3_30 : KLTree := .n (.n (.n (.l 47550) (.l 52069) (.l 63903)) (.n (.l 36007) (.l 26031) (.l 54831)) (.n (.l 108271) (.l 14149) (.l 72189))) (.n (.n (.l 44657) (.l 18925) (.l 22557)) (.n (.l 48942) (.l 17056) (.l 54374)) (.n (.l 58462) (.l 13179) (.l 44801))) (.n (.n (.l 57049) (.l 31817) (.l 31561)) (.n (.l 56361) (.l 12047) (.l 86621)) (.n (.l 63989) (.l 17355) (.l 76383)))
private def k8c3_31 : KLTree := .n (.n (.n (.l 38502) (.l 35897) (.l 50253)) (.n (.l 35860) (.l 25849) (.l 53412)) (.n (.l 84678) (.l 11693) (.l 120139))) (.n (.n (.l 37350) (.l 22896) (.l 24705)) (.n (.l 45733) (.l 22356) (.l 78336)) (.n (.l 59844) (.l 17072) (.l 102579))) (.n (.n (.l 76216) (.l 17228) (.l 34977)) (.n (.l 35743) (.l 11545) (.l 155410)) (.n (.l 62097) (.l 11098) (.l 107394)))
private def k8c3_32 : KLTree := .n (.n (.n (.l 68569) (.l 58596) (.l 32816)) (.n (.l 49012) (.l 20259) (.l 71535)) (.n (.l 99208) (.l 12227) (.l 77874))) (.n (.n (.l 37613) (.l 18745) (.l 35007)) (.n (.l 37454) (.l 12169) (.l 109130)) (.n (.l 54357) (.l 19203) (.l 43121))) (.n (.n (.l 56243) (.l 18912) (.l 31509)) (.n (.l 44253) (.l 13502) (.l 75286)) (.n (.l 166081) (.l 11852) (.l 92346)))
private def k8c3_33 : KLTree := .n (.n (.n (.l 63274) (.l 29737) (.l 40294)) (.n (.l 34117) (.l 28271) (.l 57997)) (.n (.l 137686) (.l 12013) (.l 79193))) (.n (.n (.l 35461) (.l 18988) (.l 21703)) (.n (.l 83124) (.l 22295) (.l 56941)) (.n (.l 60664) (.l 11302) (.l 37329))) (.n (.n (.l 69863) (.l 33648) (.l 32294)) (.n (.l 37244) (.l 14777) (.l 100450)) (.n (.l 53659) (.l 13114) (.l 86434)))
private def k8c3_34 : KLTree := .n (.n (.n (.l 56383) (.l 23553) (.l 30504)) (.n (.l 36495) (.l 40699) (.l 48336)) (.n (.l 73946) (.l 12012) (.l 173174))) (.n (.n (.l 42246) (.l 16929) (.l 22963)) (.n (.l 50093) (.l 15666) (.l 83880)) (.n (.l 69501) (.l 16090) (.l 46261))) (.n (.n (.l 66585) (.l 25596) (.l 38358)) (.n (.l 32780) (.l 12240) (.l 156817)) (.n (.l 72042) (.l 11843) (.l 111417)))
private def k8c3_35 : KLTree := .n (.n (.n (.l 87160) (.l 32663) (.l 30635)) (.n (.l 44208) (.l 18497) (.l 56207)) (.n (.l 151994) (.l 11304) (.l 119698))) (.n (.n (.l 36155) (.l 19955) (.l 31838)) (.n (.l 37145) (.l 16635) (.l 92406)) (.n (.l 75215) (.l 16469) (.l 57085))) (.n (.n (.l 53968) (.l 23706) (.l 30238)) (.n (.l 44834) (.l 11874) (.l 148897)) (.n (.l 84265) (.l 12925) (.l 106710)))
private def k8c3_36 : KLTree := .n (.n (.n (.l 52223) (.l 24986) (.l 43999)) (.n (.l 33527) (.l 19956) (.l 50693)) (.n (.l 75923) (.l 13758) (.l 82138))) (.n (.n (.l 47007) (.l 17275) (.l 22137)) (.n (.l 58962) (.l 18311) (.l 58657)) (.n (.l 59020) (.l 12057) (.l 35007))) (.n (.n (.l 51993) (.l 28088) (.l 41767)) (.n (.l 36869) (.l 15677) (.l 93430)) (.n (.l 55702) (.l 14762) (.l 55348)))
private def k8c3_37 : KLTree := .n (.n (.n (.l 42374) (.l 27556) (.l 47218)) (.n (.l 41064) (.l 24360) (.l 55330)) (.n (.l 83065) (.l 17178) (.l 106220))) (.n (.n (.l 34196) (.l 19160) (.l 24521)) (.n (.l 33096) (.l 17590) (.l 71828)) (.n (.l 48599) (.l 19777) (.l 45602))) (.n (.n (.l 97216) (.l 17713) (.l 51859)) (.n (.l 30475) (.l 15844) (.l 116192)) (.n (.l 79796) (.l 12908) (.l 220572)))
private def k8c3_38 : KLTree := .n (.n (.n (.l 50684) (.l 36246) (.l 32636)) (.n (.l 39734) (.l 18870) (.l 57700)) (.n (.l 142259) (.l 11885) (.l 114684))) (.n (.n (.l 34046) (.l 19703) (.l 38136)) (.n (.l 36753) (.l 14106) (.l 103951)) (.n (.l 56945) (.l 10663) (.l 52557))) (.n (.n (.l 60828) (.l 28774) (.l 30014)) (.n (.l 44101) (.l 11251) (.l 106226)) (.n (.l 75615) (.l 11758) (.l 229617)))
private def k8c3_39 : KLTree := .n (.n (.n (.l 60364) (.l 39252) (.l 51630)) (.n (.l 42965) (.l 24988) (.l 55348)) (.n (.l 158066) (.l 12259) (.l 74216))) (.n (.n (.l 38724) (.l 26887) (.l 21063)) (.n (.l 57596) (.l 18162) (.l 55899)) (.n (.l 53871) (.l 14619) (.l 40194))) (.n (.n (.l 79093) (.l 38135) (.l 31393)) (.n (.l 44914) (.l 12508) (.l 126198)) (.n (.l 53773) (.l 15001) (.l 65467)))
private def k8c3_40 : KLTree := .n (.n (.n (.l 38498) (.l 26102) (.l 41011)) (.n (.l 43055) (.l 23595) (.l 51067)) (.n (.l 90201) (.l 12243) (.l 154966))) (.n (.n (.l 36389) (.l 28332) (.l 24055)) (.n (.l 46303) (.l 17999) (.l 81335)) (.n (.l 57539) (.l 14118) (.l 60144))) (.n (.n (.l 74026) (.l 19296) (.l 33303)) (.n (.l 30472) (.l 11723) (.l 114574)) (.n (.l 74177) (.l 10888) (.l 108076)))
private def k8c3_41 : KLTree := .n (.n (.n (.l 51872) (.l 65555) (.l 29522)) (.n (.l 52241) (.l 21319) (.l 63120)) (.n (.l 108062) (.l 12341) (.l 98477))) (.n (.n (.l 38113) (.l 17942) (.l 29941)) (.n (.l 40112) (.l 12748) (.l 80336)) (.n (.l 64465) (.l 15032) (.l 59783))) (.n (.n (.l 52961) (.l 20427) (.l 34665)) (.n (.l 36833) (.l 11719) (.l 76432)) (.n (.l 96642) (.l 11823) (.l 73674)))
private def k8c3_42 : KLTree := .n (.n (.n (.l 53491) (.l 37674) (.l 44310)) (.n (.l 33054) (.l 25040) (.l 58217)) (.n (.l 105223) (.l 11763) (.l 80398))) (.n (.n (.l 36680) (.l 20149) (.l 22594)) (.n (.l 56238) (.l 24736) (.l 54798)) (.n (.l 63255) (.l 13970) (.l 42181))) (.n (.n (.l 75245) (.l 33457) (.l 32652)) (.n (.l 52779) (.l 17685) (.l 73633)) (.n (.l 54540) (.l 12789) (.l 81637)))
private def k8c3_43 : KLTree := .n (.n (.n (.l 53827) (.l 27341) (.l 30097)) (.n (.l 39278) (.l 29465) (.l 49353)) (.n (.l 109017) (.l 13054) (.l 144793))) (.n (.n (.l 53312) (.l 18728) (.l 23746)) (.n (.l 45999) (.l 20572) (.l 79594)) (.n (.l 61638) (.l 18943) (.l 48656))) (.n (.n (.l 78540) (.l 18282) (.l 33836)) (.n (.l 37480) (.l 11951) (.l 212387)) (.n (.l 78241) (.l 10000) (.l 123127)))
private def k8c3_44 : KLTree := .n (.n (.n (.l 68476) (.l 35582) (.l 33232)) (.n (.l 35605) (.l 16900) (.l 54802)) (.n (.l 106252) (.l 11838) (.l 146185))) (.n (.n (.l 48984) (.l 20809) (.l 24704)) (.n (.l 33622) (.l 13994) (.l 92425)) (.n (.l 69585) (.l 15397) (.l 47743))) (.n (.n (.l 54855) (.l 21492) (.l 27853)) (.n (.l 33041) (.l 12217) (.l 110371)) (.n (.l 75475) (.l 11701) (.l 288847)))
private def k8c3_45 : KLTree := .n (.n (.n (.l 67946) (.l 25282) (.l 59853)) (.n (.l 42420) (.l 17860) (.l 53423)) (.n (.l 76820) (.l 12681) (.l 80688))) (.n (.n (.l 59216) (.l 15560) (.l 25505)) (.n (.l 51920) (.l 17831) (.l 54527)) (.n (.l 59900) (.l 12380) (.l 34840))) (.n (.n (.l 52597) (.l 25337) (.l 36466)) (.n (.l 39247) (.l 11129) (.l 83151)) (.n (.l 52395) (.l 19298) (.l 56925)))
private def k8c3_46 : KLTree := .n (.n (.n (.l 42925) (.l 27519) (.l 52784)) (.n (.l 38603) (.l 32829) (.l 66126)) (.n (.l 71993) (.l 14275) (.l 118430))) (.n (.n (.l 35157) (.l 18580) (.l 27403)) (.n (.l 32481) (.l 22662) (.l 59360)) (.n (.l 47336) (.l 26995) (.l 59840))) (.n (.n (.l 94197) (.l 18515) (.l 40543)) (.n (.l 33801) (.l 12826) (.l 114355)) (.n (.l 82091) (.l 10343) (.l 169712)))
private def k8c3_47 : KLTree := .n (.n (.n (.l 54222) (.l 39827) (.l 39560)) (.n (.l 37754) (.l 23069) (.l 67089)) (.n (.l 177863) (.l 11829) (.l 103166))) (.n (.n (.l 34265) (.l 20287) (.l 31868)) (.n (.l 39823) (.l 14310) (.l 113514)) (.n (.l 56766) (.l 11256) (.l 57351))) (.n (.n (.l 61587) (.l 31903) (.l 32428)) (.n (.l 35803) (.l 11802) (.l 85963)) (.n (.l 76987) (.l 15563) (.l 142972)))
private def k8c3_48 : KLTree := .n (.n (.n (.l 54675) (.l 35651) (.l 87237)) (.n (.l 37227) (.l 18763) (.l 55359)) (.n (.l 106996) (.l 11777) (.l 102748))) (.n (.n (.l 33895) (.l 19684) (.l 22545)) (.n (.l 65882) (.l 19479) (.l 55990)) (.n (.l 56994) (.l 12302) (.l 45229))) (.n (.n (.l 73714) (.l 54712) (.l 26588)) (.n (.l 46860) (.l 11645) (.l 82295)) (.n (.l 51452) (.l 12233) (.l 63918)))
private def k8c3_49 : KLTree := .n (.n (.n (.l 37049) (.l 24334) (.l 31692)) (.n (.l 38812) (.l 21907) (.l 54336)) (.n (.l 78428) (.l 14529) (.l 107807))) (.n (.n (.l 39687) (.l 24752) (.l 24121)) (.n (.l 58384) (.l 17172) (.l 94046)) (.n (.l 68030) (.l 19394) (.l 59659))) (.n (.n (.l 98698) (.l 18319) (.l 45879)) (.n (.l 35973) (.l 11228) (.l 129199)) (.n (.l 57502) (.l 10001) (.l 107435)))
private def k8c3_50 : KLTree := .n (.n (.n (.l 65927) (.l 46857) (.l 30809)) (.n (.l 44161) (.l 20009) (.l 91768)) (.n (.l 127653) (.l 14119) (.l 82750))) (.n (.n (.l 41092) (.l 17715) (.l 28158)) (.n (.l 51285) (.l 12646) (.l 104360)) (.n (.l 70151) (.l 15220) (.l 45973))) (.n (.n (.l 56630) (.l 24410) (.l 41825)) (.n (.l 36089) (.l 12519) (.l 74569)) (.n (.l 108473) (.l 12097) (.l 95509)))
private def k8c3_51 : KLTree := .n (.n (.n (.l 55758) (.l 34646) (.l 39173)) (.n (.l 33651) (.l 24762) (.l 55326)) (.n (.l 90334) (.l 12904) (.l 69162))) (.n (.n (.l 39638) (.l 20276) (.l 22594)) (.n (.l 81917) (.l 21834) (.l 63955)) (.n (.l 63256) (.l 11039) (.l 36743))) (.n (.n (.l 85888) (.l 24838) (.l 29908)) (.n (.l 42236) (.l 19477) (.l 78397)) (.n (.l 57675) (.l 12893) (.l 65621)))
private def k8c3_52 : KLTree := .n (.n (.n (.l 46487) (.l 23690) (.l 30174)) (.n (.l 36578) (.l 31011) (.l 49520)) (.n (.l 86035) (.l 12401) (.l 203761))) (.n (.n (.l 45918) (.l 18669) (.l 26707)) (.n (.l 37913) (.l 17980) (.l 97021)) (.n (.l 57732) (.l 21675) (.l 46380))) (.n (.n (.l 67446) (.l 16917) (.l 33560)) (.n (.l 31512) (.l 13038) (.l 215837)) (.n (.l 82835) (.l 11814) (.l 162341)))
private def k8c3_53 : KLTree := .n (.n (.n (.l 67761) (.l 42042) (.l 33393)) (.n (.l 43853) (.l 18625) (.l 55455)) (.n (.l 120937) (.l 11048) (.l 118506))) (.n (.n (.l 35680) (.l 20634) (.l 30921)) (.n (.l 34419) (.l 15280) (.l 84159)) (.n (.l 86073) (.l 12453) (.l 44241))) (.n (.n (.l 66281) (.l 25235) (.l 30237)) (.n (.l 35306) (.l 11717) (.l 121537)) (.n (.l 102194) (.l 11410) (.l 151305)))
private def k8c3_54 : KLTree := .n (.n (.n (.l 62629) (.l 26055) (.l 40348)) (.n (.l 36018) (.l 17238) (.l 52206)) (.n (.l 79167) (.l 12708) (.l 75609))) (.n (.n (.l 44961) (.l 17703) (.l 23048)) (.n (.l 49348) (.l 19429) (.l 67862)) (.n (.l 61673) (.l 13304) (.l 34205))) (.n (.n (.l 52424) (.l 27535) (.l 39620)) (.n (.l 39916) (.l 17840) (.l 83908)) (.n (.l 68024) (.l 18536) (.l 51105)))
private def k8c3_55 : KLTree := .n (.n (.n (.l 42216) (.l 27872) (.l 41919)) (.n (.l 38684) (.l 25082) (.l 55081)) (.n (.l 71578) (.l 20291) (.l 118486))) (.n (.n (.l 35698) (.l 18498) (.l 26605)) (.n (.l 34074) (.l 20815) (.l 67882)) (.n (.l 53836) (.l 18495) (.l 69058))) (.n (.n (.l 123580) (.l 16739) (.l 42652)) (.n (.l 31538) (.l 13882) (.l 119994)) (.n (.l 104241) (.l 10761) (.l 146382)))
private def k8c3_56 : KLTree := .n (.n (.n (.l 59069) (.l 50194) (.l 31193)) (.n (.l 36573) (.l 17747) (.l 48793)) (.n (.l 148682) (.l 11007) (.l 99358))) (.n (.n (.l 35938) (.l 19413) (.l 33738)) (.n (.l 40494) (.l 13924) (.l 131782)) (.n (.l 51487) (.l 11026) (.l 76789))) (.n (.n (.l 59835) (.l 27836) (.l 32937)) (.n (.l 47344) (.l 11389) (.l 114969)) (.n (.l 83656) (.l 16141) (.l 206290)))
private def k8c3_57 : KLTree := .n (.n (.n (.l 47656) (.l 50405) (.l 55721)) (.n (.l 39549) (.l 22875) (.l 59033)) (.n (.l 108271) (.l 15300) (.l 83794))) (.n (.n (.l 54252) (.l 19678) (.l 22753)) (.n (.l 48942) (.l 17056) (.l 53531)) (.n (.l 59289) (.l 13852) (.l 47177))) (.n (.n (.l 57049) (.l 33170) (.l 34415)) (.n (.l 56361) (.l 12047) (.l 88172)) (.n (.l 77774) (.l 14674) (.l 76383)))
private def k8c3_58 : KLTree := .n (.n (.n (.l 38502) (.l 32546) (.l 43499)) (.n (.l 37424) (.l 25694) (.l 54810)) (.n (.l 84678) (.l 11693) (.l 147803))) (.n (.n (.l 37267) (.l 22896) (.l 24705)) (.n (.l 45733) (.l 20451) (.l 73301)) (.n (.l 57845) (.l 15260) (.l 75661))) (.n (.n (.l 76216) (.l 17228) (.l 42014)) (.n (.l 36062) (.l 12543) (.l 155410)) (.n (.l 62997) (.l 10770) (.l 103260)))
private def k8c3_59 : KLTree := .n (.n (.n (.l 80076) (.l 58596) (.l 37600)) (.n (.l 61684) (.l 20259) (.l 71535)) (.n (.l 99208) (.l 12227) (.l 81319))) (.n (.n (.l 35686) (.l 18745) (.l 30525)) (.n (.l 37454) (.l 12169) (.l 103332)) (.n (.l 56246) (.l 19203) (.l 48397))) (.n (.n (.l 56243) (.l 18912) (.l 32702)) (.n (.l 43524) (.l 11663) (.l 78574)) (.n (.l 131380) (.l 11823) (.l 94573)))
private def k8c3_60 : KLTree := .n (.n (.n (.l 63274) (.l 27734) (.l 41674)) (.n (.l 34426) (.l 28271) (.l 57496)) (.n (.l 114407) (.l 12013) (.l 74635))) (.n (.n (.l 35461) (.l 17612) (.l 21703)) (.n (.l 63702) (.l 20879) (.l 56941)) (.n (.l 60664) (.l 11518) (.l 37329))) (.n (.n (.l 90327) (.l 33648) (.l 31496)) (.n (.l 38131) (.l 14647) (.l 85830)) (.n (.l 50910) (.l 13114) (.l 89249)))
private def k8c3_61 : KLTree := .n (.n (.n (.l 50597) (.l 27316) (.l 29977)) (.n (.l 35820) (.l 42850) (.l 46928)) (.n (.l 73946) (.l 12012) (.l 158792))) (.n (.n (.l 42246) (.l 19186) (.l 22929)) (.n (.l 50093) (.l 15631) (.l 79930)) (.n (.l 57046) (.l 16090) (.l 42879))) (.n (.n (.l 66585) (.l 21051) (.l 38358)) (.n (.l 32780) (.l 13927) (.l 144537)) (.n (.l 72042) (.l 11738) (.l 113978)))
private def k8c3_62 : KLTree := .n (.n (.n (.l 108918) (.l 39334) (.l 30949)) (.n (.l 39709) (.l 19391) (.l 59277)) (.n (.l 152379) (.l 12613) (.l 115025))) (.n (.n (.l 36155) (.l 19955) (.l 31838)) (.n (.l 37145) (.l 16635) (.l 82640)) (.n (.l 75215) (.l 16469) (.l 53203))) (.n (.n (.l 53968) (.l 29066) (.l 26931)) (.n (.l 39343) (.l 11874) (.l 139731)) (.n (.l 89581) (.l 12925) (.l 106710)))
private def k8c3_63 : KLTree := .n (.n (.n (.l 52223) (.l 25388) (.l 43999)) (.n (.l 33527) (.l 17096) (.l 49864)) (.n (.l 75923) (.l 13492) (.l 76283))) (.n (.n (.l 47007) (.l 15977) (.l 22137)) (.n (.l 46361) (.l 16664) (.l 56632)) (.n (.l 59020) (.l 12057) (.l 33486))) (.n (.n (.l 60668) (.l 24884) (.l 41767)) (.n (.l 36869) (.l 12730) (.l 94593)) (.n (.l 53762) (.l 15269) (.l 55348)))
private def k8c3_64 : KLTree := .n (.n (.n (.l 42374) (.l 30079) (.l 47656)) (.n (.l 41868) (.l 24360) (.l 55330)) (.n (.l 95982) (.l 17178) (.l 103073))) (.n (.n (.l 37428) (.l 22531) (.l 23534)) (.n (.l 33583) (.l 18666) (.l 68655)) (.n (.l 52537) (.l 18580) (.l 45602))) (.n (.n (.l 89508) (.l 17713) (.l 51124)) (.n (.l 30475) (.l 16128) (.l 149341)) (.n (.l 84567) (.l 11971) (.l 203654)))
private def k8c3_65 : KLTree := .n (.n (.n (.l 55680) (.l 34985) (.l 30228)) (.n (.l 40419) (.l 18312) (.l 57700)) (.n (.l 142259) (.l 11885) (.l 115103))) (.n (.n (.l 34685) (.l 20184) (.l 36064)) (.n (.l 36711) (.l 14106) (.l 109185)) (.n (.l 65922) (.l 11538) (.l 55641))) (.n (.n (.l 60828) (.l 27020) (.l 33901)) (.n (.l 49096) (.l 11251) (.l 112742)) (.n (.l 85332) (.l 11758) (.l 175380)))
private def k8c3_66 : KLTree := .n (.n (.n (.l 63628) (.l 35231) (.l 55440)) (.n (.l 41814) (.l 28933) (.l 53350)) (.n (.l 153018) (.l 14821) (.l 81008))) (.n (.n (.l 47689) (.l 22383) (.l 20791)) (.n (.l 62612) (.l 18162) (.l 67326)) (.n (.l 53871) (.l 15086) (.l 38206))) (.n (.n (.l 69522) (.l 47453) (.l 31393)) (.n (.l 44914) (.l 12508) (.l 103624)) (.n (.l 53773) (.l 13879) (.l 70193)))
private def k8c3_67 : KLTree := .n (.n (.n (.l 39226) (.l 33398) (.l 35834)) (.n (.l 46546) (.l 22191) (.l 51067)) (.n (.l 90201) (.l 12243) (.l 154966))) (.n (.n (.l 36389) (.l 39162) (.l 24055)) (.n (.l 46303) (.l 17999) (.l 83326)) (.n (.l 59825) (.l 14118) (.l 60144))) (.n (.n (.l 74026) (.l 19296) (.l 32788)) (.n (.l 31778) (.l 11723) (.l 111874)) (.n (.l 65956) (.l 10351) (.l 112109)))
private def k8c3_68 : KLTree := .n (.n (.n (.l 51872) (.l 48975) (.l 27875)) (.n (.l 52241) (.l 19681) (.l 66744)) (.n (.l 114570) (.l 11825) (.l 79912))) (.n (.n (.l 38113) (.l 19229) (.l 27566)) (.n (.l 42155) (.l 12648) (.l 81222)) (.n (.l 58254) (.l 15032) (.l 56018))) (.n (.n (.l 50082) (.l 20427) (.l 34665)) (.n (.l 37606) (.l 12354) (.l 76432)) (.n (.l 100744) (.l 14544) (.l 82593)))
private def k8c3_69 : KLTree := .n (.n (.n (.l 53491) (.l 45350) (.l 41914)) (.n (.l 33054) (.l 22988) (.l 58217)) (.n (.l 105223) (.l 11986) (.l 80398))) (.n (.n (.l 36680) (.l 22868) (.l 28136)) (.n (.l 60125) (.l 28691) (.l 54009)) (.n (.l 63255) (.l 11878) (.l 39851))) (.n (.n (.l 69974) (.l 27736) (.l 33553)) (.n (.l 44647) (.l 15452) (.l 71460)) (.n (.l 53865) (.l 12109) (.l 68060)))
private def k8c3_70 : KLTree := .n (.n (.n (.l 42584) (.l 27341) (.l 31368)) (.n (.l 38060) (.l 32006) (.l 49900)) (.n (.l 103020) (.l 13054) (.l 162035))) (.n (.n (.l 48197) (.l 18728) (.l 23746)) (.n (.l 45999) (.l 19856) (.l 83186)) (.n (.l 51831) (.l 18943) (.l 46736))) (.n (.n (.l 78070) (.l 17683) (.l 33836)) (.n (.l 39291) (.l 11951) (.l 211935)) (.n (.l 78241) (.l 10000) (.l 146231)))
private def k8c3_71 : KLTree := .n (.n (.n (.l 68476) (.l 35582) (.l 33232)) (.n (.l 35605) (.l 17415) (.l 55945)) (.n (.l 110076) (.l 10851) (.l 160832))) (.n (.n (.l 43728) (.l 20809) (.l 26458)) (.n (.l 33622) (.l 17701) (.l 90869)) (.n (.l 69585) (.l 15120) (.l 49437))) (.n (.n (.l 57374) (.l 25750) (.l 27246)) (.n (.l 33041) (.l 16104) (.l 110371)) (.n (.l 76395) (.l 10847) (.l 201555)))
private def k8c3_72 : KLTree := .n (.n (.n (.l 62169) (.l 25282) (.l 54392)) (.n (.l 36188) (.l 17238) (.l 55111)) (.n (.l 76820) (.l 12681) (.l 81227))) (.n (.n (.l 53651) (.l 15560) (.l 22346)) (.n (.l 46424) (.l 17831) (.l 54439)) (.n (.l 59900) (.l 13083) (.l 34227))) (.n (.n (.l 53423) (.l 24884) (.l 36466)) (.n (.l 39919) (.l 11129) (.l 83151)) (.n (.l 52395) (.l 15403) (.l 66543)))
private def k8c3_73 : KLTree := .n (.n (.n (.l 42925) (.l 25812) (.l 52784)) (.n (.l 46730) (.l 32495) (.l 68467)) (.n (.l 72492) (.l 14513) (.l 118430))) (.n (.n (.l 38184) (.l 23083) (.l 24921)) (.n (.l 32481) (.l 18337) (.l 59360)) (.n (.l 47336) (.l 26962) (.l 47426))) (.n (.n (.l 94197) (.l 18969) (.l 38063)) (.n (.l 32807) (.l 15093) (.l 114355)) (.n (.l 87411) (.l 10343) (.l 152181)))
private def k8c3_74 : KLTree := .n (.n (.n (.l 54528) (.l 39827) (.l 36862)) (.n (.l 37404) (.l 21807) (.l 74070)) (.n (.l 177863) (.l 11743) (.l 114200))) (.n (.n (.l 34265) (.l 20287) (.l 28843)) (.n (.l 37689) (.l 13872) (.l 144732)) (.n (.l 56766) (.l 11188) (.l 52211))) (.n (.n (.l 61587) (.l 34323) (.l 31954)) (.n (.l 35803) (.l 11802) (.l 84074)) (.n (.l 91308) (.l 15563) (.l 142972)))
private def k8c3_75 : KLTree := .n (.n (.n (.l 52415) (.l 35651) (.l 71249)) (.n (.l 37227) (.l 18763) (.l 64004)) (.n (.l 119192) (.l 12292) (.l 89907))) (.n (.n (.l 33895) (.l 18925) (.l 22097)) (.n (.l 72575) (.l 26355) (.l 55756)) (.n (.l 56994) (.l 12302) (.l 45229))) (.n (.n (.l 75931) (.l 35718) (.l 26588)) (.n (.l 50540) (.l 11645) (.l 84461)) (.n (.l 51452) (.l 12525) (.l 63918)))
private def k8c3_76 : KLTree := .n (.n (.n (.l 37049) (.l 24334) (.l 36292)) (.n (.l 37324) (.l 21907) (.l 54336)) (.n (.l 78998) (.l 13046) (.l 107248))) (.n (.n (.l 38538) (.l 24752) (.l 26268)) (.n (.l 58384) (.l 17172) (.l 79573)) (.n (.l 81689) (.l 15239) (.l 58108))) (.n (.n (.l 98698) (.l 17679) (.l 41715)) (.n (.l 33226) (.l 12294) (.l 122618)) (.n (.l 57502) (.l 10001) (.l 99558)))
private def k8c3_77 : KLTree := .n (.n (.n (.l 55227) (.l 46857) (.l 30179)) (.n (.l 45201) (.l 20009) (.l 91401)) (.n (.l 108540) (.l 13740) (.l 87400))) (.n (.n (.l 35517) (.l 17715) (.l 30867)) (.n (.l 44480) (.l 12886) (.l 83714)) (.n (.l 70204) (.l 15220) (.l 45973))) (.n (.n (.l 61393) (.l 21700) (.l 40502)) (.n (.l 36000) (.l 12519) (.l 80438)) (.n (.l 115804) (.l 12352) (.l 95509)))
private def k8c3_78 : KLTree := .n (.n (.n (.l 55758) (.l 34646) (.l 39173)) (.n (.l 33651) (.l 23024) (.l 55326)) (.n (.l 84257) (.l 11816) (.l 69162))) (.n (.n (.l 38079) (.l 17043) (.l 22594)) (.n (.l 81917) (.l 21834) (.l 59693)) (.n (.l 82741) (.l 11039) (.l 41392))) (.n (.n (.l 85888) (.l 25141) (.l 29908)) (.n (.l 45639) (.l 17642) (.l 79910)) (.n (.l 55177) (.l 13115) (.l 65621)))
private def k8c3_79 : KLTree := .n (.n (.n (.l 46487) (.l 23855) (.l 30962)) (.n (.l 36578) (.l 31011) (.l 48514)) (.n (.l 79310) (.l 12286) (.l 199856))) (.n (.n (.l 39041) (.l 18669) (.l 26356)) (.n (.l 37913) (.l 17235) (.l 93921)) (.n (.l 53560) (.l 23882) (.l 46407))) (.n (.n (.l 71706) (.l 16917) (.l 31606)) (.n (.l 32695) (.l 12240) (.l 163350)) (.n (.l 82835) (.l 10908) (.l 167155)))
private def k8c3_80 : KLTree := .n (.n (.n (.l 63468) (.l 35740) (.l 30949)) (.n (.l 37276) (.l 20195) (.l 50583)) (.n (.l 160371) (.l 11048) (.l 118506))) (.n (.n (.l 37006) (.l 27234) (.l 25467)) (.n (.l 35075) (.l 15280) (.l 84159)) (.n (.l 86073) (.l 12453) (.l 46475))) (.n (.n (.l 66281) (.l 25235) (.l 27943)) (.n (.l 35306) (.l 12155) (.l 113092)) (.n (.l 102194) (.l 11410) (.l 175144)))
private def k8c4_0 : KLTree := .n k8c3_0 k8c3_1 k8c3_2
private def k8c4_1 : KLTree := .n k8c3_3 k8c3_4 k8c3_5
private def k8c4_2 : KLTree := .n k8c3_6 k8c3_7 k8c3_8
private def k8c4_3 : KLTree := .n k8c3_9 k8c3_10 k8c3_11
private def k8c4_4 : KLTree := .n k8c3_12 k8c3_13 k8c3_14
private def k8c4_5 : KLTree := .n k8c3_15 k8c3_16 k8c3_17
private def k8c4_6 : KLTree := .n k8c3_18 k8c3_19 k8c3_20
private def k8c4_7 : KLTree := .n k8c3_21 k8c3_22 k8c3_23
private def k8c4_8 : KLTree := .n k8c3_24 k8c3_25 k8c3_26
private def k8c4_9 : KLTree := .n k8c3_27 k8c3_28 k8c3_29
private def k8c4_10 : KLTree := .n k8c3_30 k8c3_31 k8c3_32
private def k8c4_11 : KLTree := .n k8c3_33 k8c3_34 k8c3_35
private def k8c4_12 : KLTree := .n k8c3_36 k8c3_37 k8c3_38
private def k8c4_13 : KLTree := .n k8c3_39 k8c3_40 k8c3_41
private def k8c4_14 : KLTree := .n k8c3_42 k8c3_43 k8c3_44
private def k8c4_15 : KLTree := .n k8c3_45 k8c3_46 k8c3_47
private def k8c4_16 : KLTree := .n k8c3_48 k8c3_49 k8c3_50
private def k8c4_17 : KLTree := .n k8c3_51 k8c3_52 k8c3_53
private def k8c4_18 : KLTree := .n k8c3_54 k8c3_55 k8c3_56
private def k8c4_19 : KLTree := .n k8c3_57 k8c3_58 k8c3_59
private def k8c4_20 : KLTree := .n k8c3_60 k8c3_61 k8c3_62
private def k8c4_21 : KLTree := .n k8c3_63 k8c3_64 k8c3_65
private def k8c4_22 : KLTree := .n k8c3_66 k8c3_67 k8c3_68
private def k8c4_23 : KLTree := .n k8c3_69 k8c3_70 k8c3_71
private def k8c4_24 : KLTree := .n k8c3_72 k8c3_73 k8c3_74
private def k8c4_25 : KLTree := .n k8c3_75 k8c3_76 k8c3_77
private def k8c4_26 : KLTree := .n k8c3_78 k8c3_79 k8c3_80
private def k8c5_0 : KLTree := .n k8c4_0 k8c4_1 k8c4_2
private def k8c5_1 : KLTree := .n k8c4_3 k8c4_4 k8c4_5
private def k8c5_2 : KLTree := .n k8c4_6 k8c4_7 k8c4_8
private def k8c5_3 : KLTree := .n k8c4_9 k8c4_10 k8c4_11
private def k8c5_4 : KLTree := .n k8c4_12 k8c4_13 k8c4_14
private def k8c5_5 : KLTree := .n k8c4_15 k8c4_16 k8c4_17
private def k8c5_6 : KLTree := .n k8c4_18 k8c4_19 k8c4_20
private def k8c5_7 : KLTree := .n k8c4_21 k8c4_22 k8c4_23
private def k8c5_8 : KLTree := .n k8c4_24 k8c4_25 k8c4_26
private def k8c6_0 : KLTree := .n k8c5_0 k8c5_1 k8c5_2
private def k8c6_1 : KLTree := .n k8c5_3 k8c5_4 k8c5_5
private def k8c6_2 : KLTree := .n k8c5_6 k8c5_7 k8c5_8
private def k8c7_0 : KLTree := .n k8c6_0 k8c6_1 k8c6_2
private def k8w3_0 : KLTree := .n (.n (.n (.l 54731) (.l 25400) (.l 40348)) (.n (.l 36018) (.l 17238) (.l 52206)) (.n (.l 77181) (.l 12708) (.l 75609))) (.n (.n (.l 44565) (.l 16462) (.l 23048)) (.n (.l 42961) (.l 19091) (.l 67862)) (.n (.l 61673) (.l 13304) (.l 34205))) (.n (.n (.l 52424) (.l 27535) (.l 39620)) (.n (.l 39916) (.l 11129) (.l 83843)) (.n (.l 58667) (.l 18536) (.l 50484)))
private def k8w3_1 : KLTree := .n (.n (.n (.l 42216) (.l 27872) (.l 41919)) (.n (.l 38684) (.l 24710) (.l 55081)) (.n (.l 71578) (.l 16113) (.l 116795))) (.n (.n (.l 35698) (.l 17830) (.l 26605)) (.n (.l 34074) (.l 19080) (.l 63162)) (.n (.l 50071) (.l 18495) (.l 61657))) (.n (.n (.l 123580) (.l 16739) (.l 39493)) (.n (.l 31538) (.l 13882) (.l 101399)) (.n (.l 96904) (.l 10761) (.l 146382)))
private def k8w3_2 : KLTree := .n (.n (.n (.l 58043) (.l 50067) (.l 31193)) (.n (.l 36573) (.l 17747) (.l 48793)) (.n (.l 148682) (.l 11007) (.l 86589))) (.n (.n (.l 35938) (.l 19413) (.l 32126)) (.n (.l 40494) (.l 13924) (.l 131782)) (.n (.l 51487) (.l 10865) (.l 59119))) (.n (.n (.l 59835) (.l 26263) (.l 29643)) (.n (.l 47344) (.l 11178) (.l 107424)) (.n (.l 83656) (.l 14494) (.l 206290)))
private def k8w3_3 : KLTree := .n (.n (.n (.l 47550) (.l 44800) (.l 55721)) (.n (.l 36007) (.l 22875) (.l 54831)) (.n (.l 108271) (.l 14149) (.l 72189))) (.n (.n (.l 44657) (.l 18925) (.l 22557)) (.n (.l 48942) (.l 17056) (.l 53531)) (.n (.l 54561) (.l 13179) (.l 44801))) (.n (.n (.l 57049) (.l 31817) (.l 31561)) (.n (.l 56361) (.l 12047) (.l 82989)) (.n (.l 63989) (.l 14674) (.l 76383)))
private def k8w3_4 : KLTree := .n (.n (.n (.l 38502) (.l 32546) (.l 43428)) (.n (.l 35860) (.l 23887) (.l 53412)) (.n (.l 84678) (.l 11693) (.l 120139))) (.n (.n (.l 37267) (.l 22896) (.l 24705)) (.n (.l 45733) (.l 20451) (.l 71512)) (.n (.l 57845) (.l 15260) (.l 75661))) (.n (.n (.l 76216) (.l 17228) (.l 34977)) (.n (.l 35743) (.l 11545) (.l 155410)) (.n (.l 62097) (.l 10615) (.l 103260)))
private def k8w3_5 : KLTree := .n (.n (.n (.l 68569) (.l 58596) (.l 32816)) (.n (.l 49012) (.l 20259) (.l 71535)) (.n (.l 99208) (.l 12227) (.l 77874))) (.n (.n (.l 35686) (.l 18745) (.l 30525)) (.n (.l 37454) (.l 12169) (.l 87140)) (.n (.l 54220) (.l 19203) (.l 43121))) (.n (.n (.l 56243) (.l 18912) (.l 31509)) (.n (.l 43524) (.l 11663) (.l 75286)) (.n (.l 131380) (.l 11823) (.l 92346)))
private def k8w3_6 : KLTree := .n (.n (.n (.l 63274) (.l 27728) (.l 40294)) (.n (.l 34117) (.l 28271) (.l 57496)) (.n (.l 114407) (.l 12013) (.l 74635))) (.n (.n (.l 35461) (.l 17612) (.l 21703)) (.n (.l 63702) (.l 20879) (.l 56941)) (.n (.l 60664) (.l 11302) (.l 37329))) (.n (.n (.l 69863) (.l 33648) (.l 31496)) (.n (.l 37244) (.l 14647) (.l 85830)) (.n (.l 50910) (.l 13114) (.l 86434)))
private def k8w3_7 : KLTree := .n (.n (.n (.l 50597) (.l 23553) (.l 29675)) (.n (.l 35820) (.l 40699) (.l 46928)) (.n (.l 73946) (.l 12012) (.l 158792))) (.n (.n (.l 42246) (.l 16929) (.l 22929)) (.n (.l 50093) (.l 15631) (.l 79930)) (.n (.l 57046) (.l 16090) (.l 42879))) (.n (.n (.l 66585) (.l 21051) (.l 38358)) (.n (.l 32780) (.l 12240) (.l 144537)) (.n (.l 72042) (.l 11738) (.l 111319)))
private def k8w3_8 : KLTree := .n (.n (.n (.l 75167) (.l 32663) (.l 30635)) (.n (.l 39709) (.l 18497) (.l 56207)) (.n (.l 151994) (.l 11202) (.l 115025))) (.n (.n (.l 36155) (.l 19955) (.l 31838)) (.n (.l 37145) (.l 16635) (.l 82640)) (.n (.l 75215) (.l 16469) (.l 48837))) (.n (.n (.l 53968) (.l 23706) (.l 26854)) (.n (.l 39343) (.l 11874) (.l 139731)) (.n (.l 84265) (.l 12925) (.l 106710)))
private def k8w3_9 : KLTree := .n (.n (.n (.l 52223) (.l 24986) (.l 43999)) (.n (.l 33527) (.l 17096) (.l 49864)) (.n (.l 75923) (.l 13492) (.l 76283))) (.n (.n (.l 47007) (.l 15977) (.l 22137)) (.n (.l 46361) (.l 16664) (.l 55220)) (.n (.l 59020) (.l 12057) (.l 33486))) (.n (.n (.l 51993) (.l 24884) (.l 41767)) (.n (.l 36869) (.l 12721) (.l 88878)) (.n (.l 53762) (.l 14762) (.l 55348)))
private def k8w3_10 : KLTree := .n (.n (.n (.l 42374) (.l 27556) (.l 47218)) (.n (.l 41064) (.l 24360) (.l 55330)) (.n (.l 83065) (.l 17178) (.l 103073))) (.n (.n (.l 34025) (.l 19160) (.l 23534)) (.n (.l 33096) (.l 17590) (.l 68655)) (.n (.l 48599) (.l 18495) (.l 45602))) (.n (.n (.l 89508) (.l 17713) (.l 51124)) (.n (.l 30475) (.l 15844) (.l 109010)) (.n (.l 79796) (.l 11971) (.l 203654)))
private def k8w3_11 : KLTree := .n (.n (.n (.l 50684) (.l 34985) (.l 30228)) (.n (.l 39734) (.l 18039) (.l 57700)) (.n (.l 142259) (.l 11885) (.l 114684))) (.n (.n (.l 34046) (.l 19703) (.l 30560)) (.n (.l 36711) (.l 14106) (.l 102871)) (.n (.l 56945) (.l 10663) (.l 52557))) (.n (.n (.l 60828) (.l 27020) (.l 30014)) (.n (.l 44101) (.l 11251) (.l 104312)) (.n (.l 75615) (.l 11758) (.l 148684)))
private def k8w3_12 : KLTree := .n (.n (.n (.l 60364) (.l 35231) (.l 51619)) (.n (.l 41814) (.l 24258) (.l 53350)) (.n (.l 136019) (.l 12259) (.l 74216))) (.n (.n (.l 38724) (.l 22383) (.l 20791)) (.n (.l 57596) (.l 18162) (.l 55899)) (.n (.l 53871) (.l 14619) (.l 38206))) (.n (.n (.l 69522) (.l 35718) (.l 31393)) (.n (.l 44914) (.l 12508) (.l 103624)) (.n (.l 53773) (.l 13879) (.l 65467)))
private def k8w3_13 : KLTree := .n (.n (.n (.l 38498) (.l 26102) (.l 35834)) (.n (.l 43055) (.l 22191) (.l 51067)) (.n (.l 90201) (.l 12243) (.l 154966))) (.n (.n (.l 36389) (.l 28332) (.l 24055)) (.n (.l 46303) (.l 17999) (.l 77866)) (.n (.l 57539) (.l 14118) (.l 60144))) (.n (.n (.l 74026) (.l 19296) (.l 32788)) (.n (.l 30472) (.l 11723) (.l 111824)) (.n (.l 65956) (.l 10351) (.l 108076)))
private def k8w3_14 : KLTree := .n (.n (.n (.l 51872) (.l 48975) (.l 27875)) (.n (.l 52241) (.l 19681) (.l 63120)) (.n (.l 108062) (.l 11825) (.l 79912))) (.n (.n (.l 38113) (.l 17942) (.l 27566)) (.n (.l 40112) (.l 12648) (.l 80336)) (.n (.l 58254) (.l 15032) (.l 56018))) (.n (.n (.l 50082) (.l 20427) (.l 34665)) (.n (.l 36833) (.l 11719) (.l 76432)) (.n (.l 96642) (.l 11823) (.l 73674)))
private def k8w3_15 : KLTree := .n (.n (.n (.l 53491) (.l 37455) (.l 41914)) (.n (.l 33054) (.l 22988) (.l 58217)) (.n (.l 105223) (.l 11763) (.l 80398))) (.n (.n (.l 36680) (.l 18656) (.l 22594)) (.n (.l 56238) (.l 24736) (.l 53406)) (.n (.l 63255) (.l 11878) (.l 37933))) (.n (.n (.l 69974) (.l 27736) (.l 32652)) (.n (.l 44647) (.l 15452) (.l 71460)) (.n (.l 53865) (.l 12109) (.l 68060)))
private def k8w3_16 : KLTree := .n (.n (.n (.l 42584) (.l 27341) (.l 30097)) (.n (.l 38060) (.l 29465) (.l 47420)) (.n (.l 103020) (.l 13054) (.l 144793))) (.n (.n (.l 48197) (.l 18728) (.l 23746)) (.n (.l 45999) (.l 19856) (.l 79594)) (.n (.l 51831) (.l 18943) (.l 46736))) (.n (.n (.l 72590) (.l 17683) (.l 33836)) (.n (.l 36448) (.l 11951) (.l 202644)) (.n (.l 78241) (.l 10000) (.l 123127)))
private def k8w3_17 : KLTree := .n (.n (.n (.l 68476) (.l 35582) (.l 33232)) (.n (.l 35605) (.l 16466) (.l 54802)) (.n (.l 106252) (.l 10851) (.l 146185))) (.n (.n (.l 43728) (.l 20809) (.l 23845)) (.n (.l 33622) (.l 13994) (.l 90869)) (.n (.l 69585) (.l 15120) (.l 47711))) (.n (.n (.l 54855) (.l 21492) (.l 27246)) (.n (.l 33041) (.l 12217) (.l 110371)) (.n (.l 75475) (.l 10847) (.l 201555)))
private def k8w3_18 : KLTree := .n (.n (.n (.l 62169) (.l 25282) (.l 53811)) (.n (.l 36188) (.l 17238) (.l 53423)) (.n (.l 76820) (.l 12681) (.l 78526))) (.n (.n (.l 53651) (.l 15560) (.l 22346)) (.n (.l 46424) (.l 17831) (.l 54439)) (.n (.l 59900) (.l 12380) (.l 32397))) (.n (.n (.l 52597) (.l 24884) (.l 36466)) (.n (.l 39247) (.l 11129) (.l 83151)) (.n (.l 52395) (.l 15403) (.l 56925)))
private def k8w3_19 : KLTree := .n (.n (.n (.l 42925) (.l 25812) (.l 52784)) (.n (.l 38603) (.l 26790) (.l 66126)) (.n (.l 69613) (.l 14275) (.l 118430))) (.n (.n (.l 35157) (.l 18580) (.l 24921)) (.n (.l 32481) (.l 18337) (.l 59360)) (.n (.l 47336) (.l 26962) (.l 47426))) (.n (.n (.l 94197) (.l 18146) (.l 38063)) (.n (.l 32336) (.l 12826) (.l 114355)) (.n (.l 82091) (.l 10343) (.l 152181)))
private def k8w3_20 : KLTree := .n (.n (.n (.l 54222) (.l 39827) (.l 36862)) (.n (.l 37007) (.l 21807) (.l 67089)) (.n (.l 177863) (.l 11743) (.l 103166))) (.n (.n (.l 34265) (.l 20287) (.l 28843)) (.n (.l 37689) (.l 13872) (.l 113514)) (.n (.l 56766) (.l 11188) (.l 52211))) (.n (.n (.l 61587) (.l 31903) (.l 31954)) (.n (.l 35803) (.l 11802) (.l 84074)) (.n (.l 76987) (.l 15563) (.l 142972)))
private def k8w3_21 : KLTree := .n (.n (.n (.l 52415) (.l 35651) (.l 71249)) (.n (.l 37227) (.l 18763) (.l 55359)) (.n (.l 106996) (.l 11777) (.l 89907))) (.n (.n (.l 33895) (.l 18925) (.l 22097)) (.n (.l 65882) (.l 19479) (.l 53531)) (.n (.l 56994) (.l 12302) (.l 45229))) (.n (.n (.l 73714) (.l 35718) (.l 26588)) (.n (.l 46860) (.l 11645) (.l 82295)) (.n (.l 51452) (.l 12233) (.l 63918)))
private def k8w3_22 : KLTree := .n (.n (.n (.l 37049) (.l 24334) (.l 31692)) (.n (.l 37324) (.l 21907) (.l 54336)) (.n (.l 78428) (.l 13046) (.l 107248))) (.n (.n (.l 38538) (.l 24752) (.l 24121)) (.n (.l 58384) (.l 17172) (.l 79573)) (.n (.l 68030) (.l 15239) (.l 58108))) (.n (.n (.l 98698) (.l 17679) (.l 41538)) (.n (.l 33226) (.l 11172) (.l 122618)) (.n (.l 57502) (.l 10001) (.l 99558)))
private def k8w3_23 : KLTree := .n (.n (.n (.l 55227) (.l 46857) (.l 30179)) (.n (.l 43438) (.l 20009) (.l 81444)) (.n (.l 108540) (.l 12727) (.l 78023))) (.n (.n (.l 35517) (.l 17715) (.l 28158)) (.n (.l 44480) (.l 12646) (.l 83714)) (.n (.l 56495) (.l 15220) (.l 45973))) (.n (.n (.l 56630) (.l 21700) (.l 37472)) (.n (.l 36000) (.l 12519) (.l 74569)) (.n (.l 108473) (.l 12097) (.l 95509)))
private def k8w3_24 : KLTree := .n (.n (.n (.l 55758) (.l 34646) (.l 39173)) (.n (.l 33651) (.l 23024) (.l 55326)) (.n (.l 84239) (.l 11816) (.l 69162))) (.n (.n (.l 38079) (.l 17043) (.l 22594)) (.n (.l 81917) (.l 21834) (.l 59693)) (.n (.l 63256) (.l 11039) (.l 36743))) (.n (.n (.l 85888) (.l 24838) (.l 29908)) (.n (.l 42236) (.l 17642) (.l 77553)) (.n (.l 55177) (.l 12893) (.l 65621)))
private def k8w3_25 : KLTree := .n (.n (.n (.l 46487) (.l 22905) (.l 30174)) (.n (.l 36578) (.l 31011) (.l 48514)) (.n (.l 79310) (.l 12155) (.l 199856))) (.n (.n (.l 39041) (.l 18669) (.l 26356)) (.n (.l 37913) (.l 15631) (.l 93921)) (.n (.l 53560) (.l 21675) (.l 46380))) (.n (.n (.l 67446) (.l 16917) (.l 31606)) (.n (.l 31512) (.l 12240) (.l 153677)) (.n (.l 82835) (.l 10908) (.l 162341)))
private def k8w3_26 : KLTree := .n (.n (.n (.l 63468) (.l 33643) (.l 30949)) (.n (.l 37276) (.l 18625) (.l 50583)) (.n (.l 120937) (.l 11048) (.l 118506))) (.n (.n (.l 35680) (.l 20634) (.l 25467)) (.n (.l 34419) (.l 15280) (.l 84159)) (.n (.l 86073) (.l 12453) (.l 44241))) (.n (.n (.l 66281) (.l 25235) (.l 27943)) (.n (.l 35306) (.l 11717) (.l 109444)) (.n (.l 102194) (.l 11410) (.l 151305)))
private def k8w4_0 : KLTree := .n k8w3_0 k8w3_1 k8w3_2
private def k8w4_1 : KLTree := .n k8w3_3 k8w3_4 k8w3_5
private def k8w4_2 : KLTree := .n k8w3_6 k8w3_7 k8w3_8
private def k8w4_3 : KLTree := .n k8w3_9 k8w3_10 k8w3_11
private def k8w4_4 : KLTree := .n k8w3_12 k8w3_13 k8w3_14
private def k8w4_5 : KLTree := .n k8w3_15 k8w3_16 k8w3_17
private def k8w4_6 : KLTree := .n k8w3_18 k8w3_19 k8w3_20
private def k8w4_7 : KLTree := .n k8w3_21 k8w3_22 k8w3_23
private def k8w4_8 : KLTree := .n k8w3_24 k8w3_25 k8w3_26
private def k8w5_0 : KLTree := .n k8w4_0 k8w4_1 k8w4_2
private def k8w5_1 : KLTree := .n k8w4_3 k8w4_4 k8w4_5
private def k8w5_2 : KLTree := .n k8w4_6 k8w4_7 k8w4_8
private def k8w6_0 : KLTree := .n k8w5_0 k8w5_1 k8w5_2

private theorem k8zip3_0 : KLTree.checkZip 3 k8c3_0 k8c3_27 k8c3_54 k8w3_0 = true := by rfl
private theorem k8zip3_1 : KLTree.checkZip 3 k8c3_1 k8c3_28 k8c3_55 k8w3_1 = true := by rfl
private theorem k8zip3_2 : KLTree.checkZip 3 k8c3_2 k8c3_29 k8c3_56 k8w3_2 = true := by rfl
private theorem k8zip3_3 : KLTree.checkZip 3 k8c3_3 k8c3_30 k8c3_57 k8w3_3 = true := by rfl
private theorem k8zip3_4 : KLTree.checkZip 3 k8c3_4 k8c3_31 k8c3_58 k8w3_4 = true := by rfl
private theorem k8zip3_5 : KLTree.checkZip 3 k8c3_5 k8c3_32 k8c3_59 k8w3_5 = true := by rfl
private theorem k8zip3_6 : KLTree.checkZip 3 k8c3_6 k8c3_33 k8c3_60 k8w3_6 = true := by rfl
private theorem k8zip3_7 : KLTree.checkZip 3 k8c3_7 k8c3_34 k8c3_61 k8w3_7 = true := by rfl
private theorem k8zip3_8 : KLTree.checkZip 3 k8c3_8 k8c3_35 k8c3_62 k8w3_8 = true := by rfl
private theorem k8zip3_9 : KLTree.checkZip 3 k8c3_9 k8c3_36 k8c3_63 k8w3_9 = true := by rfl
private theorem k8zip3_10 : KLTree.checkZip 3 k8c3_10 k8c3_37 k8c3_64 k8w3_10 = true := by rfl
private theorem k8zip3_11 : KLTree.checkZip 3 k8c3_11 k8c3_38 k8c3_65 k8w3_11 = true := by rfl
private theorem k8zip3_12 : KLTree.checkZip 3 k8c3_12 k8c3_39 k8c3_66 k8w3_12 = true := by rfl
private theorem k8zip3_13 : KLTree.checkZip 3 k8c3_13 k8c3_40 k8c3_67 k8w3_13 = true := by rfl
private theorem k8zip3_14 : KLTree.checkZip 3 k8c3_14 k8c3_41 k8c3_68 k8w3_14 = true := by rfl
private theorem k8zip3_15 : KLTree.checkZip 3 k8c3_15 k8c3_42 k8c3_69 k8w3_15 = true := by rfl
private theorem k8zip3_16 : KLTree.checkZip 3 k8c3_16 k8c3_43 k8c3_70 k8w3_16 = true := by rfl
private theorem k8zip3_17 : KLTree.checkZip 3 k8c3_17 k8c3_44 k8c3_71 k8w3_17 = true := by rfl
private theorem k8zip3_18 : KLTree.checkZip 3 k8c3_18 k8c3_45 k8c3_72 k8w3_18 = true := by rfl
private theorem k8zip3_19 : KLTree.checkZip 3 k8c3_19 k8c3_46 k8c3_73 k8w3_19 = true := by rfl
private theorem k8zip3_20 : KLTree.checkZip 3 k8c3_20 k8c3_47 k8c3_74 k8w3_20 = true := by rfl
private theorem k8zip3_21 : KLTree.checkZip 3 k8c3_21 k8c3_48 k8c3_75 k8w3_21 = true := by rfl
private theorem k8zip3_22 : KLTree.checkZip 3 k8c3_22 k8c3_49 k8c3_76 k8w3_22 = true := by rfl
private theorem k8zip3_23 : KLTree.checkZip 3 k8c3_23 k8c3_50 k8c3_77 k8w3_23 = true := by rfl
private theorem k8zip3_24 : KLTree.checkZip 3 k8c3_24 k8c3_51 k8c3_78 k8w3_24 = true := by rfl
private theorem k8zip3_25 : KLTree.checkZip 3 k8c3_25 k8c3_52 k8c3_79 k8w3_25 = true := by rfl
private theorem k8zip3_26 : KLTree.checkZip 3 k8c3_26 k8c3_53 k8c3_80 k8w3_26 = true := by rfl
private theorem k8zip4_0 : KLTree.checkZip 4 k8c4_0 k8c4_9 k8c4_18 k8w4_0 = true :=
  klTree_checkZip_node k8zip3_0 k8zip3_1 k8zip3_2
private theorem k8zip4_1 : KLTree.checkZip 4 k8c4_1 k8c4_10 k8c4_19 k8w4_1 = true :=
  klTree_checkZip_node k8zip3_3 k8zip3_4 k8zip3_5
private theorem k8zip4_2 : KLTree.checkZip 4 k8c4_2 k8c4_11 k8c4_20 k8w4_2 = true :=
  klTree_checkZip_node k8zip3_6 k8zip3_7 k8zip3_8
private theorem k8zip4_3 : KLTree.checkZip 4 k8c4_3 k8c4_12 k8c4_21 k8w4_3 = true :=
  klTree_checkZip_node k8zip3_9 k8zip3_10 k8zip3_11
private theorem k8zip4_4 : KLTree.checkZip 4 k8c4_4 k8c4_13 k8c4_22 k8w4_4 = true :=
  klTree_checkZip_node k8zip3_12 k8zip3_13 k8zip3_14
private theorem k8zip4_5 : KLTree.checkZip 4 k8c4_5 k8c4_14 k8c4_23 k8w4_5 = true :=
  klTree_checkZip_node k8zip3_15 k8zip3_16 k8zip3_17
private theorem k8zip4_6 : KLTree.checkZip 4 k8c4_6 k8c4_15 k8c4_24 k8w4_6 = true :=
  klTree_checkZip_node k8zip3_18 k8zip3_19 k8zip3_20
private theorem k8zip4_7 : KLTree.checkZip 4 k8c4_7 k8c4_16 k8c4_25 k8w4_7 = true :=
  klTree_checkZip_node k8zip3_21 k8zip3_22 k8zip3_23
private theorem k8zip4_8 : KLTree.checkZip 4 k8c4_8 k8c4_17 k8c4_26 k8w4_8 = true :=
  klTree_checkZip_node k8zip3_24 k8zip3_25 k8zip3_26
private theorem k8zip5_0 : KLTree.checkZip 5 k8c5_0 k8c5_3 k8c5_6 k8w5_0 = true :=
  klTree_checkZip_node k8zip4_0 k8zip4_1 k8zip4_2
private theorem k8zip5_1 : KLTree.checkZip 5 k8c5_1 k8c5_4 k8c5_7 k8w5_1 = true :=
  klTree_checkZip_node k8zip4_3 k8zip4_4 k8zip4_5
private theorem k8zip5_2 : KLTree.checkZip 5 k8c5_2 k8c5_5 k8c5_8 k8w5_2 = true :=
  klTree_checkZip_node k8zip4_6 k8zip4_7 k8zip4_8
private theorem k8zip6_0 : KLTree.checkZip 6 k8c6_0 k8c6_1 k8c6_2 k8w6_0 = true :=
  klTree_checkZip_node k8zip5_0 k8zip5_1 k8zip5_2

private theorem k8chk4_0 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 0 k8c4_0 = true := by rfl
private theorem k8chk4_1 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 81 k8c4_1 = true := by rfl
private theorem k8chk4_2 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 162 k8c4_2 = true := by rfl
private theorem k8chk4_3 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 243 k8c4_3 = true := by rfl
private theorem k8chk4_4 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 324 k8c4_4 = true := by rfl
private theorem k8chk4_5 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 405 k8c4_5 = true := by rfl
private theorem k8chk4_6 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 486 k8c4_6 = true := by rfl
private theorem k8chk4_7 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 567 k8c4_7 = true := by rfl
private theorem k8chk4_8 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 648 k8c4_8 = true := by rfl
private theorem k8chk4_9 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 729 k8c4_9 = true := by rfl
private theorem k8chk4_10 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 810 k8c4_10 = true := by rfl
private theorem k8chk4_11 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 891 k8c4_11 = true := by rfl
private theorem k8chk4_12 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 972 k8c4_12 = true := by rfl
private theorem k8chk4_13 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1053 k8c4_13 = true := by rfl
private theorem k8chk4_14 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1134 k8c4_14 = true := by rfl
private theorem k8chk4_15 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1215 k8c4_15 = true := by rfl
private theorem k8chk4_16 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1296 k8c4_16 = true := by rfl
private theorem k8chk4_17 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1377 k8c4_17 = true := by rfl
private theorem k8chk4_18 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1458 k8c4_18 = true := by rfl
private theorem k8chk4_19 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1539 k8c4_19 = true := by rfl
private theorem k8chk4_20 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1620 k8c4_20 = true := by rfl
private theorem k8chk4_21 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1701 k8c4_21 = true := by rfl
private theorem k8chk4_22 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1782 k8c4_22 = true := by rfl
private theorem k8chk4_23 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1863 k8c4_23 = true := by rfl
private theorem k8chk4_24 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 1944 k8c4_24 = true := by rfl
private theorem k8chk4_25 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 2025 k8c4_25 = true := by rfl
private theorem k8chk4_26 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 4 2106 k8c4_26 = true := by rfl
private theorem k8chk5_0 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 0 k8c5_0 = true :=
  klCheckSub_node k8chk4_0 k8chk4_1 k8chk4_2
private theorem k8chk5_1 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 243 k8c5_1 = true :=
  klCheckSub_node k8chk4_3 k8chk4_4 k8chk4_5
private theorem k8chk5_2 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 486 k8c5_2 = true :=
  klCheckSub_node k8chk4_6 k8chk4_7 k8chk4_8
private theorem k8chk5_3 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 729 k8c5_3 = true :=
  klCheckSub_node k8chk4_9 k8chk4_10 k8chk4_11
private theorem k8chk5_4 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 972 k8c5_4 = true :=
  klCheckSub_node k8chk4_12 k8chk4_13 k8chk4_14
private theorem k8chk5_5 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 1215 k8c5_5 = true :=
  klCheckSub_node k8chk4_15 k8chk4_16 k8chk4_17
private theorem k8chk5_6 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 1458 k8c5_6 = true :=
  klCheckSub_node k8chk4_18 k8chk4_19 k8chk4_20
private theorem k8chk5_7 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 1701 k8c5_7 = true :=
  klCheckSub_node k8chk4_21 k8chk4_22 k8chk4_23
private theorem k8chk5_8 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 5 1944 k8c5_8 = true :=
  klCheckSub_node k8chk4_24 k8chk4_25 k8chk4_26
private theorem k8chk6_0 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 6 0 k8c6_0 = true :=
  klCheckSub_node k8chk5_0 k8chk5_1 k8chk5_2
private theorem k8chk6_1 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 6 729 k8c6_1 = true :=
  klCheckSub_node k8chk5_3 k8chk5_4 k8chk5_5
private theorem k8chk6_2 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 6 1458 k8c6_2 = true :=
  klCheckSub_node k8chk5_6 k8chk5_7 k8chk5_8
private theorem k8chk7_0 : klCheckSub 729 100000 32971 79418 138309 288847 k8c7_0 k8w6_0 8 7 7 0 k8c7_0 = true :=
  klCheckSub_node k8chk6_0 k8chk6_1 k8chk6_2

private theorem k8_ok : k8Params.ok = true := by decide

/-- Verified `K=8 (mod 6561, 2187 states, γ = 4/5)` polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_four_fifths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 4 ≤ C * (piOne X) ^ 5 :=
  cert_nat_of_root_chk k8Params k8c7_0 k8w6_0 k8_ok
    (klTree_root_zipMin3 6 k8c6_0 k8c6_1 k8c6_2 k8w6_0 k8zip6_0)
    k8chk7_0 rfl rfl rfl rfl

/-- Verified `K=8 (mod 6561, 2187 states, γ = 4/5)` `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_four_fifths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (4 / 5 : ℝ) ≤ (piOne X : ℝ) :=
  cert_real_of_nat (by decide) (4 / 5 : ℝ) (by norm_num) piOne_lower_bound_four_fifths_nat

private def k9Params : KLParams where
  k := 9; a := 81; b := 100; d4 := 130; d34 := 27; d32 := 38; t0 := 65
  rhoN := 377; rhoD := 373; muN := 116; muD := 115
  wl := 100000; w4 := 32447; w34 := 79154; w32 := 138958; cmx := 413486

private def k9c3_0 : KLTree := .n (.n (.n (.l 56908) (.l 25565) (.l 41361)) (.n (.l 36861) (.l 18620) (.l 56035)) (.n (.l 79051) (.l 13360) (.l 81117))) (.n (.n (.l 44576) (.l 18248) (.l 24068)) (.n (.l 48072) (.l 20193) (.l 68440)) (.n (.l 64893) (.l 14555) (.l 34572))) (.n (.n (.l 57645) (.l 28518) (.l 42755)) (.n (.l 41349) (.l 15099) (.l 95623)) (.n (.l 63491) (.l 18821) (.l 52758)))
private def k9c3_1 : KLTree := .n (.n (.n (.l 42765) (.l 31044) (.l 48017)) (.n (.l 41434) (.l 35069) (.l 61145)) (.n (.l 81974) (.l 15941) (.l 130644))) (.n (.n (.l 37599) (.l 17919) (.l 32283)) (.n (.l 40240) (.l 27000) (.l 74766)) (.n (.l 56499) (.l 21412) (.l 69854))) (.n (.n (.l 189213) (.l 17223) (.l 42774)) (.n (.l 33251) (.l 14015) (.l 114584)) (.n (.l 125906) (.l 11708) (.l 162946)))
private def k9c3_2 : KLTree := .n (.n (.n (.l 62495) (.l 63438) (.l 31964)) (.n (.l 41111) (.l 20290) (.l 52925)) (.n (.l 223791) (.l 12727) (.l 104286))) (.n (.n (.l 38267) (.l 22386) (.l 38275)) (.n (.l 45119) (.l 14221) (.l 189354)) (.n (.l 59343) (.l 11681) (.l 63087))) (.n (.n (.l 65348) (.l 27062) (.l 31178)) (.n (.l 52637) (.l 11652) (.l 142796)) (.n (.l 88150) (.l 15461) (.l 218018)))
private def k9c3_3 : KLTree := .n (.n (.n (.l 47613) (.l 48926) (.l 81119)) (.n (.l 39057) (.l 28870) (.l 57249)) (.n (.l 123947) (.l 17006) (.l 74458))) (.n (.n (.l 46794) (.l 19051) (.l 23334)) (.n (.l 51240) (.l 17788) (.l 55461)) (.n (.l 57774) (.l 13646) (.l 46773))) (.n (.n (.l 65131) (.l 37423) (.l 32491)) (.n (.l 67196) (.l 12982) (.l 90038)) (.n (.l 71834) (.l 14801) (.l 82344)))
private def k9c3_4 : KLTree := .n (.n (.n (.l 39716) (.l 34025) (.l 45007)) (.n (.l 36440) (.l 25501) (.l 66503)) (.n (.l 95937) (.l 11719) (.l 142288))) (.n (.n (.l 44270) (.l 26116) (.l 29656)) (.n (.l 46877) (.l 21002) (.l 72564)) (.n (.l 59211) (.l 15972) (.l 85707))) (.n (.n (.l 108340) (.l 18337) (.l 44685)) (.n (.l 37144) (.l 11624) (.l 176738)) (.n (.l 65541) (.l 11549) (.l 106951)))
private def k9c3_5 : KLTree := .n (.n (.n (.l 77944) (.l 84060) (.l 33193)) (.n (.l 49391) (.l 20992) (.l 74902)) (.n (.l 142863) (.l 13644) (.l 80792))) (.n (.n (.l 36978) (.l 19380) (.l 35022)) (.n (.l 38900) (.l 12483) (.l 92115)) (.n (.l 55487) (.l 25593) (.l 50332))) (.n (.n (.l 71437) (.l 19151) (.l 34693)) (.n (.l 45456) (.l 12376) (.l 96878)) (.n (.l 136248) (.l 11910) (.l 114363)))
private def k9c3_6 : KLTree := .n (.n (.n (.l 83472) (.l 27982) (.l 41863)) (.n (.l 39405) (.l 47540) (.l 58670)) (.n (.l 128860) (.l 11988) (.l 96411))) (.n (.n (.l 39043) (.l 18418) (.l 22133)) (.n (.l 66251) (.l 21643) (.l 60866)) (.n (.l 66918) (.l 10974) (.l 40560))) (.n (.n (.l 80774) (.l 35405) (.l 37472)) (.n (.l 42098) (.l 15681) (.l 88671)) (.n (.l 53341) (.l 14163) (.l 125362)))
private def k9c3_7 : KLTree := .n (.n (.n (.l 54520) (.l 25681) (.l 31323)) (.n (.l 37247) (.l 37928) (.l 52347)) (.n (.l 84993) (.l 12449) (.l 228428))) (.n (.n (.l 43453) (.l 17587) (.l 26142)) (.n (.l 52364) (.l 16294) (.l 115958)) (.n (.l 71227) (.l 16333) (.l 44892))) (.n (.n (.l 79151) (.l 21574) (.l 40609)) (.n (.l 36343) (.l 12728) (.l 150820)) (.n (.l 93861) (.l 12158) (.l 115081)))
private def k9c3_8 : KLTree := .n (.n (.n (.l 84392) (.l 36097) (.l 33450)) (.n (.l 42714) (.l 21054) (.l 58952)) (.n (.l 195772) (.l 11067) (.l 133114))) (.n (.n (.l 40491) (.l 22030) (.l 45019)) (.n (.l 38004) (.l 18464) (.l 99382)) (.n (.l 91160) (.l 17362) (.l 53516))) (.n (.n (.l 62792) (.l 24088) (.l 27152)) (.n (.l 44043) (.l 12842) (.l 194887)) (.n (.l 101636) (.l 14734) (.l 163065)))
private def k9c3_9 : KLTree := .n (.n (.n (.l 69920) (.l 30185) (.l 44886)) (.n (.l 39484) (.l 17350) (.l 59479)) (.n (.l 80857) (.l 14668) (.l 87002))) (.n (.n (.l 64129) (.l 18317) (.l 22920)) (.n (.l 50294) (.l 18398) (.l 57006)) (.n (.l 69251) (.l 12424) (.l 33887))) (.n (.n (.l 54645) (.l 26523) (.l 43091)) (.n (.l 43715) (.l 13496) (.l 98909)) (.n (.l 63208) (.l 15717) (.l 61320)))
private def k9c3_10 : KLTree := .n (.n (.n (.l 44088) (.l 31647) (.l 59594)) (.n (.l 42056) (.l 24692) (.l 57113)) (.n (.l 86732) (.l 23701) (.l 127216))) (.n (.n (.l 35139) (.l 25181) (.l 25314)) (.n (.l 36261) (.l 20067) (.l 78384)) (.n (.l 49079) (.l 18566) (.l 47667))) (.n (.n (.l 99492) (.l 17845) (.l 60722)) (.n (.l 31580) (.l 18320) (.l 124969)) (.n (.l 83665) (.l 12925) (.l 232406)))
private def k9c3_11 : KLTree := .n (.n (.n (.l 53163) (.l 36330) (.l 30242)) (.n (.l 40753) (.l 17930) (.l 73029)) (.n (.l 159240) (.l 15024) (.l 122496))) (.n (.n (.l 36171) (.l 20847) (.l 32537)) (.n (.l 38090) (.l 14739) (.l 104922)) (.n (.l 62447) (.l 11380) (.l 66092))) (.n (.n (.l 65646) (.l 27375) (.l 30709)) (.n (.l 47911) (.l 12061) (.l 108724)) (.n (.l 78568) (.l 11997) (.l 165095)))
private def k9c3_12 : KLTree := .n (.n (.n (.l 66263) (.l 37058) (.l 52996)) (.n (.l 43530) (.l 25929) (.l 54611)) (.n (.l 151048) (.l 14506) (.l 84133))) (.n (.n (.l 42522) (.l 22721) (.l 21439)) (.n (.l 71064) (.l 22296) (.l 58423)) (.n (.l 54678) (.l 17629) (.l 40890))) (.n (.n (.l 89237) (.l 36894) (.l 37024)) (.n (.l 48760) (.l 13180) (.l 134185)) (.n (.l 56303) (.l 15592) (.l 72964)))
private def k9c3_13 : KLTree := .n (.n (.n (.l 40208) (.l 27995) (.l 39693)) (.n (.l 52671) (.l 29966) (.l 61190)) (.n (.l 96804) (.l 14613) (.l 150782))) (.n (.n (.l 36947) (.l 27094) (.l 30120)) (.n (.l 50388) (.l 20950) (.l 102897)) (.n (.l 59662) (.l 16518) (.l 66660))) (.n (.n (.l 76295) (.l 23975) (.l 33571)) (.n (.l 31080) (.l 12251) (.l 119217)) (.n (.l 68693) (.l 10197) (.l 112432)))
private def k9c3_14 : KLTree := .n (.n (.n (.l 55081) (.l 51217) (.l 28666)) (.n (.l 53970) (.l 21119) (.l 69457)) (.n (.l 163842) (.l 12867) (.l 84181))) (.n (.n (.l 40180) (.l 19581) (.l 28053)) (.n (.l 42317) (.l 12419) (.l 85702)) (.n (.l 73799) (.l 17335) (.l 65228))) (.n (.n (.l 53101) (.l 21530) (.l 41104)) (.n (.l 42280) (.l 12176) (.l 82263)) (.n (.l 115596) (.l 14748) (.l 85238)))
private def k9c3_15 : KLTree := .n (.n (.n (.l 57831) (.l 39494) (.l 47903)) (.n (.l 35478) (.l 26583) (.l 60225)) (.n (.l 115373) (.l 12743) (.l 83319))) (.n (.n (.l 40270) (.l 18664) (.l 40386)) (.n (.l 63053) (.l 35728) (.l 56238)) (.n (.l 64845) (.l 12492) (.l 40577))) (.n (.n (.l 72185) (.l 42197) (.l 33801)) (.n (.l 45877) (.l 15548) (.l 73684)) (.n (.l 64626) (.l 12743) (.l 71259)))
private def k9c3_16 : KLTree := .n (.n (.n (.l 45315) (.l 32868) (.l 32455)) (.n (.l 40272) (.l 29893) (.l 49141)) (.n (.l 105803) (.l 13433) (.l 164616))) (.n (.n (.l 51003) (.l 23071) (.l 26172)) (.n (.l 47734) (.l 21416) (.l 82114)) (.n (.l 52227) (.l 20763) (.l 48054))) (.n (.n (.l 78853) (.l 18892) (.l 36008)) (.n (.l 40325) (.l 13412) (.l 226919)) (.n (.l 94452) (.l 10817) (.l 173150)))
private def k9c3_17 : KLTree := .n (.n (.n (.l 91246) (.l 43299) (.l 33177)) (.n (.l 36378) (.l 16527) (.l 56934)) (.n (.l 124013) (.l 11427) (.l 149906))) (.n (.n (.l 43448) (.l 21478) (.l 25809)) (.n (.l 35119) (.l 15603) (.l 102433)) (.n (.l 80749) (.l 15136) (.l 48755))) (.n (.n (.l 70417) (.l 25974) (.l 27968)) (.n (.l 37528) (.l 13996) (.l 115679)) (.n (.l 80296) (.l 11938) (.l 232855)))
private def k9c3_18 : KLTree := .n (.n (.n (.l 64986) (.l 27819) (.l 43040)) (.n (.l 37063) (.l 19993) (.l 64453)) (.n (.l 82033) (.l 15468) (.l 80621))) (.n (.n (.l 54872) (.l 16342) (.l 24103)) (.n (.l 49486) (.l 17901) (.l 66023)) (.n (.l 76413) (.l 13336) (.l 33575))) (.n (.n (.l 55820) (.l 30619) (.l 42592)) (.n (.l 39578) (.l 11113) (.l 86211)) (.n (.l 56775) (.l 19747) (.l 60744)))
private def k9c3_19 : KLTree := .n (.n (.n (.l 44939) (.l 28680) (.l 62029)) (.n (.l 43207) (.l 34371) (.l 70820)) (.n (.l 70500) (.l 15629) (.l 166626))) (.n (.n (.l 36084) (.l 23690) (.l 28853)) (.n (.l 36612) (.l 19254) (.l 62131)) (.n (.l 49203) (.l 34708) (.l 58690))) (.n (.n (.l 109612) (.l 18711) (.l 49540)) (.n (.l 35854) (.l 14704) (.l 137243)) (.n (.l 85340) (.l 11003) (.l 191277)))
private def k9c3_20 : KLTree := .n (.n (.n (.l 65976) (.l 64593) (.l 43432)) (.n (.l 43691) (.l 34970) (.l 69257)) (.n (.l 259328) (.l 11876) (.l 112976))) (.n (.n (.l 36901) (.l 20971) (.l 32448)) (.n (.l 41517) (.l 14151) (.l 117403)) (.n (.l 60364) (.l 13328) (.l 53748))) (.n (.n (.l 64957) (.l 43350) (.l 39969)) (.n (.l 39661) (.l 11661) (.l 99984)) (.n (.l 94543) (.l 16995) (.l 161166)))
private def k9c3_21 : KLTree := .n (.n (.n (.l 60087) (.l 39134) (.l 77340)) (.n (.l 42309) (.l 21049) (.l 71924)) (.n (.l 122036) (.l 11739) (.l 96149))) (.n (.n (.l 37379) (.l 19128) (.l 23361)) (.n (.l 74210) (.l 25206) (.l 56396)) (.n (.l 59988) (.l 12537) (.l 47992))) (.n (.n (.l 90980) (.l 49756) (.l 26574)) (.n (.l 59863) (.l 12584) (.l 90893)) (.n (.l 52653) (.l 13575) (.l 78221)))
private def k9c3_22 : KLTree := .n (.n (.n (.l 38732) (.l 27493) (.l 35056)) (.n (.l 45002) (.l 25598) (.l 61224)) (.n (.l 87192) (.l 13775) (.l 114381))) (.n (.n (.l 47751) (.l 29494) (.l 28224)) (.n (.l 79138) (.l 22602) (.l 83268)) (.n (.l 80134) (.l 16234) (.l 66676))) (.n (.n (.l 103765) (.l 18251) (.l 46667)) (.n (.l 33527) (.l 11317) (.l 158431)) (.n (.l 59281) (.l 10162) (.l 116833)))
private def k9c3_23 : KLTree := .n (.n (.n (.l 56800) (.l 51584) (.l 32796)) (.n (.l 43558) (.l 21798) (.l 91131)) (.n (.l 118662) (.l 14301) (.l 82259))) (.n (.n (.l 38401) (.l 17657) (.l 29245)) (.n (.l 58338) (.l 12962) (.l 109945)) (.n (.l 72314) (.l 18391) (.l 52244))) (.n (.n (.l 60915) (.l 26727) (.l 38139)) (.n (.l 36967) (.l 12953) (.l 80614)) (.n (.l 149222) (.l 13634) (.l 104035)))
private def k9c3_24 : KLTree := .n (.n (.n (.l 71231) (.l 37351) (.l 51645)) (.n (.l 34703) (.l 23337) (.l 60921)) (.n (.l 86499) (.l 12982) (.l 71956))) (.n (.n (.l 38326) (.l 16862) (.l 24303)) (.n (.l 64974) (.l 23515) (.l 76151)) (.n (.l 76016) (.l 11311) (.l 41329))) (.n (.n (.l 146777) (.l 25969) (.l 38701)) (.n (.l 48125) (.l 25020) (.l 78298)) (.n (.l 58081) (.l 12757) (.l 72668)))
private def k9c3_25 : KLTree := .n (.n (.n (.l 50143) (.l 22791) (.l 32101)) (.n (.l 37207) (.l 38097) (.l 58665)) (.n (.l 106426) (.l 12584) (.l 284582))) (.n (.n (.l 40227) (.l 19502) (.l 27877)) (.n (.l 43049) (.l 19412) (.l 133628)) (.n (.l 57024) (.l 24081) (.l 47245))) (.n (.n (.l 69893) (.l 18284) (.l 32286)) (.n (.l 33428) (.l 18668) (.l 163201)) (.n (.l 91152) (.l 10794) (.l 211519)))
private def k9c3_26 : KLTree := .n (.n (.n (.l 66963) (.l 38418) (.l 33825)) (.n (.l 45298) (.l 18630) (.l 53496)) (.n (.l 124763) (.l 11176) (.l 140260))) (.n (.n (.l 40173) (.l 24580) (.l 29375)) (.n (.l 34080) (.l 16185) (.l 89941)) (.n (.l 129592) (.l 12536) (.l 46565))) (.n (.n (.l 72135) (.l 28737) (.l 31829)) (.n (.l 38420) (.l 12950) (.l 114433)) (.n (.l 109378) (.l 11707) (.l 327285)))
private def k9c3_27 : KLTree := .n (.n (.n (.l 54666) (.l 25807) (.l 43877)) (.n (.l 37375) (.l 17836) (.l 56366)) (.n (.l 79796) (.l 13222) (.l 78349))) (.n (.n (.l 48589) (.l 18974) (.l 23325)) (.n (.l 43188) (.l 19963) (.l 73121)) (.n (.l 63551) (.l 14948) (.l 36046))) (.n (.n (.l 55636) (.l 30266) (.l 45910)) (.n (.l 43909) (.l 15250) (.l 92717)) (.n (.l 64850) (.l 19571) (.l 53590)))
private def k9c3_28 : KLTree := .n (.n (.n (.l 46337) (.l 29379) (.l 42584)) (.n (.l 41010) (.l 29586) (.l 59125)) (.n (.l 79406) (.l 18261) (.l 123799))) (.n (.n (.l 36241) (.l 18263) (.l 27999)) (.n (.l 41434) (.l 22509) (.l 71656)) (.n (.l 50693) (.l 27500) (.l 74837))) (.n (.n (.l 125591) (.l 17540) (.l 51748)) (.n (.l 33036) (.l 14015) (.l 103056)) (.n (.l 101880) (.l 12616) (.l 179537)))
private def k9c3_29 : KLTree := .n (.n (.n (.l 61784) (.l 51686) (.l 39742)) (.n (.l 39637) (.l 18829) (.l 54477)) (.n (.l 178970) (.l 10964) (.l 90999))) (.n (.n (.l 42189) (.l 19602) (.l 37740)) (.n (.l 46329) (.l 14962) (.l 145562)) (.n (.l 54462) (.l 10899) (.l 61607))) (.n (.n (.l 62279) (.l 31367) (.l 32625)) (.n (.l 50272) (.l 11204) (.l 123301)) (.n (.l 94519) (.l 15785) (.l 269858)))
private def k9c3_30 : KLTree := .n (.n (.n (.l 50478) (.l 66283) (.l 66728)) (.n (.l 36445) (.l 23835) (.l 61810)) (.n (.l 122464) (.l 14877) (.l 100896))) (.n (.n (.l 47259) (.l 19051) (.l 23075)) (.n (.l 50597) (.l 18058) (.l 55780)) (.n (.l 59596) (.l 13462) (.l 45402))) (.n (.n (.l 64966) (.l 33939) (.l 32619)) (.n (.l 60578) (.l 12982) (.l 92653)) (.n (.l 66752) (.l 17628) (.l 79178)))
private def k9c3_31 : KLTree := .n (.n (.n (.l 42139) (.l 35515) (.l 57347)) (.n (.l 39833) (.l 26711) (.l 55770)) (.n (.l 90805) (.l 11896) (.l 125137))) (.n (.n (.l 39487) (.l 25679) (.l 32381)) (.n (.l 52709) (.l 21426) (.l 80895)) (.n (.l 63221) (.l 17156) (.l 105036))) (.n (.n (.l 91442) (.l 17619) (.l 38316)) (.n (.l 43166) (.l 11924) (.l 171491)) (.n (.l 65790) (.l 11573) (.l 128704)))
private def k9c3_32 : KLTree := .n (.n (.n (.l 69843) (.l 68646) (.l 33158)) (.n (.l 56539) (.l 21754) (.l 107451)) (.n (.l 111509) (.l 12102) (.l 82449))) (.n (.n (.l 39104) (.l 20355) (.l 35288)) (.n (.l 37798) (.l 12500) (.l 92954)) (.n (.l 64067) (.l 22196) (.l 43092))) (.n (.n (.l 65148) (.l 19558) (.l 35949)) (.n (.l 45671) (.l 15354) (.l 77132)) (.n (.l 173960) (.l 11910) (.l 93126)))
private def k9c3_33 : KLTree := .n (.n (.n (.l 69633) (.l 31818) (.l 45104)) (.n (.l 34367) (.l 32300) (.l 61024)) (.n (.l 150796) (.l 16017) (.l 82557))) (.n (.n (.l 36161) (.l 19327) (.l 25634)) (.n (.l 102324) (.l 23671) (.l 66082)) (.n (.l 68157) (.l 11490) (.l 39423))) (.n (.n (.l 72472) (.l 34611) (.l 41290)) (.n (.l 39751) (.l 15415) (.l 88671)) (.n (.l 54318) (.l 13508) (.l 89967)))
private def k9c3_34 : KLTree := .n (.n (.n (.l 57166) (.l 24828) (.l 31554)) (.n (.l 40084) (.l 57075) (.l 51221)) (.n (.l 78021) (.l 11993) (.l 201838))) (.n (.n (.l 43453) (.l 17171) (.l 23319)) (.n (.l 53768) (.l 15949) (.l 87933)) (.n (.l 77318) (.l 16618) (.l 50593))) (.n (.n (.l 67725) (.l 26103) (.l 41445)) (.n (.l 39143) (.l 12265) (.l 172748)) (.n (.l 74499) (.l 11698) (.l 117973)))
private def k9c3_35 : KLTree := .n (.n (.n (.l 92549) (.l 34673) (.l 30582)) (.n (.l 47189) (.l 18980) (.l 69218)) (.n (.l 160100) (.l 11220) (.l 130152))) (.n (.n (.l 39838) (.l 21286) (.l 33740)) (.n (.l 38004) (.l 17396) (.l 95367)) (.n (.l 77782) (.l 18765) (.l 49287))) (.n (.n (.l 58289) (.l 27315) (.l 31066)) (.n (.l 45669) (.l 12380) (.l 182619)) (.n (.l 96005) (.l 13045) (.l 149091)))
private def k9c3_36 : KLTree := .n (.n (.n (.l 58053) (.l 31950) (.l 54102)) (.n (.l 34991) (.l 20265) (.l 52876)) (.n (.l 93290) (.l 13629) (.l 87597))) (.n (.n (.l 63510) (.l 18761) (.l 24092)) (.n (.l 59624) (.l 18365) (.l 60569)) (.n (.l 60672) (.l 12043) (.l 35863))) (.n (.n (.l 53733) (.l 26650) (.l 43135)) (.n (.l 37339) (.l 16308) (.l 111498)) (.n (.l 58138) (.l 14662) (.l 55936)))
private def k9c3_37 : KLTree := .n (.n (.n (.l 46372) (.l 32613) (.l 48868)) (.n (.l 45843) (.l 25488) (.l 63424)) (.n (.l 86732) (.l 17133) (.l 112526))) (.n (.n (.l 36035) (.l 19366) (.l 24542)) (.n (.l 34901) (.l 18938) (.l 75246)) (.n (.l 56714) (.l 20998) (.l 47396))) (.n (.n (.l 107561) (.l 19558) (.l 58813)) (.n (.l 31876) (.l 17221) (.l 119593)) (.n (.l 96616) (.l 14266) (.l 254007)))
private def k9c3_38 : KLTree := .n (.n (.n (.l 56961) (.l 36881) (.l 34124)) (.n (.l 42844) (.l 18865) (.l 65195)) (.n (.l 176426) (.l 14629) (.l 126771))) (.n (.n (.l 34790) (.l 20847) (.l 43470)) (.n (.l 38551) (.l 17835) (.l 109974)) (.n (.l 60669) (.l 10642) (.l 54913))) (.n (.n (.l 72710) (.l 29887) (.l 31322)) (.n (.l 48908) (.l 14423) (.l 122630)) (.n (.l 82004) (.l 12784) (.l 247041)))
private def k9c3_39 : KLTree := .n (.n (.n (.l 63356) (.l 40377) (.l 57744)) (.n (.l 44247) (.l 25187) (.l 66695)) (.n (.l 193762) (.l 12649) (.l 76498))) (.n (.n (.l 41854) (.l 31227) (.l 21736)) (.n (.l 58832) (.l 18510) (.l 57465)) (.n (.l 56667) (.l 14542) (.l 45791))) (.n (.n (.l 73718) (.l 50138) (.l 31325)) (.n (.l 49840) (.l 14458) (.l 145482)) (.n (.l 54596) (.l 15544) (.l 66869)))
private def k9c3_40 : KLTree := .n (.n (.n (.l 38736) (.l 26355) (.l 46004)) (.n (.l 44554) (.l 24912) (.l 54763)) (.n (.l 97796) (.l 14613) (.l 162763))) (.n (.n (.l 37391) (.l 32297) (.l 25255)) (.n (.l 49059) (.l 18381) (.l 82725)) (.n (.l 58975) (.l 15513) (.l 62113))) (.n (.n (.l 76360) (.l 19802) (.l 34186)) (.n (.l 32938) (.l 11494) (.l 118523)) (.n (.l 76845) (.l 10705) (.l 112432)))
private def k9c3_41 : KLTree := .n (.n (.n (.l 54362) (.l 89676) (.l 31254)) (.n (.l 73307) (.l 24854) (.l 63774)) (.n (.l 120354) (.l 12588) (.l 102037))) (.n (.n (.l 40283) (.l 20527) (.l 32740)) (.n (.l 41748) (.l 12972) (.l 85288)) (.n (.l 77866) (.l 15126) (.l 67711))) (.n (.n (.l 53472) (.l 21182) (.l 48381)) (.n (.l 37761) (.l 12377) (.l 87139)) (.n (.l 99607) (.l 14445) (.l 77092)))
private def k9c3_42 : KLTree := .n (.n (.n (.l 62105) (.l 38696) (.l 46020)) (.n (.l 33914) (.l 26124) (.l 62014)) (.n (.l 109022) (.l 12001) (.l 82377))) (.n (.n (.l 40270) (.l 19269) (.l 29068)) (.n (.l 57479) (.l 27298) (.l 56334)) (.n (.l 69998) (.l 13907) (.l 42729))) (.n (.n (.l 78500) (.l 36143) (.l 38546)) (.n (.l 54590) (.l 19163) (.l 76254)) (.n (.l 55258) (.l 14729) (.l 97921)))
private def k9c3_43 : KLTree := .n (.n (.n (.l 62832) (.l 24969) (.l 32111)) (.n (.l 42493) (.l 32198) (.l 49823)) (.n (.l 121804) (.l 13139) (.l 148129))) (.n (.n (.l 56722) (.l 21066) (.l 26329)) (.n (.l 46909) (.l 21416) (.l 92729)) (.n (.l 66598) (.l 22110) (.l 54125))) (.n (.n (.l 82500) (.l 18184) (.l 35163)) (.n (.l 40096) (.l 12683) (.l 255407)) (.n (.l 89378) (.l 10000) (.l 129527)))
private def k9c3_44 : KLTree := .n (.n (.n (.l 72396) (.l 44755) (.l 34567)) (.n (.l 36924) (.l 17145) (.l 61935)) (.n (.l 112229) (.l 11427) (.l 206321))) (.n (.n (.l 52114) (.l 20956) (.l 26781)) (.n (.l 35425) (.l 13882) (.l 96156)) (.n (.l 79401) (.l 15520) (.l 48204))) (.n (.n (.l 55519) (.l 30562) (.l 27948)) (.n (.l 33764) (.l 13996) (.l 136320)) (.n (.l 78632) (.l 12092) (.l 292192)))
private def k9c3_45 : KLTree := .n (.n (.n (.l 66295) (.l 26534) (.l 92464)) (.n (.l 46563) (.l 17537) (.l 54165)) (.n (.l 80663) (.l 13795) (.l 82840))) (.n (.n (.l 54718) (.l 15880) (.l 25187)) (.n (.l 53133) (.l 21323) (.l 75167)) (.n (.l 64509) (.l 13387) (.l 36189))) (.n (.n (.l 54825) (.l 30592) (.l 37330)) (.n (.l 43580) (.l 12044) (.l 88376)) (.n (.l 54563) (.l 18484) (.l 67409)))
private def k9c3_46 : KLTree := .n (.n (.n (.l 45684) (.l 28207) (.l 54279)) (.n (.l 39558) (.l 33584) (.l 87765)) (.n (.l 73358) (.l 14049) (.l 124639))) (.n (.n (.l 37010) (.l 20700) (.l 31616)) (.n (.l 35332) (.l 24950) (.l 66043)) (.n (.l 49203) (.l 30039) (.l 65829))) (.n (.n (.l 101729) (.l 18491) (.l 44390)) (.n (.l 36248) (.l 14116) (.l 130249)) (.n (.l 84629) (.l 10762) (.l 177305)))
private def k9c3_47 : KLTree := .n (.n (.n (.l 55013) (.l 40397) (.l 39418)) (.n (.l 39264) (.l 23321) (.l 69257)) (.n (.l 207363) (.l 12042) (.l 116616))) (.n (.n (.l 37430) (.l 20536) (.l 33678)) (.n (.l 41609) (.l 14951) (.l 136582)) (.n (.l 58226) (.l 11328) (.l 62651))) (.n (.n (.l 69395) (.l 32162) (.l 33313)) (.n (.l 37234) (.l 13604) (.l 96190)) (.n (.l 98728) (.l 16227) (.l 155780)))
private def k9c3_48 : KLTree := .n (.n (.n (.l 56464) (.l 39652) (.l 99475)) (.n (.l 37559) (.l 22624) (.l 64377)) (.n (.l 114472) (.l 12840) (.l 106338))) (.n (.n (.l 38719) (.l 20429) (.l 22450)) (.n (.l 70255) (.l 22577) (.l 61494)) (.n (.l 60557) (.l 12255) (.l 55284))) (.n (.n (.l 80173) (.l 58924) (.l 27586)) (.n (.l 49466) (.l 11649) (.l 84699)) (.n (.l 62732) (.l 12757) (.l 64203)))
private def k9c3_49 : KLTree := .n (.n (.n (.l 38152) (.l 24893) (.l 32098)) (.n (.l 44967) (.l 21890) (.l 67359)) (.n (.l 85800) (.l 15227) (.l 111204))) (.n (.n (.l 48188) (.l 25153) (.l 25329)) (.n (.l 60408) (.l 18752) (.l 98507)) (.n (.l 70286) (.l 19262) (.l 61995))) (.n (.n (.l 114951) (.l 18941) (.l 51017)) (.n (.l 38480) (.l 11608) (.l 172142)) (.n (.l 60780) (.l 10258) (.l 117580)))
private def k9c3_50 : KLTree := .n (.n (.n (.l 68977) (.l 47914) (.l 33536)) (.n (.l 46031) (.l 23297) (.l 98008)) (.n (.l 121674) (.l 15897) (.l 85411))) (.n (.n (.l 44076) (.l 18302) (.l 28674)) (.n (.l 54592) (.l 12484) (.l 107147)) (.n (.l 72717) (.l 15834) (.l 49244))) (.n (.n (.l 58232) (.l 24820) (.l 44869)) (.n (.l 38463) (.l 12986) (.l 77754)) (.n (.l 113966) (.l 12313) (.l 129619)))
private def k9c3_51 : KLTree := .n (.n (.n (.l 57877) (.l 35290) (.l 40668)) (.n (.l 34911) (.l 27052) (.l 57891)) (.n (.l 100807) (.l 12709) (.l 75354))) (.n (.n (.l 40880) (.l 22673) (.l 23115)) (.n (.l 86852) (.l 23406) (.l 65859)) (.n (.l 75376) (.l 11350) (.l 37317))) (.n (.n (.l 88543) (.l 25429) (.l 29875)) (.n (.l 48315) (.l 24046) (.l 82321)) (.n (.l 59328) (.l 14056) (.l 70022)))
private def k9c3_52 : KLTree := .n (.n (.n (.l 48740) (.l 26424) (.l 31309)) (.n (.l 38551) (.l 32923) (.l 58516)) (.n (.l 86538) (.l 12655) (.l 217292))) (.n (.n (.l 45576) (.l 19431) (.l 27244)) (.n (.l 41213) (.l 20127) (.l 124526)) (.n (.l 64917) (.l 22871) (.l 46565))) (.n (.n (.l 92613) (.l 19300) (.l 33219)) (.n (.l 36873) (.l 14323) (.l 225340)) (.n (.l 85028) (.l 14505) (.l 179667)))
private def k9c3_53 : KLTree := .n (.n (.n (.l 73212) (.l 43247) (.l 30754)) (.n (.l 45298) (.l 18810) (.l 56939)) (.n (.l 155573) (.l 11243) (.l 136559))) (.n (.n (.l 36210) (.l 24373) (.l 31659)) (.n (.l 35671) (.l 15730) (.l 87522)) (.n (.l 90355) (.l 13288) (.l 47616))) (.n (.n (.l 66945) (.l 29991) (.l 30740)) (.n (.l 38950) (.l 11665) (.l 126599)) (.n (.l 106930) (.l 12554) (.l 158613)))
private def k9c3_54 : KLTree := .n (.n (.n (.l 64827) (.l 26372) (.l 41521)) (.n (.l 37375) (.l 17944) (.l 54367)) (.n (.l 94926) (.l 14027) (.l 79140))) (.n (.n (.l 47767) (.l 17615) (.l 24558)) (.n (.l 51167) (.l 19840) (.l 72665)) (.n (.l 66470) (.l 13475) (.l 34572))) (.n (.n (.l 55711) (.l 28353) (.l 43204)) (.n (.l 42124) (.l 17981) (.l 89995)) (.n (.l 74151) (.l 18821) (.l 54885)))
private def k9c3_55 : KLTree := .n (.n (.n (.l 43589) (.l 29420) (.l 42584)) (.n (.l 47284) (.l 26752) (.l 56180)) (.n (.l 76780) (.l 17716) (.l 124082))) (.n (.n (.l 38019) (.l 19100) (.l 26756)) (.n (.l 37000) (.l 21401) (.l 72876)) (.n (.l 54549) (.l 21912) (.l 71562))) (.n (.n (.l 182022) (.l 17580) (.l 46165)) (.n (.l 31688) (.l 14537) (.l 125422)) (.n (.l 123924) (.l 11231) (.l 155601)))
private def k9c3_56 : KLTree := .n (.n (.n (.l 61407) (.l 51132) (.l 33843)) (.n (.l 37221) (.l 17877) (.l 51371)) (.n (.l 158109) (.l 11998) (.l 109191))) (.n (.n (.l 37242) (.l 21129) (.l 37630)) (.n (.l 41789) (.l 14293) (.l 139485)) (.n (.l 52441) (.l 11609) (.l 81581))) (.n (.n (.l 65348) (.l 33553) (.l 33973)) (.n (.l 57438) (.l 11305) (.l 121026)) (.n (.l 87641) (.l 15338) (.l 357027)))
private def k9c3_57 : KLTree := .n (.n (.n (.l 49414) (.l 49411) (.l 60628)) (.n (.l 39915) (.l 23784) (.l 60553)) (.n (.l 111336) (.l 15567) (.l 87230))) (.n (.n (.l 55509) (.l 23742) (.l 23670)) (.n (.l 51477) (.l 17788) (.l 54788)) (.n (.l 60999) (.l 13806) (.l 63907))) (.n (.n (.l 59469) (.l 34150) (.l 37002)) (.n (.l 58266) (.l 12126) (.l 92551)) (.n (.l 70114) (.l 15603) (.l 80365)))
private def k9c3_58 : KLTree := .n (.n (.n (.l 38535) (.l 27664) (.l 46574)) (.n (.l 37604) (.l 31185) (.l 71541)) (.n (.l 89729) (.l 11878) (.l 173863))) (.n (.n (.l 38062) (.l 22688) (.l 25968)) (.n (.l 53686) (.l 22031) (.l 87325)) (.n (.l 62306) (.l 16746) (.l 78303))) (.n (.n (.l 82710) (.l 19118) (.l 43884)) (.n (.l 40176) (.l 12478) (.l 176080)) (.n (.l 66615) (.l 10846) (.l 110125)))
private def k9c3_59 : KLTree := .n (.n (.n (.l 98247) (.l 70210) (.l 45975)) (.n (.l 66556) (.l 20848) (.l 85561)) (.n (.l 102973) (.l 14484) (.l 84201))) (.n (.n (.l 37786) (.l 18896) (.l 35256)) (.n (.l 38154) (.l 12843) (.l 109825)) (.n (.l 59882) (.l 20433) (.l 48511))) (.n (.n (.l 58755) (.l 19425) (.l 32321)) (.n (.l 45712) (.l 12025) (.l 79909)) (.n (.l 144004) (.l 12830) (.l 97956)))
private def k9c3_60 : KLTree := .n (.n (.n (.l 66623) (.l 28700) (.l 42009)) (.n (.l 39273) (.l 32668) (.l 67576)) (.n (.l 121979) (.l 12424) (.l 77113))) (.n (.n (.l 36680) (.l 18381) (.l 27258)) (.n (.l 67791) (.l 21644) (.l 58626)) (.n (.l 65862) (.l 11529) (.l 38068))) (.n (.n (.l 82188) (.l 34589) (.l 32741)) (.n (.l 38333) (.l 14379) (.l 88418)) (.n (.l 54441) (.l 13332) (.l 89967)))
private def k9c3_61 : KLTree := .n (.n (.n (.l 50779) (.l 26514) (.l 33032)) (.n (.l 39535) (.l 61310) (.l 47823)) (.n (.l 80152) (.l 12449) (.l 168743))) (.n (.n (.l 45064) (.l 19171) (.l 23092)) (.n (.l 58095) (.l 15364) (.l 84823)) (.n (.l 57782) (.l 16542) (.l 47553))) (.n (.n (.l 71232) (.l 23224) (.l 40302)) (.n (.l 35043) (.l 14280) (.l 162941)) (.n (.l 84443) (.l 11968) (.l 142356)))
private def k9c3_62 : KLTree := .n (.n (.n (.l 110373) (.l 46270) (.l 32135)) (.n (.l 40897) (.l 23095) (.l 61944)) (.n (.l 161681) (.l 12701) (.l 120000))) (.n (.n (.l 39638) (.l 21628) (.l 32422)) (.n (.l 38761) (.l 17606) (.l 86526)) (.n (.l 103286) (.l 16906) (.l 63973))) (.n (.n (.l 55358) (.l 26212) (.l 28183)) (.n (.l 40465) (.l 13054) (.l 144319)) (.n (.l 130309) (.l 14206) (.l 111274)))
private def k9c3_63 : KLTree := .n (.n (.n (.l 52167) (.l 25828) (.l 59630)) (.n (.l 37238) (.l 17646) (.l 51421)) (.n (.l 78749) (.l 13561) (.l 80717))) (.n (.n (.l 48179) (.l 15840) (.l 22251)) (.n (.l 51265) (.l 17165) (.l 58337)) (.n (.l 65380) (.l 12275) (.l 42387))) (.n (.n (.l 55197) (.l 25408) (.l 43135)) (.n (.l 39532) (.l 13713) (.l 100414)) (.n (.l 60016) (.l 15737) (.l 62520)))
private def k9c3_64 : KLTree := .n (.n (.n (.l 47836) (.l 31325) (.l 48732)) (.n (.l 49926) (.l 24671) (.l 67757)) (.n (.l 101559) (.l 17427) (.l 110052))) (.n (.n (.l 37760) (.l 23861) (.l 23873)) (.n (.l 35749) (.l 18680) (.l 69298)) (.n (.l 53224) (.l 20374) (.l 47994))) (.n (.n (.l 92391) (.l 20098) (.l 55322)) (.n (.l 31200) (.l 16465) (.l 153434)) (.n (.l 88421) (.l 13000) (.l 209263)))
private def k9c3_65 : KLTree := .n (.n (.n (.l 56859) (.l 40154) (.l 34467)) (.n (.l 42258) (.l 22764) (.l 69641)) (.n (.l 148641) (.l 11941) (.l 122420))) (.n (.n (.l 38651) (.l 24709) (.l 36452)) (.n (.l 37377) (.l 14497) (.l 118814)) (.n (.l 71365) (.l 11795) (.l 58443))) (.n (.n (.l 68958) (.l 27606) (.l 37416)) (.n (.l 47530) (.l 11889) (.l 114260)) (.n (.l 87542) (.l 12784) (.l 185418)))
private def k9c3_66 : KLTree := .n (.n (.n (.l 68165) (.l 39513) (.l 58064)) (.n (.l 48236) (.l 29436) (.l 55307)) (.n (.l 172589) (.l 14517) (.l 82919))) (.n (.n (.l 50522) (.l 25917) (.l 21717)) (.n (.l 64250) (.l 18346) (.l 79405)) (.n (.l 58716) (.l 18844) (.l 43097))) (.n (.n (.l 86585) (.l 48334) (.l 31325)) (.n (.l 46984) (.l 12351) (.l 107021)) (.n (.l 58484) (.l 15531) (.l 71038)))
private def k9c3_67 : KLTree := .n (.n (.n (.l 39475) (.l 34448) (.l 43931)) (.n (.l 57889) (.l 22594) (.l 52590)) (.n (.l 107559) (.l 14613) (.l 164295))) (.n (.n (.l 41597) (.l 41964) (.l 26043)) (.n (.l 48290) (.l 17653) (.l 96006)) (.n (.l 60866) (.l 13929) (.l 88227))) (.n (.n (.l 78813) (.l 20957) (.l 33818)) (.n (.l 33599) (.l 11675) (.l 119307)) (.n (.l 69321) (.l 10635) (.l 119122)))
private def k9c3_68 : KLTree := .n (.n (.n (.l 55913) (.l 51269) (.l 28343)) (.n (.l 53064) (.l 20123) (.l 69879)) (.n (.l 133707) (.l 11741) (.l 109193))) (.n (.n (.l 40692) (.l 19253) (.l 29530)) (.n (.l 48739) (.l 13588) (.l 84767)) (.n (.l 59944) (.l 17018) (.l 57356))) (.n (.n (.l 51196) (.l 21262) (.l 38925)) (.n (.l 48905) (.l 12604) (.l 79790)) (.n (.l 105508) (.l 14734) (.l 97451)))
private def k9c3_69 : KLTree := .n (.n (.n (.l 55932) (.l 48844) (.l 45382)) (.n (.l 35549) (.l 23430) (.l 59885)) (.n (.l 124769) (.l 12921) (.l 97728))) (.n (.n (.l 37632) (.l 25003) (.l 27907)) (.n (.l 64975) (.l 29945) (.l 57502)) (.n (.l 66454) (.l 12247) (.l 44810))) (.n (.n (.l 72185) (.l 31066) (.l 42281)) (.n (.l 46405) (.l 20523) (.l 74246)) (.n (.l 54779) (.l 12031) (.l 71815)))
private def k9c3_70 : KLTree := .n (.n (.n (.l 48347) (.l 25792) (.l 31894)) (.n (.l 38852) (.l 34816) (.l 55428)) (.n (.l 114700) (.l 13817) (.l 178613))) (.n (.n (.l 52569) (.l 19601) (.l 24568)) (.n (.l 46909) (.l 20473) (.l 84533)) (.n (.l 52227) (.l 19005) (.l 59408))) (.n (.n (.l 79607) (.l 17630) (.l 40873)) (.n (.l 39131) (.l 12048) (.l 291057)) (.n (.l 82002) (.l 10603) (.l 149350)))
private def k9c3_71 : KLTree := .n (.n (.n (.l 70447) (.l 38967) (.l 35112)) (.n (.l 36866) (.l 17266) (.l 61751)) (.n (.l 113924) (.l 10920) (.l 166950))) (.n (.n (.l 43394) (.l 22628) (.l 27385)) (.n (.l 34624) (.l 20302) (.l 100707)) (.n (.l 70184) (.l 15136) (.l 52720))) (.n (.n (.l 65243) (.l 28916) (.l 33342)) (.n (.l 37054) (.l 16825) (.l 132457)) (.n (.l 80671) (.l 10871) (.l 208787)))
private def k9c3_72 : KLTree := .n (.n (.n (.l 75692) (.l 26088) (.l 55150)) (.n (.l 45346) (.l 17537) (.l 56015)) (.n (.l 85998) (.l 12751) (.l 93931))) (.n (.n (.l 60083) (.l 15880) (.l 22822)) (.n (.l 51871) (.l 17766) (.l 57556)) (.n (.l 64509) (.l 13417) (.l 34787))) (.n (.n (.l 61878) (.l 31950) (.l 44154)) (.n (.l 41390) (.l 12479) (.l 88526)) (.n (.l 56279) (.l 15966) (.l 77546)))
private def k9c3_73 : KLTree := .n (.n (.n (.l 50702) (.l 27755) (.l 75620)) (.n (.l 48083) (.l 37214) (.l 71039)) (.n (.l 76103) (.l 14851) (.l 122770))) (.n (.n (.l 38716) (.l 23110) (.l 25135)) (.n (.l 33060) (.l 18695) (.l 61708)) (.n (.l 50627) (.l 28096) (.l 48202))) (.n (.n (.l 98862) (.l 19166) (.l 38908)) (.n (.l 35903) (.l 14704) (.l 125182)) (.n (.l 92372) (.l 11880) (.l 159149)))
private def k9c3_74 : KLTree := .n (.n (.n (.l 55431) (.l 50394) (.l 37412)) (.n (.l 39264) (.l 21637) (.l 87642)) (.n (.l 216644) (.l 12042) (.l 141350))) (.n (.n (.l 37221) (.l 21483) (.l 35881)) (.n (.l 41360) (.l 14059) (.l 138558)) (.n (.l 58743) (.l 11921) (.l 62436))) (.n (.n (.l 64512) (.l 40125) (.l 32636)) (.n (.l 40820) (.l 12000) (.l 89012)) (.n (.l 94626) (.l 18552) (.l 153126)))
private def k9c3_75 : KLTree := .n (.n (.n (.l 55158) (.l 36041) (.l 73198)) (.n (.l 44898) (.l 19211) (.l 66640)) (.n (.l 148899) (.l 12117) (.l 97345))) (.n (.n (.l 34510) (.l 20132) (.l 25951)) (.n (.l 74483) (.l 31794) (.l 65503)) (.n (.l 58496) (.l 12295) (.l 46391))) (.n (.n (.l 77886) (.l 46097) (.l 26576)) (.n (.l 61120) (.l 11817) (.l 87150)) (.n (.l 67087) (.l 12353) (.l 68090)))
private def k9c3_76 : KLTree := .n (.n (.n (.l 39842) (.l 25922) (.l 40625)) (.n (.l 38355) (.l 23028) (.l 57997)) (.n (.l 88650) (.l 13185) (.l 112082))) (.n (.n (.l 41583) (.l 33429) (.l 25329)) (.n (.l 60195) (.l 16842) (.l 86066)) (.n (.l 87323) (.l 16550) (.l 60410))) (.n (.n (.l 110508) (.l 19389) (.l 45356)) (.n (.l 37041) (.l 11837) (.l 126174)) (.n (.l 60128) (.l 10039) (.l 102284)))
private def k9c3_77 : KLTree := .n (.n (.n (.l 57787) (.l 48145) (.l 36148)) (.n (.l 48428) (.l 22290) (.l 124461)) (.n (.l 121993) (.l 15567) (.l 96143))) (.n (.n (.l 37321) (.l 18967) (.l 31092)) (.n (.l 45077) (.l 12724) (.l 112482)) (.n (.l 73273) (.l 15584) (.l 45948))) (.n (.n (.l 70258) (.l 22408) (.l 34085)) (.n (.l 37036) (.l 13119) (.l 86765)) (.n (.l 121772) (.l 15784) (.l 98601)))
private def k9c3_78 : KLTree := .n (.n (.n (.l 59600) (.l 40399) (.l 40986)) (.n (.l 35366) (.l 23337) (.l 60144)) (.n (.l 88328) (.l 12522) (.l 75689))) (.n (.n (.l 39755) (.l 16862) (.l 23122)) (.n (.l 107229) (.l 22774) (.l 62187)) (.n (.l 77018) (.l 11150) (.l 42047))) (.n (.n (.l 111553) (.l 26091) (.l 33721)) (.n (.l 47655) (.l 19411) (.l 88812)) (.n (.l 57927) (.l 13345) (.l 69801)))
private def k9c3_79 : KLTree := .n (.n (.n (.l 54788) (.l 24609) (.l 31309)) (.n (.l 38551) (.l 31993) (.l 51304)) (.n (.l 81486) (.l 12584) (.l 236176))) (.n (.n (.l 45576) (.l 18976) (.l 30167)) (.n (.l 38895) (.l 17813) (.l 98089)) (.n (.l 56910) (.l 24083) (.l 46640))) (.n (.n (.l 73038) (.l 21683) (.l 34465)) (.n (.l 34170) (.l 13408) (.l 178608)) (.n (.l 102341) (.l 11934) (.l 174716)))
private def k9c3_80 : KLTree := .n (.n (.n (.l 66967) (.l 39499) (.l 31241)) (.n (.l 45298) (.l 22712) (.l 51845)) (.n (.l 199334) (.l 11391) (.l 125597))) (.n (.n (.l 36490) (.l 24373) (.l 26846)) (.n (.l 37578) (.l 17693) (.l 103322)) (.n (.l 99799) (.l 12536) (.l 50445))) (.n (.n (.l 108035) (.l 33122) (.l 28941)) (.n (.l 38509) (.l 11665) (.l 122898)) (.n (.l 106862) (.l 12410) (.l 224348)))
private def k9c3_81 : KLTree := .n (.n (.n (.l 56908) (.l 25565) (.l 42292)) (.n (.l 36861) (.l 18620) (.l 56750)) (.n (.l 79051) (.l 13360) (.l 80835))) (.n (.n (.l 44576) (.l 17659) (.l 22814)) (.n (.l 48072) (.l 19405) (.l 70351)) (.n (.l 64893) (.l 13868) (.l 34572))) (.n (.n (.l 57645) (.l 29526) (.l 41209)) (.n (.l 41349) (.l 15099) (.l 95959)) (.n (.l 61289) (.l 21719) (.l 52758)))
private def k9c3_82 : KLTree := .n (.n (.n (.l 43874) (.l 28878) (.l 47768)) (.n (.l 41434) (.l 35347) (.l 61896)) (.n (.l 82252) (.l 16554) (.l 129398))) (.n (.n (.l 35685) (.l 17919) (.l 32283)) (.n (.l 41336) (.l 27735) (.l 73405)) (.n (.l 54685) (.l 22138) (.l 59827))) (.n (.n (.l 145637) (.l 17108) (.l 45423)) (.n (.l 33251) (.l 14547) (.l 111951)) (.n (.l 133864) (.l 11231) (.l 170287)))
private def k9c3_83 : KLTree := .n (.n (.n (.l 60065) (.l 70973) (.l 33066)) (.n (.l 41111) (.l 18002) (.l 50311)) (.n (.l 223791) (.l 12942) (.l 104286))) (.n (.n (.l 36200) (.l 20657) (.l 36956)) (.n (.l 43002) (.l 14221) (.l 188986)) (.n (.l 59343) (.l 11681) (.l 65455))) (.n (.n (.l 65348) (.l 27062) (.l 31905)) (.n (.l 52637) (.l 11652) (.l 142796)) (.n (.l 91258) (.l 15461) (.l 215991)))
private def k9c3_84 : KLTree := .n (.n (.n (.l 47613) (.l 44692) (.l 78340)) (.n (.l 39057) (.l 25522) (.l 56026)) (.n (.l 122753) (.l 16564) (.l 74458))) (.n (.n (.l 46794) (.l 19274) (.l 24367)) (.n (.l 51240) (.l 18087) (.l 58480)) (.n (.l 57774) (.l 13646) (.l 45402))) (.n (.n (.l 65131) (.l 39109) (.l 32491)) (.n (.l 67196) (.l 12982) (.l 84379)) (.n (.l 71834) (.l 14801) (.l 82344)))
private def k9c3_85 : KLTree := .n (.n (.n (.l 39716) (.l 34025) (.l 47069)) (.n (.l 36440) (.l 25501) (.l 66503)) (.n (.l 89261) (.l 11719) (.l 161751))) (.n (.n (.l 44323) (.l 26057) (.l 29656)) (.n (.l 46877) (.l 21002) (.l 73046)) (.n (.l 59211) (.l 15972) (.l 85707))) (.n (.n (.l 109198) (.l 18337) (.l 41522)) (.n (.l 37144) (.l 11624) (.l 161887)) (.n (.l 65541) (.l 11549) (.l 106951)))
private def k9c3_86 : KLTree := .n (.n (.n (.l 77944) (.l 84060) (.l 34046)) (.n (.l 51279) (.l 20992) (.l 75231)) (.n (.l 125178) (.l 13644) (.l 80175))) (.n (.n (.l 36978) (.l 19380) (.l 32938)) (.n (.l 38900) (.l 12483) (.l 92115)) (.n (.l 55487) (.l 28030) (.l 55842))) (.n (.n (.l 60736) (.l 19151) (.l 38216)) (.n (.l 45456) (.l 11820) (.l 96878)) (.n (.l 153604) (.l 13656) (.l 114363)))
private def k9c3_87 : KLTree := .n (.n (.n (.l 85737) (.l 28975) (.l 41863)) (.n (.l 39057) (.l 39817) (.l 58670)) (.n (.l 125331) (.l 11988) (.l 81985))) (.n (.n (.l 39043) (.l 18003) (.l 21962)) (.n (.l 68487) (.l 21643) (.l 58850)) (.n (.l 66918) (.l 10974) (.l 40560))) (.n (.n (.l 80774) (.l 41856) (.l 37472)) (.n (.l 42098) (.l 15681) (.l 92972)) (.n (.l 52987) (.l 14163) (.l 114529)))
private def k9c3_88 : KLTree := .n (.n (.n (.l 54520) (.l 25681) (.l 31117)) (.n (.l 37247) (.l 37928) (.l 54922)) (.n (.l 84993) (.l 13546) (.l 226516))) (.n (.n (.l 45093) (.l 17241) (.l 26142)) (.n (.l 54865) (.l 16469) (.l 102454)) (.n (.l 71227) (.l 16333) (.l 57726))) (.n (.n (.l 79151) (.l 20178) (.l 40609)) (.n (.l 34875) (.l 12728) (.l 150820)) (.n (.l 93861) (.l 12158) (.l 120674)))
private def k9c3_89 : KLTree := .n (.n (.n (.l 84392) (.l 34973) (.l 33450)) (.n (.l 42714) (.l 18673) (.l 57051)) (.n (.l 218997) (.l 11067) (.l 136227))) (.n (.n (.l 40491) (.l 21448) (.l 38169)) (.n (.l 52941) (.l 18464) (.l 99630)) (.n (.l 91160) (.l 17362) (.l 49287))) (.n (.n (.l 55743) (.l 24088) (.l 27439)) (.n (.l 44043) (.l 12842) (.l 205651)) (.n (.l 114065) (.l 14734) (.l 140266)))
private def k9c3_90 : KLTree := .n (.n (.n (.l 69920) (.l 30185) (.l 44886)) (.n (.l 40146) (.l 17350) (.l 53376)) (.n (.l 80857) (.l 14668) (.l 85776))) (.n (.n (.l 52932) (.l 18317) (.l 22920)) (.n (.l 50294) (.l 18398) (.l 57006)) (.n (.l 63924) (.l 12424) (.l 33887))) (.n (.n (.l 54454) (.l 25680) (.l 43091)) (.n (.l 39969) (.l 13247) (.l 97731)) (.n (.l 56509) (.l 16365) (.l 58406)))
private def k9c3_91 : KLTree := .n (.n (.n (.l 44088) (.l 30242) (.l 58459)) (.n (.l 42056) (.l 24692) (.l 57113)) (.n (.l 86732) (.l 23701) (.l 126863))) (.n (.n (.l 35139) (.l 23160) (.l 25314)) (.n (.l 36261) (.l 18757) (.l 78953)) (.n (.l 49079) (.l 18566) (.l 47667))) (.n (.n (.l 102286) (.l 17845) (.l 60722)) (.n (.l 31580) (.l 20572) (.l 116577)) (.n (.l 83665) (.l 12925) (.l 233503)))
private def k9c3_92 : KLTree := .n (.n (.n (.l 52280) (.l 36330) (.l 30242)) (.n (.l 40753) (.l 17930) (.l 83848)) (.n (.l 159240) (.l 15024) (.l 122184))) (.n (.n (.l 36171) (.l 21406) (.l 32537)) (.n (.l 38090) (.l 14739) (.l 104922)) (.n (.l 62447) (.l 11380) (.l 62732))) (.n (.n (.l 67441) (.l 27375) (.l 30709)) (.n (.l 47911) (.l 11089) (.l 122107)) (.n (.l 78568) (.l 12219) (.l 172819)))
private def k9c3_93 : KLTree := .n (.n (.n (.l 84351) (.l 37058) (.l 52996)) (.n (.l 44337) (.l 25161) (.l 54611)) (.n (.l 137998) (.l 12931) (.l 90932))) (.n (.n (.l 45264) (.l 22721) (.l 21439)) (.n (.l 71064) (.l 23749) (.l 57826)) (.n (.l 54678) (.l 18958) (.l 49176))) (.n (.n (.l 78917) (.l 36894) (.l 35630)) (.n (.l 48700) (.l 13528) (.l 151034)) (.n (.l 62333) (.l 15592) (.l 73310)))
private def k9c3_94 : KLTree := .n (.n (.n (.l 40208) (.l 28530) (.l 40499)) (.n (.l 51308) (.l 29966) (.l 61190)) (.n (.l 96804) (.l 14613) (.l 144134))) (.n (.n (.l 36947) (.l 27094) (.l 26967)) (.n (.l 56941) (.l 20950) (.l 78244)) (.n (.l 59662) (.l 16518) (.l 66660))) (.n (.n (.l 77233) (.l 23975) (.l 33769)) (.n (.l 31080) (.l 12612) (.l 116330)) (.n (.l 82633) (.l 10197) (.l 112432)))
private def k9c3_95 : KLTree := .n (.n (.n (.l 56004) (.l 51217) (.l 28666)) (.n (.l 53970) (.l 21119) (.l 71208)) (.n (.l 159378) (.l 14822) (.l 87046))) (.n (.n (.l 40180) (.l 22245) (.l 28053)) (.n (.l 42317) (.l 12419) (.l 84969)) (.n (.l 68118) (.l 17335) (.l 61730))) (.n (.n (.l 53101) (.l 21530) (.l 41104)) (.n (.l 42280) (.l 12176) (.l 82263)) (.n (.l 120793) (.l 17358) (.l 81507)))
private def k9c3_96 : KLTree := .n (.n (.n (.l 57831) (.l 39184) (.l 49409)) (.n (.l 37398) (.l 29495) (.l 60225)) (.n (.l 115373) (.l 12743) (.l 98371))) (.n (.n (.l 40270) (.l 18664) (.l 27907)) (.n (.l 63053) (.l 35728) (.l 56238)) (.n (.l 64845) (.l 12492) (.l 38838))) (.n (.n (.l 72185) (.l 33483) (.l 33801)) (.n (.l 45877) (.l 15548) (.l 79351)) (.n (.l 64626) (.l 12743) (.l 70876)))
private def k9c3_97 : KLTree := .n (.n (.n (.l 43043) (.l 38702) (.l 32097)) (.n (.l 40272) (.l 29893) (.l 48546)) (.n (.l 105803) (.l 14122) (.l 164616))) (.n (.n (.l 51003) (.l 22819) (.l 26172)) (.n (.l 47734) (.l 22713) (.l 82574)) (.n (.l 52227) (.l 21919) (.l 51664))) (.n (.n (.l 78853) (.l 17630) (.l 42539)) (.n (.l 38629) (.l 13412) (.l 209676)) (.n (.l 98521) (.l 10730) (.l 170235)))
private def k9c3_98 : KLTree := .n (.n (.n (.l 91246) (.l 37978) (.l 34473)) (.n (.l 36378) (.l 16527) (.l 55941)) (.n (.l 113019) (.l 11427) (.l 157331))) (.n (.n (.l 43448) (.l 21478) (.l 25448)) (.n (.l 35119) (.l 15603) (.l 101894)) (.n (.l 80567) (.l 15550) (.l 54438))) (.n (.n (.l 70520) (.l 25974) (.l 28244)) (.n (.l 39508) (.l 13996) (.l 115679)) (.n (.l 80296) (.l 11870) (.l 232855)))
private def k9c3_99 : KLTree := .n (.n (.n (.l 64986) (.l 27819) (.l 59974)) (.n (.l 37063) (.l 17537) (.l 70959)) (.n (.l 78785) (.l 18283) (.l 80621))) (.n (.n (.l 77372) (.l 16342) (.l 24610)) (.n (.l 49486) (.l 17901) (.l 77835)) (.n (.l 62685) (.l 13336) (.l 33670))) (.n (.n (.l 57465) (.l 32156) (.l 37330)) (.n (.l 39578) (.l 11113) (.l 86211)) (.n (.l 56775) (.l 18424) (.l 60744)))
private def k9c3_100 : KLTree := .n (.n (.n (.l 47993) (.l 28207) (.l 66582)) (.n (.l 42777) (.l 35772) (.l 67589)) (.n (.l 70500) (.l 15629) (.l 155276))) (.n (.n (.l 36084) (.l 23690) (.l 22071)) (.n (.l 36519) (.l 22381) (.l 62128)) (.n (.l 49203) (.l 42512) (.l 51964))) (.n (.n (.l 117673) (.l 18449) (.l 39493)) (.n (.l 35854) (.l 15632) (.l 135984)) (.n (.l 85340) (.l 10606) (.l 232089)))
private def k9c3_101 : KLTree := .n (.n (.n (.l 65976) (.l 49622) (.l 63684)) (.n (.l 43691) (.l 22840) (.l 71547)) (.n (.l 259328) (.l 11876) (.l 121313))) (.n (.n (.l 36901) (.l 20971) (.l 29202)) (.n (.l 41517) (.l 13792) (.l 120695)) (.n (.l 60364) (.l 12972) (.l 53748))) (.n (.n (.l 64957) (.l 40223) (.l 36722)) (.n (.l 39661) (.l 11661) (.l 99984)) (.n (.l 94543) (.l 16995) (.l 166578)))
private def k9c3_102 : KLTree := .n (.n (.n (.l 60087) (.l 39133) (.l 77340)) (.n (.l 42309) (.l 21324) (.l 74003)) (.n (.l 122036) (.l 12722) (.l 99030))) (.n (.n (.l 37379) (.l 20933) (.l 22180)) (.n (.l 74476) (.l 22855) (.l 56396)) (.n (.l 59988) (.l 12537) (.l 47992))) (.n (.n (.l 77886) (.l 44124) (.l 27877)) (.n (.l 59425) (.l 12778) (.l 90893)) (.n (.l 56612) (.l 13575) (.l 84211)))
private def k9c3_103 : KLTree := .n (.n (.n (.l 38732) (.l 28985) (.l 35056)) (.n (.l 41237) (.l 29472) (.l 61980)) (.n (.l 102867) (.l 16238) (.l 114381))) (.n (.n (.l 57796) (.l 34835) (.l 25329)) (.n (.l 86649) (.l 22602) (.l 83268)) (.n (.l 75005) (.l 17139) (.l 66676))) (.n (.n (.l 103765) (.l 18251) (.l 42287)) (.n (.l 33527) (.l 11317) (.l 168719)) (.n (.l 59281) (.l 10162) (.l 139910)))
private def k9c3_104 : KLTree := .n (.n (.n (.l 56800) (.l 66110) (.l 41423)) (.n (.l 43558) (.l 21456) (.l 87724)) (.n (.l 118662) (.l 14040) (.l 82259))) (.n (.n (.l 36689) (.l 17657) (.l 28904)) (.n (.l 47065) (.l 12962) (.l 109945)) (.n (.l 72314) (.l 18325) (.l 52244))) (.n (.n (.l 57676) (.l 22204) (.l 45231)) (.n (.l 42349) (.l 14729) (.l 80614)) (.n (.l 147099) (.l 13634) (.l 104035)))
private def k9c3_105 : KLTree := .n (.n (.n (.l 71231) (.l 40792) (.l 41811)) (.n (.l 34703) (.l 27203) (.l 59030)) (.n (.l 89561) (.l 12705) (.l 77296))) (.n (.n (.l 38431) (.l 16862) (.l 24303)) (.n (.l 83342) (.l 23515) (.l 74330)) (.n (.l 76016) (.l 11703) (.l 37813))) (.n (.n (.l 122975) (.l 25969) (.l 38701)) (.n (.l 42977) (.l 20036) (.l 78298)) (.n (.l 57249) (.l 13699) (.l 72668)))
private def k9c3_106 : KLTree := .n (.n (.n (.l 50143) (.l 22791) (.l 32101)) (.n (.l 37207) (.l 35481) (.l 59062)) (.n (.l 104663) (.l 12584) (.l 319656))) (.n (.n (.l 40227) (.l 19502) (.l 27877)) (.n (.l 43049) (.l 19412) (.l 104637)) (.n (.l 55743) (.l 23994) (.l 47245))) (.n (.n (.l 69893) (.l 17080) (.l 32828)) (.n (.l 33428) (.l 18147) (.l 165556)) (.n (.l 88825) (.l 10794) (.l 211519)))
private def k9c3_107 : KLTree := .n (.n (.n (.l 66963) (.l 38418) (.l 33003)) (.n (.l 45298) (.l 18630) (.l 52033)) (.n (.l 130864) (.l 11200) (.l 135693))) (.n (.n (.l 40173) (.l 24580) (.l 29375)) (.n (.l 34080) (.l 16185) (.l 92581)) (.n (.l 122466) (.l 14052) (.l 46565))) (.n (.n (.l 92268) (.l 28737) (.l 35761)) (.n (.l 36340) (.l 13417) (.l 117265)) (.n (.l 129259) (.l 11707) (.l 294060)))
private def k9c3_108 : KLTree := .n (.n (.n (.l 54666) (.l 25807) (.l 41477)) (.n (.l 37375) (.l 17836) (.l 67876)) (.n (.l 79796) (.l 13222) (.l 78349))) (.n (.n (.l 48589) (.l 16347) (.l 23325)) (.n (.l 43188) (.l 19963) (.l 72868)) (.n (.l 63551) (.l 14948) (.l 34572))) (.n (.n (.l 55231) (.l 29589) (.l 44974)) (.n (.l 43909) (.l 15250) (.l 95252)) (.n (.l 68280) (.l 19571) (.l 53590)))
private def k9c3_109 : KLTree := .n (.n (.n (.l 46496) (.l 29379) (.l 42584)) (.n (.l 41010) (.l 29586) (.l 61062)) (.n (.l 79406) (.l 18261) (.l 126857))) (.n (.n (.l 36241) (.l 18318) (.l 27999)) (.n (.l 35174) (.l 27604) (.l 71656)) (.n (.l 58738) (.l 27500) (.l 66859))) (.n (.n (.l 125591) (.l 17540) (.l 59683)) (.n (.l 34801) (.l 14015) (.l 103985)) (.n (.l 105443) (.l 13504) (.l 174716)))
private def k9c3_110 : KLTree := .n (.n (.n (.l 61784) (.l 51686) (.l 38935)) (.n (.l 42009) (.l 18829) (.l 50000)) (.n (.l 178970) (.l 10964) (.l 90893))) (.n (.n (.l 42189) (.l 19602) (.l 48147)) (.n (.l 46329) (.l 16777) (.l 145562)) (.n (.l 53397) (.l 10899) (.l 60794))) (.n (.n (.l 62279) (.l 34380) (.l 29902)) (.n (.l 57954) (.l 11204) (.l 133584)) (.n (.l 94519) (.l 15785) (.l 225336)))
private def k9c3_111 : KLTree := .n (.n (.n (.l 51016) (.l 65088) (.l 79109)) (.n (.l 36445) (.l 23835) (.l 56026)) (.n (.l 122464) (.l 14372) (.l 100896))) (.n (.n (.l 47259) (.l 19051) (.l 23075)) (.n (.l 50597) (.l 17554) (.l 58489)) (.n (.l 61163) (.l 13462) (.l 45402))) (.n (.n (.l 64966) (.l 32235) (.l 32619)) (.n (.l 60578) (.l 12982) (.l 90401)) (.n (.l 66752) (.l 21633) (.l 79178)))
private def k9c3_112 : KLTree := .n (.n (.n (.l 42139) (.l 36132) (.l 55163)) (.n (.l 40979) (.l 26684) (.l 60500)) (.n (.l 90805) (.l 11896) (.l 125137))) (.n (.n (.l 39487) (.l 25679) (.l 36040)) (.n (.l 52709) (.l 24086) (.l 82585)) (.n (.l 64559) (.l 17156) (.l 105973))) (.n (.n (.l 91442) (.l 18096) (.l 37414)) (.n (.l 43166) (.l 12984) (.l 167079)) (.n (.l 65790) (.l 11573) (.l 129365)))
private def k9c3_113 : KLTree := .n (.n (.n (.l 69843) (.l 67198) (.l 33158)) (.n (.l 56539) (.l 21754) (.l 107830)) (.n (.l 108047) (.l 12592) (.l 82449))) (.n (.n (.l 39076) (.l 22428) (.l 35288)) (.n (.l 39703) (.l 12295) (.l 92954)) (.n (.l 56545) (.l 19516) (.l 43092))) (.n (.n (.l 57809) (.l 19558) (.l 31649)) (.n (.l 45671) (.l 13651) (.l 97190)) (.n (.l 173960) (.l 12396) (.l 93126)))
private def k9c3_114 : KLTree := .n (.n (.n (.l 69633) (.l 31818) (.l 41985)) (.n (.l 34367) (.l 28645) (.l 59683)) (.n (.l 153990) (.l 12424) (.l 81731))) (.n (.n (.l 36161) (.l 19327) (.l 25634)) (.n (.l 85013) (.l 24414) (.l 63801)) (.n (.l 66363) (.l 11490) (.l 39423))) (.n (.n (.l 72472) (.l 34611) (.l 31876)) (.n (.l 38958) (.l 16488) (.l 127733)) (.n (.l 54318) (.l 13508) (.l 89967)))
private def k9c3_115 : KLTree := .n (.n (.n (.l 57166) (.l 24828) (.l 32973)) (.n (.l 37731) (.l 57075) (.l 51221)) (.n (.l 76979) (.l 11993) (.l 179141))) (.n (.n (.l 43453) (.l 16931) (.l 23319)) (.n (.l 53768) (.l 15949) (.l 87933)) (.n (.l 85581) (.l 16618) (.l 45969))) (.n (.n (.l 67725) (.l 21574) (.l 41264)) (.n (.l 39143) (.l 12265) (.l 174546)) (.n (.l 74499) (.l 11698) (.l 129647)))
private def k9c3_116 : KLTree := .n (.n (.n (.l 91284) (.l 33327) (.l 30582)) (.n (.l 47189) (.l 19728) (.l 66602)) (.n (.l 159552) (.l 11220) (.l 128656))) (.n (.n (.l 39838) (.l 21286) (.l 32794)) (.n (.l 38004) (.l 17353) (.l 95367)) (.n (.l 77782) (.l 18765) (.l 52647))) (.n (.n (.l 58289) (.l 27315) (.l 29024)) (.n (.l 45669) (.l 11760) (.l 155247)) (.n (.l 87494) (.l 13045) (.l 141538)))
private def k9c3_117 : KLTree := .n (.n (.n (.l 58053) (.l 25467) (.l 61193)) (.n (.l 34051) (.l 20265) (.l 52876)) (.n (.l 93290) (.l 14643) (.l 86015))) (.n (.n (.l 63510) (.l 17185) (.l 24092)) (.n (.l 59624) (.l 18365) (.l 62545)) (.n (.l 60672) (.l 12043) (.l 35863))) (.n (.n (.l 53733) (.l 26650) (.l 43135)) (.n (.l 37339) (.l 15558) (.l 112891)) (.n (.l 58138) (.l 14662) (.l 62840)))
private def k9c3_118 : KLTree := .n (.n (.n (.l 46372) (.l 32613) (.l 49037)) (.n (.l 45843) (.l 25488) (.l 69925)) (.n (.l 91385) (.l 17133) (.l 115085))) (.n (.n (.l 36035) (.l 19366) (.l 24542)) (.n (.l 33849) (.l 18064) (.l 75246)) (.n (.l 56714) (.l 20998) (.l 47396))) (.n (.n (.l 107561) (.l 17690) (.l 53962)) (.n (.l 31876) (.l 15966) (.l 119789)) (.n (.l 96932) (.l 12612) (.l 254007)))
private def k9c3_119 : KLTree := .n (.n (.n (.l 56961) (.l 37839) (.l 33393)) (.n (.l 42844) (.l 18865) (.l 59423)) (.n (.l 145707) (.l 14629) (.l 120855))) (.n (.n (.l 34790) (.l 20847) (.l 43054)) (.n (.l 38551) (.l 16004) (.l 112660)) (.n (.l 58987) (.l 10642) (.l 54913))) (.n (.n (.l 72710) (.l 30554) (.l 34898)) (.n (.l 48908) (.l 11993) (.l 122630)) (.n (.l 79405) (.l 12784) (.l 248717)))
private def k9c3_120 : KLTree := .n (.n (.n (.l 63356) (.l 40371) (.l 61334)) (.n (.l 44247) (.l 27055) (.l 66695)) (.n (.l 204540) (.l 12420) (.l 76498))) (.n (.n (.l 41086) (.l 28249) (.l 22035)) (.n (.l 60743) (.l 19400) (.l 57465)) (.n (.l 56667) (.l 14542) (.l 40824))) (.n (.n (.l 73718) (.l 39260) (.l 37609)) (.n (.l 50695) (.l 12079) (.l 108415)) (.n (.l 54596) (.l 17235) (.l 66869)))
private def k9c3_121 : KLTree := .n (.n (.n (.l 38736) (.l 26355) (.l 44923)) (.n (.l 46109) (.l 23614) (.l 57777)) (.n (.l 93464) (.l 14613) (.l 162763))) (.n (.n (.l 37391) (.l 32297) (.l 26232)) (.n (.l 49059) (.l 18381) (.l 85036)) (.n (.l 58975) (.l 15513) (.l 62113))) (.n (.n (.l 76360) (.l 20516) (.l 35862)) (.n (.l 32938) (.l 12115) (.l 118523)) (.n (.l 76754) (.l 10705) (.l 116041)))
private def k9c3_122 : KLTree := .n (.n (.n (.l 55915) (.l 72529) (.l 31096)) (.n (.l 73307) (.l 21119) (.l 70496)) (.n (.l 112416) (.l 12588) (.l 100537))) (.n (.n (.l 40283) (.l 18661) (.l 31330)) (.n (.l 41748) (.l 12802) (.l 85841)) (.n (.l 71637) (.l 15126) (.l 62361))) (.n (.n (.l 56608) (.l 21182) (.l 42285)) (.n (.l 37761) (.l 11914) (.l 85901)) (.n (.l 104860) (.l 14445) (.l 77092)))
private def k9c3_123 : KLTree := .n (.n (.n (.l 58620) (.l 41727) (.l 46020)) (.n (.l 33914) (.l 26124) (.l 62014)) (.n (.l 123138) (.l 12001) (.l 82377))) (.n (.n (.l 40270) (.l 19269) (.l 29068)) (.n (.l 57479) (.l 27298) (.l 56334)) (.n (.l 67786) (.l 12247) (.l 50409))) (.n (.n (.l 78500) (.l 32245) (.l 41263)) (.n (.l 54590) (.l 20723) (.l 76259)) (.n (.l 55258) (.l 14100) (.l 77996)))
private def k9c3_124 : KLTree := .n (.n (.n (.l 56291) (.l 24969) (.l 31859)) (.n (.l 39428) (.l 32198) (.l 52065)) (.n (.l 109715) (.l 13139) (.l 148129))) (.n (.n (.l 63662) (.l 19849) (.l 24405)) (.n (.l 46909) (.l 21416) (.l 91794)) (.n (.l 62839) (.l 22974) (.l 50052))) (.n (.n (.l 82582) (.l 18184) (.l 34015)) (.n (.l 40096) (.l 11904) (.l 231034)) (.n (.l 78982) (.l 10000) (.l 129527)))
private def k9c3_125 : KLTree := .n (.n (.n (.l 79454) (.l 53077) (.l 34567)) (.n (.l 36924) (.l 17145) (.l 62132)) (.n (.l 112229) (.l 11427) (.l 162621))) (.n (.n (.l 52114) (.l 20956) (.l 29839)) (.n (.l 34623) (.l 14619) (.l 96796)) (.n (.l 79401) (.l 15404) (.l 48204))) (.n (.n (.l 55519) (.l 27276) (.l 30156)) (.n (.l 33547) (.l 13996) (.l 127470)) (.n (.l 78632) (.l 12092) (.l 303925)))
private def k9c3_126 : KLTree := .n (.n (.n (.l 66295) (.l 26533) (.l 67321)) (.n (.l 46563) (.l 17537) (.l 54766)) (.n (.l 80663) (.l 13935) (.l 82840))) (.n (.n (.l 61718) (.l 15880) (.l 29003)) (.n (.l 53133) (.l 21323) (.l 76286)) (.n (.l 66234) (.l 13387) (.l 36103))) (.n (.n (.l 54825) (.l 30592) (.l 37330)) (.n (.l 43580) (.l 12044) (.l 88376)) (.n (.l 54563) (.l 19339) (.l 67409)))
private def k9c3_127 : KLTree := .n (.n (.n (.l 45684) (.l 28207) (.l 54279)) (.n (.l 39558) (.l 33584) (.l 86290)) (.n (.l 73358) (.l 14049) (.l 121808))) (.n (.n (.l 37010) (.l 20700) (.l 29155)) (.n (.l 35332) (.l 23028) (.l 62289)) (.n (.l 49203) (.l 20997) (.l 65594))) (.n (.n (.l 101729) (.l 18761) (.l 42746)) (.n (.l 35928) (.l 12968) (.l 130249)) (.n (.l 84629) (.l 10762) (.l 162731)))
private def k9c3_128 : KLTree := .n (.n (.n (.l 55013) (.l 40397) (.l 39418)) (.n (.l 39264) (.l 23321) (.l 69257)) (.n (.l 211823) (.l 12042) (.l 105040))) (.n (.n (.l 34436) (.l 20536) (.l 31931)) (.n (.l 41609) (.l 14951) (.l 132820)) (.n (.l 58226) (.l 13360) (.l 62651))) (.n (.n (.l 67305) (.l 32973) (.l 32838)) (.n (.l 37918) (.l 13604) (.l 95845)) (.n (.l 97263) (.l 16227) (.l 153655)))
private def k9c3_129 : KLTree := .n (.n (.n (.l 56464) (.l 36987) (.l 122905)) (.n (.l 37559) (.l 20399) (.l 66383)) (.n (.l 114472) (.l 12840) (.l 106918))) (.n (.n (.l 38402) (.l 20429) (.l 24591)) (.n (.l 70255) (.l 22577) (.l 58358)) (.n (.l 62995) (.l 12180) (.l 52888))) (.n (.n (.l 77804) (.l 55323) (.l 27586)) (.n (.l 48473) (.l 11649) (.l 84699)) (.n (.l 70513) (.l 12814) (.l 64203)))
private def k9c3_130 : KLTree := .n (.n (.n (.l 38784) (.l 25231) (.l 32098)) (.n (.l 40113) (.l 21890) (.l 67060)) (.n (.l 85448) (.l 15227) (.l 138176))) (.n (.n (.l 48786) (.l 25153) (.l 25329)) (.n (.l 68666) (.l 18752) (.l 122482)) (.n (.l 70286) (.l 19262) (.l 61995))) (.n (.n (.l 123142) (.l 18779) (.l 51017)) (.n (.l 38480) (.l 11608) (.l 172142)) (.n (.l 60780) (.l 10258) (.l 118469)))
private def k9c3_131 : KLTree := .n (.n (.n (.l 73452) (.l 57160) (.l 31696)) (.n (.l 46031) (.l 23297) (.l 96656)) (.n (.l 137827) (.l 14272) (.l 85797))) (.n (.n (.l 47581) (.l 18302) (.l 31433)) (.n (.l 58687) (.l 12484) (.l 120240)) (.n (.l 74073) (.l 15834) (.l 49244))) (.n (.n (.l 58232) (.l 24849) (.l 50803)) (.n (.l 38463) (.l 12986) (.l 77754)) (.n (.l 113966) (.l 12168) (.l 163750)))
private def k9c3_132 : KLTree := .n (.n (.n (.l 57877) (.l 35290) (.l 40668)) (.n (.l 34911) (.l 25386) (.l 57891)) (.n (.l 98321) (.l 13703) (.l 71964))) (.n (.n (.l 41954) (.l 21525) (.l 23115)) (.n (.l 96509) (.l 23406) (.l 65859)) (.n (.l 99396) (.l 11410) (.l 41277))) (.n (.n (.l 99807) (.l 25429) (.l 31167)) (.n (.l 48315) (.l 12618) (.l 82321)) (.n (.l 59328) (.l 14056) (.l 68295)))
private def k9c3_133 : KLTree := .n (.n (.n (.l 48740) (.l 23718) (.l 31309)) (.n (.l 49625) (.l 32923) (.l 52957)) (.n (.l 88188) (.l 12655) (.l 213400))) (.n (.n (.l 47157) (.l 18808) (.l 27245)) (.n (.l 41213) (.l 18236) (.l 124526)) (.n (.l 59825) (.l 22711) (.l 50373))) (.n (.n (.l 92613) (.l 20270) (.l 33219)) (.n (.l 39834) (.l 15551) (.l 278041)) (.n (.l 85028) (.l 12401) (.l 181012)))
private def k9c3_134 : KLTree := .n (.n (.n (.l 73212) (.l 39395) (.l 35658)) (.n (.l 45298) (.l 18810) (.l 53761)) (.n (.l 155573) (.l 11243) (.l 142138))) (.n (.n (.l 36210) (.l 24373) (.l 32292)) (.n (.l 35671) (.l 15730) (.l 87522)) (.n (.l 90355) (.l 13288) (.l 45066))) (.n (.n (.l 73543) (.l 27505) (.l 31793)) (.n (.l 38950) (.l 11665) (.l 146251)) (.n (.l 106930) (.l 12554) (.l 158613)))
private def k9c3_135 : KLTree := .n (.n (.n (.l 64827) (.l 30716) (.l 41521)) (.n (.l 37375) (.l 17992) (.l 60616)) (.n (.l 81539) (.l 15258) (.l 78349))) (.n (.n (.l 47767) (.l 17615) (.l 24464)) (.n (.l 51167) (.l 19840) (.l 72665)) (.n (.l 64893) (.l 13475) (.l 35531))) (.n (.n (.l 55564) (.l 28353) (.l 41513)) (.n (.l 41890) (.l 17927) (.l 94077)) (.n (.l 74151) (.l 18821) (.l 52067)))
private def k9c3_136 : KLTree := .n (.n (.n (.l 43589) (.l 29030) (.l 42961)) (.n (.l 43490) (.l 26752) (.l 57307)) (.n (.l 76780) (.l 21511) (.l 120528))) (.n (.n (.l 39129) (.l 19345) (.l 28059)) (.n (.l 34239) (.l 21533) (.l 71779)) (.n (.l 59314) (.l 21912) (.l 71562))) (.n (.n (.l 176161) (.l 17580) (.l 42830)) (.n (.l 31688) (.l 14537) (.l 125298)) (.n (.l 108274) (.l 11231) (.l 152644)))
private def k9c3_137 : KLTree := .n (.n (.n (.l 61758) (.l 52376) (.l 39115)) (.n (.l 37221) (.l 17877) (.l 51436)) (.n (.l 158109) (.l 11998) (.l 109191))) (.n (.n (.l 37242) (.l 21129) (.l 33958)) (.n (.l 41789) (.l 15437) (.l 137213)) (.n (.l 53181) (.l 11515) (.l 90904))) (.n (.n (.l 65348) (.l 28605) (.l 38402)) (.n (.l 57438) (.l 12457) (.l 120879)) (.n (.l 87641) (.l 15338) (.l 327010)))
private def k9c3_138 : KLTree := .n (.n (.n (.l 49414) (.l 55915) (.l 58809)) (.n (.l 45942) (.l 28010) (.l 60553)) (.n (.l 113503) (.l 18699) (.l 106137))) (.n (.n (.l 68039) (.l 19665) (.l 27592)) (.n (.l 51477) (.l 18058) (.l 56707)) (.n (.l 68817) (.l 15730) (.l 50651))) (.n (.n (.l 59469) (.l 34150) (.l 36245)) (.n (.l 58266) (.l 12126) (.l 96406)) (.n (.l 80707) (.l 14973) (.l 87433)))
private def k9c3_139 : KLTree := .n (.n (.n (.l 38535) (.l 37132) (.l 44315)) (.n (.l 37604) (.l 25746) (.l 70400)) (.n (.l 89729) (.l 11878) (.l 142072))) (.n (.n (.l 38062) (.l 22688) (.l 25968)) (.n (.l 53686) (.l 24475) (.l 85698)) (.n (.l 62306) (.l 15754) (.l 77911))) (.n (.n (.l 82710) (.l 18176) (.l 43884)) (.n (.l 36312) (.l 12478) (.l 178590)) (.n (.l 66615) (.l 11565) (.l 110125)))
private def k9c3_140 : KLTree := .n (.n (.n (.l 71232) (.l 68215) (.l 38459)) (.n (.l 54861) (.l 20848) (.l 85561)) (.n (.l 107120) (.l 14484) (.l 84201))) (.n (.n (.l 37786) (.l 18896) (.l 35256)) (.n (.l 38154) (.l 12843) (.l 114059)) (.n (.l 58349) (.l 19447) (.l 54796))) (.n (.n (.l 58755) (.l 19425) (.l 33851)) (.n (.l 53756) (.l 12025) (.l 79909)) (.n (.l 144004) (.l 11910) (.l 97956)))
private def k9c3_141 : KLTree := .n (.n (.n (.l 66218) (.l 28350) (.l 44287)) (.n (.l 34840) (.l 36111) (.l 77511)) (.n (.l 121022) (.l 12424) (.l 77113))) (.n (.n (.l 36680) (.l 18381) (.l 27258)) (.n (.l 67791) (.l 21644) (.l 58626)) (.n (.l 65862) (.l 12109) (.l 38068))) (.n (.n (.l 91163) (.l 34589) (.l 37322)) (.n (.l 38756) (.l 14379) (.l 88418)) (.n (.l 54441) (.l 13332) (.l 99592)))
private def k9c3_142 : KLTree := .n (.n (.n (.l 53875) (.l 26604) (.l 39045)) (.n (.l 39535) (.l 47170) (.l 47823)) (.n (.l 82533) (.l 13255) (.l 165765))) (.n (.n (.l 45064) (.l 19171) (.l 22866)) (.n (.l 58095) (.l 15364) (.l 84735)) (.n (.l 57782) (.l 16542) (.l 44177))) (.n (.n (.l 73311) (.l 23224) (.l 40302)) (.n (.l 35950) (.l 14297) (.l 166951)) (.n (.l 84443) (.l 11968) (.l 120639)))
private def k9c3_143 : KLTree := .n (.n (.n (.l 110373) (.l 40532) (.l 32135)) (.n (.l 40897) (.l 19622) (.l 62553)) (.n (.l 157846) (.l 12588) (.l 120000))) (.n (.n (.l 38416) (.l 21628) (.l 37585)) (.n (.l 38761) (.l 17606) (.l 85701)) (.n (.l 103286) (.l 17718) (.l 62332))) (.n (.n (.l 55358) (.l 30371) (.l 28183)) (.n (.l 40465) (.l 13054) (.l 165351)) (.n (.l 103452) (.l 14206) (.l 117957)))
private def k9c3_144 : KLTree := .n (.n (.n (.l 52167) (.l 25828) (.l 59630)) (.n (.l 37279) (.l 17584) (.l 51421)) (.n (.l 98730) (.l 13561) (.l 78349))) (.n (.n (.l 48179) (.l 15840) (.l 23414)) (.n (.l 48397) (.l 16879) (.l 58337)) (.n (.l 65380) (.l 12275) (.l 42387))) (.n (.n (.l 62716) (.l 25408) (.l 61587)) (.n (.l 39532) (.l 14602) (.l 97728)) (.n (.l 60016) (.l 15717) (.l 55936)))
private def k9c3_145 : KLTree := .n (.n (.n (.l 44311) (.l 31325) (.l 48732)) (.n (.l 42263) (.l 24975) (.l 67757)) (.n (.l 119537) (.l 17427) (.l 107115))) (.n (.n (.l 43185) (.l 22018) (.l 24608)) (.n (.l 35749) (.l 18680) (.l 69298)) (.n (.l 58080) (.l 20374) (.l 47994))) (.n (.n (.l 92391) (.l 20098) (.l 54012)) (.n (.l 31152) (.l 16465) (.l 154306)) (.n (.l 90256) (.l 12449) (.l 209263)))
private def k9c3_146 : KLTree := .n (.n (.n (.l 56859) (.l 36587) (.l 34467)) (.n (.l 43782) (.l 22797) (.l 64826)) (.n (.l 148641) (.l 11941) (.l 119952))) (.n (.n (.l 35103) (.l 20255) (.l 39201)) (.n (.l 37377) (.l 15488) (.l 121095)) (.n (.l 70588) (.l 11765) (.l 63745))) (.n (.n (.l 65258) (.l 27606) (.l 34654)) (.n (.l 50527) (.l 11889) (.l 116745)) (.n (.l 87542) (.l 12784) (.l 219614)))
private def k9c3_147 : KLTree := .n (.n (.n (.l 70260) (.l 39513) (.l 59481)) (.n (.l 63391) (.l 25187) (.l 54611)) (.n (.l 169037) (.l 13296) (.l 82919))) (.n (.n (.l 50522) (.l 24253) (.l 21717)) (.n (.l 67814) (.l 18346) (.l 67252)) (.n (.l 59268) (.l 15187) (.l 40858))) (.n (.n (.l 73561) (.l 47645) (.l 34833)) (.n (.l 45449) (.l 12385) (.l 107021)) (.n (.l 58484) (.l 10712) (.l 72110)))
private def k9c3_148 : KLTree := .n (.n (.n (.l 39475) (.l 33876) (.l 34853)) (.n (.l 46842) (.l 22594) (.l 57951)) (.n (.l 107559) (.l 14613) (.l 164295))) (.n (.n (.l 41597) (.l 39652) (.l 24493)) (.n (.l 48290) (.l 17653) (.l 96006)) (.n (.l 60866) (.l 13929) (.l 63592))) (.n (.n (.l 78813) (.l 22070) (.l 33818)) (.n (.l 33331) (.l 11675) (.l 118350)) (.n (.l 69321) (.l 11207) (.l 116327)))
private def k9c3_149 : KLTree := .n (.n (.n (.l 55081) (.l 51269) (.l 28343)) (.n (.l 53064) (.l 20123) (.l 68590)) (.n (.l 117306) (.l 11741) (.l 93611))) (.n (.n (.l 43689) (.l 19761) (.l 28906)) (.n (.l 42809) (.l 13588) (.l 84058)) (.n (.l 59944) (.l 17018) (.l 57356))) (.n (.n (.l 51196) (.l 21262) (.l 37162)) (.n (.l 48905) (.l 12595) (.l 82799)) (.n (.l 108561) (.l 14734) (.l 88347)))
private def k9c3_150 : KLTree := .n (.n (.n (.l 58626) (.l 49881) (.l 45382)) (.n (.l 35549) (.l 23430) (.l 64707)) (.n (.l 124769) (.l 12158) (.l 97728))) (.n (.n (.l 37632) (.l 27684) (.l 27907)) (.n (.l 64975) (.l 29535) (.l 56458)) (.n (.l 66454) (.l 12247) (.l 36674))) (.n (.n (.l 72185) (.l 28305) (.l 34934)) (.n (.l 49028) (.l 20523) (.l 74246)) (.n (.l 60536) (.l 12031) (.l 71815)))
private def k9c3_151 : KLTree := .n (.n (.n (.l 48347) (.l 29567) (.l 31835)) (.n (.l 38982) (.l 34816) (.l 53854)) (.n (.l 114647) (.l 13817) (.l 178613))) (.n (.n (.l 53335) (.l 19055) (.l 24568)) (.n (.l 48184) (.l 20473) (.l 100373)) (.n (.l 52227) (.l 19625) (.l 52524))) (.n (.n (.l 86099) (.l 17630) (.l 40205)) (.n (.l 44227) (.l 12048) (.l 366236)) (.n (.l 82002) (.l 10603) (.l 160378)))
private def k9c3_152 : KLTree := .n (.n (.n (.l 70447) (.l 36391) (.l 35112)) (.n (.l 36866) (.l 18283) (.l 61472)) (.n (.l 113924) (.l 10920) (.l 166950))) (.n (.n (.l 43394) (.l 21910) (.l 27217)) (.n (.l 34624) (.l 18180) (.l 100625)) (.n (.l 70184) (.l 15136) (.l 58050))) (.n (.n (.l 58401) (.l 25543) (.l 33342)) (.n (.l 36842) (.l 16825) (.l 136034)) (.n (.l 80671) (.l 10801) (.l 227792)))
private def k9c3_153 : KLTree := .n (.n (.n (.l 68159) (.l 26088) (.l 59354)) (.n (.l 45346) (.l 17705) (.l 62615)) (.n (.l 85998) (.l 12751) (.l 93931))) (.n (.n (.l 54872) (.l 15880) (.l 22316)) (.n (.l 51871) (.l 17766) (.l 57556)) (.n (.l 64509) (.l 13417) (.l 35072))) (.n (.n (.l 54309) (.l 31474) (.l 43676)) (.n (.l 41219) (.l 12376) (.l 88526)) (.n (.l 56279) (.l 15644) (.l 70762)))
private def k9c3_154 : KLTree := .n (.n (.n (.l 55228) (.l 27641) (.l 69391)) (.n (.l 56609) (.l 39872) (.l 71039)) (.n (.l 77973) (.l 14851) (.l 130850))) (.n (.n (.l 41852) (.l 23950) (.l 26842)) (.n (.l 33060) (.l 18695) (.l 61974)) (.n (.l 50627) (.l 31230) (.l 52330))) (.n (.n (.l 98862) (.l 19166) (.l 40469)) (.n (.l 33686) (.l 15216) (.l 125575)) (.n (.l 92372) (.l 12840) (.l 161894)))
private def k9c3_155 : KLTree := .n (.n (.n (.l 55431) (.l 50394) (.l 37412)) (.n (.l 39392) (.l 23778) (.l 88959)) (.n (.l 216644) (.l 12042) (.l 120573))) (.n (.n (.l 44710) (.l 20971) (.l 31674)) (.n (.l 41360) (.l 14059) (.l 138558)) (.n (.l 58743) (.l 11025) (.l 62436))) (.n (.n (.l 64874) (.l 35047) (.l 32636)) (.n (.l 40820) (.l 12000) (.l 87301)) (.n (.l 99364) (.l 18552) (.l 152765)))
private def k9c3_156 : KLTree := .n (.n (.n (.l 55158) (.l 36744) (.l 76620)) (.n (.l 44898) (.l 19211) (.l 64377)) (.n (.l 124700) (.l 12117) (.l 99276))) (.n (.n (.l 34510) (.l 19128) (.l 22672)) (.n (.l 74483) (.l 22855) (.l 56310)) (.n (.l 58496) (.l 12295) (.l 46391))) (.n (.n (.l 77886) (.l 46097) (.l 26576)) (.n (.l 57042) (.l 11817) (.l 87150)) (.n (.l 67087) (.l 12491) (.l 76839)))
private def k9c3_157 : KLTree := .n (.n (.n (.l 39842) (.l 26695) (.l 36991)) (.n (.l 39244) (.l 23703) (.l 55923)) (.n (.l 88650) (.l 13185) (.l 116020))) (.n (.n (.l 41583) (.l 33429) (.l 28716)) (.n (.l 66412) (.l 16842) (.l 87609)) (.n (.l 96502) (.l 15619) (.l 60410))) (.n (.n (.l 110508) (.l 19389) (.l 42509)) (.n (.l 37041) (.l 13928) (.l 126174)) (.n (.l 61681) (.l 10023) (.l 103943)))
private def k9c3_158 : KLTree := .n (.n (.n (.l 57787) (.l 48145) (.l 29918)) (.n (.l 48428) (.l 21090) (.l 94059)) (.n (.l 121993) (.l 20484) (.l 93867))) (.n (.n (.l 38713) (.l 19146) (.l 31092)) (.n (.l 45077) (.l 12724) (.l 104925)) (.n (.l 73273) (.l 15584) (.l 45948))) (.n (.n (.l 66523) (.l 22408) (.l 34085)) (.n (.l 37036) (.l 14091) (.l 83695)) (.n (.l 154783) (.l 15784) (.l 98601)))
private def k9c3_159 : KLTree := .n (.n (.n (.l 69239) (.l 40399) (.l 40568)) (.n (.l 36675) (.l 23337) (.l 58008)) (.n (.l 88328) (.l 12564) (.l 76877))) (.n (.n (.l 44820) (.l 16862) (.l 23122)) (.n (.l 131281) (.l 22774) (.l 61747)) (.n (.l 82600) (.l 11150) (.l 42047))) (.n (.n (.l 100942) (.l 26091) (.l 29875)) (.n (.l 48166) (.l 17720) (.l 83139)) (.n (.l 57118) (.l 13199) (.l 69801)))
private def k9c3_160 : KLTree := .n (.n (.n (.l 54788) (.l 25216) (.l 31309)) (.n (.l 38551) (.l 31993) (.l 51304)) (.n (.l 81486) (.l 12697) (.l 230603))) (.n (.n (.l 48436) (.l 18976) (.l 26286)) (.n (.l 39368) (.l 17813) (.l 99200)) (.n (.l 56910) (.l 24083) (.l 49765))) (.n (.n (.l 77037) (.l 21683) (.l 34465)) (.n (.l 32948) (.l 13408) (.l 176773)) (.n (.l 86426) (.l 11934) (.l 191724)))
private def k9c3_161 : KLTree := .n (.n (.n (.l 66967) (.l 39499) (.l 40284)) (.n (.l 45298) (.l 21500) (.l 51845)) (.n (.l 153193) (.l 11815) (.l 128255))) (.n (.n (.l 43273) (.l 26717) (.l 25801)) (.n (.l 35791) (.l 17693) (.l 106459)) (.n (.l 99799) (.l 12689) (.l 46565))) (.n (.n (.l 70652) (.l 27958) (.l 28941)) (.n (.l 38509) (.l 13956) (.l 120833)) (.n (.l 106862) (.l 12410) (.l 412562)))
private def k9c3_162 : KLTree := .n (.n (.n (.l 56908) (.l 25565) (.l 41361)) (.n (.l 36861) (.l 21102) (.l 56750)) (.n (.l 79051) (.l 13360) (.l 80835))) (.n (.n (.l 44576) (.l 17212) (.l 22814)) (.n (.l 48072) (.l 19405) (.l 70087)) (.n (.l 64893) (.l 14059) (.l 35417))) (.n (.n (.l 65296) (.l 30607) (.l 41209)) (.n (.l 41349) (.l 15099) (.l 93996)) (.n (.l 61289) (.l 18821) (.l 52758)))
private def k9c3_163 : KLTree := .n (.n (.n (.l 42765) (.l 29234) (.l 49364)) (.n (.l 41434) (.l 34710) (.l 61145)) (.n (.l 103145) (.l 15941) (.l 126618))) (.n (.n (.l 35685) (.l 18165) (.l 32283)) (.n (.l 40240) (.l 23807) (.l 73704)) (.n (.l 53306) (.l 21412) (.l 59827))) (.n (.n (.l 130563) (.l 17108) (.l 42774)) (.n (.l 33251) (.l 14015) (.l 115544)) (.n (.l 124224) (.l 11231) (.l 159255)))
private def k9c3_164 : KLTree := .n (.n (.n (.l 60065) (.l 63438) (.l 32252)) (.n (.l 41111) (.l 18002) (.l 53328)) (.n (.l 276637) (.l 12727) (.l 104286))) (.n (.n (.l 36200) (.l 26578) (.l 36956)) (.n (.l 43590) (.l 14221) (.l 182456)) (.n (.l 59343) (.l 11681) (.l 72095))) (.n (.n (.l 76859) (.l 27062) (.l 31178)) (.n (.l 52637) (.l 11851) (.l 142796)) (.n (.l 94590) (.l 15461) (.l 244167)))
private def k9c3_165 : KLTree := .n (.n (.n (.l 47613) (.l 44692) (.l 79109)) (.n (.l 39057) (.l 25521) (.l 57012)) (.n (.l 122753) (.l 16564) (.l 74458))) (.n (.n (.l 46794) (.l 19051) (.l 22930)) (.n (.l 51240) (.l 17788) (.l 65393)) (.n (.l 63525) (.l 15029) (.l 52100))) (.n (.n (.l 65981) (.l 37146) (.l 32491)) (.n (.l 67196) (.l 12982) (.l 85707)) (.n (.l 71834) (.l 14801) (.l 82344)))
private def k9c3_166 : KLTree := .n (.n (.n (.l 40240) (.l 38291) (.l 45007)) (.n (.l 39468) (.l 26583) (.l 66503)) (.n (.l 90358) (.l 11719) (.l 174967))) (.n (.n (.l 44270) (.l 25679) (.l 31936)) (.n (.l 46877) (.l 21002) (.l 75749)) (.n (.l 64775) (.l 16335) (.l 85707))) (.n (.n (.l 107234) (.l 18337) (.l 38726)) (.n (.l 37144) (.l 11624) (.l 176337)) (.n (.l 65541) (.l 11549) (.l 143574)))
private def k9c3_167 : KLTree := .n (.n (.n (.l 77944) (.l 84060) (.l 33193)) (.n (.l 49391) (.l 20992) (.l 74226)) (.n (.l 103594) (.l 13644) (.l 80656))) (.n (.n (.l 38406) (.l 19380) (.l 32938)) (.n (.l 38900) (.l 12483) (.l 98497)) (.n (.l 56243) (.l 24377) (.l 50332))) (.n (.n (.l 60736) (.l 19151) (.l 34693)) (.n (.l 45456) (.l 11504) (.l 96878)) (.n (.l 136248) (.l 11910) (.l 114363)))
private def k9c3_168 : KLTree := .n (.n (.n (.l 83472) (.l 27982) (.l 41863)) (.n (.l 42735) (.l 31868) (.l 58670)) (.n (.l 119520) (.l 11988) (.l 81985))) (.n (.n (.l 39641) (.l 18003) (.l 21962)) (.n (.l 66251) (.l 23669) (.l 61171)) (.n (.l 66918) (.l 10974) (.l 49417))) (.n (.n (.l 80774) (.l 35405) (.l 37472)) (.n (.l 42098) (.l 15753) (.l 90449)) (.n (.l 52987) (.l 14163) (.l 114529)))
private def k9c3_169 : KLTree := .n (.n (.n (.l 54520) (.l 25681) (.l 31117)) (.n (.l 37247) (.l 45133) (.l 51195)) (.n (.l 89591) (.l 12449) (.l 235742))) (.n (.n (.l 43453) (.l 17241) (.l 26142)) (.n (.l 52364) (.l 16294) (.l 92481)) (.n (.l 71227) (.l 16609) (.l 50359))) (.n (.n (.l 91091) (.l 20178) (.l 42941)) (.n (.l 34875) (.l 12728) (.l 150820)) (.n (.l 96686) (.l 12158) (.l 118274)))
private def k9c3_170 : KLTree := .n (.n (.n (.l 84392) (.l 34492) (.l 33450)) (.n (.l 50305) (.l 18673) (.l 57051)) (.n (.l 195772) (.l 11067) (.l 133114))) (.n (.n (.l 42234) (.l 21448) (.l 38265)) (.n (.l 43120) (.l 18464) (.l 99382)) (.n (.l 107619) (.l 17362) (.l 49287))) (.n (.n (.l 55743) (.l 24088) (.l 28392)) (.n (.l 44043) (.l 13979) (.l 229891)) (.n (.l 111652) (.l 16740) (.l 133554)))
private def k9c3_171 : KLTree := .n (.n (.n (.l 69920) (.l 30185) (.l 44886)) (.n (.l 39484) (.l 17350) (.l 52719)) (.n (.l 83699) (.l 14790) (.l 88408))) (.n (.n (.l 59320) (.l 18317) (.l 22920)) (.n (.l 53083) (.l 18398) (.l 57006)) (.n (.l 82171) (.l 12471) (.l 33887))) (.n (.n (.l 56371) (.l 25680) (.l 48457)) (.n (.l 45653) (.l 13611) (.l 97731)) (.n (.l 56509) (.l 15717) (.l 58406)))
private def k9c3_172 : KLTree := .n (.n (.n (.l 44088) (.l 30242) (.l 58490)) (.n (.l 45050) (.l 24721) (.l 57113)) (.n (.l 86732) (.l 23701) (.l 125410))) (.n (.n (.l 35139) (.l 24108) (.l 25558)) (.n (.l 36261) (.l 18757) (.l 87829)) (.n (.l 49079) (.l 18566) (.l 49308))) (.n (.n (.l 99492) (.l 17845) (.l 88329)) (.n (.l 31580) (.l 18320) (.l 115737)) (.n (.l 83665) (.l 12925) (.l 252092)))
private def k9c3_173 : KLTree := .n (.n (.n (.l 52280) (.l 36330) (.l 30242)) (.n (.l 40753) (.l 18889) (.l 79177)) (.n (.l 204009) (.l 15440) (.l 122184))) (.n (.n (.l 36784) (.l 20847) (.l 32934)) (.n (.l 39421) (.l 14739) (.l 104922)) (.n (.l 65185) (.l 11380) (.l 66003))) (.n (.n (.l 66386) (.l 27375) (.l 30709)) (.n (.l 47911) (.l 11089) (.l 108306)) (.n (.l 81338) (.l 11997) (.l 169922)))
private def k9c3_174 : KLTree := .n (.n (.n (.l 66263) (.l 37058) (.l 52996)) (.n (.l 43530) (.l 25161) (.l 54611)) (.n (.l 137998) (.l 12931) (.l 97406))) (.n (.n (.l 42522) (.l 22721) (.l 21600)) (.n (.l 71064) (.l 22296) (.l 57826)) (.n (.l 54678) (.l 14669) (.l 40890))) (.n (.n (.l 78915) (.l 36894) (.l 35630)) (.n (.l 48700) (.l 13180) (.l 116337)) (.n (.l 56303) (.l 15592) (.l 72964)))
private def k9c3_175 : KLTree := .n (.n (.n (.l 40208) (.l 27995) (.l 43974)) (.n (.l 51308) (.l 29966) (.l 68486)) (.n (.l 96804) (.l 15604) (.l 159779))) (.n (.n (.l 39350) (.l 29233) (.l 26967)) (.n (.l 56737) (.l 20950) (.l 86407)) (.n (.l 59662) (.l 16518) (.l 66660))) (.n (.n (.l 76295) (.l 23975) (.l 33571)) (.n (.l 31080) (.l 12251) (.l 119749)) (.n (.l 68693) (.l 10197) (.l 123197)))
private def k9c3_176 : KLTree := .n (.n (.n (.l 55081) (.l 51770) (.l 28666)) (.n (.l 53970) (.l 21119) (.l 86436)) (.n (.l 138194) (.l 12591) (.l 88986))) (.n (.n (.l 45655) (.l 22846) (.l 28053)) (.n (.l 46580) (.l 14112) (.l 83619)) (.n (.l 72450) (.l 17335) (.l 61730))) (.n (.n (.l 53101) (.l 22312) (.l 41104)) (.n (.l 42280) (.l 12176) (.l 84869)) (.n (.l 114743) (.l 14748) (.l 81507)))
private def k9c3_177 : KLTree := .n (.n (.n (.l 57831) (.l 38943) (.l 46020)) (.n (.l 35478) (.l 26583) (.l 60225)) (.n (.l 125980) (.l 12743) (.l 81121))) (.n (.n (.l 40270) (.l 18664) (.l 27907)) (.n (.l 63717) (.l 35728) (.l 56356)) (.n (.l 64845) (.l 12492) (.l 38838))) (.n (.n (.l 84098) (.l 36122) (.l 33801)) (.n (.l 45877) (.l 15800) (.l 74105)) (.n (.l 64626) (.l 12743) (.l 70876)))
private def k9c3_178 : KLTree := .n (.n (.n (.l 43043) (.l 32868) (.l 32097)) (.n (.l 40272) (.l 29893) (.l 50173)) (.n (.l 118270) (.l 14794) (.l 164616))) (.n (.n (.l 56894) (.l 22819) (.l 26172)) (.n (.l 48091) (.l 21416) (.l 90569)) (.n (.l 52227) (.l 20763) (.l 51842))) (.n (.n (.l 82187) (.l 17630) (.l 36008)) (.n (.l 38629) (.l 13412) (.l 209676)) (.n (.l 94452) (.l 10730) (.l 160395)))
private def k9c3_179 : KLTree := .n (.n (.n (.l 91246) (.l 38414) (.l 33177)) (.n (.l 36378) (.l 17497) (.l 56931)) (.n (.l 113019) (.l 11450) (.l 155691))) (.n (.n (.l 43448) (.l 24879) (.l 25185)) (.n (.l 36328) (.l 15603) (.l 112248)) (.n (.l 79401) (.l 15136) (.l 48755))) (.n (.n (.l 70417) (.l 31085) (.l 27968)) (.n (.l 37528) (.l 13996) (.l 115679)) (.n (.l 80296) (.l 11870) (.l 232855)))
private def k9c3_180 : KLTree := .n (.n (.n (.l 64986) (.l 31859) (.l 43040)) (.n (.l 37063) (.l 17537) (.l 63556)) (.n (.l 82038) (.l 15517) (.l 97412))) (.n (.n (.l 62010) (.l 16342) (.l 23456)) (.n (.l 50604) (.l 17901) (.l 64071)) (.n (.l 62685) (.l 13336) (.l 33697))) (.n (.n (.l 55820) (.l 31213) (.l 37330)) (.n (.l 42478) (.l 11113) (.l 86211)) (.n (.l 56775) (.l 18424) (.l 60744)))
private def k9c3_181 : KLTree := .n (.n (.n (.l 44939) (.l 28207) (.l 65317)) (.n (.l 42777) (.l 34371) (.l 69897)) (.n (.l 70500) (.l 15629) (.l 155276))) (.n (.n (.l 36084) (.l 23690) (.l 22071)) (.n (.l 36519) (.l 19254) (.l 62128)) (.n (.l 49203) (.l 22026) (.l 59236))) (.n (.n (.l 109612) (.l 18449) (.l 40714)) (.n (.l 35854) (.l 14704) (.l 135889)) (.n (.l 85340) (.l 10649) (.l 229960)))
private def k9c3_182 : KLTree := .n (.n (.n (.l 65976) (.l 55467) (.l 43432)) (.n (.l 43691) (.l 29528) (.l 69257)) (.n (.l 259328) (.l 11876) (.l 119203))) (.n (.n (.l 36901) (.l 20971) (.l 30726)) (.n (.l 41517) (.l 13792) (.l 117403)) (.n (.l 60364) (.l 12972) (.l 54367))) (.n (.n (.l 64957) (.l 40768) (.l 36471)) (.n (.l 39661) (.l 12332) (.l 100412)) (.n (.l 94543) (.l 16995) (.l 161166)))
private def k9c3_183 : KLTree := .n (.n (.n (.l 60087) (.l 40133) (.l 86467)) (.n (.l 42309) (.l 21049) (.l 69892)) (.n (.l 122036) (.l 11739) (.l 92338))) (.n (.n (.l 37379) (.l 19128) (.l 22180)) (.n (.l 74210) (.l 22855) (.l 56396)) (.n (.l 59988) (.l 12537) (.l 51755))) (.n (.n (.l 109501) (.l 44124) (.l 26574)) (.n (.l 57228) (.l 12584) (.l 90893)) (.n (.l 52899) (.l 13575) (.l 78221)))
private def k9c3_184 : KLTree := .n (.n (.n (.l 38732) (.l 27493) (.l 35056)) (.n (.l 48797) (.l 25598) (.l 56517)) (.n (.l 87192) (.l 13775) (.l 117817))) (.n (.n (.l 56187) (.l 29494) (.l 25329)) (.n (.l 75389) (.l 22602) (.l 84693)) (.n (.l 90154) (.l 16234) (.l 67303))) (.n (.n (.l 103765) (.l 20425) (.l 46486)) (.n (.l 33527) (.l 11317) (.l 157922)) (.n (.l 59281) (.l 10162) (.l 118579)))
private def k9c3_185 : KLTree := .n (.n (.n (.l 56800) (.l 51584) (.l 32868)) (.n (.l 43558) (.l 21216) (.l 83700)) (.n (.l 118662) (.l 14040) (.l 82903))) (.n (.n (.l 35716) (.l 17657) (.l 28904)) (.n (.l 52731) (.l 12962) (.l 109945)) (.n (.l 72314) (.l 16265) (.l 52244))) (.n (.n (.l 57676) (.l 22204) (.l 31667)) (.n (.l 36967) (.l 12953) (.l 80614)) (.n (.l 149220) (.l 13634) (.l 109280)))
private def k9c3_186 : KLTree := .n (.n (.n (.l 77154) (.l 37351) (.l 40668)) (.n (.l 34779) (.l 23337) (.l 59030)) (.n (.l 86499) (.l 12705) (.l 73508))) (.n (.n (.l 38326) (.l 16862) (.l 24303)) (.n (.l 92839) (.l 29522) (.l 84098)) (.n (.l 76016) (.l 11311) (.l 37813))) (.n (.n (.l 98476) (.l 25969) (.l 38701)) (.n (.l 42977) (.l 12618) (.l 78298)) (.n (.l 57249) (.l 12757) (.l 75874)))
private def k9c3_187 : KLTree := .n (.n (.n (.l 50143) (.l 22791) (.l 32871)) (.n (.l 37207) (.l 35481) (.l 59212)) (.n (.l 94084) (.l 14092) (.l 298601))) (.n (.n (.l 43766) (.l 19502) (.l 27877)) (.n (.l 43568) (.l 19412) (.l 105971)) (.n (.l 55743) (.l 23994) (.l 52016))) (.n (.n (.l 69893) (.l 17000) (.l 32661)) (.n (.l 33428) (.l 11226) (.l 163201)) (.n (.l 88825) (.l 10794) (.l 211519)))
private def k9c3_188 : KLTree := .n (.n (.n (.l 73208) (.l 38418) (.l 34764)) (.n (.l 45298) (.l 19681) (.l 52033)) (.n (.l 124763) (.l 11176) (.l 137745))) (.n (.n (.l 41611) (.l 24580) (.l 29747)) (.n (.l 34080) (.l 16185) (.l 89424)) (.n (.l 122466) (.l 13884) (.l 46565))) (.n (.n (.l 72135) (.l 29492) (.l 31829)) (.n (.l 36340) (.l 12950) (.l 114433)) (.n (.l 109378) (.l 12382) (.l 367890)))
private def k9c3_189 : KLTree := .n (.n (.n (.l 69496) (.l 25807) (.l 41477)) (.n (.l 37375) (.l 17968) (.l 66995)) (.n (.l 79796) (.l 13222) (.l 81107))) (.n (.n (.l 48810) (.l 16364) (.l 24776)) (.n (.l 43188) (.l 19963) (.l 72551)) (.n (.l 63551) (.l 14948) (.l 38121))) (.n (.n (.l 55231) (.l 30584) (.l 51052)) (.n (.l 43909) (.l 15250) (.l 95415)) (.n (.l 59855) (.l 18821) (.l 55056)))
private def k9c3_190 : KLTree := .n (.n (.n (.l 46337) (.l 29379) (.l 50757)) (.n (.l 41010) (.l 29586) (.l 64342)) (.n (.l 79406) (.l 18261) (.l 125429))) (.n (.n (.l 36241) (.l 20703) (.l 31947)) (.n (.l 35174) (.l 22509) (.l 73878)) (.n (.l 50640) (.l 33117) (.l 71591))) (.n (.n (.l 139357) (.l 17540) (.l 54639)) (.n (.l 33036) (.l 14015) (.l 103421)) (.n (.l 99381) (.l 12616) (.l 172973)))
private def k9c3_191 : KLTree := .n (.n (.n (.l 61784) (.l 51863) (.l 35586)) (.n (.l 39637) (.l 18829) (.l 53029)) (.n (.l 178970) (.l 11269) (.l 90893))) (.n (.n (.l 42189) (.l 19602) (.l 37740)) (.n (.l 46329) (.l 14962) (.l 145562)) (.n (.l 53397) (.l 11240) (.l 66128))) (.n (.n (.l 62279) (.l 31265) (.l 29902)) (.n (.l 50272) (.l 11204) (.l 123301)) (.n (.l 94519) (.l 15785) (.l 229476)))
private def k9c3_192 : KLTree := .n (.n (.n (.l 50478) (.l 62786) (.l 66183)) (.n (.l 36445) (.l 23835) (.l 59167)) (.n (.l 122464) (.l 14372) (.l 100896))) (.n (.n (.l 47259) (.l 19051) (.l 23075)) (.n (.l 51447) (.l 17554) (.l 55832)) (.n (.l 59596) (.l 13462) (.l 45402))) (.n (.n (.l 69987) (.l 32235) (.l 33246)) (.n (.l 60578) (.l 12982) (.l 89683)) (.n (.l 66752) (.l 17628) (.l 91752)))
private def k9c3_193 : KLTree := .n (.n (.n (.l 42139) (.l 39437) (.l 51442)) (.n (.l 39833) (.l 26684) (.l 55770)) (.n (.l 90805) (.l 11896) (.l 126768))) (.n (.n (.l 39487) (.l 25679) (.l 32381)) (.n (.l 55821) (.l 21426) (.l 81082)) (.n (.l 63221) (.l 17156) (.l 129191))) (.n (.n (.l 91442) (.l 17619) (.l 37414)) (.n (.l 43166) (.l 11924) (.l 167079)) (.n (.l 65790) (.l 11677) (.l 127905)))
private def k9c3_194 : KLTree := .n (.n (.n (.l 69843) (.l 67198) (.l 34966)) (.n (.l 56539) (.l 22432) (.l 101954)) (.n (.l 106563) (.l 12102) (.l 82449))) (.n (.n (.l 39076) (.l 19564) (.l 35959)) (.n (.l 38031) (.l 12295) (.l 115133)) (.n (.l 56714) (.l 19516) (.l 43092))) (.n (.n (.l 57809) (.l 19558) (.l 31649)) (.n (.l 45671) (.l 14217) (.l 78293)) (.n (.l 181861) (.l 12396) (.l 93126)))
private def k9c3_195 : KLTree := .n (.n (.n (.l 85336) (.l 32624) (.l 41863)) (.n (.l 34367) (.l 28645) (.l 63458)) (.n (.l 141292) (.l 12424) (.l 97208))) (.n (.n (.l 36161) (.l 20979) (.l 27337)) (.n (.l 85013) (.l 23671) (.l 61607)) (.n (.l 66363) (.l 11490) (.l 39423))) (.n (.n (.l 72472) (.l 34611) (.l 31876)) (.n (.l 39576) (.l 15415) (.l 104022)) (.n (.l 54318) (.l 13583) (.l 92170)))
private def k9c3_196 : KLTree := .n (.n (.n (.l 57166) (.l 24828) (.l 32208)) (.n (.l 37731) (.l 58976) (.l 58103)) (.n (.l 76979) (.l 11993) (.l 243014))) (.n (.n (.l 43453) (.l 16931) (.l 25057)) (.n (.l 53768) (.l 15949) (.l 103482)) (.n (.l 77318) (.l 16618) (.l 45969))) (.n (.n (.l 67725) (.l 22666) (.l 41264)) (.n (.l 41880) (.l 12265) (.l 172748)) (.n (.l 74499) (.l 12951) (.l 122121)))
private def k9c3_197 : KLTree := .n (.n (.n (.l 101595) (.l 33327) (.l 31479)) (.n (.l 47189) (.l 18980) (.l 68655)) (.n (.l 159552) (.l 12659) (.l 152836))) (.n (.n (.l 43343) (.l 21286) (.l 32823)) (.n (.l 38004) (.l 16392) (.l 100727)) (.n (.l 77782) (.l 18765) (.l 65632))) (.n (.n (.l 58289) (.l 27315) (.l 32974)) (.n (.l 51852) (.l 12777) (.l 155247)) (.n (.l 99814) (.l 13045) (.l 141538)))
private def k9c3_198 : KLTree := .n (.n (.n (.l 58053) (.l 25467) (.l 49461)) (.n (.l 34051) (.l 17454) (.l 52876)) (.n (.l 93290) (.l 16115) (.l 86015))) (.n (.n (.l 63510) (.l 17185) (.l 24092)) (.n (.l 59624) (.l 18365) (.l 60569)) (.n (.l 60672) (.l 12043) (.l 35863))) (.n (.n (.l 53733) (.l 28320) (.l 43135)) (.n (.l 39623) (.l 15558) (.l 110609)) (.n (.l 58634) (.l 15161) (.l 55936)))
private def k9c3_199 : KLTree := .n (.n (.n (.l 51967) (.l 34815) (.l 48868)) (.n (.l 45843) (.l 25488) (.l 63424)) (.n (.l 91344) (.l 17133) (.l 112270))) (.n (.n (.l 36035) (.l 19366) (.l 26346)) (.n (.l 33849) (.l 18064) (.l 75246)) (.n (.l 56714) (.l 20998) (.l 47396))) (.n (.n (.l 107561) (.l 17690) (.l 53962)) (.n (.l 31876) (.l 16972) (.l 126810)) (.n (.l 106218) (.l 12612) (.l 254007)))
private def k9c3_200 : KLTree := .n (.n (.n (.l 56961) (.l 36881) (.l 33393)) (.n (.l 42844) (.l 21085) (.l 62643)) (.n (.l 147927) (.l 14629) (.l 177091))) (.n (.n (.l 34790) (.l 20847) (.l 41841)) (.n (.l 38697) (.l 16367) (.l 111995)) (.n (.l 58987) (.l 10642) (.l 54913))) (.n (.n (.l 72710) (.l 29128) (.l 31322)) (.n (.l 48908) (.l 11690) (.l 122630)) (.n (.l 79405) (.l 13160) (.l 201957)))
private def k9c3_201 : KLTree := .n (.n (.n (.l 63356) (.l 48229) (.l 61191)) (.n (.l 49254) (.l 25187) (.l 66695)) (.n (.l 200860) (.l 12360) (.l 76498))) (.n (.n (.l 42209) (.l 28249) (.l 21830)) (.n (.l 58832) (.l 18510) (.l 57465)) (.n (.l 56667) (.l 14542) (.l 46127))) (.n (.n (.l 73718) (.l 39427) (.l 34882)) (.n (.l 49840) (.l 12079) (.l 132861)) (.n (.l 54596) (.l 11431) (.l 66869)))
private def k9c3_202 : KLTree := .n (.n (.n (.l 38736) (.l 26355) (.l 40086)) (.n (.l 44554) (.l 23614) (.l 54763)) (.n (.l 93464) (.l 14613) (.l 164621))) (.n (.n (.l 37391) (.l 32297) (.l 28107)) (.n (.l 49059) (.l 18381) (.l 96039)) (.n (.l 58975) (.l 15513) (.l 62113))) (.n (.n (.l 76448) (.l 19802) (.l 34186)) (.n (.l 32938) (.l 11494) (.l 122219)) (.n (.l 76754) (.l 10705) (.l 112432)))
private def k9c3_203 : KLTree := .n (.n (.n (.l 54362) (.l 72529) (.l 31096)) (.n (.l 73307) (.l 21119) (.l 71631)) (.n (.l 112416) (.l 12588) (.l 106264))) (.n (.n (.l 40283) (.l 18661) (.l 31330)) (.n (.l 41748) (.l 12802) (.l 85401)) (.n (.l 74561) (.l 15126) (.l 62784))) (.n (.n (.l 53472) (.l 21182) (.l 42285)) (.n (.l 38209) (.l 11914) (.l 86071)) (.n (.l 99607) (.l 14445) (.l 76698)))
private def k9c3_204 : KLTree := .n (.n (.n (.l 58620) (.l 40582) (.l 46020)) (.n (.l 33914) (.l 26124) (.l 62014)) (.n (.l 109022) (.l 12001) (.l 82377))) (.n (.n (.l 40270) (.l 19269) (.l 29068)) (.n (.l 57479) (.l 27298) (.l 58764)) (.n (.l 67786) (.l 17093) (.l 42729))) (.n (.n (.l 83635) (.l 36926) (.l 38546)) (.n (.l 66932) (.l 17090) (.l 78327)) (.n (.l 55258) (.l 12884) (.l 104666)))
private def k9c3_205 : KLTree := .n (.n (.n (.l 56291) (.l 28057) (.l 31859)) (.n (.l 39428) (.l 33104) (.l 50623)) (.n (.l 111618) (.l 13139) (.l 148129))) (.n (.n (.l 56722) (.l 20178) (.l 24405)) (.n (.l 53489) (.l 27285) (.l 93409)) (.n (.l 70139) (.l 22974) (.l 53095))) (.n (.n (.l 82500) (.l 20141) (.l 34015)) (.n (.l 40096) (.l 11904) (.l 226418)) (.n (.l 78982) (.l 10000) (.l 140198)))
private def k9c3_206 : KLTree := .n (.n (.n (.l 72396) (.l 51629) (.l 36494)) (.n (.l 36924) (.l 17145) (.l 61935)) (.n (.l 112229) (.l 12050) (.l 162621))) (.n (.n (.l 52114) (.l 20956) (.l 26781)) (.n (.l 35242) (.l 13882) (.l 96156)) (.n (.l 79401) (.l 15404) (.l 54235))) (.n (.n (.l 58476) (.l 31883) (.l 27948)) (.n (.l 33547) (.l 14013) (.l 126763)) (.n (.l 78632) (.l 12735) (.l 413486)))
private def k9c3_207 : KLTree := .n (.n (.n (.l 74493) (.l 25479) (.l 73878)) (.n (.l 47844) (.l 18561) (.l 54165)) (.n (.l 80663) (.l 13795) (.l 89130))) (.n (.n (.l 74368) (.l 15880) (.l 26904)) (.n (.l 53133) (.l 21323) (.l 82857)) (.n (.l 64509) (.l 13387) (.l 37016))) (.n (.n (.l 54825) (.l 30592) (.l 37330)) (.n (.l 43580) (.l 12044) (.l 92095)) (.n (.l 56031) (.l 19197) (.l 67409)))
private def k9c3_208 : KLTree := .n (.n (.n (.l 45684) (.l 33293) (.l 58672)) (.n (.l 39558) (.l 33584) (.l 73023)) (.n (.l 81698) (.l 14049) (.l 133079))) (.n (.n (.l 40277) (.l 20700) (.l 27926)) (.n (.l 35332) (.l 23028) (.l 62289)) (.n (.l 49203) (.l 26958) (.l 65292))) (.n (.n (.l 101729) (.l 18491) (.l 42746)) (.n (.l 35928) (.l 12968) (.l 130249)) (.n (.l 84629) (.l 10762) (.l 177502)))
private def k9c3_209 : KLTree := .n (.n (.n (.l 55013) (.l 42377) (.l 39418)) (.n (.l 39264) (.l 29854) (.l 78870)) (.n (.l 207363) (.l 12042) (.l 115748))) (.n (.n (.l 34436) (.l 20536) (.l 30423)) (.n (.l 41609) (.l 15002) (.l 124447)) (.n (.l 60147) (.l 11328) (.l 69819))) (.n (.n (.l 67305) (.l 34129) (.l 34006)) (.n (.l 37234) (.l 13604) (.l 97927)) (.n (.l 92141) (.l 18720) (.l 158065)))
private def k9c3_210 : KLTree := .n (.n (.n (.l 62289) (.l 36987) (.l 89906)) (.n (.l 39068) (.l 20399) (.l 64377)) (.n (.l 114472) (.l 13212) (.l 122669))) (.n (.n (.l 38402) (.l 20863) (.l 25913)) (.n (.l 70748) (.l 22577) (.l 58358)) (.n (.l 69381) (.l 12798) (.l 55239))) (.n (.n (.l 77804) (.l 56360) (.l 27586)) (.n (.l 48473) (.l 11649) (.l 88917)) (.n (.l 59743) (.l 12556) (.l 64203)))
private def k9c3_211 : KLTree := .n (.n (.n (.l 38152) (.l 24893) (.l 32402)) (.n (.l 40113) (.l 21890) (.l 67415)) (.n (.l 85448) (.l 15227) (.l 114597))) (.n (.n (.l 44405) (.l 25153) (.l 25329)) (.n (.l 60408) (.l 18667) (.l 98507)) (.n (.l 70286) (.l 19262) (.l 61995))) (.n (.n (.l 114951) (.l 18779) (.l 51017)) (.n (.l 44964) (.l 11608) (.l 172915)) (.n (.l 60780) (.l 10258) (.l 106675)))
private def k9c3_212 : KLTree := .n (.n (.n (.l 68977) (.l 47193) (.l 31696)) (.n (.l 46031) (.l 23297) (.l 98008)) (.n (.l 133546) (.l 14272) (.l 85411))) (.n (.n (.l 42331) (.l 18302) (.l 28674)) (.n (.l 46660) (.l 12484) (.l 110476)) (.n (.l 72717) (.l 15834) (.l 49244))) (.n (.n (.l 58232) (.l 24820) (.l 43430)) (.n (.l 38463) (.l 12986) (.l 77754)) (.n (.l 113966) (.l 12168) (.l 129619)))
private def k9c3_213 : KLTree := .n (.n (.n (.l 57877) (.l 39870) (.l 43010)) (.n (.l 34911) (.l 25386) (.l 61576)) (.n (.l 98321) (.l 12709) (.l 70633))) (.n (.n (.l 40880) (.l 20305) (.l 23115)) (.n (.l 86852) (.l 25696) (.l 65859)) (.n (.l 75376) (.l 11150) (.l 36688))) (.n (.n (.l 88543) (.l 25429) (.l 29875)) (.n (.l 48315) (.l 19941) (.l 83559)) (.n (.l 60716) (.l 14056) (.l 67577)))
private def k9c3_214 : KLTree := .n (.n (.n (.l 48740) (.l 23718) (.l 31309)) (.n (.l 38551) (.l 32923) (.l 52818)) (.n (.l 86538) (.l 12655) (.l 213400))) (.n (.n (.l 53486) (.l 18808) (.l 27244)) (.n (.l 41213) (.l 18236) (.l 124526)) (.n (.l 59825) (.l 22711) (.l 46589))) (.n (.n (.l 92613) (.l 22795) (.l 35369)) (.n (.l 37386) (.l 15745) (.l 225340)) (.n (.l 92690) (.l 12401) (.l 169994)))
private def k9c3_215 : KLTree := .n (.n (.n (.l 75502) (.l 44636) (.l 30754)) (.n (.l 48352) (.l 18810) (.l 57990)) (.n (.l 155573) (.l 11243) (.l 123450))) (.n (.n (.l 36210) (.l 32166) (.l 31659)) (.n (.l 35671) (.l 15730) (.l 87522)) (.n (.l 90355) (.l 13288) (.l 45066))) (.n (.n (.l 67358) (.l 27505) (.l 30740)) (.n (.l 38950) (.l 11665) (.l 148774)) (.n (.l 106930) (.l 12554) (.l 158613)))
private def k9c3_216 : KLTree := .n (.n (.n (.l 64827) (.l 26372) (.l 41521)) (.n (.l 37375) (.l 17944) (.l 56684)) (.n (.l 81539) (.l 14027) (.l 78349))) (.n (.n (.l 51077) (.l 19161) (.l 24464)) (.n (.l 51167) (.l 19954) (.l 72665)) (.n (.l 64893) (.l 13475) (.l 34572))) (.n (.n (.l 55564) (.l 28353) (.l 41513)) (.n (.l 41890) (.l 21992) (.l 96625)) (.n (.l 74151) (.l 18821) (.l 63673)))
private def k9c3_217 : KLTree := .n (.n (.n (.l 43589) (.l 28975) (.l 42584)) (.n (.l 43490) (.l 26752) (.l 57307)) (.n (.l 76780) (.l 17716) (.l 126864))) (.n (.n (.l 38019) (.l 18848) (.l 26756)) (.n (.l 34239) (.l 21401) (.l 73207)) (.n (.l 54549) (.l 21912) (.l 71562))) (.n (.n (.l 176161) (.l 17580) (.l 42830)) (.n (.l 31688) (.l 14537) (.l 125225)) (.n (.l 108274) (.l 11580) (.l 152644)))
private def k9c3_218 : KLTree := .n (.n (.n (.l 61407) (.l 51132) (.l 37529)) (.n (.l 37221) (.l 17877) (.l 53338)) (.n (.l 159813) (.l 12011) (.l 98572))) (.n (.n (.l 37242) (.l 21129) (.l 33958)) (.n (.l 41789) (.l 14293) (.l 136403)) (.n (.l 52441) (.l 11515) (.l 81581))) (.n (.n (.l 65348) (.l 29201) (.l 34666)) (.n (.l 57438) (.l 11305) (.l 127808)) (.n (.l 87641) (.l 16310) (.l 294851)))
private def k9c3_219 : KLTree := .n (.n (.n (.l 49414) (.l 54763) (.l 58625)) (.n (.l 39064) (.l 23784) (.l 62655)) (.n (.l 111336) (.l 15114) (.l 94738))) (.n (.n (.l 55678) (.l 19665) (.l 23670)) (.n (.l 51477) (.l 17788) (.l 54788)) (.n (.l 70671) (.l 13806) (.l 55491))) (.n (.n (.l 59469) (.l 35140) (.l 36245)) (.n (.l 58266) (.l 12126) (.l 107587)) (.n (.l 66752) (.l 15824) (.l 85031)))
private def k9c3_220 : KLTree := .n (.n (.n (.l 43752) (.l 37115) (.l 44315)) (.n (.l 42366) (.l 27852) (.l 64520)) (.n (.l 90932) (.l 11878) (.l 162231))) (.n (.n (.l 38062) (.l 22688) (.l 25968)) (.n (.l 53686) (.l 22031) (.l 100381)) (.n (.l 62306) (.l 15754) (.l 79327))) (.n (.n (.l 82710) (.l 18176) (.l 43884)) (.n (.l 36312) (.l 13495) (.l 161272)) (.n (.l 69025) (.l 10846) (.l 119304)))
private def k9c3_221 : KLTree := .n (.n (.n (.l 71999) (.l 60312) (.l 40421)) (.n (.l 54861) (.l 20965) (.l 85561)) (.n (.l 102973) (.l 14484) (.l 85628))) (.n (.n (.l 37786) (.l 18896) (.l 35256)) (.n (.l 38154) (.l 12843) (.l 109825)) (.n (.l 59126) (.l 21464) (.l 48511))) (.n (.n (.l 61062) (.l 19929) (.l 32700)) (.n (.l 45712) (.l 12477) (.l 85312)) (.n (.l 144004) (.l 11910) (.l 103750)))
private def k9c3_222 : KLTree := .n (.n (.n (.l 66218) (.l 28350) (.l 43269)) (.n (.l 34840) (.l 32668) (.l 58620)) (.n (.l 120279) (.l 12424) (.l 77113))) (.n (.n (.l 36680) (.l 18381) (.l 27258)) (.n (.l 67791) (.l 21644) (.l 58626)) (.n (.l 65862) (.l 11529) (.l 38068))) (.n (.n (.l 82188) (.l 34589) (.l 32741)) (.n (.l 39204) (.l 14379) (.l 88418)) (.n (.l 54441) (.l 13332) (.l 94388)))
private def k9c3_223 : KLTree := .n (.n (.n (.l 53743) (.l 33383) (.l 32679)) (.n (.l 39535) (.l 37928) (.l 47823)) (.n (.l 78954) (.l 12449) (.l 165765))) (.n (.n (.l 45064) (.l 19171) (.l 23474)) (.n (.l 58095) (.l 15364) (.l 84735)) (.n (.l 57782) (.l 16542) (.l 44177))) (.n (.n (.l 71232) (.l 23224) (.l 40302)) (.n (.l 35043) (.l 14003) (.l 169736)) (.n (.l 84443) (.l 11968) (.l 121162)))
private def k9c3_224 : KLTree := .n (.n (.n (.l 110373) (.l 33529) (.l 32135)) (.n (.l 43382) (.l 19622) (.l 61944)) (.n (.l 157846) (.l 13782) (.l 120493))) (.n (.n (.l 36503) (.l 21628) (.l 32422)) (.n (.l 38761) (.l 17606) (.l 85701)) (.n (.l 103286) (.l 16906) (.l 56944))) (.n (.n (.l 55358) (.l 31287) (.l 28608)) (.n (.l 40465) (.l 13619) (.l 149881)) (.n (.l 111588) (.l 14206) (.l 128112)))
private def k9c3_225 : KLTree := .n (.n (.n (.l 52167) (.l 27073) (.l 59630)) (.n (.l 37238) (.l 18206) (.l 53731)) (.n (.l 78749) (.l 14533) (.l 90822))) (.n (.n (.l 48955) (.l 15840) (.l 22251)) (.n (.l 48397) (.l 16879) (.l 58337)) (.n (.l 65380) (.l 12707) (.l 42387))) (.n (.n (.l 62716) (.l 26307) (.l 43135)) (.n (.l 39532) (.l 13713) (.l 99493)) (.n (.l 60016) (.l 15717) (.l 55936)))
private def k9c3_226 : KLTree := .n (.n (.n (.l 44311) (.l 31325) (.l 48732)) (.n (.l 45391) (.l 24671) (.l 67757)) (.n (.l 101559) (.l 17427) (.l 107115))) (.n (.n (.l 37760) (.l 23423) (.l 23873)) (.n (.l 36038) (.l 18680) (.l 69298)) (.n (.l 53224) (.l 20590) (.l 48206))) (.n (.n (.l 92391) (.l 20885) (.l 58960)) (.n (.l 31152) (.l 18376) (.l 154024)) (.n (.l 103668) (.l 12449) (.l 251594)))
private def k9c3_227 : KLTree := .n (.n (.n (.l 56859) (.l 36587) (.l 34467)) (.n (.l 45855) (.l 22764) (.l 64826)) (.n (.l 148641) (.l 11941) (.l 122416))) (.n (.n (.l 35103) (.l 20255) (.l 36452)) (.n (.l 37377) (.l 14497) (.l 120685)) (.n (.l 70588) (.l 11765) (.l 58443))) (.n (.n (.l 65258) (.l 27606) (.l 34654)) (.n (.l 47530) (.l 11889) (.l 118339)) (.n (.l 87542) (.l 12784) (.l 210131)))
private def k9c3_228 : KLTree := .n (.n (.n (.l 68165) (.l 39513) (.l 55357)) (.n (.l 48236) (.l 35445) (.l 54611)) (.n (.l 152542) (.l 15749) (.l 82919))) (.n (.n (.l 50522) (.l 29168) (.l 21717)) (.n (.l 64250) (.l 18346) (.l 67099)) (.n (.l 58716) (.l 17025) (.l 43013))) (.n (.n (.l 73561) (.l 48333) (.l 37298)) (.n (.l 45449) (.l 12351) (.l 107021)) (.n (.l 58484) (.l 13860) (.l 71038)))
private def k9c3_229 : KLTree := .n (.n (.n (.l 39475) (.l 30443) (.l 41737)) (.n (.l 48236) (.l 22594) (.l 52590)) (.n (.l 107559) (.l 14613) (.l 164295))) (.n (.n (.l 41597) (.l 39652) (.l 24493)) (.n (.l 48290) (.l 22465) (.l 100459)) (.n (.l 73432) (.l 13929) (.l 81400))) (.n (.n (.l 78813) (.l 19337) (.l 33818)) (.n (.l 33331) (.l 11675) (.l 120809)) (.n (.l 69321) (.l 10635) (.l 134533)))
private def k9c3_230 : KLTree := .n (.n (.n (.l 55081) (.l 51269) (.l 28343)) (.n (.l 53064) (.l 20123) (.l 75630)) (.n (.l 118649) (.l 11741) (.l 84557))) (.n (.n (.l 40692) (.l 19253) (.l 28906)) (.n (.l 42809) (.l 13588) (.l 84041)) (.n (.l 59944) (.l 18028) (.l 66173))) (.n (.n (.l 54184) (.l 21262) (.l 37162)) (.n (.l 48905) (.l 12595) (.l 80130)) (.n (.l 105508) (.l 14734) (.l 99058)))
private def k9c3_231 : KLTree := .n (.n (.n (.l 55932) (.l 45761) (.l 45132)) (.n (.l 35549) (.l 23430) (.l 62385)) (.n (.l 124769) (.l 12158) (.l 102063))) (.n (.n (.l 37632) (.l 25003) (.l 27907)) (.n (.l 64975) (.l 32880) (.l 57808)) (.n (.l 76936) (.l 12247) (.l 36674))) (.n (.n (.l 79908) (.l 32302) (.l 34157)) (.n (.l 48348) (.l 20523) (.l 74246)) (.n (.l 54779) (.l 12772) (.l 71815)))
private def k9c3_232 : KLTree := .n (.n (.n (.l 48347) (.l 29554) (.l 31835)) (.n (.l 38852) (.l 34816) (.l 52232)) (.n (.l 105903) (.l 13817) (.l 178613))) (.n (.n (.l 49466) (.l 19055) (.l 24568)) (.n (.l 46909) (.l 20473) (.l 85114)) (.n (.l 52227) (.l 19005) (.l 52524))) (.n (.n (.l 96371) (.l 17630) (.l 38534)) (.n (.l 39131) (.l 12048) (.l 227326)) (.n (.l 96062) (.l 10603) (.l 164709)))
private def k9c3_233 : KLTree := .n (.n (.n (.l 70447) (.l 36391) (.l 35112)) (.n (.l 36866) (.l 17266) (.l 61254)) (.n (.l 116879) (.l 10920) (.l 166950))) (.n (.n (.l 43394) (.l 21910) (.l 27217)) (.n (.l 34624) (.l 18180) (.l 100302)) (.n (.l 70184) (.l 17271) (.l 52720))) (.n (.n (.l 58401) (.l 25543) (.l 33342)) (.n (.l 36842) (.l 16825) (.l 127213)) (.n (.l 80671) (.l 10801) (.l 208787)))
private def k9c3_234 : KLTree := .n (.n (.n (.l 68159) (.l 26088) (.l 55150)) (.n (.l 45346) (.l 17537) (.l 66213)) (.n (.l 98447) (.l 12751) (.l 93931))) (.n (.n (.l 54872) (.l 15880) (.l 22316)) (.n (.l 51871) (.l 17766) (.l 57556)) (.n (.l 64509) (.l 13417) (.l 34787))) (.n (.n (.l 54309) (.l 29812) (.l 43676)) (.n (.l 41219) (.l 12376) (.l 88526)) (.n (.l 59182) (.l 15644) (.l 68453)))
private def k9c3_235 : KLTree := .n (.n (.n (.l 49584) (.l 27641) (.l 72133)) (.n (.l 48083) (.l 37214) (.l 82946)) (.n (.l 76103) (.l 14851) (.l 125649))) (.n (.n (.l 38716) (.l 23110) (.l 25135)) (.n (.l 33060) (.l 18695) (.l 63517)) (.n (.l 50627) (.l 28096) (.l 54935))) (.n (.n (.l 98862) (.l 19616) (.l 38908)) (.n (.l 33686) (.l 17270) (.l 129019)) (.n (.l 94425) (.l 12046) (.l 159149)))
private def k9c3_236 : KLTree := .n (.n (.n (.l 55431) (.l 50394) (.l 56805)) (.n (.l 39264) (.l 21771) (.l 87346)) (.n (.l 216644) (.l 12042) (.l 120573))) (.n (.n (.l 37221) (.l 20971) (.l 30423)) (.n (.l 41360) (.l 14059) (.l 162156)) (.n (.l 58743) (.l 11025) (.l 62436))) (.n (.n (.l 64512) (.l 35047) (.l 32955)) (.n (.l 40820) (.l 12000) (.l 87934)) (.n (.l 96458) (.l 18552) (.l 147339)))
private def k9c3_237 : KLTree := .n (.n (.n (.l 58185) (.l 36041) (.l 73198)) (.n (.l 44898) (.l 19211) (.l 71144)) (.n (.l 124683) (.l 13662) (.l 99276))) (.n (.n (.l 34510) (.l 20132) (.l 22672)) (.n (.l 74483) (.l 23277) (.l 58579)) (.n (.l 58496) (.l 12295) (.l 50085))) (.n (.n (.l 83642) (.l 46641) (.l 26576)) (.n (.l 57042) (.l 11817) (.l 87150)) (.n (.l 67087) (.l 12636) (.l 68090)))
private def k9c3_238 : KLTree := .n (.n (.n (.l 39842) (.l 25534) (.l 36991)) (.n (.l 38538) (.l 23028) (.l 55923)) (.n (.l 88650) (.l 13992) (.l 120688))) (.n (.n (.l 41583) (.l 33429) (.l 32000)) (.n (.l 63232) (.l 16842) (.l 88642)) (.n (.l 87323) (.l 15619) (.l 60410))) (.n (.n (.l 110508) (.l 19389) (.l 42509)) (.n (.l 37041) (.l 11837) (.l 128716)) (.n (.l 60128) (.l 10023) (.l 103760)))
private def k9c3_239 : KLTree := .n (.n (.n (.l 60050) (.l 48145) (.l 29918)) (.n (.l 48428) (.l 21090) (.l 88245)) (.n (.l 121993) (.l 15567) (.l 90828))) (.n (.n (.l 37321) (.l 18967) (.l 31092)) (.n (.l 45077) (.l 12724) (.l 107158)) (.n (.l 73273) (.l 15584) (.l 45948))) (.n (.n (.l 66523) (.l 22408) (.l 34085)) (.n (.l 39802) (.l 13119) (.l 83695)) (.n (.l 121258) (.l 15784) (.l 101691)))
private def k9c3_240 : KLTree := .n (.n (.n (.l 59600) (.l 40399) (.l 42224)) (.n (.l 35366) (.l 25843) (.l 60144)) (.n (.l 88711) (.l 12522) (.l 75689))) (.n (.n (.l 39755) (.l 16862) (.l 23122)) (.n (.l 68144) (.l 22774) (.l 68849)) (.n (.l 77018) (.l 11150) (.l 42047))) (.n (.n (.l 100942) (.l 26091) (.l 29875)) (.n (.l 53377) (.l 17720) (.l 82779)) (.n (.l 57118) (.l 13199) (.l 69801)))
private def k9c3_241 : KLTree := .n (.n (.n (.l 54788) (.l 24609) (.l 31309)) (.n (.l 38551) (.l 31993) (.l 51304)) (.n (.l 81486) (.l 12584) (.l 244894))) (.n (.n (.l 45576) (.l 18976) (.l 26286)) (.n (.l 38895) (.l 18795) (.l 99206)) (.n (.l 56910) (.l 24083) (.l 46640))) (.n (.n (.l 73038) (.l 21683) (.l 38077)) (.n (.l 33081) (.l 13408) (.l 178608)) (.n (.l 86426) (.l 11934) (.l 174716)))
private def k9c3_242 : KLTree := .n (.n (.n (.l 66967) (.l 39499) (.l 31241)) (.n (.l 45298) (.l 21500) (.l 51845)) (.n (.l 171206) (.l 11391) (.l 132644))) (.n (.n (.l 36490) (.l 24373) (.l 25801)) (.n (.l 35791) (.l 17693) (.l 106459)) (.n (.l 99799) (.l 12536) (.l 46565))) (.n (.n (.l 91265) (.l 27958) (.l 28941)) (.n (.l 38509) (.l 11665) (.l 121182)) (.n (.l 106862) (.l 12410) (.l 252203)))
private def k9c4_0 : KLTree := .n k9c3_0 k9c3_1 k9c3_2
private def k9c4_1 : KLTree := .n k9c3_3 k9c3_4 k9c3_5
private def k9c4_2 : KLTree := .n k9c3_6 k9c3_7 k9c3_8
private def k9c4_3 : KLTree := .n k9c3_9 k9c3_10 k9c3_11
private def k9c4_4 : KLTree := .n k9c3_12 k9c3_13 k9c3_14
private def k9c4_5 : KLTree := .n k9c3_15 k9c3_16 k9c3_17
private def k9c4_6 : KLTree := .n k9c3_18 k9c3_19 k9c3_20
private def k9c4_7 : KLTree := .n k9c3_21 k9c3_22 k9c3_23
private def k9c4_8 : KLTree := .n k9c3_24 k9c3_25 k9c3_26
private def k9c4_9 : KLTree := .n k9c3_27 k9c3_28 k9c3_29
private def k9c4_10 : KLTree := .n k9c3_30 k9c3_31 k9c3_32
private def k9c4_11 : KLTree := .n k9c3_33 k9c3_34 k9c3_35
private def k9c4_12 : KLTree := .n k9c3_36 k9c3_37 k9c3_38
private def k9c4_13 : KLTree := .n k9c3_39 k9c3_40 k9c3_41
private def k9c4_14 : KLTree := .n k9c3_42 k9c3_43 k9c3_44
private def k9c4_15 : KLTree := .n k9c3_45 k9c3_46 k9c3_47
private def k9c4_16 : KLTree := .n k9c3_48 k9c3_49 k9c3_50
private def k9c4_17 : KLTree := .n k9c3_51 k9c3_52 k9c3_53
private def k9c4_18 : KLTree := .n k9c3_54 k9c3_55 k9c3_56
private def k9c4_19 : KLTree := .n k9c3_57 k9c3_58 k9c3_59
private def k9c4_20 : KLTree := .n k9c3_60 k9c3_61 k9c3_62
private def k9c4_21 : KLTree := .n k9c3_63 k9c3_64 k9c3_65
private def k9c4_22 : KLTree := .n k9c3_66 k9c3_67 k9c3_68
private def k9c4_23 : KLTree := .n k9c3_69 k9c3_70 k9c3_71
private def k9c4_24 : KLTree := .n k9c3_72 k9c3_73 k9c3_74
private def k9c4_25 : KLTree := .n k9c3_75 k9c3_76 k9c3_77
private def k9c4_26 : KLTree := .n k9c3_78 k9c3_79 k9c3_80
private def k9c4_27 : KLTree := .n k9c3_81 k9c3_82 k9c3_83
private def k9c4_28 : KLTree := .n k9c3_84 k9c3_85 k9c3_86
private def k9c4_29 : KLTree := .n k9c3_87 k9c3_88 k9c3_89
private def k9c4_30 : KLTree := .n k9c3_90 k9c3_91 k9c3_92
private def k9c4_31 : KLTree := .n k9c3_93 k9c3_94 k9c3_95
private def k9c4_32 : KLTree := .n k9c3_96 k9c3_97 k9c3_98
private def k9c4_33 : KLTree := .n k9c3_99 k9c3_100 k9c3_101
private def k9c4_34 : KLTree := .n k9c3_102 k9c3_103 k9c3_104
private def k9c4_35 : KLTree := .n k9c3_105 k9c3_106 k9c3_107
private def k9c4_36 : KLTree := .n k9c3_108 k9c3_109 k9c3_110
private def k9c4_37 : KLTree := .n k9c3_111 k9c3_112 k9c3_113
private def k9c4_38 : KLTree := .n k9c3_114 k9c3_115 k9c3_116
private def k9c4_39 : KLTree := .n k9c3_117 k9c3_118 k9c3_119
private def k9c4_40 : KLTree := .n k9c3_120 k9c3_121 k9c3_122
private def k9c4_41 : KLTree := .n k9c3_123 k9c3_124 k9c3_125
private def k9c4_42 : KLTree := .n k9c3_126 k9c3_127 k9c3_128
private def k9c4_43 : KLTree := .n k9c3_129 k9c3_130 k9c3_131
private def k9c4_44 : KLTree := .n k9c3_132 k9c3_133 k9c3_134
private def k9c4_45 : KLTree := .n k9c3_135 k9c3_136 k9c3_137
private def k9c4_46 : KLTree := .n k9c3_138 k9c3_139 k9c3_140
private def k9c4_47 : KLTree := .n k9c3_141 k9c3_142 k9c3_143
private def k9c4_48 : KLTree := .n k9c3_144 k9c3_145 k9c3_146
private def k9c4_49 : KLTree := .n k9c3_147 k9c3_148 k9c3_149
private def k9c4_50 : KLTree := .n k9c3_150 k9c3_151 k9c3_152
private def k9c4_51 : KLTree := .n k9c3_153 k9c3_154 k9c3_155
private def k9c4_52 : KLTree := .n k9c3_156 k9c3_157 k9c3_158
private def k9c4_53 : KLTree := .n k9c3_159 k9c3_160 k9c3_161
private def k9c4_54 : KLTree := .n k9c3_162 k9c3_163 k9c3_164
private def k9c4_55 : KLTree := .n k9c3_165 k9c3_166 k9c3_167
private def k9c4_56 : KLTree := .n k9c3_168 k9c3_169 k9c3_170
private def k9c4_57 : KLTree := .n k9c3_171 k9c3_172 k9c3_173
private def k9c4_58 : KLTree := .n k9c3_174 k9c3_175 k9c3_176
private def k9c4_59 : KLTree := .n k9c3_177 k9c3_178 k9c3_179
private def k9c4_60 : KLTree := .n k9c3_180 k9c3_181 k9c3_182
private def k9c4_61 : KLTree := .n k9c3_183 k9c3_184 k9c3_185
private def k9c4_62 : KLTree := .n k9c3_186 k9c3_187 k9c3_188
private def k9c4_63 : KLTree := .n k9c3_189 k9c3_190 k9c3_191
private def k9c4_64 : KLTree := .n k9c3_192 k9c3_193 k9c3_194
private def k9c4_65 : KLTree := .n k9c3_195 k9c3_196 k9c3_197
private def k9c4_66 : KLTree := .n k9c3_198 k9c3_199 k9c3_200
private def k9c4_67 : KLTree := .n k9c3_201 k9c3_202 k9c3_203
private def k9c4_68 : KLTree := .n k9c3_204 k9c3_205 k9c3_206
private def k9c4_69 : KLTree := .n k9c3_207 k9c3_208 k9c3_209
private def k9c4_70 : KLTree := .n k9c3_210 k9c3_211 k9c3_212
private def k9c4_71 : KLTree := .n k9c3_213 k9c3_214 k9c3_215
private def k9c4_72 : KLTree := .n k9c3_216 k9c3_217 k9c3_218
private def k9c4_73 : KLTree := .n k9c3_219 k9c3_220 k9c3_221
private def k9c4_74 : KLTree := .n k9c3_222 k9c3_223 k9c3_224
private def k9c4_75 : KLTree := .n k9c3_225 k9c3_226 k9c3_227
private def k9c4_76 : KLTree := .n k9c3_228 k9c3_229 k9c3_230
private def k9c4_77 : KLTree := .n k9c3_231 k9c3_232 k9c3_233
private def k9c4_78 : KLTree := .n k9c3_234 k9c3_235 k9c3_236
private def k9c4_79 : KLTree := .n k9c3_237 k9c3_238 k9c3_239
private def k9c4_80 : KLTree := .n k9c3_240 k9c3_241 k9c3_242
private def k9c5_0 : KLTree := .n k9c4_0 k9c4_1 k9c4_2
private def k9c5_1 : KLTree := .n k9c4_3 k9c4_4 k9c4_5
private def k9c5_2 : KLTree := .n k9c4_6 k9c4_7 k9c4_8
private def k9c5_3 : KLTree := .n k9c4_9 k9c4_10 k9c4_11
private def k9c5_4 : KLTree := .n k9c4_12 k9c4_13 k9c4_14
private def k9c5_5 : KLTree := .n k9c4_15 k9c4_16 k9c4_17
private def k9c5_6 : KLTree := .n k9c4_18 k9c4_19 k9c4_20
private def k9c5_7 : KLTree := .n k9c4_21 k9c4_22 k9c4_23
private def k9c5_8 : KLTree := .n k9c4_24 k9c4_25 k9c4_26
private def k9c5_9 : KLTree := .n k9c4_27 k9c4_28 k9c4_29
private def k9c5_10 : KLTree := .n k9c4_30 k9c4_31 k9c4_32
private def k9c5_11 : KLTree := .n k9c4_33 k9c4_34 k9c4_35
private def k9c5_12 : KLTree := .n k9c4_36 k9c4_37 k9c4_38
private def k9c5_13 : KLTree := .n k9c4_39 k9c4_40 k9c4_41
private def k9c5_14 : KLTree := .n k9c4_42 k9c4_43 k9c4_44
private def k9c5_15 : KLTree := .n k9c4_45 k9c4_46 k9c4_47
private def k9c5_16 : KLTree := .n k9c4_48 k9c4_49 k9c4_50
private def k9c5_17 : KLTree := .n k9c4_51 k9c4_52 k9c4_53
private def k9c5_18 : KLTree := .n k9c4_54 k9c4_55 k9c4_56
private def k9c5_19 : KLTree := .n k9c4_57 k9c4_58 k9c4_59
private def k9c5_20 : KLTree := .n k9c4_60 k9c4_61 k9c4_62
private def k9c5_21 : KLTree := .n k9c4_63 k9c4_64 k9c4_65
private def k9c5_22 : KLTree := .n k9c4_66 k9c4_67 k9c4_68
private def k9c5_23 : KLTree := .n k9c4_69 k9c4_70 k9c4_71
private def k9c5_24 : KLTree := .n k9c4_72 k9c4_73 k9c4_74
private def k9c5_25 : KLTree := .n k9c4_75 k9c4_76 k9c4_77
private def k9c5_26 : KLTree := .n k9c4_78 k9c4_79 k9c4_80
private def k9c6_0 : KLTree := .n k9c5_0 k9c5_1 k9c5_2
private def k9c6_1 : KLTree := .n k9c5_3 k9c5_4 k9c5_5
private def k9c6_2 : KLTree := .n k9c5_6 k9c5_7 k9c5_8
private def k9c6_3 : KLTree := .n k9c5_9 k9c5_10 k9c5_11
private def k9c6_4 : KLTree := .n k9c5_12 k9c5_13 k9c5_14
private def k9c6_5 : KLTree := .n k9c5_15 k9c5_16 k9c5_17
private def k9c6_6 : KLTree := .n k9c5_18 k9c5_19 k9c5_20
private def k9c6_7 : KLTree := .n k9c5_21 k9c5_22 k9c5_23
private def k9c6_8 : KLTree := .n k9c5_24 k9c5_25 k9c5_26
private def k9c7_0 : KLTree := .n k9c6_0 k9c6_1 k9c6_2
private def k9c7_1 : KLTree := .n k9c6_3 k9c6_4 k9c6_5
private def k9c7_2 : KLTree := .n k9c6_6 k9c6_7 k9c6_8
private def k9c8_0 : KLTree := .n k9c7_0 k9c7_1 k9c7_2
private def k9w3_0 : KLTree := .n (.n (.n (.l 56908) (.l 25565) (.l 41361)) (.n (.l 36861) (.l 18620) (.l 56035)) (.n (.l 79051) (.l 13360) (.l 80835))) (.n (.n (.l 44576) (.l 17212) (.l 22814)) (.n (.l 48072) (.l 19405) (.l 68440)) (.n (.l 64893) (.l 13868) (.l 34572))) (.n (.n (.l 57645) (.l 28518) (.l 41209)) (.n (.l 41349) (.l 15099) (.l 93996)) (.n (.l 61289) (.l 18821) (.l 52758)))
private def k9w3_1 : KLTree := .n (.n (.n (.l 42765) (.l 28878) (.l 47768)) (.n (.l 41434) (.l 34710) (.l 61145)) (.n (.l 81974) (.l 15941) (.l 126618))) (.n (.n (.l 35685) (.l 17919) (.l 32283)) (.n (.l 40240) (.l 23807) (.l 73405)) (.n (.l 53306) (.l 21412) (.l 59827))) (.n (.n (.l 130563) (.l 17108) (.l 42774)) (.n (.l 33251) (.l 14015) (.l 111951)) (.n (.l 124224) (.l 11231) (.l 159255)))
private def k9w3_2 : KLTree := .n (.n (.n (.l 60065) (.l 63438) (.l 31964)) (.n (.l 41111) (.l 18002) (.l 50311)) (.n (.l 223791) (.l 12727) (.l 104286))) (.n (.n (.l 36200) (.l 20657) (.l 36956)) (.n (.l 43002) (.l 14221) (.l 182456)) (.n (.l 59343) (.l 11681) (.l 63087))) (.n (.n (.l 65348) (.l 27062) (.l 31178)) (.n (.l 52637) (.l 11652) (.l 142796)) (.n (.l 88150) (.l 15461) (.l 215991)))
private def k9w3_3 : KLTree := .n (.n (.n (.l 47613) (.l 44692) (.l 78340)) (.n (.l 39057) (.l 25521) (.l 56026)) (.n (.l 122753) (.l 16564) (.l 74458))) (.n (.n (.l 46794) (.l 19051) (.l 22930)) (.n (.l 51240) (.l 17788) (.l 55461)) (.n (.l 57774) (.l 13646) (.l 45402))) (.n (.n (.l 65131) (.l 37146) (.l 32491)) (.n (.l 67196) (.l 12982) (.l 84379)) (.n (.l 71834) (.l 14801) (.l 82344)))
private def k9w3_4 : KLTree := .n (.n (.n (.l 39716) (.l 34025) (.l 45007)) (.n (.l 36440) (.l 25501) (.l 66503)) (.n (.l 89261) (.l 11719) (.l 142288))) (.n (.n (.l 44270) (.l 25679) (.l 29656)) (.n (.l 46877) (.l 21002) (.l 72564)) (.n (.l 59211) (.l 15972) (.l 85707))) (.n (.n (.l 107234) (.l 18337) (.l 38726)) (.n (.l 37144) (.l 11624) (.l 161887)) (.n (.l 65541) (.l 11549) (.l 106951)))
private def k9w3_5 : KLTree := .n (.n (.n (.l 77944) (.l 84060) (.l 33193)) (.n (.l 49391) (.l 20992) (.l 74226)) (.n (.l 103594) (.l 13644) (.l 80175))) (.n (.n (.l 36978) (.l 19380) (.l 32938)) (.n (.l 38900) (.l 12483) (.l 92115)) (.n (.l 55487) (.l 24377) (.l 50332))) (.n (.n (.l 60736) (.l 19151) (.l 34693)) (.n (.l 45456) (.l 11504) (.l 96878)) (.n (.l 136248) (.l 11910) (.l 114363)))
private def k9w3_6 : KLTree := .n (.n (.n (.l 83472) (.l 27982) (.l 41863)) (.n (.l 39057) (.l 31868) (.l 58670)) (.n (.l 119520) (.l 11988) (.l 81985))) (.n (.n (.l 39043) (.l 18003) (.l 21962)) (.n (.l 66251) (.l 21643) (.l 58850)) (.n (.l 66918) (.l 10974) (.l 40560))) (.n (.n (.l 80774) (.l 35405) (.l 37472)) (.n (.l 42098) (.l 15681) (.l 88671)) (.n (.l 52987) (.l 14163) (.l 114529)))
private def k9w3_7 : KLTree := .n (.n (.n (.l 54520) (.l 25681) (.l 31117)) (.n (.l 37247) (.l 37928) (.l 51195)) (.n (.l 84993) (.l 12449) (.l 226516))) (.n (.n (.l 43453) (.l 17241) (.l 26142)) (.n (.l 52364) (.l 16294) (.l 92481)) (.n (.l 71227) (.l 16333) (.l 44892))) (.n (.n (.l 79151) (.l 20178) (.l 40609)) (.n (.l 34875) (.l 12728) (.l 150820)) (.n (.l 93861) (.l 12158) (.l 115081)))
private def k9w3_8 : KLTree := .n (.n (.n (.l 84392) (.l 34492) (.l 33450)) (.n (.l 42714) (.l 18673) (.l 57051)) (.n (.l 195772) (.l 11067) (.l 133114))) (.n (.n (.l 40491) (.l 21448) (.l 38169)) (.n (.l 38004) (.l 18464) (.l 99382)) (.n (.l 91160) (.l 17362) (.l 49287))) (.n (.n (.l 55743) (.l 24088) (.l 27152)) (.n (.l 44043) (.l 12842) (.l 194887)) (.n (.l 101636) (.l 14734) (.l 133554)))
private def k9w3_9 : KLTree := .n (.n (.n (.l 69920) (.l 30185) (.l 44886)) (.n (.l 39484) (.l 17350) (.l 52719)) (.n (.l 80857) (.l 14668) (.l 85776))) (.n (.n (.l 52932) (.l 18317) (.l 22920)) (.n (.l 50294) (.l 18398) (.l 57006)) (.n (.l 63924) (.l 12424) (.l 33887))) (.n (.n (.l 54454) (.l 25680) (.l 43091)) (.n (.l 39969) (.l 13247) (.l 97731)) (.n (.l 56509) (.l 15717) (.l 58406)))
private def k9w3_10 : KLTree := .n (.n (.n (.l 44088) (.l 30242) (.l 58459)) (.n (.l 42056) (.l 24692) (.l 57113)) (.n (.l 86732) (.l 23701) (.l 125410))) (.n (.n (.l 35139) (.l 23160) (.l 25314)) (.n (.l 36261) (.l 18757) (.l 78384)) (.n (.l 49079) (.l 18566) (.l 47667))) (.n (.n (.l 99492) (.l 17845) (.l 60722)) (.n (.l 31580) (.l 18320) (.l 115737)) (.n (.l 83665) (.l 12925) (.l 232406)))
private def k9w3_11 : KLTree := .n (.n (.n (.l 52280) (.l 36330) (.l 30242)) (.n (.l 40753) (.l 17930) (.l 73029)) (.n (.l 159240) (.l 15024) (.l 122184))) (.n (.n (.l 36171) (.l 20847) (.l 32537)) (.n (.l 38090) (.l 14739) (.l 104922)) (.n (.l 62447) (.l 11380) (.l 62732))) (.n (.n (.l 65646) (.l 27375) (.l 30709)) (.n (.l 47911) (.l 11089) (.l 108306)) (.n (.l 78568) (.l 11997) (.l 165095)))
private def k9w3_12 : KLTree := .n (.n (.n (.l 66263) (.l 37058) (.l 52996)) (.n (.l 43530) (.l 25161) (.l 54611)) (.n (.l 137998) (.l 12931) (.l 84133))) (.n (.n (.l 42522) (.l 22721) (.l 21439)) (.n (.l 71064) (.l 22296) (.l 57826)) (.n (.l 54678) (.l 14669) (.l 40890))) (.n (.n (.l 78915) (.l 36894) (.l 35630)) (.n (.l 48700) (.l 13180) (.l 116337)) (.n (.l 56303) (.l 15592) (.l 72964)))
private def k9w3_13 : KLTree := .n (.n (.n (.l 40208) (.l 27995) (.l 39693)) (.n (.l 51308) (.l 29966) (.l 61190)) (.n (.l 96804) (.l 14613) (.l 144134))) (.n (.n (.l 36947) (.l 27094) (.l 26967)) (.n (.l 50388) (.l 20950) (.l 78244)) (.n (.l 59662) (.l 16518) (.l 66660))) (.n (.n (.l 76295) (.l 23975) (.l 33571)) (.n (.l 31080) (.l 12251) (.l 116330)) (.n (.l 68693) (.l 10197) (.l 112432)))
private def k9w3_14 : KLTree := .n (.n (.n (.l 55081) (.l 51217) (.l 28666)) (.n (.l 53970) (.l 21119) (.l 69457)) (.n (.l 138194) (.l 12591) (.l 84181))) (.n (.n (.l 40180) (.l 19581) (.l 28053)) (.n (.l 42317) (.l 12419) (.l 83619)) (.n (.l 68118) (.l 17335) (.l 61730))) (.n (.n (.l 53101) (.l 21530) (.l 41104)) (.n (.l 42280) (.l 12176) (.l 82263)) (.n (.l 114743) (.l 14748) (.l 81507)))
private def k9w3_15 : KLTree := .n (.n (.n (.l 57831) (.l 38943) (.l 46020)) (.n (.l 35478) (.l 26583) (.l 60225)) (.n (.l 115373) (.l 12743) (.l 81121))) (.n (.n (.l 40270) (.l 18664) (.l 27907)) (.n (.l 63053) (.l 35728) (.l 56238)) (.n (.l 64845) (.l 12492) (.l 38838))) (.n (.n (.l 72185) (.l 33483) (.l 33801)) (.n (.l 45877) (.l 15548) (.l 73684)) (.n (.l 64626) (.l 12743) (.l 70876)))
private def k9w3_16 : KLTree := .n (.n (.n (.l 43043) (.l 32868) (.l 32097)) (.n (.l 40272) (.l 29893) (.l 48546)) (.n (.l 105803) (.l 13433) (.l 164616))) (.n (.n (.l 51003) (.l 22819) (.l 26172)) (.n (.l 47734) (.l 21416) (.l 82114)) (.n (.l 52227) (.l 20763) (.l 48054))) (.n (.n (.l 78853) (.l 17630) (.l 36008)) (.n (.l 38629) (.l 13412) (.l 209676)) (.n (.l 94452) (.l 10730) (.l 160395)))
private def k9w3_17 : KLTree := .n (.n (.n (.l 91246) (.l 37978) (.l 33177)) (.n (.l 36378) (.l 16527) (.l 55941)) (.n (.l 113019) (.l 11427) (.l 149906))) (.n (.n (.l 43448) (.l 21478) (.l 25185)) (.n (.l 35119) (.l 15603) (.l 101894)) (.n (.l 79401) (.l 15136) (.l 48755))) (.n (.n (.l 70417) (.l 25974) (.l 27968)) (.n (.l 37528) (.l 13996) (.l 115679)) (.n (.l 80296) (.l 11870) (.l 232855)))
private def k9w3_18 : KLTree := .n (.n (.n (.l 64986) (.l 27819) (.l 43040)) (.n (.l 37063) (.l 17537) (.l 63556)) (.n (.l 78785) (.l 15468) (.l 80621))) (.n (.n (.l 54872) (.l 16342) (.l 23456)) (.n (.l 49486) (.l 17901) (.l 64071)) (.n (.l 62685) (.l 13336) (.l 33575))) (.n (.n (.l 55820) (.l 30619) (.l 37330)) (.n (.l 39578) (.l 11113) (.l 86211)) (.n (.l 56775) (.l 18424) (.l 60744)))
private def k9w3_19 : KLTree := .n (.n (.n (.l 44939) (.l 28207) (.l 62029)) (.n (.l 42777) (.l 34371) (.l 67589)) (.n (.l 70500) (.l 15629) (.l 155276))) (.n (.n (.l 36084) (.l 23690) (.l 22071)) (.n (.l 36519) (.l 19254) (.l 62128)) (.n (.l 49203) (.l 22026) (.l 51964))) (.n (.n (.l 109612) (.l 18449) (.l 39493)) (.n (.l 35854) (.l 14704) (.l 135889)) (.n (.l 85340) (.l 10606) (.l 191277)))
private def k9w3_20 : KLTree := .n (.n (.n (.l 65976) (.l 49622) (.l 43432)) (.n (.l 43691) (.l 22840) (.l 69257)) (.n (.l 259328) (.l 11876) (.l 112976))) (.n (.n (.l 36901) (.l 20971) (.l 29202)) (.n (.l 41517) (.l 13792) (.l 117403)) (.n (.l 60364) (.l 12972) (.l 53748))) (.n (.n (.l 64957) (.l 40223) (.l 36471)) (.n (.l 39661) (.l 11661) (.l 99984)) (.n (.l 94543) (.l 16995) (.l 161166)))
private def k9w3_21 : KLTree := .n (.n (.n (.l 60087) (.l 39133) (.l 77340)) (.n (.l 42309) (.l 21049) (.l 69892)) (.n (.l 122036) (.l 11739) (.l 92338))) (.n (.n (.l 37379) (.l 19128) (.l 22180)) (.n (.l 74210) (.l 22855) (.l 56396)) (.n (.l 59988) (.l 12537) (.l 47992))) (.n (.n (.l 77886) (.l 44124) (.l 26574)) (.n (.l 57228) (.l 12584) (.l 90893)) (.n (.l 52653) (.l 13575) (.l 78221)))
private def k9w3_22 : KLTree := .n (.n (.n (.l 38732) (.l 27493) (.l 35056)) (.n (.l 41237) (.l 25598) (.l 56517)) (.n (.l 87192) (.l 13775) (.l 114381))) (.n (.n (.l 47751) (.l 29494) (.l 25329)) (.n (.l 75389) (.l 22602) (.l 83268)) (.n (.l 75005) (.l 16234) (.l 66676))) (.n (.n (.l 103765) (.l 18251) (.l 42287)) (.n (.l 33527) (.l 11317) (.l 157922)) (.n (.l 59281) (.l 10162) (.l 116833)))
private def k9w3_23 : KLTree := .n (.n (.n (.l 56800) (.l 51584) (.l 32796)) (.n (.l 43558) (.l 21216) (.l 83700)) (.n (.l 118662) (.l 14040) (.l 82259))) (.n (.n (.l 35716) (.l 17657) (.l 28904)) (.n (.l 47065) (.l 12962) (.l 109945)) (.n (.l 72314) (.l 16265) (.l 52244))) (.n (.n (.l 57676) (.l 22204) (.l 31667)) (.n (.l 36967) (.l 12953) (.l 80614)) (.n (.l 147099) (.l 13634) (.l 104035)))
private def k9w3_24 : KLTree := .n (.n (.n (.l 71231) (.l 37351) (.l 40668)) (.n (.l 34703) (.l 23337) (.l 59030)) (.n (.l 86499) (.l 12705) (.l 71956))) (.n (.n (.l 38326) (.l 16862) (.l 24303)) (.n (.l 64974) (.l 23515) (.l 74330)) (.n (.l 76016) (.l 11311) (.l 37813))) (.n (.n (.l 98476) (.l 25969) (.l 38701)) (.n (.l 42977) (.l 12618) (.l 78298)) (.n (.l 57249) (.l 12757) (.l 72668)))
private def k9w3_25 : KLTree := .n (.n (.n (.l 50143) (.l 22791) (.l 32101)) (.n (.l 37207) (.l 35481) (.l 58665)) (.n (.l 94084) (.l 12584) (.l 284582))) (.n (.n (.l 40227) (.l 19502) (.l 27877)) (.n (.l 43049) (.l 19412) (.l 104637)) (.n (.l 55743) (.l 23994) (.l 47245))) (.n (.n (.l 69893) (.l 17000) (.l 32286)) (.n (.l 33428) (.l 11226) (.l 163201)) (.n (.l 88825) (.l 10794) (.l 211519)))
private def k9w3_26 : KLTree := .n (.n (.n (.l 66963) (.l 38418) (.l 33003)) (.n (.l 45298) (.l 18630) (.l 52033)) (.n (.l 124763) (.l 11176) (.l 135693))) (.n (.n (.l 40173) (.l 24580) (.l 29375)) (.n (.l 34080) (.l 16185) (.l 89424)) (.n (.l 122466) (.l 12536) (.l 46565))) (.n (.n (.l 72135) (.l 28737) (.l 31829)) (.n (.l 36340) (.l 12950) (.l 114433)) (.n (.l 109378) (.l 11707) (.l 294060)))
private def k9w3_27 : KLTree := .n (.n (.n (.l 54666) (.l 25807) (.l 41477)) (.n (.l 37375) (.l 17836) (.l 56366)) (.n (.l 79796) (.l 13222) (.l 78349))) (.n (.n (.l 48589) (.l 16347) (.l 23325)) (.n (.l 43188) (.l 19963) (.l 72551)) (.n (.l 63551) (.l 14948) (.l 34572))) (.n (.n (.l 55231) (.l 29589) (.l 44974)) (.n (.l 43909) (.l 15250) (.l 92717)) (.n (.l 59855) (.l 18821) (.l 53590)))
private def k9w3_28 : KLTree := .n (.n (.n (.l 46337) (.l 29379) (.l 42584)) (.n (.l 41010) (.l 29586) (.l 59125)) (.n (.l 79406) (.l 18261) (.l 123799))) (.n (.n (.l 36241) (.l 18263) (.l 27999)) (.n (.l 35174) (.l 22509) (.l 71656)) (.n (.l 50640) (.l 27500) (.l 66859))) (.n (.n (.l 125591) (.l 17540) (.l 51748)) (.n (.l 33036) (.l 14015) (.l 103056)) (.n (.l 99381) (.l 12616) (.l 172973)))
private def k9w3_29 : KLTree := .n (.n (.n (.l 61784) (.l 51686) (.l 35586)) (.n (.l 39637) (.l 18829) (.l 50000)) (.n (.l 178970) (.l 10964) (.l 90893))) (.n (.n (.l 42189) (.l 19602) (.l 37740)) (.n (.l 46329) (.l 14962) (.l 145562)) (.n (.l 53397) (.l 10899) (.l 60794))) (.n (.n (.l 62279) (.l 31265) (.l 29902)) (.n (.l 50272) (.l 11204) (.l 123301)) (.n (.l 94519) (.l 15785) (.l 225336)))
private def k9w3_30 : KLTree := .n (.n (.n (.l 50478) (.l 62786) (.l 66183)) (.n (.l 36445) (.l 23835) (.l 56026)) (.n (.l 122464) (.l 14372) (.l 100896))) (.n (.n (.l 47259) (.l 19051) (.l 23075)) (.n (.l 50597) (.l 17554) (.l 55780)) (.n (.l 59596) (.l 13462) (.l 45402))) (.n (.n (.l 64966) (.l 32235) (.l 32619)) (.n (.l 60578) (.l 12982) (.l 89683)) (.n (.l 66752) (.l 17628) (.l 79178)))
private def k9w3_31 : KLTree := .n (.n (.n (.l 42139) (.l 35515) (.l 51442)) (.n (.l 39833) (.l 26684) (.l 55770)) (.n (.l 90805) (.l 11896) (.l 125137))) (.n (.n (.l 39487) (.l 25679) (.l 32381)) (.n (.l 52709) (.l 21426) (.l 80895)) (.n (.l 63221) (.l 17156) (.l 105036))) (.n (.n (.l 91442) (.l 17619) (.l 37414)) (.n (.l 43166) (.l 11924) (.l 167079)) (.n (.l 65790) (.l 11573) (.l 127905)))
private def k9w3_32 : KLTree := .n (.n (.n (.l 69843) (.l 67198) (.l 33158)) (.n (.l 56539) (.l 21754) (.l 101954)) (.n (.l 106563) (.l 12102) (.l 82449))) (.n (.n (.l 39076) (.l 19564) (.l 35288)) (.n (.l 37798) (.l 12295) (.l 92954)) (.n (.l 56545) (.l 19516) (.l 43092))) (.n (.n (.l 57809) (.l 19558) (.l 31649)) (.n (.l 45671) (.l 13651) (.l 77132)) (.n (.l 173960) (.l 11910) (.l 93126)))
private def k9w3_33 : KLTree := .n (.n (.n (.l 69633) (.l 31818) (.l 41863)) (.n (.l 34367) (.l 28645) (.l 59683)) (.n (.l 141292) (.l 12424) (.l 81731))) (.n (.n (.l 36161) (.l 19327) (.l 25634)) (.n (.l 85013) (.l 23671) (.l 61607)) (.n (.l 66363) (.l 11490) (.l 39423))) (.n (.n (.l 72472) (.l 34611) (.l 31876)) (.n (.l 38958) (.l 15415) (.l 88671)) (.n (.l 54318) (.l 13508) (.l 89967)))
private def k9w3_34 : KLTree := .n (.n (.n (.l 57166) (.l 24828) (.l 31554)) (.n (.l 37731) (.l 57075) (.l 51221)) (.n (.l 76979) (.l 11993) (.l 179141))) (.n (.n (.l 43453) (.l 16931) (.l 23319)) (.n (.l 53768) (.l 15949) (.l 87933)) (.n (.l 77318) (.l 16618) (.l 45969))) (.n (.n (.l 67725) (.l 21574) (.l 41264)) (.n (.l 39143) (.l 12265) (.l 172748)) (.n (.l 74499) (.l 11698) (.l 117973)))
private def k9w3_35 : KLTree := .n (.n (.n (.l 91284) (.l 33327) (.l 30582)) (.n (.l 47189) (.l 18980) (.l 66602)) (.n (.l 159552) (.l 11220) (.l 128656))) (.n (.n (.l 39838) (.l 21286) (.l 32794)) (.n (.l 38004) (.l 16392) (.l 95367)) (.n (.l 77782) (.l 18765) (.l 49287))) (.n (.n (.l 58289) (.l 27315) (.l 29024)) (.n (.l 45669) (.l 11760) (.l 155247)) (.n (.l 87494) (.l 13045) (.l 141538)))
private def k9w3_36 : KLTree := .n (.n (.n (.l 58053) (.l 25467) (.l 49461)) (.n (.l 34051) (.l 17454) (.l 52876)) (.n (.l 93290) (.l 13629) (.l 86015))) (.n (.n (.l 63510) (.l 17185) (.l 24092)) (.n (.l 59624) (.l 18365) (.l 60569)) (.n (.l 60672) (.l 12043) (.l 35863))) (.n (.n (.l 53733) (.l 26650) (.l 43135)) (.n (.l 37339) (.l 15558) (.l 110609)) (.n (.l 58138) (.l 14662) (.l 55936)))
private def k9w3_37 : KLTree := .n (.n (.n (.l 46372) (.l 32613) (.l 48868)) (.n (.l 45843) (.l 25488) (.l 63424)) (.n (.l 86732) (.l 17133) (.l 112270))) (.n (.n (.l 36035) (.l 19366) (.l 24542)) (.n (.l 33849) (.l 18064) (.l 75246)) (.n (.l 56714) (.l 20998) (.l 47396))) (.n (.n (.l 107561) (.l 17690) (.l 53962)) (.n (.l 31876) (.l 15966) (.l 119593)) (.n (.l 96616) (.l 12612) (.l 254007)))
private def k9w3_38 : KLTree := .n (.n (.n (.l 56961) (.l 36881) (.l 33393)) (.n (.l 42844) (.l 18865) (.l 59423)) (.n (.l 145707) (.l 14629) (.l 120855))) (.n (.n (.l 34790) (.l 20847) (.l 41841)) (.n (.l 38551) (.l 16004) (.l 109974)) (.n (.l 58987) (.l 10642) (.l 54913))) (.n (.n (.l 72710) (.l 29128) (.l 31322)) (.n (.l 48908) (.l 11690) (.l 122630)) (.n (.l 79405) (.l 12784) (.l 201957)))
private def k9w3_39 : KLTree := .n (.n (.n (.l 63356) (.l 40371) (.l 57744)) (.n (.l 44247) (.l 25187) (.l 66695)) (.n (.l 193762) (.l 12360) (.l 76498))) (.n (.n (.l 41086) (.l 28249) (.l 21736)) (.n (.l 58832) (.l 18510) (.l 57465)) (.n (.l 56667) (.l 14542) (.l 40824))) (.n (.n (.l 73718) (.l 39260) (.l 31325)) (.n (.l 49840) (.l 12079) (.l 108415)) (.n (.l 54596) (.l 11431) (.l 66869)))
private def k9w3_40 : KLTree := .n (.n (.n (.l 38736) (.l 26355) (.l 40086)) (.n (.l 44554) (.l 23614) (.l 54763)) (.n (.l 93464) (.l 14613) (.l 162763))) (.n (.n (.l 37391) (.l 32297) (.l 25255)) (.n (.l 49059) (.l 18381) (.l 82725)) (.n (.l 58975) (.l 15513) (.l 62113))) (.n (.n (.l 76360) (.l 19802) (.l 34186)) (.n (.l 32938) (.l 11494) (.l 118523)) (.n (.l 76754) (.l 10705) (.l 112432)))
private def k9w3_41 : KLTree := .n (.n (.n (.l 54362) (.l 72529) (.l 31096)) (.n (.l 73307) (.l 21119) (.l 63774)) (.n (.l 112416) (.l 12588) (.l 100537))) (.n (.n (.l 40283) (.l 18661) (.l 31330)) (.n (.l 41748) (.l 12802) (.l 85288)) (.n (.l 71637) (.l 15126) (.l 62361))) (.n (.n (.l 53472) (.l 21182) (.l 42285)) (.n (.l 37761) (.l 11914) (.l 85901)) (.n (.l 99607) (.l 14445) (.l 76698)))
private def k9w3_42 : KLTree := .n (.n (.n (.l 58620) (.l 38696) (.l 46020)) (.n (.l 33914) (.l 26124) (.l 62014)) (.n (.l 109022) (.l 12001) (.l 82377))) (.n (.n (.l 40270) (.l 19269) (.l 29068)) (.n (.l 57479) (.l 27298) (.l 56334)) (.n (.l 67786) (.l 12247) (.l 42729))) (.n (.n (.l 78500) (.l 32245) (.l 38546)) (.n (.l 54590) (.l 17090) (.l 76254)) (.n (.l 55258) (.l 12884) (.l 77996)))
private def k9w3_43 : KLTree := .n (.n (.n (.l 56291) (.l 24969) (.l 31859)) (.n (.l 39428) (.l 32198) (.l 49823)) (.n (.l 109715) (.l 13139) (.l 148129))) (.n (.n (.l 56722) (.l 19849) (.l 24405)) (.n (.l 46909) (.l 21416) (.l 91794)) (.n (.l 62839) (.l 22110) (.l 50052))) (.n (.n (.l 82500) (.l 18184) (.l 34015)) (.n (.l 40096) (.l 11904) (.l 226418)) (.n (.l 78982) (.l 10000) (.l 129527)))
private def k9w3_44 : KLTree := .n (.n (.n (.l 72396) (.l 44755) (.l 34567)) (.n (.l 36924) (.l 17145) (.l 61935)) (.n (.l 112229) (.l 11427) (.l 162621))) (.n (.n (.l 52114) (.l 20956) (.l 26781)) (.n (.l 34623) (.l 13882) (.l 96156)) (.n (.l 79401) (.l 15404) (.l 48204))) (.n (.n (.l 55519) (.l 27276) (.l 27948)) (.n (.l 33547) (.l 13996) (.l 126763)) (.n (.l 78632) (.l 12092) (.l 292192)))
private def k9w3_45 : KLTree := .n (.n (.n (.l 66295) (.l 25479) (.l 67321)) (.n (.l 46563) (.l 17537) (.l 54165)) (.n (.l 80663) (.l 13795) (.l 82840))) (.n (.n (.l 54718) (.l 15880) (.l 25187)) (.n (.l 53133) (.l 21323) (.l 75167)) (.n (.l 64509) (.l 13387) (.l 36103))) (.n (.n (.l 54825) (.l 30592) (.l 37330)) (.n (.l 43580) (.l 12044) (.l 88376)) (.n (.l 54563) (.l 18484) (.l 67409)))
private def k9w3_46 : KLTree := .n (.n (.n (.l 45684) (.l 28207) (.l 54279)) (.n (.l 39558) (.l 33584) (.l 73023)) (.n (.l 73358) (.l 14049) (.l 121808))) (.n (.n (.l 37010) (.l 20700) (.l 27926)) (.n (.l 35332) (.l 23028) (.l 62289)) (.n (.l 49203) (.l 20997) (.l 65292))) (.n (.n (.l 101729) (.l 18491) (.l 42746)) (.n (.l 35928) (.l 12968) (.l 130249)) (.n (.l 84629) (.l 10762) (.l 162731)))
private def k9w3_47 : KLTree := .n (.n (.n (.l 55013) (.l 40397) (.l 39418)) (.n (.l 39264) (.l 23321) (.l 69257)) (.n (.l 207363) (.l 12042) (.l 105040))) (.n (.n (.l 34436) (.l 20536) (.l 30423)) (.n (.l 41609) (.l 14951) (.l 124447)) (.n (.l 58226) (.l 11328) (.l 62651))) (.n (.n (.l 67305) (.l 32162) (.l 32838)) (.n (.l 37234) (.l 13604) (.l 95845)) (.n (.l 92141) (.l 16227) (.l 153655)))
private def k9w3_48 : KLTree := .n (.n (.n (.l 56464) (.l 36987) (.l 89906)) (.n (.l 37559) (.l 20399) (.l 64377)) (.n (.l 114472) (.l 12840) (.l 106338))) (.n (.n (.l 38402) (.l 20429) (.l 22450)) (.n (.l 70255) (.l 22577) (.l 58358)) (.n (.l 60557) (.l 12180) (.l 52888))) (.n (.n (.l 77804) (.l 55323) (.l 27586)) (.n (.l 48473) (.l 11649) (.l 84699)) (.n (.l 59743) (.l 12556) (.l 64203)))
private def k9w3_49 : KLTree := .n (.n (.n (.l 38152) (.l 24893) (.l 32098)) (.n (.l 40113) (.l 21890) (.l 67060)) (.n (.l 85448) (.l 15227) (.l 111204))) (.n (.n (.l 44405) (.l 25153) (.l 25329)) (.n (.l 60408) (.l 18667) (.l 98507)) (.n (.l 70286) (.l 19262) (.l 61995))) (.n (.n (.l 114951) (.l 18779) (.l 51017)) (.n (.l 38480) (.l 11608) (.l 172142)) (.n (.l 60780) (.l 10258) (.l 106675)))
private def k9w3_50 : KLTree := .n (.n (.n (.l 68977) (.l 47193) (.l 31696)) (.n (.l 46031) (.l 23297) (.l 96656)) (.n (.l 121674) (.l 14272) (.l 85411))) (.n (.n (.l 42331) (.l 18302) (.l 28674)) (.n (.l 46660) (.l 12484) (.l 107147)) (.n (.l 72717) (.l 15834) (.l 49244))) (.n (.n (.l 58232) (.l 24820) (.l 43430)) (.n (.l 38463) (.l 12986) (.l 77754)) (.n (.l 113966) (.l 12168) (.l 129619)))
private def k9w3_51 : KLTree := .n (.n (.n (.l 57877) (.l 35290) (.l 40668)) (.n (.l 34911) (.l 25386) (.l 57891)) (.n (.l 98321) (.l 12709) (.l 70633))) (.n (.n (.l 40880) (.l 20305) (.l 23115)) (.n (.l 86852) (.l 23406) (.l 65859)) (.n (.l 75376) (.l 11150) (.l 36688))) (.n (.n (.l 88543) (.l 25429) (.l 29875)) (.n (.l 48315) (.l 12618) (.l 82321)) (.n (.l 59328) (.l 14056) (.l 67577)))
private def k9w3_52 : KLTree := .n (.n (.n (.l 48740) (.l 23718) (.l 31309)) (.n (.l 38551) (.l 32923) (.l 52818)) (.n (.l 86538) (.l 12655) (.l 213400))) (.n (.n (.l 45576) (.l 18808) (.l 27244)) (.n (.l 41213) (.l 18236) (.l 124526)) (.n (.l 59825) (.l 22711) (.l 46565))) (.n (.n (.l 92613) (.l 19300) (.l 33219)) (.n (.l 36873) (.l 14323) (.l 225340)) (.n (.l 85028) (.l 12401) (.l 169994)))
private def k9w3_53 : KLTree := .n (.n (.n (.l 73212) (.l 39395) (.l 30754)) (.n (.l 45298) (.l 18810) (.l 53761)) (.n (.l 155573) (.l 11243) (.l 123450))) (.n (.n (.l 36210) (.l 24373) (.l 31659)) (.n (.l 35671) (.l 15730) (.l 87522)) (.n (.l 90355) (.l 13288) (.l 45066))) (.n (.n (.l 66945) (.l 27505) (.l 30740)) (.n (.l 38950) (.l 11665) (.l 126599)) (.n (.l 106930) (.l 12554) (.l 158613)))
private def k9w3_54 : KLTree := .n (.n (.n (.l 64827) (.l 26372) (.l 41521)) (.n (.l 37375) (.l 17944) (.l 54367)) (.n (.l 81539) (.l 14027) (.l 78349))) (.n (.n (.l 47767) (.l 17615) (.l 24464)) (.n (.l 51167) (.l 19840) (.l 72665)) (.n (.l 64893) (.l 13475) (.l 34572))) (.n (.n (.l 55564) (.l 28353) (.l 41513)) (.n (.l 41890) (.l 17927) (.l 89995)) (.n (.l 74151) (.l 18821) (.l 52067)))
private def k9w3_55 : KLTree := .n (.n (.n (.l 43589) (.l 28975) (.l 42584)) (.n (.l 43490) (.l 26752) (.l 56180)) (.n (.l 76780) (.l 17716) (.l 120528))) (.n (.n (.l 38019) (.l 18848) (.l 26756)) (.n (.l 34239) (.l 21401) (.l 71779)) (.n (.l 54549) (.l 21912) (.l 71562))) (.n (.n (.l 176161) (.l 17580) (.l 42830)) (.n (.l 31688) (.l 14537) (.l 125225)) (.n (.l 108274) (.l 11231) (.l 152644)))
private def k9w3_56 : KLTree := .n (.n (.n (.l 61407) (.l 51132) (.l 33843)) (.n (.l 37221) (.l 17877) (.l 51371)) (.n (.l 158109) (.l 11998) (.l 98572))) (.n (.n (.l 37242) (.l 21129) (.l 33958)) (.n (.l 41789) (.l 14293) (.l 136403)) (.n (.l 52441) (.l 11515) (.l 81581))) (.n (.n (.l 65348) (.l 28605) (.l 33973)) (.n (.l 57438) (.l 11305) (.l 120879)) (.n (.l 87641) (.l 15338) (.l 294851)))
private def k9w3_57 : KLTree := .n (.n (.n (.l 49414) (.l 49411) (.l 58625)) (.n (.l 39064) (.l 23784) (.l 60553)) (.n (.l 111336) (.l 15114) (.l 87230))) (.n (.n (.l 55509) (.l 19665) (.l 23670)) (.n (.l 51477) (.l 17788) (.l 54788)) (.n (.l 60999) (.l 13806) (.l 50651))) (.n (.n (.l 59469) (.l 34150) (.l 36245)) (.n (.l 58266) (.l 12126) (.l 92551)) (.n (.l 66752) (.l 14973) (.l 80365)))
private def k9w3_58 : KLTree := .n (.n (.n (.l 38535) (.l 27664) (.l 44315)) (.n (.l 37604) (.l 25746) (.l 64520)) (.n (.l 89729) (.l 11878) (.l 142072))) (.n (.n (.l 38062) (.l 22688) (.l 25968)) (.n (.l 53686) (.l 22031) (.l 85698)) (.n (.l 62306) (.l 15754) (.l 77911))) (.n (.n (.l 82710) (.l 18176) (.l 43884)) (.n (.l 36312) (.l 12478) (.l 161272)) (.n (.l 66615) (.l 10846) (.l 110125)))
private def k9w3_59 : KLTree := .n (.n (.n (.l 71232) (.l 60312) (.l 38459)) (.n (.l 54861) (.l 20848) (.l 85561)) (.n (.l 102973) (.l 14484) (.l 84201))) (.n (.n (.l 37786) (.l 18896) (.l 35256)) (.n (.l 38154) (.l 12843) (.l 109825)) (.n (.l 58349) (.l 19447) (.l 48511))) (.n (.n (.l 58755) (.l 19425) (.l 32321)) (.n (.l 45712) (.l 12025) (.l 79909)) (.n (.l 144004) (.l 11910) (.l 97956)))
private def k9w3_60 : KLTree := .n (.n (.n (.l 66218) (.l 28350) (.l 42009)) (.n (.l 34840) (.l 32668) (.l 58620)) (.n (.l 120279) (.l 12424) (.l 77113))) (.n (.n (.l 36680) (.l 18381) (.l 27258)) (.n (.l 67791) (.l 21644) (.l 58626)) (.n (.l 65862) (.l 11529) (.l 38068))) (.n (.n (.l 82188) (.l 34589) (.l 32741)) (.n (.l 38333) (.l 14379) (.l 88418)) (.n (.l 54441) (.l 13332) (.l 89967)))
private def k9w3_61 : KLTree := .n (.n (.n (.l 50779) (.l 26514) (.l 32679)) (.n (.l 39535) (.l 37928) (.l 47823)) (.n (.l 78954) (.l 12449) (.l 165765))) (.n (.n (.l 45064) (.l 19171) (.l 22866)) (.n (.l 58095) (.l 15364) (.l 84735)) (.n (.l 57782) (.l 16542) (.l 44177))) (.n (.n (.l 71232) (.l 23224) (.l 40302)) (.n (.l 35043) (.l 14003) (.l 162941)) (.n (.l 84443) (.l 11968) (.l 120639)))
private def k9w3_62 : KLTree := .n (.n (.n (.l 110373) (.l 33529) (.l 32135)) (.n (.l 40897) (.l 19622) (.l 61944)) (.n (.l 157846) (.l 12588) (.l 120000))) (.n (.n (.l 36503) (.l 21628) (.l 32422)) (.n (.l 38761) (.l 17606) (.l 85701)) (.n (.l 103286) (.l 16906) (.l 56944))) (.n (.n (.l 55358) (.l 26212) (.l 28183)) (.n (.l 40465) (.l 13054) (.l 144319)) (.n (.l 103452) (.l 14206) (.l 111274)))
private def k9w3_63 : KLTree := .n (.n (.n (.l 52167) (.l 25828) (.l 59630)) (.n (.l 37238) (.l 17584) (.l 51421)) (.n (.l 78749) (.l 13561) (.l 78349))) (.n (.n (.l 48179) (.l 15840) (.l 22251)) (.n (.l 48397) (.l 16879) (.l 58337)) (.n (.l 65380) (.l 12275) (.l 42387))) (.n (.n (.l 55197) (.l 25408) (.l 43135)) (.n (.l 39532) (.l 13713) (.l 97728)) (.n (.l 60016) (.l 15717) (.l 55936)))
private def k9w3_64 : KLTree := .n (.n (.n (.l 44311) (.l 31325) (.l 48732)) (.n (.l 42263) (.l 24671) (.l 67757)) (.n (.l 101559) (.l 17427) (.l 107115))) (.n (.n (.l 37760) (.l 22018) (.l 23873)) (.n (.l 35749) (.l 18680) (.l 69298)) (.n (.l 53224) (.l 20374) (.l 47994))) (.n (.n (.l 92391) (.l 20098) (.l 54012)) (.n (.l 31152) (.l 16465) (.l 153434)) (.n (.l 88421) (.l 12449) (.l 209263)))
private def k9w3_65 : KLTree := .n (.n (.n (.l 56859) (.l 36587) (.l 34467)) (.n (.l 42258) (.l 22764) (.l 64826)) (.n (.l 148641) (.l 11941) (.l 119952))) (.n (.n (.l 35103) (.l 20255) (.l 36452)) (.n (.l 37377) (.l 14497) (.l 118814)) (.n (.l 70588) (.l 11765) (.l 58443))) (.n (.n (.l 65258) (.l 27606) (.l 34654)) (.n (.l 47530) (.l 11889) (.l 114260)) (.n (.l 87542) (.l 12784) (.l 185418)))
private def k9w3_66 : KLTree := .n (.n (.n (.l 68165) (.l 39513) (.l 55357)) (.n (.l 48236) (.l 25187) (.l 54611)) (.n (.l 152542) (.l 13296) (.l 82919))) (.n (.n (.l 50522) (.l 24253) (.l 21717)) (.n (.l 64250) (.l 18346) (.l 67099)) (.n (.l 58716) (.l 15187) (.l 40858))) (.n (.n (.l 73561) (.l 47645) (.l 31325)) (.n (.l 45449) (.l 12351) (.l 107021)) (.n (.l 58484) (.l 10712) (.l 71038)))
private def k9w3_67 : KLTree := .n (.n (.n (.l 39475) (.l 30443) (.l 34853)) (.n (.l 46842) (.l 22594) (.l 52590)) (.n (.l 107559) (.l 14613) (.l 164295))) (.n (.n (.l 41597) (.l 39652) (.l 24493)) (.n (.l 48290) (.l 17653) (.l 96006)) (.n (.l 60866) (.l 13929) (.l 63592))) (.n (.n (.l 78813) (.l 19337) (.l 33818)) (.n (.l 33331) (.l 11675) (.l 118350)) (.n (.l 69321) (.l 10635) (.l 116327)))
private def k9w3_68 : KLTree := .n (.n (.n (.l 55081) (.l 51269) (.l 28343)) (.n (.l 53064) (.l 20123) (.l 68590)) (.n (.l 117306) (.l 11741) (.l 84557))) (.n (.n (.l 40692) (.l 19253) (.l 28906)) (.n (.l 42809) (.l 13588) (.l 84041)) (.n (.l 59944) (.l 17018) (.l 57356))) (.n (.n (.l 51196) (.l 21262) (.l 37162)) (.n (.l 48905) (.l 12595) (.l 79790)) (.n (.l 105508) (.l 14734) (.l 88347)))
private def k9w3_69 : KLTree := .n (.n (.n (.l 55932) (.l 45761) (.l 45132)) (.n (.l 35549) (.l 23430) (.l 59885)) (.n (.l 124769) (.l 12158) (.l 97728))) (.n (.n (.l 37632) (.l 25003) (.l 27907)) (.n (.l 64975) (.l 29535) (.l 56458)) (.n (.l 66454) (.l 12247) (.l 36674))) (.n (.n (.l 72185) (.l 28305) (.l 34157)) (.n (.l 46405) (.l 20523) (.l 74246)) (.n (.l 54779) (.l 12031) (.l 71815)))
private def k9w3_70 : KLTree := .n (.n (.n (.l 48347) (.l 25792) (.l 31835)) (.n (.l 38852) (.l 34816) (.l 52232)) (.n (.l 105903) (.l 13817) (.l 178613))) (.n (.n (.l 49466) (.l 19055) (.l 24568)) (.n (.l 46909) (.l 20473) (.l 84533)) (.n (.l 52227) (.l 19005) (.l 52524))) (.n (.n (.l 79607) (.l 17630) (.l 38534)) (.n (.l 39131) (.l 12048) (.l 227326)) (.n (.l 82002) (.l 10603) (.l 149350)))
private def k9w3_71 : KLTree := .n (.n (.n (.l 70447) (.l 36391) (.l 35112)) (.n (.l 36866) (.l 17266) (.l 61254)) (.n (.l 113924) (.l 10920) (.l 166950))) (.n (.n (.l 43394) (.l 21910) (.l 27217)) (.n (.l 34624) (.l 18180) (.l 100302)) (.n (.l 70184) (.l 15136) (.l 52720))) (.n (.n (.l 58401) (.l 25543) (.l 33342)) (.n (.l 36842) (.l 16825) (.l 127213)) (.n (.l 80671) (.l 10801) (.l 208787)))
private def k9w3_72 : KLTree := .n (.n (.n (.l 68159) (.l 26088) (.l 55150)) (.n (.l 45346) (.l 17537) (.l 56015)) (.n (.l 85998) (.l 12751) (.l 93931))) (.n (.n (.l 54872) (.l 15880) (.l 22316)) (.n (.l 51871) (.l 17766) (.l 57556)) (.n (.l 64509) (.l 13417) (.l 34787))) (.n (.n (.l 54309) (.l 29812) (.l 43676)) (.n (.l 41219) (.l 12376) (.l 88526)) (.n (.l 56279) (.l 15644) (.l 68453)))
private def k9w3_73 : KLTree := .n (.n (.n (.l 49584) (.l 27641) (.l 69391)) (.n (.l 48083) (.l 37214) (.l 71039)) (.n (.l 76103) (.l 14851) (.l 122770))) (.n (.n (.l 38716) (.l 23110) (.l 25135)) (.n (.l 33060) (.l 18695) (.l 61708)) (.n (.l 50627) (.l 28096) (.l 48202))) (.n (.n (.l 98862) (.l 19166) (.l 38908)) (.n (.l 33686) (.l 14704) (.l 125182)) (.n (.l 92372) (.l 11880) (.l 159149)))
private def k9w3_74 : KLTree := .n (.n (.n (.l 55431) (.l 50394) (.l 37412)) (.n (.l 39264) (.l 21637) (.l 87346)) (.n (.l 216644) (.l 12042) (.l 120573))) (.n (.n (.l 37221) (.l 20971) (.l 30423)) (.n (.l 41360) (.l 14059) (.l 138558)) (.n (.l 58743) (.l 11025) (.l 62436))) (.n (.n (.l 64512) (.l 35047) (.l 32636)) (.n (.l 40820) (.l 12000) (.l 87301)) (.n (.l 94626) (.l 18552) (.l 147339)))
private def k9w3_75 : KLTree := .n (.n (.n (.l 55158) (.l 36041) (.l 73198)) (.n (.l 44898) (.l 19211) (.l 64377)) (.n (.l 124683) (.l 12117) (.l 97345))) (.n (.n (.l 34510) (.l 19128) (.l 22672)) (.n (.l 74483) (.l 22855) (.l 56310)) (.n (.l 58496) (.l 12295) (.l 46391))) (.n (.n (.l 77886) (.l 46097) (.l 26576)) (.n (.l 57042) (.l 11817) (.l 87150)) (.n (.l 67087) (.l 12353) (.l 68090)))
private def k9w3_76 : KLTree := .n (.n (.n (.l 39842) (.l 25534) (.l 36991)) (.n (.l 38355) (.l 23028) (.l 55923)) (.n (.l 88650) (.l 13185) (.l 112082))) (.n (.n (.l 41583) (.l 33429) (.l 25329)) (.n (.l 60195) (.l 16842) (.l 86066)) (.n (.l 87323) (.l 15619) (.l 60410))) (.n (.n (.l 110508) (.l 19389) (.l 42509)) (.n (.l 37041) (.l 11837) (.l 126174)) (.n (.l 60128) (.l 10023) (.l 102284)))
private def k9w3_77 : KLTree := .n (.n (.n (.l 57787) (.l 48145) (.l 29918)) (.n (.l 48428) (.l 21090) (.l 88245)) (.n (.l 121993) (.l 15567) (.l 90828))) (.n (.n (.l 37321) (.l 18967) (.l 31092)) (.n (.l 45077) (.l 12724) (.l 104925)) (.n (.l 73273) (.l 15584) (.l 45948))) (.n (.n (.l 66523) (.l 22408) (.l 34085)) (.n (.l 37036) (.l 13119) (.l 83695)) (.n (.l 121258) (.l 15784) (.l 98601)))
private def k9w3_78 : KLTree := .n (.n (.n (.l 59600) (.l 40399) (.l 40568)) (.n (.l 35366) (.l 23337) (.l 58008)) (.n (.l 88328) (.l 12522) (.l 75689))) (.n (.n (.l 39755) (.l 16862) (.l 23122)) (.n (.l 68144) (.l 22774) (.l 61747)) (.n (.l 77018) (.l 11150) (.l 42047))) (.n (.n (.l 100942) (.l 26091) (.l 29875)) (.n (.l 47655) (.l 17720) (.l 82779)) (.n (.l 57118) (.l 13199) (.l 69801)))
private def k9w3_79 : KLTree := .n (.n (.n (.l 54788) (.l 24609) (.l 31309)) (.n (.l 38551) (.l 31993) (.l 51304)) (.n (.l 81486) (.l 12584) (.l 230603))) (.n (.n (.l 45576) (.l 18976) (.l 26286)) (.n (.l 38895) (.l 17813) (.l 98089)) (.n (.l 56910) (.l 24083) (.l 46640))) (.n (.n (.l 73038) (.l 21683) (.l 34465)) (.n (.l 32948) (.l 13408) (.l 176773)) (.n (.l 86426) (.l 11934) (.l 174716)))
private def k9w3_80 : KLTree := .n (.n (.n (.l 66967) (.l 39499) (.l 31241)) (.n (.l 45298) (.l 21500) (.l 51845)) (.n (.l 153193) (.l 11391) (.l 125597))) (.n (.n (.l 36490) (.l 24373) (.l 25801)) (.n (.l 35791) (.l 17693) (.l 103322)) (.n (.l 99799) (.l 12536) (.l 46565))) (.n (.n (.l 70652) (.l 27958) (.l 28941)) (.n (.l 38509) (.l 11665) (.l 120833)) (.n (.l 106862) (.l 12410) (.l 224348)))
private def k9w4_0 : KLTree := .n k9w3_0 k9w3_1 k9w3_2
private def k9w4_1 : KLTree := .n k9w3_3 k9w3_4 k9w3_5
private def k9w4_2 : KLTree := .n k9w3_6 k9w3_7 k9w3_8
private def k9w4_3 : KLTree := .n k9w3_9 k9w3_10 k9w3_11
private def k9w4_4 : KLTree := .n k9w3_12 k9w3_13 k9w3_14
private def k9w4_5 : KLTree := .n k9w3_15 k9w3_16 k9w3_17
private def k9w4_6 : KLTree := .n k9w3_18 k9w3_19 k9w3_20
private def k9w4_7 : KLTree := .n k9w3_21 k9w3_22 k9w3_23
private def k9w4_8 : KLTree := .n k9w3_24 k9w3_25 k9w3_26
private def k9w4_9 : KLTree := .n k9w3_27 k9w3_28 k9w3_29
private def k9w4_10 : KLTree := .n k9w3_30 k9w3_31 k9w3_32
private def k9w4_11 : KLTree := .n k9w3_33 k9w3_34 k9w3_35
private def k9w4_12 : KLTree := .n k9w3_36 k9w3_37 k9w3_38
private def k9w4_13 : KLTree := .n k9w3_39 k9w3_40 k9w3_41
private def k9w4_14 : KLTree := .n k9w3_42 k9w3_43 k9w3_44
private def k9w4_15 : KLTree := .n k9w3_45 k9w3_46 k9w3_47
private def k9w4_16 : KLTree := .n k9w3_48 k9w3_49 k9w3_50
private def k9w4_17 : KLTree := .n k9w3_51 k9w3_52 k9w3_53
private def k9w4_18 : KLTree := .n k9w3_54 k9w3_55 k9w3_56
private def k9w4_19 : KLTree := .n k9w3_57 k9w3_58 k9w3_59
private def k9w4_20 : KLTree := .n k9w3_60 k9w3_61 k9w3_62
private def k9w4_21 : KLTree := .n k9w3_63 k9w3_64 k9w3_65
private def k9w4_22 : KLTree := .n k9w3_66 k9w3_67 k9w3_68
private def k9w4_23 : KLTree := .n k9w3_69 k9w3_70 k9w3_71
private def k9w4_24 : KLTree := .n k9w3_72 k9w3_73 k9w3_74
private def k9w4_25 : KLTree := .n k9w3_75 k9w3_76 k9w3_77
private def k9w4_26 : KLTree := .n k9w3_78 k9w3_79 k9w3_80
private def k9w5_0 : KLTree := .n k9w4_0 k9w4_1 k9w4_2
private def k9w5_1 : KLTree := .n k9w4_3 k9w4_4 k9w4_5
private def k9w5_2 : KLTree := .n k9w4_6 k9w4_7 k9w4_8
private def k9w5_3 : KLTree := .n k9w4_9 k9w4_10 k9w4_11
private def k9w5_4 : KLTree := .n k9w4_12 k9w4_13 k9w4_14
private def k9w5_5 : KLTree := .n k9w4_15 k9w4_16 k9w4_17
private def k9w5_6 : KLTree := .n k9w4_18 k9w4_19 k9w4_20
private def k9w5_7 : KLTree := .n k9w4_21 k9w4_22 k9w4_23
private def k9w5_8 : KLTree := .n k9w4_24 k9w4_25 k9w4_26
private def k9w6_0 : KLTree := .n k9w5_0 k9w5_1 k9w5_2
private def k9w6_1 : KLTree := .n k9w5_3 k9w5_4 k9w5_5
private def k9w6_2 : KLTree := .n k9w5_6 k9w5_7 k9w5_8
private def k9w7_0 : KLTree := .n k9w6_0 k9w6_1 k9w6_2

private theorem k9zip3_0 : KLTree.checkZip 3 k9c3_0 k9c3_81 k9c3_162 k9w3_0 = true := by rfl
private theorem k9zip3_1 : KLTree.checkZip 3 k9c3_1 k9c3_82 k9c3_163 k9w3_1 = true := by rfl
private theorem k9zip3_2 : KLTree.checkZip 3 k9c3_2 k9c3_83 k9c3_164 k9w3_2 = true := by rfl
private theorem k9zip3_3 : KLTree.checkZip 3 k9c3_3 k9c3_84 k9c3_165 k9w3_3 = true := by rfl
private theorem k9zip3_4 : KLTree.checkZip 3 k9c3_4 k9c3_85 k9c3_166 k9w3_4 = true := by rfl
private theorem k9zip3_5 : KLTree.checkZip 3 k9c3_5 k9c3_86 k9c3_167 k9w3_5 = true := by rfl
private theorem k9zip3_6 : KLTree.checkZip 3 k9c3_6 k9c3_87 k9c3_168 k9w3_6 = true := by rfl
private theorem k9zip3_7 : KLTree.checkZip 3 k9c3_7 k9c3_88 k9c3_169 k9w3_7 = true := by rfl
private theorem k9zip3_8 : KLTree.checkZip 3 k9c3_8 k9c3_89 k9c3_170 k9w3_8 = true := by rfl
private theorem k9zip3_9 : KLTree.checkZip 3 k9c3_9 k9c3_90 k9c3_171 k9w3_9 = true := by rfl
private theorem k9zip3_10 : KLTree.checkZip 3 k9c3_10 k9c3_91 k9c3_172 k9w3_10 = true := by rfl
private theorem k9zip3_11 : KLTree.checkZip 3 k9c3_11 k9c3_92 k9c3_173 k9w3_11 = true := by rfl
private theorem k9zip3_12 : KLTree.checkZip 3 k9c3_12 k9c3_93 k9c3_174 k9w3_12 = true := by rfl
private theorem k9zip3_13 : KLTree.checkZip 3 k9c3_13 k9c3_94 k9c3_175 k9w3_13 = true := by rfl
private theorem k9zip3_14 : KLTree.checkZip 3 k9c3_14 k9c3_95 k9c3_176 k9w3_14 = true := by rfl
private theorem k9zip3_15 : KLTree.checkZip 3 k9c3_15 k9c3_96 k9c3_177 k9w3_15 = true := by rfl
private theorem k9zip3_16 : KLTree.checkZip 3 k9c3_16 k9c3_97 k9c3_178 k9w3_16 = true := by rfl
private theorem k9zip3_17 : KLTree.checkZip 3 k9c3_17 k9c3_98 k9c3_179 k9w3_17 = true := by rfl
private theorem k9zip3_18 : KLTree.checkZip 3 k9c3_18 k9c3_99 k9c3_180 k9w3_18 = true := by rfl
private theorem k9zip3_19 : KLTree.checkZip 3 k9c3_19 k9c3_100 k9c3_181 k9w3_19 = true := by rfl
private theorem k9zip3_20 : KLTree.checkZip 3 k9c3_20 k9c3_101 k9c3_182 k9w3_20 = true := by rfl
private theorem k9zip3_21 : KLTree.checkZip 3 k9c3_21 k9c3_102 k9c3_183 k9w3_21 = true := by rfl
private theorem k9zip3_22 : KLTree.checkZip 3 k9c3_22 k9c3_103 k9c3_184 k9w3_22 = true := by rfl
private theorem k9zip3_23 : KLTree.checkZip 3 k9c3_23 k9c3_104 k9c3_185 k9w3_23 = true := by rfl
private theorem k9zip3_24 : KLTree.checkZip 3 k9c3_24 k9c3_105 k9c3_186 k9w3_24 = true := by rfl
private theorem k9zip3_25 : KLTree.checkZip 3 k9c3_25 k9c3_106 k9c3_187 k9w3_25 = true := by rfl
private theorem k9zip3_26 : KLTree.checkZip 3 k9c3_26 k9c3_107 k9c3_188 k9w3_26 = true := by rfl
private theorem k9zip3_27 : KLTree.checkZip 3 k9c3_27 k9c3_108 k9c3_189 k9w3_27 = true := by rfl
private theorem k9zip3_28 : KLTree.checkZip 3 k9c3_28 k9c3_109 k9c3_190 k9w3_28 = true := by rfl
private theorem k9zip3_29 : KLTree.checkZip 3 k9c3_29 k9c3_110 k9c3_191 k9w3_29 = true := by rfl
private theorem k9zip3_30 : KLTree.checkZip 3 k9c3_30 k9c3_111 k9c3_192 k9w3_30 = true := by rfl
private theorem k9zip3_31 : KLTree.checkZip 3 k9c3_31 k9c3_112 k9c3_193 k9w3_31 = true := by rfl
private theorem k9zip3_32 : KLTree.checkZip 3 k9c3_32 k9c3_113 k9c3_194 k9w3_32 = true := by rfl
private theorem k9zip3_33 : KLTree.checkZip 3 k9c3_33 k9c3_114 k9c3_195 k9w3_33 = true := by rfl
private theorem k9zip3_34 : KLTree.checkZip 3 k9c3_34 k9c3_115 k9c3_196 k9w3_34 = true := by rfl
private theorem k9zip3_35 : KLTree.checkZip 3 k9c3_35 k9c3_116 k9c3_197 k9w3_35 = true := by rfl
private theorem k9zip3_36 : KLTree.checkZip 3 k9c3_36 k9c3_117 k9c3_198 k9w3_36 = true := by rfl
private theorem k9zip3_37 : KLTree.checkZip 3 k9c3_37 k9c3_118 k9c3_199 k9w3_37 = true := by rfl
private theorem k9zip3_38 : KLTree.checkZip 3 k9c3_38 k9c3_119 k9c3_200 k9w3_38 = true := by rfl
private theorem k9zip3_39 : KLTree.checkZip 3 k9c3_39 k9c3_120 k9c3_201 k9w3_39 = true := by rfl
private theorem k9zip3_40 : KLTree.checkZip 3 k9c3_40 k9c3_121 k9c3_202 k9w3_40 = true := by rfl
private theorem k9zip3_41 : KLTree.checkZip 3 k9c3_41 k9c3_122 k9c3_203 k9w3_41 = true := by rfl
private theorem k9zip3_42 : KLTree.checkZip 3 k9c3_42 k9c3_123 k9c3_204 k9w3_42 = true := by rfl
private theorem k9zip3_43 : KLTree.checkZip 3 k9c3_43 k9c3_124 k9c3_205 k9w3_43 = true := by rfl
private theorem k9zip3_44 : KLTree.checkZip 3 k9c3_44 k9c3_125 k9c3_206 k9w3_44 = true := by rfl
private theorem k9zip3_45 : KLTree.checkZip 3 k9c3_45 k9c3_126 k9c3_207 k9w3_45 = true := by rfl
private theorem k9zip3_46 : KLTree.checkZip 3 k9c3_46 k9c3_127 k9c3_208 k9w3_46 = true := by rfl
private theorem k9zip3_47 : KLTree.checkZip 3 k9c3_47 k9c3_128 k9c3_209 k9w3_47 = true := by rfl
private theorem k9zip3_48 : KLTree.checkZip 3 k9c3_48 k9c3_129 k9c3_210 k9w3_48 = true := by rfl
private theorem k9zip3_49 : KLTree.checkZip 3 k9c3_49 k9c3_130 k9c3_211 k9w3_49 = true := by rfl
private theorem k9zip3_50 : KLTree.checkZip 3 k9c3_50 k9c3_131 k9c3_212 k9w3_50 = true := by rfl
private theorem k9zip3_51 : KLTree.checkZip 3 k9c3_51 k9c3_132 k9c3_213 k9w3_51 = true := by rfl
private theorem k9zip3_52 : KLTree.checkZip 3 k9c3_52 k9c3_133 k9c3_214 k9w3_52 = true := by rfl
private theorem k9zip3_53 : KLTree.checkZip 3 k9c3_53 k9c3_134 k9c3_215 k9w3_53 = true := by rfl
private theorem k9zip3_54 : KLTree.checkZip 3 k9c3_54 k9c3_135 k9c3_216 k9w3_54 = true := by rfl
private theorem k9zip3_55 : KLTree.checkZip 3 k9c3_55 k9c3_136 k9c3_217 k9w3_55 = true := by rfl
private theorem k9zip3_56 : KLTree.checkZip 3 k9c3_56 k9c3_137 k9c3_218 k9w3_56 = true := by rfl
private theorem k9zip3_57 : KLTree.checkZip 3 k9c3_57 k9c3_138 k9c3_219 k9w3_57 = true := by rfl
private theorem k9zip3_58 : KLTree.checkZip 3 k9c3_58 k9c3_139 k9c3_220 k9w3_58 = true := by rfl
private theorem k9zip3_59 : KLTree.checkZip 3 k9c3_59 k9c3_140 k9c3_221 k9w3_59 = true := by rfl
private theorem k9zip3_60 : KLTree.checkZip 3 k9c3_60 k9c3_141 k9c3_222 k9w3_60 = true := by rfl
private theorem k9zip3_61 : KLTree.checkZip 3 k9c3_61 k9c3_142 k9c3_223 k9w3_61 = true := by rfl
private theorem k9zip3_62 : KLTree.checkZip 3 k9c3_62 k9c3_143 k9c3_224 k9w3_62 = true := by rfl
private theorem k9zip3_63 : KLTree.checkZip 3 k9c3_63 k9c3_144 k9c3_225 k9w3_63 = true := by rfl
private theorem k9zip3_64 : KLTree.checkZip 3 k9c3_64 k9c3_145 k9c3_226 k9w3_64 = true := by rfl
private theorem k9zip3_65 : KLTree.checkZip 3 k9c3_65 k9c3_146 k9c3_227 k9w3_65 = true := by rfl
private theorem k9zip3_66 : KLTree.checkZip 3 k9c3_66 k9c3_147 k9c3_228 k9w3_66 = true := by rfl
private theorem k9zip3_67 : KLTree.checkZip 3 k9c3_67 k9c3_148 k9c3_229 k9w3_67 = true := by rfl
private theorem k9zip3_68 : KLTree.checkZip 3 k9c3_68 k9c3_149 k9c3_230 k9w3_68 = true := by rfl
private theorem k9zip3_69 : KLTree.checkZip 3 k9c3_69 k9c3_150 k9c3_231 k9w3_69 = true := by rfl
private theorem k9zip3_70 : KLTree.checkZip 3 k9c3_70 k9c3_151 k9c3_232 k9w3_70 = true := by rfl
private theorem k9zip3_71 : KLTree.checkZip 3 k9c3_71 k9c3_152 k9c3_233 k9w3_71 = true := by rfl
private theorem k9zip3_72 : KLTree.checkZip 3 k9c3_72 k9c3_153 k9c3_234 k9w3_72 = true := by rfl
private theorem k9zip3_73 : KLTree.checkZip 3 k9c3_73 k9c3_154 k9c3_235 k9w3_73 = true := by rfl
private theorem k9zip3_74 : KLTree.checkZip 3 k9c3_74 k9c3_155 k9c3_236 k9w3_74 = true := by rfl
private theorem k9zip3_75 : KLTree.checkZip 3 k9c3_75 k9c3_156 k9c3_237 k9w3_75 = true := by rfl
private theorem k9zip3_76 : KLTree.checkZip 3 k9c3_76 k9c3_157 k9c3_238 k9w3_76 = true := by rfl
private theorem k9zip3_77 : KLTree.checkZip 3 k9c3_77 k9c3_158 k9c3_239 k9w3_77 = true := by rfl
private theorem k9zip3_78 : KLTree.checkZip 3 k9c3_78 k9c3_159 k9c3_240 k9w3_78 = true := by rfl
private theorem k9zip3_79 : KLTree.checkZip 3 k9c3_79 k9c3_160 k9c3_241 k9w3_79 = true := by rfl
private theorem k9zip3_80 : KLTree.checkZip 3 k9c3_80 k9c3_161 k9c3_242 k9w3_80 = true := by rfl
private theorem k9zip4_0 : KLTree.checkZip 4 k9c4_0 k9c4_27 k9c4_54 k9w4_0 = true :=
  klTree_checkZip_node k9zip3_0 k9zip3_1 k9zip3_2
private theorem k9zip4_1 : KLTree.checkZip 4 k9c4_1 k9c4_28 k9c4_55 k9w4_1 = true :=
  klTree_checkZip_node k9zip3_3 k9zip3_4 k9zip3_5
private theorem k9zip4_2 : KLTree.checkZip 4 k9c4_2 k9c4_29 k9c4_56 k9w4_2 = true :=
  klTree_checkZip_node k9zip3_6 k9zip3_7 k9zip3_8
private theorem k9zip4_3 : KLTree.checkZip 4 k9c4_3 k9c4_30 k9c4_57 k9w4_3 = true :=
  klTree_checkZip_node k9zip3_9 k9zip3_10 k9zip3_11
private theorem k9zip4_4 : KLTree.checkZip 4 k9c4_4 k9c4_31 k9c4_58 k9w4_4 = true :=
  klTree_checkZip_node k9zip3_12 k9zip3_13 k9zip3_14
private theorem k9zip4_5 : KLTree.checkZip 4 k9c4_5 k9c4_32 k9c4_59 k9w4_5 = true :=
  klTree_checkZip_node k9zip3_15 k9zip3_16 k9zip3_17
private theorem k9zip4_6 : KLTree.checkZip 4 k9c4_6 k9c4_33 k9c4_60 k9w4_6 = true :=
  klTree_checkZip_node k9zip3_18 k9zip3_19 k9zip3_20
private theorem k9zip4_7 : KLTree.checkZip 4 k9c4_7 k9c4_34 k9c4_61 k9w4_7 = true :=
  klTree_checkZip_node k9zip3_21 k9zip3_22 k9zip3_23
private theorem k9zip4_8 : KLTree.checkZip 4 k9c4_8 k9c4_35 k9c4_62 k9w4_8 = true :=
  klTree_checkZip_node k9zip3_24 k9zip3_25 k9zip3_26
private theorem k9zip4_9 : KLTree.checkZip 4 k9c4_9 k9c4_36 k9c4_63 k9w4_9 = true :=
  klTree_checkZip_node k9zip3_27 k9zip3_28 k9zip3_29
private theorem k9zip4_10 : KLTree.checkZip 4 k9c4_10 k9c4_37 k9c4_64 k9w4_10 = true :=
  klTree_checkZip_node k9zip3_30 k9zip3_31 k9zip3_32
private theorem k9zip4_11 : KLTree.checkZip 4 k9c4_11 k9c4_38 k9c4_65 k9w4_11 = true :=
  klTree_checkZip_node k9zip3_33 k9zip3_34 k9zip3_35
private theorem k9zip4_12 : KLTree.checkZip 4 k9c4_12 k9c4_39 k9c4_66 k9w4_12 = true :=
  klTree_checkZip_node k9zip3_36 k9zip3_37 k9zip3_38
private theorem k9zip4_13 : KLTree.checkZip 4 k9c4_13 k9c4_40 k9c4_67 k9w4_13 = true :=
  klTree_checkZip_node k9zip3_39 k9zip3_40 k9zip3_41
private theorem k9zip4_14 : KLTree.checkZip 4 k9c4_14 k9c4_41 k9c4_68 k9w4_14 = true :=
  klTree_checkZip_node k9zip3_42 k9zip3_43 k9zip3_44
private theorem k9zip4_15 : KLTree.checkZip 4 k9c4_15 k9c4_42 k9c4_69 k9w4_15 = true :=
  klTree_checkZip_node k9zip3_45 k9zip3_46 k9zip3_47
private theorem k9zip4_16 : KLTree.checkZip 4 k9c4_16 k9c4_43 k9c4_70 k9w4_16 = true :=
  klTree_checkZip_node k9zip3_48 k9zip3_49 k9zip3_50
private theorem k9zip4_17 : KLTree.checkZip 4 k9c4_17 k9c4_44 k9c4_71 k9w4_17 = true :=
  klTree_checkZip_node k9zip3_51 k9zip3_52 k9zip3_53
private theorem k9zip4_18 : KLTree.checkZip 4 k9c4_18 k9c4_45 k9c4_72 k9w4_18 = true :=
  klTree_checkZip_node k9zip3_54 k9zip3_55 k9zip3_56
private theorem k9zip4_19 : KLTree.checkZip 4 k9c4_19 k9c4_46 k9c4_73 k9w4_19 = true :=
  klTree_checkZip_node k9zip3_57 k9zip3_58 k9zip3_59
private theorem k9zip4_20 : KLTree.checkZip 4 k9c4_20 k9c4_47 k9c4_74 k9w4_20 = true :=
  klTree_checkZip_node k9zip3_60 k9zip3_61 k9zip3_62
private theorem k9zip4_21 : KLTree.checkZip 4 k9c4_21 k9c4_48 k9c4_75 k9w4_21 = true :=
  klTree_checkZip_node k9zip3_63 k9zip3_64 k9zip3_65
private theorem k9zip4_22 : KLTree.checkZip 4 k9c4_22 k9c4_49 k9c4_76 k9w4_22 = true :=
  klTree_checkZip_node k9zip3_66 k9zip3_67 k9zip3_68
private theorem k9zip4_23 : KLTree.checkZip 4 k9c4_23 k9c4_50 k9c4_77 k9w4_23 = true :=
  klTree_checkZip_node k9zip3_69 k9zip3_70 k9zip3_71
private theorem k9zip4_24 : KLTree.checkZip 4 k9c4_24 k9c4_51 k9c4_78 k9w4_24 = true :=
  klTree_checkZip_node k9zip3_72 k9zip3_73 k9zip3_74
private theorem k9zip4_25 : KLTree.checkZip 4 k9c4_25 k9c4_52 k9c4_79 k9w4_25 = true :=
  klTree_checkZip_node k9zip3_75 k9zip3_76 k9zip3_77
private theorem k9zip4_26 : KLTree.checkZip 4 k9c4_26 k9c4_53 k9c4_80 k9w4_26 = true :=
  klTree_checkZip_node k9zip3_78 k9zip3_79 k9zip3_80
private theorem k9zip5_0 : KLTree.checkZip 5 k9c5_0 k9c5_9 k9c5_18 k9w5_0 = true :=
  klTree_checkZip_node k9zip4_0 k9zip4_1 k9zip4_2
private theorem k9zip5_1 : KLTree.checkZip 5 k9c5_1 k9c5_10 k9c5_19 k9w5_1 = true :=
  klTree_checkZip_node k9zip4_3 k9zip4_4 k9zip4_5
private theorem k9zip5_2 : KLTree.checkZip 5 k9c5_2 k9c5_11 k9c5_20 k9w5_2 = true :=
  klTree_checkZip_node k9zip4_6 k9zip4_7 k9zip4_8
private theorem k9zip5_3 : KLTree.checkZip 5 k9c5_3 k9c5_12 k9c5_21 k9w5_3 = true :=
  klTree_checkZip_node k9zip4_9 k9zip4_10 k9zip4_11
private theorem k9zip5_4 : KLTree.checkZip 5 k9c5_4 k9c5_13 k9c5_22 k9w5_4 = true :=
  klTree_checkZip_node k9zip4_12 k9zip4_13 k9zip4_14
private theorem k9zip5_5 : KLTree.checkZip 5 k9c5_5 k9c5_14 k9c5_23 k9w5_5 = true :=
  klTree_checkZip_node k9zip4_15 k9zip4_16 k9zip4_17
private theorem k9zip5_6 : KLTree.checkZip 5 k9c5_6 k9c5_15 k9c5_24 k9w5_6 = true :=
  klTree_checkZip_node k9zip4_18 k9zip4_19 k9zip4_20
private theorem k9zip5_7 : KLTree.checkZip 5 k9c5_7 k9c5_16 k9c5_25 k9w5_7 = true :=
  klTree_checkZip_node k9zip4_21 k9zip4_22 k9zip4_23
private theorem k9zip5_8 : KLTree.checkZip 5 k9c5_8 k9c5_17 k9c5_26 k9w5_8 = true :=
  klTree_checkZip_node k9zip4_24 k9zip4_25 k9zip4_26
private theorem k9zip6_0 : KLTree.checkZip 6 k9c6_0 k9c6_3 k9c6_6 k9w6_0 = true :=
  klTree_checkZip_node k9zip5_0 k9zip5_1 k9zip5_2
private theorem k9zip6_1 : KLTree.checkZip 6 k9c6_1 k9c6_4 k9c6_7 k9w6_1 = true :=
  klTree_checkZip_node k9zip5_3 k9zip5_4 k9zip5_5
private theorem k9zip6_2 : KLTree.checkZip 6 k9c6_2 k9c6_5 k9c6_8 k9w6_2 = true :=
  klTree_checkZip_node k9zip5_6 k9zip5_7 k9zip5_8
private theorem k9zip7_0 : KLTree.checkZip 7 k9c7_0 k9c7_1 k9c7_2 k9w7_0 = true :=
  klTree_checkZip_node k9zip6_0 k9zip6_1 k9zip6_2

private theorem k9chk4_0 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 0 k9c4_0 = true := by rfl
private theorem k9chk4_1 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 81 k9c4_1 = true := by rfl
private theorem k9chk4_2 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 162 k9c4_2 = true := by rfl
private theorem k9chk4_3 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 243 k9c4_3 = true := by rfl
private theorem k9chk4_4 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 324 k9c4_4 = true := by rfl
private theorem k9chk4_5 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 405 k9c4_5 = true := by rfl
private theorem k9chk4_6 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 486 k9c4_6 = true := by rfl
private theorem k9chk4_7 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 567 k9c4_7 = true := by rfl
private theorem k9chk4_8 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 648 k9c4_8 = true := by rfl
private theorem k9chk4_9 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 729 k9c4_9 = true := by rfl
private theorem k9chk4_10 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 810 k9c4_10 = true := by rfl
private theorem k9chk4_11 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 891 k9c4_11 = true := by rfl
private theorem k9chk4_12 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 972 k9c4_12 = true := by rfl
private theorem k9chk4_13 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1053 k9c4_13 = true := by rfl
private theorem k9chk4_14 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1134 k9c4_14 = true := by rfl
private theorem k9chk4_15 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1215 k9c4_15 = true := by rfl
private theorem k9chk4_16 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1296 k9c4_16 = true := by rfl
private theorem k9chk4_17 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1377 k9c4_17 = true := by rfl
private theorem k9chk4_18 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1458 k9c4_18 = true := by rfl
private theorem k9chk4_19 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1539 k9c4_19 = true := by rfl
private theorem k9chk4_20 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1620 k9c4_20 = true := by rfl
private theorem k9chk4_21 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1701 k9c4_21 = true := by rfl
private theorem k9chk4_22 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1782 k9c4_22 = true := by rfl
private theorem k9chk4_23 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1863 k9c4_23 = true := by rfl
private theorem k9chk4_24 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 1944 k9c4_24 = true := by rfl
private theorem k9chk4_25 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2025 k9c4_25 = true := by rfl
private theorem k9chk4_26 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2106 k9c4_26 = true := by rfl
private theorem k9chk4_27 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2187 k9c4_27 = true := by rfl
private theorem k9chk4_28 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2268 k9c4_28 = true := by rfl
private theorem k9chk4_29 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2349 k9c4_29 = true := by rfl
private theorem k9chk4_30 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2430 k9c4_30 = true := by rfl
private theorem k9chk4_31 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2511 k9c4_31 = true := by rfl
private theorem k9chk4_32 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2592 k9c4_32 = true := by rfl
private theorem k9chk4_33 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2673 k9c4_33 = true := by rfl
private theorem k9chk4_34 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2754 k9c4_34 = true := by rfl
private theorem k9chk4_35 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2835 k9c4_35 = true := by rfl
private theorem k9chk4_36 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2916 k9c4_36 = true := by rfl
private theorem k9chk4_37 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 2997 k9c4_37 = true := by rfl
private theorem k9chk4_38 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3078 k9c4_38 = true := by rfl
private theorem k9chk4_39 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3159 k9c4_39 = true := by rfl
private theorem k9chk4_40 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3240 k9c4_40 = true := by rfl
private theorem k9chk4_41 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3321 k9c4_41 = true := by rfl
private theorem k9chk4_42 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3402 k9c4_42 = true := by rfl
private theorem k9chk4_43 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3483 k9c4_43 = true := by rfl
private theorem k9chk4_44 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3564 k9c4_44 = true := by rfl
private theorem k9chk4_45 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3645 k9c4_45 = true := by rfl
private theorem k9chk4_46 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3726 k9c4_46 = true := by rfl
private theorem k9chk4_47 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3807 k9c4_47 = true := by rfl
private theorem k9chk4_48 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3888 k9c4_48 = true := by rfl
private theorem k9chk4_49 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 3969 k9c4_49 = true := by rfl
private theorem k9chk4_50 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4050 k9c4_50 = true := by rfl
private theorem k9chk4_51 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4131 k9c4_51 = true := by rfl
private theorem k9chk4_52 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4212 k9c4_52 = true := by rfl
private theorem k9chk4_53 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4293 k9c4_53 = true := by rfl
private theorem k9chk4_54 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4374 k9c4_54 = true := by rfl
private theorem k9chk4_55 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4455 k9c4_55 = true := by rfl
private theorem k9chk4_56 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4536 k9c4_56 = true := by rfl
private theorem k9chk4_57 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4617 k9c4_57 = true := by rfl
private theorem k9chk4_58 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4698 k9c4_58 = true := by rfl
private theorem k9chk4_59 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4779 k9c4_59 = true := by rfl
private theorem k9chk4_60 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4860 k9c4_60 = true := by rfl
private theorem k9chk4_61 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 4941 k9c4_61 = true := by rfl
private theorem k9chk4_62 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5022 k9c4_62 = true := by rfl
private theorem k9chk4_63 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5103 k9c4_63 = true := by rfl
private theorem k9chk4_64 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5184 k9c4_64 = true := by rfl
private theorem k9chk4_65 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5265 k9c4_65 = true := by rfl
private theorem k9chk4_66 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5346 k9c4_66 = true := by rfl
private theorem k9chk4_67 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5427 k9c4_67 = true := by rfl
private theorem k9chk4_68 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5508 k9c4_68 = true := by rfl
private theorem k9chk4_69 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5589 k9c4_69 = true := by rfl
private theorem k9chk4_70 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5670 k9c4_70 = true := by rfl
private theorem k9chk4_71 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5751 k9c4_71 = true := by rfl
private theorem k9chk4_72 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5832 k9c4_72 = true := by rfl
private theorem k9chk4_73 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5913 k9c4_73 = true := by rfl
private theorem k9chk4_74 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 5994 k9c4_74 = true := by rfl
private theorem k9chk4_75 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6075 k9c4_75 = true := by rfl
private theorem k9chk4_76 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6156 k9c4_76 = true := by rfl
private theorem k9chk4_77 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6237 k9c4_77 = true := by rfl
private theorem k9chk4_78 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6318 k9c4_78 = true := by rfl
private theorem k9chk4_79 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6399 k9c4_79 = true := by rfl
private theorem k9chk4_80 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 4 6480 k9c4_80 = true := by rfl
private theorem k9chk5_0 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 0 k9c5_0 = true :=
  klCheckSub_node k9chk4_0 k9chk4_1 k9chk4_2
private theorem k9chk5_1 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 243 k9c5_1 = true :=
  klCheckSub_node k9chk4_3 k9chk4_4 k9chk4_5
private theorem k9chk5_2 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 486 k9c5_2 = true :=
  klCheckSub_node k9chk4_6 k9chk4_7 k9chk4_8
private theorem k9chk5_3 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 729 k9c5_3 = true :=
  klCheckSub_node k9chk4_9 k9chk4_10 k9chk4_11
private theorem k9chk5_4 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 972 k9c5_4 = true :=
  klCheckSub_node k9chk4_12 k9chk4_13 k9chk4_14
private theorem k9chk5_5 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 1215 k9c5_5 = true :=
  klCheckSub_node k9chk4_15 k9chk4_16 k9chk4_17
private theorem k9chk5_6 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 1458 k9c5_6 = true :=
  klCheckSub_node k9chk4_18 k9chk4_19 k9chk4_20
private theorem k9chk5_7 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 1701 k9c5_7 = true :=
  klCheckSub_node k9chk4_21 k9chk4_22 k9chk4_23
private theorem k9chk5_8 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 1944 k9c5_8 = true :=
  klCheckSub_node k9chk4_24 k9chk4_25 k9chk4_26
private theorem k9chk5_9 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 2187 k9c5_9 = true :=
  klCheckSub_node k9chk4_27 k9chk4_28 k9chk4_29
private theorem k9chk5_10 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 2430 k9c5_10 = true :=
  klCheckSub_node k9chk4_30 k9chk4_31 k9chk4_32
private theorem k9chk5_11 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 2673 k9c5_11 = true :=
  klCheckSub_node k9chk4_33 k9chk4_34 k9chk4_35
private theorem k9chk5_12 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 2916 k9c5_12 = true :=
  klCheckSub_node k9chk4_36 k9chk4_37 k9chk4_38
private theorem k9chk5_13 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 3159 k9c5_13 = true :=
  klCheckSub_node k9chk4_39 k9chk4_40 k9chk4_41
private theorem k9chk5_14 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 3402 k9c5_14 = true :=
  klCheckSub_node k9chk4_42 k9chk4_43 k9chk4_44
private theorem k9chk5_15 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 3645 k9c5_15 = true :=
  klCheckSub_node k9chk4_45 k9chk4_46 k9chk4_47
private theorem k9chk5_16 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 3888 k9c5_16 = true :=
  klCheckSub_node k9chk4_48 k9chk4_49 k9chk4_50
private theorem k9chk5_17 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 4131 k9c5_17 = true :=
  klCheckSub_node k9chk4_51 k9chk4_52 k9chk4_53
private theorem k9chk5_18 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 4374 k9c5_18 = true :=
  klCheckSub_node k9chk4_54 k9chk4_55 k9chk4_56
private theorem k9chk5_19 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 4617 k9c5_19 = true :=
  klCheckSub_node k9chk4_57 k9chk4_58 k9chk4_59
private theorem k9chk5_20 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 4860 k9c5_20 = true :=
  klCheckSub_node k9chk4_60 k9chk4_61 k9chk4_62
private theorem k9chk5_21 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 5103 k9c5_21 = true :=
  klCheckSub_node k9chk4_63 k9chk4_64 k9chk4_65
private theorem k9chk5_22 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 5346 k9c5_22 = true :=
  klCheckSub_node k9chk4_66 k9chk4_67 k9chk4_68
private theorem k9chk5_23 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 5589 k9c5_23 = true :=
  klCheckSub_node k9chk4_69 k9chk4_70 k9chk4_71
private theorem k9chk5_24 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 5832 k9c5_24 = true :=
  klCheckSub_node k9chk4_72 k9chk4_73 k9chk4_74
private theorem k9chk5_25 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 6075 k9c5_25 = true :=
  klCheckSub_node k9chk4_75 k9chk4_76 k9chk4_77
private theorem k9chk5_26 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 5 6318 k9c5_26 = true :=
  klCheckSub_node k9chk4_78 k9chk4_79 k9chk4_80
private theorem k9chk6_0 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 0 k9c6_0 = true :=
  klCheckSub_node k9chk5_0 k9chk5_1 k9chk5_2
private theorem k9chk6_1 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 729 k9c6_1 = true :=
  klCheckSub_node k9chk5_3 k9chk5_4 k9chk5_5
private theorem k9chk6_2 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 1458 k9c6_2 = true :=
  klCheckSub_node k9chk5_6 k9chk5_7 k9chk5_8
private theorem k9chk6_3 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 2187 k9c6_3 = true :=
  klCheckSub_node k9chk5_9 k9chk5_10 k9chk5_11
private theorem k9chk6_4 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 2916 k9c6_4 = true :=
  klCheckSub_node k9chk5_12 k9chk5_13 k9chk5_14
private theorem k9chk6_5 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 3645 k9c6_5 = true :=
  klCheckSub_node k9chk5_15 k9chk5_16 k9chk5_17
private theorem k9chk6_6 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 4374 k9c6_6 = true :=
  klCheckSub_node k9chk5_18 k9chk5_19 k9chk5_20
private theorem k9chk6_7 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 5103 k9c6_7 = true :=
  klCheckSub_node k9chk5_21 k9chk5_22 k9chk5_23
private theorem k9chk6_8 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 6 5832 k9c6_8 = true :=
  klCheckSub_node k9chk5_24 k9chk5_25 k9chk5_26
private theorem k9chk7_0 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 7 0 k9c7_0 = true :=
  klCheckSub_node k9chk6_0 k9chk6_1 k9chk6_2
private theorem k9chk7_1 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 7 2187 k9c7_1 = true :=
  klCheckSub_node k9chk6_3 k9chk6_4 k9chk6_5
private theorem k9chk7_2 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 7 4374 k9c7_2 = true :=
  klCheckSub_node k9chk6_6 k9chk6_7 k9chk6_8
private theorem k9chk8_0 : klCheckSub 2187 100000 32447 79154 138958 413486 k9c8_0 k9w7_0 9 8 8 0 k9c8_0 = true :=
  klCheckSub_node k9chk7_0 k9chk7_1 k9chk7_2

private theorem k9_ok : k9Params.ok = true := by decide

/-- Verified `K=9 (mod 19683, 6561 states, γ = 81/100)` polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_eighty_one_hundredths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 81 ≤ C * (piOne X) ^ 100 :=
  cert_nat_of_root_chk k9Params k9c8_0 k9w7_0 k9_ok
    (klTree_root_zipMin3 7 k9c7_0 k9c7_1 k9c7_2 k9w7_0 k9zip7_0)
    k9chk8_0 rfl rfl rfl rfl

/-- Verified `K=9 (mod 19683, 6561 states, γ = 81/100)` `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_eighty_one_hundredths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (81 / 100 : ℝ) ≤ (piOne X : ℝ) :=
  cert_real_of_nat (by decide) (81 / 100 : ℝ) (by norm_num) piOne_lower_bound_eighty_one_hundredths_nat


end Certificates

/-!
## 3. Exact Small-`x` Verification and Master Lower-Bound Capstone
-/

section ExactSmallVerification

open scoped Classical

private theorem collatzWithin_mono {f1 f2 n : ℕ} (h : f1 ≤ f2) :
    collatzWithin f1 n = true → collatzWithin f2 n = true := by
  induction f1 generalizing f2 n with
  | zero =>
    intro h0
    simp only [collatzWithin, decide_eq_true_eq] at h0
    subst h0
    cases f2 <;> simp [collatzWithin]
  | succ f1 ih =>
    intro h1
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold collatzWithin at h1 ⊢
      split_ifs at h1 ⊢ with hn1
      · rfl
      · exact ih (by omega) h1

private theorem collatzWithin_step_add (k f n : ℕ)
    (h : collatzWithin f (collatzIter k n) = true) :
    collatzWithin (k + f) n = true := by
  induction k generalizing n with
  | zero => simpa [collatzIter_zero] using h
  | succ k ih =>
    rw [collatzIter_succ] at h
    rw [Nat.succ_add]
    unfold collatzWithin
    split_ifs
    · rfl
    · exact ih (collatzStep n) h

private theorem cw_step {k f fs n m : ℕ} (hk : fs = k + f)
    (hm : collatzIter k n = m) (h : collatzWithin f m = true) :
    collatzWithin fs n = true := by
  subst hk hm
  exact collatzWithin_step_add k f n h

private def longSmallSet : List ℕ := [27, 31, 33, 39, 41, 43, 47, 54, 55, 57, 59, 62, 63, 65, 66, 67, 71, 73, 78, 79, 82, 83, 86, 87, 89, 91, 94, 95, 97]

private def checkShortBatch (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (collatzWithin 25 (lo + k) || longSmallSet.contains (lo + k)) && checkShortBatch lo k

private theorem checkShortBatch_sound {lo m : ℕ} (h : checkShortBatch lo m = true) :
    ∀ n, lo ≤ n → n < lo + m → collatzWithin 25 n = true ∨ n ∈ longSmallSet := by
  induction m with
  | zero => intro n h1 h2; omega
  | succ m ih =>
    simp only [checkShortBatch, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    intro n h1 h2
    by_cases hnm : n = lo + m
    · subst hnm; exact h.1
    · exact ih h.2 n h1 (by omega)

private theorem cw_batch_1 : checkShortBatch 1 10 = true := by rfl
private theorem cw_batch_11 : checkShortBatch 11 10 = true := by rfl
private theorem cw_batch_21 : checkShortBatch 21 10 = true := by rfl
private theorem cw_batch_31 : checkShortBatch 31 10 = true := by rfl
private theorem cw_batch_41 : checkShortBatch 41 10 = true := by rfl
private theorem cw_batch_51 : checkShortBatch 51 10 = true := by rfl
private theorem cw_batch_61 : checkShortBatch 61 10 = true := by rfl
private theorem cw_batch_71 : checkShortBatch 71 10 = true := by rfl
private theorem cw_batch_81 : checkShortBatch 81 10 = true := by rfl
private theorem cw_batch_91 : checkShortBatch 91 10 = true := by rfl

private theorem cw_long_27 : collatzWithin 120 27 = true :=
  collatzWithin_mono (f1 := 111) (by decide) (cw_step (k := 20) (f := 91) (fs := 111) (by decide) (rfl : collatzIter 20 27 = 274) (cw_step (k := 20) (f := 71) (fs := 91) (by decide) (rfl : collatzIter 20 274 = 445) (cw_step (k := 20) (f := 51) (fs := 71) (by decide) (rfl : collatzIter 20 445 = 719) (cw_step (k := 20) (f := 31) (fs := 51) (by decide) (rfl : collatzIter 20 719 = 1154) (cw_step (k := 20) (f := 11) (fs := 31) (by decide) (rfl : collatzIter 20 1154 = 53) (by rfl : collatzWithin 11 53 = true))))))
private theorem cw_long_31 : collatzWithin 120 31 = true :=
  collatzWithin_mono (f1 := 106) (by decide) (cw_step (k := 20) (f := 86) (fs := 106) (by decide) (rfl : collatzIter 20 31 = 310) (cw_step (k := 20) (f := 66) (fs := 86) (by decide) (rfl : collatzIter 20 310 = 502) (cw_step (k := 20) (f := 46) (fs := 66) (by decide) (rfl : collatzIter 20 502 = 4858) (cw_step (k := 20) (f := 26) (fs := 46) (by decide) (rfl : collatzIter 20 4858 = 1300) (cw_step (k := 20) (f := 6) (fs := 26) (by decide) (rfl : collatzIter 20 1300 = 10) (by rfl : collatzWithin 6 10 = true))))))
private theorem cw_long_33 : collatzWithin 120 33 = true :=
  collatzWithin_mono (f1 := 26) (by decide) (cw_step (k := 20) (f := 6) (fs := 26) (by decide) (rfl : collatzIter 20 33 = 10) (by rfl : collatzWithin 6 10 = true))
private theorem cw_long_39 : collatzWithin 120 39 = true :=
  collatzWithin_mono (f1 := 34) (by decide) (cw_step (k := 20) (f := 14) (fs := 34) (by decide) (rfl : collatzIter 20 39 = 11) (by rfl : collatzWithin 14 11 = true))
private theorem cw_long_41 : collatzWithin 120 41 = true :=
  collatzWithin_mono (f1 := 109) (by decide) (cw_step (k := 20) (f := 89) (fs := 109) (by decide) (rfl : collatzIter 20 41 = 412) (cw_step (k := 20) (f := 69) (fs := 89) (by decide) (rfl : collatzIter 20 412 = 668) (cw_step (k := 20) (f := 49) (fs := 69) (by decide) (rfl : collatzIter 20 668 = 1079) (cw_step (k := 20) (f := 29) (fs := 49) (by decide) (rfl : collatzIter 20 1079 = 1732) (cw_step (k := 20) (f := 9) (fs := 29) (by decide) (rfl : collatzIter 20 1732 = 80) (by rfl : collatzWithin 9 80 = true))))))
private theorem cw_long_43 : collatzWithin 120 43 = true :=
  collatzWithin_mono (f1 := 29) (by decide) (cw_step (k := 20) (f := 9) (fs := 29) (by decide) (rfl : collatzIter 20 43 = 13) (by rfl : collatzWithin 9 13 = true))
private theorem cw_long_47 : collatzWithin 120 47 = true :=
  collatzWithin_mono (f1 := 104) (by decide) (cw_step (k := 20) (f := 84) (fs := 104) (by decide) (rfl : collatzIter 20 47 = 466) (cw_step (k := 20) (f := 64) (fs := 84) (by decide) (rfl : collatzIter 20 466 = 754) (cw_step (k := 20) (f := 44) (fs := 64) (by decide) (rfl : collatzIter 20 754 = 7288) (cw_step (k := 20) (f := 24) (fs := 44) (by decide) (rfl : collatzIter 20 7288 = 325) (by rfl : collatzWithin 24 325 = true)))))
private theorem cw_long_54 : collatzWithin 120 54 = true :=
  collatzWithin_mono (f1 := 112) (by decide) (cw_step (k := 20) (f := 92) (fs := 112) (by decide) (rfl : collatzIter 20 54 = 91) (cw_step (k := 20) (f := 72) (fs := 92) (by decide) (rfl : collatzIter 20 91 = 890) (cw_step (k := 20) (f := 52) (fs := 72) (by decide) (rfl : collatzIter 20 890 = 1438) (cw_step (k := 20) (f := 32) (fs := 52) (by decide) (rfl : collatzIter 20 1438 = 2308) (cw_step (k := 20) (f := 12) (fs := 32) (by decide) (rfl : collatzIter 20 2308 = 106) (by rfl : collatzWithin 12 106 = true))))))
private theorem cw_long_55 : collatzWithin 120 55 = true :=
  collatzWithin_mono (f1 := 112) (by decide) (cw_step (k := 20) (f := 92) (fs := 112) (by decide) (rfl : collatzIter 20 55 = 91) (cw_step (k := 20) (f := 72) (fs := 92) (by decide) (rfl : collatzIter 20 91 = 890) (cw_step (k := 20) (f := 52) (fs := 72) (by decide) (rfl : collatzIter 20 890 = 1438) (cw_step (k := 20) (f := 32) (fs := 52) (by decide) (rfl : collatzIter 20 1438 = 2308) (cw_step (k := 20) (f := 12) (fs := 32) (by decide) (rfl : collatzIter 20 2308 = 106) (by rfl : collatzWithin 12 106 = true))))))
private theorem cw_long_57 : collatzWithin 120 57 = true :=
  collatzWithin_mono (f1 := 32) (by decide) (cw_step (k := 20) (f := 12) (fs := 32) (by decide) (rfl : collatzIter 20 57 = 17) (by rfl : collatzWithin 12 17 = true))
private theorem cw_long_59 : collatzWithin 120 59 = true :=
  collatzWithin_mono (f1 := 32) (by decide) (cw_step (k := 20) (f := 12) (fs := 32) (by decide) (rfl : collatzIter 20 59 = 17) (by rfl : collatzWithin 12 17 = true))
private theorem cw_long_62 : collatzWithin 120 62 = true :=
  collatzWithin_mono (f1 := 107) (by decide) (cw_step (k := 20) (f := 87) (fs := 107) (by decide) (rfl : collatzIter 20 62 = 103) (cw_step (k := 20) (f := 67) (fs := 87) (by decide) (rfl : collatzIter 20 103 = 167) (cw_step (k := 20) (f := 47) (fs := 67) (by decide) (rfl : collatzIter 20 167 = 1619) (cw_step (k := 20) (f := 27) (fs := 47) (by decide) (rfl : collatzIter 20 1619 = 433) (cw_step (k := 20) (f := 7) (fs := 27) (by decide) (rfl : collatzIter 20 433 = 20) (by rfl : collatzWithin 7 20 = true))))))
private theorem cw_long_63 : collatzWithin 120 63 = true :=
  collatzWithin_mono (f1 := 107) (by decide) (cw_step (k := 20) (f := 87) (fs := 107) (by decide) (rfl : collatzIter 20 63 = 103) (cw_step (k := 20) (f := 67) (fs := 87) (by decide) (rfl : collatzIter 20 103 = 167) (cw_step (k := 20) (f := 47) (fs := 67) (by decide) (rfl : collatzIter 20 167 = 1619) (cw_step (k := 20) (f := 27) (fs := 47) (by decide) (rfl : collatzIter 20 1619 = 433) (cw_step (k := 20) (f := 7) (fs := 27) (by decide) (rfl : collatzIter 20 433 = 20) (by rfl : collatzWithin 7 20 = true))))))
private theorem cw_long_65 : collatzWithin 120 65 = true :=
  collatzWithin_mono (f1 := 27) (by decide) (cw_step (k := 20) (f := 7) (fs := 27) (by decide) (rfl : collatzIter 20 65 = 20) (by rfl : collatzWithin 7 20 = true))
private theorem cw_long_66 : collatzWithin 120 66 = true :=
  collatzWithin_mono (f1 := 27) (by decide) (cw_step (k := 20) (f := 7) (fs := 27) (by decide) (rfl : collatzIter 20 66 = 20) (by rfl : collatzWithin 7 20 = true))
private theorem cw_long_67 : collatzWithin 120 67 = true :=
  collatzWithin_mono (f1 := 27) (by decide) (cw_step (k := 20) (f := 7) (fs := 27) (by decide) (rfl : collatzIter 20 67 = 20) (by rfl : collatzWithin 7 20 = true))
private theorem cw_long_71 : collatzWithin 120 71 = true :=
  collatzWithin_mono (f1 := 102) (by decide) (cw_step (k := 20) (f := 82) (fs := 102) (by decide) (rfl : collatzIter 20 71 = 700) (cw_step (k := 20) (f := 62) (fs := 82) (by decide) (rfl : collatzIter 20 700 = 1132) (cw_step (k := 20) (f := 42) (fs := 62) (by decide) (rfl : collatzIter 20 1132 = 1822) (cw_step (k := 20) (f := 22) (fs := 42) (by decide) (rfl : collatzIter 20 1822 = 488) (by rfl : collatzWithin 22 488 = true)))))
private theorem cw_long_73 : collatzWithin 120 73 = true :=
  collatzWithin_mono (f1 := 115) (by decide) (cw_step (k := 20) (f := 95) (fs := 115) (by decide) (rfl : collatzIter 20 73 = 121) (cw_step (k := 20) (f := 75) (fs := 95) (by decide) (rfl : collatzIter 20 121 = 1186) (cw_step (k := 20) (f := 55) (fs := 75) (by decide) (rfl : collatzIter 20 1186 = 319) (cw_step (k := 20) (f := 35) (fs := 55) (by decide) (rfl : collatzIter 20 319 = 3077) (cw_step (k := 20) (f := 15) (fs := 35) (by decide) (rfl : collatzIter 20 3077 = 23) (by rfl : collatzWithin 15 23 = true))))))
private theorem cw_long_78 : collatzWithin 120 78 = true :=
  collatzWithin_mono (f1 := 35) (by decide) (cw_step (k := 20) (f := 15) (fs := 35) (by decide) (rfl : collatzIter 20 78 = 22) (by rfl : collatzWithin 15 22 = true))
private theorem cw_long_79 : collatzWithin 120 79 = true :=
  collatzWithin_mono (f1 := 35) (by decide) (cw_step (k := 20) (f := 15) (fs := 35) (by decide) (rfl : collatzIter 20 79 = 22) (by rfl : collatzWithin 15 22 = true))
private theorem cw_long_82 : collatzWithin 120 82 = true :=
  collatzWithin_mono (f1 := 110) (by decide) (cw_step (k := 20) (f := 90) (fs := 110) (by decide) (rfl : collatzIter 20 82 = 137) (cw_step (k := 20) (f := 70) (fs := 90) (by decide) (rfl : collatzIter 20 137 = 1336) (cw_step (k := 20) (f := 50) (fs := 70) (by decide) (rfl : collatzIter 20 1336 = 2158) (cw_step (k := 20) (f := 30) (fs := 50) (by decide) (rfl : collatzIter 20 2158 = 577) (cw_step (k := 20) (f := 10) (fs := 30) (by decide) (rfl : collatzIter 20 577 = 160) (by rfl : collatzWithin 10 160 = true))))))
private theorem cw_long_83 : collatzWithin 120 83 = true :=
  collatzWithin_mono (f1 := 110) (by decide) (cw_step (k := 20) (f := 90) (fs := 110) (by decide) (rfl : collatzIter 20 83 = 137) (cw_step (k := 20) (f := 70) (fs := 90) (by decide) (rfl : collatzIter 20 137 = 1336) (cw_step (k := 20) (f := 50) (fs := 70) (by decide) (rfl : collatzIter 20 1336 = 2158) (cw_step (k := 20) (f := 30) (fs := 50) (by decide) (rfl : collatzIter 20 2158 = 577) (cw_step (k := 20) (f := 10) (fs := 30) (by decide) (rfl : collatzIter 20 577 = 160) (by rfl : collatzWithin 10 160 = true))))))
private theorem cw_long_86 : collatzWithin 120 86 = true :=
  collatzWithin_mono (f1 := 30) (by decide) (cw_step (k := 20) (f := 10) (fs := 30) (by decide) (rfl : collatzIter 20 86 = 26) (by rfl : collatzWithin 10 26 = true))
private theorem cw_long_87 : collatzWithin 120 87 = true :=
  collatzWithin_mono (f1 := 30) (by decide) (cw_step (k := 20) (f := 10) (fs := 30) (by decide) (rfl : collatzIter 20 87 = 26) (by rfl : collatzWithin 10 26 = true))
private theorem cw_long_89 : collatzWithin 120 89 = true :=
  collatzWithin_mono (f1 := 30) (by decide) (cw_step (k := 20) (f := 10) (fs := 30) (by decide) (rfl : collatzIter 20 89 = 26) (by rfl : collatzWithin 10 26 = true))
private theorem cw_long_91 : collatzWithin 120 91 = true :=
  collatzWithin_mono (f1 := 92) (by decide) (cw_step (k := 20) (f := 72) (fs := 92) (by decide) (rfl : collatzIter 20 91 = 890) (cw_step (k := 20) (f := 52) (fs := 72) (by decide) (rfl : collatzIter 20 890 = 1438) (cw_step (k := 20) (f := 32) (fs := 52) (by decide) (rfl : collatzIter 20 1438 = 2308) (cw_step (k := 20) (f := 12) (fs := 32) (by decide) (rfl : collatzIter 20 2308 = 106) (by rfl : collatzWithin 12 106 = true)))))
private theorem cw_long_94 : collatzWithin 120 94 = true :=
  collatzWithin_mono (f1 := 105) (by decide) (cw_step (k := 20) (f := 85) (fs := 105) (by decide) (rfl : collatzIter 20 94 = 155) (cw_step (k := 20) (f := 65) (fs := 85) (by decide) (rfl : collatzIter 20 155 = 251) (cw_step (k := 20) (f := 45) (fs := 65) (by decide) (rfl : collatzIter 20 251 = 2429) (cw_step (k := 20) (f := 25) (fs := 45) (by decide) (rfl : collatzIter 20 2429 = 650) (by rfl : collatzWithin 25 650 = true)))))
private theorem cw_long_95 : collatzWithin 120 95 = true :=
  collatzWithin_mono (f1 := 105) (by decide) (cw_step (k := 20) (f := 85) (fs := 105) (by decide) (rfl : collatzIter 20 95 = 155) (cw_step (k := 20) (f := 65) (fs := 85) (by decide) (rfl : collatzIter 20 155 = 251) (cw_step (k := 20) (f := 45) (fs := 65) (by decide) (rfl : collatzIter 20 251 = 2429) (cw_step (k := 20) (f := 25) (fs := 45) (by decide) (rfl : collatzIter 20 2429 = 650) (by rfl : collatzWithin 25 650 = true)))))
private theorem cw_long_97 : collatzWithin 120 97 = true :=
  collatzWithin_mono (f1 := 118) (by decide) (cw_step (k := 20) (f := 98) (fs := 118) (by decide) (rfl : collatzIter 20 97 = 161) (cw_step (k := 20) (f := 78) (fs := 98) (by decide) (rfl : collatzIter 20 161 = 263) (cw_step (k := 20) (f := 58) (fs := 78) (by decide) (rfl : collatzIter 20 263 = 425) (cw_step (k := 20) (f := 38) (fs := 58) (by decide) (rfl : collatzIter 20 425 = 4102) (cw_step (k := 20) (f := 18) (fs := 38) (by decide) (rfl : collatzIter 20 4102 = 184) (by rfl : collatzWithin 18 184 = true))))))

private theorem collatzWithin_120_of_le_100 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 100) :
    collatzWithin 120 n = true := by
  have hdisj : collatzWithin 25 n = true ∨ n ∈ longSmallSet := by
    by_cases c0 : n ≤ 10
    · exact checkShortBatch_sound cw_batch_1 n h1 (by omega)
    · by_cases c1 : n ≤ 20
      · exact checkShortBatch_sound cw_batch_11 n (by omega) (by omega)
      · by_cases c2 : n ≤ 30
        · exact checkShortBatch_sound cw_batch_21 n (by omega) (by omega)
        · by_cases c3 : n ≤ 40
          · exact checkShortBatch_sound cw_batch_31 n (by omega) (by omega)
          · by_cases c4 : n ≤ 50
            · exact checkShortBatch_sound cw_batch_41 n (by omega) (by omega)
            · by_cases c5 : n ≤ 60
              · exact checkShortBatch_sound cw_batch_51 n (by omega) (by omega)
              · by_cases c6 : n ≤ 70
                · exact checkShortBatch_sound cw_batch_61 n (by omega) (by omega)
                · by_cases c7 : n ≤ 80
                  · exact checkShortBatch_sound cw_batch_71 n (by omega) (by omega)
                  · by_cases c8 : n ≤ 90
                    · exact checkShortBatch_sound cw_batch_81 n (by omega) (by omega)
                    · exact checkShortBatch_sound cw_batch_91 n (by omega) (by omega)
  rcases hdisj with hs | hl
  · exact collatzWithin_mono (by decide) hs
  · simp only [longSmallSet, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cw_long_27
    · exact cw_long_31
    · exact cw_long_33
    · exact cw_long_39
    · exact cw_long_41
    · exact cw_long_43
    · exact cw_long_47
    · exact cw_long_54
    · exact cw_long_55
    · exact cw_long_57
    · exact cw_long_59
    · exact cw_long_62
    · exact cw_long_63
    · exact cw_long_65
    · exact cw_long_66
    · exact cw_long_67
    · exact cw_long_71
    · exact cw_long_73
    · exact cw_long_78
    · exact cw_long_79
    · exact cw_long_82
    · exact cw_long_83
    · exact cw_long_86
    · exact cw_long_87
    · exact cw_long_89
    · exact cw_long_91
    · exact cw_long_94
    · exact cw_long_95
    · exact cw_long_97

/-- All positive integers `1 ≤ n ≤ 100` reach `1` under at most `120` Collatz steps. -/
theorem reachesOne_le_100 : ∀ n, 1 ≤ n → n ≤ 100 → ReachesOne n :=
  fun n h1 h2 => collatzWithin_sound (collatzWithin_120_of_le_100 (n := n) h1 h2)

/-- For every `x ≤ 100`, `piOne x = x` (`100%` of `[1..x]` converges). -/
theorem piOne_eq_self_le_100 : ∀ x, x ≤ 100 → piOne x = x := by
  intro x hx
  unfold piOne
  rw [Finset.filter_true_of_mem (fun n hn => by
    simp only [Finset.mem_Icc] at hn
    exact reachesOne_le_100 n hn.1 (le_trans hn.2 hx))]
  simp

/-- Starting from `27`, `collatzIter` reaches `1` in exactly `111` total Collatz steps. -/
theorem collatzIter_111_27 : collatzIter 111 27 = 1 := by
  have h1 : collatzIter 15 27 = 242 := rfl
  have h2 : collatzIter 15 242 = 350 := rfl
  have h3 : collatzIter 15 350 = 502 := rfl
  have h4 : collatzIter 15 502 = 719 := rfl
  have h5 : collatzIter 15 719 = 6154 := rfl
  have h6 : collatzIter 15 6154 = 244 := rfl
  have h7 : collatzIter 15 244 = 10 := rfl
  have h8 : collatzIter 6 10 = 1 := rfl
  rw [show (111 : ℕ) = ((((((6 + 15) + 15) + 15) + 15) + 15) + 15) + 15 by decide,
    collatzIter_add, h1, collatzIter_add, h2, collatzIter_add, h3, collatzIter_add, h4,
    collatzIter_add, h5, collatzIter_add, h6, collatzIter_add, h7, h8]

/-- Computable bounded-fuel count `piOneWithin 120 100` equals `100`. -/
theorem piOneWithin_100_eq : piOneWithin 120 100 = 100 := by
  unfold piOneWithin
  rw [Finset.filter_true_of_mem (fun n hn => by
    simp only [Finset.mem_Icc] at hn
    exact collatzWithin_120_of_le_100 hn.1 hn.2)]
  simp

private theorem piOneMod_eq_card_mod_of_le_100 {M r x : ℕ} (hx : x ≤ 100) :
    piOneMod M r x = ((Finset.Icc 1 x).filter (fun n => n % M = r)).card := by
  unfold piOneMod
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hm, _⟩; exact ⟨⟨h1, h2⟩, hm⟩
  · rintro ⟨⟨h1, h2⟩, hm⟩; exact ⟨⟨h1, h2⟩, hm, reachesOne_le_100 n h1 (le_trans h2 hx)⟩

/-- Concrete `piOne` and `mod 3` residue-class counts at `x = 100`. -/
theorem piOne_three_mod_concrete :
    piOne 100 = 100 ∧
    piOneMod 3 0 100 = 33 ∧
    piOneMod 3 1 100 = 34 ∧
    piOneMod 3 2 100 = 33 ∧
    piOneMod 3 0 50 + piOneMod 9 7 75 ≤ piOneMod 3 0 100 := by
  have h100 : piOne 100 = 100 := piOne_eq_self_le_100 100 (le_refl 100)
  have hm0 : piOneMod 3 0 100 = 33 := by
    rw [piOneMod_eq_card_mod_of_le_100 (le_refl 100)]; decide
  have hm1 : piOneMod 3 1 100 = 34 := by
    rw [piOneMod_eq_card_mod_of_le_100 (le_refl 100)]; decide
  have hm2 : piOneMod 3 2 100 = 33 := by
    rw [piOneMod_eq_card_mod_of_le_100 (le_refl 100)]; decide
  have hineq : piOneMod 3 0 50 + piOneMod 9 7 75 ≤ piOneMod 3 0 100 := by
    simpa using piOneMod_three_zero_ineq 100
  exact ⟨h100, hm0, hm1, hm2, hineq⟩

/-- **Master Capstone Theorem**: Unconditionally certifies `π₁(x) ≥ c · x^γ` for
`γ ∈ {1/2, 3/5, 3/4, 4/5, 81/100}` (`K = 3, 6, 8, 9` up to `mod 19683`, `6561` states)
purely over `ℕ`/`ℚ` discrete Mellin transforms alongside exact small-`x` verification
(`π₁(x) = x` for `x ≤ 100`) and `3`-adic predecessor difference inequalities. -/
theorem krasikov_lagarias_pi_one_lower_bound_master :
    (∀ x, x ≤ 100 → piOne x = x) ∧
    (collatzIter 111 27 = 1 ∧ piOneWithin 120 100 = 100) ∧
    (∀ x, piOne (x / 2) + piOneMod 3 1 (3 * x / 4) ≤ piOne x) ∧
    (∀ k, 2 ≤ k → ∀ c q, 0 ≤ q →
      ∑ i ∈ Finset.range (3 ^ (k - 1)),
          c (next4Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊q / 4⌋₊
      + ∑ i ∈ Finset.range (3 ^ (k - 1)),
          (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 4 : ℚ) * q⌋₊ else 0)
      + ∑ i ∈ Finset.range (3 ^ (k - 1)),
          (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piOneMod (3 ^ k) (3 * i + 2) ⌊(3 / 2 : ℚ) * q⌋₊ else 0)
      ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piOneMod (3 ^ k) (3 * i + 2) ⌊q⌋₊) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 1 ≤ C * (piOne X) ^ 2) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne X) ^ 5) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 3 ≤ C * (piOne X) ^ 4) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 4 ≤ C * (piOne X) ^ 5) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 81 ≤ C * (piOne X) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (81 / 100 : ℝ) ≤ (piOne X : ℝ)) :=
  ⟨piOne_eq_self_le_100, ⟨collatzIter_111_27, piOneWithin_100_eq⟩,
    piOne_three_global_ineq,
    fun k hk c q hq => two_step_weighted_diff_ineq k hk c (q := q) hq,
    piOne_lower_bound_sqrt_nat,
    piOne_lower_bound_three_fifths_nat,
    piOne_lower_bound_three_fourths_nat,
    piOne_lower_bound_four_fifths_nat,
    piOne_lower_bound_eighty_one_hundredths_nat,
    piOne_lower_bound_eighty_one_hundredths_real⟩

end ExactSmallVerification


end
