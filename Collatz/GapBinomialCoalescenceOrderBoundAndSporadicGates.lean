module

public import Collatz.Basic
public import Collatz.Coalescence
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Gap Binomial Coalescence Decomposition, Universal `ord_a(2) + 1` Lower Bound, and Sporadic Gates

This module formalizes four clean pillars unifying gap coalescence decompositions, multiplicative
order obstructions, Ramanujan–Nagell / sporadic `o = 2` bridges, and gap-`2` inversions (`[EA1]`,
`[EB1]`, `[ED1]`, `[EE1]`, `[EF2]`, `[EG1]`):

1. **Exact Recursive & Binomial `c_k(n, n + 2^r)` Decomposition (`[ED1] + [EF2]`)**:
   - `coalGapCount a k d` and `coalGapProb a k d : ℚ` count `2`-adic AP coalescence classes
     `IsGapCoal a d k n` (equal compressed odd count and value at step `k`) for `(n, n + d)` under
     `compStepPlus a` (`a` odd).
   - **Exact 1-step parity split**: `coalGapCount a (k + 1) (2 * d) = coalGapCount a k d +
     coalGapCount a k (a * d)`, hence `coalGapProb a k 2 = (1 / 2) * (coalGapProb a (k - 1) 1 +
     coalGapProb a (k - 1) a)` (`1 ≤ k`), and for odd adjacent pairs `(2m + 1, 2m + 3)`
     `c_k^{odd} = coalGapProb a (k - 1) a = 2 * coalGapProb a k 2 - coalGapProb a (k - 1) 1`.
   - **Exact binomial expansion (`r ≤ k`, `a` odd)**:
     `coalGapProb a k (2 ^ r) = (1 / 2 ^ r) * ∑ j ∈ Finset.range (r + 1), C(r, j) * coalGapProb a (k - r) (a ^ j)`.
2. **Universal Algebraic Order Lower Bound `k_min(a) ≥ ord_a(2) + 1` (`[EA1]`)**:
   - From the exact invariant `2^k * T_a^k(x) = a^{o(k, x)} * x + evalCorrList a (compOddStepsPlus a k x)`
     and trajectory minimality, `coalesce_step_ge_ord2_add_one` proves for ALL odd `a ≥ 3` and ANY
     minimal coalescence time `k ≥ 1` of `(x, x + 1)` under `compStepPlus a`:
     `1 ≤ |t_o - t'_o| ≤ k - 1`, `(2 : ZMod a) ^ t_o = (2 : ZMod a) ^ t'_o`, and
     `orderOf (2 : ZMod a) + 1 ≤ k`.
   - Extending to arbitrary AP gaps `d ≥ 1` (`[EE1]`), `gap_ap_coalesce_step_ge_ord2_add_one` proves
     `orderOf (2 : ZMod a) + 1 ≤ k` for any minimal `IsGapCoal a d k x`.
3. **Ramanujan–Nagell `a = 91`, Sporadic `o = 2` Bridges (`21, 51, 91`), `a ∈ {5, 11}` Inversions, and `a = 3` Spectrum (`[EB1] + [EE1] + [EG1]`)**:
   - `ramanujan_nagell_91_sporadic_o2_bridge`: `(2 * 91 - 1)^2 + 7 = 2^15`, `91^2 - 91 + 2 = 2^13`,
     `ord_91(2) = 12`, and `∀ m, (compStepPlus 91)^[14] (m * 2^14 + 90) = (compStepPlus 91)^[14] (m * 2^14 + 91)` (`o = 2`, density `≥ 1 / 2^14`).
   - `sporadic_o2_twenty_one_and_fifty_one_bridges`: `a = 21` (`ord = 6, k = 8, r = 176`) and
     `a = 51` (`ord = 8, k = 11, r = 1184`).
   - `five_and_eleven_gap_inversion_witnesses`: `a = 5` (`gap = 5` at `k = 8, r = 230`, `gap = 2` at `k = 9, r = 399`,
     `c_{16}(5, 1) = 161/65536 < c_{16}(5, 2) = 416/65536`) and `a = 11` (`gap = 11` at `k = 14, r = 12520`,
     `gap = 2` at `k = 15, r = 11213`, `c_{16}(11, 1) = 0 < c_{16}(11, 2) = 2/65536`).
   - `three_pow_spectrum_k16`: exact `a = 3` `k = 16` counts across `3^j` (`j = 0..6`):
     `[25241, 9103, 4960, 2160, 605, 93, 11] / 65536`.
4. **Master Capstone**: `gap_binomial_coalescence_order_bound_and_sporadic_gates_master`.
-/

@[expose] public section

namespace GapBinomialCoalescenceOrderBoundAndSporadicGates

open scoped BigOperators

/-!
## §1. Exact Recursive & Binomial `c_k(n, n + 2^r)` Decomposition (`[ED1] + [EF2]`)
-/

section BinomialGapDecomposition

/-- Compressed `a*n + 1` map on `ℕ`. -/
def compStepPlus (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n + 1) / 2

/-- Number of odd steps visited during the first `k` compressed `a*n + 1` steps on `ℕ`. -/
def compOddCountPlus (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + compOddCountPlus a k (compStepPlus a n)

/-- Strictly increasing list of step indices `< k` where `(compStepPlus a)^[t] n` is odd. -/
def compOddStepsPlus (a : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n =>
    let rest := (compOddStepsPlus a k (compStepPlus a n)).map (· + 1)
    if n % 2 = 0 then rest else 0 :: rest

/-- `2`-adic `k`-step coalescence AP predicate for the gap pair `(n, n + d)` under `compStepPlus a`:
both compressed odd-step count and iterate value coincide at step `k`. -/
def IsGapCoal (a d k n : ℕ) : Prop :=
  compOddCountPlus a k n = compOddCountPlus a k (n + d) ∧
  (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + d)

instance (a d k n : ℕ) : Decidable (IsGapCoal a d k n) :=
  inferInstanceAs (Decidable (compOddCountPlus a k n = compOddCountPlus a k (n + d) ∧
    (compStepPlus a)^[k] n = (compStepPlus a)^[k] (n + d)))

/-- Exact count of `2`-adic AP residue classes `n < 2^k` where `(n, n + d)` coalesces in `k` steps
of `compStepPlus a`. -/
def coalGapCount (a k d : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun n => IsGapCoal a d k n)).card

/-- Exact rational `mod 2^k` coalescence probability `c_k(n, n + d)` under `compStepPlus a`. -/
def coalGapProb (a k d : ℕ) : ℚ :=
  (coalGapCount a k d : ℚ) / (2 ^ k : ℚ)

theorem compStepPlus_three_eq : compStepPlus 3 = compStep := rfl

theorem compStepPlus_eq_affCompStep {a : ℕ} (ha : a % 2 = 1) (n : ℕ) :
    (compStepPlus a n : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompStep (a : ℤ) 1 (n : ℤ) := by
  unfold compStepPlus ConsecutiveCoalescenceAndPhiIntegrality.affCompStep
  have hmod : ((n : ℤ) % 2 = 0) ↔ n % 2 = 0 := by omega
  by_cases hn : n % 2 = 0
  · simp only [hn, hmod.mpr hn, ↓reduceIte]; omega
  · simp only [hn, show ¬ ((n : ℤ) % 2 = 0) from fun h => hn (hmod.mp h), ↓reduceIte]
    have hodd : n % 2 = 1 := by omega
    have hev : (a * n + 1) % 2 = 0 := by
      have hm : (a * n) % 2 = 1 := by rw [Nat.mul_mod, ha, hodd]
      omega
    have hcast : (a : ℤ) * (n : ℤ) + 1 = ((a * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    omega

theorem compStepPlus_iter_eq_affCompIter {a : ℕ} (ha : a % 2 = 1) (k n : ℕ) :
    (((compStepPlus a)^[k] n : ℕ) : ℤ) =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 k (n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ConsecutiveCoalescenceAndPhiIntegrality.affCompIter,
      ih (compStepPlus a n), compStepPlus_eq_affCompStep ha n]

theorem compOddCountPlus_eq_affCompOddCount {a : ℕ} (ha : a % 2 = 1) (k n : ℕ) :
    compOddCountPlus a k n =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 k (n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compOddCountPlus, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount]
    have hmod : ((n : ℤ) % 2 = 0) ↔ n % 2 = 0 := by omega
    by_cases hn : n % 2 = 0
    · simp only [hn, hmod.mpr hn, ↓reduceIte, zero_add]
      rw [ih (compStepPlus a n), compStepPlus_eq_affCompStep ha n]
    · simp only [hn, show ¬ ((n : ℤ) % 2 = 0) from fun h => hn (hmod.mp h), ↓reduceIte]
      rw [ih (compStepPlus a n), compStepPlus_eq_affCompStep ha n]

theorem compOddStepsPlus_eq_affCompOddSteps {a : ℕ} (ha : a % 2 = 1) (k n : ℕ) :
    compOddStepsPlus a k n =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps (a : ℤ) 1 k (n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compOddStepsPlus, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps]
    have hmod : ((n : ℤ) % 2 = 0) ↔ n % 2 = 0 := by omega
    rw [ih (compStepPlus a n), compStepPlus_eq_affCompStep ha n]
    by_cases hn : n % 2 = 0
    · simp only [hn, hmod.mpr hn, ↓reduceIte]
    · simp only [hn, show ¬ ((n : ℤ) % 2 = 0) from fun h => hn (hmod.mp h), ↓reduceIte]

theorem compOddStepsPlus_length (a k n : ℕ) :
    (compOddStepsPlus a k n).length = compOddCountPlus a k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [compOddStepsPlus, compOddCountPlus]
    by_cases hn : n % 2 = 0 <;> simp [hn, ih, add_comm]

theorem compOddCountPlus_succ_right (a k n : ℕ) :
    compOddCountPlus a (k + 1) n =
      compOddCountPlus a k n + (if ((compStepPlus a)^[k] n) % 2 = 0 then 0 else 1) := by
  induction k generalizing n with
  | zero => simp only [compOddCountPlus, Function.iterate_zero_apply, add_zero, zero_add]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change (if n % 2 = 0 then 0 else 1) + compOddCountPlus a (k + 1) (compStepPlus a n) =
      (if n % 2 = 0 then 0 else 1) + compOddCountPlus a k (compStepPlus a n) +
        (if ((compStepPlus a)^[k] (compStepPlus a n)) % 2 = 0 then 0 else 1)
    rw [ih (compStepPlus a n)]
    omega

theorem compOddCountPlus_add (a m n k : ℕ) :
    compOddCountPlus a (m + n) k =
      compOddCountPlus a n k + compOddCountPlus a m ((compStepPlus a)^[n] k) := by
  induction n generalizing k with
  | zero => simp only [compOddCountPlus, Function.iterate_zero_apply, add_zero, zero_add]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, Function.iterate_succ_apply]
    simp only [compOddCountPlus]
    rw [ih (compStepPlus a k)]
    omega

theorem compOddCountPlus_add_two_pow_mul {a : ℕ} (ha : a % 2 = 1) (k n m : ℕ) :
    compOddCountPlus a k (n + 2 ^ k * m) = compOddCountPlus a k n := by
  rw [compOddCountPlus_eq_affCompOddCount ha, compOddCountPlus_eq_affCompOddCount ha]
  have hcast : ((n + 2 ^ k * m : ℕ) : ℤ) = (n : ℤ) + (2 : ℤ) ^ k * (m : ℤ) := by push_cast; ring
  rw [hcast, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul]

theorem compStepPlus_iter_add_two_pow_mul {a : ℕ} (ha : a % 2 = 1) (k n m : ℕ) :
    (compStepPlus a)^[k] (n + 2 ^ k * m) =
      (compStepPlus a)^[k] n + a ^ compOddCountPlus a k n * m := by
  apply Int.natCast_inj.mp
  have hcast : ((n + 2 ^ k * m : ℕ) : ℤ) = (n : ℤ) + (2 : ℤ) ^ k * (m : ℤ) := by push_cast; ring
  rw [compStepPlus_iter_eq_affCompIter ha, hcast,
    ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul,
    ← compStepPlus_iter_eq_affCompIter ha, ← compOddCountPlus_eq_affCompOddCount ha]
  push_cast; ring

theorem isGapCoal_add_two_pow_mul {a : ℕ} (ha : a % 2 = 1) (d k n m : ℕ) :
    IsGapCoal a d k (n + 2 ^ k * m) ↔ IsGapCoal a d k n := by
  unfold IsGapCoal
  have hrew : n + 2 ^ k * m + d = (n + d) + 2 ^ k * m := by ring
  rw [hrew, compOddCountPlus_add_two_pow_mul ha, compOddCountPlus_add_two_pow_mul ha,
    compStepPlus_iter_add_two_pow_mul ha, compStepPlus_iter_add_two_pow_mul ha]
  constructor <;> rintro ⟨ho, hv⟩
  · rw [ho] at hv; exact ⟨ho, add_right_cancel hv⟩
  · rw [ho, hv]; exact ⟨rfl, rfl⟩

theorem isGapCoal_mod {a : ℕ} (ha : a % 2 = 1) (d k n : ℕ) :
    IsGapCoal a d k (n % 2 ^ k) ↔ IsGapCoal a d k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact (isGapCoal_add_two_pow_mul ha d k (n % 2 ^ k) (n / 2 ^ k)).symm

theorem isGapCoal_mono {a d : ℕ} {t k n : ℕ} (htk : t ≤ k) (h : IsGapCoal a d t n) :
    IsGapCoal a d k n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le htk
  unfold IsGapCoal at h ⊢
  rw [add_comm t r, compOddCountPlus_add, compOddCountPlus_add,
    Function.iterate_add_apply, Function.iterate_add_apply, h.1, h.2]
  exact ⟨rfl, rfl⟩

theorem coalGapCount_one_eq_coalPairCount {a : ℕ} (ha : a % 2 = 1) (k : ℕ) :
    coalGapCount a k 1 = ConsecutiveCoalescenceAndPhiIntegrality.coalPairCount (a : ℤ) 1 k := by
  unfold coalGapCount ConsecutiveCoalescenceAndPhiIntegrality.coalPairCount
  refine Finset.card_bij (fun n _ => n) ?_ (fun _ _ _ _ h => h) ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hgap := hn.2
    unfold IsGapCoal at hgap
    unfold ConsecutiveCoalescenceAndPhiIntegrality.IsAffCoalescingPair
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [← h1, ← compOddCountPlus_eq_affCompOddCount ha, ← compOddCountPlus_eq_affCompOddCount ha,
      hgap.1, ← compStepPlus_iter_eq_affCompIter ha, ← compStepPlus_iter_eq_affCompIter ha,
      hgap.2]
    exact ⟨rfl, rfl⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨n, ⟨hn.1, ?_⟩, rfl⟩
    have haff := hn.2
    unfold ConsecutiveCoalescenceAndPhiIntegrality.IsAffCoalescingPair at haff
    unfold IsGapCoal
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [← h1] at haff
    refine ⟨?_, ?_⟩
    · rw [compOddCountPlus_eq_affCompOddCount ha, compOddCountPlus_eq_affCompOddCount ha]
      exact haff.1
    · apply Int.natCast_inj.mp
      rw [compStepPlus_iter_eq_affCompIter ha, compStepPlus_iter_eq_affCompIter ha]
      exact haff.2

theorem lowerNatDensity_ge_of_coalGapProb {a : ℕ} (ha : a % 2 = 1) (k d : ℕ) :
    (coalGapProb a k d : ℝ) ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus a)^[t] n = (compStepPlus a)^[t] (n + d)) := by
  let R : Finset ℕ := (Finset.range (2 ^ k)).filter (fun r => IsGapCoal a d k r)
  have hdens := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ => ∃ t : ℕ, (compStepPlus a)^[t] n = (compStepPlus a)^[t] (n + d))
    (Nat.one_le_pow k 2 (by norm_num)) R
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1) 0
    fun m _ r hr => by
      have hgap : IsGapCoal a d k r := (Finset.mem_filter.mp hr).2
      have hrew : 2 ^ k * m + r = r + 2 ^ k * m := by ring
      rw [hrew]
      have hgap' : IsGapCoal a d k (r + 2 ^ k * m) :=
        (isGapCoal_add_two_pow_mul ha d k r m).mpr hgap
      exact ⟨k, hgap'.2⟩
  have hcast : ((coalGapProb a k d : ℚ) : ℝ) = (R.card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    unfold coalGapProb coalGapCount
    push_cast
    rfl
  rw [hcast]
  exact hdens

private theorem local_card_filter_range_two_pow_succ (m : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range (2 ^ (m + 1))).filter P).card =
      ((Finset.range (2 ^ m)).filter (fun q => P (2 * q))).card +
      ((Finset.range (2 ^ m)).filter (fun q => P (2 * q + 1))).card := by
  rw [pow_succ', two_mul]
  have hev_disj :
      Disjoint ((Finset.range (2 ^ m)).image (fun q => 2 * q))
               ((Finset.range (2 ^ m)).image (fun q => 2 * q + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨q1, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q2, _, h2⟩
    omega
  have hunion :
      Finset.range (2 ^ m + 2 ^ m) =
        (Finset.range (2 ^ m)).image (fun q => 2 * q) ∪
        (Finset.range (2 ^ m)).image (fun q => 2 * q + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · left; exact ⟨x / 2, by omega, by omega⟩
      · right; exact ⟨x / 2, by omega, by omega⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hev_disj)]
  congr 1
  · rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ (fun x y h => by omega)
  · rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ (fun x y h => by omega)

private theorem isGapCoal_even_step (a d k q : ℕ) :
    IsGapCoal a (2 * d) (k + 1) (2 * q) ↔ IsGapCoal a d k q := by
  unfold IsGapCoal
  have hev1 : compStepPlus a (2 * q) = q := by
    unfold compStepPlus; simp [Nat.mul_mod_right]
  have h2qd : 2 * q + 2 * d = 2 * (q + d) := by ring
  have hev2 : compStepPlus a (2 * (q + d)) = q + d := by
    unfold compStepPlus; simp [Nat.mul_mod_right]
  simp only [compOddCountPlus, Function.iterate_succ_apply, Nat.mul_mod_right, ↓reduceIte,
    zero_add, hev1, h2qd, hev2]

private theorem isGapCoal_odd_step {a : ℕ} (ha : a % 2 = 1) (d k q : ℕ) :
    IsGapCoal a (2 * d) (k + 1) (2 * q + 1) ↔
      IsGapCoal a (a * d) k (a * q + (a + 1) / 2) := by
  unfold IsGapCoal
  have hodd1 : (2 * q + 1) % 2 ≠ 0 := by omega
  have hodd2 : (2 * q + 1 + 2 * d) % 2 ≠ 0 := by omega
  have hst1 : compStepPlus a (2 * q + 1) = a * q + (a + 1) / 2 := by
    unfold compStepPlus
    simp only [hodd1, ↓reduceIte]
    have ha1 : a = 2 * (a / 2) + 1 := by omega
    have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
    have hnum : a * (2 * q + 1) + 1 = 2 * (a * q + (a + 1) / 2) := by
      calc a * (2 * q + 1) + 1 = 2 * a * q + a + 1 := by ring
        _ = 2 * a * q + (2 * (a / 2) + 1) + 1 := by nth_rw 2 [ha1]
        _ = 2 * (a * q + (a / 2 + 1)) := by ring
        _ = 2 * (a * q + (a + 1) / 2) := by rw [hdiv]
    rw [hnum, Nat.mul_div_right _ (by norm_num)]
  have hst2 : compStepPlus a (2 * q + 1 + 2 * d) = a * q + (a + 1) / 2 + a * d := by
    rw [show 2 * q + 1 + 2 * d = 2 * (q + d) + 1 by ring]
    unfold compStepPlus
    have hodd3 : (2 * (q + d) + 1) % 2 ≠ 0 := by omega
    simp only [hodd3, ↓reduceIte]
    have ha1 : a = 2 * (a / 2) + 1 := by omega
    have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
    have hnum : a * (2 * (q + d) + 1) + 1 = 2 * (a * q + (a + 1) / 2 + a * d) := by
      calc a * (2 * (q + d) + 1) + 1 = 2 * a * q + 2 * a * d + a + 1 := by ring
        _ = 2 * a * q + 2 * a * d + (2 * (a / 2) + 1) + 1 := by nth_rw 3 [ha1]
        _ = 2 * (a * q + (a / 2 + 1) + a * d) := by ring
        _ = 2 * (a * q + (a + 1) / 2 + a * d) := by rw [hdiv]
    rw [hnum, Nat.mul_div_right _ (by norm_num)]
  simp only [compOddCountPlus, Function.iterate_succ_apply, hodd1, hodd2, ↓reduceIte,
    hst1, hst2, Nat.add_left_cancel_iff]

private theorem affine_mod_pow_two_bij {a : ℕ} (ha : a % 2 = 1) (k c : ℕ) :
    ∀ x ∈ Finset.range (2 ^ k),
      (a * x + c) % 2 ^ k ∈ Finset.range (2 ^ k) ∧
      (∀ y ∈ Finset.range (2 ^ k), (a * x + c) % 2 ^ k = (a * y + c) % 2 ^ k → x = y) ∧
      ∀ b ∈ Finset.range (2 ^ k), ∃ q ∈ Finset.range (2 ^ k), (a * q + c) % 2 ^ k = b := by
  let f : ℕ → ℕ := fun q => (a * q + c) % 2 ^ k
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  have hcop : Nat.Coprime a (2 ^ k) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)).pow_right k
  let u : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime a hcop
  have hu_val : (u : ZMod (2 ^ k)) = (a : ZMod (2 ^ k)) := ZMod.coe_unitOfCoprime a hcop
  have hinj : Set.InjOn f (Finset.range (2 ^ k)) := by
    intro q1 hq1 q2 hq2 heq
    dsimp only [f] at heq
    have hq1_lt : q1 < 2 ^ k := Finset.mem_range.mp hq1
    have hq2_lt : q2 < 2 ^ k := Finset.mem_range.mp hq2
    have hz : ((a * q1 + c : ℕ) : ZMod (2 ^ k)) = ((a * q2 + c : ℕ) : ZMod (2 ^ k)) := by
      rw [← ZMod.natCast_mod (a * q1 + c) (2 ^ k), ← ZMod.natCast_mod (a * q2 + c) (2 ^ k), heq]
    have hz1 : (u : ZMod (2 ^ k)) * (q1 : ZMod (2 ^ k)) + (c : ZMod (2 ^ k)) =
        (u : ZMod (2 ^ k)) * (q2 : ZMod (2 ^ k)) + (c : ZMod (2 ^ k)) := by
      simpa only [Nat.cast_add, Nat.cast_mul, hu_val] using hz
    have hz2 : (u : ZMod (2 ^ k)) * (q1 : ZMod (2 ^ k)) =
        (u : ZMod (2 ^ k)) * (q2 : ZMod (2 ^ k)) := add_right_cancel hz1
    have hz3 : (q1 : ZMod (2 ^ k)) = (q2 : ZMod (2 ^ k)) := by
      have hmul := congrArg (fun t => ((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * t) hz2
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul
    have hval := congrArg ZMod.val hz3
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq1_lt, Nat.mod_eq_of_lt hq2_lt] at hval
  have hsub : (Finset.range (2 ^ k)).image f ⊆ Finset.range (2 ^ k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos k))
  have himg : (Finset.range (2 ^ k)).image f = Finset.range (2 ^ k) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  intro x hx
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos k)), fun y hy heq => hinj hx hy heq, ?_⟩
  intro b hb
  rw [← himg] at hb
  exact Finset.mem_image.mp hb

/-- **Exact `1`-Step Parity Split for `coalGapCount` (`[ED1]`)**:
For every odd `a : ℕ`, horizon `k : ℕ`, and gap `d : ℕ`:
`coalGapCount a (k + 1) (2 * d) = coalGapCount a k d + coalGapCount a k (a * d)`. -/
theorem coalGapCount_two_mul {a : ℕ} (ha : a % 2 = 1) (k d : ℕ) :
    coalGapCount a (k + 1) (2 * d) = coalGapCount a k d + coalGapCount a k (a * d) := by
  unfold coalGapCount
  rw [local_card_filter_range_two_pow_succ]
  congr 1
  · apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter, isGapCoal_even_step]
  · have hbij := affine_mod_pow_two_bij ha k ((a + 1) / 2)
    refine Finset.card_bij (fun q _ => (a * q + (a + 1) / 2) % 2 ^ k) ?_ ?_ ?_
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      rw [Finset.mem_filter]
      refine ⟨(hbij q hq'.1).1, ?_⟩
      rw [isGapCoal_mod ha]
      exact (isGapCoal_odd_step ha d k q).mp hq'.2
    · intro q1 hq1 q2 hq2 heq
      exact (hbij q1 (Finset.mem_filter.mp hq1).1).2.1 q2 (Finset.mem_filter.mp hq2).1 heq
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      have ⟨q, hq_rng, hq_eq⟩ := (hbij 0 (Finset.mem_range.mpr (Nat.two_pow_pos k))).2.2 b hb'.1
      refine ⟨q, Finset.mem_filter.mpr ⟨hq_rng, ?_⟩, hq_eq⟩
      rw [isGapCoal_odd_step ha d k q, ← isGapCoal_mod ha (a * d) k (a * q + (a + 1) / 2), hq_eq]
      exact hb'.2

/-- **Exact `1`-Step `(n, n + 2)` Decomposition (`[ED1]`)**:
For every odd `a : ℕ` and horizon `k ≥ 1`:
`coalGapProb a k 2 = (1 / 2) * (coalGapProb a (k - 1) 1 + coalGapProb a (k - 1) a)`. -/
theorem coalGapProb_two_eq {a : ℕ} (ha : a % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    coalGapProb a k 2 = (1 / 2 : ℚ) * (coalGapProb a (k - 1) 1 + coalGapProb a (k - 1) a) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  unfold coalGapProb
  have hcnt : coalGapCount a (k' + 1) 2 = coalGapCount a k' 1 + coalGapCount a k' a := by
    simpa only [mul_one] using coalGapCount_two_mul ha k' 1
  rw [hcnt, pow_succ']
  push_cast
  ring

/-- **Exact Odd-Pair `(2m + 1, 2m + 3)` Inversion Density Identity (`[ED1]`)**:
For every odd `a : ℕ` and `k ≥ 1`, the exact `mod 2^(k-1)` density of odd-index pairs
`(2m + 1, 2m + 3)` coalescing in `k` steps of `compStepPlus a` equals `coalGapProb a (k - 1) a`
`= 2 * coalGapProb a k 2 - coalGapProb a (k - 1) 1`. -/
theorem coalGapProb_odd_pair_eq {a : ℕ} (ha : a % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (((Finset.range (2 ^ (k - 1))).filter (fun m => IsGapCoal a 2 k (2 * m + 1))).card : ℚ) /
        (2 ^ (k - 1) : ℚ) = coalGapProb a (k - 1) a ∧
    coalGapProb a (k - 1) a = 2 * coalGapProb a k 2 - coalGapProb a (k - 1) 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hcard :
      ((Finset.range (2 ^ k')).filter (fun m => IsGapCoal a 2 (k' + 1) (2 * m + 1))).card =
        coalGapCount a k' a := by
    have hsplit := local_card_filter_range_two_pow_succ k' (fun n => IsGapCoal a 2 (k' + 1) n)
    have hev : ((Finset.range (2 ^ k')).filter (fun q => IsGapCoal a 2 (k' + 1) (2 * q))).card =
        coalGapCount a k' 1 := by
      unfold coalGapCount
      congr 1; ext q
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => by simpa only [mul_one] using isGapCoal_even_step a 1 k' q
    have htot : ((Finset.range (2 ^ (k' + 1))).filter (fun n => IsGapCoal a 2 (k' + 1) n)).card =
        coalGapCount a k' 1 + coalGapCount a k' a := by
      simpa only [coalGapCount, mul_one] using coalGapCount_two_mul ha k' 1
    omega
  have hprob : coalGapProb a (k' + 1) 2 =
      (1 / 2 : ℚ) * (coalGapProb a k' 1 + coalGapProb a k' a) := by
    simpa only [Nat.add_sub_cancel] using coalGapProb_two_eq ha (by omega : 1 ≤ k' + 1)
  refine ⟨?_, by linarith⟩
  rw [hcard]; rfl

/-- **Exact Binomial `coalGapCount` Expansion (`[EF2]`)**:
For every odd `a : ℕ`, `r ≤ k`, and gap `d : ℕ`:
`coalGapCount a k (2 ^ r * d) = ∑ j ∈ Finset.range (r + 1), Nat.choose r j * coalGapCount a (k - r) (a ^ j * d)`. -/
theorem coalGapCount_pow_two_mul {a : ℕ} (ha : a % 2 = 1) :
    ∀ (r k d : ℕ), r ≤ k →
      coalGapCount a k (2 ^ r * d) =
        ∑ j ∈ Finset.range (r + 1), Nat.choose r j * coalGapCount a (k - r) (a ^ j * d) := by
  intro r
  induction r with
  | zero =>
    intro k d _
    simp
  | succ r ih =>
    intro k d hrk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have hrk' : r ≤ k' := by omega
    have hsub_eq : k' - r = k' + 1 - (r + 1) := by omega
    rw [pow_succ', mul_assoc, coalGapCount_two_mul ha k' (2 ^ r * d)]
    rw [show a * (2 ^ r * d) = 2 ^ r * (a * d) by ring]
    rw [ih k' d hrk', ih k' (a * d) hrk']
    let c : ℕ → ℕ := fun j => coalGapCount a (k' + 1 - (r + 1)) (a ^ j * d)
    have hc_rew1 : (∑ j ∈ Finset.range (r + 1),
        Nat.choose r j * coalGapCount a (k' - r) (a ^ j * d)) =
        ∑ j ∈ Finset.range (r + 1), Nat.choose r j * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]; rw [hsub_eq]
    have hc_rew2 : (∑ j ∈ Finset.range (r + 1),
        Nat.choose r j * coalGapCount a (k' - r) (a ^ j * (a * d))) =
        ∑ j ∈ Finset.range (r + 1), Nat.choose r j * c (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]; rw [hsub_eq, show a ^ j * (a * d) = a ^ (j + 1) * d by rw [pow_succ']; ring]
    have hgoal_rew : (∑ j ∈ Finset.range (r + 2),
        Nat.choose (r + 1) j * coalGapCount a (k' + 1 - (r + 1)) (a ^ j * d)) =
        ∑ j ∈ Finset.range (r + 2), Nat.choose (r + 1) j * c j := rfl
    rw [hc_rew1, hc_rew2, hgoal_rew]
    rw [Finset.sum_range_succ' (fun j => Nat.choose r j * c j) r,
      Finset.sum_range_succ (fun j => Nat.choose r j * c (j + 1)) r]
    rw [Finset.sum_range_succ' (fun j => Nat.choose (r + 1) j * c j) (r + 1)]
    rw [Finset.sum_range_succ (fun j => Nat.choose (r + 1) (j + 1) * c (j + 1)) r]
    simp only [Nat.choose_zero_right, Nat.choose_self]
    have hmid :
        (∑ j ∈ Finset.range r, Nat.choose r (j + 1) * c (j + 1)) +
          ∑ j ∈ Finset.range r, Nat.choose r j * c (j + 1) =
        ∑ j ∈ Finset.range r, Nat.choose (r + 1) (j + 1) * c (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, add_comm (Nat.choose r (j + 1)) (Nat.choose r j), Nat.choose_succ_succ]
    linarith

/-- **Exact Binomial Gap Coalescence Theorem (`coalGapProb_pow_two_binomial`, `[EF2]`)**:
For EVERY odd `a : ℕ` and `r ≤ k`:
`coalGapProb a k (2 ^ r) = (1 / 2 ^ r) * ∑ j ∈ Finset.range (r + 1), C(r, j) * coalGapProb a (k - r) (a ^ j)`. -/
theorem coalGapProb_pow_two_binomial {a : ℕ} (ha : a % 2 = 1) {r k : ℕ} (hrk : r ≤ k) :
    coalGapProb a k (2 ^ r) =
      (1 / (2 : ℚ) ^ r) *
        ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℚ) * coalGapProb a (k - r) (a ^ j) := by
  unfold coalGapProb
  have hcnt := coalGapCount_pow_two_mul ha r k 1 hrk
  simp only [mul_one] at hcnt
  rw [hcnt]
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ r * (2 : ℚ) ^ (k - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrk]
  have hne_r : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hne_kr : (2 : ℚ) ^ (k - r) ≠ 0 := by positivity
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpow]
  field_simp

/-- Explicit `[EF2]` `r = 2` (`n, n + 4`) and `r = 3` (`n, n + 8`) corollaries. -/
theorem coalGapProb_four_and_eight_eq {a : ℕ} (ha : a % 2 = 1) {k : ℕ} :
    (2 ≤ k → coalGapProb a k 4 =
      (1 / 4 : ℚ) * (coalGapProb a (k - 2) 1 + 2 * coalGapProb a (k - 2) a +
        coalGapProb a (k - 2) (a ^ 2))) ∧
    (3 ≤ k → coalGapProb a k 8 =
      (1 / 8 : ℚ) * (coalGapProb a (k - 3) 1 + 3 * coalGapProb a (k - 3) a +
        3 * coalGapProb a (k - 3) (a ^ 2) + coalGapProb a (k - 3) (a ^ 3))) := by
  refine ⟨fun hk2 => ?_, fun hk3 => ?_⟩
  · have h := coalGapProb_pow_two_binomial ha hk2
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  · have h := coalGapProb_pow_two_binomial ha hk3
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

end BinomialGapDecomposition

/-!
## §2. Universal Algebraic Proof `k_min(a) ≥ ord_a(2) + 1` (`[EA1]`)
-/

section UniversalOrderLowerBound

/-- Multiplicative order `ord_a(2) := orderOf (2 : ZMod a)`. -/
noncomputable def ord2Mod (a : ℕ) : ℕ :=
  orderOf (2 : ZMod a)

/-- Exact `2^k * T_a^k(n)` trajectory formula over `ℤ` for odd `a : ℕ`. -/
theorem two_pow_mul_compStepPlus_iter {a : ℕ} (ha : a % 2 = 1) (k n : ℕ) :
    (2 : ℤ) ^ k * ((compStepPlus a)^[k] n : ℤ) =
      (a : ℤ) ^ (compOddCountPlus a k n) * (n : ℤ) +
        ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList (a : ℤ) (compOddStepsPlus a k n) := by
  rw [compStepPlus_iter_eq_affCompIter ha, compOddCountPlus_eq_affCompOddCount ha,
    compOddStepsPlus_eq_affCompOddSteps ha]
  simpa only [one_mul] using
    ConsecutiveCoalescenceAndPhiIntegrality.two_pow_mul_affCompIter
      (by omega : (a : ℤ) % 2 = 1) (by norm_num : (1 : ℤ) % 2 = 1) k (n : ℤ)

private theorem evalCorrList_nonneg {a : ℤ} (ha : 0 ≤ a) :
    ∀ L : List ℕ, 0 ≤ ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList a L
  | [] => le_rfl
  | i :: rest =>
    add_nonneg (mul_nonneg (pow_nonneg ha _) (by positivity)) (evalCorrList_nonneg ha rest)

private theorem evalCorrList_cast_zmod (a : ℕ) :
    ∀ (L : List ℕ) (hne : L ≠ []),
      (ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList (a : ℤ) L : ZMod a) =
        (2 : ZMod a) ^ (L.getLast hne) := by
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _
    cases rest with
    | nil =>
      simp [ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList]
    | cons j rest' =>
      have hne' : j :: rest' ≠ [] := by simp
      unfold ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList
      have hp0 : (0 : ZMod a) ^ (j :: rest').length = 0 := zero_pow (by simp)
      rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, hp0,
        zero_mul, zero_add, ih hne', List.getLast_cons hne']

private theorem compOddStepsPlus_eq_nil_iff (a k n : ℕ) :
    compOddStepsPlus a k n = [] ↔ compOddCountPlus a k n = 0 := by
  rw [← List.length_eq_zero_iff, compOddStepsPlus_length]

private theorem compOddStepsPlus_getLast_of_succ (a : ℕ) :
    ∀ (k n : ℕ),
      (∀ hne : compOddStepsPlus a (k + 1) n ≠ [],
        (((compStepPlus a)^[k] n) % 2 = 1 → (compOddStepsPlus a (k + 1) n).getLast hne = k) ∧
        (((compStepPlus a)^[k] n) % 2 = 0 → (compOddStepsPlus a (k + 1) n).getLast hne < k)) ∧
      (((compStepPlus a)^[k] n) % 2 = 1 → compOddStepsPlus a (k + 1) n ≠ []) := by
  intro k
  induction k with
  | zero =>
    intro n
    refine ⟨fun hne => ⟨fun hn => ?_, fun hn => ?_⟩, fun hn => ?_⟩
    · simp only [Function.iterate_zero_apply] at hn
      have hno : n % 2 ≠ 0 := by omega
      simp [compOddStepsPlus, hno]
    · simp only [Function.iterate_zero_apply] at hn
      simp [compOddStepsPlus, hn] at hne
    · simp only [Function.iterate_zero_apply] at hn
      have hno : n % 2 ≠ 0 := by omega
      simp [compOddStepsPlus, hno]
  | succ k' ih =>
    intro n
    rcases ih (compStepPlus a n) with ⟨ih1, ih2⟩
    let rest := compOddStepsPlus a (k' + 1) (compStepPlus a n)
    have hit : (compStepPlus a)^[k' + 1] n = (compStepPlus a)^[k'] (compStepPlus a n) :=
      Function.iterate_succ_apply _ _ _
    have hL_def : compOddStepsPlus a (k' + 2) n =
        if n % 2 = 0 then rest.map (· + 1) else 0 :: rest.map (· + 1) := rfl
    refine ⟨fun hne => ?_, fun hodd => ?_⟩
    · by_cases hrest : rest = []
      · have hev_step : ((compStepPlus a)^[k' + 1] n) % 2 = 0 := by
          rw [hit]
          have hnot : ((compStepPlus a)^[k'] (compStepPlus a n)) % 2 ≠ 1 := fun h1 => ih2 h1 hrest
          omega
        have hn_ne : n % 2 ≠ 0 := fun h0 => hne (by simp [hL_def, h0, hrest])
        have hlast0 : (compOddStepsPlus a (k' + 2) n).getLast hne = 0 := by
          have hL0 : compOddStepsPlus a (k' + 2) n = [0] := by simp [hL_def, hn_ne, hrest]
          simp [hL0]
        rw [hlast0]
        exact ⟨fun h1 => absurd h1 (by omega), fun _ => by omega⟩
      · have hmap_ne : rest.map (· + 1) ≠ [] := fun hm => hrest (List.map_eq_nil_iff.mp hm)
        have hlast_eq : (compOddStepsPlus a (k' + 2) n).getLast hne = rest.getLast hrest + 1 := by
          by_cases hn0 : n % 2 = 0
          · have hL_ev : compOddStepsPlus a (k' + 2) n = rest.map (· + 1) := by
              simp [hL_def, hn0]
            have h1 := List.getLast_map (f := (· + 1)) (l := rest) (h := hmap_ne)
            simpa only [hL_ev] using h1
          · have hL_od : compOddStepsPlus a (k' + 2) n = 0 :: rest.map (· + 1) := by
              simp [hL_def, hn0]
            have hcons : (0 :: rest.map (· + 1)).getLast (by simp) =
                (rest.map (· + 1)).getLast hmap_ne := List.getLast_cons hmap_ne
            have h1 := List.getLast_map (f := (· + 1)) (l := rest) (h := hmap_ne)
            simpa only [hL_od, h1] using hcons
        dsimp only [rest] at hlast_eq
        rcases ih1 hrest with ⟨ih_od, ih_ev⟩
        refine ⟨fun h1 => ?_, fun h0 => ?_⟩
        · rw [hit] at h1
          rw [hlast_eq, ih_od h1]
        · rw [hit] at h0
          rw [hlast_eq]
          have := ih_ev h0
          omega
    · rw [hit] at hodd
      have hrest : rest ≠ [] := ih2 hodd
      have hmap_ne : rest.map (· + 1) ≠ [] := fun hm => hrest (List.map_eq_nil_iff.mp hm)
      by_cases hn0 : n % 2 = 0
      · simp [hL_def, hn0, hmap_ne]
      · simp [hL_def, hn0]

private theorem compStepPlus_zero_iter (a k : ℕ) :
    (compStepPlus a)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [compStepPlus]

private theorem compStepPlus_pos_iter {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (k : ℕ) :
    1 ≤ (compStepPlus a)^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold compStepPlus
    by_cases h0 : n % 2 = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have : 2 ≤ a * n + 1 := by nlinarith
      omega

private theorem compOddCountPlus_pos_of_coal {a k x : ℕ} (ha : a % 2 = 1) (ha3 : 3 ≤ a)
    (hcoal : (compStepPlus a)^[k] x = (compStepPlus a)^[k] (x + 1)) :
    0 < compOddCountPlus a k x ∧ 0 < compOddCountPlus a k (x + 1) := by
  have hx1 : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    subst hx0
    have h0' : (compStepPlus a)^[k] 0 = 0 := compStepPlus_zero_iter a k
    have h1' : 1 ≤ (compStepPlus a)^[k] 1 := compStepPlus_pos_iter (by omega) (by omega) k
    rw [h0'] at hcoal
    simp only [zero_add] at hcoal
    omega
  have heqZ := congrArg (fun t : ℕ => (2 : ℤ) ^ k * (t : ℤ)) hcoal
  rw [two_pow_mul_compStepPlus_iter ha, two_pow_mul_compStepPlus_iter ha] at heqZ
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := by omega
  have hCx := evalCorrList_nonneg ha0 (compOddStepsPlus a k x)
  have hCy := evalCorrList_nonneg ha0 (compOddStepsPlus a k (x + 1))
  have hox : 0 < compOddCountPlus a k x := by
    by_contra h0
    have hox0 : compOddCountPlus a k x = 0 := by omega
    have hLx : compOddStepsPlus a k x = [] := (compOddStepsPlus_eq_nil_iff a k x).mpr hox0
    rw [hox0, hLx] at heqZ
    simp only [pow_zero, one_mul, ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, add_zero] at heqZ
    by_cases hoy0 : compOddCountPlus a k (x + 1) = 0
    · have hLy : compOddStepsPlus a k (x + 1) = [] := (compOddStepsPlus_eq_nil_iff a k (x + 1)).mpr hoy0
      rw [hoy0, hLy] at heqZ
      simp only [pow_zero, one_mul, ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, add_zero] at heqZ
      omega
    · have hoy1 : 1 ≤ compOddCountPlus a k (x + 1) := by omega
      have haoy : (3 : ℤ) ≤ (a : ℤ) ^ compOddCountPlus a k (x + 1) := by
        exact_mod_cast (by
          calc 3 ≤ a := ha3
            _ = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ compOddCountPlus a k (x + 1) := Nat.pow_le_pow_right (by omega) hoy1)
      have hmul := mul_le_mul_of_nonneg_right haoy (by omega : (0 : ℤ) ≤ ((x + 1 : ℕ) : ℤ))
      omega
  have hoy : 0 < compOddCountPlus a k (x + 1) := by
    by_contra h0
    have hoy0 : compOddCountPlus a k (x + 1) = 0 := by omega
    have hLy : compOddStepsPlus a k (x + 1) = [] := (compOddStepsPlus_eq_nil_iff a k (x + 1)).mpr hoy0
    rw [hoy0, hLy] at heqZ
    simp only [pow_zero, one_mul, ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, add_zero] at heqZ
    have haox : (3 : ℤ) ≤ (a : ℤ) ^ compOddCountPlus a k x := by
      exact_mod_cast (by
        calc 3 ≤ a := ha3
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ compOddCountPlus a k x := Nat.pow_le_pow_right (by omega) hox)
    have hmul := mul_le_mul_of_nonneg_right haox (by omega : (0 : ℤ) ≤ (x : ℤ))
    omega
  exact ⟨hox, hoy⟩

private theorem compStepPlus_parity_ne_of_eq {a : ℕ} (ha : a % 2 = 1)
    {u v : ℕ} (hne : u ≠ v) (heq : compStepPlus a u = compStepPlus a v) :
    u % 2 ≠ v % 2 := by
  intro hpar
  unfold compStepPlus at heq
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu
  · have hv : v % 2 = 0 := by omega
    simp only [hu, hv, ↓reduceIte] at heq
    omega
  · have hv : v % 2 = 1 := by omega
    have hu0 : u % 2 ≠ 0 := by omega
    have hv0 : v % 2 ≠ 0 := by omega
    simp only [hu0, hv0, ↓reduceIte] at heq
    have hau : (a * u + 1) % 2 = 0 := by
      have : (a * u) % 2 = 1 := by rw [Nat.mul_mod, ha, hu]
      omega
    have hav : (a * v + 1) % 2 = 0 := by
      have : (a * v) % 2 = 1 := by rw [Nat.mul_mod, ha, hv]
      omega
    have hmul_eq : a * u = a * v := by omega
    exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hmul_eq)

private theorem ord2_bound_from_zmod_steps {a k x y : ℕ}
    (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk1 : 1 ≤ k)
    (hox : 0 < compOddCountPlus a k x) (hoy : 0 < compOddCountPlus a k y)
    (hcoal : (compStepPlus a)^[k] x = (compStepPlus a)^[k] y)
    (hprev : (compStepPlus a)^[k - 1] x ≠ (compStepPlus a)^[k - 1] y) :
    ∃ (to_x to_y : ℕ),
      to_x ≠ to_y ∧ to_x ≤ k - 1 ∧ to_y ≤ k - 1 ∧
      (2 : ZMod a) ^ to_x = (2 : ZMod a) ^ to_y ∧
      1 ≤ Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ∧
      Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ≤ k - 1 ∧
      orderOf (2 : ZMod a) ∣ Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ∧
      orderOf (2 : ZMod a) + 1 ≤ k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [Nat.add_sub_cancel] at hprev ⊢
  have hnx : compOddStepsPlus a (k' + 1) x ≠ [] :=
    fun h => by have := (compOddStepsPlus_eq_nil_iff a (k' + 1) x).mp h; omega
  have hny : compOddStepsPlus a (k' + 1) y ≠ [] :=
    fun h => by have := (compOddStepsPlus_eq_nil_iff a (k' + 1) y).mp h; omega
  let to_x := (compOddStepsPlus a (k' + 1) x).getLast hnx
  let to_y := (compOddStepsPlus a (k' + 1) y).getLast hny
  have hlast_x := (compOddStepsPlus_getLast_of_succ a k' x).1 hnx
  have hlast_y := (compOddStepsPlus_getLast_of_succ a k' y).1 hny
  have hpar : ((compStepPlus a)^[k'] x) % 2 ≠ ((compStepPlus a)^[k'] y) % 2 := by
    apply compStepPlus_parity_ne_of_eq ha_odd hprev
    simpa only [Function.iterate_succ_apply'] using hcoal
  have hbounds : to_x ≠ to_y ∧ to_x ≤ k' ∧ to_y ≤ k' := by
    rcases Nat.mod_two_eq_zero_or_one ((compStepPlus a)^[k'] x) with hx0 | hx1
    · have hy1 : ((compStepPlus a)^[k'] y) % 2 = 1 := by omega
      have h1 := hlast_x.2 hx0
      have h2 := hlast_y.1 hy1
      dsimp only [to_x, to_y]
      omega
    · have hy0 : ((compStepPlus a)^[k'] y) % 2 = 0 := by omega
      have h1 := hlast_x.1 hx1
      have h2 := hlast_y.2 hy0
      dsimp only [to_x, to_y]
      omega
  have heqZ := congrArg (fun t : ℕ => (2 : ℤ) ^ (k' + 1) * (t : ℤ)) hcoal
  rw [two_pow_mul_compStepPlus_iter ha_odd, two_pow_mul_compStepPlus_iter ha_odd] at heqZ
  have hmodZ := congrArg (fun t : ℤ => (t : ZMod a)) heqZ
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self] at hmodZ
  have hpx0 : (0 : ZMod a) ^ compOddCountPlus a (k' + 1) x = 0 := zero_pow (by omega)
  have hpy0 : (0 : ZMod a) ^ compOddCountPlus a (k' + 1) y = 0 := zero_pow (by omega)
  rw [hpx0, zero_mul, zero_add, hpy0, zero_mul, zero_add,
    evalCorrList_cast_zmod a _ hnx, evalCorrList_cast_zmod a _ hny] at hmodZ
  have hpow2_eq : (2 : ZMod a) ^ to_x = (2 : ZMod a) ^ to_y := hmodZ
  let d_diff := Int.natAbs ((to_x : ℤ) - (to_y : ℤ))
  have hd_pos : 1 ≤ d_diff := by
    dsimp only [d_diff]; omega
  have hd_le : d_diff ≤ k' := by
    dsimp only [d_diff]; omega
  have : NeZero a := ⟨by omega⟩
  have hcop : Nat.Coprime 2 a := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha_odd)
  let u : (ZMod a)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val : (u : ZMod a) = (2 : ZMod a) := ZMod.coe_unitOfCoprime 2 hcop
  have hu_pow_eq : u ^ to_x = u ^ to_y := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu_val] using hpow2_eq
  have hu_diff : u ^ d_diff = 1 := by
    rcases le_or_gt to_x to_y with hxy | hyx
    · have hd_eq : to_y = to_x + d_diff := by dsimp only [d_diff]; omega
      rw [hd_eq, pow_add] at hu_pow_eq
      have hu' : u ^ to_x * u ^ d_diff = u ^ to_x * 1 := by rw [mul_one]; exact hu_pow_eq.symm
      exact mul_left_cancel hu'
    · have hd_eq : to_x = to_y + d_diff := by dsimp only [d_diff]; omega
      rw [hd_eq, pow_add] at hu_pow_eq
      have : u ^ to_y * u ^ d_diff = u ^ to_y * 1 := by rw [mul_one]; exact hu_pow_eq
      exact mul_left_cancel this
  have hord_eq : orderOf (2 : ZMod a) = orderOf u := by
    rw [← orderOf_units]; simp [hu_val]
  have hdvd : orderOf (2 : ZMod a) ∣ d_diff := by
    rw [hord_eq]
    exact orderOf_dvd_of_pow_eq_one hu_diff
  have hord_pos : 0 < orderOf (2 : ZMod a) := by
    rw [hord_eq]
    exact orderOf_pos u
  have hord_le : orderOf (2 : ZMod a) ≤ d_diff := Nat.le_of_dvd (by omega) hdvd
  refine ⟨to_x, to_y, hbounds.1, hbounds.2.1, hbounds.2.2, hpow2_eq,
    hd_pos, hd_le, hdvd, by omega⟩

/-- **Universal Algebraic Proof of `k_min(a) ≥ ord_a(2) + 1` (`[EA1]`)**:
For EVERY odd `a ≥ 3`, EVERY `x : ℕ`, and ANY minimal coalescence horizon `k ≥ 1` of `(x, x + 1)`
under `compStepPlus a` (`(compStepPlus a)^[k] x = (compStepPlus a)^[k] (x + 1)` and
`∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + 1)`), there exist distinct odd-step
indices `t_o, t'_o ≤ k - 1` satisfying `2^{t_o} = 2^{t'_o}` in `ZMod a`, `1 ≤ |t_o - t'_o| ≤ k - 1`,
`orderOf (2 : ZMod a) ∣ |t_o - t'_o|`, and therefore **`orderOf (2 : ZMod a) + 1 ≤ k`**. -/
theorem coalesce_step_ge_ord2_add_one {a k x : ℕ}
    (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hk1 : 1 ≤ k)
    (hcoal : (compStepPlus a)^[k] x = (compStepPlus a)^[k] (x + 1))
    (hmin : ∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + 1)) :
    ∃ (to_x to_y : ℕ),
      to_x ≠ to_y ∧ to_x ≤ k - 1 ∧ to_y ≤ k - 1 ∧
      (2 : ZMod a) ^ to_x = (2 : ZMod a) ^ to_y ∧
      1 ≤ Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ∧
      Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ≤ k - 1 ∧
      orderOf (2 : ZMod a) ∣ Int.natAbs ((to_x : ℤ) - (to_y : ℤ)) ∧
      orderOf (2 : ZMod a) + 1 ≤ k := by
  have ⟨hox, hoy⟩ := compOddCountPlus_pos_of_coal ha_odd ha3 hcoal
  have hprev := hmin (k - 1) (by omega)
  exact ord2_bound_from_zmod_steps ha_odd ha3 hk1 hox hoy hcoal hprev

/-- **General Gap-`d` AP Order Lower Bound (`gap_ap_coalesce_step_ge_ord2_add_one`, `[EE1]`)**:
For EVERY odd `a ≥ 3`, EVERY gap `d ≥ 1`, and ANY minimal `2`-adic AP coalescence horizon `k ≥ 1`
(`IsGapCoal a d k x` and `∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + d)`),
`orderOf (2 : ZMod a) + 1 ≤ k`. -/
theorem gap_ap_coalesce_step_ge_ord2_add_one {a d k x : ℕ}
    (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (hd1 : 1 ≤ d) (hk1 : 1 ≤ k)
    (hgap : IsGapCoal a d k x)
    (hmin : ∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + d)) :
    orderOf (2 : ZMod a) + 1 ≤ k := by
  have hox : 0 < compOddCountPlus a k x := by
    by_contra h0
    have hox0 : compOddCountPlus a k x = 0 := by omega
    have hoy0 : compOddCountPlus a k (x + d) = 0 := by rw [← hgap.1, hox0]
    have hLx : compOddStepsPlus a k x = [] := (compOddStepsPlus_eq_nil_iff a k x).mpr hox0
    have hLy : compOddStepsPlus a k (x + d) = [] := (compOddStepsPlus_eq_nil_iff a k (x + d)).mpr hoy0
    have heqZ := congrArg (fun t : ℕ => (2 : ℤ) ^ k * (t : ℤ)) hgap.2
    rw [two_pow_mul_compStepPlus_iter ha_odd, two_pow_mul_compStepPlus_iter ha_odd,
      hox0, hoy0, hLx, hLy] at heqZ
    simp only [pow_zero, one_mul, ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, add_zero] at heqZ
    omega
  have hoy : 0 < compOddCountPlus a k (x + d) := by rw [← hgap.1]; exact hox
  rcases ord2_bound_from_zmod_steps ha_odd ha3 hk1 hox hoy hgap.2 (hmin (k - 1) (by omega)) with
    ⟨_, _, _, _, _, _, _, _, _, hres⟩
  exact hres

end UniversalOrderLowerBound

/-!
## §3. Ramanujan–Nagell `91` Bridge, Sporadic `o = 2` Bridges, `a ∈ {5, 11}` Gap Inversions & `a = 3` Spectrum
-/

section SporadicBridgesAndGapInversions

/-- Pure-`ℕ` single-bit affine step `(o, p, v) ↦ (o', p', v')` where `p = a^o` and
`(v : ℤ) = affCompIter a 1 d (x : ℤ)`. -/
def fastGapStepNat (a o p v bit : ℕ) : ℕ × ℕ × ℕ :=
  let u := v + p * bit
  if u % 2 == 0 then (o, p, u / 2) else (o + 1, p * a, (a * u + 1) / 2)

/-- Zero-literal pure-`ℕ` pruned recursive counter for `coalGapCount a k gap`.
Prunes any branch where `|o1 - o2| > rem + 1` or `(a - 1) * |p2 * v1 - p1 * v2| ≥ 2^rem * p_min`,
giving exact equality `fastGapCoalCount a k 0 1 0 0 1 gap = coalGapCount a k gap` for all
odd `a ≥ 3` and all `gap : ℕ`. -/
def fastGapCoalCount (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, o1, p1, v1, o2, p2, v2 =>
    match o1 == o2 && v1 == v2 with
    | true => 2 ^ fuel
    | false =>
      match fuel with
      | 0 => 0
      | rem + 1 =>
        let diffO := match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2
        let lhs := p2 * v1
        let rhs := p1 * v2
        let okDiff := Nat.ble diffO (rem + 1)
        let okBound :=
          match Nat.ble rhs lhs with
          | true => Nat.ble ((a - 1) * (lhs - rhs) + 1) (2 ^ rem * p1)
          | false => Nat.ble ((a - 1) * (rhs - lhs) + 1) (2 ^ rem * p2)
        match okDiff && okBound with
        | true =>
          let s10 := fastGapStepNat a o1 p1 v1 0
          let s20 := fastGapStepNat a o2 p2 v2 0
          let s11 := fastGapStepNat a o1 p1 v1 1
          let s21 := fastGapStepNat a o2 p2 v2 1
          fastGapCoalCount a rem s10.1 s10.2.1 s10.2.2 s20.1 s20.2.1 s20.2.2 +
          fastGapCoalCount a rem s11.1 s11.2.1 s11.2.2 s21.1 s21.2.1 s21.2.2
        | false => 0

private theorem local_affCompStep_natCast (a x : ℕ) :
    ConsecutiveCoalescenceAndPhiIntegrality.affCompStep (a : ℤ) 1 (x : ℤ) =
      if x % 2 = 0 then ((x / 2 : ℕ) : ℤ) else (((a * x + 1) / 2 : ℕ) : ℤ) := by
  unfold ConsecutiveCoalescenceAndPhiIntegrality.affCompStep
  have hmod : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by omega
  by_cases hx : x % 2 = 0
  · simp only [hx, hmod.mpr hx, ↓reduceIte]; omega
  · simp only [hx, show ¬ ((x : ℤ) % 2 = 0) from fun h => hx (hmod.mp h), ↓reduceIte]
    have hcast : (a : ℤ) * (x : ℤ) + 1 = ((a * x + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]; omega

private theorem local_fastGapStepNat_inv {a : ℕ} {d x o p v bit : ℕ}
    (ho : o = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d (x : ℤ))
    (hp : p = a ^ o)
    (hv : (v : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ))
    (hbit : bit = 0 ∨ bit = 1) :
    let s := fastGapStepNat a o p v bit
    s.1 = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) ∧
    s.2.1 = a ^ s.1 ∧
    (s.2.2 : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 (d + 1) ((x + 2 ^ d * bit : ℕ) : ℤ) := by
  rcases hbit with rfl | rfl
  · simp only [fastGapStepNat, mul_zero, add_zero]
    by_cases hvm : v % 2 = 0
    · have hbeq : (v % 2 == 0) = true := beq_iff_eq.mpr hvm
      have hvmZ : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ) % 2 = 0 := by
        rw [← hv]; omega
      simp only [hbeq, ↓reduceIte]
      refine ⟨?_, hp, ?_⟩
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_succ_right]
        simp only [hvmZ, ↓reduceIte, add_zero, ho]
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_succ_right, ← hv,
          local_affCompStep_natCast]
        simp only [hvm, ↓reduceIte]
    · have hbeq : (v % 2 == 0) = false := beq_false_of_ne hvm
      have hvmZ : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ) % 2 ≠ 0 := by
        rw [← hv]; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_succ_right]
        simp only [hvmZ, ↓reduceIte, ho]
      · rw [hp]; ring
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_succ_right, ← hv,
          local_affCompStep_natCast]
        simp only [hvm, ↓reduceIte]
  · simp only [fastGapStepNat, mul_one]
    have hxZ : ((x + 2 ^ d : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * 1 := by push_cast; ring
    have hv_eq : ((v + p : ℕ) : ℤ) =
        ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul, ← ho, ← hv, hp]
      push_cast; ring
    have hod_eq : o =
        ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) := by
      rw [hxZ, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul, ← ho]
    by_cases hvm : (v + p) % 2 = 0
    · have hbeq : ((v + p) % 2 == 0) = true := beq_iff_eq.mpr hvm
      have hvmZ : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 = 0 := by
        rw [← hv_eq]; omega
      simp only [hbeq, ↓reduceIte]
      refine ⟨?_, hp, ?_⟩
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_succ_right]
        simp only [hvmZ, ↓reduceIte, add_zero, hod_eq]
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_succ_right, ← hv_eq,
          local_affCompStep_natCast]
        simp only [hvm, ↓reduceIte]
    · have hbeq : ((v + p) % 2 == 0) = false := beq_false_of_ne hvm
      have hvmZ : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + 2 ^ d : ℕ) : ℤ) % 2 ≠ 0 := by
        rw [← hv_eq]; omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_succ_right]
        simp only [hvmZ, ↓reduceIte, hod_eq]
      · rw [hp]; ring
      · rw [ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_succ_right, ← hv_eq,
          local_affCompStep_natCast]
        simp only [hvm, ↓reduceIte]

private theorem local_isGapCoal_lift_aff {a : ℤ} {gap d x : ℕ}
    (ho : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 d (x : ℤ) =
          ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 d ((x + gap : ℕ) : ℤ))
    (hv : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 d (x : ℤ) =
          ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 d ((x + gap : ℕ) : ℤ))
    (k q : ℕ) :
    ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 (d + k) ((x + 2 ^ d * q : ℕ) : ℤ) =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 (d + k) ((x + 2 ^ d * q + gap : ℕ) : ℤ) ∧
    ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 (d + k) ((x + 2 ^ d * q : ℕ) : ℤ) =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 (d + k) ((x + 2 ^ d * q + gap : ℕ) : ℤ) := by
  have hx0 : ((x + 2 ^ d * q : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by push_cast; ring
  have hx1 : ((x + 2 ^ d * q + gap : ℕ) : ℤ) = ((x + gap : ℕ) : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by
    push_cast; ring
  have h1 : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 d ((x + 2 ^ d * q : ℕ) : ℤ) =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a 1 d ((x + 2 ^ d * q + gap : ℕ) : ℤ) := by
    rw [hx0, hx1, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul, ho]
  have h2 : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 d ((x + 2 ^ d * q : ℕ) : ℤ) =
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter a 1 d ((x + 2 ^ d * q + gap : ℕ) : ℤ) := by
    rw [hx0, hx1, ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul, ho, hv]
  rw [show d + k = k + d by omega,
    ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add a 1 k d,
    ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add a 1 k d,
    ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add a 1 k d,
    ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add a 1 k d, h1, h2]
  exact ⟨rfl, rfl⟩

private theorem mem_affCompOddSteps_lt {a b : ℤ} (k : ℕ) (x : ℤ) :
    ∀ i ∈ ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps a b k x, i < k := by
  induction k generalizing x with
  | zero => simp [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps]
  | succ k ih =>
    intro i hi
    simp only [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps] at hi
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, List.mem_map] at hi
      rcases hi with ⟨j, hj, rfl⟩
      have := ih (ConsecutiveCoalescenceAndPhiIntegrality.affCompStep a b x) j hj; omega
    · simp only [hx, ↓reduceIte, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih (ConsecutiveCoalescenceAndPhiIntegrality.affCompStep a b x) j hj; omega

private theorem affCompOddCount_le (a b : ℤ) (k : ℕ) (x : ℤ) :
    ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount a b k x ≤ k := by
  induction k generalizing x with
  | zero => simp [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount]
  | succ k ih =>
    simp only [ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount]
    have := ih (ConsecutiveCoalescenceAndPhiIntegrality.affCompStep a b x)
    split_ifs <;> omega

private theorem evalCorrList_upper_bound {a m : ℕ} (ha : 2 ≤ a) (L : List ℕ)
    (hL : ∀ i ∈ L, i ≤ m) :
    ((a : ℤ) - 1) * ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList (a : ℤ) L <
      (2 : ℤ) ^ m * (a : ℤ) ^ L.length := by
  induction L with
  | nil =>
    simp only [ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, mul_zero,
      List.length_nil, pow_zero, mul_one]
    positivity
  | cons i rest ih =>
    simp only [ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList, List.length_cons]
    have hi : i ≤ m := hL i (by simp)
    have hrest : ∀ j ∈ rest, j ≤ m := fun j hj => hL j (by simp [hj])
    have ih' := ih hrest
    have hpow_a : (0 : ℤ) < (a : ℤ) ^ rest.length := by positivity
    have h2le : (2 : ℤ) ^ i ≤ (2 : ℤ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    have hmul : ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ i ≤
        ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ m :=
      mul_le_mul_of_nonneg_left h2le (mul_nonneg (by omega) hpow_a.le)
    have hrhs : ((a : ℤ) - 1) * (a : ℤ) ^ rest.length * (2 : ℤ) ^ m +
        (2 : ℤ) ^ m * (a : ℤ) ^ rest.length =
        (2 : ℤ) ^ m * (a : ℤ) ^ (rest.length + 1) := by
      rw [pow_succ']; ring
    rw [mul_add, ← mul_assoc]
    linarith

private theorem not_isGapCoal_of_pruned {a rem gap d x o1 p1 v1 o2 p2 v2 : ℕ}
    (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    (ho1 : o1 = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d (x : ℤ))
    (hp1 : p1 = a ^ o1)
    (hv1 : (v1 : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ))
    (ho2 : o2 = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + gap : ℕ) : ℤ))
    (hp2 : p2 = a ^ o2)
    (hv2 : (v2 : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + gap : ℕ) : ℤ))
    (hprune :
      Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1) = false ∨
      (match Nat.ble (p1 * v2) (p2 * v1) with
        | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
        | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2)) = false) :
    ∀ q : ℕ, ¬ IsGapCoal a gap (d + (rem + 1)) (x + 2 ^ d * q) := by
  intro q hgap
  have hx0_rew : ((x + 2 ^ d * q : ℕ) : ℤ) = (x : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by push_cast; ring
  have hx1_rew : ((x + 2 ^ d * q + gap : ℕ) : ℤ) = ((x + gap : ℕ) : ℤ) + (2 : ℤ) ^ d * (q : ℤ) := by
    push_cast; ring
  let y0 := ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + 2 ^ d * q : ℕ) : ℤ)
  let y1 := ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + 2 ^ d * q + gap : ℕ) : ℤ)
  have hy0_eq : y0 = (p1 : ℤ) * (q : ℤ) + (v1 : ℤ) := by
    dsimp only [y0]
    rw [hx0_rew, ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul,
      ← ho1, ← hv1, hp1]
    push_cast; ring
  have hy1_eq : y1 = (p2 : ℤ) * (q : ℤ) + (v2 : ℤ) := by
    dsimp only [y1]
    rw [hx1_rew, ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add_two_pow_mul,
      ← ho2, ← hv2, hp2]
    push_cast; ring
  have ho_d0 : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d * q : ℕ) : ℤ) = o1 := by
    rw [hx0_rew, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul, ← ho1]
  have ho_d1 : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + 2 ^ d * q + gap : ℕ) : ℤ) = o2 := by
    rw [hx1_rew, ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add_two_pow_mul, ← ho2]
  let s1 := ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 (rem + 1) y0
  let s2 := ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 (rem + 1) y1
  have hs1_le : s1 ≤ rem + 1 := affCompOddCount_le (a : ℤ) 1 (rem + 1) y0
  have hs2_le : s2 ≤ rem + 1 := affCompOddCount_le (a : ℤ) 1 (rem + 1) y1
  have hcoal_o : o1 + s1 = o2 + s2 := by
    have h1 : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q : ℕ) : ℤ) =
        ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q + gap : ℕ) : ℤ) := by
      rw [← compOddCountPlus_eq_affCompOddCount ha_odd, ← compOddCountPlus_eq_affCompOddCount ha_odd]
      exact hgap.1
    rw [show d + (rem + 1) = (rem + 1) + d by omega,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add (a : ℤ) 1 (rem + 1) d,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount_add (a : ℤ) 1 (rem + 1) d,
      ho_d0, ho_d1] at h1
    exact h1
  have hcoal_v :
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 (rem + 1) y0 =
        ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 (rem + 1) y1 := by
    have h2 : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q : ℕ) : ℤ) =
        ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 (d + (rem + 1)) ((x + 2 ^ d * q + gap : ℕ) : ℤ) := by
      rw [← compStepPlus_iter_eq_affCompIter ha_odd, ← compStepPlus_iter_eq_affCompIter ha_odd, hgap.2]
    rw [show d + (rem + 1) = (rem + 1) + d by omega,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add (a : ℤ) 1 (rem + 1) d,
      ConsecutiveCoalescenceAndPhiIntegrality.affCompIter_add (a : ℤ) 1 (rem + 1) d] at h2
    exact h2
  rcases hprune with hdo | hbd
  · by_cases hle : o1 ≤ o2
    · rw [Nat.ble_eq.mpr hle] at hdo
      have htr := Nat.ble_eq.mpr (show o2 - o1 ≤ rem + 1 by omega)
      rw [hdo] at htr; cases htr
    · have hfa : Nat.ble o1 o2 = false := by
        cases hx : Nat.ble o1 o2
        · rfl
        · exact absurd (Nat.ble_eq.mp hx) hle
      rw [hfa] at hdo
      have htr := Nat.ble_eq.mpr (show o1 - o2 ≤ rem + 1 by omega)
      rw [hdo] at htr; cases htr
  · have haZ_odd : (a : ℤ) % 2 = 1 := by exact_mod_cast ha_odd
    have haff0 := ConsecutiveCoalescenceAndPhiIntegrality.two_pow_mul_affCompIter
      (b := (1 : ℤ)) haZ_odd (by norm_num) (rem + 1) y0
    have haff1 := ConsecutiveCoalescenceAndPhiIntegrality.two_pow_mul_affCompIter
      (b := (1 : ℤ)) haZ_odd (by norm_num) (rem + 1) y1
    rw [hcoal_v] at haff0
    let L0 := ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps (a : ℤ) 1 (rem + 1) y0
    let L1 := ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps (a : ℤ) 1 (rem + 1) y1
    let C0 := ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList (a : ℤ) L0
    let C1 := ConsecutiveCoalescenceAndPhiIntegrality.evalCorrList (a : ℤ) L1
    have hL0_len : L0.length = s1 :=
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps_length (a : ℤ) 1 (rem + 1) y0
    have hL1_len : L1.length = s2 :=
      ConsecutiveCoalescenceAndPhiIntegrality.affCompOddSteps_length (a : ℤ) 1 (rem + 1) y1
    have hC0_nn : 0 ≤ C0 := evalCorrList_nonneg (by omega) L0
    have hC1_nn : 0 ≤ C1 := evalCorrList_nonneg (by omega) L1
    have hC0_ub : ((a : ℤ) - 1) * C0 < (2 : ℤ) ^ rem * (a : ℤ) ^ s1 := by
      rw [← hL0_len]
      exact evalCorrList_upper_bound (by omega) L0 fun i hi =>
        Nat.lt_succ_iff.mp (mem_affCompOddSteps_lt (rem + 1) y0 i hi)
    have hC1_ub : ((a : ℤ) - 1) * C1 < (2 : ℤ) ^ rem * (a : ℤ) ^ s2 := by
      rw [← hL1_len]
      exact evalCorrList_upper_bound (by omega) L1 fun i hi =>
        Nat.lt_succ_iff.mp (mem_affCompOddSteps_lt (rem + 1) y1 i hi)
    have hpow_o : (a : ℤ) ^ s1 * (p1 : ℤ) = (a : ℤ) ^ s2 * (p2 : ℤ) := by
      rw [hp1, hp2]; push_cast
      rw [← pow_add, ← pow_add, add_comm s1 o1, add_comm s2 o2, hcoal_o]
    have hdiff_v : (a : ℤ) ^ s1 * (v1 : ℤ) + C0 = (a : ℤ) ^ s2 * (v2 : ℤ) + C1 := by
      have hmul_eq : (a : ℤ) ^ s1 * y0 + 1 * C0 = (a : ℤ) ^ s2 * y1 + 1 * C1 := by
        linarith [haff0, haff1]
      rw [one_mul, one_mul, hy0_eq, hy1_eq] at hmul_eq
      have hq : (a : ℤ) ^ s1 * ((p1 : ℤ) * (q : ℤ) + (v1 : ℤ)) + C0 =
          ((a : ℤ) ^ s1 * (p1 : ℤ)) * (q : ℤ) + ((a : ℤ) ^ s1 * (v1 : ℤ) + C0) := by ring
      have hq2 : (a : ℤ) ^ s2 * ((p2 : ℤ) * (q : ℤ) + (v2 : ℤ)) + C1 =
          ((a : ℤ) ^ s2 * (p2 : ℤ)) * (q : ℤ) + ((a : ℤ) ^ s2 * (v2 : ℤ) + C1) := by ring
      rw [hq, hq2, hpow_o] at hmul_eq
      exact add_left_cancel hmul_eq
    have hcross : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)) =
        (a : ℤ) ^ (o1 + s1) * (C1 - C0) := by
      have hp1Z : (p1 : ℤ) = (a : ℤ) ^ o1 := by rw [hp1]; push_cast; rfl
      have hp2Z : (p2 : ℤ) = (a : ℤ) ^ o2 := by rw [hp2]; push_cast; rfl
      have hdiff_sub : (a : ℤ) ^ s1 * (v1 : ℤ) - (a : ℤ) ^ s2 * (v2 : ℤ) = C1 - C0 := by
        linarith [hdiff_v]
      calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))
          = ((a : ℤ) ^ s2 * (p2 : ℤ)) * ((a : ℤ) ^ s1 * (v1 : ℤ)) -
            ((a : ℤ) ^ s1 * (p1 : ℤ)) * ((a : ℤ) ^ s2 * (v2 : ℤ)) := by ring
        _ = (a : ℤ) ^ (o1 + s1) * ((a : ℤ) ^ s1 * (v1 : ℤ) - (a : ℤ) ^ s2 * (v2 : ℤ)) := by
            rw [hp2Z, hp1Z, ← pow_add, ← pow_add, add_comm s2 o2, add_comm s1 o1, ← hcoal_o]; ring
        _ = (a : ℤ) ^ (o1 + s1) * (C1 - C0) := by rw [hdiff_sub]
    have hpos_s : (0 : ℤ) < (a : ℤ) ^ s1 * (a : ℤ) ^ s2 := by positivity
    cases hle : Nat.ble (p1 * v2) (p2 * v1)
    · rw [hle] at hbd
      have hltN : p2 * v1 < p1 * v2 := by
        by_contra hge
        have : Nat.ble (p1 * v2) (p2 * v1) = true := Nat.ble_eq.mpr (by omega)
        rw [hle] at this; cases this
      have hsub_le0 : ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) ≤
          (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) := by
        rw [show ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * (C0 - C1) by ring,
          show (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * C0 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hC1_nn])
          (mul_nonneg (by positivity) (by omega))
      have hmulZ : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p1 : ℤ) * (v2 : ℤ) - (p2 : ℤ) * (v1 : ℤ))) <
          (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p2 : ℤ)) := by
        calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p1 : ℤ) * (v2 : ℤ) - (p2 : ℤ) * (v1 : ℤ)))
            = ((a : ℤ) - 1) * (-((a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)))) := by ring
          _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C0 - C1)) := by rw [hcross]; ring
          _ ≤ (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C0) := hsub_le0
          _ < (a : ℤ) ^ (o1 + s1) * ((2 : ℤ) ^ rem * (a : ℤ) ^ s1) :=
              mul_lt_mul_of_pos_left hC0_ub (by positivity)
          _ = (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p2 : ℤ)) := by
              rw [hp2, hcoal_o]; push_cast; rw [← pow_add, add_comm o2 s2, pow_add]; ring
      have hcancel := lt_of_mul_lt_mul_left hmulZ hpos_s.le
      have hlt_nat : (a - 1) * (p1 * v2 - p2 * v1) < 2 ^ rem * p2 := by
        zify [show 1 ≤ a by omega, le_of_lt hltN]
        exact hcancel
      have htr := Nat.ble_eq.mpr hlt_nat
      dsimp only at hbd
      rw [hbd] at htr; cases htr
    · rw [hle] at hbd
      have hleN : p1 * v2 ≤ p2 * v1 := Nat.ble_eq.mp hle
      have hsub_le1 : ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) ≤
          (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) := by
        rw [show ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * (C1 - C0) by ring,
          show (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) =
            ((a : ℤ) ^ (o1 + s1) * ((a : ℤ) - 1)) * C1 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hC0_nn])
          (mul_nonneg (by positivity) (by omega))
      have hmulZ : (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))) <
          (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p1 : ℤ)) := by
        calc (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * (((a : ℤ) - 1) * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ)))
            = ((a : ℤ) - 1) * ((a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((p2 : ℤ) * (v1 : ℤ) - (p1 : ℤ) * (v2 : ℤ))) := by ring
          _ = ((a : ℤ) - 1) * ((a : ℤ) ^ (o1 + s1) * (C1 - C0)) := by rw [hcross]
          _ ≤ (a : ℤ) ^ (o1 + s1) * (((a : ℤ) - 1) * C1) := hsub_le1
          _ < (a : ℤ) ^ (o1 + s1) * ((2 : ℤ) ^ rem * (a : ℤ) ^ s2) :=
              mul_lt_mul_of_pos_left hC1_ub (by positivity)
          _ = (a : ℤ) ^ s1 * (a : ℤ) ^ s2 * ((2 : ℤ) ^ rem * (p1 : ℤ)) := by
              rw [hp1]; push_cast; rw [← pow_add, add_comm o1 s1, pow_add]; ring
      have hcancel := lt_of_mul_lt_mul_left hmulZ hpos_s.le
      have hlt_nat : (a - 1) * (p2 * v1 - p1 * v2) < 2 ^ rem * p1 := by
        zify [show 1 ≤ a by omega, hleN]
        exact hcancel
      have htr := Nat.ble_eq.mpr hlt_nat
      dsimp only at hbd
      rw [hbd] at htr; cases htr

/-- Exact soundness and completeness of `fastGapCoalCount` on any `(d, x)` subtree for gap `gap`. -/
theorem fastGapCoalCount_eq_card {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (gap : ℕ) :
    ∀ (rem d x o1 p1 v1 o2 p2 v2 : ℕ),
      o1 = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d (x : ℤ) →
      p1 = a ^ o1 →
      (v1 : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ) →
      o2 = ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + gap : ℕ) : ℤ) →
      p2 = a ^ o2 →
      (v2 : ℤ) = ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + gap : ℕ) : ℤ) →
      fastGapCoalCount a rem o1 p1 v1 o2 p2 v2 =
        ((Finset.range (2 ^ rem)).filter (fun q => IsGapCoal a gap (d + rem) (x + 2 ^ d * q))).card := by
  intro rem
  induction rem with
  | zero =>
    intro d x o1 p1 v1 o2 p2 v2 ho1 _ hv1 ho2 _ hv2
    unfold fastGapCoalCount
    simp only [pow_zero, add_zero, Finset.range_one]
    have hiff : (o1 == o2 && v1 == v2) = true ↔ IsGapCoal a gap d x := by
      unfold IsGapCoal
      simp only [Bool.and_eq_true, beq_iff_eq]
      have hveq : (compStepPlus a)^[d] x = (compStepPlus a)^[d] (x + gap) ↔
          ((compStepPlus a)^[d] x : ℤ) = ((compStepPlus a)^[d] (x + gap) : ℤ) :=
        Int.natCast_inj.symm
      rw [compOddCountPlus_eq_affCompOddCount ha_odd, compOddCountPlus_eq_affCompOddCount ha_odd,
        hveq, compStepPlus_iter_eq_affCompIter ha_odd, compStepPlus_iter_eq_affCompIter ha_odd,
        ← ho1, ← ho2, ← hv1, ← hv2, Int.natCast_inj]
    cases hhit : (o1 == o2 && v1 == v2)
    · dsimp only
      have hnc : ¬ IsGapCoal a gap d x := fun hc => by
        have := hiff.mpr hc; rw [hhit] at this; cases this
      simp [Finset.filter_singleton, hnc]
    · dsimp only
      have hc : IsGapCoal a gap d x := hiff.mp hhit
      simp [Finset.filter_singleton, hc]
  | succ rem ih =>
    intro d x o1 p1 v1 o2 p2 v2 ho1 hp1 hv1 ho2 hp2 hv2
    unfold fastGapCoalCount
    cases hhit : (o1 == o2 && v1 == v2)
    · dsimp only
      cases hkeep :
        (Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1) &&
          match Nat.ble (p1 * v2) (p2 * v1) with
          | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
          | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2))
      · dsimp only
        have hprune :
            Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1) = false ∨
            (match Nat.ble (p1 * v2) (p2 * v1) with
              | true => Nat.ble ((a - 1) * (p2 * v1 - p1 * v2) + 1) (2 ^ rem * p1)
              | false => Nat.ble ((a - 1) * (p1 * v2 - p2 * v1) + 1) (2 ^ rem * p2)) = false := by
          cases h1 : Nat.ble (match Nat.ble o1 o2 with | true => o2 - o1 | false => o1 - o2) (rem + 1)
          · exact Or.inl rfl
          · right; rw [h1] at hkeep; exact hkeep
        have hnone := not_isGapCoal_of_pruned ha3 ha_odd ho1 hp1 hv1 ho2 hp2 hv2 hprune
        symm; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ => hnone q)
      · dsimp only
        have s10 := local_fastGapStepNat_inv ho1 hp1 hv1 (Or.inl rfl)
        have s20 := local_fastGapStepNat_inv ho2 hp2 hv2 (Or.inl rfl)
        have s11 := local_fastGapStepNat_inv ho1 hp1 hv1 (Or.inr rfl)
        have s21 := local_fastGapStepNat_inv ho2 hp2 hv2 (Or.inr rfl)
        have hadd_gap : ((x + gap + 2 ^ d * 1 : ℕ) : ℤ) = ((x + 2 ^ d * 1 + gap : ℕ) : ℤ) := by
          push_cast; ring
        have hih_l := ih (d + 1) x
          (fastGapStepNat a o1 p1 v1 0).1 (fastGapStepNat a o1 p1 v1 0).2.1
          (fastGapStepNat a o1 p1 v1 0).2.2 (fastGapStepNat a o2 p2 v2 0).1
          (fastGapStepNat a o2 p2 v2 0).2.1 (fastGapStepNat a o2 p2 v2 0).2.2
          s10.1 s10.2.1 s10.2.2
          (by simpa only [mul_zero, add_zero] using s20.1) s20.2.1
          (by simpa only [mul_zero, add_zero] using s20.2.2)
        have hih_r := ih (d + 1) (x + 2 ^ d * 1)
          (fastGapStepNat a o1 p1 v1 1).1 (fastGapStepNat a o1 p1 v1 1).2.1
          (fastGapStepNat a o1 p1 v1 1).2.2 (fastGapStepNat a o2 p2 v2 1).1
          (fastGapStepNat a o2 p2 v2 1).2.1 (fastGapStepNat a o2 p2 v2 1).2.2
          s11.1 s11.2.1 s11.2.2
          (by rw [← hadd_gap]; exact s21.1) s21.2.1
          (by rw [← hadd_gap]; exact s21.2.2)
        rw [hih_l, hih_r, local_card_filter_range_two_pow_succ rem]
        congr 1
        · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
          have hs : d + 1 + rem = d + (rem + 1) := by omega
          have hx : x + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q) := by rw [pow_succ']; ring
          rw [hs, hx]
        · apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
          have hs : d + 1 + rem = d + (rem + 1) := by omega
          have hx : x + 2 ^ d * 1 + 2 ^ (d + 1) * q = x + 2 ^ d * (2 * q + 1) := by
            rw [pow_succ']; ring
          rw [hs, hx]
    · dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      have ho_eq : ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d (x : ℤ) =
          ConsecutiveCoalescenceAndPhiIntegrality.affCompOddCount (a : ℤ) 1 d ((x + gap : ℕ) : ℤ) := by
        rw [← ho1, ← ho2, hhit.1]
      have hv_eq : ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d (x : ℤ) =
          ConsecutiveCoalescenceAndPhiIntegrality.affCompIter (a : ℤ) 1 d ((x + gap : ℕ) : ℤ) := by
        rw [← hv1, ← hv2, hhit.2]
      have hall : ∀ q ∈ Finset.range (2 ^ (rem + 1)),
          IsGapCoal a gap (d + (rem + 1)) (x + 2 ^ d * q) := by
        intro q _
        have hl := local_isGapCoal_lift_aff ho_eq hv_eq (rem + 1) q
        unfold IsGapCoal
        rw [compOddCountPlus_eq_affCompOddCount ha_odd, compOddCountPlus_eq_affCompOddCount ha_odd]
        refine ⟨hl.1, Int.natCast_inj.mp ?_⟩
        rw [compStepPlus_iter_eq_affCompIter ha_odd, compStepPlus_iter_eq_affCompIter ha_odd]
        exact hl.2
      rw [Finset.filter_true_of_mem hall, Finset.card_range]

theorem coalGapCount_eq_fastGapCoalCount {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (k gap : ℕ) :
    coalGapCount a k gap = fastGapCoalCount a k 0 1 0 0 1 gap := by
  have h := fastGapCoalCount_eq_card ha3 ha_odd gap k 0 0 0 1 0 0 1 gap
    rfl (by simp) rfl rfl (by simp) (by simp only [zero_add]; rfl)
  simp only [zero_add, pow_zero, one_mul] at h
  exact h.symm

private theorem coalGapCount_eq_split2 {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (rem gap : ℕ) :
    coalGapCount a (rem + 2) gap =
      let s0 := fastGapStepNat a 0 1 0 0
      let g0 := fastGapStepNat a 0 1 gap 0
      let s1 := fastGapStepNat a 0 1 0 1
      let g1 := fastGapStepNat a 0 1 gap 1
      let s00 := fastGapStepNat a s0.1 s0.2.1 s0.2.2 0
      let g00 := fastGapStepNat a g0.1 g0.2.1 g0.2.2 0
      let s10 := fastGapStepNat a s0.1 s0.2.1 s0.2.2 1
      let g10 := fastGapStepNat a g0.1 g0.2.1 g0.2.2 1
      let s01 := fastGapStepNat a s1.1 s1.2.1 s1.2.2 0
      let g01 := fastGapStepNat a g1.1 g1.2.1 g1.2.2 0
      let s11 := fastGapStepNat a s1.1 s1.2.1 s1.2.2 1
      let g11 := fastGapStepNat a g1.1 g1.2.1 g1.2.2 1
      fastGapCoalCount a rem s00.1 s00.2.1 s00.2.2 g00.1 g00.2.1 g00.2.2 +
      fastGapCoalCount a rem s10.1 s10.2.1 s10.2.2 g10.1 g10.2.1 g10.2.2 +
      fastGapCoalCount a rem s01.1 s01.2.1 s01.2.2 g01.1 g01.2.1 g01.2.2 +
      fastGapCoalCount a rem s11.1 s11.2.1 s11.2.2 g11.1 g11.2.1 g11.2.2 := by
  have is0 := local_fastGapStepNat_inv (a := a) (d := 0) (x := 0) (o := 0) (p := 1) (v := 0)
    rfl (by simp) rfl (Or.inl rfl)
  have ig0 := local_fastGapStepNat_inv (a := a) (d := 0) (x := gap) (o := 0) (p := 1) (v := gap)
    rfl (by simp) rfl (Or.inl rfl)
  have is1 := local_fastGapStepNat_inv (a := a) (d := 0) (x := 0) (o := 0) (p := 1) (v := 0)
    rfl (by simp) rfl (Or.inr rfl)
  have ig1 := local_fastGapStepNat_inv (a := a) (d := 0) (x := gap) (o := 0) (p := 1) (v := gap)
    rfl (by simp) rfl (Or.inr rfl)
  simp only [pow_zero, one_mul, zero_add] at is0 ig0 is1 ig1
  have is00 := local_fastGapStepNat_inv is0.1 is0.2.1 is0.2.2 (Or.inl rfl)
  have ig00 := local_fastGapStepNat_inv ig0.1 ig0.2.1 ig0.2.2 (Or.inl rfl)
  have is10 := local_fastGapStepNat_inv is0.1 is0.2.1 is0.2.2 (Or.inr rfl)
  have ig10 := local_fastGapStepNat_inv ig0.1 ig0.2.1 ig0.2.2 (Or.inr rfl)
  have is01 := local_fastGapStepNat_inv is1.1 is1.2.1 is1.2.2 (Or.inl rfl)
  have ig01 := local_fastGapStepNat_inv ig1.1 ig1.2.1 ig1.2.2 (Or.inl rfl)
  have is11 := local_fastGapStepNat_inv is1.1 is1.2.1 is1.2.2 (Or.inr rfl)
  have ig11 := local_fastGapStepNat_inv ig1.1 ig1.2.1 ig1.2.2 (Or.inr rfl)
  have heq_sum :
      coalGapCount a (rem + 2) gap =
        ((Finset.range (2 ^ rem)).filter (fun q => IsGapCoal a gap (2 + rem) (0 + 4 * q))).card +
        ((Finset.range (2 ^ rem)).filter (fun q => IsGapCoal a gap (2 + rem) (2 + 4 * q))).card +
        ((Finset.range (2 ^ rem)).filter (fun q => IsGapCoal a gap (2 + rem) (1 + 4 * q))).card +
        ((Finset.range (2 ^ rem)).filter (fun q => IsGapCoal a gap (2 + rem) (3 + 4 * q))).card := by
    unfold coalGapCount
    rw [show rem + 2 = (rem + 1) + 1 by omega, local_card_filter_range_two_pow_succ (rem + 1),
      local_card_filter_range_two_pow_succ rem, local_card_filter_range_two_pow_succ rem]
    simp_rw [show ∀ n, 2 * (2 * n) + 1 = 1 + 4 * n from fun n => by omega,
      show ∀ n, 2 * (2 * n + 1) + 1 = 3 + 4 * n from fun n => by omega,
      show ∀ n, 2 * (2 * n) = 0 + 4 * n from fun n => by omega,
      show ∀ n, 2 * (2 * n + 1) = 2 + 4 * n from fun n => by omega,
      show rem + 1 + 1 = 2 + rem by omega]
    ring
  have c00 := fastGapCoalCount_eq_card ha3 ha_odd gap rem 2 0
    _ _ _ _ _ _
    (by rw [show (0 : ℕ) = 0 + 2 ^ 1 * 0 by omega]; exact is00.1) is00.2.1
    (by rw [show (0 : ℕ) = 0 + 2 ^ 1 * 0 by omega]; exact is00.2.2)
    (by rw [show (0 + gap : ℕ) = gap + 0 + 2 ^ 1 * 0 by omega]; exact ig00.1) ig00.2.1
    (by rw [show (0 + gap : ℕ) = gap + 0 + 2 ^ 1 * 0 by omega]; exact ig00.2.2)
  have c10 := fastGapCoalCount_eq_card ha3 ha_odd gap rem 2 2
    _ _ _ _ _ _
    (by rw [show (2 : ℕ) = 0 + 2 ^ 1 * 1 by omega]; exact is10.1) is10.2.1
    (by rw [show (2 : ℕ) = 0 + 2 ^ 1 * 1 by omega]; exact is10.2.2)
    (by rw [show (2 + gap : ℕ) = gap + 0 + 2 ^ 1 * 1 by omega]; exact ig10.1) ig10.2.1
    (by rw [show (2 + gap : ℕ) = gap + 0 + 2 ^ 1 * 1 by omega]; exact ig10.2.2)
  have c01 := fastGapCoalCount_eq_card ha3 ha_odd gap rem 2 1
    _ _ _ _ _ _
    (by rw [show (1 : ℕ) = 1 + 2 ^ 1 * 0 by omega]; exact is01.1) is01.2.1
    (by rw [show (1 : ℕ) = 1 + 2 ^ 1 * 0 by omega]; exact is01.2.2)
    (by rw [show (1 + gap : ℕ) = gap + 1 + 2 ^ 1 * 0 by omega]; exact ig01.1) ig01.2.1
    (by rw [show (1 + gap : ℕ) = gap + 1 + 2 ^ 1 * 0 by omega]; exact ig01.2.2)
  have c11 := fastGapCoalCount_eq_card ha3 ha_odd gap rem 2 3
    _ _ _ _ _ _
    (by rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by omega]; exact is11.1) is11.2.1
    (by rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by omega]; exact is11.2.2)
    (by rw [show (3 + gap : ℕ) = gap + 1 + 2 ^ 1 * 1 by omega]; exact ig11.1) ig11.2.1
    (by rw [show (3 + gap : ℕ) = gap + 1 + 2 ^ 1 * 1 by omega]; exact ig11.2.2)
  simp only [show (2 ^ 2 : ℕ) = 4 by norm_num] at c00 c10 c01 c11
  rw [heq_sum, ← c00, ← c10, ← c01, ← c11]

private theorem ord2Mod_eq_of_lt {a d : ℕ} (hd : 0 < d) (hpow : (2 : ZMod a) ^ d = 1)
    (hmin : ∀ m : ℕ, 0 < m → m < d → (2 : ZMod a) ^ m ≠ 1) :
    ord2Mod a = d := by
  unfold ord2Mod
  exact (orderOf_eq_iff hd).mpr ⟨hpow, fun m hm hpos => hmin m hpos hm⟩

private theorem ord2Mod_five : ord2Mod 5 = 4 := by
  apply ord2Mod_eq_of_lt (by norm_num) (by decide)
  intro m hm1 hm2; interval_cases m <;> decide

private theorem ord2Mod_eleven : ord2Mod 11 = 10 := by
  apply ord2Mod_eq_of_lt (by norm_num) (by decide)
  intro m hm1 hm2; interval_cases m <;> decide

private theorem ord2Mod_twenty_one : ord2Mod 21 = 6 := by
  apply ord2Mod_eq_of_lt (by norm_num) (by decide)
  intro m hm1 hm2; interval_cases m <;> decide

private theorem ord2Mod_fifty_one : ord2Mod 51 = 8 := by
  apply ord2Mod_eq_of_lt (by norm_num) (by decide)
  intro m hm1 hm2; interval_cases m <;> decide

private theorem ord2Mod_ninety_one : ord2Mod 91 = 12 := by
  apply ord2Mod_eq_of_lt (by norm_num) (by decide)
  intro m hm1 hm2; interval_cases m <;> decide

private theorem isGapCoal_all_m_of_base {a : ℕ} (ha : a % 2 = 1) {d k r : ℕ}
    (hbase : IsGapCoal a d k r) (m : ℕ) :
    IsGapCoal a d k (m * 2 ^ k + r) := by
  rw [show m * 2 ^ k + r = r + 2 ^ k * m by ring]
  exact (isGapCoal_add_two_pow_mul ha d k r m).mpr hbase

/-- **Ramanujan–Nagell `a = 91` Sporadic `o = 2` Coalescence Bridge (`[EA1] + [EB1]`)**:
Certifies `(2 * 91 - 1)^2 + 7 = 2^{15}` (`91^2 - 91 + 2 = 2^{13}`), `ord_91(2) = 12`, and the exact
minimal `k = 14` (`12 + 1 ≤ 14`) sporadic `o = 2` arithmetic progression `m * 2^{14} + 90` yielding
coalescence density `≥ 1 / 2^{14}` for `(n, n + 1)` under `compStepPlus 91`. -/
theorem ramanujan_nagell_91_sporadic_o2_bridge :
    ((2 * 91 - 1) ^ 2 + 7 = 2 ^ 15 ∧ 91 ^ 2 - 91 + 2 = 2 ^ 13) ∧
    ord2Mod 91 = 12 ∧
    (∀ m : ℕ,
      compOddCountPlus 91 14 (m * 2 ^ 14 + 90) = 2 ∧
      compOddCountPlus 91 14 (m * 2 ^ 14 + 91) = 2 ∧
      (compStepPlus 91)^[14] (m * 2 ^ 14 + 90) = (compStepPlus 91)^[14] (m * 2 ^ 14 + 91)) ∧
    (∀ j < 14, (compStepPlus 91)^[j] 90 ≠ (compStepPlus 91)^[j] 91) ∧
    ((1 : ℝ) / 2 ^ 14 ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 91)^[t] n = (compStepPlus 91)^[t] (n + 1))) := by
  have hbase : IsGapCoal 91 1 14 90 := ⟨by rfl, by rfl⟩
  have hod : compOddCountPlus 91 14 90 = 2 := by rfl
  have hmin : ∀ j < 14, (compStepPlus 91)^[j] 90 ≠ (compStepPlus 91)^[j] 91 := by
    intro j hj; interval_cases j <;> decide
  have hall : ∀ m : ℕ,
      compOddCountPlus 91 14 (m * 2 ^ 14 + 90) = 2 ∧
      compOddCountPlus 91 14 (m * 2 ^ 14 + 91) = 2 ∧
      (compStepPlus 91)^[14] (m * 2 ^ 14 + 90) = (compStepPlus 91)^[14] (m * 2 ^ 14 + 91) := by
    intro m
    have hg := isGapCoal_all_m_of_base (a := 91) (by norm_num) hbase m
    have hrew : m * 2 ^ 14 + 90 = 90 + 2 ^ 14 * m := by ring
    have hrew1 : m * 2 ^ 14 + 91 = (m * 2 ^ 14 + 90) + 1 := by ring
    have ho1 : compOddCountPlus 91 14 (m * 2 ^ 14 + 90) = 2 := by
      rw [hrew, compOddCountPlus_add_two_pow_mul (by norm_num), hod]
    refine ⟨ho1, ?_, ?_⟩
    · rw [hrew1, ← hg.1, ho1]
    · rw [hrew1]; exact hg.2
  have hdens := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ => ∃ t : ℕ, (compStepPlus 91)^[t] n = (compStepPlus 91)^[t] (n + 1))
    (Nat.one_le_pow 14 2 (by norm_num)) {90}
    (fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; norm_num) 0
    fun m _ r hr => by
      rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨14, by simpa only [mul_comm] using (hall m).2.2⟩
  have hdens' : (1 : ℝ) / 2 ^ 14 ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 91)^[t] n = (compStepPlus 91)^[t] (n + 1)) := by
    simpa only [Finset.card_singleton, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hdens
  exact ⟨⟨by norm_num, by norm_num⟩, ord2Mod_ninety_one, hall, hmin, hdens'⟩

/-- **Sporadic `o = 2` Coalescence Bridges for `a = 21` (`k = 8`) and `a = 51` (`k = 11`) (`[EA1] + [EB1]`)**:
Together with `ramanujan_nagell_91_sporadic_o2_bridge`, completes the `3` non-Mersenne sporadic `o = 2`
gates (`21 = (2^6 - 1)/3`, `51 = (2^8 - 1)/5`, `91`). -/
theorem sporadic_o2_twenty_one_and_fifty_one_bridges :
    (ord2Mod 21 = 6 ∧
      (∀ m : ℕ,
        compOddCountPlus 21 8 (m * 2 ^ 8 + 176) = 2 ∧
        compOddCountPlus 21 8 (m * 2 ^ 8 + 177) = 2 ∧
        (compStepPlus 21)^[8] (m * 2 ^ 8 + 176) = (compStepPlus 21)^[8] (m * 2 ^ 8 + 177)) ∧
      (∀ j < 8, (compStepPlus 21)^[j] 176 ≠ (compStepPlus 21)^[j] 177) ∧
      ((1 : ℝ) / 2 ^ 8 ≤
        lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 21)^[t] n = (compStepPlus 21)^[t] (n + 1)))) ∧
    (ord2Mod 51 = 8 ∧
      (∀ m : ℕ,
        compOddCountPlus 51 11 (m * 2 ^ 11 + 1184) = 2 ∧
        compOddCountPlus 51 11 (m * 2 ^ 11 + 1185) = 2 ∧
        (compStepPlus 51)^[11] (m * 2 ^ 11 + 1184) = (compStepPlus 51)^[11] (m * 2 ^ 11 + 1185)) ∧
      (∀ j < 11, (compStepPlus 51)^[j] 1184 ≠ (compStepPlus 51)^[j] 1185) ∧
      ((1 : ℝ) / 2 ^ 11 ≤
        lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 51)^[t] n = (compStepPlus 51)^[t] (n + 1)))) := by
  have hb21 : IsGapCoal 21 1 8 176 := ⟨by rfl, by rfl⟩
  have hod21 : compOddCountPlus 21 8 176 = 2 := by rfl
  have hm21 : ∀ j < 8, (compStepPlus 21)^[j] 176 ≠ (compStepPlus 21)^[j] 177 := by
    intro j hj; interval_cases j <;> decide
  have ha21 : ∀ m : ℕ,
      compOddCountPlus 21 8 (m * 2 ^ 8 + 176) = 2 ∧
      compOddCountPlus 21 8 (m * 2 ^ 8 + 177) = 2 ∧
      (compStepPlus 21)^[8] (m * 2 ^ 8 + 176) = (compStepPlus 21)^[8] (m * 2 ^ 8 + 177) := by
    intro m
    have hg := isGapCoal_all_m_of_base (a := 21) (by norm_num) hb21 m
    have hrew : m * 2 ^ 8 + 176 = 176 + 2 ^ 8 * m := by ring
    have hrew1 : m * 2 ^ 8 + 177 = (m * 2 ^ 8 + 176) + 1 := by ring
    have ho1 : compOddCountPlus 21 8 (m * 2 ^ 8 + 176) = 2 := by
      rw [hrew, compOddCountPlus_add_two_pow_mul (by norm_num), hod21]
    refine ⟨ho1, ?_, ?_⟩
    · rw [hrew1, ← hg.1, ho1]
    · rw [hrew1]; exact hg.2
  have hd21 := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ => ∃ t : ℕ, (compStepPlus 21)^[t] n = (compStepPlus 21)^[t] (n + 1))
    (Nat.one_le_pow 8 2 (by norm_num)) {176}
    (fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; norm_num) 0
    fun m _ r hr => by
      rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨8, by simpa only [mul_comm] using (ha21 m).2.2⟩
  have hd21' : (1 : ℝ) / 2 ^ 8 ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 21)^[t] n = (compStepPlus 21)^[t] (n + 1)) := by
    simpa only [Finset.card_singleton, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hd21
  have hb51 : IsGapCoal 51 1 11 1184 := ⟨by rfl, by rfl⟩
  have hod51 : compOddCountPlus 51 11 1184 = 2 := by rfl
  have hm51 : ∀ j < 11, (compStepPlus 51)^[j] 1184 ≠ (compStepPlus 51)^[j] 1185 := by
    intro j hj; interval_cases j <;> decide
  have ha51 : ∀ m : ℕ,
      compOddCountPlus 51 11 (m * 2 ^ 11 + 1184) = 2 ∧
      compOddCountPlus 51 11 (m * 2 ^ 11 + 1185) = 2 ∧
      (compStepPlus 51)^[11] (m * 2 ^ 11 + 1184) = (compStepPlus 51)^[11] (m * 2 ^ 11 + 1185) := by
    intro m
    have hg := isGapCoal_all_m_of_base (a := 51) (by norm_num) hb51 m
    have hrew : m * 2 ^ 11 + 1184 = 1184 + 2 ^ 11 * m := by ring
    have hrew1 : m * 2 ^ 11 + 1185 = (m * 2 ^ 11 + 1184) + 1 := by ring
    have ho1 : compOddCountPlus 51 11 (m * 2 ^ 11 + 1184) = 2 := by
      rw [hrew, compOddCountPlus_add_two_pow_mul (by norm_num), hod51]
    refine ⟨ho1, ?_, ?_⟩
    · rw [hrew1, ← hg.1, ho1]
    · rw [hrew1]; exact hg.2
  have hd51 := lowerNatDensity_ge_of_mod_set
    (P := fun n : ℕ => ∃ t : ℕ, (compStepPlus 51)^[t] n = (compStepPlus 51)^[t] (n + 1))
    (Nat.one_le_pow 11 2 (by norm_num)) {1184}
    (fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; norm_num) 0
    fun m _ r hr => by
      rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨11, by simpa only [mul_comm] using (ha51 m).2.2⟩
  have hd51' : (1 : ℝ) / 2 ^ 11 ≤
      lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 51)^[t] n = (compStepPlus 51)^[t] (n + 1)) := by
    simpa only [Finset.card_singleton, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hd51
  exact ⟨⟨ord2Mod_twenty_one, ha21, hm21, hd21'⟩, ⟨ord2Mod_fifty_one, ha51, hm51, hd51'⟩⟩

private theorem coalGapCount_5_15_1 : coalGapCount 5 15 1 = 70 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_5_15_5 : coalGapCount 5 15 5 = 346 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_5_16_1 : coalGapCount 5 16 1 = 161 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_5_16_4 : coalGapCount 5 16 4 = 366 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_5_16_5 : coalGapCount 5 16 5 = 712 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_11_15_1 : coalGapCount 11 15 1 = 0 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_11_15_11 : coalGapCount 11 15 11 = 2 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_11_16_1 : coalGapCount 11 16 1 = 0 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_11_16_11 : coalGapCount 11 16 11 = 4 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

/-- **Complete `a ∈ {5, 11}` Gap-`2 > 1` Inversion Witnesses & Exact `c_{16}` Counts (`[EE1] + [ED1]`)**:
- For **`a = 5`** (`ord_5(2) = 4`): shortest `gap = 5` AP `m * 256 + 230` (`k = 8, o = 2`) induces
  `gap = 2` AP `m * 512 + 399` (`k = 9, o = 3`), yielding strict inversion at `k = 16`:
  `coalGapProb 5 16 1 = 161 / 65536 < 416 / 65536 = coalGapProb 5 16 2` (`> 2×`!), along with
  `c_{15}(5, 1) = 70 / 32768`, `c_{15}(5, 5) = 346 / 32768`, `c_{16}(5, 4) = 366 / 65536`,
  `c_{16}(5, 5) = 712 / 65536`.
- For **`a = 11`** (`ord_{11}(2) = 10`): shortest `gap = 11` AP `m * 16384 + 12520` (`k = 14, o = 3`)
  induces `gap = 2` AP `m * 32768 + 11213` (`k = 15, o = 4`), yielding strict inversion at `k = 16`:
  `coalGapProb 11 16 1 = 0 < 2 / 65536 = coalGapProb 11 16 2`. -/
theorem five_and_eleven_gap_inversion_witnesses :
    (ord2Mod 5 = 4 ∧
      (∀ m : ℕ, IsGapCoal 5 5 8 (m * 256 + 230)) ∧
      (∀ j < 8, (compStepPlus 5)^[j] 230 ≠ (compStepPlus 5)^[j] (230 + 5)) ∧
      (∀ m : ℕ, IsGapCoal 5 2 9 (m * 512 + 399)) ∧
      (∀ j < 9, (compStepPlus 5)^[j] 399 ≠ (compStepPlus 5)^[j] (399 + 2)) ∧
      coalGapCount 5 15 1 = 70 ∧ coalGapCount 5 15 5 = 346 ∧
      coalGapCount 5 16 1 = 161 ∧ coalGapCount 5 16 2 = 416 ∧
      coalGapCount 5 16 4 = 366 ∧ coalGapCount 5 16 5 = 712 ∧
      coalGapProb 5 16 1 < coalGapProb 5 16 2 ∧
      2 * coalGapProb 5 16 1 < coalGapProb 5 16 2) ∧
    (ord2Mod 11 = 10 ∧
      (∀ m : ℕ, IsGapCoal 11 11 14 (m * 16384 + 12520)) ∧
      (∀ j < 14, (compStepPlus 11)^[j] 12520 ≠ (compStepPlus 11)^[j] (12520 + 11)) ∧
      (∀ m : ℕ, IsGapCoal 11 2 15 (m * 32768 + 11213)) ∧
      (∀ j < 15, (compStepPlus 11)^[j] 11213 ≠ (compStepPlus 11)^[j] (11213 + 2)) ∧
      coalGapCount 11 15 1 = 0 ∧ coalGapCount 11 15 11 = 2 ∧
      coalGapCount 11 16 1 = 0 ∧ coalGapCount 11 16 2 = 2 ∧ coalGapCount 11 16 11 = 4 ∧
      coalGapProb 11 16 1 < coalGapProb 11 16 2) := by
  have hb5_5 : IsGapCoal 5 5 8 230 := ⟨by rfl, by rfl⟩
  have hm5_5 : ∀ j < 8, (compStepPlus 5)^[j] 230 ≠ (compStepPlus 5)^[j] (230 + 5) := by
    intro j hj; interval_cases j <;> decide
  have hb5_2 : IsGapCoal 5 2 9 399 := ⟨by rfl, by rfl⟩
  have hm5_2 : ∀ j < 9, (compStepPlus 5)^[j] 399 ≠ (compStepPlus 5)^[j] (399 + 2) := by
    intro j hj; interval_cases j <;> decide
  have hc5_16_2 : coalGapCount 5 16 2 = 416 := by
    simpa only [mul_one, coalGapCount_5_15_1, coalGapCount_5_15_5] using
      coalGapCount_two_mul (a := 5) (by norm_num) 15 1
  have hlt5 : coalGapProb 5 16 1 < coalGapProb 5 16 2 := by
    unfold coalGapProb
    rw [coalGapCount_5_16_1, hc5_16_2]
    norm_num
  have hlt5_2x : 2 * coalGapProb 5 16 1 < coalGapProb 5 16 2 := by
    unfold coalGapProb
    rw [coalGapCount_5_16_1, hc5_16_2]
    norm_num
  have hb11_11 : IsGapCoal 11 11 14 12520 := ⟨by rfl, by rfl⟩
  have hm11_11 : ∀ j < 14, (compStepPlus 11)^[j] 12520 ≠ (compStepPlus 11)^[j] (12520 + 11) := by
    intro j hj; interval_cases j <;> decide
  have hb11_2 : IsGapCoal 11 2 15 11213 := ⟨by rfl, by rfl⟩
  have hm11_2 : ∀ j < 15, (compStepPlus 11)^[j] 11213 ≠ (compStepPlus 11)^[j] (11213 + 2) := by
    intro j hj; interval_cases j <;> decide
  have hc11_16_2 : coalGapCount 11 16 2 = 2 := by
    simpa only [mul_one, coalGapCount_11_15_1, coalGapCount_11_15_11] using
      coalGapCount_two_mul (a := 11) (by norm_num) 15 1
  have hlt11 : coalGapProb 11 16 1 < coalGapProb 11 16 2 := by
    unfold coalGapProb
    rw [coalGapCount_11_16_1, hc11_16_2]
    norm_num
  exact ⟨⟨ord2Mod_five, fun m => isGapCoal_all_m_of_base (by norm_num) hb5_5 m, hm5_5,
      fun m => isGapCoal_all_m_of_base (by norm_num) hb5_2 m, hm5_2,
      coalGapCount_5_15_1, coalGapCount_5_15_5, coalGapCount_5_16_1, hc5_16_2,
      coalGapCount_5_16_4, coalGapCount_5_16_5, hlt5, hlt5_2x⟩,
    ⟨ord2Mod_eleven, fun m => isGapCoal_all_m_of_base (by norm_num) hb11_11 m, hm11_11,
      fun m => isGapCoal_all_m_of_base (by norm_num) hb11_2 m, hm11_2,
      coalGapCount_11_15_1, coalGapCount_11_15_11, coalGapCount_11_16_1, hc11_16_2,
      coalGapCount_11_16_11, hlt11⟩⟩

private theorem count_3_16_1_00 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 0).2.2 = 8906 := by
  rfl

private theorem count_3_16_1_10 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 0).1 (fastGapStepNat 3 0 1 1 0).2.1 (fastGapStepNat 3 0 1 1 0).2.2 1).2.2 = 8779 := by
  rfl

private theorem count_3_16_1_01 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 0).2.2 = 6130 := by
  rfl

private theorem count_3_16_1_11 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 1 1).1 (fastGapStepNat 3 0 1 1 1).2.1 (fastGapStepNat 3 0 1 1 1).2.2 1).2.2 = 1426 := by
  rfl

private theorem count_3_16_3_00 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 0).2.2 = 1176 := by
  rfl

private theorem count_3_16_3_10 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 0).1 (fastGapStepNat 3 0 1 3 0).2.1 (fastGapStepNat 3 0 1 3 0).2.2 1).2.2 = 3918 := by
  rfl

private theorem count_3_16_3_01 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 0).2.2 = 2637 := by
  rfl

private theorem count_3_16_3_11 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 3 1).1 (fastGapStepNat 3 0 1 3 1).2.1 (fastGapStepNat 3 0 1 3 1).2.2 1).2.2 = 1372 := by
  rfl

private theorem count_3_16_9_00 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 0).2.2 = 2338 := by
  rfl

private theorem count_3_16_9_10 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 0).1 (fastGapStepNat 3 0 1 9 0).2.1 (fastGapStepNat 3 0 1 9 0).2.2 1).2.2 = 1240 := by
  rfl

private theorem count_3_16_9_01 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 0).2.2 = 1096 := by
  rfl

private theorem count_3_16_9_11 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 9 1).1 (fastGapStepNat 3 0 1 9 1).2.1 (fastGapStepNat 3 0 1 9 1).2.2 1).2.2 = 286 := by
  rfl

private theorem count_3_16_27_00 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 0).2.2 = 831 := by
  rfl

private theorem count_3_16_27_10 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 0).1 (fastGapStepNat 3 0 1 0 0).2.1 (fastGapStepNat 3 0 1 0 0).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 0).1 (fastGapStepNat 3 0 1 27 0).2.1 (fastGapStepNat 3 0 1 27 0).2.2 1).2.2 = 723 := by
  rfl

private theorem count_3_16_27_01 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 0).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 0).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 0).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 0).2.2 = 498 := by
  rfl

private theorem count_3_16_27_11 :
    fastGapCoalCount 3 14 (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 0 1).1 (fastGapStepNat 3 0 1 0 1).2.1 (fastGapStepNat 3 0 1 0 1).2.2 1).2.2
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 1).1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 1).2.1
      (fastGapStepNat 3 (fastGapStepNat 3 0 1 27 1).1 (fastGapStepNat 3 0 1 27 1).2.1 (fastGapStepNat 3 0 1 27 1).2.2 1).2.2 = 108 := by
  rfl

private theorem coalGapCount_3_16_81 : coalGapCount 3 16 81 = 605 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_3_16_243 : coalGapCount 3 16 243 = 93 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

private theorem coalGapCount_3_16_729 : coalGapCount 3 16 729 = 11 := by
  rw [coalGapCount_eq_fastGapCoalCount (by norm_num) (by norm_num)]; rfl

/-- **`a = 3` Power-of-`3` Coalescence Spectrum at `k = 16` (`[EG1]`)**:
Exact `2`-adic coalescence counts for `(n, n + 3^j)` across `j = 0..6`:
`[25241, 9103, 4960, 2160, 605, 93, 11]` out of `2^{16} = 65536`. -/
theorem three_pow_spectrum_k16 :
    coalGapCount 3 16 1 = 25241 ∧
    coalGapCount 3 16 3 = 9103 ∧
    coalGapCount 3 16 9 = 4960 ∧
    coalGapCount 3 16 27 = 2160 ∧
    coalGapCount 3 16 81 = 605 ∧
    coalGapCount 3 16 243 = 93 ∧
    coalGapCount 3 16 729 = 11 ∧
    coalGapProb 3 16 729 < coalGapProb 3 16 243 ∧
    coalGapProb 3 16 243 < coalGapProb 3 16 81 ∧
    coalGapProb 3 16 81 < coalGapProb 3 16 27 ∧
    coalGapProb 3 16 27 < coalGapProb 3 16 9 ∧
    coalGapProb 3 16 9 < coalGapProb 3 16 3 ∧
    coalGapProb 3 16 3 < coalGapProb 3 16 1 := by
  have c1 : coalGapCount 3 16 1 = 25241 := by
    rw [show (16 : ℕ) = 14 + 2 by norm_num, coalGapCount_eq_split2 (by norm_num) (by norm_num) 14 1]
    dsimp only
    rw [count_3_16_1_00, count_3_16_1_10, count_3_16_1_01, count_3_16_1_11]
  have c3 : coalGapCount 3 16 3 = 9103 := by
    rw [show (16 : ℕ) = 14 + 2 by norm_num, coalGapCount_eq_split2 (by norm_num) (by norm_num) 14 3]
    dsimp only
    rw [count_3_16_3_00, count_3_16_3_10, count_3_16_3_01, count_3_16_3_11]
  have c9 : coalGapCount 3 16 9 = 4960 := by
    rw [show (16 : ℕ) = 14 + 2 by norm_num, coalGapCount_eq_split2 (by norm_num) (by norm_num) 14 9]
    dsimp only
    rw [count_3_16_9_00, count_3_16_9_10, count_3_16_9_01, count_3_16_9_11]
  have c27 : coalGapCount 3 16 27 = 2160 := by
    rw [show (16 : ℕ) = 14 + 2 by norm_num, coalGapCount_eq_split2 (by norm_num) (by norm_num) 14 27]
    dsimp only
    rw [count_3_16_27_00, count_3_16_27_10, count_3_16_27_01, count_3_16_27_11]
  have c81 := coalGapCount_3_16_81
  have c243 := coalGapCount_3_16_243
  have c729 := coalGapCount_3_16_729
  have hlt729 : coalGapProb 3 16 729 < coalGapProb 3 16 243 := by
    unfold coalGapProb; rw [c729, c243]; norm_num
  have hlt243 : coalGapProb 3 16 243 < coalGapProb 3 16 81 := by
    unfold coalGapProb; rw [c243, c81]; norm_num
  have hlt81 : coalGapProb 3 16 81 < coalGapProb 3 16 27 := by
    unfold coalGapProb; rw [c81, c27]; norm_num
  have hlt27 : coalGapProb 3 16 27 < coalGapProb 3 16 9 := by
    unfold coalGapProb; rw [c27, c9]; norm_num
  have hlt9 : coalGapProb 3 16 9 < coalGapProb 3 16 3 := by
    unfold coalGapProb; rw [c9, c3]; norm_num
  have hlt3 : coalGapProb 3 16 3 < coalGapProb 3 16 1 := by
    unfold coalGapProb; rw [c3, c1]; norm_num
  exact ⟨c1, c3, c9, c27, c81, c243, c729, hlt729, hlt243, hlt81, hlt27, hlt9, hlt3⟩

end SporadicBridgesAndGapInversions

/-!
## §4. Master Capstone Theorem
-/

section MasterCapstone

/-- **Master Capstone Theorem (`gap_binomial_coalescence_order_bound_and_sporadic_gates_master`)**:
Unifies all four pillars:
1. **Exact Binomial `c_k(n, n + 2^r)` Decomposition (`[ED1] + [EF2]`)**:
   - `coalGapProb a k 2 = (1 / 2) * (coalGapProb a (k - 1) 1 + coalGapProb a (k - 1) a)` (`1 ≤ k`, `a` odd);
   - `coalGapProb a k (2 ^ r) = (1 / 2 ^ r) * ∑ j ∈ Finset.range (r + 1), C(r, j) * coalGapProb a (k - r) (a ^ j)` (`r ≤ k`, `a` odd);
   - Odd-pair identity `c_k^{odd} = coalGapProb a (k - 1) a = 2 * coalGapProb a k 2 - coalGapProb a (k - 1) 1`.
2. **Universal Algebraic `k_min(a) ≥ ord_a(2) + 1` Bound (`[EA1] + [EE1]`)**:
   - For ALL odd `a ≥ 3` and ANY minimal coalescence horizon `k ≥ 1` of `(x, x + 1)` under `compStepPlus a`,
     `∃ t_o ≠ t'_o ≤ k - 1` with `(2 : ZMod a) ^ t_o = (2 : ZMod a) ^ t'_o` and `orderOf (2 : ZMod a) + 1 ≤ k`;
   - Same lower bound `orderOf (2 : ZMod a) + 1 ≤ k` for ANY minimal `IsGapCoal a d k x` (`d ≥ 1`).
3. **Ramanujan–Nagell `a = 91`, Sporadic `o = 2` Bridges (`21, 51, 91`), `a ∈ {5, 11}` Gap Inversions & `a = 3` Spectrum (`[EB1] + [EE1] + [EG1]`)**:
   - `(2 * 91 - 1)^2 + 7 = 2^15`, `91^2 - 91 + 2 = 2^13`, `ord_{91}(2) = 12`, and `∀ m, (compStepPlus 91)^[14] (m * 2^14 + 90) = (compStepPlus 91)^[14] (m * 2^14 + 91)` (`o = 2`, density `≥ 1 / 2^14`);
   - `a = 21` (`ord = 6, k = 8, r = 176, o = 2`) and `a = 51` (`ord = 8, k = 11, r = 1184, o = 2`);
   - `a = 5` inversion (`gap = 5` `k = 8, r = 230`; `gap = 2` `k = 9, r = 399`; `c_{16}(5, 1) = 161/65536 < 416/65536 = c_{16}(5, 2)`)
     and `a = 11` inversion (`gap = 11` `k = 14, r = 12520`; `gap = 2` `k = 15, r = 11213`; `c_{16}(11, 1) = 0 < 2/65536 = c_{16}(11, 2)`);
   - `a = 3` (`3^j, j = 0..6`) `k = 16` spectrum `[25241, 9103, 4960, 2160, 605, 93, 11]`. -/
theorem gap_binomial_coalescence_order_bound_and_sporadic_gates_master :
    -- (1) Exact 1-step & arbitrary-r binomial decomposition [ED1] + [EF2]
    ((∀ {a : ℕ}, a % 2 = 1 → ∀ {k : ℕ}, 1 ≤ k →
        coalGapProb a k 2 = (1 / 2 : ℚ) * (coalGapProb a (k - 1) 1 + coalGapProb a (k - 1) a) ∧
        coalGapProb a (k - 1) a = 2 * coalGapProb a k 2 - coalGapProb a (k - 1) 1) ∧
      (∀ {a : ℕ}, a % 2 = 1 → ∀ {r k : ℕ}, r ≤ k →
        coalGapProb a k (2 ^ r) =
          (1 / (2 : ℚ) ^ r) *
            ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℚ) * coalGapProb a (k - r) (a ^ j))) ∧
    -- (2) Universal algebraic ord_a(2) + 1 lower bound [EA1] + [EE1]
    ((∀ {a k x : ℕ}, a % 2 = 1 → 3 ≤ a → 1 ≤ k →
        (compStepPlus a)^[k] x = (compStepPlus a)^[k] (x + 1) →
        (∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + 1)) →
        orderOf (2 : ZMod a) + 1 ≤ k) ∧
      (∀ {a d k x : ℕ}, a % 2 = 1 → 3 ≤ a → 1 ≤ d → 1 ≤ k →
        IsGapCoal a d k x →
        (∀ j < k, (compStepPlus a)^[j] x ≠ (compStepPlus a)^[j] (x + d)) →
        orderOf (2 : ZMod a) + 1 ≤ k)) ∧
    -- (3) Ramanujan-Nagell 91 + sporadic o=2 (21, 51) + inversions (5, 11) + a=3 spectrum
    (((2 * 91 - 1) ^ 2 + 7 = 2 ^ 15 ∧ 91 ^ 2 - 91 + 2 = 2 ^ 13 ∧ ord2Mod 91 = 12 ∧
        (∀ m : ℕ, (compStepPlus 91)^[14] (m * 2 ^ 14 + 90) = (compStepPlus 91)^[14] (m * 2 ^ 14 + 91)) ∧
        (1 : ℝ) / 2 ^ 14 ≤
          lowerNatDensity (fun n : ℕ => ∃ t : ℕ, (compStepPlus 91)^[t] n = (compStepPlus 91)^[t] (n + 1))) ∧
      (ord2Mod 21 = 6 ∧
        (∀ m : ℕ, (compStepPlus 21)^[8] (m * 2 ^ 8 + 176) = (compStepPlus 21)^[8] (m * 2 ^ 8 + 177)) ∧
        ord2Mod 51 = 8 ∧
        (∀ m : ℕ, (compStepPlus 51)^[11] (m * 2 ^ 11 + 1184) = (compStepPlus 51)^[11] (m * 2 ^ 11 + 1185))) ∧
      ((∀ m : ℕ, IsGapCoal 5 5 8 (m * 256 + 230)) ∧ (∀ m : ℕ, IsGapCoal 5 2 9 (m * 512 + 399)) ∧
        coalGapCount 5 16 1 = 161 ∧ coalGapCount 5 16 2 = 416 ∧ coalGapProb 5 16 1 < coalGapProb 5 16 2) ∧
      ((∀ m : ℕ, IsGapCoal 11 11 14 (m * 16384 + 12520)) ∧ (∀ m : ℕ, IsGapCoal 11 2 15 (m * 32768 + 11213)) ∧
        coalGapCount 11 16 1 = 0 ∧ coalGapCount 11 16 2 = 2 ∧ coalGapProb 11 16 1 < coalGapProb 11 16 2) ∧
      (coalGapCount 3 16 1 = 25241 ∧ coalGapCount 3 16 3 = 9103 ∧ coalGapCount 3 16 9 = 4960 ∧
        coalGapCount 3 16 27 = 2160 ∧ coalGapCount 3 16 81 = 605 ∧ coalGapCount 3 16 243 = 93 ∧
        coalGapCount 3 16 729 = 11)) := by
  rcases ramanujan_nagell_91_sporadic_o2_bridge with
    ⟨⟨h91_a, h91_b⟩, h91_ord, h91_all, _, h91_dens⟩
  rcases sporadic_o2_twenty_one_and_fifty_one_bridges with
    ⟨⟨h21_ord, h21_all, _, _⟩, ⟨h51_ord, h51_all, _, _⟩⟩
  rcases five_and_eleven_gap_inversion_witnesses with
    ⟨⟨_, h5_5, _, h5_2, _, _, _, h5_16_1, h5_16_2, _, _, h5_lt, _⟩,
      ⟨_, h11_11, _, h11_2, _, _, _, h11_16_1, h11_16_2, _, h11_lt⟩⟩
  rcases three_pow_spectrum_k16 with ⟨t1, t3, t9, t27, t81, t243, t729, _⟩
  refine ⟨⟨fun {a} ha {k} hk => ⟨coalGapProb_two_eq ha hk, (coalGapProb_odd_pair_eq ha hk).2⟩,
      fun {a} ha {r k} hrk => coalGapProb_pow_two_binomial ha hrk⟩,
    ⟨fun {a k x} ha ha3 hk hc hm => by
        rcases coalesce_step_ge_ord2_add_one ha ha3 hk hc hm with
          ⟨_, _, _, _, _, _, _, _, _, hord⟩
        exact hord,
      fun {a d k x} ha ha3 hd hk hg hm => gap_ap_coalesce_step_ge_ord2_add_one ha ha3 hd hk hg hm⟩,
    ⟨⟨h91_a, h91_b, h91_ord, fun m => (h91_all m).2.2, h91_dens⟩,
      ⟨h21_ord, fun m => (h21_all m).2.2, h51_ord, fun m => (h51_all m).2.2⟩,
      ⟨h5_5, h5_2, h5_16_1, h5_16_2, h5_lt⟩,
      ⟨h11_11, h11_2, h11_16_1, h11_16_2, h11_lt⟩,
      ⟨t1, t3, t9, t27, t81, t243, t729⟩⟩⟩

end MasterCapstone

end GapBinomialCoalescenceOrderBoundAndSporadicGates

end
