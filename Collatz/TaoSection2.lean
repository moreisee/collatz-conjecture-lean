module

public import Collatz.TaoReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019) Section 2 Reduction, Pure-`ℕ` Syracuse Affine Form, and Log-Odd AP Bounds

Building directly on `Collatz.TaoReduction` (zero dependency on `TaoProp114`), this file
formalizes the pure-`ℕ` Syracuse affine equation, elementary logarithmic arithmetic-progression
bounds, and the complete Section 2 reduction (`Proposition 1.10 → Theorem 1.7 → Theorem 1.1`)
from Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*
(arXiv:1909.03562):

1. **Exact Pure-`ℕ` Syracuse Affine Form & Tao Lemma 2.1**:
   - `syrAffineConst`: exact integer offset `2^|as| * F_k(as)` in `ℕ`.
   - `syracuseIter_affine_eq`: `2 ^ (syracuseVals k n).sum * syracuseIter k n = 3 ^ k * n + syrAffineConst (syracuseVals k n)`.
   - `syrAffineConst_lt`, `syrAffineConst_odd`, `syrAffineConst_mod_three_pow`.
   - `syracuseVals_eq_iff_affine` (Tao Lemma 2.1, pure `ℕ`).
2. **Log-Odd Probabilities & Integral-Test AP Bounds**:
   - `logOddSet`, `logOddSum`, `logOddProb`, and basic probability-measure properties.
   - `sum_inv_ap_Icc_le`, `sum_inv_ap_Icc_ge_sharp`, `sum_inv_ap_Icc_ge`.
   - `logOddSum_approx` and `logOddProb_mod_two_pow_tv`.
3. **First-Passage Definitions & Complete Section 2 Proof (`Prop 1.10 → Theorem 1.7 → Theorem 1.1`)**:
   - `taoAlpha`, `reachesLe`, `firstPassageTime`, `firstPassageLoc`, `Prop110Bound`, `taoGoodBlockProb`.
   - `B_step`: one-step stability recursion for `taoGoodBlockProb`.
   - `tao_block_tail_of_prop110`: geometric telescoping over scales `[x, x^α]`.
   - `tao_theorem_1_7_of_prop110`: interval covering yielding `upperLogDensity {n | Odd n ∧ ∀ k, N₀ < syracuseIter k n} ≤ C'' * (Real.log N₀)^(-1/5)`.
   - `tao_2019_of_prop110`: full Tao (2019) Theorem 1.1 (`HasLogDensityOne {n | ∃ k, (collatzIter k n : ℝ) < f n}`
     for every diverging `f : ℕ → ℝ`) directly from `Prop110Bound`!
-/

@[expose] public section

/-!
## 1. Exact Pure-`ℕ` Syracuse Affine Form & Tao Lemma 2.1
-/

section SyracuseAffine

/-- Exact `k`-step integer offset `2^|as| * F_k(as)` in `ℕ`, satisfying
`2^(as.sum) * syracuseIter k n = 3^k * n + syrAffineConst as`. -/
def syrAffineConst : List ℕ → ℕ
  | [] => 0
  | a :: rest => 3 ^ rest.length + 2 ^ a * syrAffineConst rest

private theorem twoVal_mul_pow_two_odd_s2 {a y : ℕ} (hy : y % 2 = 1) :
    twoVal (2 ^ a * y) = a := by
  induction a with
  | zero => simpa using twoVal_odd hy
  | succ a ih =>
    have hne : 2 ^ (a + 1) * y ≠ 0 := by
      have : 0 < y := by omega
      positivity
    have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    rw [twoVal_even hne hev]
    have hdiv : 2 ^ (a + 1) * y / 2 = 2 ^ a * y := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv, ih]

private theorem stripTwos_mul_pow_two_odd_s2 {a y : ℕ} (hy : y % 2 = 1) :
    stripTwos (2 ^ a * y) = y := by
  have h1 := twoVal_mul_stripTwos (2 ^ a * y)
  rw [twoVal_mul_pow_two_odd_s2 hy] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h1

private theorem three_pow_mod_two_s2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Exact Pure-`ℕ` Multi-Step Syracuse Affine Identity**: for every `k n : ℕ`,
`2 ^ (syracuseVals k n).sum * syracuseIter k n = 3 ^ k * n + syrAffineConst (syracuseVals k n)`. -/
theorem syracuseIter_affine_eq (k n : ℕ) :
    2 ^ (syracuseVals k n).sum * syracuseIter k n =
      3 ^ k * n + syrAffineConst (syracuseVals k n) := by
  induction k generalizing n with
  | zero =>
    simp [syracuseVals, syracuseIter_zero, syrAffineConst]
  | succ k ih =>
    rw [syracuseVals, List.sum_cons, pow_add, syracuseIter_succ, syrAffineConst,
      syracuseVals_length]
    have hih := ih (syracuseStep n)
    have hmul := syracuseVal_mul_syracuseStep n
    calc
      2 ^ syracuseVal n * 2 ^ (syracuseVals k (syracuseStep n)).sum *
          syracuseIter k (syracuseStep n)
          = 2 ^ syracuseVal n *
              (2 ^ (syracuseVals k (syracuseStep n)).sum * syracuseIter k (syracuseStep n)) := by
              ring
      _ = 2 ^ syracuseVal n *
            (3 ^ k * syracuseStep n + syrAffineConst (syracuseVals k (syracuseStep n))) := by
            rw [hih]
      _ = 3 ^ k * (2 ^ syracuseVal n * syracuseStep n) +
            2 ^ syracuseVal n * syrAffineConst (syracuseVals k (syracuseStep n)) := by
            ring
      _ = 3 ^ k * (3 * n + 1) +
            2 ^ syracuseVal n * syrAffineConst (syracuseVals k (syracuseStep n)) := by
            rw [hmul]
      _ = 3 ^ (k + 1) * n +
            (3 ^ k + 2 ^ syracuseVal n * syrAffineConst (syracuseVals k (syracuseStep n))) := by
            rw [pow_succ]; ring

/-- Strict upper bound `syrAffineConst as < 3 ^ as.length * 2 ^ as.sum` for every `as : List ℕ`
(equivalently, `F_k(as) < 3 ^ k`). -/
theorem syrAffineConst_lt (as : List ℕ) :
    syrAffineConst as < 3 ^ as.length * 2 ^ as.sum := by
  induction as with
  | nil =>
    simp [syrAffineConst]
  | cons a rest ih =>
    simp only [syrAffineConst, List.length_cons, List.sum_cons, pow_succ, pow_add]
    have h1 : 2 ^ a * syrAffineConst rest < 2 ^ a * (3 ^ rest.length * 2 ^ rest.sum) :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.two_pow_pos a)
    have h2 : 3 ^ rest.length ≤ 3 ^ rest.length * (2 ^ a * 2 ^ rest.sum) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos rest.sum))
    have hpos : 0 < 3 ^ rest.length * (2 ^ a * 2 ^ rest.sum) := by positivity
    nlinarith

/-- Weak upper bound `syrAffineConst as ≤ 3 ^ as.length * 2 ^ as.sum`. -/
theorem syrAffineConst_le (as : List ℕ) :
    syrAffineConst as ≤ 3 ^ as.length * 2 ^ as.sum :=
  le_of_lt (syrAffineConst_lt as)

/-- Every nonempty positive valuation list has odd affine numerator `syrAffineConst as % 2 = 1`. -/
theorem syrAffineConst_odd {as : List ℕ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 1 ≤ a) :
    syrAffineConst as % 2 = 1 := by
  cases as with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [syrAffineConst]
    have ha : 1 ≤ a := hpos a (by simp)
    have h3 : 3 ^ rest.length % 2 = 1 := three_pow_mod_two_s2 rest.length
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    rw [ht, mul_assoc]
    omega

/-- Exact compatibility of `syrAffineConst` with Tao's `3`-adic walk `syrWalkMod` modulo `3^m`
(for arbitrary `m : ℕ` and arbitrary `as : List ℕ`). -/
theorem syrAffineConst_mod_three_pow (m : ℕ) (as : List ℕ) :
    ((syrAffineConst as : ℕ) : ZMod (3 ^ m)) =
      (2 : ZMod (3 ^ m)) ^ as.sum * syrWalkMod m as 0 := by
  induction as with
  | nil =>
    simp [syrAffineConst, syrWalkMod]
  | cons a rest ih =>
    simp only [syrAffineConst, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, syrWalkMod]
    have hsub := syrWalkMod_sub m rest (syrMod m a 0) 0
    have hmod0 : syrMod m a 0 = inv2ModThreePow m ^ a := by
      unfold syrMod; ring
    have hwalk : syrWalkMod m rest (syrMod m a 0) =
        syrWalkMod m rest 0 +
          inv2ModThreePow m ^ rest.sum * (3 : ZMod (3 ^ m)) ^ rest.length *
            inv2ModThreePow m ^ a := by
      have hsub' : syrWalkMod m rest (syrMod m a 0) - syrWalkMod m rest 0 =
          inv2ModThreePow m ^ rest.sum * (3 : ZMod (3 ^ m)) ^ rest.length *
            inv2ModThreePow m ^ a := by
        simpa [hmod0] using hsub
      exact eq_add_of_sub_eq' hsub'
    rw [hwalk, pow_add, mul_add]
    have hcancel :
        (2 : ZMod (3 ^ m)) ^ a * (2 : ZMod (3 ^ m)) ^ rest.sum *
            (inv2ModThreePow m ^ rest.sum * (3 : ZMod (3 ^ m)) ^ rest.length *
              inv2ModThreePow m ^ a) =
          (3 : ZMod (3 ^ m)) ^ rest.length := by
      calc
        (2 : ZMod (3 ^ m)) ^ a * (2 : ZMod (3 ^ m)) ^ rest.sum *
            (inv2ModThreePow m ^ rest.sum * (3 : ZMod (3 ^ m)) ^ rest.length *
              inv2ModThreePow m ^ a)
            = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ a *
                ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ rest.sum *
                (3 : ZMod (3 ^ m)) ^ rest.length := by
                rw [mul_pow, mul_pow]; ring
        _ = (3 : ZMod (3 ^ m)) ^ rest.length := by
            rw [two_mul_inv2ModThreePow, one_pow, one_pow, one_mul, one_mul]
    rw [hcancel, mul_assoc, ← ih, add_comm]

/-- **Tao (2019), Lemma 2.1 (`iter-lem`, Pure `ℕ` Formulation)**:
for odd natural numbers `n, m` and any positive valuation list `as`, the Syracuse orbit starting
at `n` follows valuation sequence `as` and lands at `m` if and only if the exact integer affine
equation `2 ^ as.sum * m = 3 ^ as.length * n + syrAffineConst as` holds. -/
theorem syracuseVals_eq_iff_affine {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) :
    (syracuseVals as.length n = as ∧ syracuseIter as.length n = m) ↔
      2 ^ as.sum * m = 3 ^ as.length * n + syrAffineConst as := by
  constructor
  · rintro ⟨hvals, hiter⟩
    have heq := syracuseIter_affine_eq as.length n
    rwa [hvals, hiter] at heq
  · intro heq
    induction as generalizing n with
    | nil =>
      simp only [List.length_nil, List.sum_nil, pow_zero, one_mul, syrAffineConst, add_zero] at heq
      exact ⟨rfl, by simp [syracuseIter_zero, heq]⟩
    | cons a rest ih =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hrest_pos : ∀ b ∈ rest, 1 ≤ b := fun b hb => hpos b (by simp [hb])
      simp only [List.length_cons, List.sum_cons, syrAffineConst, pow_add, pow_succ] at heq
      have hrew : 2 ^ a * (2 ^ rest.sum * m) =
          3 ^ rest.length * (3 * n + 1) + 2 ^ a * syrAffineConst rest := by
        linarith
      have hdvd_sum : 2 ^ a ∣ 3 ^ rest.length * (3 * n + 1) + 2 ^ a * syrAffineConst rest :=
        ⟨2 ^ rest.sum * m, hrew.symm⟩
      have hdvd_term : 2 ^ a ∣ 3 ^ rest.length * (3 * n + 1) :=
        (Nat.dvd_add_left ⟨syrAffineConst rest, rfl⟩).mp hdvd_sum
      have hcop : Nat.Coprime (2 ^ a) (3 ^ rest.length) :=
        ((by decide : Nat.Coprime 2 3).pow_left a).pow_right rest.length
      have hdvd_3n1 : 2 ^ a ∣ 3 * n + 1 := hcop.dvd_of_dvd_mul_left hdvd_term
      rcases hdvd_3n1 with ⟨n₁, hn₁⟩
      have hcancel : 2 ^ a * (2 ^ rest.sum * m) =
          2 ^ a * (3 ^ rest.length * n₁ + syrAffineConst rest) := by
        rw [hn₁] at hrew
        linarith
      have hnext_eq : 2 ^ rest.sum * m = 3 ^ rest.length * n₁ + syrAffineConst rest :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hcancel
      have hn₁_odd : Odd n₁ := by
        cases rest with
        | nil =>
          simp only [List.sum_nil, List.length_nil, pow_zero, one_mul, syrAffineConst,
            add_zero] at hnext_eq
          rwa [← hnext_eq]
        | cons b rest' =>
          have hb : 1 ≤ b := hrest_pos b (by simp)
          have hsum_pos : 1 ≤ (b :: rest').sum := by simp only [List.sum_cons]; omega
          have h2_even : (2 ^ (b :: rest').sum * m) % 2 = 0 := by
            rcases dvd_pow_self 2 (by omega : (b :: rest').sum ≠ 0) with ⟨t, ht⟩
            rw [ht, mul_assoc]; exact Nat.mul_mod_right 2 _
          have haff_odd : syrAffineConst (b :: rest') % 2 = 1 :=
            syrAffineConst_odd (List.cons_ne_nil b rest') hrest_pos
          have h3_odd : 3 ^ (b :: rest').length % 2 = 1 := three_pow_mod_two_s2 _
          have hmod : (3 ^ (b :: rest').length * n₁ + syrAffineConst (b :: rest')) % 2 = 0 := by
            rw [← hnext_eq]; exact h2_even
          rw [Nat.add_mod, Nat.mul_mod, h3_odd, haff_odd] at hmod
          exact Nat.odd_iff.mpr (by omega)
      have hn₁_mod : n₁ % 2 = 1 := Nat.odd_iff.mp hn₁_odd
      have hval : syracuseVal n = a := by
        unfold syracuseVal; rw [hn₁]; exact twoVal_mul_pow_two_odd_s2 hn₁_mod
      have hstep : syracuseStep n = n₁ := by
        unfold syracuseStep; rw [hn₁]; exact stripTwos_mul_pow_two_odd_s2 hn₁_mod
      have ⟨hvals_rest, hiter_rest⟩ := ih hn₁_odd hrest_pos hnext_eq
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, syracuseVals, hval, hstep, hvals_rest]
      · simp only [List.length_cons, syracuseIter_succ, hstep, hiter_rest]

end SyracuseAffine

/-!
## 2. Log-Odd Probabilities and Integral-Test Arithmetic-Progression Bounds
-/

section LogOddAndAP

open scoped Classical

/-- Odd integers in `[a, b]`, realized as `(Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Odd`. -/
noncomputable def logOddSet (a b : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Odd

/-- Logarithmic weight `∑_{n ∈ [a, b], Odd n} 1 / n`. -/
noncomputable def logOddSum (a b : ℝ) : ℝ :=
  ∑ n ∈ logOddSet a b, (1 : ℝ) / (n : ℝ)

/-- Logarithmic probability of a predicate `P` on odd integers in `[a, b]`. -/
noncomputable def logOddProb (a b : ℝ) (P : ℕ → Prop) : ℝ :=
  (∑ n ∈ (logOddSet a b).filter P, (1 : ℝ) / (n : ℝ)) / logOddSum a b

theorem logOddSum_nonneg (a b : ℝ) : 0 ≤ logOddSum a b :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem logOddProb_nonneg (a b : ℝ) (P : ℕ → Prop) : 0 ≤ logOddProb a b P :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (logOddSum_nonneg a b)

theorem logOddProb_le_one (a b : ℝ) (P : ℕ → Prop) : logOddProb a b P ≤ 1 := by
  unfold logOddProb
  by_cases hpos : 0 < logOddSum a b
  · rw [div_le_one hpos]
    unfold logOddSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  · have hzero : logOddSum a b = 0 := le_antisymm (not_lt.mp hpos) (logOddSum_nonneg a b)
    rw [hzero, div_zero]; norm_num

theorem logOddProb_mono (a b : ℝ) {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) :
    logOddProb a b P ≤ logOddProb a b Q := by
  unfold logOddProb
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, h n hn.2⟩
  · intro _ _ _; positivity

theorem logOddProb_add_compl {a b : ℝ} (hpos : 0 < logOddSum a b) (P : ℕ → Prop) :
    logOddProb a b P + logOddProb a b (fun n => ¬ P n) = 1 := by
  unfold logOddProb
  rw [← add_div]
  refine Eq.trans (congrArg (· / logOddSum a b) ?_) (div_self (ne_of_gt hpos))
  unfold logOddSum
  have h := Finset.sum_filter_add_sum_filter_not (logOddSet a b) P (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  refine (congrArg₂ (· + ·)
    (Finset.sum_congr (by ext x; simp) fun _ _ => rfl)
    (Finset.sum_congr (by ext x; simp) fun _ _ => rfl)).trans h

theorem logOddProb_or_le (a b : ℝ) (P Q : ℕ → Prop) :
    logOddProb a b (fun n => P n ∨ Q n) ≤ logOddProb a b P + logOddProb a b Q := by
  unfold logOddProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  let SP := (logOddSet a b).filter P
  let SQ := (logOddSet a b).filter Q
  let SPQ := (logOddSet a b).filter (fun n => P n ∨ Q n)
  have hsub : SPQ ⊆ SP ∪ SQ := by
    intro n hn
    simp only [SPQ, SP, SQ, Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases hn.2 with hP | hQ
    · exact Or.inl ⟨hn.1, hP⟩
    · exact Or.inr ⟨hn.1, hQ⟩
  have h1 : ∑ n ∈ SPQ, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ SP ∪ SQ, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hunion := Finset.sum_union_inter (s₁ := SP) (s₂ := SQ) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have hinter : 0 ≤ ∑ n ∈ SP ∩ SQ, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hle : ∑ n ∈ SPQ, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ SP, (1 : ℝ) / (n : ℝ) + ∑ n ∈ SQ, (1 : ℝ) / (n : ℝ) := by linarith
  refine le_trans (le_of_eq (Finset.sum_congr (s₂ := SPQ) (by ext x; simp [SPQ]) fun _ _ => rfl)) ?_
  exact le_trans hle (le_of_eq (congrArg₂ (· + ·)
    (Finset.sum_congr (by ext x; simp [SP]) fun _ _ => rfl)
    (Finset.sum_congr (by ext x; simp [SQ]) fun _ _ => rfl)))

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≠ 1)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem inv_step_le_log_diff {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    1 / (x + q) ≤ (1 / q) * (Real.log (x + q) - Real.log x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (add_pos hx hq))
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt (add_pos hx hq))] at h
  have hsub : x / (x + q) - 1 = -(q / (x + q)) := by
    field_simp [ne_of_gt (add_pos hx hq)]; ring
  rw [hsub] at h
  have hge : q / (x + q) ≤ Real.log (x + q) - Real.log x := by linarith
  have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt (one_div_pos.mpr hq))
  have hcancel : (1 / q) * (q / (x + q)) = 1 / (x + q) := by
    field_simp [ne_of_gt hq, ne_of_gt (add_pos hx hq)]
  linarith

private theorem log_diff_le_inv_step {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    (1 / q) * (Real.log (x + q) - Real.log x) ≤ 1 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (add_pos hx hq) hx)
  rw [Real.log_div (ne_of_gt (add_pos hx hq)) (ne_of_gt hx)] at h
  have hsub : (x + q) / x - 1 = q / x := by
    field_simp [ne_of_gt hx]; ring
  rw [hsub] at h
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (one_div_pos.mpr hq))
  have hcancel : (1 / q) * (q / x) = 1 / x := by
    field_simp [ne_of_gt hq, ne_of_gt hx]
  linarith

/-- Reindex any nonempty arithmetic progression slice `(Icc ⌈a⌉₊ ⌊b⌋₊).filter (· % q = r)`
as `j ↦ m₀ + j * q` for `j ∈ Finset.range (k + 1)` with `m₀ + k * q = m₁`. -/
private theorem sum_inv_ap_reindex {S : Finset ℕ} {q r : ℕ} (hq : 1 ≤ q) (hne : S.Nonempty)
    (hIcc : ∀ n, n ∈ S ↔ (S.min' hne ≤ n ∧ n ≤ S.max' hne ∧ n % q = r)) :
    let m₀ := S.min' hne
    let m₁ := S.max' hne
    let k := (m₁ - m₀) / q
    m₀ + k * q = m₁ ∧
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
        ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((m₀ + j * q : ℕ) : ℝ) := by
  intro m₀ m₁ k
  have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
  have hm₁_mem : m₁ ∈ S := Finset.max'_mem S hne
  have hm₀_le : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁_mem
  have hm₀_mod : m₀ % q = r := ((hIcc m₀).mp hm₀_mem).2.2
  have hm₁_mod : m₁ % q = r := ((hIcc m₁).mp hm₁_mem).2.2
  have hdvd : q ∣ m₁ - m₀ := by
    have h1 := Nat.div_add_mod m₀ q
    have h2 := Nat.div_add_mod m₁ q
    rw [hm₀_mod] at h1; rw [hm₁_mod] at h2
    refine ⟨m₁ / q - m₀ / q, ?_⟩
    have hdiv_le : m₀ / q ≤ m₁ / q := Nat.div_le_div_right hm₀_le
    have hmul : q * (m₁ / q - m₀ / q) = q * (m₁ / q) - q * (m₀ / q) := Nat.mul_sub_left_distrib _ _ _
    omega
  have hk_eq : m₀ + k * q = m₁ := by
    have hmul : k * q = m₁ - m₀ := by
      dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
    omega
  refine ⟨hk_eq, ?_⟩
  symm
  refine Finset.sum_bij (fun j _ => m₀ + j * q) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hIcc]
    refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
    · have : j * q ≤ k * q := Nat.mul_le_mul_right q hj_le
      omega
    · rw [Nat.add_mul_mod_self_right, hm₀_mod]
  · intro j₁ _ j₂ _ heq
    have hmul : j₁ * q = j₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul
  · intro n hn
    have ⟨hn_lo, hn_hi, hn_mod⟩ := (hIcc n).mp hn
    have hdvd_n : q ∣ n - m₀ := by
      have h1 := Nat.div_add_mod m₀ q
      have h2 := Nat.div_add_mod n q
      rw [hm₀_mod] at h1; rw [hn_mod] at h2
      refine ⟨n / q - m₀ / q, ?_⟩
      have hdiv_le : m₀ / q ≤ n / q := Nat.div_le_div_right hn_lo
      have hmul : q * (n / q - m₀ / q) = q * (n / q) - q * (m₀ / q) := Nat.mul_sub_left_distrib _ _ _
      omega
    refine ⟨(n - m₀) / q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    have hmul : (n - m₀) / q * q = n - m₀ := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd_n
    omega
  · intro _ _; rfl

/-- **Integral-Test Upper Bound for Arithmetic Progressions on `[a, b]`**:
for `1 ≤ a ≤ b`, `q ≥ 1`, and `r < q`,
`∑_{n ∈ [⌈a⌉₊, ⌊b⌋₊], n % q = r} 1 / n ≤ 1 / a + (1 / q) * Real.log (b / a)`. -/
theorem sum_inv_ap_Icc_le {a b : ℝ} {q r : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : 1 ≤ q) (_hr : r < q) :
    ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ) ≤
      1 / a + (1 / (q : ℝ)) * Real.log (b / a) := by
  set S := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hne : S.Nonempty
  · have hIcc : ∀ n, n ∈ S ↔ (S.min' hne ≤ n ∧ n ≤ S.max' hne ∧ n % q = r) := by
      intro n
      constructor
      · intro hn
        exact ⟨Finset.min'_le S n hn, Finset.le_max' S n hn, (Finset.mem_filter.mp hn).2⟩
      · rintro ⟨hlo, hhi, hmod⟩
        have hm₀ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).1
        have hm₁ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).1
        simp only [Finset.mem_Icc] at hm₀ hm₁
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hm₀.1 hlo, le_trans hhi hm₁.2⟩, hmod⟩
    set m₀ := S.min' hne
    set m₁ := S.max' hne
    set k := (m₁ - m₀) / q
    have ⟨hk_eq, hsum_eq⟩ := sum_inv_ap_reindex hq hne hIcc
    have hm₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    have hm₁_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have ha_le_m₀ : a ≤ (m₀ : ℝ) :=
      le_trans (Nat.le_ceil a) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm₀_mem.1).1)
    have hm₁_le_b : (m₁ : ℝ) ≤ b :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm₁_mem.1).2) (Nat.floor_le (le_of_lt hb_pos))
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le ha_pos ha_le_m₀
    rw [hsum_eq, Finset.sum_range_succ']
    have hfirst : (1 : ℝ) / ((m₀ + 0 * q : ℕ) : ℝ) ≤ 1 / a := by
      simp only [zero_mul, add_zero]
      exact one_div_le_one_div_of_le ha_pos ha_le_m₀
    let g : ℕ → ℝ := fun j => (1 / (q : ℝ)) * Real.log ((m₀ + j * q : ℕ) : ℝ)
    have htail :
        ∑ j ∈ Finset.range k, (1 : ℝ) / ((m₀ + (j + 1) * q : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range k, (g (j + 1) - g j) := by
      apply Finset.sum_le_sum
      intro j _
      have hx_pos : (0 : ℝ) < ((m₀ + j * q : ℕ) : ℝ) := by push_cast; positivity
      have hcast : ((m₀ + (j + 1) * q : ℕ) : ℝ) = ((m₀ + j * q : ℕ) : ℝ) + (q : ℝ) := by
        push_cast; ring
      dsimp only [g]
      rw [hcast, ← mul_sub]
      exact inv_step_le_log_diff hx_pos hq_pos
    rw [Finset.sum_range_sub g k] at htail
    have htele : g k - g 0 ≤ (1 / (q : ℝ)) * Real.log (b / a) := by
      dsimp only [g]
      simp only [zero_mul, add_zero]
      rw [hk_eq, ← mul_sub, ← Real.log_div (ne_of_gt (lt_of_lt_of_le hm₀_pos (Nat.cast_le.mpr (by omega))))
        (ne_of_gt hm₀_pos)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (div_pos (lt_of_lt_of_le hm₀_pos (Nat.cast_le.mpr (by omega))) hm₀_pos)
      exact div_le_div₀ (le_of_lt hb_pos) hm₁_le_b ha_pos ha_le_m₀
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha_pos).mpr hab)
    positivity

/-- **Sharp Integral-Test Lower Bound for Arithmetic Progressions on `[a, b]`** (`-1 / a` error):
for `1 ≤ a`, `a + q ≤ b`, `q ≥ 1`, and `r < q`,
`(1 / q) * Real.log (b / a) - 1 / a ≤ ∑_{n ∈ [⌈a⌉₊, ⌊b⌋₊], n % q = r} 1 / n`. -/
theorem sum_inv_ap_Icc_ge_sharp {a b : ℝ} {q r : ℕ} (ha : 1 ≤ a) (hab : a + (q : ℝ) ≤ b)
    (hq : 1 ≤ q) (hr : r < q) :
    (1 / (q : ℝ)) * Real.log (b / a) - 1 / a ≤
      ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ) := by
  set S := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r)
  have ha_pos : 0 < a := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by linarith
  -- Construct an explicit witness `m_cand ∈ S` in `[⌈a⌉₊, ⌈a⌉₊ + q - 1]`.
  let n₀ : ℕ := ⌈a⌉₊
  let δ : ℕ := (q + r - n₀ % q) % q
  have hδ_lt : δ < q := Nat.mod_lt _ (by omega)
  have hcand_mod : (n₀ + δ) % q = r := by
    have hlt_q : n₀ % q < q := Nat.mod_lt n₀ (by omega)
    have hadd : n₀ % q + (q + r - n₀ % q) = q + r := by omega
    calc
      (n₀ + δ) % q = (n₀ % q + δ % q) % q := Nat.add_mod n₀ δ q
      _ = ((n₀ % q) % q + (q + r - n₀ % q) % q) % q := by dsimp only [δ]; rw [Nat.mod_mod, Nat.mod_mod]
      _ = (n₀ % q + (q + r - n₀ % q)) % q := (Nat.add_mod _ _ q).symm
      _ = (q + r) % q := by rw [hadd]
      _ = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have hn₀_lt : (n₀ : ℝ) < a + 1 := Nat.ceil_lt_add_one (le_of_lt ha_pos)
  have hcand_lt_aq : ((n₀ + δ : ℕ) : ℝ) < a + (q : ℝ) := by
    have hδ_le : (δ : ℝ) ≤ (q : ℝ) - 1 := by
      have : δ + 1 ≤ q := hδ_lt
      have hR : ((δ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr this
      push_cast at hR; linarith
    push_cast; linarith
  have hcand_le_b : n₀ + δ ≤ ⌊b⌋₊ :=
    Nat.le_floor (le_of_lt (lt_of_lt_of_le hcand_lt_aq hab))
  have hcand_mem : n₀ + δ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, hcand_le_b⟩, hcand_mod⟩
  have hne : S.Nonempty := ⟨n₀ + δ, hcand_mem⟩
  have hIcc : ∀ n, n ∈ S ↔ (S.min' hne ≤ n ∧ n ≤ S.max' hne ∧ n % q = r) := by
    intro n
    constructor
    · intro hn
      exact ⟨Finset.min'_le S n hn, Finset.le_max' S n hn, (Finset.mem_filter.mp hn).2⟩
    · rintro ⟨hlo, hhi, hmod⟩
      have hm₀ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).1
      have hm₁ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).1
      simp only [Finset.mem_Icc] at hm₀ hm₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hm₀.1 hlo, le_trans hhi hm₁.2⟩, hmod⟩
  set m₀ := S.min' hne
  set m₁ := S.max' hne
  set k := (m₁ - m₀) / q
  have ⟨hk_eq, hsum_eq⟩ := sum_inv_ap_reindex hq hne hIcc
  have hm₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hm₁_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have ha_le_m₀ : a ≤ (m₀ : ℝ) :=
    le_trans (Nat.le_ceil a) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm₀_mem.1).1)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le ha_pos ha_le_m₀
  have hm₀_lt_aq : (m₀ : ℝ) < a + (q : ℝ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Finset.min'_le S (n₀ + δ) hcand_mem)) hcand_lt_aq
  have hb_lt_m₁q : b < (m₁ : ℝ) + (q : ℝ) := by
    have hgt_fl : ⌊b⌋₊ < m₁ + q := by
      by_contra hle; push Not at hle
      have hmem : m₁ + q ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hle⟩, ?_⟩
        · exact le_trans (Finset.mem_Icc.mp hm₁_mem.1).1 (Nat.le_add_right _ _)
        · rw [Nat.add_mod_right]; exact hm₁_mem.2
      have hmax := Finset.le_max' S (m₁ + q) hmem
      omega
    have hfl_lt : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
    have hnat_R : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ ((m₁ + q : ℕ) : ℝ) := Nat.cast_le.mpr hgt_fl
    push_cast at hnat_R
    linarith
  rw [hsum_eq]
  let g : ℕ → ℝ := fun j => (1 / (q : ℝ)) * Real.log ((m₀ + j * q : ℕ) : ℝ)
  have hlow :
      ∑ j ∈ Finset.range (k + 1), (g (j + 1) - g j) ≤
        ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((m₀ + j * q : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hx_pos : (0 : ℝ) < ((m₀ + j * q : ℕ) : ℝ) := by push_cast; positivity
    have hcast : ((m₀ + (j + 1) * q : ℕ) : ℝ) = ((m₀ + j * q : ℕ) : ℝ) + (q : ℝ) := by
      push_cast; ring
    dsimp only [g]
    rw [hcast, ← mul_sub]
    exact log_diff_le_inv_step hx_pos hq_pos
  rw [Finset.sum_range_sub g (k + 1)] at hlow
  have hcast_top : ((m₀ + (k + 1) * q : ℕ) : ℝ) = (m₁ : ℝ) + (q : ℝ) := by
    have hnat : m₀ + (k + 1) * q = m₁ + q := by
      calc
        m₀ + (k + 1) * q = (m₀ + k * q) + q := by ring
        _ = m₁ + q := by rw [hk_eq]
    rw [hnat]; push_cast; rfl
  have htele : (1 / (q : ℝ)) * Real.log (b / a) - 1 / a ≤ g (k + 1) - g 0 := by
    dsimp only [g]
    simp only [zero_mul, add_zero]
    rw [hcast_top, ← mul_sub]
    have hlog1 : Real.log b ≤ Real.log ((m₁ : ℝ) + (q : ℝ)) :=
      Real.log_le_log hb_pos (le_of_lt hb_lt_m₁q)
    have hlog2 : Real.log (m₀ : ℝ) ≤ Real.log (a + (q : ℝ)) :=
      Real.log_le_log hm₀_pos (le_of_lt hm₀_lt_aq)
    have hstep := log_diff_le_inv_step ha_pos hq_pos
    have hdiv : Real.log (b / a) = Real.log b - Real.log a :=
      Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)
    have hmul : (1 / (q : ℝ)) * (Real.log b - Real.log (a + (q : ℝ))) ≤
        (1 / (q : ℝ)) * (Real.log ((m₁ : ℝ) + (q : ℝ)) - Real.log (m₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hdiv]
    linarith
  exact le_trans htele hlow

/-- **Integral-Test Lower Bound for Arithmetic Progressions on `[a, b]`** (`-2 / a` form):
for `1 ≤ a`, `a + q ≤ b`, `q ≥ 1`, and `r < q`,
`(1 / q) * Real.log (b / a) - 2 / a ≤ ∑_{n ∈ [⌈a⌉₊, ⌊b⌋₊], n % q = r} 1 / n`. -/
theorem sum_inv_ap_Icc_ge {a b : ℝ} {q r : ℕ} (ha : 1 ≤ a) (hab : a + (q : ℝ) ≤ b)
    (hq : 1 ≤ q) (hr : r < q) :
    (1 / (q : ℝ)) * Real.log (b / a) - 2 / a ≤
      ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ) := by
  have hsharp := sum_inv_ap_Icc_ge_sharp ha hab hq hr
  have ha_pos : 0 < a := by linarith
  have h1a : 0 < 1 / a := one_div_pos.mpr ha_pos
  have h2a : 2 / a = 1 / a + 1 / a := by ring
  linarith

/-- Sharp approximation `|logOddSum a b - (1 / 2) * Real.log (b / a)| ≤ 1 / a` for `a ≥ 4, b ≥ 2 * a`. -/
theorem logOddSum_approx_sharp {a b : ℝ} (ha : 4 ≤ a) (hab : 2 * a ≤ b) :
    |logOddSum a b - (1 / 2 : ℝ) * Real.log (b / a)| ≤ 1 / a := by
  have hfilt : logOddSet a b = (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % 2 = 1) := by
    unfold logOddSet; ext n; simp [Nat.odd_iff]
  have hsum_eq : logOddSum a b =
      ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % 2 = 1), (1 : ℝ) / (n : ℝ) := by
    unfold logOddSum; rw [hfilt]
  rw [hsum_eq]
  have hup := sum_inv_ap_Icc_le (a := a) (b := b) (q := 2) (r := 1) (by linarith) (by linarith) (by omega) (by omega)
  have hlo := sum_inv_ap_Icc_ge_sharp (a := a) (b := b) (q := 2) (r := 1) (by linarith) (by push_cast; linarith)
    (by omega) (by omega)
  rw [Nat.cast_ofNat] at hup hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Approximation `|logOddSum a b - (1 / 2) * Real.log (b / a)| ≤ 3 / a` for `a ≥ 4, b ≥ 2 * a`. -/
theorem logOddSum_approx {a b : ℝ} (ha : 4 ≤ a) (hab : 2 * a ≤ b) :
    |logOddSum a b - (1 / 2 : ℝ) * Real.log (b / a)| ≤ 3 / a := by
  have h := logOddSum_approx_sharp ha hab
  have hpos : 0 < 1 / a := one_div_pos.mpr (by linarith)
  have h3 : 3 / a = 3 * (1 / a) := by ring
  linarith

/-- Strictly positive lower bound `0 < logOddSum a b` whenever `4 ≤ a` and `2 * a ≤ b`. -/
theorem logOddSum_pos_of_ge_four {a b : ℝ} (ha : 4 ≤ a) (hab : 2 * a ≤ b) :
    0 < logOddSum a b := by
  have happrox := (abs_le.mp (logOddSum_approx_sharp ha hab)).1
  have ha_pos : 0 < a := by linarith
  have hba : (2 : ℝ) ≤ b / a := (le_div_iff₀ ha_pos).mpr (by linarith)
  have hlog : (1 : ℝ) / 2 < Real.log (b / a) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hba)
  have h1a : 1 / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ha
  linarith

/-- **Total Variation Bound for `logOddProb a b` Modulo `2 ^ n'`**:
for `a ≥ 4`, `b ≥ 2 * a`, `n' ≥ 1`, and `2 ^ n' ≤ a / 4`,
`∑_{r < 2^n', Odd r} |logOddProb a b (· % 2^n' = r) - 2^(-(n' - 1))| ≤ 6 * 2^n' / (a * Real.log (b / a))`. -/
theorem logOddProb_mod_two_pow_tv {a b : ℝ} {n' : ℕ} (ha : 4 ≤ a) (hab : 2 * a ≤ b)
    (hn' : 1 ≤ n') (hq : ((2 ^ n' : ℕ) : ℝ) ≤ a / 4) :
    ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
      |logOddProb a b (fun n => n % 2 ^ n' = r) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
      6 * ((2 ^ n' : ℕ) : ℝ) / (a * Real.log (b / a)) := by
  set q : ℕ := 2 ^ n'
  have hq_ge2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n' := Nat.pow_le_pow_right (by omega) hn'
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_ge8 : 8 ≤ a := by
    have hq2_R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    linarith
  have ha_pos : 0 < a := by linarith
  set L : ℝ := Real.log (b / a)
  have hL_gt : (1 : ℝ) / 2 < L := by
    have hba : (2 : ℝ) ≤ b / a := (le_div_iff₀ ha_pos).mpr (by linarith)
    exact lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hba)
  have hL_pos : 0 < L := by linarith
  set S : ℝ := logOddSum a b
  have hS_approx := logOddSum_approx_sharp ha hab
  have hS_ge : L / 4 ≤ S := by
    have hlo := (abs_le.mp hS_approx).1
    have h1a : 1 / a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) ha_ge8
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  have hzpow : (2 : ℝ) ^ (-((n' : ℤ) - 1)) = 2 / (q : ℝ) := by
    have hsub : -((n' : ℤ) - 1) = 1 - (n' : ℤ) := by ring
    rw [hsub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    simp [q]
  -- Count odd residues in `Finset.range q`: exactly `2 ^ (n' - 1)` = `q / 2`.
  have hcard_odd : ((Finset.range q).filter Odd).card * 2 = q := by
    have hbij : ((Finset.range q).filter Odd).card = 2 ^ (n' - 1) := by
      have heq_img : (Finset.range q).filter Odd =
          (Finset.range (2 ^ (n' - 1))).image (fun j => 2 * j + 1) := by
        have hq2 : q = 2 * 2 ^ (n' - 1) := by
          dsimp only [q]
          conv_lhs => rw [show n' = (n' - 1) + 1 by omega]
          rw [pow_succ']
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hr, hodd⟩
          rcases hodd with ⟨j, rfl⟩
          exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨by omega, ⟨j, rfl⟩⟩
      rw [heq_img, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    rw [hbij]
    dsimp only [q]
    conv_rhs => rw [show n' = (n' - 1) + 1 by omega]
    rw [pow_succ]
  -- Bound each odd residue `r < q` individually.
  have hper : ∀ r ∈ (Finset.range q).filter Odd,
      |logOddProb a b (fun n => n % q = r) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
        (1 + 2 / (q : ℝ)) / (a * S) := by
    intro r hr
    rw [hzpow]
    have ⟨hr_lt, hr_odd⟩ := Finset.mem_filter.mp hr
    have hr_lt' : r < q := Finset.mem_range.mp hr_lt
    -- Any `n` with `n % q = r` (`Odd r`, `2 ∣ q`) is automatically odd.
    have hfilt_eq : (logOddSet a b).filter (fun n => n % q = r) =
        (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r) := by
      unfold logOddSet
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn, _⟩, hmod⟩; exact ⟨hn, hmod⟩
      · rintro ⟨hn, hmod⟩
        refine ⟨⟨hn, ?_⟩, hmod⟩
        have h2dvd : 2 ∣ q := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨t, ht⟩
        have hdm := Nat.div_add_mod n q
        rw [hmod, ht, mul_assoc] at hdm
        have hr_mod : r % 2 = 1 := Nat.odd_iff.mp hr_odd
        exact Nat.odd_iff.mpr (by omega)
    set Sr : ℝ := ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ)
    have hprob_eq : logOddProb a b (fun n => n % q = r) = Sr / S := by
      unfold logOddProb
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simpa only [Finset.mem_filter] using (Finset.ext_iff.mp hfilt_eq n)
    have hSr_up := sum_inv_ap_Icc_le (a := a) (b := b) (q := q) (r := r) (by linarith) (by linarith) (by omega) hr_lt'
    have hSr_lo := sum_inv_ap_Icc_ge_sharp (a := a) (b := b) (q := q) (r := r) (by linarith) (by linarith)
      (by omega) hr_lt'
    have hSr_abs : |Sr - (1 / (q : ℝ)) * L| ≤ 1 / a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hprob_eq]
    have hrew : Sr / S - 2 / (q : ℝ) =
        ((Sr - (1 / (q : ℝ)) * L) - (2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)) / S := by
      field_simp [ne_of_gt hS_pos, ne_of_gt hq_pos]
      ring
    rw [hrew, abs_div, abs_of_pos hS_pos]
    have htri : |(Sr - (1 / (q : ℝ)) * L) - (2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)| ≤
        |Sr - (1 / (q : ℝ)) * L| + (2 / (q : ℝ)) * |S - (1 / 2 : ℝ) * L| := by
      calc
        |(Sr - (1 / (q : ℝ)) * L) - (2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)|
            ≤ |Sr - (1 / (q : ℝ)) * L| + |(2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)| :=
              abs_sub _ _
        _ = |Sr - (1 / (q : ℝ)) * L| + (2 / (q : ℝ)) * |S - (1 / 2 : ℝ) * L| := by
              rw [abs_mul, abs_of_pos (div_pos (by norm_num) hq_pos)]
    have hnum : |(Sr - (1 / (q : ℝ)) * L) - (2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)| ≤
        (1 + 2 / (q : ℝ)) / a := by
      have h1 := mul_le_mul_of_nonneg_left hS_approx (by positivity : (0 : ℝ) ≤ 2 / (q : ℝ))
      have h2 : 1 / a + (2 / (q : ℝ)) * (1 / a) = (1 + 2 / (q : ℝ)) / a := by ring
      linarith
    calc
      |(Sr - (1 / (q : ℝ)) * L) - (2 / (q : ℝ)) * (S - (1 / 2 : ℝ) * L)| / S
          ≤ ((1 + 2 / (q : ℝ)) / a) / S := div_le_div_of_nonneg_right hnum (le_of_lt hS_pos)
      _ = (1 + 2 / (q : ℝ)) / (a * S) := by rw [div_div]
  have hsum_le := Finset.sum_le_sum hper
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard_R : (((Finset.range q).filter Odd).card : ℝ) = (q : ℝ) / 2 := by
    have hR : ((((Finset.range q).filter Odd).card * 2 : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast hcard_odd
    push_cast at hR; linarith
  rw [hcard_R] at hsum_le
  have halg : ((q : ℝ) / 2) * ((1 + 2 / (q : ℝ)) / (a * S)) = ((q : ℝ) + 2) / (2 * a * S) := by
    field_simp [ne_of_gt hq_pos, ne_of_gt ha_pos, ne_of_gt hS_pos]
  rw [halg] at hsum_le
  have hfinal : ((q : ℝ) + 2) / (2 * a * S) ≤ 6 * (q : ℝ) / (a * L) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    have hden1 : (0 : ℝ) < 2 * a * S := by positivity
    have hden2 : (0 : ℝ) < a * L := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have h1 : ((q : ℝ) + 2) * (a * L) ≤ 2 * (q : ℝ) * (a * L) := by nlinarith
    have h3 : 6 * (q : ℝ) * (2 * a * S) ≥ 6 * (q : ℝ) * (2 * a * (L / 4)) := by nlinarith
    nlinarith
  exact le_trans hsum_le hfinal

end LogOddAndAP

/-!
## 3. First-Passage Definitions and Complete Section 2 Proof (`Prop 1.10 → Theorem 1.7 → Theorem 1.1`)
-/

section TaoSection2Reduction

open scoped Classical

/-- Tao's scaling exponent `α = 1001 / 1000`. -/
noncomputable def taoAlpha : ℝ := (1001 : ℝ) / 1000

/-- Does the Syracuse orbit of `n` ever reach a value `≤ x`? -/
def reachesLe (x : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ, (syracuseIter k n : ℝ) ≤ x

/-- First passage time `T_x(n)` into `[1, x]` (defined as `0` if `¬ reachesLe x n`). -/
noncomputable def firstPassageTime (x : ℝ) (n : ℕ) : ℕ :=
  if h : reachesLe x n then Nat.find h else 0

/-- First passage location `Pass_x(n) = syracuseIter (T_x n) n` (or `1` if `¬ reachesLe x n`). -/
noncomputable def firstPassageLoc (x : ℝ) (n : ℕ) : ℕ :=
  if h : reachesLe x n then syracuseIter (Nat.find h) n else 1

/-- Tao (2019), Proposition 1.10 (`transport`): first-passage failure probability and
total-variation stability of `firstPassageLoc x` between `[x^α, (x^α)^α]` and `[x^(α^2), (x^(α^2))^α]`. -/
def Prop110Bound : Prop :=
  ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, X₀ ≤ x →
      logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
        C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
        C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
      ∀ E : ℕ → Prop,
        |logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
         logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha) (fun N => E (firstPassageLoc x N))| ≤
          C * (Real.log x) ^ (-(1 / 5 : ℝ))

/-- Block probability `B(N₀, x)`: probability on `[x^α, (x^α)^α]` that `N` reaches `≤ x`
and its first passage location subsequently reaches `≤ N₀`. -/
noncomputable def taoGoodBlockProb (N₀ : ℕ) (x : ℝ) : ℝ :=
  logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
    (fun N => reachesLe x N ∧ ∃ k : ℕ, syracuseIter k (firstPassageLoc x N) ≤ N₀)

theorem taoAlpha_gt_one : (1 : ℝ) < taoAlpha := by
  unfold taoAlpha; norm_num

theorem taoAlpha_pos : (0 : ℝ) < taoAlpha := by
  unfold taoAlpha; norm_num

theorem firstPassageLoc_eq_syracuseIter {x : ℝ} {n : ℕ} (h : reachesLe x n) :
    firstPassageLoc x n = syracuseIter (firstPassageTime x n) n := by
  unfold firstPassageLoc firstPassageTime
  simp [h]

theorem firstPassageLoc_le {x : ℝ} {n : ℕ} (h : reachesLe x n) :
    (firstPassageLoc x n : ℝ) ≤ x := by
  unfold firstPassageLoc
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem firstPassageTime_anti {x y : ℝ} {n : ℕ} (hxy : x ≤ y) (hx : reachesLe x n) :
    firstPassageTime y n ≤ firstPassageTime x n := by
  have hy : reachesLe y n := by
    rcases hx with ⟨k, hk⟩; exact ⟨k, le_trans hk hxy⟩
  unfold firstPassageTime
  rw [dite_eq_left hy, dite_eq_left hx]
  exact Nat.find_min' hy (le_trans (Nat.find_spec hx) hxy)

/-- Orbit monotonicity of first-passage descent: if `x ≤ y`, `reachesLe x n`, and `Pass_x(n)`
eventually reaches `≤ N₀`, then `reachesLe y n` and `Pass_y(n)` also eventually reaches `≤ N₀`. -/
theorem reachesLe_and_eventually_le_mono {x y : ℝ} {N₀ n : ℕ} (hxy : x ≤ y)
    (hx : reachesLe x n) (hE : ∃ k : ℕ, syracuseIter k (firstPassageLoc x n) ≤ N₀) :
    reachesLe y n ∧ ∃ k : ℕ, syracuseIter k (firstPassageLoc y n) ≤ N₀ := by
  have hy : reachesLe y n := by
    rcases hx with ⟨k, hk⟩; exact ⟨k, le_trans hk hxy⟩
  refine ⟨hy, ?_⟩
  rcases hE with ⟨k, hk⟩
  have htle : firstPassageTime y n ≤ firstPassageTime x n := firstPassageTime_anti hxy hx
  refine ⟨k + (firstPassageTime x n - firstPassageTime y n), ?_⟩
  rw [firstPassageLoc_eq_syracuseIter hy, syracuseIter_add k,
    ← syracuseIter_add (firstPassageTime x n - firstPassageTime y n)]
  have hsum : firstPassageTime x n - firstPassageTime y n + firstPassageTime y n =
      firstPassageTime x n := Nat.sub_add_cancel htle
  rw [hsum, ← firstPassageLoc_eq_syracuseIter hx]
  exact hk

/-- **Section 2 One-Step Recursion (`B_step`)**:
for any `1 ≤ x`, `Prop110Bound`'s failure and stability estimates at `x` imply
`taoGoodBlockProb N₀ x - 2 * C * (Real.log x) ^ (-(1/5)) ≤ taoGoodBlockProb N₀ (x ^ taoAlpha)`. -/
theorem B_step {C x : ℝ} {N₀ : ℕ} (hx1 : 1 ≤ x)
    (hfail2 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => ¬ reachesLe x N) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)))
    (hstab : |logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
        (fun N => ∃ k : ℕ, syracuseIter k (firstPassageLoc x N) ≤ N₀) -
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => ∃ k : ℕ, syracuseIter k (firstPassageLoc x N) ≤ N₀)| ≤
      C * (Real.log x) ^ (-(1 / 5 : ℝ))) :
    taoGoodBlockProb N₀ x - 2 * C * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤
      taoGoodBlockProb N₀ (x ^ taoAlpha) := by
  have hx_nn : 0 ≤ x := by linarith
  have hsq : (x ^ taoAlpha) ^ taoAlpha = x ^ (taoAlpha ^ 2) := by
    rw [← Real.rpow_mul hx_nn, sq]
  have hle_xa : x ≤ x ^ taoAlpha := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le hx1 (le_of_lt taoAlpha_gt_one)
  let E : ℕ → Prop := fun m => ∃ k : ℕ, syracuseIter k m ≤ N₀
  have h1 : taoGoodBlockProb N₀ x ≤
      logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) :=
    logOddProb_mono _ _ (fun _ h => h.2)
  have h2 : logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => E (firstPassageLoc x N)) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    (abs_le.mp hstab).2
  have h3 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => E (firstPassageLoc x N)) ≤
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => reachesLe x N ∧ E (firstPassageLoc x N)) +
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => ¬ reachesLe x N) := by
    refine le_trans (logOddProb_mono _ _ fun N hEN => ?_) (logOddProb_or_le _ _ _ _)
    by_cases hr : reachesLe x N
    · exact Or.inl ⟨hr, hEN⟩
    · exact Or.inr hr
  have h4 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => reachesLe x N ∧ E (firstPassageLoc x N)) ≤
      taoGoodBlockProb N₀ (x ^ taoAlpha) := by
    unfold taoGoodBlockProb
    rw [hsq]
    exact logOddProb_mono _ _ (fun N h => reachesLe_and_eventually_le_mono hle_xa h.1 h.2)
  linarith

private theorem four_le_two_pow_1001 : (4 : ℝ) ≤ (2 : ℝ) ^ 1001 := by
  calc
    (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ (1001 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 2 ≤ 1001)

private theorem one_lt_two_pow_1001 : (1 : ℝ) < (2 : ℝ) ^ 1001 :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) four_le_two_pow_1001

private theorem two_mul_le_rpow_taoAlpha {y : ℝ} (hy : (2 : ℝ) ^ 1001 ≤ y) :
    2 * y ≤ y ^ taoAlpha := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy (by norm_num)
  have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
    have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
    rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hy_pos)
  linarith only [hmul]

private theorem rpow_ge_base_of_ge_one {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    x ≤ x ^ t := by
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ t := Real.rpow_le_rpow_of_exponent_le hx ht

private theorem logOddSum_block_pos {y : ℝ} (hy : (2 : ℝ) ^ 1001 ≤ y) :
    0 < logOddSum y (y ^ taoAlpha) := by
  have hy4 : 4 ≤ y := le_trans four_le_two_pow_1001 hy
  exact logOddSum_pos_of_ge_four hy4 (two_mul_le_rpow_taoAlpha hy)

private theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hg := geom_sum_mul q n
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hneg : (∑ k ∈ Finset.range n, q ^ k) * (1 - q) = 1 - q ^ n := by
    have := neg_inj.mpr hg
    linarith
  linarith

/-- **Section 2 Geometric Telescoping (`tao_block_tail_of_prop110`)**:
from `Prop110Bound`, for all sufficiently large cutoffs `N₀` (`X₁ ^ taoAlpha ≤ N₀`) and ALL
`x ≥ N₀`, the logarithmic probability on `[x, x ^ taoAlpha]` that the Syracuse orbit never drops
to `≤ N₀` is bounded by `C' * (Real.log N₀) ^ (-(1/5))`. -/
theorem tao_block_tail_of_prop110 (h110 : Prop110Bound) :
    ∃ X₁ : ℝ, (2 : ℝ) ^ 1001 ≤ X₁ ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ N₀ : ℕ, X₁ ^ taoAlpha ≤ (N₀ : ℝ) →
        ∀ x : ℝ, (N₀ : ℝ) ≤ x →
          logOddProb x (x ^ taoAlpha) (fun N => ∀ k : ℕ, N₀ < syracuseIter k N) ≤
            C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases h110 with ⟨X₀, hX₀, C, hC, hbound⟩
  set X₁ : ℝ := max X₀ ((2 : ℝ) ^ 1001)
  have hX₁_ge2 : (2 : ℝ) ^ 1001 ≤ X₁ := le_max_right _ _
  have hX₁_geX₀ : X₀ ≤ X₁ := le_max_left _ _
  have hX₁_gt1 : 1 < X₁ := lt_of_lt_of_le one_lt_two_pow_1001 hX₁_ge2
  have hX₁_pos : 0 < X₁ := lt_trans zero_lt_one hX₁_gt1
  set q : ℝ := taoAlpha ^ (-(1 / 5 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos taoAlpha_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg taoAlpha_gt_one (by norm_num)
  have h1q_pos : 0 < 1 - q := by linarith only [hq_lt1]
  set C' : ℝ := (C + 2 * C / (1 - q)) * taoAlpha ^ ((1 : ℝ) / 5)
  have hC'_pos : 0 < C' := mul_pos (by positivity) (Real.rpow_pos_of_pos taoAlpha_pos _)
  refine ⟨X₁, hX₁_ge2, C', hC'_pos, fun N₀ hN₀ x hx => ?_⟩
  have hN₀_ge_X₁ : X₁ ≤ (N₀ : ℝ) :=
    le_trans (rpow_ge_base_of_ge_one (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₁_gt1 hN₀_ge_X₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hx_gt1 : 1 < x := lt_of_lt_of_le hN₀_gt1 hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  -- Find minimal `J : ℕ` with `x ^ ((taoAlpha ^ (J + 1))⁻¹) ≤ N₀`.
  have hexJ : ∃ m : ℕ, x ^ ((taoAlpha ^ (m + 1))⁻¹) ≤ (N₀ : ℝ) := by
    have htend : Filter.Tendsto (fun m : ℕ => taoAlpha ^ m) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) (Real.log x / Real.log (N₀ : ℝ))
    refine ⟨m, ?_⟩
    have hm1 : Real.log x / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) := by
      have hmono : taoAlpha ^ m ≤ taoAlpha ^ (m + 1) := by
        rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m]
      exact le_trans (hm m le_rfl) hmono
    have hlog_le : Real.log (x ^ ((taoAlpha ^ (m + 1))⁻¹)) ≤ Real.log (N₀ : ℝ) := by
      rw [Real.log_rpow hx_pos, inv_mul_eq_div, div_le_iff₀ (pow_pos taoAlpha_pos (m + 1))]
      have h1 := (div_le_iff₀ hlogN₀_pos).mp hm1
      linarith only [h1]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx_pos _) hN₀_pos).mp hlog_le
  set J : ℕ := Nat.find hexJ
  set x₀ : ℝ := x ^ ((taoAlpha ^ (J + 1))⁻¹)
  have hx₀_le_N₀ : x₀ ≤ (N₀ : ℝ) := Nat.find_spec hexJ
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hx_pos _
  have hN₀_le_x₀a : (N₀ : ℝ) ≤ x₀ ^ taoAlpha := by
    have hpow_eq : x₀ ^ taoAlpha = x ^ ((taoAlpha ^ J)⁻¹) := by
      dsimp only [x₀]
      rw [← Real.rpow_mul (le_of_lt hx_pos)]
      congr 1
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt taoAlpha_pos), mul_one]
    rw [hpow_eq]
    cases hJ : J with
    | zero =>
      simp only [pow_zero, inv_one, Real.rpow_one]; exact hx
    | succ j =>
      have hnot := Nat.find_min hexJ (by omega : j < J)
      exact le_of_lt (not_le.mp hnot)
  have hX₁_le_x₀ : X₁ ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) (le_trans hN₀ hN₀_le_x₀a)
      (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hX₁_pos),
      ← Real.rpow_mul (le_of_lt hx₀_pos),
      mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one, Real.rpow_one] at hpow
  have hN₀inv_le_x₀ : (N₀ : ℝ) ^ (taoAlpha⁻¹) ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) hN₀_le_x₀a (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hx₀_pos),
      mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one] at hpow
  have hx₀_gt1 : 1 < x₀ := lt_of_lt_of_le hX₁_gt1 hX₁_le_x₀
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_gt1
  -- Define geometric ladder `u k = x₀ ^ (taoAlpha ^ k)` for `0 ≤ k ≤ J`.
  let u : ℕ → ℝ := fun k => x₀ ^ (taoAlpha ^ k)
  have hu_ge_X₁ : ∀ k, X₁ ≤ u k := by
    intro k
    have h1 : (1 : ℝ) ≤ taoAlpha ^ k := one_le_pow₀ (le_of_lt taoAlpha_gt_one)
    exact le_trans hX₁_le_x₀ (rpow_ge_base_of_ge_one (le_of_lt hx₀_gt1) h1)
  have hu_step : ∀ k, u (k + 1) = (u k) ^ taoAlpha := by
    intro k
    dsimp only [u]
    rw [← Real.rpow_mul (le_of_lt hx₀_pos), pow_succ]
  have hu_log_rpow : ∀ k, (Real.log (u k)) ^ (-(1 / 5 : ℝ)) =
      q ^ k * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
    intro k
    dsimp only [u, q]
    rw [Real.log_rpow hx₀_pos, Real.mul_rpow (le_of_lt (pow_pos taoAlpha_pos k)) (le_of_lt hlogx₀_pos)]
    congr 1
    rw [← Real.rpow_natCast taoAlpha k, ← Real.rpow_mul (le_of_lt taoAlpha_pos),
      mul_comm (k : ℝ), Real.rpow_mul (le_of_lt taoAlpha_pos), Real.rpow_natCast]
  -- Telescope `B_step` from `k = 0` to `k = J`.
  have htele : ∀ k : ℕ,
      taoGoodBlockProb N₀ x₀ -
        2 * C * (∑ j ∈ Finset.range k, q ^ j) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
        taoGoodBlockProb N₀ (u k) := by
    intro k
    induction k with
    | zero =>
      simp [u]
    | succ k ih =>
      have huk_geX₀ : X₀ ≤ u k := le_trans hX₁_geX₀ (hu_ge_X₁ k)
      have huk_ge1 : 1 ≤ u k := le_of_lt (lt_of_lt_of_le hX₁_gt1 (hu_ge_X₁ k))
      have ⟨_, hfail2, hstab_all⟩ := hbound (u k) huk_geX₀
      have hstep := B_step (N₀ := N₀) huk_ge1 hfail2
        (hstab_all (fun m => ∃ j : ℕ, syracuseIter j m ≤ N₀))
      rw [← hu_step k, hu_log_rpow k] at hstep
      rw [Finset.sum_range_succ]
      linarith
  have hJ_bound := htele J
  -- Base case at `x₀`: since `x₀ ≤ N₀`, `reachesLe x₀ N` implies `Pass_{x₀}(N) ≤ N₀`.
  have hbase : 1 - C * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤ taoGoodBlockProb N₀ x₀ := by
    have ⟨hfail1, _, _⟩ := hbound x₀ (le_trans hX₁_geX₀ hX₁_le_x₀)
    have hsum_pos : 0 < logOddSum (x₀ ^ taoAlpha) ((x₀ ^ taoAlpha) ^ taoAlpha) :=
      logOddSum_block_pos (le_trans hX₁_ge2
        (le_trans hX₁_le_x₀ (rpow_ge_base_of_ge_one (le_of_lt hx₀_gt1) (le_of_lt taoAlpha_gt_one))))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => reachesLe x₀ N)
    have hmono : logOddProb (x₀ ^ taoAlpha) ((x₀ ^ taoAlpha) ^ taoAlpha) (fun N => reachesLe x₀ N) ≤
        taoGoodBlockProb N₀ x₀ := by
      unfold taoGoodBlockProb
      apply logOddProb_mono
      intro N hr
      refine ⟨hr, 0, ?_⟩
      rw [syracuseIter_zero]
      exact Nat.cast_le.mp (le_trans (firstPassageLoc_le hr) hx₀_le_N₀)
    linarith
  -- Identify `(u J) ^ taoAlpha = x`.
  have huJ_a : (u J) ^ taoAlpha = x := by
    dsimp only [u, x₀]
    rw [← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_mul (le_of_lt hx_pos)]
    have hexp : (taoAlpha ^ (J + 1))⁻¹ * taoAlpha ^ J * taoAlpha = 1 := by
      rw [mul_assoc, ← pow_succ, inv_mul_cancel₀ (ne_of_gt (pow_pos taoAlpha_pos (J + 1)))]
    rw [hexp, Real.rpow_one]
  -- Relate `taoGoodBlockProb N₀ (u J)` to the bad-orbit tail on `[x, x ^ taoAlpha]`.
  have htail_le :
      logOddProb x (x ^ taoAlpha) (fun N => ∀ k : ℕ, N₀ < syracuseIter k N) ≤
        1 - taoGoodBlockProb N₀ (u J) := by
    have hsum_pos : 0 < logOddSum x (x ^ taoAlpha) :=
      logOddSum_block_pos (le_trans hX₁_ge2 (le_trans hN₀_ge_X₁ hx))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => ∀ k : ℕ, N₀ < syracuseIter k N)
    have hgood_le : taoGoodBlockProb N₀ (u J) ≤
        logOddProb x (x ^ taoAlpha) (fun N => ¬ ∀ k : ℕ, N₀ < syracuseIter k N) := by
      unfold taoGoodBlockProb
      rw [huJ_a]
      apply logOddProb_mono
      intro N ⟨hr, k, hk⟩ hforall
      rw [firstPassageLoc_eq_syracuseIter hr, ← syracuseIter_add] at hk
      have := hforall (k + firstPassageTime (u J) N)
      omega
    linarith only [hcompl, hgood_le]
  -- Compare `(Real.log x₀) ^ (-1/5)` with `(Real.log N₀) ^ (-1/5)`.
  have hlog_comp : (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
      taoAlpha ^ ((1 : ℝ) / 5) * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have hlog_ge : taoAlpha⁻¹ * Real.log (N₀ : ℝ) ≤ Real.log x₀ := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN₀_pos _) hN₀inv_le_x₀
      rwa [Real.log_rpow hN₀_pos] at h
    have hrpow := Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr taoAlpha_pos) hlogN₀_pos) hlog_ge (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    rw [Real.mul_rpow (le_of_lt (inv_pos.mpr taoAlpha_pos)) (le_of_lt hlogN₀_pos),
      Real.inv_rpow (le_of_lt taoAlpha_pos), ← Real.rpow_neg (le_of_lt taoAlpha_pos), neg_neg] at hrpow
    exact hrpow
  have hgeom := geom_sum_le_inv_one_sub (le_of_lt hq_pos) hq_lt1 J
  have hlogx₀_rpow_pos : 0 < (Real.log x₀) ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_pos_of_pos hlogx₀_pos _
  have hcomb1 : 1 - taoGoodBlockProb N₀ (u J) ≤
      (C + 2 * C / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
    have hmul : 2 * C * (∑ j ∈ Finset.range J, q ^ j) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
        (2 * C / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ 2 * C)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogx₀_rpow_pos)
      have hrew : 2 * C * (1 / (1 - q)) = 2 * C / (1 - q) := by ring
      rwa [hrew] at h2
    linarith
  have hcomb2 : (C + 2 * C / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
      C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have hcoeff_nn : 0 ≤ C + 2 * C / (1 - q) := by positivity
    have h := mul_le_mul_of_nonneg_left hlog_comp hcoeff_nn
    dsimp only [C']
    linarith
  exact le_trans htail_le (le_trans hcomb1 hcomb2)

private theorem log_le_harmonicSum {X : ℕ} (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ harmonicSum X := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := log_diff_le_inv_step hn_pos (by norm_num : (0 : ℝ) < 1)
    push_cast
    simpa using h
  have hsum : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
      harmonicSum X := by
    unfold harmonicSum
    exact Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.mp hn).1
  have htele : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log ((X + 1 : ℕ) : ℝ) := by
    have hrange : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        ∑ j ∈ Finset.range X, (Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro n hn; simp only [Finset.mem_Icc] at hn
        have : n - 1 + 1 = n := by omega
        rw [this]
    rw [hrange, Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) X]
    simp
  have hmono : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith)
  linarith

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith only [hunion, hinter, ih]

/-- **Tao (2019), Theorem 1.7 (`main-alt`) from Proposition 1.10**:
assuming `Prop110Bound`, for all sufficiently large cutoffs `N₀`, the upper logarithmic density
of odd integers whose Syracuse orbit stays strictly above `N₀` decays as
`≤ C'' * (Real.log N₀) ^ (-(1/5))`. -/
theorem tao_theorem_1_7_of_prop110 (h110 : Prop110Bound) :
    ∃ X₁ : ℝ, (2 : ℝ) ^ 1001 ≤ X₁ ∧ ∃ C'' : ℝ, 0 < C'' ∧
      ∀ N₀ : ℕ, X₁ ^ taoAlpha ≤ (N₀ : ℝ) →
        upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n) ≤
          C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_block_tail_of_prop110 h110 with ⟨X₁, hX₁_ge2, C', hC'_pos, hblock⟩
  set C'' : ℝ := taoAlpha * C'
  have hC''_pos : 0 < C'' := mul_pos taoAlpha_pos hC'_pos
  refine ⟨X₁, hX₁_ge2, C'', hC''_pos, fun N₀ hN₀ => ?_⟩
  have hX₁_gt1 : 1 < X₁ := lt_of_lt_of_le one_lt_two_pow_1001 hX₁_ge2
  have hN₀_ge_X₁ : X₁ ≤ (N₀ : ℝ) :=
    le_trans (rpow_ge_base_of_ge_one (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_ge2 : (2 : ℝ) ^ 1001 ≤ (N₀ : ℝ) := le_trans hX₁_ge2 hN₀_ge_X₁
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₁_gt1 hN₀_ge_X₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  set A_bad : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n
  -- Prove `logWeight A_bad X ≤ harmonicSum N₀ + C'' * (log N₀)^(-1/5) * harmonicSum X` for all `X > N₀`.
  have hweight : ∀ X : ℕ, N₀ < X →
      logWeight A_bad X ≤
        harmonicSum N₀ + C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
    intro X hX_gt
    have hX1 : 1 ≤ X := by
      have : 1 ≤ N₀ := by
        have : (1 : ℝ) < (N₀ : ℝ) := hN₀_gt1
        exact_mod_cast le_of_lt this
      omega
    -- Split `Finset.Icc 1 X` into `[1, N₀]` and `[N₀ + 1, X]`.
    have hsplit : logWeight A_bad X ≤
        harmonicSum N₀ +
          ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight harmonicSum
      let S1 := (Finset.Icc 1 X).filter A_bad
      let S2 := (Finset.Icc (N₀ + 1) X).filter A_bad
      have hEq1 : ∑ n ∈ @Finset.filter ℕ A_bad (fun a => Classical.propDecidable (A_bad a)) (Finset.Icc 1 X),
          (1 : ℝ) / (n : ℝ) = ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_congr (by ext x; simp [S1]) (fun _ _ => rfl)
      have hsub : S1 ⊆ Finset.Icc 1 N₀ ∪ S2 := by
        intro n hn
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hle : n ≤ N₀
        · exact Or.inl ⟨hn.1.1, hle⟩
        · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      have hdisj : Disjoint (Finset.Icc 1 N₀) S2 := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [S2, Finset.mem_Icc, Finset.mem_filter] at h1 h2
        omega
      calc
        ∑ n ∈ @Finset.filter ℕ A_bad (fun a => Classical.propDecidable (A_bad a)) (Finset.Icc 1 X),
            (1 : ℝ) / (n : ℝ)
            = ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := hEq1
        _ ≤ ∑ n ∈ Finset.Icc 1 N₀ ∪ S2, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ n ∈ Finset.Icc 1 N₀, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ S2, (1 : ℝ) / (n : ℝ)) :=
              Finset.sum_union hdisj
    -- Define geometric blocks `a j = N₀ ^ (taoAlpha ^ j)`, `b j = a j ^ taoAlpha = a (j + 1)`.
    let a : ℕ → ℝ := fun j => (N₀ : ℝ) ^ (taoAlpha ^ j)
    have ha_step : ∀ j, a j ^ taoAlpha = a (j + 1) := by
      intro j; dsimp only [a]; rw [← Real.rpow_mul (le_of_lt hN₀_pos), pow_succ]
    have ha_ge_N₀ : ∀ j, (N₀ : ℝ) ≤ a j := fun j =>
      rpow_ge_base_of_ge_one (le_of_lt hN₀_gt1) (one_le_pow₀ (le_of_lt taoAlpha_gt_one))
    have ha_ge2 : ∀ j, (2 : ℝ) ^ 1001 ≤ a j := fun j => le_trans hN₀_ge2 (ha_ge_N₀ j)
    have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le (by positivity) (ha_ge2 j)
    -- Choose minimal `M : ℕ` with `(X : ℝ) ≤ a (M + 1)`.
    have hexM : ∃ m : ℕ, (X : ℝ) ≤ a (m + 1) := by
      have htend : Filter.Tendsto (fun m : ℕ => taoAlpha ^ m) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) (Real.log (X : ℝ) / Real.log (N₀ : ℝ))
      refine ⟨m, ?_⟩
      have hm1 : Real.log (X : ℝ) / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) := by
        have hmono : taoAlpha ^ m ≤ taoAlpha ^ (m + 1) := by
          rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m]
        exact le_trans (hm m le_rfl) hmono
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (a (m + 1)) := by
        dsimp only [a]; rw [Real.log_rpow hN₀_pos]
        exact (div_le_iff₀ hlogN₀_pos).mp hm1
      exact (Real.log_le_log_iff (Nat.cast_pos.mpr hX1) (ha_pos (m + 1))).mp hlog_le
    set M : ℕ := Nat.find hexM
    have hX_le_aM1 : (X : ℝ) ≤ a (M + 1) := Nat.find_spec hexM
    have haM_lt_X : a M < (X : ℝ) := by
      cases hM : M with
      | zero =>
        simp only [a, pow_zero, Real.rpow_one]; exact_mod_cast hX_gt
      | succ m =>
        exact not_le.mp (Nat.find_min hexM (by omega : m < M))
    have haM1_lt_Xa : a (M + 1) < (X : ℝ) ^ taoAlpha := by
      rw [← ha_step M]
      exact Real.rpow_lt_rpow (le_of_lt (ha_pos M)) haM_lt_X taoAlpha_pos
    -- Cover `(Icc (N₀ + 1) X).filter A_bad` by `Finset.biUnion` over `j ∈ range (M + 1)`.
    let blk : ℕ → Finset ℕ := fun j =>
      (logOddSet (a j) (a j ^ taoAlpha)).filter (fun n => ∀ k : ℕ, N₀ < syracuseIter k n)
    have hcov : (Finset.Icc (N₀ + 1) X).filter A_bad ⊆ (Finset.range (M + 1)).biUnion blk := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, A_bad] at hn
      have hn_gt_N₀ : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₀ < n)
      have hn_le_aM1 : (n : ℝ) ≤ a (M + 1) :=
        le_trans (Nat.cast_le.mpr hn.1.2) hX_le_aM1
      have hexj : ∃ j : ℕ, (n : ℝ) ≤ a (j + 1) := ⟨M, hn_le_aM1⟩
      set j := Nat.find hexj
      have hj_le_M : j ≤ M := Nat.find_min' hexj hn_le_aM1
      have hn_le_bj : (n : ℝ) ≤ a j ^ taoAlpha := by
        rw [ha_step j]; exact Nat.find_spec hexj
      have haj_le_n : a j ≤ (n : ℝ) := by
        cases hj : j with
        | zero =>
          simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hn_gt_N₀
        | succ j' =>
          exact le_of_lt (not_le.mp (Nat.find_min hexj (by omega : j' < j)))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M), ?_⟩
      simp only [blk, logOddSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.ceil_le.mpr haj_le_n, Nat.le_floor hn_le_bj⟩, hn.2.1⟩, hn.2.2⟩
    have hsum_cov :
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) ≤
          ∑ j ∈ Finset.range (M + 1), ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) := by
      calc
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ)
            ≤ ∑ n ∈ (Finset.range (M + 1)).biUnion blk, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ ≤ ∑ j ∈ Finset.range (M + 1), ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) :=
              sum_biUnion_le_of_nonneg (Finset.range (M + 1)) blk (fun n : ℕ => (1 : ℝ) / (n : ℝ))
                (fun _ => by positivity)
    -- Bound each block `j` using `hblock` and `logOddSum_approx_sharp`.
    have hper_j : ∀ j ∈ Finset.range (M + 1),
        ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) ≤
          (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
            (Real.log (a (j + 1)) - Real.log (a j)) := by
      intro j _
      have htail_j := hblock N₀ hN₀ (a j) (ha_ge_N₀ j)
      have hS_pos : 0 < logOddSum (a j) (a j ^ taoAlpha) := logOddSum_block_pos (ha_ge2 j)
      have hblk_eq : ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) =
          logOddProb (a j) (a j ^ taoAlpha) (fun n => ∀ k : ℕ, N₀ < syracuseIter k n) *
            logOddSum (a j) (a j ^ taoAlpha) := by
        unfold logOddProb blk
        exact (div_mul_cancel₀ _ (ne_of_gt hS_pos)).symm
      rw [hblk_eq]
      have hS_le_log : logOddSum (a j) (a j ^ taoAlpha) ≤
          Real.log (a (j + 1)) - Real.log (a j) := by
        have h4 : 4 ≤ a j := le_trans four_le_two_pow_1001 (ha_ge2 j)
        have hup := (abs_le.mp (logOddSum_approx_sharp h4 (two_mul_le_rpow_taoAlpha (ha_ge2 j)))).2
        rw [ha_step j, Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j))] at hup
        rw [ha_step j]
        -- Show `1 / a j ≤ (1/2) * (Real.log (a (j + 1)) - Real.log (a j))`.
        have hlog_diff : Real.log (a (j + 1)) - Real.log (a j) ≥ 1 / 2 := by
          rw [← Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j)), ← ha_step j]
          have h2le : (2 : ℝ) ≤ a j ^ taoAlpha / a j :=
            (le_div_iff₀ (ha_pos j)).mpr (by linarith only [two_mul_le_rpow_taoAlpha (ha_ge2 j)])
          exact le_of_lt (lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) h2le))
        have h1a : 1 / a j ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
        linarith only [hup, hlog_diff, h1a]
      calc
        logOddProb (a j) (a j ^ taoAlpha) (fun n => ∀ k : ℕ, N₀ < syracuseIter k n) *
            logOddSum (a j) (a j ^ taoAlpha)
            ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * logOddSum (a j) (a j ^ taoAlpha) :=
              mul_le_mul_of_nonneg_right htail_j (le_of_lt hS_pos)
        _ ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
              (Real.log (a (j + 1)) - Real.log (a j)) :=
              mul_le_mul_of_nonneg_left hS_le_log (by positivity)
    have hsum_blk := Finset.sum_le_sum hper_j
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.log (a j)) (M + 1)] at hsum_blk
    have htele_log : Real.log (a (M + 1)) - Real.log (a 0) ≤ taoAlpha * harmonicSum X := by
      have ha0_nn : 0 ≤ Real.log (a 0) := by
        simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hlogN₀_pos
      have htop : Real.log (a (M + 1)) ≤ taoAlpha * Real.log (X : ℝ) := by
        have h := Real.log_le_log (ha_pos (M + 1)) (le_of_lt haM1_lt_Xa)
        rwa [Real.log_rpow (Nat.cast_pos.mpr hX1)] at h
      have hH := log_le_harmonicSum hX1
      have hmul := mul_le_mul_of_nonneg_left hH (le_of_lt taoAlpha_pos)
      linarith only [ha0_nn, htop, hmul]
    have hfinal_tail :
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) ≤
          C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
      calc
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ)
            ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
                (Real.log (a (M + 1)) - Real.log (a 0)) := le_trans hsum_cov hsum_blk
        _ ≤ (C' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * (taoAlpha * harmonicSum X) :=
              mul_le_mul_of_nonneg_left htele_log (by positivity)
        _ = C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
              dsimp only [C'']; ring
    linarith only [hsplit, hfinal_tail]
  -- Take `limsup` as `X → ∞` using `harmonicSum_tendsto_atTop`.
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨X₂, hX₂⟩ :=
    (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) (harmonicSum N₀ / ε + 1)
  apply upperLogDensity_le_of_eventually
  refine ⟨max X₂ (N₀ + 1), fun X hX => ?_⟩
  have hX_gt : N₀ < X := by have := le_trans (le_max_right _ _) hX; omega
  have hX1 : 1 ≤ X := by omega
  have hHX_pos : 0 < harmonicSum X := harmonicSum_pos hX1
  have hw := hweight X hX_gt
  have hdiv : logRatio A_bad X ≤
      harmonicSum N₀ / harmonicSum X + C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    unfold logRatio
    have h1 := div_le_div_of_nonneg_right hw (le_of_lt hHX_pos)
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hHX_pos)] at h1
    exact h1
  have hsmall : harmonicSum N₀ / harmonicSum X ≤ ε := by
    rw [div_le_iff₀ hHX_pos]
    have hbig : harmonicSum N₀ / ε < harmonicSum X := by
      have := hX₂ X (le_trans (le_max_left _ _) hX)
      linarith
    have := (div_lt_iff₀ hε).mp hbig
    linarith
  linarith

/-- **Full Tao (2019) Theorem 1.1 from Proposition 1.10 (`tao_2019_of_prop110`)**:
assuming `Prop110Bound`, for EVERY diverging function `f : ℕ → ℝ` (`f n → +∞`), the set of
natural numbers whose Collatz orbit drops below `f n` has logarithmic density `1`. -/
theorem tao_2019_of_prop110 (h110 : Prop110Bound)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
  rcases tao_theorem_1_7_of_prop110 h110 with ⟨X₁, hX₁_ge2, C'', hC''_pos, h17⟩
  apply tao_reduction_to_syracuse_cutoff _ hf
  intro ε hε
  let B : ℝ := (C'' / ε + 1) ^ 5
  let N₀ : ℕ := max ⌈X₁ ^ taoAlpha⌉₊ (⌈Real.exp B⌉₊ + 2)
  have hN₀_ge_X₁a : X₁ ^ taoAlpha ≤ (N₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))
  have hN₀_gt_expB : Real.exp B < (N₀ : ℝ) := by
    have h1 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp B⌉₊ : ℝ) + 2 ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right ⌈X₁ ^ taoAlpha⌉₊ _
    linarith
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans (Real.exp_pos B) hN₀_gt_expB
  have hB_lt_log : B < Real.log (N₀ : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos B) hN₀_gt_expB
    rwa [Real.log_exp] at h
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hpow_lt : (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) < ε / C'' := by
    have hrpow : (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) ≤ B ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB_pos (le_of_lt hB_lt_log) (by norm_num)
    have hB_eval : B ^ (-(1 / 5 : ℝ)) = (C'' / ε + 1)⁻¹ := by
      dsimp only [B]
      rw [← Real.rpow_natCast (C'' / ε + 1) 5, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
    have hlt : (C'' / ε + 1)⁻¹ < ε / C'' := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have hrew : (ε / C'') * (C'' / ε + 1) = 1 + ε / C'' := by
        field_simp [ne_of_gt hC''_pos, ne_of_gt hε]
      rw [hrew]
      linarith [div_pos hε hC''_pos]
    linarith
  refine ⟨N₀ + 1, ?_⟩
  have hpred_eq : (fun n => Odd n ∧ ∀ k : ℕ, N₀ + 1 ≤ syracuseIter k n) =
      (fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n) := by
    funext n; apply propext; simp only [Nat.succ_le_iff]
  rw [hpred_eq]
  have hdens := h17 N₀ hN₀_ge_X₁a
  have hmul : C'' * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) < ε := by
    have h := mul_lt_mul_of_pos_left hpow_lt hC''_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hC''_pos)] at h
  linarith

end TaoSection2Reduction

end
