module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-!
# Exact Minimal `2`-Adic Mealy Transducers, Synchronizing Words, `T^k` Prefix-Tree Coalescence,
# Parity-Cylinder Minimal DFAs, & Coefficient Stopping-Time Automata

This module develops an unconditional, self-contained automata-theoretic and symbolic-dynamics
theory for the compressed Collatz map `T = compStep` and general odd-affine maps `g_{M, c}(n) = M n + c`
over LSB-first and MSB-first binary streams:

1. **Part 1 — General Odd-Affine Carry Mealy Transducer `g_{M, c}(n) = M n + c`** (`M ≥ 1`,
   in particular all odd `M ≥ 3`, and every initial carry `0 ≤ c < M`):
   - Exact bit-by-bit LSB-first transduction correctness on all `w : List Bool`
     (`affCarry_evalLSB_correct`, `affCarry_exact_with_flush`).
   - Universal exact state reachability (`affCarry_all_states_reachable`) and **Universal Exact
     State Minimality `= M`** across all finite Mealy machines (`affCarry_minimal_state_count`).
   - **Universal Exact Minimal Synchronizing-Word Length `= Nat.clog 2 M = ⌈log_2 M⌉`**:
     `0^L` synchronizes all `M` states iff `Nat.clog 2 M ≤ L` (`affCarry_zeros_sync_iff`), and
     by a 5-line 2-to-1 fiber pigeonhole inequality NO binary word `w` of length `< Nat.clog 2 M`
     can synchronize `g_{M, c}` (`affCarry_no_shorter_sync_word`, `affCarry_exact_min_sync_length`),
     certified explicitly for `M ∈ {3, 5, 7, 9, 27} → (2, 3, 3, 4, 5)`.

2. **Part 2 — Exact `2^k T^k` LSB-First Mealy Transducer & `k = 4` Collatz Coalescence Collapse**:
   - Exact LSB-first Mealy transducer `CollatzTkState k` with `(2^k - 1)` prefix states and
     `(3^(k + 1) - 1) / 2` carry-run states (`collatzTkState_card`, `collatzTk_evalLSB_correct`,
     `collatzTk_all_states_reachable`).
   - **Universal All-`k` Mealy-Equivalence Classification (`collatzTk_mealy_equiv_iff`)**:
     zero `run–run` merges, zero `pre–run` merges, zero cross-depth `pre–pre` merges, and exact
     same-depth `pre–pre` equivalence iff `(compOddCount k, compIter k)` agrees across all
     `2^(k - s)` extensions.
   - **Exact Collatz Prefix-Tree Coalescence**: universal algebraic identity
     `T^3(8 m + 4) = T^3(8 m + 5) = 3 m + 2` (`compIter_three_coalesce_4_5`), proving non-minimality
     for all `k ≥ 4`, plus exact certified global minimal state counts for `k = 1..5`:
     `5, 16, 47, 135, 390` (0 merges for `k ≤ 3`, 1 merge at `k = 4`, 5 merges at `k = 5`).

3. **Part 3 — Universal Exact Minimal DFA Theorem for ALL Parity Cylinders `C_w`**:
   - For EVERY `k ≥ 1` and EVERY parity prefix `w : Fin k → Bool`:
     * **LSB-first exact minimal DFA = `k + 2` states** (`parityCylinder_lsb_exact_minimal_dfa`),
     * **MSB-first exact minimal DFA = `k + 1` states** (`parityCylinder_msb_exact_minimal_dfa`,
       exact KMP suffix-prefix automaton of the unique Terras residue `r_w mod 2^k`, NOT `2^k`).

4. **Part 4 — Coefficient Stopping-Time DFA `L_k^{coeff}` Complexity & Empty-Class Rigidity**:
   - Exact `mod 2^k` periodicity linked directly to `HasFiniteCoeffStoppingTime` & `coeffStoppingTime`.
   - Universal dyadic-interval empty-class obstruction (`coeffStop_empty_of_no_pow_three_in_dyadic`),
     proving `L_k^{coeff} = ∅` (exact minimal DFA = `1` state) for `k ∈ {3, 6, 9, 11}`.
   - Certified exact global minimal LSB and MSB DFA state counts across `k = 1..11`:
     LSB `3, 4, 1, 6, 9, 1, 12, 20, 1, 33, 1`; MSB `2, 3, 1, 5, 10, 1, 18, 37, 1, 83, 1`,
     demonstrating the exact LSB-vs-MSB complexity reversal starting at `k = 5` (`9 < 10`).

5. **Part 5 — Master Capstone**: `collatz_mealy_transducers_and_automata_master`.
-/

@[expose] public section

namespace CollatzMealyTransducersAndAutomata

/-!
## Shared Foundations — Binary Stream Encodings, Mealy Machines, & Separation Trees
-/

section BinaryAutomataFoundations

/-- Evaluate a binary word in LSB-first order: `evalLSB [b₀, b₁, ...] = ∑ b_i · 2^i`. -/
def evalLSB : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * evalLSB bs

theorem evalLSB_nil : evalLSB [] = 0 := rfl

theorem evalLSB_cons (b : Bool) (bs : List Bool) :
    evalLSB (b :: bs) = b.toNat + 2 * evalLSB bs := rfl

theorem evalLSB_append (w₁ w₂ : List Bool) :
    evalLSB (w₁ ++ w₂) = evalLSB w₁ + 2 ^ w₁.length * evalLSB w₂ := by
  induction w₁ with
  | nil => simp [evalLSB]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, evalLSB, ih, pow_succ]
    ring

theorem evalLSB_replicate_false (L : ℕ) :
    evalLSB (List.replicate L false) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ, evalLSB, ih]

theorem evalLSB_append_replicate_false (w : List Bool) (L : ℕ) :
    evalLSB (w ++ List.replicate L false) = evalLSB w := by
  rw [evalLSB_append, evalLSB_replicate_false, mul_zero, add_zero]

theorem evalLSB_lt_two_pow (w : List Bool) : evalLSB w < 2 ^ w.length := by
  induction w with
  | nil => simp [evalLSB]
  | cons b bs ih =>
    simp only [evalLSB, List.length_cons, pow_succ]
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

theorem evalLSB_take_eq_mod (k : ℕ) (w : List Bool) :
    evalLSB (w.take k) = evalLSB w % 2 ^ k := by
  induction k generalizing w with
  | zero => simp [evalLSB, Nat.mod_one]
  | succ k ih =>
    cases w with
    | nil => simp [evalLSB]
    | cons b bs =>
      simp only [List.take_succ_cons, evalLSB, ih, pow_succ']
      have hb : b.toNat < 2 := by cases b <;> decide
      have hdiv : (b.toNat + 2 * evalLSB bs) % (2 * 2 ^ k) =
          b.toNat + 2 * (evalLSB bs % 2 ^ k) := by
        have h1 := Nat.div_add_mod (evalLSB bs) (2 ^ k)
        have h2 : evalLSB bs % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have h3 : b.toNat + 2 * evalLSB bs =
            2 * 2 ^ k * (evalLSB bs / 2 ^ k) + (b.toNat + 2 * (evalLSB bs % 2 ^ k)) := by
          linarith
        rw [h3, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      exact hdiv.symm

theorem evalLSB_drop_eq_div (k : ℕ) (w : List Bool) :
    evalLSB (w.drop k) = evalLSB w / 2 ^ k := by
  have hsp : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
  by_cases hlen : k ≤ w.length
  · have htl : (w.take k).length = k := List.length_take_of_le hlen
    have hlt : evalLSB (w.take k) < 2 ^ k := by
      simpa [htl] using evalLSB_lt_two_pow (w.take k)
    conv_rhs => rw [hsp, evalLSB_append, htl]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, zero_add]
  · have hd : w.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hlt : evalLSB w < 2 ^ k :=
      lt_of_lt_of_le (evalLSB_lt_two_pow w) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hd, evalLSB_nil, Nat.div_eq_of_lt hlt]

/-- Encode the bottom `L` LSB bits of `n` as a length-`L` list of `Bool`. -/
def toBitsLSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => decide (n % 2 = 1) :: toBitsLSB L (n / 2)

theorem toBitsLSB_length (L n : ℕ) : (toBitsLSB L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [toBitsLSB, ih]

theorem evalLSB_toBitsLSB (L n : ℕ) : evalLSB (toBitsLSB L n) = n % 2 ^ L := by
  induction L generalizing n with
  | zero => simp [toBitsLSB, evalLSB, Nat.mod_one]
  | succ L ih =>
    simp only [toBitsLSB, evalLSB, ih, pow_succ']
    have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]
    have h1 := Nat.div_add_mod (n / 2) (2 ^ L)
    have h2 : n / 2 % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
    have h2n := Nat.div_add_mod n 2
    have h3 : n = 2 * 2 ^ L * (n / 2 / 2 ^ L) + (n % 2 + 2 * (n / 2 % 2 ^ L)) := by
      have hsub : 2 * (n / 2) = 2 * (2 ^ L * (n / 2 / 2 ^ L) + n / 2 % 2 ^ L) :=
        congrArg (2 * ·) h1.symm
      linarith
    conv_rhs => rw [h3, Nat.mul_add_mod]
    have hlt2 : n % 2 < 2 := Nat.mod_lt n (by decide)
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem evalLSB_toBitsLSB_of_lt {L n : ℕ} (hn : n < 2 ^ L) :
    evalLSB (toBitsLSB L n) = n := by
  rw [evalLSB_toBitsLSB, Nat.mod_eq_of_lt hn]

theorem toBitsLSB_add (a b n : ℕ) :
    toBitsLSB (a + b) n = toBitsLSB a n ++ toBitsLSB b (n / 2 ^ a) := by
  induction a generalizing n with
  | zero => simp [toBitsLSB]
  | succ a ih =>
    rw [Nat.succ_add, toBitsLSB, toBitsLSB, List.cons_append, ih (n / 2),
      Nat.div_div_eq_div_mul, ← pow_succ']

theorem toBitsLSB_eq_of_evalLSB {L : ℕ} {w : List Bool} (hlen : w.length = L) :
    toBitsLSB L (evalLSB w) = w := by
  induction L generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ L ih =>
    cases w with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [toBitsLSB]
      have hmod : decide (evalLSB (b :: bs) % 2 = 1) = b := by
        cases b <;> simp [evalLSB]
      have hdiv : evalLSB (b :: bs) / 2 = evalLSB bs := by
        cases b
        · simp [evalLSB]
        · simp [evalLSB]; omega
      rw [hmod, hdiv, ih hlen]

theorem evalLSB_testBit_eq_of_lt {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (evalLSB w).testBit i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [evalLSB, Nat.testBit_zero, List.getElem_cons_zero]
      cases b <;> simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [evalLSB, Nat.testBit_succ, List.getElem_cons_succ]
      have hdiv : (b.toNat + 2 * evalLSB bs) / 2 = evalLSB bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih hi]

/-- Evaluate a binary word in MSB-first order. -/
def evalMSB (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 2 * acc + b.toNat) 0

theorem evalMSB_nil : evalMSB [] = 0 := rfl

private theorem foldl_evalMSB_shift (w : List Bool) (a : ℕ) :
    w.foldl (fun acc b => 2 * acc + b.toNat) a =
      2 ^ w.length * a + w.foldl (fun acc b => 2 * acc + b.toNat) 0 := by
  induction w generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat)]
    ring

theorem evalMSB_cons (b : Bool) (bs : List Bool) :
    evalMSB (b :: bs) = 2 ^ bs.length * b.toNat + evalMSB bs := by
  unfold evalMSB
  simp only [List.foldl_cons, mul_zero, zero_add]
  exact foldl_evalMSB_shift bs b.toNat

theorem evalMSB_append (w₁ w₂ : List Bool) :
    evalMSB (w₁ ++ w₂) = 2 ^ w₂.length * evalMSB w₁ + evalMSB w₂ := by
  unfold evalMSB
  rw [List.foldl_append]
  exact foldl_evalMSB_shift w₂ (w₁.foldl (fun acc b => 2 * acc + b.toNat) 0)

theorem evalMSB_snoc (w : List Bool) (b : Bool) :
    evalMSB (w ++ [b]) = 2 * evalMSB w + b.toNat := by
  rw [evalMSB_append]; simp [evalMSB]

theorem evalMSB_lt_two_pow (w : List Bool) : evalMSB w < 2 ^ w.length := by
  induction w with
  | nil => simp [evalMSB]
  | cons b bs ih =>
    rw [evalMSB_cons, List.length_cons, pow_succ']
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    nlinarith

theorem evalMSB_reverse (w : List Bool) : evalMSB w.reverse = evalLSB w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, evalMSB_snoc, ih, evalLSB_cons]
    ring

/-- Encode the bottom `L` bits of `n` in MSB-first order. -/
def toBitsMSB (L n : ℕ) : List Bool := (toBitsLSB L n).reverse

theorem toBitsMSB_length (L n : ℕ) : (toBitsMSB L n).length = L := by
  simp [toBitsMSB, toBitsLSB_length]

theorem evalMSB_toBitsMSB (L n : ℕ) : evalMSB (toBitsMSB L n) = n % 2 ^ L := by
  rw [toBitsMSB, evalMSB_reverse, evalLSB_toBitsLSB]

theorem evalMSB_toBitsMSB_of_lt {L n : ℕ} (hn : n < 2 ^ L) :
    evalMSB (toBitsMSB L n) = n := by
  rw [evalMSB_toBitsMSB, Nat.mod_eq_of_lt hn]

theorem evalMSB_replicate_bool (L : ℕ) (b : Bool) :
    evalMSB (List.replicate L b) = if b then 2 ^ L - 1 else 0 := by
  induction L with
  | zero => simp [evalMSB]
  | succ L ih =>
    rw [List.replicate_succ, evalMSB_cons, List.length_replicate, ih]
    cases b with
    | false => simp
    | true =>
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      simp only [Bool.toNat_true, mul_one, ↓reduceIte, pow_succ']
      omega

/-- State reached by a Mealy machine / DFA `(Q, δ)` from `q` after reading binary word `w`. -/
def mealyState {Q : Type*} (δ : Q → Bool → Q) (q : Q) (w : List Bool) : Q :=
  w.foldl δ q

theorem mealyState_nil {Q : Type*} (δ : Q → Bool → Q) (q : Q) :
    mealyState δ q [] = q := rfl

theorem mealyState_cons {Q : Type*} (δ : Q → Bool → Q) (q : Q) (b : Bool) (bs : List Bool) :
    mealyState δ q (b :: bs) = mealyState δ (δ q b) bs := rfl

theorem mealyState_append {Q : Type*} (δ : Q → Bool → Q) (q : Q) (w₁ w₂ : List Bool) :
    mealyState δ q (w₁ ++ w₂) = mealyState δ (mealyState δ q w₁) w₂ :=
  List.foldl_append

/-- Output bit-stream produced by a Mealy machine `(Q, δ, out)` from state `q` on input `w`. -/
def mealyOut {Q : Type*} (δ : Q → Bool → Q) (out : Q → Bool → Bool) :
    Q → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => out q b :: mealyOut δ out (δ q b) bs

theorem mealyOut_nil {Q : Type*} (δ : Q → Bool → Q) (out : Q → Bool → Bool) (q : Q) :
    mealyOut δ out q [] = [] := rfl

theorem mealyOut_cons {Q : Type*} (δ : Q → Bool → Q) (out : Q → Bool → Bool)
    (q : Q) (b : Bool) (bs : List Bool) :
    mealyOut δ out q (b :: bs) = out q b :: mealyOut δ out (δ q b) bs := rfl

theorem mealyOut_length {Q : Type*} (δ : Q → Bool → Q) (out : Q → Bool → Bool)
    (q : Q) (w : List Bool) :
    (mealyOut δ out q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons b bs ih => simp [mealyOut, ih]

theorem mealyOut_append {Q : Type*} (δ : Q → Bool → Q) (out : Q → Bool → Bool)
    (q : Q) (w₁ w₂ : List Bool) :
    mealyOut δ out q (w₁ ++ w₂) =
      mealyOut δ out q w₁ ++ mealyOut δ out (mealyState δ q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, mealyOut, mealyState_cons, ih]

/-- A binary word `w` synchronizes `(Q, δ)` if it maps every state to a single common state. -/
def IsSyncWord {Q : Type*} (δ : Q → Bool → Q) (w : List Bool) : Prop :=
  ∃ q_sync : Q, ∀ q : Q, mealyState δ q w = q_sync

/-- Proof-free binary DFA separation tree for simultaneous Myhill–Nerode lower bounds and
quotient-DFA upper bounds. -/
inductive DFASepTree where
  | leaf (idx : ℕ)
  | branch (w : List Bool) (tF tT : DFASepTree)
  deriving DecidableEq, Repr

/-- Check that every leaf index in a `DFASepTree` is strictly less than `M`. -/
def DFASepTree.bounded (M : ℕ) : DFASepTree → Bool
  | .leaf idx => decide (idx < M)
  | .branch _ tF tT => tF.bounded M && tT.bounded M

/-- Evaluate a `DFASepTree` at state `q` of a decidable DFA `(Q, δ, acc)`. -/
def evalDFASepTree {Q : Type*} (δ : Q → Bool → Q) (acc : Q → Bool) (q : Q) :
    DFASepTree → ℕ
  | .leaf idx => idx
  | .branch w tF tT =>
    if acc (mealyState δ q w) then evalDFASepTree δ acc q tT
    else evalDFASepTree δ acc q tF

theorem evalDFASepTree_lt {Q : Type*} {M : ℕ} (δ : Q → Bool → Q) (acc : Q → Bool)
    (q : Q) (t : DFASepTree) (hb : t.bounded M = true) :
    evalDFASepTree δ acc q t < M := by
  induction t with
  | leaf idx =>
    simpa [DFASepTree.bounded, evalDFASepTree] using hb
  | branch w tF tT ihF ihT =>
    simp only [DFASepTree.bounded, Bool.and_eq_true] at hb
    unfold evalDFASepTree
    split_ifs
    · exact ihT hb.2
    · exact ihF hb.1

theorem evalDFASepTree_congr {Q₁ Q₂ : Type*}
    (δ₁ : Q₁ → Bool → Q₁) (acc₁ : Q₁ → Bool) (q₁ : Q₁)
    (δ₂ : Q₂ → Bool → Q₂) (acc₂ : Q₂ → Bool) (q₂ : Q₂)
    (t : DFASepTree)
    (h : ∀ w : List Bool, acc₁ (mealyState δ₁ q₁ w) = acc₂ (mealyState δ₂ q₂ w)) :
    evalDFASepTree δ₁ acc₁ q₁ t = evalDFASepTree δ₂ acc₂ q₂ t := by
  induction t with
  | leaf idx => rfl
  | branch w tF tT ihF ihT =>
    simp only [evalDFASepTree, h w]
    split_ifs
    · exact ihT
    · exact ihF

/-- **Generic Universal DFA Lower Bound from a `DFASepTree`**:
if `reps : List (List Bool)` has length `M` and `tree` recovers index `i` on `reps[i]` under
a reference DFA `(S, s₀, δ_ref, acc_ref)` recognizing `L`, then EVERY finite DFA `(Q, q₀, δ, acc)`
recognizing `L` has at least `M` states (`M ≤ Fintype.card Q`)! -/
theorem dfa_lower_bound_of_sepTree {S : Type*} {M : ℕ}
    (s₀ : S) (δ_ref : S → Bool → S) (acc_ref : S → Bool)
    (L : List Bool → Prop)
    (hL : ∀ w, acc_ref (mealyState δ_ref s₀ w) = true ↔ L w)
    (reps : List (List Bool)) (hlen : reps.length = M)
    (tree : DFASepTree)
    (hsep : ∀ i : Fin M,
      evalDFASepTree δ_ref acc_ref
        (mealyState δ_ref s₀ (reps[i.val]'(by omega))) tree = i.val)
    (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop)
    (hQ : ∀ w, acc (mealyState δ q₀ w) ↔ L w) :
    M ≤ Fintype.card Q := by
  classical
  let accB : Q → Bool := fun q => decide (acc q)
  have hagree : ∀ (i : Fin M) (w : List Bool),
      accB (mealyState δ (mealyState δ q₀ (reps[i.val]'(by omega))) w) =
      acc_ref (mealyState δ_ref (mealyState δ_ref s₀ (reps[i.val]'(by omega))) w) := by
    intro i w
    rw [← mealyState_append, ← mealyState_append]
    apply Bool.eq_iff_iff.mpr
    simp only [accB, decide_eq_true_eq, hQ, hL]
  let f : Fin M → Q := fun i => mealyState δ q₀ (reps[i.val]'(by omega))
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : evalDFASepTree δ accB (f i) tree = i.val := by
      rw [evalDFASepTree_congr δ accB (f i) δ_ref acc_ref
        (mealyState δ_ref s₀ (reps[i.val]'(by omega))) tree (hagree i)]
      exact hsep i
    have h2 : evalDFASepTree δ accB (f j) tree = j.val := by
      rw [evalDFASepTree_congr δ accB (f j) δ_ref acc_ref
        (mealyState δ_ref s₀ (reps[j.val]'(by omega))) tree (hagree j)]
      exact hsep j
    exact Fin.ext (by rw [← h1, hij, h2])
  simpa using Fintype.card_le_of_injective f hinj

/-- **Generic Quotient DFA Upper Bound from a `DFASepTree`**:
if `cls s := evalDFASepTree δ_ref acc_ref s tree` is bounded by `M` and respects `acc_ref` and `δ_ref`
on all states of `S`, then `Fin M` realizes a DFA recognizing the exact same language `L`! -/
theorem dfa_upper_bound_of_sepTree {S : Type*} {M : ℕ}
    (s₀ : S) (δ_ref : S → Bool → S) (acc_ref : S → Bool)
    (L : List Bool → Prop)
    (hL : ∀ w, acc_ref (mealyState δ_ref s₀ w) = true ↔ L w)
    (tree : DFASepTree) (hb : tree.bounded M = true)
    (qδ : Fin M → Bool → Fin M) (qacc : Fin M → Bool)
    (hacc : ∀ s : S,
      qacc ⟨evalDFASepTree δ_ref acc_ref s tree, evalDFASepTree_lt δ_ref acc_ref s tree hb⟩ =
        acc_ref s)
    (hstep : ∀ (s : S) (b : Bool),
      qδ ⟨evalDFASepTree δ_ref acc_ref s tree, evalDFASepTree_lt δ_ref acc_ref s tree hb⟩ b =
        ⟨evalDFASepTree δ_ref acc_ref (δ_ref s b) tree,
          evalDFASepTree_lt δ_ref acc_ref (δ_ref s b) tree hb⟩) :
    ∃ (q₀ : Fin M) (δ : Fin M → Bool → Fin M) (acc : Fin M → Prop),
      ∀ w : List Bool, acc (mealyState δ q₀ w) ↔ L w := by
  let cls : S → Fin M := fun s =>
    ⟨evalDFASepTree δ_ref acc_ref s tree, evalDFASepTree_lt δ_ref acc_ref s tree hb⟩
  refine ⟨cls s₀, qδ, fun i => qacc i = true, ?_⟩
  have hhom : ∀ (w : List Bool) (s : S),
      mealyState qδ (cls s) w = cls (mealyState δ_ref s w) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      rw [mealyState_cons, mealyState_cons]
      have hst : qδ (cls s) b = cls (δ_ref s b) := hstep s b
      rw [hst, ih (δ_ref s b)]
  intro w
  dsimp only
  rw [hhom w s₀]
  have ha : qacc (cls (mealyState δ_ref s₀ w)) = acc_ref (mealyState δ_ref s₀ w) :=
    hacc (mealyState δ_ref s₀ w)
  rw [ha, hL]

/-- Depth-`d` binary divide-and-conquer universal check over `[base, base + 2^d)`. -/
def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, P => P base
  | d + 1, base, P => allPow2 d base P && allPow2 d (base + 2 ^ d) P

theorem allPow2_eq_true_iff (d base : ℕ) (P : ℕ → Bool) :
    allPow2 d base P = true ↔ ∀ r < 2 ^ d, P (base + r) = true := by
  induction d generalizing base with
  | zero =>
    constructor
    · intro h r hr
      have hr0 : r = 0 := by omega
      simpa [hr0, allPow2] using h
    · intro h
      simpa [allPow2] using h 0 (by decide)
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      by_cases hlt : r < 2 ^ d
      · exact h1 r hlt
      · have hr' : r - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hr; omega
        have heq : base + 2 ^ d + (r - 2 ^ d) = base + r := by omega
        simpa [heq] using h2 (r - 2 ^ d) hr'
    · intro h
      refine ⟨fun r hr => h r (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))),
        fun r hr => ?_⟩
      have hlt : 2 ^ d + r < 2 ^ (d + 1) := by rw [pow_succ']; omega
      simpa [Nat.add_assoc] using h (2 ^ d + r) hlt

end BinaryAutomataFoundations

/-!
## Part 1 — General Odd-Affine Carry Mealy Transducer `g_{M, c}(n) = M n + c`
-/

section OddAffineCarryTransducer

/-- Carry state transition `δ(s, b) = (M · b + s) / 2` on `Fin M` (`M ≥ 1`). -/
def affCarryDelta (M : ℕ) (hM : 0 < M) (s : Fin M) (b : Bool) : Fin M :=
  ⟨(M * b.toNat + s.val) / 2, by
    have hs := s.isLt
    cases b <;> simp <;> omega⟩

/-- Carry transducer output bit `out(s, b) = (M · b + s) % 2`. -/
def affCarryOut (M : ℕ) (s : Fin M) (b : Bool) : Bool :=
  decide ((M * b.toNat + s.val) % 2 = 1)

/-- **Exact Bit-by-Bit Transduction Correctness (`affCarry_evalLSB_correct`)**:
for EVERY `M ≥ 1`, initial carry `s : Fin M`, and LSB input bit-string `w : List Bool`:
`evalLSB (out(s, w)) + 2^|w| · carry(s, w) = M · evalLSB w + s`. -/
theorem affCarry_evalLSB_correct {M : ℕ} (hM : 0 < M) (s : Fin M) (w : List Bool) :
    evalLSB (mealyOut (affCarryDelta M hM) (affCarryOut M) s w) +
      2 ^ w.length * (mealyState (affCarryDelta M hM) s w).val =
    M * evalLSB w + s.val := by
  induction w generalizing s with
  | nil => simp [mealyOut, mealyState, evalLSB]
  | cons b bs ih =>
    simp only [mealyOut_cons, mealyState_cons, evalLSB_cons, List.length_cons, pow_succ']
    have hstep := ih (affCarryDelta M hM s b)
    have hbit : (affCarryOut M s b).toNat = (M * b.toNat + s.val) % 2 := by
      unfold affCarryOut
      rcases Nat.mod_two_eq_zero_or_one (M * b.toNat + s.val) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hdivmod : (M * b.toNat + s.val) % 2 + 2 * ((M * b.toNat + s.val) / 2) =
        M * b.toNat + s.val := by omega
    have hval : (affCarryDelta M hM s b).val = (M * b.toNat + s.val) / 2 := rfl
    rw [hval] at hstep
    rw [hbit]
    linarith

/-- Feeding `L` zeros (`false`) divides the carry state by `2^L`. -/
theorem affCarry_state_replicate_false {M : ℕ} (hM : 0 < M) (s : Fin M) (L : ℕ) :
    (mealyState (affCarryDelta M hM) s (List.replicate L false)).val = s.val / 2 ^ L := by
  induction L generalizing s with
  | zero => simp [mealyState]
  | succ L ih =>
    rw [List.replicate_succ, mealyState_cons, ih (affCarryDelta M hM s false)]
    have h0 : (affCarryDelta M hM s false).val = s.val / 2 := by
      simp [affCarryDelta]
    rw [h0, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Flushing with `L ≥ Nat.clog 2 M` zero bits clears the carry to `0` and outputs the exact
binary expansion of `M · evalLSB w + s`. -/
theorem affCarry_exact_with_flush {M : ℕ} (hM : 0 < M) (s : Fin M) (w : List Bool)
    {L : ℕ} (hL : Nat.clog 2 M ≤ L) :
    (mealyState (affCarryDelta M hM) s (w ++ List.replicate L false)).val = 0 ∧
    evalLSB (mealyOut (affCarryDelta M hM) (affCarryOut M) s (w ++ List.replicate L false)) =
      M * evalLSB w + s.val := by
  have hpow : M ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hL
  have hcar0 : (mealyState (affCarryDelta M hM) s (w ++ List.replicate L false)).val = 0 := by
    rw [mealyState_append, affCarry_state_replicate_false]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le (mealyState (affCarryDelta M hM) s w).isLt hpow)
  refine ⟨hcar0, ?_⟩
  have hcorr := affCarry_evalLSB_correct hM s (w ++ List.replicate L false)
  rw [hcar0, mul_zero, add_zero, evalLSB_append_replicate_false] at hcorr
  exact hcorr

/-- **Universal State Reachability (`affCarry_all_states_reachable`)**:
for EVERY `M ≥ 1` and ANY two carry states `c, t : Fin M`, `t` is reachable from `c` by a binary
word of length `2 * Nat.clog 2 M`! -/
theorem affCarry_all_states_reachable {M : ℕ} (hM : 0 < M) (c t : Fin M) :
    ∃ w : List Bool, mealyState (affCarryDelta M hM) c w = t := by
  let L := Nat.clog 2 M
  have hpow : M ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  let x := (t.val * 2 ^ L + M - 1) / M
  have hx_lt : x < 2 ^ L := by
    rw [Nat.div_lt_iff_lt_mul hM]
    have ht : t.val + 1 ≤ M := t.isLt
    have hmul : (t.val + 1) * 2 ^ L ≤ 2 ^ L * M := by
      rw [mul_comm (2 ^ L) M]
      exact Nat.mul_le_mul_right _ ht
    have h1 : t.val * 2 ^ L + M - 1 < (t.val + 1) * 2 ^ L := by
      have : (t.val + 1) * 2 ^ L = t.val * 2 ^ L + 2 ^ L := by ring
      omega
    exact lt_of_lt_of_le h1 hmul
  let w := List.replicate L false ++ toBitsLSB L x
  refine ⟨w, Fin.ext ?_⟩
  rw [mealyState_append]
  have hzero : mealyState (affCarryDelta M hM) c (List.replicate L false) = ⟨0, hM⟩ := by
    apply Fin.ext
    rw [affCarry_state_replicate_false]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le c.isLt hpow)
  rw [hzero]
  have hcorr := affCarry_evalLSB_correct hM ⟨0, hM⟩ (toBitsLSB L x)
  rw [toBitsLSB_length, evalLSB_toBitsLSB_of_lt hx_lt, add_zero] at hcorr
  have hout_lt : evalLSB (mealyOut (affCarryDelta M hM) (affCarryOut M) ⟨0, hM⟩ (toBitsLSB L x)) <
      2 ^ L := by
    simpa [mealyOut_length, toBitsLSB_length] using
      evalLSB_lt_two_pow (mealyOut (affCarryDelta M hM) (affCarryOut M) ⟨0, hM⟩ (toBitsLSB L x))
  have hstate_eq : (mealyState (affCarryDelta M hM) ⟨0, hM⟩ (toBitsLSB L x)).val =
      (M * x) / 2 ^ L := by
    have hdiv := congrArg (· / 2 ^ L) hcorr
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hout_lt, zero_add] at hdiv
    exact hdiv
  rw [hstate_eq]
  have hMx_lo : t.val * 2 ^ L ≤ M * x := by
    have hmod : M * x + (t.val * 2 ^ L + M - 1) % M = t.val * 2 ^ L + M - 1 :=
      Nat.div_add_mod (t.val * 2 ^ L + M - 1) M
    have hlt : (t.val * 2 ^ L + M - 1) % M < M := Nat.mod_lt (t.val * 2 ^ L + M - 1) hM
    omega
  have hMx_hi : M * x < (t.val + 1) * 2 ^ L := by
    have hle : M * x ≤ t.val * 2 ^ L + M - 1 := Nat.mul_div_le (t.val * 2 ^ L + M - 1) M
    have : (t.val + 1) * 2 ^ L = t.val * 2 ^ L + 2 ^ L := by ring
    omega
  have hq1 : t.val ≤ (M * x) / 2 ^ L :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).mpr (by simpa [mul_comm] using hMx_lo)
  have hq2 : (M * x) / 2 ^ L < t.val + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)).mpr (by simpa [mul_comm] using hMx_hi)
  omega

/-- Feeding `L ≥ Nat.clog 2 M` zero bits outputs the exact binary expansion of carry state `s`,
distinguishing every pair of distinct carry states `s₁ ≠ s₂`. -/
theorem affCarry_zeros_distinguish {M : ℕ} (hM : 0 < M) {L : ℕ} (hL : Nat.clog 2 M ≤ L)
    {s₁ s₂ : Fin M} (hne : s₁ ≠ s₂) :
    mealyOut (affCarryDelta M hM) (affCarryOut M) s₁ (List.replicate L false) ≠
      mealyOut (affCarryDelta M hM) (affCarryOut M) s₂ (List.replicate L false) := by
  intro heq
  have h1 := (affCarry_exact_with_flush hM s₁ [] hL).2
  have h2 := (affCarry_exact_with_flush hM s₂ [] hL).2
  simp only [List.nil_append, evalLSB_nil, mul_zero, zero_add] at h1 h2
  rw [heq] at h1
  exact hne (Fin.ext (h1.symm.trans h2))

/-- **Universal Exact Minimal State Count `= M` for `g_{M, c}(n) = M n + c`**
(`affCarry_minimal_state_count`):
for EVERY `M ≥ 1` (in particular every odd `M ≥ 3`) and EVERY initial carry `c : Fin M`,
1. `Fin M` realizes `g_{M, c}` with `M` states, and
2. EVERY finite Mealy machine `(Q, q₀, δ, out)` realizing the same transduction has
   `M ≤ Fintype.card Q`! -/
theorem affCarry_minimal_state_count {M : ℕ} (hM : 0 < M) (c : Fin M) :
    Fintype.card (Fin M) = M ∧
    (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
      (∀ w : List Bool,
        mealyOut δ out q₀ w = mealyOut (affCarryDelta M hM) (affCarryOut M) c w) →
      M ≤ Fintype.card Q) := by
  refine ⟨Fintype.card_fin M, ?_⟩
  intro Q _ q₀ δ out hreal
  choose reach hreach using affCarry_all_states_reachable hM c
  let f : Fin M → Q := fun t => mealyState δ q₀ (reach t)
  have hinj : Function.Injective f := by
    intro t₁ t₂ hEq
    by_contra hne
    let z := List.replicate (Nat.clog 2 M) false
    have h1 := hreal (reach t₁ ++ z)
    have h2 := hreal (reach t₂ ++ z)
    rw [mealyOut_append, mealyOut_append, hreach t₁] at h1
    rw [mealyOut_append, mealyOut_append, hreach t₂] at h2
    have hdrop1 := congrArg (List.drop (reach t₁).length) h1
    have hdrop2 := congrArg (List.drop (reach t₂).length) h2
    rw [List.drop_left' (mealyOut_length _ _ _ _),
        List.drop_left' (mealyOut_length _ _ _ _)] at hdrop1 hdrop2
    change mealyOut δ out (f t₁) z = _ at hdrop1
    change mealyOut δ out (f t₂) z = _ at hdrop2
    rw [hEq] at hdrop1
    exact affCarry_zeros_distinguish hM le_rfl hne (hdrop1.symm.trans hdrop2)
  simpa using Fintype.card_le_of_injective f hinj

/-- **Exact Zero-Word Synchronization Criterion (`affCarry_zeros_sync_iff`)**:
`0^L` synchronizes `affCarryDelta M hM` iff `Nat.clog 2 M ≤ L` (driving all states to carry `0`). -/
theorem affCarry_zeros_sync_iff {M : ℕ} (hM : 0 < M) (L : ℕ) :
    IsSyncWord (affCarryDelta M hM) (List.replicate L false) ↔ Nat.clog 2 M ≤ L := by
  constructor
  · rintro ⟨q_sync, hsync⟩
    have h0 := congrArg Fin.val (hsync ⟨0, hM⟩)
    rw [affCarry_state_replicate_false, Nat.zero_div] at h0
    have htop := congrArg Fin.val (hsync ⟨M - 1, by omega⟩)
    rw [affCarry_state_replicate_false, ← h0] at htop
    have hlt : M - 1 < 2 ^ L := by
      by_contra hge
      push Not at hge
      have hpos : 1 ≤ (M - 1) / 2 ^ L :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).mpr (by simpa using hge)
      have hzero : (M - 1) / 2 ^ L = 0 := htop
      omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  · intro hL
    refine ⟨⟨0, hM⟩, fun s => Fin.ext ?_⟩
    rw [affCarry_state_replicate_false]
    have hpow : M ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hL
    exact Nat.div_eq_of_lt (lt_of_lt_of_le s.isLt hpow)

/-- Each one-bit transition `s ↦ affCarryDelta M hM s b` is at-most-`2`-to-`1`. -/
theorem affCarry_fiber_card_le_two {M : ℕ} (hM : 0 < M) (b : Bool) (t : Fin M) :
    (Finset.univ.filter (fun s : Fin M => affCarryDelta M hM s b = t)).card ≤ 2 := by
  let S := Finset.univ.filter (fun s : Fin M => affCarryDelta M hM s b = t)
  have hsub : S.image Fin.val ⊆ {2 * t.val - M * b.toNat, 2 * t.val + 1 - M * b.toNat} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hval : (M * b.toNat + s.val) / 2 = t.val := congrArg Fin.val hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ ({2 * t.val - M * b.toNat, 2 * t.val + 1 - M * b.toNat} : Finset ℕ).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- **Pigeonhole Image-Size Lower Bound (`affCarry_image_card_lower`)**:
for EVERY binary word `w : List Bool`, `M ≤ 2^|w| · |δ^*(Fin M, w)|`. -/
theorem affCarry_image_card_lower {M : ℕ} (hM : 0 < M) (w : List Bool) :
    M ≤ 2 ^ w.length *
      (Finset.univ.image (fun s : Fin M => mealyState (affCarryDelta M hM) s w)).card := by
  have hstep : ∀ (T : Finset (Fin M)) (b : Bool),
      T.card ≤ 2 * (T.image (fun s => affCarryDelta M hM s b)).card := by
    intro T b
    calc
      T.card = ∑ t ∈ T.image (fun s => affCarryDelta M hM s b),
          (T.filter (fun s => affCarryDelta M hM s b = t)).card :=
        Finset.card_eq_sum_card_image (fun s => affCarryDelta M hM s b) T
      _ ≤ ∑ _t ∈ T.image (fun s => affCarryDelta M hM s b), 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T)))
          (affCarry_fiber_card_le_two hM b t)
      _ = 2 * (T.image (fun s => affCarryDelta M hM s b)).card := by
        simp [mul_comm]
  have hgen : ∀ (w : List Bool) (T : Finset (Fin M)),
      T.card ≤ 2 ^ w.length * (T.image (fun s => mealyState (affCarryDelta M hM) s w)).card := by
    intro w
    induction w with
    | nil =>
      intro T
      simp [mealyState]
    | cons b bs ih =>
      intro T
      have h1 := hstep T b
      have h2 := ih (T.image (fun s => affCarryDelta M hM s b))
      rw [Finset.image_image] at h2
      have hcomp : ((fun s => mealyState (affCarryDelta M hM) s bs) ∘
          (fun s => affCarryDelta M hM s b)) =
          (fun s => mealyState (affCarryDelta M hM) s (b :: bs)) := rfl
      rw [hcomp] at h2
      simp only [List.length_cons, pow_succ']
      calc
        T.card ≤ 2 * (T.image (fun s => affCarryDelta M hM s b)).card := h1
        _ ≤ 2 * (2 ^ bs.length *
              (T.image (fun s => mealyState (affCarryDelta M hM) s (b :: bs))).card) :=
          Nat.mul_le_mul_left 2 h2
        _ = 2 * 2 ^ bs.length *
              (T.image (fun s => mealyState (affCarryDelta M hM) s (b :: bs))).card := by ring
  simpa using hgen w Finset.univ

/-- **Global Synchronizing-Word Lower Bound (`affCarry_no_shorter_sync_word`)**:
NO binary word `w` of length `< Nat.clog 2 M` can synchronize `g_{M, c}`! -/
theorem affCarry_no_shorter_sync_word {M : ℕ} (hM : 0 < M) {w : List Bool}
    (hsync : IsSyncWord (affCarryDelta M hM) w) :
    Nat.clog 2 M ≤ w.length := by
  rcases hsync with ⟨q_sync, hq⟩
  have hsub : Finset.univ.image (fun s : Fin M => mealyState (affCarryDelta M hM) s w) ⊆
      {q_sync} := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
    simp [hq s]
  have hcard :
      (Finset.univ.image (fun s : Fin M => mealyState (affCarryDelta M hM) s w)).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  have hpow : M ≤ 2 ^ w.length := by
    calc
      M ≤ 2 ^ w.length *
            (Finset.univ.image (fun s : Fin M => mealyState (affCarryDelta M hM) s w)).card :=
        affCarry_image_card_lower hM w
      _ ≤ 2 ^ w.length * 1 := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ w.length := mul_one _
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow

/-- **Universal Exact Minimal Synchronizing-Word Length Theorem (`affCarry_exact_min_sync_length`)**:
for EVERY `M ≥ 1`, `0^{⌈log_2 M⌉}` synchronizes `affCarryDelta M hM`, and NO binary word of
length `< ⌈log_2 M⌉` synchronizes it. -/
theorem affCarry_exact_min_sync_length {M : ℕ} (hM : 0 < M) :
    IsSyncWord (affCarryDelta M hM) (List.replicate (Nat.clog 2 M) false) ∧
    ∀ w : List Bool, IsSyncWord (affCarryDelta M hM) w → Nat.clog 2 M ≤ w.length :=
  ⟨(affCarry_zeros_sync_iff hM (Nat.clog 2 M)).mpr le_rfl,
   fun _ h => affCarry_no_shorter_sync_word hM h⟩

/-- Certified minimal synchronizing lengths for `M ∈ {3, 5, 7, 9, 27}` (`2, 3, 3, 4, 5`). -/
theorem affCarry_certified_examples :
    Nat.clog 2 3 = 2 ∧ Nat.clog 2 5 = 3 ∧ Nat.clog 2 7 = 3 ∧
    Nat.clog 2 9 = 4 ∧ Nat.clog 2 27 = 5 := by
  decide

end OddAffineCarryTransducer

/-!
## Part 2 — Exact `2^k T^k` LSB-First Mealy Transducer & `k = 4` Collatz Coalescence Collapse
-/

section CollatzTkMealyTransducer

/-- For every `k : ℕ` and residue `nr < 2^k`, `compIter k nr < 3 ^ compOddCount k nr`. -/
theorem compIter_lt_three_pow_oddCount (k : ℕ) :
    ∀ nr < 2 ^ k, compIter k nr < 3 ^ compOddCount k nr := by
  have hodd_top : ∀ (m x : ℕ),
      compOddCount (m + 1) x =
        compOddCount m x + (if compIter m x % 2 = 0 then 0 else 1) := by
    intro m
    induction m with
    | zero =>
      intro x
      change (if x % 2 = 0 then 0 else 1) + 0 = 0 + (if x % 2 = 0 then 0 else 1)
      omega
    | succ m ih =>
      intro x
      have h1 : compOddCount (m + 2) x =
          (if x % 2 = 0 then 0 else 1) + compOddCount (m + 1) (compStep x) := rfl
      have h2 : compOddCount (m + 1) x =
          (if x % 2 = 0 then 0 else 1) + compOddCount m (compStep x) := rfl
      have h3 : compIter (m + 1) x = compIter m (compStep x) := by
        simp [compIter, Function.iterate_succ_apply]
      rw [h1, h2, h3, ih (compStep x)]
      omega
  induction k with
  | zero =>
    intro nr hnr
    have h0 : nr = 0 := by omega
    simp [h0, compIter, compOddCount]
  | succ m ihm =>
    intro x hx
    have htop' : compIter (m + 1) x = compStep (compIter m x) := by
      simp [compIter, Function.iterate_succ_apply']
    have hlt2 : compIter m x < 2 * 3 ^ compOddCount m x := by
      have hr_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
      have hq_le : x / 2 ^ m ≤ 1 := by
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
        have hlt2m : x < 2 ^ m * 2 := by omega
        have : x / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by simpa [mul_comm] using hlt2m)
        omega
      have hdecomp : x = x % 2 ^ m + 2 ^ m * (x / 2 ^ m) := (Nat.mod_add_div x (2 ^ m)).symm
      have haff_x : 2 ^ m * compIter m x = 3 ^ compOddCount m x * x + compConst m x := comp_affine m x
      have haff_r : 2 ^ m * compIter m (x % 2 ^ m) =
          3 ^ compOddCount m (x % 2 ^ m) * (x % 2 ^ m) + compConst m (x % 2 ^ m) :=
        comp_affine m (x % 2 ^ m)
      have ho_eq : compOddCount m (x % 2 ^ m) = compOddCount m x := compOddCount_mod m x
      have hc_eq : compConst m (x % 2 ^ m) = compConst m x := compConst_mod m x
      rw [ho_eq, hc_eq] at haff_r
      have hiter_eq : compIter m x =
          compIter m (x % 2 ^ m) + 3 ^ compOddCount m x * (x / 2 ^ m) := by
        have hmul : 2 ^ m * compIter m x =
            2 ^ m * (compIter m (x % 2 ^ m) + 3 ^ compOddCount m x * (x / 2 ^ m)) := by
          calc
            2 ^ m * compIter m x = 3 ^ compOddCount m x * x + compConst m x := haff_x
            _ = 3 ^ compOddCount m x * (x % 2 ^ m + 2 ^ m * (x / 2 ^ m)) + compConst m x := by
              rw [← hdecomp]
            _ = (3 ^ compOddCount m x * (x % 2 ^ m) + compConst m x) +
                  2 ^ m * (3 ^ compOddCount m x * (x / 2 ^ m)) := by ring
            _ = 2 ^ m * compIter m (x % 2 ^ m) +
                  2 ^ m * (3 ^ compOddCount m x * (x / 2 ^ m)) := by rw [← haff_r]
            _ = 2 ^ m * (compIter m (x % 2 ^ m) + 3 ^ compOddCount m x * (x / 2 ^ m)) := by
              ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) hmul
      have hir := ihm (x % 2 ^ m) hr_lt
      rw [ho_eq] at hir
      rw [hiter_eq]
      have hqmul : 3 ^ compOddCount m x * (x / 2 ^ m) ≤ 3 ^ compOddCount m x := by
        calc
          3 ^ compOddCount m x * (x / 2 ^ m) ≤ 3 ^ compOddCount m x * 1 :=
            Nat.mul_le_mul_left _ hq_le
          _ = 3 ^ compOddCount m x := mul_one _
      omega
    rw [htop', hodd_top]
    rcases Nat.mod_two_eq_zero_or_one (compIter m x) with hy0 | hy1
    · simp only [compStep, hy0, ↓reduceIte, add_zero]
      omega
    · simp only [compStep, hy1, one_ne_zero, ↓reduceIte, pow_succ]
      omega

/-- Exact linear-carry formula for `compIter k` under adding `2^k * m`. -/
theorem compIter_add_pow_two (k nr m : ℕ) :
    compIter k (nr + 2 ^ k * m) = 3 ^ compOddCount k nr * m + compIter k nr := by
  have h1 : 2 ^ k * compIter k (nr + 2 ^ k * m) =
      3 ^ compOddCount k (nr + 2 ^ k * m) * (nr + 2 ^ k * m) + compConst k (nr + 2 ^ k * m) :=
    comp_affine k (nr + 2 ^ k * m)
  have h2 : 2 ^ k * compIter k nr = 3 ^ compOddCount k nr * nr + compConst k nr := comp_affine k nr
  have ho : compOddCount k (nr + 2 ^ k * m) = compOddCount k nr := by
    simpa [mul_comm] using compOddCount_add_pow_two k nr m
  have hc : compConst k (nr + 2 ^ k * m) = compConst k nr := by
    simpa [mul_comm] using compConst_add_pow_two k nr m
  rw [ho, hc] at h1
  have hmul : 2 ^ k * compIter k (nr + 2 ^ k * m) =
      2 ^ k * (3 ^ compOddCount k nr * m + compIter k nr) := by
    calc
      2 ^ k * compIter k (nr + 2 ^ k * m)
          = 3 ^ compOddCount k nr * (nr + 2 ^ k * m) + compConst k nr := h1
      _ = 2 ^ k * (3 ^ compOddCount k nr * m) + (3 ^ compOddCount k nr * nr + compConst k nr) := by
        ring
      _ = 2 ^ k * (3 ^ compOddCount k nr * m) + 2 ^ k * compIter k nr := by rw [← h2]
      _ = 2 ^ k * (3 ^ compOddCount k nr * m + compIter k nr) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hmul

/-- State space of the canonical LSB-first Mealy transducer for `2^k · T^k`:
- `pre s r`: prefix-tree state after reading `s < k` LSB bits with value `r < 2^s`;
- `run o car`: carry-run state for multiplier `3^o` (`o ≤ k`) with carry `car < 3^o`. -/
inductive CollatzTkState (k : ℕ) where
  | pre (s : Fin k) (r : Fin (2 ^ s.val))
  | run (o : Fin (k + 1)) (car : Fin (3 ^ o.val))
  deriving DecidableEq

/-- Explicit equivalence between `CollatzTkState k` and a `Sum` of `Sigma` types,
giving automatic `Fintype` and exact cardinality. -/
def collatzTkStateEquiv (k : ℕ) :
    CollatzTkState k ≃ (Σ s : Fin k, Fin (2 ^ s.val)) ⊕ (Σ o : Fin (k + 1), Fin (3 ^ o.val)) where
  toFun
    | .pre s r => Sum.inl ⟨s, r⟩
    | .run o car => Sum.inr ⟨o, car⟩
  invFun
    | Sum.inl ⟨s, r⟩ => .pre s r
    | Sum.inr ⟨o, car⟩ => .run o car
  left_inv := by rintro (⟨s, r⟩ | ⟨o, car⟩) <;> rfl
  right_inv := by rintro (⟨s, r⟩ | ⟨o, car⟩) <;> rfl

instance instFintypeCollatzTkState (k : ℕ) : Fintype (CollatzTkState k) :=
  Fintype.ofEquiv _ (collatzTkStateEquiv k).symm

/-- **Exact Reachable State Count (`collatzTkState_card`)**:
`Fintype.card (CollatzTkState k) = (2^k - 1) + (3^(k + 1) - 1) / 2` for ALL `k : ℕ`. -/
theorem collatzTkState_card (k : ℕ) :
    Fintype.card (CollatzTkState k) = (2 ^ k - 1) + (3 ^ (k + 1) - 1) / 2 := by
  rw [Fintype.card_congr (collatzTkStateEquiv k), Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum2 : ∀ n : ℕ, ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
      rw [ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  have hsum3 : ∀ n : ℕ, 2 * (∑ i : Fin (n + 1), 3 ^ i.val) = 3 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      rw [ih]
      have h1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      omega
  rw [hsum2 k]
  have h3 := hsum3 k
  omega

/-- Certified reachable state counts of `CollatzTkState k` for `k = 1..5`: `5, 16, 47, 136, 395`. -/
theorem collatzTkState_card_1_to_5 :
    Fintype.card (CollatzTkState 1) = 5 ∧
    Fintype.card (CollatzTkState 2) = 16 ∧
    Fintype.card (CollatzTkState 3) = 47 ∧
    Fintype.card (CollatzTkState 4) = 136 ∧
    Fintype.card (CollatzTkState 5) = 395 := by
  simp only [collatzTkState_card]
  decide

/-- Initial state `pre 0 0` of the `2^k T^k` Mealy transducer (`1 ≤ k`). -/
def collatzTkInit {k : ℕ} (hk : 1 ≤ k) : CollatzTkState k :=
  .pre ⟨0, hk⟩ ⟨0, by simp⟩

/-- State transition function of the canonical `2^k T^k` LSB-first Mealy transducer. -/
def collatzTkDelta (k : ℕ) : CollatzTkState k → Bool → CollatzTkState k
  | .pre s r, b =>
    let nr := r.val + b.toNat * 2 ^ s.val
    if hlt : s.val + 1 < k then
      .pre ⟨s.val + 1, hlt⟩ ⟨nr, by
        have hr := r.isLt
        rw [pow_succ']
        cases b <;> simp [nr] <;> omega⟩
    else
      have hnr_lt : nr < 2 ^ k := by
        have hs : s.val + 1 = k := by omega
        have hr := r.isLt
        rw [← hs, pow_succ']
        cases b <;> simp [nr] <;> omega
      .run ⟨compOddCount k nr, Nat.lt_succ_of_le (compOddCount_le k nr)⟩
           ⟨compIter k nr, compIter_lt_three_pow_oddCount k nr hnr_lt⟩
  | .run o car, b =>
    .run o (affCarryDelta (3 ^ o.val) (Nat.pow_pos (by decide : 0 < 3)) car b)

/-- Output function of the canonical `2^k T^k` LSB-first Mealy transducer. -/
def collatzTkOut (k : ℕ) : CollatzTkState k → Bool → Bool
  | .pre _ _, _ => false
  | .run o car, b => affCarryOut (3 ^ o.val) car b

/-- Starting from `run o car`, `collatzTkMealy` runs the exact `3^o` carry transducer. -/
theorem collatzTk_run_state (k : ℕ) (o : Fin (k + 1)) (car : Fin (3 ^ o.val)) (w : List Bool) :
    mealyState (collatzTkDelta k) (.run o car) w =
      .run o (mealyState (affCarryDelta (3 ^ o.val) (Nat.pow_pos (by decide))) car w) := by
  induction w generalizing car with
  | nil => rfl
  | cons b bs ih =>
    simp only [mealyState_cons, collatzTkDelta, ih]

theorem collatzTk_run_out (k : ℕ) (o : Fin (k + 1)) (car : Fin (3 ^ o.val)) (w : List Bool) :
    mealyOut (collatzTkDelta k) (collatzTkOut k) (.run o car) w =
      mealyOut (affCarryDelta (3 ^ o.val) (Nat.pow_pos (by decide))) (affCarryOut (3 ^ o.val)) car w := by
  induction w generalizing car with
  | nil => rfl
  | cons b bs ih =>
    simp only [mealyOut_cons, collatzTkDelta, collatzTkOut, ih]

/-- Reading `w` from `pre s r` stays in `pre` while `s + |w| < k` and outputs all `false`. -/
theorem collatzTk_pre_short {k : ℕ} (s : Fin k) (r : Fin (2 ^ s.val)) (w : List Bool)
    (hshort : s.val + w.length < k) :
    mealyState (collatzTkDelta k) (.pre s r) w =
      .pre ⟨s.val + w.length, hshort⟩
        ⟨r.val + 2 ^ s.val * evalLSB w, by
          have hr := r.isLt
          have hw := evalLSB_lt_two_pow w
          rw [pow_add]
          nlinarith⟩ ∧
    mealyOut (collatzTkDelta k) (collatzTkOut k) (.pre s r) w =
      List.replicate w.length false := by
  induction w generalizing s r with
  | nil =>
    simp [mealyState, mealyOut, evalLSB]
  | cons b bs ih =>
    simp only [List.length_cons] at hshort ⊢
    have hlt1 : s.val + 1 < k := by omega
    have hstep_d : collatzTkDelta k (.pre s r) b =
        .pre ⟨s.val + 1, hlt1⟩
          ⟨r.val + b.toNat * 2 ^ s.val, by
            have hr := r.isLt; rw [pow_succ']; cases b <;> simp <;> omega⟩ := by
      simp [collatzTkDelta, hlt1]
    have hih := ih ⟨s.val + 1, hlt1⟩
      ⟨r.val + b.toNat * 2 ^ s.val, by
        have hr := r.isLt; rw [pow_succ']; cases b <;> simp <;> omega⟩ (by dsimp; omega)
    constructor
    · rw [mealyState_cons, hstep_d, hih.1]
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · refine (Fin.heq_ext_iff ?_).mpr ?_
        · congr 1; dsimp; omega
        · simp only [evalLSB_cons, pow_succ]; ring
    · rw [mealyOut_cons, hstep_d, collatzTkOut, hih.2, List.replicate_succ]

private theorem collatzTk_run_mk_eq {k a b : ℕ} (hab : a = b)
    {ha_o : compOddCount k a < k + 1} {hb_o : compOddCount k b < k + 1}
    {ha_c : compIter k a < 3 ^ compOddCount k a} {hb_c : compIter k b < 3 ^ compOddCount k b} :
    (CollatzTkState.run ⟨compOddCount k a, ha_o⟩ ⟨compIter k a, ha_c⟩ : CollatzTkState k) =
    .run ⟨compOddCount k b, hb_o⟩ ⟨compIter k b, hb_c⟩ := by
  subst hab; rfl

/-- Reading `w` of exact length `k - s` from `pre s r` outputs `false^{k - s}` and lands in the
exact `run` state for `nr = r + 2^s · evalLSB w`. -/
theorem collatzTk_pre_exact {k : ℕ} (s : Fin k) (r : Fin (2 ^ s.val)) (w : List Bool)
    (hlen : s.val + w.length = k) :
    let nr := r.val + 2 ^ s.val * evalLSB w
    have hnr_lt : nr < 2 ^ k := by
      dsimp only [nr]
      have hr := r.isLt
      have hw := evalLSB_lt_two_pow w
      have hpow : 2 ^ k = 2 ^ s.val * 2 ^ w.length := by rw [← pow_add, hlen]
      rw [hpow]
      nlinarith
    mealyState (collatzTkDelta k) (.pre s r) w =
      .run ⟨compOddCount k nr, Nat.lt_succ_of_le (compOddCount_le k nr)⟩
           ⟨compIter k nr, compIter_lt_three_pow_oddCount k nr hnr_lt⟩ ∧
    mealyOut (collatzTkDelta k) (collatzTkOut k) (.pre s r) w =
      List.replicate w.length false := by
  induction w generalizing s r with
  | nil =>
    exfalso; have := s.isLt; simp at hlen; omega
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hs1 : ¬ (s.val + 1 < k) := by simp at hlen; omega
      constructor
      · simp only [mealyState_cons, mealyState_nil, collatzTkDelta, hs1, ↓reduceDIte]
        apply collatzTk_run_mk_eq
        simp [evalLSB]; ring
      · rfl
    | cons b' bs' =>
      have hlt1 : s.val + 1 < k := by simp at hlen; omega
      have hstep_d : collatzTkDelta k (.pre s r) b =
          .pre ⟨s.val + 1, hlt1⟩
            ⟨r.val + b.toNat * 2 ^ s.val, by
              have hr := r.isLt; rw [pow_succ']; cases b <;> simp <;> omega⟩ := by
        simp [collatzTkDelta, hlt1]
      have hih := ih ⟨s.val + 1, hlt1⟩
        ⟨r.val + b.toNat * 2 ^ s.val, by
          have hr := r.isLt; rw [pow_succ']; cases b <;> simp <;> omega⟩
        (by simp at hlen ⊢; omega)
      constructor
      · rw [mealyState_cons, hstep_d, hih.1]
        apply collatzTk_run_mk_eq
        dsimp only
        simp only [evalLSB_cons, pow_succ]
        ring
      · rw [mealyOut_cons, hstep_d, collatzTkOut, hih.2]
        rfl

/-- **Exact Bit-by-Bit Correctness of the `2^k T^k` LSB-First Mealy Transducer
(`collatzTk_evalLSB_correct`)**:
for EVERY `k ≥ 1`, EVERY `w : List Bool` with `k ≤ w.length`, and flush `F ≥ Nat.clog 2 (3^k)`:
`evalLSB (mealyOut ... init (w ++ 0^F)) = 2^k · compIter k (evalLSB w)`! -/
theorem collatzTk_evalLSB_correct {k : ℕ} (hk : 1 ≤ k) (w : List Bool) (hlen : k ≤ w.length)
    {F : ℕ} (hF : Nat.clog 2 (3 ^ k) ≤ F) :
    evalLSB (mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkInit hk)
      (w ++ List.replicate F false)) = 2 ^ k * compIter k (evalLSB w) := by
  let w₁ := w.take k
  let w₂ := w.drop k
  have hsp : w = w₁ ++ w₂ := (List.take_append_drop k w).symm
  have hlen₁ : w₁.length = k := List.length_take_of_le hlen
  have he1 : evalLSB w₁ = evalLSB w % 2 ^ k := evalLSB_take_eq_mod k w
  have he2 : evalLSB w₂ = evalLSB w / 2 ^ k := evalLSB_drop_eq_div k w
  rw [hsp, List.append_assoc, mealyOut_append]
  have hpre := collatzTk_pre_exact (k := k) ⟨0, hk⟩ ⟨0, by simp⟩ w₁ (by simp [hlen₁])
  have hpre1 : mealyState (collatzTkDelta k) (.pre ⟨0, hk⟩ ⟨0, by simp⟩) w₁ =
      .run ⟨compOddCount k (evalLSB w₁), Nat.lt_succ_of_le (compOddCount_le k (evalLSB w₁))⟩
        ⟨compIter k (evalLSB w₁), compIter_lt_three_pow_oddCount k (evalLSB w₁)
          (by simpa [hlen₁] using evalLSB_lt_two_pow w₁)⟩ := by
    rw [hpre.1]
    exact collatzTk_run_mk_eq (by simp)
  change evalLSB (mealyOut (collatzTkDelta k) (collatzTkOut k) (.pre ⟨0, hk⟩ ⟨0, by simp⟩) w₁ ++
    mealyOut (collatzTkDelta k) (collatzTkOut k)
      (mealyState (collatzTkDelta k) (.pre ⟨0, hk⟩ ⟨0, by simp⟩) w₁)
      (w₂ ++ List.replicate F false)) = _
  rw [hpre1, hpre.2, collatzTk_run_out, evalLSB_append, evalLSB_replicate_false,
      List.length_replicate, zero_add]
  conv_lhs => arg 1; rw [hlen₁]
  have ho_le : compOddCount k (evalLSB w₁) ≤ k := compOddCount_le k (evalLSB w₁)
  have hF' : Nat.clog 2 (3 ^ compOddCount k (evalLSB w₁)) ≤ F :=
    le_trans (Nat.clog_mono_right 2 (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ho_le)) hF
  have hflush := (affCarry_exact_with_flush (M := 3 ^ compOddCount k (evalLSB w₁))
    (Nat.pow_pos (by decide))
    ⟨compIter k (evalLSB w₁), compIter_lt_three_pow_oddCount k (evalLSB w₁)
      (by simpa [hlen₁] using evalLSB_lt_two_pow w₁)⟩ w₂ hF').2
  rw [hflush]
  have hdecomp : evalLSB (w₁ ++ w₂) = evalLSB w₁ + 2 ^ k * evalLSB w₂ := by
    rw [evalLSB_append, hlen₁]
  rw [hdecomp, compIter_add_pow_two]

/-- **Universal Reachability of ALL `2^k - 1 + (3^(k+1) - 1)/2` States (`collatzTk_all_states_reachable`)**:
for EVERY `k ≥ 1`, every state `st : CollatzTkState k` is reachable from `collatzTkInit hk`! -/
theorem collatzTk_all_states_reachable {k : ℕ} (hk : 1 ≤ k) (st : CollatzTkState k) :
    ∃ w : List Bool, mealyState (collatzTkDelta k) (collatzTkInit hk) w = st := by
  cases st with
  | pre s r =>
    refine ⟨toBitsLSB s.val r.val, ?_⟩
    have hpre := collatzTk_pre_short (k := k) ⟨0, hk⟩ ⟨0, by simp⟩ (toBitsLSB s.val r.val)
      (by simp [toBitsLSB_length, s.isLt])
    change mealyState (collatzTkDelta k) (.pre ⟨0, hk⟩ ⟨0, by simp⟩) (toBitsLSB s.val r.val) = _
    rw [hpre.1]
    have hl : (toBitsLSB s.val r.val).length = s.val := toBitsLSB_length s.val r.val
    have he : evalLSB (toBitsLSB s.val r.val) = r.val := evalLSB_toBitsLSB_of_lt r.isLt
    congr 1
    · exact Fin.ext (by simp [hl])
    · refine (Fin.heq_ext_iff ?_).mpr ?_
      · congr 1; simp [hl]
      · simp [he]
  | run o car =>
    -- Use `compParityVec_bijective k` to find a residue `nr < 2^k` with `compOddCount k nr = o.val`!
    let v : Fin k → Bool := fun i => decide (i.val < o.val)
    obtain ⟨r_fin, hr_vec⟩ := (compParityVec_bijective k).2 v
    let nr := r_fin.val
    have hnr_lt : nr < 2 ^ k := r_fin.isLt
    have hr_vec' : compParityVec k nr = v := hr_vec
    have ho_eq : compOddCount k nr = o.val := by
      rw [compOddCount_eq_card_true, hr_vec']
      have hcard : (Finset.univ.filter (fun i : Fin k => decide (i.val < o.val) = true)).card =
          o.val := by
        have hsub : Finset.univ.filter (fun i : Fin k => decide (i.val < o.val) = true) =
            Finset.univ.image (fun j : Fin o.val => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp o.isLt)⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hsub, Finset.card_image_of_injective]
        · exact Fintype.card_fin o.val
        · intro j₁ j₂ h; exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
      exact hcard
    let w₁ := toBitsLSB k nr
    have hpre := collatzTk_pre_exact (k := k) ⟨0, hk⟩ ⟨0, by simp⟩ w₁
      (by simp [w₁, toBitsLSB_length])
    have he1 : evalLSB w₁ = nr := evalLSB_toBitsLSB_of_lt hnr_lt
    let car₀ : Fin (3 ^ o.val) :=
      ⟨compIter k nr, by rw [← ho_eq]; exact compIter_lt_three_pow_oddCount k nr hnr_lt⟩
    obtain ⟨w₂, hw₂⟩ := affCarry_all_states_reachable (M := 3 ^ o.val) (Nat.pow_pos (by decide)) car₀ car
    refine ⟨w₁ ++ w₂, ?_⟩
    rw [mealyState_append]
    change mealyState (collatzTkDelta k)
      (mealyState (collatzTkDelta k) (.pre ⟨0, hk⟩ ⟨0, by simp⟩) w₁) w₂ = _
    rw [hpre.1]
    have hst_eq :
        (CollatzTkState.run ⟨compOddCount k (0 + 2 ^ 0 * evalLSB w₁),
            Nat.lt_succ_of_le (compOddCount_le k _)⟩
          ⟨compIter k (0 + 2 ^ 0 * evalLSB w₁),
            compIter_lt_three_pow_oddCount k _ (by simp [he1, hnr_lt])⟩ : CollatzTkState k) =
        .run o car₀ := by
      have hval : 0 + 2 ^ 0 * evalLSB w₁ = nr := by simp [he1]
      congr 1
      · exact Fin.ext (by dsimp only; rw [hval, ho_eq])
      · refine (Fin.heq_ext_iff ?_).mpr ?_
        · congr 1; dsimp only; rw [hval, ho_eq]
        · simp only [car₀, hval]
    rw [hst_eq, collatzTk_run_state, hw₂]

/-- Mealy output-equivalence on `CollatzTkState k`. -/
def CollatzTkMealyEquiv (k : ℕ) (s₁ s₂ : CollatzTkState k) : Prop :=
  ∀ w : List Bool,
    mealyOut (collatzTkDelta k) (collatzTkOut k) s₁ w =
      mealyOut (collatzTkDelta k) (collatzTkOut k) s₂ w

/-- Every `run` state has a `1`-bit input producing output `true` (since `3^o` is odd!). -/
theorem collatzTk_run_has_true_out (k : ℕ) (o : Fin (k + 1)) (car : Fin (3 ^ o.val)) :
    ∃ b : Bool, collatzTkOut k (.run o car) b = true := by
  rcases Nat.mod_two_eq_zero_or_one car.val with he | ho
  · refine ⟨true, ?_⟩
    simp only [collatzTkOut, affCarryOut, Bool.toNat_true, mul_one, decide_eq_true_eq]
    have h3odd : 3 ^ o.val % 2 = 1 := by
      have : Odd (3 ^ o.val) := Odd.pow (by decide : Odd 3)
      exact Nat.odd_iff.mp this
    omega
  · refine ⟨false, ?_⟩
    simp [collatzTkOut, affCarryOut, ho]

/-- **Universal All-`k` Structural Mealy-Equivalence Classification (`collatzTk_mealy_equiv_iff`)**:
1. Zero `run–run` merges: `run o₁ c₁ ~ run o₂ c₂ ↔ o₁ = o₂ ∧ c₁.val = c₂.val`;
2. Zero `pre–run` merges: `¬ (pre s r ~ run o c)`;
3. Exact `pre–pre` criterion: `pre s₁ r₁ ~ pre s₂ r₂` iff `s₁ = s₂` and `(compOddCount k, compIter k)`
   agrees on `r₁ + 2^{s₁} u` and `r₂ + 2^{s₁} u` for ALL `u < 2^{k - s₁}`! -/
theorem collatzTk_mealy_equiv_run_run {k : ℕ} (o₁ o₂ : Fin (k + 1))
    (c₁ : Fin (3 ^ o₁.val)) (c₂ : Fin (3 ^ o₂.val)) :
    CollatzTkMealyEquiv k (.run o₁ c₁) (.run o₂ c₂) ↔ o₁ = o₂ ∧ c₁.val = c₂.val := by
  constructor
  · intro heq
    let L := Nat.clog 2 (3 ^ k)
    have hL1 : Nat.clog 2 (3 ^ o₁.val) ≤ L :=
      Nat.clog_mono_right 2 (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp o₁.isLt))
    have hL2 : Nat.clog 2 (3 ^ o₂.val) ≤ L :=
      Nat.clog_mono_right 2 (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp o₂.isLt))
    -- Feed `0^L` to read off `c₁ = c₂`
    have hz := congrArg evalLSB (heq (List.replicate L false))
    rw [collatzTk_run_out, collatzTk_run_out] at hz
    have hc1 := (affCarry_exact_with_flush (Nat.pow_pos (by decide)) c₁ [] hL1).2
    have hc2 := (affCarry_exact_with_flush (Nat.pow_pos (by decide)) c₂ [] hL2).2
    simp only [List.nil_append, evalLSB_nil, mul_zero, zero_add] at hc1 hc2
    have hceq : c₁.val = c₂.val := by rw [← hc1, hz, hc2]
    -- Feed `[true] ++ 0^L` to read off `3^{o₁} + c₁ = 3^{o₂} + c₂`, hence `o₁ = o₂`
    have hoz := congrArg evalLSB (heq ([true] ++ List.replicate L false))
    rw [collatzTk_run_out, collatzTk_run_out] at hoz
    have h1 := (affCarry_exact_with_flush (Nat.pow_pos (by decide)) c₁ [true] hL1).2
    have h2 := (affCarry_exact_with_flush (Nat.pow_pos (by decide)) c₂ [true] hL2).2
    simp only [evalLSB_cons, evalLSB_nil, Bool.toNat_true, mul_zero, add_zero, mul_one] at h1 h2
    have h3eq : 3 ^ o₁.val = 3 ^ o₂.val := by omega
    have hoeq : o₁ = o₂ := Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) h3eq)
    exact ⟨hoeq, hceq⟩
  · rintro ⟨rfl, hceq⟩
    have hc : c₁ = c₂ := Fin.ext hceq
    rw [hc]
    intro w; rfl

theorem collatzTk_mealy_not_equiv_pre_run {k : ℕ} (s : Fin k) (r : Fin (2 ^ s.val))
    (o : Fin (k + 1)) (car : Fin (3 ^ o.val)) :
    ¬ CollatzTkMealyEquiv k (.pre s r) (.run o car) := by
  intro heq
  obtain ⟨b, hb⟩ := collatzTk_run_has_true_out k o car
  have h1 := heq [b]
  simp only [mealyOut_cons, mealyOut_nil, collatzTkOut] at h1 hb
  rw [hb] at h1
  exact Bool.noConfusion (List.cons.inj h1).1

theorem collatzTk_mealy_equiv_pre_pre {k : ℕ} (s₁ s₂ : Fin k)
    (r₁ : Fin (2 ^ s₁.val)) (r₂ : Fin (2 ^ s₂.val)) :
    CollatzTkMealyEquiv k (.pre s₁ r₁) (.pre s₂ r₂) ↔
      s₁ = s₂ ∧ ∀ u < 2 ^ (k - s₁.val),
        compOddCount k (r₁.val + 2 ^ s₁.val * u) = compOddCount k (r₂.val + 2 ^ s₁.val * u) ∧
        compIter k (r₁.val + 2 ^ s₁.val * u) = compIter k (r₂.val + 2 ^ s₁.val * u) := by
  constructor
  · intro heq
    -- First show `s₁ = s₂`: from `pre s r`, after `k - s` zeros we hit a `run` state (so some 1-bit
    -- continuation outputs `true`), while any shorter `k - s'` still outputs `false`!
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hcontra : ∀ (sa sb : Fin k) (ra : Fin (2 ^ sa.val)) (rb : Fin (2 ^ sb.val)),
          CollatzTkMealyEquiv k (.pre sa ra) (.pre sb rb) → sa.val < sb.val → False := by
        intro sa sb ra rb hab hlt
        let w₀ := List.replicate (k - sb.val) false
        have hlenb : sb.val + w₀.length = k := by
          simp only [w₀, List.length_replicate]; omega
        have hpre_b := collatzTk_pre_exact sb rb w₀ hlenb
        -- At `pre sb rb`, `w₀` reaches a `run` state, which has a 1-bit `true` output
        obtain ⟨b, hb⟩ := collatzTk_run_has_true_out k
          ⟨compOddCount k (rb.val + 2 ^ sb.val * evalLSB w₀),
            Nat.lt_succ_of_le (compOddCount_le k _)⟩
          ⟨compIter k (rb.val + 2 ^ sb.val * evalLSB w₀),
            compIter_lt_three_pow_oddCount k _ (by
              simp only [w₀, evalLSB_replicate_false, mul_zero, add_zero]
              exact lt_of_lt_of_le rb.isLt (Nat.pow_le_pow_right (by decide) (le_of_lt sb.isLt)))⟩
        have hle_a : sa.val + (w₀ ++ [b]).length ≤ k := by
          have := sa.isLt; have := sb.isLt
          simp only [List.length_append, List.length_singleton, w₀, List.length_replicate]
          omega
        have hpre_a_out :
            mealyOut (collatzTkDelta k) (collatzTkOut k) (.pre sa ra) (w₀ ++ [b]) =
              List.replicate (w₀ ++ [b]).length false := by
          rcases lt_or_eq_of_le hle_a with hlt_a | heq_a
          · exact (collatzTk_pre_short sa ra (w₀ ++ [b]) hlt_a).2
          · exact (collatzTk_pre_exact sa ra (w₀ ++ [b]) heq_a).2
        have hout := hab (w₀ ++ [b])
        rw [hpre_a_out, mealyOut_append, hpre_b.1, hpre_b.2] at hout
        have hlast := congrArg (List.drop w₀.length) hout
        rw [List.drop_left' (List.length_replicate ..)] at hlast
        have hrep_split :
            List.replicate (w₀ ++ [b]).length false =
              List.replicate w₀.length false ++ [false] := by
          rw [List.length_append, List.length_singleton, List.replicate_succ']
        rw [hrep_split, List.drop_left' (List.length_replicate ..)] at hlast
        simp [mealyOut, hb] at hlast
      rcases hlt_or with h1 | h2
      · exact hcontra s₁ s₂ r₁ r₂ heq h1
      · exact hcontra s₂ s₁ r₂ r₁ (fun w => (heq w).symm) h2
    subst hs_eq
    refine ⟨rfl, fun u hu => ?_⟩
    let w₁ := toBitsLSB (k - s₁.val) u
    have hlen₁ : s₁.val + w₁.length = k := by
      simp only [w₁, toBitsLSB_length]; omega
    have he1 : evalLSB w₁ = u := evalLSB_toBitsLSB_of_lt hu
    have hp1 := collatzTk_pre_exact s₁ r₁ w₁ hlen₁
    have hp2 := collatzTk_pre_exact s₁ r₂ w₁ hlen₁
    have hrun_eq : CollatzTkMealyEquiv k
        (mealyState (collatzTkDelta k) (.pre s₁ r₁) w₁)
        (mealyState (collatzTkDelta k) (.pre s₁ r₂) w₁) := by
      intro w₂
      have hall := heq (w₁ ++ w₂)
      rw [mealyOut_append, mealyOut_append] at hall
      have hd := congrArg (List.drop w₁.length) hall
      rw [List.drop_left' (mealyOut_length _ _ _ _),
          List.drop_left' (mealyOut_length _ _ _ _)] at hd
      exact hd
    rw [hp1.1, hp2.1, collatzTk_mealy_equiv_run_run] at hrun_eq
    simp only [he1] at hrun_eq
    exact ⟨congrArg Fin.val hrun_eq.1, hrun_eq.2⟩
  · rintro ⟨rfl, hall⟩ w
    by_cases hshort : s₁.val + w.length < k
    · rw [(collatzTk_pre_short s₁ r₁ w hshort).2, (collatzTk_pre_short s₁ r₂ w hshort).2]
    · let d := k - s₁.val
      have hd_le : d ≤ w.length := by omega
      let w₁ := w.take d
      let w₂ := w.drop d
      have hsp : w = w₁ ++ w₂ := (List.take_append_drop d w).symm
      have hlen₁ : w₁.length = d := List.length_take_of_le hd_le
      have hsum₁ : s₁.val + w₁.length = k := by omega
      have hu_lt : evalLSB w₁ < 2 ^ (k - s₁.val) := by
        simpa [hlen₁, d] using evalLSB_lt_two_pow w₁
      have ⟨ho, hi⟩ := hall (evalLSB w₁) hu_lt
      have hp1 := collatzTk_pre_exact s₁ r₁ w₁ hsum₁
      have hp2 := collatzTk_pre_exact s₁ r₂ w₁ hsum₁
      rw [hsp, mealyOut_append, mealyOut_append, hp1.1, hp1.2, hp2.1, hp2.2]
      congr 1
      have hpow_k : 2 ^ k = 2 ^ s₁.val * 2 ^ (k - s₁.val) := by
        rw [← pow_add, show s₁.val + (k - s₁.val) = k by have := s₁.isLt; omega]
      have hnr1_lt : r₁.val + 2 ^ s₁.val * evalLSB w₁ < 2 ^ k := by
        have := r₁.isLt; rw [hpow_k]; nlinarith
      have hnr2_lt : r₂.val + 2 ^ s₁.val * evalLSB w₁ < 2 ^ k := by
        have := r₂.isLt; rw [hpow_k]; nlinarith
      have hst_eq :
          (CollatzTkState.run
            ⟨compOddCount k (r₁.val + 2 ^ s₁.val * evalLSB w₁),
              Nat.lt_succ_of_le (compOddCount_le k _)⟩
            ⟨compIter k (r₁.val + 2 ^ s₁.val * evalLSB w₁),
              compIter_lt_three_pow_oddCount k _ hnr1_lt⟩ : CollatzTkState k) =
          .run
            ⟨compOddCount k (r₂.val + 2 ^ s₁.val * evalLSB w₁),
              Nat.lt_succ_of_le (compOddCount_le k _)⟩
            ⟨compIter k (r₂.val + 2 ^ s₁.val * evalLSB w₁),
              compIter_lt_three_pow_oddCount k _ hnr2_lt⟩ := by
        congr 1
        · exact Fin.ext ho
        · refine (Fin.heq_ext_iff ?_).mpr hi
          dsimp only; rw [ho]
      rw [hst_eq]

/-- **Exact Collatz 3-Step Algebraic Coalescence (`compIter_three_coalesce_4_5`)**:
for ALL `m : ℕ`, `8m + 4` and `8m + 5` coalesce in 3 compressed Collatz steps to `3m + 2`
with identical odd-step count `1`! -/
theorem compIter_three_coalesce_4_5 (m : ℕ) :
    compIter 3 (8 * m + 4) = 3 * m + 2 ∧
    compIter 3 (8 * m + 5) = 3 * m + 2 ∧
    compOddCount 3 (8 * m + 4) = 1 ∧
    compOddCount 3 (8 * m + 5) = 1 := by
  have hm4 : (8 * m + 4) % 2 = 0 := by omega
  have hm2 : (4 * m + 2) % 2 = 0 := by omega
  have hm1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have gm5 : (8 * m + 5) % 2 ≠ 0 := by omega
  have gm8 : (12 * m + 8) % 2 = 0 := by omega
  have gm4 : (6 * m + 4) % 2 = 0 := by omega
  have h1 : compStep (8 * m + 4) = 4 * m + 2 := by simp [compStep, hm4]; omega
  have h2 : compStep (4 * m + 2) = 2 * m + 1 := by simp [compStep, hm2]; omega
  have h3 : compStep (2 * m + 1) = 3 * m + 2 := by simp [compStep]; omega
  have g1 : compStep (8 * m + 5) = 12 * m + 8 := by simp [compStep, gm5]; omega
  have g2 : compStep (12 * m + 8) = 6 * m + 4 := by simp [compStep, gm8]; omega
  have g3 : compStep (6 * m + 4) = 3 * m + 2 := by simp [compStep, gm4]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [compIter, h1, h2, h3]
  · simp [compIter, g1, g2, g3]
  · simp [compOddCount, h1, h2, hm4, hm2]
  · simp [compOddCount, g1, g2, gm5, gm8, gm4]

/-- **Universal `k ≥ 4` Prefix-Tree Coalescence Theorem (`collatzTk_pre3_4_5_equiv`)**:
for EVERY `k ≥ 4`, the distinct prefix states `pre 3 4` and `pre 3 5` are Mealy-equivalent! -/
theorem collatzTk_pre3_4_5_equiv {k : ℕ} (hk : 4 ≤ k) :
    CollatzTkMealyEquiv k (.pre ⟨3, by omega⟩ ⟨4, by dsimp; decide⟩)
      (.pre ⟨3, by omega⟩ ⟨5, by dsimp; decide⟩) := by
  rw [collatzTk_mealy_equiv_pre_pre]
  refine ⟨rfl, fun u _ => ?_⟩
  have hadd : k = 3 + (k - 3) := by omega
  have hc := compIter_three_coalesce_4_5 u
  have h4 : 4 + 2 ^ 3 * u = 8 * u + 4 := by ring
  have h5 : 5 + 2 ^ 3 * u = 8 * u + 5 := by ring
  rw [h4, h5]
  -- Split `compIter k` and `compOddCount k` at step 3
  have hiter_add : ∀ (a b x : ℕ), compIter (a + b) x = compIter b (compIter a x) := by
    intro a b x
    simp only [compIter, add_comm a b, Function.iterate_add_apply]
  have hodd_add : ∀ (a b x : ℕ),
      compOddCount (a + b) x = compOddCount a x + compOddCount b (compIter a x) := by
    intro a
    induction a with
    | zero => intro b x; simp [compOddCount, compIter]
    | succ a iha =>
      intro b x
      rw [Nat.succ_add, compOddCount, compOddCount, iha b (compStep x)]
      simp only [compIter, Function.iterate_succ_apply]
      omega
  conv_lhs => rw [hadd]
  conv_rhs => rw [hadd]
  constructor
  · rw [hodd_add, hodd_add, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · rw [hiter_add, hiter_add, hc.1, hc.2.1]

/-- Computable Boolean check for same-depth `pre–pre` Mealy equivalence on `CollatzTkState k`. -/
def collatzTkPreEquivBool (k s r₁ r₂ : ℕ) : Bool :=
  (List.range (2 ^ (k - s))).all fun u =>
    decide (compOddCount k (r₁ + 2 ^ s * u) = compOddCount k (r₂ + 2 ^ s * u) ∧
      compIter k (r₁ + 2 ^ s * u) = compIter k (r₂ + 2 ^ s * u))

theorem collatzTkPreEquivBool_eq_true_iff {k : ℕ} (s : Fin k)
    (r₁ r₂ : Fin (2 ^ s.val)) :
    collatzTkPreEquivBool k s.val r₁.val r₂.val = true ↔
      CollatzTkMealyEquiv k (.pre s r₁) (.pre s r₂) := by
  rw [collatzTk_mealy_equiv_pre_pre]
  simp [collatzTkPreEquivBool]

/-- Decidability of `CollatzTkMealyEquiv k` via our universal structural theorem. -/
instance instDecidableCollatzTkMealyEquiv (k : ℕ) (s₁ s₂ : CollatzTkState k) :
    Decidable (CollatzTkMealyEquiv k s₁ s₂) := by
  cases s₁ with
  | pre a ra =>
    cases s₂ with
    | pre b rb =>
      by_cases hab : a = b
      · subst hab
        exact decidable_of_iff (collatzTkPreEquivBool k a.val ra.val rb.val = true)
          (collatzTkPreEquivBool_eq_true_iff a ra rb)
      · exact isFalse (fun h => hab ((collatzTk_mealy_equiv_pre_pre a b ra rb).mp h).1)
    | run o car =>
      exact isFalse (collatzTk_mealy_not_equiv_pre_run a ra o car)
  | run o₁ c₁ =>
    cases s₂ with
    | pre b rb =>
      exact isFalse (fun h => collatzTk_mealy_not_equiv_pre_run b rb o₁ c₁ (fun w => (h w).symm))
    | run o₂ c₂ =>
      exact decidable_of_iff (o₁ = o₂ ∧ c₁.val = c₂.val)
        (collatzTk_mealy_equiv_run_run o₁ o₂ c₁ c₂).symm

/-- Setoid of Mealy output-equivalence on `CollatzTkState k`. -/
def collatzTkSetoid (k : ℕ) : Setoid (CollatzTkState k) where
  r := CollatzTkMealyEquiv k
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

/-- Number of canonical `pre` equivalence classes at depth `s < k` (counting least representatives). -/
def numDistinctPreClasses (k s : ℕ) : ℕ :=
  ((List.range (2 ^ s)).filter fun r =>
    (List.range r).all fun r' => !collatzTkPreEquivBool k s r' r).length

/-- Exact minimal Mealy state count formula for `2^k T^k`:
`(3^(k + 1) - 1) / 2 + ∑ s < k, numDistinctPreClasses k s`. -/
def collatzTkMinStateCount (k : ℕ) : ℕ :=
  (3 ^ (k + 1) - 1) / 2 + (List.range k).foldl (fun acc s => acc + numDistinctPreClasses k s) 0

/-- **Universal All-`k` Quotient-Minimization Theorem (`collatzTk_quotient_exact_minimal`)**:
for EVERY `k ≥ 1`, the quotient `Q_k := Quotient (collatzTkSetoid k)` realizes the exact `2^k T^k`
Mealy transducer, has cardinality `collatzTkMinStateCount k`, and EVERY finite Mealy machine
realizing `2^k T^k` has at least `collatzTkMinStateCount k` states! -/
theorem collatzTk_quotient_exact_minimal {k : ℕ} (hk : 1 ≤ k) :
    (∃ (Q : Type) (_ : Fintype Q) (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
      Fintype.card Q = collatzTkMinStateCount k ∧
      ∀ w : List Bool,
        mealyOut δ out q₀ w =
          mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkInit hk) w) ∧
    (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
      (∀ w : List Bool,
        mealyOut δ out q₀ w =
          mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkInit hk) w) →
      collatzTkMinStateCount k ≤ Fintype.card Q) := by
  classical
  -- Canonical representative subset `Canon ⊆ CollatzTkState k`:
  -- all `run o car` states + all least-`r` `pre s r` states!
  let isCanon : CollatzTkState k → Bool
    | .run _ _ => true
    | .pre s r => (List.range r.val).all fun r' => !collatzTkPreEquivBool k s.val r' r.val
  let Canon := { st : CollatzTkState k // isCanon st = true }
  -- Helper: every state has a UNIQUE Mealy-equivalent state in `Canon`
  have hex_canon : ∀ st : CollatzTkState k,
      ∃ c : Canon, CollatzTkMealyEquiv k st c.val := by
    intro st
    cases st with
    | run o car =>
      exact ⟨⟨.run o car, rfl⟩, fun _ => rfl⟩
    | pre s r =>
      have hex' : ∃ r' : ℕ, ∃ h : r' < 2 ^ s.val,
          CollatzTkMealyEquiv k (.pre s r) (.pre s ⟨r', h⟩) :=
        ⟨r.val, r.isLt, fun _ => rfl⟩
      let r0 := Nat.find hex'
      obtain ⟨hr0_lt, hr0_eq⟩ := Nat.find_spec hex'
      have hmin : isCanon (.pre s ⟨r0, hr0_lt⟩) = true := by
        simp only [isCanon, List.all_eq_true, List.mem_range, Bool.not_eq_true']
        intro r' hr'
        by_contra hne
        have htrue : collatzTkPreEquivBool k s.val r' r0 = true := by
          cases h : collatzTkPreEquivBool k s.val r' r0 <;> simp_all
        have hlt' : r' < 2 ^ s.val := lt_trans hr' hr0_lt
        have heq' : CollatzTkMealyEquiv k (.pre s ⟨r', hlt'⟩) (.pre s ⟨r0, hr0_lt⟩) :=
          (collatzTkPreEquivBool_eq_true_iff s ⟨r', hlt'⟩ ⟨r0, hr0_lt⟩).mp htrue
        have htrans : CollatzTkMealyEquiv k (.pre s r) (.pre s ⟨r', hlt'⟩) :=
          fun w => (hr0_eq w).trans (heq' w).symm
        exact Nat.find_min hex' hr' ⟨hlt', htrans⟩
      exact ⟨⟨.pre s ⟨r0, hr0_lt⟩, hmin⟩, hr0_eq⟩
  have hcanon_inj : ∀ c₁ c₂ : Canon, CollatzTkMealyEquiv k c₁.val c₂.val → c₁ = c₂ := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    apply Subtype.ext
    cases s₁ with
    | run o₁ c₁ =>
      cases s₂ with
      | pre s r =>
        exact absurd (fun w => (heq w).symm) (collatzTk_mealy_not_equiv_pre_run s r o₁ c₁)
      | run o₂ c₂ =>
        obtain ⟨rfl, hval⟩ := (collatzTk_mealy_equiv_run_run o₁ o₂ c₁ c₂).mp heq
        rw [Fin.ext hval]
    | pre s₁ r₁ =>
      cases s₂ with
      | run o c =>
        exact absurd heq (collatzTk_mealy_not_equiv_pre_run s₁ r₁ o c)
      | pre s₂ r₂ =>
        have hs := ((collatzTk_mealy_equiv_pre_pre s₁ s₂ r₁ r₂).mp heq).1
        subst hs
        by_contra hne
        have hval_ne : r₁.val ≠ r₂.val := fun h => hne (congrArg (CollatzTkState.pre s₁) (Fin.ext h))
        rcases lt_or_gt_of_ne hval_ne with h12 | h21
        · simp only [isCanon, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hs₂
          have hfl := hs₂ r₁.val h12
          have htr := (collatzTkPreEquivBool_eq_true_iff s₁ r₁ r₂).mpr heq
          rw [htr] at hfl; exact Bool.noConfusion hfl
        · simp only [isCanon, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hs₁
          have hfl := hs₁ r₂.val h21
          have htr := (collatzTkPreEquivBool_eq_true_iff s₁ r₂ r₁).mpr (fun w => (heq w).symm)
          rw [htr] at hfl; exact Bool.noConfusion hfl
  -- Compute `Fintype.card Canon = collatzTkMinStateCount k`!
  have hcard_canon : Fintype.card Canon = collatzTkMinStateCount k := by
    rw [Fintype.card_subtype]
    have hsplit :
        (Finset.univ.filter (fun st : CollatzTkState k => isCanon st = true)).card =
        (Finset.univ.filter (fun st : (Σ s : Fin k, Fin (2 ^ s.val)) ⊕
            (Σ o : Fin (k + 1), Fin (3 ^ o.val)) =>
          isCanon ((collatzTkStateEquiv k).symm st) = true)).card := by
      refine Finset.card_bij (fun st _ => collatzTkStateEquiv k st) ?_ ?_ ?_
      · intro st hst
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst ⊢
        simpa using hst
      · intro a _ b _ h; exact (collatzTkStateEquiv k).injective h
      · intro y hy
        refine ⟨(collatzTkStateEquiv k).symm y, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy
    rw [hsplit]
    have hsum_filt :
        (Finset.univ.filter (fun st : (Σ s : Fin k, Fin (2 ^ s.val)) ⊕
            (Σ o : Fin (k + 1), Fin (3 ^ o.val)) =>
          isCanon ((collatzTkStateEquiv k).symm st) = true)).card =
        (Finset.univ.filter (fun p : Σ s : Fin k, Fin (2 ^ s.val) =>
          isCanon (.pre p.1 p.2) = true)).card +
        Fintype.card (Σ o : Fin (k + 1), Fin (3 ^ o.val)) := by
      have hdisj : Disjoint
          ((Finset.univ.filter (fun p : Σ s : Fin k, Fin (2 ^ s.val) =>
            isCanon (.pre p.1 p.2) = true)).image Sum.inl)
          (Finset.univ.image (Sum.inr : (Σ o : Fin (k + 1), Fin (3 ^ o.val)) → _)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        cases h
      have hunion :
          Finset.univ.filter (fun st : (Σ s : Fin k, Fin (2 ^ s.val)) ⊕
              (Σ o : Fin (k + 1), Fin (3 ^ o.val)) =>
            isCanon ((collatzTkStateEquiv k).symm st) = true) =
          (Finset.univ.filter (fun p : Σ s : Fin k, Fin (2 ^ s.val) =>
            isCanon (.pre p.1 p.2) = true)).image Sum.inl ∪
          Finset.univ.image Sum.inr := by
        ext x
        cases x with
        | inl p =>
          cases p with | mk s r =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
            exists_false, or_false]
          rfl
        | inr q =>
          cases q with | mk o car =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, Sum.inr.injEq, false_or]
          exact ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    rw [hsum_filt]
    have hrun_card : Fintype.card (Σ o : Fin (k + 1), Fin (3 ^ o.val)) = (3 ^ (k + 1) - 1) / 2 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have hsum3 : ∀ n : ℕ, 2 * (∑ i : Fin (n + 1), 3 ^ i.val) = 3 ^ (n + 1) - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, mul_add]
          simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
          rw [ih]
          have h1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
          omega
      have := hsum3 k
      omega
    have hpre_card :
        (Finset.univ.filter (fun p : Σ s : Fin k, Fin (2 ^ s.val) =>
          isCanon (.pre p.1 p.2) = true)).card =
        (List.range k).foldl (fun acc s => acc + numDistinctPreClasses k s) 0 := by
      have hfold : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun acc s => acc + numDistinctPreClasses k s) a =
            a + (l.map (numDistinctPreClasses k)).sum := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ih =>
          intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
      rw [hfold, zero_add]
      have hsum_fin : ((List.range k).map (numDistinctPreClasses k)).sum =
          ∑ s : Fin k, numDistinctPreClasses k s.val := by
        have hlr : ∀ n : ℕ, ((List.range n).map (numDistinctPreClasses k)).sum =
            ∑ i ∈ Finset.range n, numDistinctPreClasses k i := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih, Finset.sum_range_succ]
        rw [hlr k, ← Fin.sum_univ_eq_sum_range]
      rw [hsum_fin]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
        (s := Finset.univ.filter (fun p : Σ s : Fin k, Fin (2 ^ s.val) =>
          isCanon (.pre p.1 p.2) = true))
        (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold numDistinctPreClasses
      have hcard_l :
          ((List.range (2 ^ s.val)).filter (fun r =>
            (List.range r).all fun r' => !collatzTkPreEquivBool k s.val r' r)).length =
          ((Finset.range (2 ^ s.val)).filter (fun r =>
            (List.range r).all fun r' => !collatzTkPreEquivBool k s.val r' r)).card := by
        have hnd : (List.range (2 ^ s.val)).Nodup := List.nodup_range
        rw [← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1
        ext r
        simp
      rw [hcard_l]
      refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hc, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨p.2.isLt, hc⟩
      · intro p₁ hp₁ p₂ hp₂ hval
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        cases p₁ with | mk s₁ r₁ =>
        cases p₂ with | mk s₂ r₂ =>
        dsimp only at hp₁ hp₂ hval
        rcases hp₁ with ⟨_, hs1⟩
        rcases hp₂ with ⟨_, hs2⟩
        subst hs1; subst hs2
        congr 1; exact Fin.ext hval
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨⟨s, ⟨r, hr.1⟩⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr.2, trivial⟩
    rw [hrun_card, hpre_card, collatzTkMinStateCount, add_comm]
  -- Now construct the quotient Mealy machine on `Canon` and prove both upper & lower bounds!
  choose canonOf hcanonOf using hex_canon
  have hstep_equiv : ∀ (st₁ st₂ : CollatzTkState k) (b : Bool),
      CollatzTkMealyEquiv k st₁ st₂ →
      CollatzTkMealyEquiv k (collatzTkDelta k st₁ b) (collatzTkDelta k st₂ b) := by
    intro st₁ st₂ b h w
    have hcons := h (b :: w)
    exact (List.cons.inj hcons).2
  have hout_equiv : ∀ (st₁ st₂ : CollatzTkState k) (b : Bool),
      CollatzTkMealyEquiv k st₁ st₂ →
      collatzTkOut k st₁ b = collatzTkOut k st₂ b := by
    intro st₁ st₂ b h
    exact (List.cons.inj (h [b])).1
  let q₀ : Canon := canonOf (collatzTkInit hk)
  let qδ : Canon → Bool → Canon := fun c b => canonOf (collatzTkDelta k c.val b)
  let qout : Canon → Bool → Bool := fun c b => collatzTkOut k c.val b
  have hsim : ∀ (w : List Bool) (st : CollatzTkState k),
      mealyOut qδ qout (canonOf st) w =
        mealyOut (collatzTkDelta k) (collatzTkOut k) st w := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro st
      simp only [mealyOut_cons, qδ, qout]
      have h1 : collatzTkOut k (canonOf st).val b = collatzTkOut k st b :=
        (hout_equiv st (canonOf st).val b (hcanonOf st)).symm
      have h2 : mealyOut qδ qout (canonOf (collatzTkDelta k (canonOf st).val b)) bs =
          mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkDelta k (canonOf st).val b) bs :=
        ih (collatzTkDelta k (canonOf st).val b)
      have h3 : mealyOut (collatzTkDelta k) (collatzTkOut k)
            (collatzTkDelta k (canonOf st).val b) bs =
          mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkDelta k st b) bs :=
        (hstep_equiv st (canonOf st).val b (hcanonOf st) bs).symm
      rw [h1, h2, h3]
  refine ⟨⟨Canon, inferInstance, q₀, qδ, qout, hcard_canon, fun w => hsim w (collatzTkInit hk)⟩, ?_⟩
  -- Universal lower bound over EVERY finite Mealy machine `(Q, q₀', δ', out')`!
  intro Q _ q₀' δ' out' hreal
  choose reach hreach using collatzTk_all_states_reachable hk
  let f : Canon → Q := fun c => mealyState δ' q₀' (reach c.val)
  have hinj : Function.Injective f := by
    intro c₁ c₂ hf
    apply hcanon_inj c₁ c₂
    intro w
    have h1 := hreal (reach c₁.val ++ w)
    have h2 := hreal (reach c₂.val ++ w)
    rw [mealyOut_append, mealyOut_append, hreach c₁.val] at h1
    rw [mealyOut_append, mealyOut_append, hreach c₂.val] at h2
    have hd1 := congrArg (List.drop (reach c₁.val).length) h1
    have hd2 := congrArg (List.drop (reach c₂.val).length) h2
    rw [List.drop_left' (mealyOut_length _ _ _ _),
        List.drop_left' (mealyOut_length _ _ _ _)] at hd1 hd2
    change mealyOut δ' out' (f c₁) w = _ at hd1
    change mealyOut δ' out' (f c₂) w = _ at hd2
    rw [hf] at hd1
    exact hd1.symm.trans hd2
  rw [← hcard_canon]
  exact Fintype.card_le_of_injective f hinj

/-- **Certified Exact Minimal Mealy State Counts for `2^k T^k` (`k = 1..5`)**:
- `k = 1`: `5` (`0` merges)
- `k = 2`: `16` (`0` merges)
- `k = 3`: `47` (`0` merges)
- `k = 4`: `135` (`1` merge: `136 → 135` via `pre 3 4 ~ pre 3 5`!)
- `k = 5`: `390` (`5` merges: `395 → 390`!) -/
theorem collatzTkMinStateCount_1_to_5 :
    collatzTkMinStateCount 1 = 5 ∧
    collatzTkMinStateCount 2 = 16 ∧
    collatzTkMinStateCount 3 = 47 ∧
    collatzTkMinStateCount 4 = 135 ∧
    collatzTkMinStateCount 5 = 390 := by
  decide

/-- Certified algebraic verification of ALL 5 prefix-tree coalescences at `k = 5`:
`(3, 4~5)`, `(4, 2~3)`, `(4, 4~5)`, `(4, 8~10)`, `(4, 12~13)`. -/
theorem collatzTk_k5_five_coalescence_merges :
    CollatzTkMealyEquiv 5 (.pre ⟨3, by decide⟩ ⟨4, by decide⟩) (.pre ⟨3, by decide⟩ ⟨5, by decide⟩) ∧
    CollatzTkMealyEquiv 5 (.pre ⟨4, by decide⟩ ⟨2, by decide⟩) (.pre ⟨4, by decide⟩ ⟨3, by decide⟩) ∧
    CollatzTkMealyEquiv 5 (.pre ⟨4, by decide⟩ ⟨4, by decide⟩) (.pre ⟨4, by decide⟩ ⟨5, by decide⟩) ∧
    CollatzTkMealyEquiv 5 (.pre ⟨4, by decide⟩ ⟨8, by decide⟩) (.pre ⟨4, by decide⟩ ⟨10, by decide⟩) ∧
    CollatzTkMealyEquiv 5 (.pre ⟨4, by decide⟩ ⟨12, by decide⟩) (.pre ⟨4, by decide⟩ ⟨13, by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← collatzTkPreEquivBool_eq_true_iff]; decide

end CollatzTkMealyTransducer

/-!
## Part 3 — Universal Exact Minimal DFA Theorem for ALL Parity Cylinders `C_w`
-/

section ParityCylinderMinimalDFA

/-- Unique Terras residue `r_w < 2^k` corresponding to parity vector `w : Fin k → Bool`. -/
noncomputable def cylinderResidue (k : ℕ) (w : Fin k → Bool) : Fin (2 ^ k) :=
  Function.surjInv (compParityVec_bijective k).2 w

theorem compParityVec_eq_iff_mod_cylinderResidue (k : ℕ) (w : Fin k → Bool) (n : ℕ) :
    compParityVec k n = w ↔ n % 2 ^ k = (cylinderResidue k w).val := by
  let z : Fin (2 ^ k) := cylinderResidue k w
  have hz : compParityVec k z.val = w := Function.surjInv_eq (compParityVec_bijective k).2 w
  constructor
  · intro hn
    have hmod : compParityVec k (n % 2 ^ k) = compParityVec k z.val := by
      rw [compParityVec_mod, hn, hz]
    have hfin : (⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)) = z :=
      (compParityVec_bijective k).1 hmod
    exact congrArg Fin.val hfin
  · intro hmod
    rw [← compParityVec_mod k n, hmod, hz]

/-- LSB-first binary language of parity cylinder `C_w = {n : compParityVec k n = w}`. -/
def parityCylinderLangLSB (k : ℕ) (w : Fin k → Bool) (bits : List Bool) : Prop :=
  compParityVec k (evalLSB bits) = w

/-- MSB-first binary language of parity cylinder `C_w = {n : compParityVec k n = w}`. -/
def parityCylinderLangMSB (k : ℕ) (w : Fin k → Bool) (bits : List Bool) : Prop :=
  compParityVec k (evalMSB bits) = w

/-! ### Part 3A: Universal Exact `(k + 2)`-State LSB-First Minimal DFA -/

/-- Transition function of the exact `(k + 2)`-state LSB-first DFA for `{n : n ≡ r mod 2^k}`:
states `0..k-1` match the first `s` LSB bits of `r`, state `k` is the accepting sink,
and state `k + 1` is the rejecting sink. -/
def singletonLSBDelta (k r : ℕ) (q : Fin (k + 2)) (b : Bool) : Fin (k + 2) :=
  if hlt : q.val < k then
    if b == r.testBit q.val then ⟨q.val + 1, by omega⟩
    else ⟨k + 1, by omega⟩
  else q

/-- Acceptance predicate of the `(k + 2)`-state LSB-first DFA for `{n : n ≡ r mod 2^k}`:
a prefix state `s < k` accepts iff `r < 2^s` (all higher bits of `r` are `0`); state `k` accepts;
state `k + 1` rejects. -/
def singletonLSBAcc (k r : ℕ) (q : Fin (k + 2)) : Prop :=
  (q.val < k ∧ r < 2 ^ q.val) ∨ q.val = k

theorem mod2PowSingleton_lsb_upper {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r < 2 ^ k) :
    ∀ bits : List Bool,
      singletonLSBAcc k r (mealyState (singletonLSBDelta k r) ⟨0, by omega⟩ bits) ↔
        evalLSB bits % 2 ^ k = r := by
  have htrack : ∀ (w : List Bool),
      (∀ hlen : w.length < k, evalLSB w = r % 2 ^ w.length →
        mealyState (singletonLSBDelta k r) ⟨0, by omega⟩ w = ⟨w.length, by omega⟩) ∧
      (k ≤ w.length ∧ evalLSB w % 2 ^ k = r →
        mealyState (singletonLSBDelta k r) ⟨0, by omega⟩ w = ⟨k, by omega⟩) ∧
      ((w.length < k ∧ evalLSB w ≠ r % 2 ^ w.length) ∨
       (k ≤ w.length ∧ evalLSB w % 2 ^ k ≠ r) →
        mealyState (singletonLSBDelta k r) ⟨0, by omega⟩ w = ⟨k + 1, by omega⟩) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ _ => rfl, fun h => by exfalso; simp only [List.length_nil] at h; omega, fun h => ?_⟩
      exfalso
      rcases h with ⟨_, hne⟩ | ⟨hge, _⟩
      · simp [evalLSB, Nat.mod_one] at hne
      · simp only [List.length_nil] at hge; omega
    | append_singleton ws b ih =>
      have hsink_k : ∀ b', singletonLSBDelta k r ⟨k, by omega⟩ b' = ⟨k, by omega⟩ := by
        intro b'; simp [singletonLSBDelta]
      have hsink_r : ∀ b', singletonLSBDelta k r ⟨k + 1, by omega⟩ b' = ⟨k + 1, by omega⟩ := by
        intro b'; simp [singletonLSBDelta]
      rw [mealyState_append, mealyState_cons, mealyState_nil]
      have heval : evalLSB (ws ++ [b]) = evalLSB ws + 2 ^ ws.length * b.toNat := by
        rw [evalLSB_append]; simp [evalLSB]
      have hbit_r : ∀ s : ℕ, r % 2 ^ (s + 1) = r % 2 ^ s + 2 ^ s * (r.testBit s).toNat := by
        intro s
        have h1 : r % 2 ^ (s + 1) = r % 2 ^ s + 2 ^ s * ((r / 2 ^ s) % 2) := by
          have hd := Nat.div_add_mod (r / 2 ^ s) 2
          have hdm := Nat.div_add_mod r (2 ^ s)
          have hl1 : r % 2 ^ s < 2 ^ s := Nat.mod_lt r (Nat.two_pow_pos s)
          have hl2 : (r / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
          have hrew : r = 2 ^ (s + 1) * (r / 2 ^ s / 2) + (r % 2 ^ s + 2 ^ s * ((r / 2 ^ s) % 2)) := by
            have hsub : 2 ^ s * (r / 2 ^ s) =
                2 ^ s * (2 * (r / 2 ^ s / 2) + (r / 2 ^ s) % 2) :=
              congrArg (2 ^ s * ·) hd.symm
            have hmul_assoc : 2 ^ (s + 1) * (r / 2 ^ s / 2) = 2 ^ s * 2 * (r / 2 ^ s / 2) := by
              rw [hpow]
            linarith
          have hlt_s1 : r % 2 ^ s + 2 ^ s * ((r / 2 ^ s) % 2) < 2 ^ (s + 1) := by
            have hle1 : (r / 2 ^ s) % 2 ≤ 1 := by omega
            have hmul_le : 2 ^ s * ((r / 2 ^ s) % 2) ≤ 2 ^ s := by
              calc
                2 ^ s * ((r / 2 ^ s) % 2) ≤ 2 ^ s * 1 := Nat.mul_le_mul_left _ hle1
                _ = 2 ^ s := mul_one _
            rw [hpow]; omega
          conv_lhs => rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_s1]
        have htb : (r.testBit s).toNat = (r / 2 ^ s) % 2 := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ s) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [h1, htb]
      refine ⟨?_, ?_, ?_⟩
      · intro hlen heq
        simp only [List.length_append, List.length_singleton] at hlen heq ⊢
        have hws_lt : ws.length < k := by omega
        have hws_eq : evalLSB ws = r % 2 ^ ws.length := by
          have hmod := congrArg (· % 2 ^ ws.length) heq
          rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (evalLSB_lt_two_pow ws),
              Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 (by omega))] at hmod
          exact hmod
        rw [ih.1 hws_lt hws_eq]
        have hb_eq : b = r.testBit ws.length := by
          rw [heval, hws_eq, hbit_r ws.length] at heq
          have hmul : 2 ^ ws.length * b.toNat = 2 ^ ws.length * (r.testBit ws.length).toNat := by
            omega
          have hnat := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos ws.length) hmul
          cases b <;> cases htb : r.testBit ws.length <;> simp_all
        simp [singletonLSBDelta, hws_lt, hb_eq]
      · rintro ⟨hlen, heq⟩
        simp only [List.length_append, List.length_singleton] at hlen
        by_cases hws_ge : k ≤ ws.length
        · have hws_mod : evalLSB ws % 2 ^ k = r := by
            rw [heval] at heq
            have hdvd : 2 ^ k ∣ 2 ^ ws.length := Nat.pow_dvd_pow 2 hws_ge
            rcases hdvd with ⟨q, hq⟩
            rw [hq, mul_assoc, Nat.add_mul_mod_self_left] at heq
            exact heq
          rw [ih.2.1 ⟨hws_ge, hws_mod⟩, hsink_k]
        · have hws_eq_len : ws.length + 1 = k := by omega
          have hws_lt : ws.length < k := by omega
          have hlt_full : evalLSB (ws ++ [b]) < 2 ^ k := by
            simpa [List.length_append, hws_eq_len] using evalLSB_lt_two_pow (ws ++ [b])
          rw [Nat.mod_eq_of_lt hlt_full] at heq
          have hws_eq : evalLSB ws = r % 2 ^ ws.length := by
            have hmod := congrArg (· % 2 ^ ws.length) heq
            rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (evalLSB_lt_two_pow ws)] at hmod
            exact hmod
          rw [ih.1 hws_lt hws_eq]
          have hb_eq : b = r.testBit ws.length := by
            have hr_mod : r = r % 2 ^ (ws.length + 1) := by
              rw [hws_eq_len, Nat.mod_eq_of_lt hr]
            rw [hr_mod, hbit_r ws.length, heval, hws_eq] at heq
            have hmul : 2 ^ ws.length * b.toNat = 2 ^ ws.length * (r.testBit ws.length).toNat := by
              omega
            have hnat := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos ws.length) hmul
            cases b <;> cases htb : r.testBit ws.length <;> simp [htb] at hnat ⊢
          simp only [singletonLSBDelta, hws_lt, hb_eq, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
          exact Fin.ext hws_eq_len
      · intro hbad
        by_cases hws_ge : k ≤ ws.length
        · have hws_ne : evalLSB ws % 2 ^ k ≠ r := by
            rcases hbad with ⟨hlen, _⟩ | ⟨_, hne⟩
            · simp at hlen; omega
            · rw [heval] at hne
              rcases Nat.pow_dvd_pow 2 hws_ge with ⟨q, hq⟩
              rw [hq, mul_assoc, Nat.add_mul_mod_self_left] at hne
              exact hne
          rw [ih.2.2 (Or.inr ⟨hws_ge, hws_ne⟩), hsink_r]
        · have hws_lt : ws.length < k := by omega
          by_cases hws_eq : evalLSB ws = r % 2 ^ ws.length
          · rw [ih.1 hws_lt hws_eq]
            have hb_ne : b ≠ r.testBit ws.length := by
              intro hbe
              have hval_eq : evalLSB (ws ++ [b]) = r % 2 ^ (ws.length + 1) := by
                rw [heval, hws_eq, hbe, hbit_r ws.length]
              rcases hbad with ⟨hlen, hne⟩ | ⟨hlen, hne⟩
              · simp only [List.length_append, List.length_singleton] at hne
                exact hne hval_eq
              · simp only [List.length_append, List.length_singleton] at hlen
                have heql : ws.length + 1 = k := by omega
                rw [heql, Nat.mod_eq_of_lt hr] at hval_eq
                rw [hval_eq, Nat.mod_eq_of_lt hr] at hne
                exact hne rfl
            simp [singletonLSBDelta, hws_lt, hb_ne]
          · rw [ih.2.2 (Or.inl ⟨hws_lt, hws_eq⟩), hsink_r]
  intro bits
  have ht := htrack bits
  by_cases hlen : bits.length < k
  · by_cases heq : evalLSB bits = r % 2 ^ bits.length
    · rw [ht.1 hlen heq]
      simp only [singletonLSBAcc, hlen, true_and, show bits.length ≠ k by omega, or_false]
      have hmod_eq : evalLSB bits % 2 ^ k = evalLSB bits :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le (evalLSB_lt_two_pow bits)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hmod_eq, heq]
      constructor
      · intro hlt; exact Nat.mod_eq_of_lt hlt
      · intro hrm; rw [← hrm]; exact Nat.mod_lt r (Nat.two_pow_pos bits.length)
    · rw [ht.2.2 (Or.inl ⟨hlen, heq⟩)]
      simp only [singletonLSBAcc, show ¬ (k + 1 < k) by omega, false_and,
        show k + 1 ≠ k by omega, or_self, false_iff]
      intro hmod
      have hlt_k : evalLSB bits < 2 ^ k :=
        lt_of_lt_of_le (evalLSB_lt_two_pow bits) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.mod_eq_of_lt hlt_k] at hmod
      apply heq
      rw [← hmod, Nat.mod_eq_of_lt (evalLSB_lt_two_pow bits)]
  · have hge : k ≤ bits.length := by omega
    by_cases heq : evalLSB bits % 2 ^ k = r
    · rw [ht.2.1 ⟨hge, heq⟩]
      simp [singletonLSBAcc, heq]
    · rw [ht.2.2 (Or.inr ⟨hge, heq⟩)]
      simp [singletonLSBAcc, heq]

/-- **Universal LSB-First Myhill–Nerode Lower Bound (`mod2PowSingleton_lsb_lower`)**:
EVERY finite DFA recognizing `{bits : evalLSB bits % 2^k = r}` has at least `k + 2` states! -/
theorem mod2PowSingleton_lsb_lower {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r < 2 ^ k)
    (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop)
    (hQ : ∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ evalLSB bits % 2 ^ k = r) :
    k + 2 ≤ Fintype.card Q := by
  let u : Fin (k + 2) → List Bool := fun i =>
    if i.val ≤ k then toBitsLSB i.val r else [!r.testBit 0]
  let f : Fin (k + 2) → Q := fun i => mealyState δ q₀ (u i)
  have hinj : Function.Injective f := by
    have hcontra_lt : ∀ i j : Fin (k + 2), f i = f j → i.val < j.val → False := by
      intro i j hij hlt
      by_cases hj : j.val ≤ k
      · let pos := i.val + (k - j.val)
        have hpos_lt : pos < k := by omega
        let z := toBitsLSB (k - j.val) (r / 2 ^ j.val) ++ [!r.testBit pos]
        have hj_acc : evalLSB (u j ++ z) % 2 ^ k = r := by
          simp only [u, hj, ↓reduceIte, z, ← List.append_assoc, ← toBitsLSB_add,
            show j.val + (k - j.val) = k by omega]
          rw [evalLSB_append, toBitsLSB_length, evalLSB_toBitsLSB_of_lt hr,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hi_rej : evalLSB (u i ++ z) % 2 ^ k ≠ r := by
          have hi_le : i.val ≤ k := by omega
          simp only [u, hi_le, ↓reduceIte, z]
          intro hEq
          have htb := congrArg (fun x => x.testBit pos) hEq
          rw [Nat.testBit_mod_two_pow, decide_eq_true hpos_lt, Bool.true_and] at htb
          let L0 := toBitsLSB i.val r ++ toBitsLSB (k - j.val) (r / 2 ^ j.val)
          have hL0_len : L0.length = pos := by simp [L0, toBitsLSB_length, pos]
          have hassoc : toBitsLSB i.val r ++ (toBitsLSB (k - j.val) (r / 2 ^ j.val) ++ [!r.testBit pos]) =
              L0 ++ [!r.testBit pos] := by simp [L0, List.append_assoc]
          rw [hassoc, evalLSB_testBit_eq_of_lt (by simp [hL0_len])] at htb
          have hget : (L0 ++ [!r.testBit pos])[pos]'(by simp [hL0_len]) = !r.testBit pos := by
            rw [List.getElem_append_right (by omega)]
            simp [hL0_len]
          rw [hget] at htb
          cases h : r.testBit pos <;> simp [h] at htb
        have hsame : acc (mealyState δ q₀ (u i ++ z)) ↔ acc (mealyState δ q₀ (u j ++ z)) := by
          have hf_eq : mealyState δ q₀ (u i) = mealyState δ q₀ (u j) := hij
          rw [mealyState_append (w₁ := u i), mealyState_append (w₁ := u j), hf_eq]
        rw [hQ, hQ] at hsame
        exact hi_rej (hsame.mpr hj_acc)
      · have hi_le : i.val ≤ k := by omega
        have hj_eq : ¬ (j.val ≤ k) := hj
        let z := toBitsLSB (k - i.val) (r / 2 ^ i.val)
        have hi_acc : evalLSB (u i ++ z) % 2 ^ k = r := by
          simp only [u, hi_le, ↓reduceIte, z, ← toBitsLSB_add,
            show i.val + (k - i.val) = k by omega]
          rw [evalLSB_toBitsLSB_of_lt hr, Nat.mod_eq_of_lt hr]
        have hj_rej : evalLSB (u j ++ z) % 2 ^ k ≠ r := by
          simp only [u, hj_eq, ↓reduceIte, List.singleton_append]
          intro hEq
          have htb := congrArg (fun x => x.testBit 0) hEq
          have hk0 : 0 < k := by omega
          rw [Nat.testBit_mod_two_pow, decide_eq_true hk0, Bool.true_and,
              evalLSB_testBit_eq_of_lt (by simp)] at htb
          simp only [List.getElem_cons_zero] at htb
          cases h : r.testBit 0 <;> simp [h] at htb
        have hsame : acc (mealyState δ q₀ (u i ++ z)) ↔ acc (mealyState δ q₀ (u j ++ z)) := by
          have hf_eq : mealyState δ q₀ (u i) = mealyState δ q₀ (u j) := hij
          rw [mealyState_append (w₁ := u i), mealyState_append (w₁ := u j), hf_eq]
        rw [hQ, hQ] at hsame
        exact hj_rej (hsame.mp hi_acc)
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
    · exact hcontra_lt i j hij h1
    · exact hcontra_lt j i hij.symm h2
  simpa using Fintype.card_le_of_injective f hinj

/-- **Universal Exact Minimal LSB-First DFA Theorem for ALL Parity Cylinders
(`parityCylinder_lsb_exact_minimal_dfa`)**:
for EVERY `k ≥ 1` and EVERY `w : Fin k → Bool`, the exact minimal LSB-first DFA for `C_w` has
**EXACTLY `k + 2` states**! -/
theorem parityCylinder_lsb_exact_minimal_dfa {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) :
    (∃ (q₀ : Fin (k + 2)) (δ : Fin (k + 2) → Bool → Fin (k + 2)) (acc : Fin (k + 2) → Prop),
      ∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ parityCylinderLangLSB k w bits) ∧
    (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop),
      (∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ parityCylinderLangLSB k w bits) →
      k + 2 ≤ Fintype.card Q) := by
  let r := (cylinderResidue k w).val
  have hr : r < 2 ^ k := (cylinderResidue k w).isLt
  have hlang : ∀ bits : List Bool, parityCylinderLangLSB k w bits ↔ evalLSB bits % 2 ^ k = r :=
    fun bits => compParityVec_eq_iff_mod_cylinderResidue k w (evalLSB bits)
  refine ⟨⟨⟨0, by omega⟩, singletonLSBDelta k r, singletonLSBAcc k r, fun bits => ?_⟩, ?_⟩
  · rw [hlang]; exact mod2PowSingleton_lsb_upper hk hr bits
  · intro Q _ q₀ δ acc hQ
    exact mod2PowSingleton_lsb_lower hk hr Q q₀ δ acc (fun bits => (hQ bits).trans (hlang bits))

/-! ### Part 3B: Universal Exact `(k + 1)`-State MSB-First KMP Minimal DFA -/

/-- Exact KMP suffix-prefix match length `kmpMatch k r y ∈ {0, ..., k}`:
the largest `j ≤ k` such that `y % 2^j = r / 2^(k - j)` (the `j`-bit MSB prefix of `r`). -/
def kmpMatchAux (k r y : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if y % 2 ^ (j + 1) = r / 2 ^ (k - (j + 1)) then j + 1 else kmpMatchAux k r y j

def kmpMatch (k r y : ℕ) : ℕ := kmpMatchAux k r y k

theorem kmpMatchAux_le (k r y m : ℕ) : kmpMatchAux k r y m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold kmpMatchAux
    split_ifs
    · exact le_rfl
    · omega

theorem kmpMatch_le (k r y : ℕ) : kmpMatch k r y ≤ k :=
  kmpMatchAux_le k r y k

theorem kmpMatchAux_spec {k r : ℕ} (hr : r < 2 ^ k) (y m : ℕ) :
    y % 2 ^ (kmpMatchAux k r y m) = r / 2 ^ (k - kmpMatchAux k r y m) := by
  induction m with
  | zero =>
    simp [kmpMatchAux, Nat.mod_one, Nat.div_eq_of_lt hr]
  | succ m ih =>
    unfold kmpMatchAux
    split_ifs with h
    · exact h
    · exact ih

theorem kmpMatchAux_maximal (k r y m : ℕ) {j : ℕ} (hjm : j ≤ m)
    (hj : y % 2 ^ j = r / 2 ^ (k - j)) : j ≤ kmpMatchAux k r y m := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold kmpMatchAux
    split_ifs with h
    · exact hjm
    · have hne : j ≠ m + 1 := by rintro rfl; exact h hj
      exact ih (by omega)

theorem kmpMatch_spec {k r : ℕ} (hr : r < 2 ^ k) (y : ℕ) :
    y % 2 ^ (kmpMatch k r y) = r / 2 ^ (k - kmpMatch k r y) :=
  kmpMatchAux_spec hr y k

theorem kmpMatch_maximal {k r y j : ℕ} (hjk : j ≤ k)
    (hj : y % 2 ^ j = r / 2 ^ (k - j)) : j ≤ kmpMatch k r y :=
  kmpMatchAux_maximal k r y k hjk hj

theorem kmpMatch_eq_k_iff {k r y : ℕ} (hr : r < 2 ^ k) :
    kmpMatch k r y = k ↔ y % 2 ^ k = r := by
  constructor
  · intro h
    have hs := kmpMatch_spec hr y
    rw [h, Nat.sub_self, pow_zero, Nat.div_one] at hs
    exact hs
  · intro h
    apply le_antisymm (kmpMatch_le k r y)
    apply kmpMatch_maximal le_rfl
    simpa using h

/-- Exact KMP step transition on `Fin (k + 1)`:
from state `j ≤ k` on bit `b`, search only up to `min k (j + 1)` on `2 * P_j + b`! -/
def singletonMSBDelta (k r : ℕ) (j : Fin (k + 1)) (b : Bool) : Fin (k + 1) :=
  ⟨kmpMatchAux k r (2 * (r / 2 ^ (k - j.val)) + b.toNat) (min k (j.val + 1)),
    Nat.lt_succ_of_le (le_trans (kmpMatchAux_le _ _ _ _) (min_le_left _ _))⟩

/-- Key KMP step invariance: `kmpMatch k r (2 * y + b)` equals `singletonMSBDelta k r (kmpMatch k r y) b`
for EVERY `k, r < 2^k, y, b` (including leading-zero patterns like `r = 0`)! -/
theorem kmpMatch_step_eq {k r : ℕ} (hr : r < 2 ^ k) (y : ℕ) (b : Bool) :
    kmpMatch k r (2 * y + b.toNat) =
      kmpMatchAux k r (2 * (r / 2 ^ (k - kmpMatch k r y)) + b.toNat)
        (min k (kmpMatch k r y + 1)) := by
  let j₀ := kmpMatch k r y
  let P := r / 2 ^ (k - j₀)
  have hP : y % 2 ^ j₀ = P := kmpMatch_spec hr y
  have hstep_le : kmpMatch k r (2 * y + b.toNat) ≤ min k (j₀ + 1) := by
    refine le_min (kmpMatch_le k r _) ?_
    cases ht : kmpMatch k r (2 * y + b.toNat) with
    | zero => omega
    | succ t' =>
      have ht_le : t' + 1 ≤ k := by rw [← ht]; exact kmpMatch_le k r _
      have hspec : (2 * y + b.toNat) % 2 ^ (t' + 1) = r / 2 ^ (k - (t' + 1)) := by
        have hs := kmpMatch_spec hr (2 * y + b.toNat)
        rwa [ht] at hs
      have hdiv2 : y % 2 ^ t' = r / 2 ^ (k - t') := by
        have h1 : ((2 * y + b.toNat) % 2 ^ (t' + 1)) / 2 = y % 2 ^ t' := by
          have hb : b.toNat < 2 := by cases b <;> decide
          have hmod_eq : (2 * y + b.toNat) % (2 * 2 ^ t') = 2 * (y % 2 ^ t') + b.toNat := by
            have hd := Nat.div_add_mod y (2 ^ t')
            have hl := Nat.mod_lt y (Nat.two_pow_pos t')
            have h3 : 2 * y + b.toNat =
                2 * 2 ^ t' * (y / 2 ^ t') + (2 * (y % 2 ^ t') + b.toNat) := by
              linarith
            rw [h3, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          rw [pow_succ', hmod_eq]
          omega
        have h2 : (r / 2 ^ (k - (t' + 1))) / 2 = r / 2 ^ (k - t') := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show k - (t' + 1) + 1 = k - t' by omega]
        rw [← h1, hspec, h2]
      have hmax : t' ≤ j₀ := kmpMatch_maximal (by omega) hdiv2
      omega
  have htrunc : ∀ (z m₁ m₂ : ℕ), m₂ ≤ m₁ → kmpMatchAux k r z m₁ ≤ m₂ →
      kmpMatchAux k r z m₁ = kmpMatchAux k r z m₂ := by
    intro z m₁
    induction m₁ with
    | zero =>
      intro m₂ hm _
      have hm0 : m₂ = 0 := by omega
      rw [hm0]
    | succ m₁ ih =>
      intro m₂ hm hle
      by_cases heq : m₂ = m₁ + 1
      · rw [heq]
      · have hle' : m₂ ≤ m₁ := by omega
        have hunf : kmpMatchAux k r z (m₁ + 1) =
            if z % 2 ^ (m₁ + 1) = r / 2 ^ (k - (m₁ + 1)) then m₁ + 1 else kmpMatchAux k r z m₁ := rfl
        rw [hunf] at hle ⊢
        split_ifs at hle ⊢ with hmatch
        · omega
        · exact ih m₂ hle' hle
  have hmod_agree : ∀ t ≤ j₀ + 1,
      (2 * y + b.toNat) % 2 ^ t = (2 * P + b.toNat) % 2 ^ t := by
    intro t ht
    cases t with
    | zero => simp [Nat.mod_one]
    | succ t' =>
      have ht' : t' ≤ j₀ := by omega
      have hyP : y % 2 ^ t' = P % 2 ^ t' := by
        rw [← hP, Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 ht')]
      have hb : b.toNat < 2 := by cases b <;> decide
      have htwo : ∀ z : ℕ, (2 * z + b.toNat) % (2 * 2 ^ t') = 2 * (z % 2 ^ t') + b.toNat := by
        intro z
        have hd := Nat.div_add_mod z (2 ^ t')
        have hl := Nat.mod_lt z (Nat.two_pow_pos t')
        have h3 : 2 * z + b.toNat =
            2 * 2 ^ t' * (z / 2 ^ t') + (2 * (z % 2 ^ t') + b.toNat) := by linarith
        rw [h3, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [pow_succ', htwo y, htwo P, hyP]
  have haux_congr : ∀ m ≤ j₀ + 1,
      kmpMatchAux k r (2 * y + b.toNat) m = kmpMatchAux k r (2 * P + b.toNat) m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      unfold kmpMatchAux
      rw [hmod_agree (m + 1) hm, ih (by omega)]
  calc
    kmpMatch k r (2 * y + b.toNat)
        = kmpMatchAux k r (2 * y + b.toNat) k := rfl
    _ = kmpMatchAux k r (2 * y + b.toNat) (min k (j₀ + 1)) :=
      htrunc (2 * y + b.toNat) k (min k (j₀ + 1)) (min_le_left _ _) hstep_le
    _ = kmpMatchAux k r (2 * P + b.toNat) (min k (j₀ + 1)) :=
      haux_congr (min k (j₀ + 1)) (min_le_right _ _)

/-- Exact `(k + 1)`-state MSB-first KMP DFA recognizing `{bits : evalMSB bits % 2^k = r}`. -/
theorem mod2PowSingleton_msb_upper {k : ℕ} (_hk : 1 ≤ k) {r : ℕ} (hr : r < 2 ^ k) :
    let q₀ : Fin (k + 1) := ⟨kmpMatch k r 0, Nat.lt_succ_of_le (kmpMatch_le k r 0)⟩
    ∀ bits : List Bool,
      mealyState (singletonMSBDelta k r) q₀ bits = ⟨k, by omega⟩ ↔
        evalMSB bits % 2 ^ k = r := by
  intro q₀
  have htrack : ∀ bits : List Bool,
      (mealyState (singletonMSBDelta k r) q₀ bits).val = kmpMatch k r (evalMSB bits) := by
    intro bits
    induction bits using List.reverseRecOn with
    | nil => rfl
    | append_singleton ws b ih =>
      rw [mealyState_append, mealyState_cons, mealyState_nil, evalMSB_snoc, kmpMatch_step_eq hr]
      simp only [singletonMSBDelta, ih]
  intro bits
  rw [Fin.ext_iff, htrack bits, kmpMatch_eq_k_iff hr]

/-- **Universal MSB-First Myhill–Nerode Lower Bound (`mod2PowSingleton_msb_lower`)**:
EVERY finite DFA recognizing `{bits : evalMSB bits % 2^k = r}` has at least `k + 1` states! -/
theorem mod2PowSingleton_msb_lower {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r < 2 ^ k)
    (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop)
    (hQ : ∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ evalMSB bits % 2 ^ k = r) :
    k + 1 ≤ Fintype.card Q := by
  let b0 : Bool := r.testBit (k - 1)
  let c : Bool := !b0
  let u : Fin (k + 1) → List Bool := fun j =>
    List.replicate k c ++ toBitsMSB j.val (r / 2 ^ (k - j.val))
  have hPj_lt : ∀ j : Fin (k + 1), r / 2 ^ (k - j.val) < 2 ^ j.val := by
    intro j
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k - j.val)), ← pow_add,
        show j.val + (k - j.val) = k by have := j.isLt; omega]
    exact hr
  have hu_mod : ∀ j : Fin (k + 1), evalMSB (u j) % 2 ^ j.val = r / 2 ^ (k - j.val) := by
    intro j
    dsimp only [u]
    rw [evalMSB_append, toBitsMSB_length, evalMSB_toBitsMSB_of_lt (hPj_lt j),
        Nat.mul_add_mod, Nat.mod_eq_of_lt (hPj_lt j)]
  have hu_no_longer : ∀ (j : Fin (k + 1)) (t : ℕ), j.val < t → t ≤ k →
      evalMSB (u j) % 2 ^ t ≠ r / 2 ^ (k - t) := by
    intro j t hjt htk heq
    have htb := congrArg (fun x => x.testBit (t - 1)) heq
    have hlt_t : t - 1 < t := by omega
    rw [Nat.testBit_mod_two_pow, decide_eq_true hlt_t, Bool.true_and] at htb
    have hrhs : (r / 2 ^ (k - t)).testBit (t - 1) = b0 := by
      rw [Nat.testBit_div_two_pow, show (t - 1) + (k - t) = k - 1 by omega]
    have hlhs : (evalMSB (u j)).testBit (t - 1) = c := by
      have hdiv : evalMSB (u j) / 2 ^ (t - 1) =
          evalMSB (List.replicate k c) / 2 ^ (t - 1 - j.val) := by
        dsimp only [u]
        rw [evalMSB_append, toBitsMSB_length, evalMSB_toBitsMSB_of_lt (hPj_lt j)]
        have hpow_split : 2 ^ (t - 1) = 2 ^ j.val * 2 ^ (t - 1 - j.val) := by
          rw [← pow_add, show j.val + (t - 1 - j.val) = t - 1 by omega]
        rw [hpow_split, ← Nat.div_div_eq_div_mul,
            Nat.mul_add_div (Nat.two_pow_pos j.val),
            Nat.div_eq_of_lt (hPj_lt j), add_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, evalMSB_replicate_bool]
      have hlt_k : t - 1 - j.val < k := by omega
      cases hc : c with
      | false =>
        simp
      | true =>
        simp only [↓reduceIte]
        have hsub : (2 ^ k - 1) / 2 ^ (t - 1 - j.val) = 2 ^ (k - (t - 1 - j.val)) - 1 := by
          have hpow_eq : 2 ^ k = 2 ^ (t - 1 - j.val) * 2 ^ (k - (t - 1 - j.val)) := by
            rw [← pow_add, show t - 1 - j.val + (k - (t - 1 - j.val)) = k by omega]
          have hpos1 : 1 ≤ 2 ^ (k - (t - 1 - j.val)) := Nat.one_le_two_pow
          have hpos2 : 1 ≤ 2 ^ (t - 1 - j.val) := Nat.one_le_two_pow
          have hrew : 2 ^ k - 1 =
              2 ^ (t - 1 - j.val) * (2 ^ (k - (t - 1 - j.val)) - 1) + (2 ^ (t - 1 - j.val) - 1) := by
            have : 2 ^ (t - 1 - j.val) * (2 ^ (k - (t - 1 - j.val)) - 1) + 2 ^ (t - 1 - j.val) =
                2 ^ (t - 1 - j.val) * 2 ^ (k - (t - 1 - j.val)) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              have hle : 2 ^ (t - 1 - j.val) ≤ 2 ^ (t - 1 - j.val) * 2 ^ (k - (t - 1 - j.val)) :=
                Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
              omega
            omega
          rw [hrew, Nat.mul_add_div (Nat.two_pow_pos _),
              Nat.div_eq_of_lt (by omega), add_zero]
        rw [hsub]
        have hge2 : 2 ≤ 2 ^ (k - (t - 1 - j.val)) := by
          have : 1 ≤ k - (t - 1 - j.val) := by omega
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k - (t - 1 - j.val)) := Nat.pow_le_pow_right (by decide) this
        have heven : 2 ∣ 2 ^ (k - (t - 1 - j.val)) := dvd_pow_self 2 (by omega)
        rcases heven with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by omega
        have : (2 ^ (k - (t - 1 - j.val)) - 1) % 2 = 1 := by omega
        simp [this]
    rw [hlhs, hrhs] at htb
    cases hb : b0 <;> simp [c, hb] at htb
  let f : Fin (k + 1) → Q := fun j => mealyState δ q₀ (u j)
  have hinj : Function.Injective f := by
    have hcontra_lt : ∀ i j : Fin (k + 1), f i = f j → i.val < j.val → False := by
      intro i j hij hlt
      let z := toBitsMSB (k - j.val) r
      have hj_acc : evalMSB (u j ++ z) % 2 ^ k = r := by
        rw [evalMSB_append, toBitsMSB_length, evalMSB_toBitsMSB]
        have hdiv_mod := Nat.div_add_mod (evalMSB (u j)) (2 ^ j.val)
        have hpow_k : 2 ^ k = 2 ^ (k - j.val) * 2 ^ j.val := by
          rw [← pow_add, show k - j.val + j.val = k by have := j.isLt; omega]
        have hrew : 2 ^ (k - j.val) * evalMSB (u j) + r % 2 ^ (k - j.val) =
            2 ^ k * (evalMSB (u j) / 2 ^ j.val) +
              (2 ^ (k - j.val) * (evalMSB (u j) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by
          calc
            2 ^ (k - j.val) * evalMSB (u j) + r % 2 ^ (k - j.val)
                = 2 ^ (k - j.val) * (2 ^ j.val * (evalMSB (u j) / 2 ^ j.val) +
                    evalMSB (u j) % 2 ^ j.val) + r % 2 ^ (k - j.val) := by rw [hdiv_mod]
            _ = 2 ^ (k - j.val) * 2 ^ j.val * (evalMSB (u j) / 2 ^ j.val) +
                  (2 ^ (k - j.val) * (evalMSB (u j) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by ring
            _ = 2 ^ k * (evalMSB (u j) / 2 ^ j.val) +
                  (2 ^ (k - j.val) * (evalMSB (u j) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by
              rw [hpow_k]
        rw [hrew, Nat.mul_add_mod, hu_mod j, Nat.div_add_mod, Nat.mod_eq_of_lt hr]
      have hi_rej : evalMSB (u i ++ z) % 2 ^ k ≠ r := by
        intro hEq
        have hpow_k : 2 ^ k = 2 ^ (k - j.val) * 2 ^ j.val := by
          rw [← pow_add, show k - j.val + j.val = k by have := j.isLt; omega]
        rw [evalMSB_append, toBitsMSB_length, evalMSB_toBitsMSB] at hEq
        have hdiv_step := congrArg (· / 2 ^ (k - j.val)) hEq
        have hmod_div :
            ((2 ^ (k - j.val) * evalMSB (u i) + r % 2 ^ (k - j.val)) % 2 ^ k) / 2 ^ (k - j.val) =
              evalMSB (u i) % 2 ^ j.val := by
          have hq_mod := Nat.div_add_mod (evalMSB (u i)) (2 ^ j.val)
          have hlt_rem : 2 ^ (k - j.val) * (evalMSB (u i) % 2 ^ j.val) + r % 2 ^ (k - j.val) <
              2 ^ k := by
            have h1 : evalMSB (u i) % 2 ^ j.val + 1 ≤ 2 ^ j.val := Nat.mod_lt _ (Nat.two_pow_pos _)
            have h2 : r % 2 ^ (k - j.val) < 2 ^ (k - j.val) := Nat.mod_lt _ (Nat.two_pow_pos _)
            rw [hpow_k]
            have : 2 ^ (k - j.val) * (evalMSB (u i) % 2 ^ j.val + 1) ≤
                2 ^ (k - j.val) * 2 ^ j.val := Nat.mul_le_mul_left _ h1
            linarith
          have hrew : 2 ^ (k - j.val) * evalMSB (u i) + r % 2 ^ (k - j.val) =
              2 ^ k * (evalMSB (u i) / 2 ^ j.val) +
                (2 ^ (k - j.val) * (evalMSB (u i) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by
            calc
              2 ^ (k - j.val) * evalMSB (u i) + r % 2 ^ (k - j.val)
                  = 2 ^ (k - j.val) * (2 ^ j.val * (evalMSB (u i) / 2 ^ j.val) +
                      evalMSB (u i) % 2 ^ j.val) + r % 2 ^ (k - j.val) := by rw [hq_mod]
              _ = 2 ^ (k - j.val) * 2 ^ j.val * (evalMSB (u i) / 2 ^ j.val) +
                    (2 ^ (k - j.val) * (evalMSB (u i) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by ring
              _ = 2 ^ k * (evalMSB (u i) / 2 ^ j.val) +
                    (2 ^ (k - j.val) * (evalMSB (u i) % 2 ^ j.val) + r % 2 ^ (k - j.val)) := by
                rw [hpow_k]
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem,
              Nat.mul_add_div (Nat.two_pow_pos _),
              Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), add_zero]
        rw [hmod_div] at hdiv_step
        exact hu_no_longer i j.val hlt (Nat.lt_succ_iff.mp j.isLt) hdiv_step
      have hsame : acc (mealyState δ q₀ (u i ++ z)) ↔ acc (mealyState δ q₀ (u j ++ z)) := by
        have hf_eq : mealyState δ q₀ (u i) = mealyState δ q₀ (u j) := hij
        rw [mealyState_append (w₁ := u i), mealyState_append (w₁ := u j), hf_eq]
      rw [hQ, hQ] at hsame
      exact hi_rej (hsame.mpr hj_acc)
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
    · exact hcontra_lt i j hij h1
    · exact hcontra_lt j i hij.symm h2
  simpa using Fintype.card_le_of_injective f hinj

/-- **Universal Exact Minimal MSB-First DFA Theorem for ALL Parity Cylinders
(`parityCylinder_msb_exact_minimal_dfa`)**:
for EVERY `k ≥ 1` and EVERY `w : Fin k → Bool`, the exact minimal MSB-first DFA for `C_w` has
**EXACTLY `k + 1` states** (KMP suffix-prefix automaton of `r_w mod 2^k`, NOT `2^k`!)! -/
theorem parityCylinder_msb_exact_minimal_dfa {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) :
    (∃ (q₀ : Fin (k + 1)) (δ : Fin (k + 1) → Bool → Fin (k + 1)) (acc : Fin (k + 1) → Prop),
      ∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ parityCylinderLangMSB k w bits) ∧
    (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop),
      (∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ parityCylinderLangMSB k w bits) →
      k + 1 ≤ Fintype.card Q) := by
  let r := (cylinderResidue k w).val
  have hr : r < 2 ^ k := (cylinderResidue k w).isLt
  have hlang : ∀ bits : List Bool, parityCylinderLangMSB k w bits ↔ evalMSB bits % 2 ^ k = r :=
    fun bits => compParityVec_eq_iff_mod_cylinderResidue k w (evalMSB bits)
  refine ⟨⟨⟨kmpMatch k r 0, Nat.lt_succ_of_le (kmpMatch_le k r 0)⟩,
      singletonMSBDelta k r, fun q => q = ⟨k, by omega⟩, fun bits => ?_⟩, ?_⟩
  · rw [hlang]; exact mod2PowSingleton_msb_upper hk hr bits
  · intro Q _ q₀ δ acc hQ
    exact mod2PowSingleton_msb_lower hk hr Q q₀ δ acc (fun bits => (hQ bits).trans (hlang bits))

end ParityCylinderMinimalDFA

/-!
## Part 4 — Coefficient Stopping-Time DFA `L_k^{coeff}` Complexity & Empty-Class Rigidity
-/

section CoeffStoppingTimeDFA

/-- Canonical predicate for exact minimal-DFA state count `M` of a binary language `L`:
there exists an `M`-state DFA on `Fin M` recognizing `L`, and EVERY finite DFA `(Q, q₀, δ, acc)`
recognizing `L` has at least `M` states (`M ≤ Fintype.card Q`). -/
def HasExactMinDFA (L : List Bool → Prop) (M : ℕ) : Prop :=
  (∃ (q₀ : Fin M) (δ : Fin M → Bool → Fin M) (acc : Fin M → Prop),
    ∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ L bits) ∧
  (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (acc : Q → Prop),
    (∀ bits : List Bool, acc (mealyState δ q₀ bits) ↔ L bits) →
    M ≤ Fintype.card Q)

/-- LSB-first binary language of the coefficient stopping-time class `L_k^{coeff}`:
`bits ∈ L_k^{coeff} ↔ HasFiniteCoeffStoppingTime (evalLSB bits) ∧ coeffStoppingTime (evalLSB bits) = k`. -/
def coeffStopLangLSB (k : ℕ) (bits : List Bool) : Prop :=
  HasFiniteCoeffStoppingTime (evalLSB bits) ∧ coeffStoppingTime (evalLSB bits) = k

/-- MSB-first binary language of the coefficient stopping-time class `L_k^{coeff}`:
`bits ∈ L_k^{coeff} ↔ HasFiniteCoeffStoppingTime (evalMSB bits) ∧ coeffStoppingTime (evalMSB bits) = k`. -/
def coeffStopLangMSB (k : ℕ) (bits : List Bool) : Prop :=
  HasFiniteCoeffStoppingTime (evalMSB bits) ∧ coeffStoppingTime (evalMSB bits) = k

/-- **Exact `mod 2^k` Periodicity of `L_k^{coeff}` (`coeffStop_mod_two_pow`)**:
for every `1 ≤ k` and `n : ℕ`, membership in `L_k^{coeff}` depends ONLY on `n % 2^k`! -/
theorem coeffStop_mod_two_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k) ↔
      (HasFiniteCoeffStoppingTime (n % 2 ^ k) ∧ coeffStoppingTime (n % 2 ^ k) = k) := by
  rw [coeffStoppingTime_eq_iff hk, coeffStoppingTime_eq_iff hk, compOddCount_mod k n]
  have hlt : ∀ j, 1 ≤ j → j < k → compOddCount j (n % 2 ^ k) = compOddCount j n := by
    intro j _ hjk
    rw [← compOddCount_mod j (n % 2 ^ k), Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (le_of_lt hjk)),
        compOddCount_mod j n]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj1 hjk => by rw [hlt j hj1 hjk]; exact h2 j hj1 hjk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj1 hjk => by rw [← hlt j hj1 hjk]; exact h2 j hj1 hjk⟩

/-- Fast zero-exponentiation computable checker for `HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k`. -/
def coeffStopFastLoop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, x, pow3, pow2 =>
    let pow3' := if x % 2 = 0 then pow3 else 3 * pow3
    let pow2' := 2 * pow2
    if pow3' < pow2' then decide (rem = 0)
    else coeffStopFastLoop rem (compStep x) pow3' pow2'

private theorem coeffStopFastLoop_iff (rem : ℕ) :
    ∀ (j x o : ℕ),
      coeffStopFastLoop rem x (3 ^ o) (2 ^ j) = true ↔
        (1 ≤ rem ∧ 3 ^ (o + compOddCount rem x) < 2 ^ (j + rem) ∧
          ∀ t, 1 ≤ t → t < rem → 2 ^ (j + t) ≤ 3 ^ (o + compOddCount t x)) := by
  induction rem with
  | zero =>
    intro j x o
    simp [coeffStopFastLoop]
  | succ rem ih =>
    intro j x o
    dsimp only [coeffStopFastLoop]
    have hstep3 : (if x % 2 = 0 then 3 ^ o else 3 * 3 ^ o) =
        3 ^ (o + (if x % 2 = 0 then 0 else 1)) := by
      split_ifs <;> simp [pow_succ']
    have hstep2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
    rw [hstep3, hstep2]
    by_cases hlt : 3 ^ (o + if x % 2 = 0 then 0 else 1) < 2 ^ (j + 1)
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro hdec
        have hrem0 : rem = 0 := of_decide_eq_true hdec
        subst hrem0
        refine ⟨le_rfl, ?_, fun t ht1 htlt => by omega⟩
        simpa [compOddCount] using hlt
      · rintro ⟨_, hfinal, hmin⟩
        have hrem0 : rem = 0 := by
          by_contra hne
          have h1 : 1 < rem + 1 := by omega
          have hge := hmin 1 le_rfl h1
          simp only [compOddCount, add_zero] at hge
          omega
        simp [hrem0]
    · simp only [hlt, ↓reduceIte]
      rw [ih (j + 1) (compStep x) (o + if x % 2 = 0 then 0 else 1)]
      have hge1 : 2 ^ (j + 1) ≤ 3 ^ (o + if x % 2 = 0 then 0 else 1) := by omega
      constructor
      · rintro ⟨hrem1, hfin, hmin⟩
        refine ⟨by omega, ?_, ?_⟩
        · have hco : o + compOddCount (rem + 1) x =
              o + (if x % 2 = 0 then 0 else 1) + compOddCount rem (compStep x) := by
            simp [compOddCount]; omega
          rw [hco, show j + (rem + 1) = j + 1 + rem by omega]
          exact hfin
        · intro t ht1 htlt
          cases t with
          | zero => omega
          | succ t' =>
            cases t' with
            | zero => simpa [compOddCount] using hge1
            | succ t'' =>
              have hco : o + compOddCount (t'' + 2) x =
                  o + (if x % 2 = 0 then 0 else 1) + compOddCount (t'' + 1) (compStep x) := by
                simp [compOddCount]; omega
              rw [hco, show j + (t'' + 2) = j + 1 + (t'' + 1) by omega]
              exact hmin (t'' + 1) (by omega) (by omega)
      · rintro ⟨_, hfin, hmin⟩
        have hrem1 : 1 ≤ rem := by
          by_contra hlt1
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [compOddCount, add_zero, zero_add] at hfin
          omega
        refine ⟨hrem1, ?_, ?_⟩
        · have hco : o + (if x % 2 = 0 then 0 else 1) + compOddCount rem (compStep x) =
              o + compOddCount (rem + 1) x := by
            simp [compOddCount]; omega
          rw [hco, show j + 1 + rem = j + (rem + 1) by omega]
          exact hfin
        · intro t ht1 htlt
          have hco : o + (if x % 2 = 0 then 0 else 1) + compOddCount t (compStep x) =
              o + compOddCount (t + 1) x := by
            simp [compOddCount]; omega
          rw [hco, show j + 1 + t = j + (t + 1) by omega]
          exact hmin (t + 1) (by omega) (by omega)

/-- Exact equivalence between `coeffStopFastLoop k n 1 1` and `HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k`. -/
theorem coeffStopFastLoop_eq_true_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coeffStopFastLoop k n 1 1 = true ↔
      HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k := by
  have h := coeffStopFastLoop_iff k 0 n 0
  simp only [pow_zero, zero_add] at h
  rw [h, coeffStoppingTime_eq_iff hk]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hk, h1, h2⟩⟩

/-! ### Part 4A: Universal Empty-Class Obstruction & 1-State Rigidity -/

/-- **Universal Dyadic-Interval Empty-Class Obstruction (`coeffStop_empty_of_no_pow_three_in_dyadic`)**:
if no power of `3` lies in the dyadic interval `[2^{k - 1}, 2^k)`, then `L_k^{coeff}` is
provably **EMPTY** (zero integers `n ∈ ℕ` have `coeffStoppingTime n = k`)! -/
theorem coeffStop_empty_of_no_pow_three_in_dyadic {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ o : ℕ, ¬ (2 ^ (k - 1) ≤ 3 ^ o ∧ 3 ^ o < 2 ^ k)) (n : ℕ) :
    ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k) := by
  intro h
  rw [coeffStoppingTime_eq_iff hk] at h
  rcases h with ⟨hlt, hmin⟩
  have hodd_step : compOddCount k n =
      compOddCount (k - 1) n + (if compIter (k - 1) n % 2 = 0 then 0 else 1) := by
    have hgen : ∀ (m x : ℕ),
        compOddCount (m + 1) x =
          compOddCount m x + (if compIter m x % 2 = 0 then 0 else 1) := by
      intro m
      induction m with
      | zero =>
        intro x
        change (if x % 2 = 0 then 0 else 1) + 0 = 0 + (if x % 2 = 0 then 0 else 1)
        omega
      | succ m ih =>
        intro x
        have h1 : compOddCount (m + 2) x =
            (if x % 2 = 0 then 0 else 1) + compOddCount (m + 1) (compStep x) := rfl
        have h2 : compOddCount (m + 1) x =
            (if x % 2 = 0 then 0 else 1) + compOddCount m (compStep x) := rfl
        have h3 : compIter (m + 1) x = compIter m (compStep x) := by
          simp [compIter, Function.iterate_succ_apply]
        rw [h1, h2, h3, ih (compStep x)]
        omega
    have hk_eq : k - 1 + 1 = k := by omega
    simpa [hk_eq] using hgen (k - 1) n
  have hprev : 2 ^ (k - 1) ≤ 3 ^ compOddCount (k - 1) n := by
    by_cases hk1 : k = 1
    · subst hk1; simp [compOddCount]
    · exact hmin (k - 1) (by omega) (by omega)
  by_cases hev : compIter (k - 1) n % 2 = 0
  · simp only [hev, ↓reduceIte, add_zero] at hodd_step
    rw [hodd_step] at hlt
    exact hno (compOddCount (k - 1) n) ⟨hprev, hlt⟩
  · simp only [hev, ↓reduceIte] at hodd_step
    rw [hodd_step, pow_succ] at hlt
    have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega

/-- Any empty binary language has exact minimal DFA state count `= 1`. -/
theorem empty_lang_exact_minimal_dfa (L : List Bool → Prop) (hempty : ∀ bits, ¬ L bits) :
    HasExactMinDFA L 1 := by
  refine ⟨⟨⟨0, by decide⟩, fun _ _ => ⟨0, by decide⟩, fun _ => False, fun bits => ?_⟩, ?_⟩
  · simp [hempty bits]
  · intro Q _ q₀ _ _ _
    exact Fintype.card_pos_iff.mpr ⟨q₀⟩

/-- **Empty-Class Rigidity for `k ∈ {3, 6, 9, 11}` (`coeffStop_empty_k_3_6_9_11`)**:
for every `k ∈ {3, 6, 9, 11}`, `L_k^{coeff} = ∅` and both its LSB-first and MSB-first minimal DFAs
have **EXACTLY `1` state**! -/
theorem coeffStop_empty_k_3_6_9_11 :
    (∀ n, ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 3)) ∧
    HasExactMinDFA (coeffStopLangLSB 3) 1 ∧ HasExactMinDFA (coeffStopLangMSB 3) 1 ∧
    (∀ n, ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 6)) ∧
    HasExactMinDFA (coeffStopLangLSB 6) 1 ∧ HasExactMinDFA (coeffStopLangMSB 6) 1 ∧
    (∀ n, ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 9)) ∧
    HasExactMinDFA (coeffStopLangLSB 9) 1 ∧ HasExactMinDFA (coeffStopLangMSB 9) 1 ∧
    (∀ n, ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 11)) ∧
    HasExactMinDFA (coeffStopLangLSB 11) 1 ∧ HasExactMinDFA (coeffStopLangMSB 11) 1 := by
  have hno3 : ∀ o : ℕ, ¬ (2 ^ 2 ≤ 3 ^ o ∧ 3 ^ o < 2 ^ 3) := by
    intro o ⟨h1, h2⟩
    have ho : o < 2 := by
      by_contra hge; push Not at hge
      have : 3 ^ 2 ≤ 3 ^ o := Nat.pow_le_pow_right (by decide) hge
      omega
    interval_cases o <;> omega
  have hno6 : ∀ o : ℕ, ¬ (2 ^ 5 ≤ 3 ^ o ∧ 3 ^ o < 2 ^ 6) := by
    intro o ⟨h1, h2⟩
    have ho : o < 4 := by
      by_contra hge; push Not at hge
      have : 3 ^ 4 ≤ 3 ^ o := Nat.pow_le_pow_right (by decide) hge
      omega
    interval_cases o <;> omega
  have hno9 : ∀ o : ℕ, ¬ (2 ^ 8 ≤ 3 ^ o ∧ 3 ^ o < 2 ^ 9) := by
    intro o ⟨h1, h2⟩
    have ho : o < 6 := by
      by_contra hge; push Not at hge
      have : 3 ^ 6 ≤ 3 ^ o := Nat.pow_le_pow_right (by decide) hge
      omega
    interval_cases o <;> omega
  have hno11 : ∀ o : ℕ, ¬ (2 ^ 10 ≤ 3 ^ o ∧ 3 ^ o < 2 ^ 11) := by
    intro o ⟨h1, h2⟩
    have ho : o < 7 := by
      by_contra hge; push Not at hge
      have : 3 ^ 7 ≤ 3 ^ o := Nat.pow_le_pow_right (by decide) hge
      omega
    interval_cases o <;> omega
  have he3 := coeffStop_empty_of_no_pow_three_in_dyadic (k := 3) (by decide) hno3
  have he6 := coeffStop_empty_of_no_pow_three_in_dyadic (k := 6) (by decide) hno6
  have he9 := coeffStop_empty_of_no_pow_three_in_dyadic (k := 9) (by decide) hno9
  have he11 := coeffStop_empty_of_no_pow_three_in_dyadic (k := 11) (by decide) hno11
  exact ⟨he3, empty_lang_exact_minimal_dfa _ (fun b => he3 (evalLSB b)),
    empty_lang_exact_minimal_dfa _ (fun b => he3 (evalMSB b)),
    he6, empty_lang_exact_minimal_dfa _ (fun b => he6 (evalLSB b)),
    empty_lang_exact_minimal_dfa _ (fun b => he6 (evalMSB b)),
    he9, empty_lang_exact_minimal_dfa _ (fun b => he9 (evalLSB b)),
    empty_lang_exact_minimal_dfa _ (fun b => he9 (evalMSB b)),
    he11, empty_lang_exact_minimal_dfa _ (fun b => he11 (evalLSB b)),
    empty_lang_exact_minimal_dfa _ (fun b => he11 (evalMSB b))⟩

/-! ### Part 4B: Singleton Stopping-Time Classes (`k ∈ {1, 2, 4}`) via Part 3 -/

private theorem coeffStop_singleton_exact_dfa {k r : ℕ} (hk : 1 ≤ k) (hr : r < 2 ^ k)
    (hres : ∀ x < 2 ^ k, coeffStopFastLoop k x 1 1 = decide (x = r)) :
    HasExactMinDFA (coeffStopLangLSB k) (k + 2) ∧
    HasExactMinDFA (coeffStopLangMSB k) (k + 1) := by
  have hiff : ∀ n : ℕ,
      (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k) ↔ n % 2 ^ k = r := by
    intro n
    rw [coeffStop_mod_two_pow hk n, ← coeffStopFastLoop_eq_true_iff hk (n % 2 ^ k),
        hres (n % 2 ^ k) (Nat.mod_lt n (Nat.two_pow_pos k)), decide_eq_true_eq]
  refine ⟨⟨⟨⟨0, by omega⟩, singletonLSBDelta k r, singletonLSBAcc k r, fun bits => ?_⟩, ?_⟩,
          ⟨⟨⟨kmpMatch k r 0, Nat.lt_succ_of_le (kmpMatch_le k r 0)⟩,
            singletonMSBDelta k r, fun q => q = ⟨k, by omega⟩, fun bits => ?_⟩, ?_⟩⟩
  · rw [coeffStopLangLSB, hiff]; exact mod2PowSingleton_lsb_upper hk hr bits
  · intro Q _ q₀ δ acc hQ
    exact mod2PowSingleton_lsb_lower hk hr Q q₀ δ acc
      (fun bits => (hQ bits).trans (hiff (evalLSB bits)))
  · rw [coeffStopLangMSB, hiff]; exact mod2PowSingleton_msb_upper hk hr bits
  · intro Q _ q₀ δ acc hQ
    exact mod2PowSingleton_msb_lower hk hr Q q₀ δ acc
      (fun bits => (hQ bits).trans (hiff (evalMSB bits)))

/-- **Exact Minimal LSB & MSB DFAs for Singleton Classes `k ∈ {1, 2, 4}`**:
- `k = 1` (`{0 mod 2}`): LSB = `3`, MSB = `2`;
- `k = 2` (`{1 mod 4}`): LSB = `4`, MSB = `3`;
- `k = 4` (`{3 mod 16}`): LSB = `6`, MSB = `5`. -/
theorem coeffStop_singleton_k_1_2_4 :
    HasExactMinDFA (coeffStopLangLSB 1) 3 ∧ HasExactMinDFA (coeffStopLangMSB 1) 2 ∧
    HasExactMinDFA (coeffStopLangLSB 2) 4 ∧ HasExactMinDFA (coeffStopLangMSB 2) 3 ∧
    HasExactMinDFA (coeffStopLangLSB 4) 6 ∧ HasExactMinDFA (coeffStopLangMSB 4) 5 := by
  have h1 : allPow2 1 0 (fun r => decide (coeffStopFastLoop 1 r 1 1 = decide (r = 0))) = true := by
    decide
  have h2 : allPow2 2 0 (fun r => decide (coeffStopFastLoop 2 r 1 1 = decide (r = 1))) = true := by
    decide
  have h4 : allPow2 4 0 (fun r => decide (coeffStopFastLoop 4 r 1 1 = decide (r = 3))) = true := by
    decide
  have c1 := coeffStop_singleton_exact_dfa (k := 1) (r := 0) (by decide) (by decide)
    (fun x hx => of_decide_eq_true (by simpa using (allPow2_eq_true_iff 1 0 _).mp h1 x hx))
  have c2 := coeffStop_singleton_exact_dfa (k := 2) (r := 1) (by decide) (by decide)
    (fun x hx => of_decide_eq_true (by simpa using (allPow2_eq_true_iff 2 0 _).mp h2 x hx))
  have c4 := coeffStop_singleton_exact_dfa (k := 4) (r := 3) (by decide) (by decide)
    (fun x hx => of_decide_eq_true (by simpa using (allPow2_eq_true_iff 4 0 _).mp h4 x hx))
  exact ⟨c1.1, c1.2, c2.1, c2.2, c4.1, c4.2⟩

/-! ### Part 4C: Proof-Free Canonical Reference DFAs & `DFASepTree` Certification for `k ∈ {5, 7, 8, 10}` -/

/-- Proof-free raw `ℕ` MSB-first transition modulo `2^k`: `r ↦ (2 r + b) % 2^k`. -/
def msbRefStep (k r : ℕ) (b : Bool) : ℕ :=
  (2 * r + b.toNat) % 2 ^ k

theorem msbRefStep_lt (k r : ℕ) (b : Bool) : msbRefStep k r b < 2 ^ k :=
  Nat.mod_lt _ (Nat.two_pow_pos k)

theorem mealyState_msbRefStep (k : ℕ) (bits : List Bool) :
    mealyState (msbRefStep k) 0 bits = evalMSB bits % 2 ^ k := by
  induction bits using List.reverseRecOn with
  | nil => simp [mealyState, evalMSB]
  | append_singleton ws b ih =>
    rw [mealyState_append, mealyState_cons, mealyState_nil, ih, evalMSB_snoc, msbRefStep]
    have hd := Nat.div_add_mod (evalMSB ws) (2 ^ k)
    have hrew : 2 * evalMSB ws + b.toNat =
        2 ^ k * (2 * (evalMSB ws / 2 ^ k)) + (2 * (evalMSB ws % 2 ^ k) + b.toNat) := by
      have hsub : 2 * evalMSB ws = 2 * (2 ^ k * (evalMSB ws / 2 ^ k) + evalMSB ws % 2 ^ k) :=
        congrArg (2 * ·) hd.symm
      linarith
    conv_rhs => rw [hrew, Nat.mul_add_mod]

/-- Proof-free raw `ℕ × ℕ` LSB-first canonical DFA transition modulo `2^k`:
- `(s, r)` with `s < k, r < 2^s`: prefix state;
- `(k, 1)`: accepting sink;
- `(k, 0)`: rejecting sink. -/
def lsbRefStep (k : ℕ) (accB : ℕ → Bool) (st : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if st.1 < k then
    let nr := st.2 + b.toNat * 2 ^ st.1
    if st.1 + 1 < k then (st.1 + 1, nr)
    else (k, if accB nr then 1 else 0)
  else st

/-- Acceptance predicate of the proof-free LSB-first canonical DFA modulo `2^k`. -/
def lsbRefAcc (k : ℕ) (accB : ℕ → Bool) (st : ℕ × ℕ) : Bool :=
  if st.1 < k then accB st.2 else decide (st.2 = 1)

/-- Valid reachable state invariant for `lsbRefStep`. -/
def IsValidLSBState (k : ℕ) (st : ℕ × ℕ) : Prop :=
  (st.1 < k ∧ st.2 < 2 ^ st.1) ∨ (st.1 = k ∧ st.2 < 2)

theorem lsbRefStep_valid {k : ℕ} (accB : ℕ → Bool) {st : ℕ × ℕ}
    (hst : IsValidLSBState k st) (b : Bool) :
    IsValidLSBState k (lsbRefStep k accB st b) := by
  unfold lsbRefStep
  rcases hst with ⟨hs, hr⟩ | ⟨hs, hr⟩
  · simp only [hs, ↓reduceIte]
    by_cases hs1 : st.1 + 1 < k
    · simp only [hs1, ↓reduceIte]
      left
      refine ⟨hs1, ?_⟩
      dsimp only
      rw [pow_succ']
      cases b <;> simp <;> omega
    · simp only [hs1, ↓reduceIte]
      right
      refine ⟨rfl, ?_⟩
      dsimp only
      cases accB (st.2 + b.toNat * 2 ^ st.1) <;> decide
  · simp only [hs, lt_irrefl, ↓reduceIte]
    right; exact ⟨hs, hr⟩

theorem mealyState_lsbRefStep {k : ℕ} (hk : 1 ≤ k) (accB : ℕ → Bool) (bits : List Bool) :
    (bits.length < k → mealyState (lsbRefStep k accB) (0, 0) bits = (bits.length, evalLSB bits)) ∧
    (k ≤ bits.length →
      mealyState (lsbRefStep k accB) (0, 0) bits = (k, if accB (evalLSB bits % 2 ^ k) then 1 else 0)) := by
  induction bits using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => rfl, fun h => by simp at h; omega⟩
  | append_singleton ws b ih =>
    have heval : evalLSB (ws ++ [b]) = evalLSB ws + 2 ^ ws.length * b.toNat := by
      rw [evalLSB_append]; simp [evalLSB]
    rw [mealyState_append, mealyState_cons, mealyState_nil]
    refine ⟨?_, ?_⟩
    · intro hlen
      simp only [List.length_append, List.length_singleton] at hlen ⊢
      have hws : ws.length < k := by omega
      rw [ih.1 hws]
      simp only [lsbRefStep, hws, hlen, ↓reduceIte]
      congr 1; rw [heval]; ring
    · intro hlen
      simp only [List.length_append, List.length_singleton] at hlen
      by_cases hws_ge : k ≤ ws.length
      · rw [ih.2 hws_ge]
        simp only [lsbRefStep, lt_irrefl, ↓reduceIte]
        have hmod : evalLSB (ws ++ [b]) % 2 ^ k = evalLSB ws % 2 ^ k := by
          rw [heval]
          rcases Nat.pow_dvd_pow 2 hws_ge with ⟨q, hq⟩
          rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
        rw [hmod]
      · have hws_eq : ws.length + 1 = k := by omega
        have hws_lt : ws.length < k := by omega
        rw [ih.1 hws_lt]
        simp only [lsbRefStep, hws_lt, hws_eq, lt_irrefl, ↓reduceIte]
        have hlt_k : evalLSB (ws ++ [b]) < 2 ^ k := by
          simpa [List.length_append, hws_eq] using evalLSB_lt_two_pow (ws ++ [b])
        rw [Nat.mod_eq_of_lt hlt_k, heval, mul_comm (b.toNat) (2 ^ ws.length)]

theorem lsbRefAcc_mealyState {k : ℕ} (hk : 1 ≤ k) (accB : ℕ → Bool) (bits : List Bool) :
    lsbRefAcc k accB (mealyState (lsbRefStep k accB) (0, 0) bits) =
      accB (evalLSB bits % 2 ^ k) := by
  have ht := mealyState_lsbRefStep hk accB bits
  by_cases hlen : bits.length < k
  · rw [ht.1 hlen]
    simp only [lsbRefAcc, hlen, ↓reduceIte]
    have hlt_k : evalLSB bits < 2 ^ k :=
      lt_of_lt_of_le (evalLSB_lt_two_pow bits) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt_k]
  · rw [ht.2 (by omega)]
    simp only [lsbRefAcc, lt_irrefl, ↓reduceIte]
    cases accB (evalLSB bits % 2 ^ k) <;> rfl

/-- Generic computable verifier for ONE state of a reference DFA against `(qacc, qd0, qd1, tree)`. -/
def checkDFACertState {S : Type*} (δ : S → Bool → S) (acc : S → Bool)
    (tree : DFASepTree) (qacc : List Bool) (qd0 qd1 : List ℕ) (s : S) : Bool :=
  let c := evalDFASepTree δ acc s tree
  (qacc.getD c false == acc s) &&
  (qd0.getD c 0 == evalDFASepTree δ acc (δ s false) tree) &&
  (qd1.getD c 0 == evalDFASepTree δ acc (δ s true) tree)

/-- Generic computable verifier that `reps[i]` lands in class `i` for all `i < M`. -/
def checkDFACertReps {S : Type*} (s₀ : S) (δ : S → Bool → S) (acc : S → Bool)
    (M : ℕ) (reps : List (List Bool)) (tree : DFASepTree) : Bool :=
  decide (reps.length = M) &&
  (List.range M).all fun i =>
    decide (evalDFASepTree δ acc (mealyState δ s₀ (reps.getD i [])) tree = i)

/-- **Master MSB-First Periodic `DFASepTree` Certification Bridge (`msb_exact_min_dfa_of_cert`)**:
combines `checkDFACertReps` + `checkDFACertState` on all `r < 2^k` into `HasExactMinDFA`! -/
private theorem msb_exact_min_dfa_of_cert {k M : ℕ} (hM : 0 < M) (accB : ℕ → Bool)
    (L : List Bool → Prop)
    (hL : ∀ bits : List Bool, accB (evalMSB bits % 2 ^ k) = true ↔ L bits)
    (reps : List (List Bool)) (tree : DFASepTree)
    (qacc : List Bool) (qd0 qd1 : List ℕ)
    (hb : tree.bounded M = true)
    (hreps : checkDFACertReps 0 (msbRefStep k) accB M reps tree = true)
    (hstates : ∀ r < 2 ^ k, checkDFACertState (msbRefStep k) accB tree qacc qd0 qd1 r = true) :
    HasExactMinDFA L M := by
  have hL_ref : ∀ bits : List Bool, accB (mealyState (msbRefStep k) 0 bits) = true ↔ L bits := by
    intro bits; rw [mealyState_msbRefStep]; exact hL bits
  simp only [checkDFACertReps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hreps
  rcases hreps with ⟨hlen, hsep_raw⟩
  -- Build Fin (2^k) reference DFA matching raw `msbRefStep k`
  let δF : Fin (2 ^ k) → Bool → Fin (2 ^ k) := fun r b => ⟨msbRefStep k r.val b, msbRefStep_lt k r.val b⟩
  let accF : Fin (2 ^ k) → Bool := fun r => accB r.val
  have hval_run : ∀ (w : List Bool) (r : Fin (2 ^ k)),
      (mealyState δF r w).val = mealyState (msbRefStep k) r.val w := by
    intro w
    induction w with
    | nil => intro r; rfl
    | cons b bs ih => intro r; exact ih (δF r b)
  have htree_eq : ∀ r : Fin (2 ^ k),
      evalDFASepTree δF accF r tree = evalDFASepTree (msbRefStep k) accB r.val tree := by
    intro r
    exact evalDFASepTree_congr δF accF r (msbRefStep k) accB r.val tree
      (fun w => by simp [accF, hval_run])
  have hL_F : ∀ bits : List Bool, accF (mealyState δF ⟨0, Nat.two_pow_pos k⟩ bits) = true ↔ L bits := by
    intro bits; simp only [accF, hval_run]; exact hL_ref bits
  -- Build quotient transitions on `Fin M` from `qd0`/`qd1`/`qacc`
  let qδ : Fin M → Bool → Fin M := fun i b =>
    let nxt := if b then qd1.getD i.val 0 else qd0.getD i.val 0
    if hlt : nxt < M then ⟨nxt, hlt⟩ else ⟨0, hM⟩
  let qaccF : Fin M → Bool := fun i => qacc.getD i.val false
  constructor
  · -- Upper bound via `dfa_upper_bound_of_sepTree`
    refine dfa_upper_bound_of_sepTree ⟨0, Nat.two_pow_pos k⟩ δF accF L hL_F tree hb qδ qaccF ?_ ?_
    · intro r
      have hst := hstates r.val r.isLt
      simp only [checkDFACertState, Bool.and_eq_true, beq_iff_eq] at hst
      simp only [qaccF, htree_eq r, accF]
      exact hst.1.1
    · intro r b
      have hst := hstates r.val r.isLt
      simp only [checkDFACertState, Bool.and_eq_true, beq_iff_eq] at hst
      apply Fin.ext
      simp only [qδ, htree_eq r, htree_eq (δF r b)]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq := hst.1.2
        have hlt : evalDFASepTree (msbRefStep k) accB (msbRefStep k r.val false) tree < M :=
          evalDFASepTree_lt (msbRefStep k) accB _ tree hb
        rw [heq]; simp [hlt, δF]
      | true =>
        simp only [↓reduceIte]
        have heq := hst.2
        have hlt : evalDFASepTree (msbRefStep k) accB (msbRefStep k r.val true) tree < M :=
          evalDFASepTree_lt (msbRefStep k) accB _ tree hb
        rw [heq]; simp [hlt, δF]
  · -- Universal lower bound via `dfa_lower_bound_of_sepTree`
    intro Q _ q₀ δ acc hQ
    refine dfa_lower_bound_of_sepTree 0 (msbRefStep k) accB L hL_ref reps hlen tree ?_ Q q₀ δ acc hQ
    intro i
    have hget : reps.getD i.val [] = reps[i.val]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < reps.length)]
    rw [← hget]
    exact hsep_raw i.val i.isLt

/-- **Master LSB-First Periodic `DFASepTree` Certification Bridge (`lsb_exact_min_dfa_of_cert`)**:
combines `checkDFACertReps` + `checkDFACertState` on all valid LSB states into `HasExactMinDFA`! -/
private theorem lsb_exact_min_dfa_of_cert {k M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) (accB : ℕ → Bool)
    (L : List Bool → Prop)
    (hL : ∀ bits : List Bool, accB (evalLSB bits % 2 ^ k) = true ↔ L bits)
    (reps : List (List Bool)) (tree : DFASepTree)
    (qacc : List Bool) (qd0 qd1 : List ℕ)
    (hb : tree.bounded M = true)
    (hreps : checkDFACertReps (0, 0) (lsbRefStep k accB) (lsbRefAcc k accB) M reps tree = true)
    (hstates : ∀ st : ℕ × ℕ, IsValidLSBState k st →
      checkDFACertState (lsbRefStep k accB) (lsbRefAcc k accB) tree qacc qd0 qd1 st = true) :
    HasExactMinDFA L M := by
  have hL_ref : ∀ bits : List Bool,
      lsbRefAcc k accB (mealyState (lsbRefStep k accB) (0, 0) bits) = true ↔ L bits := by
    intro bits; rw [lsbRefAcc_mealyState hk]; exact hL bits
  simp only [checkDFACertReps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hreps
  rcases hreps with ⟨hlen, hsep_raw⟩
  let S := { st : ℕ × ℕ // IsValidLSBState k st }
  let s₀ : S := ⟨(0, 0), Or.inl ⟨hk, by simp⟩⟩
  let δS : S → Bool → S := fun s b => ⟨lsbRefStep k accB s.val b, lsbRefStep_valid accB s.property b⟩
  let accS : S → Bool := fun s => lsbRefAcc k accB s.val
  have hval_run : ∀ (w : List Bool) (s : S),
      (mealyState δS s w).val = mealyState (lsbRefStep k accB) s.val w := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons b bs ih => intro s; exact ih (δS s b)
  have htree_eq : ∀ s : S,
      evalDFASepTree δS accS s tree = evalDFASepTree (lsbRefStep k accB) (lsbRefAcc k accB) s.val tree := by
    intro s
    exact evalDFASepTree_congr δS accS s (lsbRefStep k accB) (lsbRefAcc k accB) s.val tree
      (fun w => by simp [accS, hval_run])
  have hL_S : ∀ bits : List Bool, accS (mealyState δS s₀ bits) = true ↔ L bits := by
    intro bits; simp only [accS, hval_run]; exact hL_ref bits
  let qδ : Fin M → Bool → Fin M := fun i b =>
    let nxt := if b then qd1.getD i.val 0 else qd0.getD i.val 0
    if hlt : nxt < M then ⟨nxt, hlt⟩ else ⟨0, hM⟩
  let qaccF : Fin M → Bool := fun i => qacc.getD i.val false
  constructor
  · refine dfa_upper_bound_of_sepTree s₀ δS accS L hL_S tree hb qδ qaccF ?_ ?_
    · intro s
      have hst := hstates s.val s.property
      simp only [checkDFACertState, Bool.and_eq_true, beq_iff_eq] at hst
      simp only [qaccF, htree_eq s, accS]
      exact hst.1.1
    · intro s b
      have hst := hstates s.val s.property
      simp only [checkDFACertState, Bool.and_eq_true, beq_iff_eq] at hst
      apply Fin.ext
      simp only [qδ, htree_eq s, htree_eq (δS s b)]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq := hst.1.2
        have hlt := evalDFASepTree_lt (lsbRefStep k accB) (lsbRefAcc k accB)
          (lsbRefStep k accB s.val false) tree hb
        rw [heq]; simp [hlt, δS]
      | true =>
        simp only [↓reduceIte]
        have heq := hst.2
        have hlt := evalDFASepTree_lt (lsbRefStep k accB) (lsbRefAcc k accB)
          (lsbRefStep k accB s.val true) tree hb
        rw [heq]; simp [hlt, δS]
  · intro Q _ q₀ δ acc hQ
    refine dfa_lower_bound_of_sepTree (0, 0) (lsbRefStep k accB) (lsbRefAcc k accB) L hL_ref
      reps hlen tree ?_ Q q₀ δ acc hQ
    intro i
    have hget : reps.getD i.val [] = reps[i.val]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < reps.length)]
    rw [← hget]
    exact hsep_raw i.val i.isLt

/-- Helper to check all valid LSB states `(s, r)` up to depth `d` via `allPow2`. -/
def checkAllLSBPre (k : ℕ) (accB : ℕ → Bool) (tree : DFASepTree)
    (qacc : List Bool) (qd0 qd1 : List ℕ) (d : ℕ) : Bool :=
  (List.range d).all fun s =>
    allPow2 s 0 fun r => checkDFACertState (lsbRefStep k accB) (lsbRefAcc k accB) tree qacc qd0 qd1 (s, r)

private theorem checkAllLSBPre_sound {k : ℕ} {accB : ℕ → Bool} {tree : DFASepTree}
    {qacc : List Bool} {qd0 qd1 : List ℕ} {d : ℕ}
    (h : checkAllLSBPre k accB tree qacc qd0 qd1 d = true) :
    ∀ s < d, ∀ r < 2 ^ s,
      checkDFACertState (lsbRefStep k accB) (lsbRefAcc k accB) tree qacc qd0 qd1 (s, r) = true := by
  simp only [checkAllLSBPre, List.all_eq_true, List.mem_range] at h
  intro s hs r hr
  simpa using (allPow2_eq_true_iff s 0 _).mp (h s hs) r hr

-- Exact residue lists and balanced proof-free DFASepTree certificates for k ∈ {5, 7, 8, 10}
private def coeffRes5 : List ℕ := [11, 23]
private def repsLSB5 : List (List Bool) :=
  [[false], [], [true], [true, true], [true, true, true], [true, true, false], [true, true, true, false], [true, true, false, true], [true, true, false, true, false]]
private def treeLSB5 : DFASepTree :=
  (.branch [false, true] (.branch [true] (.branch [true, false, true] (.branch [true, true, false, true] (.leaf 0) (.leaf 1)) (.leaf 2)) (.branch [true, true] (.leaf 5) (.leaf 6))) (.branch [] (.branch [true, false, true] (.leaf 4) (.leaf 3)) (.branch [true] (.leaf 7) (.leaf 8))))
private def qaccLSB5 : List Bool :=
  [false, false, false, false, false, false, false, true, true]
private def qd0LSB5 : List ℕ := [0, 0, 0, 5, 6, 0, 0, 8, 8]
private def qd1LSB5 : List ℕ := [0, 2, 3, 4, 0, 7, 8, 0, 8]

private def repsMSB5 : List (List Bool) :=
  [[], [true, true], [true, true, false], [true], [true, false], [true, true, false, true], [true, true, false, true, true], [true, false, true], [true, false, true, true, true], [true, false, true, true]]
private def treeMSB5 : DFASepTree :=
  (.branch [true] (.branch [true, false, true, true] (.branch [false, true, true] (.branch [] (.leaf 1) (.leaf 8)) (.branch [true, true] (.leaf 3) (.leaf 5))) (.branch [true, true] (.branch [true, true, true] (.leaf 0) (.leaf 2)) (.leaf 4))) (.branch [] (.branch [true, true] (.leaf 6) (.leaf 7)) (.leaf 9)))
private def qaccMSB5 : List Bool :=
  [false, false, false, false, false, false, false, false, true, true]
private def qd0MSB5 : List ℕ := [0, 2, 0, 4, 0, 4, 2, 4, 2, 2]
private def qd1MSB5 : List ℕ := [3, 1, 5, 1, 7, 6, 8, 9, 1, 8]

private def coeffRes7 : List ℕ := [7, 15, 59]
private def repsLSB7 : List (List Bool) :=
  [[false], [true, true, false], [], [true, true, false, true], [true], [true, true, false, true, true], [true, true], [true, true, true, false], [true, true, true, false, false], [true, true, false, true, true, true], [true, true, true], [true, true, false, true, true, true, false]]
private def treeLSB7 : DFASepTree :=
  (.branch [] (.branch [true, true] (.branch [true, true, true] (.branch [true] (.leaf 0) (.leaf 5)) (.branch [true, true, true, true] (.leaf 1) (.leaf 2))) (.branch [true] (.branch [true, true, true] (.leaf 3) (.leaf 4)) (.leaf 6))) (.branch [true] (.branch [false, true] (.branch [false, false, true] (.leaf 7) (.leaf 8)) (.leaf 9)) (.branch [false, true] (.leaf 10) (.leaf 11))))
private def qaccLSB7 : List Bool :=
  [false, false, false, false, false, false, false, true, true, true, true, true]
private def qd0LSB7 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 8, 9, 11, 7, 11]
private def qd1LSB7 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 0, 0, 0, 7, 11]

private def repsMSB7 : List (List Bool) :=
  [[true, true, true, true, true], [true, false], [true, false, true], [true, false, false], [true, false, true, true], [true, false, false, false], [true, false, false, false, true], [], [true, false, true, true, true], [true, true, true, false], [true, false, false, false, true, true], [true], [true, true, true, false, true], [true, false, false, false, true, true, true], [true, true], [true, true, true, true], [true, true, true, false, true, true], [true, true, true]]
private def treeMSB7 : DFASepTree :=
  (.branch [true, true, true, false, true, true] (.branch [true] (.branch [true, false, true, true] (.branch [true, true, false, true, true] (.branch [] (.branch [false, true, true] (.leaf 0) (.leaf 8)) (.leaf 15)) (.branch [true, true] (.branch [true, true, true] (.leaf 2) (.leaf 6)) (.leaf 11))) (.branch [] (.branch [true, true] (.leaf 4) (.leaf 10)) (.leaf 16))) (.branch [false, true, true] (.branch [true, true] (.leaf 12) (.leaf 14)) (.branch [] (.leaf 13) (.leaf 17)))) (.branch [false, true, true, true] (.branch [true, true] (.branch [false, false, true, true, true] (.leaf 1) (.leaf 3)) (.leaf 9)) (.branch [true, true, true] (.leaf 5) (.leaf 7))))
private def qaccMSB7 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true]
private def qd0MSB7 : List ℕ := [1, 3, 1, 5, 1, 7, 1, 7, 9, 3, 1, 1, 1, 9, 1, 1, 1, 9]
private def qd1MSB7 : List ℕ := [0, 2, 4, 2, 8, 6, 10, 11, 0, 12, 13, 14, 16, 15, 17, 0, 8, 15]

private def coeffRes8 : List ℕ := [39, 79, 95, 123, 175, 199, 219]
private def repsLSB8 : List (List Bool) :=
  [[false], [], [true], [true, true, false], [true, true], [true, true, false, true], [true, true, true], [true, true, true, true], [true, true, false, true, true, false], [true, true, false, true, true], [true, true, true, true, true], [true, true, true, false], [true, true, true, true, false], [true, true, true, true, false, true], [true, true, false, true, true, true], [true, true, true, false, false], [true, true, false, true, true, false, true], [true, true, true, false, false, true], [true, true, false, true, true, true, true], [true, true, false, true, true, false, true, true]]
private def treeLSB8 : DFASepTree :=
  (.branch [false, true] (.branch [true, false, false, true] (.branch [true, true, true, false, false, true] (.branch [false, false, true] (.branch [true, true] (.branch [true, true, true, true] (.leaf 0) (.leaf 3)) (.leaf 9)) (.branch [] (.leaf 7) (.leaf 17))) (.branch [true, true, true] (.branch [true, true, false, false, true] (.leaf 1) (.leaf 2)) (.branch [true, true] (.leaf 5) (.leaf 8)))) (.branch [true] (.branch [false, false, true] (.leaf 4) (.leaf 6)) (.branch [true, true] (.branch [true, false, true] (.leaf 15) (.leaf 14)) (.leaf 16)))) (.branch [false, true, true] (.branch [true, false, true] (.branch [false, true, false, true] (.leaf 11) (.leaf 10)) (.leaf 12)) (.branch [] (.leaf 13) (.branch [true] (.leaf 18) (.leaf 19)))))
private def qaccLSB8 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true]
private def qd0LSB8 : List ℕ := [0, 0, 0, 0, 3, 0, 11, 12, 0, 8, 14, 15, 14, 16, 0, 8, 0, 18, 19, 19]
private def qd1LSB8 : List ℕ := [0, 2, 4, 5, 6, 9, 7, 10, 16, 14, 0, 0, 13, 0, 18, 17, 19, 0, 0, 19]

private def repsMSB8 : List (List Bool) :=
  [[], [true, true, true, true, true], [true, true], [true], [true, true, false], [true, false, true, false, false], [true, false, true], [true, false, true, false], [true, true, true], [true, true, false, true], [true, true, false, false], [true, false], [true, true, false, false, false], [true, false, true, true], [true, false, true, false, false, true], [true, false, false], [true, false, true, false, true], [true, true, true, true], [true, true, false, true, true], [true, false, true, false, false, true, true], [true, true, false, false, false, true], [true, true, true, true, false], [true, false, true, true, true], [true, false, true, false, true, true], [true, false, false, true], [true, true, false, false, false, true, true], [true, false, true, false, false, true, true, true], [true, true, true, true, false, true], [true, false, true, true, true, true], [true, false, false, true, true], [true, false, true, false, true, true, true], [true, false, true, true, true, true, true], [true, true, false, false, false, true, true, true], [true, false, false, true, true, true, true], [true, true, true, true, false, true, true], [true, false, false, true, true, true], [true, false, true, false, true, true, true, true]]
private def treeMSB8 : DFASepTree :=
  (.branch [false, true, true, false, true, true] (.branch [true, true, true, false, true, true] (.branch [true, false, false, true, true, true] (.branch [true, true, false, true, true] (.branch [false, true, true, true] (.leaf 7) (.leaf 11)) (.branch [true, true] (.leaf 4) (.leaf 21))) (.branch [true, true, true] (.branch [false, true, true, true] (.branch [true, true, true, true] (.leaf 0) (.leaf 5)) (.leaf 10)) (.branch [true, true, true, true] (.leaf 12) (.leaf 15)))) (.branch [false, false, true, true, true] (.branch [true, false, true, true] (.branch [true, true, true] (.leaf 6) (.leaf 16)) (.branch [true] (.leaf 9) (.leaf 27))) (.branch [true, true] (.branch [true, true, true] (.leaf 3) (.leaf 14)) (.branch [true, true, true] (.leaf 20) (.leaf 24))))) (.branch [true, true, false, true, true] (.branch [true, false, true, true] (.branch [] (.branch [true] (.branch [false, true, true] (.leaf 1) (.leaf 17)) (.leaf 28)) (.branch [true] (.branch [false, true, true] (.leaf 31) (.leaf 33)) (.leaf 36))) (.branch [true] (.branch [] (.branch [true, true] (.leaf 8) (.leaf 22)) (.leaf 32)) (.branch [] (.branch [true, true] (.leaf 26) (.leaf 30)) (.leaf 35)))) (.branch [true, true] (.branch [false, true, true] (.branch [true] (.branch [true, true, true] (.leaf 2) (.leaf 13)) (.leaf 25)) (.branch [] (.leaf 18) (.leaf 34))) (.branch [true] (.branch [true, true, true] (.leaf 19) (.leaf 23)) (.leaf 29)))))
private def qaccMSB8 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true]
private def qd0MSB8 : List ℕ := [0, 4, 4, 11, 10, 0, 7, 5, 4, 7, 12, 15, 0, 4, 11, 0, 7, 21, 21, 4, 11, 10, 4, 4, 11, 4, 4, 7, 21, 4, 4, 4, 4, 21, 21, 4, 21]
private def qd1MSB8 : List ℕ := [3, 1, 8, 2, 9, 14, 13, 16, 17, 18, 3, 6, 20, 22, 19, 24, 23, 1, 8, 26, 25, 27, 28, 30, 29, 32, 33, 34, 31, 35, 36, 1, 17, 1, 8, 33, 31]

private def coeffRes10 : List ℕ := [287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999]
private def repsLSB10 : List (List Bool) :=
  [[false], [], [true], [true, true], [true, true, false], [true, true, true], [true, true, false, true], [true, true, true, true], [true, true, true, false], [true, true, true, true, false, false], [true, true, true, true, false], [true, true, true, false, false], [true, true, true, false, false, false], [true, true, false, true, true], [true, true, true, true, true], [true, true, true, true, true, true], [true, true, false, true, true, true], [true, true, false, true, true, false, false], [true, true, true, true, true, false, true], [true, true, false, true, true, false], [true, true, true, true, false, true], [true, true, true, false, false, true], [true, true, true, true, false, true, false], [true, true, true, true, true, false], [true, true, true, false, false, false, true], [true, true, false, true, true, true, true], [true, true, false, true, true, false, false, true], [true, true, false, true, true, false, true], [true, true, true, false, false, false, true, false], [true, true, false, true, true, false, true, false], [true, true, false, true, true, false, false, true, true], [true, true, false, true, true, false, true, false, true], [true, true, false, true, true, false, false, true, true, true]]
private def treeLSB10 : DFASepTree :=
  (.branch [true, true, true, true, true, false, false, false, true] (.branch [false, true, true, true, true, true, true] (.branch [false, false, true, true, true, true, true] (.branch [true, true, false, true, false, true] (.branch [true, false, true] (.branch [false, false, false, true] (.branch [false, true] (.branch [true, true, true] (.branch [true, false, false, true] (.leaf 0) (.leaf 12)) (.leaf 16)) (.leaf 27)) (.branch [true, false, false, false, true] (.leaf 15) (.leaf 14))) (.branch [true] (.leaf 18) (.leaf 29))) (.branch [true, true] (.branch [false, false, true] (.leaf 4) (.leaf 23)) (.leaf 25))) (.branch [false, false, true, true] (.branch [false, true, false, true] (.branch [true, false, false, false, true] (.leaf 5) (.leaf 7)) (.leaf 13)) (.branch [false, false, true] (.leaf 20) (.leaf 24)))) (.branch [false, true, true] (.branch [false, true, true, true, true] (.branch [false, true, false, true, true] (.leaf 3) (.leaf 8)) (.branch [true, false, true] (.leaf 10) (.leaf 19))) (.branch [] (.branch [false, true] (.leaf 22) (.leaf 28)) (.leaf 31)))) (.branch [true, true, true, false, true, true, false, true] (.branch [true, true, true, true] (.branch [true, false, true, true] (.branch [true, false, true, false, true] (.leaf 1) (.leaf 6)) (.leaf 11)) (.branch [false, true, true] (.leaf 9) (.leaf 21))) (.branch [true] (.branch [true, true] (.branch [true, true, true] (.leaf 2) (.leaf 17)) (.leaf 26)) (.branch [] (.leaf 30) (.leaf 32)))))
private def qaccLSB10 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true]
private def qd0LSB10 : List ℕ := [0, 0, 0, 4, 0, 8, 0, 10, 11, 0, 9, 12, 0, 19, 23, 24, 0, 0, 0, 17, 22, 25, 26, 27, 28, 0, 0, 29, 30, 0, 0, 32, 32]
private def qd1LSB10 : List ℕ := [0, 2, 3, 5, 6, 7, 13, 14, 0, 17, 20, 21, 24, 16, 15, 0, 25, 26, 28, 27, 27, 17, 0, 18, 0, 29, 30, 0, 0, 31, 32, 0, 32]

private def repsMSB10 : List (List Bool) :=
  [[], [true], [true, true, true, false, true], [true, true], [true, false], [true, true, false, false, false], [true, true, true], [true, true, false, false], [true, true, false], [true, false, false], [true, true, false, true, true], [true, true, true, false], [true, false, true], [true, false, false, true], [true, true, false, false, false, true], [true, false, false, false], [true, true, false, true, true, false], [true, false, true, false], [true, true, true, false, false], [true, true, true, true], [true, false, true, true], [true, true, true, true, false], [true, true, false, false, true], [true, true, false, true], [true, false, false, true, false], [true, true, true, true, true, true, true], [true, true, false, false, false, true, true], [true, false, false, false, true], [true, false, true, true, false], [true, true, true, true, false, false], [true, true, false, true, true, false, true], [true, true, false, false, true, false], [true, false, true, false, true], [true, true, true, false, false, true], [true, true, true, true, true], [true, true, false, true, false], [true, false, false, true, false, false], [true, true, true, true, true, false], [true, true, false, false, false, true, true, true], [true, true, false, true, false, false], [true, true, false, true, true, false, true, true], [true, true, false, false, true, false, true], [true, false, false, true, false, false, false], [true, false, false, false, true, true], [true, true, true, true, true, false, false], [true, false, true, true, false, true], [true, true, true, true, false, false, true], [true, true, true, false, false, true, true], [true, false, true, false, true, true], [true, true, true, true, true, true], [true, true, false, true, true, false, true, true, true], [true, true, true, false, false, true, true, false], [true, true, false, true, false, false, true], [true, true, false, false, false, true, true, true, true], [true, true, false, false, true, false, true, true], [true, false, false, true, false, false, false, true], [true, false, true, false, true, true, false], [true, true, true, true, true, true, false], [true, false, false, false, true, true, true], [true, false, true, true, false, true, true], [true, true, true, true, true, false, false, true], [true, true, true, true, false, false, true, true], [true, true, true, true, true, true, false, true], [true, true, false, true, false, false, true, true], [true, true, false, false, true, false, true, true, true], [true, true, false, true, true, false, true, true, true, true], [true, true, true, false, false, true, true, false, true], [true, true, false, false, false, true, true, true, true, true], [true, false, false, true, false, false, false, true, true], [true, false, true, false, true, true, false, true], [true, false, true, true, false, true, true, true], [true, false, false, false, true, true, true, true], [true, true, true, true, true, false, false, true, true], [true, true, false, true, false, false, true, true, true], [true, true, true, true, true, true, false, true, true], [true, true, false, false, true, false, true, true, true, true], [true, false, true, true, false, true, true, true, true, true], [true, false, false, false, true, true, true, true, true, true], [true, false, false, true, false, false, false, true, true, true], [true, false, true, false, true, true, false, true, true], [true, true, true, true, true, false, false, true, true, true], [true, false, true, true, false, true, true, true, true], [true, false, false, false, true, true, true, true, true]]
private def treeMSB10 : DFASepTree :=
  (.branch [true, false, false, true, true, false, true, true] (.branch [false, true, false, true, true, false, true, true] (.branch [false, true, false, false, false, true, true, true] (.branch [true, false, true, true, true, true] (.branch [false, true, true, true, true, true] (.branch [true, true, true, true, true] (.branch [true, true, true, true, true, true] (.leaf 0) (.leaf 5)) (.branch [true, true, true] (.leaf 15) (.leaf 42))) (.branch [true, true, true] (.branch [false, true, true, true] (.leaf 9) (.leaf 36)) (.leaf 39))) (.branch [true, true, true, true] (.branch [true, true, false, true, true] (.leaf 7) (.leaf 18)) (.branch [true, true, true] (.leaf 29) (.leaf 44)))) (.branch [true, false, false, true, true, true] (.branch [false, true, true, false, true, true] (.branch [false, false, true, true, true] (.branch [false, true, true, true] (.branch [true, true, false, true, true] (.leaf 4) (.leaf 17)) (.leaf 35)) (.branch [true, true, true, true] (.leaf 24) (.leaf 31))) (.branch [false, true, true, true] (.branch [false, true, true, true, true] (.leaf 11) (.leaf 21)) (.branch [true, true] (.leaf 37) (.leaf 57)))) (.branch [true, true] (.branch [true, true, true, true] (.branch [true, true, true, true, true] (.leaf 8) (.leaf 16)) (.leaf 28)) (.branch [true, true, true, true] (.leaf 51) (.leaf 56))))) (.branch [true, false, true, true, true, true, true] (.branch [false, true, true, true, true] (.branch [true, true, true, true, true] (.branch [true, true] (.branch [false, false, false, true, true, true] (.leaf 1) (.leaf 13)) (.leaf 52)) (.branch [true, true] (.branch [true, true, true, true] (.leaf 14) (.leaf 27)) (.leaf 55))) (.branch [true, true, true] (.branch [true, false, true, true] (.leaf 22) (.leaf 33)) (.branch [true, true] (.leaf 46) (.leaf 60)))) (.branch [false, false, true, true, true] (.branch [false, true, true, false, true, true] (.branch [true] (.leaf 2) (.leaf 62)) (.branch [true, true, true] (.branch [true, false, true, true] (.leaf 12) (.leaf 32)) (.leaf 41))) (.branch [true] (.branch [true, true, true] (.branch [true, true, true, true] (.leaf 23) (.leaf 30)) (.leaf 45)) (.branch [true, true, true] (.leaf 66) (.leaf 69)))))) (.branch [false, false, true, true, false, true, true] (.branch [false, true, true, true, true, true] (.branch [true] (.branch [false, true, true] (.branch [true, true, true] (.branch [true, true, true, true] (.leaf 3) (.leaf 26)) (.leaf 43)) (.branch [true, true] (.leaf 47) (.leaf 61))) (.branch [true, true] (.branch [true, true, true] (.leaf 63) (.leaf 68)) (.leaf 72))) (.branch [true, true] (.branch [false, true, true, true, true] (.branch [] (.branch [true, true, true] (.leaf 10) (.leaf 40)) (.leaf 74)) (.branch [false, true, true] (.leaf 20) (.leaf 48))) (.branch [] (.branch [true, true, true] (.leaf 54) (.leaf 59)) (.leaf 79)))) (.branch [true, true, true, false, true, true] (.branch [true, true, false, true, true] (.branch [] (.branch [true, false, true, true] (.branch [false, true, true] (.leaf 25) (.leaf 49)) (.branch [true] (.leaf 34) (.leaf 67))) (.branch [true] (.branch [false, true, true] (.leaf 76) (.leaf 77)) (.leaf 82))) (.branch [true] (.branch [] (.branch [true, true] (.leaf 19) (.leaf 53)) (.leaf 75)) (.branch [] (.branch [true, true] (.leaf 65) (.leaf 71)) (.leaf 81)))) (.branch [true, true] (.branch [] (.branch [true] (.branch [true, true, true] (.leaf 6) (.leaf 38)) (.leaf 64)) (.branch [true] (.leaf 73) (.leaf 80))) (.branch [true, true, true] (.branch [true] (.leaf 50) (.leaf 70)) (.branch [] (.leaf 58) (.leaf 78)))))))
private def qaccMSB10 : List Bool :=
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true]
private def qd0MSB10 : List ℕ := [0, 4, 4, 8, 9, 0, 11, 5, 7, 15, 16, 18, 17, 24, 4, 0, 7, 9, 5, 21, 28, 29, 31, 35, 36, 37, 8, 4, 7, 5, 35, 36, 17, 31, 37, 39, 42, 44, 11, 15, 16, 17, 0, 8, 5, 35, 31, 51, 56, 57, 11, 7, 24, 21, 28, 4, 7, 44, 11, 16, 31, 51, 4, 8, 11, 21, 35, 37, 8, 35, 11, 21, 51, 11, 16, 21, 37, 57, 11, 16, 11, 21, 37]
private def qd1MSB10 : List ℕ := [1, 3, 10, 6, 12, 14, 19, 22, 23, 13, 6, 2, 20, 3, 26, 27, 30, 32, 33, 34, 6, 2, 3, 10, 12, 25, 38, 43, 45, 46, 40, 41, 48, 47, 49, 12, 13, 2, 53, 52, 50, 54, 55, 58, 60, 59, 61, 6, 6, 25, 65, 66, 63, 67, 64, 68, 69, 62, 71, 70, 72, 64, 74, 73, 75, 76, 74, 77, 78, 79, 81, 82, 80, 19, 6, 34, 49, 25, 71, 70, 75, 76, 77]

-- Pure-kernel `decide` verification of exact residue sets for k = 5, 7, 8, 10
private theorem coeffRes5_exact :
    allPow2 5 0 (fun r => decide (coeffStopFastLoop 5 r 1 1 = coeffRes5.elem r)) = true := by
  decide

private theorem coeffRes7_exact :
    allPow2 7 0 (fun r => decide (coeffStopFastLoop 7 r 1 1 = coeffRes7.elem r)) = true := by
  decide

private theorem coeffRes8_exact :
    allPow2 8 0 (fun r => decide (coeffStopFastLoop 8 r 1 1 = coeffRes8.elem r)) = true := by
  decide

private theorem coeffRes10_exact_0 :
    allPow2 8 0 (fun r => decide (coeffStopFastLoop 10 r 1 1 = coeffRes10.elem r)) = true := by
  decide
private theorem coeffRes10_exact_1 :
    allPow2 8 256 (fun r => decide (coeffStopFastLoop 10 r 1 1 = coeffRes10.elem r)) = true := by
  decide
private theorem coeffRes10_exact_2 :
    allPow2 8 512 (fun r => decide (coeffStopFastLoop 10 r 1 1 = coeffRes10.elem r)) = true := by
  decide
private theorem coeffRes10_exact_3 :
    allPow2 8 768 (fun r => decide (coeffStopFastLoop 10 r 1 1 = coeffRes10.elem r)) = true := by
  decide

private theorem coeffRes10_exact :
    ∀ r < 2 ^ 10, coeffStopFastLoop 10 r 1 1 = coeffRes10.elem r := by
  intro r hr
  by_cases h0 : r < 256
  · exact of_decide_eq_true (by simpa using (allPow2_eq_true_iff 8 0 _).mp coeffRes10_exact_0 r h0)
  · by_cases h1 : r < 512
    · have h := (allPow2_eq_true_iff 8 256 _).mp coeffRes10_exact_1 (r - 256) (by omega)
      exact of_decide_eq_true (by simpa [show 256 + (r - 256) = r by omega] using h)
    · by_cases h2 : r < 768
      · have h := (allPow2_eq_true_iff 8 512 _).mp coeffRes10_exact_2 (r - 512) (by omega)
        exact of_decide_eq_true (by simpa [show 512 + (r - 512) = r by omega] using h)
      · have h := (allPow2_eq_true_iff 8 768 _).mp coeffRes10_exact_3 (r - 768) (by omega)
        exact of_decide_eq_true (by simpa [show 768 + (r - 768) = r by omega] using h)

-- Certificate checks for k = 5 (LSB = 9, MSB = 10)
private theorem cert_k5_lsb_ok :
    treeLSB5.bounded 9 = true ∧
    checkDFACertReps (0, 0) (lsbRefStep 5 coeffRes5.elem) (lsbRefAcc 5 coeffRes5.elem) 9 repsLSB5 treeLSB5 = true ∧
    checkAllLSBPre 5 coeffRes5.elem treeLSB5 qaccLSB5 qd0LSB5 qd1LSB5 5 = true ∧
    checkDFACertState (lsbRefStep 5 coeffRes5.elem) (lsbRefAcc 5 coeffRes5.elem) treeLSB5 qaccLSB5 qd0LSB5 qd1LSB5 (5, 0) = true ∧
    checkDFACertState (lsbRefStep 5 coeffRes5.elem) (lsbRefAcc 5 coeffRes5.elem) treeLSB5 qaccLSB5 qd0LSB5 qd1LSB5 (5, 1) = true := by
  decide

private theorem cert_k5_msb_ok :
    treeMSB5.bounded 10 = true ∧
    checkDFACertReps 0 (msbRefStep 5) coeffRes5.elem 10 repsMSB5 treeMSB5 = true ∧
    allPow2 5 0 (checkDFACertState (msbRefStep 5) coeffRes5.elem treeMSB5 qaccMSB5 qd0MSB5 qd1MSB5) = true := by
  decide

-- Certificate checks for k = 7 (LSB = 12, MSB = 18)
private theorem cert_k7_lsb_ok :
    treeLSB7.bounded 12 = true ∧
    checkDFACertReps (0, 0) (lsbRefStep 7 coeffRes7.elem) (lsbRefAcc 7 coeffRes7.elem) 12 repsLSB7 treeLSB7 = true ∧
    checkAllLSBPre 7 coeffRes7.elem treeLSB7 qaccLSB7 qd0LSB7 qd1LSB7 7 = true ∧
    checkDFACertState (lsbRefStep 7 coeffRes7.elem) (lsbRefAcc 7 coeffRes7.elem) treeLSB7 qaccLSB7 qd0LSB7 qd1LSB7 (7, 0) = true ∧
    checkDFACertState (lsbRefStep 7 coeffRes7.elem) (lsbRefAcc 7 coeffRes7.elem) treeLSB7 qaccLSB7 qd0LSB7 qd1LSB7 (7, 1) = true := by
  decide

private theorem cert_k7_msb_ok :
    treeMSB7.bounded 18 = true ∧
    checkDFACertReps 0 (msbRefStep 7) coeffRes7.elem 18 repsMSB7 treeMSB7 = true ∧
    allPow2 7 0 (checkDFACertState (msbRefStep 7) coeffRes7.elem treeMSB7 qaccMSB7 qd0MSB7 qd1MSB7) = true := by
  decide

-- Certificate checks for k = 8 (LSB = 20, MSB = 37)
private theorem cert_k8_lsb_ok :
    treeLSB8.bounded 20 = true ∧
    checkDFACertReps (0, 0) (lsbRefStep 8 coeffRes8.elem) (lsbRefAcc 8 coeffRes8.elem) 20 repsLSB8 treeLSB8 = true ∧
    checkAllLSBPre 8 coeffRes8.elem treeLSB8 qaccLSB8 qd0LSB8 qd1LSB8 8 = true ∧
    checkDFACertState (lsbRefStep 8 coeffRes8.elem) (lsbRefAcc 8 coeffRes8.elem) treeLSB8 qaccLSB8 qd0LSB8 qd1LSB8 (8, 0) = true ∧
    checkDFACertState (lsbRefStep 8 coeffRes8.elem) (lsbRefAcc 8 coeffRes8.elem) treeLSB8 qaccLSB8 qd0LSB8 qd1LSB8 (8, 1) = true := by
  decide

private theorem cert_k8_msb_ok :
    treeMSB8.bounded 37 = true ∧
    checkDFACertReps 0 (msbRefStep 8) coeffRes8.elem 37 repsMSB8 treeMSB8 = true ∧
    allPow2 8 0 (checkDFACertState (msbRefStep 8) coeffRes8.elem treeMSB8 qaccMSB8 qd0MSB8 qd1MSB8) = true := by
  decide

-- Split certificate checks for k = 10 (LSB = 33, MSB = 83; ≤ 256 states per slice!)
private theorem cert_k10_lsb_meta :
    treeLSB10.bounded 33 = true ∧
    checkDFACertReps (0, 0) (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) 33 repsLSB10 treeLSB10 = true ∧
    checkAllLSBPre 10 coeffRes10.elem treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 8 = true ∧
    checkDFACertState (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 (10, 0) = true ∧
    checkDFACertState (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 (10, 1) = true := by
  decide

private theorem cert_k10_lsb_s8 :
    allPow2 8 0 (fun r => checkDFACertState (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 (8, r)) = true := by
  decide

private theorem cert_k10_lsb_s9_0 :
    allPow2 8 0 (fun r => checkDFACertState (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 (9, r)) = true := by
  decide

private theorem cert_k10_lsb_s9_1 :
    allPow2 8 256 (fun r => checkDFACertState (lsbRefStep 10 coeffRes10.elem) (lsbRefAcc 10 coeffRes10.elem) treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 (9, r)) = true := by
  decide

private theorem cert_k10_msb_meta :
    treeMSB10.bounded 83 = true ∧
    checkDFACertReps 0 (msbRefStep 10) coeffRes10.elem 83 repsMSB10 treeMSB10 = true := by
  decide

private theorem cert_k10_msb_0 :
    allPow2 8 0 (checkDFACertState (msbRefStep 10) coeffRes10.elem treeMSB10 qaccMSB10 qd0MSB10 qd1MSB10) = true := by
  decide

private theorem cert_k10_msb_1 :
    allPow2 8 256 (checkDFACertState (msbRefStep 10) coeffRes10.elem treeMSB10 qaccMSB10 qd0MSB10 qd1MSB10) = true := by
  decide

private theorem cert_k10_msb_2 :
    allPow2 8 512 (checkDFACertState (msbRefStep 10) coeffRes10.elem treeMSB10 qaccMSB10 qd0MSB10 qd1MSB10) = true := by
  decide

private theorem cert_k10_msb_3 :
    allPow2 8 768 (checkDFACertState (msbRefStep 10) coeffRes10.elem treeMSB10 qaccMSB10 qd0MSB10 qd1MSB10) = true := by
  decide

/-- **Certified Exact Minimal LSB & MSB DFAs for `L_5^{coeff}, L_7^{coeff}, L_8^{coeff}, L_{10}^{coeff}`**:
- `k = 5`: LSB = `9`, MSB = `10` (first reversal where `MSB > LSB`!);
- `k = 7`: LSB = `12`, MSB = `18`;
- `k = 8`: LSB = `20`, MSB = `37`;
- `k = 10`: LSB = `33`, MSB = `83` (`2.5×` MSB blowup over LSB!). -/
theorem coeffStop_certified_k_5_7_8_10 :
    HasExactMinDFA (coeffStopLangLSB 5) 9 ∧ HasExactMinDFA (coeffStopLangMSB 5) 10 ∧
    HasExactMinDFA (coeffStopLangLSB 7) 12 ∧ HasExactMinDFA (coeffStopLangMSB 7) 18 ∧
    HasExactMinDFA (coeffStopLangLSB 8) 20 ∧ HasExactMinDFA (coeffStopLangMSB 8) 37 ∧
    HasExactMinDFA (coeffStopLangLSB 10) 33 ∧ HasExactMinDFA (coeffStopLangMSB 10) 83 := by
  have hL_of : ∀ (k : ℕ) (hk : 1 ≤ k) (res : List ℕ),
      (∀ r < 2 ^ k, coeffStopFastLoop k r 1 1 = res.elem r) →
      (∀ bits : List Bool, res.elem (evalLSB bits % 2 ^ k) = true ↔ coeffStopLangLSB k bits) ∧
      (∀ bits : List Bool, res.elem (evalMSB bits % 2 ^ k) = true ↔ coeffStopLangMSB k bits) := by
    intro k hk res hres
    have hall : ∀ n : ℕ, res.elem (n % 2 ^ k) = true ↔
        HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k := by
      intro n
      rw [← hres (n % 2 ^ k) (Nat.mod_lt n (Nat.two_pow_pos k)),
          coeffStopFastLoop_eq_true_iff hk (n % 2 ^ k), ← coeffStop_mod_two_pow hk n]
    exact ⟨fun b => hall (evalLSB b), fun b => hall (evalMSB b)⟩
  have hL5 := hL_of 5 (by decide) coeffRes5 (fun r hr =>
    of_decide_eq_true (by simpa using (allPow2_eq_true_iff 5 0 _).mp coeffRes5_exact r hr))
  have hL7 := hL_of 7 (by decide) coeffRes7 (fun r hr =>
    of_decide_eq_true (by simpa using (allPow2_eq_true_iff 7 0 _).mp coeffRes7_exact r hr))
  have hL8 := hL_of 8 (by decide) coeffRes8 (fun r hr =>
    of_decide_eq_true (by simpa using (allPow2_eq_true_iff 8 0 _).mp coeffRes8_exact r hr))
  have hL10 := hL_of 10 (by decide) coeffRes10 coeffRes10_exact
  have h5l : HasExactMinDFA (coeffStopLangLSB 5) 9 := by
    refine lsb_exact_min_dfa_of_cert (by decide) (by decide) coeffRes5.elem _ hL5.1
      repsLSB5 treeLSB5 qaccLSB5 qd0LSB5 qd1LSB5 cert_k5_lsb_ok.1 cert_k5_lsb_ok.2.1 ?_
    rintro ⟨s, r⟩ (⟨hs, hr⟩ | ⟨rfl, hr⟩)
    · exact checkAllLSBPre_sound cert_k5_lsb_ok.2.2.1 s hs r hr
    · interval_cases r
      · exact cert_k5_lsb_ok.2.2.2.1
      · exact cert_k5_lsb_ok.2.2.2.2
  have h5m : HasExactMinDFA (coeffStopLangMSB 5) 10 :=
    msb_exact_min_dfa_of_cert (by decide) coeffRes5.elem _ hL5.2
      repsMSB5 treeMSB5 qaccMSB5 qd0MSB5 qd1MSB5 cert_k5_msb_ok.1 cert_k5_msb_ok.2.1
      (fun r hr => by simpa using (allPow2_eq_true_iff 5 0 _).mp cert_k5_msb_ok.2.2 r hr)
  have h7l : HasExactMinDFA (coeffStopLangLSB 7) 12 := by
    refine lsb_exact_min_dfa_of_cert (by decide) (by decide) coeffRes7.elem _ hL7.1
      repsLSB7 treeLSB7 qaccLSB7 qd0LSB7 qd1LSB7 cert_k7_lsb_ok.1 cert_k7_lsb_ok.2.1 ?_
    rintro ⟨s, r⟩ (⟨hs, hr⟩ | ⟨rfl, hr⟩)
    · exact checkAllLSBPre_sound cert_k7_lsb_ok.2.2.1 s hs r hr
    · interval_cases r
      · exact cert_k7_lsb_ok.2.2.2.1
      · exact cert_k7_lsb_ok.2.2.2.2
  have h7m : HasExactMinDFA (coeffStopLangMSB 7) 18 :=
    msb_exact_min_dfa_of_cert (by decide) coeffRes7.elem _ hL7.2
      repsMSB7 treeMSB7 qaccMSB7 qd0MSB7 qd1MSB7 cert_k7_msb_ok.1 cert_k7_msb_ok.2.1
      (fun r hr => by simpa using (allPow2_eq_true_iff 7 0 _).mp cert_k7_msb_ok.2.2 r hr)
  have h8l : HasExactMinDFA (coeffStopLangLSB 8) 20 := by
    refine lsb_exact_min_dfa_of_cert (by decide) (by decide) coeffRes8.elem _ hL8.1
      repsLSB8 treeLSB8 qaccLSB8 qd0LSB8 qd1LSB8 cert_k8_lsb_ok.1 cert_k8_lsb_ok.2.1 ?_
    rintro ⟨s, r⟩ (⟨hs, hr⟩ | ⟨rfl, hr⟩)
    · exact checkAllLSBPre_sound cert_k8_lsb_ok.2.2.1 s hs r hr
    · interval_cases r
      · exact cert_k8_lsb_ok.2.2.2.1
      · exact cert_k8_lsb_ok.2.2.2.2
  have h8m : HasExactMinDFA (coeffStopLangMSB 8) 37 :=
    msb_exact_min_dfa_of_cert (by decide) coeffRes8.elem _ hL8.2
      repsMSB8 treeMSB8 qaccMSB8 qd0MSB8 qd1MSB8 cert_k8_msb_ok.1 cert_k8_msb_ok.2.1
      (fun r hr => by simpa using (allPow2_eq_true_iff 8 0 _).mp cert_k8_msb_ok.2.2 r hr)
  have h10l : HasExactMinDFA (coeffStopLangLSB 10) 33 := by
    refine lsb_exact_min_dfa_of_cert (by decide) (by decide) coeffRes10.elem _ hL10.1
      repsLSB10 treeLSB10 qaccLSB10 qd0LSB10 qd1LSB10 cert_k10_lsb_meta.1 cert_k10_lsb_meta.2.1 ?_
    rintro ⟨s, r⟩ (⟨hs, hr⟩ | ⟨rfl, hr⟩)
    · by_cases hs8 : s < 8
      · exact checkAllLSBPre_sound cert_k10_lsb_meta.2.2.1 s hs8 r hr
      · by_cases hs9 : s = 8
        · subst hs9
          simpa using (allPow2_eq_true_iff 8 0 _).mp cert_k10_lsb_s8 r hr
        · have hs9' : s = 9 := by omega
          subst hs9'
          dsimp only at hr
          by_cases hr256 : r < 256
          · simpa using (allPow2_eq_true_iff 8 0 _).mp cert_k10_lsb_s9_0 r hr256
          · have h := (allPow2_eq_true_iff 8 256 _).mp cert_k10_lsb_s9_1 (r - 256) (by omega)
            simpa [show 256 + (r - 256) = r by omega] using h
    · interval_cases r
      · exact cert_k10_lsb_meta.2.2.2.1
      · exact cert_k10_lsb_meta.2.2.2.2
  have h10m : HasExactMinDFA (coeffStopLangMSB 10) 83 := by
    refine msb_exact_min_dfa_of_cert (by decide) coeffRes10.elem _ hL10.2
      repsMSB10 treeMSB10 qaccMSB10 qd0MSB10 qd1MSB10 cert_k10_msb_meta.1 cert_k10_msb_meta.2 ?_
    intro r hr
    by_cases h0 : r < 256
    · simpa using (allPow2_eq_true_iff 8 0 _).mp cert_k10_msb_0 r h0
    · by_cases h1 : r < 512
      · have h := (allPow2_eq_true_iff 8 256 _).mp cert_k10_msb_1 (r - 256) (by omega)
        simpa [show 256 + (r - 256) = r by omega] using h
      · by_cases h2 : r < 768
        · have h := (allPow2_eq_true_iff 8 512 _).mp cert_k10_msb_2 (r - 512) (by omega)
          simpa [show 512 + (r - 512) = r by omega] using h
        · have h := (allPow2_eq_true_iff 8 768 _).mp cert_k10_msb_3 (r - 768) (by omega)
          simpa [show 768 + (r - 768) = r by omega] using h
  exact ⟨h5l, h5m, h7l, h7m, h8l, h8m, h10l, h10m⟩

/-- **Complete Exact Minimal LSB & MSB DFA Table for `L_k^{coeff}` (`k = 1..11`)**:
- LSB-first: `3, 4, 1, 6, 9, 1, 12, 20, 1, 33, 1`;
- MSB-first: `2, 3, 1, 5, 10, 1, 18, 37, 1, 83, 1`. -/
theorem coeffStop_minimal_dfa_table_1_to_11 :
    HasExactMinDFA (coeffStopLangLSB 1) 3 ∧ HasExactMinDFA (coeffStopLangMSB 1) 2 ∧
    HasExactMinDFA (coeffStopLangLSB 2) 4 ∧ HasExactMinDFA (coeffStopLangMSB 2) 3 ∧
    HasExactMinDFA (coeffStopLangLSB 3) 1 ∧ HasExactMinDFA (coeffStopLangMSB 3) 1 ∧
    HasExactMinDFA (coeffStopLangLSB 4) 6 ∧ HasExactMinDFA (coeffStopLangMSB 4) 5 ∧
    HasExactMinDFA (coeffStopLangLSB 5) 9 ∧ HasExactMinDFA (coeffStopLangMSB 5) 10 ∧
    HasExactMinDFA (coeffStopLangLSB 6) 1 ∧ HasExactMinDFA (coeffStopLangMSB 6) 1 ∧
    HasExactMinDFA (coeffStopLangLSB 7) 12 ∧ HasExactMinDFA (coeffStopLangMSB 7) 18 ∧
    HasExactMinDFA (coeffStopLangLSB 8) 20 ∧ HasExactMinDFA (coeffStopLangMSB 8) 37 ∧
    HasExactMinDFA (coeffStopLangLSB 9) 1 ∧ HasExactMinDFA (coeffStopLangMSB 9) 1 ∧
    HasExactMinDFA (coeffStopLangLSB 10) 33 ∧ HasExactMinDFA (coeffStopLangMSB 10) 83 ∧
    HasExactMinDFA (coeffStopLangLSB 11) 1 ∧ HasExactMinDFA (coeffStopLangMSB 11) 1 := by
  have hs := coeffStop_singleton_k_1_2_4
  have he := coeffStop_empty_k_3_6_9_11
  have hc := coeffStop_certified_k_5_7_8_10
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    he.2.1, he.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2,
    hc.1, hc.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2,
    he.2.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.2⟩

end CoeffStoppingTimeDFA

/-!
## Part 5 — Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`collatz_mealy_transducers_and_automata_master`)**:
bundles all 4 unconditional automata-theoretic pillars for Collatz and odd-affine transducers:
1. Universal exact minimal state count `= M` and universal exact minimal synchronizing-word
   length `= Nat.clog 2 M = ⌈log_2 M⌉` for `g_{M, c}(n) = M n + c` (`M ≥ 1`, `0 ≤ c < M`),
   certified at `M ∈ {3, 5, 7, 9, 27} → (2, 3, 3, 4, 5)`;
2. Exact LSB-first `2^k T^k` Mealy transducer with `2^k - 1 + (3^(k+1) - 1)/2` reachable states,
   universal `k ≥ 4` prefix-tree coalescence (`T^3(8m + 4) = T^3(8m + 5) = 3m + 2`), universal
   quotient minimality, and certified exact minimal counts `5, 16, 47, 135, 390` for `k = 1..5`;
3. Universal exact minimal DFA theorem for EVERY parity cylinder `C_w` (`k ≥ 1`, `w : Fin k → Bool`):
   EXACTLY `k + 2` states (LSB-first) and EXACTLY `k + 1` states (MSB-first KMP automaton);
4. Universal dyadic-interval empty-class obstruction (`k ∈ {3, 6, 9, 11} → ∅`, `1` state) and
   complete certified minimal LSB (`3, 4, 1, 6, 9, 1, 12, 20, 1, 33, 1`) & MSB
   (`2, 3, 1, 5, 10, 1, 18, 37, 1, 83, 1`) DFA table for `L_k^{coeff}` (`k = 1..11`). -/
theorem collatz_mealy_transducers_and_automata_master :
    -- (1) Universal odd-affine carry Mealy minimality & exact synchronizing length
    (∀ (M : ℕ) (hM : 0 < M) (c : Fin M),
      Fintype.card (Fin M) = M ∧
      (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
        (∀ w : List Bool,
          mealyOut δ out q₀ w = mealyOut (affCarryDelta M hM) (affCarryOut M) c w) →
        M ≤ Fintype.card Q) ∧
      IsSyncWord (affCarryDelta M hM) (List.replicate (Nat.clog 2 M) false) ∧
      (∀ w : List Bool, IsSyncWord (affCarryDelta M hM) w → Nat.clog 2 M ≤ w.length)) ∧
    (Nat.clog 2 3 = 2 ∧ Nat.clog 2 5 = 3 ∧ Nat.clog 2 7 = 3 ∧
      Nat.clog 2 9 = 4 ∧ Nat.clog 2 27 = 5) ∧
    -- (2) Exact 2^k T^k Mealy transducer, k >= 4 coalescence, & k = 1..5 exact minimal counts
    (∀ k : ℕ, Fintype.card (CollatzTkState k) = (2 ^ k - 1) + (3 ^ (k + 1) - 1) / 2) ∧
    (∀ m : ℕ, compIter 3 (8 * m + 4) = 3 * m + 2 ∧ compIter 3 (8 * m + 5) = 3 * m + 2) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k),
      (∃ (Q : Type) (_ : Fintype Q) (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
        Fintype.card Q = collatzTkMinStateCount k ∧
        ∀ w : List Bool,
          mealyOut δ out q₀ w =
            mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkInit hk) w) ∧
      (∀ (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → Bool → Q) (out : Q → Bool → Bool),
        (∀ w : List Bool,
          mealyOut δ out q₀ w =
            mealyOut (collatzTkDelta k) (collatzTkOut k) (collatzTkInit hk) w) →
        collatzTkMinStateCount k ≤ Fintype.card Q)) ∧
    (collatzTkMinStateCount 1 = 5 ∧ collatzTkMinStateCount 2 = 16 ∧
      collatzTkMinStateCount 3 = 47 ∧ collatzTkMinStateCount 4 = 135 ∧
      collatzTkMinStateCount 5 = 390) ∧
    -- (3) Universal exact minimal LSB (k + 2) & MSB (k + 1) DFAs for ALL parity cylinders C_w
    (∀ (k : ℕ) (_hk : 1 ≤ k) (w : Fin k → Bool),
      HasExactMinDFA (parityCylinderLangLSB k w) (k + 2) ∧
      HasExactMinDFA (parityCylinderLangMSB k w) (k + 1)) ∧
    -- (4) Complete L_k^{coeff} minimal LSB & MSB DFA table for k = 1..11 (incl. empty k=3,6,9,11)
    (HasExactMinDFA (coeffStopLangLSB 1) 3 ∧ HasExactMinDFA (coeffStopLangMSB 1) 2 ∧
     HasExactMinDFA (coeffStopLangLSB 2) 4 ∧ HasExactMinDFA (coeffStopLangMSB 2) 3 ∧
     HasExactMinDFA (coeffStopLangLSB 3) 1 ∧ HasExactMinDFA (coeffStopLangMSB 3) 1 ∧
     HasExactMinDFA (coeffStopLangLSB 4) 6 ∧ HasExactMinDFA (coeffStopLangMSB 4) 5 ∧
     HasExactMinDFA (coeffStopLangLSB 5) 9 ∧ HasExactMinDFA (coeffStopLangMSB 5) 10 ∧
     HasExactMinDFA (coeffStopLangLSB 6) 1 ∧ HasExactMinDFA (coeffStopLangMSB 6) 1 ∧
     HasExactMinDFA (coeffStopLangLSB 7) 12 ∧ HasExactMinDFA (coeffStopLangMSB 7) 18 ∧
     HasExactMinDFA (coeffStopLangLSB 8) 20 ∧ HasExactMinDFA (coeffStopLangMSB 8) 37 ∧
     HasExactMinDFA (coeffStopLangLSB 9) 1 ∧ HasExactMinDFA (coeffStopLangMSB 9) 1 ∧
     HasExactMinDFA (coeffStopLangLSB 10) 33 ∧ HasExactMinDFA (coeffStopLangMSB 10) 83 ∧
     HasExactMinDFA (coeffStopLangLSB 11) 1 ∧ HasExactMinDFA (coeffStopLangMSB 11) 1) := by
  refine ⟨fun M hM c => ?_, affCarry_certified_examples, collatzTkState_card,
    fun m => ⟨(compIter_three_coalesce_4_5 m).1, (compIter_three_coalesce_4_5 m).2.1⟩,
    fun k hk => collatzTk_quotient_exact_minimal hk, collatzTkMinStateCount_1_to_5,
    fun k hk w => ⟨parityCylinder_lsb_exact_minimal_dfa hk w,
      parityCylinder_msb_exact_minimal_dfa hk w⟩,
    coeffStop_minimal_dfa_table_1_to_11⟩
  have hm := affCarry_minimal_state_count hM c
  have hs := affCarry_exact_min_sync_length hM
  exact ⟨hm.1, hm.2, hs.1, hs.2⟩

end MasterCapstone

end CollatzMealyTransducersAndAutomata
