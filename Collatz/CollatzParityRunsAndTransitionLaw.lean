module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Density
public import Collatz.CollatzArcsineLaw
public import Collatz.CollatzCLT
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzLocalTimeAndSignChanges
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzRenewalAndInspectionParadox
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Collatz Parity Runs (Wald–Wolfowitz), Digram Transition Laws, Eulerian Flow, & 2D Asymptotic Independence

This module establishes the complete unconditional combinatorial, spectral, and analytic theory of
parity runs, digram transitions `(N_{00}, N_{01}, N_{10}, N_{11})`, Eulerian cycle closure, and
2D uncorrelated-yet-dependent Gaussian limits for compressed Collatz parity words — all the way
through `4.82×` past Terras (`0 ≤ c < 2 / log(4/3)`):

1. **Part 1 — Deterministic Eulerian Flow Conservation & Cycle Multiplicity Bridge**:
   - Exact universal identities for every `k ≥ 2` and `w : Fin k → Bool` (and Collatz `compParityVec k n`):
     `N_{00} + N_{01} + N_{10} + N_{11} = k - 1`, `N_{01} + N_{10} = Sw_k`,
     Eulerian flow conservation `(N_{01} : ℤ) - (N_{10} : ℤ) = w_{k-1} - w_0 ∈ {-1, 0, +1}`,
     vertex-degree balance `2 O_k = Sw_k + 2 N_{11} + w_0 + w_{k-1}`,
     `(N_{11} : ℤ) - (N_{00} : ℤ) = 2 O_k - k - (w_0 + w_{k-1} - 1)`,
     and exact periodic-orbit Eulerian closure `N_{01}^{cyc} = N_{10}^{cyc}` for every `compIter p n = n`.
2. **Part 2 — Exact Finite-`k` Combinatorial Laws (`Sw_k ~ Bin(k - 1, 1/2)`, Wald–Wolfowitz, Zero-Covariance Yet Strict Dependence)**:
   - Explicit XOR-difference bijection proving `Sw_k ~ Binomial(k - 1, 1/2)` and `Runs_k - 1 ~ Binomial(k - 1, 1/2)`.
   - Exact Wald–Wolfowitz joint PMF of `(O_k, Runs_k)` for both even runs `2m` and odd runs `2m + 1`.
   - Exact zero covariance `Cov(O_k, Sw_k) = 0` for all `k ≥ 1`, paired with strict finite-`k` dependence for all `k ≥ 2`.
3. **Part 3 — Exact `4 × 4` Digram Transition-Count Covariance Matrix, `2 × 2` Bivariate MGF, & 2D Asymptotic Gaussian Independence**:
   - Exact closed-form expectations `(k - 1) / 4` and ALL 16 entries of the `4 × 4` covariance matrix of `(N_{00}, N_{01}, N_{10}, N_{11})`:
     `5×` variance amplification `Var(N_{11}) / Var(N_{01}) = (5k - 7) / (k + 1) → 5`,
     perfect `+1` Eulerian lock-step `Corr(N_{01}, N_{10}) = (k - 3) / (k + 1) → +1`,
     `-3/5` anti-correlation `Corr(N_{00}, N_{11}) → -3/5`, and `-1/√5` cross-correlation `Corr(N_{00}, N_{01}) → -1/√5`.
   - Exact `2 × 2` transfer-matrix bivariate MGF `M_k(u, v)` proving 2D asymptotic Gaussian independence
     `𝔼[exp(t_1 Z_O + t_2 Z_{Sw})] → exp((t_1^2 + t_2^2) / 2)`, rank-2 singular 4D digram joint MGF limit,
     and exact 2D product-rectangle CDF factorization `ℙ(Z_O ≤ x ∧ Z_{Runs} ≤ y) → Φ(x) Φ(y)`.
4. **Part 4 — Zero-Error `mod 2^k` Realization & Unconditional `4.82×`-Past-Terras Transport on `[1, X]`**:
   - Exact zero-error `mod 2^k` realization on `compParityVec k n` for all laws in Parts 2–3.
   - Unconditional transport to `[1, X]` at fixed `k`, sharp full-Terras (`0 < c < 1 / log 2`),
     AND full `4.82×`-past-Terras (`0 < c < 2 / log(4/3)`) shifted window `compParityVec d (compIter ⌊c log X⌋₊ n)`
     via committed `CollatzMultiBlockTV`: shifted-window Runs CLT, 2D asymptotic independence (rectangle CDF &
     windowed MGF), `HasNatDensityOne` & in-probability digram LLN, and empirical `4 × 4` digram covariance /
     `5×` amplification / `+1` lock-step / `-3/5` anti-correlation limits.
5. **Part 5 — Master Capstone (`collatz_parity_runs_and_transition_law_master`)**.
-/

@[expose] public section

namespace CollatzParityRunsAndTransitionLaw

open scoped Matrix

/-! ## Part 1: Deterministic Eulerian Flow Conservation & Cycle Multiplicity Bridge -/

section DeterministicEulerianFlow

/-- Indicator integer value `boolInt b ∈ {0, 1}` (`1` for `true`, `0` for `false`). -/
def boolInt (b : Bool) : ℤ := if b then 1 else 0

/-- Odd-bit count `O_k(w) = #{i < k : w i = true}` of a `k`-bit parity word. -/
def wordOddCount {k : ℕ} (w : Fin k → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => w i = true)).card

/-- Digram transition count `N_{ab}(w) = #{i < k - 1 : w i = a ∧ w (i + 1) = b}`. -/
def wordDigramCount {k : ℕ} (a b : Bool) (w : Fin k → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (k - 1))).filter
    (fun i => w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b)).card

/-- Adjacent parity-switch count `Sw_k(w) = #{i < k - 1 : w i ≠ w (i + 1)}`. -/
def wordSwitchCount {k : ℕ} (w : Fin k → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (k - 1))).filter
    (fun i => w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩)).card

/-- Run count `Runs_k(w) = 1 + Sw_k(w)` (and `0` when `k = 0`). -/
def wordRunCount {k : ℕ} (w : Fin k → Bool) : ℕ :=
  if k = 0 then 0 else 1 + wordSwitchCount w

/-- Circular (periodic) digram transition count `N_{ab}^{cyc}(w)` on `Fin p` (`p ≥ 1`). -/
def cycDigramCount {p : ℕ} (hp : 1 ≤ p) (a b : Bool) (w : Fin p → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter
    (fun i => w i = a ∧ w ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩ = b)).card

/-- Concrete Collatz parity-prefix odd count (`= compOddCount k n`). -/
def collatzOddCount (k n : ℕ) : ℕ := wordOddCount (compParityVec k n)

/-- Concrete Collatz parity-prefix switch count `Sw_k(n)`. -/
def collatzSwitchCount (k n : ℕ) : ℕ := wordSwitchCount (compParityVec k n)

/-- Concrete Collatz parity-prefix run count `Runs_k(n)`. -/
def collatzRunCount (k n : ℕ) : ℕ := wordRunCount (compParityVec k n)

/-- Concrete Collatz parity-prefix digram transition count `N_{ab}(k, n)`. -/
def collatzDigramCount (a b : Bool) (k n : ℕ) : ℕ := wordDigramCount a b (compParityVec k n)

theorem collatzOddCount_eq_compOddCount (k n : ℕ) :
    collatzOddCount k n = compOddCount k n := by
  unfold collatzOddCount wordOddCount
  exact (compOddCount_eq_card_true k n).symm

/-- Exact partition of all `k - 1` adjacent digrams into `(00, 01, 10, 11)`:
`N_{00}(w) + N_{01}(w) + N_{10}(w) + N_{11}(w) = k - 1` for EVERY `k : ℕ` and `w : Fin k → Bool`. -/
theorem wordDigram_sum_eq {k : ℕ} (w : Fin k → Bool) :
    wordDigramCount false false w + wordDigramCount false true w +
      wordDigramCount true false w + wordDigramCount true true w = k - 1 := by
  unfold wordDigramCount
  let S (a b : Bool) : Finset (Fin (k - 1)) :=
    (Finset.univ : Finset (Fin (k - 1))).filter
      (fun i => w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b)
  have hdisj : ∀ a₁ b₁ a₂ b₂ : Bool, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (S a₁ b₁) (S a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    apply hne; exact Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2)
  have hunion : S false false ∪ S false true ∪ S true false ∪ S true true = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
    cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> simp
  have hcard : (S false false ∪ S false true ∪ S true false ∪ S true true).card = k - 1 := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hd1 : Disjoint (S false false) (S false true) := hdisj _ _ _ _ (by decide)
  have hd2 : Disjoint (S false false ∪ S false true) (S true false) :=
    Finset.disjoint_union_left.mpr ⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩
  have hd3 : Disjoint (S false false ∪ S false true ∪ S true false) (S true true) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩, hdisj _ _ _ _ (by decide)⟩
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1] at hcard
  exact hcard

/-- Exact switch-digram identity `Sw_k(w) = N_{01}(w) + N_{10}(w)`. -/
theorem wordSwitchCount_eq_N01_add_N10 {k : ℕ} (w : Fin k → Bool) :
    wordSwitchCount w = wordDigramCount false true w + wordDigramCount true false w := by
  unfold wordSwitchCount wordDigramCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide
  · rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'.1] at h2'; exact Bool.false_ne_true h2'.1

private theorem sum_boolInt_eq_wordOddCount {k : ℕ} (w : Fin k → Bool) :
    ∑ i : Fin k, boolInt (w i) = (wordOddCount w : ℤ) := by
  unfold wordOddCount boolInt
  rw [Finset.sum_boole]

private theorem sum_range_sub_telescope (m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range m, (f (i + 1) - f i) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Theorem 1.1 (`word_eulerian_flow_conservation`) — Exact Eulerian Flow Conservation**:
For EVERY `k ≥ 2` and EVERY `w : Fin k → Bool`:
`(N_{01}(w) : ℤ) - (N_{10}(w) : ℤ) = boolInt (w ⟨k - 1, _⟩) - boolInt (w ⟨0, _⟩)`,
and consequently `|(N_{01}(w) : ℤ) - (N_{10}(w) : ℤ)| ≤ 1`! -/
theorem word_eulerian_flow_conservation {k : ℕ} (hk : 2 ≤ k) (w : Fin k → Bool) :
    (wordDigramCount false true w : ℤ) - (wordDigramCount true false w : ℤ) =
      boolInt (w ⟨k - 1, by omega⟩) - boolInt (w ⟨0, by omega⟩) := by
  have hsum_step : ∑ i : Fin (k - 1),
      (boolInt (w ⟨i.val + 1, by omega⟩) - boolInt (w ⟨i.val, by omega⟩)) =
      (wordDigramCount false true w : ℤ) - (wordDigramCount true false w : ℤ) := by
    have hpt : ∀ i : Fin (k - 1),
        boolInt (w ⟨i.val + 1, by omega⟩) - boolInt (w ⟨i.val, by omega⟩) =
        (if w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true then (1 : ℤ) else 0) -
        (if w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false then (1 : ℤ) else 0) := by
      intro i; unfold boolInt
      cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]
    rfl
  rw [← hsum_step]
  let f : ℕ → ℤ := fun j => if hj : j < k then boolInt (w ⟨j, hj⟩) else 0
  have hfin_eq : ∑ i : Fin (k - 1),
      (boolInt (w ⟨i.val + 1, by omega⟩) - boolInt (w ⟨i.val, by omega⟩)) =
      ∑ j ∈ Finset.range (k - 1), (f (j + 1) - f j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j) (k - 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, show i.val + 1 < k by omega, show i.val < k by omega, ↓reduceDIte]
  rw [hfin_eq, sum_range_sub_telescope]
  simp only [f, show k - 1 < k by omega, show 0 < k by omega, ↓reduceDIte]

theorem word_eulerian_abs_diff_le_one {k : ℕ} (hk : 2 ≤ k) (w : Fin k → Bool) :
    |(wordDigramCount false true w : ℤ) - (wordDigramCount true false w : ℤ)| ≤ 1 := by
  rw [word_eulerian_flow_conservation hk w]
  unfold boolInt
  cases w ⟨k - 1, by omega⟩ <;> cases w ⟨0, by omega⟩ <;> decide

/-- **Theorem 1.2 (`word_vertex_degree_balance`) — Exact Vertex-Degree Balance & `N_{11} - N_{00}` Identity**:
For EVERY `k ≥ 2` and EVERY `w : Fin k → Bool`:
1. `2 * O_k(w) = Sw_k(w) + 2 * N_{11}(w) + w_0 + w_{k - 1}`,
2. `(N_{11}(w) : ℤ) - (N_{00}(w) : ℤ) = 2 * O_k(w) - k - (w_0 + w_{k - 1} - 1)`! -/
theorem word_vertex_degree_balance {k : ℕ} (hk : 2 ≤ k) (w : Fin k → Bool) :
    2 * (wordOddCount w : ℤ) =
      (wordSwitchCount w : ℤ) + 2 * (wordDigramCount true true w : ℤ) +
        boolInt (w ⟨0, by omega⟩) + boolInt (w ⟨k - 1, by omega⟩) ∧
    (wordDigramCount true true w : ℤ) - (wordDigramCount false false w : ℤ) =
      2 * (wordOddCount w : ℤ) - (k : ℤ) -
        (boolInt (w ⟨0, by omega⟩) + boolInt (w ⟨k - 1, by omega⟩) - 1) := by
  have hsum_deg : ∑ i : Fin (k - 1),
      (boolInt (w ⟨i.val, by omega⟩) + boolInt (w ⟨i.val + 1, by omega⟩)) =
      (wordSwitchCount w : ℤ) + 2 * (wordDigramCount true true w : ℤ) := by
    have hpt : ∀ i : Fin (k - 1),
        boolInt (w ⟨i.val, by omega⟩) + boolInt (w ⟨i.val + 1, by omega⟩) =
        (if w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ then (1 : ℤ) else 0) +
        2 * (if w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = true then (1 : ℤ) else 0) := by
      intro i; unfold boolInt
      cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    rfl
  have hsum_twoO : ∑ i : Fin (k - 1),
      (boolInt (w ⟨i.val, by omega⟩) + boolInt (w ⟨i.val + 1, by omega⟩)) +
      boolInt (w ⟨0, by omega⟩) + boolInt (w ⟨k - 1, by omega⟩) =
      2 * (wordOddCount w : ℤ) := by
    rw [Finset.sum_add_distrib]
    have hL : ∑ i : Fin (k - 1), boolInt (w ⟨i.val, by omega⟩) + boolInt (w ⟨k - 1, by omega⟩) =
        (wordOddCount w : ℤ) := by
      rw [← sum_boolInt_eq_wordOddCount w]
      let g : ℕ → ℤ := fun j => if hj : j < k then boolInt (w ⟨j, hj⟩) else 0
      have h1 : ∑ i : Fin k, boolInt (w i) = ∑ j ∈ Finset.range k, g j := by
        rw [← Fin.sum_univ_eq_sum_range g k]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, i.isLt, ↓reduceDIte]
      have h2 : ∑ i : Fin (k - 1), boolInt (w ⟨i.val, by omega⟩) = ∑ j ∈ Finset.range (k - 1), g j := by
        rw [← Fin.sum_univ_eq_sum_range g (k - 1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, show i.val < k by omega, ↓reduceDIte]
      have h3 : ∑ j ∈ Finset.range k, g j = ∑ j ∈ Finset.range (k - 1), g j + g (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ g (k - 1)
      rw [h1, h2, h3]
      simp only [g, show k - 1 < k by omega, ↓reduceDIte]
    have hR : ∑ i : Fin (k - 1), boolInt (w ⟨i.val + 1, by omega⟩) + boolInt (w ⟨0, by omega⟩) =
        (wordOddCount w : ℤ) := by
      rw [← sum_boolInt_eq_wordOddCount w]
      let g : ℕ → ℤ := fun j => if hj : j < k then boolInt (w ⟨j, hj⟩) else 0
      have h1 : ∑ i : Fin k, boolInt (w i) = ∑ j ∈ Finset.range k, g j := by
        rw [← Fin.sum_univ_eq_sum_range g k]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, i.isLt, ↓reduceDIte]
      have h2 : ∑ i : Fin (k - 1), boolInt (w ⟨i.val + 1, by omega⟩) =
          ∑ j ∈ Finset.range (k - 1), g (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => g (j + 1)) (k - 1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, show i.val + 1 < k by omega, ↓reduceDIte]
      have h3 : ∑ j ∈ Finset.range k, g j = ∑ j ∈ Finset.range (k - 1), g (j + 1) + g 0 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ' g (k - 1)
      rw [h1, h2, h3]
      simp only [g, show 0 < k by omega, ↓reduceDIte]
    linarith only [hL, hR]
  have hbal : 2 * (wordOddCount w : ℤ) =
      (wordSwitchCount w : ℤ) + 2 * (wordDigramCount true true w : ℤ) +
        boolInt (w ⟨0, by omega⟩) + boolInt (w ⟨k - 1, by omega⟩) := by
    linarith only [hsum_deg, hsum_twoO]
  refine ⟨hbal, ?_⟩
  have htotZ : (wordDigramCount false false w : ℤ) + (wordSwitchCount w : ℤ) +
      (wordDigramCount true true w : ℤ) = (k : ℤ) - 1 := by
    have h1 := wordDigram_sum_eq w
    have h2 := wordSwitchCount_eq_N01_add_N10 w
    omega
  linarith only [hbal, htotZ]

/-- Concrete Collatz specialization of Eulerian flow conservation & vertex-degree balance
for EVERY `n : ℕ` and EVERY `k ≥ 2`. -/
theorem collatz_eulerian_flow_and_degree_balance {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    collatzDigramCount false false k n + collatzDigramCount false true k n +
      collatzDigramCount true false k n + collatzDigramCount true true k n = k - 1 ∧
    collatzSwitchCount k n = collatzDigramCount false true k n + collatzDigramCount true false k n ∧
    |(collatzDigramCount false true k n : ℤ) - (collatzDigramCount true false k n : ℤ)| ≤ 1 ∧
    2 * (compOddCount k n : ℤ) =
      (collatzSwitchCount k n : ℤ) + 2 * (collatzDigramCount true true k n : ℤ) +
        boolInt (compParityVec k n ⟨0, by omega⟩) + boolInt (compParityVec k n ⟨k - 1, by omega⟩) := by
  refine ⟨wordDigram_sum_eq _, wordSwitchCount_eq_N01_add_N10 _,
    word_eulerian_abs_diff_le_one hk _, ?_⟩
  rw [← collatzOddCount_eq_compOddCount]
  exact (word_vertex_degree_balance hk (compParityVec k n)).1

/-- **Theorem 1.3 (`periodic_orbit_eulerian_closure`) — Exact Periodic-Orbit Eulerian Closure**:
For EVERY Collatz periodic orbit `compIter p n = n` (`p ≥ 1`), the circular transition counts
of `compParityVec p n` satisfy:
1. `N_{01}^{cyc} = N_{10}^{cyc}` IDENTICALLY (exact ascending/descending block count `m`),
2. `(N_{11}^{cyc} : ℤ) - (N_{00}^{cyc} : ℤ) = 2 * compOddCount p n - p`,
3. On the `(p + 1)`-step closed prefix, `collatzDigramCount false true (p + 1) n = collatzDigramCount true false (p + 1) n`! -/
theorem periodic_orbit_eulerian_closure {p n : ℕ} (hp : 1 ≤ p) (hper : compIter p n = n) :
    cycDigramCount hp false true (compParityVec p n) =
      cycDigramCount hp true false (compParityVec p n) ∧
    (cycDigramCount hp true true (compParityVec p n) : ℤ) -
      (cycDigramCount hp false false (compParityVec p n) : ℤ) =
      2 * (compOddCount p n : ℤ) - (p : ℤ) ∧
    collatzDigramCount false true (p + 1) n = collatzDigramCount true false (p + 1) n := by
  have hcyc_eq_p1 : ∀ a b : Bool,
      cycDigramCount hp a b (compParityVec p n) = collatzDigramCount a b (p + 1) n := by
    intro a b
    unfold cycDigramCount collatzDigramCount wordDigramCount
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      unfold compParityVec at h2 ⊢
      have hi_eq : (compIter ((i.val + 1) % p) n % 2 = 1) ↔ (compIter (i.val + 1) n % 2 = 1) := by
        by_cases hlt : i.val + 1 < p
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : i.val + 1 = p := by have := i.isLt; omega
          rw [heq, Nat.mod_self, compIter_zero, hper]
      simpa [decide_eq_decide, hi_eq] using h2
    · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg Fin.val hEq)
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, Fin.ext rfl⟩
      unfold compParityVec at h2 ⊢
      have hi_eq : (compIter ((j.val + 1) % p) n % 2 = 1) ↔ (compIter (j.val + 1) n % 2 = 1) := by
        by_cases hlt : j.val + 1 < p
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : j.val + 1 = p := by have := j.isLt; omega
          rw [heq, Nat.mod_self, compIter_zero, hper]
      simpa [decide_eq_decide, hi_eq] using h2
  have hbit_eq : compParityVec (p + 1) n ⟨p, by omega⟩ = compParityVec (p + 1) n ⟨0, by omega⟩ := by
    simp only [compParityVec, compIter_zero, hper]; rfl
  have hflow := word_eulerian_flow_conservation (show 2 ≤ p + 1 by omega) (compParityVec (p + 1) n)
  simp only [Nat.add_sub_cancel] at hflow
  rw [hbit_eq, sub_self] at hflow
  have h01_10 : collatzDigramCount false true (p + 1) n = collatzDigramCount true false (p + 1) n := by
    unfold collatzDigramCount; omega
  have hcyc01_10 : cycDigramCount hp false true (compParityVec p n) =
      cycDigramCount hp true false (compParityVec p n) := by
    rw [hcyc_eq_p1, hcyc_eq_p1]; exact h01_10
  have hbal := (word_vertex_degree_balance (show 2 ≤ p + 1 by omega) (compParityVec (p + 1) n)).2
  simp only [Nat.add_sub_cancel] at hbal
  rw [hbit_eq] at hbal
  have hO_p1 : (wordOddCount (compParityVec (p + 1) n) : ℤ) =
      (compOddCount p n : ℤ) + boolInt (compParityVec (p + 1) n ⟨0, by omega⟩) := by
    rw [← collatzOddCount_eq_compOddCount, show collatzOddCount p n = wordOddCount (compParityVec p n) from rfl]
    rw [← sum_boolInt_eq_wordOddCount, ← sum_boolInt_eq_wordOddCount, Fin.sum_univ_castSucc]
    have hpre : ∀ i : Fin p, compParityVec (p + 1) n i.castSucc = compParityVec p n i := fun i => rfl
    simp_rw [hpre]
    have hlast : compParityVec (p + 1) n (Fin.last p) = compParityVec (p + 1) n ⟨0, by omega⟩ := hbit_eq
    rw [hlast]
  refine ⟨hcyc01_10, ?_, h01_10⟩
  rw [hcyc_eq_p1, hcyc_eq_p1]
  unfold collatzDigramCount
  push_cast at hbal
  linarith only [hbal, hO_p1]

end DeterministicEulerianFlow

/-! ## Part 2: Exact Finite-`k` Combinatorial Laws (`Sw_k ~ Bin(k - 1, 1/2)`, Wald–Wolfowitz, Zero-Covariance Yet Strict Dependence) -/

section CombinatorialLaws

private theorem ssrwProb_eq_card_div_pr {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    ssrwProb N P = (((Finset.univ : Finset (Fin N → Bool)).filter P).card : ℝ) / (2 : ℝ) ^ N := by
  unfold ssrwProb; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Recursive helper computing prefix XOR from initial bit `b₀` and `k` XOR differences `d`. -/
def xorPrefixAux {k : ℕ} (b₀ : Bool) (d : Fin k → Bool) : ℕ → Bool
  | 0 => b₀
  | j + 1 => xor (xorPrefixAux b₀ d j) (if hj : j < k then d ⟨j, hj⟩ else false)

/-- Prefix XOR reconstruction of a `(k + 1)`-bit word from initial bit `b₀` and `k` XOR differences `d`. -/
def xorPrefixReconstruct {k : ℕ} (b₀ : Bool) (d : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => xorPrefixAux b₀ d i.val

private theorem xorPrefixReconstruct_zero {k : ℕ} (b₀ : Bool) (d : Fin k → Bool) :
    xorPrefixReconstruct b₀ d ⟨0, Nat.zero_lt_succ k⟩ = b₀ := rfl

private theorem xorPrefixReconstruct_succ {k : ℕ} (b₀ : Bool) (d : Fin k → Bool) (i : Fin k) :
    xorPrefixReconstruct b₀ d ⟨i.val + 1, by omega⟩ =
      xor (xorPrefixReconstruct b₀ d ⟨i.val, by omega⟩) (d i) := by
  simp only [xorPrefixReconstruct, xorPrefixAux, i.isLt, ↓reduceDIte]

/-- **Explicit XOR-Difference Bijection (`xorDiffEquiv`)**:
`w : Fin (k + 1) → Bool ≃ (w 0, fun i : Fin k => xor (w i) (w (i + 1)))`. -/
def xorDiffEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun w := (w ⟨0, Nat.zero_lt_succ k⟩, fun i => xor (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩))
  invFun p := xorPrefixReconstruct p.1 p.2
  left_inv w := by
    funext i
    dsimp only
    induction i using Fin.inductionOn with
    | zero => exact xorPrefixReconstruct_zero _ _
    | succ j ih =>
        have hj := xorPrefixReconstruct_succ (w ⟨0, Nat.zero_lt_succ k⟩)
          (fun m : Fin k => xor (w ⟨m.val, by omega⟩) (w ⟨m.val + 1, by omega⟩)) j
        have hstep : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) = j.succ := rfl
        have hprev : (⟨j.val, by omega⟩ : Fin (k + 1)) = j.castSucc := rfl
        rw [← hstep, hj, hprev, ih]
        cases w j.castSucc <;> cases w ⟨j.val + 1, by omega⟩ <;> simp
  right_inv p := by
    ext
    · exact xorPrefixReconstruct_zero p.1 p.2
    · rename_i i
      dsimp only
      rw [xorPrefixReconstruct_succ p.1 p.2 i]
      cases xorPrefixReconstruct p.1 p.2 ⟨i.val, by omega⟩ <;> cases p.2 i <;> rfl

private theorem wordSwitchCount_eq_xor_card {k : ℕ} (w : Fin (k + 1) → Bool) :
    wordSwitchCount w =
      ((Finset.univ : Finset (Fin k)).filter (fun i => (xorDiffEquiv k w).2 i = true)).card := by
  unfold wordSwitchCount xorDiffEquiv
  change ((Finset.univ : Finset (Fin k)).filter
    (fun i => w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩)).card = _
  exact congrArg Finset.card (by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
    cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide)

/-- **Theorem 2.1 (`ssrwProb_wordSwitchCount_eq`, `ssrwProb_wordRunCount_eq`) — Exact Binomial Law of Switches & Runs**:
For EVERY `k ≥ 1`, `Sw_k ~ Binomial(k - 1, 1/2)` and `Runs_k - 1 ~ Binomial(k - 1, 1/2)` IDENTICALLY! -/
theorem ssrwProb_wordSwitchCount_eq {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ssrwProb k (fun w => wordSwitchCount w = s) =
      (Nat.choose (k - 1) s : ℝ) / (2 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [ssrwProb_eq_card_div_pr]
  have hcard : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun w => wordSwitchCount w = s)).card =
      2 * ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun d => ((Finset.univ : Finset (Fin m)).filter (fun i => d i = true)).card = s)).card := by
    have hbij : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun w => wordSwitchCount w = s)).card =
        ((Finset.univ : Finset Bool) ×ˢ
          ((Finset.univ : Finset (Fin m → Bool)).filter
            (fun d => ((Finset.univ : Finset (Fin m)).filter (fun i => d i = true)).card = s))).card := by
      refine Finset.card_bij (fun w _ => xorDiffEquiv m w) ?_ ?_ ?_
      · intro w hw
        have hs := (Finset.mem_filter.mp hw).2
        rw [wordSwitchCount_eq_xor_card] at hs
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      · intro w₁ _ w₂ _ hEq; exact (xorDiffEquiv m).injective hEq
      · intro p hp
        refine ⟨(xorDiffEquiv m).symm p, ?_, (xorDiffEquiv m).apply_symm_apply p⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [wordSwitchCount_eq_xor_card, (xorDiffEquiv m).apply_symm_apply]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hbinom : ((Finset.univ : Finset (Fin m → Bool)).filter
        (fun d => ((Finset.univ : Finset (Fin m)).filter (fun i => d i = true)).card = s)).card =
      Nat.choose m s := by
    have h := ssrw_card_eq_choose m s
    simpa [Fintype.card_fin] using h
  rw [hcard, hbinom, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [h2ne]

theorem ssrwProb_wordRunCount_eq {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ssrwProb k (fun w => wordRunCount w = r) =
      (Nat.choose (k - 1) (r - 1) : ℝ) / (2 : ℝ) ^ (k - 1) := by
  have hcongr : ssrwProb k (fun w => wordRunCount w = r) =
      ssrwProb k (fun w => wordSwitchCount w = r - 1) := by
    refine ssrwProb_congr k fun w => ?_
    unfold wordRunCount; simp only [show k ≠ 0 by omega, ↓reduceIte]; omega
  rw [hcongr, ssrwProb_wordSwitchCount_eq hk]

/-- Exact bridge equating ANY predicate of `wordSwitchCount` on `Fin (m + 1) → Bool` to the
corresponding predicate of `ssrwPos m` on `Fin m → Bool` (directly enabling `ssrw_berry_esseen` & `ssrw_hoeffding`!). -/
theorem ssrwProb_wordSwitchCount_eq_ssrwPos (m : ℕ) (P : ℤ → Prop) :
    ssrwProb (m + 1) (fun w => P (2 * (wordSwitchCount w : ℤ) - (m : ℤ))) =
      ssrwProb m (fun d => P (ssrwPos m d)) := by
  classical
  rw [ssrwProb_eq_card_div_pr, ssrwProb_eq_card_div_pr]
  have hcard : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
        (fun w => P (2 * (wordSwitchCount w : ℤ) - (m : ℤ)))).card =
      2 * ((Finset.univ : Finset (Fin m → Bool)).filter (fun d => P (ssrwPos m d))).card := by
    have hbij : ((Finset.univ : Finset (Fin (m + 1) → Bool)).filter
          (fun w => P (2 * (wordSwitchCount w : ℤ) - (m : ℤ)))).card =
        ((Finset.univ : Finset Bool) ×ˢ
          ((Finset.univ : Finset (Fin m → Bool)).filter (fun d => P (ssrwPos m d)))).card := by
      refine Finset.card_bij (fun w _ => xorDiffEquiv m w) ?_ ?_ ?_
      · intro w hw
        have hP := (Finset.mem_filter.mp hw).2
        rw [wordSwitchCount_eq_xor_card] at hP
        rw [← ssrwPos_eq_two_mul_card_sub] at hP
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
      · intro w₁ _ w₂ _ hEq; exact (xorDiffEquiv m).injective hEq
      · intro p hp
        refine ⟨(xorDiffEquiv m).symm p, ?_, (xorDiffEquiv m).apply_symm_apply p⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [wordSwitchCount_eq_xor_card, (xorDiffEquiv m).apply_symm_apply, ← ssrwPos_eq_two_mul_card_sub]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [h2ne]

/-! ### 2.1 Exact Wald–Wolfowitz Joint Distribution of `(O_k, Runs_k)` -/

private def wwFirstTrue (k o r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (k + 1) → Bool)).filter
    (fun w => w ⟨0, Nat.zero_lt_succ k⟩ = true ∧ wordOddCount w = o ∧ wordRunCount w = r)).card

private def wwFirstFalse (k o r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (k + 1) → Bool)).filter
    (fun w => w ⟨0, Nat.zero_lt_succ k⟩ = false ∧ wordOddCount w = o ∧ wordRunCount w = r)).card

private theorem wordOddCount_not {k : ℕ} (w : Fin k → Bool) :
    wordOddCount (fun i => !(w i)) = k - wordOddCount w := by
  unfold wordOddCount
  dsimp only
  have hsum : ((Finset.univ : Finset (Fin k)).filter (fun i => !(w i) = true)).card +
      ((Finset.univ : Finset (Fin k)).filter (fun i => w i = true)).card = k := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : (Finset.univ : Finset (Fin k)).filter (fun i => !(w i) = true) ∪
          (Finset.univ : Finset (Fin k)).filter (fun i => w i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases w i <;> decide
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h2'] at h1'; exact Bool.false_ne_true h1'
  exact Nat.eq_sub_of_add_eq hsum

private theorem wordSwitchCount_not {k : ℕ} (w : Fin k → Bool) :
    wordSwitchCount (fun i => !(w i)) = wordSwitchCount w := by
  unfold wordSwitchCount
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide

private theorem wordRunCount_not {k : ℕ} (w : Fin k → Bool) :
    wordRunCount (fun i => !(w i)) = wordRunCount w := by
  unfold wordRunCount; rw [wordSwitchCount_not]

private theorem wordOddCount_le {k : ℕ} (w : Fin k → Bool) : wordOddCount w ≤ k := by
  unfold wordOddCount
  simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => w i = true)

private theorem wwFirstFalse_eq_firstTrue {k o r : ℕ} (ho : o ≤ k + 1) :
    wwFirstFalse k o r = wwFirstTrue k (k + 1 - o) r := by
  unfold wwFirstFalse wwFirstTrue
  refine Finset.card_bij (fun w _ => fun i => !(w i)) ?_ ?_ ?_
  · intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hO, hR⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only; rw [h0]; rfl
    · rw [wordOddCount_not, hO]
    · rw [wordRunCount_not, hR]
  · intro w₁ _ w₂ _ hEq
    funext i; have h := congrFun hEq i; cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
  · intro w' hw'
    rcases (Finset.mem_filter.mp hw').2 with ⟨h0, hO, hR⟩
    refine ⟨fun i => !(w' i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; rw [h0]; rfl
    · rw [wordOddCount_not, hO]; omega
    · rw [wordRunCount_not, hR]
    · funext i; simp

private theorem wordOddCount_cons {k : ℕ} (w : Fin (k + 2) → Bool) :
    wordOddCount w = (if w ⟨0, by omega⟩ = true then 1 else 0) +
      wordOddCount (fun i : Fin (k + 1) => w i.succ) := by
  have h1 : (wordOddCount w : ℤ) =
      boolInt (w ⟨0, by omega⟩) + (wordOddCount (fun i : Fin (k + 1) => w i.succ) : ℤ) := by
    rw [← sum_boolInt_eq_wordOddCount, ← sum_boolInt_eq_wordOddCount, Fin.sum_univ_succ]
    rfl
  unfold boolInt at h1
  cases hw0 : w ⟨0, by omega⟩ <;> simp only [hw0, ↓reduceIte, Bool.false_eq_true, zero_add] at h1 ⊢ <;> omega

private theorem wordSwitchCount_cons {k : ℕ} (w : Fin (k + 2) → Bool) :
    wordSwitchCount w = (if w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ then 1 else 0) +
      wordSwitchCount (fun i : Fin (k + 1) => w i.succ) := by
  unfold wordSwitchCount
  have hsum : ∀ (m : ℕ) (p : Fin m → Prop) [DecidablePred p],
      ((Finset.univ : Finset (Fin m)).filter p).card = ∑ i : Fin m, if p i then 1 else 0 := by
    intro m p _; rw [Finset.sum_boole]; simp
  rw [hsum, hsum]
  change (∑ i : Fin (k + 1), if w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ then 1 else 0) =
    (if w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ then 1 else 0) +
    ∑ i : Fin k, if w ⟨i.val + 1, by omega⟩ ≠ w ⟨i.val + 2, by omega⟩ then 1 else 0
  rw [Fin.sum_univ_succ]
  rfl

private theorem wwFirstTrue_succ_rec {k o r : ℕ} (ho : 1 ≤ o) (hr : 1 ≤ r) :
    wwFirstTrue (k + 1) o r = wwFirstTrue k (o - 1) r + wwFirstFalse k (o - 1) (r - 1) := by
  unfold wwFirstTrue wwFirstFalse
  let S := (Finset.univ : Finset (Fin (k + 2) → Bool)).filter
    (fun w => w ⟨0, by omega⟩ = true ∧ wordOddCount w = o ∧ wordRunCount w = r)
  let S1 := S.filter (fun w => w ⟨1, by omega⟩ = true)
  let S0 := S.filter (fun w => w ⟨1, by omega⟩ = false)
  have hsplit : S.card = S1.card + S0.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
      cases w ⟨1, by omega⟩ <;> simp
    · rw [Finset.disjoint_left]; intro w h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  have h1 : S1.card = ((Finset.univ : Finset (Fin (k + 1) → Bool)).filter
      (fun w => w ⟨0, by omega⟩ = true ∧ wordOddCount w = o - 1 ∧ wordRunCount w = r)).card := by
    refine Finset.card_bij (fun w _ => fun i : Fin (k + 1) => w i.succ) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hw1⟩
      rcases (Finset.mem_filter.mp hwS).2 with ⟨hw0, hO, hR⟩
      have hOc := wordOddCount_cons w
      have hSc := wordSwitchCount_cons w
      rw [hw0] at hOc; simp only [↓reduceIte] at hOc
      rw [hw0, hw1] at hSc; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hSc
      unfold wordRunCount at hR ⊢
      simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte] at hR ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, by omega, by omega⟩
    · intro w₁ h1 w₂ h2 hEq
      have hw0₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have hw0₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
      funext i; refine Fin.cases ?_ (fun j => congrFun hEq j) i
      exact hw0₁.trans hw0₂.symm
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hvO, hvR⟩
      let w : Fin (k + 2) → Bool := Fin.cons true v
      have hw_tail : (fun i : Fin (k + 1) => w i.succ) = v := by funext i; simp [w]
      have hw0 : w ⟨0, by omega⟩ = true := rfl
      have hw1 : w ⟨1, by omega⟩ = true := by simpa [w] using hv0
      have hOc := wordOddCount_cons w
      have hSc := wordSwitchCount_cons w
      rw [hw_tail, hw0] at hOc; simp only [↓reduceIte] at hOc
      rw [hw_tail, hw0, hw1] at hSc; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hSc
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, by omega, ?_⟩, hw1⟩, hw_tail⟩
      unfold wordRunCount at hvR ⊢
      simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte] at hvR ⊢
      omega
  have h0 : S0.card = ((Finset.univ : Finset (Fin (k + 1) → Bool)).filter
      (fun w => w ⟨0, by omega⟩ = false ∧ wordOddCount w = o - 1 ∧ wordRunCount w = r - 1)).card := by
    refine Finset.card_bij (fun w _ => fun i : Fin (k + 1) => w i.succ) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hw1⟩
      rcases (Finset.mem_filter.mp hwS).2 with ⟨hw0, hO, hR⟩
      have hOc := wordOddCount_cons w
      have hSc := wordSwitchCount_cons w
      rw [hw0] at hOc; simp only [↓reduceIte] at hOc
      rw [hw0, hw1] at hSc; simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte] at hSc
      unfold wordRunCount at hR ⊢
      simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte] at hR ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, by omega, by omega⟩
    · intro w₁ h1 w₂ h2 hEq
      have hw0₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have hw0₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
      funext i; refine Fin.cases ?_ (fun j => congrFun hEq j) i
      exact hw0₁.trans hw0₂.symm
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hvO, hvR⟩
      let w : Fin (k + 2) → Bool := Fin.cons true v
      have hw_tail : (fun i : Fin (k + 1) => w i.succ) = v := by funext i; simp [w]
      have hw0 : w ⟨0, by omega⟩ = true := rfl
      have hw1 : w ⟨1, by omega⟩ = false := by simpa [w] using hv0
      have hOc := wordOddCount_cons w
      have hSc := wordSwitchCount_cons w
      rw [hw_tail, hw0] at hOc; simp only [↓reduceIte] at hOc
      rw [hw_tail, hw0, hw1] at hSc; simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte] at hSc
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, by omega, ?_⟩, hw1⟩, hw_tail⟩
      unfold wordRunCount at hvR ⊢
      simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte] at hvR ⊢
      omega
  change S.card = _
  rw [hsplit, h1, h0]

private theorem wwFirstFalse_one_eq_zero {k o : ℕ} (ho1 : 1 ≤ o) :
    wwFirstFalse k o 1 = 0 := by
  unfold wwFirstFalse
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases (Finset.mem_filter.mp hw).2 with ⟨h0, hO, hR⟩
  have hsw0 : wordSwitchCount w = 0 := by unfold wordRunCount at hR; simp at hR; omega
  have hall_false : ∀ i : Fin (k + 1), w i = false := by
    intro i
    induction i using Fin.inductionOn with
    | zero => exact h0
    | succ j ih =>
        have hnot : w j.castSucc = w j.succ := by
          by_contra hne
          have hmem : (⟨j.val, by omega⟩ : Fin (k + 1 - 1)) ∈
              (Finset.univ : Finset (Fin (k + 1 - 1))).filter
                (fun m => w ⟨m.val, by omega⟩ ≠ w ⟨m.val + 1, by omega⟩) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hpos : 0 < wordSwitchCount w := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        exact hnot.symm.trans ih
  have hO0 : wordOddCount w = 0 := by
    unfold wordOddCount; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; have := (Finset.mem_filter.mp hi).2; rw [hall_false i] at this; exact Bool.false_ne_true this
  omega

private theorem wwFirstTrue_one_odd {k r : ℕ} (hk : 1 ≤ k) :
    wwFirstTrue k 1 r = if r = 2 then 1 else 0 := by
  unfold wwFirstTrue
  let w₀ : Fin (k + 1) → Bool := fun i => decide (i.val = 0)
  have hw₀_0 : w₀ ⟨0, by omega⟩ = true := by simp [w₀]
  have hw₀_O : wordOddCount w₀ = 1 := by
    unfold wordOddCount
    have hflt : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => w₀ i = true) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w₀, decide_eq_true_eq]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [hflt, Finset.card_singleton]
  have hw₀_R : wordRunCount w₀ = 2 := by
    unfold wordRunCount wordSwitchCount
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte]
    have hflt : (Finset.univ : Finset (Fin k)).filter
        (fun i => w₀ ⟨i.val, by omega⟩ ≠ w₀ ⟨i.val + 1, by omega⟩) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w₀]
      constructor
      · intro hne
        by_contra h0
        have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        simp [hi0] at hne
      · intro heq; subst heq; simp
    change 1 + ((Finset.univ : Finset (Fin k)).filter
      (fun i => w₀ ⟨i.val, by omega⟩ ≠ w₀ ⟨i.val + 1, by omega⟩)).card = 2
    rw [hflt, Finset.card_singleton]
  have huniq : ∀ w : Fin (k + 1) → Bool, w ⟨0, by omega⟩ = true → wordOddCount w = 1 → w = w₀ := by
    intro w hw0 hO
    have hmem0 : (⟨0, by omega⟩ : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i => w i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩
    have hsing : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => w i = true) = {⟨0, by omega⟩} :=
      (Finset.card_eq_one.mp hO).elim fun a ha => by
        rw [ha] at hmem0 ⊢; rw [Finset.mem_singleton.mp hmem0]
    funext i
    by_cases hi : i.val = 0
    · have hfin : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hfin, hw0, hw₀_0]
    · simp only [w₀, hi, decide_false]
      cases hwi : w i
      · rfl
      · have hmem : i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j => w j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
        rw [hsing, Finset.mem_singleton] at hmem
        exact absurd (congrArg Fin.val hmem) hi
  split_ifs with hr2
  · subst hr2
    have hflt : (Finset.univ : Finset (Fin (k + 1) → Bool)).filter
        (fun w => w ⟨0, by omega⟩ = true ∧ wordOddCount w = 1 ∧ wordRunCount w = 2) = {w₀} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2, _⟩ => huniq w h1 h2, fun h => h ▸ ⟨hw₀_0, hw₀_O, hw₀_R⟩⟩
    rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3⟩
    rw [huniq w h1 h2, hw₀_R] at h3
    exact hr2 h3.symm

private theorem wwFirstTrue_closed_form (k : ℕ) :
    ∀ {o : ℕ}, 1 ≤ o → o ≤ k →
      (∀ m : ℕ, 1 ≤ m → wwFirstTrue k o (2 * m) = Nat.choose (o - 1) (m - 1) * Nat.choose (k - o) (m - 1)) ∧
      (∀ m : ℕ, 1 ≤ m → wwFirstTrue k o (2 * m + 1) = Nat.choose (o - 1) m * Nat.choose (k - o) (m - 1)) := by
  induction k with
  | zero => intro o ho1 ho0; omega
  | succ k ih =>
      intro o ho1 hok
      by_cases ho_eq1 : o = 1
      · subst ho_eq1
        constructor
        · intro m hm
          rw [wwFirstTrue_one_odd (by omega)]
          cases m with
          | zero => omega
          | succ m' =>
              cases m' with
              | zero => simp
              | succ m'' => simp [show 2 * (m'' + 2) ≠ 2 by omega]
        · intro m hm
          rw [wwFirstTrue_one_odd (by omega)]
          simp [show 2 * m + 1 ≠ 2 by omega, Nat.choose_eq_zero_of_lt hm]
      · have ho2 : 2 ≤ o := by omega
        constructor
        · intro m hm
          rw [wwFirstTrue_succ_rec (by omega) (by omega)]
          by_cases hm1 : m = 1
          · subst hm1
            rw [show 2 * 1 - 1 = 1 by omega, wwFirstFalse_one_eq_zero (by omega), add_zero]
            have hih := (ih (o := o - 1) (by omega) (by omega)).1 1 le_rfl
            simpa using hih
          · have hm2 : 2 ≤ m := by omega
            rw [wwFirstFalse_eq_firstTrue (by omega)]
            have h1 := (ih (o := o - 1) (by omega) (by omega)).1 m hm
            have h2 := (ih (o := k + 1 - (o - 1)) (by omega) (by omega)).2 (m - 1) (by omega)
            rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at h2
            rw [h1, h2]
            have hsub1 : k + 1 - (o - 1) - 1 = k + 1 - o := by omega
            have hsub2 : k - (k + 1 - (o - 1)) = o - 2 := by omega
            have hsub3 : k - (o - 1) = k + 1 - o := by omega
            have hsub4 : o - 1 - 1 = o - 2 := by omega
            rw [hsub1, hsub2, hsub3, hsub4]
            have hpas : Nat.choose (o - 1) (m - 1) =
                Nat.choose (o - 2) (m - 2) + Nat.choose (o - 2) (m - 1) := by
              have h := Nat.choose_succ_succ (o - 2) (m - 2)
              simp only [Nat.succ_eq_add_one] at h
              rwa [show o - 2 + 1 = o - 1 by omega, show m - 2 + 1 = m - 1 by omega] at h
            rw [show m - 1 - 1 = m - 2 by omega, hpas]
            ring
        · intro m hm
          rw [wwFirstTrue_succ_rec (by omega) (by omega), wwFirstFalse_eq_firstTrue (by omega)]
          have h1 := (ih (o := o - 1) (by omega) (by omega)).2 m hm
          have h2 := (ih (o := k + 1 - (o - 1)) (by omega) (by omega)).1 m hm
          rw [show 2 * m + 1 - 1 = 2 * m by omega, h1, h2]
          have hsub1 : k + 1 - (o - 1) - 1 = k + 1 - o := by omega
          have hsub2 : k - (k + 1 - (o - 1)) = o - 2 := by omega
          have hsub3 : k - (o - 1) = k + 1 - o := by omega
          have hsub4 : o - 1 - 1 = o - 2 := by omega
          rw [hsub1, hsub2, hsub3, hsub4]
          have hpas : Nat.choose (o - 1) m = Nat.choose (o - 2) (m - 1) + Nat.choose (o - 2) m := by
            have h := Nat.choose_succ_succ (o - 2) (m - 1)
            simp only [Nat.succ_eq_add_one] at h
            rwa [show o - 2 + 1 = o - 1 by omega, show m - 1 + 1 = m by omega] at h
          rw [hpas]
          ring

/-- **Theorem 2.2 (`wald_wolfowitz_joint_card`, `wald_wolfowitz_joint_prob`) — Exact Wald–Wolfowitz
Joint Distribution of `(O_k, Runs_k)`**:
For EVERY `k ≥ 2`, EVERY `1 ≤ o ≤ k - 1`, and EVERY `m ≥ 1`:
1. Even runs `r = 2 * m`:
   `#{w : O_k(w) = o ∧ Runs_k(w) = 2 * m} = 2 * C(o - 1, m - 1) * C(k - o - 1, m - 1)`,
2. Odd runs `r = 2 * m + 1`:
   `#{w : O_k(w) = o ∧ Runs_k(w) = 2 * m + 1} = C(o - 1, m) * C(k - o - 1, m - 1) + C(o - 1, m - 1) * C(k - o - 1, m)`! -/
theorem wald_wolfowitz_joint_card {k o m : ℕ} (hk : 2 ≤ k) (ho1 : 1 ≤ o) (hok : o ≤ k - 1) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m)).card =
      2 * Nat.choose (o - 1) (m - 1) * Nat.choose (k - o - 1) (m - 1) ∧
    ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m + 1)).card =
      Nat.choose (o - 1) m * Nat.choose (k - o - 1) (m - 1) +
        Nat.choose (o - 1) (m - 1) * Nat.choose (k - o - 1) m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hok ⊢
  have hsplit : ∀ r : ℕ,
      ((Finset.univ : Finset (Fin (n + 1) → Bool)).filter
        (fun w => wordOddCount w = o ∧ wordRunCount w = r)).card =
      wwFirstTrue n o r + wwFirstFalse n o r := by
    intro r
    unfold wwFirstTrue wwFirstFalse
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases w ⟨0, Nat.zero_lt_succ n⟩ <;> simp
    · rw [Finset.disjoint_left]; intro w h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.1
      have h2' := (Finset.mem_filter.mp h2).2.1
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  have hT := wwFirstTrue_closed_form n ho1 hok
  have hF := wwFirstTrue_closed_form n (o := n + 1 - o) (by omega) (by omega)
  constructor
  · rw [hsplit, wwFirstFalse_eq_firstTrue (by omega), hT.1 m hm, hF.1 m hm]
    have hs1 : n + 1 - o - 1 = n - o := by omega
    have hs2 : n - (n + 1 - o) = o - 1 := by omega
    rw [hs1, hs2]; ring
  · rw [hsplit, wwFirstFalse_eq_firstTrue (by omega), hT.2 m hm, hF.2 m hm]
    have hs1 : n + 1 - o - 1 = n - o := by omega
    have hs2 : n - (n + 1 - o) = o - 1 := by omega
    rw [hs1, hs2]; ring

theorem wald_wolfowitz_joint_prob {k o m : ℕ} (hk : 2 ≤ k) (ho1 : 1 ≤ o) (hok : o ≤ k - 1) (hm : 1 ≤ m) :
    ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m) =
      (2 * (Nat.choose (o - 1) (m - 1) : ℝ) * (Nat.choose (k - o - 1) (m - 1) : ℝ)) / (2 : ℝ) ^ k ∧
    ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m + 1) =
      ((Nat.choose (o - 1) m : ℝ) * (Nat.choose (k - o - 1) (m - 1) : ℝ) +
        (Nat.choose (o - 1) (m - 1) : ℝ) * (Nat.choose (k - o - 1) m : ℝ)) / (2 : ℝ) ^ k := by
  have hc := wald_wolfowitz_joint_card hk ho1 hok hm
  rw [ssrwProb_eq_card_div_pr, ssrwProb_eq_card_div_pr, hc.1, hc.2]
  exact ⟨by push_cast; ring, by push_cast; ring⟩

/-! ### 2.2 Uncorrelated Yet Strictly Dependent Theorem (`Cov(O_k, Sw_k) = 0`, Yet Dependent for all `k ≥ 2`) -/

/-- Exact expectation `𝔼[O_k] = k / 2` and `𝔼[Sw_k] = (k - 1) / 2` on `Fin k → Bool`. -/
theorem ssrwExp_wordOddCount_and_switchCount {k : ℕ} (hk : 1 ≤ k) :
    ssrwExp k (fun w => (wordOddCount w : ℝ)) = (k : ℝ) / 2 ∧
    ssrwExp k (fun w => (wordSwitchCount w : ℝ)) = ((k - 1 : ℕ) : ℝ) / 2 := by
  constructor
  · have hsym : ssrwExp k (fun w => (wordOddCount w : ℝ)) =
        ssrwExp k (fun w => (k : ℝ) - (wordOddCount w : ℝ)) := by
      unfold ssrwExp; congr 1
      refine Finset.sum_bij (fun w _ => fun i => !(w i)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ _ w₂ _ hEq; funext i; have h := congrFun hEq i; cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
      · intro w _; exact ⟨fun i => !(w i), Finset.mem_univ _, by funext i; simp⟩
      · intro w _
        rw [wordOddCount_not, Nat.cast_sub (wordOddCount_le w)]; ring
    have hconst : ssrwExp k (fun w => (k : ℝ) - (wordOddCount w : ℝ)) =
        (k : ℝ) - ssrwExp k (fun w => (wordOddCount w : ℝ)) := by
      unfold ssrwExp
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sub_div, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
    linarith only [hsym, hconst]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hflip : ssrwExp (m + 1) (fun w => (wordSwitchCount w : ℝ)) =
        ssrwExp (m + 1) (fun w => (m : ℝ) - (wordSwitchCount w : ℝ)) := by
      let flipAlt : (Fin (m + 1) → Bool) → (Fin (m + 1) → Bool) :=
        fun w i => if i.val % 2 = 0 then w i else !(w i)
      have hinv : ∀ w, flipAlt (flipAlt w) = w := by
        intro w; funext i; dsimp only [flipAlt]; split_ifs <;> simp
      have hsw_flip : ∀ w, wordSwitchCount (flipAlt w) = m - wordSwitchCount w := by
        intro w; unfold wordSwitchCount
        have hsum : ((Finset.univ : Finset (Fin m)).filter
              (fun i => flipAlt w ⟨i.val, by omega⟩ ≠ flipAlt w ⟨i.val + 1, by omega⟩)).card +
            ((Finset.univ : Finset (Fin m)).filter
              (fun i => w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩)).card = m := by
          rw [← Finset.card_union_of_disjoint]
          · have hu : ((Finset.univ : Finset (Fin m)).filter
                (fun i => flipAlt w ⟨i.val, by omega⟩ ≠ flipAlt w ⟨i.val + 1, by omega⟩)) ∪
                ((Finset.univ : Finset (Fin m)).filter
                (fun i => w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩)) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, flipAlt]
              by_cases hp : i.val % 2 = 0
              · have hp1 : ¬ ((i.val + 1) % 2 = 0) := by omega
                simp only [hp, hp1, ↓reduceIte]
                cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide
              · have hp1 : (i.val + 1) % 2 = 0 := by omega
                simp only [hp, hp1, ↓reduceIte]
                cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> decide
            rw [hu, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i h1 h2
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            dsimp only [flipAlt] at h1'
            by_cases hp : i.val % 2 = 0
            · have hp1 : ¬ ((i.val + 1) % 2 = 0) := by omega
              simp only [hp, hp1, ↓reduceIte] at h1'
              cases hw0 : w ⟨i.val, by omega⟩ <;> cases hw1 : w ⟨i.val + 1, by omega⟩ <;> simp_all
            · have hp1 : (i.val + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte] at h1'
              cases hw0 : w ⟨i.val, by omega⟩ <;> cases hw1 : w ⟨i.val + 1, by omega⟩ <;> simp_all
        exact Nat.eq_sub_of_add_eq hsum
      have hsw_le : ∀ w : Fin (m + 1) → Bool, wordSwitchCount w ≤ m := fun w => by
        unfold wordSwitchCount
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
      unfold ssrwExp; congr 1
      refine Finset.sum_bij (fun w _ => flipAlt w) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ _ w₂ _ hEq; rw [← hinv w₁, ← hinv w₂, hEq]
      · intro w _; exact ⟨flipAlt w, Finset.mem_univ _, hinv w⟩
      · intro w _; rw [hsw_flip w, Nat.cast_sub (hsw_le w)]; ring
    have hconst : ssrwExp (m + 1) (fun w => (m : ℝ) - (wordSwitchCount w : ℝ)) =
        (m : ℝ) - ssrwExp (m + 1) (fun w => (wordSwitchCount w : ℝ)) := by
      unfold ssrwExp
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sub_div, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0)]
    linarith only [hflip, hconst]

/-- **Theorem 2.3 (`wordOddCount_switchCount_zero_cov_yet_dependent`) — Uncorrelated Yet Strictly Dependent**:
1. For EVERY `k ≥ 1`, `Cov(O_k, Sw_k) = 𝔼[(O_k - k/2)(Sw_k - (k-1)/2)] = 0` IDENTICALLY (by bit-flip involution).
2. Yet for EVERY `k ≥ 2`, `O_k` and `Sw_k` are STRICTLY DEPENDENT:
   `ℙ(O_k = 0 ∧ Sw_k = 0) = 2^(-k) ≠ 2^(-(2*k - 1)) = ℙ(O_k = 0) * ℙ(Sw_k = 0)`! -/
theorem wordOddCount_switchCount_zero_cov_yet_dependent :
    (∀ {k : ℕ}, 1 ≤ k →
      ssrwExp k (fun w => ((wordOddCount w : ℝ) - (k : ℝ) / 2) *
        ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2)) = 0) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0) = 1 / (2 : ℝ) ^ k ∧
      ssrwProb k (fun w => wordOddCount w = 0) * ssrwProb k (fun w => wordSwitchCount w = 0) =
        1 / (2 : ℝ) ^ (2 * k - 1) ∧
      ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0) ≠
        ssrwProb k (fun w => wordOddCount w = 0) * ssrwProb k (fun w => wordSwitchCount w = 0)) := by
  constructor
  · intro k _
    have hneg : ssrwExp k (fun w => ((wordOddCount w : ℝ) - (k : ℝ) / 2) *
          ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2)) =
        -ssrwExp k (fun w => ((wordOddCount w : ℝ) - (k : ℝ) / 2) *
          ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2)) := by
      unfold ssrwExp; rw [← neg_div, ← Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_bij (fun w _ => fun i => !(w i)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ _ w₂ _ hEq; funext i; have h := congrFun hEq i; cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
      · intro w _; exact ⟨fun i => !(w i), Finset.mem_univ _, by funext i; simp⟩
      · intro w _
        rw [wordOddCount_not, wordSwitchCount_not, Nat.cast_sub (wordOddCount_le w)]
        ring
    linarith only [hneg]
  · intro k hk
    have hO0 : ssrwProb k (fun w => wordOddCount w = 0) = 1 / (2 : ℝ) ^ k := by
      rw [ssrwProb_eq_card_div_pr]
      have hflt : (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = 0) =
          {fun _ => false} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h0; funext i
          cases hwi : w i
          · rfl
          · have hpos : 0 < wordOddCount w :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩
            omega
        · intro hw; subst hw; unfold wordOddCount; simp
      rw [hflt, Finset.card_singleton, Nat.cast_one]
    have hjoint : ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0) = 1 / (2 : ℝ) ^ k := by
      have hcongr : ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0) =
          ssrwProb k (fun w => wordOddCount w = 0) := by
        refine ssrwProb_congr k fun w => ⟨fun h => h.1, fun h0 => ⟨h0, ?_⟩⟩
        have hall : ∀ i : Fin k, w i = false := fun i => by
          cases hwi : w i
          · rfl
          · have hpos : 0 < wordOddCount w :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩
            omega
        unfold wordSwitchCount; simp [hall]
      rw [hcongr, hO0]
    have hSw0 : ssrwProb k (fun w => wordSwitchCount w = 0) = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [ssrwProb_wordSwitchCount_eq (by omega) 0, Nat.choose_zero_right, Nat.cast_one]
    have hprod : ssrwProb k (fun w => wordOddCount w = 0) * ssrwProb k (fun w => wordSwitchCount w = 0) =
        1 / (2 : ℝ) ^ (2 * k - 1) := by
      rw [hO0, hSw0, div_mul_div_comm, one_mul, ← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
    refine ⟨hjoint, hprod, ?_⟩
    rw [hjoint, hprod]
    intro hEq
    have h2a : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ k := by
      have := (div_eq_div_iff h2a h2b).mp hEq
      linarith only [this]
    have hlt : (2 : ℝ) ^ k < (2 : ℝ) ^ (2 * k - 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith only [hpow, hlt]

end CombinatorialLaws

/-! ## Part 3: Exact `4 × 4` Digram Covariance Matrix, `2 × 2` Bivariate MGF, & 2D Asymptotic Gaussian Independence -/

section DigramCovarianceAndTwoDimGaussian

/-! ### 3.1 Exact `4 × 4` Digram Covariance Matrix & `5×` Clustering Amplification -/

private theorem ssrwProb_finset_fixed {k : ℕ} (S : Finset (Fin k)) (val : Fin k → Bool) :
    ssrwProb k (fun w => ∀ i ∈ S, w i = val i) = 1 / (2 : ℝ) ^ S.card := by
  rw [ssrwProb_eq_card_div_pr]
  have hcard : ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => ∀ i ∈ S, w i = val i)).card =
      2 ^ (k - S.card) := by
    let T := (Finset.univ : Finset (Fin k)) \ S
    have hT_card : T.card = k - S.card := by
      dsimp only [T]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hbij : ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => ∀ i ∈ S, w i = val i)).card =
        (Finset.univ : Finset ({i : Fin k // i ∈ T} → Bool)).card := by
      refine Finset.card_bij (fun w _ i => w i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro w₁ h1 w₂ h2 hEq
        have hv1 := (Finset.mem_filter.mp h1).2
        have hv2 := (Finset.mem_filter.mp h2).2
        funext i
        by_cases hi : i ∈ S
        · rw [hv1 i hi, hv2 i hi]
        · have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          exact congrFun hEq ⟨i, hiT⟩
      · intro g _
        let w : Fin k → Bool := fun i => if hi : i ∈ S then val i else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [w, hi]⟩, ?_⟩
        funext ⟨i, hiT⟩
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hiT).2
        simp [w, hiS]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hT_card]
  have hSle : S.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hSle]
  rw [hpow]
  have hne : (2 : ℝ) ^ (k - S.card) ≠ 0 := by positivity
  field_simp [hne]

private theorem ssrwProb_pair_eq {k : ℕ} {i j : Fin k} (hij : i ≠ j) (a b : Bool) :
    ssrwProb k (fun w => w i = a ∧ w j = b) = 1 / 4 := by
  let S : Finset (Fin k) := {i, j}
  let val : Fin k → Bool := fun x => if x = i then a else b
  have hcongr : ssrwProb k (fun w => w i = a ∧ w j = b) = ssrwProb k (fun w => ∀ x ∈ S, w x = val x) := by
    refine ssrwProb_congr k fun w => ?_
    simp only [S, val, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      ↓reduceIte, hij.symm]
  rw [hcongr, ssrwProb_finset_fixed S val, Finset.card_pair hij]; norm_num

private theorem ssrwProb_triple_eq {k : ℕ} {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a b c : Bool) :
    ssrwProb k (fun w => w i = a ∧ w j = b ∧ w l = c) = 1 / 8 := by
  let S : Finset (Fin k) := {i, j, l}
  let val : Fin k → Bool := fun x => if x = i then a else if x = j then b else c
  have hcongr : ssrwProb k (fun w => w i = a ∧ w j = b ∧ w l = c) =
      ssrwProb k (fun w => ∀ x ∈ S, w x = val x) := by
    refine ssrwProb_congr k fun w => ?_
    simp only [S, val, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      ↓reduceIte, hij.symm, hil.symm, hjl.symm]
  have hcard : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
  rw [hcongr, ssrwProb_finset_fixed S val, hcard]; norm_num

private theorem ssrwProb_quad_eq {k : ℕ} {i₁ i₂ j₁ j₂ : Fin k}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂) (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂) (h34 : j₁ ≠ j₂)
    (a b c d : Bool) :
    ssrwProb k (fun w => (w i₁ = a ∧ w i₂ = b) ∧ (w j₁ = c ∧ w j₂ = d)) = 1 / 16 := by
  let S : Finset (Fin k) := {i₁, i₂, j₁, j₂}
  let val : Fin k → Bool := fun x => if x = i₁ then a else if x = i₂ then b else if x = j₁ then c else d
  have hcongr : ssrwProb k (fun w => (w i₁ = a ∧ w i₂ = b) ∧ (w j₁ = c ∧ w j₂ = d)) =
      ssrwProb k (fun w => ∀ x ∈ S, w x = val x) := by
    refine ssrwProb_congr k fun w => ?_
    simp only [S, val, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm, and_assoc]
  have hcard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  rw [hcongr, ssrwProb_finset_fixed S val, hcard]; norm_num

private theorem ssrwExp_sum_fin {k m : ℕ} (f : Fin m → (Fin k → Bool) → ℝ) :
    ssrwExp k (fun w => ∑ i : Fin m, f i w) = ∑ i : Fin m, ssrwExp k (f i) := by
  unfold ssrwExp
  rw [Finset.sum_comm, Finset.sum_div]

private theorem ssrwExp_add_pr {k : ℕ} (f g : (Fin k → Bool) → ℝ) :
    ssrwExp k (fun w => f w + g w) = ssrwExp k f + ssrwExp k g := by
  unfold ssrwExp; rw [Finset.sum_add_distrib, add_div]

private theorem ssrwExp_sub_pr {k : ℕ} (f g : (Fin k → Bool) → ℝ) :
    ssrwExp k (fun w => f w - g w) = ssrwExp k f - ssrwExp k g := by
  unfold ssrwExp; rw [Finset.sum_sub_distrib, sub_div]

private theorem ssrwExp_const_pr (k : ℕ) (c : ℝ) :
    ssrwExp k (fun _ => c) = c := by
  unfold ssrwExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]

private theorem ssrwExp_const_mul_pr {k : ℕ} (c : ℝ) (f : (Fin k → Bool) → ℝ) :
    ssrwExp k (fun w => c * f w) = c * ssrwExp k f := by
  unfold ssrwExp; rw [← Finset.mul_sum, mul_div_assoc]

private theorem ssrwExp_indicator_dec {k : ℕ} (E : (Fin k → Bool) → Prop) [DecidablePred E] :
    ssrwExp k (fun w => if E w then (1 : ℝ) else 0) = ssrwProb k E := by
  rw [← ssrwExp_indicator k E]
  unfold ssrwExp; congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : E w <;> simp [h]

/-- Exact digram expectation `𝔼[N_{ab}] = (k - 1) / 4` for ALL `k : ℕ` and ALL `a b : Bool`. -/
theorem ssrwExp_wordDigramCount (k : ℕ) (a b : Bool) :
    ssrwExp k (fun w => (wordDigramCount a b w : ℝ)) = ((k - 1 : ℕ) : ℝ) / 4 := by
  have hsum : ∀ w : Fin k → Bool, (wordDigramCount a b w : ℝ) =
      ∑ i : Fin (k - 1), if w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b then (1 : ℝ) else 0 := by
    intro w; unfold wordDigramCount; rw [Finset.sum_boole]
  simp_rw [hsum]
  rw [ssrwExp_sum_fin]
  have heach : ∀ i : Fin (k - 1),
      ssrwExp k (fun w => if w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b then (1 : ℝ) else 0) =
      (1 / 4 : ℝ) := by
    intro i
    rw [ssrwExp_indicator_dec (fun w => w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b)]
    exact ssrwProb_pair_eq (by intro h; have := congrArg Fin.val h; dsimp at this; omega) a b
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Theorem 3.1 (`ssrwExp_wordDigram_cov_unified`) — Unified Exact `4 × 4` Digram Covariance Formula**:
For EVERY `k ≥ 2` and EVERY `(a, b), (c, d) ∈ Bool²`:
`Cov(N_{ab}, N_{cd}) = (k - 1) * (if a = c ∧ b = d then 3/16 else -1/16) + (k - 2) * ((if b = c then 1/16 else -1/16) + (if d = a then 1/16 else -1/16))`! -/
theorem ssrwExp_wordDigram_cov_unified {k : ℕ} (hk : 2 ≤ k) (a b c d : Bool) :
    ssrwExp k (fun w => ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
        ((wordDigramCount c d w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4)) =
      ((k - 1 : ℕ) : ℝ) * (if a = c ∧ b = d then (3 / 16 : ℝ) else -(1 / 16)) +
      ((k - 2 : ℕ) : ℝ) * ((if b = c then (1 / 16 : ℝ) else -(1 / 16)) +
                            (if d = a then (1 / 16 : ℝ) else -(1 / 16))) := by
  let I₁ (i : Fin (k - 1)) (w : Fin k → Bool) : ℝ :=
    (if w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b then (1 : ℝ) else 0) - 1 / 4
  let I₂ (j : Fin (k - 1)) (w : Fin k → Bool) : ℝ :=
    (if w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d then (1 : ℝ) else 0) - 1 / 4
  have hrew : ∀ w : Fin k → Bool,
      ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
        ((wordDigramCount c d w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) =
      ∑ i : Fin (k - 1), ∑ j : Fin (k - 1), I₁ i w * I₂ j w := by
    intro w
    have h1 : (wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 = ∑ i : Fin (k - 1), I₁ i w := by
      unfold wordDigramCount; simp only [I₁, Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (wordDigramCount c d w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 = ∑ j : Fin (k - 1), I₂ j w := by
      unfold wordDigramCount; simp only [I₂, Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1, h2, Finset.sum_mul_sum]
  simp_rw [hrew, ssrwExp_sum_fin]
  have hterm : ∀ i j : Fin (k - 1),
      ssrwExp k (fun w => I₁ i w * I₂ j w) =
      if i.val = j.val then (if a = c ∧ b = d then (3 / 16 : ℝ) else -(1 / 16))
      else if j.val = i.val + 1 then (if b = c then (1 / 16 : ℝ) else -(1 / 16))
      else if i.val = j.val + 1 then (if d = a then (1 / 16 : ℝ) else -(1 / 16))
      else 0 := by
    intro i j
    have hexpand : ∀ w : Fin k → Bool, I₁ i w * I₂ j w =
        (if (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
            (w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d) then (1 : ℝ) else 0) -
        (1 / 4 : ℝ) * (if w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b then (1 : ℝ) else 0) -
        (1 / 4 : ℝ) * (if w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d then (1 : ℝ) else 0) +
        (1 / 16 : ℝ) := by
      intro w; dsimp only [I₁, I₂]; split_ifs <;> ring_nf <;> tauto
    simp_rw [hexpand]
    rw [ssrwExp_add_pr, ssrwExp_sub_pr, ssrwExp_sub_pr, ssrwExp_const_pr,
      ssrwExp_const_mul_pr, ssrwExp_const_mul_pr,
      ssrwExp_indicator_dec, ssrwExp_indicator_dec, ssrwExp_indicator_dec]
    have hp1 : ssrwProb k (fun w => w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) = 1 / 4 :=
      ssrwProb_pair_eq (by intro h; have := congrArg Fin.val h; dsimp at this; omega) a b
    have hp2 : ssrwProb k (fun w => w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d) = 1 / 4 :=
      ssrwProb_pair_eq (by intro h; have := congrArg Fin.val h; dsimp at this; omega) c d
    rw [hp1, hp2]
    by_cases hij : i.val = j.val
    · have hjeq : j = i := Fin.ext hij.symm
      rw [hjeq]
      by_cases habcd : a = c ∧ b = d
      · rcases habcd with ⟨rfl, rfl⟩
        have hcongr : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
              (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b)) = 1 / 4 := by
          rw [ssrwProb_congr k (fun w => and_self_iff), hp1]
        rw [hcongr]; simp; norm_num
      · have h0 : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
              (w ⟨i.val, by omega⟩ = c ∧ w ⟨i.val + 1, by omega⟩ = d)) = 0 := by
          rw [ssrwProb_eq_card_div_pr, div_eq_zero_iff]; left
          rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          exact habcd ⟨h1.symm.trans h3, h2.symm.trans h4⟩
        rw [h0]; simp [habcd]; norm_num
    · by_cases hji1 : j.val = i.val + 1
      · have hji_fin : (⟨j.val, by omega⟩ : Fin k) = ⟨i.val + 1, by omega⟩ := Fin.ext hji1
        by_cases hbc : b = c
        · subst hbc
          have hcongr : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
                (w ⟨j.val, by omega⟩ = b ∧ w ⟨j.val + 1, by omega⟩ = d)) =
              ssrwProb k (fun w => w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b ∧
                w ⟨j.val + 1, by omega⟩ = d) :=
            ssrwProb_congr k fun w => by rw [hji_fin]; tauto
          rw [hcongr, ssrwProb_triple_eq
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          have h1 : (i.val = j.val) ↔ False := iff_false_intro hij
          have h2 : (j.val = i.val + 1) ↔ True := iff_true_intro hji1
          simp only [h1, h2, ↓reduceIte]; norm_num
        · have h0 : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
                (w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d)) = 0 := by
            rw [ssrwProb_eq_card_div_pr, div_eq_zero_iff]; left
            rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
            rw [hji_fin] at h3; exact hbc (h2.symm.trans h3)
          rw [h0]
          have h1 : (i.val = j.val) ↔ False := iff_false_intro hij
          have h2 : (j.val = i.val + 1) ↔ True := iff_true_intro hji1
          simp only [h1, h2, hbc, ↓reduceIte]; norm_num
      · by_cases hij1 : i.val = j.val + 1
        · have hij_fin : (⟨i.val, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := Fin.ext hij1
          by_cases hda : d = a
          · subst hda
            have hcongr : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = d ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
                  (w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d)) =
                ssrwProb k (fun w => w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d ∧
                  w ⟨i.val + 1, by omega⟩ = b) :=
              ssrwProb_congr k fun w => by rw [hij_fin]; tauto
            rw [hcongr, ssrwProb_triple_eq
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            have h1 : (i.val = j.val) ↔ False := iff_false_intro hij
            have h2 : (j.val = i.val + 1) ↔ False := iff_false_intro hji1
            have h3 : (i.val = j.val + 1) ↔ True := iff_true_intro hij1
            simp only [h1, h2, h3, ↓reduceIte]; norm_num
          · have h0 : ssrwProb k (fun w => (w ⟨i.val, by omega⟩ = a ∧ w ⟨i.val + 1, by omega⟩ = b) ∧
                  (w ⟨j.val, by omega⟩ = c ∧ w ⟨j.val + 1, by omega⟩ = d)) = 0 := by
              rw [ssrwProb_eq_card_div_pr, div_eq_zero_iff]; left
              rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro w hw
              rcases (Finset.mem_filter.mp hw).2 with ⟨⟨h1, _⟩, ⟨_, h4⟩⟩
              rw [hij_fin] at h1; exact hda (h4.symm.trans h1)
            rw [h0]
            have h1 : (i.val = j.val) ↔ False := iff_false_intro hij
            have h2 : (j.val = i.val + 1) ↔ False := iff_false_intro hji1
            have h3 : (i.val = j.val + 1) ↔ True := iff_true_intro hij1
            simp only [h1, h2, h3, hda, ↓reduceIte]; norm_num
        · rw [ssrwProb_quad_eq
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          have h1 : (i.val = j.val) ↔ False := iff_false_intro hij
          have h2 : (j.val = i.val + 1) ↔ False := iff_false_intro hji1
          have h3 : (i.val = j.val + 1) ↔ False := iff_false_intro hij1
          simp only [h1, h2, h3, ↓reduceIte]; norm_num
  simp_rw [hterm]
  set α : ℝ := if a = c ∧ b = d then (3 / 16 : ℝ) else -(1 / 16)
  set β : ℝ := if b = c then (1 / 16 : ℝ) else -(1 / 16)
  set γ : ℝ := if d = a then (1 / 16 : ℝ) else -(1 / 16)
  have hinner : ∀ i : Fin (k - 1),
      (∑ j : Fin (k - 1), if i.val = j.val then α else if j.val = i.val + 1 then β else if i.val = j.val + 1 then γ else 0) =
      α + (if i.val + 1 < k - 1 then β else 0) + (if 0 < i.val then γ else 0) := by
    intro i
    have hsplit : ∀ j : Fin (k - 1),
        (if i.val = j.val then α else if j.val = i.val + 1 then β else if i.val = j.val + 1 then γ else 0) =
        (if j = i then α else 0) +
        (if j.val = i.val + 1 then β else 0) +
        (if i.val = j.val + 1 then γ else 0) := by
      intro j
      by_cases h1 : i.val = j.val
      · have hji : (j = i) ↔ True := iff_true_intro (Fin.ext h1.symm)
        have h1' : (i.val = j.val) ↔ True := iff_true_intro h1
        have h2' : (j.val = i.val + 1) ↔ False := iff_false_intro (by omega)
        have h3' : (i.val = j.val + 1) ↔ False := iff_false_intro (by omega)
        simp only [h1', hji, h2', h3', ↓reduceIte, add_zero]
      · have hji : (j = i) ↔ False := iff_false_intro (fun h => h1 (congrArg Fin.val h).symm)
        have h1' : (i.val = j.val) ↔ False := iff_false_intro h1
        by_cases h2 : j.val = i.val + 1
        · have h2' : (j.val = i.val + 1) ↔ True := iff_true_intro h2
          have h3' : (i.val = j.val + 1) ↔ False := iff_false_intro (by omega)
          simp only [h1', hji, h2', h3', ↓reduceIte, zero_add, add_zero]
        · have h2' : (j.val = i.val + 1) ↔ False := iff_false_intro h2
          by_cases h3 : i.val = j.val + 1
          · have h3' : (i.val = j.val + 1) ↔ True := iff_true_intro h3
            simp only [h1', hji, h2', h3', ↓reduceIte, zero_add]
          · have h3' : (i.val = j.val + 1) ↔ False := iff_false_intro h3
            simp only [h1', hji, h2', h3', ↓reduceIte, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : (∑ j : Fin (k - 1), if j = i then α else 0) = α := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hB : (∑ j : Fin (k - 1), if j.val = i.val + 1 then β else 0) = if i.val + 1 < k - 1 then β else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
        · simp only [↓reduceIte]
        · intro j _ hne
          have hne' : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
          simp only [hne', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_eq_zero fun j _ => by
          have hne' : j.val ≠ i.val + 1 := by have := j.isLt; omega
          simp only [hne', ↓reduceIte]
    have hC : (∑ j : Fin (k - 1), if i.val = j.val + 1 then γ else 0) = if 0 < i.val then γ else 0 := by
      split_ifs with hpos
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have hcond : (i.val = (⟨i.val - 1, by omega⟩ : Fin (k - 1)).val + 1) ↔ True :=
            iff_true_intro (by dsimp; omega)
          simp only [hcond, ↓reduceIte]
        · intro j _ hne
          have hne' : i.val ≠ j.val + 1 := fun h => hne (Fin.ext (by dsimp; omega))
          simp only [hne', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_eq_zero fun j _ => by
          have hne' : i.val ≠ j.val + 1 := by omega
          simp only [hne', ↓reduceIte]
    rw [hA, hB, hC]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hS1 : (∑ _i : Fin (k - 1), α) = ((k - 1 : ℕ) : ℝ) * α := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS2 : (∑ i : Fin (k - 1), if i.val + 1 < k - 1 then β else 0) = ((k - 2 : ℕ) : ℝ) * β := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    have hflt : (Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.val + 1 < k - 1) =
        (Finset.univ : Finset (Fin (k - 1))).erase ⟨k - 2, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hlt hEq; have := congrArg Fin.val hEq; dsimp at this; omega
      · intro hne; have := i.isLt
        by_contra hge; apply hne; exact Fin.ext (by dsimp; omega)
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hS3 : (∑ i : Fin (k - 1), if 0 < i.val then γ else 0) = ((k - 2 : ℕ) : ℝ) * γ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    have hflt : (Finset.univ : Finset (Fin (k - 1))).filter (fun i => 0 < i.val) =
        (Finset.univ : Finset (Fin (k - 1))).erase ⟨0, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hpos hEq; have := congrArg Fin.val hEq; dsimp at this; omega
      · intro hne; by_contra h0; apply hne; exact Fin.ext (by dsimp; omega)
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hS1, hS2, hS3]; ring

/-- Helper notation for the exact centered digram covariance on `Fin k → Bool`. -/
noncomputable def digramCov (k : ℕ) (a b c d : Bool) : ℝ :=
  ssrwExp k (fun w => ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
      ((wordDigramCount c d w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4))

/-- **Theorem 3.2 (`digram_covariance_matrix_exact`) — Exact Closed-Form `4 × 4` Digram Covariance Matrix**:
For EVERY `k ≥ 2`:
- `Var(N_{00}) = Var(N_{11}) = (5k - 7) / 16`,
- `Var(N_{01}) = Var(N_{10}) = (k + 1) / 16`,
- `Cov(N_{01}, N_{10}) = (k - 3) / 16`,
- `Cov(N_{00}, N_{11}) = -(3k - 5) / 16`,
- `Cov(N_{00}, N_{01}) = Cov(N_{00}, N_{10}) = Cov(N_{11}, N_{01}) = Cov(N_{11}, N_{10}) = -(k - 1) / 16`! -/
theorem digram_covariance_matrix_exact {k : ℕ} (hk : 2 ≤ k) :
    digramCov k false false false false = (5 * (k : ℝ) - 7) / 16 ∧
    digramCov k true true true true = (5 * (k : ℝ) - 7) / 16 ∧
    digramCov k false true false true = ((k : ℝ) + 1) / 16 ∧
    digramCov k true false true false = ((k : ℝ) + 1) / 16 ∧
    digramCov k false true true false = ((k : ℝ) - 3) / 16 ∧
    digramCov k false false true true = -(3 * (k : ℝ) - 5) / 16 ∧
    digramCov k false false false true = -((k : ℝ) - 1) / 16 ∧
    digramCov k false false true false = -((k : ℝ) - 1) / 16 ∧
    digramCov k true true false true = -((k : ℝ) - 1) / 16 ∧
    digramCov k true true true false = -((k : ℝ) - 1) / 16 := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_ofNat]
  unfold digramCov
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ssrwExp_wordDigram_cov_unified hk, hk1, hk2]; norm_num; ring)

/-- **Theorem 3.3 (`digram_asymptotic_ratios_and_correlations`) — Exact `5×` Variance Amplification,
Perfect `+1` Eulerian Lock-Step, `-3/5` Anti-Correlation, & `-1/√5` Cross-Correlation**:
1. `Var(N_{11}) / Var(N_{01}) = (5k - 7) / (k + 1) → 5`,
2. `Corr(N_{01}, N_{10}) = (k - 3) / (k + 1) → 1`,
3. `Corr(N_{00}, N_{11}) = -(3k - 5) / (5k - 7) → -(3 / 5)`,
4. `Corr(N_{00}, N_{01}) = -(k - 1) / √((5k - 7) * (k + 1)) → -(1 / √5)`! -/
theorem digram_asymptotic_ratios_and_correlations :
    (∀ {k : ℕ}, 2 ≤ k →
      digramCov k true true true true / digramCov k false true false true =
        (5 * (k : ℝ) - 7) / ((k : ℝ) + 1) ∧
      digramCov k false true true false /
        Real.sqrt (digramCov k false true false true * digramCov k true false true false) =
        ((k : ℝ) - 3) / ((k : ℝ) + 1) ∧
      digramCov k false false true true /
        Real.sqrt (digramCov k false false false false * digramCov k true true true true) =
        -(3 * (k : ℝ) - 5) / (5 * (k : ℝ) - 7) ∧
      digramCov k false false false true /
        Real.sqrt (digramCov k false false false false * digramCov k false true false true) =
        -((k : ℝ) - 1) / Real.sqrt ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1))) ∧
    Filter.Tendsto (fun k : ℕ => digramCov k true true true true / digramCov k false true false true)
      Filter.atTop (nhds 5) ∧
    Filter.Tendsto (fun k : ℕ => digramCov k false true true false /
        Real.sqrt (digramCov k false true false true * digramCov k true false true false))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k : ℕ => digramCov k false false true true /
        Real.sqrt (digramCov k false false false false * digramCov k true true true true))
      Filter.atTop (nhds (-(3 / 5))) ∧
    Filter.Tendsto (fun k : ℕ => digramCov k false false false true /
        Real.sqrt (digramCov k false false false false * digramCov k false true false true))
      Filter.atTop (nhds (-(1 / Real.sqrt 5))) := by
  have hexact : ∀ {k : ℕ}, 2 ≤ k →
      digramCov k true true true true / digramCov k false true false true =
        (5 * (k : ℝ) - 7) / ((k : ℝ) + 1) ∧
      digramCov k false true true false /
        Real.sqrt (digramCov k false true false true * digramCov k true false true false) =
        ((k : ℝ) - 3) / ((k : ℝ) + 1) ∧
      digramCov k false false true true /
        Real.sqrt (digramCov k false false false false * digramCov k true true true true) =
        -(3 * (k : ℝ) - 5) / (5 * (k : ℝ) - 7) ∧
      digramCov k false false false true /
        Real.sqrt (digramCov k false false false false * digramCov k false true false true) =
        -((k : ℝ) - 1) / Real.sqrt ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) := by
    intro k hk
    have hm := digram_covariance_matrix_exact hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h5pos : 0 < 5 * (k : ℝ) - 7 := by linarith only [hk2]
    have hk1pos : 0 < (k : ℝ) + 1 := by linarith only [hk2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm.2.1, hm.2.2.1]; field_simp [hk1pos.ne']
    · rw [hm.2.2.2.2.1, hm.2.2.1, hm.2.2.2.1, ← sq, Real.sqrt_sq (by positivity)]; field_simp [hk1pos.ne']
    · rw [hm.2.2.2.2.2.1, hm.1, hm.2.1, ← sq, Real.sqrt_sq (by positivity)]; field_simp [h5pos.ne']
    · rw [hm.2.2.2.2.2.2.1, hm.1, hm.2.2.1]
      have hmul : (5 * (k : ℝ) - 7) / 16 * (((k : ℝ) + 1) / 16) = ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) / 16 ^ 2 := by ring
      rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      have hne : Real.sqrt ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
  have hinv0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨hexact, ?_, ?_, ?_, ?_⟩
  · have hnum : Filter.Tendsto (fun k : ℕ => 5 - 7 * ((1 : ℝ) / (k : ℝ))) Filter.atTop (nhds 5) := by
      have h := (tendsto_const_nhds (x := (5 : ℝ))).sub (hinv0.const_mul 7)
      rwa [mul_zero, sub_zero] at h
    have hden : Filter.Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv0
      rwa [add_zero] at h
    have hlim : Filter.Tendsto (fun k : ℕ => (5 - 7 * ((1 : ℝ) / (k : ℝ))) / (1 + (1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 5) := by
      have h := hnum.div hden one_ne_zero; rwa [div_one] at h
    refine hlim.congr' ((Filter.eventually_ge_atTop 2).mono fun k hk => ?_)
    dsimp only; rw [(hexact hk).1]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  · have hnum : Filter.Tendsto (fun k : ℕ => 1 - 3 * ((1 : ℝ) / (k : ℝ))) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv0.const_mul 3)
      rwa [mul_zero, sub_zero] at h
    have hden : Filter.Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv0
      rwa [add_zero] at h
    have hlim : Filter.Tendsto (fun k : ℕ => (1 - 3 * ((1 : ℝ) / (k : ℝ))) / (1 + (1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 1) := by
      have h := hnum.div hden one_ne_zero; rwa [div_one] at h
    refine hlim.congr' ((Filter.eventually_ge_atTop 2).mono fun k hk => ?_)
    dsimp only; rw [(hexact hk).2.1]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  · have hnum : Filter.Tendsto (fun k : ℕ => -(3 - 5 * ((1 : ℝ) / (k : ℝ)))) Filter.atTop (nhds (-3)) := by
      have h := ((tendsto_const_nhds (x := (3 : ℝ))).sub (hinv0.const_mul 5)).neg
      rwa [mul_zero, sub_zero] at h
    have hden : Filter.Tendsto (fun k : ℕ => 5 - 7 * ((1 : ℝ) / (k : ℝ))) Filter.atTop (nhds 5) := by
      have h := (tendsto_const_nhds (x := (5 : ℝ))).sub (hinv0.const_mul 7)
      rwa [mul_zero, sub_zero] at h
    have hlim : Filter.Tendsto (fun k : ℕ => -(3 - 5 * ((1 : ℝ) / (k : ℝ))) / (5 - 7 * ((1 : ℝ) / (k : ℝ))))
        Filter.atTop (nhds (-(3 / 5))) := by
      have h := hnum.div hden (by norm_num : (5 : ℝ) ≠ 0)
      rwa [neg_div] at h
    refine hlim.congr' ((Filter.eventually_ge_atTop 2).mono fun k hk => ?_)
    dsimp only; rw [(hexact hk).2.2.1]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  · have hnum : Filter.Tendsto (fun k : ℕ => -(1 - (1 : ℝ) / (k : ℝ))) Filter.atTop (nhds (-1)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).neg
      rwa [sub_zero] at h
    have hrad : Filter.Tendsto (fun k : ℕ => (5 - 7 * ((1 : ℝ) / (k : ℝ))) * (1 + (1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 5) := by
      have h1 : Filter.Tendsto (fun k : ℕ => 5 - 7 * ((1 : ℝ) / (k : ℝ))) Filter.atTop (nhds 5) := by
        have h := (tendsto_const_nhds (x := (5 : ℝ))).sub (hinv0.const_mul 7)
        rwa [mul_zero, sub_zero] at h
      have h2 : Filter.Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv0
        rwa [add_zero] at h
      have h := h1.mul h2; rwa [mul_one] at h
    have hden : Filter.Tendsto (fun k : ℕ => Real.sqrt ((5 - 7 * ((1 : ℝ) / (k : ℝ))) * (1 + (1 : ℝ) / (k : ℝ))))
        Filter.atTop (nhds (Real.sqrt 5)) := hrad.sqrt
    have hlim : Filter.Tendsto (fun k : ℕ =>
        -(1 - (1 : ℝ) / (k : ℝ)) / Real.sqrt ((5 - 7 * ((1 : ℝ) / (k : ℝ))) * (1 + (1 : ℝ) / (k : ℝ))))
        Filter.atTop (nhds (-(1 / Real.sqrt 5))) := by
      have h := hnum.div hden (Real.sqrt_pos.mpr (by norm_num)).ne'
      rwa [neg_div] at h
    refine hlim.congr' ((Filter.eventually_ge_atTop 2).mono fun k hk => ?_)
    dsimp only; rw [(hexact hk).2.2.2]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrad_eq : Real.sqrt ((5 - 7 * (1 / (k : ℝ))) * (1 + 1 / (k : ℝ))) =
        Real.sqrt ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) / (k : ℝ) := by
      have h1 : (5 - 7 * (1 / (k : ℝ))) * (1 + 1 / (k : ℝ)) =
          ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [h1, Real.sqrt_div (by nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]),
        Real.sqrt_sq hk_pos.le]
    rw [hrad_eq]
    have hrt_ne : Real.sqrt ((5 * (k : ℝ) - 7) * ((k : ℝ) + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])).ne'
    field_simp [hk_pos.ne', hrt_ne]

/-! ### 3.2 Exact `2 × 2` Transfer-Matrix Bivariate MGF & 2D Asymptotic Gaussian Independence -/

/-- Exact `2 × 2` transfer matrix `M(u, v) = [[1, e^{u+v}], [e^v, e^u]]` for the bivariate MGF of `(O_k, Sw_k)`. -/
noncomputable def mgfTransferMatrix (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, Real.exp (u + v); Real.exp v, Real.exp u]

/-- Bivariate MGF `M_k(u, v) = 𝔼[exp(u * O_k + v * Sw_k)]` on `Fin k → Bool`. -/
noncomputable def bivariateMGF (k : ℕ) (u v : ℝ) : ℝ :=
  ssrwExp k (fun w => Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ)))

private theorem wordOddCount_snoc {m : ℕ} (w : Fin (m + 1) → Bool) :
    wordOddCount w = wordOddCount (fun i : Fin m => w i.castSucc) +
      (if w (Fin.last m) = true then 1 else 0) := by
  have h1 : (wordOddCount w : ℤ) =
      (wordOddCount (fun i : Fin m => w i.castSucc) : ℤ) + boolInt (w (Fin.last m)) := by
    rw [← sum_boolInt_eq_wordOddCount, ← sum_boolInt_eq_wordOddCount, Fin.sum_univ_castSucc]
  unfold boolInt at h1
  cases hlast : w (Fin.last m)
  · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢; exact_mod_cast h1
  · simp only [hlast, ↓reduceIte] at h1 ⊢; omega

private theorem wordSwitchCount_snoc {m : ℕ} (w : Fin (m + 2) → Bool) :
    wordSwitchCount w = wordSwitchCount (fun i : Fin (m + 1) => w i.castSucc) +
      (if w ⟨m, by omega⟩ ≠ w ⟨m + 1, by omega⟩ then 1 else 0) := by
  unfold wordSwitchCount
  have hsum : ∀ (n : ℕ) (p : Fin n → Prop) [DecidablePred p],
      ((Finset.univ : Finset (Fin n)).filter p).card = ∑ i : Fin n, if p i then 1 else 0 := by
    intro n p _; rw [Finset.sum_boole]; simp
  rw [hsum, hsum]
  change (∑ i : Fin (m + 1), if w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ then 1 else 0) =
    (∑ i : Fin m, if w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩ then 1 else 0) +
    (if w ⟨m, by omega⟩ ≠ w ⟨m + 1, by omega⟩ then 1 else 0)
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- **Theorem 3.4 (`bivariateMGF_eq_matrix_pow`) — Exact `2 × 2` Transfer-Matrix Representation**:
For EVERY `k ≥ 1` and EVERY `u v : ℝ`:
`bivariateMGF k u v = (1 / 2^k) * ∑ i : Fin 2, ∑ j : Fin 2, (if i = 0 then 1 else exp u) * (mgfTransferMatrix u v ^ (k - 1)) i j`! -/
theorem bivariateMGF_eq_matrix_pow {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    bivariateMGF k u v =
      (1 / (2 : ℝ) ^ k) *
        ∑ i : Fin 2, ∑ j : Fin 2,
          (if i = 0 then (1 : ℝ) else Real.exp u) * (mgfTransferMatrix u v ^ (k - 1)) i j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Track the two endpoint sums `(A_m, B_m)` for words ending in `false` (`j = 0`) vs `true` (`j = 1`)!
  let endSum (n : ℕ) (b : Bool) : ℝ :=
    ∑ w ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)).filter (fun w => w (Fin.last n) = b),
      Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))
  have hvec : ∀ n : ℕ,
      endSum n false = ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else Real.exp u) * (mgfTransferMatrix u v ^ n) i 0 ∧
      endSum n true = ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else Real.exp u) * (mgfTransferMatrix u v ^ n) i 1 := by
    intro n
    induction n with
    | zero =>
        have hf0 : (Finset.univ : Finset (Fin 1 → Bool)).filter (fun w => w (Fin.last 0) = false) =
            {fun _ => false} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => h ▸ rfl⟩
        have ht0 : (Finset.univ : Finset (Fin 1 → Bool)).filter (fun w => w (Fin.last 0) = true) =
            {fun _ => true} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => h ▸ rfl⟩
        have hO0 : wordOddCount (fun _ : Fin 1 => false) = 0 := by unfold wordOddCount; simp
        have hO1 : wordOddCount (fun _ : Fin 1 => true) = 1 := by unfold wordOddCount; simp
        have hSw0 : wordSwitchCount (fun _ : Fin 1 => false) = 0 := by unfold wordSwitchCount; simp
        have hSw1 : wordSwitchCount (fun _ : Fin 1 => true) = 0 := by unfold wordSwitchCount; simp
        constructor
        · dsimp only [endSum]; rw [hf0, Finset.sum_singleton, hO0, hSw0]; simp [Fin.sum_univ_two]
        · dsimp only [endSum]; rw [ht0, Finset.sum_singleton, hO1, hSw1]; simp [Fin.sum_univ_two]
    | succ n ih =>
        have hstep_rec : ∀ b : Bool,
            endSum (n + 1) b =
              endSum n false * (if b = false then 1 else Real.exp (u + v)) +
              endSum n true * (if b = false then Real.exp v else Real.exp u) := by
          intro b
          let S := (Finset.univ : Finset (Fin (n + 2) → Bool)).filter (fun w => w (Fin.last (n + 1)) = b)
          let S0 := S.filter (fun w => w ⟨n, by omega⟩ = false)
          let S1 := S.filter (fun w => w ⟨n, by omega⟩ = true)
          have hsp : endSum (n + 1) b =
              (∑ w ∈ S0, Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))) +
              (∑ w ∈ S1, Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))) := by
            dsimp only [endSum]
            rw [← Finset.sum_union]
            · congr 1; ext w; simp only [S0, S1, S, Finset.mem_union, Finset.mem_filter]
              cases w ⟨n, by omega⟩ <;> simp
            · rw [Finset.disjoint_left]; intro w h1 h2
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              rw [h1'] at h2'; exact Bool.false_ne_true h2'
          have hS0 : (∑ w ∈ S0, Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))) =
              endSum n false * (if b = false then 1 else Real.exp (u + v)) := by
            dsimp only [endSum]; rw [Finset.sum_mul]
            refine Finset.sum_bij (fun w _ => fun i : Fin (n + 1) => w i.castSucc) ?_ ?_ ?_ ?_
            · intro w hw
              have hprev := (Finset.mem_filter.mp hw).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩
            · intro w₁ h1 w₂ h2 hEq
              have hb₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              have hb₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              funext i; refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
              exact hb₁.trans hb₂.symm
            · intro w' hw'
              let w : Fin (n + 2) → Bool := Fin.snoc w' b
              have htail : (fun i : Fin (n + 1) => w i.castSucc) = w' := by funext i; simp [w]
              have hlast : w (Fin.last (n + 1)) = b := by simp [w]
              have hprev : w ⟨n, by omega⟩ = false := by
                have h := (Finset.mem_filter.mp hw').2
                have hcast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := rfl
                rw [hcast]; dsimp only [w]; rw [Fin.snoc_castSucc]; exact h
              exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩, hprev⟩, htail⟩
            · intro w hw
              have hlast := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
              have hlast' : w ⟨n + 1, by omega⟩ = b := hlast
              have hprev := (Finset.mem_filter.mp hw).2
              rw [wordOddCount_snoc w, wordSwitchCount_snoc w, hlast, hlast', hprev]
              cases b
              · simp
              · simp; rw [← Real.exp_add]; congr 1; ring
          have hS1 : (∑ w ∈ S1, Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))) =
              endSum n true * (if b = false then Real.exp v else Real.exp u) := by
            dsimp only [endSum]; rw [Finset.sum_mul]
            refine Finset.sum_bij (fun w _ => fun i : Fin (n + 1) => w i.castSucc) ?_ ?_ ?_ ?_
            · intro w hw
              have hprev := (Finset.mem_filter.mp hw).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩
            · intro w₁ h1 w₂ h2 hEq
              have hb₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              have hb₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              funext i; refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
              exact hb₁.trans hb₂.symm
            · intro w' hw'
              let w : Fin (n + 2) → Bool := Fin.snoc w' b
              have htail : (fun i : Fin (n + 1) => w i.castSucc) = w' := by funext i; simp [w]
              have hlast : w (Fin.last (n + 1)) = b := by simp [w]
              have hprev : w ⟨n, by omega⟩ = true := by
                have h := (Finset.mem_filter.mp hw').2
                have hcast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := rfl
                rw [hcast]; dsimp only [w]; rw [Fin.snoc_castSucc]; exact h
              exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩, hprev⟩, htail⟩
            · intro w hw
              have hlast := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
              have hlast' : w ⟨n + 1, by omega⟩ = b := hlast
              have hprev := (Finset.mem_filter.mp hw).2
              rw [wordOddCount_snoc w, wordSwitchCount_snoc w, hlast, hlast', hprev]
              cases b
              · simp; rw [← Real.exp_add]; congr 1; ring
              · simp; rw [← Real.exp_add]; congr 1; ring
          rw [hsp, hS0, hS1]
        constructor
        · rw [hstep_rec false, ih.1, ih.2]
          simp only [↓reduceIte, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, mgfTransferMatrix,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        · rw [hstep_rec true, ih.1, ih.2]
          simp only [Bool.true_eq_false, ↓reduceIte, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, mgfTransferMatrix,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
  have htot : (∑ w : Fin (m + 1) → Bool, Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ))) =
      endSum m false + endSum m true := by
    dsimp only [endSum]
    rw [← Finset.sum_union]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases w (Fin.last m) <;> simp
    · rw [Finset.disjoint_left]; intro w h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.false_ne_true h2'
  unfold bivariateMGF ssrwExp
  rw [htot, (hvec m).1, (hvec m).2, one_div_mul_eq_div]
  congr 1
  simp only [Fin.sum_univ_two]; ring

private theorem mgfTransferMatrix_cayley_hamilton (u v : ℝ) :
    mgfTransferMatrix u v ^ 2 =
      (1 + Real.exp u) • mgfTransferMatrix u v - (Real.exp u * (1 - Real.exp (2 * v))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h2v : Real.exp (2 * v) = Real.exp v * Real.exp v := by rw [← Real.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mgfTransferMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, h2v] <;> ring

/-- Exact 2-step linear recurrence for the bivariate MGF `M_k(u, v)` (via Cayley–Hamilton on `mgfTransferMatrix`). -/
theorem bivariateMGF_recurrence {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    bivariateMGF (k + 2) u v =
      ((1 + Real.exp u) / 2) * bivariateMGF (k + 1) u v -
        (Real.exp u * (1 - Real.exp (2 * v)) / 4) * bivariateMGF k u v := by
  rw [bivariateMGF_eq_matrix_pow (by omega : 1 ≤ k + 2),
    bivariateMGF_eq_matrix_pow (by omega : 1 ≤ k + 1),
    bivariateMGF_eq_matrix_pow hk]
  have hpow : mgfTransferMatrix u v ^ (k + 2 - 1) =
      (1 + Real.exp u) • (mgfTransferMatrix u v ^ (k + 1 - 1)) -
      (Real.exp u * (1 - Real.exp (2 * v))) • (mgfTransferMatrix u v ^ (k - 1)) := by
    have h1 : k + 2 - 1 = (k - 1) + 2 := by omega
    have h2 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [h1, h2, pow_add, mgfTransferMatrix_cayley_hamilton, mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
  rw [hpow]
  have h2pow1 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
  have h2pow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [h2pow1, h2pow2]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Centered bivariate MGF `C_k(u, v) = 𝔼[exp(u * (O_k - k/2) + v * (Sw_k - (k-1)/2))]`. -/
noncomputable def centeredBivariateMGF (k : ℕ) (u v : ℝ) : ℝ :=
  Real.exp (-(u * (k : ℝ) / 2 + v * ((k - 1 : ℕ) : ℝ) / 2)) * bivariateMGF k u v

private theorem centeredBivariateMGF_eq_exp {k : ℕ} (_hk : 1 ≤ k) (u v : ℝ) :
    centeredBivariateMGF k u v =
      ssrwExp k (fun w => Real.exp (u * ((wordOddCount w : ℝ) - (k : ℝ) / 2) +
        v * ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2))) := by
  unfold centeredBivariateMGF bivariateMGF
  rw [← ssrwExp_const_mul_pr]
  congr 1; funext w; rw [← Real.exp_add]; congr 1; ring

private theorem centeredBivariateMGF_one (u v : ℝ) :
    centeredBivariateMGF 1 u v = Real.cosh (u / 2) := by
  unfold centeredBivariateMGF
  rw [bivariateMGF_eq_matrix_pow le_rfl]
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, Nat.cast_zero, zero_div, add_zero,
    Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero,
    zero_add, mul_zero]
  rw [Real.cosh_eq]
  have he : Real.exp (-(u / 2)) * Real.exp u = Real.exp (u / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(u / 2)) * (1 / 2 * (1 + Real.exp u))
      = (Real.exp (-(u / 2)) * Real.exp u + Real.exp (-(u / 2))) / 2 := by ring
    _ = (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 := by rw [he]

private theorem centeredBivariateMGF_two (u v : ℝ) :
    centeredBivariateMGF 2 u v =
      (1 / 2 : ℝ) * Real.exp (-v / 2) * Real.cosh u + (1 / 2 : ℝ) * Real.exp (v / 2) := by
  unfold centeredBivariateMGF
  rw [bivariateMGF_eq_matrix_pow (by decide : 1 ≤ 2)]
  simp only [show 2 - 1 = 1 by decide, pow_one, Nat.cast_ofNat, Nat.cast_one, Fin.sum_univ_two,
    mgfTransferMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ↓reduceIte, Fin.isValue, Fin.reduceEq]
  rw [Real.cosh_eq]
  have he1 : Real.exp (-(u * 2 / 2 + v * 1 / 2)) = Real.exp (-u - v / 2) := by congr 1; ring
  have he2 : Real.exp (-u - v / 2) * Real.exp (u + v) = Real.exp (v / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-u - v / 2) * (Real.exp u * Real.exp v) = Real.exp (v / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (-u - v / 2) * (Real.exp u * Real.exp u) = Real.exp (u - v / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he5 : Real.exp (-v / 2) * Real.exp u = Real.exp (u - v / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he6 : Real.exp (-v / 2) * Real.exp (-u) = Real.exp (-u - v / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1]
  have hL : Real.exp (-u - v / 2) * (1 / (2 : ℝ) ^ 2 *
      (1 * 1 + 1 * Real.exp (u + v) + (Real.exp u * Real.exp v + Real.exp u * Real.exp u))) =
      (1 / 4) * (Real.exp (-u - v / 2) + Real.exp (-u - v / 2) * Real.exp (u + v) +
        Real.exp (-u - v / 2) * (Real.exp u * Real.exp v) +
        Real.exp (-u - v / 2) * (Real.exp u * Real.exp u)) := by ring
  rw [hL, he2, he3, he4]
  have hR : (1 / 2 : ℝ) * Real.exp (-v / 2) * ((Real.exp u + Real.exp (-u)) / 2) + (1 / 2) * Real.exp (v / 2) =
      (1 / 4) * (Real.exp (-v / 2) * Real.exp (-u) + Real.exp (v / 2) + Real.exp (v / 2) +
        Real.exp (-v / 2) * Real.exp u) := by ring
  rw [hR, he5, he6]

private theorem centeredBivariateMGF_recurrence {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    centeredBivariateMGF (k + 2) u v =
      (Real.exp (-v / 2) * Real.cosh (u / 2)) * centeredBivariateMGF (k + 1) u v +
        ((1 / 2 : ℝ) * Real.sinh v) * centeredBivariateMGF k u v := by
  unfold centeredBivariateMGF
  rw [bivariateMGF_recurrence hk u v]
  have hk1 : ((k + 2 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 2 := by
    have : k + 2 - 1 = (k - 1) + 2 := by omega
    rw [this]; push_cast; ring
  have hk2 : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    have : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [this]; push_cast; ring
  rw [hk1, hk2]
  have hA : Real.exp (-(u * ((k + 2 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) *
        ((1 + Real.exp u) / 2) =
      (Real.exp (-v / 2) * Real.cosh (u / 2)) *
        Real.exp (-(u * ((k + 1 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 1) / 2)) := by
    rw [Real.cosh_eq]; push_cast
    have he1 : Real.exp (-(u * ((k : ℝ) + 2) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) =
        Real.exp (-u / 2 - v / 2) * Real.exp (-(u * ((k : ℝ) + 1) / 2 + v * (((k - 1 : ℕ) : ℝ) + 1) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-u / 2 - v / 2) * ((1 + Real.exp u) / 2) =
        Real.exp (-v / 2) * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) := by
      have ha : Real.exp (-u / 2 - v / 2) = Real.exp (-v / 2) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-u / 2 - v / 2) * Real.exp u = Real.exp (-v / 2) * Real.exp (u / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-u / 2 - v / 2) * ((1 + Real.exp u) / 2)
          = (Real.exp (-u / 2 - v / 2) * Real.exp u + Real.exp (-u / 2 - v / 2)) / 2 := by ring
        _ = (Real.exp (-v / 2) * Real.exp (u / 2) + Real.exp (-v / 2) * Real.exp (-(u / 2))) / 2 := by rw [hb, ha]
        _ = Real.exp (-v / 2) * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) := by ring
    rw [he1, mul_right_comm, he2]
  have hB : Real.exp (-(u * ((k + 2 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) *
        (Real.exp u * (1 - Real.exp (2 * v)) / 4) =
      -((1 / 2 : ℝ) * Real.sinh v) *
        Real.exp (-(u * (k : ℝ) / 2 + v * ((k - 1 : ℕ) : ℝ) / 2)) := by
    rw [Real.sinh_eq]; push_cast
    have he1 : Real.exp (-(u * ((k : ℝ) + 2) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) =
        Real.exp (-u - v) * Real.exp (-(u * (k : ℝ) / 2 + v * ((k - 1 : ℕ) : ℝ) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-u - v) * (Real.exp u * (1 - Real.exp (2 * v)) / 4) =
        -((1 / 2 : ℝ) * ((Real.exp v - Real.exp (-v)) / 2)) := by
      have ha : Real.exp (-u - v) * Real.exp u = Real.exp (-v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-v) * Real.exp (2 * v) = Real.exp v := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-u - v) * (Real.exp u * (1 - Real.exp (2 * v)) / 4)
          = (Real.exp (-u - v) * Real.exp u) * (1 - Real.exp (2 * v)) / 4 := by ring
        _ = (Real.exp (-v) - Real.exp (-v) * Real.exp (2 * v)) / 4 := by rw [ha]; ring
        _ = (Real.exp (-v) - Real.exp v) / 4 := by rw [hb]
        _ = -((1 / 2 : ℝ) * ((Real.exp v - Real.exp (-v)) / 2)) := by ring
    rw [he1, mul_right_comm, he2]
  calc Real.exp (-(u * ((k + 2 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) *
        (((1 + Real.exp u) / 2) * bivariateMGF (k + 1) u v -
          (Real.exp u * (1 - Real.exp (2 * v)) / 4) * bivariateMGF k u v)
      = (Real.exp (-(u * ((k + 2 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) *
          ((1 + Real.exp u) / 2)) * bivariateMGF (k + 1) u v -
        (Real.exp (-(u * ((k + 2 : ℕ) : ℝ) / 2 + v * (((k - 1 : ℕ) : ℝ) + 2) / 2)) *
          (Real.exp u * (1 - Real.exp (2 * v)) / 4)) * bivariateMGF k u v := by ring
    _ = _ := by rw [hA, hB]; ring

/-- Exact closed-form Binet eigenvalue formula for `centeredBivariateMGF k u v` (`k ≥ 1`). -/
theorem centeredBivariateMGF_binet {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    let trB : ℝ := Real.exp (-v / 2) * Real.cosh (u / 2)
    let disc : ℝ := Real.exp (-v) * Real.sinh (u / 2) ^ 2 + Real.exp v
    let lamP : ℝ := (trB + Real.sqrt disc) / 2
    let lamM : ℝ := (trB - Real.sqrt disc) / 2
    let cP : ℝ := (centeredBivariateMGF 2 u v - centeredBivariateMGF 1 u v * lamM) / (lamP - lamM)
    let cM : ℝ := (centeredBivariateMGF 1 u v * lamP - centeredBivariateMGF 2 u v) / (lamP - lamM)
    centeredBivariateMGF k u v = cP * lamP ^ (k - 1) + cM * lamM ^ (k - 1) := by
  set trB : ℝ := Real.exp (-v / 2) * Real.cosh (u / 2)
  set disc : ℝ := Real.exp (-v) * Real.sinh (u / 2) ^ 2 + Real.exp v
  set lamP : ℝ := (trB + Real.sqrt disc) / 2
  set lamM : ℝ := (trB - Real.sqrt disc) / 2
  set cP : ℝ := (centeredBivariateMGF 2 u v - centeredBivariateMGF 1 u v * lamM) / (lamP - lamM)
  set cM : ℝ := (centeredBivariateMGF 1 u v * lamP - centeredBivariateMGF 2 u v) / (lamP - lamM)
  have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
  have hdiff_ne : lamP - lamM ≠ 0 := by
    have h : lamP - lamM = Real.sqrt disc := by dsimp only [lamP, lamM]; ring
    rw [h]; exact (Real.sqrt_pos.mpr hdisc_pos).ne'
  have hsum : lamP + lamM = trB := by dsimp only [lamP, lamM]; ring
  have hprod : lamP * lamM = -((1 / 2 : ℝ) * Real.sinh v) := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    have hcosh_sq : Real.cosh (u / 2) ^ 2 - Real.sinh (u / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (u / 2)
    have hexp_sq : Real.exp (-v / 2) ^ 2 = Real.exp (-v) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have htr2 : trB ^ 2 - disc = Real.exp (-v) - Real.exp v := by
      dsimp only [trB, disc]; rw [mul_pow, hexp_sq]
      linear_combination Real.exp (-v) * hcosh_sq
    rw [Real.sinh_eq]
    calc lamP * lamM = (trB ^ 2 - Real.sqrt disc ^ 2) / 4 := by dsimp only [lamP, lamM]; ring
      _ = (trB ^ 2 - disc) / 4 := by rw [hsq]
      _ = (Real.exp (-v) - Real.exp v) / 4 := by rw [htr2]
      _ = -((1 / 2 : ℝ) * ((Real.exp v - Real.exp (-v)) / 2)) := by ring
  -- Two-step strong induction on `m = k - 1`:
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpair : ∀ n : ℕ,
      centeredBivariateMGF (n + 1) u v = cP * lamP ^ n + cM * lamM ^ n ∧
      centeredBivariateMGF (n + 2) u v = cP * lamP ^ (n + 1) + cM * lamM ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
        constructor
        · simp only [pow_zero, mul_one]; dsimp only [cP, cM]; field_simp [hdiff_ne]; ring
        · simp only [zero_add, pow_one]; dsimp only [cP, cM]; field_simp [hdiff_ne]; ring
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [centeredBivariateMGF_recurrence (by omega : 1 ≤ n + 1) u v, ih.2, ih.1]
        have hrootP : lamP ^ 2 = trB * lamP + (1 / 2 : ℝ) * Real.sinh v := by
          linear_combination lamP * hsum.symm - hprod
        have hrootM : lamM ^ 2 = trB * lamM + (1 / 2 : ℝ) * Real.sinh v := by
          linear_combination lamM * hsum.symm - hprod
        calc trB * (cP * lamP ^ (n + 1) + cM * lamM ^ (n + 1)) +
              (1 / 2 : ℝ) * Real.sinh v * (cP * lamP ^ n + cM * lamM ^ n)
            = cP * lamP ^ n * (trB * lamP + (1 / 2 : ℝ) * Real.sinh v) +
              cM * lamM ^ n * (trB * lamM + (1 / 2 : ℝ) * Real.sinh v) := by ring
          _ = cP * lamP ^ n * lamP ^ 2 + cM * lamM ^ n * lamM ^ 2 := by rw [← hrootP, ← hrootM]
          _ = cP * lamP ^ (n + 2) + cM * lamM ^ (n + 2) := by ring
  exact (hpair m).1

private theorem exp_quad_err {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound (show |x| ≤ 1 by linarith only [hx]) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hfact : |x| ^ 3 * (4 / 18 : ℝ) ≤ |x| ^ 3 := by
    have hnn : 0 ≤ |x| ^ 3 := by positivity
    nlinarith only [hnn]
  have heq : (1 + x + x ^ 2 / 2 : ℝ) = 1 + x + x ^ 2 / 2 := rfl
  linarith only [hb, hfact]

private theorem log_one_add_err {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith only [(abs_le.mp hx).1]
  have h1 : Real.log (1 + x) ≤ x := by linarith only [Real.log_le_sub_one_of_pos hpos]
  have h2 : x / (1 + x) ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hsub : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [hpos.ne']; ring
    have hneg : -(-x / (1 + x)) = x / (1 + x) := by ring
    linarith only [hinv, hsub, hneg]
  have hdiff : x - x / (1 + x) = x ^ 2 / (1 + x) := by field_simp [hpos.ne']; ring
  have hge_half : (1 / 2 : ℝ) ≤ 1 + x := by linarith only [(abs_le.mp hx).1]
  have hq : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith only [hge_half, sq_nonneg x]
  rw [abs_le]; constructor <;> linarith only [h1, h2, hdiff, hq, sq_nonneg x]

/-- **Theorem 3.5 (`tendsto_bivariateMGF_gaussian_indep`) — Exact 2D Asymptotic Gaussian Independence
via Transfer-Matrix Bivariate MGF**:
For EVERY `(t₁, t₂) ∈ ℝ²`, EVEN THOUGH `O_k` and `Sw_k` are strictly dependent at every finite `k ≥ 2`,
the standardized bivariate MGF converges to the EXACT independent 2D standard Gaussian MGF:
`𝔼[exp(t₁ * (2 O_k - k) / √k + t₂ * (2 Sw_k - (k - 1)) / √(k - 1))] → exp((t₁^2 + t₂^2) / 2)`! -/
theorem tendsto_bivariateMGF_gaussian_indep (t₁ t₂ : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ssrwExp k (fun w =>
          Real.exp (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
  let u : ℕ → ℝ := fun k => 2 * t₁ / Real.sqrt (k : ℝ)
  let v : ℕ → ℝ := fun k => 2 * t₂ / Real.sqrt ((k - 1 : ℕ) : ℝ)
  have hrew : ∀ᶠ k : ℕ in Filter.atTop,
      ssrwExp k (fun w =>
        Real.exp (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))) =
      centeredBivariateMGF k (u k) (v k) := by
    refine (Filter.eventually_ge_atTop 2).mono fun k hk => ?_
    rw [centeredBivariateMGF_eq_exp (by omega)]
    congr 1; funext w; congr 1
    dsimp only [u, v]; ring
  refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  let trB (k : ℕ) : ℝ := Real.exp (-(v k) / 2) * Real.cosh (u k / 2)
  let disc (k : ℕ) : ℝ := Real.exp (-(v k)) * Real.sinh (u k / 2) ^ 2 + Real.exp (v k)
  let lamP (k : ℕ) : ℝ := (trB k + Real.sqrt (disc k)) / 2
  let lamM (k : ℕ) : ℝ := (trB k - Real.sqrt (disc k)) / 2
  let cP (k : ℕ) : ℝ := (centeredBivariateMGF 2 (u k) (v k) - centeredBivariateMGF 1 (u k) (v k) * lamM k) / (lamP k - lamM k)
  let cM (k : ℕ) : ℝ := (centeredBivariateMGF 1 (u k) (v k) * lamP k - centeredBivariateMGF 2 (u k) (v k)) / (lamP k - lamM k)
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hv0 : Filter.Tendsto v Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsub)
  have hu_half0 : Filter.Tendsto (fun k => u k / 2) Filter.atTop (nhds 0) := by
    have h := hu0.div_const 2; norm_num at h; exact h
  have hv_neg0 : Filter.Tendsto (fun k => -(v k)) Filter.atTop (nhds 0) := by
    have h := hv0.neg; norm_num at h; exact h
  have hv_nhalf0 : Filter.Tendsto (fun k => -(v k) / 2) Filter.atTop (nhds 0) := by
    have h := hv_neg0.div_const 2; norm_num at h; exact h
  have hv_half0 : Filter.Tendsto (fun k => v k / 2) Filter.atTop (nhds 0) := by
    have h := hv0.div_const 2; norm_num at h; exact h
  have htr1 : Filter.Tendsto trB Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k => Real.exp (-(v k) / 2)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hv_nhalf0; rwa [Real.exp_zero] at h
    have h2 : Filter.Tendsto (fun k => Real.cosh (u k / 2)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_cosh.tendsto 0).comp hu_half0; rwa [Real.cosh_zero] at h
    have h := h1.mul h2; rwa [mul_one] at h
  have hdisc1 : Filter.Tendsto disc Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k => Real.exp (-(v k))) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hv_neg0; rwa [Real.exp_zero] at h
    have h2 : Filter.Tendsto (fun k => Real.sinh (u k / 2) ^ 2) Filter.atTop (nhds 0) := by
      have ha := ((Real.continuous_sinh.tendsto 0).comp hu_half0).pow 2
      rw [Real.sinh_zero, zero_pow two_ne_zero] at ha; exact ha
    have h3 : Filter.Tendsto (fun k => Real.exp (v k)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hv0; rwa [Real.exp_zero] at h
    have h := (h1.mul h2).add h3; norm_num at h; exact h
  have hrt1 : Filter.Tendsto (fun k => Real.sqrt (disc k)) Filter.atTop (nhds 1) := by
    have h := hdisc1.sqrt; rwa [Real.sqrt_one] at h
  have hlamP1 : Filter.Tendsto lamP Filter.atTop (nhds 1) := by
    have h := (htr1.add hrt1).div_const 2; norm_num at h; exact h
  have hlamM0 : Filter.Tendsto lamM Filter.atTop (nhds 0) := by
    have h := (htr1.sub hrt1).div_const 2; norm_num at h; exact h
  have hM1 : Filter.Tendsto (fun k => centeredBivariateMGF 1 (u k) (v k)) Filter.atTop (nhds 1) := by
    simp_rw [centeredBivariateMGF_one]
    have h := (Real.continuous_cosh.tendsto 0).comp hu_half0; rwa [Real.cosh_zero] at h
  have hM2 : Filter.Tendsto (fun k => centeredBivariateMGF 2 (u k) (v k)) Filter.atTop (nhds 1) := by
    simp_rw [centeredBivariateMGF_two]
    have ha : Filter.Tendsto (fun k => Real.exp (-(v k) / 2)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hv_nhalf0; rwa [Real.exp_zero] at h
    have hb : Filter.Tendsto (fun k => Real.cosh (u k)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_cosh.tendsto 0).comp hu0; rwa [Real.cosh_zero] at h
    have h1 : Filter.Tendsto (fun k => (1 / 2 : ℝ) * Real.exp (-(v k) / 2) * Real.cosh (u k)) Filter.atTop (nhds (1 / 2)) := by
      have h := (ha.const_mul (1 / 2)).mul hb; norm_num at h; exact h
    have hc : Filter.Tendsto (fun k => Real.exp (v k / 2)) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hv_half0; rwa [Real.exp_zero] at h
    have h2 : Filter.Tendsto (fun k => (1 / 2 : ℝ) * Real.exp (v k / 2)) Filter.atTop (nhds (1 / 2)) := by
      have h := hc.const_mul (1 / 2); norm_num at h; exact h
    have h := h1.add h2; norm_num at h; exact h
  have hdiff1 : Filter.Tendsto (fun k => lamP k - lamM k) Filter.atTop (nhds 1) := by
    have h := hlamP1.sub hlamM0; norm_num at h; exact h
  have hcP1 : Filter.Tendsto cP Filter.atTop (nhds 1) := by
    have h := (hM2.sub (hM1.mul hlamM0)).div hdiff1 one_ne_zero; norm_num at h; exact h
  have hcM0 : Filter.Tendsto cM Filter.atTop (nhds 0) := by
    have h := ((hM1.mul hlamP1).sub hM2).div hdiff1 one_ne_zero; norm_num at h; exact h
  have hlamM_pow0 : Filter.Tendsto (fun k => lamM k ^ (k - 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) |>.comp
        (Filter.tendsto_sub_atTop_nat 1))
    have hev := (Metric.tendsto_atTop.mp hlamM0) (1 / 2) (by norm_num)
    rcases hev with ⟨K₀, hK₀⟩
    refine (Filter.eventually_ge_atTop K₀).mono fun k hk => ?_
    have hle : |lamM k| ≤ 1 / 2 := by
      have h := hK₀ k hk; rw [Real.dist_eq, sub_zero] at h; exact h.le
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle (k - 1)
  -- Core quadratic asymptotics: `((k - 1 : ℕ) : ℝ) * (lamP k - 1) → (t₁^2 + t₂^2) / 2`!
  have hlamP_quad : Filter.Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * (lamP k - 1))
      Filter.atTop (nhds ((t₁ ^ 2 + t₂ ^ 2) / 2)) := by
    -- Compute `((k - 1 : ℕ) : ℝ) * (lamP k - 1)` via exact identity:
    -- `lamP - 1 = ((trB - 1) + (√disc - 1)) / 2`, and `√disc - 1 = (disc - 1) / (√disc + 1)`!
    -- Even better: `lamP^2 - trB * lamP = (1/2) sinh v` ⇒ `(lamP - 1) * (lamP + 1 - trB) = (trB - 1) + (1/2) sinh v`!
    -- Wait: check that algebraic identity!!
    -- `(lamP - 1) * (lamP + 1 - trB) = lamP^2 - trB * lamP + trB - 1 = (1/2) sinh v + (trB - 1)`!!
    -- AND `lamP + 1 - trB → 1 + 1 - 1 = 1`!! NO SQUARE-ROOT EXPANSION NEEDED AT ALL!!
    have hden1 : Filter.Tendsto (fun k => lamP k + 1 - trB k) Filter.atTop (nhds 1) := by
      simpa using (hlamP1.add tendsto_const_nhds).sub htr1
    have hnum : Filter.Tendsto
        (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.sinh (v k) + (trB k - 1)))
        Filter.atTop (nhds ((t₁ ^ 2 + t₂ ^ 2) / 2)) := by
      -- Notice `(1/2) sinh v + exp(-v/2) cosh(u/2) - 1 = (1/4)(e^v - e^{-v}) + (1/2) e^{-v/2} (e^{u/2} + e^{-u/2}) - 1`
      -- `= (1/4)(e^v - 1 - v - v^2/2) - (1/4)(e^{-v} - 1 + v - v^2/2) + (1/2) e^{-v/2}((e^{u/2} + e^{-u/2})/2 - 1 - u^2/8)`
      --   `+ (1/2) e^{-v/2} (u^2/8) + (e^{-v/2} - 1 + v/2 - v^2/8) + (v^2/8)`!
      -- Simply substitute `exp_quad_err` on the 4 exponentials `e^v, e^{-v}, e^{(u - v)/2}, e^{(-u - v)/2}`!
      -- Notice `(1/2) sinh v + trB - 1 = (1/4) e^v - (1/4) e^{-v} + (1/2) e^{(u - v)/2} + (1/2) e^{(-u - v)/2} - 1`!
      -- Plugging `1 + x + x^2/2` into each of those 4 terms:
      --   `(1/4)(1 + v + v^2/2) - (1/4)(1 - v + v^2/2) + (1/2)(1 + (u-v)/2 + (u-v)^2/8) + (1/2)(1 + (-u-v)/2 + (-u-v)^2/8) - 1`
      --   `= (u^2 + v^2) / 8` IDENTICALLY!!
      have hquad_id : ∀ a b : ℝ,
          (1 / 4 : ℝ) * (1 + b + b ^ 2 / 2) - (1 / 4) * (1 - b + b ^ 2 / 2) +
          (1 / 2) * (1 + (a - b) / 2 + ((a - b) / 2) ^ 2 / 2) +
          (1 / 2) * (1 + (-a - b) / 2 + ((-a - b) / 2) ^ 2 / 2) - 1 =
          (a ^ 2 + b ^ 2) / 8 := by intro a b; ring
      have hexp_split : ∀ k : ℕ,
          (1 / 2 : ℝ) * Real.sinh (v k) + (trB k - 1) =
          (1 / 4 : ℝ) * Real.exp (v k) - (1 / 4) * Real.exp (-(v k)) +
          (1 / 2) * Real.exp ((u k - v k) / 2) + (1 / 2) * Real.exp ((-u k - v k) / 2) - 1 := by
        intro k; dsimp only [trB]; rw [Real.sinh_eq, Real.cosh_eq]
        have h1 : Real.exp (-(v k) / 2) * Real.exp (u k / 2) = Real.exp ((u k - v k) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(v k) / 2) * Real.exp (-(u k / 2)) = Real.exp ((-u k - v k) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 / 2 : ℝ) * ((Real.exp (v k) - Real.exp (-(v k))) / 2) +
              (Real.exp (-(v k) / 2) * ((Real.exp (u k / 2) + Real.exp (-(u k / 2))) / 2) - 1)
            = (1 / 4) * Real.exp (v k) - (1 / 4) * Real.exp (-(v k)) +
              (1 / 2) * (Real.exp (-(v k) / 2) * Real.exp (u k / 2)) +
              (1 / 2) * (Real.exp (-(v k) / 2) * Real.exp (-(u k / 2))) - 1 := by ring
          _ = _ := by rw [h1, h2]
      have hmain_uv : Filter.Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * ((u k ^ 2 + v k ^ 2) / 8))
          Filter.atTop (nhds ((t₁ ^ 2 + t₂ ^ 2) / 2)) := by
        have hrat : Filter.Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have h1 : Filter.Tendsto (fun k : ℕ => 1 - (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub h0
          refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk => ?_)
          dsimp only
          rw [Nat.cast_sub hk, Nat.cast_one]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk_ne]
        have hlim : Filter.Tendsto (fun k : ℕ => (t₁ ^ 2 / 2) * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) + t₂ ^ 2 / 2)
            Filter.atTop (nhds ((t₁ ^ 2 + t₂ ^ 2) / 2)) := by
          have h := (hrat.const_mul (t₁ ^ 2 / 2)).add_const (t₂ ^ 2 / 2)
          convert h using 2; ring
        refine hlim.congr' ((Filter.eventually_ge_atTop 2).mono fun k hk => ?_)
        dsimp only [u, v]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_pow, div_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      have herr_uv : Filter.Tendsto
          (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * (((1 / 2 : ℝ) * Real.sinh (v k) + (trB k - 1)) -
            (u k ^ 2 + v k ^ 2) / 8)) Filter.atTop (nhds 0) := by
        set M : ℝ := 2 * (|t₁| + |t₂|) + 1
        have hM_pos : 0 < M := by dsimp only [M]; positivity
        have hdom : Filter.Tendsto (fun k : ℕ => (2 * M ^ 3) / Real.sqrt ((k - 1 : ℕ) : ℝ))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)))
        refine squeeze_zero_norm' ?_ hdom
        have hsmall : ∀ᶠ k : ℕ in Filter.atTop, |u k| ≤ 1 / 4 ∧ |v k| ≤ 1 / 4 := by
          have h1 := (Metric.tendsto_atTop.mp hu0) (1 / 4) (by norm_num)
          have h2 := (Metric.tendsto_atTop.mp hv0) (1 / 4) (by norm_num)
          rcases h1 with ⟨K₁, hK₁⟩; rcases h2 with ⟨K₂, hK₂⟩
          refine (Filter.eventually_ge_atTop (max K₁ K₂)).mono fun k hk => ⟨?_, ?_⟩
          · have h := hK₁ k (le_trans (le_max_left _ _) hk); rw [Real.dist_eq, sub_zero] at h; exact h.le
          · have h := hK₂ k (le_trans (le_max_right _ _) hk); rw [Real.dist_eq, sub_zero] at h; exact h.le
        refine (hsmall.and (Filter.eventually_ge_atTop 2)).mono fun k ⟨⟨hu14, hv14⟩, hk2⟩ => ?_
        rw [hexp_split k, ← hquad_id (u k) (v k)]
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrt_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hrt_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
        have hu_le : |u k| ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
          calc 2 * |t₁| / Real.sqrt (k : ℝ) ≤ 2 * |t₁| / Real.sqrt ((k - 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hrt_pos hrt_le
            _ ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg t₂]) hrt_pos.le
        have hv_le : |v k| ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          dsimp only [v]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hrt_pos]
          exact div_le_div_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg t₁]) hrt_pos.le
        have h1 : |Real.exp (v k) - (1 + v k + v k ^ 2 / 2)| ≤ |v k| ^ 3 := exp_quad_err (by linarith only [hv14])
        have h2 : |Real.exp (-(v k)) - (1 - v k + v k ^ 2 / 2)| ≤ |v k| ^ 3 := by
          have h := exp_quad_err (x := -(v k)) (by rw [abs_neg]; linarith only [hv14])
          simpa [abs_neg, sub_eq_add_neg] using h
        have h3 : |Real.exp ((u k - v k) / 2) - (1 + (u k - v k) / 2 + ((u k - v k) / 2) ^ 2 / 2)| ≤
            |(u k - v k) / 2| ^ 3 := by
          refine exp_quad_err ?_
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [abs_sub (u k) (v k), hu14, hv14]
        have h4 : |Real.exp ((-u k - v k) / 2) - (1 + (-u k - v k) / 2 + ((-u k - v k) / 2) ^ 2 / 2)| ≤
            |(-u k - v k) / 2| ^ 3 := by
          refine exp_quad_err ?_
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |-u k - v k| ≤ |u k| + |v k| := by
            have := abs_sub (-u k) (v k); rwa [abs_neg] at this
          linarith only [htri, hu14, hv14]
        have hmid1 : |(u k - v k) / 2| ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [abs_sub (u k) (v k), hu_le, hv_le]
        have hmid2 : |(-u k - v k) / 2| ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |-u k - v k| ≤ |u k| + |v k| := by
            have := abs_sub (-u k) (v k); rwa [abs_neg] at this
          linarith only [htri, hu_le, hv_le]
        have hcub : ∀ x : ℝ, |x| ≤ M / Real.sqrt ((k - 1 : ℕ) : ℝ) →
            |x| ^ 3 ≤ M ^ 3 / (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          intro x hx
          have h := pow_le_pow_left₀ (abs_nonneg x) hx 3
          rw [div_pow, show Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 3 = ((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) by
            rw [pow_succ, Real.sq_sqrt hk1_pos.le]] at h
          exact h
        have hc1 := hcub (v k) hv_le
        have hc2 := hcub ((u k - v k) / 2) hmid1
        have hc3 := hcub ((-u k - v k) / 2) hmid2
        set R : ℝ := M ^ 3 / (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))
        have hdiff_abs : |(1 / 4 : ℝ) * Real.exp (v k) - (1 / 4) * Real.exp (-(v k)) +
            (1 / 2) * Real.exp ((u k - v k) / 2) + (1 / 2) * Real.exp ((-u k - v k) / 2) - 1 -
            ((1 / 4 : ℝ) * (1 + v k + v k ^ 2 / 2) - (1 / 4) * (1 - v k + v k ^ 2 / 2) +
            (1 / 2) * (1 + (u k - v k) / 2 + ((u k - v k) / 2) ^ 2 / 2) +
            (1 / 2) * (1 + (-u k - v k) / 2 + ((-u k - v k) / 2) ^ 2 / 2) - 1)| ≤ 2 * R := by
          set e1 : ℝ := Real.exp (v k) - (1 + v k + v k ^ 2 / 2)
          set e2 : ℝ := Real.exp (-(v k)) - (1 - v k + v k ^ 2 / 2)
          set e3 : ℝ := Real.exp ((u k - v k) / 2) - (1 + (u k - v k) / 2 + ((u k - v k) / 2) ^ 2 / 2)
          set e4 : ℝ := Real.exp ((-u k - v k) / 2) - (1 + (-u k - v k) / 2 + ((-u k - v k) / 2) ^ 2 / 2)
          have hrew_d : (1 / 4 : ℝ) * Real.exp (v k) - (1 / 4) * Real.exp (-(v k)) +
              (1 / 2) * Real.exp ((u k - v k) / 2) + (1 / 2) * Real.exp ((-u k - v k) / 2) - 1 -
              ((1 / 4 : ℝ) * (1 + v k + v k ^ 2 / 2) - (1 / 4) * (1 - v k + v k ^ 2 / 2) +
              (1 / 2) * (1 + (u k - v k) / 2 + ((u k - v k) / 2) ^ 2 / 2) +
              (1 / 2) * (1 + (-u k - v k) / 2 + ((-u k - v k) / 2) ^ 2 / 2) - 1) =
              (1 / 4) * e1 - (1 / 4) * e2 + (1 / 2) * e3 + (1 / 2) * e4 := by dsimp only [e1, e2, e3, e4]; ring
          rw [hrew_d]
          have t1 := abs_add_le ((1 / 4 : ℝ) * e1 - (1 / 4) * e2 + (1 / 2) * e3) ((1 / 2 : ℝ) * e4)
          have t2 := abs_add_le ((1 / 4 : ℝ) * e1 - (1 / 4) * e2) ((1 / 2 : ℝ) * e3)
          have t3 := abs_sub ((1 / 4 : ℝ) * e1) ((1 / 4 : ℝ) * e2)
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t1 t2 t3
          dsimp only [e1, e2, e3, e4] at t1 t2 t3
          have hR_nn : 0 ≤ M ^ 3 / (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
          dsimp only [R]
          linarith only [t1, t2, t3, h1, h2, h3, h4, hc1, hc2, hc3, hR_nn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk1_pos]
        have hmul_le := mul_le_mul_of_nonneg_left hdiff_abs hk1_pos.le
        have hR_eq : ((k - 1 : ℕ) : ℝ) * (2 * R) = (2 * M ^ 3) / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          dsimp only [R]; field_simp [hk1_pos.ne', hrt_pos.ne']
        linarith only [hmul_le, hR_eq]
      have hsum := hmain_uv.add herr_uv
      rw [add_zero] at hsum
      exact hsum.congr fun k => by ring
    have hdiv := hnum.div hden1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    have hden_ne : ∀ᶠ k : ℕ in Filter.atTop, lamP k + 1 - trB k ≠ 0 := by
      have hev := (Metric.tendsto_atTop.mp hden1) (1 / 2) (by norm_num)
      rcases hev with ⟨K₀, hK₀⟩
      refine (Filter.eventually_ge_atTop K₀).mono fun k hk => ?_
      have h := hK₀ k hk; rw [Real.dist_eq] at h; intro h0; rw [h0] at h; norm_num at h
    refine hden_ne.mono fun k hne => ?_
    simp only [Pi.div_apply]
    have hquad_lam : (lamP k - 1) * (lamP k + 1 - trB k) = (1 / 2 : ℝ) * Real.sinh (v k) + (trB k - 1) := by
      have hdisc_pos : 0 < disc k := by dsimp only [disc]; positivity
      have hsq : Real.sqrt (disc k) ^ 2 = disc k := Real.sq_sqrt hdisc_pos.le
      have hcosh_sq : Real.cosh (u k / 2) ^ 2 - Real.sinh (u k / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (u k / 2)
      have hexp_sq : Real.exp (-(v k) / 2) ^ 2 = Real.exp (-(v k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have htr2 : trB k ^ 2 - disc k = Real.exp (-(v k)) - Real.exp (v k) := by
        dsimp only [trB, disc]; rw [mul_pow, hexp_sq]
        linear_combination Real.exp (-(v k)) * hcosh_sq
      have hlam2 : lamP k ^ 2 - trB k * lamP k = (1 / 2 : ℝ) * Real.sinh (v k) := by
        rw [Real.sinh_eq]
        calc lamP k ^ 2 - trB k * lamP k
            = (Real.sqrt (disc k) ^ 2 - trB k ^ 2) / 4 := by dsimp only [lamP]; ring
          _ = (disc k - trB k ^ 2) / 4 := by rw [hsq]
          _ = (Real.exp (v k) - Real.exp (-(v k))) / 4 := by linarith only [htr2]
          _ = (1 / 2 : ℝ) * ((Real.exp (v k) - Real.exp (-(v k))) / 2) := by ring
      linarith only [hlam2]
    rw [← hquad_lam]; field_simp [hne]
  -- Deduce `lamP k ^ (k - 1) → exp((t₁^2 + t₂^2) / 2)` via `log_one_add_err`!
  have hlamP_pow : Filter.Tendsto (fun k : ℕ => lamP k ^ (k - 1))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
    have hlog_lim : Filter.Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * Real.log (lamP k))
        Filter.atTop (nhds ((t₁ ^ 2 + t₂ ^ 2) / 2)) := by
      have herr_log : Filter.Tendsto
          (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * (Real.log (lamP k) - (lamP k - 1)))
          Filter.atTop (nhds 0) := by
        have hsq0 : Filter.Tendsto
            (fun k : ℕ => 2 * (((k - 1 : ℕ) : ℝ) * (lamP k - 1)) * (lamP k - 1))
            Filter.atTop (nhds 0) := by
          have hsub0 : Filter.Tendsto (fun k => lamP k - 1) Filter.atTop (nhds 0) := by
            simpa using hlamP1.sub_const 1
          simpa using (hlamP_quad.const_mul 2).mul hsub0
        have hdom : Filter.Tendsto
            (fun k : ℕ => |2 * (((k - 1 : ℕ) : ℝ) * (lamP k - 1)) * (lamP k - 1)|)
            Filter.atTop (nhds 0) := by
          simpa using hsq0.abs
        refine squeeze_zero_norm' ?_ hdom
        have hev := (Metric.tendsto_atTop.mp hlamP1) (1 / 2) (by norm_num)
        rcases hev with ⟨K₀, hK₀⟩
        refine (Filter.eventually_ge_atTop (max 2 K₀)).mono fun k hk => ?_
        have hle : |lamP k - 1| ≤ 1 / 2 := by
          have h := hK₀ k (le_trans (le_max_right _ _) hk); rw [Real.dist_eq] at h; exact h.le
        have hl := log_one_add_err hle
        rw [show 1 + (lamP k - 1) = lamP k by ring] at hl
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((k - 1 : ℕ) : ℝ) * |Real.log (lamP k) - (lamP k - 1)|
            ≤ ((k - 1 : ℕ) : ℝ) * (2 * (lamP k - 1) ^ 2) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = |2 * (((k - 1 : ℕ) : ℝ) * (lamP k - 1)) * (lamP k - 1)| := by
              rw [show 2 * (((k - 1 : ℕ) : ℝ) * (lamP k - 1)) * (lamP k - 1) =
                ((k - 1 : ℕ) : ℝ) * (2 * (lamP k - 1) ^ 2) by ring, abs_of_nonneg (by positivity)]
      have hsum := hlamP_quad.add herr_log
      rw [add_zero] at hsum
      exact hsum.congr fun k => by ring
    have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
    refine hexp.congr' ?_
    have hev := (Metric.tendsto_atTop.mp hlamP1) (1 / 2) (by norm_num)
    rcases hev with ⟨K₀, hK₀⟩
    refine (Filter.eventually_ge_atTop K₀).mono fun k hk => ?_
    have hpos : 0 < lamP k := by
      have h := hK₀ k hk; rw [Real.dist_eq] at h; linarith only [(abs_lt.mp h).1]
    dsimp only [Function.comp_apply]
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  -- Combine `cP * lamP^(k-1) + cM * lamM^(k-1) → 1 * exp((t₁^2 + t₂^2)/2) + 0 * 0`!
  have hcomb : Filter.Tendsto (fun k : ℕ => cP k * lamP k ^ (k - 1) + cM k * lamM k ^ (k - 1))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
    have h := (hcP1.mul hlamP_pow).add (hcM0.mul hlamM_pow0)
    simpa using h
  refine hcomb.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk => ?_)
  exact (centeredBivariateMGF_binet hk (u k) (v k)).symm

/-- **Theorem 3.6 (`tendsto_digram_4D_mgf_rank2_gaussian`) — Cramér–Wold / Joint 4D Digram MGF Limit
(Rank-2 Singular Limiting Covariance Matrix `Σ`)**:
For EVERY `(s₀₀, s₀₁, s₁₀, s₁₁) ∈ ℝ⁴`, letting
`Z_{ab}(k, w) := (N_{ab}(w) - (k - 1) / 4) / √k`,
`𝔼[exp(s₀₀ Z₀₀ + s₀₁ Z₀₁ + s₁₀ Z₁₀ + s₁₁ Z₁₁)] → exp((1/2) * (((s₁₁ - s₀₀)/2)^2 + ((s₀₁ + s₁₀ - s₀₀ - s₁₁)/4)^2))`! -/
theorem tendsto_digram_4D_mgf_rank2_gaussian (s₀₀ s₀₁ s₁₀ s₁₁ : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ssrwExp k (fun w =>
          Real.exp (
            s₀₀ * (((wordDigramCount false false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
            s₀₁ * (((wordDigramCount false true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
            s₁₀ * (((wordDigramCount true false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
            s₁₁ * (((wordDigramCount true true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)))))
      Filter.atTop
      (nhds (Real.exp ((((s₁₁ - s₀₀) / 2) ^ 2 + ((s₀₁ + s₁₀ - s₀₀ - s₁₁) / 4) ^ 2) / 2))) := by
  set t₁ : ℝ := (s₁₁ - s₀₀) / 2
  set t₂ : ℝ := (s₀₁ + s₁₀ - s₀₀ - s₁₁) / 4
  have h2D := tendsto_bivariateMGF_gaussian_indep t₁ t₂
  set B : ℝ := |s₀₀| + |s₀₁| + |s₁₀| + |s₁₁| + 1
  -- Show the exponent difference against `t₁ * Z_O + t₂ * Z_{Sw}` is `O(1 / √k)` uniformly in `w`?
  -- Note `Z_{Sw}` uses `√(k-1)` vs `√k`: use `√(k-1)` rescale error `|(2 Sw - (k-1)) * (1/√k - 1/√(k-1))| ≤ (k-1) * (1/(k √k)) = O(1/√k)`!
  have hdiff_unif : ∀ {k : ℕ}, 2 ≤ k → ∀ w : Fin k → Bool,
      |(s₀₀ * (((wordDigramCount false false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
        s₀₁ * (((wordDigramCount false true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
        s₁₀ * (((wordDigramCount true false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
        s₁₁ * (((wordDigramCount true true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ))) -
       (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
        t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))| ≤
      (4 * B) / Real.sqrt (k : ℝ) := by
    intro k hk w
    have hflow := word_eulerian_flow_conservation hk w
    have hbal := word_vertex_degree_balance hk w
    have hsw_eq := wordSwitchCount_eq_N01_add_N10 w
    have htot_eq := wordDigram_sum_eq w
    have hflowR : (wordDigramCount false true w : ℝ) - (wordDigramCount true false w : ℝ) =
        (boolInt (w ⟨k - 1, by omega⟩) : ℝ) - (boolInt (w ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hflow
    have hbal1R : 2 * (wordOddCount w : ℝ) = (wordSwitchCount w : ℝ) + 2 * (wordDigramCount true true w : ℝ) +
        (boolInt (w ⟨0, by omega⟩) : ℝ) + (boolInt (w ⟨k - 1, by omega⟩) : ℝ) := by exact_mod_cast hbal.1
    have hswR : (wordSwitchCount w : ℝ) = (wordDigramCount false true w : ℝ) + (wordDigramCount true false w : ℝ) := by
      exact_mod_cast hsw_eq
    have htotR : (wordDigramCount false false w : ℝ) + (wordDigramCount false true w : ℝ) +
        (wordDigramCount true false w : ℝ) + (wordDigramCount true true w : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast htot_eq
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hb0 : |(boolInt (w ⟨0, by omega⟩) : ℝ)| ≤ 1 := by unfold boolInt; cases w ⟨0, by omega⟩ <;> norm_num
    have hb1 : |(boolInt (w ⟨k - 1, by omega⟩) : ℝ)| ≤ 1 := by unfold boolInt; cases w ⟨k - 1, by omega⟩ <;> norm_num
    -- Express every centered digram count linearly in `(2 O - k)`, `(2 Sw - (k - 1))`, and `O(1)` boundary bits!
    set b₀ : ℝ := (boolInt (w ⟨0, by omega⟩) : ℝ)
    set b₁ : ℝ := (boolInt (w ⟨k - 1, by omega⟩) : ℝ)
    have hN01 : (wordDigramCount false true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 =
        (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / 4 + (b₁ - b₀) / 2 := by
      linarith only [hflowR, hswR]
    have hN10 : (wordDigramCount true false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 =
        (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / 4 - (b₁ - b₀) / 2 := by
      linarith only [hflowR, hswR]
    have hN11 : (wordDigramCount true true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 =
        (2 * (wordOddCount w : ℝ) - (k : ℝ)) / 2 - (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / 4 +
        (1 - b₀ - b₁) / 2 := by
      linarith only [hbal1R, hk1R]
    have hN00 : (wordDigramCount false false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4 =
        -(2 * (wordOddCount w : ℝ) - (k : ℝ)) / 2 - (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / 4 -
        (1 - b₀ - b₁) / 2 := by
      linarith only [htotR, hswR, hN11]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hrt_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    -- Bound the `1/√k - 1/√(k-1)` discrepancy on `2 Sw - (k - 1)`:
    have hsw_le : |2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)| ≤ ((k - 1 : ℕ) : ℝ) := by
      have hle : wordSwitchCount w ≤ k - 1 := by
        unfold wordSwitchCount
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) _
      have hleR : (wordSwitchCount w : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [abs_le]; constructor <;> linarith only [hleR, Nat.cast_nonneg (α := ℝ) (wordSwitchCount w)]
    have hrt_diff : |1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ)| ≤
        1 / (((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      have hconj : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
        have hpos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
        rw [eq_div_iff hpos.ne']
        have hsq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = (k : ℝ) - ((k - 1 : ℕ) : ℝ) := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
        rw [hsq, hk1R]; ring
      have hrew : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) =
          -(1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)))) := by
        have h1 : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) =
            -(Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
              (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          field_simp [hrt_k.ne', hrt_k1.ne']; ring
        rw [h1, hconj]; field_simp [hrt_k.ne', hrt_k1.ne', (by positivity : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≠ 0)]
      rw [hrew, abs_neg, abs_of_pos (by positivity)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hge : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith only [hrt_k]
      have hmul := mul_le_mul_of_nonneg_left hge (mul_nonneg hrt_k.le hrt_k1.le)
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) =
          ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hk1_pos.le, mul_comm]
      linarith only [hmul, hsq]
    have hsw_term : |t₂ * (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) *
        (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ))| ≤ |t₂| / Real.sqrt (k : ℝ) := by
      rw [abs_mul, abs_mul]
      calc |t₂| * |2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)| *
            |1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ)|
          ≤ |t₂| * ((k - 1 : ℕ) : ℝ) * (1 / (((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsw_le (abs_nonneg _)) hrt_diff (abs_nonneg _) (by positivity)
        _ = |t₂| / Real.sqrt (k : ℝ) := by field_simp [hk1_pos.ne', hrt_k.ne']
    have hsplit_all :
        (s₀₀ * (((wordDigramCount false false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
         s₀₁ * (((wordDigramCount false true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
         s₁₀ * (((wordDigramCount true false w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ)) +
         s₁₁ * (((wordDigramCount true true w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / Real.sqrt (k : ℝ))) -
        (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
         t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ))) =
        ((s₀₁ - s₁₀) * (b₁ - b₀) / 2 + (s₁₁ - s₀₀) * (1 - b₀ - b₁) / 2) / Real.sqrt (k : ℝ) +
        t₂ * (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) *
          (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
      rw [hN00, hN01, hN10, hN11]
      dsimp only [t₁, t₂]
      field_simp [hrt_k.ne', hrt_k1.ne']; ring
    rw [hsplit_all]
    have hbdry : |(s₀₁ - s₁₀) * (b₁ - b₀) / 2 + (s₁₁ - s₀₀) * (1 - b₀ - b₁) / 2| ≤ 3 * B := by
      have h1 : |b₁ - b₀| ≤ 2 := by linarith only [abs_sub b₁ b₀, hb0, hb1]
      have h2 : |1 - b₀ - b₁| ≤ 3 := by
        have t1 := abs_sub (1 - b₀) b₁; have t2 := abs_sub (1 : ℝ) b₀
        rw [abs_of_pos one_pos] at t2; linarith only [t1, t2, hb0, hb1]
      have ha : |(s₀₁ - s₁₀) * (b₁ - b₀) / 2| ≤ |s₀₁| + |s₁₀| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
        have hmul := mul_le_mul (abs_sub s₀₁ s₁₀) h1 (abs_nonneg _) (by positivity)
        linarith only [hmul]
      have hb : |(s₁₁ - s₀₀) * (1 - b₀ - b₁) / 2| ≤ (3 / 2) * (|s₁₁| + |s₀₀|) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
        have hmul := mul_le_mul (abs_sub s₁₁ s₀₀) h2 (abs_nonneg _) (by positivity)
        linarith only [hmul]
      have htri := abs_add_le ((s₀₁ - s₁₀) * (b₁ - b₀) / 2) ((s₁₁ - s₀₀) * (1 - b₀ - b₁) / 2)
      dsimp only [B]
      linarith only [htri, ha, hb, abs_nonneg s₀₀, abs_nonneg s₀₁, abs_nonneg s₁₀, abs_nonneg s₁₁]
    have ht₂_le : |t₂| ≤ B := by
      dsimp only [t₂, B]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have t1 := abs_sub (s₀₁ + s₁₀ - s₀₀) s₁₁
      have t2 := abs_sub (s₀₁ + s₁₀) s₀₀
      have t3 := abs_add_le s₀₁ s₁₀
      linarith only [t1, t2, t3, abs_nonneg s₀₀, abs_nonneg s₀₁, abs_nonneg s₁₀, abs_nonneg s₁₁]
    have htri := abs_add_le
      (((s₀₁ - s₁₀) * (b₁ - b₀) / 2 + (s₁₁ - s₀₀) * (1 - b₀ - b₁) / 2) / Real.sqrt (k : ℝ))
      (t₂ * (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) *
        (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k - 1 : ℕ) : ℝ)))
    rw [abs_div, abs_of_pos hrt_k] at htri
    have h1 := div_le_div_of_nonneg_right hbdry hrt_k.le
    have h2 := div_le_div_of_nonneg_right ht₂_le hrt_k.le
    have hadd : (3 * B) / Real.sqrt (k : ℝ) + B / Real.sqrt (k : ℝ) = (4 * B) / Real.sqrt (k : ℝ) := by ring
    linarith only [htri, h1, h2, hsw_term, hadd]
  -- Sandwich the 4D MGF between `exp(-(4B)/√k) * M2D` and `exp(+(4B)/√k) * M2D`!
  have hlo : Filter.Tendsto
      (fun k : ℕ => Real.exp (-((4 * B) / Real.sqrt (k : ℝ))) *
        ssrwExp k (fun w => Real.exp (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
    have h0 : Filter.Tendsto (fun k : ℕ => -((4 * B) / Real.sqrt (k : ℝ))) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 4 * B)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hn := h.neg; norm_num at hn; exact hn
    have he1 : Filter.Tendsto (fun k : ℕ => Real.exp (-((4 * B) / Real.sqrt (k : ℝ)))) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp h0; rwa [Real.exp_zero] at h
    have h := he1.mul h2D; rwa [one_mul] at h
  have hhi : Filter.Tendsto
      (fun k : ℕ => Real.exp ((4 * B) / Real.sqrt (k : ℝ)) *
        ssrwExp k (fun w => Real.exp (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (4 * B) / Real.sqrt (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have he1 : Filter.Tendsto (fun k : ℕ => Real.exp ((4 * B) / Real.sqrt (k : ℝ))) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp h0; rwa [Real.exp_zero] at h
    have h := he1.mul h2D; rwa [one_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · refine (Filter.eventually_ge_atTop 2).mono fun k hk => ?_
    rw [← ssrwExp_const_mul_pr]
    unfold ssrwExp; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hd := (abs_le.mp (hdiff_unif hk w)).1
    linarith only [hd]
  · refine (Filter.eventually_ge_atTop 2).mono fun k hk => ?_
    rw [← ssrwExp_const_mul_pr]
    unfold ssrwExp; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hd := (abs_le.mp (hdiff_unif hk w)).2
    linarith only [hd]

/-! ### 3.3 Exact 1D Runs Berry–Esseen CLT & 2D Product-Rectangle CDF Factorization (Wald–Wolfowitz + Parallelogram Law) -/

/-- **Theorem 3.7 (`ssrwProb_wordRunCount_berry_esseen`, `tendsto_ssrwProb_wordRunCount_clt`) — Exact Quantitative
Berry–Esseen CLT for Parity Runs `Runs_k`**:
For EVERY `k ≥ 2` and EVERY `x : ℝ`:
`|ℙ((2 Runs_k - (k + 1)) / √(k - 1) ≤ x) - Φ(x)| ≤ 600 / √(k - 1)`,
and in particular `ℙ((2 Runs_k - (k + 1)) / √(k - 1) ≤ x) → gaussianCDF x` as `k → ∞`! -/
theorem ssrwProb_wordRunCount_berry_esseen {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    |ssrwProb k (fun w => (2 * (wordRunCount w : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ x) -
      gaussianCDF x| ≤ 600 / Real.sqrt ((k - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hcongr : ssrwProb (m + 1)
        (fun w => (2 * (wordRunCount w : ℝ) - (((m + 1 : ℕ) : ℝ) + 1)) / Real.sqrt (m : ℝ) ≤ x) =
      ssrwProb (m + 1) (fun w => (((2 * (wordSwitchCount w : ℤ) - (m : ℤ) : ℤ) : ℝ)) ≤ x * Real.sqrt (m : ℝ)) := by
    refine ssrwProb_congr (m + 1) fun w => ?_
    rw [div_le_iff₀ hrt_pos]
    have hrun : wordRunCount w = wordSwitchCount w + 1 := by
      unfold wordRunCount; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
    rw [hrun]; push_cast; constructor <;> intro h <;> linarith only [h]
  rw [hcongr, ssrwProb_wordSwitchCount_eq_ssrwPos m (fun z => (z : ℝ) ≤ x * Real.sqrt (m : ℝ))]
  exact ssrw_berry_esseen hm x

theorem tendsto_ssrwProb_wordRunCount_clt (x : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ssrwProb k (fun w => (2 * (wordRunCount w : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ x))
      Filter.atTop (nhds (gaussianCDF x)) := by
  have hdom : Filter.Tendsto (fun k : ℕ => 600 / Real.sqrt ((k - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hdom
  refine (Filter.eventually_ge_atTop 2).mono fun k hk => ?_
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
  exact ssrwProb_wordRunCount_berry_esseen hk x

/-- Standard symmetric binomial PMF `binomPMF n j = C(n, j) / 2^n`. -/
noncomputable def binomPMF (n j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) / (2 : ℝ) ^ n

private theorem binomPMF_nonneg (n j : ℕ) : 0 ≤ binomPMF n j := by
  unfold binomPMF; positivity

private theorem binomPMF_symm {n j : ℕ} (hj : j ≤ n) : binomPMF n (n - j) = binomPMF n j := by
  unfold binomPMF; rw [Nat.choose_symm hj]

private theorem binomPMF_succ_pascal (n j : ℕ) :
    binomPMF (n + 1) (j + 1) = (1 / 2 : ℝ) * binomPMF n j + (1 / 2 : ℝ) * binomPMF n (j + 1) := by
  unfold binomPMF
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]

private theorem log_one_add_quad_err {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t → HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by linarith only [ht]
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using h1.log h1t
    have hpoly : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact (hasDerivAt_id t).sub hsq
    have hsub := hlog.sub hpoly
    change HasDerivAt (fun u : ℝ => Real.log (1 + u) - (u - u ^ 2 / 2)) (t ^ 2 / (1 + t)) t
    convert hsub using 1
    field_simp [h1t]; ring
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hcont : ContinuousOn g (Set.Icc x 0) := fun t ht =>
      (hderiv t (by linarith only [ht.1, (abs_le.mp hx).1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g (fun t => t ^ 2 / (1 + t)) hxneg hcont
      (fun t ht => hderiv t (by linarith only [ht.1, (abs_le.mp hx).1]))
    rw [hg0, zero_sub, zero_sub, neg_div_neg_eq] at hmv
    have hge : g x = (ξ ^ 2 / (1 + ξ)) * x := by
      have hne : x ≠ 0 := hxneg.ne
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    have h1ξ : (1 / 2 : ℝ) ≤ 1 + ξ := by linarith only [hξ.1, (abs_le.mp hx).1]
    have hξ2 : ξ ^ 2 ≤ x ^ 2 := by nlinarith only [hξ.1, hξ.2]
    have hq : |ξ ^ 2 / (1 + ξ)| ≤ 2 * x ^ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ ξ ^ 2 / (1 + ξ)), div_le_iff₀ (by linarith only [h1ξ])]
      nlinarith only [h1ξ, hξ2]
    show |g x| ≤ 2 * |x| ^ 3
    rw [hge, abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
    have hxsq : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs]; ring
    linarith only [hmul, hxsq]
  · simp
  · have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht =>
      (hderiv t (by linarith only [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g (fun t => t ^ 2 / (1 + t)) hxpos hcont
      (fun t ht => hderiv t (by linarith only [ht.1]))
    rw [hg0, sub_zero, sub_zero] at hmv
    have hge : g x = (ξ ^ 2 / (1 + ξ)) * x := by
      have hne : x ≠ 0 := hxpos.ne'
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    have h1ξ : (1 : ℝ) ≤ 1 + ξ := by linarith only [hξ.1]
    have hξ2 : ξ ^ 2 ≤ x ^ 2 := by nlinarith only [hξ.1, hξ.2]
    have hq : |ξ ^ 2 / (1 + ξ)| ≤ 2 * x ^ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ ξ ^ 2 / (1 + ξ)), div_le_iff₀ (by linarith only [h1ξ])]
      nlinarith only [h1ξ, hξ2]
    show |g x| ≤ 2 * |x| ^ 3
    rw [hge, abs_mul]
    have hmul := mul_le_mul_of_nonneg_right hq (abs_nonneg x)
    have hxsq : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs]; ring
    linarith only [hmul, hxsq]

private theorem abs_exp_sub_one_le_two_abs_pr {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h3 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h4 : 1 / (1 - x) ≤ 1 + 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_neg hx0] at hx ⊢
    have hhi : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem gaussianPDF_le_one (t : ℝ) : gaussianPDF t ≤ 1 := by
  unfold gaussianPDF
  have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    rwa [Real.sqrt_one] at h
  have hdiv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
  nlinarith [Real.exp_pos (-(t ^ 2 / 2))]

private theorem gaussianPDF_lipschitz (u v : ℝ) :
    |gaussianPDF u - gaussianPDF v| ≤ |u - v| := by
  have hd : ∀ t : ℝ, HasDerivAt gaussianPDF (-t * gaussianPDF t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
      have h := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert h using 1; ring
    have h2 := (h1.exp).const_mul (1 / Real.sqrt (2 * Real.pi))
    have hfn : (fun y : ℝ => 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(y ^ 2 / 2))) = gaussianPDF := rfl
    rw [hfn] at h2
    convert h2 using 1
    unfold gaussianPDF; ring
  have hdbnd : ∀ t : ℝ, |-t * gaussianPDF t| ≤ 1 := by
    intro t
    rw [abs_mul, abs_neg, abs_of_pos (gaussianPDF_pos t)]
    unfold gaussianPDF
    have h1 : |t| ≤ Real.exp (t ^ 2 / 2) := by
      have hsq : |t| ≤ 1 + t ^ 2 / 2 := by
        have h : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs] at h; nlinarith only [h]
      exact le_trans hsq (by linarith [Real.add_one_le_exp (t ^ 2 / 2)])
    have h2 : |t| * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t ^ 2 / 2))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hpi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
      rw [Real.sqrt_one] at h; exact div_le_one_of_le₀ h (by positivity)
    calc |t| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2 / 2)))
        = (1 / Real.sqrt (2 * Real.pi)) * (|t| * Real.exp (-(t ^ 2 / 2))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hpi h2 (by positivity) (by norm_num)
      _ = 1 := one_mul 1
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, _, hmv⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun t => -t * gaussianPDF t) huv
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hne : v - u ≠ 0 := by linarith
    have heq : gaussianPDF v - gaussianPDF u = (-ξ * gaussianPDF ξ) * (v - u) := by
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    rw [abs_sub_comm, abs_sub_comm u v, heq, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (hdbnd ξ) (abs_nonneg _)) (by rw [one_mul])
  · simp
  · obtain ⟨ξ, _, hmv⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun t => -t * gaussianPDF t) hvu
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hne : u - v ≠ 0 := by linarith
    have heq : gaussianPDF u - gaussianPDF v = (-ξ * gaussianPDF ξ) * (u - v) := by
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    rw [heq, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (hdbnd ξ) (abs_nonneg _)) (by rw [one_mul])

private theorem gaussianCDF_lipschitz (u v : ℝ) :
    |gaussianCDF u - gaussianCDF v| ≤ |u - v| := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, _, hmv⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF huv
      (fun t _ => (hasDerivAt_gaussianCDF t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_gaussianCDF t)
    have hne : v - u ≠ 0 := by linarith
    have heq : gaussianCDF v - gaussianCDF u = gaussianPDF ξ * (v - u) := by
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    rw [abs_sub_comm, abs_sub_comm u v, heq, abs_mul, abs_of_pos (gaussianPDF_pos ξ)]
    exact le_trans (mul_le_mul_of_nonneg_right (gaussianPDF_le_one ξ) (abs_nonneg _)) (by rw [one_mul])
  · simp
  · obtain ⟨ξ, _, hmv⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hvu
      (fun t _ => (hasDerivAt_gaussianCDF t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_gaussianCDF t)
    have hne : u - v ≠ 0 := by linarith
    have heq : gaussianCDF u - gaussianCDF v = gaussianPDF ξ * (u - v) := by
      rw [eq_div_iff hne] at hmv; linarith only [hmv]
    rw [heq, abs_mul, abs_of_pos (gaussianPDF_pos ξ)]
    exact le_trans (mul_le_mul_of_nonneg_right (gaussianPDF_le_one ξ) (abs_nonneg _)) (by rw [one_mul])

/-- **Parallelogram Factorization Identity for the Gaussian Density**:
`φ((u - v) / √2) * φ((u + v) / √2) = φ(u) * φ(v)` identically for ALL `u, v : ℝ`! -/
private theorem gaussianPDF_parallelogram (u v : ℝ) :
    gaussianPDF ((u - v) / Real.sqrt 2) * gaussianPDF ((u + v) / Real.sqrt 2) =
      gaussianPDF u * gaussianPDF v := by
  unfold gaussianPDF
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(((u - v) / Real.sqrt 2) ^ 2 / 2))) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(((u + v) / Real.sqrt 2) ^ 2 / 2)))
      = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(((u - v) / Real.sqrt 2) ^ 2 / 2)) * Real.exp (-(((u + v) / Real.sqrt 2) ^ 2 / 2))) := by ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(((u - v) / Real.sqrt 2) ^ 2 / 2) + -(((u + v) / Real.sqrt 2) ^ 2 / 2)) := by rw [← Real.exp_add]
    _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(u ^ 2 / 2) + -(v ^ 2 / 2)) := by
          congr 2; rw [div_pow, div_pow, hsq2]; ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(u ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2))) := by rw [Real.exp_add]
    _ = _ := by ring

/-- Exact 1D Riemann sum error for `gaussianPDF` on any uniform grid `{c + i * h : i ∈ [i₀, i₁]}`
covering `[a, b]` with step `h > 0`. -/
private theorem gaussianPDF_grid_riemann_sum_err {a b c h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    {K : ℕ} (hca : c ≤ a) (hbc : b ≤ c + ((K : ℝ) - 1) * h) :
    let S : Finset ℕ := (Finset.range K).filter (fun i : ℕ => a ≤ c + (i : ℝ) * h ∧ c + (i : ℝ) * h ≤ b)
    |h * ∑ i ∈ S, gaussianPDF (c + (i : ℝ) * h) - (gaussianCDF b - gaussianCDF a)| ≤
      (b - a + h + 2) * h := by
  intro S
  by_cases hSne : S.Nonempty
  · set i₀ := S.min' hSne
    set i₁ := S.max' hSne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
    have hi₁_mem : i₁ ∈ S := Finset.max'_mem S hSne
    have hi₀_le : i₀ ≤ i₁ := Finset.min'_le S i₁ hi₁_mem
    have hS_eq : S = Finset.Icc i₀ i₁ := by
      ext i
      simp only [Finset.mem_Icc]
      constructor
      · intro hi; exact ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
      · intro ⟨hlo, hhi⟩
        have hi₁_lt : i₁ < K := Finset.mem_range.mp (Finset.mem_filter.mp hi₁_mem).1
        have ha_le : a ≤ c + (i₀ : ℝ) * h := (Finset.mem_filter.mp hi₀_mem).2.1
        have hb_ge : c + (i₁ : ℝ) * h ≤ b := (Finset.mem_filter.mp hi₁_mem).2.2
        have hloR : (i₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo
        have hhiR : (i : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hhi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by nlinarith only [ha_le, hloR, hh], by nlinarith only [hb_ge, hhiR, hh]⟩
    have hstep : ∀ i : ℕ,
        |h * gaussianPDF (c + (i : ℝ) * h) -
          (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h))| ≤ h ^ 2 := by
      intro i
      have hlt : c + (i : ℝ) * h < c + ((i + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt
        (fun t _ => (hasDerivAt_gaussianCDF t).continuousAt.continuousWithinAt)
        (fun t _ => hasDerivAt_gaussianCDF t)
      have hdiff : c + ((i + 1 : ℕ) : ℝ) * h - (c + (i : ℝ) * h) = h := by push_cast; ring
      rw [hdiff, eq_div_iff hh.ne'] at hmv
      have hrew : h * gaussianPDF (c + (i : ℝ) * h) -
          (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h)) =
          h * (gaussianPDF (c + (i : ℝ) * h) - gaussianPDF ξ) := by linarith only [hmv]
      rw [hrew, abs_mul, abs_of_pos hh]
      have hlip := gaussianPDF_lipschitz (c + (i : ℝ) * h) ξ
      have hdist : |(c + (i : ℝ) * h) - ξ| ≤ h := by
        rw [abs_le]; constructor <;> linarith only [hξ.1, hξ.2, hdiff]
      nlinarith only [hh, hlip, hdist]
    have htel : ∑ i ∈ Finset.Icc i₀ i₁,
        (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h)) =
        gaussianCDF (c + ((i₁ + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i₀ : ℝ) * h) := by
      have hgen : ∀ d : ℕ, ∑ i ∈ Finset.Icc i₀ (i₀ + d),
          (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h)) =
          gaussianCDF (c + ((i₀ + d + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i₀ : ℝ) * h) := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
            have hIcc : Finset.Icc i₀ (i₀ + (d + 1)) = insert (i₀ + d + 1) (Finset.Icc i₀ (i₀ + d)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            have h1 : ((i₀ + d + 1 + 1 : ℕ) : ℝ) = ((i₀ + (d + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [h1]; ring
      have hsub := hgen (i₁ - i₀)
      rwa [show i₀ + (i₁ - i₀) = i₁ by omega] at hsub
    have hsum_err : |h * ∑ i ∈ Finset.Icc i₀ i₁, gaussianPDF (c + (i : ℝ) * h) -
        (gaussianCDF (c + ((i₁ + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i₀ : ℝ) * h))| ≤
        ((i₁ - i₀ + 1 : ℕ) : ℝ) * h ^ 2 := by
      rw [← htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.Icc i₀ i₁, (h * gaussianPDF (c + (i : ℝ) * h) -
              (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h)))|
          ≤ ∑ i ∈ Finset.Icc i₀ i₁, |h * gaussianPDF (c + (i : ℝ) * h) -
              (gaussianCDF (c + ((i + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i : ℝ) * h))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc i₀ i₁, h ^ 2 := Finset.sum_le_sum fun i _ => hstep i
        _ = ((i₁ - i₀ + 1 : ℕ) : ℝ) * h ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show i₁ + 1 - i₀ = i₁ - i₀ + 1 by omega]
    have hlo_dist : |(c + (i₀ : ℝ) * h) - a| ≤ h := by
      have ha_le : a ≤ c + (i₀ : ℝ) * h := (Finset.mem_filter.mp hi₀_mem).2.1
      rw [abs_of_nonneg (by linarith only [ha_le])]
      by_cases hi0 : i₀ = 0
      · rw [hi0]; simp only [Nat.cast_zero, zero_mul, add_zero]; linarith only [hca, hh]
      · have hnot : i₀ - 1 ∉ S := fun hm => by have := Finset.min'_le S (i₀ - 1) hm; omega
        have hi0_lt : i₀ - 1 < K := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1; omega
        have hupper : c + ((i₀ - 1 : ℕ) : ℝ) * h ≤ b := by
          have hb_ge : c + (i₀ : ℝ) * h ≤ b := (Finset.mem_filter.mp hi₀_mem).2.2
          have hcast : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ i₀), Nat.cast_one]
          rw [hcast]; nlinarith only [hb_ge, hh]
        have hlt_a : c + ((i₀ - 1 : ℕ) : ℝ) * h < a := by
          by_contra hge; push Not at hge
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0_lt, hge, hupper⟩)
        have hcast : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ i₀), Nat.cast_one]
        rw [hcast] at hlt_a; linarith only [hlt_a]
    have hhi_dist : |(c + ((i₁ + 1 : ℕ) : ℝ) * h) - b| ≤ h := by
      have hb_ge : c + (i₁ : ℝ) * h ≤ b := (Finset.mem_filter.mp hi₁_mem).2.2
      by_cases hltK : i₁ + 1 < K
      · have hnot : i₁ + 1 ∉ S := fun hm => by have := Finset.le_max' S (i₁ + 1) hm; omega
        have hlower : a ≤ c + ((i₁ + 1 : ℕ) : ℝ) * h := by
          have ha_le : a ≤ c + (i₁ : ℝ) * h := (Finset.mem_filter.mp hi₁_mem).2.1
          push_cast; nlinarith only [ha_le, hh]
        have hgt_b : b < c + ((i₁ + 1 : ℕ) : ℝ) * h := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hlower, hle⟩)
        rw [abs_of_nonneg (by linarith only [hgt_b])]; push_cast; linarith only [hb_ge]
      · have hi1_lt : i₁ < K := Finset.mem_range.mp (Finset.mem_filter.mp hi₁_mem).1
        have hi1_eq : i₁ = K - 1 := by omega
        have hcast : (i₁ : ℝ) = (K : ℝ) - 1 := by rw [hi1_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hcast] at hb_ge
        have hbe : c + ((K : ℝ) - 1) * h = b := le_antisymm hb_ge hbc
        rw [show ((i₁ + 1 : ℕ) : ℝ) = (K : ℝ) by push_cast; linarith only [hcast]]
        rw [abs_le]; constructor <;> linarith only [hbe, hh]
    have hcnt_le : ((i₁ - i₀ + 1 : ℕ) : ℝ) * h ≤ (b - a) + h := by
      have ha_le : a ≤ c + (i₀ : ℝ) * h := (Finset.mem_filter.mp hi₀_mem).2.1
      have hb_ge : c + (i₁ : ℝ) * h ≤ b := (Finset.mem_filter.mp hi₁_mem).2.2
      have hcast : ((i₁ - i₀ + 1 : ℕ) : ℝ) = (i₁ : ℝ) - (i₀ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hi₀_le, Nat.cast_one]
      rw [hcast]; linarith only [ha_le, hb_ge]
    have hlip1 := gaussianCDF_lipschitz (c + ((i₁ + 1 : ℕ) : ℝ) * h) b
    have hlip2 := gaussianCDF_lipschitz (c + (i₀ : ℝ) * h) a
    rw [hS_eq]
    have htri : |h * ∑ i ∈ Finset.Icc i₀ i₁, gaussianPDF (c + (i : ℝ) * h) - (gaussianCDF b - gaussianCDF a)| ≤
        |h * ∑ i ∈ Finset.Icc i₀ i₁, gaussianPDF (c + (i : ℝ) * h) -
          (gaussianCDF (c + ((i₁ + 1 : ℕ) : ℝ) * h) - gaussianCDF (c + (i₀ : ℝ) * h))| +
        |gaussianCDF (c + ((i₁ + 1 : ℕ) : ℝ) * h) - gaussianCDF b| +
        |gaussianCDF (c + (i₀ : ℝ) * h) - gaussianCDF a| := by
      set A1 := h * ∑ i ∈ Finset.Icc i₀ i₁, gaussianPDF (c + (i : ℝ) * h)
      set B1 := gaussianCDF (c + ((i₁ + 1 : ℕ) : ℝ) * h)
      set B2 := gaussianCDF (c + (i₀ : ℝ) * h)
      have hrew : A1 - (gaussianCDF b - gaussianCDF a) =
          (A1 - (B1 - B2)) + (B1 - gaussianCDF b) - (B2 - gaussianCDF a) := by ring
      rw [hrew]
      have t1 := abs_sub ((A1 - (B1 - B2)) + (B1 - gaussianCDF b)) (B2 - gaussianCDF a)
      have t2 := abs_add_le (A1 - (B1 - B2)) (B1 - gaussianCDF b)
      linarith only [t1, t2]
    have hsq_le : ((i₁ - i₀ + 1 : ℕ) : ℝ) * h ^ 2 ≤ (b - a + h) * h := by
      have hm := mul_le_mul_of_nonneg_right hcnt_le hh.le
      linarith only [hm]
    linarith only [htri, hsum_err, hlip1, hlip2, hlo_dist, hhi_dist, hsq_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, Finset.sum_empty, mul_zero, zero_sub, abs_neg]
    have hba : b - a ≤ h := by
      set j := ⌊(a - c) / h⌋₊
      have hj_le : (j : ℝ) ≤ (a - c) / h := Nat.floor_le (div_nonneg (by linarith only [hca]) hh.le)
      have hj_lt : (a - c) / h < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : c + (j : ℝ) * h ≤ a := by
        have := (le_div_iff₀ hh).mp hj_le; linarith only [this]
      have h2 : a < c + ((j + 1 : ℕ) : ℝ) * h := by
        have := (div_lt_iff₀ hh).mp hj_lt; push_cast; linarith only [this]
      by_contra hgt; push Not at hgt
      have hle_b : c + ((j + 1 : ℕ) : ℝ) * h ≤ b := by push_cast; linarith only [h1, hgt]
      have hjK : j + 1 < K := by
        have hlt : ((j + 1 : ℕ) : ℝ) * h ≤ ((K : ℝ) - 1) * h := by linarith only [hle_b, hbc]
        have hlt2 : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) - 1 := le_of_mul_le_mul_right hlt hh
        have hlt3 : ((j + 1 : ℕ) : ℝ) < (K : ℝ) := by linarith only [hlt2]
        exact_mod_cast hlt3
      have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, h2.le, hle_b⟩
      rw [hSne] at hmem; exact Finset.notMem_empty _ hmem
    have hlip := gaussianCDF_lipschitz b a
    rw [abs_of_nonneg (show 0 ≤ b - a by linarith only [hab])] at hlip
    have hge : h ≤ (b - a + h + 2) * h := by nlinarith only [hab, hh]
    linarith only [hlip, hba, hge]

/-- Uniform 1D local CLT for symmetric even binomial PMF `binomPMF (2 * m) j` on `|2j - 2m| ≤ M √(2m)`. -/
private theorem binomPMF_even_local_clt {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → ∀ j : ℕ, j ≤ 2 * m →
      |(2 * (j : ℝ) - ((2 * m : ℕ) : ℝ))| ≤ M * Real.sqrt ((2 * m : ℕ) : ℝ) →
      |binomPMF (2 * m) j -
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) *
          gaussianPDF ((2 * (j : ℝ) - ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ))| ≤
        ε / Real.sqrt ((2 * m : ℕ) : ℝ) := by
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_leε : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨max 100 (⌈400 * M ^ 4 / δ⌉₊ + ⌈16 * M ^ 2⌉₊ + 100), fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt2m_pos : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.mpr h2m_pos
  have hm_M4 : 400 * M ^ 4 / δ ≤ (m : ℝ) := by
    have h1 : ⌈400 * M ^ 4 / δ⌉₊ ≤ m := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hm_M2 : 16 * M ^ 2 ≤ (m : ℝ) := by
    have h1 : ⌈16 * M ^ 2⌉₊ ≤ m := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  -- First prove for `m ≤ j` (`j = m + r`):
  have hright : ∀ r : ℕ, r ≤ m → (2 * (r : ℝ)) ≤ M * Real.sqrt ((2 * m : ℕ) : ℝ) →
      |binomPMF (2 * m) (m + r) -
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) *
          gaussianPDF ((2 * (r : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ))| ≤
        ε / Real.sqrt ((2 * m : ℕ) : ℝ) := by
    intro r hrm hr_bnd
    have hr_le_Mrt : (r : ℝ) ≤ M * Real.sqrt (m : ℝ) := by
      have hsq : (2 * (r : ℝ)) ^ 2 ≤ (M * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_bnd 2
      rw [mul_pow, mul_pow, Real.sq_sqrt h2m_pos.le] at hsq
      have hsq2 : (r : ℝ) ^ 2 ≤ (M * Real.sqrt (m : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; push_cast at hsq; nlinarith only [hsq, hM, hm_pos]
      have hrt := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq (Nat.cast_nonneg r), Real.sqrt_sq (by positivity)] at hrt
    have hrtm_ge : 4 * M ≤ Real.sqrt (m : ℝ) := by
      have hsq : (4 * M) ^ 2 ≤ (m : ℝ) := by nlinarith only [hm_M2]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hrt
    have hr_quarter : (r : ℝ) ≤ (m : ℝ) / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hrtm_ge (Real.sqrt_nonneg (m : ℝ))
      rw [Real.mul_self_sqrt hm_pos.le] at hmul
      linarith only [hr_le_Mrt, hmul]
    have hrm_lt : r < m := by
      have : (r : ℝ) < (m : ℝ) := by linarith only [hr_quarter, hm_pos]
      exact_mod_cast this
    have hp0_eq : binomPMF (2 * m) m = centralBinomProb m := by
      unfold binomPMF centralBinomProb
      rw [pow_mul]; norm_num
    have hp_pos : ∀ i ≤ r, 0 < binomPMF (2 * m) (m + i) := by
      intro i hi; unfold binomPMF
      exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    have hstep_rat : ∀ i < r,
        binomPMF (2 * m) (m + (i + 1)) =
          ((1 - (i : ℝ) / (m : ℝ)) / (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) * binomPMF (2 * m) (m + i) := by
      intro i hi
      unfold binomPMF
      have hnat : (m + i + 1) * Nat.choose (2 * m) (m + i + 1) = (m - i) * Nat.choose (2 * m) (m + i) := by
        have h := Nat.choose_succ_right_eq (2 * m) (m + i)
        rw [show 2 * m - (m + i) = m - i by omega] at h; linarith
      have hR : ((m + i + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) (m + i + 1) : ℝ) =
          ((m - i : ℕ) : ℝ) * (Nat.choose (2 * m) (m + i) : ℝ) := by exact_mod_cast hnat
      have hrat : ((m - i : ℕ) : ℝ) / ((m + i + 1 : ℕ) : ℝ) =
          (1 - (i : ℝ) / (m : ℝ)) / (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rw [Nat.cast_sub (by omega : i ≤ m)]; push_cast; field_simp [hm_pos.ne']; ring
      rw [← hrat, show m + (i + 1) = m + i + 1 by omega]
      have hden_ne : ((m + i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      rw [div_mul_div_comm, div_eq_div_iff h2ne (mul_ne_zero hden_ne h2ne)]
      linear_combination (2 : ℝ) ^ (2 * m) * hR
    have hp0_pos : 0 < binomPMF (2 * m) m := by simpa using hp_pos 0 (Nat.zero_le r)
    have hlog_tel : Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) =
        ∑ i ∈ Finset.range r,
          (Real.log (1 - (i : ℝ) / (m : ℝ)) - Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      have hstep : ∀ i < r, Real.log (binomPMF (2 * m) (m + (i + 1))) - Real.log (binomPMF (2 * m) (m + i)) =
          Real.log (1 - (i : ℝ) / (m : ℝ)) - Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        intro i hi
        have hnum_pos : 0 < 1 - (i : ℝ) / (m : ℝ) := by
          have : (i : ℝ) < (m : ℝ) := by exact_mod_cast (show i < m by omega)
          rw [sub_pos, div_lt_one hm_pos]; exact this
        have hden_pos : 0 < 1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [hstep_rat i hi, Real.log_mul (div_pos hnum_pos hden_pos).ne' (hp_pos i hi.le).ne',
          add_sub_cancel_right, Real.log_div hnum_pos.ne' hden_pos.ne']
      have hsum : ∀ n ≤ r, Real.log (binomPMF (2 * m) (m + n)) - Real.log (binomPMF (2 * m) m) =
          ∑ i ∈ Finset.range n,
            (Real.log (1 - (i : ℝ) / (m : ℝ)) - Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
        intro n hn; induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ← ih (by omega), ← hstep n (by omega)]; ring
      rw [Real.log_div (hp_pos r le_rfl).ne' hp0_pos.ne']
      exact hsum r le_rfl
    have hsum_odd_all : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_odd : ∑ i ∈ Finset.range r, (2 * (i : ℝ) + 1) = (r : ℝ) ^ 2 := hsum_odd_all r
    have hlog_err : |Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) + (r : ℝ) ^ 2 / (m : ℝ)| ≤
        33 * M ^ 4 / (m : ℝ) := by
      have hrew : Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) + (r : ℝ) ^ 2 / (m : ℝ) =
          (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) +
          ∑ i ∈ Finset.range r,
            ((Real.log (1 + -((i : ℝ) / (m : ℝ))) - (-((i : ℝ) / (m : ℝ)) - (-((i : ℝ) / (m : ℝ))) ^ 2 / 2)) -
             (Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
               (((i + 1 : ℕ) : ℝ) / (m : ℝ) - (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))) := by
        rw [hlog_tel, ← hsum_odd, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; rw [show 1 + -((i : ℝ) / (m : ℝ)) = 1 - (i : ℝ) / (m : ℝ) by ring]; ring
      rw [hrew]
      have hterm_le : ∀ i ∈ Finset.range r,
          |(Real.log (1 + -((i : ℝ) / (m : ℝ))) - (-((i : ℝ) / (m : ℝ)) - (-((i : ℝ) / (m : ℝ))) ^ 2 / 2)) -
           (Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
             (((i + 1 : ℕ) : ℝ) / (m : ℝ) - (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))| ≤
          4 * (((r : ℝ) + 1) / (m : ℝ)) ^ 3 := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hiR : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hir.le
        have hi1R : ((i + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by push_cast; linarith only [hiR]
        have hu1 : |-((i : ℝ) / (m : ℝ))| ≤ 1 / 2 := by
          rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hm_pos]; linarith only [hiR, hr_quarter]
        have hu2 : |((i + 1 : ℕ) : ℝ) / (m : ℝ)| ≤ 1 / 2 := by
          rw [abs_of_nonneg (by positivity), div_le_iff₀ hm_pos]
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
          linarith only [hi1R, hr_quarter, hm4]
        have he1 := log_one_add_quad_err hu1
        have he2 := log_one_add_quad_err hu2
        rw [abs_neg, abs_of_nonneg (show 0 ≤ (i : ℝ) / (m : ℝ) by positivity)] at he1
        rw [abs_of_nonneg (show 0 ≤ ((i + 1 : ℕ) : ℝ) / (m : ℝ) by positivity)] at he2
        have hp1 : ((i : ℝ) / (m : ℝ)) ^ 3 ≤ (((r : ℝ) + 1) / (m : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith only [hiR]) hm_pos.le) 3
        have hp2 : (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 3 ≤ (((r : ℝ) + 1) / (m : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hi1R hm_pos.le) 3
        have htri := abs_sub
          (Real.log (1 + -((i : ℝ) / (m : ℝ))) - (-((i : ℝ) / (m : ℝ)) - (-((i : ℝ) / (m : ℝ))) ^ 2 / 2))
          (Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
            (((i + 1 : ℕ) : ℝ) / (m : ℝ) - (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))
        linarith only [htri, he1, he2, hp1, hp2]
      have hsum_le : |∑ i ∈ Finset.range r,
          ((Real.log (1 + -((i : ℝ) / (m : ℝ))) - (-((i : ℝ) / (m : ℝ)) - (-((i : ℝ) / (m : ℝ))) ^ 2 / 2)) -
           (Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
             (((i + 1 : ℕ) : ℝ) / (m : ℝ) - (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2)))| ≤
          4 * (r : ℝ) * (((r : ℝ) + 1) / (m : ℝ)) ^ 3 := by
        calc _ ≤ ∑ i ∈ Finset.range r, _ := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range r, 4 * (((r : ℝ) + 1) / (m : ℝ)) ^ 3 := Finset.sum_le_sum hterm_le
          _ = 4 * (r : ℝ) * (((r : ℝ) + 1) / (m : ℝ)) ^ 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hr1_le : (r : ℝ) + 1 ≤ 2 * M * Real.sqrt (m : ℝ) := by
        have h1 : (1 : ℝ) ≤ M * Real.sqrt (m : ℝ) := by
          have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1); rwa [Real.sqrt_one] at this
          nlinarith only [hM, hrt1]
        linarith only [hr_le_Mrt, h1]
      have hterm1 : (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) ≤ M ^ 2 / (2 * (m : ℝ)) := by
        have hr2 : (r : ℝ) ^ 2 ≤ M ^ 2 * (m : ℝ) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_Mrt 2
          rwa [mul_pow, Real.sq_sqrt hm_pos.le] at this
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hr2, hm_pos]
      have hterm2 : 4 * (r : ℝ) * (((r : ℝ) + 1) / (m : ℝ)) ^ 3 ≤ 32 * M ^ 4 / (m : ℝ) := by
        have hcub : (((r : ℝ) + 1) / (m : ℝ)) ^ 3 ≤ (2 * M * Real.sqrt (m : ℝ) / (m : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr1_le hm_pos.le) 3
        calc 4 * (r : ℝ) * (((r : ℝ) + 1) / (m : ℝ)) ^ 3
            ≤ 4 * (M * Real.sqrt (m : ℝ)) * (2 * M * Real.sqrt (m : ℝ) / (m : ℝ)) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_le_Mrt (by norm_num)) hcub (by positivity) (by positivity)
          _ = 32 * M ^ 4 * (Real.sqrt (m : ℝ) ^ 2) ^ 2 / (m : ℝ) ^ 3 := by ring
          _ = 32 * M ^ 4 / (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
      have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith only [hM]
      have hM24 : M ^ 2 ≤ M ^ 4 := by nlinarith only [hM2_ge1]
      have htri := abs_add_le ((r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2))
        (∑ i ∈ Finset.range r,
          ((Real.log (1 + -((i : ℝ) / (m : ℝ))) - (-((i : ℝ) / (m : ℝ)) - (-((i : ℝ) / (m : ℝ))) ^ 2 / 2)) -
           (Real.log (1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) -
             (((i + 1 : ℕ) : ℝ) / (m : ℝ) - (((i + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))))
      rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2))] at htri
      have hMdiv : M ^ 2 / (2 * (m : ℝ)) ≤ M ^ 4 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith only [hM24, hm_pos]
      have h33 : M ^ 4 / (m : ℝ) + 32 * M ^ 4 / (m : ℝ) = 33 * M ^ 4 / (m : ℝ) := by ring
      linarith only [htri, hsum_le, hterm1, hterm2, hMdiv, h33]
    -- Exponentiate `log_err`:
    have hlog_half : |Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) + (r : ℝ) ^ 2 / (m : ℝ)| ≤ 1 / 2 := by
      have h1 : 33 * M ^ 4 / (m : ℝ) ≤ δ / 2 := by
        rw [div_le_iff₀ hm_pos]
        have hm' : 400 * M ^ 4 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm_M4
        have hM4 : (0 : ℝ) ≤ M ^ 4 := by positivity
        nlinarith only [hm', hM4]
      linarith only [hlog_err, h1, hδ_le1]
    have hrat_err : |binomPMF (2 * m) (m + r) / binomPMF (2 * m) m - Real.exp (-((r : ℝ) ^ 2 / (m : ℝ)))| ≤
        66 * M ^ 4 / (m : ℝ) := by
      set Δ := Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) + (r : ℝ) ^ 2 / (m : ℝ)
      have hrew : binomPMF (2 * m) (m + r) / binomPMF (2 * m) m - Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) =
          Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) * (Real.exp Δ - 1) := by
        have hpos : 0 < binomPMF (2 * m) (m + r) / binomPMF (2 * m) m :=
          div_pos (hp_pos r le_rfl) hp0_pos
        have h1 : Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) * Real.exp Δ =
            binomPMF (2 * m) (m + r) / binomPMF (2 * m) m := by
          rw [← Real.exp_add]; dsimp only [Δ]; rw [show -((r : ℝ) ^ 2 / (m : ℝ)) +
            (Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) + (r : ℝ) ^ 2 / (m : ℝ)) =
            Real.log (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m) by ring, Real.exp_log hpos]
        linarith only [h1]
      rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
      have he := abs_exp_sub_one_le_two_abs_pr hlog_half
      calc Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) * |Real.exp Δ - 1|
          ≤ 1 * (2 * |Δ|) := mul_le_mul hexp1 he (abs_nonneg _) zero_le_one
        _ ≤ 66 * M ^ 4 / (m : ℝ) := by
            dsimp only [Δ]
            have h233 : 2 * (33 * M ^ 4 / (m : ℝ)) = 66 * M ^ 4 / (m : ℝ) := by ring
            linarith only [hlog_err, h233]
    -- Peak approximation from `centralBinomProb_bounds`:
    have hpeak_id : 1 / Real.sqrt (Real.pi * (m : ℝ)) =
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0 := by
      unfold gaussianPDF
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hsq : (1 / Real.sqrt (Real.pi * (m : ℝ))) ^ 2 =
          ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, div_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity),
          Real.sq_sqrt h2m_pos.le, Real.sq_sqrt (by have := Real.pi_pos; positivity)]
        push_cast; field_simp [Real.pi_pos.ne', hm_pos.ne']
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (by have := Real.pi_pos; positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt
    have hpdf_id : (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0 * Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) =
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)) := by
      unfold gaussianPDF
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hexp_eq : -((r : ℝ) ^ 2 / (m : ℝ)) = -(((2 * (r : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)) ^ 2 / 2) := by
        rw [div_pow, Real.sq_sqrt h2m_pos.le]; push_cast; field_simp [hm_pos.ne']
      rw [hexp_eq]; ring
    have hcb := centralBinomProb_bounds hm1
    rw [div_eq_mul_one_div, ← hp0_eq, hpeak_id] at hcb
    have hpeak_err : |binomPMF (2 * m) m - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0| ≤
        (1 / (2 * (m : ℝ))) * ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0) := by
      rw [abs_le]; constructor
      · have h1 := hcb.1; rw [sub_mul, one_mul] at h1; linarith only [h1]
      · have h2 := hcb.2; have hnn : 0 ≤ (1 / (2 * (m : ℝ))) * ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0) := by
          have := gaussianPDF_pos 0; positivity
        linarith only [h2, hnn]
    have hp0_le : binomPMF (2 * m) m ≤ 2 / Real.sqrt ((2 * m : ℕ) : ℝ) := by
      calc binomPMF (2 * m) m ≤ (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0 := hcb.2
        _ ≤ (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (gaussianPDF_le_one 0) (by positivity)
        _ = 2 / Real.sqrt ((2 * m : ℕ) : ℝ) := mul_one _
    have hrew_tot : binomPMF (2 * m) (m + r) -
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)) =
        binomPMF (2 * m) m * (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m - Real.exp (-((r : ℝ) ^ 2 / (m : ℝ)))) +
        (binomPMF (2 * m) m - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0) * Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) := by
      rw [← hpdf_id, mul_sub, mul_div_cancel₀ _ hp0_pos.ne']; ring
    rw [hrew_tot]
    have htri := abs_add_le
      (binomPMF (2 * m) m * (binomPMF (2 * m) (m + r) / binomPMF (2 * m) m - Real.exp (-((r : ℝ) ^ 2 / (m : ℝ)))))
      ((binomPMF (2 * m) m - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0) * Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))))
    rw [abs_mul, abs_mul, abs_of_pos hp0_pos, abs_of_pos (Real.exp_pos _)] at htri
    have hA : binomPMF (2 * m) m * |binomPMF (2 * m) (m + r) / binomPMF (2 * m) m - Real.exp (-((r : ℝ) ^ 2 / (m : ℝ)))| ≤
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (66 * M ^ 4 / (m : ℝ)) :=
      mul_le_mul hp0_le hrat_err (abs_nonneg _) (by positivity)
    have hB : |binomPMF (2 * m) m - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0| * Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) ≤
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ))) := by
      have hexp1 : Real.exp (-((r : ℝ) ^ 2 / (m : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
      have h1 : (1 / (2 * (m : ℝ))) * ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0) ≤
          (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ))) := by
        have hle1 := gaussianPDF_le_one 0
        have hnn : 0 ≤ (1 / (2 * (m : ℝ))) * (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) := by positivity
        nlinarith only [hle1, hnn]
      calc _ ≤ ((1 / (2 * (m : ℝ))) * ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF 0)) * 1 :=
            mul_le_mul hpeak_err hexp1 (Real.exp_pos _).le (by have := gaussianPDF_pos 0; positivity)
        _ ≤ (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ))) := by linarith only [h1]
    have hfin : (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (66 * M ^ 4 / (m : ℝ)) +
        (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ))) ≤ ε / Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hnum : 2 * (66 * M ^ 4 / (m : ℝ) + 1 / (2 * (m : ℝ))) ≤ ε := by
        have hm' : 400 * M ^ 4 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm_M4
        have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith only [hM]
        have hM4 : 1 ≤ M ^ 4 := by nlinarith only [hM2_ge1]
        have h1 : 133 * M ^ 4 ≤ (m : ℝ) * δ := by nlinarith only [hm', hM4]
        have h2 : (132 * M ^ 4 + 1) / (m : ℝ) ≤ δ := (div_le_iff₀ hm_pos).mpr (by nlinarith only [h1, hM4])
        have h3 : 2 * (66 * M ^ 4 / (m : ℝ) + 1 / (2 * (m : ℝ))) = (132 * M ^ 4 + 1) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        linarith only [h2, h3, hδ_leε, hε]
      calc (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (66 * M ^ 4 / (m : ℝ)) +
            (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ)))
          = (2 * (66 * M ^ 4 / (m : ℝ) + 1 / (2 * (m : ℝ)))) / Real.sqrt ((2 * m : ℕ) : ℝ) := by ring
        _ ≤ ε / Real.sqrt ((2 * m : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum hrt2m_pos.le
    linarith only [htri, hA, hB, hfin]
  -- Combine `m ≤ j` and `j < m` by binomial symmetry:
  intro j hj hjbnd
  rcases le_or_gt m j with hmj | hjm
  · have hrew : j = m + (j - m) := by omega
    have hdiff : 2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) = 2 * ((j - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmj]; push_cast; ring
    rw [hdiff, abs_of_nonneg (by positivity)] at hjbnd
    rw [hdiff]
    have h := hright (j - m) (by omega) hjbnd
    rwa [← hrew] at h
  · have hsym : binomPMF (2 * m) j = binomPMF (2 * m) (m + (m - j)) := by
      rw [← binomPMF_symm hj, show 2 * m - j = m + (m - j) by omega]
    have hdiff : 2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) = -(2 * ((m - j : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hjm.le]; push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)] at hjbnd
    rw [hsym, hdiff, neg_div]
    have hpdf_neg : gaussianPDF (-(2 * ((m - j : ℕ) : ℝ) / Real.sqrt ((2 * m : ℕ) : ℝ))) =
        gaussianPDF (2 * ((m - j : ℕ) : ℝ) / Real.sqrt ((2 * m : ℕ) : ℝ)) := by
      unfold gaussianPDF; rw [neg_sq]
    rw [hpdf_neg]
    exact hright (m - j) (by omega) hjbnd

/-- Uniform 1D local CLT for ALL `n : ℕ` (both even AND odd via Pascal's identity!). -/
private theorem binomPMF_local_clt {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ j : ℕ, j ≤ n →
      |(2 * (j : ℝ) - (n : ℝ))| ≤ M * Real.sqrt (n : ℝ) →
      |binomPMF n j -
        (2 / Real.sqrt (n : ℝ)) * gaussianPDF ((2 * (j : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ))| ≤
        ε / Real.sqrt (n : ℝ) := by
  obtain ⟨N_even, hN_even⟩ := binomPMF_even_local_clt (M := M + 2) (by linarith) (ε := ε / 4) (by positivity)
  set N₁ : ℕ := max (2 * N_even + 10) (max (⌈100 * M ^ 2⌉₊ + 100) (⌈(100 * (M + 2) / ε) ^ 2⌉₊ + 100))
  refine ⟨N₁, fun n hn j hjn hjbnd => ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : N_even ≤ m := by omega
    have h1 := hN_even m hm j hjn (by
      have hMle : M ≤ M + 2 := by linarith
      exact le_trans hjbnd (mul_le_mul_of_nonneg_right hMle (Real.sqrt_nonneg _)))
    have hle : ε / 4 / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ ε / Real.sqrt ((2 * m : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact le_trans h1 hle
  · -- Odd `n = 2 * m + 1`: use `binomPMF (2m + 1) j = (1/2) binomPMF (2m) (j - 1) + (1/2) binomPMF (2m) j`!
    have hm : N_even ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrt2m : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.mpr h2m_pos
    have hrtn : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrt_le : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show 2 * m ≤ 2 * m + 1 by omega))
    have hMrt_lt : M * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by
      have h1 : 100 * M ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        have hle : ⌈100 * M ^ 2⌉₊ ≤ 2 * m + 1 := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have hsq : (M * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ^ 2 < (((2 * m + 1 : ℕ) : ℝ) / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith only [h1, hn_pos]
      nlinarith only [hsq, hM, hrtn, hn_pos]
    have hj_ge1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0] at hjbnd; simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_pos hn_pos] at hjbnd
      linarith only [hjbnd, hMrt_lt, hn_pos]
    have hj_le2m : j ≤ 2 * m := by
      by_contra hgt; have hj1 : j = 2 * m + 1 := by omega
      rw [hj1] at hjbnd
      rw [show 2 * ((2 * m + 1 : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by ring,
        abs_of_pos hn_pos] at hjbnd
      linarith only [hjbnd, hMrt_lt, hn_pos]
    have hpas : binomPMF (2 * m + 1) j =
        (1 / 2 : ℝ) * binomPMF (2 * m) (j - 1) + (1 / 2 : ℝ) * binomPMF (2 * m) j := by
      have h := binomPMF_succ_pascal (2 * m) (j - 1)
      rwa [show j - 1 + 1 = j by omega] at h
    have hrt_ratio : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hsq : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        rw [mul_pow, Real.sq_sqrt h2m_pos.le]; push_cast; linarith only [hm1]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hrt_sub : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ) ≤
        1 / Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hconj : (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) *
          (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + Real.sqrt ((2 * m : ℕ) : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hn_pos.le, Real.sq_sqrt h2m_pos.le]; push_cast; ring
      have hpos : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + Real.sqrt ((2 * m : ℕ) : ℝ) := by positivity
      have heq : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ) =
          1 / (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + Real.sqrt ((2 * m : ℕ) : ℝ)) := by
        rw [eq_div_iff hpos.ne']; exact hconj
      rw [heq]; exact one_div_le_one_div_of_le hrt2m (by linarith only [hrtn])
    have hrt_ge2 : (2 : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hsq : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m by omega)
      have h := Real.sqrt_le_sqrt hsq; rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hMrt_cmp : M * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ (M + 2) * Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have h1 : M * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) ≤
          M / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hrt_sub (by linarith only [hM])
        rwa [mul_one_div] at h
      have h2 : M / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
        rw [div_le_iff₀ hrt2m, Real.mul_self_sqrt h2m_pos.le]
        have hm100 : 100 * M ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          have hle : ⌈100 * M ^ 2⌉₊ ≤ 2 * m + 1 := by omega
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        push_cast at hm100 ⊢; nlinarith only [hm100, hM]
      linarith only [h1, h2, hrt_ge2]
    have hbnd_lo : |2 * ((j - 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ)| ≤ (M + 2) * Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hrew : 2 * ((j - 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) = (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hj_ge1]; push_cast; ring
      rw [hrew]; have ht := abs_sub (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) 1
      rw [abs_of_pos one_pos] at ht; linarith only [ht, hjbnd, hMrt_cmp]
    have hbnd_hi : |2 * (j : ℝ) - ((2 * m : ℕ) : ℝ)| ≤ (M + 2) * Real.sqrt ((2 * m : ℕ) : ℝ) := by
      have hrew : 2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) = (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) + 1 := by
        push_cast; ring
      rw [hrew]; have ht := abs_add_le (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) 1
      rw [abs_of_pos one_pos] at ht; linarith only [ht, hjbnd, hMrt_cmp]
    have hE1 := hN_even m hm (j - 1) (by omega) hbnd_lo
    have hE2 := hN_even m hm j hj_le2m hbnd_hi
    -- Compare `(2 / √(2m)) φ(z_±)` to `(2 / √(2m+1)) φ(z)`:
    set z := (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
    set z₁ := (2 * ((j - 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)
    set z₂ := (2 * (j : ℝ) - ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)
    have hz_shift : ∀ w : ℝ, |w - (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ))| ≤ 1 →
        |w / Real.sqrt ((2 * m : ℕ) : ℝ) - z| ≤ (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
      intro w hw
      have hrew : w / Real.sqrt ((2 * m : ℕ) : ℝ) - z =
          (w - (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ))) / Real.sqrt ((2 * m : ℕ) : ℝ) +
          (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) *
            (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) /
            (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
        dsimp only [z]; field_simp [hrt2m.ne', hrtn.ne']; ring
      rw [hrew]
      have htri := abs_add_le
        ((w - (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ))) / Real.sqrt ((2 * m : ℕ) : ℝ))
        ((2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) /
          (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)))
      rw [abs_div, abs_of_pos hrt2m, abs_div, abs_mul, abs_of_pos (mul_pos hrt2m hrtn),
        abs_of_nonneg (show 0 ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ) by linarith only [hrt_le])] at htri
      have hA : |w - (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ))| / Real.sqrt ((2 * m : ℕ) : ℝ) ≤
          1 / Real.sqrt ((2 * m : ℕ) : ℝ) := div_le_div_of_nonneg_right hw hrt2m.le
      have hB : |2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| *
            (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) /
            (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
          M / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        have hmul := mul_le_mul hjbnd hrt_sub (by linarith only [hrt_le]) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hrt2m hrtn).le
        have hsimp : M * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((2 * m : ℕ) : ℝ)) /
            (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) =
            M / ((2 * m : ℕ) : ℝ) := by
          have hsq : Real.sqrt ((2 * m : ℕ) : ℝ) ^ 2 = ((2 * m : ℕ) : ℝ) := Real.sq_sqrt h2m_pos.le
          field_simp [hrt2m.ne', hrtn.ne', h2m_pos.ne']
          rw [hsq]
        have hle2 : M / ((2 * m : ℕ) : ℝ) ≤ M / Real.sqrt ((2 * m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hM]) hrt2m
            (by nlinarith only [Real.sq_sqrt h2m_pos.le, hrt_ge2])
        linarith only [hdiv, hsimp, hle2]
      have hsum_eq : 1 / Real.sqrt ((2 * m : ℕ) : ℝ) + M / Real.sqrt ((2 * m : ℕ) : ℝ) ≤
          (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hrt2m.le
      linarith only [htri, hA, hB, hsum_eq]
    have hz1_d : |z₁ - z| ≤ (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) :=
      hz_shift _ (by rw [Nat.cast_sub hj_ge1]; push_cast; rw [show 2 * ((j : ℝ) - 1) - (2 * (m : ℝ)) - (2 * (j : ℝ) - (2 * (m : ℝ) + 1)) = -1 by ring]; norm_num)
    have hz2_d : |z₂ - z| ≤ (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) :=
      hz_shift _ (by push_cast; rw [show 2 * (j : ℝ) - 2 * (m : ℝ) - (2 * (j : ℝ) - (2 * (m : ℝ) + 1)) = 1 by ring]; norm_num)
    have hcmp : ∀ z' : ℝ, |z' - z| ≤ (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) →
        |(2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z' -
         (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z| ≤
          (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
      intro z' hz'
      have hrew : (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z' -
          (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z =
          (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (gaussianPDF z' - gaussianPDF z) +
          (2 / Real.sqrt ((2 * m : ℕ) : ℝ) - 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z := by ring
      rw [hrew]
      have htri := abs_add_le ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * (gaussianPDF z' - gaussianPDF z))
        ((2 / Real.sqrt ((2 * m : ℕ) : ℝ) - 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt ((2 * m : ℕ) : ℝ)),
        abs_of_pos (gaussianPDF_pos z)] at htri
      have h1 : (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * |gaussianPDF z' - gaussianPDF z| ≤
          (2 * (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (le_trans (gaussianPDF_lipschitz z' z) hz') (by positivity : 0 ≤ 2 / Real.sqrt ((2 * m : ℕ) : ℝ))
        linarith only [h, show (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * ((M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) =
          (2 * (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) by ring]
      have h2 : |2 / Real.sqrt ((2 * m : ℕ) : ℝ) - 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)| * gaussianPDF z ≤
          (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        have hsub_eq : 2 / Real.sqrt ((2 * m : ℕ) : ℝ) - 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
            2 * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) /
              (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
          field_simp [hrt2m.ne', hrtn.ne']
        rw [hsub_eq, abs_of_nonneg (div_nonneg (by linarith only [hrt_le]) (mul_pos hrt2m hrtn).le)]
        have hle1 : 2 * (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - Real.sqrt ((2 * m : ℕ) : ℝ)) /
            (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ≤
            (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
          have hone : 1 / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [hrt_ge2]) hrt2m.le
          calc _ ≤ 2 * (1 / Real.sqrt ((2 * m : ℕ) : ℝ)) /
                (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt_sub (by norm_num)) (mul_pos hrt2m hrtn).le
            _ ≤ 2 * 1 / (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ)) :=
                div_le_div₀ (by norm_num) (by linarith only [hone]) (mul_pos hrt2m hrt2m)
                  (mul_le_mul_of_nonneg_left hrt_le hrt2m.le)
            _ = (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) := by ring
        have hle2 := mul_le_mul_of_nonneg_right hle1 (gaussianPDF_pos z).le
        have hle3 : ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z ≤
            (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) :=
          mul_le_of_le_one_right (by positivity) (gaussianPDF_le_one z)
        linarith only [hle2, hle3]
      have hrt_big : 100 * (M + 2) / ε ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        have h1 : ⌈(100 * (M + 2) / ε) ^ 2⌉₊ ≤ 2 * m + 1 := by omega
        have h2 : (100 * (M + 2) / ε) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        have h3 := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at h3
      have hrt2m_big : 50 * (M + 2) / ε ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
        have hrew2 : 100 * (M + 2) / ε = 2 * (50 * (M + 2) / ε) := by ring
        linarith only [hrt_big, hrt_ratio, hrew2]
      have hnum : (2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) * 2 ≤ ε / 2 := by
        have h1 : 50 * (M + 2) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp hrt2m_big
        have h2 : 4 * (2 * (M + 2) + 2) ≤ 50 * (M + 2) := by linarith only [hM]
        have h3 : (2 * (M + 2) + 2) * 2 / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hrt2m]; nlinarith only [h1, h2]
        linarith only [h3, show (2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) * 2 =
          (2 * (M + 2) + 2) * 2 / Real.sqrt ((2 * m : ℕ) : ℝ) by ring]
      have hcomb : (2 * (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) +
          (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) ≤
          (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        have heq1 : (2 * (M + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) +
            (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) =
            ((2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ) := by ring
        rw [heq1]
        calc ((2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / Real.sqrt ((2 * m : ℕ) : ℝ)
            ≤ ((2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ)) / (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hrt_ratio])
          _ = ((2 * (M + 2) + 2) / Real.sqrt ((2 * m : ℕ) : ℝ) * 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
          _ ≤ (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum hrtn.le
      linarith only [htri, h1, h2, hcomb]
    have hE1' : |binomPMF (2 * m) (j - 1) - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z| ≤
        ε / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
      have htri := abs_add_le (binomPMF (2 * m) (j - 1) - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z₁)
        ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z₁ - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z)
      rw [sub_add_sub_cancel] at htri
      have h1 : (ε / 4) / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        calc (ε / 4) / Real.sqrt ((2 * m : ℕ) : ℝ)
            ≤ (ε / 4) / (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hrt_ratio])
          _ = (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
      have hc := hcmp z₁ hz1_d
      have hadd : (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
          ε / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
      linarith only [htri, hE1, h1, hc, hadd]
    have hE2' : |binomPMF (2 * m) j - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z| ≤
        ε / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
      have htri := abs_add_le (binomPMF (2 * m) j - (2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z₂)
        ((2 / Real.sqrt ((2 * m : ℕ) : ℝ)) * gaussianPDF z₂ - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z)
      rw [sub_add_sub_cancel] at htri
      have h1 : (ε / 4) / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        calc (ε / 4) / Real.sqrt ((2 * m : ℕ) : ℝ)
            ≤ (ε / 4) / (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hrt_ratio])
          _ = (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
      have hc := hcmp z₂ hz2_d
      have hadd : (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (ε / 2) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
          ε / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
      linarith only [htri, hE2, h1, hc, hadd]
    rw [hpas]
    have hrew : (1 / 2 : ℝ) * binomPMF (2 * m) (j - 1) + (1 / 2 : ℝ) * binomPMF (2 * m) j -
        (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z =
        (1 / 2) * (binomPMF (2 * m) (j - 1) - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z) +
        (1 / 2) * (binomPMF (2 * m) j - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z) := by ring
    rw [hrew]
    have htri := abs_add_le
      ((1 / 2 : ℝ) * (binomPMF (2 * m) (j - 1) - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z))
      ((1 / 2 : ℝ) * (binomPMF (2 * m) j - (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * gaussianPDF z))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith only [htri, hE1', hE2']

/-- Helper: pointwise 2D Wald–Wolfowitz local CLT with Gaussian parallelogram factorization. -/
private theorem wald_wolfowitz_2D_local_clt_pt {M ε : ℝ} (hM_ge2 : 2 ≤ M) (hε : 0 < ε)
    {N_loc k o r : ℕ}
    (hN_loc : ∀ n : ℕ, N_loc ≤ n → ∀ j : ℕ, j ≤ n →
      |2 * (j : ℝ) - (n : ℝ)| ≤ (4 * M + 4) * Real.sqrt (n : ℝ) →
      |binomPMF n j - (2 / Real.sqrt (n : ℝ)) * gaussianPDF ((2 * (j : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ))| ≤
        min (ε / (2000 * M ^ 2)) (1 / 10) / Real.sqrt (n : ℝ))
    (hkN : 8 * N_loc + 100 ≤ k)
    (hrt_k_big : 50000 * M ^ 4 / min ε 1 ≤ Real.sqrt (k : ℝ))
    (hrt_k_100M : 100 * M ≤ Real.sqrt (k : ℝ))
    (hzO_abs : |(2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)| ≤ M)
    (hzR_abs : |(2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)| ≤ M) :
    |ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r) -
      ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
      ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))| ≤
    ε / (64 * M ^ 2 * (k : ℝ)) := by
  set δ_loc : ℝ := min (ε / (2000 * M ^ 2)) (1 / 10)
  have hM_pos : 0 < M := by linarith only [hM_ge2]
  have hδ_loc_pos : 0 < δ_loc := lt_min (by positivity) (by norm_num)
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hrt_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hMrt_k_le : M * Real.sqrt (k : ℝ) ≤ (k : ℝ) / 100 := by
    have hm := mul_le_mul_of_nonneg_right hrt_k_100M hrt_k.le
    rw [Real.mul_self_sqrt hk_pos.le] at hm; linarith only [hm]
  have hrt_k1_ge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    have hsq : (Real.sqrt (k : ℝ) / 2) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [div_pow, Real.sq_sqrt hk_pos.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      linarith only [hk4]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hrt_k1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
  set zO : ℝ := (2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)
  set zR : ℝ := (2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)
  set a : ℝ := 2 * (o : ℝ) - (k : ℝ)
  set b : ℝ := 2 * (r : ℝ) - ((k : ℝ) + 1)
  have ha_abs : |a| ≤ M * Real.sqrt (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right hzO_abs hrt_k.le
    rwa [show |zO| * Real.sqrt (k : ℝ) = |a| by dsimp only [zO, a]; rw [abs_div, abs_of_pos hrt_k, div_mul_cancel₀ _ hrt_k.ne']] at this
  have hb_abs : |b| ≤ M * Real.sqrt (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hzR_abs hrt_k1.le
    rw [show |zR| * Real.sqrt ((k - 1 : ℕ) : ℝ) = |b| by
      dsimp only [zR, b]; rw [abs_div, abs_of_pos hrt_k1, div_mul_cancel₀ _ hrt_k1.ne']] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hrt_k1_le hM_pos.le)
  have ho_lo : (k : ℝ) / 4 ≤ (o : ℝ) := by linarith only [(abs_le.mp ha_abs).1, hMrt_k_le, hk_pos]
  have ho_hi : (o : ℝ) ≤ 3 * (k : ℝ) / 4 := by linarith only [(abs_le.mp ha_abs).2, hMrt_k_le, hk_pos]
  have hr_lo : (k : ℝ) / 4 ≤ (r : ℝ) := by linarith only [(abs_le.mp hb_abs).1, hMrt_k_le, hk_pos]
  have hr_hi : (r : ℝ) ≤ 3 * (k : ℝ) / 4 + 1 := by linarith only [(abs_le.mp hb_abs).2, hMrt_k_le, hk_pos]
  have ho1 : 1 ≤ o := by
    have : (1 : ℝ) ≤ (o : ℝ) := by linarith only [ho_lo, (show (100 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 100 ≤ k by omega))]
    exact_mod_cast this
  have hok1 : o ≤ k - 1 := by
    have : (o : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith only [ho_hi, (show (100 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 100 ≤ k by omega))]
    exact_mod_cast this
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (r : ℝ) := by linarith only [hr_lo, (show (100 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 100 ≤ k by omega))]
    exact_mod_cast this
  set n₁ : ℕ := o - 1
  set n₂ : ℕ := k - o - 1
  have hn₁_ge : N_loc ≤ n₁ := by
    have : (N_loc : ℝ) ≤ (n₁ : ℝ) := by
      dsimp only [n₁]; rw [Nat.cast_sub ho1, Nat.cast_one]
      have hkNR : 8 * (N_loc : ℝ) + 100 ≤ (k : ℝ) := by exact_mod_cast hkN
      linarith only [ho_lo, hkNR]
    exact_mod_cast this
  have hn₂_ge : N_loc ≤ n₂ := by
    have : (N_loc : ℝ) ≤ (n₂ : ℝ) := by
      dsimp only [n₂]; rw [Nat.cast_sub (by omega : 1 ≤ k - o), Nat.cast_sub (by omega : o ≤ k), Nat.cast_one]
      have hkNR : 8 * (N_loc : ℝ) + 100 ≤ (k : ℝ) := by exact_mod_cast hkN
      linarith only [ho_hi, hkNR]
    exact_mod_cast this
  have hn₁_cast : (n₁ : ℝ) = ((k : ℝ) + a) / 2 - 1 := by
    dsimp only [n₁, a]; rw [Nat.cast_sub ho1, Nat.cast_one]; ring
  have hn₂_cast : (n₂ : ℝ) = ((k : ℝ) - a) / 2 - 1 := by
    dsimp only [n₂, a]; rw [Nat.cast_sub (by omega : 1 ≤ k - o), Nat.cast_sub (by omega : o ≤ k), Nat.cast_one]; ring
  have hn₁_lo : (k : ℝ) / 3 ≤ (n₁ : ℝ) := by
    have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
    linarith only [hn₁_cast, (abs_le.mp ha_abs).1, hMrt_k_le, hk100]
  have hn₂_lo : (k : ℝ) / 3 ≤ (n₂ : ℝ) := by
    have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
    linarith only [hn₂_cast, (abs_le.mp ha_abs).2, hMrt_k_le, hk100]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith only [hn₁_lo, hk_pos]
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by linarith only [hn₂_lo, hk_pos]
  have hrt1_pos : 0 < Real.sqrt (n₁ : ℝ) := Real.sqrt_pos.mpr hn₁_pos
  have hrt2_pos : 0 < Real.sqrt (n₂ : ℝ) := Real.sqrt_pos.mpr hn₂_pos
  have hrt1_ge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (n₁ : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (k : ℝ) / 4 ≤ (n₁ : ℝ) by linarith only [hn₁_lo, hk_pos])
    rwa [Real.sqrt_div hk_pos.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hrt2_ge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (n₂ : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (k : ℝ) / 4 ≤ (n₂ : ℝ) by linarith only [hn₂_lo, hk_pos])
    rwa [Real.sqrt_div hk_pos.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hpair : ∀ j₁ j₂ : ℕ,
      |2 * (j₁ : ℝ) - (n₁ : ℝ) - (b - a) / 2| ≤ 2 →
      |2 * (j₂ : ℝ) - (n₂ : ℝ) - (b + a) / 2| ≤ 2 →
      |(1 / 2 : ℝ) * binomPMF n₁ j₁ * binomPMF n₂ j₂ -
        ((2 / Real.sqrt (k : ℝ)) * gaussianPDF zO) *
        ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF zR)| ≤ ε / (64 * M ^ 2 * (k : ℝ)) := by
    intro j₁ j₂ hj₁ hj₂
    have hj₁_abs : |2 * (j₁ : ℝ) - (n₁ : ℝ)| ≤ (4 * M + 4) * Real.sqrt (n₁ : ℝ) := by
      have ht1 := abs_sub (2 * (j₁ : ℝ) - (n₁ : ℝ) - (b - a) / 2) (-((b - a) / 2))
      rw [sub_neg_eq_add, sub_add_cancel, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num] at ht1
      have ht2 := abs_sub b a
      have hrt1_ge1 : (1 : ℝ) ≤ Real.sqrt (n₁ : ℝ) := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n₁ : ℝ) by linarith only [hn₁_lo, hk100])
        rwa [Real.sqrt_one] at h
      have hba : |b - a| / 2 ≤ M * Real.sqrt (k : ℝ) := by linarith only [ht2, ha_abs, hb_abs]
      have hM1 : M * Real.sqrt (k : ℝ) ≤ 2 * M * Real.sqrt (n₁ : ℝ) := by nlinarith only [hrt1_ge, hM_pos]
      nlinarith only [ht1, hj₁, hba, hM1, hrt1_ge1, hM_ge2]
    have hj₂_abs : |2 * (j₂ : ℝ) - (n₂ : ℝ)| ≤ (4 * M + 4) * Real.sqrt (n₂ : ℝ) := by
      have ht1 := abs_sub (2 * (j₂ : ℝ) - (n₂ : ℝ) - (b + a) / 2) (-((b + a) / 2))
      rw [sub_neg_eq_add, sub_add_cancel, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num] at ht1
      have ht2 := abs_add_le b a
      have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt (n₂ : ℝ) := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n₂ : ℝ) by linarith only [hn₂_lo, hk100])
        rwa [Real.sqrt_one] at h
      have hba : |b + a| / 2 ≤ M * Real.sqrt (k : ℝ) := by linarith only [ht2, ha_abs, hb_abs]
      have hM2 : M * Real.sqrt (k : ℝ) ≤ 2 * M * Real.sqrt (n₂ : ℝ) := by nlinarith only [hrt2_ge, hM_pos]
      nlinarith only [ht1, hj₂, hba, hM2, hrt2_ge1, hM_ge2]
    have hj₁_le : j₁ ≤ n₁ := by
      have h1 : 2 * (j₁ : ℝ) - (n₁ : ℝ) ≤ (n₁ : ℝ) := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        linarith only [(abs_le.mp hj₁).2, (abs_le.mp ha_abs).1, (abs_le.mp hb_abs).2, hMrt_k_le, hn₁_lo, hk100]
      have h2 : (j₁ : ℝ) ≤ (n₁ : ℝ) := by linarith only [h1]
      exact_mod_cast h2
    have hj₂_le : j₂ ≤ n₂ := by
      have h1 : 2 * (j₂ : ℝ) - (n₂ : ℝ) ≤ (n₂ : ℝ) := by
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
        linarith only [(abs_le.mp hj₂).2, (abs_le.mp ha_abs).2, (abs_le.mp hb_abs).2, hMrt_k_le, hn₂_lo, hk100]
      have h2 : (j₂ : ℝ) ≤ (n₂ : ℝ) := by linarith only [h1]
      exact_mod_cast h2
    have hloc1 := hN_loc n₁ hn₁_ge j₁ hj₁_le hj₁_abs
    have hloc2 := hN_loc n₂ hn₂_ge j₂ hj₂_le hj₂_abs
    set p₁ := binomPMF n₁ j₁
    set p₂ := binomPMF n₂ j₂
    set z₁ := (2 * (j₁ : ℝ) - (n₁ : ℝ)) / Real.sqrt (n₁ : ℝ)
    set z₂ := (2 * (j₂ : ℝ) - (n₂ : ℝ)) / Real.sqrt (n₂ : ℝ)
    set g₁ := (2 / Real.sqrt (n₁ : ℝ)) * gaussianPDF z₁
    set g₂ := (2 / Real.sqrt (n₂ : ℝ)) * gaussianPDF z₂
    have hg₁_le : g₁ ≤ 2 / Real.sqrt (n₁ : ℝ) := by
      dsimp only [g₁]; exact mul_le_of_le_one_right (by positivity) (gaussianPDF_le_one z₁)
    have hg₂_le : g₂ ≤ 2 / Real.sqrt (n₂ : ℝ) := by
      dsimp only [g₂]; exact mul_le_of_le_one_right (by positivity) (gaussianPDF_le_one z₂)
    have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; have := gaussianPDF_pos z₂; positivity
    have hp₁_le : p₁ ≤ 3 / Real.sqrt (n₁ : ℝ) := by
      have hδ1 : δ_loc ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have h1 := (abs_le.mp hloc1).2
      linarith only [h1, hg₁_le, div_le_div_of_nonneg_right hδ1 hrt1_pos.le,
        show 2 / Real.sqrt (n₁ : ℝ) + 1 / Real.sqrt (n₁ : ℝ) = 3 / Real.sqrt (n₁ : ℝ) by ring]
    have hprod_loc : |(1 / 2 : ℝ) * p₁ * p₂ - (1 / 2 : ℝ) * g₁ * g₂| ≤ 10 * δ_loc / (k : ℝ) := by
      have hrew : (1 / 2 : ℝ) * p₁ * p₂ - (1 / 2 : ℝ) * g₁ * g₂ =
          (1 / 2) * p₁ * (p₂ - g₂) + (1 / 2) * (p₁ - g₁) * g₂ := by ring
      rw [hrew]
      have htri := abs_add_le ((1 / 2 : ℝ) * p₁ * (p₂ - g₂)) ((1 / 2 : ℝ) * (p₁ - g₁) * g₂)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        abs_of_nonneg (binomPMF_nonneg n₁ j₁), abs_of_pos hg₂_pos] at htri
      have hA : (1 / 2 : ℝ) * p₁ * |p₂ - g₂| ≤ (1 / 2) * (3 / Real.sqrt (n₁ : ℝ)) * (δ_loc / Real.sqrt (n₂ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp₁_le (by norm_num)) hloc2 (abs_nonneg _) (by positivity)
      have hB : (1 / 2 : ℝ) * |p₁ - g₁| * g₂ ≤ (1 / 2) * (δ_loc / Real.sqrt (n₁ : ℝ)) * (2 / Real.sqrt (n₂ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hloc1 (by norm_num)) hg₂_le hg₂_pos.le (by positivity)
      have hprod_rt : (k : ℝ) / 4 ≤ Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ) := by
        have hm := mul_le_mul hrt1_ge hrt2_ge (by positivity) hrt1_pos.le
        have hsq : Real.sqrt (k : ℝ) / 2 * (Real.sqrt (k : ℝ) / 2) = (k : ℝ) / 4 := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hk_pos.le]; norm_num
        linarith only [hm, hsq]
      have hcomb : (1 / 2 : ℝ) * (3 / Real.sqrt (n₁ : ℝ)) * (δ_loc / Real.sqrt (n₂ : ℝ)) +
          (1 / 2 : ℝ) * (δ_loc / Real.sqrt (n₁ : ℝ)) * (2 / Real.sqrt (n₂ : ℝ)) =
          (5 / 2) * δ_loc / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) := by ring
      have hdiv : (5 / 2) * δ_loc / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) ≤ 10 * δ_loc / (k : ℝ) := by
        calc (5 / 2) * δ_loc / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))
            ≤ (5 / 2) * δ_loc / ((k : ℝ) / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_rt
          _ = 10 * δ_loc / (k : ℝ) := by ring
      linarith only [htri, hA, hB, hcomb, hdiv]
    have hrt_n1_cmp : |Real.sqrt (n₁ : ℝ) - Real.sqrt ((k : ℝ) / 2)| ≤ 2 * M := by
      have hconj : (Real.sqrt (n₁ : ℝ) - Real.sqrt ((k : ℝ) / 2)) *
          (Real.sqrt (n₁ : ℝ) + Real.sqrt ((k : ℝ) / 2)) = (n₁ : ℝ) - (k : ℝ) / 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hn₁_pos.le, Real.sq_sqrt (by positivity)]
      have hpos : 0 < Real.sqrt (n₁ : ℝ) + Real.sqrt ((k : ℝ) / 2) := by positivity
      have hge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (n₁ : ℝ) + Real.sqrt ((k : ℝ) / 2) := by
        linarith only [hrt1_ge, Real.sqrt_nonneg ((k : ℝ) / 2)]
      have heq : Real.sqrt (n₁ : ℝ) - Real.sqrt ((k : ℝ) / 2) =
          ((n₁ : ℝ) - (k : ℝ) / 2) / (Real.sqrt (n₁ : ℝ) + Real.sqrt ((k : ℝ) / 2)) := by
        rw [eq_div_iff hpos.ne']; exact hconj
      rw [heq, abs_div, abs_of_pos hpos]
      have hnum : |(n₁ : ℝ) - (k : ℝ) / 2| ≤ M * Real.sqrt (k : ℝ) := by
        rw [hn₁_cast, show ((k : ℝ) + a) / 2 - 1 - (k : ℝ) / 2 = a / 2 - 1 by ring]
        have ht := abs_sub (a / 2) 1
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num] at ht
        have h1 : (1 : ℝ) ≤ (M / 2) * Real.sqrt (k : ℝ) := by nlinarith only [hM_ge2, hrt_k_100M]
        linarith only [ht, ha_abs, h1]
      calc |(n₁ : ℝ) - (k : ℝ) / 2| / (Real.sqrt (n₁ : ℝ) + Real.sqrt ((k : ℝ) / 2))
          ≤ (M * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hge
        _ = 2 * M := by field_simp [hrt_k.ne']
    have hrt_n2_cmp : |Real.sqrt (n₂ : ℝ) - Real.sqrt ((k : ℝ) / 2)| ≤ 2 * M := by
      have hconj : (Real.sqrt (n₂ : ℝ) - Real.sqrt ((k : ℝ) / 2)) *
          (Real.sqrt (n₂ : ℝ) + Real.sqrt ((k : ℝ) / 2)) = (n₂ : ℝ) - (k : ℝ) / 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hn₂_pos.le, Real.sq_sqrt (by positivity)]
      have hpos : 0 < Real.sqrt (n₂ : ℝ) + Real.sqrt ((k : ℝ) / 2) := by positivity
      have hge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (n₂ : ℝ) + Real.sqrt ((k : ℝ) / 2) := by
        linarith only [hrt2_ge, Real.sqrt_nonneg ((k : ℝ) / 2)]
      have heq : Real.sqrt (n₂ : ℝ) - Real.sqrt ((k : ℝ) / 2) =
          ((n₂ : ℝ) - (k : ℝ) / 2) / (Real.sqrt (n₂ : ℝ) + Real.sqrt ((k : ℝ) / 2)) := by
        rw [eq_div_iff hpos.ne']; exact hconj
      rw [heq, abs_div, abs_of_pos hpos]
      have hnum : |(n₂ : ℝ) - (k : ℝ) / 2| ≤ M * Real.sqrt (k : ℝ) := by
        rw [hn₂_cast, show ((k : ℝ) - a) / 2 - 1 - (k : ℝ) / 2 = -(a / 2) - 1 by ring]
        have ht := abs_sub (-(a / 2)) 1
        rw [abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num] at ht
        have h1 : (1 : ℝ) ≤ (M / 2) * Real.sqrt (k : ℝ) := by nlinarith only [hM_ge2, hrt_k_100M]
        linarith only [ht, ha_abs, h1]
      calc |(n₂ : ℝ) - (k : ℝ) / 2| / (Real.sqrt (n₂ : ℝ) + Real.sqrt ((k : ℝ) / 2))
          ≤ (M * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hge
        _ = 2 * M := by field_simp [hrt_k.ne']
    have hrt_k1_diff : |Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)| ≤ 1 / Real.sqrt (k : ℝ) := by
      have hconj : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      have hpos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_nonneg (by linarith only [hrt_k1_le]),
        show Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) by rw [eq_div_iff hpos.ne']; exact hconj]
      exact one_div_le_one_div_of_le hrt_k (by linarith only [hrt_k1])
    have hb_div_cmp : |b / Real.sqrt (k : ℝ) - zR| ≤ 2 * M / (k : ℝ) := by
      have hrew : b / Real.sqrt (k : ℝ) - zR =
          -(b * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        dsimp only [zR]; field_simp [hrt_k.ne', hrt_k1.ne']; ring
      rw [hrew, abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos hrt_k hrt_k1)]
      have hmul := mul_le_mul hb_abs hrt_k1_diff (abs_nonneg _) (by positivity)
      calc |b| * |Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)| / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))
          ≤ (M * Real.sqrt (k : ℝ) * (1 / Real.sqrt (k : ℝ))) / (Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hmul (by positivity) (mul_le_mul_of_nonneg_left hrt_k1_ge hrt_k.le)
        _ = 2 * M / (k : ℝ) := by
            rw [show M * Real.sqrt (k : ℝ) * (1 / Real.sqrt (k : ℝ)) = M by field_simp [hrt_k.ne'],
              show Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) / 2) = (k : ℝ) / 2 by
                rw [mul_div_assoc', Real.mul_self_sqrt hk_pos.le]]
            ring
    have hz_diff_gen : ∀ (n_s : ℕ) (w c_lin : ℝ),
        Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (n_s : ℝ) →
        |Real.sqrt (n_s : ℝ) - Real.sqrt ((k : ℝ) / 2)| ≤ 2 * M →
        |w - c_lin / 2| ≤ 2 → |c_lin| ≤ 2 * M * Real.sqrt (k : ℝ) →
        |w / Real.sqrt (n_s : ℝ) - (c_lin / Real.sqrt (k : ℝ)) / Real.sqrt 2| ≤
          12 * M ^ 2 / Real.sqrt (k : ℝ) := by
      intro n_s w c_lin hrt_s_ge hrt_s_cmp hw hc_abs
      have hrt_s_pos : 0 < Real.sqrt (n_s : ℝ) := by linarith only [hrt_s_ge, hrt_k]
      have hrt2_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hrtk2_pos : 0 < Real.sqrt ((k : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
      have hrtk2_eq : Real.sqrt ((k : ℝ) / 2) = Real.sqrt (k : ℝ) / Real.sqrt 2 := Real.sqrt_div hk_pos.le 2
      have hrew : w / Real.sqrt (n_s : ℝ) - (c_lin / Real.sqrt (k : ℝ)) / Real.sqrt 2 =
          (w - c_lin / 2) / Real.sqrt (n_s : ℝ) +
          (c_lin / 2) * (Real.sqrt ((k : ℝ) / 2) - Real.sqrt (n_s : ℝ)) /
            (Real.sqrt (n_s : ℝ) * Real.sqrt ((k : ℝ) / 2)) := by
        have h1 : (c_lin / 2) / Real.sqrt ((k : ℝ) / 2) = (c_lin / Real.sqrt (k : ℝ)) / Real.sqrt 2 := by
          rw [hrtk2_eq]; field_simp [hrt_k.ne', hrt2_pos'.ne']
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linear_combination c_lin * hsq
        have h2 : (w - c_lin / 2) / Real.sqrt (n_s : ℝ) +
            (c_lin / 2) * (Real.sqrt ((k : ℝ) / 2) - Real.sqrt (n_s : ℝ)) /
              (Real.sqrt (n_s : ℝ) * Real.sqrt ((k : ℝ) / 2)) =
            w / Real.sqrt (n_s : ℝ) - (c_lin / 2) / Real.sqrt ((k : ℝ) / 2) := by
          field_simp [hrt_s_pos.ne', hrtk2_pos.ne']; ring
        linarith only [h1, h2]
      rw [hrew]
      have htri := abs_add_le ((w - c_lin / 2) / Real.sqrt (n_s : ℝ))
        ((c_lin / 2) * (Real.sqrt ((k : ℝ) / 2) - Real.sqrt (n_s : ℝ)) /
          (Real.sqrt (n_s : ℝ) * Real.sqrt ((k : ℝ) / 2)))
      rw [abs_div, abs_of_pos hrt_s_pos, abs_div, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_pos (mul_pos hrt_s_pos hrtk2_pos), abs_sub_comm (Real.sqrt ((k : ℝ) / 2))] at htri
      have hA : |w - c_lin / 2| / Real.sqrt (n_s : ℝ) ≤ 4 / Real.sqrt (k : ℝ) := by
        calc |w - c_lin / 2| / Real.sqrt (n_s : ℝ)
            ≤ 2 / (Real.sqrt (k : ℝ) / 2) := div_le_div₀ (by norm_num) hw (by positivity) hrt_s_ge
          _ = 4 / Real.sqrt (k : ℝ) := by ring
      have hrtk2_ge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt ((k : ℝ) / 2) := by
        rw [hrtk2_eq]; exact div_le_div_of_nonneg_left hrt_k.le hrt2_pos'
          (by have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
              rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this)
      have hB : |c_lin| / 2 * |Real.sqrt (n_s : ℝ) - Real.sqrt ((k : ℝ) / 2)| /
          (Real.sqrt (n_s : ℝ) * Real.sqrt ((k : ℝ) / 2)) ≤ 8 * M ^ 2 / Real.sqrt (k : ℝ) := by
        have hnum : |c_lin| / 2 * |Real.sqrt (n_s : ℝ) - Real.sqrt ((k : ℝ) / 2)| ≤ 2 * M ^ 2 * Real.sqrt (k : ℝ) := by
          have h1 := mul_le_mul (div_le_div_of_nonneg_right hc_abs two_pos.le) hrt_s_cmp (abs_nonneg _) (by positivity)
          linarith only [h1]
        have hden : (k : ℝ) / 4 ≤ Real.sqrt (n_s : ℝ) * Real.sqrt ((k : ℝ) / 2) := by
          have h1 := mul_le_mul hrt_s_ge hrtk2_ge (by positivity) hrt_s_pos.le
          have hsq : Real.sqrt (k : ℝ) / 2 * (Real.sqrt (k : ℝ) / 2) = (k : ℝ) / 4 := by
            rw [div_mul_div_comm, Real.mul_self_sqrt hk_pos.le]; norm_num
          linarith only [h1, hsq]
        calc _ ≤ (2 * M ^ 2 * Real.sqrt (k : ℝ)) / ((k : ℝ) / 4) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 8 * M ^ 2 / Real.sqrt (k : ℝ) := by
              field_simp [hrt_k.ne', hk_pos.ne']
              rw [Real.sq_sqrt hk_pos.le]; ring
      have h4M : 4 / Real.sqrt (k : ℝ) ≤ 4 * M ^ 2 / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hM_ge2]) hrt_k.le
      have hadd : 4 * M ^ 2 / Real.sqrt (k : ℝ) + 8 * M ^ 2 / Real.sqrt (k : ℝ) =
          12 * M ^ 2 / Real.sqrt (k : ℝ) := by ring
      linarith only [htri, hA, hB, h4M, hadd]
    have hz₁_cmp : |z₁ - (zR - zO) / Real.sqrt 2| ≤ 14 * M ^ 2 / Real.sqrt (k : ℝ) := by
      have h1 := hz_diff_gen n₁ (2 * (j₁ : ℝ) - (n₁ : ℝ)) (b - a) hrt1_ge hrt_n1_cmp hj₁
        (by linarith only [abs_sub b a, ha_abs, hb_abs])
      have h2 : |((b - a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR - zO) / Real.sqrt 2| ≤
          2 * M / Real.sqrt (k : ℝ) := by
        have hrew : ((b - a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR - zO) / Real.sqrt 2 =
            (b / Real.sqrt (k : ℝ) - zR) / Real.sqrt 2 := by dsimp only [zO]; ring
        rw [hrew, abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
        have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this
        have hdiv1 : |b / Real.sqrt (k : ℝ) - zR| / Real.sqrt 2 ≤ 2 * M / (k : ℝ) :=
          le_trans (div_le_self (abs_nonneg _) hrt2_ge1) hb_div_cmp
        have hdiv2 : 2 * M / (k : ℝ) ≤ 2 * M / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hrt_k (by nlinarith only [Real.sq_sqrt hk_pos.le, hrt_k_100M, hM_ge2])
        linarith only [hdiv1, hdiv2]
      have htri := abs_add_le (z₁ - ((b - a) / Real.sqrt (k : ℝ)) / Real.sqrt 2)
        (((b - a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR - zO) / Real.sqrt 2)
      rw [sub_add_sub_cancel] at htri
      have hM2 : 2 * M / Real.sqrt (k : ℝ) ≤ 2 * M ^ 2 / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hM_ge2]) hrt_k.le
      have hadd : 12 * M ^ 2 / Real.sqrt (k : ℝ) + 2 * M ^ 2 / Real.sqrt (k : ℝ) =
          14 * M ^ 2 / Real.sqrt (k : ℝ) := by ring
      linarith only [htri, h1, h2, hM2, hadd]
    have hz₂_cmp : |z₂ - (zR + zO) / Real.sqrt 2| ≤ 14 * M ^ 2 / Real.sqrt (k : ℝ) := by
      have h1 := hz_diff_gen n₂ (2 * (j₂ : ℝ) - (n₂ : ℝ)) (b + a) hrt2_ge hrt_n2_cmp hj₂
        (by linarith only [abs_add_le b a, ha_abs, hb_abs])
      have h2 : |((b + a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR + zO) / Real.sqrt 2| ≤
          2 * M / Real.sqrt (k : ℝ) := by
        have hrew : ((b + a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR + zO) / Real.sqrt 2 =
            (b / Real.sqrt (k : ℝ) - zR) / Real.sqrt 2 := by dsimp only [zO]; ring
        rw [hrew, abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
        have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this
        have hdiv1 : |b / Real.sqrt (k : ℝ) - zR| / Real.sqrt 2 ≤ 2 * M / (k : ℝ) :=
          le_trans (div_le_self (abs_nonneg _) hrt2_ge1) hb_div_cmp
        have hdiv2 : 2 * M / (k : ℝ) ≤ 2 * M / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hrt_k (by nlinarith only [Real.sq_sqrt hk_pos.le, hrt_k_100M, hM_ge2])
        linarith only [hdiv1, hdiv2]
      have htri := abs_add_le (z₂ - ((b + a) / Real.sqrt (k : ℝ)) / Real.sqrt 2)
        (((b + a) / Real.sqrt (k : ℝ)) / Real.sqrt 2 - (zR + zO) / Real.sqrt 2)
      rw [sub_add_sub_cancel] at htri
      have hM2 : 2 * M / Real.sqrt (k : ℝ) ≤ 2 * M ^ 2 / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hM_ge2]) hrt_k.le
      have hadd : 12 * M ^ 2 / Real.sqrt (k : ℝ) + 2 * M ^ 2 / Real.sqrt (k : ℝ) =
          14 * M ^ 2 / Real.sqrt (k : ℝ) := by ring
      linarith only [htri, h1, h2, hM2, hadd]
    have hpdf_diff : |gaussianPDF z₁ * gaussianPDF z₂ - gaussianPDF zO * gaussianPDF zR| ≤
        28 * M ^ 2 / Real.sqrt (k : ℝ) := by
      rw [mul_comm (gaussianPDF zO), ← gaussianPDF_parallelogram zR zO]
      have hrew : gaussianPDF z₁ * gaussianPDF z₂ -
          gaussianPDF ((zR - zO) / Real.sqrt 2) * gaussianPDF ((zR + zO) / Real.sqrt 2) =
          (gaussianPDF z₁ - gaussianPDF ((zR - zO) / Real.sqrt 2)) * gaussianPDF z₂ +
          gaussianPDF ((zR - zO) / Real.sqrt 2) * (gaussianPDF z₂ - gaussianPDF ((zR + zO) / Real.sqrt 2)) := by ring
      rw [hrew]
      have htri := abs_add_le
        ((gaussianPDF z₁ - gaussianPDF ((zR - zO) / Real.sqrt 2)) * gaussianPDF z₂)
        (gaussianPDF ((zR - zO) / Real.sqrt 2) * (gaussianPDF z₂ - gaussianPDF ((zR + zO) / Real.sqrt 2)))
      rw [abs_mul, abs_mul, abs_of_pos (gaussianPDF_pos z₂), abs_of_pos (gaussianPDF_pos _)] at htri
      have hA : |gaussianPDF z₁ - gaussianPDF ((zR - zO) / Real.sqrt 2)| * gaussianPDF z₂ ≤
          14 * M ^ 2 / Real.sqrt (k : ℝ) :=
        le_trans (mul_le_of_le_one_right (abs_nonneg _) (gaussianPDF_le_one z₂))
          (le_trans (gaussianPDF_lipschitz _ _) hz₁_cmp)
      have hB : gaussianPDF ((zR - zO) / Real.sqrt 2) * |gaussianPDF z₂ - gaussianPDF ((zR + zO) / Real.sqrt 2)| ≤
          14 * M ^ 2 / Real.sqrt (k : ℝ) :=
        le_trans (mul_le_of_le_one_left (abs_nonneg _) (gaussianPDF_le_one _))
          (le_trans (gaussianPDF_lipschitz _ _) hz₂_cmp)
      have hadd : 14 * M ^ 2 / Real.sqrt (k : ℝ) + 14 * M ^ 2 / Real.sqrt (k : ℝ) =
          28 * M ^ 2 / Real.sqrt (k : ℝ) := by ring
      linarith only [htri, hA, hB, hadd]
    have hpref_diff : |2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) -
        4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))| ≤ 64 * M / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hsq_diff : |((k : ℝ) * ((k - 1 : ℕ) : ℝ)) - 4 * ((n₁ : ℝ) * (n₂ : ℝ))| ≤
          4 * M ^ 2 * (k : ℝ) := by
        have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hk1R, hn₁_cast, hn₂_cast]
        have hrew : (k : ℝ) * ((k : ℝ) - 1) - 4 * ((((k : ℝ) + a) / 2 - 1) * (((k : ℝ) - a) / 2 - 1)) =
            a ^ 2 + 3 * (k : ℝ) - 4 := by ring
        rw [hrew]
        have ha2 : a ^ 2 ≤ M ^ 2 * (k : ℝ) := by
          have := pow_le_pow_left₀ (abs_nonneg a) ha_abs 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hk_pos.le] at this
        have hk4 : (4 : ℝ) ≤ 3 * (k : ℝ) := by
          have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
          linarith only [this]
        rw [abs_of_nonneg (by nlinarith only [sq_nonneg a, hk4])]
        have h3k : 3 * (k : ℝ) ≤ 3 * M ^ 2 * (k : ℝ) := by
          have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith only [hM_ge2]
          nlinarith only [hM2, hk_pos]
        linarith only [ha2, h3k]
      have hrt_prod_diff : |Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) -
          2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))| ≤ 8 * M ^ 2 := by
        have hpos_sum : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) +
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) := by positivity
        have hge_sum : (k : ℝ) / 2 ≤ Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) +
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) := by
          have h1 : (k : ℝ) / 2 ≤ Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hrt_k1_ge hrt_k.le
            rwa [mul_div_assoc', Real.mul_self_sqrt hk_pos.le] at this
          linarith only [h1, mul_pos hrt1_pos hrt2_pos]
        have hconj : (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) -
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) *
            (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) +
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) =
            (k : ℝ) * ((k - 1 : ℕ) : ℝ) - 4 * ((n₁ : ℝ) * (n₂ : ℝ)) := by
          rw [mul_comm, ← sq_sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le,
            Real.sq_sqrt hn₁_pos.le, Real.sq_sqrt hn₂_pos.le]; ring
        have heq : Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) -
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) =
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ) - 4 * ((n₁ : ℝ) * (n₂ : ℝ))) /
            (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) +
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) := by
          rw [eq_div_iff hpos_sum.ne']; exact hconj
        rw [heq, abs_div, abs_of_pos hpos_sum]
        calc _ ≤ (4 * M ^ 2 * (k : ℝ)) / ((k : ℝ) / 2) :=
              div_le_div₀ (by positivity) hsq_diff (by positivity) hge_sum
          _ = 8 * M ^ 2 := by field_simp [hk_pos.ne']; ring
      have hrew : 2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) -
          4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) =
          2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) -
            2 * (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) /
          ((Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) * (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        field_simp [hrt1_pos.ne', hrt2_pos.ne', hrt_k.ne', hrt_k1.ne']; ring
      rw [hrew, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_pos (mul_pos (mul_pos hrt1_pos hrt2_pos) (mul_pos hrt_k hrt_k1))]
      have hden1 : (k : ℝ) / 4 ≤ Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ) := by
        have hm := mul_le_mul hrt1_ge hrt2_ge (by positivity) hrt1_pos.le
        have hsq : Real.sqrt (k : ℝ) / 2 * (Real.sqrt (k : ℝ) / 2) = (k : ℝ) / 4 := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hk_pos.le]; norm_num
        linarith only [hm, hsq]
      have hden2 : (k : ℝ) / 2 ≤ Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hrt_k1_ge hrt_k.le
        rwa [mul_div_assoc', Real.mul_self_sqrt hk_pos.le] at hm
      have hden : (k : ℝ) ^ 2 / 8 ≤
          (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) * (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
        have hm := mul_le_mul hden1 hden2 (by positivity) (by positivity)
        linarith only [hm, show (k : ℝ) / 4 * ((k : ℝ) / 2) = (k : ℝ) ^ 2 / 8 by ring]
      calc _ ≤ (2 * (8 * M ^ 2)) / ((k : ℝ) ^ 2 / 8) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrt_prod_diff two_pos.le) (by positivity) hden
        _ = 128 * M ^ 2 / ((k : ℝ) ^ 2) := by ring
        _ ≤ 64 * M / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 2 * M ≤ Real.sqrt (k : ℝ) := by linarith only [hrt_k_100M, hM_pos]
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 64 * M * (k : ℝ) * Real.sqrt (k : ℝ) by positivity)
            have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
            have hL : 64 * M * (k : ℝ) * Real.sqrt (k : ℝ) * (2 * M) = 128 * M ^ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
            have hR : 64 * M * (k : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = 64 * M * (k : ℝ) ^ 2 := by
              calc _ = 64 * M * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
                _ = 64 * M * (k : ℝ) * (k : ℝ) := by rw [hsq]
                _ = 64 * M * (k : ℝ) ^ 2 := by ring
            linarith only [h2, hL, hR]
    have hg_eq : (1 / 2 : ℝ) * g₁ * g₂ =
        (2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) * (gaussianPDF z₁ * gaussianPDF z₂) := by
      dsimp only [g₁, g₂]; ring
    have htgt_eq : ((2 / Real.sqrt (k : ℝ)) * gaussianPDF zO) *
        ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF zR) =
        (4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) * (gaussianPDF zO * gaussianPDF zR) := by ring
    have hmid_diff : |(1 / 2 : ℝ) * g₁ * g₂ -
        ((2 / Real.sqrt (k : ℝ)) * gaussianPDF zO) *
        ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF zR)| ≤
        300 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [hg_eq, htgt_eq]
      have hrew : (2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) * (gaussianPDF z₁ * gaussianPDF z₂) -
          (4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) * (gaussianPDF zO * gaussianPDF zR) =
          (2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) *
            (gaussianPDF z₁ * gaussianPDF z₂ - gaussianPDF zO * gaussianPDF zR) +
          (2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) -
            4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) *
            (gaussianPDF zO * gaussianPDF zR) := by ring
      rw [hrew]
      have htri := abs_add_le
        ((2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) *
          (gaussianPDF z₁ * gaussianPDF z₂ - gaussianPDF zO * gaussianPDF zR))
        ((2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) -
          4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) *
          (gaussianPDF zO * gaussianPDF zR))
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))),
        abs_of_pos (mul_pos (gaussianPDF_pos zO) (gaussianPDF_pos zR))] at htri
      have hpref_le : 2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) ≤ 8 / (k : ℝ) := by
        have hden1 : (k : ℝ) / 4 ≤ Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ) := by
          have hm := mul_le_mul hrt1_ge hrt2_ge (by positivity) hrt1_pos.le
          have hsq : Real.sqrt (k : ℝ) / 2 * (Real.sqrt (k : ℝ) / 2) = (k : ℝ) / 4 := by
            rw [div_mul_div_comm, Real.mul_self_sqrt hk_pos.le]; norm_num
          linarith only [hm, hsq]
        calc 2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))
            ≤ 2 / ((k : ℝ) / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
          _ = 8 / (k : ℝ) := by ring
      have hA : (2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) *
          |gaussianPDF z₁ * gaussianPDF z₂ - gaussianPDF zO * gaussianPDF zR| ≤
          224 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        calc _ ≤ (8 / (k : ℝ)) * (28 * M ^ 2 / Real.sqrt (k : ℝ)) :=
              mul_le_mul hpref_le hpdf_diff (abs_nonneg _) (by positivity)
          _ = 224 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      have hB : |2 / (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) -
          4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))| * (gaussianPDF zO * gaussianPDF zR) ≤
          64 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hprod1 : gaussianPDF zO * gaussianPDF zR ≤ 1 := by
          have h1 := gaussianPDF_le_one zO; have h2 := gaussianPDF_le_one zR
          have hp := gaussianPDF_pos zO; nlinarith only [h1, h2, hp]
        have h1 := le_trans (mul_le_of_le_one_right (abs_nonneg _) hprod1) hpref_diff
        have h2 : 64 * M / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 64 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_right (by nlinarith only [hM_ge2]) (by positivity)
        linarith only [h1, h2]
      have hsum_le : 224 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) +
          64 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 300 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hM_pos]) (by positivity)
      linarith only [htri, hA, hB, hsum_le]
    have htri_tot := abs_add_le ((1 / 2 : ℝ) * p₁ * p₂ - (1 / 2 : ℝ) * g₁ * g₂)
      ((1 / 2 : ℝ) * g₁ * g₂ - ((2 / Real.sqrt (k : ℝ)) * gaussianPDF zO) *
        ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF zR))
    rw [sub_add_sub_cancel] at htri_tot
    have hT1 : 10 * δ_loc / (k : ℝ) ≤ (ε / 2) / (64 * M ^ 2 * (k : ℝ)) := by
      have h1 : δ_loc ≤ ε / (2000 * M ^ 2) := min_le_left _ _
      have h2 : 10 * δ_loc ≤ (ε / 2) / (64 * M ^ 2) := by
        have h3 : 10 * (ε / (2000 * M ^ 2)) ≤ (ε / 2) / (64 * M ^ 2) := by
          rw [show 10 * (ε / (2000 * M ^ 2)) = ε / (200 * M ^ 2) by ring,
            show (ε / 2) / (64 * M ^ 2) = ε / (128 * M ^ 2) by ring]
          exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith only [hM_pos])
        linarith only [h1, h3]
      calc 10 * δ_loc / (k : ℝ) ≤ ((ε / 2) / (64 * M ^ 2)) / (k : ℝ) := div_le_div_of_nonneg_right h2 hk_pos.le
        _ = (ε / 2) / (64 * M ^ 2 * (k : ℝ)) := by ring
    have hT2 : 300 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (ε / 2) / (64 * M ^ 2 * (k : ℝ)) := by
      have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
      have h1 : 50000 * M ^ 4 ≤ Real.sqrt (k : ℝ) * min ε 1 := (div_le_iff₀ hmin_pos).mp hrt_k_big
      have h2 : 50000 * M ^ 4 ≤ Real.sqrt (k : ℝ) * ε :=
        le_trans h1 (mul_le_mul_of_nonneg_left (min_le_left ε 1) hrt_k.le)
      have h3 : 300 * M ^ 2 / Real.sqrt (k : ℝ) ≤ (ε / 2) / (64 * M ^ 2) := by
        rw [div_le_div_iff₀ hrt_k (by positivity)]
        have hM4_nn : 0 ≤ M ^ 4 := by positivity
        nlinarith only [h2, hM4_nn]
      calc 300 * M ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ))
          = (300 * M ^ 2 / Real.sqrt (k : ℝ)) / (k : ℝ) := by ring
        _ ≤ ((ε / 2) / (64 * M ^ 2)) / (k : ℝ) := div_le_div_of_nonneg_right h3 hk_pos.le
        _ = (ε / 2) / (64 * M ^ 2 * (k : ℝ)) := by ring
    have hadd : (ε / 2) / (64 * M ^ 2 * (k : ℝ)) + (ε / 2) / (64 * M ^ 2 * (k : ℝ)) =
        ε / (64 * M ^ 2 * (k : ℝ)) := by ring
    linarith only [htri_tot, hprod_loc, hmid_diff, hT1, hT2, hadd]
  have hpow_split : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1; dsimp only [n₁, n₂]; omega
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hww := (wald_wolfowitz_joint_prob hk2 ho1 hok1 hm1).1
    have hrew : ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m) =
        (1 / 2 : ℝ) * binomPMF n₁ (m - 1) * binomPMF n₂ (m - 1) := by
      rw [hww, hpow_split]; unfold binomPMF; dsimp only [n₁, n₂]
      have h1ne : (2 : ℝ) ^ (o - 1) ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ (k - o - 1) ≠ 0 := by positivity
      field_simp [h1ne, h2ne]; ring
    rw [hrew]
    refine hpair (m - 1) (m - 1) ?_ ?_
    · rw [Nat.cast_sub hm1, Nat.cast_one, hn₁_cast]
      dsimp only [a, b]; push_cast
      rw [show 2 * ((m : ℝ) - 1) - (((k : ℝ) + (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
        (2 * (2 * (m : ℝ)) - ((k : ℝ) + 1) - (2 * (o : ℝ) - (k : ℝ))) / 2 = -(1 / 2 : ℝ) by ring]
      norm_num
    · rw [Nat.cast_sub hm1, Nat.cast_one, hn₂_cast]
      dsimp only [a, b]; push_cast
      rw [show 2 * ((m : ℝ) - 1) - (((k : ℝ) - (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
        (2 * (2 * (m : ℝ)) - ((k : ℝ) + 1) + (2 * (o : ℝ) - (k : ℝ))) / 2 = -(1 / 2 : ℝ) by ring]
      norm_num
  · have hm1 : 1 ≤ m := by omega
    have hww := (wald_wolfowitz_joint_prob hk2 ho1 hok1 hm1).2
    have hrew : ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m + 1) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * binomPMF n₁ m * binomPMF n₂ (m - 1)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * binomPMF n₁ (m - 1) * binomPMF n₂ m) := by
      rw [hww, hpow_split]; unfold binomPMF; dsimp only [n₁, n₂]
      have h1ne : (2 : ℝ) ^ (o - 1) ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ (k - o - 1) ≠ 0 := by positivity
      field_simp [h1ne, h2ne]; ring
    have hpA := hpair m (m - 1)
      (by rw [hn₁_cast]; dsimp only [a, b]; push_cast
          rw [show 2 * (m : ℝ) - (((k : ℝ) + (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
            (2 * (2 * (m : ℝ) + 1) - ((k : ℝ) + 1) - (2 * (o : ℝ) - (k : ℝ))) / 2 = 1 / 2 by ring]; norm_num)
      (by rw [Nat.cast_sub hm1, Nat.cast_one, hn₂_cast]; dsimp only [a, b]; push_cast
          rw [show 2 * ((m : ℝ) - 1) - (((k : ℝ) - (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
            (2 * (2 * (m : ℝ) + 1) - ((k : ℝ) + 1) + (2 * (o : ℝ) - (k : ℝ))) / 2 = -(3 / 2 : ℝ) by ring]; norm_num)
    have hpB := hpair (m - 1) m
      (by rw [Nat.cast_sub hm1, Nat.cast_one, hn₁_cast]; dsimp only [a, b]; push_cast
          rw [show 2 * ((m : ℝ) - 1) - (((k : ℝ) + (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
            (2 * (2 * (m : ℝ) + 1) - ((k : ℝ) + 1) - (2 * (o : ℝ) - (k : ℝ))) / 2 = -(3 / 2 : ℝ) by ring]; norm_num)
      (by rw [hn₂_cast]; dsimp only [a, b]; push_cast
          rw [show 2 * (m : ℝ) - (((k : ℝ) - (2 * (o : ℝ) - (k : ℝ))) / 2 - 1) -
            (2 * (2 * (m : ℝ) + 1) - ((k : ℝ) + 1) + (2 * (o : ℝ) - (k : ℝ))) / 2 = 1 / 2 by ring]; norm_num)
    rw [hrew]
    set T := ((2 / Real.sqrt (k : ℝ)) * gaussianPDF zO) * ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF zR)
    have havg : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * binomPMF n₁ m * binomPMF n₂ (m - 1)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * binomPMF n₁ (m - 1) * binomPMF n₂ m) - T =
        (1 / 2) * ((1 / 2) * binomPMF n₁ m * binomPMF n₂ (m - 1) - T) +
        (1 / 2) * ((1 / 2) * binomPMF n₁ (m - 1) * binomPMF n₂ m - T) := by ring
    rw [havg]
    have htri := abs_add_le ((1 / 2 : ℝ) * ((1 / 2) * binomPMF n₁ m * binomPMF n₂ (m - 1) - T))
      ((1 / 2 : ℝ) * ((1 / 2) * binomPMF n₁ (m - 1) * binomPMF n₂ m - T))
    rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
    linarith only [htri, hpA, hpB]

/-- **Theorem 3.8 (`tendsto_ssrwProb_oddCount_and_runCount_cdf`, `tendsto_ssrwProb_oddCount_and_switchCount_cdf`) —
Exact 2D Product-Rectangle CDF Factorization (Asymptotic Gaussian Independence in Distribution)**:
For EVERY `(x, y) ∈ ℝ²`,
`ℙ((2 O_k - k) / √k ≤ x ∧ (2 Runs_k - (k + 1)) / √(k - 1) ≤ y) → gaussianCDF x * gaussianCDF y`,
proved directly from the exact Wald–Wolfowitz joint PMF, our uniform 1D binomial local CLT,
and the Gaussian Parallelogram Factorization `φ((u - v) / √2) φ((u + v) / √2) = φ(u) φ(v)`! -/
theorem tendsto_ssrwProb_oddCount_and_runCount_cdf (x y : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ssrwProb k (fun w =>
          (2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) ≤ x ∧
          (2 * (wordRunCount w : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ y))
      Filter.atTop (nhds (gaussianCDF x * gaussianCDF y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T_bot, hT_bot⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_gaussianCDF_atBot) (ε / 20) (by positivity))
  set M_tail : ℝ := Real.sqrt (2 * Real.log (40 / ε) + 4) + 1
  set M : ℝ := max (max (|x| + 2) (|y| + 2)) (max (-T_bot + 1) (max M_tail 2))
  have hM_ge2 : 2 ≤ M := le_trans (le_max_right M_tail 2) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_pos : 0 < M := by linarith only [hM_ge2]
  have hx_lt_M : |x| + 2 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy_lt_M : |y| + 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnegM_lt_x : -M ≤ x := by linarith only [hx_lt_M, neg_abs_le x]
  have hnegM_lt_y : -M ≤ y := by linarith only [hy_lt_M, neg_abs_le y]
  have hx_le_M : x ≤ M := by linarith only [hx_lt_M, le_abs_self x]
  have hy_le_M : y ≤ M := by linarith only [hy_lt_M, le_abs_self y]
  have hΦ_tail : gaussianCDF (-M) < ε / 20 := by
    have hM_T : -T_bot + 1 ≤ M := le_trans (le_max_left (-T_bot + 1) (max M_tail 2))
      (le_max_right (max (|x| + 2) (|y| + 2)) _)
    have h1 := hT_bot (-M) (by linarith only [hM_T])
    rw [Real.dist_eq, sub_zero, abs_of_pos (gaussianCDF_pos_and_lt_one (-M)).1] at h1
    exact h1
  have hhoeff_tail : 2 * Real.exp (-(M ^ 2 / 2)) < ε / 20 := by
    have hM_ge_mt : M_tail ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hsq : 2 * Real.log (40 / ε) + 4 < M ^ 2 := by
      have h1 : Real.sqrt (2 * Real.log (40 / ε) + 4) < M := by dsimp only [M_tail] at hM_ge_mt; linarith only [hM_ge_mt]
      rcases le_or_gt (0 : ℝ) (2 * Real.log (40 / ε) + 4) with hnn | hneg
      · have hs := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt hnn] at hs
      · nlinarith only [hneg, hM_pos]
    have hexp_lt : Real.exp (-(M ^ 2 / 2)) < Real.exp (-Real.log (40 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith only [hsq])
    have hrhs : Real.exp (-Real.log (40 / ε)) = (40 / ε)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 40 / ε)]
    rw [hrhs] at hexp_lt
    have hrew : 2 * (40 / ε)⁻¹ = ε / 20 := by field_simp [hε.ne']; ring
    linarith only [hexp_lt, hrew]
  set δ_loc : ℝ := min (ε / (2000 * M ^ 2)) (1 / 10)
  have hδ_loc_pos : 0 < δ_loc := lt_min (by positivity) (by norm_num)
  obtain ⟨N_loc, hN_loc⟩ := binomPMF_local_clt (M := 4 * M + 4) (by linarith only [hM_ge2]) hδ_loc_pos
  set K₀ : ℕ := max (8 * N_loc + 100)
    (max (⌈(50000 * M ^ 4 / min ε 1) ^ 2⌉₊ + 100) (⌈(100 * M) ^ 2⌉₊ + 100))
  refine ⟨K₀, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hrt_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hrt_k_big : 50000 * M ^ 4 / min ε 1 ≤ Real.sqrt (k : ℝ) := by
    have h1 : ⌈(50000 * M ^ 4 / min ε 1) ^ 2⌉₊ ≤ k := by omega
    have h2 : (50000 * M ^ 4 / min ε 1) ^ 2 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by have : 0 < min ε 1 := lt_min hε one_pos; positivity)] at h3
  have hrt_k_100M : 100 * M ≤ Real.sqrt (k : ℝ) := by
    have h1 : ⌈(100 * M) ^ 2⌉₊ ≤ k := by omega
    have h2 : (100 * M) ^ 2 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  have hrt_k1_ge : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    have hsq : (Real.sqrt (k : ℝ) / 2) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [div_pow, Real.sq_sqrt hk_pos.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      linarith only [hk4]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hrt_k1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
  let Z_O (w : Fin k → Bool) : ℝ := (2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)
  let Z_R (w : Fin k → Bool) : ℝ := (2 * (wordRunCount w : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)
  let P_full (w : Fin k → Bool) : Prop := Z_O w ≤ x ∧ Z_R w ≤ y
  let P_box (w : Fin k → Bool) : Prop := (-M ≤ Z_O w ∧ Z_O w ≤ x) ∧ (-M ≤ Z_R w ∧ Z_R w ≤ y)
  have htail_O : ssrwProb k (fun w => Z_O w < -M) ≤ ε / 20 := by
    have h1 : ssrwProb k (fun w => Z_O w < -M) ≤ ssrwProb k (fun w => M * Real.sqrt (k : ℝ) ≤ |(ssrwPos k w : ℝ)|) := by
      refine ssrwProb_mono k fun w hw => ?_
      dsimp only [Z_O] at hw; rw [div_lt_iff₀ hrt_k] at hw
      have hpos_eq : (ssrwPos k w : ℝ) = 2 * (wordOddCount w : ℝ) - (k : ℝ) := by
        have h : (ssrwPos k w : ℤ) = 2 * (wordOddCount w : ℤ) - (k : ℤ) := ssrwPos_eq_two_mul_card_sub w
        exact_mod_cast h
      rw [hpos_eq]; have hle := neg_le_abs (2 * (wordOddCount w : ℝ) - (k : ℝ)); linarith only [hw, hle]
    have h2 := ssrw_hoeffding (N := k) (by omega) (lam := M * Real.sqrt (k : ℝ)) (by positivity)
    rw [mul_pow, Real.sq_sqrt hk_pos.le,
      show M ^ 2 * (k : ℝ) / (2 * (k : ℝ)) = M ^ 2 / 2 by field_simp [hk_pos.ne']] at h2
    linarith only [h1, h2, hhoeff_tail]
  have htail_R : ssrwProb k (fun w => Z_R w < -M) ≤ ε / 20 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    simp only [Nat.add_sub_cancel] at hrt_k1 ⊢
    have hcongr : ssrwProb (m + 1) (fun w => Z_R w < -M) ≤
        ssrwProb (m + 1) (fun w => M * Real.sqrt (m : ℝ) ≤ |((2 * (wordSwitchCount w : ℤ) - (m : ℤ) : ℤ) : ℝ)|) := by
      refine ssrwProb_mono (m + 1) fun w hw => ?_
      dsimp only [Z_R] at hw; simp only [Nat.add_sub_cancel] at hw; rw [div_lt_iff₀ hrt_k1] at hw
      have hrun : wordRunCount w = wordSwitchCount w + 1 := by
        unfold wordRunCount; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
      rw [hrun] at hw; push_cast at hw ⊢
      have hle := neg_le_abs (2 * (wordSwitchCount w : ℝ) - (m : ℝ)); linarith only [hw, hle]
    rw [ssrwProb_wordSwitchCount_eq_ssrwPos m (fun z => M * Real.sqrt (m : ℝ) ≤ |(z : ℝ)|)] at hcongr
    have h2 := ssrw_hoeffding (N := m) hm1 (lam := M * Real.sqrt (m : ℝ)) (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    rw [mul_pow, Real.sq_sqrt hm_pos.le,
      show M ^ 2 * (m : ℝ) / (2 * (m : ℝ)) = M ^ 2 / 2 by field_simp [hm_pos.ne']] at h2
    linarith only [hcongr, h2, hhoeff_tail]
  have hbox_tail : |ssrwProb k P_full - ssrwProb k P_box| ≤ ε / 10 := by
    have hle1 : ssrwProb k P_box ≤ ssrwProb k P_full := ssrwProb_mono k fun w hw => ⟨hw.1.2, hw.2.2⟩
    have hle2 : ssrwProb k P_full ≤ ssrwProb k P_box + ssrwProb k (fun w => Z_O w < -M) +
        ssrwProb k (fun w => Z_R w < -M) := by
      have hsub : ssrwProb k P_full ≤
          ssrwProb k (fun w => P_box w ∨ (Z_O w < -M ∨ Z_R w < -M)) := by
        refine ssrwProb_mono k fun w hw => ?_
        by_cases h1 : -M ≤ Z_O w
        · by_cases h2 : -M ≤ Z_R w
          · exact Or.inl ⟨⟨h1, hw.1⟩, ⟨h2, hw.2⟩⟩
          · exact Or.inr (Or.inr (lt_of_not_ge h2))
        · exact Or.inr (Or.inl (lt_of_not_ge h1))
      have hu1 := ssrwProb_union_le k P_box (fun w => Z_O w < -M ∨ Z_R w < -M)
      have hu2 := ssrwProb_union_le k (fun w => Z_O w < -M) (fun w => Z_R w < -M)
      linarith only [hsub, hu1, hu2]
    rw [abs_of_nonneg (by linarith only [hle1])]
    linarith only [hle2, htail_O, htail_R]
  have hcdf_tail : |gaussianCDF x * gaussianCDF y -
      (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M))| ≤ ε / 10 := by
    have hrew : gaussianCDF x * gaussianCDF y -
        (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M)) =
        gaussianCDF (-M) * gaussianCDF y + gaussianCDF x * gaussianCDF (-M) - gaussianCDF (-M) ^ 2 := by ring
    rw [hrew]
    have hx0 : 0 < gaussianCDF x := (gaussianCDF_pos_and_lt_one x).1
    have hx1 : gaussianCDF x ≤ 1 := (gaussianCDF_pos_and_lt_one x).2.le
    have hy1 : gaussianCDF y ≤ 1 := (gaussianCDF_pos_and_lt_one y).2.le
    have hm0 : 0 < gaussianCDF (-M) := (gaussianCDF_pos_and_lt_one (-M)).1
    have hmy : gaussianCDF (-M) ≤ gaussianCDF y := gaussianCDF_mono hnegM_lt_y
    have hnn : 0 ≤ gaussianCDF (-M) * gaussianCDF y + gaussianCDF x * gaussianCDF (-M) - gaussianCDF (-M) ^ 2 := by
      nlinarith only [hx0, hm0, hmy]
    rw [abs_of_nonneg hnn]
    nlinarith only [hx1, hy1, hm0, hΦ_tail]
  let I_O : Finset ℕ := (Finset.range (k + 1)).filter
    (fun o : ℕ => -M ≤ (2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) ∧
                  (2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) ≤ x)
  let I_R : Finset ℕ := (Finset.range (k + 1)).filter
    (fun r : ℕ => -M ≤ (2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ∧
                  (2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ y)
  have hbox_sum : ssrwProb k P_box =
      ∑ o ∈ I_O, ∑ r ∈ I_R, ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r) := by
    classical
    simp_rw [ssrwProb_eq_card_div_pr, ← Finset.sum_div]
    congr 1; norm_cast
    have hrun_le : ∀ w : Fin k → Bool, wordRunCount w ≤ k := by
      intro w; unfold wordRunCount
      simp only [show k ≠ 0 by omega, ↓reduceIte]
      have hsw : wordSwitchCount w ≤ k - 1 := by
        unfold wordSwitchCount
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) _
      omega
    have hcard_bi : ((Finset.univ : Finset (Fin k → Bool)).filter P_box).card =
        ((I_O ×ˢ I_R).biUnion (fun p => (Finset.univ : Finset (Fin k → Bool)).filter
          (fun w => wordOddCount w = p.1 ∧ wordRunCount w = p.2))).card := by
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
        I_O, I_R, Finset.mem_range]
      constructor
      · intro hw
        exact ⟨(wordOddCount w, wordRunCount w),
          ⟨⟨Nat.lt_succ_of_le (wordOddCount_le w), hw.1⟩, ⟨Nat.lt_succ_of_le (hrun_le w), hw.2⟩⟩, rfl, rfl⟩
      · rintro ⟨⟨o, r⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩⟩, rfl, rfl⟩; exact ⟨h1, h2⟩
    rw [hcard_bi, Finset.card_biUnion]
    · rw [Finset.sum_product]
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_left.mpr fun w hw1 hw2 =>
        hne (Prod.ext ((Finset.mem_filter.mp hw1).2.1.symm.trans (Finset.mem_filter.mp hw2).2.1)
          ((Finset.mem_filter.mp hw1).2.2.symm.trans (Finset.mem_filter.mp hw2).2.2))
  have hpt : ∀ o ∈ I_O, ∀ r ∈ I_R,
      |ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r) -
        ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
        ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))| ≤
      ε / (64 * M ^ 2 * (k : ℝ)) := fun o ho r hr =>
    wald_wolfowitz_2D_local_clt_pt hM_ge2 hε hN_loc (by omega) hrt_k_big hrt_k_100M
      (abs_le.mpr ⟨(Finset.mem_filter.mp ho).2.1, le_trans (Finset.mem_filter.mp ho).2.2 hx_le_M⟩)
      (abs_le.mpr ⟨(Finset.mem_filter.mp hr).2.1, le_trans (Finset.mem_filter.mp hr).2.2 hy_le_M⟩)
  have h1le_Mrt : 1 ≤ M * Real.sqrt (k : ℝ) := by nlinarith only [hrt_k_100M, hM_ge2]
  have hIO_card : (I_O.card : ℝ) ≤ 2 * M * Real.sqrt (k : ℝ) := by
    by_cases hne : I_O.Nonempty
    · set o₀ := I_O.min' hne
      set o₁ := I_O.max' hne
      have hle := Finset.card_le_card (show I_O ⊆ Finset.Icc o₀ o₁ from fun o ho =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ho, Finset.le_max' _ _ ho⟩)
      rw [Nat.card_Icc] at hle
      have hle_ord : o₀ ≤ o₁ := Finset.min'_le _ _ (Finset.max'_mem I_O hne)
      have hlo : -M * Real.sqrt (k : ℝ) ≤ 2 * (o₀ : ℝ) - (k : ℝ) :=
        (le_div_iff₀ hrt_k).mp (Finset.mem_filter.mp (Finset.min'_mem I_O hne)).2.1
      have hhi : 2 * (o₁ : ℝ) - (k : ℝ) ≤ M * Real.sqrt (k : ℝ) :=
        le_trans ((div_le_iff₀ hrt_k).mp (Finset.mem_filter.mp (Finset.max'_mem I_O hne)).2.2)
          (mul_le_mul_of_nonneg_right hx_le_M hrt_k.le)
      have hcardR : (I_O.card : ℝ) ≤ ((o₁ + 1 - o₀ : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega : o₀ ≤ o₁ + 1), Nat.cast_add, Nat.cast_one] at hcardR
      linarith only [hcardR, hlo, hhi, h1le_Mrt]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hIR_card : (I_R.card : ℝ) ≤ 2 * M * Real.sqrt (k : ℝ) := by
    by_cases hne : I_R.Nonempty
    · set r₀ := I_R.min' hne
      set r₁ := I_R.max' hne
      have hle := Finset.card_le_card (show I_R ⊆ Finset.Icc r₀ r₁ from fun r hr =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩)
      rw [Nat.card_Icc] at hle
      have hle_ord : r₀ ≤ r₁ := Finset.min'_le _ _ (Finset.max'_mem I_R hne)
      have hlo : -M * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * (r₀ : ℝ) - ((k : ℝ) + 1) :=
        (le_div_iff₀ hrt_k1).mp (Finset.mem_filter.mp (Finset.min'_mem I_R hne)).2.1
      have hhi : 2 * (r₁ : ℝ) - ((k : ℝ) + 1) ≤ M * Real.sqrt ((k - 1 : ℕ) : ℝ) :=
        le_trans ((div_le_iff₀ hrt_k1).mp (Finset.mem_filter.mp (Finset.max'_mem I_R hne)).2.2)
          (mul_le_mul_of_nonneg_right hy_le_M hrt_k1.le)
      have hcardR : (I_R.card : ℝ) ≤ ((r₁ + 1 - r₀ : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega : r₀ ≤ r₁ + 1), Nat.cast_add, Nat.cast_one] at hcardR
      have hMrt_le : M * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ M * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_left hrt_k1_le hM_pos.le
      linarith only [hcardR, hlo, hhi, hMrt_le, h1le_Mrt]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
  set S_O : ℝ := (2 / Real.sqrt (k : ℝ)) * ∑ o ∈ I_O, gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))
  set S_R : ℝ := (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * ∑ r ∈ I_R, gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ))
  have hbox_vs_prod : |ssrwProb k P_box - S_O * S_R| ≤ ε / 16 := by
    have hprod_eq : S_O * S_R =
        ∑ o ∈ I_O, ∑ r ∈ I_R,
          ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
          ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
      dsimp only [S_O, S_R]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum]
    rw [hbox_sum, hprod_eq, ← Finset.sum_sub_distrib]
    calc |∑ o ∈ I_O, ((∑ r ∈ I_R, ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r)) -
            ∑ r ∈ I_R, ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
              ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ))))|
        ≤ ∑ o ∈ I_O, |(∑ r ∈ I_R, ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r)) -
            ∑ r ∈ I_R, ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
              ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _o ∈ I_O, ((I_R.card : ℝ) * (ε / (64 * M ^ 2 * (k : ℝ)))) := by
          refine Finset.sum_le_sum fun o ho => ?_
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ r ∈ I_R, |ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = r) -
                    ((2 / Real.sqrt (k : ℝ)) * gaussianPDF ((2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ))) *
                    ((2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * gaussianPDF ((2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ I_R, (ε / (64 * M ^ 2 * (k : ℝ))) := Finset.sum_le_sum fun r hr => hpt o ho r hr
            _ = (I_R.card : ℝ) * (ε / (64 * M ^ 2 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (I_O.card : ℝ) * (I_R.card : ℝ) * (ε / (64 * M ^ 2 * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * M * Real.sqrt (k : ℝ)) * (2 * M * Real.sqrt (k : ℝ)) * (ε / (64 * M ^ 2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hIO_card hIR_card (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = ε / 16 := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          have hrew : (2 * M * Real.sqrt (k : ℝ)) * (2 * M * Real.sqrt (k : ℝ)) = 4 * M ^ 2 * (k : ℝ) := by
            calc _ = 4 * M ^ 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
              _ = 4 * M ^ 2 * (k : ℝ) := by rw [hsq]
          rw [hrew]; field_simp [hM_pos.ne', hk_pos.ne']; ring
  have hdiv_sqrt : ∀ s : ℝ, 0 < s → s / Real.sqrt s = Real.sqrt s := fun s hs => by
    rw [div_eq_iff (Real.sqrt_pos.mpr hs).ne', Real.mul_self_sqrt hs.le]
  have hM_le_M4 : M ≤ M ^ 4 := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM_ge2]
    have hM3 : M ≤ M ^ 3 := by nlinarith only [hM2, hM_pos]
    nlinarith only [hM3, hM_ge2]
  have hSO_err : |S_O - (gaussianCDF x - gaussianCDF (-M))| ≤ min ε 1 / 20 := by
    have hgrid := gaussianPDF_grid_riemann_sum_err (a := -M) (b := x)
      (c := -(k : ℝ) / Real.sqrt (k : ℝ)) (h := 2 / Real.sqrt (k : ℝ)) (K := k + 1)
      hnegM_lt_x (by positivity)
      (by rw [neg_div, hdiv_sqrt (k : ℝ) hk_pos]; linarith only [hrt_k_100M, hM_pos])
      (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          have hval : -(k : ℝ) / Real.sqrt (k : ℝ) + (k : ℝ) * (2 / Real.sqrt (k : ℝ)) = Real.sqrt (k : ℝ) := by
            rw [show -(k : ℝ) / Real.sqrt (k : ℝ) + (k : ℝ) * (2 / Real.sqrt (k : ℝ)) = (k : ℝ) / Real.sqrt (k : ℝ) by ring,
              hdiv_sqrt (k : ℝ) hk_pos]
          rw [hval]; linarith only [hrt_k_100M, hx_le_M, hM_pos])
    have hEq : (2 / Real.sqrt (k : ℝ)) * ∑ o ∈ (Finset.range (k + 1)).filter
        (fun i : ℕ => -M ≤ -(k : ℝ) / Real.sqrt (k : ℝ) + (i : ℝ) * (2 / Real.sqrt (k : ℝ)) ∧
                      -(k : ℝ) / Real.sqrt (k : ℝ) + (i : ℝ) * (2 / Real.sqrt (k : ℝ)) ≤ x),
        gaussianPDF (-(k : ℝ) / Real.sqrt (k : ℝ) + (o : ℝ) * (2 / Real.sqrt (k : ℝ))) = S_O := by
      dsimp only [S_O, I_O]; congr 1
      have hterm : ∀ o : ℕ, -(k : ℝ) / Real.sqrt (k : ℝ) + (o : ℝ) * (2 / Real.sqrt (k : ℝ)) =
          (2 * (o : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) := fun o => by ring
      simp_rw [hterm]
    dsimp only at hgrid
    rw [hEq] at hgrid
    have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 50000 * M ^ 4 ≤ Real.sqrt (k : ℝ) * min ε 1 := (div_le_iff₀ hmin_pos).mp hrt_k_big
    have h2 : (x - -M + 2 / Real.sqrt (k : ℝ) + 2) * (2 / Real.sqrt (k : ℝ)) ≤ min ε 1 / 20 := by
      have hrt1 : 2 / Real.sqrt (k : ℝ) ≤ 1 := by
        rw [div_le_one hrt_k]; linarith only [hrt_k_100M, hM_ge2]
      have hcoef : x - -M + 2 / Real.sqrt (k : ℝ) + 2 ≤ 4 * M := by linarith only [hx_le_M, hrt1, hM_ge2]
      have hmul : (x - -M + 2 / Real.sqrt (k : ℝ) + 2) * (2 / Real.sqrt (k : ℝ)) ≤ 8 * M / Real.sqrt (k : ℝ) := by
        have := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 2 / Real.sqrt (k : ℝ) by positivity)
        linarith only [this, show 4 * M * (2 / Real.sqrt (k : ℝ)) = 8 * M / Real.sqrt (k : ℝ) by ring]
      have hle : 8 * M / Real.sqrt (k : ℝ) ≤ min ε 1 / 20 := by
        rw [div_le_div_iff₀ hrt_k (by norm_num), mul_comm (min ε 1)]; linarith only [h1, hM_le_M4, hM_pos]
      linarith only [hmul, hle]
    linarith only [hgrid, h2]
  have hSR_err : |S_R - (gaussianCDF y - gaussianCDF (-M))| ≤ min ε 1 / 20 := by
    have hgrid := gaussianPDF_grid_riemann_sum_err (a := -M) (b := y)
      (c := -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ)) (h := 2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) (K := k + 1)
      hnegM_lt_y (by positivity)
      (by have : -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ -Real.sqrt ((k - 1 : ℕ) : ℝ) := by
            have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ hrt_k1, Real.mul_self_sqrt hk1_pos.le]
            exact hk1_le
          linarith only [this, hrt_k1_ge, hrt_k_100M, hM_pos])
      (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          have hval : -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (k : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) =
              Real.sqrt ((k - 1 : ℕ) : ℝ) := by
            have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [show -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (k : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) =
              ((k : ℝ) - 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) by ring, ← hk1R, hdiv_sqrt ((k - 1 : ℕ) : ℝ) hk1_pos]
          rw [hval]; linarith only [hrt_k1_ge, hrt_k_100M, hy_le_M, hM_pos])
    have hEq : (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) * ∑ r ∈ (Finset.range (k + 1)).filter
        (fun i : ℕ => -M ≤ -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (i : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) ∧
                      -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (i : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ y),
        gaussianPDF (-((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (r : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ))) = S_R := by
      dsimp only [S_R, I_R]; congr 1
      have hterm : ∀ r : ℕ, -((k : ℝ) + 1) / Real.sqrt ((k - 1 : ℕ) : ℝ) + (r : ℝ) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) =
          (2 * (r : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) := fun r => by ring
      simp_rw [hterm]
    dsimp only at hgrid
    rw [hEq] at hgrid
    have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
    have h1 : 50000 * M ^ 4 ≤ Real.sqrt (k : ℝ) * min ε 1 := (div_le_iff₀ hmin_pos).mp hrt_k_big
    have h2 : (y - -M + 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) + 2) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ min ε 1 / 20 := by
      have hrt1 : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hrt_k1]; linarith only [hrt_k1_ge, hrt_k_100M, hM_ge2]
      have hcoef : y - -M + 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) + 2 ≤ 4 * M := by linarith only [hy_le_M, hrt1, hM_ge2]
      have hmul : (y - -M + 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) + 2) * (2 / Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          16 * M / Real.sqrt (k : ℝ) := by
        have hdiv : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 4 / Real.sqrt (k : ℝ) := by
          calc 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 / (Real.sqrt (k : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hrt_k1_ge
            _ = 4 / Real.sqrt (k : ℝ) := by ring
        have := mul_le_mul hcoef hdiv (by positivity) (by positivity)
        linarith only [this, show 4 * M * (4 / Real.sqrt (k : ℝ)) = 16 * M / Real.sqrt (k : ℝ) by ring]
      have hle : 16 * M / Real.sqrt (k : ℝ) ≤ min ε 1 / 20 := by
        rw [div_le_div_iff₀ hrt_k (by norm_num), mul_comm (min ε 1)]; linarith only [h1, hM_le_M4, hM_pos]
      linarith only [hmul, hle]
    linarith only [hgrid, h2]
  have hprod_cdf : |S_O * S_R - (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M))| ≤
      3 * ε / 20 := by
    have hrew : S_O * S_R - (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M)) =
        S_O * (S_R - (gaussianCDF y - gaussianCDF (-M))) +
        (S_O - (gaussianCDF x - gaussianCDF (-M))) * (gaussianCDF y - gaussianCDF (-M)) := by ring
    rw [hrew]
    have hSO_nn : 0 ≤ S_O := by dsimp only [S_O]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (gaussianPDF_pos _).le)
    have hSO_le2 : S_O ≤ 2 := by
      have h1 := (abs_le.mp hSO_err).2
      have h2 := (gaussianCDF_pos_and_lt_one x).2.le
      have h3 := (gaussianCDF_pos_and_lt_one (-M)).1
      have h4 : min ε 1 ≤ 1 := min_le_right ε 1
      linarith only [h1, h2, h3, h4]
    have hdy_nn : 0 ≤ gaussianCDF y - gaussianCDF (-M) := sub_nonneg.mpr (gaussianCDF_mono hnegM_lt_y)
    have hdy_le1 : gaussianCDF y - gaussianCDF (-M) ≤ 1 := by
      linarith only [(gaussianCDF_pos_and_lt_one y).2.le, (gaussianCDF_pos_and_lt_one (-M)).1]
    have htri := abs_add_le (S_O * (S_R - (gaussianCDF y - gaussianCDF (-M))))
      ((S_O - (gaussianCDF x - gaussianCDF (-M))) * (gaussianCDF y - gaussianCDF (-M)))
    rw [abs_mul S_O, abs_mul (S_O - (gaussianCDF x - gaussianCDF (-M))), abs_of_nonneg hSO_nn, abs_of_nonneg hdy_nn] at htri
    have hA : S_O * |S_R - (gaussianCDF y - gaussianCDF (-M))| ≤ 2 * (ε / 20) :=
      mul_le_mul hSO_le2 (le_trans hSR_err (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num)))
        (abs_nonneg _) (by norm_num)
    have hB : |S_O - (gaussianCDF x - gaussianCDF (-M))| * (gaussianCDF y - gaussianCDF (-M)) ≤ (ε / 20) * 1 :=
      mul_le_mul (le_trans hSO_err (div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num))) hdy_le1 hdy_nn (by positivity)
    linarith only [htri, hA, hB]
  rw [Real.dist_eq]
  change |ssrwProb k P_full - gaussianCDF x * gaussianCDF y| < ε
  have hchain : |ssrwProb k P_full - gaussianCDF x * gaussianCDF y| ≤
      |ssrwProb k P_full - ssrwProb k P_box| + |ssrwProb k P_box - S_O * S_R| +
      |S_O * S_R - (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M))| +
      |gaussianCDF x * gaussianCDF y - (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M))| := by
    set A := ssrwProb k P_full
    set B := ssrwProb k P_box
    set C := S_O * S_R
    set D := (gaussianCDF x - gaussianCDF (-M)) * (gaussianCDF y - gaussianCDF (-M))
    set E := gaussianCDF x * gaussianCDF y
    have hrew : A - E = (A - B) + (B - C) + (C - D) - (E - D) := by ring
    rw [hrew]
    have t1 := abs_sub ((A - B) + (B - C) + (C - D)) (E - D)
    have t2 := abs_add_le ((A - B) + (B - C)) (C - D)
    have t3 := abs_add_le (A - B) (B - C)
    linarith only [t1, t2, t3]
  linarith only [hchain, hbox_tail, hbox_vs_prod, hprod_cdf, hcdf_tail, hε]

theorem tendsto_ssrwProb_oddCount_and_switchCount_cdf (x y : ℝ) :
    Filter.Tendsto
      (fun k : ℕ =>
        ssrwProb k (fun w =>
          (2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) ≤ x ∧
          (2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ y))
      Filter.atTop (nhds (gaussianCDF x * gaussianCDF y)) := by
  refine (tendsto_ssrwProb_oddCount_and_runCount_cdf x y).congr' ?_
  refine (Filter.eventually_ge_atTop 2).mono fun k hk => ?_
  refine ssrwProb_congr k fun w => ?_
  have hrun : wordRunCount w = wordSwitchCount w + 1 := by
    unfold wordRunCount; simp only [show k ≠ 0 by omega, ↓reduceIte]; omega
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hrun, hk1R, Nat.cast_add, Nat.cast_one]
  rw [show 2 * ((wordSwitchCount w : ℝ) + 1) - ((k : ℝ) + 1) = 2 * (wordSwitchCount w : ℝ) - ((k : ℝ) - 1) by ring]

end DigramCovarianceAndTwoDimGaussian

/-! ## §4. Zero-Error `mod 2^k` Realization & Unconditional `4.82×`-Past-Terras Transport on `[1, X]` -/

section ModTwoPowAndSharpTerras

/-! ### 4.1 Zero-Error `mod 2^k` Realization via Terras's Parity Bijection -/

/-- Exact uniform probability on residue classes `r ∈ {0, 1, ..., 2^k - 1}` modulo `2^k`. -/
noncomputable def resProb (k : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact (((Finset.range (2 ^ k)).filter P).card : ℝ) / (2 : ℝ) ^ k

/-- Exact uniform expectation on residue classes `r ∈ {0, 1, ..., 2^k - 1}` modulo `2^k`. -/
noncomputable def resAvg (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range (2 ^ k), f r) / (2 : ℝ) ^ k

/-- **Theorem 4.1 (`resProb_compParityVec_eq_ssrwProb`, `resAvg_compParityVec_eq_ssrwExp`) —
Zero-Error `mod 2^k` Realization Principle**:
By Terras's exact bijection `compParityVec_bijective k`, ANY event `Q` or observable `f` of the
`k`-step compressed Collatz parity word `compParityVec k r` has ZERO-ERROR exact probability /
expectation over `r ∈ Finset.range (2 ^ k)` equal to `ssrwProb k Q` / `ssrwExp k f`! -/
theorem resProb_compParityVec_eq_ssrwProb (k : ℕ) (Q : (Fin k → Bool) → Prop) :
    resProb k (fun r => Q (compParityVec k r)) = ssrwProb k Q := by
  classical
  unfold resProb
  rw [ssrwProb_eq_card_div_pr]
  congr 1; norm_cast
  have hbij := compParityVec_bijective k
  refine Finset.card_bij (fun r _ => compParityVec k r) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  · intro r₁ h1 r₂ h2 hEq
    have hr1 : r₁ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hr2 : r₂ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hinj := hbij.1 (a₁ := ⟨r₁, hr1⟩) (a₂ := ⟨r₂, hr2⟩) hEq
    exact congrArg Fin.val hinj
  · intro w hw
    obtain ⟨⟨r, hr⟩, hEq⟩ := hbij.2 w
    dsimp only at hEq
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩, hEq⟩
    rw [hEq]; exact (Finset.mem_filter.mp hw).2

theorem resAvg_compParityVec_eq_ssrwExp (k : ℕ) (f : (Fin k → Bool) → ℝ) :
    resAvg k (fun r => f (compParityVec k r)) = ssrwExp k f := by
  unfold resAvg ssrwExp
  congr 1
  have hbij := compParityVec_bijective k
  refine Finset.sum_bij (fun r _ => compParityVec k r) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ h1 r₂ h2 hEq
    have hr1 : r₁ < 2 ^ k := Finset.mem_range.mp h1
    have hr2 : r₂ < 2 ^ k := Finset.mem_range.mp h2
    exact congrArg Fin.val (hbij.1 (a₁ := ⟨r₁, hr1⟩) (a₂ := ⟨r₂, hr2⟩) hEq)
  · intro w _
    obtain ⟨⟨r, hr⟩, hEq⟩ := hbij.2 w
    exact ⟨r, Finset.mem_range.mpr hr, hEq⟩
  · intro _ _; rfl

/-- **Corollary 4.2 (`resProb_collatz_exact_laws_mod_two_pow`) — Complete Zero-Error `mod 2^k` Realization**:
On `r ∈ {0, ..., 2^k - 1}`, the compressed Collatz observables `(collatzOddCount, collatzSwitchCount,
collatzRunCount, collatzDigramCount)` obey EVERY finite-`k` law from Parts 2 & 3 with ZERO error:
1. Exact Binomial switch & run PMFs (`Sw_k ~ Bin(k - 1, 1/2)`, `Runs_k - 1 ~ Bin(k - 1, 1/2)`),
2. Exact Wald–Wolfowitz joint PMF of `(O_k, Runs_k)` for even `2m` and odd `2m + 1`,
3. Exact zero covariance `Cov_{mod 2^k}(O_k, Sw_k) = 0` yet strict dependence at `(0, 0)`,
4. Exact digram mean `(k - 1) / 4` and exact all-16-entry `4 × 4` digram covariance matrix,
5. Exact `2 × 2` transfer-matrix bivariate MGF! -/
theorem resProb_collatz_exact_laws_mod_two_pow {k : ℕ} (hk : 2 ≤ k) :
    (∀ r : ℕ, 1 ≤ r →
      resProb k (fun n => collatzRunCount k n = r) =
        (Nat.choose (k - 1) (r - 1) : ℝ) / (2 : ℝ) ^ (k - 1)) ∧
    (∀ o m : ℕ, 1 ≤ o → o ≤ k - 1 → 1 ≤ m →
      resProb k (fun n => collatzOddCount k n = o ∧ collatzRunCount k n = 2 * m) =
        (2 * (Nat.choose (o - 1) (m - 1) : ℝ) * (Nat.choose (k - o - 1) (m - 1) : ℝ)) / (2 : ℝ) ^ k ∧
      resProb k (fun n => collatzOddCount k n = o ∧ collatzRunCount k n = 2 * m + 1) =
        ((Nat.choose (o - 1) m : ℝ) * (Nat.choose (k - o - 1) (m - 1) : ℝ) +
          (Nat.choose (o - 1) (m - 1) : ℝ) * (Nat.choose (k - o - 1) m : ℝ)) / (2 : ℝ) ^ k) ∧
    (resAvg k (fun n =>
        ((collatzOddCount k n : ℝ) - (k : ℝ) / 2) *
        ((collatzSwitchCount k n : ℝ) - ((k - 1 : ℕ) : ℝ) / 2)) = 0 ∧
      resProb k (fun n => collatzOddCount k n = 0 ∧ collatzSwitchCount k n = 0) ≠
        resProb k (fun n => collatzOddCount k n = 0) *
          resProb k (fun n => collatzSwitchCount k n = 0)) ∧
    (∀ a b c d : Bool,
      resAvg k (fun n => (collatzDigramCount a b k n : ℝ)) = ((k - 1 : ℕ) : ℝ) / 4 ∧
      resAvg k (fun n =>
          ((collatzDigramCount a b k n : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
          ((collatzDigramCount c d k n : ℝ) - ((k - 1 : ℕ) : ℝ) / 4)) =
        digramCov k a b c d) ∧
    (∀ u v : ℝ,
      resAvg k (fun n => Real.exp (u * (collatzOddCount k n : ℝ) + v * (collatzSwitchCount k n : ℝ))) =
        (1 / (2 : ℝ) ^ k) *
          ∑ i : Fin 2, ∑ j : Fin 2,
            (if i = 0 then (1 : ℝ) else Real.exp u) * (mgfTransferMatrix u v ^ (k - 1)) i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact (resProb_compParityVec_eq_ssrwProb k (fun w => wordRunCount w = r)).trans
      (ssrwProb_wordRunCount_eq (by omega) hr)
  · intro o m ho1 hok hm
    exact ⟨(resProb_compParityVec_eq_ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m)).trans
        (wald_wolfowitz_joint_prob hk ho1 hok hm).1,
      (resProb_compParityVec_eq_ssrwProb k (fun w => wordOddCount w = o ∧ wordRunCount w = 2 * m + 1)).trans
        (wald_wolfowitz_joint_prob hk ho1 hok hm).2⟩
  · refine ⟨?_, ?_⟩
    · exact (resAvg_compParityVec_eq_ssrwExp k (fun w =>
          ((wordOddCount w : ℝ) - (k : ℝ) / 2) * ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2))).trans
        (wordOddCount_switchCount_zero_cov_yet_dependent.1 (by omega))
    · unfold collatzOddCount collatzSwitchCount
      rw [resProb_compParityVec_eq_ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0),
        resProb_compParityVec_eq_ssrwProb k (fun w => wordOddCount w = 0),
        resProb_compParityVec_eq_ssrwProb k (fun w => wordSwitchCount w = 0)]
      exact (wordOddCount_switchCount_zero_cov_yet_dependent.2 hk).2.2
  · intro a b c d
    exact ⟨(resAvg_compParityVec_eq_ssrwExp k (fun w => (wordDigramCount a b w : ℝ))).trans
        (ssrwExp_wordDigramCount k a b),
      (resAvg_compParityVec_eq_ssrwExp k (fun w =>
          ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
          ((wordDigramCount c d w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4)))⟩
  · intro u v
    exact (resAvg_compParityVec_eq_ssrwExp k (fun w =>
        Real.exp (u * (wordOddCount w : ℝ) + v * (wordSwitchCount w : ℝ)))).trans
      (bivariateMGF_eq_matrix_pow (by omega) u v)

/-! ### 4.2 Sharp Full-Terras (`t = 0`, `0 < c < 1 / log 2`) Transport on `[1, X]` & `HasNatDensityOne` LLN -/

/-- Empirical average `avgIcc X f = (1 / X) * ∑_{n=1}^{X} f(n)` on `[1, X]`. -/
noncomputable def avgIcc (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, f n) / (X : ℝ)

private theorem sum_periodic_block_eq {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ)
    (hper : ∀ n : ℕ, f (n % m) = f n) (b : ℕ) :
    ∑ n ∈ Finset.Icc (b * m + 1) ((b + 1) * m), f n = ∑ r ∈ Finset.range m, f r := by
  refine Finset.sum_bij (fun n _ => n % m) ?_ ?_ ?_ ?_
  · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hm)
  · intro n₁ h1 n₂ h2 hEq
    rcases Finset.mem_Icc.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_Icc.mp h2 with ⟨ha2, hb2⟩
    have hdiv : ∀ n, b * m + 1 ≤ n → n ≤ (b + 1) * m →
        (n = (b + 1) * m ∧ n % m = 0) ∨ (n / m = b ∧ 1 ≤ n % m) := by
      intro n hlo hhi
      by_cases htop : n = (b + 1) * m
      · exact Or.inl ⟨htop, by rw [htop, Nat.mul_mod_left]⟩
      · right
        have hlt : n < (b + 1) * m := lt_of_le_of_ne hhi htop
        have hq : n / m = b := by
          have h1 : b ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
          have h2 : n / m < b + 1 := (Nat.div_lt_iff_lt_mul hm).mpr hlt
          omega
        have hr0 : n % m ≠ 0 := by
          intro h0
          have hmul := Nat.div_add_mod n m
          rw [hq, h0, add_zero, mul_comm] at hmul; omega
        exact ⟨hq, by omega⟩
    rcases hdiv n₁ ha1 hb1 with ⟨h1e, h1m⟩ | ⟨h1q, h1m⟩ <;>
    rcases hdiv n₂ ha2 hb2 with ⟨h2e, h2m⟩ | ⟨h2q, h2m⟩
    · exact h1e.trans h2e.symm
    · omega
    · omega
    · have h1 := Nat.div_add_mod n₁ m
      have h2 := Nat.div_add_mod n₂ m
      rw [h1q] at h1; rw [h2q] at h2; omega
  · intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · refine ⟨(b + 1) * m, Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩
      rw [hr0, Nat.mul_mod_left]
    · refine ⟨b * m + r, Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
  · intro n _; exact (hper n).symm

/-- Exact Terras block-averaging error on `[1, X]` for ANY bounded function of `compParityVec k n`
(`|avgIcc X (f ∘ compParityVec k) - ssrwExp k f| ≤ 2 * M * 2^k / X`)! -/
theorem avgIcc_compParityVec_sub_ssrwExp_le {X k : ℕ} (hX : 1 ≤ X) {M : ℝ} (hM : 0 ≤ M)
    (f : (Fin k → Bool) → ℝ) (hf : ∀ w, |f w| ≤ M) :
    |avgIcc X (fun n => f (compParityVec k n)) - ssrwExp k f| ≤ 2 * M * (2 : ℝ) ^ k / (X : ℝ) := by
  have hm : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have hper : ∀ n : ℕ, f (compParityVec k (n % 2 ^ k)) = f (compParityVec k n) := fun n => by
    rw [compParityVec_mod]
  set q : ℕ := X / 2 ^ k
  set rem : ℕ := X % 2 ^ k
  have hX_split : X = q * 2 ^ k + rem := by rw [mul_comm]; exact (Nat.div_add_mod X (2 ^ k)).symm
  have hrem_lt : rem < 2 ^ k := Nat.mod_lt X hm
  have hblocks : ∑ n ∈ Finset.Icc 1 (q * 2 ^ k), f (compParityVec k n) =
      (q : ℝ) * ∑ r ∈ Finset.range (2 ^ k), f (compParityVec k r) := by
    have hgen : ∀ t : ℕ, ∑ n ∈ Finset.Icc 1 (t * 2 ^ k), f (compParityVec k n) =
        (t : ℝ) * ∑ r ∈ Finset.range (2 ^ k), f (compParityVec k r) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
          have hU : Finset.Icc 1 ((t + 1) * 2 ^ k) =
              Finset.Icc 1 (t * 2 ^ k) ∪ Finset.Icc (t * 2 ^ k + 1) ((t + 1) * 2 ^ k) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_union]
            have hle : t * 2 ^ k ≤ (t + 1) * 2 ^ k := by nlinarith
            omega
          have hD : Disjoint (Finset.Icc 1 (t * 2 ^ k)) (Finset.Icc (t * 2 ^ k + 1) ((t + 1) * 2 ^ k)) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
          rw [hU, Finset.sum_union hD, ih, sum_periodic_block_eq hm (fun n => f (compParityVec k n)) hper t]
          push_cast; ring
    exact hgen q
  have hIcc_split : Finset.Icc 1 X = Finset.Icc 1 (q * 2 ^ k) ∪ Finset.Icc (q * 2 ^ k + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (q * 2 ^ k)) (Finset.Icc (q * 2 ^ k + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hsum_full : ∑ n ∈ Finset.Icc 1 X, f (compParityVec k n) =
      (q : ℝ) * ((2 : ℝ) ^ k * ssrwExp k f) +
      ∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, f (compParityVec k n) := by
    rw [hIcc_split, Finset.sum_union hIcc_disj, hblocks]
    have hres := resAvg_compParityVec_eq_ssrwExp k f
    unfold resAvg at hres
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_eq_iff h2ne] at hres
    rw [hres]; ring
  have hExp_le : |ssrwExp k f| ≤ M := by
    unfold ssrwExp
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), div_le_iff₀ (by positivity)]
    calc |∑ w : Fin k → Bool, f w| ≤ ∑ w : Fin k → Bool, |f w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Fin k → Bool, M := Finset.sum_le_sum fun w _ => hf w
      _ = M * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hrem_sum : |∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, f (compParityVec k n)| ≤ (rem : ℝ) * M := by
    calc |∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, f (compParityVec k n)|
        ≤ ∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, |f (compParityVec k n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (q * 2 ^ k + 1) X, M := Finset.sum_le_sum fun n _ => hf _
      _ = (rem : ℝ) * M := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show X + 1 - (q * 2 ^ k + 1) = rem by omega]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hX_cast : (X : ℝ) = (q : ℝ) * (2 : ℝ) ^ k + (rem : ℝ) := by exact_mod_cast hX_split
  unfold avgIcc
  have hrew : (∑ n ∈ Finset.Icc 1 X, f (compParityVec k n)) / (X : ℝ) - ssrwExp k f =
      ((∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, f (compParityVec k n)) - (rem : ℝ) * ssrwExp k f) / (X : ℝ) := by
    rw [hsum_full]; field_simp [hX_pos.ne']
    rw [hX_cast]; ring
  rw [hrew, abs_div, abs_of_pos hX_pos]
  refine div_le_div_of_nonneg_right ?_ hX_pos.le
  have htri := abs_sub (∑ n ∈ Finset.Icc (q * 2 ^ k + 1) X, f (compParityVec k n)) ((rem : ℝ) * ssrwExp k f)
  rw [abs_mul (rem : ℝ), show |(rem : ℝ)| = (rem : ℝ) from abs_of_nonneg (Nat.cast_nonneg rem)] at htri
  have hremR : (rem : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hrem_lt.le
  have hmul1 : (rem : ℝ) * |ssrwExp k f| ≤ (rem : ℝ) * M :=
    mul_le_mul_of_nonneg_left hExp_le (Nat.cast_nonneg rem)
  have hmul2 : 2 * ((rem : ℝ) * M) ≤ 2 * M * (2 : ℝ) ^ k := by nlinarith only [hremR, hM]
  linarith only [htri, hrem_sum, hmul1, hmul2]

/-- Exact Terras block-averaging error on `[1, X]` for ANY predicate `Q` of `compParityVec k n`
(`|probIcc X (Q ∘ compParityVec k) - ssrwProb k Q| ≤ 2^k / X`)! -/
theorem probIcc_compParityVec_sub_ssrwProb_le {X k : ℕ} (hX : 1 ≤ X) (Q : (Fin k → Bool) → Prop) :
    |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q| ≤ (2 : ℝ) ^ k / (X : ℝ) := by
  classical
  let f : (Fin k → Bool) → ℝ := fun w => if Q w then 1 else 0
  have hprob_eq : probIcc X (fun n => Q (compParityVec k n)) = avgIcc X (fun n => f (compParityVec k n)) := by
    unfold probIcc avgIcc; congr 1
    simp only [f, Finset.sum_boole]
  have hssrw_eq : ssrwProb k Q = ssrwExp k f := by
    rw [ssrwProb_eq_card_div_pr]; unfold ssrwExp; congr 1
    simp only [f, Finset.sum_boole]
  -- Using `f w - 1 / 2 ∈ [-1 / 2, 1 / 2]` cuts the constant `2 * M` from `2` down to `1`!
  let g : (Fin k → Bool) → ℝ := fun w => f w - 1 / 2
  have hg_bnd : ∀ w, |g w| ≤ 1 / 2 := fun w => by dsimp only [g, f]; split_ifs <;> norm_num
  have hshift1 : avgIcc X (fun n => g (compParityVec k n)) = avgIcc X (fun n => f (compParityVec k n)) - 1 / 2 := by
    unfold avgIcc; dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show X + 1 - 1 = X by omega, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hshift2 : ssrwExp k g = ssrwExp k f - 1 / 2 := by
    unfold ssrwExp; dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
  have h := avgIcc_compParityVec_sub_ssrwExp_le hX (M := 1 / 2) (by norm_num) g hg_bnd
  rw [hshift1, hshift2, sub_sub_sub_cancel_right, ← hprob_eq, ← hssrw_eq] at h
  linarith only [h, show 2 * (1 / 2 : ℝ) * (2 : ℝ) ^ k / (X : ℝ) = (2 : ℝ) ^ k / (X : ℝ) by ring]

private theorem tendsto_natFloor_atTop_pr {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => ⌊f n⌋₊) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun K =>
    (hf.eventually (Filter.eventually_ge_atTop (K : ℝ))).mono fun _ h => Nat.le_floor h

/-- **Theorem 4.3 (`collatz_bivariateMGF_gaussian_indep_terras`) — Untruncated 2D Asymptotic Gaussian
Independence Bivariate MGF on `[1, X]` up to Sharp Full-Terras (`0 < c < 1 / log 2`)**:
For EVERY `0 < c < 1 / log 2` and EVERY `(t₁, t₂) ∈ ℝ²`, letting `k_X := ⌊c * log X⌋₊`:
`(1 / X) ∑_{n=1}^{X} exp(t₁ * (2 O_{k_X}(n) - k_X) / √k_X + t₂ * (2 Sw_{k_X}(n) - (k_X - 1)) / √(k_X - 1))`
`→ exp((t₁^2 + t₂^2) / 2)`! -/
theorem collatz_bivariateMGF_gaussian_indep_terras {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log 2)
    (t₁ t₂ : ℝ) :
    Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        avgIcc X (fun n =>
          Real.exp (
            t₁ * ((2 * (collatzOddCount k n : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (collatzSwitchCount k n : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - c * Real.log 2 := by
    have := (lt_div_iff₀ hlog2_pos).mp hclt; linarith only [this]
  have hk_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hmodel : Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        ssrwExp k (fun w =>
          Real.exp (
            t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) :=
    (tendsto_bivariateMGF_gaussian_indep t₁ t₂).comp hk_top
  -- Show the Terras error `2 * exp((|t₁| + |t₂|) * √k) * 2^k / X → 0`!
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        avgIcc X (fun n =>
          Real.exp (
            t₁ * ((2 * (collatzOddCount k n : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (collatzSwitchCount k n : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))) -
        ssrwExp k (fun w =>
          Real.exp (
            t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun X : ℕ => 2 * (X : ℝ) ^ (-((1 - c * Real.log 2) / 2))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-((1 - c * Real.log 2) / 2))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul 2
      rwa [mul_zero] at h2
    refine squeeze_zero_norm' ?_ hdom
    set A : ℝ := (|t₁| + |t₂|) * Real.sqrt c
    have hX_big : ∀ᶠ X : ℕ in Filter.atTop,
        2 ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ 2 ≤ X ∧
        A * Real.sqrt (Real.log (X : ℝ)) ≤ ((1 - c * Real.log 2) / 2) * Real.log (X : ℝ) := by
      have h1 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ ⌊c * Real.log (X : ℝ)⌋₊ :=
        hk_top.eventually (Filter.eventually_ge_atTop 2)
      have h2 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ X := Filter.eventually_ge_atTop 2
      have h3 : ∀ᶠ X : ℕ in Filter.atTop,
          (2 * A / (1 - c * Real.log 2)) ^ 2 ≤ Real.log (X : ℝ) :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_ge_atTop ((2 * A / (1 - c * Real.log 2)) ^ 2))
      refine (h1.and (h2.and h3)).mono fun X ⟨hk2, hX2, hlog⟩ => ⟨hk2, hX2, ?_⟩
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hrt_ge : 2 * A / (1 - c * Real.log 2) ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have h := Real.sqrt_le_sqrt hlog
        rwa [Real.sqrt_sq (by dsimp only [A]; positivity)] at h
      have hmul := (div_le_iff₀ hgap).mp hrt_ge
      have hm2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (Real.log (X : ℝ)))
      have hsq : Real.sqrt (Real.log (X : ℝ)) * (1 - c * Real.log 2) * Real.sqrt (Real.log (X : ℝ)) =
          (1 - c * Real.log 2) * Real.log (X : ℝ) := by
        rw [mul_right_comm, Real.mul_self_sqrt hlog_pos.le, mul_comm]
      linarith only [hm2, hsq]
    refine hX_big.mono fun X ⟨hk2, hX2, hA_le⟩ => ?_
    set k := ⌊c * Real.log (X : ℝ)⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hrt_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hk_le : (k : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
    have hrt_k_le : Real.sqrt (k : ℝ) ≤ Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_mul hc0.le]; exact Real.sqrt_le_sqrt hk_le
    have hrt_k1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
    let f : (Fin k → Bool) → ℝ := fun w =>
      Real.exp (
        t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
        t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))
    have hf_bnd : ∀ w : Fin k → Bool, |f w| ≤ Real.exp (A * Real.sqrt (Real.log (X : ℝ))) := by
      intro w; dsimp only [f]; rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hO : |2 * (wordOddCount w : ℝ) - (k : ℝ)| ≤ (k : ℝ) := by
        have hle : (wordOddCount w : ℝ) ≤ (k : ℝ) := by exact_mod_cast wordOddCount_le w
        rw [abs_le]; constructor <;> linarith only [hle, Nat.cast_nonneg (α := ℝ) (wordOddCount w)]
      have hSw : |2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)| ≤ ((k - 1 : ℕ) : ℝ) := by
        have hle : wordSwitchCount w ≤ k - 1 := by
          unfold wordSwitchCount
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) _
        have hleR : (wordSwitchCount w : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        rw [abs_le]; constructor <;> linarith only [hleR, Nat.cast_nonneg (α := ℝ) (wordSwitchCount w)]
      have h1 : t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) ≤ |t₁| * Real.sqrt (k : ℝ) := by
        have h := le_abs_self (t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)))
        rw [abs_mul, abs_div, abs_of_pos hrt_k] at h
        have hdiv : |2 * (wordOddCount w : ℝ) - (k : ℝ)| / Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) := by
          rw [div_le_iff₀ hrt_k, Real.mul_self_sqrt hk_pos.le]; exact hO
        exact le_trans h (mul_le_mul_of_nonneg_left hdiv (abs_nonneg t₁))
      have h2 : t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          |t₂| * Real.sqrt (k : ℝ) := by
        have h := le_abs_self (t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))
        rw [abs_mul, abs_div, abs_of_pos hrt_k1] at h
        have hdiv : |2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)| / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤
            Real.sqrt ((k - 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hrt_k1, Real.mul_self_sqrt hk1_pos.le]; exact hSw
        exact le_trans h (mul_le_mul_of_nonneg_left (le_trans hdiv hrt_k1_le) (abs_nonneg t₂))
      have hsum : (|t₁| + |t₂|) * Real.sqrt (k : ℝ) ≤ A * Real.sqrt (Real.log (X : ℝ)) := by
        dsimp only [A]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrt_k_le (by positivity)
      linarith only [h1, h2, hsum]
    have hter := avgIcc_compParityVec_sub_ssrwExp_le (X := X) (k := k) (by omega)
      (M := Real.exp (A * Real.sqrt (Real.log (X : ℝ)))) (Real.exp_pos _).le f hf_bnd
    rw [Real.norm_eq_abs]
    have h2k_le : (2 : ℝ) ^ k ≤ Real.exp (c * Real.log 2 * Real.log (X : ℝ)) := by
      have heq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [heq]; refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_right hk_le hlog2_pos.le
      linarith only [hm]
    have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
    have hnum : 2 * Real.exp (A * Real.sqrt (Real.log (X : ℝ))) * (2 : ℝ) ^ k / (X : ℝ) ≤
        2 * (X : ℝ) ^ (-((1 - c * Real.log 2) / 2)) := by
      have hprod : Real.exp (A * Real.sqrt (Real.log (X : ℝ))) * (2 : ℝ) ^ k ≤
          Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) := by
        calc _ ≤ Real.exp (((1 - c * Real.log 2) / 2) * Real.log (X : ℝ)) *
                Real.exp (c * Real.log 2 * Real.log (X : ℝ)) :=
              mul_le_mul (Real.exp_le_exp.mpr hA_le) h2k_le (by positivity) (by positivity)
          _ = Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      have hdiv : Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) / (X : ℝ) =
          (X : ℝ) ^ (-((1 - c * Real.log 2) / 2)) := by
        calc Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) / (X : ℝ)
            = Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) / Real.exp (Real.log (X : ℝ)) := by
                rw [Real.exp_log hX_pos]
          _ = Real.exp (Real.log (X : ℝ) * -((1 - c * Real.log 2) / 2)) := by
                rw [← Real.exp_sub]; congr 1; ring
          _ = (X : ℝ) ^ (-((1 - c * Real.log 2) / 2)) := (Real.rpow_def_of_pos hX_pos _).symm
      calc 2 * Real.exp (A * Real.sqrt (Real.log (X : ℝ))) * (2 : ℝ) ^ k / (X : ℝ)
          = 2 * (Real.exp (A * Real.sqrt (Real.log (X : ℝ))) * (2 : ℝ) ^ k / (X : ℝ)) := by ring
        _ ≤ 2 * (Real.exp (((1 + c * Real.log 2) / 2) * Real.log (X : ℝ)) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hX_pos.le) (by norm_num)
        _ = 2 * (X : ℝ) ^ (-((1 - c * Real.log 2) / 2)) := by rw [hdiv]
    exact le_trans hter hnum
  have hcomb := hmodel.add herr
  rw [add_zero] at hcomb
  exact hcomb.congr fun X => by dsimp only; ring

/-- Chebyshev bound on `wordDigramCount a b` deviation on `Fin k → Bool`. -/
private theorem ssrwProb_wordDigram_chebyshev {k : ℕ} (hk : 2 ≤ k) (a b : Bool)
    {ε : ℝ} (hε : 0 < ε) (hke : 1 ≤ 2 * ε * (k : ℝ)) :
    ssrwProb k (fun w => ε < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|) ≤
      4 / (ε ^ 2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : ssrwProb k (fun w => ε < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|) ≤
      ssrwProb k (fun w => (ε / 2 * (k : ℝ)) ^ 2 ≤ ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) ^ 2) := by
    refine ssrwProb_mono k fun w hw => ?_
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hrew : (wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4 =
        ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / (k : ℝ) - 1 / (4 * (k : ℝ)) := by
      rw [hk1R]; field_simp [hk_pos.ne']; ring
    rw [hrew] at hw
    have htri := abs_sub (((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) / (k : ℝ)) (1 / (4 * (k : ℝ)))
    rw [abs_div, abs_of_pos hk_pos, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (k : ℝ)))] at htri
    have h14 : 1 / (4 * (k : ℝ)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [hke]
    have hdiv_ge : ε / 2 ≤ |(wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4| / (k : ℝ) := by
      linarith only [hw, htri, h14]
    have hmul : ε / 2 * (k : ℝ) ≤ |(wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4| :=
      (le_div_iff₀ hk_pos).mp hdiv_ge
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [sq_abs] at hsq
  have hmarkov : (ε / 2 * (k : ℝ)) ^ 2 *
      ssrwProb k (fun w => (ε / 2 * (k : ℝ)) ^ 2 ≤ ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) ^ 2) ≤
      digramCov k a b a b := by
    classical
    rw [ssrwProb_eq_card_div_pr]
    unfold digramCov ssrwExp
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set S := (Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => (ε / 2 * (k : ℝ)) ^ 2 ≤ ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) ^ 2)
    calc (ε / 2 * (k : ℝ)) ^ 2 * (S.card : ℝ)
        = ∑ _w ∈ S, (ε / 2 * (k : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ S, ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
            ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [← sq]; exact (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Fin k → Bool, ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) *
            ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => mul_self_nonneg _
  have hvar_le : digramCov k a b a b ≤ (k : ℝ) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h := digram_covariance_matrix_exact hk
    cases a <;> cases b
    · rw [h.1]; linarith only [hk2R]
    · rw [h.2.2.1]; linarith only [hk2R]
    · rw [h.2.2.2.1]; linarith only [hk2R]
    · rw [h.2.1]; linarith only [hk2R]
  have hpos_sq : 0 < (ε / 2 * (k : ℝ)) ^ 2 := by positivity
  have hle2 : ssrwProb k (fun w => (ε / 2 * (k : ℝ)) ^ 2 ≤ ((wordDigramCount a b w : ℝ) - ((k - 1 : ℕ) : ℝ) / 4) ^ 2) ≤
      (k : ℝ) / (ε / 2 * (k : ℝ)) ^ 2 :=
    (le_div_iff₀' hpos_sq).mpr (le_trans hmarkov hvar_le)
  have heq : (k : ℝ) / (ε / 2 * (k : ℝ)) ^ 2 = 4 / (ε ^ 2 * (k : ℝ)) := by
    field_simp [hε.ne', hk_pos.ne']; ring
  linarith only [hmono, hle2, heq]

/-- **Theorem 4.4 (`hasNatDensityOne_collatzDigram_and_run_lln`) — Full Natural-Density-1 Digram & Runs LLN**:
For EVERY `0 < c < 1 / log 2` and EVERY `ε > 0`, letting `k(n) := ⌊c * log n⌋₊`:
the set of integers `n` where ALL FOUR digram frequencies `N_{ab}(k(n), n) / k(n)` are within `ε` of `1/4`
AND the run frequency `Runs(k(n), n) / k(n)` is within `ε` of `1/2` has **exact natural density `1`** (`HasNatDensityOne`)! -/
theorem hasNatDensityOne_collatzDigram_and_run_lln {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log 2)
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let k := ⌊c * Real.log (n : ℝ)⌋₊
      (∀ a b : Bool, |(collatzDigramCount a b k n : ℝ) / (k : ℝ) - 1 / 4| ≤ ε) ∧
      |(collatzRunCount k n : ℝ) / (k : ℝ) - 1 / 2| ≤ ε) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - c * Real.log 2 := by
    have := (lt_div_iff₀ hlog2_pos).mp hclt; linarith only [this]
  intro M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  set B : ℕ := ⌈c * Real.log (2 * (M : ℝ))⌉₊ + 3
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pick `N₀` large enough that on `(N / (2M), N]`, `k(n) ≥ k_lo` satisfies Chebyshev + Terras `< 1 / (2 M B)`!
  have hlim_zero : Filter.Tendsto
      (fun N : ℕ => (B : ℝ) * (16 / (ε' ^ 2 * ((⌊c * Real.log ((N : ℝ) / (2 * (M : ℝ)))⌋₊ : ℝ))) +
        (N : ℝ) ^ (-(1 - c * Real.log 2))))
      Filter.atTop (nhds 0) := by
    have hlog_sub : Filter.Tendsto (fun N : ℕ => c * Real.log ((N : ℝ) / (2 * (M : ℝ)))) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc0
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)))
    have hklo_top : Filter.Tendsto (fun N : ℕ => ((⌊c * Real.log ((N : ℝ) / (2 * (M : ℝ)))⌋₊ : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_natFloor_atTop_pr hlog_sub)
    have ht1 : Filter.Tendsto
        (fun N : ℕ => 16 / (ε' ^ 2 * ((⌊c * Real.log ((N : ℝ) / (2 * (M : ℝ)))⌋₊ : ℕ) : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity) hklo_top)
    have ht2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - c * Real.log 2))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
    have hsum := (ht1.add ht2).const_mul (B : ℝ)
    rwa [add_zero, mul_zero] at hsum
  have hev_small := (Metric.tendsto_atTop.mp hlim_zero) (1 / (4 * (M : ℝ))) (by positivity)
  rcases hev_small with ⟨N₁, hN₁⟩
  have hev_klo : ∃ N₂ : ℕ, ∀ N ≥ N₂,
      max 2 (⌈1 / ε'⌉₊ + 2) ≤ ⌊c * Real.log ((N : ℝ) / (2 * (M : ℝ)))⌋₊ := by
    have htop := tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc0
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (r := 2 * (M : ℝ)) (by positivity))))
    exact Filter.eventually_atTop.mp (htop.eventually (Filter.eventually_ge_atTop (max 2 (⌈1 / ε'⌉₊ + 2))))
  rcases hev_klo with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) (4 * M + 10), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set k_lo := ⌊c * Real.log ((N : ℝ) / (2 * (M : ℝ)))⌋₊
  set k_hi := ⌊c * Real.log (N : ℝ)⌋₊
  have hklo_ge : max 2 (⌈1 / ε'⌉₊ + 2) ≤ k_lo := hN₂ N (by omega)
  have hklo_ge2 : 2 ≤ k_lo := le_trans (le_max_left _ _) hklo_ge
  have hklo_pos : (0 : ℝ) < (k_lo : ℝ) := Nat.cast_pos.mpr (by omega)
  have hklo_le_khi : k_lo ≤ k_hi := by
    refine Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hc0.le)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_le_self hN_pos.le (by linarith only [hM1])
  have hIcc_card : (Finset.Icc k_lo k_hi).card ≤ B := by
    rw [Nat.card_Icc]
    have hsub : (k_hi : ℝ) - (k_lo : ℝ) ≤ c * Real.log (2 * (M : ℝ)) + 1 := by
      have h1 : (k_hi : ℝ) ≤ c * Real.log (N : ℝ) := Nat.floor_le (by
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1); positivity)
      have h2 : c * Real.log ((N : ℝ) / (2 * (M : ℝ))) - 1 < (k_lo : ℝ) := Nat.sub_one_lt_floor _
      rw [Real.log_div hN_pos.ne' (by positivity)] at h2
      linarith only [h1, h2]
    have hceil : c * Real.log (2 * (M : ℝ)) ≤ (⌈c * Real.log (2 * (M : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (k_hi + 1 - k_lo : ℕ) ≤ ⌈c * Real.log (2 * (M : ℝ))⌉₊ + 3 := by
      have hcast : ((k_hi + 1 - k_lo : ℕ) : ℝ) ≤ ((⌈c * Real.log (2 * (M : ℝ))⌉₊ + 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : k_lo ≤ k_hi + 1), Nat.cast_add, Nat.cast_one, Nat.cast_add]
        push_cast; linarith only [hsub, hceil]
      exact_mod_cast hcast
    exact hnat
  -- Split bad `n ∈ [1, N]` into `n ≤ N / (2M)` and `n > N / (2M)`:
  let Bad : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
    let k := ⌊c * Real.log (n : ℝ)⌋₊
    (∀ a b : Bool, |(collatzDigramCount a b k n : ℝ) / (k : ℝ) - 1 / 4| ≤ ε) ∧
    |(collatzRunCount k n : ℝ) / (k : ℝ) - 1 / 2| ≤ ε))
  let Bad_lo : Finset ℕ := Finset.Icc 1 (N / (2 * M))
  let Bad_k (k : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ =>
    ∃ a b : Bool, ε' < |(collatzDigramCount a b k n : ℝ) / (k : ℝ) - 1 / 4|)
  have hBad_sub : Bad ⊆ Bad_lo ∪ (Finset.Icc k_lo k_hi).biUnion Bad_k := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnBad⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
    by_cases hsmall : n ≤ N / (2 * M)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1, hsmall⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      set kn := ⌊c * Real.log (n : ℝ)⌋₊
      have hn_gt : (N : ℝ) / (2 * (M : ℝ)) ≤ (n : ℝ) := by
        have hnat : N / (2 * M) + 1 ≤ n := by omega
        have h1 : (N : ℝ) / (2 * (M : ℝ)) < ((N / (2 * M) + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          have hlt := Nat.lt_div_mul_add (a := N) (b := 2 * M) (by omega)
          have hcast : (N : ℝ) < ((N / (2 * M) + 1 : ℕ) : ℝ) * (2 * (M : ℝ)) := by
            have : N < (N / (2 * M) + 1) * (2 * M) := by nlinarith only [hlt]
            exact_mod_cast this
          linarith only [hcast]
        have h2 : ((N / (2 * M) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith only [h1, h2]
      have hkn_mem : kn ∈ Finset.Icc k_lo k_hi := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hn_gt) hc0.le)
        · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnN)) hc0.le)
      refine ⟨kn, hkn_mem, Finset.mem_filter.mpr ⟨hnIcc, ?_⟩⟩
      by_contra hall; push Not at hall
      apply hnBad
      have hkn_ge : ⌈1 / ε'⌉₊ + 2 ≤ kn := le_trans (le_max_right _ _) (le_trans hklo_ge (Finset.mem_Icc.mp hkn_mem).1)
      have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1k : 1 / (kn : ℝ) ≤ ε' := by
        have h1 : 1 / ε' ≤ (kn : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε'⌉₊ ≤ kn by omega))
        rw [div_le_iff₀ hkn_pos]; have := (div_le_iff₀ hε').mp h1; linarith only [this]
      refine ⟨fun a b => le_trans (hall a b) (by dsimp only [ε']; linarith only [hε]), ?_⟩
      -- Deduce `|collatzRunCount kn n / kn - 1 / 2| ≤ ε` from `N_{01}` and `N_{10}`!
      have hrun_eq : (collatzRunCount kn n : ℝ) =
          (collatzDigramCount false true kn n : ℝ) + (collatzDigramCount true false kn n : ℝ) + 1 := by
        unfold collatzRunCount collatzDigramCount wordRunCount
        simp only [show kn ≠ 0 by omega, ↓reduceIte]
        rw [wordSwitchCount_eq_N01_add_N10]; push_cast; ring
      rw [hrun_eq]
      have hrew : ((collatzDigramCount false true kn n : ℝ) + (collatzDigramCount true false kn n : ℝ) + 1) / (kn : ℝ) - 1 / 2 =
          ((collatzDigramCount false true kn n : ℝ) / (kn : ℝ) - 1 / 4) +
          ((collatzDigramCount true false kn n : ℝ) / (kn : ℝ) - 1 / 4) + 1 / (kn : ℝ) := by
        field_simp [hkn_pos.ne']; ring
      rw [hrew]
      have t1 := abs_add_le
        (((collatzDigramCount false true kn n : ℝ) / (kn : ℝ) - 1 / 4) +
         ((collatzDigramCount true false kn n : ℝ) / (kn : ℝ) - 1 / 4)) (1 / (kn : ℝ))
      have t2 := abs_add_le
        ((collatzDigramCount false true kn n : ℝ) / (kn : ℝ) - 1 / 4)
        ((collatzDigramCount true false kn n : ℝ) / (kn : ℝ) - 1 / 4)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (kn : ℝ))] at t1
      have ha1 := hall false true; have ha2 := hall true false
      dsimp only [ε'] at ha1 ha2 h1k
      linarith only [t1, t2, ha1, ha2, h1k]
  -- Bound each `Bad_k k` for `k ∈ Finset.Icc k_lo k_hi`:
  have hBadk_le : ∀ k ∈ Finset.Icc k_lo k_hi,
      ((Bad_k k).card : ℝ) / (N : ℝ) ≤ 16 / (ε' ^ 2 * (k_lo : ℝ)) + (N : ℝ) ^ (-(1 - c * Real.log 2)) := by
    intro k hk
    have hk_ge : k_lo ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ k_hi := (Finset.mem_Icc.mp hk).2
    have hter := probIcc_compParityVec_sub_ssrwProb_le (X := N) (k := k) hN1
      (fun w => ∃ a b : Bool, ε' < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|)
    have hprob_eq : ((Bad_k k).card : ℝ) / (N : ℝ) =
        probIcc N (fun n => ∃ a b : Bool, ε' < |(wordDigramCount a b (compParityVec k n) : ℝ) / (k : ℝ) - 1 / 4|) := by
      unfold probIcc; dsimp only [Bad_k]; unfold collatzDigramCount
      congr 1; norm_cast
    rw [hprob_eq]
    have hssrw_le : ssrwProb k (fun w => ∃ a b : Bool, ε' < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|) ≤
        16 / (ε' ^ 2 * (k_lo : ℝ)) := by
      have hke : 1 ≤ 2 * ε' * (k : ℝ) := by
        have h1 : 1 / ε' ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε'⌉₊ ≤ k by omega))
        have h2 := (div_le_iff₀ hε').mp h1
        linarith only [h2, mul_pos hε' (Nat.cast_pos.mpr (by omega : 0 < k))]
      have h4 := fun a b => ssrwProb_wordDigram_chebyshev (by omega : 2 ≤ k) a b hε' hke
      have hu : ssrwProb k (fun w => ∃ a b : Bool, ε' < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|) ≤
          ssrwProb k (fun w => ε' < |(wordDigramCount false false w : ℝ) / (k : ℝ) - 1 / 4|) +
          ssrwProb k (fun w => ε' < |(wordDigramCount false true w : ℝ) / (k : ℝ) - 1 / 4|) +
          ssrwProb k (fun w => ε' < |(wordDigramCount true false w : ℝ) / (k : ℝ) - 1 / 4|) +
          ssrwProb k (fun w => ε' < |(wordDigramCount true true w : ℝ) / (k : ℝ) - 1 / 4|) := by
        have hsub : ssrwProb k (fun w => ∃ a b : Bool, ε' < |(wordDigramCount a b w : ℝ) / (k : ℝ) - 1 / 4|) ≤
            ssrwProb k (fun w =>
              (ε' < |(wordDigramCount false false w : ℝ) / (k : ℝ) - 1 / 4| ∨
               ε' < |(wordDigramCount false true w : ℝ) / (k : ℝ) - 1 / 4|) ∨
              (ε' < |(wordDigramCount true false w : ℝ) / (k : ℝ) - 1 / 4| ∨
               ε' < |(wordDigramCount true true w : ℝ) / (k : ℝ) - 1 / 4|)) := by
          refine ssrwProb_mono k fun w ⟨a, b, hab⟩ => ?_
          cases a <;> cases b <;> tauto
        have u1 := ssrwProb_union_le k
          (fun w => ε' < |(wordDigramCount false false w : ℝ) / (k : ℝ) - 1 / 4| ∨
                    ε' < |(wordDigramCount false true w : ℝ) / (k : ℝ) - 1 / 4|)
          (fun w => ε' < |(wordDigramCount true false w : ℝ) / (k : ℝ) - 1 / 4| ∨
                    ε' < |(wordDigramCount true true w : ℝ) / (k : ℝ) - 1 / 4|)
        have u2 := ssrwProb_union_le k
          (fun w => ε' < |(wordDigramCount false false w : ℝ) / (k : ℝ) - 1 / 4|)
          (fun w => ε' < |(wordDigramCount false true w : ℝ) / (k : ℝ) - 1 / 4|)
        have u3 := ssrwProb_union_le k
          (fun w => ε' < |(wordDigramCount true false w : ℝ) / (k : ℝ) - 1 / 4|)
          (fun w => ε' < |(wordDigramCount true true w : ℝ) / (k : ℝ) - 1 / 4|)
        linarith only [hsub, u1, u2, u3]
      have hdiv_mono : 16 / (ε' ^ 2 * (k : ℝ)) ≤ 16 / (ε' ^ 2 * (k_lo : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_ge) (by positivity))
      have h4sum : 4 / (ε' ^ 2 * (k : ℝ)) + 4 / (ε' ^ 2 * (k : ℝ)) + 4 / (ε' ^ 2 * (k : ℝ)) +
          4 / (ε' ^ 2 * (k : ℝ)) = 16 / (ε' ^ 2 * (k : ℝ)) := by ring
      linarith only [hu, h4 false false, h4 false true, h4 true false, h4 true true, h4sum, hdiv_mono]
    have h2k_le : (2 : ℝ) ^ k / (N : ℝ) ≤ (N : ℝ) ^ (-(1 - c * Real.log 2)) := by
      have hkR : (k : ℝ) ≤ c * Real.log (N : ℝ) :=
        le_trans (by exact_mod_cast hk_le) (Nat.floor_le (by have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); positivity))
      have hpow : (2 : ℝ) ^ k ≤ Real.exp (c * Real.log 2 * Real.log (N : ℝ)) := by
        rw [show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
        exact Real.exp_le_exp.mpr (by nlinarith only [hkR, hlog2_pos])
      calc (2 : ℝ) ^ k / (N : ℝ)
          ≤ Real.exp (c * Real.log 2 * Real.log (N : ℝ)) / Real.exp (Real.log (N : ℝ)) := by
            rw [Real.exp_log hN_pos]; exact div_le_div_of_nonneg_right hpow hN_pos.le
        _ = (N : ℝ) ^ (-(1 - c * Real.log 2)) := by
            rw [← Real.exp_sub, Real.rpow_def_of_pos hN_pos]; congr 1; ring
    linarith only [(abs_le.mp hter).2, hssrw_le, h2k_le]
  -- Combine `Bad_lo` and `biUnion Bad_k`:
  have hcard_le : (Bad.card : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) + (N : ℝ) / (4 * (M : ℝ)) := by
    have hnat : Bad.card ≤ Bad_lo.card + ∑ k ∈ Finset.Icc k_lo k_hi, (Bad_k k).card :=
      le_trans (Finset.card_le_card hBad_sub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hR : (Bad.card : ℝ) ≤ (Bad_lo.card : ℝ) + ∑ k ∈ Finset.Icc k_lo k_hi, ((Bad_k k).card : ℝ) := by
      exact_mod_cast hnat
    have hlo : (Bad_lo.card : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) := by
      have hcard : Bad_lo.card = N / (2 * M) := by dsimp only [Bad_lo]; rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hcard, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (2 * M)
    have hhi : ∑ k ∈ Finset.Icc k_lo k_hi, ((Bad_k k).card : ℝ) ≤ (N : ℝ) / (4 * (M : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Icc k_lo k_hi, ((Bad_k k).card : ℝ) ≤
          (16 / (ε' ^ 2 * (k_lo : ℝ)) + (N : ℝ) ^ (-(1 - c * Real.log 2))) * (N : ℝ) := fun k hk =>
        (div_le_iff₀ hN_pos).mp (hBadk_le k hk)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have h1 := hN₁ N (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hcardR : ((Finset.Icc k_lo k_hi).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hIcc_card
      calc ∑ k ∈ Finset.Icc k_lo k_hi, ((Bad_k k).card : ℝ)
          ≤ ((Finset.Icc k_lo k_hi).card : ℝ) * ((16 / (ε' ^ 2 * (k_lo : ℝ)) + (N : ℝ) ^ (-(1 - c * Real.log 2))) * (N : ℝ)) := hsum
        _ ≤ (B : ℝ) * ((16 / (ε' ^ 2 * (k_lo : ℝ)) + (N : ℝ) ^ (-(1 - c * Real.log 2))) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = ((B : ℝ) * (16 / (ε' ^ 2 * (k_lo : ℝ)) + (N : ℝ) ^ (-(1 - c * Real.log 2)))) * (N : ℝ) := by ring
        _ ≤ (1 / (4 * (M : ℝ))) * (N : ℝ) := mul_le_mul_of_nonneg_right h1.le hN_pos.le
        _ = (N : ℝ) / (4 * (M : ℝ)) := by ring
    linarith only [hR, hlo, hhi]
  have hmulM : (M : ℝ) * (Bad.card : ℝ) ≤ (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcard_le hM_pos.le
    have h2 : (M : ℝ) * ((N : ℝ) / (2 * (M : ℝ)) + (N : ℝ) / (4 * (M : ℝ))) = (3 / 4 : ℝ) * (N : ℝ) := by
      field_simp [hM_pos.ne']; ring
    linarith only [h1, h2, hN_pos]
  exact_mod_cast hmulM

end ModTwoPowAndSharpTerras

/-! ### 4.3 Full `4.82×`-Past-Terras (`0 < c < 2 / log(4/3)`) Shifted-Window Parity-Word TV Coupling & Complete Laws on `[1, X]` -/

section PastTerrasShiftedWindowTransport

/-- Coordinate slice extracting the length-`d` shifted parity window starting at offset `s`
inside a length-`(s + 1 + d)` fair-coin vector. -/
def sliceCoins (s d : ℕ) (w : Fin (s + 1 + d) → Bool) : Fin d → Bool :=
  fun i => w ⟨s + i.val, by omega⟩

private theorem syracuseVals_take_eq_pr : ∀ {j N : ℕ}, j ≤ N → ∀ n : ℕ,
    (syracuseVals N n).take j = syracuseVals j n := by
  intro j; induction j with
  | zero => intro N _ n; simp [syracuseVals]
  | succ j ih =>
      intro N hle n
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [syracuseVals, List.take_succ_cons, ih (N := N') (by omega)]

private theorem syracuseExpSum_ge_idx_pr {N : ℕ} (hodd : Odd N) :
    ∀ j : ℕ, j ≤ syracuseExpSum j N := by
  intro j; induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
      have hlt : syracuseExpSum j N < syracuseExpSum (j + 1) N :=
        syracuseExpSum_strictMono_of_odd hodd (Nat.lt_succ_self j)
      omega

/-- Exact deterministic bridge identifying the shifted compressed Collatz parity word
`compParityVec d (compIter (s + 1) N)` on ANY odd integer `N` with the sliced fair-coin
image `sliceCoins s d (tupleToCoins (s + 1 + d) (syracuseVals (s + 1 + d) N))`! -/
theorem compParityVec_compIter_eq_sliceCoins_tupleToCoins {N s d : ℕ} (hodd : Odd N) :
    compParityVec d (compIter (s + 1) N) =
      sliceCoins s d (tupleToCoins (s + 1 + d) (syracuseVals (s + 1 + d) N)) := by
  funext i
  unfold compParityVec sliceCoins tupleToCoins
  dsimp only
  rw [← compIter_add, add_comm i.val (s + 1), show s + 1 + i.val = s + i.val + 1 by omega]
  have hiff : (compIter (s + i.val + 1) N % 2 = 1) ↔
      ∃ j ∈ Finset.Icc 1 (s + 1 + d), ((syracuseVals (s + 1 + d) N).take j).sum = s + i.val + 1 := by
    rw [← Nat.odd_iff, ← syrHitsHeight_iff_odd_compIter hodd (by omega)]
    unfold syrHitsHeight
    constructor
    · rintro ⟨j, hj1, hjEq⟩
      have hj_le : j ≤ s + 1 + d := by
        have hge := syracuseExpSum_ge_idx_pr hodd j
        have hi := i.isLt; omega
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, ?_⟩
      rw [syracuseVals_take_eq_pr hj_le, syracuseVals_sum_eq_expSum, hjEq]
    · rintro ⟨j, hjMem, hjEq⟩
      rcases Finset.mem_Icc.mp hjMem with ⟨hj1, hj_le⟩
      rw [syracuseVals_take_eq_pr hj_le, syracuseVals_sum_eq_expSum] at hjEq
      exact ⟨j, hj1, hjEq⟩
  exact decide_eq_decide.mpr hiff

/-- Exact uniform coordinate-slice invariance: projecting `s + 1 + d` fair coins onto the
length-`d` shifted slice `sliceCoins s d` preserves `ssrwProb` EXACTLY! -/
theorem ssrwProb_sliceCoins (s d : ℕ) (Q : (Fin d → Bool) → Prop) :
    ssrwProb (s + 1 + d) (fun w => Q (sliceCoins s d w)) = ssrwProb d Q := by
  classical
  rw [ssrwProb_eq_card_div_pr, ssrwProb_eq_card_div_pr]
  let enc : (Fin (s + 1 + d) → Bool) → (Fin d → Bool) × (Fin (s + 1) → Bool) :=
    fun w => (sliceCoins s d w, fun j : Fin (s + 1) =>
      if h : j.val < s then w ⟨j.val, by omega⟩ else w ⟨s + d, by omega⟩)
  let dec : (Fin d → Bool) × (Fin (s + 1) → Bool) → (Fin (s + 1 + d) → Bool) :=
    fun p i =>
      if h1 : i.val < s then p.2 ⟨i.val, by omega⟩
      else if h2 : i.val < s + d then p.1 ⟨i.val - s, by omega⟩
      else p.2 ⟨s, by omega⟩
  have hleft : ∀ w, dec (enc w) = w := by
    intro w; funext i; dsimp only [dec, enc, sliceCoins]
    by_cases h1 : i.val < s
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < s + d
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hnot : ¬ (s < s) := Nat.lt_irrefl s
        simp only [h1, h2, hnot, ↓reduceDIte]
        congr 1; ext; dsimp; have := i.isLt; omega
  have hright : ∀ p, enc (dec p) = p := by
    intro p; rcases p with ⟨u, v⟩
    ext i
    · dsimp only [enc, dec, sliceCoins]
      have h1 : ¬ (s + i.val < s) := by omega
      have h2 : s + i.val < s + d := by have := i.isLt; omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    · dsimp only [enc, dec]
      by_cases hj : i.val < s
      · simp only [hj, ↓reduceDIte]
      · have h1 : ¬ (s + d < s) := by omega
        have h2 : ¬ (s + d < s + d) := Nat.lt_irrefl _
        simp only [hj, h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; have := i.isLt; omega
  have hcard : ((Finset.univ : Finset (Fin (s + 1 + d) → Bool)).filter (fun w => Q (sliceCoins s d w))).card =
      ((Finset.univ : Finset (Fin d → Bool)).filter Q).card * 2 ^ (s + 1) := by
    have hbij : ((Finset.univ : Finset (Fin (s + 1 + d) → Bool)).filter (fun w => Q (sliceCoins s d w))).card =
        (((Finset.univ : Finset (Fin d → Bool)).filter Q) ×ˢ
          (Finset.univ : Finset (Fin (s + 1) → Bool))).card := by
      refine Finset.card_bij (fun w _ => enc w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩,
          Finset.mem_univ _⟩
      · intro w₁ _ w₂ _ hEq
        have := congrArg dec hEq; rwa [hleft, hleft] at this
      · intro p hp
        refine ⟨dec p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hright p⟩
        have heq : sliceCoins s d (dec p) = p.1 := congrArg Prod.fst (hright p)
        rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ (s + 1 + d) = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ d from pow_add 2 (s + 1) d]
  have h2ne : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
  field_simp [h2ne]

-- Private copies of standard scale/shell arithmetic helpers for self-contained `4.82×`-past-Terras transfer:

private theorem exp_neg_le_factorial_div_pow_pr (A : ℕ) {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Real.exp (-(α * u)) ≤ ((A.factorial : ℝ) / α ^ A) * u ^ (-(A : ℝ)) := by
  have hy_pos : 0 < α * u := mul_pos hα hu
  have hsum := Real.sum_le_exp_of_nonneg hy_pos.le (A + 1)
  have hterm : (α * u) ^ A / (A.factorial : ℝ) ≤ Real.exp (α * u) :=
    le_trans (Finset.single_le_sum (f := fun i => (α * u) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hy_pos.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self A))) hsum
  have hfact_pos : (0 : ℝ) < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have hpow_pos : (0 : ℝ) < (α * u) ^ A := pow_pos hy_pos A
  rw [Real.exp_neg, Real.rpow_neg hu.le, Real.rpow_natCast]
  have hinv : (Real.exp (α * u))⁻¹ ≤ (A.factorial : ℝ) / (α * u) ^ A := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpow_pos]
    have := (div_le_iff₀ hfact_pos).mp hterm; linarith
  calc (Real.exp (α * u))⁻¹ ≤ (A.factorial : ℝ) / (α * u) ^ A := hinv
    _ = ((A.factorial : ℝ) / α ^ A) * (u ^ A)⁻¹ := by
        rw [mul_pow]; field_simp [(pow_pos hα A).ne', (pow_pos hu A).ne']

private theorem log_le_four_rpow_quarter_pr {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
  rw [Real.log_rpow hu] at h1; linarith

private theorem exists_log_scale_threshold_pr (A : ℕ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (L₀ : ℝ) :
    ∃ U₀ : ℝ, 1000 ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u →
        L₀ ≤ δ * u ∧ 1000 ≤ δ * u ∧
        (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤ δ * u) ∧
        D * Real.sqrt (u * Real.log u) ≤ δ * u ∧
        Real.log 2 ≤ δ * u := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let B1 : ℝ := max (L₀ / δ) (1000 / δ)
  let B2 : ℝ := max ((4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ)) ((2 * D / δ) ^ (8 : ℕ))
  let U₀ : ℝ := max (max B1 B2) 1000
  refine ⟨U₀, le_max_right _ _, fun u hu => ?_⟩
  have hu_1000 : 1000 ≤ u := le_trans (le_max_right _ _) hu
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hB1 : B1 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
  have hB2 : B2 ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu)
  have hL0 : L₀ ≤ δ * u := by have h := (div_le_iff₀ hδ).mp (le_trans (le_max_left _ _) hB1); linarith only [h]
  have h1000 : 1000 ≤ δ * u := by have h := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hB1); linarith only [h]
  have hlog2_small : Real.log 2 ≤ δ * u := by linarith only [hlog2_le1, h1000]
  have hlog_u_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_pr hu_pos
  have hK_bound : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) ≤ δ * u := by
    have hfl : (⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ : ℝ) ≤
        ((A : ℝ) + 1) * Real.log u / Real.log 2 := Nat.floor_le (by have := Real.log_nonneg hu_ge1; positivity)
    have h1 : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ)) * Real.log 2 ≤
        ((A : ℝ) + 1) * Real.log u + Real.log 2 := by
      push_cast; rw [add_mul, one_mul]
      have hmul := (mul_le_mul_iff_of_pos_right hlog2_pos).mpr hfl
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul; linarith only [hmul]
    have hU2 : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ u := le_trans (le_max_left _ _) hB2
    have hroot : 4 * ((A : ℝ) + 2) / δ ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num; exact hU2
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu14_ge2 : (2 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num; linarith only [hu_1000]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have h34_ge : 2 * u ^ (1 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      have hpow : u ^ (3 / 4 : ℝ) = u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
      rw [hpow]; have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ); nlinarith only [hu14_ge2, hpos14]
    have hu_split : u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) = u := by rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (4 * ((A : ℝ) + 2) / δ) * (2 * u ^ (1 / 4 : ℝ)) ≤ u :=
      le_trans (mul_le_mul hroot h34_ge (by positivity) (by positivity)) hu_split.le
    have hmul_δ := mul_le_mul_of_nonneg_left hprod hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hmul_δ
    have h2 : ((A : ℝ) + 1) * Real.log u ≤ (δ / 2) * u := by
      have h3 := mul_le_mul_of_nonneg_left hlog_u_le (show 0 ≤ (A : ℝ) + 1 by positivity)
      have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ)
      nlinarith only [h3, hmul_δ, hpos14]
    linarith only [h1, h2, hlog2_le1, h1000]
  have hDA_bound : D * Real.sqrt (u * Real.log u) ≤ δ * u := by
    have hU3 : (2 * D / δ) ^ (8 : ℕ) ≤ u := le_trans (le_max_right _ _) hB2
    have hroot : 2 * D / δ ≤ u ^ (1 / 8 : ℝ) := by
      have hpow : (2 * D / δ) ^ (8 : ℕ) ≤ (u ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hu_pos.le]; norm_num; exact hU3
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu_mul : u * u ^ (1 / 4 : ℝ) = u ^ (5 / 4 : ℝ) := by
      calc u * u ^ (1 / 4 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hu_pos 1 (1 / 4)).symm
        _ = u ^ (5 / 4 : ℝ) := by norm_num
    have hsq : u * Real.log u ≤ (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
      calc u * Real.log u ≤ u * (4 * u ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_u_le hu_pos.le
        _ = 4 * u ^ (5 / 4 : ℝ) := by linarith only [hu_mul]
        _ = (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (u ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]; norm_num
    have hsqrt_le : Real.sqrt (u * Real.log u) ≤ 2 * u ^ (5 / 8 : ℝ) :=
      le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
    have h58_le : u ^ (5 / 8 : ℝ) ≤ u ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
    have hu_split : u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ) = u := by rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (2 * D / δ) * u ^ (5 / 8 : ℝ) ≤ u :=
      le_trans (mul_le_mul hroot h58_le (by positivity) (by positivity)) hu_split.le
    have hmul_δ := mul_le_mul_of_nonneg_left hprod hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hmul_δ
    have hmul_D := mul_le_mul_of_nonneg_left hsqrt_le hD.le
    linarith only [hmul_δ, hmul_D]
  exact ⟨hL0, h1000, hK_bound, hDA_bound, hlog2_small⟩

private theorem three_pow_le_exp_tenth_log_pr {Y m' : ℕ} {ρ : ℝ}
    (hlogY : 1000 ≤ Real.log (Y : ℝ))
    (hm' : m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊) :
    8 * 3 ^ m' ≤ Y ∧ m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by
    by_contra hle
    have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
    subst hY0; norm_num at hlogY
  have hm'_le_fl : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
    refine le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
    have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
    nlinarith
  have hm'_le_sqrt : (m' : ℝ) ≤ Real.sqrt (Real.log (Y : ℝ)) :=
    le_trans (Nat.cast_le.mpr hm'_le_fl) (Nat.floor_le (Real.sqrt_nonneg _))
  have hlog3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hsqrt_le : Real.sqrt (Real.log (Y : ℝ)) ≤ Real.log (Y : ℝ) / 30 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hm'log3 : (m' : ℝ) * Real.log 3 ≤ (1 / 10 : ℝ) * Real.log (Y : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have := mul_le_mul hm'_le_sqrt hlog3 hnn (Real.sqrt_nonneg _); linarith
  have hle_exp : ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) := by
    rw [show ((3 ^ m' : ℕ) : ℝ) = Real.exp ((m' : ℝ) * Real.log 3) by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
    exact Real.exp_le_exp.mpr hm'log3
  have h8Y : 8 * 3 ^ m' ≤ Y := by
    have hlog8 : Real.log 8 ≤ 8 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
    have hexp := Real.exp_le_exp.mpr (show Real.log 8 + (1 / 10 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hY_posR] at hexp
    have h8_le : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hle_exp (by norm_num)) hexp
    exact_mod_cast h8_le
  exact ⟨h8Y, hm'_le_fl⟩

private theorem syrSumExp_indicator_const_pr (m : ℕ) (E : ℕ → Prop) [DecidablePred E] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun S => if E S then c else 0) = c * syrSumLaw m E := by
  have htrunc : ∀ L : ℕ,
      syrSumExpTrunc m (fun S => if E S then c else 0) L = c * syrSumLawTrunc m E L := by
    intro L; unfold syrSumExpTrunc syrSumLawTrunc
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hE : E S
    · simp only [hE, ↓reduceIte, mul_comm]
    · simp only [hE, ↓reduceIte, mul_zero]
  have hv1 : ∀ S : ℕ, (if E S then c else 0) ≤ 1 := fun S => by split_ifs <;> linarith
  apply le_antisymm
  · unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; rw [htrunc L]
    exact mul_le_mul_of_nonneg_left (le_csSup (syrSumLawTrunc_bddAbove m E) ⟨L, rfl⟩) hc0
  · by_cases hc_eq : c = 0
    · subst hc_eq; rw [zero_mul]; exact syrSumExp_nonneg m (fun S => by split_ifs <;> norm_num) hv1
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      rw [← le_div_iff₀' hc_pos]; unfold syrSumLaw
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; rw [le_div_iff₀' hc_pos, ← htrunc L]
      exact syrSumExpTrunc_le_syrSumExp m hv1 L

private theorem syrSumLaw_not_abs_le_chernoff_pr {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw m (fun S => ¬ (|(S : ℝ) - 2 * (m : ℝ)| ≤ lam)) ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (m : ℝ)))) + Real.exp (-(lam / 6))) := by
  set M_cut : ℕ := ⌊2 * (m : ℝ) + lam⌋₊ + 1
  have hM_gt : 2 * (m : ℝ) + lam < (M_cut : ℝ) := by dsimp only [M_cut]; push_cast; exact Nat.lt_floor_add_one _
  have hch := syrSumProb_two_sided_chernoff (M := M_cut) hm hlam hM_gt
  have hgood_ge :
      ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) := by
    have htr : syrSumLawTrunc m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) M_cut ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) :=
      le_csSup (syrSumLawTrunc_bddAbove m _) ⟨M_cut, rfl⟩
    have heq : ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S =
        syrSumLawTrunc m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) M_cut := by
      unfold syrSumLawTrunc
      exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
    linarith only [htr, heq]
  have hcompl := syrSumLaw_add_compl m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam)
  linarith

private theorem probDyadicOddMod3_zero_of_forall_pr {Y m' : ℕ} {Z' : ZMod (3 ^ m')} {P : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 Y m' Z', ¬ P N) : probDyadicOddMod3 Y m' Z' P = 0 := by
  rw [probDyadicOddMod3_congr Y m' Z' (F := fun _ => False) fun N hN => by simp [h N hN]]
  unfold probDyadicOddMod3; simp

private theorem probDyadicOddMod3_symm_diff_le_pr (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀))
    {E₁ E₂ Bad : ℕ → Prop}
    (hagree : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, ¬ Bad N → (E₁ N ↔ E₂ N)) :
    |probDyadicOddMod3 X m₀ Z₀ E₁ - probDyadicOddMod3 X m₀ Z₀ E₂| ≤
      probDyadicOddMod3 X m₀ Z₀ Bad := by
  classical
  have hdir : ∀ F₁ F₂ : ℕ → Prop,
      (∀ N ∈ dyadicOddMod3 X m₀ Z₀, F₁ N → F₂ N ∨ Bad N) →
      probDyadicOddMod3 X m₀ Z₀ F₁ ≤ probDyadicOddMod3 X m₀ Z₀ F₂ + probDyadicOddMod3 X m₀ Z₀ Bad := by
    intro F₁ F₂ himp; unfold probDyadicOddMod3; rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : (dyadicOddMod3 X m₀ Z₀).filter F₁ ⊆
        (dyadicOddMod3 X m₀ Z₀).filter F₂ ∪ (dyadicOddMod3 X m₀ Z₀).filter Bad := by
      intro N hN; simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      rcases himp N hN.1 hN.2 with h2 | hb
      · exact Or.inl ⟨hN.1, h2⟩
      · exact Or.inr ⟨hN.1, hb⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 := hdir E₁ E₂ fun N hN h1 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mp h1)
  have h2 := hdir E₂ E₁ fun N hN h2 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mpr h2)
  rw [abs_le]; constructor <;> linarith

private theorem compIter_two_pow_mul_pr (v N : ℕ) : compIter v (2 ^ v * N) = N := by
  induction v with
  | zero => simp [compIter_zero]
  | succ v ih =>
      rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega),
        Nat.mul_div_right _ (by decide)]
      exact ih

private theorem twoVal_two_pow_mul_odd_pr {M : ℕ} (hModd : Odd M) (v : ℕ) :
    twoVal (2 ^ v * M) = v := by
  induction v with
  | zero => rw [pow_zero, one_mul]; exact twoVal_odd (Nat.odd_iff.mp hModd)
  | succ v ih =>
      have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
      have hne : 2 * (2 ^ v * M) ≠ 0 := by positivity
      rw [pow_succ', mul_assoc, twoVal_even hne (by omega), Nat.mul_div_right _ (by decide), ih]

private theorem probIcc_sub_le_of_oddIcc_pow_two_pr {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) - p| ≤ ε) :
    |probIcc X P - p| ≤ ε + 1 / (2 : ℝ) ^ K := by
  classical
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun M : ℕ => 2 ^ v * M) ↑(oddIcc (X / 2 ^ v)) := by
    intro v M₁ _ M₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hEq
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n; constructor
    · intro hn; rcases Finset.mem_image.mp hn with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMIcc, hModd⟩
      rcases Finset.mem_Icc.mp hMIcc with ⟨hM1, hMle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hprod_le : 2 ^ v * M ≤ X := le_trans (Nat.mul_le_mul_left (2 ^ v) hMle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le⟩, twoVal_two_pow_mul_odd_pr hModd v⟩
    · rintro ⟨hnIcc, htv⟩; rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      refine Finset.mem_image.mpr ⟨stripTwos n, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos hn1, ?_⟩,
          Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), mul_comm, ← htv, twoVal_mul_stripTwos]; exact hnX
      · rw [← htv, twoVal_mul_stripTwos]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]; intro n hhi hbi
    have hge : K ≤ twoVal n := (Finset.mem_filter.mp hhi).2
    rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hnv⟩
    have hlt : v < K := Finset.mem_range.mp hv
    have heq : twoVal n = v := ((hS_v_mem v n).mp hnv).2; omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n hn₁ hn₂
    exact hne (((hS_v_mem v₁ n).mp hn₁).2.symm.trans ((hS_v_mem v₂ n).mp hn₂).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v => Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, ((S_v v).filter P).card = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
    intro v
    have hfilt : (S_v v).filter P = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      exact ⟨fun ⟨⟨M, hM, hEq⟩, hp⟩ => ⟨M, ⟨hM, hEq ▸ hp⟩, hEq⟩, fun ⟨M, ⟨hM, hp⟩, hEq⟩ => ⟨⟨M, hM, hEq⟩, hEq ▸ hp⟩⟩
    rw [hfilt]; exact Finset.card_image_of_injOn ((hinj v).mono fun M hM => (Finset.mem_filter.mp hM).1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
            rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
            congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((S_hi.filter P).card : ℝ) +
        ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) := by
    have hpartP : (Finset.Icc 1 X).filter P =
        S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) :=
      fun _ hv₁ _ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
      calc ((Finset.Icc 1 X).filter P).card
          = (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((S_v v).filter P).card := by
              rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
        _ = (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn; simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hn
      have hdvd : 2 ^ K ∣ n := ⟨2 ^ (twoVal n - K) * stripTwos n, by
        calc n = 2 ^ twoVal n * stripTwos n := (twoVal_mul_stripTwos n).symm
          _ = 2 ^ (K + (twoVal n - K)) * stripTwos n := by rw [show K + (twoVal n - K) = twoVal n by omega]
          _ = 2 ^ K * (2 ^ (twoVal n - K) * stripTwos n) := by rw [pow_add, mul_assoc]⟩
      rcases hdvd with ⟨q, rfl⟩
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨q, ⟨Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hn.1.1),
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos K)).mpr (by rw [mul_comm]; exact hn.1.2)⟩, rfl⟩
    have hcard_le : S_hi.card ≤ X / 2 ^ K :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ hcard_le) (Nat.div_mul_le_self X (2 ^ K))
  have hprob_eq : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := rfl
  rw [hprob_eq]
  have hnum_diff : |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
    have hshell_diff : ∀ v ∈ Finset.range K,
        |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤ ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      intro v hv; have hvK : v < K := Finset.mem_range.mp hv
      by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
      · have hflt0 : ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_filter_le _ _)
        simp [h0, hflt0]
      · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells v hvK; unfold probOddIcc at hsh
        have hrew : (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) - p =
          ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ)) / ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hc_pos.ne']
        rwa [hrew, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos] at hsh
    have hhi_diff : |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      have h1 : ((S_hi.filter P).card : ℝ) ≤ (S_hi.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have h2 : (0 : ℝ) ≤ ((S_hi.filter P).card : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith
    have hdecomp : (((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ) =
        (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    calc _ ≤ |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| +
            ∑ v ∈ Finset.range K,
              |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| :=
          le_trans (abs_add_le _ _) (add_le_add_right (Finset.abs_sum_le_sum_abs _ (Finset.range K)) _)
      _ ≤ (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ε * ((oddIcc (X / 2 ^ v)).card : ℝ) :=
          add_le_add hhi_diff (Finset.sum_le_sum hshell_diff)
      _ = (S_hi.card : ℝ) + ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
          have hsum_le : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
            have : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _; linarith
          nlinarith
  have hrew : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p =
      ((((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by field_simp [hX_pos.ne']
  rw [hrew, abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]
  have h1 : (ε + 1 / (2 : ℝ) ^ K) * (X : ℝ) = ε * (X : ℝ) + (X : ℝ) / (2 : ℝ) ^ K := by ring
  rw [h1]; linarith

/-- **Theorem 4.5 (`compParityVec_shifted_tv_past_terras`) — Master `4.82×`-Past-Terras Total-Variation
Coupling for Shifted Parity Words on ALL `[1, X]`**:
For EVERY `A ≥ 1` and EVERY `0 < c < 2 / log(4/3)` (extending `4.82×` past Terras's `1 / log 2` barrier!),
there exists a uniform constant `K > 0` (independent of `X`, `d`, and `Q`) such that for ALL `X ≥ 2`,
ALL window lengths `d ≤ ⌊((1 - (c / 2) * log(4/3)) / 200) * log X / log 2⌋₊`, and EVERY parity-word
predicate `Q : (Fin d → Bool) → Prop`:
`|probIcc X (fun n => Q (compParityVec d (compIter ⌊c * log X⌋₊ n))) - ssrwProb d Q| ≤ K * (log X)^(-A)`! -/
theorem compParityVec_shifted_tv_past_terras (A : ℕ) (hA : 1 ≤ A)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X d : ℕ}, 2 ≤ X →
        d ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        ∀ Q : (Fin d → Bool) → Prop,
          |probIcc X (fun n => Q (compParityVec d (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) -
            ssrwProb d Q| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  classical
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hc_half_lt : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by
    have h1 := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
  set δ_gap : ℝ := (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 5
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hδ_le_fifth : δ_gap ≤ 1 / 5 := by dsimp only [δ_gap]; nlinarith [mul_pos hc0 hlog43_pos]
  set δ_syr : ℝ := min (c / 10) (δ_gap / (20 * Real.log 2))
  have hδsyr_pos : 0 < δ_syr := lt_min (by linarith) (by positivity)
  have hδsyr_c : δ_syr ≤ c / 10 := min_le_left _ _
  have hδsyr_gap : δ_syr * (20 * Real.log 2) ≤ δ_gap := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set c_syr : ℝ := c / 2 - δ_syr
  have hcsyr_pos : 0 < c_syr := by dsimp only [c_syr]; linarith
  set ρ : ℝ := min (c_syr / 2) ((2 / 5 : ℝ) * tvBeta)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  have hρc : ρ ≤ c_syr / 2 := min_le_left _ _
  obtain ⟨D_A, L_0, C_dyn, hD_pos, hL0_400, hCdyn_pos, htrans⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  set δ_small : ℝ := min δ_gap (δ_syr / 4)
  have hδsm_pos : 0 < δ_small := lt_min hδ_pos (by linarith)
  obtain ⟨U₀_base, hU₀b_1000, hthresh⟩ := exists_log_scale_threshold_pr A hD_pos hδsm_pos L_0
  let U₀ : ℝ := max U₀_base (max (100 / δ_syr) (100 / c_syr))
  have hU₀_1000 : 1000 ≤ U₀ := le_trans hU₀b_1000 (le_max_left _ _)
  set α_ch : ℝ := min (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)
  have hαch_pos : 0 < α_ch := lt_min (by positivity) (by linarith)
  let C_term : ℝ := 34 * ((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))
  let C_ch : ℝ := 8 * ((A.factorial : ℝ) / α_ch ^ A)
  let C_main : ℝ := 2 * C_dyn * δ_gap ^ (-(A : ℝ)) + C_term + C_ch + 16
  let K : ℝ := max C_main (U₀ ^ (A : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X d} hX2 hd_le Q => ?_⟩
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set pQ : ℝ := ssrwProb d Q
  have hpQ0 : 0 ≤ pQ := ssrwProb_nonneg d Q
  have hpQ1 : pQ ≤ 1 := ssrwProb_le_one d Q
  by_cases hu_big : U₀ ≤ u
  · have hu_base : U₀_base ≤ u := le_trans (le_max_left _ _) hu_big
    obtain ⟨hL_sm_L0, hL_sm_1000, hK_sh_log2_sm, hDA_sm, hlog2_sm⟩ := hthresh u hu_base
    have hu_1000 : 1000 ≤ u := le_trans hU₀_1000 hu_big
    have hu_ge1 : 1 ≤ u := by linarith
    have hδsm_le_gap : δ_small ≤ δ_gap := min_le_left _ _
    have hδsm_le_syr : δ_small ≤ δ_syr / 4 := min_le_right _ _
    have hδsyr_u_100 : 100 ≤ δ_syr * u := by
      have h1 : 100 / δ_syr ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hδsyr_pos).mp h1]
    have hcsyr_u_100 : 100 ≤ c_syr * u := by
      have h1 : 100 / c_syr ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hcsyr_pos).mp h1]
    set L_cur : ℝ := δ_gap * u
    have hLcur_ge_sm : δ_small * u ≤ L_cur := mul_le_mul_of_nonneg_right hδsm_le_gap hu_pos.le
    have hLcur_L0 : L_0 ≤ L_cur := le_trans hL_sm_L0 hLcur_ge_sm
    have hLcur_1000 : 1000 ≤ L_cur := le_trans hL_sm_1000 hLcur_ge_sm
    have hd_log2 : (d : ℝ) * Real.log 2 ≤ (1 / 40 : ℝ) * L_cur := by
      have h1 : (d : ℝ) ≤ ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u / Real.log 2 :=
        le_trans (Nat.cast_le.mpr hd_le) (Nat.floor_le (by positivity))
      have h2 := (le_div_iff₀ hlog2_pos).mp h1
      have h3 : ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u = (1 / 40 : ℝ) * L_cur := by
        dsimp only [L_cur, δ_gap]; ring
      linarith only [h2, h3]
    set k_X : ℕ := ⌊c * u⌋₊
    set m_syr : ℕ := ⌊c_syr * u⌋₊
    have hm_syr_ge1 : 1 ≤ m_syr := by
      have hfl := Nat.lt_floor_add_one (c_syr * u)
      have : (1 : ℝ) ≤ (m_syr : ℝ) := by linarith
      exact_mod_cast this
    have hm_syr_le : (m_syr : ℝ) ≤ c_syr * u := Nat.floor_le (by positivity)
    have hm_syr_ge_half : (c_syr / 2) * u ≤ (m_syr : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c_syr * u); linarith
    set K_sh : ℕ := ⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1
    have hKsh_log2_gap : (K_sh : ℝ) * Real.log 2 ≤ δ_gap * u := le_trans hK_sh_log2_sm hLcur_ge_sm
    have hKsh_le_syr : (K_sh : ℝ) ≤ (δ_syr / 2) * u := by
      have h1 : (K_sh : ℝ) * Real.log 2 ≤ (δ_syr / 4) * u :=
        le_trans hK_sh_log2_sm (mul_le_mul_of_nonneg_right hδsm_le_syr hu_pos.le)
      nlinarith
    have h2Ksh_ge_uA : u ^ (A : ℝ) ≤ (2 : ℝ) ^ K_sh := by
      have hfl_lt : ((A : ℝ) + 1) * Real.log u / Real.log 2 < (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; exact Nat.lt_floor_add_one _
      have hexp := Real.exp_le_exp.mpr ((div_lt_iff₀ hlog2_pos).mp hfl_lt).le
      rw [mul_comm ((A : ℝ) + 1), ← Real.rpow_def_of_pos hu_pos] at hexp
      have hrhs : Real.exp ((K_sh : ℝ) * Real.log 2) = (2 : ℝ) ^ K_sh := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [hrhs] at hexp
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)) hexp
    let W : ℕ → Prop := fun S => |(S : ℝ) - 2 * (m_syr : ℝ)| ≤ δ_syr * u
    have hW_tail : syrSumLaw m_syr (fun S => ¬ W S) ≤ 4 * Real.exp (-(α_ch * u)) := by
      have hch := syrSumLaw_not_abs_le_chernoff_pr hm_syr_ge1 (lam := δ_syr * u) (by positivity)
      have h1 : α_ch * u ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) := by
        have hm_posR : (0 : ℝ) < (m_syr : ℝ) := Nat.cast_pos.mpr hm_syr_ge1
        have hstep1 := mul_le_mul_of_nonneg_right (min_le_left (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)) hu_pos.le
        have hstep2 : (δ_syr ^ 2 / (12 * c_syr)) * u = (δ_syr * u) ^ 2 / (12 * (c_syr * u)) := by
          field_simp [hcsyr_pos.ne', hu_pos.ne']
        have hstep3 : (δ_syr * u) ^ 2 / (12 * (c_syr * u)) ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hm_syr_le])
        linarith only [hstep1, hstep2, hstep3]
      have h2 : α_ch * u ≤ (δ_syr * u) / 6 := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)) hu_pos.le
        linarith only [h]
      have he1 := Real.exp_le_exp.mpr (show -((δ_syr * u) ^ 2 / (12 * (m_syr : ℝ))) ≤ -(α_ch * u) by linarith only [h1])
      have he2 := Real.exp_le_exp.mpr (show -((δ_syr * u) / 6) ≤ -(α_ch * u) by linarith only [h2])
      linarith only [hch, he1, he2]
    set ε_term : ℝ := 34 * Real.exp (-((1 / 100 : ℝ) * L_cur))
    have hε_nn : 0 ≤ ε_term := by positivity
    set ε_dyad : ℝ := 2 * C_dyn * L_cur ^ (-(A : ℝ)) + ε_term + 2 * syrSumLaw m_syr (fun S => ¬ W S)
    have hε_dyad_nn : 0 ≤ ε_dyad := by
      dsimp only [ε_dyad]; have := syrSumLaw_nonneg m_syr (fun S => ¬ W S); positivity
    have hLcur_le_fifth : L_cur ≤ (1 / 5 : ℝ) * u := mul_le_mul_of_nonneg_right hδ_le_fifth hu_pos.le
    have hlog2_le_Lcur : Real.log 2 ≤ L_cur := le_trans hlog2_sm hLcur_ge_sm
    have hc_ge_syr : δ_syr * u ≤ (c / 10) * u := mul_le_mul_of_nonneg_right hδsyr_c hu_pos.le
    have hv_shells : ∀ v < K_sh,
        |probOddIcc (X / 2 ^ v) (fun N => Q (compParityVec d (compIter k_X (2 ^ v * N)))) - pQ| ≤
          ε_dyad + 8 * u ^ (-(A : ℝ)) := by
      intro v hv
      have hv_le_kX : v ≤ k_X := by
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr hv.le) hKsh_le_syr
        have hkX_gt : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hle_R : (v : ℝ) ≤ (k_X : ℝ) := by linarith only [hv_le, hkX_gt, hc_ge_syr, hδsyr_u_100]
        exact_mod_cast hle_R
      set k' : ℕ := k_X - v
      have hrewrite_pred : ∀ N : ℕ, compIter k_X (2 ^ v * N) = compIter k' N := fun N => by
        rw [← Nat.sub_add_cancel hv_le_kX, compIter_add, compIter_two_pow_mul_pr]
      simp only [hrewrite_pred]
      set X_v : ℕ := X / 2 ^ v
      have hv_log2 : (v : ℝ) * Real.log 2 ≤ L_cur :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hlog2_pos.le) hKsh_log2_gap
      have h2v_le_X : 2 * 2 ^ v ≤ X := by
        have h1 : Real.log (2 * (2 : ℝ) ^ v) ≤ u := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          linarith only [hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2; exact_mod_cast h2
      have hXv_pos : 1 ≤ X_v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by omega)
      have hXv_posR : (0 : ℝ) < (X_v : ℝ) := Nat.cast_pos.mpr hXv_pos
      have hcsyr_u_eq : 2 * c_syr * u = c * u - 2 * δ_syr * u := by dsimp only [c_syr]; ring
      have hW_rem_bounds : ∀ S : ℕ, W S →
          1 ≤ k' - S ∧ ((k' - S + d : ℕ) : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * L_cur := by
        intro S hWS
        have hS_hi : (S : ℝ) ≤ 2 * (m_syr : ℝ) + δ_syr * u := by linarith only [(abs_le.mp hWS).2]
        have hS_lo : 2 * (m_syr : ℝ) - δ_syr * u ≤ (S : ℝ) := by linarith only [(abs_le.mp hWS).1]
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr hv.le) hKsh_le_syr
        have hkX_lo : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hkX_hi : (k_X : ℝ) ≤ c * u := Nat.floor_le (by positivity)
        have hm_lo : c_syr * u - 1 < (m_syr : ℝ) := Nat.sub_one_lt_floor (c_syr * u)
        have hk'_eq : (k' : ℝ) = (k_X : ℝ) - (v : ℝ) := Nat.cast_sub hv_le_kX
        have hk'_lo : (c - δ_syr / 2) * u - 1 ≤ (k' : ℝ) := by linarith only [hk'_eq, hkX_lo, hv_le]
        have hS_lt_k' : S + 1 ≤ k' := by
          have h1 : (S : ℝ) + 1 ≤ (k' : ℝ) := by linarith only [hS_hi, hm_syr_le, hcsyr_u_eq, hk'_lo, hδsyr_u_100]
          exact_mod_cast h1
        have hrem_hi : ((k' - S : ℕ) : ℝ) ≤ 3 * δ_syr * u + 3 := by
          have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
          have h1 : (k' : ℝ) ≤ c * u := by linarith only [hk'_eq, hkX_hi, hv_nn]
          have h2 : ((k' - S : ℕ) : ℝ) + (S : ℝ) = (k' : ℝ) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : S ≤ k')]
          linarith only [h1, h2, hS_lo, hm_lo, hcsyr_u_eq]
        refine ⟨by omega, ?_⟩
        rw [Nat.cast_add, add_mul]
        have hmul : ((k' - S : ℕ) : ℝ) * Real.log 2 ≤ (3 * δ_syr * u + 3) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hrem_hi hlog2_pos.le
        have h320 : 3 * δ_syr * Real.log 2 ≤ (3 / 20 : ℝ) * δ_gap := by linarith only [hδsyr_gap]
        have h320u : 3 * δ_syr * u * Real.log 2 ≤ (3 / 20 : ℝ) * L_cur := by
          have h := mul_le_mul_of_nonneg_right h320 hu_pos.le
          dsimp only [L_cur]; linarith only [h]
        linarith only [hmul, h320u, hd_log2, hlog2_le1, hLcur_1000]
      let G : ℕ → ℕ → Prop := fun S N' => W S ∧ Q (compParityVec d (compIter (k' - S) N'))
      let v_fn : ℕ → ℝ := fun S => if W S then pQ else 0
      have hterm_G : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) → Real.log (Y : ℝ) ≤ u →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (G S) - v_fn S| ≤ ε_term := by
        intro Y m' Z' S hLY _ hm'
        by_cases hWS : W S
        · have hlogY_1000 : 1000 ≤ Real.log (Y : ℝ) := le_trans hLcur_1000 hLY
          have hY_posR : (0 : ℝ) < (Y : ℝ) := by
            by_contra hle
            have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
            subst hY0; norm_num at hlogY_1000
          obtain ⟨_, hm'_fl⟩ := three_pow_le_exp_tenth_log_pr hlogY_1000 hm'
          obtain ⟨hr1, hrem_log⟩ := hW_rem_bounds S hWS
          set s := k' - S - 1
          have hrs : s + 1 = k' - S := by omega
          have hG_eq : probDyadicOddMod3 Y m' Z' (G S) =
              probDyadicOddMod3 Y m' Z' (fun N' =>
                Q (sliceCoins s d (tupleToCoins (s + 1 + d) (syracuseVals (s + 1 + d) N')))) := by
            refine probDyadicOddMod3_congr Y m' Z' fun N' hN' => ?_
            have hoddN' : Odd N' := (Finset.mem_filter.mp hN').2.1
            dsimp only [G]; simp only [hWS, true_and]
            rw [← hrs, compParityVec_compIter_eq_sliceCoins_tupleToCoins hoddN']
          rw [hG_eq]; simp only [v_fn, hWS, ↓reduceIte]
          have hm_le_Y : s + 1 + d ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ hlog2_pos, hrs]; linarith only [hrem_log, hLY]
          have htv := tv_tuple_base_dyadicOddMod3 (Y := Y) (m := s + 1 + d) (m' := m')
            (by linarith only [hlogY_1000]) hm_le_Y hm'_fl Z'
            (fun u_l => Q (sliceCoins s d (tupleToCoins (s + 1 + d) u_l)))
          rw [syrTupleLaw_tupleToCoins_eq_ssrwProb (s + 1 + d) (fun w => Q (sliceCoins s d w)),
            ssrwProb_sliceCoins s d Q] at htv
          have hY_rpow : 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ ε_term := by
            dsimp only [ε_term]
            rw [Real.rpow_def_of_pos hY_posR]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            linarith only [hLY]
          exact le_trans htv hY_rpow
        · have hG0 : probDyadicOddMod3 Y m' Z' (G S) = 0 :=
            probDyadicOddMod3_zero_of_forall_pr fun _ _ hG => hWS hG.1
          simp only [hG0, v_fn, hWS, ↓reduceIte, sub_self, abs_zero]; exact hε_nn
      have hj_shells : ∀ j < K_sh,
          |probDyadicOddMod3 (X_v / 2 ^ j) 0 0 (fun N => Q (compParityVec d (compIter k' N))) - pQ| ≤
            ε_dyad := by
        intro j hj
        set X_vj : ℕ := X_v / 2 ^ j
        have hXvj_eq : X_vj = X / 2 ^ (v + j) := by dsimp only [X_vj, X_v]; rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hj_log2 : (j : ℝ) * Real.log 2 ≤ L_cur :=
          le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hlog2_pos.le) hKsh_log2_gap
        have h2vj_le_X : 2 * 2 ^ (v + j) ≤ X := by
          have h1 : Real.log (2 * (2 : ℝ) ^ (v + j)) ≤ u := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
            linarith only [hv_log2, hj_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2; exact_mod_cast h2
        have hXvj_pos : 1 ≤ X_vj := by
          rw [hXvj_eq]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos (v + j))).mpr (by omega)
        have hXvj_posR : (0 : ℝ) < (X_vj : ℝ) := Nat.cast_pos.mpr hXvj_pos
        have hlogXvj_le : Real.log (X_vj : ℝ) ≤ u := by
          rw [hXvj_eq]; exact Real.log_le_log (by rw [← hXvj_eq]; exact hXvj_posR)
            (by exact_mod_cast Nat.div_le_self X (2 ^ (v + j)))
        have hlogXvj_lo : u - ((v : ℝ) + (j : ℝ)) * Real.log 2 - Real.log 2 ≤ Real.log (X_vj : ℝ) := by
          have hdiv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ (v + j)) ≤ (X_vj : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hnat : X < (X_vj + 1) * 2 ^ (v + j) := by
              rw [hXvj_eq]; have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ (v + j)) (Nat.two_pow_pos (v + j))
              linarith only [hlt]
            have hnat2 : X ≤ 2 * X_vj * 2 ^ (v + j) :=
              le_trans hnat.le (Nat.mul_le_mul_right _ (by omega))
            have hcast : (X : ℝ) ≤ 2 * (X_vj : ℝ) * (2 : ℝ) ^ (v + j) := by exact_mod_cast hnat2
            linarith only [hcast]
          have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
          rw [Real.log_div hX_posR.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ge
          push_cast at hlog_ge; linarith only [hlog_ge]
        have hlogXvj_ge_half : u / 2 ≤ Real.log (X_vj : ℝ) := by
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_le_fifth, hu_1000]
        have hcond1 : L_cur + D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
            Real.log (X_vj : ℝ) - (m_syr : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hsqrt_mono : Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
              Real.sqrt (u * Real.log u) := by
            apply Real.sqrt_le_sqrt
            have hpos : 0 < Real.log (X_vj : ℝ) := by linarith only [hlogXvj_ge_half, hu_1000]
            exact mul_le_mul hlogXvj_le (Real.log_le_log hpos hlogXvj_le)
              (Real.log_nonneg (by linarith only [hlogXvj_ge_half, hu_1000])) hu_pos.le
          have hDA_j : D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤ L_cur :=
            le_trans (mul_le_mul_of_nonneg_left hsqrt_mono hD_pos.le) (le_trans hDA_sm hLcur_ge_sm)
          have hm_prod : (m_syr : ℝ) * Real.log (4 / 3 : ℝ) ≤ u - 5 * L_cur := by
            have hδeq : (c / 2) * Real.log (4 / 3 : ℝ) = 1 - 5 * δ_gap := by dsimp only [δ_gap]; ring
            have hle : (m_syr : ℝ) ≤ (c / 2) * u := by linarith only [hm_syr_le, hδsyr_u_100, hcsyr_u_eq]
            calc (m_syr : ℝ) * Real.log (4 / 3 : ℝ)
                ≤ ((c / 2) * u) * Real.log (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hle hlog43_pos.le
              _ = u - 5 * L_cur := by dsimp only [L_cur]; rw [mul_right_comm, hδeq]; ring
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_1000, hDA_j, hm_prod]
        have hcond2 : m_syr = 0 ∨ ρ * Real.log (X_vj : ℝ) ≤ (m_syr : ℝ) := Or.inr (by
          have h1 := mul_le_mul hρc hlogXvj_le (by linarith only [hlogXvj_ge_half, hu_1000]) (by linarith only [hcsyr_pos])
          linarith only [h1, hm_syr_ge_half])
        have htr1 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0)) G v_fn ε_term
          (fun S => by dsimp only [v_fn]; split_ifs <;> exact ⟨by positivity, by linarith only [hpQ1]⟩)
          hε_nn (fun Y m' Z' S hLY hYX hm' => hterm_G Y m' Z' S hLY (le_trans hYX hlogXvj_le) hm')
        have htr2 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0))
          (fun S _ => ¬ W S) (fun S => if ¬ W S then (1 : ℝ) else 0) 0
          (fun S => by split_ifs <;> norm_num) le_rfl
          (fun Y m' Z' S hLY _ hm' => by
            by_cases hWS : W S
            · rw [probDyadicOddMod3_zero_of_forall_pr fun _ _ h => h hWS]; simp [hWS]
            · have h8Y : 8 * 3 ^ m' ≤ Y := (three_pow_le_exp_tenth_log_pr (le_trans hLcur_1000 hLY) hm').1
              have h1 : probDyadicOddMod3 Y m' Z' (fun _ => ¬ W S) = 1 := by
                rw [probDyadicOddMod3_congr Y m' Z' (F := fun _ => True) fun _ _ => by simp [hWS]]
                exact probDyadicOddMod3_true (card_dyadicOddMod3_pos h8Y Z')
              rw [h1]; simp [hWS])
        have hagree : ∀ N ∈ dyadicOddMod3 X_vj 0 0, ¬ (¬ W (syracuseVals m_syr N).sum) →
            (Q (compParityVec d (compIter k' N)) ↔ G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) := by
          intro N hN hnotnot
          have hWS : W (syracuseVals m_syr N).sum := not_not.mp hnotnot
          have hoddN : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2.1
          have hr1 : 1 ≤ k' - (syracuseVals m_syr N).sum := (hW_rem_bounds _ hWS).1
          have hsync : compIter k' N = compIter (k' - (syracuseVals m_syr N).sum) (syracuseIter m_syr N) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : (syracuseVals m_syr N).sum ≤ k')]
            rw [compIter_add, compIter_syracuseVals_eq hoddN m_syr]
          simp only [G, hWS, true_and, hsync]
        have hdiff_real := probDyadicOddMod3_symm_diff_le_pr X_vj 0 0 hagree
        have hvfn_eq : syrSumExp m_syr v_fn = pQ * syrSumLaw m_syr W :=
          syrSumExp_indicator_const_pr m_syr W hpQ0 hpQ1
        have hbad_eq : syrSumExp m_syr (fun S => if ¬ W S then (1 : ℝ) else 0) =
            syrSumLaw m_syr (fun S => ¬ W S) := by
          simpa using syrSumExp_indicator_const_pr m_syr (fun S => ¬ W S) (c := 1) zero_le_one le_rfl
        rw [hvfn_eq] at htr1; rw [hbad_eq, add_zero] at htr2
        have hbad_prob_le : probDyadicOddMod3 X_vj 0 0 (fun N => ¬ W (syracuseVals m_syr N).sum) ≤
            syrSumLaw m_syr (fun S => ¬ W S) + C_dyn * L_cur ^ (-(A : ℝ)) := by linarith only [(abs_le.mp htr2).2]
        have hmean_diff : |pQ * syrSumLaw m_syr W - pQ| ≤ syrSumLaw m_syr (fun S => ¬ W S) := by
          have hcompl := syrSumLaw_add_compl m_syr W
          have hrew : pQ * syrSumLaw m_syr W - pQ = -(pQ * syrSumLaw m_syr (fun S => ¬ W S)) := by
            have hsub : syrSumLaw m_syr W - 1 = -syrSumLaw m_syr (fun S => ¬ W S) := by linarith only [hcompl]
            calc pQ * syrSumLaw m_syr W - pQ = pQ * (syrSumLaw m_syr W - 1) := by ring
              _ = -(pQ * syrSumLaw m_syr (fun S => ¬ W S)) := by rw [hsub]; ring
          rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg hpQ0 (syrSumLaw_nonneg m_syr _))]
          exact mul_le_of_le_one_left (syrSumLaw_nonneg m_syr _) hpQ1
        have htri1 : |probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))) - pQ| ≤
            |probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))) -
              probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N))| +
            |probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) -
              pQ * syrSumLaw m_syr W| +
            |pQ * syrSumLaw m_syr W - pQ| := by
          have h1 := abs_sub_le (probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))))
            (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N))) pQ
          have h2 := abs_sub_le (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)))
            (pQ * syrSumLaw m_syr W) pQ
          linarith only [h1, h2]
        dsimp only [ε_dyad]; linarith only [htri1, hdiff_real, htr1, hmean_diff, hbad_prob_le]
      have hagg_v := probOddIcc_sub_le_of_dyadic (X := X_v) (K := K_sh) hXv_pos
        (fun N => Q (compParityVec d (compIter k' N))) (p := pQ) (ε := ε_dyad) hpQ0 hpQ1 hε_dyad_nn hj_shells
      have htail_v : ((oddIcc (X_v / 2 ^ K_sh)).card : ℝ) / ((oddIcc X_v).card : ℝ) ≤ 8 * u ^ (-(A : ℝ)) := by
        rw [oddIcc_card_eq, oddIcc_card_eq]
        have h2K_le_Xv : (2 : ℝ) ^ K_sh ≤ (X_v : ℝ) := by
          have h1 : Real.log ((2 : ℝ) ^ K_sh * (2 * (2 : ℝ) ^ v)) ≤ u := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
              Real.log_pow, Real.log_pow]
            linarith only [hKsh_log2_gap, hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
          have hnat : 2 ^ K_sh * (2 * 2 ^ v) ≤ X := by exact_mod_cast h2
          exact_mod_cast (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr
            (le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hnat)
        have hden_ge : (X_v : ℝ) / 2 ≤ (((X_v + 1) / 2 : ℕ) : ℝ) := by
          have hcast : (X_v : ℝ) ≤ 2 * (((X_v + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X_v ≤ 2 * ((X_v + 1) / 2) by omega)
          linarith only [hcast]
        have hnum_le : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh) := by
          have hdiv : ((X_v / 2 ^ K_sh : ℕ) : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X_v (2 ^ K_sh)
          have hge1 : (1 : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by rw [one_le_div (by positivity)]; exact h2K_le_Xv
          have hcast : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X_v / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
            exact_mod_cast Nat.div_le_self (X_v / 2 ^ K_sh + 1) 2
          linarith only [hcast, hdiv, hge1]
        calc (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X_v + 1) / 2 : ℕ) : ℝ)
            ≤ (2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh)) / ((X_v : ℝ) / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 4 / (2 : ℝ) ^ K_sh := by field_simp [hXv_posR.ne']; ring
          _ ≤ 4 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
          _ = 4 * u ^ (-(A : ℝ)) := by rw [Real.rpow_neg hu_pos.le, div_eq_mul_inv]
          _ ≤ 8 * u ^ (-(A : ℝ)) := by have hnn := Real.rpow_nonneg hu_pos.le (-(A : ℝ)); linarith only [hnn]
      linarith only [hagg_v, htail_v]
    have hagg_all := probIcc_sub_le_of_oddIcc_pow_two_pr (X := X) (K := K_sh) (by omega)
      (fun n => Q (compParityVec d (compIter k_X n))) (p := pQ) (ε := ε_dyad + 8 * u ^ (-(A : ℝ)))
      hpQ0 hpQ1 (by positivity) hv_shells
    have hp1 : 2 * C_dyn * L_cur ^ (-(A : ℝ)) = (2 * C_dyn * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
      dsimp only [L_cur]; rw [Real.mul_rpow hδ_pos.le hu_pos.le]; ring
    have hp2 : ε_term ≤ C_term * u ^ (-(A : ℝ)) := by
      dsimp only [ε_term, C_term]
      have hexp := exp_neg_le_factorial_div_pow_pr A (α := 1 / 100) (u := L_cur) (by norm_num) (by linarith only [hLcur_1000])
      calc 34 * Real.exp (-((1 / 100 : ℝ) * L_cur))
          ≤ 34 * (((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * L_cur ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (34 * ((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
            dsimp only [L_cur]; rw [Real.mul_rpow hδ_pos.le hu_pos.le]; ring
    have hp3 : 2 * syrSumLaw m_syr (fun S => ¬ W S) ≤ C_ch * u ^ (-(A : ℝ)) := by
      dsimp only [C_ch]
      have hexp := exp_neg_le_factorial_div_pow_pr A (α := α_ch) (u := u) hαch_pos hu_pos
      calc 2 * syrSumLaw m_syr (fun S => ¬ W S) ≤ 8 * Real.exp (-(α_ch * u)) := by linarith only [hW_tail]
        _ ≤ 8 * (((A.factorial : ℝ) / α_ch ^ A) * u ^ (-(A : ℝ))) := mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (8 * ((A.factorial : ℝ) / α_ch ^ A)) * u ^ (-(A : ℝ)) := by ring
    have hp4 : 1 / (2 : ℝ) ^ K_sh ≤ 8 * u ^ (-(A : ℝ)) := by
      calc 1 / (2 : ℝ) ^ K_sh ≤ 1 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
        _ = u ^ (-(A : ℝ)) := by rw [Real.rpow_neg hu_pos.le, one_div]
        _ ≤ 8 * u ^ (-(A : ℝ)) := by have hnn := Real.rpow_nonneg hu_pos.le (-(A : ℝ)); linarith only [hnn]
    have htot : |probIcc X (fun n => Q (compParityVec d (compIter k_X n))) - pQ| ≤ C_main * u ^ (-(A : ℝ)) := by
      dsimp only [C_main, ε_dyad] at hagg_all ⊢; linarith only [hagg_all, hp1, hp2, hp3, hp4]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _))
  · push Not at hu_big
    have htriv : |probIcc X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n))) - pQ| ≤ 1 := by
      have h0 := probIcc_nonneg X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n)))
      have h1 := probIcc_le_one X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n)))
      rw [abs_le]; constructor <;> linarith only [h0, h1, hpQ0, hpQ1]
    have h1le : 1 ≤ U₀ ^ (A : ℝ) * u ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu_pos _)]
      exact Real.rpow_le_rpow hu_pos.le hu_big.le (Nat.cast_nonneg A)
    exact le_trans htriv (le_trans h1le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)))

/-- **Corollary 4.6 (`avgIcc_compParityVec_shifted_sub_le`) — Exact Total-Variation Duality for
Bounded Observables (`|𝔼_Icc[f] - 𝔼_ssrw[f]| ≤ 2 * M * ε`)**:
Converts ANY uniform total-variation bound on `compParityVec d (compIter t n)` into an exact
expectation bound `2 * M * ε` for EVERY `f : (Fin d → Bool) → ℝ` with `‖f‖_∞ ≤ M`! -/
theorem avgIcc_compParityVec_shifted_sub_le {X t d : ℕ} {M ε : ℝ}
    (hM : 0 ≤ M)
    (htv : ∀ Q : (Fin d → Bool) → Prop,
      |probIcc X (fun n => Q (compParityVec d (compIter t n))) - ssrwProb d Q| ≤ ε)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ w, |f w| ≤ M) :
    |avgIcc X (fun n => f (compParityVec d (compIter t n))) - ssrwExp d f| ≤ 2 * M * ε := by
  classical
  let p : (Fin d → Bool) → ℝ := fun w => probIcc X (fun n => compParityVec d (compIter t n) = w)
  let q : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
  have havg_eq : avgIcc X (fun n => f (compParityVec d (compIter t n))) = ∑ w : Fin d → Bool, f w * p w := by
    unfold avgIcc; dsimp only [p]; unfold probIcc
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => compParityVec d (compIter t n))
      (t := (Finset.univ : Finset (Fin d → Bool))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hstep : ∑ x ∈ (Finset.Icc 1 X).filter (fun n => compParityVec d (compIter t n) = w),
            f (compParityVec d (compIter t x)) =
        f w * (((Finset.Icc 1 X).filter (fun n => compParityVec d (compIter t n) = w)).card : ℝ) := by
      calc ∑ x ∈ (Finset.Icc 1 X).filter (fun n => compParityVec d (compIter t n) = w),
              f (compParityVec d (compIter t x))
          = ∑ _x ∈ (Finset.Icc 1 X).filter (fun n => compParityVec d (compIter t n) = w), f w :=
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        _ = f w * (((Finset.Icc 1 X).filter (fun n => compParityVec d (compIter t n) = w)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hstep]; congr 1; exact_mod_cast congrArg Finset.card (by ext n; simp only [Finset.mem_filter])
  have hexp_eq : ssrwExp d f = ∑ w : Fin d → Bool, f w * q w := by
    unfold ssrwExp; dsimp only [q]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w _ => by ring
  have hsum_p : ∀ S : Finset (Fin d → Bool),
      ∑ w ∈ S, p w = probIcc X (fun n => compParityVec d (compIter t n) ∈ S) := by
    intro S; dsimp only [p]; unfold probIcc; rw [← Finset.sum_div]; congr 1; norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext n; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨w, hw, h1, hEq⟩ => ⟨h1, hEq.symm ▸ hw⟩,
        fun ⟨h1, h2⟩ => ⟨compParityVec d (compIter t n), h2, h1, rfl⟩⟩
    · intro w₁ _ w₂ _ hne; exact Finset.disjoint_left.mpr fun n h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  have hsum_q : ∀ S : Finset (Fin d → Bool), ∑ w ∈ S, q w = ssrwProb d (fun w => w ∈ S) := by
    intro S; dsimp only [q]; rw [ssrwProb_eq_card_div_pr, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ : Finset (Fin d → Bool)).filter (fun w => w ∈ S) = S := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflt]; ring
  set S_pos : Finset (Fin d → Bool) := Finset.univ.filter (fun w => q w ≤ p w)
  set S_neg : Finset (Fin d → Bool) := Finset.univ.filter (fun w => p w < q w)
  have hL1 : ∑ w : Fin d → Bool, |p w - q w| ≤ 2 * ε := by
    have hpart : (Finset.univ : Finset (Fin d → Bool)) = S_pos ∪ S_neg := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, S_pos, S_neg, true_and, true_iff]
      exact le_or_gt (q w) (p w)
    have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun w h1 h2 =>
      not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hpart, Finset.sum_union hdisj]
    have hA : ∑ w ∈ S_pos, |p w - q w| =
        probIcc X (fun n => compParityVec d (compIter t n) ∈ S_pos) - ssrwProb d (fun w => w ∈ S_pos) := by
      rw [← hsum_p, ← hsum_q, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w hw => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hw).2)
    have hB : ∑ w ∈ S_neg, |p w - q w| =
        ssrwProb d (fun w => w ∈ S_neg) - probIcc X (fun n => compParityVec d (compIter t n) ∈ S_neg) := by
      rw [← hsum_p, ← hsum_q, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w hw => by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hw).2.le)
    rw [hA, hB]
    have e1 := (abs_le.mp (htv (fun w => w ∈ S_pos))).2
    have e2 := (abs_le.mp (htv (fun w => w ∈ S_neg))).1
    linarith only [e1, e2]
  rw [havg_eq, hexp_eq, ← Finset.sum_sub_distrib]
  calc |∑ w : Fin d → Bool, (f w * p w - f w * q w)|
      ≤ ∑ w : Fin d → Bool, |f w * p w - f w * q w| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w : Fin d → Bool, |f w| * |p w - q w| := Finset.sum_congr rfl fun w _ => by rw [← mul_sub, abs_mul]
    _ ≤ ∑ w : Fin d → Bool, M * |p w - q w| := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hf w) (abs_nonneg _)
    _ = M * ∑ w : Fin d → Bool, |p w - q w| := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (2 * ε) := mul_le_mul_of_nonneg_left hL1 hM
    _ = 2 * M * ε := by ring

private theorem shifted_window_eventually_in_budget {c c' : ℝ}
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 ≤ X ∧ 2 ≤ ⌊c' * Real.log (X : ℝ)⌋₊ ∧
      ⌊c' * Real.log (X : ℝ)⌋₊ ≤
        ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine ((Filter.eventually_ge_atTop 2).and (hd_top.eventually (Filter.eventually_ge_atTop 2))).mono fun X ⟨hX2, hd2⟩ => ?_
  refine ⟨hX2, hd2, Nat.floor_mono ?_⟩
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2 =
      ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) * Real.log (X : ℝ) := by ring
  rw [hrew]; exact mul_le_mul_of_nonneg_right hc'lt.le hlog_pos.le

/-- **Theorem 4.7 (`collatz_shifted_runs_clt_past_terras`) — Unconditional `4.82×`-Past-Terras
Shifted-Window Collatz Parity-Runs CLT on ALL `[1, X]`**:
For EVERY `0 < c < 2 / log(4/3)`, EVERY `0 < c' < (1 - (c/2) log(4/3)) / (200 log 2)`, and EVERY `x : ℝ`,
letting `t_X := ⌊c * log X⌋₊` and `d_X := ⌊c' * log X⌋₊`:
`probIcc X (fun n => (2 * collatzRunCount d_X (compIter t_X n) - (d_X + 1)) / √(d_X - 1) ≤ x) → gaussianCDF x`! -/
theorem collatz_shifted_runs_clt_past_terras {c c' : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) (x : ℝ) :
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        probIcc X (fun n =>
          (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ x))
      Filter.atTop (nhds (gaussianCDF x)) := by
  obtain ⟨K, hK_pos, htv⟩ := compParityVec_shifted_tv_past_terras 1 le_rfl hc0 hclt
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hmodel := (tendsto_ssrwProb_wordRunCount_clt x).comp hd_top
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        probIcc X (fun n =>
          (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ x) -
        ssrwProb d (fun w =>
          (2 * (wordRunCount w : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ x))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun X : ℕ => K * (Real.log (X : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h := ((tendsto_rpow_neg_atTop one_pos).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ hdom
    refine (shifted_window_eventually_in_budget hc'0 hc'lt).mono fun X ⟨hX2, _, hd_le⟩ => ?_
    rw [Real.norm_eq_abs]
    simpa [collatzRunCount] using htv hX2 hd_le
      (fun w => (2 * (wordRunCount w : ℝ) - ((⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) + 1)) /
        Real.sqrt ((⌊c' * Real.log (X : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ x)
  have hcomb := hmodel.add herr; rw [add_zero] at hcomb
  exact hcomb.congr fun X => by dsimp only [Function.comp_apply]; ring

/-- **Theorem 4.8 (`collatz_shifted_2D_indep_cdf_past_terras`) — Unconditional `4.82×`-Past-Terras
2D Product-Rectangle CDF Factorization (`(O_{d_X}, Runs_{d_X})` Asymptotically Independent Gaussian)**:
For EVERY `0 < c < 2 / log(4/3)`, EVERY `0 < c' < (1 - (c/2) log(4/3)) / (200 log 2)`, and EVERY `(x, y) ∈ ℝ²`:
`probIcc X (fun n => Z_O ≤ x ∧ Z_R ≤ y) → gaussianCDF x * gaussianCDF y`! -/
theorem collatz_shifted_2D_indep_cdf_past_terras {c c' : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) (x y : ℝ) :
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        probIcc X (fun n =>
          (2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ) ≤ x ∧
          (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ y))
      Filter.atTop (nhds (gaussianCDF x * gaussianCDF y)) := by
  obtain ⟨K, _, htv⟩ := compParityVec_shifted_tv_past_terras 1 le_rfl hc0 hclt
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hmodel := (tendsto_ssrwProb_oddCount_and_runCount_cdf x y).comp hd_top
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        probIcc X (fun n =>
          (2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ) ≤ x ∧
          (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ y) -
        ssrwProb d (fun w =>
          (2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ) ≤ x ∧
          (2 * (wordRunCount w : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ y))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun X : ℕ => K * (Real.log (X : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h := ((tendsto_rpow_neg_atTop one_pos).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ hdom
    refine (shifted_window_eventually_in_budget hc'0 hc'lt).mono fun X ⟨hX2, _, hd_le⟩ => ?_
    rw [Real.norm_eq_abs]
    simpa [collatzOddCount, collatzRunCount] using htv hX2 hd_le
      (fun w =>
        (2 * (wordOddCount w : ℝ) - (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) / Real.sqrt (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ≤ x ∧
        (2 * (wordRunCount w : ℝ) - ((⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) + 1)) /
          Real.sqrt ((⌊c' * Real.log (X : ℝ)⌋₊ - 1 : ℕ) : ℝ) ≤ y)
  have hcomb := hmodel.add herr; rw [add_zero] at hcomb
  exact hcomb.congr fun X => by dsimp only [Function.comp_apply]; ring

/-- **Theorem 4.9 (`collatz_shifted_2D_windowed_mgf_past_terras`) — Unconditional `4.82×`-Past-Terras
Windowed 2D Bivariate MGF Limit on ALL `[1, X]`**:
For EVERY `0 < c < 2 / log(4/3)`, EVERY `0 < c' < (1 - (c/2) log(4/3)) / (200 log 2)`, and EVERY `(t₁, t₂) ∈ ℝ²`:
`avgIcc X (fun n => min (exp(t₁ Z_O + t₂ Z_{Sw})) (log X)) → exp((t₁^2 + t₂^2) / 2)`! -/
theorem collatz_shifted_2D_windowed_mgf_past_terras {c c' : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) (t₁ t₂ : ℝ) :
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        avgIcc X (fun n =>
          min (Real.exp (
            t₁ * ((2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
            t₂ * ((2 * (collatzSwitchCount d (compIter t n) : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))))
            (Real.log (X : ℝ))))
      Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2))) := by
  obtain ⟨K, hK_pos, htv⟩ := compParityVec_shifted_tv_past_terras 2 (by decide) hc0 hclt
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hmodel := (tendsto_bivariateMGF_gaussian_indep t₁ t₂).comp hd_top
  have hmodel2 := (tendsto_bivariateMGF_gaussian_indep (2 * t₁) (2 * t₂)).comp hd_top
  -- 1. Truncation error on the model side `0 ≤ 𝔼[E] - 𝔼[min E (log X)] ≤ 𝔼[E^2] / log X → 0`:
  have htrunc_err : Filter.Tendsto
      (fun X : ℕ =>
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        ssrwExp d (fun w => min (Real.exp (
          t₁ * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))))
          (Real.log (X : ℝ))) -
        ssrwExp d (fun w => Real.exp (
          t₁ * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun X : ℕ =>
          let d := ⌊c' * Real.log (X : ℝ)⌋₊
          ssrwExp d (fun w => Real.exp (
            (2 * t₁) * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
            (2 * t₂) * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ)))) /
            Real.log (X : ℝ))
        Filter.atTop (nhds 0) :=
      hmodel2.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hdom
    refine (Filter.eventually_ge_atTop 2).mono fun X hX2 => ?_
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    set d := ⌊c' * Real.log (X : ℝ)⌋₊
    let E : (Fin d → Bool) → ℝ := fun w => Real.exp (
      t₁ * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
      t₂ * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ)))
    have hle1 : ssrwExp d (fun w => min (E w) (Real.log (X : ℝ))) ≤ ssrwExp d E := by
      unfold ssrwExp; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => min_le_left _ _) (by positivity)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
    have hsub_eq : ssrwExp d E - ssrwExp d (fun w => min (E w) (Real.log (X : ℝ))) =
        ssrwExp d (fun w => E w - min (E w) (Real.log (X : ℝ))) := by
      unfold ssrwExp; rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hsub_eq]
    have hsq_eq : (fun w : Fin d → Bool => E w ^ 2) = fun w => Real.exp (
        (2 * t₁) * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
        (2 * t₂) * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))) := by
      funext w; dsimp only [E]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hdiv_eq : ssrwExp d (fun w => E w ^ 2) / Real.log (X : ℝ) =
        ssrwExp d (fun w => E w ^ 2 / Real.log (X : ℝ)) := by
      unfold ssrwExp; rw [div_div, mul_comm ((2 : ℝ) ^ d), ← div_div, Finset.sum_div]
    dsimp only; rw [← hsq_eq, hdiv_eq]
    unfold ssrwExp; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    have hEw_pos : 0 < E w := Real.exp_pos _
    rcases le_or_gt (E w) (Real.log (X : ℝ)) with hle | hgt
    · rw [min_eq_left hle, sub_self]; positivity
    · rw [min_eq_right hgt.le, le_div_iff₀ hlog_pos]; nlinarith only [hEw_pos, hgt, hlog_pos]
  -- 2. Empirical vs truncated model error via TV duality (`≤ 2 * log X * K * (log X)^(-2) = 2 K / log X → 0`):
  have htv_err : Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        avgIcc X (fun n => min (Real.exp (
          t₁ * ((2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
          t₂ * ((2 * (collatzSwitchCount d (compIter t n) : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))))
          (Real.log (X : ℝ))) -
        ssrwExp d (fun w => min (Real.exp (
          t₁ * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
          t₂ * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))))
          (Real.log (X : ℝ))))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun X : ℕ => (2 * K) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hdom
    refine (shifted_window_eventually_in_budget hc'0 hc'lt).mono fun X ⟨hX2, _, hd_le⟩ => ?_
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    set t := ⌊c * Real.log (X : ℝ)⌋₊
    set d := ⌊c' * Real.log (X : ℝ)⌋₊
    let f : (Fin d → Bool) → ℝ := fun w => min (Real.exp (
      t₁ * ((2 * (wordOddCount w : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
      t₂ * ((2 * (wordSwitchCount w : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ)))) (Real.log (X : ℝ))
    have hf_bnd : ∀ w, |f w| ≤ Real.log (X : ℝ) := fun w => by
      dsimp only [f]
      rw [abs_of_nonneg (le_min (Real.exp_pos _).le hlog_pos.le)]
      exact min_le_right _ _
    have hdu := avgIcc_compParityVec_shifted_sub_le (X := X) (t := t) (d := d)
      hlog_pos.le (fun Q => htv hX2 hd_le Q) f hf_bnd
    rw [Real.norm_eq_abs]
    have hrew : 2 * Real.log (X : ℝ) * (K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) = (2 * K) / Real.log (X : ℝ) := by
      rw [Real.rpow_neg hlog_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hlog_pos.ne']
    push_cast at hdu
    have hdu' : |avgIcc X (fun n => f (compParityVec d (compIter t n))) - ssrwExp d f| ≤
        (2 * K) / Real.log (X : ℝ) := by linarith only [hdu, hrew]
    simpa [f, collatzOddCount, collatzSwitchCount] using hdu'
  have hcomb := (hmodel.add htrunc_err).add htv_err
  rw [add_zero, add_zero] at hcomb
  exact hcomb.congr fun X => by dsimp only [Function.comp_apply]; ring

/-- **Theorem 4.10 (`collatz_shifted_digram_lln_past_terras`) — Unconditional `4.82×`-Past-Terras
In-Probability Digram Frequency LLN on ALL `[1, X]`**:
For EVERY `0 < c < 2 / log(4/3)`, EVERY `0 < c' < (1 - (c/2) log(4/3)) / (200 log 2)`,
EVERY `a b : Bool`, and EVERY `ε > 0`:
`probIcc X (fun n => |collatzDigramCount a b d_X (compIter t_X n) / d_X - 1 / 4| > ε) → 0`! -/
theorem collatz_shifted_digram_lln_past_terras {c c' : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2))
    (a b : Bool) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let d := ⌊c' * Real.log (X : ℝ)⌋₊
        probIcc X (fun n => ε < |(collatzDigramCount a b d (compIter t n) : ℝ) / (d : ℝ) - 1 / 4|))
      Filter.atTop (nhds 0) := by
  obtain ⟨K, _, htv⟩ := compParityVec_shifted_tv_past_terras 1 le_rfl hc0 hclt
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hdom : Filter.Tendsto
      (fun X : ℕ => 4 / (ε ^ 2 * ((⌊c' * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) + K * (Real.log (X : ℝ)) ^ (-(1 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => 4 / (ε ^ 2 * ((⌊c' * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hd_top))
    have h2 : Filter.Tendsto (fun X : ℕ => K * (Real.log (X : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h := ((tendsto_rpow_neg_atTop one_pos).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K
      rwa [mul_zero] at h
    have hsum := h1.add h2; rwa [add_zero] at hsum
  refine squeeze_zero_norm' ?_ hdom
  have hbig := (shifted_window_eventually_in_budget hc'0 hc'lt).and
    (hd_top.eventually (Filter.eventually_ge_atTop (⌈1 / (2 * ε)⌉₊ + 2)))
  refine hbig.mono fun X ⟨⟨hX2, hd2, hd_le⟩, hd_eps⟩ => ?_
  set t := ⌊c * Real.log (X : ℝ)⌋₊
  set d := ⌊c' * Real.log (X : ℝ)⌋₊
  rw [Real.norm_eq_abs, abs_of_nonneg (probIcc_nonneg X _)]
  have h1 := (abs_le.mp (htv hX2 hd_le (fun w => ε < |(wordDigramCount a b w : ℝ) / (d : ℝ) - 1 / 4|))).2
  have hde : 1 ≤ 2 * ε * (d : ℝ) := by
    have hceil : 1 / (2 * ε) ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / (2 * ε)⌉₊ ≤ d by omega))
    have := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hceil; linarith only [this]
  have hch := ssrwProb_wordDigram_chebyshev hd2 a b hε hde
  have h1' : probIcc X (fun n => ε < |(collatzDigramCount a b d (compIter t n) : ℝ) / (d : ℝ) - 1 / 4|) ≤
      ssrwProb d (fun w => ε < |(wordDigramCount a b w : ℝ) / (d : ℝ) - 1 / 4|) +
        K * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
    simpa [collatzDigramCount] using (show probIcc X (fun n => ε < |(wordDigramCount a b (compParityVec d (compIter t n)) : ℝ) / (d : ℝ) - 1 / 4|) ≤ _ by linarith only [h1])
  linarith only [h1', hch]

/-- Limiting `4 × 4` normalized digram covariance entry `σ_{ab,cd} = lim_{k→∞} digramCov k a b c d / k`. -/
noncomputable def digramCovLimit (a b c d : Bool) : ℝ :=
  (if a = c ∧ b = d then (3 / 16 : ℝ) else -(1 / 16)) +
  (if b = c then (1 / 16 : ℝ) else -(1 / 16)) +
  (if d = a then (1 / 16 : ℝ) else -(1 / 16))

/-- Empirical centered shifted-window digram covariance `empDigramCov X t d a b c e` on `[1, X]`. -/
noncomputable def empDigramCov (X t d : ℕ) (a b c e : Bool) : ℝ :=
  avgIcc X (fun n =>
    (((collatzDigramCount a b d (compIter t n) : ℝ) - ((d - 1 : ℕ) : ℝ) / 4) *
     ((collatzDigramCount c e d (compIter t n) : ℝ) - ((d - 1 : ℕ) : ℝ) / 4)) / (d : ℝ))

/-- **Theorem 4.11 (`collatz_shifted_digram_cov_and_ratios_past_terras`) — Unconditional `4.82×`-Past-Terras
Empirical `4 × 4` Digram Covariance Matrix, `5×` Variance Amplification, `+1` Eulerian Lock-Step,
`-3/5` Anti-Correlation, & `-1/√5` Cross-Correlation on ALL `[1, X]`**! -/
theorem collatz_shifted_digram_cov_and_ratios_past_terras {c c' : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'lt : c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2)) :
    (∀ a b e f : Bool,
      Filter.Tendsto
        (fun X : ℕ => empDigramCov X ⌊c * Real.log (X : ℝ)⌋₊ ⌊c' * Real.log (X : ℝ)⌋₊ a b e f)
        Filter.atTop (nhds (digramCovLimit a b e f))) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
        empDigramCov X t d false false false false / empDigramCov X t d false true false true)
      Filter.atTop (nhds 5) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
        empDigramCov X t d true true true true / empDigramCov X t d true false true false)
      Filter.atTop (nhds 5) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
        empDigramCov X t d false true true false /
          Real.sqrt (empDigramCov X t d false true false true * empDigramCov X t d true false true false))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
        empDigramCov X t d false false true true /
          Real.sqrt (empDigramCov X t d false false false false * empDigramCov X t d true true true true))
      Filter.atTop (nhds (-(3 / 5 : ℝ))) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
        empDigramCov X t d false false false true /
          Real.sqrt (empDigramCov X t d false false false false * empDigramCov X t d false true false true))
      Filter.atTop (nhds (-(1 / Real.sqrt 5))) := by
  obtain ⟨K, hK_pos, htv⟩ := compParityVec_shifted_tv_past_terras 2 (by decide) hc0 hclt
  have hd_top : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_natFloor_atTop_pr
      (Filter.Tendsto.const_mul_atTop hc'0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hall : ∀ a b e f : Bool,
      Filter.Tendsto
        (fun X : ℕ => empDigramCov X ⌊c * Real.log (X : ℝ)⌋₊ ⌊c' * Real.log (X : ℝ)⌋₊ a b e f)
        Filter.atTop (nhds (digramCovLimit a b e f)) := by
    intro a b e f
    have hmodel_d : Filter.Tendsto (fun d : ℕ => digramCov d a b e f / (d : ℝ))
        Filter.atTop (nhds (digramCovLimit a b e f)) := by
      have h1d : Filter.Tendsto (fun d : ℕ => (1 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hconst : Filter.Tendsto
          (fun d : ℕ => digramCovLimit a b e f -
            ((if a = e ∧ b = f then (3 / 16 : ℝ) else -(1 / 16)) +
             2 * (if b = e then (1 / 16 : ℝ) else -(1 / 16)) +
             2 * (if f = a then (1 / 16 : ℝ) else -(1 / 16))) * ((1 : ℝ) / (d : ℝ)))
          Filter.atTop (nhds (digramCovLimit a b e f)) := by
        have h := tendsto_const_nhds (x := digramCovLimit a b e f) |>.sub
          (h1d.const_mul ((if a = e ∧ b = f then (3 / 16 : ℝ) else -(1 / 16)) +
            2 * (if b = e then (1 / 16 : ℝ) else -(1 / 16)) +
            2 * (if f = a then (1 / 16 : ℝ) else -(1 / 16))))
        rwa [mul_zero, sub_zero] at h
      refine hconst.congr' ((Filter.eventually_ge_atTop 2).mono fun d hd => ?_)
      dsimp only [digramCovLimit]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcov := ssrwExp_wordDigram_cov_unified hd a b e f
      change _ = digramCov d a b e f / (d : ℝ)
      unfold digramCov; rw [hcov]
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_one, Nat.cast_ofNat]
      field_simp [hd_pos.ne']; ring
    have hmodel := hmodel_d.comp hd_top
    have herr : Filter.Tendsto
        (fun X : ℕ =>
          let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
          empDigramCov X t d a b e f - digramCov d a b e f / (d : ℝ))
        Filter.atTop (nhds 0) := by
      have hdom : Filter.Tendsto (fun X : ℕ => (2 * c' * K) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero_norm' ?_ hdom
      refine (shifted_window_eventually_in_budget hc'0 hc'lt).mono fun X ⟨hX2, hd2, hd_le⟩ => ?_
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      set t := ⌊c * Real.log (X : ℝ)⌋₊
      set d := ⌊c' * Real.log (X : ℝ)⌋₊
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      let g : (Fin d → Bool) → ℝ := fun w =>
        (((wordDigramCount a b w : ℝ) - ((d - 1 : ℕ) : ℝ) / 4) *
         ((wordDigramCount e f w : ℝ) - ((d - 1 : ℕ) : ℝ) / 4)) / (d : ℝ)
      have hg_bnd : ∀ w : Fin d → Bool, |g w| ≤ c' * Real.log (X : ℝ) := by
        intro w; dsimp only [g]
        have hdig_le : ∀ x y : Bool, |(wordDigramCount x y w : ℝ) - ((d - 1 : ℕ) : ℝ) / 4| ≤ (d : ℝ) := by
          intro x y
          have hle : wordDigramCount x y w ≤ d - 1 := by
            unfold wordDigramCount
            simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (d - 1))) _
          have hleR : (wordDigramCount x y w : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show d - 1 ≤ d by omega)
          rw [abs_le]; constructor <;> linarith only [hleR, hd1, Nat.cast_nonneg (α := ℝ) (wordDigramCount x y w)]
        rw [abs_div, abs_mul, abs_of_pos hd_pos]
        have hmul := mul_le_mul (hdig_le a b) (hdig_le e f) (abs_nonneg _) hd_pos.le
        have hdiv : (d : ℝ) * (d : ℝ) / (d : ℝ) = (d : ℝ) := mul_div_cancel_right₀ (d : ℝ) hd_pos.ne'
        have hd_fl : (d : ℝ) ≤ c' * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hle1 := div_le_div_of_nonneg_right hmul hd_pos.le
        linarith only [hle1, hdiv, hd_fl]
      have hdu := avgIcc_compParityVec_shifted_sub_le (X := X) (t := t) (d := d)
        (by positivity) (fun Q => htv hX2 hd_le Q) g hg_bnd
      have hexp_g : ssrwExp d g = digramCov d a b e f / (d : ℝ) := by
        unfold digramCov ssrwExp; dsimp only [g]
        rw [← Finset.sum_div, div_right_comm]
      rw [hexp_g] at hdu
      rw [Real.norm_eq_abs]
      have hrew : 2 * (c' * Real.log (X : ℝ)) * (K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) =
          (2 * c' * K) / Real.log (X : ℝ) := by
        rw [Real.rpow_neg hlog_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hlog_pos.ne']
      push_cast at hdu
      have hdu' : |empDigramCov X t d a b e f - digramCov d a b e f / (d : ℝ)| ≤
          (2 * c' * K) / Real.log (X : ℝ) := by
        unfold empDigramCov collatzDigramCount; linarith only [hdu, hrew]
      exact hdu'
    have hcomb := hmodel.add herr; rw [add_zero] at hcomb
    exact hcomb.congr fun X => by dsimp only [Function.comp_apply]; ring
  have h00 : digramCovLimit false false false false = 5 / 16 := by unfold digramCovLimit; norm_num
  have h11 : digramCovLimit true true true true = 5 / 16 := by unfold digramCovLimit; norm_num
  have h01 : digramCovLimit false true false true = 1 / 16 := by unfold digramCovLimit; norm_num
  have h10 : digramCovLimit true false true false = 1 / 16 := by unfold digramCovLimit; norm_num
  have h0110 : digramCovLimit false true true false = 1 / 16 := by unfold digramCovLimit; norm_num
  have h0011 : digramCovLimit false false true true = -(3 / 16 : ℝ) := by unfold digramCovLimit; norm_num
  have h0001 : digramCovLimit false false false true = -(1 / 16 : ℝ) := by unfold digramCovLimit; norm_num
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hall false false false false).div (hall false true false true) (by rw [h01]; norm_num)
    rw [h00, h01] at h; convert h using 2; norm_num
  · have h := (hall true true true true).div (hall true false true false) (by rw [h10]; norm_num)
    rw [h11, h10] at h; convert h using 2; norm_num
  · have hden := ((hall false true false true).mul (hall true false true false)).sqrt
    rw [h01, h10] at hden
    have h := (hall false true true false).div hden (by positivity)
    rw [h0110] at h; convert h using 2
    rw [show (1 / 16 : ℝ) * (1 / 16) = (1 / 16) ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  · have hden := ((hall false false false false).mul (hall true true true true)).sqrt
    rw [h00, h11] at hden
    have h := (hall false false true true).div hden (by positivity)
    rw [h0011] at h; convert h using 2
    rw [show (5 / 16 : ℝ) * (5 / 16) = (5 / 16) ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  · have hden := ((hall false false false false).mul (hall false true false true)).sqrt
    rw [h00, h01] at hden
    have h := (hall false false false true).div hden (by positivity)
    rw [h0001] at h; convert h using 2
    have hrt : Real.sqrt ((5 / 16 : ℝ) * (1 / 16)) = Real.sqrt 5 / 16 := by
      rw [show (5 / 16 : ℝ) * (1 / 16) = 5 / (16 : ℝ) ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hrt]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']

end PastTerrasShiftedWindowTransport

/-! ## §5. Master Capstone (`collatz_parity_runs_and_transition_law_master`) -/

section CollatzParityRunsMaster

/-- **Master Capstone (`collatz_parity_runs_and_transition_law_master`) — Complete Unconditional
Collatz Parity-Runs, Digram Transition-Count, Eulerian Flow, & 2D Asymptotic Independence Theorem**:
Unites all four pillars of the theory in one unconditional theorem:
1. **Deterministic Eulerian Flow & Periodic-Orbit Closure**: for all `k ≥ 2`, `n`,
   `N_{01} - N_{10} = w_{k-1} - w_0 ∈ {-1, 0, +1}`, `2 O_k = Sw_k + 2 N_{11} + w_0 + w_{k-1}`,
   and on any periodic orbit `compIter p n = n` (`p ≥ 1`), `N_{01}^{cyc} = N_{10}^{cyc}`;
2. **Exact Combinatorial Laws & Zero-Covariance Strict Dependence**: exact Wald–Wolfowitz joint PMF,
   exact `Cov(O_k, Sw_k) = 0` yet `ℙ(O_k = 0 ∧ Sw_k = 0) ≠ ℙ(O_k = 0) ℙ(Sw_k = 0)` for all `k ≥ 2`,
   exact `4 × 4` digram covariance matrix (`Var(N_{00}) = (5k-7)/16` vs `Var(N_{01}) = (k+1)/16`),
   `2 × 2` bivariate MGF Gaussian independence, 4D rank-2 digram MGF limit, and exact 2D product-rectangle
   CDF factorization `ℙ(Z_O ≤ x ∧ Z_R ≤ y) → Φ(x) Φ(y)`;
3. **Zero-Error `mod 2^k` Realization & Sharp Full-Terras (`0 < c < 1 / log 2`)**: exact zero-error
   `mod 2^k` realization, untruncated 2D bivariate MGF on `[1, X]`, and full `HasNatDensityOne`
   digram & runs LLN;
4. **Unconditional `4.82×`-Past-Terras (`0 < c < 2 / log(4/3)`) Shifted-Window Laws on ALL `[1, X]`**:
   superpolynomial total-variation coupling, shifted-window Runs CLT, 2D product-rectangle CDF
   factorization, windowed 2D bivariate MGF limit, digram LLN, and empirical `4 × 4` digram covariance
   ratios (`5×` variance amplification, `+1` Eulerian lock-step, `-3/5` anti-correlation, `-1/√5` cross-correlation)! -/
theorem collatz_parity_runs_and_transition_law_master :
    -- (1) Deterministic Eulerian flow & periodic-orbit closure
    (∀ {k : ℕ} (hk : 2 ≤ k), ∀ n : ℕ,
      (collatzDigramCount false true k n : ℤ) - (collatzDigramCount true false k n : ℤ) =
        boolInt (compParityVec k n ⟨k - 1, by omega⟩) - boolInt (compParityVec k n ⟨0, by omega⟩) ∧
      2 * (collatzOddCount k n : ℤ) =
        (collatzSwitchCount k n : ℤ) + 2 * (collatzDigramCount true true k n : ℤ) +
          boolInt (compParityVec k n ⟨0, by omega⟩) + boolInt (compParityVec k n ⟨k - 1, by omega⟩)) ∧
    (∀ {p n : ℕ} (hp : 1 ≤ p), compIter p n = n →
      cycDigramCount hp false true (compParityVec p n) =
        cycDigramCount hp true false (compParityVec p n)) ∧
    -- (2) Exact finite-k zero-covariance yet strict dependence & 4x4 digram covariance + 2D/4D Gaussian limits
    ((∀ {k : ℕ}, 1 ≤ k →
        ssrwExp k (fun w => ((wordOddCount w : ℝ) - (k : ℝ) / 2) *
          ((wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ) / 2)) = 0) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        ssrwProb k (fun w => wordOddCount w = 0 ∧ wordSwitchCount w = 0) ≠
          ssrwProb k (fun w => wordOddCount w = 0) * ssrwProb k (fun w => wordSwitchCount w = 0)) ∧
      (∀ t₁ t₂ : ℝ,
        Filter.Tendsto
          (fun k : ℕ => ssrwExp k (fun w => Real.exp (
            t₁ * ((2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
            t₂ * ((2 * (wordSwitchCount w : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
          Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2)))) ∧
      (∀ x y : ℝ,
        Filter.Tendsto
          (fun k : ℕ => ssrwProb k (fun w =>
            (2 * (wordOddCount w : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ) ≤ x ∧
            (2 * (wordRunCount w : ℝ) - ((k : ℝ) + 1)) / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ y))
          Filter.atTop (nhds (gaussianCDF x * gaussianCDF y)))) ∧
    -- (3) Zero-error mod 2^k realization & sharp full-Terras untruncated MGF + HasNatDensityOne LLN
    ((∀ k : ℕ, ∀ Q : (Fin k → Bool) → Prop,
        resProb k (fun r => Q (compParityVec k r)) = ssrwProb k Q) ∧
      (∀ {c : ℝ}, 0 < c → c < 1 / Real.log 2 → ∀ t₁ t₂ : ℝ,
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            avgIcc X (fun n => Real.exp (
              t₁ * ((2 * (collatzOddCount k n : ℝ) - (k : ℝ)) / Real.sqrt (k : ℝ)) +
              t₂ * ((2 * (collatzSwitchCount k n : ℝ) - ((k - 1 : ℕ) : ℝ)) / Real.sqrt ((k - 1 : ℕ) : ℝ)))))
          Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2)))) ∧
      (∀ {c ε : ℝ}, 0 < c → c < 1 / Real.log 2 → 0 < ε →
        HasNatDensityOne (fun n : ℕ =>
          let k := ⌊c * Real.log (n : ℝ)⌋₊
          (∀ a b : Bool, |(collatzDigramCount a b k n : ℝ) / (k : ℝ) - 1 / 4| ≤ ε) ∧
          |(collatzRunCount k n : ℝ) / (k : ℝ) - 1 / 2| ≤ ε))) ∧
    -- (4) Full 4.82x-past-Terras shifted-window laws on ALL [1, X]
    (∀ {c c' : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      0 < c' → c' < (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / (200 * Real.log 2) →
      (∀ x : ℝ,
        Filter.Tendsto
          (fun X : ℕ =>
            let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
            probIcc X (fun n =>
              (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ x))
          Filter.atTop (nhds (gaussianCDF x))) ∧
      (∀ x y : ℝ,
        Filter.Tendsto
          (fun X : ℕ =>
            let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
            probIcc X (fun n =>
              (2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ) ≤ x ∧
              (2 * (collatzRunCount d (compIter t n) : ℝ) - ((d : ℝ) + 1)) / Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ y))
          Filter.atTop (nhds (gaussianCDF x * gaussianCDF y))) ∧
      (∀ t₁ t₂ : ℝ,
        Filter.Tendsto
          (fun X : ℕ =>
            let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
            avgIcc X (fun n => min (Real.exp (
              t₁ * ((2 * (collatzOddCount d (compIter t n) : ℝ) - (d : ℝ)) / Real.sqrt (d : ℝ)) +
              t₂ * ((2 * (collatzSwitchCount d (compIter t n) : ℝ) - ((d - 1 : ℕ) : ℝ)) / Real.sqrt ((d - 1 : ℕ) : ℝ))))
              (Real.log (X : ℝ))))
          Filter.atTop (nhds (Real.exp ((t₁ ^ 2 + t₂ ^ 2) / 2)))) ∧
      (∀ a b e f : Bool,
        Filter.Tendsto
          (fun X : ℕ => empDigramCov X ⌊c * Real.log (X : ℝ)⌋₊ ⌊c' * Real.log (X : ℝ)⌋₊ a b e f)
          Filter.atTop (nhds (digramCovLimit a b e f))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
          empDigramCov X t d false false false false / empDigramCov X t d false true false true)
        Filter.atTop (nhds 5) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
          empDigramCov X t d false true true false /
            Real.sqrt (empDigramCov X t d false true false true * empDigramCov X t d true false true false))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
          empDigramCov X t d false false true true /
            Real.sqrt (empDigramCov X t d false false false false * empDigramCov X t d true true true true))
        Filter.atTop (nhds (-(3 / 5 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let t := ⌊c * Real.log (X : ℝ)⌋₊; let d := ⌊c' * Real.log (X : ℝ)⌋₊
          empDigramCov X t d false false false true /
            Real.sqrt (empDigramCov X t d false false false false * empDigramCov X t d false true false true))
        Filter.atTop (nhds (-(1 / Real.sqrt 5)))) := by
  refine ⟨fun hk n => ⟨word_eulerian_flow_conservation hk (compParityVec _ n),
        (word_vertex_degree_balance hk (compParityVec _ n)).1⟩,
    fun hp hper => (periodic_orbit_eulerian_closure hp hper).1,
    ⟨fun hk => wordOddCount_switchCount_zero_cov_yet_dependent.1 hk,
     fun hk => (wordOddCount_switchCount_zero_cov_yet_dependent.2 hk).2.2,
     tendsto_bivariateMGF_gaussian_indep,
     tendsto_ssrwProb_oddCount_and_runCount_cdf⟩,
    ⟨resProb_compParityVec_eq_ssrwProb,
     fun hc0 hclt t₁ t₂ => collatz_bivariateMGF_gaussian_indep_terras hc0 hclt t₁ t₂,
     fun hc0 hclt hε => hasNatDensityOne_collatzDigram_and_run_lln hc0 hclt hε⟩,
    fun hc0 hclt hc'0 hc'lt => ?_⟩
  have hcov := collatz_shifted_digram_cov_and_ratios_past_terras hc0 hclt hc'0 hc'lt
  exact ⟨collatz_shifted_runs_clt_past_terras hc0 hclt hc'0 hc'lt,
    collatz_shifted_2D_indep_cdf_past_terras hc0 hclt hc'0 hc'lt,
    collatz_shifted_2D_windowed_mgf_past_terras hc0 hclt hc'0 hc'lt,
    hcov.1, hcov.2.1, hcov.2.2.2.1, hcov.2.2.2.2.1, hcov.2.2.2.2.2⟩

end CollatzParityRunsMaster

end CollatzParityRunsAndTransitionLaw

end
