module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal `(k · r)`-Periodic Circuit Factorization, Unique Primitive-Period Reduction, Unbounded-`m` Excess-Descent (`E = ∑ (b_j - 1)`) Classification, & Exact Dual `q x - 1` Excess-Ascent (`A_ex = ∑ (a_j - 1)`) Classification (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module establishes four unified all-`m`, all-odd-`q ≥ 3`
theorems in **100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports** (`Linarith` + `Ring`),
**ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**, **ZERO Baker/Rhin/PNT**,
and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_periodic_circuit_factorization_and_unique_primitive_period_reduction`)**:
   - **Exact `(k · r)`-Periodic Geometric-Series Factorization (`∀ k, r ≥ 1, ∀` odd `q ≥ 3`, BOTH signs)**:
     Whenever `(a, b)` is `r`-periodic on `m = k * r`, setting `K_0 := sumNat78 r a`, `B_0 := sumNat78 r b`,
     `S_0 := B_0 + K_0`, and `G := geomSum78 (q ^ K_0) (2 ^ S_0) k ≥ 1`:
     - `sumNat78 (k * r) a = k * K_0`, `sumNat78 (k * r) b = k * B_0`,
       `excessSum78 (k * r) a = k * excessSum78 r a`, `excessSum78 (k * r) b = k * excessSum78 r b`;
     - **`waveNum78 q (k * r) a b = G * waveNum78 q r a b`**;
     - **`2 ^ (k * S_0) - q ^ (k * K_0) = (2 ^ S_0 - q ^ K_0) * G`** (PLUS) and
       **`q ^ (k * K_0) - 2 ^ (k * S_0) = (q ^ K_0 - 2 ^ S_0) * G`** (MINUS)!
   - **Automatic Periodicity & Exact IFF Equivalence (`k * r ↔ r`, BOTH signs, BOTH Formal & Genuine `q x ± 1`)**:
     Every formal `(k * r)`-circuit (`+` or `-`) on an `r`-periodic `(a, b)` is **AUTOMATICALLY `r`-periodic in `t`**
     (`∀ j < k * r, t j = t (j % r)`) and reduces IFF to a formal `r`-circuit — and identically for
     genuine integer `HetWaveCircuitPlus78 / Minus78 q 1` (`∀ j < k * r, x j = x (j % r)`)!
   - **Computable Minimal Period `r_min := minPeriod78 m a b` & Unique Primitive-Period Reduction (`∀ m ≥ 1`)**:
     `1 ≤ r_min ≤ m`, `IsCyclicPeriod78 m a b r_min`, `∀ p, IsCyclicPeriod78 m a b p → r_min ∣ p`
     (hence **`r_min ∣ m`**), **`IsPrimitive78 r_min a b`**, and every `m`-circuit (`+` or `-`, formal or genuine)
     factors canonically into the `(m / r_min)`-fold periodic lift of a primitive `r_min`-circuit!

2. **Flagship Theorem 2 (`universal_all_m_excess_descent_envelope_and_complete_zero_baker_classification`)**:
   - **Universal All-`m` (`∀ m ≥ 1` to `+∞`!) Excess-Descent Envelope (`E := excessSum78 m b`, `A_ex := excessSum78 m a`)**:
     On EVERY positive formal circuit (`∀` odd `q ≥ 3, m ≥ 1`):
     **`q ^ (m + A_ex) < 2 ^ (2 * m + E + A_ex)`** and **`q ^ m < 2 ^ (E + 2 * m)`** (`(q / 4) ^ m < 2 ^ E`),
     unconditionally capping BOTH `m` AND `K = m + A_ex` in terms of `E` alone for ALL odd `q ≥ 5`!
   - **Complete All-`m`, All-Odd-`q ≥ 5` Zero-Baker Classification for `E = 0, 1, 2`**:
     - **`E = 0` (`∀ m ≥ 1, ∀` odd `q ≥ 5`)**: **COMPLETELY EMPTY** (even formal)!
     - **`E = 1` (`∀ m ≥ 1, ∀` odd `q ≥ 5`)**:
       - `q ≥ 9`: **EMPTY**;
       - `q = 7`: **UNIQUELY `7x + 1 {1}`** (`m = 1, a 0 = 1, b 0 = 2, t 0 = 3, x 0 = 1`);
       - `q = 5`: `m ≤ 3`, `m = 2` EMPTY, **GENUINE `5x + 1` EMPTY**, while **FORMAL `5X + 3`** has
         EXACTLY `m = 1, t = (1)` (`{1/3}`) and the `3` cyclic rotations of `m = 3, b = (2, 1, 1), t = (49, 31, 39)` (`{97/3, 61/3, 77/3}`)!
       - Combined genuine `E = 1` (`∀ m ≥ 1, ∀` odd `q ≥ 5`): **UNIQUELY `7x + 1 {1}`**!
     - **`E = 2` (`∀ m ≥ 1, ∀` odd `q ≥ 5`)**:
       - `q ≥ 17`: **EMPTY**; `q ∈ {9, 11, 13, 15}`: genuine ONLY at `q = 15, m = 1` (`15x + 1 {1}`), formal-only at `q = 9, m = 1`;
       - `q = 7`: ONLY `m = 2` (`2`-periodic lift of `7x + 1 {1}`);
       - `q = 5`: `m ≤ 6`, **ALL genuine `5x + 1` cycles** are **EXACTLY `{1, 3}` (`m = 1, a = 2, b = 3`) and `{17, 43, 27}` (`m = 2, a = (2, 1)/(1, 2), b = (2, 2)`)**!
       - **Combined Primitive Genuine `q x + 1` (`∀ m ≥ 1, ∀` odd `q ≥ 5, E ≤ 2`)**: **EXACTLY FOUR PRIMITIVE CYCLES**
         (`7x + 1 {1}`, `5x + 1 {1, 3}`, `5x + 1 {17, 43, 27}`, `15x + 1 {1}`)!

3. **Flagship Theorem 3 (`universal_dual_negative_excess_ascent_envelope_three_x_minus_one_classification_and_symmetry_breaking`)**:
   - **Exact Dual `q x - 1` Excess-Ascent Envelope (`∀` odd `q ≥ 3, m ≥ 1`)**:
     **`2 ^ (2 * m + E + A_ex) < q ^ (m + A_ex)`** and **`4 ^ m * 2 ^ A_ex < q ^ (m + A_ex)`**;
     at `q = 3` (`3x - 1`): **`4 ^ m * 2 ^ (E + A_ex) < 3 ^ (m + A_ex)`**, unconditionally capping BOTH `m` AND `E` in terms of `A_ex` alone!
   - **Complete All-`m` (`∀ m ≥ 1` to `+∞`!) Zero-Baker Classification for `3x - 1` (`A_ex ≤ 4`)**:
     - `A_ex = 0`: **EMPTY**;
     - `A_ex = 1`: **UNIQUELY `3x - 1 {5, 7}`** (`m = 1, a 0 = 2, b 0 = 1, t 0 = 1, x 0 = 5`);
     - `A_ex ≤ 4`: **EVERY `3x - 1` circuit (`∀ m ≥ 1`) is the `A_ex`-fold periodic lift of `{5, 7}`** (`m = A_ex`, `a j = 2, b j = 1, t j = 1, x j = 5`),
       hence **`{5, 7}` is the UNIQUE PRIMITIVE `3x - 1` CYCLE WITH `A_ex ≤ 4`**!
   - **Sharp Dual Symmetry Breaking & Real-Cycle Witnesses**:
     - `3x + 1` `E = 0` contrast: genuine periodic `{1}` for ALL `m ≥ 1` AND primitive rational `E = 0` signatures (`D > 0`) for ALL `m ≥ 2` (`m = 2`: `D = 5, N_0 = 7, N_1 = 17`);
     - `q ≥ 5` MINUS `A_ex = 0` contrast: genuine periodic `5x - 1 {1}` for ALL `m ≥ 1` AND `D = q ^ m - 4 ^ m > 0` for ALL odd `q ≥ 5, m ≥ 1`;
     - All `6` concrete sharpness witnesses (`7x + 1 {1}`, `5X + 3 {97, 61, 77}`, `5x + 1 {1, 3}`, `5x + 1 {17, 43, 27}`, `3x - 1 {5, 7}`, and `3x - 1 {17, 25, 37, 55, 41, 61, 91}` at `A_ex = 5`)!

4. **Flagship Theorem 4 (`wave78_mandatory_four_way_sharp_falsification`, `decide`, `0` Axioms)**:
   - Pure-kernel `decide` verification of periodic factorization, `minPeriod78`, broken-periodicity falsification,
     `E ≤ 2` (`63`-tuple exhaustive check), `A_ex ≤ 4` (`223`-tuple exhaustive check), and sharp real/rational contrasts!
-/

@[expose] public section

namespace Collatz.UniversalPeriodicCircuitFactorizationExcessDescentAndDualExcessAscentClassification

/-! ## §0. Public Definitions & Core Pure-`ℕ` Primitives -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus78 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Heterogeneous `m`-wave `q x - c` circuit (`x_j` odd, `c < (q - 2) * x_j`, `a_j ≥ 1`, `d_j ≥ 1`, exact `a_j`). -/
def HetWaveCircuitMinus78 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Formal positive `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} = q ^ a_j * t_j + (2 ^ b_j - 1)`). -/
def FormalWaveCircuitPlus78 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ b j - 1))

/-- Formal negative `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} + (2 ^ b_j - 1) = q ^ a_j * t_j`). -/
def FormalWaveCircuitMinus78 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ b j - 1) = q ^ a j * t j)

/-- Sum of `f j` over `0 ≤ j < n`. -/
def sumNat78 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumNat78 n f + f n

/-- Excess sum `∑_{j < m} (f j - 1)` (equals excess descent `E` for `f = b`, excess ascent `A_ex` for `f = a`). -/
def excessSum78 (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  sumNat78 m (fun j => f j - 1)

/-- `r`-fold cyclic left rotation modulo `m`. -/
def rotMN78 (m r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f ((j + r) % m)

/-- Horner accumulator for the universal `m`-circuit wave numerator `N_0(q, m, a, b)`. -/
def waveNumAux78 (q m : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      q ^ a k * waveNumAux78 q m a b k +
      (2 ^ b k - 1) * 2 ^ sumNat78 k (fun i => b i + a ((i + 1) % m))

/-- Universal dual-sign `m`-circuit numerator `N_0(q, m, a, b)`. -/
def waveNum78 (q m : ℕ) (a b : ℕ → ℕ) : ℕ :=
  waveNumAux78 q m a b m

/-- Geometric-series factor `∑_{j = 0}^{k - 1} X ^ (k - 1 - j) * Y ^ j` defined by pure-`ℕ` Horner recursion. -/
def geomSum78 (X Y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => X * geomSum78 X Y k + Y ^ k

/-- Cyclic shift period `p` of `(a, b)` modulo `m`. -/
def IsCyclicPeriod78 (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ j < m, a ((j + p) % m) = a j ∧ b ((j + p) % m) = b j

/-- Primitivity of an `m`-wave signature `(a, b)`: no positive cyclic shift period strictly less than `m`. -/
def IsPrimitive78 (m : ℕ) (a b : ℕ → ℕ) : Prop :=
  1 ≤ m ∧ ∀ p, 1 ≤ p → p < m → ¬ IsCyclicPeriod78 m a b p

/-- Computable Boolean check for `IsCyclicPeriod78 m a b p`. -/
def isCyclicPeriodBoolAux78 (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      isCyclicPeriodBoolAux78 m a b p k &&
      (a ((k + p) % m) == a k) &&
      (b ((k + p) % m) == b k)

/-- Computable Boolean predicate deciding `IsCyclicPeriod78 m a b p`. -/
def isCyclicPeriodBool78 (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) : Bool :=
  isCyclicPeriodBoolAux78 m a b p m

/-- Linear scan helper for computing the least positive cyclic shift period `r_min ≤ m`. -/
def findMinPeriodAux78 (m : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => m
  | r, fuel + 1 =>
      if isCyclicPeriodBool78 m a b r then r else findMinPeriodAux78 m a b (r + 1) fuel

/-- Computable minimal positive cyclic shift period `r_min` of `(a, b)` modulo `m`. -/
def minPeriod78 (m : ℕ) (a b : ℕ → ℕ) : ℕ :=
  findMinPeriodAux78 m a b 1 (m - 1)

/-- Canonical `2`-element periodic function. -/
def pairFn78 (v0 v1 : ℕ) (j : ℕ) : ℕ :=
  if j % 2 == 0 then v0 else v1

/-- Canonical `3`-element periodic function. -/
def tripleFn78 (v0 v1 v2 : ℕ) (j : ℕ) : ℕ :=
  if j % 3 == 0 then v0 else if j % 3 == 1 then v1 else v2

/-- Zero-default `List ℕ` indexing for clean pure-`ℕ` kernel verification. -/
def nthZ78 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthZ78 xs n

/-- Extract `f start, ..., f (start + n - 1)` as a `List ℕ`. -/
def toListFrom78 (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | start, n + 1 => f start :: toListFrom78 f (start + 1) n

/-- Exhaustive generator of all length-`len` compositions of positive `ℕ`s with excess sum `total`. -/
def genComps78 : ℕ → ℕ → List (List ℕ)
  | 0, total => if total == 0 then [[]] else []
  | len + 1, total =>
      (List.range (total + 1)).flatMap fun x =>
        (genComps78 len (total - x)).map fun rest => (x + 1) :: rest

/-- Exhaustive kernel predicate for `q = 5, E = 2` genuine integer `5x + 1` cycles (`m ≤ 6`). -/
def checkFiveE2GenuineEntry78 (m : ℕ) (al bl : List ℕ) : Bool :=
  let a := nthZ78 al
  let b := nthZ78 bl
  let K := sumNat78 m a
  let B := sumNat78 m b
  let S := B + K
  if 5 ^ K < 2 ^ S then
    let D := 2 ^ S - 5 ^ K
    let N0 := waveNum78 5 m a b
    if N0 % D == 0 then
      let t0 := N0 / D
      let X0 := 2 ^ a 0 * t0 - 1
      if t0 % 2 == 1 && X0 % 3 == 0 then
        (al == [2] && bl == [3]) ||
        (al == [2, 1] && bl == [2, 2]) ||
        (al == [1, 2] && bl == [2, 2])
      else true
    else true
  else true

/-- Exhaustive kernel checker over all `63` `q = 5, E = 2` candidate tuples (`m = 1..6`). -/
def checkFiveE2GenuineAll78 : Bool :=
  ([(1, 1), (2, 1), (3, 0), (4, 0), (5, 0), (6, 0)] : List (ℕ × ℕ)).all fun p =>
    let m := p.1
    let aMax := p.2
    (genComps78 m 2).all fun bl =>
      (List.range (aMax + 1)).all fun aEx =>
        (genComps78 m aEx).all fun al =>
          checkFiveE2GenuineEntry78 m al bl

/-- Exhaustive kernel predicate for `3x - 1` (`q = 3`, MINUS) circuits with `1 ≤ A_ex ≤ 4`. -/
def checkThreeMinusAexEntry78 (aEx m : ℕ) (al bl : List ℕ) : Bool :=
  let a := nthZ78 al
  let b := nthZ78 bl
  let K := sumNat78 m a
  let B := sumNat78 m b
  let S := B + K
  if 2 ^ S < 3 ^ K then
    let D := 3 ^ K - 2 ^ S
    let N0 := waveNum78 3 m a b
    if N0 % D == 0 then
      let t0 := N0 / D
      if t0 % 2 == 1 then
        (m == aEx) && (al == List.replicate m 2) && (bl == List.replicate m 1) && (t0 == 1)
      else true
    else true
  else true

/-- Exhaustive kernel checker over all `223` `3x - 1, 1 ≤ A_ex ≤ 4` candidate tuples (`m = 1..5`). -/
def checkThreeMinusAexLe4All78 : Bool :=
  ([ (1, 1, 0),
     (2, 1, 0), (2, 2, 0),
     (3, 1, 1), (3, 2, 0), (3, 3, 0), (3, 4, 0),
     (4, 1, 1), (4, 2, 1), (4, 3, 1), (4, 4, 0), (4, 5, 0) ] : List (ℕ × ℕ × ℕ)).all fun spec =>
    let aEx := spec.1
    let m := spec.2.1
    let eMax := spec.2.2
    (genComps78 m aEx).all fun al =>
      (List.range (eMax + 1)).all fun eVal =>
        (genComps78 m eVal).all fun bl =>
          checkThreeMinusAexEntry78 aEx m al bl

/-! ## §1. Core Pure-`ℕ` Arithmetic, `sumNat78`, `waveNum78`, & Bridge Lemmas -/

private theorem sumNat78_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    sumNat78 n f = sumNat78 n g := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [sumNat78]
    rw [ih (fun j hj => h j (by omega)), h r (by omega)]

private theorem sumNat78_add (n : ℕ) (f g : ℕ → ℕ) :
    sumNat78 n (fun j => f j + g j) = sumNat78 n f + sumNat78 n g := by
  induction n with
  | zero => rfl
  | succ r ih => simp only [sumNat78, ih]; ring

private theorem sumNat78_const (n c : ℕ) :
    sumNat78 n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat78]
  | succ r ih => simp only [sumNat78, ih]; ring

private theorem sumNat78_shift (n : ℕ) (v : ℕ → ℕ) :
    v 0 + sumNat78 n (fun j => v (j + 1)) = sumNat78 (n + 1) v := by
  induction n with
  | zero => simp only [sumNat78]; omega
  | succ r ih =>
    change v 0 + (sumNat78 r (fun j => v (j + 1)) + v (r + 1)) = sumNat78 (r + 1) v + v (r + 1)
    omega

private theorem sumNat78_rot1 {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat78 m (fun i => f ((i + 1) % m)) = sumNat78 m f := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  simp only [sumNat78]
  have hhead : sumNat78 r (fun i => f ((i + 1) % (r + 1))) = sumNat78 r (fun i => f (i + 1)) :=
    sumNat78_congr (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
  have hlast : f ((r + 1) % (r + 1)) = f 0 := by simp
  rw [hhead, hlast, add_comm, sumNat78_shift]
  rfl

private theorem sumNat78_rotMN {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (f : ℕ → ℕ) :
    sumNat78 m (rotMN78 m r f) = sumNat78 m f := by
  induction r with
  | zero => exact sumNat78_congr (fun j hj => by unfold rotMN78; rw [add_zero, Nat.mod_eq_of_lt hj])
  | succ k ih =>
    have hstep : rotMN78 m (k + 1) f = fun j => rotMN78 m k f ((j + 1) % m) := by
      funext j
      unfold rotMN78
      have hmod : ((j + 1) % m + k) % m = (j + (k + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + k = j + (k + 1) by omega]
      rw [hmod]
    rw [hstep, sumNat78_rot1 hm, ih]

private theorem sumNat78_c_eq_b_add_a {m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℕ) :
    sumNat78 m (fun i => b i + a ((i + 1) % m)) = sumNat78 m b + sumNat78 m a := by
  rw [sumNat78_add, sumNat78_rot1 hm]

private theorem excessSum78_add_m {m : ℕ} {f : ℕ → ℕ} (hf : ∀ j < m, 1 ≤ f j) :
    excessSum78 m f + m = sumNat78 m f := by
  unfold excessSum78
  have h1 : sumNat78 m (fun j => f j - 1) + sumNat78 m (fun _ => 1) =
      sumNat78 m (fun j => (f j - 1) + 1) := (sumNat78_add m _ _).symm
  rw [sumNat78_const, mul_one] at h1
  rw [h1]
  exact sumNat78_congr (fun j hj => by have := hf j hj; omega)

private theorem excessSum78_eq_zero_iff {m : ℕ} {f : ℕ → ℕ} (hf : ∀ j < m, 1 ≤ f j) :
    excessSum78 m f = 0 ↔ ∀ j < m, f j = 1 := by
  unfold excessSum78
  induction m with
  | zero => simp [sumNat78]
  | succ r ih =>
    simp only [sumNat78]
    have ihr := ih (fun j hj => hf j (by omega))
    constructor
    · intro h0 j hj
      have hsum0 : sumNat78 r (fun j => f j - 1) = 0 := by omega
      have hlast0 : f r - 1 = 0 := by omega
      by_cases hlt : j < r
      · exact ihr.mp hsum0 j hlt
      · have hjr : j = r := by omega
        subst hjr
        have hfr := hf j (by omega)
        omega
    · intro hall
      have hsum0 : sumNat78 r (fun j => f j - 1) = 0 :=
        ihr.mpr (fun j hj => hall j (by omega))
      have hlast : f r = 1 := hall r (by omega)
      omega

private theorem waveNumAux78_congr {q m : ℕ} {a1 b1 a2 b2 : ℕ → ℕ}
    (ha : ∀ j < m, a1 j = a2 j) (hb : ∀ j < m, b1 j = b2 j) :
    ∀ k ≤ m, waveNumAux78 q m a1 b1 k = waveNumAux78 q m a2 b2 k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ r ih =>
    have hr : r < m := by omega
    simp only [waveNumAux78]
    rw [ha r hr, hb r hr, ih (by omega)]
    have hsum : sumNat78 r (fun i => b1 i + a1 ((i + 1) % m)) =
        sumNat78 r (fun i => b2 i + a2 ((i + 1) % m)) :=
      sumNat78_congr (fun i hi => by
        rw [hb i (by omega), ha ((i + 1) % m) (Nat.mod_lt _ (by omega))])
    rw [hsum]

private theorem waveNum78_congr {q m : ℕ} {a1 b1 a2 b2 : ℕ → ℕ}
    (ha : ∀ j < m, a1 j = a2 j) (hb : ∀ j < m, b1 j = b2 j) :
    waveNum78 q m a1 b1 = waveNum78 q m a2 b2 :=
  waveNumAux78_congr ha hb m (le_refl m)

private theorem waveNum78_pos {q m : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hb : ∀ j < m, 1 ≤ b j) : 1 ≤ waveNum78 q m a b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  unfold waveNum78
  simp only [waveNumAux78]
  have hbr : 1 ≤ b r := hb r (by omega)
  have h2b : 2 ≤ 2 ^ b r := by
    have : 2 ^ 1 ≤ 2 ^ b r := Nat.pow_le_pow_right (by omega) hbr; omega
  have h2b1 : 1 ≤ 2 ^ b r - 1 := by omega
  have hpow : 1 ≤ 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % r.succ)) :=
    Nat.one_le_pow _ _ (by omega)
  have hmul : 1 ≤ (2 ^ b r - 1) * 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % r.succ)) :=
    Nat.mul_le_mul h2b1 hpow
  omega

private theorem two_pow_even_78 {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  omega

private theorem sub_dvd_pow_sub_pow_78 {u v : ℕ} (huv : v ≤ u) :
    ∀ n, (u - v) ∣ (u ^ n - v ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hle : v ^ k ≤ u ^ k := Nat.pow_le_pow_left huv k
    refine ⟨u * w + v ^ k, ?_⟩
    have h1 : (u - v) * (u * w + v ^ k) = u * ((u - v) * w) + (u - v) * v ^ k := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib]
    have h2 : (u - v) * v ^ k + v * v ^ k = u * v ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel huv]
    have h3 : u ^ (k + 1) = u * u ^ k := by rw [pow_succ]; ring
    have h4 : v ^ (k + 1) = v * v ^ k := by rw [pow_succ]; ring
    have h5 : u * v ^ k ≤ u * u ^ k := Nat.mul_le_mul_left u hle
    omega

private theorem formal_plus_rotMN_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus78 q m t a b) (r : ℕ) :
    FormalWaveCircuitPlus78 q m (rotMN78 m r t) (rotMN78 m r a) (rotMN78 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN78
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem formal_minus_rotMN_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus78 q m t a b) (r : ℕ) :
    FormalWaveCircuitMinus78 q m (rotMN78 m r t) (rotMN78 m r a) (rotMN78 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN78
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem formal_plus_loop_eq_78 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus78 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat78 k (fun i => b i + a ((i + 1) % m)) * t (k % m) =
        q ^ sumNat78 k a * t 0 + waveNumAux78 q m a b k := by
  intro k hk
  induction k with
  | zero => simp [sumNat78, waveNumAux78, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat78, waveNumAux78]
    calc 2 ^ (sumNat78 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m)
        = 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m)) := by rw [pow_add]; ring
      _ = 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r + (2 ^ b r - 1)) := by
            rw [hstep]
      _ = q ^ a r * (2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) * t r) +
            (2 ^ b r - 1) * 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) := by ring
      _ = q ^ a r * (q ^ sumNat78 r a * t 0 + waveNumAux78 q m a b r) +
            (2 ^ b r - 1) * 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) := by rw [hih]
      _ = q ^ (sumNat78 r a + a r) * t 0 +
            (q ^ a r * waveNumAux78 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m))) := by
            rw [pow_add]; ring

private theorem formal_minus_loop_eq_78 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus78 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat78 k (fun i => b i + a ((i + 1) % m)) * t (k % m) + waveNumAux78 q m a b k =
        q ^ sumNat78 k a * t 0 := by
  intro k hk
  induction k with
  | zero => simp [sumNat78, waveNumAux78, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat78, waveNumAux78]
    calc 2 ^ (sumNat78 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m) +
            (q ^ a r * waveNumAux78 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)))
        = 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m) + (2 ^ b r - 1)) +
          q ^ a r * waveNumAux78 q m a b r := by rw [pow_add]; ring
      _ = 2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r) +
          q ^ a r * waveNumAux78 q m a b r := by rw [hstep]
      _ = q ^ a r * (2 ^ sumNat78 r (fun i => b i + a ((i + 1) % m)) * t r + waveNumAux78 q m a b r) := by ring
      _ = q ^ a r * (q ^ sumNat78 r a * t 0) := by rw [hih]
      _ = q ^ (sumNat78 r a + a r) * t 0 := by rw [pow_add]; ring

private theorem formal_plus_full_eq_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus78 q m t a b) :
    q ^ sumNat78 m a < 2 ^ (sumNat78 m b + sumNat78 m a) ∧
    (2 ^ (sumNat78 m b + sumNat78 m a) - q ^ sumNat78 m a) * t 0 = waveNum78 q m a b := by
  have hloop := formal_plus_loop_eq_78 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat78_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum78 q m a b := waveNum78_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have ht0 : 1 ≤ t 0 := (hF.1 0 (by omega)).1
  have hlt : q ^ sumNat78 m a < 2 ^ (sumNat78 m b + sumNat78 m a) := by
    by_contra hge
    have hle : 2 ^ (sumNat78 m b + sumNat78 m a) ≤ q ^ sumNat78 m a := by omega
    have hmul : 2 ^ (sumNat78 m b + sumNat78 m a) * t 0 ≤ q ^ sumNat78 m a * t 0 :=
      Nat.mul_le_mul_right (t 0) hle
    unfold waveNum78 at hNpos
    omega
  refine ⟨hlt, ?_⟩
  rw [Nat.mul_sub_right_distrib]
  unfold waveNum78
  omega

private theorem formal_minus_full_eq_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus78 q m t a b) :
    2 ^ (sumNat78 m b + sumNat78 m a) < q ^ sumNat78 m a ∧
    (q ^ sumNat78 m a - 2 ^ (sumNat78 m b + sumNat78 m a)) * t 0 = waveNum78 q m a b := by
  have hloop := formal_minus_loop_eq_78 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat78_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum78 q m a b := waveNum78_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have hlt : 2 ^ (sumNat78 m b + sumNat78 m a) < q ^ sumNat78 m a := by
    by_contra hge
    have hle : q ^ sumNat78 m a ≤ 2 ^ (sumNat78 m b + sumNat78 m a) := by omega
    have hmul : q ^ sumNat78 m a * t 0 ≤ 2 ^ (sumNat78 m b + sumNat78 m a) * t 0 :=
      Nat.mul_le_mul_right (t 0) hle
    unfold waveNum78 at hNpos
    omega
  refine ⟨hlt, ?_⟩
  rw [Nat.mul_sub_right_distrib]
  unfold waveNum78
  omega

private theorem formal_plus_node_eq_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus78 q m t a b) (j : ℕ) (hj : j < m) :
    (2 ^ (sumNat78 m b + sumNat78 m a) - q ^ sumNat78 m a) * t j =
      waveNum78 q m (rotMN78 m j a) (rotMN78 m j b) := by
  have hrot := formal_plus_rotMN_78 hm hF j
  have hfull := (formal_plus_full_eq_78 hm hrot).2
  rw [sumNat78_rotMN hm j a, sumNat78_rotMN hm j b] at hfull
  have ht0 : rotMN78 m j t 0 = t j := by unfold rotMN78; rw [zero_add, Nat.mod_eq_of_lt hj]
  rwa [ht0] at hfull

private theorem formal_minus_node_eq_78 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus78 q m t a b) (j : ℕ) (hj : j < m) :
    (q ^ sumNat78 m a - 2 ^ (sumNat78 m b + sumNat78 m a)) * t j =
      waveNum78 q m (rotMN78 m j a) (rotMN78 m j b) := by
  have hrot := formal_minus_rotMN_78 hm hF j
  have hfull := (formal_minus_full_eq_78 hm hrot).2
  rw [sumNat78_rotMN hm j a, sumNat78_rotMN hm j b] at hfull
  have ht0 : rotMN78 m j t 0 = t j := by unfold rotMN78; rw [zero_add, Nat.mod_eq_of_lt hj]
  rwa [ht0] at hfull

/-! ### Exact `HetWaveCircuit q 1 ↔ FormalWaveCircuit` Bridges (BOTH Signs) -/

private theorem genuine_plus_to_formal_78 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    {x a b : ℕ → ℕ} (hb : ∀ j < m, 1 ≤ b j)
    (hH : HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1)) :
    FormalWaveCircuitPlus78 q m (fun j => ((q - 2) * x j + 1) / 2 ^ a j) a b ∧
    (∀ j < m, (q - 2) * x j + 1 = 2 ^ a j * (((q - 2) * x j + 1) / 2 ^ a j)) := by
  set t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
  have hmul_eq : ∀ j < m, (q - 2) * x j + 1 = 2 ^ a j * t j := fun j hj =>
    (Nat.mul_div_cancel' (hH.2.2.1 j hj)).symm
  refine ⟨⟨?_, ?_⟩, hmul_eq⟩
  · intro j hj
    have hp := hH.1 j hj
    have hbj := hb j hj
    have hnot := hH.2.2.2 j hj
    have hm_eq := hmul_eq j hj
    have ht_odd : t j % 2 = 1 := by
      by_contra hne
      have hev : t j % 2 = 0 := by omega
      apply hnot
      refine ⟨t j / 2, ?_⟩
      rw [hm_eq, pow_succ]
      have : t j = 2 * (t j / 2) := by omega
      calc 2 ^ a j * t j = 2 ^ a j * (2 * (t j / 2)) := by rw [← this]
        _ = 2 ^ a j * 2 * (t j / 2) := by ring
    have ht_pos : 1 ≤ t j := by omega
    exact ⟨ht_pos, ht_odd, hp.2.2.1, hbj⟩
  · intro j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hrec := hH.2.1 j hj
    have hmj := hmul_eq j hj
    have hmn := hmul_eq _ hnxt
    have hgeom : (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) = q ^ a j - 2 ^ a j := by
      rw [one_mul]
      exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_78 (by omega : 2 ≤ q) (a j))
    have hmul_rec : (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m)) =
        (q - 2) * (q ^ a j * x j) + (q ^ a j - 2 ^ a j) := by
      calc (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m))
          = (q - 2) * (q ^ a j * x j + 1 * (q ^ a j - 2 ^ a j) / (q - 2)) := by rw [hrec]
        _ = (q - 2) * (q ^ a j * x j) + (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) := by
              rw [Nat.mul_add]
        _ = (q - 2) * (q ^ a j * x j) + (q ^ a j - 2 ^ a j) := by rw [hgeom]
    rw [show a j + (b j + 1) - 1 = a j + b j by omega] at hmul_rec
    have hle_pow : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have hLHS : 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) =
        (q - 2) * (2 ^ (a j + b j) * x ((j + 1) % m)) + 2 ^ (a j + b j) := by
      calc 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m))
          = 2 ^ (a j + b j) * ((q - 2) * x ((j + 1) % m) + 1) := by rw [← hmn]
        _ = (q - 2) * (2 ^ (a j + b j) * x ((j + 1) % m)) + 2 ^ (a j + b j) := by ring
    have hRHS : q ^ a j * (2 ^ a j * t j) =
        (q - 2) * (q ^ a j * x j) + q ^ a j := by
      calc q ^ a j * (2 ^ a j * t j)
          = q ^ a j * ((q - 2) * x j + 1) := by rw [← hmj]
        _ = (q - 2) * (q ^ a j * x j) + q ^ a j := by ring
    have h2ab : 2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) =
        2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) := by
      rw [pow_add, pow_add]; ring
    have h2qa : 2 ^ a j * (q ^ a j * t j) = q ^ a j * (2 ^ a j * t j) := by ring
    have h2sub : 2 ^ a j * (2 ^ b j - 1) + 2 ^ a j = 2 ^ (a j + b j) := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]
      have : 2 ^ a j ≤ 2 ^ a j * 2 ^ b j := Nat.le_mul_of_pos_right _ (by omega)
      omega
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
    rw [h2ab, Nat.mul_add, h2qa]
    omega

private theorem genuine_minus_to_formal_78 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    {x a b : ℕ → ℕ} (hb : ∀ j < m, 1 ≤ b j)
    (hH : HetWaveCircuitMinus78 q 1 m x a (fun j => b j + 1)) :
    FormalWaveCircuitMinus78 q m (fun j => ((q - 2) * x j - 1) / 2 ^ a j) a b ∧
    (∀ j < m, (q - 2) * x j = 2 ^ a j * (((q - 2) * x j - 1) / 2 ^ a j) + 1) := by
  set t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
  have hmul_eq : ∀ j < m, (q - 2) * x j = 2 ^ a j * t j + 1 := fun j hj => by
    have hlt := (hH.1 j hj).2.2.1
    have hdiv := Nat.mul_div_cancel' (hH.2.2.1 j hj)
    dsimp only [t]
    omega
  refine ⟨⟨?_, ?_⟩, hmul_eq⟩
  · intro j hj
    have hp := hH.1 j hj
    have hbj := hb j hj
    have hnot := hH.2.2.2 j hj
    have hm_eq := hmul_eq j hj
    have ht_odd : t j % 2 = 1 := by
      by_contra hne
      have hev : t j % 2 = 0 := by omega
      apply hnot
      refine ⟨t j / 2, ?_⟩
      have hsub : (q - 2) * x j - 1 = 2 ^ a j * t j := by omega
      rw [hsub, pow_succ]
      have : t j = 2 * (t j / 2) := by omega
      calc 2 ^ a j * t j = 2 ^ a j * (2 * (t j / 2)) := by rw [← this]
        _ = 2 ^ a j * 2 * (t j / 2) := by ring
    exact ⟨by omega, ht_odd, hp.2.2.2.1, hbj⟩
  · intro j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hrec := hH.2.1 j hj
    have hmj := hmul_eq j hj
    have hmn := hmul_eq _ hnxt
    have hgeom : (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) = q ^ a j - 2 ^ a j := by
      rw [one_mul]
      exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_78 (by omega : 2 ≤ q) (a j))
    have hmul_rec : (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) =
        (q - 2) * (q ^ a j * x j) := by
      calc (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j)
          = (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m)) +
            (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) := by rw [hgeom]
        _ = (q - 2) * (2 ^ (a j + (b j + 1) - 1) * x ((j + 1) % m) +
            1 * (q ^ a j - 2 ^ a j) / (q - 2)) := by rw [← Nat.mul_add]
        _ = (q - 2) * (q ^ a j * x j) := by rw [hrec]
    rw [show a j + (b j + 1) - 1 = a j + b j by omega] at hmul_rec
    have hle_pow : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have hLHS : (q - 2) * (2 ^ (a j + b j) * x ((j + 1) % m)) =
        2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) + 2 ^ (a j + b j) := by
      calc (q - 2) * (2 ^ (a j + b j) * x ((j + 1) % m))
          = 2 ^ (a j + b j) * ((q - 2) * x ((j + 1) % m)) := by ring
        _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) := by rw [hmn]
        _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) + 2 ^ (a j + b j) := by ring
    have hRHS : (q - 2) * (q ^ a j * x j) =
        q ^ a j * (2 ^ a j * t j) + q ^ a j := by
      calc (q - 2) * (q ^ a j * x j)
          = q ^ a j * ((q - 2) * x j) := by ring
        _ = q ^ a j * (2 ^ a j * t j + 1) := by rw [hmj]
        _ = q ^ a j * (2 ^ a j * t j) + q ^ a j := by ring
    have h2ab : 2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) =
        2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) := by
      rw [pow_add, pow_add]; ring
    have h2qa : 2 ^ a j * (q ^ a j * t j) = q ^ a j * (2 ^ a j * t j) := by ring
    have h2sub : 2 ^ a j * (2 ^ b j - 1) + 2 ^ a j = 2 ^ (a j + b j) := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]
      have : 2 ^ a j ≤ 2 ^ a j * 2 ^ b j := Nat.le_mul_of_pos_right _ (by omega)
      omega
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
    rw [Nat.mul_add, h2ab, h2qa]
    omega

private theorem formal_plus_dvd_to_genuine_78 {q m : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitPlus78 q m t a b)
    (hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j - 1)) :
    HetWaveCircuitPlus78 q 1 m (fun j => (2 ^ a j * t j - 1) / (q - 2)) a (fun j => b j + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := hF.1 j hj
    have hmul : (q - 2) * ((2 ^ a j * t j - 1) / (q - 2)) = 2 ^ a j * t j - 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hprod_ge2 : 2 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    have h2ev : (2 ^ a j * t j) % 2 = 0 := by rw [Nat.mul_mod, two_pow_even_78 hp.2.2.1]; simp
    have hX_odd : (2 ^ a j * t j - 1) % 2 = 1 := by omega
    have hx_odd : ((2 ^ a j * t j - 1) / (q - 2)) % 2 = 1 := by
      by_contra hne
      have h0 : ((2 ^ a j * t j - 1) / (q - 2)) % 2 = 0 := by omega
      have hprod0 : ((q - 2) * ((2 ^ a j * t j - 1) / (q - 2))) % 2 = 0 := by
        rw [Nat.mul_mod, h0]; simp
      rw [hmul] at hprod0
      omega
    have hx_pos : 1 ≤ (2 ^ a j * t j - 1) / (q - 2) := by
      rcases Nat.eq_zero_or_pos ((2 ^ a j * t j - 1) / (q - 2)) with h0 | hpos <;> omega
    dsimp only
    exact ⟨hx_pos, hx_odd, hp.2.2.1, by omega⟩
  · intro j hj
    have hp := hF.1 j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hpn := hF.1 ((j + 1) % m) hnxt
    have hrec := hF.2 j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j - 1) / (q - 2)) = 2 ^ a j * t j - 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have hmul_n : (q - 2) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1) / (q - 2)) =
        2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1 := Nat.mul_div_cancel' (hdvd _ hnxt)
    have hgeom : (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) = q ^ a j - 2 ^ a j := by
      rw [one_mul]; exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_78 (by omega : 2 ≤ q) (a j))
    dsimp only
    rw [show a j + (b j + 1) - 1 = a j + b j by omega]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2)
    rw [Nat.mul_add, hgeom]
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have h2an_ge2 : 2 ≤ 2 ^ a ((j + 1) % m) := by
      have : 2 ^ 1 ≤ 2 ^ a ((j + 1) % m) := Nat.pow_le_pow_right (by omega) hpn.2.2.1; omega
    have hX_ge1 : 1 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    have hXn_ge1 : 1 ≤ 2 ^ a ((j + 1) % m) * t ((j + 1) % m) := by
      have := Nat.mul_le_mul h2an_ge2 hpn.1; omega
    have hle_pow : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have h2a_le : 2 ^ a j ≤ 2 ^ (a j + b j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hl : (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1) / (q - 2))) =
        2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) - 2 ^ (a j + b j) := by
      calc (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1) / (q - 2)))
          = 2 ^ (a j + b j) * ((q - 2) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1) / (q - 2))) := by ring
        _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) - 1) := by rw [hmul_n]
        _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) - 2 ^ (a j + b j) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
        _ = 2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) - 2 ^ (a j + b j) := by
              congr 1; rw [pow_add, pow_add]; ring
    have hr : (q - 2) * (q ^ a j * ((2 ^ a j * t j - 1) / (q - 2))) + (q ^ a j - 2 ^ a j) =
        2 ^ a j * (q ^ a j * t j) - 2 ^ a j := by
      have h1 : (q - 2) * (q ^ a j * ((2 ^ a j * t j - 1) / (q - 2))) =
          q ^ a j * (2 ^ a j * t j - 1) := by
        calc (q - 2) * (q ^ a j * ((2 ^ a j * t j - 1) / (q - 2)))
            = q ^ a j * ((q - 2) * ((2 ^ a j * t j - 1) / (q - 2))) := by ring
          _ = q ^ a j * (2 ^ a j * t j - 1) := by rw [hmul_j]
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
      have hqge : q ^ a j ≤ q ^ a j * (2 ^ a j * t j) := by
        have := Nat.mul_le_mul_left (q ^ a j) hX_ge1; omega
      have hcomm : q ^ a j * (2 ^ a j * t j) = 2 ^ a j * (q ^ a j * t j) := by ring
      rw [hcomm] at hqge ⊢
      omega
    rw [hl, hr, hrec, Nat.mul_add]
    have hmul_sub : 2 ^ a j * (2 ^ b j - 1) = 2 ^ (a j + b j) - 2 ^ a j := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]
    rw [hmul_sub]
    omega
  · intro j hj
    have hp := hF.1 j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j - 1) / (q - 2)) = 2 ^ a j * t j - 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hge1 : 1 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    dsimp only
    rw [hmul_j, show 2 ^ a j * t j - 1 + 1 = 2 ^ a j * t j by omega]
    exact ⟨t j, rfl⟩
  · intro j hj hdiv
    have hp := hF.1 j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j - 1) / (q - 2)) = 2 ^ a j * t j - 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hge1 : 1 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    dsimp only at hdiv
    rw [hmul_j, show 2 ^ a j * t j - 1 + 1 = 2 ^ a j * t j by omega, pow_succ] at hdiv
    rcases hdiv with ⟨k, hk⟩
    have hcancel : t j = 2 * k := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
      calc 2 ^ a j * t j = 2 ^ a j * 2 * k := hk
        _ = 2 ^ a j * (2 * k) := by ring
    omega

private theorem formal_minus_dvd_to_genuine_78 {q m : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitMinus78 q m t a b)
    (hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j + 1)) :
    HetWaveCircuitMinus78 q 1 m (fun j => (2 ^ a j * t j + 1) / (q - 2)) a (fun j => b j + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := hF.1 j hj
    have hmul : (q - 2) * ((2 ^ a j * t j + 1) / (q - 2)) = 2 ^ a j * t j + 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hprod_ge2 : 2 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    have h2ev : (2 ^ a j * t j) % 2 = 0 := by rw [Nat.mul_mod, two_pow_even_78 hp.2.2.1]; simp
    have hX_odd : (2 ^ a j * t j + 1) % 2 = 1 := by omega
    have hx_odd : ((2 ^ a j * t j + 1) / (q - 2)) % 2 = 1 := by
      by_contra hne
      have h0 : ((2 ^ a j * t j + 1) / (q - 2)) % 2 = 0 := by omega
      have hprod0 : ((q - 2) * ((2 ^ a j * t j + 1) / (q - 2))) % 2 = 0 := by
        rw [Nat.mul_mod, h0]; simp
      rw [hmul] at hprod0
      omega
    have hx_pos : 1 ≤ (2 ^ a j * t j + 1) / (q - 2) := by
      rcases Nat.eq_zero_or_pos ((2 ^ a j * t j + 1) / (q - 2)) with h0 | hpos <;> omega
    dsimp only
    exact ⟨hx_pos, hx_odd, by omega, hp.2.2.1, by omega⟩
  · intro j hj
    have hp := hF.1 j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hrec := hF.2 j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j + 1) / (q - 2)) = 2 ^ a j * t j + 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have hmul_n : (q - 2) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2)) =
        2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1 := Nat.mul_div_cancel' (hdvd _ hnxt)
    have hgeom : (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) = q ^ a j - 2 ^ a j := by
      rw [one_mul]; exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_78 (by omega : 2 ≤ q) (a j))
    dsimp only
    rw [show a j + (b j + 1) - 1 = a j + b j by omega]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2)
    rw [Nat.mul_add, hgeom]
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have hle_pow : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have h2a_le : 2 ^ a j ≤ 2 ^ (a j + b j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hl : (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2))) =
        2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) + 2 ^ (a j + b j) := by
      calc (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2)))
          = 2 ^ (a j + b j) * ((q - 2) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2))) := by ring
        _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) := by rw [hmul_n]
        _ = 2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) + 2 ^ (a j + b j) := by
              rw [pow_add, pow_add]; ring
    have hr : (q - 2) * (q ^ a j * ((2 ^ a j * t j + 1) / (q - 2))) =
        2 ^ a j * (q ^ a j * t j) + q ^ a j := by
      calc (q - 2) * (q ^ a j * ((2 ^ a j * t j + 1) / (q - 2)))
          = q ^ a j * ((q - 2) * ((2 ^ a j * t j + 1) / (q - 2))) := by ring
        _ = q ^ a j * (2 ^ a j * t j + 1) := by rw [hmul_j]
        _ = 2 ^ a j * (q ^ a j * t j) + q ^ a j := by ring
    have hmul_sub : 2 ^ a j * (2 ^ b j - 1) = 2 ^ (a j + b j) - 2 ^ a j := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]
    rw [hl, hr, ← hrec, Nat.mul_add, hmul_sub]
    omega
  · intro j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j + 1) / (q - 2)) = 2 ^ a j * t j + 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    dsimp only
    rw [hmul_j, show 2 ^ a j * t j + 1 - 1 = 2 ^ a j * t j by omega]
    exact ⟨t j, rfl⟩
  · intro j hj hdiv
    have hp := hF.1 j hj
    have hmul_j : (q - 2) * ((2 ^ a j * t j + 1) / (q - 2)) = 2 ^ a j * t j + 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    dsimp only at hdiv
    rw [hmul_j, show 2 ^ a j * t j + 1 - 1 = 2 ^ a j * t j by omega, pow_succ] at hdiv
    rcases hdiv with ⟨k, hk⟩
    have hcancel : t j = 2 * k := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
      calc 2 ^ a j * t j = 2 ^ a j * 2 * k := hk
        _ = 2 ^ a j * (2 * k) := by ring
    omega

/-! ## §2. Pillar 1 — `(k · r)`-Periodic Geometric-Series Factorization & Minimal Period Theory -/

private theorem geomSum78_pos {X Y k : ℕ} (hk : 1 ≤ k) (hY : 1 ≤ Y) :
    1 ≤ geomSum78 X Y k := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
  simp only [geomSum78]
  have hYj : 1 ≤ Y ^ j := Nat.one_le_pow j Y (by omega)
  omega

private theorem geomSum78_mul_sub_right {X Y : ℕ} (hXY : X ≤ Y) :
    ∀ k, X ^ k + (Y - X) * geomSum78 X Y k = Y ^ k := by
  intro k
  induction k with
  | zero => simp [geomSum78]
  | succ r ih =>
    simp only [geomSum78]
    have hle : X ^ r ≤ Y ^ r := Nat.pow_le_pow_left hXY r
    have h1 : (Y - X) * (X * geomSum78 X Y r + Y ^ r) =
        X * ((Y - X) * geomSum78 X Y r) + (Y - X) * Y ^ r := by ring
    have h2 : (Y - X) * Y ^ r + X * Y ^ r = Y * Y ^ r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hXY]
    have h3 : X ^ (r + 1) = X * X ^ r := by rw [pow_succ]; ring
    have h4 : Y ^ (r + 1) = Y * Y ^ r := by rw [pow_succ]; ring
    have h5 : X * (X ^ r + (Y - X) * geomSum78 X Y r) = X * Y ^ r := by rw [ih]
    rw [h1, h3, h4]
    linarith

private theorem geomSum78_mul_sub_left {X Y : ℕ} (hYX : Y ≤ X) :
    ∀ k, Y ^ k + (X - Y) * geomSum78 X Y k = X ^ k := by
  intro k
  induction k with
  | zero => simp [geomSum78]
  | succ r ih =>
    simp only [geomSum78]
    have h1 : (X - Y) * (X * geomSum78 X Y r + Y ^ r) =
        X * ((X - Y) * geomSum78 X Y r) + (X - Y) * Y ^ r := by ring
    have h2 : (X - Y) * Y ^ r + Y * Y ^ r = X * Y ^ r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hYX]
    have h3 : X ^ (r + 1) = X * X ^ r := by rw [pow_succ]; ring
    have h4 : Y ^ (r + 1) = Y * Y ^ r := by rw [pow_succ]; ring
    have h5 : X * (Y ^ r + (X - Y) * geomSum78 X Y r) = X * X ^ r := by rw [ih]
    rw [h1, h3, h4]
    linarith

private theorem isCyclicPeriod78_self (m : ℕ) (a b : ℕ → ℕ) :
    IsCyclicPeriod78 m a b m := by
  intro j hj
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

private theorem isCyclicPeriod78_zero (m : ℕ) (a b : ℕ → ℕ) :
    IsCyclicPeriod78 m a b 0 := by
  intro j hj
  rw [add_zero, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

private theorem isCyclicPeriod78_add {m p q : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hp : IsCyclicPeriod78 m a b p) (hq : IsCyclicPeriod78 m a b q) :
    IsCyclicPeriod78 m a b (p + q) := by
  intro j hj
  have hj' : (j + p) % m < m := Nat.mod_lt _ (by omega)
  have hmod : ((j + p) % m + q) % m = (j + (p + q)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + p + q = j + (p + q) by omega]
  have h1 := hp j hj
  have h2 := hq ((j + p) % m) hj'
  rw [hmod] at h2
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem isCyclicPeriod78_mul {m p : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hp : IsCyclicPeriod78 m a b p) : ∀ c, IsCyclicPeriod78 m a b (c * p) := by
  intro c
  induction c with
  | zero => simpa using isCyclicPeriod78_zero m a b
  | succ k ih =>
    rw [show (k + 1) * p = k * p + p by ring]
    exact isCyclicPeriod78_add hm ih hp

private theorem isCyclicPeriod78_sub {m p q : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hp : IsCyclicPeriod78 m a b p) (hq : IsCyclicPeriod78 m a b q) (hpq : p ≤ q) :
    IsCyclicPeriod78 m a b (q - p) := by
  intro j hj
  set k := (j + (q - p)) % m
  have hk : k < m := Nat.mod_lt _ (by omega)
  have hmod : (k + p) % m = (j + q) % m := by
    dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (q - p) + p = j + q by omega]
  have h1 := hp k hk
  have h2 := hq j hj
  rw [hmod] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

private theorem isCyclicPeriod78_mod {m p q : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hp : IsCyclicPeriod78 m a b p) (hq : IsCyclicPeriod78 m a b q) :
    IsCyclicPeriod78 m a b (p % q) := by
  have hmul : IsCyclicPeriod78 m a b ((p / q) * q) := isCyclicPeriod78_mul hm hq (p / q)
  have hdiv : p % q = p - (p / q) * q := by
    have h := Nat.div_add_mod p q
    have hcomm : q * (p / q) = (p / q) * q := mul_comm _ _
    omega
  rw [hdiv]
  exact isCyclicPeriod78_sub hm hmul hp (by
    have h := Nat.div_add_mod p q
    have hcomm : q * (p / q) = (p / q) * q := mul_comm _ _
    omega)

private theorem isCyclicPeriod78_eq_mod {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {a b : ℕ → ℕ}
    (hper : IsCyclicPeriod78 (k * r) a b r) :
    ∀ j < k * r, a j = a (j % r) ∧ b j = b (j % r) := by
  intro j hj
  have hkr : 1 ≤ k * r := Nat.mul_le_mul hk hr
  have hmul := isCyclicPeriod78_mul hkr hper (j / r)
  have hjr : j % r < k * r := by
    have h1 : j % r < r := Nat.mod_lt j (by omega)
    have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  have hstep := hmul (j % r) hjr
  have hmod : (j % r + (j / r) * r) % (k * r) = j := by
    have hdiv : j % r + (j / r) * r = j := by
      have := Nat.div_add_mod j r
      have hcomm : r * (j / r) = (j / r) * r := mul_comm _ _
      omega
    rw [hdiv, Nat.mod_eq_of_lt hj]
  rwa [hmod] at hstep

private theorem sumNat78_periodic_block {k r : ℕ} (_hk : 1 ≤ k) (_hr : 1 ≤ r) {f : ℕ → ℕ}
    (hper : ∀ j < k * r, f j = f (j % r)) :
    ∀ j < k, ∀ s ≤ r, sumNat78 (j * r + s) f = j * sumNat78 r f + sumNat78 s f := by
  intro j hj
  induction j with
  | zero =>
    intro s _
    simp only [Nat.zero_mul, zero_add]
  | succ i ihi =>
    have hi_lt : i < k := by omega
    have hfull : sumNat78 ((i + 1) * r) f = (i + 1) * sumNat78 r f := by
      have h := ihi hi_lt r (le_refl r)
      rw [show (i + 1) * r = i * r + r by ring, h]
      ring
    intro s hs
    induction s with
    | zero => simpa only [add_zero, sumNat78] using hfull
    | succ t iht =>
      have ht_lt : t < r := by omega
      have hlt_kr : (i + 1) * r + t < k * r := by
        have hmul : (i + 1) * r + r ≤ k * r := by
          have hle : i + 2 ≤ k := by omega
          calc (i + 1) * r + r = (i + 2) * r := by ring
            _ ≤ k * r := Nat.mul_le_mul_right r hle
        omega
      rw [show (i + 1) * r + (t + 1) = ((i + 1) * r + t) + 1 by omega]
      simp only [sumNat78]
      rw [iht (by omega), hper ((i + 1) * r + t) hlt_kr]
      have hmod : ((i + 1) * r + t) % r = t := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt]
      rw [hmod]
      ring

private theorem sumNat78_periodic_full {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {f : ℕ → ℕ}
    (hper : ∀ j < k * r, f j = f (j % r)) :
    sumNat78 (k * r) f = k * sumNat78 r f := by
  have h := sumNat78_periodic_block hk hr hper (k - 1) (by omega) r (le_refl r)
  have hkr : (k - 1) * r + r = k * r := by
    calc (k - 1) * r + r = (k - 1 + 1) * r := by ring
      _ = k * r := by rw [show k - 1 + 1 = k by omega]
  rw [hkr] at h
  rw [h]
  calc (k - 1) * sumNat78 r f + sumNat78 r f = (k - 1 + 1) * sumNat78 r f := by ring
    _ = k * sumNat78 r f := by rw [show k - 1 + 1 = k by omega]

private theorem waveNumAux78_periodic_block {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r) :
    ∀ j < k, ∀ s ≤ r,
      waveNumAux78 q (k * r) a b (j * r + s) =
        q ^ sumNat78 s a * waveNumAux78 q (k * r) a b (j * r) +
        2 ^ (j * (sumNat78 r b + sumNat78 r a)) * waveNumAux78 q r a b s := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  set fkr := fun i => b i + a ((i + 1) % (k * r))
  set fr := fun i => b i + a ((i + 1) % r)
  have hf_eq : ∀ i < k * r, fkr i = fr (i % r) := by
    intro i hi
    dsimp only [fkr, fr]
    have hlt1 : (i + 1) % (k * r) < k * r := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
    have hmod1 : ((i + 1) % (k * r)) % r = (i % r + 1) % r := by
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [(hmod_ab i hi).2, (hmod_ab ((i + 1) % (k * r)) hlt1).1, hmod1]
  have hf_per : ∀ i < k * r, fkr i = fkr (i % r) := by
    intro i hi
    have hir : i % r < k * r := by
      have h1 : i % r < r := Nat.mod_lt i (by omega)
      have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    rw [hf_eq i hi, hf_eq (i % r) hir, Nat.mod_mod]
  have hf_sum_r : sumNat78 r fkr = sumNat78 r b + sumNat78 r a := by
    have h1 : sumNat78 r fkr = sumNat78 r fr := sumNat78_congr (fun i hi => by
      have hikr : i < k * r := by
        have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
      rw [hf_eq i hikr, Nat.mod_eq_of_lt hi])
    rw [h1]
    exact sumNat78_c_eq_b_add_a hr a b
  intro j hj s hs
  induction s with
  | zero => simp [sumNat78, waveNumAux78]
  | succ t ih =>
    have ht_lt : t < r := by omega
    have hlt_kr : j * r + t < k * r := by
      have hle : (j + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      have h1 : j * r + r = (j + 1) * r := by ring
      omega
    have hmod_t : (j * r + t) % r = t := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt]
    have ha_eq : a (j * r + t) = a t := by rw [(hmod_ab _ hlt_kr).1, hmod_t]
    have hb_eq : b (j * r + t) = b t := by rw [(hmod_ab _ hlt_kr).2, hmod_t]
    have hsum_t : sumNat78 (j * r + t) fkr =
        j * (sumNat78 r b + sumNat78 r a) + sumNat78 t fr := by
      have hbl := sumNat78_periodic_block hk hr hf_per j hj t (by omega)
      have ht_eq : sumNat78 t fkr = sumNat78 t fr := sumNat78_congr (fun i hi => by
        have hikr : i < k * r := by
          have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
        rw [hf_eq i hikr, Nat.mod_eq_of_lt (by omega)])
      rw [hbl, hf_sum_r, ht_eq]
    rw [show j * r + (t + 1) = (j * r + t) + 1 by omega]
    simp only [waveNumAux78, sumNat78]
    rw [ha_eq, hb_eq, ih (by omega)]
    change q ^ a t * (q ^ sumNat78 t a * waveNumAux78 q (k * r) a b (j * r) +
        2 ^ (j * (sumNat78 r b + sumNat78 r a)) * waveNumAux78 q r a b t) +
        (2 ^ b t - 1) * 2 ^ sumNat78 (j * r + t) fkr =
      q ^ (sumNat78 t a + a t) * waveNumAux78 q (k * r) a b (j * r) +
        2 ^ (j * (sumNat78 r b + sumNat78 r a)) *
          (q ^ a t * waveNumAux78 q r a b t + (2 ^ b t - 1) * 2 ^ sumNat78 t fr)
    rw [hsum_t, pow_add, pow_add]
    ring

private theorem waveNum78_periodic_factor {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r) :
    waveNum78 q (k * r) a b =
      geomSum78 (q ^ sumNat78 r a) (2 ^ (sumNat78 r b + sumNat78 r a)) k * waveNum78 q r a b := by
  have hstep : ∀ j ≤ k,
      waveNumAux78 q (k * r) a b (j * r) =
        geomSum78 (q ^ sumNat78 r a) (2 ^ (sumNat78 r b + sumNat78 r a)) j * waveNum78 q r a b := by
    intro j hj
    induction j with
    | zero => simp [waveNumAux78, geomSum78]
    | succ i ih =>
      have hbl := waveNumAux78_periodic_block (q := q) hk hr hper i (by omega) r (le_refl r)
      rw [show (i + 1) * r = i * r + r by ring, hbl, ih (by omega)]
      simp only [geomSum78, waveNum78]
      rw [← pow_mul, mul_comm (sumNat78 r b + sumNat78 r a) i]
      ring
  exact hstep k (le_refl k)

private theorem rotMN78_periodic_eq {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {a b : ℕ → ℕ}
    (hper : IsCyclicPeriod78 (k * r) a b r) (j : ℕ) (i : ℕ) :
    rotMN78 (k * r) j a i = rotMN78 (k * r) (j % r) a i ∧
    rotMN78 (k * r) j b i = rotMN78 (k * r) (j % r) b i := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hkr_pos : 0 < k * r := Nat.mul_pos (by omega) (by omega)
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  have h1 := hmod_ab ((i + j) % (k * r)) (Nat.mod_lt _ hkr_pos)
  have h2 := hmod_ab ((i + j % r) % (k * r)) (Nat.mod_lt _ hkr_pos)
  have hmod_eq : ((i + j) % (k * r)) % r = ((i + j % r) % (k * r)) % r := by
    rw [Nat.mod_mod_of_dvd _ hdv, Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  unfold rotMN78
  rw [h1.1, h1.2, h2.1, h2.2, hmod_eq]
  exact ⟨rfl, rfl⟩

private theorem formal_plus_periodic_descent_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {t a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hF : FormalWaveCircuitPlus78 q (k * r) t a b) :
    (∀ j < k * r, t j = t (j % r)) ∧ FormalWaveCircuitPlus78 q r t a b := by
  have hkr : 1 ≤ k * r := Nat.mul_le_mul hk hr
  have hfull := formal_plus_full_eq_78 hkr hF
  have hDpos : 0 < 2 ^ (sumNat78 (k * r) b + sumNat78 (k * r) a) - q ^ sumNat78 (k * r) a := by
    have := hfull.1; omega
  have ht_per : ∀ j < k * r, t j = t (j % r) := by
    intro j hj
    have hjr : j % r < k * r := by
      have h1 : j % r < r := Nat.mod_lt j (by omega)
      have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    have h1 := formal_plus_node_eq_78 hkr hF j hj
    have h2 := formal_plus_node_eq_78 hkr hF (j % r) hjr
    have hW : waveNum78 q (k * r) (rotMN78 (k * r) j a) (rotMN78 (k * r) j b) =
        waveNum78 q (k * r) (rotMN78 (k * r) (j % r) a) (rotMN78 (k * r) (j % r) b) :=
      waveNum78_congr
        (fun i _ => (rotMN78_periodic_eq hk hr hper j i).1)
        (fun i _ => (rotMN78_periodic_eq hk hr hper j i).2)
    apply Nat.eq_of_mul_eq_mul_left hDpos
    rw [h1, hW, ← h2]
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  refine ⟨ht_per, fun j hj => hF.1 j (by
      have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega), fun j hj => ?_⟩
  have hjkr : j < k * r := by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
  have hstep := hF.2 j hjkr
  have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (by omega)
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  have hmod : ((j + 1) % (k * r)) % r = (j + 1) % r := Nat.mod_mod_of_dvd _ hdv
  rw [(hmod_ab _ hnxt).1, ht_per _ hnxt, hmod] at hstep
  exact hstep

private theorem formal_minus_periodic_descent_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {t a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hF : FormalWaveCircuitMinus78 q (k * r) t a b) :
    (∀ j < k * r, t j = t (j % r)) ∧ FormalWaveCircuitMinus78 q r t a b := by
  have hkr : 1 ≤ k * r := Nat.mul_le_mul hk hr
  have hfull := formal_minus_full_eq_78 hkr hF
  have hDpos : 0 < q ^ sumNat78 (k * r) a - 2 ^ (sumNat78 (k * r) b + sumNat78 (k * r) a) := by
    have := hfull.1; omega
  have ht_per : ∀ j < k * r, t j = t (j % r) := by
    intro j hj
    have hjr : j % r < k * r := by
      have h1 : j % r < r := Nat.mod_lt j (by omega)
      have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    have h1 := formal_minus_node_eq_78 hkr hF j hj
    have h2 := formal_minus_node_eq_78 hkr hF (j % r) hjr
    have hW : waveNum78 q (k * r) (rotMN78 (k * r) j a) (rotMN78 (k * r) j b) =
        waveNum78 q (k * r) (rotMN78 (k * r) (j % r) a) (rotMN78 (k * r) (j % r) b) :=
      waveNum78_congr
        (fun i _ => (rotMN78_periodic_eq hk hr hper j i).1)
        (fun i _ => (rotMN78_periodic_eq hk hr hper j i).2)
    apply Nat.eq_of_mul_eq_mul_left hDpos
    rw [h1, hW, ← h2]
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  refine ⟨ht_per, fun j hj => hF.1 j (by
      have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega), fun j hj => ?_⟩
  have hjkr : j < k * r := by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
  have hstep := hF.2 j hjkr
  have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (by omega)
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  have hmod : ((j + 1) % (k * r)) % r = (j + 1) % r := Nat.mod_mod_of_dvd _ hdv
  rw [(hmod_ab _ hnxt).1, ht_per _ hnxt, hmod] at hstep
  exact hstep

private theorem formal_plus_periodic_lift_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {t a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hF : FormalWaveCircuitPlus78 q r t a b) :
    FormalWaveCircuitPlus78 q (k * r) (fun j => t (j % r)) a b := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h := hF.1 (j % r) (Nat.mod_lt j (by omega))
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2]
    exact h
  · have hstep := hF.2 (j % r) (Nat.mod_lt j (by omega))
    have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hmod1 : ((j + 1) % (k * r)) % r = (j % r + 1) % r := by
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2, (hmod_ab _ hnxt).1, hmod1]
    exact hstep

private theorem formal_minus_periodic_lift_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {t a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hF : FormalWaveCircuitMinus78 q r t a b) :
    FormalWaveCircuitMinus78 q (k * r) (fun j => t (j % r)) a b := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h := hF.1 (j % r) (Nat.mod_lt j (by omega))
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2]
    exact h
  · have hstep := hF.2 (j % r) (Nat.mod_lt j (by omega))
    have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hmod1 : ((j + 1) % (k * r)) % r = (j % r + 1) % r := by
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2, (hmod_ab _ hnxt).1, hmod1]
    exact hstep

private theorem genuine_plus_periodic_descent_78 {q k r : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {x a b : ℕ → ℕ} (hb : ∀ j < k * r, 1 ≤ b j)
    (hper : IsCyclicPeriod78 (k * r) a b r)
    (hH : HetWaveCircuitPlus78 q 1 (k * r) x a (fun j => b j + 1)) :
    (∀ j < k * r, x j = x (j % r)) ∧ HetWaveCircuitPlus78 q 1 r x a (fun j => b j + 1) := by
  have hkr : 1 ≤ k * r := Nat.mul_le_mul hk hr
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hF := genuine_plus_to_formal_78 hq hkr hb hH
  have hdesc := formal_plus_periodic_descent_78 hk hr hper hF.1
  have hx_per : ∀ j < k * r, x j = x (j % r) := by
    intro j hj
    have hjr : j % r < k * r := by
      have h1 : j % r < r := Nat.mod_lt j (by omega)
      have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    have h1 := hF.2 j hj
    have h2 := hF.2 (j % r) hjr
    rw [hdesc.1 j hj, (hmod_ab j hj).1] at h1
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2)
    omega
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨hx_per, fun j hj => hH.1 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega),
    fun j hj => ?_,
    fun j hj => hH.2.2.1 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega),
    fun j hj => hH.2.2.2 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega)⟩
  have hjkr : j < k * r := by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
  have hstep := hH.2.1 j hjkr
  have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (by omega)
  have hmod : ((j + 1) % (k * r)) % r = (j + 1) % r := Nat.mod_mod_of_dvd _ hdv
  rw [hx_per _ hnxt, hmod] at hstep
  exact hstep

private theorem genuine_minus_periodic_descent_78 {q k r : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {x a b : ℕ → ℕ} (hb : ∀ j < k * r, 1 ≤ b j)
    (hper : IsCyclicPeriod78 (k * r) a b r)
    (hH : HetWaveCircuitMinus78 q 1 (k * r) x a (fun j => b j + 1)) :
    (∀ j < k * r, x j = x (j % r)) ∧ HetWaveCircuitMinus78 q 1 r x a (fun j => b j + 1) := by
  have hkr : 1 ≤ k * r := Nat.mul_le_mul hk hr
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hF := genuine_minus_to_formal_78 hq hkr hb hH
  have hdesc := formal_minus_periodic_descent_78 hk hr hper hF.1
  have hx_per : ∀ j < k * r, x j = x (j % r) := by
    intro j hj
    have hjr : j % r < k * r := by
      have h1 : j % r < r := Nat.mod_lt j (by omega)
      have h2 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    have h1 := hF.2 j hj
    have h2 := hF.2 (j % r) hjr
    rw [hdesc.1 j hj, (hmod_ab j hj).1] at h1
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2)
    omega
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨hx_per, fun j hj => hH.1 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega),
    fun j hj => ?_,
    fun j hj => hH.2.2.1 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega),
    fun j hj => hH.2.2.2 j (by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega)⟩
  have hjkr : j < k * r := by have : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega); omega
  have hstep := hH.2.1 j hjkr
  have hnxt : (j + 1) % (k * r) < k * r := Nat.mod_lt _ (by omega)
  have hmod : ((j + 1) % (k * r)) % r = (j + 1) % r := Nat.mod_mod_of_dvd _ hdv
  rw [hx_per _ hnxt, hmod] at hstep
  exact hstep

private theorem genuine_plus_periodic_lift_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {x a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hH : HetWaveCircuitPlus78 q 1 r x a (fun j => b j + 1)) :
    HetWaveCircuitPlus78 q 1 (k * r) (fun j => x (j % r)) a (fun j => b j + 1) := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h := hH.1 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2]
    exact h
  · have hstep := hH.2.1 (j % r) (Nat.mod_lt j (by omega))
    have hmod1 : ((j + 1) % (k * r)) % r = (j % r + 1) % r := by
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2, hmod1]
    exact hstep
  · have h := hH.2.2.1 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1]
    exact h
  · have h := hH.2.2.2 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1]
    exact h

private theorem genuine_minus_periodic_lift_78 {q k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {x a b : ℕ → ℕ} (hper : IsCyclicPeriod78 (k * r) a b r)
    (hH : HetWaveCircuitMinus78 q 1 r x a (fun j => b j + 1)) :
    HetWaveCircuitMinus78 q 1 (k * r) (fun j => x (j % r)) a (fun j => b j + 1) := by
  have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
  have hdv : r ∣ k * r := ⟨k, mul_comm k r⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h := hH.1 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2]
    exact h
  · have hstep := hH.2.1 (j % r) (Nat.mod_lt j (by omega))
    have hmod1 : ((j + 1) % (k * r)) % r = (j % r + 1) % r := by
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    dsimp only
    rw [(hmod_ab j hj).1, (hmod_ab j hj).2, hmod1]
    exact hstep
  · have h := hH.2.2.1 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1]
    exact h
  · have h := hH.2.2.2 (j % r) (Nat.mod_lt j (by omega))
    dsimp only
    rw [(hmod_ab j hj).1]
    exact h

/-! ### Computable Minimal Period `minPeriod78` & Primitivity -/

private theorem isCyclicPeriodBoolAux78_iff (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) :
    ∀ k, isCyclicPeriodBoolAux78 m a b p k = true ↔
      ∀ j < k, a ((j + p) % m) = a j ∧ b ((j + p) % m) = b j := by
  intro k
  induction k with
  | zero => simp [isCyclicPeriodBoolAux78]
  | succ r ih =>
    simp only [isCyclicPeriodBoolAux78, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨⟨hprev, ha⟩, hb⟩ j hj
      by_cases hlt : j < r
      · exact hprev j hlt
      · have hjr : j = r := by omega
        subst hjr; exact ⟨ha, hb⟩
    · intro hall
      exact ⟨⟨fun j hj => hall j (by omega), (hall r (by omega)).1⟩, (hall r (by omega)).2⟩

private theorem isCyclicPeriodBool78_iff (m : ℕ) (a b : ℕ → ℕ) (p : ℕ) :
    isCyclicPeriodBool78 m a b p = true ↔ IsCyclicPeriod78 m a b p :=
  isCyclicPeriodBoolAux78_iff m a b p m

private theorem findMinPeriodAux78_spec (m : ℕ) (a b : ℕ → ℕ) :
    ∀ fuel r, r + fuel = m → 1 ≤ r →
      (r ≤ findMinPeriodAux78 m a b r fuel ∧
       findMinPeriodAux78 m a b r fuel ≤ m ∧
       IsCyclicPeriod78 m a b (findMinPeriodAux78 m a b r fuel) ∧
       ∀ p, r ≤ p → IsCyclicPeriod78 m a b p → findMinPeriodAux78 m a b r fuel ≤ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr _
    simp only [findMinPeriodAux78]
    exact ⟨by omega, le_refl m, isCyclicPeriod78_self m a b, fun p hp _ => by omega⟩
  | succ f ih =>
    intro r hrf hr1
    simp only [findMinPeriodAux78]
    by_cases hbool : isCyclicPeriodBool78 m a b r = true
    · simp only [hbool, ↓reduceIte]
      have hper : IsCyclicPeriod78 m a b r := (isCyclicPeriodBool78_iff m a b r).mp hbool
      exact ⟨le_refl r, by omega, hper, fun p hp _ => hp⟩
    · have hfalse : isCyclicPeriodBool78 m a b r = false := by
        cases h : isCyclicPeriodBool78 m a b r
        · rfl
        · exact absurd h hbool
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (r + 1) (by omega) (by omega)
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, fun p hp hper => ?_⟩
      by_cases hpr : p = r
      · subst hpr
        exact absurd ((isCyclicPeriodBool78_iff m a b p).mpr hper) hbool
      · exact hrec.2.2.2 p (by omega) hper

private theorem minPeriod78_spec {m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℕ) :
    let r := minPeriod78 m a b
    1 ≤ r ∧ r ≤ m ∧ IsCyclicPeriod78 m a b r ∧
    (∀ p, IsCyclicPeriod78 m a b p → r ∣ p) ∧
    r ∣ m ∧ IsPrimitive78 r a b := by
  have h := findMinPeriodAux78_spec m a b (m - 1) 1 (by omega) (le_refl 1)
  set r := minPeriod78 m a b
  have hr1 : 1 ≤ r := h.1
  have hrm : r ≤ m := h.2.1
  have hper : IsCyclicPeriod78 m a b r := h.2.2.1
  have hmin : ∀ p, 1 ≤ p → IsCyclicPeriod78 m a b p → r ≤ p := h.2.2.2
  have hdvd : ∀ p, IsCyclicPeriod78 m a b p → r ∣ p := by
    intro p hp
    have hmod_per : IsCyclicPeriod78 m a b (p % r) := isCyclicPeriod78_mod hm hp hper
    have hlt : p % r < r := Nat.mod_lt p (by omega)
    have hzero : p % r = 0 := by
      by_contra hne
      have hge := hmin (p % r) (by omega) hmod_per
      omega
    exact Nat.dvd_of_mod_eq_zero hzero
  have hdvd_m : r ∣ m := hdvd m (isCyclicPeriod78_self m a b)
  have hprim : IsPrimitive78 r a b := by
    refine ⟨hr1, fun p hp1 hplt hper_r => ?_⟩
    have hdvd_m' : r ∣ m := hdvd_m
    rcases hdvd_m' with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hper_kr : IsCyclicPeriod78 (k * r) a b r := by
      rw [mul_comm k r, ← hk]; exact hper
    have hmod_ab := isCyclicPeriod78_eq_mod hk1 hr1 hper_kr
    have hper_m : IsCyclicPeriod78 m a b p := by
      intro j hj
      have hjkr : j < k * r := by rw [mul_comm k r, ← hk]; exact hj
      have hjpkr : (j + p) % m < k * r := by
        rw [mul_comm k r, ← hk]; exact Nat.mod_lt _ (by omega)
      have h1 := hmod_ab j hjkr
      have h2 := hmod_ab ((j + p) % m) hjpkr
      have hmod1 : ((j + p) % m) % r = (j % r + p) % r := by
        rw [Nat.mod_mod_of_dvd _ hdvd_m, Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have hstep := hper_r (j % r) (Nat.mod_lt j (by omega))
      rw [h1.1, h1.2, h2.1, h2.2, hmod1]
      exact hstep
    have hge := hmin p hp1 hper_m
    omega
  exact ⟨hr1, hrm, hper, hdvd, hdvd_m, hprim⟩

/-- **Flagship Theorem 1**: Universal `(k · r)`-Periodic Circuit Factorization & Unique Primitive-Period Reduction
(`∀ k, r ≥ 1, ∀` odd `q ≥ 3`, BOTH signs, BOTH formal & genuine integer circuits). -/
theorem universal_periodic_circuit_factorization_and_unique_primitive_period_reduction :
    -- Part 1: Exact `(k · r)`-periodic geometric-series factorization of sums, excesses, `waveNum78`, & `D`
    (∀ q k r : ℕ, 1 ≤ k → 1 ≤ r → ∀ a b : ℕ → ℕ, IsCyclicPeriod78 (k * r) a b r →
      let K0 := sumNat78 r a
      let B0 := sumNat78 r b
      let S0 := B0 + K0
      let G := geomSum78 (q ^ K0) (2 ^ S0) k
      sumNat78 (k * r) a = k * K0 ∧
      sumNat78 (k * r) b = k * B0 ∧
      excessSum78 (k * r) a = k * excessSum78 r a ∧
      excessSum78 (k * r) b = k * excessSum78 r b ∧
      1 ≤ G ∧
      waveNum78 q (k * r) a b = G * waveNum78 q r a b ∧
      (q ^ K0 ≤ 2 ^ S0 → 2 ^ (k * S0) - q ^ (k * K0) = (2 ^ S0 - q ^ K0) * G) ∧
      (2 ^ S0 ≤ q ^ K0 → q ^ (k * K0) - 2 ^ (k * S0) = (q ^ K0 - 2 ^ S0) * G)) ∧
    -- Part 2: Automatic `r`-periodicity & exact IFF equivalence (`k * r ↔ r`) for BOTH signs, Formal & Genuine
    (∀ q k r : ℕ, 3 ≤ q → 1 ≤ k → 1 ≤ r → ∀ a b : ℕ → ℕ, IsCyclicPeriod78 (k * r) a b r →
      (∀ t, FormalWaveCircuitPlus78 q (k * r) t a b →
        (∀ j < k * r, t j = t (j % r)) ∧ FormalWaveCircuitPlus78 q r t a b) ∧
      (∀ t, FormalWaveCircuitPlus78 q r t a b →
        FormalWaveCircuitPlus78 q (k * r) (fun j => t (j % r)) a b) ∧
      (∀ t, FormalWaveCircuitMinus78 q (k * r) t a b →
        (∀ j < k * r, t j = t (j % r)) ∧ FormalWaveCircuitMinus78 q r t a b) ∧
      (∀ t, FormalWaveCircuitMinus78 q r t a b →
        FormalWaveCircuitMinus78 q (k * r) (fun j => t (j % r)) a b) ∧
      (∀ x, (∀ j < k * r, 1 ≤ b j) → HetWaveCircuitPlus78 q 1 (k * r) x a (fun j => b j + 1) →
        (∀ j < k * r, x j = x (j % r)) ∧ HetWaveCircuitPlus78 q 1 r x a (fun j => b j + 1)) ∧
      (∀ x, HetWaveCircuitPlus78 q 1 r x a (fun j => b j + 1) →
        HetWaveCircuitPlus78 q 1 (k * r) (fun j => x (j % r)) a (fun j => b j + 1)) ∧
      (∀ x, (∀ j < k * r, 1 ≤ b j) → HetWaveCircuitMinus78 q 1 (k * r) x a (fun j => b j + 1) →
        (∀ j < k * r, x j = x (j % r)) ∧ HetWaveCircuitMinus78 q 1 r x a (fun j => b j + 1)) ∧
      (∀ x, HetWaveCircuitMinus78 q 1 r x a (fun j => b j + 1) →
        HetWaveCircuitMinus78 q 1 (k * r) (fun j => x (j % r)) a (fun j => b j + 1))) ∧
    -- Part 3: Unique computable minimal period `r_min := minPeriod78 m a b ∣ m` & primitive reduction (`∀ m ≥ 1`)
    (∀ q m : ℕ, 3 ≤ q → 1 ≤ m → ∀ a b : ℕ → ℕ,
      let r := minPeriod78 m a b
      let k := m / r
      1 ≤ r ∧ r ≤ m ∧ 1 ≤ k ∧ k * r = m ∧
      IsCyclicPeriod78 m a b r ∧
      (∀ p, IsCyclicPeriod78 m a b p → r ∣ p) ∧
      r ∣ m ∧ IsPrimitive78 r a b ∧
      waveNum78 q m a b =
        geomSum78 (q ^ sumNat78 r a) (2 ^ (sumNat78 r b + sumNat78 r a)) k * waveNum78 q r a b ∧
      (∀ t, FormalWaveCircuitPlus78 q m t a b →
        (∀ j < m, t j = t (j % r)) ∧ FormalWaveCircuitPlus78 q r t a b) ∧
      (∀ t, FormalWaveCircuitMinus78 q m t a b →
        (∀ j < m, t j = t (j % r)) ∧ FormalWaveCircuitMinus78 q r t a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q k r hk hr a b hper
    have hmod_ab := isCyclicPeriod78_eq_mod hk hr hper
    have ha_sum : sumNat78 (k * r) a = k * sumNat78 r a :=
      sumNat78_periodic_full hk hr (fun j hj => (hmod_ab j hj).1)
    have hb_sum : sumNat78 (k * r) b = k * sumNat78 r b :=
      sumNat78_periodic_full hk hr (fun j hj => (hmod_ab j hj).2)
    have ha_ex : excessSum78 (k * r) a = k * excessSum78 r a :=
      sumNat78_periodic_full hk hr (fun j hj => by rw [(hmod_ab j hj).1])
    have hb_ex : excessSum78 (k * r) b = k * excessSum78 r b :=
      sumNat78_periodic_full hk hr (fun j hj => by rw [(hmod_ab j hj).2])
    have hGpos : 1 ≤ geomSum78 (q ^ sumNat78 r a) (2 ^ (sumNat78 r b + sumNat78 r a)) k :=
      geomSum78_pos hk (Nat.one_le_pow _ _ (by omega))
    have hW := waveNum78_periodic_factor (q := q) hk hr hper
    refine ⟨ha_sum, hb_sum, ha_ex, hb_ex, hGpos, hW, ?_, ?_⟩
    · intro hle
      have hgeom := geomSum78_mul_sub_right hle k
      rw [← pow_mul, ← pow_mul, mul_comm (sumNat78 r a) k, mul_comm (sumNat78 r b + sumNat78 r a) k] at hgeom
      omega
    · intro hle
      have hgeom := geomSum78_mul_sub_left hle k
      rw [← pow_mul, ← pow_mul, mul_comm (sumNat78 r a) k, mul_comm (sumNat78 r b + sumNat78 r a) k] at hgeom
      omega
  · intro q k r hq hk hr a b hper
    exact ⟨
      fun _ hF => formal_plus_periodic_descent_78 hk hr hper hF,
      fun _ hF => formal_plus_periodic_lift_78 hk hr hper hF,
      fun _ hF => formal_minus_periodic_descent_78 hk hr hper hF,
      fun _ hF => formal_minus_periodic_lift_78 hk hr hper hF,
      fun _ hb hH => genuine_plus_periodic_descent_78 hq hk hr hb hper hH,
      fun _ hH => genuine_plus_periodic_lift_78 hk hr hper hH,
      fun _ hb hH => genuine_minus_periodic_descent_78 hq hk hr hb hper hH,
      fun _ hH => genuine_minus_periodic_lift_78 hk hr hper hH⟩
  · intro q m _hq hm a b
    have hspec := minPeriod78_spec hm a b
    set r := minPeriod78 m a b
    set k := m / r
    have hkr_eq : k * r = m := by
      have := Nat.mul_div_cancel' hspec.2.2.2.2.1
      rw [mul_comm] at this
      exact this
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos (fun hpos => h0 hpos)
      rw [hk0, Nat.zero_mul] at hkr_eq
      omega
    have hper_kr : IsCyclicPeriod78 (k * r) a b r := by rw [hkr_eq]; exact hspec.2.2.1
    have hW := waveNum78_periodic_factor (q := q) hk1 hspec.1 hper_kr
    rw [hkr_eq] at hW
    refine ⟨hspec.1, hspec.2.1, hk1, hkr_eq, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2, hW, ?_, ?_⟩
    · intro t hF
      rw [← hkr_eq] at hF
      have hd := formal_plus_periodic_descent_78 hk1 hspec.1 hper_kr hF
      rw [hkr_eq] at hd
      exact hd
    · intro t hF
      rw [← hkr_eq] at hF
      have hd := formal_minus_periodic_descent_78 hk1 hspec.1 hper_kr hF
      rw [hkr_eq] at hd
      exact hd

/-! ## §3. Kernel Composition Completeness & Pure-`ℕ` Power Cutoff Helpers -/

private theorem nthZ78_toListFrom78 (f : ℕ → ℕ) :
    ∀ n start j, j < n → nthZ78 (toListFrom78 f start n) j = f (start + j) := by
  intro n
  induction n with
  | zero => intro _ _ hj; omega
  | succ r ih =>
    intro start j hj
    cases j with
    | zero => simp [toListFrom78, nthZ78]
    | succ i =>
      simp only [toListFrom78, nthZ78]
      rw [ih (start + 1) i (by omega)]
      congr 1; omega

private theorem excessSum_shift_78 (f : ℕ → ℕ) (start n : ℕ) :
    sumNat78 (n + 1) (fun j => f (start + j) - 1) =
      (f start - 1) + sumNat78 n (fun j => f (start + 1 + j) - 1) := by
  have h := sumNat78_shift n (fun j => f (start + j) - 1)
  have h1 : sumNat78 n (fun j => f (start + (j + 1)) - 1) =
      sumNat78 n (fun j => f (start + 1 + j) - 1) :=
    sumNat78_congr (fun j _ => by congr 2; omega)
  rw [add_zero, h1] at h
  exact h.symm

private theorem mem_genComps78_aux (f : ℕ → ℕ) :
    ∀ n start, (∀ j < n, 1 ≤ f (start + j)) →
      toListFrom78 f start n ∈ genComps78 n (sumNat78 n (fun j => f (start + j) - 1)) := by
  intro n
  induction n with
  | zero => intro start _; simp [toListFrom78, sumNat78, genComps78]
  | succ r ih =>
    intro start hf
    have hsh := excessSum_shift_78 f start r
    rw [hsh]
    simp only [toListFrom78, genComps78, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨f start - 1, by omega, toListFrom78 f (start + 1) r, ?_, ?_⟩
    · have hsub : (f start - 1) + sumNat78 r (fun j => f (start + 1 + j) - 1) - (f start - 1) =
          sumNat78 r (fun j => f (start + 1 + j) - 1) := by omega
      rw [hsub]
      exact ih (start + 1) (fun j hj => by
        have h := hf (j + 1) (by omega)
        rwa [show start + (j + 1) = start + 1 + j by omega] at h)
    · have hf0 : 1 ≤ f start := by simpa using hf 0 (by omega)
      congr 1; omega

private theorem mem_genComps78 {m : ℕ} {f : ℕ → ℕ} (hf : ∀ j < m, 1 ≤ f j) :
    toListFrom78 f 0 m ∈ genComps78 m (excessSum78 m f) := by
  have h := mem_genComps78_aux f m 0 (fun j hj => by simpa using hf j hj)
  have hsum : sumNat78 m (fun j => f (0 + j) - 1) = excessSum78 m f :=
    sumNat78_congr (fun j _ => by simp)
  rwa [hsum] at h

private theorem pow_cutoff_ge_base_78 {A B c k0 : ℕ} (hAB : B ≤ A) (hbase : c * B ^ k0 ≤ A ^ k0) :
    ∀ n, k0 ≤ n → c * B ^ n ≤ A ^ n := by
  intro n hn
  have hsplit : n = k0 + (n - k0) := by omega
  rw [hsplit, pow_add, pow_add]
  have h1 : B ^ (n - k0) ≤ A ^ (n - k0) := Nat.pow_le_pow_left hAB (n - k0)
  calc c * (B ^ k0 * B ^ (n - k0)) = (c * B ^ k0) * B ^ (n - k0) := by ring
    _ ≤ A ^ k0 * A ^ (n - k0) := Nat.mul_le_mul hbase h1

/-! ## §4. Pillar 2 — Universal All-`m` Excess-Descent Envelope & Complete Zero-Baker Classifications (`E = 0, 1, 2`) -/

private theorem plus_joint_excess_envelope_78 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitPlus78 q m t a b) :
    let E := excessSum78 m b
    let Aex := excessSum78 m a
    q ^ (m + Aex) < 2 ^ (2 * m + E + Aex) ∧ q ^ m < 2 ^ (E + 2 * m) := by
  have hK : excessSum78 m a + m = sumNat78 m a :=
    excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.1)
  have hB : excessSum78 m b + m = sumNat78 m b :=
    excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
  have hlt := (formal_plus_full_eq_78 hm hF).1
  set E := excessSum78 m b
  set Aex := excessSum78 m a
  have h1 : q ^ (m + Aex) < 2 ^ (2 * m + E + Aex) := by
    rw [show m + Aex = sumNat78 m a by omega,
        show 2 * m + E + Aex = sumNat78 m b + sumNat78 m a by omega]
    exact hlt
  have h2 : q ^ m < 2 ^ (E + 2 * m) := by
    have hpow : 2 ^ Aex ≤ q ^ Aex := Nat.pow_le_pow_left (by omega) Aex
    have hmul : q ^ m * 2 ^ Aex < 2 ^ (E + 2 * m) * 2 ^ Aex := by
      calc q ^ m * 2 ^ Aex ≤ q ^ m * q ^ Aex := Nat.mul_le_mul_left (q ^ m) hpow
        _ = q ^ (m + Aex) := (pow_add q m Aex).symm
        _ < 2 ^ (2 * m + E + Aex) := h1
        _ = 2 ^ (E + 2 * m) * 2 ^ Aex := by
              rw [show 2 * m + E + Aex = (E + 2 * m) + Aex by omega, pow_add]
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨h1, h2⟩

private theorem plus_E0_empty_78 {q m : ℕ} (hq : 5 ≤ q) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hE : excessSum78 m b = 0) :
    ¬ FormalWaveCircuitPlus78 q m t a b := by
  intro hF
  have hlt := (plus_joint_excess_envelope_78 (by omega) hm hF).2
  rw [hE, zero_add, show 2 * m = m + m by omega] at hlt
  have h4 : 2 ^ (m + m) = 4 ^ m := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, show 2 * m = m + m by omega]
  rw [h4] at hlt
  have hle : 4 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
  omega

private theorem plus_E1_q_ge9_empty_78 {q m : ℕ} (hq : 9 ≤ q) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hE : excessSum78 m b = 1) :
    ¬ FormalWaveCircuitPlus78 q m t a b := by
  intro hF
  have hlt := (plus_joint_excess_envelope_78 (by omega) hm hF).2
  rw [hE] at hlt
  have h4 : 2 ^ (1 + 2 * m) = 2 * 4 ^ m := by
    rw [pow_add, pow_one, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4] at hlt
  have hcut : 2 * 4 ^ m ≤ 9 ^ m := pow_cutoff_ge_base_78 (by omega : 4 ≤ 9) (by norm_num : 2 * 4 ^ 1 ≤ 9 ^ 1) m hm
  have hle : 9 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
  omega

private theorem plus_E1_q7_unique_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hE : excessSum78 m b = 1) (hF : FormalWaveCircuitPlus78 7 m t a b) :
    m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ t 0 = 3 := by
  have henv := plus_joint_excess_envelope_78 (by omega) hm hF
  have hm1 : m = 1 := by
    by_contra hne
    have hge2 : 2 ≤ m := by omega
    have h2 := henv.2
    rw [hE] at h2
    have h4 : 2 ^ (1 + 2 * m) = 2 * 4 ^ m := by
      rw [pow_add, pow_one, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at h2
    have hcut : 2 * 4 ^ m ≤ 7 ^ m := pow_cutoff_ge_base_78 (by omega : 4 ≤ 7) (by norm_num : 2 * 4 ^ 2 ≤ 7 ^ 2) m hge2
    omega
  subst hm1
  have hA0 : excessSum78 1 a = 0 := by
    by_contra hne
    have hge1 : 1 ≤ excessSum78 1 a := by omega
    have h1 := henv.1
    rw [hE] at h1
    have hl : 7 ^ (1 + excessSum78 1 a) = 7 * 7 ^ excessSum78 1 a := by rw [pow_add, pow_one]
    have hr : 2 ^ (2 * 1 + 1 + excessSum78 1 a) = 8 * 2 ^ excessSum78 1 a := by
      rw [show 2 * 1 + 1 + excessSum78 1 a = 3 + excessSum78 1 a by omega, pow_add]; ring
    rw [hl, hr] at h1
    have hcut : 8 * 2 ^ excessSum78 1 a ≤ 7 * 7 ^ excessSum78 1 a := by
      have h7 := pow_cutoff_ge_base_78 (by omega : 2 ≤ 7) (by norm_num : 2 * 2 ^ 1 ≤ 7 ^ 1) (excessSum78 1 a) hge1
      omega
    omega
  have ha0 : a 0 = 1 := (excessSum78_eq_zero_iff (fun j hj => (hF.1 j hj).2.2.1)).mp hA0 0 (by omega)
  have hb0 : b 0 = 2 := by
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB
    simp only [sumNat78] at hB
    omega
  have hstep := hF.2 0 (by omega)
  simp only [Nat.mod_one, ha0, hb0] at hstep
  exact ⟨rfl, ha0, hb0, by omega⟩

private theorem plus_E1_q5_formal_classify_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hE : excessSum78 m b = 1) (hF : FormalWaveCircuitPlus78 5 m t a b) :
    (m ≤ 3 ∧ ∀ j < m, a j = 1) ∧
    ((m = 1 ∧ b 0 = 2 ∧ t 0 = 1) ∨
     (m = 3 ∧
       ((b 0 = 2 ∧ b 1 = 1 ∧ b 2 = 1 ∧ t 0 = 49 ∧ t 1 = 31 ∧ t 2 = 39) ∨
        (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 1 ∧ t 0 = 39 ∧ t 1 = 49 ∧ t 2 = 31) ∨
        (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ t 0 = 31 ∧ t 1 = 39 ∧ t 2 = 49)))) := by
  have henv := plus_joint_excess_envelope_78 (by omega) hm hF
  have hm_le3 : m ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ m := by omega
    have h2 := henv.2
    rw [hE] at h2
    have h4 : 2 ^ (1 + 2 * m) = 2 * 4 ^ m := by
      rw [pow_add, pow_one, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at h2
    have hcut : 2 * 4 ^ m ≤ 5 ^ m := pow_cutoff_ge_base_78 (by omega : 4 ≤ 5) (by norm_num : 2 * 4 ^ 4 ≤ 5 ^ 4) m hge4
    omega
  have hA0 : excessSum78 m a = 0 := by
    by_contra hne
    have hge1 : 1 ≤ excessSum78 m a := by omega
    have h1 := henv.1
    rw [hE] at h1
    have h5m : 5 ^ (m + excessSum78 m a) = 5 ^ m * 5 ^ excessSum78 m a := pow_add _ _ _
    have h2m : 2 ^ (2 * m + 1 + excessSum78 m a) = 2 * 4 ^ m * 2 ^ excessSum78 m a := by
      rw [pow_add, show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one,
          show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h5m, h2m] at h1
    have hpowA : 5 * 2 ^ (excessSum78 m a - 1) ≤ 5 ^ excessSum78 m a := by
      have hs : excessSum78 m a = 1 + (excessSum78 m a - 1) := by omega
      conv_rhs => rw [hs, pow_add, pow_one]
      exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega : 2 ≤ 5) _)
    have h2A : 2 ^ excessSum78 m a = 2 * 2 ^ (excessSum78 m a - 1) := by
      conv_lhs => rw [show excessSum78 m a = 1 + (excessSum78 m a - 1) by omega, pow_add, pow_one]
    have h45 : 4 * 4 ^ m ≤ 5 * 5 ^ m := by
      have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    have hmul : 2 * 4 ^ m * 2 ^ excessSum78 m a ≤ 5 ^ m * 5 ^ excessSum78 m a := by
      rw [h2A]
      calc 2 * 4 ^ m * (2 * 2 ^ (excessSum78 m a - 1))
          = (4 * 4 ^ m) * 2 ^ (excessSum78 m a - 1) := by ring
        _ ≤ (5 * 5 ^ m) * 2 ^ (excessSum78 m a - 1) := Nat.mul_le_mul_right _ h45
        _ = 5 ^ m * (5 * 2 ^ (excessSum78 m a - 1)) := by ring
        _ ≤ 5 ^ m * 5 ^ excessSum78 m a := Nat.mul_le_mul_left _ hpowA
    omega
  have ha1 : ∀ j < m, a j = 1 := (excessSum78_eq_zero_iff (fun j hj => (hF.1 j hj).2.2.1)).mp hA0
  refine ⟨⟨hm_le3, ha1⟩, ?_⟩
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · left
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB
    have hb0 : b 0 = 2 := by omega
    have hstep := hF.2 0 (by omega)
    simp only [Nat.mod_one, ha1 0 (by omega), hb0] at hstep
    exact ⟨rfl, hb0, by omega⟩
  · exfalso
    have hb0 := (hF.1 0 (by omega)).2.2.2
    have hb1 := (hF.1 1 (by omega)).2.2.2
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB
    have hs0 := hF.2 0 (by omega)
    have hs1 := hF.2 1 (by omega)
    simp only [show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
      ha1 0 (by omega), ha1 1 (by omega)] at hs0 hs1
    have hbc : (b 0 = 2 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 2) := by omega
    rcases hbc with ⟨hb0e, hb1e⟩ | ⟨hb0e, hb1e⟩
    · rw [hb0e] at hs0; rw [hb1e] at hs1; omega
    · rw [hb0e] at hs0; rw [hb1e] at hs1; omega
  · right
    have hb0 := (hF.1 0 (by omega)).2.2.2
    have hb1 := (hF.1 1 (by omega)).2.2.2
    have hb2 := (hF.1 2 (by omega)).2.2.2
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB
    have hs0 := hF.2 0 (by omega)
    have hs1 := hF.2 1 (by omega)
    have hs2 := hF.2 2 (by omega)
    simp only [show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide,
      show (2 + 1) % 3 = 0 by decide,
      ha1 0 (by omega), ha1 1 (by omega), ha1 2 (by omega)] at hs0 hs1 hs2
    have hbc : (b 0 = 2 ∧ b 1 = 1 ∧ b 2 = 1) ∨
        (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 1) ∨ (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2) := by omega
    refine ⟨rfl, ?_⟩
    rcases hbc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2; left; exact ⟨h0, h1, h2, by omega, by omega, by omega⟩
    · rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2; right; left; exact ⟨h0, h1, h2, by omega, by omega, by omega⟩
    · rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2; right; right; exact ⟨h0, h1, h2, by omega, by omega, by omega⟩

private theorem plus_E1_q5_genuine_empty_78 {m : ℕ} (hm : 1 ≤ m) {x a b : ℕ → ℕ}
    (hb : ∀ j < m, 1 ≤ b j) (hE : excessSum78 m b = 1) :
    ¬ HetWaveCircuitPlus78 5 1 m x a (fun j => b j + 1) := by
  intro hH
  have hF := genuine_plus_to_formal_78 (by omega) hm hb hH
  have hcl := plus_E1_q5_formal_classify_78 hm hE hF.1
  have hmul0 := hF.2 0 (by omega)
  have ha0 : a 0 = 1 := hcl.1.2 0 (by omega)
  rcases hcl.2 with ⟨_, _, ht0⟩ | ⟨_, hrot⟩
  · rw [ht0, ha0] at hmul0; omega
  · rcases hrot with ⟨_, _, _, ht0, _, _⟩ | ⟨_, _, _, ht0, _, _⟩ | ⟨_, _, _, ht0, _, _⟩
    · rw [ht0, ha0] at hmul0; omega
    · rw [ht0, ha0] at hmul0; omega
    · rw [ht0, ha0] at hmul0; omega

private theorem plus_E2_q_ge17_empty_78 {q m : ℕ} (hq : 17 ≤ q) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hE : excessSum78 m b = 2) :
    ¬ FormalWaveCircuitPlus78 q m t a b := by
  intro hF
  have hlt := (plus_joint_excess_envelope_78 (by omega) hm hF).2
  rw [hE] at hlt
  have h4 : 2 ^ (2 + 2 * m) = 4 * 4 ^ m := by
    rw [pow_add, show 2 ^ 2 = 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4] at hlt
  have hcut : 4 * 4 ^ m ≤ 17 ^ m :=
    pow_cutoff_ge_base_78 (by omega : 4 ≤ 17) (by norm_num : 4 * 4 ^ 1 ≤ 17 ^ 1) m hm
  have hle : 17 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
  omega

private theorem plus_E2_q9_to_15_classify_78 {q m : ℕ} (hq9 : 9 ≤ q) (hq15 : q ≤ 15) (hqo : q % 2 = 1)
    (hm : 1 ≤ m) {t a b : ℕ → ℕ} (hE : excessSum78 m b = 2) (hF : FormalWaveCircuitPlus78 q m t a b) :
    m = 1 ∧ a 0 = 1 ∧ b 0 = 3 ∧ ((q = 9 ∧ t 0 = 1) ∨ (q = 15 ∧ t 0 = 7)) := by
  have henv := plus_joint_excess_envelope_78 (by omega) hm hF
  have hm1 : m = 1 := by
    by_contra hne
    have hge2 : 2 ≤ m := by omega
    have h2 := henv.2
    rw [hE] at h2
    have h4 : 2 ^ (2 + 2 * m) = 4 * 4 ^ m := by
      rw [pow_add, show 2 ^ 2 = 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at h2
    have hcut : 4 * 4 ^ m ≤ 9 ^ m :=
      pow_cutoff_ge_base_78 (by omega : 4 ≤ 9) (by norm_num : 4 * 4 ^ 2 ≤ 9 ^ 2) m hge2
    have hle : 9 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq9 m
    omega
  subst hm1
  have hA0 : excessSum78 1 a = 0 := by
    by_contra hne
    have hge1 : 1 ≤ excessSum78 1 a := by omega
    have h1 := henv.1
    rw [hE] at h1
    have hl : 9 ^ (1 + excessSum78 1 a) ≤ q ^ (1 + excessSum78 1 a) := Nat.pow_le_pow_left hq9 _
    have h9 : 9 ^ (1 + excessSum78 1 a) = 9 * 9 ^ excessSum78 1 a := by rw [pow_add, pow_one]
    have h2 : 2 ^ (2 * 1 + 2 + excessSum78 1 a) = 16 * 2 ^ excessSum78 1 a := by
      rw [show 2 * 1 + 2 + excessSum78 1 a = 4 + excessSum78 1 a by omega, pow_add]; ring
    have hcut : 16 * 2 ^ excessSum78 1 a ≤ 9 * 9 ^ excessSum78 1 a := by
      have h9b := pow_cutoff_ge_base_78 (by omega : 2 ≤ 9) (by norm_num : 2 * 2 ^ 1 ≤ 9 ^ 1) (excessSum78 1 a) hge1
      omega
    omega
  have ha0 : a 0 = 1 := (excessSum78_eq_zero_iff (fun j hj => (hF.1 j hj).2.2.1)).mp hA0 0 (by omega)
  have hb0 : b 0 = 3 := by
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB; omega
  have hstep := hF.2 0 (by omega)
  simp only [Nat.mod_one, ha0, hb0] at hstep
  have hqc : q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 := by omega
  rcases hqc with rfl | rfl | rfl | rfl
  · exact ⟨rfl, ha0, hb0, Or.inl ⟨rfl, by omega⟩⟩
  · omega
  · omega
  · exact ⟨rfl, ha0, hb0, Or.inr ⟨rfl, by omega⟩⟩

private theorem plus_E2_q7_classify_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hE : excessSum78 m b = 2) (hF : FormalWaveCircuitPlus78 7 m t a b) :
    m = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ t 0 = 3 ∧ t 1 = 3 := by
  have henv := plus_joint_excess_envelope_78 (by omega) hm hF
  have hm_le2 : m ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ m := by omega
    have h2 := henv.2
    rw [hE] at h2
    have h4 : 2 ^ (2 + 2 * m) = 4 * 4 ^ m := by
      rw [pow_add, show 2 ^ 2 = 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at h2
    have hcut : 4 * 4 ^ m ≤ 7 ^ m :=
      pow_cutoff_ge_base_78 (by omega : 4 ≤ 7) (by norm_num : 4 * 4 ^ 3 ≤ 7 ^ 3) m hge3
    omega
  have hA0 : excessSum78 m a = 0 := by
    by_contra hne
    have hge1 : 1 ≤ excessSum78 m a := by omega
    have h1 := henv.1
    rw [hE] at h1
    have h7m : 7 ^ (m + excessSum78 m a) = 7 ^ m * 7 ^ excessSum78 m a := pow_add _ _ _
    have h2m : 2 ^ (2 * m + 2 + excessSum78 m a) = 4 * 4 ^ m * 2 ^ excessSum78 m a := by
      rw [pow_add, show 2 * m + 2 = 2 + 2 * m by omega, pow_add,
          show 2 ^ 2 = 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h7m, h2m] at h1
    have hpowA : 7 * 2 ^ (excessSum78 m a - 1) ≤ 7 ^ excessSum78 m a := by
      conv_rhs => rw [show excessSum78 m a = 1 + (excessSum78 m a - 1) by omega, pow_add, pow_one]
      exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega : 2 ≤ 7) _)
    have h2A : 2 ^ excessSum78 m a = 2 * 2 ^ (excessSum78 m a - 1) := by
      conv_lhs => rw [show excessSum78 m a = 1 + (excessSum78 m a - 1) by omega, pow_add, pow_one]
    have h47 : 8 * 4 ^ m ≤ 7 * 7 ^ m := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    have hmul : 4 * 4 ^ m * 2 ^ excessSum78 m a ≤ 7 ^ m * 7 ^ excessSum78 m a := by
      rw [h2A]
      calc 4 * 4 ^ m * (2 * 2 ^ (excessSum78 m a - 1))
          = (8 * 4 ^ m) * 2 ^ (excessSum78 m a - 1) := by ring
        _ ≤ (7 * 7 ^ m) * 2 ^ (excessSum78 m a - 1) := Nat.mul_le_mul_right _ h47
        _ = 7 ^ m * (7 * 2 ^ (excessSum78 m a - 1)) := by ring
        _ ≤ 7 ^ m * 7 ^ excessSum78 m a := Nat.mul_le_mul_left _ hpowA
    omega
  have ha1 : ∀ j < m, a j = 1 := (excessSum78_eq_zero_iff (fun j hj => (hF.1 j hj).2.2.1)).mp hA0
  have hmc : m = 1 ∨ m = 2 := by omega
  rcases hmc with rfl | rfl
  · exfalso
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB
    have hb0 : b 0 = 3 := by omega
    have hstep := hF.2 0 (by omega)
    simp only [Nat.mod_one, ha1 0 (by omega), hb0] at hstep
    omega
  · have hb0 := (hF.1 0 (by omega)).2.2.2
    have hb1 := (hF.1 1 (by omega)).2.2.2
    have hB := excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
    rw [hE] at hB; simp only [sumNat78] at hB
    have hs0 := hF.2 0 (by omega)
    have hs1 := hF.2 1 (by omega)
    simp only [show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
      ha1 0 (by omega), ha1 1 (by omega)] at hs0 hs1
    have hbc : (b 0 = 3 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 3) ∨ (b 0 = 2 ∧ b 1 = 2) := by omega
    rcases hbc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0] at hs0; rw [h1] at hs1; omega
    · rw [h0] at hs0; rw [h1] at hs1; omega
    · rw [h0] at hs0; rw [h1] at hs1
      exact ⟨rfl, ha1 0 (by omega), ha1 1 (by omega), h0, h1, by omega, by omega⟩

private theorem checkFiveE2GenuineAll78_true : checkFiveE2GenuineAll78 = true := by decide

private theorem plus_E2_q5_cutoffs_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hE : excessSum78 m b = 2) (hF : FormalWaveCircuitPlus78 5 m t a b) :
    (m = 1 ∧ excessSum78 1 a ≤ 1) ∨
    (m = 2 ∧ excessSum78 2 a ≤ 1) ∨
    (m = 3 ∧ excessSum78 3 a = 0) ∨
    (m = 4 ∧ excessSum78 4 a = 0) ∨
    (m = 5 ∧ excessSum78 5 a = 0) ∨
    (m = 6 ∧ excessSum78 6 a = 0) := by
  have henv := plus_joint_excess_envelope_78 (by omega) hm hF
  have hm_le6 : m ≤ 6 := by
    by_contra hgt
    have hge7 : 7 ≤ m := by omega
    have h2 := henv.2
    rw [hE] at h2
    have h4 : 2 ^ (2 + 2 * m) = 4 * 4 ^ m := by
      rw [pow_add, show 2 ^ 2 = 4 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at h2
    have hcut : 4 * 4 ^ m ≤ 5 ^ m :=
      pow_cutoff_ge_base_78 (by omega : 4 ≤ 5) (by norm_num : 4 * 4 ^ 7 ≤ 5 ^ 7) m hge7
    omega
  have h1 := henv.1
  rw [hE] at h1
  have hcutA : ∀ (k0 : ℕ), 2 ^ (2 * m + 2 + k0) ≤ 5 ^ (m + k0) → excessSum78 m a < k0 := by
    intro k0 hk0
    by_contra hge
    have hshift : 2 ^ (2 * m + 2 + excessSum78 m a) ≤ 5 ^ (m + excessSum78 m a) := by
      rw [show 2 * m + 2 + excessSum78 m a = (2 * m + 2 + k0) + (excessSum78 m a - k0) by omega,
          show m + excessSum78 m a = (m + k0) + (excessSum78 m a - k0) by omega,
          pow_add 2 (2 * m + 2 + k0), pow_add 5 (m + k0)]
      exact Nat.mul_le_mul hk0 (Nat.pow_le_pow_left (by omega : 2 ≤ 5) _)
    omega
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, by have := hcutA 2 (by norm_num); omega⟩
  · right; left; exact ⟨rfl, by have := hcutA 2 (by norm_num); omega⟩
  · right; right; left; exact ⟨rfl, by have := hcutA 1 (by norm_num); omega⟩
  · right; right; right; left; exact ⟨rfl, by have := hcutA 1 (by norm_num); omega⟩
  · right; right; right; right; left; exact ⟨rfl, by have := hcutA 1 (by norm_num); omega⟩
  · right; right; right; right; right; exact ⟨rfl, by have := hcutA 1 (by norm_num); omega⟩

private theorem plus_E2_q5_genuine_classify_78 {m : ℕ} (hm : 1 ≤ m) {x a b : ℕ → ℕ}
    (hb : ∀ j < m, 1 ≤ b j) (hE : excessSum78 m b = 2)
    (hH : HetWaveCircuitPlus78 5 1 m x a (fun j => b j + 1)) :
    (m = 1 ∧ a 0 = 2 ∧ b 0 = 3 ∧ x 0 = 1) ∨
    (m = 2 ∧ a 0 = 2 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 17 ∧ x 1 = 27) ∨
    (m = 2 ∧ a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 27 ∧ x 1 = 17) := by
  have hF_pair := genuine_plus_to_formal_78 (by omega) hm hb hH
  have hF := hF_pair.1
  have hcut := plus_E2_q5_cutoffs_78 hm hE hF
  set al := toListFrom78 a 0 m
  set bl := toListFrom78 b 0 m
  have hal_mem : al ∈ genComps78 m (excessSum78 m a) :=
    mem_genComps78 (fun j hj => (hF.1 j hj).2.2.1)
  have hbl_mem : bl ∈ genComps78 m 2 := by
    rw [← hE]; exact mem_genComps78 (fun j hj => (hF.1 j hj).2.2.2)
  have hpair_mem : ∃ aMax, (m, aMax) ∈ ([(1, 1), (2, 1), (3, 0), (4, 0), (5, 0), (6, 0)] : List (ℕ × ℕ)) ∧
      excessSum78 m a ≤ aMax := by
    rcases hcut with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
  rcases hpair_mem with ⟨aMax, hp_mem, ha_le⟩
  have hentry : checkFiveE2GenuineEntry78 m al bl = true := by
    have hall := List.all_eq_true.mp checkFiveE2GenuineAll78_true (m, aMax) hp_mem
    have hbl_all := List.all_eq_true.mp hall bl hbl_mem
    have ha_all := List.all_eq_true.mp hbl_all (excessSum78 m a) (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp ha_all al hal_mem
  have ha_eq : ∀ j < m, nthZ78 al j = a j := fun j hj => by
    simpa using nthZ78_toListFrom78 a m 0 j hj
  have hb_eq : ∀ j < m, nthZ78 bl j = b j := fun j hj => by
    simpa using nthZ78_toListFrom78 b m 0 j hj
  have hK_eq : sumNat78 m (nthZ78 al) = sumNat78 m a := sumNat78_congr ha_eq
  have hB_eq : sumNat78 m (nthZ78 bl) = sumNat78 m b := sumNat78_congr hb_eq
  have hW_eq : waveNum78 5 m (nthZ78 al) (nthZ78 bl) = waveNum78 5 m a b :=
    waveNum78_congr ha_eq hb_eq
  have hfull := formal_plus_full_eq_78 hm hF
  have hlt : 5 ^ sumNat78 m (nthZ78 al) < 2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al)) := by
    rw [hK_eq, hB_eq]; exact hfull.1
  set D := 2 ^ (sumNat78 m b + sumNat78 m a) - 5 ^ sumNat78 m a
  have hDpos : 0 < D := by have := hfull.1; omega
  have hN_eq : waveNum78 5 m a b = D * (((5 - 2) * x 0 + 1) / 2 ^ a 0) := hfull.2.symm
  have hmod0 : waveNum78 5 m (nthZ78 al) (nthZ78 bl) %
      (2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al)) - 5 ^ sumNat78 m (nthZ78 al)) = 0 := by
    rw [hW_eq, hK_eq, hB_eq, hN_eq, Nat.mul_mod_right]
  have hdiv_eq : waveNum78 5 m (nthZ78 al) (nthZ78 bl) /
      (2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al)) - 5 ^ sumNat78 m (nthZ78 al)) =
      ((5 - 2) * x 0 + 1) / 2 ^ a 0 := by
    rw [hW_eq, hK_eq, hB_eq, hN_eq, Nat.mul_div_right _ hDpos]
  have ht0_odd : (((5 - 2) * x 0 + 1) / 2 ^ a 0) % 2 = 1 := (hF.1 0 (by omega)).2.1
  have hX0_eq : 2 ^ nthZ78 al 0 * (((5 - 2) * x 0 + 1) / 2 ^ a 0) - 1 = 3 * x 0 := by
    rw [ha_eq 0 (by omega)]
    have hm0 := hF_pair.2 0 (by omega)
    omega
  have hX0_mod3 : (2 ^ nthZ78 al 0 * (((5 - 2) * x 0 + 1) / 2 ^ a 0) - 1) % 3 = 0 := by
    rw [hX0_eq]; omega
  unfold checkFiveE2GenuineEntry78 at hentry
  dsimp only at hentry
  simp only [hlt, ↓reduceIte, hmod0, beq_self_eq_true, hdiv_eq, ht0_odd, hX0_mod3,
    Bool.and_self, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hentry
  have hlen_fn : ∀ s k, (toListFrom78 a s k).length = k := fun s k => by
    induction k generalizing s with
    | zero => rfl
    | succ u ihu => simp [toListFrom78, ihu]
  rcases hentry with (⟨hal1, hbl1⟩ | ⟨hal2, hbl2⟩) | ⟨hal3, hbl3⟩
  · have hm1 : m = 1 := by
      have hlen := hlen_fn 0 m
      change al.length = m at hlen
      rw [hal1] at hlen; simpa using hlen.symm
    subst hm1
    have ha0 : a 0 = 2 := by have := ha_eq 0 (by omega); rw [hal1] at this; simpa [nthZ78] using this.symm
    have hb0 : b 0 = 3 := by have := hb_eq 0 (by omega); rw [hbl1] at this; simpa [nthZ78] using this.symm
    have hstep := hF.2 0 (by omega)
    simp only [Nat.mod_one, ha0, hb0] at hstep
    have hm0 := hF_pair.2 0 (by omega)
    rw [ha0] at hm0
    left; exact ⟨rfl, ha0, hb0, by omega⟩
  · have hm2 : m = 2 := by
      have hlen := hlen_fn 0 m
      change al.length = m at hlen
      rw [hal2] at hlen; simpa using hlen.symm
    subst hm2
    have ha0 : a 0 = 2 := by have := ha_eq 0 (by omega); rw [hal2] at this; simpa [nthZ78] using this.symm
    have ha1 : a 1 = 1 := by have := ha_eq 1 (by omega); rw [hal2] at this; simpa [nthZ78] using this.symm
    have hb0 : b 0 = 2 := by have := hb_eq 0 (by omega); rw [hbl2] at this; simpa [nthZ78] using this.symm
    have hb1 : b 1 = 2 := by have := hb_eq 1 (by omega); rw [hbl2] at this; simpa [nthZ78] using this.symm
    have hs0 := hF.2 0 (by omega)
    have hs1 := hF.2 1 (by omega)
    simp only [show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
      ha0, ha1, hb0, hb1] at hs0 hs1
    have hm0 := hF_pair.2 0 (by omega)
    have hm1 := hF_pair.2 1 (by omega)
    rw [ha0] at hm0; rw [ha1] at hm1
    right; left; exact ⟨rfl, ha0, ha1, hb0, hb1, by omega, by omega⟩
  · have hm2 : m = 2 := by
      have hlen := hlen_fn 0 m
      change al.length = m at hlen
      rw [hal3] at hlen; simpa using hlen.symm
    subst hm2
    have ha0 : a 0 = 1 := by have := ha_eq 0 (by omega); rw [hal3] at this; simpa [nthZ78] using this.symm
    have ha1 : a 1 = 2 := by have := ha_eq 1 (by omega); rw [hal3] at this; simpa [nthZ78] using this.symm
    have hb0 : b 0 = 2 := by have := hb_eq 0 (by omega); rw [hbl3] at this; simpa [nthZ78] using this.symm
    have hb1 : b 1 = 2 := by have := hb_eq 1 (by omega); rw [hbl3] at this; simpa [nthZ78] using this.symm
    have hs0 := hF.2 0 (by omega)
    have hs1 := hF.2 1 (by omega)
    simp only [show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
      ha0, ha1, hb0, hb1] at hs0 hs1
    have hm0 := hF_pair.2 0 (by omega)
    have hm1 := hF_pair.2 1 (by omega)
    rw [ha0] at hm0; rw [ha1] at hm1
    right; right; exact ⟨rfl, ha0, ha1, hb0, hb1, by omega, by omega⟩

/-- **Flagship Theorem 2**: Universal All-`m` (`∀ m ≥ 1` to `+∞`!) Excess-Descent (`E = ∑ (b_j - 1)`)
Envelope & Complete Zero-Baker Classifications for `E = 0, 1, 2` Across ALL Odd `q ≥ 5`. -/
theorem universal_all_m_excess_descent_envelope_and_complete_zero_baker_classification :
    -- Part 1: Universal all-`m`, all-odd-`q ≥ 3` joint & pure excess-descent envelopes
    (∀ q m : ℕ, 3 ≤ q → 1 ≤ m → ∀ t a b : ℕ → ℕ, FormalWaveCircuitPlus78 q m t a b →
      q ^ (m + excessSum78 m a) < 2 ^ (2 * m + excessSum78 m b + excessSum78 m a) ∧
      q ^ m < 2 ^ (excessSum78 m b + 2 * m)) ∧
    -- Part 2: Complete all-`m`, all-odd-`q ≥ 5` kill for `E = 0` (even formal!)
    (∀ q m : ℕ, 5 ≤ q → 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m b = 0 →
      ¬ FormalWaveCircuitPlus78 q m t a b) ∧
    -- Part 3: Complete all-`m`, all-odd-`q ≥ 5` classification for `E = 1` (Formal AND Genuine!)
    ((∀ q m : ℕ, 9 ≤ q → 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m b = 1 →
        ¬ FormalWaveCircuitPlus78 q m t a b) ∧
     (∀ m : ℕ, 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m b = 1 →
        FormalWaveCircuitPlus78 7 m t a b → m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ t 0 = 3) ∧
     (∀ m : ℕ, 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m b = 1 →
        FormalWaveCircuitPlus78 5 m t a b →
        (m ≤ 3 ∧ ∀ j < m, a j = 1) ∧
        ((m = 1 ∧ b 0 = 2 ∧ t 0 = 1) ∨
         (m = 3 ∧
           ((b 0 = 2 ∧ b 1 = 1 ∧ b 2 = 1 ∧ t 0 = 49 ∧ t 1 = 31 ∧ t 2 = 39) ∨
            (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 1 ∧ t 0 = 39 ∧ t 1 = 49 ∧ t 2 = 31) ∨
            (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ t 0 = 31 ∧ t 1 = 39 ∧ t 2 = 49))))) ∧
     -- Combined Genuine Integer `E = 1` (`∀ m ≥ 1, ∀` odd `q ≥ 5`): UNIQUELY `7x + 1 {1}`!
     (∀ q m : ℕ, 5 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a b : ℕ → ℕ,
        (∀ j < m, 1 ≤ b j) → excessSum78 m b = 1 →
        HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1) →
        q = 7 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ x 0 = 1)) ∧
    -- Part 4: Complete all-`m`, all-odd-`q ≥ 5` Genuine Integer classification for `E ≤ 2`
    -- (and exact primitive `E ≤ 2` atlas: ONLY `7x+1 {1}`, `5x+1 {1,3}`, `5x+1 {17,43,27}`, `15x+1 {1}`!)
    (∀ q m : ℕ, 5 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a b : ℕ → ℕ,
      (∀ j < m, 1 ≤ b j) → excessSum78 m b ≤ 2 →
      HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1) →
      (q = 7 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 1 ∧ a 0 = 2 ∧ b 0 = 3 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 2 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 17 ∧ x 1 = 27) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 27 ∧ x 1 = 17) ∨
      (q = 7 ∧ m = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 1 ∧ x 1 = 1) ∨
      (q = 15 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 3 ∧ x 0 = 1)) ∧
    -- Part 5: Primitive Genuine `q x + 1` (`∀ m ≥ 1, ∀` odd `q ≥ 5, E ≤ 2`) eliminates the `q = 7, m = 2` lift!
    (∀ q m : ℕ, 5 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a b : ℕ → ℕ,
      (∀ j < m, 1 ≤ b j) → excessSum78 m b ≤ 2 → IsPrimitive78 m a b →
      HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1) →
      (q = 7 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 1 ∧ a 0 = 2 ∧ b 0 = 3 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 2 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 17 ∧ x 1 = 27) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 27 ∧ x 1 = 17) ∨
      (q = 15 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 3 ∧ x 0 = 1)) := by
  have hgenE1 : ∀ q m : ℕ, 5 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a b : ℕ → ℕ,
      (∀ j < m, 1 ≤ b j) → excessSum78 m b = 1 →
      HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1) →
      q = 7 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ x 0 = 1 := by
    intro q m hq5 hqo hm x a b hb hE hH
    have hF := genuine_plus_to_formal_78 (by omega) hm hb hH
    by_cases hq9 : 9 ≤ q
    · exact absurd hF.1 (plus_E1_q_ge9_empty_78 hq9 hm hE)
    · have hq57 : q = 5 ∨ q = 7 := by omega
      rcases hq57 with rfl | rfl
      · exact absurd hH (plus_E1_q5_genuine_empty_78 hm hb hE)
      · have h7 := plus_E1_q7_unique_78 hm hE hF.1
        have hm0 := hF.2 0 (by omega)
        rw [h7.2.2.2, h7.2.1] at hm0
        exact ⟨rfl, h7.1, h7.2.1, h7.2.2.1, by omega⟩
  have hgenLe2 : ∀ q m : ℕ, 5 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a b : ℕ → ℕ,
      (∀ j < m, 1 ≤ b j) → excessSum78 m b ≤ 2 →
      HetWaveCircuitPlus78 q 1 m x a (fun j => b j + 1) →
      (q = 7 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 2 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 1 ∧ a 0 = 2 ∧ b 0 = 3 ∧ x 0 = 1) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 2 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 17 ∧ x 1 = 27) ∨
      (q = 5 ∧ m = 2 ∧ a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 27 ∧ x 1 = 17) ∨
      (q = 7 ∧ m = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ b 0 = 2 ∧ b 1 = 2 ∧ x 0 = 1 ∧ x 1 = 1) ∨
      (q = 15 ∧ m = 1 ∧ a 0 = 1 ∧ b 0 = 3 ∧ x 0 = 1) := by
    intro q m hq5 hqo hm x a b hb hEle2 hH
    have hF := genuine_plus_to_formal_78 (by omega) hm hb hH
    have hEc : excessSum78 m b = 0 ∨ excessSum78 m b = 1 ∨ excessSum78 m b = 2 := by omega
    rcases hEc with hE0 | hE1 | hE2
    · exact absurd hF.1 (plus_E0_empty_78 hq5 hm hE0)
    · left; exact hgenE1 q m hq5 hqo hm x a b hb hE1 hH
    · by_cases hq17 : 17 ≤ q
      · exact absurd hF.1 (plus_E2_q_ge17_empty_78 hq17 hm hE2)
      · by_cases hq9 : 9 ≤ q
        · have hcl := plus_E2_q9_to_15_classify_78 hq9 (by omega) hqo hm hE2 hF.1
          have hm0 := hF.2 0 (by omega)
          rcases hcl.2.2.2 with ⟨rfl, ht0⟩ | ⟨rfl, ht0⟩
          · rw [ht0, hcl.2.1] at hm0; omega
          · rw [ht0, hcl.2.1] at hm0
            right; right; right; right; right
            exact ⟨rfl, hcl.1, hcl.2.1, hcl.2.2.1, by omega⟩
        · have hq57 : q = 5 ∨ q = 7 := by omega
          rcases hq57 with rfl | rfl
          · rcases plus_E2_q5_genuine_classify_78 hm hb hE2 hH with h1 | h2 | h3
            · right; left; exact ⟨rfl, h1⟩
            · right; right; left; exact ⟨rfl, h2⟩
            · right; right; right; left; exact ⟨rfl, h3⟩
          · have h7 := plus_E2_q7_classify_78 hm hE2 hF.1
            have hm0 := hF.2 0 (by omega)
            have hm1 := hF.2 1 (by omega)
            rw [h7.2.2.2.2.2.1, h7.2.1] at hm0
            rw [h7.2.2.2.2.2.2, h7.2.2.1] at hm1
            right; right; right; right; left
            exact ⟨rfl, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, by omega, by omega⟩
  refine ⟨fun q m hq hm t a b hF => plus_joint_excess_envelope_78 hq hm hF,
          fun q m hq hm t a b hE => plus_E0_empty_78 hq hm hE,
          ⟨fun q m hq hm t a b hE => plus_E1_q_ge9_empty_78 hq hm hE,
           fun m hm t a b hE hF => plus_E1_q7_unique_78 hm hE hF,
           fun m hm t a b hE hF => plus_E1_q5_formal_classify_78 hm hE hF,
           hgenE1⟩,
          hgenLe2, ?_⟩
  intro q m hq5 hqo hm x a b hb hEle2 hprim hH
  rcases hgenLe2 q m hq5 hqo hm x a b hb hEle2 hH with h1 | h2 | h3 | h4 | h5 | h6
  · left; exact h1
  · right; left; exact h2
  · right; right; left; exact h3
  · right; right; right; left; exact h4
  · exfalso
    rcases h5 with ⟨_, rfl, ha0, ha1, hb0, hb1, _, _⟩
    have hper1 : IsCyclicPeriod78 2 a b 1 := by
      intro j hj
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · simp only [show (0 + 1) % 2 = 1 by decide]; exact ⟨by omega, by omega⟩
      · simp only [show (1 + 1) % 2 = 0 by decide]; exact ⟨by omega, by omega⟩
    exact hprim.2 1 (le_refl 1) (by omega) hper1
  · right; right; right; right; exact h6

/-! ## §5. Pillar 3 — Exact Dual `q x - 1` Excess-Ascent Envelope, Complete All-`m` `3x - 1` (`A_ex ≤ 4`) Classification, & Symmetry Breaking -/

private theorem minus_joint_excess_envelope_78 {q m : ℕ} (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitMinus78 q m t a b) :
    let E := excessSum78 m b
    let Aex := excessSum78 m a
    2 ^ (2 * m + E + Aex) < q ^ (m + Aex) ∧
    4 ^ m * 2 ^ (E + Aex) < q ^ (m + Aex) ∧
    4 ^ m * 2 ^ Aex < q ^ (m + Aex) := by
  have hK : excessSum78 m a + m = sumNat78 m a :=
    excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.1)
  have hB : excessSum78 m b + m = sumNat78 m b :=
    excessSum78_add_m (fun j hj => (hF.1 j hj).2.2.2)
  have hlt := (formal_minus_full_eq_78 hm hF).1
  set E := excessSum78 m b
  set Aex := excessSum78 m a
  have h1 : 2 ^ (2 * m + E + Aex) < q ^ (m + Aex) := by
    rw [show m + Aex = sumNat78 m a by omega,
        show 2 * m + E + Aex = sumNat78 m b + sumNat78 m a by omega]
    exact hlt
  have h2 : 4 ^ m * 2 ^ (E + Aex) < q ^ (m + Aex) := by
    have heq : 2 ^ (2 * m + E + Aex) = 4 ^ m * 2 ^ (E + Aex) := by
      rw [show 2 * m + E + Aex = 2 * m + (E + Aex) by omega, pow_add,
          show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    rwa [heq] at h1
  have h3 : 4 ^ m * 2 ^ Aex < q ^ (m + Aex) := by
    have hle : 2 ^ Aex ≤ 2 ^ (E + Aex) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 4 ^ m * 2 ^ Aex ≤ 4 ^ m * 2 ^ (E + Aex) := Nat.mul_le_mul_left _ hle
    omega
  exact ⟨h1, h2, h3⟩

private theorem minus_q3_Aex0_empty_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hA : excessSum78 m a = 0) : ¬ FormalWaveCircuitMinus78 3 m t a b := by
  intro hF
  have h3 := (minus_joint_excess_envelope_78 hm hF).2.2
  rw [hA, pow_zero, mul_one, add_zero] at h3
  have hle : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
  omega

private theorem checkThreeMinusAexLe4All78_true : checkThreeMinusAexLe4All78 = true := by decide

private theorem minus_q3_Aex_le4_cutoffs_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hA : excessSum78 m a ≤ 4) (hF : FormalWaveCircuitMinus78 3 m t a b) :
    (excessSum78 m a = 1 ∧ m = 1 ∧ excessSum78 m b = 0) ∨
    (excessSum78 m a = 2 ∧ ((m = 1 ∧ excessSum78 m b = 0) ∨ (m = 2 ∧ excessSum78 m b = 0))) ∨
    (excessSum78 m a = 3 ∧
      ((m = 1 ∧ excessSum78 m b ≤ 1) ∨ (m = 2 ∧ excessSum78 m b = 0) ∨
       (m = 3 ∧ excessSum78 m b = 0) ∨ (m = 4 ∧ excessSum78 m b = 0))) ∨
    (excessSum78 m a = 4 ∧
      ((m = 1 ∧ excessSum78 m b ≤ 1) ∨ (m = 2 ∧ excessSum78 m b ≤ 1) ∨
       (m = 3 ∧ excessSum78 m b ≤ 1) ∨ (m = 4 ∧ excessSum78 m b = 0) ∨
       (m = 5 ∧ excessSum78 m b = 0))) := by
  have henv := minus_joint_excess_envelope_78 hm hF
  have h2 := henv.2.1
  have h3 := henv.2.2
  have hAne0 : excessSum78 m a ≠ 0 := fun h0 => minus_q3_Aex0_empty_78 hm h0 hF
  have hm_cut : ∀ aEx m0, excessSum78 m a = aEx → 3 ^ (m0 + aEx) ≤ 4 ^ m0 * 2 ^ aEx → m < m0 := by
    intro aEx m0 hae hbase
    by_contra hge
    have hle : m0 ≤ m := by omega
    rw [hae] at h3
    have hshift : 3 ^ (m + aEx) ≤ 4 ^ m * 2 ^ aEx := by
      have hs : m = m0 + (m - m0) := by omega
      rw [show m + aEx = (m0 + aEx) + (m - m0) by omega, pow_add]
      conv_rhs => rw [hs, pow_add]
      calc 3 ^ (m0 + aEx) * 3 ^ (m - m0)
          ≤ (4 ^ m0 * 2 ^ aEx) * 4 ^ (m - m0) :=
              Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by omega : 3 ≤ 4) _)
        _ = 4 ^ m0 * 4 ^ (m - m0) * 2 ^ aEx := by ring
    omega
  have hE_cut : ∀ aEx e0, excessSum78 m a = aEx → 3 ^ (m + aEx) ≤ 4 ^ m * 2 ^ (e0 + aEx) →
      excessSum78 m b < e0 := by
    intro aEx e0 hae hbase
    by_contra hge
    have hle : e0 ≤ excessSum78 m b := by omega
    rw [hae] at h2
    have hpow : 2 ^ (e0 + aEx) ≤ 2 ^ (excessSum78 m b + aEx) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 4 ^ m * 2 ^ (e0 + aEx) ≤ 4 ^ m * 2 ^ (excessSum78 m b + aEx) :=
      Nat.mul_le_mul_left _ hpow
    omega
  have hAc : excessSum78 m a = 1 ∨ excessSum78 m a = 2 ∨
      excessSum78 m a = 3 ∨ excessSum78 m a = 4 := by omega
  rcases hAc with h1 | h2a | h3a | h4a
  · left
    have hmlt := hm_cut 1 2 h1 (by norm_num)
    have hm1 : m = 1 := by omega
    subst hm1
    have hElt := hE_cut 1 1 h1 (by norm_num)
    exact ⟨h1, rfl, by omega⟩
  · right; left
    have hmlt := hm_cut 2 3 h2a (by norm_num)
    have hmc : m = 1 ∨ m = 2 := by omega
    refine ⟨h2a, ?_⟩
    rcases hmc with rfl | rfl
    · left; exact ⟨rfl, by have := hE_cut 2 1 h2a (by norm_num); omega⟩
    · right; exact ⟨rfl, by have := hE_cut 2 1 h2a (by norm_num); omega⟩
  · right; right; left
    have hmlt := hm_cut 3 5 h3a (by norm_num)
    have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    refine ⟨h3a, ?_⟩
    rcases hmc with rfl | rfl | rfl | rfl
    · left; exact ⟨rfl, by have := hE_cut 3 2 h3a (by norm_num); omega⟩
    · right; left; exact ⟨rfl, by have := hE_cut 3 1 h3a (by norm_num); omega⟩
    · right; right; left; exact ⟨rfl, by have := hE_cut 3 1 h3a (by norm_num); omega⟩
    · right; right; right; exact ⟨rfl, by have := hE_cut 3 1 h3a (by norm_num); omega⟩
  · right; right; right
    have hmlt := hm_cut 4 6 h4a (by norm_num)
    have hmc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    refine ⟨h4a, ?_⟩
    rcases hmc with rfl | rfl | rfl | rfl | rfl
    · left; exact ⟨rfl, by have := hE_cut 4 2 h4a (by norm_num); omega⟩
    · right; left; exact ⟨rfl, by have := hE_cut 4 2 h4a (by norm_num); omega⟩
    · right; right; left; exact ⟨rfl, by have := hE_cut 4 2 h4a (by norm_num); omega⟩
    · right; right; right; left; exact ⟨rfl, by have := hE_cut 4 1 h4a (by norm_num); omega⟩
    · right; right; right; right; exact ⟨rfl, by have := hE_cut 4 1 h4a (by norm_num); omega⟩

private theorem nthZ78_replicate_78 (c : ℕ) :
    ∀ n j, j < n → nthZ78 (List.replicate n c) j = c := by
  intro n
  induction n with
  | zero => intro _ hj; omega
  | succ r ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ i => exact ih i (by omega)

private theorem minus_q3_Aex_le4_classify_78 {m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hA : excessSum78 m a ≤ 4) (hF : FormalWaveCircuitMinus78 3 m t a b) :
    m = excessSum78 m a ∧ 1 ≤ m ∧ m ≤ 4 ∧
    ∀ j < m, a j = 2 ∧ b j = 1 ∧ t j = 1 := by
  have hcut := minus_q3_Aex_le4_cutoffs_78 hm hA hF
  set aEx := excessSum78 m a
  set eVal := excessSum78 m b
  set al := toListFrom78 a 0 m
  set bl := toListFrom78 b 0 m
  have hal_mem : al ∈ genComps78 m aEx := mem_genComps78 (fun j hj => (hF.1 j hj).2.2.1)
  have hbl_mem : bl ∈ genComps78 m eVal := mem_genComps78 (fun j hj => (hF.1 j hj).2.2.2)
  have hspec_mem : ∃ eMax,
      (aEx, m, eMax) ∈ ([ (1, 1, 0),
        (2, 1, 0), (2, 2, 0),
        (3, 1, 1), (3, 2, 0), (3, 3, 0), (3, 4, 0),
        (4, 1, 1), (4, 2, 1), (4, 3, 1), (4, 4, 0), (4, 5, 0) ] : List (ℕ × ℕ × ℕ)) ∧
      eVal ≤ eMax := by
    rcases hcut with ⟨ha1, hm1, he0⟩ | ⟨ha2, h2⟩ | ⟨ha3, h3⟩ | ⟨ha4, h4⟩
    · exact ⟨0, by rw [ha1, hm1]; decide, by omega⟩
    · rcases h2 with ⟨hm1, he0⟩ | ⟨hm2, he0⟩
      · exact ⟨0, by rw [ha2, hm1]; decide, by omega⟩
      · exact ⟨0, by rw [ha2, hm2]; decide, by omega⟩
    · rcases h3 with ⟨hm1, he⟩ | ⟨hm2, he⟩ | ⟨hm3, he⟩ | ⟨hm4, he⟩
      · exact ⟨1, by rw [ha3, hm1]; decide, he⟩
      · exact ⟨0, by rw [ha3, hm2]; decide, by omega⟩
      · exact ⟨0, by rw [ha3, hm3]; decide, by omega⟩
      · exact ⟨0, by rw [ha3, hm4]; decide, by omega⟩
    · rcases h4 with ⟨hm1, he⟩ | ⟨hm2, he⟩ | ⟨hm3, he⟩ | ⟨hm4, he⟩ | ⟨hm5, he⟩
      · exact ⟨1, by rw [ha4, hm1]; decide, he⟩
      · exact ⟨1, by rw [ha4, hm2]; decide, he⟩
      · exact ⟨1, by rw [ha4, hm3]; decide, he⟩
      · exact ⟨0, by rw [ha4, hm4]; decide, by omega⟩
      · exact ⟨0, by rw [ha4, hm5]; decide, by omega⟩
  rcases hspec_mem with ⟨eMax, hs_mem, he_le⟩
  have hentry : checkThreeMinusAexEntry78 aEx m al bl = true := by
    have hall := List.all_eq_true.mp checkThreeMinusAexLe4All78_true (aEx, m, eMax) hs_mem
    dsimp only at hall
    have hal_all := List.all_eq_true.mp hall al hal_mem
    have he_all := List.all_eq_true.mp hal_all eVal (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp he_all bl hbl_mem
  have ha_eq : ∀ j < m, nthZ78 al j = a j := fun j hj => by
    simpa using nthZ78_toListFrom78 a m 0 j hj
  have hb_eq : ∀ j < m, nthZ78 bl j = b j := fun j hj => by
    simpa using nthZ78_toListFrom78 b m 0 j hj
  have hK_eq : sumNat78 m (nthZ78 al) = sumNat78 m a := sumNat78_congr ha_eq
  have hB_eq : sumNat78 m (nthZ78 bl) = sumNat78 m b := sumNat78_congr hb_eq
  have hW_eq : waveNum78 3 m (nthZ78 al) (nthZ78 bl) = waveNum78 3 m a b :=
    waveNum78_congr ha_eq hb_eq
  have hfull := formal_minus_full_eq_78 hm hF
  have hlt : 2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al)) < 3 ^ sumNat78 m (nthZ78 al) := by
    rw [hK_eq, hB_eq]; exact hfull.1
  set D := 3 ^ sumNat78 m a - 2 ^ (sumNat78 m b + sumNat78 m a)
  have hDpos : 0 < D := by have := hfull.1; omega
  have hN_eq : waveNum78 3 m a b = D * t 0 := hfull.2.symm
  have hmod0 : waveNum78 3 m (nthZ78 al) (nthZ78 bl) %
      (3 ^ sumNat78 m (nthZ78 al) - 2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al))) = 0 := by
    rw [hW_eq, hK_eq, hB_eq, hN_eq, Nat.mul_mod_right]
  have hdiv_eq : waveNum78 3 m (nthZ78 al) (nthZ78 bl) /
      (3 ^ sumNat78 m (nthZ78 al) - 2 ^ (sumNat78 m (nthZ78 bl) + sumNat78 m (nthZ78 al))) = t 0 := by
    rw [hW_eq, hK_eq, hB_eq, hN_eq, Nat.mul_div_right _ hDpos]
  have ht0_odd : t 0 % 2 = 1 := (hF.1 0 (by omega)).2.1
  unfold checkThreeMinusAexEntry78 at hentry
  dsimp only at hentry
  simp only [hlt, ↓reduceIte, hmod0, beq_self_eq_true, hdiv_eq, ht0_odd, Bool.and_eq_true, beq_iff_eq] at hentry
  rcases hentry with ⟨⟨⟨hm_aEx, hal_rep⟩, hbl_rep⟩, ht0_1⟩
  have ha2 : ∀ j < m, a j = 2 := fun j hj => by
    rw [← ha_eq j hj, hal_rep, nthZ78_replicate_78 2 m j hj]
  have hb1 : ∀ j < m, b j = 1 := fun j hj => by
    rw [← hb_eq j hj, hbl_rep, nthZ78_replicate_78 1 m j hj]
  -- Apply Pillar 1 (`1`-periodicity of `(a, b)`) to deduce `t j = t 0 = 1` for ALL `j < m`!
  have hper1 : IsCyclicPeriod78 (m * 1) a b 1 := by
    rw [mul_one]
    intro j hj
    have hlt1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    exact ⟨by rw [ha2 _ hlt1, ha2 j hj], by rw [hb1 _ hlt1, hb1 j hj]⟩
  have hFm1 : FormalWaveCircuitMinus78 3 (m * 1) t a b := by rwa [mul_one]
  have hdesc := formal_minus_periodic_descent_78 hm (le_refl 1) hper1 hFm1
  refine ⟨hm_aEx, hm, by omega, fun j hj => ?_⟩
  have htj : t j = t 0 := by
    have h := hdesc.1 j (by omega)
    simpa [Nat.mod_one] using h
  exact ⟨ha2 j hj, hb1 j hj, by omega⟩

/-- **Flagship Theorem 3**: Exact Dual `q x - 1` Excess-Ascent Envelope, Complete All-`m` Zero-Baker
`3x - 1` (`A_ex ≤ 4`) Classification, Dual Symmetry Breaking, & All `6` Concrete Sharpness Witnesses. -/
theorem universal_dual_negative_excess_ascent_envelope_three_x_minus_one_classification_and_symmetry_breaking :
    -- Part 1: Universal all-`m`, all-odd-`q ≥ 3` dual `q x - 1` excess-ascent envelope
    (∀ q m : ℕ, 1 ≤ m → ∀ t a b : ℕ → ℕ, FormalWaveCircuitMinus78 q m t a b →
      2 ^ (2 * m + excessSum78 m b + excessSum78 m a) < q ^ (m + excessSum78 m a) ∧
      4 ^ m * 2 ^ (excessSum78 m b + excessSum78 m a) < q ^ (m + excessSum78 m a) ∧
      4 ^ m * 2 ^ excessSum78 m a < q ^ (m + excessSum78 m a)) ∧
    -- Part 2: Complete all-`m` (`∀ m ≥ 1` to `+∞`!) `3x - 1` classification for `A_ex ≤ 4`
    ((∀ m : ℕ, 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m a = 0 →
        ¬ FormalWaveCircuitMinus78 3 m t a b) ∧
     (∀ m : ℕ, 1 ≤ m → ∀ t a b : ℕ → ℕ, excessSum78 m a ≤ 4 →
        FormalWaveCircuitMinus78 3 m t a b →
        m = excessSum78 m a ∧ 1 ≤ m ∧ m ≤ 4 ∧ ∀ j < m, a j = 2 ∧ b j = 1 ∧ t j = 1) ∧
     (∀ m : ℕ, 1 ≤ m → ∀ x a b : ℕ → ℕ, (∀ j < m, 1 ≤ b j) → excessSum78 m a ≤ 4 →
        HetWaveCircuitMinus78 3 1 m x a (fun j => b j + 1) →
        m = excessSum78 m a ∧ 1 ≤ m ∧ m ≤ 4 ∧ ∀ j < m, a j = 2 ∧ b j = 1 ∧ x j = 5) ∧
     -- Unique PRIMITIVE `3x - 1` cycle with `A_ex ≤ 4`: `{5, 7}`!
     (∀ m : ℕ, 1 ≤ m → ∀ x a b : ℕ → ℕ, (∀ j < m, 1 ≤ b j) → excessSum78 m a ≤ 4 →
        IsPrimitive78 m a b → HetWaveCircuitMinus78 3 1 m x a (fun j => b j + 1) →
        m = 1 ∧ a 0 = 2 ∧ b 0 = 1 ∧ x 0 = 5)) ∧
    -- Part 3: Sharp dual symmetry breaking (`3x + 1` `E = 0` ∀ `m ≥ 1` & primitive rational ∀ `m ≥ 2`;
    -- `5x - 1` `A_ex = 0` ∀ `m ≥ 1` & `q ≥ 5` MINUS `D > 0` ∀ `m ≥ 1`)
    ((∀ m : ℕ, 1 ≤ m →
        HetWaveCircuitPlus78 3 1 m (fun _ => 1) (fun _ => 1) (fun _ => 2) ∧
        excessSum78 m (fun _ => 1) = 0) ∧
     (∀ m : ℕ, 2 ≤ m →
        let a := fun j => if j % m = 0 then 2 else 1
        let b := fun _ => 1
        excessSum78 m b = 0 ∧ IsPrimitive78 m a b ∧
        3 ^ sumNat78 m a < 2 ^ (sumNat78 m b + sumNat78 m a)) ∧
     (∀ m : ℕ, 1 ≤ m →
        HetWaveCircuitMinus78 5 1 m (fun _ => 1) (fun _ => 1) (fun _ => 2) ∧
        excessSum78 m (fun _ => 1) = 0) ∧
     (∀ q m : ℕ, 5 ≤ q → 1 ≤ m → 4 ^ m < q ^ m)) ∧
    -- Part 4: All `6` concrete real/formal sharpness witnesses across `E = 1, 2` and `A_ex = 1, 5`
    (HetWaveCircuitPlus78 7 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 3) ∧
     (FormalWaveCircuitPlus78 5 3 (tripleFn78 49 31 39) (fun _ => 1) (tripleFn78 2 1 1) ∧
       excessSum78 3 (tripleFn78 2 1 1) = 1 ∧
       IsPrimitive78 3 (fun _ => 1) (tripleFn78 2 1 1) ∧
       ¬ ((5 - 2) ∣ (2 ^ 1 * 49 - 1))) ∧
     (HetWaveCircuitPlus78 5 1 1 (fun _ => 1) (fun _ => 2) (fun _ => 4) ∧
       excessSum78 1 (fun _ => 3) = 2) ∧
     (HetWaveCircuitPlus78 5 1 2 (pairFn78 17 27) (pairFn78 2 1) (fun _ => 3) ∧
       excessSum78 2 (fun _ => 2) = 2 ∧
       IsPrimitive78 2 (pairFn78 2 1) (fun _ => 2)) ∧
     (HetWaveCircuitMinus78 3 1 1 (fun _ => 5) (fun _ => 2) (fun _ => 2) ∧
       excessSum78 1 (fun _ => 2) = 1) ∧
     (HetWaveCircuitMinus78 3 1 2 (pairFn78 17 41) (pairFn78 4 3) (pairFn78 2 4) ∧
       excessSum78 2 (pairFn78 4 3) = 5 ∧
       IsPrimitive78 2 (pairFn78 4 3) (pairFn78 1 3))) := by
  have hgen3m : ∀ m : ℕ, 1 ≤ m → ∀ x a b : ℕ → ℕ, (∀ j < m, 1 ≤ b j) → excessSum78 m a ≤ 4 →
      HetWaveCircuitMinus78 3 1 m x a (fun j => b j + 1) →
      m = excessSum78 m a ∧ 1 ≤ m ∧ m ≤ 4 ∧ ∀ j < m, a j = 2 ∧ b j = 1 ∧ x j = 5 := by
    intro m hm x a b hb hA hH
    have hF := genuine_minus_to_formal_78 (by omega) hm hb hH
    have hcl := minus_q3_Aex_le4_classify_78 hm hA hF.1
    refine ⟨hcl.1, hcl.2.1, hcl.2.2.1, fun j hj => ?_⟩
    have hjc := hcl.2.2.2 j hj
    have hmj := hF.2 j hj
    rw [hjc.2.2, hjc.1] at hmj
    exact ⟨hjc.1, hjc.2.1, by omega⟩
  refine ⟨fun q m hm t a b hF => minus_joint_excess_envelope_78 hm hF,
          ⟨fun m hm t a b hA => minus_q3_Aex0_empty_78 hm hA,
           fun m hm t a b hA hF => minus_q3_Aex_le4_classify_78 hm hA hF,
           hgen3m, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ⟨?_, by decide, ?_, by decide⟩, ⟨?_, by decide⟩,
           ⟨?_, by decide, ?_⟩, ⟨?_, by decide⟩, ⟨?_, by decide, ?_⟩⟩⟩
  · -- Primitive `3x - 1` with `A_ex ≤ 4` is uniquely `{5, 7}`
    intro m hm x a b hb hA hprim hH
    have hcl := hgen3m m hm x a b hb hA hH
    have hm1 : m = 1 := by
      by_contra hne
      have h1lt : 1 < m := by omega
      have hper1 : IsCyclicPeriod78 m a b 1 := by
        intro j hj
        have hlt1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        exact ⟨by rw [(hcl.2.2.2 _ hlt1).1, (hcl.2.2.2 j hj).1],
               by rw [(hcl.2.2.2 _ hlt1).2.1, (hcl.2.2.2 j hj).2.1]⟩
      exact hprim.2 1 (le_refl 1) h1lt hper1
    subst hm1
    have h0 := hcl.2.2.2 0 (by omega)
    exact ⟨rfl, h0.1, h0.2.1, h0.2.2⟩
  · -- `3x + 1 {1}` `m`-fold periodic lift (`E = 0` ∀ `m ≥ 1`)
    intro m hm
    refine ⟨?_, ?_⟩
    · have h1 : FormalWaveCircuitPlus78 3 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
        ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide⟩
      have hgen1 : HetWaveCircuitPlus78 3 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 2) := by
        simpa using formal_plus_dvd_to_genuine_78 (by omega) (by decide) (le_refl 1) h1
          (fun _ _ => ⟨1, by decide⟩)
      have hper : IsCyclicPeriod78 (m * 1) (fun _ => 1) (fun _ => 1) 1 := fun _ _ => ⟨rfl, rfl⟩
      simpa [mul_one] using genuine_plus_periodic_lift_78 hm (le_refl 1) hper hgen1
    · exact (excessSum78_eq_zero_iff (fun _ _ => le_refl 1)).mpr (fun _ _ => rfl)
  · -- Primitive rational `3x + 1` `E = 0` signature ∀ `m ≥ 2`
    intro m hm2
    set a := fun j => if j % m = 0 then 2 else 1
    have hE0 : excessSum78 m (fun _ => 1) = 0 :=
      (excessSum78_eq_zero_iff (fun _ _ => le_refl 1)).mpr (fun _ _ => rfl)
    have hprim : IsPrimitive78 m a (fun _ => 1) := by
      refine ⟨by omega, fun p hp1 hplt hper => ?_⟩
      have h0 := (hper 0 (by omega)).1
      have ha0 : a 0 = 2 := by dsimp only [a]; simp
      have hne : p ≠ 0 := by omega
      have hap : a ((0 + p) % m) = 1 := by
        dsimp only [a]
        rw [zero_add, Nat.mod_eq_of_lt hplt, Nat.mod_eq_of_lt hplt]
        simp only [hne, ↓reduceIte]
      omega
    have hsumB : sumNat78 m (fun _ => 1) = m := by rw [sumNat78_const, mul_one]
    have hsumA : sumNat78 m a = m + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
      rw [← sumNat78_shift]
      have ha0 : a 0 = 2 := by dsimp only [a]; simp
      have hrest : sumNat78 r (fun j => a (j + 1)) = r := by
        calc sumNat78 r (fun j => a (j + 1)) = sumNat78 r (fun _ => 1) :=
              sumNat78_congr (fun j hj => by
                dsimp only [a]
                have hne : j + 1 ≠ 0 := by omega
                rw [Nat.mod_eq_of_lt (by omega : j + 1 < r + 1)]
                simp only [hne, ↓reduceIte])
          _ = r := by rw [sumNat78_const, mul_one]
      omega
    have hlt : 3 ^ (m + 1) < 2 ^ (m + (m + 1)) := by
      have hstrict : 3 * 3 ^ m < 2 * 4 ^ m := by
        have hbase : 3 * 3 ^ 2 < 2 * 4 ^ 2 := by norm_num
        have hs : m = 2 + (m - 2) := by omega
        have hpow_pos : 0 < 3 ^ (m - 2) := Nat.pow_pos (by omega)
        have hle : 3 ^ (m - 2) ≤ 4 ^ (m - 2) := Nat.pow_le_pow_left (by omega) _
        calc 3 * 3 ^ m = (3 * 3 ^ 2) * 3 ^ (m - 2) := by (conv_lhs => rw [hs, pow_add]); ring
          _ < (2 * 4 ^ 2) * 3 ^ (m - 2) := Nat.mul_lt_mul_of_pos_right hbase hpow_pos
          _ ≤ (2 * 4 ^ 2) * 4 ^ (m - 2) := Nat.mul_le_mul_left _ hle
          _ = 2 * 4 ^ m := by (conv_rhs => rw [hs, pow_add]); ring
      have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      have h2 : 2 ^ (m + (m + 1)) = 2 * 4 ^ m := by
        rw [show m + (m + 1) = 1 + 2 * m by omega, pow_add, pow_one,
            show 4 = 2 ^ 2 by norm_num, ← pow_mul]
      omega
    dsimp only
    rw [hsumA, hsumB]
    exact ⟨hE0, hprim, hlt⟩
  · -- `5x - 1 {1}` `m`-fold periodic lift (`A_ex = 0` ∀ `m ≥ 1`)
    intro m hm
    refine ⟨?_, ?_⟩
    · have h1 : FormalWaveCircuitMinus78 5 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
        ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide⟩
      have hgen1 : HetWaveCircuitMinus78 5 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 2) := by
        simpa using formal_minus_dvd_to_genuine_78 (by omega) (by decide) (le_refl 1) h1
          (fun _ _ => ⟨1, by decide⟩)
      have hper : IsCyclicPeriod78 (m * 1) (fun _ => 1) (fun _ => 1) 1 := fun _ _ => ⟨rfl, rfl⟩
      simpa [mul_one] using genuine_minus_periodic_lift_78 hm (le_refl 1) hper hgen1
    · exact (excessSum78_eq_zero_iff (fun _ _ => le_refl 1)).mpr (fun _ _ => rfl)
  · -- `4 ^ m < q ^ m` ∀ `q ≥ 5, m ≥ 1`
    intro q m hq hm
    exact Nat.pow_lt_pow_left (by omega : 4 < q) (by omega : m ≠ 0)
  · -- Witness 1: `7x + 1 {1}` (`E = 1`)
    have h1 : FormalWaveCircuitPlus78 7 1 (fun _ => 3) (fun _ => 1) (fun _ => 2) :=
      ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide⟩
    simpa using formal_plus_dvd_to_genuine_78 (by omega) (by decide) (le_refl 1) h1
      (fun _ _ => ⟨1, by decide⟩)
  · -- Witness 2a: Formal `5X + 3 {97, 61, 77}` (`m = 3, E = 1`)
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl <;> decide
    · have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl <;> decide
  · -- Witness 2b: Primitivity of `(a = 1, b = (2, 1, 1))`
    refine ⟨by omega, fun p hp1 hplt hper => ?_⟩
    have h0 := (hper 0 (by omega)).2
    have hpc : p = 1 ∨ p = 2 := by omega
    rcases hpc with rfl | rfl <;> simp [tripleFn78] at h0
  · -- Witness 3: `5x + 1 {1, 3}` (`m = 1, E = 2`)
    have h1 : FormalWaveCircuitPlus78 5 1 (fun _ => 1) (fun _ => 2) (fun _ => 3) :=
      ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide⟩
    simpa using formal_plus_dvd_to_genuine_78 (by omega) (by decide) (le_refl 1) h1
      (fun _ _ => ⟨1, by decide⟩)
  · -- Witness 4a: `5x + 1 {17, 43, 27}` (`m = 2, E = 2`)
    have hF : FormalWaveCircuitPlus78 5 2 (pairFn78 13 41) (pairFn78 2 1) (fun _ => 2) := by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> decide
      · have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> decide
    have hgen := formal_plus_dvd_to_genuine_78 (by omega) (by decide) (by omega) hF (fun j hj => by
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · exact ⟨17, by decide⟩
      · exact ⟨27, by decide⟩)
    have hx : (fun j => (2 ^ pairFn78 2 1 j * pairFn78 13 41 j - 1) / (5 - 2)) = pairFn78 17 27 := by
      funext j
      unfold pairFn78
      by_cases h0 : j % 2 == 0 <;> simp [h0]
    rwa [hx] at hgen
  · -- Witness 4b: Primitivity of `5x + 1 {17, 43, 27}`
    refine ⟨by omega, fun p hp1 hplt hper => ?_⟩
    have hp_eq : p = 1 := by omega
    subst hp_eq
    have h0 := (hper 0 (by omega)).1
    simp [pairFn78] at h0
  · -- Witness 5: `3x - 1 {5, 7}` (`m = 1, A_ex = 1`)
    have h1 : FormalWaveCircuitMinus78 3 1 (fun _ => 1) (fun _ => 2) (fun _ => 1) :=
      ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide⟩
    simpa using formal_minus_dvd_to_genuine_78 (by omega) (by decide) (le_refl 1) h1
      (fun _ _ => ⟨5, by decide⟩)
  · -- Witness 6a: `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`m = 2, A_ex = 5`)
    have hF : FormalWaveCircuitMinus78 3 2 (pairFn78 1 5) (pairFn78 4 3) (pairFn78 1 3) := by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> decide
      · have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl <;> decide
    have hgen := formal_minus_dvd_to_genuine_78 (by omega) (by decide) (by omega) hF (fun j hj => by
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with rfl | rfl
      · exact ⟨17, by decide⟩
      · exact ⟨41, by decide⟩)
    have hx : (fun j => (2 ^ pairFn78 4 3 j * pairFn78 1 5 j + 1) / (3 - 2)) = pairFn78 17 41 := by
      funext j
      unfold pairFn78
      by_cases h0 : j % 2 == 0 <;> simp [h0]
    have hd : (fun j => pairFn78 1 3 j + 1) = pairFn78 2 4 := by
      funext j
      unfold pairFn78
      by_cases h0 : j % 2 == 0 <;> simp [h0]
    rwa [hx, hd] at hgen
  · -- Witness 6b: Primitivity of `3x - 1 {17, 25, 37, 55, 41, 61, 91}`
    refine ⟨by omega, fun p hp1 hplt hper => ?_⟩
    have hp_eq : p = 1 := by omega
    subst hp_eq
    have h0 := (hper 0 (by omega)).1
    simp [pairFn78] at h0

/-! ## §6. Mandatory 4-Way Sharp Falsification (`decide`, `0` Axioms) -/

/-- **Flagship Theorem 4 (`decide`, `0` Axioms)**: Mandatory 4-way sharp falsification verifying:
1. `minPeriod78`, exact `geomSum78` periodic factorization across multiple `(q, r, k)`, and broken-periodicity falsification;
2. Excess-descent `E ≤ 2` cutoffs (`q = 5` `m = 3 vs 4` at `E = 1`, `m = 6 vs 7` at `E = 2`), formal-vs-integer split
   (`5X + 3 {97, 61, 77}` vs `5x + 1 {1, 3}` & `{17, 43, 27}`), and `3x + 1` `E = 0` rational contrast (`D = 5, N_0 = 7, N_1 = 17`);
3. Dual excess-ascent `A_ex ≤ 4` cutoffs (`3x - 1` `m = 1 vs 2` at `A_ex = 1`, `m = 5 vs 6` at `A_ex = 4`),
   `{17, 25, 37, 55, 41, 61, 91}` at `A_ex = 5` (`D = 139, N_0 = 139, N_1 = 695`), and `5x - 1` `A_ex = 0` contrast;
4. Both exhaustive kernel checkers (`checkFiveE2GenuineAll78 = true` over `63` tuples AND
   `checkThreeMinusAexLe4All78 = true` over `223` tuples). -/
theorem wave78_mandatory_four_way_sharp_falsification :
    -- 1. Minimal period & periodic `geomSum78` factorization vs broken-periodicity falsification
    (minPeriod78 6 (fun _ => 1) (tripleFn78 2 1 1) = 3 ∧
     minPeriod78 4 (fun _ => 2) (fun _ => 1) = 1 ∧
     minPeriod78 2 (pairFn78 2 1) (fun _ => 2) = 2 ∧
     waveNum78 5 6 (fun _ => 1) (tripleFn78 2 1 1) =
       geomSum78 (5 ^ 3) (2 ^ 7) 2 * waveNum78 5 3 (fun _ => 1) (tripleFn78 2 1 1) ∧
     waveNum78 3 4 (fun _ => 2) (fun _ => 1) =
       geomSum78 (3 ^ 2) (2 ^ 3) 4 * waveNum78 3 1 (fun _ => 2) (fun _ => 1) ∧
     -- Sharp falsification: breaking periodicity at coordinate `5` destroys `r = 3` period & factorization
     minPeriod78 6 (fun _ => 1) (fun j => if j == 5 then 2 else tripleFn78 2 1 1 j) = 6 ∧
     waveNum78 5 6 (fun _ => 1) (fun j => if j == 5 then 2 else tripleFn78 2 1 1 j) ≠
       geomSum78 (5 ^ 3) (2 ^ 7) 2 * waveNum78 5 3 (fun _ => 1) (tripleFn78 2 1 1)) ∧
    -- 2. Excess-descent `E ≤ 2` boundaries, formal-vs-integer split, & `3x + 1` `E = 0` rational contrast
    (5 ^ 3 < 2 ^ (1 + 2 * 3) ∧ 2 ^ (1 + 2 * 4) < 5 ^ 4 ∧
     5 ^ 6 < 2 ^ (2 + 2 * 6) ∧ 2 ^ (2 + 2 * 7) < 5 ^ 7 ∧
     waveNum78 5 3 (fun _ => 1) (tripleFn78 2 1 1) = 147 ∧
     147 / (2 ^ 7 - 5 ^ 3) = 49 ∧ (2 * 49 - 1) % 3 = 1 ∧
     waveNum78 5 1 (fun _ => 2) (fun _ => 3) = 7 ∧
     waveNum78 5 2 (pairFn78 2 1) (fun _ => 2) = 39 ∧
     -- `3x + 1` `E = 0` primitive rational contrast (`m = 2, a = (2, 1), b = (1, 1)`)
     2 ^ 5 - 3 ^ 3 = 5 ∧
     waveNum78 3 2 (pairFn78 2 1) (fun _ => 1) = 7 ∧
     waveNum78 3 2 (pairFn78 1 2) (fun _ => 1) = 17 ∧
     7 % 5 ≠ 0) ∧
    -- 3. Dual `3x - 1` `A_ex ≤ 4` boundaries, `A_ex = 5` `{17, 25, 37, 55, 41, 61, 91}` witness, & `5x - 1` `A_ex = 0` contrast
    (4 ^ 1 * 2 ^ 1 < 3 ^ 2 ∧ 3 ^ 3 < 4 ^ 2 * 2 ^ 1 ∧
     4 ^ 5 * 2 ^ 4 < 3 ^ 9 ∧ 3 ^ 10 < 4 ^ 6 * 2 ^ 4 ∧
     3 ^ 7 - 2 ^ 11 = 139 ∧
     waveNum78 3 2 (pairFn78 4 3) (pairFn78 1 3) = 139 ∧
     waveNum78 3 2 (pairFn78 3 4) (pairFn78 3 1) = 695 ∧
     695 / 139 = 5 ∧
     5 ^ 1 - 2 ^ 2 = 1 ∧ waveNum78 5 1 (fun _ => 1) (fun _ => 1) = 1) ∧
    -- 4. Exhaustive pure-kernel checks (`63` `q = 5, E = 2` tuples & `223` `3x - 1, A_ex ≤ 4` tuples)
    (checkFiveE2GenuineAll78 = true ∧ checkThreeMinusAexLe4All78 = true) := by
  decide

end Collatz.UniversalPeriodicCircuitFactorizationExcessDescentAndDualExcessAscentClassification

end
