module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m` All-Odd-`q ≥ 3` Dual-Sign Equal-Chain Congruence Theorem, Structured `2`- & `3`-Circuit Algebraic Reductions, & Complete Dual-Sign `q x - 1` `2`-Circuit Classification for `b_0 + b_1 ≤ 4` (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes Reports `NY` (`[NY2]`) and `NZ` (`[NZ2]`) in
**100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports** (`Linarith` + `Ring`),
**ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**, **ZERO Baker/Rhin/PNT**,
and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_all_m_all_odd_q_dual_sign_shared_wave_numerator_and_equal_chain_congruence`)**:
   - **Shared Dual-Sign `m`-Circuit Numerators (`∀ q ≥ 3, m ≥ 1, a, b`, BOTH signs `+` and `-`)**:
     Every `FormalWaveCircuitPlus76 q m t a b` and every `FormalWaveCircuitMinus76 q m t a b` obeys the
     IDENTICAL numerator equation **`t_j * |2 ^ (B + K) - q ^ K| = waveNum76 q m (rot_j a) (rot_j b)`**
     (only `D = |2 ^ (B + K) - q ^ K|` flips sign!), plus the exact zero-subtraction cyclic shift identity
     `2 ^ (b 0 + a (1 % m)) * N_1 + (2 ^ b 0 - 1) * q ^ K = q ^ (a 0) * N_0 + (2 ^ b 0 - 1) * 2 ^ (B + K)`.
   - **Universal ALL-`m`, ALL-Odd-`q ≥ 3`, Dual-Sign Equal-Chain Congruence Theorem (`[NZ2(iii)]`)**:
     Whenever `a j = A` (`∀ j < m`, `A ≥ 1`) with `P := q ^ A - 2 ^ A` and `B := ∑_{j < m} b j`:
     - `∃ W, waveNum76 q m (fun _ => A) b = 2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W`;
     - `∃ U, q ^ (m * A) = 2 ^ (m * A) + P * U` (giving `D ≡ ± 2 ^ (m * A) * (2 ^ B - 1) (mod P)` for BOTH signs!);
     - **Universal Wave-Start Divisibility & Lower Bound (`∀ j < m`, BOTH signs)**:
       **`P ∣ (2 ^ B - 1) * X_j`**, **`(P / Nat.gcd P (2 ^ B - 1)) ∣ X_j`**, and **`P / Nat.gcd P (2 ^ B - 1) ≤ X_j`**
       for EVERY wave start `X_j = 2 ^ A * t_j ∓ 1` (and for genuine integer `q x ± 1` cycles, `P ∣ (2 ^ B - 1) * (q - 2) * x_j`)!
     - Constructive sharpness witnesses: `3x - 1 {5, 7}` (`P = 5 = X`), `5x + 1 {1, 3}` (`7 · 3 = 21 = P`),
       `5x + 1 {13, 33, 83}` (`15 · 39 = 5 P`), and ALL-`b ≥ 1` Mersenne (`+`) & Fermat-twin (`-`) families (`P = q - 2 = X`)!

2. **Flagship Theorem 2 (`universal_all_odd_q_dual_sign_structured_two_circuit_reductions_and_three_circuit_equal_descent`)**:
   - **Symmetric `2`-Circuit Reduction (`∀ q odd ≥ 3, A, b ≥ 1`, BOTH signs)**:
     Every symmetric `2`-circuit (`a_0 = a_1 = A, b_0 = b_1 = b`) satisfies **`t_0 = t_1 ∧ t_0 * |2 ^ (b + A) - q ^ A| = 2 ^ b - 1`**
     (exact algebraic reduction to a doubled `1`-circuit / Steiner equation)!
   - **Equal-Descent `2`-Circuit Divisibility (`∀ q odd ≥ 3, b ≥ 1, A_0 < A_1`, BOTH signs)**:
     Setting `d := A_1 - A_0`, **`D ∣ (2 ^ b - 1) * (q ^ d - 2 ^ d)`** and `D ≤ (2 ^ b - 1) * (q ^ d - 2 ^ d)`!
   - **Equal-Ascent `2`-Circuit Divisibility (`∀ q odd ≥ 3, A ≥ 1, b_1 < b_0`, BOTH signs)**:
     Setting `Δb := b_0 - b_1`, **`D ∣ (2 ^ Δb - 1) * (q ^ A - 2 ^ A)`** and `D ≤ (2 ^ Δb - 1) * (q ^ A - 2 ^ A)`!
   - **Universal `m = 3` Equal-Descent Exact Divisibility (`∀ q odd ≥ 3, b ≥ 1, a_0, a_1, a_2 ≥ 1`, BOTH signs, `[NZ2(iv)]`)**:
     **`D ∣ (2 ^ b - 1) * Nat.gcd M_0 (Nat.gcd M_1 M_2)`** (explicitly noting that no closed-form `m = 2`-style bound is known for `m = 3`, with constructive `gcd = 1` vs `gcd > 1` witnesses!).

3. **Flagship Theorem 3 (`universal_complete_negative_two_circuit_classification_b_sum_le_four_all_odd_q`)**:
   - **Pure-`ℕ` Unconditional Envelope Cutoffs (`∀ q odd ≥ 3, b_0 + b_1 ≤ 4`, ZERO cap on `a_0, a_1, t_0, t_1`!)**:
     Every `FormalWaveCircuitMinus76 q 2 t a b` with `b 0 + b 1 ≤ 4` satisfies **`q ≤ 17`**, **`min (a 0) (a 1) ≤ 3`**,
     and **`max (a 0) (a 1) ≤ (if q = 3 then 17 else 7)`**!
   - **Complete Formal Negative `2`-Circuit Classification (`6` Exact Ordered Solutions, ALL `6` Constructively Realized!)**:
     Doubled `3x - 1 {5, 7}`, `5x - 1 {1}`, `9x - 1 {1}`, rational doubled `11x - 1 {1/3}` (`9 ∤ 3`),
     plus both rotations of **`3x - 1 {17, 25, 37, 55, 41, 61, 91}`** (`(A, b) = (4, 1), (3, 3)`)!
   - **Complete Genuine Integer `q x - 1` `2`-Circuit Classification (`5` Exact Ordered Solutions)**:
     `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (both rotations constructively witnessed as `HetWaveCircuitMinus76`!) is the
     **UNIQUE** genuine non-doubled integer `q x - 1` `2`-circuit across ALL odd `q ≥ 3` with `b_0 + b_1 ≤ 4`!

4. **Flagship Theorem 4 (`wave76_mandatory_four_way_sharp_falsification`, `decide`, `0` Axioms)**:
   - Pure-kernel `decide` (`0` axioms) verification of Equal-Chain Congruence sharpness, `2`-circuit & `3`-circuit
     divisibility sharpness (`3x-1 {17..91}` `N = D = 139`, `5x+1 {17,43,27}` `D = 3 ∣ 9`), all 6 pure-`ℕ` negative
     `2`-circuit envelope cutoffs, and the sharp formal-vs-integer split at `q = 11` (`9 ∤ 3`)!
-/

@[expose] public section

namespace Collatz.UniversalEqualChainCongruenceDualSignStructuredTwoCircuitReductionsAndNegativeTwoCircuitClassification

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus76 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Heterogeneous `m`-wave `q x - c` circuit (`x_j` odd, `c < (q - 2) * x_j`, `a_j ≥ 1`, `d_j ≥ 1`, exact `a_j`). -/
def HetWaveCircuitMinus76 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Formal positive `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} = q ^ a_j * t_j + (2 ^ b_j - 1)`). -/
def FormalWaveCircuitPlus76 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ b j - 1))

/-- Formal negative `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} + (2 ^ b_j - 1) = q ^ a_j * t_j`). -/
def FormalWaveCircuitMinus76 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ b j - 1) = q ^ a j * t j)

/-- Sum of `f j` over `0 ≤ j < n`. -/
def sumNat76 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumNat76 n f + f n

/-- Single cyclic left rotation modulo `m`. -/
def rotM76 (m : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f ((j + 1) % m)

/-- `r`-fold cyclic left rotation modulo `m`. -/
def rotMN76 (m r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f ((j + r) % m)

/-- Horner accumulator for the universal `m`-circuit wave numerator `N_0(q, m, a, b)`. -/
def waveNumAux76 (q m : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      q ^ a k * waveNumAux76 q m a b k +
      (2 ^ b k - 1) * 2 ^ sumNat76 k (fun i => b i + a ((i + 1) % m))

/-- Universal dual-sign `m`-circuit numerator `N_0(q, m, a, b)`. -/
def waveNum76 (q m : ℕ) (a b : ℕ → ℕ) : ℕ :=
  waveNumAux76 q m a b m

/-- `m = 3` equal-descent cofactor `M_0(q, b, a_0, a_1, a_2)`. -/
def equalDescentM3_76 (q b _a0 a1 a2 : ℕ) : ℕ :=
  q ^ (a1 + a2) + q ^ a2 * 2 ^ (b + a1) + 2 ^ (2 * b + a1 + a2)

/-- Canonical `2`-element periodic function `j ↦ if j % 2 = 0 then v0 else v1`. -/
def pairFn76 (v0 v1 : ℕ) (j : ℕ) : ℕ :=
  if j % 2 == 0 then v0 else v1

/-- Bounded universal range check `∀ i < len, p (lo + i) = true`. -/
def allRange76 (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p (lo + n) && allRange76 lo n p

private theorem allRange76_sound (lo : ℕ) :
    ∀ len (p : ℕ → Bool), allRange76 lo len p = true →
      ∀ x, lo ≤ x → x < lo + len → p x = true := by
  intro len
  induction len with
  | zero => intro _ _ x hlo hhi; omega
  | succ n ih =>
    intro p hall x hlo hhi
    simp only [allRange76, Bool.and_eq_true] at hall
    by_cases hx : x = lo + n
    · rw [hx]; exact hall.1
    · exact ih p hall.2 x hlo (by omega)

private theorem sumNat76_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    sumNat76 n f = sumNat76 n g := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [sumNat76]
    rw [ih (fun j hj => h j (by omega)), h r (by omega)]

private theorem sumNat76_add (n : ℕ) (f g : ℕ → ℕ) :
    sumNat76 n (fun j => f j + g j) = sumNat76 n f + sumNat76 n g := by
  induction n with
  | zero => rfl
  | succ r ih => simp only [sumNat76, ih]; ring

private theorem sumNat76_const (n c : ℕ) :
    sumNat76 n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat76]
  | succ r ih => simp only [sumNat76, ih]; ring

private theorem sumNat76_shift (n : ℕ) (v : ℕ → ℕ) :
    v 0 + sumNat76 n (fun j => v (j + 1)) = sumNat76 (n + 1) v := by
  induction n with
  | zero => simp only [sumNat76]; omega
  | succ r ih =>
    change v 0 + (sumNat76 r (fun j => v (j + 1)) + v (r + 1)) = sumNat76 (r + 1) v + v (r + 1)
    omega

private theorem sumNat76_rotM {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat76 m (rotM76 m f) = sumNat76 m f := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  simp only [sumNat76]
  have hhead : sumNat76 r (rotM76 (r + 1) f) = sumNat76 r (fun j => f (j + 1)) :=
    sumNat76_congr (fun j hj => by unfold rotM76; rw [Nat.mod_eq_of_lt (by omega)])
  have hlast : rotM76 (r + 1) f r = f 0 := by unfold rotM76; simp
  rw [hhead, hlast, add_comm, sumNat76_shift]
  rfl

private theorem sumNat76_rotMN {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (f : ℕ → ℕ) :
    sumNat76 m (rotMN76 m r f) = sumNat76 m f := by
  induction r with
  | zero => exact sumNat76_congr (fun j hj => by unfold rotMN76; rw [add_zero, Nat.mod_eq_of_lt hj])
  | succ k ih =>
    have hstep : rotMN76 m (k + 1) f = rotM76 m (rotMN76 m k f) := by
      funext j
      unfold rotMN76 rotM76
      dsimp only
      have hmod : ((j + 1) % m + k) % m = (j + (k + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + k = j + (k + 1) by omega]
      rw [hmod]
    rw [hstep, sumNat76_rotM hm, ih]

private theorem sumNat76_c_eq_b_add_a {m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℕ) :
    sumNat76 m (fun i => b i + a ((i + 1) % m)) = sumNat76 m b + sumNat76 m a := by
  rw [sumNat76_add]
  have : sumNat76 m (fun i => a ((i + 1) % m)) = sumNat76 m a := sumNat76_rotM hm a
  rw [this]

private theorem pow_odd_76 {q : ℕ} (hqo : q % 2 = 1) : ∀ n, q ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hqo]

private theorem two_pow_even_76 {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  omega

private theorem odd_dvd_two_pow_eq_one_76 :
    ∀ n d, d % 2 = 1 → d ∣ 2 ^ n → d = 1 := by
  intro n
  induction n with
  | zero =>
    intro d _ hd
    rcases hd with ⟨k, hk⟩
    rw [pow_zero] at hk
    have : d ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · have : d * 1 ≤ d * k := Nat.mul_le_mul_left d hkpos; omega
    omega
  | succ r ih =>
    intro d hdo hd
    rcases hd with ⟨k, hk⟩
    rw [pow_succ] at hk
    have hk_ev : k % 2 = 0 := by
      by_contra hne
      have hk1 : k % 2 = 1 := by omega
      have hprod_odd : (d * k) % 2 = 1 := by rw [Nat.mul_mod, hdo, hk1]
      omega
    have hk2 : k = 2 * (k / 2) := by omega
    apply ih d hdo
    refine ⟨k / 2, ?_⟩
    have : 2 * (d * (k / 2)) = 2 * 2 ^ r := by
      calc 2 * (d * (k / 2)) = d * (2 * (k / 2)) := by ring
        _ = d * k := by rw [← hk2]
        _ = 2 ^ r * 2 := hk.symm
        _ = 2 * 2 ^ r := by ring
    omega

private theorem dvd_of_odd_dvd_two_pow_mul_76 :
    ∀ n d x, d % 2 = 1 → d ∣ 2 ^ n * x → d ∣ x := by
  intro n
  induction n with
  | zero => intro d x _ hd; simpa only [pow_zero, one_mul] using hd
  | succ r ih =>
    intro d x hdo hd
    rcases hd with ⟨k, hk⟩
    rw [pow_succ] at hk
    have hk_ev : k % 2 = 0 := by
      by_contra hne
      have hk1 : k % 2 = 1 := by omega
      have hprod_odd : (d * k) % 2 = 1 := by rw [Nat.mul_mod, hdo, hk1]
      have hl_ev : (2 ^ r * 2 * x) % 2 = 0 := by
        have : 2 ^ r * 2 * x = 2 * (2 ^ r * x) := by ring
        omega
      omega
    have hk2 : k = 2 * (k / 2) := by omega
    apply ih d x hdo
    refine ⟨k / 2, ?_⟩
    have : 2 * (d * (k / 2)) = 2 * (2 ^ r * x) := by
      calc 2 * (d * (k / 2)) = d * (2 * (k / 2)) := by ring
        _ = d * k := by rw [← hk2]
        _ = 2 ^ r * 2 * x := hk.symm
        _ = 2 * (2 ^ r * x) := by ring
    omega

private theorem sub_dvd_pow_sub_pow_76 {u v : ℕ} (huv : v ≤ u) :
    ∀ n, (u - v) ∣ (u ^ n - v ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hle : v ^ k ≤ u ^ k := Nat.pow_le_pow_left huv k
    have hle1 : v ^ (k + 1) ≤ u ^ (k + 1) := Nat.pow_le_pow_left huv (k + 1)
    refine ⟨u * w + v ^ k, ?_⟩
    have h1 : (u - v) * (u * w + v ^ k) = u * ((u - v) * w) + (u - v) * v ^ k := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib]
    have h2 : (u - v) * v ^ k + v * v ^ k = u * v ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel huv]
    have h3 : u ^ (k + 1) = u * u ^ k := by rw [pow_succ]; ring
    have h4 : v ^ (k + 1) = v * v ^ k := by rw [pow_succ]; ring
    have h5 : u * v ^ k ≤ u * u ^ k := Nat.mul_le_mul_left u hle
    omega

private theorem abs_diff_pow_coprime_76 {q K S : ℕ} (hqo : q % 2 = 1) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    let D := if q ^ K < 2 ^ S then 2 ^ S - q ^ K else q ^ K - 2 ^ S
    1 ≤ D ∧ D % 2 = 1 ∧ Nat.gcd q D = 1 := by
  intro D
  have hqK_odd : q ^ K % 2 = 1 := pow_odd_76 hqo K
  have h2S_ev : 2 ^ S % 2 = 0 := two_pow_even_76 hS
  have hD_odd : D % 2 = 1 := by dsimp only [D]; split_ifs <;> omega
  have hD_pos : 1 ≤ D := by omega
  have hgq : Nat.gcd q D = 1 := by
    set d := Nat.gcd q D
    have hdq : d ∣ q := Nat.gcd_dvd_left q D
    have hdD : d ∣ D := Nat.gcd_dvd_right q D
    have hd_odd : d % 2 = 1 := by
      rcases hdq with ⟨w, hw⟩
      by_contra hne
      have hde : d % 2 = 0 := by omega
      have : (d * w) % 2 = 0 := by rw [Nat.mul_mod, hde]; simp
      omega
    have hdqK : d ∣ q ^ K := by
      have hqk : q ^ K = q * q ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hqk]; exact dvd_mul_of_dvd_left hdq _
    have hd2S : d ∣ 2 ^ S := by
      dsimp only [D] at hdD
      split_ifs at hdD with hlt
      · have hsum : q ^ K + (2 ^ S - q ^ K) = 2 ^ S := by omega
        rw [← hsum]; exact Nat.dvd_add hdqK hdD
      · have hsum : 2 ^ S + (q ^ K - 2 ^ S) = q ^ K := by omega
        rw [← hsum] at hdqK
        exact (Nat.dvd_add_left hdD).mp hdqK
    exact odd_dvd_two_pow_eq_one_76 S d hd_odd hd2S
  exact ⟨hD_pos, hD_odd, hgq⟩

private theorem dvd_div_gcd_of_dvd_mul_76 {P M X : ℕ} (hP : 0 < P) (hdvd : P ∣ M * X) :
    (P / Nat.gcd P M) ∣ X := by
  set g := Nat.gcd P M
  have hgP : g ∣ P := Nat.gcd_dvd_left P M
  have hgM : g ∣ M := Nat.gcd_dvd_right P M
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hgP; rcases hgP with ⟨k, hk⟩; omega)
  have hPg : g * (P / g) = P := Nat.mul_div_cancel' hgP
  have hMg : g * (M / g) = M := Nat.mul_div_cancel' hgM
  have hcop : Nat.Coprime (P / g) (M / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  rcases hdvd with ⟨k, hk⟩
  have hdiv : (P / g) ∣ (M / g) * X := ⟨k, by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * ((M / g) * X) = (g * (M / g)) * X := by ring
      _ = M * X := by rw [hMg]
      _ = P * k := hk
      _ = g * ((P / g) * k) := by rw [← mul_assoc, hPg]⟩
  exact hcop.dvd_of_dvd_mul_left hdiv

private theorem formal_plus_rotMN_76 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus76 q m t a b) (r : ℕ) :
    FormalWaveCircuitPlus76 q m (rotMN76 m r t) (rotMN76 m r a) (rotMN76 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN76
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem formal_minus_rotMN_76 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus76 q m t a b) (r : ℕ) :
    FormalWaveCircuitMinus76 q m (rotMN76 m r t) (rotMN76 m r a) (rotMN76 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN76
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

/-! ## §1. Flagship Public Theorem 1: Shared Dual-Sign `m`-Circuit Numerators & Universal Equal-Chain Congruence Theorem (`[NZ2]`) -/

private theorem waveNumAux76_congr_c (q m : ℕ) (a b a' b' : ℕ → ℕ) :
    ∀ k, (∀ i < k, a i = a' i ∧ b i = b' i) →
      (∀ i < k, b i + a ((i + 1) % m) = b' i + a' ((i + 1) % m)) →
      waveNumAux76 q m a b k = waveNumAux76 q m a' b' k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hab hc
    simp only [waveNumAux76]
    have hr := hab r (by omega)
    rw [hr.1, hr.2, ih (fun i hi => hab i (by omega)) (fun i hi => hc i (by omega)),
        sumNat76_congr (fun i hi => hc i (by omega))]

private theorem waveNumAux76_shift_aux (q m : ℕ) (_hm : 1 ≤ m) (a b : ℕ → ℕ) :
    ∀ k, k < m →
      2 ^ (b 0 + a (1 % m)) * waveNumAux76 q m (rotM76 m a) (rotM76 m b) k +
        (2 ^ b 0 - 1) * q ^ sumNat76 k (fun i => a (i + 1)) =
      waveNumAux76 q m a b (k + 1) := by
  intro k hk
  induction k with
  | zero =>
    simp only [waveNumAux76, sumNat76, pow_zero, mul_zero, zero_add, mul_one]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih hr
    have hrot_a : rotM76 m a r = a (r + 1) := by unfold rotM76; rw [Nat.mod_eq_of_lt hk]
    have hrot_b : rotM76 m b r = b (r + 1) := by unfold rotM76; rw [Nat.mod_eq_of_lt hk]
    have hsum_c : (b 0 + a (1 % m)) + sumNat76 r (fun i => rotM76 m b i + rotM76 m a ((i + 1) % m)) =
        sumNat76 (r + 1) (fun i => b i + a ((i + 1) % m)) := by
      have hcongr : sumNat76 r (fun i => rotM76 m b i + rotM76 m a ((i + 1) % m)) =
          sumNat76 r (fun i => b (i + 1) + a ((i + 1 + 1) % m)) :=
        sumNat76_congr (fun i hi => by
          unfold rotM76
          have hm1 : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1])
      rw [hcongr]
      exact sumNat76_shift r (fun i => b i + a ((i + 1) % m))
    simp only [waveNumAux76, sumNat76]
    rw [hrot_a, hrot_b]
    calc 2 ^ (b 0 + a (1 % m)) *
            (q ^ a (r + 1) * waveNumAux76 q m (rotM76 m a) (rotM76 m b) r +
             (2 ^ b (r + 1) - 1) * 2 ^ sumNat76 r (fun i => rotM76 m b i + rotM76 m a ((i + 1) % m))) +
          (2 ^ b 0 - 1) * q ^ (sumNat76 r (fun i => a (i + 1)) + a (r + 1))
        = q ^ a (r + 1) *
            (2 ^ (b 0 + a (1 % m)) * waveNumAux76 q m (rotM76 m a) (rotM76 m b) r +
             (2 ^ b 0 - 1) * q ^ sumNat76 r (fun i => a (i + 1))) +
          (2 ^ b (r + 1) - 1) *
            2 ^ ((b 0 + a (1 % m)) + sumNat76 r (fun i => rotM76 m b i + rotM76 m a ((i + 1) % m))) := by
            rw [pow_add, pow_add]; ring
      _ = q ^ a (r + 1) * waveNumAux76 q m a b (r + 1) +
          (2 ^ b (r + 1) - 1) * 2 ^ sumNat76 (r + 1) (fun i => b i + a ((i + 1) % m)) := by
            rw [hih, hsum_c]

private theorem waveNum76_rotM_identity {q m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℕ) :
    2 ^ (b 0 + a (1 % m)) * waveNum76 q m (rotM76 m a) (rotM76 m b) +
      (2 ^ b 0 - 1) * q ^ sumNat76 m a =
    q ^ a 0 * waveNum76 q m a b +
      (2 ^ b 0 - 1) * 2 ^ (sumNat76 m b + sumNat76 m a) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  unfold waveNum76
  simp only [waveNumAux76]
  have hrot_a : rotM76 (r + 1) a r = a 0 := by unfold rotM76; simp
  have hrot_b : rotM76 (r + 1) b r = b 0 := by unfold rotM76; simp
  have hsum_a : a 0 + sumNat76 r (fun i => a (i + 1)) = sumNat76 (r + 1) a := sumNat76_shift r a
  have hsum_c : (b 0 + a (1 % (r + 1))) +
      sumNat76 r (fun i => rotM76 (r + 1) b i + rotM76 (r + 1) a ((i + 1) % (r + 1))) =
      sumNat76 (r + 1) b + sumNat76 (r + 1) a := by
    have hcongr : sumNat76 r (fun i => rotM76 (r + 1) b i + rotM76 (r + 1) a ((i + 1) % (r + 1))) =
        sumNat76 r (fun i => b (i + 1) + a ((i + 1 + 1) % (r + 1))) :=
      sumNat76_congr (fun i hi => by
        unfold rotM76
        have hm1 : (i + 1) % (r + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1])
    rw [hcongr, sumNat76_shift r (fun i => b i + a ((i + 1) % (r + 1))),
        sumNat76_c_eq_b_add_a (by omega)]
  have hshift := waveNumAux76_shift_aux q (r + 1) (by omega) a b r (by omega)
  rw [hrot_a, hrot_b]
  calc 2 ^ (b 0 + a (1 % (r + 1))) *
          (q ^ a 0 * waveNumAux76 q (r + 1) (rotM76 (r + 1) a) (rotM76 (r + 1) b) r +
           (2 ^ b 0 - 1) * 2 ^ sumNat76 r (fun i => rotM76 (r + 1) b i + rotM76 (r + 1) a ((i + 1) % (r + 1)))) +
        (2 ^ b 0 - 1) * q ^ sumNat76 (r + 1) a
      = q ^ a 0 *
          (2 ^ (b 0 + a (1 % (r + 1))) * waveNumAux76 q (r + 1) (rotM76 (r + 1) a) (rotM76 (r + 1) b) r +
           (2 ^ b 0 - 1) * q ^ sumNat76 r (fun i => a (i + 1))) +
        (2 ^ b 0 - 1) *
          2 ^ ((b 0 + a (1 % (r + 1))) +
               sumNat76 r (fun i => rotM76 (r + 1) b i + rotM76 (r + 1) a ((i + 1) % (r + 1)))) := by
          rw [← hsum_a, pow_add, pow_add]; ring
    _ = q ^ a 0 * waveNumAux76 q (r + 1) a b (r + 1) +
        (2 ^ b 0 - 1) * 2 ^ (sumNat76 (r + 1) b + sumNat76 (r + 1) a) := by
          rw [hshift, hsum_c]

private theorem formal_plus_loop_eq_76 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus76 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat76 k (fun i => b i + a ((i + 1) % m)) * t (k % m) =
        q ^ sumNat76 k a * t 0 + waveNumAux76 q m a b k := by
  intro k hk
  induction k with
  | zero => simp [sumNat76, waveNumAux76, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat76, waveNumAux76]
    calc 2 ^ (sumNat76 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m)
        = 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m)) := by rw [pow_add]; ring
      _ = 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r + (2 ^ b r - 1)) := by
            rw [hstep]
      _ = q ^ a r * (2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) * t r) +
            (2 ^ b r - 1) * 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) := by ring
      _ = q ^ a r * (q ^ sumNat76 r a * t 0 + waveNumAux76 q m a b r) +
            (2 ^ b r - 1) * 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) := by rw [hih]
      _ = q ^ (sumNat76 r a + a r) * t 0 +
            (q ^ a r * waveNumAux76 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m))) := by
            rw [pow_add]; ring

private theorem formal_minus_loop_eq_76 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus76 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat76 k (fun i => b i + a ((i + 1) % m)) * t (k % m) + waveNumAux76 q m a b k =
        q ^ sumNat76 k a * t 0 := by
  intro k hk
  induction k with
  | zero => simp [sumNat76, waveNumAux76, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat76, waveNumAux76]
    calc 2 ^ (sumNat76 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m) +
            (q ^ a r * waveNumAux76 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)))
        = 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m) + (2 ^ b r - 1)) +
          q ^ a r * waveNumAux76 q m a b r := by rw [pow_add]; ring
      _ = 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r) +
          q ^ a r * waveNumAux76 q m a b r := by rw [hstep]
      _ = q ^ a r * (2 ^ sumNat76 r (fun i => b i + a ((i + 1) % m)) * t r + waveNumAux76 q m a b r) := by ring
      _ = q ^ a r * (q ^ sumNat76 r a * t 0) := by rw [hih]
      _ = q ^ (sumNat76 r a + a r) * t 0 := by rw [pow_add]; ring

private theorem waveNum76_pos {q m : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hb : ∀ j < m, 1 ≤ b j) : 1 ≤ waveNum76 q m a b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  unfold waveNum76
  simp only [waveNumAux76]
  have h2br : 2 ≤ 2 ^ b r := by
    have : 2 ^ 1 ≤ 2 ^ b r := Nat.pow_le_pow_right (by omega) (hb r (by omega)); omega
  have hterm : 1 ≤ (2 ^ b r - 1) * 2 ^ sumNat76 r (fun i => b i + a ((i + 1) % r.succ)) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  omega

private theorem formal_plus_global_eq_76 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus76 q m t a b) :
    let B := sumNat76 m b
    let K := sumNat76 m a
    q ^ K < 2 ^ (B + K) ∧ t 0 * (2 ^ (B + K) - q ^ K) = waveNum76 q m a b := by
  intro B K
  have hloop := formal_plus_loop_eq_76 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat76_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum76 q m a b := waveNum76_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have hlt : q ^ K < 2 ^ (B + K) := by
    by_contra hge
    have : 2 ^ (B + K) * t 0 ≤ q ^ K * t 0 := Nat.mul_le_mul_right _ (by omega)
    dsimp only [B, K] at this
    change 2 ^ (sumNat76 m b + sumNat76 m a) * t 0 = q ^ sumNat76 m a * t 0 + waveNum76 q m a b at hloop
    omega
  have hprod : t 0 * (2 ^ (B + K) - q ^ K) = waveNum76 q m a b := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : t 0 * 2 ^ (B + K) = 2 ^ (B + K) * t 0 := by ring
    have h2 : t 0 * q ^ K = q ^ K * t 0 := by ring
    dsimp only [B, K] at h1 h2 ⊢
    change 2 ^ (sumNat76 m b + sumNat76 m a) * t 0 = q ^ sumNat76 m a * t 0 + waveNum76 q m a b at hloop
    omega
  exact ⟨hlt, hprod⟩

private theorem formal_minus_global_eq_76 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus76 q m t a b) :
    let B := sumNat76 m b
    let K := sumNat76 m a
    2 ^ (B + K) < q ^ K ∧ t 0 * (q ^ K - 2 ^ (B + K)) = waveNum76 q m a b := by
  intro B K
  have hloop := formal_minus_loop_eq_76 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat76_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum76 q m a b := waveNum76_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have hlt : 2 ^ (B + K) < q ^ K := by
    by_contra hge
    have : q ^ K * t 0 ≤ 2 ^ (B + K) * t 0 := Nat.mul_le_mul_right _ (by omega)
    dsimp only [B, K] at this
    change 2 ^ (sumNat76 m b + sumNat76 m a) * t 0 + waveNum76 q m a b = q ^ sumNat76 m a * t 0 at hloop
    omega
  have hprod : t 0 * (q ^ K - 2 ^ (B + K)) = waveNum76 q m a b := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : t 0 * q ^ K = q ^ K * t 0 := by ring
    have h2 : t 0 * 2 ^ (B + K) = 2 ^ (B + K) * t 0 := by ring
    dsimp only [B, K] at h1 h2 ⊢
    change 2 ^ (sumNat76 m b + sumNat76 m a) * t 0 + waveNum76 q m a b = q ^ sumNat76 m a * t 0 at hloop
    omega
  exact ⟨hlt, hprod⟩

private theorem equal_chain_waveNum_congruence_76 {q m A : ℕ} (hq : 3 ≤ q) (b : ℕ → ℕ) :
    ∀ k, 1 ≤ k →
      ∃ W, waveNumAux76 q m (fun _ => A) b k =
        2 ^ ((k - 1) * A) * (2 ^ sumNat76 k b - 1) + (q ^ A - 2 ^ A) * W := by
  intro k hk
  have h2le : 2 ^ A ≤ q ^ A := Nat.pow_le_pow_left (by omega) A
  have hqsplit : q ^ A = 2 ^ A + (q ^ A - 2 ^ A) := by omega
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, ?_⟩
      simp [waveNumAux76, sumNat76]
    · rcases ih (by omega) with ⟨W, hW⟩
      have hsumc : sumNat76 r (fun i => b i + A) = sumNat76 r b + r * A := by
        rw [sumNat76_add, sumNat76_const]
      have h1le_2b : 1 ≤ 2 ^ sumNat76 r b := Nat.one_le_pow _ _ (by omega)
      have h1le_2br : 1 ≤ 2 ^ b r := Nat.one_le_pow _ _ (by omega)
      have htelescope : (2 ^ sumNat76 r b - 1) + (2 ^ b r - 1) * 2 ^ sumNat76 r b =
          2 ^ (sumNat76 r b + b r) - 1 := by
        rw [Nat.mul_sub_right_distrib, one_mul, pow_add]
        have hcomm : 2 ^ b r * 2 ^ sumNat76 r b = 2 ^ sumNat76 r b * 2 ^ b r := by ring
        have hle_prod : 2 ^ sumNat76 r b ≤ 2 ^ sumNat76 r b * 2 ^ b r := by
          have := Nat.mul_le_mul_left (2 ^ sumNat76 r b) h1le_2br; omega
        omega
      refine ⟨waveNumAux76 q m (fun _ => A) b r + 2 ^ A * W, ?_⟩
      simp only [waveNumAux76, sumNat76, hsumc]
      have hrexp : (r - 1) * A + A = r * A := by
        calc (r - 1) * A + A = (r - 1) * A + 1 * A := by ring
          _ = (r - 1 + 1) * A := by rw [← Nat.add_mul]
          _ = r * A := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      calc q ^ A * waveNumAux76 q m (fun _ => A) b r + (2 ^ b r - 1) * 2 ^ (sumNat76 r b + r * A)
          = (2 ^ A + (q ^ A - 2 ^ A)) * waveNumAux76 q m (fun _ => A) b r +
              (2 ^ b r - 1) * 2 ^ (sumNat76 r b + r * A) := by rw [← hqsplit]
        _ = 2 ^ A * waveNumAux76 q m (fun _ => A) b r +
              (2 ^ b r - 1) * 2 ^ (sumNat76 r b + r * A) +
              (q ^ A - 2 ^ A) * waveNumAux76 q m (fun _ => A) b r := by ring
        _ = 2 ^ A * (2 ^ ((r - 1) * A) * (2 ^ sumNat76 r b - 1) + (q ^ A - 2 ^ A) * W) +
              (2 ^ b r - 1) * (2 ^ sumNat76 r b * 2 ^ (r * A)) +
              (q ^ A - 2 ^ A) * waveNumAux76 q m (fun _ => A) b r := by rw [hW, pow_add]
        _ = 2 ^ ((r - 1) * A + A) * ((2 ^ sumNat76 r b - 1) + (2 ^ b r - 1) * 2 ^ sumNat76 r b) +
              (q ^ A - 2 ^ A) * (waveNumAux76 q m (fun _ => A) b r + 2 ^ A * W) := by
              rw [← hrexp, pow_add]; ring
        _ = 2 ^ (r * A) * (2 ^ (sumNat76 r b + b r) - 1) +
              (q ^ A - 2 ^ A) * (waveNumAux76 q m (fun _ => A) b r + 2 ^ A * W) := by
              rw [hrexp, htelescope]
        _ = 2 ^ ((r + 1 - 1) * A) * (2 ^ (sumNat76 r b + b r) - 1) +
              (q ^ A - 2 ^ A) * (waveNumAux76 q m (fun _ => A) b r + 2 ^ A * W) := by
              rw [show r + 1 - 1 = r by omega]

private theorem equal_chain_denom_congruence_76 {q m A : ℕ} (hq : 3 ≤ q) :
    ∃ U, q ^ (m * A) = 2 ^ (m * A) + (q ^ A - 2 ^ A) * U := by
  have h2le : 2 ^ A ≤ q ^ A := Nat.pow_le_pow_left (by omega) A
  have hdiv : (q ^ A - 2 ^ A) ∣ ((q ^ A) ^ m - (2 ^ A) ^ m) := sub_dvd_pow_sub_pow_76 h2le m
  rcases hdiv with ⟨U, hU⟩
  refine ⟨U, ?_⟩
  have hqm : (q ^ A) ^ m = q ^ (m * A) := by rw [← pow_mul, mul_comm]
  have h2m : (2 ^ A) ^ m = 2 ^ (m * A) := by rw [← pow_mul, mul_comm]
  have hle : 2 ^ (m * A) ≤ q ^ (m * A) := Nat.pow_le_pow_left (by omega) (m * A)
  rw [hqm, h2m] at hU
  omega

/-- **Flagship Theorem 1 (Shared Dual-Sign `m`-Circuit Numerators & Universal ALL-`m`, ALL-Odd-`q`, Dual-Sign Equal-Chain Congruence Theorem `[NZ2]`)**:
1. **Shared Dual-Sign `m`-Circuit Numerators & Shift Identity (`∀ q ≥ 3, m ≥ 1, a, b`)**:
   - `2 ^ (b 0 + a (1 % m)) * waveNum76 q m (rot a) (rot b) + (2 ^ b 0 - 1) * q ^ K = q ^ a 0 * waveNum76 q m a b + (2 ^ b 0 - 1) * 2 ^ (B + K)`;
   - BOTH `FormalWaveCircuitPlus76` and `FormalWaveCircuitMinus76` satisfy `t_0 * |2 ^ (B + K) - q ^ K| = waveNum76 q m a b` (IDENTICAL numerator, only `D` flips sign!).
2. **Universal Equal-Chain Congruence (`∀ q odd ≥ 3, m ≥ 1, A ≥ 1, b`)**:
   With `P := q ^ A - 2 ^ A`, `B := sumNat76 m b`:
   - `∃ W, waveNum76 q m (fun _ => A) b = 2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W`;
   - `∃ U, q ^ (m * A) = 2 ^ (m * A) + P * U`.
3. **Universal Wave-Start Divisibility & Lower Bound (`∀ j < m`, BOTH Signs!)**:
   For EVERY `FormalWaveCircuitPlus76 q m t (fun _ => A) b` (`X_j := 2 ^ A * t_j - 1`) AND EVERY
   `FormalWaveCircuitMinus76 q m t (fun _ => A) b` (`X_j := 2 ^ A * t_j + 1`):
   **`P ∣ (2 ^ B - 1) * X_j`**, **`(P / Nat.gcd P (2 ^ B - 1)) ∣ X_j`**, and **`P / Nat.gcd P (2 ^ B - 1) ≤ X_j`** (`∀ j < m`)!
4. **Universal Sharpness Witnesses**: `3x - 1 {5, 7}` (`P = 5 = X`), `5x + 1 {1, 3}` (`7 · 3 = P = 21`),
   `5x + 1 {13, 33, 83}` (`15 · 39 = 5 P`), AND ALL-`b ≥ 1` Mersenne (`+`) & Fermat-twin (`-`) families (`P = q - 2 = X`)! -/
theorem universal_all_m_all_odd_q_dual_sign_shared_wave_numerator_and_equal_chain_congruence :
    -- (1) Shared Dual-Sign m-Circuit Numerators & Exact Cyclic Shift Identity
    ((∀ q m, 1 ≤ m → ∀ a b,
        2 ^ (b 0 + a (1 % m)) * waveNum76 q m (rotM76 m a) (rotM76 m b) +
          (2 ^ b 0 - 1) * q ^ sumNat76 m a =
        q ^ a 0 * waveNum76 q m a b +
          (2 ^ b 0 - 1) * 2 ^ (sumNat76 m b + sumNat76 m a)) ∧
     (∀ q m, 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus76 q m t a b →
        q ^ sumNat76 m a < 2 ^ (sumNat76 m b + sumNat76 m a) ∧
        t 0 * (2 ^ (sumNat76 m b + sumNat76 m a) - q ^ sumNat76 m a) = waveNum76 q m a b) ∧
     (∀ q m, 1 ≤ m → ∀ t a b, FormalWaveCircuitMinus76 q m t a b →
        2 ^ (sumNat76 m b + sumNat76 m a) < q ^ sumNat76 m a ∧
        t 0 * (q ^ sumNat76 m a - 2 ^ (sumNat76 m b + sumNat76 m a)) = waveNum76 q m a b)) ∧
    -- (2) Universal Equal-Chain Congruence (Mod P = q^A - 2^A, ALL m >= 1, ALL q >= 3, ALL A >= 1!)
    ((∀ q m A, 3 ≤ q → 1 ≤ m → ∀ b,
        ∃ W, waveNum76 q m (fun _ => A) b =
          2 ^ ((m - 1) * A) * (2 ^ sumNat76 m b - 1) + (q ^ A - 2 ^ A) * W) ∧
     (∀ q m A, 3 ≤ q → ∃ U, q ^ (m * A) = 2 ^ (m * A) + (q ^ A - 2 ^ A) * U)) ∧
    -- (3) Universal Wave-Start Divisibility & Lower Bound (ALL j < m, BOTH Signs!)
    ((∀ q m A, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ A → ∀ t b,
        FormalWaveCircuitPlus76 q m t (fun _ => A) b →
        let P := q ^ A - 2 ^ A; let B := sumNat76 m b
        ∀ j < m,
          let X := 2 ^ A * t j - 1
          P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X) ∧
     (∀ q m A, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ A → ∀ t b,
        FormalWaveCircuitMinus76 q m t (fun _ => A) b →
        let P := q ^ A - 2 ^ A; let B := sumNat76 m b
        ∀ j < m,
          let X := 2 ^ A * t j + 1
          P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X)) ∧
    -- (4) Universal Sharpness Witnesses (Sporadic + All-b Mersenne & Fermat-Twin Families!)
    (((3 ^ 2 - 2 ^ 2) / Nat.gcd (3 ^ 2 - 2 ^ 2) (2 ^ 1 - 1) = 5 ∧
      (5 ^ 2 - 2 ^ 2) / Nat.gcd (5 ^ 2 - 2 ^ 2) (2 ^ 3 - 1) = 3 ∧
      (5 ^ 3 - 2 ^ 3) / Nat.gcd (5 ^ 3 - 2 ^ 3) (2 ^ 4 - 1) = 39) ∧
     (∀ b, 1 ≤ b →
        let qP := 2 ^ (b + 1) - 1; let PP := qP ^ 1 - 2 ^ 1; let XP := 2 ^ 1 * (2 ^ b - 1) - 1
        let qM := 2 ^ (b + 1) + 1; let PM := qM ^ 1 - 2 ^ 1; let XM := 2 ^ 1 * (2 ^ b - 1) + 1
        XP = PP ∧ XM = PM)) := by
  refine ⟨⟨fun _ _ hm a b => waveNum76_rotM_identity hm a b,
           fun _ _ hm _ _ _ hF => formal_plus_global_eq_76 hm hF,
           fun _ _ hm _ _ _ hF => formal_minus_global_eq_76 hm hF⟩,
          ⟨fun _ _ _ hq hm b => equal_chain_waveNum_congruence_76 hq b _ hm,
           fun _ _ _ hq => equal_chain_denom_congruence_76 hq⟩,
          ⟨?_, ?_⟩,
          ⟨by decide, ?_⟩⟩
  · -- Part (3a): Positive universal equal-chain divisibility & lower bound ∀ j < m
    intro q m A hq hqo hm hA t b hF P B j hj X
    have hP_pos : 0 < P := by
      dsimp only [P]
      have hlt : 2 ^ A < q ^ A := by
        have h1 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        have h2 : 3 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq A
        omega
      omega
    have hP_odd : P % 2 = 1 := by
      dsimp only [P]
      have h1 := pow_odd_76 hqo A
      have h2 := two_pow_even_76 hA
      have hle : 2 ^ A ≤ q ^ A := Nat.pow_le_pow_left (by omega) A
      omega
    have hrot := formal_plus_rotMN_76 hm hF j
    have hconst : rotMN76 m j (fun _ => A) = fun _ => A := rfl
    rw [hconst] at hrot
    have hglob := formal_plus_global_eq_76 hm hrot
    dsimp only at hglob
    rw [sumNat76_const, sumNat76_rotMN hm] at hglob
    have htj : rotMN76 m j t 0 = t j := by unfold rotMN76; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    rcases equal_chain_waveNum_congruence_76 (m := m) (A := A) hq (rotMN76 m j b) m hm with ⟨W, hW⟩
    rw [sumNat76_rotMN hm] at hW
    rcases equal_chain_denom_congruence_76 (q := q) (m := m) (A := A) hq with ⟨U, hU⟩
    have hN_eq : waveNum76 q m (fun _ => A) (rotMN76 m j b) =
        2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W := hW
    have hD_rel : (2 ^ (B + m * A) - q ^ (m * A)) + P * U = 2 ^ (m * A) * (2 ^ B - 1) := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (B + m * A) = 2 ^ (m * A) * 2 ^ B := by rw [pow_add]; ring
      have h3 : 2 ^ (m * A) * (2 ^ B - 1) = 2 ^ (B + m * A) - 2 ^ (m * A) := by
        rw [Nat.mul_sub_left_distrib, mul_one, h2]
      have h4 : 2 ^ (m * A) ≤ q ^ (m * A) := Nat.pow_le_pow_left (by omega) (m * A)
      have hlt : q ^ (m * A) < 2 ^ (B + m * A) := hglob.1
      dsimp only [P] at hU ⊢
      omega
    have hmA_eq : (m - 1) * A + A = m * A := by
      calc (m - 1) * A + A = (m - 1) * A + 1 * A := by ring
        _ = (m - 1 + 1) * A := by rw [← Nat.add_mul]
        _ = m * A := by rw [Nat.sub_add_cancel hm]
    have h2A_ge2 : 2 ≤ 2 ^ A := by
      have : 2 ^ 1 ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA; omega
    have ht_ge1 : 1 ≤ t j := (hF.1 j hj).1
    have hX_pos : 1 ≤ X := by
      dsimp only [X]
      have : 2 * 1 ≤ 2 ^ A * t j := Nat.mul_le_mul h2A_ge2 ht_ge1
      omega
    have hmain : 2 ^ (m * A) * ((2 ^ B - 1) * X) = P * (2 ^ A * t j * U + 2 ^ A * W) := by
      have hstep1 : 2 ^ A * (t j * (2 ^ (B + m * A) - q ^ (m * A))) =
          2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W) := by rw [hglob.2, hN_eq]
      have hstep2 : 2 ^ A * (t j * ((2 ^ (B + m * A) - q ^ (m * A)) + P * U)) =
          2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by rw [hD_rel]
      have hX_sub : 2 ^ (m * A) * ((2 ^ B - 1) * X) + 2 ^ (m * A) * (2 ^ B - 1) =
          2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by
        dsimp only [X]
        have hX1 : X + 1 = 2 ^ A * t j := by dsimp only [X]; omega
        calc 2 ^ (m * A) * ((2 ^ B - 1) * (2 ^ A * t j - 1)) + 2 ^ (m * A) * (2 ^ B - 1)
            = 2 ^ (m * A) * (2 ^ B - 1) * ((2 ^ A * t j - 1) + 1) := by ring
          _ = 2 ^ (m * A) * (2 ^ B - 1) * (2 ^ A * t j) := by rw [hX1]
          _ = 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by ring
      have h2exp : 2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1)) = 2 ^ (m * A) * (2 ^ B - 1) := by
        calc 2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1))
            = 2 ^ ((m - 1) * A + A) * (2 ^ B - 1) := by rw [pow_add]; ring
          _ = 2 ^ (m * A) * (2 ^ B - 1) := by rw [hmA_eq]
      have hl1 : 2 ^ A * (t j * ((2 ^ (B + m * A) - q ^ (m * A)) + P * U)) =
          2 ^ A * (t j * (2 ^ (B + m * A) - q ^ (m * A))) + P * (2 ^ A * t j * U) := by ring
      have hr1 : 2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W) =
          2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * W) := by
        rw [Nat.mul_add, h2exp]; ring
      have hcomb : 2 ^ (m * A) * ((2 ^ B - 1) * X) + 2 ^ (m * A) * (2 ^ B - 1) =
          2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * t j * U + 2 ^ A * W) := by
        calc 2 ^ (m * A) * ((2 ^ B - 1) * X) + 2 ^ (m * A) * (2 ^ B - 1)
            = 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := hX_sub
          _ = 2 ^ A * (t j * (2 ^ (B + m * A) - q ^ (m * A))) + P * (2 ^ A * t j * U) := by
                rw [← hstep2, hl1]
          _ = (2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * W)) + P * (2 ^ A * t j * U) := by
                rw [hstep1, hr1]
          _ = 2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * t j * U + 2 ^ A * W) := by ring
      omega
    have hP_dvd : P ∣ (2 ^ B - 1) * X :=
      dvd_of_odd_dvd_two_pow_mul_76 (m * A) P ((2 ^ B - 1) * X) hP_odd ⟨2 ^ A * t j * U + 2 ^ A * W, hmain⟩
    have hquot_dvd : (P / Nat.gcd P (2 ^ B - 1)) ∣ X := dvd_div_gcd_of_dvd_mul_76 hP_pos hP_dvd
    exact ⟨hP_dvd, hquot_dvd, Nat.le_of_dvd hX_pos hquot_dvd⟩
  · -- Part (3b): Negative universal equal-chain divisibility & lower bound ∀ j < m
    intro q m A hq hqo hm hA t b hF P B j hj X
    have hP_pos : 0 < P := by
      dsimp only [P]
      have hlt : 2 ^ A < q ^ A := by
        have h1 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        have h2 : 3 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq A
        omega
      omega
    have hP_odd : P % 2 = 1 := by
      dsimp only [P]
      have h1 := pow_odd_76 hqo A
      have h2 := two_pow_even_76 hA
      have hle : 2 ^ A ≤ q ^ A := Nat.pow_le_pow_left (by omega) A
      omega
    have hrot := formal_minus_rotMN_76 hm hF j
    have hconst : rotMN76 m j (fun _ => A) = fun _ => A := rfl
    rw [hconst] at hrot
    have hglob := formal_minus_global_eq_76 hm hrot
    dsimp only at hglob
    rw [sumNat76_const, sumNat76_rotMN hm] at hglob
    have htj : rotMN76 m j t 0 = t j := by unfold rotMN76; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    rcases equal_chain_waveNum_congruence_76 (m := m) (A := A) hq (rotMN76 m j b) m hm with ⟨W, hW⟩
    rw [sumNat76_rotMN hm] at hW
    rcases equal_chain_denom_congruence_76 (q := q) (m := m) (A := A) hq with ⟨U, hU⟩
    have hN_eq : waveNum76 q m (fun _ => A) (rotMN76 m j b) =
        2 ^ ((m - 1) * A) * (2 ^ B - 1) + P * W := hW
    have hD_rel : P * U = (q ^ (m * A) - 2 ^ (B + m * A)) + 2 ^ (m * A) * (2 ^ B - 1) := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (B + m * A) = 2 ^ (m * A) * 2 ^ B := by rw [pow_add]; ring
      have h3 : 2 ^ (m * A) * (2 ^ B - 1) = 2 ^ (B + m * A) - 2 ^ (m * A) := by
        rw [Nat.mul_sub_left_distrib, mul_one, h2]
      have h4 : 2 ^ (m * A) ≤ 2 ^ (B + m * A) := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : 2 ^ (B + m * A) < q ^ (m * A) := hglob.1
      dsimp only [P] at hU ⊢
      omega
    have hmA_eq : (m - 1) * A + A = m * A := by
      calc (m - 1) * A + A = (m - 1) * A + 1 * A := by ring
        _ = (m - 1 + 1) * A := by rw [← Nat.add_mul]
        _ = m * A := by rw [Nat.sub_add_cancel hm]
    have hX_pos : 1 ≤ X := by dsimp only [X]; omega
    have h2exp : 2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1)) = 2 ^ (m * A) * (2 ^ B - 1) := by
      calc 2 ^ A * (2 ^ ((m - 1) * A) * (2 ^ B - 1))
          = 2 ^ ((m - 1) * A + A) * (2 ^ B - 1) := by rw [pow_add]; ring
        _ = 2 ^ (m * A) * (2 ^ B - 1) := by rw [hmA_eq]
    have hstep1 : 2 ^ A * (t j * (q ^ (m * A) - 2 ^ (B + m * A))) =
        2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * W) := by
      rw [hglob.2, hN_eq, Nat.mul_add, h2exp]; ring
    have hstep2 : P * (2 ^ A * t j * U) =
        2 ^ A * (t j * (q ^ (m * A) - 2 ^ (B + m * A))) + 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by
      calc P * (2 ^ A * t j * U) = 2 ^ A * (t j * (P * U)) := by ring
        _ = 2 ^ A * (t j * ((q ^ (m * A) - 2 ^ (B + m * A)) + 2 ^ (m * A) * (2 ^ B - 1))) := by rw [hD_rel]
        _ = 2 ^ A * (t j * (q ^ (m * A) - 2 ^ (B + m * A))) + 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by ring
    have hsum_eq : 2 ^ (m * A) * ((2 ^ B - 1) * X) + P * (2 ^ A * W) = P * (2 ^ A * t j * U) := by
      dsimp only [X]
      calc 2 ^ (m * A) * ((2 ^ B - 1) * (2 ^ A * t j + 1)) + P * (2 ^ A * W)
          = (2 ^ (m * A) * (2 ^ B - 1) + P * (2 ^ A * W)) + 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by ring
        _ = 2 ^ A * (t j * (q ^ (m * A) - 2 ^ (B + m * A))) + 2 ^ A * (t j * (2 ^ (m * A) * (2 ^ B - 1))) := by
              rw [← hstep1]
        _ = P * (2 ^ A * t j * U) := hstep2.symm
    have hP_dvd_mul : P ∣ 2 ^ (m * A) * ((2 ^ B - 1) * X) := by
      have h1 : P ∣ P * (2 ^ A * t j * U) := dvd_mul_right _ _
      have h2 : P ∣ P * (2 ^ A * W) := dvd_mul_right _ _
      rw [← hsum_eq] at h1
      exact (Nat.dvd_add_left h2).mp h1
    have hP_dvd : P ∣ (2 ^ B - 1) * X :=
      dvd_of_odd_dvd_two_pow_mul_76 (m * A) P ((2 ^ B - 1) * X) hP_odd hP_dvd_mul
    have hquot_dvd : (P / Nat.gcd P (2 ^ B - 1)) ∣ X := dvd_div_gcd_of_dvd_mul_76 hP_pos hP_dvd
    exact ⟨hP_dvd, hquot_dvd, Nat.le_of_dvd hX_pos hquot_dvd⟩
  · -- Part (4b): Universal ALL-b >= 1 Mersenne & Fermat-twin sharpness (X = P)
    intro b hb qP PP XP qM PM XM
    have h2b1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
    dsimp only [qP, PP, XP, qM, PM, XM]
    simp only [pow_one]
    omega

/-! ## §2. Flagship Public Theorem 2: Universal Dual-Sign Structured `2`- & `3`-Circuit Algebraic Reductions (`[NY2c + NZ2(ii), (iv)]`) -/

private theorem waveNum76_two_eq (q : ℕ) (a b : ℕ → ℕ) :
    waveNum76 q 2 a b = q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) := by
  unfold waveNum76
  simp only [waveNumAux76, sumNat76, pow_zero, mul_zero, zero_add, mul_one,
             show (0 + 1) % 2 = 1 by decide]
  ring

private theorem waveNum76_three_eq_equal_descent (q b : ℕ) (a : ℕ → ℕ) :
    waveNum76 q 3 a (fun _ => b) = (2 ^ b - 1) * equalDescentM3_76 q b (a 0) (a 1) (a 2) := by
  unfold waveNum76 equalDescentM3_76
  simp only [waveNumAux76, sumNat76, pow_zero, mul_zero, zero_add, mul_one,
             show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide]
  have h1 : q ^ a 2 * q ^ a 1 = q ^ (a 1 + a 2) := by rw [pow_add]; ring
  have h2 : 2 ^ ((b + a 1) + (b + a 2)) = 2 ^ (2 * b + a 1 + a 2) := by
    rw [show (b + a 1) + (b + a 2) = 2 * b + a 1 + a 2 by omega]
  rw [h2]
  calc q ^ a 2 * (q ^ a 1 * (2 ^ b - 1) + (2 ^ b - 1) * 2 ^ (b + a 1)) +
          (2 ^ b - 1) * 2 ^ (2 * b + a 1 + a 2)
      = (2 ^ b - 1) * (q ^ a 2 * q ^ a 1 + q ^ a 2 * 2 ^ (b + a 1) + 2 ^ (2 * b + a 1 + a 2)) := by ring
    _ = (2 ^ b - 1) * (q ^ (a 1 + a 2) + q ^ a 2 * 2 ^ (b + a 1) + 2 ^ (2 * b + a 1 + a 2)) := by rw [h1]

/-- **Flagship Theorem 2 (Universal All-Odd-`q ≥ 3` Dual-Sign Structured `2`-Circuit & `3`-Circuit Algebraic Reductions `[NY2c + NZ2(ii), (iv)]`)**:
1. **Universal Symmetric `2`-Circuit Reduction (`∀ q odd ≥ 3, A, b ≥ 1`, BOTH signs)**:
   Every symmetric `2`-circuit (`a_0 = a_1 = A, b_0 = b_1 = b`) reduces IDENTICALLY to a doubled `1`-circuit:
   `t 0 = t 1 ∧ t 0 * |2 ^ (b + A) - q ^ A| = 2 ^ b - 1`!
2. **Universal Equal-Descent `2`-Circuit Divisibility (`∀ q odd ≥ 3, b ≥ 1, A_0 < A_1`, BOTH signs)**:
   Setting `d := A_1 - A_0` and `D := |2 ^ (2 * b + A_0 + A_1) - q ^ (A_0 + A_1)|`:
   **`D ∣ (2 ^ b - 1) * (q ^ d - 2 ^ d)`** and `D ≤ (2 ^ b - 1) * (q ^ d - 2 ^ d)`!
3. **Universal Equal-Ascent `2`-Circuit Divisibility (`∀ q odd ≥ 3, A ≥ 1, b_1 < b_0`, BOTH signs)**:
   Setting `Δb := b_0 - b_1` and `D := |2 ^ (b_0 + b_1 + 2 * A) - q ^ (2 * A)|`:
   **`D ∣ (2 ^ Δb - 1) * (q ^ A - 2 ^ A)`** and `D ≤ (2 ^ Δb - 1) * (q ^ A - 2 ^ A)`!
4. **Universal `m = 3` Equal-Descent Exact Divisibility (`∀ q odd ≥ 3, b ≥ 1, a_0, a_1, a_2 ≥ 1`, BOTH signs, `[NZ2(iv)]`)**:
   Setting `M_0 := equalDescentM3_76 q b (a 0) (a 1) (a 2)` and its cyclic shifts `M_1, M_2`:
   **`D ∣ (2 ^ b - 1) * Nat.gcd M_0 (Nat.gcd M_1 M_2)`**! (Explicitly noting no closed-form `m = 3` bound is known.) -/
theorem universal_all_odd_q_dual_sign_structured_two_circuit_reductions_and_three_circuit_equal_descent :
    -- (1) Universal Symmetric 2-Circuit Reduction to Doubled 1-Circuit (BOTH Signs!)
    ((∀ q, 3 ≤ q → ∀ t a b, FormalWaveCircuitPlus76 q 2 t a b → a 0 = a 1 → b 0 = b 1 →
        q ^ a 0 < 2 ^ (b 0 + a 0) ∧ t 0 = t 1 ∧ t 0 * (2 ^ (b 0 + a 0) - q ^ a 0) = 2 ^ b 0 - 1) ∧
     (∀ q, 3 ≤ q → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b → a 0 = a 1 → b 0 = b 1 →
        2 ^ (b 0 + a 0) < q ^ a 0 ∧ t 0 = t 1 ∧ t 0 * (q ^ a 0 - 2 ^ (b 0 + a 0)) = 2 ^ b 0 - 1)) ∧
    -- (2) Universal Equal-Descent 2-Circuit Divisibility D | (2^b - 1)(q^d - 2^d) (BOTH Signs!)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitPlus76 q 2 t a b →
        b 0 = b 1 → a 0 < a 1 →
        let D := 2 ^ (2 * b 0 + a 0 + a 1) - q ^ (a 0 + a 1)
        D ∣ (2 ^ b 0 - 1) * (q ^ (a 1 - a 0) - 2 ^ (a 1 - a 0)) ∧
        D ≤ (2 ^ b 0 - 1) * (q ^ (a 1 - a 0) - 2 ^ (a 1 - a 0))) ∧
     (∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b →
        b 0 = b 1 → a 0 < a 1 →
        let D := q ^ (a 0 + a 1) - 2 ^ (2 * b 0 + a 0 + a 1)
        D ∣ (2 ^ b 0 - 1) * (q ^ (a 1 - a 0) - 2 ^ (a 1 - a 0)) ∧
        D ≤ (2 ^ b 0 - 1) * (q ^ (a 1 - a 0) - 2 ^ (a 1 - a 0)))) ∧
    -- (3) Universal Equal-Ascent 2-Circuit Divisibility D | (2^(b_0 - b_1) - 1)(q^A - 2^A) (BOTH Signs!)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitPlus76 q 2 t a b →
        a 0 = a 1 → b 1 < b 0 →
        let D := 2 ^ (b 0 + b 1 + 2 * a 0) - q ^ (2 * a 0)
        D ∣ (2 ^ (b 0 - b 1) - 1) * (q ^ a 0 - 2 ^ a 0) ∧
        D ≤ (2 ^ (b 0 - b 1) - 1) * (q ^ a 0 - 2 ^ a 0)) ∧
     (∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b →
        a 0 = a 1 → b 1 < b 0 →
        let D := q ^ (2 * a 0) - 2 ^ (b 0 + b 1 + 2 * a 0)
        D ∣ (2 ^ (b 0 - b 1) - 1) * (q ^ a 0 - 2 ^ a 0) ∧
        D ≤ (2 ^ (b 0 - b 1) - 1) * (q ^ a 0 - 2 ^ a 0))) ∧
    -- (4) Universal m = 3 Equal-Descent Exact Divisibility D | (2^b - 1) * gcd(M_0, gcd(M_1, M_2)) (BOTH Signs!)
    ((∀ q, 3 ≤ q → ∀ t a b, FormalWaveCircuitPlus76 q 3 t a (fun _ => b) →
        let K := a 0 + a 1 + a 2
        let D := 2 ^ (3 * b + K) - q ^ K
        D ∣ (2 ^ b - 1) * Nat.gcd (equalDescentM3_76 q b (a 0) (a 1) (a 2))
              (Nat.gcd (equalDescentM3_76 q b (a 1) (a 2) (a 0)) (equalDescentM3_76 q b (a 2) (a 0) (a 1)))) ∧
     (∀ q, 3 ≤ q → ∀ t a b, FormalWaveCircuitMinus76 q 3 t a (fun _ => b) →
        let K := a 0 + a 1 + a 2
        let D := q ^ K - 2 ^ (3 * b + K)
        D ∣ (2 ^ b - 1) * Nat.gcd (equalDescentM3_76 q b (a 0) (a 1) (a 2))
              (Nat.gcd (equalDescentM3_76 q b (a 1) (a 2) (a 0)) (equalDescentM3_76 q b (a 2) (a 0) (a 1))))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part (1a): Symmetric positive 2-circuit reduction
    intro q hq t a b hF ha hb
    have h0 := formal_plus_global_eq_76 (by omega) hF
    have h1 := formal_plus_global_eq_76 (by omega) (formal_plus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← ha, ← hb] at h0 h1
    have hlt1 : q ^ a 0 < 2 ^ (b 0 + a 0) := by
      by_contra hge
      have hsq : 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) ≤ q ^ a 0 * q ^ a 0 := Nat.mul_le_mul (by omega) (by omega)
      have hl : 2 ^ (b 0 + b 0 + (a 0 + a 0)) = 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) := by
        rw [← pow_add, show b 0 + a 0 + (b 0 + a 0) = b 0 + b 0 + (a 0 + a 0) by omega]
      have hr : q ^ (a 0 + a 0) = q ^ a 0 * q ^ a 0 := by rw [pow_add]
      omega
    have hDfac : 2 ^ (b 0 + b 0 + (a 0 + a 0)) - q ^ (a 0 + a 0) =
        (2 ^ (b 0 + a 0) - q ^ a 0) * (2 ^ (b 0 + a 0) + q ^ a 0) := by
      have hl : 2 ^ (b 0 + b 0 + (a 0 + a 0)) = 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) := by
        rw [← pow_add, show b 0 + a 0 + (b 0 + a 0) = b 0 + b 0 + (a 0 + a 0) by omega]
      have hr : q ^ (a 0 + a 0) = q ^ a 0 * q ^ a 0 := by rw [pow_add]
      rw [hl, hr, Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_add]
      have hle : q ^ a 0 * 2 ^ (b 0 + a 0) ≤ 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) :=
        Nat.mul_le_mul_right _ (by omega)
      have hcomm : 2 ^ (b 0 + a 0) * q ^ a 0 = q ^ a 0 * 2 ^ (b 0 + a 0) := by ring
      omega
    have hNfac : q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1) =
        (2 ^ b 0 - 1) * (2 ^ (b 0 + a 0) + q ^ a 0) := by ring
    have hpos : 0 < 2 ^ (b 0 + a 0) + q ^ a 0 := by have := Nat.pow_pos (a := 2) (n := b 0 + a 0) (by omega); omega
    have hDpos : 0 < 2 ^ (b 0 + b 0 + (a 0 + a 0)) - q ^ (a 0 + a 0) := by omega
    have ht_eq : t 0 = t 1 := Nat.eq_of_mul_eq_mul_right hDpos (h0.2.trans h1.2.symm)
    have hred : t 0 * (2 ^ (b 0 + a 0) - q ^ a 0) = 2 ^ b 0 - 1 := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc t 0 * (2 ^ (b 0 + a 0) - q ^ a 0) * (2 ^ (b 0 + a 0) + q ^ a 0)
          = t 0 * ((2 ^ (b 0 + a 0) - q ^ a 0) * (2 ^ (b 0 + a 0) + q ^ a 0)) := by ring
        _ = t 0 * (2 ^ (b 0 + b 0 + (a 0 + a 0)) - q ^ (a 0 + a 0)) := by rw [← hDfac]
        _ = q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1) := h0.2
        _ = (2 ^ b 0 - 1) * (2 ^ (b 0 + a 0) + q ^ a 0) := hNfac
    exact ⟨hlt1, ht_eq, hred⟩
  · -- Part (1b): Symmetric negative 2-circuit reduction
    intro q hq t a b hF ha hb
    have h0 := formal_minus_global_eq_76 (by omega) hF
    have h1 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← ha, ← hb] at h0 h1
    have hlt1 : 2 ^ (b 0 + a 0) < q ^ a 0 := by
      by_contra hge
      have hsq : q ^ a 0 * q ^ a 0 ≤ 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) := Nat.mul_le_mul (by omega) (by omega)
      have hl : 2 ^ (b 0 + b 0 + (a 0 + a 0)) = 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) := by
        rw [← pow_add, show b 0 + a 0 + (b 0 + a 0) = b 0 + b 0 + (a 0 + a 0) by omega]
      have hr : q ^ (a 0 + a 0) = q ^ a 0 * q ^ a 0 := by rw [pow_add]
      omega
    have hDfac : q ^ (a 0 + a 0) - 2 ^ (b 0 + b 0 + (a 0 + a 0)) =
        (q ^ a 0 - 2 ^ (b 0 + a 0)) * (2 ^ (b 0 + a 0) + q ^ a 0) := by
      have hl : 2 ^ (b 0 + b 0 + (a 0 + a 0)) = 2 ^ (b 0 + a 0) * 2 ^ (b 0 + a 0) := by
        rw [← pow_add, show b 0 + a 0 + (b 0 + a 0) = b 0 + b 0 + (a 0 + a 0) by omega]
      have hr : q ^ (a 0 + a 0) = q ^ a 0 * q ^ a 0 := by rw [pow_add]
      rw [hl, hr, Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_add]
      have hle : 2 ^ (b 0 + a 0) * q ^ a 0 ≤ q ^ a 0 * q ^ a 0 := Nat.mul_le_mul_right _ (by omega)
      have hcomm : q ^ a 0 * 2 ^ (b 0 + a 0) = 2 ^ (b 0 + a 0) * q ^ a 0 := by ring
      omega
    have hNfac : q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1) =
        (2 ^ b 0 - 1) * (2 ^ (b 0 + a 0) + q ^ a 0) := by ring
    have hpos : 0 < 2 ^ (b 0 + a 0) + q ^ a 0 := by have := Nat.pow_pos (a := 2) (n := b 0 + a 0) (by omega); omega
    have hDpos : 0 < q ^ (a 0 + a 0) - 2 ^ (b 0 + b 0 + (a 0 + a 0)) := by omega
    have ht_eq : t 0 = t 1 := Nat.eq_of_mul_eq_mul_right hDpos (h0.2.trans h1.2.symm)
    have hred : t 0 * (q ^ a 0 - 2 ^ (b 0 + a 0)) = 2 ^ b 0 - 1 := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc t 0 * (q ^ a 0 - 2 ^ (b 0 + a 0)) * (2 ^ (b 0 + a 0) + q ^ a 0)
          = t 0 * ((q ^ a 0 - 2 ^ (b 0 + a 0)) * (2 ^ (b 0 + a 0) + q ^ a 0)) := by ring
        _ = t 0 * (q ^ (a 0 + a 0) - 2 ^ (b 0 + b 0 + (a 0 + a 0))) := by rw [← hDfac]
        _ = q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1) := h0.2
        _ = (2 ^ b 0 - 1) * (2 ^ (b 0 + a 0) + q ^ a 0) := hNfac
    exact ⟨hlt1, ht_eq, hred⟩
  · -- Part (2a): Positive equal-descent 2-circuit divisibility D | (2^b - 1)(q^d - 2^d)
    intro q hq hqo t a b hF hb hlt D
    have h0 := formal_plus_global_eq_76 (by omega) hF
    have h1 := formal_plus_global_eq_76 (by omega) (formal_plus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← hb] at h0 h1
    have hK_eq : a 1 + a 0 = a 0 + a 1 := by omega
    have hS_eq : b 0 + b 0 + (a 0 + a 1) = 2 * b 0 + a 0 + a 1 := by omega
    have hS_eq' : b 0 + b 0 + (a 1 + a 0) = 2 * b 0 + a 0 + a 1 := by omega
    rw [hS_eq] at h0
    rw [hS_eq', hK_eq] at h1
    have hD_dvd0 : D ∣ (q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 0 - 1)) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hD_dvd1 : D ∣ (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) :=
      ⟨t 1, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    set d := a 1 - a 0
    have ha1_eq : a 1 = a 0 + d := by omega
    have hdiff : (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) * q ^ a 0 +
        2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) =
        q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 0 - 1) := by
      have h2le : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
      have hqpow : q ^ a 1 = q ^ a 0 * q ^ d := by rw [ha1_eq, pow_add]
      have h2pow : 2 ^ (b 0 + a 1) = 2 ^ (b 0 + a 0) * 2 ^ d := by
        rw [ha1_eq, show b 0 + (a 0 + d) = (b 0 + a 0) + d by omega, pow_add]
      rw [hqpow, h2pow, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
      have hle : (2 ^ b 0 - 1) * 2 ^ d * q ^ a 0 ≤ (2 ^ b 0 - 1) * q ^ d * q ^ a 0 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2le)
      have hring1 : 2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) =
          (2 ^ b 0 - 1) * 2 ^ d * q ^ a 0 + 2 ^ (b 0 + a 0) * 2 ^ d * (2 ^ b 0 - 1) := by ring
      have hring2 : (2 ^ b 0 - 1) * q ^ d * q ^ a 0 = q ^ a 0 * q ^ d * (2 ^ b 0 - 1) := by ring
      omega
    have hD_dvd_prod : D ∣ q ^ a 0 * ((2 ^ b 0 - 1) * (q ^ d - 2 ^ d)) := by
      have hmul : D ∣ 2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) :=
        dvd_mul_of_dvd_right hD_dvd1 _
      rw [← hdiff] at hD_dvd0
      have hleft := (Nat.dvd_add_left hmul).mp hD_dvd0
      rwa [mul_comm] at hleft
    have hK_pos : 1 ≤ a 0 + a 1 := by have := (hF.1 0 (by omega)).2.2.1; omega
    have hS_pos : 1 ≤ 2 * b 0 + a 0 + a 1 := by omega
    have hcop_qD : Nat.Coprime D q := by
      have hcp := (abs_diff_pow_coprime_76 (q := q) (K := a 0 + a 1) (S := 2 * b 0 + a 0 + a 1) hqo hK_pos hS_pos).2.2
      simp only [h0.1, ↓reduceIte] at hcp
      exact Nat.Coprime.symm hcp
    have hD_dvd : D ∣ (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) :=
      (Nat.Coprime.pow_right (a 0) hcop_qD).dvd_of_dvd_mul_left hD_dvd_prod
    have hpos_rhs : 0 < (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) := by
      have h1 : 2 ≤ 2 ^ b 0 := by
        have : 2 ^ 1 ≤ 2 ^ b 0 := Nat.pow_le_pow_right (by omega) (hF.1 0 (by omega)).2.2.2; omega
      have h2 : 2 ^ d < q ^ d := by
        have : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
        have : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d; omega
      exact Nat.mul_pos (by omega) (by omega)
    exact ⟨hD_dvd, Nat.le_of_dvd hpos_rhs hD_dvd⟩
  · -- Part (2b): Negative equal-descent 2-circuit divisibility D | (2^b - 1)(q^d - 2^d)
    intro q hq hqo t a b hF hb hlt D
    have h0 := formal_minus_global_eq_76 (by omega) hF
    have h1 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← hb] at h0 h1
    have hK_eq : a 1 + a 0 = a 0 + a 1 := by omega
    have hS_eq : b 0 + b 0 + (a 0 + a 1) = 2 * b 0 + a 0 + a 1 := by omega
    have hS_eq' : b 0 + b 0 + (a 1 + a 0) = 2 * b 0 + a 0 + a 1 := by omega
    rw [hS_eq] at h0
    rw [hS_eq', hK_eq] at h1
    have hD_dvd0 : D ∣ (q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 0 - 1)) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hD_dvd1 : D ∣ (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) :=
      ⟨t 1, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    set d := a 1 - a 0
    have ha1_eq : a 1 = a 0 + d := by omega
    have hdiff : (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) * q ^ a 0 +
        2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) =
        q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 0 - 1) := by
      have h2le : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
      have hqpow : q ^ a 1 = q ^ a 0 * q ^ d := by rw [ha1_eq, pow_add]
      have h2pow : 2 ^ (b 0 + a 1) = 2 ^ (b 0 + a 0) * 2 ^ d := by
        rw [ha1_eq, show b 0 + (a 0 + d) = (b 0 + a 0) + d by omega, pow_add]
      rw [hqpow, h2pow, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
      have hle : (2 ^ b 0 - 1) * 2 ^ d * q ^ a 0 ≤ (2 ^ b 0 - 1) * q ^ d * q ^ a 0 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2le)
      have hring1 : 2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) =
          (2 ^ b 0 - 1) * 2 ^ d * q ^ a 0 + 2 ^ (b 0 + a 0) * 2 ^ d * (2 ^ b 0 - 1) := by ring
      have hring2 : (2 ^ b 0 - 1) * q ^ d * q ^ a 0 = q ^ a 0 * q ^ d * (2 ^ b 0 - 1) := by ring
      omega
    have hD_dvd_prod : D ∣ q ^ a 0 * ((2 ^ b 0 - 1) * (q ^ d - 2 ^ d)) := by
      have hmul : D ∣ 2 ^ d * (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 0 - 1)) :=
        dvd_mul_of_dvd_right hD_dvd1 _
      rw [← hdiff] at hD_dvd0
      have hleft := (Nat.dvd_add_left hmul).mp hD_dvd0
      rwa [mul_comm] at hleft
    have hK_pos : 1 ≤ a 0 + a 1 := by have := (hF.1 0 (by omega)).2.2.1; omega
    have hS_pos : 1 ≤ 2 * b 0 + a 0 + a 1 := by omega
    have hcop_qD : Nat.Coprime D q := by
      have hcp := (abs_diff_pow_coprime_76 (q := q) (K := a 0 + a 1) (S := 2 * b 0 + a 0 + a 1) hqo hK_pos hS_pos).2.2
      have hnot : ¬ (q ^ (a 0 + a 1) < 2 ^ (2 * b 0 + a 0 + a 1)) := by have := h0.1; omega
      simp only [hnot, ↓reduceIte] at hcp
      exact Nat.Coprime.symm hcp
    have hD_dvd : D ∣ (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) :=
      (Nat.Coprime.pow_right (a 0) hcop_qD).dvd_of_dvd_mul_left hD_dvd_prod
    have hpos_rhs : 0 < (2 ^ b 0 - 1) * (q ^ d - 2 ^ d) := by
      have h1 : 2 ≤ 2 ^ b 0 := by
        have : 2 ^ 1 ≤ 2 ^ b 0 := Nat.pow_le_pow_right (by omega) (hF.1 0 (by omega)).2.2.2; omega
      have h2 : 2 ^ d < q ^ d := by
        have : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
        have : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d; omega
      exact Nat.mul_pos (by omega) (by omega)
    exact ⟨hD_dvd, Nat.le_of_dvd hpos_rhs hD_dvd⟩
  · -- Part (3a): Positive equal-ascent 2-circuit divisibility D | (2^(b_0 - b_1) - 1)(q^A - 2^A)
    intro q hq hqo t a b hF ha hlt D
    have h0 := formal_plus_global_eq_76 (by omega) hF
    have h1 := formal_plus_global_eq_76 (by omega) (formal_plus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← ha] at h0 h1
    have hK_eq : a 0 + a 0 = 2 * a 0 := by omega
    have hS_eq : b 0 + b 1 + (a 0 + a 0) = b 0 + b 1 + 2 * a 0 := by omega
    have hS_eq' : b 1 + b 0 + (a 0 + a 0) = b 0 + b 1 + 2 * a 0 := by omega
    rw [hS_eq, hK_eq] at h0
    rw [hS_eq', hK_eq] at h1
    have hD_dvd0 : D ∣ (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 1 - 1)) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hD_dvd1 : D ∣ (q ^ a 0 * (2 ^ b 1 - 1) + 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1)) :=
      ⟨t 1, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    set db := b 0 - b 1
    have hb0_eq : b 0 = b 1 + db := by omega
    have hdiff : 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) +
        (q ^ a 0 * (2 ^ b 1 - 1) + 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1)) =
        q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 1 - 1) := by
      have h2le : 2 ^ a 0 ≤ q ^ a 0 := Nat.pow_le_pow_left (by omega) (a 0)
      have h1db : 1 ≤ 2 ^ db := Nat.one_le_pow _ _ (by omega)
      have h1b1 : 1 ≤ 2 ^ b 1 := Nat.one_le_pow _ _ (by omega)
      have h1b0 : 1 ≤ 2 ^ b 0 := Nat.one_le_pow _ _ (by omega)
      have hsub_q : 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) =
          (2 ^ b 0 - 2 ^ b 1) * q ^ a 0 - (2 ^ b 0 - 2 ^ b 1) * 2 ^ a 0 := by
        have hdb_mul : 2 ^ b 1 * (2 ^ db - 1) = 2 ^ b 0 - 2 ^ b 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, ← hb0_eq]
        rw [← mul_assoc, hdb_mul, Nat.mul_sub_left_distrib]
      have hle_b : 2 ^ b 1 ≤ 2 ^ b 0 := Nat.pow_le_pow_right (by omega) (by omega)
      have hle_main : 2 ^ b 0 * 2 ^ a 0 - 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 0 * q ^ a 0 - 2 ^ b 1 * q ^ a 0 := by
        have := Nat.mul_le_mul_left (2 ^ b 0 - 2 ^ b 1) h2le
        rwa [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at this
      rw [hsub_q, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      simp only [mul_one, pow_add]
      have hle1 : 2 ^ b 1 * q ^ a 0 ≤ 2 ^ b 0 * q ^ a 0 := Nat.mul_le_mul_right _ hle_b
      have hle2 : 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 0 * 2 ^ a 0 := Nat.mul_le_mul_right _ hle_b
      have hle3 : q ^ a 0 ≤ q ^ a 0 * 2 ^ b 1 := by have := Nat.mul_le_mul_left (q ^ a 0) h1b1; omega
      have hle4 : q ^ a 0 ≤ q ^ a 0 * 2 ^ b 0 := by have := Nat.mul_le_mul_left (q ^ a 0) h1b0; omega
      have hle5 : 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 1 * 2 ^ a 0 * 2 ^ b 0 := by
        have := Nat.mul_le_mul_left (2 ^ b 1 * 2 ^ a 0) h1b0; omega
      have hle6 : 2 ^ b 0 * 2 ^ a 0 ≤ 2 ^ b 0 * 2 ^ a 0 * 2 ^ b 1 := by
        have := Nat.mul_le_mul_left (2 ^ b 0 * 2 ^ a 0) h1b1; omega
      have hc1 : 2 ^ b 0 * q ^ a 0 = q ^ a 0 * 2 ^ b 0 := by ring
      have hc2 : 2 ^ b 1 * q ^ a 0 = q ^ a 0 * 2 ^ b 1 := by ring
      have hc3 : 2 ^ b 1 * 2 ^ a 0 * 2 ^ b 0 = 2 ^ b 0 * 2 ^ a 0 * 2 ^ b 1 := by ring
      omega
    have hD_dvd_prod : D ∣ 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) := by
      rw [← hdiff] at hD_dvd0
      exact (Nat.dvd_add_left hD_dvd1).mp hD_dvd0
    have hD_odd : D % 2 = 1 := by
      have ha0 : 1 ≤ a 0 := (hF.1 0 (by omega)).2.2.1
      have h1 := pow_odd_76 hqo (2 * a 0)
      have h2 := two_pow_even_76 (n := b 0 + b 1 + 2 * a 0) (by omega)
      dsimp only [D]; have := h0.1; omega
    have hD_dvd : D ∣ (2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0) :=
      dvd_of_odd_dvd_two_pow_mul_76 (b 1) D _ hD_odd hD_dvd_prod
    have hpos_rhs : 0 < (2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0) := by
      have h1 : 2 ≤ 2 ^ db := by
        have : 2 ^ 1 ≤ 2 ^ db := Nat.pow_le_pow_right (by omega) (by omega); omega
      have h2 : 2 ^ a 0 < q ^ a 0 := by
        have ha0 : 1 ≤ a 0 := (hF.1 0 (by omega)).2.2.1
        have : 2 ^ a 0 < 3 ^ a 0 := Nat.pow_lt_pow_left (by omega) (by omega)
        have : 3 ^ a 0 ≤ q ^ a 0 := Nat.pow_le_pow_left hq _; omega
      exact Nat.mul_pos (by omega) (by omega)
    exact ⟨hD_dvd, Nat.le_of_dvd hpos_rhs hD_dvd⟩
  · -- Part (3b): Negative equal-ascent 2-circuit divisibility D | (2^(b_0 - b_1) - 1)(q^A - 2^A)
    intro q hq hqo t a b hF ha hlt D
    have h0 := formal_minus_global_eq_76 (by omega) hF
    have h1 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 1)
    dsimp only at h0 h1
    rw [waveNum76_two_eq] at h0 h1
    simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
    rw [← ha] at h0 h1
    have hK_eq : a 0 + a 0 = 2 * a 0 := by omega
    have hS_eq : b 0 + b 1 + (a 0 + a 0) = b 0 + b 1 + 2 * a 0 := by omega
    have hS_eq' : b 1 + b 0 + (a 0 + a 0) = b 0 + b 1 + 2 * a 0 := by omega
    rw [hS_eq, hK_eq] at h0
    rw [hS_eq', hK_eq] at h1
    have hD_dvd0 : D ∣ (q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 1 - 1)) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hD_dvd1 : D ∣ (q ^ a 0 * (2 ^ b 1 - 1) + 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1)) :=
      ⟨t 1, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    set db := b 0 - b 1
    have hb0_eq : b 0 = b 1 + db := by omega
    have hdiff : 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) +
        (q ^ a 0 * (2 ^ b 1 - 1) + 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1)) =
        q ^ a 0 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 0) * (2 ^ b 1 - 1) := by
      have h2le : 2 ^ a 0 ≤ q ^ a 0 := Nat.pow_le_pow_left (by omega) (a 0)
      have h1db : 1 ≤ 2 ^ db := Nat.one_le_pow _ _ (by omega)
      have h1b1 : 1 ≤ 2 ^ b 1 := Nat.one_le_pow _ _ (by omega)
      have h1b0 : 1 ≤ 2 ^ b 0 := Nat.one_le_pow _ _ (by omega)
      have hsub_q : 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) =
          (2 ^ b 0 - 2 ^ b 1) * q ^ a 0 - (2 ^ b 0 - 2 ^ b 1) * 2 ^ a 0 := by
        have hdb_mul : 2 ^ b 1 * (2 ^ db - 1) = 2 ^ b 0 - 2 ^ b 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, ← hb0_eq]
        rw [← mul_assoc, hdb_mul, Nat.mul_sub_left_distrib]
      have hle_b : 2 ^ b 1 ≤ 2 ^ b 0 := Nat.pow_le_pow_right (by omega) (by omega)
      have hle_main : 2 ^ b 0 * 2 ^ a 0 - 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 0 * q ^ a 0 - 2 ^ b 1 * q ^ a 0 := by
        have := Nat.mul_le_mul_left (2 ^ b 0 - 2 ^ b 1) h2le
        rwa [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at this
      rw [hsub_q, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      simp only [mul_one, pow_add]
      have hle1 : 2 ^ b 1 * q ^ a 0 ≤ 2 ^ b 0 * q ^ a 0 := Nat.mul_le_mul_right _ hle_b
      have hle2 : 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 0 * 2 ^ a 0 := Nat.mul_le_mul_right _ hle_b
      have hle3 : q ^ a 0 ≤ q ^ a 0 * 2 ^ b 1 := by have := Nat.mul_le_mul_left (q ^ a 0) h1b1; omega
      have hle4 : q ^ a 0 ≤ q ^ a 0 * 2 ^ b 0 := by have := Nat.mul_le_mul_left (q ^ a 0) h1b0; omega
      have hle5 : 2 ^ b 1 * 2 ^ a 0 ≤ 2 ^ b 1 * 2 ^ a 0 * 2 ^ b 0 := by
        have := Nat.mul_le_mul_left (2 ^ b 1 * 2 ^ a 0) h1b0; omega
      have hle6 : 2 ^ b 0 * 2 ^ a 0 ≤ 2 ^ b 0 * 2 ^ a 0 * 2 ^ b 1 := by
        have := Nat.mul_le_mul_left (2 ^ b 0 * 2 ^ a 0) h1b1; omega
      have hc1 : 2 ^ b 0 * q ^ a 0 = q ^ a 0 * 2 ^ b 0 := by ring
      have hc2 : 2 ^ b 1 * q ^ a 0 = q ^ a 0 * 2 ^ b 1 := by ring
      have hc3 : 2 ^ b 1 * 2 ^ a 0 * 2 ^ b 0 = 2 ^ b 0 * 2 ^ a 0 * 2 ^ b 1 := by ring
      omega
    have hD_dvd_prod : D ∣ 2 ^ b 1 * ((2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0)) := by
      rw [← hdiff] at hD_dvd0
      exact (Nat.dvd_add_left hD_dvd1).mp hD_dvd0
    have hD_odd : D % 2 = 1 := by
      have ha0 : 1 ≤ a 0 := (hF.1 0 (by omega)).2.2.1
      have h1 := pow_odd_76 hqo (2 * a 0)
      have h2 := two_pow_even_76 (n := b 0 + b 1 + 2 * a 0) (by omega)
      dsimp only [D]; have := h0.1; omega
    have hD_dvd : D ∣ (2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0) :=
      dvd_of_odd_dvd_two_pow_mul_76 (b 1) D _ hD_odd hD_dvd_prod
    have hpos_rhs : 0 < (2 ^ db - 1) * (q ^ a 0 - 2 ^ a 0) := by
      have h1 : 2 ≤ 2 ^ db := by
        have : 2 ^ 1 ≤ 2 ^ db := Nat.pow_le_pow_right (by omega) (by omega); omega
      have h2 : 2 ^ a 0 < q ^ a 0 := by
        have ha0 : 1 ≤ a 0 := (hF.1 0 (by omega)).2.2.1
        have : 2 ^ a 0 < 3 ^ a 0 := Nat.pow_lt_pow_left (by omega) (by omega)
        have : 3 ^ a 0 ≤ q ^ a 0 := Nat.pow_le_pow_left hq _; omega
      exact Nat.mul_pos (by omega) (by omega)
    exact ⟨hD_dvd, Nat.le_of_dvd hpos_rhs hD_dvd⟩
  · -- Part (4a): Positive m = 3 equal-descent exact divisibility
    intro q _hq t a b hF K D
    have h0 := formal_plus_global_eq_76 (by omega) hF
    have h1 := formal_plus_global_eq_76 (by omega) (formal_plus_rotMN_76 (by omega) hF 1)
    have h2 := formal_plus_global_eq_76 (by omega) (formal_plus_rotMN_76 (by omega) hF 2)
    have hc1 : rotMN76 3 1 (fun _ => b) = fun _ => b := rfl
    have hc2 : rotMN76 3 2 (fun _ => b) = fun _ => b := rfl
    dsimp only at h0 h1 h2
    rw [hc1] at h1; rw [hc2] at h2
    rw [waveNum76_three_eq_equal_descent] at h0 h1 h2
    rw [sumNat76_rotMN (by omega)] at h1 h2
    rw [sumNat76_const] at h0 h1 h2
    have hK_eq : sumNat76 3 a = K := by simp [sumNat76, K]
    rw [hK_eq] at h0 h1 h2
    have hr1 : equalDescentM3_76 q b (rotMN76 3 1 a 0) (rotMN76 3 1 a 1) (rotMN76 3 1 a 2) =
        equalDescentM3_76 q b (a 1) (a 2) (a 0) := by simp [rotMN76]
    have hr2 : equalDescentM3_76 q b (rotMN76 3 2 a 0) (rotMN76 3 2 a 1) (rotMN76 3 2 a 2) =
        equalDescentM3_76 q b (a 2) (a 0) (a 1) := by simp [rotMN76]
    rw [hr1] at h1; rw [hr2] at h2
    have hd0 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 0) (a 1) (a 2) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hd1 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 1) (a 2) (a 0) :=
      ⟨rotMN76 3 1 t 0, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    have hd2 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 2) (a 0) (a 1) :=
      ⟨rotMN76 3 2 t 0, by dsimp only [D]; rw [← h2.2, mul_comm]⟩
    have hg := Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hg
    exact hg
  · -- Part (4b): Negative m = 3 equal-descent exact divisibility
    intro q _hq t a b hF K D
    have h0 := formal_minus_global_eq_76 (by omega) hF
    have h1 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 1)
    have h2 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 2)
    have hc1 : rotMN76 3 1 (fun _ => b) = fun _ => b := rfl
    have hc2 : rotMN76 3 2 (fun _ => b) = fun _ => b := rfl
    dsimp only at h0 h1 h2
    rw [hc1] at h1; rw [hc2] at h2
    rw [waveNum76_three_eq_equal_descent] at h0 h1 h2
    rw [sumNat76_rotMN (by omega)] at h1 h2
    rw [sumNat76_const] at h0 h1 h2
    have hK_eq : sumNat76 3 a = K := by simp [sumNat76, K]
    rw [hK_eq] at h0 h1 h2
    have hr1 : equalDescentM3_76 q b (rotMN76 3 1 a 0) (rotMN76 3 1 a 1) (rotMN76 3 1 a 2) =
        equalDescentM3_76 q b (a 1) (a 2) (a 0) := by simp [rotMN76]
    have hr2 : equalDescentM3_76 q b (rotMN76 3 2 a 0) (rotMN76 3 2 a 1) (rotMN76 3 2 a 2) =
        equalDescentM3_76 q b (a 2) (a 0) (a 1) := by simp [rotMN76]
    rw [hr1] at h1; rw [hr2] at h2
    have hd0 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 0) (a 1) (a 2) :=
      ⟨t 0, by dsimp only [D]; rw [← h0.2, mul_comm]⟩
    have hd1 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 1) (a 2) (a 0) :=
      ⟨rotMN76 3 1 t 0, by dsimp only [D]; rw [← h1.2, mul_comm]⟩
    have hd2 : D ∣ (2 ^ b - 1) * equalDescentM3_76 q b (a 2) (a 0) (a 1) :=
      ⟨rotMN76 3 2 t 0, by dsimp only [D]; rw [← h2.2, mul_comm]⟩
    have hg := Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hg
    exact hg

/-! ## §3. Flagship Public Theorem 3: Complete Dual-Sign `q x - 1` `2`-Circuit Classification for `b_0 + b_1 ≤ 4` Across ALL Odd `q ≥ 3` (`[NY2a]`) -/

/-- Pure-kernel checker certifying ALL `5` formal negative `2`-circuits with `A_0 ≤ A_1` (`b_0 + b_1 ≤ 4`). -/
def checkFormalNegTwoCircuitOrdered76 (q b0 b1 A0 A1 : ℕ) : Bool :=
  if b0 + b1 > 4 || A1 < A0 then true
  else
    let lhs := q ^ (A0 + A1)
    let rhs := 2 ^ (b0 + b1 + A0 + A1)
    if lhs ≤ rhs then true
    else
      let D := lhs - rhs
      let N0 := q ^ A1 * (2 ^ b0 - 1) + 2 ^ (b0 + A1) * (2 ^ b1 - 1)
      if N0 % D != 0 then true
      else
        let t0 := N0 / D
        if t0 == 0 || t0 % 2 == 0 then true
        else
          let qa0 := q ^ A0 * t0
          let m0 := 2 ^ b0 - 1
          if qa0 ≤ m0 then true
          else
            let r0 := qa0 - m0
            let p0 := 2 ^ (b0 + A1)
            if r0 % p0 != 0 then true
            else
              let t1 := r0 / p0
              if t1 == 0 || t1 % 2 == 0 then true
              else
                (q == 3 && b0 == 1 && b1 == 1 && A0 == 2 && A1 == 2) ||
                (q == 3 && b0 == 3 && b1 == 1 && A0 == 3 && A1 == 4) ||
                (q == 5 && b0 == 1 && b1 == 1 && A0 == 1 && A1 == 1) ||
                (q == 9 && b0 == 2 && b1 == 2 && A0 == 1 && A1 == 1) ||
                (q == 11 && b0 == 2 && b1 == 2 && A0 == 1 && A1 == 1)

private theorem formal_neg_two_circuit_q3_cert_76 :
    allRange76 1 3 (fun b0 =>
      allRange76 1 3 (fun b1 =>
        allRange76 1 3 (fun A0 =>
          allRange76 1 17 (fun A1 => checkFormalNegTwoCircuitOrdered76 3 b0 b1 A0 A1)))) = true := by
  decide

private theorem formal_neg_two_circuit_q5_17_cert_76 :
    allRange76 1 7 (fun qi =>
      allRange76 1 3 (fun b0 =>
        allRange76 1 3 (fun b1 =>
          allRange76 1 3 (fun A0 =>
            allRange76 1 7 (fun A1 => checkFormalNegTwoCircuitOrdered76 (2 * qi + 3) b0 b1 A0 A1))))) = true := by
  decide

private theorem neg_cutoff_q19_76 : ∀ K, 2 ≤ K → 19 * 2 ^ (4 + K) < 4 * 19 ^ K := by
  intro K hK
  induction K with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r < 2
    · have hr1 : r = 1 := by omega
      subst hr1
      decide
    · have hprev := ih (by omega)
      rw [show 4 + (r + 1) = (4 + r) + 1 by omega, pow_succ, pow_succ]
      omega

private theorem neg_cutoff_A4_76 : ∀ K, 8 ≤ K → 81 * 2 ^ (4 + K) < 66 * 3 ^ K := by
  intro K hK
  induction K with
  | zero => omega
  | succ r ih =>
    by_cases hr8 : r < 8
    · have hr7 : r = 7 := by omega
      subst hr7
      decide
    · have hprev := ih (by omega)
      rw [show 4 + (r + 1) = (4 + r) + 1 by omega, pow_succ, pow_succ]
      omega

private theorem neg_cutoff_u_q3_76 : ∀ K, 9 ≤ K → 2 ^ (5 + K) < 3 ^ K := by
  intro K hK
  induction K with
  | zero => omega
  | succ r ih =>
    by_cases hr9 : r < 9
    · have hr8 : r = 8 := by omega
      subst hr8
      decide
    · have hprev := ih (by omega)
      rw [show 5 + (r + 1) = (5 + r) + 1 by omega, pow_succ, pow_succ]
      omega

private theorem neg_cutoff_u_q5_76 : ∀ K, 5 ≤ K → 2 ^ (5 + K) < 5 ^ K := by
  intro K hK
  induction K with
  | zero => omega
  | succ r ih =>
    by_cases hr5 : r < 5
    · have hr4 : r = 4 := by omega
      subst hr4
      decide
    · have hprev := ih (by omega)
      rw [show 5 + (r + 1) = (5 + r) + 1 by omega, pow_succ, pow_succ]
      omega

private theorem neg_cutoff_A1_q3_76 : ∀ A, 18 ≤ A → 1167 * 2 ^ A < 3 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ r ih =>
    by_cases hr18 : r < 18
    · have hr17 : r = 17 := by omega
      subst hr17
      decide
    · have hprev := ih (by omega)
      rw [pow_succ, pow_succ]
      omega

private theorem neg_cutoff_A1_q5_76 : ∀ A, 8 ≤ A → 1167 * 2 ^ A < 5 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ r ih =>
    by_cases hr8 : r < 8
    · have hr7 : r = 7 := by omega
      subst hr7
      decide
    · have hprev := ih (by omega)
      rw [pow_succ, pow_succ]
      omega

private theorem formal_neg_two_ordered_cutoffs_76 {q : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitMinus76 q 2 t a b) (hB : b 0 + b 1 ≤ 4) (hord : a 0 ≤ a 1) :
    q ≤ 17 ∧ a 0 ≤ 3 ∧ a 1 ≤ (if q = 3 then 17 else 7) := by
  have hp0 := hF.1 0 (by omega)
  have hp1 := hF.1 1 (by omega)
  have h0 := formal_minus_global_eq_76 (by omega) hF
  have h1 := formal_minus_global_eq_76 (by omega) (formal_minus_rotMN_76 (by omega) hF 1)
  dsimp only at h0 h1
  rw [waveNum76_two_eq] at h0 h1
  simp only [sumNat76, zero_add, rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at h0 h1
  set s := b 0 + b 1
  set K := a 0 + a 1
  have hK_comm : a 1 + a 0 = K := by omega
  have hs_comm : b 1 + b 0 = s := by omega
  rw [hK_comm, hs_comm] at h1
  have hN0_lt : q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) < 15 * q ^ a 1 := by
    have h2lt : 2 ^ a 1 < q ^ a 1 := by
      have : 2 ^ a 1 < 3 ^ a 1 := Nat.pow_lt_pow_left (by omega) (by omega)
      have : 3 ^ a 1 ≤ q ^ a 1 := Nat.pow_le_pow_left hq _; omega
    have h2b1_ge2 : 2 ≤ 2 ^ b 1 := by
      have : 2 ^ 1 ≤ 2 ^ b 1 := Nat.pow_le_pow_right (by omega) hp1.2.2.2; omega
    have h2b0_pos : 1 ≤ 2 ^ b 0 := Nat.one_le_pow _ _ (by omega)
    have hprod_pos : 0 < 2 ^ b 0 * (2 ^ b 1 - 1) := Nat.mul_pos h2b0_pos (by omega)
    have hterm : 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) < q ^ a 1 * (2 ^ b 0 * (2 ^ b 1 - 1)) := by
      have hl : 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) = 2 ^ a 1 * (2 ^ b 0 * (2 ^ b 1 - 1)) := by
        rw [pow_add]; ring
      rw [hl]; exact Nat.mul_lt_mul_of_pos_right h2lt hprod_pos
    have hsum_le : (2 ^ b 0 - 1) + 2 ^ b 0 * (2 ^ b 1 - 1) ≤ 15 := by
      have : 2 ^ b 0 * (2 ^ b 1 - 1) = 2 ^ s - 2 ^ b 0 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      have : 2 ^ s ≤ 16 := by
        have : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hB; omega
      omega
    have hmul_le : q ^ a 1 * ((2 ^ b 0 - 1) + 2 ^ b 0 * (2 ^ b 1 - 1)) ≤ q ^ a 1 * 15 :=
      Nat.mul_le_mul_left _ hsum_le
    have hdist : q ^ a 1 * ((2 ^ b 0 - 1) + 2 ^ b 0 * (2 ^ b 1 - 1)) =
        q ^ a 1 * (2 ^ b 0 - 1) + q ^ a 1 * (2 ^ b 0 * (2 ^ b 1 - 1)) := by ring
    omega
  have hN1_lt : q ^ a 0 * (2 ^ b 1 - 1) + 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1) < 15 * q ^ a 0 := by
    have h2lt : 2 ^ a 0 < q ^ a 0 := by
      have : 2 ^ a 0 < 3 ^ a 0 := Nat.pow_lt_pow_left (by omega) (by omega)
      have : 3 ^ a 0 ≤ q ^ a 0 := Nat.pow_le_pow_left hq _; omega
    have h2b0_ge2 : 2 ≤ 2 ^ b 0 := by
      have : 2 ^ 1 ≤ 2 ^ b 0 := Nat.pow_le_pow_right (by omega) hp0.2.2.2; omega
    have h2b1_pos : 1 ≤ 2 ^ b 1 := Nat.one_le_pow _ _ (by omega)
    have hprod_pos : 0 < 2 ^ b 1 * (2 ^ b 0 - 1) := Nat.mul_pos h2b1_pos (by omega)
    have hterm : 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1) < q ^ a 0 * (2 ^ b 1 * (2 ^ b 0 - 1)) := by
      have hl : 2 ^ (b 1 + a 0) * (2 ^ b 0 - 1) = 2 ^ a 0 * (2 ^ b 1 * (2 ^ b 0 - 1)) := by
        rw [pow_add]; ring
      rw [hl]; exact Nat.mul_lt_mul_of_pos_right h2lt hprod_pos
    have hsum_le : (2 ^ b 1 - 1) + 2 ^ b 1 * (2 ^ b 0 - 1) ≤ 15 := by
      have : 2 ^ b 1 * (2 ^ b 0 - 1) = 2 ^ s - 2 ^ b 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hs_comm]
      have : 2 ^ s ≤ 16 := by
        have : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hB; omega
      omega
    have hmul_le : q ^ a 0 * ((2 ^ b 1 - 1) + 2 ^ b 1 * (2 ^ b 0 - 1)) ≤ q ^ a 0 * 15 :=
      Nat.mul_le_mul_left _ hsum_le
    have hdist : q ^ a 0 * ((2 ^ b 1 - 1) + 2 ^ b 1 * (2 ^ b 0 - 1)) =
        q ^ a 0 * (2 ^ b 1 - 1) + q ^ a 0 * (2 ^ b 1 * (2 ^ b 0 - 1)) := by ring
    omega
  have hD_le_N1 : q ^ K - 2 ^ (s + K) < 15 * q ^ a 0 := by
    have : 1 * (q ^ K - 2 ^ (s + K)) ≤ t 1 * (q ^ K - 2 ^ (s + K)) := Nat.mul_le_mul_right _ hp1.1
    omega
  have h2s_le4 : 2 ^ (s + K) ≤ 2 ^ (4 + K) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqK_lt : q ^ K < 2 ^ (4 + K) + 15 * q ^ a 0 := by have := h0.1; omega
  have hq17 : q ≤ 17 := by
    by_contra hgt
    have hq19 : 19 ≤ q := by omega
    have hq_a1 : 19 ≤ q ^ a 1 := by
      have : q ^ 1 ≤ q ^ a 1 := Nat.pow_le_pow_right (by omega) hp1.2.2.1
      rw [pow_one] at this; omega
    have hmul_a0 : 19 * q ^ a 0 ≤ q ^ K := by
      have : 19 * q ^ a 0 ≤ q ^ a 1 * q ^ a 0 := Nat.mul_le_mul_right _ hq_a1
      have : q ^ a 1 * q ^ a 0 = q ^ K := by rw [← pow_add, hK_comm]
      omega
    have hcut19 : 19 * 2 ^ (4 + K) < 4 * q ^ K := by
      have h1 := neg_cutoff_q19_76 K (by omega)
      have h2 : 4 * 19 ^ K ≤ 4 * q ^ K := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hq19 K)
      omega
    omega
  have ha0_le3 : a 0 ≤ 3 := by
    by_contra hgt
    have ha0_4 : 4 ≤ a 0 := by omega
    have ha1_4 : 4 ≤ a 1 := by omega
    have hq_a1 : 81 ≤ q ^ a 1 := by
      have h1 : 3 ^ 4 ≤ 3 ^ a 1 := Nat.pow_le_pow_right (by omega) ha1_4
      have h2 : 3 ^ a 1 ≤ q ^ a 1 := Nat.pow_le_pow_left hq _
      omega
    have hmul_a0 : 81 * q ^ a 0 ≤ q ^ K := by
      have : 81 * q ^ a 0 ≤ q ^ a 1 * q ^ a 0 := Nat.mul_le_mul_right _ hq_a1
      have : q ^ a 1 * q ^ a 0 = q ^ K := by rw [← pow_add, hK_comm]
      omega
    have hcut4 : 81 * 2 ^ (4 + K) < 66 * q ^ K := by
      have h1 := neg_cutoff_A4_76 K (by omega)
      have h2 : 66 * 3 ^ K ≤ 66 * q ^ K := Nat.mul_le_mul_left 66 (Nat.pow_le_pow_left hq K)
      omega
    omega
  have ha1_bd : a 1 ≤ (if q = 3 then 17 else 7) := by
    by_cases hu : q ^ K < 2 ^ (5 + K)
    · split_ifs with hq3
      · subst hq3
        by_contra hgt
        have hK9 : 9 ≤ K := by omega
        have := neg_cutoff_u_q3_76 K hK9
        omega
      · have hq5 : 5 ≤ q := by omega
        by_contra hgt
        have hK5 : 5 ≤ K := by omega
        have h1 := neg_cutoff_u_q5_76 K hK5
        have h2 : 5 ^ K ≤ q ^ K := Nat.pow_le_pow_left hq5 K
        omega
    · have h2s5 : 2 * 2 ^ (s + K) ≤ 2 ^ (5 + K) := by
        have h1 : 2 ^ (s + K) ≤ 2 ^ (4 + K) := h2s_le4
        have h2 : 2 * 2 ^ (4 + K) = 2 ^ (5 + K) := by
          rw [show 5 + K = (4 + K) + 1 by omega, pow_succ]; ring
        omega
      have hqK_le2D : q ^ K ≤ 2 * (q ^ K - 2 ^ (s + K)) := by omega
      have ht0_qK : t 0 * q ^ K < 30 * q ^ a 1 := by
        have h1 : t 0 * q ^ K ≤ t 0 * (2 * (q ^ K - 2 ^ (s + K))) := Nat.mul_le_mul_left _ hqK_le2D
        have h2 : t 0 * (2 * (q ^ K - 2 ^ (s + K))) = 2 * (t 0 * (q ^ K - 2 ^ (s + K))) := by ring
        rw [h2, h0.2] at h1
        omega
      have ht0_qa0 : t 0 * q ^ a 0 < 30 := by
        have hfac : t 0 * q ^ K = (t 0 * q ^ a 0) * q ^ a 1 := by rw [show K = a 0 + a 1 by rfl, pow_add]; ring
        rw [hfac] at ht0_qK
        have hqa1_pos : 0 < q ^ a 1 := Nat.pow_pos (by omega)
        by_contra hge
        have : 30 * q ^ a 1 ≤ (t 0 * q ^ a 0) * q ^ a 1 := Nat.mul_le_mul_right _ (by omega)
        omega
      have ht0_le9 : t 0 ≤ 9 := by
        have hqa0_ge3 : 3 ≤ q ^ a 0 := by
          have : q ^ 1 ≤ q ^ a 0 := Nat.pow_le_pow_right (by omega) hp0.2.2.1
          rw [pow_one] at this; omega
        have : t 0 * 3 ≤ t 0 * q ^ a 0 := Nat.mul_le_mul_left _ hqa0_ge3
        omega
      have hstep0 : q ^ a 1 * (t 0 * q ^ a 0) =
          t 0 * 2 ^ (s + K) + q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) := by
        have hfac : t 0 * q ^ K = q ^ a 1 * (t 0 * q ^ a 0) := by
          rw [show K = a 0 + a 1 by rfl, pow_add]; ring
        have hsub := h0.2
        rw [Nat.mul_sub_left_distrib] at hsub
        have hle : t 0 * 2 ^ (s + K) ≤ t 0 * q ^ K := Nat.mul_le_mul_left _ (by have := h0.1; omega)
        omega
      have ht0_2sK_pos : 0 < t 0 * 2 ^ (s + K) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hge_diff : 1 ≤ t 0 * q ^ a 0 - (2 ^ b 0 - 1) := by
        have hqa1_pos : 0 < q ^ a 1 := Nat.pow_pos (by omega)
        have hlt_q : q ^ a 1 * (2 ^ b 0 - 1) < q ^ a 1 * (t 0 * q ^ a 0) := by omega
        have : 2 ^ b 0 - 1 < t 0 * q ^ a 0 := Nat.lt_of_mul_lt_mul_left hlt_q
        omega
      have hqa1_le_rhs : q ^ a 1 ≤ 1167 * 2 ^ a 1 := by
        have h1 : q ^ a 1 ≤ q ^ a 1 * (t 0 * q ^ a 0 - (2 ^ b 0 - 1)) := by
          have := Nat.mul_le_mul_left (q ^ a 1) hge_diff; omega
        have h2 : q ^ a 1 * (t 0 * q ^ a 0 - (2 ^ b 0 - 1)) =
            2 ^ a 1 * (t 0 * 2 ^ (s + a 0) + 2 ^ b 0 * (2 ^ b 1 - 1)) := by
          rw [Nat.mul_sub_left_distrib]
          have hring1 : t 0 * 2 ^ (s + K) = 2 ^ a 1 * (t 0 * 2 ^ (s + a 0)) := by
            rw [show s + K = (s + a 0) + a 1 by omega, pow_add]; ring
          have hring2 : 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1) = 2 ^ a 1 * (2 ^ b 0 * (2 ^ b 1 - 1)) := by
            rw [pow_add]; ring
          have hring3 : 2 ^ a 1 * (t 0 * 2 ^ (s + a 0) + 2 ^ b 0 * (2 ^ b 1 - 1)) =
              2 ^ a 1 * (t 0 * 2 ^ (s + a 0)) + 2 ^ a 1 * (2 ^ b 0 * (2 ^ b 1 - 1)) := by ring
          omega
        have h3 : t 0 * 2 ^ (s + a 0) + 2 ^ b 0 * (2 ^ b 1 - 1) ≤ 1167 := by
          have hs_a0 : 2 ^ (s + a 0) ≤ 128 := by
            have : 2 ^ (s + a 0) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega); omega
          have hmul1 : t 0 * 2 ^ (s + a 0) ≤ 9 * 128 := Nat.mul_le_mul ht0_le9 hs_a0
          have hmul2 : 2 ^ b 0 * (2 ^ b 1 - 1) ≤ 15 := by
            have h1b1 : 1 ≤ 2 ^ b 1 := Nat.one_le_pow _ _ (by omega)
            have h1b0 : 1 ≤ 2 ^ b 0 := Nat.one_le_pow _ _ (by omega)
            have : 2 ^ b 0 * (2 ^ b 1 - 1) = 2 ^ s - 2 ^ b 0 := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
            have : 2 ^ s ≤ 16 := by
              have : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hB; omega
            omega
          omega
        have h4 : 2 ^ a 1 * (t 0 * 2 ^ (s + a 0) + 2 ^ b 0 * (2 ^ b 1 - 1)) ≤ 2 ^ a 1 * 1167 :=
          Nat.mul_le_mul_left _ h3
        omega
      split_ifs with hq3
      · subst hq3
        by_contra hgt
        have := neg_cutoff_A1_q3_76 (a 1) (by omega)
        omega
      · have hq5 : 5 ≤ q := by omega
        by_contra hgt
        have h1 := neg_cutoff_A1_q5_76 (a 1) (by omega)
        have h2 : 5 ^ a 1 ≤ q ^ a 1 := Nat.pow_le_pow_left hq5 _
        omega
  exact ⟨hq17, ha0_le3, ha1_bd⟩

private theorem formal_neg_two_ordered_classify_76 {q : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitMinus76 q 2 t a b) (hB : b 0 + b 1 ≤ 4) (hord : a 0 ≤ a 1) :
    (q = 3 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 2 ∧ a 1 = 2 ∧ t 0 = 1 ∧ t 1 = 1) ∨
    (q = 3 ∧ b 0 = 3 ∧ b 1 = 1 ∧ a 0 = 3 ∧ a 1 = 4 ∧ t 0 = 5 ∧ t 1 = 1) ∨
    (q = 5 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) ∨
    (q = 9 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 3 ∧ t 1 = 3) ∨
    (q = 11 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) := by
  have ⟨hq17, ha0_3, ha1_bd⟩ := formal_neg_two_ordered_cutoffs_76 hq hqo hF hB hord
  have hp0 := hF.1 0 (by omega)
  have hp1 := hF.1 1 (by omega)
  have hs0 := hF.2 0 (by omega)
  simp only [show (0 + 1) % 2 = 1 by decide] at hs0
  have h0 := formal_minus_global_eq_76 (by omega) hF
  dsimp only at h0
  rw [waveNum76_two_eq] at h0
  simp only [sumNat76, zero_add] at h0
  have hchk : checkFormalNegTwoCircuitOrdered76 q (b 0) (b 1) (a 0) (a 1) = true := by
    by_cases hq3 : q = 3
    · rw [hq3] at ha1_bd ⊢
      simp only [↓reduceIte] at ha1_bd
      have c1 := allRange76_sound 1 3 _ formal_neg_two_circuit_q3_cert_76 (b 0) hp0.2.2.2 (by omega)
      have c2 := allRange76_sound 1 3 _ c1 (b 1) hp1.2.2.2 (by omega)
      have c3 := allRange76_sound 1 3 _ c2 (a 0) hp0.2.2.1 (by omega)
      exact allRange76_sound 1 17 _ c3 (a 1) hp1.2.2.1 (by omega)
    · simp only [hq3, ↓reduceIte] at ha1_bd
      set qi := (q - 3) / 2
      have hqi_eq : 2 * qi + 3 = q := by omega
      have c0 := allRange76_sound 1 7 _ formal_neg_two_circuit_q5_17_cert_76 qi (by omega) (by omega)
      have c1 := allRange76_sound 1 3 _ c0 (b 0) hp0.2.2.2 (by omega)
      have c2 := allRange76_sound 1 3 _ c1 (b 1) hp1.2.2.2 (by omega)
      have c3 := allRange76_sound 1 3 _ c2 (a 0) hp0.2.2.1 (by omega)
      have c4 := allRange76_sound 1 7 _ c3 (a 1) hp1.2.2.1 (by omega)
      rwa [hqi_eq] at c4
  unfold checkFormalNegTwoCircuitOrdered76 at hchk
  have hD_pos : 0 < q ^ (a 0 + a 1) - 2 ^ (b 0 + b 1 + (a 0 + a 1)) := by have := h0.1; omega
  have hS_assoc : b 0 + b 1 + a 0 + a 1 = b 0 + b 1 + (a 0 + a 1) := by omega
  have hD_mod : (q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1)) %
      (q ^ (a 0 + a 1) - 2 ^ (b 0 + b 1 + a 0 + a 1)) = 0 := by
    rw [hS_assoc, ← h0.2, Nat.mul_mod_left]
  have ht0_div : (q ^ a 1 * (2 ^ b 0 - 1) + 2 ^ (b 0 + a 1) * (2 ^ b 1 - 1)) /
      (q ^ (a 0 + a 1) - 2 ^ (b 0 + b 1 + a 0 + a 1)) = t 0 := by
    rw [hS_assoc, ← h0.2, Nat.mul_div_cancel _ hD_pos]
  have ht0_z : (t 0 == 0) = false := beq_false_of_ne (by omega)
  have ht0_e : (t 0 % 2 == 0) = false := by rw [hp0.2.1]; decide
  have hp0_pos : 0 < 2 ^ (b 0 + a 1) := Nat.pow_pos (by omega)
  have hqa0_gt : ¬ (q ^ a 0 * t 0 ≤ 2 ^ b 0 - 1) := by
    have : 0 < 2 ^ (b 0 + a 1) * t 1 := Nat.mul_pos hp0_pos (by omega)
    omega
  have hr0_eq : q ^ a 0 * t 0 - (2 ^ b 0 - 1) = 2 ^ (b 0 + a 1) * t 1 := by omega
  have hr0_mod : (q ^ a 0 * t 0 - (2 ^ b 0 - 1)) % 2 ^ (b 0 + a 1) = 0 := by
    rw [hr0_eq, Nat.mul_mod_right]
  have ht1_div : (q ^ a 0 * t 0 - (2 ^ b 0 - 1)) / 2 ^ (b 0 + a 1) = t 1 := by
    rw [hr0_eq, Nat.mul_div_cancel_left _ hp0_pos]
  have ht1_z : (t 1 == 0) = false := beq_false_of_ne (by omega)
  have ht1_e : (t 1 % 2 == 0) = false := by rw [hp1.2.1]; decide
  have hguard : (decide (b 0 + b 1 > 4) || decide (a 1 < a 0)) = false := by
    have g1 : decide (b 0 + b 1 > 4) = false := decide_eq_false (by omega)
    have g2 : decide (a 1 < a 0) = false := decide_eq_false (by omega)
    rw [g1, g2]; rfl
  have hnot_le : ¬ (q ^ (a 0 + a 1) ≤ 2 ^ (b 0 + b 1 + a 0 + a 1)) := by
    rw [hS_assoc]; have := h0.1; omega
  simp only [hguard, hnot_le, hD_mod, bne_self_eq_false, ht0_div, ht0_z, ht0_e, hqa0_gt,
             hr0_mod, ht1_div, ht1_z, ht1_e, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ((((⟨⟨⟨⟨hqe, hb0e⟩, hb1e⟩, ha0e⟩, ha1e⟩ |
                       ⟨⟨⟨⟨hqe, hb0e⟩, hb1e⟩, ha0e⟩, ha1e⟩) |
                      ⟨⟨⟨⟨hqe, hb0e⟩, hb1e⟩, ha0e⟩, ha1e⟩) |
                     ⟨⟨⟨⟨hqe, hb0e⟩, hb1e⟩, ha0e⟩, ha1e⟩) |
                    ⟨⟨⟨⟨hqe, hb0e⟩, hb1e⟩, ha0e⟩, ha1e⟩)
  · rw [hqe, hb0e, hb1e, ha0e, ha1e] at ht0_div; rw [hqe, hb0e, ha0e, ha1e] at ht1_div
    have ht0v : t 0 = 1 := by rw [← ht0_div]; decide
    rw [ht0v] at ht1_div
    exact Or.inl ⟨hqe, hb0e, hb1e, ha0e, ha1e, ht0v, by rw [← ht1_div]; decide⟩
  · rw [hqe, hb0e, hb1e, ha0e, ha1e] at ht0_div; rw [hqe, hb0e, ha0e, ha1e] at ht1_div
    have ht0v : t 0 = 5 := by rw [← ht0_div]; decide
    rw [ht0v] at ht1_div
    exact Or.inr (Or.inl ⟨hqe, hb0e, hb1e, ha0e, ha1e, ht0v, by rw [← ht1_div]; decide⟩)
  · rw [hqe, hb0e, hb1e, ha0e, ha1e] at ht0_div; rw [hqe, hb0e, ha0e, ha1e] at ht1_div
    have ht0v : t 0 = 1 := by rw [← ht0_div]; decide
    rw [ht0v] at ht1_div
    exact Or.inr (Or.inr (Or.inl ⟨hqe, hb0e, hb1e, ha0e, ha1e, ht0v, by rw [← ht1_div]; decide⟩))
  · rw [hqe, hb0e, hb1e, ha0e, ha1e] at ht0_div; rw [hqe, hb0e, ha0e, ha1e] at ht1_div
    have ht0v : t 0 = 3 := by rw [← ht0_div]; decide
    rw [ht0v] at ht1_div
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hqe, hb0e, hb1e, ha0e, ha1e, ht0v, by rw [← ht1_div]; decide⟩)))
  · rw [hqe, hb0e, hb1e, ha0e, ha1e] at ht0_div; rw [hqe, hb0e, ha0e, ha1e] at ht1_div
    have ht0v : t 0 = 1 := by rw [← ht0_div]; decide
    rw [ht0v] at ht1_div
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hqe, hb0e, hb1e, ha0e, ha1e, ht0v, by rw [← ht1_div]; decide⟩)))

private theorem mk_formal_neg_two_circuit_76 (q t0 t1 a0 a1 b0 b1 : ℕ)
    (ht0 : 1 ≤ t0 ∧ t0 % 2 = 1) (ht1 : 1 ≤ t1 ∧ t1 % 2 = 1)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (hs0 : 2 ^ (b0 + a1) * t1 + (2 ^ b0 - 1) = q ^ a0 * t0)
    (hs1 : 2 ^ (b1 + a0) * t0 + (2 ^ b1 - 1) = q ^ a1 * t1) :
    FormalWaveCircuitMinus76 q 2 (pairFn76 t0 t1) (pairFn76 a0 a1) (pairFn76 b0 b1) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp only [pairFn76]; exact ⟨ht0.1, ht0.2, ha0, hb0⟩
    · simp only [pairFn76]; exact ⟨ht1.1, ht1.2, ha1, hb1⟩
  · have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp only [pairFn76]; exact hs0
    · simp only [pairFn76]; exact hs1

private theorem genuine_minus_to_formal_76 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus76 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    let t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
    let b := fun j => d j - 1
    FormalWaveCircuitMinus76 q m t a b ∧ (∀ j < m, 2 ^ a j * t j + 1 = (q - 2) * x j) := by
  intro t b
  have hmul : ∀ j < m, 2 ^ a j * t j = (q - 2) * x j - 1 := fun j hj => Nat.mul_div_cancel' (hC.2.2.1 j hj)
  have hX : ∀ j < m, 2 ^ a j * t j + 1 = (q - 2) * x j := fun j hj => by
    have := hmul j hj; have := (hC.1 j hj).2.2.1; omega
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, hX⟩
  · have ht_odd : t j % 2 = 1 := by
      have hdiv := hC.2.2.1 j hj
      have hndiv := hC.2.2.2 j hj
      by_contra hne
      rcases Nat.dvd_of_mod_eq_zero (by omega : t j % 2 = 0) with ⟨k, hk⟩
      apply hndiv; refine ⟨k, ?_⟩
      have hm0 := hmul j hj
      rw [hk] at hm0; rw [pow_succ]; linarith
    have ht_ge1 : 1 ≤ t j := by
      rcases Nat.eq_zero_or_pos (t j) with h0 | hp
      · rw [h0] at ht_odd; omega
      · exact hp
    exact ⟨ht_ge1, ht_odd, (hC.1 j hj).2.2.2.1, by dsimp only [b]; have := hd2 j hj; omega⟩
  · have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hpar_j := hC.1 j hj
    have hstep := hC.2.1 j hj
    have hgeom : (q - 2) * (1 * (q ^ a j - 2 ^ a j) / (q - 2)) = q ^ a j - 2 ^ a j := by
      rw [one_mul]; exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_76 (by omega : 2 ≤ q) (a j))
    have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) =
        q ^ a j * ((q - 2) * x j - 1) + 2 ^ a j := by
      have hm1 := congrArg (fun z => (q - 2) * z) hstep
      rw [Nat.mul_add, hgeom] at hm1
      have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
      have hxge : 1 ≤ (q - 2) * x j := by omega
      have hsubx : q ^ a j * ((q - 2) * x j - 1) = q ^ a j * ((q - 2) * x j) - q ^ a j := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hcx : q ^ a j ≤ q ^ a j * ((q - 2) * x j) := by
        have := Nat.mul_le_mul_left (q ^ a j) hxge; omega
      have hring1 : (q - 2) * (q ^ a j * x j) = q ^ a j * ((q - 2) * x j) := by ring
      rw [hring1] at hm1
      omega
    have hexp : a j + d j - 1 = a j + b j := by dsimp only [b]; omega
    have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ b j := by rw [hexp, pow_add]
    have hv : 2 ^ b j * ((q - 2) * x ((j + 1) % m)) = q ^ a j * t j + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
      have hl : 2 ^ a j * (2 ^ b j * ((q - 2) * x ((j + 1) % m))) =
          (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by rw [hpow]; ring
      have hr : 2 ^ a j * (q ^ a j * t j + 1) = q ^ a j * ((q - 2) * x j - 1) + 2 ^ a j := by
        calc 2 ^ a j * (q ^ a j * t j + 1) = q ^ a j * (2 ^ a j * t j) + 2 ^ a j := by ring
          _ = q ^ a j * ((q - 2) * x j - 1) + 2 ^ a j := by rw [hmul j hj]
      rw [hl, hr]; exact hscaled
    have hxn := hX ((j + 1) % m) hnxt
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have hring : 2 ^ b j * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) =
        2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) + 2 ^ b j := by rw [pow_add]; ring
    rw [← hxn, hring] at hv
    omega

/-- **Flagship Theorem 3 (COMPLETE Zero-Baker Dual-Sign `q x - 1` `2`-Circuit Classification for `b_0 + b_1 ≤ 4` Across ALL Odd `q ≥ 3` `[NY2a]`)**:
1. **Unconditional Pure-`ℕ` Envelope Cutoffs (`∀ q odd ≥ 3, b_0 + b_1 ≤ 4`, ZERO cap on `a_0, a_1, t_0, t_1`!)**:
   Every `FormalWaveCircuitMinus76 q 2 t a b` with `b 0 + b 1 ≤ 4` obeys **`q ≤ 17`**, **`min (a 0) (a 1) ≤ 3`**,
   and **`max (a 0) (a 1) ≤ (if q = 3 then 17 else 7)`**!
2. **Complete Formal Negative `2`-Circuit Classification (`6` Exact Ordered Solutions, ALL `6` Constructively Realized!)**:
   Doubled `3x - 1 {5, 7}`, `5x - 1 {1}`, `9x - 1 {1}`, rational doubled `11x - 1 {1/3}` (`9 ∤ 3`),
   plus both rotations of **`3x - 1 {17, 25, 37, 55, 41, 61, 91}`** (`(A, b) = (4, 1), (3, 3)`)!
3. **Complete Genuine Integer `q x - 1` `2`-Circuit Classification (`5` Exact Ordered Solutions; `3x - 1 {17..91}` UNIQUE New!)**:
   Every `HetWaveCircuitMinus76 q 1 2 x a d` (`q ≥ 3` odd, `2 ≤ d 0, 2 ≤ d 1`, `(d 0 - 1) + (d 1 - 1) ≤ 4`) is either
   a doubled `1`-circuit (`3x - 1 {5, 7}`, `5x - 1 {1}`, or `9x - 1 {1}`) OR one of the two rotations of
   **`3x - 1 {17, 25, 37, 55, 41, 61, 91}`** (`x = (17, 41)` or `(41, 17)`, both constructively witnessed!)! -/
theorem universal_complete_negative_two_circuit_classification_b_sum_le_four_all_odd_q :
    -- (1) Pure-Nat Unconditional Envelope Cutoffs (ZERO cap on a_0, a_1, t_0, t_1!)
    (∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b → b 0 + b 1 ≤ 4 →
        q ≤ 17 ∧ min (a 0) (a 1) ≤ 3 ∧ max (a 0) (a 1) ≤ (if q = 3 then 17 else 7)) ∧
    -- (2) Complete Formal Negative 2-Circuit Classification (6 Exact Ordered Solutions + All 6 Constructive Witnesses!)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b → b 0 + b 1 ≤ 4 →
        (q = 3 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 2 ∧ a 1 = 2 ∧ t 0 = 1 ∧ t 1 = 1) ∨
        (q = 5 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) ∨
        (q = 9 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 3 ∧ t 1 = 3) ∨
        (q = 11 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) ∨
        (q = 3 ∧ b 0 = 3 ∧ b 1 = 1 ∧ a 0 = 3 ∧ a 1 = 4 ∧ t 0 = 5 ∧ t 1 = 1) ∨
        (q = 3 ∧ b 0 = 1 ∧ b 1 = 3 ∧ a 0 = 4 ∧ a 1 = 3 ∧ t 0 = 1 ∧ t 1 = 5)) ∧
     FormalWaveCircuitMinus76 3 2 (pairFn76 1 1) (pairFn76 2 2) (pairFn76 1 1) ∧
     FormalWaveCircuitMinus76 5 2 (pairFn76 1 1) (pairFn76 1 1) (pairFn76 1 1) ∧
     FormalWaveCircuitMinus76 9 2 (pairFn76 3 3) (pairFn76 1 1) (pairFn76 2 2) ∧
     FormalWaveCircuitMinus76 11 2 (pairFn76 1 1) (pairFn76 1 1) (pairFn76 2 2) ∧
     FormalWaveCircuitMinus76 3 2 (pairFn76 5 1) (pairFn76 3 4) (pairFn76 3 1) ∧
     FormalWaveCircuitMinus76 3 2 (pairFn76 1 5) (pairFn76 4 3) (pairFn76 1 3)) ∧
    -- (3) Complete Genuine Integer qx-1 2-Circuit Classification (5 Exact Ordered Solutions; 3x-1 {17..91} UNIQUE New!)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ x a d, HetWaveCircuitMinus76 q 1 2 x a d →
        2 ≤ d 0 → 2 ≤ d 1 → (d 0 - 1) + (d 1 - 1) ≤ 4 →
        (q = 3 ∧ d 0 = 2 ∧ d 1 = 2 ∧ a 0 = 2 ∧ a 1 = 2 ∧ x 0 = 5 ∧ x 1 = 5) ∨
        (q = 5 ∧ d 0 = 2 ∧ d 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ x 0 = 1 ∧ x 1 = 1) ∨
        (q = 9 ∧ d 0 = 3 ∧ d 1 = 3 ∧ a 0 = 1 ∧ a 1 = 1 ∧ x 0 = 1 ∧ x 1 = 1) ∨
        (q = 3 ∧ d 0 = 4 ∧ d 1 = 2 ∧ a 0 = 3 ∧ a 1 = 4 ∧ x 0 = 41 ∧ x 1 = 17) ∨
        (q = 3 ∧ d 0 = 2 ∧ d 1 = 4 ∧ a 0 = 4 ∧ a 1 = 3 ∧ x 0 = 17 ∧ x 1 = 41)) ∧
     HetWaveCircuitMinus76 3 1 2 (pairFn76 17 41) (pairFn76 4 3) (pairFn76 2 4) ∧
     HetWaveCircuitMinus76 3 1 2 (pairFn76 41 17) (pairFn76 3 4) (pairFn76 4 2)) := by
  have hformal6 : ∀ q, 3 ≤ q → q % 2 = 1 → ∀ t a b, FormalWaveCircuitMinus76 q 2 t a b → b 0 + b 1 ≤ 4 →
      (q = 3 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 2 ∧ a 1 = 2 ∧ t 0 = 1 ∧ t 1 = 1) ∨
      (q = 5 ∧ b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) ∨
      (q = 9 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 3 ∧ t 1 = 3) ∨
      (q = 11 ∧ b 0 = 2 ∧ b 1 = 2 ∧ a 0 = 1 ∧ a 1 = 1 ∧ t 0 = 1 ∧ t 1 = 1) ∨
      (q = 3 ∧ b 0 = 3 ∧ b 1 = 1 ∧ a 0 = 3 ∧ a 1 = 4 ∧ t 0 = 5 ∧ t 1 = 1) ∨
      (q = 3 ∧ b 0 = 1 ∧ b 1 = 3 ∧ a 0 = 4 ∧ a 1 = 3 ∧ t 0 = 1 ∧ t 1 = 5) := by
    intro q hq hqo t a b hF hB
    by_cases hord : a 0 ≤ a 1
    · rcases formal_neg_two_ordered_classify_76 hq hqo hF hB hord with h1 | h2 | h3 | h4 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · have hrot := formal_minus_rotMN_76 (by omega) hF 1
      have hB' : rotMN76 2 1 b 0 + rotMN76 2 1 b 1 ≤ 4 := by simp [rotMN76]; omega
      have hord' : rotMN76 2 1 a 0 ≤ rotMN76 2 1 a 1 := by simp [rotMN76]; omega
      have hcl := formal_neg_two_ordered_classify_76 hq hqo hrot hB' hord'
      simp only [rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at hcl
      rcases hcl with ⟨hqe, hb1, hb0, ha1, ha0, ht1, ht0⟩ |
                      ⟨hqe, hb1, hb0, ha1, ha0, ht1, ht0⟩ |
                      ⟨hqe, hb1, hb0, ha1, ha0, ht1, ht0⟩ |
                      ⟨hqe, hb1, hb0, ha1, ha0, ht1, ht0⟩ |
                      ⟨hqe, hb1, hb0, ha1, ha0, ht1, ht0⟩
      · exact Or.inl ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩))))
      · exact Or.inr (Or.inl ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩)))
  refine ⟨?_, ⟨hformal6,
               mk_formal_neg_two_circuit_76 3 1 1 2 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               mk_formal_neg_two_circuit_76 5 1 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               mk_formal_neg_two_circuit_76 9 3 3 1 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               mk_formal_neg_two_circuit_76 11 1 1 1 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               mk_formal_neg_two_circuit_76 3 5 1 3 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               mk_formal_neg_two_circuit_76 3 1 5 4 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
          ⟨?_, ?_, ?_⟩⟩
  · -- Part (1): Unconditional min/max pure-Nat cutoffs
    intro q hq hqo t a b hF hB
    by_cases hord : a 0 ≤ a 1
    · have ⟨hq17, ha0, ha1⟩ := formal_neg_two_ordered_cutoffs_76 hq hqo hF hB hord
      refine ⟨hq17, by omega, by omega⟩
    · have hrot := formal_minus_rotMN_76 (by omega) hF 1
      have hB' : rotMN76 2 1 b 0 + rotMN76 2 1 b 1 ≤ 4 := by simp [rotMN76]; omega
      have hord' : rotMN76 2 1 a 0 ≤ rotMN76 2 1 a 1 := by simp [rotMN76]; omega
      have ⟨hq17, ha0, ha1⟩ := formal_neg_two_ordered_cutoffs_76 hq hqo hrot hB' hord'
      simp only [rotMN76, show (0 + 1) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide] at ha0 ha1
      refine ⟨hq17, by omega, by omega⟩
  · -- Part (3a): Complete genuine integer qx-1 2-circuit classification for b_0 + b_1 <= 4
    intro q hq hqo x a d hC hd0 hd1 hB
    have hlift := genuine_minus_to_formal_76 hq (by omega) hC (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> assumption)
    dsimp only at hlift
    have h6 := hformal6 q hq hqo _ a _ hlift.1 hB
    have hX0 := hlift.2 0 (by omega)
    have hX1 := hlift.2 1 (by omega)
    rcases h6 with ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩ |
                   ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩ |
                   ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩ |
                   ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩ |
                   ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩ |
                   ⟨hqe, hb0, hb1, ha0, ha1, ht0, ht1⟩
    · rw [ht0, hqe, ha0] at hX0; rw [ht1, hqe, ha1] at hX1
      exact Or.inl ⟨hqe, by omega, by omega, ha0, ha1, by omega, by omega⟩
    · rw [ht0, hqe, ha0] at hX0; rw [ht1, hqe, ha1] at hX1
      exact Or.inr (Or.inl ⟨hqe, by omega, by omega, ha0, ha1, by omega, by omega⟩)
    · rw [ht0, hqe, ha0] at hX0; rw [ht1, hqe, ha1] at hX1
      exact Or.inr (Or.inr (Or.inl ⟨hqe, by omega, by omega, ha0, ha1, by omega, by omega⟩))
    · rw [ht0, hqe, ha0] at hX0; omega
    · rw [ht0, hqe, ha0] at hX0; rw [ht1, hqe, ha1] at hX1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hqe, by omega, by omega, ha0, ha1, by omega, by omega⟩)))
    · rw [ht0, hqe, ha0] at hX0; rw [ht1, hqe, ha1] at hX1
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hqe, by omega, by omega, ha0, ha1, by omega, by omega⟩)))
  · -- Part (3b): Constructive genuine integer 3x-1 {17, 25, 37, 55, 41, 61, 91}
    refine ⟨fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl <;> (dsimp only [pairFn76]; decide),
            fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl <;> (dsimp only [pairFn76]; decide),
            fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl
                           · exact ⟨1, by dsimp only [pairFn76]; decide⟩
                           · exact ⟨5, by dsimp only [pairFn76]; decide⟩,
            fun j hj h => by have : j = 0 ∨ j = 1 := by omega
                             rcases this with rfl | rfl <;>
                               (rcases h with ⟨k, hk⟩; simp [pairFn76] at hk; omega)⟩
  · -- Part (3c): Constructive genuine integer 3x-1 {41, 61, 91, 17, 25, 37, 55} (cyclic shift)
    refine ⟨fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl <;> (dsimp only [pairFn76]; decide),
            fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl <;> (dsimp only [pairFn76]; decide),
            fun j hj => by have : j = 0 ∨ j = 1 := by omega
                           rcases this with rfl | rfl
                           · exact ⟨5, by dsimp only [pairFn76]; decide⟩
                           · exact ⟨1, by dsimp only [pairFn76]; decide⟩,
            fun j hj h => by have : j = 0 ∨ j = 1 := by omega
                             rcases this with rfl | rfl <;>
                               (rcases h with ⟨k, hk⟩; simp [pairFn76] at hk; omega)⟩

/-! ## §4. Flagship Public Theorem 4 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 4 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 76)**:
1. **Sharp Equal-Chain Congruence Attainments**: `3x - 1 {5, 7}` (`P = 5 = X`), `5x + 1 {1, 3}` (`7 · 3 = 21 = P`),
   `5x + 1 {13, 33, 83}` (`15 · 39 = 5 P = 585`, exact lower bound `39 = X`);
2. **Sharp `2`-Circuit & `3`-Circuit Reduction Controls**: `3x - 1 {17..91}` (`N_0 = D = 139`, `N_1 = 695 = 5 · 139`),
   `5x + 1 {17, 43, 27}` (`D = 3 ∣ (2^2 - 1)(5^1 - 2^1) = 9`), and `m = 3` equal-descent `gcd(M_0, M_1, M_2) = 1`
   non-symmetric witness `(q=3, b=2, a=(1, 2, 3))` vs symmetric `gcd > 1` witness `(q=3, b=2, a=(1, 1, 1))`;
3. **Sharp Pure-`ℕ` Negative `2`-Circuit Envelope Cutoffs**: `19 * 2^6 < 4 * 19^2` (vs `17`: `17 * 2^6 > 2 * 17^2`),
   `81 * 2^12 < 66 * 3^8`, `2^14 < 3^9`, `2^10 < 5^5`, `1167 * 2^18 < 3^18`, `1167 * 2^8 < 5^8`;
4. **Sharp Formal-vs-Integer Split on Negative `2`-Circuits (`b_0 + b_1 ≤ 4`)**:
   `q = 11` formal doubled `{t = 1}` has `X = 3` with `(11 - 2) = 9 ∤ 3` (rational `1/3`), whereas `q = 3` (`1 ∣ 17`),
   `q = 5` (`3 ∣ 3`), and `q = 9` (`7 ∣ 7`) all yield genuine integer cycles! -/
theorem wave76_mandatory_four_way_sharp_falsification :
    -- (1) Sharp Equal-Chain Congruence Attainments
    ((3 ^ 2 - 2 ^ 2) = 5 ∧ (2 ^ 1 - 1) * 5 % (3 ^ 2 - 2 ^ 2) = 0 ∧
     (5 ^ 2 - 2 ^ 2) = 21 ∧ (2 ^ 3 - 1) * 3 = 21 ∧
     (5 ^ 3 - 2 ^ 3) = 117 ∧ (2 ^ 4 - 1) * 39 = 5 * 117 ∧
     117 / Nat.gcd 117 (2 ^ 4 - 1) = 39) ∧
    -- (2) Sharp 2-Circuit & m=3 Equal-Descent Controls
    (3 ^ 7 - 2 ^ 11 = 139 ∧
     3 ^ 3 * (2 ^ 1 - 1) + 2 ^ (1 + 3) * (2 ^ 3 - 1) = 139 ∧
     3 ^ 4 * (2 ^ 3 - 1) + 2 ^ (3 + 4) * (2 ^ 1 - 1) = 5 * 139 ∧
     2 ^ 7 - 5 ^ 3 = 3 ∧ ((2 ^ 2 - 1) * (5 ^ 1 - 2 ^ 1)) % 3 = 0 ∧
     Nat.gcd (equalDescentM3_76 3 2 1 2 3)
       (Nat.gcd (equalDescentM3_76 3 2 2 3 1) (equalDescentM3_76 3 2 3 1 2)) = 1 ∧
     1 < Nat.gcd (equalDescentM3_76 3 2 1 1 1)
       (Nat.gcd (equalDescentM3_76 3 2 1 1 1) (equalDescentM3_76 3 2 1 1 1))) ∧
    -- (3) Sharp Pure-Nat Negative 2-Circuit Envelope Cutoffs
    (19 * 2 ^ 6 < 4 * 19 ^ 2 ∧ 2 ^ 6 + 15 * 17 > 17 ^ 2 ∧
     81 * 2 ^ 12 < 66 * 3 ^ 8 ∧ 2 ^ 14 < 3 ^ 9 ∧ 2 ^ 10 < 5 ^ 5 ∧
     1167 * 2 ^ 18 < 3 ^ 18 ∧ 1167 * 2 ^ 8 < 5 ^ 8) ∧
    -- (4) Sharp Formal-vs-Integer Split at q = 11 vs q = 3, 5, 9
    (3 % (11 - 2) ≠ 0 ∧ 17 % (3 - 2) = 0 ∧ 41 % (3 - 2) = 0 ∧
     3 % (5 - 2) = 0 ∧ 7 % (9 - 2) = 0 ∧
     3 / (5 - 2) = 1 ∧ 7 / (9 - 2) = 1) := by
  decide

end Collatz.UniversalEqualChainCongruenceDualSignStructuredTwoCircuitReductionsAndNegativeTwoCircuitClassification

end
