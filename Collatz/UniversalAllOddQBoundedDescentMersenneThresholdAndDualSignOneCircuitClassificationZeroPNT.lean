module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m` All-Odd-`q ≥ 3` Bounded-Descent Mersenne Threshold Theorem, `b_j ≤ 1, 2` Phase-Transition Atlas, Universal All-`b` Dual-Sign `A = 1` Uniqueness, & Complete Dual-Sign `1`-Circuit Classification for `1 ≤ b ≤ 6` (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes the complete Pillar 2 bounded-descent & `1`-circuit
classification architecture in **100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports**
(`Linarith` + `Ring`), **ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**,
**ZERO Baker/Rhin/PNT**, and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_all_m_all_odd_q_bounded_descent_mersenne_threshold_and_dual_sign_ceiling`)**:
   - **Universal ALL-`m` (`∀ m ≥ 1`, ZERO CAP!), ALL-Odd-`q` Super-Mersenne Kill**:
     For EVERY `B_max ≥ 1`, EVERY odd `q ≥ 2 ^ (B_max + 1) + 1` (indeed ANY `q ≥ 2 ^ (B_max + 1)`),
     and EVERY `m ≥ 1`: EVERY `q x + 1` circuit with `b_j = d_j - 1 ≤ B_max` (`∀ j < m`, ARBITRARY `a_j ≥ 1`!)
     is **100% EMPTY (`False`)**!
   - **Exact Sharp Mersenne Boundary `q = 2 ^ (B_max + 1) - 1` (`∀ B_max ≥ 1`)**:
     - Constructive universal fixed point `(x_j = 1, a_j = 1, d_j = B_max + 1, t_j = 2 ^ B_max - 1)` for EVERY `B_max ≥ 1, m ≥ 1`;
     - Exact ALL-`m` uniqueness on pure `(a_j = 1, b_j = B_max)` Mersenne circuits (`∀ j < m, x_j = 1`);
     - Exact `m = 1` uniqueness for **ARBITRARY `a_0 ≥ 1`** and `b_0 ≤ B_max` (`a_0 = 1 ∧ d_0 = B_max + 1 ∧ x_0 = 1`)!
   - **Exact Dual-Sign `q x - 1` Bounded-Ascent Kill & Fermat-Twin Boundary (`∀ A_max, B_min ≥ 1`)**:
     - Whenever `q ^ A_max ≤ 2 ^ (B_min + A_max)`, every `m`-wave `q x - 1` circuit with `a_j ≤ A_max` and
       `B_min ≤ d_j - 1` is **100% EMPTY (`False`)** (`3x - 1` has ZERO `a_j = 1` circuits ∀ `m ≥ 1` and
       ZERO `(a_j ≤ 2, b_j ≥ 2)` circuits ∀ `m ≥ 1`!);
     - Constructive universal Fermat-twin fixed point `q = 2 ^ (B_max + 1) + 1` (`x_j = 1, a_j = 1, d_j = B_max + 1`) ∀ `B_max ≥ 1, m ≥ 1`!

2. **Flagship Theorem 2 (`universal_all_m_b_le_one_and_b_le_two_all_odd_q_phase_transition_atlas`)**:
   - **Exact `b_j = 1` (`d_j = 2 ∀ j`, ALL `m ≥ 1`) Phase-Transition Atlas**:
     - ALL odd `q ≥ 5`: **100% EMPTY** (arbitrary `a_j ≥ 1`);
     - `q = 3` (`3x + 1`): `m = 1` uniquely `{1}` (arbitrary `a_0 ≥ 1`), ALL `m ≥ 1` with `a_j = 1` uniquely `{1}`,
       and ALL `m ≥ 1` with arbitrary `a_j ≥ 1` obey **`7 * ∑ a_j < 12 * m`** & **`2 * m < 7 * count(a_j = 1)`** (`> 28.57%`)!
   - **Exact `b_j ≤ 2` (`d_j ≤ 3 ∀ j`, ALL `m ≥ 1`) Phase-Transition Atlas**:
     - ALL odd `q ≥ 9`: **100% EMPTY** (arbitrary `a_j ≥ 1`);
     - `q = 7`: `m = 1` uniquely `{1}`, ALL `m ≥ 1` obey **`9 * ∑ a_j < 10 * m`** & **`8 * m < 9 * count(a_j = 1)`** (`> 88.88%`)!
     - `q = 5`: `m = 1` **100% EMPTY**, ALL `m ≥ 1` obey **`13 * ∑ a_j < 20 * m`** & **`6 * m < 13 * count(a_j = 1)`** (`> 46.15%`)!
     - `q = 3`: ALL `m ≥ 1` obey **`7 * ∑ a_j < 24 * m`**!

3. **Flagship Theorem 3 (`universal_all_b_dual_sign_one_wave_a_eq_one_mersenne_fermat_uniqueness`)**:
   - **Universal ALL-`b ≥ 1` (TO `+∞`!), ALL-ODD-`q ≥ 3` (TO `+∞`!) `1`-Wave `A = 1` Uniqueness** (5-line algebraic factorization):
     - Positive `q x + 1` (`m = 1, a_0 = 1, b := d_0 - 1 ≥ 1`) **IFF `q = 2 ^ (b + 1) - 1 ∧ x_0 = 1`**!
     - Negative `q x - 1` (`m = 1, a_0 = 1, b := d_0 - 1 ≥ 1`) **IFF `q = 2 ^ (b + 1) + 1 ∧ x_0 = 1`**!
   - Plus universal dual-sign `1`-wave Diophantine divisor envelopes `t_0 * |2^{b+A} - q^A| = 2^b - 1`!

4. **Flagship Theorem 4 (`universal_complete_dual_sign_one_wave_classification_b_le_six_all_odd_q_all_a`)**:
   - **COMPLETE, ZERO-CAP, ALL-ODD-`q ≥ 3`, ALL-`A ≥ 1`, ALL-`x ≥ 1` `1`-Wave Classification for ALL `1 ≤ b ≤ 6` (`2 ≤ d_0 ≤ 7`)**:
     - **Positive `q x + 1`**: EVERY solution is EITHER the universal Mersenne fixed point `(q = 2^{b+1} - 1, A = 1, x = 1)`
       OR one of **EXACTLY TWO** sporadic `5x + 1` cycles: **`(q = 5, b = 3, A = 2, x = 1)` (`{1, 3}`)** or
       **`(q = 5, b = 4, A = 3, x = 13)` (`{13, 33, 83}`)**! (All `8` constructively realized!)
     - **Negative `q x - 1`**: EVERY solution is EITHER the universal Fermat-twin fixed point `(q = 2^{b+1} + 1, A = 1, x = 1)`
       OR the **UNIQUE** sporadic `3x - 1` cycle **`(q = 3, b = 1, A = 2, x = 5)` (`{5, 7}`)**! (All `7` constructively realized!)

5. **Flagship Theorem 5 (`wave74_mandatory_four_way_sharp_falsification`, `decide`, `0` Axioms)**:
   - Pure-kernel `decide` (`0` axioms) verification of Mersenne/Fermat-twin boundary sharpness (`b = 1..6`),
     sharp falsifications on `3x - 1 {5, 7}`, `5x + 1 {1, 3}`, `5x + 1 {13, 33, 83}`, `5x - 1 {1}`,
     envelope cutoffs (`3^11 > 2^17 + 63`, `17^2 > 2^8`, `19^2 > 2^8 + 63`), and rational-slope bounds!
-/

@[expose] public section

namespace Collatz.UniversalAllOddQBoundedDescentMersenneThresholdAndDualSignOneCircuitClassification

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus74 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Heterogeneous `m`-wave `q x - c` circuit (`x_j` odd, `c < (q - 2) * x_j`, `a_j ≥ 1`, `d_j ≥ 1`, exact `a_j`). -/
def HetWaveCircuitMinus74 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Sum of `f j` over `0 ≤ j < m`. -/
def sumNat74 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => sumNat74 m f + f m

/-- Product of `f j` over `0 ≤ j < m`. -/
def prodNat74 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, f => prodNat74 m f * f m

/-- Count of indices `j < m` satisfying decidable predicate `p j`. -/
def countNat74 (m : ℕ) (p : ℕ → Bool) : ℕ :=
  sumNat74 m (fun j => if p j then 1 else 0)

private theorem q_sub_two_dvd_pow_sub_pow_74 {q : ℕ} (hq : 3 ≤ q) :
    ∀ n, (q - 2) ∣ (q ^ n - 2 ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hle : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
    have hle1 : 2 ^ (k + 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
    refine ⟨q * w + 2 ^ k, ?_⟩
    have h1 : (q - 2) * (q * w + 2 ^ k) = q * ((q - 2) * w) + (q - 2) * 2 ^ k := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib]
    have h2 : (q - 2) * 2 ^ k + 2 * 2 ^ k = q * 2 ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
    have h3 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h5 : q * 2 ^ k ≤ q * q ^ k := Nat.mul_le_mul_left q hle
    omega

private theorem reduced_step_plus_74 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitPlus74 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_74 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j =
      q ^ a j * ((q - 2) * x j + c) := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    rw [hsub] at hmul
    have hring : (q - 2) * (q ^ a j * x j) + c * q ^ a j = q ^ a j * ((q - 2) * x j + c) := by ring
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j := by rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) =
      q ^ a j * ((q - 2) * x j + c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j + c) := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem reduced_step_minus_74 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitMinus74 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_74 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    have hxge : c ≤ (q - 2) * x j := by omega
    have hsubx : q ^ a j * ((q - 2) * x j - c) = q ^ a j * ((q - 2) * x j) - q ^ a j * c :=
      Nat.mul_sub_left_distrib _ _ _
    have hcx : q ^ a j * c ≤ q ^ a j * ((q - 2) * x j) := Nat.mul_le_mul_left _ hxge
    rw [hsub] at hmul
    have hring1 : (q - 2) * (q ^ a j * x j) = q ^ a j * ((q - 2) * x j) := by ring
    have hring2 : c * q ^ a j = q ^ a j * c := by ring
    rw [hring1, hring2] at hmul
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m))) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c) =
      q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c)
        = q ^ a j * (2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) + c * 2 ^ a j := by ring
      _ = q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem t_plus_odd_74 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus74 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem t_minus_odd_74 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus74 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j - c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem sumNat74_add (m : ℕ) (f g : ℕ → ℕ) :
    sumNat74 m (fun j => f j + g j) = sumNat74 m f + sumNat74 m g := by
  induction m with
  | zero => rfl
  | succ k ih => unfold sumNat74; rw [ih]; ring

private theorem sumNat74_le_sumNat74 (m : ℕ) {f g : ℕ → ℕ} (h : ∀ j < m, f j ≤ g j) :
    sumNat74 m f ≤ sumNat74 m g := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih => unfold sumNat74; exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem sumNat74_const (m c : ℕ) : sumNat74 m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumNat74]
  | succ k ih => unfold sumNat74; rw [ih]; ring

private theorem sumNat74_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat74 m (fun j => f ((j + 1) % m)) = sumNat74 m f := by
  have hprefix : ∀ k, k < m → sumNat74 k (fun j => f ((j + 1) % m)) + f 0 = sumNat74 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [sumNat74]
    | succ r ih =>
      intro hr
      change (sumNat74 r (fun j => f ((j + 1) % m)) + f ((r + 1) % m)) + f 0 = sumNat74 (r + 1) f + f (r + 1)
      rw [Nat.mod_eq_of_lt hr]
      have hprev := ih (by omega); omega
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : sumNat74 m (fun j => f ((j + 1) % m)) =
      sumNat74 (m - 1) (fun j => f ((j + 1) % m)) + f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat74_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    prodNat74 m (fun j => f ((j + 1) % m)) = prodNat74 m f := by
  have hprefix : ∀ k, k < m → prodNat74 k (fun j => f ((j + 1) % m)) * f 0 = prodNat74 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [prodNat74]
    | succ r ih =>
      intro hr
      change (prodNat74 r (fun j => f ((j + 1) % m)) * f ((r + 1) % m)) * f 0 = prodNat74 (r + 1) f * f (r + 1)
      rw [Nat.mod_eq_of_lt hr]
      have hprev := ih (by omega)
      calc prodNat74 r (fun j => f ((j + 1) % m)) * f (r + 1) * f 0
          = (prodNat74 r (fun j => f ((j + 1) % m)) * f 0) * f (r + 1) := by ring
        _ = prodNat74 (r + 1) f * f (r + 1) := by rw [hprev]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : prodNat74 m (fun j => f ((j + 1) % m)) =
      prodNat74 (m - 1) (fun j => f ((j + 1) % m)) * f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat74_pos (m : ℕ) {f : ℕ → ℕ} (h : ∀ j < m, 1 ≤ f j) :
    1 ≤ prodNat74 m f := by
  induction m with
  | zero => simp [prodNat74]
  | succ k ih => unfold prodNat74; exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem prodNat74_pow (b m : ℕ) (f : ℕ → ℕ) :
    prodNat74 m (fun j => b ^ f j) = b ^ (sumNat74 m f) := by
  induction m with
  | zero => simp [prodNat74, sumNat74]
  | succ k ih => unfold prodNat74 sumNat74; rw [ih, pow_add]

private theorem prodNat74_mul (m : ℕ) (f g : ℕ → ℕ) :
    prodNat74 m (fun j => f j * g j) = prodNat74 m f * prodNat74 m g := by
  induction m with
  | zero => simp [prodNat74]
  | succ k ih => unfold prodNat74; rw [ih]; ring

private theorem prodNat74_lt_prodNat74 {m : ℕ} (hm : 1 ≤ m) {f g : ℕ → ℕ}
    (hf : ∀ j < m, 1 ≤ f j) (hlt : ∀ j < m, f j < g j) :
    prodNat74 m f < prodNat74 m g := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [prodNat74]; exact hlt 0 (by omega)
    · unfold prodNat74
      have h1 := ih (by omega) (fun j hj => hf j (by omega)) (fun j hj => hlt j (by omega))
      have h2 := hlt k (by omega)
      have hp1 : 1 ≤ prodNat74 k f := prodNat74_pos k (fun j hj => hf j (by omega))
      have hp2 : 1 ≤ f k := hf k (by omega)
      calc prodNat74 k f * f k < prodNat74 k g * f k := Nat.mul_lt_mul_of_pos_right h1 hp2
        _ < prodNat74 k g * g k := Nat.mul_lt_mul_of_pos_left h2 (by omega)

private theorem pow_strict_mono_74 {u v k : ℕ} (hk : 1 ≤ k) (huv : u < v) : u ^ k < v ^ k := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; rw [pow_one, pow_one]; exact huv
    · have h1 := ih (by omega)
      rw [pow_succ, pow_succ]
      calc u ^ r * u ≤ u ^ r * v := Nat.mul_le_mul_left _ (by omega)
        _ < v ^ r * v := Nat.mul_lt_mul_of_pos_right h1 (by omega)

private theorem linear_budget_plus_74 {q K B u v : ℕ} (hu : 1 ≤ u)
    (hlt : q ^ K < 2 ^ (B + K)) (hconv : 2 ^ v < q ^ u) :
    v * K < u * (B + K) := by
  have h1 : (2 ^ v) ^ K ≤ (q ^ u) ^ K := Nat.pow_le_pow_left (by omega) K
  have h2 : (q ^ K) ^ u < (2 ^ (B + K)) ^ u := pow_strict_mono_74 hu hlt
  have hr1 : (q ^ u) ^ K = (q ^ K) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hr2 : (2 ^ v) ^ K = 2 ^ (v * K) := by rw [← pow_mul]
  have hr3 : (2 ^ (B + K)) ^ u = 2 ^ (u * (B + K)) := by rw [← pow_mul, mul_comm]
  rw [hr1] at h1
  have h2lt : 2 ^ (v * K) < 2 ^ (u * (B + K)) := by rw [← hr2, ← hr3]; exact lt_of_le_of_lt h1 h2
  by_contra hge
  have hle : 2 ^ (u * (B + K)) ≤ 2 ^ (v * K) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem circuit_plus_exponent_ineq_74 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus74 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    q ^ (sumNat74 m a) < 2 ^ (sumNat74 m (fun j => d j - 1) + sumNat74 m a) := by
  set t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
  have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
    have hodd := t_plus_odd_74 hC hj; change t j % 2 = 1 at hodd; omega
  have hstep_lt : ∀ j < m, q ^ a j * t j < 2 ^ ((d j - 1) + a ((j + 1) % m)) * t ((j + 1) % m) := fun j hj => by
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 := reduced_step_plus_74 hq hm hC hj
    change 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j at hv2
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
    have h1 : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      calc 2 ^ ((d j - 1) + a nxt) * t nxt = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * ((q - 2) * x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * ((q - 2) * x nxt) + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    omega
  have hprod_lt := prodNat74_lt_prodNat74 hm
    (fun j hj => Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)) hstep_lt
  rw [prodNat74_mul, prodNat74_mul, prodNat74_pow, prodNat74_pow, prodNat74_shift hm t] at hprod_lt
  rw [sumNat74_add, sumNat74_shift hm a] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

private theorem circuit_minus_exponent_ineq_74 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus74 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    2 ^ (sumNat74 m (fun j => d j - 1) + sumNat74 m a) < q ^ (sumNat74 m a) := by
  set t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
  have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
    have hodd := t_minus_odd_74 hC hj; change t j % 2 = 1 at hodd; omega
  have hstep_lt : ∀ j < m, 2 ^ ((d j - 1) + a ((j + 1) % m)) * t ((j + 1) % m) < q ^ a j * t j := fun j hj => by
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hpar_n := hC.1 nxt hnxt
    have hv2 := reduced_step_minus_74 hq hm hC hj
    change 2 ^ (d j - 1) * ((q - 2) * x nxt) = q ^ a j * t j + 1 at hv2
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt - 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
    have h1 : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqx : (q - 2) * x nxt = 2 ^ a nxt * t nxt + 1 := by omega
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1) = q ^ a j * t j := by
      have hm2 : 2 ^ (d j - 1) * (2 ^ a nxt * t nxt + 1) =
          2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1) := by rw [pow_add]; ring
      rw [hqx, hm2] at hv2; omega
    omega
  have hprod_lt := prodNat74_lt_prodNat74 hm
    (fun j hj => Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos _ (Nat.mod_lt _ (by omega)))) hstep_lt
  rw [prodNat74_mul, prodNat74_mul, prodNat74_pow, prodNat74_pow, prodNat74_shift hm t] at hprod_lt
  rw [sumNat74_add, sumNat74_shift hm a] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

private theorem exists_max_lt_74 (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j0 < m, ∀ j < m, f j ≤ f j0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by omega, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact le_refl _
    · rcases ih (by omega) with ⟨j0, hj0, hmax⟩
      by_cases hle : f k ≤ f j0
      · exact ⟨j0, by omega, fun j hj => if hjk : j = k then by rw [hjk]; exact hle else hmax j (by omega)⟩
      · exact ⟨k, by omega, fun j hj => if hjk : j = k then by rw [hjk] else Nat.le_trans (hmax j (by omega)) (by omega)⟩

private theorem exists_pred_mod_74 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ i < m, (i + 1) % m = j := by
  by_cases hj0 : j = 0
  · refine ⟨m - 1, by omega, ?_⟩; rw [hj0, Nat.sub_add_cancel hm, Nat.mod_self]
  · refine ⟨j - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem count_a_eq_one_bound_74 (m : ℕ) (a : ℕ → ℕ) (ha1 : ∀ j < m, 1 ≤ a j) :
    2 * m ≤ sumNat74 m a + countNat74 m (fun j => a j == 1) := by
  unfold countNat74
  rw [← sumNat74_add]
  have hle : sumNat74 m (fun _ => 2) ≤ sumNat74 m (fun j => a j + if (a j == 1) = true then 1 else 0) := by
    apply sumNat74_le_sumNat74
    intro j hj
    have h1 := ha1 j hj
    by_cases he : a j = 1
    · simp [he]
    · simp [he]; omega
  rw [sumNat74_const, mul_comm] at hle; exact hle

/-! ## §1. Flagship Public Theorem 1: Universal ALL-`m` Bounded-Descent Mersenne Threshold & Dual-Sign Ceiling -/

/-- Constructive universal Mersenne fixed point (`q = 2 ^ (B + 1) - 1`, `x_j = 1, a_j = 1, d_j = B + 1`) ∀ `B ≥ 1, m ≥ 1`. -/
private theorem mersenne_fixed_point_plus_74 (B m : ℕ) (hB : 1 ≤ B) :
    HetWaveCircuitPlus74 (2 ^ (B + 1) - 1) 1 m (fun _ => 1) (fun _ => 1) (fun _ => B + 1) := by
  have h2B : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  have h2B_ge2 : 2 ≤ 2 ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have hq3 : 3 ≤ 2 ^ (B + 1) - 1 := by omega
  refine ⟨fun _ _ => by dsimp only; omega, fun _ _ => ?_, fun _ _ => ?_, fun _ _ h => ?_⟩
  · dsimp only
    rw [pow_one, pow_one, mul_one, mul_one, one_mul]
    have hsub : 1 + (B + 1) - 1 = B + 1 := by omega
    have hdiv : (2 ^ (B + 1) - 1 - 2) / (2 ^ (B + 1) - 1 - 2) = 1 := Nat.div_self (by omega)
    rw [hsub, hdiv]
    omega
  · dsimp only
    rw [pow_one, mul_one]
    refine ⟨2 ^ B - 1, ?_⟩; omega
  · dsimp only at h
    rcases h with ⟨k, hk⟩
    have h4 : 2 ^ (1 + 1) = 4 := by decide
    rw [h4, mul_one] at hk
    have h2B_ev : 2 ^ B = 2 * 2 ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega]
      rw [pow_succ]; ring
    omega

/-- Constructive universal Fermat-twin fixed point (`q = 2 ^ (B + 1) + 1`, `x_j = 1, a_j = 1, d_j = B + 1`) ∀ `B ≥ 1, m ≥ 1`. -/
private theorem fermat_twin_fixed_point_minus_74 (B m : ℕ) (hB : 1 ≤ B) :
    HetWaveCircuitMinus74 (2 ^ (B + 1) + 1) 1 m (fun _ => 1) (fun _ => 1) (fun _ => B + 1) := by
  have h2B : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  have h2B_ge2 : 2 ≤ 2 ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  refine ⟨fun _ _ => by dsimp only; omega, fun _ _ => ?_, fun _ _ => ?_, fun _ _ h => ?_⟩
  · dsimp only
    rw [pow_one, pow_one, mul_one, mul_one, one_mul]
    have hsub : 1 + (B + 1) - 1 = B + 1 := by omega
    have hdiv : (2 ^ (B + 1) + 1 - 2) / (2 ^ (B + 1) + 1 - 2) = 1 := Nat.div_self (by omega)
    rw [hsub, hdiv]
  · dsimp only
    rw [pow_one, mul_one]
    refine ⟨2 ^ B - 1, ?_⟩; omega
  · dsimp only at h
    rcases h with ⟨k, hk⟩
    have h4 : 2 ^ (1 + 1) = 4 := by decide
    rw [h4, mul_one] at hk
    have h2B_ev : 2 ^ B = 2 * 2 ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega]
      rw [pow_succ]; ring
    omega

/-- **Flagship Theorem 1 (Universal ALL-`m` All-Odd-`q ≥ 3` Bounded-Descent Mersenne Threshold & Dual-Sign Ceiling)**:
1. **Universal ALL-`m` Super-Mersenne Kill (`∀ B_max ≥ 1, ∀ q ≥ 2 ^ (B_max + 1), ∀ m ≥ 1`, ARBITRARY `a_j ≥ 1`!)**:
   Every `q x + 1` circuit with `2 ≤ d j` and `d j - 1 ≤ B_max` (`∀ j < m`) is **100% EMPTY (`False`)**!
2. **Exact Sharp Mersenne Boundary `q = 2 ^ (B_max + 1) - 1` (`∀ B_max ≥ 1, ∀ m ≥ 1`)**:
   - Constructive universal fixed point `(x_j = 1, a_j = 1, d_j = B_max + 1)`;
   - Exact ALL-`m` uniqueness on pure `(a_j = 1, d_j = B_max + 1)` Mersenne circuits (`∀ j < m, x_j = 1 ∧ t_j = 2 ^ B_max - 1`);
   - Exact `m = 1` uniqueness for **ARBITRARY `a_0 ≥ 1`** and `d_0 - 1 ≤ B_max`: **`a 0 = 1 ∧ d 0 = B_max + 1 ∧ x 0 = 1`**!
3. **Exact Dual-Sign `q x - 1` Bounded-Ascent Kill & Fermat-Twin Boundary (`∀ A_max, B_min ≥ 1`)**:
   - Whenever `q ^ A_max ≤ 2 ^ (B_min + A_max)`, every `q x - 1` circuit with `a_j ≤ A_max` and `B_min ≤ d_j - 1` is
     **100% EMPTY (`False`)** (`∀ m ≥ 1`);
   - Constructive universal Fermat-twin fixed point `q = 2 ^ (B_max + 1) + 1` (`x_j = 1, a_j = 1, d_j = B_max + 1`)! -/
theorem universal_all_m_all_odd_q_bounded_descent_mersenne_threshold_and_dual_sign_ceiling :
    -- (1) Universal ALL-m Super-Mersenne Kill (ZERO CAP on m, a_j, or x_j!)
    (∀ B_max q m, 1 ≤ B_max → 2 ^ (B_max + 1) ≤ q → 1 ≤ m →
      ∀ x a d, HetWaveCircuitPlus74 q 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ d j - 1 ≤ B_max) → False) ∧
    -- (2) Exact Sharp Mersenne Boundary q = 2^(B_max + 1) - 1 (Constructive + Pure All-m + Arbitrary-A 1-Wave!)
    ((∀ B_max m, 1 ≤ B_max →
        HetWaveCircuitPlus74 (2 ^ (B_max + 1) - 1) 1 m (fun _ => 1) (fun _ => 1) (fun _ => B_max + 1)) ∧
     (∀ B_max m, 1 ≤ B_max → 1 ≤ m → ∀ x a d,
        HetWaveCircuitPlus74 (2 ^ (B_max + 1) - 1) 1 m x a d →
        (∀ j < m, a j = 1 ∧ d j = B_max + 1) →
        ∀ j < m, x j = 1 ∧ (((2 ^ (B_max + 1) - 1 - 2) * x j + 1) / 2 ^ a j) = 2 ^ B_max - 1) ∧
     (∀ B_max, 1 ≤ B_max → ∀ x a d,
        HetWaveCircuitPlus74 (2 ^ (B_max + 1) - 1) 1 1 x a d →
        2 ≤ d 0 → d 0 - 1 ≤ B_max →
        a 0 = 1 ∧ d 0 = B_max + 1 ∧ x 0 = 1)) ∧
    -- (3) Exact Dual-Sign qx-1 Bounded-Ascent Kill & Fermat-Twin Fixed Point
    ((∀ A_max B_min q m, 1 ≤ A_max → 1 ≤ B_min → 3 ≤ q → 1 ≤ m →
        q ^ A_max ≤ 2 ^ (B_min + A_max) →
        ∀ x a d, HetWaveCircuitMinus74 q 1 m x a d →
          (∀ j < m, a j ≤ A_max ∧ B_min ≤ d j - 1) → False) ∧
     (∀ B_max m, 1 ≤ B_max →
        HetWaveCircuitMinus74 (2 ^ (B_max + 1) + 1) 1 m (fun _ => 1) (fun _ => 1) (fun _ => B_max + 1))) := by
  refine ⟨?_, ⟨mersenne_fixed_point_plus_74, ?_, ?_⟩, ⟨?_, fermat_twin_fixed_point_minus_74⟩⟩
  · -- Part (1): Super-Mersenne Complete Kill
    intro B_max q m hB hq hm x a d hC hbd
    have h2B_ge4 : 4 ≤ 2 ^ (B_max + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (B_max + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hq3 : 3 ≤ q := by omega
    have hineq := circuit_plus_exponent_ineq_74 hq3 hm hC (fun j hj => (hbd j hj).1)
    have hK_ge_m : m ≤ sumNat74 m a := by
      have h := sumNat74_le_sumNat74 m (f := fun _ => 1) (g := a) (fun j hj => (hC.1 j hj).2.2.1)
      rw [sumNat74_const, mul_one] at h; exact h
    have hB_le : sumNat74 m (fun j => d j - 1) ≤ B_max * m := by
      have h := sumNat74_le_sumNat74 m (f := fun j => d j - 1) (g := fun _ => B_max) (fun j hj => (hbd j hj).2)
      rw [sumNat74_const, mul_comm] at h; exact h
    have hB_le_K : sumNat74 m (fun j => d j - 1) ≤ B_max * sumNat74 m a :=
      Nat.le_trans hB_le (Nat.mul_le_mul_left B_max hK_ge_m)
    set K := sumNat74 m a
    have hexp_le : sumNat74 m (fun j => d j - 1) + K ≤ (B_max + 1) * K := by nlinarith
    have hpow1 : 2 ^ (sumNat74 m (fun j => d j - 1) + K) ≤ 2 ^ ((B_max + 1) * K) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have hpow2 : 2 ^ ((B_max + 1) * K) = (2 ^ (B_max + 1)) ^ K := by rw [pow_mul]
    have hpow3 : (2 ^ (B_max + 1)) ^ K ≤ q ^ K := Nat.pow_le_pow_left hq K
    omega
  · -- Part (2b): Pure (a_j = 1, d_j = B_max + 1) All-m Mersenne Uniqueness
    intro B_max m hB hm x a d hC hpure
    set q := 2 ^ (B_max + 1) - 1
    have h2B : 2 ^ (B_max + 1) = 2 * 2 ^ B_max := by rw [pow_succ]; ring
    have h2B_ge2 : 2 ≤ 2 ^ B_max := by
      have : 2 ^ 1 ≤ 2 ^ B_max := Nat.pow_le_pow_right (by omega) hB; omega
    have hq3 : 3 ≤ q := by omega
    set t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
    have hstep_t : ∀ j < m, 2 ^ (B_max + 1) * t ((j + 1) % m) = q * t j + (2 ^ B_max - 1) := by
      intro j hj
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hv2 := reduced_step_plus_74 hq3 hm hC hj
      change 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j at hv2
      have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
      rw [(hpure j hj).1, (hpure j hj).2, pow_one, show B_max + 1 - 1 = B_max by omega] at hv2
      rw [(hpure nxt hnxt).1, pow_one] at hmul_n
      calc 2 ^ (B_max + 1) * t nxt = 2 ^ B_max * (2 * t nxt) := by rw [h2B]; ring
        _ = 2 ^ B_max * ((q - 2) * x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ B_max * ((q - 2) * x nxt) + 1) + (2 ^ B_max - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = q * t j + (2 ^ B_max - 1) := by rw [hv2]
    rcases exists_max_lt_74 t hm with ⟨j0, hj0, hmax⟩
    rcases exists_pred_mod_74 hm hj0 with ⟨i0, hi0, hi0j0⟩
    have heq0 := hstep_t i0 hi0
    rw [hi0j0] at heq0
    have hle0 := hmax i0 hi0
    have hq_mul_le : q * t i0 ≤ q * t j0 := Nat.mul_le_mul_left q hle0
    have hsplit : 2 ^ (B_max + 1) * t j0 = q * t j0 + t j0 := by
      have : 2 ^ (B_max + 1) = q + 1 := by omega
      rw [this]; ring
    have htmax_le : t j0 ≤ 2 ^ B_max - 1 := by omega
    intro j hj
    have htj_le : t j ≤ 2 ^ B_max - 1 := Nat.le_trans (hmax j hj) htmax_le
    have hmul_j : 2 ^ a j * t j = (q - 2) * x j + 1 := Nat.mul_div_cancel' (hC.2.2.1 j hj)
    rw [(hpure j hj).1, pow_one] at hmul_j
    have hx_ge1 : 1 ≤ x j := (hC.1 j hj).1
    have hqx_ge : (q - 2) * 1 ≤ (q - 2) * x j := Nat.mul_le_mul_left _ hx_ge1
    have htj_ge : 2 ^ B_max - 1 ≤ t j := by omega
    have htj_eq : t j = 2 ^ B_max - 1 := by omega
    have hqx_eq : (q - 2) * x j = q - 2 := by omega
    have hq2_pos : 0 < q - 2 := by omega
    have hx1 : x j = 1 := by
      have : (q - 2) * x j = (q - 2) * 1 := by rw [mul_one]; exact hqx_eq
      exact Nat.eq_of_mul_eq_mul_left hq2_pos this
    exact ⟨hx1, htj_eq⟩
  · -- Part (2c): Arbitrary-A 1-Wave Mersenne Uniqueness
    intro B_max hB x a d hC hd2 hdB
    set q := 2 ^ (B_max + 1) - 1
    have h2B : 2 ^ (B_max + 1) = 2 * 2 ^ B_max := by rw [pow_succ]; ring
    have h2B_ge2 : 2 ≤ 2 ^ B_max := by
      have : 2 ^ 1 ≤ 2 ^ B_max := Nat.pow_le_pow_right (by omega) hB; omega
    have hq3 : 3 ≤ q := by omega
    have hineq := circuit_plus_exponent_ineq_74 hq3 (by omega) hC (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hd2)
    change q ^ (0 + a 0) < 2 ^ ((0 + (d 0 - 1)) + (0 + a 0)) at hineq
    simp only [zero_add] at hineq
    have ha1_ge : 1 ≤ a 0 := (hC.1 0 (by omega)).2.2.1
    have ha_eq1 : a 0 = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a 0 := by omega
      -- Prove `2 ^ (B_max + A) < q ^ A` for ALL `A ≥ 2`!
      have hgt : ∀ A, 2 ≤ A → 2 ^ (B_max + A) < q ^ A := fun A hA => by
        induction A with
        | zero => omega
        | succ r ih =>
          by_cases hr2 : r < 2
          · have hr1 : r = 1 := by omega
            subst hr1
            have hq2 : q ^ 2 = (2 ^ (B_max + 1) - 1) * (2 ^ (B_max + 1) - 1) := by rw [pow_two]
            have h2B2 : 2 ^ (B_max + (1 + 1)) = 2 * 2 ^ (B_max + 1) := by
              rw [show B_max + (1 + 1) = (B_max + 1) + 1 by omega, pow_succ]; ring
            have hge4 : 4 ≤ 2 ^ (B_max + 1) := by omega
            rw [h2B2]
            have hlin : 2 * 2 ^ (B_max + 1) < (2 ^ (B_max + 1) - 1) * (2 ^ (B_max + 1) - 1) := by
              set M := 2 ^ (B_max + 1)
              have hM : M = (M - 1) + 1 := by omega
              have hM1 : 3 ≤ M - 1 := by omega
              nlinarith
            simpa [pow_two, q] using hlin
          · have hprev := ih (by omega)
            rw [show B_max + (r + 1) = (B_max + r) + 1 by omega, pow_succ, pow_succ]
            have h3 : q ^ r * 2 < q ^ r * q := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
            have h2 : 2 ^ (B_max + r) * 2 < q ^ r * 2 := Nat.mul_lt_mul_of_pos_right hprev (by omega)
            omega
      have h1 := hgt (a 0) ha2
      have h2 : 2 ^ (d 0 - 1 + a 0) ≤ 2 ^ (B_max + a 0) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hd_eq : d 0 = B_max + 1 := by
      rw [ha_eq1, pow_one] at hineq
      by_contra hne
      have hle : d 0 - 1 + 1 ≤ B_max := by omega
      have hpow : 2 ^ (d 0 - 1 + 1) ≤ 2 ^ B_max := Nat.pow_le_pow_right (by omega) hle
      omega
    -- Now invoke the pure `(a = 1, d = B_max + 1)` equation directly at `m = 1`!
    set t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
    have hv2 := reduced_step_plus_74 hq3 (by omega) hC (by omega : 0 < 1)
    simp only [Nat.mod_one] at hv2
    change 2 ^ (d 0 - 1) * ((q - 2) * x 0) + 1 = q ^ a 0 * t0 at hv2
    have hmul0 : 2 ^ a 0 * t0 = (q - 2) * x 0 + 1 := Nat.mul_div_cancel' (hC.2.2.1 0 (by omega))
    rw [ha_eq1, hd_eq, pow_one, show B_max + 1 - 1 = B_max by omega] at hv2
    rw [ha_eq1, pow_one] at hmul0
    have hstep0 : 2 ^ (B_max + 1) * t0 = q * t0 + (2 ^ B_max - 1) := by
      calc 2 ^ (B_max + 1) * t0 = 2 ^ B_max * (2 * t0) := by rw [h2B]; ring
        _ = 2 ^ B_max * ((q - 2) * x 0 + 1) := by rw [hmul0]
        _ = (2 ^ B_max * ((q - 2) * x 0) + 1) + (2 ^ B_max - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = q * t0 + (2 ^ B_max - 1) := by rw [hv2]
    have hsplit : 2 ^ (B_max + 1) * t0 = q * t0 + t0 := by
      have : 2 ^ (B_max + 1) = q + 1 := by omega
      rw [this]; ring
    have ht0_eq : t0 = 2 ^ B_max - 1 := by omega
    have hqx : (q - 2) * x 0 = (q - 2) * 1 := by omega
    have hx1 : x 0 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2) hqx
    exact ⟨ha_eq1, hd_eq, hx1⟩
  · -- Part (3a): Dual-Sign qx-1 Bounded-Ascent Kill
    intro A_max B_min q m hA hB hq3 hm hthresh x a d hC hbd
    have hd2 : ∀ j < m, 2 ≤ d j := fun j hj => by have := (hbd j hj).2; omega
    have hineq := circuit_minus_exponent_ineq_74 hq3 hm hC hd2
    have hB_ge : B_min * m ≤ sumNat74 m (fun j => d j - 1) := by
      have h := sumNat74_le_sumNat74 m (f := fun _ => B_min) (g := fun j => d j - 1) (fun j hj => (hbd j hj).2)
      rw [sumNat74_const, mul_comm] at h; exact h
    have hK_le : sumNat74 m a ≤ A_max * m := by
      have h := sumNat74_le_sumNat74 m (f := a) (g := fun _ => A_max) (fun j hj => (hbd j hj).1)
      rw [sumNat74_const, mul_comm] at h; exact h
    set K := sumNat74 m a
    set B := sumNat74 m (fun j => d j - 1)
    -- `A_max * (B + K) ≥ B_min * K + A_max * K = (B_min + A_max) * K`, so `(2^(B+K))^A_max ≥ (2^(B_min+A_max))^K ≥ (q^A_max)^K = (q^K)^A_max`!
    have hexp_ge : (B_min + A_max) * K ≤ A_max * (B + K) := by
      have h1 : B_min * K ≤ B_min * (A_max * m) := Nat.mul_le_mul_left B_min hK_le
      have h2 : A_max * (B_min * m) ≤ A_max * B := Nat.mul_le_mul_left A_max hB_ge
      have h3 : B_min * (A_max * m) = A_max * (B_min * m) := by ring
      nlinarith
    have hpow1 : (q ^ K) ^ A_max ≤ (2 ^ (B_min + A_max)) ^ K := by
      have hr : (q ^ K) ^ A_max = (q ^ A_max) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hr]; exact Nat.pow_le_pow_left hthresh K
    have hpow2 : (2 ^ (B_min + A_max)) ^ K ≤ (2 ^ (B + K)) ^ A_max := by
      rw [← pow_mul, ← pow_mul]
      have : (B + K) * A_max = A_max * (B + K) := by ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) hexp_ge
    have hpow_lt : (2 ^ (B + K)) ^ A_max < (q ^ K) ^ A_max := pow_strict_mono_74 hA hineq
    omega

/-! ## §2. Flagship Public Theorem 2: Exact `b_j = 1` & `b_j ≤ 2` All-Odd-`q` Phase-Transition Atlas -/

/-- **Flagship Theorem 2 (Exact `b_j = 1` & `b_j ≤ 2` ALL-`m` All-Odd-`q` Phase-Transition Atlas)**:
1. **`b_j = 1` (`d_j = 2 ∀ j`, ALL `m ≥ 1`, ARBITRARY `a_j ≥ 1`)**:
   - ALL odd `q ≥ 5`: **100% EMPTY (`False`)**;
   - `q = 3`: `m = 1` uniquely `{1}`; ALL `m ≥ 1` with `a_j = 1` uniquely `{1}`;
     ALL `m ≥ 1` with arbitrary `a_j ≥ 1` obey `7 * ∑ a_j < 12 * m` & `2 * m < 7 * count(a_j = 1)`!
2. **`b_j ≤ 2` (`d_j ≤ 3 ∀ j`, ALL `m ≥ 1`, ARBITRARY `a_j ≥ 1`)**:
   - ALL odd `q ≥ 9`: **100% EMPTY (`False`)**;
   - `q = 7`: `m = 1` uniquely `{1}`; ALL `m ≥ 1` with `a_j = 1 ∧ d_j = 3` uniquely `{1}`;
     ALL `m ≥ 1` with arbitrary `a_j ≥ 1` obey `9 * ∑ a_j < 10 * m` & `8 * m < 9 * count(a_j = 1)`!
   - `q = 5`: `m = 1` **100% EMPTY (`False`)**; ALL `m ≥ 1` with arbitrary `a_j ≥ 1` obey
     `13 * ∑ a_j < 20 * m` & `6 * m < 13 * count(a_j = 1)`!
   - `q = 3`: ALL `m ≥ 1` with `d_j ≤ 3` obey `7 * ∑ a_j < 24 * m`! -/
theorem universal_all_m_b_le_one_and_b_le_two_all_odd_q_phase_transition_atlas :
    -- (1) Exact b_j = 1 (d_j = 2) ALL-m Phase-Transition Atlas
    ((∀ q m, 5 ≤ q → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 q 1 m x a d →
        (∀ j < m, d j = 2) → False) ∧
     (∀ x a d, HetWaveCircuitPlus74 3 1 1 x a d → d 0 = 2 → a 0 = 1 ∧ x 0 = 1) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 3 1 m x a d →
        (∀ j < m, a j = 1 ∧ d j = 2) → ∀ j < m, x j = 1) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 3 1 m x a d →
        (∀ j < m, d j = 2) →
        7 * sumNat74 m a < 12 * m ∧ 2 * m < 7 * countNat74 m (fun j => a j == 1))) ∧
    -- (2) Exact b_j <= 2 (d_j <= 3) ALL-m Phase-Transition Atlas
    ((∀ q m, 9 ≤ q → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 q 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ d j ≤ 3) → False) ∧
     (∀ x a d, HetWaveCircuitPlus74 7 1 1 x a d → 2 ≤ d 0 → d 0 ≤ 3 → a 0 = 1 ∧ d 0 = 3 ∧ x 0 = 1) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 7 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ d j ≤ 3) →
        9 * sumNat74 m a < 10 * m ∧ 8 * m < 9 * countNat74 m (fun j => a j == 1)) ∧
     (∀ x a d, HetWaveCircuitPlus74 5 1 1 x a d → 2 ≤ d 0 → d 0 ≤ 3 → False) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 5 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ d j ≤ 3) →
        13 * sumNat74 m a < 20 * m ∧ 6 * m < 13 * countNat74 m (fun j => a j == 1)) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus74 3 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ d j ≤ 3) →
        7 * sumNat74 m a < 24 * m)) := by
  have hT1 := universal_all_m_all_odd_q_bounded_descent_mersenne_threshold_and_dual_sign_ceiling
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- b_j = 1, q >= 5 EMPTY
    intro q m hq5 hm x a d hC hd2
    exact hT1.1 1 q m (by omega) (by omega) hm x a d hC (fun j hj => by have := hd2 j hj; omega)
  · -- b_0 = 1, q = 3, m = 1 uniquely {1}
    intro x a d hC hd2
    have h := hT1.2.1.2.2 1 (by omega) x a d hC (by omega) (by omega)
    exact ⟨h.1, h.2.2⟩
  · -- b_j = 1, a_j = 1, q = 3 uniquely {1}
    intro m hm x a d hC hp j hj
    exact (hT1.2.1.2.1 1 m (by omega) hm x a d hC hp j hj).1
  · -- b_j = 1, q = 3 arbitrary a_j
    intro m hm x a d hC hd2
    have hlin := linear_budget_plus_74 (u := 12) (v := 19) (by omega)
      (circuit_plus_exponent_ineq_74 (by omega) hm hC (fun j hj => by have := hd2 j hj; omega)) (by decide)
    have hB_le : sumNat74 m (fun j => d j - 1) ≤ m := by
      have h := sumNat74_le_sumNat74 m (f := fun j => d j - 1) (g := fun _ => 1) (fun j hj => by have := hd2 j hj; omega)
      rw [sumNat74_const, mul_one] at h; exact h
    have hcnt := count_a_eq_one_bound_74 m a (fun j hj => (hC.1 j hj).2.2.1)
    exact ⟨by omega, by omega⟩
  · -- b_j <= 2, q >= 9 EMPTY
    intro q m hq9 hm x a d hC hbd
    exact hT1.1 2 q m (by omega) (by omega) hm x a d hC (fun j hj => by have := hbd j hj; omega)
  · -- b_0 <= 2, q = 7, m = 1 uniquely {1}
    intro x a d hC hd2 hd3
    exact hT1.2.1.2.2 2 (by omega) x a d hC hd2 (by omega)
  · -- b_j <= 2, q = 7 arbitrary a_j
    intro m hm x a d hC hbd
    have hlin := linear_budget_plus_74 (u := 5) (v := 14) (by omega)
      (circuit_plus_exponent_ineq_74 (by omega) hm hC (fun j hj => (hbd j hj).1)) (by decide)
    have hB_le : sumNat74 m (fun j => d j - 1) ≤ 2 * m := by
      have h := sumNat74_le_sumNat74 m (f := fun j => d j - 1) (g := fun _ => 2) (fun j hj => by have := hbd j hj; omega)
      rw [sumNat74_const, mul_comm] at h; exact h
    have hcnt := count_a_eq_one_bound_74 m a (fun j hj => (hC.1 j hj).2.2.1)
    exact ⟨by omega, by omega⟩
  · -- b_0 <= 2, q = 5, m = 1 EMPTY
    intro x a d hC hd2 hd3
    have hineq := circuit_plus_exponent_ineq_74 (by omega) (by omega) hC (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hd2)
    change 5 ^ (0 + a 0) < 2 ^ ((0 + (d 0 - 1)) + (0 + a 0)) at hineq
    simp only [zero_add] at hineq
    have ha1 : 1 ≤ a 0 := (hC.1 0 (by omega)).2.2.1
    have ha_eq1 : a 0 = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a 0 := by omega
      have hgt : ∀ A, 2 ≤ A → 2 ^ (2 + A) < 5 ^ A := fun A hA => by
        induction A with
        | zero => omega
        | succ r ih =>
          by_cases hr2 : r < 2
          · have hr1 : r = 1 := by omega
            subst hr1
            decide
          · have hprev := ih (by omega)
            rw [show 2 + (r + 1) = (2 + r) + 1 by omega, pow_succ, pow_succ]
            have : 5 ^ r * 2 < 5 ^ r * 5 := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
            omega
      have h1 := hgt (a 0) ha2
      have h2 : 2 ^ (d 0 - 1 + a 0) ≤ 2 ^ (2 + a 0) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hd_eq3 : d 0 = 3 := by
      rw [ha_eq1, pow_one] at hineq
      by_contra hne
      have hd2' : d 0 = 2 := by omega
      rw [hd2'] at hineq
      omega
    -- Now `a 0 = 1, d 0 = 3`: `t0 * (2^3 - 5) = 2^2 - 1 ⇒ t0 = 1`, `3 * x 0 + 1 = 2 * 1 = 2`, impossible!
    set t0 := ((5 - 2) * x 0 + 1) / 2 ^ a 0
    have hv2 := reduced_step_plus_74 (by omega) (by omega) hC (by omega : 0 < 1)
    simp only [Nat.mod_one] at hv2
    change 2 ^ (d 0 - 1) * ((5 - 2) * x 0) + 1 = 5 ^ a 0 * t0 at hv2
    have hmul0 : 2 ^ a 0 * t0 = (5 - 2) * x 0 + 1 := Nat.mul_div_cancel' (hC.2.2.1 0 (by omega))
    rw [ha_eq1, hd_eq3] at hv2
    rw [ha_eq1] at hmul0
    omega
  · -- b_j <= 2, q = 5 arbitrary a_j
    intro m hm x a d hC hbd
    have hlin := linear_budget_plus_74 (u := 10) (v := 23) (by omega)
      (circuit_plus_exponent_ineq_74 (by omega) hm hC (fun j hj => (hbd j hj).1)) (by decide)
    have hB_le : sumNat74 m (fun j => d j - 1) ≤ 2 * m := by
      have h := sumNat74_le_sumNat74 m (f := fun j => d j - 1) (g := fun _ => 2) (fun j hj => by have := hbd j hj; omega)
      rw [sumNat74_const, mul_comm] at h; exact h
    have hcnt := count_a_eq_one_bound_74 m a (fun j hj => (hC.1 j hj).2.2.1)
    exact ⟨by omega, by omega⟩
  · -- b_j <= 2, q = 3 arbitrary a_j
    intro m hm x a d hC hbd
    have hlin := linear_budget_plus_74 (u := 12) (v := 19) (by omega)
      (circuit_plus_exponent_ineq_74 (by omega) hm hC (fun j hj => (hbd j hj).1)) (by decide)
    have hB_le : sumNat74 m (fun j => d j - 1) ≤ 2 * m := by
      have h := sumNat74_le_sumNat74 m (f := fun j => d j - 1) (g := fun _ => 2) (fun j hj => by have := hbd j hj; omega)
      rw [sumNat74_const, mul_comm] at h; exact h
    omega

/-! ## §3. Flagship Public Theorem 3: Universal ALL-`b ≥ 1` Dual-Sign `1`-Wave `A = 1` Mersenne/Fermat-Twin Uniqueness -/

private theorem one_wave_plus_envelope_74 {q : ℕ} (hq : 3 ≤ q) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus74 q 1 1 x a d) (hd2 : 2 ≤ d 0) :
    let b := d 0 - 1
    let A := a 0
    let t := ((q - 2) * x 0 + 1) / 2 ^ A
    1 ≤ b ∧ 1 ≤ A ∧ 1 ≤ t ∧ t % 2 = 1 ∧
    q ^ A < 2 ^ (b + A) ∧
    t * (2 ^ (b + A) - q ^ A) = 2 ^ b - 1 ∧
    2 ^ A * t = (q - 2) * x 0 + 1 := by
  intro b A t
  have hpar := hC.1 0 (by omega)
  have ht_odd : t % 2 = 1 := t_plus_odd_74 hC (by omega)
  have hv2 := reduced_step_plus_74 hq (by omega) hC (by omega : 0 < 1)
  simp only [Nat.mod_one] at hv2
  change 2 ^ b * ((q - 2) * x 0) + 1 = q ^ A * t at hv2
  have hmul : 2 ^ A * t = (q - 2) * x 0 + 1 := Nat.mul_div_cancel' (hC.2.2.1 0 (by omega))
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have hstep : 2 ^ (b + A) * t = q ^ A * t + (2 ^ b - 1) := by
    calc 2 ^ (b + A) * t = 2 ^ b * (2 ^ A * t) := by rw [pow_add]; ring
      _ = 2 ^ b * ((q - 2) * x 0 + 1) := by rw [hmul]
      _ = (2 ^ b * ((q - 2) * x 0) + 1) + (2 ^ b - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = q ^ A * t + (2 ^ b - 1) := by rw [hv2]
  have hlt : q ^ A < 2 ^ (b + A) := by
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
    by_contra hge
    have : 2 ^ (b + A) * t ≤ q ^ A * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hdiv : t * (2 ^ (b + A) - q ^ A) = 2 ^ b - 1 := by
    rw [Nat.mul_sub_left_distrib]
    have hl : t * 2 ^ (b + A) = 2 ^ (b + A) * t := by ring
    have hr : t * q ^ A = q ^ A * t := by ring
    omega
  have ht_ge1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0] at ht_odd; omega
    · exact hp
  exact ⟨by omega, hpar.2.2.1, ht_ge1, ht_odd, hlt, hdiv, hmul⟩

private theorem one_wave_minus_envelope_74 {q : ℕ} (hq : 3 ≤ q) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus74 q 1 1 x a d) (hd2 : 2 ≤ d 0) :
    let b := d 0 - 1
    let A := a 0
    let t := ((q - 2) * x 0 - 1) / 2 ^ A
    1 ≤ b ∧ 1 ≤ A ∧ 1 ≤ t ∧ t % 2 = 1 ∧
    2 ^ (b + A) < q ^ A ∧
    t * (q ^ A - 2 ^ (b + A)) = 2 ^ b - 1 ∧
    2 ^ A * t = (q - 2) * x 0 - 1 := by
  intro b A t
  have hpar := hC.1 0 (by omega)
  have ht_odd : t % 2 = 1 := t_minus_odd_74 hC (by omega)
  have hv2 := reduced_step_minus_74 hq (by omega) hC (by omega : 0 < 1)
  simp only [Nat.mod_one] at hv2
  change 2 ^ b * ((q - 2) * x 0) = q ^ A * t + 1 at hv2
  have hmul : 2 ^ A * t = (q - 2) * x 0 - 1 := Nat.mul_div_cancel' (hC.2.2.1 0 (by omega))
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have hqx : (q - 2) * x 0 = 2 ^ A * t + 1 := by omega
  have hstep : 2 ^ (b + A) * t + (2 ^ b - 1) = q ^ A * t := by
    have hm2 : 2 ^ b * (2 ^ A * t + 1) = 2 ^ (b + A) * t + 2 ^ b := by rw [pow_add]; ring
    rw [hqx, hm2] at hv2; omega
  have hlt : 2 ^ (b + A) < q ^ A := by
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
    by_contra hge
    have : q ^ A * t ≤ 2 ^ (b + A) * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hdiv : t * (q ^ A - 2 ^ (b + A)) = 2 ^ b - 1 := by
    rw [Nat.mul_sub_left_distrib]
    have hl : t * q ^ A = q ^ A * t := by ring
    have hr : t * 2 ^ (b + A) = 2 ^ (b + A) * t := by ring
    omega
  have ht_ge1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0] at ht_odd; omega
    · exact hp
  exact ⟨by omega, hpar.2.2.2.1, ht_ge1, ht_odd, hlt, hdiv, hmul⟩

/-- **Flagship Theorem 3 (Universal ALL-`b ≥ 1` Dual-Sign `1`-Wave `A = 1` Mersenne/Fermat-Twin Uniqueness & Envelopes)**:
For EVERY `b ≥ 1` (to `+∞`!) and EVERY odd `q ≥ 3` (to `+∞`!):
1. **Universal Dual-Sign `1`-Wave Diophantine Divisor Envelopes**:
   - Positive `1`-wave: `t_0 * (2 ^ (b + A) - q ^ A) = 2 ^ b - 1 ∧ q ^ A < 2 ^ (b + A) ∧ 2 ^ A * t_0 = (q - 2) * x_0 + 1`;
   - Negative `1`-wave: `t_0 * (q ^ A - 2 ^ (b + A)) = 2 ^ b - 1 ∧ 2 ^ (b + A) < q ^ A ∧ 2 ^ A * t_0 = (q - 2) * x_0 - 1`.
2. **Universal ALL-`b ≥ 1` Positive `A = 1` Uniqueness (5-Line Algebraic Factorization)**:
   Every `HetWaveCircuitPlus74 q 1 1 x a d` with `a 0 = 1` and `b := d 0 - 1 ≥ 1` forces
   **`q = 2 ^ (b + 1) - 1 ∧ x 0 = 1 ∧ t_0 = 2 ^ b - 1`**!
3. **Universal ALL-`b ≥ 1` Negative `A = 1` Uniqueness (5-Line Algebraic Factorization)**:
   Every `HetWaveCircuitMinus74 q 1 1 x a d` with `a 0 = 1` and `b := d 0 - 1 ≥ 1` forces
   **`q = 2 ^ (b + 1) + 1 ∧ x 0 = 1 ∧ t_0 = 2 ^ b - 1`**! -/
theorem universal_all_b_dual_sign_one_wave_a_eq_one_mersenne_fermat_uniqueness :
    -- (1) Universal Dual-Sign 1-Wave Diophantine Divisor Envelopes
    ((∀ q, 3 ≤ q → ∀ x a d, HetWaveCircuitPlus74 q 1 1 x a d → 2 ≤ d 0 →
        let b := d 0 - 1; let A := a 0; let t := ((q - 2) * x 0 + 1) / 2 ^ A
        q ^ A < 2 ^ (b + A) ∧ t * (2 ^ (b + A) - q ^ A) = 2 ^ b - 1 ∧ 2 ^ A * t = (q - 2) * x 0 + 1) ∧
     (∀ q, 3 ≤ q → ∀ x a d, HetWaveCircuitMinus74 q 1 1 x a d → 2 ≤ d 0 →
        let b := d 0 - 1; let A := a 0; let t := ((q - 2) * x 0 - 1) / 2 ^ A
        2 ^ (b + A) < q ^ A ∧ t * (q ^ A - 2 ^ (b + A)) = 2 ^ b - 1 ∧ 2 ^ A * t = (q - 2) * x 0 - 1)) ∧
    -- (2) Universal ALL-b >= 1 Positive A = 1 Uniqueness: ONLY Mersenne q = 2^(b+1) - 1, x_0 = 1!
    (∀ q, 3 ≤ q → q % 2 = 1 → ∀ x a d, HetWaveCircuitPlus74 q 1 1 x a d →
      2 ≤ d 0 → a 0 = 1 →
      let b := d 0 - 1
      q = 2 ^ (b + 1) - 1 ∧ x 0 = 1 ∧ ((q - 2) * x 0 + 1) / 2 = 2 ^ b - 1) ∧
    -- (3) Universal ALL-b >= 1 Negative A = 1 Uniqueness: ONLY Fermat-Twin q = 2^(b+1) + 1, x_0 = 1!
    (∀ q, 3 ≤ q → q % 2 = 1 → ∀ x a d, HetWaveCircuitMinus74 q 1 1 x a d →
      2 ≤ d 0 → a 0 = 1 →
      let b := d 0 - 1
      q = 2 ^ (b + 1) + 1 ∧ x 0 = 1 ∧ ((q - 2) * x 0 - 1) / 2 = 2 ^ b - 1) := by
  refine ⟨⟨fun q hq x a d hC hd2 => by
             have h := one_wave_plus_envelope_74 hq hC hd2; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
           fun q hq x a d hC hd2 => by
             have h := one_wave_minus_envelope_74 hq hC hd2; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩,
          ?_, ?_⟩
  · -- Part (2): Universal ALL-b Positive A = 1 Uniqueness
    intro q hq hqo x a d hC hd2 ha1 b
    have henv := one_wave_plus_envelope_74 hq hC hd2
    dsimp only at henv
    simp only [ha1, pow_one] at henv
    set t := ((q - 2) * x 0 + 1) / 2
    have hD_lt : q < 2 ^ (b + 1) := henv.2.2.2.2.1
    have hprod : t * (2 ^ (b + 1) - q) = 2 ^ b - 1 := henv.2.2.2.2.2.1
    have hmul : 2 * t = (q - 2) * x 0 + 1 := henv.2.2.2.2.2.2
    have h2B : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
    set D := 2 ^ (b + 1) - q
    have hD_ge1 : 1 ≤ D := by omega
    have h2t_ge : q - 1 ≤ 2 * t := by
      have hx1 : 1 ≤ x 0 := (hC.1 0 (by omega)).1
      have : (q - 2) * 1 ≤ (q - 2) * x 0 := Nat.mul_le_mul_left _ hx1
      omega
    have hD_eq1 : D = 1 := by
      by_contra hne
      have hD_ge2 : 2 ≤ D := by omega
      -- Multiply `q - 1 ≤ 2 * t` by `D`: `D * (q - 1) ≤ 2 * t * D = 2 ^ (b + 1) - 2 = q + D - 2`!
      -- Hence `(D - 1) * q ≤ 2 * D - 2 = 2 * (D - 1)`, forcing `q ≤ 2` — CONTRADICTION!
      have h1 : D * (q - 1) ≤ D * (2 * t) := Nat.mul_le_mul_left D h2t_ge
      have h2 : D * (2 * t) = 2 ^ (b + 1) - 2 := by
        calc D * (2 * t) = 2 * (t * D) := by ring
          _ = 2 * (2 ^ b - 1) := by rw [hprod]
          _ = 2 ^ (b + 1) - 2 := by omega
      have h3 : 2 ^ (b + 1) - 2 = q + D - 2 := by omega
      have h4 : D * (q - 1) + D = D * q := by
        calc D * (q - 1) + D = D * (q - 1) + D * 1 := by ring
          _ = D * ((q - 1) + 1) := by rw [← Nat.mul_add]
          _ = D * q := by rw [Nat.sub_add_cancel (by omega)]
      have h5 : (D - 1) * q + q = D * q := by
        calc (D - 1) * q + q = (D - 1) * q + 1 * q := by ring
          _ = (D - 1 + 1) * q := by rw [← Nat.add_mul]
          _ = D * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
      have h6 : 3 * (D - 1) ≤ (D - 1) * q := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (D - 1) hq
      omega
    have hq_eq : q = 2 ^ (b + 1) - 1 := by omega
    have ht_eq : t = 2 ^ b - 1 := by rw [hD_eq1, mul_one] at hprod; exact hprod
    have hqx : (q - 2) * x 0 = (q - 2) * 1 := by omega
    have hx1 : x 0 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2) hqx
    exact ⟨hq_eq, hx1, ht_eq⟩
  · -- Part (3): Universal ALL-b Negative A = 1 Uniqueness
    intro q hq hqo x a d hC hd2 ha1 b
    have henv := one_wave_minus_envelope_74 hq hC hd2
    dsimp only at henv
    simp only [ha1, pow_one] at henv
    set t := ((q - 2) * x 0 - 1) / 2
    have hD_gt : 2 ^ (b + 1) < q := henv.2.2.2.2.1
    have hprod : t * (q - 2 ^ (b + 1)) = 2 ^ b - 1 := henv.2.2.2.2.2.1
    have hmul : 2 * t = (q - 2) * x 0 - 1 := henv.2.2.2.2.2.2
    have h2B : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
    set D := q - 2 ^ (b + 1)
    have hD_ge1 : 1 ≤ D := by omega
    have h2t_ge : q - 3 ≤ 2 * t := by
      have hx1 : 1 ≤ x 0 := (hC.1 0 (by omega)).1
      have : (q - 2) * 1 ≤ (q - 2) * x 0 := Nat.mul_le_mul_left _ hx1
      omega
    have hD_eq1 : D = 1 := by
      by_contra hne
      have hD_ge2 : 2 ≤ D := by omega
      -- Multiply `2 ^ (b + 1) + D - 3 = q - 3 ≤ 2 * t` by `D`:
      -- `D * (2 ^ (b + 1) - 1) ≤ D * (q - 3) ≤ 2 * t * D = 2 ^ (b + 1) - 2`, IMPOSSIBLE since `D ≥ 2`!
      have hq3_ge : 2 ^ (b + 1) - 1 ≤ q - 3 := by omega
      have h1 : D * (2 ^ (b + 1) - 1) ≤ D * (2 * t) := Nat.mul_le_mul_left D (by omega)
      have h2 : D * (2 * t) = 2 ^ (b + 1) - 2 := by
        calc D * (2 * t) = 2 * (t * D) := by ring
          _ = 2 * (2 ^ b - 1) := by rw [hprod]
          _ = 2 ^ (b + 1) - 2 := by omega
      have h3 : 2 * (2 ^ (b + 1) - 1) ≤ D * (2 ^ (b + 1) - 1) := Nat.mul_le_mul_right _ hD_ge2
      omega
    have hq_eq : q = 2 ^ (b + 1) + 1 := by omega
    have ht_eq : t = 2 ^ b - 1 := by rw [hD_eq1, mul_one] at hprod; exact hprod
    have hqx : (q - 2) * x 0 = (q - 2) * 1 := by omega
    have hx1 : x 0 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2) hqx
    exact ⟨hq_eq, hx1, ht_eq⟩

/-! ## §4. Pure-Kernel `A ≥ 2` `b ≤ 6` Envelope Certs + Flagship Public Theorem 4 -/

/-- Decidable check for a single positive `1`-wave tuple `(b, A, q)` (`2 ≤ A ≤ 10`, `1 ≤ b ≤ 6`, `3 ≤ q ≤ 15`). -/
def checkSporadicPlusTuple74 (b A q : ℕ) : Bool :=
  if q ^ A < 2 ^ (b + A) then
    let D := 2 ^ (b + A) - q ^ A
    if (2 ^ b - 1) % D != 0 then true
    else
      let t := (2 ^ b - 1) / D
      if t % 2 == 0 then true
      else if (2 ^ A * t - 1) % (q - 2) != 0 then true
      else
        let x := (2 ^ A * t - 1) / (q - 2)
        if x == 0 || x % 2 == 0 then true
        else (q == 5 && b == 3 && A == 2) || (q == 5 && b == 4 && A == 3)
  else true

/-- Decidable check for a single negative `1`-wave tuple `(b, A, q)` (`2 ≤ A ≤ 10`, `1 ≤ b ≤ 6`, `3 ≤ q ≤ 17`). -/
def checkSporadicMinusTuple74 (b A q : ℕ) : Bool :=
  if 2 ^ (b + A) < q ^ A then
    let D := q ^ A - 2 ^ (b + A)
    if (2 ^ b - 1) % D != 0 then true
    else
      let t := (2 ^ b - 1) / D
      if t % 2 == 0 then true
      else if (2 ^ A * t + 1) % (q - 2) != 0 then true
      else
        let x := (2 ^ A * t + 1) / (q - 2)
        if x == 0 || x % 2 == 0 then true
        else (q == 3 && b == 1 && A == 2)
  else true

/-- Bounded universal verifier over `b ∈ [1, 6], A ∈ [2, 10], q ∈ {3, 5, ..., 17}` (only `432` tuples!). -/
def allRange74 (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p lo && allRange74 (lo + 1) n p

private theorem allRange74_sound :
    ∀ lo n p, allRange74 lo n p = true → ∀ v, lo ≤ v → v < lo + n → p v = true := by
  intro lo n p
  induction n generalizing lo with
  | zero => intro _ v h1 h2; omega
  | succ k ih =>
    intro h v h1 h2
    unfold allRange74 at h
    have hsplit : p lo = true ∧ allRange74 (lo + 1) k p = true := Bool.and_eq_true_iff.mp h
    by_cases hv : v = lo
    · subst hv; exact hsplit.1
    · exact ih (lo + 1) hsplit.2 v (by omega) (by omega)

private theorem sporadic_plus_b_le_6_cert_74 :
    allRange74 1 6 (fun b =>
      allRange74 2 9 (fun A =>
        allRange74 0 8 (fun i => checkSporadicPlusTuple74 b A (2 * i + 3)))) = true := by
  decide

private theorem sporadic_minus_b_le_6_cert_74 :
    allRange74 1 6 (fun b =>
      allRange74 2 9 (fun A =>
        allRange74 0 8 (fun i => checkSporadicMinusTuple74 b A (2 * i + 3)))) = true := by
  decide

private theorem three_pow_gt_two_pow_plus_63_74 :
    ∀ A, 11 ≤ A → 2 ^ (6 + A) + 63 < 3 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ r ih =>
    by_cases hr11 : r < 11
    · have hr10 : r = 10 := by omega
      subst hr10
      decide
    · have hprev := ih (by omega)
      rw [show 6 + (r + 1) = (6 + r) + 1 by omega, pow_succ, pow_succ]
      omega

private theorem nineteen_pow_gt_two_pow_plus_63_74 :
    ∀ A, 2 ≤ A → 2 ^ (6 + A) + 63 < 19 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r < 2
    · have hr1 : r = 1 := by omega
      subst hr1
      decide
    · have hprev := ih (by omega)
      rw [show 6 + (r + 1) = (6 + r) + 1 by omega, pow_succ, pow_succ]
      omega

/-! ### Flagship Public Theorem 4: Complete Dual-Sign `1`-Wave Classification for ALL `1 ≤ b ≤ 6` (ALL Odd `q ≥ 3`, ALL `A ≥ 1`, ALL `x ≥ 1`!) -/

/-- **Flagship Theorem 4 (COMPLETE Dual-Sign `1`-Wave Classification for `1 ≤ b ≤ 6` Across ALL Odd `q ≥ 3` & ALL `A ≥ 1`)**:
1. **Complete Positive `q x + 1` Classification (`∀ q odd ≥ 3, ∀ A ≥ 1, ∀ 2 ≤ d 0 ≤ 7`)**:
   EVERY `HetWaveCircuitPlus74 q 1 1 x a d` with `2 ≤ d 0 ≤ 7` satisfies:
   `(q = 2 ^ d 0 - 1 ∧ a 0 = 1 ∧ x 0 = 1) ∨ (q = 5 ∧ d 0 = 4 ∧ a 0 = 2 ∧ x 0 = 1) ∨ (q = 5 ∧ d 0 = 5 ∧ a 0 = 3 ∧ x 0 = 13)`!
   (All `8` solutions — `6` Mersenne fixed points + `5x + 1 {1, 3}` + `5x + 1 {13, 33, 83}` — are constructively realized!)
2. **Complete Negative `q x - 1` Classification (`∀ q odd ≥ 3, ∀ A ≥ 1, ∀ 2 ≤ d 0 ≤ 7`)**:
   EVERY `HetWaveCircuitMinus74 q 1 1 x a d` with `2 ≤ d 0 ≤ 7` satisfies:
   `(q = 2 ^ d 0 + 1 ∧ a 0 = 1 ∧ x 0 = 1) ∨ (q = 3 ∧ d 0 = 2 ∧ a 0 = 2 ∧ x 0 = 5)`!
   (All `7` solutions — `6` Fermat-twin fixed points + `3x - 1 {5, 7}` — are constructively realized!) -/
theorem universal_complete_dual_sign_one_wave_classification_b_le_six_all_odd_q_all_a :
    -- (1) Complete Positive qx+1 Classification (ALL odd q >= 3, ALL A >= 1, ALL 1 <= b <= 6)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ x a d, HetWaveCircuitPlus74 q 1 1 x a d →
        2 ≤ d 0 → d 0 ≤ 7 →
        (q = 2 ^ d 0 - 1 ∧ a 0 = 1 ∧ x 0 = 1) ∨
        (q = 5 ∧ d 0 = 4 ∧ a 0 = 2 ∧ x 0 = 1) ∨
        (q = 5 ∧ d 0 = 5 ∧ a 0 = 3 ∧ x 0 = 13)) ∧
     HetWaveCircuitPlus74 5 1 1 (fun _ => 1) (fun _ => 2) (fun _ => 4) ∧
     HetWaveCircuitPlus74 5 1 1 (fun _ => 13) (fun _ => 3) (fun _ => 5)) ∧
    -- (2) Complete Negative qx-1 Classification (ALL odd q >= 3, ALL A >= 1, ALL 1 <= b <= 6)
    ((∀ q, 3 ≤ q → q % 2 = 1 → ∀ x a d, HetWaveCircuitMinus74 q 1 1 x a d →
        2 ≤ d 0 → d 0 ≤ 7 →
        (q = 2 ^ d 0 + 1 ∧ a 0 = 1 ∧ x 0 = 1) ∨
        (q = 3 ∧ d 0 = 2 ∧ a 0 = 2 ∧ x 0 = 5)) ∧
     HetWaveCircuitMinus74 3 1 1 (fun _ => 5) (fun _ => 2) (fun _ => 2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part (1a): Complete Positive Classification for 1 <= b <= 6
    intro q hq hqo x a d hC hd2 hd7
    by_cases ha1 : a 0 = 1
    · have h := universal_all_b_dual_sign_one_wave_a_eq_one_mersenne_fermat_uniqueness.2.1 q hq hqo x a d hC hd2 ha1
      dsimp only at h
      have hsub : d 0 - 1 + 1 = d 0 := by omega
      rw [hsub] at h
      exact Or.inl ⟨h.1, ha1, h.2.1⟩
    · have henv := one_wave_plus_envelope_74 hq hC hd2
      dsimp only at henv
      set b := d 0 - 1
      set A := a 0
      set t := ((q - 2) * x 0 + 1) / 2 ^ A
      have hb_ge1 : 1 ≤ b := henv.1
      have hb_le6 : b ≤ 6 := by omega
      have hA_ge2 : 2 ≤ A := by have := henv.2.1; omega
      have hlt : q ^ A < 2 ^ (b + A) := henv.2.2.2.2.1
      have hprod : t * (2 ^ (b + A) - q ^ A) = 2 ^ b - 1 := henv.2.2.2.2.2.1
      have hmul : 2 ^ A * t = (q - 2) * x 0 + 1 := henv.2.2.2.2.2.2
      have hA_le10 : A ≤ 10 := by
        by_contra hgt
        have h1 := three_pow_gt_two_pow_plus_63_74 A (by omega)
        have h2 : 3 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq A
        have h3 : 2 ^ (b + A) ≤ 2 ^ (6 + A) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hq_le17 : q ≤ 17 := by
        by_contra hgt
        have hq19 : 19 ≤ q := by omega
        have h1 := nineteen_pow_gt_two_pow_plus_63_74 A hA_ge2
        have h2 : 19 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq19 A
        have h3 : 2 ^ (b + A) ≤ 2 ^ (6 + A) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      -- Apply the 432-tuple pure-kernel certificate!
      set qi := (q - 3) / 2
      have hqi_eq : 2 * qi + 3 = q := by omega
      have hchk1 := allRange74_sound 1 6 _ sporadic_plus_b_le_6_cert_74 b hb_ge1 (by omega)
      have hchk2 := allRange74_sound 2 9 _ hchk1 A hA_ge2 (by omega)
      have hchk3 := allRange74_sound 0 8 _ hchk2 qi (by omega) (by omega)
      rw [hqi_eq] at hchk3
      unfold checkSporadicPlusTuple74 at hchk3
      set D := 2 ^ (b + A) - q ^ A
      have hD_pos : 0 < D := by omega
      have hD_mod : (2 ^ b - 1) % D = 0 := by rw [← hprod, Nat.mul_mod_left]
      have ht_div : (2 ^ b - 1) / D = t := by rw [← hprod, Nat.mul_div_cancel _ hD_pos]
      have ht_odd : t % 2 = 1 := henv.2.2.2.1
      have hq2_pos : 0 < q - 2 := by omega
      have hnum_eq : 2 ^ A * t - 1 = (q - 2) * x 0 := by omega
      have hx_mod : (2 ^ A * t - 1) % (q - 2) = 0 := by rw [hnum_eq, Nat.mul_mod_right]
      have hx_div : (2 ^ A * t - 1) / (q - 2) = x 0 := by rw [hnum_eq, Nat.mul_div_right _ hq2_pos]
      have hx_pos : x 0 ≠ 0 := by have := (hC.1 0 (by omega)).1; omega
      have hx_odd : x 0 % 2 = 1 := (hC.1 0 (by omega)).2.1
      have hx_z : (x 0 == 0) = false := beq_false_of_ne hx_pos
      have hx_e : (x 0 % 2 == 0) = false := by rw [hx_odd]; decide
      have ht_e : (t % 2 == 0) = false := by rw [ht_odd]; decide
      simp only [hlt, hD_mod, bne_self_eq_false, ht_div, ht_e, hx_mod, hx_div, hx_z, hx_e,
                 Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk3
      have hdisj : ((q = 5 ∧ b = 3) ∧ A = 2) ∨ ((q = 5 ∧ b = 4) ∧ A = 3) := by
        simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hchk3
      rcases hdisj with ⟨⟨hq5, hb3⟩, hA2⟩ | ⟨⟨hq5, hb4⟩, hA3⟩
      · subst hq5
        have hD_val : D = 7 := by dsimp only [D]; rw [hb3, hA2]; decide
        rw [hD_val, hb3] at hprod
        rw [hA2] at hmul
        have ht1 : t = 1 := by omega
        have hx1 : x 0 = 1 := by omega
        exact Or.inr (Or.inl ⟨rfl, by omega, hA2, hx1⟩)
      · subst hq5
        have hD_val : D = 3 := by dsimp only [D]; rw [hb4, hA3]; decide
        rw [hD_val, hb4] at hprod
        rw [hA3] at hmul
        have ht5 : t = 5 := by omega
        have hx13 : x 0 = 13 := by omega
        exact Or.inr (Or.inr ⟨rfl, by omega, hA3, hx13⟩)
  · -- Part (1b): Constructive 5x+1 {1, 3}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨1, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega
  · -- Part (1c): Constructive 5x+1 {13, 33, 83}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨5, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega
  · -- Part (2a): Complete Negative Classification for 1 <= b <= 6
    intro q hq hqo x a d hC hd2 hd7
    by_cases ha1 : a 0 = 1
    · have h := universal_all_b_dual_sign_one_wave_a_eq_one_mersenne_fermat_uniqueness.2.2 q hq hqo x a d hC hd2 ha1
      dsimp only at h
      have hsub : d 0 - 1 + 1 = d 0 := by omega
      rw [hsub] at h
      exact Or.inl ⟨h.1, ha1, h.2.1⟩
    · have henv := one_wave_minus_envelope_74 hq hC hd2
      dsimp only at henv
      set b := d 0 - 1
      set A := a 0
      set t := ((q - 2) * x 0 - 1) / 2 ^ A
      have hb_ge1 : 1 ≤ b := henv.1
      have hb_le6 : b ≤ 6 := by omega
      have hA_ge2 : 2 ≤ A := by have := henv.2.1; omega
      have hlt : 2 ^ (b + A) < q ^ A := henv.2.2.2.2.1
      have hprod : t * (q ^ A - 2 ^ (b + A)) = 2 ^ b - 1 := henv.2.2.2.2.2.1
      have hmul : 2 ^ A * t = (q - 2) * x 0 - 1 := henv.2.2.2.2.2.2
      have hD_le : q ^ A - 2 ^ (b + A) ≤ 2 ^ b - 1 := by
        have ht1 : 1 ≤ t := henv.2.2.1
        have : 1 * (q ^ A - 2 ^ (b + A)) ≤ t * (q ^ A - 2 ^ (b + A)) := Nat.mul_le_mul_right _ ht1
        omega
      have h2b_le64 : 2 ^ b ≤ 64 := by
        have : 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hb_le6; omega
      have hA_le10 : A ≤ 10 := by
        by_contra hgt
        have h1 := three_pow_gt_two_pow_plus_63_74 A (by omega)
        have h2 : 3 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq A
        have h3 : 2 ^ (b + A) ≤ 2 ^ (6 + A) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hq_le17 : q ≤ 17 := by
        by_contra hgt
        have hq19 : 19 ≤ q := by omega
        have h1 := nineteen_pow_gt_two_pow_plus_63_74 A hA_ge2
        have h2 : 19 ^ A ≤ q ^ A := Nat.pow_le_pow_left hq19 A
        have h3 : 2 ^ (b + A) ≤ 2 ^ (6 + A) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      set qi := (q - 3) / 2
      have hqi_eq : 2 * qi + 3 = q := by omega
      have hchk1 := allRange74_sound 1 6 _ sporadic_minus_b_le_6_cert_74 b hb_ge1 (by omega)
      have hchk2 := allRange74_sound 2 9 _ hchk1 A hA_ge2 (by omega)
      have hchk3 := allRange74_sound 0 8 _ hchk2 qi (by omega) (by omega)
      rw [hqi_eq] at hchk3
      unfold checkSporadicMinusTuple74 at hchk3
      set D := q ^ A - 2 ^ (b + A)
      have hD_pos : 0 < D := by omega
      have hD_mod : (2 ^ b - 1) % D = 0 := by rw [← hprod, Nat.mul_mod_left]
      have ht_div : (2 ^ b - 1) / D = t := by rw [← hprod, Nat.mul_div_cancel _ hD_pos]
      have ht_odd : t % 2 = 1 := henv.2.2.2.1
      have hq2_pos : 0 < q - 2 := by omega
      have hnum_eq : 2 ^ A * t + 1 = (q - 2) * x 0 := by have := (hC.1 0 (by omega)).2.2.1; omega
      have hx_mod : (2 ^ A * t + 1) % (q - 2) = 0 := by rw [hnum_eq, Nat.mul_mod_right]
      have hx_div : (2 ^ A * t + 1) / (q - 2) = x 0 := by rw [hnum_eq, Nat.mul_div_right _ hq2_pos]
      have hx_pos : x 0 ≠ 0 := by have := (hC.1 0 (by omega)).1; omega
      have hx_odd : x 0 % 2 = 1 := (hC.1 0 (by omega)).2.1
      have hx_z : (x 0 == 0) = false := beq_false_of_ne hx_pos
      have hx_e : (x 0 % 2 == 0) = false := by rw [hx_odd]; decide
      have ht_e : (t % 2 == 0) = false := by rw [ht_odd]; decide
      simp only [hlt, hD_mod, bne_self_eq_false, ht_div, ht_e, hx_mod, hx_div, hx_z, hx_e,
                 Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk3
      have hconj : (q = 3 ∧ b = 1) ∧ A = 2 := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using hchk3
      rcases hconj with ⟨⟨hq3, hb1⟩, hA2⟩
      subst hq3
      have hD_val : D = 1 := by dsimp only [D]; rw [hb1, hA2]; decide
      rw [hD_val, hb1] at hprod
      rw [hA2] at hmul
      have ht1 : t = 1 := by omega
      have hx5 : x 0 = 5 := by omega
      exact Or.inr ⟨rfl, by omega, hA2, hx5⟩
  · -- Part (2b): Constructive 3x-1 {5, 7}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨1, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega

/-! ## §5. Flagship Public Theorem 5 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 5 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 74)**:
1. **Sharpness of Mersenne (`2^{b+1} - 1`) & Fermat-Twin (`2^{b+1} + 1`) Boundaries Across `b = 1..6`**;
2. **Sharp Sporadic `A ≥ 2` Witnesses Breaking `A = 1` Uniqueness When `A` Is Unrestricted**:
   - Positive `5x + 1 {1, 3}` (`b = 3, A = 2, D = 7, t = 1, x = 1`) & `5x + 1 {13, 33, 83}` (`b = 4, A = 3, D = 3, t = 5, x = 13`);
   - Negative `3x - 1 {5, 7}` (`b = 1, A = 2, D = 1, t = 1, x = 5`, breaking `b = 1` uniqueness on `3x - 1`!);
3. **Sharp Falsification of `3x - 1` `a_j = 1` Emptiness on `5x - 1 {1}`** (`a = 1, b = 1`, `5^1 > 2^2` vs `3^1 < 2^2`!);
4. **Exact Envelope Cutoffs (`3^11 > 2^17 + 63`, `19^2 > 2^8 + 63`) & Rational-Slope Inequalities (`2^19 < 3^12`, `2^23 < 5^10`, `2^14 < 7^5`)**! -/
theorem wave74_mandatory_four_way_sharp_falsification :
    -- (1) Mersenne & Fermat-Twin Exact Boundary Values Across b = 1..6
    ((2 ^ 2 - 1 = 3 ∧ 2 ^ 3 - 1 = 7 ∧ 2 ^ 4 - 1 = 15 ∧ 2 ^ 5 - 1 = 31 ∧ 2 ^ 6 - 1 = 63 ∧ 2 ^ 7 - 1 = 127) ∧
     (2 ^ 2 + 1 = 5 ∧ 2 ^ 3 + 1 = 9 ∧ 2 ^ 4 + 1 = 17 ∧ 2 ^ 5 + 1 = 33 ∧ 2 ^ 6 + 1 = 65 ∧ 2 ^ 7 + 1 = 129)) ∧
    -- (2) Sharp Sporadic A >= 2 1-Wave Witnesses (5x+1 {1,3}, 5x+1 {13,33,83}, 3x-1 {5,7})
    ((2 ^ 5 - 5 ^ 2 = 7 ∧ 1 * 7 = 2 ^ 3 - 1 ∧ 3 * 1 + 1 = 2 ^ 2 * 1) ∧
     (2 ^ 7 - 5 ^ 3 = 3 ∧ 5 * 3 = 2 ^ 4 - 1 ∧ 3 * 13 + 1 = 2 ^ 3 * 5) ∧
     (3 ^ 2 - 2 ^ 3 = 1 ∧ 1 * 1 = 2 ^ 1 - 1 ∧ 1 * 5 - 1 = 2 ^ 2 * 1)) ∧
    -- (3) Sharp Dual-Sign Threshold Flip on a_j = 1 (3x-1 EMPTY vs 5x-1 {1})
    (3 ^ 1 ≤ 2 ^ (1 + 1) ∧ 2 ^ (1 + 1) < 5 ^ 1 ∧ 5 ^ 1 - 2 ^ 2 = 1 ∧ 3 * 1 - 1 = 2 ^ 1 * 1) ∧
    -- (4) Exact b <= 6 Envelope Cutoffs & Rational-Slope Inequalities
    (2 ^ 17 + 63 < 3 ^ 11 ∧ 2 ^ 8 + 63 < 19 ^ 2 ∧
     2 ^ 19 < 3 ^ 12 ∧ 2 ^ 23 < 5 ^ 10 ∧ 2 ^ 14 < 7 ^ 5) := by
  decide

end Collatz.UniversalAllOddQBoundedDescentMersenneThresholdAndDualSignOneCircuitClassification

end
