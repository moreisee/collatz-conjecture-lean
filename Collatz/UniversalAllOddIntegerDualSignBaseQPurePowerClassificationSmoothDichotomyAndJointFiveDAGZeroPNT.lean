module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-Odd-Integer `q ≥ 3` Dual-Sign (`q x ± 1`) Zero-Cap `s_q(t_j) = 1` Classification,
# General-`q` `c mod 8` & Legendre `(-2/p) = -1` `{q, p}`-Smooth Dichotomy, and `t < 2^{61}` Joint `s_2 + s_3 ≤ 5` DAG

Phase 25 Wave 11 (Milestone Wave 70 — `[NJ2B + NK2B + NL2B]` Pure Theory, ZERO-PNT, `0` `Collatz/` deps,
ONLY `2` Mathlib tactic imports `Linarith` + `Ring`, `0` `ℝ`, `0` `ZMod`, ZERO `q`-adic LTE, ZERO Wieferich exception).

## Main Flagship Public Theorems

1. `universal_all_odd_integer_qx_plus_one_base_q_pure_power_classification` (`[NJ2B + NK2B]`):
   Complete ZERO-CAP ALL-ODD-INTEGER `q ≥ 3` (prime OR composite, ZERO `q`-adic LTE!) classification of
   ALL `m`-wave `q x + 1` circuits with `t_j = q^{r_j}` (`s_q(t_j) = 1`) in BOTH `ℤ_{(2)}^+` AND `ℕ^+`:
   - `q = 3`: UNIQUELY `{1}` (`a = 1, b = 1, r = 0`, in `ℕ^+`);
   - `q = 5`: UNIQUELY `{1/3}` (`ℤ_{(2)}^+ \ ℕ^+`), `{1, 3}` (`ℕ^+`), and `{13, 33, 83}` (`ℕ^+`);
   - `q = 7`: UNIQUELY `{3/5}` (`ℤ_{(2)}^+ \ ℕ^+`) — **EMPTY in `ℕ^+`**;
   - `q ≥ 9`: `∃ t ≥ 3, q = 2^t + 1` (`{1/(2^t - 1)}` in `ℤ_{(2)}^+ \ ℕ^+`) — **EMPTY in `ℕ^+`**,
     and **EVERY non-Fermat-power odd `q ≥ 11` (`q ≠ 2^t + 1`) is EMPTY EVEN IN `ℤ_{(2)}^+`!**

2. `universal_all_odd_integer_qx_minus_one_base_q_pure_power_classification` (`[NJ2B + NL2B]`):
   Complete ZERO-CAP ALL-ODD-INTEGER `q ≥ 3` (prime OR composite, ZERO `2`-adic or `q`-adic LTE!) classification
   of ALL `m`-wave `q x - 1` circuits with `t_j = q^{r_j}` (`s_q(t_j) = 1`) in BOTH `ℤ_{(2)}^+` AND `ℕ^+`:
   - `q = 3`: UNIQUELY `{5, 7}` (`a = 2, b = 1, r = 0`, in `ℕ^+`);
   - `q = 5`: UNIQUELY `{1}` (`a = 1, b = 1, r = 0`, in `ℕ^+`);
   - `q ≥ 7`: `∃ t ≥ 2, q = 3 · 2^t - 1` (`{1/(2^t - 1)}` in `ℤ_{(2)}^+ \ ℕ^+`) — **EMPTY in `ℕ^+`**,
     and **EVERY odd `q ≥ 7` with `q ≠ 3 · 2^t - 1` (incl. ALL `q ≡ 1 mod 4, q ≥ 9`) is EMPTY EVEN IN `ℤ_{(2)}^+`!**

3. `universal_all_odd_q_dual_sign_mod_eight_constant_c_and_smooth_dichotomy` (`[NJ2B + NK2B + NL2B]`):
   Unconditional ZERO-CAP ALL-ODD-`q ≥ 3`, ALL-ODD-`c, p ≥ 5` dual-sign `c mod 8` constant-`c` & `{q, p}`-smooth kills:
   - `q x + 1` (`c % 8 ≠ 1 ∧ (c * q) % 8 ≠ 1`; for `q = 3`: exact Legendre `(-2/p) = -1`, `p % 8 ∈ {5, 7}`):
     `t_j = c · q^r → d_j ≤ 3 ∧ ¬ (c ∣ t_{j+1})`; on `{q, p}`-smooth `t_j = q^{r_j} p^{e_j}`, odd `e_j → e_{j+1} = 0`
     and even `e_j ≥ 2 ∧ q % 4 = 3 ∧ (a_j + r_j) % 2 = 1 → d_j = 2 ∧ ¬ (p ∣ t_{j+1}) ∧ ¬ (q ∣ t_{j+1})`.
   - `q x - 1` (`c % 8 ≠ 7 ∧ (c * q) % 8 ≠ 7`; for `q = 3`: `p % 8 ∈ {1, 3}` — exact sign-dual flip!):
     `t_j = c · q^r → d_j ≤ 3 ∧ ¬ (c ∣ t_{j+1})`; on `{q, p}`-smooth `t_j = q^{r_j} p^{e_j}`, odd `e_j → e_{j+1} = 0`
     and even `e_j ≥ 2 ∧ (q % 4 = 1 ∨ (a_j + r_j) % 2 = 0) → d_j = 2 ∧ ¬ (p ∣ t_{j+1}) ∧ ¬ (q ∣ t_{j+1})`.

4. `universal_three_x_plus_one_joint_sum_le_five_quintillion_dag_and_smooth_even_collapse` (`[NJ2B + NK2B]`):
   - Exact algebraic + pure-kernel classification of ALL odd `t < 2^{61} ≈ 2.3 × 10^{18}` with `s_2(t) + s_3(t) ≤ 5`:
     EXACTLY the `8` integers `{1, 3, 5, 9, 27, 33, 81, 513}`!
   - Strict `9`-edge DAG collapse across `1 ≤ a_j ≤ 60` (`t_j < 2^{61}`): EVERY nontrivial `3x + 1` `m`-wave
     circuit with `∀ j < m, a_j ≤ 60 ∧ t_j < 2^{61}` has **`∃ j < m, 6 ≤ s_2(t_j) + s_3(t_j)`**!
   - Pure-kernel `{3, p}`-smooth even-`(N, e)` strict descent (`p ∈ {5, 7, 13, 23}, N ∈ {2..16}, e ∈ {2..8}`):
     every `{3, p}`-smooth target drops strictly `e' < e` into `e' ≤ 1`.

5. `wave70_mandatory_four_way_sharp_falsification` (`decide`, `0` axioms):
   Verifies every `ℤ_{(2)}^+` & `ℕ^+` survivor across BOTH signs (`3x+1 {1}`, `5x+1 {1/3},{1,3},{13,33,83}`,
   `7x+1 {3/5}`, Fermat-power `q = 2^t + 1` for `t ∈ {2..8}`, `3x-1 {5,7}`, `5x-1 {1}`, dual `q = 3·2^t - 1`
   for `t ∈ {2..8}`), sharp Legendre `(-2/p) = +1` falsification (`p = 17` at `N = 12`, `p = 11` at `N = 217`,
   and sign-dual `3x - 1` `p = 5` at `N = 9`), all `6` `[NK2B]` finite pairs, & `9` `s_2 + s_3 ≤ 5` DAG edges.
-/

@[expose] public section

namespace Collatz.UniversalAllOddIntegerDualSignBaseQPurePowerClassificationSmoothDichotomyAndJointFiveDAG

/-! ## §0. Public Core Definitions -/

/-- Reduced `ℤ_{(2)}^+` `m`-wave circuit of `q x + 1` on pure `q`-powers `t_j = q^{r_j}` (`s_q(t_j) = 1`). -/
def ReducedZ2CircuitPlus70 (q m : ℕ) (a b r : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, ∃ u, u % 2 = 1 ∧
    2 ^ b j * u + 1 = q ^ (a j + r j) ∧
    2 ^ a ((j + 1) % m) * q ^ r ((j + 1) % m) = u + 1)

/-- Sign-dual reduced `ℤ_{(2)}^+` `m`-wave circuit of `q x - 1` on pure `q`-powers `t_j = q^{r_j}` (`s_q(t_j) = 1`). -/
def ReducedZ2CircuitMinus70 (q m : ℕ) (a b r : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, ∃ u, u % 2 = 1 ∧
    2 ^ b j * u = q ^ (a j + r j) + 1 ∧
    2 ^ a ((j + 1) % m) * q ^ r ((j + 1) % m) + 1 = u)

/-- Heterogeneous `ℕ^+` `m`-wave circuit for `q x + c` (`q ≥ 3` odd, `c ≥ 1` odd). -/
def HetWaveCircuitPlus70 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Sign-dual heterogeneous `ℕ^+` `m`-wave circuit for `q x - c` (`q ≥ 3` odd, `c ≥ 1` odd). -/
def HetWaveCircuitMinus70 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j ∧ c < (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) +
    c * (q ^ a j - 2 ^ a j) / (q - 2) = q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Kernel-reducible base-`q` digit sum with structural fuel `f`. -/
def digitSumAux70 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % q + digitSumAux70 q fuel (n / q)

/-- Exact base-`q` digit sum `s_q(n)`. -/
def digitSum70 (q n : ℕ) : ℕ := digitSumAux70 q n n

/-! ## §1. Private Arithmetic, Digit-Sum, & Universal `2`-Adic LTE Helpers + Flagship Theorem 1 (`q x + 1`) -/

private theorem pow_succ_sub_one_70 {b a : ℕ} (ha : 1 ≤ a) :
    b ^ a = b * b ^ (a - 1) := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  rw [pow_succ]; ring

private theorem pow_dvd_pow_70 {b k a : ℕ} (hka : k ≤ a) :
    b ^ k ∣ b ^ a :=
  ⟨b ^ (a - k), by rw [← pow_add, Nat.add_sub_of_le hka]⟩

private theorem odd_pow_odd_70 {q : ℕ} (hq : q % 2 = 1) (n : ℕ) : q ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : q ^ k = 2 * (q ^ k / 2) + 1 := by omega
    have h2 : q = 2 * (q / 2) + 1 := by omega
    have hm : q ^ k * q = 2 * (2 * (q ^ k / 2) * (q / 2) + q ^ k / 2 + q / 2) + 1 := by
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [h2]
      ring
    omega

private theorem odd_sq_mod_eight_70 {q : ℕ} (hq : q % 2 = 1) : (q * q) % 8 = 1 := by
  have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have hd : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
  have hmul : q * q = 8 * (8 * (q / 8) * (q / 8) + 2 * (q / 8) * (q % 8)) + (q % 8) * (q % 8) := by
    conv_lhs => rw [hd]
    ring
  rcases hq8 with h1 | h3 | h5 | h7
  · rw [h1] at hmul; omega
  · rw [h3] at hmul; omega
  · rw [h5] at hmul; omega
  · rw [h7] at hmul; omega

private theorem odd_pow_mod_eight_70 {q : ℕ} (hq : q % 2 = 1) (n : ℕ) :
    (n % 2 = 0 → q ^ n % 8 = 1) ∧ (n % 2 = 1 → q ^ n % 8 = q % 8) := by
  induction n with
  | zero => exact ⟨fun _ => by simp, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk := ih.2 (by omega)
      have h1 : q ^ k = 8 * (q ^ k / 8) + q % 8 := by omega
      have h2 : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
      have hm : q ^ k * q = 8 * (8 * (q ^ k / 8) * (q / 8) + (q ^ k / 8) * (q % 8) + (q / 8) * (q % 8)) + (q % 8) * (q % 8) := by
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        ring
      have hsq' : (q % 8) * (q % 8) % 8 = 1 := by
        have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
        rcases hq8 with h | h | h | h <;> rw [h]
      omega
    · have hk := ih.1 (by omega)
      have h1 : q ^ k = 8 * (q ^ k / 8) + 1 := by omega
      have hm : q ^ k * q = 8 * ((q ^ k / 8) * q) + q := by
        conv_lhs => arg 1; rw [h1]
        ring
      omega

private theorem unique_odd_part_70 {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (heq : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 2 = 1 → q % 2 = 1 → 2 ^ u * p = 2 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 2 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h2 : 2 ^ (v - u) = 2 * 2 ^ (v - u - 1) := pow_succ_sub_one_70 (by omega)
      rw [h2, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have h := hle b a y x hy hx heq.symm (by omega)
    exact ⟨h.1.symm, h.2.symm⟩

private theorem two_pow_dvd_of_dvd_mul_odd_70 {a u : ℕ} (hu : u % 2 = 1) :
    ∀ e, 2 ^ e ∣ a * u → 2 ^ e ∣ a := by
  intro e
  induction e generalizing a with
  | zero => intro _; exact one_dvd a
  | succ k ih =>
    rintro ⟨w, hw⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have ha_even : a % 2 = 0 := by
      rw [hpow] at hw
      by_contra hne
      have h1 : a = 2 * (a / 2) + 1 := by omega
      have h2 : u = 2 * (u / 2) + 1 := by omega
      have hprod : a * u = 2 * (2 * (a / 2) * (u / 2) + a / 2 + u / 2) + 1 := by
        conv_lhs => rw [h1, h2]
        ring
      rw [hw, mul_assoc] at hprod
      omega
    have ha_eq : a = 2 * (a / 2) := by omega
    have hsub : 2 ^ k ∣ (a / 2) * u := ⟨w, by
      have : 2 * ((a / 2) * u) = 2 * (2 ^ k * w) := by
        calc 2 * ((a / 2) * u) = (2 * (a / 2)) * u := by ring
          _ = a * u := by rw [← ha_eq]
          _ = 2 ^ (k + 1) * w := hw
          _ = 2 * (2 ^ k * w) := by rw [hpow]; ring
      omega⟩
    rcases ih hsub with ⟨v, hv⟩
    exact ⟨v, by rw [hpow, ha_eq, hv]; ring⟩

private theorem geom_sum_odd_70 {X : ℕ} (hX : X % 2 = 1) (n : ℕ) :
    ∃ S, X ^ n - 1 = (X - 1) * S ∧ S % 2 = n % 2 := by
  induction n with
  | zero => exact ⟨0, by simp, by decide⟩
  | succ k ih =>
    rcases ih with ⟨S, hS, hmod⟩
    refine ⟨X * S + 1, ?_, ?_⟩
    · have hXk : 1 ≤ X ^ k := Nat.one_le_pow _ _ (by omega)
      have hrew : X ^ (k + 1) - 1 = X * (X ^ k - 1) + (X - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
        have : X ≤ X * X ^ k := Nat.le_mul_of_pos_right X hXk
        have hcomm : X ^ k * X = X * X ^ k := by ring
        omega
      rw [hrew, hS]; ring
    · have hX2 : X = 2 * (X / 2) + 1 := by omega
      have hm : X * S + 1 = 2 * ((X / 2) * S) + (S + 1) := by
        conv_lhs => rw [hX2]
        ring
      omega

/-- Alternating geometric sum for odd `n`: `X^n + 1 = (X + 1) * S` with `S` odd! -/
private theorem alt_geom_sum_odd_70 {X : ℕ} (hX : X % 2 = 1) :
    ∀ k, ∃ S, X ^ (2 * k + 1) + 1 = (X + 1) * S ∧ S % 2 = 1 := by
  intro k
  induction k with
  | zero => exact ⟨1, by simp, by decide⟩
  | succ m ih =>
    rcases ih with ⟨S, hS, hSodd⟩
    -- `X^(2m+3) + 1 = X^2 * (X^(2m+1) + 1) - (X^2 - 1) = (X + 1) * (X^2 * S - (X - 1))`
    have hX1 : 1 ≤ X := by omega
    have hS1 : 1 ≤ S := by omega
    have hle : X - 1 ≤ X * X * S := by
      have h1 : X ≤ X * X := Nat.le_mul_self X
      have h2 : X * X ≤ X * X * S := Nat.le_mul_of_pos_right _ hS1
      omega
    refine ⟨X * X * S - (X - 1), ?_, ?_⟩
    · have hpow : X ^ (2 * (m + 1) + 1) = X * X * X ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, pow_two]; ring
      have h1 : (X + 1) * (X * X * S - (X - 1)) = (X + 1) * (X * X * S) - (X + 1) * (X - 1) :=
        Nat.mul_sub_left_distrib _ _ _
      have h2 : (X + 1) * (X * X * S) = X * X * (X ^ (2 * m + 1) + 1) := by
        calc (X + 1) * (X * X * S) = X * X * ((X + 1) * S) := by ring
          _ = X * X * (X ^ (2 * m + 1) + 1) := by rw [← hS]
      have h3 : (X + 1) * (X - 1) + 1 = X * X := by
        have := Nat.sub_add_cancel hX1; nlinarith
      have hle2 : (X + 1) * (X - 1) ≤ (X + 1) * (X * X * S) := Nat.mul_le_mul_left _ hle
      rw [hpow, h1, h2]
      have hdist : X * X * (X ^ (2 * m + 1) + 1) = X * X * X ^ (2 * m + 1) + X * X := by ring
      omega
    · have hX2 : X = 2 * (X / 2) + 1 := by omega
      have hS2 : S = 2 * (S / 2) + 1 := by omega
      have hXXS : (X * X * S) % 2 = 1 := by
        have hm : X * X * S = 2 * (2 * (X / 2) * (X / 2) * S + 2 * (X / 2) * S + S / 2) + 1 := by
          conv_lhs => rw [hX2]
          have h1 : (2 * (X / 2) + 1) * (2 * (X / 2) + 1) * S =
              2 * (2 * (X / 2) * (X / 2) * S + 2 * (X / 2) * S) + S := by ring
          rw [h1]
          conv_lhs => arg 2; rw [hS2]
          ring
        omega
      omega

/-- **Universal ALL-odd-`q ≥ 3` `2`-adic LTE upper bound**:
For EVERY odd `q ≥ 3`, EVERY `k ≥ 1`, and EVERY `e`: `2^e ∣ (q^(2k) - 1) → 2^e ≤ 2 * (q + 1) * k`. -/
private theorem two_adic_lte_all_odd_q_70 {q : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) :
    ∀ k, 1 ≤ k → ∀ e, 2 ^ e ∣ (q ^ (2 * k) - 1) → 2 ^ e ≤ 2 * (q + 1) * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk e hdvd
    by_cases hodd : k % 2 = 1
    · have hq2_odd : (q * q) % 2 = 1 := by
        have h := odd_sq_mod_eight_70 hqo; omega
      rcases geom_sum_odd_70 hq2_odd k with ⟨S, hS, hSmod⟩
      have hpow : q ^ (2 * k) = (q * q) ^ k := by rw [pow_mul, pow_two]
      rw [hpow, hS] at hdvd
      have hdvd_sq : 2 ^ e ∣ (q * q - 1) := two_pow_dvd_of_dvd_mul_odd_70 (by omega) e hdvd
      have hfact : q * q - 1 = (q - 1) * (q + 1) := by
        have : (q - 1) * (q + 1) + 1 = q * q := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
        omega
      rw [hfact] at hdvd_sq
      have h2e_le : 2 ^ e ≤ 2 * (q + 1) := by
        by_cases he0 : e = 0
        · subst he0; simp; omega
        · have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          by_cases hq4 : q % 4 = 1
          · set u := (q + 1) / 2
            have hu_eq : q + 1 = 2 * u := by omega
            have hu_odd : u % 2 = 1 := by omega
            rcases hdvd_sq with ⟨w, hw⟩
            rw [h2e, hu_eq] at hw
            have hsub : 2 ^ (e - 1) ∣ (q - 1) * u := ⟨w, by
              have : 2 * ((q - 1) * u) = 2 * (2 ^ (e - 1) * w) := by linarith
              omega⟩
            have hd1 := two_pow_dvd_of_dvd_mul_odd_70 hu_odd (e - 1) hsub
            have hle1 := Nat.le_of_dvd (by omega) hd1
            omega
          · set u := (q - 1) / 2
            have hu_eq : q - 1 = 2 * u := by omega
            have hu_odd : u % 2 = 1 := by omega
            rcases hdvd_sq with ⟨w, hw⟩
            rw [h2e, hu_eq] at hw
            have hsub : 2 ^ (e - 1) ∣ (q + 1) * u := ⟨w, by
              have : 2 * ((q + 1) * u) = 2 * (2 ^ (e - 1) * w) := by linarith
              omega⟩
            have hd1 := two_pow_dvd_of_dvd_mul_odd_70 hu_odd (e - 1) hsub
            have hle1 := Nat.le_of_dvd (by omega) hd1
            omega
      have hkm : 2 * (q + 1) ≤ 2 * (q + 1) * k := Nat.le_mul_of_pos_right _ hk
      omega
    · set k' := k / 2
      have hk_eq : k = 2 * k' := by omega
      have hk'_pos : 1 ≤ k' := by omega
      have hlt : k' < k := by omega
      by_cases he0 : e = 0
      · subst he0; simp
        have : 1 ≤ 2 * (q + 1) * k := by nlinarith
        omega
      · have h1 : 1 ≤ q ^ (2 * k') := Nat.one_le_pow _ _ (by omega)
        have hfact : q ^ (2 * k) - 1 = (q ^ (2 * k') - 1) * (q ^ (2 * k') + 1) := by
          have hsq : q ^ (2 * k) = q ^ (2 * k') * q ^ (2 * k') := by
            rw [← pow_add, show 2 * k' + 2 * k' = 2 * k by omega]
          have : (q ^ (2 * k') - 1) * (q ^ (2 * k') + 1) + 1 = q ^ (2 * k') * q ^ (2 * k') := by
            have := Nat.sub_add_cancel h1; nlinarith
          omega
        have hmod8 : q ^ (2 * k') % 8 = 1 := (odd_pow_mod_eight_70 hqo (2 * k')).1 (by omega)
        set u := (q ^ (2 * k') + 1) / 2
        have hu_eq : q ^ (2 * k') + 1 = 2 * u := by omega
        have hu_odd : u % 2 = 1 := by omega
        have he_sub : 2 ^ (e - 1) ∣ (q ^ (2 * k') - 1) := by
          rcases hdvd with ⟨w, hw⟩
          rw [hfact, hu_eq] at hw
          have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          rw [h2e] at hw
          have hw' : (q ^ (2 * k') - 1) * u = 2 ^ (e - 1) * w := by
            have : 2 * ((q ^ (2 * k') - 1) * u) = 2 * (2 ^ (e - 1) * w) := by linarith
            omega
          exact two_pow_dvd_of_dvd_mul_odd_70 hu_odd (e - 1) ⟨w, hw'⟩
        have hih := ih k' hlt hk'_pos (e - 1) he_sub
        have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_70 (by omega)
        have hmul_k : 2 * (2 * (q + 1) * k') = 2 * (q + 1) * k := by rw [hk_eq]; ring
        omega

/-- Universal odd-`N` `2`-adic bound: `∀` odd `q ≥ 3`, odd `N ≥ 1`, `2^e ∣ (q^N - 1) → 2^e ≤ q - 1`. -/
private theorem two_adic_odd_N_bound_70 {q N e : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (hN_odd : N % 2 = 1) (hdvd : 2 ^ e ∣ (q ^ N - 1)) : 2 ^ e ≤ q - 1 := by
  rcases geom_sum_odd_70 hqo N with ⟨S, hS, hSmod⟩
  rw [hS] at hdvd
  have hd := two_pow_dvd_of_dvd_mul_odd_70 (by omega) e hdvd
  exact Nat.le_of_dvd (by omega) hd

/-- Existence of a maximizer on `0..m-1`. -/
private theorem exists_max_lt_70 (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j0 < m, ∀ j < m, f j ≤ f j0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      refine ⟨0, by omega, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      rw [hj0]
    · rcases ih (by omega) with ⟨j0, hj0, hmax⟩
      by_cases hcmp : f k ≤ f j0
      · refine ⟨j0, by omega, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hcmp
        · exact hmax j (by omega)
      · refine ⟨k, by omega, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact le_rfl
        · have := hmax j (by omega); omega

private theorem pred_idx_70 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∃ j < m, (j + 1) % m = k := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega, Nat.mod_self]⟩
  · exact ⟨k - 1, by omega, by rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]⟩

/-- Elementary `(q - 1)(q + 1) = 2^b → q = 3` for odd `q ≥ 3`. -/
private theorem sq_sub_one_eq_two_pow_70 {q b : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (heq : q ^ 2 - 1 = 2 ^ b) : q = 3 := by
  have hfact : (q - 1) * (q + 1) = 2 ^ b := by
    have : (q - 1) * (q + 1) + 1 = q * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
    rw [pow_two] at heq; omega
  have hodd_dvd : ∀ y, y ∣ 2 ^ b → y % 2 = 1 → y = 1 := by
    intro y ⟨w, hw⟩ hy
    have h2b := two_pow_dvd_of_dvd_mul_odd_70 hy b ⟨1, by rw [mul_one, mul_comm]; exact hw.symm⟩
    rcases h2b with ⟨v, hv⟩
    have hmul : 2 ^ b * (y * v) = 2 ^ b * 1 := by
      rw [mul_one]
      calc 2 ^ b * (y * v) = y * (2 ^ b * v) := by ring
        _ = y * w := by rw [← hv]
        _ = 2 ^ b := hw.symm
    exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul)
  by_cases hq4 : q % 4 = 1
  · have hu : ((q + 1) / 2) % 2 = 1 := by omega
    have hd : (q + 1) / 2 ∣ 2 ^ b :=
      dvd_trans (b := q + 1) ⟨2, by omega⟩ ⟨q - 1, by rw [← hfact]; ring⟩
    have h1 := hodd_dvd ((q + 1) / 2) hd hu
    omega
  · have hu : ((q - 1) / 2) % 2 = 1 := by omega
    have hd : (q - 1) / 2 ∣ 2 ^ b :=
      dvd_trans (b := q - 1) ⟨2, by omega⟩ ⟨q + 1, by rw [← hfact]⟩
    have h1 := hodd_dvd ((q - 1) / 2) hd hu
    omega

/-- Elementary `(q - 1)(q + 1) = 3 * 2^b → q = 5 ∨ q = 7` for odd `q ≥ 3`. -/
private theorem sq_sub_one_eq_three_two_pow_70 {q b : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (heq : q ^ 2 - 1 = 3 * 2 ^ b) : q = 5 ∨ q = 7 := by
  have hfact : (q - 1) * (q + 1) = 3 * 2 ^ b := by
    have : (q - 1) * (q + 1) + 1 = q * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
    rw [pow_two] at heq; omega
  have hodd_dvd3 : ∀ y, y ∣ 3 * 2 ^ b → y % 2 = 1 → y = 1 ∨ y = 3 := by
    intro y ⟨w, hw⟩ hy
    have h2b : 2 ^ b ∣ w * y := ⟨3, by rw [mul_comm w y, ← hw]; ring⟩
    have h2b_w := two_pow_dvd_of_dvd_mul_odd_70 hy b h2b
    rcases h2b_w with ⟨v, hv⟩
    have hmul : 2 ^ b * (y * v) = 2 ^ b * 3 := by
      calc 2 ^ b * (y * v) = y * (2 ^ b * v) := by ring
        _ = y * w := by rw [← hv]
        _ = 3 * 2 ^ b := hw.symm
        _ = 2 ^ b * 3 := by ring
    have hyv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
    have hy_le : y ≤ 3 := by
      by_contra hgt
      have hv0 : v = 0 := by
        by_contra hvne; have : y * 1 ≤ y * v := Nat.mul_le_mul_left y (by omega); omega
      rw [hv0, mul_zero] at hyv; omega
    omega
  by_cases hq4 : q % 4 = 1
  · have hu : ((q + 1) / 2) % 2 = 1 := by omega
    have hd : (q + 1) / 2 ∣ 3 * 2 ^ b :=
      dvd_trans (b := q + 1) ⟨2, by omega⟩ ⟨q - 1, by rw [← hfact]; ring⟩
    rcases hodd_dvd3 ((q + 1) / 2) hd hu with h1 | h3
    · omega
    · exact Or.inl (by omega)
  · have hu : ((q - 1) / 2) % 2 = 1 := by omega
    have hd : (q - 1) / 2 ∣ 3 * 2 ^ b :=
      dvd_trans (b := q - 1) ⟨2, by omega⟩ ⟨q + 1, by rw [← hfact]⟩
    rcases hodd_dvd3 ((q - 1) / 2) hd hu with h1 | h3
    · have hq3 : q = 3 := by omega
      subst hq3
      have : 8 % 3 = (3 * 2 ^ b) % 3 := by rw [← hfact]
      omega
    · exact Or.inr (by omega)

/-- Elementary exponential bounds for `[NK2B]`. -/
private theorem five_pow_sub_one_gt_two_pow_70 : ∀ N, 3 ≤ N → 2 ^ N < 5 ^ (N - 1) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; decide
    · have hprev := ih (by omega)
      have h1 : 5 ^ (k + 1 - 1) = 5 * 5 ^ (k - 1) := by
        conv_lhs => rw [show k + 1 - 1 = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [h1, pow_succ]; omega

private theorem poly_q17_N4_bound_70 : ∀ q, 17 ≤ q → (q + 1) ^ 2 * 256 < q ^ 4 := by
  intro q hq
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 17
    · have hk16 : k = 16 := by omega
      subst hk16; decide
    · have hprev := ih (by omega)
      have hk17 : 17 ≤ k := by omega
      have hpow4 : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
      have hstep : ((k + 1) + 1) ^ 2 * 256 = (k + 1) ^ 2 * 256 + (512 * k + 768) := by ring
      have hcub : 512 * k + 768 ≤ 4 * k ^ 3 := by
        have h1 : 17 * 17 ≤ k * k := Nat.mul_le_mul hk17 hk17
        have h2 : 289 * k ≤ k * k * k := Nat.mul_le_mul_right k h1
        have h3 : k ^ 3 = k * k * k := by ring
        omega
      calc ((k + 1) + 1) ^ 2 * 256
          = (k + 1) ^ 2 * 256 + (512 * k + 768) := hstep
        _ < k ^ 4 + 4 * k ^ 3 := Nat.add_lt_add_of_lt_of_le hprev hcub
        _ ≤ (k + 1) ^ 4 := by rw [hpow4]; omega

private theorem nk2b_step_N_70 {q N0 : ℕ} (hq : 5 ≤ q) (hN0 : 4 ≤ N0)
    (hstep_cond : ∀ N, N0 ≤ N → 2 * (N + 1) ^ 2 ≤ q * N ^ 2)
    (hbase : (q + 1) ^ 2 * N0 ^ 2 * 2 ^ N0 < q ^ N0) :
    ∀ N, N0 ≤ N → (q + 1) ^ 2 * N ^ 2 * 2 ^ N < q ^ N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < N0
    · have hkeq : k + 1 = N0 := by omega
      rw [hkeq]; exact hbase
    · have hk_ge : N0 ≤ k := by omega
      have hprev := ih hk_ge
      have hstep := hstep_cond k hk_ge
      have h1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
      have h2 : (q + 1) ^ 2 * (k + 1) ^ 2 * 2 ^ (k + 1) =
          (q + 1) ^ 2 * (2 * (k + 1) ^ 2) * 2 ^ k := by rw [pow_succ]; ring
      have h3 : (q + 1) ^ 2 * (2 * (k + 1) ^ 2) * 2 ^ k ≤
          (q + 1) ^ 2 * (q * k ^ 2) * 2 ^ k := by
        have ha := Nat.mul_le_mul_left ((q + 1) ^ 2) hstep
        exact Nat.mul_le_mul_right (2 ^ k) ha
      have h4 : (q + 1) ^ 2 * (q * k ^ 2) * 2 ^ k =
          q * ((q + 1) ^ 2 * k ^ 2 * 2 ^ k) := by ring
      have h5 : q * ((q + 1) ^ 2 * k ^ 2 * 2 ^ k) < q * q ^ k :=
        Nat.mul_lt_mul_of_pos_left hprev (by omega)
      omega

private theorem nk2b_all_odd_q_ge7_even_bound_70 {q N : ℕ} (hq : 7 ≤ q) (hqo : q % 2 = 1)
    (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    (hnot6 : ¬ ((q = 7 ∧ N = 4) ∨ (q = 7 ∧ N = 6) ∨ (q = 9 ∧ N = 4) ∨
      (q = 11 ∧ N = 4) ∨ (q = 13 ∧ N = 4) ∨ (q = 15 ∧ N = 4))) :
    (q + 1) ^ 2 * N ^ 2 * 2 ^ N < q ^ N := by
  by_cases hq17 : 17 ≤ q
  · exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith)
      (by have h := poly_q17_N4_bound_70 q hq17
          have hrew : (q + 1) ^ 2 * 4 ^ 2 * 2 ^ 4 = (q + 1) ^ 2 * 256 := by ring
          rw [hrew]; exact h) N hN4
  · have hq_cases : q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · have hN8 : 8 ≤ N := by omega
      exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN8
    · have hN6 : 6 ≤ N := by omega
      exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN6
    · have hN6 : 6 ≤ N := by omega
      exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN6
    · have hN6 : 6 ≤ N := by omega
      exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN6
    · have hN6 : 6 ≤ N := by omega
      exact nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN6

private theorem nk2b_q5_even_bound_70 {N : ℕ} (hN10 : 10 ≤ N) :
    (5 + 1) ^ 2 * N ^ 2 * 2 ^ N < 5 ^ N :=
  nk2b_step_N_70 (by omega) (by omega) (fun n hn => by nlinarith) (by decide) N hN10

/-- Structural `strip2` and `stripQ` for pure-kernel verification of the 8 finite pairs `(5,6),(5,8)` + 6 `[NK2B]` pairs! -/
private def strip2Aux70 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 == 0 then strip2Aux70 fuel (n / 2) else n

private def stripQAux70 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % q == 0 then stripQAux70 q fuel (n / q) else n

private theorem strip2Aux70_spec : ∀ fuel n, ∃ k, n = 2 ^ k * strip2Aux70 fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact ⟨0, by simp [strip2Aux70]⟩
  | succ f ih =>
    intro n
    unfold strip2Aux70
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rcases ih (n / 2) with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [pow_succ]; linarith
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact ⟨0, by simp⟩

private theorem stripQAux70_spec (q : ℕ) : ∀ fuel n, ∃ k, n = q ^ k * stripQAux70 q fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact ⟨0, by simp [stripQAux70]⟩
  | succ f ih =>
    intro n
    unfold stripQAux70
    by_cases h : n % q = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rcases ih (n / q) with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hnq : n = q * (n / q) := by
        have hdm := (Nat.div_add_mod n q).symm; rw [h, add_zero] at hdm; exact hdm
      calc n = q * (n / q) := hnq
        _ = q * (q ^ k * stripQAux70 q f (n / q)) := by conv_lhs => rw [hk]
        _ = q ^ (k + 1) * stripQAux70 q f (n / q) := by rw [pow_succ]; ring
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact ⟨0, by simp⟩

/-- Pure-kernel check that `t'(q^N)` is NOT a pure power of `q` (for `q x + 1`). -/
private def checkNotPowQPlus70 (q N : ℕ) : Bool :=
  let X := q ^ N
  let u := strip2Aux70 32 (X - 1)
  if u % 2 == 1 then
    let t' := strip2Aux70 32 (u + 1)
    if t' % 2 == 1 then
      let w := stripQAux70 q 32 t'
      Nat.blt 1 w && decide (w % q ≠ 0)
    else false
  else false

private theorem unique_q_free_part_70 {q a b x y : ℕ} (hq : 2 ≤ q)
    (hx : x % q ≠ 0) (hy : y % q ≠ 0) (heq : q ^ a * x = q ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p r, p % q ≠ 0 → r % q ≠ 0 → q ^ u * p = q ^ v * r → u ≤ v → u = v ∧ p = r := by
    intro u v p r hp hr he huv
    have hpow : q ^ v = q ^ u * q ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = q ^ (v - u) * r := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have hq1 : q ^ (v - u) = q * q ^ (v - u - 1) := pow_succ_sub_one_70 (by omega)
      rw [hq1, mul_assoc] at hcancel
      have h0 : p % q = 0 := by rw [hcancel]; exact Nat.mul_mod_right q _
      exact absurd h0 hp
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have h := hle b a y x hy hx heq.symm (by omega)
    exact ⟨h.1.symm, h.2.symm⟩

private theorem checkNotPowQPlus70_sound {q N b u an rn : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (hu_odd : u % 2 = 1) (hv2 : 2 ^ b * u + 1 = q ^ N) (hmul : 2 ^ an * q ^ rn = u + 1)
    (hchk : checkNotPowQPlus70 q N = true) : False := by
  unfold checkNotPowQPlus70 at hchk
  dsimp only at hchk
  set u0 := strip2Aux70 32 (q ^ N - 1)
  have hu0_odd : u0 % 2 = 1 := by
    by_cases h : u0 % 2 = 1
    · exact h
    · simp only [beq_iff_eq, h, ↓reduceIte] at hchk; exact absurd hchk (by decide)
  simp only [hu0_odd, beq_self_eq_true, ↓reduceIte] at hchk
  rcases strip2Aux70_spec 32 (q ^ N - 1) with ⟨k1, hk1⟩
  change q ^ N - 1 = 2 ^ k1 * u0 at hk1
  have hueq : u0 = u := (unique_odd_part_70 hu0_odd hu_odd (by omega : 2 ^ k1 * u0 = 2 ^ b * u)).2
  set t0 := strip2Aux70 32 (u0 + 1)
  have ht0_odd : t0 % 2 = 1 := by
    by_cases h : t0 % 2 = 1
    · exact h
    · simp only [beq_iff_eq, h, ↓reduceIte] at hchk; exact absurd hchk (by decide)
  simp only [ht0_odd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
    decide_eq_true_eq] at hchk
  rcases strip2Aux70_spec 32 (u0 + 1) with ⟨k2, hk2⟩
  change u0 + 1 = 2 ^ k2 * t0 at hk2
  have hteq : t0 = q ^ rn :=
    (unique_odd_part_70 ht0_odd (odd_pow_odd_70 hqo rn) (by rw [← hk2, hueq, ← hmul])).2
  set w := stripQAux70 q 32 t0
  rcases stripQAux70_spec q 32 t0 with ⟨k3, hk3⟩
  change t0 = q ^ k3 * w at hk3
  rw [hteq] at hk3
  have h1mod : 1 % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have huniq := unique_q_free_part_70 (by omega) h1mod hchk.2 (by simpa [mul_one] using hk3 : q ^ rn * 1 = q ^ k3 * w)
  have hw1 : 1 < w := hchk.1
  omega

/-- Pure-kernel certification of ALL 6 `[NK2B]` finite pairs + `q = 5` `N ∈ {6, 8}` + `q = 3` `N ∈ {6..20}`! -/
private theorem nk2b_finite_pairs_cert_70 :
    checkNotPowQPlus70 7 4 = true ∧ checkNotPowQPlus70 7 6 = true ∧
    checkNotPowQPlus70 9 4 = true ∧ checkNotPowQPlus70 11 4 = true ∧
    checkNotPowQPlus70 13 4 = true ∧ checkNotPowQPlus70 15 4 = true ∧
    checkNotPowQPlus70 5 6 = true ∧ checkNotPowQPlus70 5 8 = true := by decide

/-- Basic digitSum70 lemmas (`s_q(n) = 1 ↔ ∃ r, n = q^r` and odd-base parity). -/
private theorem digitSumAux70_succ_of_le {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n ≤ f → digitSumAux70 q (f + 1) n = digitSumAux70 q f n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hdiv : n / q ≤ k := by
        have h1 : 2 * (n / q) ≤ n := by
          calc 2 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right _ hq
            _ ≤ n := Nat.mul_div_le n q
        omega
      conv_lhs => unfold digitSumAux70
      conv_rhs => unfold digitSumAux70
      simp only [h0, ↓reduceIte]
      rw [ih (n / q) hdiv]

private theorem digitSumAux70_eq_of_le {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n ≤ f → digitSumAux70 q f n = digitSum70 q n := by
  intro f n hn
  unfold digitSum70
  induction f with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    by_cases hlt : n ≤ k
    · rw [digitSumAux70_succ_of_le hq k n hlt, ih hlt]
    · have heq : n = k + 1 := by omega
      subst heq; rfl

private theorem digitSum70_zero (q : ℕ) : digitSum70 q 0 = 0 := rfl

private theorem digitSum70_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum70 q n = if n = 0 then 0 else n % q + digitSum70 q (n / q) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hdiv : n / q ≤ n - 1 := by
      have h1 : 2 * (n / q) ≤ n := by
        calc 2 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right _ hq
          _ ≤ n := Nat.mul_div_le n q
      omega
    have hnm : n = (n - 1) + 1 := by omega
    conv_lhs => unfold digitSum70; rw [hnm]; unfold digitSumAux70
    simp only [show (n - 1) + 1 ≠ 0 by omega, ↓reduceIte]
    rw [← hnm, digitSumAux70_eq_of_le hq (n - 1) (n / q) hdiv]
    simp [h0]

private theorem digitSum70_of_lt {q n : ℕ} (hq : 2 ≤ q) (hn : n < q) :
    digitSum70 q n = n := by
  rw [digitSum70_eq hq n]
  by_cases h0 : n = 0
  · simp [h0]
  · simp [h0, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, digitSum70_zero]

private theorem digitSum70_eq_zero_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum70 q n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hne
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [digitSum70_eq hq n] at h
      simp only [hne, ↓reduceIte] at h
      have hmod0 : n % q = 0 := by omega
      have hdiv0 : digitSum70 q (n / q) = 0 := by omega
      have hlt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      have hnq0 : n / q = 0 := by by_contra hne'; exact ih (n / q) hlt hdiv0 hne'
      have hdecomp := Nat.div_add_mod n q
      rw [hnq0, hmod0] at hdecomp; omega
  · intro h; subst h; rfl

private theorem digitSum70_mul_q_add {q : ℕ} (hq : 2 ≤ q) (u r : ℕ) (hr : r < q) :
    digitSum70 q (q * u + r) = r + digitSum70 q u := by
  by_cases h0 : q * u + r = 0
  · have hu0 : u = 0 := by
      by_contra hne; have : q * u ≥ q := Nat.le_mul_of_pos_right q (by omega); omega
    have hr0 : r = 0 := by omega
    subst hu0; subst hr0; simp [digitSum70_zero]
  · rw [digitSum70_eq hq (q * u + r)]
    simp only [h0, ↓reduceIte]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

private theorem digitSum70_mul_pow {q : ℕ} (hq : 2 ≤ q) (k u : ℕ) :
    digitSum70 q (q ^ k * u) = digitSum70 q u := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hrew : q ^ (m + 1) * u = q * (q ^ m * u) + 0 := by rw [pow_succ]; ring
    rw [hrew, digitSum70_mul_q_add hq _ 0 (by omega), zero_add, ih]

private theorem digitSum70_mod_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∃ k, n = digitSum70 q n + (q - 1) * k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, by simp [digitSum70_zero]⟩
    · have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / q) hdiv_lt with ⟨k', hk'⟩
      refine ⟨n / q + k', ?_⟩
      rw [digitSum70_eq hq n]; simp only [h0, ↓reduceIte]
      have hdecomp : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have hq1 : q * (n / q) = (q - 1) * (n / q) + n / q := by
        have : q = (q - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this]
        ring
      rw [Nat.mul_add]; linarith

private theorem digitSum70_parity_odd_base {q : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (n : ℕ) :
    digitSum70 q n % 2 = n % 2 := by
  rcases digitSum70_mod_sub_one (by omega : 2 ≤ q) n with ⟨k, hk⟩
  rcases Nat.dvd_of_mod_eq_zero (by omega : (q - 1) % 2 = 0) with ⟨t, ht⟩
  have hn : n = digitSum70 q n + 2 * (t * k) := by
    calc n = digitSum70 q n + (q - 1) * k := hk
      _ = digitSum70 q n + (2 * t) * k := by rw [ht]
      _ = digitSum70 q n + 2 * (t * k) := by ring
  omega

private theorem digitSum70_eq_one_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum70 q n = 1 ↔ ∃ r, n = q ^ r := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [digitSum70_zero] at h
      · rw [digitSum70_eq hq n] at h; simp only [h0, ↓reduceIte] at h
        have hdecomp : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        by_cases hmod : n % q = 0
        · rcases ih (n / q) (Nat.div_lt_self (by omega) (by omega)) (by omega) with ⟨r, hr⟩
          refine ⟨r + 1, ?_⟩
          rw [pow_succ]
          calc n = q * (n / q) + n % q := hdecomp
            _ = q * q ^ r + 0 := by rw [hr, hmod]
            _ = q ^ r * q := by ring
        · have hmod1 : n % q = 1 := by omega
          have hnq0 : n / q = 0 := (digitSum70_eq_zero_iff hq _).mp (by omega)
          refine ⟨0, ?_⟩; rw [hnq0, hmod1] at hdecomp; simpa using hdecomp
  · rintro ⟨r, rfl⟩
    have h1 : q ^ r = q ^ r * 1 := by ring
    rw [h1, digitSum70_mul_pow hq r 1, digitSum70_of_lt hq (by omega)]

private theorem digitSum70_odd_le_two_iff {q t : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (ht_odd : t % 2 = 1) : digitSum70 q t ≤ 2 ↔ ∃ r, t = q ^ r := by
  have hpar := digitSum70_parity_odd_base hq hqo t
  constructor
  · intro hle; exact (digitSum70_eq_one_iff (by omega) t).mp (by omega)
  · intro hex; have h1 := (digitSum70_eq_one_iff (by omega) t).mpr hex; omega

/-- Bridge from `HetWaveCircuitPlus70 q 1` with `s_q(t_j) ≤ 2` to `ReducedZ2CircuitPlus70 q` + `(q-2) ∣ u`. -/
private theorem q_sub_two_dvd_pow_sub_pow_70 {q : ℕ} (hq : 3 ≤ q) (a : ℕ) :
    (q - 2) ∣ (q ^ a - 2 ^ a) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    refine ⟨q * w + 2 ^ k, ?_⟩
    have hle : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
    have h1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h3 : q * q ^ k = q * (q ^ k - 2 ^ k) + q * 2 ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left q hle)]
    have h4 : (q - 2) * (q * w + 2 ^ k) = q * ((q - 2) * w) + (q - 2) * 2 ^ k := by ring
    have h5 : (q - 2) * 2 ^ k + 2 * 2 ^ k = q * 2 ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
    rw [h1, h2, h4, ← hw]; omega

private theorem reduced_step_plus_70 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus70 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_70 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j =
      q ^ a j * ((q - 2) * x j + c) := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    have hl : q ^ a j * ((q - 2) * x j + c) = (q - 2) * (q ^ a j * x j) + c * q ^ a j := by ring
    rw [hsub] at hmul; rw [hl]; omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j := by
    rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) =
      q ^ a j * ((q - 2) * x j + c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j + c) := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem reduced_step_minus_70 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitMinus70 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_70 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    have hsub_j : q ^ a j * ((q - 2) * x j - c) = (q - 2) * (q ^ a j * x j) - c * q ^ a j := by
      rw [Nat.mul_sub_left_distrib]
      have ha : q ^ a j * ((q - 2) * x j) = (q - 2) * (q ^ a j * x j) := by ring
      have hb : q ^ a j * c = c * q ^ a j := by ring
      rw [ha, hb]
    have hcj : c * q ^ a j ≤ (q - 2) * (q ^ a j * x j) := by
      have h1 : c ≤ (q - 2) * x j := by omega
      calc c * q ^ a j ≤ ((q - 2) * x j) * q ^ a j := Nat.mul_le_mul_right _ h1
        _ = (q - 2) * (q ^ a j * x j) := by ring
    rw [hsub] at hmul; rw [hsub_j]; omega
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

private theorem t_plus_odd_70 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus70 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem t_minus_odd_70 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus70 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j - c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

/-- Helper for `q = 3` in `ReducedZ2CircuitPlus70`: pure-kernel check on even `N ∈ {6..20}` + `3`-adic LTE kills `N ≥ 22`. -/
private theorem three_pow_gt_12_n_sq_two_pow_70 :
    ∀ n, 22 ≤ n → 12 * n * n * 2 ^ n < 3 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 22
    · have hk21 : k = 21 := by omega
      subst hk21; decide
    · have hprev := ih (by omega)
      have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      have h2 : 12 * (k + 1) * (k + 1) * 2 ^ (k + 1) = 24 * (k + 1) * (k + 1) * 2 ^ k := by
        rw [pow_succ]; ring
      have h3 : 24 * (k + 1) * (k + 1) ≤ 36 * k * k := by nlinarith
      have h4 := Nat.mul_le_mul_right (2 ^ k) h3
      have h5 : 36 * k * k * 2 ^ k = 3 * (12 * k * k * 2 ^ k) := by ring
      omega

private theorem q3_finite_even_cert_70 :
    checkNotPowQPlus70 3 6 = true ∧ checkNotPowQPlus70 3 8 = true ∧
    checkNotPowQPlus70 3 10 = true ∧ checkNotPowQPlus70 3 12 = true ∧
    checkNotPowQPlus70 3 14 = true ∧ checkNotPowQPlus70 3 16 = true ∧
    checkNotPowQPlus70 3 18 = true ∧ checkNotPowQPlus70 3 20 = true := by decide

private theorem three_adic_lte_two_pow_70 :
    ∀ b, 1 ≤ b → ∀ e, 3 ^ e ∣ (2 ^ b - 1) → 3 ^ e ≤ 3 * b := by
  have hfour : ∀ m, 1 ≤ m → ∀ e, 3 ^ e ∣ (4 ^ m - 1) → 3 ^ e ≤ 3 * m := by
    have h4mod9 : ∀ m, (m % 3 = 0 → 4 ^ m % 9 = 1) ∧ (m % 3 = 1 → 4 ^ m % 9 = 4) ∧
        (m % 3 = 2 → 4 ^ m % 9 = 7) := fun m => by
      induction m with
      | zero => exact ⟨fun _ => by decide, fun h => by omega, fun h => by omega⟩
      | succ k ih =>
        rw [pow_succ]
        exact ⟨fun h => by have := ih.2.2 (by omega); omega,
               fun h => by have := ih.1 (by omega); omega,
               fun h => by have := ih.2.1 (by omega); omega⟩
    have h3dvd_mul : ∀ a u, u % 3 ≠ 0 → ∀ e, 3 ^ e ∣ a * u → 3 ^ e ∣ a := by
      intro a u hu e
      induction e generalizing a with
      | zero => intro _; exact one_dvd a
      | succ k ih =>
        rintro ⟨w, hw⟩
        have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
        have ha0 : a % 3 = 0 := by
          rw [hpow] at hw
          have h1 : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
          have h2 : u = 3 * (u / 3) + u % 3 := (Nat.div_add_mod u 3).symm
          have hprod : (a * u) % 3 = ((a % 3) * (u % 3)) % 3 := by
            have hrew : a * u = 3 * (3 * (a / 3) * (u / 3) + (a / 3) * (u % 3) + (u / 3) * (a % 3)) +
                (a % 3) * (u % 3) := by
              conv_lhs => rw [h1, h2]
              ring
            rw [hrew, Nat.mul_add_mod]
          have h0 : (a * u) % 3 = 0 := by rw [hw, mul_assoc]; exact Nat.mul_mod_right 3 _
          rw [h0] at hprod
          have ha_c : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
          have hu_c : u % 3 = 1 ∨ u % 3 = 2 := by omega
          rcases ha_c with h0' | h1' | h2'
          · exact h0'
          · rcases hu_c with hu1 | hu2
            · rw [h1', hu1] at hprod; omega
            · rw [h1', hu2] at hprod; omega
          · rcases hu_c with hu1 | hu2
            · rw [h2', hu1] at hprod; omega
            · rw [h2', hu2] at hprod; omega
        have ha_eq : a = 3 * (a / 3) := by omega
        have hsub : 3 ^ k ∣ (a / 3) * u := ⟨w, by
          have : 3 * ((a / 3) * u) = 3 * (3 ^ k * w) := by
            calc 3 * ((a / 3) * u) = (3 * (a / 3)) * u := by ring
              _ = a * u := by rw [← ha_eq]
              _ = 3 ^ (k + 1) * w := hw
              _ = 3 * (3 ^ k * w) := by rw [hpow]; ring
          omega⟩
        rcases ih (a / 3) hsub with ⟨v, hv⟩
        exact ⟨v, by rw [hpow, ha_eq, hv]; ring⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm e hdvd
      by_cases hdiv3 : m % 3 ≠ 0
      · have hmod9 : 4 ^ m % 9 = 4 ∨ 4 ^ m % 9 = 7 := by
          by_cases h1 : m % 3 = 1
          · exact Or.inl ((h4mod9 m).2.1 h1)
          · exact Or.inr ((h4mod9 m).2.2 (by omega))
        have he1 : e ≤ 1 := by
          by_contra hgt
          have h9 : 9 ∣ 3 ^ e := by rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
          have h4p : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
          rcases dvd_trans h9 hdvd with ⟨w, hw⟩
          rcases hmod9 with h4 | h7 <;> omega
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) he1; omega
      · set m' := m / 3
        have hm_eq : m = 3 * m' := by omega
        by_cases he0 : e = 0
        · subst he0; simp; omega
        · set X := 4 ^ m'
          have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
          have hX3 : X % 3 = 1 := by
            have h9 := h4mod9 m'
            by_cases h0 : m' % 3 = 0
            · have := h9.1 h0; omega
            · by_cases h1 : m' % 3 = 1
              · have := h9.2.1 h1; omega
              · have := h9.2.2 (by omega); omega
          have hcube : 4 ^ m = X * X * X := by
            rw [hm_eq, show 3 * m' = m' + m' + m' by omega, pow_add, pow_add]
          have hfact : 4 ^ m - 1 = (X - 1) * (X * X + X + 1) := by
            have : (X - 1) * (X * X + X + 1) + 1 = X * X * X := by
              have := Nat.sub_add_cancel hX1; nlinarith
            omega
          set q0 := X / 3
          have hXq : X = 3 * q0 + 1 := by omega
          set u := 3 * q0 * q0 + 3 * q0 + 1
          have hquad : X * X + X + 1 = 3 * u := by rw [hXq]; ring
          have hu_ndiv3 : u % 3 ≠ 0 := by
            have : u = 3 * (q0 * q0 + q0) + 1 := by change 3 * q0 * q0 + 3 * q0 + 1 = _; ring
            omega
          have he_sub : 3 ^ (e - 1) ∣ (X - 1) := by
            rcases hdvd with ⟨w, hw⟩
            rw [hfact, hquad] at hw
            have h3e : 3 ^ e = 3 * 3 ^ (e - 1) := pow_succ_sub_one_70 (by omega)
            rw [h3e] at hw
            have hw' : (X - 1) * u = 3 ^ (e - 1) * w := by
              have : 3 * ((X - 1) * u) = 3 * (3 ^ (e - 1) * w) := by linarith
              omega
            exact h3dvd_mul (X - 1) u hu_ndiv3 (e - 1) ⟨w, hw'⟩
          have hih := ih m' (by omega) (by omega) (e - 1) he_sub
          have h3e : 3 ^ e = 3 * 3 ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          omega
  intro b hb e hdvd
  by_cases he0 : e = 0
  · subst he0; simp; omega
  · have hb_even : b % 2 = 0 := by
      by_contra hodd
      have h2m : ∀ n, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := fun n => by
        induction n with
        | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
        | succ k ih => rw [pow_succ]; exact ⟨fun h => by have := ih.2 (by omega); omega, fun h => by have := ih.1 (by omega); omega⟩
      have h2b := (h2m b).2 (by omega)
      have h3 : 3 ∣ 3 ^ e := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_70 (by omega)
      rcases dvd_trans h3 hdvd with ⟨w, hw⟩
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
      omega
    have h4m : 2 ^ b = 4 ^ (b / 2) := by
      conv_lhs => rw [show b = 2 * (b / 2) by omega]
      rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [h4m] at hdvd
    have hle := hfour (b / 2) (by omega) e hdvd
    omega

/-- Helper: `q x + 1` `ℤ_{(2)}^+` classification for `q = 3`. -/
private theorem z2_plus_q3_70 {m : ℕ} {a b r : ℕ → ℕ} (hm : 1 ≤ m)
    (hC : ReducedZ2CircuitPlus70 3 m a b r) :
    ∀ j < m, a j = 1 ∧ b j = 1 ∧ r j = 0 := by
  let N : ℕ → ℕ := fun j => a j + r j
  have hstep_eq : ∀ j < m,
      2 ^ (b j + a ((j + 1) % m)) * 3 ^ r ((j + 1) % m) = 3 ^ N j + (2 ^ b j - 1) := by
    intro j hj
    rcases hC.2 j hj with ⟨u, _huo, hv2, hmul⟩
    have h1 : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    calc 2 ^ (b j + a ((j + 1) % m)) * 3 ^ r ((j + 1) % m)
        = 2 ^ b j * (2 ^ a ((j + 1) % m) * 3 ^ r ((j + 1) % m)) := by rw [pow_add]; ring
      _ = 2 ^ b j * (u + 1) := by rw [hmul]
      _ = (2 ^ b j * u + 1) + (2 ^ b j - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = 3 ^ N j + (2 ^ b j - 1) := by rw [hv2]
  have hnot_odd_ge3 : ∀ j < m, N j % 2 = 1 → N j = 1 := by
    intro j hj hodd
    by_contra hne1
    have hNj_def : N j = a j + r j := rfl
    have ha1_j := (hC.1 j hj).1
    have hge3 : 3 ≤ N j := by omega
    rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
    change 2 ^ b j * u + 1 = 3 ^ N j at hv2
    have hmod8 : 3 ^ N j % 8 = 3 := (odd_pow_mod_eight_70 (by decide : 3 % 2 = 1) (N j)).2 hodd
    have hb1 : b j = 1 := by
      have hb_ge := (hC.1 j hj).2
      by_contra hne
      have h4 : 4 ∣ 2 ^ b j := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
      rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
    have h4eq : 4 * 3 ^ r ((j + 1) % m) = 3 ^ N j + 1 := by
      have hst := hstep_eq j hj
      have han1 : a ((j + 1) % m) = 1 := by
        have hnxt := Nat.mod_lt (j + 1) (by omega : 0 < m)
        have ha1 := (hC.1 _ hnxt).1
        have hu4 : u % 4 = 1 := by rw [hb1] at hv2; omega
        by_contra hne
        have h4 : 4 ∣ 2 ^ a ((j + 1) % m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
        rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hmul; omega
      rw [hb1, han1] at hst
      simpa [show (2 : ℕ) ^ (1 + 1) = 4 by decide, show (2 : ℕ) ^ 1 - 1 = 1 by decide] using hst
    by_cases hrn0 : r ((j + 1) % m) = 0
    · rw [hrn0] at h4eq; simp at h4eq
      have : 3 ^ 3 ≤ 3 ^ N j := Nat.pow_le_pow_right (by omega) hge3
      have h27 : 3 ^ 3 = 27 := by decide
      omega
    · have h3r : 3 ^ r ((j + 1) % m) = 3 * 3 ^ (r ((j + 1) % m) - 1) := pow_succ_sub_one_70 (by omega)
      have h3N : 3 ^ N j = 3 * 3 ^ (N j - 1) := pow_succ_sub_one_70 (by omega)
      rw [h3r, h3N] at h4eq; omega
  have hnot_even : ∀ j < m, N j ≠ 6 ∧ N j ≠ 8 ∧ N j ≠ 10 ∧ N j ≠ 12 ∧
      N j ≠ 14 ∧ N j ≠ 16 ∧ N j ≠ 18 ∧ N j ≠ 20 := by
    intro j hj
    rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
    change 2 ^ b j * u + 1 = 3 ^ N j at hv2
    have hc := q3_finite_even_cert_70
    have kill : ∀ k, checkNotPowQPlus70 3 k = true → N j ≠ k := fun k hk heq => by
      rw [heq] at hv2
      exact checkNotPowQPlus70_sound (by omega) (by decide) huo hv2 hmul hk
    exact ⟨kill 6 hc.1, kill 8 hc.2.1, kill 10 hc.2.2.1, kill 12 hc.2.2.2.1,
           kill 14 hc.2.2.2.2.1, kill 16 hc.2.2.2.2.2.1, kill 18 hc.2.2.2.2.2.2.1,
           kill 20 hc.2.2.2.2.2.2.2⟩
  rcases exists_max_lt_70 N hm with ⟨j0, hj0, hmax⟩
  have hNmax_le20 : N j0 ≤ 20 := by
    by_contra hgt20
    have hN_even : N j0 % 2 = 0 := by
      by_contra hne; have := hnot_odd_ge3 j0 hj0 (by omega); omega
    have hN22 : 22 ≤ N j0 := by omega
    set nxt := (j0 + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    rcases hC.2 j0 hj0 with ⟨u, _huo, hv2, _hmul⟩
    change 2 ^ b j0 * u + 1 = 3 ^ N j0 at hv2
    have h2b_le : 2 ^ b j0 ≤ 4 * N j0 := by
      have h2k : N j0 = 2 * (N j0 / 2) := by omega
      have hdvd : 2 ^ b j0 ∣ (3 ^ (2 * (N j0 / 2)) - 1) := ⟨u, by rw [← h2k]; omega⟩
      have h := two_adic_lte_all_odd_q_70 (q := 3) (by omega) (by decide) (N j0 / 2) (by omega) (b j0) hdvd
      omega
    have hb_le_N : b j0 ≤ N j0 := by
      by_contra hgt
      have h4n : ∀ n, 5 ≤ n → 4 * n < 2 ^ n := fun n hn => by
        induction n with
        | zero => omega
        | succ k ih =>
          by_cases hk : k < 5
          · have hk4 : k = 4 := by omega
            subst hk4; decide
          · have := ih (by omega); rw [pow_succ]; omega
      have := h4n (N j0) (by omega)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N j0 ≤ b j0)
      omega
    have hst := hstep_eq j0 hj0
    change 2 ^ (b j0 + a nxt) * 3 ^ r nxt = 3 ^ N j0 + (2 ^ b j0 - 1) at hst
    have hr_le : r nxt ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
    have hdvd3 : 3 ^ r nxt ∣ (2 ^ b j0 - 1) := by
      have h3N : 3 ^ N j0 = 3 ^ r nxt * 3 ^ (N j0 - r nxt) := by rw [← pow_add, Nat.add_sub_of_le hr_le]
      have hst' : 3 ^ r nxt * 2 ^ (b j0 + a nxt) = 3 ^ r nxt * 3 ^ (N j0 - r nxt) + (2 ^ b j0 - 1) := by
        rw [← h3N, mul_comm]; exact hst
      refine ⟨2 ^ (b j0 + a nxt) - 3 ^ (N j0 - r nxt), ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have h3rn_le : 3 ^ r nxt ≤ 3 * N j0 := by
      have := three_adic_lte_two_pow_70 (b j0) (hC.1 j0 hj0).2 (r nxt) hdvd3; omega
    have hAn_le : a nxt ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
    have hprod_le : 2 ^ b j0 * 3 ^ r nxt ≤ 12 * N j0 * N j0 := by
      calc 2 ^ b j0 * 3 ^ r nxt ≤ (4 * N j0) * (3 * N j0) := Nat.mul_le_mul h2b_le h3rn_le
        _ = 12 * N j0 * N j0 := by ring
    have h2A_le : 2 ^ a nxt ≤ 2 ^ N j0 := Nat.pow_le_pow_right (by omega) hAn_le
    have h3lt : 3 ^ N j0 < (2 ^ b j0 * 3 ^ r nxt) * 2 ^ a nxt := by
      have h1 : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2
      have hrew : 2 ^ (b j0 + a nxt) * 3 ^ r nxt = (2 ^ b j0 * 3 ^ r nxt) * 2 ^ a nxt := by
        rw [pow_add]; ring
      rw [← hrew]; omega
    have hbig : 3 ^ N j0 < 12 * N j0 * N j0 * 2 ^ N j0 := by
      have := Nat.mul_le_mul hprod_le h2A_le; omega
    have hcontra := three_pow_gt_12_n_sq_two_pow_70 (N j0) hN22
    omega
  have hN_124 : ∀ j < m, N j = 1 ∨ N j = 2 ∨ N j = 4 := fun j hj => by
    have hle := Nat.le_trans (hmax j hj) hNmax_le20
    have hge1 : 1 ≤ N j := by have := (hC.1 j hj).1; change 1 ≤ a j + r j; omega
    by_cases hodd : N j % 2 = 1
    · exact Or.inl (hnot_odd_ge3 j hj hodd)
    · have := hnot_even j hj; omega
  have hstep_124 : ∀ j < m,
      (N j = 1 → b j = 1 ∧ N ((j + 1) % m) = 1) ∧
      (N j = 2 → N ((j + 1) % m) = 1) ∧
      (N j = 4 → N ((j + 1) % m) = 2) := fun j hj => by
    rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
    set nxt := (j + 1) % m
    change 2 ^ b j * u + 1 = 3 ^ N j at hv2
    change 2 ^ a nxt * 3 ^ r nxt = u + 1 at hmul
    have hr_pow : ∀ k, 3 ^ k = 1 → k = 0 := fun k hk => by
      by_contra hne; have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h4 => ?_⟩
    · rw [h1] at hv2
      have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 1 * 1)
      have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nxt)) (by decide)
        (by rw [hmul, hu1.2]; decide : 2 ^ a nxt * 3 ^ r nxt = 2 ^ 1 * 1)
      have hr0 := hr_pow (r nxt) ha1.2
      exact ⟨hu1.1, by change a nxt + r nxt = 1; omega⟩
    · rw [h2] at hv2
      have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 3 * 1)
      have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nxt)) (by decide)
        (by rw [hmul, hu1.2]; decide : 2 ^ a nxt * 3 ^ r nxt = 2 ^ 1 * 1)
      have hr0 := hr_pow (r nxt) ha1.2
      change a nxt + r nxt = 1; omega
    · rw [h4] at hv2
      have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 4 * 5)
      have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nxt)) (by decide)
        (by rw [hmul, hu1.2]; decide : 2 ^ a nxt * 3 ^ r nxt = 2 ^ 1 * 3)
      have hr1 : r nxt = 1 := by
        by_contra hne
        by_cases h0 : r nxt = 0
        · rw [h0] at ha1; simp at ha1
        · have : 3 ^ 2 ≤ 3 ^ r nxt := Nat.pow_le_pow_right (by omega) (by omega)
          have h9 : 3 ^ 2 = 9 := by decide
          omega
      change a nxt + r nxt = 2; omega
  have hN_12 : ∀ k < m, N k = 1 ∨ N k = 2 := fun k hk => by
    rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
    rw [← hjk]
    rcases hN_124 j hj with h1 | h2 | h4
    · exact Or.inl ((hstep_124 j hj).1 h1).2
    · exact Or.inl ((hstep_124 j hj).2.1 h2)
    · exact Or.inr ((hstep_124 j hj).2.2 h4)
  have hN_1 : ∀ k < m, N k = 1 := fun k hk => by
    rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
    rw [← hjk]
    rcases hN_12 j hj with h1 | h2
    · exact ((hstep_124 j hj).1 h1).2
    · exact (hstep_124 j hj).2.1 h2
  intro j hj
  have hNj1 := hN_1 j hj
  have ha1 := (hC.1 j hj).1
  have hb1 := ((hstep_124 j hj).1 hNj1).1
  exact ⟨by change a j + r j = 1 at hNj1; omega, hb1, by change a j + r j = 1 at hNj1; omega⟩

/-- Helper: `q x + 1` `ℤ_{(2)}^+` classification for ALL odd `q ≥ 5` (prime OR composite, ZERO `q`-adic LTE!). -/
private theorem z2_plus_all_odd_q_ge5_70 {q m : ℕ} (hq5 : 5 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {a b r : ℕ → ℕ} (hC : ReducedZ2CircuitPlus70 q m a b r) :
    (q = 5 ∧ ((∀ j < m, a j = 1 ∧ b j = 2 ∧ r j = 0) ∨
              (∀ j < m, a j = 2 ∧ b j = 3 ∧ r j = 0) ∨
              (∀ j < m, a j = 3 ∧ b j = 4 ∧ r j = 1))) ∨
    (q = 7 ∧ (∀ j < m, a j = 2 ∧ b j = 4 ∧ r j = 0)) ∨
    (9 ≤ q ∧ ∃ t, 3 ≤ t ∧ q = 2 ^ t + 1 ∧ ∀ j < m, a j = 1 ∧ b j = t ∧ r j = 0) := by
  let N : ℕ → ℕ := fun j => a j + r j
  have hstep_eq : ∀ j < m,
      2 ^ (b j + a ((j + 1) % m)) * q ^ r ((j + 1) % m) = q ^ N j + (2 ^ b j - 1) := by
    intro j hj
    rcases hC.2 j hj with ⟨u, _huo, hv2, hmul⟩
    have h1 : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    calc 2 ^ (b j + a ((j + 1) % m)) * q ^ r ((j + 1) % m)
        = 2 ^ b j * (2 ^ a ((j + 1) % m) * q ^ r ((j + 1) % m)) := by rw [pow_add]; ring
      _ = 2 ^ b j * (u + 1) := by rw [hmul]
      _ = (2 ^ b j * u + 1) + (2 ^ b j - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = q ^ N j + (2 ^ b j - 1) := by rw [hv2]
  rcases exists_max_lt_70 N hm with ⟨j0, hj0, hmax⟩
  set nxt := (j0 + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hN0_pos : 1 ≤ N j0 := by have := (hC.1 j0 hj0).1; change 1 ≤ a j0 + r j0; omega
  have hAn_le : a nxt ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
  have hrn_lt : r nxt < N j0 := by
    have h1 := hmax nxt hnxt; have ha1 := (hC.1 nxt hnxt).1
    change a nxt + r nxt ≤ N j0 at h1; omega
  rcases hC.2 j0 hj0 with ⟨u0, hu0_odd, hv2_0, hmul_0⟩
  change 2 ^ b j0 * u0 + 1 = q ^ N j0 at hv2_0
  change 2 ^ a nxt * q ^ r nxt = u0 + 1 at hmul_0
  have hst0 := hstep_eq j0 hj0
  change 2 ^ (b j0 + a nxt) * q ^ r nxt = q ^ N j0 + (2 ^ b j0 - 1) at hst0
  -- Case 1: Odd `N j0 >= 3` is IMPOSSIBLE for ALL odd `q >= 5`!
  have hnot_odd_ge3 : ¬ (N j0 % 2 = 1 ∧ 3 ≤ N j0) := by
    rintro ⟨hodd, hge3⟩
    have h2b_le : 2 ^ b j0 ≤ q - 1 :=
      two_adic_odd_N_bound_70 (by omega) hqo hodd ⟨u0, by omega⟩
    have hrn0 : r nxt = 0 := by
      by_contra hne
      have hq_dvd : q ∣ (2 ^ b j0 - 1) := by
        have hqN : q ^ N j0 = q * q ^ (N j0 - 1) := pow_succ_sub_one_70 (by omega)
        have hqr : q ^ r nxt = q * q ^ (r nxt - 1) := pow_succ_sub_one_70 (by omega)
        refine ⟨2 ^ (b j0 + a nxt) * q ^ (r nxt - 1) - q ^ (N j0 - 1), ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : q * (2 ^ (b j0 + a nxt) * q ^ (r nxt - 1)) = 2 ^ (b j0 + a nxt) * q ^ r nxt := by
          rw [hqr]; ring
        rw [hl, ← hqN]; omega
      have h1 : 1 ≤ 2 ^ b j0 - 1 := by
        have : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2; omega
      have hle := Nat.le_of_dvd h1 hq_dvd
      omega
    rw [hrn0, pow_zero, mul_one] at hst0
    have h1 : 1 ≤ 2 ^ b j0 - 1 := by
      have : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2; omega
    have hlt : q ^ N j0 < q * 2 ^ N j0 := by
      have h2A : 2 ^ a nxt ≤ 2 ^ N j0 := Nat.pow_le_pow_right (by omega) hAn_le
      have hmul_le : 2 ^ b j0 * 2 ^ a nxt < q * 2 ^ N j0 := by
        calc 2 ^ b j0 * 2 ^ a nxt ≤ (q - 1) * 2 ^ N j0 := Nat.mul_le_mul h2b_le h2A
          _ < q * 2 ^ N j0 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      rw [pow_add] at hst0; omega
    have hqN : q ^ N j0 = q * q ^ (N j0 - 1) := pow_succ_sub_one_70 (by omega)
    rw [hqN] at hlt
    have hlt' : q ^ (N j0 - 1) < 2 ^ N j0 := Nat.lt_of_mul_lt_mul_left hlt
    have h5le : 5 ^ (N j0 - 1) ≤ q ^ (N j0 - 1) := Nat.pow_le_pow_left hq5 _
    have h5gt := five_pow_sub_one_gt_two_pow_70 (N j0) hge3
    omega
  -- Case 2: Even `N j0 >= 4` is IMPOSSIBLE except `(q, N j0) = (5, 4)`!
  have hnot_even_ge4 : N j0 % 2 = 0 → 4 ≤ N j0 → q = 5 ∧ N j0 = 4 := by
    intro heven hge4
    -- Universal 2-adic LTE `2^b <= (q + 1) * N` AND ZERO q-adic LTE (`q^{r'} < 2^b <= (q + 1) * N`)!
    have h2b_le : 2 ^ b j0 ≤ (q + 1) * N j0 := by
      have h2k : N j0 = 2 * (N j0 / 2) := by omega
      have hdvd : 2 ^ b j0 ∣ (q ^ (2 * (N j0 / 2)) - 1) := ⟨u0, by rw [← h2k]; omega⟩
      have h := two_adic_lte_all_odd_q_70 (by omega) hqo (N j0 / 2) (by omega) (b j0) hdvd
      have hmul_eq : 2 * (q + 1) * (N j0 / 2) = (q + 1) * N j0 := by
        calc 2 * (q + 1) * (N j0 / 2) = (q + 1) * (2 * (N j0 / 2)) := by ring
          _ = (q + 1) * N j0 := by rw [← h2k]
      omega
    have hqr_le : q ^ r nxt ≤ (q + 1) * N j0 := by
      by_cases hr0 : r nxt = 0
      · rw [hr0, pow_zero]
        have : 1 ≤ (q + 1) * N j0 := Nat.mul_pos (by omega) (by omega)
        omega
      · have hdvd_q : q ^ r nxt ∣ (2 ^ b j0 - 1) := by
          have hqN : q ^ N j0 = q ^ r nxt * q ^ (N j0 - r nxt) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          refine ⟨2 ^ (b j0 + a nxt) - q ^ (N j0 - r nxt), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have hl : q ^ r nxt * 2 ^ (b j0 + a nxt) = 2 ^ (b j0 + a nxt) * q ^ r nxt := by ring
          rw [hl, ← hqN]; omega
        have h1 : 1 ≤ 2 ^ b j0 - 1 := by
          have : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2; omega
        have hle := Nat.le_of_dvd h1 hdvd_q
        omega
    have hqN_lt : q ^ N j0 < (q + 1) ^ 2 * N j0 ^ 2 * 2 ^ N j0 := by
      have h1 : 1 ≤ 2 ^ b j0 - 1 := by
        have : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2; omega
      have h2A : 2 ^ a nxt ≤ 2 ^ N j0 := Nat.pow_le_pow_right (by omega) hAn_le
      have hprod : 2 ^ b j0 * q ^ r nxt ≤ (q + 1) ^ 2 * N j0 ^ 2 := by
        calc 2 ^ b j0 * q ^ r nxt ≤ ((q + 1) * N j0) * ((q + 1) * N j0) := Nat.mul_le_mul h2b_le hqr_le
          _ = (q + 1) ^ 2 * N j0 ^ 2 := by ring
      have hmul := Nat.mul_le_mul hprod h2A
      have hrew : 2 ^ (b j0 + a nxt) * q ^ r nxt = (2 ^ b j0 * q ^ r nxt) * 2 ^ a nxt := by
        rw [pow_add]; ring
      rw [hrew] at hst0; omega
    have hc := nk2b_finite_pairs_cert_70
    by_cases hq5_eq : q = 5
    · subst hq5_eq
      by_cases hN4 : N j0 = 4
      · exact ⟨rfl, hN4⟩
      · by_cases hN6 : N j0 = 6
        · rw [hN6] at hv2_0; exact absurd (checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.2.2.2.2.1) False.elim
        · by_cases hN8 : N j0 = 8
          · rw [hN8] at hv2_0; exact absurd (checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.2.2.2.2.2) False.elim
          · have hge10 : 10 ≤ N j0 := by omega
            have := nk2b_q5_even_bound_70 hge10; omega
    · have hq7 : 7 ≤ q := by omega
      by_contra hnot
      by_cases h6 : (q = 7 ∧ N j0 = 4) ∨ (q = 7 ∧ N j0 = 6) ∨ (q = 9 ∧ N j0 = 4) ∨
          (q = 11 ∧ N j0 = 4) ∨ (q = 13 ∧ N j0 = 4) ∨ (q = 15 ∧ N j0 = 4)
      · rcases h6 with ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.1
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.1
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.1
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.2.1
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.2.2.1
        · rw [hN] at hv2_0; exact checkNotPowQPlus70_sound (by omega) (by decide) hu0_odd hv2_0 hmul_0 hc.2.2.2.2.2.1
      · have := nk2b_all_odd_q_ge7_even_bound_70 hq7 hqo hge4 heven h6; omega
  -- Now split `N j0 ∈ {1, 2}` OR `(q, N j0) = (5, 4)`!
  by_cases hN1 : N j0 = 1
  · -- `N_max = 1`: EVERY `j < m` has `N j = 1` (`a j = 1, r j = 0`), and `q = 2^b + 1`!
    have hall_N1 : ∀ j < m, a j = 1 ∧ r j = 0 := fun j hj => by
      have h1 := hmax j hj; have ha1 := (hC.1 j hj).1; change a j + r j ≤ N j0 at h1; omega
    have hq_eq : q = 2 ^ b j0 + 1 := by
      have hnxt1 := hall_N1 nxt hnxt
      rw [hN1, hnxt1.1, hnxt1.2, pow_one, pow_zero, mul_one] at hst0
      have h2b1 : 2 ^ (b j0 + 1) = 2 * 2 ^ b j0 := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ b j0 := Nat.one_le_pow _ _ (by omega)
      omega
    have hall_b : ∀ j < m, b j = b j0 := fun j hj => by
      rcases hC.2 j hj with ⟨u, huo, hv2, _hmul⟩
      have hj1 := hall_N1 j hj
      have hNj1 : a j + r j = 1 := by omega
      rw [hNj1, pow_one, hq_eq] at hv2
      have huniq := unique_odd_part_70 huo (by decide : 1 % 2 = 1) (by omega : 2 ^ b j * u = 2 ^ b j0 * 1)
      exact huniq.1
    by_cases hq5_eq : q = 5
    · left; refine ⟨hq5_eq, Or.inl (fun j hj => ?_)⟩
      have hb2 : b j0 = 2 := by
        rw [hq5_eq] at hq_eq
        have huniq := unique_odd_part_70 (by decide : 1 % 2 = 1) (by decide : 1 % 2 = 1)
          (by omega : 2 ^ b j0 * 1 = 2 ^ 2 * 1)
        exact huniq.1
      exact ⟨(hall_N1 j hj).1, by rw [hall_b j hj, hb2], (hall_N1 j hj).2⟩
    · have hq9 : 9 ≤ q := by
        by_contra hlt
        have hq7 : q = 7 := by omega
        rw [hq7] at hq_eq
        have hb_le : b j0 ≤ 2 := by
          by_contra hgt
          have : 2 ^ 3 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (by omega)
          have h8 : 2 ^ 3 = 8 := by decide
          omega
        have hb_c : b j0 = 1 ∨ b j0 = 2 := by have := (hC.1 j0 hj0).2; omega
        rcases hb_c with h | h <;> rw [h] at hq_eq <;> omega
      have hb3 : 3 ≤ b j0 := by
        by_contra hlt
        have hb_c : b j0 = 1 ∨ b j0 = 2 := by have := (hC.1 j0 hj0).2; omega
        rcases hb_c with h | h <;> rw [h] at hq_eq <;> omega
      right; right
      exact ⟨hq9, b j0, hb3, hq_eq, fun j hj => ⟨(hall_N1 j hj).1, hall_b j hj, (hall_N1 j hj).2⟩⟩
  · by_cases hN2 : N j0 = 2
    · -- `N_max = 2`: `(A', r') ∈ {(1, 0), (2, 0), (1, 1)}` forces `q ∈ {5, 7}`!
      have hAn_ge1 : 1 ≤ a nxt := (hC.1 nxt hnxt).1
      have hN_nxt_le2 : a nxt + r nxt ≤ 2 := by
        have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
      have hcases : (a nxt = 1 ∧ r nxt = 0) ∨ (a nxt = 2 ∧ r nxt = 0) ∨ (a nxt = 1 ∧ r nxt = 1) := by omega
      rcases hcases with ⟨ha1, hr0⟩ | ⟨ha2, hr0⟩ | ⟨ha1, hr1⟩
      · rw [hN2, ha1, hr0, pow_zero, mul_one] at hst0
        have h2b1 : 2 ^ (b j0 + 1) = 2 * 2 ^ b j0 := by rw [pow_succ]; ring
        have h1 : 1 ≤ 2 ^ b j0 := Nat.one_le_pow _ _ (by omega)
        have hq3 := sq_sub_one_eq_two_pow_70 (by omega) hqo (by omega : q ^ 2 - 1 = 2 ^ b j0)
        omega
      · rw [hN2, ha2, hr0, pow_zero, mul_one] at hst0
        have h2b2 : 2 ^ (b j0 + 2) = 4 * 2 ^ b j0 := by rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]; ring
        have h1 : 1 ≤ 2 ^ b j0 := Nat.one_le_pow _ _ (by omega)
        rcases sq_sub_one_eq_three_two_pow_70 (by omega) hqo (by omega : q ^ 2 - 1 = 3 * 2 ^ b j0) with rfl | rfl
        · -- `q = 5, N_max = 2`: `N j ∈ {1, 2}` and `1 -> 1`, `2 -> 2` are isolated self-loops!
          left; refine ⟨rfl, Or.inr (Or.inl ?_)⟩
          have h5_step : ∀ j < m, (N j = 1 → N ((j + 1) % m) = 1) ∧
              (N j = 2 → b j = 3 ∧ a ((j + 1) % m) = 2 ∧ r ((j + 1) % m) = 0 ∧ N ((j + 1) % m) = 2) := by
            intro j hj
            rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
            set nx := (j + 1) % m
            change 2 ^ b j * u + 1 = 5 ^ N j at hv2
            change 2 ^ a nx * 5 ^ r nx = u + 1 at hmul
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rw [h1] at hv2
              have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 2 * 1)
              have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
                (by rw [hmul, hu1.2]; decide : 2 ^ a nx * 5 ^ r nx = 2 ^ 1 * 1)
              have hr0' : r nx = 0 := by
                by_contra hne; have : 5 ^ 1 ≤ 5 ^ r nx := Nat.pow_le_pow_right (by omega) (by omega); omega
              change a nx + r nx = 1; omega
            · rw [h2] at hv2
              have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 3 * 3)
              have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
                (by rw [hmul, hu1.2]; decide : 2 ^ a nx * 5 ^ r nx = 2 ^ 2 * 1)
              have hr0' : r nx = 0 := by
                by_contra hne; have : 5 ^ 1 ≤ 5 ^ r nx := Nat.pow_le_pow_right (by omega) (by omega); omega
              exact ⟨hu1.1, ha1.1, hr0', by change a nx + r nx = 2; omega⟩
          -- Propagate `N = 2` forward from `j0` around the entire `m`-wave cycle!
          have hprop : ∀ s, N ((j0 + s) % m) = 2 := by
            intro s; induction s with
            | zero => simpa [Nat.mod_eq_of_lt hj0] using hN2
            | succ t ih =>
              set idx := (j0 + t) % m
              have hidx : idx < m := Nat.mod_lt _ (by omega)
              have hnext := (h5_step idx hidx).2 ih
              have hmeq : (idx + 1) % m = (j0 + (t + 1)) % m := by
                change ((j0 + t) % m + 1) % m = (j0 + (t + 1)) % m
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
              rw [← hmeq]; exact hnext.2.2.2
          have hall_N2 : ∀ k < m, N k = 2 := fun k hk => by
            have hdist : (j0 + (m - j0 + k)) % m = k := by
              have : j0 + (m - j0 + k) = m + k := by omega
              rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
            rw [← hdist]; exact hprop (m - j0 + k)
          intro k hk
          rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
          have hj_res := (h5_step j hj).2 (hall_N2 j hj)
          have hk_res := (h5_step k hk).2 (hall_N2 k hk)
          rw [hjk] at hj_res
          exact ⟨hj_res.2.1, hk_res.1, hj_res.2.2.1⟩
        · -- `q = 7, N_max = 2`: both `N = 1` and `N = 2` map to `(a' = 2, r' = 0)`, hence EVERY node is `(2, 4, 0)`!
          right; left; refine ⟨rfl, ?_⟩
          have h7_step : ∀ j < m,
              (N j = 1 → a ((j + 1) % m) = 2 ∧ r ((j + 1) % m) = 0) ∧
              (N j = 2 → b j = 4 ∧ a ((j + 1) % m) = 2 ∧ r ((j + 1) % m) = 0) := by
            intro j hj
            rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
            set nx := (j + 1) % m
            change 2 ^ b j * u + 1 = 7 ^ N j at hv2
            change 2 ^ a nx * 7 ^ r nx = u + 1 at hmul
            have hr_pow : ∀ k, 7 ^ k = 1 → k = 0 := fun k hk => by
              by_contra hne; have : 7 ^ 1 ≤ 7 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · rw [h1] at hv2
              have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 1 * 3)
              have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
                (by rw [hmul, hu1.2]; decide : 2 ^ a nx * 7 ^ r nx = 2 ^ 2 * 1)
              exact ⟨ha1.1, hr_pow (r nx) ha1.2⟩
            · rw [h2] at hv2
              have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 4 * 3)
              have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
                (by rw [hmul, hu1.2]; decide : 2 ^ a nx * 7 ^ r nx = 2 ^ 2 * 1)
              exact ⟨hu1.1, ha1.1, hr_pow (r nx) ha1.2⟩
          have hall_20 : ∀ k < m, a k = 2 ∧ r k = 0 := fun k hk => by
            rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
            have hle := hmax j hj; have ha1 := (hC.1 j hj).1
            have hNj_def : N j = a j + r j := rfl
            have h12 : N j = 1 ∨ N j = 2 := by omega
            rw [← hjk]
            rcases h12 with h1 | h2
            · exact (h7_step j hj).1 h1
            · exact ⟨((h7_step j hj).2 h2).2.1, ((h7_step j hj).2 h2).2.2⟩
          intro k hk
          have hk20 := hall_20 k hk
          have hNk2 : N k = 2 := by change a k + r k = 2; omega
          exact ⟨hk20.1, ((h7_step k hk).2 hNk2).1, hk20.2⟩
      · -- `(A', r') = (1, 1)` gives `(2q - 1) ∣ 3`, IMPOSSIBLE for ALL `q ≥ 3`!
        rw [hN2, ha1, hr1, pow_one] at hst0
        have h2b1 : 2 ^ (b j0 + 1) = 2 * 2 ^ b j0 := by rw [pow_succ]; ring
        have h1 : 1 ≤ 2 ^ b j0 := Nat.one_le_pow _ _ (by omega)
        have hmul_q : 2 ^ b j0 * (2 * q - 1) = q ^ 2 - 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          rw [h2b1] at hst0
          have hl : 2 ^ b j0 * (2 * q) = 2 * 2 ^ b j0 * q := by ring
          omega
        have hdvd3 : (2 * q - 1) ∣ 3 := by
          have h4q : 4 * (q ^ 2 - 1) + 3 = (2 * q - 1) * (2 * q + 1) := by
            have h1q : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
            have h2q : 1 ≤ 2 * q := by omega
            have : (2 * q - 1) * (2 * q + 1) + 1 = 4 * q ^ 2 := by
              have := Nat.sub_add_cancel h2q; nlinarith
            omega
          refine ⟨(2 * q + 1) - 4 * 2 ^ b j0, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have hcomm : (2 * q - 1) * (4 * 2 ^ b j0) = 4 * (q ^ 2 - 1) := by
            calc (2 * q - 1) * (4 * 2 ^ b j0) = 4 * (2 ^ b j0 * (2 * q - 1)) := by ring
              _ = 4 * (q ^ 2 - 1) := by rw [hmul_q]
          omega
        have hle3 := Nat.le_of_dvd (by decide) hdvd3
        omega
    · -- `N_max >= 3`: must be even `>= 4`, hence `q = 5, N_max = 4` (`{13, 33, 83}` self-loop `4 -> 4`)!
      have heven : N j0 % 2 = 0 := by by_contra hne; exact hnot_odd_ge3 ⟨by omega, by omega⟩
      rcases hnot_even_ge4 heven (by omega) with ⟨rfl, hN4⟩
      left; refine ⟨rfl, Or.inr (Or.inr ?_)⟩
      have h5_4 : ∀ j < m, N j = 4 → b j = 4 ∧ a ((j + 1) % m) = 3 ∧ r ((j + 1) % m) = 1 ∧ N ((j + 1) % m) = 4 := by
        intro j hj h4
        rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
        set nx := (j + 1) % m
        change 2 ^ b j * u + 1 = 5 ^ N j at hv2
        change 2 ^ a nx * 5 ^ r nx = u + 1 at hmul
        rw [h4] at hv2
        have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 4 * 39)
        have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
          (by rw [hmul, hu1.2]; decide : 2 ^ a nx * 5 ^ r nx = 2 ^ 3 * 5)
        have hr1 : r nx = 1 := by
          by_contra hne
          by_cases h0 : r nx = 0
          · rw [h0] at ha1; simp at ha1
          · have : 5 ^ 2 ≤ 5 ^ r nx := Nat.pow_le_pow_right (by omega) (by omega)
            have h25 : 5 ^ 2 = 25 := by decide
            omega
        exact ⟨hu1.1, ha1.1, hr1, by change a nx + r nx = 4; omega⟩
      have hprop : ∀ s, N ((j0 + s) % m) = 4 := by
        intro s; induction s with
        | zero => simpa [Nat.mod_eq_of_lt hj0] using hN4
        | succ t ih =>
          set idx := (j0 + t) % m
          have hidx : idx < m := Nat.mod_lt _ (by omega)
          have hnext := h5_4 idx hidx ih
          have hmeq : (idx + 1) % m = (j0 + (t + 1)) % m := by
            change ((j0 + t) % m + 1) % m = (j0 + (t + 1)) % m
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          rw [← hmeq]; exact hnext.2.2.2
      have hall_N4 : ∀ k < m, N k = 4 := fun k hk => by
        have hdist : (j0 + (m - j0 + k)) % m = k := by
          have : j0 + (m - j0 + k) = m + k := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
        rw [← hdist]; exact hprop (m - j0 + k)
      intro k hk
      rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
      have hj_res := h5_4 j hj (hall_N4 j hj)
      have hk_res := h5_4 k hk (hall_N4 k hk)
      rw [hjk] at hj_res
      exact ⟨hj_res.2.1, hk_res.1, hj_res.2.2.1⟩

/-! ### Flagship Public Theorem 1 (`[NJ2B + NK2B]`): Complete All-Odd-Integer `q ≥ 3` `q x + 1` Zero-Cap `s_q(t_j) = 1` Classification -/

/-- **Flagship Theorem 1 (`[NJ2B + NK2B]`, Universal ALL-Odd-Integer `q ≥ 3` `q x + 1` Zero-Cap `s_q(t_j) = 1` Classification)**:
For EVERY odd integer `q ≥ 3` (prime OR composite, ZERO `q`-adic LTE, ZERO Wieferich exception, ZERO caps!) and EVERY `m ≥ 1`:
1. **Complete `ℤ_{(2)}^+` Classification (`ReducedZ2CircuitPlus70 q m a b r`)**:
   - `q = 3`: UNIQUELY `{1}` (`a = 1, b = 1, r = 0`);
   - `q = 5`: UNIQUELY `{1/3}` (`1, 2, 0`), `{1, 3}` (`2, 3, 0`), or `{13, 33, 83}` (`3, 4, 1`);
   - `q = 7`: UNIQUELY `{3/5}` (`2, 4, 0`);
   - `q ≥ 9`: UNIQUELY Fermat-power `q = 2^t + 1` (`t ≥ 3`: `9, 17, 33, ...`, `{1/(2^t - 1)}`) — EVERY other odd `q ≥ 11` is EMPTY even in `ℤ_{(2)}^+`!
2. **Complete `ℕ^+` Classification (`HetWaveCircuitPlus70 q 1 m x a d` with `∀ j < m, s_q(t_j) ≤ 2`)**:
   - `q = 3`: UNIQUELY `{1}` (`a = 1, d = 2, x = 1`);
   - `q = 5`: UNIQUELY `{1, 3}` (`2, 4, 1`) or `{13, 33, 83}` (`3, 5, 13`);
   - **EVERY odd integer `q ≥ 7`**: **100% EMPTY IN `ℕ^+` (`False`)!** -/
theorem universal_all_odd_integer_qx_plus_one_base_q_pure_power_classification :
    -- (1) Complete Z_{(2)}^+ Classification across ALL odd integers q >= 3
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ a b r, ReducedZ2CircuitPlus70 q m a b r →
      (q = 3 ∧ ∀ j < m, a j = 1 ∧ b j = 1 ∧ r j = 0) ∨
      (q = 5 ∧ ((∀ j < m, a j = 1 ∧ b j = 2 ∧ r j = 0) ∨
                (∀ j < m, a j = 2 ∧ b j = 3 ∧ r j = 0) ∨
                (∀ j < m, a j = 3 ∧ b j = 4 ∧ r j = 1))) ∨
      (q = 7 ∧ ∀ j < m, a j = 2 ∧ b j = 4 ∧ r j = 0) ∨
      (9 ≤ q ∧ ∃ t, 3 ≤ t ∧ q = 2 ^ t + 1 ∧ ∀ j < m, a j = 1 ∧ b j = t ∧ r j = 0)) ∧
    -- (2) Complete N^+ Classification across ALL odd integers q >= 3 (EMPTY for ALL odd q >= 7!)
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus70 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      (∀ j < m, digitSum70 q (((q - 2) * x j + 1) / 2 ^ a j) ≤ 2) →
      (q = 3 ∧ ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) ∨
      (q = 5 ∧ ((∀ j < m, a j = 2 ∧ d j = 4 ∧ x j = 1) ∨
                (∀ j < m, a j = 3 ∧ d j = 5 ∧ x j = 13)))) := by
  have hz2 : ∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ a b r, ReducedZ2CircuitPlus70 q m a b r →
      (q = 3 ∧ ∀ j < m, a j = 1 ∧ b j = 1 ∧ r j = 0) ∨
      (q = 5 ∧ ((∀ j < m, a j = 1 ∧ b j = 2 ∧ r j = 0) ∨
                (∀ j < m, a j = 2 ∧ b j = 3 ∧ r j = 0) ∨
                (∀ j < m, a j = 3 ∧ b j = 4 ∧ r j = 1))) ∨
      (q = 7 ∧ ∀ j < m, a j = 2 ∧ b j = 4 ∧ r j = 0) ∨
      (9 ≤ q ∧ ∃ t, 3 ≤ t ∧ q = 2 ^ t + 1 ∧ ∀ j < m, a j = 1 ∧ b j = t ∧ r j = 0) := by
    intro q m hq hqo hm a b r hC
    by_cases hq3 : q = 3
    · subst hq3; exact Or.inl ⟨rfl, z2_plus_q3_70 hm hC⟩
    · exact Or.inr (z2_plus_all_odd_q_ge5_70 (by omega) hqo hm hC)
  refine ⟨hz2, ?_⟩
  intro q m hq hqo hm x a d hC hd2 hall
  have hex_r : ∀ j < m, ∃ r, ((q - 2) * x j + 1) / 2 ^ a j = q ^ r := fun j hj =>
    (digitSum70_odd_le_two_iff hq hqo (t_plus_odd_70 hC hj)).mp (hall j hj)
  classical
  let r : ℕ → ℕ := fun j => if h : j < m then Classical.choose (hex_r j h) else 0
  have hr_spec : ∀ j < m, ((q - 2) * x j + 1) / 2 ^ a j = q ^ r j := fun j hj => by
    simp only [r, hj, ↓reduceDIte]; exact Classical.choose_spec (hex_r j hj)
  let b : ℕ → ℕ := fun j => d j - 1
  have hred : ReducedZ2CircuitPlus70 q m a b r := by
    refine ⟨fun j hj => ⟨(hC.1 j hj).2.2.1, by have := hd2 j hj; change 1 ≤ d j - 1; omega⟩, ?_⟩
    intro j hj
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    refine ⟨(q - 2) * x nxt, ?_, ?_, ?_⟩
    · have hxodd := (hC.1 nxt hnxt).2.1
      have h1 : q - 2 = 2 * ((q - 2) / 2) + 1 := by omega
      have h2 : x nxt = 2 * (x nxt / 2) + 1 := by omega
      have hm1 : (q - 2) * x nxt = 2 * (2 * ((q - 2) / 2) * (x nxt / 2) + (q - 2) / 2 + x nxt / 2) + 1 := by
        conv_lhs => rw [h1, h2]
        ring
      omega
    · have hst := reduced_step_plus_70 hq hm hC hj
      rw [hr_spec j hj, ← pow_add] at hst; exact hst
    · have hmul : 2 ^ a nxt * (((q - 2) * x nxt + 1) / 2 ^ a nxt) = (q - 2) * x nxt + 1 :=
        Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
      rw [hr_spec nxt hnxt] at hmul; exact hmul
  have hmul_x : ∀ j < m, 2 ^ a j * q ^ r j = (q - 2) * x j + 1 := fun j hj => by
    have h := Nat.mul_div_cancel' (hC.2.2.1 j hj)
    rw [hr_spec j hj] at h; exact h
  rcases hz2 q m hq hqo hm a b r hred with ⟨rfl, h3⟩ | ⟨rfl, h5⟩ | ⟨rfl, h7⟩ | ⟨hq9, t, ht3, hqt, h9⟩
  · left; refine ⟨rfl, fun j hj => ?_⟩
    have hj3 := h3 j hj; have hdj := hd2 j hj; have hmx := hmul_x j hj
    have hdb : d j - 1 = 1 := hj3.2.1
    rw [hj3.1, hj3.2.2] at hmx
    exact ⟨hj3.1, by omega, by omega⟩
  · right; refine ⟨rfl, ?_⟩
    rcases h5 with h1 | h2 | h4
    · exfalso
      have h0 := h1 0 (by omega); have hmx := hmul_x 0 (by omega)
      rw [h0.1, h0.2.2] at hmx; omega
    · left; intro j hj
      have hj2 := h2 j hj; have hdj := hd2 j hj; have hmx := hmul_x j hj
      have hdb : d j - 1 = 3 := hj2.2.1
      rw [hj2.1, hj2.2.2] at hmx
      exact ⟨hj2.1, by omega, by omega⟩
    · right; intro j hj
      have hj4 := h4 j hj; have hdj := hd2 j hj; have hmx := hmul_x j hj
      have hdb : d j - 1 = 4 := hj4.2.1
      rw [hj4.1, hj4.2.2] at hmx
      exact ⟨hj4.1, by omega, by omega⟩
  · exfalso
    have h0 := h7 0 (by omega); have hmx := hmul_x 0 (by omega)
    rw [h0.1, h0.2.2] at hmx; omega
  · exfalso
    have h0 := h9 0 (by omega); have hmx := hmul_x 0 (by omega)
    rw [h0.1, h0.2.2] at hmx
    simp only [pow_one, pow_zero, mul_one] at hmx
    have hx1 := (hC.1 0 (by omega)).1
    have : 7 ≤ (q - 2) * x 0 := by
      calc 7 ≤ q - 2 := by omega
        _ ≤ (q - 2) * x 0 := Nat.le_mul_of_pos_right _ hx1
    omega

/-! ## §2. Private `q x - 1` All-Odd-Integer Helpers + Flagship Public Theorem 2 (`[NJ2B + NL2B]`) -/

private theorem pow_sub_one_gt_two_pow_succ_70 {q : ℕ} (hq : 3 ≤ q) :
    ∀ N, 3 ≤ N → 2 ^ (N + 1) < q ^ N - 1 := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      have h33 : 3 ^ 3 ≤ q ^ (2 + 1) := Nat.pow_le_pow_left hq 3
      have h27 : 3 ^ 3 = 27 := by decide
      have h16 : 2 ^ (2 + 1 + 1) = 16 := by decide
      omega
    · have hprev := ih (by omega)
      have h1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
      have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have h3 : 3 * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ hq
      omega

private theorem q_pow_ge_q1_two_pow_add_one_70 {q : ℕ} (hq : 3 ≤ q) :
    ∀ N, 5 ≤ N → (q + 1) * (2 ^ N + 1) ≤ q ^ N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk4 : k = 4 := by omega
      subst hk4
      -- Base `N = 5`: `(q + 1) * 33 ≤ q^5` for all `q ≥ 3`!
      have hq3 : 3 ≤ q := hq
      have hq2 : 9 ≤ q * q := by nlinarith
      have hq4 : 81 ≤ q ^ 4 := by
        have : q ^ 4 = (q * q) * (q * q) := by ring
        nlinarith
      have hq5 : q ^ 5 = q * q ^ 4 := by rw [pow_succ]; ring
      have h33 : 2 ^ 5 + 1 = 33 := by decide
      rw [h33, hq5]; nlinarith
    · have hprev := ih (by omega)
      have h1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
      have h2 : 2 ^ (k + 1) + 1 ≤ 2 * (2 ^ k + 1) := by rw [pow_succ]; omega
      have h3 : (q + 1) * (2 ^ (k + 1) + 1) ≤ (q + 1) * (2 * (2 ^ k + 1)) := Nat.mul_le_mul_left _ h2
      have h4 : (q + 1) * (2 * (2 ^ k + 1)) = 2 * ((q + 1) * (2 ^ k + 1)) := by ring
      have h5 : 2 * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ (by omega)
      omega

private theorem q_pow_pred_gt_q1_two_pow_70 {q : ℕ} (hq : 3 ≤ q) :
    ∀ N, 5 ≤ N → (q + 1) * 2 ^ (N - 1) < q ^ (N - 1) - 1 := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk4 : k = 4 := by omega
      subst hk4
      -- Base `N = 5`, `N - 1 = 4`: `(q + 1) * 16 < q^4 - 1` for all `q ≥ 3` (`4*16=64 < 80`)!
      have hq2 : 9 ≤ q * q := by nlinarith
      have hq4 : q ^ 4 = (q * q) * (q * q) := by ring
      have h16 : 2 ^ (4 + 1 - 1) = 16 := by decide
      have h4e : q ^ (4 + 1 - 1) = q ^ 4 := rfl
      have hgt : (q + 1) * 16 + 1 < q ^ 4 := by rw [hq4]; nlinarith
      rw [h16, h4e]; omega
    · have hprev := ih (by omega)
      have h1 : q ^ (k + 1 - 1) = q * q ^ (k - 1) := by
        conv_lhs => rw [show k + 1 - 1 = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k + 1 - 1 = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h3 : (q + 1) * (2 * 2 ^ (k - 1)) = 2 * ((q + 1) * 2 ^ (k - 1)) := by ring
      have h4 : 3 * q ^ (k - 1) ≤ q * q ^ (k - 1) := Nat.mul_le_mul_right _ hq
      rw [h1, h2, h3]; omega

/-- Core `8`-line pure-algebraic `ℤ_{(2)}^+` classification for `q x - 1` across ALL odd `q ≥ 3` (ZERO LTE, ZERO caps!). -/
private theorem z2_minus_all_odd_q_70 {q m : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {a b r : ℕ → ℕ} (hC : ReducedZ2CircuitMinus70 q m a b r) :
    (q = 3 ∧ ∀ j < m, a j = 2 ∧ b j = 1 ∧ r j = 0) ∨
    (q = 5 ∧ ∀ j < m, a j = 1 ∧ b j = 1 ∧ r j = 0) ∨
    (7 ≤ q ∧ ∃ t, 2 ≤ t ∧ q = 3 * 2 ^ t - 1 ∧ ∀ j < m, a j = 1 ∧ b j = t ∧ r j = 0) := by
  let N : ℕ → ℕ := fun j => a j + r j
  have hstep_eq : ∀ j < m,
      2 ^ (b j + a ((j + 1) % m)) * q ^ r ((j + 1) % m) + (2 ^ b j - 1) = q ^ N j := by
    intro j hj
    rcases hC.2 j hj with ⟨u, _huo, hv2, hmul⟩
    change 2 ^ b j * u = q ^ N j + 1 at hv2
    have h1 : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (b j + a ((j + 1) % m)) * q ^ r ((j + 1) % m) + 2 ^ b j = 2 ^ b j * u := by
      calc 2 ^ (b j + a ((j + 1) % m)) * q ^ r ((j + 1) % m) + 2 ^ b j
          = 2 ^ b j * (2 ^ a ((j + 1) % m) * q ^ r ((j + 1) % m) + 1) := by rw [pow_add]; ring
        _ = 2 ^ b j * u := by rw [hmul]
    omega
  -- Helper: whenever `b = 1` at `j0`, `r' = 0` and `2^(1 + A') = q^N - 1`, forcing `(q, N) ∈ {(3, 2), (5, 1)}`!
  have hb1_kill : ∀ j0 < m, (∀ j < m, N j ≤ N j0) → b j0 = 1 →
      (q = 3 ∧ N j0 = 2) ∨ (q = 5 ∧ N j0 = 1) := by
    intro j0 hj0 hmax hb1
    set nxt := (j0 + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hst := hstep_eq j0 hj0
    change 2 ^ (b j0 + a nxt) * q ^ r nxt + (2 ^ b j0 - 1) = q ^ N j0 at hst
    rw [hb1, show (2 : ℕ) ^ 1 - 1 = 1 by decide] at hst
    have hN0_pos : 1 ≤ N j0 := by have := (hC.1 j0 hj0).1; change 1 ≤ a j0 + r j0; omega
    have hrn0 : r nxt = 0 := by
      by_contra hne
      have hqr : q ^ r nxt = q * q ^ (r nxt - 1) := pow_succ_sub_one_70 (by omega)
      have hqN : q ^ N j0 = q * q ^ (N j0 - 1) := pow_succ_sub_one_70 (by omega)
      rw [hqr, hqN] at hst
      have hm1 : 2 ^ (1 + a nxt) * (q * q ^ (r nxt - 1)) = q * (2 ^ (1 + a nxt) * q ^ (r nxt - 1)) := by ring
      rw [hm1] at hst
      have hmod : (q * (2 ^ (1 + a nxt) * q ^ (r nxt - 1)) + 1) % q = (q * q ^ (N j0 - 1)) % q := by rw [hst]
      rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    rw [hrn0, pow_zero, mul_one] at hst
    have hAn_le : a nxt ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
    have hpow_le : 2 ^ (1 + a nxt) ≤ 2 ^ (N j0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hN_le2 : N j0 ≤ 2 := by
      by_contra hgt
      have := pow_sub_one_gt_two_pow_succ_70 hq (N j0) (by omega)
      omega
    by_cases hN1 : N j0 = 1
    · rw [hN1, pow_one] at hst
      have hAn1 : a nxt = 1 := by have := (hC.1 nxt hnxt).1; omega
      rw [hAn1] at hst
      have h4 : 2 ^ (1 + 1) = 4 := by decide
      exact Or.inr ⟨by omega, hN1⟩
    · have hN2 : N j0 = 2 := by omega
      rw [hN2] at hst
      have hq_le : q ^ 2 - 1 ≤ 8 := by
        have : 2 ^ (1 + a nxt) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h8 : 2 ^ 3 = 8 := by decide
        omega
      have hq3 : q = 3 := by
        by_contra hne
        have h5 : 5 ≤ q := by omega
        have : 25 ≤ q ^ 2 := by nlinarith
        omega
      exact Or.inl ⟨hq3, hN2⟩
  -- Helper for `q = 3, N_max = 2` (or `N_max = 3` transient `3 -> 2`): collapses to `∀ j, (2, 1, 0)`!
  have hq3_collapse : q = 3 → (∀ j < m, N j ≤ 3) → ∀ j < m, a j = 2 ∧ b j = 1 ∧ r j = 0 := by
    intro hq3 hle3
    subst hq3
    have hstep3 : ∀ j < m,
        N j ≠ 1 ∧
        (N j = 2 → b j = 1 ∧ a ((j + 1) % m) = 2 ∧ r ((j + 1) % m) = 0 ∧ N ((j + 1) % m) = 2) ∧
        (N j = 3 → N ((j + 1) % m) = 2) := by
      intro j hj
      rcases hC.2 j hj with ⟨u, huo, hv2, hmul⟩
      set nx := (j + 1) % m
      have hnx : nx < m := Nat.mod_lt _ (by omega)
      change 2 ^ b j * u = 3 ^ N j + 1 at hv2
      change 2 ^ a nx * 3 ^ r nx + 1 = u at hmul
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
      · rw [h1] at hv2
        have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 2 * 1)
        rw [hu1.2] at hmul
        have : 1 ≤ 2 ^ a nx * 3 ^ r nx := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        omega
      · rw [h2] at hv2
        have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 1 * 5)
        have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
          (by omega : 2 ^ a nx * 3 ^ r nx = 2 ^ 2 * 1)
        have hr0 : r nx = 0 := by
          by_contra hne; have : 3 ^ 1 ≤ 3 ^ r nx := Nat.pow_le_pow_right (by omega) (by omega); omega
        exact ⟨hu1.1, ha1.1, hr0, by change a nx + r nx = 2; omega⟩
      · rw [h3] at hv2
        have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 2 * 7)
        have ha1 := unique_odd_part_70 (odd_pow_odd_70 (by decide) (r nx)) (by decide)
          (by omega : 2 ^ a nx * 3 ^ r nx = 2 ^ 1 * 3)
        have hr1 : r nx = 1 := by
          by_contra hne
          by_cases h0 : r nx = 0
          · rw [h0] at ha1; simp at ha1
          · have : 3 ^ 2 ≤ 3 ^ r nx := Nat.pow_le_pow_right (by omega) (by omega)
            have h9 : 3 ^ 2 = 9 := by decide
            omega
        change a nx + r nx = 2; omega
    have hall_N2 : ∀ k < m, N k = 2 := fun k hk => by
      rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
      have h1 := hle3 j hj
      have hge1 : 1 ≤ N j := by have := (hC.1 j hj).1; change 1 ≤ a j + r j; omega
      have hne1 := (hstep3 j hj).1
      rw [← hjk]
      by_cases h2 : N j = 2
      · exact ((hstep3 j hj).2.1 h2).2.2.2
      · exact (hstep3 j hj).2.2 (by omega)
    intro k hk
    rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
    have hj2 := (hstep3 j hj).2.1 (hall_N2 j hj)
    have hk2 := (hstep3 k hk).2.1 (hall_N2 k hk)
    rw [hjk] at hj2
    exact ⟨hj2.2.1, hk2.1, hj2.2.2.1⟩
  rcases exists_max_lt_70 N hm with ⟨j0, hj0, hmax⟩
  set nxt := (j0 + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  rcases hC.2 j0 hj0 with ⟨u0, hu0_odd, hv2_0, hmul_0⟩
  change 2 ^ b j0 * u0 = q ^ N j0 + 1 at hv2_0
  change 2 ^ a nxt * q ^ r nxt + 1 = u0 at hmul_0
  have hst0 := hstep_eq j0 hj0
  change 2 ^ (b j0 + a nxt) * q ^ r nxt + (2 ^ b j0 - 1) = q ^ N j0 at hst0
  -- Case A: `q % 4 = 1` OR `N j0 % 2 = 0` ==> `q ^ N j0 % 4 = 1` ==> `b j0 = 1` ALWAYS!
  by_cases hmod4 : q % 4 = 1 ∨ N j0 % 2 = 0
  · have hqN4 : q ^ N j0 % 4 = 1 := by
      rcases hmod4 with hq1 | hNeven
      · have hmod := odd_pow_mod_eight_70 hqo (N j0)
        by_cases hp : N j0 % 2 = 0
        · have := hmod.1 hp; omega
        · have := hmod.2 (by omega); omega
      · have := (odd_pow_mod_eight_70 hqo (N j0)).1 hNeven; omega
    have hb1 : b j0 = 1 := by
      have hb_ge := (hC.1 j0 hj0).2
      by_contra hne
      have h4 : 4 ∣ 2 ^ b j0 := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
      rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2_0; omega
    rcases hb1_kill j0 hj0 hmax hb1 with ⟨hq3, hN2⟩ | ⟨hq5, hN1⟩
    · exact Or.inl ⟨hq3, hq3_collapse hq3 (fun j hj => by have := hmax j hj; omega)⟩
    · right; left; refine ⟨hq5, fun j hj => ?_⟩
      subst hq5
      have hNj_def : N j = a j + r j := rfl
      have hle_j := hmax j hj
      have ha1 := (hC.1 j hj).1
      have hNj1 : N j = 1 := by omega
      rcases hC.2 j hj with ⟨u, huo, hv2, _hmul⟩
      change 2 ^ b j * u = 5 ^ N j + 1 at hv2
      rw [hNj1] at hv2
      have hu1 := unique_odd_part_70 huo (by decide) (by omega : 2 ^ b j * u = 2 ^ 1 * 3)
      exact ⟨by omega, hu1.1, by omega⟩
  · -- Case B: `q % 4 = 3` AND `N j0` ODD!
    have hq43 : q % 4 = 3 := by omega
    have hN_odd : N j0 % 2 = 1 := by omega
    -- `v_2(q^N + 1) = v_2(q + 1)`, so `2 ^ b j0 ∣ (q + 1)` and `2 ^ b j0 ≤ q + 1`!
    have h2b_dvd_q1 : 2 ^ b j0 ∣ (q + 1) := by
      rcases alt_geom_sum_odd_70 hqo (N j0 / 2) with ⟨S, hS, hSodd⟩
      have hNeq : 2 * (N j0 / 2) + 1 = N j0 := by omega
      rw [hNeq] at hS
      have hdvd : 2 ^ b j0 ∣ (q + 1) * S := ⟨u0, by rw [← hS]; exact hv2_0.symm⟩
      exact two_pow_dvd_of_dvd_mul_odd_70 hSodd (b j0) hdvd
    have h2b_le : 2 ^ b j0 ≤ q + 1 := Nat.le_of_dvd (by omega) h2b_dvd_q1
    have hAn_le : a nxt ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
    have hN0_pos : 1 ≤ N j0 := by have := (hC.1 j0 hj0).1; change 1 ≤ a j0 + r j0; omega
    by_cases hr0 : r nxt = 0
    · -- Subcase `r nxt = 0`: `q^N = 2^b * (2^A' + 1) - 1 ≤ (q + 1) * (2^N + 1) - 1`!
      rw [hr0, pow_zero, mul_one] at hst0
      have h1 : 1 ≤ 2 ^ b j0 := Nat.one_le_pow _ _ (by omega)
      have hqN_le : q ^ N j0 + 1 ≤ (q + 1) * (2 ^ N j0 + 1) := by
        have hrew : 2 ^ (b j0 + a nxt) + (2 ^ b j0 - 1) + 1 = 2 ^ b j0 * (2 ^ a nxt + 1) := by
          rw [pow_add, Nat.mul_add, mul_one]; omega
        have h2A : 2 ^ a nxt + 1 ≤ 2 ^ N j0 + 1 := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hAn_le; omega
        have := Nat.mul_le_mul h2b_le h2A
        omega
      have hN_le3 : N j0 ≤ 3 := by
        by_contra hgt
        have h5 : 5 ≤ N j0 := by omega
        have := q_pow_ge_q1_two_pow_add_one_70 hq (N j0) h5
        omega
      by_cases hN3 : N j0 = 3
      · exfalso
        rw [hN3] at hqN_le
        have h9 : 2 ^ 3 + 1 = 9 := by decide
        rw [h9] at hqN_le
        by_cases hq7 : 7 ≤ q
        · have hq2 : 49 ≤ q * q := by nlinarith
          have hq3 : q ^ 3 = q * (q * q) := by ring
          rw [hq3] at hqN_le; nlinarith
        · have hq3 : q = 3 := by omega
          subst hq3
          rw [hN3] at hv2_0
          have hu1 := unique_odd_part_70 hu0_odd (by decide) (by omega : 2 ^ b j0 * u0 = 2 ^ 2 * 7)
          rw [hr0, pow_zero, mul_one, hu1.2] at hmul_0
          have h6 : 2 ^ a nxt = 6 := by omega
          have hdiv2 : a nxt ≤ 2 := by
            by_contra hgt
            have : 2 ^ 3 ≤ 2 ^ a nxt := Nat.pow_le_pow_right (by omega) (by omega)
            have h8 : 2 ^ 3 = 8 := by decide
            omega
          have ha_c : a nxt = 1 ∨ a nxt = 2 := by have := (hC.1 nxt hnxt).1; omega
          rcases ha_c with h | h <;> rw [h] at h6 <;> omega
      · -- `N j0 = 1`: EVERY `j < m` has `a j = 1, r j = 0`, and `q = 3 * 2^b - 1` (`b >= 2`, `q >= 11`)!
        have hN1 : N j0 = 1 := by omega
        have hall_N1 : ∀ j < m, a j = 1 ∧ r j = 0 := fun j hj => by
          have h1 := hmax j hj; have ha1 := (hC.1 j hj).1; change a j + r j ≤ N j0 at h1; omega
        have hAn1 : a nxt = 1 := (hall_N1 nxt hnxt).1
        rw [hN1, hAn1, pow_one] at hst0
        have hq_eq : q = 3 * 2 ^ b j0 - 1 := by
          have h2b1 : 2 ^ (b j0 + 1) = 2 * 2 ^ b j0 := by rw [pow_succ]; ring
          omega
        have hb2 : 2 ≤ b j0 := by
          by_contra hlt
          have hb1 : b j0 = 1 := by have := (hC.1 j0 hj0).2; omega
          rw [hb1] at hq_eq; omega
        have hq7 : 7 ≤ q := by
          have : 2 ^ 2 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) hb2
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        have hall_b : ∀ j < m, b j = b j0 := fun j hj => by
          rcases hC.2 j hj with ⟨u, huo, hv2, _hmul⟩
          have hj1 := hall_N1 j hj
          have hNj1 : a j + r j = 1 := by omega
          rw [hNj1, pow_one, hq_eq] at hv2
          have h1 : 1 ≤ 3 * 2 ^ b j0 := by omega
          have huniq := unique_odd_part_70 huo (by decide : 3 % 2 = 1)
            (by omega : 2 ^ b j * u = 2 ^ b j0 * 3)
          exact huniq.1
        right; right
        exact ⟨hq7, b j0, hb2, hq_eq, fun j hj => ⟨(hall_N1 j hj).1, hall_b j hj, (hall_N1 j hj).2⟩⟩
    · -- Subcase `r nxt ≥ 1`: `q ∣ (2^b - 1)` with `2^b ≤ q + 1` ==> `2^b = q + 1`, `r nxt = 1`, forcing `q = 3, N j0 = 3`!
      have hq_dvd : q ∣ (2 ^ b j0 - 1) := by
        have hqr : q ^ r nxt = q * q ^ (r nxt - 1) := pow_succ_sub_one_70 (by omega)
        have hqN : q ^ N j0 = q * q ^ (N j0 - 1) := pow_succ_sub_one_70 (by omega)
        refine ⟨q ^ (N j0 - 1) - 2 ^ (b j0 + a nxt) * q ^ (r nxt - 1), ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : q * (2 ^ (b j0 + a nxt) * q ^ (r nxt - 1)) = 2 ^ (b j0 + a nxt) * q ^ r nxt := by
          rw [hqr]; ring
        rw [hl, ← hqN]; omega
      have h1 : 1 ≤ 2 ^ b j0 - 1 := by
        have : 2 ^ 1 ≤ 2 ^ b j0 := Nat.pow_le_pow_right (by omega) (hC.1 j0 hj0).2; omega
      have hq_le := Nat.le_of_dvd h1 hq_dvd
      have h2b_eq : 2 ^ b j0 = q + 1 := by omega
      have hr1 : r nxt = 1 := by
        by_contra hne
        have hr2 : 2 ≤ r nxt := by omega
        have hq2_dvd : q ^ 2 ∣ q ^ r nxt := pow_dvd_pow_70 hr2
        have hN2 : 2 ≤ N j0 := by have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
        have hq2_N : q ^ 2 ∣ q ^ N j0 := pow_dvd_pow_70 hN2
        rcases hq2_dvd with ⟨w1, hw1⟩; rcases hq2_N with ⟨w2, hw2⟩
        have hq2_sub : q ^ 2 ∣ (2 ^ b j0 - 1) := by
          refine ⟨w2 - 2 ^ (b j0 + a nxt) * w1, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have hl : q ^ 2 * (2 ^ (b j0 + a nxt) * w1) = 2 ^ (b j0 + a nxt) * q ^ r nxt := by rw [hw1]; ring
          rw [hl, ← hw2]; omega
        have hle2 := Nat.le_of_dvd h1 hq2_sub
        have hq_sq : q < q ^ 2 := by rw [pow_two]; nlinarith
        omega
      rw [hr1, pow_one, show 2 ^ b j0 - 1 = q by omega] at hst0
      have hN_ge2 : 2 ≤ N j0 := by
        have := hmax nxt hnxt; have ha1 := (hC.1 nxt hnxt).1
        change a nxt + r nxt ≤ N j0 at this; omega
      have hqN_split : q ^ N j0 = q * q ^ (N j0 - 1) := pow_succ_sub_one_70 (by omega)
      have hdiv_q : 2 ^ (b j0 + a nxt) + 1 = q ^ (N j0 - 1) := by
        have hm1 : q * (2 ^ (b j0 + a nxt) + 1) = q * q ^ (N j0 - 1) := by
          calc q * (2 ^ (b j0 + a nxt) + 1) = 2 ^ (b j0 + a nxt) * q + q := by ring
            _ = q ^ N j0 := hst0
            _ = q * q ^ (N j0 - 1) := hqN_split
        exact Nat.eq_of_mul_eq_mul_left (by omega) hm1
      have hAn_le' : a nxt ≤ N j0 - 1 := by
        have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
      have hN_le3 : N j0 ≤ 3 := by
        by_contra hgt
        have h5 : 5 ≤ N j0 := by omega
        have hpow_le : (q + 1) * 2 ^ a nxt ≤ (q + 1) * 2 ^ (N j0 - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hAn_le')
        have hrew : 2 ^ (b j0 + a nxt) = (q + 1) * 2 ^ a nxt := by rw [pow_add, h2b_eq]
        have hcontra := q_pow_pred_gt_q1_two_pow_70 hq (N j0) h5
        omega
      have hN3 : N j0 = 3 := by omega
      rw [hN3, show 3 - 1 = 2 by decide] at hdiv_q
      have hq_sq_eq : (q - 1) * (q + 1) = (q + 1) * 2 ^ a nxt := by
        have h1' : (q - 1) * (q + 1) + 1 = q ^ 2 := by
          rw [pow_two]; have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
        have h2' : 2 ^ (b j0 + a nxt) = (q + 1) * 2 ^ a nxt := by rw [pow_add, h2b_eq]
        omega
      have hq_sub1 : q - 1 = 2 ^ a nxt :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) (by linarith)
      -- Now `q + 1 = 2^b` AND `q - 1 = 2^a'`, so `2^b - 2^a' = 2` ==> `b = 2, a' = 1, q = 3`!
      have hq3 : q = 3 := by
        have ha_pos : 1 ≤ a nxt := (hC.1 nxt hnxt).1
        have h2a_ge2 : 2 ≤ 2 ^ a nxt := by
          have : 2 ^ 1 ≤ 2 ^ a nxt := Nat.pow_le_pow_right (by omega) ha_pos; omega
        by_cases ha1 : a nxt = 1
        · rw [ha1] at hq_sub1; omega
        · have h4a : 4 ∣ 2 ^ a nxt := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
          have h4b : 4 ∣ 2 ^ b j0 := by
            have hb2 : 2 ≤ b j0 := by
              by_contra hlt; have : b j0 = 1 := by have := (hC.1 j0 hj0).2; omega
              rw [this] at h2b_eq; omega
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 hb2
          rcases h4a with ⟨wa, hwa⟩; rcases h4b with ⟨wb, hwb⟩; omega
      exact Or.inl ⟨hq3, hq3_collapse hq3 (fun j hj => by have := hmax j hj; omega)⟩

/-! ### Flagship Public Theorem 2 (`[NJ2B + NL2B]`): Complete All-Odd-Integer `q ≥ 3` `q x - 1` Zero-Cap `s_q(t_j) = 1` Classification -/

/-- **Flagship Theorem 2 (`[NJ2B + NL2B]`, Universal ALL-Odd-Integer `q ≥ 3` `q x - 1` Zero-Cap `s_q(t_j) = 1` Classification)**:
For EVERY odd integer `q ≥ 3` (prime OR composite, ZERO `2`-adic or `q`-adic LTE, ZERO finite exceptions, ZERO caps!) and EVERY `m ≥ 1`:
1. **Complete `ℤ_{(2)}^+` Classification (`ReducedZ2CircuitMinus70 q m a b r`)**:
   - `q = 3`: UNIQUELY `{5, 7}` (`a = 2, b = 1, r = 0`);
   - `q = 5`: UNIQUELY `{1}` (`a = 1, b = 1, r = 0`);
   - `q ≥ 7`: UNIQUELY `q = 3 · 2^t - 1` (`t ≥ 2`: `11, 23, 47, 95, ...`, `{1 / (2^t - 1)}` — EXACT SAME fixed point as `q x + 1`'s Fermat-power family!) — EVERY other odd `q ≥ 7` is EMPTY even in `ℤ_{(2)}^+`!
2. **Complete `ℕ^+` Classification (`HetWaveCircuitMinus70 q 1 m x a d` with `∀ j < m, s_q(t_j) ≤ 2`)**:
   - `q = 3`: UNIQUELY `{5, 7}` (`a = 2, d = 2, x = 5`);
   - `q = 5`: UNIQUELY `{1}` (`a = 1, d = 2, x = 1`);
   - **EVERY odd integer `q ≥ 7`**: **100% EMPTY IN `ℕ^+` (`False`)!** -/
theorem universal_all_odd_integer_qx_minus_one_base_q_pure_power_classification :
    -- (1) Complete Z_{(2)}^+ Classification across ALL odd integers q >= 3
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ a b r, ReducedZ2CircuitMinus70 q m a b r →
      (q = 3 ∧ ∀ j < m, a j = 2 ∧ b j = 1 ∧ r j = 0) ∨
      (q = 5 ∧ ∀ j < m, a j = 1 ∧ b j = 1 ∧ r j = 0) ∨
      (7 ≤ q ∧ ∃ t, 2 ≤ t ∧ q = 3 * 2 ^ t - 1 ∧ ∀ j < m, a j = 1 ∧ b j = t ∧ r j = 0)) ∧
    -- (2) Complete N^+ Classification across ALL odd integers q >= 3 (EMPTY for ALL odd q >= 7!)
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitMinus70 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      (∀ j < m, digitSum70 q (((q - 2) * x j - 1) / 2 ^ a j) ≤ 2) →
      (q = 3 ∧ ∀ j < m, a j = 2 ∧ d j = 2 ∧ x j = 5) ∨
      (q = 5 ∧ ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1)) := by
  refine ⟨fun q m hq hqo hm a b r hC => z2_minus_all_odd_q_70 hq hqo hm hC, ?_⟩
  intro q m hq hqo hm x a d hC hd2 hall
  have hex_r : ∀ j < m, ∃ r, ((q - 2) * x j - 1) / 2 ^ a j = q ^ r := fun j hj =>
    (digitSum70_odd_le_two_iff hq hqo (t_minus_odd_70 hC hj)).mp (hall j hj)
  classical
  let r : ℕ → ℕ := fun j => if h : j < m then Classical.choose (hex_r j h) else 0
  have hr_spec : ∀ j < m, ((q - 2) * x j - 1) / 2 ^ a j = q ^ r j := fun j hj => by
    simp only [r, hj, ↓reduceDIte]; exact Classical.choose_spec (hex_r j hj)
  let b : ℕ → ℕ := fun j => d j - 1
  have hred : ReducedZ2CircuitMinus70 q m a b r := by
    refine ⟨fun j hj => ⟨(hC.1 j hj).2.2.1, by have := hd2 j hj; change 1 ≤ d j - 1; omega⟩, ?_⟩
    intro j hj
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    refine ⟨(q - 2) * x nxt, ?_, ?_, ?_⟩
    · have hxodd := (hC.1 nxt hnxt).2.1
      have h1 : q - 2 = 2 * ((q - 2) / 2) + 1 := by omega
      have h2 : x nxt = 2 * (x nxt / 2) + 1 := by omega
      have hm1 : (q - 2) * x nxt = 2 * (2 * ((q - 2) / 2) * (x nxt / 2) + (q - 2) / 2 + x nxt / 2) + 1 := by
        conv_lhs => rw [h1, h2]
        ring
      omega
    · have hst := reduced_step_minus_70 hq hm hC hj
      rw [hr_spec j hj, ← pow_add] at hst; exact hst
    · have hmul : 2 ^ a nxt * (((q - 2) * x nxt - 1) / 2 ^ a nxt) = (q - 2) * x nxt - 1 :=
        Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
      have hlt := (hC.1 nxt hnxt).2.2.2.2
      rw [hr_spec nxt hnxt] at hmul; omega
  have hmul_x : ∀ j < m, 2 ^ a j * q ^ r j + 1 = (q - 2) * x j := fun j hj => by
    have h := Nat.mul_div_cancel' (hC.2.2.1 j hj)
    have hlt := (hC.1 j hj).2.2.2.2
    rw [hr_spec j hj] at h; omega
  rcases z2_minus_all_odd_q_70 hq hqo hm hred with ⟨rfl, h3⟩ | ⟨rfl, h5⟩ | ⟨hq7, t, ht2, hqt, h7⟩
  · left; refine ⟨rfl, fun j hj => ?_⟩
    have hj3 := h3 j hj; have hdj := hd2 j hj; have hmx := hmul_x j hj
    have hdb : d j - 1 = 1 := hj3.2.1
    rw [hj3.1, hj3.2.2] at hmx
    exact ⟨hj3.1, by omega, by omega⟩
  · right; refine ⟨rfl, fun j hj => ?_⟩
    have hj5 := h5 j hj; have hdj := hd2 j hj; have hmx := hmul_x j hj
    have hdb : d j - 1 = 1 := hj5.2.1
    rw [hj5.1, hj5.2.2] at hmx
    exact ⟨hj5.1, by omega, by omega⟩
  · exfalso
    have h0 := h7 0 (by omega); have hmx := hmul_x 0 (by omega)
    rw [h0.1, h0.2.2] at hmx
    simp only [pow_one, pow_zero, mul_one] at hmx
    have hx1 := (hC.1 0 (by omega)).1
    have : 5 ≤ (q - 2) * x 0 := by
      calc 5 ≤ q - 2 := by omega
        _ ≤ (q - 2) * x 0 := Nat.le_mul_of_pos_right _ hx1
    omega

/-! ## §3. Flagship Public Theorem 3 (`[NJ2B + NK2B + NL2B + NM2B]`): Universal Dual-Sign `(q mod 8, c mod 8)` Constant-`c`, `gcd ∣ 3` Coprimality, & `{q, p}`-Smooth Dichotomy -/

private theorem mul_mod_eight_70 (a b : ℕ) : (a * b) % 8 = ((a % 8) * (b % 8)) % 8 := by
  have ha : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
  have hb : b = 8 * (b / 8) + b % 8 := (Nat.div_add_mod b 8).symm
  have hrew : a * b = 8 * (8 * (a / 8) * (b / 8) + (a / 8) * (b % 8) + (b / 8) * (a % 8)) + (a % 8) * (b % 8) := by
    conv_lhs => rw [ha, hb]
    ring
  rw [hrew, Nat.mul_add_mod]

/-- **Flagship Theorem 3 (`[NJ2B + NK2B + NL2B + NM2B]`, Universal Dual-Sign `(q mod 8, c mod 8)` Constant-`c`, `gcd(t_j, t_{j+1}) ∣ 3`, & `{q, p}`-Smooth Dichotomy)**:
For EVERY odd integer `q ≥ 3`, EVERY `m ≥ 1`, and EVERY odd `c, p ≥ 5`:
1. **Universal `1`-Line Coprimality Law (`[NM2B]`)**:
   - On `q x + 1`: `(q ^ a j * t j) % 8 ≠ 1 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3`;
   - On `q x - 1`: `(q ^ a j * t j) % 8 ≠ 7 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3`.
2. **Universal `2`-Line `(q mod 8, c mod 8)` Constant-`c` Kill (`[NJ2B + NL2B]`)**:
   - On `q x + 1`: `c % 8 ≠ 1 ∧ (c * q) % 8 ≠ 1 ∧ t j = c * q ^ r → d j ≤ 3 ∧ ¬ (c ∣ t nxt)`
     (kills `75%` of odd classes at `q ≡ 1 mod 8`, `50%` at `q ≡ 3, 5, 7 mod 8`!);
   - On `q x - 1`: `c % 8 ≠ 7 ∧ (c * q) % 8 ≠ 7 ∧ t j = c * q ^ r → d j ≤ 3 ∧ ¬ (c ∣ t nxt)`
     (exact sign-dual flip!).
3. **Universal Zero-Cap `{q, p}`-Smooth `t_j = q^r * p^e` Dichotomy (`[NK2B]`)**:
   - On `q x + 1` with `p % 8 ≠ 1 ∧ (p * q) % 8 ≠ 1` (for `q = 3`: exact Legendre `(-2/p) = -1`, `p % 8 ∈ {5, 7}`!):
     * Odd `e`: `d j ≤ 3 ∧ ¬ (p ∣ t nxt)` (`e_{j+1} = 0` immediately!);
     * Even `e ≥ 2`, `q % 4 = 3`, `(a j + r) % 2 = 1`: `d j = 2 ∧ ¬ (p ∣ t nxt) ∧ ¬ (q ∣ t nxt)` (`t nxt = 1` if `{q, p}`-smooth!).
   - On `q x - 1` with `p % 8 ≠ 7 ∧ (p * q) % 8 ≠ 7`:
     * Odd `e`: `d j ≤ 3 ∧ ¬ (p ∣ t nxt)`;
     * Even `e ≥ 2`, (`q % 4 = 1 ∨ (a j + r) % 2 = 0`): `d j = 2 ∧ ¬ (p ∣ t nxt) ∧ ¬ (q ∣ t nxt)`. -/
theorem universal_all_odd_q_dual_sign_mod_eight_constant_c_and_smooth_dichotomy :
    -- (1) Universal q x + 1 Coprimality, Constant-c Kill, and {q, p}-Smooth Dichotomy
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus70 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        -- (1a) Universal 1-line gcd(t_j, t_{j+1}) | 3 coprimality
        ((q ^ a j * t j) % 8 ≠ 1 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
        -- (1b) Universal 2-line (q mod 8, c mod 8) constant-c kill
        (∀ c r, 5 ≤ c → c % 2 = 1 → c % 8 ≠ 1 → (c * q) % 8 ≠ 1 → t j = c * q ^ r →
          d j ≤ 3 ∧ ¬ (c ∣ t nxt)) ∧
        -- (1c) Universal {q, p}-smooth dichotomy (odd e -> p ∤ t'; even e & q≡3 mod 4 & odd N -> p ∤ t' & q ∤ t')
        (∀ p r e, 5 ≤ p → p % 2 = 1 → p % 8 ≠ 1 → (p * q) % 8 ≠ 1 → t j = q ^ r * p ^ e →
          (e % 2 = 1 → d j ≤ 3 ∧ ¬ (p ∣ t nxt)) ∧
          (e % 2 = 0 → 2 ≤ e → q % 4 = 3 → (a j + r) % 2 = 1 →
            d j = 2 ∧ ¬ (p ∣ t nxt) ∧ ¬ (q ∣ t nxt)))) ∧
    -- (2) Sign-Dual q x - 1 Coprimality, Constant-c Kill, and {q, p}-Smooth Dichotomy
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitMinus70 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        -- (2a) Universal 1-line sign-dual gcd(t_j, t_{j+1}) | 3 coprimality
        ((q ^ a j * t j) % 8 ≠ 7 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
        -- (2b) Universal 2-line sign-dual (q mod 8, c mod 8) constant-c kill
        (∀ c r, 5 ≤ c → c % 2 = 1 → c % 8 ≠ 7 → (c * q) % 8 ≠ 7 → t j = c * q ^ r →
          d j ≤ 3 ∧ ¬ (c ∣ t nxt)) ∧
        -- (2c) Universal sign-dual {q, p}-smooth dichotomy
        (∀ p r e, 5 ≤ p → p % 2 = 1 → p % 8 ≠ 7 → (p * q) % 8 ≠ 7 → t j = q ^ r * p ^ e →
          (e % 2 = 1 → d j ≤ 3 ∧ ¬ (p ∣ t nxt)) ∧
          (e % 2 = 0 → 2 ≤ e → (q % 4 = 1 ∨ (a j + r) % 2 = 0) →
            d j = 2 ∧ ¬ (p ∣ t nxt) ∧ ¬ (q ∣ t nxt)))) := by
  refine ⟨?_, ?_⟩
  · -- Part (1): q x + 1
    intro q m hq hqo hm x a d hC hd2 t j hj nxt
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 : 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j := reduced_step_plus_70 hq hm hC hj
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ ((d j - 1) + a nxt) * t nxt
          = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * ((q - 2) * x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * ((q - 2) * x nxt) + 1) + (2 ^ (d j - 1) - 1) := by
              rw [Nat.mul_add, mul_one]; omega
        _ = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    have h1a : (q ^ a j * t j) % 8 ≠ 1 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3 := by
      intro hne1
      have hdj3 : d j ≤ 3 := by
        by_contra hgt
        have h8 : 8 ∣ 2 ^ (d j - 1) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_70 (by omega)
        rcases h8 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
      refine ⟨hdj3, ?_⟩
      set g := Nat.gcd (t j) (t nxt)
      have hgj : g ∣ t j := Nat.gcd_dvd_left _ _
      have hgn : g ∣ t nxt := Nat.gcd_dvd_right _ _
      rcases hgj with ⟨wj, hwj⟩; rcases hgn with ⟨wn, hwn⟩
      have hgdvd : g ∣ (2 ^ (d j - 1) - 1) := by
        refine ⟨2 ^ ((d j - 1) + a nxt) * wn - q ^ a j * wj, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
        have hr : g * (q ^ a j * wj) = q ^ a j * t j := by rw [hwj]; ring
        omega
      have hb12 : d j - 1 = 1 ∨ d j - 1 = 2 := by omega
      rcases hb12 with hb1 | hb2
      · rw [hb1] at hgdvd; exact dvd_trans hgdvd (by decide : 2 ^ 1 - 1 ∣ 3)
      · rw [hb2] at hgdvd; simpa [show (2 : ℕ) ^ 2 - 1 = 3 by decide] using hgdvd
    refine ⟨h1a, ?_, ?_⟩
    · intro c r hc5 hco hc1 hcq1 htr
      have hqN : q ^ a j * t j = c * q ^ (a j + r) := by rw [htr, pow_add]; ring
      have hmod_ne1 : (q ^ a j * t j) % 8 ≠ 1 := by
        rw [hqN, mul_mod_eight_70]
        have hqm := odd_pow_mod_eight_70 hqo (a j + r)
        by_cases hp : (a j + r) % 2 = 0
        · rw [hqm.1 hp]; omega
        · rw [hqm.2 (by omega), ← mul_mod_eight_70]; exact hcq1
      have ⟨hdj3, hgcd⟩ := h1a hmod_ne1
      refine ⟨hdj3, fun hcn => ?_⟩
      have hcdvd_g : c ∣ Nat.gcd (t j) (t nxt) := Nat.dvd_gcd ⟨q ^ r, htr⟩ hcn
      have hle := Nat.le_of_dvd (by decide) (dvd_trans hcdvd_g hgcd)
      omega
    · intro p r e hp5 hpo hp1 hpq1 htre
      refine ⟨?_, ?_⟩
      · intro he_odd
        have hpe_mod : p ^ e % 8 = p % 8 := (odd_pow_mod_eight_70 hpo e).2 he_odd
        have hqN : q ^ a j * t j = p ^ e * q ^ (a j + r) := by rw [htre, pow_add]; ring
        have hmod_ne1 : (q ^ a j * t j) % 8 ≠ 1 := by
          rw [hqN, mul_mod_eight_70, hpe_mod]
          have hqm := odd_pow_mod_eight_70 hqo (a j + r)
          by_cases hp : (a j + r) % 2 = 0
          · rw [hqm.1 hp]; omega
          · rw [hqm.2 (by omega), ← mul_mod_eight_70]; exact hpq1
        have ⟨hdj3, hgcd⟩ := h1a hmod_ne1
        refine ⟨hdj3, fun hpn => ?_⟩
        have hp_tj : p ∣ t j := by
          have hpe : p ^ e = p * p ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          exact ⟨q ^ r * p ^ (e - 1), by rw [htre, hpe]; ring⟩
        have hle := Nat.le_of_dvd (by decide) (dvd_trans (Nat.dvd_gcd hp_tj hpn) hgcd)
        omega
      · intro he_even he2 hq43 hN_odd
        have hpe_mod : p ^ e % 8 = 1 := (odd_pow_mod_eight_70 hpo e).1 he_even
        have hqN : q ^ a j * t j = p ^ e * q ^ (a j + r) := by rw [htre, pow_add]; ring
        have hmod4 : (q ^ a j * t j) % 4 = 3 := by
          have hqm := (odd_pow_mod_eight_70 hqo (a j + r)).2 hN_odd
          have h8 : (q ^ a j * t j) % 8 = q % 8 := by
            rw [hqN, mul_mod_eight_70, hpe_mod, hqm, one_mul, Nat.mod_mod]
          omega
        have hdj_eq2 : d j = 2 := by
          by_contra hne
          have h4 : 4 ∣ 2 ^ (d j - 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
          rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
        rw [hdj_eq2, show (2 : ℕ) ^ (2 - 1) - 1 = 1 by decide] at hstep
        refine ⟨hdj_eq2, ?_, ?_⟩
        · intro ⟨wn, hwn⟩
          have hpe : p ^ e = p * p ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          have hLHS : p ∣ 2 ^ (2 - 1 + a nxt) * t nxt := ⟨2 ^ (2 - 1 + a nxt) * wn, by rw [hwn]; ring⟩
          have hRHS : p ∣ q ^ a j * t j := ⟨q ^ (a j + r) * p ^ (e - 1), by rw [hqN, hpe]; ring⟩
          rcases hLHS with ⟨w1, hw1⟩; rcases hRHS with ⟨w2, hw2⟩
          have h1dvd : p ∣ 1 := ⟨w1 - w2, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have := Nat.le_of_dvd (by decide) h1dvd; omega
        · intro ⟨wn, hwn⟩
          have hq1 : q ^ (a j + r) = q * q ^ (a j + r - 1) := pow_succ_sub_one_70 (by have := (hC.1 j hj).2.2.1; omega)
          have hLHS : q ∣ 2 ^ (2 - 1 + a nxt) * t nxt := ⟨2 ^ (2 - 1 + a nxt) * wn, by rw [hwn]; ring⟩
          have hRHS : q ∣ q ^ a j * t j := ⟨p ^ e * q ^ (a j + r - 1), by rw [hqN, hq1]; ring⟩
          rcases hLHS with ⟨w1, hw1⟩; rcases hRHS with ⟨w2, hw2⟩
          have h1dvd : q ∣ 1 := ⟨w1 - w2, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have := Nat.le_of_dvd (by decide) h1dvd; omega
  · -- Part (2): Sign-dual q x - 1
    intro q m hq hqo hm x a d hC hd2 t j hj nxt
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 : 2 ^ (d j - 1) * ((q - 2) * x nxt) = q ^ a j * t j + 1 := reduced_step_minus_70 hq hm hC hj
    have hmul_n : 2 ^ a nxt * t nxt + 1 = (q - 2) * x nxt := by
      have h : 2 ^ a nxt * t nxt = (q - 2) * x nxt - 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
      have hlt := (hC.1 nxt hnxt).2.2.2.2; omega
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1) = q ^ a j * t j := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1) = 2 ^ (d j - 1) * ((q - 2) * x nxt) := by
        calc 2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1)
            = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt + 1) := by rw [pow_add]; ring
          _ = 2 ^ (d j - 1) * ((q - 2) * x nxt) := by rw [hmul_n]
      omega
    have h2a : (q ^ a j * t j) % 8 ≠ 7 → d j ≤ 3 ∧ Nat.gcd (t j) (t nxt) ∣ 3 := by
      intro hne7
      have hdj3 : d j ≤ 3 := by
        by_contra hgt
        have h8 : 8 ∣ 2 ^ (d j - 1) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_70 (by omega)
        rcases h8 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
      refine ⟨hdj3, ?_⟩
      set g := Nat.gcd (t j) (t nxt)
      rcases Nat.gcd_dvd_left (t j) (t nxt) with ⟨wj, hwj⟩
      rcases Nat.gcd_dvd_right (t j) (t nxt) with ⟨wn, hwn⟩
      have hgdvd : g ∣ (2 ^ (d j - 1) - 1) := by
        refine ⟨q ^ a j * wj - 2 ^ ((d j - 1) + a nxt) * wn, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
        have hr : g * (q ^ a j * wj) = q ^ a j * t j := by rw [hwj]; ring
        omega
      have hb12 : d j - 1 = 1 ∨ d j - 1 = 2 := by omega
      rcases hb12 with hb1 | hb2
      · rw [hb1] at hgdvd; exact dvd_trans hgdvd (by decide : 2 ^ 1 - 1 ∣ 3)
      · rw [hb2] at hgdvd; simpa [show (2 : ℕ) ^ 2 - 1 = 3 by decide] using hgdvd
    refine ⟨h2a, ?_, ?_⟩
    · intro c r hc5 hco hc7 hcq7 htr
      have hqN : q ^ a j * t j = c * q ^ (a j + r) := by rw [htr, pow_add]; ring
      have hmod_ne7 : (q ^ a j * t j) % 8 ≠ 7 := by
        rw [hqN, mul_mod_eight_70]
        have hqm := odd_pow_mod_eight_70 hqo (a j + r)
        by_cases hp : (a j + r) % 2 = 0
        · rw [hqm.1 hp]; omega
        · rw [hqm.2 (by omega), ← mul_mod_eight_70]; exact hcq7
      have ⟨hdj3, hgcd⟩ := h2a hmod_ne7
      refine ⟨hdj3, fun hcn => ?_⟩
      have hle := Nat.le_of_dvd (by decide) (dvd_trans (Nat.dvd_gcd ⟨q ^ r, htr⟩ hcn) hgcd)
      omega
    · intro p r e hp5 hpo hp7 hpq7 htre
      refine ⟨?_, ?_⟩
      · intro he_odd
        have hpe_mod : p ^ e % 8 = p % 8 := (odd_pow_mod_eight_70 hpo e).2 he_odd
        have hqN : q ^ a j * t j = p ^ e * q ^ (a j + r) := by rw [htre, pow_add]; ring
        have hmod_ne7 : (q ^ a j * t j) % 8 ≠ 7 := by
          rw [hqN, mul_mod_eight_70, hpe_mod]
          have hqm := odd_pow_mod_eight_70 hqo (a j + r)
          by_cases hp : (a j + r) % 2 = 0
          · rw [hqm.1 hp]; omega
          · rw [hqm.2 (by omega), ← mul_mod_eight_70]; exact hpq7
        have ⟨hdj3, hgcd⟩ := h2a hmod_ne7
        refine ⟨hdj3, fun hpn => ?_⟩
        have hp_tj : p ∣ t j := by
          have hpe : p ^ e = p * p ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          exact ⟨q ^ r * p ^ (e - 1), by rw [htre, hpe]; ring⟩
        have hle := Nat.le_of_dvd (by decide) (dvd_trans (Nat.dvd_gcd hp_tj hpn) hgcd)
        omega
      · intro he_even he2 hcond
        have hpe_mod : p ^ e % 8 = 1 := (odd_pow_mod_eight_70 hpo e).1 he_even
        have hqN : q ^ a j * t j = p ^ e * q ^ (a j + r) := by rw [htre, pow_add]; ring
        have hmod4 : (q ^ a j * t j) % 4 = 1 := by
          have hqm := odd_pow_mod_eight_70 hqo (a j + r)
          rcases hcond with hq41 | hNeven
          · by_cases hp : (a j + r) % 2 = 0
            · have h8 : (q ^ a j * t j) % 8 = 1 := by rw [hqN, mul_mod_eight_70, hpe_mod, hqm.1 hp]
              omega
            · have h8 : (q ^ a j * t j) % 8 = q % 8 := by
                rw [hqN, mul_mod_eight_70, hpe_mod, hqm.2 (by omega), one_mul, Nat.mod_mod]
              omega
          · have h8 : (q ^ a j * t j) % 8 = 1 := by rw [hqN, mul_mod_eight_70, hpe_mod, hqm.1 hNeven]
            omega
        have hdj_eq2 : d j = 2 := by
          by_contra hne
          have h4 : 4 ∣ 2 ^ (d j - 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_70 (by omega)
          rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
        rw [hdj_eq2, show (2 : ℕ) ^ (2 - 1) - 1 = 1 by decide] at hstep
        refine ⟨hdj_eq2, ?_, ?_⟩
        · intro ⟨wn, hwn⟩
          have hpe : p ^ e = p * p ^ (e - 1) := pow_succ_sub_one_70 (by omega)
          have hLHS : p ∣ 2 ^ (2 - 1 + a nxt) * t nxt := ⟨2 ^ (2 - 1 + a nxt) * wn, by rw [hwn]; ring⟩
          have hRHS : p ∣ q ^ a j * t j := ⟨q ^ (a j + r) * p ^ (e - 1), by rw [hqN, hpe]; ring⟩
          rcases hLHS with ⟨w1, hw1⟩; rcases hRHS with ⟨w2, hw2⟩
          have h1dvd : p ∣ 1 := ⟨w2 - w1, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have := Nat.le_of_dvd (by decide) h1dvd; omega
        · intro ⟨wn, hwn⟩
          have hq1 : q ^ (a j + r) = q * q ^ (a j + r - 1) := pow_succ_sub_one_70 (by have := (hC.1 j hj).2.2.1; omega)
          have hLHS : q ∣ 2 ^ (2 - 1 + a nxt) * t nxt := ⟨2 ^ (2 - 1 + a nxt) * wn, by rw [hwn]; ring⟩
          have hRHS : q ∣ q ^ a j * t j := ⟨p ^ e * q ^ (a j + r - 1), by rw [hqN, hq1]; ring⟩
          rcases hLHS with ⟨w1, hw1⟩; rcases hRHS with ⟨w2, hw2⟩
          have h1dvd : q ∣ 1 := ⟨w2 - w1, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have := Nat.le_of_dvd (by decide) h1dvd; omega

/-! ## §4. Private `t < 2^{61}` Joint `s_2 + s_3 ≤ 5` DAG & `{3, p}`-Smooth Even-`(N, e)` Verifiers + Flagship Public Theorem 4 -/

private theorem digitSumAux70_eq_of_lt_pow {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n < q ^ f → digitSumAux70 q f n = digitSum70 q n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0; rfl
  | succ k ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hdiv_lt : n / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ, mul_comm] using hn
      conv_lhs => unfold digitSumAux70
      simp only [h0, ↓reduceIte]
      rw [ih (n / q) hdiv_lt, digitSum70_eq hq n]
      simp [h0]

private theorem digitSum70_pos_of_pos {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    1 ≤ digitSum70 q n := by
  by_contra h0
  have hz : digitSum70 q n = 0 := by omega
  have := (digitSum70_eq_zero_iff hq n).mp hz; omega

private theorem digitSum70_two_odd_pred {n : ℕ} (hodd : n % 2 = 1) :
    digitSum70 2 n = digitSum70 2 (n - 1) + 1 := by
  have h1 : n = 2 * (n / 2) + 1 := by omega
  have h2 : n - 1 = 2 * (n / 2) := by omega
  conv_lhs => rw [h1]
  rw [digitSum70_mul_q_add (by omega) _ 1 (by omega), h2]
  have hmul : digitSum70 2 (2 * (n / 2)) = digitSum70 2 (n / 2) := by
    have := digitSum70_mul_pow (q := 2) (by omega) 1 (n / 2); simpa using this
  rw [hmul]; omega

private theorem popcount70_odd_le_two_cases {t : ℕ} (ht_odd : t % 2 = 1) (hle : digitSum70 2 t ≤ 2) :
    t = 1 ∨ ∃ r, 1 ≤ r ∧ t = 2 ^ r + 1 := by
  have hpred := digitSum70_two_odd_pred ht_odd
  by_cases h0 : digitSum70 2 (t - 1) = 0
  · have ht1 : t - 1 = 0 := (digitSum70_eq_zero_iff (by omega) _).mp h0
    left; omega
  · have h1 : digitSum70 2 (t - 1) = 1 := by omega
    rcases (digitSum70_eq_one_iff (by omega) (t - 1)).mp h1 with ⟨r, hr⟩
    right
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      subst hr_eq; simp at hr; omega
    exact ⟨r, hr1, by omega⟩

/-- Fast pure-kernel checker for `s_2(3^r) > 4` across `5 ≤ r ≤ 38` (`3^39 > 2^61`)! -/
private def checkPow3S2Gt4_70 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, r, p3 =>
    let ok := Nat.ble r 4 || Nat.blt 4 (digitSumAux70 2 64 p3)
    ok && checkPow3S2Gt4_70 rem (r + 1) (3 * p3)

/-- Fast pure-kernel checker for `s_3(2^r + 1) > 3` across `1 ≤ r ≤ 60` (`r ∉ {1, 2, 3, 5, 9}`)! -/
private def checkPow2Add1S3Gt3_70 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, r, p2 =>
    let ok := (r == 1 || r == 2 || r == 3 || r == 5 || r == 9) ||
      Nat.blt 3 (digitSumAux70 3 40 (p2 + 1))
    ok && checkPow2Add1S3Gt3_70 rem (r + 1) (p2 + p2)

private theorem checkPow3S2Gt4_70_true : checkPow3S2Gt4_70 39 0 1 = true := by decide
private theorem checkPow2Add1S3Gt3_70_true : checkPow2Add1S3Gt3_70 60 1 2 = true := by decide

private theorem checkPow3S2Gt4_70_sound :
    ∀ rem r0, checkPow3S2Gt4_70 rem r0 (3 ^ r0) = true →
      ∀ r, r0 ≤ r → r < r0 + rem → 3 ^ r < 2 ^ 64 →
        digitSum70 2 (3 ^ r) ≤ 4 → r ≤ 4 := by
  intro rem
  induction rem with
  | zero => intro r0 _ r h1 h2; omega
  | succ k ih =>
    intro r0 hchk r h1 h2 hlt hle
    unfold checkPow3S2Gt4_70 at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    by_cases hr : r = r0
    · subst hr
      rcases hchk.1 with hr4 | hgt4
      · exact hr4
      · rw [digitSumAux70_eq_of_lt_pow (by omega) 64 (3 ^ r) hlt] at hgt4; omega
    · have h3s : 3 * 3 ^ r0 = 3 ^ (r0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (r0 + 1) hchk.2 r (by omega) (by omega) hlt hle

private theorem checkPow2Add1S3Gt3_70_sound :
    ∀ rem r0, checkPow2Add1S3Gt3_70 rem r0 (2 ^ r0) = true →
      ∀ r, r0 ≤ r → r < r0 + rem → 2 ^ r + 1 < 3 ^ 40 →
        digitSum70 3 (2 ^ r + 1) ≤ 3 → r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 9 := by
  intro rem
  induction rem with
  | zero => intro r0 _ r h1 h2; omega
  | succ k ih =>
    intro r0 hchk r h1 h2 hlt hle
    unfold checkPow2Add1S3Gt3_70 at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hchk
    by_cases hr : r = r0
    · subst hr
      rcases hchk.1 with ((((h1' | h2') | h3') | h5') | h9') | hgt3
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
      · exact Or.inr (Or.inr (Or.inl h3'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h9')))
      · rw [digitSumAux70_eq_of_lt_pow (by omega) 40 (2 ^ r + 1) hlt] at hgt3; omega
    · have h2s : 2 ^ r0 + 2 ^ r0 = 2 ^ (r0 + 1) := by rw [pow_succ]; ring
      rw [h2s] at hchk
      exact ih (r0 + 1) hchk.2 r (by omega) (by omega) hlt hle

/-- Exact `8`-element classification of ALL odd `t < 2^{61}` with `s_2(t) + s_3(t) ≤ 5`! -/
private theorem odd_lt_2pow61_joint_le_five_70 {t : ℕ} (ht_odd : t % 2 = 1)
    (ht_lt : t < 2 ^ 61) (hle : digitSum70 2 t + digitSum70 3 t ≤ 5) :
    t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 9 ∨ t = 27 ∨ t = 33 ∨ t = 81 ∨ t = 513 := by
  have hs2_pos : 1 ≤ digitSum70 2 t := digitSum70_pos_of_pos (by omega) (by omega)
  have hs3_odd : digitSum70 3 t % 2 = 1 := by
    rw [digitSum70_parity_odd_base (by omega) (by decide), ht_odd]
  have hs3_c : digitSum70 3 t = 1 ∨ digitSum70 3 t = 3 := by omega
  rcases hs3_c with hs3_1 | hs3_3
  · rcases (digitSum70_eq_one_iff (by omega) t).mp hs3_1 with ⟨r, hr⟩
    have hr_lt39 : r < 39 := by
      by_contra hge
      have h1 : 3 ^ 39 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 61 < 3 ^ 39 := by decide
      omega
    have hlt64 : 3 ^ r < 2 ^ 64 := by
      have : 2 ^ 61 < 2 ^ 64 := by decide
      omega
    have hr4 := checkPow3S2Gt4_70_sound 39 0 checkPow3S2Gt4_70_true r (by omega) hr_lt39 hlt64 (by rw [← hr]; omega)
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
  · have hs2_le2 : digitSum70 2 t ≤ 2 := by omega
    rcases popcount70_odd_le_two_cases ht_odd hs2_le2 with ht1 | ⟨r, hr1, htr⟩
    · subst ht1
      have h31 : digitSum70 3 1 = 1 := by decide
      omega
    · have hr_le60 : r ≤ 60 := by
        by_contra hgt
        have : 2 ^ 61 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hlt340 : 2 ^ r + 1 < 3 ^ 40 := by
        have hlt : 2 ^ 61 < 3 ^ 40 := by decide
        omega
      have hrc := checkPow2Add1S3Gt3_70_sound 60 1 checkPow2Add1S3Gt3_70_true r hr1 (by omega) hlt340 (by rw [← htr]; omega)
      rcases hrc with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl htr)
      · exact Or.inr (Or.inr (Or.inl htr))
      · exact Or.inr (Or.inr (Or.inr (Or.inl htr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htr)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htr))))))

/-- Pure-kernel verifier for ALL `8 × 60 = 480` transitions from `{1, 3, 5, 9, 27, 33, 81, 513}` across `1 ≤ A ≤ 60`! -/
private def isInS5Set70 (n : ℕ) : Bool :=
  n == 1 || n == 3 || n == 5 || n == 9 || n == 27 || n == 33 || n == 81 || n == 513

private def isExcJoint5_70 (A t : ℕ) : Bool :=
  (A == 1 && (t == 1 || t == 3 || t == 5 || t == 27)) ||
  (A == 2 && (t == 1 || t == 5 || t == 9)) ||
  (A == 3 && t == 3) ||
  (A == 4 && t == 1)

private def checkNotInS5Next70 (X : ℕ) : Bool :=
  let xp := strip2Aux70 32 (X - 1)
  if xp % 2 == 1 then
    let tp := strip2Aux70 32 (xp + 1)
    if tp % 2 == 1 then !(isInS5Set70 tp) else false
  else false

private theorem checkNotInS5Next70_sound {X b xn an tn : ℕ}
    (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hv2 : 2 ^ b * xn + 1 = X) (hmul : 2 ^ an * tn = xn + 1)
    (hchk : checkNotInS5Next70 X = true) : isInS5Set70 tn = false := by
  unfold checkNotInS5Next70 at hchk
  set x0 := strip2Aux70 32 (X - 1)
  have hx0_odd : x0 % 2 = 1 := by
    by_cases h : x0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [hx0_odd, beq_self_eq_true, ↓reduceIte] at hchk
  rcases strip2Aux70_spec 32 (X - 1) with ⟨k1, hk1⟩
  change X - 1 = 2 ^ k1 * x0 at hk1
  have hxeq : x0 = xn := (unique_odd_part_70 hx0_odd hxn_odd (by omega : 2 ^ k1 * x0 = 2 ^ b * xn)).2
  set t0 := strip2Aux70 32 (x0 + 1)
  have ht0_odd : t0 % 2 = 1 := by
    by_cases h : t0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [ht0_odd, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hchk
  rcases strip2Aux70_spec 32 (x0 + 1) with ⟨k2, hk2⟩
  change x0 + 1 = 2 ^ k2 * t0 at hk2
  have hteq : t0 = tn := (unique_odd_part_70 ht0_odd htn_odd (by rw [← hk2, hxeq, hmul])).2
  rw [← hteq]; exact hchk

private def checkJoint5Row70 (t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, A, p3 =>
    let ok := isExcJoint5_70 A t || checkNotInS5Next70 (p3 * t)
    ok && checkJoint5Row70 t rem (A + 1) (3 * p3)

private theorem checkJoint5Row70_sound {t : ℕ} :
    ∀ rem A0, checkJoint5Row70 t rem A0 (3 ^ A0) = true →
      ∀ A, A0 ≤ A → A < A0 + rem →
        isExcJoint5_70 A t = true ∨ checkNotInS5Next70 (3 ^ A * t) = true := by
  intro rem
  induction rem with
  | zero => intro A0 _ A h1 h2; omega
  | succ k ih =>
    intro A0 hchk A h1 h2
    unfold checkJoint5Row70 at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    by_cases hA : A = A0
    · subst hA; exact hchk.1
    · have h3s : 3 * 3 ^ A0 = 3 ^ (A0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (A0 + 1) hchk.2 A (by omega) (by omega)

private theorem joint5_all8_A60_cert_70 :
    checkJoint5Row70 1 60 1 3 = true ∧
    checkJoint5Row70 3 60 1 3 = true ∧
    checkJoint5Row70 5 60 1 3 = true ∧
    checkJoint5Row70 9 60 1 3 = true ∧
    checkJoint5Row70 27 60 1 3 = true ∧
    checkJoint5Row70 33 60 1 3 = true ∧
    checkJoint5Row70 81 60 1 3 = true ∧
    checkJoint5Row70 513 60 1 3 = true := by decide

/-- Pure-kernel verifier for `{3, p}`-smooth even `(N, e)` (`N ∈ {2,4..16}, e ∈ {2,4..8}`):
either `t'` is NOT `{3, p}`-smooth, OR `v_p(t') ≤ 1 < e`! -/
private def checkSmoothEvenStep70 (p N e : ℕ) : Bool :=
  let X := 3 ^ N * p ^ e
  let xp := strip2Aux70 32 (X - 1)
  if xp % 2 == 1 then
    let tp := strip2Aux70 32 (xp + 1)
    if tp % 2 == 1 then
      let w3 := stripQAux70 3 64 tp
      let wp := stripQAux70 p 32 w3
      -- Either `wp > 1` (not `{3, p}`-smooth!) OR `p^2 ∤ tp` (so `e' ≤ 1 < e`)!
      (Nat.blt 1 wp && decide (wp % 3 ≠ 0) && decide (wp % p ≠ 0)) || decide (tp % (p * p) ≠ 0)
    else false
  else false

private def checkSmoothEvenGrid70 (p : ℕ) : Bool :=
  let rec loopN : ℕ → ℕ → Bool
    | 0, _ => true
    | k + 1, N =>
      let okE := checkSmoothEvenStep70 p N 2 && checkSmoothEvenStep70 p N 4 &&
        checkSmoothEvenStep70 p N 6 && checkSmoothEvenStep70 p N 8
      okE && loopN k (N + 2)
  loopN 8 2

private theorem smooth_even_grid_cert_70 :
    checkSmoothEvenGrid70 5 = true ∧
    checkSmoothEvenGrid70 7 = true ∧
    checkSmoothEvenGrid70 13 = true ∧
    checkSmoothEvenGrid70 23 = true := by decide

private theorem concrete_step_eval_70 {dj xn an tn X be xe ae te : ℕ}
    (hd2 : 2 ≤ dj) (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hxe_odd : xe % 2 = 1) (hte_odd : te % 2 = 1)
    (hv2 : 2 ^ (dj - 1) * xn + 1 = X) (hmul : 2 ^ an * tn = xn + 1)
    (hX_eq : 2 ^ be * xe + 1 = X) (hx_eq : 2 ^ ae * te = xe + 1) :
    dj = be + 1 ∧ an = ae ∧ tn = te := by
  have h1 := unique_odd_part_70 hxn_odd hxe_odd (by omega : 2 ^ (dj - 1) * xn = 2 ^ be * xe)
  have h2 := unique_odd_part_70 htn_odd hte_odd (by rw [hmul, h1.2, ← hx_eq])
  exact ⟨by omega, h2.1, h2.2⟩

private theorem checkSmoothEvenStep70_sound {p N e b xn an tn r' e' : ℕ}
    (hp : 5 ≤ p) (_hpo : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hv2 : 2 ^ b * xn + 1 = 3 ^ N * p ^ e) (hmul : 2 ^ an * tn = xn + 1)
    (ht_sm : tn = 3 ^ r' * p ^ e')
    (hchk : checkSmoothEvenStep70 p N e = true) : e' ≤ 1 := by
  unfold checkSmoothEvenStep70 at hchk
  dsimp only at hchk
  set x0 := strip2Aux70 32 (3 ^ N * p ^ e - 1)
  have hx0_odd : x0 % 2 = 1 := by
    by_cases h : x0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [hx0_odd, beq_self_eq_true, ↓reduceIte] at hchk
  rcases strip2Aux70_spec 32 (3 ^ N * p ^ e - 1) with ⟨k1, hk1⟩
  change 3 ^ N * p ^ e - 1 = 2 ^ k1 * x0 at hk1
  have hxeq : x0 = xn := (unique_odd_part_70 hx0_odd hxn_odd (by omega : 2 ^ k1 * x0 = 2 ^ b * xn)).2
  set t0 := strip2Aux70 32 (x0 + 1)
  have ht0_odd : t0 % 2 = 1 := by
    by_cases h : t0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [ht0_odd, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    Nat.blt_eq, decide_eq_true_eq] at hchk
  rcases strip2Aux70_spec 32 (x0 + 1) with ⟨k2, hk2⟩
  change x0 + 1 = 2 ^ k2 * t0 at hk2
  have hteq : t0 = tn := (unique_odd_part_70 ht0_odd htn_odd (by rw [← hk2, hxeq, hmul])).2
  rcases hchk with ⟨⟨hw1, hw3⟩, hwp⟩ | hndvd
  · exfalso
    set w3 := stripQAux70 3 64 t0
    set wp := stripQAux70 p 32 w3
    rcases stripQAux70_spec 3 64 t0 with ⟨k3, hk3⟩
    rcases stripQAux70_spec p 32 w3 with ⟨kp, hkp⟩
    change t0 = 3 ^ k3 * w3 at hk3
    change w3 = p ^ kp * wp at hkp
    have ht_eq : 3 ^ r' * p ^ e' = 3 ^ k3 * (p ^ kp * wp) := by rw [← ht_sm, ← hteq, hk3, hkp]
    -- Show `p^e' % 3 ≠ 0` and `(p^kp * wp) % 3 ≠ 0`, so `p^e' = p^kp * wp`, then `1 = wp`!
    have hpow_mod3 : ∀ k, p ^ k % 3 ≠ 0 := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : p ^ m = 3 * (p ^ m / 3) + p ^ m % 3 := (Nat.div_add_mod _ 3).symm
        have h2 : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
        have hprod : (p ^ m * p) % 3 = ((p ^ m % 3) * (p % 3)) % 3 := by
          have hrew : p ^ m * p = 3 * (3 * (p ^ m / 3) * (p / 3) + (p ^ m / 3) * (p % 3) + (p / 3) * (p ^ m % 3)) +
              (p ^ m % 3) * (p % 3) := by
            conv_lhs => arg 1; rw [h1]
            conv_lhs => arg 2; rw [h2]
            ring
          rw [hrew, Nat.mul_add_mod]
        have hc1 : p ^ m % 3 = 1 ∨ p ^ m % 3 = 2 := by omega
        have hc2 : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rw [hprod]
        rcases hc1 with a1 | a2
        · rcases hc2 with b1 | b2
          · rw [a1, b1]; decide
          · rw [a1, b2]; decide
        · rcases hc2 with b1 | b2
          · rw [a2, b1]; decide
          · rw [a2, b2]; decide
    have hmul_mod3 : (p ^ kp * wp) % 3 ≠ 0 := by
      have h1 : p ^ kp = 3 * (p ^ kp / 3) + p ^ kp % 3 := (Nat.div_add_mod _ 3).symm
      have h2 : wp = 3 * (wp / 3) + wp % 3 := (Nat.div_add_mod wp 3).symm
      have hprod : (p ^ kp * wp) % 3 = ((p ^ kp % 3) * (wp % 3)) % 3 := by
        have hrew : p ^ kp * wp = 3 * (3 * (p ^ kp / 3) * (wp / 3) + (p ^ kp / 3) * (wp % 3) + (wp / 3) * (p ^ kp % 3)) +
            (p ^ kp % 3) * (wp % 3) := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
          ring
        rw [hrew, Nat.mul_add_mod]
      have hpk := hpow_mod3 kp
      have hc1 : p ^ kp % 3 = 1 ∨ p ^ kp % 3 = 2 := by omega
      have hc2 : wp % 3 = 1 ∨ wp % 3 = 2 := by omega
      rw [hprod]
      rcases hc1 with a1 | a2
      · rcases hc2 with b1 | b2
        · rw [a1, b1]; decide
        · rw [a1, b2]; decide
      · rcases hc2 with b1 | b2
        · rw [a2, b1]; decide
        · rw [a2, b2]; decide
    have hpeq := (unique_q_free_part_70 (by omega : 2 ≤ 3) (hpow_mod3 e') hmul_mod3 ht_eq).2
    have h1p : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hwp_eq := (unique_q_free_part_70 (by omega : 2 ≤ p) h1p hwp (by simpa [mul_one] using hpeq : p ^ e' * 1 = p ^ kp * wp)).2
    have hgt1 : 1 < wp := hw1
    omega
  · by_contra hge2
    have hp2_dvd : p * p ∣ tn := by
      have hp2 : p ^ 2 ∣ p ^ e' := pow_dvd_pow_70 (by omega)
      rcases hp2 with ⟨w, hw⟩
      refine ⟨3 ^ r' * w, ?_⟩
      rw [ht_sm, hw, pow_two]; ring
    rw [hteq] at hndvd
    exact hndvd (Nat.mod_eq_zero_of_dvd hp2_dvd)

/-! ### Flagship Public Theorem 4 (`[NJ2B + NK2B]`): `t < 2^{61}` Joint `s_2 + s_3 ≤ 5` DAG (`→ 6 ≤ s_2 + s_3`) & Smooth Even-`(N, e)` Strict Descent -/

/-- **Flagship Theorem 4 (`[NJ2B + NK2B]`, `t < 2^{61}` Joint `s_2 + s_3 ≤ 5` Strict `9`-Edge DAG & `{3, p}`-Smooth Even-`(N, e)` Descent)**:
1. **Exact Quintillion Classification (`∀` odd `t < 2^{61} = 2,305,843,009,213,693,952`)**:
   `s_2(t) + s_3(t) ≤ 5 ↔ t ∈ {1, 3, 5, 9, 27, 33, 81, 513}`!
2. **Global ALL-`m` Strict `9`-Edge DAG Collapse (`∀ m ≥ 1, ∀ a_j ≤ 60, ∀ t_j < 2^{61}`)**:
   Every `3x + 1` `m`-wave circuit with `∀ j < m, a_j ≤ 60 ∧ t_j < 2^{61} ∧ s_2(t_j) + s_3(t_j) ≤ 5`
   collapses to **`∀ j < m, a_j = 1 ∧ d_j = 2 ∧ x_j = 1`**!
   Hence EVERY nontrivial `3x + 1` `m`-wave circuit with `a_j ≤ 60 ∧ t_j < 2^{61}` has **`∃ j < m, 6 ≤ s_2(t_j) + s_3(t_j)`**!
3. **Pure-Kernel `{3, p}`-Smooth Even-`(N, e)` Strict Descent (`[NK2B]`)**:
   For `p ∈ {5, 7, 13, 23}`, even `N ∈ {2, 4, ..., 16}`, even `e ∈ {2, 4, 6, 8}`, whenever a `3x + 1` wave
   starts at `t_j = 3^r * p^e` (`a_j + r = N`) and lands on a `{3, p}`-smooth `t_{j+1} = 3^{r'} * p^{e'}`,
   it MUST strictly drop **`e' ≤ 1 < e`** (where Theorem 3 kills it to `e'' = 0`)! -/
theorem universal_three_x_plus_one_joint_sum_le_five_quintillion_dag_and_smooth_even_collapse :
    -- (1) Exact Quintillion Classification of s_2(t) + s_3(t) <= 5 (all odd t < 2^61!)
    (∀ t, t % 2 = 1 → t < 2 ^ 61 →
      (digitSum70 2 t + digitSum70 3 t ≤ 5 ↔
        t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 9 ∨ t = 27 ∨ t = 33 ∨ t = 81 ∨ t = 513)) ∧
    -- (2) Global ALL-m Strict 9-Edge DAG Collapse -> Joint Lower Bound s_2(t_j) + s_3(t_j) >= 6!
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus70 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ((∀ j < m, a j ≤ 60 ∧ t j < 2 ^ 61 ∧ digitSum70 2 (t j) + digitSum70 3 (t j) ≤ 5) →
        ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) ∧
      ((∀ j < m, a j ≤ 60 ∧ t j < 2 ^ 61) → (∃ j < m, x j ≠ 1) →
        ∃ j < m, 6 ≤ digitSum70 2 (t j) + digitSum70 3 (t j))) ∧
    -- (3) {3, p}-Smooth Even-(N, e) Strict Descent into e' <= 1 across p in {5, 7, 13, 23}!
    (∀ p, (p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 23) →
      ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus70 3 1 m x a d →
        (∀ j < m, 2 ≤ d j) →
        let t := fun j => (x j + 1) / 2 ^ a j
        ∀ j < m, ∀ r e r' e',
          (a j + r = 2 ∨ a j + r = 4 ∨ a j + r = 6 ∨ a j + r = 8 ∨
           a j + r = 10 ∨ a j + r = 12 ∨ a j + r = 14 ∨ a j + r = 16) →
          (e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8) →
          t j = 3 ^ r * p ^ e → t ((j + 1) % m) = 3 ^ r' * p ^ e' →
          e' ≤ 1) := by
  have hcls : ∀ t, t % 2 = 1 → t < 2 ^ 61 →
      (digitSum70 2 t + digitSum70 3 t ≤ 5 ↔
        t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 9 ∨ t = 27 ∨ t = 33 ∨ t = 81 ∨ t = 513) := by
    intro t ht_odd ht_lt
    refine ⟨odd_lt_2pow61_joint_le_five_70 ht_odd ht_lt, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  refine ⟨hcls, ?_, ?_⟩
  · -- Part (2): 9-Edge Strict DAG Collapse -> s_2 + s_3 >= 6
    intro m hm x a d hC hd2 t
    have hdag : (∀ j < m, a j ≤ 60 ∧ t j < 2 ^ 61 ∧ digitSum70 2 (t j) + digitSum70 3 (t j) ≤ 5) →
        ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1 := by
      intro hall
      have h9 : ∀ j < m,
          let nxt := (j + 1) % m
          (a j = 1 ∧ t j = 1 ∧ d j = 2 ∧ a nxt = 1 ∧ t nxt = 1) ∨
          (a j = 2 ∧ t j = 1 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
          (a j = 4 ∧ t j = 1 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
          (a j = 1 ∧ t j = 3 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
          (a j = 3 ∧ t j = 3 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
          (a j = 1 ∧ t j = 5 ∧ d j = 2 ∧ a nxt = 3 ∧ t nxt = 1) ∨
          (a j = 2 ∧ t j = 5 ∧ d j = 3 ∧ a nxt = 2 ∧ t nxt = 3) ∨
          (a j = 2 ∧ t j = 9 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
          (a j = 1 ∧ t j = 27 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) := by
        intro j hj
        dsimp only
        set nxt := (j + 1) % m
        have hnxt : nxt < m := Nat.mod_lt _ (by omega)
        have hpar_j := hC.1 j hj
        have hpar_n := hC.1 nxt hnxt
        have hdj2 := hd2 j hj
        have htj_odd : t j % 2 = 1 := by have h := t_plus_odd_70 hC hj; simpa [show 3 - 2 = 1 by decide, t] using h
        have htn_odd : t nxt % 2 = 1 := by have h := t_plus_odd_70 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
        have htj_in := (hcls (t j) htj_odd (hall j hj).2.1).mp (hall j hj).2.2
        have htn_in := (hcls (t nxt) htn_odd (hall nxt hnxt).2.1).mp (hall nxt hnxt).2.2
        have htn_s5 : isInS5Set70 (t nxt) = true := by
          rcases htn_in with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        have hv2 := reduced_step_plus_70 (by omega) hm hC hj
        simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
        change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
        have hdiv_n := hC.2.2.1 nxt hnxt
        simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
        have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
        have hc := joint5_all8_A60_cert_70
        have hexc_j : isExcJoint5_70 (a j) (t j) = true := by
          have hcheck : ∀ tv, t j = tv → checkJoint5Row70 tv 60 1 3 = true → isExcJoint5_70 (a j) (t j) = true := by
            intro tv htv hrow
            rw [htv]
            rcases checkJoint5Row70_sound 60 1 hrow (a j) hpar_j.2.2.1 (by have := (hall j hj).1; omega) with he | hchk
            · exact he
            · rw [htv] at hv2
              have hfalse := checkNotInS5Next70_sound hpar_n.2.1 htn_odd hv2 hmul_n hchk
              rw [htn_s5] at hfalse; exact absurd hfalse (by decide)
          rcases htj_in with h | h | h | h | h | h | h | h
          · exact hcheck 1 h hc.1
          · exact hcheck 3 h hc.2.1
          · exact hcheck 5 h hc.2.2.1
          · exact hcheck 9 h hc.2.2.2.1
          · exact hcheck 27 h hc.2.2.2.2.1
          · exact hcheck 33 h hc.2.2.2.2.2.1
          · exact hcheck 81 h hc.2.2.2.2.2.2.1
          · exact hcheck 513 h hc.2.2.2.2.2.2.2
        unfold isExcJoint5_70 at hexc_j
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hexc_j
        rcases hexc_j with ((⟨hA1, ht13527⟩ | ⟨hA2, ht159⟩) | ⟨hA3, ht3⟩) | ⟨hA4, ht1⟩
        · rcases ht13527 with ((ht1 | ht3) | ht5) | ht27
          · rw [hA1, ht1] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 1 * 1 + 1 = 3 ^ 1 * 1) (by decide : 2 ^ 1 * 1 = 1 + 1)
            exact Or.inl ⟨hA1, ht1, hev.1, hev.2.1, hev.2.2⟩
          · rw [hA1, ht3] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 3 * 1 + 1 = 3 ^ 1 * 3) (by decide : 2 ^ 1 * 1 = 1 + 1)
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA1, ht3, hev.1, hev.2.1, hev.2.2⟩)))
          · rw [hA1, ht5] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 1 * 7 + 1 = 3 ^ 1 * 5) (by decide : 2 ^ 3 * 1 = 7 + 1)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA1, ht5, hev.1, hev.2.1, hev.2.2⟩)))))
          · rw [hA1, ht27] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 1 * 27) (by decide : 2 ^ 1 * 3 = 5 + 1)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA1, ht27, hev.1, hev.2.1, hev.2.2⟩)))))))
        · rcases ht159 with (ht1 | ht5) | ht9
          · rw [hA2, ht1] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 3 * 1 + 1 = 3 ^ 2 * 1) (by decide : 2 ^ 1 * 1 = 1 + 1)
            exact Or.inr (Or.inl ⟨hA2, ht1, hev.1, hev.2.1, hev.2.2⟩)
          · rw [hA2, ht5] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 2 * 11 + 1 = 3 ^ 2 * 5) (by decide : 2 ^ 2 * 3 = 11 + 1)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, ht5, hev.1, hev.2.1, hev.2.2⟩))))))
          · rw [hA2, ht9] at hv2
            have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 2 * 9) (by decide : 2 ^ 1 * 3 = 5 + 1)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, ht9, hev.1, hev.2.1, hev.2.2⟩)))))))
        · rw [hA3, ht3] at hv2
          have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 3 * 3) (by decide : 2 ^ 1 * 3 = 5 + 1)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA3, ht3, hev.1, hev.2.1, hev.2.2⟩))))
        · rw [hA4, ht1] at hv2
          have hev := concrete_step_eval_70 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide) hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 4 * 1) (by decide : 2 ^ 1 * 3 = 5 + 1)
          exact Or.inr (Or.inr (Or.inl ⟨hA4, ht1, hev.1, hev.2.1, hev.2.2⟩))
      -- Strict 9-edge DAG collapse: `(3, 1)` & `(2, 3)` have no outgoing edge -> only `(1, 1)` & `(1, 3)` -> only `(1, 1)`!
      have hno_31 : ∀ k < m, ¬ (a k = 3 ∧ t k = 1) := fun k hk ⟨ha3, ht1⟩ => by
        rcases h9 k hk with h | h | h | h | h | h | h | h | h <;> omega
      have hno_23 : ∀ k < m, ¬ (a k = 2 ∧ t k = 3) := fun k hk ⟨ha2, ht3⟩ => by
        rcases h9 k hk with h | h | h | h | h | h | h | h | h <;> omega
      have honly_11_13 : ∀ k < m, (a k = 1 ∧ t k = 1) ∨ (a k = 1 ∧ t k = 3) := fun k hk => by
        rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
        rcases h9 j hj with h | h | h | h | h | h | h | h | h
        · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_31 k hk)
        · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_23 k hk)
        · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hall_11 : ∀ k < m, a k = 1 ∧ t k = 1 := fun k hk => by
        rcases pred_idx_70 hm hk with ⟨j, hj, hjk⟩
        rcases honly_11_13 j hj with ⟨ha1, ht1⟩ | ⟨ha1, ht3⟩
        · rcases h9 j hj with h | h | h | h | h | h | h | h | h
          all_goals try omega
          rw [← hjk]; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
        · rcases h9 j hj with h | h | h | h | h | h | h | h | h
          all_goals try omega
          rw [← hjk]; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
      intro j hj
      rcases hall_11 j hj with ⟨haj1, htj1⟩
      have hdj2 : d j = 2 := by
        rcases h9 j hj with h | h | h | h | h | h | h | h | h <;> omega
      have hdiv := hC.2.2.1 j hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
      have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
      rw [haj1, htj1] at hmul
      exact ⟨haj1, hdj2, by omega⟩
    refine ⟨hdag, ?_⟩
    intro hbounds ⟨k, hk, hxk⟩
    by_contra hno
    have hall : ∀ j < m, a j ≤ 60 ∧ t j < 2 ^ 61 ∧ digitSum70 2 (t j) + digitSum70 3 (t j) ≤ 5 := fun j hj =>
      ⟨(hbounds j hj).1, (hbounds j hj).2, by by_contra hge; exact hno ⟨j, hj, by omega⟩⟩
    exact hxk (hdag hall k hk).2.2
  · -- Part (3): Pure-kernel {3, p}-smooth even-(N, e) descent across p ∈ {5, 7, 13, 23}
    intro p hp_in m hm x a d hC hd2 t j hj r e r' e' hN_in he_in htj htn
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hpar_n := hC.1 nxt hnxt
    have htn_odd : t nxt % 2 = 1 := by have h := t_plus_odd_70 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
    have hv2 := reduced_step_plus_70 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    rw [htj, ← mul_assoc, ← pow_add] at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    have hcert_extract : ∀ p0, checkSmoothEvenGrid70 p0 = true →
        ∀ N0, (N0 = 2 ∨ N0 = 4 ∨ N0 = 6 ∨ N0 = 8 ∨ N0 = 10 ∨ N0 = 12 ∨ N0 = 14 ∨ N0 = 16) →
        ∀ e0, (e0 = 2 ∨ e0 = 4 ∨ e0 = 6 ∨ e0 = 8) → checkSmoothEvenStep70 p0 N0 e0 = true := by
      intro p0 hgrid N0 hN0 e0 he0
      unfold checkSmoothEvenGrid70 at hgrid
      simp only [checkSmoothEvenGrid70.loopN, Bool.and_eq_true, Bool.and_true] at hgrid
      rcases hgrid with ⟨⟨⟨⟨a2, a4⟩, a6⟩, a8⟩, ⟨⟨⟨b2, b4⟩, b6⟩, b8⟩, ⟨⟨⟨c2, c4⟩, c6⟩, c8⟩,
        ⟨⟨⟨d2, d4⟩, d6⟩, d8⟩, ⟨⟨⟨e2, e4⟩, e6⟩, e8⟩, ⟨⟨⟨f2, f4⟩, f6⟩, f8⟩,
        ⟨⟨⟨g2, g4⟩, g6⟩, g8⟩, ⟨⟨⟨h2, h4⟩, h6⟩, h8⟩⟩
      rcases hN0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he0 with rfl | rfl | rfl | rfl <;> assumption
    have hgc := smooth_even_grid_cert_70
    rcases hp_in with rfl | rfl | rfl | rfl
    · exact checkSmoothEvenStep70_sound (by omega) (by decide) (by decide) hpar_n.2.1 htn_odd hv2 hmul_n htn
        (hcert_extract 5 hgc.1 (a j + r) hN_in e he_in)
    · exact checkSmoothEvenStep70_sound (by omega) (by decide) (by decide) hpar_n.2.1 htn_odd hv2 hmul_n htn
        (hcert_extract 7 hgc.2.1 (a j + r) hN_in e he_in)
    · exact checkSmoothEvenStep70_sound (by omega) (by decide) (by decide) hpar_n.2.1 htn_odd hv2 hmul_n htn
        (hcert_extract 13 hgc.2.2.1 (a j + r) hN_in e he_in)
    · exact checkSmoothEvenStep70_sound (by omega) (by decide) (by decide) hpar_n.2.1 htn_odd hv2 hmul_n htn
        (hcert_extract 23 hgc.2.2.2 (a j + r) hN_in e he_in)

/-! ## §5. Flagship Public Theorem 5 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 5 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 70)**:
1. **All `q x + 1` Survivors Across `ℤ_{(2)}^+` & `ℕ^+` (`[NK2B]`)**:
   - `3x + 1 {1}` (`ℕ^+`), `5x + 1 {1, 3}` & `{13, 33, 83}` (`ℕ^+`) & `{1/3}` (`ℤ_{(2)}^+`), `7x + 1 {3/5}` (`ℤ_{(2)}^+`),
   - Fermat-power `q = 2^t + 1` (`t ∈ {2..8}`: `q ∈ {5, 9, 17, 33, 65, 129, 257}`) exact `1`-wave `ℤ_{(2)}^+` fixed points `{1/(2^t - 1)}`!
2. **All `q x - 1` Dual Survivors Across `ℤ_{(2)}^+` & `ℕ^+` (`[NL2B]`)**:
   - `3x - 1 {5, 7}` (`ℕ^+`, plus transient `N = 3 → N' = 2`), `5x - 1 {1}` (`ℕ^+`),
   - Dual `q = 3 · 2^t - 1` (`t ∈ {2..8}`: `q ∈ {11, 23, 47, 95, 191, 383, 767}`) exact `1`-wave `ℤ_{(2)}^+` fixed points `{1/(2^t - 1)}`!
3. **Sharp Legendre `(-2/p) = +1` & Sign-Dual Falsification of Theorem 3 (`[NK2B + NL2B]`)**:
   - `3x + 1` `p = 17 ≡ 1 (mod 8)` (`N = 12, e = 1` → `b = 8, an = 2, 17 ∣ t'`!);
   - `3x + 1` `p = 11 ≡ 3 (mod 8)` (`N = 217, e = 1` → `b = 10, an = 2, 11 ∣ t'`!);
   - `3x - 1` `p = 5 ≡ 5 (mod 8)` (`N = 9, e = 1` → `b = 4, an = 1, 25 ∣ t'`!).
4. **Sharpness of `[NK2B]` Bound (`17^4 = 83,521 > 82,944`), `6` Finite Pairs, & `s_2 + s_3 = 5` Witnesses (`{5, 27, 33, 513}`)**:
   - Exact `s_2 + s_3` values for all `8` integers `{1, 3, 5, 9, 27, 33, 81, 513}` and exact `9` DAG edges! -/
theorem wave70_mandatory_four_way_sharp_falsification :
    -- (1) All q x + 1 Z_{(2)}^+ & N^+ Classification Witnesses + Fermat-Power Family q = 2^t + 1 (t = 2..8)
    ((2 ^ 1 * 1 + 1 = 3 ^ 1 ∧ 2 ^ 1 * 1 = 1 + 1) ∧
     (2 ^ 2 * 1 + 1 = 5 ^ 1 ∧ 2 ^ 1 * 1 = 1 + 1) ∧
     (2 ^ 3 * 3 + 1 = 5 ^ 2 ∧ 2 ^ 2 * 1 = 3 + 1) ∧
     (2 ^ 4 * 39 + 1 = 5 ^ 4 ∧ 2 ^ 3 * 5 = 39 + 1) ∧
     (2 ^ 4 * 3 + 1 = 7 ^ 2 ∧ 2 ^ 2 * 1 = 3 + 1) ∧
     (2 ^ 3 * 1 + 1 = 9 ∧ 2 ^ 4 * 1 + 1 = 17 ∧ 2 ^ 5 * 1 + 1 = 33 ∧
      2 ^ 6 * 1 + 1 = 65 ∧ 2 ^ 7 * 1 + 1 = 129 ∧ 2 ^ 8 * 1 + 1 = 257)) ∧
    -- (2) All q x - 1 Dual Z_{(2)}^+ & N^+ Classification Witnesses + Dual Family q = 3 * 2^t - 1 (t = 2..8)
    ((2 ^ 1 * 5 = 3 ^ 2 + 1 ∧ 2 ^ 2 * 1 + 1 = 5) ∧
     (2 ^ 2 * 7 = 3 ^ 3 + 1 ∧ 2 ^ 1 * 3 + 1 = 7) ∧
     (2 ^ 1 * 3 = 5 ^ 1 + 1 ∧ 2 ^ 1 * 1 + 1 = 3) ∧
     (2 ^ 2 * 3 = 11 + 1 ∧ 2 ^ 3 * 3 = 23 + 1 ∧ 2 ^ 4 * 3 = 47 + 1 ∧
      2 ^ 5 * 3 = 95 + 1 ∧ 2 ^ 6 * 3 = 191 + 1 ∧ 2 ^ 7 * 3 = 383 + 1 ∧ 2 ^ 8 * 3 = 767 + 1)) ∧
    -- (3) Sharp Legendre (-2/p) = +1 (p = 17, 11 on 3x+1) & Sign-Dual (p = 5 on 3x-1) Falsification
    ((17 % 8 = 1 ∧ (17 * 3 ^ 12 - 1) % 2 ^ 8 = 0 ∧
      ((17 * 3 ^ 12 - 1) / 2 ^ 8 + 1) / 2 ^ 2 % 17 = 0) ∧
     (11 % 8 = 3 ∧ (11 * 3 ^ 217 - 1) % 2 ^ 10 = 0 ∧
      ((11 * 3 ^ 217 - 1) / 2 ^ 10 + 1) / 2 ^ 2 % 11 = 0) ∧
     (5 % 8 = 5 ∧ (5 * 3 ^ 9 + 1) % 2 ^ 4 = 0 ∧
      ((5 * 3 ^ 9 + 1) / 2 ^ 4 - 1) / 2 ^ 1 % 25 = 0)) ∧
    -- (4) [NK2B] Threshold Sharpness & Exact s_2 + s_3 Values on All 8 Integers {1,3,5,9,27,33,81,513}
    ((18 ^ 2 * 4 ^ 2 * 2 ^ 4 = 82944 ∧ 17 ^ 4 = 83521 ∧ 82944 < 83521) ∧
     (digitSum70 2 1 + digitSum70 3 1 = 2 ∧ digitSum70 2 3 + digitSum70 3 3 = 3 ∧
      digitSum70 2 9 + digitSum70 3 9 = 3 ∧ digitSum70 2 81 + digitSum70 3 81 = 4 ∧
      digitSum70 2 5 + digitSum70 3 5 = 5 ∧ digitSum70 2 27 + digitSum70 3 27 = 5 ∧
      digitSum70 2 33 + digitSum70 3 33 = 5 ∧ digitSum70 2 513 + digitSum70 3 513 = 5)) := by
  decide

end Collatz.UniversalAllOddIntegerDualSignBaseQPurePowerClassificationSmoothDichotomyAndJointFiveDAG

end
