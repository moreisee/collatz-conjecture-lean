module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Dual-Base `(s_2, s_q)` Exact Carry Conservation, Zero-Cap Base-`3` Pure-Power Exclusions,
# All-`N` `2`-Adic `3^N` Tower Density-`2/3` Rigidity, and Exhaustive `A ≤ 150` (`∀ r ≥ 1`) `s_2 ≤ 2` DAG Collapse

Phase 25 Wave 11 (Milestone Wave 69 — `[NF2B + NG2B + NH2]` Pure Theory, ZERO-PNT, `0` `Collatz/` deps,
ONLY `2` Mathlib tactic imports `Linarith` + `Ring`, `0` `ℝ`, `0` `ZMod`).

## Main Flagship Public Theorems

1. `universal_dual_base_digit_sum_carry_conservation_and_sign_duality` (`[NH2]`):
   - Unified kernel-reducible base-`q` digit sum `digitSum69 q n` (`q = 2` is exact binary popcount `s_2`;
     `q = 3` is exact ternary digit sum `s_3`) and exact Kummer carry count `carryBase69 q u v`.
   - Exact Kummer carry identity `s_q(u + v) + (q - 1) · carry_q(u, v) = s_q(u) + s_q(v)`, scale invariance
     `s_q(q^k · n) = s_q(n)`, disjoint zero-carry law (`v < q^k → carry_q(q^k u, v) = 0`), and odd-base
     parity miracle (`∀` odd `q ≥ 3`, `s_q(n) % 2 = n % 2`, so odd `t` has `s_q(t) ≤ 2 ↔ ∃ r, t = q^r`).
   - Exact per-wave & global `m`-wave base-`q` conservation for BOTH `q x + c` and sign-dual `q x - c`
     (`∀` odd `q ≥ 3, ∀ c ≥ 1, ∀ m ≥ 1`), with exact zero-carry regime `c(2^{b_j} - 1) < q^{a_j}`
     (automatic for `c = 1, b_j = 1`) and simultaneous pairing with base-`2` conservation.

2. `universal_zero_cap_base_three_pure_power_and_all_A_r_lte_exclusions` (`[NH2]` + All-`A` All-`r` LTE):
   - Elementary `4`-line pure-`ℕ` base-`3` bounds: `∀ d ≥ 3, 4 ≤ s_3(2^d)` (even) and `∀ b ≥ 3, 3 ≤ s_3(2^b - 1)` (odd).
   - Unconditional ZERO-CAP `s_3(t_j) ≤ 2 ∧ s_3(t_{j+1}) ≤ 2 ∧ b_j ∈ {1, 2}` collapse to trivial `{1}`
     (`a_j = 1 ∧ d_j = 2 ∧ a_{j+1} = 1 ∧ t_j = 1 ∧ t_{j+1} = 1 ∧ x_j = 1`), hence every nontrivial
     `s_3(t_j) = 1` `m`-wave circuit requires `3 ≤ b_j` at EVERY wave.
   - Unconditional ALL-`A` ALL-`r` `1`-wave pure-`3`-power `2`-adic LTE theorem (ZERO `A/r/b` cap):
     `∀ A ≥ 1, r ≥ 0, b ≥ 1, 3^{A + r} - 1 = 2^b · (2^A · 3^r - 1) ↔ A = 1 ∧ r = 0 ∧ b = 1`,
     killing ALL nontrivial `1`-wave `s_3(t_0) = 1` (`t_0 = 3^r`) circuits to `∞ × ∞`.

3. `universal_all_N_two_adic_three_pow_tower_density_two_thirds_exclusions`:
   - Exact ALL-`e` `2`-adic tower `(3^{2^e} - 1) / 2^{e+2} ≡ 1 (mod 4)` and `x' = (3^{2^e u} - 1) / 2^{e+2} ≡ u (mod 4)`.
   - Unconditional ALL-`N = a_j + r_j` (`t_j = 3^{r_j}`, including `t_j = 1`!) exclusions to `∞`:
     - Odd `N ≥ 3`: `d_j = 2 ∧ a_{j+1} = 1 ∧ 3 ≤ s_2(t_{j+1}) ∧ 3 ≤ s_3(t_{j+1})`;
     - `N = 2^e u` (`e ≥ 1, u ≡ 1 mod 4`): `d_j = e + 3 ∧ a_{j+1} = 1 ∧ (3 ≤ N → t_{j+1} ≠ 1)` (density `3/4`);
     - `N = 2^e u` (`e` odd, `u ≡ 1 mod 4`, `N ≥ 3`): `3 ≤ s_2(t_{j+1}) ∧ 3 ≤ s_3(t_{j+1})` (combined density `2/3` to `∞`!);
     - `N = 4 u` (`u ≡ 1 mod 4`, `N ≥ 20`): `3 ≤ s_3(t_{j+1})`.

4. `universal_exhaustive_weight_le_two_and_base_three_one_dag_collapse_up_to_150` (`[NF2B + NG2B]`):
   - Combines unconditional ALL-`A` ALL-`r` Non-Overlap Separation (`2 · 3^A ≤ 2^r → 3 ≤ s_2(t')`) with a
     pure-kernel `strip2Aux` sweep across `1 ≤ A ≤ 150` (`3^{150} ≈ 3.7 × 10^{71}`, `∀ r ≥ 1` to `∞`):
     EXACT `10`-edge classification (`3` `s_2 = 1` + `7` `s_2 = 2` edges, ZERO edges for `5 ≤ A ≤ 150`),
     strict ALL-`m` DAG collapse into `{1}` (`∀ j < m, a_j ≤ 150 ∧ s_2(t_j) ≤ 2 → ∀ j < m, (a_j, d_j, x_j) = (1, 2, 1)`).
   - Complete ALL-`m` ALL-`b_j` base-`3` `s_3(t_j) = 1` DAG collapse up to `a_j + r_j ≤ 150` into `{1}`.

5. `wave69_mandatory_four_way_sharp_falsification` (`decide`, `0` axioms):
   - Exact dual-base `(s_2, s_q)` carry counts on `3x + 1 {1}`, ALL `3` positive `5x + 1` cycles,
     BOTH positive `3x - 1` cycles, and `3x + 5` cycles (`{19, 31, 49}`, `{23, 37, 29}`).
   - Sharp falsification of `s_2 ≤ 2` DAG (`5x + 1 {13, 33, 83}`, `3x - 1 {5, 7}`, `3x - 1 {17..91}`),
     sharp falsification of `s_3 = 1 ∧ b ≤ 2` (`3x - 1 {5, 7}`, `3x + 5 {19, 31, 49}`),
     rational `ℤ_{(2)}` witness, all `10` edges, and base-`3` bound sharpness.
-/

@[expose] public section

namespace Collatz.UniversalDualBaseCarryConservationZeroCapBaseThreeExclusionAndWeightLeTwoDAGCollapse

/-! ## §0. Public Core Definitions -/

/-- Heterogeneous `m`-wave circuit for `q x + c` (`q ≥ 3` odd, `c ≥ 1` odd). -/
def HetWaveCircuitPlus69 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Sign-dual heterogeneous `m`-wave circuit for `q x - c` (`q ≥ 3` odd, `c ≥ 1` odd). -/
def HetWaveCircuitMinus69 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j ∧ c < (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) +
    c * (q ^ a j - 2 ^ a j) / (q - 2) = q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPref69 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPref69 f k + f k

/-- Kernel-reducible base-`q` digit sum with structural fuel `f`. -/
def digitSumAux69 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % q + digitSumAux69 q fuel (n / q)

/-- Exact base-`q` digit sum `s_q(n)` (`q = 2` is binary popcount `s_2`; `q = 3` is ternary `s_3`). -/
def digitSum69 (q n : ℕ) : ℕ := digitSumAux69 q n n

/-- Exact base-`q` Kummer carry count `c_q(u, v) = (s_q(u) + s_q(v) - s_q(u + v)) / (q - 1)`. -/
def carryBase69 (q u v : ℕ) : ℕ :=
  (digitSum69 q u + digitSum69 q v - digitSum69 q (u + v)) / (q - 1)

/-! ## §1. Private Arithmetic & Base-`q` Digit-Sum Infrastructure -/

private theorem sumPref69_eq_of_eq {f g : ℕ → ℕ} {m : ℕ}
    (h : ∀ j < m, f j = g j) : sumPref69 f m = sumPref69 g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumPref69]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumPref69_add (f g : ℕ → ℕ) (m : ℕ) :
    sumPref69 (fun j => f j + g j) m = sumPref69 f m + sumPref69 g m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumPref69, ih]; omega

private theorem sumPref69_mul_left (c : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    sumPref69 (fun j => c * f j) m = c * sumPref69 f m := by
  induction m with
  | zero => simp [sumPref69]
  | succ k ih => simp only [sumPref69, ih]; ring

private theorem sumPref69_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref69 (fun j => f ((j + 1) % m)) m = sumPref69 f m := by
  have haux : ∀ k, k < m → sumPref69 (fun j => f ((j + 1) % m)) k + f 0 =
      sumPref69 f (k + 1) := by
    intro k hk
    induction k with
    | zero => simp [sumPref69]
    | succ r ih =>
      simp only [sumPref69]
      have hmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hprev := ih (by omega)
      simp only [sumPref69] at hprev
      omega
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm1]
  simp only [sumPref69]
  have hlast : (m - 1 + 1) % m = 0 := by
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  rw [hlast]
  have hmain := haux (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hmain
  exact hmain

private theorem pow_succ_sub_one_69 {b a : ℕ} (ha : 1 ≤ a) :
    b ^ a = b * b ^ (a - 1) := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  rw [pow_succ]; ring

private theorem pow_dvd_pow_69 {b k a : ℕ} (hka : k ≤ a) :
    b ^ k ∣ b ^ a :=
  ⟨b ^ (a - k), by rw [← pow_add, Nat.add_sub_of_le hka]⟩

private theorem two_pow_dvd_of_dvd_mul_odd_69 {a u : ℕ} (hu : u % 2 = 1) :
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

private theorem three_pow_dvd_of_dvd_mul_ndiv3_69 {a u : ℕ} (hu : u % 3 ≠ 0) :
    ∀ e, 3 ^ e ∣ a * u → 3 ^ e ∣ a := by
  intro e
  induction e generalizing a with
  | zero => intro _; exact one_dvd a
  | succ k ih =>
    rintro ⟨w, hw⟩
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    have ha_div3 : a % 3 = 0 := by
      rw [hpow] at hw
      have h1 : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
      have h2 : u = 3 * (u / 3) + u % 3 := (Nat.div_add_mod u 3).symm
      have hr1 : a % 3 < 3 := Nat.mod_lt a (by omega)
      have hr2 : u % 3 < 3 := Nat.mod_lt u (by omega)
      have hprod : (a * u) % 3 = ((a % 3) * (u % 3)) % 3 := by
        have hrew : a * u = 3 * (3 * (a / 3) * (u / 3) + (a / 3) * (u % 3) + (u / 3) * (a % 3)) +
            (a % 3) * (u % 3) := by
          conv_lhs => rw [h1, h2]
          ring
        rw [hrew, Nat.mul_add_mod]
      have h0 : (a * u) % 3 = 0 := by rw [hw, mul_assoc]; exact Nat.mul_mod_right 3 _
      rw [h0] at hprod
      have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hcases2 : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hcases with ha0 | ha1 | ha2
      · exact ha0
      · rcases hcases2 with hu1 | hu2
        · rw [ha1, hu1] at hprod; omega
        · rw [ha1, hu2] at hprod; omega
      · rcases hcases2 with hu1 | hu2
        · rw [ha2, hu1] at hprod; omega
        · rw [ha2, hu2] at hprod; omega
    have ha_eq : a = 3 * (a / 3) := by omega
    have hsub : 3 ^ k ∣ (a / 3) * u := ⟨w, by
      have : 3 * ((a / 3) * u) = 3 * (3 ^ k * w) := by
        calc 3 * ((a / 3) * u) = (3 * (a / 3)) * u := by ring
          _ = a * u := by rw [← ha_eq]
          _ = 3 ^ (k + 1) * w := hw
          _ = 3 * (3 ^ k * w) := by rw [hpow]; ring
      omega⟩
    rcases ih hsub with ⟨v, hv⟩
    exact ⟨v, by rw [hpow, ha_eq, hv]; ring⟩

private theorem pow_le_pow_q69 {q : ℕ} (hq : 3 ≤ q) (a : ℕ) : 2 ^ a ≤ q ^ a :=
  Nat.pow_le_pow_left (by omega) a

private theorem q_sub_two_dvd_pow_sub_pow_69 {q : ℕ} (hq : 3 ≤ q) (a : ℕ) :
    (q - 2) ∣ (q ^ a - 2 ^ a) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    refine ⟨q * w + 2 ^ k, ?_⟩
    have hle : 2 ^ k ≤ q ^ k := pow_le_pow_q69 hq k
    have hq_pos : 2 ≤ q := by omega
    have h1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h3 : q * q ^ k = q * (q ^ k - 2 ^ k) + q * 2 ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left q hle)]
    have h4 : (q - 2) * (q * w + 2 ^ k) = q * ((q - 2) * w) + (q - 2) * 2 ^ k := by ring
    have h5 : (q - 2) * 2 ^ k + 2 * 2 ^ k = q * 2 ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_pos]
    rw [h1, h2, h4, ← hw]
    omega

private theorem reduced_step_plus_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus69 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ ((d j - 1) + a ((j + 1) % m)) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + c * (2 ^ (d j - 1) - 1) := by
  have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hdiv_n := hC.2.2.1 ((j + 1) % m) hnxt
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hmul_n : 2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      (q - 2) * x ((j + 1) % m) + c := Nat.mul_div_cancel' hdiv_n
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) := by
    have hdvd : (q - 2) ∣ c * (q ^ a j - 2 ^ a j) :=
      dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_69 hq (a j)) c
    exact Nat.mul_div_cancel' hdvd
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j + c) - c * 2 ^ a j := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := pow_le_pow_q69 hq (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    have hl : q ^ a j * ((q - 2) * x j + c) = (q - 2) * (q ^ a j * x j) + c * q ^ a j := by ring
    rw [hsub] at hmul
    rw [hmul, hl]
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  have hpow_l : 2 ^ a j * (2 ^ ((d j - 1) + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) =
      2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
    rw [hpow, pow_add]
    calc 2 ^ a j * (2 ^ (d j - 1) * 2 ^ a ((j + 1) % m) *
          (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))
        = 2 ^ a j * 2 ^ (d j - 1) *
          (2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) := by ring
      _ = 2 ^ a j * 2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by rw [hmul_n]
  have hpow_r : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + c * (2 ^ (d j - 1) - 1)) =
      q ^ a j * ((q - 2) * x j + c) + c * (2 ^ (a j + d j - 1) - 2 ^ a j) := by
    have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ a j * (c * (2 ^ (d j - 1) - 1)) = c * (2 ^ (a j + d j - 1) - 2 ^ a j) := by
      rw [hpow]
      have hsub1 : c * (2 ^ (d j - 1) - 1) = c * 2 ^ (d j - 1) - c := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hsub2 : 2 ^ a j * (c * 2 ^ (d j - 1) - c) =
          2 ^ a j * (c * 2 ^ (d j - 1)) - 2 ^ a j * c := Nat.mul_sub_left_distrib _ _ _
      have hsub3 : c * (2 ^ a j * 2 ^ (d j - 1) - 2 ^ a j) =
          c * (2 ^ a j * 2 ^ (d j - 1)) - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
      rw [hsub1, hsub2, hsub3]
      have ha : 2 ^ a j * (c * 2 ^ (d j - 1)) = c * (2 ^ a j * 2 ^ (d j - 1)) := by ring
      have hb : 2 ^ a j * c = c * 2 ^ a j := by ring
      rw [ha, hb]
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + c * (2 ^ (d j - 1) - 1))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) +
            2 ^ a j * (c * (2 ^ (d j - 1) - 1)) := by ring
      _ = q ^ a j * ((q - 2) * x j + c) + c * (2 ^ (a j + d j - 1) - 2 ^ a j) := by
            rw [hmul_j, h2]
  have h2a_pos : 0 < 2 ^ a j := Nat.pow_pos (by omega)
  apply Nat.eq_of_mul_eq_mul_left h2a_pos
  rw [hpow_l, hpow_r]
  have hle2 : 2 ^ a j ≤ 2 ^ (a j + d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_c : c * 2 ^ a j ≤ q ^ a j * ((q - 2) * x j + c) := by
    have h1 : 2 ^ a j ≤ q ^ a j := pow_le_pow_q69 hq (a j)
    have h2 : c ≤ (q - 2) * x j + c := by omega
    exact Nat.mul_le_mul h2 h1 |> fun h => by linarith
  have hdist : 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ (a j + d j - 1) := by ring
  have hsub_c : c * (2 ^ (a j + d j - 1) - 2 ^ a j) = c * 2 ^ (a j + d j - 1) - c * 2 ^ a j :=
    Nat.mul_sub_left_distrib _ _ _
  have hcle2 : c * 2 ^ a j ≤ c * 2 ^ (a j + d j - 1) := Nat.mul_le_mul_left c hle2
  rw [hdist, hscaled, hsub_c]
  omega

private theorem reduced_step_minus_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus69 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ ((d j - 1) + a ((j + 1) % m)) * (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
      c * (2 ^ (d j - 1) - 1) =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) := by
  have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar_j := hC.1 j hj
  have hpar_n := hC.1 ((j + 1) % m) hnxt
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hdiv_n := hC.2.2.1 ((j + 1) % m) hnxt
  have hmul_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv_j
  have hmul_n : 2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) =
      (q - 2) * x ((j + 1) % m) - c := Nat.mul_div_cancel' hdiv_n
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) := by
    have hdvd : (q - 2) ∣ c * (q ^ a j - 2 ^ a j) :=
      dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_69 hq (a j)) c
    exact Nat.mul_div_cancel' hdvd
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * (q ^ a j - 2 ^ a j) =
      (q - 2) * (q ^ a j * x j) := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    exact hmul
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  have h2a_pos : 0 < 2 ^ a j := Nat.pow_pos (by omega)
  apply Nat.eq_of_mul_eq_mul_left h2a_pos
  have hl1 : 2 ^ a j * (2 ^ ((d j - 1) + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m))) =
      2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) := by
    rw [hpow, pow_add]
    calc 2 ^ a j * (2 ^ (d j - 1) * 2 ^ a ((j + 1) % m) *
          (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)))
        = 2 ^ a j * 2 ^ (d j - 1) *
          (2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m))) := by ring
      _ = 2 ^ a j * 2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m) - c) := by rw [hmul_n]
  have hl2 : 2 ^ a j * (c * (2 ^ (d j - 1) - 1)) = c * (2 ^ (a j + d j - 1) - 2 ^ a j) := by
    rw [hpow, Nat.mul_sub_left_distrib, mul_one, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have ha : 2 ^ a j * (c * 2 ^ (d j - 1)) = c * (2 ^ a j * 2 ^ (d j - 1)) := by ring
    have hb : 2 ^ a j * c = c * 2 ^ a j := by ring
    rw [ha, hb]
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) =
      q ^ a j * ((q - 2) * x j - c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j - c) := by rw [hmul_j]
  rw [Nat.mul_add, hl1, hl2, hr]
  have hle_q : 2 ^ a j ≤ q ^ a j := pow_le_pow_q69 hq (a j)
  have hle_2 : 2 ^ a j ≤ 2 ^ (a j + d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_n : 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) - c * 2 ^ (a j + d j - 1) := by
    rw [Nat.mul_sub_left_distrib]
    have ha : 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m)) =
        (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by ring
    have hb : 2 ^ (a j + d j - 1) * c = c * 2 ^ (a j + d j - 1) := by ring
    rw [ha, hb]
  have hsub_j : q ^ a j * ((q - 2) * x j - c) =
      (q - 2) * (q ^ a j * x j) - c * q ^ a j := by
    rw [Nat.mul_sub_left_distrib]
    have ha : q ^ a j * ((q - 2) * x j) = (q - 2) * (q ^ a j * x j) := by ring
    have hb : q ^ a j * c = c * q ^ a j := by ring
    rw [ha, hb]
  have hsub_2 : c * (2 ^ (a j + d j - 1) - 2 ^ a j) = c * 2 ^ (a j + d j - 1) - c * 2 ^ a j :=
    Nat.mul_sub_left_distrib _ _ _
  have hsub_q : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j :=
    Nat.mul_sub_left_distrib _ _ _
  have hcn : c * 2 ^ (a j + d j - 1) ≤ (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by
    have h1 : c ≤ (q - 2) * x ((j + 1) % m) := by omega
    calc c * 2 ^ (a j + d j - 1) ≤ ((q - 2) * x ((j + 1) % m)) * 2 ^ (a j + d j - 1) :=
          Nat.mul_le_mul_right _ h1
      _ = (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by ring
  have hcj : c * q ^ a j ≤ (q - 2) * (q ^ a j * x j) := by
    have h1 : c ≤ (q - 2) * x j := by omega
    calc c * q ^ a j ≤ ((q - 2) * x j) * q ^ a j := Nat.mul_le_mul_right _ h1
      _ = (q - 2) * (q ^ a j * x j) := by ring
  have hc2 : c * 2 ^ a j ≤ c * 2 ^ (a j + d j - 1) := Nat.mul_le_mul_left c hle_2
  have hcq : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle_q
  rw [hsub_n, hsub_2, hsub_j]
  rw [hsub_q] at hscaled
  omega

private theorem t_plus_odd_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus69 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  have heven : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0 := by omega
  rcases Nat.dvd_of_mod_eq_zero heven with ⟨k, hk⟩
  apply hndiv
  refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv
  rw [hk] at hmul
  rw [pow_succ]
  linarith

private theorem t_minus_odd_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus69 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  have heven : (((q - 2) * x j - c) / 2 ^ a j) % 2 = 0 := by omega
  rcases Nat.dvd_of_mod_eq_zero heven with ⟨k, hk⟩
  apply hndiv
  refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv
  rw [hk] at hmul
  rw [pow_succ]
  linarith

private theorem t_plus_pos_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus69 q c m x a d) {j : ℕ} (hj : j < m) :
    1 ≤ ((q - 2) * x j + c) / 2 ^ a j := by
  have hodd := t_plus_odd_69 hC hj
  exact Nat.pos_of_ne_zero fun h => by rw [h] at hodd; exact absurd hodd (by decide)

private theorem t_minus_pos_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus69 q c m x a d) {j : ℕ} (hj : j < m) :
    1 ≤ ((q - 2) * x j - c) / 2 ^ a j := by
  have hodd := t_minus_odd_69 hC hj
  exact Nat.pos_of_ne_zero fun h => by rw [h] at hodd; exact absurd hodd (by decide)

/-- Exact `2`-adic step identity `2^(d j - 1) * x_{j+1} = q^{a_j} t_j - c` for `q x + c` (`c = 1` or general `c`). -/
private theorem exact_v2_step_plus_69 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus69 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hstep := reduced_step_plus_69 hq hm hC hj
  have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hdiv_n := hC.2.2.1 ((j + 1) % m) hnxt
  have hmul_n : 2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      (q - 2) * x ((j + 1) % m) + c := Nat.mul_div_cancel' hdiv_n
  have hl : 2 ^ ((d j - 1) + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
    rw [pow_add, mul_assoc, hmul_n]
  rw [hl] at hstep
  have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : c * (2 ^ (d j - 1) - 1) = c * 2 ^ (d j - 1) - c := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hcle : c ≤ c * 2 ^ (d j - 1) := Nat.le_mul_of_pos_right c (by omega)
  rw [Nat.mul_add, hsub] at hstep
  have hcomm : 2 ^ (d j - 1) * c = c * 2 ^ (d j - 1) := by ring
  rw [hcomm] at hstep
  omega

/-- Structural fuel invariance for `digitSumAux69`. -/
private theorem digitSumAux69_succ_of_le {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n ≤ f → digitSumAux69 q (f + 1) n = digitSumAux69 q f n := by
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
      conv_lhs => unfold digitSumAux69
      conv_rhs => unfold digitSumAux69
      simp only [h0, ↓reduceIte]
      rw [ih (n / q) hdiv]

private theorem digitSumAux69_eq_of_le {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n ≤ f → digitSumAux69 q f n = digitSum69 q n := by
  intro f n hn
  unfold digitSum69
  induction f with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    by_cases hlt : n ≤ k
    · rw [digitSumAux69_succ_of_le hq k n hlt, ih hlt]
    · have heq : n = k + 1 := by omega
      subst heq; rfl

private theorem digitSum69_zero (q : ℕ) : digitSum69 q 0 = 0 := rfl

private theorem digitSum69_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum69 q n = if n = 0 then 0 else n % q + digitSum69 q (n / q) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hpos : 1 ≤ n := by omega
    have hdiv : n / q ≤ n - 1 := by
      have h1 : 2 * (n / q) ≤ n := by
        calc 2 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right _ hq
          _ ≤ n := Nat.mul_div_le n q
      omega
    have hnm : n = (n - 1) + 1 := by omega
    conv_lhs => unfold digitSum69; rw [hnm]; unfold digitSumAux69
    simp only [show (n - 1) + 1 ≠ 0 by omega, ↓reduceIte]
    rw [← hnm, digitSumAux69_eq_of_le hq (n - 1) (n / q) hdiv]
    simp [h0]

private theorem digitSum69_of_lt {q n : ℕ} (hq : 2 ≤ q) (hn : n < q) :
    digitSum69 q n = n := by
  rw [digitSum69_eq hq n]
  by_cases h0 : n = 0
  · simp [h0]
  · simp [h0, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, digitSum69_zero]

private theorem digitSum69_eq_zero_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum69 q n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hne
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [digitSum69_eq hq n] at h
      simp only [hne, ↓reduceIte] at h
      have hmod0 : n % q = 0 := by omega
      have hdiv0 : digitSum69 q (n / q) = 0 := by omega
      have hlt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      have hnq0 : n / q = 0 := by
        by_contra hne'
        exact ih (n / q) hlt hdiv0 hne'
      have hdecomp := Nat.div_add_mod n q
      rw [hnq0, hmod0] at hdecomp
      omega
  · intro h; subst h; rfl

private theorem digitSum69_pos_of_pos {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    1 ≤ digitSum69 q n := by
  by_contra h0
  have hz : digitSum69 q n = 0 := by omega
  have hn0 := (digitSum69_eq_zero_iff hq n).mp hz
  omega

private theorem digitSum69_mul_q_add {q : ℕ} (hq : 2 ≤ q) (u r : ℕ) (hr : r < q) :
    digitSum69 q (q * u + r) = r + digitSum69 q u := by
  by_cases h0 : q * u + r = 0
  · have hu0 : u = 0 := by
      by_contra hne; have : q * u ≥ q := Nat.le_mul_of_pos_right q (by omega); omega
    have hr0 : r = 0 := by omega
    subst hu0; subst hr0; simp [digitSum69_zero]
  · rw [digitSum69_eq hq (q * u + r)]
    simp only [h0, ↓reduceIte]
    have hmod : (q * u + r) % q = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (q * u + r) / q = u := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
    rw [hmod, hdiv]

private theorem digitSum69_mul_q {q : ℕ} (hq : 2 ≤ q) (u : ℕ) :
    digitSum69 q (q * u) = digitSum69 q u := by
  have h := digitSum69_mul_q_add hq u 0 (by omega)
  simpa using h

private theorem digitSum69_mul_pow_add_lt {q : ℕ} (hq : 2 ≤ q) :
    ∀ k u v, v < q ^ k → digitSum69 q (q ^ k * u + v) = digitSum69 q u + digitSum69 q v := by
  intro k
  induction k with
  | zero =>
    intro u v hv
    have hv0 : v = 0 := by simpa using hv
    subst hv0; simp [digitSum69_zero]
  | succ m ih =>
    intro u v hv
    have hdiv_lt : v / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ, mul_comm] using hv
    have hmod_lt : v % q < q := Nat.mod_lt v (by omega)
    have hv_eq : v = q * (v / q) + v % q := (Nat.div_add_mod v q).symm
    have hrew : q ^ (m + 1) * u + v = q * (q ^ m * u + v / q) + v % q := by
      rw [pow_succ]; linarith
    rw [hrew, digitSum69_mul_q_add hq _ _ hmod_lt, ih u (v / q) hdiv_lt]
    conv_rhs => rw [hv_eq]
    rw [digitSum69_mul_q_add hq _ _ hmod_lt]
    omega

private theorem digitSum69_mul_pow {q : ℕ} (hq : 2 ≤ q) (k u : ℕ) :
    digitSum69 q (q ^ k * u) = digitSum69 q u := by
  have h := digitSum69_mul_pow_add_lt hq k u 0 (Nat.pow_pos (by omega))
  simpa [digitSum69_zero] using h

private theorem digitSum69_succ_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum69 q (n + 1) ≤ digitSum69 q n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have hmod : n % q < q := Nat.mod_lt n (by omega)
    by_cases hcarry : n % q + 1 < q
    · conv_lhs => rw [hn]
      rw [show q * (n / q) + n % q + 1 = q * (n / q) + (n % q + 1) by omega]
      rw [digitSum69_mul_q_add hq _ _ hcarry]
      conv_rhs => rw [hn]
      rw [digitSum69_mul_q_add hq _ _ hmod]
      omega
    · have hm_eq : n % q + 1 = q := by omega
      have hn1 : n + 1 = q * (n / q + 1) := by linarith
      have hdiv_lt : n / q < n := by
        have hpos : 0 < n := by omega
        exact Nat.div_lt_self hpos (by omega)
      rw [hn1, digitSum69_mul_q hq (n / q + 1)]
      have hih := ih (n / q) hdiv_lt
      conv_rhs => rw [hn]
      rw [digitSum69_mul_q_add hq _ _ hmod]
      omega

private theorem digitSum69_add_le {q : ℕ} (hq : 2 ≤ q) (u v : ℕ) :
    digitSum69 q (u + v) ≤ digitSum69 q u + digitSum69 q v := by
  have hgen : ∀ s u v, u + v = s → digitSum69 q (u + v) ≤ digitSum69 q u + digitSum69 q v := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro u v hsum
      by_cases hu0 : u = 0
      · subst hu0; simp [digitSum69_zero]
      by_cases hv0 : v = 0
      · subst hv0; simp [digitSum69_zero]
      have hu_eq : u = q * (u / q) + u % q := (Nat.div_add_mod u q).symm
      have hv_eq : v = q * (v / q) + v % q := (Nat.div_add_mod v q).symm
      have hru : u % q < q := Nat.mod_lt u (by omega)
      have hrv : v % q < q := Nat.mod_lt v (by omega)
      have hdu : u / q < u := Nat.div_lt_self (by omega) (by omega)
      have hdv : v / q < v := Nat.div_lt_self (by omega) (by omega)
      have hlt : u / q + v / q < s := by omega
      have hih := ih (u / q + v / q) hlt (u / q) (v / q) rfl
      have hsu : digitSum69 q u = u % q + digitSum69 q (u / q) := by
        conv_lhs => rw [hu_eq]; exact digitSum69_mul_q_add hq _ _ hru
      have hsv : digitSum69 q v = v % q + digitSum69 q (v / q) := by
        conv_lhs => rw [hv_eq]; exact digitSum69_mul_q_add hq _ _ hrv
      by_cases hnc : u % q + v % q < q
      · have huv : u + v = q * (u / q + v / q) + (u % q + v % q) := by linarith
        rw [huv, digitSum69_mul_q_add hq _ _ hnc, hsu, hsv]; omega
      · have hrem : u % q + v % q - q < q := by omega
        have huv : u + v = q * (u / q + v / q + 1) + (u % q + v % q - q) := by
          have hdist : q * (u / q + v / q + 1) = q * (u / q) + q * (v / q) + q := by ring
          omega
        rw [huv, digitSum69_mul_q_add hq _ _ hrem, hsu, hsv]
        have hsucc := digitSum69_succ_le hq (u / q + v / q)
        omega
  exact hgen (u + v) u v rfl

private theorem digitSum69_mod_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∃ k, n = digitSum69 q n + (q - 1) * k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, by simp [digitSum69_zero]⟩
    · have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / q) hdiv_lt with ⟨k', hk'⟩
      refine ⟨n / q + k', ?_⟩
      rw [digitSum69_eq hq n]
      simp only [h0, ↓reduceIte]
      have hdecomp : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have hq1 : q * (n / q) = (q - 1) * (n / q) + n / q := by
        have : q = (q - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this]
        ring
      rw [Nat.mul_add]
      linarith

private theorem digitSum69_parity_odd_base {q : ℕ} (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (n : ℕ) :
    digitSum69 q n % 2 = n % 2 := by
  rcases digitSum69_mod_sub_one (by omega : 2 ≤ q) n with ⟨k, hk⟩
  have h2 : (q - 1) % 2 = 0 := by omega
  rcases Nat.dvd_of_mod_eq_zero h2 with ⟨t, ht⟩
  have hn : n = digitSum69 q n + 2 * (t * k) := by
    calc n = digitSum69 q n + (q - 1) * k := hk
      _ = digitSum69 q n + (2 * t) * k := by rw [ht]
      _ = digitSum69 q n + 2 * (t * k) := by ring
  omega

private theorem digitSum69_kummer_carry {q : ℕ} (hq : 2 ≤ q) (u v : ℕ) :
    digitSum69 q (u + v) + (q - 1) * carryBase69 q u v =
      digitSum69 q u + digitSum69 q v := by
  have hle := digitSum69_add_le hq u v
  rcases digitSum69_mod_sub_one hq u with ⟨cu, hcu⟩
  rcases digitSum69_mod_sub_one hq v with ⟨cv, hcv⟩
  rcases digitSum69_mod_sub_one hq (u + v) with ⟨cuv, hcuv⟩
  have hdiff : digitSum69 q u + digitSum69 q v - digitSum69 q (u + v) =
      (q - 1) * (cuv - (cu + cv)) := by
    have hmul : (q - 1) * cuv = (q - 1) * (cu + cv) +
        (digitSum69 q u + digitSum69 q v - digitSum69 q (u + v)) := by
      rw [Nat.mul_add]; omega
    have hcle : cu + cv ≤ cuv := by
      by_contra hgt
      have hlt : cuv + 1 ≤ cu + cv := by omega
      have : (q - 1) * (cuv + 1) ≤ (q - 1) * (cu + cv) := Nat.mul_le_mul_left (q - 1) hlt
      rw [Nat.mul_add, mul_one] at this
      omega
    rw [Nat.mul_sub_left_distrib]
    omega
  unfold carryBase69
  rw [hdiff, Nat.mul_div_cancel_left _ (by omega)]
  omega

private theorem carryBase69_zero_of_lt {q : ℕ} (hq : 2 ≤ q) {k u v : ℕ} (hv : v < q ^ k) :
    carryBase69 q (q ^ k * u) v = 0 := by
  unfold carryBase69
  rw [digitSum69_mul_pow_add_lt hq k u v hv, digitSum69_mul_pow hq k u]
  simp

/-- Base-`2` binary block identity `s_2(2^b - 1) = b`. -/
private theorem popcount69_mersenne (b : ℕ) : digitSum69 2 (2 ^ b - 1) = b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hrew : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]; omega
    rw [hrew, digitSum69_mul_q_add (by omega) _ 1 (by omega), ih]
    omega

private theorem digitSum69_two_odd_pred {n : ℕ} (hodd : n % 2 = 1) :
    digitSum69 2 n = digitSum69 2 (n - 1) + 1 := by
  have h1 : n = 2 * (n / 2) + 1 := by omega
  have h2 : n - 1 = 2 * (n / 2) := by omega
  conv_lhs => rw [h1]
  rw [digitSum69_mul_q_add (by omega) _ 1 (by omega), h2, digitSum69_mul_q (by omega)]
  omega

/-- Exact base-`2` carry-free conservation for `2^(b + an) * tn = X + (2^b - 1)` (`b ≥ 1`, `tn` odd). -/
private theorem popcount69_exact_plus_one {b an tn X : ℕ}
    (hb : 1 ≤ b) (_han : 1 ≤ an) (htn_odd : tn % 2 = 1)
    (heq : 2 ^ (b + an) * tn = X + (2 ^ b - 1)) :
    digitSum69 2 X = digitSum69 2 tn + an := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h2an_pos : 1 ≤ 2 ^ an := Nat.one_le_pow _ _ (by omega)
  have htn_pos : 1 ≤ tn := by omega
  have hpow : 2 ^ (b + an) = 2 ^ b * 2 ^ an := pow_add 2 b an
  have hrew : X = 2 ^ b * (2 ^ an * tn - 1) + 1 := by
    have hm1 : 1 ≤ 2 ^ an * tn := Nat.mul_pos h2an_pos htn_pos
    have hle : 2 ^ b ≤ 2 ^ (b + an) * tn := by
      rw [hpow, mul_assoc]; exact Nat.le_mul_of_pos_right _ hm1
    rw [Nat.mul_sub_left_distrib, mul_one, ← mul_assoc, ← hpow]
    omega
  have hlt1 : 1 < 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  have h1 : digitSum69 2 X = digitSum69 2 (2 ^ an * tn - 1) + 1 := by
    rw [hrew, digitSum69_mul_pow_add_lt (by omega) b _ 1 hlt1,
      digitSum69_of_lt (q := 2) (n := 1) (by omega) (by omega)]
  have hrew2 : 2 ^ an * tn - 1 = 2 ^ an * (tn - 1) + (2 ^ an - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ an ≤ 2 ^ an * tn := Nat.le_mul_of_pos_right _ htn_pos
    omega
  have h2 : digitSum69 2 (2 ^ an * tn - 1) = digitSum69 2 (tn - 1) + an := by
    rw [hrew2, digitSum69_mul_pow_add_lt (by omega) an _ _ (by omega), popcount69_mersenne]
  have h3 := digitSum69_two_odd_pred htn_odd
  omega

/-- Exact base-`2` sign-dual conservation for `2^(b + an) * tn + (2^b - 1) = X`. -/
private theorem popcount69_exact_minus_one {b an tn X : ℕ}
    (heq : 2 ^ (b + an) * tn + (2 ^ b - 1) = X) :
    digitSum69 2 X = digitSum69 2 tn + b := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have hlt : 2 ^ b - 1 < 2 ^ b := by omega
  have hrew : X = 2 ^ b * (2 ^ an * tn) + (2 ^ b - 1) := by
    rw [← heq, pow_add]; ring
  rw [hrew, digitSum69_mul_pow_add_lt (by omega) b _ _ hlt,
    digitSum69_mul_pow (by omega) an tn, popcount69_mersenne]

/-- Characterization `s_q(n) = 1 ↔ ∃ r, n = q^r` for ALL `q ≥ 2`. -/
private theorem digitSum69_eq_one_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum69 q n = 1 ↔ ∃ r, n = q ^ r := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [digitSum69_zero] at h
      · rw [digitSum69_eq hq n] at h
        simp only [h0, ↓reduceIte] at h
        have hdecomp : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        by_cases hmod : n % q = 0
        · have hdiv1 : digitSum69 q (n / q) = 1 := by omega
          have hlt : n / q < n := Nat.div_lt_self (by omega) (by omega)
          rcases ih (n / q) hlt hdiv1 with ⟨r, hr⟩
          refine ⟨r + 1, ?_⟩
          rw [pow_succ]
          calc n = q * (n / q) + n % q := hdecomp
            _ = q * q ^ r + 0 := by rw [hr, hmod]
            _ = q ^ r * q := by ring
        · have hmod1 : n % q = 1 := by omega
          have hdiv0 : digitSum69 q (n / q) = 0 := by omega
          have hnq0 : n / q = 0 := (digitSum69_eq_zero_iff hq _).mp hdiv0
          refine ⟨0, ?_⟩
          rw [hnq0, hmod1] at hdecomp
          simpa using hdecomp
  · rintro ⟨r, rfl⟩
    have h1 : q ^ r = q ^ r * 1 := by ring
    rw [h1, digitSum69_mul_pow hq r 1, digitSum69_of_lt hq (by omega)]

/-- For odd `q ≥ 3` and odd `t`, `s_q(t) ≤ 2 ↔ s_q(t) = 1 ↔ ∃ r, t = q^r`. -/
private theorem digitSum69_odd_le_two_iff {q t : ℕ} (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (ht_odd : t % 2 = 1) :
    digitSum69 q t ≤ 2 ↔ ∃ r, t = q ^ r := by
  have hpar := digitSum69_parity_odd_base hq hq_odd t
  constructor
  · intro hle
    have h1 : digitSum69 q t = 1 := by omega
    exact (digitSum69_eq_one_iff (by omega) t).mp h1
  · intro hex
    have h1 : digitSum69 q t = 1 := (digitSum69_eq_one_iff (by omega) t).mpr hex
    omega

/-! ### Flagship Public Theorem 1 (`[NH2]`): Universal Dual-Base `(s_2, s_q)` Exact Carry Conservation & Sign Duality -/

/-- **Flagship Theorem 1 (`[NH2]`, Universal Dual-Base `(s_2, s_q)` Exact Carry Conservation & Sign Duality)**:
For EVERY base `q ≥ 2`, EVERY odd base `q ≥ 3`, EVERY odd `c ≥ 1`, and EVERY `m ≥ 1`:
1. Exact Base-`q` Kummer Carry Law (`s_q(u + v) + (q - 1) · carry_q(u, v) = s_q(u) + s_q(v)`),
   scale invariance (`s_q(q^k · n) = s_q(n)`), disjoint zero-carry (`v < q^k → carry_q(q^k u, v) = 0`),
   and odd-base parity miracle (`∀` odd `q ≥ 3`, `s_q(n) % 2 = n % 2` & odd `t` has `s_q(t) ≤ 2 ↔ ∃ r, t = q^r`).
2. Exact per-wave & global `m`-wave base-`q` conservation on `q x + c` circuits, exact zero-carry
   regime `c(2^{b_j} - 1) < q^{a_j}` (automatic at `c = 1, b_j = 1`), and simultaneous base-`2` pairing at `c = 1`.
3. Exact per-wave & global `m`-wave base-`q` sign-dual conservation on `q x - c` circuits, and
   simultaneous base-`2` sign-dual pairing at `c = 1`. -/
theorem universal_dual_base_digit_sum_carry_conservation_and_sign_duality :
    -- (1) Universal Base-q Kummer Carry Law, Scale Invariance, Disjoint Zero-Carry & Odd-Base Parity
    ((∀ q ≥ 2, ∀ u v,
        digitSum69 q (u + v) ≤ digitSum69 q u + digitSum69 q v ∧
        digitSum69 q (u + v) + (q - 1) * carryBase69 q u v = digitSum69 q u + digitSum69 q v) ∧
     (∀ q ≥ 2, ∀ k u, digitSum69 q (q ^ k * u) = digitSum69 q u) ∧
     (∀ q ≥ 2, ∀ k u v, v < q ^ k →
        carryBase69 q (q ^ k * u) v = 0 ∧
        digitSum69 q (q ^ k * u + v) = digitSum69 q u + digitSum69 q v) ∧
     (∀ q ≥ 3, q % 2 = 1 → ∀ n,
        digitSum69 q n % 2 = n % 2 ∧
        (n % 2 = 1 → (digitSum69 q n ≤ 2 ↔ ∃ r, n = q ^ r)))) ∧
    -- (2) Universal q x + c Base-q Exact Carry Conservation + Zero-Carry + Simultaneous Base-2 Pairing
    (∀ q c m, 3 ≤ q → q % 2 = 1 → 1 ≤ c → 1 ≤ m →
      ∀ x a d, HetWaveCircuitPlus69 q c m x a d →
        let t := fun j => ((q - 2) * x j + c) / 2 ^ a j
        let b := fun j => d j - 1
        let D := fun j => b j + a ((j + 1) % m)
        let M := fun j => c * (2 ^ b j - 1)
        (∀ j < m,
          digitSum69 q (2 ^ D j * t ((j + 1) % m)) +
            (q - 1) * carryBase69 q (q ^ a j * t j) (M j) =
            digitSum69 q (t j) + digitSum69 q (M j) ∧
          (M j < q ^ a j →
            carryBase69 q (q ^ a j * t j) (M j) = 0 ∧
            digitSum69 q (2 ^ D j * t ((j + 1) % m)) =
              digitSum69 q (t j) + digitSum69 q (M j)) ∧
          (c = 1 → d j = 2 →
            carryBase69 q (q ^ a j * t j) (M j) = 0 ∧
            digitSum69 q (2 ^ D j * t ((j + 1) % m)) = digitSum69 q (t j) + 1) ∧
          (c = 1 → 2 ≤ d j →
            digitSum69 2 (q ^ a j * t j) = digitSum69 2 (t ((j + 1) % m)) + a ((j + 1) % m))) ∧
        sumPref69 (fun j => digitSum69 q (2 ^ D j * t ((j + 1) % m))) m +
          (q - 1) * sumPref69 (fun j => carryBase69 q (q ^ a j * t j) (M j)) m =
          sumPref69 (fun j => digitSum69 q (t j)) m +
          sumPref69 (fun j => digitSum69 q (M j)) m) ∧
    -- (3) Universal q x - c Sign-Dual Base-q Exact Carry Conservation + Simultaneous Base-2 Pairing
    (∀ q c m, 3 ≤ q → q % 2 = 1 → 1 ≤ c → 1 ≤ m →
      ∀ x a d, HetWaveCircuitMinus69 q c m x a d →
        let t := fun j => ((q - 2) * x j - c) / 2 ^ a j
        let b := fun j => d j - 1
        let D := fun j => b j + a ((j + 1) % m)
        let M := fun j => c * (2 ^ b j - 1)
        (∀ j < m,
          digitSum69 q (t j) +
            (q - 1) * carryBase69 q (2 ^ D j * t ((j + 1) % m)) (M j) =
            digitSum69 q (2 ^ D j * t ((j + 1) % m)) + digitSum69 q (M j) ∧
          (c = 1 →
            digitSum69 2 (q ^ a j * t j) = digitSum69 2 (t ((j + 1) % m)) + b j)) ∧
        sumPref69 (fun j => digitSum69 q (t j)) m +
          (q - 1) * sumPref69 (fun j => carryBase69 q (2 ^ D j * t ((j + 1) % m)) (M j)) m =
          sumPref69 (fun j => digitSum69 q (2 ^ D j * t ((j + 1) % m))) m +
          sumPref69 (fun j => digitSum69 q (M j)) m) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq u v
    exact ⟨digitSum69_add_le hq u v, digitSum69_kummer_carry hq u v⟩
  · intro q hq k u
    exact digitSum69_mul_pow hq k u
  · intro q hq k u v hv
    exact ⟨carryBase69_zero_of_lt hq hv, digitSum69_mul_pow_add_lt hq k u v hv⟩
  · intro q hq hqo n
    exact ⟨digitSum69_parity_odd_base hq hqo n, fun hn => digitSum69_odd_le_two_iff hq hqo hn⟩
  · intro q c m hq _hqo _hc hm x a d hC
    dsimp only
    set t := fun j => ((q - 2) * x j + c) / 2 ^ a j
    set b := fun j => d j - 1
    set D := fun j => b j + a ((j + 1) % m)
    set M := fun j => c * (2 ^ b j - 1)
    have hwave : ∀ j < m,
        digitSum69 q (2 ^ D j * t ((j + 1) % m)) +
          (q - 1) * carryBase69 q (q ^ a j * t j) (M j) =
          digitSum69 q (t j) + digitSum69 q (M j) := by
      intro j hj
      have hstep := reduced_step_plus_69 hq hm hC hj
      change 2 ^ D j * t ((j + 1) % m) = q ^ a j * t j + M j at hstep
      rw [hstep]
      have hk := digitSum69_kummer_carry (by omega : 2 ≤ q) (q ^ a j * t j) (M j)
      rw [digitSum69_mul_pow (by omega : 2 ≤ q) (a j) (t j)] at hk
      exact hk
    refine ⟨?_, ?_⟩
    · intro j hj
      have hstep := reduced_step_plus_69 hq hm hC hj
      change 2 ^ D j * t ((j + 1) % m) = q ^ a j * t j + M j at hstep
      refine ⟨hwave j hj, ?_, ?_, ?_⟩
      · intro hlt
        refine ⟨carryBase69_zero_of_lt (by omega : 2 ≤ q) hlt, ?_⟩
        rw [hstep, digitSum69_mul_pow_add_lt (by omega : 2 ≤ q) (a j) (t j) (M j) hlt]
      · intro hc1 hd2
        have hMj : M j = 1 := by
          change c * (2 ^ (d j - 1) - 1) = 1
          rw [hc1, hd2]; decide
        have hlt : M j < q ^ a j := by
          have ha1 := (hC.1 j hj).2.2.1
          have hpow : q ^ 1 ≤ q ^ a j := Nat.pow_le_pow_right (by omega) ha1
          rw [pow_one] at hpow
          rw [hMj]; omega
        refine ⟨carryBase69_zero_of_lt (by omega : 2 ≤ q) hlt, ?_⟩
        rw [hstep, digitSum69_mul_pow_add_lt (by omega : 2 ≤ q) (a j) (t j) (M j) hlt,
          hMj, digitSum69_of_lt (q := q) (n := 1) (by omega) (by omega)]
      · intro hc1 hd2
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have han1 : 1 ≤ a ((j + 1) % m) := (hC.1 _ hnxt).2.2.1
        have htn_odd : t ((j + 1) % m) % 2 = 1 := t_plus_odd_69 hC hnxt
        have hMj : M j = 2 ^ b j - 1 := by
          change c * (2 ^ b j - 1) = 2 ^ b j - 1
          rw [hc1, one_mul]
        rw [hMj] at hstep
        have hb1 : 1 ≤ b j := by change 1 ≤ d j - 1; omega
        exact popcount69_exact_plus_one hb1 han1 htn_odd hstep
    · have hsum := sumPref69_eq_of_eq hwave
      rw [sumPref69_add, sumPref69_mul_left, sumPref69_add] at hsum
      exact hsum
  · intro q c m hq _hqo _hc hm x a d hC
    dsimp only
    set t := fun j => ((q - 2) * x j - c) / 2 ^ a j
    set b := fun j => d j - 1
    set D := fun j => b j + a ((j + 1) % m)
    set M := fun j => c * (2 ^ b j - 1)
    have hwave : ∀ j < m,
        digitSum69 q (t j) +
          (q - 1) * carryBase69 q (2 ^ D j * t ((j + 1) % m)) (M j) =
          digitSum69 q (2 ^ D j * t ((j + 1) % m)) + digitSum69 q (M j) := by
      intro j hj
      have hstep := reduced_step_minus_69 hq hm hC hj
      change 2 ^ D j * t ((j + 1) % m) + M j = q ^ a j * t j at hstep
      have hk := digitSum69_kummer_carry (by omega : 2 ≤ q) (2 ^ D j * t ((j + 1) % m)) (M j)
      rw [hstep, digitSum69_mul_pow (by omega : 2 ≤ q) (a j) (t j)] at hk
      exact hk
    refine ⟨?_, ?_⟩
    · intro j hj
      refine ⟨hwave j hj, ?_⟩
      intro hc1
      have hstep := reduced_step_minus_69 hq hm hC hj
      change 2 ^ D j * t ((j + 1) % m) + M j = q ^ a j * t j at hstep
      have hMj : M j = 2 ^ b j - 1 := by
        change c * (2 ^ b j - 1) = 2 ^ b j - 1
        rw [hc1, one_mul]
      rw [hMj] at hstep
      exact popcount69_exact_minus_one hstep
    · have hsum := sumPref69_eq_of_eq hwave
      rw [sumPref69_add, sumPref69_mul_left, sumPref69_add] at hsum
      exact hsum


/-! ## §2. Private Base-`3` & `2`-Adic LTE Helpers + Flagship Public Theorem 2 (`[NH2]` + All-`A` All-`r` LTE) -/

private theorem three_pow_odd_69 (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem three_pow_mod_eight_69 (n : ℕ) :
    (n % 2 = 0 → 3 ^ n % 8 = 1) ∧ (n % 2 = 1 → 3 ^ n % 8 = 3) := by
  induction n with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk := ih.2 (by omega); omega
    · have hk := ih.1 (by omega); omega

private theorem two_pow_mod_three_69 (n : ℕ) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk := ih.2 (by omega); omega
    · have hk := ih.1 (by omega); omega

private theorem nine_pow_mod_sixteen_69 (k : ℕ) :
    (k % 2 = 0 → 9 ^ k % 16 = 1) ∧ (k % 2 = 1 → 9 ^ k % 16 = 9) := by
  induction k with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ m ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm := ih.2 (by omega); omega
    · have hm := ih.1 (by omega); omega

private theorem unique_odd_part_69 {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (heq : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 2 = 1 → q % 2 = 1 → 2 ^ u * p = 2 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 2 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h1 : 1 ≤ v - u := by omega
      have h2 : 2 ^ (v - u) = 2 * 2 ^ (v - u - 1) := pow_succ_sub_one_69 h1
      rw [h2, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have h := hle b a y x hy hx heq.symm (by omega)
    exact ⟨h.1.symm, h.2.symm⟩

private theorem unique_three_free_part_69 {a b x y : ℕ}
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) (heq : 3 ^ a * x = 3 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 3 ≠ 0 → q % 3 ≠ 0 → 3 ^ u * p = 3 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 3 ^ v = 3 ^ u * 3 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 3 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h1 : 1 ≤ v - u := by omega
      have h3 : 3 ^ (v - u) = 3 * 3 ^ (v - u - 1) := pow_succ_sub_one_69 h1
      rw [h3, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have h := hle b a y x hy hx heq.symm (by omega)
    exact ⟨h.1.symm, h.2.symm⟩

/-- Characterization of `s_3(n) = 2`: either `2 * 3^r` or `3^u + 3^v`. -/
private theorem digitSum69_three_eq_two_cases (n : ℕ) (h : digitSum69 3 n = 2) :
    (∃ r, n = 2 * 3 ^ r) ∨ (∃ u v, n = 3 ^ u + 3 ^ v) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [digitSum69_zero] at h
    · rw [digitSum69_eq (by omega) n] at h
      simp only [h0, ↓reduceIte] at h
      have hdecomp : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by omega)
      by_cases hm0 : n % 3 = 0
      · have hd2 : digitSum69 3 (n / 3) = 2 := by omega
        have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by omega)
        rcases ih (n / 3) hlt hd2 with ⟨r, hr⟩ | ⟨u, v, huv⟩
        · left; refine ⟨r + 1, ?_⟩; rw [pow_succ]; linarith
        · right; refine ⟨u + 1, v + 1, ?_⟩; rw [pow_succ, pow_succ]; linarith
      · by_cases hm1 : n % 3 = 1
        · have hd1 : digitSum69 3 (n / 3) = 1 := by omega
          rcases (digitSum69_eq_one_iff (by omega) (n / 3)).mp hd1 with ⟨r, hr⟩
          right; refine ⟨r + 1, 0, ?_⟩; rw [pow_succ]; linarith
        · have hm2 : n % 3 = 2 := by omega
          have hd0 : digitSum69 3 (n / 3) = 0 := by omega
          have hnq0 : n / 3 = 0 := (digitSum69_eq_zero_iff (by omega) _).mp hd0
          left; refine ⟨0, ?_⟩; omega

/-- `4`-line pure-`ℕ` base-`3` lemma: `∀ d ≥ 3, 4 ≤ s_3(2^d)` (even). -/
private theorem digitSum69_three_two_pow_ge_four {d : ℕ} (hd : 3 ≤ d) :
    4 ≤ digitSum69 3 (2 ^ d) ∧ digitSum69 3 (2 ^ d) % 2 = 0 := by
  have h2d_even : 2 ^ d % 2 = 0 := by
    have : 2 ^ d = 2 * 2 ^ (d - 1) := pow_succ_sub_one_69 (by omega)
    omega
  have hpar : digitSum69 3 (2 ^ d) % 2 = 0 := by
    rw [digitSum69_parity_odd_base (by omega) (by decide), h2d_even]
  have hpos : 1 ≤ digitSum69 3 (2 ^ d) := digitSum69_pos_of_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  have hne2 : digitSum69 3 (2 ^ d) ≠ 2 := by
    intro h2
    have h8 : 8 ∣ 2 ^ d := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_69 hd
    rcases h8 with ⟨q8, hq8⟩
    have hmod3 : 2 ^ d % 3 ≠ 0 := by
      have h := two_pow_mod_three_69 d
      by_cases hp : d % 2 = 0
      · have := h.1 hp; omega
      · have := h.2 (by omega); omega
    rcases digitSum69_three_eq_two_cases (2 ^ d) h2 with ⟨r, hr⟩ | ⟨u, v, huv⟩
    · have hrodd := three_pow_odd_69 r
      omega
    · have h3mod : ∀ w, 3 ^ w % 8 = 1 ∨ 3 ^ w % 8 = 3 := fun w => by
        by_cases hp : w % 2 = 0
        · exact Or.inl ((three_pow_mod_eight_69 w).1 hp)
        · exact Or.inr ((three_pow_mod_eight_69 w).2 (by omega))
      by_cases hu0 : u = 0
      · subst hu0; simp at huv
        rcases h3mod v with h1 | h3 <;> omega
      · by_cases hv0 : v = 0
        · subst hv0; simp at huv
          rcases h3mod u with h1 | h3 <;> omega
        · have h3u : 3 ^ u = 3 * 3 ^ (u - 1) := pow_succ_sub_one_69 (by omega)
          have h3v : 3 ^ v = 3 * 3 ^ (v - 1) := pow_succ_sub_one_69 (by omega)
          rw [h3u, h3v] at huv; omega
  exact ⟨by omega, hpar⟩

/-- `4`-line pure-`ℕ` base-`3` lemma: `∀ b ≥ 3, 3 ≤ s_3(2^b - 1)` (odd). -/
private theorem digitSum69_three_mersenne_ge_three {b : ℕ} (hb : 3 ≤ b) :
    3 ≤ digitSum69 3 (2 ^ b - 1) ∧ digitSum69 3 (2 ^ b - 1) % 2 = 1 := by
  have h8 : 8 ∣ 2 ^ b := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_69 hb
  rcases h8 with ⟨q8, hq8⟩
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have hpar : digitSum69 3 (2 ^ b - 1) % 2 = 1 := by
    rw [digitSum69_parity_odd_base (by omega) (by decide)]; omega
  have hne1 : digitSum69 3 (2 ^ b - 1) ≠ 1 := by
    intro h1s
    rcases (digitSum69_eq_one_iff (by omega) (2 ^ b - 1)).mp h1s with ⟨r, hr⟩
    by_cases hp : r % 2 = 0
    · have := (three_pow_mod_eight_69 r).1 hp; omega
    · have := (three_pow_mod_eight_69 r).2 (by omega); omega
  exact ⟨by omega, hpar⟩

/-- Pure-`ℕ` `2`-adic LTE upper bound: `∀ k ≥ 1, 2^e ∣ (3^(2k) - 1) → 2^e ≤ 8 * k`. -/
private theorem two_adic_lte_three_even_69 :
    ∀ k, 1 ≤ k → ∀ e, 2 ^ e ∣ (3 ^ (2 * k) - 1) → 2 ^ e ≤ 8 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk e hdvd
    by_cases hodd : k % 2 = 1
    · have h9k : 3 ^ (2 * k) = 9 ^ k := by
        rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
      have hmod16 : 9 ^ k % 16 = 9 := (nine_pow_mod_sixteen_69 k).2 hodd
      have he_le : e ≤ 3 := by
        by_contra hgt
        have h16 : 16 ∣ 2 ^ e := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow_69 (by omega)
        have h16_dvd : 16 ∣ (9 ^ k - 1) := by rw [← h9k]; exact dvd_trans h16 hdvd
        have h9pos : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by omega)
        rcases h16_dvd with ⟨w, hw⟩
        omega
      have hpow : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) he_le
      omega
    · have heven : k % 2 = 0 := by omega
      set k' := k / 2
      have hk_eq : k = 2 * k' := by omega
      have hk'_pos : 1 ≤ k' := by omega
      have hlt : k' < k := by omega
      by_cases he0 : e = 0
      · subst he0; simp; omega
      · have h1 : 1 ≤ 3 ^ (2 * k') := Nat.one_le_pow _ _ (by omega)
        have hfact : 3 ^ (2 * k) - 1 = (3 ^ (2 * k') - 1) * (3 ^ (2 * k') + 1) := by
          have hsq : 3 ^ (2 * k) = 3 ^ (2 * k') * 3 ^ (2 * k') := by
            rw [← pow_add, show 2 * k' + 2 * k' = 2 * k by omega]
          have : (3 ^ (2 * k') - 1) * (3 ^ (2 * k') + 1) + 1 =
              3 ^ (2 * k') * 3 ^ (2 * k') := by
            have := Nat.sub_add_cancel h1
            nlinarith
          omega
        have hmod8 : 3 ^ (2 * k') % 8 = 1 := (three_pow_mod_eight_69 (2 * k')).1 (by omega)
        set u := (3 ^ (2 * k') + 1) / 2
        have hu_eq : 3 ^ (2 * k') + 1 = 2 * u := by omega
        have hu_odd : u % 2 = 1 := by omega
        have he_sub : 2 ^ (e - 1) ∣ (3 ^ (2 * k') - 1) := by
          rcases hdvd with ⟨w, hw⟩
          rw [hfact, hu_eq] at hw
          have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_69 (by omega)
          rw [h2e] at hw
          have hw' : (3 ^ (2 * k') - 1) * u = 2 ^ (e - 1) * w := by
            have : 2 * ((3 ^ (2 * k') - 1) * u) = 2 * (2 ^ (e - 1) * w) := by linarith
            omega
          exact two_pow_dvd_of_dvd_mul_odd_69 hu_odd (e - 1) ⟨w, hw'⟩
        have hih := ih k' hlt hk'_pos (e - 1) he_sub
        have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_69 (by omega)
        omega

private theorem three_pow_ge_8r_69 : ∀ r, 3 ≤ r → 8 * r ≤ 3 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; decide
    · have hprev := ih (by omega)
      rw [pow_succ]; omega

private theorem three_pow_gt_8A_two_pow_69 : ∀ A, 12 ≤ A → 8 * A * 2 ^ A < 3 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 12
    · have hk11 : k = 11 := by omega
      subst hk11; decide
    · have hprev := ih (by omega)
      have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      have h2 : 8 * (k + 1) * 2 ^ (k + 1) = 16 * (k + 1) * 2 ^ k := by rw [pow_succ]; ring
      have h3 : 16 * (k + 1) ≤ 24 * k := by omega
      have h4 : 16 * (k + 1) * 2 ^ k ≤ 24 * k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h3
      have h5 : 24 * k * 2 ^ k = 3 * (8 * k * 2 ^ k) := by ring
      omega

private def checkSmall1W_B69 (A r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, b =>
    let ok := (A == 1 && r == 0 && b == 1) ||
      decide (3 ^ (A + r) - 1 ≠ 2 ^ b * (2 ^ A * 3 ^ r - 1))
    ok && checkSmall1W_B69 A r rem (b + 1)

private def checkSmall1W_R69 (A : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, r => checkSmall1W_B69 A r 7 1 && checkSmall1W_R69 A rem (r + 1)

private def checkSmall1W_A69 : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, A => checkSmall1W_R69 A 11 0 && checkSmall1W_A69 rem (A + 1)

private theorem checkSmall1W_A69_true : checkSmall1W_A69 11 1 = true := by decide

private theorem checkSmall1W_B69_sound {A r : ℕ} :
    ∀ rem b0, checkSmall1W_B69 A r rem b0 = true →
      ∀ b, b0 ≤ b → b < b0 + rem →
        3 ^ (A + r) - 1 = 2 ^ b * (2 ^ A * 3 ^ r - 1) → A = 1 ∧ r = 0 ∧ b = 1 := by
  intro rem
  induction rem with
  | zero => intro b0 _ b h1 h2; omega
  | succ k ih =>
    intro b0 hchk b h1 h2 heq
    unfold checkSmall1W_B69 at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    by_cases hb : b = b0
    · subst hb
      rcases hchk.1 with ⟨⟨hA, hr⟩, hb1⟩ | hne
      · exact ⟨hA, hr, hb1⟩
      · exact absurd heq hne
    · exact ih (b0 + 1) hchk.2 b (by omega) (by omega) heq

private theorem checkSmall1W_R69_sound {A : ℕ} :
    ∀ rem r0, checkSmall1W_R69 A rem r0 = true →
      ∀ r, r0 ≤ r → r < r0 + rem → ∀ b, 1 ≤ b → b ≤ 7 →
        3 ^ (A + r) - 1 = 2 ^ b * (2 ^ A * 3 ^ r - 1) → A = 1 ∧ r = 0 ∧ b = 1 := by
  intro rem
  induction rem with
  | zero => intro r0 _ r h1 h2; omega
  | succ k ih =>
    intro r0 hchk r h1 h2 b hb1 hb7 heq
    unfold checkSmall1W_R69 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hr : r = r0
    · subst hr
      exact checkSmall1W_B69_sound 7 1 hchk.1 b hb1 (by omega) heq
    · exact ih (r0 + 1) hchk.2 r (by omega) (by omega) b hb1 hb7 heq

private theorem checkSmall1W_A69_sound :
    ∀ rem A0, checkSmall1W_A69 rem A0 = true →
      ∀ A, A0 ≤ A → A < A0 + rem → ∀ r ≤ 10, ∀ b, 1 ≤ b → b ≤ 7 →
        3 ^ (A + r) - 1 = 2 ^ b * (2 ^ A * 3 ^ r - 1) → A = 1 ∧ r = 0 ∧ b = 1 := by
  intro rem
  induction rem with
  | zero => intro A0 _ A h1 h2; omega
  | succ k ih =>
    intro A0 hchk A h1 h2 r hr b hb1 hb7 heq
    unfold checkSmall1W_A69 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hA : A = A0
    · subst hA
      exact checkSmall1W_R69_sound 11 0 hchk.1 r (by omega) (by omega) b hb1 hb7 heq
    · exact ih (A0 + 1) hchk.2 A (by omega) (by omega) r hr b hb1 hb7 heq

/-- **Unconditional ALL-`A` ALL-`r` `1`-Wave Pure-`3`-Power `2`-Adic LTE Theorem (ZERO `A/r/b` Cap!)**:
`∀ A ≥ 1, r ≥ 0, b ≥ 1, 3^(A + r) - 1 = 2^b * (2^A * 3^r - 1) ↔ A = 1 ∧ r = 0 ∧ b = 1`. -/
private theorem all_A_r_one_wave_pow3_lte_69 {A r b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) :
    3 ^ (A + r) - 1 = 2 ^ b * (2 ^ A * 3 ^ r - 1) ↔ A = 1 ∧ r = 0 ∧ b = 1 := by
  constructor
  · intro heq
    have h3Ar_pos : 1 ≤ 3 ^ (A + r) := Nat.one_le_pow _ _ (by omega)
    have h2A3r_pos : 1 ≤ 2 ^ A * 3 ^ r :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    by_cases hodd : (A + r) % 2 = 1
    · have hmod8 : 3 ^ (A + r) % 8 = 3 := (three_pow_mod_eight_69 (A + r)).2 hodd
      have hb1 : b = 1 := by
        by_contra hne
        have h4 : 4 ∣ 2 ^ b := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
        have h4_dvd : 4 ∣ (3 ^ (A + r) - 1) := dvd_trans h4 ⟨2 ^ A * 3 ^ r - 1, heq⟩
        rcases h4_dvd with ⟨w, hw⟩; omega
      subst hb1
      have heq' : 3 ^ (A + r) + 1 = 2 ^ (A + 1) * 3 ^ r := by
        have h1 : 2 ^ 1 * (2 ^ A * 3 ^ r - 1) = 2 * (2 ^ A * 3 ^ r) - 2 := by
          rw [pow_one, Nat.mul_sub_left_distrib, mul_one]
        have h2 : 2 ^ (A + 1) * 3 ^ r = 2 * (2 ^ A * 3 ^ r) := by rw [pow_succ]; ring
        rw [h1] at heq
        rw [h2]
        omega
      have hr0 : r = 0 := by
        by_contra hr_ne
        have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := pow_succ_sub_one_69 (by omega)
        have h3Ar : 3 ^ (A + r) = 3 * 3 ^ (A + r - 1) := pow_succ_sub_one_69 (by omega)
        rw [h3r, h3Ar] at heq'
        have hmul : 2 ^ (A + 1) * (3 * 3 ^ (r - 1)) = 3 * (2 ^ (A + 1) * 3 ^ (r - 1)) := by ring
        rw [hmul] at heq'; omega
      subst hr0
      simp only [add_zero, pow_zero, mul_one] at heq' hmod8
      have hA1 : A = 1 := by
        by_contra hne
        have h8 : 8 ∣ 2 ^ (A + 1) := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_69 (by omega)
        rcases h8 with ⟨w, hw⟩; omega
      exact ⟨hA1, rfl, rfl⟩
    · -- Even `N = A + r = 2 * k`:
      set k := (A + r) / 2
      have hN_eq : A + r = 2 * k := by omega
      have hk_pos : 1 ≤ k := by omega
      have hlte : 2 ^ b ≤ 4 * (A + r) := by
        have hdvd : 2 ^ b ∣ (3 ^ (2 * k) - 1) := ⟨2 ^ A * 3 ^ r - 1, by rw [← hN_eq]; exact heq⟩
        have h8 := two_adic_lte_three_even_69 k hk_pos b hdvd
        omega
      -- Lower bound (1): `3^A < 2^b * 2^A` (from `3^(A+r) - 1 = 2^b*(2^A*3^r - 1)`):
      have hlb_A : 3 ^ A < 2 ^ b * 2 ^ A := by
        have h1 : 3 ^ (A + r) < 2 ^ b * (2 ^ A * 3 ^ r) := by
          have hsub : 2 ^ b * (2 ^ A * 3 ^ r - 1) = 2 ^ b * (2 ^ A * 3 ^ r) - 2 ^ b := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          have hle : 2 ^ b ≤ 2 ^ b * (2 ^ A * 3 ^ r) := Nat.le_mul_of_pos_right _ h2A3r_pos
          have h2b_ge2 : 2 ≤ 2 ^ b := by
            have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
          rw [hsub] at heq; omega
        have h2 : 3 ^ (A + r) = 3 ^ A * 3 ^ r := pow_add 3 A r
        have h3 : 2 ^ b * (2 ^ A * 3 ^ r) = (2 ^ b * 2 ^ A) * 3 ^ r := by ring
        rw [h2, h3] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      -- Lower bound (2): `3^r < 2^b` (since `3^r ∣ (2^b - 1)` when `r ≥ 1`, and `1 < 2^b` when `r = 0`!):
      have hlb_r : 3 ^ r < 2 ^ b := by
        by_cases hr0 : r = 0
        · subst hr0; simp; have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
        · have h3r_dvd : 3 ^ r ∣ (2 ^ b - 1) := by
            have hmul : 3 ^ r * (2 ^ (b + A) - 3 ^ A) = 2 ^ b - 1 := by
              have hstep : 3 ^ (A + r) + (2 ^ b - 1) = 2 ^ (b + A) * 3 ^ r := by
                have hsub : 2 ^ b * (2 ^ A * 3 ^ r - 1) = 2 ^ (b + A) * 3 ^ r - 2 ^ b := by
                  rw [Nat.mul_sub_left_distrib, mul_one, pow_add, mul_assoc]
                have hle : 2 ^ b ≤ 2 ^ (b + A) * 3 ^ r := by
                  have : 1 ≤ 2 ^ A * 3 ^ r := h2A3r_pos
                  calc 2 ^ b = 2 ^ b * 1 := (mul_one _).symm
                    _ ≤ 2 ^ b * (2 ^ A * 3 ^ r) := Nat.mul_le_mul_left _ this
                    _ = 2 ^ (b + A) * 3 ^ r := by rw [pow_add]; ring
                omega
              have h3Ar : 3 ^ (A + r) = 3 ^ r * 3 ^ A := by rw [pow_add]; ring
              rw [Nat.mul_sub_left_distrib]
              have hlt : 3 ^ A ≤ 2 ^ (b + A) := by
                have : 2 ^ (b + A) = 2 ^ b * 2 ^ A := pow_add 2 b A; omega
              have hle : 3 ^ r * 3 ^ A ≤ 3 ^ r * 2 ^ (b + A) := Nat.mul_le_mul_left _ hlt
              have hcomm : 3 ^ r * 2 ^ (b + A) = 2 ^ (b + A) * 3 ^ r := by ring
              omega
            exact ⟨2 ^ (b + A) - 3 ^ A, hmul.symm⟩
          have h2b_sub_pos : 0 < 2 ^ b - 1 := by
            have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
          have hle := Nat.le_of_dvd h2b_sub_pos h3r_dvd
          omega
      -- Combine to bound `A ≤ 11` and `r ≤ 10`!
      have hbox : A ≤ 11 ∧ r ≤ 10 := by
        by_cases hrA : A ≤ r
        · have hr_lt : 3 ^ r < 8 * r := by omega
          have hr_le2 : r ≤ 2 := by
            by_contra hge
            have := three_pow_ge_8r_69 r (by omega); omega
          exact ⟨by omega, by omega⟩
        · have hA_lt : 3 ^ A < 8 * A * 2 ^ A := by
            have h1 : 2 ^ b < 8 * A := by omega
            have h2 : 2 ^ b * 2 ^ A ≤ 8 * A * 2 ^ A := Nat.mul_le_mul_right (2 ^ A) (by omega)
            omega
          have hA_le11 : A ≤ 11 := by
            by_contra hge
            have := three_pow_gt_8A_two_pow_69 A (by omega); omega
          exact ⟨hA_le11, by omega⟩
      have hb_le7 : b ≤ 7 := by
        by_contra hgt
        have : 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        have h28 : 2 ^ 8 = 256 := by decide
        omega
      exact checkSmall1W_A69_sound 11 1 checkSmall1W_A69_true A hA (by omega) r hbox.2 b hb hb_le7 heq
  · rintro ⟨rfl, rfl, rfl⟩; decide

/-! ### Flagship Public Theorem 2 (`[NH2]` + All-`A` All-`r` LTE): Zero-Cap Base-`3` Pure-Power Cycle Exclusions -/

/-- **Flagship Theorem 2 (`[NH2]` + Unconditional All-`A` All-`r` `1`-Wave LTE)**:
1. Elementary `4`-line pure-`ℕ` base-`3` bounds: `∀ d ≥ 3, 4 ≤ s_3(2^d)` (even) and `∀ b ≥ 3, 3 ≤ s_3(2^b - 1)` (odd).
2. **`[NH2]` Unconditional ZERO-CAP Base-`3` `s_3(t_j) = s_3(t_{j+1}) = 1 ∧ b_j ∈ {1, 2}` Kill**:
   On ANY `3x + 1` `m`-wave circuit, if `s_3(t_j) ≤ 2`, `s_3(t_{j+1}) ≤ 2`, and `d_j ∈ {2, 3}` (`b_j ∈ {1, 2}`),
   then `a_j = 1 ∧ d_j = 2 ∧ a_{j+1} = 1 ∧ t_j = 1 ∧ t_{j+1} = 1 ∧ x_j = 1` (ZERO `a_j/r_j` cap, ZERO `2^{b_j} ≤ 3^{a_j}`!).
   Hence every nontrivial `s_3(t_j) = 1` `m`-wave circuit requires `4 ≤ d_j` (`3 ≤ b_j`) at EVERY wave.
3. **Unconditional ALL-`A` ALL-`r` `1`-Wave Pure-`3`-Power `2`-Adic LTE Theorem (ZERO `A/r/b` Cap!)**:
   `∀ A ≥ 1, r ≥ 0, b ≥ 1, 3^{A + r} - 1 = 2^b · (2^A · 3^r - 1) ↔ A = 1 ∧ r = 0 ∧ b = 1`,
   forcing EVERY `3x + 1` `1`-wave circuit with `s_3(t_0) ≤ 2` (`t_0 = 3^r`) to be trivial `(1, 2, 1)`. -/
theorem universal_zero_cap_base_three_pure_power_and_all_A_r_lte_exclusions :
    -- (1) Elementary Base-3 Lower Bounds
    ((∀ d ≥ 3, 4 ≤ digitSum69 3 (2 ^ d) ∧ digitSum69 3 (2 ^ d) % 2 = 0) ∧
     (∀ b ≥ 3, 3 ≤ digitSum69 3 (2 ^ b - 1) ∧ digitSum69 3 (2 ^ b - 1) % 2 = 1)) ∧
    -- (2) [NH2] Unconditional Zero-Cap s_3(t_j) = s_3(t_{j+1}) = 1 & b_j in {1, 2} Kill + Global Corollary
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      (∀ j < m,
        digitSum69 3 (t j) ≤ 2 →
        digitSum69 3 (t ((j + 1) % m)) ≤ 2 →
        d j ≤ 3 →
        a j = 1 ∧ d j = 2 ∧ a ((j + 1) % m) = 1 ∧
          t j = 1 ∧ t ((j + 1) % m) = 1 ∧ x j = 1) ∧
      ((∀ j < m, digitSum69 3 (t j) ≤ 2) →
        (∃ j < m, x j ≠ 1) →
        ∀ j < m, 4 ≤ d j)) ∧
    -- (3) Unconditional ALL-A ALL-r 1-Wave Pure-3-Power 2-Adic LTE Theorem + 1-Wave Corollary
    ((∀ A r b, 1 ≤ A → 1 ≤ b →
        (3 ^ (A + r) - 1 = 2 ^ b * (2 ^ A * 3 ^ r - 1) ↔ A = 1 ∧ r = 0 ∧ b = 1)) ∧
     (∀ x a d, HetWaveCircuitPlus69 3 1 1 x a d → 2 ≤ d 0 →
        digitSum69 3 ((x 0 + 1) / 2 ^ a 0) ≤ 2 →
        a 0 = 1 ∧ d 0 = 2 ∧ x 0 = 1)) := by
  refine ⟨⟨fun d hd => digitSum69_three_two_pow_ge_four hd,
           fun b hb => digitSum69_three_mersenne_ge_three hb⟩, ?_, ?_⟩
  · intro m hm x a d hC hd2
    dsimp only
    set t := fun j => (x j + 1) / 2 ^ a j
    have hlocal : ∀ j < m,
        digitSum69 3 (t j) ≤ 2 →
        digitSum69 3 (t ((j + 1) % m)) ≤ 2 →
        d j ≤ 3 →
        a j = 1 ∧ d j = 2 ∧ a ((j + 1) % m) = 1 ∧
          t j = 1 ∧ t ((j + 1) % m) = 1 ∧ x j = 1 := by
      intro j hj hsj hsn hdj3
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hpar_j := hC.1 j hj
      have hpar_n := hC.1 nxt hnxt
      have hdj2 := hd2 j hj
      have htj_odd : t j % 2 = 1 := by
        have h := t_plus_odd_69 hC hj
        simpa [show 3 - 2 = 1 by decide, t] using h
      have htn_odd : t nxt % 2 = 1 := by
        have h := t_plus_odd_69 hC hnxt
        simpa [show 3 - 2 = 1 by decide, t] using h
      rcases (digitSum69_odd_le_two_iff (by omega) (by decide) htj_odd).mp hsj with ⟨rj, hrj⟩
      rcases (digitSum69_odd_le_two_iff (by omega) (by decide) htn_odd).mp hsn with ⟨rn, hrn⟩
      have hstep := reduced_step_plus_69 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hstep
      change 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) at hstep
      rw [hrj, hrn] at hstep
      have hpow_j : 3 ^ a j * 3 ^ rj = 3 ^ (a j + rj) := (pow_add 3 (a j) rj).symm
      rw [hpow_j] at hstep
      have hs_lhs : digitSum69 3 (2 ^ ((d j - 1) + a nxt) * 3 ^ rn) =
          digitSum69 3 (2 ^ ((d j - 1) + a nxt)) := by
        rw [mul_comm]; exact digitSum69_mul_pow (by omega) rn _
      have hs_add : digitSum69 3 (2 ^ (d j - 1) - 1) = 1 := by
        have hb : d j - 1 = 1 ∨ d j - 1 = 2 := by omega
        rcases hb with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
      have hs_le : digitSum69 3 (2 ^ ((d j - 1) + a nxt)) ≤ 2 := by
        rw [← hs_lhs, hstep]
        have hsub := digitSum69_add_le (q := 3) (by omega) (3 ^ (a j + rj)) (2 ^ (d j - 1) - 1)
        have h3pow : digitSum69 3 (3 ^ (a j + rj)) = 1 :=
          (digitSum69_eq_one_iff (q := 3) (by omega) _).mpr ⟨a j + rj, rfl⟩
        omega
      have hD_le2 : (d j - 1) + a nxt ≤ 2 := by
        by_contra hge
        have h4 := (digitSum69_three_two_pow_ge_four (d := (d j - 1) + a nxt) (by omega)).1
        omega
      have hd_eq2 : d j = 2 := by omega
      have han_eq1 : a nxt = 1 := by omega
      rw [hd_eq2, han_eq1] at hstep
      have h4eq : 4 * 3 ^ rn = 3 ^ (a j + rj) + 1 := by
        simpa [show 2 - 1 + 1 = 2 by decide, show (2 : ℕ) ^ 2 = 4 by decide,
          show 2 ^ (2 - 1) - 1 = 1 by decide] using hstep
      have hrn0 : rn = 0 := by
        by_contra hne
        have h3rn : 3 ^ rn = 3 * 3 ^ (rn - 1) := pow_succ_sub_one_69 (by omega)
        have h3ar : 3 ^ (a j + rj) = 3 * 3 ^ (a j + rj - 1) := pow_succ_sub_one_69 (by omega)
        rw [h3rn, h3ar] at h4eq; omega
      subst hrn0
      simp only [pow_zero, mul_one] at h4eq hrn
      have har1 : a j + rj = 1 := by
        by_contra hne
        have hge2 : 2 ≤ a j + rj := by omega
        have hpow9 : 3 ^ 2 ≤ 3 ^ (a j + rj) := Nat.pow_le_pow_right (by omega) hge2
        have h9 : 3 ^ 2 = 9 := by decide
        omega
      have haj1 : a j = 1 := by omega
      have hrj0 : rj = 0 := by omega
      subst hrj0; simp only [pow_zero] at hrj
      have hdiv := hC.2.2.1 j hj
      rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
      have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
      rw [haj1, hrj] at hmul
      exact ⟨haj1, hd_eq2, han_eq1, hrj, hrn, by omega⟩
    refine ⟨hlocal, ?_⟩
    intro hall ⟨k, hk, hxk⟩ j hj
    by_contra hlt4
    have hloc := hlocal j hj (hall j hj) (hall ((j + 1) % m) (Nat.mod_lt _ (by omega))) (by omega)
    -- Propagate `x i = 1` all around the `m`-wave cycle!
    have hprop : ∀ s, x ((j + s) % m) = 1 := by
      intro s
      induction s with
      | zero =>
        simpa [Nat.mod_eq_of_lt hj] using hloc.2.2.2.2.2
      | succ r ih =>
        set idx := (j + r) % m
        have hidx : idx < m := Nat.mod_lt _ (by omega)
        have hxi : x idx = 1 := ih
        have hdiv := hC.2.2.1 idx hidx
        have hndiv := hC.2.2.2 idx hidx
        rw [show 3 - 2 = 1 by decide, one_mul, hxi] at hdiv hndiv
        have hai1 : a idx = 1 := by
          have ha1 := (hC.1 idx hidx).2.2.1
          by_contra hne
          have h4 : 4 ∣ 2 ^ a idx := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
          rcases dvd_trans h4 hdiv with ⟨w, hw⟩; omega
        have hti1 : t idx = 1 := by
          change (x idx + 1) / 2 ^ a idx = 1; rw [hxi, hai1]; decide
        have hstep := exact_v2_step_plus_69 (by omega) hm hC hidx
        simp only [show 3 - 2 = 1 by decide, one_mul] at hstep
        change 2 ^ (d idx - 1) * x ((idx + 1) % m) + 1 = 3 ^ a idx * t idx at hstep
        rw [hai1, hti1] at hstep
        have hmod_eq : (idx + 1) % m = (j + (r + 1)) % m := by
          change ((j + r) % m + 1) % m = (j + (r + 1)) % m
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hmod_eq] at hstep
        have hd_ge := hd2 idx hidx
        have h2b : 2 ^ 1 ≤ 2 ^ (d idx - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hxpos := (hC.1 ((j + (r + 1)) % m) (Nat.mod_lt _ (by omega))).1
        nlinarith
    have hdist : (j + (m - j + k)) % m = k := by
      have : j + (m - j + k) = m + k := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    have hxkeq := hprop (m - j + k)
    rw [hdist] at hxkeq
    exact hxk hxkeq
  · refine ⟨fun A r b hA hb => all_A_r_one_wave_pow3_lte_69 hA hb, ?_⟩
    intro x a d hC hd2 hs3
    have hpar := hC.1 0 (by omega)
    have ht_odd : ((x 0 + 1) / 2 ^ a 0) % 2 = 1 := by
      have h := t_plus_odd_69 hC (by omega : 0 < 1)
      simpa [show 3 - 2 = 1 by decide] using h
    rcases (digitSum69_odd_le_two_iff (by omega) (by decide) ht_odd).mp hs3 with ⟨r, hr⟩
    have hstep := reduced_step_plus_69 (by omega) (by omega) hC (by omega : 0 < 1)
    simp only [show 3 - 2 = 1 by decide, one_mul, show (0 + 1) % 1 = 0 by decide] at hstep
    rw [hr] at hstep
    have heq : 3 ^ (a 0 + r) - 1 = 2 ^ (d 0 - 1) * (2 ^ a 0 * 3 ^ r - 1) := by
      have hpow_l : 2 ^ ((d 0 - 1) + a 0) * 3 ^ r = 2 ^ (d 0 - 1) * (2 ^ a 0 * 3 ^ r) := by
        rw [pow_add]; ring
      have hpow_r : 3 ^ a 0 * 3 ^ r = 3 ^ (a 0 + r) := (pow_add 3 (a 0) r).symm
      rw [hpow_l, hpow_r] at hstep
      have h1 : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ a 0 * 3 ^ r := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have hsub : 2 ^ (d 0 - 1) * (2 ^ a 0 * 3 ^ r - 1) =
          2 ^ (d 0 - 1) * (2 ^ a 0 * 3 ^ r) - 2 ^ (d 0 - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : 2 ^ (d 0 - 1) ≤ 2 ^ (d 0 - 1) * (2 ^ a 0 * 3 ^ r) := Nat.le_mul_of_pos_right _ h2
      rw [hsub]; omega
    rcases (all_A_r_one_wave_pow3_lte_69 hpar.2.2.1 (by omega)).mp heq with ⟨ha1, hr0, hb1⟩
    subst hr0; simp only [pow_zero] at hr
    have hdiv := hC.2.2.1 0 (by omega)
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hmul : 2 ^ a 0 * ((x 0 + 1) / 2 ^ a 0) = x 0 + 1 := Nat.mul_div_cancel' hdiv
    rw [hr, ha1] at hmul
    exact ⟨ha1, by omega, by omega⟩

/-! ## §3. Private All-`N` `2`-Adic `3^N` Tower Lemmas + Flagship Public Theorem 3 -/

/-- Exact `2`-adic tower for `3^(2^e) - 1`: `∀ e ≥ 1, ∃ q0, 3^(2^e) - 1 = 2^(e + 2) * q0 ∧ q0 % 4 = 1`. -/
private theorem three_pow_two_pow_sub_one_tower_69 :
    ∀ e, 1 ≤ e → ∃ q0, 3 ^ (2 ^ e) - 1 = 2 ^ (e + 2) * q0 ∧ q0 % 4 = 1 := by
  intro e he
  induction e with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, by decide, by decide⟩
    · rcases ih (by omega) with ⟨q0, hq0, hmod⟩
      have h1 : 1 ≤ 3 ^ (2 ^ k) := Nat.one_le_pow _ _ (by omega)
      have h2k_eq : 3 ^ (2 ^ k) = 2 ^ (k + 2) * q0 + 1 := by omega
      have h2k1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have h4_dvd : 4 ∣ 2 ^ (k + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
      rcases h4_dvd with ⟨w4, hw4⟩
      refine ⟨q0 * (2 ^ (k + 1) * q0 + 1), ?_, ?_⟩
      · have hsq : 3 ^ (2 ^ (k + 1)) = 3 ^ (2 ^ k) * 3 ^ (2 ^ k) := by
          rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring]
        have hfact : 3 ^ (2 ^ (k + 1)) - 1 = (3 ^ (2 ^ k) - 1) * (3 ^ (2 ^ k) + 1) := by
          have : (3 ^ (2 ^ k) - 1) * (3 ^ (2 ^ k) + 1) + 1 = 3 ^ (2 ^ k) * 3 ^ (2 ^ k) := by
            have := Nat.sub_add_cancel h1; nlinarith
          omega
        rw [hfact, hq0, h2k_eq, h2k1]
        have hpow_succ : 2 ^ (k + 1 + 2) = 2 * (2 * 2 ^ (k + 1)) := by
          rw [show k + 1 + 2 = (k + 1) + 2 by omega, pow_add]; ring
        rw [hpow_succ]; ring
      · have hmul_m : q0 * (2 ^ (k + 1) * q0 + 1) =
            4 * (q0 * w4 * q0 + q0 / 4) + 1 := by
          have hq0_eq : q0 = 4 * (q0 / 4) + 1 := by omega
          calc q0 * (2 ^ (k + 1) * q0 + 1) = q0 * (4 * w4 * q0 + 1) := by rw [hw4]
            _ = 4 * (q0 * w4 * q0) + q0 := by ring
            _ = 4 * (q0 * w4 * q0) + (4 * (q0 / 4) + 1) := by rw [← hq0_eq]
            _ = 4 * (q0 * w4 * q0 + q0 / 4) + 1 := by ring
        omega

/-- Geometric series modulo `4`: `X % 4 = 1 → ∀ u, ∃ S, X^u - 1 = (X - 1) * S ∧ S % 4 = u % 4`. -/
private theorem geom_sum_mod_four_69 {X : ℕ} (hX : X % 4 = 1) (u : ℕ) :
    ∃ S, X ^ u - 1 = (X - 1) * S ∧ S % 4 = u % 4 := by
  induction u with
  | zero => exact ⟨0, by simp, by decide⟩
  | succ k ih =>
    rcases ih with ⟨S, hS, hmod⟩
    refine ⟨X * S + 1, ?_, ?_⟩
    · have hXpos : 1 ≤ X := by omega
      have hXk : 1 ≤ X ^ k := Nat.one_le_pow _ _ hXpos
      have hrew : X ^ (k + 1) - 1 = X * (X ^ k - 1) + (X - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
        have : X ≤ X * X ^ k := Nat.le_mul_of_pos_right X hXk
        have hcomm : X ^ k * X = X * X ^ k := by ring
        omega
      rw [hrew, hS]; ring
    · have hXeq : X = 4 * (X / 4) + 1 := by omega
      have hmul : X * S + 1 = 4 * ((X / 4) * S) + (S + 1) := by
        conv_lhs => rw [hXeq]
        ring
      omega

/-- Exact `2`-adic valuation and `mod 4` odd part of `3^(2^e * u) - 1` (`e ≥ 1`, `u` odd). -/
private theorem three_pow_exact_two_adic_mod4_69 {e u : ℕ} (he : 1 ≤ e) (hu : u % 2 = 1) :
    ∃ q, 3 ^ (2 ^ e * u) - 1 = 2 ^ (e + 2) * q ∧ q % 4 = u % 4 := by
  rcases three_pow_two_pow_sub_one_tower_69 e he with ⟨q0, hq0, hq0_mod⟩
  set X := 3 ^ (2 ^ e)
  have hX_mod4 : X % 4 = 1 := by
    have h8 : 8 ∣ 2 ^ (e + 2) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_69 (by omega)
    rcases h8 with ⟨w8, hw8⟩
    have h1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have hXeq : X = 8 * (w8 * q0) + 1 := by
      have : X - 1 = 8 * (w8 * q0) := by
        calc X - 1 = 2 ^ (e + 2) * q0 := hq0
          _ = (8 * w8) * q0 := by rw [hw8]
          _ = 8 * (w8 * q0) := by ring
      omega
    omega
  rcases geom_sum_mod_four_69 hX_mod4 u with ⟨S, hS, hS_mod⟩
  refine ⟨q0 * S, ?_, ?_⟩
  · have hpow : 3 ^ (2 ^ e * u) = X ^ u := pow_mul 3 (2 ^ e) u
    rw [hpow, hS, hq0]; ring
  · have hq0_d : q0 = 4 * (q0 / 4) + 1 := by omega
    have hmul : q0 * S = 4 * ((q0 / 4) * S) + S := by
      conv_lhs => rw [hq0_d]
      ring
    omega

/-- Elementary `3^(2m) = 2^k + 1 → m = 1` (pure `ℕ`, zero Catalan!). -/
private theorem three_pow_even_eq_two_pow_add_one_69 {m k : ℕ} (hm : 1 ≤ m)
    (heq : 3 ^ (2 * m) = 2 ^ k + 1) : m = 1 := by
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
  have hfact : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
    have hsq : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [← pow_add, show m + m = 2 * m by omega]
    have : (3 ^ m - 1) * (3 ^ m + 1) + 1 = 3 ^ m * 3 ^ m := by
      have := Nat.sub_add_cancel h1; nlinarith
    omega
  have hdvd1 : (3 ^ m - 1) ∣ 2 ^ k := ⟨3 ^ m + 1, hfact.symm⟩
  have hdvd2 : (3 ^ m + 1) ∣ 2 ^ k := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfact.symm⟩
  -- Both `3^m - 1` and `3^m + 1` divide `2^k`, and their difference is `2`!
  -- So `gcd(3^m - 1, 3^m + 1) = 2`, hence `3^m - 1 = 2` (if `4 ∣ (3^m - 1)` then `4 ∤ (3^m + 1)`, so `3^m + 1 = 2` impossible!).
  have h4_not_both : ¬ (4 ∣ (3 ^ m - 1) ∧ 4 ∣ (3 ^ m + 1)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; omega
  have hpow_dvd : ∀ x, x ∣ 2 ^ k → 1 ≤ x → x = 1 ∨ x = 2 ∨ 4 ∣ x := by
    intro x hdx hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · by_cases hx2 : x = 2
      · exact Or.inr (Or.inl hx2)
      · right; right
        by_contra hnd4
        -- Odd part of `x` must be `1` since `x ∣ 2^k`; if `4 ∤ x` then `x ∈ {1, 2}`!
        have hodd_x : ∀ y, y ∣ 2 ^ k → y % 2 = 1 → y = 1 := by
          intro y hdy hy
          rcases hdy with ⟨w, hw⟩
          have h2k_dvd : 2 ^ k ∣ w * y := ⟨1, by rw [mul_one, mul_comm]; exact hw.symm⟩
          have h2k_w := two_pow_dvd_of_dvd_mul_odd_69 hy k h2k_dvd
          rcases h2k_w with ⟨v, hv⟩
          have hmul : 2 ^ k * (y * v) = 2 ^ k * 1 := by
            rw [mul_one]
            calc 2 ^ k * (y * v) = y * (2 ^ k * v) := by ring
              _ = y * w := by rw [← hv]
              _ = 2 ^ k := hw.symm
          have hyv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
          exact Nat.eq_one_of_mul_eq_one_right hyv
        by_cases hxe : x % 2 = 1
        · exact hx1 (hodd_x x hdx hxe)
        · have hx2_eq : x = 2 * (x / 2) := by omega
          have hhalf_odd : (x / 2) % 2 = 1 := by omega
          have hhalf_dvd : (x / 2) ∣ 2 ^ k := dvd_trans ⟨2, by linarith⟩ hdx
          have hh1 := hodd_x (x / 2) hhalf_dvd hhalf_odd
          omega
  have h3m_ge3 : 3 ≤ 3 ^ m := by
    have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm; omega
  rcases hpow_dvd (3 ^ m - 1) hdvd1 (by omega) with h | h | h4a
  · omega
  · -- `3^m - 1 = 2`, so `3^m = 3`, so `m = 1`!
    by_contra hm1
    have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h9 : 3 ^ 2 = 9 := by decide
    omega
  · rcases hpow_dvd (3 ^ m + 1) hdvd2 (by omega) with h | h | h4b
    · omega
    · omega
    · exact absurd ⟨h4a, h4b⟩ h4_not_both

/-- Characterization of odd `t` with `s_2(t) ≤ 2`: `t = 1 ∨ ∃ r ≥ 1, t = 2^r + 1`. -/
private theorem popcount69_odd_le_two_cases {t : ℕ} (ht_odd : t % 2 = 1) (hle : digitSum69 2 t ≤ 2) :
    t = 1 ∨ ∃ r, 1 ≤ r ∧ t = 2 ^ r + 1 := by
  have hpred := digitSum69_two_odd_pred ht_odd
  have htm1 : digitSum69 2 (t - 1) ≤ 1 := by omega
  by_cases h0 : digitSum69 2 (t - 1) = 0
  · have ht1 : t - 1 = 0 := (digitSum69_eq_zero_iff (by omega) _).mp h0
    left; omega
  · have h1 : digitSum69 2 (t - 1) = 1 := by omega
    rcases (digitSum69_eq_one_iff (by omega) (t - 1)).mp h1 with ⟨r, hr⟩
    right
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      subst hr0'; simp at hr; omega
    exact ⟨r, hr_pos, by omega⟩

/-! ### Flagship Public Theorem 3: Unconditional All-`N` `2`-Adic `3^N` Tower Density-`2/3` / Density-`3/4` Exclusions -/

/-- **Flagship Theorem 3 (Unconditional All-`N` `2`-Adic `3^N` Tower Density-`2/3` / Density-`3/4` Exclusions — ZERO `N` Cap, to `∞`!)**:
For EVERY `3x + 1` `m`-wave circuit and EVERY wave `j < m` with `t_j = 3^r` (including `r = 0`, i.e., `t_j = 1`!),
setting `N = a_j + r`:
1. Exact `2`-adic tower: `∀ e ≥ 1, ∀` odd `u`, `3^{2^e u} - 1 = 2^{e+2} q` with `q % 4 = u % 4`.
2. **All odd `N ≥ 3`** (density `1/2`): `d_j = 2 ∧ a_{j+1} = 1 ∧ 3 ≤ s_2(t_{j+1}) ∧ 3 ≤ s_3(t_{j+1})`.
3. **All `N = 2^e u` with `e ≥ 1, u ≡ 1 (mod 4)`** (combined density `3/4` with odd `N`!):
   `d_j = e + 3 ∧ a_{j+1} = 1` AND (`3 ≤ N → t_{j+1} ≠ 1`).
4. **All `N = 2^e u` with `e` odd, `u ≡ 1 (mod 4)`, `N ≥ 3`** (combined density `2/3 = 1/2 + 1/6` of ALL `ℕ`!):
   **`3 ≤ s_2(t_{j+1}) ∧ 3 ≤ s_3(t_{j+1})`** UNCONDITIONALLY TO `∞`!
5. **All `N = 4 u` with `u ≡ 1 (mod 4)`, `N ≥ 20`**: `3 ≤ s_3(t_{j+1})` UNCONDITIONALLY TO `∞`! -/
theorem universal_all_N_two_adic_three_pow_tower_density_two_thirds_exclusions :
    -- (1) Exact All-e 2-adic 3^N Tower
    (∀ e u, 1 ≤ e → u % 2 = 1 →
      ∃ q, 3 ^ (2 ^ e * u) - 1 = 2 ^ (e + 2) * q ∧ q % 4 = u % 4) ∧
    -- (2)-(5) Unconditional All-N Exclusions on Every 3x+1 Wave with t_j = 3^r
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m, ∀ r, t j = 3 ^ r →
        let N := a j + r
        let nxt := (j + 1) % m
        -- (2) Odd N >= 3 (density 1/2): both s_2(t') >= 3 and s_3(t') >= 3!
        (N % 2 = 1 → 3 ≤ N →
          d j = 2 ∧ a nxt = 1 ∧
          3 ≤ digitSum69 2 (t nxt) ∧ 3 ≤ digitSum69 3 (t nxt)) ∧
        -- (3)-(5) Even N = 2^e * u with e >= 1, u % 4 = 1 (combined 3/4 for t' != 1, 2/3 for s_2, s_3 >= 3!)
        (∀ e u, 1 ≤ e → u % 4 = 1 → N = 2 ^ e * u →
          d j = e + 3 ∧ a nxt = 1 ∧
          (3 ≤ N → t nxt ≠ 1) ∧
          (e % 2 = 1 → 3 ≤ N →
            3 ≤ digitSum69 2 (t nxt) ∧ 3 ≤ digitSum69 3 (t nxt)) ∧
          (e = 2 → 20 ≤ N → 3 ≤ digitSum69 3 (t nxt)))) := by
  refine ⟨fun e u he hu => three_pow_exact_two_adic_mod4_69 he hu, ?_⟩
  intro m hm x a d hC hd2
  dsimp only
  set t := fun j => (x j + 1) / 2 ^ a j
  intro j hj r htr
  set N := a j + r
  set nxt := (j + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hpar_j := hC.1 j hj
  have hpar_n := hC.1 nxt hnxt
  have hdj2 := hd2 j hj
  have htn_odd : t nxt % 2 = 1 := by
    have h := t_plus_odd_69 hC hnxt
    simpa [show 3 - 2 = 1 by decide, t] using h
  have hv2 := exact_v2_step_plus_69 (by omega) hm hC hj
  simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
  change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
  change t j = 3 ^ r at htr
  rw [htr, ← pow_add] at hv2
  change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ N at hv2
  have hstep := reduced_step_plus_69 (by omega) hm hC hj
  simp only [show 3 - 2 = 1 by decide, one_mul] at hstep
  change 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) at hstep
  rw [htr, ← pow_add] at hstep
  change 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ N + (2 ^ (d j - 1) - 1) at hstep
  have hdiv_n := hC.2.2.1 nxt hnxt
  simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
  have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
  refine ⟨?_, ?_⟩
  · -- Part (2): Odd N >= 3
    intro hN_odd hN3
    have hmod8 : 3 ^ N % 8 = 3 := (three_pow_mod_eight_69 N).2 hN_odd
    have hdj_eq : d j = 2 := by
      by_contra hne
      have h4 : 4 ∣ 2 ^ (d j - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
      rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
    have hxn_mod4 : x nxt % 4 = 1 := by
      rw [hdj_eq] at hv2; omega
    have han_eq : a nxt = 1 := by
      by_contra hne
      have h4 : 4 ∣ 2 ^ a nxt := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
      rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc] at hmul_n; omega
    have h4tn : 4 * t nxt = 3 ^ N + 1 := by
      rw [hdj_eq, han_eq] at hstep
      simpa [show 2 - 1 + 1 = 2 by decide, show (2 : ℕ) ^ 2 = 4 by decide,
        show 2 ^ (2 - 1) - 1 = 1 by decide] using hstep
    have h3N_ge27 : 27 ≤ 3 ^ N := by
      have : 3 ^ 3 ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN3
      have h27 : 3 ^ 3 = 27 := by decide
      omega
    have hs2 : 3 ≤ digitSum69 2 (t nxt) := by
      by_contra hlt
      rcases popcount69_odd_le_two_cases htn_odd (by omega) with ht1 | ⟨k, _hk1, htk⟩
      · rw [ht1] at h4tn; omega
      · rw [htk] at h4tn
        have h3N : 3 ^ N = 3 * 3 ^ (N - 1) := pow_succ_sub_one_69 (by omega)
        have h2k_mod : 2 ^ k % 3 ≠ 0 := by
          have h := two_pow_mod_three_69 k
          by_cases hp : k % 2 = 0
          · have := h.1 hp; omega
          · have := h.2 (by omega); omega
        rw [h3N] at h4tn; omega
    have hs3 : 3 ≤ digitSum69 3 (t nxt) := by
      by_contra hlt
      rcases (digitSum69_odd_le_two_iff (q := 3) (by omega) (by decide) htn_odd).mp (by omega) with ⟨rn, hrn⟩
      rw [hrn] at h4tn
      by_cases hrn0 : rn = 0
      · subst hrn0; simp at h4tn; omega
      · have h3rn : 3 ^ rn = 3 * 3 ^ (rn - 1) := pow_succ_sub_one_69 (by omega)
        have h3N : 3 ^ N = 3 * 3 ^ (N - 1) := pow_succ_sub_one_69 (by omega)
        rw [h3rn, h3N] at h4tn; omega
    exact ⟨hdj_eq, han_eq, hs2, hs3⟩
  · -- Parts (3)-(5): Even N = 2^e * u with e >= 1, u % 4 = 1
    intro e u he hu4 hNu
    rcases three_pow_exact_two_adic_mod4_69 he (by omega : u % 2 = 1) with ⟨q0, hq0, hq0_mod⟩
    rw [← hNu] at hq0
    have huniq := unique_odd_part_69 hpar_n.2.1 (by omega : q0 % 2 = 1) (by omega : 2 ^ (d j - 1) * x nxt = 2 ^ (e + 2) * q0)
    have hdj_eq : d j = e + 3 := by omega
    have hxn_eq : x nxt = q0 := huniq.2
    have han_eq : a nxt = 1 := by
      by_contra hne
      have h4 : 4 ∣ 2 ^ a nxt := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
      rcases h4 with ⟨w, hw⟩; rw [hw, mul_assoc, hxn_eq] at hmul_n; omega
    have hstep_e : 2 ^ (e + 3) * t nxt = 3 ^ N + (2 ^ (e + 2) - 1) := by
      rw [hdj_eq, han_eq] at hstep
      simpa [show e + 3 - 1 + 1 = e + 3 by omega, show e + 3 - 1 = e + 2 by omega] using hstep
    have htn_ne1 : 3 ≤ N → t nxt ≠ 1 := by
      intro hN3 ht1
      rw [ht1, mul_one] at hstep_e
      have h2e : 2 ^ (e + 3) = 2 * 2 ^ (e + 2) := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ (e + 2) := Nat.one_le_pow _ _ (by omega)
      have h3eq : 3 ^ N = 2 ^ (e + 2) + 1 := by omega
      have hN_even : N = 2 * (2 ^ (e - 1) * u) := by
        have h2e' : 2 ^ e = 2 * 2 ^ (e - 1) := pow_succ_sub_one_69 he
        rw [hNu, h2e']; ring
      rw [hN_even] at h3eq
      have hpos_m : 1 ≤ 2 ^ (e - 1) * u := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hm1 := three_pow_even_eq_two_pow_add_one_69 hpos_m h3eq
      omega
    refine ⟨hdj_eq, han_eq, htn_ne1, ?_, ?_⟩
    · -- e odd & N >= 3 -> s_2(t') >= 3 AND s_3(t') >= 3!
      intro he_odd hN3
      have h2e_mod3 : 2 ^ (e + 2) % 3 = 2 := (two_pow_mod_three_69 (e + 2)).2 (by omega)
      have h1 : 1 ≤ 2 ^ (e + 2) := Nat.one_le_pow _ _ (by omega)
      have h2e3 : 2 ^ (e + 3) = 2 * 2 ^ (e + 2) := by rw [pow_succ]; ring
      have h3N : 3 ^ N = 3 * 3 ^ (N - 1) := pow_succ_sub_one_69 (by omega)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        change ¬ 3 ≤ digitSum69 2 (t nxt) at hlt
        rcases popcount69_odd_le_two_cases htn_odd (by omega) with ht1 | ⟨k, _hk1, htk⟩
        · exact htn_ne1 hN3 ht1
        · rw [htk, Nat.mul_add, mul_one] at hstep_e
          have hpow : 2 ^ (e + 3) * 2 ^ k = 2 ^ (e + 3 + k) := (pow_add 2 (e + 3) k).symm
          rw [hpow] at hstep_e
          have h2mod : 2 ^ (e + 3 + k) % 3 ≠ 0 := by
            have h := two_pow_mod_three_69 (e + 3 + k)
            by_cases hp : (e + 3 + k) % 2 = 0
            · have := h.1 hp; omega
            · have := h.2 (by omega); omega
          rw [h3N, h2e3] at hstep_e; omega
      · by_contra hlt
        change ¬ 3 ≤ digitSum69 3 (t nxt) at hlt
        rcases (digitSum69_odd_le_two_iff (q := 3) (by omega) (by decide) htn_odd).mp (by omega) with ⟨rn, hrn⟩
        by_cases hrn0 : rn = 0
        · subst hrn0; simp at hrn; exact htn_ne1 hN3 hrn
        · rw [hrn] at hstep_e
          have h3rn : 3 ^ rn = 3 * 3 ^ (rn - 1) := pow_succ_sub_one_69 (by omega)
          have hmul3 : 2 ^ (e + 3) * (3 * 3 ^ (rn - 1)) = 3 * (2 ^ (e + 3) * 3 ^ (rn - 1)) := by ring
          rw [h3rn, hmul3, h3N] at hstep_e; omega
    · -- e = 2 & N >= 20 -> s_3(t') >= 3!
      intro he2 hN20
      subst he2
      by_contra hlt
      change ¬ 3 ≤ digitSum69 3 (t nxt) at hlt
      rcases (digitSum69_odd_le_two_iff (q := 3) (by omega) (by decide) htn_odd).mp (by omega) with ⟨rn, hrn⟩
      rw [hrn] at hstep_e
      have h32 : 2 ^ (2 + 3) = 32 := by decide
      have h15 : 2 ^ (2 + 2) - 1 = 15 := by decide
      rw [h32, h15] at hstep_e
      by_cases hrn0 : rn = 0
      · subst hrn0; simp at hrn; exact htn_ne1 (by omega) hrn
      · by_cases hrn1 : rn = 1
        · subst hrn1; simp at hstep_e
          have h3_5 : 3 ^ 5 ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
          have h243 : 3 ^ 5 = 243 := by decide
          omega
        · have h9rn : 3 ^ rn = 9 * 3 ^ (rn - 2) := by
            conv_lhs => rw [show rn = 2 + (rn - 2) by omega]
            rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
          have h9N : 3 ^ N = 9 * 3 ^ (N - 2) := by
            conv_lhs => rw [show N = 2 + (N - 2) by omega]
            rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
          rw [h9rn, h9N] at hstep_e; omega

/-! ## §4. Private `3`-Adic LTE & Double-LTE Helpers + Flagship Public Theorem 4 (`[NI2B + NI2A]`) -/

private theorem four_pow_mod_nine_69 (m : ℕ) :
    (m % 3 = 0 → 4 ^ m % 9 = 1) ∧
    (m % 3 = 1 → 4 ^ m % 9 = 4) ∧
    (m % 3 = 2 → 4 ^ m % 9 = 7) := by
  induction m with
  | zero => exact ⟨fun _ => by decide, fun h => by omega, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hk := ih.2.2 (by omega); omega
    · have hk := ih.1 (by omega); omega
    · have hk := ih.2.1 (by omega); omega

private theorem four_pow_mod_three_69 (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- Pure-`ℕ` `3`-adic LTE upper bound: `∀ m ≥ 1, 3^e ∣ (4^m - 1) → 3^e ≤ 3 * m`. -/
private theorem three_adic_lte_four_pow_69 :
    ∀ m, 1 ≤ m → ∀ e, 3 ^ e ∣ (4 ^ m - 1) → 3 ^ e ≤ 3 * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm e hdvd
    by_cases hdiv3 : m % 3 ≠ 0
    · have hmod9 : 4 ^ m % 9 = 4 ∨ 4 ^ m % 9 = 7 := by
        by_cases h1 : m % 3 = 1
        · exact Or.inl ((four_pow_mod_nine_69 m).2.1 h1)
        · exact Or.inr ((four_pow_mod_nine_69 m).2.2 (by omega))
      have he_le1 : e ≤ 1 := by
        by_contra hgt
        have h9 : 9 ∣ 3 ^ e := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow_69 (by omega)
        have h4pos : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by omega)
        rcases dvd_trans h9 hdvd with ⟨w, hw⟩
        rcases hmod9 with h4 | h7 <;> omega
      have hpow : 3 ^ e ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) he_le1
      omega
    · set m' := m / 3
      have hm_eq : m = 3 * m' := by omega
      have hm'_pos : 1 ≤ m' := by omega
      have hlt : m' < m := by omega
      by_cases he0 : e = 0
      · subst he0; simp; omega
      · set X := 4 ^ m'
        have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
        have hXmod3 : X % 3 = 1 := four_pow_mod_three_69 m'
        have hcube : 4 ^ m = X * X * X := by
          rw [hm_eq, show 3 * m' = m' + m' + m' by omega, pow_add, pow_add]
        have hfact : 4 ^ m - 1 = (X - 1) * (X * X + X + 1) := by
          have : (X - 1) * (X * X + X + 1) + 1 = X * X * X := by
            have := Nat.sub_add_cancel hX1; nlinarith
          omega
        set q := X / 3
        have hXq : X = 3 * q + 1 := by omega
        set u := 3 * q * q + 3 * q + 1
        have hquad : X * X + X + 1 = 3 * u := by rw [hXq]; ring
        have hu_ndiv3 : u % 3 ≠ 0 := by
          have hu_eq : u = 3 * (q * q + q) + 1 := by change 3 * q * q + 3 * q + 1 = _; ring
          omega
        have he_sub : 3 ^ (e - 1) ∣ (X - 1) := by
          rcases hdvd with ⟨w, hw⟩
          rw [hfact, hquad] at hw
          have h3e : 3 ^ e = 3 * 3 ^ (e - 1) := pow_succ_sub_one_69 (by omega)
          rw [h3e] at hw
          have hw' : (X - 1) * u = 3 ^ (e - 1) * w := by
            have : 3 * ((X - 1) * u) = 3 * (3 ^ (e - 1) * w) := by linarith
            omega
          exact three_pow_dvd_of_dvd_mul_ndiv3_69 hu_ndiv3 (e - 1) ⟨w, hw'⟩
        have hih := ih m' hlt hm'_pos (e - 1) he_sub
        have h3e : 3 ^ e = 3 * 3 ^ (e - 1) := pow_succ_sub_one_69 (by omega)
        omega

/-- Corollary for `3^e ∣ (2^b - 1)` (`b ≥ 1`): `3^e ≤ 3 * b`. -/
private theorem three_adic_lte_two_pow_sub_one_69 {b e : ℕ} (hb : 1 ≤ b)
    (hdvd : 3 ^ e ∣ (2 ^ b - 1)) : 3 ^ e ≤ 3 * b := by
  by_cases he0 : e = 0
  · subst he0; simp; omega
  · have hb_even : b % 2 = 0 := by
      by_contra hodd
      have h2m := (two_pow_mod_three_69 b).2 (by omega)
      have h3 : 3 ∣ 3 ^ e := by
        rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_69 (by omega)
      rcases dvd_trans h3 hdvd with ⟨w, hw⟩
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
      omega
    set m := b / 2
    have hm_pos : 1 ≤ m := by omega
    have h4m : 2 ^ b = 4 ^ m := by
      rw [show b = 2 * m by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [h4m] at hdvd
    have hle := three_adic_lte_four_pow_69 m hm_pos e hdvd
    omega

private theorem four_n_lt_two_pow_69 : ∀ n, 5 ≤ n → 4 * n < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk4 : k = 4 := by omega
      subst hk4; decide
    · have hprev := ih (by omega)
      rw [pow_succ]; omega

private theorem twelve_n_sq_two_pow_lt_three_pow_69 :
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
      have h2 : 12 * (k + 1) * (k + 1) * 2 ^ (k + 1) =
          24 * (k + 1) * (k + 1) * 2 ^ k := by rw [pow_succ]; ring
      have h3 : 24 * (k + 1) * (k + 1) ≤ 36 * k * k := by nlinarith
      have h4 : 24 * (k + 1) * (k + 1) * 2 ^ k ≤ 36 * k * k * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) h3
      have h5 : 36 * k * k * 2 ^ k = 3 * (12 * k * k * 2 ^ k) := by ring
      omega

/-- Structural `strip2` & `strip3` for finite kernel checks. -/
private def strip2Aux69 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 == 0 then strip2Aux69 fuel (n / 2) else n

private def strip3Aux69 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 3 == 0 then strip3Aux69 fuel (n / 3) else n

private theorem strip2Aux69_spec : ∀ fuel n, ∃ k, n = 2 ^ k * strip2Aux69 fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact ⟨0, by simp [strip2Aux69]⟩
  | succ f ih =>
    intro n
    unfold strip2Aux69
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rcases ih (n / 2) with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [pow_succ]; linarith
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact ⟨0, by simp⟩

private theorem strip3Aux69_spec : ∀ fuel n, ∃ k, n = 3 ^ k * strip3Aux69 fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact ⟨0, by simp [strip3Aux69]⟩
  | succ f ih =>
    intro n
    unfold strip3Aux69
    by_cases h : n % 3 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rcases ih (n / 3) with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hn3 : n = 3 * (n / 3) := by omega
      rw [pow_succ]; linarith
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact ⟨0, by simp⟩

/-- Pure-kernel check for even `N ∈ {6, 8, 10, 12, 14, 16, 18, 20}`: `t'(3^N)` is NOT a pure power of `3`. -/
private def checkNotPow3Next69 (X : ℕ) : Bool :=
  let x' := strip2Aux69 16 (X - 1)
  if x' % 2 == 1 then
    let t' := strip2Aux69 16 (x' + 1)
    if t' % 2 == 1 then
      let w := strip3Aux69 20 t'
      Nat.blt 1 w && decide (w % 3 ≠ 0)
    else false
  else false

private theorem checkNotPow3Next69_sound {X b xn an tn : ℕ}
    (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hv2 : 2 ^ b * xn + 1 = X) (hmul : 2 ^ an * tn = xn + 1)
    (hchk : checkNotPow3Next69 X = true) :
    3 ≤ digitSum69 3 tn := by
  unfold checkNotPow3Next69 at hchk
  set x0 := strip2Aux69 16 (X - 1)
  have hx0_spec : ∃ k, X - 1 = 2 ^ k * x0 := strip2Aux69_spec 16 (X - 1)
  have hx0_odd : x0 % 2 = 1 := by
    by_cases h : x0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [hx0_odd, beq_self_eq_true, ↓reduceIte] at hchk
  rcases hx0_spec with ⟨k1, hk1⟩
  have hxeq : x0 = xn := (unique_odd_part_69 hx0_odd hxn_odd (by omega : 2 ^ k1 * x0 = 2 ^ b * xn)).2
  set t0 := strip2Aux69 16 (x0 + 1)
  have ht0_spec : ∃ k, x0 + 1 = 2 ^ k * t0 := strip2Aux69_spec 16 (x0 + 1)
  have ht0_odd : t0 % 2 = 1 := by
    by_cases h : t0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [ht0_odd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
    decide_eq_true_eq] at hchk
  rcases ht0_spec with ⟨k2, hk2⟩
  have hteq : t0 = tn := (unique_odd_part_69 ht0_odd htn_odd (by rw [← hk2, hxeq, hmul])).2
  set w := strip3Aux69 20 t0
  rcases strip3Aux69_spec 20 t0 with ⟨k3, hk3⟩
  change t0 = 3 ^ k3 * w at hk3
  have hw_gt1 : 1 < w := hchk.1
  have hw_ndiv3 : w % 3 ≠ 0 := hchk.2
  have hne_pow3 : ∀ r, tn ≠ 3 ^ r := by
    intro r hr
    rw [hteq, hr] at hk3
    have huniq := unique_three_free_part_69 (by decide : 1 % 3 ≠ 0) hw_ndiv3
      (by simpa [mul_one] using hk3 : 3 ^ r * 1 = 3 ^ k3 * w)
    omega
  have hs3_odd : digitSum69 3 tn % 2 = 1 := by
    rw [digitSum69_parity_odd_base (by omega) (by decide), htn_odd]
  by_contra hlt
  rcases (digitSum69_odd_le_two_iff (q := 3) (by omega) (by decide) htn_odd).mp (by omega) with ⟨r, hr⟩
  exact hne_pow3 r hr

private theorem checkEvenN_6_to_20_69 :
    checkNotPow3Next69 (3 ^ 6) = true ∧
    checkNotPow3Next69 (3 ^ 8) = true ∧
    checkNotPow3Next69 (3 ^ 10) = true ∧
    checkNotPow3Next69 (3 ^ 12) = true ∧
    checkNotPow3Next69 (3 ^ 14) = true ∧
    checkNotPow3Next69 (3 ^ 16) = true ∧
    checkNotPow3Next69 (3 ^ 18) = true ∧
    checkNotPow3Next69 (3 ^ 20) = true := by decide

/-- Existence of a maximizer on `0..m-1`. -/
private theorem exists_max_lt_69 (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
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

/-! ### Flagship Public Theorem 4 (`[NI2B + NI2A]`): Unconditional Zero-Cap All-`m` `s_3(t_j) ≤ 2` Double-LTE Kill & Dual-Base Joint Lower Bound `s_2(t_j) + s_3(t_j) ≥ 5` -/

/-- **Flagship Theorem 4 (`[NI2B + NI2A]`, Unconditional Zero-Cap All-`m`/All-`A_j`/All-`b_j`/All-`r_j` Double-LTE Kill & Dual-Base Joint Bound)**:
1. **`[NI2B]` UNCONDITIONAL ZERO-CAP ALL-`m` `s_3(t_j) ≤ 2` KILL (ZERO `A_j / b_j / r_j` CAP, ZERO BAKER!)**:
   For EVERY `m ≥ 1` and EVERY `3x + 1` `m`-wave circuit (`∀ j < m, 2 ≤ d j`):
   if `∀ j < m, digitSum69 3 (t j) ≤ 2`, THEN **`∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1`**!
2. **`[NI2A]` `2`-Line Parity Lemma & INSTANT ZERO-CAP DUAL-BASE JOINT LOWER BOUND**:
   - For EVERY odd `t ≥ 1`: `digitSum69 2 t + digitSum69 3 t ≤ 4 → digitSum69 3 t = 1`;
   - Therefore, on EVERY nontrivial positive `3x + 1` `m`-wave circuit (`∃ j < m, x j ≠ 1`, `∀ m ≥ 1`, ZERO caps!),
     **`∃ j < m, 5 ≤ digitSum69 2 (t j) + digitSum69 3 (t j)`**! -/
theorem universal_zero_cap_all_m_base_three_double_lte_kill_and_dual_base_joint_bound :
    -- (1) [NI2B] Unconditional Zero-Cap ALL-m/ALL-A/ALL-b/ALL-r s_3(t_j) <= 2 Collapse to {1}
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      (∀ j < m, digitSum69 3 (t j) ≤ 2) →
      ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) ∧
    -- (2) [NI2A] Parity Lemma + Unconditional Zero-Cap Dual-Base Joint Lower Bound (s_2 + s_3 >= 5)
    ((∀ t, t % 2 = 1 → digitSum69 2 t + digitSum69 3 t ≤ 4 → digitSum69 3 t = 1) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
       (∀ j < m, 2 ≤ d j) →
       (∃ j < m, x j ≠ 1) →
       ∃ j < m, 5 ≤ digitSum69 2 ((x j + 1) / 2 ^ a j) + digitSum69 3 ((x j + 1) / 2 ^ a j))) := by
  have hmain : ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      (∀ j < m, digitSum69 3 ((x j + 1) / 2 ^ a j) ≤ 2) →
      ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1 := by
    intro m hm x a d hC hd2 hall
    set t := fun j => (x j + 1) / 2 ^ a j
    have hex_r : ∀ j < m, ∃ r, t j = 3 ^ r := fun j hj => by
      have ht_odd : t j % 2 = 1 := by
        have h := t_plus_odd_69 hC hj
        simpa [show 3 - 2 = 1 by decide, t] using h
      exact (digitSum69_odd_le_two_iff (by omega) (by decide) ht_odd).mp (hall j hj)
    classical
    let r : ℕ → ℕ := fun j => if h : j < m then Classical.choose (hex_r j h) else 0
    have hr_spec : ∀ j < m, t j = 3 ^ r j := fun j hj => by
      simp only [r, hj, ↓reduceDIte]
      exact Classical.choose_spec (hex_r j hj)
    let N : ℕ → ℕ := fun j => a j + r j
    -- Step 1: Rule out any odd `N j >= 3` and any even `N j in {6, 8, ..., 20}`!
    have hstep_check : ∀ j < m,
        2 ^ (d j - 1) * x ((j + 1) % m) + 1 = 3 ^ N j ∧
        2 ^ a ((j + 1) % m) * t ((j + 1) % m) = x ((j + 1) % m) + 1 ∧
        2 ^ ((d j - 1) + a ((j + 1) % m)) * 3 ^ r ((j + 1) % m) = 3 ^ N j + (2 ^ (d j - 1) - 1) := by
      intro j hj
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hv2 := exact_v2_step_plus_69 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
      rw [hr_spec j hj, ← pow_add] at hv2
      have hdiv_n := hC.2.2.1 nxt hnxt
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      have hst := reduced_step_plus_69 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hst
      change 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) at hst
      rw [hr_spec j hj, hr_spec nxt hnxt, ← pow_add] at hst
      exact ⟨hv2, hmul_n, hst⟩
    have hnot_odd_ge3 : ∀ j < m, N j % 2 = 1 → N j = 1 := by
      intro j hj hodd
      by_contra hne1
      have ha1 := (hC.1 j hj).2.2.1
      have hN_def : N j = a j + r j := rfl
      have hge3 : 3 ≤ N j := by omega
      have hthm3 := (universal_all_N_two_adic_three_pow_tower_density_two_thirds_exclusions.2
        m hm x a d hC hd2 j hj (r j) (hr_spec j hj)).1 hodd hge3
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hs3_le := hall ((j + 1) % m) hnxt
      have h3 : 3 ≤ digitSum69 3 ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) := hthm3.2.2.2
      omega
    have hnot_even_6_20 : ∀ j < m, N j ≠ 6 ∧ N j ≠ 8 ∧ N j ≠ 10 ∧ N j ≠ 12 ∧
        N j ≠ 14 ∧ N j ≠ 16 ∧ N j ≠ 18 ∧ N j ≠ 20 := by
      intro j hj
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hsc := hstep_check j hj
      have hxn_odd := (hC.1 nxt hnxt).2.1
      have htn_odd : t nxt % 2 = 1 := by
        have h := t_plus_odd_69 hC hnxt
        simpa [show 3 - 2 = 1 by decide, t] using h
      have hs3_le : digitSum69 3 (t nxt) ≤ 2 := hall nxt hnxt
      have hc := checkEvenN_6_to_20_69
      have kill : ∀ k, checkNotPow3Next69 (3 ^ k) = true → N j ≠ k := by
        intro k hk heq
        rw [heq] at hsc
        have h3 := checkNotPow3Next69_sound hxn_odd htn_odd hsc.1 hsc.2.1 hk
        omega
      exact ⟨kill 6 hc.1, kill 8 hc.2.1, kill 10 hc.2.2.1, kill 12 hc.2.2.2.1,
             kill 14 hc.2.2.2.2.1, kill 16 hc.2.2.2.2.2.1, kill 18 hc.2.2.2.2.2.2.1,
             kill 20 hc.2.2.2.2.2.2.2⟩
    -- Step 2: Double-LTE at the maximizer `j0` kills ALL `N_max >= 22`!
    rcases exists_max_lt_69 N hm with ⟨j0, hj0, hmax⟩
    have hNmax_le20 : N j0 ≤ 20 := by
      by_contra hgt20
      have hNmax_ge21 : 21 ≤ N j0 := by omega
      have hNmax_even : N j0 % 2 = 0 := by
        by_contra hne
        have h1 := hnot_odd_ge3 j0 hj0 (by omega); omega
      have hNmax_ge22 : 22 ≤ N j0 := by omega
      set nxt := (j0 + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hsc := hstep_check j0 hj0
      set b := d j0 - 1
      have hb1 : 1 ≤ b := by have := hd2 j0 hj0; omega
      have h2b_le : 2 ^ b ≤ 4 * N j0 := by
        have h2k : N j0 = 2 * (N j0 / 2) := by omega
        have hv2_j0 : 2 ^ b * x nxt + 1 = 3 ^ N j0 := hsc.1
        have hdvd : 2 ^ b ∣ (3 ^ (2 * (N j0 / 2)) - 1) := ⟨x nxt, by rw [← h2k]; omega⟩
        have h8 := two_adic_lte_three_even_69 (N j0 / 2) (by omega) b hdvd
        omega
      have hb_le_N : b ≤ N j0 := by
        by_contra hgt
        have h4n := four_n_lt_two_pow_69 (N j0) (by omega)
        have hpow : 2 ^ N j0 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h3rn_le : 3 ^ r nxt ≤ 3 * N j0 := by
        have hr_le_N : r nxt ≤ N j0 := by
          have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
        have hdvd3 : 3 ^ r nxt ∣ (2 ^ b - 1) := by
          have h3N : 3 ^ N j0 = 3 ^ r nxt * 3 ^ (N j0 - r nxt) := by
            rw [← pow_add, Nat.add_sub_of_le hr_le_N]
          have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
          have hst : 3 ^ r nxt * 2 ^ (b + a nxt) = 3 ^ r nxt * 3 ^ (N j0 - r nxt) + (2 ^ b - 1) := by
            rw [← h3N, mul_comm]; exact hsc.2.2
          refine ⟨2 ^ (b + a nxt) - 3 ^ (N j0 - r nxt), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have hle : 3 ^ r nxt * 3 ^ (N j0 - r nxt) ≤ 3 ^ r nxt * 2 ^ (b + a nxt) := by omega
          omega
        have h3b := three_adic_lte_two_pow_sub_one_69 hb1 hdvd3
        omega
      have hAn_le_N : a nxt ≤ N j0 := by
        have := hmax nxt hnxt; change a nxt + r nxt ≤ N j0 at this; omega
      have hprod_le : 2 ^ b * 3 ^ r nxt ≤ 12 * N j0 * N j0 := by
        calc 2 ^ b * 3 ^ r nxt ≤ (4 * N j0) * (3 * N j0) := Nat.mul_le_mul h2b_le h3rn_le
          _ = 12 * N j0 * N j0 := by ring
      have h2A_le : 2 ^ a nxt ≤ 2 ^ N j0 := Nat.pow_le_pow_right (by omega) hAn_le_N
      have h3lt : 3 ^ N j0 < 2 ^ (b + a nxt) * 3 ^ r nxt := by
        have hst_j0 : 2 ^ (b + a nxt) * 3 ^ r nxt = 3 ^ N j0 + (2 ^ b - 1) := hsc.2.2
        have h1 : 1 ≤ 2 ^ b - 1 := by
          have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb1; omega
        omega
      have hrew : 2 ^ (b + a nxt) * 3 ^ r nxt = (2 ^ b * 3 ^ r nxt) * 2 ^ a nxt := by
        rw [pow_add]; ring
      have hbig : 3 ^ N j0 < 12 * N j0 * N j0 * 2 ^ N j0 := by
        have hle := Nat.mul_le_mul hprod_le h2A_le
        rw [hrew] at h3lt; omega
      have hcontra := twelve_n_sq_two_pow_lt_three_pow_69 (N j0) hNmax_ge22
      omega
    -- Step 3: Now every `j < m` has `N j ∈ {1, 2, 4}`, and strict DAG `4 -> 2 -> 1 -> 1` forces `∀ j < m, N j = 1`!
    have hN_in_124 : ∀ j < m, N j = 1 ∨ N j = 2 ∨ N j = 4 := by
      intro j hj
      have hle := Nat.le_trans (hmax j hj) hNmax_le20
      have hge1 : 1 ≤ N j := by have := (hC.1 j hj).2.2.1; change 1 ≤ a j + r j; omega
      by_cases hodd : N j % 2 = 1
      · exact Or.inl (hnot_odd_ge3 j hj hodd)
      · have hne := hnot_even_6_20 j hj
        omega
    have hstep_124 : ∀ j < m,
        (N j = 1 → N ((j + 1) % m) = 1) ∧
        (N j = 2 → N ((j + 1) % m) = 1) ∧
        (N j = 4 → N ((j + 1) % m) = 2) := by
      intro j hj
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hsc := hstep_check j hj
      have hxn_odd := (hC.1 nxt hnxt).2.1
      have htn_odd : t nxt % 2 = 1 := by
        have h := t_plus_odd_69 hC hnxt
        simpa [show 3 - 2 = 1 by decide, t] using h
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun h4 => ?_⟩
      · have hv : 2 ^ (d j - 1) * x nxt + 1 = 3 ^ N j := hsc.1
        rw [h1] at hv
        have huniq1 := unique_odd_part_69 hxn_odd (by decide : 1 % 2 = 1)
          (by omega : 2 ^ (d j - 1) * x nxt = 2 ^ 1 * 1)
        have huniq2 := unique_odd_part_69 htn_odd (by decide : 1 % 2 = 1)
          (by rw [hsc.2.1, huniq1.2]; decide : 2 ^ a nxt * t nxt = 2 ^ 1 * 1)
        have hrn0 : r nxt = 0 := by
          have hrn := hr_spec nxt hnxt; rw [huniq2.2] at hrn
          by_contra hne
          have : 3 ^ 1 ≤ 3 ^ r nxt := Nat.pow_le_pow_right (by omega) (by omega); omega
        change a nxt + r nxt = 1; omega
      · have hv : 2 ^ (d j - 1) * x nxt + 1 = 3 ^ N j := hsc.1
        rw [h2] at hv
        have huniq1 := unique_odd_part_69 hxn_odd (by decide : 1 % 2 = 1)
          (by omega : 2 ^ (d j - 1) * x nxt = 2 ^ 3 * 1)
        have huniq2 := unique_odd_part_69 htn_odd (by decide : 1 % 2 = 1)
          (by rw [hsc.2.1, huniq1.2]; decide : 2 ^ a nxt * t nxt = 2 ^ 1 * 1)
        have hrn0 : r nxt = 0 := by
          have hrn := hr_spec nxt hnxt; rw [huniq2.2] at hrn
          by_contra hne
          have : 3 ^ 1 ≤ 3 ^ r nxt := Nat.pow_le_pow_right (by omega) (by omega); omega
        change a nxt + r nxt = 1; omega
      · have hv : 2 ^ (d j - 1) * x nxt + 1 = 3 ^ N j := hsc.1
        rw [h4] at hv
        have huniq1 := unique_odd_part_69 hxn_odd (by decide : 5 % 2 = 1)
          (by omega : 2 ^ (d j - 1) * x nxt = 2 ^ 4 * 5)
        have huniq2 := unique_odd_part_69 htn_odd (by decide : 3 % 2 = 1)
          (by rw [hsc.2.1, huniq1.2]; decide : 2 ^ a nxt * t nxt = 2 ^ 1 * 3)
        have hrn1 : r nxt = 1 := by
          have hrn := hr_spec nxt hnxt; rw [huniq2.2] at hrn
          by_contra hne
          by_cases hr0 : r nxt = 0
          · rw [hr0] at hrn; simp at hrn
          · have hle9 : 3 ^ 2 ≤ 3 ^ r nxt := Nat.pow_le_pow_right (by omega) (by omega)
            have h9 : 3 ^ 2 = 9 := by decide
            omega
        change a nxt + r nxt = 2; omega
    have hpred_idx : ∀ k < m, ∃ j < m, (j + 1) % m = k := fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega, Nat.mod_self]⟩
      · exact ⟨k - 1, by omega, by rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]⟩
    have hN_in_12 : ∀ k < m, N k = 1 ∨ N k = 2 := by
      intro k hk
      rcases hpred_idx k hk with ⟨j, hj, hjk⟩
      rw [← hjk]
      rcases hN_in_124 j hj with h1 | h2 | h4
      · exact Or.inl ((hstep_124 j hj).1 h1)
      · exact Or.inl ((hstep_124 j hj).2.1 h2)
      · exact Or.inr ((hstep_124 j hj).2.2 h4)
    have hN_eq_1 : ∀ k < m, N k = 1 := by
      intro k hk
      rcases hpred_idx k hk with ⟨j, hj, hjk⟩
      rw [← hjk]
      rcases hN_in_12 j hj with h1 | h2
      · exact (hstep_124 j hj).1 h1
      · exact (hstep_124 j hj).2.1 h2
    intro j hj
    have hNj1 := hN_eq_1 j hj
    have ha1 := (hC.1 j hj).2.2.1
    have haj1 : a j = 1 := by change a j + r j = 1 at hNj1; omega
    have hrj0 : r j = 0 := by change a j + r j = 1 at hNj1; omega
    have htj1 : t j = 1 := by rw [hr_spec j hj, hrj0]; decide
    have hdiv := hC.2.2.1 j hj
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
    rw [haj1, htj1] at hmul
    have hsc := hstep_check j hj
    rw [hNj1] at hsc
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have huniq := unique_odd_part_69 (hC.1 _ hnxt).2.1 (by decide : 1 % 2 = 1)
      (by omega : 2 ^ (d j - 1) * x ((j + 1) % m) = 2 ^ 1 * 1)
    have hdj2 := hd2 j hj
    exact ⟨haj1, by omega, by omega⟩
  have hpar_lemma : ∀ t, t % 2 = 1 → digitSum69 2 t + digitSum69 3 t ≤ 4 → digitSum69 3 t = 1 := by
    intro t ht_odd hle
    have hs2_pos : 1 ≤ digitSum69 2 t := digitSum69_pos_of_pos (by omega) (by omega)
    have hs3_odd : digitSum69 3 t % 2 = 1 := by
      rw [digitSum69_parity_odd_base (by omega) (by decide), ht_odd]
    by_contra hne1
    have hs3_ge3 : 3 ≤ digitSum69 3 t := by omega
    have hs2_eq1 : digitSum69 2 t = 1 := by omega
    rcases (digitSum69_eq_one_iff (by omega) t).mp hs2_eq1 with ⟨r, hr⟩
    have hr0 : r = 0 := by
      by_contra hne
      have : 2 ^ r = 2 * 2 ^ (r - 1) := pow_succ_sub_one_69 (by omega)
      omega
    subst hr0; simp at hr; subst hr
    have hs3_1 : digitSum69 3 1 = 1 := by decide
    omega
  refine ⟨hmain, hpar_lemma, ?_⟩
  intro m hm x a d hC hd2 ⟨k, hk, hxk⟩
  by_contra hno
  have hall_s3 : ∀ j < m, digitSum69 3 ((x j + 1) / 2 ^ a j) ≤ 2 := by
    intro j hj
    have hlt5 : digitSum69 2 ((x j + 1) / 2 ^ a j) + digitSum69 3 ((x j + 1) / 2 ^ a j) ≤ 4 := by
      by_contra hge
      exact hno ⟨j, hj, by omega⟩
    have ht_odd : ((x j + 1) / 2 ^ a j) % 2 = 1 := by
      have h := t_plus_odd_69 hC hj
      simpa [show 3 - 2 = 1 by decide] using h
    have hs3_1 := hpar_lemma _ ht_odd hlt5
    omega
  have htriv := hmain m hm x a d hC hd2 hall_s3 k hk
  exact hxk htriv.2.2

/-! ## §5. Private Non-Overlap & `A ≤ 150` Pure-Kernel DAG Verifier + Flagship Public Theorem 5 (`[NF2B + NG2B]`) -/

private theorem popcount69_three_pow_ge_two {A : ℕ} (hA : 1 ≤ A) :
    2 ≤ digitSum69 2 (3 ^ A) := by
  have hodd := three_pow_odd_69 A
  have hpos : 1 ≤ digitSum69 2 (3 ^ A) := digitSum69_pos_of_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  have hne1 : digitSum69 2 (3 ^ A) ≠ 1 := by
    intro h1
    rcases (digitSum69_eq_one_iff (by omega) (3 ^ A)).mp h1 with ⟨r, hr⟩
    have hr0 : r = 0 := by
      by_contra hne
      have : 2 ^ r = 2 * 2 ^ (r - 1) := pow_succ_sub_one_69 (by omega)
      omega
    subst hr0; simp at hr
    have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hA
    omega
  omega

/-- Unconditional ALL-`A` ALL-`r` Non-Overlap Separation Lemma (`2 * 3^A ≤ 2^r → 3 ≤ s_2(t')`). -/
private theorem non_overlap_separation_69 {A b an r tn xn : ℕ}
    (hA : 1 ≤ A) (_hb : 1 ≤ b) (_han : 1 ≤ an) (_htn_pos : 1 ≤ tn)
    (hsep : 2 * 3 ^ A ≤ 2 ^ r)
    (hv2 : 2 ^ b * xn + 1 = 3 ^ A * (2 ^ r + 1))
    (hstep : 2 ^ (b + an) * tn = 3 ^ A * (2 ^ r + 1) + (2 ^ b - 1)) :
    3 ≤ digitSum69 2 tn := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h3A_pos : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by omega)
  have h3r : 3 ^ A * (2 ^ r + 1) = 2 ^ r * 3 ^ A + 3 ^ A := by ring
  have h2b_dvd : 2 ^ b ∣ (2 ^ r * 3 ^ A + (3 ^ A - 1)) := ⟨xn, by omega⟩
  have hbr : b < r := by
    by_contra hge
    have h2r_dvd_2b : 2 ^ r ∣ 2 ^ b :=
      ⟨2 ^ (b - r), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
    rcases dvd_trans h2r_dvd_2b h2b_dvd with ⟨w, hw⟩
    have h2r_dvd_sub : 2 ^ r ∣ (3 ^ A - 1) :=
      ⟨w - 3 ^ A, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have h3A_ge3 : 3 ≤ 3 ^ A := by
      have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hA; omega
    have hle := Nat.le_of_dvd (by omega) h2r_dvd_sub
    omega
  have h2b_le : 2 ^ b ≤ 3 ^ A - 1 := by
    have h2b_dvd_2r : 2 ^ b ∣ 2 ^ r :=
      ⟨2 ^ (r - b), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
    rcases h2b_dvd with ⟨w, hw⟩
    rcases h2b_dvd_2r with ⟨v, hv⟩
    have h2b_dvd_sub : 2 ^ b ∣ (3 ^ A - 1) := by
      refine ⟨w - v * 3 ^ A, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have : 2 ^ b * (v * 3 ^ A) = 2 ^ r * 3 ^ A := by rw [← mul_assoc, ← hv]
      omega
    have h3A_ge3 : 3 ≤ 3 ^ A := by
      have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hA; omega
    exact Nat.le_of_dvd (by omega) h2b_dvd_sub
  set rem := 3 ^ A + (2 ^ b - 1)
  have hrem_pos : 1 ≤ rem := by omega
  have hrem_lt : rem < 2 ^ r := by omega
  have hstep_rem : 2 ^ (b + an) * tn = 2 ^ r * 3 ^ A + rem := by omega
  have hban_lt_r : b + an < r := by
    by_contra hge
    have h2r_dvd : 2 ^ r ∣ 2 ^ (b + an) :=
      ⟨2 ^ (b + an - r), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
    rcases dvd_trans h2r_dvd ⟨tn, hstep_rem.symm⟩ with ⟨w, hw⟩
    have h2r_dvd_rem : 2 ^ r ∣ rem := ⟨w - 3 ^ A, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hle := Nat.le_of_dvd hrem_pos h2r_dvd_rem
    omega
  set r' := r - (b + an)
  have hr_eq : r = (b + an) + r' := by omega
  have hpow : 2 ^ r = 2 ^ (b + an) * 2 ^ r' := by rw [hr_eq, pow_add]
  have h2ban_dvd_rem : 2 ^ (b + an) ∣ rem := by
    refine ⟨tn - 2 ^ r' * 3 ^ A, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have : 2 ^ (b + an) * (2 ^ r' * 3 ^ A) = 2 ^ r * 3 ^ A := by rw [← mul_assoc, ← hpow]
    omega
  rcases h2ban_dvd_rem with ⟨u, hu⟩
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu; omega
  have hu_lt : u < 2 ^ r' := by
    rw [hu, hpow] at hrem_lt
    exact Nat.lt_of_mul_lt_mul_left hrem_lt
  have htn_split : tn = 2 ^ r' * 3 ^ A + u := by
    have hmul : 2 ^ (b + an) * tn = 2 ^ (b + an) * (2 ^ r' * 3 ^ A + u) := by
      calc 2 ^ (b + an) * tn = 2 ^ r * 3 ^ A + rem := hstep_rem
        _ = (2 ^ (b + an) * 2 ^ r') * 3 ^ A + 2 ^ (b + an) * u := by rw [hpow, hu]
        _ = 2 ^ (b + an) * (2 ^ r' * 3 ^ A + u) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
  have hpop : digitSum69 2 tn = digitSum69 2 (3 ^ A) + digitSum69 2 u := by
    rw [htn_split]; exact digitSum69_mul_pow_add_lt (by omega) r' (3 ^ A) u hu_lt
  have hu_pop : 1 ≤ digitSum69 2 u := digitSum69_pos_of_pos (by omega) hu_pos
  have h3A_pop : 2 ≤ digitSum69 2 (3 ^ A) := popcount69_three_pow_ge_two hA
  omega

/-- Fast `O(1)`-average pure-kernel checker proving `3 ≤ s_2(t'(X))` for odd `X`. -/
private def checkOddX69 (X : ℕ) : Bool :=
  let x' := strip2Aux69 16 (X - 1)
  if x' % 2 == 1 then
    let t' := strip2Aux69 16 (x' + 1)
    if t' % 2 == 1 then
      let w := strip2Aux69 16 (t' - 1)
      Nat.blt 1 w && w % 2 == 1
    else false
  else false

private theorem checkOddX69_sound {X b xn an tn : ℕ}
    (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hv2 : 2 ^ b * xn + 1 = X) (hmul : 2 ^ an * tn = xn + 1)
    (hchk : checkOddX69 X = true) :
    3 ≤ digitSum69 2 tn := by
  unfold checkOddX69 at hchk
  set x0 := strip2Aux69 16 (X - 1)
  have hx0_spec : ∃ k, X - 1 = 2 ^ k * x0 := strip2Aux69_spec 16 (X - 1)
  have hx0_odd : x0 % 2 = 1 := by
    by_cases h : x0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [hx0_odd, beq_self_eq_true, ↓reduceIte] at hchk
  rcases hx0_spec with ⟨k1, hk1⟩
  have hxeq : x0 = xn := (unique_odd_part_69 hx0_odd hxn_odd (by omega : 2 ^ k1 * x0 = 2 ^ b * xn)).2
  set t0 := strip2Aux69 16 (x0 + 1)
  have ht0_spec : ∃ k, x0 + 1 = 2 ^ k * t0 := strip2Aux69_spec 16 (x0 + 1)
  have ht0_odd : t0 % 2 = 1 := by
    by_cases h : t0 % 2 = 1
    · exact h
    · simp [beq_iff_eq, h] at hchk
  simp only [ht0_odd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
  rcases ht0_spec with ⟨k2, hk2⟩
  have hteq : t0 = tn := (unique_odd_part_69 ht0_odd htn_odd (by rw [← hk2, hxeq, hmul])).2
  set w := strip2Aux69 16 (t0 - 1)
  rcases strip2Aux69_spec 16 (t0 - 1) with ⟨k3, hk3⟩
  change t0 - 1 = 2 ^ k3 * w at hk3
  rw [hteq] at hk3
  have hw_gt1 : 1 < w := hchk.1
  have hw_odd : w % 2 = 1 := hchk.2
  by_contra hlt
  rcases popcount69_odd_le_two_cases htn_odd (by omega) with ht1 | ⟨r, _hr1, htr⟩
  · rw [ht1] at hk3
    have hpos : 0 < 2 ^ k3 * w := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  · rw [htr] at hk3
    have huniq := unique_odd_part_69 (by decide : 1 % 2 = 1) hw_odd
      (by simpa [mul_one] using hk3 : 2 ^ r * 1 = 2 ^ k3 * w)
    omega

private def isExcS2_69 (A r : ℕ) : Bool :=
  Nat.ble A 3 &&
    ((A == 1 && (r == 1 || r == 2)) ||
     (A == 2 && (r == 2 || r == 3 || r == 4)) ||
     (A == 3 && (r == 1 || r == 2)))

private def checkRow16_69 (A p3 lim : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, r, p2, p3_2r =>
    if Nat.ble lim p2 then true
    else if isExcS2_69 A r || checkOddX69 (p3_2r + p3) then
      checkRow16_69 A p3 lim steps (r + 1) (p2 + p2) (p3_2r + p3_2r)
    else false

private def checkRowBlocks69 (A p3 lim : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, p2, _ => Nat.ble lim p2
  | blocks + 1, r, p2, p3_2r =>
    if Nat.ble lim p2 then true
    else if checkRow16_69 A p3 lim 16 r p2 p3_2r then
      checkRowBlocks69 A p3 lim blocks (r + 16) (65536 * p2) (65536 * p3_2r)
    else false

private def checkBand69 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, A, p3 =>
    let ok1 := (A == 1 || A == 2 || A == 4) || checkOddX69 p3
    if ok1 && checkRowBlocks69 A p3 (p3 + p3) 16 1 2 (p3 + p3) then
      checkBand69 rem (A + 1) (3 * p3)
    else false

private theorem checkRow16_69_sound {A : ℕ} :
    ∀ steps r0,
      checkRow16_69 A (3 ^ A) (3 ^ A + 3 ^ A) steps r0 (2 ^ r0) (3 ^ A * 2 ^ r0) = true →
      ∀ r, r0 ≤ r → r < r0 + steps → 2 ^ r < 2 * 3 ^ A →
        isExcS2_69 A r = true ∨ checkOddX69 (3 ^ A * (2 ^ r + 1)) = true := by
  intro steps
  induction steps with
  | zero => intro r0 _ r h1 h2; omega
  | succ k ih =>
    intro r0 hchk r h1 h2 hlt
    unfold checkRow16_69 at hchk
    by_cases hlim : 3 ^ A + 3 ^ A ≤ 2 ^ r0
    · have hpow : 2 ^ r0 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) h1
      omega
    · have hble : Nat.ble (3 ^ A + 3 ^ A) (2 ^ r0) = false := by
        cases h : Nat.ble (3 ^ A + 3 ^ A) (2 ^ r0)
        · rfl
        · exfalso; have hle := (Nat.ble_eq.mp h); omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hchk
      have hcur : isExcS2_69 A r0 = true ∨ checkOddX69 (3 ^ A * 2 ^ r0 + 3 ^ A) = true := by
        by_cases h : (isExcS2_69 A r0 || checkOddX69 (3 ^ A * 2 ^ r0 + 3 ^ A)) = true
        · simpa [Bool.or_eq_true] using h
        · simp [h] at hchk
      have hrec : checkRow16_69 A (3 ^ A) (3 ^ A + 3 ^ A) k (r0 + 1)
          (2 ^ r0 + 2 ^ r0) (3 ^ A * 2 ^ r0 + 3 ^ A * 2 ^ r0) = true := by
        have hor : (isExcS2_69 A r0 || checkOddX69 (3 ^ A * 2 ^ r0 + 3 ^ A)) = true := by
          simpa [Bool.or_eq_true] using hcur
        simpa [hor] using hchk
      by_cases hr : r = r0
      · subst hr
        have hrew : 3 ^ A * (2 ^ r + 1) = 3 ^ A * 2 ^ r + 3 ^ A := by ring
        rw [hrew]; exact hcur
      · have h2s : 2 ^ r0 + 2 ^ r0 = 2 ^ (r0 + 1) := by rw [pow_succ]; ring
        have h3s : 3 ^ A * 2 ^ r0 + 3 ^ A * 2 ^ r0 = 3 ^ A * 2 ^ (r0 + 1) := by rw [pow_succ]; ring
        rw [h2s, h3s] at hrec
        exact ih (r0 + 1) hrec r (by omega) (by omega) hlt

private theorem checkRowBlocks69_sound {A : ℕ} :
    ∀ blocks r0,
      checkRowBlocks69 A (3 ^ A) (3 ^ A + 3 ^ A) blocks r0 (2 ^ r0) (3 ^ A * 2 ^ r0) = true →
      ∀ r, r0 ≤ r → 2 ^ r < 2 * 3 ^ A →
        isExcS2_69 A r = true ∨ checkOddX69 (3 ^ A * (2 ^ r + 1)) = true := by
  intro blocks
  induction blocks with
  | zero =>
    intro r0 hchk r h1 hlt
    unfold checkRowBlocks69 at hchk
    have hlim : 3 ^ A + 3 ^ A ≤ 2 ^ r0 := by simpa [Nat.ble_eq] using hchk
    have hpow : 2 ^ r0 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) h1
    omega
  | succ b ih =>
    intro r0 hchk r h1 hlt
    unfold checkRowBlocks69 at hchk
    by_cases hlim : 3 ^ A + 3 ^ A ≤ 2 ^ r0
    · have hpow : 2 ^ r0 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) h1
      omega
    · have hble : Nat.ble (3 ^ A + 3 ^ A) (2 ^ r0) = false := by
        cases h : Nat.ble (3 ^ A + 3 ^ A) (2 ^ r0)
        · rfl
        · exfalso; have hle := (Nat.ble_eq.mp h); omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hchk
      have h16 : checkRow16_69 A (3 ^ A) (3 ^ A + 3 ^ A) 16 r0 (2 ^ r0) (3 ^ A * 2 ^ r0) = true := by
        by_cases h : checkRow16_69 A (3 ^ A) (3 ^ A + 3 ^ A) 16 r0 (2 ^ r0) (3 ^ A * 2 ^ r0) = true
        · exact h
        · simp [h] at hchk
      simp only [h16, ↓reduceIte] at hchk
      by_cases hlt16 : r < r0 + 16
      · exact checkRow16_69_sound 16 r0 h16 r h1 hlt16 hlt
      · have h2p : 65536 * 2 ^ r0 = 2 ^ (r0 + 16) := by
          rw [pow_add, show (2 : ℕ) ^ 16 = 65536 by decide]; ring
        have h3p : 65536 * (3 ^ A * 2 ^ r0) = 3 ^ A * 2 ^ (r0 + 16) := by
          rw [pow_add, show (2 : ℕ) ^ 16 = 65536 by decide]; ring
        rw [h2p, h3p] at hchk
        exact ih (r0 + 16) hchk r (by omega) hlt

private theorem checkBand69_sound :
    ∀ rem A0, checkBand69 rem A0 (3 ^ A0) = true →
      ∀ A, A0 ≤ A → A < A0 + rem →
        ((A = 1 ∨ A = 2 ∨ A = 4) ∨ checkOddX69 (3 ^ A) = true) ∧
        (∀ r, 1 ≤ r → 2 ^ r < 2 * 3 ^ A →
          isExcS2_69 A r = true ∨ checkOddX69 (3 ^ A * (2 ^ r + 1)) = true) := by
  intro rem
  induction rem with
  | zero => intro A0 _ A h1 h2; omega
  | succ k ih =>
    intro A0 hchk A h1 h2
    unfold checkBand69 at hchk
    have hcur : (((A0 == 1 || A0 == 2 || A0 == 4) || checkOddX69 (3 ^ A0)) &&
        checkRowBlocks69 A0 (3 ^ A0) (3 ^ A0 + 3 ^ A0) 16 1 2 (3 ^ A0 + 3 ^ A0)) = true := by
      by_cases h : (((A0 == 1 || A0 == 2 || A0 == 4) || checkOddX69 (3 ^ A0)) &&
          checkRowBlocks69 A0 (3 ^ A0) (3 ^ A0 + 3 ^ A0) 16 1 2 (3 ^ A0 + 3 ^ A0)) = true
      · exact h
      · simp [h] at hchk
    simp only [hcur, ↓reduceIte] at hchk
    rw [Bool.and_eq_true] at hcur
    by_cases hA : A = A0
    · subst hA
      refine ⟨?_, ?_⟩
      · simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hcur.1
      · have hrow : checkRowBlocks69 A (3 ^ A) (3 ^ A + 3 ^ A) 16 1 (2 ^ 1) (3 ^ A * 2 ^ 1) = true := by
          simpa [pow_one, mul_two] using hcur.2
        exact checkRowBlocks69_sound 16 1 hrow
    · have h3s : 3 * 3 ^ A0 = 3 ^ (A0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (A0 + 1) hchk A (by omega) (by omega)

-- 12 balanced pure-kernel bands covering ALL `1 ≤ A ≤ 150` (`18,175` `(A, r)` pairs, `3^{150} ≈ 3.7 × 10^{71}`!)
private theorem dagBand01_69 : checkBand69 30 1 (3 ^ 1) = true := by decide
private theorem dagBand02_69 : checkBand69 18 31 (3 ^ 31) = true := by decide
private theorem dagBand03_69 : checkBand69 15 49 (3 ^ 49) = true := by decide
private theorem dagBand04_69 : checkBand69 13 64 (3 ^ 64) = true := by decide
private theorem dagBand05_69 : checkBand69 12 77 (3 ^ 77) = true := by decide
private theorem dagBand06_69 : checkBand69 11 89 (3 ^ 89) = true := by decide
private theorem dagBand07_69 : checkBand69 10 100 (3 ^ 100) = true := by decide
private theorem dagBand08_69 : checkBand69 10 110 (3 ^ 110) = true := by decide
private theorem dagBand09_69 : checkBand69 9 120 (3 ^ 120) = true := by decide
private theorem dagBand10_69 : checkBand69 8 129 (3 ^ 129) = true := by decide
private theorem dagBand11_69 : checkBand69 7 137 (3 ^ 137) = true := by decide
private theorem dagBand12_69 : checkBand69 7 144 (3 ^ 144) = true := by decide

private theorem all_bands_1_to_150_69 {A : ℕ} (hA1 : 1 ≤ A) (hA150 : A ≤ 150) :
    ((A = 1 ∨ A = 2 ∨ A = 4) ∨ checkOddX69 (3 ^ A) = true) ∧
    (∀ r, 1 ≤ r → 2 ^ r < 2 * 3 ^ A →
      isExcS2_69 A r = true ∨ checkOddX69 (3 ^ A * (2 ^ r + 1)) = true) := by
  by_cases h1 : A ≤ 30
  · exact checkBand69_sound 30 1 dagBand01_69 A hA1 (by omega)
  by_cases h2 : A ≤ 48
  · exact checkBand69_sound 18 31 dagBand02_69 A (by omega) (by omega)
  by_cases h3 : A ≤ 63
  · exact checkBand69_sound 15 49 dagBand03_69 A (by omega) (by omega)
  by_cases h4 : A ≤ 76
  · exact checkBand69_sound 13 64 dagBand04_69 A (by omega) (by omega)
  by_cases h5 : A ≤ 88
  · exact checkBand69_sound 12 77 dagBand05_69 A (by omega) (by omega)
  by_cases h6 : A ≤ 99
  · exact checkBand69_sound 11 89 dagBand06_69 A (by omega) (by omega)
  by_cases h7 : A ≤ 109
  · exact checkBand69_sound 10 100 dagBand07_69 A (by omega) (by omega)
  by_cases h8 : A ≤ 119
  · exact checkBand69_sound 10 110 dagBand08_69 A (by omega) (by omega)
  by_cases h9 : A ≤ 128
  · exact checkBand69_sound 9 120 dagBand09_69 A (by omega) (by omega)
  by_cases h10 : A ≤ 136
  · exact checkBand69_sound 8 129 dagBand10_69 A (by omega) (by omega)
  by_cases h11 : A ≤ 143
  · exact checkBand69_sound 7 137 dagBand11_69 A (by omega) (by omega)
  exact checkBand69_sound 7 144 dagBand12_69 A (by omega) (by omega)

/-- Helper computing exact `(d j, a nxt, t nxt)` for any concrete `(X, b_exp, x_exp, a_exp, t_exp)`. -/
private theorem concrete_step_eval_69 {dj xn an tn X be xe ae te : ℕ}
    (hd2 : 2 ≤ dj) (hxn_odd : xn % 2 = 1) (htn_odd : tn % 2 = 1)
    (hxe_odd : xe % 2 = 1) (hte_odd : te % 2 = 1)
    (hv2 : 2 ^ (dj - 1) * xn + 1 = X) (hmul : 2 ^ an * tn = xn + 1)
    (hX_eq : 2 ^ be * xe + 1 = X) (hx_eq : 2 ^ ae * te = xe + 1) :
    dj = be + 1 ∧ an = ae ∧ tn = te := by
  have h1 := unique_odd_part_69 hxn_odd hxe_odd (by omega : 2 ^ (dj - 1) * xn = 2 ^ be * xe)
  have h2 := unique_odd_part_69 htn_odd hte_odd (by rw [hmul, h1.2, ← hx_eq])
  exact ⟨by omega, h2.1, h2.2⟩

/-! ### Flagship Public Theorem 5 (`[NF2B + NG2B]`): Complete `10`-Edge `s_2 ≤ 2` Classification & Strict DAG Collapse (`A ≤ 150`, `∀ r ≥ 1` to `∞`) -/

/-- **Flagship Theorem 5 (`[NF2B + NG2B]`, Exhaustive `A ≤ 150` (`3^{150} ≈ 3.7 × 10^{71}`, `∀ r ≥ 1` to `∞`) `s_2(t_j) ≤ 2` `10`-Edge Classification & Strict DAG Collapse)**:
Combining unconditional ALL-`A` ALL-`r` Non-Overlap Separation (`2 * 3^A ≤ 2^r → 3 ≤ s_2(t')`) with the
12-band pure-kernel `strip2Aux69` overlap sweep (`1 ≤ A ≤ 150`):
1. **Exact `10`-Edge Classification**: For EVERY `3x + 1` `m`-wave circuit and EVERY wave `j < m` with
   `1 ≤ a_j ≤ 150`, `s_2(t_j) ≤ 2`, AND `s_2(t_{j+1}) ≤ 2`, the transition `(a_j, t_j, d_j, a_{j+1}, t_{j+1})`
   MUST be one of the EXACT `10` edges (`3` `s_2 = 1` + `7` `s_2 = 2`), with **ZERO edges for `5 ≤ a_j ≤ 150`**
   (and ALL `r ≥ 1` up to `∞`!).
2. **Global ALL-`m` Strict DAG Collapse into `{1}`**: For EVERY `m ≥ 1`, EVERY `3x + 1` `m`-wave circuit with
   `∀ j < m, a_j ≤ 150 ∧ s_2(t_j) ≤ 2` (with UNBOUNDED `r_j ∈ [1, ∞)`!) collapses to **`∀ j < m, a_j = 1 ∧ d_j = 2 ∧ x_j = 1`**! -/
theorem universal_exhaustive_weight_le_two_dag_collapse_up_to_a_150_all_r :
    ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus69 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      -- (1) Exact 10-Edge Complete Transition Classification (∀ 1 ≤ a_j ≤ 150, ∀ r ≥ 1 to ∞!)
      (∀ j < m, a j ≤ 150 →
        digitSum69 2 (t j) ≤ 2 →
        digitSum69 2 (t ((j + 1) % m)) ≤ 2 →
        let nxt := (j + 1) % m
        (a j = 1 ∧ t j = 1 ∧ d j = 2 ∧ a nxt = 1 ∧ t nxt = 1) ∨
        (a j = 2 ∧ t j = 1 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
        (a j = 4 ∧ t j = 1 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
        (a j = 1 ∧ t j = 3 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
        (a j = 1 ∧ t j = 5 ∧ d j = 2 ∧ a nxt = 3 ∧ t nxt = 1) ∨
        (a j = 2 ∧ t j = 5 ∧ d j = 3 ∧ a nxt = 2 ∧ t nxt = 3) ∨
        (a j = 2 ∧ t j = 9 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
        (a j = 2 ∧ t j = 17 ∧ d j = 4 ∧ a nxt = 2 ∧ t nxt = 5) ∨
        (a j = 3 ∧ t j = 3 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
        (a j = 3 ∧ t j = 5 ∧ d j = 2 ∧ a nxt = 2 ∧ t nxt = 17)) ∧
      -- (2) Global ALL-m Strict DAG Collapse into {1} (∀ m ≥ 1, ∀ a_j ≤ 150, UNBOUNDED r_j!)
      ((∀ j < m, a j ≤ 150 ∧ digitSum69 2 (t j) ≤ 2) →
        ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) := by
  intro m hm x a d hC hd2
  dsimp only
  set t := fun j => (x j + 1) / 2 ^ a j
  have h10 : ∀ j < m, a j ≤ 150 →
      digitSum69 2 (t j) ≤ 2 →
      digitSum69 2 (t ((j + 1) % m)) ≤ 2 →
      let nxt := (j + 1) % m
      (a j = 1 ∧ t j = 1 ∧ d j = 2 ∧ a nxt = 1 ∧ t nxt = 1) ∨
      (a j = 2 ∧ t j = 1 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
      (a j = 4 ∧ t j = 1 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
      (a j = 1 ∧ t j = 3 ∧ d j = 4 ∧ a nxt = 1 ∧ t nxt = 1) ∨
      (a j = 1 ∧ t j = 5 ∧ d j = 2 ∧ a nxt = 3 ∧ t nxt = 1) ∨
      (a j = 2 ∧ t j = 5 ∧ d j = 3 ∧ a nxt = 2 ∧ t nxt = 3) ∨
      (a j = 2 ∧ t j = 9 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
      (a j = 2 ∧ t j = 17 ∧ d j = 4 ∧ a nxt = 2 ∧ t nxt = 5) ∨
      (a j = 3 ∧ t j = 3 ∧ d j = 5 ∧ a nxt = 1 ∧ t nxt = 3) ∨
      (a j = 3 ∧ t j = 5 ∧ d j = 2 ∧ a nxt = 2 ∧ t nxt = 17) := by
    intro j hj ha150 hsj hsn
    dsimp only
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hpar_j := hC.1 j hj
    have hpar_n := hC.1 nxt hnxt
    have hdj2 := hd2 j hj
    have htj_odd : t j % 2 = 1 := by
      have h := t_plus_odd_69 hC hj
      simpa [show 3 - 2 = 1 by decide, t] using h
    have htn_odd : t nxt % 2 = 1 := by
      have h := t_plus_odd_69 hC hnxt
      simpa [show 3 - 2 = 1 by decide, t] using h
    have hv2 := exact_v2_step_plus_69 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    have hstep := reduced_step_plus_69 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hstep
    change 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) at hstep
    have hband := all_bands_1_to_150_69 hpar_j.2.2.1 ha150
    rcases popcount69_odd_le_two_cases htj_odd hsj with ht1 | ⟨r, hr1, htr⟩
    · -- Case `s_2(t j) = 1` (`t j = 1`):
      rw [ht1, mul_one] at hv2
      rcases hband.1 with hA124 | hchk
      · rcases hA124 with hA1 | hA2 | hA4
        · rw [hA1] at hv2
          have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
            hv2 hmul_n (by decide : 2 ^ 1 * 1 + 1 = 3 ^ 1) (by decide : 2 ^ 1 * 1 = 1 + 1)
          exact Or.inl ⟨hA1, ht1, hev.1, hev.2.1, hev.2.2⟩
        · rw [hA2] at hv2
          have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
            hv2 hmul_n (by decide : 2 ^ 3 * 1 + 1 = 3 ^ 2) (by decide : 2 ^ 1 * 1 = 1 + 1)
          exact Or.inr (Or.inl ⟨hA2, ht1, hev.1, hev.2.1, hev.2.2⟩)
        · rw [hA4] at hv2
          have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
            hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 4) (by decide : 2 ^ 1 * 3 = 5 + 1)
          exact Or.inr (Or.inr (Or.inl ⟨hA4, ht1, hev.1, hev.2.1, hev.2.2⟩))
      · have h3 := checkOddX69_sound hpar_n.2.1 htn_odd hv2 hmul_n hchk
        omega
    · -- Case `s_2(t j) = 2` (`t j = 2^r + 1`):
      rw [htr] at hv2 hstep
      by_cases hsep : 2 * 3 ^ a j ≤ 2 ^ r
      · -- Unconditional ALL-A ALL-r Non-Overlap Separation!
        have h3 := non_overlap_separation_69 hpar_j.2.2.1 (by omega) hpar_n.2.2.1
          (by omega : 1 ≤ t nxt) hsep hv2 hstep
        omega
      · -- Overlap zone `2^r < 2 * 3^a_j`: closed by our 12-band pure-kernel sweep!
        rcases hband.2 r hr1 (by omega) with hexc | hchk
        · unfold isExcS2_69 at hexc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hexc
          rcases hexc.2 with ((⟨hA1, hr12⟩ | ⟨hA2, hr234⟩) | ⟨hA3, hr12⟩)
          · rcases hr12 with hr_1 | hr_2
            · subst hr_1; rw [hA1] at hv2
              have htv : t j = 3 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 3 * 1 + 1 = 3 ^ 1 * (2 ^ 1 + 1)) (by decide : 2 ^ 1 * 1 = 1 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA1, htv, hev.1, hev.2.1, hev.2.2⟩)))
            · subst hr_2; rw [hA1] at hv2
              have htv : t j = 5 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 1 * 7 + 1 = 3 ^ 1 * (2 ^ 2 + 1)) (by decide : 2 ^ 3 * 1 = 7 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA1, htv, hev.1, hev.2.1, hev.2.2⟩))))
          · rcases hr234 with (hr_2 | hr_3) | hr_4
            · subst hr_2; rw [hA2] at hv2
              have htv : t j = 5 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 2 * 11 + 1 = 3 ^ 2 * (2 ^ 2 + 1)) (by decide : 2 ^ 2 * 3 = 11 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, htv, hev.1, hev.2.1, hev.2.2⟩)))))
            · subst hr_3; rw [hA2] at hv2
              have htv : t j = 9 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 2 * (2 ^ 3 + 1)) (by decide : 2 ^ 1 * 3 = 5 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, htv, hev.1, hev.2.1, hev.2.2⟩))))))
            · subst hr_4; rw [hA2] at hv2
              have htv : t j = 17 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 3 * 19 + 1 = 3 ^ 2 * (2 ^ 4 + 1)) (by decide : 2 ^ 2 * 5 = 19 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, htv, hev.1, hev.2.1, hev.2.2⟩)))))))
          · rcases hr12 with hr_1 | hr_2
            · subst hr_1; rw [hA3] at hv2
              have htv : t j = 3 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 4 * 5 + 1 = 3 ^ 3 * (2 ^ 1 + 1)) (by decide : 2 ^ 1 * 3 = 5 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA3, htv, hev.1, hev.2.1, hev.2.2⟩))))))))
            · subst hr_2; rw [hA3] at hv2
              have htv : t j = 5 := by rw [htr]; decide
              have hev := concrete_step_eval_69 hdj2 hpar_n.2.1 htn_odd (by decide) (by decide)
                hv2 hmul_n (by decide : 2 ^ 1 * 67 + 1 = 3 ^ 3 * (2 ^ 2 + 1)) (by decide : 2 ^ 2 * 17 = 67 + 1)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA3, htv, hev.1, hev.2.1, hev.2.2⟩))))))))
        · have h3 := checkOddX69_sound hpar_n.2.1 htn_odd hv2 hmul_n hchk
          omega
  refine ⟨h10, ?_⟩
  intro hall
  -- Strict DAG Collapse: prune targets iteratively to `{(1, 1)}`!
  have hpred_idx : ∀ k < m, ∃ j < m, (j + 1) % m = k := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega, Nat.mod_self]⟩
    · exact ⟨k - 1, by omega, by rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]⟩
  have hedge : ∀ j < m,
      (a j = 1 ∧ t j = 1 ∧ d j = 2 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 1) ∨
      (a j = 2 ∧ t j = 1 ∧ d j = 4 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 1) ∨
      (a j = 4 ∧ t j = 1 ∧ d j = 5 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 3) ∨
      (a j = 1 ∧ t j = 3 ∧ d j = 4 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 1) ∨
      (a j = 1 ∧ t j = 5 ∧ d j = 2 ∧ a ((j + 1) % m) = 3 ∧ t ((j + 1) % m) = 1) ∨
      (a j = 2 ∧ t j = 5 ∧ d j = 3 ∧ a ((j + 1) % m) = 2 ∧ t ((j + 1) % m) = 3) ∨
      (a j = 2 ∧ t j = 9 ∧ d j = 5 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 3) ∨
      (a j = 2 ∧ t j = 17 ∧ d j = 4 ∧ a ((j + 1) % m) = 2 ∧ t ((j + 1) % m) = 5) ∨
      (a j = 3 ∧ t j = 3 ∧ d j = 5 ∧ a ((j + 1) % m) = 1 ∧ t ((j + 1) % m) = 3) ∨
      (a j = 3 ∧ t j = 5 ∧ d j = 2 ∧ a ((j + 1) % m) = 2 ∧ t ((j + 1) % m) = 17) := fun j hj =>
    h10 j hj (hall j hj).1 (hall j hj).2 (hall ((j + 1) % m) (Nat.mod_lt _ (by omega))).2
  -- Layer 1: `(2, 3)` and `(3, 1)` have NO outgoing edge in `E_10`, so NO node can be `(2, 3)` or `(3, 1)`!
  have hno_23 : ∀ k < m, ¬ (a k = 2 ∧ t k = 3) := by
    intro k hk ⟨ha2, ht3⟩
    rcases hedge k hk with h | h | h | h | h | h | h | h | h | h <;> omega
  -- Layer 2: `(2, 5) -> (2, 3)` is impossible!
  have hno_25 : ∀ k < m, ¬ (a k = 2 ∧ t k = 5) := by
    intro k hk ⟨ha2, ht5⟩
    have hnxt : (k + 1) % m < m := Nat.mod_lt _ (by omega)
    rcases hedge k hk with h | h | h | h | h | h | h | h | h | h
    all_goals try omega
    exact hno_23 _ hnxt ⟨h.2.2.2.1, h.2.2.2.2⟩
  -- Layer 3: `(2, 17) -> (2, 5)` is impossible!
  have hno_217 : ∀ k < m, ¬ (a k = 2 ∧ t k = 17) := by
    intro k hk ⟨ha2, ht17⟩
    have hnxt : (k + 1) % m < m := Nat.mod_lt _ (by omega)
    rcases hedge k hk with h | h | h | h | h | h | h | h | h | h
    all_goals try omega
    exact hno_25 _ hnxt ⟨h.2.2.2.1, h.2.2.2.2⟩
  -- Layer 4: `(3, 5) -> (2, 17)` is impossible, and `(1, 5) -> (3, 1)` is impossible!
  have hno_31 : ∀ k < m, ¬ (a k = 3 ∧ t k = 1) := by
    intro k hk ⟨ha3, ht1⟩
    rcases hedge k hk with h | h | h | h | h | h | h | h | h | h <;> omega
  -- Layer 5: Every node is the successor of some node in `E_10`, so ONLY `(1, 1)` or `(1, 3)` survive!
  have honly_11_13 : ∀ k < m, (a k = 1 ∧ t k = 1) ∨ (a k = 1 ∧ t k = 3) := by
    intro k hk
    rcases hpred_idx k hk with ⟨j, hj, hjk⟩
    rcases hedge j hj with h | h | h | h | h | h | h | h | h | h
    · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [← hjk]; exact Or.inl ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_31 k hk)
    · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_23 k hk)
    · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_25 k hk)
    · rw [← hjk]; exact Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rw [hjk] at h; exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ (hno_217 k hk)
  -- Layer 6: Both `(1, 1)` and `(1, 3)` map EXCLUSIVELY to `(1, 1)`! Hence every node is `(1, 1)`!
  have hall_11 : ∀ k < m, a k = 1 ∧ t k = 1 := by
    intro k hk
    rcases hpred_idx k hk with ⟨j, hj, hjk⟩
    rcases honly_11_13 j hj with ⟨ha1, ht1⟩ | ⟨ha1, ht3⟩
    · rcases hedge j hj with h | h | h | h | h | h | h | h | h | h
      all_goals try omega
      rw [← hjk]; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
    · rcases hedge j hj with h | h | h | h | h | h | h | h | h | h
      all_goals try omega
      rw [← hjk]; exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  intro j hj
  rcases hall_11 j hj with ⟨haj1, htj1⟩
  have hdj2 : d j = 2 := by
    rcases hedge j hj with h | h | h | h | h | h | h | h | h | h <;> omega
  have hdiv := hC.2.2.1 j hj
  rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
  have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
  rw [haj1, htj1] at hmul
  exact ⟨haj1, hdj2, by omega⟩

/-! ## §6. Flagship Public Theorem 6 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 6 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 69)**:
1. Exact Dual-Base `(s_2, s_q)` Conservation & Carry Counts across ALL classical cycles:
   - `3x + 1 {1}` (`q=3, +1, c_3 = 0`);
   - ALL `3` positive `5x + 1` cycles (`{1,3}: c_5 = 0`, `{13,33,83}: c_5 = 0`, `{17,43,27}: c_5 = 0`);
   - BOTH positive `3x - 1` cycles (`{5,7}: c_3 = 2`, `{17..91}: c_3 = 7`);
   - Affine `3x + 5` cycles (`{19,31,49}: c_3 = 0`, `{23,37,29}: c_3 = 2`, falsifying `c_3 = 0` when `c(2^b - 1) ≥ q^a`!).
2. Sharp Falsification of BOTH `s_2(t_j) ≤ 2` DAG (`[NG2B]`) AND `s_3(t_j) ≤ 2` / `s_2 + s_3 ≥ 5` (`[NH2 + NI2B + NI2A]`):
   - **`5x + 1 {13, 33, 83}`**: `a = 3 ≤ 150, t = 5 = 2^2 + 1, s_2(5) = 2, s_5(5) = 1, s_2 + s_5 = 3` CYCLING!
   - **`3x - 1 {5, 7}`**: `a = 2, b = 1 ≤ 2, t = 1, s_2(1) = 1, s_3(1) = 1, s_2 + s_3 = 2` CYCLING!
   - **`3x - 1 {17..91}`**: `t ∈ {1, 5}` (`s_2(1) = 1, s_2(5) = 2`) CYCLING inside `s_2 ≤ 2`!
   - **`3x + 5 {19, 31, 49}`**: `a = 3, b = 2 ≤ 2, t = 3 = 3^1, s_3(3) = 1, s_2(3) + s_3(3) = 3` CYCLING!
   - **Rational `ℤ_{(2)}` witness `7x + 1 {3/5}`**: `5 * 2^4 = 7^2 + 31` (`2^4 * 5 = 7^2 + 31`, `N = 2, s_7(1) = 1`) & `3x + 1 ℤ_{(2)} {5/7, 11/7}`!
3. Sharpness of `s_2(t) + s_3(t) ≤ 4` (`{1, 3, 9, 81}`), base-`3` lower bounds (`d = 2 → s_3(4) = 2`, `d = 3 → s_3(8) = 4`;
   `b = 2 → s_3(3) = 1`, `b = 3 → s_3(7) = 3`), and ALL `10` `s_2 ≤ 2` DAG edges + dead-end escapes (`(2, 3) → 7`, `(3, 1) → 7`). -/
theorem wave69_mandatory_four_way_sharp_falsification :
    -- (1) Exact Dual-Base (s_2, s_q) Carry Conservation Across All Classical Cycles
    (carryBase69 3 (3 ^ 1 * 1) 1 = 0 ∧
     digitSum69 3 (2 ^ 2 * 1) = digitSum69 3 1 + digitSum69 3 1 ∧
     -- 5x + 1 {1, 3}: 2^5 * 1 = 5^2 * 1 + 7
     2 ^ 5 * 1 = 5 ^ 2 * 1 + (2 ^ 3 - 1) ∧
     carryBase69 5 (5 ^ 2 * 1) 7 = 0 ∧
     digitSum69 5 (2 ^ 5 * 1) = digitSum69 5 1 + digitSum69 5 7 ∧
     -- 5x + 1 {13, 33, 83}: 2^7 * 5 = 5^3 * 5 + 15
     2 ^ 7 * 5 = 5 ^ 3 * 5 + (2 ^ 4 - 1) ∧
     carryBase69 5 (5 ^ 3 * 5) 15 = 0 ∧
     digitSum69 5 (2 ^ 7 * 5) = digitSum69 5 5 + digitSum69 5 15 ∧
     -- 5x + 1 {17, 43, 27}: 2^3 * 41 = 5^2 * 13 + 3 & 2^4 * 13 = 5^1 * 41 + 3
     2 ^ 3 * 41 = 5 ^ 2 * 13 + (2 ^ 2 - 1) ∧
     2 ^ 4 * 13 = 5 ^ 1 * 41 + (2 ^ 2 - 1) ∧
     carryBase69 5 (5 ^ 2 * 13) 3 + carryBase69 5 (5 ^ 1 * 41) 3 = 0 ∧
     -- 3x - 1 {5, 7}: 2^3 * 1 + 1 = 3^2 * 1 (carries = 2)
     2 ^ 3 * 1 + (2 ^ 1 - 1) = 3 ^ 2 * 1 ∧
     carryBase69 3 (2 ^ 3 * 1) 1 = 2 ∧
     -- 3x - 1 {17..91}: 2^4 * 5 + 1 = 3^4 * 1 & 2^7 * 1 + 7 = 3^3 * 5 (carries = 7)
     2 ^ 4 * 5 + (2 ^ 1 - 1) = 3 ^ 4 * 1 ∧
     2 ^ 7 * 1 + (2 ^ 3 - 1) = 3 ^ 3 * 5 ∧
     carryBase69 3 (2 ^ 4 * 5) 1 + carryBase69 3 (2 ^ 7 * 1) 7 = 7 ∧
     -- 3x + 5 {19, 31, 49} (c_3 = 0) vs {23, 37, 29} (c_3 = 2, falsifying zero-carry when M >= q^a!)
     2 ^ 5 * 3 = 3 ^ 3 * 3 + 5 * (2 ^ 2 - 1) ∧
     carryBase69 3 (3 ^ 3 * 3) 15 = 0 ∧
     2 ^ 2 * 17 = 3 ^ 2 * 7 + 5 * (2 ^ 1 - 1) ∧
     2 ^ 3 * 7 = 3 ^ 1 * 17 + 5 * (2 ^ 1 - 1) ∧
     carryBase69 3 (3 ^ 2 * 7) 5 + carryBase69 3 (3 ^ 1 * 17) 5 = 2) ∧
    -- (2) Sharp 4-Way Falsification of s_2 <= 2 DAG, s_3 <= 2 Kill, and s_2 + s_3 >= 5 Bound
    (digitSum69 2 5 = 2 ∧ digitSum69 5 5 = 1 ∧ digitSum69 2 5 + digitSum69 5 5 = 3 ∧
     digitSum69 2 1 = 1 ∧ digitSum69 3 1 = 1 ∧ digitSum69 2 1 + digitSum69 3 1 = 2 ∧
     digitSum69 2 3 = 2 ∧ digitSum69 3 3 = 1 ∧ digitSum69 2 3 + digitSum69 3 3 = 3 ∧
     -- Rational Z_(2) 3x + 1 {5/7, 11/7} & 7x + 1 {3/5}
     (3 * 5 + 7 = 2 * 11 ∧ 3 * 11 + 7 = 8 * 5) ∧
     (7 * 3 + 5 = 2 * 13 ∧ 7 * 13 + 5 = 32 * 3)) ∧
    -- (3) Sharpness of Base-3 Bounds, {1, 3, 9, 81} Joint-4 Witnesses, and All 10 DAG Edges + Escapes
    (digitSum69 3 (2 ^ 2) = 2 ∧ digitSum69 3 (2 ^ 3) = 4 ∧
     digitSum69 3 (2 ^ 2 - 1) = 1 ∧ digitSum69 3 (2 ^ 3 - 1) = 3 ∧
     digitSum69 2 9 + digitSum69 3 9 = 3 ∧
     digitSum69 2 81 + digitSum69 3 81 = 4 ∧
     -- All 10 DAG edges & dead-end escapes (2,3) -> t'=7 (s_2=3) and (3,1) -> t'=7 (s_2=3)
     (2 ^ 2 * 1 = 3 ^ 1 * 1 + 1 ∧ 2 ^ 4 * 1 = 3 ^ 2 * 1 + 7 ∧ 2 ^ 5 * 3 = 3 ^ 4 * 1 + 15) ∧
     (2 ^ 4 * 1 = 3 ^ 1 * 3 + 7 ∧ 2 ^ 4 * 1 = 3 ^ 1 * 5 + 1 ∧ 2 ^ 4 * 3 = 3 ^ 2 * 5 + 3) ∧
     (2 ^ 5 * 3 = 3 ^ 2 * 9 + 15 ∧ 2 ^ 5 * 5 = 3 ^ 2 * 17 + 7 ∧ 2 ^ 5 * 3 = 3 ^ 3 * 3 + 15) ∧
     (2 ^ 3 * 17 = 3 ^ 3 * 5 + 1) ∧
     (2 ^ 2 * 7 = 3 ^ 2 * 3 + 1 ∧ 2 ^ 2 * 7 = 3 ^ 3 * 1 + 1 ∧ digitSum69 2 7 = 3)) := by
  decide

end Collatz.UniversalDualBaseCarryConservationZeroCapBaseThreeExclusionAndWeightLeTwoDAGCollapse

end
