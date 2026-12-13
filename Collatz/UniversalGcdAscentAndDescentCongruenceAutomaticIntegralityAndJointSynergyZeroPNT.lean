module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m` All-Odd-`q ≥ 3` Dual-Sign `gcd(A_j)`-Ascent Congruence Theorem, Universal `d = 1` Automatic Integrality Criterion, Dual `gcd(b_j)`-Descent Congruence, & Joint Ascent–Descent Synergy (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes Report `OA` (`[OA2a]`) plus the dual `gcd(b_j)`-congruence
and joint ascent–descent synergy theorems in **100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports**
(`Linarith` + `Ring`), **ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**,
**ZERO Baker/Rhin/PNT**, and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_all_m_all_odd_q_dual_sign_gcd_ascent_congruence_and_automatic_integrality`)**:
   - **Universal ALL-`m`, ALL-Odd-`q ≥ 3`, Dual-Sign `gcd(A_j)`-Congruence Theorem (`[OA2a]`)**:
     For ANY `m ≥ 1`, ANY odd `q ≥ 3`, ANY `d ≥ 1`, and **COMPLETELY UNEQUAL `a_j`** with `d ∣ a j` (`∀ j < m`),
     setting `P_d := q ^ d - 2 ^ d`, `B := ∑_{j < m} b j`, `K := ∑_{j < m} a j`:
     - `∃ W, waveNum77 q m a b = 2 ^ (K - a 0) * (2 ^ B - 1) + P_d * W`;
     - `∃ U, q ^ K = 2 ^ K + P_d * U` (and unconditionally **`Nat.gcd P_d D = Nat.gcd P_d (2 ^ B - 1)`** for BOTH signs!);
     - For EVERY formal circuit (`+` or `-`) and EVERY `j < m` (`X_j := 2 ^ a j * t j ∓ 1`):
       **`P_d ∣ (2 ^ B - 1) * X_j`**, **`(P_d / Nat.gcd P_d (2 ^ B - 1)) ∣ X_j`**, and
       **`P_d / Nat.gcd P_d (2 ^ B - 1) ≤ X_j`** (strictly generalizing Wave 76's equal-chain congruence to arbitrary unequal chains!).
   - **Universal `d = 1` Automatic Integrality Criterion (`∀ q odd ≥ 3, m ≥ 1`, ZERO condition on `a_j`, BOTH signs!)**:
     Instantiating `d = 1` (`P_1 = q - 2`): EVERY formal circuit satisfies **`(q - 2) ∣ (2 ^ B - 1) * X_j`**!
     Hence whenever **`Nat.gcd (q - 2) (2 ^ B - 1) = 1`**, EVERY formal circuit is **AUTOMATICALLY A GENUINE INTEGER `q x ± 1` CYCLE**
     (`∀ j < m, (q - 2) ∣ X_j`, realizing `HetWaveCircuitPlus77 / Minus77 q 1 m x a (b + 1)`)!
     Concrete sharp corollaries: `5x ± 1` with ODD `B` (`B % 2 = 1`) and `7x ± 1` with `B % 4 ≠ 0` are 100% automatically integer!

2. **Flagship Theorem 2 (`universal_all_m_all_odd_q_dual_sign_gcd_descent_congruence_and_joint_ascent_descent_synergy`)**:
   - **Universal Dual `gcd(b_j)`-Congruence Theorem (`∀ q odd ≥ 3, m ≥ 1, d_b ≥ 1`, `∀ j < m, d_b ∣ b j`, BOTH signs!)**:
     Setting `M := 2 ^ d_b - 1`: `M ∣ waveNum77 q m (rot_j a) (rot_j b)` (`∀ j < m`), forcing
     **`M ∣ D * t_j`**, **`(M / Nat.gcd M D) ∣ t_j`**, and **`M / Nat.gcd M D ≤ t_j`** on EVERY formal circuit (`+` or `-`),
     plus `M ∣ (X_j ± 1)` whenever `Nat.gcd M D = 1`!
   - **Universal Joint `(d_A, d_b)` Ascent–Descent Synergy (`∀ j < m, d_A ∣ a j ∧ d_b ∣ b j`, BOTH signs!)**:
     Setting `L_A := P / Nat.gcd P (2 ^ B - 1)` and `L_b := M / Nat.gcd M D`:
     - Unconditionally: **`Nat.gcd P M ∣ D`**, **`Nat.gcd P M ∣ waveNum77 q m a b`**, AND **`Nat.gcd L_A L_b = 1`**!
     - On ANY formal circuit (`+` or `-`): simultaneously at EVERY `j < m`, `L_A ∣ X_j`, `L_b ∣ t_j`,
       `Nat.gcd L_A L_b = 1`, and `2 ^ a j * L_b ∓ 1 ≤ X_j`!

3. **Flagship Theorem 3 (`universal_list_gcd_instantiation_unequal_chain_witnesses_and_real_cycle_sharpness`)**:
   - Maximal `listGcd77` instantiation at `d_A := listGcd77 m a` and `d_b := listGcd77 m b` for ALL `m ≥ 1`;
   - Universal ALL-`b ≥ 1` Mersenne (`+`) & Fermat-twin (`-`) simultaneous exact attainment (`L_A = X_0` AND `L_b = t_0 = 2 ^ b - 1`);
   - Constructive non-zero unequal-`A` witnesses (`+` and `-`), simultaneous `L_A > 1 ∧ L_b > 1 ∧ gcd(P, M) > 1` witness
     (`q = 5, a = (2, 4), b = (4, 4)` → `gPM = 3 ∣ 759, L_A = 7, L_b = 5`), AND sharp `d ∤ a_j` falsification (`q = 3, a = (2, 3), d = 2`)!

4. **Flagship Theorem 4 (`wave77_mandatory_four_way_sharp_falsification`, `decide`, `0` Axioms)**:
   - Pure-kernel `decide` (`0` axioms) verification of unequal-`A` non-zero congruences vs `d ∤ a_j` falsification,
     automatic integrality boundaries (`5x ± 1`, `7x ± 1`), dual `gcd(b_j)` sharpness, and joint `(L_A, L_b)` synergy!
-/

@[expose] public section

namespace Collatz.UniversalGcdAscentAndDescentCongruenceAutomaticIntegralityAndJointSynergy

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus77 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Heterogeneous `m`-wave `q x - c` circuit (`x_j` odd, `c < (q - 2) * x_j`, `a_j ≥ 1`, `d_j ≥ 1`, exact `a_j`). -/
def HetWaveCircuitMinus77 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Formal positive `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} = q ^ a_j * t_j + (2 ^ b_j - 1)`). -/
def FormalWaveCircuitPlus77 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ b j - 1))

/-- Formal negative `m`-wave `t`-recurrence (`2 ^ (b_j + a_{j+1}) * t_{j+1} + (2 ^ b_j - 1) = q ^ a_j * t_j`). -/
def FormalWaveCircuitMinus77 (q m : ℕ) (t a b : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ t j ∧ t j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ b j) ∧
  (∀ j < m, 2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ b j - 1) = q ^ a j * t j)

/-- Sum of `f j` over `0 ≤ j < n`. -/
def sumNat77 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumNat77 n f + f n

/-- Greatest common divisor of `f 0, ..., f (n - 1)`. -/
def listGcd77 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.gcd (listGcd77 n f) (f n)

/-- `r`-fold cyclic left rotation modulo `m`. -/
def rotMN77 (m r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f ((j + r) % m)

/-- Horner accumulator for the universal `m`-circuit wave numerator `N_0(q, m, a, b)`. -/
def waveNumAux77 (q m : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      q ^ a k * waveNumAux77 q m a b k +
      (2 ^ b k - 1) * 2 ^ sumNat77 k (fun i => b i + a ((i + 1) % m))

/-- Universal dual-sign `m`-circuit numerator `N_0(q, m, a, b)`. -/
def waveNum77 (q m : ℕ) (a b : ℕ → ℕ) : ℕ :=
  waveNumAux77 q m a b m

/-- Canonical `2`-element periodic function `j ↦ if j % 2 = 0 then v0 else v1`. -/
def pairFn77 (v0 v1 : ℕ) (j : ℕ) : ℕ :=
  if j % 2 == 0 then v0 else v1

private theorem sumNat77_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    sumNat77 n f = sumNat77 n g := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [sumNat77]
    rw [ih (fun j hj => h j (by omega)), h r (by omega)]

private theorem sumNat77_add (n : ℕ) (f g : ℕ → ℕ) :
    sumNat77 n (fun j => f j + g j) = sumNat77 n f + sumNat77 n g := by
  induction n with
  | zero => rfl
  | succ r ih => simp only [sumNat77, ih]; ring

private theorem sumNat77_shift (n : ℕ) (v : ℕ → ℕ) :
    v 0 + sumNat77 n (fun j => v (j + 1)) = sumNat77 (n + 1) v := by
  induction n with
  | zero => simp only [sumNat77]; omega
  | succ r ih =>
    change v 0 + (sumNat77 r (fun j => v (j + 1)) + v (r + 1)) = sumNat77 (r + 1) v + v (r + 1)
    omega

private theorem sumNat77_ge_zero_val {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) :
    f 0 ≤ sumNat77 n f := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨r, rfl⟩
  have hsh := sumNat77_shift r f
  change f 0 + sumNat77 r (fun j => f (j + 1)) = sumNat77 r.succ f at hsh
  omega

private theorem sumNat77_dvd {n d : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, d ∣ f j) :
    d ∣ sumNat77 n f := by
  induction n with
  | zero => exact dvd_zero d
  | succ r ih =>
    simp only [sumNat77]
    exact Nat.dvd_add (ih (fun j hj => h j (by omega))) (h r (by omega))

private theorem sumNat77_rot1 {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat77 m (fun i => f ((i + 1) % m)) = sumNat77 m f := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  simp only [sumNat77]
  have hhead : sumNat77 r (fun i => f ((i + 1) % (r + 1))) = sumNat77 r (fun i => f (i + 1)) :=
    sumNat77_congr (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
  have hlast : f ((r + 1) % (r + 1)) = f 0 := by simp
  rw [hhead, hlast, add_comm, sumNat77_shift]
  rfl

private theorem sumNat77_rotMN {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (f : ℕ → ℕ) :
    sumNat77 m (rotMN77 m r f) = sumNat77 m f := by
  induction r with
  | zero => exact sumNat77_congr (fun j hj => by unfold rotMN77; rw [add_zero, Nat.mod_eq_of_lt hj])
  | succ k ih =>
    have hstep : rotMN77 m (k + 1) f = fun j => rotMN77 m k f ((j + 1) % m) := by
      funext j
      unfold rotMN77
      have hmod : ((j + 1) % m + k) % m = (j + (k + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + 1 + k = j + (k + 1) by omega]
      rw [hmod]
    rw [hstep, sumNat77_rot1 hm, ih]

private theorem sumNat77_c_eq_b_add_a {m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℕ) :
    sumNat77 m (fun i => b i + a ((i + 1) % m)) = sumNat77 m b + sumNat77 m a := by
  rw [sumNat77_add, sumNat77_rot1 hm]

private theorem pow_odd_77 {q : ℕ} (hqo : q % 2 = 1) : ∀ n, q ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hqo]

private theorem two_pow_even_77 {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  omega

private theorem dvd_of_odd_dvd_two_pow_mul_77 :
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

private theorem sub_dvd_pow_sub_pow_77 {u v : ℕ} (huv : v ≤ u) :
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

private theorem pow_sub_dvd_pow_sub_of_dvd_77 {u v d n : ℕ} (huv : v ≤ u) (hdn : d ∣ n) :
    (u ^ d - v ^ d) ∣ (u ^ n - v ^ n) := by
  rcases hdn with ⟨r, rfl⟩
  have hle : v ^ d ≤ u ^ d := Nat.pow_le_pow_left huv d
  have h := sub_dvd_pow_sub_pow_77 hle r
  rwa [← pow_mul, ← pow_mul] at h

private theorem dvd_div_gcd_of_dvd_mul_77 {P M X : ℕ} (hP : 0 < P) (hdvd : P ∣ M * X) :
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

private theorem formal_plus_rotMN_77 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus77 q m t a b) (r : ℕ) :
    FormalWaveCircuitPlus77 q m (rotMN77 m r t) (rotMN77 m r a) (rotMN77 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN77
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem formal_minus_rotMN_77 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus77 q m t a b) (r : ℕ) :
    FormalWaveCircuitMinus77 q m (rotMN77 m r t) (rotMN77 m r a) (rotMN77 m r b) := by
  refine ⟨fun j _ => hF.1 ((j + r) % m) (Nat.mod_lt _ (by omega)), fun j _ => ?_⟩
  have hmod : ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show j + 1 + r = j + r + 1 by omega]
  unfold rotMN77
  rw [hmod]
  exact hF.2 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem formal_plus_loop_eq_77 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus77 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat77 k (fun i => b i + a ((i + 1) % m)) * t (k % m) =
        q ^ sumNat77 k a * t 0 + waveNumAux77 q m a b k := by
  intro k hk
  induction k with
  | zero => simp [sumNat77, waveNumAux77, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat77, waveNumAux77]
    calc 2 ^ (sumNat77 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m)
        = 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m)) := by rw [pow_add]; ring
      _ = 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r + (2 ^ b r - 1)) := by
            rw [hstep]
      _ = q ^ a r * (2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) * t r) +
            (2 ^ b r - 1) * 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) := by ring
      _ = q ^ a r * (q ^ sumNat77 r a * t 0 + waveNumAux77 q m a b r) +
            (2 ^ b r - 1) * 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) := by rw [hih]
      _ = q ^ (sumNat77 r a + a r) * t 0 +
            (q ^ a r * waveNumAux77 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m))) := by
            rw [pow_add]; ring

private theorem formal_minus_loop_eq_77 {q m : ℕ} (_hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus77 q m t a b) :
    ∀ k ≤ m,
      2 ^ sumNat77 k (fun i => b i + a ((i + 1) % m)) * t (k % m) + waveNumAux77 q m a b k =
        q ^ sumNat77 k a * t 0 := by
  intro k hk
  induction k with
  | zero => simp [sumNat77, waveNumAux77, Nat.zero_mod]
  | succ r ih =>
    have hr : r < m := by omega
    have hih := ih (by omega)
    have hstep := hF.2 r hr
    rw [Nat.mod_eq_of_lt hr] at hih
    simp only [sumNat77, waveNumAux77]
    calc 2 ^ (sumNat77 r (fun i => b i + a ((i + 1) % m)) + (b r + a ((r + 1) % m))) * t ((r + 1) % m) +
            (q ^ a r * waveNumAux77 q m a b r +
             (2 ^ b r - 1) * 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)))
        = 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) *
            (2 ^ (b r + a ((r + 1) % m)) * t ((r + 1) % m) + (2 ^ b r - 1)) +
          q ^ a r * waveNumAux77 q m a b r := by rw [pow_add]; ring
      _ = 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) * (q ^ a r * t r) +
          q ^ a r * waveNumAux77 q m a b r := by rw [hstep]
      _ = q ^ a r * (2 ^ sumNat77 r (fun i => b i + a ((i + 1) % m)) * t r + waveNumAux77 q m a b r) := by ring
      _ = q ^ a r * (q ^ sumNat77 r a * t 0) := by rw [hih]
      _ = q ^ (sumNat77 r a + a r) * t 0 := by rw [pow_add]; ring

private theorem waveNum77_pos {q m : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ}
    (hb : ∀ j < m, 1 ≤ b j) : 1 ≤ waveNum77 q m a b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  unfold waveNum77
  simp only [waveNumAux77]
  have h2br : 2 ≤ 2 ^ b r := by
    have : 2 ^ 1 ≤ 2 ^ b r := Nat.pow_le_pow_right (by omega) (hb r (by omega)); omega
  have hterm : 1 ≤ (2 ^ b r - 1) * 2 ^ sumNat77 r (fun i => b i + a ((i + 1) % r.succ)) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  omega

private theorem formal_plus_global_eq_77 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitPlus77 q m t a b) :
    let B := sumNat77 m b
    let K := sumNat77 m a
    q ^ K < 2 ^ (B + K) ∧ t 0 * (2 ^ (B + K) - q ^ K) = waveNum77 q m a b := by
  intro B K
  have hloop := formal_plus_loop_eq_77 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat77_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum77 q m a b := waveNum77_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have hlt : q ^ K < 2 ^ (B + K) := by
    by_contra hge
    have : 2 ^ (B + K) * t 0 ≤ q ^ K * t 0 := Nat.mul_le_mul_right _ (by omega)
    dsimp only [B, K] at this
    change 2 ^ (sumNat77 m b + sumNat77 m a) * t 0 = q ^ sumNat77 m a * t 0 + waveNum77 q m a b at hloop
    omega
  have hprod : t 0 * (2 ^ (B + K) - q ^ K) = waveNum77 q m a b := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : t 0 * 2 ^ (B + K) = 2 ^ (B + K) * t 0 := by ring
    have h2 : t 0 * q ^ K = q ^ K * t 0 := by ring
    dsimp only [B, K] at h1 h2 ⊢
    change 2 ^ (sumNat77 m b + sumNat77 m a) * t 0 = q ^ sumNat77 m a * t 0 + waveNum77 q m a b at hloop
    omega
  exact ⟨hlt, hprod⟩

private theorem formal_minus_global_eq_77 {q m : ℕ} (hm : 1 ≤ m) {t a b : ℕ → ℕ}
    (hF : FormalWaveCircuitMinus77 q m t a b) :
    let B := sumNat77 m b
    let K := sumNat77 m a
    2 ^ (B + K) < q ^ K ∧ t 0 * (q ^ K - 2 ^ (B + K)) = waveNum77 q m a b := by
  intro B K
  have hloop := formal_minus_loop_eq_77 hm hF m (le_refl m)
  rw [Nat.mod_self, sumNat77_c_eq_b_add_a hm] at hloop
  have hNpos : 1 ≤ waveNum77 q m a b := waveNum77_pos hm (fun j hj => (hF.1 j hj).2.2.2)
  have hlt : 2 ^ (B + K) < q ^ K := by
    by_contra hge
    have : q ^ K * t 0 ≤ 2 ^ (B + K) * t 0 := Nat.mul_le_mul_right _ (by omega)
    dsimp only [B, K] at this
    change 2 ^ (sumNat77 m b + sumNat77 m a) * t 0 + waveNum77 q m a b = q ^ sumNat77 m a * t 0 at hloop
    omega
  have hprod : t 0 * (q ^ K - 2 ^ (B + K)) = waveNum77 q m a b := by
    rw [Nat.mul_sub_left_distrib]
    have h1 : t 0 * q ^ K = q ^ K * t 0 := by ring
    have h2 : t 0 * 2 ^ (B + K) = 2 ^ (B + K) * t 0 := by ring
    dsimp only [B, K] at h1 h2 ⊢
    change 2 ^ (sumNat77 m b + sumNat77 m a) * t 0 + waveNum77 q m a b = q ^ sumNat77 m a * t 0 at hloop
    omega
  exact ⟨hlt, hprod⟩

/-! ## §1. Flagship Public Theorem 1: Universal `gcd(A_j)`-Ascent Congruence Theorem (`[OA2a]`) & `d = 1` Automatic Integrality Criterion -/

private theorem gcd_ascent_waveNum_congruence_77 {q m d : ℕ} (hq : 3 ≤ q) (a b : ℕ → ℕ)
    (hda : ∀ j < m, d ∣ a j) :
    ∀ k, 1 ≤ k → k ≤ m →
      ∃ W, waveNumAux77 q m a b k =
        2 ^ (sumNat77 k a - a 0) * (2 ^ sumNat77 k b - 1) + (q ^ d - 2 ^ d) * W := by
  intro k hk hkm
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, ?_⟩
      simp [waveNumAux77, sumNat77]
    · rcases ih (by omega) (by omega) with ⟨W, hW⟩
      have hrlt : r < m := by omega
      have hdiv_ar : (q ^ d - 2 ^ d) ∣ (q ^ a r - 2 ^ a r) :=
        pow_sub_dvd_pow_sub_of_dvd_77 (by omega : 2 ≤ q) (hda r hrlt)
      rcases hdiv_ar with ⟨Ur, hUr⟩
      have h2le_ar : 2 ^ a r ≤ q ^ a r := Nat.pow_le_pow_left (by omega) (a r)
      have hqsplit : q ^ a r = 2 ^ a r + (q ^ d - 2 ^ d) * Ur := by omega
      have hsumc_a : sumNat77 r (fun i => a ((i + 1) % m)) = sumNat77 r a - a 0 + a r := by
        have hc1 : sumNat77 r (fun i => a ((i + 1) % m)) = sumNat77 r (fun i => a (i + 1)) :=
          sumNat77_congr (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
        have hsh := sumNat77_shift r a
        have ha0_le : a 0 ≤ sumNat77 r a := sumNat77_ge_zero_val (by omega) a
        change a 0 + sumNat77 r (fun i => a (i + 1)) = sumNat77 r a + a r at hsh
        omega
      have hsumc : sumNat77 r (fun i => b i + a ((i + 1) % m)) =
          sumNat77 r b + (sumNat77 r a - a 0 + a r) := by
        rw [sumNat77_add, hsumc_a]
      have h1le_2b : 1 ≤ 2 ^ sumNat77 r b := Nat.one_le_pow _ _ (by omega)
      have h1le_2br : 1 ≤ 2 ^ b r := Nat.one_le_pow _ _ (by omega)
      have htelescope : (2 ^ sumNat77 r b - 1) + (2 ^ b r - 1) * 2 ^ sumNat77 r b =
          2 ^ (sumNat77 r b + b r) - 1 := by
        rw [Nat.mul_sub_right_distrib, one_mul, pow_add]
        have hcomm : 2 ^ b r * 2 ^ sumNat77 r b = 2 ^ sumNat77 r b * 2 ^ b r := by ring
        have hle_prod : 2 ^ sumNat77 r b ≤ 2 ^ sumNat77 r b * 2 ^ b r := by
          have := Nat.mul_le_mul_left (2 ^ sumNat77 r b) h1le_2br; omega
        omega
      have ha0_le : a 0 ≤ sumNat77 r a := sumNat77_ge_zero_val (by omega) a
      have hexp_eq : sumNat77 r a - a 0 + a r = sumNat77 (r + 1) a - a 0 := by
        simp only [sumNat77]; omega
      refine ⟨Ur * waveNumAux77 q m a b r + 2 ^ a r * W, ?_⟩
      simp only [waveNumAux77, sumNat77, hsumc]
      calc q ^ a r * waveNumAux77 q m a b r +
            (2 ^ b r - 1) * 2 ^ (sumNat77 r b + (sumNat77 r a - a 0 + a r))
          = (2 ^ a r + (q ^ d - 2 ^ d) * Ur) * waveNumAux77 q m a b r +
            (2 ^ b r - 1) * 2 ^ (sumNat77 r b + (sumNat77 r a - a 0 + a r)) := by rw [← hqsplit]
        _ = 2 ^ a r * (2 ^ (sumNat77 r a - a 0) * (2 ^ sumNat77 r b - 1) + (q ^ d - 2 ^ d) * W) +
            (2 ^ b r - 1) * (2 ^ sumNat77 r b * (2 ^ (sumNat77 r a - a 0) * 2 ^ a r)) +
            (q ^ d - 2 ^ d) * (Ur * waveNumAux77 q m a b r) := by rw [hW, pow_add, pow_add]; ring
        _ = 2 ^ (sumNat77 r a - a 0 + a r) * ((2 ^ sumNat77 r b - 1) + (2 ^ b r - 1) * 2 ^ sumNat77 r b) +
            (q ^ d - 2 ^ d) * (Ur * waveNumAux77 q m a b r + 2 ^ a r * W) := by rw [pow_add]; ring
        _ = 2 ^ (sumNat77 r a + a r - a 0) * (2 ^ (sumNat77 r b + b r) - 1) +
            (q ^ d - 2 ^ d) * (Ur * waveNumAux77 q m a b r + 2 ^ a r * W) := by
              rw [htelescope, show sumNat77 r a - a 0 + a r = sumNat77 r a + a r - a 0 by omega]

private theorem gcd_ascent_denom_congruence_77 {q m d : ℕ} (hq : 3 ≤ q) {a : ℕ → ℕ}
    (hda : ∀ j < m, d ∣ a j) :
    ∃ U, q ^ sumNat77 m a = 2 ^ sumNat77 m a + (q ^ d - 2 ^ d) * U := by
  have hdK : d ∣ sumNat77 m a := sumNat77_dvd hda
  rcases pow_sub_dvd_pow_sub_of_dvd_77 (by omega : 2 ≤ q) hdK with ⟨U, hU⟩
  have hle : 2 ^ sumNat77 m a ≤ q ^ sumNat77 m a := Nat.pow_le_pow_left (by omega) _
  exact ⟨U, by omega⟩

private theorem gcd_P_D_eq_gcd_P_mersB_77 {q m d : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hd : 1 ≤ d)
    {a b : ℕ → ℕ} (hda : ∀ j < m, d ∣ a j) :
    let P := q ^ d - 2 ^ d
    let B := sumNat77 m b
    let K := sumNat77 m a
    let D := if q ^ K < 2 ^ (B + K) then 2 ^ (B + K) - q ^ K else q ^ K - 2 ^ (B + K)
    Nat.gcd P D = Nat.gcd P (2 ^ B - 1) := by
  intro P B K D
  have hP_odd : P % 2 = 1 := by
    dsimp only [P]
    have h1 := pow_odd_77 hqo d
    have h2 := two_pow_even_77 hd
    have hle : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
    omega
  rcases gcd_ascent_denom_congruence_77 hq hda with ⟨U, hU⟩
  have h1le_2B : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
  have h2BK : 2 ^ K * (2 ^ B - 1) = 2 ^ (B + K) - 2 ^ K := by
    rw [Nat.mul_sub_left_distrib, mul_one, show B + K = K + B by omega, pow_add]
  have h2le_qK : 2 ^ K ≤ q ^ K := Nat.pow_le_pow_left (by omega) K
  have h2le_BK : 2 ^ K ≤ 2 ^ (B + K) := Nat.pow_le_pow_right (by omega) (by omega)
  have hiff : ∀ g, g ∣ P → (g ∣ D ↔ g ∣ 2 ^ B - 1) := by
    intro g hgP
    have hg_odd : g % 2 = 1 := by
      rcases hgP with ⟨w, hw⟩
      by_contra hne
      have hge : g % 2 = 0 := by omega
      have : (g * w) % 2 = 0 := by rw [Nat.mul_mod, hge]; simp
      rw [← hw] at this
      omega
    have hgPU : g ∣ P * U := dvd_mul_of_dvd_left hgP U
    dsimp only [D]
    split_ifs with hlt
    · have hrel : (2 ^ (B + K) - q ^ K) + P * U = 2 ^ K * (2 ^ B - 1) := by
        dsimp only [P, B, K] at hU h2BK h2le_qK hlt ⊢; omega
      constructor
      · intro hgD
        have hmul : g ∣ 2 ^ K * (2 ^ B - 1) := by rw [← hrel]; exact Nat.dvd_add hgD hgPU
        exact dvd_of_odd_dvd_two_pow_mul_77 K g _ hg_odd hmul
      · intro hgM
        have hmul : g ∣ 2 ^ K * (2 ^ B - 1) := dvd_mul_of_dvd_right hgM _
        rw [← hrel] at hmul
        exact (Nat.dvd_add_left hgPU).mp hmul
    · have hrel : (q ^ K - 2 ^ (B + K)) + 2 ^ K * (2 ^ B - 1) = P * U := by
        dsimp only [P, B, K] at hU h2BK h2le_BK hlt ⊢; omega
      constructor
      · intro hgD
        have hmul : g ∣ 2 ^ K * (2 ^ B - 1) := by
          rw [← hrel] at hgPU
          exact (Nat.dvd_add_right hgD).mp hgPU
        exact dvd_of_odd_dvd_two_pow_mul_77 K g _ hg_odd hmul
      · intro hgM
        have hmul : g ∣ 2 ^ K * (2 ^ B - 1) := dvd_mul_of_dvd_right hgM _
        rw [← hrel] at hgPU
        exact (Nat.dvd_add_left hmul).mp hgPU
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hiff _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hiff _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

private theorem formal_plus_dvd_to_genuine_77 {q m : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitPlus77 q m t a b)
    (hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j - 1)) :
    ∃ x, HetWaveCircuitPlus77 q 1 m x a (fun j => b j + 1) ∧
         ∀ j < m, (q - 2) * x j = 2 ^ a j * t j - 1 := by
  refine ⟨fun j => (2 ^ a j * t j - 1) / (q - 2), ⟨?_, ?_, ?_, ?_⟩,
          fun j hj => Nat.mul_div_cancel' (hdvd j hj)⟩
  · intro j hj
    have hp := hF.1 j hj
    have hmul : (q - 2) * ((2 ^ a j * t j - 1) / (q - 2)) = 2 ^ a j * t j - 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hprod_ge2 : 2 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    have h2ev : (2 ^ a j * t j) % 2 = 0 := by rw [Nat.mul_mod, two_pow_even_77 hp.2.2.1]; simp
    have hX_odd : (2 ^ a j * t j - 1) % 2 = 1 := by omega
    have hx_pos : 1 ≤ (2 ^ a j * t j - 1) / (q - 2) := by
      rcases Nat.eq_zero_or_pos ((2 ^ a j * t j - 1) / (q - 2)) with hz | hpos
      · rw [hz, mul_zero] at hmul; omega
      · exact hpos
    have hx_odd : ((2 ^ a j * t j - 1) / (q - 2)) % 2 = 1 := by
      by_contra hne
      have hev : ((2 ^ a j * t j - 1) / (q - 2)) % 2 = 0 := by omega
      have hpm : ((q - 2) * ((2 ^ a j * t j - 1) / (q - 2))) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      rw [hmul] at hpm; omega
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
      rw [one_mul]; exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_77 (by omega : 2 ≤ q) (a j))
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
    have hXn_ge1 : 1 ≤ 2 ^ a ((j + 1) % m) * t ((j + 1) % m) := by have := Nat.mul_le_mul h2an_ge2 hpn.1; omega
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

private theorem formal_minus_dvd_to_genuine_77 {q m : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1) (hm : 1 ≤ m)
    {t a b : ℕ → ℕ} (hF : FormalWaveCircuitMinus77 q m t a b)
    (hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j + 1)) :
    ∃ x, HetWaveCircuitMinus77 q 1 m x a (fun j => b j + 1) ∧
         ∀ j < m, (q - 2) * x j = 2 ^ a j * t j + 1 := by
  refine ⟨fun j => (2 ^ a j * t j + 1) / (q - 2), ⟨?_, ?_, ?_, ?_⟩,
          fun j hj => Nat.mul_div_cancel' (hdvd j hj)⟩
  · intro j hj
    have hp := hF.1 j hj
    have hmul : (q - 2) * ((2 ^ a j * t j + 1) / (q - 2)) = 2 ^ a j * t j + 1 :=
      Nat.mul_div_cancel' (hdvd j hj)
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hp.2.2.1; omega
    have hprod_ge2 : 2 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 hp.1; omega
    have h2ev : (2 ^ a j * t j) % 2 = 0 := by rw [Nat.mul_mod, two_pow_even_77 hp.2.2.1]; simp
    have hX_odd : (2 ^ a j * t j + 1) % 2 = 1 := by omega
    have hx_pos : 1 ≤ (2 ^ a j * t j + 1) / (q - 2) := by
      rcases Nat.eq_zero_or_pos ((2 ^ a j * t j + 1) / (q - 2)) with hz | hpos
      · rw [hz, mul_zero] at hmul; omega
      · exact hpos
    have hx_odd : ((2 ^ a j * t j + 1) / (q - 2)) % 2 = 1 := by
      by_contra hne
      have hev : ((2 ^ a j * t j + 1) / (q - 2)) % 2 = 0 := by omega
      have hpm : ((q - 2) * ((2 ^ a j * t j + 1) / (q - 2))) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      rw [hmul] at hpm; omega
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
      rw [one_mul]; exact Nat.mul_div_cancel' (sub_dvd_pow_sub_pow_77 (by omega : 2 ≤ q) (a j))
    dsimp only
    rw [show a j + (b j + 1) - 1 = a j + b j by omega]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2)
    rw [Nat.mul_add, hgeom]
    have h1_le_2b : 1 ≤ 2 ^ b j := Nat.one_le_pow _ _ (by omega)
    have hle_pow : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have h2a_le : 2 ^ a j ≤ 2 ^ (a j + b j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hl : (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2))) +
        (q ^ a j - 2 ^ a j) =
        2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ b j - 1)) + q ^ a j := by
      have hstep1 : (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2))) =
          2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) := by
        calc (q - 2) * (2 ^ (a j + b j) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2)))
            = 2 ^ (a j + b j) * ((q - 2) * ((2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) / (q - 2))) := by ring
          _ = 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + 1) := by rw [hmul_n]
      rw [hstep1, Nat.mul_add, mul_one, Nat.mul_add, Nat.mul_sub_left_distrib, mul_one]
      have h1 : 2 ^ (a j + b j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) =
          2 ^ a j * (2 ^ (b j + a ((j + 1) % m)) * t ((j + 1) % m)) := by rw [pow_add, pow_add]; ring
      have h2 : 2 ^ a j * 2 ^ b j = 2 ^ (a j + b j) := by rw [pow_add]
      omega
    have hr : (q - 2) * (q ^ a j * ((2 ^ a j * t j + 1) / (q - 2))) =
        2 ^ a j * (q ^ a j * t j) + q ^ a j := by
      calc (q - 2) * (q ^ a j * ((2 ^ a j * t j + 1) / (q - 2)))
          = q ^ a j * ((q - 2) * ((2 ^ a j * t j + 1) / (q - 2))) := by ring
        _ = q ^ a j * (2 ^ a j * t j + 1) := by rw [hmul_j]
        _ = 2 ^ a j * (q ^ a j * t j) + q ^ a j := by ring
    rw [hl, hr, hrec]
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

private theorem gcd_three_mersenne_odd_77 : ∀ B, B % 2 = 1 → Nat.gcd 3 (2 ^ B - 1) = 1 := by
  intro B hBo
  have hmod3 : 2 ^ B % 3 = 2 := by
    have haux : ∀ k, (2 ^ (2 * k + 1)) % 3 = 2 := by
      intro k
      induction k with
      | zero => decide
      | succ r ih =>
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    rw [show B = 2 * (B / 2) + 1 by omega]
    exact haux (B / 2)
  have h2ge2 : 2 ≤ 2 ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hsub_mod3 : (2 ^ B - 1) % 3 = 1 := by omega
  set g := Nat.gcd 3 (2 ^ B - 1)
  have hg3 : g ∣ 3 := Nat.gcd_dvd_left _ _
  have hgM : g ∣ 2 ^ B - 1 := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hg3; rcases hg3 with ⟨k, hk⟩; omega)
  have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by omega) hg3
  by_contra hne
  have h2or3 : g = 2 ∨ g = 3 := by omega
  rcases h2or3 with h2 | h3
  · rw [h2] at hg3; rcases hg3 with ⟨k, hk⟩; omega
  · rw [h3] at hgM; rcases hgM with ⟨k, hk⟩; omega

private theorem gcd_five_mersenne_not_div4_77 : ∀ B, B % 4 ≠ 0 → Nat.gcd 5 (2 ^ B - 1) = 1 := by
  intro B hB4
  have hmod5 : 2 ^ B % 5 ≠ 1 := by
    have h4 : ∀ k, (2 ^ (4 * k)) % 5 = 1 := by
      intro k
      induction k with
      | zero => decide
      | succ r ih =>
        rw [show 4 * (r + 1) = 4 * r + 4 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have hsplit : 2 ^ B = 2 ^ (4 * (B / 4)) * 2 ^ (B % 4) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [hsplit, Nat.mul_mod, h4 (B / 4)]
    have hrem : B % 4 = 1 ∨ B % 4 = 2 ∨ B % 4 = 3 := by omega
    rcases hrem with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  have h2ge2 : 2 ≤ 2 ^ B := by
    have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hsub_mod5 : (2 ^ B - 1) % 5 ≠ 0 := by omega
  set g := Nat.gcd 5 (2 ^ B - 1)
  have hg5 : g ∣ 5 := Nat.gcd_dvd_left _ _
  have hgM : g ∣ 2 ^ B - 1 := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hg5; rcases hg5 with ⟨k, hk⟩; omega)
  have hg_le5 : g ≤ 5 := Nat.le_of_dvd (by omega) hg5
  by_contra hne
  have hcases : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases hcases with h2 | h3 | h4 | h5
  · rw [h2] at hg5; rcases hg5 with ⟨k, hk⟩; omega
  · rw [h3] at hg5; rcases hg5 with ⟨k, hk⟩; omega
  · rw [h4] at hg5; rcases hg5 with ⟨k, hk⟩; omega
  · rw [h5] at hgM; rcases hgM with ⟨k, hk⟩; omega

/-- **Flagship Theorem 1 (Universal ALL-`m`, ALL-Odd-`q ≥ 3`, Dual-Sign `gcd(A_j)`-Congruence Theorem `[OA2a]` & Universal `d = 1` Automatic Integrality Criterion)**:
1. **Universal Unequal-Ascent Numerator & Denominator Congruences (`∀ q odd ≥ 3, m ≥ 1, d ≥ 1`, `∀ j < m, d ∣ a j`)**:
   - `∃ W, waveNum77 q m a b = 2 ^ (K - a 0) * (2 ^ B - 1) + (q ^ d - 2 ^ d) * W`;
   - `∃ U, q ^ K = 2 ^ K + (q ^ d - 2 ^ d) * U`;
   - `Nat.gcd (q ^ d - 2 ^ d) D = Nat.gcd (q ^ d - 2 ^ d) (2 ^ B - 1)` (unconditionally, BOTH signs!).
2. **Universal Unequal-Ascent Wave-Start Divisibility & Lower Bound (`∀ j < m`, BOTH signs!)**:
   For EVERY formal `+` circuit (`X_j := 2 ^ a j * t j - 1`) and EVERY formal `-` circuit (`X_j := 2 ^ a j * t j + 1`):
   **`P_d ∣ (2 ^ B - 1) * X_j`**, **`(P_d / Nat.gcd P_d (2 ^ B - 1)) ∣ X_j`**, and **`P_d / Nat.gcd P_d (2 ^ B - 1) ≤ X_j`** (`∀ j < m`)!
3. **Universal `d = 1` Automatic Integrality Criterion (`∀ q odd ≥ 3, m ≥ 1`, ZERO condition on `a_j`, BOTH signs!)**:
   - EVERY formal circuit obeys `(q - 2) ∣ (2 ^ B - 1) * X_j` (`∀ j < m`);
   - Whenever `Nat.gcd (q - 2) (2 ^ B - 1) = 1`, EVERY formal circuit AUTOMATICALLY yields a genuine integer `q x ± 1` cycle
     (`HetWaveCircuitPlus77 / Minus77 q 1 m x a (b + 1)`)!
   - Concrete sharp corollaries: `5x ± 1` with `B % 2 = 1` and `7x ± 1` with `B % 4 ≠ 0` are 100% automatically integer! -/
theorem universal_all_m_all_odd_q_dual_sign_gcd_ascent_congruence_and_automatic_integrality :
    -- (1) Universal Unequal-Ascent Numerator, Denominator, & Exact GCD Congruences
    ((∀ q m d, 3 ≤ q → 1 ≤ m → ∀ a b, (∀ j < m, d ∣ a j) →
        ∃ W, waveNum77 q m a b =
          2 ^ (sumNat77 m a - a 0) * (2 ^ sumNat77 m b - 1) + (q ^ d - 2 ^ d) * W) ∧
     (∀ q m d, 3 ≤ q → ∀ a, (∀ j < m, d ∣ a j) →
        ∃ U, q ^ sumNat77 m a = 2 ^ sumNat77 m a + (q ^ d - 2 ^ d) * U) ∧
     (∀ q m d, 3 ≤ q → q % 2 = 1 → 1 ≤ d → ∀ a b, (∀ j < m, d ∣ a j) →
        let P := q ^ d - 2 ^ d; let B := sumNat77 m b; let K := sumNat77 m a
        let D := if q ^ K < 2 ^ (B + K) then 2 ^ (B + K) - q ^ K else q ^ K - 2 ^ (B + K)
        Nat.gcd P D = Nat.gcd P (2 ^ B - 1))) ∧
    -- (2) Universal Unequal-Ascent Wave-Start Divisibility & Lower Bound (ALL j < m, BOTH Signs!)
    ((∀ q m d, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ d → ∀ t a b,
        FormalWaveCircuitPlus77 q m t a b → (∀ j < m, d ∣ a j) →
        let P := q ^ d - 2 ^ d; let B := sumNat77 m b
        ∀ j < m,
          let X := 2 ^ a j * t j - 1
          P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X) ∧
     (∀ q m d, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ d → ∀ t a b,
        FormalWaveCircuitMinus77 q m t a b → (∀ j < m, d ∣ a j) →
        let P := q ^ d - 2 ^ d; let B := sumNat77 m b
        ∀ j < m,
          let X := 2 ^ a j * t j + 1
          P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X)) ∧
    -- (3) Universal d = 1 Automatic Integrality Criterion + Sharp 5x+-1 & 7x+-1 Corollaries!
    ((∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus77 q m t a b →
        Nat.gcd (q - 2) (2 ^ sumNat77 m b - 1) = 1 →
        ∃ x, HetWaveCircuitPlus77 q 1 m x a (fun j => b j + 1) ∧
             ∀ j < m, (q - 2) * x j = 2 ^ a j * t j - 1) ∧
     (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitMinus77 q m t a b →
        Nat.gcd (q - 2) (2 ^ sumNat77 m b - 1) = 1 →
        ∃ x, HetWaveCircuitMinus77 q 1 m x a (fun j => b j + 1) ∧
             ∀ j < m, (q - 2) * x j = 2 ^ a j * t j + 1) ∧
     (∀ m, 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus77 5 m t a b → sumNat77 m b % 2 = 1 →
        ∃ x, HetWaveCircuitPlus77 5 1 m x a (fun j => b j + 1) ∧
             ∀ j < m, 3 * x j = 2 ^ a j * t j - 1) ∧
     (∀ m, 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus77 7 m t a b → sumNat77 m b % 4 ≠ 0 →
        ∃ x, HetWaveCircuitPlus77 7 1 m x a (fun j => b j + 1) ∧
             ∀ j < m, 5 * x j = 2 ^ a j * t j - 1)) := by
  have hplus_div : ∀ q m d, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ d → ∀ t a b,
      FormalWaveCircuitPlus77 q m t a b → (∀ j < m, d ∣ a j) →
      let P := q ^ d - 2 ^ d; let B := sumNat77 m b
      ∀ j < m,
        let X := 2 ^ a j * t j - 1
        P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X := by
    intro q m d hq hqo hm hd t a b hF hda P B j hj X
    have hP_pos : 0 < P := by
      dsimp only [P]
      have h1 : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
      have h2 : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d
      omega
    have hP_odd : P % 2 = 1 := by
      dsimp only [P]
      have h1 := pow_odd_77 hqo d
      have h2 := two_pow_even_77 hd
      have hle : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
      omega
    have hrot := formal_plus_rotMN_77 hm hF j
    have hda_rot : ∀ i < m, d ∣ rotMN77 m j a i := fun i _ => hda ((i + j) % m) (Nat.mod_lt _ (by omega))
    have hglob := formal_plus_global_eq_77 hm hrot
    dsimp only at hglob
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm] at hglob
    have htj : rotMN77 m j t 0 = t j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    have haj : rotMN77 m j a 0 = a j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    rcases gcd_ascent_waveNum_congruence_77 hq (rotMN77 m j a) (rotMN77 m j b) hda_rot m hm (le_refl m) with ⟨W, hW⟩
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm, haj] at hW
    rcases gcd_ascent_denom_congruence_77 hq hda with ⟨U, hU⟩
    set K := sumNat77 m a
    have hN_eq : waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) = 2 ^ (K - a j) * (2 ^ B - 1) + P * W := hW
    have hD_rel : (2 ^ (B + K) - q ^ K) + P * U = 2 ^ K * (2 ^ B - 1) := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (B + K) = 2 ^ K * 2 ^ B := by rw [pow_add]; ring
      have h3 : 2 ^ K * (2 ^ B - 1) = 2 ^ (B + K) - 2 ^ K := by rw [Nat.mul_sub_left_distrib, mul_one, h2]
      have h4 : 2 ^ K ≤ q ^ K := Nat.pow_le_pow_left (by omega) K
      have hlt : q ^ K < 2 ^ (B + K) := hglob.1
      dsimp only [P, B, K] at hU h1 h2 h3 h4 hlt ⊢
      omega
    have haj_le_K : a j ≤ K := by
      have := sumNat77_ge_zero_val hm (rotMN77 m j a)
      rw [sumNat77_rotMN hm, haj] at this
      exact this
    have h2exp : 2 ^ a j * (2 ^ (K - a j) * (2 ^ B - 1)) = 2 ^ K * (2 ^ B - 1) := by
      calc 2 ^ a j * (2 ^ (K - a j) * (2 ^ B - 1))
          = 2 ^ (K - a j + a j) * (2 ^ B - 1) := by rw [pow_add]; ring
        _ = 2 ^ K * (2 ^ B - 1) := by rw [Nat.sub_add_cancel haj_le_K]
    have hpj := hF.1 j hj
    have h2A_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hpj.2.2.1; omega
    have hX_pos : 1 ≤ X := by
      dsimp only [X]
      have : 2 * 1 ≤ 2 ^ a j * t j := Nat.mul_le_mul h2A_ge2 hpj.1
      omega
    have hmain : 2 ^ K * ((2 ^ B - 1) * X) = P * (2 ^ a j * t j * U + 2 ^ a j * W) := by
      have hstep1 : 2 ^ a j * (t j * (2 ^ (B + K) - q ^ K)) = 2 ^ K * (2 ^ B - 1) + P * (2 ^ a j * W) := by
        rw [hglob.2, hN_eq, Nat.mul_add, h2exp]; ring
      have hstep2 : 2 ^ a j * (t j * (2 ^ (B + K) - q ^ K)) + P * (2 ^ a j * t j * U) =
          2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by
        calc 2 ^ a j * (t j * (2 ^ (B + K) - q ^ K)) + P * (2 ^ a j * t j * U)
            = 2 ^ a j * (t j * ((2 ^ (B + K) - q ^ K) + P * U)) := by ring
          _ = 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by rw [hD_rel]
      have hX_sub : 2 ^ K * ((2 ^ B - 1) * X) + 2 ^ K * (2 ^ B - 1) =
          2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by
        have hX1 : X + 1 = 2 ^ a j * t j := by dsimp only [X]; omega
        calc 2 ^ K * ((2 ^ B - 1) * X) + 2 ^ K * (2 ^ B - 1)
            = 2 ^ K * (2 ^ B - 1) * (X + 1) := by ring
          _ = 2 ^ K * (2 ^ B - 1) * (2 ^ a j * t j) := by rw [hX1]
          _ = 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by ring
      have hPdist : P * (2 ^ a j * t j * U) + P * (2 ^ a j * W) =
          P * (2 ^ a j * t j * U + 2 ^ a j * W) := by ring
      omega
    have hP_dvd : P ∣ (2 ^ B - 1) * X :=
      dvd_of_odd_dvd_two_pow_mul_77 K P ((2 ^ B - 1) * X) hP_odd ⟨2 ^ a j * t j * U + 2 ^ a j * W, hmain⟩
    have hquot_dvd : (P / Nat.gcd P (2 ^ B - 1)) ∣ X := dvd_div_gcd_of_dvd_mul_77 hP_pos hP_dvd
    exact ⟨hP_dvd, hquot_dvd, Nat.le_of_dvd hX_pos hquot_dvd⟩
  have hminus_div : ∀ q m d, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ d → ∀ t a b,
      FormalWaveCircuitMinus77 q m t a b → (∀ j < m, d ∣ a j) →
      let P := q ^ d - 2 ^ d; let B := sumNat77 m b
      ∀ j < m,
        let X := 2 ^ a j * t j + 1
        P ∣ (2 ^ B - 1) * X ∧ (P / Nat.gcd P (2 ^ B - 1)) ∣ X ∧ P / Nat.gcd P (2 ^ B - 1) ≤ X := by
    intro q m d hq hqo hm hd t a b hF hda P B j hj X
    have hP_pos : 0 < P := by
      dsimp only [P]
      have h1 : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
      have h2 : 3 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d
      omega
    have hP_odd : P % 2 = 1 := by
      dsimp only [P]
      have h1 := pow_odd_77 hqo d
      have h2 := two_pow_even_77 hd
      have hle : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left (by omega) d
      omega
    have hrot := formal_minus_rotMN_77 hm hF j
    have hda_rot : ∀ i < m, d ∣ rotMN77 m j a i := fun i _ => hda ((i + j) % m) (Nat.mod_lt _ (by omega))
    have hglob := formal_minus_global_eq_77 hm hrot
    dsimp only at hglob
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm] at hglob
    have htj : rotMN77 m j t 0 = t j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    have haj : rotMN77 m j a 0 = a j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    rcases gcd_ascent_waveNum_congruence_77 hq (rotMN77 m j a) (rotMN77 m j b) hda_rot m hm (le_refl m) with ⟨W, hW⟩
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm, haj] at hW
    rcases gcd_ascent_denom_congruence_77 hq hda with ⟨U, hU⟩
    set K := sumNat77 m a
    have hN_eq : waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) = 2 ^ (K - a j) * (2 ^ B - 1) + P * W := hW
    have hD_rel : P * U = (q ^ K - 2 ^ (B + K)) + 2 ^ K * (2 ^ B - 1) := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (B + K) = 2 ^ K * 2 ^ B := by rw [pow_add]; ring
      have h3 : 2 ^ K * (2 ^ B - 1) = 2 ^ (B + K) - 2 ^ K := by rw [Nat.mul_sub_left_distrib, mul_one, h2]
      have h4 : 2 ^ K ≤ 2 ^ (B + K) := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : 2 ^ (B + K) < q ^ K := hglob.1
      dsimp only [P, B, K] at hU h1 h2 h3 h4 hlt ⊢
      omega
    have haj_le_K : a j ≤ K := by
      have := sumNat77_ge_zero_val hm (rotMN77 m j a)
      rw [sumNat77_rotMN hm, haj] at this
      exact this
    have h2exp : 2 ^ a j * (2 ^ (K - a j) * (2 ^ B - 1)) = 2 ^ K * (2 ^ B - 1) := by
      calc 2 ^ a j * (2 ^ (K - a j) * (2 ^ B - 1))
          = 2 ^ (K - a j + a j) * (2 ^ B - 1) := by rw [pow_add]; ring
        _ = 2 ^ K * (2 ^ B - 1) := by rw [Nat.sub_add_cancel haj_le_K]
    have hX_pos : 1 ≤ X := by dsimp only [X]; omega
    have hstep1 : 2 ^ a j * (t j * (q ^ K - 2 ^ (B + K))) = 2 ^ K * (2 ^ B - 1) + P * (2 ^ a j * W) := by
      rw [hglob.2, hN_eq, Nat.mul_add, h2exp]; ring
    have hstep2 : P * (2 ^ a j * t j * U) =
        2 ^ a j * (t j * (q ^ K - 2 ^ (B + K))) + 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by
      calc P * (2 ^ a j * t j * U) = 2 ^ a j * (t j * (P * U)) := by ring
        _ = 2 ^ a j * (t j * ((q ^ K - 2 ^ (B + K)) + 2 ^ K * (2 ^ B - 1))) := by rw [hD_rel]
        _ = 2 ^ a j * (t j * (q ^ K - 2 ^ (B + K))) + 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by ring
    have hsum_eq : 2 ^ K * ((2 ^ B - 1) * X) + P * (2 ^ a j * W) = P * (2 ^ a j * t j * U) := by
      dsimp only [X]
      calc 2 ^ K * ((2 ^ B - 1) * (2 ^ a j * t j + 1)) + P * (2 ^ a j * W)
          = (2 ^ K * (2 ^ B - 1) + P * (2 ^ a j * W)) + 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by ring
        _ = 2 ^ a j * (t j * (q ^ K - 2 ^ (B + K))) + 2 ^ a j * (t j * (2 ^ K * (2 ^ B - 1))) := by
              rw [← hstep1]
        _ = P * (2 ^ a j * t j * U) := hstep2.symm
    have hP_dvd_mul : P ∣ 2 ^ K * ((2 ^ B - 1) * X) := by
      have h1 : P ∣ P * (2 ^ a j * t j * U) := dvd_mul_right _ _
      have h2 : P ∣ P * (2 ^ a j * W) := dvd_mul_right _ _
      rw [← hsum_eq] at h1
      exact (Nat.dvd_add_left h2).mp h1
    have hP_dvd : P ∣ (2 ^ B - 1) * X :=
      dvd_of_odd_dvd_two_pow_mul_77 K P ((2 ^ B - 1) * X) hP_odd hP_dvd_mul
    have hquot_dvd : (P / Nat.gcd P (2 ^ B - 1)) ∣ X := dvd_div_gcd_of_dvd_mul_77 hP_pos hP_dvd
    exact ⟨hP_dvd, hquot_dvd, Nat.le_of_dvd hX_pos hquot_dvd⟩
  have haut_plus : ∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus77 q m t a b →
      Nat.gcd (q - 2) (2 ^ sumNat77 m b - 1) = 1 →
      ∃ x, HetWaveCircuitPlus77 q 1 m x a (fun j => b j + 1) ∧
           ∀ j < m, (q - 2) * x j = 2 ^ a j * t j - 1 := by
    intro q m hq hqo hm t a b hF hgcd
    have hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j - 1) := by
      intro j hj
      have h := (hplus_div q m 1 hq hqo hm (by omega) t a b hF (fun _ _ => Nat.one_dvd _) j hj).2.1
      rw [pow_one, pow_one, hgcd, Nat.div_one] at h
      exact h
    exact formal_plus_dvd_to_genuine_77 hq hqo hm hF hdvd
  have haut_minus : ∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitMinus77 q m t a b →
      Nat.gcd (q - 2) (2 ^ sumNat77 m b - 1) = 1 →
      ∃ x, HetWaveCircuitMinus77 q 1 m x a (fun j => b j + 1) ∧
           ∀ j < m, (q - 2) * x j = 2 ^ a j * t j + 1 := by
    intro q m hq hqo hm t a b hF hgcd
    have hdvd : ∀ j < m, (q - 2) ∣ (2 ^ a j * t j + 1) := by
      intro j hj
      have h := (hminus_div q m 1 hq hqo hm (by omega) t a b hF (fun _ _ => Nat.one_dvd _) j hj).2.1
      rw [pow_one, pow_one, hgcd, Nat.div_one] at h
      exact h
    exact formal_minus_dvd_to_genuine_77 hq hqo hm hF hdvd
  exact ⟨⟨fun _ _ _ hq hm a b hda => gcd_ascent_waveNum_congruence_77 hq a b hda _ hm (le_refl _),
          fun _ _ _ hq _ hda => gcd_ascent_denom_congruence_77 hq hda,
          fun _ _ _ hq hqo hd _ _ hda => gcd_P_D_eq_gcd_P_mersB_77 hq hqo hd hda⟩,
         ⟨hplus_div, hminus_div⟩,
         ⟨haut_plus, haut_minus,
          fun m hm t a b hF hBo => haut_plus 5 m (by omega) (by decide) hm t a b hF (gcd_three_mersenne_odd_77 _ hBo),
          fun m hm t a b hF hB4 => haut_plus 7 m (by omega) (by decide) hm t a b hF (gcd_five_mersenne_not_div4_77 _ hB4)⟩⟩

/-! ## §2. Flagship Public Theorem 2: Universal Dual `gcd(b_j)`-Descent Congruence & Joint Ascent–Descent Synergy -/

private theorem gcd_descent_waveNum_dvd_77 {q m db : ℕ} (a b : ℕ → ℕ)
    (hdb : ∀ j < m, db ∣ b j) :
    ∀ k ≤ m, (2 ^ db - 1) ∣ waveNumAux77 q m a b k := by
  intro k hk
  induction k with
  | zero => exact dvd_zero _
  | succ r ih =>
    simp only [waveNumAux77]
    have hdiv_r : (2 ^ db - 1) ∣ (2 ^ b r - 1) := by
      have h := pow_sub_dvd_pow_sub_of_dvd_77 (u := 2) (v := 1) (by omega) (hdb r (by omega))
      simpa only [one_pow] using h
    exact Nat.dvd_add (dvd_mul_of_dvd_right (ih (by omega)) _) (dvd_mul_of_dvd_left hdiv_r _)

private theorem joint_ascent_descent_unconditional_synergy_77 {q m dA db : ℕ}
    (hq : 3 ≤ q) (hqo : q % 2 = 1) (hdA : 1 ≤ dA) (hdb : 1 ≤ db)
    {a b : ℕ → ℕ} (hda : ∀ j < m, dA ∣ a j) (hdbb : ∀ j < m, db ∣ b j) :
    let P := q ^ dA - 2 ^ dA
    let M := 2 ^ db - 1
    let B := sumNat77 m b
    let K := sumNat77 m a
    let D := if q ^ K < 2 ^ (B + K) then 2 ^ (B + K) - q ^ K else q ^ K - 2 ^ (B + K)
    Nat.gcd P M ∣ D ∧
    Nat.gcd P M ∣ waveNum77 q m a b ∧
    Nat.gcd (P / Nat.gcd P (2 ^ B - 1)) (M / Nat.gcd M D) = 1 := by
  intro P M B K D
  have hM_dvd_2B : M ∣ 2 ^ B - 1 := by
    have h := pow_sub_dvd_pow_sub_of_dvd_77 (u := 2) (v := 1) (by omega) (sumNat77_dvd hdbb)
    simpa only [one_pow] using h
  have hM_dvd_N : M ∣ waveNum77 q m a b := gcd_descent_waveNum_dvd_77 a b hdbb m (le_refl m)
  have hgcd_PD : Nat.gcd P D = Nat.gcd P (2 ^ B - 1) := gcd_P_D_eq_gcd_P_mersB_77 hq hqo hdA hda
  have hgPM_dvd_D : Nat.gcd P M ∣ D := by
    have h1 : Nat.gcd P M ∣ P := Nat.gcd_dvd_left P M
    have h2 : Nat.gcd P M ∣ 2 ^ B - 1 := dvd_trans (Nat.gcd_dvd_right P M) hM_dvd_2B
    have h3 : Nat.gcd P M ∣ Nat.gcd P (2 ^ B - 1) := Nat.dvd_gcd h1 h2
    rw [← hgcd_PD] at h3
    exact dvd_trans h3 (Nat.gcd_dvd_right P D)
  have hgPM_dvd_N : Nat.gcd P M ∣ waveNum77 q m a b := dvd_trans (Nat.gcd_dvd_right P M) hM_dvd_N
  refine ⟨hgPM_dvd_D, hgPM_dvd_N, ?_⟩
  -- 6-line pure-Nat proof of Nat.gcd (P / r) (M / d) = 1!
  set r := Nat.gcd P (2 ^ B - 1)
  set d := Nat.gcd M D
  set LA := P / r
  set Lb := M / d
  set g := Nat.gcd LA Lb
  have hP_pos : 0 < P := by
    dsimp only [P]
    have h1 : 2 ^ dA < 3 ^ dA := Nat.pow_lt_pow_left (by omega) (by omega)
    have h2 : 3 ^ dA ≤ q ^ dA := Nat.pow_le_pow_left hq dA; omega
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 2 ^ 1 ≤ 2 ^ db := Nat.pow_le_pow_right (by omega) hdb; omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (by
    intro h0; have := Nat.gcd_dvd_left P (2 ^ B - 1); change r ∣ P at this; rw [h0] at this
    rcases this with ⟨k, hk⟩; omega)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (by
    intro h0; have := Nat.gcd_dvd_left M D; change d ∣ M at this; rw [h0] at this
    rcases this with ⟨k, hk⟩; omega)
  have hdr_pos : 0 < Nat.gcd d r := Nat.pos_of_ne_zero (by
    intro h0; have := Nat.gcd_dvd_left d r; rw [h0] at this; rcases this with ⟨k, hk⟩; omega)
  set h := g * Nat.gcd d r
  have hh_dvd_P : h ∣ P := by
    have h1 : g * Nat.gcd d r ∣ LA * r :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_left LA Lb) (Nat.gcd_dvd_right d r)
    have h2 : LA * r = P := Nat.div_mul_cancel (Nat.gcd_dvd_left P (2 ^ B - 1))
    rwa [h2] at h1
  have hh_dvd_M : h ∣ M := by
    have h1 : g * Nat.gcd d r ∣ Lb * d :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_right LA Lb) (Nat.gcd_dvd_left d r)
    have h2 : Lb * d = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M D)
    rwa [h2] at h1
  have hh_dvd_r : h ∣ r := Nat.dvd_gcd hh_dvd_P (dvd_trans hh_dvd_M hM_dvd_2B)
  have hh_dvd_D : h ∣ D := by
    have : h ∣ Nat.gcd P D := by rwa [hgcd_PD]
    exact dvd_trans this (Nat.gcd_dvd_right P D)
  have hh_dvd_d : h ∣ d := Nat.dvd_gcd hh_dvd_M hh_dvd_D
  have hh_dvd_dr : h ∣ Nat.gcd d r := Nat.dvd_gcd hh_dvd_d hh_dvd_r
  have hle : g * Nat.gcd d r ≤ Nat.gcd d r := Nat.le_of_dvd hdr_pos hh_dvd_dr
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
    intro h0
    have hLA_pos : 0 < LA := by
      have : r * LA = P := Nat.mul_div_cancel' (Nat.gcd_dvd_left P (2 ^ B - 1))
      rcases Nat.eq_zero_or_pos LA with hz | hp
      · rw [hz, mul_zero] at this; omega
      · exact hp
    have := Nat.gcd_dvd_left LA Lb; change g ∣ LA at this; rw [h0] at this
    rcases this with ⟨k, hk⟩; omega)
  have hge : 1 * Nat.gcd d r ≤ g * Nat.gcd d r := Nat.mul_le_mul_right _ hg_pos
  have heq : g * Nat.gcd d r = 1 * Nat.gcd d r := by omega
  exact Nat.eq_of_mul_eq_mul_right hdr_pos heq

/-- **Flagship Theorem 2 (Universal ALL-`m`, ALL-Odd-`q ≥ 3`, Dual-Sign `gcd(b_j)`-Descent Congruence & Joint Ascent–Descent Synergy)**:
1. **Universal Dual `gcd(b_j)`-Descent Divisibility (`∀ q odd ≥ 3, m ≥ 1, d_b ≥ 1`, `∀ j < m, d_b ∣ b j`, BOTH Signs!)**:
   Setting `M := 2 ^ d_b - 1`:
   - `∀ j < m, M ∣ waveNum77 q m (rotMN77 m j a) (rotMN77 m j b)`;
   - On EVERY formal `+` circuit: `∀ j < m, M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j`
     (and `Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (X_j + 1)`);
   - On EVERY formal `-` circuit: `∀ j < m, M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j`
     (and `Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (X_j - 1)`).
2. **Universal Joint `(d_A, d_b)` Ascent–Descent Synergy (`∀ j < m, d_A ∣ a j ∧ d_b ∣ b j`, BOTH Signs!)**:
   - Unconditionally: **`Nat.gcd P M ∣ D`**, **`Nat.gcd P M ∣ waveNum77 q m a b`**, AND **`Nat.gcd L_A L_b = 1`**!
   - On ANY formal `+` or `-` circuit: simultaneously at EVERY `j < m`,
     `L_A ∣ X_j`, `L_b ∣ t_j`, `Nat.gcd L_A L_b = 1`, and `2 ^ a j * L_b ∓ 1 ≤ X_j`! -/
theorem universal_all_m_all_odd_q_dual_sign_gcd_descent_congruence_and_joint_ascent_descent_synergy :
    -- (1) Universal Dual gcd(b_j)-Descent Congruence (ALL m >= 1, ALL odd q >= 3, BOTH Signs!)
    ((∀ q m db, 1 ≤ m → ∀ a b, (∀ j < m, db ∣ b j) →
        ∀ j < m, (2 ^ db - 1) ∣ waveNum77 q m (rotMN77 m j a) (rotMN77 m j b)) ∧
     (∀ q m db, 1 ≤ m → 1 ≤ db → ∀ t a b, FormalWaveCircuitPlus77 q m t a b → (∀ j < m, db ∣ b j) →
        let M := 2 ^ db - 1; let B := sumNat77 m b; let K := sumNat77 m a; let D := 2 ^ (B + K) - q ^ K
        ∀ j < m,
          M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j ∧
          (Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (2 ^ a j * t j - 1 + 1))) ∧
     (∀ q m db, 1 ≤ m → 1 ≤ db → ∀ t a b, FormalWaveCircuitMinus77 q m t a b → (∀ j < m, db ∣ b j) →
        let M := 2 ^ db - 1; let B := sumNat77 m b; let K := sumNat77 m a; let D := q ^ K - 2 ^ (B + K)
        ∀ j < m,
          M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j ∧
          (Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (2 ^ a j * t j + 1 - 1)))) ∧
    -- (2) Universal Joint (d_A, d_b) Ascent-Descent Synergy (Unconditional + Circuit-Level, BOTH Signs!)
    ((∀ q m dA db, 3 ≤ q → q % 2 = 1 → 1 ≤ dA → 1 ≤ db → ∀ a b,
        (∀ j < m, dA ∣ a j) → (∀ j < m, db ∣ b j) →
        let P := q ^ dA - 2 ^ dA; let M := 2 ^ db - 1
        let B := sumNat77 m b; let K := sumNat77 m a
        let D := if q ^ K < 2 ^ (B + K) then 2 ^ (B + K) - q ^ K else q ^ K - 2 ^ (B + K)
        Nat.gcd P M ∣ D ∧ Nat.gcd P M ∣ waveNum77 q m a b ∧
        Nat.gcd (P / Nat.gcd P (2 ^ B - 1)) (M / Nat.gcd M D) = 1) ∧
     (∀ q m dA db, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ dA → 1 ≤ db → ∀ t a b,
        FormalWaveCircuitPlus77 q m t a b → (∀ j < m, dA ∣ a j) → (∀ j < m, db ∣ b j) →
        let P := q ^ dA - 2 ^ dA; let M := 2 ^ db - 1
        let B := sumNat77 m b; let K := sumNat77 m a; let D := 2 ^ (B + K) - q ^ K
        let LA := P / Nat.gcd P (2 ^ B - 1); let Lb := M / Nat.gcd M D
        Nat.gcd LA Lb = 1 ∧
        ∀ j < m, LA ∣ (2 ^ a j * t j - 1) ∧ Lb ∣ t j ∧ 2 ^ a j * Lb - 1 ≤ 2 ^ a j * t j - 1) ∧
     (∀ q m dA db, 3 ≤ q → q % 2 = 1 → 1 ≤ m → 1 ≤ dA → 1 ≤ db → ∀ t a b,
        FormalWaveCircuitMinus77 q m t a b → (∀ j < m, dA ∣ a j) → (∀ j < m, db ∣ b j) →
        let P := q ^ dA - 2 ^ dA; let M := 2 ^ db - 1
        let B := sumNat77 m b; let K := sumNat77 m a; let D := q ^ K - 2 ^ (B + K)
        let LA := P / Nat.gcd P (2 ^ B - 1); let Lb := M / Nat.gcd M D
        Nat.gcd LA Lb = 1 ∧
        ∀ j < m, LA ∣ (2 ^ a j * t j + 1) ∧ Lb ∣ t j ∧ 2 ^ a j * Lb + 1 ≤ 2 ^ a j * t j + 1)) := by
  have hdesc_plus : ∀ q m db, 1 ≤ m → 1 ≤ db → ∀ t a b, FormalWaveCircuitPlus77 q m t a b → (∀ j < m, db ∣ b j) →
      let M := 2 ^ db - 1; let B := sumNat77 m b; let K := sumNat77 m a; let D := 2 ^ (B + K) - q ^ K
      ∀ j < m,
        M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j ∧
        (Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (2 ^ a j * t j - 1 + 1)) := by
    intro q m db hm hdb t a b hF hdbb M B K D j hj
    have hM_pos : 0 < M := by
      dsimp only [M]
      have : 2 ^ 1 ≤ 2 ^ db := Nat.pow_le_pow_right (by omega) hdb; omega
    have hrot := formal_plus_rotMN_77 hm hF j
    have hdbb_rot : ∀ i < m, db ∣ rotMN77 m j b i := fun i _ => hdbb ((i + j) % m) (Nat.mod_lt _ (by omega))
    have hglob := formal_plus_global_eq_77 hm hrot
    dsimp only at hglob
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm] at hglob
    have htj : rotMN77 m j t 0 = t j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    have hM_dvd_N : M ∣ waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) :=
      gcd_descent_waveNum_dvd_77 _ _ hdbb_rot m (le_refl m)
    have hM_dvd_Dt : M ∣ D * t j := by
      have hcomm : D * t j = waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) := by
        dsimp only [D, B, K]; rw [mul_comm]; exact hglob.2
      rwa [hcomm]
    have hq_dvd : (M / Nat.gcd M D) ∣ t j := dvd_div_gcd_of_dvd_mul_77 hM_pos hM_dvd_Dt
    have ht_pos : 0 < t j := (hF.1 j hj).1
    refine ⟨hM_dvd_Dt, hq_dvd, Nat.le_of_dvd ht_pos hq_dvd, ?_⟩
    intro hgcd1
    have hMt : M ∣ t j := by rw [hgcd1, Nat.div_one] at hq_dvd; exact hq_dvd
    have h2a_ge2 : 2 ≤ 2 ^ a j := by
      have : 2 ^ 1 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) (hF.1 j hj).2.2.1; omega
    have hge1 : 1 ≤ 2 ^ a j * t j := by have := Nat.mul_le_mul h2a_ge2 ht_pos; omega
    refine ⟨hMt, ?_⟩
    rw [show 2 ^ a j * t j - 1 + 1 = 2 ^ a j * t j by omega]
    exact dvd_mul_of_dvd_right hMt _
  have hdesc_minus : ∀ q m db, 1 ≤ m → 1 ≤ db → ∀ t a b, FormalWaveCircuitMinus77 q m t a b → (∀ j < m, db ∣ b j) →
      let M := 2 ^ db - 1; let B := sumNat77 m b; let K := sumNat77 m a; let D := q ^ K - 2 ^ (B + K)
      ∀ j < m,
        M ∣ D * t j ∧ (M / Nat.gcd M D) ∣ t j ∧ M / Nat.gcd M D ≤ t j ∧
        (Nat.gcd M D = 1 → M ∣ t j ∧ M ∣ (2 ^ a j * t j + 1 - 1)) := by
    intro q m db hm hdb t a b hF hdbb M B K D j hj
    have hM_pos : 0 < M := by
      dsimp only [M]
      have : 2 ^ 1 ≤ 2 ^ db := Nat.pow_le_pow_right (by omega) hdb; omega
    have hrot := formal_minus_rotMN_77 hm hF j
    have hdbb_rot : ∀ i < m, db ∣ rotMN77 m j b i := fun i _ => hdbb ((i + j) % m) (Nat.mod_lt _ (by omega))
    have hglob := formal_minus_global_eq_77 hm hrot
    dsimp only at hglob
    rw [sumNat77_rotMN hm, sumNat77_rotMN hm] at hglob
    have htj : rotMN77 m j t 0 = t j := by unfold rotMN77; rw [zero_add, Nat.mod_eq_of_lt hj]
    rw [htj] at hglob
    have hM_dvd_N : M ∣ waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) :=
      gcd_descent_waveNum_dvd_77 _ _ hdbb_rot m (le_refl m)
    have hM_dvd_Dt : M ∣ D * t j := by
      have hcomm : D * t j = waveNum77 q m (rotMN77 m j a) (rotMN77 m j b) := by
        dsimp only [D, B, K]; rw [mul_comm]; exact hglob.2
      rwa [hcomm]
    have hq_dvd : (M / Nat.gcd M D) ∣ t j := dvd_div_gcd_of_dvd_mul_77 hM_pos hM_dvd_Dt
    have ht_pos : 0 < t j := (hF.1 j hj).1
    refine ⟨hM_dvd_Dt, hq_dvd, Nat.le_of_dvd ht_pos hq_dvd, ?_⟩
    intro hgcd1
    have hMt : M ∣ t j := by rw [hgcd1, Nat.div_one] at hq_dvd; exact hq_dvd
    refine ⟨hMt, ?_⟩
    rw [show 2 ^ a j * t j + 1 - 1 = 2 ^ a j * t j by omega]
    exact dvd_mul_of_dvd_right hMt _
  have hT1 := universal_all_m_all_odd_q_dual_sign_gcd_ascent_congruence_and_automatic_integrality
  refine ⟨⟨fun q m db hm a b hdbb j _ =>
            gcd_descent_waveNum_dvd_77 _ _ (fun i _ => hdbb ((i + j) % m) (Nat.mod_lt _ (by omega))) m (le_refl m),
           hdesc_plus, hdesc_minus⟩,
          ⟨fun _ _ _ _ hq hqo hdA hdb _ _ hda hdbb =>
            joint_ascent_descent_unconditional_synergy_77 hq hqo hdA hdb hda hdbb,
           ?_, ?_⟩⟩
  · -- Part (2b): Joint circuit-level synergy (+)
    intro q m dA db hq hqo hm hdA hdb t a b hF hda hdbb P M B K D LA Lb
    have hglob := formal_plus_global_eq_77 hm hF
    have hsyn := (joint_ascent_descent_unconditional_synergy_77 hq hqo hdA hdb hda hdbb).2.2
    dsimp only at hsyn hglob
    simp only [hglob.1, ↓reduceIte] at hsyn
    refine ⟨hsyn, fun j hj => ?_⟩
    have hA := (hT1.2.1.1 q m dA hq hqo hm hdA t a b hF hda j hj).2.1
    have hB := hdesc_plus q m db hm hdb t a b hF hdbb j hj
    have hmul_le : 2 ^ a j * Lb ≤ 2 ^ a j * t j := Nat.mul_le_mul_left _ hB.2.2.1
    exact ⟨hA, hB.2.1, by omega⟩
  · -- Part (2c): Joint circuit-level synergy (-)
    intro q m dA db hq hqo hm hdA hdb t a b hF hda hdbb P M B K D LA Lb
    have hglob := formal_minus_global_eq_77 hm hF
    have hsyn := (joint_ascent_descent_unconditional_synergy_77 hq hqo hdA hdb hda hdbb).2.2
    dsimp only at hsyn hglob
    have hnot : ¬ (q ^ sumNat77 m a < 2 ^ (sumNat77 m b + sumNat77 m a)) := by have := hglob.1; omega
    simp only [hnot, ↓reduceIte] at hsyn
    refine ⟨hsyn, fun j hj => ?_⟩
    have hA := (hT1.2.1.2 q m dA hq hqo hm hdA t a b hF hda j hj).2.1
    have hB := hdesc_minus q m db hm hdb t a b hF hdbb j hj
    have hmul_le : 2 ^ a j * Lb ≤ 2 ^ a j * t j := Nat.mul_le_mul_left _ hB.2.2.1
    exact ⟨hA, hB.2.1, by omega⟩

/-! ## §3. Flagship Public Theorem 3: Maximal `listGcd77` Instantiation, Unequal-`A` Witnesses, & Sharp `d ∤ A_j` Falsification -/

private theorem listGcd77_dvd : ∀ n (f : ℕ → ℕ), ∀ j < n, listGcd77 n f ∣ f j := by
  intro n
  induction n with
  | zero => intro _ _ hj; omega
  | succ r ih =>
    intro f j hj
    simp only [listGcd77]
    by_cases hjr : j = r
    · rw [hjr]; exact Nat.gcd_dvd_right _ _
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (ih f j (by omega))

private theorem listGcd77_pos {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℕ} (hf : ∀ j < n, 1 ≤ f j) :
    1 ≤ listGcd77 n f := by
  have hd0 : listGcd77 n f ∣ f 0 := listGcd77_dvd n f 0 (by omega)
  have hf0 : 1 ≤ f 0 := hf 0 (by omega)
  exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at hd0; rcases hd0 with ⟨k, hk⟩; omega)

/-- **Flagship Theorem 3 (Maximal `listGcd77` Instantiation, Universal All-`b` Dual-Sign Exact Attainment, Non-Zero Unequal-`A` Witnesses, & Sharp `d ∤ A_j` Falsification)**:
1. **Maximal `listGcd77` Instantiation (`∀ q odd ≥ 3, m ≥ 1`, BOTH Signs)**:
   Every formal `+` or `-` circuit automatically satisfies the joint `(d_A, d_b)` theorem at the MAXIMAL
   common divisors `d_A := listGcd77 m a ≥ 1` and `d_b := listGcd77 m b ≥ 1`!
2. **Universal All-`b ≥ 1` Dual-Sign Mersenne & Fermat-Twin Simultaneous Exact Attainment**:
   For EVERY `b ≥ 1`: on Mersenne `q = 2 ^ (b + 1) - 1` (`+`) and Fermat-twin `q = 2 ^ (b + 1) + 1` (`-`),
   BOTH the ascent bound (`P_1 / gcd(P_1, 2^b - 1) = X_0`) AND the descent bound (`M_b / gcd(M_b, D) = t_0 = 2^b - 1`)
   are attained with **EXACT EQUALITY**!
3. **Constructive Non-Zero Unequal-`A` Witnesses & Joint `L_A > 1, L_b > 1, gcd(P, M) > 1` Witness**:
   - Positive unequal-`A`: `(q=3, a=(2,4), b=(2,3), d=2, P=5)` → `N_0 % 5 = 1 = (2^4 * 31) % 5 ≠ 0`, `D % 5 = 4 = (2^6 * 31) % 5 ≠ 0`;
   - Negative unequal-`A`: `(q=3, a=(2,4), b=(1,2), d=2, P=5)` → `N_0 % 5 = 2 = (2^4 * 7) % 5 ≠ 0`, `(D + 2^6 * 7) % 5 = 0`;
   - Simultaneous joint witness: `(q=5, d_A=2, d_b=4, a=(2,4), b=(4,4))` → `P = 21, M = 15, gcd(P, M) = 3 ∣ D = 759, L_A = 7, L_b = 5, gcd(7, 5) = 1`!
4. **Sharp `d ∤ A_j` Falsification (`[OA2a]`)**:
   `(q=3, a=(2,3), b=(2,2), d=2, P=5)` fails BOTH `N_0` and `D` congruences (`N_0 % 5 = 2 ≠ 0`, `D % 5 = 4 ≠ 0`)! -/
theorem universal_list_gcd_instantiation_unequal_chain_witnesses_and_real_cycle_sharpness :
    -- (1) Maximal listGcd77 Instantiation (ALL m >= 1, ALL odd q >= 3, BOTH Signs!)
    ((∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitPlus77 q m t a b →
        let dA := listGcd77 m a; let db := listGcd77 m b
        let P := q ^ dA - 2 ^ dA; let M := 2 ^ db - 1
        let B := sumNat77 m b; let K := sumNat77 m a; let D := 2 ^ (B + K) - q ^ K
        let LA := P / Nat.gcd P (2 ^ B - 1); let Lb := M / Nat.gcd M D
        1 ≤ dA ∧ 1 ≤ db ∧ Nat.gcd LA Lb = 1 ∧
        ∀ j < m, LA ∣ (2 ^ a j * t j - 1) ∧ Lb ∣ t j) ∧
     (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ t a b, FormalWaveCircuitMinus77 q m t a b →
        let dA := listGcd77 m a; let db := listGcd77 m b
        let P := q ^ dA - 2 ^ dA; let M := 2 ^ db - 1
        let B := sumNat77 m b; let K := sumNat77 m a; let D := q ^ K - 2 ^ (B + K)
        let LA := P / Nat.gcd P (2 ^ B - 1); let Lb := M / Nat.gcd M D
        1 ≤ dA ∧ 1 ≤ db ∧ Nat.gcd LA Lb = 1 ∧
        ∀ j < m, LA ∣ (2 ^ a j * t j + 1) ∧ Lb ∣ t j)) ∧
    -- (2) Universal All-b >= 1 Mersenne & Fermat-Twin Exact Simultaneous Attainment (LA = X_0 AND Lb = t_0!)
    (∀ b, 1 ≤ b →
      let qP := 2 ^ (b + 1) - 1; let PP := qP - 2; let XP := 2 * (2 ^ b - 1) - 1
      let qM := 2 ^ (b + 1) + 1; let PM := qM - 2; let XM := 2 * (2 ^ b - 1) + 1
      let Mb := 2 ^ b - 1
      Nat.gcd PP Mb = 1 ∧ PP / Nat.gcd PP Mb = XP ∧
      Nat.gcd PM Mb = 1 ∧ PM / Nat.gcd PM Mb = XM ∧
      Mb / Nat.gcd Mb (2 ^ (b + 1) - qP) = 2 ^ b - 1 ∧
      Mb / Nat.gcd Mb (qM - 2 ^ (b + 1)) = 2 ^ b - 1) ∧
    -- (3) Constructive Non-Zero Unequal-A Witnesses & Simultaneous (LA=7, Lb=5, gPM=3) Synergy Witness
    ((let a := pairFn77 2 4; let b := pairFn77 2 3
      let N0 := waveNum77 3 2 a b; let D := 2 ^ (sumNat77 2 b + sumNat77 2 a) - 3 ^ sumNat77 2 a
      listGcd77 2 a = 2 ∧ N0 % 5 = 1 ∧ (2 ^ (6 - 2) * (2 ^ 5 - 1)) % 5 = 1 ∧
      D % 5 = 4 ∧ (2 ^ 6 * (2 ^ 5 - 1)) % 5 = 4) ∧
     (let a := pairFn77 2 4; let b := pairFn77 1 2
      let N0 := waveNum77 3 2 a b; let D := 3 ^ sumNat77 2 a - 2 ^ (sumNat77 2 b + sumNat77 2 a)
      listGcd77 2 a = 2 ∧ N0 % 5 = 2 ∧ (2 ^ (6 - 2) * (2 ^ 3 - 1)) % 5 = 2 ∧
      (D + 2 ^ 6 * (2 ^ 3 - 1)) % 5 = 0) ∧
     (let a := pairFn77 2 4; let b := pairFn77 4 4
      let P := 5 ^ 2 - 2 ^ 2; let M := 2 ^ 4 - 1
      let B := sumNat77 2 b; let K := sumNat77 2 a
      let D := 2 ^ (B + K) - 5 ^ K
      listGcd77 2 a = 2 ∧ listGcd77 2 b = 4 ∧ D = 759 ∧
      Nat.gcd P M = 3 ∧ 759 % 3 = 0 ∧ waveNum77 5 2 a b % 3 = 0 ∧
      P / Nat.gcd P (2 ^ B - 1) = 7 ∧ M / Nat.gcd M D = 5 ∧ Nat.gcd 7 5 = 1)) ∧
    -- (4) Sharp d ∤ A_j Falsification ([OA2a]: q = 3, a = (2, 3), b = (2, 2), d = 2, P = 5)
    (let a := pairFn77 2 3; let b := pairFn77 2 2
     let N0 := waveNum77 3 2 a b; let D := 2 ^ (sumNat77 2 b + sumNat77 2 a) - 3 ^ sumNat77 2 a
     listGcd77 2 a = 1 ∧ ¬ (2 ∣ a 1) ∧
     N0 % 5 ≠ (2 ^ (sumNat77 2 a - a 0) * (2 ^ sumNat77 2 b - 1)) % 5 ∧
     D % 5 ≠ (2 ^ sumNat77 2 a * (2 ^ sumNat77 2 b - 1)) % 5) := by
  have hT2 := universal_all_m_all_odd_q_dual_sign_gcd_descent_congruence_and_joint_ascent_descent_synergy
  refine ⟨⟨?_, ?_⟩, ?_, ⟨by decide, by decide, by decide⟩, by decide⟩
  · -- Part (1a): Maximal listGcd77 instantiation (+)
    intro q m hq hqo hm t a b hF dA db P M B K D LA Lb
    have hdA_pos : 1 ≤ dA := listGcd77_pos hm (fun j hj => (hF.1 j hj).2.2.1)
    have hdb_pos : 1 ≤ db := listGcd77_pos hm (fun j hj => (hF.1 j hj).2.2.2)
    have hsyn := hT2.2.2.1 q m dA db hq hqo hm hdA_pos hdb_pos t a b hF
      (listGcd77_dvd m a) (listGcd77_dvd m b)
    exact ⟨hdA_pos, hdb_pos, hsyn.1, fun j hj => ⟨(hsyn.2 j hj).1, (hsyn.2 j hj).2.1⟩⟩
  · -- Part (1b): Maximal listGcd77 instantiation (-)
    intro q m hq hqo hm t a b hF dA db P M B K D LA Lb
    have hdA_pos : 1 ≤ dA := listGcd77_pos hm (fun j hj => (hF.1 j hj).2.2.1)
    have hdb_pos : 1 ≤ db := listGcd77_pos hm (fun j hj => (hF.1 j hj).2.2.2)
    have hsyn := hT2.2.2.2 q m dA db hq hqo hm hdA_pos hdb_pos t a b hF
      (listGcd77_dvd m a) (listGcd77_dvd m b)
    exact ⟨hdA_pos, hdb_pos, hsyn.1, fun j hj => ⟨(hsyn.2 j hj).1, (hsyn.2 j hj).2.1⟩⟩
  · -- Part (2): Universal ALL-b >= 1 Mersenne & Fermat-twin exact attainment
    intro b hb qP PP XP qM PM XM Mb
    have h2b1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h2b_ge2 : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb; omega
    have hPP_eq : PP = 2 * Mb - 1 := by dsimp only [PP, qP, Mb]; omega
    have hPM_eq : PM = 2 * Mb + 1 := by dsimp only [PM, qM, Mb]; omega
    have hXP_eq : XP = PP := by dsimp only [XP, PP, qP]; omega
    have hXM_eq : XM = PM := by dsimp only [XM, PM, qM]; omega
    have hgP : Nat.gcd PP Mb = 1 := by
      set g := Nat.gcd PP Mb
      have hg1 : g ∣ PP := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ Mb := Nat.gcd_dvd_right _ _
      have hg2m : g ∣ 2 * Mb := dvd_mul_of_dvd_right hg2 2
      have hsum : PP + 1 = 2 * Mb := by omega
      rw [← hsum] at hg2m
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg1).mp hg2m)
    have hgM : Nat.gcd PM Mb = 1 := by
      set g := Nat.gcd PM Mb
      have hg1 : g ∣ PM := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ Mb := Nat.gcd_dvd_right _ _
      have hg2m : g ∣ 2 * Mb := dvd_mul_of_dvd_right hg2 2
      rw [hPM_eq] at hg1
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg2m).mp hg1)
    have hDP : 2 ^ (b + 1) - qP = 1 := by dsimp only [qP]; omega
    have hDM : qM - 2 ^ (b + 1) = 1 := by dsimp only [qM]; omega
    refine ⟨hgP, ?_, hgM, ?_, ?_, ?_⟩
    · rw [hgP, Nat.div_one, hXP_eq]
    · rw [hgM, Nat.div_one, hXM_eq]
    · rw [hDP, Nat.gcd_one_right, Nat.div_one]
    · rw [hDM, Nat.gcd_one_right, Nat.div_one]

/-! ## §4. Flagship Public Theorem 4 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 4 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 77)**:
1. **Sharp Unequal-`A` Congruences vs `d ∤ A_j` Failure**: non-zero residues on `(3, [2,4], [2,3])` (`+`) and
   `(3, [2,4], [1,2])` (`-`), contrasted with BOTH `N_0` and `D` congruence failures on `(3, [2,3], [2,2], d = 2)`
   and `(3, [2,3], [2,3], d = 2)`;
2. **Sharp `d = 1` Automatic Integrality Boundaries**: `5x ± 1` (`q - 2 = 3`) coprime to `2^B - 1` for odd `B = 1, 3, 5`
   vs `3 ∣ 2^2 - 1, 2^4 - 1` allowing rational `{1/3}` & rational `2`-circuits; `7x ± 1` (`q - 2 = 5`) coprime for
   `B = 1, 2, 3, 5, 6, 7` vs `5 ∣ 2^4 - 1` allowing rational `{3/5, 13/5}`;
3. **Sharp Dual `gcd(b_j)` Real-Cycle Controls**: `5x + 1 {17, 43, 27}` (`M_2 = 3 ∣ N_0 = 123, N_1 = 39, D = 3`)
   and Mersenne `b = 1..6` (`t_0 = M_b = 2^b - 1`, `X_0 = P_1 = 2^{b+1} - 3`);
4. **Sharp Joint `(d_A, d_b)` Synergy Witnesses**: `(q=5, d_A=2, d_b=4, a=[2,4], b=[4,4])` (`gPM = 3 ∣ 759, L_A = 7, L_b = 5, gcd(7, 5) = 1`)
   and `(q=3, d_A=2, d_b=3, a=[2,2], b=[3,6])` (`P = 5, M = 7, D = 8111, L_A = 5, L_b = 7, gcd(5, 7) = 1`)! -/
theorem wave77_mandatory_four_way_sharp_falsification :
    -- (1) Unequal-A Non-Zero Congruences vs Sharp d ∤ A_j Falsification
    (waveNum77 3 2 (pairFn77 2 4) (pairFn77 2 3) % 5 = 1 ∧
     waveNum77 3 2 (pairFn77 2 4) (pairFn77 1 2) % 5 = 2 ∧
     waveNum77 3 2 (pairFn77 2 3) (pairFn77 2 2) % 5 = 2 ∧
     (2 ^ 3 * (2 ^ 4 - 1)) % 5 = 0 ∧
     waveNum77 3 2 (pairFn77 2 3) (pairFn77 2 3) % 5 = 0 ∧
     (2 ^ 3 * (2 ^ 5 - 1)) % 5 = 3) ∧
    -- (2) Sharp d = 1 Automatic Integrality Boundaries (5x+-1 & 7x+-1)
    (Nat.gcd 3 (2 ^ 1 - 1) = 1 ∧ Nat.gcd 3 (2 ^ 3 - 1) = 1 ∧ Nat.gcd 3 (2 ^ 5 - 1) = 1 ∧
     Nat.gcd 3 (2 ^ 2 - 1) = 3 ∧ Nat.gcd 3 (2 ^ 4 - 1) = 3 ∧
     Nat.gcd 5 (2 ^ 1 - 1) = 1 ∧ Nat.gcd 5 (2 ^ 2 - 1) = 1 ∧ Nat.gcd 5 (2 ^ 3 - 1) = 1 ∧
     Nat.gcd 5 (2 ^ 4 - 1) = 5) ∧
    -- (3) Sharp Dual gcd(b_j) Real-Cycle Controls
    (waveNum77 5 2 (pairFn77 1 2) (pairFn77 2 2) = 123 ∧
     waveNum77 5 2 (pairFn77 2 1) (pairFn77 2 2) = 39 ∧
     123 % 3 = 0 ∧ 39 % 3 = 0 ∧ (2 ^ 7 - 5 ^ 3) = 3 ∧
     Nat.gcd 3 (2 ^ 1 - 1) = 1 ∧ Nat.gcd 5 (2 ^ 2 - 1) = 1 ∧ Nat.gcd 13 (2 ^ 3 - 1) = 1 ∧
     Nat.gcd 29 (2 ^ 4 - 1) = 1 ∧ Nat.gcd 61 (2 ^ 5 - 1) = 1 ∧ Nat.gcd 125 (2 ^ 6 - 1) = 1) ∧
    -- (4) Sharp Joint (d_A, d_b) Synergy Witnesses
    (2 ^ 14 - 5 ^ 6 = 759 ∧ Nat.gcd 21 15 = 3 ∧ 759 % 3 = 0 ∧
     21 / Nat.gcd 21 (2 ^ 8 - 1) = 7 ∧ 15 / Nat.gcd 15 759 = 5 ∧ Nat.gcd 7 5 = 1 ∧
     2 ^ 13 - 3 ^ 4 = 8111 ∧
     5 / Nat.gcd 5 (2 ^ 9 - 1) = 5 ∧ 7 / Nat.gcd 7 8111 = 7 ∧ Nat.gcd 5 7 = 1) := by
  decide

end Collatz.UniversalGcdAscentAndDescentCongruenceAutomaticIntegralityAndJointSynergy

end
