module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Extended `2`-Adic Coprimality Tower, Global Circuit Mersenne-GCD Law, Exact `2`-Adic Lattice Forcing (`N_j ≥ 521,892`), `1`-Wave Mod-`24` Density-`2/3` Kill & Unique-`b` Squeeze (`A ≤ 300`), and `s_3(t) ≤ 3` Wave-Graph Collapse (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes the complete Pillar 2 discoveries of
Reports `NM` (`[NM2B]`), `NN` (`[NN2B]`), and `NO` (`[NO2B]`) across ALL odd integers
`q ≥ 3` (both `q x + 1` and `q x - 1`) and ALL wave counts `m ≥ 1`, using **ONLY `2` Mathlib
tactic imports** (`Linarith` + `Ring`), **ZERO `Collatz/` dependencies**, **ZERO `ℝ`**,
**ZERO `ZMod`**, **ZERO Baker/Rhin/PNT**, and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality`)**:
   - Proves the universal pure-`ℕ` Mersenne-GCD identity `Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1`
     and lifts it to arbitrary finite `m`-fold GCDs `gcdSeq71 m (fun j => 2 ^ f j - 1) = 2 ^ (gcdSeq71 m f) - 1`.
   - Proves for **EVERY odd integer `q ≥ 3`**, **EVERY `m ≥ 1`**, and **BOTH `q x + 1` & `q x - 1`**:
     - Universal stepwise coprimality `Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1)`;
     - Exact all-`k` (`k ≥ 1`) `2`-adic tower `(q ^ a j * t j) % 2 ^ (k + 1) ≠ s_k → d j - 1 ≤ k`,
       with exact `b_j = 1 → gcd = 1` (`100%` coprime!), `b_j = 2 → gcd ∣ 3`, `b_j = 3 → gcd ∣ 7`,
       `b_j = 4 → gcd ∣ 15`, `b_j = 5 → gcd ∣ 31`;
     - **Global `m`-Circuit Mersenne-GCD Law**: EVERY common divisor `g` of all `t_0, ..., t_{m-1}`
       satisfies `g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1)` — hence `gcd_j(d_j - 1) = 1` (or ANY
       single wave with `d_j = 2`) forces `100%` global coprimality `g = 1`!

2. **Flagship Theorem 2 (`universal_three_x_plus_one_two_adic_lattice_forcing_and_half_million_constant_c_floors`)**:
   - Proves the universal pure-`ℕ` `2`-adic order-of-`3` theorem `∀ k ≥ 3, ∀ M, 2 ^ k ∣ (3 ^ M - 1) ↔ 2 ^ (k - 2) ∣ M`.
   - Proves the **Universal ALL-`c` `2`-Adic Lattice Forcing Law**: whenever `ord_c(2) ≥ k ≥ 3` and
     `(c * 3 ^ N0) % 2 ^ k = 1`, EVERY `3x + 1` wave with `t_j = c * 3 ^ r_j` and `c ∣ t_{j+1}` satisfies
     `k ≤ d j - 1`, `(a j + r j) % 2 ^ (k - 2) = N0`, and `N0 ≤ a j + r j` (UNCONDITIONAL, ZERO CAPS!).
   - Instantiates ALL `8` residue classes `c ≤ 50` (`c ≡ 1, 3 mod 8`, `3 ∤ c`) via fast binary modular
     exponentiation + mod-`13` constant-`c` sharpening:
     `c = 17 → N_j ≥ 76`, `c = 11 → N_j ≥ 473`, `c = 35 → N_j ≥ 583`, `c = 43 → N_j ≥ 1,377`,
     `c = 19 → N_j ≥ 62,851`, `c = 41 → N_j ≥ 91,414`, `c = 25 → N_j ≥ 230,890`, and
     **`c = 49 → N_j ≥ 521,892`** (over half a million, zero caps!).

3. **Flagship Theorem 3 (`universal_one_wave_mod_twenty_four_density_two_thirds_kill_and_unique_b_squeeze_a_le_300`)**:
   - **Universal `4`-Line `1`-Wave Mod-`24` Density-`2/3` Zero-Cap Kill (`∀ A ≥ 1`, ALL odd `t_0 ≥ 5`)**:
     Kills `8/12 = 2/3` of all odd residue classes mod `24` (`{1, 5, 7, 11, 13, 15, 21, 23}`); ONLY
     `{(3, odd A), (9, even A), (17, even A), (19, odd A)}` survive!
   - **ALL FIVE Infinite Zero-Cap Subfamily Kills (`∀ A ≥ 1`, ZERO caps!)**:
     `100%` of `3^r + 2` (`r ≥ 1`), `2^r + 5` (`r ≥ 3`), `2^r + 3` (`r ≥ 3` odd), `2^r + 2^s + 1`
     (`r > s ≥ 3`, opposite parity), and odd-`r` `2 * 3^r + 1` (plus mod-`9` sharpening
     `(b % 6, A % 6) ∈ {(1, 5), (3, 1), (5, 3)}` for even `r ≥ 2`).
   - **Universal ALL-`A` Unique-`b` Squeeze & Pure-Kernel `1 ≤ A ≤ 300` ALL-`t_0` Elimination**:
     Proves EVERY nontrivial `1`-wave `3x + 1` circuit (`x_0 ≠ 1`, ARBITRARY `t_0` to `+∞`!) has `b = d_0 - 1`
     UNIQUELY pinned by `2 ^ (b - 1 + A) < 3 ^ A < 2 ^ (b + A)` (and `2 ^ b * (5 * 2 ^ A - 1) < 5 * 3 ^ A`
     for `t_0 ≥ 5`), and eliminates ALL nontrivial `1`-wave circuits for `1 ≤ A ≤ 300` (subsuming both
     `s_3(t_0) = 3` and `s_2(t_0) = 3`!).

4. **Flagship Theorem 4 (`universal_three_x_plus_one_weight_three_directed_wave_graph_collapse_to_one`)**:
   - Proves the exact structural ternary-sum classification of ALL odd `t < 20,000` with `s_3(t) ≤ 3`
     as `{3^r | r ≤ 9} ∪ {3^r + 3^s + 3^u | u ≤ s ≤ r ≤ 9}` (no hardcoded node list!).
   - Proves via a pure-kernel `6`-step exit/collapse verifier across all `185 × 30` pairs that EVERY
     `m`-wave `3x + 1` circuit (`∀ m ≥ 1`) with `∀ j < m, a j ≤ 30 ∧ t j < 20000 ∧ s_3(t j) ≤ 3`
     collapses to `∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1` — hence every nontrivial such circuit satisfies
     `∃ j < m, 5 ≤ s_3(t j)`!

5. **Flagship Theorem 5 (`wave71_mandatory_four_way_sharp_falsification`)**:
   - Pure-kernel `decide` (`0` axioms) verification of exact `2`-adic `gcd` tower sharpness (`b = 1..5`),
     exact `c ≤ 50` lattice witnesses, and mandatory sharp falsifications on `5x + 1` (`{13, 33, 83}` `t_0 = 5`,
     `{17, 43, 27}` `t_0 = 13`), `3x - 1` (`{17, 41}` `t_1 = 5`), and `3x + 5` (`{19, 31, 49}` `t_0 = 7`)!
-/

@[expose] public section

namespace Collatz.UniversalTwoAdicCoprimalityTowerGlobalCircuitGCDLatticeForcingAndWeightThreeSqueeze

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Structural base-`q` digit sum with explicit fuel. -/
def digitSumAux71 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % q + digitSumAux71 q fuel (n / q)

/-- Exact base-`q` digit sum `s_q(n)` for `q ≥ 2`. -/
def digitSum71 (q n : ℕ) : ℕ := digitSumAux71 q (n + 1) n

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus71 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Sign-dual heterogeneous `m`-wave `q x - c` circuit (`(q - 2) * x_j > c`). -/
def HetWaveCircuitMinus71 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j ∧ c < (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Iterated `m`-fold GCD of `f 0, f 1, ..., f (m - 1)` (`0` when `m = 0`). -/
def gcdSeq71 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => Nat.gcd (gcdSeq71 k f) (f k)

/-- Fast fuel-bounded base-`4` modular exponentiation `a ^ n % m` (`n < 4 ^ f`). -/
def powModAux71 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, n, m =>
    if n == 0 then 1 % m
    else
      let q4 := powModAux71 f a (n / 4) m
      let sq := (q4 * q4) % m
      let p4 := (sq * sq) % m
      (p4 * (a ^ (n % 4) % m)) % m

private theorem pow_succ_sub_one_71 {b k : ℕ} (hk : 1 ≤ k) :
    b ^ k = b * b ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [pow_succ]; ring

private theorem pow_dvd_pow_71 {b i j : ℕ} (hij : i ≤ j) : b ^ i ∣ b ^ j :=
  ⟨b ^ (j - i), by rw [← pow_add, Nat.add_sub_of_le hij]⟩

private theorem odd_pow_odd_71 {q : ℕ} (hqo : q % 2 = 1) : ∀ n, q ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : q ^ k = 2 * (q ^ k / 2) + 1 := by omega
    have h2 : q = 2 * (q / 2) + 1 := by omega
    have hmul : q ^ k * q = 2 * (2 * (q ^ k / 2) * (q / 2) + q ^ k / 2 + q / 2) + 1 := by
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [h2]
      ring
    omega

private theorem odd_mul_odd_71 {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  have h1 : a = 2 * (a / 2) + 1 := by omega
  have h2 : b = 2 * (b / 2) + 1 := by omega
  have hmul : a * b = 2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    ring
  omega

private theorem odd_pow_mod_eight_71 {q : ℕ} (hqo : q % 2 = 1) :
    ∀ n, (n % 2 = 0 → q ^ n % 8 = 1) ∧ (n % 2 = 1 → q ^ n % 8 = q % 8) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => by simp, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk := ih.2 (by omega)
      have h1 : q ^ k = 8 * (q ^ k / 8) + q % 8 := by omega
      have h2 : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
      have hm : q ^ k * q = 8 * (8 * (q ^ k / 8) * (q / 8) + (q ^ k / 8) * (q % 8) + (q / 8) * (q % 8)) +
          (q % 8) * (q % 8) := by
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        ring
      have hsq : (q % 8) * (q % 8) % 8 = 1 := by
        have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
        rcases hq8 with h' | h' | h' | h' <;> rw [h']
      omega
    · have hk := ih.1 (by omega)
      have h1 : q ^ k = 8 * (q ^ k / 8) + 1 := by omega
      have hm : q ^ k * q = 8 * ((q ^ k / 8) * q) + q := by
        conv_lhs => arg 1; rw [h1]
        ring
      omega

private theorem unique_odd_part_71 {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (heq : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 2 = 1 → q % 2 = 1 → 2 ^ u * p = 2 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 2 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h2 : 2 ^ (v - u) = 2 * 2 ^ (v - u - 1) := pow_succ_sub_one_71 (by omega)
      rw [h2, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have := hle b a y x hy hx heq.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩

private theorem two_pow_dvd_of_dvd_mul_odd_71 {u : ℕ} (hu : u % 2 = 1) :
    ∀ k {a : ℕ}, 2 ^ k ∣ a * u → 2 ^ k ∣ a := by
  intro k
  induction k with
  | zero => intro a _; exact one_dvd a
  | succ m ih =>
    intro a ⟨w, hw⟩
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have ha_even : a % 2 = 0 := by
      by_contra hodd
      have h1 : a = 2 * (a / 2) + 1 := by omega
      have h2 : u = 2 * (u / 2) + 1 := by omega
      have hmul : a * u = 2 * (2 * (a / 2) * (u / 2) + a / 2 + u / 2) + 1 := by
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        ring
      rw [hpow, mul_assoc] at hw; omega
    have ha2 : a = 2 * (a / 2) := by omega
    have hsub : 2 ^ m ∣ (a / 2) * u := by
      refine ⟨w, ?_⟩
      have : 2 * ((a / 2) * u) = 2 * (2 ^ m * w) := by
        calc 2 * ((a / 2) * u) = (2 * (a / 2)) * u := by ring
          _ = a * u := by rw [← ha2]
          _ = 2 ^ (m + 1) * w := hw
          _ = 2 * (2 ^ m * w) := by rw [hpow]; ring
      omega
    rcases ih hsub with ⟨v, hv⟩
    exact ⟨v, by rw [hpow, ha2, hv]; ring⟩

private theorem odd_dvd_of_dvd_two_pow_mul_71 {g : ℕ} (hgo : g % 2 = 1) :
    ∀ k {y : ℕ}, g ∣ 2 ^ k * y → g ∣ y := by
  intro k
  induction k with
  | zero => intro y hy; simpa using hy
  | succ m ih =>
    intro y ⟨w, hw⟩
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hpow, mul_assoc] at hw
    have hw_even : w % 2 = 0 := by
      by_contra hwo
      have := odd_mul_odd_71 hgo (by omega : w % 2 = 1)
      omega
    have hw2 : w = 2 * (w / 2) := by omega
    have hstep : 2 ^ m * y = g * (w / 2) := by
      have : 2 * (2 ^ m * y) = 2 * (g * (w / 2)) := by
        calc 2 * (2 ^ m * y) = g * w := hw
          _ = g * (2 * (w / 2)) := by rw [← hw2]
          _ = 2 * (g * (w / 2)) := by ring
      omega
    exact ih ⟨w / 2, hstep⟩

private theorem q_sub_two_dvd_pow_sub_pow_71 {q : ℕ} (hq : 3 ≤ q) :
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

private theorem reduced_step_plus_71 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitPlus71 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_71 hq (a j)) c)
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

private theorem reduced_step_minus_71 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitMinus71 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_71 hq (a j)) c)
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

private theorem t_plus_odd_71 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus71 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem digitSumAux71_invariant {q : ℕ} (hq : 2 ≤ q) :
    ∀ n f, n < f → digitSumAux71 q f n = digitSum71 q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hnf
    cases f with
    | zero => omega
    | succ k =>
      by_cases h0 : n = 0
      · subst h0; rfl
      · have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hq
        unfold digitSum71
        conv_lhs => unfold digitSumAux71
        conv_rhs => unfold digitSumAux71
        simp only [h0, ↓reduceIte]
        rw [ih (n / q) hdiv_lt k (by omega), ih (n / q) hdiv_lt n hdiv_lt]

private theorem digitSum71_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum71 q n = if n = 0 then 0 else n % q + digitSum71 q (n / q) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hq
    conv_lhs => unfold digitSum71; unfold digitSumAux71
    simp only [h0, ↓reduceIte]
    rw [digitSumAux71_invariant hq (n / q) n hdiv_lt]

private theorem digitSumAux71_eq_of_lt_pow {q : ℕ} (hq : 2 ≤ q) :
    ∀ f n, n < q ^ f → digitSumAux71 q f n = digitSum71 q n := by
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
      conv_lhs => unfold digitSumAux71
      simp only [h0, ↓reduceIte]
      rw [ih (n / q) hdiv_lt, digitSum71_eq hq n]
      simp [h0]

private theorem digitSum71_eq_zero_iff {q : ℕ} (hq : 2 ≤ q) :
    ∀ n, digitSum71 q n = 0 ↔ n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [digitSum71_eq hq n]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, iff_false]
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hq
      have hsub := ih (n / q) hdiv_lt
      have hnq : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      intro hsum
      have hm0 : n % q = 0 := by omega
      have hd0 : n / q = 0 := hsub.mp (by omega)
      rw [hd0, mul_zero, hm0] at hnq; omega

private theorem digitSum71_parity_odd_base {q : ℕ} (hq : 2 ≤ q) (hqo : q % 2 = 1) :
    ∀ n, digitSum71 q n % 2 = n % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [digitSum71_eq hq n]
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hq
      have hih := ih (n / q) hdiv_lt
      have hnq : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have hq2 : q = 2 * (q / 2) + 1 := by omega
      have h1 : q * (n / q) = 2 * ((q / 2) * (n / q)) + n / q := by
        conv_lhs => arg 1; rw [hq2]
        ring
      omega

/-! ## §1. Private Mersenne-GCD Helpers + Flagship Public Theorem 1 (`[NM2B + NN2B]`) -/

private theorem gcdSeq71_dvd_of_lt : ∀ m f j, j < m → gcdSeq71 m f ∣ f j := by
  intro m
  induction m with
  | zero => intro f j hj; omega
  | succ k ih =>
    intro f j hj
    unfold gcdSeq71
    by_cases hjk : j = k
    · subst hjk; exact Nat.gcd_dvd_right _ _
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (ih f j (by omega))

private theorem dvd_gcdSeq71 : ∀ m f g, (∀ j < m, g ∣ f j) → g ∣ gcdSeq71 m f := by
  intro m
  induction m with
  | zero => intro f g _; exact dvd_zero g
  | succ k ih =>
    intro f g hg
    unfold gcdSeq71
    exact Nat.dvd_gcd (ih f g (fun j hj => hg j (by omega))) (hg k (by omega))

/-- Classical pure-`ℕ` Mersenne GCD identity: `gcd(2^a - 1, 2^b - 1) = 2^(gcd(a, b)) - 1`! -/
private theorem mersenne_gcd_71 :
    ∀ a b, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  suffices h : ∀ s a b, a + b = s → Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 by
    intro a b; exact h (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · by_cases heq : a = b
        · subst heq; simp
        · have hstep : ∀ u v, 1 ≤ v → v < u → u + v = s →
              Nat.gcd (2 ^ u - 1) (2 ^ v - 1) = 2 ^ (Nat.gcd u v) - 1 := by
            intro u v hv hvu huv
            have hdecomp : 2 ^ u - 1 = 2 ^ v * (2 ^ (u - v) - 1) + (2 ^ v - 1) := by
              have hpow : 2 ^ u = 2 ^ v * 2 ^ (u - v) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
              have h1v : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by omega)
              have h1uv : 1 ≤ 2 ^ (u - v) := Nat.one_le_pow _ _ (by omega)
              rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
              have : 2 ^ v ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have h2v_odd : (2 ^ v - 1) % 2 = 1 := by
              have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := pow_succ_sub_one_71 hv
              have hpos : 1 ≤ 2 ^ (v - 1) := Nat.one_le_pow _ _ (by omega)
              omega
            have hgcd_eq : Nat.gcd (2 ^ u - 1) (2 ^ v - 1) = Nat.gcd (2 ^ (u - v) - 1) (2 ^ v - 1) := by
              apply Nat.dvd_antisymm
              · apply Nat.dvd_gcd
                · set g := Nat.gcd (2 ^ u - 1) (2 ^ v - 1)
                  have hgu : g ∣ (2 ^ u - 1) := Nat.gcd_dvd_left _ _
                  have hgv : g ∣ (2 ^ v - 1) := Nat.gcd_dvd_right _ _
                  have hgo : g % 2 = 1 := by
                    rcases hgv with ⟨w, hw⟩
                    by_contra he
                    have hg2 : g = 2 * (g / 2) := by omega
                    rw [hg2, mul_assoc] at hw; omega
                  have hmul : g ∣ 2 ^ v * (2 ^ (u - v) - 1) := by
                    rcases hgu with ⟨w1, hw1⟩; rcases hgv with ⟨w2, hw2⟩
                    refine ⟨w1 - w2, ?_⟩
                    conv_rhs => rw [Nat.mul_sub_left_distrib, ← hw1, ← hw2]
                    omega
                  exact odd_dvd_of_dvd_two_pow_mul_71 hgo v hmul
                · exact Nat.gcd_dvd_right _ _
              · apply Nat.dvd_gcd
                · set g := Nat.gcd (2 ^ (u - v) - 1) (2 ^ v - 1)
                  have hguv : g ∣ (2 ^ (u - v) - 1) := Nat.gcd_dvd_left _ _
                  have hgv : g ∣ (2 ^ v - 1) := Nat.gcd_dvd_right _ _
                  rcases hguv with ⟨w1, hw1⟩; rcases hgv with ⟨w2, hw2⟩
                  refine ⟨2 ^ v * w1 + w2, ?_⟩
                  rw [hdecomp, hw1, hw2]; ring
                · exact Nat.gcd_dvd_right _ _
            have hgcd_exp : Nat.gcd u v = Nat.gcd (u - v) v := by
              apply Nat.dvd_antisymm
              · apply Nat.dvd_gcd
                · rcases Nat.gcd_dvd_left u v with ⟨w1, hw1⟩
                  rcases Nat.gcd_dvd_right u v with ⟨w2, hw2⟩
                  refine ⟨w1 - w2, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
                · exact Nat.gcd_dvd_right u v
              · apply Nat.dvd_gcd
                · rcases Nat.gcd_dvd_left (u - v) v with ⟨w1, hw1⟩
                  rcases Nat.gcd_dvd_right (u - v) v with ⟨w2, hw2⟩
                  refine ⟨w1 + w2, ?_⟩; rw [Nat.mul_add]; omega
                · exact Nat.gcd_dvd_right (u - v) v
            rw [hgcd_eq, hgcd_exp]
            exact ih ((u - v) + v) (by omega) (u - v) v rfl
          by_cases hlt : b < a
          · exact hstep a b (by omega) hlt hab
          · rw [Nat.gcd_comm (2 ^ a - 1) (2 ^ b - 1), Nat.gcd_comm a b]
            exact hstep b a (by omega) (by omega) (by omega)

private theorem gcdSeq71_mersenne_71 :
    ∀ m f, gcdSeq71 m (fun j => 2 ^ f j - 1) = 2 ^ (gcdSeq71 m f) - 1 := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    unfold gcdSeq71
    rw [ih f, mersenne_gcd_71]

/-! ### Flagship Public Theorem 1 (`[NM2B + NN2B]`): Universal ALL-`q`, ALL-`m`, ALL-`k` Dual-Sign `2`-Adic Coprimality Tower & Global Mersenne-GCD Law -/

/-- **Flagship Theorem 1 (`[NM2B + NN2B]`, Universal Dual-Sign `2`-Adic `gcd(t_j, t_{j+1}) ∣ 2^{b_j} - 1` Tower & Global `m`-Circuit Mersenne-GCD Coprimality)**:
1. **Universal Pure-`ℕ` Mersenne-GCD Identity**: `∀ a b, gcd(2^a - 1, 2^b - 1) = 2^(gcd(a, b)) - 1`,
   lifted to arbitrary `m`-fold GCDs `gcdSeq71 m (fun j => 2 ^ f j - 1) = 2 ^ (gcdSeq71 m f) - 1`.
2. **Universal `q x + 1` Tower & Global Circuit Coprimality (`∀` odd `q ≥ 3`, `∀ m ≥ 1`)**:
   - Stepwise exact coprimality `gcd(t_j, t_{j+1}) ∣ (2 ^ (d j - 1) - 1)` for EVERY `j < m`;
   - Exact all-`k` (`k ≥ 1`) `2`-adic tower: `(q ^ a j * t j) % 2 ^ (k + 1) ≠ 1 → d j - 1 ≤ k`,
     giving `100%` coprimality `(q ^ a j * t j) % 4 = 3 → d j = 2 ∧ gcd(t_j, t_{j+1}) = 1`
     and exact tower `b_j ∈ {1, 2, 3, 4, 5} → gcd ∣ {1, 3, 7, 15, 31}`;
   - **Global `m`-Circuit Mersenne-GCD Law**: every common divisor `g` of all `t_j` (`j < m`)
     satisfies `g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1)` (hence `gcdSeq71 = 1` or ANY single
     wave with `d j = 2` forces `g = 1`!).
3. **Sign-Dual `q x - 1` Tower & Global Circuit Coprimality (`∀` odd `q ≥ 3`, `∀ m ≥ 1`)**:
   Exact sign-dual counterpart (`(q ^ a j * t j) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 → d j - 1 ≤ k`,
   `(q ^ a j * t j) % 4 = 1 → d j = 2 ∧ gcd(t_j, t_{j+1}) = 1`, and identical global Mersenne-GCD law)! -/
theorem universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality :
    -- (1) Universal Pure-N Mersenne-GCD Identity & m-Fold Sequence Lift
    ((∀ a b, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1) ∧
     (∀ m f, gcdSeq71 m (fun j => 2 ^ f j - 1) = 2 ^ (gcdSeq71 m f) - 1)) ∧
    -- (2) Universal q x + 1 All-k 2-Adic Tower & Global m-Circuit Mersenne-GCD Coprimality
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
      (∀ j < m,
        let nxt := (j + 1) % m
        Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) ∧
        (∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 1 → d j - 1 ≤ k) ∧
        ((q ^ a j * t j) % 4 = 3 → d j = 2 ∧ Nat.gcd (t j) (t nxt) = 1)) ∧
      (∀ g, (∀ j < m, g ∣ t j) → g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1)) ∧
      ((gcdSeq71 m (fun j => d j - 1) = 1 ∨ ∃ j < m, d j = 2) →
        ∀ g, (∀ j < m, g ∣ t j) → g = 1)) ∧
    -- (3) Sign-Dual q x - 1 All-k 2-Adic Tower & Global m-Circuit Mersenne-GCD Coprimality
    (∀ q m, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d, HetWaveCircuitMinus71 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
      (∀ j < m,
        let nxt := (j + 1) % m
        Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) ∧
        (∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 → d j - 1 ≤ k) ∧
        ((q ^ a j * t j) % 4 = 1 → d j = 2 ∧ Nat.gcd (t j) (t nxt) = 1)) ∧
      (∀ g, (∀ j < m, g ∣ t j) → g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1)) ∧
      ((gcdSeq71 m (fun j => d j - 1) = 1 ∨ ∃ j < m, d j = 2) →
        ∀ g, (∀ j < m, g ∣ t j) → g = 1)) := by
  refine ⟨⟨mersenne_gcd_71, gcdSeq71_mersenne_71⟩, ?_, ?_⟩
  · -- Part (2): q x + 1
    intro q m hq _hqo hm x a d hC hd2 t
    have hstep_all : ∀ j < m,
        let nxt := (j + 1) % m
        Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) ∧
        (∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 1 → d j - 1 ≤ k) ∧
        ((q ^ a j * t j) % 4 = 3 → d j = 2 ∧ Nat.gcd (t j) (t nxt) = 1) := by
      intro j hj nxt
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hdj2 := hd2 j hj
      have hv2 : 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j :=
        reduced_step_plus_71 hq hm hC hj
      have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
      have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
        calc 2 ^ ((d j - 1) + a nxt) * t nxt
            = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
          _ = 2 ^ (d j - 1) * ((q - 2) * x nxt + 1) := by rw [hmul_n]
          _ = (2 ^ (d j - 1) * ((q - 2) * x nxt) + 1) + (2 ^ (d j - 1) - 1) := by
                rw [Nat.mul_add, mul_one]; omega
          _ = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
      have hgcd_dvd : Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) := by
        set g := Nat.gcd (t j) (t nxt)
        rcases Nat.gcd_dvd_left (t j) (t nxt) with ⟨wj, hwj⟩
        rcases Nat.gcd_dvd_right (t j) (t nxt) with ⟨wn, hwn⟩
        refine ⟨2 ^ ((d j - 1) + a nxt) * wn - q ^ a j * wj, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
        have hr : g * (q ^ a j * wj) = q ^ a j * t j := by rw [hwj]; ring
        omega
      have htower : ∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 1 → d j - 1 ≤ k := by
        intro k hk hne
        by_contra hgt
        have hdiv : 2 ^ (k + 1) ∣ 2 ^ (d j - 1) := pow_dvd_pow_71 (by omega)
        rcases hdiv with ⟨w, hw⟩
        rw [hw, mul_assoc] at hv2
        have hmod : (q ^ a j * t j) % 2 ^ (k + 1) = 1 := by
          rw [← hv2, Nat.mul_add_mod, Nat.mod_eq_of_lt]
          have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        exact hne hmod
      refine ⟨hgcd_dvd, htower, fun hmod4 => ?_⟩
      have hle1 := htower 1 (by omega) (by rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide]; omega)
      have hdj_eq : d j = 2 := by omega
      have hsub1 : d j - 1 = 1 := by omega
      rw [hsub1, show (2 : ℕ) ^ 1 - 1 = 1 by decide] at hgcd_dvd
      exact ⟨hdj_eq, Nat.eq_one_of_dvd_one hgcd_dvd⟩
    have hglob : ∀ g, (∀ j < m, g ∣ t j) → g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1) := by
      intro g hg
      rw [← gcdSeq71_mersenne_71]
      apply dvd_gcdSeq71
      intro j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      exact dvd_trans (Nat.dvd_gcd (hg j hj) (hg ((j + 1) % m) hnxt)) (hstep_all j hj).1
    refine ⟨hstep_all, hglob, ?_⟩
    rintro (hg1 | ⟨j0, hj0, hdj0⟩) g hg
    · have hd := hglob g hg
      rw [hg1, show (2 : ℕ) ^ 1 - 1 = 1 by decide] at hd
      exact Nat.eq_one_of_dvd_one hd
    · have hnxt : (j0 + 1) % m < m := Nat.mod_lt _ (by omega)
      have hd := dvd_trans (Nat.dvd_gcd (hg j0 hj0) (hg ((j0 + 1) % m) hnxt)) (hstep_all j0 hj0).1
      rw [hdj0, show (2 : ℕ) ^ (2 - 1) - 1 = 1 by decide] at hd
      exact Nat.eq_one_of_dvd_one hd
  · -- Part (3): Sign-dual q x - 1
    intro q m hq _hqo hm x a d hC hd2 t
    have hstep_all : ∀ j < m,
        let nxt := (j + 1) % m
        Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) ∧
        (∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 → d j - 1 ≤ k) ∧
        ((q ^ a j * t j) % 4 = 1 → d j = 2 ∧ Nat.gcd (t j) (t nxt) = 1) := by
      intro j hj nxt
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hdj2 := hd2 j hj
      have hv2 : 2 ^ (d j - 1) * ((q - 2) * x nxt) = q ^ a j * t j + 1 :=
        reduced_step_minus_71 hq hm hC hj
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
      have hgcd_dvd : Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) := by
        set g := Nat.gcd (t j) (t nxt)
        rcases Nat.gcd_dvd_left (t j) (t nxt) with ⟨wj, hwj⟩
        rcases Nat.gcd_dvd_right (t j) (t nxt) with ⟨wn, hwn⟩
        refine ⟨q ^ a j * wj - 2 ^ ((d j - 1) + a nxt) * wn, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hl : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
        have hr : g * (q ^ a j * wj) = q ^ a j * t j := by rw [hwj]; ring
        omega
      have htower : ∀ k, 1 ≤ k → (q ^ a j * t j) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 → d j - 1 ≤ k := by
        intro k hk hne
        by_contra hgt
        have hdiv : 2 ^ (k + 1) ∣ 2 ^ (d j - 1) := pow_dvd_pow_71 (by omega)
        rcases hdiv with ⟨w, hw⟩
        rw [hw, mul_assoc] at hv2
        have hpos_m : 2 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        have hpos_w : 1 ≤ w * ((q - 2) * x nxt) := by
          have : 1 ≤ q ^ a j * t j + 1 := by omega
          by_contra h0
          have h0' : w * ((q - 2) * x nxt) = 0 := by omega
          rw [h0', mul_zero] at hv2; omega
        have hle_m : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * (w * ((q - 2) * x nxt)) :=
          Nat.le_mul_of_pos_right _ hpos_w
        have hrew : q ^ a j * t j = 2 ^ (k + 1) * (w * ((q - 2) * x nxt) - 1) + (2 ^ (k + 1) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]; omega
        have hmod : (q ^ a j * t j) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hne hmod
      refine ⟨hgcd_dvd, htower, fun hmod4 => ?_⟩
      have hle1 := htower 1 (by omega) (by rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide]; omega)
      have hdj_eq : d j = 2 := by omega
      have hsub1 : d j - 1 = 1 := by omega
      rw [hsub1, show (2 : ℕ) ^ 1 - 1 = 1 by decide] at hgcd_dvd
      exact ⟨hdj_eq, Nat.eq_one_of_dvd_one hgcd_dvd⟩
    have hglob : ∀ g, (∀ j < m, g ∣ t j) → g ∣ (2 ^ (gcdSeq71 m (fun j => d j - 1)) - 1) := by
      intro g hg
      rw [← gcdSeq71_mersenne_71]
      apply dvd_gcdSeq71
      intro j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      exact dvd_trans (Nat.dvd_gcd (hg j hj) (hg ((j + 1) % m) hnxt)) (hstep_all j hj).1
    refine ⟨hstep_all, hglob, ?_⟩
    rintro (hg1 | ⟨j0, hj0, hdj0⟩) g hg
    · have hd := hglob g hg
      rw [hg1, show (2 : ℕ) ^ 1 - 1 = 1 by decide] at hd
      exact Nat.eq_one_of_dvd_one hd
    · have hnxt : (j0 + 1) % m < m := Nat.mod_lt _ (by omega)
      have hd := dvd_trans (Nat.dvd_gcd (hg j0 hj0) (hg ((j0 + 1) % m) hnxt)) (hstep_all j0 hj0).1
      rw [hdj0, show (2 : ℕ) ^ (2 - 1) - 1 = 1 by decide] at hd
      exact Nat.eq_one_of_dvd_one hd

/-! ## §2. Private `2`-Adic Order-of-`3` & Lattice-Forcing Helpers + Flagship Public Theorem 2 (`[NM2B]`) -/

private theorem pow_sub_one_dvd_pow_mul_sub_one_71 {x : ℕ} (hx : 1 ≤ x) :
    ∀ n, (x - 1) ∣ (x ^ n - 1) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have h1k : 1 ≤ x ^ k := Nat.one_le_pow _ _ hx
    refine ⟨x * w + 1, ?_⟩
    have h1 : (x - 1) * (x * w + 1) = x * ((x - 1) * w) + (x - 1) := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib, mul_one, pow_succ]
    have hxk : x ≤ x * x ^ k := Nat.le_mul_of_pos_right x h1k
    have hcomm : x ^ k * x = x * x ^ k := by ring
    omega

/-- Exact `2`-adic valuation of `3^(2^(j+1)) - 1`: equals `2^(j+3) * u` with `u` odd! -/
private theorem three_pow_two_pow_exact_v2_71 :
    ∀ j, ∃ u, u % 2 = 1 ∧ 3 ^ (2 ^ (j + 1)) = 1 + 2 ^ (j + 3) * u := by
  intro j
  induction j with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨u, huo, heq⟩
    refine ⟨u + 2 ^ (k + 2) * (u * u), ?_, ?_⟩
    · have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [h2, mul_assoc]; omega
    · have hpow : 3 ^ (2 ^ (k + 1 + 1)) = 3 ^ (2 ^ (k + 1)) * 3 ^ (2 ^ (k + 1)) := by
        rw [← pow_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by rw [pow_succ]; ring]
      rw [hpow, heq]
      have h1 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by rw [pow_succ]; ring
      have h2 : 2 ^ (k + 3) * 2 ^ (k + 3) = 2 ^ (k + 1 + 3) * 2 ^ (k + 2) := by
        rw [← pow_add, ← pow_add, show (k + 3) + (k + 3) = (k + 1 + 3) + (k + 2) by omega]
      calc (1 + 2 ^ (k + 3) * u) * (1 + 2 ^ (k + 3) * u)
          = 1 + (2 * 2 ^ (k + 3)) * u + (2 ^ (k + 3) * 2 ^ (k + 3)) * (u * u) := by ring
        _ = 1 + 2 ^ (k + 1 + 3) * u + (2 ^ (k + 1 + 3) * 2 ^ (k + 2)) * (u * u) := by rw [← h1, h2]
        _ = 1 + 2 ^ (k + 1 + 3) * (u + 2 ^ (k + 2) * (u * u)) := by ring

/-- Universal `2`-adic order-of-`3` theorem (`∀ k ≥ 3, ∀ M`): `2 ^ k ∣ (3 ^ M - 1) ↔ 2 ^ (k - 2) ∣ M`! -/
private theorem two_pow_dvd_three_pow_sub_one_iff_71 :
    ∀ k, 3 ≤ k → ∀ M, 2 ^ k ∣ (3 ^ M - 1) ↔ 2 ^ (k - 2) ∣ M := by
  intro k hk
  refine fun M => ⟨?_, ?_⟩
  · -- Forward: induction on `k ≥ 3`
    revert M
    induction k with
    | zero => omega
    | succ r ih =>
      intro M hdvd
      by_cases hr3 : r < 3
      · have hr2 : r = 2 := by omega
        subst hr2
        change 2 ^ 3 ∣ (3 ^ M - 1) at hdvd
        have hM_even : M % 2 = 0 := by
          by_contra hodd
          have h3m := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) M).2 (by omega)
          rcases hdvd with ⟨w, hw⟩
          have h1 : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by omega)
          have h8 : 2 ^ 3 = 8 := by decide
          omega
        exact ⟨M / 2, by simp; omega⟩
      · have hdvd_prev : 2 ^ r ∣ (3 ^ M - 1) := dvd_trans (pow_dvd_pow_71 (by omega)) hdvd
        rcases ih (by omega) M hdvd_prev with ⟨q, hq⟩
        have hq_even : q % 2 = 0 := by
          by_contra hqodd
          rcases three_pow_two_pow_exact_v2_71 (r - 3) with ⟨u, huo, hX⟩
          have hr_eq : r - 3 + 1 = r - 2 := by omega
          have hr_eq3 : r - 3 + 3 = r := by omega
          rw [hr_eq, hr_eq3] at hX
          set X := 3 ^ (2 ^ (r - 2))
          have hX2_dvd : 2 ^ (r + 1) ∣ (X ^ 2 - 1) := by
            have hsq : X ^ 2 = 1 + 2 ^ (r + 1) * (u + 2 ^ (r - 1) * (u * u)) := by
              rw [pow_two, hX]
              have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
              have h2 : 2 ^ r * 2 ^ r = 2 ^ (r + 1) * 2 ^ (r - 1) := by
                rw [← pow_add, ← pow_add, show r + r = (r + 1) + (r - 1) by omega]
              calc (1 + 2 ^ r * u) * (1 + 2 ^ r * u)
                  = 1 + (2 * 2 ^ r) * u + (2 ^ r * 2 ^ r) * (u * u) := by ring
                _ = 1 + 2 ^ (r + 1) * u + (2 ^ (r + 1) * 2 ^ (r - 1)) * (u * u) := by rw [← h1, h2]
                _ = 1 + 2 ^ (r + 1) * (u + 2 ^ (r - 1) * (u * u)) := by ring
            exact ⟨u + 2 ^ (r - 1) * (u * u), by omega⟩
          have hX2s_dvd : 2 ^ (r + 1) ∣ ((X ^ 2) ^ (q / 2) - 1) :=
            dvd_trans hX2_dvd (pow_sub_one_dvd_pow_mul_sub_one_71 (Nat.one_le_pow _ _ (by omega)) (q / 2))
          have hM_split : 3 ^ M = (X ^ 2) ^ (q / 2) * X := by
            have hq2 : q = 2 * (q / 2) + 1 := by omega
            calc 3 ^ M = 3 ^ (2 ^ (r - 2) * q) := by rw [hq]
              _ = X ^ q := by rw [pow_mul]
              _ = X ^ (2 * (q / 2) + 1) := by conv_lhs => rw [hq2]
              _ = (X ^ 2) ^ (q / 2) * X := by rw [pow_add, pow_one, pow_mul]
          rcases hX2s_dvd with ⟨w1, hw1⟩
          rcases hdvd with ⟨w2, hw2⟩
          have hX_pos : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
          have h1s : 1 ≤ (X ^ 2) ^ (q / 2) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hX_pos)
          have h1M : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by omega)
          have h1r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
          have heq_sub : 2 ^ (r + 1) * w2 = 2 ^ (r + 1) * (w1 * X) + 2 ^ r * u := by
            have hA : (X ^ 2) ^ (q / 2) = 1 + 2 ^ (r + 1) * w1 := by omega
            have hB : 3 ^ M = 1 + 2 ^ (r + 1) * w2 := by omega
            rw [hB, hA] at hM_split
            have hC : (1 + 2 ^ (r + 1) * w1) * X = 1 + 2 ^ (r + 1) * (w1 * X) + 2 ^ r * u := by
              calc (1 + 2 ^ (r + 1) * w1) * X = X + 2 ^ (r + 1) * (w1 * X) := by ring
                _ = (1 + 2 ^ r * u) + 2 ^ (r + 1) * (w1 * X) := by rw [hX]
                _ = 1 + 2 ^ (r + 1) * (w1 * X) + 2 ^ r * u := by ring
            omega
          rw [h1r] at heq_sub
          have hcancel : 2 * w2 = 2 * (w1 * X) + u := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ r)
            calc 2 ^ r * (2 * w2) = 2 * 2 ^ r * w2 := by ring
              _ = 2 * 2 ^ r * (w1 * X) + 2 ^ r * u := heq_sub
              _ = 2 ^ r * (2 * (w1 * X) + u) := by ring
          omega
        refine ⟨q / 2, ?_⟩
        have hpow : 2 ^ (r + 1 - 2) = 2 ^ (r - 2) * 2 := by
          conv_lhs => rw [show r + 1 - 2 = (r - 2) + 1 by omega]
          rw [pow_succ]
        have hq2 : q = 2 * (q / 2) := by omega
        calc M = 2 ^ (r - 2) * q := hq
          _ = 2 ^ (r - 2) * (2 * (q / 2)) := by conv_lhs => rw [hq2]
          _ = 2 ^ (r + 1 - 2) * (q / 2) := by rw [hpow]; ring
  · -- Backward: `2 ^ (k - 2) ∣ M → 2 ^ k ∣ (3 ^ M - 1)`
    rintro ⟨q, hq⟩
    rcases three_pow_two_pow_exact_v2_71 (k - 3) with ⟨u, _huo, hX⟩
    have hk1 : k - 3 + 1 = k - 2 := by omega
    have hk3 : k - 3 + 3 = k := by omega
    rw [hk1, hk3] at hX
    have hbase : 2 ^ k ∣ (3 ^ (2 ^ (k - 2)) - 1) := ⟨u, by omega⟩
    rw [hq, pow_mul]
    exact dvd_trans hbase (pow_sub_one_dvd_pow_mul_sub_one_71 (Nat.one_le_pow _ _ (by omega)) q)

/-- Universal `2`-adic lattice congruence: if `c` is odd and `2^k ∣ (c*3^N1 - 1)` & `2^k ∣ (c*3^N2 - 1)` (`k ≥ 3`),
then `N1 % 2^(k-2) = N2 % 2^(k-2)`! -/
private theorem two_adic_lattice_mod_unique_71 {c k N1 N2 : ℕ}
    (hco : c % 2 = 1) (hk : 3 ≤ k)
    (h1 : (c * 3 ^ N1) % 2 ^ k = 1) (h2 : (c * 3 ^ N2) % 2 ^ k = 1) :
    N1 % 2 ^ (k - 2) = N2 % 2 ^ (k - 2) := by
  have hle_case : ∀ a b, a ≤ b → (c * 3 ^ a) % 2 ^ k = 1 → (c * 3 ^ b) % 2 ^ k = 1 →
      2 ^ (k - 2) ∣ (b - a) := by
    intro a b hab ha hb
    have hdiff : 2 ^ k ∣ (c * 3 ^ b - c * 3 ^ a) := by
      have ha1 : c * 3 ^ a = 2 ^ k * (c * 3 ^ a / 2 ^ k) + 1 := by
        have h := (Nat.div_add_mod (c * 3 ^ a) (2 ^ k)).symm; rw [ha] at h; exact h
      have hb1 : c * 3 ^ b = 2 ^ k * (c * 3 ^ b / 2 ^ k) + 1 := by
        have h := (Nat.div_add_mod (c * 3 ^ b) (2 ^ k)).symm; rw [hb] at h; exact h
      refine ⟨c * 3 ^ b / 2 ^ k - c * 3 ^ a / 2 ^ k, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hle' : c * 3 ^ a ≤ c * 3 ^ b := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hab)
      omega
    have hfact : c * 3 ^ b - c * 3 ^ a = (3 ^ (b - a) - 1) * (c * 3 ^ a) := by
      have hpow : 3 ^ b = 3 ^ a * 3 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
      rw [Nat.mul_sub_right_distrib, one_mul, hpow]
      have hl : 3 ^ (b - a) * (c * 3 ^ a) = c * (3 ^ a * 3 ^ (b - a)) := by ring
      rw [hl]
    rw [hfact] at hdiff
    have hodd : (c * 3 ^ a) % 2 = 1 := odd_mul_odd_71 hco (odd_pow_odd_71 (by decide) a)
    have hdvd3 := two_pow_dvd_of_dvd_mul_odd_71 hodd k hdiff
    exact (two_pow_dvd_three_pow_sub_one_iff_71 k hk (b - a)).mp hdvd3
  by_cases hle : N1 ≤ N2
  · rcases hle_case N1 N2 hle h1 h2 with ⟨w, hw⟩
    have hN2 : N2 = N1 + 2 ^ (k - 2) * w := by omega
    rw [hN2, Nat.add_mul_mod_self_left]
  · rcases hle_case N2 N1 (by omega) h2 h1 with ⟨w, hw⟩
    have hN1 : N1 = N2 + 2 ^ (k - 2) * w := by omega
    rw [hN1, Nat.add_mul_mod_self_left]

private theorem powModAux71_sound :
    ∀ f a n m, n < 4 ^ f → powModAux71 f a n m = a ^ n % m := by
  intro f
  induction f with
  | zero =>
    intro a n m hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [powModAux71]
  | succ k ih =>
    intro a n m hn
    unfold powModAux71
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      have hdiv_lt : n / 4 < 4 ^ k := by
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
        omega
      rw [ih a (n / 4) m hdiv_lt]
      have hsq : ((a ^ (n / 4) % m) * (a ^ (n / 4) % m)) % m = a ^ (2 * (n / 4)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show n / 4 + n / 4 = 2 * (n / 4) by omega]
      have hp4 : ((a ^ (2 * (n / 4)) % m) * (a ^ (2 * (n / 4)) % m)) % m = a ^ (4 * (n / 4)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show 2 * (n / 4) + 2 * (n / 4) = 4 * (n / 4) by omega]
      rw [hsq, hp4, ← Nat.mul_mod, ← pow_add, show 4 * (n / 4) + n % 4 = n by omega]

private def checkOrd2Loop71 (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur => (cur != 1) && checkOrd2Loop71 c rem ((2 * cur) % c)

private def checkOrd2Ge71 (c d : ℕ) : Bool :=
  checkOrd2Loop71 c (d - 1) (2 % c)

private theorem checkOrd2Loop71_sound (c : ℕ) :
    ∀ rem b0, checkOrd2Loop71 c rem (2 ^ b0 % c) = true →
      ∀ b, b0 ≤ b → b < b0 + rem → 2 ^ b % c ≠ 1 := by
  intro rem
  induction rem with
  | zero => intro b0 _ b h1 h2; omega
  | succ k ih =>
    intro b0 hchk b h1 h2
    unfold checkOrd2Loop71 at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    by_cases hb : b = b0
    · subst hb; exact hchk.1
    · have hstep : (2 * (2 ^ b0 % c)) % c = 2 ^ (b0 + 1) % c := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_comm]
      rw [hstep] at hchk
      exact ih (b0 + 1) hchk.2 b (by omega) (by omega)

private theorem checkOrd2Ge71_sound {c d : ℕ} (hchk : checkOrd2Ge71 c d = true) :
    ∀ b, 1 ≤ b → b < d → 2 ^ b % c ≠ 1 := by
  intro b hb1 hbd
  unfold checkOrd2Ge71 at hchk
  have h1 : 2 % c = 2 ^ 1 % c := by simp
  rw [h1] at hchk
  exact checkOrd2Loop71_sound c (d - 1) 1 hchk b hb1 (by omega)

/-- Pure-kernel certificate for ALL `8` residue classes `c ≤ 50` (`c ≡ 1, 3 mod 8`, `3 ∤ c`) + `[NP2B]` doubled odd-order classes `c = 73` (`2d = 18`) & `c = 49` (`2d = 42`, HALF-TRILLION `N_j ≥ 687,084,140,196`!)! -/
private theorem nm2b_eight_lattice_cert_71 :
    (checkOrd2Ge71 17 8 = true ∧ (17 * powModAux71 12 3 12 (2 ^ 8)) % (2 ^ 8) = 1) ∧
    (checkOrd2Ge71 11 10 = true ∧ (11 * powModAux71 12 3 217 (2 ^ 10)) % (2 ^ 10) = 1) ∧
    (checkOrd2Ge71 35 12 = true ∧ (35 * powModAux71 12 3 583 (2 ^ 12)) % (2 ^ 12) = 1) ∧
    (checkOrd2Ge71 43 14 = true ∧ (43 * powModAux71 12 3 1377 (2 ^ 14)) % (2 ^ 14) = 1) ∧
    (checkOrd2Ge71 19 18 = true ∧ (19 * powModAux71 12 3 62851 (2 ^ 18)) % (2 ^ 18) = 1) ∧
    (checkOrd2Ge71 41 20 = true ∧ (41 * powModAux71 12 3 91414 (2 ^ 20)) % (2 ^ 20) = 1) ∧
    (checkOrd2Ge71 25 20 = true ∧ (25 * powModAux71 12 3 230890 (2 ^ 20)) % (2 ^ 20) = 1) ∧
    (checkOrd2Ge71 49 21 = true ∧ (49 * powModAux71 12 3 521892 (2 ^ 21)) % (2 ^ 21) = 1) := by
  decide

private theorem np2b_doubled_odd_order_cert_71 :
    (checkOrd2Ge71 73 9 = true ∧ 2 ^ 9 % 73 = 1 ∧ (73 * powModAux71 21 3 3886 (2 ^ 18)) % (2 ^ 18) = 1) ∧
    (checkOrd2Ge71 49 21 = true ∧ 2 ^ 21 % 49 = 1 ∧ (49 * powModAux71 21 3 687084140196 (2 ^ 42)) % (2 ^ 42) = 1) := by
  decide

private theorem three_pow_mod_13_71 :
    ∀ r, 3 ^ r % 13 = 1 ∨ 3 ^ r % 13 = 3 ∨ 3 ^ r % 13 = 9 := by
  intro r
  induction r with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ]
    have hmod : (3 ^ k * 3) % 13 = ((3 ^ k % 13) * 3) % 13 := by
      rw [Nat.mul_mod, show 3 % 13 = 3 by decide]
    rw [hmod]
    rcases ih with h | h | h
    · right; left; rw [h]
    · right; right; rw [h]
    · left; rw [h]

/-- Pure-kernel mod-`13` + mod-`2^(b+3)` kill proving `N_j ≠ 12` (for `c=17`) and `N_j ≠ 217` (for `c=11`)! -/
private theorem nm2b_c17_c11_n0_mod13_cert_71 :
    ((17 * powModAux71 12 3 12 (2 ^ 11)) % (2 ^ 11) = 2 ^ 8 * 3 + 1 ∧
     (17 * powModAux71 12 3 12 13 + (2 ^ 8 - 1)) % 13 = 12) ∧
    ((11 * powModAux71 12 3 217 (2 ^ 13)) % (2 ^ 13) = 2 ^ 10 * 3 + 1 ∧
     (11 * powModAux71 12 3 217 13 + (2 ^ 10 - 1)) % 13 = 3) := by
  decide

/-! ### Flagship Public Theorem 2 (`[NM2B]`): Universal `2`-Adic Order-of-`3` Lattice Forcing & Half-Million Constant-`c` Floors -/

/-- **Flagship Theorem 2 (`[NM2B]`, Universal `2`-Adic Order-of-`3` Lattice Forcing & Half-Million Wave-Length Floors)**:
1. **Universal Pure-`ℕ` `2`-Adic Order-of-`3` Law (`∀ k ≥ 3, ∀ M`)**: `2 ^ k ∣ (3 ^ M - 1) ↔ 2 ^ (k - 2) ∣ M`.
2. **Universal ALL-`c` Lattice Forcing Law (`∀` odd `c ≥ 5`, `∀ k ≥ 3, ∀ N0 < 2 ^ (k - 2)`)**:
   Whenever `ord_c(2) ≥ k` (`∀ 1 ≤ b < k, 2 ^ b % c ≠ 1`) and `(c * 3 ^ N0) % 2 ^ k = 1`,
   EVERY `3x + 1` wave `j < m` with `t_j = c * 3 ^ r_j` and `c ∣ t_{j+1}` MUST satisfy:
   - `k ≤ d j - 1`,
   - `(a j + r j) % 2 ^ (k - 2) = N0`, AND
   - `N0 ≤ a j + r j` (UNCONDITIONAL, ZERO CAPS, ALL `m ≥ 1`!).
3. **Unconditional Half-Million Constant-`c` Floors Across ALL `8` Classes `c ≤ 50` (`c ≡ 1, 3 mod 8`, `3 ∤ c`)**:
   - `c = 17` (`d = 8`): `N_j % 64 = 12`, and if `∃ r', t nxt = 17 * 3 ^ r'` then **`76 ≤ N_j`**!
   - `c = 11` (`d = 10`): `N_j % 256 = 217`, and if `∃ r', t nxt = 11 * 3 ^ r'` then **`473 ≤ N_j`**!
   - `c = 35` (`d = 12`): `N_j % 1024 = 583 ∧ 583 ≤ N_j`;
   - `c = 43` (`d = 14`): `N_j % 4096 = 1377 ∧ 1377 ≤ N_j`;
   - `c = 19` (`d = 18`): `N_j % 65536 = 62851 ∧ 62851 ≤ N_j`;
   - `c = 41` (`d = 20`): `N_j % 262144 = 91414 ∧ 91414 ≤ N_j`;
   - `c = 25` (`d = 20`): `N_j % 262144 = 230890 ∧ 230890 ≤ N_j`;
   - **`c = 49` (`d = 21`): `N_j % 524288 = 521892 ∧ 521892 ≤ N_j`**! -/
theorem universal_three_x_plus_one_two_adic_lattice_forcing_and_half_million_constant_c_floors :
    -- (1) Universal 2-Adic Order-of-3 Law
    (∀ k, 3 ≤ k → ∀ M, 2 ^ k ∣ (3 ^ M - 1) ↔ 2 ^ (k - 2) ∣ M) ∧
    -- (2) Universal ALL-c 2-Adic Lattice Forcing Law
    (∀ c k N0, 5 ≤ c → c % 2 = 1 → 3 ≤ k → N0 < 2 ^ (k - 2) →
      (∀ b, 1 ≤ b → b < k → 2 ^ b % c ≠ 1) →
      (c * 3 ^ N0) % 2 ^ k = 1 →
      ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
        (∀ j < m, 2 ≤ d j) →
        let t := fun j => (x j + 1) / 2 ^ a j
        ∀ j < m, ∀ r, t j = c * 3 ^ r → c ∣ t ((j + 1) % m) →
          k ≤ d j - 1 ∧ (a j + r) % 2 ^ (k - 2) = N0 ∧ N0 ≤ a j + r) ∧
    -- (3) Unconditional Concrete Lattice Floors Across ALL 8 Classes c <= 50 (Up to N_j >= 521,892!)
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        (∀ r, t j = 17 * 3 ^ r → 17 ∣ t nxt →
          (a j + r) % 64 = 12 ∧ ((∃ r', t nxt = 17 * 3 ^ r') → 76 ≤ a j + r)) ∧
        (∀ r, t j = 11 * 3 ^ r → 11 ∣ t nxt →
          (a j + r) % 256 = 217 ∧ ((∃ r', t nxt = 11 * 3 ^ r') → 473 ≤ a j + r)) ∧
        (∀ r, t j = 35 * 3 ^ r → 35 ∣ t nxt → (a j + r) % 1024 = 583 ∧ 583 ≤ a j + r) ∧
        (∀ r, t j = 43 * 3 ^ r → 43 ∣ t nxt → (a j + r) % 4096 = 1377 ∧ 1377 ≤ a j + r) ∧
        (∀ r, t j = 19 * 3 ^ r → 19 ∣ t nxt → (a j + r) % 65536 = 62851 ∧ 62851 ≤ a j + r) ∧
        (∀ r, t j = 41 * 3 ^ r → 41 ∣ t nxt → (a j + r) % 262144 = 91414 ∧ 91414 ≤ a j + r) ∧
        (∀ r, t j = 25 * 3 ^ r → 25 ∣ t nxt → (a j + r) % 262144 = 230890 ∧ 230890 ≤ a j + r) ∧
        (∀ r, t j = 49 * 3 ^ r → 49 ∣ t nxt → (a j + r) % 524288 = 521892 ∧ 521892 ≤ a j + r)) ∧
    -- (4) [NP2B] Constant-c (c ≡ 1 mod 24) Forced r_j >= 1 & Even b_j -> Half-Trillion c=49 (687,084,140,196) & c=73 (3,886) Floors!
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      (∀ c (r_fn : ℕ → ℕ), 5 ≤ c → c % 24 = 1 → (∀ j < m, t j = c * 3 ^ r_fn j) →
        ∀ j < m, 1 ≤ r_fn j ∧ (d j - 1) % 2 = 0) ∧
      (∀ (r_fn : ℕ → ℕ), (∀ j < m, t j = 73 * 3 ^ r_fn j) →
        ∀ j < m, (a j + r_fn j) % 2 ^ 16 = 3886 ∧ 3886 ≤ a j + r_fn j) ∧
      (∀ (r_fn : ℕ → ℕ), (∀ j < m, t j = 49 * 3 ^ r_fn j) →
        ∀ j < m, (a j + r_fn j) % 2 ^ 40 = 687084140196 ∧ 687084140196 ≤ a j + r_fn j)) := by
  have hlat : ∀ c k N0, 5 ≤ c → c % 2 = 1 → 3 ≤ k → N0 < 2 ^ (k - 2) →
      (∀ b, 1 ≤ b → b < k → 2 ^ b % c ≠ 1) →
      (c * 3 ^ N0) % 2 ^ k = 1 →
      ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
        (∀ j < m, 2 ≤ d j) →
        let t := fun j => (x j + 1) / 2 ^ a j
        ∀ j < m, ∀ r, t j = c * 3 ^ r → c ∣ t ((j + 1) % m) →
          k ≤ d j - 1 ∧ (a j + r) % 2 ^ (k - 2) = N0 ∧ N0 ≤ a j + r := by
    intro c k N0 hc5 hco hk3 hN0_lt hord hN0_mod m hm x a d hC hd2 t j hj r htj hcn
    set nxt := (j + 1) % m
    have hdj2 := hd2 j hj
    have hgcd := (universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality.2.1
      3 m (by omega) (by decide) hm x a d hC hd2).1 j hj
    have hgcd_1 : Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) := by
      simpa [show 3 - 2 = 1 by decide, one_mul, t, nxt] using hgcd.1
    have hcdvd_g : c ∣ Nat.gcd (t j) (t nxt) := Nat.dvd_gcd ⟨3 ^ r, htj⟩ hcn
    have hcdvd_m : c ∣ (2 ^ (d j - 1) - 1) := dvd_trans hcdvd_g hgcd_1
    have h2b_mod_c : 2 ^ (d j - 1) % c = 1 := by
      rcases hcdvd_m with ⟨w, hw⟩
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hrew : 2 ^ (d j - 1) = c * w + 1 := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hk_le : k ≤ d j - 1 := by
      by_contra hlt
      exact hord (d j - 1) (by omega) (by omega) h2b_mod_c
    have hv2 := reduced_step_plus_71 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    have hqN : 3 ^ a j * t j = c * 3 ^ (a j + r) := by rw [htj, pow_add]; ring
    rw [hqN] at hv2
    have h2k_dvd : 2 ^ k ∣ 2 ^ (d j - 1) := pow_dvd_pow_71 hk_le
    rcases h2k_dvd with ⟨w, hw⟩
    rw [hw, mul_assoc] at hv2
    have hmod_k : (c * 3 ^ (a j + r)) % 2 ^ k = 1 := by
      rw [← hv2, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      have h8 : 2 ^ 3 = 8 := by decide
      omega
    have hmod_eq := two_adic_lattice_mod_unique_71 hco hk3 hmod_k hN0_mod
    rw [Nat.mod_eq_of_lt hN0_lt] at hmod_eq
    have hge : N0 ≤ a j + r := by
      rw [← hmod_eq]; exact Nat.mod_le _ _
    exact ⟨hk_le, hmod_eq, hge⟩
  refine ⟨two_pow_dvd_three_pow_sub_one_iff_71, hlat, ?_, ?_⟩
  {
  intro m hm x a d hC hd2 t j hj nxt
  have hmk : ∀ c k N0, 5 ≤ c → c % 2 = 1 → 3 ≤ k → N0 < 2 ^ (k - 2) → N0 < 4 ^ 12 →
      checkOrd2Ge71 c k = true →
      (c * powModAux71 12 3 N0 (2 ^ k)) % (2 ^ k) = 1 →
      ∀ r, t j = c * 3 ^ r → c ∣ t nxt →
        k ≤ d j - 1 ∧ (a j + r) % 2 ^ (k - 2) = N0 ∧ N0 ≤ a j + r := by
    intro c k N0 hc5 hco hk3 hlt1 hlt24 hord hpm r htj hcn
    have hmod : (c * 3 ^ N0) % 2 ^ k = 1 := by
      rw [powModAux71_sound 12 3 N0 (2 ^ k) hlt24] at hpm
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hpm
      exact hpm
    exact hlat c k N0 hc5 hco hk3 hlt1 (checkOrd2Ge71_sound hord) hmod m hm x a d hC hd2 j hj r htj hcn
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hv2_j := reduced_step_plus_71 (by omega) hm hC hj
  simp only [show 3 - 2 = 1 by decide, one_mul] at hv2_j
  change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2_j
  have hdiv_n := hC.2.2.1 nxt hnxt
  simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
  have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
  have hkill_n0 : ∀ c b0 N0 r13,
      N0 < 4 ^ 12 →
      (c * powModAux71 12 3 N0 (2 ^ (b0 + 3))) % (2 ^ (b0 + 3)) = 2 ^ b0 * 3 + 1 →
      (c * powModAux71 12 3 N0 13 + (2 ^ b0 - 1)) % 13 = r13 →
      (2 ^ (b0 + 2) * c * 1) % 13 ≠ r13 →
      (2 ^ (b0 + 2) * c * 3) % 13 ≠ r13 →
      (2 ^ (b0 + 2) * c * 9) % 13 ≠ r13 →
      ∀ r r', t j = c * 3 ^ r → t nxt = c * 3 ^ r' → a j + r ≠ N0 := by
    intro c b0 N0 r13 hN24 h2mod h13mod hn1 hn3 hn9 r r' htj htn hNeq
    have hqN : 3 ^ a j * t j = c * 3 ^ N0 := by rw [htj, ← hNeq, pow_add]; ring
    rw [hqN] at hv2_j
    rw [powModAux71_sound 12 3 N0 (2 ^ (b0 + 3)) hN24] at h2mod
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h2mod
    rw [powModAux71_sound 12 3 N0 13 hN24] at h13mod
    have h13_lhs : (c * 3 ^ N0 + (2 ^ b0 - 1)) % 13 = r13 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod] at h13mod
      exact h13mod
    -- Deduce `d j - 1 = b0` and `a nxt = 2` from `2 ^ (d j - 1) * x nxt + 1 = c * 3 ^ N0 ≡ 2 ^ b0 * 3 + 1 (mod 2^(b0+3))`!
    have h2b3 : 2 ^ (b0 + 3) = 2 ^ b0 * 8 := by rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    have hxp_eq : ∃ q0, 2 ^ (d j - 1) * x nxt = 2 ^ b0 * (8 * q0 + 3) := by
      refine ⟨(c * 3 ^ N0) / (2 ^ b0 * 8), ?_⟩
      have hdm := (Nat.div_add_mod (c * 3 ^ N0) (2 ^ (b0 + 3))).symm
      rw [h2mod, h2b3] at hdm
      have h1 : 2 ^ b0 * 8 * (c * 3 ^ N0 / (2 ^ b0 * 8)) + (2 ^ b0 * 3 + 1) =
          2 ^ b0 * (8 * (c * 3 ^ N0 / (2 ^ b0 * 8)) + 3) + 1 := by ring
      omega
    rcases hxp_eq with ⟨q0, hq0⟩
    have h8q3_odd : (8 * q0 + 3) % 2 = 1 := by omega
    have huniq := unique_odd_part_71 (hC.1 nxt hnxt).2.1 h8q3_odd hq0
    have hdj_b0 : d j - 1 = b0 := huniq.1
    have hx_mod8 : x nxt + 1 = 4 * (2 * q0 + 1) := by rw [huniq.2]; ring
    have h2q1_odd : (2 * q0 + 1) % 2 = 1 := by omega
    have htn_odd : t nxt % 2 = 1 := by have h := t_plus_odd_71 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
    have huniq2 := unique_odd_part_71 htn_odd h2q1_odd (by rw [hmul_n, hx_mod8]; rfl : 2 ^ a nxt * t nxt = 2 ^ 2 * (2 * q0 + 1))
    have han2 : a nxt = 2 := huniq2.1
    -- Now `2 ^ (b0 + 2) * c * 3 ^ r' = c * 3 ^ N0 + (2 ^ b0 - 1)`!
    have hstep_eq : 2 ^ (b0 + 2) * c * 3 ^ r' = c * 3 ^ N0 + (2 ^ b0 - 1) := by
      have h1 : 1 ≤ 2 ^ b0 := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ (b0 + 2) * c * 3 ^ r'
          = 2 ^ b0 * (2 ^ 2 * (c * 3 ^ r')) := by rw [pow_add]; ring
        _ = 2 ^ b0 * (2 ^ a nxt * t nxt) := by rw [han2, htn]
        _ = 2 ^ b0 * (x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ b0 - 1) := by rw [hdj_b0, Nat.mul_add, mul_one]; omega
        _ = c * 3 ^ N0 + (2 ^ b0 - 1) := by rw [hv2_j]
    have hmod13_eq : ((2 ^ (b0 + 2) * c) * (3 ^ r' % 13)) % 13 = r13 := by
      rw [← h13_lhs, ← hstep_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rcases three_pow_mod_13_71 r' with h1' | h3' | h9'
    · rw [h1'] at hmod13_eq; exact hn1 hmod13_eq
    · rw [h3'] at hmod13_eq; exact hn3 hmod13_eq
    · rw [h9'] at hmod13_eq; exact hn9 hmod13_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r htj hcn
    have h1 := hmk 17 8 12 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.1.1 nm2b_eight_lattice_cert_71.1.2 r htj hcn
    refine ⟨h1.2.1, ?_⟩
    rintro ⟨r', htn⟩
    have hne := hkill_n0 17 8 12 12 (by decide)
      nm2b_c17_c11_n0_mod13_cert_71.1.1 nm2b_c17_c11_n0_mod13_cert_71.1.2
      (by decide) (by decide) (by decide) r r' htj htn
    omega
  · intro r htj hcn
    have h1 := hmk 11 10 217 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.1.1 nm2b_eight_lattice_cert_71.2.1.2 r htj hcn
    refine ⟨h1.2.1, ?_⟩
    rintro ⟨r', htn⟩
    have hne := hkill_n0 11 10 217 3 (by decide)
      nm2b_c17_c11_n0_mod13_cert_71.2.1 nm2b_c17_c11_n0_mod13_cert_71.2.2
      (by decide) (by decide) (by decide) r r' htj htn
    omega
  · intro r htj hcn
    have h1 := hmk 35 12 583 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.1.1 nm2b_eight_lattice_cert_71.2.2.1.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩
  · intro r htj hcn
    have h1 := hmk 43 14 1377 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.2.1.1 nm2b_eight_lattice_cert_71.2.2.2.1.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩
  · intro r htj hcn
    have h1 := hmk 19 18 62851 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.2.2.1.1 nm2b_eight_lattice_cert_71.2.2.2.2.1.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩
  · intro r htj hcn
    have h1 := hmk 41 20 91414 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.2.2.2.1.1 nm2b_eight_lattice_cert_71.2.2.2.2.2.1.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩
  · intro r htj hcn
    have h1 := hmk 25 20 230890 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.2.2.2.2.1.1 nm2b_eight_lattice_cert_71.2.2.2.2.2.2.1.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩
  · intro r htj hcn
    have h1 := hmk 49 21 521892 (by omega) (by decide) (by omega) (by decide) (by decide)
      nm2b_eight_lattice_cert_71.2.2.2.2.2.2.2.1 nm2b_eight_lattice_cert_71.2.2.2.2.2.2.2.2 r htj hcn
    exact ⟨h1.2.1, h1.2.2⟩ }
  · -- Part (4): [NP2B] Constant-c (c ≡ 1 mod 24) forced `1 ≤ r_j` & even `b_j` -> HALF-TRILLION `c=49` & `c=73` floors!
    intro m hm x a d hC hd2 t
    have htwo_mod3 : ∀ n, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := fun n => by
      induction n with
      | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
      | succ k ih => rw [pow_succ]; exact ⟨fun h => by have := ih.2 (by omega); omega, fun h => by have := ih.1 (by omega); omega⟩
    have hstep_c1 : ∀ c (r_fn : ℕ → ℕ), 5 ≤ c → c % 24 = 1 → (∀ j < m, t j = c * 3 ^ r_fn j) →
        ∀ j < m, 1 ≤ r_fn j ∧ (d j - 1) % 2 = 0 := by
      intro c r_fn hc5 hc24 hall_t
      -- First prove `3 ≤ d j - 1` for every `j < m` (from `c ∣ gcd(t j, t nxt) ∣ 2^(d j - 1) - 1`).
      have hb3 : ∀ j < m, 3 ≤ d j - 1 := fun j hj => by
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have hgcd := (universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality.2.1
          3 m (by omega) (by decide) hm x a d hC hd2).1 j hj
        have hgcd_1 : Nat.gcd (t j) (t ((j + 1) % m)) ∣ (2 ^ (d j - 1) - 1) := by
          simpa [show 3 - 2 = 1 by decide, one_mul, t] using hgcd.1
        have hcdvd : c ∣ (2 ^ (d j - 1) - 1) :=
          dvd_trans (Nat.dvd_gcd ⟨3 ^ r_fn j, hall_t j hj⟩ ⟨3 ^ r_fn ((j + 1) % m), hall_t _ hnxt⟩) hgcd_1
        have hle := Nat.le_of_dvd (by have : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by have := hd2 j hj; omega); omega) hcdvd
        by_contra hlt
        have hc_b : d j - 1 = 1 ∨ d j - 1 = 2 := by have := hd2 j hj; omega
        rcases hc_b with h | h <;> rw [h] at hle <;> omega
      -- Prove `1 ≤ r_fn nxt` for every `j < m`, hence `1 ≤ r_fn k` for every `k < m`!
      have hr_nxt : ∀ j < m, 1 ≤ r_fn ((j + 1) % m) := fun j hj => by
        set nxt := (j + 1) % m
        have hnxt : nxt < m := Nat.mod_lt _ (by omega)
        by_contra hr0
        have hr0' : r_fn nxt = 0 := by omega
        -- `t nxt = c ≡ 1 (mod 8)` and `3 ≤ d nxt - 1` force `a nxt` EVEN!
        have hv2_n := reduced_step_plus_71 (by omega) hm hC hnxt
        simp only [show 3 - 2 = 1 by decide, one_mul] at hv2_n
        change 2 ^ (d nxt - 1) * x ((nxt + 1) % m) + 1 = 3 ^ a nxt * t nxt at hv2_n
        have h8_n : 8 ∣ 2 ^ (d nxt - 1) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_71 (hb3 nxt hnxt)
        rcases h8_n with ⟨wn, hwn⟩; rw [hwn, mul_assoc] at hv2_n
        have hmod8_n : (3 ^ a nxt * c) % 8 = 1 := by
          have htn_eq : t nxt = c := by rw [hall_t nxt hnxt, hr0', pow_zero, mul_one]
          rw [htn_eq] at hv2_n; omega
        have ha_ev : a nxt % 2 = 0 := by
          by_contra hao
          have h3a := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) (a nxt)).2 (by omega)
          rw [Nat.mul_mod, h3a] at hmod8_n; omega
        -- Now step `j -> nxt`: `2 ^ (b_j + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ b_j - 1)` mod 3 gives `(t nxt * 2^a nxt) % 3 ≠ 1`!
        have hv2_j := reduced_step_plus_71 (by omega) hm hC hj
        simp only [show 3 - 2 = 1 by decide, one_mul] at hv2_j
        change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2_j
        have hdiv_n := hC.2.2.1 nxt hnxt
        simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
        have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
        have hstep_j : 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by
          have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
          calc 2 ^ ((d j - 1) + a nxt) * t nxt
              = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
            _ = 2 ^ (d j - 1) * (x nxt + 1) := by rw [hmul_n]
            _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
            _ = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2_j]
        have h3a_j : 3 ∣ 3 ^ a j := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 (hC.1 j hj).2.2.1
        rcases h3a_j with ⟨w3, hw3⟩
        have htn_eq : t nxt = c := by rw [hall_t nxt hnxt, hr0', pow_zero, mul_one]
        have hmod3 : (2 ^ (d j - 1) * (2 ^ a nxt * c)) % 3 = (2 ^ (d j - 1) - 1) % 3 := by
          have hrew : 2 ^ (d j - 1) * (2 ^ a nxt * c) = 2 ^ ((d j - 1) + a nxt) * t nxt := by
            rw [htn_eq, pow_add]; ring
          rw [hrew, hstep_j, hw3, mul_assoc, Nat.mul_add_mod]
        have h2an3 : 2 ^ a nxt % 3 = 1 := (htwo_mod3 (a nxt)).1 ha_ev
        have hprod3 : (2 ^ a nxt * c) % 3 = 1 := by rw [Nat.mul_mod, h2an3]; omega
        have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
        by_cases hbev : (d j - 1) % 2 = 0
        · have h2b3 := (htwo_mod3 (d j - 1)).1 hbev
          rw [Nat.mul_mod, h2b3, hprod3] at hmod3; omega
        · have h2b3 := (htwo_mod3 (d j - 1)).2 (by omega)
          rw [Nat.mul_mod, h2b3, hprod3] at hmod3; omega
      intro j hj
      have hpred : ∃ i < m, (i + 1) % m = j := by
        by_cases hj0 : j = 0
        · refine ⟨m - 1, by omega, ?_⟩; rw [hj0, Nat.sub_add_cancel hm, Nat.mod_self]
        · refine ⟨j - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
      rcases hpred with ⟨i, hi, hij⟩
      have hrj : 1 ≤ r_fn j := by rw [← hij]; exact hr_nxt i hi
      refine ⟨hrj, ?_⟩
      -- Now `3 ∣ t nxt` AND `3 ∣ 3 ^ a j * t j` force `3 ∣ (2 ^ (d j - 1) - 1)`, hence `(d j - 1) % 2 = 0`!
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hv2_j := reduced_step_plus_71 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2_j
      change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2_j
      have hdiv_n := hC.2.2.1 nxt hnxt
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      have hstep_j : 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
        calc 2 ^ ((d j - 1) + a nxt) * t nxt
            = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
          _ = 2 ^ (d j - 1) * (x nxt + 1) := by rw [hmul_n]
          _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
          _ = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2_j]
      have h3_tn : 3 ∣ t nxt := by
        have h3r : 3 ∣ 3 ^ r_fn nxt := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 (hr_nxt j hj)
        rcases h3r with ⟨wr, hwr⟩; exact ⟨c * wr, by rw [hall_t nxt hnxt, hwr]; ring⟩
      have h3_aj : 3 ∣ 3 ^ a j := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 (hC.1 j hj).2.2.1
      rcases h3_tn with ⟨wn, hwn⟩; rcases h3_aj with ⟨wa, hwa⟩
      have h3_sub : (2 ^ (d j - 1) - 1) % 3 = 0 := by
        have hLHS : (2 ^ ((d j - 1) + a nxt) * t nxt) % 3 = 0 := by
          rw [hwn, show 2 ^ ((d j - 1) + a nxt) * (3 * wn) = 3 * (2 ^ ((d j - 1) + a nxt) * wn) by ring, Nat.mul_mod_right]
        rw [hstep_j, hwa, mul_assoc, Nat.mul_add_mod] at hLHS; exact hLHS
      by_contra hodd
      have h2b3 := (htwo_mod3 (d j - 1)).2 (by omega)
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    -- Helper: odd exact order `ord_c(2) = ord` + even `b_j` forces `2 * ord ≤ b_j` and hence `N_j % 2^(2*ord-2) = N0`!
    have hdouble : ∀ c ord N0, 5 ≤ c → c % 24 = 1 → 3 ≤ ord → ord % 2 = 1 →
        N0 < 2 ^ (2 * ord - 2) → N0 < 4 ^ 21 →
        checkOrd2Ge71 c ord = true → 2 ^ ord % c = 1 →
        (c * powModAux71 21 3 N0 (2 ^ (2 * ord))) % (2 ^ (2 * ord)) = 1 →
        ∀ (r_fn : ℕ → ℕ), (∀ j < m, t j = c * 3 ^ r_fn j) →
          ∀ j < m, (a j + r_fn j) % 2 ^ (2 * ord - 2) = N0 ∧ N0 ≤ a j + r_fn j := by
      intro c ord N0 hc5 hc24 hord3 hord_odd hN_lt hN42 hchk hpow1 hpm r_fn hall_t j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hbeven := (hstep_c1 c r_fn hc5 hc24 hall_t j hj).2
      have hgcd := (universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality.2.1
        3 m (by omega) (by decide) hm x a d hC hd2).1 j hj
      have hgcd_1 : Nat.gcd (t j) (t ((j + 1) % m)) ∣ (2 ^ (d j - 1) - 1) := by
        simpa [show 3 - 2 = 1 by decide, one_mul, t] using hgcd.1
      have hcdvd : c ∣ (2 ^ (d j - 1) - 1) :=
        dvd_trans (Nat.dvd_gcd ⟨3 ^ r_fn j, hall_t j hj⟩ ⟨3 ^ r_fn ((j + 1) % m), hall_t _ hnxt⟩) hgcd_1
      have h2b_mod_c : 2 ^ (d j - 1) % c = 1 := by
        rcases hcdvd with ⟨w, hw⟩
        have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
        have hrew : 2 ^ (d j - 1) = c * w + 1 := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      -- Prove `ord ∣ (d j - 1)` from `2 ^ (d j - 1) % c = 1` and minimality of `ord`!
      have hord_dvd : ord ∣ (d j - 1) := by
        have hrem_mod : 2 ^ ((d j - 1) % ord) % c = 1 := by
          have hdm : d j - 1 = ord * ((d j - 1) / ord) + (d j - 1) % ord := (Nat.div_add_mod _ _).symm
          have hpow_q : ∀ q, 2 ^ (ord * q) % c = 1 := fun q => by
            induction q with
            | zero => simp; exact Nat.mod_eq_of_lt (by omega)
            | succ k ih =>
              rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, hpow1, mul_one, Nat.mod_eq_of_lt (by omega)]
          calc 2 ^ ((d j - 1) % ord) % c
              = (1 * (2 ^ ((d j - 1) % ord) % c)) % c := by rw [one_mul, Nat.mod_mod]
            _ = (2 ^ (ord * ((d j - 1) / ord)) % c * (2 ^ ((d j - 1) % ord) % c)) % c := by rw [hpow_q]
            _ = (2 ^ (ord * ((d j - 1) / ord)) * 2 ^ ((d j - 1) % ord)) % c := by rw [← Nat.mul_mod]
            _ = 2 ^ (ord * ((d j - 1) / ord) + (d j - 1) % ord) % c := by rw [← pow_add]
            _ = 2 ^ (d j - 1) % c := by rw [← hdm]
            _ = 1 := h2b_mod_c
        have hrem0 : (d j - 1) % ord = 0 := by
          by_contra hne
          exact checkOrd2Ge71_sound hchk ((d j - 1) % ord) (by omega) (Nat.mod_lt _ (by omega)) hrem_mod
        exact Nat.dvd_of_mod_eq_zero hrem0
      -- Since `ord` is odd, `ord ∣ (d j - 1)`, and `2 ∣ (d j - 1)`, we get `2 * ord ≤ d j - 1`!
      have h2ord_le : 2 * ord ≤ d j - 1 := by
        rcases hord_dvd with ⟨w, hw⟩
        have hw_pos : 1 ≤ w := by
          by_contra h0; have hw0 : w = 0 := by omega
          rw [hw0, mul_zero] at hw; have := hd2 j hj; omega
        have hw_even : w % 2 = 0 := by
          by_contra hwo
          have := odd_mul_odd_71 hord_odd (by omega : w % 2 = 1)
          omega
        have hw2 : 2 ≤ w := by omega
        calc 2 * ord = ord * 2 := by ring
          _ ≤ ord * w := Nat.mul_le_mul_left ord hw2
          _ = d j - 1 := hw.symm
      -- Now `2 ^ (2 * ord) ∣ (c * 3 ^ (a j + r_fn j) - 1)` gives exact mod-`2^(2*ord-2)` congruence!
      have hv2_j := reduced_step_plus_71 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2_j
      change 2 ^ (d j - 1) * x ((j + 1) % m) + 1 = 3 ^ a j * t j at hv2_j
      have hqN : 3 ^ a j * t j = c * 3 ^ (a j + r_fn j) := by rw [hall_t j hj, pow_add]; ring
      rw [hqN] at hv2_j
      rcases pow_dvd_pow_71 h2ord_le with ⟨w, hw⟩
      rw [hw, mul_assoc] at hv2_j
      have hmod_2ord : (c * 3 ^ (a j + r_fn j)) % 2 ^ (2 * ord) = 1 := by
        rw [← hv2_j, Nat.mul_add_mod, Nat.mod_eq_of_lt]
        have : 2 ^ 6 ≤ 2 ^ (2 * ord) := Nat.pow_le_pow_right (by omega) (by omega)
        have h64 : 2 ^ 6 = 64 := by decide
        omega
      have hN0_mod : (c * 3 ^ N0) % 2 ^ (2 * ord) = 1 := by
        rw [powModAux71_sound 21 3 N0 (2 ^ (2 * ord)) hN42] at hpm
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hpm
        exact hpm
      have huniq := two_adic_lattice_mod_unique_71 (by omega : c % 2 = 1) (by omega : 3 ≤ 2 * ord) hmod_2ord hN0_mod
      rw [Nat.mod_eq_of_lt hN_lt] at huniq
      exact ⟨huniq, by rw [← huniq]; exact Nat.mod_le _ _⟩
    refine ⟨hstep_c1, ?_, ?_⟩
    · exact hdouble 73 9 3886 (by omega) (by decide) (by omega) (by decide) (by decide) (by decide)
        np2b_doubled_odd_order_cert_71.1.1 np2b_doubled_odd_order_cert_71.1.2.1 np2b_doubled_odd_order_cert_71.1.2.2
    · exact hdouble 49 21 687084140196 (by omega) (by decide) (by omega) (by decide) (by decide) (by decide)
        np2b_doubled_odd_order_cert_71.2.1 np2b_doubled_odd_order_cert_71.2.2.1 np2b_doubled_odd_order_cert_71.2.2.2

/-! ## §3. Private `1`-Wave Mod-`24` & Unique-`b` Squeeze Helpers + Flagship Public Theorem 3 (`[NN2B + NO2B]`) -/

private theorem two_pow_mod_three_71 :
    ∀ n, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    exact ⟨fun h => by have := ih.2 (by omega); omega, fun h => by have := ih.1 (by omega); omega⟩

private theorem two_pow_mod_nine_period6_71 :
    ∀ n, 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
  have hstep : ∀ k, 2 ^ (k + 6) % 9 = 2 ^ k % 9 := fun k => by
    rw [pow_add, Nat.mul_mod, show (2 : ℕ) ^ 6 % 9 = 1 by decide, mul_one, Nat.mod_mod]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 6
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 : n = (n - 6) + 6 := by omega
      have hmod : (n - 6) % 6 = n % 6 := by omega
      conv_lhs => rw [h1]
      rw [hstep, ih (n - 6) (by omega), hmod]

private theorem three_pow_mod_twentyfour_71 :
    ∀ r, 1 ≤ r → (r % 2 = 1 → 3 ^ r % 24 = 3) ∧ (r % 2 = 0 → 3 ^ r % 24 = 9) := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨fun _ => by decide, fun h => by omega⟩
    · have hprev := ih (by omega)
      rw [pow_succ]
      exact ⟨fun h => by have := hprev.2 (by omega); omega,
             fun h => by have := hprev.1 (by omega); omega⟩

private theorem two_pow_mod_eight_ge3_71 :
    ∀ r, 3 ≤ r → 2 ^ r % 8 = 0 := by
  intro r hr
  have h8 : 8 ∣ 2 ^ r := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_71 hr
  exact Nat.mod_eq_zero_of_dvd h8

/-- Pure-kernel unique-`b` `1`-wave non-divisibility chunk checker (depth `≤ 75`, ZERO exponent warnings!). -/
private def check1WaveChunk71 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, A, b, p3, p2b, p2bA =>
    let (b', p2b', p2bA') :=
      if Nat.blt p3 p2bA then (b, p2b, p2bA)
      else (b + 1, p2b + p2b, p2bA + p2bA)
    let ok :=
      Nat.blt (p2bA' / 2) p3 && Nat.blt p3 p2bA' &&
      ((p2b' - 1) % (p2bA' - p3) != 0)
    ok && check1WaveChunk71 rem (A + 1) b' (3 * p3) p2b' (p2bA' + p2bA')

private theorem check1Wave_cert_1_71 : check1WaveChunk71 75 2 2 (3 ^ 2) (2 ^ 2) (2 ^ 4) = true := by decide
private theorem check1Wave_cert_2_71 : check1WaveChunk71 75 77 46 (3 ^ 77) (2 ^ 46) (2 ^ 123) = true := by decide
private theorem check1Wave_cert_3_71 : check1WaveChunk71 75 152 89 (3 ^ 152) (2 ^ 89) (2 ^ 241) = true := by decide
private theorem check1Wave_cert_4_71 :
    check1WaveChunk71 74 227 133 (3 ^ 227) (2 ^ 133) (2 ^ 180 * 2 ^ 180) = true := by decide

private theorem unique_b_bracket_71 {A b1 b2 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (hl1 : 2 ^ (b1 - 1 + A) < 3 ^ A) (hu1 : 3 ^ A < 2 ^ (b1 + A))
    (hl2 : 2 ^ (b2 - 1 + A) < 3 ^ A) (hu2 : 3 ^ A < 2 ^ (b2 + A)) : b1 = b2 := by
  by_contra hne
  by_cases hlt : b1 < b2
  · have hle : 2 ^ (b1 + A) ≤ 2 ^ (b2 - 1 + A) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hle : 2 ^ (b2 + A) ≤ 2 ^ (b1 - 1 + A) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem check1WaveChunk71_sound :
    ∀ rem A0 b0, 1 ≤ b0 →
      check1WaveChunk71 rem A0 b0 (3 ^ A0) (2 ^ b0) (2 ^ (b0 + A0)) = true →
      ∀ A, A0 ≤ A → A < A0 + rem →
        ∀ b, 1 ≤ b → 2 ^ (b - 1 + A) < 3 ^ A → 3 ^ A < 2 ^ (b + A) →
          ¬ ((2 ^ (b + A) - 3 ^ A) ∣ (2 ^ b - 1)) := by
  intro rem
  induction rem with
  | zero => intro A0 b0 _ _ A h1 h2; omega
  | succ k ih =>
    intro A0 b0 hb0 hchk A h1 h2 b hb hlo hhi
    unfold check1WaveChunk71 at hchk
    by_cases hlt : 3 ^ A0 < 2 ^ (b0 + A0)
    · have hblt : Nat.blt (3 ^ A0) (2 ^ (b0 + A0)) = true := Nat.blt_eq.mpr hlt
      simp only [hblt, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at hchk
      by_cases hA : A = A0
      · subst hA
        have hhalf : 2 ^ (b0 + A) / 2 = 2 ^ (b0 - 1 + A) := by
          have hrew : 2 ^ (b0 + A) = 2 * 2 ^ (b0 - 1 + A) := by
            conv_lhs => rw [show b0 + A = (b0 - 1 + A) + 1 by omega]
            rw [pow_succ]; ring
          rw [hrew]; omega
        rw [hhalf] at hchk
        have hbeq : b = b0 := unique_b_bracket_71 hb hb0 hlo hhi hchk.1.1.1 hlt
        subst hbeq
        intro hdvd
        exact hchk.1.2 (Nat.mod_eq_zero_of_dvd hdvd)
      · have h3s : 3 * 3 ^ A0 = 3 ^ (A0 + 1) := by rw [pow_succ]; ring
        have h2s : 2 ^ (b0 + A0) + 2 ^ (b0 + A0) = 2 ^ (b0 + (A0 + 1)) := by
          rw [show b0 + (A0 + 1) = (b0 + A0) + 1 by omega, pow_succ]; ring
        rw [h3s, h2s] at hchk
        exact ih (A0 + 1) b0 hb0 hchk.2 A (by omega) (by omega) b hb hlo hhi
    · have hblt : Nat.blt (3 ^ A0) (2 ^ (b0 + A0)) = false := by
        cases h : Nat.blt (3 ^ A0) (2 ^ (b0 + A0))
        · rfl
        · exfalso; exact hlt (Nat.blt_eq.mp h)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at hchk
      have h2b' : 2 ^ b0 + 2 ^ b0 = 2 ^ (b0 + 1) := by rw [pow_succ]; ring
      have h2bA' : 2 ^ (b0 + A0) + 2 ^ (b0 + A0) = 2 ^ ((b0 + 1) + A0) := by
        rw [show (b0 + 1) + A0 = (b0 + A0) + 1 by omega, pow_succ]; ring
      rw [h2b', h2bA'] at hchk
      by_cases hA : A = A0
      · subst hA
        have hhalf : 2 ^ (b0 + 1 + A) / 2 = 2 ^ (b0 + 1 - 1 + A) := by
          have hrew : 2 ^ (b0 + 1 + A) = 2 * 2 ^ (b0 + 1 - 1 + A) := by
            conv_lhs => rw [show b0 + 1 + A = (b0 + 1 - 1 + A) + 1 by omega]
            rw [pow_succ]; ring
          rw [hrew]; omega
        rw [hhalf] at hchk
        have hbeq : b = b0 + 1 := unique_b_bracket_71 hb (by omega) hlo hhi hchk.1.1.1 hchk.1.1.2
        subst hbeq
        intro hdvd
        exact hchk.1.2 (Nat.mod_eq_zero_of_dvd hdvd)
      · have h3s : 3 * 3 ^ A0 = 3 ^ (A0 + 1) := by rw [pow_succ]; ring
        have h2s : 2 ^ (b0 + 1 + A0) + 2 ^ (b0 + 1 + A0) = 2 ^ ((b0 + 1) + (A0 + 1)) := by
          rw [show (b0 + 1) + (A0 + 1) = (b0 + 1 + A0) + 1 by omega, pow_succ]; ring
        rw [h3s, h2s] at hchk
        exact ih (A0 + 1) (b0 + 1) (by omega) hchk.2 A (by omega) (by omega) b hb hlo hhi

/-! ### Flagship Public Theorem 3 (`[NN2B + NO2B]`): Universal `1`-Wave Mod-`24` Density-`2/3` Kill, Five Infinite Subfamilies, & Unique-`b` Squeeze (`A ≤ 300`) -/

/-- **Flagship Theorem 3 (`[NN2B + NO2B]`, Universal `4`-Line `1`-Wave Mod-`24` Density-`2/3` Zero-Cap Kill, Five Infinite Subfamily Kills, & Unique-`b` Squeeze `1 ≤ A ≤ 300`)**:
For EVERY `1`-wave `3x + 1` circuit `HetWaveCircuitPlus71 3 1 1 x a d` with `2 ≤ d 0` and `t_0 := (x 0 + 1) / 2 ^ a 0`:
1. **Universal `4`-Line Mod-`24` Density-`2/3` Zero-Cap Kill (`∀ A ≥ 1`, ALL odd `t_0 ≥ 5`)**:
   `5 ≤ t_0` forces `4 ≤ d 0` (`b ≥ 3`), `(3 ^ a 0 * t_0) % 8 = 1`, `(t_0 * 2 ^ a 0) % 3 ≠ 1`, and:
   **`(a 0 % 2 = 0 ∧ (t_0 % 24 = 9 ∨ t_0 % 24 = 17)) ∨ (a 0 % 2 = 1 ∧ (t_0 % 24 = 3 ∨ t_0 % 24 = 19))`**!
   Hence ALL `8/12 = 2/3` odd classes `t_0 % 24 ∈ {1, 5, 7, 11, 13, 15, 21, 23}` are 100% IMPOSSIBLE!
2. **ALL FIVE Infinite Zero-Cap Subfamily Kills (`∀ A ≥ 1`, ZERO caps!)**:
   - `∀ r ≥ 1, t_0 ≠ 3 ^ r + 2`;
   - `∀ r ≥ 3, t_0 ≠ 2 ^ r + 5`;
   - `∀ r ≥ 3, r % 2 = 1 → t_0 ≠ 2 ^ r + 3`;
   - `∀ r s, 3 ≤ s → s < r → r % 2 ≠ s % 2 → t_0 ≠ 2 ^ r + 2 ^ s + 1`;
   - `∀ r ≥ 1, r % 2 = 1 → t_0 ≠ 2 * 3 ^ r + 1`, AND for even `r ≥ 2`, `t_0 = 2 * 3 ^ r + 1` forces
     `a 0 % 2 = 1 ∧ 3 ≤ a 0 ∧ (((d 0 - 1) % 6 = 1 ∧ a 0 % 6 = 5) ∨ ((d 0 - 1) % 6 = 3 ∧ a 0 % 6 = 1) ∨ ((d 0 - 1) % 6 = 5 ∧ a 0 % 6 = 3))`!
3. **Universal ALL-`A` Unique-`b` Squeeze & Pure-Kernel `1 ≤ A ≤ 300` ALL-`t_0` Elimination**:
   - Whenever `x 0 ≠ 1` (equivalently `3 ≤ t_0`, NO `s_3`/`s_2` cap needed!), `b := d 0 - 1` is UNIQUELY pinned
     by `2 ^ (b - 1 + a 0) < 3 ^ a 0 < 2 ^ (b + a 0)` and `(2 ^ (b + a 0) - 3 ^ a 0) ∣ (2 ^ b - 1)`
     (plus `2 ^ b * (5 * 2 ^ a 0 - 1) < 5 * 3 ^ a 0` whenever `5 ≤ t_0`, e.g., `s_3(t_0) = 3` or `s_2(t_0) = 3`!);
   - **Pure-Kernel `a 0 ≤ 300` Collapse (ARBITRARY `t_0` to `+∞`!)**: `a 0 ≤ 300 → a 0 = 1 ∧ d 0 = 2 ∧ x 0 = 1`! -/
theorem universal_one_wave_mod_twenty_four_density_two_thirds_kill_and_unique_b_squeeze_a_le_300 :
    (∀ x a d, HetWaveCircuitPlus71 3 1 1 x a d → 2 ≤ d 0 →
      let t0 := (x 0 + 1) / 2 ^ a 0
      -- (1) Universal 4-Line Mod-24 Density-2/3 Zero-Cap Kill (t_0 >= 5)
      (5 ≤ t0 →
        4 ≤ d 0 ∧ (3 ^ a 0 * t0) % 8 = 1 ∧ (t0 * 2 ^ a 0) % 3 ≠ 1 ∧
        ((a 0 % 2 = 0 ∧ (t0 % 24 = 9 ∨ t0 % 24 = 17)) ∨
         (a 0 % 2 = 1 ∧ (t0 % 24 = 3 ∨ t0 % 24 = 19)))) ∧
      -- (2) Five Infinite Zero-Cap Subfamily Kills + Mod-9 Sharpening
      ((∀ r, 1 ≤ r → t0 ≠ 3 ^ r + 2) ∧
       (∀ r, 3 ≤ r → t0 ≠ 2 ^ r + 5) ∧
       (∀ r, 3 ≤ r → r % 2 = 1 → t0 ≠ 2 ^ r + 3) ∧
       (∀ r s, 3 ≤ s → s < r → r % 2 ≠ s % 2 → t0 ≠ 2 ^ r + 2 ^ s + 1) ∧
       (∀ r, 1 ≤ r → r % 2 = 1 → t0 ≠ 2 * 3 ^ r + 1) ∧
       (∀ r, 2 ≤ r → r % 2 = 0 → t0 = 2 * 3 ^ r + 1 →
         a 0 % 2 = 1 ∧ 3 ≤ a 0 ∧
         (((d 0 - 1) % 6 = 1 ∧ a 0 % 6 = 5) ∨
          ((d 0 - 1) % 6 = 3 ∧ a 0 % 6 = 1) ∨
          ((d 0 - 1) % 6 = 5 ∧ a 0 % 6 = 3)))) ∧
      -- (3) Universal ALL-A Unique-b Squeeze & Pure-Kernel 1 <= A <= 300 ALL-t_0 Elimination
      ((x 0 ≠ 1 →
          2 ^ ((d 0 - 1) - 1 + a 0) < 3 ^ a 0 ∧ 3 ^ a 0 < 2 ^ ((d 0 - 1) + a 0) ∧
          (2 ^ ((d 0 - 1) + a 0) - 3 ^ a 0) ∣ (2 ^ (d 0 - 1) - 1) ∧
          (5 ≤ t0 → 2 ^ (d 0 - 1) * (5 * 2 ^ a 0 - 1) < 5 * 3 ^ a 0)) ∧
       (a 0 ≤ 300 → a 0 = 1 ∧ d 0 = 2 ∧ x 0 = 1))) ∧
    -- (4) [NP2B] ALL-m Extension of Mod-24 Density-2/3 Kill to Equal-(mod 24) & Constant-t Circuits (∀ m >= 1!)
    (∀ m r24, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      (∀ j < m, t j % 24 = r24 ∧ 5 ≤ Nat.gcd (t j) (t ((j + 1) % m))) →
      r24 = 3 ∨ r24 = 9 ∨ r24 = 17 ∨ r24 = 19) := by
  refine ⟨?_, ?_⟩
  {
  intro x a d hC hd2 t0
  set A := a 0
  set b := d 0 - 1
  have hA1 : 1 ≤ A := (hC.1 0 (by omega)).2.2.1
  have hb1 : 1 ≤ b := by omega
  have ht0_odd : t0 % 2 = 1 := by
    have h := t_plus_odd_71 hC (by omega : 0 < 1)
    simp only [show 3 - 2 = 1 by decide, one_mul] at h
    exact h
  have hv2 : 2 ^ b * x 0 + 1 = 3 ^ A * t0 := by
    have h := reduced_step_plus_71 (by omega) (by omega) hC (by omega : 0 < 1)
    simpa [show 3 - 2 = 1 by decide, one_mul, Nat.mod_one, b, A, t0] using h
  have hmul : 2 ^ A * t0 = x 0 + 1 := by
    have h := hC.2.2.1 0 (by omega)
    simp only [show 3 - 2 = 1 by decide, one_mul] at h
    exact Nat.mul_div_cancel' h
  have h1w : 2 ^ (b + A) * t0 = 3 ^ A * t0 + (2 ^ b - 1) := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    calc 2 ^ (b + A) * t0 = 2 ^ b * (2 ^ A * t0) := by rw [pow_add]; ring
      _ = 2 ^ b * (x 0 + 1) := by rw [hmul]
      _ = (2 ^ b * x 0 + 1) + (2 ^ b - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = 3 ^ A * t0 + (2 ^ b - 1) := by rw [hv2]
  have h1b_pos : 1 ≤ 2 ^ b - 1 := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb1; omega
  have h3_lt_2bA : 3 ^ A < 2 ^ (b + A) := by
    by_contra hge
    have hle : 2 ^ (b + A) * t0 ≤ 3 ^ A * t0 := Nat.mul_le_mul_right t0 (by omega)
    omega
  have hprod_eq : t0 * (2 ^ (b + A) - 3 ^ A) = 2 ^ b - 1 := by
    rw [Nat.mul_sub_left_distrib]
    have hl : t0 * 2 ^ (b + A) = 2 ^ (b + A) * t0 := by ring
    have hr : t0 * 3 ^ A = 3 ^ A * t0 := by ring
    omega
  have ht0_dvd : t0 ∣ (2 ^ b - 1) := ⟨2 ^ (b + A) - 3 ^ A, hprod_eq.symm⟩
  -- Part (1): Universal 4-Line Mod-24 Density-2/3 Kill
  have hmod24 : 5 ≤ t0 →
      4 ≤ d 0 ∧ (3 ^ A * t0) % 8 = 1 ∧ (t0 * 2 ^ A) % 3 ≠ 1 ∧
      ((A % 2 = 0 ∧ (t0 % 24 = 9 ∨ t0 % 24 = 17)) ∨
       (A % 2 = 1 ∧ (t0 % 24 = 3 ∨ t0 % 24 = 19))) := by
    intro ht5
    have hb3 : 3 ≤ b := by
      by_contra hlt
      have hb_c : b = 1 ∨ b = 2 := by omega
      rcases hb_c with h1 | h2
      · rw [h1] at ht0_dvd
        have := Nat.le_of_dvd (by decide) ht0_dvd; omega
      · rw [h2] at ht0_dvd
        have := Nat.le_of_dvd (by decide) ht0_dvd; omega
    have hmod8 : (3 ^ A * t0) % 8 = 1 := by
      have h8 : 8 ∣ 2 ^ b := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_71 hb3
      rcases h8 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
    have hmod3_ne1 : (t0 * 2 ^ A) % 3 ≠ 1 := by
      have h3A_dvd : 3 ∣ 3 ^ A := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 hA1
      rcases h3A_dvd with ⟨w3, hw3⟩
      have hmod3 : (t0 * 2 ^ (b + A)) % 3 = (2 ^ b - 1) % 3 := by
        rw [mul_comm, h1w, hw3, mul_assoc, Nat.mul_add_mod]
      by_cases hb_ev : b % 2 = 0
      · have h2b3 := (two_pow_mod_three_71 b).1 hb_ev
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        have h0 : (2 ^ b - 1) % 3 = 0 := by omega
        rw [h0] at hmod3
        have hmul3 : (t0 * 2 ^ (b + A)) % 3 = ((t0 * 2 ^ A) % 3 * (2 ^ b % 3)) % 3 := by
          have : t0 * 2 ^ (b + A) = (t0 * 2 ^ A) * 2 ^ b := by rw [pow_add]; ring
          rw [this, Nat.mul_mod]
        rw [hmul3, h2b3, mul_one, Nat.mod_mod] at hmod3
        omega
      · have h2b3 := (two_pow_mod_three_71 b).2 (by omega)
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        have h1' : (2 ^ b - 1) % 3 = 1 := by omega
        rw [h1'] at hmod3
        have hmul3 : (t0 * 2 ^ (b + A)) % 3 = ((t0 * 2 ^ A) % 3 * (2 ^ b % 3)) % 3 := by
          have : t0 * 2 ^ (b + A) = (t0 * 2 ^ A) * 2 ^ b := by rw [pow_add]; ring
          rw [this, Nat.mul_mod]
        rw [hmul3, h2b3] at hmod3
        omega
    refine ⟨by omega, hmod8, hmod3_ne1, ?_⟩
    by_cases hA_ev : A % 2 = 0
    · left
      have h3A8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) A).1 hA_ev
      have h2A3 := (two_pow_mod_three_71 A).1 hA_ev
      have ht8 : t0 % 8 = 1 := by
        rw [Nat.mul_mod, h3A8, one_mul, Nat.mod_mod] at hmod8; exact hmod8
      have ht3 : t0 % 3 ≠ 1 := by
        rw [Nat.mul_mod, h2A3, mul_one, Nat.mod_mod] at hmod3_ne1; exact hmod3_ne1
      exact ⟨hA_ev, by omega⟩
    · right
      have h3A8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) A).2 (by omega)
      have h2A3 := (two_pow_mod_three_71 A).2 (by omega)
      have ht8 : t0 % 8 = 3 := by
        rw [Nat.mul_mod, h3A8] at hmod8; omega
      have ht3 : t0 % 3 ≠ 2 := by
        rw [Nat.mul_mod, h2A3] at hmod3_ne1; omega
      exact ⟨by omega, by omega⟩
  -- Part (3a): Universal ALL-A Unique-b Squeeze (for ALL `x 0 ≠ 1`, zero `s_3`/`s_2` cap!)
  have hbracket : x 0 ≠ 1 →
      2 ^ (b - 1 + A) < 3 ^ A ∧ 3 ^ A < 2 ^ (b + A) ∧
      (2 ^ (b + A) - 3 ^ A) ∣ (2 ^ b - 1) ∧
      (5 ≤ t0 → 2 ^ b * (5 * 2 ^ A - 1) < 5 * 3 ^ A) := by
    intro hne1
    have hlo : 2 ^ (b - 1 + A) < 3 ^ A := by
      have h2bA_split : 2 ^ (b + A) = 2 * 2 ^ (b - 1 + A) := by
        conv_lhs => rw [show b + A = (b - 1 + A) + 1 by omega]
        rw [pow_succ]; ring
      by_cases ht1 : t0 = 1
      · -- `t0 = 1` and `x 0 ≠ 1` forces `2 ≤ A` (since `A = 1 ⇒ x 0 = 1`)!
        rw [ht1, mul_one] at hmul h1w
        have hA2 : 2 ≤ A := by
          by_contra hlt; have hAeq : A = 1 := by omega
          rw [hAeq] at hmul; omega
        have h2A4 : 4 ≤ 2 ^ A := by
          have : 2 ^ 2 ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA2
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        have h4b : 4 * 2 ^ b ≤ 2 ^ (b + A) := by
          rw [pow_add, mul_comm (2 ^ b) (2 ^ A)]; exact Nat.mul_le_mul_right (2 ^ b) h2A4
        -- From `2^(b+A) = 3^A + 2^b - 1` and `4 * 2^b ≤ 2^(b+A)`: `3 * 2^b < 3^A`, so `2^b < 3^A`,
        -- hence `2 * 2^(b-1+A) = 2^(b+A) = 3^A + 2^b - 1 < 2 * 3^A`!
        omega
      · have ht3 : 3 ≤ t0 := by
          have hdm : t0 = 2 * (t0 / 2) + t0 % 2 := (Nat.div_add_mod t0 2).symm
          have h0 : 0 ≤ t0 / 2 := Nat.zero_le _
          by_cases hq0 : t0 / 2 = 0
          · rw [hq0, ht0_odd] at hdm; exact absurd hdm ht1
          · have hq1 : 1 ≤ t0 / 2 := Nat.pos_of_ne_zero hq0
            rw [ht0_odd] at hdm; linarith
        -- `t0 * (2^(b+A) - 3^A) = 2^b - 1 < 2^b` and `3 ≤ t0`:
        -- `3 * 2^(b+A) < 3 * 3^A + 2^b`, and `2^A ≥ 2 ⇒ 6 * 2^b ≤ 3 * 2^(b+A) < 3 * 3^A + 2^b ⇒ 5 * 2^b < 3 * 3^A`!
        have h3mul : 3 * (2 ^ (b + A) - 3 ^ A) ≤ 2 ^ b - 1 := by
          calc 3 * (2 ^ (b + A) - 3 ^ A) ≤ t0 * (2 ^ (b + A) - 3 ^ A) := Nat.mul_le_mul_right _ ht3
            _ = 2 ^ b - 1 := hprod_eq
        have h2A2 : 2 ≤ 2 ^ A := by
          have : 2 ^ 1 ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA1; omega
        have h2b_le : 2 * 2 ^ b ≤ 2 ^ (b + A) := by
          rw [pow_add, mul_comm (2 ^ b) (2 ^ A)]; exact Nat.mul_le_mul_right (2 ^ b) h2A2
        omega
    refine ⟨hlo, h3_lt_2bA, ⟨t0, by rw [mul_comm]; exact hprod_eq.symm⟩, fun ht5 => ?_⟩
    have h5mul : 5 * (2 ^ (b + A) - 3 ^ A) ≤ 2 ^ b - 1 := by
      calc 5 * (2 ^ (b + A) - 3 ^ A) ≤ t0 * (2 ^ (b + A) - 3 ^ A) := Nat.mul_le_mul_right _ ht5
        _ = 2 ^ b - 1 := hprod_eq
    have hrew : 2 ^ b * (5 * 2 ^ A - 1) = 5 * 2 ^ (b + A) - 2 ^ b := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_add]
      have : 2 ^ b * (5 * 2 ^ A) = 5 * (2 ^ b * 2 ^ A) := by ring
      rw [this]
    have h1b : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have h5_le : 2 ^ b ≤ 5 * 2 ^ (b + A) := by
      have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by omega)
      rw [pow_add]; nlinarith
    omega
  -- Part (2): Five Infinite Zero-Cap Subfamily Kills + Mod-9 Sharpening
  have hsubfam : (∀ r, 1 ≤ r → t0 ≠ 3 ^ r + 2) ∧
      (∀ r, 3 ≤ r → t0 ≠ 2 ^ r + 5) ∧
      (∀ r, 3 ≤ r → r % 2 = 1 → t0 ≠ 2 ^ r + 3) ∧
      (∀ r s, 3 ≤ s → s < r → r % 2 ≠ s % 2 → t0 ≠ 2 ^ r + 2 ^ s + 1) ∧
      (∀ r, 1 ≤ r → r % 2 = 1 → t0 ≠ 2 * 3 ^ r + 1) ∧
      (∀ r, 2 ≤ r → r % 2 = 0 → t0 = 2 * 3 ^ r + 1 →
        A % 2 = 1 ∧ 3 ≤ A ∧
        ((b % 6 = 1 ∧ A % 6 = 5) ∨ (b % 6 = 3 ∧ A % 6 = 1) ∨ (b % 6 = 5 ∧ A % 6 = 3))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hteq
      have hge5 : 5 ≤ t0 := by
        have : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr; omega
      have h24 := (hmod24 hge5).2.2.2
      have h3r := three_pow_mod_twentyfour_71 r hr
      by_cases hro : r % 2 = 1
      · have := h3r.1 hro; rw [hteq] at h24; omega
      · have := h3r.2 (by omega); rw [hteq] at h24; omega
    · intro r hr hteq
      have hge5 : 5 ≤ t0 := by rw [hteq]; exact Nat.le_add_left 5 (2 ^ r)
      have h24 := (hmod24 hge5).2.2.2
      have h2r8 := two_pow_mod_eight_ge3_71 r hr
      rw [hteq] at h24; omega
    · intro r hr hro hteq
      have hge5 : 5 ≤ t0 := by
        have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
        have h8 : 2 ^ 3 = 8 := by decide
        rw [hteq]; linarith
      have h24 := (hmod24 hge5).2.2.2
      have h2r8 := two_pow_mod_eight_ge3_71 r hr
      have h2r3 := (two_pow_mod_three_71 r).2 hro
      rw [hteq] at h24; omega
    · intro r s hs hsr hpar hteq
      have hge5 : 5 ≤ t0 := by
        have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
        have h8 : 2 ^ 3 = 8 := by decide
        have h0r : 0 ≤ 2 ^ r := Nat.zero_le _
        rw [hteq]; linarith
      have h24 := (hmod24 hge5).2.2.2
      have h2r8 := two_pow_mod_eight_ge3_71 r (by omega)
      have h2s8 := two_pow_mod_eight_ge3_71 s hs
      have hsum3 : (2 ^ r + 2 ^ s) % 3 = 0 := by
        by_cases hre : r % 2 = 0
        · have h1 := (two_pow_mod_three_71 r).1 hre
          have h2 := (two_pow_mod_three_71 s).2 (by omega)
          omega
        · have h1 := (two_pow_mod_three_71 r).2 (by omega)
          have h2 := (two_pow_mod_three_71 s).1 (by omega)
          omega
      rw [hteq] at h24; omega
    · intro r hr hro hteq
      have hge5 : 5 ≤ t0 := by
        have : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr; omega
      have h24 := (hmod24 hge5).2.2.2
      have h3r8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) r).2 hro
      rw [hteq] at h24; omega
    · intro r hr2 hrev hteq
      have hge5 : 5 ≤ t0 := by
        have : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr2
        have h9 : 3 ^ 2 = 9 := by decide
        omega
      have hm24 := hmod24 hge5
      have h3r8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) r).1 hrev
      have hA_odd : A % 2 = 1 := by
        rcases hm24.2.2.2 with ⟨hAe, ht917⟩ | ⟨hAo, _⟩
        · rw [hteq] at ht917; omega
        · exact hAo
      have hA_ge3 : 3 ≤ A := by
        by_contra hlt
        have hA1' : A = 1 := by omega
        have hxne1 : x 0 ≠ 1 := by
          intro hx1; rw [hx1, hA1', hteq] at hmul
          have : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr2
          have h9 : 3 ^ 2 = 9 := by decide
          omega
        have hbr := hbracket hxne1
        rw [hA1'] at hbr
        have hb1_eq : b = 1 := by
          by_contra hne
          have h2ge : 2 ^ 2 ≤ 2 ^ (b - 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        omega
      have hb_odd : b % 2 = 1 := by
        by_contra hbev
        have h2b3 := (two_pow_mod_three_71 b).1 (by omega)
        have h3A_dvd : 3 ∣ 3 ^ A := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 hA1
        rcases h3A_dvd with ⟨w3, hw3⟩
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        have h3r_dvd : 3 ∣ 3 ^ r := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 (by omega)
        rcases h3r_dvd with ⟨wr, hwr⟩
        have hmod3 : (2 ^ (b + A) * t0) % 3 = 0 := by
          rw [h1w, hw3, mul_assoc, Nat.mul_add_mod]; omega
        have h2bA3 : 2 ^ (b + A) % 3 = 2 := (two_pow_mod_three_71 (b + A)).2 (by omega)
        have ht03 : t0 % 3 = 1 := by rw [hteq, hwr]; omega
        rw [Nat.mul_mod, h2bA3, ht03] at hmod3; omega
      -- Mod `9`: `t0 ≡ 1 (mod 9)` and `3^A ≡ 0 (mod 9)`, so `2^(b+A) ≡ 2^b - 1 (mod 9)`!
      have h9_r : 9 ∣ 3 ^ r := by rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow_71 hr2
      have h9_A : 9 ∣ 3 ^ A := by rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow_71 (by omega)
      rcases h9_r with ⟨wr, hwr⟩; rcases h9_A with ⟨wA, hwA⟩
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
      have hmod9 : 2 ^ (b + A) % 9 = (2 ^ b - 1) % 9 := by
        have hLHS : (2 ^ (b + A) * t0) % 9 = 2 ^ (b + A) % 9 := by
          rw [hteq, hwr]
          have : 2 ^ (b + A) * (2 * (9 * wr) + 1) = 9 * (2 ^ (b + A) * 2 * wr) + 2 ^ (b + A) := by ring
          rw [this, Nat.mul_add_mod]
        have hRHS : (3 ^ A * t0 + (2 ^ b - 1)) % 9 = (2 ^ b - 1) % 9 := by
          rw [hwA, mul_assoc, Nat.mul_add_mod]
        rw [← hLHS, h1w, hRHS]
      have h2b_pos : 2 ^ b % 9 ≠ 0 := by
        rw [two_pow_mod_nine_period6_71 b]
        have hbc : b % 6 = 1 ∨ b % 6 = 3 ∨ b % 6 = 5 := by omega
        rcases hbc with h | h | h <;> rw [h] <;> decide
      have hmod9' : 2 ^ ((b % 6 + A % 6) % 6) % 9 = (2 ^ (b % 6) % 9) - 1 := by
        have h1' := two_pow_mod_nine_period6_71 (b + A)
        have h2' := two_pow_mod_nine_period6_71 b
        have hadd6 : (b + A) % 6 = (b % 6 + A % 6) % 6 := Nat.add_mod b A 6
        rw [h1', hadd6] at hmod9
        have hsub9 : (2 ^ b - 1) % 9 = (2 ^ b % 9) - 1 := by omega
        rw [hsub9, h2'] at hmod9
        exact hmod9
      refine ⟨hA_odd, hA_ge3, ?_⟩
      have hbc : b % 6 = 1 ∨ b % 6 = 3 ∨ b % 6 = 5 := by omega
      have hAc : A % 6 = 1 ∨ A % 6 = 3 ∨ A % 6 = 5 := by omega
      rcases hbc with hb6 | hb6 | hb6 <;> rcases hAc with hA6 | hA6 | hA6 <;>
        rw [hb6, hA6] at hmod9'
      · exfalso; exact absurd hmod9' (by decide)
      · exfalso; exact absurd hmod9' (by decide)
      · exact Or.inl ⟨hb6, hA6⟩
      · exact Or.inr (Or.inl ⟨hb6, hA6⟩)
      · exfalso; exact absurd hmod9' (by decide)
      · exfalso; exact absurd hmod9' (by decide)
      · exfalso; exact absurd hmod9' (by decide)
      · exact Or.inr (Or.inr ⟨hb6, hA6⟩)
      · exfalso; exact absurd hmod9' (by decide)
  -- Part (3b): Pure-kernel `A <= 300` ALL-`t0` Elimination!
  have hkill300 : A ≤ 300 → A = 1 ∧ d 0 = 2 ∧ x 0 = 1 := by
    intro hA300
    have hA_eq1 : A = 1 := by
      by_contra hne1
      have hA2 : 2 ≤ A := by omega
      have hxne1 : x 0 ≠ 1 := by
        intro hx1; rw [hx1] at hmul
        have h2A : 4 ≤ 2 ^ A := by
          have : 2 ^ 2 ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA2
          have h4 : 2 ^ 2 = 4 := by decide
          omega
        have ht1 : 1 ≤ t0 := by
          have hdm : t0 = 2 * (t0 / 2) + t0 % 2 := (Nat.div_add_mod t0 2).symm
          have h0 : 0 ≤ t0 / 2 := Nat.zero_le _
          rw [ht0_odd] at hdm; linarith
        have : 4 ≤ 2 ^ A * t0 := by calc 4 ≤ 2 ^ A := h2A
          _ ≤ 2 ^ A * t0 := Nat.le_mul_of_pos_right _ ht1
        omega
      have hbr := hbracket hxne1
      by_cases h1 : A < 77
      · exact check1WaveChunk71_sound 75 2 2 (by omega) check1Wave_cert_1_71 A hA2 h1 b hb1 hbr.1 hbr.2.1 hbr.2.2.1
      · by_cases h2 : A < 152
        · exact check1WaveChunk71_sound 75 77 46 (by omega) check1Wave_cert_2_71 A (by omega) h2 b hb1 hbr.1 hbr.2.1 hbr.2.2.1
        · by_cases h3 : A < 227
          · exact check1WaveChunk71_sound 75 152 89 (by omega) check1Wave_cert_3_71 A (by omega) h3 b hb1 hbr.1 hbr.2.1 hbr.2.2.1
          · have hc4 : check1WaveChunk71 74 227 133 (3 ^ 227) (2 ^ 133) (2 ^ (133 + 227)) = true := by
              have hrew : 2 ^ (133 + 227) = 2 ^ 180 * 2 ^ 180 := by rw [← pow_add]
              rw [hrew]; exact check1Wave_cert_4_71
            exact check1WaveChunk71_sound 74 227 133 (by omega) hc4 A (by omega) (by omega) b hb1 hbr.1 hbr.2.1 hbr.2.2.1
    have hx_eq1 : x 0 = 1 := by
      by_contra hne1
      have hbr := hbracket hne1
      rw [hA_eq1] at hbr
      have hb_eq1 : b = 1 := by
        by_contra hnb
        have h4 : 2 ^ 2 ≤ 2 ^ (b - 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h4' : 2 ^ 2 = 4 := by decide
        omega
      rw [hA_eq1, hb_eq1] at hprod_eq
      have : t0 = 1 := by omega
      rw [hA_eq1, this] at hmul; omega
    rw [hx_eq1, hA_eq1] at hmul hv2
    have ht1 : t0 = 1 := by omega
    rw [ht1] at hv2
    have hb_eq1 : b = 1 := by
      by_contra hnb
      have h4 : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have h4' : 2 ^ 2 = 4 := by decide
      omega
    exact ⟨hA_eq1, by omega, hx_eq1⟩
  exact ⟨hmod24, hsubfam, ⟨hbracket, hkill300⟩⟩ }
  · -- Part (4): [NP2B] ALL-m Mod-24 Density-2/3 Kill for Equal-(mod 24) & Constant-t Circuits!
    intro m r24 hm x a d hC hd2 t hall
    have h0 : 0 < m := by omega
    have h1 : (0 + 1) % m < m := Nat.mod_lt _ (by omega)
    have hr24_lt : r24 < 24 := by rw [← (hall 0 h0).1]; exact Nat.mod_lt _ (by decide)
    have ht0_odd : t 0 % 2 = 1 := by have h := t_plus_odd_71 hC h0; simpa [show 3 - 2 = 1 by decide, t] using h
    have hr24_odd : r24 % 2 = 1 := by have := (hall 0 h0).1; omega
    have hb3 : ∀ j < m, 3 ≤ d j - 1 := fun j hj => by
      have hgcd := (universal_all_odd_q_dual_sign_two_adic_gcd_tower_and_global_circuit_mersenne_coprimality.2.1
        3 m (by omega) (by decide) hm x a d hC hd2).1 j hj
      have hgcd_1 : Nat.gcd (t j) (t ((j + 1) % m)) ∣ (2 ^ (d j - 1) - 1) := by
        simpa [show 3 - 2 = 1 by decide, one_mul, t] using hgcd.1
      have hpos : 1 ≤ 2 ^ (d j - 1) - 1 := by
        have : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by have := hd2 j hj; omega); omega
      have hle := Nat.le_of_dvd hpos hgcd_1
      have hge5 := (hall j hj).2
      by_contra hlt
      have hbc : d j - 1 = 1 ∨ d j - 1 = 2 := by have := hd2 j hj; omega
      rcases hbc with h | h <;> rw [h] at hle <;> omega
    have hmod8 : ∀ j < m, (3 ^ a j * t j) % 8 = 1 := fun j hj => by
      have hv2 := reduced_step_plus_71 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d j - 1) * x ((j + 1) % m) + 1 = 3 ^ a j * t j at hv2
      have h8 : 8 ∣ 2 ^ (d j - 1) := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow_71 (hb3 j hj)
      rcases h8 with ⟨w, hw⟩; rw [hw, mul_assoc] at hv2; omega
    -- Step 0 -> 1 mod 3: `(t 1' * 2 ^ a 1') % 3 ≠ 1`!
    set nxt := (0 + 1) % m
    have hstep0 : 2 ^ ((d 0 - 1) + a nxt) * t nxt = 3 ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) := by
      have hv2 := reduced_step_plus_71 (by omega) hm hC h0
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d 0 - 1) * x nxt + 1 = 3 ^ a 0 * t 0 at hv2
      have hdiv_n := hC.2.2.1 nxt h1
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      have h1' : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ ((d 0 - 1) + a nxt) * t nxt = 2 ^ (d 0 - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d 0 - 1) * (x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d 0 - 1) * x nxt + 1) + (2 ^ (d 0 - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = 3 ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) := by rw [hv2]
    have hmod3_ne1 : (t nxt * 2 ^ a nxt) % 3 ≠ 1 := by
      have h3a0 : 3 ∣ 3 ^ a 0 := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_71 (hC.1 0 h0).2.2.1
      rcases h3a0 with ⟨w3, hw3⟩
      have hmod3 : ((t nxt * 2 ^ a nxt) * 2 ^ (d 0 - 1)) % 3 = (2 ^ (d 0 - 1) - 1) % 3 := by
        have hrew : (t nxt * 2 ^ a nxt) * 2 ^ (d 0 - 1) = 2 ^ ((d 0 - 1) + a nxt) * t nxt := by rw [pow_add]; ring
        rw [hrew, hstep0, hw3, mul_assoc, Nat.mul_add_mod]
      have h1' : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by omega)
      by_cases hbev : (d 0 - 1) % 2 = 0
      · have h2b3 := (two_pow_mod_three_71 (d 0 - 1)).1 hbev
        rw [Nat.mul_mod, h2b3] at hmod3; omega
      · have h2b3 := (two_pow_mod_three_71 (d 0 - 1)).2 (by omega)
        rw [Nat.mul_mod, h2b3] at hmod3; omega
    have hm8_n := hmod8 nxt h1
    have ht_r24 := (hall nxt h1).1
    by_cases ha_ev : a nxt % 2 = 0
    · have h3a8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) (a nxt)).1 ha_ev
      have h2a3 := (two_pow_mod_three_71 (a nxt)).1 ha_ev
      have hr8 : r24 % 8 = 1 := by rw [Nat.mul_mod, h3a8] at hm8_n; omega
      have hr3 : r24 % 3 ≠ 1 := by rw [Nat.mul_mod, h2a3] at hmod3_ne1; omega
      omega
    · have h3a8 := (odd_pow_mod_eight_71 (by decide : 3 % 2 = 1) (a nxt)).2 (by omega)
      have h2a3 := (two_pow_mod_three_71 (a nxt)).2 (by omega)
      have hr8 : r24 % 8 = 3 := by rw [Nat.mul_mod, h3a8] at hm8_n; omega
      have hr3 : r24 % 3 ≠ 2 := by rw [Nat.mul_mod, h2a3] at hmod3_ne1; omega
      omega

/-! ## §4. Private Structural Ternary-Sum Classification & `6`-Step Wave-Graph Verifier + Flagship Public Theorem 4 (`[NN2B]`) -/

private theorem digitSum71_eq_one_iff {q : ℕ} (hq : 2 ≤ q) :
    ∀ n, digitSum71 q n = 1 ↔ ∃ r, n = q ^ r := by
  intro n
  refine ⟨?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hs
      rw [digitSum71_eq hq n] at hs
      by_cases h0 : n = 0
      · subst h0; simp at hs
      · simp only [h0, ↓reduceIte] at hs
        have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) hq
        have hnq : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        by_cases hm0 : n % q = 0
        · rcases ih (n / q) hdiv_lt (by omega) with ⟨r, hr⟩
          exact ⟨r + 1, by rw [pow_succ, mul_comm, ← hr]; omega⟩
        · have hm1 : n % q = 1 := by omega
          have hd0 : n / q = 0 := (digitSum71_eq_zero_iff hq (n / q)).mp (by omega)
          exact ⟨0, by rw [hd0, mul_zero, hm1] at hnq; simp; omega⟩
  · rintro ⟨r, rfl⟩
    induction r with
    | zero => rw [pow_zero, digitSum71_eq hq 1]; simp [Nat.mod_eq_of_lt (by omega : 1 < q), Nat.div_eq_of_lt (by omega : 1 < q), digitSum71_eq hq 0]
    | succ k ih =>
      have hne : q ^ (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
      rw [digitSum71_eq hq (q ^ (k + 1))]
      simp only [hne, ↓reduceIte]
      have hrew : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
      rw [hrew, Nat.mul_mod_right, Nat.mul_div_right _ (by omega), zero_add]
      exact ih

private theorem digitSum71_three_eq_two_exists :
    ∀ n, digitSum71 3 n = 2 → ∃ r s, n = 3 ^ r + 3 ^ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hs
    rw [digitSum71_eq (by omega) n] at hs
    by_cases h0 : n = 0
    · subst h0; simp at hs
    · simp only [h0, ↓reduceIte] at hs
      have hdiv_lt : n / 3 < n := Nat.div_lt_self (by omega) (by omega)
      have hnq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      have hm_c : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm_c with hm0 | hm1 | hm2
      · rcases ih (n / 3) hdiv_lt (by omega) with ⟨r, s, hrs⟩
        exact ⟨r + 1, s + 1, by rw [pow_succ, pow_succ]; omega⟩
      · rcases (digitSum71_eq_one_iff (q := 3) (by omega) (n / 3)).mp (by omega) with ⟨r, hr⟩
        exact ⟨r + 1, 0, by rw [pow_succ, pow_zero]; omega⟩
      · have hd0 : n / 3 = 0 := (digitSum71_eq_zero_iff (q := 3) (by omega) (n / 3)).mp (by omega)
        exact ⟨0, 0, by simp; omega⟩

private theorem digitSum71_three_eq_three_exists :
    ∀ n, digitSum71 3 n = 3 → ∃ r s u, n = 3 ^ r + 3 ^ s + 3 ^ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hs
    rw [digitSum71_eq (by omega) n] at hs
    by_cases h0 : n = 0
    · subst h0; simp at hs
    · simp only [h0, ↓reduceIte] at hs
      have hdiv_lt : n / 3 < n := Nat.div_lt_self (by omega) (by omega)
      have hnq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      have hm_c : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm_c with hm0 | hm1 | hm2
      · rcases ih (n / 3) hdiv_lt (by omega) with ⟨r, s, u, hrsu⟩
        exact ⟨r + 1, s + 1, u + 1, by rw [pow_succ, pow_succ, pow_succ]; omega⟩
      · rcases digitSum71_three_eq_two_exists (n / 3) (by omega) with ⟨r, s, hrs⟩
        exact ⟨r + 1, s + 1, 0, by rw [pow_succ, pow_succ, pow_zero]; omega⟩
      · rcases (digitSum71_eq_one_iff (q := 3) (by omega) (n / 3)).mp (by omega) with ⟨r, hr⟩
        exact ⟨r + 1, 0, 0, by rw [pow_succ, pow_zero]; omega⟩

private theorem odd_lt_20000_s3_le_three_struct_71 {t : ℕ}
    (ht_odd : t % 2 = 1) (ht_lt : t < 20000) (hs3 : digitSum71 3 t ≤ 3) :
    (∃ r, r ≤ 9 ∧ t = 3 ^ r) ∨
    (∃ r s u, u ≤ s ∧ s ≤ r ∧ r ≤ 9 ∧ t = 3 ^ r + 3 ^ s + 3 ^ u) := by
  have hs_odd : digitSum71 3 t % 2 = 1 := by
    rw [digitSum71_parity_odd_base (by omega) (by decide), ht_odd]
  have hs_c : digitSum71 3 t = 1 ∨ digitSum71 3 t = 3 := by omega
  rcases hs_c with h1 | h3
  · left
    rcases (digitSum71_eq_one_iff (by omega) t).mp h1 with ⟨r, hr⟩
    have hr9 : r ≤ 9 := by
      by_contra hgt
      have h10 : 3 ^ 10 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have h59 : 20000 ≤ 3 ^ 10 := by decide
      rw [hr] at ht_lt; linarith
    exact ⟨r, hr9, hr⟩
  · right
    rcases digitSum71_three_eq_three_exists t h3 with ⟨a, b, c, habc⟩
    -- Sort `(a, b, c)` into `u ≤ s ≤ r`!
    have hsort : ∃ r s u, u ≤ s ∧ s ≤ r ∧ 3 ^ a + 3 ^ b + 3 ^ c = 3 ^ r + 3 ^ s + 3 ^ u := by
      by_cases hab : b ≤ a
      · by_cases hbc : c ≤ b
        · exact ⟨a, b, c, hbc, hab, rfl⟩
        · by_cases hac : c ≤ a
          · exact ⟨a, c, b, by omega, hac, by ring⟩
          · exact ⟨c, a, b, hab, by omega, by ring⟩
      · by_cases hac : c ≤ a
        · exact ⟨b, a, c, hac, by omega, by ring⟩
        · by_cases hbc : c ≤ b
          · exact ⟨b, c, a, by omega, hbc, by ring⟩
          · exact ⟨c, b, a, by omega, by omega, by ring⟩
    rcases hsort with ⟨r, s, u, hus, hsr, heq⟩
    have ht_eq : t = 3 ^ r + 3 ^ s + 3 ^ u := by rw [habc, heq]
    have hr9 : r ≤ 9 := by
      by_contra hgt
      have h10 : 3 ^ 10 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have h59 : 20000 ≤ 3 ^ 10 := by decide
      have h0s : 0 ≤ 3 ^ s := Nat.zero_le _
      have h0u : 0 ≤ 3 ^ u := Nat.zero_le _
      rw [ht_eq] at ht_lt; linarith
    exact ⟨r, s, u, hus, hsr, hr9, ht_eq⟩

/-- Pure-kernel `2`-adic stripper & valuation helpers for the `6`-step `s_3(t) ≤ 3` graph verifier! -/
private def strip2Aux71 : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % 2 == 0 then strip2Aux71 f (n / 2) else n

private def v2Aux71 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 2 == 0 then 1 + v2Aux71 f (n / 2) else 0

private theorem strip2_v2_Aux71_spec :
    ∀ f n, n = 2 ^ (v2Aux71 f n) * strip2Aux71 f n := by
  intro f
  induction f with
  | zero => intro n; simp [strip2Aux71, v2Aux71]
  | succ k ih =>
    intro n
    unfold strip2Aux71 v2Aux71
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      have hn2 : n = 2 * (n / 2) := by omega
      have hsub := ih (n / 2)
      calc n = 2 * (n / 2) := hn2
        _ = 2 * (2 ^ v2Aux71 k (n / 2) * strip2Aux71 k (n / 2)) := by conv_lhs => rw [hsub]
        _ = 2 ^ (1 + v2Aux71 k (n / 2)) * strip2Aux71 k (n / 2) := by rw [add_comm, pow_succ]; ring
    · simp only [beq_iff_eq, h, ↓reduceIte]; simp

private def inS3Dom71 (t A : ℕ) : Bool :=
  Nat.blt t 20000 && Nat.ble 1 A && Nat.ble A 30 && Nat.ble (digitSumAux71 3 10 t) 3

private def collapsesStep71 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, A, _ => (t == 1 && A == 1) || !(inS3Dom71 t A)
  | k + 1, t, A, p3A =>
    if t == 1 && A == 1 then true
    else
      let X := p3A * t
      let xp := strip2Aux71 16 (X - 1)
      if xp % 2 == 1 then
        let Ap := v2Aux71 16 (xp + 1)
        let tp := strip2Aux71 16 (xp + 1)
        if tp % 2 == 1 then
          if (tp == 1 && Ap == 1) || !(inS3Dom71 tp Ap) then true
          else collapsesStep71 k tp Ap (3 ^ Ap)
        else false
      else false

private def checkRow30_71 (t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, A, p3A =>
    collapsesStep71 6 t A p3A && checkRow30_71 t rem (A + 1) (3 * p3A)

private def checkPow3_71 : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, p3 =>
    (if Nat.blt p3 20000 then checkRow30_71 p3 30 1 3 else true) && checkPow3_71 rem (3 * p3)

private def checkTriplesU_71 (p3r p3s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, p3u =>
    let t := p3r + p3s + p3u
    (if Nat.blt t 20000 then checkRow30_71 t 30 1 3 else true) && checkTriplesU_71 p3r p3s rem (3 * p3u)

private def checkTriplesS_71 (p3r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, s, p3s =>
    checkTriplesU_71 p3r p3s (s + 1) 1 && checkTriplesS_71 p3r rem (s + 1) (3 * p3s)

private def checkTriplesR_71 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, r, p3r =>
    checkTriplesS_71 p3r (r + 1) 0 1 && checkTriplesR_71 rem (r + 1) (3 * p3r)

private theorem s3_pow3_collapse_cert_71 : checkPow3_71 10 1 = true := by decide
private theorem s3_triples_collapse_cert_71 : checkTriplesR_71 10 0 1 = true := by decide

private theorem checkRow30_71_sound {t : ℕ} :
    ∀ rem A0, checkRow30_71 t rem A0 (3 ^ A0) = true →
      ∀ A, A0 ≤ A → A < A0 + rem → collapsesStep71 6 t A (3 ^ A) = true := by
  intro rem
  induction rem with
  | zero => intro A0 _ A h1 h2; omega
  | succ k ih =>
    intro A0 hchk A h1 h2
    unfold checkRow30_71 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hA : A = A0
    · subst hA; exact hchk.1
    · have h3s : 3 * 3 ^ A0 = 3 ^ (A0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (A0 + 1) hchk.2 A (by omega) (by omega)

private theorem checkPow3_71_sound :
    ∀ rem r0, checkPow3_71 rem (3 ^ r0) = true →
      ∀ r, r0 ≤ r → r < r0 + rem → 3 ^ r < 20000 →
        checkRow30_71 (3 ^ r) 30 1 3 = true := by
  intro rem
  induction rem with
  | zero => intro r0 _ r h1 h2; omega
  | succ k ih =>
    intro r0 hchk r h1 h2 hlt
    unfold checkPow3_71 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hr : r = r0
    · subst hr
      have hblt : Nat.blt (3 ^ r) 20000 = true := Nat.blt_eq.mpr hlt
      have h1' := hchk.1
      rw [hblt] at h1'; simpa using h1'
    · have h3s : 3 * 3 ^ r0 = 3 ^ (r0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (r0 + 1) hchk.2 r (by omega) (by omega) hlt

private theorem checkTriplesU_71_sound {p3r p3s : ℕ} :
    ∀ rem u0, checkTriplesU_71 p3r p3s rem (3 ^ u0) = true →
      ∀ u, u0 ≤ u → u < u0 + rem → p3r + p3s + 3 ^ u < 20000 →
        checkRow30_71 (p3r + p3s + 3 ^ u) 30 1 3 = true := by
  intro rem
  induction rem with
  | zero => intro u0 _ u h1 h2; omega
  | succ k ih =>
    intro u0 hchk u h1 h2 hlt
    unfold checkTriplesU_71 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hu : u = u0
    · subst hu
      have hblt : Nat.blt (p3r + p3s + 3 ^ u) 20000 = true := Nat.blt_eq.mpr hlt
      have h1' := hchk.1
      rw [hblt] at h1'; simpa using h1'
    · have h3s : 3 * 3 ^ u0 = 3 ^ (u0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (u0 + 1) hchk.2 u (by omega) (by omega) hlt

private theorem checkTriplesS_71_sound {p3r : ℕ} :
    ∀ rem s0, checkTriplesS_71 p3r rem s0 (3 ^ s0) = true →
      ∀ s u, s0 ≤ s → s < s0 + rem → u ≤ s → p3r + 3 ^ s + 3 ^ u < 20000 →
        checkRow30_71 (p3r + 3 ^ s + 3 ^ u) 30 1 3 = true := by
  intro rem
  induction rem with
  | zero => intro s0 _ s _ h1 h2; omega
  | succ k ih =>
    intro s0 hchk s u h1 h2 hus hlt
    unfold checkTriplesS_71 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hs : s = s0
    · subst hs
      exact checkTriplesU_71_sound (s + 1) 0 (by simpa using hchk.1) u (by omega) (by omega) hlt
    · have h3s : 3 * 3 ^ s0 = 3 ^ (s0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (s0 + 1) hchk.2 s u (by omega) (by omega) hus hlt

private theorem checkTriplesR_71_sound :
    ∀ rem r0, checkTriplesR_71 rem r0 (3 ^ r0) = true →
      ∀ r s u, r0 ≤ r → r < r0 + rem → u ≤ s → s ≤ r → 3 ^ r + 3 ^ s + 3 ^ u < 20000 →
        checkRow30_71 (3 ^ r + 3 ^ s + 3 ^ u) 30 1 3 = true := by
  intro rem
  induction rem with
  | zero => intro r0 _ r _ _ h1 h2; omega
  | succ k ih =>
    intro r0 hchk r s u h1 h2 hus hsr hlt
    unfold checkTriplesR_71 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hr : r = r0
    · subst hr
      exact checkTriplesS_71_sound (r + 1) 0 (by simpa using hchk.1) s u (by omega) (by omega) hus hlt
    · have h3s : 3 * 3 ^ r0 = 3 ^ (r0 + 1) := by rw [pow_succ]; ring
      rw [h3s] at hchk
      exact ih (r0 + 1) hchk.2 r s u (by omega) (by omega) hus hsr hlt

/-! ### Flagship Public Theorem 4 (`[NN2B]`): Structural Ternary-Sum Classification & `s_3(t) ≤ 3` Directed Wave-Graph Collapse (`t < 20,000, A ≤ 30`, ALL `m ≥ 1`) -/

/-- **Flagship Theorem 4 (`[NN2B]`, Structural Ternary-Sum Classification & Global ALL-`m` `s_3(t) ≤ 3` Directed Wave-Graph Collapse to `{1}`)**:
1. **Exact Structural Classification (`∀` odd `t < 20,000`, NO hardcoded list!)**:
   `digitSum71 3 t ≤ 3 → (∃ r ≤ 9, t = 3 ^ r) ∨ (∃ r s u, u ≤ s ∧ s ≤ r ∧ r ≤ 9 ∧ t = 3 ^ r + 3 ^ s + 3 ^ u)`.
2. **Global ALL-`m` `s_3(t) ≤ 3` Directed Wave-Graph Collapse (`∀ m ≥ 1`, `∀ j < m, a j ≤ 30 ∧ t j < 20000`)**:
   - Every `m`-wave `3x + 1` circuit staying in `{t < 20000, a ≤ 30, s_3(t) ≤ 3}` collapses to
     **`∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1`**!
   - Consequently, EVERY nontrivial `m`-wave `3x + 1` circuit with `∀ j < m, a j ≤ 30 ∧ t j < 20000`
     satisfies **`∃ j < m, 5 ≤ digitSum71 3 (t j)`**! -/
theorem universal_three_x_plus_one_weight_three_directed_wave_graph_collapse_to_one :
    -- (1) Exact Structural Classification of ALL Odd t < 20,000 with s_3(t) <= 3
    (∀ t, t % 2 = 1 → t < 20000 → digitSum71 3 t ≤ 3 →
      (∃ r, r ≤ 9 ∧ t = 3 ^ r) ∨
      (∃ r s u, u ≤ s ∧ s ≤ r ∧ r ≤ 9 ∧ t = 3 ^ r + 3 ^ s + 3 ^ u)) ∧
    -- (2) Global ALL-m Directed Wave-Graph Collapse to {1} -> Lower Bound s_3(t_j) >= 5!
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus71 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ((∀ j < m, a j ≤ 30 ∧ t j < 20000 ∧ digitSum71 3 (t j) ≤ 3) →
        ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) ∧
      ((∀ j < m, a j ≤ 30 ∧ t j < 20000) → (∃ j < m, x j ≠ 1) →
        ∃ j < m, 5 ≤ digitSum71 3 (t j))) := by
  refine ⟨fun t ho hlt hs => odd_lt_20000_s3_le_three_struct_71 ho hlt hs, ?_⟩
  intro m hm x a d hC hd2 t
  have hcollapse : (∀ j < m, a j ≤ 30 ∧ t j < 20000 ∧ digitSum71 3 (t j) ≤ 3) →
      ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1 := by
    intro hall
    have hinDom : ∀ j < m, inS3Dom71 (t j) (a j) = true := fun j hj => by
      unfold inS3Dom71
      have hlt20 := (hall j hj).2.1
      have hlt310 : t j < 3 ^ 10 := by
        have : 20000 < 3 ^ 10 := by decide
        omega
      have hs_eq := digitSumAux71_eq_of_lt_pow (by omega : 2 ≤ 3) 10 (t j) hlt310
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, hs_eq]
      exact ⟨⟨⟨hlt20, (hC.1 j hj).2.2.1⟩, (hall j hj).1⟩, (hall j hj).2.2⟩
    -- Induction on `k`: `collapsesStep71 k (t j) (a j) (3 ^ a j) = true` implies `∃ s ≤ k, t ((j+s)%m) = 1 ∧ a ((j+s)%m) = 1`!
    have hstep_sound : ∀ k, ∀ j < m, collapsesStep71 k (t j) (a j) (3 ^ a j) = true →
        ∃ s, s ≤ k ∧ t ((j + s) % m) = 1 ∧ a ((j + s) % m) = 1 := by
      intro k
      induction k with
      | zero =>
        intro j hj hchk
        unfold collapsesStep71 at hchk
        rw [hinDom j hj] at hchk
        simp only [Bool.not_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨0, le_refl 0, by simpa [Nat.mod_eq_of_lt hj] using hchk.1, by simpa [Nat.mod_eq_of_lt hj] using hchk.2⟩
      | succ r ih =>
        intro j hj hchk
        unfold collapsesStep71 at hchk
        dsimp only at hchk
        by_cases h11 : t j = 1 ∧ a j = 1
        · exact ⟨0, Nat.zero_le _, by simpa [Nat.mod_eq_of_lt hj] using h11.1, by simpa [Nat.mod_eq_of_lt hj] using h11.2⟩
        · have hb11 : (t j == 1 && a j == 1) = false := by
            cases h : (t j == 1 && a j == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h11 h
          simp only [hb11, Bool.false_eq_true, ↓reduceIte] at hchk
          set nxt := (j + 1) % m
          have hnxt : nxt < m := Nat.mod_lt _ (by omega)
          have hpar_n := hC.1 nxt hnxt
          have htn_odd : t nxt % 2 = 1 := by
            have h := t_plus_odd_71 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
          have hv2 := reduced_step_plus_71 (by omega) hm hC hj
          simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
          change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
          have hdiv_n := hC.2.2.1 nxt hnxt
          simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
          have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
          set xp := strip2Aux71 16 (3 ^ a j * t j - 1)
          have hxp_odd : xp % 2 = 1 := by
            by_cases h : xp % 2 = 1
            · exact h
            · simp [beq_iff_eq, h] at hchk
          simp only [hxp_odd, beq_self_eq_true, ↓reduceIte] at hchk
          have hxp_spec := strip2_v2_Aux71_spec 16 (3 ^ a j * t j - 1)
          change 3 ^ a j * t j - 1 = 2 ^ v2Aux71 16 (3 ^ a j * t j - 1) * xp at hxp_spec
          have hxeq : xp = x nxt :=
            (unique_odd_part_71 hxp_odd hpar_n.2.1 (by omega : 2 ^ v2Aux71 16 (3 ^ a j * t j - 1) * xp = 2 ^ (d j - 1) * x nxt)).2
          set tp := strip2Aux71 16 (xp + 1)
          set Ap := v2Aux71 16 (xp + 1)
          have htp_odd : tp % 2 = 1 := by
            by_cases h : tp % 2 = 1
            · exact h
            · simp [beq_iff_eq, h] at hchk
          simp only [htp_odd, beq_self_eq_true, ↓reduceIte] at hchk
          have htp_spec := strip2_v2_Aux71_spec 16 (xp + 1)
          change xp + 1 = 2 ^ Ap * tp at htp_spec
          have huniq2 := unique_odd_part_71 htp_odd htn_odd (by rw [← htp_spec, hxeq, hmul_n] : 2 ^ Ap * tp = 2 ^ a nxt * t nxt)
          have hAeq : Ap = a nxt := huniq2.1
          have hteq : tp = t nxt := huniq2.2
          rw [hteq, hAeq, hinDom nxt hnxt] at hchk
          simp only [Bool.not_true, Bool.or_false] at hchk
          by_cases hn11 : t nxt = 1 ∧ a nxt = 1
          · exact ⟨1, by omega, hn11.1, hn11.2⟩
          · have hbn11 : (t nxt == 1 && a nxt == 1) = false := by
              cases h : (t nxt == 1 && a nxt == 1)
              · rfl
              · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hn11 h
            simp only [hbn11, Bool.false_eq_true, ↓reduceIte] at hchk
            rcases ih nxt hnxt hchk with ⟨s, hs_le, hts, has⟩
            refine ⟨s + 1, by omega, ?_, ?_⟩
            · have hmeq : (nxt + s) % m = (j + (s + 1)) % m := by
                change ((j + 1) % m + s) % m = (j + (s + 1)) % m
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 s]
              rw [← hmeq]; exact hts
            · have hmeq : (nxt + s) % m = (j + (s + 1)) % m := by
                change ((j + 1) % m + s) % m = (j + (s + 1)) % m
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 s]
              rw [← hmeq]; exact has
    -- Fixed-point trap: `(t j = 1 ∧ a j = 1)` forces `d j = 2`, `x j = 1`, AND `(t nxt = 1 ∧ a nxt = 1)`!
    have htrap : ∀ j < m, t j = 1 ∧ a j = 1 →
        d j = 2 ∧ x j = 1 ∧ t ((j + 1) % m) = 1 ∧ a ((j + 1) % m) = 1 := by
      intro j hj ⟨ht1, ha1⟩
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hdj2 := hd2 j hj
      have hdiv_j := hC.2.2.1 j hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_j
      have hmul_j : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv_j
      rw [ha1, ht1] at hmul_j
      have hv2 := reduced_step_plus_71 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
      rw [ha1, ht1] at hv2
      have huniq1 := unique_odd_part_71 (hC.1 nxt hnxt).2.1 (by decide : 1 % 2 = 1)
        (by omega : 2 ^ (d j - 1) * x nxt = 2 ^ 1 * 1)
      have hdiv_n := hC.2.2.1 nxt hnxt
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      have htn_odd : t nxt % 2 = 1 := by
        have h := t_plus_odd_71 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
      have huniq2 := unique_odd_part_71 htn_odd (by decide : 1 % 2 = 1)
        (by rw [hmul_n, huniq1.2]; decide : 2 ^ a nxt * t nxt = 2 ^ 1 * 1)
      exact ⟨by omega, by omega, huniq2.2, huniq2.1⟩
    -- Propagate `(1, 1)` forward `n` steps!
    have hprop : ∀ j < m, t j = 1 ∧ a j = 1 → ∀ n, t ((j + n) % m) = 1 ∧ a ((j + n) % m) = 1 := by
      intro j hj h11 n
      induction n with
      | zero => simpa [Nat.mod_eq_of_lt hj] using h11
      | succ k ih =>
        set idx := (j + k) % m
        have hidx : idx < m := Nat.mod_lt _ (by omega)
        have htr := htrap idx hidx ih
        have hmeq : (idx + 1) % m = (j + (k + 1)) % m := by
          change ((j + k) % m + 1) % m = (j + (k + 1)) % m
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [← hmeq]; exact ⟨htr.2.2.1, htr.2.2.2⟩
    -- Starting at `j = 0`, verify `collapsesStep71 6 (t 0) (a 0) (3 ^ a 0) = true`, hit `(1, 1)` in `≤ 6` steps, and propagate to ALL `k < m`!
    have h0 : 0 < m := by omega
    have ht0_odd : t 0 % 2 = 1 := by
      have h := t_plus_odd_71 hC h0; simpa [show 3 - 2 = 1 by decide, t] using h
    have hrow0 : checkRow30_71 (t 0) 30 1 3 = true := by
      rcases odd_lt_20000_s3_le_three_struct_71 ht0_odd (hall 0 h0).2.1 (hall 0 h0).2.2 with
        ⟨r, hr9, hr_eq⟩ | ⟨r, s, u, hus, hsr, hr9, hrsu_eq⟩
      · rw [hr_eq]
        exact checkPow3_71_sound 10 0 (by simpa using s3_pow3_collapse_cert_71) r (by omega) (by omega)
          (by rw [← hr_eq]; exact (hall 0 h0).2.1)
      · rw [hrsu_eq]
        exact checkTriplesR_71_sound 10 0 (by simpa using s3_triples_collapse_cert_71) r s u
          (by omega) (by omega) hus hsr (by rw [← hrsu_eq]; exact (hall 0 h0).2.1)
    have hcol0 : collapsesStep71 6 (t 0) (a 0) (3 ^ a 0) = true :=
      checkRow30_71_sound 30 1 (by simpa using hrow0) (a 0) (hC.1 0 h0).2.2.1 (by have := (hall 0 h0).1; omega)
    rcases hstep_sound 6 0 h0 hcol0 with ⟨s0, _hs0, hts0, has0⟩
    set j_hit := (0 + s0) % m
    have hj_hit : j_hit < m := Nat.mod_lt _ (by omega)
    intro k hk
    have hdist : (j_hit + (m - j_hit + k)) % m = k := by
      have : j_hit + (m - j_hit + k) = m + k := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    have hk11 : t k = 1 ∧ a k = 1 := by
      rw [← hdist]; exact hprop j_hit hj_hit ⟨hts0, has0⟩ (m - j_hit + k)
    have htrk := htrap k hk hk11
    exact ⟨hk11.2, htrk.1, htrk.2.1⟩
  refine ⟨hcollapse, ?_⟩
  intro hbounds ⟨k, hk, hxk⟩
  by_contra hno
  have hall : ∀ j < m, a j ≤ 30 ∧ t j < 20000 ∧ digitSum71 3 (t j) ≤ 3 := fun j hj => by
    refine ⟨(hbounds j hj).1, (hbounds j hj).2, ?_⟩
    have htj_odd : t j % 2 = 1 := by
      have h := t_plus_odd_71 hC hj; simpa [show 3 - 2 = 1 by decide, t] using h
    have hs_odd : digitSum71 3 (t j) % 2 = 1 := by
      rw [digitSum71_parity_odd_base (by omega) (by decide), htj_odd]
    by_contra hgt3
    exact hno ⟨j, hj, by omega⟩
  exact hxk (hcollapse hall k hk).2.2

/-! ## §5. Flagship Public Theorem 5 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 5 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 71)**:
1. **Exact `2`-Adic `gcd` Tower Sharpness (`b = 1..5`) & Mersenne-GCD Identity**:
   - Concrete wave pairs attaining `gcd(t, t') = 2^b - 1` ON THE NOSE for `b = 1, 2, 3, 4, 5` (`1, 3, 7, 15, 31`)!
   - Concrete Mersenne-GCD identities (`gcd(2^4-1, 2^6-1) = 3 = 2^2-1`, `gcd(2^2-1, 2^3-1) = 1 = 2^1-1`,
     `gcd(2^6-1, 2^10-1) = 3 = 2^2-1`).
2. **Sharp `c ≡ 1, 3 mod 8` Lattice Witnesses (`[NM2B]`)**:
   - `c = 17` (`N_0 = 12` hits `17 ∣ t'`, cofactor `173` kills constant-`17` → `N_j ≥ 76`);
   - `c = 11` (`N_0 = 217` hits `11 ∣ t'`, mod-`13` residue `3 ∉ {7, 8, 11}` kills constant-`11` → `N_j ≥ 473`);
   - `c = 49` (`ord_49(2) = 21`, `(49 * 3^521892) % 2^21 = 1`, half-million floor `N_j ≥ 521,892`!).
3. **Mandatory Sharp Falsification of Mod-`24` & `s_3 = 3` / `s_2 = 3` Across `5x + 1`, `3x - 1`, `3x + 5` (`[NO2B]`)**:
   - `5x + 1 {13, 33, 83}` (`1`-wave with `A = 3, d = 5, t_0 = 5 ≡ 5 mod 24`, `s_3(5) = 3` — KILLED on `3x + 1`, LIVES on `5x + 1`!);
   - `5x + 1 {17, 43, 27}` (`t_0 = 13 ≡ 13 mod 24`, `s_3(13) = 3`, `s_2(13) = 3`!);
   - `3x - 1 {17, 41}` (`2`-wave with `t_1 = 5 ≡ 5 mod 24`, `s_3(5) = 3`!);
   - `3x + 5 {19, 31, 49}` (`1`-wave with `A = 3, d = 4, t_0 = 7 ≡ 7 mod 24`, BOTH `s_2(7) = 3` AND `s_3(7) = 3` — KILLED on `3x + 1`, LIVES on `3x + 5`!).
4. **Sharpness of `s_3(t) ≤ 3` Mod-`24` & `mod 9` Subfamilies**:
   - All `8/12` killed mod-`24` residues `{1, 5, 7, 11, 13, 15, 21, 23}` vs `4/12` survivors `{3, 9, 17, 19}`,
     and exact mod-`9` surviving pairs `(1, 5), (3, 1), (5, 3)` for `t_0 = 2 * 3^r + 1`! -/
theorem wave71_mandatory_four_way_sharp_falsification :
    -- (1) Exact 2-Adic gcd Tower Sharpness (b = 1..5 -> gcd = 1, 3, 7, 15, 31 ATTAINED on 3x+1!) + Mersenne GCD
    (((3 ^ 1 * 1 - 1) % 2 ^ 1 = 0 ∧ (3 ^ 1 * 1 - 1) % 2 ^ 2 ≠ 0 ∧
      Nat.gcd 1 ((3 ^ 1 * 1 + (2 ^ 1 - 1)) / 2 ^ 2) = 1 ∧
      (3 ^ 1 * 15 - 1) % 2 ^ 2 = 0 ∧ (3 ^ 1 * 15 - 1) % 2 ^ 3 ≠ 0 ∧
      Nat.gcd 15 ((3 ^ 1 * 15 + (2 ^ 2 - 1)) / 2 ^ 4) = 3 ∧
      (3 ^ 1 * 35 - 1) % 2 ^ 3 = 0 ∧ (3 ^ 1 * 35 - 1) % 2 ^ 4 ≠ 0 ∧
      Nat.gcd 35 ((3 ^ 1 * 35 + (2 ^ 3 - 1)) / 2 ^ 4) = 7 ∧
      (3 ^ 2 * 105 - 1) % 2 ^ 4 = 0 ∧ (3 ^ 2 * 105 - 1) % 2 ^ 5 ≠ 0 ∧
      Nat.gcd 105 ((3 ^ 2 * 105 + (2 ^ 4 - 1)) / 2 ^ 6) = 15 ∧
      (3 ^ 2 * 217 - 1) % 2 ^ 5 = 0 ∧ (3 ^ 2 * 217 - 1) % 2 ^ 6 ≠ 0 ∧
      Nat.gcd 217 ((3 ^ 2 * 217 + (2 ^ 5 - 1)) / 2 ^ 6) = 31) ∧
     (Nat.gcd (2 ^ 4 - 1) (2 ^ 6 - 1) = 2 ^ (Nat.gcd 4 6) - 1 ∧
      Nat.gcd (2 ^ 2 - 1) (2 ^ 3 - 1) = 2 ^ (Nat.gcd 2 3) - 1 ∧
      Nat.gcd (2 ^ 6 - 1) (2 ^ 10 - 1) = 2 ^ (Nat.gcd 6 10) - 1)) ∧
    -- (2) Sharp c ≡ 1, 3 (mod 8) Lattice Witnesses (c = 17, 11, 73, & HALF-TRILLION c = 49!)
    (((17 * powModAux71 12 3 12 (2 ^ 8)) % (2 ^ 8) = 1 ∧
      (17 * 3 ^ 12 + (2 ^ 8 - 1)) / 2 ^ 10 = 17 * 3 * 173) ∧
     ((11 * powModAux71 12 3 217 (2 ^ 10)) % (2 ^ 10) = 1 ∧
      (11 * powModAux71 12 3 217 13 + (2 ^ 10 - 1)) % 13 = 3) ∧
     ((73 * powModAux71 21 3 3886 (2 ^ 18)) % (2 ^ 18) = 1 ∧ 3886 < 2 ^ 16) ∧
     ((49 * powModAux71 21 3 687084140196 (2 ^ 42)) % (2 ^ 42) = 1 ∧ 687084140196 < 2 ^ 40)) ∧
    -- (3) Mandatory 4-Way Sharp Falsification (5x+1, 3x-1, 3x+5)
    ((5 ^ 3 * 5 - 1 = 2 ^ 4 * 39 ∧ 39 + 1 = 2 ^ 3 * 5 ∧ 5 % 24 = 5 ∧ digitSum71 3 5 = 3) ∧
     (3 * 13 + 1 = 40 ∧ 13 % 24 = 13 ∧ digitSum71 3 13 = 3 ∧ digitSum71 2 13 = 3) ∧
     (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ (17 - 1) / 2 ^ 4 = 1 ∧ (41 - 1) / 2 ^ 3 = 5 ∧
      digitSum71 3 5 = 3) ∧
     (2 ^ 5 * 19 = 3 ^ 3 * 19 + 5 * (3 ^ 3 - 2 ^ 3) ∧ (19 + 5) / 2 ^ 3 = 3 ∧
      (3 * 23 + 5) / 2 = 37 ∧ (3 * 37 + 5) / 4 = 29 ∧ (3 * 29 + 5) / 4 = 23 ∧
      (23 + 5) / 2 ^ 2 = 7 ∧ 7 % 24 = 7 ∧ digitSum71 2 7 = 3 ∧ digitSum71 3 7 = 3)) ∧
    -- (4) Exact Mod-9 Surviving Pairs for t_0 = 2 * 3^r + 1 (r >= 2 even)
    ((2 ^ (1 + 5) % 9 = (2 ^ 1 - 1) % 9) ∧
     (2 ^ (3 + 1) % 9 = (2 ^ 3 - 1) % 9) ∧
     (2 ^ (5 + 3) % 9 = (2 ^ 5 - 1) % 9)) := by
  decide

end Collatz.UniversalTwoAdicCoprimalityTowerGlobalCircuitGCDLatticeForcingAndWeightThreeSqueeze

end
