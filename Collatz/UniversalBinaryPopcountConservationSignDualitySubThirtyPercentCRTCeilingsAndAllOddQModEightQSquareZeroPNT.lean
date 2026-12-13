module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Universal Pure-`ℕ` Binary Popcount Conservation & Sign Duality (`qx + 1: K` vs `qx - 1: B`),
# Global Binary-Popcount Cycle Exclusions, Sub-`30%` (`29.42%`) `T`-Parametric CRT-Sharpened
# Uncapped Ceilings, & Universal All-Odd-`q` `mod (8 q^2)` CRT Tower (`t_j ≥ 8 q^2 - 1`)
(`0` `Collatz/` Deps, `0` `ℝ`, `0` `ZMod`, ONLY `2` Mathlib Tactic Imports)

This standalone pure-theory module (ONLY `2` Mathlib tactic imports, `0` `Collatz/` dependencies,
`0` `ℝ`, `0` `ZMod`, zero finite tables/censuses) formalizes Reports `ND` (`[ND2B]`), `NE` (`[NE2B]`),
`NF` (`[NF2B]`), and `NG` (`[NG2B]`) across five universal infinite-family theorems (`∀` odd `q ≥ 3`,
`∀ m ≥ 1`, `∀ A ≥ 1`, `∀ T ≥ 2`, UNBOUNDED `a_j, d_j`):

1. **Exact Pure-`ℕ` Binary Popcount Conservation, `+1 / -1` Sign Duality, & General Odd-`c` Kummer Carry
   Law (`§1`, `[NE2B + NF2B]`!)**:
   - **EXACT `q x + 1` Wave & Global Conservation (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
     `s_2(q ^ a_j * t_j) = s_2(t_{j+1}) + a_{j+1}` and `∑ s_2(q ^ a_j * t_j) = ∑ s_2(t_j) + K`!
   - **EXACT `q x - 1` Sign-Dual Conservation (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
     `s_2(q ^ a_j * t_j) = s_2(t_{j+1}) + b_j` and `∑ s_2(q ^ a_j * t_j) = ∑ s_2(t_j) + B`!
   - **`[NF2B]` Exact Binary-Block Lemma & General Odd-`c` Kummer Carry Law (`∀` odd `c ≥ 1`)**:
     `c < 2 ^ b → s_2(c * (2 ^ b - 1)) = b`, `s_2(t_{j+1}) + b_j + a_{j+1} ≤ s_2(q^{a_j} t_j) + s_2(c(2^{b_j}-1))`,
     and `c < 2^{b_j} → s_2(t_{j+1}) + a_{j+1} ≤ s_2(q^{a_j} t_j)`!

2. **Global Pure-`ℕ` Binary-Popcount Cycle Exclusions for `3x + 1` (`§2`, `[NE2B + NF2B]`!)**:
   On **EVERY** nontrivial `3x + 1` `m`-wave circuit (`∀ m ≥ 1`):
   - `3 ≤ s_2(3^{a_j} t_j)`, `3 ≤ s_2(t_j) + a_j`, `3 * m ≤ ∑ s_2(t_j) + K`;
   - Infinite Jacobsthal-family wave exclusion `3^{a_j} t_j ≠ 2^k + 1` & unconditional `a_j = 1 ⇒ 5 ≤ t_j`;
   - Adjacent weight-`≤ 2` exclusion & ALL-`m` `1`-up `5/2` average Hamming-weight floor `5 * m ≤ 2 * ∑ s_2(t_j)`!

2b. **Unconditional All-`A` `1`-Wave Mersenne-Peak LTE Proof & Non-Overlap Separation (`§2b`, `[NF2B + NG2B]`!)**:
   - **5-Line Pure-`ℕ` All-`A` `1`-Wave Mersenne-Peak LTE Theorem (`∀ A, b ≥ 1`, ZERO `A` cap, ZERO Baker!)**:
     `3 ^ A - 1 = 2 ^ b * (2 ^ A - 1) ↔ A = 1 ∧ b = 1` (via `2`-adic LTE `2^e ∣ 3^(2k) - 1 → 2^e ≤ 8 k`
     and `∀ A ≥ 10, 4 A · 2^A < 3^A`)!
   - **Elementary `s_2(3^A) ≥ 3` (`∀ A ≥ 3`) & Unconditional All-`A` Non-Overlap Separation Theorem**:
     whenever `2 * 3^{a_j} ≤ 2^r` and `t_j = 2^r + 1`, `s_2(3^{a_j}) + 1 ≤ s_2(t_{j+1})` (hence `3 ≤ s_2(t_{j+1})`,
     and `4 ≤ s_2(t_{j+1})` for `a_j ≥ 3`!)!

3. **BREAKING `< 30%` (`29.42%`!) — Universal `T`-Parametric All-`A ≥ 1` CRT-Sharpened Uncapped
   Ceilings & Universal All-Odd-`q` `mod (8 q^2)` CRT Tower (`§3`, `[ND2B]`!)**:
   - Universal `T`-parametric (`∀ T ≥ 2, ∀ m ≥ 1`, ZERO `A = 1` exception!) ceilings:
     `G_+ / G_-` (`50.09%` at `T = 215`), `G_{++} / G_-` (`38.77%`), & **`G_+ / G_{3/4}` (`29.42% < 30%`!)**;
   - Universal ALL-odd-`q ≥ 3` `mod (8 q^2)` simultaneous CRT uniqueness + `8 q^2 - 1` witnesses (`71..1351`)!

4. **Mandatory 4-Way Sharp Falsification (`§4`, `decide`, `0` axioms)**:
   Sub-`30%` / `39%` / `50.2%` certificates, `8 q^2 - 1` witnesses, `+1 / -1` popcount conservation on
   `3x + 1 {1}`, ALL 3 positive `5x + 1` cycles, BOTH `3x - 1` cycles, affine `3x + 5`, & `ℤ_{(2)}` circuits.
-/

namespace Collatz.UniversalBinaryPopcountConservationSignDualitySubThirtyPercentCRTCeilingsAndAllOddQModEightQSquare

/-! ## §0. Public Definitions -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`+c` sign). -/
def HetWaveCircuitPlus68 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j + c)

/-- Heterogeneous `m`-wave `q x - c` sign-dual circuit (`-c` sign, `2 ^ a j ∣ (q - 2) * x j - c`
with `c < (q - 2) * x j`). -/
def HetWaveCircuitMinus68 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c)) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j - c)

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPref68 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPref68 f k + f k

/-- Prefix product `∏_{j=0}^{k-1} f j`. -/
def prodPref68 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodPref68 f k * f k

/-- Structural fuel-based binary popcount helper (100% kernel-reducible by `decide`). -/
def popcountAux68 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + popcountAux68 f (n / 2)

/-- Pure-`ℕ` binary Hamming weight (popcount) `s_2(n)`: number of `1`-bits in binary representation. -/
def popcount68 (n : ℕ) : ℕ := popcountAux68 n n

/-- Universal ALL-odd-`q ≥ 3` automatic `mod 8` CRT residue of `t j`. -/
def mod8CRTResQ68 (q aj bj an : ℕ) : ℕ :=
  let lhsPow2 := if bj + an = 2 then 4 else 0
  let subB := if bj = 1 then 1 else if bj = 2 then 3 else 7
  let invQ := if aj % 2 = 0 then 1 else q % 8
  ((8 + lhsPow2 + 8 - subB) * invQ) % 8

/-! ## §0b. Private Helpers: Elementary Arithmetic, Prefix Algebra, & Reduced Recurrences -/

private theorem prev_lt_68 {m j : ℕ} (hm : 1 ≤ m) : (j + m - 1) % m < m :=
  Nat.mod_lt _ (by omega)

private theorem prev_next_eq_68 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ((j + m - 1) % m + 1) % m = j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, hinner, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hinner : (j - 1) % m = j - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right,
        hinner, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem pow_odd_mod_two_68 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_68 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem two_pow_mul_mod_zero_68 {e k n : ℕ} (h : e ≤ k) :
    (2 ^ k * n) % 2 ^ e = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + e := ⟨k - e, by omega⟩
  rw [pow_add, show 2 ^ d * 2 ^ e * n = 2 ^ e * (2 ^ d * n) by ring, Nat.mul_mod_right]

private theorem two_pow_mod_three_68 : ∀ n, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem pow_odd_mod_eight_68 {q : ℕ} (hq : q % 2 = 1) :
    ∀ n, q ^ n % 8 = if n % 2 = 0 then 1 else q % 8 := by
  have hq2 : (q % 8) * (q % 8) % 8 = 1 := by
    have hcases : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, hq2]

private theorem sumPref68_add (f g : ℕ → ℕ) :
    ∀ k, sumPref68 (fun j => f j + g j) k = sumPref68 f k + sumPref68 g k := by
  intro k
  induction k with
  | zero => simp [sumPref68]
  | succ k ih => simp only [sumPref68, ih]; ring

private theorem sumPref68_const (c : ℕ) : ∀ k, sumPref68 (fun _ => c) k = c * k := by
  intro k
  induction k with
  | zero => simp [sumPref68]
  | succ k ih => simp only [sumPref68, ih]; ring

private theorem sumPref68_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumPref68 f k = sumPref68 g k := by
  intro k h
  induction k with
  | zero => simp [sumPref68]
  | succ k ih => simp only [sumPref68, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumPref68_le_of_pointwise {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j ≤ g j) → sumPref68 f k ≤ sumPref68 g k := by
  intro k h
  induction k with
  | zero => simp [sumPref68]
  | succ k ih =>
    simp only [sumPref68]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumPref68_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref68 (fun j => f ((j + 1) % m)) m = sumPref68 f m := by
  have haux : ∀ k, k < m → sumPref68 (fun j => f ((j + 1) % m)) k + f 0 = sumPref68 f (k + 1) := by
    intro k hk
    induction k with
    | zero => simp [sumPref68]
    | succ k ih =>
      have hk1 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      simp only [sumPref68]
      rw [hk1]
      have ih' := ih (by omega)
      simp only [sumPref68] at ih' ⊢
      linarith
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  simp only [sumPref68]
  have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  rw [hwrap, haux (m - 1) (by omega), Nat.sub_add_cancel hm]

private theorem prodPref68_mul (f g : ℕ → ℕ) :
    ∀ k, prodPref68 (fun j => f j * g j) k = prodPref68 f k * prodPref68 g k := by
  intro k
  induction k with
  | zero => simp [prodPref68]
  | succ k ih => simp only [prodPref68, ih]; ring

private theorem prodPref68_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → prodPref68 f k = prodPref68 g k := by
  intro k h
  induction k with
  | zero => simp [prodPref68]
  | succ k ih => simp only [prodPref68, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem prodPref68_pow (c : ℕ) (f : ℕ → ℕ) :
    ∀ k, prodPref68 (fun j => c ^ f j) k = c ^ sumPref68 f k := by
  intro k
  induction k with
  | zero => simp [prodPref68, sumPref68]
  | succ k ih => simp only [prodPref68, sumPref68, ih, pow_add]

private theorem prodPref68_pos {f : ℕ → ℕ} :
    ∀ k, (∀ j < k, 1 ≤ f j) → 1 ≤ prodPref68 f k := by
  intro k h
  induction k with
  | zero => simp [prodPref68]
  | succ k ih =>
    simp only [prodPref68]
    exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem prodPref68_lt_of_pointwise {f g : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ j < k, 1 ≤ f j) → (∀ j < k, f j < g j) →
      prodPref68 f k < prodPref68 g k := by
  intro k hk hpos hlt
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp only [prodPref68, one_mul]; exact hlt 0 (by omega)
    · have ih' := ih (by omega) (fun j hj => hpos j (by omega)) (fun j hj => hlt j (by omega))
      have hfk_pos : 1 ≤ f k := hpos k (by omega)
      have hfk_lt : f k < g k := hlt k (by omega)
      have hfp_pos : 1 ≤ prodPref68 f k := prodPref68_pos k (fun j hj => hpos j (by omega))
      have hgp_pos : 1 ≤ prodPref68 g k := by omega
      simp only [prodPref68]
      calc prodPref68 f k * f k
          < prodPref68 g k * f k := Nat.mul_lt_mul_of_pos_right ih' (by omega)
        _ < prodPref68 g k * g k := Nat.mul_lt_mul_of_pos_left hfk_lt (by omega)

private theorem prodPref68_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref68 (fun j => f ((j + 1) % m)) m = prodPref68 f m := by
  have haux : ∀ k, k < m → prodPref68 (fun j => f ((j + 1) % m)) k * f 0 = prodPref68 f (k + 1) := by
    intro k hk
    induction k with
    | zero => simp [prodPref68]
    | succ k ih =>
      have hk1 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      simp only [prodPref68]
      rw [hk1]
      have ih' := ih (by omega)
      simp only [prodPref68] at ih' ⊢
      calc prodPref68 (fun j => f ((j + 1) % m)) k * f (k + 1) * f 0
          = (prodPref68 (fun j => f ((j + 1) % m)) k * f 0) * f (k + 1) := by ring
        _ = (prodPref68 f k * f k) * f (k + 1) := by rw [ih']
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  simp only [prodPref68]
  have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  rw [hwrap, haux (m - 1) (by omega), Nat.sub_add_cancel hm]

private theorem prodPref68_two_tier (P : ℕ → Prop) [DecidablePred P] (c1 c2 : ℕ) :
    ∀ k, prodPref68 (fun j => if P j then c1 else c2) k =
      c1 ^ sumPref68 (fun j => if P j then 1 else 0) k *
      c2 ^ sumPref68 (fun j => if ¬ P j then 1 else 0) k := by
  intro k
  induction k with
  | zero => simp [prodPref68, sumPref68]
  | succ k ih =>
    simp only [prodPref68, sumPref68, ih]
    by_cases h : P k
    · simp only [h, not_true_eq_false, ↓reduceIte, add_zero, pow_add, pow_one]; ring
    · simp only [h, not_false_eq_true, ↓reduceIte, add_zero, pow_add, pow_one]; ring

private theorem reduced_step_plus_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus68 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) =
      q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by
  intro t
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hmul_j : 2 ^ a j * t j = (q - 2) * x j + c := Nat.mul_div_cancel' (hC.2.2 j hj)
  have hmul_n : 2 ^ a ((j + 1) % m) * t ((j + 1) % m) = (q - 2) * x ((j + 1) % m) + c :=
    Nat.mul_div_cancel' (hC.2.2 ((j + 1) % m) hj1)
  have hpos : 0 < 2 ^ a j := Nat.pow_pos (by omega)
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [show a j + d j - 1 = a j + (d j - 1) by omega, pow_add]
  have heq :
      2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) =
        2 ^ a j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) := by
    calc 2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m))
        = (2 ^ a j * 2 ^ (d j - 1)) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) := by
            rw [pow_add]; ring
      _ = 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by rw [← hpow, hmul_n]
      _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := hstep
      _ = q ^ a j * (2 ^ a j * t j) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [← hmul_j]
      _ = 2 ^ a j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos heq

private theorem reduced_step_minus_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus68 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c =
      q ^ a j * t j := by
  intro t
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hmul_j : 2 ^ a j * t j = (q - 2) * x j - c := Nat.mul_div_cancel' (hC.2.2 j hj)
  have hmul_n : 2 ^ a ((j + 1) % m) * t ((j + 1) % m) = (q - 2) * x ((j + 1) % m) - c :=
    Nat.mul_div_cancel' (hC.2.2 ((j + 1) % m) hj1)
  have hpos : 0 < 2 ^ a j := Nat.pow_pos (by omega)
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [show a j + d j - 1 = a j + (d j - 1) by omega, pow_add]
  have heq :
      2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c) =
        2 ^ a j * (q ^ a j * t j) := by
    calc 2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c)
        = (2 ^ a j * 2 ^ (d j - 1)) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) +
            2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [pow_add]; ring
      _ = 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) +
            2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [← hpow, hmul_n]
      _ = q ^ a j * ((q - 2) * x j - c) := hstep
      _ = q ^ a j * (2 ^ a j * t j) := by rw [← hmul_j]
      _ = 2 ^ a j * (q ^ a j * t j) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos heq

private theorem t_plus_pos_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hc : 1 ≤ c) (hC : HetWaveCircuitPlus68 q c m x a d)
    {j : ℕ} (hj : j < m) :
    1 ≤ ((q - 2) * x j + c) / 2 ^ a j := by
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have hne : 0 < (q - 2) * x j + c := by omega
  by_contra h0
  have hz : ((q - 2) * x j + c) / 2 ^ a j = 0 := Nat.eq_zero_of_le_zero (by omega)
  rw [hz, mul_zero] at hmul
  omega

private theorem universal_t_plus_odd_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (hc_odd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus68 q c m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  have hstep := reduced_step_plus_68 hq hm hC hj
  dsimp only at hstep
  have hlhs_even : (2 ^ (d j - 1 + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_mod_two_68 (by omega)]; simp
  have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_68 (by omega)
  have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2bm1_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_68 hq_odd (a j)
  have hrhs_even : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) +
      (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by
    rw [← hstep]; exact hlhs_even
  have hrhs_mod : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) +
      (2 ^ (d j - 1) - 1) * c) % 2 =
      ((((q - 2) * x j + c) / 2 ^ a j) % 2 + 1) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod (q ^ a j), hqa_odd, one_mul, Nat.mod_mod,
        Nat.mul_mod (2 ^ (d j - 1) - 1), h2bm1_odd, hc_odd]
  omega

private theorem universal_t_minus_odd_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (hc_odd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitMinus68 q c m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  have hstep := reduced_step_minus_68 hq hm hC hj
  dsimp only at hstep
  have hlhs_even : (2 ^ (d j - 1 + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m))) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_mod_two_68 (by omega)]; simp
  have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_68 (by omega)
  have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2bm1_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_68 hq_odd (a j)
  have hlhs_odd : (2 ^ (d j - 1 + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
      (2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
    rw [Nat.add_mod, hlhs_even, zero_add, Nat.mul_mod, h2bm1_odd, hc_odd]
  rw [hstep, Nat.mul_mod, hqa_odd, one_mul, Nat.mod_mod] at hlhs_odd
  exact hlhs_odd

private theorem wave_product_balance_plus_68 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus68 q c m x a d) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    prodPref68 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
      prodPref68 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
  intro t
  have h1 : prodPref68 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
      prodPref68 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
    prodPref68_congr m (fun j hj => (reduced_step_plus_68 hq hm hC hj).symm)
  rw [h1, prodPref68_mul, prodPref68_shift_mod t hm, prodPref68_pow,
      sumPref68_add (fun j => d j - 1) (fun j => a ((j + 1) % m)) m,
      sumPref68_shift_mod a hm, add_comm]
  rw [prodPref68_mul, prodPref68_pow, sumPref68_add a (fun j => d j - 1) m]

/-! ## §1. Private Helpers: Elementary Pure-`ℕ` Binary Popcount Calculus -/

private theorem popcountAux68_succ_of_le :
    ∀ f n, n ≤ f → popcountAux68 (f + 1) n = popcountAux68 f n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ f ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · conv_lhs => unfold popcountAux68
      conv_rhs => unfold popcountAux68
      simp only [hn0, ↓reduceIte]
      rw [ih (n / 2) (by omega)]

private theorem popcountAux68_eq_of_le :
    ∀ f n, n ≤ f → popcountAux68 f n = popcount68 n := by
  intro f n hle
  obtain ⟨d, rfl⟩ : ∃ d, f = n + d := ⟨f - n, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega,
        popcountAux68_succ_of_le (n + d) n (by omega), ih (by omega)]

private theorem popcount68_zero : popcount68 0 = 0 := rfl

private theorem popcount68_eq (n : ℕ) : popcount68 n = n % 2 + popcount68 (n / 2) := by
  by_cases h : n = 0
  · subst h; rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show popcountAux68 (m + 1) (m + 1) = (m + 1) % 2 + popcount68 ((m + 1) / 2)
    simp only [popcountAux68, show m + 1 ≠ 0 by omega, ↓reduceIte]
    rw [popcountAux68_eq_of_le m ((m + 1) / 2) (by omega)]

private theorem popcount68_two_mul (n : ℕ) : popcount68 (2 * n) = popcount68 n := by
  rw [popcount68_eq]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hmod, hdiv, zero_add]

private theorem popcount68_two_mul_add_one (n : ℕ) :
    popcount68 (2 * n + 1) = 1 + popcount68 n := by
  rw [popcount68_eq]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]

private theorem popcount68_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ popcount68 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [popcount68_eq]
    by_cases hmod : n % 2 = 1
    · omega
    · have hdiv : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have := ih (n / 2) hlt hdiv
      omega

private theorem popcount68_eq_zero_iff {n : ℕ} : popcount68 n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hne
    have := popcount68_pos_of_pos (n := n) (by omega)
    omega
  · rintro rfl; exact popcount68_zero

private theorem popcount68_eq_one_of_odd {n : ℕ} (hodd : n % 2 = 1) (h1 : popcount68 n = 1) :
    n = 1 := by
  rw [popcount68_eq, hodd] at h1
  have hz : popcount68 (n / 2) = 0 := by omega
  have hd0 : n / 2 = 0 := popcount68_eq_zero_iff.mp hz
  omega

private theorem popcount68_eq_two_of_odd {n : ℕ} (hodd : n % 2 = 1) (h2 : popcount68 n = 2) :
    ∃ r, 1 ≤ r ∧ n = 2 ^ r + 1 := by
  have hpow : ∀ m, popcount68 m = 1 → ∃ k, m = 2 ^ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1
      by_cases hm0 : m = 0
      · subst hm0; rw [popcount68_zero] at hm1; omega
      · by_cases hm_odd : m % 2 = 1
        · exact ⟨0, by rw [pow_zero]; exact popcount68_eq_one_of_odd hm_odd hm1⟩
        · rw [popcount68_eq] at hm1
          have hm_even : m % 2 = 0 := by omega
          rw [hm_even, zero_add] at hm1
          rcases ih (m / 2) (by omega) hm1 with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [pow_succ]; omega
  rw [popcount68_eq, hodd] at h2
  have hdiv1 : popcount68 (n / 2) = 1 := by omega
  rcases hpow (n / 2) hdiv1 with ⟨k, hk⟩
  refine ⟨k + 1, by omega, ?_⟩
  rw [pow_succ]; omega

private theorem popcount68_two_pow_mul (k m : ℕ) : popcount68 (2 ^ k * m) = popcount68 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring, popcount68_two_mul, ih]

private theorem popcount68_two_pow_mul_add_one {b N : ℕ} (hb : 1 ≤ b) :
    popcount68 (2 ^ b * N + 1) = 1 + popcount68 N := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ, show 2 ^ b' * 2 * N + 1 = 2 * (2 ^ b' * N) + 1 by ring,
      popcount68_two_mul_add_one, popcount68_two_pow_mul]

private theorem popcount68_two_pow_mul_add_mersenne :
    ∀ b k m, b ≤ k → popcount68 (2 ^ k * m + (2 ^ b - 1)) = popcount68 m + b := by
  intro b
  induction b with
  | zero =>
    intro k m _
    simp [popcount68_two_pow_mul]
  | succ b ih =>
    intro k m hbk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have hrewrite : 2 ^ (k' + 1) * m + (2 ^ (b + 1) - 1) =
        2 * (2 ^ k' * m + (2 ^ b - 1)) + 1 := by
      have h1 : 2 ^ (k' + 1) * m = 2 * (2 ^ k' * m) := by rw [pow_succ]; ring
      have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
      omega
    rw [hrewrite, popcount68_two_mul_add_one, ih k' m (by omega)]
    omega

private theorem popcount68_two_pow_mul_sub_mersenne {b k m : ℕ}
    (hb : 1 ≤ b) (hbk : b ≤ k) (hm_odd : m % 2 = 1) :
    popcount68 (2 ^ k * m - (2 ^ b - 1)) = popcount68 m + (k - b) := by
  set r := k - b
  set m' := m / 2
  have hm_eq : m = 2 * m' + 1 := by omega
  have hpop_m : popcount68 m = 1 + popcount68 m' := by
    rw [hm_eq, popcount68_two_mul_add_one]
  have hk_eq : k = b + r := by omega
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have halg : 2 ^ k * m - (2 ^ b - 1) =
      2 ^ b * (2 ^ (r + 1) * m' + (2 ^ r - 1)) + 1 := by
    have h1 : 2 ^ k * m = 2 ^ b * (2 ^ (r + 1) * m' + 2 ^ r) := by
      rw [hk_eq, hm_eq, pow_add, pow_succ]; ring
    have h2 : 2 ^ b * (2 ^ (r + 1) * m' + 2 ^ r) =
        2 ^ b * (2 ^ (r + 1) * m' + (2 ^ r - 1)) + 2 ^ b := by
      have : 2 ^ (r + 1) * m' + 2 ^ r = (2 ^ (r + 1) * m' + (2 ^ r - 1)) + 1 := by omega
      rw [this]; ring
    rw [h1, h2]; omega
  rw [halg, popcount68_two_pow_mul_add_one hb,
      popcount68_two_pow_mul_add_mersenne r (r + 1) m' (by omega), hpop_m]
  omega

private theorem popcount68_add_le : ∀ u v, popcount68 (u + v) ≤ popcount68 u + popcount68 v := by
  have hmain : ∀ s u v, u + v = s → popcount68 (u + v) ≤ popcount68 u + popcount68 v := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro u v huv
      by_cases hu0 : u = 0
      · subst hu0; simp [popcount68_zero]
      · by_cases hv0 : v = 0
        · subst hv0; simp [popcount68_zero]
        · rw [popcount68_eq (u + v), popcount68_eq u, popcount68_eq v]
          by_cases hboth : u % 2 = 1 ∧ v % 2 = 1
          · have hmod : (u + v) % 2 = 0 := by omega
            have hdiv : (u + v) / 2 = (u / 2 + v / 2) + 1 := by omega
            rw [hmod, zero_add, hdiv]
            have h1 := ih ((u / 2 + v / 2) + 1) (by omega) (u / 2 + v / 2) 1 rfl
            have h2 := ih (u / 2 + v / 2) (by omega) (u / 2) (v / 2) rfl
            have hpop1 : popcount68 1 = 1 := by decide
            omega
          · have hmod : (u + v) % 2 = u % 2 + v % 2 := by omega
            have hdiv : (u + v) / 2 = u / 2 + v / 2 := by omega
            rw [hmod, hdiv]
            have h2 := ih (u / 2 + v / 2) (by omega) (u / 2) (v / 2) rfl
            omega
  intro u v
  exact hmain (u + v) u v rfl

private theorem popcount68_mul_le : ∀ u v, popcount68 (u * v) ≤ popcount68 u * popcount68 v := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v
    by_cases hu0 : u = 0
    · subst hu0; simp [popcount68_zero]
    · rw [popcount68_eq u]
      by_cases hodd : u % 2 = 1
      · have heq : u * v = 2 * ((u / 2) * v) + v := by
          have hu : u = 2 * (u / 2) + 1 := by omega
          calc u * v = (2 * (u / 2) + 1) * v := by rw [← hu]
            _ = 2 * ((u / 2) * v) + v := by ring
        rw [heq, hodd]
        have h1 := popcount68_add_le (2 * ((u / 2) * v)) v
        rw [popcount68_two_mul] at h1
        have h2 := ih (u / 2) (by omega) v
        have hdist : (1 + popcount68 (u / 2)) * popcount68 v =
            popcount68 v + popcount68 (u / 2) * popcount68 v := by ring
        omega
      · have heven : u % 2 = 0 := by omega
        have heq : u * v = 2 * ((u / 2) * v) := by
          have hu : u = 2 * (u / 2) := by omega
          calc u * v = (2 * (u / 2)) * v := by rw [← hu]
            _ = 2 * ((u / 2) * v) := by ring
        rw [heq, heven, zero_add, popcount68_two_mul]
        exact ih (u / 2) (by omega) v

private theorem popcount68_add_disjoint_lt {k m c : ℕ} (hc : c < 2 ^ k) :
    popcount68 (2 ^ k * m + c) = popcount68 m + popcount68 c := by
  induction k generalizing c with
  | zero =>
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0; simp [popcount68_zero]
  | succ k ih =>
    have hdiv_lt : c / 2 < 2 ^ k := by rw [pow_succ] at hc; omega
    have hrewrite : 2 ^ (k + 1) * m + c = 2 * (2 ^ k * m + c / 2) + c % 2 := by
      have h1 : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ]; ring
      omega
    rw [hrewrite, popcount68_eq (2 * (2 ^ k * m + c / 2) + c % 2), popcount68_eq c]
    have hmod : (2 * (2 ^ k * m + c / 2) + c % 2) % 2 = c % 2 := by omega
    have hdiv : (2 * (2 ^ k * m + c / 2) + c % 2) / 2 = 2 ^ k * m + c / 2 := by omega
    rw [hmod, hdiv, ih hdiv_lt]
    omega

private theorem popcount68_three_mul_two_pow_add_one {r : ℕ} (hr : 2 ≤ r) :
    popcount68 (3 * (2 ^ r + 1)) = 4 := by
  have h1 : 3 * (2 ^ r + 1) = 2 ^ r * 3 + 3 := by ring
  have hlt : 3 < 2 ^ r := by
    calc 3 < 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  rw [h1, popcount68_add_disjoint_lt hlt]
  decide

private theorem popcount68_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    popcount68 (2 ^ k + 1) = 2 := by
  have h := popcount68_two_pow_mul_add_one (b := k) (N := 1) hk
  rw [mul_one] at h
  rw [h]; decide

/-- Bitwise-complement popcount identity: `∀ b x, x < 2 ^ b → popcount68 (2 ^ b - 1 - x) + popcount68 x = b`. -/
private theorem popcount68_complement_68 :
    ∀ b x, x < 2 ^ b → popcount68 (2 ^ b - 1 - x) + popcount68 x = b := by
  intro b
  induction b with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; decide
  | succ b ih =>
    intro x hx
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have hdiv_lt : x / 2 < 2 ^ b := by rw [pow_succ] at hx; omega
    have hstep : 2 ^ (b + 1) - 1 - x = 2 * (2 ^ b - 1 - x / 2) + (1 - x % 2) := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
      omega
    rw [hstep, popcount68_eq (2 * (2 ^ b - 1 - x / 2) + (1 - x % 2)), popcount68_eq x]
    have hmod : (2 * (2 ^ b - 1 - x / 2) + (1 - x % 2)) % 2 = 1 - x % 2 := by omega
    have hdiv : (2 * (2 ^ b - 1 - x / 2) + (1 - x % 2)) / 2 = 2 ^ b - 1 - x / 2 := by omega
    rw [hmod, hdiv]
    have hrec := ih (x / 2) hdiv_lt
    omega

/-- `[NF2B]` Exact Binary-Block Lemma (`∀` odd `c ≥ 1, ∀ b ≥ 1, c < 2^b → popcount68 (c * (2^b - 1)) = b`)! -/
private theorem popcount68_binary_block_exact_68 {c b : ℕ} (hc : 1 ≤ c) (hlt : c < 2 ^ b) :
    popcount68 (c * (2 ^ b - 1)) = b := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have halg : c * (2 ^ b - 1) = 2 ^ b * (c - 1) + (2 ^ b - 1 - (c - 1)) := by
    have h1 : c * 2 ^ b = 2 ^ b * (c - 1) + 2 ^ b := by
      have hc1 : c = (c - 1) + 1 := by omega
      calc c * 2 ^ b = ((c - 1) + 1) * 2 ^ b := by rw [← hc1]
        _ = 2 ^ b * (c - 1) + 2 ^ b := by ring
    rw [Nat.mul_sub_left_distrib, mul_one, h1]
    omega
  rw [halg, popcount68_add_disjoint_lt (by omega), add_comm]
  exact popcount68_complement_68 b (c - 1) (by omega)

/-- Pure-`ℕ` Kummer Binary Carry-Propagation Inequality (`∀ k X Y M, X + Y + 1 = 2^k * M →
popcount68 M + k ≤ popcount68 X + popcount68 Y + 1`). -/
private theorem kummer_carry_prop_68 :
    ∀ k X Y M, X + Y + 1 = 2 ^ k * M →
      popcount68 M + k ≤ popcount68 X + popcount68 Y + 1 := by
  intro k
  induction k with
  | zero =>
    intro X Y M h
    simp only [pow_zero, one_mul] at h
    rw [← h]
    have h1 := popcount68_add_le (X + Y) 1
    have h2 := popcount68_add_le X Y
    have h3 : popcount68 1 = 1 := by decide
    omega
  | succ k ih =>
    intro X Y M h
    have h2eq : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by rw [pow_succ]; ring
    have hpar : X % 2 + Y % 2 = 1 := by omega
    have hdiv : X / 2 + Y / 2 + 1 = 2 ^ k * M := by omega
    have hrec := ih (X / 2) (Y / 2) M hdiv
    rw [popcount68_eq X, popcount68_eq Y]
    omega

/-! ## §1. Flagship Public Theorem 1: Exact Binary Popcount Conservation & `+1 / -1` Sign Duality -/

/-- **Flagship Theorem 1 (`[NE2B]` Exact Pure-`ℕ` Binary Popcount Conservation & Sign Duality!)**:
1. **EXACT `q x + 1` Wave & Cycle Conservation (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
   - Wave-by-wave: `∀ j < m, popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + a ((j + 1) % m)`;
   - Global cycle sum: `∑_{j=0}^{m-1} popcount68 (q ^ a j * t j) = ∑_{j=0}^{m-1} popcount68 (t j) + K`;
   - Submultiplicative & `t_j = 1` jump cap: `popcount68 (t nxt) + a nxt ≤ popcount68 (q ^ a j) * popcount68 (t j)`
     and `t j = 1 → a nxt ≤ popcount68 (q ^ a j) - 1`.
2. **EXACT `q x - 1` Sign-Dual Wave & Cycle Conservation (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
   - Wave-by-wave: `∀ j < m, popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + (d j - 1)`;
   - Global cycle sum: `∑_{j=0}^{m-1} popcount68 (q ^ a j * t j) = ∑_{j=0}^{m-1} popcount68 (t j) + B`;
   - Submultiplicative & `t_j = 1` jump cap: `popcount68 (t nxt) + (d j - 1) ≤ popcount68 (q ^ a j) * popcount68 (t j)`
     and `t j = 1 → d j - 1 ≤ popcount68 (q ^ a j) - 1`.
3. **General Odd-`c ≥ 1` (`q x + c`) Disjoint-Carry Popcount Monotonicity**:
   whenever `c < 2 ^ (d j - 1 + a ((j + 1) % m))`, `popcount68 (t ((j + 1) % m)) ≤ popcount68 (q ^ a j * t j)`! -/
theorem universal_exact_binary_popcount_conservation_and_sign_duality :
    -- (1) Exact qx + 1 wave & global cycle popcount conservation (+ K!)
    (∀ q m : ℕ, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i + 1) / 2 ^ a i
      (∀ j < m,
        popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) ∧
        popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) ≤ popcount68 (q ^ a j) * popcount68 (t j) ∧
        (t j = 1 → a ((j + 1) % m) ≤ popcount68 (q ^ a j) - 1)) ∧
      sumPref68 (fun j => popcount68 (q ^ a j * t j)) m =
        sumPref68 (fun j => popcount68 (t j)) m + sumPref68 a m) ∧
    -- (2) Exact qx - 1 sign-dual wave & global cycle popcount conservation (+ B!)
    (∀ q m : ℕ, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitMinus68 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i - 1) / 2 ^ a i
      (∀ j < m,
        popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + (d j - 1) ∧
        popcount68 (t ((j + 1) % m)) + (d j - 1) ≤ popcount68 (q ^ a j) * popcount68 (t j) ∧
        (t j = 1 → d j - 1 ≤ popcount68 (q ^ a j) - 1)) ∧
      sumPref68 (fun j => popcount68 (q ^ a j * t j)) m =
        sumPref68 (fun j => popcount68 (t j)) m + sumPref68 (fun j => d j - 1) m) ∧
    -- (3) [NF2B] Exact Binary-Block & General odd-c >= 1 (q x + c) Kummer carry popcount law
    ((∀ c b, 1 ≤ c → c < 2 ^ b → popcount68 (c * (2 ^ b - 1)) = b) ∧
     (∀ q c m : ℕ, 3 ≤ q → q % 2 = 1 → 1 ≤ c → c % 2 = 1 → 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 q c m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      ∀ j < m,
        popcount68 (t ((j + 1) % m)) + (d j - 1) + a ((j + 1) % m) ≤
          popcount68 (q ^ a j * t j) + popcount68 (c * (2 ^ (d j - 1) - 1)) ∧
        (c < 2 ^ (d j - 1) → popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) ≤ popcount68 (q ^ a j * t j)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): q x + 1
    intro q m hq hq_odd hm x a d hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i + 1) / 2 ^ a i
    have hwave : ∀ j < m,
        popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) := by
      intro j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hdj := hd2 j hj
      have hstep := reduced_step_plus_68 hq hm hC hj
      dsimp only at hstep
      rw [mul_one] at hstep
      have htn_odd : t ((j + 1) % m) % 2 = 1 :=
        universal_t_plus_odd_68 hq hq_odd (by decide) hm hC hd2 hnxt
      have hqt_eq : q ^ a j * t j =
          2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) - (2 ^ (d j - 1) - 1) :=
        (Nat.sub_eq_of_eq_add hstep).symm
      rw [hqt_eq, popcount68_two_pow_mul_sub_mersenne (by omega) (by omega) htn_odd]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · intro j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hw := hwave j hj
      have hmul : popcount68 (q ^ a j * t j) ≤ popcount68 (q ^ a j) * popcount68 (t j) :=
        popcount68_mul_le _ _
      refine ⟨hw, ?_, ?_⟩
      · change popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) ≤ popcount68 (q ^ a j) * popcount68 (t j)
        omega
      · intro ht1
        change t j = 1 at ht1
        rw [ht1, mul_one] at hw
        have htn_pos : 1 ≤ t ((j + 1) % m) := t_plus_pos_68 hq (by omega) hC hnxt
        have hpop_pos : 1 ≤ popcount68 (t ((j + 1) % m)) := popcount68_pos_of_pos htn_pos
        omega
    · calc sumPref68 (fun j => popcount68 (q ^ a j * t j)) m
          = sumPref68 (fun j => popcount68 (t ((j + 1) % m)) + a ((j + 1) % m)) m :=
            sumPref68_congr m hwave
        _ = sumPref68 (fun j => popcount68 (t ((j + 1) % m))) m +
            sumPref68 (fun j => a ((j + 1) % m)) m := sumPref68_add _ _ m
        _ = sumPref68 (fun j => popcount68 (t j)) m + sumPref68 a m := by
            rw [sumPref68_shift_mod (fun j => popcount68 (t j)) hm, sumPref68_shift_mod a hm]
  · -- Part (2): q x - 1 sign-dual
    intro q m hq hq_odd hm x a d hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i - 1) / 2 ^ a i
    have hwave : ∀ j < m,
        popcount68 (q ^ a j * t j) = popcount68 (t ((j + 1) % m)) + (d j - 1) := by
      intro j hj
      have hstep := reduced_step_minus_68 hq hm hC hj
      dsimp only at hstep
      rw [mul_one] at hstep
      rw [← hstep]
      exact popcount68_two_pow_mul_add_mersenne (d j - 1) (d j - 1 + a ((j + 1) % m))
        (t ((j + 1) % m)) (by omega)
    refine ⟨?_, ?_⟩
    · intro j hj
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hw := hwave j hj
      have hmul : popcount68 (q ^ a j * t j) ≤ popcount68 (q ^ a j) * popcount68 (t j) :=
        popcount68_mul_le _ _
      refine ⟨hw, ?_, ?_⟩
      · change popcount68 (t ((j + 1) % m)) + (d j - 1) ≤ popcount68 (q ^ a j) * popcount68 (t j)
        omega
      · intro ht1
        change t j = 1 at ht1
        rw [ht1, mul_one] at hw
        have htn_odd : t ((j + 1) % m) % 2 = 1 :=
          universal_t_minus_odd_68 hq hq_odd (by decide) hm hC hd2 hnxt
        have htn_pos : 1 ≤ t ((j + 1) % m) := by omega
        have hpop_pos : 1 ≤ popcount68 (t ((j + 1) % m)) := popcount68_pos_of_pos htn_pos
        omega
    · calc sumPref68 (fun j => popcount68 (q ^ a j * t j)) m
          = sumPref68 (fun j => popcount68 (t ((j + 1) % m)) + (d j - 1)) m :=
            sumPref68_congr m hwave
        _ = sumPref68 (fun j => popcount68 (t ((j + 1) % m))) m +
            sumPref68 (fun j => d j - 1) m := sumPref68_add _ _ m
        _ = sumPref68 (fun j => popcount68 (t j)) m + sumPref68 (fun j => d j - 1) m := by
            rw [sumPref68_shift_mod (fun j => popcount68 (t j)) hm]
  · -- Part (3): [NF2B] Exact Binary-Block & General odd-c >= 1 Kummer carry popcount law
    refine ⟨fun c b hc hlt => popcount68_binary_block_exact_68 hc hlt, ?_⟩
    intro q c m hq hq_odd hc hc_odd hm x a d hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    intro j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hpar_n := hC.1 ((j + 1) % m) hnxt
    have hdj := hd2 j hj
    have hstep := reduced_step_plus_68 hq hm hC hj
    dsimp only at hstep
    set X := q ^ a j * t j
    set Y := c * (2 ^ (d j - 1) - 1)
    have hX_odd : X % 2 = 1 := by
      have ht_odd : t j % 2 = 1 := universal_t_plus_odd_68 hq hq_odd hc_odd hm hC hd2 hj
      rw [Nat.mul_mod, pow_odd_mod_two_68 hq_odd (a j), ht_odd]
    have hY_odd : Y % 2 = 1 := by
      have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_68 (by omega)
      have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hmb_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, hc_odd, hmb_odd]
    have hXY : X + Y = 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := by
      rw [hstep]; ring
    have hdiv_eq : X / 2 + Y / 2 + 1 =
        2 ^ (d j - 1 + a ((j + 1) % m) - 1) * t ((j + 1) % m) := by
      have hpow : 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) =
          2 * (2 ^ (d j - 1 + a ((j + 1) % m) - 1) * t ((j + 1) % m)) := by
        conv_lhs => rw [show d j - 1 + a ((j + 1) % m) = (d j - 1 + a ((j + 1) % m) - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega
    have hkum := kummer_carry_prop_68 (d j - 1 + a ((j + 1) % m) - 1) (X / 2) (Y / 2)
      (t ((j + 1) % m)) hdiv_eq
    have hpopX : popcount68 X = 1 + popcount68 (X / 2) := by rw [popcount68_eq X, hX_odd]
    have hpopY : popcount68 Y = 1 + popcount68 (Y / 2) := by rw [popcount68_eq Y, hY_odd]
    have hgen : popcount68 (t ((j + 1) % m)) + (d j - 1) + a ((j + 1) % m) ≤
        popcount68 X + popcount68 Y := by omega
    refine ⟨hgen, ?_⟩
    intro hclt
    have hblk : popcount68 Y = d j - 1 := popcount68_binary_block_exact_68 hc hclt
    change popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) ≤ popcount68 X
    omega

/-! ## §2. Private Helper & Flagship Public Theorem 2: Global Binary-Popcount Cycle Exclusions (`3x + 1`) -/

private theorem trivial_orbit_collapse_68 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus68 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j0 : ℕ} (hj0 : j0 < m) (hx0 : x j0 = 1) :
    ∀ k < m, x k = 1 ∧ a k = 1 ∧ d k = 2 := by
  have hstep1 : ∀ j < m, x j = 1 → x ((j + 1) % m) = 1 ∧ a j = 1 ∧ d j = 2 := by
    intro j hj hxj
    have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hpar := hC.1 j hj
    have hpar1 := hC.1 ((j + 1) % m) hj1
    have hdiv := hC.2.2 j hj
    rw [show 3 - 2 = 1 by decide, one_mul, hxj] at hdiv
    have h2le : 2 ^ a j ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have haj1 : a j = 1 := by
      by_contra hne
      have : 2 ^ 2 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ht1 : (x j + 1) / 2 ^ a j = 1 := by rw [hxj, haj1]; decide
    -- Instant 1-line popcount proof that t_{j+1} = 1 and a_{j+1} = 1!
    have hpop := (universal_exact_binary_popcount_conservation_and_sign_duality.1 3 m
      (by omega) (by decide) hm x a d hC hd2).1 j hj
    dsimp only at hpop
    rw [show 3 - 2 = 1 by decide] at hpop
    simp only [one_mul] at hpop
    have hw := hpop.1
    rw [ht1, haj1, pow_one, mul_one, show popcount68 3 = 2 by decide] at hw
    have htn_odd : ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) % 2 = 1 := by
      have h := universal_t_plus_odd_68 (q := 3) (c := 1) (by omega) (by decide) (by decide)
        hm hC hd2 hj1
      simpa [show 3 - 2 = 1 by decide] using h
    have htn_ge1 : 1 ≤ (x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m) := by
      have hp := t_plus_pos_68 (q := 3) (c := 1) (by omega) (by omega) hC hj1
      simpa [show 3 - 2 = 1 by decide] using hp
    have htn_pos : 1 ≤ popcount68 ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) :=
      popcount68_pos_of_pos htn_ge1
    have han1 : a ((j + 1) % m) = 1 := by omega
    have hpop1 : popcount68 ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) = 1 := by omega
    have htn1 : (x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m) = 1 :=
      popcount68_eq_one_of_odd htn_odd hpop1
    have hdiv1 := hC.2.2 ((j + 1) % m) hj1
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv1
    have hmul1 : 2 ^ a ((j + 1) % m) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) =
        x ((j + 1) % m) + 1 := Nat.mul_div_cancel' hdiv1
    rw [htn1, han1] at hmul1
    have hxn1 : x ((j + 1) % m) = 1 := by omega
    have hred := reduced_step_plus_68 (by omega) hm hC hj
    dsimp only at hred
    rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one, ht1, htn1, haj1, han1] at hred
    have hdj := hd2 j hj
    have hdj2 : d j = 2 := by
      by_contra hne
      have h2ge : 2 ^ 3 ≤ 2 ^ (d j - 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : 2 ^ (d j - 1 + 1) = 2 * 2 ^ (d j - 1) := by rw [pow_succ]; ring
      omega
    exact ⟨hxn1, haj1, hdj2⟩
  have hreach : ∀ s, x ((j0 + s) % m) = 1 := by
    intro s
    induction s with
    | zero => simpa [Nat.mod_eq_of_lt hj0] using hx0
    | succ s ih =>
      have hcur : (j0 + s) % m < m := Nat.mod_lt _ (by omega)
      have hnext := (hstep1 _ hcur ih).1
      have hmod : ((j0 + s) % m + 1) % m = (j0 + (s + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [hmod] at hnext
      exact hnext
  intro k hk
  have hk_eq : (j0 + (k + m - j0)) % m = k := by
    rw [show j0 + (k + m - j0) = k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hxk : x k = 1 := by rw [← hk_eq]; exact hreach (k + m - j0)
  have hres := hstep1 k hk hxk
  exact ⟨hxk, hres.2.1, hres.2.2⟩

/-- **Flagship Theorem 2 (Global Pure-`ℕ` Binary-Popcount Cycle Exclusions for `3x + 1`,
`∀ m ≥ 1`, ZERO Sieve, ZERO `ℝ`, ZERO `ZMod`!)**:
On **EVERY** nontrivial `3x + 1` `m`-wave circuit (`∃ k < m, x k ≠ 1`, `∀ j < m, 2 ≤ d j`):
1. **Universal `3 ≤ s_2(3 ^ a_j * t_j)` & `3 ≤ s_2(t_j) + a_j` Locks (`∀ j < m`)** and
   Global Sum Floor **`3 * m ≤ ∑_{j=0}^{m-1} s_2(t_j) + K`**!
2. **Infinite Jacobsthal-Family Wave Exclusion (`∀ j < m, ∀ k ≥ 1`)**:
   `3 ^ a_j * t_j ≠ 2 ^ k + 1` (killing ALL infinitely many `(a_j, t_j)` with `3^{a_j} t_j = 2^k + 1`,
   including EVERY `a_j = 1, t_j = (2^{2r+1} + 1) / 3`!)!
3. **Unconditional `a_j = 1 ⇒ 5 ≤ t_j` Popcount Theorem (`∀ j < m`, ALL `b_j ≥ 1`!)**!
4. **Adjacent Weight-`≤ 2` Exclusion (`∀ j < m`)**:
   `¬ (a_j = 1 ∧ a_{j+1} = 1 ∧ s_2(t_j) ≤ 2 ∧ s_2(t_{j+1}) ≤ 2)`!
5. **Global ALL-`m` `1`-Up `5/2` Average Hamming-Weight Floor & Weight-`≤ 2` Circuit Kill (`∀ m ≥ 1`)**:
   if `∀ j < m, a_j = 1`, then:
   - `∀ j < m, 2 ≤ s_2(t_j) ∧ 5 ≤ s_2(t_j) + s_2(t_{j+1})`,
   - **`5 * m ≤ 2 * ∑_{j=0}^{m-1} s_2(t_j)`** (strictly ruling out `∀ j < m, s_2(t_j) ≤ 2` for ALL `m ≥ 1`!),
   - and `m = 1 → 3 ≤ s_2(t_0)` (`7 ≤ t_0`)! -/
theorem universal_three_x_plus_one_binary_popcount_cycle_exclusions :
    ∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 3 1 m x a d → (∀ j < m, 2 ≤ d j) → (∃ k < m, x k ≠ 1) →
      let t := fun i => (x i + 1) / 2 ^ a i
      -- (1) Universal 3 <= s_2(3^a_j * t_j), 3 <= s_2(t_j) + a_j, & global 3*m <= sum s_2(t_j) + K
      ((∀ j < m, 3 ≤ popcount68 (3 ^ a j * t j) ∧ 3 ≤ popcount68 (t j) + a j) ∧
       3 * m ≤ sumPref68 (fun j => popcount68 (t j)) m + sumPref68 a m) ∧
      -- (2) Infinite Jacobsthal-family wave exclusion: 3^a_j * t_j != 2^k + 1
      (∀ j < m, ∀ k, 1 ≤ k → 3 ^ a j * t j ≠ 2 ^ k + 1) ∧
      -- (3) Unconditional a_j = 1 => 5 <= t_j (ALL b_j >= 1!)
      (∀ j < m, a j = 1 → 5 ≤ t j) ∧
      -- (4) Adjacent weight <= 2 exclusion on a_j = a_{j+1} = 1
      (∀ j < m, ¬ (a j = 1 ∧ a ((j + 1) % m) = 1 ∧
        popcount68 (t j) ≤ 2 ∧ popcount68 (t ((j + 1) % m)) ≤ 2)) ∧
      -- (5) Global ALL-m 1-up 5/2 average Hamming-weight floor & weight <= 2 kill
      ((∀ j < m, a j = 1) →
        (∀ j < m, 2 ≤ popcount68 (t j) ∧ 5 ≤ popcount68 (t j) + popcount68 (t ((j + 1) % m))) ∧
        5 * m ≤ 2 * sumPref68 (fun j => popcount68 (t j)) m ∧
        ¬ (∀ j < m, popcount68 (t j) ≤ 2) ∧
        (m = 1 → 3 ≤ popcount68 (t 0) ∧ 7 ≤ t 0)) := by
  intro m hm x a d hC hd2 hnt
  dsimp only
  set t := fun i => (x i + 1) / 2 ^ a i
  have hcons := universal_exact_binary_popcount_conservation_and_sign_duality.1 3 m
    (by omega) (by decide) hm x a d hC hd2
  dsimp only at hcons
  rw [show 3 - 2 = 1 by decide] at hcons
  simp only [one_mul] at hcons
  have ht_odd : ∀ j < m, t j % 2 = 1 := by
    intro j hj
    have h := universal_t_plus_odd_68 (q := 3) (c := 1) (by omega) (by decide) (by decide) hm hC hd2 hj
    simpa [show 3 - 2 = 1 by decide, t] using h
  have hge3_at : ∀ j < m, 3 ≤ popcount68 (t j) + a j := by
    intro j hj
    have hpar := hC.1 j hj
    have hodd := ht_odd j hj
    have hpop_pos : 1 ≤ popcount68 (t j) := popcount68_pos_of_pos (by omega)
    by_contra hlt
    have ha1 : a j = 1 := by omega
    have hpop1 : popcount68 (t j) = 1 := by omega
    have ht1 : t j = 1 := popcount68_eq_one_of_odd hodd hpop1
    have hdiv := hC.2.2 j hj
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
    rw [ha1, ht1] at hmul
    have hxj1 : x j = 1 := by omega
    rcases hnt with ⟨k, hk, hxk⟩
    exact hxk (trivial_orbit_collapse_68 hm hC hd2 hj hxj1 k hk).1
  have hge3_prod : ∀ j < m, 3 ≤ popcount68 (3 ^ a j * t j) := by
    intro j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hw := (hcons.1 j hj).1
    have h3n := hge3_at ((j + 1) % m) hnxt
    change popcount68 (3 ^ a j * t j) = popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) at hw
    omega
  have hsum3 : 3 * m ≤ sumPref68 (fun j => popcount68 (t j)) m + sumPref68 a m := by
    rw [← sumPref68_const 3 m, ← sumPref68_add]
    exact sumPref68_le_of_pointwise m hge3_at
  have hjac : ∀ j < m, ∀ k, 1 ≤ k → 3 ^ a j * t j ≠ 2 ^ k + 1 := by
    intro j hj k hk heq
    have h3 := hge3_prod j hj
    rw [heq, popcount68_two_pow_add_one hk] at h3
    omega
  have ha1_t5 : ∀ j < m, a j = 1 → 5 ≤ t j := by
    intro j hj ha1
    have hodd := ht_odd j hj
    have h3 := hge3_prod j hj
    rw [ha1, pow_one] at h3
    have hne1 : t j ≠ 1 := by
      intro h1; rw [h1] at h3
      have : popcount68 (3 * 1) = 2 := by decide
      omega
    have hne3 : t j ≠ 3 := by
      intro h3v; rw [h3v] at h3
      have : popcount68 (3 * 3) = 2 := by decide
      omega
    omega
  have hadj : ∀ j < m, ¬ (a j = 1 ∧ a ((j + 1) % m) = 1 ∧
      popcount68 (t j) ≤ 2 ∧ popcount68 (t ((j + 1) % m)) ≤ 2) := by
    intro j hj ⟨haj1, han1, hpj, hpn⟩
    have hodd := ht_odd j hj
    have ht5 := ha1_t5 j hj haj1
    have hpj_pos : 1 ≤ popcount68 (t j) := popcount68_pos_of_pos (by omega)
    have hpj_ne1 : popcount68 (t j) ≠ 1 := by
      intro h1
      have := popcount68_eq_one_of_odd hodd h1
      omega
    have hpj2 : popcount68 (t j) = 2 := by omega
    rcases popcount68_eq_two_of_odd hodd hpj2 with ⟨r, hr1, htr⟩
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr_eq : r = 1 := by omega
      rw [hr_eq] at htr; omega
    have hpop4 : popcount68 (3 * t j) = 4 := by
      rw [htr]; exact popcount68_three_mul_two_pow_add_one hr2
    have hw := (hcons.1 j hj).1
    change popcount68 (3 ^ a j * t j) = popcount68 (t ((j + 1) % m)) + a ((j + 1) % m) at hw
    rw [haj1, pow_one, han1, hpop4] at hw
    omega
  refine ⟨⟨fun j hj => ⟨hge3_prod j hj, hge3_at j hj⟩, hsum3⟩, hjac, ha1_t5, hadj, ?_⟩
  intro hall1
  have hpairs : ∀ j < m, 2 ≤ popcount68 (t j) ∧ 5 ≤ popcount68 (t j) + popcount68 (t ((j + 1) % m)) := by
    intro j hj
    have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have h1j := hall1 j hj
    have h1n := hall1 ((j + 1) % m) hnxt
    have h3j := hge3_at j hj
    have h3n := hge3_at ((j + 1) % m) hnxt
    have h2j : 2 ≤ popcount68 (t j) := by omega
    have h2n : 2 ≤ popcount68 (t ((j + 1) % m)) := by omega
    have hno := hadj j hj
    refine ⟨h2j, ?_⟩
    by_contra hlt
    exact hno ⟨h1j, h1n, by omega, by omega⟩
  have h5m : 5 * m ≤ 2 * sumPref68 (fun j => popcount68 (t j)) m := by
    have hle := sumPref68_le_of_pointwise m (fun j hj => (hpairs j hj).2)
    rw [sumPref68_const, sumPref68_add, sumPref68_shift_mod (fun j => popcount68 (t j)) hm] at hle
    omega
  have hno_all2 : ¬ (∀ j < m, popcount68 (t j) ≤ 2) := by
    intro hle2
    have hsum_le : sumPref68 (fun j => popcount68 (t j)) m ≤ 2 * m := by
      rw [← sumPref68_const 2 m]
      exact sumPref68_le_of_pointwise m hle2
    omega
  refine ⟨hpairs, h5m, hno_all2, ?_⟩
  intro hm1
  subst hm1
  have h5 : 5 ≤ 2 * popcount68 (t 0) := by
    simp only [sumPref68, zero_add] at h5m; omega
  have hp3 : 3 ≤ popcount68 (t 0) := by omega
  have ht5 := ha1_t5 0 (by omega) (hall1 0 (by omega))
  have hodd0 := ht_odd 0 (by omega)
  have hne5 : t 0 ≠ 5 := by
    intro h5v; rw [h5v] at hp3
    have : popcount68 5 = 2 := by decide
    omega
  refine ⟨hp3, ?_⟩
  change 7 ≤ t 0
  revert ht5 hodd0 hne5
  generalize t 0 = tv
  intros; omega

/-! ## §2b. `[NF2B + NG2B]` Unconditional All-`A` `1`-Wave Mersenne-Peak LTE & Non-Overlap Separation -/

private theorem two_pow_dvd_of_odd_mul_dvd_68 {w n : ℕ} (hw : w % 2 = 1) :
    ∀ e, 2 ^ e ∣ w * n → 2 ^ e ∣ n := by
  intro e
  induction e generalizing n with
  | zero => intro _; simp
  | succ e ih =>
    intro hdvd
    have heven : (w * n) % 2 = 0 := by
      rcases hdvd with ⟨u, hu⟩
      rw [hu, pow_succ, show 2 ^ e * 2 * u = 2 * (2 ^ e * u) by ring]; omega
    have hn_even : n % 2 = 0 := by
      rw [Nat.mul_mod, hw, one_mul, Nat.mod_mod] at heven
      exact heven
    have hsub : 2 ^ e ∣ w * (n / 2) := by
      rcases hdvd with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      have h2eq : 2 * (w * (n / 2)) = 2 * (2 ^ e * u) := by
        calc 2 * (w * (n / 2)) = w * (2 * (n / 2)) := by ring
          _ = w * n := by rw [← hn2]
          _ = 2 ^ (e + 1) * u := hu
          _ = 2 * (2 ^ e * u) := by rw [pow_succ]; ring
      omega
    rcases ih hsub with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have hn2 : n = 2 * (n / 2) := by omega
    calc n = 2 * (n / 2) := hn2
      _ = 2 * (2 ^ e * v) := by rw [hv]
      _ = 2 ^ (e + 1) * v := by rw [pow_succ]; ring

private theorem nine_pow_mod_sixteen_odd_68 :
    ∀ k, k % 2 = 1 → 9 ^ k % 16 = 9 := by
  have h81 : ∀ t, (9 ^ 2) ^ t % 16 = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  intro k hk
  have hk_eq : k = 2 * (k / 2) + 1 := by omega
  rw [hk_eq, pow_add, pow_mul, pow_one, Nat.mul_mod, h81, one_mul]

private theorem nine_pow_mod_four_68 : ∀ k, 9 ^ k % 4 = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Pure-`ℕ` `2`-adic LTE upper bound: `∀ k ≥ 1, ∀ e, 2 ^ e ∣ (3 ^ (2 * k) - 1) → 2 ^ e ≤ 8 * k`. -/
private theorem two_adic_lte_three_pow_even_68 :
    ∀ k, 1 ≤ k → ∀ e, 2 ^ e ∣ (3 ^ (2 * k) - 1) → 2 ^ e ≤ 8 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk e hdvd
    by_cases hk_odd : k % 2 = 1
    · have h9 : 3 ^ (2 * k) % 16 = 9 := by
        rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
        exact nine_pow_mod_sixteen_odd_68 k hk_odd
      have h3ge : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      have hne16 : (3 ^ (2 * k) - 1) % 16 = 8 := by omega
      have he_le3 : e ≤ 3 := by
        by_contra hgt
        have h16dvd : 16 ∣ 3 ^ (2 * k) - 1 := by
          rcases hdvd with ⟨u, hu⟩
          refine ⟨2 ^ (e - 4) * u, ?_⟩
          have : 2 ^ e = 16 * 2 ^ (e - 4) := by
            conv_lhs => rw [show e = 4 + (e - 4) by omega]
            rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
          rw [hu, this]; ring
        have h0 : (3 ^ (2 * k) - 1) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16dvd
        omega
      have h2le8 : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) he_le3
      omega
    · have hk_even : k % 2 = 0 := by omega
      set k' := k / 2
      have hk_eq : k = 2 * k' := by omega
      have hk'_pos : 1 ≤ k' := by omega
      by_cases he0 : e = 0
      · subst he0; simp; omega
      · have hfac : 3 ^ (2 * k) - 1 = (3 ^ (2 * k') + 1) * (3 ^ (2 * k') - 1) := by
          have h1 : 3 ^ (2 * k) = 3 ^ (2 * k') * 3 ^ (2 * k') := by
            rw [← pow_add]; congr 1; omega
          have hge1 : 1 ≤ 3 ^ (2 * k') := Nat.one_le_pow _ _ (by omega)
          rw [h1]
          zify [hge1, show 1 ≤ 3 ^ (2 * k') * 3 ^ (2 * k') by nlinarith]
          ring
        have h9mod4 : 3 ^ (2 * k') % 4 = 1 := by
          rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
          exact nine_pow_mod_four_68 k'
        set w := (3 ^ (2 * k') + 1) / 2
        have hw_eq : 3 ^ (2 * k') + 1 = 2 * w := by omega
        have hw_odd : w % 2 = 1 := by omega
        have hdvd_prev : 2 ^ (e - 1) ∣ 3 ^ (2 * k') - 1 := by
          have h1 : 2 ^ (e - 1) ∣ w * (3 ^ (2 * k') - 1) := by
            rcases hdvd with ⟨u, hu⟩
            refine ⟨u, ?_⟩
            have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
              conv_lhs => rw [show e = (e - 1) + 1 by omega]
              rw [pow_succ]; ring
            have heq2 : 2 * (w * (3 ^ (2 * k') - 1)) = 2 * (2 ^ (e - 1) * u) := by
              calc 2 * (w * (3 ^ (2 * k') - 1))
                  = (2 * w) * (3 ^ (2 * k') - 1) := by ring
                _ = (3 ^ (2 * k') + 1) * (3 ^ (2 * k') - 1) := by rw [← hw_eq]
                _ = 3 ^ (2 * k) - 1 := hfac.symm
                _ = 2 ^ e * u := hu
                _ = 2 * (2 ^ (e - 1) * u) := by rw [h2e]; ring
            omega
          exact two_pow_dvd_of_odd_mul_dvd_68 hw_odd (e - 1) h1
        have hrec := ih k' (by omega) hk'_pos (e - 1) hdvd_prev
        have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega]
          rw [pow_succ]; ring
        omega

private theorem four_mul_n_two_pow_lt_three_pow_68 :
    ∀ A, 10 ≤ A → 4 * A * 2 ^ A < 3 ^ A := by
  intro A hA
  induction A with
  | zero => omega
  | succ A ih =>
    by_cases h9 : A = 9
    · subst h9; decide
    · have ih' := ih (by omega)
      have h2s : 2 ^ (A + 1) = 2 * 2 ^ A := by rw [pow_succ]; ring
      have h3s : 3 ^ (A + 1) = 3 * 3 ^ A := by rw [pow_succ]; ring
      rw [h2s, h3s]
      have hlin : 4 * (A + 1) * (2 * 2 ^ A) ≤ 3 * (4 * A * 2 ^ A) := by
        have : 8 * (A + 1) ≤ 12 * A := by omega
        calc 4 * (A + 1) * (2 * 2 ^ A) = (8 * (A + 1)) * 2 ^ A := by ring
          _ ≤ (12 * A) * 2 ^ A := Nat.mul_le_mul_right _ this
          _ = 3 * (4 * A * 2 ^ A) := by ring
      omega

private theorem mul_eq_two_pow_left_68 :
    ∀ k u v, u * v = 2 ^ k → ∃ i, u = 2 ^ i := by
  intro k
  induction k with
  | zero =>
    intro u v h
    simp only [pow_zero] at h
    exact ⟨0, Nat.eq_one_of_mul_eq_one_right h⟩
  | succ k ih =>
    intro u v h
    by_cases hu_even : u % 2 = 0
    · have hsub : (u / 2) * v = 2 ^ k := by
        have hu2 : u = 2 * (u / 2) := by omega
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have : 2 * ((u / 2) * v) = 2 * 2 ^ k := by
          calc 2 * ((u / 2) * v) = (2 * (u / 2)) * v := by ring
            _ = u * v := by rw [← hu2]
            _ = 2 ^ (k + 1) := h
            _ = 2 * 2 ^ k := h2k
        omega
      rcases ih (u / 2) v hsub with ⟨i, hi⟩
      refine ⟨i + 1, ?_⟩
      rw [pow_succ]; omega
    · have hu_odd : u % 2 = 1 := by omega
      have hv_even : v % 2 = 0 := by
        have h0 : (u * v) % 2 = 0 := by rw [h, pow_succ]; omega
        rw [Nat.mul_mod, hu_odd, one_mul, Nat.mod_mod] at h0
        exact h0
      have hsub : u * (v / 2) = 2 ^ k := by
        have hv2 : v = 2 * (v / 2) := by omega
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have : 2 * (u * (v / 2)) = 2 * 2 ^ k := by
          calc 2 * (u * (v / 2)) = u * (2 * (v / 2)) := by ring
            _ = u * v := by rw [← hv2]
            _ = 2 ^ (k + 1) := h
            _ = 2 * 2 ^ k := h2k
        omega
      exact ih u (v / 2) hsub

private theorem popcount68_three_pow_ge_two_68 {A : ℕ} (hA : 1 ≤ A) :
    2 ≤ popcount68 (3 ^ A) := by
  have hodd : 3 ^ A % 2 = 1 := pow_odd_mod_two_68 (by decide) A
  have hpos : 1 ≤ popcount68 (3 ^ A) := popcount68_pos_of_pos (Nat.one_le_pow _ _ (by omega))
  by_contra hlt
  have h1 : popcount68 (3 ^ A) = 1 := by omega
  have heq1 : 3 ^ A = 1 := popcount68_eq_one_of_odd hodd h1
  have h3le : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hA
  omega

private theorem popcount68_three_pow_ge_three_68 {A : ℕ} (hA : 3 ≤ A) :
    3 ≤ popcount68 (3 ^ A) := by
  have h2 := popcount68_three_pow_ge_two_68 (by omega : 1 ≤ A)
  have hodd : 3 ^ A % 2 = 1 := pow_odd_mod_two_68 (by decide) A
  by_contra hlt
  have heq2 : popcount68 (3 ^ A) = 2 := by omega
  rcases popcount68_eq_two_of_odd hodd heq2 with ⟨k, hk1, h3eq⟩
  by_cases hA_odd : A % 2 = 1
  · have h3mod8 : 3 ^ A % 8 = 3 := by
      have h := pow_odd_mod_eight_68 (q := 3) (by decide) A
      have hne0 : A % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at h
      exact h
    have hk_eq1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have h2k4 : 2 ^ k % 4 = 0 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
          two_pow_mul_mod_zero_68 (e := 2) (k := k) (n := 1) hk2
      omega
    rw [hk_eq1] at h3eq
    have h27 : 3 ^ 3 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hA
    omega
  · set m := A / 2
    have hA_eq : A = 2 * m := by omega
    have hm2 : 2 ≤ m := by omega
    have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
      have h1 : 3 ^ A = 3 ^ m * 3 ^ m := by rw [hA_eq, ← pow_add]; congr 1; omega
      have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
      have h3m_ge : 1 ≤ 3 ^ m * 3 ^ m := Nat.mul_pos hge1 hge1
      zify [hge1]
      have h3eq_z : ((3 : ℤ) ^ m * (3 : ℤ) ^ m) = (2 : ℤ) ^ k + 1 := by
        exact_mod_cast (h1.symm.trans h3eq)
      nlinarith
    rcases mul_eq_two_pow_left_68 k (3 ^ m - 1) (3 ^ m + 1) hfac with ⟨i, hi⟩
    rcases mul_eq_two_pow_left_68 k (3 ^ m + 1) (3 ^ m - 1) (by rw [mul_comm]; exact hfac) with ⟨j, hj⟩
    have hdiff : 2 ^ j = 2 ^ i + 2 := by
      have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
      omega
    have hi_le1 : i ≤ 1 := by
      by_contra hgt
      have hi2 : 2 ≤ i := by omega
      have hj2 : 2 ≤ j := by
        by_contra hjlt
        have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi2
        omega
      have hi4 : 2 ^ i % 4 = 0 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
          two_pow_mul_mod_zero_68 (e := 2) (k := i) (n := 1) hi2
      have hj4 : 2 ^ j % 4 = 0 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
          two_pow_mul_mod_zero_68 (e := 2) (k := j) (n := 1) hj2
      omega
    have h3m_le : 3 ^ m ≤ 3 := by
      have : 2 ^ i ≤ 2 := by
        have : 2 ^ i ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hi_le1
        omega
      omega
    have h9le : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega

/-- **Flagship Theorem 2b (`[NF2B + NG2B]` Unconditional All-`A` `1`-Wave Mersenne-Peak LTE Proof &
Non-Overlap Separation Theorem — ZERO `A` Cap, ZERO `r` Cap, ZERO Baker!)**:
1. **5-Line Pure-`ℕ` All-`A` `1`-Wave Mersenne-Peak LTE Theorem (`∀ A, b ≥ 1`)**:
   `3 ^ A - 1 = 2 ^ b * (2 ^ A - 1) ↔ A = 1 ∧ b = 1`!
   Immediate `1`-wave `t_0 = 1` circuit corollary: ANY `1`-wave `3x + 1` circuit with `t 0 = 1`
   is forced to `(a 0, d 0, x 0) = (1, 2, 1)` (ZERO nontrivial `1`-wave Mersenne-peak circuits!)!
2. **Elementary Popcount Floor (`∀ A ≥ 1, 2 ≤ s_2(3^A)` and `∀ A ≥ 3, 3 ≤ s_2(3^A)`)**!
3. **Unconditional All-`A`, All-`r` Non-Overlap Separation Theorem (`∀ m ≥ 1, ∀ j < m, ∀ r ≥ 1`)**:
   on ANY `3x + 1` `m`-wave circuit, whenever `2 * 3 ^ a j ≤ 2 ^ r` and `t j = 2 ^ r + 1`:
   **`s_2(3 ^ a j) + 1 ≤ s_2(t ((j + 1) % m))`** (hence **`3 ≤ s_2(t ((j + 1) % m))`** for ALL `a_j ≥ 1`,
   and **`4 ≤ s_2(t ((j + 1) % m))`** for ALL `a_j ≥ 3`!)! -/
theorem universal_all_A_one_wave_mersenne_peak_lte_and_non_overlap_separation :
    -- (1) [NG2B] 5-Line Unconditional All-A 1-Wave Mersenne-Peak LTE Theorem (ZERO A cap, ZERO Baker!)
    ((∀ A b, 1 ≤ A → 1 ≤ b → (3 ^ A - 1 = 2 ^ b * (2 ^ A - 1) ↔ A = 1 ∧ b = 1)) ∧
     (∀ x a d : ℕ → ℕ, HetWaveCircuitPlus68 3 1 1 x a d → (∀ j < 1, 2 ≤ d j) →
       (x 0 + 1) / 2 ^ a 0 = 1 → a 0 = 1 ∧ d 0 = 2 ∧ x 0 = 1)) ∧
    -- (2) [NF2B] Elementary s_2(3^A) >= 2 (A >= 1) and s_2(3^A) >= 3 (A >= 3)
    ((∀ A, 1 ≤ A → 2 ≤ popcount68 (3 ^ A)) ∧
     (∀ A, 3 ≤ A → 3 ≤ popcount68 (3 ^ A))) ∧
    -- (3) [NF2B] Unconditional All-A All-r Non-Overlap Separation Theorem
    (∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ, HetWaveCircuitPlus68 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun i => (x i + 1) / 2 ^ a i
      ∀ j < m, ∀ r, 1 ≤ r → 2 * 3 ^ a j ≤ 2 ^ r → t j = 2 ^ r + 1 →
        popcount68 (3 ^ a j) + 1 ≤ popcount68 (t ((j + 1) % m)) ∧
        3 ≤ popcount68 (t ((j + 1) % m)) ∧
        (3 ≤ a j → 4 ≤ popcount68 (t ((j + 1) % m)))) := by
  have hmers : ∀ A b, 1 ≤ A → 1 ≤ b → (3 ^ A - 1 = 2 ^ b * (2 ^ A - 1) ↔ A = 1 ∧ b = 1) := by
    intro A b hA hb
    constructor
    · intro heq
      by_cases hA_odd : A % 2 = 1
      · have h3mod8 : 3 ^ A % 8 = 3 := by
          have h := pow_odd_mod_eight_68 (q := 3) (by decide) A
          have hne0 : A % 2 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at h
          exact h
        have h3ge : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by omega)
        have hb1 : b = 1 := by
          by_contra hne
          have h4dvd : (2 ^ b * (2 ^ A - 1)) % 4 = 0 := by
            simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
              two_pow_mul_mod_zero_68 (e := 2) (k := b) (n := 2 ^ A - 1) (by omega)
          rw [← heq] at h4dvd
          omega
        have hA1 : A = 1 := by
          by_contra hne
          have hA3 : 3 ≤ A := by omega
          rw [hb1, pow_one] at heq
          have h2A_ge : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by omega)
          have hsum : 3 ^ A + 1 = 2 ^ (A + 1) := by
            rw [pow_succ]; omega
          have h8 : 2 ^ (A + 1) % 8 = 0 := by
            simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
              two_pow_mul_mod_zero_68 (e := 3) (k := A + 1) (n := 1) (by omega)
          rw [← hsum] at h8
          omega
        exact ⟨hA1, hb1⟩
      · set k := A / 2
        have hA_eq : A = 2 * k := by omega
        have hk1 : 1 ≤ k := by omega
        have hdvd : 2 ^ b ∣ 3 ^ (2 * k) - 1 := ⟨2 ^ A - 1, by rw [← hA_eq]; exact heq⟩
        have h2b_le : 2 ^ b ≤ 4 * A := by
          have h := two_adic_lte_three_pow_even_68 k hk1 b hdvd
          omega
        have hA_lt10 : A < 10 := by
          by_contra hge10
          have hbeat := four_mul_n_two_pow_lt_three_pow_68 A (by omega)
          have h2A_pos : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by omega)
          have h3A_pos : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by omega)
          have hle_rhs : 2 ^ b * (2 ^ A - 1) ≤ 4 * A * (2 ^ A - 1) :=
            Nat.mul_le_mul_right _ h2b_le
          have hlt_rhs : 4 * A * (2 ^ A - 1) < 4 * A * 2 ^ A :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        have hcases : A = 2 ∨ A = 4 ∨ A = 6 ∨ A = 8 := by omega
        have hdivA : (2 ^ A - 1) ∣ (3 ^ A - 1) := ⟨2 ^ b, by rw [mul_comm]; exact heq⟩
        have hmod0 : (3 ^ A - 1) % (2 ^ A - 1) = 0 := Nat.mod_eq_zero_of_dvd hdivA
        rcases hcases with rfl | rfl | rfl | rfl <;> omega
    · rintro ⟨rfl, rfl⟩; decide
  refine ⟨⟨hmers, ?_⟩, ⟨fun A hA => popcount68_three_pow_ge_two_68 hA,
      fun A hA => popcount68_three_pow_ge_three_68 hA⟩, ?_⟩
  · intro x a d hC hd2 ht1
    have hpar := hC.1 0 (by omega)
    have hdj := hd2 0 (by omega)
    have hstep := reduced_step_plus_68 (by omega) (by omega) hC (j := 0) (by omega)
    dsimp only at hstep
    rw [show (0 + 1) % 1 = 0 by decide, show 3 - 2 = 1 by decide, one_mul, mul_one, ht1,
        mul_one, mul_one] at hstep
    have h2b_pos : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by omega)
    have h2a_pos : 1 ≤ 2 ^ a 0 := Nat.one_le_pow _ _ (by omega)
    have h3a_pos : 1 ≤ 3 ^ a 0 := Nat.one_le_pow _ _ (by omega)
    have heq : 3 ^ a 0 - 1 = 2 ^ (d 0 - 1) * (2 ^ a 0 - 1) := by
      have hpow : 2 ^ (d 0 - 1 + a 0) = 2 ^ (d 0 - 1) * 2 ^ a 0 := pow_add _ _ _
      rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
      omega
    rcases (hmers (a 0) (d 0 - 1) hpar.1 (by omega)).mp heq with ⟨ha1, hb1⟩
    have hdiv := hC.2.2 0 (by omega)
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hmul : 2 ^ a 0 * ((x 0 + 1) / 2 ^ a 0) = x 0 + 1 := Nat.mul_div_cancel' hdiv
    rw [ht1, ha1] at hmul
    exact ⟨ha1, by omega, by omega⟩
  · -- Part (3): [NF2B] Unconditional All-A All-r Non-Overlap Separation Theorem
    intro m hm x a d hC hd2
    dsimp only
    set t := fun i => (x i + 1) / 2 ^ a i
    intro j hj r _hr hsep htr
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hpar_j := hC.1 j hj
    have hpar_n := hC.1 nxt hnxt
    have hdj := hd2 j hj
    set A := a j
    set b := d j - 1
    set an := a nxt
    have hstep := reduced_step_plus_68 (by omega) hm hC hj
    dsimp only at hstep
    rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one] at hstep
    change 2 ^ (b + an) * t nxt = 3 ^ A * t j + (2 ^ b - 1) at hstep
    change t j = 2 ^ r + 1 at htr
    rw [htr] at hstep
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have h3A_pos : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by omega)
    -- Step 1: 2^b | (3^A * (2^r + 1) - 1) = 2^r * 3^A + (3^A - 1), so 2^b < 3^A (since 3^A - 1 < 2^r)
    have h2b_dvd : 2 ^ b ∣ 2 ^ r * 3 ^ A + (3 ^ A - 1) := by
      have h1 : 2 ^ (b + an) * t nxt = 2 ^ b * (2 ^ an * t nxt) := by rw [pow_add]; ring
      refine ⟨2 ^ an * t nxt - 1, ?_⟩
      have hpos_m : 1 ≤ 2 ^ an * t nxt := by
        have htn_pos : 1 ≤ t nxt := by
          have hp := t_plus_pos_68 (q := 3) (c := 1) (by omega) (by omega) hC hnxt
          simpa [show 3 - 2 = 1 by decide, t] using hp
        exact Nat.mul_pos (Nat.pow_pos (by omega)) htn_pos
      rw [Nat.mul_sub_left_distrib, mul_one, ← h1]
      have h3r : 3 ^ A * (2 ^ r + 1) = 2 ^ r * 3 ^ A + 3 ^ A := by ring
      omega
    have hbr : b < r := by
      by_contra hge
      have h2r_dvd_2b : 2 ^ r ∣ 2 ^ b :=
        ⟨2 ^ (b - r), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have h2r_dvd_sum : 2 ^ r ∣ 2 ^ r * 3 ^ A + (3 ^ A - 1) := dvd_trans h2r_dvd_2b h2b_dvd
      have h2r_dvd_sub : 2 ^ r ∣ 3 ^ A - 1 := by
        rcases h2r_dvd_sum with ⟨w, hw⟩
        refine ⟨w - 3 ^ A, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hle : 2 ^ r ≤ 3 ^ A - 1 := Nat.le_of_dvd (by have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hpar_j.1; omega) h2r_dvd_sub
      omega
    have h2b_lt_3A : 2 ^ b ≤ 3 ^ A - 1 := by
      have h2b_dvd_2r : 2 ^ b ∣ 2 ^ r :=
        ⟨2 ^ (r - b), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have h2b_dvd_sub : 2 ^ b ∣ 3 ^ A - 1 := by
        rcases h2b_dvd with ⟨w, hw⟩
        rcases h2b_dvd_2r with ⟨v, hv⟩
        refine ⟨w - v * 3 ^ A, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have : 2 ^ b * (v * 3 ^ A) = 2 ^ r * 3 ^ A := by rw [← mul_assoc, ← hv]
        omega
      exact Nat.le_of_dvd (by have : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by omega) hpar_j.1; omega) h2b_dvd_sub
    -- Step 2: 1 <= 3^A + 2^b - 1 < 2 * 3^A <= 2^r, so b + an < r and 2^(b+an) | (3^A + 2^b - 1)!
    set rem := 3 ^ A + (2 ^ b - 1)
    have hrem_pos : 1 ≤ rem := by omega
    have hrem_lt : rem < 2 ^ r := by omega
    have hstep_rem : 2 ^ (b + an) * t nxt = 2 ^ r * 3 ^ A + rem := by
      have h3r : 3 ^ A * (2 ^ r + 1) = 2 ^ r * 3 ^ A + 3 ^ A := by ring
      omega
    have hban_lt_r : b + an < r := by
      by_contra hge
      have h2r_dvd : 2 ^ r ∣ 2 ^ r * 3 ^ A + rem := by
        refine ⟨2 ^ (b + an - r) * t nxt, ?_⟩
        rw [← hstep_rem, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      have h2r_dvd_rem : 2 ^ r ∣ rem := by
        rcases h2r_dvd with ⟨w, hw⟩
        refine ⟨w - 3 ^ A, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hle : 2 ^ r ≤ rem := Nat.le_of_dvd hrem_pos h2r_dvd_rem
      omega
    -- Step 3: Divide by 2^(b + an): t nxt = 2^(r - (b + an)) * 3^A + u with 1 <= u < 2^(r - (b + an))!
    set r' := r - (b + an)
    have hr_eq : r = (b + an) + r' := by omega
    have h2ban_dvd_rem : 2 ^ (b + an) ∣ rem := by
      refine ⟨t nxt - 2 ^ r' * 3 ^ A, ?_⟩
      have hpow : 2 ^ r = 2 ^ (b + an) * 2 ^ r' := by rw [hr_eq, pow_add]
      rw [Nat.mul_sub_left_distrib]
      have : 2 ^ (b + an) * (2 ^ r' * 3 ^ A) = 2 ^ r * 3 ^ A := by rw [← mul_assoc, ← hpow]
      omega
    rcases h2ban_dvd_rem with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0, mul_zero] at hu; omega
    have hu_lt : u < 2 ^ r' := by
      have hpow : 2 ^ r = 2 ^ (b + an) * 2 ^ r' := by rw [hr_eq, pow_add]
      rw [hu, hpow] at hrem_lt
      exact Nat.lt_of_mul_lt_mul_left hrem_lt
    have htn_split : t nxt = 2 ^ r' * 3 ^ A + u := by
      have hpow : 2 ^ r = 2 ^ (b + an) * 2 ^ r' := by rw [hr_eq, pow_add]
      have hmul : 2 ^ (b + an) * t nxt = 2 ^ (b + an) * (2 ^ r' * 3 ^ A + u) := by
        calc 2 ^ (b + an) * t nxt = 2 ^ r * 3 ^ A + rem := hstep_rem
          _ = (2 ^ (b + an) * 2 ^ r') * 3 ^ A + 2 ^ (b + an) * u := by rw [hpow, hu]
          _ = 2 ^ (b + an) * (2 ^ r' * 3 ^ A + u) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
    have hpop_eq : popcount68 (t nxt) = popcount68 (3 ^ A) + popcount68 u := by
      rw [htn_split]; exact popcount68_add_disjoint_lt hu_lt
    have hu_pop : 1 ≤ popcount68 u := popcount68_pos_of_pos hu_pos
    have h3A_2 : 2 ≤ popcount68 (3 ^ A) := popcount68_three_pow_ge_two_68 hpar_j.1
    change popcount68 (3 ^ A) + 1 ≤ popcount68 (t nxt) ∧
      3 ≤ popcount68 (t nxt) ∧ (3 ≤ A → 4 ≤ popcount68 (t nxt))
    refine ⟨by omega, by omega, ?_⟩
    intro hA3
    have h3A_3 : 3 ≤ popcount68 (3 ^ A) := popcount68_three_pow_ge_three_68 hA3
    omega

/-! ## §3. Private Helpers & Flagship Public Theorem 3: `< 30%` `T`-Parametric Ceilings & `mod (8 q^2)` CRT Tower -/

private theorem master_surplus_lemma_68 {q R M T A_min A b t : ℕ}
    (_hR : 1 ≤ R) (hM : 1 ≤ M) (hT : 1 ≤ T) (hAmin : A_min ≤ A) (ht : T ≤ t)
    (hslope : M * q ^ A ≤ R * 2 ^ (A + b)) :
    (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) <
      (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t) := by
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h1 : (2 ^ A_min * M * T) * (q ^ A * t) ≤ (2 ^ A_min * R * T) * (2 ^ (A + b) * t) := by
    calc (2 ^ A_min * M * T) * (q ^ A * t)
        = (2 ^ A_min * T * t) * (M * q ^ A) := by ring
      _ ≤ (2 ^ A_min * T * t) * (R * 2 ^ (A + b)) := Nat.mul_le_mul_left _ hslope
      _ = (2 ^ A_min * R * T) * (2 ^ (A + b) * t) := by ring
  have h2pow : 2 ^ A_min ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hAmin
  have h2 : (2 ^ A_min * M * T) * (2 ^ b - 1) < M * (2 ^ (A + b) * t) := by
    have hlt_b : 2 ^ b - 1 < 2 ^ b := by omega
    have hpos_coef : 0 < 2 ^ A_min * M * T :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by omega)
    calc (2 ^ A_min * M * T) * (2 ^ b - 1)
        < (2 ^ A_min * M * T) * 2 ^ b := Nat.mul_lt_mul_of_pos_left hlt_b hpos_coef
      _ = M * (2 ^ A_min * 2 ^ b * T) := by ring
      _ ≤ M * (2 ^ A * 2 ^ b * t) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2pow) ht
      _ = M * (2 ^ (A + b) * t) := by rw [pow_add]
  calc (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1))
      = (2 ^ A_min * M * T) * (q ^ A * t) + (2 ^ A_min * M * T) * (2 ^ b - 1) := by ring
    _ < (2 ^ A_min * R * T) * (2 ^ (A + b) * t) + M * (2 ^ (A + b) * t) := by omega
    _ = (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t) := by ring

private theorem tparam_gpp3_bound_68 {m T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 2 ≤ T) (hC : HetWaveCircuitPlus68 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (ht : T ≤ (x j + 1) / 2 ^ a j)
    (h3 : 3 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) :
    (12 * T) * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      (4 * T + 3) * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  set A := a j
  set b := d j - 1
  set t := (x j + 1) / 2 ^ A
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  by_cases hA2 : 2 ≤ A
  · have hmst := master_surplus_lemma_68 (q := 3) (R := 1) (M := 3) (T := T) (A_min := 2)
      (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA2 ht (by simpa using h3)
    have h12 : 2 ^ 2 * 3 * T = 12 * T := by ring
    have h43 : 2 ^ 2 * 1 * T + 3 = 4 * T + 3 := by ring
    rw [h12, h43] at hmst
    exact hmst
  · have hA1 : A = 1 := by omega
    have hb3 : 3 ≤ b := by
      rw [hA1] at h3
      by_contra hlt
      have : b = 1 ∨ b = 2 := by omega
      rcases this with hb | hb <;> rw [hb] at h3 <;> omega
    by_cases hbe3 : b = 3
    · rw [hA1, hbe3, show (3 : ℕ) ^ 1 = 3 by decide, show (2 : ℕ) ^ (1 + 3) = 16 by decide,
          show (2 : ℕ) ^ 3 - 1 = 7 by decide]
      nlinarith
    · have hb4 : 4 ≤ b := by omega
      have hstep := reduced_step_plus_68 (by omega) hm hC hj
      dsimp only at hstep
      rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one] at hstep
      change 2 ^ (b + a ((j + 1) % m)) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) =
          3 ^ A * t + (2 ^ b - 1) at hstep
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have han1 : 1 ≤ a ((j + 1) % m) := (hC.1 _ hnxt).1
      have htn1 : 1 ≤ (x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m) := by
        have hp := t_plus_pos_68 (q := 3) (c := 1) (by omega) (by omega) hC hnxt
        simpa [show 3 - 2 = 1 by decide] using hp
      have h2b_lt : 2 ^ b < 3 * t := by
        have hge : 2 ^ (b + 1) ≤ 3 * t + (2 ^ b - 1) := by
          calc 2 ^ (b + 1) ≤ 2 ^ (b + a ((j + 1) % m)) :=
                Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ 2 ^ (b + a ((j + 1) % m)) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) :=
                Nat.le_mul_of_pos_right _ (by omega)
            _ = 3 ^ A * t + (2 ^ b - 1) := hstep
            _ = 3 * t + (2 ^ b - 1) := by rw [hA1, pow_one]
        have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
        omega
      have h32 : 32 ≤ 2 ^ (1 + b) := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hA1, pow_one]
      have hlt6 : 3 * t + (2 ^ b - 1) < 6 * t := by omega
      have hlhs : 12 * T * (3 * t + (2 ^ b - 1)) < 72 * T * t := by nlinarith
      have hrhs : (4 * T + 3) * (32 * t) ≤ (4 * T + 3) * (2 ^ (1 + b) * t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t h32)
      nlinarith

private theorem tparam_gp_bound_68 {m T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 2 ≤ T) (hC : HetWaveCircuitPlus68 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (ht : T ≤ (x j + 1) / 2 ^ a j)
    (h2 : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) :
    (4 * T) * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      (2 * T + 1) * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  set A := a j
  set b := d j - 1
  set t := (x j + 1) / 2 ^ A
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  by_cases hA2 : 2 ≤ A
  · have hmst := master_surplus_lemma_68 (q := 3) (R := 1) (M := 2) (T := T) (A_min := 2)
      (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA2 ht (by simpa using h2)
    have h8 : 2 ^ 2 * 2 * T = 2 * (4 * T) := by ring
    have h42 : 2 ^ 2 * 1 * T + 2 = 2 * (2 * T + 1) := by ring
    rw [h8, h42] at hmst
    nlinarith
  · have hA1 : A = 1 := by omega
    have hb2 : 2 ≤ b := by
      rw [hA1] at h2
      by_contra hlt
      have hb1 : b = 1 := by omega
      rw [hb1] at h2; omega
    by_cases hbe2 : b = 2
    · rw [hA1, hbe2, show (3 : ℕ) ^ 1 = 3 by decide, show (2 : ℕ) ^ (1 + 2) = 8 by decide,
          show (2 : ℕ) ^ 2 - 1 = 3 by decide]
      nlinarith
    · have hb3 : 3 ≤ b := by omega
      have h3 : 3 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) := by
        change 3 * 3 ^ A ≤ 2 ^ (A + b)
        rw [hA1]
        have : 2 ^ 4 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpp := tparam_gpp3_bound_68 hm hT hC hd2 hj ht h3
      have hden_pos : 1 ≤ 2 ^ (a j + (d j - 1)) * t :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      change (12 * T) * (3 ^ A * t + (2 ^ b - 1)) < (4 * T + 3) * (2 ^ (A + b) * t) at hpp
      change (4 * T) * (3 ^ A * t + (2 ^ b - 1)) < (2 * T + 1) * (2 ^ (A + b) * t)
      change 1 ≤ 2 ^ (A + b) * t at hden_pos
      nlinarith

private theorem tparam_gm_bound_68 {m T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 2 ≤ T) (hC : HetWaveCircuitPlus68 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (ht : T ≤ (x j + 1) / 2 ^ a j)
    (hcap : 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) :
    (16 * T) * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      (32 * T + 1) * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  by_cases h2 : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  · have hp := tparam_gp_bound_68 hm hT hC hd2 hj ht h2
    have hden_pos : 1 ≤ 2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    nlinarith
  · set A := a j
    set b := d j - 1
    set t := (x j + 1) / 2 ^ A
    have hpar := hC.1 j hj
    have hdj := hd2 j hj
    by_cases hA4 : 4 ≤ A
    · have hmst := master_surplus_lemma_68 (q := 3) (R := 2) (M := 1) (T := T) (A_min := 4)
        (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA4 ht (by simpa using hcap)
      have h16 : 2 ^ 4 * 1 * T = 16 * T := by ring
      have h321 : 2 ^ 4 * 2 * T + 1 = 32 * T + 1 := by ring
      rw [h16, h321] at hmst
      exact hmst
    · have hcases : A = 1 ∨ A = 2 ∨ A = 3 := by omega
      rcases hcases with h1a | h2a | h3a
      · have hbe1 : b = 1 := by
          rw [h1a] at h2
          by_contra hne
          have : 2 ^ 3 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1a, hbe1, show (3 : ℕ) ^ 1 = 3 by decide, show (2 : ℕ) ^ (1 + 1) = 4 by decide,
            show (2 : ℕ) ^ 1 - 1 = 1 by decide]; nlinarith
      · have hb12 : b = 1 ∨ b = 2 := by
          rw [h2a] at h2
          by_contra hne
          have : 2 ^ 5 ≤ 2 ^ (2 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rcases hb12 with hb | hb
        · rw [h2a, hb, show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) ^ (2 + 1) = 8 by decide,
              show (2 : ℕ) ^ 1 - 1 = 1 by decide]; nlinarith
        · rw [h2a, hb, show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) ^ (2 + 2) = 16 by decide,
              show (2 : ℕ) ^ 2 - 1 = 3 by decide]; nlinarith
      · have hb12 : b = 1 ∨ b = 2 := by
          rw [h3a] at h2
          by_contra hne
          have : 2 ^ 6 ≤ 2 ^ (3 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rcases hb12 with hb | hb
        · rw [h3a, hb, show (3 : ℕ) ^ 3 = 27 by decide, show (2 : ℕ) ^ (3 + 1) = 16 by decide,
              show (2 : ℕ) ^ 1 - 1 = 1 by decide]; nlinarith
        · rw [h3a, hb, show (3 : ℕ) ^ 3 = 27 by decide, show (2 : ℕ) ^ (3 + 2) = 32 by decide,
              show (2 : ℕ) ^ 2 - 1 = 3 by decide]; nlinarith

private theorem tparam_g34_bound_68 {m T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 2 ≤ T) (hC : HetWaveCircuitPlus68 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (ht : T ≤ (x j + 1) / 2 ^ a j)
    (hcap : 3 * 3 ^ a j ≤ 4 * 2 ^ (a j + (d j - 1))) :
    (48 * T) * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      (64 * T + 3) * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  by_cases h2 : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  · have hp := tparam_gp_bound_68 hm hT hC hd2 hj ht h2
    have hden_pos : 1 ≤ 2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    nlinarith
  · set A := a j
    set b := d j - 1
    set t := (x j + 1) / 2 ^ A
    have hpar := hC.1 j hj
    have hdj := hd2 j hj
    by_cases hA4 : 4 ≤ A
    · have hmst := master_surplus_lemma_68 (q := 3) (R := 4) (M := 3) (T := T) (A_min := 4)
        (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA4 ht (by simpa using hcap)
      have h48 : 2 ^ 4 * 3 * T = 48 * T := by ring
      have h643 : 2 ^ 4 * 4 * T + 3 = 64 * T + 3 := by ring
      rw [h48, h643] at hmst
      exact hmst
    · have hcases : A = 1 ∨ A = 2 ∨ A = 3 := by omega
      rcases hcases with h1a | h2a | h3a
      · have hbe1 : b = 1 := by
          rw [h1a] at h2
          by_contra hne
          have : 2 ^ 3 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1a, hbe1, show (3 : ℕ) ^ 1 = 3 by decide, show (2 : ℕ) ^ (1 + 1) = 4 by decide,
            show (2 : ℕ) ^ 1 - 1 = 1 by decide]; nlinarith
      · have hb12 : b = 1 ∨ b = 2 := by
          rw [h2a] at h2
          by_contra hne
          have : 2 ^ 5 ≤ 2 ^ (2 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rcases hb12 with hb | hb
        · rw [h2a, hb, show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) ^ (2 + 1) = 8 by decide,
              show (2 : ℕ) ^ 1 - 1 = 1 by decide]; nlinarith
        · rw [h2a, hb, show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) ^ (2 + 2) = 16 by decide,
              show (2 : ℕ) ^ 2 - 1 = 3 by decide]; nlinarith
      · have hbe2 : b = 2 := by
          rw [h3a] at h2 hcap
          by_contra hne
          have : b = 1 ∨ 3 ≤ b := by omega
          rcases this with hb | hb3
          · rw [hb] at hcap; omega
          · have : 2 ^ 6 ≤ 2 ^ (3 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [h3a, hbe2, show (3 : ℕ) ^ 3 = 27 by decide, show (2 : ℕ) ^ (3 + 2) = 32 by decide,
            show (2 : ℕ) ^ 2 - 1 = 3 by decide]; nlinarith

private theorem universal_two_tier_product_engine_68 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus68 3 1 m x a d)
    (P : ℕ → Prop) [DecidablePred P] (n1 d1 n2 d2 : ℕ) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (h1 : ∀ j < m, P j →
      n1 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
        d1 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)))
    (h2 : ∀ j < m, ¬ P j →
      n2 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
        d2 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j))) :
    n1 ^ sumPref68 (fun j => if P j then 1 else 0) m *
    n2 ^ sumPref68 (fun j => if ¬ P j then 1 else 0) m <
      d1 ^ sumPref68 (fun j => if P j then 1 else 0) m *
      d2 ^ sumPref68 (fun j => if ¬ P j then 1 else 0) m := by
  set t := fun j => (x j + 1) / 2 ^ a j
  set num := fun j => 3 ^ a j * t j + (2 ^ (d j - 1) - 1)
  set den := fun j => 2 ^ (a j + (d j - 1)) * t j
  set lhsC := fun j => if P j then n1 else n2
  set rhsC := fun j => if P j then d1 else d2
  have hbal : prodPref68 num m = prodPref68 den m := by
    have hb := wave_product_balance_plus_68 (q := 3) (c := 1) (by omega) hm hC
    simpa [show 3 - 2 = 1 by decide, num, den, t] using hb
  have hpw_pos : ∀ j < m, 1 ≤ lhsC j * num j := by
    intro j hj
    have ht1 : 1 ≤ t j := by
      have hp := t_plus_pos_68 (q := 3) (c := 1) (by omega) (by omega) hC hj
      simpa [show 3 - 2 = 1 by decide] using hp
    have hnum_pos : 1 ≤ num j := by
      have : 1 ≤ 3 ^ a j * t j := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) ht1
      dsimp only [num]; omega
    have hc_pos : 1 ≤ lhsC j := by dsimp only [lhsC]; split_ifs <;> omega
    exact Nat.mul_pos hc_pos hnum_pos
  have hpw_lt : ∀ j < m, lhsC j * num j < rhsC j * den j := by
    intro j hj
    dsimp only [lhsC, rhsC, num, den, t]
    by_cases hP : P j
    · simp only [hP, ↓reduceIte]; exact h1 j hj hP
    · simp only [hP, ↓reduceIte]; exact h2 j hj hP
  have hprod := prodPref68_lt_of_pointwise m hm hpw_pos hpw_lt
  rw [prodPref68_mul lhsC num m, prodPref68_mul rhsC den m, hbal] at hprod
  have hlt := Nat.lt_of_mul_lt_mul_right hprod
  rw [prodPref68_two_tier P n1 n2 m, prodPref68_two_tier P d1 d2 m] at hlt
  exact hlt

private theorem universal_mod8_crt_68 {q m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus68 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + 1) / 2 ^ a j) % 8 = mod8CRTResQ68 q (a j) (d j - 1) (a ((j + 1) % m)) := by
  set nxt := (j + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hpar_n := hC.1 nxt hnxt
  have hdj := hd2 j hj
  have hstep := reduced_step_plus_68 hq hm hC hj
  dsimp only at hstep
  rw [mul_one] at hstep
  set tj := ((q - 2) * x j + 1) / 2 ^ a j
  set tn := ((q - 2) * x nxt + 1) / 2 ^ a nxt
  have htn_odd : tn % 2 = 1 := universal_t_plus_odd_68 hq hq_odd (by decide) hm hC hd2 hnxt
  set bj := d j - 1
  set an := a nxt
  have hlhs8 : (2 ^ (bj + an) * tn) % 8 = if bj + an = 2 then 4 else 0 := by
    by_cases h2 : bj + an = 2
    · rw [h2]; simp only [↓reduceIte, show (2 : ℕ) ^ 2 = 4 by decide]; omega
    · simp only [h2, ↓reduceIte]
      simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
        two_pow_mul_mod_zero_68 (e := 3) (k := bj + an) (n := tn) (by omega)
  have hsub8 : (2 ^ bj - 1) % 8 = if bj = 1 then 1 else if bj = 2 then 3 else 7 := by
    by_cases h1 : bj = 1
    · rw [h1]; decide
    · by_cases h2 : bj = 2
      · rw [h2]; decide
      · simp only [h1, h2, ↓reduceIte]
        have hpos : 1 ≤ 2 ^ bj := Nat.one_le_pow _ _ (by omega)
        have h8 : 2 ^ bj % 8 = 0 := by
          simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
            two_pow_mul_mod_zero_68 (e := 3) (k := bj) (n := 1) (by omega)
        omega
  have hqa8 : q ^ a j % 8 = if a j % 2 = 0 then 1 else q % 8 := pow_odd_mod_eight_68 hq_odd (a j)
  have hcongr : (q ^ a j * tj + (2 ^ bj - 1)) % 8 = if bj + an = 2 then 4 else 0 := by
    rw [← hstep]; exact hlhs8
  simp only [mod8CRTResQ68]
  set L := if bj + an = 2 then 4 else 0
  set S := if bj = 1 then 1 else if bj = 2 then 3 else 7
  have hL : L ≤ 4 := by dsimp only [L]; split_ifs <;> omega
  have hS : S ≤ 7 := by dsimp only [S]; split_ifs <;> omega
  rw [Nat.add_mod, Nat.mul_mod (q ^ a j), hqa8, hsub8] at hcongr
  change ((if a j % 2 = 0 then 1 else q % 8) * (tj % 8) % 8 + S) % 8 = L at hcongr
  by_cases hap : a j % 2 = 0
  · simp only [hap, ↓reduceIte] at hcongr ⊢
    omega
  · simp only [hap, ↓reduceIte] at hcongr ⊢
    have hqmod : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
    rcases hqmod with hqcase | hqcase | hqcase | hqcase <;>
      simp only [hqcase] at hcongr ⊢ <;> omega

private theorem odd_dvd_of_two_mul_dvd_68 {M d : ℕ} (hM_odd : M % 2 = 1) (hdvd : M ∣ 2 * d) :
    M ∣ d := by
  rcases hdvd with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have : (M * k) % 2 = 0 := by rw [← hk]; omega
    rw [Nat.mul_mod, hM_odd, one_mul, Nat.mod_mod] at this
    exact this
  refine ⟨k / 2, ?_⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have h2d : 2 * d = 2 * (M * (k / 2)) := by
    calc 2 * d = M * k := hk
      _ = M * (2 * (k / 2)) := by rw [← hk2]
      _ = 2 * (M * (k / 2)) := by ring
  omega

private theorem odd_dvd_of_two_pow_mul_dvd_68 {M d : ℕ} (hM_odd : M % 2 = 1) :
    ∀ e, M ∣ 2 ^ e * d → M ∣ d := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    intro h
    have h' : M ∣ 2 * (2 ^ e * d) := by
      rw [pow_succ, show 2 ^ e * 2 * d = 2 * (2 ^ e * d) by ring] at h
      exact h
    exact ih (odd_dvd_of_two_mul_dvd_68 hM_odd h')

private theorem mod_eight_qsq_unique_68 {q e u v : ℕ} (hq_odd : q % 2 = 1)
    (h8 : u % 8 = v % 8) (hq2 : (2 ^ e * u) % q ^ 2 = (2 ^ e * v) % q ^ 2) :
    u % (8 * q ^ 2) = v % (8 * q ^ 2) := by
  have haux : ∀ a b, b ≤ a → a % 8 = b % 8 → (2 ^ e * a) % q ^ 2 = (2 ^ e * b) % q ^ 2 →
      a % (8 * q ^ 2) = b % (8 * q ^ 2) := by
    intro a b hle ha8 haq
    set d := a - b
    have ha_eq : a = b + d := by omega
    have h8d : 8 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have hq2_odd : q ^ 2 % 2 = 1 := pow_odd_mod_two_68 hq_odd 2
    have hq2_2ed : q ^ 2 ∣ 2 ^ e * d := by
      have hmul_sub : 2 ^ e * a = 2 ^ e * b + 2 ^ e * d := by rw [ha_eq]; ring
      have h0 : (2 ^ e * d) % q ^ 2 = 0 := by
        have h1 : (2 ^ e * b + 2 ^ e * d) % q ^ 2 = (2 ^ e * b) % q ^ 2 := by
          rw [← hmul_sub]; exact haq
        have hlt_b : (2 ^ e * b) % q ^ 2 < q ^ 2 := by
          have : 0 < q ^ 2 := by
            have : 1 ≤ q := by omega
            exact Nat.pow_pos (by omega)
          exact Nat.mod_lt _ this
        have hlt_d : (2 ^ e * d) % q ^ 2 < q ^ 2 := by
          have : 0 < q ^ 2 := by
            have : 1 ≤ q := by omega
            exact Nat.pow_pos (by omega)
          exact Nat.mod_lt _ this
        rw [Nat.add_mod] at h1
        by_contra hne
        by_cases hsum : (2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2 < q ^ 2
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : ((2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2) % q ^ 2 =
              (2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2 - q ^ 2 := by
            have hlt2 : (2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2 - q ^ 2 < q ^ 2 := by omega
            have hsplit : (2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2 =
                ((2 ^ e * b) % q ^ 2 + (2 ^ e * d) % q ^ 2 - q ^ 2) + q ^ 2 := by omega
            conv_lhs => rw [hsplit]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hsub] at h1; omega
      exact Nat.dvd_of_mod_eq_zero h0
    have hq2d : q ^ 2 ∣ d := odd_dvd_of_two_pow_mul_dvd_68 hq2_odd e hq2_2ed
    rcases h8d with ⟨k, hk⟩
    have hq2k : q ^ 2 ∣ k := by
      have : q ^ 2 ∣ 2 ^ 3 * k := by rw [show (2 : ℕ) ^ 3 = 8 by decide, ← hk]; exact hq2d
      exact odd_dvd_of_two_pow_mul_dvd_68 hq2_odd 3 this
    rcases hq2k with ⟨w, hw⟩
    rw [ha_eq, hk, hw, show 8 * (q ^ 2 * w) = w * (8 * q ^ 2) by ring, Nat.add_mul_mod_self_right]
  rcases le_total u v with hle | hle
  · exact (haux v u hle h8.symm hq2.symm).symm
  · exact haux u v hle h8 hq2

/-- **Flagship Theorem 3 (`[ND2B]` BREAKING `< 30%` [`29.42%`!] — Universal `T`-Parametric
All-`A ≥ 1` CRT-Sharpened Uncapped Ceilings & Universal ALL-Odd-`q` `mod (8 q^2)` CRT Tower!)**:
1. **Universal `T`-Parametric All-`A ≥ 1` Uncapped Density Ceilings (`∀ T ≥ 2, ∀ m ≥ 1`, ZERO Cap on `a_j`,
   ZERO `A = 1` Exception!)** whenever `∀ j < m, T ≤ (x j + 1) / 2 ^ a j`:
   - **`G_+` vs `G_-` (`50.09%` at `T = 215` → `50.000%` wall)**:
     `(4 * T) ^ p * (16 * T) ^ q < (2 * T + 1) ^ p * (32 * T + 1) ^ q`;
   - **`G_{++}` (`3×`) vs `G_-` (`< 40%`: `38.77%` at `T = 215`)**:
     `(12 * T) ^ p * (16 * T) ^ q < (4 * T + 3) ^ p * (32 * T + 1) ^ q`;
   - **`G_+` vs `3/4`-band `G_{3/4}` (`3 * 3^A ≤ 4 * 2^(A+b)`) — BREAKING `< 30%` (`29.59%` at `T = 71`,
     `29.42%` at `T = 215`!)**:
     `(4 * T) ^ p * (48 * T) ^ q < (2 * T + 1) ^ p * (64 * T + 3) ^ q`!
2. **Universal ALL-Odd-`q ≥ 3` `mod (8 q^2)` Simultaneous CRT Uniqueness & Sharp `t_j ≥ 8 q^2 - 1` Tower**:
   on EVERY `q x + 1` `m`-wave circuit with `2 ≤ a p`:
   - Automatic `mod 8`: `t j % 8 = mod8CRTResQ68 q (a j) (d j - 1) (a nxt)`,
   - Exact `mod q^2`: `(2 ^ ((d p - 1) + a j) * t j) % q ^ 2 = (2 ^ (d p - 1) - 1) % q ^ 2`,
   - Universal `mod (8 q^2)` CRT pinning: for ANY `r < 8 * q ^ 2` satisfying both congruences,
     **`t j % (8 * q ^ 2) = r ∧ r ≤ t j`**! -/
theorem universal_t_parametric_sub_thirty_percent_uncapped_ceilings_and_all_odd_q_mod_eight_qsq_crt :
    -- (1a) Universal T-parametric G_+ vs G_- uncapped ceiling (T = 215 => 50.09%!)
    (∀ m T : ℕ, 1 ≤ m → 2 ≤ T → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      (∀ j < m, T ≤ (x j + 1) / 2 ^ a j) →
      (∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) →
      let p := sumPref68 (fun j => if 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let q := sumPref68 (fun j => if ¬ (2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) then 1 else 0) m
      (4 * T) ^ p * (16 * T) ^ q < (2 * T + 1) ^ p * (32 * T + 1) ^ q) ∧
    -- (1b) Universal T-parametric G_++ (3x) vs G_- uncapped ceiling (T = 215 => 38.77%!)
    (∀ m T : ℕ, 1 ≤ m → 2 ≤ T → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      (∀ j < m, T ≤ (x j + 1) / 2 ^ a j) →
      (∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) →
      let p := sumPref68 (fun j => if 3 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let q := sumPref68 (fun j => if ¬ (3 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) then 1 else 0) m
      (12 * T) ^ p * (16 * T) ^ q < (4 * T + 3) ^ p * (32 * T + 1) ^ q) ∧
    -- (1c) Universal T-parametric G_+ vs 3/4-band G_{3/4} — BREAKING < 30% (29.42% at T = 215!)
    (∀ m T : ℕ, 1 ≤ m → 2 ≤ T → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      (∀ j < m, T ≤ (x j + 1) / 2 ^ a j) →
      (∀ j < m, 3 * 3 ^ a j ≤ 4 * 2 ^ (a j + (d j - 1))) →
      let p := sumPref68 (fun j => if 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let q := sumPref68 (fun j => if ¬ (2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) then 1 else 0) m
      (4 * T) ^ p * (48 * T) ^ q < (2 * T + 1) ^ p * (64 * T + 3) ^ q) ∧
    -- (2) Universal ALL-odd-q >= 3 mod (8 q^2) simultaneous CRT pinning & lower-bound lock
    (∀ q m : ℕ, 3 ≤ q → q % 2 = 1 → 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus68 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
      ∀ j < m,
        let p := (j + m - 1) % m
        let nxt := (j + 1) % m
        let tj := ((q - 2) * x j + 1) / 2 ^ a j
        2 ≤ a p →
          tj % 8 = mod8CRTResQ68 q (a j) (d j - 1) (a nxt) ∧
          (2 ^ ((d p - 1) + a j) * tj) % q ^ 2 = (2 ^ (d p - 1) - 1) % q ^ 2 ∧
          (∀ r < 8 * q ^ 2,
            r % 8 = mod8CRTResQ68 q (a j) (d j - 1) (a nxt) →
            (2 ^ ((d p - 1) + a j) * r) % q ^ 2 = (2 ^ (d p - 1) - 1) % q ^ 2 →
              tj % (8 * q ^ 2) = r ∧ r ≤ tj)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m T hm hT x a d hC hd2 ht hcap
    exact universal_two_tier_product_engine_68 hm hC
      (fun j => 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)))
      (4 * T) (2 * T + 1) (16 * T) (32 * T + 1) (by omega) (by omega)
      (fun j hj h2 => tparam_gp_bound_68 hm hT hC hd2 hj (ht j hj) h2)
      (fun j hj _ => tparam_gm_bound_68 hm hT hC hd2 hj (ht j hj) (hcap j hj))
  · intro m T hm hT x a d hC hd2 ht hcap
    exact universal_two_tier_product_engine_68 hm hC
      (fun j => 3 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)))
      (12 * T) (4 * T + 3) (16 * T) (32 * T + 1) (by omega) (by omega)
      (fun j hj h3 => tparam_gpp3_bound_68 hm hT hC hd2 hj (ht j hj) h3)
      (fun j hj _ => tparam_gm_bound_68 hm hT hC hd2 hj (ht j hj) (hcap j hj))
  · intro m T hm hT x a d hC hd2 ht hcap
    exact universal_two_tier_product_engine_68 hm hC
      (fun j => 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)))
      (4 * T) (2 * T + 1) (48 * T) (64 * T + 3) (by omega) (by omega)
      (fun j hj h2 => tparam_gp_bound_68 hm hT hC hd2 hj (ht j hj) h2)
      (fun j hj _ => tparam_g34_bound_68 hm hT hC hd2 hj (ht j hj) (hcap j hj))
  · intro q m hq hq_odd hm x a d hC hd2 j hj
    dsimp only
    set p := (j + m - 1) % m
    set nxt := (j + 1) % m
    set tj := ((q - 2) * x j + 1) / 2 ^ a j
    intro hap2
    have hp : p < m := prev_lt_68 hm
    have hpn : (p + 1) % m = j := prev_next_eq_68 hm hj
    have h8 : tj % 8 = mod8CRTResQ68 q (a j) (d j - 1) (a nxt) :=
      universal_mod8_crt_68 hq hq_odd hm hC hd2 hj
    have hstep := reduced_step_plus_68 hq hm hC hp
    dsimp only at hstep
    rw [hpn, mul_one] at hstep
    have hq2dvd : q ^ a p % q ^ 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, a p = k + 2 := ⟨a p - 2, by omega⟩
      rw [hk, pow_add, mul_comm, Nat.mul_mod_right]
    have hq2 : (2 ^ ((d p - 1) + a j) * tj) % q ^ 2 = (2 ^ (d p - 1) - 1) % q ^ 2 := by
      change (2 ^ (d p - 1 + a j) * (((q - 2) * x j + 1) / 2 ^ a j)) % q ^ 2 =
        (2 ^ (d p - 1) - 1) % q ^ 2
      rw [hstep, Nat.add_mod, Nat.mul_mod (q ^ a p), hq2dvd, zero_mul, Nat.zero_mod, zero_add,
          Nat.mod_mod]
    refine ⟨h8, hq2, ?_⟩
    intro r hr_lt hr8 hrq2
    have huniq := mod_eight_qsq_unique_68 (q := q) (e := (d p - 1) + a j) hq_odd
      (h8.trans hr8.symm) (hq2.trans hrq2.symm)
    rw [Nat.mod_eq_of_lt hr_lt] at huniq
    exact ⟨huniq, by rw [← huniq]; exact Nat.mod_le _ _⟩

/-! ## §4. Mandatory 4-Way Sharp Falsification & Threshold Certificates (`decide`, `0` Axioms) -/

/-- **Flagship Theorem 4 (Mandatory 4-Way Sharp Falsification & Sub-`30%` Certificates, `0` Axioms)**:
1. **Pure-`ℕ` Sub-`30%`, Sub-`39%`, & `50.2%` Threshold Certificates**:
   - `T = 71` (`G_+` vs `3/4`-band): `143 ^ 3 * 4547 ^ 7 < 284 ^ 3 * 3408 ^ 7` (kills **`3/10 = 30.0%`**!),
   - `T = 215` (`G_+` vs `3/4`-band): `431 ^ 59 * 13763 ^ 141 < 860 ^ 59 * 10320 ^ 141` (kills **`59/200 = 29.5% < 30%`**!),
   - `T = 71` (`G_{++}` vs `G_-`): `287 ^ 39 * 2273 ^ 61 < 852 ^ 39 * 1136 ^ 61` (kills **`39/100 = 39.0%`**!),
   - `T = 215` (`G_+` vs `G_-`): `431 ^ 251 * 6881 ^ 249 < 860 ^ 251 * 3440 ^ 249` (kills **`251/500 = 50.2%`**!),
2. **Universal `8 q^2 - 1` Sharp Forced-Class Witnesses across `q ∈ {3, 5, 7, 9, 11, 13}`**
   (`71, 199, 391, 647, 967, 1351`),
3. **4-Way Sharp Falsification (Popcount Conservation + Sign Duality + Weight-`≤ 2` Separation)**:
   - **(1) `3x + 1 {1}`**: `s_2(3^1 * 1) = s_2(1) + 1 = 2` (proving nontriviality hypothesis is sharp!),
   - **(2) ALL 3 positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**:
     exact `+1` popcount conservation (`K = 2, 3, 3`), with `{13, 33, 83}` attaining `s_2(5) = 2 ≤ 2`,
   - **(3) BOTH positive `3x - 1` cycles (`{5, 7}` & `{17..91}`)**:
     exact `-1` sign-dual popcount conservation (`B = 1, 4`), with `{17..91}` attaining `s_2(1) = 1 ≤ 2`
     & `s_2(5) = 2 ≤ 2` (sharply falsifying the `3x + 1` weight-`≤ 2` exclusion under sign flip!),
   - **(4) Affine `3x + 5 {23, 37, 29}` & `ℤ_{(2)}` rational circuits (`3x + 1 {5/7}`, `2`-wave `t_0 = 7/5`,
     & `7x + 1 {-3/11}`)**: genuine circuits when `c = 5` or `t_0 ∈ ℤ_{(2)}`. -/
theorem wave68_mandatory_four_way_sharp_falsification :
    -- (1) Pure-N <30%, <39%, & 50.2% threshold certificates
    (143 ^ 3 * 4547 ^ 7 < 284 ^ 3 * 3408 ^ 7 ∧
     431 ^ 59 * 13763 ^ 141 < 860 ^ 59 * 10320 ^ 141 ∧
     287 ^ 39 * 2273 ^ 61 < 852 ^ 39 * 1136 ^ 61 ∧
     431 ^ 251 * 6881 ^ 249 < 860 ^ 251 * 3440 ^ 249) ∧
    -- (2) Sharp 8*q^2 - 1 CRT witnesses across q in {3, 5, 7, 9, 11, 13} (71, 199, 391, 647, 967, 1351)
    ((71 % 8 = mod8CRTResQ68 3 2 1 2 ∧ (2 ^ (1 + 2) * 71) % 3 ^ 2 = (2 ^ 1 - 1) % 3 ^ 2) ∧
     (199 % 8 = mod8CRTResQ68 5 9 1 1 ∧ (2 ^ (1 + 9) * 199) % 5 ^ 2 = (2 ^ 1 - 1) % 5 ^ 2) ∧
     (391 % 8 = mod8CRTResQ68 7 15 3 1 ∧ (2 ^ (2 + 15) * 391) % 7 ^ 2 = (2 ^ 2 - 1) % 7 ^ 2) ∧
     (647 % 8 = mod8CRTResQ68 9 26 1 2 ∧ (2 ^ (1 + 26) * 647) % 9 ^ 2 = (2 ^ 1 - 1) % 9 ^ 2) ∧
     (967 % 8 = mod8CRTResQ68 11 54 1 2 ∧ (2 ^ (1 + 54) * 967) % 11 ^ 2 = (2 ^ 1 - 1) % 11 ^ 2) ∧
     (1351 % 8 = mod8CRTResQ68 13 77 1 1 ∧ (2 ^ (1 + 77) * 1351) % 13 ^ 2 = (2 ^ 1 - 1) % 13 ^ 2)) ∧
    -- (3a) 3x + 1 trivial {1} exact +1 popcount conservation
    (popcount68 (3 ^ 1 * 1) = popcount68 1 + 1 ∧ popcount68 1 = 1) ∧
    -- (3b) ALL 3 positive 5x + 1 cycles: exact +1 popcount conservation (K = 2, 3, 3) & s_2(5) = 2
    ((2 ^ (3 + 2) * 1 = 5 ^ 2 * 1 + (2 ^ 3 - 1) ∧ popcount68 (5 ^ 2 * 1) = popcount68 1 + 2) ∧
     (2 ^ (4 + 3) * 5 = 5 ^ 3 * 5 + (2 ^ 4 - 1) ∧ popcount68 (5 ^ 3 * 5) = popcount68 5 + 3 ∧
       popcount68 5 = 2) ∧
     (2 ^ (2 + 1) * 41 = 5 ^ 2 * 13 + (2 ^ 2 - 1) ∧ 2 ^ (2 + 2) * 13 = 5 ^ 1 * 41 + (2 ^ 2 - 1) ∧
       popcount68 (5 ^ 2 * 13) = popcount68 41 + 1 ∧ popcount68 (5 ^ 1 * 41) = popcount68 13 + 2)) ∧
    -- (3c) BOTH positive 3x - 1 cycles: exact -1 sign-dual popcount conservation (B = 1, 4) & weight <= 2!
    ((2 ^ (1 + 2) * 1 + (2 ^ 1 - 1) = 3 ^ 2 * 1 ∧ popcount68 (3 ^ 2 * 1) = popcount68 1 + 1) ∧
     (2 ^ (1 + 3) * 5 + (2 ^ 1 - 1) = 3 ^ 4 * 1 ∧ 2 ^ (3 + 4) * 1 + (2 ^ 3 - 1) = 3 ^ 3 * 5 ∧
       popcount68 (3 ^ 4 * 1) = popcount68 5 + 1 ∧ popcount68 (3 ^ 3 * 5) = popcount68 1 + 3 ∧
       popcount68 1 + popcount68 5 = 3)) ∧
    -- (3d) Affine 3x + 5 {23, 37, 29} & Z_(2) rational circuits (3x+1 {5/7}, 2-wave t_0 = 7/5, 7x+1 {-3/11})
    ((3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23) ∧
     (3 * 5 + 7 = 2 * 11 ∧ 3 * 11 + 7 = 8 * 5) ∧
     ((2 ^ 5 - 3 ^ 3) * 7 = 5 * (5 * 2 ^ 1 - 3 ^ 1)) ∧
     (7 * 3 - 11 = 2 * 5 ∧ 7 * 5 - 11 = 8 * 3)) := by
  decide

end Collatz.UniversalBinaryPopcountConservationSignDualitySubThirtyPercentCRTCeilingsAndAllOddQModEightQSquare

end
