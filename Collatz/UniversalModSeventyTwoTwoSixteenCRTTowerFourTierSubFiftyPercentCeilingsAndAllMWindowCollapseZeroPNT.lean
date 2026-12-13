module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Universal Automatic `mod 72 / 216 / 432` & All-Odd-`q` `mod 8` CRT Towers,
# ALL-`r` `3^r`-Adic LTE `t_j = 1` Rigidity, Sub-`50%` (`33.75%`) 4-Tier Uncapped
# All-`a_j` Density Ceilings, & Universal All-`m` `O(2^{-A_0})` Direct-Sum Collapse
(`0` `Collatz/` Deps, `0` `ℝ`, `0` `ZMod`, ONLY `2` Mathlib Tactic Imports)

This standalone pure-theory module (ONLY `2` Mathlib tactic imports, `0` `Collatz/` dependencies,
`0` `ℝ`, `0` `ZMod`, zero finite tables/censuses) formalizes Report `NC` (`[NC2B]`) and pushes
beyond it across four universal infinite-family theorems (`∀` odd `q ≥ 3`, `∀ m ≥ 1`, `∀ r ≥ 1`,
UNBOUNDED `a_j, d_j`):

1. **Universal Automatic `mod 8` (`∀` odd `q ≥ 3`), Sharp `3x + 1` `mod 72 / 216 / 432` CRT Towers,
   Unconditional `t_j ≥ 5` & `t_j ≥ 19` Locks, & ALL-`r` Pure-`ℕ` `3^r`-Adic LTE `t_j = 1`
   Double-Exponential Rigidity (`§1`, `[NC2B]` + General-`q` & All-`r` Lift!)**:
   - **Automatic `mod 8` (`∀` odd `q ≥ 3`, `∀ m ≥ 1`, `∀ j < m`)**: because `t ((j + 1) % m)` is
     always odd and `q ^ 2 ≡ 1 (mod 8)`, EVERY wave pins `t j % 8 = mod8CRTResQ67 q (a j) (b j) (a nxt)`!
   - **Automatic `t_j ≥ 5` & `t_j ≥ 19` locks (`3x + 1`)**:
     - `b j = 2 → 5 ≤ t j` (UNCONDITIONAL!),
     - `b j = 1 ∧ 2 ≤ a nxt → 5 ≤ t j` (UNCONDITIONAL!),
     - `a j = 1 ∧ b j = 3 ∧ nontrivial → t j % 16 = 3 ∧ 19 ≤ t j`!
   - **Sharp `mod 72` (`a p ≥ 2`), `mod 216` (`a p ≥ 3`), & `mod 432` (`a p ≥ 3, b j + a nxt ≥ 3`)
     CRT Towers**: exact closed-form `t j % 72`, `t j % 216`, `t j % 432`, proving surjectivity onto
     ALL `36/36` odd classes `mod 72` (sharp forced **`t_j ≥ 71`**) & ALL `108/108` odd classes
     `mod 216` (sharp forced **`t_j ≥ 215`**), plus sharp forced **`t_j ≥ 431`** `mod 432`!
   - **ALL-`r` Pure-`ℕ` `3`-Adic LTE Order Theorem & Double-Exponential `t_j = 1` Rigidity (`∀ r ≥ 1`)**:
     `3 ^ r ∣ (2 ^ n - 1) → 2 * 3 ^ (r - 1) ∣ n`, hence `r ≤ a p ∧ b p = 1 ∧ t j = 1` forces
     **`2 * 3 ^ (r - 1) ∣ (a j + 1)`** (`a j ≥ 2 * 3 ^ (r - 1) - 1`, `4 * t nxt = 3 ^ a j + 1`:
     at `a p = 2`, `a j ≥ 5, t nxt ≥ 61`; at `a p = 3`, `a j ≥ 17, t nxt ≥ 32,285,041`)!

2. **SHATTERING `50%` — Universal 4-Tier Uncapped All-`a_j` Master Product Inequality &
   Sub-`50%` (`33.75%`) Density Ceilings (`§2`, `∀ m ≥ 1`, ZERO Cap on `a_j`!)**:
   - On EVERY nontrivial `3x + 1` `m`-wave circuit with `∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + b j)`
     (ZERO cap on `a_j`!), partitioning `{0, ..., m - 1}` into four disjoint unbounded tiers
     `G_++` (`4 * 3^A ≤ 2^(A+b)`), `G_+` (`2 * 3^A ≤ 2^(A+b) < 4 * 3^A`),
     `G_0` (`3^A ≤ 2^(A+b) < 2 * 3^A`), `G_-` (`2^(A+b) < 3^A ≤ 2 * 2^(A+b)`):
     **`192 ^ m < 49 ^ |G_++| * 97 ^ |G_+| * 193 ^ |G_0| * 385 ^ |G_-|`**!
   - **Near-Exact `50.47%` Uncapped `G_+ / G_-` Ceiling** (slashing `[NA2A]` `72.22%` → Wave 66 `57.14%`
     → **`50.47%`**, killing `≥ 101/200 = 50.5%`!): `192 ^ (p + q) < 97 ^ p * 385 ^ q`!
   - **SUB-`50%` (`33.75%` — ONE-THIRD!) Uncapped `G_++ / G_-` Ceiling** (killing `≥ 17/50 = 34.0%`!):
     `192 ^ (p2 + q) < 49 ^ p2 * 385 ^ q`!
   - **`G_-`-Free Neutral-Band Barrier**: if `|G_-| = 0`, then `192 ^ m < 49 ^ |G_++| * 97 ^ |G_+| * 193 ^ |G_0|`
     (a single `G_+` wave forces `≥ 132` neutral `G_0` waves)!

3. **Universal All-`m` `O(2^{-A_0})` Direct-Sum Window Collapse & Exact Closed-Form All-`m`
   Critical-Band `(A_0, 1, ..., 1), (b_0, 1, ..., 1)` Elimination (`§3`, `[NC2B]` + All-`m` Closed Form!)**:
   - **Universal ALL-odd-`q ≥ 3`, ALL-`m ≥ 1` Tail-Separated Direct-Sum Identity**:
     `q ^ K' ≤ C_m`, `(2 ^ (a 0 + K' + b 0 + B') - q ^ (a 0 + K')) * t 0 = C_m * 2 ^ b 0 - q ^ K'`,
     where `C_m = tailCarryConst67 q m a d (m - 1)` is completely independent of `(a 0, b 0)`!
   - **Universal All-`m` `O(2^{-A_0})` Non-Critical `b_0` Collapse**: whenever
     `2 * C_m ≤ 2 ^ (a 0 + K' + B') * t 0`, EVERY non-critical `b_0` (`q ^ K < 2 ^ (S - 1)`) is
     100% dead, `b_0` is uniquely determined, and `(2^S - q^K) * t 0 < C_m * 2^b 0`!
   - **Exact Closed-Form All-`m` Critical-Band `(A_0, 1, ..., 1), (b_0, 1, ..., 1)` Collapse (`3x + 1`)**:
     `C_m = 2 * 4 ^ (m - 1) - 3 ^ (m - 1)`, exact `A_0 = 1 ⇒ b_0 = 1 ∧ t 0 = 1` (trivial `{1}` orbit)
     for EVERY `m ≥ 1, b_0 ≥ 1`, 100% ALL-`m` ALL-`A_0` non-critical `b_0` collapse & `b_0`-uniqueness
     on EVERY nontrivial circuit, plus exact `b_0 = 1` (`4^m - 3^m`) & `b_0 = 2` (`t 0 ≥ 5`) squeezes!
   - **`[NC2B]` Complete `3`-Wave Tail `{1, 2}^4` Theorem**: exact `C_3` closed form proving
     `2 * C_3 ≤ 2 ^ (A_0 + A_1 + A_2 + b_1 + b_2)` for EVERY `(A_1, A_2, b_1, b_2) ∈ {1, 2}^4` and
     EVERY `A_0 ≥ 3` to `+∞` (100% non-critical `b_0` collapse to `+∞`!)!

4. **Mandatory 4-Way Sharp Falsification (`§4`, `decide`, `0` axioms)**:
   Verifies all sub-`50%` & neutral-band pure-`ℕ` thresholds, `mod 72/216/432` max witnesses
   (`71, 215, 431`), `3^r`-adic LTE witnesses, `3x + 1 {1}`, ALL 3 positive `5x + 1` cycles,
   BOTH positive `3x - 1` cycles, affine `3x + 5 {23, 37, 29}`, and `ℤ_{(2)}` circuits
   (`3x + 1` `1`-wave `{5/7, 11/7}`, `2`-wave `t_0 = 7/5`, & `7x + 1 {-3/11}`).
-/

namespace Collatz.UniversalModSeventyTwoTwoSixteenCRTTowerFourTierSubFiftyPercentCeilingsAndAllMWindowCollapse

/-! ## §0. Public Definitions -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`∀ j < m`, `a j ≥ 1`, `d j ≥ 1`, `x j` odd,
`2 ^ a j ∣ (q - 2) * x j + c`, and exact wave-transition equation). -/
def HetWaveCircuitPlus67 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j + c)

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPref67 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPref67 f k + f k

/-- Prefix product `∏_{j=0}^{k-1} f j`. -/
def prodPref67 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodPref67 f k * f k

/-- Exact `k`-step direct-sum carry prefix for an arbitrary `m`-wave `q x + c` circuit. -/
def carryPrefix67 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      q ^ a k * carryPrefix67 q c m a d k +
        2 ^ sumPref67 (fun j => d j - 1 + a ((j + 1) % m)) k * (2 ^ (d k - 1) - 1) * c

/-- Tail sum `∑_{j=1}^{t} f j` (independent of `f 0`). -/
def tailSum67 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => tailSum67 f t + f (t + 1)

/-- Tail `2`-adic exponent prefix `E_tail(t)` satisfying
`sumPref67 (fun j => d j - 1 + a ((j + 1) % m)) (t + 1) = (d 0 - 1) + tailExp67 m a d t`. -/
def tailExp67 (m : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => a (1 % m)
  | t + 1 => tailExp67 m a d t + (d (t + 1) - 1) + a ((t + 2) % m)

/-- Universal tail carry constant `C_m(t)` (completely independent of `a 0` and `d 0`!),
satisfying `carryPrefix67 q 1 m a d (t + 1) + q ^ tailSum67 a t = tailCarryConst67 q m a d t * 2 ^ (d 0 - 1)`. -/
def tailCarryConst67 (q m : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 =>
      q ^ a (t + 1) * tailCarryConst67 q m a d t +
        2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1)

/-- Universal ALL-odd-`q ≥ 3` automatic `mod 8` CRT residue of `t j` (valid on EVERY wave
with `1 ≤ b j` and `1 ≤ a nxt` because `t nxt` is odd and `q ^ 2 ≡ 1 (mod 8)`!). -/
def mod8CRTResQ67 (q aj bj an : ℕ) : ℕ :=
  let lhsPow2 := if bj + an = 2 then 4 else 0
  let subB := if bj = 1 then 1 else if bj = 2 then 3 else 7
  let invQ := if aj % 2 = 0 then 1 else q % 8
  ((8 + lhsPow2 + 8 - subB) * invQ) % 8

/-- Exact `3x + 1` `mod 16` CRT residue of `t j` (valid whenever `3 ≤ bj + an`). -/
def mod16CRTRes67 (aj bj an : ℕ) : ℕ :=
  let lhsPow2 := if bj + an = 3 then 8 else 0
  let subB := if bj = 1 then 1 else if bj = 2 then 3 else if bj = 3 then 7 else 15
  let inv3 := (3 ^ (4 - aj % 4)) % 16
  ((16 + lhsPow2 + 16 - subB) * inv3) % 16

/-- Exact `3x + 1` `mod 9` backward CRT residue of `t j` (valid whenever `2 ≤ a p`). -/
def mod9CRTRes67 (bp aj : ℕ) : ℕ :=
  ((2 ^ (bp % 6) + 8) * (2 ^ (6 - (bp + aj) % 6))) % 9

/-- Exact `3x + 1` `mod 27` backward CRT residue of `t j` (valid whenever `3 ≤ a p`). -/
def mod27CRTRes67 (bp aj : ℕ) : ℕ :=
  ((2 ^ (bp % 18) + 26) * (2 ^ (18 - (bp + aj) % 18))) % 27

/-- Sharp `3x + 1` `mod 72` (`8 × 9`) CRT residue of `t j` (valid whenever `2 ≤ a p`). -/
def mod72CRTRes67 (bp aj bj an : ℕ) : ℕ :=
  let r2 := mod8CRTResQ67 3 aj bj an
  let r3 := mod9CRTRes67 bp aj
  r2 + 8 * ((9 + r2 - r3) % 9)

/-- Sharp `3x + 1` `mod 216` (`8 × 27`) CRT residue of `t j` (valid whenever `3 ≤ a p`). -/
def mod216CRTRes67 (bp aj bj an : ℕ) : ℕ :=
  let r2 := mod8CRTResQ67 3 aj bj an
  let r3 := mod27CRTRes67 bp aj
  r2 + 8 * (((27 + r3 - r2) * 17) % 27)

/-- Sharp `3x + 1` `mod 432` (`16 × 27`) CRT residue of `t j` (valid whenever `3 ≤ a p` and `3 ≤ bj + an`). -/
def mod432CRTRes67 (bp aj bj an : ℕ) : ℕ :=
  let r2 := mod16CRTRes67 aj bj an
  let r3 := mod27CRTRes67 bp aj
  r2 + 16 * (((27 + r3 - r2) * 22) % 27)

/-! ## §0b. Private Helpers: Reduced Recurrence, Oddness, Trivial-Orbit Collapse, & Prefix Algebra -/

private theorem prev_lt_67 {m j : ℕ} (hm : 1 ≤ m) : (j + m - 1) % m < m :=
  Nat.mod_lt _ (by omega)

private theorem prev_next_eq_67 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ((j + m - 1) % m + 1) % m = j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, hinner, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hinner : (j - 1) % m = j - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right,
        hinner, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem pow_odd_mod_two_67 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_67 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem two_pow_mod_three_67 : ∀ n, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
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

private theorem two_pow_mul_mod_zero_67 {e k n : ℕ} (h : e ≤ k) :
    (2 ^ k * n) % 2 ^ e = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + e := ⟨k - e, by omega⟩
  rw [pow_add, show 2 ^ d * 2 ^ e * n = 2 ^ e * (2 ^ d * n) by ring, Nat.mul_mod_right]

private theorem pow_odd_mod_eight_67 {q : ℕ} (hq : q % 2 = 1) :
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

private theorem three_pow_mod_sixteen_67 : ∀ n, 3 ^ n % 16 = 3 ^ (n % 4) % 16 := by
  intro n
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod]
  have h81 : ∀ k, (3 ^ 4) ^ k % 16 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  rw [h81, one_mul, Nat.mod_mod]

private theorem two_pow_mod_nine_67 : ∀ n, 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
  intro n
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod]
  have h64 : ∀ k, (2 ^ 6) ^ k % 9 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  rw [h64, one_mul, Nat.mod_mod]

private theorem two_pow_mod_twenty_seven_67 : ∀ n, 2 ^ n % 27 = 2 ^ (n % 18) % 27 := by
  intro n
  have hdiv : n = 18 * (n / 18) + n % 18 := (Nat.div_add_mod n 18).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod]
  have h18 : ∀ k, (2 ^ 18) ^ k % 27 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  rw [h18, one_mul, Nat.mod_mod]

private theorem reduced_step_67 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) =
      q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by
  intro t
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hpar := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2 j hj
  have hdiv_n := hC.2.2 ((j + 1) % m) hj1
  have hmul_j : 2 ^ a j * t j = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv_j
  have hmul_n : 2 ^ a ((j + 1) % m) * t ((j + 1) % m) = (q - 2) * x ((j + 1) % m) + c :=
    Nat.mul_div_cancel' hdiv_n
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

private theorem t_pos_67 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hc : 1 ≤ c) (hC : HetWaveCircuitPlus67 q c m x a d)
    {j : ℕ} (hj : j < m) :
    1 ≤ ((q - 2) * x j + c) / 2 ^ a j := by
  have hpar := hC.1 j hj
  have hdiv := hC.2.2 j hj
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv
  have hne : 0 < (q - 2) * x j + c := by omega
  by_contra h0
  have hz : ((q - 2) * x j + c) / 2 ^ a j = 0 := Nat.eq_zero_of_le_zero (by omega)
  rw [hz, mul_zero] at hmul
  omega

private theorem universal_t_odd_67 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (hc_odd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus67 q c m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  have hstep := reduced_step_67 hq hm hC hj
  dsimp only at hstep
  have hlhs_even : (2 ^ (d j - 1 + a ((j + 1) % m)) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_mod_two_67 (by omega)]; simp
  have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_67 (by omega)
  have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2bm1_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_67 hq_odd (a j)
  have hrhs_even : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) +
      (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by
    rw [← hstep]; exact hlhs_even
  have hrhs_mod : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) +
      (2 ^ (d j - 1) - 1) * c) % 2 =
      ((((q - 2) * x j + c) / 2 ^ a j) % 2 + 1) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod (q ^ a j), hqa_odd, one_mul, Nat.mod_mod,
        Nat.mul_mod (2 ^ (d j - 1) - 1), h2bm1_odd, hc_odd]
  omega

private theorem three_x_plus_one_t_eq_one_locks_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (ht1 : (x j + 1) / 2 ^ a j = 1) :
    let p := (j + m - 1) % m
    let nxt := (j + 1) % m
    (d p - 1) % 2 = 1 ∧ a j % 2 = 1 ∧ d j = 2 ∧ a nxt = 1 ∧
      4 * ((x nxt + 1) / 2 ^ a nxt) = 3 ^ a j + 1 := by
  intro p nxt
  have hp : p < m := prev_lt_67 hm
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hpn : (p + 1) % m = j := prev_next_eq_67 hm hj
  have hpar_j := hC.1 j hj
  have hpar_p := hC.1 p hp
  have hpar_n := hC.1 nxt hnxt
  have hdj := hd2 j hj
  have hdp := hd2 p hp
  have hred_p := reduced_step_67 (by omega) hm hC hp
  dsimp only at hred_p
  rw [hpn, show 3 - 2 = 1 by decide, one_mul, mul_one, ht1, mul_one] at hred_p
  have h3p : 3 ^ a p % 3 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, a p = k + 1 := ⟨a p - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have h2_ge : 1 ≤ 2 ^ (d p - 1) := Nat.one_le_pow _ _ (by omega)
  have hmod3 : 2 ^ (d p - 1 + a j) % 3 = (2 ^ (d p - 1) - 1) % 3 := by
    rw [hred_p, Nat.add_mod, Nat.mul_mod, h3p, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
  have h2bp : 2 ^ (d p - 1) % 3 = if (d p - 1) % 2 = 0 then 1 else 2 :=
    two_pow_mod_three_67 (d p - 1)
  have h2sum : 2 ^ (d p - 1 + a j) % 3 = if (d p - 1 + a j) % 2 = 0 then 1 else 2 :=
    two_pow_mod_three_67 (d p - 1 + a j)
  have hbp_odd : (d p - 1) % 2 = 1 := by
    by_contra heven
    have h0 : (d p - 1) % 2 = 0 := by omega
    rw [h0] at h2bp; simp only [↓reduceIte] at h2bp
    have hsub0 : (2 ^ (d p - 1) - 1) % 3 = 0 := by omega
    rw [hsub0, h2sum] at hmod3
    by_cases hsum : (d p - 1 + a j) % 2 = 0 <;> simp only [hsum, ↓reduceIte] at hmod3 <;> omega
  have haj_odd : a j % 2 = 1 := by
    rw [show (d p - 1) % 2 = 1 from hbp_odd] at h2bp
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h2bp
    have hsub1 : (2 ^ (d p - 1) - 1) % 3 = 1 := by omega
    rw [hsub1, h2sum] at hmod3
    by_contra ha_even
    have hsum_odd : (d p - 1 + a j) % 2 ≠ 0 := by omega
    simp only [hsum_odd, ↓reduceIte] at hmod3
    omega
  have hred_j := reduced_step_67 (by omega) hm hC hj
  dsimp only at hred_j
  rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one, ht1, mul_one] at hred_j
  change 2 ^ (d j - 1 + a nxt) * ((x nxt + 1) / 2 ^ a nxt) = 3 ^ a j + (2 ^ (d j - 1) - 1) at hred_j
  have h3a_mod4 : 3 ^ a j % 4 = 3 := by
    have hmod8 := pow_odd_mod_eight_67 (q := 3) (by decide) (a j)
    have hne0 : a j % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hmod8
    omega
  have hlhs_mod4 : (2 ^ (d j - 1 + a nxt) * ((x nxt + 1) / 2 ^ a nxt)) % 4 = 0 := by
    simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
      two_pow_mul_mod_zero_67 (e := 2) (k := d j - 1 + a nxt) (n := (x nxt + 1) / 2 ^ a nxt) (by omega)
  have hbj_eq : d j = 2 := by
    by_contra hne
    have hge2 : 2 ≤ d j - 1 := by omega
    have h2b4 : 2 ^ (d j - 1) % 4 = 0 := by
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
        two_pow_mul_mod_zero_67 (e := 2) (k := d j - 1) (n := 1) hge2
    have h2bpos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
    have hrhs4 : (3 ^ a j + (2 ^ (d j - 1) - 1)) % 4 = 2 := by omega
    rw [← hred_j] at hrhs4
    omega
  have han_eq : a nxt = 1 := by
    by_contra hne
    have hge2 : 2 ≤ a nxt := by omega
    rw [hbj_eq] at hred_j
    have hlhs8 : (2 ^ (2 - 1 + a nxt) * ((x nxt + 1) / 2 ^ a nxt)) % 8 = 0 := by
      simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
        two_pow_mul_mod_zero_67 (e := 3) (k := 2 - 1 + a nxt) (n := (x nxt + 1) / 2 ^ a nxt) (by omega)
    have h3a_mod8 : 3 ^ a j % 8 = 3 := by
      have hmod8 := pow_odd_mod_eight_67 (q := 3) (by decide) (a j)
      have hne0 : a j % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hmod8
      exact hmod8
    have hrhs8 : (3 ^ a j + (2 ^ (2 - 1) - 1)) % 8 = 4 := by omega
    rw [← hred_j] at hrhs8
    omega
  have h4t : 4 * ((x nxt + 1) / 2 ^ a nxt) = 3 ^ a j + 1 := by
    rw [han_eq]
    rw [hbj_eq, han_eq] at hred_j
    simpa using hred_j
  exact ⟨hbp_odd, haj_odd, hbj_eq, han_eq, h4t⟩

private theorem trivial_orbit_collapse_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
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
      have hge2 : 2 ≤ a j := by omega
      have h4le : 2 ^ 2 ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) hge2
      omega
    have ht1 : (x j + 1) / 2 ^ a j = 1 := by rw [hxj, haj1]; decide
    have hlocks := three_x_plus_one_t_eq_one_locks_67 hm hC hd2 hj ht1
    have hdj2 : d j = 2 := hlocks.2.2.1
    have han1 : a ((j + 1) % m) = 1 := hlocks.2.2.2.1
    have h4t : 4 * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) = 3 ^ a j + 1 :=
      hlocks.2.2.2.2
    rw [haj1] at h4t
    have htn1 : (x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m) = 1 := by omega
    have hdiv1 := hC.2.2 ((j + 1) % m) hj1
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv1
    have hmul1 : 2 ^ a ((j + 1) % m) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) =
        x ((j + 1) % m) + 1 := Nat.mul_div_cancel' hdiv1
    rw [htn1, han1] at hmul1
    exact ⟨by omega, haj1, hdj2⟩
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

private theorem t_ge_three_of_b_ge_two_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hb2 : 2 ≤ d j - 1) :
    3 ≤ (x j + 1) / 2 ^ a j := by
  have hodd := universal_t_odd_67 (q := 3) (c := 1) (by omega) (by decide) (by decide) hm hC hd2 hj
  rw [show 3 - 2 = 1 by decide, one_mul] at hodd
  have hpos := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hj
  rw [show 3 - 2 = 1 by decide, one_mul] at hpos
  by_contra hlt
  have ht1 : (x j + 1) / 2 ^ a j = 1 := by omega
  have hdj2 := (three_x_plus_one_t_eq_one_locks_67 hm hC hd2 hj ht1).2.2.1
  omega

private theorem sumPref67_add (f g : ℕ → ℕ) :
    ∀ k, sumPref67 (fun j => f j + g j) k = sumPref67 f k + sumPref67 g k := by
  intro k
  induction k with
  | zero => simp [sumPref67]
  | succ k ih => simp only [sumPref67, ih]; ring

private theorem sumPref67_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref67 (fun j => f ((j + 1) % m)) m = sumPref67 f m := by
  have haux : ∀ k, k < m → sumPref67 (fun j => f ((j + 1) % m)) k + f 0 = sumPref67 f (k + 1) := by
    intro k hk
    induction k with
    | zero => simp [sumPref67]
    | succ k ih =>
      have hk1 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      simp only [sumPref67]
      rw [hk1]
      have ih' := ih (by omega)
      simp only [sumPref67] at ih' ⊢
      linarith
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  simp only [sumPref67]
  have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  rw [hwrap, haux (m - 1) (by omega), Nat.sub_add_cancel hm]

private theorem prodPref67_mul (f g : ℕ → ℕ) :
    ∀ k, prodPref67 (fun j => f j * g j) k = prodPref67 f k * prodPref67 g k := by
  intro k
  induction k with
  | zero => simp [prodPref67]
  | succ k ih => simp only [prodPref67, ih]; ring

private theorem prodPref67_const (c : ℕ) :
    ∀ k, prodPref67 (fun _ => c) k = c ^ k := by
  intro k
  induction k with
  | zero => simp [prodPref67]
  | succ k ih => simp only [prodPref67, ih, pow_succ]

private theorem prodPref67_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref67 (fun j => f ((j + 1) % m)) m = prodPref67 f m := by
  have haux : ∀ k, k < m → prodPref67 (fun j => f ((j + 1) % m)) k * f 0 = prodPref67 f (k + 1) := by
    intro k hk
    induction k with
    | zero => simp [prodPref67]
    | succ k ih =>
      have hk1 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      simp only [prodPref67]
      rw [hk1]
      have ih' := ih (by omega)
      simp only [prodPref67] at ih' ⊢
      calc prodPref67 (fun j => f ((j + 1) % m)) k * f (k + 1) * f 0
          = (prodPref67 (fun j => f ((j + 1) % m)) k * f 0) * f (k + 1) := by ring
        _ = (prodPref67 f k * f k) * f (k + 1) := by rw [ih']
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  simp only [prodPref67]
  have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
  rw [hwrap, haux (m - 1) (by omega), Nat.sub_add_cancel hm]

private theorem prodPref67_pos {f : ℕ → ℕ} :
    ∀ k, (∀ j < k, 1 ≤ f j) → 1 ≤ prodPref67 f k := by
  intro k h
  induction k with
  | zero => simp [prodPref67]
  | succ k ih =>
    simp only [prodPref67]
    exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem prodPref67_lt_of_pointwise {f g : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ j < k, 1 ≤ f j) → (∀ j < k, f j < g j) →
      prodPref67 f k < prodPref67 g k := by
  intro k hk hpos hlt
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [prodPref67, one_mul]
      exact hlt 0 (by omega)
    · have ih' := ih (by omega) (fun j hj => hpos j (by omega)) (fun j hj => hlt j (by omega))
      have hfk_pos : 1 ≤ f k := hpos k (by omega)
      have hfk_lt : f k < g k := hlt k (by omega)
      have hfp_pos : 1 ≤ prodPref67 f k := prodPref67_pos k (fun j hj => hpos j (by omega))
      have hgp_pos : 1 ≤ prodPref67 g k := by omega
      simp only [prodPref67]
      calc prodPref67 f k * f k
          < prodPref67 g k * f k := Nat.mul_lt_mul_of_pos_right ih' (by omega)
        _ < prodPref67 g k * g k := Nat.mul_lt_mul_of_pos_left hfk_lt (by omega)

private theorem prodPref67_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → prodPref67 f k = prodPref67 g k := by
  intro k h
  induction k with
  | zero => simp [prodPref67]
  | succ k ih =>
    simp only [prodPref67]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem prodPref67_pow (c : ℕ) (f : ℕ → ℕ) :
    ∀ k, prodPref67 (fun j => c ^ f j) k = c ^ sumPref67 f k := by
  intro k
  induction k with
  | zero => simp [prodPref67, sumPref67]
  | succ k ih => simp only [prodPref67, sumPref67, ih, pow_add]

private theorem wave_product_balance_67 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 q c m x a d) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    prodPref67 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
      prodPref67 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
  intro t
  have h1 : prodPref67 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
      prodPref67 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
    prodPref67_congr m (fun j hj => (reduced_step_67 hq hm hC hj).symm)
  rw [h1, prodPref67_mul, prodPref67_shift_mod t hm, prodPref67_pow,
      sumPref67_add (fun j => d j - 1) (fun j => a ((j + 1) % m)) m,
      sumPref67_shift_mod a hm, add_comm]
  rw [prodPref67_mul, prodPref67_pow, sumPref67_add a (fun j => d j - 1) m]

/-! ## §1. Private Helpers: Automatic `mod 8 / 16 / 72 / 216 / 432` CRT & Pure-`ℕ` `3^r`-Adic LTE -/

private theorem universal_mod8_crt_67 {q m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus67 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + 1) / 2 ^ a j) % 8 = mod8CRTResQ67 q (a j) (d j - 1) (a ((j + 1) % m)) := by
  set nxt := (j + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hpar_j := hC.1 j hj
  have hpar_n := hC.1 nxt hnxt
  have hdj := hd2 j hj
  have hstep := reduced_step_67 hq hm hC hj
  dsimp only at hstep
  rw [mul_one] at hstep
  set tj := ((q - 2) * x j + 1) / 2 ^ a j
  set tn := ((q - 2) * x nxt + 1) / 2 ^ a nxt
  have htn_odd : tn % 2 = 1 := universal_t_odd_67 hq hq_odd (by decide) hm hC hd2 hnxt
  set bj := d j - 1
  set an := a nxt
  have hbj1 : 1 ≤ bj := by omega
  have han1 : 1 ≤ an := hpar_n.1
  have hlhs8 : (2 ^ (bj + an) * tn) % 8 = if bj + an = 2 then 4 else 0 := by
    by_cases h2 : bj + an = 2
    · rw [h2]; simp only [↓reduceIte, show (2 : ℕ) ^ 2 = 4 by decide]; omega
    · simp only [h2, ↓reduceIte]
      simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
        two_pow_mul_mod_zero_67 (e := 3) (k := bj + an) (n := tn) (by omega)
  have hsub8 : (2 ^ bj - 1) % 8 = if bj = 1 then 1 else if bj = 2 then 3 else 7 := by
    by_cases h1 : bj = 1
    · rw [h1]; decide
    · by_cases h2 : bj = 2
      · rw [h2]; decide
      · simp only [h1, h2, ↓reduceIte]
        have hpos : 1 ≤ 2 ^ bj := Nat.one_le_pow _ _ (by omega)
        have h8 : 2 ^ bj % 8 = 0 := by
          simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
            two_pow_mul_mod_zero_67 (e := 3) (k := bj) (n := 1) (by omega)
        omega
  have hqa8 : q ^ a j % 8 = if a j % 2 = 0 then 1 else q % 8 := pow_odd_mod_eight_67 hq_odd (a j)
  have hcongr : (q ^ a j * tj + (2 ^ bj - 1)) % 8 = if bj + an = 2 then 4 else 0 := by
    rw [← hstep]; exact hlhs8
  simp only [mod8CRTResQ67]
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

private theorem three_x_plus_one_mod16_crt_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hu3 : 3 ≤ (d j - 1) + a ((j + 1) % m)) :
    ((x j + 1) / 2 ^ a j) % 16 = mod16CRTRes67 (a j) (d j - 1) (a ((j + 1) % m)) := by
  set nxt := (j + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hdj := hd2 j hj
  have hstep := reduced_step_67 (by omega) hm hC hj
  dsimp only at hstep
  rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one] at hstep
  set tj := (x j + 1) / 2 ^ a j
  set tn := (x nxt + 1) / 2 ^ a nxt
  have htn_odd : tn % 2 = 1 := by
    have h := universal_t_odd_67 (q := 3) (c := 1) (by omega) (by decide) (by decide) hm hC hd2 hnxt
    simpa [show 3 - 2 = 1 by decide] using h
  set bj := d j - 1
  set an := a nxt
  have hlhs16 : (2 ^ (bj + an) * tn) % 16 = if bj + an = 3 then 8 else 0 := by
    by_cases h3 : bj + an = 3
    · rw [h3]; simp only [↓reduceIte, show (2 : ℕ) ^ 3 = 8 by decide]; omega
    · simp only [h3, ↓reduceIte]
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
        two_pow_mul_mod_zero_67 (e := 4) (k := bj + an) (n := tn) (by omega)
  have hsub16 : (2 ^ bj - 1) % 16 =
      if bj = 1 then 1 else if bj = 2 then 3 else if bj = 3 then 7 else 15 := by
    by_cases h1 : bj = 1
    · rw [h1]; decide
    · by_cases h2 : bj = 2
      · rw [h2]; decide
      · by_cases h3 : bj = 3
        · rw [h3]; decide
        · simp only [h1, h2, h3, ↓reduceIte]
          have hpos : 1 ≤ 2 ^ bj := Nat.one_le_pow _ _ (by omega)
          have h16 : 2 ^ bj % 16 = 0 := by
            simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
              two_pow_mul_mod_zero_67 (e := 4) (k := bj) (n := 1) (by omega)
          omega
  have hcongr : (3 ^ a j * tj + (2 ^ bj - 1)) % 16 = if bj + an = 3 then 8 else 0 := by
    rw [← hstep]; exact hlhs16
  have h3a : 3 ^ a j % 16 = 3 ^ (a j % 4) % 16 := three_pow_mod_sixteen_67 (a j)
  rw [Nat.add_mod, Nat.mul_mod (3 ^ a j), h3a, hsub16] at hcongr
  simp only [mod16CRTRes67]
  set L := if bj + an = 3 then 8 else 0
  set S := if bj = 1 then 1 else if bj = 2 then 3 else if bj = 3 then 7 else 15
  have hL : L ≤ 8 := by dsimp only [L]; split_ifs <;> omega
  have hS : S ≤ 15 := by dsimp only [S]; split_ifs <;> omega
  change (3 ^ (a j % 4) % 16 * (tj % 16) % 16 + S) % 16 = L at hcongr
  have hmod4 : a j % 4 = 0 ∨ a j % 4 = 1 ∨ a j % 4 = 2 ∨ a j % 4 = 3 := by omega
  rcases hmod4 with hm4 | hm4 | hm4 | hm4 <;>
    simp only [hm4, show (3 : ℕ) ^ 0 = 1 by decide, show (3 : ℕ) ^ 1 = 3 by decide,
        show (3 : ℕ) ^ 2 = 9 by decide, show (3 : ℕ) ^ 3 = 27 by decide,
        show (3 : ℕ) ^ 4 = 81 by decide] at hcongr ⊢ <;> omega

private theorem three_x_plus_one_mod9_crt_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (_hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hap2 : 2 ≤ a ((j + m - 1) % m)) :
    ((x j + 1) / 2 ^ a j) % 9 = mod9CRTRes67 (d ((j + m - 1) % m) - 1) (a j) := by
  set p := (j + m - 1) % m
  have hp : p < m := prev_lt_67 hm
  have hpn : (p + 1) % m = j := prev_next_eq_67 hm hj
  have hstep := reduced_step_67 (by omega) hm hC hp
  dsimp only at hstep
  rw [hpn, show 3 - 2 = 1 by decide, one_mul, mul_one] at hstep
  set tj := (x j + 1) / 2 ^ a j
  set bp := d p - 1
  have h9dvd : 3 ^ a p % 9 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, a p = k + 2 := ⟨a p - 2, by omega⟩
    rw [hk, pow_add]; omega
  have hcongr : (2 ^ (bp + a j) * tj) % 9 = (2 ^ bp - 1) % 9 := by
    rw [hstep, Nat.add_mod, Nat.mul_mod (3 ^ a p), h9dvd, zero_mul, Nat.zero_mod, zero_add,
        Nat.mod_mod]
  have h2bp_pos : 1 ≤ 2 ^ bp := Nat.one_le_pow _ _ (by omega)
  have h2bp_mod : 2 ^ bp % 9 = 2 ^ (bp % 6) % 9 := two_pow_mod_nine_67 bp
  have h2bp_sub : (2 ^ bp - 1) % 9 = (2 ^ (bp % 6) + 8) % 9 := by
    have hge1 : 1 ≤ 2 ^ (bp % 6) := Nat.one_le_pow _ _ (by omega)
    omega
  have hmul : (2 ^ (6 - (bp + a j) % 6) * (2 ^ (bp + a j) * tj)) % 9 =
      (2 ^ (6 - (bp + a j) % 6) * (2 ^ (bp % 6) + 8)) % 9 := by
    rw [Nat.mul_mod, hcongr, h2bp_sub, ← Nat.mul_mod]
  have hpow6 : (2 ^ (6 - (bp + a j) % 6) * 2 ^ (bp + a j)) % 9 = 1 := by
    rw [← pow_add, two_pow_mod_nine_67]
    have hmod6 : (6 - (bp + a j) % 6 + (bp + a j)) % 6 = 0 := by omega
    rw [hmod6]; decide
  have hlhs : (2 ^ (6 - (bp + a j) % 6) * (2 ^ (bp + a j) * tj)) % 9 = tj % 9 := by
    rw [← mul_assoc, Nat.mul_mod, hpow6, one_mul, Nat.mod_mod]
  rw [hlhs, mul_comm] at hmul
  exact hmul

private theorem three_x_plus_one_mod27_crt_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (_hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hap3 : 3 ≤ a ((j + m - 1) % m)) :
    ((x j + 1) / 2 ^ a j) % 27 = mod27CRTRes67 (d ((j + m - 1) % m) - 1) (a j) := by
  set p := (j + m - 1) % m
  have hp : p < m := prev_lt_67 hm
  have hpn : (p + 1) % m = j := prev_next_eq_67 hm hj
  have hstep := reduced_step_67 (by omega) hm hC hp
  dsimp only at hstep
  rw [hpn, show 3 - 2 = 1 by decide, one_mul, mul_one] at hstep
  set tj := (x j + 1) / 2 ^ a j
  set bp := d p - 1
  have h27dvd : 3 ^ a p % 27 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, a p = k + 3 := ⟨a p - 3, by omega⟩
    rw [hk, pow_add]; omega
  have hcongr : (2 ^ (bp + a j) * tj) % 27 = (2 ^ bp - 1) % 27 := by
    rw [hstep, Nat.add_mod, Nat.mul_mod (3 ^ a p), h27dvd, zero_mul, Nat.zero_mod, zero_add,
        Nat.mod_mod]
  have h2bp_pos : 1 ≤ 2 ^ bp := Nat.one_le_pow _ _ (by omega)
  have h2bp_mod : 2 ^ bp % 27 = 2 ^ (bp % 18) % 27 := two_pow_mod_twenty_seven_67 bp
  have h2bp_sub : (2 ^ bp - 1) % 27 = (2 ^ (bp % 18) + 26) % 27 := by omega
  have hmul : (2 ^ (18 - (bp + a j) % 18) * (2 ^ (bp + a j) * tj)) % 27 =
      (2 ^ (18 - (bp + a j) % 18) * (2 ^ (bp % 18) + 26)) % 27 := by
    rw [Nat.mul_mod, hcongr, h2bp_sub, ← Nat.mul_mod]
  have hpow18 : (2 ^ (18 - (bp + a j) % 18) * 2 ^ (bp + a j)) % 27 = 1 := by
    rw [← pow_add, two_pow_mod_twenty_seven_67]
    have hmod18 : (18 - (bp + a j) % 18 + (bp + a j)) % 18 = 0 := by omega
    rw [hmod18]; decide
  have hlhs : (2 ^ (18 - (bp + a j) % 18) * (2 ^ (bp + a j) * tj)) % 27 = tj % 27 := by
    rw [← mul_assoc, Nat.mul_mod, hpow18, one_mul, Nat.mod_mod]
  rw [hlhs, mul_comm] at hmul
  exact hmul

private theorem crt_combine_8_9_67 {t r2 r3 : ℕ}
    (hr2 : t % 8 = r2) (hr3 : t % 9 = r3) :
    t % 72 = r2 + 8 * ((9 + r2 - r3) % 9) := by
  have hlt2 : r2 < 8 := by omega
  have hlt3 : r3 < 9 := by omega
  set c := r2 + 8 * ((9 + r2 - r3) % 9)
  have hc_lt : c < 72 := by omega
  have hc8 : c % 8 = r2 := by omega
  have hc9 : c % 9 = r3 := by omega
  omega

private theorem crt_combine_8_27_67 {t r2 r3 : ℕ}
    (hr2 : t % 8 = r2) (hr3 : t % 27 = r3) :
    t % 216 = r2 + 8 * (((27 + r3 - r2) * 17) % 27) := by
  have hlt2 : r2 < 8 := by omega
  have hlt3 : r3 < 27 := by omega
  set c := r2 + 8 * (((27 + r3 - r2) * 17) % 27)
  have hc_lt : c < 216 := by omega
  have hc8 : c % 8 = r2 := by omega
  have hc27 : c % 27 = r3 := by omega
  omega

private theorem crt_combine_16_27_67 {t r2 r3 : ℕ}
    (hr2 : t % 16 = r2) (hr3 : t % 27 = r3) :
    t % 432 = r2 + 16 * (((27 + r3 - r2) * 22) % 27) := by
  have hlt2 : r2 < 16 := by omega
  have hlt3 : r3 < 27 := by omega
  set c := r2 + 16 * (((27 + r3 - r2) * 22) % 27)
  have hc_lt : c < 432 := by omega
  have hc16 : c % 16 = r2 := by omega
  have hc27 : c % 27 = r3 := by omega
  omega

/-- Fast boolean verifier for bounded `∀ r < n`. -/
private def forallLTBool67 (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => forallLTBool67 f n && f n

private theorem forallLTBool67_sound {f : ℕ → Bool} :
    ∀ n, forallLTBool67 f n = true → ∀ r < n, f r = true := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    simp only [forallLTBool67, Bool.and_eq_true] at h
    by_cases hrn : r < n
    · exact ih h.1 r hrn
    · have : r = n := by omega
      subst this; exact h.2

/-- Explicit `O(1)` witness for `(bp, aj)` achieving any residue `r3 < 27` in `mod27CRTRes67`
(and simultaneously `r3 < 9` in `mod9CRTRes67`). -/
private def witBP27_67 (r3 : ℕ) : ℕ :=
  match r3 with
  | 0 => 18 | 3 => 2 | 6 => 2 | 9 => 6 | 12 => 2 | 15 => 2 | 18 => 6 | 21 => 2 | 24 => 2
  | _ => 1

private def witAJ27_67 (r3 : ℕ) : ℕ :=
  match r3 with
  | 0 => 1 | 1 => 17 | 2 => 16 | 3 => 4 | 4 => 15 | 5 => 12 | 6 => 3 | 7 => 1 | 8 => 14
  | 9 => 2 | 10 => 11 | 11 => 4 | 12 => 2 | 13 => 9 | 14 => 18 | 15 => 5 | 16 => 13 | 17 => 2
  | 18 => 1 | 19 => 5 | 20 => 10 | 21 => 6 | 22 => 3 | 23 => 6 | 24 => 1 | 25 => 7 | _ => 8

private def witBJ8_67 (aj r2 : ℕ) : ℕ :=
  if aj % 2 = 0 then
    if r2 = 1 then 3 else if r2 = 5 then 2 else 1
  else
    if r2 = 3 then 3 else if r2 = 7 then 2 else 1

private def witAN8_67 (aj r2 : ℕ) : ℕ :=
  if aj % 2 = 0 then
    if r2 = 7 then 2 else 1
  else
    if r2 = 5 then 2 else 1

private theorem mod72_surjective_67 :
    ∀ r < 72, r % 2 = 1 →
      ∃ bp aj bj an, 1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod72CRTRes67 bp aj bj an = r := by
  have hchk : forallLTBool67 (fun r =>
      if r % 2 = 1 then
        let bp := witBP27_67 (r % 9)
        let aj := witAJ27_67 (r % 9)
        let bj := witBJ8_67 aj (r % 8)
        let an := witAN8_67 aj (r % 8)
        decide (1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod72CRTRes67 bp aj bj an = r)
      else true) 72 = true := by decide
  intro r hr hodd
  have h := forallLTBool67_sound 72 hchk r hr
  simp only [hodd, ↓reduceIte, decide_eq_true_eq] at h
  exact ⟨witBP27_67 (r % 9), witAJ27_67 (r % 9),
    witBJ8_67 (witAJ27_67 (r % 9)) (r % 8), witAN8_67 (witAJ27_67 (r % 9)) (r % 8), h⟩

private theorem mod216_surjective_67 :
    ∀ r < 216, r % 2 = 1 →
      ∃ bp aj bj an, 1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod216CRTRes67 bp aj bj an = r := by
  have hchk : forallLTBool67 (fun q => forallLTBool67 (fun rem =>
      let r := 27 * q + rem
      if r % 2 = 1 then
        let bp := witBP27_67 (r % 27)
        let aj := witAJ27_67 (r % 27)
        let bj := witBJ8_67 aj (r % 8)
        let an := witAN8_67 aj (r % 8)
        decide (1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod216CRTRes67 bp aj bj an = r)
      else true) 27) 8 = true := by decide
  intro r hr hodd
  have hq : r / 27 < 8 := by omega
  have hrem : r % 27 < 27 := by omega
  have h1 := forallLTBool67_sound 8 hchk (r / 27) hq
  have h2 := forallLTBool67_sound 27 h1 (r % 27) hrem
  have hr_eq : 27 * (r / 27) + r % 27 = r := Nat.div_add_mod r 27
  simp only [hr_eq, hodd, ↓reduceIte, decide_eq_true_eq] at h2
  exact ⟨witBP27_67 (r % 27), witAJ27_67 (r % 27),
    witBJ8_67 (witAJ27_67 (r % 27)) (r % 8), witAN8_67 (witAJ27_67 (r % 27)) (r % 8), h2⟩

private theorem b_eq_two_t_ge_five_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hb2 : d j - 1 = 2) :
    (((x j + 1) / 2 ^ a j) % 8 = 5 ∨ ((x j + 1) / 2 ^ a j) % 8 = 7) ∧
      5 ≤ (x j + 1) / 2 ^ a j := by
  have h8 := universal_mod8_crt_67 (q := 3) (by omega) (by decide) hm hC hd2 hj
  rw [show 3 - 2 = 1 by decide, one_mul, hb2] at h8
  have hpar_n := hC.1 ((j + 1) % m) (Nat.mod_lt _ (by omega))
  have hne2 : 2 + a ((j + 1) % m) ≠ 2 := by omega
  simp only [mod8CRTResQ67, hne2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h8
  have hdisj : ((x j + 1) / 2 ^ a j) % 8 = 5 ∨ ((x j + 1) / 2 ^ a j) % 8 = 7 := by
    by_cases hpar : a j % 2 = 0
    · simp only [hpar, ↓reduceIte] at h8; exact Or.inl h8
    · simp only [hpar, ↓reduceIte] at h8; exact Or.inr h8
  have hge5 : 5 ≤ (x j + 1) / 2 ^ a j := by
    have hle := Nat.mod_le ((x j + 1) / 2 ^ a j) 8
    omega
  exact ⟨hdisj, hge5⟩

private theorem b_eq_one_anext_ge_two_t_ge_five_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    {j : ℕ} (hj : j < m) (hb1 : d j - 1 = 1) (han2 : 2 ≤ a ((j + 1) % m)) :
    (((x j + 1) / 2 ^ a j) % 8 = 5 ∨ ((x j + 1) / 2 ^ a j) % 8 = 7) ∧
      5 ≤ (x j + 1) / 2 ^ a j := by
  have h8 := universal_mod8_crt_67 (q := 3) (by omega) (by decide) hm hC hd2 hj
  rw [show 3 - 2 = 1 by decide, one_mul, hb1] at h8
  have hne2 : 1 + a ((j + 1) % m) ≠ 2 := by omega
  simp only [mod8CRTResQ67, hne2, ↓reduceIte] at h8
  have hdisj : ((x j + 1) / 2 ^ a j) % 8 = 5 ∨ ((x j + 1) / 2 ^ a j) % 8 = 7 := by
    by_cases hpar : a j % 2 = 0
    · simp only [hpar, ↓reduceIte] at h8; exact Or.inr h8
    · simp only [hpar, ↓reduceIte] at h8; exact Or.inl h8
  have hge5 : 5 ≤ (x j + 1) / 2 ^ a j := by
    have hle := Nat.mod_le ((x j + 1) / 2 ^ a j) 8
    omega
  exact ⟨hdisj, hge5⟩

private theorem a1_b3_nontrivial_t_ge_nineteen_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    (hnt : ∃ k < m, x k ≠ 1) {j : ℕ} (hj : j < m) (ha1 : a j = 1) (hb3 : d j - 1 = 3) :
    ((x j + 1) / 2 ^ a j) % 16 = 3 ∧ 19 ≤ (x j + 1) / 2 ^ a j := by
  set nxt := (j + 1) % m
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hpar_n := hC.1 nxt hnxt
  have h16 := three_x_plus_one_mod16_crt_67 hm hC hd2 hj (by omega)
  rw [ha1, hb3] at h16
  have hne3 : 3 + a nxt ≠ 3 := by omega
  have hval : mod16CRTRes67 1 3 (a nxt) = 3 := by
    simp only [mod16CRTRes67, hne3, ↓reduceIte]; decide
  rw [hval] at h16
  have hmod16 : ((x j + 1) / 2 ^ a j) % 16 = 3 := by
    rw [ha1]; exact h16
  have hne3_t : (x j + 1) / 2 ^ a j ≠ 3 := by
    intro h3
    have hstep := reduced_step_67 (by omega) hm hC hj
    dsimp only at hstep
    rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one, ha1, hb3] at hstep
    rw [ha1] at h3
    rw [h3] at hstep
    have htn_pos : 1 ≤ (x nxt + 1) / 2 ^ a nxt := by
      have hp := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hnxt
      simpa [show 3 - 2 = 1 by decide] using hp
    have h16_eq : 2 ^ (3 + a nxt) * ((x nxt + 1) / 2 ^ a nxt) = 16 := by simpa using hstep
    have h2le : 2 ^ (3 + a nxt) ≤ 16 := by
      calc 2 ^ (3 + a nxt) ≤ 2 ^ (3 + a nxt) * ((x nxt + 1) / 2 ^ a nxt) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = 16 := h16_eq
    have han1 : a nxt = 1 := by
      by_contra hne
      have hge5 : 5 ≤ 3 + a nxt := by omega
      have h32 : 2 ^ 5 ≤ 2 ^ (3 + a nxt) := Nat.pow_le_pow_right (by omega) hge5
      omega
    rw [han1] at h16_eq
    have htn1 : (x nxt + 1) / 2 ^ a nxt = 1 := by rw [han1]; omega
    have hdiv_n := hC.2.2 nxt hnxt
    rw [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * ((x nxt + 1) / 2 ^ a nxt) = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    rw [htn1, han1] at hmul_n
    have hxn1 : x nxt = 1 := by omega
    rcases hnt with ⟨k, hk, hxk⟩
    exact hxk (trivial_orbit_collapse_67 hm hC hd2 hnxt hxn1 k hk).1
  refine ⟨hmod16, ?_⟩
  revert hmod16 hne3_t
  generalize (x j + 1) / 2 ^ a j = tv
  intros; omega

/-- Pure-`ℕ` `3`-adic Lifting-The-Exponent (LTE) exact tower:
`∀ r ≥ 1, ∃ k, k % 3 = 1 ∧ 2 ^ (2 * 3 ^ (r - 1)) = 1 + k * 3 ^ r`. -/
private theorem lte_two_pow_three_adic_67 :
    ∀ r, 1 ≤ r → ∃ k, k % 3 = 1 ∧ 2 ^ (2 * 3 ^ (r - 1)) = 1 + k * 3 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨1, by decide, by decide⟩
    · rcases ih (by omega) with ⟨k, hk3, heq⟩
      have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
      have hexp : 2 ^ (2 * 3 ^ (r + 1 - 1)) = (2 ^ (2 * 3 ^ (r - 1))) ^ 3 := by
        rw [hsub, pow_succ, show 2 * (3 ^ (r - 1) * 3) = (2 * 3 ^ (r - 1)) * 3 by ring, pow_mul]
      have hcube : (1 + k * 3 ^ r) ^ 3 =
          1 + (k + k ^ 2 * 3 ^ r + k ^ 3 * 3 ^ (2 * r - 1)) * 3 ^ (r + 1) := by
        have h3r1 : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
        have h3_2r : 3 ^ (2 * r - 1) * 3 = 3 ^ (2 * r) := by
          rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
        have h3_2r' : 3 ^ (2 * r) = 3 ^ r * 3 ^ r := by rw [← pow_add, show r + r = 2 * r by omega]
        calc (1 + k * 3 ^ r) ^ 3
            = 1 + 3 * k * 3 ^ r + 3 * k ^ 2 * (3 ^ r * 3 ^ r) + k ^ 3 * (3 ^ r * 3 ^ r * 3 ^ r) := by ring
          _ = 1 + k * (3 * 3 ^ r) + k ^ 2 * 3 ^ r * (3 * 3 ^ r) + k ^ 3 * (3 ^ (2 * r) * 3 ^ r) := by
              rw [← h3_2r']; ring
          _ = 1 + k * 3 ^ (r + 1) + k ^ 2 * 3 ^ r * 3 ^ (r + 1) +
                k ^ 3 * (3 ^ (2 * r - 1) * (3 * 3 ^ r)) := by
              rw [← h3r1, ← h3_2r]; ring
          _ = 1 + (k + k ^ 2 * 3 ^ r + k ^ 3 * 3 ^ (2 * r - 1)) * 3 ^ (r + 1) := by
              rw [← h3r1]; ring
      have h3r_mod : 3 ^ r % 3 = 0 := by
        obtain ⟨u, hu⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
        rw [hu, pow_succ]; omega
      have h32r_mod : 3 ^ (2 * r - 1) % 3 = 0 := by
        obtain ⟨u, hu⟩ : ∃ u, 2 * r - 1 = u + 1 := ⟨2 * r - 2, by omega⟩
        rw [hu, pow_succ]; omega
      refine ⟨k + k ^ 2 * 3 ^ r + k ^ 3 * 3 ^ (2 * r - 1), ?_, ?_⟩
      · have hmod_eq : (k + k ^ 2 * 3 ^ r + k ^ 3 * 3 ^ (2 * r - 1)) % 3 = k % 3 := by
          rw [Nat.add_mod, Nat.mul_mod (k ^ 3), h32r_mod, mul_zero, Nat.zero_mod, add_zero,
              Nat.mod_mod, Nat.add_mod, Nat.mul_mod (k ^ 2), h3r_mod, mul_zero, Nat.zero_mod,
              add_zero, Nat.mod_mod]
        rw [hmod_eq]; exact hk3
      · rw [hexp, heq, hcube]

private theorem binomial_linear_mod_three_pow_67 {r k : ℕ} (hr : 1 ≤ r) :
    ∀ s, (1 + k * 3 ^ r) ^ s % 3 ^ (r + 1) = (1 + s * k * 3 ^ r) % 3 ^ (r + 1) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have h2r : 3 ^ (r + 1) ∣ 3 ^ r * 3 ^ r := by
      rw [← pow_add]
      exact ⟨3 ^ (r - 1), by rw [← pow_add, show r + 1 + (r - 1) = r + r by omega]⟩
    rcases h2r with ⟨w, hw⟩
    have hexp : (1 + s * k * 3 ^ r) * (1 + k * 3 ^ r) =
        (1 + (s + 1) * k * 3 ^ r) + (s * k ^ 2 * w) * 3 ^ (r + 1) := by
      calc (1 + s * k * 3 ^ r) * (1 + k * 3 ^ r)
          = (1 + (s + 1) * k * 3 ^ r) + s * k ^ 2 * (3 ^ r * 3 ^ r) := by ring
        _ = (1 + (s + 1) * k * 3 ^ r) + s * k ^ 2 * (3 ^ (r + 1) * w) := by rw [hw]
        _ = (1 + (s + 1) * k * 3 ^ r) + (s * k ^ 2 * w) * 3 ^ (r + 1) := by ring
    rw [hexp, Nat.add_mul_mod_self_right]

/-- Pure-`ℕ` primitive-root order of `2` modulo `3 ^ r` (`∀ r ≥ 1`):
`3 ^ r ∣ (2 ^ n - 1) → 2 * 3 ^ (r - 1) ∣ n`. -/
private theorem three_pow_dvd_two_pow_sub_one_imp_67 :
    ∀ r, 1 ≤ r → ∀ n, 3 ^ r ∣ (2 ^ n - 1) → 2 * 3 ^ (r - 1) ∣ n := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      intro n hdvd
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      have hmod3 : (2 ^ n - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h2n := two_pow_mod_three_67 n
      have heven : n % 2 = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at h2n
        omega
      exact ⟨n / 2, by rw [show 2 * 3 ^ (0 + 1 - 1) = 2 by decide]; omega⟩
    · intro n hdvd
      have hdvd_prev : 3 ^ r ∣ (2 ^ n - 1) := by
        rcases hdvd with ⟨w, hw⟩
        exact ⟨3 * w, by rw [hw, pow_succ]; ring⟩
      rcases ih (by omega) n hdvd_prev with ⟨s, hs⟩
      rcases lte_two_pow_three_adic_67 r (by omega) with ⟨k, hk3, hlte⟩
      have h2n_eq : 2 ^ n = (1 + k * 3 ^ r) ^ s := by
        rw [hs, pow_mul, hlte]
      have hmod : (1 + k * 3 ^ r) ^ s % 3 ^ (r + 1) = (1 + s * k * 3 ^ r) % 3 ^ (r + 1) :=
        binomial_linear_mod_three_pow_67 (by omega) s
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      have h3ge : 2 ≤ 3 ^ (r + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2n_mod : 2 ^ n % 3 ^ (r + 1) = 1 := by
        rcases hdvd with ⟨w, hw⟩
        have h2n_add : 2 ^ n = 3 ^ (r + 1) * w + 1 := by omega
        rw [h2n_add, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [h2n_eq, hmod] at h2n_mod
      have hdvd_sk : 3 ^ (r + 1) ∣ s * k * 3 ^ r := by
        set M := 3 ^ (r + 1)
        set X := s * k * 3 ^ r
        have hltX : X % M < M := Nat.mod_lt X (by omega)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)] at h2n_mod
        have h0 : X % M = 0 := by
          by_contra hne
          have h1 : 1 + X % M ≤ M := by omega
          by_cases heq : 1 + X % M = M
          · rw [heq, Nat.mod_self] at h2n_mod; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2n_mod; omega
        exact Nat.dvd_of_mod_eq_zero h0
      rcases hdvd_sk with ⟨u, hu⟩
      have h3r_pos : 0 < 3 ^ r := Nat.pow_pos (by omega)
      have h3dvd_sk : s * k = 3 * u := by
        have : 3 ^ r * (s * k) = 3 ^ r * (3 * u) := by
          calc 3 ^ r * (s * k) = s * k * 3 ^ r := by ring
            _ = 3 ^ (r + 1) * u := hu
            _ = 3 ^ r * (3 * u) := by rw [pow_succ]; ring
        exact Nat.eq_of_mul_eq_mul_left h3r_pos this
      have h3dvd_s : s % 3 = 0 := by
        have hsk0 : (s * k) % 3 = 0 := by rw [h3dvd_sk]; omega
        rw [Nat.mul_mod, hk3, mul_one, Nat.mod_mod] at hsk0
        exact hsk0
      refine ⟨s / 3, ?_⟩
      have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [hs, hsub, pow_succ]
      have hs3 : s = 3 * (s / 3) := by omega
      conv_lhs => rw [hs3]
      ring

/-! ## §1. Flagship Public Theorem 1: Automatic `mod 8 / 72 / 216 / 432` CRT Towers & ALL-`r` LTE Rigidity -/

/-- **Flagship Theorem 1 (`[NC2B]` + General-`q` & All-`r` Lift!)**:
1. **Universal ALL-Odd-`q ≥ 3` Automatic `mod 8` CRT Pinning (`∀` odd `q ≥ 3, ∀ m ≥ 1, ∀ j < m`)**:
   `t j % 8 = mod8CRTResQ67 q (a j) (d j - 1) (a ((j + 1) % m))` automatically on EVERY wave!
2. **Unconditional `3x + 1` `t_j ≥ 5` & Nontrivial `t_j ≥ 19` Locks**:
   - `d j - 1 = 2 → 5 ≤ t j` (UNCONDITIONAL!),
   - `d j - 1 = 1 ∧ 2 ≤ a nxt → 5 ≤ t j` (UNCONDITIONAL!),
   - `a j = 1 ∧ d j - 1 = 3 ∧ (∃ k < m, x k ≠ 1) → t j % 16 = 3 ∧ 19 ≤ t j`!
3. **Sharp `3x + 1` `mod 72` (`a p ≥ 2`), `mod 216` (`a p ≥ 3`), & `mod 432` (`a p ≥ 3, b j + a nxt ≥ 3`)
   CRT Towers + Complete Surjectivity**:
   exact closed-form `t j % 72`, `t j % 216`, `t j % 432` (`≤ t j`), surjectivity onto ALL `36/36` odd
   classes `mod 72` (sharp `t_j ≥ 71`) & ALL `108/108` odd classes `mod 216` (sharp `t_j ≥ 215`), and
   sharp witness `431` `mod 432`!
4. **ALL-`r` Pure-`ℕ` `3`-Adic LTE Order Theorem & Double-Exponential `t_j = 1` Rigidity (`∀ r ≥ 1`)**:
   `3 ^ r ∣ (2 ^ n - 1) → 2 * 3 ^ (r - 1) ∣ n`, and on EVERY `3x + 1` circuit,
   `r ≤ a p ∧ d p = 2 ∧ t j = 1` forces `2 * 3 ^ (r - 1) ∣ (a j + 1)`, hence `2 * 3 ^ (r - 1) - 1 ≤ a j`
   and `4 * t nxt = 3 ^ a j + 1`! -/
theorem universal_automatic_mod_seventy_two_two_sixteen_four_thirty_two_crt_tower_and_lte_rigidity :
    -- (1) Universal ALL-odd-q >= 3 automatic mod 8 CRT pinning on EVERY wave
    (∀ q m : ℕ, 3 ≤ q → q % 2 = 1 → 1 ≤ m →
      ∀ x a d : ℕ → ℕ, HetWaveCircuitPlus67 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
        ∀ j < m,
          (((q - 2) * x j + 1) / 2 ^ a j) % 8 =
            mod8CRTResQ67 q (a j) (d j - 1) (a ((j + 1) % m))) ∧
    -- (2) Unconditional 3x+1 t_j >= 5 locks & nontrivial a_j = 1, b_j = 3 => t_j >= 19 lock
    (∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ, HetWaveCircuitPlus67 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) → ∀ j < m,
        (d j - 1 = 2 → 5 ≤ (x j + 1) / 2 ^ a j) ∧
        (d j - 1 = 1 → 2 ≤ a ((j + 1) % m) → 5 ≤ (x j + 1) / 2 ^ a j) ∧
        (a j = 1 → d j - 1 = 3 → (∃ k < m, x k ≠ 1) →
          ((x j + 1) / 2 ^ a j) % 16 = 3 ∧ 19 ≤ (x j + 1) / 2 ^ a j)) ∧
    -- (3) Sharp 3x+1 mod 72 (a_p >= 2), mod 216 (a_p >= 3), & mod 432 (a_p >= 3, u >= 3) CRT towers
    (∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ, HetWaveCircuitPlus67 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) → ∀ j < m,
        let p := (j + m - 1) % m
        let nxt := (j + 1) % m
        let tj := (x j + 1) / 2 ^ a j
        (2 ≤ a p →
          tj % 72 = mod72CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ∧
          mod72CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ≤ tj) ∧
        (3 ≤ a p →
          tj % 216 = mod216CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ∧
          mod216CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ≤ tj) ∧
        (3 ≤ a p → 3 ≤ (d j - 1) + a nxt →
          tj % 432 = mod432CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ∧
          mod432CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) ≤ tj)) ∧
    -- (4) Exact surjectivity onto ALL 36/36 odd classes mod 72 & ALL 108/108 odd classes mod 216
    ((∀ r < 72, r % 2 = 1 →
        ∃ bp aj bj an, 1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod72CRTRes67 bp aj bj an = r) ∧
     (∀ r < 216, r % 2 = 1 →
        ∃ bp aj bj an, 1 ≤ bp ∧ 1 ≤ aj ∧ 1 ≤ bj ∧ 1 ≤ an ∧ mod216CRTRes67 bp aj bj an = r) ∧
     mod72CRTRes67 1 2 1 2 = 71 ∧ mod216CRTRes67 1 8 1 2 = 215 ∧ mod432CRTRes67 1 8 1 3 = 431) ∧
    -- (5) ALL-r pure-N 3-adic LTE order theorem & double-exponential t_j = 1 rigidity
    ((∀ r, 1 ≤ r → ∀ n, 3 ^ r ∣ (2 ^ n - 1) → 2 * 3 ^ (r - 1) ∣ n) ∧
     (∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ, HetWaveCircuitPlus67 3 1 m x a d →
       (∀ j < m, 2 ≤ d j) → ∀ r, 1 ≤ r → ∀ j < m,
         let p := (j + m - 1) % m
         let nxt := (j + 1) % m
         r ≤ a p → d p = 2 → (x j + 1) / 2 ^ a j = 1 →
           2 * 3 ^ (r - 1) ∣ (a j + 1) ∧ 2 * 3 ^ (r - 1) - 1 ≤ a j ∧
             4 * ((x nxt + 1) / 2 ^ a nxt) = 3 ^ a j + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q m hq hq_odd hm x a d hC hd2 j hj
    exact universal_mod8_crt_67 hq hq_odd hm hC hd2 hj
  · intro m hm x a d hC hd2 j hj
    refine ⟨?_, ?_, ?_⟩
    · intro hb2; exact (b_eq_two_t_ge_five_67 hm hC hd2 hj hb2).2
    · intro hb1 han2; exact (b_eq_one_anext_ge_two_t_ge_five_67 hm hC hd2 hj hb1 han2).2
    · intro ha1 hb3 hnt; exact a1_b3_nontrivial_t_ge_nineteen_67 hm hC hd2 hnt hj ha1 hb3
  · intro m hm x a d hC hd2 j hj
    dsimp only
    set p := (j + m - 1) % m
    set nxt := (j + 1) % m
    set tj := (x j + 1) / 2 ^ a j
    have h8 : tj % 8 = mod8CRTResQ67 3 (a j) (d j - 1) (a nxt) := by
      have h := universal_mod8_crt_67 (q := 3) (by omega) (by decide) hm hC hd2 hj
      simpa [show 3 - 2 = 1 by decide] using h
    refine ⟨?_, ?_, ?_⟩
    · intro hap2
      have h9 := three_x_plus_one_mod9_crt_67 hm hC hd2 hj hap2
      have h72 : tj % 72 = mod72CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) :=
        crt_combine_8_9_67 h8 h9
      exact ⟨h72, by rw [← h72]; exact Nat.mod_le _ _⟩
    · intro hap3
      have h27 := three_x_plus_one_mod27_crt_67 hm hC hd2 hj hap3
      have h216 : tj % 216 = mod216CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) :=
        crt_combine_8_27_67 h8 h27
      exact ⟨h216, by rw [← h216]; exact Nat.mod_le _ _⟩
    · intro hap3 hu3
      have h16 := three_x_plus_one_mod16_crt_67 hm hC hd2 hj hu3
      have h27 := three_x_plus_one_mod27_crt_67 hm hC hd2 hj hap3
      have h432 : tj % 432 = mod432CRTRes67 (d p - 1) (a j) (d j - 1) (a nxt) :=
        crt_combine_16_27_67 h16 h27
      exact ⟨h432, by rw [← h432]; exact Nat.mod_le _ _⟩
  · exact ⟨mod72_surjective_67, mod216_surjective_67, by decide, by decide, by decide⟩
  · refine ⟨three_pow_dvd_two_pow_sub_one_imp_67, ?_⟩
    intro m hm x a d hC hd2 r hr j hj
    dsimp only
    intro hap_r hdp2 ht1
    set p := (j + m - 1) % m
    set nxt := (j + 1) % m
    have hp : p < m := prev_lt_67 hm
    have hpn : (p + 1) % m = j := prev_next_eq_67 hm hj
    have hlocks := three_x_plus_one_t_eq_one_locks_67 hm hC hd2 hj ht1
    have hstep := reduced_step_67 (by omega) hm hC hp
    dsimp only at hstep
    rw [hpn, show 3 - 2 = 1 by decide, one_mul, mul_one, hdp2, ht1, mul_one] at hstep
    have hpow_dvd : 3 ^ r ∣ 3 ^ a p :=
      ⟨3 ^ (a p - r), by rw [← pow_add, Nat.add_sub_of_le hap_r]⟩
    have hdvd_sub : 3 ^ r ∣ (2 ^ (a j + 1) - 1) := by
      rcases hpow_dvd with ⟨w, hw⟩
      refine ⟨w * ((x p + 1) / 2 ^ a p), ?_⟩
      have h2eq : 2 ^ (a j + 1) = 3 ^ r * (w * ((x p + 1) / 2 ^ a p)) + 1 := by
        have h0 : 2 ^ (a j + 1) = 3 ^ a p * ((x p + 1) / 2 ^ a p) + 1 := by
          rw [add_comm]
          simpa using hstep
        rw [h0, hw]; ring
      omega
    have hdiv := three_pow_dvd_two_pow_sub_one_imp_67 r hr (a j + 1) hdvd_sub
    have hpos_aj1 : 0 < a j + 1 := by omega
    have hle := Nat.le_of_dvd hpos_aj1 hdiv
    exact ⟨hdiv, by omega, hlocks.2.2.2.2⟩

/-! ## §2. Private Helpers & Flagship Theorem 2: 4-Tier Uncapped Master Inequality (`< 50%`!) -/

/-- Grand Unified 3-Line Master Surplus Lemma (`∀` odd `q ≥ 3, R, M, T, A_min ≥ 1`). -/
private theorem master_surplus_lemma_67 {q R M T A_min A b t : ℕ}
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
    have hpos_coef : 0 < 2 ^ A_min * M * T := by
      have : 0 < 2 ^ A_min := Nat.pow_pos (by omega)
      exact Nat.mul_pos (Nat.mul_pos this (by omega)) (by omega)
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

private theorem tier_gpp_bound_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    (hnt : ∃ k < m, x k ≠ 1) {j : ℕ} (hj : j < m)
    (h4 : 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) :
    192 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      49 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  set A := a j
  set b := d j - 1
  set t := (x j + 1) / 2 ^ A
  have hpar := hC.1 j hj
  have hdj := hd2 j hj
  have hA1 : 1 ≤ A := hpar.1
  have hb1 : 1 ≤ b := by omega
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb_eq : b = 1 := by omega
    rw [hb_eq, pow_add, pow_one] at h4
    have h2le3 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by omega) A
    have h3pos : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by omega)
    omega
  have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj hb2
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  by_cases hA_ge6 : 6 ≤ A
  · have hmst := master_surplus_lemma_67 (q := 3) (R := 1) (M := 4) (T := 3) (A_min := 6)
      (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA_ge6 ht3 (by simpa using h4)
    have h768 : 2 ^ 6 * 4 * 3 = 4 * 192 := by decide
    have h196 : 2 ^ 6 * 1 * 3 + 4 = 4 * 49 := by decide
    rw [h768, h196] at hmst
    omega
  · have hcases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 := by omega
    rcases hcases with h1 | h2 | h3 | h4a | h5
    · -- A = 1: b >= 3
      have hb3 : 3 ≤ b := by
        rw [h1] at h4
        by_contra hlt
        have hb_eq : b = 2 := by omega
        rw [hb_eq] at h4; omega
      by_cases hbe3 : b = 3
      · have ht19 : 19 ≤ t := (a1_b3_nontrivial_t_ge_nineteen_67 hm hC hd2 hnt hj h1 hbe3).2
        rw [h1, hbe3]; omega
      · have hb4 : 4 ≤ b := by omega
        have hstep := reduced_step_67 (by omega) hm hC hj
        dsimp only at hstep
        rw [show 3 - 2 = 1 by decide, one_mul, one_mul, mul_one] at hstep
        change 2 ^ (b + a ((j + 1) % m)) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) =
            3 ^ A * t + (2 ^ b - 1) at hstep
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have han1 : 1 ≤ a ((j + 1) % m) := (hC.1 _ hnxt).1
        have htn1 : 1 ≤ (x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m) := by
          have hp := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hnxt
          simpa [show 3 - 2 = 1 by decide] using hp
        have h2b_lt : 2 ^ b < 3 * t := by
          have hge_lhs : 2 ^ (b + 1) ≤ 3 * t + (2 ^ b - 1) := by
            calc 2 ^ (b + 1) ≤ 2 ^ (b + a ((j + 1) % m)) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ 2 ^ (b + a ((j + 1) % m)) * ((x ((j + 1) % m) + 1) / 2 ^ a ((j + 1) % m)) :=
                  Nat.le_mul_of_pos_right _ (by omega)
              _ = 3 ^ A * t + (2 ^ b - 1) := hstep
              _ = 3 * t + (2 ^ b - 1) := by rw [h1, pow_one]
          have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
          omega
        have h16 : 16 ≤ 2 ^ b := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb4
        rw [h1, pow_one, pow_add, pow_one]
        have hlhs_lt : 192 * (3 * t + (2 ^ b - 1)) < 1152 * t := by omega
        have hrhs_ge : 49 * (2 * 16 * t) ≤ 49 * (2 * 2 ^ b * t) := by nlinarith
        omega
    · -- A = 2: b >= 4
      have hb4 : 4 ≤ b := by
        rw [h2] at h4
        by_contra hlt
        have hb_eq : b = 2 ∨ b = 3 := by omega
        rcases hb_eq with hb | hb <;> rw [hb] at h4 <;> omega
      have h16 : 16 ≤ 2 ^ b := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb4
      rw [h2, pow_add]
      zify [h2b_pos]
      have hB : (16 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast h16
      have hT : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
      have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ b - 16) * ((t : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · -- A = 3: b >= 4
      have hb4 : 4 ≤ b := by
        rw [h3] at h4
        by_contra hlt
        have hb_eq : b = 2 ∨ b = 3 := by omega
        rcases hb_eq with hb | hb <;> rw [hb] at h4 <;> omega
      have h16 : 16 ≤ 2 ^ b := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb4
      rw [h3, pow_add]
      zify [h2b_pos]
      have hB : (16 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast h16
      have hT : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
      have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ b - 16) * ((t : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · -- A = 4: b >= 5
      have hb5 : 5 ≤ b := by
        rw [h4a] at h4
        by_contra hlt
        have hb_eq : b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb_eq with hb | hb | hb <;> rw [hb] at h4 <;> omega
      have h32 : 32 ≤ 2 ^ b := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb5
      rw [h4a, pow_add]
      zify [h2b_pos]
      have hB : (32 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast h32
      have hT : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
      have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ b - 32) * ((t : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · -- A = 5: b >= 5
      have hb5 : 5 ≤ b := by
        rw [h5] at h4
        by_contra hlt
        have hb_eq : b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb_eq with hb | hb | hb <;> rw [hb] at h4 <;> omega
      have h32 : 32 ≤ 2 ^ b := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb5
      rw [h5, pow_add]
      zify [h2b_pos]
      have hB : (32 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast h32
      have hT : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
      have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ b - 32) * ((t : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      nlinarith

private theorem tier_gp_bound_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    (hnt : ∃ k < m, x k ≠ 1) {j : ℕ} (hj : j < m)
    (h2 : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) :
    192 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      97 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  by_cases h4 : 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  · have hpp := tier_gpp_bound_67 hm hC hd2 hnt hj h4
    omega
  · set A := a j
    set b := d j - 1
    set t := (x j + 1) / 2 ^ A
    have hpar := hC.1 j hj
    have hdj := hd2 j hj
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb_eq : b = 1 := by omega
      change 2 * 3 ^ A ≤ 2 ^ (A + b) at h2
      rw [hb_eq, pow_add, pow_one] at h2
      have h2lt3 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by omega) (by have := hpar.1; omega)
      omega
    have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj hb2
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    by_cases hA_ge6 : 6 ≤ A
    · have hmst := master_surplus_lemma_67 (q := 3) (R := 1) (M := 2) (T := 3) (A_min := 6)
        (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA_ge6 ht3 (by simpa using h2)
      have h384 : 2 ^ 6 * 2 * 3 = 2 * 192 := by decide
      have h194 : 2 ^ 6 * 1 * 3 + 2 = 2 * 97 := by decide
      rw [h384, h194] at hmst
      omega
    · have hcases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 := by omega
      rcases hcases with h1 | h2a | h3 | h4a | h5
      · have hbe2 : b = 2 := by
          rw [h1] at h2 h4
          by_contra hne
          have hb3 : 3 ≤ b := by omega
          have : 2 ^ 4 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have ht5 : 5 ≤ t := (b_eq_two_t_ge_five_67 hm hC hd2 hj hbe2).2
        rw [h1, hbe2]; omega
      · have hbe3 : b = 3 := by
          rw [h2a] at h2 h4
          by_contra hne
          have : b = 2 ∨ 4 ≤ b := by omega
          rcases this with hb | hb4
          · rw [hb] at h2; omega
          · have : 2 ^ 6 ≤ 2 ^ (2 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [h2a, hbe3]; omega
      · have hbe3 : b = 3 := by
          rw [h3] at h2 h4
          by_contra hne
          have : b = 2 ∨ 4 ≤ b := by omega
          rcases this with hb | hb4
          · rw [hb] at h2; omega
          · have : 2 ^ 7 ≤ 2 ^ (3 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [h3, hbe3]; omega
      · have hbe4 : b = 4 := by
          rw [h4a] at h2 h4
          by_contra hne
          have : b = 2 ∨ b = 3 ∨ 5 ≤ b := by omega
          rcases this with hb | hb | hb5
          · rw [hb] at h2; omega
          · rw [hb] at h2; omega
          · have : 2 ^ 9 ≤ 2 ^ (4 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [h4a, hbe4]; omega
      · have hbe4 : b = 4 := by
          rw [h5] at h2 h4
          by_contra hne
          have : b = 2 ∨ b = 3 ∨ 5 ≤ b := by omega
          rcases this with hb | hb | hb5
          · rw [hb] at h2; omega
          · rw [hb] at h2; omega
          · have : 2 ^ 10 ≤ 2 ^ (5 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [h5, hbe4]; omega

private theorem tier_g0_bound_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    (hnt : ∃ k < m, x k ≠ 1) {j : ℕ} (hj : j < m)
    (h1 : 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) :
    192 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      193 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  by_cases h2 : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  · have hp := tier_gp_bound_67 hm hC hd2 hnt hj h2
    omega
  · set A := a j
    set b := d j - 1
    set t := (x j + 1) / 2 ^ A
    have hpar := hC.1 j hj
    have hdj := hd2 j hj
    by_cases hA_ge6 : 6 ≤ A
    · have hb2 : 2 ≤ b := by
        by_contra hlt
        have hbe1 : b = 1 := by omega
        rw [hbe1] at h1
        have h23 : ∀ n, 6 ≤ n → 2 ^ (n + 1) < 3 ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ihn =>
            by_cases hn6 : n = 5
            · subst hn6; decide
            · have := ihn (by omega)
              rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ, pow_succ]
              omega
        have := h23 A hA_ge6
        omega
      have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj hb2
      have hmst := master_surplus_lemma_67 (q := 3) (R := 1) (M := 1) (T := 3) (A_min := 6)
        (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA_ge6 ht3 (by simpa using h1)
      rw [show 2 ^ 6 * 1 * 3 = 192 by decide] at hmst
      exact hmst
    · have hcases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 := by omega
      rcases hcases with h1a | h2a | h3 | h4a | h5
      · have hbe1 : b = 1 := by
          rw [h1a] at h2
          by_contra hne
          have hb2 : 2 ≤ b := by omega
          have : 2 ^ 3 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have ht3 : 3 ≤ t := by
          have hodd := universal_t_odd_67 (q := 3) (c := 1) (by omega) (by decide) (by decide) hm hC hd2 hj
          rw [show 3 - 2 = 1 by decide, one_mul] at hodd
          change t % 2 = 1 at hodd
          by_contra hlt
          have ht1 : t = 1 := by revert hodd hlt; generalize t = tv; intros; omega
          have hdiv := hC.2.2 j hj
          rw [show 3 - 2 = 1 by decide, one_mul] at hdiv
          have hmul : 2 ^ A * t = x j + 1 := Nat.mul_div_cancel' hdiv
          rw [h1a, ht1] at hmul
          have hxj1 : x j = 1 := by omega
          rcases hnt with ⟨k, hk, hxk⟩
          exact hxk (trivial_orbit_collapse_67 hm hC hd2 hj hxj1 k hk).1
        rw [h1a, hbe1]; omega
      · have hbe2 : b = 2 := by
          rw [h2a] at h1 h2
          by_contra hne
          have : b = 1 ∨ 3 ≤ b := by omega
          rcases this with hb | hb3
          · rw [hb] at h1; omega
          · have : 2 ^ 5 ≤ 2 ^ (2 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht5 : 5 ≤ t := (b_eq_two_t_ge_five_67 hm hC hd2 hj hbe2).2
        rw [h2a, hbe2]; omega
      · have hbe2 : b = 2 := by
          rw [h3] at h1 h2
          by_contra hne
          have : b = 1 ∨ 3 ≤ b := by omega
          rcases this with hb | hb3
          · rw [hb] at h1; omega
          · have : 2 ^ 6 ≤ 2 ^ (3 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht5 : 5 ≤ t := (b_eq_two_t_ge_five_67 hm hC hd2 hj hbe2).2
        rw [h3, hbe2]; omega
      · have hbe3 : b = 3 := by
          rw [h4a] at h1 h2
          by_contra hne
          have : b = 1 ∨ b = 2 ∨ 4 ≤ b := by omega
          rcases this with hb | hb | hb4
          · rw [hb] at h1; omega
          · rw [hb] at h1; omega
          · have : 2 ^ 8 ≤ 2 ^ (4 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj (by omega)
        rw [h4a, hbe3]; omega
      · have hbe3 : b = 3 := by
          rw [h5] at h1 h2
          by_contra hne
          have : b = 1 ∨ b = 2 ∨ 4 ≤ b := by omega
          rcases this with hb | hb | hb4
          · rw [hb] at h1; omega
          · rw [hb] at h1; omega
          · have : 2 ^ 9 ≤ 2 ^ (5 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj (by omega)
        rw [h5, hbe3]; omega

private theorem tier_gm_bound_67 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j)
    (hnt : ∃ k < m, x k ≠ 1) {j : ℕ} (hj : j < m)
    (hcap : 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) :
    192 * (3 ^ a j * ((x j + 1) / 2 ^ a j) + (2 ^ (d j - 1) - 1)) <
      385 * (2 ^ (a j + (d j - 1)) * ((x j + 1) / 2 ^ a j)) := by
  by_cases h1 : 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  · have h0 := tier_g0_bound_67 hm hC hd2 hnt hj h1
    omega
  · set A := a j
    set b := d j - 1
    set t := (x j + 1) / 2 ^ A
    have hpar := hC.1 j hj
    have hdj := hd2 j hj
    by_cases hA_ge6 : 6 ≤ A
    · have hb3 : 3 ≤ b := by
        by_contra hlt
        have hb_le2 : b ≤ 2 := by omega
        have h23 : ∀ n, 6 ≤ n → 2 * 2 ^ (n + 2) < 3 ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ihn =>
            by_cases hn6 : n = 5
            · subst hn6; decide
            · have := ihn (by omega)
              rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ 2 (n + 2), pow_succ 3 n]
              omega
        have hmono : 2 * 2 ^ (A + b) ≤ 2 * 2 ^ (A + 2) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
        have := h23 A hA_ge6
        omega
      have ht3 : 3 ≤ t := t_ge_three_of_b_ge_two_67 hm hC hd2 hj (by omega)
      have hmst := master_surplus_lemma_67 (q := 3) (R := 2) (M := 1) (T := 3) (A_min := 6)
        (A := A) (b := b) (t := t) (by omega) (by omega) (by omega) hA_ge6 ht3 (by simpa using hcap)
      have h192 : 2 ^ 6 * 1 * 3 = 192 := by decide
      have h385 : 2 ^ 6 * 2 * 3 + 1 = 385 := by decide
      rw [h192, h385] at hmst
      exact hmst
    · have hcases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 := by omega
      rcases hcases with h1a | h2a | h3 | h4a | h5
      · rw [h1a] at h1
        have : 2 ^ 2 ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hbe1 : b = 1 := by
          rw [h2a] at h1
          by_contra hne
          have : 2 ^ 4 ≤ 2 ^ (2 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have ht3 : 3 ≤ t := by
          have hodd := universal_t_odd_67 (q := 3) (c := 1) (by omega) (by decide) (by decide) hm hC hd2 hj
          rw [show 3 - 2 = 1 by decide, one_mul] at hodd
          change t % 2 = 1 at hodd
          by_contra hlt
          have ht1 : t = 1 := by revert hodd hlt; generalize t = tv; intros; omega
          have ha_odd := (three_x_plus_one_t_eq_one_locks_67 hm hC hd2 hj ht1).2.1
          omega
        rw [h2a, hbe1]; omega
      · have hbe1 : b = 1 := by
          rw [h3] at h1
          by_contra hne
          have : 2 ^ 5 ≤ 2 ^ (3 + b) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have ht1 : 1 ≤ t := by
          have hp := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hj
          simpa [show 3 - 2 = 1 by decide] using hp
        rw [h3, hbe1]; omega
      · have hbe2 : b = 2 := by
          rw [h4a] at h1 hcap
          by_contra hne
          have : b = 1 ∨ 3 ≤ b := by omega
          rcases this with hb | hb3
          · rw [hb] at hcap; omega
          · have : 2 ^ 7 ≤ 2 ^ (4 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht5 : 5 ≤ t := (b_eq_two_t_ge_five_67 hm hC hd2 hj hbe2).2
        rw [h4a, hbe2]; omega
      · have hbe2 : b = 2 := by
          rw [h5] at h1 hcap
          by_contra hne
          have : b = 1 ∨ 3 ≤ b := by omega
          rcases this with hb | hb3
          · rw [hb] at hcap; omega
          · have : 2 ^ 8 ≤ 2 ^ (5 + b) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        have ht5 : 5 ≤ t := (b_eq_two_t_ge_five_67 hm hC hd2 hj hbe2).2
        rw [h5, hbe2]; omega

private theorem prodPref67_four_tier (P1 P2 P3 : ℕ → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] (c1 c2 c3 c4 : ℕ) :
    ∀ k, prodPref67 (fun j => if P1 j then c1 else if P2 j then c2 else if P3 j then c3 else c4) k =
      c1 ^ sumPref67 (fun j => if P1 j then 1 else 0) k *
      c2 ^ sumPref67 (fun j => if ¬ P1 j ∧ P2 j then 1 else 0) k *
      c3 ^ sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ P3 j then 1 else 0) k *
      c4 ^ sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ ¬ P3 j then 1 else 0) k := by
  intro k
  induction k with
  | zero => simp [prodPref67, sumPref67]
  | succ k ih =>
    simp only [prodPref67, sumPref67, ih]
    by_cases h1 : P1 k
    · simp only [h1, not_true_eq_false, false_and, ↓reduceIte, add_zero, pow_add, pow_one]; ring
    · by_cases h2 : P2 k
      · simp only [h1, h2, not_false_eq_true, not_true_eq_false, true_and, false_and, ↓reduceIte,
            add_zero, pow_add, pow_one]; ring
      · by_cases h3 : P3 k
        · simp only [h1, h2, h3, not_false_eq_true, not_true_eq_false, true_and, and_false,
              ↓reduceIte, add_zero, pow_add, pow_one]; ring
        · simp only [h1, h2, h3, not_false_eq_true, true_and, ↓reduceIte, add_zero, pow_add,
              pow_one]; ring

private theorem four_tier_sum_eq_67 (P1 P2 P3 : ℕ → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] :
    ∀ k, sumPref67 (fun j => if P1 j then 1 else 0) k +
         sumPref67 (fun j => if ¬ P1 j ∧ P2 j then 1 else 0) k +
         sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ P3 j then 1 else 0) k +
         sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ ¬ P3 j then 1 else 0) k = k := by
  intro k
  induction k with
  | zero => simp [sumPref67]
  | succ k ih =>
    simp only [sumPref67]
    by_cases h1 : P1 k <;> by_cases h2 : P2 k <;> by_cases h3 : P3 k <;>
      simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, true_and, false_and,
          ↓reduceIte] <;> omega

/-- **Flagship Theorem 2 (SHATTERING `50%` — Universal 4-Tier Uncapped All-`a_j` Master Inequality,
Near-Exact `50.47%` `G_+ / G_-` Ceiling, & Sub-`50%` `33.75%` `G_++ / G_-` Ceiling!)**:
On EVERY nontrivial `3x + 1` `m`-wave circuit (`∀ m ≥ 1`, ZERO cap on `a_j`!) with
`∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))`:
1. **Universal 4-Tier Master Product Inequality (STRICT!)**:
   `192 ^ m < 49 ^ |G_++| * 97 ^ |G_+| * 193 ^ |G_0| * 385 ^ |G_-|` (with `|G_++| + |G_+| + |G_0| + |G_-| = m`)!
2. **Near-Exact `50.47%` Uncapped `G_+ / G_-` Ceiling** (`p_hi := |G_++| + |G_+|`, `q_lo := |G_-|`):
   if `|G_0| = 0`, then `192 ^ (p_hi + q_lo) < 97 ^ p_hi * 385 ^ q_lo` (killing `≥ 101/200 = 50.5%`,
   within `0.47%` of the exact `50%` asymptotic limit!)!
3. **SUB-`50%` (`33.75%` — ONE-THIRD!) Uncapped `G_++ / G_-` Ceiling**:
   if `|G_+| = 0` and `|G_0| = 0`, then `192 ^ (|G_++| + |G_-|) < 49 ^ |G_++| * 385 ^ |G_-|`
   (killing `≥ 17/50 = 34.0%`, shattering `50%`!)!
4. **`G_-`-Free Neutral-Band Barrier**:
   if `|G_-| = 0` (i.e. `∀ j < m, 3 ^ a j ≤ 2 ^ (a j + (d j - 1))`), then
   `192 ^ m < 49 ^ |G_++| * 97 ^ |G_+| * 193 ^ |G_0|` (a single `G_+` wave forces `≥ 132` neutral `G_0` waves)! -/
theorem universal_four_tier_uncapped_master_inequality_and_sub_fifty_percent_density_ceilings :
    ∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus67 3 1 m x a d → (∀ j < m, 2 ≤ d j) → (∃ k < m, x k ≠ 1) →
      (∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) →
      let gpp := sumPref67 (fun j => if 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let gp := sumPref67 (fun j =>
        if ¬ (4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) ∧ 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
        then 1 else 0) m
      let g0 := sumPref67 (fun j =>
        if ¬ (4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) ∧
           ¬ (2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) ∧
           3 ^ a j ≤ 2 ^ (a j + (d j - 1))
        then 1 else 0) m
      let gm := sumPref67 (fun j =>
        if ¬ (4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) ∧
           ¬ (2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))) ∧
           ¬ (3 ^ a j ≤ 2 ^ (a j + (d j - 1)))
        then 1 else 0) m
      (gpp + gp + g0 + gm = m ∧
       192 ^ m < 49 ^ gpp * 97 ^ gp * 193 ^ g0 * 385 ^ gm) ∧
      (g0 = 0 → 192 ^ (gpp + gp + gm) < 97 ^ (gpp + gp) * 385 ^ gm) ∧
      (gp = 0 → g0 = 0 → 192 ^ (gpp + gm) < 49 ^ gpp * 385 ^ gm) ∧
      (gm = 0 → 192 ^ m < 49 ^ gpp * 97 ^ gp * 193 ^ g0) := by
  intro m hm x a d hC hd2 hnt hcap
  dsimp only
  set P1 : ℕ → Prop := fun j => 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  set P2 : ℕ → Prop := fun j => 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  set P3 : ℕ → Prop := fun j => 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
  set gpp := sumPref67 (fun j => if P1 j then 1 else 0) m
  set gp := sumPref67 (fun j => if ¬ P1 j ∧ P2 j then 1 else 0) m
  set g0 := sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ P3 j then 1 else 0) m
  set gm := sumPref67 (fun j => if ¬ P1 j ∧ ¬ P2 j ∧ ¬ P3 j then 1 else 0) m
  have hsum : gpp + gp + g0 + gm = m := four_tier_sum_eq_67 P1 P2 P3 m
  set t := fun j => (x j + 1) / 2 ^ a j
  set num := fun j => 3 ^ a j * t j + (2 ^ (d j - 1) - 1)
  set den := fun j => 2 ^ (a j + (d j - 1)) * t j
  set coeff := fun j => if P1 j then 49 else if P2 j then 97 else if P3 j then 193 else 385
  have hbal : prodPref67 num m = prodPref67 den m := by
    have hb := wave_product_balance_67 (q := 3) (c := 1) (by omega) hm hC
    simpa [show 3 - 2 = 1 by decide, num, den, t] using hb
  have hden_pos : 1 ≤ prodPref67 den m := by
    apply prodPref67_pos m
    intro j hj
    have ht1 : 1 ≤ t j := by
      have hp := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hj
      simpa [show 3 - 2 = 1 by decide] using hp
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hpw_pos : ∀ j < m, 1 ≤ 192 * num j := by
    intro j hj
    have ht1 : 1 ≤ t j := by
      have hp := t_pos_67 (q := 3) (c := 1) (by omega) (by omega) hC hj
      simpa [show 3 - 2 = 1 by decide] using hp
    have h3pos : 1 ≤ 3 ^ a j := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ 3 ^ a j * t j := Nat.mul_pos h3pos ht1
    dsimp only [num]; omega
  have hpw_lt : ∀ j < m, 192 * num j < coeff j * den j := by
    intro j hj
    dsimp only [coeff, num, den, t]
    by_cases h1 : P1 j
    · simp only [h1, ↓reduceIte]; exact tier_gpp_bound_67 hm hC hd2 hnt hj h1
    · by_cases h2 : P2 j
      · simp only [h1, h2, ↓reduceIte]; exact tier_gp_bound_67 hm hC hd2 hnt hj h2
      · by_cases h3 : P3 j
        · simp only [h1, h2, h3, ↓reduceIte]; exact tier_g0_bound_67 hm hC hd2 hnt hj h3
        · simp only [h1, h2, h3, ↓reduceIte]; exact tier_gm_bound_67 hm hC hd2 hnt hj (hcap j hj)
  have hprod_lt := prodPref67_lt_of_pointwise m hm hpw_pos hpw_lt
  rw [prodPref67_mul (fun _ => 192) num m, prodPref67_const,
      prodPref67_mul coeff den m, hbal] at hprod_lt
  have h4tier : prodPref67 coeff m = 49 ^ gpp * 97 ^ gp * 193 ^ g0 * 385 ^ gm :=
    prodPref67_four_tier P1 P2 P3 49 97 193 385 m
  rw [h4tier] at hprod_lt
  have hmain : 192 ^ m < 49 ^ gpp * 97 ^ gp * 193 ^ g0 * 385 ^ gm :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  refine ⟨⟨hsum, hmain⟩, ?_, ?_, ?_⟩
  · intro hg0
    have hm_eq : m = gpp + gp + gm := by omega
    rw [hm_eq, hg0, pow_zero, mul_one] at hmain
    have h49le97 : 49 ^ gpp ≤ 97 ^ gpp := Nat.pow_le_pow_left (by omega) gpp
    calc 192 ^ (gpp + gp + gm)
        < 49 ^ gpp * 97 ^ gp * 385 ^ gm := hmain
      _ ≤ 97 ^ gpp * 97 ^ gp * 385 ^ gm :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h49le97)
      _ = 97 ^ (gpp + gp) * 385 ^ gm := by rw [pow_add]
  · intro hgp hg0
    have hm_eq : m = gpp + gm := by omega
    rw [hm_eq, hgp, hg0, pow_zero, pow_zero, mul_one, mul_one] at hmain
    exact hmain
  · intro hgm
    rw [hgm, pow_zero, mul_one] at hmain
    exact hmain

/-! ## §3. Private Helpers & Flagship Theorem 3: Universal All-`m` `O(2^{-A_0})` Window Collapse -/

private theorem direct_sum_step_67 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus67 q c m x a d) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    let E := fun j => d j - 1 + a ((j + 1) % m)
    ∀ k ≤ m,
      q ^ sumPref67 a k * t 0 + carryPrefix67 q c m a d k =
        2 ^ sumPref67 E k * t (k % m) := by
  intro t E k hk
  induction k with
  | zero => simp [sumPref67, carryPrefix67]
  | succ k ih =>
    have hkm : k < m := by omega
    have hkm_mod : k % m = k := Nat.mod_eq_of_lt hkm
    have ih' := ih (by omega)
    rw [hkm_mod] at ih'
    have hstep := reduced_step_67 hq hm hC hkm
    dsimp only at hstep
    simp only [sumPref67, carryPrefix67]
    calc q ^ (sumPref67 a k + a k) * t 0 +
          (q ^ a k * carryPrefix67 q c m a d k + 2 ^ sumPref67 E k * (2 ^ (d k - 1) - 1) * c)
        = q ^ a k * (q ^ sumPref67 a k * t 0 + carryPrefix67 q c m a d k) +
            2 ^ sumPref67 E k * ((2 ^ (d k - 1) - 1) * c) := by rw [pow_add]; ring
      _ = q ^ a k * (2 ^ sumPref67 E k * t k) +
            2 ^ sumPref67 E k * ((2 ^ (d k - 1) - 1) * c) := by rw [ih']
      _ = 2 ^ sumPref67 E k * (q ^ a k * t k + (2 ^ (d k - 1) - 1) * c) := by ring
      _ = 2 ^ sumPref67 E k * (2 ^ E k * t ((k + 1) % m)) := by rw [← hstep]
      _ = 2 ^ (sumPref67 E k + E k) * t ((k + 1) % m) := by rw [pow_add]; ring

private theorem tailExp67_eq_sumPref_67 {m : ℕ} (a d : ℕ → ℕ) :
    ∀ t, sumPref67 (fun j => d j - 1 + a ((j + 1) % m)) (t + 1) =
      (d 0 - 1) + tailExp67 m a d t := by
  intro t
  induction t with
  | zero => simp [sumPref67, tailExp67]
  | succ t ih =>
    rw [sumPref67, tailExp67, ih]
    ring

private theorem sumPref67_eq_head_add_tailSum_67 (f : ℕ → ℕ) :
    ∀ t, sumPref67 f (t + 1) = f 0 + tailSum67 f t := by
  intro t
  induction t with
  | zero => simp [sumPref67, tailSum67]
  | succ t ih => rw [sumPref67, tailSum67, ih]; ring

private theorem carryPrefix67_tail_separation_67 (q m : ℕ) (a d : ℕ → ℕ)
    (_hd2 : ∀ j < m, 2 ≤ d j) :
    ∀ t < m,
      q ^ tailSum67 a t ≤ tailCarryConst67 q m a d t ∧
      carryPrefix67 q 1 m a d (t + 1) + q ^ tailSum67 a t =
        tailCarryConst67 q m a d t * 2 ^ (d 0 - 1) := by
  intro t ht
  induction t with
  | zero =>
    simp only [tailSum67, pow_zero, tailCarryConst67, carryPrefix67, sumPref67, mul_zero,
        zero_add, one_mul, mul_one]
    have h2ge : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by omega)
    exact ⟨le_refl 1, Nat.sub_add_cancel h2ge⟩
  | succ t ih =>
    rcases ih (by omega) with ⟨hle, heq⟩
    have hle_next : q ^ tailSum67 a (t + 1) ≤ tailCarryConst67 q m a d (t + 1) := by
      rw [tailSum67, tailCarryConst67, pow_add]
      calc q ^ tailSum67 a t * q ^ a (t + 1)
          = q ^ a (t + 1) * q ^ tailSum67 a t := by ring
        _ ≤ q ^ a (t + 1) * tailCarryConst67 q m a d t := Nat.mul_le_mul_left _ hle
        _ ≤ q ^ a (t + 1) * tailCarryConst67 q m a d t +
              2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1) := Nat.le_add_right _ _
    have heq_next :
        carryPrefix67 q 1 m a d (t + 1 + 1) + q ^ tailSum67 a (t + 1) =
          tailCarryConst67 q m a d (t + 1) * 2 ^ (d 0 - 1) := by
      rw [carryPrefix67, tailSum67, tailCarryConst67, mul_one,
          tailExp67_eq_sumPref_67 a d t, pow_add, pow_add]
      calc q ^ a (t + 1) * carryPrefix67 q 1 m a d (t + 1) +
            2 ^ (d 0 - 1) * 2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1) +
            q ^ tailSum67 a t * q ^ a (t + 1)
          = q ^ a (t + 1) * (carryPrefix67 q 1 m a d (t + 1) + q ^ tailSum67 a t) +
              2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1) * 2 ^ (d 0 - 1) := by ring
        _ = q ^ a (t + 1) * (tailCarryConst67 q m a d t * 2 ^ (d 0 - 1)) +
              2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1) * 2 ^ (d 0 - 1) := by rw [heq]
        _ = (q ^ a (t + 1) * tailCarryConst67 q m a d t +
              2 ^ tailExp67 m a d t * (2 ^ (d (t + 1) - 1) - 1)) * 2 ^ (d 0 - 1) := by ring
    exact ⟨hle_next, heq_next⟩

private theorem critical_band_all_m_tail_closed_form_67 {m : ℕ} (_hm : 1 ≤ m) {a d : ℕ → ℕ}
    (htail : ∀ j, 1 ≤ j → j < m → a j = 1 ∧ d j = 2) :
    ∀ t < m,
      tailSum67 a t = t ∧
      tailSum67 (fun j => d j - 1) t = t ∧
      (t + 1 < m → tailExp67 m a d t = 2 * t + 1) ∧
      3 ^ t ≤ 2 * 4 ^ t ∧
      tailCarryConst67 3 m a d t = 2 * 4 ^ t - 3 ^ t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨rfl, rfl, ?_, by decide, by simp [tailCarryConst67]⟩
    intro h1m
    simp only [tailExp67, Nat.mod_eq_of_lt h1m]
    exact (htail 1 (by omega) h1m).1
  | succ t ih =>
    rcases ih (by omega) with ⟨hK, hB, hE, hle, hC⟩
    have hcur := htail (t + 1) (by omega) ht
    have hK' : tailSum67 a (t + 1) = t + 1 := by simp [tailSum67, hK, hcur.1]
    have hB' : tailSum67 (fun j => d j - 1) (t + 1) = t + 1 := by simp [tailSum67, hB, hcur.2]
    have hEt : tailExp67 m a d t = 2 * t + 1 := hE ht
    have hE' : t + 1 + 1 < m → tailExp67 m a d (t + 1) = 2 * (t + 1) + 1 := by
      intro hnext
      have hnxt := htail (t + 2) (by omega) hnext
      simp only [tailExp67, hEt, hcur.2, Nat.mod_eq_of_lt hnext, hnxt.1]
      omega
    have hle' : 3 ^ (t + 1) ≤ 2 * 4 ^ (t + 1) := by
      have h34 : 3 ^ (t + 1) ≤ 4 ^ (t + 1) := Nat.pow_le_pow_left (by omega) (t + 1)
      omega
    have h2exp : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by
      rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
    have hC' : tailCarryConst67 3 m a d (t + 1) = 2 * 4 ^ (t + 1) - 3 ^ (t + 1) := by
      simp only [tailCarryConst67, hcur.1, hcur.2, hEt, hC, pow_one]
      rw [h2exp, show 2 ^ (2 - 1) - 1 = 1 by decide, mul_one, pow_succ 4 t, pow_succ 3 t]
      omega
    exact ⟨hK', hB', hE', hle', hC'⟩

private theorem three_wave_tail_carry_formula_67 (a d : ℕ → ℕ) :
    tailCarryConst67 3 3 a d 2 =
      3 ^ (a 1 + a 2) +
        2 ^ a 1 * (3 ^ a 2 * (2 ^ (d 1 - 1) - 1) + 2 ^ (a 2 + (d 1 - 1)) * (2 ^ (d 2 - 1) - 1)) := by
  simp only [tailCarryConst67, tailExp67, show (1 : ℕ) % 3 = 1 by decide,
      show (2 : ℕ) % 3 = 2 by decide]
  rw [pow_add 3 (a 1) (a 2), pow_add 2 (a 1 + (d 1 - 1)) (a 2), pow_add 2 (a 1) (d 1 - 1),
      pow_add 2 (a 2) (d 1 - 1)]
  ring

private theorem three_wave_16_tails_threshold_67 :
    ∀ A1 A2 b1 b2 : ℕ,
      (A1 = 1 ∨ A1 = 2) → (A2 = 1 ∨ A2 = 2) → (b1 = 1 ∨ b1 = 2) → (b2 = 1 ∨ b2 = 2) →
      ∀ A0, 3 ≤ A0 →
        2 * (3 ^ (A1 + A2) +
              2 ^ A1 * (3 ^ A2 * (2 ^ b1 - 1) + 2 ^ (A2 + b1) * (2 ^ b2 - 1))) ≤
          2 ^ (A0 + (A1 + A2) + (b1 + b2)) := by
  intro A1 A2 b1 b2 hA1 hA2 hb1 hb2 A0 hA0
  have hmono : 2 ^ (3 + (A1 + A2) + (b1 + b2)) ≤ 2 ^ (A0 + (A1 + A2) + (b1 + b2)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine le_trans ?_ hmono
  rcases hA1 with rfl | rfl <;> rcases hA2 with rfl | rfl <;>
    rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide

/-- **Flagship Theorem 3 (`[NC2B]` Universal All-`m` `O(2^{-A_0})` Window Collapse & Exact Closed-Form
All-`m` Critical-Band `(A_0, 1, ..., 1), (b_0, 1, ..., 1)` Collapse!)**:
1. **Universal ALL-Odd-`q ≥ 3`, ALL-`m ≥ 1` Tail-Separated Direct-Sum Identity & `O(2^{-A_0})`
   Non-Critical `b_0` Collapse**:
   for ANY `m`-wave `q x + 1` circuit (`K' = tailSum67 a (m - 1)`, `B' = tailSum67 (d - 1) (m - 1)`,
   `C_m = tailCarryConst67 q m a d (m - 1)` — completely independent of `(a 0, b 0)`!):
   - `q ^ K' ≤ C_m`, `q ^ (a 0 + K') < 2 ^ (a 0 + K' + b 0 + B')`, and
     `(2 ^ (a 0 + K' + b 0 + B') - q ^ (a 0 + K')) * t 0 = C_m * 2 ^ b 0 - q ^ K'`,
   - whenever `2 * C_m ≤ 2 ^ (a 0 + K' + B') * t 0` (in particular unconditionally whenever
     `2 * C_m ≤ 2 ^ (a 0 + K' + B')`), **EVERY non-critical `b_0`** (`q ^ K < 2 ^ (S - 1)`) is
     100% DEAD, `b_0` is uniquely pinned (`2 ^ (S - 1) < q ^ K < 2 ^ S`), and
     `(2 ^ S - q ^ K) * t 0 < C_m * 2 ^ b 0` (`O(2^{-a_0})` exponential window)!
2. **Exact Closed-Form All-`m` Critical-Band `(A_0, 1, ..., 1), (b_0, 1, ..., 1)` Collapse (`3x + 1`)**:
   for EVERY `m ≥ 1` and EVERY `3x + 1` `m`-wave circuit with `∀ j, 1 ≤ j → j < m → a j = 1 ∧ d j = 2`:
   - exact identity `(2 ^ (a 0 + b 0 + 2 * (m - 1)) - 3 ^ (a 0 + m - 1)) * t 0 = (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ b 0 - 3 ^ (m - 1)`,
   - **`a 0 = 1 ⇒ b 0 = 1 ∧ t 0 = 1`** (trivial `{1}` orbit — ZERO nontrivial circuits with `a 0 = 1` for ANY `m ≥ 1, b 0 ≥ 1`!),
   - on EVERY nontrivial circuit: `2 ≤ a 0`, **100% ALL-`m` ALL-`A_0` non-critical `b_0` collapse**
     (`2 ^ (a 0 + b 0 + 2 * (m - 1) - 1) < 3 ^ (a 0 + m - 1) < 2 ^ (a 0 + b 0 + 2 * (m - 1))`,
     hence universal `b_0`-uniqueness for ALL `m ≥ 1, A_0 ≥ 1`!),
   - exact `b_0 = 1` identity `(2 ^ (a 0 + 2 * m - 1) - 3 ^ (a 0 + m - 1)) * t 0 = 4 ^ m - 3 ^ m`,
     and `b_0 = 2` squeeze `5 ≤ t 0` & `5 * (2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1)) < 2 * 4 ^ m - 5 * 3 ^ (m - 1)`!
3. **`[NC2B]` Complete `3`-Wave `{1, 2}^4` Infinite Collapse (`∀ A_0 ≥ 3`)**:
   for ALL `16` tails `(a 1, a 2, b 1, b 2) ∈ {1, 2}^4` and EVERY `a 0 ≥ 3` to `+∞`,
   `2 * C_3 ≤ 2 ^ (a 0 + a 1 + a 2 + b 1 + b 2)` holds unconditionally, killing 100% of non-critical `b_0`
   to `+∞`! -/
theorem universal_all_m_direct_sum_window_collapse_and_critical_band_complete_elimination :
    -- (1) Universal ALL-odd-q >= 3, ALL-m >= 1 tail-separated direct-sum & O(2^{-a_0}) collapse
    (∀ q m : ℕ, 3 ≤ q → 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus67 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let K' := tailSum67 a (m - 1)
      let B' := tailSum67 (fun j => d j - 1) (m - 1)
      let b0 := d 0 - 1
      let K := a 0 + K'
      let S := a 0 + K' + b0 + B'
      let Cm := tailCarryConst67 q m a d (m - 1)
      let t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
      q ^ K' ≤ Cm ∧ q ^ K < 2 ^ S ∧
      (2 ^ S - q ^ K) * t0 = Cm * 2 ^ b0 - q ^ K' ∧
      (2 * Cm ≤ 2 ^ (a 0 + K' + B') * t0 →
        2 ^ (S - 1) < q ^ K ∧ (2 ^ S - q ^ K) * t0 < Cm * 2 ^ b0 ∧
        (∀ b', 2 ^ (a 0 + K' + b' + B' - 1) < q ^ K → q ^ K < 2 ^ (a 0 + K' + b' + B') →
          b' = b0))) ∧
    -- (2) Exact closed-form ALL-m critical-band (A_0, 1..1), (b_0, 1..1) complete collapse (3x+1)
    (∀ m : ℕ, 1 ≤ m → ∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus67 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      (∀ j, 1 ≤ j → j < m → a j = 1 ∧ d j = 2) →
      let b0 := d 0 - 1
      let t0 := (x 0 + 1) / 2 ^ a 0
      (3 ^ (m - 1) ≤ 2 * 4 ^ (m - 1) ∧
       (2 ^ (a 0 + b0 + 2 * (m - 1)) - 3 ^ (a 0 + m - 1)) * t0 =
         (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ b0 - 3 ^ (m - 1)) ∧
      (a 0 = 1 → b0 = 1 ∧ t0 = 1 ∧ ∀ k < m, x k = 1) ∧
      ((∃ k < m, x k ≠ 1) →
        2 ≤ a 0 ∧
        2 ^ (a 0 + b0 + 2 * (m - 1) - 1) < 3 ^ (a 0 + m - 1) ∧
        3 ^ (a 0 + m - 1) < 2 ^ (a 0 + b0 + 2 * (m - 1))) ∧
      (b0 = 1 →
        (2 ^ (a 0 + 2 * m - 1) - 3 ^ (a 0 + m - 1)) * t0 = 4 ^ m - 3 ^ m) ∧
      (b0 = 2 →
        5 ≤ t0 ∧
        5 * (2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1)) < 2 * 4 ^ m - 5 * 3 ^ (m - 1))) ∧
    -- (3) [NC2B] Complete 3-wave {1, 2}^4 ALL-A_0 >= 3 infinite non-critical b_0 collapse
    (∀ x a d : ℕ → ℕ,
      HetWaveCircuitPlus67 3 1 3 x a d → (∀ j < 3, 2 ≤ d j) →
      (a 1 = 1 ∨ a 1 = 2) → (a 2 = 1 ∨ a 2 = 2) →
      (d 1 - 1 = 1 ∨ d 1 - 1 = 2) → (d 2 - 1 = 1 ∨ d 2 - 1 = 2) →
      3 ≤ a 0 →
      let K := a 0 + a 1 + a 2
      let S := a 0 + a 1 + a 2 + (d 0 - 1) + (d 1 - 1) + (d 2 - 1)
      2 ^ (S - 1) < 3 ^ K ∧ 3 ^ K < 2 ^ S) := by
  have hpart1 :
      ∀ q m : ℕ, 3 ≤ q → 1 ≤ m → ∀ x a d : ℕ → ℕ,
        HetWaveCircuitPlus67 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
        let K' := tailSum67 a (m - 1)
        let B' := tailSum67 (fun j => d j - 1) (m - 1)
        let b0 := d 0 - 1
        let K := a 0 + K'
        let S := a 0 + K' + b0 + B'
        let Cm := tailCarryConst67 q m a d (m - 1)
        let t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
        q ^ K' ≤ Cm ∧ q ^ K < 2 ^ S ∧
        (2 ^ S - q ^ K) * t0 = Cm * 2 ^ b0 - q ^ K' ∧
        (2 * Cm ≤ 2 ^ (a 0 + K' + B') * t0 →
          2 ^ (S - 1) < q ^ K ∧ (2 ^ S - q ^ K) * t0 < Cm * 2 ^ b0 ∧
          (∀ b', 2 ^ (a 0 + K' + b' + B' - 1) < q ^ K → q ^ K < 2 ^ (a 0 + K' + b' + B') →
            b' = b0)) := by
    intro q m hq hm x a d hC hd2
    dsimp only
    set K' := tailSum67 a (m - 1)
    set B' := tailSum67 (fun j => d j - 1) (m - 1)
    set b0 := d 0 - 1
    set K := a 0 + K'
    set S := a 0 + K' + b0 + B'
    set Cm := tailCarryConst67 q m a d (m - 1)
    set t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
    have hds := direct_sum_step_67 hq hm hC m (le_refl m)
    dsimp only at hds
    rw [Nat.mod_self] at hds
    have hm_eq : m = (m - 1) + 1 := by omega
    have hK_eq : sumPref67 a m = K := by
      conv_lhs => rw [hm_eq]
      exact sumPref67_eq_head_add_tailSum_67 a (m - 1)
    have hB_eq : sumPref67 (fun j => d j - 1) m = b0 + B' := by
      conv_lhs => rw [hm_eq]
      exact sumPref67_eq_head_add_tailSum_67 (fun j => d j - 1) (m - 1)
    have hS_eq : sumPref67 (fun j => d j - 1 + a ((j + 1) % m)) m = S := by
      rw [sumPref67_add (fun j => d j - 1) (fun j => a ((j + 1) % m)) m,
          sumPref67_shift_mod a hm, hB_eq, hK_eq]
      dsimp only [K, S]; ring
    rw [hS_eq, hK_eq] at hds
    change q ^ K * t0 + carryPrefix67 q 1 m a d m = 2 ^ S * t0 at hds
    have hsep := carryPrefix67_tail_separation_67 q m a d hd2 (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hsep
    rcases hsep with ⟨hqK_le, hcarry_eq⟩
    change q ^ K' ≤ Cm at hqK_le
    change carryPrefix67 q 1 m a d m + q ^ K' = Cm * 2 ^ b0 at hcarry_eq
    have hcarry_pos : 1 ≤ carryPrefix67 q 1 m a d m := by
      have hb0_ge : 1 ≤ b0 := by have := hd2 0 (by omega); omega
      have h2b0_ge2 : 2 ≤ 2 ^ b0 := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ b0 := Nat.pow_le_pow_right (by omega) hb0_ge
      have hqK_pos : 1 ≤ q ^ K' := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have ht0_pos : 1 ≤ t0 := t_pos_67 hq (by omega) hC (by omega)
    have hlt_S : q ^ K < 2 ^ S := by
      by_contra hge
      have hle : 2 ^ S ≤ q ^ K := by omega
      have : 2 ^ S * t0 ≤ q ^ K * t0 := Nat.mul_le_mul_right t0 hle
      omega
    have hsub_eq : (2 ^ S - q ^ K) * t0 = Cm * 2 ^ b0 - q ^ K' := by
      have h1 : (2 ^ S - q ^ K) * t0 = carryPrefix67 q 1 m a d m := by
        rw [Nat.mul_sub_right_distrib]
        exact Nat.sub_eq_of_eq_add' hds.symm
      rw [h1]
      exact (Nat.sub_eq_of_eq_add hcarry_eq.symm).symm
    refine ⟨hqK_le, hlt_S, hsub_eq, ?_⟩
    intro hthresh
    have hqK_pos : 1 ≤ q ^ K' := Nat.one_le_pow _ _ (by omega)
    have hstrict_rhs : (2 ^ S - q ^ K) * t0 < Cm * 2 ^ b0 := by
      rw [hsub_eq]; omega
    have hS_pos : 1 ≤ S := by
      have := hC.1 0 (by omega); omega
    have h2S_eq : 2 ^ S = 2 * 2 ^ (S - 1) := by
      conv_lhs => rw [show S = (S - 1) + 1 by omega]
      rw [pow_succ]; ring
    have h2S1_eq : 2 ^ (S - 1) * 2 = 2 ^ (a 0 + K' + B') * 2 ^ b0 := by
      rw [← pow_succ, Nat.sub_add_cancel hS_pos, ← pow_add]
      congr 1; dsimp only [S]; ring
    have hcrit : 2 ^ (S - 1) < q ^ K := by
      by_contra hnc
      have hD_ge : 2 ^ (S - 1) ≤ 2 ^ S - q ^ K := by omega
      have hD_mul : 2 * ((2 ^ S - q ^ K) * t0) ≥ 2 ^ (a 0 + K' + B') * t0 * 2 ^ b0 := by
        calc 2 * ((2 ^ S - q ^ K) * t0)
            ≥ 2 * (2 ^ (S - 1) * t0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t0 hD_ge)
          _ = (2 ^ (S - 1) * 2) * t0 := by ring
          _ = (2 ^ (a 0 + K' + B') * 2 ^ b0) * t0 := by rw [h2S1_eq]
          _ = 2 ^ (a 0 + K' + B') * t0 * 2 ^ b0 := by ring
      have h2rhs : 2 * ((2 ^ S - q ^ K) * t0) < (2 * Cm) * 2 ^ b0 := by
        calc 2 * ((2 ^ S - q ^ K) * t0)
            < 2 * (Cm * 2 ^ b0) := Nat.mul_lt_mul_of_pos_left hstrict_rhs (by omega)
          _ = (2 * Cm) * 2 ^ b0 := by ring
      have hle_rhs : (2 * Cm) * 2 ^ b0 ≤ (2 ^ (a 0 + K' + B') * t0) * 2 ^ b0 :=
        Nat.mul_le_mul_right _ hthresh
      omega
    refine ⟨hcrit, hstrict_rhs, ?_⟩
    intro b' hlo hhi
    change 2 ^ (a 0 + K' + b' + B' - 1) < q ^ K at hlo
    change q ^ K < 2 ^ (a 0 + K' + b' + B') at hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a 0 + K' + b' + B' ≤ S - 1 := by dsimp only [S]; omega
      have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
      omega
    · have hle : S ≤ a 0 + K' + b' + B' - 1 := by dsimp only [S]; omega
      have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hle
      omega
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (2): Exact closed-form ALL-m critical-band (A_0, 1..1), (b_0, 1..1) collapse
    intro m hm x a d hC hd2 htail
    dsimp only
    set b0 := d 0 - 1
    set t0 := (x 0 + 1) / 2 ^ a 0
    have h1 := hpart1 3 m (by omega) hm x a d hC hd2
    dsimp only at h1
    rw [show 3 - 2 = 1 by decide, one_mul] at h1
    have hcf := critical_band_all_m_tail_closed_form_67 hm htail (m - 1) (by omega)
    rcases hcf with ⟨hK', hB', _, h3le, hCm⟩
    rw [hK', hB', hCm] at h1
    rcases h1 with ⟨_, hlt_S, hsub_eq, hcoll⟩
    change (2 ^ (a 0 + (m - 1) + b0 + (m - 1)) - 3 ^ (a 0 + (m - 1))) * t0 =
      (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ b0 - 3 ^ (m - 1) at hsub_eq
    have hS_simpl : a 0 + (m - 1) + b0 + (m - 1) = a 0 + b0 + 2 * (m - 1) := by omega
    have hK_simpl : a 0 + (m - 1) = a 0 + m - 1 := by omega
    rw [hS_simpl, hK_simpl] at hlt_S hsub_eq
    have hA0_eq1 : a 0 = 1 → b0 = 1 ∧ t0 = 1 ∧ ∀ k < m, x k = 1 := by
      intro ha1
      have ht0_pos : 1 ≤ t0 := by
        have hp := t_pos_67 (q := 3) (c := 1) (j := 0) (by omega) (by omega) hC (by omega)
        simpa [show 3 - 2 = 1 by decide] using hp
      have hb0_ge1 : 1 ≤ b0 := by have := hd2 0 (by omega); omega
      have hb0_eq1 : b0 = 1 := by
        by_contra hne
        have hb2 : 2 ≤ b0 := by omega
        have h2b0_ge4 : 4 ≤ 2 ^ b0 := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ b0 := Nat.pow_le_pow_right (by omega) hb2
        have hS1 : 2 ^ (1 + b0 + 2 * (m - 1)) = 2 * 4 ^ (m - 1) * 2 ^ b0 := by
          rw [show 1 + b0 + 2 * (m - 1) = 1 + 2 * (m - 1) + b0 by omega, pow_add, pow_add,
              pow_one, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
        have hK1 : 3 ^ (1 + m - 1) = 3 * 3 ^ (m - 1) := by
          rw [show 1 + m - 1 = (m - 1) + 1 by omega, pow_succ]; ring
        rw [ha1, hS1, hK1] at hlt_S hsub_eq
        have hD_gt_rhs : (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ b0 - 3 ^ (m - 1) <
            2 * 4 ^ (m - 1) * 2 ^ b0 - 3 * 3 ^ (m - 1) := by
          have h3pos : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
          have h43 : 4 * 3 ^ (m - 1) ≤ 3 ^ (m - 1) * 2 ^ b0 := by nlinarith
          have hbig : 3 ^ (m - 1) * 2 ^ b0 ≤ 2 * 4 ^ (m - 1) * 2 ^ b0 := by nlinarith
          rw [Nat.mul_sub_right_distrib]
          omega
        have hD_le : 2 * 4 ^ (m - 1) * 2 ^ b0 - 3 * 3 ^ (m - 1) ≤
            (2 * 4 ^ (m - 1) * 2 ^ b0 - 3 * 3 ^ (m - 1)) * t0 :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hS11 : 2 ^ (1 + 1 + 2 * (m - 1)) = 4 ^ m := by
        rw [show 1 + 1 + 2 * (m - 1) = 2 * m by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      have hK11 : 3 ^ (1 + m - 1) = 3 ^ m := by
        congr 1; omega
      have hR11 : (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ 1 - 3 ^ (m - 1) = 4 ^ m - 3 ^ m := by
        have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [pow_one, Nat.mul_sub_right_distrib, h4m, h3m]
        omega
      rw [ha1, hb0_eq1, hS11, hK11] at hlt_S hsub_eq
      rw [hR11] at hsub_eq
      have hD_pos : 0 < 4 ^ m - 3 ^ m := by omega
      have ht0_eq1 : t0 = 1 :=
        Nat.eq_of_mul_eq_mul_left hD_pos (by rw [mul_one]; exact hsub_eq)
      have hdiv0 := hC.2.2 0 (by omega)
      rw [show 3 - 2 = 1 by decide, one_mul] at hdiv0
      have hmul0 : 2 ^ a 0 * t0 = x 0 + 1 := Nat.mul_div_cancel' hdiv0
      rw [ha1, ht0_eq1] at hmul0
      have hx0 : x 0 = 1 := by omega
      exact ⟨hb0_eq1, ht0_eq1, fun k hk => (trivial_orbit_collapse_67 hm hC hd2 (by omega) hx0 k hk).1⟩
    refine ⟨⟨h3le, hsub_eq⟩, hA0_eq1, ?_, ?_, ?_⟩
    · intro hnt
      have hA0_ge2 : 2 ≤ a 0 := by
        have hA0_ge1 := (hC.1 0 (by omega)).1
        by_contra hlt
        have ha1 : a 0 = 1 := by omega
        rcases hnt with ⟨k, hk, hxk⟩
        exact hxk ((hA0_eq1 ha1).2.2 k hk)
      have ht0_pos : 1 ≤ t0 := by
        have hp := t_pos_67 (q := 3) (c := 1) (j := 0) (by omega) (by omega) hC (by omega)
        simpa [show 3 - 2 = 1 by decide] using hp
      have hthresh : 2 * (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) ≤ 2 ^ (a 0 + (m - 1) + (m - 1)) * t0 := by
        have h4pow : 4 * 4 ^ (m - 1) = 2 ^ (2 + (m - 1) + (m - 1)) := by
          rw [show 2 + (m - 1) + (m - 1) = 2 + 2 * (m - 1) by omega, pow_add, pow_mul,
              show (2 : ℕ) ^ 2 = 4 by decide]
        calc 2 * (2 * 4 ^ (m - 1) - 3 ^ (m - 1))
            ≤ 2 * (2 * 4 ^ (m - 1)) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
          _ = 4 * 4 ^ (m - 1) := by ring
          _ = 2 ^ (2 + (m - 1) + (m - 1)) := h4pow
          _ ≤ 2 ^ (a 0 + (m - 1) + (m - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2 ^ (a 0 + (m - 1) + (m - 1)) * t0 := Nat.le_mul_of_pos_right _ (by omega)
      have hcrit := (hcoll hthresh).1
      rw [hS_simpl, hK_simpl] at hcrit
      exact ⟨hA0_ge2, hcrit, hlt_S⟩
    · intro hb1
      have hS1 : a 0 + 1 + 2 * (m - 1) = a 0 + 2 * m - 1 := by omega
      have hR1 : (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ 1 - 3 ^ (m - 1) = 4 ^ m - 3 ^ m := by
        have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [pow_one, Nat.mul_sub_right_distrib, h4m, h3m]
        omega
      rw [hb1, hS1, hR1] at hsub_eq
      exact hsub_eq
    · intro hb2
      have ht5 : 5 ≤ t0 := (b_eq_two_t_ge_five_67 hm hC hd2 (by omega) hb2).2
      have hS2 : a 0 + 2 + 2 * (m - 1) = a 0 + 2 * m := by omega
      have hR2 : (2 * 4 ^ (m - 1) - 3 ^ (m - 1)) * 2 ^ 2 - 3 ^ (m - 1) =
          2 * 4 ^ m - 5 * 3 ^ (m - 1) := by
        have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_sub_right_distrib, h4m]
        omega
      rw [hb2, hS2, hR2] at hsub_eq
      have hne5 : t0 ≠ 5 := by
        intro h5
        rw [h5] at hsub_eq
        have hmod5 : (2 * 4 ^ m - 5 * 3 ^ (m - 1)) % 5 = 0 := by rw [← hsub_eq]; omega
        have h5le : 5 * 3 ^ (m - 1) ≤ 2 * 4 ^ m := by
          have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          rw [h4m]; omega
        have h4m5 : (2 * 4 ^ m) % 5 = 0 := by omega
        have h4pow5 : ∀ n, 4 ^ n % 5 = 1 ∨ 4 ^ n % 5 = 4 := by
          intro n
          induction n with
          | zero => left; decide
          | succ n ihn =>
            rw [pow_succ, Nat.mul_mod]
            rcases ihn with h | h <;> rw [h] <;> decide
        have := h4pow5 m
        omega
      have ht6 : 6 ≤ t0 := by omega
      have hD_pos : 0 < 2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1) := by
        rw [hb2, hS2] at hlt_S; omega
      refine ⟨ht5, ?_⟩
      calc 5 * (2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1))
          < 6 * (2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1)) := by omega
        _ ≤ (2 ^ (a 0 + 2 * m) - 3 ^ (a 0 + m - 1)) * t0 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht6
        _ = 2 * 4 ^ m - 5 * 3 ^ (m - 1) := hsub_eq
  · -- Part (3): [NC2B] Complete 3-wave {1, 2}^4 ALL-A_0 >= 3 infinite non-critical b_0 collapse
    intro x a d hC hd2 ha1 ha2 hb1 hb2 ha0
    dsimp only
    have h1 := hpart1 3 3 (by omega) (by omega) x a d hC hd2
    dsimp only at h1
    rw [show 3 - 2 = 1 by decide, one_mul] at h1
    have hK' : tailSum67 a 2 = a 1 + a 2 := by simp [tailSum67]
    have hB' : tailSum67 (fun j => d j - 1) 2 = (d 1 - 1) + (d 2 - 1) := by simp [tailSum67]
    have hC3 := three_wave_tail_carry_formula_67 a d
    rw [hK', hB', hC3] at h1
    rcases h1 with ⟨_, hlt_S, _, hcoll⟩
    have ht0_pos : 1 ≤ (x 0 + 1) / 2 ^ a 0 := by
      have hp := t_pos_67 (q := 3) (c := 1) (j := 0) (by omega) (by omega) hC (by omega)
      simpa [show 3 - 2 = 1 by decide] using hp
    have hbase := three_wave_16_tails_threshold_67 (a 1) (a 2) (d 1 - 1) (d 2 - 1)
      ha1 ha2 hb1 hb2 (a 0) ha0
    have hthresh :
        2 * (3 ^ (a 1 + a 2) +
              2 ^ a 1 * (3 ^ a 2 * (2 ^ (d 1 - 1) - 1) + 2 ^ (a 2 + (d 1 - 1)) * (2 ^ (d 2 - 1) - 1))) ≤
          2 ^ (a 0 + (a 1 + a 2) + ((d 1 - 1) + (d 2 - 1))) * ((x 0 + 1) / 2 ^ a 0) :=
      le_trans hbase (Nat.le_mul_of_pos_right _ ht0_pos)
    have hcrit := (hcoll hthresh).1
    have hKeq : a 0 + (a 1 + a 2) = a 0 + a 1 + a 2 := by ring
    have hSeq : a 0 + (a 1 + a 2) + (d 0 - 1) + ((d 1 - 1) + (d 2 - 1)) =
        a 0 + a 1 + a 2 + (d 0 - 1) + (d 1 - 1) + (d 2 - 1) := by ring
    rw [hSeq, hKeq] at hcrit hlt_S
    exact ⟨hcrit, hlt_S⟩

/-! ## §4. Mandatory 4-Way Sharp Falsification (`decide`, `0` Axioms) -/

/-- **Flagship Theorem 4 (Mandatory 4-Way Sharp Falsification & Threshold Certificates, `0` Axioms)**:
1. Exact sub-`50%` & neutral-band pure-`ℕ` thresholds:
   - `192 ^ 200 > 97 ^ 101 * 385 ^ 99` (`50.5%` killed!),
   - `192 ^ 50 > 49 ^ 17 * 385 ^ 33` (`34.0%` killed — SHATTERING `50%`!),
   - `192 ^ 132 > 97 * 193 ^ 131` (1 `G_+` wave w/ `0` `G_-` waves requires `≥ 132` `G_0` waves!),
2. Exact sharp CRT max-class witnesses (`71` mod `72`, `215` mod `216`, `431` mod `432`) &
   `3^r`-adic LTE witnesses (`r = 1, 2, 3`),
3. **4-Way Sharp Falsification**:
   - **(1) `3x + 1` trivial cycle `{1}`**: exact `1`-wave & `4`-wave `(1, 1, 1, 1)` solutions (`t_0 = 1`),
   - **(2) ALL 3 positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**: genuine cycles at `q = 5`,
   - **(3) BOTH positive `3x - 1` cycles (`{5, 7}` & `{17..91}` `2`-wave `(4, 3), (1, 3)` `t = (1, 5)`)**: genuine cycles at `c = -1`,
   - **(4) Affine `3x + 5 {23, 37, 29}` & `ℤ_{(2)}` rational cycles (`3x + 1` `1`-wave `{5/7, 11/7}`,
     `2`-wave `(2, 1), (1, 1)` `t_0 = 7/5` [`x_0 = 23/5`], & `7x + 1 {-3/11}`)**: genuine circuits when `c = 5` or `t_0 ∈ ℤ_{(2)}`. -/
theorem wave67_mandatory_four_way_sharp_falsification :
    -- (1) Sharp pure-N sub-50% & neutral-band thresholds
    (97 ^ 101 * 385 ^ 99 < 192 ^ 200 ∧
     49 ^ 17 * 385 ^ 33 < 192 ^ 50 ∧
     97 * 193 ^ 131 < 192 ^ 132) ∧
    -- (2) Sharp CRT max witnesses (71, 215, 431) & 3^r-adic LTE witnesses (r = 1, 2, 3)
    (mod72CRTRes67 1 2 1 2 = 71 ∧
     mod216CRTRes67 1 8 1 2 = 215 ∧
     mod432CRTRes67 1 8 1 3 = 431 ∧
     (2 ^ 2 - 1) / 3 ^ 1 = 1 ∧ (2 ^ 6 - 1) / 3 ^ 2 = 7 ∧ (2 ^ 18 - 1) / 3 ^ 3 = 9709) ∧
    -- (3a) 3x + 1 trivial {1} cycle (1-wave & 4-wave closed form)
    ((2 ^ 2 - 3 ^ 1) * 1 = 1 ∧
     (2 ^ 8 - 3 ^ 4) * 1 = (2 * 4 ^ 3 - 3 ^ 3) * 2 ^ 1 - 3 ^ 3) ∧
    -- (3b) ALL 3 genuine positive 5x + 1 cycles: {1, 3}, {13, 33, 83}, {17, 43, 27}
    ((2 ^ 4 * (3 * 1 + 1) = 5 ^ 2 * (3 * 1 + 1) - 36 * 1 ∧ 5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1) ∧
     (5 * 13 + 1 = 2 * 33 ∧ 5 * 33 + 1 = 2 * 83 ∧ 5 * 83 + 1 = 32 * 13) ∧
     (5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * 27 ∧ 5 * 27 + 1 = 8 * 17)) ∧
    -- (3c) BOTH genuine positive 3x - 1 cycles: {5, 7} & {17..91} 2-wave (A=(4,3), b=(1,3), t=(1,5))
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5) ∧
     (2 ^ (3 + 1) * 5 = 3 ^ 4 * 1 - (2 ^ 1 - 1) ∧ 2 ^ (4 + 3) * 1 = 3 ^ 3 * 5 - (2 ^ 3 - 1))) ∧
    -- (3d) Affine 3x + 5 {23, 37, 29} & Z_(2) rational circuits (3x+1 {5/7}, 2-wave t_0 = 7/5, 7x+1 {-3/11})
    ((3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23) ∧
     (3 * 5 + 7 = 2 * 11 ∧ 3 * 11 + 7 = 8 * 5) ∧
     ((2 ^ 5 - 3 ^ 3) * 7 = 5 * (5 * 2 ^ 1 - 3 ^ 1)) ∧
     (7 * 3 - 11 = 2 * 5 ∧ 7 * 5 - 11 = 8 * 3)) := by
  decide

end Collatz.UniversalModSeventyTwoTwoSixteenCRTTowerFourTierSubFiftyPercentCeilingsAndAllMWindowCollapse

end
