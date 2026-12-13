module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Universal Uncapped Master Surplus Law, `t_j ≥ 3`-Sharpened All-`a_j` Density Ceilings (`57.14%`),
# General-`q` Multi-Tier Ceilings, & Infinite `m`-Wave / `3`-Wave Direct-Sum Collapse
(`0` `Collatz/` Deps, `0` `ℝ`, `0` `ZMod`, ONLY `2` Mathlib Tactic Imports)

This standalone pure-theory module (ONLY `2` Mathlib tactic imports, `0` `Collatz/` dependencies,
`0` `ℝ`, `0` `ZMod`, zero finite tables/censuses) establishes four sharp infinite-family theorems
for arbitrary `m`-wave `q x ± c` circuits (`∀` odd `q ≥ 3`, odd `c ≥ 1`, `∀ m ≥ 1`, UNBOUNDED `a_j, d_j`):

1. **Grand Unified 3-Line Master Surplus Lemma & `t_j ≥ 3`-Sharpened Uncapped All-`a_j` `3x + 1`
   Density Ceilings (`§1`, `[NA2A]` + Major Sharpening!)**:
   - **Grand Unified 3-Line Master Lemma (`∀` odd `q ≥ 3, R, M, T, A_min ≥ 1`)**:
     if `M * q ^ A ≤ R * 2 ^ (A + b)`, `A_min ≤ A`, and `T ≤ t`, then
     `(2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) < (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t)`.
   - **`[NA2A]` Base Uncapped Ceiling (`∀ m ≥ 1`, ZERO cap on `a_j`, `3 ^ a_j ≤ 2 * 2 ^ (a_j + b_j)`)**:
     `4 ^ |G_+| * 16 ^ |G_-| ≤ 3 ^ |G_+| * 33 ^ |G_-|` (killing `|G_+|/|G_±| ≥ 13/18 = 72.22%`).
   - **`t_j ≥ 3`-Sharpened Uncapped Ceiling (`∀ m ≥ 1`, ZERO cap on `a_j`!)**:
     combining the universal `b_j ≥ 2 ⇒ t_j ≥ 3` lock with the Master Lemma boosts `G_+` from `4/3 → 12/7`
     and `G_-` from `16/33 → 48/97`, **SLASHING the uncapped density ceiling from `72.22%` down to
     `57.14%` (`4/7`)**: `12 ^ |G_+| * 48 ^ |G_-| ≤ 7 ^ |G_+| * 97 ^ |G_-|`!
   - **Deep Multi-Tier `G_++` (`4 * 3^A ≤ 2^(A+b)`, `F_j ≥ 3`) vs `G_--` (`3^A ≤ 4 * 2^(A+b)`, `F_j > 32/129`)**:
     `3 ^ |G_++| * 32 ^ |G_--| ≤ 129 ^ |G_--|` (killing `|G_++|/(|G_++| + |G_--|) ≥ 9/16 = 56.25%` even
     with `4×`-expanding waves and ZERO cap on `a_j`!).

2. **Universal ALL-Odd-`q ≥ 3` Uncapped Multi-Tier Surplus & Sharp General-`q` Local-Factor Laws (`§2`)**:
   - **Universal ALL-Odd-`q ≥ 3` Uncapped Density Ceiling (`∀` odd `q ≥ 3, ∀ m ≥ 1`, ZERO cap on `a_j`!)**:
     on any `q x + 1` `m`-wave circuit with `q ^ a_j ≤ 2 * 2 ^ (a_j + b_j)`,
     `4 ^ |G_+(q)| * 2 ^ |G_-(q)| ≤ 3 ^ |G_+(q)| * 5 ^ |G_-(q)|` (killing `≥ 16/21 = 76.19%`!).
   - **Universal ALL-Odd-`q ≥ 3` Super-Unit Contraction Kill (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
     NO `q x + 1` `m`-wave circuit can satisfy `∀ j < m, 2 * q ^ a_j ≤ 2 ^ (a_j + b_j)`.
   - **`[MZ2]` Sharp General-`q` Small-`A` Local-Factor Thresholds (`∀ m ≥ 1`)**:
     `5x + 1` kills ALL `m ≥ 1` with `∀ j < m, a_j ≤ 4 ∧ a_j + 2 ≤ b_j` (sharply attained at `b = a + 1`
     by `{1, 3}` and `{13, 33, 83}`!), and `7x + 1` kills ALL `m ≥ 1` with `(a_j, b_j)` in
     `{(1, ≥ 3), (2, ≥ 5), (3, ≥ 6), (4, ≥ 8)}`.

3. **Universal `∀ m ≥ 1` Direct-Sum Identity, Pure-`ℕ` `m`-Wave CRT–RHS Clash, & Infinite `3`-Wave
   Direct-Sum Window Collapse (`§3`, `[MY2 + MZ2]` `m`-Wave & `3`-Wave Lift!)**:
   - **Universal `∀ m ≥ 1` Direct-Sum Identity & Pure-`ℕ` `m`-Wave CRT–RHS Clash**:
     for EVERY odd `q ≥ 3, c ≥ 1, m ≥ 1`, `q ^ K < 2 ^ S`, `(2 ^ S - q ^ K) * t 0 = carryPrefix66 q c m a d m`,
     and `∀ r0 ≤ t 0, (2 ^ S - q ^ K) * r0 ≤ carryPrefix66 q c m a d m`!
   - **Universal `3`-Wave Direct-Sum & General `(A_1, A_2, b_1, b_2)` Non-Critical `b_0` Collapse**:
     `(2 ^ S - q ^ K) * t 0 = C3 * 2 ^ b_0 - q ^ (a 1 + a 2)`, killing ALL non-critical `b_0` (`q ^ K < 2 ^ (S - 1)`)
     whenever `2 * C3 ≤ 2 ^ (a 0 + a 1 + a 2 + b_1 + b_2)`.
   - **Infinite Parametric `3`-Wave Critical-Band `(A_0, 1, 1), (b_0, 1, 1)` Theorem (`3x + 1`, `∀ A_0, b_0 ≥ 1`)**:
     exact `(2 ^ (A_0 + b_0 + 4) - 3 ^ (A_0 + 2)) * t 0 = 23 * 2 ^ b_0 - 9`, unconditional `b_0 ≥ 2` & `5 ≤ t 0`
     (`7 ≤ t 0` for `A_0` odd), sharp squeeze `5 * D < 23 * 2 ^ b_0`, ALL non-critical `b_0` dead for ALL `A_0 ≥ 1`,
     universal `b_0`-uniqueness for ALL `A_0 ≥ 1`, AND complete ALL-`A_0` elimination for `d 0 ∈ {2..9}` (`b_0 ∈ {1..8}`)!

4. **Mandatory 4-Way Sharp Falsification (`§4`, `decide`, `0` axioms)**:
   Verifies all four pure-`ℕ` ceiling thresholds, `3x + 1 {1}` (exact `3`-wave carry `37 = 23 * 2 - 9`),
   ALL 3 positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), BOTH positive `3x - 1` cycles,
   affine `3x + 5 {23, 37, 29}`, and `ℤ_{(2)}` (`3x + 1 {5/7}` & `7x + 1 {-3/11}`).
-/

namespace Collatz.UniversalUncappedMasterSurplusGeneralQMultiTierAndInfiniteThreeWaveCollapse

/-! ## §0. Public Definitions -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`∀ j < m`, `a j ≥ 1`, `d j ≥ 1`, `x j` odd,
`2 ^ a j ∣ (q - 2) * x j + c`, and exact wave-transition equation). -/
def HetWaveCircuitPlus66 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j + c)

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPref66 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPref66 f k + f k

/-- Prefix product `∏_{j=0}^{k-1} f j`. -/
def prodPref66 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodPref66 f k * f k

/-- Exact `k`-step direct-sum carry prefix for an arbitrary `m`-wave `q x + c` circuit, satisfying
`q ^ sumPref66 a k * t 0 + carryPrefix66 q c m a d k = 2 ^ sumPref66 (fun j => d j - 1 + a ((j + 1) % m)) k * t (k % m)`.
At `k = m`, `(2 ^ S - q ^ K) * t 0 = carryPrefix66 q c m a d m` for EVERY `m ≥ 1`! -/
def carryPrefix66 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      q ^ a k * carryPrefix66 q c m a d k +
        2 ^ sumPref66 (fun j => d j - 1 + a ((j + 1) % m)) k * (2 ^ (d k - 1) - 1) * c

/-! ## §0b. Private Helpers: Reduced Recurrence, Prefix Algebra, `t_j ≥ 3` Lock, & `3^A` Growth -/

private theorem prev_lt_66 {m j : ℕ} (hm : 1 ≤ m) : (j + m - 1) % m < m :=
  Nat.mod_lt _ (by omega)

private theorem prev_next_eq_66 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ((j + m - 1) % m + 1) % m = j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, hinner, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hinner : (j - 1) % m = j - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right,
        hinner, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem pow_odd_mod_two_66 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_66 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem two_pow_mod_three_66 : ∀ n, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem three_pow_mod_four_66 : ∀ n, 3 ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem two_pow_ge_mod_four_66 {e : ℕ} (he : 2 ≤ e) : 2 ^ e % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  rw [pow_add]; omega

private theorem two_pow_ge_mod_eight_66 {e : ℕ} (he : 3 ≤ e) : 2 ^ e % 8 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
  rw [pow_add]; omega

private theorem three_pow_mod_eight_66 : ∀ n, 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem reduced_t_rec_plus_66 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus66 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    q ^ a j * t j + (2 ^ (d j - 1) - 1) * c =
      2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := by
  dsimp only
  have ha1 : 1 ≤ a j := (hC.1 j hj).1
  have hd1 : 1 ≤ d j := (hC.1 j hj).2.1
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have ht_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have ht_next :
      2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
        (q - 2) * x ((j + 1) % m) + c :=
    Nat.mul_div_cancel' (hC.2.2 _ hj1)
  have hrec := hC.2.1 j hj
  have hmul :
      2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) =
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) := by
    have hL :
        2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) =
          q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
      calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c)
          = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) +
              2 ^ a j * (2 ^ (d j - 1) - 1) * c := by ring
        _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [ht_j]
    have hR :
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) =
          2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
      have hexp : a j + (d j - 1) = a j + d j - 1 := by omega
      calc 2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))
          = 2 ^ a j * (2 ^ (d j - 1) * (2 ^ a ((j + 1) % m) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))) := by
                rw [pow_add]; ring
        _ = (2 ^ a j * 2 ^ (d j - 1)) * ((q - 2) * x ((j + 1) % m) + c) := by
              rw [ht_next]; ring
        _ = 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
              rw [← pow_add, hexp]
    rw [hL, hR, hrec]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private theorem sumPref66_add (f g : ℕ → ℕ) :
    ∀ k, sumPref66 (fun j => f j + g j) k = sumPref66 f k + sumPref66 g k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumPref66, ih]; omega

private theorem sumPref66_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumPref66 f k = sumPref66 g k := by
  intro k hfg
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumPref66, ih (fun j hj => hfg j (by omega)), hfg k (by omega)]

private theorem sumPref66_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref66 (fun j => f ((j + 1) % m)) m = sumPref66 f m := by
  have h1 : ∀ k, sumPref66 (fun j => f (j + 1)) k + f 0 = sumPref66 f (k + 1) := by
    intro k
    induction k with
    | zero => simp [sumPref66]
    | succ k ih => simp only [sumPref66] at ih ⊢; omega
  have hsplit : sumPref66 (fun j => f ((j + 1) % m)) m =
      sumPref66 (fun j => f ((j + 1) % m)) (m - 1) + f 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hm_eq]
    simp only [sumPref66]
    have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
    rw [hwrap]
  have hmid : sumPref66 (fun j => f ((j + 1) % m)) (m - 1) =
      sumPref66 (fun j => f (j + 1)) (m - 1) :=
    sumPref66_congr (m - 1) (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
  rw [hsplit, hmid, h1 (m - 1), Nat.sub_add_cancel hm]

private theorem sum_ad_shift_66 {m : ℕ} {a d : ℕ → ℕ} (hm : 1 ≤ m)
    (had : ∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) :
    sumPref66 (fun j => d j - 1 + a ((j + 1) % m)) m = sumPref66 (fun j => a j + (d j - 1)) m := by
  rw [sumPref66_add, sumPref66_shift_mod a hm, sumPref66_add]
  have _ := had
  omega

private theorem prodPref66_mul (f g : ℕ → ℕ) :
    ∀ k, prodPref66 (fun j => f j * g j) k = prodPref66 f k * prodPref66 g k := by
  intro k
  induction k with
  | zero => simp [prodPref66]
  | succ k ih => simp only [prodPref66, ih]; ring

private theorem prodPref66_pow (b : ℕ) (f : ℕ → ℕ) :
    ∀ k, prodPref66 (fun j => b ^ f j) k = b ^ sumPref66 f k := by
  intro k
  induction k with
  | zero => simp [prodPref66, sumPref66]
  | succ k ih => simp only [prodPref66, sumPref66, ih, pow_add]

private theorem prodPref66_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → prodPref66 f k = prodPref66 g k := by
  intro k hfg
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodPref66, ih (fun j hj => hfg j (by omega)), hfg k (by omega)]

private theorem prodPref66_pos {f : ℕ → ℕ} :
    ∀ k, (∀ j < k, 1 ≤ f j) → 0 < prodPref66 f k := by
  intro k hf
  induction k with
  | zero => simp [prodPref66]
  | succ k ih =>
    simp only [prodPref66]
    exact Nat.mul_pos (ih (fun j hj => hf j (by omega))) (by have := hf k (by omega); omega)

private theorem prodPref66_le_prodPref66 {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j ≤ g j) → prodPref66 f k ≤ prodPref66 g k := by
  intro k hle
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [prodPref66]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle k (by omega))

private theorem prodPref66_lt_prodPref66 {f g : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ j < k, f j < g j) → prodPref66 f k < prodPref66 g k := by
  intro k hk hlt
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prodPref66]
    by_cases hk0 : k = 0
    · subst hk0; simp only [prodPref66, one_mul]; exact hlt 0 (by omega)
    · have ih' := ih (by omega) (fun j hj => hlt j (by omega))
      have hk_lt := hlt k (by omega)
      have hg_pos : 0 < g k := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_of_lt hk_lt))
        (Nat.mul_lt_mul_of_pos_right ih' hg_pos)

private theorem prodPref66_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref66 (fun j => f ((j + 1) % m)) m = prodPref66 f m := by
  have h1 : ∀ k, prodPref66 (fun j => f (j + 1)) k * f 0 = prodPref66 f (k + 1) := by
    intro k
    induction k with
    | zero => simp [prodPref66]
    | succ k ih =>
      simp only [prodPref66]
      calc prodPref66 (fun j => f (j + 1)) k * f (k + 1) * f 0
          = (prodPref66 (fun j => f (j + 1)) k * f 0) * f (k + 1) := by ring
        _ = prodPref66 f (k + 1) * f (k + 1) := by rw [ih]
        _ = prodPref66 f k * f k * f (k + 1) := by rfl
  have hsplit : prodPref66 (fun j => f ((j + 1) % m)) m =
      prodPref66 (fun j => f ((j + 1) % m)) (m - 1) * f 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hm_eq]
    simp only [prodPref66]
    have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
    rw [hwrap]
  have hmid : prodPref66 (fun j => f ((j + 1) % m)) (m - 1) =
      prodPref66 (fun j => f (j + 1)) (m - 1) :=
    prodPref66_congr (m - 1) (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
  rw [hsplit, hmid, h1 (m - 1), Nat.sub_add_cancel hm]

private theorem three_pow_gt_two_pow_shift_66 {A0 shift : ℕ} (h0 : 2 ^ (A0 + shift) < 3 ^ A0) :
    ∀ A ≥ A0, 2 ^ (A + shift) < 3 ^ A := by
  intro A hA
  obtain ⟨k, rfl⟩ : ∃ k, A = A0 + k := ⟨A - A0, by omega⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hexp : A0 + (k + 1) + shift = (A0 + k + shift) + 1 := by omega
    rw [hexp, show A0 + (k + 1) = (A0 + k) + 1 by omega, pow_succ, pow_succ]
    omega

/-- Exact product conservation identity on any `q x + c` `m`-wave circuit. -/
private theorem prod_conservation_66 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus66 q c m x a d) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    prodPref66 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
      prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
  dsimp only
  set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
  calc prodPref66 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m
      = prodPref66 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
          prodPref66_congr m (fun j hj => reduced_t_rec_plus_66 hq hm hC hj)
    _ = 2 ^ sumPref66 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref66 t m := by
          rw [prodPref66_mul, prodPref66_pow, prodPref66_shift_mod t hm]
    _ = 2 ^ sumPref66 (fun j => a j + (d j - 1)) m * prodPref66 t m := by
          rw [sum_ad_shift_66 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
    _ = prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
          rw [prodPref66_mul, prodPref66_pow]

/-- Universal positivity of `t j` on any `q x + c` circuit with `1 ≤ c`. -/
private theorem t_pos_plus_66 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hc : 1 ≤ c) (hC : HetWaveCircuitPlus66 q c m x a d) {j : ℕ} (hj : j < m) :
    1 ≤ ((q - 2) * x j + c) / 2 ^ a j := by
  have heq := Nat.mul_div_cancel' (hC.2.2 j hj)
  by_contra h0
  have hz : ((q - 2) * x j + c) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
  rw [hz, mul_zero] at heq; omega

/-- Universal `3x + 1` oddness & `t_j ≥ 3` lock whenever `3 ≤ d j ∨ a j % 2 = 0`. -/
private theorem three_x_plus_one_t_odd_and_ge3_66 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus66 3 1 m x a d) (hd2 : ∀ i < m, 2 ≤ d i)
    {j : ℕ} (hj : j < m) :
    let t := fun i => (x i + 1) / 2 ^ a i
    t j % 2 = 1 ∧ 1 ≤ t j ∧ ((3 ≤ d j ∨ a j % 2 = 0) → 3 ≤ t j) := by
  dsimp only
  set t := fun i => (x i + 1) / 2 ^ a i
  have hrec := reduced_t_rec_plus_66 (q := 3) (c := 1) (by decide) hm hC hj
  simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
  change 3 ^ a j * t j + (2 ^ (d j - 1) - 1) = 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) at hrec
  have hdj : 2 ≤ d j := hd2 j hj
  have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_66 (by omega)
  have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
  have h3_odd : 3 ^ a j % 2 = 1 := pow_odd_mod_two_66 (by decide) (a j)
  have h2R_even : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_66 (by omega)
  have hmod2 : (3 ^ a j * t j + (2 ^ (d j - 1) - 1)) % 2 = 0 := by
    rw [hrec, Nat.mul_mod, h2R_even]; simp
  have hsub_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have ht_odd : t j % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod (3 ^ a j), h3_odd, hsub_odd] at hmod2
    have hpar : t j % 2 = 0 ∨ t j % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · rw [h0] at hmod2; simp at hmod2
    · exact h1
  have ht_pos : 1 ≤ t j := by rw [← ht_odd]; exact Nat.mod_le _ _
  refine ⟨ht_odd, ht_pos, ?_⟩
  intro hcond
  -- First prove: if a j % 2 = 0, then incoming mod 3 forces t j % 3 ≠ 1, hence t j ≠ 1!
  have heven_ge3 : a j % 2 = 0 → 3 ≤ t j := by
    intro haj0
    set j_prev := (j + m - 1) % m
    have hj_prev : j_prev < m := prev_lt_66 (j := j) hm
    have hrec_p := reduced_t_rec_plus_66 (q := 3) (c := 1) (by decide) hm hC hj_prev
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec_p
    rw [show (j_prev + 1) % m = j from prev_next_eq_66 hm hj] at hrec_p
    change 3 ^ a j_prev * t j_prev + (2 ^ (d j_prev - 1) - 1) =
      2 ^ (d j_prev - 1 + a j) * t j at hrec_p
    have h3_dvd : 3 ^ a j_prev % 3 = 0 := by
      have ha_p : 1 ≤ a j_prev := (hC.1 j_prev hj_prev).1
      obtain ⟨k, hk⟩ : ∃ k, a j_prev = k + 1 := ⟨a j_prev - 1, by omega⟩
      rw [hk, pow_succ]; omega
    have h2bp_ge1 : 1 ≤ 2 ^ (d j_prev - 1) := Nat.one_le_pow _ _ (by decide)
    have hmod3 : (2 ^ (d j_prev - 1 + a j) * t j) % 3 = (2 ^ (d j_prev - 1) - 1) % 3 := by
      rw [← hrec_p, Nat.add_mod, Nat.mul_mod (3 ^ a j_prev), h3_dvd]; simp
    have h2sum := two_pow_mod_three_66 (d j_prev - 1 + a j)
    have h2bp := two_pow_mod_three_66 (d j_prev - 1)
    rw [Nat.mul_mod, h2sum] at hmod3
    have hpar_eq : ((d j_prev - 1 + a j) % 2 = 0) ↔ ((d j_prev - 1) % 2 = 0) := by omega
    by_cases hp0 : (d j_prev - 1) % 2 = 0
    · have hp0' : (d j_prev - 1 + a j) % 2 = 0 := hpar_eq.mpr hp0
      simp only [hp0, hp0', ↓reduceIte, one_mul] at h2bp hmod3
      have hne1 : t j ≠ 1 := by intro h1; rw [h1] at hmod3; omega
      have hge1 : 1 ≤ t j := ht_pos
      have : t j = 2 * (t j / 2) + t j % 2 := (Nat.div_add_mod (t j) 2).symm
      omega
    · have hp0' : (d j_prev - 1 + a j) % 2 ≠ 0 := by omega
      simp only [hp0, hp0', ↓reduceIte] at h2bp hmod3
      have hne1 : t j ≠ 1 := by intro h1; rw [h1] at hmod3; omega
      have : t j = 2 * (t j / 2) + t j % 2 := (Nat.div_add_mod (t j) 2).symm
      omega
  rcases hcond with hdj3 | haj0
  · by_cases haj0 : a j % 2 = 0
    · exact heven_ge3 haj0
    · have h2b4 : 2 ^ (d j - 1) % 4 = 0 := two_pow_ge_mod_four_66 (by omega)
      have h2R4 : 2 ^ (d j - 1 + a ((j + 1) % m)) % 4 = 0 := two_pow_ge_mod_four_66 (by omega)
      have h3_4 : 3 ^ a j % 4 = 3 := by
        have := three_pow_mod_four_66 (a j)
        simpa only [haj0, ↓reduceIte] using this
      have hmod4 : (3 ^ a j * t j + (2 ^ (d j - 1) - 1)) % 4 = 0 := by
        rw [hrec, Nat.mul_mod, h2R4]; simp
      have hsub4 : (2 ^ (d j - 1) - 1) % 4 = 3 := by omega
      rw [Nat.add_mod, Nat.mul_mod (3 ^ a j), h3_4, hsub4] at hmod4
      have hdec4 : ∀ r < 4, ((3 * r) % 4 + 3 % 4) % 4 = 0 → r = 3 := by decide
      have ht4 : t j % 4 = 3 := hdec4 (t j % 4) (Nat.mod_lt _ (by decide)) hmod4
      rw [← ht4]; exact Nat.mod_le _ _
  · exact heven_ge3 haj0

/-- Universal `3x + 1` Trivial-Orbit Collapse (`∀ m ≥ 1`): `a j = 1 ∧ t j = 1` collapses ALL waves. -/
private theorem trivial_orbit_collapse_66 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus66 3 1 m x a d) (hd2 : ∀ i < m, 2 ≤ d i)
    {j0 : ℕ} (hj0 : j0 < m) (ha1 : a j0 = 1) (ht1 : (x j0 + 1) / 2 ^ a j0 = 1) :
    ∀ i < m, x i = 1 := by
  have hx0 : x j0 = 1 := by
    have heq := Nat.mul_div_cancel' (hC.2.2 j0 hj0)
    simp only [show 3 - 2 = 1 by decide, one_mul, ha1] at heq
    rw [ha1] at ht1; rw [ht1] at heq; omega
  have hstep : ∀ j < m, x j = 1 → x ((j + 1) % m) = 1 := by
    intro j hj hx1
    have ha1_ge : 1 ≤ a j := (hC.1 j hj).1
    have hd2_j : 2 ≤ d j := hd2 j hj
    have hdvd : 2 ^ a j ∣ 2 := by
      have := hC.2.2 j hj
      simpa only [show 3 - 2 = 1 by decide, one_mul, hx1] using this
    have h2a_le : 2 ^ a j ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have haj1 : a j = 1 := by
      by_contra hne
      have h4 : 4 ≤ 2 ^ a j := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hrec := hC.2.1 j hj
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, hx1, haj1] at hrec
    have hsub_ge : 2 ≤ 2 ^ (d j - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_d : 2 ^ (1 + d j - 1) = 2 * 2 ^ (d j - 1) := by
      rw [show 1 + d j - 1 = (d j - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow_d] at hrec
    have hxn_ge1 : 1 ≤ x ((j + 1) % m) := (hC.1 _ (Nat.mod_lt _ (by omega))).2.2.1
    have hR : 3 ^ 1 * (1 + 1) + 2 ^ 1 * (2 ^ (d j - 1) - 1) = 2 * 2 ^ (d j - 1) + 4 := by omega
    rw [hR] at hrec
    have hmul : 2 * 2 ^ (d j - 1) * x ((j + 1) % m) = 4 := by nlinarith
    have h2d_eq : 2 ^ (d j - 1) = 2 := by nlinarith
    rw [h2d_eq] at hmul; omega
  have hx_all : ∀ k, x ((j0 + k) % m) = 1 := by
    intro k
    induction k with
    | zero => rw [add_zero, Nat.mod_eq_of_lt hj0]; exact hx0
    | succ k ih =>
      have hlt : (j0 + k) % m < m := Nat.mod_lt _ (by omega)
      have hnext := hstep _ hlt ih
      have hmod : ((j0 + k) % m + 1) % m = (j0 + (k + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rwa [hmod] at hnext
  intro i hi
  have hidx : (j0 + (i + m - j0)) % m = i := by
    rw [show j0 + (i + m - j0) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [← hidx]; exact hx_all (i + m - j0)

/-- Product-of-two-value indicator helper: `prodPref66 (fun j => if P j then A else if Q j then B else 1) k`
equals `A ^ (#P) * B ^ (#Q)` whenever `P` and `Q` are disjoint. -/
private theorem prodPref66_two_tier (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (A B : ℕ) :
    ∀ k, (∀ j < k, P j → ¬ Q j) →
      prodPref66 (fun j => if P j then A else if Q j then B else 1) k =
        A ^ sumPref66 (fun j => if P j then 1 else 0) k *
        B ^ sumPref66 (fun j => if Q j then 1 else 0) k := by
  intro k
  induction k with
  | zero => intro _; simp [prodPref66, sumPref66]
  | succ k ih =>
    intro hdisj
    simp only [prodPref66, sumPref66, ih (fun j hj => hdisj j (by omega))]
    by_cases hP : P k
    · have hnotQ : ¬ Q k := hdisj k (by omega) hP
      have hPt : P k = True := eq_true hP
      have hQf : Q k = False := eq_false hnotQ
      simp only [hPt, hQf, ↓reduceIte, add_zero]; rw [pow_succ]; ring
    · by_cases hQ : Q k
      · have hPf : P k = False := eq_false hP
        have hQt : Q k = True := eq_true hQ
        simp only [hPf, hQt, ↓reduceIte, add_zero]; rw [pow_succ]; ring
      · have hPf : P k = False := eq_false hP
        have hQf : Q k = False := eq_false hQ
        simp only [hPf, hQf, ↓reduceIte, mul_one, add_zero]

/-! ## §1. Public Theorem 1: Grand Unified 3-Line Master Surplus Law & `t_j ≥ 3`-Sharpened
Uncapped All-`a_j` `3x + 1` Density Ceilings (`72.22% → 57.14%`!) -/

/-- **Public Theorem 1 (Grand Unified 3-Line Master Surplus Law, `[NA2A]` Uncapped All-`a_j`
Near-Critical Ceiling `72.22%`, `t_j ≥ 3`-Sharpened Uncapped Ceiling `57.14%` [`4/7`], & Deep
`4×`-Expanding Multi-Tier Ceiling `56.25%` [`9/16`] — ALL `m ≥ 1`, ZERO Cap on `a_j`!)**:
1. **Grand Unified 3-Line Master Surplus Lemma (`∀` odd `q ≥ 3, R, M, T, A_min ≥ 1`)**:
   for EVERY `A ≥ A_min, b ≥ 1, t ≥ T` with `M * q ^ A ≤ R * 2 ^ (A + b)`,
   `(2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) < (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t)`.
2. **Uncapped All-`a_j` Near-Critical `3x + 1` Density Ceilings (`∀ m ≥ 1`, ZERO cap on `a_j`!)**:
   on ANY `3x + 1` `m`-wave circuit (`∀ i < m, 2 ≤ d i`) whose waves satisfy
   `3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))`, let:
   - `p = #{j < m : 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))}` (`G_+`),
   - `q = #{j < m : ¬ (3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) ∧ ¬ (a j = 1 ∧ d j = 2)}` (`G_-`).
   Then BOTH:
   - **`[NA2A]` Base Ceiling**: `4 ^ p * 16 ^ q ≤ 3 ^ p * 33 ^ q` (kills `p/(p+q) ≥ 13/18 = 72.22%`!), AND
   - **`t_j ≥ 3`-Sharpened Ceiling**: **`12 ^ p * 48 ^ q ≤ 7 ^ p * 97 ^ q`**
     (**SLASHING the uncapped ceiling to `p/(p+q) ≥ 4/7 = 57.14%`**, ZERO cap on `a_j`!)!
3. **Deep Multi-Tier `G_++` (`4 * 3^A ≤ 2^(A+b)`) vs `G_--` (`3^A ≤ 4 * 2^(A+b)`) Uncapped Ceiling
   (`∀ m ≥ 1`, ZERO cap on `a_j`!)**:
   on ANY `3x + 1` `m`-wave circuit whose waves satisfy `3 ^ a j ≤ 4 * 2 ^ (a j + (d j - 1))`,
   setting `p2 = #{j < m : 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))}` and `q2 = |G_-|`:
   **`3 ^ p2 * 32 ^ q2 ≤ 129 ^ q2`** (kills `p2/(p2+q2) ≥ 9/16 = 56.25%` even with `4×`-expanding waves!)! -/
theorem universal_three_line_master_surplus_law_and_sharpened_uncapped_three_x_plus_one_ceilings :
    -- (1) Grand Unified 3-Line Master Surplus Lemma (∀ q, R, M, T, A_min ≥ 1)
    (∀ {q R M T A_min A b t : ℕ}, 1 ≤ M → 1 ≤ T → A_min ≤ A → T ≤ t →
      M * q ^ A ≤ R * 2 ^ (A + b) →
      (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) <
        (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t)) ∧
    -- (2) Uncapped All-a_j Near-Critical 3x + 1 Density Ceilings ([NA2A] 72.22% & t_j ≥ 3 Sharpened 57.14%!)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus66 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∀ j < m, 3 ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) →
      let p := sumPref66 (fun j => if 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let q := sumPref66 (fun j =>
        if ¬ (3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) ∧ ¬ (a j = 1 ∧ d j = 2) then 1 else 0) m
      4 ^ p * 16 ^ q ≤ 3 ^ p * 33 ^ q ∧
      12 ^ p * 48 ^ q ≤ 7 ^ p * 97 ^ q) ∧
    -- (3) Deep Multi-Tier G_++ (4*3^A ≤ 2^(A+b)) vs G_-- (3^A ≤ 4*2^(A+b)) Uncapped Ceiling (56.25%!)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus66 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∀ j < m, 3 ^ a j ≤ 4 * 2 ^ (a j + (d j - 1))) →
      let p2 := sumPref66 (fun j => if 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let q2 := sumPref66 (fun j =>
        if ¬ (3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) ∧ ¬ (a j = 1 ∧ d j = 2) then 1 else 0) m
      3 ^ p2 * 32 ^ q2 ≤ 129 ^ q2) := by
  have hmaster : ∀ {q R M T A_min A b t : ℕ}, 1 ≤ M → 1 ≤ T → A_min ≤ A → T ≤ t →
      M * q ^ A ≤ R * 2 ^ (A + b) →
      (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) <
        (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t) := by
    intro q R M T A_min A b t hM hT hA ht hbound
    have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hterm1 : (2 ^ A_min * M * T) * (q ^ A * t) ≤ (2 ^ A_min * R * T) * (2 ^ (A + b) * t) := by
      calc (2 ^ A_min * M * T) * (q ^ A * t)
          = (2 ^ A_min * T * t) * (M * q ^ A) := by ring
        _ ≤ (2 ^ A_min * T * t) * (R * 2 ^ (A + b)) := Nat.mul_le_mul_left _ hbound
        _ = (2 ^ A_min * R * T) * (2 ^ (A + b) * t) := by ring
    have h2A_le : 2 ^ A_min ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA
    have hpow : 2 ^ (A + b) = 2 ^ A * 2 ^ b := pow_add 2 A b
    have hterm2_strict : (2 ^ A_min * M * T) * (2 ^ b - 1) < M * (2 ^ (A + b) * t) := by
      have hpos : 0 < 2 ^ A_min * M * T := by positivity
      have hlt1 : (2 ^ A_min * M * T) * (2 ^ b - 1) < (2 ^ A_min * M * T) * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      have hle2 : (2 ^ A_min * M * T) * 2 ^ b ≤ M * (2 ^ (A + b) * t) := by
        rw [hpow]
        calc (2 ^ A_min * M * T) * 2 ^ b
            = M * ((2 ^ A_min * T) * 2 ^ b) := by ring
          _ ≤ M * ((2 ^ A * t) * 2 ^ b) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2A_le ht))
          _ = M * (2 ^ A * 2 ^ b * t) := by ring
      exact lt_of_lt_of_le hlt1 hle2
    calc (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1))
        = (2 ^ A_min * M * T) * (q ^ A * t) + (2 ^ A_min * M * T) * (2 ^ b - 1) := by ring
      _ < (2 ^ A_min * R * T) * (2 ^ (A + b) * t) + M * (2 ^ (A + b) * t) :=
          Nat.add_lt_add_of_le_of_lt hterm1 hterm2_strict
      _ = (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t) := by ring
  -- Helper: super-unit wave (3^A ≤ 2^b * (2^A - 1)) OR neutral (1, 1) gives 3^A*t + 2^b - 1 ≤ 2^(A+b)*t
  have hsuper_le : ∀ {A b t : ℕ}, 1 ≤ t → 1 ≤ b →
      (3 ^ A ≤ 2 ^ b * (2 ^ A - 1) ∨ (A = 1 ∧ b = 1)) →
      3 ^ A * t + (2 ^ b - 1) ≤ 2 ^ (A + b) * t := by
    intro A b t ht hb hor
    rcases hor with hle | ⟨rfl, rfl⟩
    · have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by decide)
      have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      have hpow : 2 ^ (A + b) = 2 ^ b * 2 ^ A := by rw [pow_add, mul_comm]
      have hdiff : 2 ^ b ≤ 2 ^ (A + b) - 3 ^ A := by
        rw [hpow]
        have hsub : 2 ^ b * (2 ^ A - 1) = 2 ^ b * 2 ^ A - 2 ^ b := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hle_prod : 2 ^ b ≤ 2 ^ b * 2 ^ A := Nat.le_mul_of_pos_right _ h2A
        omega
      have hmul : 2 ^ b * 1 ≤ (2 ^ (A + b) - 3 ^ A) * t := Nat.mul_le_mul hdiff ht
      have hlt_q : 3 ^ A ≤ 2 ^ (A + b) := by
        rw [hpow]; exact le_trans hle (Nat.mul_le_mul_left _ (by omega))
      rw [mul_one, Nat.sub_mul] at hmul
      have hle_qt : 3 ^ A * t ≤ 2 ^ (A + b) * t := Nat.mul_le_mul_right t hlt_q
      omega
    · omega
  -- Helper: 2 * 3^A ≤ 2^(A + b) always implies 3^A ≤ 2^b * (2^A - 1) AND 2 ≤ b!
  have hGp_props : ∀ {A b : ℕ}, 1 ≤ A → 2 * 3 ^ A ≤ 2 ^ (A + b) →
      2 ≤ b ∧ 3 ^ A ≤ 2 ^ b * (2 ^ A - 1) := by
    intro A b hA h23
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb1 : b ≤ 1 := by omega
      have h2le : 2 ^ (A + b) ≤ 2 * 2 ^ A := by
        calc 2 ^ (A + b) = 2 ^ A * 2 ^ b := pow_add 2 A b
          _ ≤ 2 ^ A * 2 ^ 1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb1)
          _ = 2 * 2 ^ A := by ring
      have h2lt3 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    have hle : 3 ^ A ≤ 2 ^ b * (2 ^ A - 1) := by
      have hpow : 2 ^ (A + b) = 2 ^ b * 2 ^ A := by rw [pow_add, mul_comm]
      rw [hpow] at h23
      have h2A : 2 ≤ 2 ^ A := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA
      have hsub : 2 ^ A ≤ 2 * (2 ^ A - 1) := by omega
      have : 2 * 3 ^ A ≤ 2 * (2 ^ b * (2 ^ A - 1)) := by
        calc 2 * 3 ^ A ≤ 2 ^ b * 2 ^ A := h23
          _ ≤ 2 ^ b * (2 * (2 ^ A - 1)) := Nat.mul_le_mul_left _ hsub
          _ = 2 * (2 ^ b * (2 ^ A - 1)) := by ring
      omega
    exact ⟨hb2, hle⟩
  -- Reusable two-tier product-cancellation engine for 3x + 1 circuits!
  have htwo_tier_engine :
      ∀ {m : ℕ} {x a d : ℕ → ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
        (numP denP numQ denQ : ℕ),
        1 ≤ m → HetWaveCircuitPlus66 3 1 m x a d → (∀ i < m, 2 ≤ d i) →
        (∀ j < m, P j → ¬ Q j) →
        (∀ j < m,
          let t := (x j + 1) / 2 ^ a j
          (P j → numP * (3 ^ a j * t + (2 ^ (d j - 1) - 1)) ≤ denP * (2 ^ (a j + (d j - 1)) * t)) ∧
          (Q j → numQ * (3 ^ a j * t + (2 ^ (d j - 1) - 1)) ≤ denQ * (2 ^ (a j + (d j - 1)) * t)) ∧
          (¬ P j → ¬ Q j → 3 ^ a j * t + (2 ^ (d j - 1) - 1) ≤ 2 ^ (a j + (d j - 1)) * t)) →
        let p := sumPref66 (fun j => if P j then 1 else 0) m
        let q := sumPref66 (fun j => if Q j then 1 else 0) m
        numP ^ p * numQ ^ q ≤ denP ^ p * denQ ^ q := by
    intro m x a d P Q _ _ numP denP numQ denQ hm hC hd2 hdisj hstep p q
    set t := fun i => (x i + 1) / 2 ^ a i
    set fL := fun j => if P j then numP else if Q j then numQ else 1
    set fR := fun j => if P j then denP else if Q j then denQ else 1
    have hpt : ∀ j < m,
        fL j * (3 ^ a j * t j + (2 ^ (d j - 1) - 1)) ≤ fR j * (2 ^ (a j + (d j - 1)) * t j) := by
      intro j hj
      obtain ⟨hP, hQ, hN⟩ := hstep j hj
      by_cases hp : P j
      · have h1 : fL j = numP := by dsimp only [fL]; simp [hp]
        have h2 : fR j = denP := by dsimp only [fR]; simp [hp]
        rw [h1, h2]; exact hP hp
      · by_cases hq : Q j
        · have h1 : fL j = numQ := by dsimp only [fL]; simp [hp, hq]
          have h2 : fR j = denQ := by dsimp only [fR]; simp [hp, hq]
          rw [h1, h2]; exact hQ hq
        · have h1 : fL j = 1 := by dsimp only [fL]; simp [hp, hq]
          have h2 : fR j = 1 := by dsimp only [fR]; simp [hp, hq]
          rw [h1, h2, one_mul, one_mul]; exact hN hp hq
    have hle := prodPref66_le_prodPref66 m hpt
    rw [prodPref66_mul, prodPref66_mul] at hle
    have hcons := prod_conservation_66 (q := 3) (c := 1) (by decide) hm hC
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hcons
    change prodPref66 (fun j => 3 ^ a j * t j + (2 ^ (d j - 1) - 1)) m =
      prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m at hcons
    rw [hcons] at hle
    have hpos : 0 < prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m :=
      prodPref66_pos m (fun j hj => by
        have ht1 := t_pos_plus_66 (by decide) hC hj
        simp only [show 3 - 2 = 1 by decide, one_mul] at ht1
        have h1 : 0 < 2 ^ (a j + (d j - 1)) := by positivity
        have h2 : 0 < t j := ht1
        exact Nat.mul_pos h1 h2)
    have hf_le : prodPref66 fL m ≤ prodPref66 fR m := Nat.le_of_mul_le_mul_right hle hpos
    rw [prodPref66_two_tier P Q numP numQ m hdisj, prodPref66_two_tier P Q denP denQ m hdisj] at hf_le
    exact hf_le
  refine ⟨hmaster, ?_, ?_⟩
  · -- (2) [NA2A] Base Uncapped Ceiling (4/3, 16/33) AND t_j ≥ 3 Sharpened Ceiling (12/7, 48/97)!
    intro m x a d hm hC hd2 hnear p q
    set P := fun j => 2 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
    set Q := fun j => ¬ (3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) ∧ ¬ (a j = 1 ∧ d j = 2)
    have hdisj : ∀ j < m, P j → ¬ Q j := by
      intro j hj hPj hQj
      exact hQj.1 (hGp_props (hC.1 j hj).1 hPj).2
    constructor
    · -- (2a) [NA2A] base ceiling: 4^p * 16^q ≤ 3^p * 33^q
      apply htwo_tier_engine P Q 4 3 16 33 hm hC hd2 hdisj
      intro j hj
      dsimp only
      set tj := (x j + 1) / 2 ^ a j
      have ht1 : 1 ≤ tj := (three_x_plus_one_t_odd_and_ge3_66 hm hC hd2 hj).2.1
      have haj1 : 1 ≤ a j := (hC.1 j hj).1
      have hdj2 : 2 ≤ d j := hd2 j hj
      refine ⟨?_, ?_, ?_⟩
      · intro hPj
        have hb2 : 2 ≤ d j - 1 := (hGp_props haj1 hPj).1
        by_cases ha1 : a j = 1
        · rw [ha1, pow_one, show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ]
          have h2b4 : 4 ≤ 2 ^ (d j - 1) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) hb2
          zify [show 1 ≤ 2 ^ (d j - 1) by omega]
          have hB4 : (4 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b4
          have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 4) * (↑tj - 1) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        · have h := hmaster (q := 3) (R := 1) (M := 2) (T := 1) (A_min := 2) (A := a j) (b := d j - 1)
            (by decide) (by decide) (by omega) ht1 (by dsimp only [P] at hPj; simpa only [one_mul] using hPj)
          omega
      · intro _hQj
        have hnj := hnear j hj
        by_cases ha4 : 4 ≤ a j
        · have h := hmaster (q := 3) (R := 2) (M := 1) (T := 1) (A_min := 4) (A := a j) (b := d j - 1)
            (by decide) (by decide) ha4 ht1 (by simpa only [one_mul] using hnj)
          omega
        · have : a j = 1 ∨ a j = 2 ∨ a j = 3 := by omega
          rcases this with ha | ha | ha
          · rw [ha, pow_one 3]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ 2 (d j - 1)]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 2 + (d j - 1) = (d j - 1) + 2 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 3 + (d j - 1) = (d j - 1) + 3 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
      · intro _hnotP hnotQ
        have hor : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) ∨ (a j = 1 ∧ d j - 1 = 1) := by
          by_cases h1 : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)
          · exact Or.inl h1
          · right
            have h12 : a j = 1 ∧ d j = 2 := by
              by_contra hne; exact hnotQ ⟨h1, hne⟩
            omega
        exact hsuper_le ht1 (by omega) hor
    · -- (2b) t_j ≥ 3 sharpened uncapped ceiling: 12^p * 48^q ≤ 7^p * 97^q (57.14%!)
      apply htwo_tier_engine P Q 12 7 48 97 hm hC hd2 hdisj
      intro j hj
      dsimp only
      set tj := (x j + 1) / 2 ^ a j
      have ht_info := three_x_plus_one_t_odd_and_ge3_66 hm hC hd2 hj
      have ht1 : 1 ≤ tj := ht_info.2.1
      have ht3_lock : (3 ≤ d j ∨ a j % 2 = 0) → 3 ≤ tj := ht_info.2.2
      have haj1 : 1 ≤ a j := (hC.1 j hj).1
      have hdj2 : 2 ≤ d j := hd2 j hj
      refine ⟨?_, ?_, ?_⟩
      · intro hPj
        have hb2 : 2 ≤ d j - 1 := (hGp_props haj1 hPj).1
        have ht3 : 3 ≤ tj := ht3_lock (Or.inl (by omega))
        by_cases ha1 : a j = 1
        · rw [ha1, pow_one, show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ]
          have h2b4 : 4 ≤ 2 ^ (d j - 1) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) hb2
          zify [show 1 ≤ 2 ^ (d j - 1) by omega]
          have hB4 : (4 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b4
          have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 4) * (↑tj - 3) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        · have h := hmaster (q := 3) (R := 1) (M := 2) (T := 3) (A_min := 2) (A := a j) (b := d j - 1)
            (by decide) (by decide) (by omega) ht3 (by dsimp only [P] at hPj; simpa only [one_mul] using hPj)
          omega
      · intro _hQj
        have hnj := hnear j hj
        by_cases ha4 : 4 ≤ a j
        · -- For A ≥ 4 and 3^A ≤ 2 * 2^(A + b), b ≥ 2 is FORCED (since 2^(A+2) < 3^A for A ≥ 4!), hence t_j ≥ 3!
          have hdj3 : 3 ≤ d j := by
            by_contra hlt
            have hb1 : d j - 1 = 1 := by omega
            have h34 := three_pow_gt_two_pow_shift_66 (A0 := 4) (shift := 2) (by decide) (a j) ha4
            rw [hb1] at hnj
            have h2e : 2 * 2 ^ (a j + 1) = 2 ^ (a j + 2) := by
              rw [pow_add, pow_add]; ring
            omega
          have ht3 : 3 ≤ tj := ht3_lock (Or.inl hdj3)
          have h := hmaster (q := 3) (R := 2) (M := 1) (T := 3) (A_min := 4) (A := a j) (b := d j - 1)
            (by decide) (by decide) ha4 ht3 (by simpa only [one_mul] using hnj)
          omega
        · have : a j = 1 ∨ a j = 2 ∨ a j = 3 := by omega
          rcases this with ha | ha | ha
          · rw [ha, pow_one 3]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ 2 (d j - 1)]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 2 + (d j - 1) = (d j - 1) + 2 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha]
            have h2b : 2 ≤ 2 ^ (d j - 1) := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [show 3 + (d j - 1) = (d j - 1) + 3 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
      · intro _hnotP hnotQ
        have hor : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) ∨ (a j = 1 ∧ d j - 1 = 1) := by
          by_cases h1 : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)
          · exact Or.inl h1
          · right
            have h12 : a j = 1 ∧ d j = 2 := by
              by_contra hne; exact hnotQ ⟨h1, hne⟩
            omega
        exact hsuper_le ht1 (by omega) hor
  · -- (3) Deep Multi-Tier G_++ (4*3^A ≤ 2^(A+b), F_j ≥ 3) vs G_-- (3^A ≤ 4*2^(A+b), F_j > 32/129)
    intro m x a d hm hC hd2 hdeep p2 q2
    set P2 := fun j => 4 * 3 ^ a j ≤ 2 ^ (a j + (d j - 1))
    set Q2 := fun j => ¬ (3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) ∧ ¬ (a j = 1 ∧ d j = 2)
    have hdisj : ∀ j < m, P2 j → ¬ Q2 j := by
      intro j hj hPj hQj
      dsimp only [P2] at hPj
      exact hQj.1 (hGp_props (hC.1 j hj).1 (by omega)).2
    have hres := htwo_tier_engine P2 Q2 3 1 32 129 hm hC hd2 hdisj (by
      intro j hj
      dsimp only
      set tj := (x j + 1) / 2 ^ a j
      have ht_info := three_x_plus_one_t_odd_and_ge3_66 hm hC hd2 hj
      have ht1 : 1 ≤ tj := ht_info.2.1
      have ht3_lock : (3 ≤ d j ∨ a j % 2 = 0) → 3 ≤ tj := ht_info.2.2
      have haj1 : 1 ≤ a j := (hC.1 j hj).1
      have hdj2 : 2 ≤ d j := hd2 j hj
      refine ⟨?_, ?_, ?_⟩
      · intro hPj
        have hb3 : 3 ≤ d j - 1 := by
          by_contra hlt
          have hb2 : d j - 1 ≤ 2 := by omega
          have h2le : 2 ^ (a j + (d j - 1)) ≤ 4 * 2 ^ a j := by
            calc 2 ^ (a j + (d j - 1)) = 2 ^ a j * 2 ^ (d j - 1) := pow_add 2 _ _
              _ ≤ 2 ^ a j * 2 ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb2)
              _ = 4 * 2 ^ a j := by ring
          have h2lt3 : 2 ^ a j < 3 ^ a j := Nat.pow_lt_pow_left (by decide) (by omega)
          omega
        have ht3 : 3 ≤ tj := ht3_lock (Or.inl (by omega))
        by_cases ha1 : a j = 1
        · rw [ha1, pow_one, show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ]
          have h2b8 : 8 ≤ 2 ^ (d j - 1) := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) hb3
          zify [show 1 ≤ 2 ^ (d j - 1) by omega]
          have hB8 : (8 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b8
          have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 8) * (↑tj - 3) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        · have h := hmaster (q := 3) (R := 1) (M := 4) (T := 3) (A_min := 2) (A := a j) (b := d j - 1)
            (by decide) (by decide) (by omega) ht3 (by dsimp only [P2] at hPj; simpa only [one_mul] using hPj)
          omega
      · intro _hQj
        have hdj := hdeep j hj
        by_cases ha5 : 5 ≤ a j
        · have h := hmaster (q := 3) (R := 4) (M := 1) (T := 1) (A_min := 5) (A := a j) (b := d j - 1)
            (by decide) (by decide) ha5 ht1 (by simpa only [one_mul] using hdj)
          omega
        · have h2b : 2 ≤ 2 ^ (d j - 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have : a j = 1 ∨ a j = 2 ∨ a j = 3 ∨ a j = 4 := by omega
          rcases this with ha | ha | ha | ha
          · rw [ha, pow_one 3, show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ 2 (d j - 1)]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha, show 2 + (d j - 1) = (d j - 1) + 2 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha, show 3 + (d j - 1) = (d j - 1) + 3 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          · rw [ha, show 4 + (d j - 1) = (d j - 1) + 4 by omega, pow_add]
            zify [show 1 ≤ 2 ^ (d j - 1) by omega]
            have hB2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b
            have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 2) * (↑tj - 1) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
      · intro _hnotP hnotQ
        have hor : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) ∨ (a j = 1 ∧ d j - 1 = 1) := by
          by_cases h1 : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)
          · exact Or.inl h1
          · right
            have h12 : a j = 1 ∧ d j = 2 := by
              by_contra hne; exact hnotQ ⟨h1, hne⟩
            omega
        exact hsuper_le ht1 (by omega) hor)
    simpa only [one_pow, one_mul] using hres

/-! ## §2. Public Theorem 2: Universal ALL-Odd-`q ≥ 3` Uncapped Multi-Tier Surplus & Sharp
General-`q` Local-Factor Laws -/

/-- **Public Theorem 2 (Universal ALL-Odd-`q ≥ 3` Uncapped Density Ceiling `76.19%`, Universal
ALL-Odd-`q ≥ 3` Super-Unit Contraction Kill, & `[MZ2]` Exact Sharp `5x + 1` / `7x + 1` Small-`A`
Local-Factor Thresholds — ALL `m ≥ 1`, ZERO Cap on `a_j`!)**:
1. **Universal ALL-Odd-`q ≥ 3` Uncapped Density Ceiling (`∀` odd `q ≥ 3, ∀ m ≥ 1`, ZERO cap on `a_j`!)**:
   on ANY `q x + 1` `m`-wave circuit (`∀ i < m, 2 ≤ d i`) whose waves satisfy
   `q ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))`, setting
   - `p_q = #{j < m : 4 * q ^ a j ≤ 2 ^ (a j + (d j - 1))}` (`F_j > 4/3`),
   - `q_q = #{j < m : ¬ (q ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1))}` (`F_j > 2/5`),
   **`4 ^ p_q * 2 ^ q_q ≤ 3 ^ p_q * 5 ^ q_q`** (killing `p_q / (p_q + q_q) ≥ 16/21 = 76.19%` for EVERY odd `q ≥ 3`!)!
2. **Universal ALL-Odd-`q ≥ 3` Super-Unit Contraction Kill (`∀` odd `q ≥ 3, ∀ m ≥ 1`)**:
   NO `q x + 1` `m`-wave circuit can satisfy `∀ j < m, 2 * q ^ a j ≤ 2 ^ (a j + (d j - 1))`!
3. **`[MZ2]` Sharp General-`q` Small-`A` Local-Factor Thresholds (`∀ m ≥ 1`)**:
   - **`5x + 1`**: NO `m`-wave circuit can satisfy `∀ j < m, a j ≤ 4 ∧ a j + 2 ≤ d j - 1`
     (i.e. `(1, ≥ 3), (2, ≥ 4), (3, ≥ 5), (4, ≥ 6)`; sharply attained at `b = a + 1` by `{1, 3}` & `{13, 33, 83}`!)!
   - **`7x + 1`**: NO `m`-wave circuit can satisfy
     `∀ j < m, (a j = 1 ∧ 3 ≤ d j - 1) ∨ (a j = 2 ∧ 5 ≤ d j - 1) ∨ (a j = 3 ∧ 6 ≤ d j - 1) ∨ (a j = 4 ∧ 8 ≤ d j - 1)`! -/
theorem universal_all_odd_q_uncapped_multi_tier_surplus_and_local_factor_ceilings :
    -- (1) Universal ALL-odd-q ≥ 3 uncapped density ceiling (4^p * 2^q ≤ 3^p * 5^q, 76.19%!)
    (∀ {q m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus66 q 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∀ j < m, q ^ a j ≤ 2 * 2 ^ (a j + (d j - 1))) →
      let pq := sumPref66 (fun j => if 4 * q ^ a j ≤ 2 ^ (a j + (d j - 1)) then 1 else 0) m
      let qq := sumPref66 (fun j => if ¬ (q ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1)) then 1 else 0) m
      4 ^ pq * 2 ^ qq ≤ 3 ^ pq * 5 ^ qq) ∧
    -- (2) Universal ALL-odd-q ≥ 3 super-unit contraction kill (∀ j, 2 * q ^ a j ≤ 2 ^ (a j + b j) impossible!)
    (∀ {q m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus66 q 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∀ j < m, 2 * q ^ a j ≤ 2 ^ (a j + (d j - 1))) → False) ∧
    -- (3a) [MZ2] Sharp 5x + 1 ALL-m local-factor kill (a j ≤ 4 ∧ a j + 2 ≤ d j - 1)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus66 5 1 m x a d →
      (∀ j < m, a j ≤ 4 ∧ a j + 2 ≤ d j - 1) → False) ∧
    -- (3b) [MZ2] Sharp 7x + 1 ALL-m local-factor kill
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus66 7 1 m x a d →
      (∀ j < m, (a j = 1 ∧ 3 ≤ d j - 1) ∨ (a j = 2 ∧ 5 ≤ d j - 1) ∨
        (a j = 3 ∧ 6 ≤ d j - 1) ∨ (a j = 4 ∧ 8 ≤ d j - 1)) → False) := by
  have hmaster : ∀ {q R M T A_min A b t : ℕ}, 1 ≤ M → 1 ≤ T → A_min ≤ A → T ≤ t →
      M * q ^ A ≤ R * 2 ^ (A + b) →
      (2 ^ A_min * M * T) * (q ^ A * t + (2 ^ b - 1)) <
        (2 ^ A_min * R * T + M) * (2 ^ (A + b) * t) :=
    universal_three_line_master_surplus_law_and_sharpened_uncapped_three_x_plus_one_ceilings.1
  have hsuper_q : ∀ {q A b t : ℕ}, 1 ≤ t → 1 ≤ b → q ^ A ≤ 2 ^ b * (2 ^ A - 1) →
      q ^ A * t + (2 ^ b - 1) < 2 ^ (A + b) * t := by
    intro q A b t ht hb hle
    have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by decide)
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hpow : 2 ^ (A + b) = 2 ^ b * 2 ^ A := by rw [pow_add, mul_comm]
    have hdiff : 2 ^ b ≤ 2 ^ (A + b) - q ^ A := by
      rw [hpow]
      have hsub : 2 ^ b * (2 ^ A - 1) = 2 ^ b * 2 ^ A - 2 ^ b := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle_prod : 2 ^ b ≤ 2 ^ b * 2 ^ A := Nat.le_mul_of_pos_right _ h2A
      omega
    have hmul : 2 ^ b * 1 ≤ (2 ^ (A + b) - q ^ A) * t := Nat.mul_le_mul hdiff ht
    have hlt_q : q ^ A ≤ 2 ^ (A + b) := by
      rw [hpow]; exact le_trans hle (Nat.mul_le_mul_left _ (by omega))
    rw [mul_one, Nat.sub_mul] at hmul
    have hle_qt : q ^ A * t ≤ 2 ^ (A + b) * t := Nat.mul_le_mul_right t hlt_q
    omega
  have hall_strict_kill : ∀ {q m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m →
      HetWaveCircuitPlus66 q 1 m x a d →
      (∀ j < m,
        let t := ((q - 2) * x j + 1) / 2 ^ a j
        q ^ a j * t + (2 ^ (d j - 1) - 1) < 2 ^ (a j + (d j - 1)) * t) → False := by
    intro q m x a d hq hm hC hlt
    have hprod_lt := prodPref66_lt_prodPref66 m hm hlt
    have hcons := prod_conservation_66 hq hm hC
    simp only [mul_one] at hcons
    rw [hcons] at hprod_lt
    exact Nat.lt_irrefl _ hprod_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Universal ALL-odd-q ≥ 3 uncapped density ceiling: 4^pq * 2^qq ≤ 3^pq * 5^qq
    intro q m x a d hq hm hC hd2 hnear pq qq
    set t := fun i => ((q - 2) * x i + 1) / 2 ^ a i
    set P := fun j => 4 * q ^ a j ≤ 2 ^ (a j + (d j - 1))
    set Q := fun j => ¬ (q ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1))
    have hdisj : ∀ j < m, P j → ¬ Q j := by
      intro j hj hPj hQj
      dsimp only [P] at hPj
      have ha1 : 1 ≤ a j := (hC.1 j hj).1
      have h2A : 2 ≤ 2 ^ a j := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) ha1
      have hpow : 2 ^ (a j + (d j - 1)) = 2 ^ (d j - 1) * 2 ^ a j := by rw [pow_add, mul_comm]
      rw [hpow] at hPj
      have hsub : 2 ^ a j ≤ 2 * (2 ^ a j - 1) := by omega
      have : 4 * q ^ a j ≤ 2 * (2 ^ (d j - 1) * (2 ^ a j - 1)) :=
        le_trans hPj (by
          calc 2 ^ (d j - 1) * 2 ^ a j ≤ 2 ^ (d j - 1) * (2 * (2 ^ a j - 1)) := Nat.mul_le_mul_left _ hsub
            _ = 2 * (2 ^ (d j - 1) * (2 ^ a j - 1)) := by ring)
      exact hQj (by omega)
    set fL := fun j => if P j then 4 else if Q j then 2 else 1
    set fR := fun j => if P j then 3 else if Q j then 5 else 1
    have hpt : ∀ j < m,
        fL j * (q ^ a j * t j + (2 ^ (d j - 1) - 1)) ≤ fR j * (2 ^ (a j + (d j - 1)) * t j) := by
      intro j hj
      have ht1 : 1 ≤ t j := t_pos_plus_66 (by decide) hC hj
      have haj1 : 1 ≤ a j := (hC.1 j hj).1
      have hdj2 : 2 ≤ d j := hd2 j hj
      by_cases hp : P j
      · have h1 : fL j = 4 := by dsimp only [fL]; simp [hp]
        have h2 : fR j = 3 := by dsimp only [fR]; simp [hp]
        rw [h1, h2]
        have h := hmaster (q := q) (R := 1) (M := 4) (T := 1) (A_min := 1) (A := a j) (b := d j - 1)
          (by decide) (by decide) haj1 ht1 (by dsimp only [P] at hp; simpa only [one_mul] using hp)
        omega
      · by_cases hqj : Q j
        · have h1 : fL j = 2 := by dsimp only [fL]; simp [hp, hqj]
          have h2 : fR j = 5 := by dsimp only [fR]; simp [hp, hqj]
          rw [h1, h2]
          have h := hmaster (q := q) (R := 2) (M := 1) (T := 1) (A_min := 1) (A := a j) (b := d j - 1)
            (by decide) (by decide) haj1 ht1 (by simpa only [one_mul] using hnear j hj)
          omega
        · have h1 : fL j = 1 := by dsimp only [fL]; simp [hp, hqj]
          have h2 : fR j = 1 := by dsimp only [fR]; simp [hp, hqj]
          rw [h1, h2, one_mul, one_mul]
          have hsup : q ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
            by_contra hno; exact hqj hno
          exact le_of_lt (hsuper_q ht1 (by omega) hsup)
    have hle := prodPref66_le_prodPref66 m hpt
    rw [prodPref66_mul, prodPref66_mul] at hle
    have hcons := prod_conservation_66 hq hm hC
    simp only [mul_one] at hcons
    change prodPref66 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1)) m =
      prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m at hcons
    rw [hcons] at hle
    have hpos : 0 < prodPref66 (fun j => 2 ^ (a j + (d j - 1)) * t j) m :=
      prodPref66_pos m (fun j hj => by
        have ht1 : 0 < t j := t_pos_plus_66 (by decide) hC hj
        have h2p : 0 < 2 ^ (a j + (d j - 1)) := by positivity
        exact Nat.mul_pos h2p ht1)
    have hf_le : prodPref66 fL m ≤ prodPref66 fR m := Nat.le_of_mul_le_mul_right hle hpos
    rw [prodPref66_two_tier P Q 4 2 m hdisj, prodPref66_two_tier P Q 3 5 m hdisj] at hf_le
    exact hf_le
  · -- (2) Universal ALL-odd-q ≥ 3 super-unit contraction kill (2 * q^a_j ≤ 2^(a_j + b_j))
    intro q m x a d hq hm hC _hd2 hall
    apply hall_strict_kill hq hm hC
    intro j hj
    dsimp only
    have ht1 := t_pos_plus_66 (by decide) hC hj
    have haj1 : 1 ≤ a j := (hC.1 j hj).1
    have h := hmaster (q := q) (R := 1) (M := 2) (T := 1) (A_min := 1) (A := a j) (b := d j - 1)
      (by decide) (by decide) haj1 ht1 (by simpa only [one_mul] using hall j hj)
    omega
  · -- (3a) [MZ2] Sharp 5x + 1 ALL-m local-factor kill (a j ≤ 4 ∧ a j + 2 ≤ d j - 1)
    intro m x a d hm hC hall
    apply hall_strict_kill (q := 5) (by decide) hm hC
    intro j hj
    dsimp only
    have ht1 := t_pos_plus_66 (by decide) hC hj
    have haj1 : 1 ≤ a j := (hC.1 j hj).1
    have haj4 : a j ≤ 4 := (hall j hj).1
    have hb_ge : a j + 2 ≤ d j - 1 := (hall j hj).2
    have hsmall : 5 ^ a j ≤ 2 ^ (a j + 2) * (2 ^ a j - 1) := by
      have : a j = 1 ∨ a j = 2 ∨ a j = 3 ∨ a j = 4 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hle : 5 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) :=
      le_trans hsmall (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb_ge))
    exact hsuper_q ht1 (by omega) hle
  · -- (3b) [MZ2] Sharp 7x + 1 ALL-m local-factor kill
    intro m x a d hm hC hall
    apply hall_strict_kill (q := 7) (by decide) hm hC
    intro j hj
    dsimp only
    have ht1 := t_pos_plus_66 (by decide) hC hj
    rcases hall j hj with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hle : 7 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
        rw [ha]; exact le_trans (by decide : 7 ^ 1 ≤ 2 ^ 3 * (2 ^ 1 - 1))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
      exact hsuper_q ht1 (by omega) hle
    · have hle : 7 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
        rw [ha]; exact le_trans (by decide : 7 ^ 2 ≤ 2 ^ 5 * (2 ^ 2 - 1))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
      exact hsuper_q ht1 (by omega) hle
    · have hle : 7 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
        rw [ha]; exact le_trans (by decide : 7 ^ 3 ≤ 2 ^ 6 * (2 ^ 3 - 1))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
      exact hsuper_q ht1 (by omega) hle
    · have hle : 7 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
        rw [ha]; exact le_trans (by decide : 7 ^ 4 ≤ 2 ^ 8 * (2 ^ 4 - 1))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
      exact hsuper_q ht1 (by omega) hle

/-! ## §3. Public Theorem 3: Universal `∀ m ≥ 1` Direct-Sum Identity, Pure-`ℕ` `m`-Wave CRT–RHS Clash,
& Infinite `3`-Wave Direct-Sum Window Collapse -/

/-- **Public Theorem 3 (Universal `∀ m ≥ 1` Direct-Sum Identity & Pure-`ℕ` `m`-Wave CRT–RHS Clash,
Universal `3`-Wave General-`(A_1, A_2, b_1, b_2)` Non-Critical `b_0` Collapse, & Infinite Parametric
`3`-Wave Critical-Band `(A_0, 1, 1), (b_0, 1, 1)` Theorem)**:
1. **Universal `∀ m ≥ 1` Direct-Sum Identity & Pure-`ℕ` `m`-Wave CRT–RHS Clash (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`)**:
   on EVERY `q x + c` `m`-wave circuit (`∀ i < m, 2 ≤ d i`), setting `K = sumPref66 a m`,
   `S = sumPref66 (fun j => a j + (d j - 1)) m`, `t 0 = ((q - 2) * x 0 + c) / 2 ^ a 0`:
   - `q ^ K < 2 ^ S`,
   - `(2 ^ S - q ^ K) * t 0 = carryPrefix66 q c m a d m`, AND
   - `∀ r0 ≤ t 0, (2 ^ S - q ^ K) * r0 ≤ carryPrefix66 q c m a d m` (instant pure-`ℕ` kill whenever
     `D * r0 > carryPrefix66` — ZERO floats, ALL `m ≥ 1`!)!
2. **Universal `3`-Wave Direct-Sum & General `(A_1, A_2, b_1, b_2)` Non-Critical `b_0` Collapse**:
   on EVERY `3`-wave `q x + 1` circuit (`d 0, d 1, d 2 ≥ 2`), setting
   `C3 = q ^ (a 1 + a 2) + 2 ^ a 1 * q ^ a 2 * (2 ^ (d 1 - 1) - 1) + 2 ^ (a 1 + (d 1 - 1) + a 2) * (2 ^ (d 2 - 1) - 1)`:
   - `(2 ^ S - q ^ K) * t 0 = C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2)`, AND
   - Whenever `2 * C3 ≤ 2 ^ (a 0 + a 1 + a 2 + (d 1 - 1) + (d 2 - 1))`, ALL non-critical `b_0`
     with `q ^ K < 2 ^ (S - 1)` are DEAD TO INFINITY!
3. **Infinite Parametric `3`-Wave Critical-Band `(A_0, 1, 1), (b_0, 1, 1)` Theorem (`3x + 1`, `∀ A_0, b_0 ≥ 1`)**:
   on EVERY nontrivial `3`-wave `3x + 1` circuit (`∃ i < 3, x i ≠ 1`) with `a 1 = 1, a 2 = 1, d 1 = 2, d 2 = 2`:
   - Exact identity `(2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) * t 0 = 23 * 2 ^ (d 0 - 1) - 9`;
   - **UNCONDITIONAL `3 ≤ d 0`** (`b_0 ≥ 2`!), **`5 ≤ t 0`**, AND **`a 0 % 2 = 1 → 7 ≤ t 0`**;
   - **UNCONDITIONAL SHARP SQUEEZE `5 * (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) < 23 * 2 ^ (d 0 - 1)`**;
   - **ALL non-critical `b_0` dead (`3 ^ (a 0 + 2) < 2 ^ (a 0 + d 0 + 2) → False`) for ALL `a 0 ≥ 1` to `∞`!**
   - **COMPLETE ALL-`A_0` ELIMINATION FOR `d 0 ∈ {2..9}` (`b_0 ∈ {1..8}`, `∀ A_0 ≥ 1` to `∞`!)**!
   - **UNCONDITIONAL `b_0`-UNIQUENESS**: for EVERY `A_0 ≥ 1`, AT MOST ONE `b_0 ≥ 1` satisfies the squeeze! -/
theorem universal_all_m_direct_sum_crt_rhs_clash_and_infinite_three_wave_window_collapse :
    -- (1) Universal ∀ m ≥ 1 direct-sum identity & pure-ℕ m-wave CRT–RHS clash
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ c → 1 ≤ m →
      HetWaveCircuitPlus66 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let K := sumPref66 a m
      let S := sumPref66 (fun j => a j + (d j - 1)) m
      let t0 := ((q - 2) * x 0 + c) / 2 ^ a 0
      q ^ K < 2 ^ S ∧
      (2 ^ S - q ^ K) * t0 = carryPrefix66 q c m a d m ∧
      (∀ r0 ≤ t0, (2 ^ S - q ^ K) * r0 ≤ carryPrefix66 q c m a d m)) ∧
    -- (2) Universal 3-wave direct-sum & general (A1, A2, b1, b2) non-critical b0 collapse
    (∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus66 q 1 3 x a d →
      2 ≤ d 0 → 2 ≤ d 1 → 2 ≤ d 2 →
      let K := a 0 + a 1 + a 2
      let S := K + (d 0 - 1) + (d 1 - 1) + (d 2 - 1)
      let t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
      let C3 := q ^ (a 1 + a 2) + 2 ^ a 1 * q ^ a 2 * (2 ^ (d 1 - 1) - 1) +
        2 ^ (a 1 + (d 1 - 1) + a 2) * (2 ^ (d 2 - 1) - 1)
      (2 ^ S - q ^ K) * t0 = C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2) ∧
      (2 * C3 ≤ 2 ^ (a 0 + a 1 + a 2 + (d 1 - 1) + (d 2 - 1)) →
        q ^ K < 2 ^ (S - 1) → False)) ∧
    -- (3) Infinite parametric 3-wave critical-band (A0, 1, 1), (b0, 1, 1) theorem (3x + 1, ∀ A0, b0 ≥ 1)
    ((∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus66 3 1 3 x a d → 2 ≤ d 0 →
        a 1 = 1 → a 2 = 1 → d 1 = 2 → d 2 = 2 → (∃ i < 3, x i ≠ 1) →
        let t0 := (x 0 + 1) / 2 ^ a 0
        (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) * t0 = 23 * 2 ^ (d 0 - 1) - 9 ∧
        3 ≤ d 0 ∧ 5 ≤ t0 ∧ (a 0 % 2 = 1 → 7 ≤ t0) ∧
        5 * (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) < 23 * 2 ^ (d 0 - 1) ∧
        (3 ^ (a 0 + 2) < 2 ^ (a 0 + d 0 + 2) → False) ∧
        (d 0 ≤ 9 → False)) ∧
     -- Universal b0-uniqueness for the 3-wave critical-band squeeze (∀ A0 ≥ 1!)
     (∀ A0 b1 b2, 1 ≤ A0 → 1 ≤ b1 → 1 ≤ b2 →
        3 ^ (A0 + 2) < 2 ^ (A0 + b1 + 4) → 5 * (2 ^ (A0 + b1 + 4) - 3 ^ (A0 + 2)) < 23 * 2 ^ b1 →
        3 ^ (A0 + 2) < 2 ^ (A0 + b2 + 4) → 5 * (2 ^ (A0 + b2 + 4) - 3 ^ (A0 + 2)) < 23 * 2 ^ b2 →
        b1 = b2)) := by
  have hall_m : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ c → 1 ≤ m →
      HetWaveCircuitPlus66 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let K := sumPref66 a m
      let S := sumPref66 (fun j => a j + (d j - 1)) m
      let t0 := ((q - 2) * x 0 + c) / 2 ^ a 0
      q ^ K < 2 ^ S ∧
      (2 ^ S - q ^ K) * t0 = carryPrefix66 q c m a d m ∧
      (∀ r0 ≤ t0, (2 ^ S - q ^ K) * r0 ≤ carryPrefix66 q c m a d m) := by
    intro q c m x a d hq hc hm hC hd2 K S t0
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    set E := fun j => d j - 1 + a ((j + 1) % m)
    have hpref : ∀ k ≤ m,
        q ^ sumPref66 a k * t 0 + carryPrefix66 q c m a d k =
          2 ^ sumPref66 E k * t (k % m) := by
      intro k hk
      induction k with
      | zero => simp [sumPref66, carryPrefix66, Nat.zero_mod]
      | succ k ih =>
        have hk_lt : k < m := by omega
        have ih' := ih (by omega)
        rw [Nat.mod_eq_of_lt hk_lt] at ih'
        have hrec := reduced_t_rec_plus_66 hq hm hC hk_lt
        dsimp only at hrec
        change q ^ a k * t k + (2 ^ (d k - 1) - 1) * c = 2 ^ E k * t ((k + 1) % m) at hrec
        simp only [sumPref66, carryPrefix66]
        calc q ^ (sumPref66 a k + a k) * t 0 +
                (q ^ a k * carryPrefix66 q c m a d k + 2 ^ sumPref66 E k * (2 ^ (d k - 1) - 1) * c)
            = q ^ a k * (q ^ sumPref66 a k * t 0 + carryPrefix66 q c m a d k) +
                2 ^ sumPref66 E k * (2 ^ (d k - 1) - 1) * c := by rw [pow_add]; ring
          _ = q ^ a k * (2 ^ sumPref66 E k * t k) +
                2 ^ sumPref66 E k * (2 ^ (d k - 1) - 1) * c := by rw [ih']
          _ = 2 ^ sumPref66 E k * (q ^ a k * t k + (2 ^ (d k - 1) - 1) * c) := by ring
          _ = 2 ^ sumPref66 E k * (2 ^ E k * t ((k + 1) % m)) := by rw [hrec]
          _ = 2 ^ (sumPref66 E k + E k) * t ((k + 1) % m) := by rw [pow_add]; ring
    have hm_eq := hpref m le_rfl
    rw [Nat.mod_self, sum_ad_shift_66 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)] at hm_eq
    have hcarry_pos : 1 ≤ carryPrefix66 q c m a d m := by
      have hm_s : m = (m - 1) + 1 := by omega
      conv_rhs => arg 6; rw [hm_s]
      simp only [carryPrefix66]
      have hd_last : 2 ≤ d (m - 1) := hd2 (m - 1) (by omega)
      have h2b_ge2 : 2 ≤ 2 ^ (d (m - 1) - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d (m - 1) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2E_pos : 1 ≤ 2 ^ sumPref66 E (m - 1) := Nat.one_le_pow _ _ (by decide)
      have hsub_pos : 1 ≤ 2 ^ (d (m - 1) - 1) - 1 := by omega
      have h1 : 0 < 2 ^ sumPref66 E (m - 1) * (2 ^ (d (m - 1) - 1) - 1) :=
        Nat.mul_pos (by omega) (by omega)
      have h2 : 0 < 2 ^ sumPref66 E (m - 1) * (2 ^ (d (m - 1) - 1) - 1) * c :=
        Nat.mul_pos h1 (by omega)
      change 1 ≤ q ^ a (m - 1) * carryPrefix66 q c m a d (m - 1) +
        2 ^ sumPref66 E (m - 1) * (2 ^ (d (m - 1) - 1) - 1) * c
      omega
    have ht0_pos : 1 ≤ t0 := t_pos_plus_66 hc hC (by omega)
    have hlt : q ^ K < 2 ^ S := by
      change q ^ K * t0 + carryPrefix66 q c m a d m = 2 ^ S * t0 at hm_eq
      have : q ^ K * t0 < 2 ^ S * t0 := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hD_eq : (2 ^ S - q ^ K) * t0 = carryPrefix66 q c m a d m := by
      change q ^ K * t0 + carryPrefix66 q c m a d m = 2 ^ S * t0 at hm_eq
      rw [Nat.sub_mul]
      exact Nat.sub_eq_of_eq_add' hm_eq.symm
    exact ⟨hlt, hD_eq, fun r0 hr0 => hD_eq ▸ Nat.mul_le_mul_left _ hr0⟩
  have h3wave : ∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus66 q 1 3 x a d →
      2 ≤ d 0 → 2 ≤ d 1 → 2 ≤ d 2 →
      let K := a 0 + a 1 + a 2
      let S := K + (d 0 - 1) + (d 1 - 1) + (d 2 - 1)
      let t0 := ((q - 2) * x 0 + 1) / 2 ^ a 0
      let C3 := q ^ (a 1 + a 2) + 2 ^ a 1 * q ^ a 2 * (2 ^ (d 1 - 1) - 1) +
        2 ^ (a 1 + (d 1 - 1) + a 2) * (2 ^ (d 2 - 1) - 1)
      (2 ^ S - q ^ K) * t0 = C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2) ∧
      (2 * C3 ≤ 2 ^ (a 0 + a 1 + a 2 + (d 1 - 1) + (d 2 - 1)) →
        q ^ K < 2 ^ (S - 1) → False) := by
    intro q x a d hq hC hd0 hd1 hd2 K S t0 C3
    have hd_all : ∀ i < 3, 2 ≤ d i := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨hlt, hD, _⟩ := hall_m hq (by decide) (by decide) hC hd_all
    have hK_eq : sumPref66 a 3 = K := by simp [sumPref66, K]
    have hS_eq : sumPref66 (fun j => a j + (d j - 1)) 3 = S := by
      simp only [sumPref66, S, K]; omega
    rw [hK_eq, hS_eq] at hlt hD
    have hcarry3 : carryPrefix66 q 1 3 a d 3 = C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2) := by
      simp only [carryPrefix66, sumPref66, zero_add, pow_zero, one_mul, mul_one,
        show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide]
      have h2b0 : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by decide)
      have h2b1 : 1 ≤ 2 ^ (d 1 - 1) := Nat.one_le_pow _ _ (by decide)
      have h2b2 : 1 ≤ 2 ^ (d 2 - 1) := Nat.one_le_pow _ _ (by decide)
      have hle_q : q ^ (a 1 + a 2) ≤ C3 * 2 ^ (d 0 - 1) := by
        have h1 : q ^ (a 1 + a 2) ≤ C3 := by dsimp only [C3]; omega
        exact le_trans h1 (Nat.le_mul_of_pos_right _ h2b0)
      zify [h2b0, h2b1, h2b2, hle_q]
      dsimp only [C3]
      push_cast [h2b0, h2b1, h2b2]
      rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hcarry3] at hD
    refine ⟨hD, ?_⟩
    intro hdom hnc
    have ht0_pos : 1 ≤ t0 := t_pos_plus_66 (by decide) hC (by omega)
    have hD_le : 2 ^ S - q ^ K ≤ C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2) := by
      have hmul := Nat.mul_le_mul_left (2 ^ S - q ^ K) ht0_pos
      rw [mul_one] at hmul
      change (2 ^ S - q ^ K) * t0 = C3 * 2 ^ (d 0 - 1) - q ^ (a 1 + a 2) at hD
      omega
    have hS_pos : 1 ≤ S := by dsimp only [S, K]; omega
    have hpow_half : 2 ^ S = 2 * 2 ^ (S - 1) := by
      conv_lhs => rw [show S = (S - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hD_gt_half : 2 ^ (S - 1) < 2 ^ S - q ^ K := by omega
    have h2S_eq : 2 ^ S = 2 ^ (a 0 + a 1 + a 2 + (d 1 - 1) + (d 2 - 1)) * 2 ^ (d 0 - 1) := by
      rw [← pow_add]; congr 1; dsimp only [S, K]; omega
    have hC_mul : 2 * (C3 * 2 ^ (d 0 - 1)) ≤ 2 ^ S := by
      rw [h2S_eq, ← mul_assoc]; exact Nat.mul_le_mul_right _ hdom
    have hq12_pos : 1 ≤ q ^ (a 1 + a 2) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨hall_m, h3wave, ⟨?_, ?_⟩⟩
  · -- (3a) Infinite parametric 3-wave critical-band (A0, 1, 1), (b0, 1, 1) theorem (3x + 1)
    intro x a d hC hd0 ha1 ha2 hd1 hd2 hnontriv t0
    have hd_all : ∀ i < 3, 2 ≤ d i := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    obtain ⟨hD, _⟩ := h3wave (q := 3) (by decide) hC hd0 (by omega) (by omega)
    have hK_eq : a 0 + a 1 + a 2 = a 0 + 2 := by rw [ha1, ha2]
    have hS_eq : a 0 + a 1 + a 2 + (d 0 - 1) + (d 1 - 1) + (d 2 - 1) = a 0 + (d 0 - 1) + 4 := by
      rw [ha1, ha2, hd1, hd2]; omega
    have hC3_eq :
        3 ^ (a 1 + a 2) + 2 ^ a 1 * 3 ^ a 2 * (2 ^ (d 1 - 1) - 1) +
          2 ^ (a 1 + (d 1 - 1) + a 2) * (2 ^ (d 2 - 1) - 1) = 23 := by
      rw [ha1, ha2, hd1, hd2]; decide
    have h3_12 : 3 ^ (a 1 + a 2) = 9 := by rw [ha1, ha2]; decide
    rw [hS_eq, hK_eq, hC3_eq, h3_12] at hD
    simp only [show 3 - 2 = 1 by decide, one_mul] at hD
    change (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) * t0 = 23 * 2 ^ (d 0 - 1) - 9 at hD
    have ht0_info := three_x_plus_one_t_odd_and_ge3_66 (by decide) hC hd_all (j := 0) (by omega)
    have ht0_odd : t0 % 2 = 1 := ht0_info.1
    have ht0_pos : 1 ≤ t0 := ht0_info.2.1
    have hlt_D : 3 ^ (a 0 + 2) < 2 ^ (a 0 + (d 0 - 1) + 4) := by
      have h2b : 2 ≤ 2 ^ (d 0 - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) * t0 := by omega
      by_contra hle
      have hz : 2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2) = 0 := by omega
      rw [hz, zero_mul] at hpos; omega
    -- Step 1: Unconditional 3 ≤ d 0 (killing d 0 = 2 for ALL a 0 ≥ 1!)
    have hd0_ge3 : 3 ≤ d 0 := by
      by_contra hlt
      have hd0_2 : d 0 = 2 := by omega
      rw [hd0_2] at hD hlt_D
      simp only [show 2 - 1 = 1 by decide, pow_one] at hD hlt_D
      have ha0_lt4 : a 0 < 4 := by
        by_contra hge
        have := three_pow_gt_two_pow_shift_66 (A0 := 6) (shift := 3) (by decide) (a 0 + 2) (by omega)
        rw [show a 0 + 2 + 3 = a 0 + 1 + 4 by omega] at this
        omega
      have ha0_ge1 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
      have : a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 := by omega
      rcases this with ha | ha | ha
      · rw [ha] at hD
        have ht1 : t0 = 1 := by omega
        obtain ⟨i, hi, hxi⟩ := hnontriv
        exact hxi (trivial_orbit_collapse_66 (by decide) hC hd_all (j0 := 0) (by omega) ha ht1 i hi)
      · rw [ha] at hD; omega
      · rw [ha] at hD; omega
    -- Step 2: Unconditional 5 ≤ t0 (and 7 ≤ t0 when a 0 % 2 = 1) via incoming mod 3 + outgoing mod 8!
    have ht0_bounds : 5 ≤ t0 ∧ (a 0 % 2 = 1 → 7 ≤ t0) := by
      -- Incoming mod 3 from wave 2 (a 2 = 1, d 2 = 2 => b 2 = 1):
      have hrec2 := reduced_t_rec_plus_66 (q := 3) (c := 1) (by decide) (by decide) hC (j := 2) (by omega)
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, ha2, hd2,
        show (2 + 1) % 3 = 0 by decide] at hrec2
      change 3 ^ 1 * ((x 2 + 1) / 2 ^ 1) + (2 ^ 1 - 1) = 2 ^ (1 + a 0) * t0 at hrec2
      have hmod3 : (2 ^ (1 + a 0) * t0) % 3 = 1 := by
        rw [← hrec2]; omega
      have h2sum3 := two_pow_mod_three_66 (1 + a 0)
      rw [Nat.mul_mod, h2sum3] at hmod3
      -- Outgoing mod 8 from wave 0 (d 0 ≥ 3 => b 0 ≥ 2, a 1 = 1 => b 0 + a 1 ≥ 3):
      have hrec0 := reduced_t_rec_plus_66 (q := 3) (c := 1) (by decide) (by decide) hC (j := 0) (by omega)
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, ha1,
        show (0 + 1) % 3 = 1 by decide] at hrec0
      change 3 ^ a 0 * t0 + (2 ^ (d 0 - 1) - 1) = 2 ^ (d 0 - 1 + 1) * ((x 1 + 1) / 2 ^ 1) at hrec0
      have hmod8 : (3 ^ a 0 * t0 + (2 ^ (d 0 - 1) - 1)) % 8 = 0 := by
        rw [hrec0, Nat.mul_mod, two_pow_ge_mod_eight_66 (by omega)]; simp
      have h3_8 := three_pow_mod_eight_66 (a 0)
      have h2b_ge4 : 4 ≤ 2 ^ (d 0 - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsub8 : (2 ^ (d 0 - 1) - 1) % 8 = 3 ∨ (2 ^ (d 0 - 1) - 1) % 8 = 7 := by
        by_cases hd03 : d 0 = 3
        · left; rw [hd03]; decide
        · right
          have h0 : 2 ^ (d 0 - 1) % 8 = 0 := two_pow_ge_mod_eight_66 (by omega)
          omega
      have hpar : a 0 % 2 = 0 ∨ a 0 % 2 = 1 := by omega
      rcases hpar with ha0 | ha0
      · have h1a : (1 + a 0) % 2 ≠ 0 := by omega
        simp only [h1a, ↓reduceIte] at hmod3
        simp only [ha0, ↓reduceIte] at h3_8
        have ht3 : t0 % 3 = 2 := by omega
        have ht5 : t0 % 24 = 5 ∨ t0 % 24 = 17 := by
          rw [Nat.add_mod, Nat.mul_mod (3 ^ a 0), h3_8] at hmod8
          rcases hsub8 with hs | hs <;> rw [hs] at hmod8 <;> omega
        have hle24 : t0 % 24 ≤ t0 := Nat.mod_le _ _
        exact ⟨by omega, fun h => by omega⟩
      · have h1a : (1 + a 0) % 2 = 0 := by omega
        have ha0_ne : a 0 % 2 ≠ 0 := by omega
        simp only [h1a, ↓reduceIte, one_mul] at hmod3
        simp only [ha0_ne, ↓reduceIte] at h3_8
        have ht3 : t0 % 3 = 1 := by omega
        have ht7 : t0 % 24 = 7 ∨ t0 % 24 = 19 := by
          rw [Nat.add_mod, Nat.mul_mod (3 ^ a 0), h3_8] at hmod8
          rcases hsub8 with hs | hs <;> rw [hs] at hmod8 <;> omega
        have hle24 : t0 % 24 ≤ t0 := Nat.mod_le _ _
        exact ⟨by omega, fun _ => by omega⟩
    -- Step 3: Sharp squeeze 5 * D < 23 * 2 ^ (d 0 - 1)
    have hsq : 5 * (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) < 23 * 2 ^ (d 0 - 1) := by
      have hmul : 5 * (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) ≤
          (2 ^ (a 0 + (d 0 - 1) + 4) - 3 ^ (a 0 + 2)) * t0 := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ ht0_bounds.1
      omega
    -- Step 4: ALL non-critical b0 dead for ALL a 0 ≥ 1!
    have hnc_kill : 3 ^ (a 0 + 2) < 2 ^ (a 0 + d 0 + 2) → False := by
      intro hnc
      have hpow1 : 2 ^ (a 0 + (d 0 - 1) + 4) = 2 * 2 ^ (a 0 + d 0 + 2) := by
        rw [show a 0 + (d 0 - 1) + 4 = (a 0 + d 0 + 2) + 1 by omega, pow_succ, mul_comm]
      have ha0_ge1 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
      have hpow2 : 16 * 2 ^ (d 0 - 1) ≤ 2 ^ (a 0 + d 0 + 2) := by
        have : 16 * 2 ^ (d 0 - 1) = 2 ^ (4 + (d 0 - 1)) := by rw [pow_add]; rfl
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- Step 5: Complete ALL-A0 elimination for d 0 ≤ 9 (b 0 ∈ {2..8})!
    have hkill_b8 : d 0 ≤ 9 → False := by
      intro hd9
      set b0 := d 0 - 1
      have hcut : ∀ A_cut, 2 ^ (A_cut + b0 + 4) < 3 ^ (A_cut + 2) → a 0 < A_cut := by
        intro A_cut h0
        by_contra hge
        have h1 := three_pow_gt_two_pow_shift_66 (A0 := A_cut + 2) (shift := b0 + 2)
          (by simpa only [show A_cut + 2 + (b0 + 2) = A_cut + b0 + 4 by omega] using h0)
          (a 0 + 2) (by omega)
        rw [show a 0 + 2 + (b0 + 2) = a 0 + b0 + 4 by omega] at h1
        omega
      have ha0_lt16 : a 0 < 16 := by
        have : b0 = 2 ∨ b0 = 3 ∨ b0 = 4 ∨ b0 = 5 ∨ b0 = 6 ∨ b0 = 7 ∨ b0 = 8 := by omega
        rcases this with h | h | h | h | h | h | h <;> rw [h] at hcut
        · have := hcut 5 (by decide); omega
        · have := hcut 7 (by decide); omega
        · have := hcut 9 (by decide); omega
        · have := hcut 10 (by decide); omega
        · have := hcut 12 (by decide); omega
        · have := hcut 14 (by decide); omega
        · have := hcut 16 (by decide); omega
      have hfin : ∀ idx < 144,
          let b' := idx / 16
          let a' := idx % 16
          (2 ≤ b' ∧ 1 ≤ a') →
          ¬ (3 ^ (a' + 2) < 2 ^ (a' + b' + 4) ∧
             5 * (2 ^ (a' + b' + 4) - 3 ^ (a' + 2)) < 23 * 2 ^ b') := by decide
      have h := hfin (b0 * 16 + a 0) (by omega)
      dsimp only at h
      have h1 : (b0 * 16 + a 0) / 16 = b0 := by omega
      have h2 : (b0 * 16 + a 0) % 16 = a 0 := by omega
      rw [h1, h2] at h
      exact h ⟨by omega, (hC.1 0 (by omega)).1⟩ ⟨hlt_D, hsq⟩
    exact ⟨hD, hd0_ge3, ht0_bounds.1, ht0_bounds.2, hsq, hnc_kill, hkill_b8⟩
  · -- (3b) Universal b0-uniqueness for the 3-wave critical-band squeeze (∀ A0 ≥ 1!)
    intro A0 b1 b2 hA0 _hb1 _hb2 h1u h1l h2u h2l
    have h2A : 32 ≤ 2 ^ (A0 + 4) := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (A0 + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsplit : ∀ b, 2 ^ (A0 + b + 4) = 2 ^ b * 2 ^ (A0 + 4) := by
      intro b; rw [← pow_add]; congr 1; omega
    rw [hsplit b1] at h1u h1l
    rw [hsplit b2] at h2u h2l
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * 2 ^ b1 ≤ 2 ^ b2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 5 * (2 ^ b1 * 2 ^ (A0 + 4)) ≤ 2 ^ b2 * (5 * 2 ^ (A0 + 4) - 23) := by
        calc 5 * (2 ^ b1 * 2 ^ (A0 + 4))
            ≤ 2 ^ b1 * (2 * (5 * 2 ^ (A0 + 4) - 23)) := by
              have : 5 * 2 ^ (A0 + 4) ≤ 2 * (5 * 2 ^ (A0 + 4) - 23) := by omega
              calc 5 * (2 ^ b1 * 2 ^ (A0 + 4)) = 2 ^ b1 * (5 * 2 ^ (A0 + 4)) := by ring
                _ ≤ 2 ^ b1 * (2 * (5 * 2 ^ (A0 + 4) - 23)) := Nat.mul_le_mul_left _ this
          _ = (2 * 2 ^ b1) * (5 * 2 ^ (A0 + 4) - 23) := by ring
          _ ≤ 2 ^ b2 * (5 * 2 ^ (A0 + 4) - 23) := Nat.mul_le_mul_right _ h2le
      have h2l' : 2 ^ b2 * (5 * 2 ^ (A0 + 4) - 23) < 5 * 3 ^ (A0 + 2) := by
        have hsub : 2 ^ b2 * (5 * 2 ^ (A0 + 4) - 23) = 5 * (2 ^ b2 * 2 ^ (A0 + 4)) - 23 * 2 ^ b2 := by
          rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
        rw [hsub]; omega
      omega
    · have h2le : 2 * 2 ^ b2 ≤ 2 ^ b1 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 5 * (2 ^ b2 * 2 ^ (A0 + 4)) ≤ 2 ^ b1 * (5 * 2 ^ (A0 + 4) - 23) := by
        calc 5 * (2 ^ b2 * 2 ^ (A0 + 4))
            ≤ 2 ^ b2 * (2 * (5 * 2 ^ (A0 + 4) - 23)) := by
              have : 5 * 2 ^ (A0 + 4) ≤ 2 * (5 * 2 ^ (A0 + 4) - 23) := by omega
              calc 5 * (2 ^ b2 * 2 ^ (A0 + 4)) = 2 ^ b2 * (5 * 2 ^ (A0 + 4)) := by ring
                _ ≤ 2 ^ b2 * (2 * (5 * 2 ^ (A0 + 4) - 23)) := Nat.mul_le_mul_left _ this
          _ = (2 * 2 ^ b2) * (5 * 2 ^ (A0 + 4) - 23) := by ring
          _ ≤ 2 ^ b1 * (5 * 2 ^ (A0 + 4) - 23) := Nat.mul_le_mul_right _ h2le
      have h1l' : 2 ^ b1 * (5 * 2 ^ (A0 + 4) - 23) < 5 * 3 ^ (A0 + 2) := by
        have hsub : 2 ^ b1 * (5 * 2 ^ (A0 + 4) - 23) = 5 * (2 ^ b1 * 2 ^ (A0 + 4)) - 23 * 2 ^ b1 := by
          rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
        rw [hsub]; omega
      omega

/-! ## §4. Public Theorem 4: Mandatory 4-Way Sharp Falsification (`decide`, `0` axioms) -/

/-- **Public Theorem 4 (Mandatory 4-Way Sharp Falsification & Exact Threshold Verification,
`0` Axioms)**:
1. **Exact Pure-`ℕ` Uncapped Density Ceiling Thresholds**:
   - `[NA2A]` base `3x + 1`: `4^13 * 16^5 > 3^13 * 33^5` (`13/18 = 72.22%`, `5/7` fails),
   - `t_j ≥ 3`-sharpened `3x + 1`: **`12^4 * 48^3 > 7^4 * 97^3` (`4/7 = 57.14%`!)**,
   - Deep `4×`-expanding `3x + 1`: `3^9 * 32^7 > 129^7` (`9/16 = 56.25%`),
   - Universal ALL-odd-`q ≥ 3`: `4^16 * 2^5 > 3^16 * 5^5` (`16/21 = 76.19%`).
2. **`3x + 1` `{1}`**: exact `3`-wave direct-sum carry `(2^6 - 3^3) * 1 = 37 = 23 * 2^1 - 9`.
3. **ALL THREE Genuine Positive `5x + 1` Cycles (Razor-Sharp Falsification of `b ≥ A + 2`!)**:
   - `{1, 3}` (`A = 2, b = 3 = A + 1`): `5^2 * 1 + 7 = 2^5 * 1`,
   - `{13, 33, 83}` (`A = 3, b = 4 = A + 1`): `5^3 * 5 + 15 = 2^7 * 5`,
   - `{17, 43, 27}` (`A = [2, 1], b = [2, 2], t = [13, 41]`): exact `2`-wave product `1`.
4. **BOTH Genuine Positive `3x - 1` Cycles (`{5, 7}` & `{17..91}`)**: exact reduced recurrences.
5. **Affine `3x + 5 {23, 37, 29}` & `ℤ_{(2)}` (`3x + 1 {5/7}` & `7x + 1 {-3/11}`)**:
   exact rational orbit recurrences cleared to `ℕ` (`3^2 * 3 + 3 * 7 = 2^4 * 3` on `3x + 1 {5/7}`;
   `7^2 * 1 + 3 * 11 = 2^4 * 1 + 66` — i.e. `7^2 * (-1/11) + 3 = 2^4 * (-1/11)` ⇒ `49 + 16 * (-1) = 33 = 3 * 11`!). -/
theorem wave66_mandatory_four_way_sharp_falsification :
    -- (1) All four exact pure-ℕ uncapped density ceiling thresholds
    ((3 ^ 5 * 33 ^ 2 > 4 ^ 5 * 16 ^ 2 ∧ 4 ^ 13 * 16 ^ 5 > 3 ^ 13 * 33 ^ 5) ∧
     (7 ^ 4 * 97 ^ 3 < 12 ^ 4 * 48 ^ 3) ∧
     (129 ^ 7 < 3 ^ 9 * 32 ^ 7) ∧
     (3 ^ 16 * 5 ^ 5 < 4 ^ 16 * 2 ^ 5)) ∧
    -- (2) 3x + 1 {1} exact 3-wave direct-sum carry
    ((2 ^ 6 - 3 ^ 3) * 1 = 23 * 2 ^ 1 - 9 ∧
      carryPrefix66 3 1 3 (fun _ => 1) (fun _ => 2) 3 = 37) ∧
    -- (3) ALL THREE positive 5x + 1 cycles (sharp b = A + 1 boundary!)
    ((5 ^ 2 * 1 + (2 ^ 3 - 1) = 2 ^ (3 + 2) * 1) ∧
     (5 ^ 3 * 5 + (2 ^ 4 - 1) = 2 ^ (4 + 3) * 5) ∧
     (5 ^ 2 * 13 + (2 ^ 2 - 1) = 2 ^ (2 + 1) * 41 ∧
      5 ^ 1 * 41 + (2 ^ 2 - 1) = 2 ^ (2 + 2) * 13)) ∧
    -- (4) BOTH positive 3x - 1 cycles
    ((3 ^ 2 * 1 = 2 ^ (1 + 2) * 1 + (2 ^ 1 - 1)) ∧
     (3 ^ 4 * 1 = 2 ^ (1 + 3) * 5 + (2 ^ 1 - 1) ∧
      3 ^ 3 * 5 = 2 ^ (3 + 4) * 1 + (2 ^ 3 - 1))) ∧
    -- (5) Affine 3x + 5 {23, 37, 29} & Z_{(2)} (3x + 1 {5/7}, 7x + 1 {-3/11})
    ((3 ^ 2 * 7 + (2 ^ 1 - 1) * 5 = 2 ^ (1 + 1) * 17 ∧
      3 ^ 1 * 17 + (2 ^ 1 - 1) * 5 = 2 ^ (1 + 2) * 7) ∧
     (3 ^ 2 * 3 + (2 ^ 2 - 1) * 7 = 2 ^ (2 + 2) * 3) ∧
     (7 ^ 2 * 1 = 2 ^ (2 + 2) * 1 + (2 ^ 2 - 1) * 11)) := by
  decide

end Collatz.UniversalUncappedMasterSurplusGeneralQMultiTierAndInfiniteThreeWaveCollapse
end
