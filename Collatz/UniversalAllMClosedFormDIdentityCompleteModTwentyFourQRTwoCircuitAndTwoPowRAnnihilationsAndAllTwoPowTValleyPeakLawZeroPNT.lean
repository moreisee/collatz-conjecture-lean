module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact All-`m` Direct-Sum `D`-Identity (`[MQ2A]`), Complete `8/8` `mod 24` Quadratic-Reciprocity `2`-Circuit `D`-Divisibility Classification & Double-Prime Annihilations (`[MR2A]` + `[MS2A]`), Infinite `p ≡ 23 (mod 24)` Balanced `2^r`-Wave (`m = 2, 4, 8, ...`) `D`-Divisibility Theorem, & Universal `1`-Line All-`2^t` Valley-Peak Congruence Law (`[MQ2B]`: `mod 16/32/64/512` Peak Atlas, ZERO `Collatz/` Deps, ZERO Baker/PNT/`Real.log`/Sieves)

This completely self-contained (`0` `Collatz/` deps, `3` targeted pure-Mathlib imports) Phase 25 Pillar 2
pure-theory module formalizes and extends Reports `MQ` `[MQ2A]`/`[MQ2B]`, `MR` `[MR2A]`, and `MS` `[MS2A]`
across ALL odd `q ≥ 3`, ALL odd `c ≥ 1`, ALL `m ≥ 1`, and ALL primes `p ≥ 5`:

1. **§1. Exact All-`m` Closed-Form Direct-Sum `D`-Identity (`[MQ2A]`, BOTH `q x + c` & `q x - c`)**:
   - Proves for EVERY `q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`:
     * `q x + c`: `(2 ^ S - q ^ k) * ((q - 2) * x 0 + c) = directCarrySum59 q c m a d m`,
     * `q x - c`: `(q ^ k - 2 ^ S) * ((q - 2) * x 0 - c) = directCarrySum59 q c m a d m`,
     where `directCarrySum59` equals
     `∑_{j < m} q ^ (∑_{j < i < m} a i) * 2 ^ (∑_{i < j} (a i - 1 + d i) + a j) * (2 ^ (d j - 1) - 1) * c`.
   - Specializes to:
     * Exact `m = 2` identity `D * ((q - 2) * x 0 ± c) = 2 ^ a 0 * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) * c`,
     * Balanced-descent `m = 2` factorization `2 ^ a 0 * (2 ^ (d - 1) - 1) * (q ^ a 1 + 2 ^ (a 1 + d - 1)) * c`,
     * **Exact balanced `m = 2 ^ r` (`∀ r ≥ 1` TO INFINITY!) geometric product factorization**:
       `D * ((q - 2) * x 0 ± c) = 2 ^ A * (2 ^ (d - 1) - 1) * c * ∏_{i < r} ((q ^ A) ^ (2 ^ i) + (2 ^ (A + d - 1)) ^ (2 ^ i))`!

2. **§2. Complete `mod 24` Quadratic-Reciprocity `2`-Circuit `D`-Divisibility Classification (`[MR2A]` + `[MS2A]`)**:
   - For EVERY prime `p ≥ 5`, EVERY balanced-descent `2`-circuit (`d 0 = d 1 = d ≥ 2`, BOTH `3x + 1` & `3x - 1`,
     `p ∣ D`, `¬ (p ∣ 2 ^ (d - 1) - 1)` — ZERO size bound!):
     * `p % 24 = 23 ⇒ False` (kills ALL `d ≥ 2` unconditionally — forces `p ∣ 2 ^ (d - 1) - 1`!);
     * `p % 24 = 5 ⇒ d % 2 = 1` (kills ALL even `d ≥ 2`, starting at `p = 5`!);
     * `p % 24 = 19 ⇒ d % 2 = 0` (kills ALL odd `d ≥ 3`, starting at `p = 19`!);
     * `p % 24 = 7 ⇒ a 0 % 2 = 1 ∧ a 1 % 2 = 1`;
     * `p % 24 = 17 ⇒ a 0 % 2 = 0 ∧ a 1 % 2 = 0`;
     * `p % 24 = 11 ⇒ a 0 % 2 = d % 2 ∧ a 1 % 2 = d % 2`;
     * `p % 24 = 13 ⇒ a 0 % 2 = (d - 1) % 2 ∧ a 1 % 2 = (d - 1) % 2`.
   - Deduces **Instant Double-Prime Annihilations** (`p_5 · p_19 [95]`, `p_7 · p_17 [119]`, `p_11 · p_13 [143]`),
     **Unbalanced `(d 0, d 1)` `p ≡ 23 (mod 24)` QR Kill**, and exact **`p = 13` & `p = 19` `d 0 = d 1 = 2` Unconditional Kills** (`∀ a 0, a 1 ≥ 1`)!

3. **§3. Infinite `p ≡ 23 (mod 24)` Balanced `2 ^ r`-Wave (`m = 2, 4, 8, 16, ...` TO INFINITY!) `D`-Divisibility Theorem**:
   - Combines `p % 24 = 23` at `i = 0` with `p % 4 = 3` sum-of-two-squares (`ZMod.mod_four_ne_three_of_sq_eq_neg_sq`)
     at every `i ≥ 1` to prove: for EVERY `r ≥ 1`, EVERY prime `p ≡ 23 (mod 24)`, and EVERY balanced
     `2 ^ r`-wave circuit (BOTH `3x + 1` & `3x - 1`, ZERO size bound!), **`p ∣ D ⇒ p ∣ 2 ^ (d - 1) - 1`**!

4. **§4. Universal `1`-Line All-`2^t` Valley-Peak Congruence Law (`[MQ2B]`, `mod 16/32/64/512` Peak Atlas)**:
   - Proves for ALL `q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`, `HetWavePeakPlus59`:
     `(q - 2) * (q * y j + c) + 2 ^ d j * c = 2 ^ (d j + a j') * t j'` with `t j' % 2 = 1` (`2 ≤ d j'`),
     locking exact `v_2 = d j + a j'`!
   - Specializes to `3x + 1`: `2 ^ (d j + a j') ∣ 3 * y j + 1 + 2 ^ d j` AND
     `¬ (2 ^ (d j + a j' + 1) ∣ 3 * y j + 1 + 2 ^ d j)`, yielding the sharp `mod 16/32/64/512` peak atlas
     `(2,1) ⇒ 1 mod 16`, `(2,2) ⇒ 25 mod 32`, `(2,3) ⇒ 9 mod 64`, `(2,≥4) ⇒ 41 mod 64`,
     `(3,2) ⇒ 29 mod 64`, `(4,4) ⇒ 421 mod 512`, plus the pure `mod 16` lock `y j % 16 = 1 ⇒ d j = 2 ∧ a j' = 1`!

5. **§5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies `[MQ2A]`, `[MR2A]`, `[MS2A]`, & `[MQ2B]` literally across `3x + 1 {1}`, ALL THREE `5x + 1` cycles,
   BOTH `3x - 1` cycles (`{5, 7}`, `{17..91}: 2224 == 2224, 5560 == 5560, 27 + 112 = 139 = |D|`),
   affine `3x + 5 {23, 37, 29}`, `ℤ_{(2)} {5/7, 11/7}`, and `23 ∣ (3^5 - 2^7) = 115` with `[19, 11, 21, 20] mod 23`!
-/

@[expose] public section

namespace UniversalAllMDIdentityModTwentyFourQRTwoCircuitAndTwoPowTPeakLaw

/-! ## §0. Self-Contained Pure-`ℕ` Sums, Products, Direct-Sum Carry Numerator, & Circuit Predicates -/

/-- Pure-`ℕ` prefix sum `∑_{j < n} f j`. -/
def sumPref59 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref59 f n + f n

/-- Pure-`ℕ` tail sum `∑_{i = start}^{m - 1} f i`. -/
def sumTail59 (f : ℕ → ℕ) (start m : ℕ) : ℕ :=
  sumPref59 f m - sumPref59 f start

/-- Pure-`ℕ` prefix product `∏_{i < r} f i`. -/
def prodPref59 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref59 f n * f n

/-- Exact `[MQ2A]` direct-sum carry numerator:
`∑_{j < n} q ^ (∑_{j < i < n} a i) * 2 ^ (∑_{i < j} (a i - 1 + d i) + a j) * (2 ^ (d j - 1) - 1) * c`.
Defined cleanly via forward recurrence matching the explicit direct sum at every prefix `n`. -/
def directCarryRec59 (q c : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    q ^ a n * directCarryRec59 q c a d n +
      2 ^ (sumPref59 (fun i => a i - 1 + d i) n + a n) * (2 ^ (d n - 1) - 1) * c

/-- Explicit term-by-term `[MQ2A]` direct sum `∑_{j < m} q^{∑_{i=j+1}^{m-1} a_i} * 2^{∑_{i<j}(a_i-1+d_i)+a_j} * (2^{d_j-1}-1) * c`. -/
def directCarrySum59 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ :=
  sumPref59 (fun j =>
    q ^ sumTail59 a (j + 1) m *
      2 ^ (sumPref59 (fun i => a i - 1 + d i) j + a j) * (2 ^ (d j - 1) - 1) * c) m

/-- Self-contained pure-`ℕ` `m`-wave `q x + c` circuit. -/
def HetWaveCircuitPlus59 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
    q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Self-contained pure-`ℕ` `m`-wave `q x - c` circuit. -/
def HetWaveCircuitMinus59 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
    q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-- Explicit valley-to-peak-to-valley wave decomposition (`q x + c`) with peaks `y j`. -/
def HetWavePeakPlus59 (q c m : ℕ) (x y a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ y j ∧ y j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1) * ((q - 2) * y j + c) = q ^ (a j - 1) * ((q - 2) * x j + c)) ∧
  (∀ j < m, 2 ^ d j * x ((j + 1) % m) = q * y j + c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-! ## §0b. Private Helpers: Sums, Geometric `2^r` Factorization, & Conservation Laws -/

private theorem sumPref59_mono (f : ℕ → ℕ) : ∀ {a b}, a ≤ b → sumPref59 f a ≤ sumPref59 f b := by
  intro a b hab
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [sumPref59]
    omega

private theorem sumPref59_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref59 f n = sumPref59 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref59]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref59_const (c : ℕ) : ∀ n, sumPref59 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref59]
  | succ n ih => simp only [sumPref59, ih, Nat.succ_mul]

private theorem sumPref59_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPref59 (fun j => c * f j) n = c * sumPref59 f n := by
  intro n
  induction n with
  | zero => simp [sumPref59]
  | succ n ih => simp only [sumPref59, ih]; ring

private theorem pow_le_pow_left_59 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih h

private theorem pow_odd_mod_two_59 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_59 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem directCarryRec59_eq_directCarrySum59 (q c : ℕ) (a d : ℕ → ℕ) :
    ∀ m, directCarryRec59 q c a d m = directCarrySum59 q c m a d := by
  intro m
  induction m with
  | zero => simp [directCarryRec59, directCarrySum59, sumPref59]
  | succ m ih =>
    unfold directCarrySum59
    simp only [directCarryRec59, sumPref59, ih, directCarrySum59]
    have htail_last : sumTail59 a (m + 1) (m + 1) = 0 := by
      unfold sumTail59; exact Nat.sub_self _
    rw [htail_last, pow_zero, one_mul]
    congr 1
    rw [← sumPref59_mul_left (q ^ a m)]
    apply sumPref59_congr
    intro j hj
    have htail_step : sumTail59 a (j + 1) (m + 1) = a m + sumTail59 a (j + 1) m := by
      unfold sumTail59
      have hle : sumPref59 a (j + 1) ≤ sumPref59 a m := sumPref59_mono a (by omega)
      change sumPref59 a m + a m - sumPref59 a (j + 1) = a m + (sumPref59 a m - sumPref59 a (j + 1))
      omega
    rw [htail_step, pow_add]; ring

private theorem one_line_conservation_plus_59 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus59 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_59 (by omega) (a j)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hRsub : 2 ^ a j * (2 ^ (d j - 1) - 1) + 2 ^ a j = 2 ^ (a j - 1 + d j) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← h2split]
    exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
  have hqc : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2q]
  calc 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c)
      = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by ring
    _ = q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c +
          (2 ^ a j * (2 ^ (d j - 1) - 1) + 2 ^ a j) * c := by rw [hW, hRsub]
    _ = q ^ a j * ((q - 2) * x j) + ((q ^ a j - 2 ^ a j) * c + 2 ^ a j * c) +
          2 ^ a j * (2 ^ (d j - 1) - 1) * c := by ring
    _ = q ^ a j * ((q - 2) * x j) + q ^ a j * c + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [hqc]
    _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by ring

private theorem one_line_conservation_minus_59 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus59 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) := by
  rcases hC.1 j hj with ⟨ha, hd, _, _, hcx⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hcx' : c ≤ (q - 2) * x ((j + 1) % m) := (hC.1 _ hj').2.2.2.2
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_59 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [hcx, hcx', h2q, h1d] at hW ⊢
  have h2z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ a j : ℤ) * (2 ^ (d j - 1) : ℤ) := by
    exact_mod_cast h2split
  rw [h2z] at hW ⊢
  linarith

private theorem direct_prefix_plus_59 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus59 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref59 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) + c) =
        q ^ sumPref59 a n * ((q - 2) * x 0 + c) + directCarryRec59 q c a d n := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref59, directCarryRec59]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_plus_59 hq hC hnm
    simp only [sumPref59, directCarryRec59]
    rw [pow_add 2 (sumPref59 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref59 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref59 a n) (a n)]
    calc 2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) + c)
        = 2 ^ sumPref59 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) + c)) := by ring
      _ = 2 ^ sumPref59 (fun i => a i - 1 + d i) n *
            (q ^ a n * ((q - 2) * x n + c) + 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref59 (fun i => a i - 1 + d i) n * ((q - 2) * x n + c)) +
            2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by
          ring
      _ = q ^ a n * (q ^ sumPref59 a n * ((q - 2) * x 0 + c) + directCarryRec59 q c a d n) +
            2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by
          rw [hprev]
      _ = q ^ sumPref59 a n * q ^ a n * ((q - 2) * x 0 + c) +
            (q ^ a n * directCarryRec59 q c a d n +
              2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by
          ring

private theorem direct_prefix_minus_59 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus59 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref59 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) - c) +
          directCarryRec59 q c a d n =
        q ^ sumPref59 a n * ((q - 2) * x 0 - c) := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref59, directCarryRec59]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_minus_59 hq hm hC hnm
    simp only [sumPref59, directCarryRec59]
    rw [pow_add 2 (sumPref59 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref59 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref59 a n) (a n)]
    calc 2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) - c) +
          (q ^ a n * directCarryRec59 q c a d n +
            2 ^ sumPref59 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c)
        = 2 ^ sumPref59 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) - c) +
              2 ^ a n * (2 ^ (d n - 1) - 1) * c) +
          q ^ a n * directCarryRec59 q c a d n := by ring
      _ = 2 ^ sumPref59 (fun i => a i - 1 + d i) n * (q ^ a n * ((q - 2) * x n - c)) +
          q ^ a n * directCarryRec59 q c a d n := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref59 (fun i => a i - 1 + d i) n * ((q - 2) * x n - c) +
            directCarryRec59 q c a d n) := by ring
      _ = q ^ a n * (q ^ sumPref59 a n * ((q - 2) * x 0 - c)) := by rw [hprev]
      _ = q ^ sumPref59 a n * q ^ a n * ((q - 2) * x 0 - c) := by ring

private theorem geom_two_pow_sum_eq_prod_59 (u v : ℕ) :
    ∀ r, sumPref59 (fun j => u ^ (2 ^ r - 1 - j) * v ^ j) (2 ^ r) =
      prodPref59 (fun i => u ^ (2 ^ i) + v ^ (2 ^ i)) r := by
  intro r
  induction r with
  | zero => simp [sumPref59, prodPref59]
  | succ r ih =>
    have hsplit : ∀ (f : ℕ → ℕ) (n : ℕ),
        sumPref59 f (n + n) = sumPref59 f n + sumPref59 (fun j => f (n + j)) n := by
      intro f n
      have haux : ∀ k, sumPref59 f (n + k) = sumPref59 f n + sumPref59 (fun j => f (n + j)) k := by
        intro k
        induction k with
        | zero => simp [sumPref59]
        | succ k ihk =>
          rw [show n + (k + 1) = (n + k) + 1 by omega]
          simp only [sumPref59]
          omega
      exact haux n
    have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    rw [h2r, hsplit]
    have hleft :
        sumPref59 (fun j => u ^ (2 ^ r + 2 ^ r - 1 - j) * v ^ j) (2 ^ r) =
          u ^ (2 ^ r) * sumPref59 (fun j => u ^ (2 ^ r - 1 - j) * v ^ j) (2 ^ r) := by
      rw [← sumPref59_mul_left]
      apply sumPref59_congr
      intro j hj
      have hexp : 2 ^ r + 2 ^ r - 1 - j = 2 ^ r + (2 ^ r - 1 - j) := by omega
      rw [hexp, pow_add]; ring
    have hright :
        sumPref59 (fun j => u ^ (2 ^ r + 2 ^ r - 1 - (2 ^ r + j)) * v ^ (2 ^ r + j)) (2 ^ r) =
          v ^ (2 ^ r) * sumPref59 (fun j => u ^ (2 ^ r - 1 - j) * v ^ j) (2 ^ r) := by
      rw [← sumPref59_mul_left]
      apply sumPref59_congr
      intro j hj
      have hexp : 2 ^ r + 2 ^ r - 1 - (2 ^ r + j) = 2 ^ r - 1 - j := by omega
      rw [hexp, pow_add]; ring
    rw [hleft, hright, ih]
    simp only [prodPref59]
    ring

private theorem balanced_two_pow_r_directCarrySum_59 (q c A d r : ℕ) :
    directCarrySum59 q c (2 ^ r) (fun _ => A) (fun _ => d) =
      2 ^ A * (2 ^ (d - 1) - 1) * c *
        prodPref59 (fun i => (q ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) r := by
  unfold directCarrySum59
  rw [← geom_two_pow_sum_eq_prod_59 (q ^ A) (2 ^ (A - 1 + d)) r, ← sumPref59_mul_left]
  apply sumPref59_congr
  intro j hj
  unfold sumTail59
  rw [sumPref59_const A (2 ^ r), sumPref59_const A (j + 1),
      sumPref59_const (A - 1 + d) j]
  have htail : 2 ^ r * A - (j + 1) * A = (2 ^ r - 1 - j) * A := by
    rw [← Nat.sub_mul]; congr 1; omega
  rw [htail, pow_add, ← pow_mul q, ← pow_mul 2, mul_comm A (2 ^ r - 1 - j),
      mul_comm (A - 1 + d) j]
  ring

/-! ## §1. Exact All-`m` Direct-Sum `D`-Identity (`[MQ2A]`), `m = 2`, & Balanced `m = 2^r` Factorization -/

/-- **Public Theorem 1 (`[MQ2A]` Exact All-`m` Closed-Form Direct-Sum `D`-Identity, Exact `m = 2`
Identity, & Balanced `m = 2 ^ r` Geometric Product Factorization for BOTH `q x + c` & `q x - c`)**:
1. Exact all-`m` direct-sum identity (`q x + c` & `q x - c`):
   `(|2 ^ S - q ^ k|) * ((q - 2) * x 0 ± c) = directCarrySum59 q c m a d`;
2. Exact `m = 2` closed form (`q x + c` & `q x - c`):
   `(|2 ^ S - q ^ k|) * ((q - 2) * x 0 ± c) = 2 ^ a 0 * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) * c`
   (factoring at `d 0 = d 1 = d` into `2 ^ a 0 * (2 ^ (d - 1) - 1) * (q ^ a 1 + 2 ^ (a 1 + d - 1)) * c`!);
3. Exact balanced `m = 2 ^ r` (`∀ r ≥ 1` TO INFINITY!) geometric product factorization (`q x + c` & `q x - c`):
   `(|2 ^ S - q ^ k|) * ((q - 2) * x 0 ± c) = 2 ^ A * (2 ^ (d - 1) - 1) * c * ∏_{i < r} ((q ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i))`! -/
theorem exact_all_m_closed_form_D_identity_plus_and_minus
    {q c : ℕ} (hq : 3 ≤ q) :
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus59 q c m x a d →
      (2 ^ sumPref59 (fun i => a i - 1 + d i) m - q ^ sumPref59 a m) * ((q - 2) * x 0 + c) =
        directCarrySum59 q c m a d) ∧
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitMinus59 q c m x a d →
      (q ^ sumPref59 a m - 2 ^ sumPref59 (fun i => a i - 1 + d i) m) * ((q - 2) * x 0 - c) =
        directCarrySum59 q c m a d) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus59 q c 2 x a d →
      (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) * ((q - 2) * x 0 + c) =
        2 ^ a 0 * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) * c) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitMinus59 q c 2 x a d →
      (q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) * ((q - 2) * x 0 - c) =
        2 ^ a 0 * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) * c) ∧
    (∀ {r A d : ℕ} {x a dseq : ℕ → ℕ},
      HetWaveCircuitPlus59 q c (2 ^ r) x a dseq →
      (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
      (2 ^ (2 ^ r * (A - 1 + d)) - q ^ (2 ^ r * A)) * ((q - 2) * x 0 + c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c *
          prodPref59 (fun i => (q ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) r) ∧
    (∀ {r A d : ℕ} {x a dseq : ℕ → ℕ},
      HetWaveCircuitMinus59 q c (2 ^ r) x a dseq →
      (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
      (q ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))) * ((q - 2) * x 0 - c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c *
          prodPref59 (fun i => (q ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) r) := by
  have hplus : ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus59 q c m x a d →
      (2 ^ sumPref59 (fun i => a i - 1 + d i) m - q ^ sumPref59 a m) * ((q - 2) * x 0 + c) =
        directCarrySum59 q c m a d := by
    intro m x a d hm hC
    have hpref := direct_prefix_plus_59 hq hC m le_rfl
    rw [Nat.mod_self, directCarryRec59_eq_directCarrySum59] at hpref
    rw [Nat.sub_mul]
    omega
  have hminus : ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitMinus59 q c m x a d →
      (q ^ sumPref59 a m - 2 ^ sumPref59 (fun i => a i - 1 + d i) m) * ((q - 2) * x 0 - c) =
        directCarrySum59 q c m a d := by
    intro m x a d hm hC
    have hpref := direct_prefix_minus_59 hq hm hC m le_rfl
    rw [Nat.mod_self, directCarryRec59_eq_directCarrySum59] at hpref
    rw [Nat.sub_mul]
    omega
  have hm2_rhs : ∀ (a d : ℕ → ℕ), 1 ≤ a 0 → 1 ≤ d 0 →
      directCarrySum59 q c 2 a d =
        2 ^ a 0 * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) * c := by
    intro a d ha0 hd0
    rw [← directCarryRec59_eq_directCarrySum59]
    simp only [directCarryRec59, sumPref59, mul_zero, zero_add]
    have h2split : 2 ^ (a 0 - 1 + d 0 + a 1) = 2 ^ a 0 * 2 ^ (a 1 + d 0 - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h2split]; ring
  refine ⟨hplus, hminus, ?_, ?_, ?_, ?_⟩
  · intro x a d hC
    have h := hplus (by omega : 1 ≤ 2) hC
    rw [hm2_rhs a d (hC.1 0 (by omega)).1 (hC.1 0 (by omega)).2.1] at h
    simpa [sumPref59] using h
  · intro x a d hC
    have h := hminus (by omega : 1 ≤ 2) hC
    rw [hm2_rhs a d (hC.1 0 (by omega)).1 (hC.1 0 (by omega)).2.1] at h
    simpa [sumPref59] using h
  · intro r A d x a dseq hC hbal
    have h := hplus (Nat.one_le_pow r 2 (by omega)) hC
    have hSa : sumPref59 a (2 ^ r) = 2 ^ r * A := by
      rw [sumPref59_congr (2 ^ r) (fun j hj => (hbal j hj).1), sumPref59_const]
    have hSS : sumPref59 (fun i => a i - 1 + dseq i) (2 ^ r) = 2 ^ r * (A - 1 + d) := by
      rw [sumPref59_congr (2 ^ r) (fun j hj => by rw [(hbal j hj).1, (hbal j hj).2]),
          sumPref59_const]
    have hsum : directCarrySum59 q c (2 ^ r) a dseq =
        directCarrySum59 q c (2 ^ r) (fun _ => A) (fun _ => d) := by
      rw [← directCarryRec59_eq_directCarrySum59, ← directCarryRec59_eq_directCarrySum59]
      have hrec : ∀ n ≤ 2 ^ r,
          directCarryRec59 q c a dseq n = directCarryRec59 q c (fun _ => A) (fun _ => d) n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hle
          simp only [directCarryRec59]
          rw [ih (by omega), (hbal n (by omega)).1, (hbal n (by omega)).2]
          congr 2
          rw [sumPref59_congr n (fun j hj => by rw [(hbal j (by omega)).1, (hbal j (by omega)).2])]
      exact hrec (2 ^ r) le_rfl
    rw [hSa, hSS, hsum, balanced_two_pow_r_directCarrySum_59] at h
    exact h
  · intro r A d x a dseq hC hbal
    have h := hminus (Nat.one_le_pow r 2 (by omega)) hC
    have hSa : sumPref59 a (2 ^ r) = 2 ^ r * A := by
      rw [sumPref59_congr (2 ^ r) (fun j hj => (hbal j hj).1), sumPref59_const]
    have hSS : sumPref59 (fun i => a i - 1 + dseq i) (2 ^ r) = 2 ^ r * (A - 1 + d) := by
      rw [sumPref59_congr (2 ^ r) (fun j hj => by rw [(hbal j hj).1, (hbal j hj).2]),
          sumPref59_const]
    have hsum : directCarrySum59 q c (2 ^ r) a dseq =
        directCarrySum59 q c (2 ^ r) (fun _ => A) (fun _ => d) := by
      rw [← directCarryRec59_eq_directCarrySum59, ← directCarryRec59_eq_directCarrySum59]
      have hrec : ∀ n ≤ 2 ^ r,
          directCarryRec59 q c a dseq n = directCarryRec59 q c (fun _ => A) (fun _ => d) n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hle
          simp only [directCarryRec59]
          rw [ih (by omega), (hbal n (by omega)).1, (hbal n (by omega)).2]
          congr 2
          rw [sumPref59_congr n (fun j hj => by rw [(hbal j (by omega)).1, (hbal j (by omega)).2])]
      exact hrec (2 ^ r) le_rfl
    rw [hSa, hSS, hsum, balanced_two_pow_r_directCarrySum_59] at h
    exact h

/-! ## §2. Complete `mod 24` Quadratic-Reciprocity `2`-Circuit `D`-Divisibility Classification -/

private theorem zmod_cast_dvd_zero_59 {p n : ℕ} (h : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr h

private theorem legendre_signs_mod24_59 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (quadraticChar (ZMod p) (-1) = if p % 4 = 1 then 1 else -1) ∧
    (quadraticChar (ZMod p) 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) ∧
    (quadraticChar (ZMod p) 3 =
      if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hpodd : p % 2 = 1 := by
    have := hp_prime.eq_two_or_odd
    omega
  have hp4_13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hneg1 : quadraticChar (ZMod p) (-1) = if p % 4 = 1 then 1 else -1 := by
    have hsq := ZMod.exists_sq_eq_neg_one_iff (p := p)
    have hne0 : (-1 : ZMod p) ≠ 0 := by
      intro h0
      have h20 : (2 : ZMod p) = 0 := by
        have h10 : (1 : ZMod p) = 0 := neg_eq_zero.mp h0
        calc (2 : ZMod p) = 1 + 1 := by ring
          _ = 0 + 0 := by rw [h10]
          _ = 0 := zero_add 0
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have := Nat.le_of_dvd (by decide) this; omega
    split_ifs with h1
    · have hisq : IsSquare (-1 : ZMod p) := hsq.mpr (by omega)
      exact (quadraticChar_one_iff_isSquare hne0).mpr hisq
    · have hnsq : ¬ IsSquare (-1 : ZMod p) := fun hs => (hsq.mp hs) (by omega)
      exact (quadraticChar_neg_one_iff_not_isSquare).mpr hnsq
  have h2 : quadraticChar (ZMod p) 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    have hsq := ZMod.exists_sq_eq_two_iff (p := p) hp2
    have hne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have := Nat.le_of_dvd (by decide) this; omega
    split_ifs with h17
    · exact (quadraticChar_one_iff_isSquare hne0).mpr (hsq.mpr h17)
    · exact (quadraticChar_neg_one_iff_not_isSquare).mpr (fun hs => h17 (hsq.mp hs))
  have h3 : quadraticChar (ZMod p) 3 = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hne0 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      have := Nat.le_of_dvd (by decide) this; omega
    have hp3_ne0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp_prime.eq_one_or_self_of_dvd 3 this with h | h <;> omega
    have hsq3_iff : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
      have hpmod : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
        rw [ZMod.natCast_mod]
      rw [hpmod]
      have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · rw [h1]; simp only [Nat.cast_one]
        exact ⟨fun _ => trivial, fun _ => ⟨1, by ring⟩⟩
      · rw [h2]; simp only [Nat.cast_ofNat]
        constructor
        · intro ⟨x, hx⟩
          have hv := congrArg ZMod.val hx
          rw [ZMod.val_mul] at hv
          change 2 = x.val * x.val % 3 at hv
          have h3 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by have := x.val_lt; omega
          rcases h3 with h | h | h <;> simp [h] at hv
        · omega
    have hisq3 : IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by simp]
      rcases hp4_13 with h41 | h43
      · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h41 (by decide : (3 : ℕ) ≠ 2), hsq3_iff]
        omega
      · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h43 (by decide) hp3, hsq3_iff]
        omega
    split_ifs with h111
    · exact (quadraticChar_one_iff_isSquare hne0).mpr (hisq3.mpr h111)
    · exact (quadraticChar_neg_one_iff_not_isSquare).mpr (fun hs => h111 (hisq3.mp hs))
  exact ⟨hneg1, h2, h3⟩

private theorem qr_two_circuit_factor_criterion_59 {p a d : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd : 1 ≤ d)
    (hdvd : p ∣ 3 ^ a + 2 ^ (a + d - 1)) :
    (p % 24 = 23 → False) ∧
    (p % 24 = 5 → d % 2 = 1) ∧
    (p % 24 = 19 → d % 2 = 0) ∧
    (p % 24 = 7 → a % 2 = 1) ∧
    (p % 24 = 17 → a % 2 = 0) ∧
    (p % 24 = 11 → a % 2 = d % 2) ∧
    (p % 24 = 13 → a % 2 = (d - 1) % 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsigns := legendre_signs_mod24_59 (p := p) hp5
  have hz : ((3 ^ a + 2 ^ (a + d - 1) : ℕ) : ZMod p) = 0 := zmod_cast_dvd_zero_59 hdvd
  have heq : ((3 : ZMod p) ^ a) = (-1 : ZMod p) * ((2 : ZMod p) ^ (a + d - 1)) := by
    push_cast at hz
    linear_combination hz
  have hchar := congrArg (quadraticChar (ZMod p)) heq
  rw [map_pow, map_mul, map_pow] at hchar
  have hpow_neg1 : ∀ n : ℕ, ((-1 : ℤ) ^ n) = if n % 2 = 0 then 1 else -1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, ih]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h23
    have s1 : quadraticChar (ZMod p) (-1) = -1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = 1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_pow, one_pow] at hchar; omega
  · intro h5
    have s1 : quadraticChar (ZMod p) (-1) = 1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = -1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_mul, hpow_neg1, hpow_neg1] at hchar
    split_ifs at hchar <;> omega
  · intro h19
    have s1 : quadraticChar (ZMod p) (-1) = -1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = -1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, hpow_neg1, hpow_neg1] at hchar
    split_ifs at hchar <;> omega
  · intro h7
    have s1 : quadraticChar (ZMod p) (-1) = -1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = -1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_pow, mul_one, hpow_neg1] at hchar
    split_ifs at hchar; omega
  · intro h17
    have s1 : quadraticChar (ZMod p) (-1) = 1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = -1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_pow, mul_one, hpow_neg1] at hchar
    split_ifs at hchar; omega
  · intro h11
    have s1 : quadraticChar (ZMod p) (-1) = -1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = 1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_pow, hpow_neg1] at hchar
    split_ifs at hchar <;> omega
  · intro h13
    have s1 : quadraticChar (ZMod p) (-1) = 1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = 1 := by rw [hsigns.2.2]; split_ifs <;> omega
    rw [s1, s2, s3, one_pow, one_mul, hpow_neg1] at hchar
    split_ifs at hchar; omega

private theorem swap_two_circuit_plus_59 {q c : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus59 q c 2 x a d) :
    HetWaveCircuitPlus59 q c 2 (fun j => x ((j + 1) % 2)) (fun j => a ((j + 1) % 2))
      (fun j => d ((j + 1) % 2)) := by
  rcases hC with ⟨hB, hW, hD⟩
  have hshift : ∀ j, ((j + 1) % 2 + 1) % 2 = j % 2 := by intro j; omega
  refine ⟨fun j _ => hB ((j + 1) % 2) (Nat.mod_lt _ (by omega)), ?_,
    fun j _ => hD ((j + 1) % 2) (Nat.mod_lt _ (by omega))⟩
  intro j hj
  have h := hW ((j + 1) % 2) (Nat.mod_lt _ (by omega))
  have h2 : ((j + 1) % 2 + 1) % 2 = ((j + 1) % 2 + 1) % 2 := rfl
  have hidx : ((j + 1) % 2 + 1) % 2 = j := by omega
  rw [hidx] at h
  have hidx2 : ((j + 1) % 2 + 1) % 2 = ((j + 1) % 2 + 1) % 2 := rfl
  simpa [hshift j, Nat.mod_eq_of_lt hj] using h

private theorem swap_two_circuit_minus_59 {q c : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus59 q c 2 x a d) :
    HetWaveCircuitMinus59 q c 2 (fun j => x ((j + 1) % 2)) (fun j => a ((j + 1) % 2))
      (fun j => d ((j + 1) % 2)) := by
  rcases hC with ⟨hB, hW, hD⟩
  have hshift : ∀ j, ((j + 1) % 2 + 1) % 2 = j % 2 := by intro j; omega
  refine ⟨fun j _ => hB ((j + 1) % 2) (Nat.mod_lt _ (by omega)), ?_,
    fun j _ => hD ((j + 1) % 2) (Nat.mod_lt _ (by omega))⟩
  intro j hj
  have h := hW ((j + 1) % 2) (Nat.mod_lt _ (by omega))
  have hidx : ((j + 1) % 2 + 1) % 2 = j := by omega
  rw [hidx] at h
  simpa [hshift j, Nat.mod_eq_of_lt hj] using h

private theorem thirteen_nineteen_kill_d2_59 :
    (∀ a, ¬ (13 ∣ 3 ^ a + 2 ^ (a + 1))) ∧ (∀ a, ¬ (19 ∣ 3 ^ a + 2 ^ (a + 1))) := by
  have h13 : ∀ a, (3 ^ a + 2 ^ (a + 1)) % 13 ≠ 0 := by
    have hper : ∀ k, (3 ^ (k + 12)) % 13 = 3 ^ k % 13 ∧ (2 ^ (k + 12)) % 13 = 2 ^ k % 13 := by
      intro k
      constructor
      · rw [pow_add, Nat.mul_mod, show 3 ^ 12 % 13 = 1 by decide]; simp
      · rw [pow_add, Nat.mul_mod, show 2 ^ 12 % 13 = 1 by decide]; simp
    have hbase : ∀ r < 12, (3 ^ r + 2 ^ (r + 1)) % 13 ≠ 0 := by decide
    intro a
    have hred : ∀ q r, (3 ^ (12 * q + r) + 2 ^ (12 * q + r + 1)) % 13 =
        (3 ^ r + 2 ^ (r + 1)) % 13 := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.add_mod,
            show 12 * (q + 1) + r + 1 = (12 * q + r + 1) + 12 by omega, (hper _).2,
            show 12 * (q + 1) + r = (12 * q + r) + 12 by omega, (hper _).1,
            ← Nat.add_mod]
        exact ih
    have hdiv := hred (a / 12) (a % 12)
    rw [show 12 * (a / 12) + a % 12 = a by omega] at hdiv
    rw [hdiv]
    exact hbase (a % 12) (Nat.mod_lt a (by decide))
  have h19 : ∀ a, (3 ^ a + 2 ^ (a + 1)) % 19 ≠ 0 := by
    have hper : ∀ k, (3 ^ (k + 18)) % 19 = 3 ^ k % 19 ∧ (2 ^ (k + 18)) % 19 = 2 ^ k % 19 := by
      intro k
      constructor
      · rw [pow_add, Nat.mul_mod, show 3 ^ 18 % 19 = 1 by decide]; simp
      · rw [pow_add, Nat.mul_mod, show 2 ^ 18 % 19 = 1 by decide]; simp
    have hbase : ∀ r < 18, (3 ^ r + 2 ^ (r + 1)) % 19 ≠ 0 := by decide
    intro a
    have hred : ∀ q r, (3 ^ (18 * q + r) + 2 ^ (18 * q + r + 1)) % 19 =
        (3 ^ r + 2 ^ (r + 1)) % 19 := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.add_mod,
            show 18 * (q + 1) + r + 1 = (18 * q + r + 1) + 18 by omega, (hper _).2,
            show 18 * (q + 1) + r = (18 * q + r) + 18 by omega, (hper _).1,
            ← Nat.add_mod]
        exact ih
    have hdiv := hred (a / 18) (a % 18)
    rw [show 18 * (a / 18) + a % 18 = a by omega] at hdiv
    rw [hdiv]
    exact hbase (a % 18) (Nat.mod_lt a (by decide))
  exact ⟨fun a hdvd => h13 a (Nat.mod_eq_zero_of_dvd hdvd),
    fun a hdvd => h19 a (Nat.mod_eq_zero_of_dvd hdvd)⟩

private theorem prime_dvd_two_circuit_both_factors_59 {p d : ℕ} {x a dseq : ℕ → ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd0 : dseq 0 = d) (hd1 : dseq 1 = d)
    (hnot_d : ¬ (p ∣ 2 ^ (d - 1) - 1))
    (hC : (HetWaveCircuitPlus59 3 1 2 x a dseq ∧
            p ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
          (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
            p ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1))))) :
    p ∣ 3 ^ a 1 + 2 ^ (a 1 + d - 1) ∧ p ∣ 3 ^ a 0 + 2 ^ (a 0 + d - 1) := by
  have hextract : ∀ {a0 a1 : ℕ},
      p ∣ 2 ^ a0 * (2 ^ (d - 1) - 1) * (3 ^ a1 + 2 ^ (a1 + d - 1)) →
      p ∣ 3 ^ a1 + 2 ^ (a1 + d - 1) := by
    intro a0 a1 hdvd
    have hnot2 : ¬ (p ∣ 2 ^ a0) := fun h => by
      have := hp.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by decide) this; omega
    rcases hp.dvd_mul.mp hdvd with hleft | hright
    · rcases hp.dvd_mul.mp hleft with h2 | hd'
      · exact False.elim (hnot2 h2)
      · exact False.elim (hnot_d hd')
    · exact hright
  rcases hC with ⟨hCp, hDp⟩ | ⟨hCm, hDm⟩
  · have h0 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
      (by omega)).2.2.1 hCp
    have h1 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
      (by omega)).2.2.1 (swap_two_circuit_plus_59 hCp)
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, hd0, hd1] at h0 h1
    have hf0 : 2 ^ a 0 * (3 ^ a 1 * (2 ^ (d - 1) - 1) + 2 ^ (a 1 + d - 1) * (2 ^ (d - 1) - 1)) =
        2 ^ a 0 * (2 ^ (d - 1) - 1) * (3 ^ a 1 + 2 ^ (a 1 + d - 1)) := by ring
    have hf1 : 2 ^ a 1 * (3 ^ a 0 * (2 ^ (d - 1) - 1) + 2 ^ (a 0 + d - 1) * (2 ^ (d - 1) - 1)) =
        2 ^ a 1 * (2 ^ (d - 1) - 1) * (3 ^ a 0 + 2 ^ (a 0 + d - 1)) := by ring
    rw [hd0, hd1] at hDp
    have hdvd0 : p ∣ 2 ^ a 0 * (2 ^ (d - 1) - 1) * (3 ^ a 1 + 2 ^ (a 1 + d - 1)) := by
      rw [← hf0, ← h0]; exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
    have hdvd1 : p ∣ 2 ^ a 1 * (2 ^ (d - 1) - 1) * (3 ^ a 0 + 2 ^ (a 0 + d - 1)) := by
      rw [← hf1, ← h1]
      have hcomm : 2 ^ (a 1 - 1 + d + (a 0 - 1 + d)) - 3 ^ (a 1 + a 0) =
          2 ^ (a 0 - 1 + d + (a 1 - 1 + d)) - 3 ^ (a 0 + a 1) := by
        rw [add_comm (a 1 - 1 + d), add_comm (a 1) (a 0)]
      rw [hcomm]
      exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
    exact ⟨hextract hdvd0, hextract hdvd1⟩
  · have h0 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
      (by omega)).2.2.2.1 hCm
    have h1 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
      (by omega)).2.2.2.1 (swap_two_circuit_minus_59 hCm)
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, hd0, hd1] at h0 h1
    have hf0 : 2 ^ a 0 * (3 ^ a 1 * (2 ^ (d - 1) - 1) + 2 ^ (a 1 + d - 1) * (2 ^ (d - 1) - 1)) =
        2 ^ a 0 * (2 ^ (d - 1) - 1) * (3 ^ a 1 + 2 ^ (a 1 + d - 1)) := by ring
    have hf1 : 2 ^ a 1 * (3 ^ a 0 * (2 ^ (d - 1) - 1) + 2 ^ (a 0 + d - 1) * (2 ^ (d - 1) - 1)) =
        2 ^ a 1 * (2 ^ (d - 1) - 1) * (3 ^ a 0 + 2 ^ (a 0 + d - 1)) := by ring
    rw [hd0, hd1] at hDm
    have hdvd0 : p ∣ 2 ^ a 0 * (2 ^ (d - 1) - 1) * (3 ^ a 1 + 2 ^ (a 1 + d - 1)) := by
      rw [← hf0, ← h0]; exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
    have hdvd1 : p ∣ 2 ^ a 1 * (2 ^ (d - 1) - 1) * (3 ^ a 0 + 2 ^ (a 0 + d - 1)) := by
      rw [← hf1, ← h1]
      have hcomm : 3 ^ (a 1 + a 0) - 2 ^ (a 1 - 1 + d + (a 0 - 1 + d)) =
          3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d + (a 1 - 1 + d)) := by
        rw [add_comm (a 1 - 1 + d), add_comm (a 1) (a 0)]
      rw [hcomm]
      exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
    exact ⟨hextract hdvd0, hextract hdvd1⟩

/-- **Public Theorem 2 (`[MR2A]` + `[MS2A]` Complete `mod 24` Quadratic-Reciprocity `2`-Circuit
`D`-Divisibility Classification, Double-Prime Annihilations, Unbalanced `p ≡ 23 (mod 24)` QR Kill,
& Exact `p = 13, 19` `d = 2` Unconditional Kills — BOTH `3x + 1` & `3x - 1`, ZERO Size Bound!)**:
1. **Complete `7`-Class `mod 24` Table**: For EVERY prime `p ≥ 5` and EVERY balanced-descent
   `2`-circuit (`d 0 = d 1 = d ≥ 2`, `p ∣ D`, `¬ (p ∣ 2 ^ (d - 1) - 1)`, BOTH `3x + 1` & `3x - 1`):
   - `p % 24 = 23 ⇒ False` (forces `p ∣ 2 ^ (d - 1) - 1` unconditionally!),
   - `p % 24 = 5 ⇒ d % 2 = 1` (kills ALL even `d ≥ 2`, starting at `p = 5`!),
   - `p % 24 = 19 ⇒ d % 2 = 0` (kills ALL odd `d ≥ 3`, starting at `p = 19`!),
   - `p % 24 = 7 ⇒ a 0 % 2 = 1 ∧ a 1 % 2 = 1`,
   - `p % 24 = 17 ⇒ a 0 % 2 = 0 ∧ a 1 % 2 = 0`,
   - `p % 24 = 11 ⇒ a 0 % 2 = d % 2 ∧ a 1 % 2 = d % 2`,
   - `p % 24 = 13 ⇒ a 0 % 2 = (d - 1) % 2 ∧ a 1 % 2 = (d - 1) % 2`;
2. **Instant Double-Prime Annihilations**: `p_5 · p_19 ∣ D`, `p_7 · p_17 ∣ D`, `p_11 · p_13 ∣ D`
   (whenever `p, p' ∤ 2 ^ (d - 1) - 1`) are ALL `100%` IMPOSSIBLE;
3. **Unbalanced `(d 0, d 1)` `p ≡ 23 (mod 24)` QR Kill**: if `p % 24 = 23` and `p ∣ D` with
   `¬ (p ∣ 2 ^ (d 0 - 1) - 1)`, then `quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1) * (2 ^ (d 1 - 1) - 1) : ℕ)) = -1`
   (killing ALL `(d 0, d 1)` with Legendre product `+1`, e.g. `d 0 = 2, d 1 = 3` at `p = 23`!);
4. **Exact `p = 13` & `p = 19` `d 0 = d 1 = 2` Unconditional Kills (`∀ a 0, a 1 ≥ 1`)**! -/
theorem complete_mod_twenty_four_qr_two_circuit_D_divisibility_classification :
    (∀ {p d : ℕ} {x a dseq : ℕ → ℕ}, Nat.Prime p → 5 ≤ p → 2 ≤ d →
      dseq 0 = d → dseq 1 = d → ¬ (p ∣ 2 ^ (d - 1) - 1) →
      ((HetWaveCircuitPlus59 3 1 2 x a dseq ∧
          p ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
       (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
          p ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1))))) →
      (p % 24 = 23 → False) ∧
      (p % 24 = 5 → d % 2 = 1) ∧
      (p % 24 = 19 → d % 2 = 0) ∧
      (p % 24 = 7 → a 0 % 2 = 1 ∧ a 1 % 2 = 1) ∧
      (p % 24 = 17 → a 0 % 2 = 0 ∧ a 1 % 2 = 0) ∧
      (p % 24 = 11 → a 0 % 2 = d % 2 ∧ a 1 % 2 = d % 2) ∧
      (p % 24 = 13 → a 0 % 2 = (d - 1) % 2 ∧ a 1 % 2 = (d - 1) % 2)) ∧
    (∀ {p p' d : ℕ} {x a dseq : ℕ → ℕ}, Nat.Prime p → Nat.Prime p' → 5 ≤ p → 5 ≤ p' → 2 ≤ d →
      dseq 0 = d → dseq 1 = d →
      ¬ (p ∣ 2 ^ (d - 1) - 1) → ¬ (p' ∣ 2 ^ (d - 1) - 1) →
      ((p % 24 = 5 ∧ p' % 24 = 19) ∨ (p % 24 = 7 ∧ p' % 24 = 17) ∨
       (p % 24 = 11 ∧ p' % 24 = 13)) →
      ((HetWaveCircuitPlus59 3 1 2 x a dseq ∧
          p * p' ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
       (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
          p * p' ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1))))) →
      False) ∧
    (∀ {p : ℕ} [Fact p.Prime] {x a d : ℕ → ℕ}, p % 24 = 23 →
      ¬ (p ∣ 2 ^ (d 0 - 1) - 1) →
      ((HetWaveCircuitPlus59 3 1 2 x a d ∧
          p ∣ (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - 3 ^ (a 0 + a 1))) ∨
       (HetWaveCircuitMinus59 3 1 2 x a d ∧
          p ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))))) →
      quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1) * (2 ^ (d 1 - 1) - 1) : ℕ) : ZMod p) = -1) ∧
    (∀ {x a d : ℕ → ℕ}, d 0 = 2 → d 1 = 2 →
      ((HetWaveCircuitPlus59 3 1 2 x a d ∧
          (13 ∣ (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - 3 ^ (a 0 + a 1)) ∨
           19 ∣ (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - 3 ^ (a 0 + a 1)))) ∨
       (HetWaveCircuitMinus59 3 1 2 x a d ∧
          (13 ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) ∨
           19 ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)))))) →
      False) := by
  have htable : ∀ {p d : ℕ} {x a dseq : ℕ → ℕ}, Nat.Prime p → 5 ≤ p → 2 ≤ d →
      dseq 0 = d → dseq 1 = d → ¬ (p ∣ 2 ^ (d - 1) - 1) →
      ((HetWaveCircuitPlus59 3 1 2 x a dseq ∧
          p ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
       (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
          p ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1))))) →
      (p % 24 = 23 → False) ∧
      (p % 24 = 5 → d % 2 = 1) ∧
      (p % 24 = 19 → d % 2 = 0) ∧
      (p % 24 = 7 → a 0 % 2 = 1 ∧ a 1 % 2 = 1) ∧
      (p % 24 = 17 → a 0 % 2 = 0 ∧ a 1 % 2 = 0) ∧
      (p % 24 = 11 → a 0 % 2 = d % 2 ∧ a 1 % 2 = d % 2) ∧
      (p % 24 = 13 → a 0 % 2 = (d - 1) % 2 ∧ a 1 % 2 = (d - 1) % 2) := by
    intro p d x a dseq hp hp5 hd hd0 hd1 hnot hC
    have ⟨hf1, hf0⟩ := prime_dvd_two_circuit_both_factors_59 hp hp5 hd0 hd1 hnot hC
    have c1 := qr_two_circuit_factor_criterion_59 hp hp5 (by omega) hf1
    have c0 := qr_two_circuit_factor_criterion_59 hp hp5 (by omega) hf0
    exact ⟨c1.1, c1.2.1, c1.2.2.1,
      fun h => ⟨c0.2.2.2.1 h, c1.2.2.2.1 h⟩,
      fun h => ⟨c0.2.2.2.2.1 h, c1.2.2.2.2.1 h⟩,
      fun h => ⟨c0.2.2.2.2.2.1 h, c1.2.2.2.2.2.1 h⟩,
      fun h => ⟨c0.2.2.2.2.2.2 h, c1.2.2.2.2.2.2 h⟩⟩
  refine ⟨htable, ?_, ?_, ?_⟩
  · -- Double-prime annihilations
    intro p p' d x a dseq hp hp' hp5 hp'5 hd hd0 hd1 hnot hnot' hpair hC
    have hCp : (HetWaveCircuitPlus59 3 1 2 x a dseq ∧
          p ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
        (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
          p ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)))) := by
      rcases hC with ⟨hc, hdvd⟩ | ⟨hc, hdvd⟩
      · exact Or.inl ⟨hc, Nat.dvd_trans (Nat.dvd_mul_right p p') hdvd⟩
      · exact Or.inr ⟨hc, Nat.dvd_trans (Nat.dvd_mul_right p p') hdvd⟩
    have hCp' : (HetWaveCircuitPlus59 3 1 2 x a dseq ∧
          p' ∣ (2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)) - 3 ^ (a 0 + a 1))) ∨
        (HetWaveCircuitMinus59 3 1 2 x a dseq ∧
          p' ∣ (3 ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + dseq 0 + (a 1 - 1 + dseq 1)))) := by
      rcases hC with ⟨hc, hdvd⟩ | ⟨hc, hdvd⟩
      · exact Or.inl ⟨hc, Nat.dvd_trans (Nat.dvd_mul_left p' p) hdvd⟩
      · exact Or.inr ⟨hc, Nat.dvd_trans (Nat.dvd_mul_left p' p) hdvd⟩
    have tp := htable hp hp5 hd hd0 hd1 hnot hCp
    have tp' := htable hp' hp'5 hd hd0 hd1 hnot' hCp'
    rcases hpair with ⟨h5, h19⟩ | ⟨h7, h17⟩ | ⟨h11, h13⟩
    · have := tp.2.1 h5; have := tp'.2.2.1 h19; omega
    · have := (tp.2.2.2.1 h7).1; have := (tp'.2.2.2.2.1 h17).1; omega
    · have := (tp.2.2.2.2.2.1 h11).1; have := (tp'.2.2.2.2.2.2 h13).1; omega
  · -- Unbalanced (d 0, d 1) p == 23 (mod 24) QR kill
    intro p _ x a d hp23 hnot0 hC
    have hp : Nat.Prime p := Fact.out
    have hp5 : 5 ≤ p := by omega
    have hsigns := legendre_signs_mod24_59 (p := p) hp5
    have s1 : quadraticChar (ZMod p) (-1) = -1 := by rw [hsigns.1]; split_ifs <;> omega
    have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [hsigns.2.1]; split_ifs <;> omega
    have s3 : quadraticChar (ZMod p) 3 = 1 := by rw [hsigns.2.2]; split_ifs <;> omega
    have hdvd_sum : p ∣ 3 ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1) := by
      have hnot2 : ¬ (p ∣ 2 ^ a 0) := fun h => by
        have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
      rcases hC with ⟨hCp, hDp⟩ | ⟨hCm, hDm⟩
      · have h0 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
          (by omega)).2.2.1 hCp
        simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at h0
        have hmul : p ∣ 2 ^ a 0 * (3 ^ a 1 * (2 ^ (d 0 - 1) - 1) +
            2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) := by
          rw [← h0]; exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
        exact (hp.dvd_mul.mp hmul).resolve_left hnot2
      · have h0 := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
          (by omega)).2.2.2.1 hCm
        simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at h0
        have hmul : p ∣ 2 ^ a 0 * (3 ^ a 1 * (2 ^ (d 0 - 1) - 1) +
            2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)) := by
          rw [← h0]; exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
        exact (hp.dvd_mul.mp hmul).resolve_left hnot2
    have hz := zmod_cast_dvd_zero_59 hdvd_sum
    have heq : ((3 : ZMod p) ^ a 1) * (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p)) =
        (-1 : ZMod p) * ((2 : ZMod p) ^ (a 1 + d 0 - 1)) * (((2 ^ (d 1 - 1) - 1 : ℕ) : ZMod p)) := by
      push_cast at hz
      linear_combination hz
    have hchar := congrArg (quadraticChar (ZMod p)) heq
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, s1, s2, s3, one_pow, one_pow,
        one_mul, mul_one] at hchar
    have hne0 : (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p)) ≠ 0 := by
      intro h0; exact hnot0 ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    have hsq1 : (quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p))) ^ 2 = 1 :=
      quadraticChar_sq_one hne0
    push_cast
    rw [map_mul]
    have hmul_c : quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p)) *
        quadraticChar (ZMod p) (((2 ^ (d 1 - 1) - 1 : ℕ) : ZMod p)) =
        -(quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p)) ^ 2) := by
      have : quadraticChar (ZMod p) (((2 ^ (d 1 - 1) - 1 : ℕ) : ZMod p)) =
          -quadraticChar (ZMod p) (((2 ^ (d 0 - 1) - 1 : ℕ) : ZMod p)) := by omega
      rw [this]; ring
    rw [hmul_c, hsq1]
  · -- Exact p = 13 & p = 19 d = 2 unconditional kills
    intro x a d hd0 hd1 hC
    have h1319 := thirteen_nineteen_kill_d2_59
    have hp13 : Nat.Prime 13 := by decide
    have hp19 : Nat.Prime 19 := by decide
    rcases hC with ⟨hCp, h13 | h19⟩ | ⟨hCm, h13 | h19⟩
    · have hf := (prime_dvd_two_circuit_both_factors_59 hp13 (by omega) hd0 hd1 (by decide)
        (Or.inl ⟨hCp, h13⟩)).1
      exact h1319.1 (a 1) (by simpa using hf)
    · have hf := (prime_dvd_two_circuit_both_factors_59 hp19 (by omega) hd0 hd1 (by decide)
        (Or.inl ⟨hCp, h19⟩)).1
      exact h1319.2 (a 1) (by simpa using hf)
    · have hf := (prime_dvd_two_circuit_both_factors_59 hp13 (by omega) hd0 hd1 (by decide)
        (Or.inr ⟨hCm, h13⟩)).1
      exact h1319.1 (a 1) (by simpa using hf)
    · have hf := (prime_dvd_two_circuit_both_factors_59 hp19 (by omega) hd0 hd1 (by decide)
        (Or.inr ⟨hCm, h19⟩)).1
      exact h1319.2 (a 1) (by simpa using hf)

/-! ## §3. Infinite `p ≡ 23 (mod 24)` Balanced `2^r`-Wave (`m = 2, 4, 8, ...`) `D`-Divisibility Theorem -/

/-- **Public Theorem 3 (Infinite `p ≡ 23 (mod 24)` Balanced `2 ^ r`-Wave `D`-Divisibility
Annihilation Theorem — `∀ r ≥ 1` TO INFINITY, `m = 2, 4, 8, 16, ...`, BOTH `3x + 1` & `3x - 1`)**:
For EVERY `r ≥ 1`, EVERY prime `p ≡ 23 (mod 24)`, and EVERY balanced `2 ^ r`-wave circuit
(`∀ j < 2 ^ r, a j = A ∧ dseq j = d`, ZERO size bound!):
**`p ∣ D ⇒ p ∣ 2 ^ (d - 1) - 1`**!
(Proof: `p ∤ (3 ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)` for EVERY `i < r` — `i = 0` by
`p % 24 = 23` QR, and `i ≥ 1` by `p % 4 = 3` sum-of-two-squares `ZMod.mod_four_ne_three_of_sq_eq_neg_sq`!) -/
theorem infinite_p_mod24_eq23_balanced_two_pow_r_wave_D_divisibility_annihilation
    {p r A d : ℕ} {x a dseq : ℕ → ℕ}
    (hp : Nat.Prime p) (hp23 : p % 24 = 23) (hA : 1 ≤ A) (hd : 1 ≤ d)
    (hbal : ∀ j < 2 ^ r, a j = A ∧ dseq j = d)
    (hC : (HetWaveCircuitPlus59 3 1 (2 ^ r) x a dseq ∧
            p ∣ (2 ^ (2 ^ r * (A - 1 + d)) - 3 ^ (2 ^ r * A))) ∨
          (HetWaveCircuitMinus59 3 1 (2 ^ r) x a dseq ∧
            p ∣ (3 ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))))) :
    p ∣ 2 ^ (d - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hnot_factor : ∀ i, ¬ (p ∣ (3 ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) := by
    intro i hdvd
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, pow_one] at hdvd
      rw [show A - 1 + d = A + d - 1 by omega] at hdvd
      exact (qr_two_circuit_factor_criterion_59 hp hp5 hd hdvd).1 hp23
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2split : 2 ^ (i' + 1) = 2 ^ i' * 2 := by rw [pow_succ]
      rw [h2split, pow_mul, pow_mul] at hdvd
      have hz := zmod_cast_dvd_zero_59 hdvd
      push_cast at hz
      have hsq : (((3 ^ A) ^ (2 ^ i') : ℕ) : ZMod p) ^ 2 =
          -((((2 ^ (A - 1 + d)) ^ (2 ^ i') : ℕ) : ZMod p) ^ 2) := by
        push_cast; linear_combination hz
      have hne0 : (((3 ^ A) ^ (2 ^ i') : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd3 : p ∣ 3 ^ (A * 2 ^ i') := by
          rw [pow_mul]; exact (ZMod.natCast_eq_zero_iff _ p).mp h0
        have := hp.dvd_of_dvd_pow hd3
        have := Nat.le_of_dvd (by decide) this; omega
      have hne3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq hne0 hsq
      omega
  have hnot_prod : ∀ k, ¬ (p ∣ prodPref59 (fun i => (3 ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) k) := by
    intro k
    induction k with
    | zero =>
      simp only [prodPref59]
      intro hdvd
      have := Nat.le_of_dvd (by decide) hdvd; omega
    | succ k' ih =>
      simp only [prodPref59]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hleft | hright
      · exact ih hleft
      · exact hnot_factor k' hright
  have hnot2 : ¬ (p ∣ 2 ^ A) := fun h => by
    have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
  have hdvd_full : p ∣ 2 ^ A * (2 ^ (d - 1) - 1) *
      prodPref59 (fun i => (3 ^ A) ^ (2 ^ i) + (2 ^ (A - 1 + d)) ^ (2 ^ i)) r := by
    rcases hC with ⟨hCp, hDp⟩ | ⟨hCm, hDm⟩
    · have hEq := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
        (by omega)).2.2.2.2.1 hCp hbal
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hEq
      rw [← hEq]; exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
    · have hEq := (exact_all_m_closed_form_D_identity_plus_and_minus (q := 3) (c := 1)
        (by omega)).2.2.2.2.2 hCm hbal
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hEq
      rw [← hEq]; exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
  rcases hp.dvd_mul.mp hdvd_full with hleft | hright
  · exact (hp.dvd_mul.mp hleft).resolve_left hnot2
  · exact False.elim (hnot_prod r hright)

/-! ## §4. Universal `1`-Line All-`2^t` Valley-Peak Congruence Law (`[MQ2B]`: `mod 16/32/64/512` Atlas) -/

private theorem wave_peak_to_circuit_plus_59 {q c m : ℕ} {x y a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hP : HetWavePeakPlus59 q c m x y a d) :
    HetWaveCircuitPlus59 q c m x a d := by
  rcases hP with ⟨hB, hAsc, hDesc, hDiv⟩
  refine ⟨fun j hj => by rcases hB j hj with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩,
    ?_, hDiv⟩
  intro j hj
  rcases hB j hj with ⟨ha, _, _, _, _, _⟩
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_59 (by omega) (a j)
  have h2s : 2 ^ a j = 2 ^ (a j - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have hqs : q ^ a j = q * q ^ (a j - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha]
  have h1 := hAsc j hj
  have h2 := hDesc j hj
  have h3 : 2 ^ (a j - 1 + d j) = 2 ^ (a j - 1) * 2 ^ d j := by rw [pow_add]
  zify [h2q, (show 2 ≤ q by omega)]
  have h1z : (2 ^ (a j - 1) : ℤ) * ((q - 2 : ℤ) * (y j : ℤ) + c) =
      (q ^ (a j - 1) : ℤ) * ((q - 2 : ℤ) * (x j : ℤ) + c) := by
    have : (2 ^ (a j - 1) : ℤ) * ((((q - 2 : ℕ) : ℤ) * (y j : ℤ)) + c) =
        (q ^ (a j - 1) : ℤ) * ((((q - 2 : ℕ) : ℤ) * (x j : ℤ)) + c) := by
      exact_mod_cast h1
    rwa [Nat.cast_sub (by omega : 2 ≤ q)] at this
  have h2z : (2 ^ d j : ℤ) * (x ((j + 1) % m) : ℤ) = (q : ℤ) * (y j : ℤ) + c := by
    exact_mod_cast h2
  have h2sz : (2 ^ a j : ℤ) = (2 ^ (a j - 1) : ℤ) * 2 := by exact_mod_cast h2s
  have hqsz : (q ^ a j : ℤ) = (q : ℤ) * (q ^ (a j - 1) : ℤ) := by exact_mod_cast hqs
  have h3z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ (a j - 1) : ℤ) * (2 ^ d j : ℤ) := by
    exact_mod_cast h3
  rw [h3z, h2sz, hqsz]
  calc (2 ^ (a j - 1) : ℤ) * 2 ^ d j * ((q - 2) * x ((j + 1) % m))
      = (2 ^ (a j - 1) : ℤ) * (q - 2) * (2 ^ d j * x ((j + 1) % m)) := by ring
    _ = (2 ^ (a j - 1) : ℤ) * (q - 2) * (q * y j + c) := by rw [h2z]
    _ = q * ((2 ^ (a j - 1) : ℤ) * ((q - 2) * y j + c)) - (2 ^ (a j - 1) : ℤ) * 2 * c := by ring
    _ = q * ((q ^ (a j - 1) : ℤ) * ((q - 2) * x j + c)) - (2 ^ (a j - 1) : ℤ) * 2 * c := by
        rw [h1z]
    _ = q * q ^ (a j - 1) * ((q - 2) * x j) + (q * q ^ (a j - 1) - 2 ^ (a j - 1) * 2) * c := by
        ring

private theorem odd_carry_quotient_plus_59 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus59 q c m x a d) {j : ℕ} (hj : j < m) (hd2 : 2 ≤ d j) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hcons := one_line_conservation_plus_59 hq hC hj
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
  have hdiv' := Nat.mul_div_cancel' (hC.2.2 _ hj')
  set tj := ((q - 2) * x j + c) / 2 ^ a j
  set tj' := ((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)
  have ha' : 1 ≤ a ((j + 1) % m) := (hC.1 _ hj').1
  have ha : 1 ≤ a j := (hC.1 j hj).1
  have hpowL : 2 ^ (a j - 1 + d j) * 2 ^ a ((j + 1) % m) =
      2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hauto_mul : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * tj') =
      2 ^ a j * (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) := by
    calc 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * tj')
        = (2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1)) * tj' := by ring
      _ = 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * tj') := by rw [← hpowL]; ring
      _ = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) := by rw [hdiv']
      _ = q ^ a j * (2 ^ a j * tj) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
          rw [hcons, ← hdiv]
      _ = 2 ^ a j * (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) := by ring
  have hauto : 2 ^ (a ((j + 1) % m) + d j - 1) * tj' =
      q ^ a j * tj + (2 ^ (d j - 1) - 1) * c :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hauto_mul
  have hLeven : (2 ^ (a ((j + 1) % m) + d j - 1) * tj') % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_mod_two_59 (by omega)]; simp
  have h2d_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_59 (by omega)
  have h2d_ge2 : 2 ≤ 2 ^ (d j - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hterm_odd : ((2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
    rw [Nat.mul_mod, show (2 ^ (d j - 1) - 1) % 2 = 1 by omega, hcodd]
  have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_59 hqodd (a j)
  have hR0 : (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by rw [← hauto]; exact hLeven
  have hqtm : (q ^ a j * tj) % 2 = tj % 2 := by rw [Nat.mul_mod, hqa_odd]; simp
  rw [Nat.add_mod, hqtm, hterm_odd] at hR0
  omega

/-- **Public Theorem 4 (`[MQ2B]` Universal `1`-Line All-`2^t` Valley-Peak Congruence Law &
Sharp `mod 16 / 32 / 64 / 512` Peak Congruence Atlas)**:
1. **Universal All-Odd-`q`, All-Odd-`c` Exact `2`-Adic Peak-to-Next-Valley Law**:
   In ANY `HetWavePeakPlus59 q c m x y a d` (`q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`), at every wave `j < m`
   with `j' = (j + 1) % m` and `2 ≤ d j'`:
   - `(q - 2) * (q * y j + c) + 2 ^ d j * c = 2 ^ (d j + a j') * t j'` with `t j' % 2 = 1`,
   - Exact `2`-adic valuation: `2 ^ (d j + a j') ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c` AND
     `¬ (2 ^ (d j + a j' + 1) ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c)`;
2. **Exact `3x + 1` Sharp `mod 16 / 32 / 64 / 512` Peak Congruence Atlas (`∀ j < m`, `2 ≤ d j'`)**:
   - `2 ^ (d j + a j') ∣ 3 * y j + 1 + 2 ^ d j ∧ ¬ (2 ^ (d j + a j' + 1) ∣ 3 * y j + 1 + 2 ^ d j)`,
   - `(d j = 2 ∧ a j' = 1) → y j % 16 = 1`,
   - `(d j = 2 ∧ a j' = 2) → y j % 32 = 25`,
   - `(d j = 2 ∧ a j' = 3) → y j % 64 = 9`,
   - `(d j = 2 ∧ 4 ≤ a j') → y j % 64 = 41`,
   - `(d j = 3 ∧ a j' = 2) → y j % 64 = 29`,
   - `(d j = 4 ∧ a j' = 4) → y j % 512 = 421`,
   - **Pure `mod 16` Peak Lock (`2 ≤ d j`)**: **`y j % 16 = 1 → d j = 2 ∧ a j' = 1`**! -/
theorem universal_one_line_all_two_pow_t_valley_peak_congruence_law :
    (∀ {q c m : ℕ} {x y a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWavePeakPlus59 q c m x y a d →
      ∀ j < m,
        let j' := (j + 1) % m
        2 ≤ d j' →
        (q - 2) * (q * y j + c) + 2 ^ d j * c =
          2 ^ (d j + a j') * (((q - 2) * x j' + c) / 2 ^ a j') ∧
        2 ^ (d j + a j') ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c ∧
        ¬ (2 ^ (d j + a j' + 1) ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c)) ∧
    (∀ {m : ℕ} {x y a d : ℕ → ℕ}, 1 ≤ m → HetWavePeakPlus59 3 1 m x y a d →
      ∀ j < m,
        let j' := (j + 1) % m
        2 ≤ d j' →
        (2 ^ (d j + a j') ∣ 3 * y j + 1 + 2 ^ d j ∧
         ¬ (2 ^ (d j + a j' + 1) ∣ 3 * y j + 1 + 2 ^ d j)) ∧
        (d j = 2 → a j' = 1 → y j % 16 = 1) ∧
        (d j = 2 → a j' = 2 → y j % 32 = 25) ∧
        (d j = 2 → a j' = 3 → y j % 64 = 9) ∧
        (d j = 2 → 4 ≤ a j' → y j % 64 = 41) ∧
        (d j = 3 → a j' = 2 → y j % 64 = 29) ∧
        (d j = 4 → a j' = 4 → y j % 512 = 421) ∧
        (2 ≤ d j → y j % 16 = 1 → d j = 2 ∧ a j' = 1)) := by
  have hgen : ∀ {q c m : ℕ} {x y a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWavePeakPlus59 q c m x y a d →
      ∀ j < m,
        let j' := (j + 1) % m
        2 ≤ d j' →
        (q - 2) * (q * y j + c) + 2 ^ d j * c =
          2 ^ (d j + a j') * (((q - 2) * x j' + c) / 2 ^ a j') ∧
        2 ^ (d j + a j') ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c ∧
        ¬ (2 ^ (d j + a j' + 1) ∣ (q - 2) * (q * y j + c) + 2 ^ d j * c) := by
    intro q c m x y a d hq hqodd hcodd hm hP j hj
    dsimp only
    intro hd2'
    set j' := (j + 1) % m
    have hj' : j' < m := Nat.mod_lt _ (by omega)
    have hC := wave_peak_to_circuit_plus_59 hq hP
    have htodd := odd_carry_quotient_plus_59 hq hqodd hcodd hm hC hj' hd2'
    have hdiv' := Nat.mul_div_cancel' (hC.2.2 j' hj')
    set tj' := ((q - 2) * x j' + c) / 2 ^ a j'
    have hdesc := hP.2.2.1 j hj
    have hEq : (q - 2) * (q * y j + c) + 2 ^ d j * c = 2 ^ (d j + a j') * tj' := by
      calc (q - 2) * (q * y j + c) + 2 ^ d j * c
          = (q - 2) * (2 ^ d j * x j') + 2 ^ d j * c := by rw [← hdesc]
        _ = 2 ^ d j * ((q - 2) * x j' + c) := by ring
        _ = 2 ^ d j * (2 ^ a j' * tj') := by rw [← hdiv']
        _ = 2 ^ (d j + a j') * tj' := by rw [pow_add]; ring
    refine ⟨hEq, ⟨tj', hEq⟩, ?_⟩
    intro ⟨u, hu⟩
    rw [hEq, pow_succ, mul_assoc] at hu
    have h2u : tj' = 2 * u :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hu
    omega
  refine ⟨hgen, ?_⟩
  intro m x y a d hm hP j hj
  dsimp only
  intro hd2'
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  have h1 := hgen (by omega : 3 ≤ 3) (by decide) (by decide) hm hP j hj hd2'
  simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at h1
  rcases h1 with ⟨_, hdvd, hndvd⟩
  refine ⟨⟨hdvd, hndvd⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd2 ha1
    rw [hd2, ha1] at hdvd hndvd
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra hev; exact hndvd ⟨u / 2, by omega⟩
    omega
  · intro hd2 ha2
    rw [hd2, ha2] at hdvd hndvd
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra hev; exact hndvd ⟨u / 2, by omega⟩
    omega
  · intro hd2 ha3
    rw [hd2, ha3] at hdvd hndvd
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra hev; exact hndvd ⟨u / 2, by omega⟩
    omega
  · intro hd2 ha4
    rw [hd2] at hdvd
    have h64 : 64 ∣ 3 * y j + 1 + 2 ^ 2 := by
      have hpow : 64 ∣ 2 ^ (2 + a j') := by
        refine ⟨2 ^ (a j' - 4), ?_⟩
        rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; congr 1; omega
      exact Nat.dvd_trans hpow hdvd
    obtain ⟨u, hu⟩ := h64
    omega
  · intro hd3 ha2
    rw [hd3, ha2] at hdvd hndvd
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra hev; exact hndvd ⟨u / 2, by omega⟩
    omega
  · intro hd4 ha4
    rw [hd4, ha4] at hdvd hndvd
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra hev; exact hndvd ⟨u / 2, by omega⟩
    omega
  · intro hdj2 hy16
    have hd_eq2 : d j = 2 := by
      by_contra hne2
      have hd3 : 3 ≤ d j := by omega
      have hdesc := hP.2.2.1 j hj
      have h8 : 8 ∣ 3 * y j + 1 := by
        rw [← hdesc]
        refine ⟨2 ^ (d j - 3) * x j', ?_⟩
        rw [← mul_assoc, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hd3]
      obtain ⟨w, hw⟩ := h8
      omega
    have ha_eq1 : a j' = 1 := by
      rw [hd_eq2] at hdvd
      have ha1 : 1 ≤ a j' := (hP.1 j' hj').1
      by_contra hne1
      have ha2 : 2 ≤ a j' := by omega
      have h16 : 16 ∣ 3 * y j + 1 + 2 ^ 2 := by
        have hpow : 16 ∣ 2 ^ (2 + a j') := by
          refine ⟨2 ^ (a j' - 2), ?_⟩
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
        exact Nat.dvd_trans hpow hdvd
      obtain ⟨u, hu⟩ := h16
      omega
    exact ⟨hd_eq2, ha_eq1⟩

/-! ## §5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 5 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Literally verifies `[MQ2A]`, `[MR2A]`, `[MS2A]`, and `[MQ2B]` across ALL four mandatory axes:
1. `3x + 1 {1}` (`directCarrySum59 = 2 == 2`, `y = 1 ≡ 1 mod 16`, `d = 2, a' = 1`);
2. ALL THREE genuine positive `5x + 1` cycles (`{1, 3}: 28 == 28`, `{13, 33, 83}: 120 == 120`,
   `{17, 43, 27}: 156 == 156`);
3. BOTH genuine positive `3x - 1` cycles (`{5, 7}: 4 == 4`, `{17..91}: 2224 == 2224 & 5560 == 5560`,
   literal `27 + 112 = 139 = |D|`), PLUS `[MQ2B]` sharp peak congruences `-7 ≡ 25 mod 32`,
   `-55 ≡ 9 mod 64`, `-91 ≡ 421 mod 512`;
4. Affine `3x + 5 {23, 37, 29}` (`140 == 140`), `ℤ_{(2)} {5/7, 11/7}` (`12 == 12`, `7*29 ≡ 11 mod 64`),
   & sharp `[MR2A]` witness `23 ∣ (3^5 - 2^7) = 115` with ALL `4` splits `[19, 11, 21, 20] (mod 23)`! -/
theorem wave59_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}: [MQ2A] 2 == 2 & [MQ2B] y = 1 mod 16
    ((2 ^ 2 - 3 ^ 1) * (1 + 1) = directCarrySum59 3 1 1 (fun _ => 1) (fun _ => 2) ∧
     (3 * 1 + 1 + 4) = 8 * 1 ∧ 1 % 16 = 1) ∧
    -- (2) ALL THREE 5x + 1 cycles: exact directCarrySum59
    ((2 ^ 5 - 5 ^ 2) * (3 * 1 + 1) = directCarrySum59 5 1 1 (fun _ => 2) (fun _ => 4) ∧
     (2 ^ 7 - 5 ^ 3) * (3 * 13 + 1) = directCarrySum59 5 1 1 (fun _ => 3) (fun _ => 5) ∧
     (2 ^ 7 - 5 ^ 3) * (3 * 17 + 1) =
       directCarrySum59 5 1 2 (fun j => if j = 0 then 2 else 1) (fun _ => 3)) ∧
    -- (3) BOTH 3x - 1 cycles: {5, 7} (4 == 4) & {17..91} (2224 == 2224, 5560 == 5560, 27 + 112 = 139)
    ((3 ^ 2 - 2 ^ 3) * (5 - 1) = directCarrySum59 3 1 1 (fun _ => 2) (fun _ => 2) ∧
     (3 ^ 7 - 2 ^ 11) * (17 - 1) =
       directCarrySum59 3 1 2 (fun j => if j = 0 then 4 else 3) (fun j => if j = 0 then 2 else 4) ∧
     (3 ^ 7 - 2 ^ 11) * (41 - 1) =
       directCarrySum59 3 1 2 (fun j => if j = 0 then 3 else 4) (fun j => if j = 0 then 4 else 2) ∧
     3 ^ 3 * (2 ^ 1 - 1) + 2 ^ 4 * (2 ^ 3 - 1) = 3 ^ 7 - 2 ^ 11) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29}: 140 == 140
    ((2 ^ 5 - 3 ^ 3) * (23 + 5) =
       directCarrySum59 3 5 2 (fun j => if j = 0 then 2 else 1) (fun _ => 2)) ∧
    -- (4b) Z_(2) {5/7, 11/7}: 7*(5+7)/7 -> 12 == 12 & 7*29 == 11 (mod 64)
    ((2 ^ 4 - 3 ^ 2) * (5 + 7) = 7 * directCarrySum59 3 1 1 (fun _ => 2) (fun _ => 3) ∧
     (7 * 29) % 64 = 11) ∧
    -- (4c) [MR2A] sharp witness: 23 | (3^5 - 2^7) = 115, yet ALL 4 splits give [19, 11, 21, 20] mod 23!
    (23 ∣ 3 ^ 5 - 2 ^ 7 ∧
     (3 ^ 4 * 2 ^ 1 + 2 ^ 6) % 23 = 19 ∧
     (3 ^ 3 * 2 ^ 2 + 2 ^ 6) % 23 = 11 ∧
     (3 ^ 2 * 2 ^ 3 + 2 ^ 6) % 23 = 21 ∧
     (3 ^ 1 * 2 ^ 4 + 2 ^ 6) % 23 = 20) ∧
    -- (4d) [MQ2B] sharp mod 32/64/512 congruence witnesses: 25 (-7), 9 (-55), 41, 29 (11/7), 421 (-91)
    ((3 * 25 + 1 + 4) % 32 = 16 ∧ (3 * 9 + 1 + 4) % 64 = 32 ∧
     (3 * 41 + 1 + 4) % 64 = 0 ∧ (3 * 29 + 1 + 8) % 64 = 32 ∧
     (3 * 421 + 1 + 16) % 512 = 256) := by
  decide

end UniversalAllMDIdentityModTwentyFourQRTwoCircuitAndTwoPowTPeakLaw

end
