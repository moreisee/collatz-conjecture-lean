module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal `T`-Lifted Heterogeneous All-`m` Product Monotonicity Lock (`[MJ2B]`), Heterogeneous `m = 2` (`k ≤ 146`) & `m = 3` (`k ≤ 93`) Unconditional Kill Horizons, Exact All-`q` Valley-Carry Congruence & Rational-Slope Coupled `2`-Adic/`3`-Adic Average-Ascent Engine (`[MK2B]`), Nested `mod 9` (`5`-Tier) & `mod 27` (`4`-Tier, up to `30 m < k`!) Filtration Floors (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, ZERO `Collatz/` Deps, ZERO Baker/PNT/`Real.log`/Sieves)

This completely self-contained (`0` `Collatz/` deps, `2` pure-Mathlib imports) Pillar 2 pure-theory module
formalizes and generalizes Reports `MJ` `[MJ2B]` & `MK` `[MK2B]` across ALL odd `q ≥ 3`, ALL odd `c ≥ 1`,
ALL `T ≥ 1`, ALL `m ≥ 1`, and ARBITRARY heterogeneous `(a_0, ..., a_{m-1})`:

1. **§1. Grand Unified `T`-Lifted Heterogeneous All-`m` Product Monotonicity Lock (`[MJ2B]` Generalization, `∀ m ≥ 1`, `∀ A ≥ 1`, `∀ T ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd)**:
   - Proves the exact 2-line pure-`ℕ` monotonicity identity (`∀ a ≥ 1`, `c < T * 2 ^ a`):
     `q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) = 2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) + T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) + (q - 2) * c ^ 2`
     (with `2 * (q - 1) * 2 ^ a < q ^ (a + 1)` proved unconditionally for ALL `q ≥ 3, a ≥ 1`!).
   - Deduces the **Grand Unified `T`-Lifted Heterogeneous All-`m` Lock** for ARBITRARY heterogeneous `a_j ≥ A` & `t_j ≥ T`:
     **`q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k`**
     (specializing at `T = 1` to `[MJ2B]`'s `q ^ (m * A) * (2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (q ^ A - c) ^ m * q ^ k`,
     with strict `<` whenever `∃ j < m, A < a j`!).

2. **§2. All `10` Unconditional Heterogeneous `[MJ2B]` Kill Horizons for `3x + 1` (`m = 2` up to `k ≤ 146`, `m = 3` up to `k ≤ 93`, ZERO Balanced Assumption!)**:
   - `m = 2`: `A = 3 ⇒ 10 ≤ k`; `A = 5 ⇒ 17 ≤ k`; `A = 6 ⇒ 29 ≤ k`; `A = 7 ⇒ 41 ≤ k`; **`A = 8 ⇒ 147 ≤ k`**!
   - `m = 3`: `A = 4 ⇒ 15 ≤ k`; `A = 5 ⇒ 17 ≤ k`; `A = 6 ⇒ 29 ≤ k`; `A = 7 ⇒ 41 ≤ k`; **`A = 8 ⇒ 94 ≤ k`**!

3. **§3. Exact All-`q` Valley-Carry Congruence & Universal Rational-Slope Coupled Average-Ascent Engine (`[MK2B]` Generalization)**:
   - Proves in 3 lines: `q ^ a j ∣ (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c)` (`∀ q ≥ 3` odd, `∀ c ≥ 1`, `∀ j < m`).
   - Proves the general-`q` coupled `(A, d_min, T)` bound `q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ (k + m * (d_min - 1)) ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k`
     and the universal rational-slope engine (`∀ p u ≥ 1`):
     * `q ^ p * (2 ^ A * (T * q ^ A - c)) ^ u < 2 ^ (p + u * (d_min - 1)) * (q ^ A * (T * 2 ^ A - c)) ^ u ⇒ p * m < u * k` (`∀ m ≥ 1`),
     * `≤ ⇒ p * m ≤ u * k` (`∀ m ≥ 1`)!

4. **§4. Coupled `mod 9` (`5`-Tier) & Complete `[ML2B]` `mod 27` (`6`-Tier, `17/18` up to `{26}: 30 m < k`!) Average-Ascent Floors for `3x + 1` (`∀ m ≥ 1`, ARBITRARY Heterogeneous `a_j ≥ A`)**:
   - **`mod 9` (`a_j ≥ 2`, `5` nested tiers)**:
     `{1,2,5,7,8} ⇒ d ≥ 3 ∧ 3 m ≤ k`; `{1,5,7,8} ⇒ d ≥ 4 ∧ 4 m < k ∧ 14 m < 3 k`;
     `{5,7,8} ⇒ d ≥ 5 ∧ 6 m < k ∧ 32 m < 5 k`; `{7,8} ⇒ d ≥ 6 ∧ 8 m < k`;
     `{8} ⇒ d ≥ 7 ∧ 9 m < k ∧ 59 m < 6 k` (and with `a_j ≥ 3`: **`10 m < k`**, forcing `11 ≤ k` at `m = 1`!).
   - **`mod 27` (`a_j ≥ 3`, ALL `6` nested `[ML2B]` tiers)**:
     `17/18` (`x ≢ 13`, `d ≥ 3`) `⇒ 3 m < k`; `12/18` (`d ≥ 8`) `⇒ 11 m < k`;
     `9/18` (`d ≥ 11`) `⇒ 16 m < k`; `6/18` (`d ≥ 14`) `⇒ 21 m < k`;
     `3/18` (`{23, 25, 26}`, `d ≥ 17`) `⇒ 27 m < k`; **`{26} mod 27` (`d ≥ 19`) `⇒ 30 m < k`** (`∀ m ≥ 1`!)!

5. **§5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies `[MJ2B]` & `[MK2B]` sharpness across `5x + 1 {1, 3}` (LITERAL EQUALITY `2400 == 2400`) & `{17, 43, 27}`,
   `3x - 1 {5, 7}` (`5 ≡ 5 mod 9`, `k/m = 2 < 32/5`) & `{17..91}` (`2^11 < 3^7`), affine `3x + 5 {23, 37, 29}`,
   and `ℤ_{(2)} {5/7, 11/7}` (`5/7 ≡ 2 mod 9`, `k/m = 2 < 3` AND `432 > 288`)!
-/

@[expose] public section

namespace UniversalHeterogeneousProductMonotonicityAndCoupledAverageAscent

/-! ## §0. Self-Contained Pure-`ℕ` Prefix Sums, Products, & `m`-Wave Circuit Predicate -/

/-- Pure-`ℕ` prefix sum `∑_{j < n} f j`. -/
def sumPref56 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref56 f n + f n

/-- Pure-`ℕ` prefix product `∏_{j < n} f j`. -/
def prodPref56 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref56 f n * f n

/-- Self-contained pure-`ℕ` `m`-wave `q x + c` circuit (`m ≥ 1` waves `(a_j, d_j)` with odd valley
values `x_j` satisfying exact wave transitions and `2 ^ a_j ∣ ((q - 2) * x_j + c)`). -/
def HetWaveCircuitPlus (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
    q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-! ## §0b. Private Pure-`ℕ` Helpers: Prefix Sums/Products, Coprimality, & Threshold-Safe `pow128_56` -/

private theorem sumPref56_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref56 f n = sumPref56 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref56]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref56_add_fun (f g : ℕ → ℕ) :
    ∀ n, sumPref56 (fun j => f j + g j) n = sumPref56 f n + sumPref56 g n := by
  intro n
  induction n with
  | zero => simp [sumPref56]
  | succ n ih => simp only [sumPref56, ih]; omega

private theorem sumPref56_const (c : ℕ) :
    ∀ n, sumPref56 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref56]
  | succ n ih => simp only [sumPref56, ih, Nat.succ_mul]

private theorem sumPref56_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → sumPref56 f n ≤ sumPref56 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [sumPref56]
    have h1 := ih (fun j hj => hle j (by omega))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem prodPref56_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref56 (fun j => f j * g j) n = prodPref56 f n * prodPref56 g n := by
  intro n
  induction n with
  | zero => simp [prodPref56]
  | succ n ih => simp only [prodPref56, ih]; ring

private theorem prodPref56_const (c : ℕ) :
    ∀ n, prodPref56 (fun _ => c) n = c ^ n := by
  intro n
  induction n with
  | zero => simp [prodPref56]
  | succ n ih => simp only [prodPref56, ih, pow_succ]

private theorem prodPref56_pow (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodPref56 (fun j => b ^ e j) n = b ^ sumPref56 e n := by
  intro n
  induction n with
  | zero => simp [prodPref56, sumPref56]
  | succ n ih => simp only [prodPref56, sumPref56, ih, pow_add]

private theorem prodPref56_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 0 < f j) → 0 < prodPref56 f n := by
  intro n
  induction n with
  | zero => intro _; simp [prodPref56]
  | succ n ih =>
    intro hpos
    simp only [prodPref56]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPref56_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPref56 f n ≤ prodPref56 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPref56]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPref56_lt_of_exists {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → (∀ j < n, 0 < g j) → (∃ j < n, f j < g j) →
      prodPref56 f n < prodPref56 g n := by
  intro n
  induction n with
  | zero => intro _ _ ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro hle hpos ⟨j, hj, hlt⟩
    simp only [prodPref56]
    by_cases hjn : j = n
    · rw [hjn] at hlt
      have h1 := prodPref56_le n (fun i hi => hle i (by omega))
      have h2 := prodPref56_pos n (fun i hi => hpos i (by omega))
      calc prodPref56 f n * f n
          ≤ prodPref56 g n * f n := Nat.mul_le_mul_right _ h1
        _ < prodPref56 g n * g n := Nat.mul_lt_mul_of_pos_left hlt h2
    · have h1 := ih (fun i hi => hle i (by omega)) (fun i hi => hpos i (by omega)) ⟨j, by omega, hlt⟩
      have h2 := hle n (Nat.lt_succ_self n)
      have h3 := hpos n (Nat.lt_succ_self n)
      calc prodPref56 f n * f n
          ≤ prodPref56 f n * g n := Nat.mul_le_mul_left _ h2
        _ < prodPref56 g n * g n := Nat.mul_lt_mul_of_pos_right h1 h3

private theorem prodPref56_shift_cyclic (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref56 (fun j => f ((j + 1) % m)) m = prodPref56 f m := by
  have haux : ∀ n, n < m → prodPref56 (fun j => f ((j + 1) % m)) n * f 0 =
      prodPref56 f n * f n := by
    intro n
    induction n with
    | zero => intro _; simp [prodPref56]
    | succ n ih =>
      intro hnm
      have hprev := ih (by omega)
      simp only [prodPref56]
      rw [Nat.mod_eq_of_lt hnm]
      calc prodPref56 (fun j => f ((j + 1) % m)) n * f (n + 1) * f 0
          = (prodPref56 (fun j => f ((j + 1) % m)) n * f 0) * f (n + 1) := by ring
        _ = (prodPref56 f n * f n) * f (n + 1) := by rw [hprev]
  have hlast := haux (m - 1) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  conv_rhs => arg 2; rw [hm_eq]
  simp only [prodPref56]
  rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  exact hlast

private theorem odd_coprime_two_56 {q : ℕ} (hqodd : q % 2 = 1) : Nat.Coprime 2 q := by
  have h := Nat.gcd_dvd_left 2 q
  have h2 := Nat.gcd_dvd_right 2 q
  have hle : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by decide) h
  have hpos : 0 < Nat.gcd 2 q := Nat.gcd_pos_of_pos_left q (by decide)
  by_contra hne
  have hg2 : Nat.gcd 2 q = 2 := by omega
  rw [hg2] at h2
  obtain ⟨t, ht⟩ := h2
  omega

/-- Threshold-safe `pow128_56 b e = (b ^ 128) ^ (e / 128) * b ^ (e % 128) = b ^ e`. -/
private def pow128_56 (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

private theorem pow128_56_eq (b e : ℕ) : pow128_56 b e = b ^ e := by
  unfold pow128_56
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

/-! ## §1. Grand Unified `T`-Lifted Heterogeneous All-`m` Product Monotonicity Lock (`[MJ2B]`) -/

/-- Exact 1-step dominance `2 * (q - 1) * 2 ^ a < q ^ (a + 1)` for ALL `q ≥ 3` and ALL `a ≥ 1`. -/
private theorem two_mul_q_sub_one_pow2_lt {q a : ℕ} (hq3 : 3 ≤ q) (ha1 : 1 ≤ a) :
    2 * (q - 1) * 2 ^ a < q ^ (a + 1) := by
  induction a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : 2 * (q - 1) * 2 ^ 1 + (q - 2) * (q - 2) = q ^ 2 := by
        have hq2 : q = (q - 2) + 2 := by omega
        have hq1 : q - 1 = (q - 2) + 1 := by omega
        rw [hq1]
        conv_rhs => rw [hq2]
        ring
      have hpos : 0 < (q - 2) * (q - 2) := Nat.mul_pos (by omega) (by omega)
      rw [show (0 + 1 + 1 : ℕ) = 2 by decide]
      omega
    | succ m =>
      have hprev := ih (by omega)
      calc 2 * (q - 1) * 2 ^ (m + 2)
          = 2 * (2 * (q - 1) * 2 ^ (m + 1)) := by rw [pow_succ]; ring
        _ < 2 * q ^ (m + 2) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
        _ ≤ q * q ^ (m + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = q ^ (m + 3) := by rw [pow_succ]; ring

/-- Exact 2-line pure-`ℕ` monotonicity identity for `f_{q, c, T}(a) = 2^a (T q^a - c) / (q^a (T 2^a - c))`:
`q * (T * 2^(a+1) - c) * (T * q^a - c) = 2 * (T * q^(a+1) - c) * (T * 2^a - c) + T * c * (q^(a+1) - 2*(q-1)*2^a) + (q - 2) * c^2`! -/
private theorem het_ratio_step_exact {q c T a : ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hT : 1 ≤ T) (ha1 : 1 ≤ a) (hclt : c < T * 2 ^ a) :
    q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) =
      2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) +
      T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) + (q - 2) * c ^ 2 ∧
    2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) <
      q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) := by
  have hdom : 2 * (q - 1) * 2 ^ a < q ^ (a + 1) := two_mul_q_sub_one_pow2_lt hq3 ha1
  have h2ltq : 2 ^ a < q ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
  have hT2a1 : c < T * 2 ^ (a + 1) := by
    have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have : T * 2 ^ a < T * 2 ^ (a + 1) := Nat.mul_lt_mul_of_pos_left this (by omega)
    omega
  have hTqa : c < T * q ^ a := by
    have : T * 2 ^ a < T * q ^ a := Nat.mul_lt_mul_of_pos_left h2ltq (by omega)
    omega
  have hTqa1 : c < T * q ^ (a + 1) := by
    have : q ^ a < q ^ (a + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have : T * q ^ a < T * q ^ (a + 1) := Nat.mul_lt_mul_of_pos_left this (by omega)
    omega
  -- Prove the pure-ℕ identity by setting X = T*2^a - c, Y = T*q^a - c, etc. and adding back subtracted terms!
  set p2 := 2 ^ a
  set pq := q ^ a
  have hp2_succ : 2 ^ (a + 1) = 2 * p2 := by rw [pow_succ]; ring
  have hpq_succ : q ^ (a + 1) = q * pq := by rw [pow_succ]; ring
  have hL1 : q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) +
      q * (T * 2 ^ (a + 1) * c + T * q ^ a * c) =
      q * (T * 2 ^ (a + 1) * (T * q ^ a) + c * c) := by
    set u := T * 2 ^ (a + 1)
    set v := T * q ^ a
    have hu : u - c + c = u := Nat.sub_add_cancel (le_of_lt hT2a1)
    have hv : v - c + c = v := Nat.sub_add_cancel (le_of_lt hTqa)
    have hmul : (u - c) * (v - c) + (u * c + v * c) = u * v + c * c := by
      have h1 : (u - c) * (v - c) + (u - c) * c = (u - c) * v := by rw [← Nat.mul_add, hv]
      have h2 : (u - c) * v + c * v = u * v := by rw [← Nat.add_mul, hu]
      have h3 : (u - c) * c + c * c = u * c := by rw [← Nat.add_mul, hu]
      have h4 : c * v = v * c := by ring
      omega
    calc q * (u - c) * (v - c) + q * (u * c + v * c)
        = q * ((u - c) * (v - c) + (u * c + v * c)) := by ring
      _ = q * (u * v + c * c) := by rw [hmul]
  have hR1 : 2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) +
      2 * (T * q ^ (a + 1) * c + T * 2 ^ a * c) =
      2 * (T * q ^ (a + 1) * (T * 2 ^ a) + c * c) := by
    set u := T * q ^ (a + 1)
    set v := T * 2 ^ a
    have hu : u - c + c = u := Nat.sub_add_cancel (le_of_lt hTqa1)
    have hv : v - c + c = v := Nat.sub_add_cancel (le_of_lt hclt)
    have hmul : (u - c) * (v - c) + (u * c + v * c) = u * v + c * c := by
      have h1 : (u - c) * (v - c) + (u - c) * c = (u - c) * v := by rw [← Nat.mul_add, hv]
      have h2 : (u - c) * v + c * v = u * v := by rw [← Nat.add_mul, hu]
      have h3 : (u - c) * c + c * c = u * c := by rw [← Nat.add_mul, hu]
      have h4 : c * v = v * c := by ring
      omega
    calc 2 * (u - c) * (v - c) + 2 * (u * c + v * c)
        = 2 * ((u - c) * (v - c) + (u * c + v * c)) := by ring
      _ = 2 * (u * v + c * c) := by rw [hmul]
  have hlead : q * (T * 2 ^ (a + 1) * (T * q ^ a)) = 2 * (T * q ^ (a + 1) * (T * 2 ^ a)) := by
    rw [hp2_succ, hpq_succ]; ring
  have hq2c : (q - 2) * c ^ 2 + 2 * (c * c) = q * (c * c) := by
    have : (q - 2) + 2 = q := by omega
    calc (q - 2) * c ^ 2 + 2 * (c * c) = ((q - 2) + 2) * (c * c) := by ring
      _ = q * (c * c) := by rw [this]
  have hmid : T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) +
      q * (T * 2 ^ (a + 1) * c + T * q ^ a * c) =
      2 * (T * q ^ (a + 1) * c + T * 2 ^ a * c) := by
    have hsub : T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) + T * c * (2 * (q - 1) * 2 ^ a) =
        T * c * q ^ (a + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hdom)]
    have hq1 : (q - 1) + 1 = q := by omega
    have hrem : T * c * q ^ (a + 1) + q * (T * 2 ^ (a + 1) * c + T * q ^ a * c) =
        2 * (T * q ^ (a + 1) * c + T * 2 ^ a * c) + T * c * (2 * (q - 1) * 2 ^ a) := by
      rw [hp2_succ, hpq_succ]
      calc T * c * (q * pq) + q * (T * (2 * p2) * c + T * pq * c)
          = T * c * (q * pq) + ((q - 1) + 1) * (T * (2 * p2) * c) + q * (T * pq * c) := by
              rw [hq1]; ring
        _ = 2 * (T * (q * pq) * c + T * p2 * c) + T * c * (2 * (q - 1) * p2) := by ring
    omega
  have hid : q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) =
      2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) +
      T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) + (q - 2) * c ^ 2 := by
    have hmul_L : q * (T * 2 ^ (a + 1) * (T * q ^ a) + c * c) =
        q * (T * 2 ^ (a + 1) * (T * q ^ a)) + q * (c * c) := by ring
    have hmul_R : 2 * (T * q ^ (a + 1) * (T * 2 ^ a) + c * c) =
        2 * (T * q ^ (a + 1) * (T * 2 ^ a)) + 2 * (c * c) := by ring
    omega
  have hpos_ext : 0 < (q - 2) * c ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact ⟨hid, by rw [hid]; exact lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_add_of_pos_right hpos_ext)⟩

/-- Multi-step strict monotonicity of `f_{q, c, T}(a)` for ALL `1 ≤ A ≤ a`! -/
private theorem het_ratio_le_and_lt {q c T A a : ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hT : 1 ≤ T) (hA1 : 1 ≤ A) (hAa : A ≤ a) (hclt : c < T * 2 ^ A) :
    q ^ A * (T * 2 ^ A - c) * (2 ^ a * (T * q ^ a - c)) ≤
      2 ^ A * (T * q ^ A - c) * (q ^ a * (T * 2 ^ a - c)) ∧
    (A < a →
      q ^ A * (T * 2 ^ A - c) * (2 ^ a * (T * q ^ a - c)) <
        2 ^ A * (T * q ^ A - c) * (q ^ a * (T * 2 ^ a - c))) := by
  -- Induct on d := a - A!
  suffices h : ∀ d,
      q ^ A * (T * 2 ^ A - c) * (2 ^ (A + d) * (T * q ^ (A + d) - c)) ≤
        2 ^ A * (T * q ^ A - c) * (q ^ (A + d) * (T * 2 ^ (A + d) - c)) ∧
      (1 ≤ d →
        q ^ A * (T * 2 ^ A - c) * (2 ^ (A + d) * (T * q ^ (A + d) - c)) <
          2 ^ A * (T * q ^ A - c) * (q ^ (A + d) * (T * 2 ^ (A + d) - c))) by
    have hd := h (a - A)
    rw [show A + (a - A) = a by omega] at hd
    exact ⟨hd.1, fun hlt => hd.2 (by omega)⟩
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by apply le_of_eq; ring, fun h => by omega⟩
  | succ n ih =>
    set b := A + n
    have hb_ge : A ≤ b := by omega
    have hclt_b : c < T * 2 ^ b := by
      have : 2 ^ A ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb_ge
      have : T * 2 ^ A ≤ T * 2 ^ b := Nat.mul_le_mul_left T this
      omega
    have hstep := (het_ratio_step_exact hq3 hc hT (by omega : 1 ≤ b) hclt_b).2
    have h2ltq_b : 2 ^ b < q ^ b := Nat.pow_lt_pow_left (by omega) (by omega)
    have hpos_Tqb : 0 < T * q ^ b - c := by
      have : T * 2 ^ b < T * q ^ b := Nat.mul_lt_mul_of_pos_left h2ltq_b (by omega)
      omega
    have hpos_T2b : 0 < T * 2 ^ b - c := by omega
    have hpos_fac : 0 < q ^ b * (T * 2 ^ b - c) := Nat.mul_pos (Nat.pow_pos (by omega)) hpos_T2b
    have hpos_rhs1 : 0 < 2 ^ b * (T * q ^ b - c) := Nat.mul_pos (Nat.pow_pos (by decide)) hpos_Tqb
    have hpos_lhs0 : 0 < q ^ A * (T * 2 ^ A - c) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hstrict :
        (q ^ A * (T * 2 ^ A - c) * (2 ^ (b + 1) * (T * q ^ (b + 1) - c))) *
          (q ^ b * (T * 2 ^ b - c)) <
        (2 ^ A * (T * q ^ A - c) * (q ^ (b + 1) * (T * 2 ^ (b + 1) - c))) *
          (q ^ b * (T * 2 ^ b - c)) := by
      have h1 :
          (q ^ A * (T * 2 ^ A - c) * (2 ^ (b + 1) * (T * q ^ (b + 1) - c))) *
            (q ^ b * (T * 2 ^ b - c)) =
          (q ^ A * (T * 2 ^ A - c) * q ^ b * 2 ^ b) *
            (2 * (T * q ^ (b + 1) - c) * (T * 2 ^ b - c)) := by
        rw [pow_succ 2 b]; ring
      have h2 :
          (q ^ A * (T * 2 ^ A - c) * q ^ b * 2 ^ b) *
            (2 * (T * q ^ (b + 1) - c) * (T * 2 ^ b - c)) <
          (q ^ A * (T * 2 ^ A - c) * q ^ b * 2 ^ b) *
            (q * (T * 2 ^ (b + 1) - c) * (T * q ^ b - c)) :=
        Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.mul_pos hpos_lhs0 (Nat.pow_pos (by omega))) (Nat.pow_pos (by decide)))
      have h3 :
          (q ^ A * (T * 2 ^ A - c) * q ^ b * 2 ^ b) *
            (q * (T * 2 ^ (b + 1) - c) * (T * q ^ b - c)) =
          (q ^ A * (T * 2 ^ A - c) * (2 ^ b * (T * q ^ b - c))) *
            (q ^ (b + 1) * (T * 2 ^ (b + 1) - c)) := by
        rw [pow_succ q b]; ring
      have h4 :
          (q ^ A * (T * 2 ^ A - c) * (2 ^ b * (T * q ^ b - c))) *
            (q ^ (b + 1) * (T * 2 ^ (b + 1) - c)) ≤
          (2 ^ A * (T * q ^ A - c) * (q ^ b * (T * 2 ^ b - c))) *
            (q ^ (b + 1) * (T * 2 ^ (b + 1) - c)) :=
        Nat.mul_le_mul_right _ ih.1
      have h5 :
          (2 ^ A * (T * q ^ A - c) * (q ^ b * (T * 2 ^ b - c))) *
            (q ^ (b + 1) * (T * 2 ^ (b + 1) - c)) =
          (2 ^ A * (T * q ^ A - c) * (q ^ (b + 1) * (T * 2 ^ (b + 1) - c))) *
            (q ^ b * (T * 2 ^ b - c)) := by ring
      rw [h1]; exact lt_of_lt_of_le (by rwa [h3] at h2) (by rwa [h5] at h4)
    have hlt := Nat.lt_of_mul_lt_mul_right hstrict
    rw [show A + (n + 1) = b + 1 by omega]
    exact ⟨le_of_lt hlt, fun _ => hlt⟩

/-- Self-contained `T`-lifted wave Lock #1 on `HetWaveCircuitPlus` (`∀ q ≥ 3, c ≥ 1, m ≥ 1`). -/
private theorem het_lock1_base {q c m : ℕ} {x a d T : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hm : 1 ≤ m)
    (hw : HetWaveCircuitPlus q c m x a d)
    (hT : ∀ j < m, 1 ≤ T j ∧ T j * 2 ^ a j ≤ (q - 2) * x j + c ∧ c < T j * 2 ^ a j) :
    prodPref56 (fun j => T j * 2 ^ a j - c) m * 2 ^ sumPref56 (fun j => a j - 1 + d j) m ≤
      2 ^ sumPref56 a m * prodPref56 (fun j => T j * q ^ a j - c) m := by
  obtain ⟨hbd, hwave, _⟩ := hw
  have hstep : ∀ j < m,
      ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) ≤
        (2 ^ a j * (T j * q ^ a j - c)) * ((q - 2) * x j) := by
    intro j hj
    have haj := (hbd j hj).1
    have h2ltq : 2 ^ a j < q ^ a j := Nat.pow_lt_pow_left (by omega) (by omega)
    have ⟨hT1, hTle, hclt⟩ := hT j hj
    have hqgt : c < T j * q ^ a j := by
      have : T j * 2 ^ a j < T j * q ^ a j := Nat.mul_lt_mul_of_pos_left h2ltq (by omega)
      omega
    set Y := (q - 2) * x j
    have hY_ge : T j * 2 ^ a j - c ≤ Y := by omega
    have hlin : (T j * 2 ^ a j - c) * q ^ a j + (q ^ a j - 2 ^ a j) * c =
        2 ^ a j * (T j * q ^ a j - c) := by
      have h1 : (T j * 2 ^ a j - c) * q ^ a j + c * q ^ a j = T j * 2 ^ a j * q ^ a j := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hclt)]
      have h2 : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
      have h3 : 2 ^ a j * (T j * q ^ a j - c) + 2 ^ a j * c = 2 ^ a j * (T j * q ^ a j) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hqgt)]
      have h4 : T j * 2 ^ a j * q ^ a j = 2 ^ a j * (T j * q ^ a j) := by ring
      have h5 : c * q ^ a j = q ^ a j * c := by ring
      omega
    calc ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m))
        = (T j * 2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) := by ring
      _ = (T j * 2 ^ a j - c) * (q ^ a j * Y + (q ^ a j - 2 ^ a j) * c) := by rw [hwave j hj]
      _ = (T j * 2 ^ a j - c) * q ^ a j * Y + (q ^ a j - 2 ^ a j) * c * (T j * 2 ^ a j - c) := by ring
      _ ≤ (T j * 2 ^ a j - c) * q ^ a j * Y + (q ^ a j - 2 ^ a j) * c * Y :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hY_ge) _
      _ = ((T j * 2 ^ a j - c) * q ^ a j + (q ^ a j - 2 ^ a j) * c) * Y := by ring
      _ = (2 ^ a j * (T j * q ^ a j - c)) * ((q - 2) * x j) := by rw [hlin]
  have hprod := prodPref56_le m hstep
  rw [prodPref56_mul, prodPref56_mul,
    prodPref56_mul (fun j => 2 ^ a j * (T j * q ^ a j - c)),
    prodPref56_mul (fun j => 2 ^ a j), prodPref56_pow, prodPref56_pow,
    prodPref56_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
  have hY_pos : 0 < prodPref56 (fun j => (q - 2) * x j) m :=
    prodPref56_pos m (fun j hj => Nat.mul_pos (by omega) (by have := (hbd j hj).2.2.1; omega))
  exact Nat.le_of_mul_le_mul_right hprod hY_pos

/-- **Theorem 1 (Grand Unified `T`-Lifted Heterogeneous All-`m` Product Monotonicity Lock — `[MJ2B]`
Generalization across ALL Odd `q ≥ 3`, ALL `c ≥ 1`, ALL `T ≥ 1`, ALL `m ≥ 1`, & ARBITRARY Heterogeneous `a_j ≥ A`)**:
1. Exact 1-step monotonicity identity `q * (T * 2^(a+1) - c) * (T * q^a - c) = 2 * (T * q^(a+1) - c) * (T * 2^a - c) + T * c * (q^(a+1) - 2*(q-1)*2^a) + (q - 2) * c^2` (`∀ a ≥ 1`).
2. **Grand Unified `T`-Lifted Heterogeneous All-`m` Monotonicity Lock**:
   For ANY `HetWaveCircuitPlus q c m x a d` with `∀ j < m, A ≤ a j` and `∀ j < m, T ≤ ((q - 2) * x j + c) / 2 ^ a j` (`1 ≤ T`, `c < T * 2 ^ A`):
   - **`q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k`**,
   - Strict `<` whenever `∃ j < m, A < a j`!
3. **`[MJ2B]` Specialization (`T = 1`, `c < 2 ^ A`)**:
   **`q ^ (m * A) * (2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (q ^ A - c) ^ m * q ^ k`**! -/
theorem universal_t_lifted_heterogeneous_all_m_product_monotonicity_lock
    {q c m A T : ℕ} {x a d : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hm : 1 ≤ m) (hA1 : 1 ≤ A) (hT1 : 1 ≤ T) (hclt : c < T * 2 ^ A) :
    let k := sumPref56 a m
    let S := sumPref56 (fun j => a j - 1 + d j) m
    (∀ b, 1 ≤ b → c < T * 2 ^ b →
      q * (T * 2 ^ (b + 1) - c) * (T * q ^ b - c) =
        2 * (T * q ^ (b + 1) - c) * (T * 2 ^ b - c) +
        T * c * (q ^ (b + 1) - 2 * (q - 1) * 2 ^ b) + (q - 2) * c ^ 2) ∧
    (HetWaveCircuitPlus q c m x a d →
      (∀ j < m, A ≤ a j) →
      (∀ j < m, T ≤ ((q - 2) * x j + c) / 2 ^ a j) →
      q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k ∧
      ((∃ j < m, A < a j) →
        q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S < 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k)) ∧
    (T = 1 → HetWaveCircuitPlus q c m x a d → (∀ j < m, A ≤ a j) →
      q ^ (m * A) * (2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (q ^ A - c) ^ m * q ^ k) := by
  dsimp only
  set k := sumPref56 a m
  set S := sumPref56 (fun j => a j - 1 + d j) m
  have hmain : HetWaveCircuitPlus q c m x a d →
      (∀ j < m, A ≤ a j) →
      (∀ j < m, T ≤ ((q - 2) * x j + c) / 2 ^ a j) →
      q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k ∧
      ((∃ j < m, A < a j) →
        q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S < 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) := by
    intro hw hgeA hgeT
    have hT_ok : ∀ j < m, 1 ≤ T ∧ T * 2 ^ a j ≤ (q - 2) * x j + c ∧ c < T * 2 ^ a j := by
      intro j hj
      have hdvd := hw.2.2 j hj
      have heq : (q - 2) * x j + c = 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) :=
        (Nat.mul_div_cancel' hdvd).symm
      have hle : T * 2 ^ a j ≤ (q - 2) * x j + c := by
        rw [heq, mul_comm (2 ^ a j)]; exact Nat.mul_le_mul_right _ (hgeT j hj)
      have hpow : 2 ^ A ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) (hgeA j hj)
      have hlt : c < T * 2 ^ a j := lt_of_lt_of_le hclt (Nat.mul_le_mul_left T hpow)
      exact ⟨hT1, hle, hlt⟩
    have hbase := het_lock1_base hq3 hm hw hT_ok
    have hmono_le : ∀ j < m,
        (q ^ A * (T * 2 ^ A - c)) * (2 ^ a j * (T * q ^ a j - c)) ≤
          (2 ^ A * (T * q ^ A - c)) * (q ^ a j * (T * 2 ^ a j - c)) :=
      fun j hj => (het_ratio_le_and_lt hq3 hc hT1 hA1 (hgeA j hj) hclt).1
    have hprod_pos_P : 0 < prodPref56 (fun j => T * 2 ^ a j - c) m :=
      prodPref56_pos m (fun j hj => by have := (hT_ok j hj).2.2; omega)
    have hprod_le := prodPref56_le m hmono_le
    rw [prodPref56_mul (fun _ => q ^ A * (T * 2 ^ A - c)),
      prodPref56_mul (fun _ => 2 ^ A * (T * q ^ A - c)),
      prodPref56_const, prodPref56_const,
      prodPref56_mul, prodPref56_mul, prodPref56_pow, prodPref56_pow] at hprod_le
    have hpowA_q : (q ^ A) ^ m = q ^ (m * A) := by rw [← pow_mul, mul_comm]
    have hpowA_2 : (2 ^ A) ^ m = 2 ^ (m * A) := by rw [← pow_mul, mul_comm]
    have hmul_le :
        (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S) * prodPref56 (fun j => T * 2 ^ a j - c) m ≤
        (2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) * prodPref56 (fun j => T * 2 ^ a j - c) m := by
      calc (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S) * prodPref56 (fun j => T * 2 ^ a j - c) m
          = (q ^ A * (T * 2 ^ A - c)) ^ m * (prodPref56 (fun j => T * 2 ^ a j - c) m * 2 ^ S) := by
              rw [mul_pow, hpowA_q]; ring
        _ ≤ (q ^ A * (T * 2 ^ A - c)) ^ m * (2 ^ k * prodPref56 (fun j => T * q ^ a j - c) m) :=
            Nat.mul_le_mul_left _ hbase
        _ ≤ (2 ^ A * (T * q ^ A - c)) ^ m * (q ^ k * prodPref56 (fun j => T * 2 ^ a j - c) m) := hprod_le
        _ = (2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) * prodPref56 (fun j => T * 2 ^ a j - c) m := by
            rw [mul_pow, hpowA_2]; ring
    refine ⟨Nat.le_of_mul_le_mul_right hmul_le hprod_pos_P, ?_⟩
    intro ⟨j0, hj0, hlt0⟩
    have h2ltqA : 2 ^ A < q ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
    have hpos_rhs_j : ∀ j < m, 0 < (2 ^ A * (T * q ^ A - c)) * (q ^ a j * (T * 2 ^ a j - c)) := by
      intro j hj
      have hqgtA : c < T * q ^ A := lt_trans hclt (Nat.mul_lt_mul_of_pos_left h2ltqA (by omega))
      exact Nat.mul_pos
        (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
        (Nat.mul_pos (Nat.pow_pos (by omega)) (by have := (hT_ok j hj).2.2; omega))
    have hprod_lt := prodPref56_lt_of_exists m hmono_le hpos_rhs_j
      ⟨j0, hj0, (het_ratio_le_and_lt hq3 hc hT1 hA1 (hgeA j0 hj0) hclt).2 hlt0⟩
    rw [prodPref56_mul (fun _ => q ^ A * (T * 2 ^ A - c)),
      prodPref56_mul (fun _ => 2 ^ A * (T * q ^ A - c)),
      prodPref56_const, prodPref56_const,
      prodPref56_mul, prodPref56_mul, prodPref56_pow, prodPref56_pow] at hprod_lt
    have hmul_lt :
        (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S) * prodPref56 (fun j => T * 2 ^ a j - c) m <
        (2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) * prodPref56 (fun j => T * 2 ^ a j - c) m := by
      calc (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ S) * prodPref56 (fun j => T * 2 ^ a j - c) m
          = (q ^ A * (T * 2 ^ A - c)) ^ m * (prodPref56 (fun j => T * 2 ^ a j - c) m * 2 ^ S) := by
              rw [mul_pow, hpowA_q]; ring
        _ ≤ (q ^ A * (T * 2 ^ A - c)) ^ m * (2 ^ k * prodPref56 (fun j => T * q ^ a j - c) m) :=
            Nat.mul_le_mul_left _ hbase
        _ < (2 ^ A * (T * q ^ A - c)) ^ m * (q ^ k * prodPref56 (fun j => T * 2 ^ a j - c) m) := hprod_lt
        _ = (2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) * prodPref56 (fun j => T * 2 ^ a j - c) m := by
            rw [mul_pow, hpowA_2]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  refine ⟨fun b hb hcltb => (het_ratio_step_exact hq3 hc hT1 hb hcltb).1, hmain, ?_⟩
  intro hT1eq hw hgeA
  subst hT1eq
  have h1 := (hmain hw hgeA (fun j hj => by
    have hdvd := hw.2.2 j hj
    have heq : (q - 2) * x j + c = 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hpos : 0 < (q - 2) * x j + c := by omega
    by_contra h0
    have htz : ((q - 2) * x j + c) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [htz, mul_zero] at heq; omega)).1
  simpa only [one_mul] using h1

/-! ## §2. All `10` Unconditional Heterogeneous `[MJ2B]` Kill Horizons (`m = 2` up to `k ≤ 146`, `m = 3` up to `k ≤ 93`) -/

private def checkOneHetK (m A k : ℕ) : Bool :=
  let S := (k * 1584962501) / 1000000000 + 1
  decide (pow128_56 2 (S - 1) ≤ pow128_56 3 k) &&
    decide (pow128_56 2 (m * A) * (pow128_56 3 A - 1) ^ m * pow128_56 3 k <
      pow128_56 3 (m * A) * (pow128_56 2 A - 1) ^ m * pow128_56 2 S)

private def checkHetRange (m A klo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOneHetK m A (klo + len) && checkHetRange m A klo len

private theorem checkOneHetK_sound {m A k S' : ℕ}
    (hchk : checkOneHetK m A k = true) (hS' : 3 ^ k < 2 ^ S') :
    2 ^ (m * A) * (3 ^ A - 1) ^ m * 3 ^ k < 3 ^ (m * A) * (2 ^ A - 1) ^ m * 2 ^ S' := by
  unfold checkOneHetK at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, pow128_56_eq] at hchk
  set S := (k * 1584962501) / 1000000000 + 1
  have hlt_pow : 2 ^ (S - 1) < 2 ^ S' := lt_of_le_of_lt hchk.1 hS'
  have hS_le : S ≤ S' := by
    by_contra hgt
    have hle : S' ≤ S - 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega
  have h2_le : 2 ^ S ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) hS_le
  exact lt_of_lt_of_le hchk.2 (Nat.mul_le_mul_left _ h2_le)

private theorem checkHetRange_sound {m A klo len : ℕ}
    (hchk : checkHetRange m A klo len = true) :
    ∀ k, klo ≤ k → k < klo + len → checkOneHetK m A k = true := by
  induction len with
  | zero => intro k h1 h2; omega
  | succ len ih =>
    simp only [checkHetRange, Bool.and_eq_true] at hchk
    intro k h1 h2
    by_cases hlast : k = klo + len
    · rw [hlast]; exact hchk.1
    · exact ih hchk.2 k h1 (by omega)

-- All 10 heterogeneous [MJ2B] kernel certificates (0 axioms, threshold-safe pow128_56!)
private theorem het_cert_m2_A3 : checkHetRange 2 3 6 4 = true := by decide
private theorem het_cert_m2_A5 : checkHetRange 2 5 10 7 = true := by decide
private theorem het_cert_m2_A6 : checkHetRange 2 6 12 17 = true := by decide
private theorem het_cert_m2_A7 : checkHetRange 2 7 14 27 = true := by decide
private theorem het_cert_m2_A8 : checkHetRange 2 8 16 131 = true := by decide
private theorem het_cert_m3_A4 : checkHetRange 3 4 12 3 = true := by decide
private theorem het_cert_m3_A5 : checkHetRange 3 5 15 2 = true := by decide
private theorem het_cert_m3_A6 : checkHetRange 3 6 18 11 = true := by decide
private theorem het_cert_m3_A7 : checkHetRange 3 7 21 20 = true := by decide
private theorem het_cert_m3_A8 : checkHetRange 3 8 24 70 = true := by decide

/-- Helper: `3 ^ k < 2 ^ S` for any `HetWaveCircuitPlus 3 1 m x a d`. -/
private theorem het_collatz_pow3_lt_pow2 {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hw : HetWaveCircuitPlus 3 1 m x a d) :
    3 ^ sumPref56 a m < 2 ^ sumPref56 (fun j => a j - 1 + d j) m := by
  have hstep : ∀ j < m, 3 ^ a j * x j < 2 ^ (a j - 1 + d j) * x ((j + 1) % m) := by
    intro j hj
    have hwj := hw.2.1 j hj
    simp only [show (3 - 2 : ℕ) = 1 by decide, one_mul, mul_one] at hwj
    have haj : 1 ≤ a j := (hw.1 j hj).1
    have h2lt3 : 2 ^ a j < 3 ^ a j := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hle : ∀ j < m, 3 ^ a j * x j ≤ 2 ^ (a j - 1 + d j) * x ((j + 1) % m) :=
    fun j hj => le_of_lt (hstep j hj)
  have hpos : ∀ j < m, 0 < 2 ^ (a j - 1 + d j) * x ((j + 1) % m) := by
    intro j hj
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by have := (hw.1 ((j + 1) % m) (Nat.mod_lt _ (by omega))).2.2.1; omega)
  have hprod := prodPref56_lt_of_exists m hle hpos ⟨0, hm, hstep 0 hm⟩
  rw [prodPref56_mul, prodPref56_mul, prodPref56_pow, prodPref56_pow,
    prodPref56_shift_cyclic x hm] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

private theorem het_horizon_kill {m A khi : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hA1 : 1 ≤ A)
    (hw : HetWaveCircuitPlus 3 1 m x a d)
    (hgeA : ∀ j < m, A ≤ a j)
    (hcert : checkHetRange m A (m * A) (khi + 1 - m * A) = true) :
    khi + 1 ≤ sumPref56 a m := by
  have hk_lo : m * A ≤ sumPref56 a m := by
    rw [← sumPref56_const A m]
    exact sumPref56_le m hgeA
  by_contra hlt
  have hchk := checkHetRange_sound hcert (sumPref56 a m) hk_lo (by omega)
  have hS_gt := het_collatz_pow3_lt_pow2 hm hw
  have hcontra := checkOneHetK_sound hchk hS_gt
  have hclt : 1 < 1 * 2 ^ A := by
    have : 2 ≤ 2 ^ A := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hA1)
    omega
  have hlock := (universal_t_lifted_heterogeneous_all_m_product_monotonicity_lock
    (q := 3) (c := 1) (m := m) (A := A) (T := 1) (x := x) (a := a) (d := d)
    (by decide) (by decide) hm hA1 (by decide) hclt).2.2 rfl hw hgeA
  omega

/-- **Theorem 2 (All `10` Unconditional Heterogeneous `[MJ2B]` Kill Horizons for `3x + 1` —
ZERO Balanced `a_0 = a_1` Restriction!)**:
For EVERY heterogeneous `3x + 1` `m`-circuit (`HetWaveCircuitPlus 3 1 m x a d`, arbitrary `a_j ≥ A`),
with `k := sumPref56 a m`:
- **`m = 2`**: `A = 3 ⇒ 10 ≤ k`; `A = 5 ⇒ 17 ≤ k`; `A = 6 ⇒ 29 ≤ k`; `A = 7 ⇒ 41 ≤ k`; **`A = 8 ⇒ 147 ≤ k`**!
- **`m = 3`**: `A = 4 ⇒ 15 ≤ k`; `A = 5 ⇒ 17 ≤ k`; `A = 6 ⇒ 29 ≤ k`; `A = 7 ⇒ 41 ≤ k`; **`A = 8 ⇒ 94 ≤ k`**! -/
theorem collatz_heterogeneous_m2_and_m3_unconditional_kill_horizons
    {m : ℕ} {x a d : ℕ → ℕ}
    (hw : HetWaveCircuitPlus 3 1 m x a d) :
    let k := sumPref56 a m
    (m = 2 →
      ((∀ j < 2, 3 ≤ a j) → 10 ≤ k) ∧
      ((∀ j < 2, 5 ≤ a j) → 17 ≤ k) ∧
      ((∀ j < 2, 6 ≤ a j) → 29 ≤ k) ∧
      ((∀ j < 2, 7 ≤ a j) → 41 ≤ k) ∧
      ((∀ j < 2, 8 ≤ a j) → 147 ≤ k)) ∧
    (m = 3 →
      ((∀ j < 3, 4 ≤ a j) → 15 ≤ k) ∧
      ((∀ j < 3, 5 ≤ a j) → 17 ≤ k) ∧
      ((∀ j < 3, 6 ≤ a j) → 29 ≤ k) ∧
      ((∀ j < 3, 7 ≤ a j) → 41 ≤ k) ∧
      ((∀ j < 3, 8 ≤ a j) → 94 ≤ k)) := by
  dsimp only
  constructor
  · intro hm2; subst hm2
    exact ⟨
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m2_A3,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m2_A5,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m2_A6,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m2_A7,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m2_A8⟩
  · intro hm3; subst hm3
    exact ⟨
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m3_A4,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m3_A5,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m3_A6,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m3_A7,
      fun h => het_horizon_kill (by decide) (by decide) hw h het_cert_m3_A8⟩

/-! ## §3. Exact All-`q` Valley-Carry Congruence & Rational-Slope Coupled Average-Ascent Engine (`[MK2B]`) -/

/-- **Theorem 3 (Exact All-`q` Valley-Carry Congruence & Universal Rational-Slope Coupled
`2`-Adic/`q`-Adic Average-Ascent Engine — `[MK2B]` Generalization)**:
For ALL odd `q ≥ 3`, ALL `c ≥ 1`, ALL `m ≥ 1`, and ANY `HetWaveCircuitPlus q c m x a d`
(`k := sumPref56 a m`):
1. **3-Line Exact All-`q` Valley-Carry Congruence**:
   `∀ j < m, q ^ a j ∣ (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c)`.
2. **General-`q` Coupled `(A, d_min, T)` Average-Ascent Bound (`1 ≤ A, 1 ≤ d_min, 1 ≤ T, c < T * 2 ^ A`)**:
   Whenever `∀ j < m, A ≤ a j ∧ d_min ≤ d j ∧ T ≤ ((q - 2) * x j + c) / 2 ^ a j`:
   `q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ (k + m * (d_min - 1)) ≤ 2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k`.
3. **Universal All-`m` Rational-Slope Engine (`∀ p u, 1 ≤ u`)**:
   - Strict: `q ^ p * (2 ^ A * (T * q ^ A - c)) ^ u < 2 ^ (p + u * (d_min - 1)) * (q ^ A * (T * 2 ^ A - c)) ^ u → p * m < u * k`,
   - Non-strict: `q ^ p * (2 ^ A * (T * q ^ A - c)) ^ u ≤ 2 ^ (p + u * (d_min - 1)) * (q ^ A * (T * 2 ^ A - c)) ^ u → p * m ≤ u * k`! -/
theorem universal_all_q_valley_carry_congruence_and_coupled_average_ascent_rational_slope_engine
    {q c m : ℕ} {x a d : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hw : HetWaveCircuitPlus q c m x a d) :
    let k := sumPref56 a m
    (∀ j < m, q ^ a j ∣ (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c)) ∧
    (∀ A dmin T, 1 ≤ A → 1 ≤ dmin → 1 ≤ T → c < T * 2 ^ A →
      (∀ j < m, A ≤ a j) → (∀ j < m, dmin ≤ d j) →
      (∀ j < m, T ≤ ((q - 2) * x j + c) / 2 ^ a j) →
      (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ (k + m * (dmin - 1)) ≤
        2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) ∧
      (∀ p u, 1 ≤ u →
        (q ^ p * (2 ^ A * (T * q ^ A - c)) ^ u <
          2 ^ (p + u * (dmin - 1)) * (q ^ A * (T * 2 ^ A - c)) ^ u → p * m < u * k) ∧
        (q ^ p * (2 ^ A * (T * q ^ A - c)) ^ u ≤
          2 ^ (p + u * (dmin - 1)) * (q ^ A * (T * 2 ^ A - c)) ^ u → p * m ≤ u * k))) := by
  dsimp only
  set k := sumPref56 a m
  constructor
  · -- Part 1: 3-line exact all-q valley-carry congruence!
    intro j hj
    have haj : 1 ≤ a j := (hw.1 j hj).1
    have hdj : 1 ≤ d j := (hw.1 j hj).2.1
    have hwj := hw.2.1 j hj
    have h2ltq : 2 ^ a j < q ^ a j := Nat.pow_lt_pow_left (by omega) (by omega)
    have hsub : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
    have hpow : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
      rw [← pow_add, show a j - 1 + d j = a j + (d j - 1) by omega]
    have hprod_eq : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) =
        q ^ a j * ((q - 2) * x j + c) := by
      calc 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c)
          = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ a j * c := by rw [hpow]; ring
        _ = q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c := by rw [hwj]
        _ = q ^ a j * ((q - 2) * x j) + ((q ^ a j - 2 ^ a j) * c + 2 ^ a j * c) := by ring
        _ = q ^ a j * ((q - 2) * x j) + q ^ a j * c := by rw [hsub]
        _ = q ^ a j * ((q - 2) * x j + c) := by ring
    have hdvd_prod : q ^ a j ∣ 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) :=
      ⟨(q - 2) * x j + c, hprod_eq⟩
    have hcop : Nat.Coprime (q ^ a j) (2 ^ a j) := ((odd_coprime_two_56 hqodd).symm).pow _ _
    exact hcop.dvd_of_dvd_mul_left hdvd_prod
  · -- Parts 2 & 3: Coupled average-ascent bound & rational-slope engine!
    intro A dmin T hA1 hdmin1 hT1 hclt hgeA hged hgeT
    have hS_ge : k + m * (dmin - 1) ≤ sumPref56 (fun j => a j - 1 + d j) m := by
      have h1 : sumPref56 (fun j => a j + (dmin - 1)) m ≤ sumPref56 (fun j => a j - 1 + d j) m :=
        sumPref56_le m (fun j hj => by have := (hw.1 j hj).1; have := hged j hj; omega)
      rw [sumPref56_add_fun, sumPref56_const] at h1
      exact h1
    have hhet := (universal_t_lifted_heterogeneous_all_m_product_monotonicity_lock
      hq3 hc hm hA1 hT1 hclt).2.1 hw hgeA hgeT
    have hcoupled : q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ (k + m * (dmin - 1)) ≤
        2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS_ge)) hhet.1
    refine ⟨hcoupled, ?_⟩
    intro p u hu1
    -- Raise hcoupled to power u:
    -- ((q^A * (T * 2^A - c))^u)^m * 2^(u*k + m*u*(dmin - 1)) <= ((2^A * (T * q^A - c))^u)^m * q^(u*k)!
    have hpow_u :
        ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) ≤
        ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * q ^ (u * k) := by
      have h1 := Nat.pow_le_pow_left hcoupled u
      have hlhs : (q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ (k + m * (dmin - 1))) ^ u =
          ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_pow (q ^ A), mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        · congr 1
          · rw [show m * A * u = A * (u * m) by ring]
          · rw [show m * u = u * m by ring]
        · rw [show (k + m * (dmin - 1)) * u = u * k + m * (u * (dmin - 1)) by ring]
      have hrhs : (2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ k) ^ u =
          ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * q ^ (u * k) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_pow (2 ^ A), mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        · congr 1
          · rw [show m * A * u = A * (u * m) by ring]
          · rw [show m * u = u * m by ring]
        · rw [show k * u = u * k by ring]
      rwa [hlhs, hrhs] at h1
    constructor
    · -- Strict: p * m < u * k
      intro hlt_scal
      by_contra hge
      have hle_pm : u * k ≤ p * m := by omega
      have h2q_diff : 2 ^ (p * m - u * k) ≤ q ^ (p * m - u * k) :=
        Nat.pow_le_pow_left (by omega) _
      have hq2_uk : q ^ (u * k) * 2 ^ (p * m) ≤ q ^ (p * m) * 2 ^ (u * k) := by
        calc q ^ (u * k) * 2 ^ (p * m)
            = q ^ (u * k) * (2 ^ (u * k) * 2 ^ (p * m - u * k)) := by
                rw [← pow_add, Nat.add_sub_of_le hle_pm]
          _ ≤ q ^ (u * k) * (2 ^ (u * k) * q ^ (p * m - u * k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2q_diff)
          _ = (q ^ (u * k) * q ^ (p * m - u * k)) * 2 ^ (u * k) := by ring
          _ = q ^ (p * m) * 2 ^ (u * k) := by rw [← pow_add, Nat.add_sub_of_le hle_pm]
      have hscal_m := Nat.pow_lt_pow_left hlt_scal (by omega : m ≠ 0)
      rw [mul_pow (q ^ p), mul_pow (2 ^ (p + u * (dmin - 1))), ← pow_mul q, ← pow_mul 2] at hscal_m
      have hexp : (p + u * (dmin - 1)) * m = p * m + m * (u * (dmin - 1)) := by ring
      rw [hexp, pow_add] at hscal_m
      have hchain :
          ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) <
          ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) := by
        calc ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m)
            ≤ ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * q ^ (u * k) * 2 ^ (p * m) :=
              Nat.mul_le_mul_right _ hpow_u
          _ = ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * (q ^ (u * k) * 2 ^ (p * m)) := by ring
          _ ≤ ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * (q ^ (p * m) * 2 ^ (u * k)) :=
              Nat.mul_le_mul_left _ hq2_uk
          _ = (q ^ (p * m) * ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m) * 2 ^ (u * k) := by ring
          _ < (2 ^ (p * m) * 2 ^ (m * (u * (dmin - 1))) * ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m) * 2 ^ (u * k) :=
              Nat.mul_lt_mul_of_pos_right hscal_m (Nat.pow_pos (by decide))
          _ = ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) := by
              rw [pow_add 2 (u * k)]; ring
      exact lt_irrefl _ hchain
    · -- Non-strict: p * m ≤ u * k
      intro hle_scal
      by_contra hgt
      have hlt_pm : u * k < p * m := by omega
      have h2q_diff : 2 ^ (p * m - u * k) < q ^ (p * m - u * k) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      have hq2_uk : q ^ (u * k) * 2 ^ (p * m) < q ^ (p * m) * 2 ^ (u * k) := by
        calc q ^ (u * k) * 2 ^ (p * m)
            = q ^ (u * k) * (2 ^ (u * k) * 2 ^ (p * m - u * k)) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt_pm)]
          _ < q ^ (u * k) * (2 ^ (u * k) * q ^ (p * m - u * k)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h2q_diff (Nat.pow_pos (by decide)))
                (Nat.pow_pos (by omega))
          _ = (q ^ (u * k) * q ^ (p * m - u * k)) * 2 ^ (u * k) := by ring
          _ = q ^ (p * m) * 2 ^ (u * k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt_pm)]
      have h2ltqA : 2 ^ A < q ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
      have hqgtA : c < T * q ^ A := lt_trans hclt (Nat.mul_lt_mul_of_pos_left h2ltqA (by omega))
      have hpos_coeff : 0 < ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m :=
        Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)))
      have hscal_m := Nat.pow_le_pow_left hle_scal m
      rw [mul_pow (q ^ p), mul_pow (2 ^ (p + u * (dmin - 1))), ← pow_mul q, ← pow_mul 2] at hscal_m
      have hexp : (p + u * (dmin - 1)) * m = p * m + m * (u * (dmin - 1)) := by ring
      rw [hexp, pow_add] at hscal_m
      have hchain :
          ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) <
          ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) := by
        calc ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m)
            ≤ ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * q ^ (u * k) * 2 ^ (p * m) :=
              Nat.mul_le_mul_right _ hpow_u
          _ = ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * (q ^ (u * k) * 2 ^ (p * m)) := by ring
          _ < ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m * (q ^ (p * m) * 2 ^ (u * k)) :=
              Nat.mul_lt_mul_of_pos_left hq2_uk hpos_coeff
          _ = (q ^ (p * m) * ((2 ^ A * (T * q ^ A - c)) ^ u) ^ m) * 2 ^ (u * k) := by ring
          _ ≤ (2 ^ (p * m) * 2 ^ (m * (u * (dmin - 1))) * ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m) * 2 ^ (u * k) :=
              Nat.mul_le_mul_right _ hscal_m
          _ = ((q ^ A * (T * 2 ^ A - c)) ^ u) ^ m * 2 ^ (u * k + m * (u * (dmin - 1))) * 2 ^ (p * m) := by
              rw [pow_add 2 (u * k)]; ring
      exact lt_irrefl _ hchain

/-! ## §4. Coupled `mod 9` (`5`-Tier) & `mod 27` (`4`-Tier, up to `30 m < k`!) Average-Ascent Floors -/

private theorem dvd_mod_step_56 {M a b : ℕ} (hdvd : M ∣ (a * b + 1)) :
    (a * (b % M) + 1) % M = 0 := by
  have h0 : (a * b + 1) % M = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod, Nat.mul_mod] at h0 ⊢
  rwa [Nat.mod_mod]

private theorem mod9_d_ge_of_set (S : List ℕ) (dmin : ℕ)
    (hchk : ∀ r < 9, r ∈ S → ∀ d < dmin, 2 ≤ d → (2 ^ (d - 1) * r + 1) % 9 ≠ 0)
    {x d : ℕ} (hd2 : 2 ≤ d) (hr : x % 9 ∈ S) (hdvd : 9 ∣ (2 ^ (d - 1) * x + 1)) :
    dmin ≤ d := by
  by_contra hlt
  exact hchk (x % 9) (Nat.mod_lt _ (by decide)) hr d (by omega) hd2 (dvd_mod_step_56 hdvd)

private theorem mod27_d_ge_of_set (S : List ℕ) (dmin : ℕ)
    (hchk : ∀ r < 27, r ∈ S → ∀ d < dmin, 2 ≤ d → (2 ^ (d - 1) * r + 1) % 27 ≠ 0)
    {x d : ℕ} (hd2 : 2 ≤ d) (hr : x % 27 ∈ S) (hdvd : 27 ∣ (2 ^ (d - 1) * x + 1)) :
    dmin ≤ d := by
  by_contra hlt
  exact hchk (x % 27) (Nat.mod_lt _ (by decide)) hr d (by omega) hd2 (dvd_mod_step_56 hdvd)

/-- **Theorem 4 (Coupled `mod 9` `5`-Tier & Brand-New `mod 27` `4`-Tier Average-Ascent Floors for
`3x + 1` — ALL `m ≥ 1`, ARBITRARY Heterogeneous `a_j ≥ A`, ZERO Balanced Restriction!)**:
For EVERY `m ≥ 1` and EVERY heterogeneous `3x + 1` `m`-circuit (`HetWaveCircuitPlus 3 1 m x a d`,
`∀ j < m, 2 ≤ d j`, `k := sumPref56 a m`):
1. **`mod 9` `5`-Tier Nested Filtration (`∀ j < m, 2 ≤ a j`)**:
   - `{1, 2, 5, 7, 8} mod 9` `⇒ (∀ j < m, 3 ≤ d j) ∧ 3 * m ≤ k`,
   - `{1, 5, 7, 8} mod 9` `⇒ (∀ j < m, 4 ≤ d j) ∧ 4 * m < k ∧ 14 * m < 3 * k`,
   - `{5, 7, 8} mod 9` `⇒ (∀ j < m, 5 ≤ d j) ∧ 6 * m < k ∧ 32 * m < 5 * k`,
   - `{7, 8} mod 9` `⇒ (∀ j < m, 6 ≤ d j) ∧ 8 * m < k`,
   - `{8} mod 9` `⇒ (∀ j < m, 7 ≤ d j) ∧ 9 * m < k ∧ 59 * m < 6 * k`
     (AND when `∀ j < m, 3 ≤ a j`: **`10 * m < k`**, forcing `11 ≤ k` at `m = 1`!).
2. **Complete `[ML2B]` `mod 27` `6`-Tier Nested Filtration (`∀ j < m, 3 ≤ a j`)**:
   - `17/18` classes (`x j % 27 ≠ 13`) `⇒ (∀ j < m, 3 ≤ d j) ∧ 3 * m < k`,
   - `12/18` classes `⇒ (∀ j < m, 8 ≤ d j) ∧ 11 * m < k`,
   - `9/18` classes `⇒ (∀ j < m, 11 ≤ d j) ∧ 16 * m < k`,
   - `6/18` classes `⇒ (∀ j < m, 14 ≤ d j) ∧ 21 * m < k`,
   - `3/18` classes (`{23, 25, 26}`) `⇒ (∀ j < m, 17 ≤ d j) ∧ 27 * m < k`,
   - **`{26} mod 27` (`x j % 27 = 26`) `⇒ (∀ j < m, 19 ≤ d j) ∧ 30 * m < k`** (`∀ m ≥ 1`!)! -/
theorem collatz_coupled_mod9_five_tier_and_mod27_four_tier_average_ascent_floors
    {m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hw : HetWaveCircuitPlus 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    let k := sumPref56 a m
    -- 1. All 5 nested mod 9 tiers (a_j >= 2, plus a_j >= 3 for {8})
    ((∀ j < m, 2 ≤ a j) →
      ((∀ j < m, x j % 9 ∈ ([1, 2, 5, 7, 8] : List ℕ)) → (∀ j < m, 3 ≤ d j) ∧ 3 * m ≤ k) ∧
      ((∀ j < m, x j % 9 ∈ ([1, 5, 7, 8] : List ℕ)) → (∀ j < m, 4 ≤ d j) ∧ 4 * m < k ∧ 14 * m < 3 * k) ∧
      ((∀ j < m, x j % 9 ∈ ([5, 7, 8] : List ℕ)) → (∀ j < m, 5 ≤ d j) ∧ 6 * m < k ∧ 32 * m < 5 * k) ∧
      ((∀ j < m, x j % 9 ∈ ([7, 8] : List ℕ)) → (∀ j < m, 6 ≤ d j) ∧ 8 * m < k) ∧
      ((∀ j < m, x j % 9 = 8) → (∀ j < m, 7 ≤ d j) ∧ 9 * m < k ∧ 59 * m < 6 * k)) ∧
    -- 2. All 6 nested [ML2B] mod 27 tiers + {8} mod 9 at A = 3 (a_j >= 3)
    ((∀ j < m, 3 ≤ a j) →
      ((∀ j < m, x j % 9 = 8) → (∀ j < m, 7 ≤ d j) ∧ 10 * m < k) ∧
      ((∀ j < m, x j % 27 ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 26] : List ℕ)) →
        (∀ j < m, 3 ≤ d j) ∧ 3 * m < k) ∧
      ((∀ j < m, x j % 27 ∈ ([1, 2, 4, 7, 11, 14, 17, 19, 22, 23, 25, 26] : List ℕ)) →
        (∀ j < m, 8 ≤ d j) ∧ 11 * m < k) ∧
      ((∀ j < m, x j % 27 ∈ ([7, 11, 14, 17, 19, 22, 23, 25, 26] : List ℕ)) →
        (∀ j < m, 11 ≤ d j) ∧ 16 * m < k) ∧
      ((∀ j < m, x j % 27 ∈ ([11, 19, 22, 23, 25, 26] : List ℕ)) →
        (∀ j < m, 14 ≤ d j) ∧ 21 * m < k) ∧
      ((∀ j < m, x j % 27 ∈ ([23, 25, 26] : List ℕ)) →
        (∀ j < m, 17 ≤ d j) ∧ 27 * m < k) ∧
      ((∀ j < m, x j % 27 = 26) → (∀ j < m, 19 ≤ d j) ∧ 30 * m < k)) := by
  dsimp only
  set k := sumPref56 a m
  have heng := universal_all_q_valley_carry_congruence_and_coupled_average_ascent_rational_slope_engine
    (q := 3) (c := 1) (m := m) (x := x) (a := a) (d := d) (by decide) (by decide) (by decide) hm hw
  have hT1 : ∀ j < m, 1 ≤ ((3 - 2) * x j + 1) / 2 ^ a j := by
    intro j hj
    have hdvd := hw.2.2 j hj
    have heq : (3 - 2) * x j + 1 = 2 ^ a j * (((3 - 2) * x j + 1) / 2 ^ a j) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hpos : 0 < (3 - 2) * x j + 1 := by omega
    by_contra h0
    have htz : ((3 - 2) * x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [htz, mul_zero] at heq; omega
  have hdvd9 : (∀ j < m, 2 ≤ a j) → ∀ j < m, 9 ∣ (2 ^ (d j - 1) * x ((j + 1) % m) + 1) := by
    intro ha2 j hj
    have h := heng.1 j hj
    simp only [show (3 - 2 : ℕ) = 1 by decide, one_mul] at h
    have h9 : 9 ∣ 3 ^ a j := by
      have : 3 ^ 2 ∣ 3 ^ a j := Nat.pow_dvd_pow 3 (ha2 j hj)
      simpa only [show (3 ^ 2 : ℕ) = 9 by decide] using this
    exact dvd_trans h9 h
  have hdvd27 : (∀ j < m, 3 ≤ a j) → ∀ j < m, 27 ∣ (2 ^ (d j - 1) * x ((j + 1) % m) + 1) := by
    intro ha3 j hj
    have h := heng.1 j hj
    simp only [show (3 - 2 : ℕ) = 1 by decide, one_mul] at h
    have h27 : 27 ∣ 3 ^ a j := by
      have : 3 ^ 3 ∣ 3 ^ a j := Nat.pow_dvd_pow 3 (ha3 j hj)
      simpa only [show (3 ^ 3 : ℕ) = 27 by decide] using this
    exact dvd_trans h27 h
  constructor
  · -- Part 1: mod 9 5-tier filtration (A = 2)
    intro ha2
    have h9 := hdvd9 ha2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hS
      have hged : ∀ j < m, 3 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [1, 2, 5, 7, 8] 3 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h9 j hj)
      have hsl := (heng.2 2 3 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 3 1 (by decide)
      have h3m := hsl.2 (by decide)
      exact ⟨hged, by simpa only [one_mul] using h3m⟩
    · intro hS
      have hged : ∀ j < m, 4 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [1, 5, 7, 8] 4 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h9 j hj)
      have hsl1 := (heng.2 2 4 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 4 1 (by decide)
      have hsl2 := (heng.2 2 4 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 14 3 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl1.1 (by decide), hsl2.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 5 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [5, 7, 8] 5 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h9 j hj)
      have hsl1 := (heng.2 2 5 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 6 1 (by decide)
      have hsl2 := (heng.2 2 5 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 32 5 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl1.1 (by decide), hsl2.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 6 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [7, 8] 6 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h9 j hj)
      have hsl1 := (heng.2 2 6 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 8 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl1.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 7 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [8] 7 (by decide) (hd2 j hj)
          (by simp [hS ((j + 1) % m) (Nat.mod_lt _ (by omega))]) (h9 j hj)
      have hsl1 := (heng.2 2 7 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 9 1 (by decide)
      have hsl2 := (heng.2 2 7 1 (by decide) (by decide) (by decide) (by decide) ha2 hged hT1).2 59 6 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl1.1 (by decide), hsl2.1 (by decide)⟩
  · -- Part 2: All 6 nested [ML2B] mod 27 tiers + {8} mod 9 at A = 3!
    intro ha3
    have ha2 : ∀ j < m, 2 ≤ a j := fun j hj => le_trans (by decide) (ha3 j hj)
    have h9 := hdvd9 ha2
    have h27 := hdvd27 ha3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hS
      have hged : ∀ j < m, 7 ≤ d j := fun j hj =>
        mod9_d_ge_of_set [8] 7 (by decide) (hd2 j hj)
          (by simp [hS ((j + 1) % m) (Nat.mod_lt _ (by omega))]) (h9 j hj)
      have hsl := (heng.2 3 7 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 10 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 3 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 26] 3 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h27 j hj)
      have hsl := (heng.2 3 3 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 3 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 8 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [1, 2, 4, 7, 11, 14, 17, 19, 22, 23, 25, 26] 8 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h27 j hj)
      have hsl := (heng.2 3 8 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 11 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 11 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [7, 11, 14, 17, 19, 22, 23, 25, 26] 11 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h27 j hj)
      have hsl := (heng.2 3 11 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 16 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 14 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [11, 19, 22, 23, 25, 26] 14 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h27 j hj)
      have hsl := (heng.2 3 14 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 21 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 17 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [23, 25, 26] 17 (by decide) (hd2 j hj)
          (hS ((j + 1) % m) (Nat.mod_lt _ (by omega))) (h27 j hj)
      have hsl := (heng.2 3 17 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 27 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩
    · intro hS
      have hged : ∀ j < m, 19 ≤ d j := fun j hj =>
        mod27_d_ge_of_set [26] 19 (by decide) (hd2 j hj)
          (by simp [hS ((j + 1) % m) (Nat.mod_lt _ (by omega))]) (h27 j hj)
      have hsl := (heng.2 3 19 1 (by decide) (by decide) (by decide) (by decide) ha3 hged hT1).2 30 1 (by decide)
      exact ⟨hged, by simpa only [one_mul] using hsl.1 (by decide)⟩

/-! ## §5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Theorem 5 (Mandatory 4-Way Sharp Falsification of `[MJ2B]` Heterogeneous Monotonicity &
`[MK2B]` Coupled `mod 9` / `mod 27` Average-Ascent Floors across `5x + 1`, `3x - 1`, Affine
`3x + 5`, and `ℤ_{(2)} {5/7, 11/7}`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **`5x + 1` Sharp Witnesses**:
   - `{1, 3}` (`m = 1, A = 2, k = 2, S = 5`): LITERAL EQUALITY `5^2 * (2^2 - 1) * 2^5 == 2^2 * (5^2 - 1) * 5^2 == 2400`!
   - `{17, 43, 27}` (heterogeneous `m = 2, a = (2, 1), A = 1, k = 3, S = 7`): `5^2 * 1 * 2^7 = 3200 < 8000 = 2^2 * 4^2 * 5^3`!
   - `{13, 33, 83}` (`m = 1, A = 3, T = 5`): LITERAL EQUALITY `5^3 * (5*2^3 - 1) * 2^7 == 2^3 * (5*5^3 - 1) * 5^3 == 624000`!
2. **`3x - 1` Sharp Reversals**:
   - `{5, 7}` (`5 ≡ 5 mod 9 ∈ {5, 7, 8}`, `a = 2, d = 2, k = 2, m = 1`): `5 * 2 < 32 * 1` (reverses `32 m < 5 k`!),
   - `{17..91}` (heterogeneous `m = 2, a = (4, 3), k = 7, S = 11`): `2^11 = 2048 < 2187 = 3^7`!
3. **Affine `3x + 5 {23, 37, 29}`**: `23 ≡ 5 mod 9`, `2^1 * 37 = 3 * 23 + 5`, `2^2 * 29 = 3 * 37 + 5`, `2^2 * 23 = 3 * 29 + 5` (`c = 5` breaks `c = 1`!).
4. **`ℤ_{(2)} {5/7, 11/7}`**: `5/7 ≡ 2 (mod 9)` (`7 * 2 ≡ 5 mod 9`), `2 * 11 = 3 * 5 + 7`, `8 * 5 = 3 * 11 + 7`, `k = 2 < 3 * 1`, AND `[MJ2B]` reverses `3^2 * 3 * 2^4 = 432 > 288 = 2^2 * 8 * 3^2` (proving the integer `ℕ` floor `x ≥ 2^a - 1` is sharp!)! -/
theorem falsification_heterogeneous_monotonicity_and_coupled_mod9_mod27_four_way_witnesses :
    -- 1. 5x + 1 {1, 3} (LITERAL EQUALITY 2400 == 2400!), {17, 43, 27}, & {13, 33, 83} (T = 5 LITERAL EQUALITY!)
    (((5 : ℕ) ^ 2 * (2 ^ 2 - 1) * 2 ^ 5 = 2 ^ 2 * (5 ^ 2 - 1) * 5 ^ 2 ∧
        (5 : ℕ) ^ 2 * (2 ^ 2 - 1) * 2 ^ 5 = 2400) ∧
     ((5 : ℕ) ^ 2 * (2 ^ 1 - 1) ^ 2 * 2 ^ 7 < 2 ^ 2 * (5 ^ 1 - 1) ^ 2 * 5 ^ 3) ∧
     ((5 : ℕ) ^ 3 * (5 * 2 ^ 3 - 1) * 2 ^ 7 = 2 ^ 3 * (5 * 5 ^ 3 - 1) * 5 ^ 3)) ∧
    -- 2. 3x - 1 {5, 7} & {17..91}
    (((2 : ℕ) ^ 1 * 7 = 3 * 5 - 1 ∧ (2 : ℕ) ^ 2 * 5 = 3 * 7 - 1 ∧
        (5 : ℕ) % 9 = 5 ∧ 5 * 2 < 32 * 1) ∧
     ((2 : ℕ) ^ 11 < 3 ^ 7)) ∧
    -- 3. Affine 3x + 5 {23, 37, 29}
    ((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧
      (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧ (23 : ℕ) % 9 = 5) ∧
    -- 4. Z_(2) {5/7, 11/7}
    ((2 : ℕ) ^ 1 * 11 = 3 * 5 + 7 ∧ (2 : ℕ) ^ 3 * 5 = 3 * 11 + 7 ∧
      (7 * 2 : ℕ) % 9 = 5 ∧ (2 : ℕ) < 3 * 1 ∧
      (2 : ℕ) ^ 2 * (3 ^ 2 - 1) * 3 ^ 2 < 3 ^ 2 * (2 ^ 2 - 1) * 2 ^ 4) := by
  decide

end UniversalHeterogeneousProductMonotonicityAndCoupledAverageAscent

end
