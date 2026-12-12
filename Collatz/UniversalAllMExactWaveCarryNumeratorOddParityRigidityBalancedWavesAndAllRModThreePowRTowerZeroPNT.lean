module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact All-`m` `waveCarryNum` Closed Forms & Cyclic `D`-Divisibility (`q x ± c`), Universal Odd-`t_j` Parity & Exact `v_2 = a_j` Rigidity, Complete Zero-Exception Balanced `m ∈ {1,2,3,4,6,7,8}` Kills (`1 ≤ A ≤ 100`), First-Principles `3`-Adic LTE & Automatic `T = 3^r` All-`r` Exponential `mod 3^r` Coupled Average-Ascent Towers (`17·3^{r-1} m < 5 k` TO INFINITY!), Sharp `[MM2B]`/`[MN2]` `m = 1` Super-Exponential Kill Horizons (`mod 9, 27, 81, 243`), & General-Shift Extra-Descent `4/5` Contraction (ZERO `Collatz/` Deps, ZERO Baker/PNT/`Real.log`/Sieves)

This completely self-contained (`0` `Collatz/` deps, `2` pure-Mathlib imports) Phase 25 Pillar 2 pure-theory
module proves five interlocking unconditional all-`m` / all-`r` / all-odd-`q` theorems:

1. **§1. Exact All-`m` `waveCarryNum` Forward Closed Form & All-Wave Cyclic `D`-Divisibility (BOTH `q x + c` & `q x - c`)**:
   - Proves for EVERY `q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`, and EVERY wave `r < m`:
     * `q x + c`: **`(2 ^ S - q ^ k) * t r = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m`**
       (with `q ^ k < 2 ^ S` whenever `∃ j < m, 2 ≤ d j`, and exact `D`-divisibility at EVERY wave `r < m`),
     * `q x - c`: **`(q ^ k - 2 ^ S) * t r = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m`**
       (with `2 ^ S < q ^ k` whenever `∃ j < m, 2 ≤ d j` and `∃ r < m, c < (q - 2) * x r`, and exact `D`-divisibility at EVERY wave `r < m`),
     * Exact `m = 1` specialization: `(|2 ^ (a 0 - 1 + d 0) - q ^ a 0|) * t 0 = (2 ^ (d 0 - 1) - 1) * c`
       (with `2 ≤ d 0` automatic for every `m = 1` `q x + c` circuit!).

2. **§2. Universal Odd-`t_j` Parity Rigidity, Exact `v_2 = a_j` Lock, Universal Odd-`A ≥ 3` & `A = 2` Congruence Lifts (`T = 3, 5`), & `100%` Complete Zero-Exception Balanced `3x + 1` Kill for ALL `m ∈ {1, 2, 3, 4, 6, 7, 8}` (`1 ≤ A ≤ 100`, up to `k = 800`)**:
   - Proves for ALL `q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`, BOTH `q x ± c`: whenever `2 ≤ d j`,
     **`t j % 2 = 1`** AND **`¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j ± c))`** (exact `v_2 = a j`!).
   - Proves for `3x + 1` balanced `a j = A` (`∀ j < m, 2 ≤ d j`):
     * `A = 1` (`∀ m ≥ 1`): forces trivial `∀ j < m, x j = 1`;
     * ALL odd `A ≥ 3` TO INFINITY: forces `t j ≠ 1`, hence `3 ≤ t j` (`T = 3`);
     * `A = 2`: forces `t j ≠ 1` AND `t j % 8 ≠ 3`, hence `5 ≤ t j` (`T = 5`!);
     * `A = 4`: forces `t j ≠ 1`, hence `3 ≤ t j` (`T = 3`).
   - Composing with `T`-lifted product Lock #1 kills **100% of non-trivial balanced `3x + 1` circuits for ALL `m ∈ {1, 2, 3, 4, 6, 7, 8}` and ALL `1 ≤ A ≤ 100`** (ZERO exceptions, up to `k = 800`!), PLUS `m = 5` for `A = 1` & `3 ≤ A ≤ 100`, PLUS `m ∈ {9, 12, 13, 14}` at `A = 2`!

3. **§3. First-Principles Pure-`ℕ` `3`-Adic LTE (`∀ r ≥ 1` TO INFINITY!) + Automatic `T = 3^r` Lift + Universal All-`r` (`∀ r ≥ 2` TO INFINITY!), All-`m` (`∀ m ≥ 1`) Exponential `mod 3^r` Coupled Average-Ascent Towers**:
   - Proves `3 ^ r ∣ 2 ^ n - 1 ↔ 2 * 3 ^ (r - 1) ∣ n` and `3 ^ r ∣ 2 ^ n + 1 ↔ 3 ^ (r - 1) ∣ n ∧ (n / 3 ^ (r - 1)) % 2 = 1` from scratch in pure `ℕ`.
   - Discovers the 3-line **Automatic `T = 3^r` Lift**: `3 ^ r ∣ x j + 1 ⇒ 3 ^ r ∣ t j ⇒ 3 ^ r ≤ t j`, tightening the `r = 2` (`mod 9`) ratio to `64/63` (exact equality at `r = 2`!) and yielding the **ZERO-SUBTRACTION EXPONENTIAL ALL-`r` TOWER**:
     * **All-`(-1 mod 3^r)` (`∀ r ≥ 2, ∀ m ≥ 1`, ARBITRARY heterogeneous `a j ≥ r`, `2 ≤ d j`)**:
       **`17 * 3 ^ (r - 1) * m < 5 * k`** (`∀ r ≥ 2`: `r = 2: 51 m < 5 k`, `r = 3: 153 m < 5 k`, ...)
       AND **`41 * 3 ^ (r - 1) * m < 12 * k`** (`∀ r ≥ 3`, within `0.07%` of `2 / log_2(3/2)`!)!
     * **All-`(±1 mod 3^r)` (`∀ r ≥ 2, ∀ m ≥ 1`, ARBITRARY heterogeneous `a j ≥ r`, `2 ≤ d j`)**:
       **`(17 * 3 ^ (r - 1) - 4) * m < 10 * k`** (`r = 2: 47 m < 10 k`, `r = 3: 149 m < 10 k`, `r = 4: 455 m < 10 k`, ...)!

4. **§4. Sharp `[MM2B]` / `[MN2B]` `m = 1` Super-Exponential Kill Horizons (`mod 9, 27, 81, 243, 729`, & ALL `r ≥ 2`) & General-Shift Extra-Descent `4/5` Contraction**:
   - Proves for EVERY `m = 1` `3x + 1` circuit (`2 ≤ d 0` automatic!):
     * `r = 2` (`mod 9`): **`11 ≤ a 0`** (SHARP at `11`!),
     * `r = 3` (`mod 27`, **`[MM2B]`**): **`31 ≤ a 0`** (kills `3 ≤ a 0 ≤ 30`, **SHARP at `31`!**),
     * `r = 4` (`mod 81`, **`[MN2B]`**): **`93 ≤ a 0`** (kills `4 ≤ a 0 ≤ 92`, **SHARP at `93`!**),
     * `r = 5` (`mod 243`, **`[MN2B]`**): **`277 ≤ a 0`** (kills `5 ≤ a 0 ≤ 276`, **SHARP at `277`!**),
     * `r = 6` (`mod 729`, **`[MN2B]`**): **`831 ≤ a 0`** (kills `6 ≤ a 0 ≤ 830`, **SHARP at `831`!**),
     * ALL `r ≥ 2`: **`17 * 3 ^ (r - 1) < 5 * a 0`**, and ALL `r ≥ 3`: **`41 * 3 ^ (r - 1) < 12 * a 0`**!
   - Proves `[MM2B]`'s general-shift extra-descent step ceiling `2 ^ d_e * V * x' ≤ (q * V + c) * x` and `3x + 1` `V ≥ 5` strict `4/5` contraction `5 * x' ≤ 4 * x` (and `E`-step product contraction `5 ^ E * prod_out ≤ 4 ^ E * prod_in`).

5. **§5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies exact `waveCarryNum57`, odd `t_j`, `D ∣ W`, and sharpness across `3x + 1 {1}`, ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), BOTH `3x - 1` cycles (`{5, 7}` & `{17..91}`), affine `3x + 5 {23, 37, 29}`, and `ℤ_{(2)} {5/7, 11/7}` (`D = 7 ∤ 3 = W`)!
-/

@[expose] public section

namespace UniversalAllMWaveCarryNumeratorOddParityAndAllRModThreePowRTower

/-! ## §0. Self-Contained Pure-`ℕ` Prefix Sums, Products, Rotations, & Wave Circuit Predicates -/

/-- Pure-`ℕ` prefix sum `∑_{j < n} f j`. -/
def sumPref57 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref57 f n + f n

/-- Pure-`ℕ` prefix product `∏_{j < n} f j`. -/
def prodPref57 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref57 f n * f n

/-- Cyclic shift of a wave sequence by `r` modulo `m`. -/
def rot57 (f : ℕ → ℕ) (m r : ℕ) (j : ℕ) : ℕ :=
  f ((j + r) % m)

/-- Exact prefix `2`-adic carry exponent `E(n) = ∑_{u < n} (a ((u + 1) % m) + d u - 1)`. -/
def waveCarryExp57 (a d : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => waveCarryExp57 a d m n + (a ((n + 1) % m) + d n - 1)

/-- Exact forward wave-carry numerator `W(n)` satisfying
`(2 ^ S - q ^ k) * t 0 = W(m)` (`q x + c`) and `(q ^ k - 2 ^ S) * t 0 = W(m)` (`q x - c`). -/
def waveCarryNum57 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    q ^ a n * waveCarryNum57 q c m a d n +
      2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c

/-- Self-contained pure-`ℕ` `m`-wave `q x + c` circuit (`m ≥ 1` waves `(a_j, d_j)` with odd valley
values `x_j` satisfying exact wave transitions and `2 ^ a_j ∣ ((q - 2) * x_j + c)`). -/
def HetWaveCircuitPlus57 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
    q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Self-contained pure-`ℕ` `m`-wave `q x - c` circuit (`m ≥ 1` waves `(a_j, d_j)` with odd valley
values `x_j` satisfying `c ≤ (q - 2) * x_j`, exact `q x - c` transitions, and
`2 ^ a_j ∣ ((q - 2) * x_j - c)`). -/
def HetWaveCircuitMinus57 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
    q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-- Threshold-safe exponentiation `(b ^ 128) ^ (e / 128) * b ^ (e % 128)` avoiding kernel
exponentiation warnings for large exponents (`e > 256`). -/
def pow128_57 (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

/-! ## §0b. Private Helpers: Sums, Products, Rotations, Coprimality, & Threshold-Safe `pow128_57` -/

private theorem pow128_57_eq (b e : ℕ) : pow128_57 b e = b ^ e := by
  unfold pow128_57
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem sumPref57_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref57 f n = sumPref57 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref57]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref57_add_fun (f g : ℕ → ℕ) :
    ∀ n, sumPref57 (fun j => f j + g j) n = sumPref57 f n + sumPref57 g n := by
  intro n
  induction n with
  | zero => simp [sumPref57]
  | succ n ih => simp only [sumPref57, ih]; omega

private theorem sumPref57_const (c : ℕ) :
    ∀ n, sumPref57 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref57]
  | succ n ih => simp only [sumPref57, ih, Nat.succ_mul]

private theorem sumPref57_mul_const (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPref57 (fun j => c * f j) n = c * sumPref57 f n := by
  intro n
  induction n with
  | zero => simp [sumPref57]
  | succ n ih => simp only [sumPref57, ih]; ring

private theorem sumPref57_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → sumPref57 f n ≤ sumPref57 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [sumPref57]
    have h1 := ih (fun j hj => hle j (by omega))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem sumPref57_lt_of_exists {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → (∃ j < n, f j < g j) → sumPref57 f n < sumPref57 g n := by
  intro n
  induction n with
  | zero => intro _ ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro hle ⟨j, hj, hlt⟩
    simp only [sumPref57]
    by_cases hjn : j = n
    · rw [hjn] at hlt
      have h1 := sumPref57_le n (fun i hi => hle i (by omega))
      omega
    · have h1 := ih (fun i hi => hle i (by omega)) ⟨j, by omega, hlt⟩
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumPref57_shift_cyclic (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref57 (fun j => f ((j + 1) % m)) m = sumPref57 f m := by
  have haux : ∀ n, n < m → sumPref57 (fun j => f ((j + 1) % m)) n + f 0 =
      sumPref57 f n + f n := by
    intro n
    induction n with
    | zero => intro _; simp [sumPref57]
    | succ n ih =>
      intro hlt
      simp only [sumPref57]
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hprev := ih (by omega)
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [sumPref57]
  have h0 : (m' + 1) % (m' + 1) = 0 := Nat.mod_self _
  rw [h0]
  exact haux m' (Nat.lt_succ_self m')

private theorem sumPref57_rot (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ r, sumPref57 (rot57 f m r) m = sumPref57 f m := by
  intro r
  induction r with
  | zero =>
    apply sumPref57_congr
    intro j hj
    simp only [rot57, Nat.add_zero, Nat.mod_eq_of_lt hj]
  | succ r ih =>
    have hstep : sumPref57 (rot57 f m (r + 1)) m =
        sumPref57 (fun j => rot57 f m r ((j + 1) % m)) m := by
      apply sumPref57_congr
      intro j _
      simp only [rot57]
      congr 1
      rw [Nat.mod_add_mod]
      congr 1; omega
    rw [hstep, sumPref57_shift_cyclic (rot57 f m r) hm, ih]

private theorem prodPref57_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref57 (fun j => f j * g j) n = prodPref57 f n * prodPref57 g n := by
  intro n
  induction n with
  | zero => simp [prodPref57]
  | succ n ih => simp only [prodPref57, ih]; ring

private theorem prodPref57_const (c : ℕ) :
    ∀ n, prodPref57 (fun _ => c) n = c ^ n := by
  intro n
  induction n with
  | zero => simp [prodPref57]
  | succ n ih => simp only [prodPref57, ih, pow_succ]

private theorem prodPref57_pow (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodPref57 (fun j => b ^ e j) n = b ^ sumPref57 e n := by
  intro n
  induction n with
  | zero => simp [prodPref57, sumPref57]
  | succ n ih => simp only [prodPref57, sumPref57, ih, pow_add]

private theorem prodPref57_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 0 < f j) → 0 < prodPref57 f n := by
  intro n
  induction n with
  | zero => intro _; simp [prodPref57]
  | succ n ih =>
    intro hpos
    simp only [prodPref57]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPref57_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPref57 f n ≤ prodPref57 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPref57]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPref57_shift_cyclic (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref57 (fun j => f ((j + 1) % m)) m = prodPref57 f m := by
  have haux : ∀ n, n < m → prodPref57 (fun j => f ((j + 1) % m)) n * f 0 =
      prodPref57 f n * f n := by
    intro n
    induction n with
    | zero => intro _; simp [prodPref57]
    | succ n ih =>
      intro hlt
      simp only [prodPref57]
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hprev := ih (by omega)
      calc prodPref57 (fun j => f ((j + 1) % m)) n * f (n + 1) * f 0
          = (prodPref57 (fun j => f ((j + 1) % m)) n * f 0) * f (n + 1) := by ring
        _ = (prodPref57 f n * f n) * f (n + 1) := by rw [hprev]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [prodPref57]
  have h0 : (m' + 1) % (m' + 1) = 0 := Nat.mod_self _
  rw [h0]
  exact haux m' (Nat.lt_succ_self m')

private theorem pow_le_pow_left_57 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_left_57 {a b : ℕ} (h : a < b) : ∀ n, 1 ≤ n → a ^ n < b ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, pow_succ]
    by_cases hn0 : n = 0
    · subst hn0; simp; exact h
    · have hih := ih (by omega)
      have hpos : 0 < b ^ n := Nat.pow_pos (by omega)
      calc a ^ n * a
          ≤ b ^ n * a := Nat.mul_le_mul_right a (Nat.le_of_lt hih)
        _ < b ^ n * b := Nat.mul_lt_mul_of_pos_left h hpos

private theorem le_of_pow_le_pow_left_57 {a b n : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hgt
  have hlt : b < a := Nat.lt_of_not_ge hgt
  have hpow : b ^ n < a ^ n := pow_lt_pow_left_57 hlt n hn
  omega

private theorem pow_odd_mod_two_57 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_57 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]
  omega

private theorem two_pow_mul_odd_unique_57 {e1 e2 y1 y2 : ℕ}
    (hy1 : y1 % 2 = 1) (hy2 : y2 % 2 = 1) (heq : 2 ^ e1 * y1 = 2 ^ e2 * y2) :
    e1 = e2 ∧ y1 = y2 := by
  have hle : ∀ a b u v, u % 2 = 1 → v % 2 = 1 → 2 ^ a * u = 2 ^ b * v → a ≤ b := by
    intro a b u v hu hv h
    by_contra hgt
    have hlt : b < a := Nat.lt_of_not_ge hgt
    have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    rw [hpow, mul_assoc] at h
    have hcancel : 2 ^ (a - b) * u = v :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) h
    have heven : (2 ^ (a - b) * u) % 2 = 0 := by
      rw [Nat.mul_mod, two_pow_mod_two_57 (by omega)]; simp
    omega
  have he12 : e1 = e2 := le_antisymm (hle e1 e2 y1 y2 hy1 hy2 heq)
    (hle e2 e1 y2 y1 hy2 hy1 heq.symm)
  subst he12
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) heq⟩

private theorem three_pow_coprime_two_pow_57 (r a : ℕ) : Nat.Coprime (3 ^ r) (2 ^ a) :=
  (by decide : Nat.Coprime 3 2).pow r a

/-! ## §1. Exact All-`m` `waveCarryNum57` Forward Closed Forms & Cyclic `D`-Divisibility (`q x ± c`) -/

private theorem rot_circuit_plus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus57 q c m x a d) (r : ℕ) :
    HetWaveCircuitPlus57 q c m (rot57 x m r) (rot57 a m r) (rot57 d m r) := by
  rcases hC with ⟨hB, hW, hD⟩
  have hshift : ∀ j, ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    intro j
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j _
    exact hB ((j + r) % m) (Nat.mod_lt _ (by omega))
  · intro j _
    have hidx := hW ((j + r) % m) (Nat.mod_lt _ (by omega))
    simp only [rot57]
    rw [hshift j]
    exact hidx
  · intro j _
    exact hD ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem rot_circuit_minus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitMinus57 q c m x a d) (r : ℕ) :
    HetWaveCircuitMinus57 q c m (rot57 x m r) (rot57 a m r) (rot57 d m r) := by
  rcases hC with ⟨hB, hW, hD⟩
  have hshift : ∀ j, ((j + 1) % m + r) % m = ((j + r) % m + 1) % m := by
    intro j
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · intro j _
    exact hB ((j + r) % m) (Nat.mod_lt _ (by omega))
  · intro j _
    have hidx := hW ((j + r) % m) (Nat.mod_lt _ (by omega))
    simp only [rot57]
    rw [hshift j]
    exact hidx
  · intro j _
    exact hD ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem waveCarry_automaton_plus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus57 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (a ((j + 1) % m) + d j - 1) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c := by
  rcases hC with ⟨hB, hW, hD⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  rcases hB j hj with ⟨ha, hd, _, _⟩
  rcases hB ((j + 1) % m) hj' with ⟨ha', _, _, _⟩
  have ht : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' (hD j hj)
  have ht' : 2 ^ a ((j + 1) % m) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
      (q - 2) * x ((j + 1) % m) + c :=
    Nat.mul_div_cancel' (hD ((j + 1) % m) hj')
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_57 (by omega) (a j)
  have hpowL : 2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1) =
      2 ^ (a j - 1 + d j) * 2 ^ a ((j + 1) % m) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hpowR : 2 ^ a j * 2 ^ (d j - 1) = 2 ^ (a j - 1 + d j) := by
    rw [← pow_add]
    congr 1; omega
  have hmul : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) *
      (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) =
      2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) := by
    have hL : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) *
        (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) =
        2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by
      calc 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))
          = (2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1)) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) := by ring
        _ = 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) := by
            rw [hpowL]; ring
        _ = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) := by rw [ht']
        _ = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by
            ring
    have hRsub : 2 ^ a j * (2 ^ (d j - 1) - 1) + 2 ^ a j = 2 ^ (a j - 1 + d j) := by
      rw [Nat.mul_sub_left_distrib, mul_one, hpowR]
      exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
    have hR : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) +
        2 ^ a j * c =
        q ^ a j * ((q - 2) * x j) + q ^ a j * c + 2 ^ (a j - 1 + d j) * c := by
      calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) +
              2 ^ a j * c
          = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) +
              (2 ^ a j * (2 ^ (d j - 1) - 1) + 2 ^ a j) * c := by ring
        _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ (a j - 1 + d j) * c := by rw [ht, hRsub]
        _ = q ^ a j * ((q - 2) * x j) + q ^ a j * c + 2 ^ (a j - 1 + d j) * c := by ring
    have hW' := hW j hj
    have hqc : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2q]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hmul

private theorem waveCarry_automaton_minus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus57 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (a ((j + 1) % m) + d j - 1) * (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
        (2 ^ (d j - 1) - 1) * c =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) := by
  rcases hC with ⟨hB, hW, hD⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  rcases hB j hj with ⟨ha, hd, _, _, hcx⟩
  rcases hB ((j + 1) % m) hj' with ⟨ha', _, _, _, hcx'⟩
  have ht : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c = (q - 2) * x j := by
    rw [Nat.mul_div_cancel' (hD j hj), Nat.sub_add_cancel hcx]
  have ht' : 2 ^ a ((j + 1) % m) *
      (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) + c =
      (q - 2) * x ((j + 1) % m) := by
    rw [Nat.mul_div_cancel' (hD ((j + 1) % m) hj'), Nat.sub_add_cancel hcx']
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_57 (by omega) (a j)
  have hpowL : 2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1) =
      2 ^ (a j - 1 + d j) * 2 ^ a ((j + 1) % m) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hpowR : 2 ^ a j * 2 ^ (d j - 1) = 2 ^ (a j - 1 + d j) := by
    rw [← pow_add]
    congr 1; omega
  have hRsub : 2 ^ a j * (2 ^ (d j - 1) - 1) + 2 ^ a j = 2 ^ (a j - 1 + d j) := by
    rw [Nat.mul_sub_left_distrib, mul_one, hpowR]
    exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
  have hqc : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2q]
  have hW' := hW j hj
  have hmul : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) *
        (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) + (2 ^ (d j - 1) - 1) * c) =
      2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) := by
    set tj := ((q - 2) * x j - c) / 2 ^ a j
    set tj' := ((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)
    have hL : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * tj' + (2 ^ (d j - 1) - 1) * c) +
          q ^ a j * c =
        2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c := by
      have h1 : 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
          2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * tj') + 2 ^ (a j - 1 + d j) * c := by
        calc 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))
            = 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * tj' + c) := by rw [← ht']
          _ = (2 ^ (a j - 1 + d j) * 2 ^ a ((j + 1) % m)) * tj' + 2 ^ (a j - 1 + d j) * c := by
              ring
          _ = (2 ^ a j * 2 ^ (a ((j + 1) % m) + d j - 1)) * tj' + 2 ^ (a j - 1 + d j) * c := by
              rw [← hpowL]
          _ = 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * tj') + 2 ^ (a j - 1 + d j) * c := by
              ring
      have h3 : 2 ^ (a j - 1 + d j) * c =
          2 ^ a j * ((2 ^ (d j - 1) - 1) * c) + 2 ^ a j * c := by
        rw [← hRsub]; ring
      linarith
    have hR : 2 ^ a j * (q ^ a j * tj) + q ^ a j * c = q ^ a j * ((q - 2) * x j) := by
      calc 2 ^ a j * (q ^ a j * tj) + q ^ a j * c
          = q ^ a j * (2 ^ a j * tj + c) := by ring
        _ = q ^ a j * ((q - 2) * x j) := by rw [ht]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hmul

private theorem waveCarryExp57_eq_S {a d : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (ha : ∀ j < m, 1 ≤ a j) (hd : ∀ j < m, 1 ≤ d j) :
    waveCarryExp57 a d m m = sumPref57 (fun j => a j - 1 + d j) m := by
  have hE : ∀ n, waveCarryExp57 a d m n = sumPref57 (fun j => a ((j + 1) % m) + d j - 1) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [waveCarryExp57, sumPref57, ih]
  rw [hE m]
  have h1 : sumPref57 (fun j => a ((j + 1) % m) + d j - 1) m =
      sumPref57 (fun j => a ((j + 1) % m) + (d j - 1)) m := by
    apply sumPref57_congr
    intro j hj
    have := hd j hj; omega
  have h2 : sumPref57 (fun j => a j - 1 + d j) m =
      sumPref57 (fun j => a j + (d j - 1)) m := by
    apply sumPref57_congr
    intro j hj
    have := ha j hj; have := hd j hj; omega
  rw [h1, h2, sumPref57_add_fun, sumPref57_add_fun, sumPref57_shift_cyclic a hm]

private theorem waveCarryNum57_pos_of_exists_d_ge_two {q c m : ℕ} {a d : ℕ → ℕ}
    (hq : 1 ≤ q) (hc : 1 ≤ c) :
    ∀ n, (∃ j < n, 2 ≤ d j) → 0 < waveCarryNum57 q c m a d n := by
  intro n
  induction n with
  | zero => intro ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro ⟨j, hj, hd⟩
    simp only [waveCarryNum57]
    by_cases hjn : j = n
    · rw [hjn] at hd
      have h2d : 2 ≤ 2 ^ (d n - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (d n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hterm : 0 < 2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by omega)
      omega
    · have hprev := ih ⟨j, by omega, hd⟩
      have hqpos : 0 < q ^ a n := Nat.pow_pos (by omega)
      have := Nat.mul_pos hqpos hprev
      omega

private theorem waveCarry_prefix_plus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus57 q c m x a d) :
    ∀ n ≤ m,
      2 ^ waveCarryExp57 a d m n *
          (((q - 2) * x (n % m) + c) / 2 ^ a (n % m)) =
        q ^ sumPref57 a n * (((q - 2) * x 0 + c) / 2 ^ a 0) +
          waveCarryNum57 q c m a d n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [waveCarryExp57, sumPref57, waveCarryNum57]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := waveCarry_automaton_plus_57 hq hm hC hnm
    simp only [waveCarryExp57, sumPref57, waveCarryNum57, pow_add]
    calc 2 ^ waveCarryExp57 a d m n * 2 ^ (a ((n + 1) % m) + d n - 1) *
            (((q - 2) * x ((n + 1) % m) + c) / 2 ^ a ((n + 1) % m))
        = 2 ^ waveCarryExp57 a d m n * (2 ^ (a ((n + 1) % m) + d n - 1) *
            (((q - 2) * x ((n + 1) % m) + c) / 2 ^ a ((n + 1) % m))) := by ring
      _ = 2 ^ waveCarryExp57 a d m n *
            (q ^ a n * (((q - 2) * x n + c) / 2 ^ a n) + (2 ^ (d n - 1) - 1) * c) := by
          rw [hstep]
      _ = q ^ a n * (2 ^ waveCarryExp57 a d m n * (((q - 2) * x n + c) / 2 ^ a n)) +
            2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c := by ring
      _ = q ^ a n * (q ^ sumPref57 a n * (((q - 2) * x 0 + c) / 2 ^ a 0) +
              waveCarryNum57 q c m a d n) +
            2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c := by rw [hprev]
      _ = q ^ sumPref57 a n * q ^ a n * (((q - 2) * x 0 + c) / 2 ^ a 0) +
            (q ^ a n * waveCarryNum57 q c m a d n +
              2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c) := by ring

private theorem waveCarry_prefix_minus_57 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus57 q c m x a d) :
    ∀ n ≤ m,
      2 ^ waveCarryExp57 a d m n *
          (((q - 2) * x (n % m) - c) / 2 ^ a (n % m)) +
          waveCarryNum57 q c m a d n =
        q ^ sumPref57 a n * (((q - 2) * x 0 - c) / 2 ^ a 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [waveCarryExp57, sumPref57, waveCarryNum57]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := waveCarry_automaton_minus_57 hq hm hC hnm
    simp only [waveCarryExp57, sumPref57, waveCarryNum57, pow_add]
    calc 2 ^ waveCarryExp57 a d m n * 2 ^ (a ((n + 1) % m) + d n - 1) *
            (((q - 2) * x ((n + 1) % m) - c) / 2 ^ a ((n + 1) % m)) +
            (q ^ a n * waveCarryNum57 q c m a d n +
              2 ^ waveCarryExp57 a d m n * (2 ^ (d n - 1) - 1) * c)
        = 2 ^ waveCarryExp57 a d m n *
            (2 ^ (a ((n + 1) % m) + d n - 1) *
              (((q - 2) * x ((n + 1) % m) - c) / 2 ^ a ((n + 1) % m)) +
              (2 ^ (d n - 1) - 1) * c) +
            q ^ a n * waveCarryNum57 q c m a d n := by ring
      _ = 2 ^ waveCarryExp57 a d m n * (q ^ a n * (((q - 2) * x n - c) / 2 ^ a n)) +
            q ^ a n * waveCarryNum57 q c m a d n := by rw [hstep]
      _ = q ^ a n * (2 ^ waveCarryExp57 a d m n * (((q - 2) * x n - c) / 2 ^ a n) +
            waveCarryNum57 q c m a d n) := by ring
      _ = q ^ a n * (q ^ sumPref57 a n * (((q - 2) * x 0 - c) / 2 ^ a 0)) := by rw [hprev]
      _ = q ^ sumPref57 a n * q ^ a n * (((q - 2) * x 0 - c) / 2 ^ a 0) := by ring

/-- **Public Theorem 1 (Exact All-`m` Forward `waveCarryNum57` Closed Form & All-Wave Cyclic
`D`-Divisibility Obstruction for BOTH `q x + c` & `q x - c`)**:
For EVERY `q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`, and EVERY wave `r < m`:
- (`q x + c`): `(2 ^ S - q ^ k) * t r = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m`,
  forcing exact `D`-divisibility `(2 ^ S - q ^ k) ∣ W_r` at EVERY wave `r < m` and `q ^ k < 2 ^ S`
  whenever `∃ j < m, 2 ≤ d j`;
- (`q x - c`): `(q ^ k - 2 ^ S) * t r = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m`,
  forcing exact `D`-divisibility `(q ^ k - 2 ^ S) ∣ W_r` at EVERY wave `r < m` and `2 ^ S < q ^ k`
  whenever `∃ j < m, 2 ≤ d j` and `∃ r < m, c < (q - 2) * x r`;
- (`m = 1` specialization): `(|2 ^ (a 0 - 1 + d 0) - q ^ a 0|) * t 0 = (2 ^ (d 0 - 1) - 1) * c`,
  with `2 ≤ d 0` automatic for every `m = 1` `q x + c` circuit! -/
theorem exact_all_m_waveCarryNum_cyclic_divisibility_plus_and_minus
    {q c m : ℕ} (hq : 3 ≤ q) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 q c m x a d →
      let k := sumPref57 a m
      let S := sumPref57 (fun j => a j - 1 + d j) m
      (∀ r < m,
        let tr := ((q - 2) * x r + c) / 2 ^ a r
        (2 ^ S - q ^ k) * tr = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m ∧
        (2 ^ S - q ^ k) ∣ waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m) ∧
      ((∃ j < m, 2 ≤ d j) → q ^ k < 2 ^ S)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitMinus57 q c m x a d →
      let k := sumPref57 a m
      let S := sumPref57 (fun j => a j - 1 + d j) m
      (∀ r < m,
        let tr := ((q - 2) * x r - c) / 2 ^ a r
        (q ^ k - 2 ^ S) * tr = waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m ∧
        (q ^ k - 2 ^ S) ∣ waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m) ∧
      ((∃ j < m, 2 ≤ d j) → (∃ r < m, c < (q - 2) * x r) → 2 ^ S < q ^ k)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 q c 1 x a d →
      2 ≤ d 0 ∧
      q ^ a 0 < 2 ^ (a 0 - 1 + d 0) ∧
      (2 ^ (a 0 - 1 + d 0) - q ^ a 0) * (((q - 2) * x 0 + c) / 2 ^ a 0) =
        (2 ^ (d 0 - 1) - 1) * c) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitMinus57 q c 1 x a d →
      (q ^ a 0 - 2 ^ (a 0 - 1 + d 0)) * (((q - 2) * x 0 - c) / 2 ^ a 0) =
        (2 ^ (d 0 - 1) - 1) * c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x a d hC
    dsimp only
    have hmain : ∀ r < m,
        (2 ^ sumPref57 (fun j => a j - 1 + d j) m - q ^ sumPref57 a m) *
          (((q - 2) * x r + c) / 2 ^ a r) =
          waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m := by
      intro r hr
      have hCr := rot_circuit_plus_57 hm hC r
      have hpref := waveCarry_prefix_plus_57 hq hm hCr m le_rfl
      rw [Nat.mod_self] at hpref
      have hE := waveCarryExp57_eq_S hm
        (fun j hj => (hCr.1 j hj).1) (fun j hj => (hCr.1 j hj).2.1)
      have hSrot : sumPref57 (fun j => rot57 a m r j - 1 + rot57 d m r j) m =
          sumPref57 (fun j => a j - 1 + d j) m := by
        change sumPref57 (rot57 (fun j => a j - 1 + d j) m r) m = _
        exact sumPref57_rot (fun j => a j - 1 + d j) hm r
      have hkrot : sumPref57 (rot57 a m r) m = sumPref57 a m := sumPref57_rot a hm r
      rw [hE, hSrot, hkrot] at hpref
      simp only [rot57, Nat.zero_add, Nat.mod_eq_of_lt hr] at hpref
      have htpos : 1 ≤ ((q - 2) * x r + c) / 2 ^ a r := by
        have hdiv := Nat.mul_div_cancel' (hC.2.2 r hr)
        have hpos : 0 < (q - 2) * x r + c := by
          have := (hC.1 r hr).2.2.1; omega
        by_contra h0
        have hzero : ((q - 2) * x r + c) / 2 ^ a r = 0 :=
          Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [hzero, mul_zero] at hdiv; omega
      have hle : q ^ sumPref57 a m ≤ 2 ^ sumPref57 (fun j => a j - 1 + d j) m := by
        by_contra hgt
        have hlt : 2 ^ sumPref57 (fun j => a j - 1 + d j) m < q ^ sumPref57 a m :=
          Nat.lt_of_not_ge hgt
        have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < ((q - 2) * x r + c) / 2 ^ a r)
        omega
      rw [Nat.sub_mul]
      omega
    refine ⟨fun r hr => ⟨hmain r hr, ⟨_, (hmain r hr).symm⟩⟩, ?_⟩
    intro ⟨j, hj, hd⟩
    have h0 := hmain 0 (by omega)
    have hWpos : 0 < waveCarryNum57 q c m (rot57 a m 0) (rot57 d m 0) m := by
      apply waveCarryNum57_pos_of_exists_d_ge_two (by omega) hc
      refine ⟨j, hj, ?_⟩
      simp only [rot57, Nat.add_zero, Nat.mod_eq_of_lt hj]
      exact hd
    by_contra hge
    have hsub : 2 ^ sumPref57 (fun j => a j - 1 + d j) m - q ^ sumPref57 a m = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hge)
    rw [hsub, zero_mul] at h0
    omega
  · intro x a d hC
    dsimp only
    have hmain : ∀ r < m,
        (q ^ sumPref57 a m - 2 ^ sumPref57 (fun j => a j - 1 + d j) m) *
          (((q - 2) * x r - c) / 2 ^ a r) =
          waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m := by
      intro r hr
      have hCr := rot_circuit_minus_57 hm hC r
      have hpref := waveCarry_prefix_minus_57 hq hm hCr m le_rfl
      rw [Nat.mod_self] at hpref
      have hE := waveCarryExp57_eq_S hm
        (fun j hj => (hCr.1 j hj).1) (fun j hj => (hCr.1 j hj).2.1)
      have hSrot : sumPref57 (fun j => rot57 a m r j - 1 + rot57 d m r j) m =
          sumPref57 (fun j => a j - 1 + d j) m := by
        change sumPref57 (rot57 (fun j => a j - 1 + d j) m r) m = _
        exact sumPref57_rot (fun j => a j - 1 + d j) hm r
      have hkrot : sumPref57 (rot57 a m r) m = sumPref57 a m := sumPref57_rot a hm r
      rw [hE, hSrot, hkrot] at hpref
      simp only [rot57, Nat.zero_add, Nat.mod_eq_of_lt hr] at hpref
      rw [Nat.sub_mul]
      omega
    refine ⟨fun r hr => ⟨hmain r hr, ⟨_, (hmain r hr).symm⟩⟩, ?_⟩
    intro ⟨j, hj, hd⟩ ⟨r, hr, hcx⟩
    have hrEq := hmain r hr
    have hWpos : 0 < waveCarryNum57 q c m (rot57 a m r) (rot57 d m r) m := by
      apply waveCarryNum57_pos_of_exists_d_ge_two (by omega) hc
      refine ⟨(j + m - r) % m, Nat.mod_lt _ (by omega), ?_⟩
      simp only [rot57]
      have hidx : ((j + m - r) % m + r) % m = j := by
        rw [Nat.mod_add_mod]
        have hsum : j + m - r + r = j + m := Nat.sub_add_cancel (by omega)
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hidx]
      exact hd
    by_contra hge
    have hsub : q ^ sumPref57 a m - 2 ^ sumPref57 (fun j => a j - 1 + d j) m = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hge)
    rw [hsub, zero_mul] at hrEq
    omega
  · intro x a d hC
    rcases hC.1 0 (by omega) with ⟨ha, hd, hx, _⟩
    have hd2 : 2 ≤ d 0 := by
      by_contra hlt
      have hd1 : d 0 = 1 := by omega
      have hW0 := hC.2.1 0 (by omega)
      simp only [Nat.mod_one, hd1] at hW0
      have hexp : a 0 - 1 + 1 = a 0 := by omega
      rw [hexp] at hW0
      have h2ltq : 2 ^ a 0 < q ^ a 0 := pow_lt_pow_left_57 (by omega) (a 0) ha
      have hqx : 1 ≤ (q - 2) * x 0 := Nat.mul_pos (by omega) (by omega)
      have hmul := Nat.mul_lt_mul_of_pos_right h2ltq (by omega : 0 < (q - 2) * x 0)
      omega
    have hpref := waveCarry_prefix_plus_57 hq le_rfl hC 1 le_rfl
    simp only [waveCarryExp57, sumPref57, waveCarryNum57, Nat.mod_one,
      pow_zero, mul_zero, zero_add, one_mul] at hpref
    have hexp : a 0 + d 0 - 1 = a 0 - 1 + d 0 := by omega
    rw [hexp] at hpref
    have hWpos : 0 < (2 ^ (d 0 - 1) - 1) * c := by
      have h2d : 2 ≤ 2 ^ (d 0 - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_pos (by omega) hc
    have hlt : q ^ a 0 < 2 ^ (a 0 - 1 + d 0) := by
      by_contra hge
      have hle : 2 ^ (a 0 - 1 + d 0) ≤ q ^ a 0 := Nat.le_of_not_gt hge
      have := Nat.mul_le_mul_right (((q - 2) * x 0 + c) / 2 ^ a 0) hle
      omega
    refine ⟨hd2, hlt, ?_⟩
    rw [Nat.sub_mul]
    omega
  · intro x a d hC
    rcases hC.1 0 (by omega) with ⟨ha, hd, _, _, _⟩
    have hpref := waveCarry_prefix_minus_57 hq le_rfl hC 1 le_rfl
    simp only [waveCarryExp57, sumPref57, waveCarryNum57, Nat.mod_one,
      pow_zero, mul_zero, zero_add, one_mul] at hpref
    have hexp : a 0 + d 0 - 1 = a 0 - 1 + d 0 := by omega
    rw [hexp] at hpref
    rw [Nat.sub_mul]
    omega

/-! ## §2. Universal Odd-`t_j` Parity, Exact `v_2 = a_j`, & Complete Balanced `m ∈ {1,2,3,4,6,7,8}` Kills -/

/-- **Public Theorem 2 (Universal All-`m`, All-Odd-`q`, All-Odd-`c` Odd-`t_j` Parity Rigidity &
Exact `2`-Adic Valuation `v_2 = a_j` Lock on BOTH `q x + c` & `q x - c`)**:
At EVERY wave `j < m` with `2 ≤ d j`, the carry quotient `t j = ((q - 2) * x j ± c) / 2 ^ a j`
is strictly ODD (`t j % 2 = 1`), locking the exact `2`-adic valuation `¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j ± c))`! -/
theorem universal_odd_carry_quotient_and_exact_v2_rigidity
    {q c m : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hm : 1 ≤ m) :
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 q c m x a d →
      ∀ j < m, 2 ≤ d j →
        (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 ∧
        ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c))) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitMinus57 q c m x a d →
      ∀ j < m, 2 ≤ d j →
        (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 ∧
        ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c))) := by
  refine ⟨?_, ?_⟩
  · intro x a d hC j hj hd2
    have hauto := waveCarry_automaton_plus_57 hq hm hC hj
    have ha' := (hC.1 ((j + 1) % m) (Nat.mod_lt _ (by omega))).1
    have hLeven : (2 ^ (a ((j + 1) % m) + d j - 1) *
        (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) % 2 = 0 := by
      rw [Nat.mul_mod, two_pow_mod_two_57 (by omega)]; simp
    have h2d_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_57 (by omega)
    have h2d_ge2 : 2 ≤ 2 ^ (d j - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
    have hterm_odd : ((2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
      rw [Nat.mul_mod, hsub_odd, hcodd]
    have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_57 hqodd (a j)
    have hRmod : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by
      rw [← hauto]; exact hLeven
    have hqtm : (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) % 2 =
        (((q - 2) * x j + c) / 2 ^ a j) % 2 := by
      rw [Nat.mul_mod, hqa_odd]; simp
    have htodd : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
      rw [Nat.add_mod, hqtm, hterm_odd] at hRmod
      omega
    refine ⟨htodd, ?_⟩
    intro ⟨u, hu⟩
    set tj := ((q - 2) * x j + c) / 2 ^ a j
    have hdiv : 2 ^ a j * tj = (q - 2) * x j + c := Nat.mul_div_cancel' (hC.2.2 j hj)
    rw [hu, pow_succ, mul_assoc] at hdiv
    have h2u : tj = 2 * u :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hdiv
    omega
  · intro x a d hC j hj hd2
    have hauto := waveCarry_automaton_minus_57 hq hm hC hj
    have ha' := (hC.1 ((j + 1) % m) (Nat.mod_lt _ (by omega))).1
    have hLeven : (2 ^ (a ((j + 1) % m) + d j - 1) *
        (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m))) % 2 = 0 := by
      rw [Nat.mul_mod, two_pow_mod_two_57 (by omega)]; simp
    have h2d_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_57 (by omega)
    have h2d_ge2 : 2 ≤ 2 ^ (d j - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsub_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
    have hterm_odd : ((2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
      rw [Nat.mul_mod, hsub_odd, hcodd]
    have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_57 hqodd (a j)
    have hLmod : (2 ^ (a ((j + 1) % m) + d j - 1) *
        (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
        (2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
      rw [Nat.add_mod, hLeven, hterm_odd]
    rw [hauto, Nat.mul_mod, hqa_odd] at hLmod
    have htodd : (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by omega
    refine ⟨htodd, ?_⟩
    intro ⟨u, hu⟩
    set tj := ((q - 2) * x j - c) / 2 ^ a j
    have hdiv : 2 ^ a j * tj = (q - 2) * x j - c := Nat.mul_div_cancel' (hC.2.2 j hj)
    rw [hu, pow_succ, mul_assoc] at hdiv
    have h2u : tj = 2 * u :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hdiv
    omega

/-! ### Unified `T`-Lifted Heterogeneous Product Lock #1 (Shared by `§2`, `§3`, & `§4`) -/

private theorem two_mul_q_sub_one_mul_two_pow_lt_q_pow_57 {q : ℕ} (hq : 3 ≤ q) :
    ∀ a, 1 ≤ a → 2 * (q - 1) * 2 ^ a < q ^ (a + 1) := by
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      have hq2 : q ^ (0 + 1 + 1) = q * q := by rw [Nat.zero_add, pow_succ, pow_one]
      have hq4 : 2 * (q - 1) * 2 + 4 = 4 * q := by omega
      rw [hq2, Nat.zero_add, pow_one]; nlinarith
    · have hih := ih (by omega)
      calc 2 * (q - 1) * 2 ^ (a + 1)
          = 2 * (2 * (q - 1) * 2 ^ a) := by rw [pow_succ]; ring
        _ < 2 * q ^ (a + 1) := by omega
        _ ≤ q * q ^ (a + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = q ^ (a + 2) := by rw [pow_succ]; ring

private theorem lifted_ratio_monotone_step_57 {q c T a : ℕ}
    (hq : 3 ≤ q) (ha : 1 ≤ a) (hc : c < T * 2 ^ a) :
    2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) ≤
      q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) := by
  have h2q : 2 ^ a < q ^ a := pow_lt_pow_left_57 (by omega) a ha
  have hT : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [hT0, zero_mul] at hc; omega
  have hcq : c < T * q ^ a := lt_of_lt_of_le hc (Nat.mul_le_mul_left T (Nat.le_of_lt h2q))
  have hc2' : c < T * 2 ^ (a + 1) := by
    calc c < T * 2 ^ a := hc
      _ ≤ T * 2 ^ (a + 1) := Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by omega) (by omega))
  have hcq' : c < T * q ^ (a + 1) := by
    calc c < T * q ^ a := hcq
      _ ≤ T * q ^ (a + 1) := Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by omega) (by omega))
  have hkey := two_mul_q_sub_one_mul_two_pow_lt_q_pow_57 hq a ha
  have hz :
      2 * (T * q ^ (a + 1) - c) * (T * 2 ^ a - c) +
          (T * c * (q ^ (a + 1) - 2 * (q - 1) * 2 ^ a) + (q - 2) * c ^ 2) =
        q * (T * 2 ^ (a + 1) - c) * (T * q ^ a - c) := by
    zify [Nat.le_of_lt hc, Nat.le_of_lt hcq, Nat.le_of_lt hc2', Nat.le_of_lt hcq',
      Nat.le_of_lt hkey, (show 1 ≤ q by omega), (show 2 ≤ q by omega)]
    ring
  omega

private theorem lifted_ratio_monotone_57 {q c T A : ℕ}
    (hq : 3 ≤ q) (hA : 1 ≤ A) (hc : c < T * 2 ^ A) :
    ∀ a, A ≤ a →
      2 ^ (a - A) * (T * q ^ a - c) * (T * 2 ^ A - c) ≤
        q ^ (a - A) * (T * 2 ^ a - c) * (T * q ^ A - c) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = A + k := ⟨a - A, by omega⟩
  clear ha
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have hAk2 : c < T * 2 ^ (A + k) := by
      calc c < T * 2 ^ A := hc
        _ ≤ T * 2 ^ (A + k) := Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by omega) (by omega))
    have hstep := lifted_ratio_monotone_step_57 hq (by omega : 1 ≤ A + k) hAk2
    have hAkq : c < T * q ^ (A + k) := by
      calc c < T * 2 ^ (A + k) := hAk2
        _ ≤ T * q ^ (A + k) := Nat.mul_le_mul_left T (pow_le_pow_left_57 (a := 2) (b := q) (by omega) _)
    have hpos : 0 < (T * 2 ^ (A + k) - c) * (T * q ^ (A + k) - c) :=
      Nat.mul_pos (by omega) (by omega)
    have hmul :
        (2 ^ (k + 1) * (T * q ^ (A + (k + 1)) - c) * (T * 2 ^ A - c)) *
            ((T * 2 ^ (A + k) - c) * (T * q ^ (A + k) - c)) ≤
          (q ^ (k + 1) * (T * 2 ^ (A + (k + 1)) - c) * (T * q ^ A - c)) *
            ((T * 2 ^ (A + k) - c) * (T * q ^ (A + k) - c)) := by
      calc (2 ^ (k + 1) * (T * q ^ (A + (k + 1)) - c) * (T * 2 ^ A - c)) *
              ((T * 2 ^ (A + k) - c) * (T * q ^ (A + k) - c))
          = (2 * (T * q ^ (A + k + 1) - c) * (T * 2 ^ (A + k) - c)) *
              (2 ^ k * (T * q ^ (A + k) - c) * (T * 2 ^ A - c)) := by
            rw [show A + (k + 1) = A + k + 1 by omega, pow_succ]; ring
        _ ≤ (q * (T * 2 ^ (A + k + 1) - c) * (T * q ^ (A + k) - c)) *
              (q ^ k * (T * 2 ^ (A + k) - c) * (T * q ^ A - c)) :=
            Nat.mul_le_mul hstep ih
        _ = (q ^ (k + 1) * (T * 2 ^ (A + (k + 1)) - c) * (T * q ^ A - c)) *
              ((T * 2 ^ (A + k) - c) * (T * q ^ (A + k) - c)) := by
            rw [show A + (k + 1) = A + k + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem universal_T_lifted_het_lock_57 {q c m A T : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hA : 1 ≤ A) (hc : c < T * 2 ^ A)
    (hC : HetWaveCircuitPlus57 q c m x a d)
    (haA : ∀ j < m, A ≤ a j)
    (htT : ∀ j < m, T ≤ ((q - 2) * x j + c) / 2 ^ a j) :
    q ^ (m * A) * (T * 2 ^ A - c) ^ m * 2 ^ sumPref57 (fun j => a j - 1 + d j) m ≤
      2 ^ (m * A) * (T * q ^ A - c) ^ m * q ^ sumPref57 a m := by
  have hwave : ∀ j < m,
      q ^ A * (T * 2 ^ A - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) ≤
        2 ^ A * (T * q ^ A - c) * (q ^ a j * ((q - 2) * x j)) := by
    intro j hj
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    set tj := ((q - 2) * x j + c) / 2 ^ a j
    have htge : T ≤ tj := htT j hj
    have haj : A ≤ a j := haA j hj
    have h2qa : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_57 (by omega) (a j)
    have hT2a : c < T * 2 ^ a j :=
      lt_of_lt_of_le hc (Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by omega) haj))
    have hTqa : c < T * q ^ a j :=
      lt_of_lt_of_le hT2a (Nat.mul_le_mul_left T h2qa)
    have hbase :
        (T * 2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) ≤
          2 ^ a j * (T * q ^ a j - c) * ((q - 2) * x j) := by
      have hW' := hC.2.1 j hj
      have hqxt : q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c =
          2 ^ a j * (q ^ a j * tj - c) := by
        have hcle : c ≤ q ^ a j * tj := by
          calc c ≤ T * q ^ a j := Nat.le_of_lt hTqa
            _ ≤ tj * q ^ a j := Nat.mul_le_mul_right _ htge
            _ = q ^ a j * tj := by ring
        have h1 : (q - 2) * x j + c = 2 ^ a j * tj := hdiv.symm
        zify [h2qa, hcle]
        have h1z : (((q - 2) * x j : ℕ) : ℤ) = (2 ^ a j : ℤ) * (tj : ℤ) - (c : ℤ) := by
          have : (((q - 2) * x j : ℕ) : ℤ) + (c : ℤ) = (2 ^ a j : ℤ) * (tj : ℤ) := by
            exact_mod_cast h1
          linarith
        rw [Nat.cast_mul] at h1z
        rw [h1z]; ring
      rw [hW', hqxt]
      have hx : (q - 2) * x j = 2 ^ a j * tj - c := by omega
      rw [hx]
      have hc2t : c ≤ 2 ^ a j * tj := by
        calc c ≤ T * 2 ^ a j := Nat.le_of_lt hT2a
          _ ≤ tj * 2 ^ a j := Nat.mul_le_mul_right _ htge
          _ = 2 ^ a j * tj := by ring
      have hcqt : c ≤ q ^ a j * tj := by
        calc c ≤ T * q ^ a j := Nat.le_of_lt hTqa
          _ ≤ tj * q ^ a j := Nat.mul_le_mul_right _ htge
          _ = q ^ a j * tj := by ring
      have hcore : (T * 2 ^ a j - c) * (q ^ a j * tj - c) ≤
          (T * q ^ a j - c) * (2 ^ a j * tj - c) := by
        zify [Nat.le_of_lt hT2a, Nat.le_of_lt hTqa, hc2t, hcqt]
        have hdiff :
            ((T * q ^ a j - c : ℤ) * (2 ^ a j * tj - c) -
              (T * 2 ^ a j - c) * (q ^ a j * tj - c)) =
            (c : ℤ) * ((tj : ℤ) - (T : ℤ)) * ((q ^ a j : ℤ) - (2 ^ a j : ℤ)) := by ring
        have hnn : (0 : ℤ) ≤ (c : ℤ) * ((tj : ℤ) - (T : ℤ)) * ((q ^ a j : ℤ) - (2 ^ a j : ℤ)) := by
          apply mul_nonneg
          · apply mul_nonneg (Int.natCast_nonneg c)
            have : (T : ℤ) ≤ (tj : ℤ) := Int.ofNat_le.mpr htge
            linarith
          · have : (2 ^ a j : ℤ) ≤ (q ^ a j : ℤ) := Int.ofNat_le.mpr h2qa
            linarith
        linarith
      calc (T * 2 ^ a j - c) * (2 ^ a j * (q ^ a j * tj - c))
          = 2 ^ a j * ((T * 2 ^ a j - c) * (q ^ a j * tj - c)) := by ring
        _ ≤ 2 ^ a j * ((T * q ^ a j - c) * (2 ^ a j * tj - c)) := Nat.mul_le_mul_left _ hcore
        _ = 2 ^ a j * (T * q ^ a j - c) * (2 ^ a j * tj - c) := by ring
    have hmon := lifted_ratio_monotone_57 hq hA hc (a j) haj
    have h2split : 2 ^ a j = 2 ^ A * 2 ^ (a j - A) := by
      rw [← pow_add, Nat.add_sub_cancel' haj]
    have hqsplit : q ^ a j = q ^ A * q ^ (a j - A) := by
      rw [← pow_add, Nat.add_sub_cancel' haj]
    have hmul :
        (T * 2 ^ a j - c) *
            (q ^ A * (T * 2 ^ A - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)))) ≤
          (T * 2 ^ a j - c) *
            (2 ^ A * (T * q ^ A - c) * (q ^ a j * ((q - 2) * x j))) := by
      calc (T * 2 ^ a j - c) *
              (q ^ A * (T * 2 ^ A - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))))
          = q ^ A * (T * 2 ^ A - c) *
              ((T * 2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)))) := by ring
        _ ≤ q ^ A * (T * 2 ^ A - c) * (2 ^ a j * (T * q ^ a j - c) * ((q - 2) * x j)) :=
            Nat.mul_le_mul_left _ hbase
        _ = q ^ A * 2 ^ A * (2 ^ (a j - A) * (T * q ^ a j - c) * (T * 2 ^ A - c)) *
              ((q - 2) * x j) := by rw [h2split]; ring
        _ ≤ q ^ A * 2 ^ A * (q ^ (a j - A) * (T * 2 ^ a j - c) * (T * q ^ A - c)) *
              ((q - 2) * x j) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hmon
        _ = (T * 2 ^ a j - c) *
              (2 ^ A * (T * q ^ A - c) * ((q ^ A * q ^ (a j - A)) * ((q - 2) * x j))) := by ring
        _ = (T * 2 ^ a j - c) *
              (2 ^ A * (T * q ^ A - c) * (q ^ a j * ((q - 2) * x j))) := by rw [← hqsplit]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hprod := prodPref57_le m hwave
  rw [prodPref57_mul (fun _ => q ^ A * (T * 2 ^ A - c)),
      prodPref57_mul (fun j => 2 ^ (a j - 1 + d j)),
      prodPref57_mul (fun _ => 2 ^ A * (T * q ^ A - c)),
      prodPref57_mul (fun j => q ^ a j)] at hprod
  rw [prodPref57_const, prodPref57_const, prodPref57_pow, prodPref57_pow,
      prodPref57_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
  have hxpos : 0 < prodPref57 (fun j => (q - 2) * x j) m := by
    apply prodPref57_pos
    intro j hj
    have := (hC.1 j hj).2.2.1
    exact Nat.mul_pos (by omega) (by omega)
  have hprod' :
      ((q ^ A * (T * 2 ^ A - c)) ^ m * 2 ^ sumPref57 (fun j => a j - 1 + d j) m) *
          prodPref57 (fun j => (q - 2) * x j) m ≤
        ((2 ^ A * (T * q ^ A - c)) ^ m * q ^ sumPref57 a m) *
          prodPref57 (fun j => (q - 2) * x j) m := by
    simpa [mul_assoc] using hprod
  have hcancel := Nat.le_of_mul_le_mul_right hprod' hxpos
  rw [mul_pow (q ^ A), mul_pow (2 ^ A), ← pow_mul q, ← pow_mul 2, mul_comm A m] at hcancel
  exact hcancel

/-! ### Balanced `3x + 1` Congruence Lifts (`A = 1`, ALL Odd `A ≥ 3`, `A = 2` `mod 8`, `A = 4`) -/

private theorem three_pow_odd_mod_eight_57 : ∀ u, 3 ^ (2 * u + 1) % 8 = 3 := by
  intro u
  induction u with
  | zero => decide
  | succ u ih =>
    have hsplit : 3 ^ (2 * (u + 1) + 1) = 9 * 3 ^ (2 * u + 1) := by
      rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, pow_add]; ring
    rw [hsplit, Nat.mul_mod, ih]

/-- **Public Theorem 3 (Universal Balanced `3x + 1` Carry-Lift Rigidity: All-`m` `A = 1`
Triviality, All-Odd `A ≥ 3` `T = 3` Lift to Infinity, `A = 2` `mod 8` `T = 5` Lift, & `A = 4`
`T = 3` Lift)**:
For EVERY `m ≥ 1` and EVERY balanced `3x + 1` circuit (`∀ j < m, a j = A ∧ 2 ≤ d j`):
1. `A = 1 ⇒ ∀ j < m, x j = 1` (trivial `{1}` cycle ONLY, for ALL `m ≥ 1`!);
2. EVERY odd `A ≥ 3` (`A % 2 = 1`) forces `∀ j < m, 3 ≤ (x j + 1) / 2 ^ A`;
3. `A = 2` forces `∀ j < m, ((x j + 1) / 4) % 8 ≠ 3 ∧ 5 ≤ (x j + 1) / 4`;
4. `A = 4` forces `∀ j < m, 3 ≤ (x j + 1) / 16`! -/
theorem three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, a j = 1 ∧ 2 ≤ d j) → ∀ j < m, x j = 1) ∧
    (∀ {A : ℕ} {x a d : ℕ → ℕ}, 3 ≤ A → A % 2 = 1 → HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, a j = A ∧ 2 ≤ d j) → ∀ j < m, 3 ≤ (x j + 1) / 2 ^ A) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, a j = 2 ∧ 2 ≤ d j) →
      ∀ j < m, ((x j + 1) / 4) % 8 ≠ 3 ∧ 5 ≤ (x j + 1) / 4) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, a j = 4 ∧ 2 ≤ d j) → ∀ j < m, 3 ≤ (x j + 1) / 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- A = 1 triviality for ALL m >= 1
    intro x a d hC hbal
    have hstep : ∀ j < m, 4 * x ((j + 1) % m) ≤ 3 * x j + 1 := by
      intro j hj
      have ⟨ha1, hd2⟩ := hbal j hj
      have hW := hC.2.1 j hj
      rw [ha1] at hW
      simp only [Nat.sub_self, Nat.zero_add, pow_one, show 3 - 2 = 1 by decide, one_mul,
        mul_one] at hW
      have h4le : 4 ≤ 2 ^ d j := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d j := Nat.pow_le_pow_right (by omega) hd2
      have hmul := Nat.mul_le_mul_right (x ((j + 1) % m)) h4le
      omega
    have hsum := sumPref57_le m hstep
    rw [sumPref57_mul_const 4 (fun j => x ((j + 1) % m)),
        sumPref57_shift_cyclic x hm,
        sumPref57_add_fun (fun j => 3 * x j) (fun _ => 1),
        sumPref57_mul_const 3 x, sumPref57_const 1] at hsum
    have hle : sumPref57 x m ≤ m := by omega
    intro j hj
    have hge1 : ∀ i < m, 1 ≤ x i := fun i hi => (hC.1 i hi).2.2.1
    by_contra hne
    have hgt1 : 1 < x j := by have := hge1 j hj; omega
    have hlt : sumPref57 (fun _ => 1) m < sumPref57 x m :=
      sumPref57_lt_of_exists m hge1 ⟨j, hj, hgt1⟩
    rw [sumPref57_const 1] at hlt
    omega
  · -- ALL odd A >= 3 => 3 <= t_j
    intro A x a d hA hAodd hC hbal j hj
    have hodd_all := (universal_odd_carry_quotient_and_exact_v2_rigidity (by omega : 3 ≤ 3)
      (by decide) (by decide) hm).1 hC j hj (hbal j hj).2
    rw [(hbal j hj).1] at hodd_all
    simp only [show 3 - 2 = 1 by decide, one_mul] at hodd_all
    have htodd : ((x j + 1) / 2 ^ A) % 2 = 1 := hodd_all.1
    by_contra hlt3
    have ht1 : (x j + 1) / 2 ^ A = 1 := by
      have hlt : (x j + 1) / 2 ^ A < 3 := Nat.lt_of_not_ge hlt3
      revert htodd hlt
      generalize (x j + 1) / 2 ^ A = n
      intro h1 h2; omega
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    rw [(hbal j hj).1] at hdiv
    simp only [show 3 - 2 = 1 by decide, one_mul, ht1, mul_one] at hdiv
    have hW := hC.2.1 j hj
    rw [(hbal j hj).1] at hW
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hW
    have h2A_le_3A : 2 ^ A ≤ 3 ^ A := pow_le_pow_left_57 (by omega) A
    have h1_le_2A : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by omega)
    have hxj : x j = 2 ^ A - 1 := by omega
    have hW2 : 2 ^ (A - 1) * (2 ^ d j * x ((j + 1) % m)) = 2 ^ (A - 1) * (2 * (3 ^ A - 1)) := by
      have hL : 2 ^ (A - 1) * (2 ^ d j * x ((j + 1) % m)) =
          2 ^ (A - 1 + d j) * x ((j + 1) % m) := by rw [← mul_assoc, ← pow_add]
      have hR : 3 ^ A * (2 ^ A - 1) + (3 ^ A - 2 ^ A) = 2 ^ A * (3 ^ A - 1) := by
        zify [h1_le_2A, h2A_le_3A, (show 1 ≤ 3 ^ A by omega)]; ring
      have h2split : 2 ^ A = 2 ^ (A - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hL, hW, hxj, hR, h2split]; ring
    have hstep : 2 ^ d j * x ((j + 1) % m) = 2 * (3 ^ A - 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hW2
    obtain ⟨u, rfl⟩ : ∃ u, A = 2 * u + 1 := ⟨A / 2, by omega⟩
    have h3mod8 : 3 ^ (2 * u + 1) % 8 = 3 := three_pow_odd_mod_eight_57 u
    have h3ge3 : 3 ≤ 3 ^ (2 * u + 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (2 * u + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hyodd : ((3 ^ (2 * u + 1) - 1) / 2) % 2 = 1 := by omega
    have h2mul : 2 * (3 ^ (2 * u + 1) - 1) = 2 ^ 2 * ((3 ^ (2 * u + 1) - 1) / 2) := by omega
    rw [h2mul] at hstep
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have huniq := two_pow_mul_odd_unique_57 (hC.1 _ hj').2.2.2 hyodd hstep
    have hxnext : x ((j + 1) % m) = (3 ^ (2 * u + 1) - 1) / 2 := huniq.2
    have h4dvd : 4 ∣ x ((j + 1) % m) + 1 := by
      have hdiv' := hC.2.2 ((j + 1) % m) hj'
      rw [(hbal _ hj').1] at hdiv'
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv'
      have h4pow : 4 ∣ 2 ^ (2 * u + 1) := by
        refine ⟨2 ^ (2 * u - 1), ?_⟩
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
        congr 1; omega
      exact Nat.dvd_trans h4pow hdiv'
    omega
  · -- A = 2 => t_j % 8 ≠ 3 ∧ 5 ≤ t_j
    intro x a d hC hbal j hj
    have hodd_all := (universal_odd_carry_quotient_and_exact_v2_rigidity (by omega : 3 ≤ 3)
      (by decide) (by decide) hm).1 hC j hj (hbal j hj).2
    rw [(hbal j hj).1] at hodd_all
    simp only [show 3 - 2 = 1 by decide, one_mul, show (2 : ℕ) ^ 2 = 4 by decide] at hodd_all
    have htodd : ((x j + 1) / 4) % 2 = 1 := hodd_all.1
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    rw [(hbal j hj).1] at hdiv
    simp only [show 3 - 2 = 1 by decide, one_mul, show (2 : ℕ) ^ 2 = 4 by decide] at hdiv
    have hW := hC.2.1 j hj
    rw [(hbal j hj).1] at hW
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one,
      show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) ^ 2 = 4 by decide] at hW
    have hd2 : 2 ≤ d j := (hbal j hj).2
    have h2split : 2 ^ (2 - 1 + d j) = 4 * 2 ^ (d j - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1; omega
    rw [h2split, mul_assoc] at hW
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    set t := (x j + 1) / 4
    change 4 * t = x j + 1 at hdiv
    have hstep : 2 ^ (d j - 1) * x ((j + 1) % m) = 9 * t - 1 := by
      have h4mul : 4 * (2 ^ (d j - 1) * x ((j + 1) % m)) = 4 * (9 * t - 1) := by
        have htge1 : 1 ≤ t := by omega
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) h4mul
    have h4next : 4 ∣ x ((j + 1) % m) + 1 := by
      have hdiv' := hC.2.2 ((j + 1) % m) hj'
      rw [(hbal _ hj').1] at hdiv'
      simpa using hdiv'
    have hne3 : t % 8 ≠ 3 := by
      intro h3
      obtain ⟨u, hu⟩ : ∃ u, t = 8 * u + 3 := ⟨t / 8, by omega⟩
      have hrhs : 9 * t - 1 = 2 ^ 1 * (36 * u + 13) := by omega
      rw [hrhs] at hstep
      have huniq := two_pow_mul_odd_unique_57 (hC.1 _ hj').2.2.2 (by omega) hstep
      omega
    have hne1 : t ≠ 1 := by
      intro h1
      rw [h1] at hstep
      have hrhs : 9 * 1 - 1 = 2 ^ 3 * 1 := by decide
      rw [hrhs] at hstep
      have huniq := two_pow_mul_odd_unique_57 (hC.1 _ hj').2.2.2 (by decide) hstep
      omega
    refine ⟨hne3, by omega⟩
  · -- A = 4 => 3 <= t_j
    intro x a d hC hbal j hj
    have hodd_all := (universal_odd_carry_quotient_and_exact_v2_rigidity (by omega : 3 ≤ 3)
      (by decide) (by decide) hm).1 hC j hj (hbal j hj).2
    rw [(hbal j hj).1] at hodd_all
    simp only [show 3 - 2 = 1 by decide, one_mul, show (2 : ℕ) ^ 4 = 16 by decide] at hodd_all
    have htodd : ((x j + 1) / 16) % 2 = 1 := hodd_all.1
    by_contra hlt3
    have ht1 : (x j + 1) / 16 = 1 := by omega
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    rw [(hbal j hj).1] at hdiv
    simp only [show 3 - 2 = 1 by decide, one_mul, show (2 : ℕ) ^ 4 = 16 by decide, ht1,
      mul_one] at hdiv
    have hW := hC.2.1 j hj
    rw [(hbal j hj).1] at hW
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one,
      show (3 : ℕ) ^ 4 = 81 by decide, show (2 : ℕ) ^ 4 = 16 by decide] at hW
    have hxj : x j = 15 := by omega
    rw [hxj] at hW
    have hrhs : 81 * 15 + (81 - 16) = 2 ^ 8 * 5 := by decide
    rw [hrhs] at hW
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have huniq := two_pow_mul_odd_unique_57 (hC.1 _ hj').2.2.2 (by decide) hW
    have h16next : 16 ∣ x ((j + 1) % m) + 1 := by
      have hdiv' := hC.2.2 ((j + 1) % m) hj'
      rw [(hbal _ hj').1] at hdiv'
      simpa using hdiv'
    omega

/-! ### Decidable Threshold-Safe Balanced Lock Checker (`pow128_57`, `0` warnings!) -/

/-- Decidable soundness checker for balanced `3x + 1` Lock #1 at `(m, A, T)`: verifies
`2 ^ (S - 1) ≤ 3 ^ (m * A)` and `2 ^ (m * A) * (T * 3 ^ A - 1) ^ m < (T * 2 ^ A - 1) ^ m * 2 ^ S`. -/
def checkBalLock57 (m A T : ℕ) : Bool :=
  let k := m * A
  let S := (k * 1584962501) / 1000000000 + 1
  decide (pow128_57 2 (S - 1) ≤ pow128_57 3 k) &&
  decide (pow128_57 2 k * (T * 3 ^ A - 1) ^ m < (T * 2 ^ A - 1) ^ m * pow128_57 2 S)

/-- Verifies `checkBalLock57 m A T` for all `A` in `[lo..lo + len - 1]`. -/
def checkBalRange57 (m lo T : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkBalLock57 m (lo + len) T && checkBalRange57 m lo T len

private theorem checkBalRange57_sound {m lo T : ℕ} :
    ∀ len, checkBalRange57 m lo T len = true →
      ∀ A, lo ≤ A → A < lo + len → checkBalLock57 m A T = true := by
  intro len
  induction len with
  | zero => intro _ _ _ _; omega
  | succ len ih =>
    intro h A hlo hhi
    simp only [checkBalRange57, Bool.and_eq_true] at h
    by_cases hA : A = lo + len
    · rw [hA]; exact h.1
    · exact ih h.2 A hlo (by omega)

private theorem balLock_kill_of_check_57 {m A T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hT : 1 ≤ T)
    (hC : HetWaveCircuitPlus57 3 1 m x a d)
    (hbal : ∀ j < m, a j = A ∧ 2 ≤ d j)
    (htT : ∀ j < m, T ≤ (x j + 1) / 2 ^ A)
    (hchk : checkBalLock57 m A T = true) : False := by
  unfold checkBalLock57 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, pow128_57_eq] at hchk
  rcases hchk with ⟨hSlo, hlock_gt⟩
  set k := m * A
  set S0 := (k * 1584962501) / 1000000000 + 1
  have hka : sumPref57 a m = k := by
    rw [sumPref57_congr m (fun j hj => (hbal j hj).1), sumPref57_const]
  have hDlt : 3 ^ sumPref57 a m < 2 ^ sumPref57 (fun j => a j - 1 + d j) m := by
    have h1 := (exact_all_m_waveCarryNum_cyclic_divisibility_plus_and_minus
      (by omega : 3 ≤ 3) le_rfl hm).1 hC
    exact h1.2 ⟨0, by omega, (hbal 0 (by omega)).2⟩
  rw [hka] at hDlt
  have hS0le : S0 ≤ sumPref57 (fun j => a j - 1 + d j) m := by
    by_contra hgt
    have hle1 : sumPref57 (fun j => a j - 1 + d j) m ≤ S0 - 1 := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1
    omega
  have h1lt : 1 < T * 2 ^ A := by
    have h2A : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA
    nlinarith
  have hlock := universal_T_lifted_het_lock_57 (by omega : 3 ≤ 3) hm hA h1lt hC
    (fun j hj => by rw [(hbal j hj).1])
    (fun j hj => by
      have := htT j hj
      rw [(hbal j hj).1]
      simpa using this)
  rw [hka] at hlock
  have hlock' : 3 ^ k * ((T * 2 ^ A - 1) ^ m * 2 ^ S0) ≤
      3 ^ k * (2 ^ k * (T * 3 ^ A - 1) ^ m) := by
    have h2S : 2 ^ S0 ≤ 2 ^ sumPref57 (fun j => a j - 1 + d j) m :=
      Nat.pow_le_pow_right (by omega) hS0le
    calc 3 ^ k * ((T * 2 ^ A - 1) ^ m * 2 ^ S0)
        = (3 ^ k * (T * 2 ^ A - 1) ^ m) * 2 ^ S0 := by ring
      _ ≤ (3 ^ k * (T * 2 ^ A - 1) ^ m) * 2 ^ sumPref57 (fun j => a j - 1 + d j) m :=
          Nat.mul_le_mul_left _ h2S
      _ ≤ 2 ^ k * (T * 3 ^ A - 1) ^ m * 3 ^ k := hlock
      _ = 3 ^ k * (2 ^ k * (T * 3 ^ A - 1) ^ m) := by ring
  have hle_final := Nat.le_of_mul_le_mul_left hlock' (Nat.pow_pos (by omega : 0 < 3))
  omega

private theorem check_m1_to_m8_bal_T1_5_100 :
    checkBalRange57 1 5 1 96 = true ∧
    checkBalRange57 2 5 1 96 = true ∧
    checkBalRange57 3 5 1 96 = true ∧
    checkBalRange57 4 5 1 96 = true ∧
    checkBalRange57 5 5 1 96 = true ∧
    checkBalRange57 6 5 1 96 = true ∧
    checkBalRange57 7 5 1 96 = true ∧
    checkBalRange57 8 5 1 96 = true := by
  decide

private theorem check_small_A_T3_and_T5 :
    (checkBalLock57 1 2 3 = true ∧ checkBalLock57 1 3 3 = true ∧ checkBalLock57 1 4 3 = true) ∧
    (checkBalLock57 2 2 3 = true ∧ checkBalLock57 2 3 3 = true ∧ checkBalLock57 2 4 3 = true) ∧
    (checkBalLock57 3 2 3 = true ∧ checkBalLock57 3 3 3 = true ∧ checkBalLock57 3 4 3 = true) ∧
    (checkBalLock57 4 2 3 = true ∧ checkBalLock57 4 3 3 = true ∧ checkBalLock57 4 4 3 = true) ∧
    (checkBalLock57 5 3 3 = true ∧ checkBalLock57 5 4 3 = true) ∧
    (checkBalLock57 6 2 3 = true ∧ checkBalLock57 6 3 3 = true ∧ checkBalLock57 6 4 3 = true) ∧
    (checkBalLock57 7 2 3 = true ∧ checkBalLock57 7 3 3 = true ∧ checkBalLock57 7 4 3 = true) ∧
    (checkBalLock57 8 2 3 = true ∧ checkBalLock57 8 3 3 = true ∧ checkBalLock57 8 4 3 = true) ∧
    (checkBalLock57 9 2 5 = true ∧ checkBalLock57 12 2 5 = true ∧
     checkBalLock57 13 2 5 = true ∧ checkBalLock57 14 2 5 = true) := by
  decide

/-- **Public Theorem 4 (`100%` Complete Zero-Exception Balanced `3x + 1` Kill for ALL
`m ∈ {1, 2, 3, 4, 6, 7, 8}` & ALL `1 ≤ A ≤ 100` up to `k = 800`, PLUS `m = 5` `A ≠ 2`, PLUS
`m ∈ {9, 12, 13, 14}` at `A = 2` via Odd-Parity `T = 3, 5` Lifts!)**:
1. For EVERY `m ∈ {1, 2, 3, 4, 6, 7, 8}` and EVERY `1 ≤ A ≤ 100`, EVERY balanced `m`-wave
   `3x + 1` circuit (`∀ j < m, a j = A ∧ 2 ≤ d j`) is forced to be the trivial `{1}` cycle
   (`∀ j < m, x j = 1`, ZERO non-trivial exceptions across ALL `700` `(m, A)` pairs up to `k = 800`!);
2. For `m = 5`, EVERY balanced circuit with `A = 1` or `3 ≤ A ≤ 100` (`99 / 100`) is trivial;
3. For `m ∈ {9, 12, 13, 14}`, ZERO balanced `A = 2` circuits exist! -/
theorem three_x_plus_one_balanced_m_1_2_3_4_6_7_8_complete_kill_le_100 :
    (∀ m A, (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 7 ∨ m = 8) →
      1 ≤ A → A ≤ 100 →
      ∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 m x a d →
        (∀ j < m, a j = A ∧ 2 ≤ d j) → ∀ j < m, x j = 1) ∧
    (∀ A, (A = 1 ∨ (3 ≤ A ∧ A ≤ 100)) →
      ∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 5 x a d →
        (∀ j < 5, a j = A ∧ 2 ≤ d j) → ∀ j < 5, x j = 1) ∧
    (∀ m, (m = 9 ∨ m = 12 ∨ m = 13 ∨ m = 14) →
      ∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 m x a d →
        (∀ j < m, a j = 2 ∧ 2 ≤ d j) → False) := by
  have hT1 := check_m1_to_m8_bal_T1_5_100
  have hT35 := check_small_A_T3_and_T5
  have hkill_T1 : ∀ m A {x a d : ℕ → ℕ}, 1 ≤ m → 5 ≤ A → A ≤ 100 →
      HetWaveCircuitPlus57 3 1 m x a d → (∀ j < m, a j = A ∧ 2 ≤ d j) →
      checkBalRange57 m 5 1 96 = true → False := by
    intro m A x a d hm hA5 hA100 hC hbal hrange
    have hchk := checkBalRange57_sound 96 hrange A hA5 (by omega)
    exact balLock_kill_of_check_57 hm (by omega) le_rfl hC hbal (fun j hj => by
      have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
      rw [(hbal j hj).1] at hdiv
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
      have := (hC.1 j hj).2.2.1
      by_contra h0
      have hzero : (x j + 1) / 2 ^ A = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hzero, mul_zero] at hdiv; omega) hchk
  have hkill_234 : ∀ m A {x a d : ℕ → ℕ}, 1 ≤ m → (A = 2 ∨ A = 3 ∨ A = 4) →
      HetWaveCircuitPlus57 3 1 m x a d → (∀ j < m, a j = A ∧ 2 ≤ d j) →
      (A = 2 → checkBalLock57 m 2 3 = true) →
      (A = 3 → checkBalLock57 m 3 3 = true) →
      (A = 4 → checkBalLock57 m 4 3 = true) → False := by
    intro m A x a d hm hA234 hC hbal hc2 hc3 hc4
    have hlifts := three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts hm
    rcases hA234 with rfl | rfl | rfl
    · have ht5 := hlifts.2.2.1 hC hbal
      exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by have := (ht5 j hj).2; simpa using (show 3 ≤ (x j + 1) / 4 by omega))
        (hc2 rfl)
    · have ht3 := hlifts.2.1 (by omega : 3 ≤ 3) (by decide) hC hbal
      exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal ht3 (hc3 rfl)
    · have ht3 := hlifts.2.2.2 hC hbal
      exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by simpa using ht3 j hj) (hc4 rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro m A hm_cases hA1 hA100 x a d hC hbal j hj
    have hm : 1 ≤ m := by rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases hAeq1 : A = 1
    · subst hAeq1
      exact (three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts hm).1 hC hbal j hj
    · exfalso
      by_cases hA5 : 5 ≤ A
      · rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hkill_T1 1 A hm hA5 hA100 hC hbal hT1.1
        · exact hkill_T1 2 A hm hA5 hA100 hC hbal hT1.2.1
        · exact hkill_T1 3 A hm hA5 hA100 hC hbal hT1.2.2.1
        · exact hkill_T1 4 A hm hA5 hA100 hC hbal hT1.2.2.2.1
        · exact hkill_T1 6 A hm hA5 hA100 hC hbal hT1.2.2.2.2.2.1
        · exact hkill_T1 7 A hm hA5 hA100 hC hbal hT1.2.2.2.2.2.2.1
        · exact hkill_T1 8 A hm hA5 hA100 hC hbal hT1.2.2.2.2.2.2.2
      · have hA234 : A = 2 ∨ A = 3 ∨ A = 4 := by omega
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hkill_234 1 A hm hA234 hC hbal (fun _ => hT35.1.1) (fun _ => hT35.1.2.1)
            (fun _ => hT35.1.2.2)
        · exact hkill_234 2 A hm hA234 hC hbal (fun _ => hT35.2.1.1) (fun _ => hT35.2.1.2.1)
            (fun _ => hT35.2.1.2.2)
        · exact hkill_234 3 A hm hA234 hC hbal (fun _ => hT35.2.2.1.1) (fun _ => hT35.2.2.1.2.1)
            (fun _ => hT35.2.2.1.2.2)
        · exact hkill_234 4 A hm hA234 hC hbal (fun _ => hT35.2.2.2.1.1)
            (fun _ => hT35.2.2.2.1.2.1) (fun _ => hT35.2.2.2.1.2.2)
        · exact hkill_234 6 A hm hA234 hC hbal (fun _ => hT35.2.2.2.2.2.1.1)
            (fun _ => hT35.2.2.2.2.2.1.2.1) (fun _ => hT35.2.2.2.2.2.1.2.2)
        · exact hkill_234 7 A hm hA234 hC hbal (fun _ => hT35.2.2.2.2.2.2.1.1)
            (fun _ => hT35.2.2.2.2.2.2.1.2.1) (fun _ => hT35.2.2.2.2.2.2.1.2.2)
        · exact hkill_234 8 A hm hA234 hC hbal (fun _ => hT35.2.2.2.2.2.2.2.1.1)
            (fun _ => hT35.2.2.2.2.2.2.2.1.2.1) (fun _ => hT35.2.2.2.2.2.2.2.1.2.2)
  · intro A hA x a d hC hbal j hj
    rcases hA with rfl | ⟨hA3, hA100⟩
    · exact (three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts (by omega : 1 ≤ 5)).1 hC hbal j hj
    · exfalso
      by_cases hA5 : 5 ≤ A
      · exact hkill_T1 5 A (by omega) hA5 hA100 hC hbal hT1.2.2.2.2.1
      · have hlifts := three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts (by omega : 1 ≤ 5)
        have h34 : A = 3 ∨ A = 4 := by omega
        rcases h34 with rfl | rfl
        · exact balLock_kill_of_check_57 (by omega) (by omega) (by omega) hC hbal
            (hlifts.2.1 (by omega : 3 ≤ 3) (by decide) hC hbal) hT35.2.2.2.2.1.1
        · exact balLock_kill_of_check_57 (by omega) (by omega) (by omega) hC hbal
            (fun i hi => by simpa using hlifts.2.2.2 hC hbal i hi) hT35.2.2.2.2.1.2
  · intro m hm_cases x a d hC hbal
    have hm : 1 ≤ m := by rcases hm_cases with rfl | rfl | rfl | rfl <;> omega
    have ht5 := (three_x_plus_one_balanced_odd_A_and_A2_A4_carry_lifts hm).2.2.1 hC hbal
    rcases hm_cases with rfl | rfl | rfl | rfl
    · exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by simpa using (ht5 j hj).2) hT35.2.2.2.2.2.2.2.2.1
    · exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by simpa using (ht5 j hj).2) hT35.2.2.2.2.2.2.2.2.2.1
    · exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by simpa using (ht5 j hj).2) hT35.2.2.2.2.2.2.2.2.2.2.1
    · exact balLock_kill_of_check_57 hm (by omega) (by omega) hC hbal
        (fun j hj => by simpa using (ht5 j hj).2) hT35.2.2.2.2.2.2.2.2.2.2.2

/-! ## §3. First-Principles `3`-Adic LTE (`∀ r ≥ 1`) & All-`r` Exponential `mod 3^r` Towers -/

private theorem three_adic_two_pow_even_exact_57 :
    ∀ r, 1 ≤ r → ∃ u, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ (r - 1)) = 1 + 3 ^ r * u := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨1, by decide, by decide⟩
    · obtain ⟨u, hu3, huEq⟩ := ih (by omega)
      have hexp : 2 * 3 ^ r = (2 * 3 ^ (r - 1)) * 3 := by
        have : 3 ^ r = 3 ^ (r - 1) * 3 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this]; ring
      refine ⟨u + 3 ^ r * u ^ 2 + 3 ^ (2 * r - 1) * u ^ 3, ?_, ?_⟩
      · have h3r : 3 ^ r % 3 = 0 := by
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hr', pow_succ]; omega
        have h32r : 3 ^ (2 * r - 1) % 3 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, 2 * r - 1 = k + 1 := ⟨2 * r - 2, by omega⟩
          rw [hk, pow_succ]; omega
        have h1 : (3 ^ r * u ^ 2) % 3 = 0 := by rw [Nat.mul_mod, h3r]; simp
        have h2 : (3 ^ (2 * r - 1) * u ^ 3) % 3 = 0 := by rw [Nat.mul_mod, h32r]; simp
        omega
      · rw [Nat.add_sub_cancel, hexp, pow_mul, huEq]
        have h3a : 3 ^ (r + 1) * 3 ^ r = 3 * 3 ^ r * 3 ^ r := by rw [pow_succ]; ring
        have h3b : 3 ^ (r + 1) * 3 ^ (2 * r - 1) = 3 ^ r * 3 ^ r * 3 ^ r := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        calc (1 + 3 ^ r * u) ^ 3
            = 1 + 3 * 3 ^ r * u + 3 * 3 ^ r * 3 ^ r * u ^ 2 + 3 ^ r * 3 ^ r * 3 ^ r * u ^ 3 := by
              ring
          _ = 1 + 3 ^ (r + 1) * u + 3 ^ (r + 1) * 3 ^ r * u ^ 2 +
                3 ^ (r + 1) * 3 ^ (2 * r - 1) * u ^ 3 := by
              rw [← h3a, ← h3b, pow_succ]; ring
          _ = 1 + 3 ^ (r + 1) * (u + 3 ^ r * u ^ 2 + 3 ^ (2 * r - 1) * u ^ 3) := by ring

private theorem three_adic_two_pow_odd_exact_57 :
    ∀ r, 1 ≤ r → ∃ v, v % 3 ≠ 0 ∧ 2 ^ (3 ^ (r - 1)) + 1 = 3 ^ r * v := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨1, by decide, by decide⟩
    · obtain ⟨v, hv3, hvEq⟩ := ih (by omega)
      have hv1 : 1 ≤ v := by omega
      have hexp : 3 ^ r = 3 ^ (r - 1) * 3 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3r1 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by omega)
      have hle_inner : 3 ^ r * v ≤ 3 ^ (2 * r - 1) * v ^ 2 := by
        have hpow : 3 ^ r ≤ 3 ^ (2 * r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hvsq : v ≤ v ^ 2 := by rw [pow_two]; exact Nat.le_mul_self v
        exact Nat.mul_le_mul hpow hvsq
      refine ⟨v * (3 ^ (2 * r - 1) * v ^ 2 - 3 ^ r * v + 1), ?_, ?_⟩
      · have h3r : 3 ^ r % 3 = 0 := by
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hr', pow_succ]; omega
        have h32r : 3 ^ (2 * r - 1) % 3 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, 2 * r - 1 = k + 1 := ⟨2 * r - 2, by omega⟩
          rw [hk, pow_succ]; omega
        have h1 : (3 ^ r * v) % 3 = 0 := by rw [Nat.mul_mod, h3r]; simp
        have h2 : (3 ^ (2 * r - 1) * v ^ 2) % 3 = 0 := by rw [Nat.mul_mod, h32r]; simp
        have hsub : (3 ^ (2 * r - 1) * v ^ 2 - 3 ^ r * v + 1) % 3 = 1 := by omega
        rw [Nat.mul_mod, hsub]; omega
      · have h2pow : 2 ^ (3 ^ r) = (2 ^ (3 ^ (r - 1))) ^ 3 := by rw [hexp, pow_mul]
        rw [Nat.add_sub_cancel, h2pow]
        have h3a : 3 ^ (r + 1) * 3 ^ r = 3 * 3 ^ r * 3 ^ r := by rw [pow_succ]; ring
        have h3b : 3 ^ (r + 1) * 3 ^ (2 * r - 1) = 3 ^ r * 3 ^ r * 3 ^ r := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        zify [hle_inner]
        have haz : ((2 : ℤ) ^ (3 ^ (r - 1))) = (3 ^ r : ℤ) * (v : ℤ) - 1 := by
          have : ((2 : ℤ) ^ (3 ^ (r - 1))) + 1 = (3 ^ r : ℤ) * (v : ℤ) := by
            exact_mod_cast hvEq
          linarith
        have h3az : (3 ^ (r + 1) * 3 ^ r : ℤ) = 3 * 3 ^ r * 3 ^ r := by exact_mod_cast h3a
        have h3bz : (3 ^ (r + 1) * 3 ^ (2 * r - 1) : ℤ) = 3 ^ r * 3 ^ r * 3 ^ r := by
          exact_mod_cast h3b
        have h3p : (3 ^ (r + 1) : ℤ) = 3 * 3 ^ r := by rw [pow_succ]; ring
        rw [haz]
        calc ((3 ^ r : ℤ) * (v : ℤ) - 1) ^ 3 + 1
            = (3 ^ r * 3 ^ r * 3 ^ r : ℤ) * (v : ℤ) ^ 3 - (3 * 3 ^ r * 3 ^ r : ℤ) * (v : ℤ) ^ 2 +
                (3 * 3 ^ r : ℤ) * (v : ℤ) := by ring
          _ = (3 ^ (r + 1) * 3 ^ (2 * r - 1) : ℤ) * (v : ℤ) ^ 3 -
                (3 ^ (r + 1) * 3 ^ r : ℤ) * (v : ℤ) ^ 2 + (3 ^ (r + 1) : ℤ) * (v : ℤ) := by
              rw [← h3bz, ← h3az, ← h3p]
          _ = (3 ^ (r + 1) : ℤ) * ((v : ℤ) *
                ((3 ^ (2 * r - 1) : ℤ) * (v : ℤ) ^ 2 - (3 ^ r : ℤ) * (v : ℤ) + 1)) := by ring

private theorem two_pow_mod_one_of_mul_57 {M a : ℕ} (hM : M ∣ 2 ^ a - 1) :
    ∀ s, M ∣ 2 ^ (a * s) - 1 := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨u, hu⟩ := hM
    obtain ⟨v, hv⟩ := ih
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    have h1s : 1 ≤ 2 ^ (a * s) := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 ^ (a * (s + 1)) = (1 + M * v) * (1 + M * u) := by
      rw [mul_add, mul_one, pow_add]
      have h1 : 2 ^ (a * s) = 1 + M * v := by omega
      have h2 : 2 ^ a = 1 + M * u := by omega
      rw [h1, h2]
    have hexp : (1 + M * v) * (1 + M * u) = 1 + M * (u + v + M * u * v) := by ring
    refine ⟨u + v + M * u * v, ?_⟩
    have hge : 1 ≤ 2 ^ (a * (s + 1)) := Nat.one_le_pow _ _ (by omega)
    omega

private theorem dvd_of_one_add_mod_eq_one_57 {M X : ℕ} (_hM : 2 ≤ M) (hmod : (1 + X) % M = 1) :
    M ∣ X := by
  have h1 : 1 + X = M * ((1 + X) / M) + (1 + X) % M := (Nat.div_add_mod (1 + X) M).symm
  rw [hmod] at h1
  exact ⟨(1 + X) / M, by omega⟩

private theorem three_adic_two_pow_sub_one_dvd_iff_57 :
    ∀ r, 1 ≤ r → ∀ n, 3 ^ r ∣ 2 ^ n - 1 ↔ 2 * 3 ^ (r - 1) ∣ n := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      intro n
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      constructor
      · intro ⟨u, hu⟩
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
        have hmod : 2 ^ n % 3 = 1 := by omega
        have hpar : ∀ k, 2 ^ (2 * k) % 3 = 1 ∧ 2 ^ (2 * k + 1) % 3 = 2 := by
          intro k
          induction k with
          | zero => decide
          | succ k ihk =>
            constructor
            · rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ihk.1]; decide
            · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ihk.2]; decide
        by_contra hnot2
        have hodd : n = 2 * (n / 2) + 1 := by omega
        rw [hodd] at hmod
        have := (hpar (n / 2)).2
        omega
      · intro ⟨s, hs⟩
        rw [hs]
        exact two_pow_mod_one_of_mul_57 (by decide : 3 ∣ 2 ^ 2 - 1) s
    · intro n
      rw [Nat.add_sub_cancel]
      constructor
      · intro hdvd
        have hdvd_prev : 3 ^ r ∣ 2 ^ n - 1 :=
          Nat.dvd_trans ⟨3, by rw [pow_succ]⟩ hdvd
        have hprev := (ih (by omega) n).mp hdvd_prev
        obtain ⟨q, rfl⟩ := hprev
        obtain ⟨u, hu3, huEq⟩ := three_adic_two_pow_even_exact_57 r (by omega)
        obtain ⟨u', _, hu'Eq⟩ := three_adic_two_pow_even_exact_57 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        set s := q / 3
        set rem := q % 3
        have hqeq : q = 3 * s + rem := by omega
        have hrem_lt : rem < 3 := Nat.mod_lt q (by omega)
        have hexp : 2 * 3 ^ (r - 1) * q = (2 * 3 ^ r) * s + (2 * 3 ^ (r - 1)) * rem := by
          have h3r : 3 ^ r = 3 ^ (r - 1) * 3 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hqeq, h3r]; ring
        have hperiod : 3 ^ (r + 1) ∣ 2 ^ ((2 * 3 ^ r) * s) - 1 :=
          two_pow_mod_one_of_mul_57 ⟨u', by omega⟩ s
        obtain ⟨w, hw⟩ := hperiod
        have h1per : 1 ≤ 2 ^ ((2 * 3 ^ r) * s) := Nat.one_le_pow _ _ (by omega)
        have h2per : 2 ^ ((2 * 3 ^ r) * s) = 1 + 3 ^ (r + 1) * w := by omega
        have h1tot : 1 ≤ 2 ^ (2 * 3 ^ (r - 1) * q) := Nat.one_le_pow _ _ (by omega)
        obtain ⟨z, hz⟩ := hdvd
        have hge3 : 3 ≤ 3 ^ (r + 1) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmod_tot : 2 ^ (2 * 3 ^ (r - 1) * q) % 3 ^ (r + 1) = 1 := by
          have h2eq : 2 ^ (2 * 3 ^ (r - 1) * q) = 1 + 3 ^ (r + 1) * z := by omega
          rw [h2eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hexp, pow_add, Nat.mul_mod, h2per] at hmod_tot
        have hper1 : (1 + 3 ^ (r + 1) * w) % 3 ^ (r + 1) = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hper1, one_mul, Nat.mod_mod] at hmod_tot
        have hrem0 : rem = 0 := by
          by_contra hne0
          have hrem12 : rem = 1 ∨ rem = 2 := by omega
          rcases hrem12 with h1 | h2
          · rw [h1, mul_one, huEq] at hmod_tot
            have hdvd_u : 3 ^ (r + 1) ∣ 3 ^ r * u :=
              dvd_of_one_add_mod_eq_one_57 (by omega) hmod_tot
            obtain ⟨t, ht⟩ := hdvd_u
            rw [pow_succ 3 r, mul_assoc] at ht
            have hu3t : u = 3 * t :=
              Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 3)) ht
            omega
          · rw [h2, pow_mul, huEq] at hmod_tot
            have hsq : (1 + 3 ^ r * u) ^ 2 = 1 + 3 ^ r * (2 * u + 3 ^ r * u ^ 2) := by ring
            rw [hsq] at hmod_tot
            have hdvd_u : 3 ^ (r + 1) ∣ 3 ^ r * (2 * u + 3 ^ r * u ^ 2) :=
              dvd_of_one_add_mod_eq_one_57 (by omega) hmod_tot
            obtain ⟨t, ht⟩ := hdvd_u
            rw [pow_succ 3 r, mul_assoc] at ht
            have h3t : 2 * u + 3 ^ r * u ^ 2 = 3 * t :=
              Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 3)) ht
            have h3r : 3 ^ r % 3 = 0 := by
              obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              rw [hr', pow_succ]; omega
            have hsq0 : (3 ^ r * u ^ 2) % 3 = 0 := by rw [Nat.mul_mod, h3r]; simp
            omega
        refine ⟨s, ?_⟩
        rw [hexp, hrem0, mul_zero, add_zero]
      · intro ⟨s, hs⟩
        rw [hs]
        obtain ⟨u', _, hu'Eq⟩ := three_adic_two_pow_even_exact_57 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        exact two_pow_mod_one_of_mul_57 ⟨u', by omega⟩ s

private theorem three_adic_two_pow_add_one_dvd_iff_57 (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    3 ^ r ∣ 2 ^ n + 1 ↔ 3 ^ (r - 1) ∣ n ∧ (n / 3 ^ (r - 1)) % 2 = 1 := by
  constructor
  · intro hdvd
    have hdvd2n : 3 ^ r ∣ 2 ^ (2 * n) - 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      have hfact : 2 ^ (2 * n) - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
        rw [mul_comm 2 n, pow_mul]
        zify [h1, (show 1 ≤ (2 ^ n) ^ 2 by nlinarith)]; ring
      rw [hfact]
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)
    have h2dvd := (three_adic_two_pow_sub_one_dvd_iff_57 r hr (2 * n)).mp hdvd2n
    obtain ⟨q, hq⟩ := h2dvd
    have hn : n = 3 ^ (r - 1) * q := by linarith
    have h3dvd : 3 ^ (r - 1) ∣ n := ⟨q, hn⟩
    refine ⟨h3dvd, ?_⟩
    have hqeq : n / 3 ^ (r - 1) = q := by
      rw [hn, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 3))]
    rw [hqeq]
    by_contra hnotodd
    have heven : 2 ∣ q := ⟨q / 2, by omega⟩
    obtain ⟨s, rfl⟩ := heven
    have h2mul : 2 * 3 ^ (r - 1) ∣ n := ⟨s, by linarith⟩
    have hsub1 := (three_adic_two_pow_sub_one_dvd_iff_57 r hr n).mpr h2mul
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    obtain ⟨u, hu⟩ := hdvd
    obtain ⟨v, hv⟩ := hsub1
    have hge3 : 3 ≤ 3 ^ r := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
    have hdiff : 2 = 3 ^ r * (u - v) := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hpos : 1 ≤ u - v := by
      by_contra h0
      have hz : u - v = 0 := by omega
      rw [hz, mul_zero] at hdiff; omega
    have := Nat.mul_le_mul hge3 hpos
    omega
  · intro ⟨⟨q, hq⟩, hqodd⟩
    rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 3))] at hqodd
    rw [hq]
    obtain ⟨s, rfl⟩ : ∃ s, q = 2 * s + 1 := ⟨q / 2, by omega⟩
    obtain ⟨v, _, hvEq⟩ := three_adic_two_pow_odd_exact_57 r hr
    obtain ⟨u, _, huEq⟩ := three_adic_two_pow_even_exact_57 r hr
    have hperiod : 3 ^ r ∣ 2 ^ ((2 * 3 ^ (r - 1)) * s) - 1 :=
      two_pow_mod_one_of_mul_57 ⟨u, by omega⟩ s
    obtain ⟨w, hw⟩ := hperiod
    have h1per : 1 ≤ 2 ^ ((2 * 3 ^ (r - 1)) * s) := Nat.one_le_pow _ _ (by omega)
    have h2per : 2 ^ ((2 * 3 ^ (r - 1)) * s) = 1 + 3 ^ r * w := by omega
    have hexp : 3 ^ (r - 1) * (2 * s + 1) = (2 * 3 ^ (r - 1)) * s + 3 ^ (r - 1) := by ring
    rw [hexp, pow_add, h2per]
    refine ⟨w * 2 ^ (3 ^ (r - 1)) + v, ?_⟩
    calc (1 + 3 ^ r * w) * 2 ^ (3 ^ (r - 1)) + 1
        = 3 ^ r * w * 2 ^ (3 ^ (r - 1)) + (2 ^ (3 ^ (r - 1)) + 1) := by ring
      _ = 3 ^ r * w * 2 ^ (3 ^ (r - 1)) + 3 ^ r * v := by rw [hvEq]
      _ = 3 ^ r * (w * 2 ^ (3 ^ (r - 1)) + v) := by ring

/-! ### Exact `64/63` (`T = 3^r`) & `32/27` (`T = 1`) Uniform Ratio Bounds for ALL `r ≥ 2` -/

private theorem ratio_64_63_all_r_57 :
    ∀ r, 2 ≤ r → 63 * (2 ^ r * (3 ^ (2 * r) - 1)) ≤ 64 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) := by
  have haux : ∀ r, 2 ≤ r → 64 * 3 ^ r ≤ 2 ^ r * (9 ^ r + 63) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr1 : r = 1
      · subst hr1; decide
      · have hih := ih (by omega)
        have h9ge : 9 ≤ 9 ^ r := by
          calc 9 = 9 ^ 1 := by decide
            _ ≤ 9 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        calc 64 * 3 ^ (r + 1)
            = 3 * (64 * 3 ^ r) := by rw [pow_succ]; ring
          _ ≤ 3 * (2 ^ r * (9 ^ r + 63)) := Nat.mul_le_mul_left 3 hih
          _ = 2 ^ r * (3 * 9 ^ r + 189) := by ring
          _ ≤ 2 ^ r * (18 * 9 ^ r + 126) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (r + 1) * (9 ^ (r + 1) + 63) := by rw [pow_succ 2, pow_succ 9]; ring
  intro r hr
  have h1 : 1 ≤ 3 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 3 ^ r * 2 ^ r := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h9 : 3 ^ (2 * r) = 9 ^ r := by rw [pow_mul]; norm_num
  have hkey := haux r hr
  zify [h1, h2]
  have h9z : (3 ^ (2 * r) : ℤ) = (9 ^ r : ℤ) := by exact_mod_cast h9
  have hkeyz : (64 * 3 ^ r : ℤ) ≤ (2 ^ r * (9 ^ r + 63) : ℤ) := by exact_mod_cast hkey
  have h3sq : (3 ^ r * 3 ^ r : ℤ) = (3 ^ (2 * r) : ℤ) := by
    rw [← pow_add, show r + r = 2 * r by omega]
  have hdiff : (64 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) : ℤ) -
      63 * (2 ^ r * (3 ^ (2 * r) - 1)) = 2 ^ r * (9 ^ r + 63) - 64 * 3 ^ r := by
    rw [← h9z, ← h3sq]; ring
  linarith

private theorem ratio_301_300_all_r_ge3_57 :
    ∀ r, 3 ≤ r → 300 * (2 ^ r * (3 ^ (2 * r) - 1)) ≤ 301 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) := by
  have haux : ∀ r, 3 ≤ r → 301 * 3 ^ r ≤ 2 ^ r * (9 ^ r + 300) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr2 : r = 2
      · subst hr2; decide
      · have hih := ih (by omega)
        have h9ge : 81 ≤ 9 ^ r := by
          calc 81 = 9 ^ 2 := by decide
            _ ≤ 9 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        calc 301 * 3 ^ (r + 1)
            = 3 * (301 * 3 ^ r) := by rw [pow_succ]; ring
          _ ≤ 3 * (2 ^ r * (9 ^ r + 300)) := Nat.mul_le_mul_left 3 hih
          _ = 2 ^ r * (3 * 9 ^ r + 900) := by ring
          _ ≤ 2 ^ r * (18 * 9 ^ r + 600) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (r + 1) * (9 ^ (r + 1) + 300) := by rw [pow_succ 2, pow_succ 9]; ring
  intro r hr
  have h1 : 1 ≤ 3 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 3 ^ r * 2 ^ r := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h9 : 3 ^ (2 * r) = 9 ^ r := by rw [pow_mul]; norm_num
  have hkey := haux r hr
  zify [h1, h2]
  have h9z : (3 ^ (2 * r) : ℤ) = (9 ^ r : ℤ) := by exact_mod_cast h9
  have hkeyz : (301 * 3 ^ r : ℤ) ≤ (2 ^ r * (9 ^ r + 300) : ℤ) := by exact_mod_cast hkey
  have h3sq : (3 ^ r * 3 ^ r : ℤ) = (3 ^ (2 * r) : ℤ) := by
    rw [← pow_add, show r + r = 2 * r by omega]
  have hdiff : (301 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) : ℤ) -
      300 * (2 ^ r * (3 ^ (2 * r) - 1)) = 2 ^ r * (9 ^ r + 300) - 301 * 3 ^ r := by
    rw [← h9z, ← h3sq]; ring
  linarith

private theorem ratio_32_27_all_r_57 :
    ∀ r, 2 ≤ r → 27 * (2 ^ r * (3 ^ r - 1)) ≤ 32 * (3 ^ r * (2 ^ r - 1)) := by
  have haux : ∀ r, 2 ≤ r → 32 * 3 ^ r ≤ 5 * 2 ^ r * 3 ^ r + 27 * 2 ^ r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr1 : r = 1
      · subst hr1; decide
      · have hih := ih (by omega)
        calc 32 * 3 ^ (r + 1)
            = 3 * (32 * 3 ^ r) := by rw [pow_succ]; ring
          _ ≤ 3 * (5 * 2 ^ r * 3 ^ r + 27 * 2 ^ r) := Nat.mul_le_mul_left 3 hih
          _ = 15 * 2 ^ r * 3 ^ r + 81 * 2 ^ r := by ring
          _ ≤ 30 * 2 ^ r * 3 ^ r + 54 * 2 ^ r := by
              have h3ge : 9 ≤ 3 ^ r := by
                calc 9 = 3 ^ 2 := by decide
                  _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
              have := Nat.mul_le_mul_left (2 ^ r) h3ge
              nlinarith
          _ = 5 * 2 ^ (r + 1) * 3 ^ (r + 1) + 27 * 2 ^ (r + 1) := by
              rw [pow_succ 2, pow_succ 3]; ring
  intro r hr
  have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hkey := haux r hr
  zify [h1, h2]
  have hkeyz : (32 * 3 ^ r : ℤ) ≤ (5 * 2 ^ r * 3 ^ r + 27 * 2 ^ r : ℤ) := by exact_mod_cast hkey
  nlinarith

private theorem three_x_plus_one_valley_carry_congruence_57 {m : ℕ} {x a d : ℕ → ℕ}
    (_hm : 1 ≤ m) (hC : HetWaveCircuitPlus57 3 1 m x a d) {j : ℕ} (hj : j < m) :
    3 ^ a j ∣ 2 ^ (d j - 1) * x ((j + 1) % m) + 1 := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hW
  have h2le3 : 2 ^ a j ≤ 3 ^ a j := pow_le_pow_left_57 (by omega) (a j)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hEq : 2 ^ a j * (2 ^ (d j - 1) * x ((j + 1) % m) + 1) = 3 ^ a j * (x j + 1) := by
    rw [h2split] at hW
    zify [h2le3] at hW ⊢
    linarith
  have hdvd : 3 ^ a j ∣ 2 ^ a j * (2 ^ (d j - 1) * x ((j + 1) % m) + 1) := ⟨x j + 1, hEq⟩
  exact (three_pow_coprime_two_pow_57 (a j) (a j)).dvd_of_dvd_mul_left hdvd

private theorem rational_slope_engine_clean_57 {m A T dmin p u : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hT : 1 ≤ T) (hdmin : 1 ≤ dmin)
    (hC : HetWaveCircuitPlus57 3 1 m x a d)
    (haA : ∀ j < m, A ≤ a j)
    (hdM : ∀ j < m, dmin ≤ d j)
    (htT : ∀ j < m, T ≤ (x j + 1) / 2 ^ a j)
    (hcrit : 3 ^ p * (2 ^ A * (T * 3 ^ A - 1)) ^ u <
      2 ^ (p + u * (dmin - 1)) * (3 ^ A * (T * 2 ^ A - 1)) ^ u) :
    p * m < u * sumPref57 a m := by
  set k := sumPref57 a m
  set S := sumPref57 (fun j => a j - 1 + d j) m
  have h1lt : 1 < T * 2 ^ A := by
    have h2A : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA
    nlinarith
  have hlock := universal_T_lifted_het_lock_57 (by omega : 3 ≤ 3) hm hA h1lt hC haA
    (fun j hj => by simpa using htT j hj)
  have hSle : k + m * (dmin - 1) ≤ S := by
    have h1 : sumPref57 (fun j => a j + (dmin - 1)) m ≤
        sumPref57 (fun j => a j - 1 + d j) m := by
      apply sumPref57_le
      intro j hj
      have := (hC.1 j hj).1
      have := hdM j hj
      omega
    rw [sumPref57_add_fun, sumPref57_const] at h1
    exact h1
  have hcoupled :
      3 ^ (m * A) * (T * 2 ^ A - 1) ^ m * 2 ^ (k + m * (dmin - 1)) ≤
        2 ^ (m * A) * (T * 3 ^ A - 1) ^ m * 3 ^ k := by
    calc 3 ^ (m * A) * (T * 2 ^ A - 1) ^ m * 2 ^ (k + m * (dmin - 1))
        ≤ 3 ^ (m * A) * (T * 2 ^ A - 1) ^ m * 2 ^ S :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hSle)
      _ ≤ 2 ^ (m * A) * (T * 3 ^ A - 1) ^ m * 3 ^ k := hlock
  by_contra hge
  have huk : u * k ≤ p * m := Nat.le_of_not_gt hge
  have hpowu := pow_le_pow_left_57 hcoupled u
  have h23 : 2 ^ (p * m - u * k) ≤ 3 ^ (p * m - u * k) := pow_le_pow_left_57 (by omega) _
  have hcomb := Nat.mul_le_mul hpowu h23
  have h2L : 2 ^ ((k + m * (dmin - 1)) * u) * 2 ^ (p * m - u * k) =
      2 ^ ((p + u * (dmin - 1)) * m) := by
    rw [← pow_add]
    congr 1
    have h1 : (k + m * (dmin - 1)) * u = u * k + u * (dmin - 1) * m := by ring
    have h2 : (p + u * (dmin - 1)) * m = p * m + u * (dmin - 1) * m := by ring
    omega
  have h3R : 3 ^ (k * u) * 3 ^ (p * m - u * k) = 3 ^ (p * m) := by
    rw [← pow_add]
    congr 1
    have : k * u = u * k := by ring
    omega
  have hL :
      (3 ^ (m * A) * (T * 2 ^ A - 1) ^ m * 2 ^ (k + m * (dmin - 1))) ^ u * 2 ^ (p * m - u * k) =
        (2 ^ (p + u * (dmin - 1)) * (3 ^ A * (T * 2 ^ A - 1)) ^ u) ^ m := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul 3, ← pow_mul (T * 2 ^ A - 1), ← pow_mul 2,
        ← pow_mul 2, ← pow_mul (3 ^ A * (T * 2 ^ A - 1)), mul_pow (3 ^ A), ← pow_mul 3]
    rw [show m * A * u = A * (u * m) by ring, show m * u = u * m by ring]
    calc 3 ^ (A * (u * m)) * (T * 2 ^ A - 1) ^ (u * m) * 2 ^ ((k + m * (dmin - 1)) * u) *
            2 ^ (p * m - u * k)
        = 3 ^ (A * (u * m)) * (T * 2 ^ A - 1) ^ (u * m) *
            (2 ^ ((k + m * (dmin - 1)) * u) * 2 ^ (p * m - u * k)) := by ring
      _ = 3 ^ (A * (u * m)) * (T * 2 ^ A - 1) ^ (u * m) * 2 ^ ((p + u * (dmin - 1)) * m) := by
          rw [h2L]
      _ = 2 ^ ((p + u * (dmin - 1)) * m) * (3 ^ (A * (u * m)) * (T * 2 ^ A - 1) ^ (u * m)) := by
          ring
  have hR :
      (2 ^ (m * A) * (T * 3 ^ A - 1) ^ m * 3 ^ k) ^ u * 3 ^ (p * m - u * k) =
        (3 ^ p * (2 ^ A * (T * 3 ^ A - 1)) ^ u) ^ m := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul 2, ← pow_mul (T * 3 ^ A - 1), ← pow_mul 3,
        ← pow_mul 3, ← pow_mul (2 ^ A * (T * 3 ^ A - 1)), mul_pow (2 ^ A), ← pow_mul 2]
    rw [show m * A * u = A * (u * m) by ring, show m * u = u * m by ring]
    calc 2 ^ (A * (u * m)) * (T * 3 ^ A - 1) ^ (u * m) * 3 ^ (k * u) * 3 ^ (p * m - u * k)
        = 2 ^ (A * (u * m)) * (T * 3 ^ A - 1) ^ (u * m) *
            (3 ^ (k * u) * 3 ^ (p * m - u * k)) := by ring
      _ = 2 ^ (A * (u * m)) * (T * 3 ^ A - 1) ^ (u * m) * 3 ^ (p * m) := by rw [h3R]
      _ = 3 ^ (p * m) * (2 ^ (A * (u * m)) * (T * 3 ^ A - 1) ^ (u * m)) := by ring
  rw [hL, hR] at hcomb
  have hroot := le_of_pow_le_pow_left_57 hm hcomb
  omega

private theorem check_41_12_const_57 :
    3 ^ 41 < 2 ^ 65 ∧
    pow128_57 3 369 * 301 ^ 12 < pow128_57 2 585 * 300 ^ 12 := by
  decide

private theorem pow_41_12_301_all_r_ge3_57 (r : ℕ) (hr3 : 3 ≤ r) :
    3 ^ (41 * 3 ^ (r - 1)) * 301 ^ 12 < 2 ^ (65 * 3 ^ (r - 1)) * 300 ^ 12 := by
  have h341_lt : 3 ^ 41 < 2 ^ 65 := check_41_12_const_57.1
  have h3r_ge9 : 9 ≤ 3 ^ (r - 1) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_tail : 3 ^ (41 * (3 ^ (r - 1) - 9)) ≤ 2 ^ (65 * (3 ^ (r - 1) - 9)) := by
    rw [pow_mul 3 41, pow_mul 2 65]
    exact pow_le_pow_left_57 (Nat.le_of_lt h341_lt) _
  have h3split : 3 ^ (41 * 3 ^ (r - 1)) = 3 ^ 369 * 3 ^ (41 * (3 ^ (r - 1) - 9)) := by
    rw [← pow_add]; congr 1; omega
  have h2split : 2 ^ (65 * 3 ^ (r - 1)) = 2 ^ 585 * 2 ^ (65 * (3 ^ (r - 1) - 9)) := by
    rw [← pow_add]; congr 1; omega
  have hbase_const : 3 ^ 369 * 301 ^ 12 < 2 ^ 585 * 300 ^ 12 := by
    have h := check_41_12_const_57.2
    rw [pow128_57_eq, pow128_57_eq] at h
    exact h
  have hpos_tail : 0 < 2 ^ (65 * (3 ^ (r - 1) - 9)) := Nat.pow_pos (by decide)
  rw [h3split, h2split]
  calc 3 ^ 369 * 3 ^ (41 * (3 ^ (r - 1) - 9)) * 301 ^ 12
      = (3 ^ 369 * 301 ^ 12) * 3 ^ (41 * (3 ^ (r - 1) - 9)) := by rw [mul_right_comm]
    _ ≤ (3 ^ 369 * 301 ^ 12) * 2 ^ (65 * (3 ^ (r - 1) - 9)) :=
        Nat.mul_le_mul_left _ hpow_tail
    _ < (2 ^ 585 * 300 ^ 12) * 2 ^ (65 * (3 ^ (r - 1) - 9)) :=
        Nat.mul_lt_mul_of_pos_right hbase_const hpos_tail
    _ = 2 ^ 585 * 2 ^ (65 * (3 ^ (r - 1) - 9)) * 300 ^ 12 := by rw [mul_right_comm]

/-- **Public Theorem 5 (First-Principles `3`-Adic LTE + Automatic `T = 3^r` Lift + Universal
All-`r` (`∀ r ≥ 2` TO INFINITY!), All-`m` (`∀ m ≥ 1`) Exponential `mod 3^r` Coupled
Average-Ascent Towers)**:
1. **Exact `3`-Adic Order of `2` (`∀ r ≥ 1`)**:
   `3 ^ r ∣ 2 ^ n - 1 ↔ 2 * 3 ^ (r - 1) ∣ n` and
   `3 ^ r ∣ 2 ^ n + 1 ↔ 3 ^ (r - 1) ∣ n ∧ (n / 3 ^ (r - 1)) % 2 = 1`;
2. **Automatic `T = 3^r` Lift & Zero-Subtraction All-`(-1 mod 3^r)` Exponential Towers
   (`∀ r ≥ 2, ∀ m ≥ 1`, ARBITRARY heterogeneous `a j ≥ r`, `2 ≤ d j`, `3 ^ r ∣ x j + 1`)**:
   - `∀ j < m, 3 ^ r ∣ ((x j + 1) / 2 ^ a j) ∧ 3 ^ r ≤ (x j + 1) / 2 ^ a j`,
   - `∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j`,
   - **`17 * 3 ^ (r - 1) * m < 5 * sumPref57 a m`** (`∀ r ≥ 2` TO INFINITY!),
   - **`41 * 3 ^ (r - 1) * m < 12 * sumPref57 a m`** (`∀ r ≥ 3` TO INFINITY, `[MN2B]`,
     within `0.07%` of `2 / log_2(3/2)`!);
3. **All-`(±1 mod 3^r)` Exponential Tower (`∀ r ≥ 2, ∀ m ≥ 1`, ARBITRARY heterogeneous `a j ≥ r`,
   `2 ≤ d j`, `3 ^ r ∣ x j + 1 ∨ 3 ^ r ∣ x j - 1`)**:
   - `∀ j < m, 3 ^ (r - 1) ∣ d j - 1 ∧ 3 ^ (r - 1) + 1 ≤ d j`,
   - **`(17 * 3 ^ (r - 1) - 4) * m < 10 * sumPref57 a m`** (`∀ r ≥ 2` TO INFINITY!)! -/
theorem universal_all_r_three_adic_lte_and_exponential_mod_3powr_coupled_towers :
    (∀ r, 1 ≤ r → ∀ n,
      (3 ^ r ∣ 2 ^ n - 1 ↔ 2 * 3 ^ (r - 1) ∣ n) ∧
      (3 ^ r ∣ 2 ^ n + 1 ↔ 3 ^ (r - 1) ∣ n ∧ (n / 3 ^ (r - 1)) % 2 = 1)) ∧
    (∀ {r m : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → 1 ≤ m →
      HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, r ≤ a j ∧ 2 ≤ d j ∧ 3 ^ r ∣ x j + 1) →
      (∀ j < m, 3 ^ r ∣ ((x j + 1) / 2 ^ a j) ∧ 3 ^ r ≤ (x j + 1) / 2 ^ a j) ∧
      (∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j) ∧
      17 * 3 ^ (r - 1) * m < 5 * sumPref57 a m ∧
      (3 ≤ r → 41 * 3 ^ (r - 1) * m < 12 * sumPref57 a m)) ∧
    (∀ {r m : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → 1 ≤ m →
      HetWaveCircuitPlus57 3 1 m x a d →
      (∀ j < m, r ≤ a j ∧ 2 ≤ d j ∧ (3 ^ r ∣ x j + 1 ∨ 3 ^ r ∣ x j - 1)) →
      (∀ j < m, 3 ^ (r - 1) ∣ d j - 1 ∧ 3 ^ (r - 1) + 1 ≤ d j) ∧
      (17 * 3 ^ (r - 1) - 4) * m < 10 * sumPref57 a m) := by
  refine ⟨fun r hr n => ⟨three_adic_two_pow_sub_one_dvd_iff_57 r hr n,
      three_adic_two_pow_add_one_dvd_iff_57 r hr n⟩, ?_, ?_⟩
  · -- Tower 1: All (-1 mod 3^r) with automatic T = 3^r lift!
    intro r m x a d hr hm hC hhyp
    have ht_lift : ∀ j < m, 3 ^ r ∣ ((x j + 1) / 2 ^ a j) ∧ 3 ^ r ≤ (x j + 1) / 2 ^ a j := by
      intro j hj
      have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
      have h3r_dvd : 3 ^ r ∣ 2 ^ a j * ((x j + 1) / 2 ^ a j) := by
        rw [hdiv]; exact (hhyp j hj).2.2
      have hdvd_t := (three_pow_coprime_two_pow_57 r (a j)).dvd_of_dvd_mul_left h3r_dvd
      have htpos : 0 < (x j + 1) / 2 ^ a j := by
        by_contra h0
        have hzero : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [hzero, mul_zero] at hdiv; omega
      exact ⟨hdvd_t, Nat.le_of_dvd htpos hdvd_t⟩
    have hd_lb : ∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j := by
      intro j hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hvc := three_x_plus_one_valley_carry_congruence_57 hm hC hj
      have h3r_vc : 3 ^ r ∣ 2 ^ (d j - 1) * x ((j + 1) % m) + 1 :=
        Nat.dvd_trans (Nat.pow_dvd_pow 3 (hhyp j hj).1) hvc
      obtain ⟨s, hs⟩ := (hhyp _ hj').2.2
      obtain ⟨w, hw⟩ := h3r_vc
      have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hsub_dvd : 3 ^ r ∣ 2 ^ (d j - 1) - 1 := by
        refine ⟨2 ^ (d j - 1) * s - w, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hEq : 2 ^ (d j - 1) * (x ((j + 1) % m) + 1) =
            (2 ^ (d j - 1) * x ((j + 1) % m) + 1) + (2 ^ (d j - 1) - 1) := by
          zify [h1d]; ring
        rw [hs, hw] at hEq
        have hcomm : 3 ^ r * (2 ^ (d j - 1) * s) = 2 ^ (d j - 1) * (3 ^ r * s) := by ring
        rw [← hcomm] at hEq
        omega
      have hord := (three_adic_two_pow_sub_one_dvd_iff_57 r (by omega) (d j - 1)).mp hsub_dvd
      have hdj2 : 2 ≤ d j := (hhyp j hj).2.1
      have hle := Nat.le_of_dvd (by omega : 0 < d j - 1) hord
      exact ⟨hord, by omega⟩
    refine ⟨ht_lift, hd_lb, ?_, ?_⟩
    · have hcrit :
          3 ^ (17 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 5 <
            2 ^ (17 * 3 ^ (r - 1) + 5 * (2 * 3 ^ (r - 1) + 1 - 1)) *
              (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5 := by
        have hrat := ratio_64_63_all_r_57 r hr
        rw [show 2 * r = r + r by omega, pow_add] at hrat
        have hrat5 := pow_le_pow_left_57 hrat 5
        rw [mul_pow 63, mul_pow 64] at hrat5
        have h317_lt : 3 ^ 17 < 2 ^ 27 := by decide
        have hbase_const : 3 ^ 51 * 64 ^ 5 < 2 ^ 81 * 63 ^ 5 := by decide
        have h3r_ge3 : 3 ≤ 3 ^ (r - 1) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_tail : 3 ^ (17 * (3 ^ (r - 1) - 3)) ≤ 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
          rw [pow_mul 3 17, pow_mul 2 27]
          exact pow_le_pow_left_57 (Nat.le_of_lt h317_lt) _
        have hmain_64 :
            3 ^ (17 * 3 ^ (r - 1)) * 64 ^ 5 < 2 ^ (27 * 3 ^ (r - 1)) * 63 ^ 5 := by
          have h3split : 3 ^ (17 * 3 ^ (r - 1)) = 3 ^ 51 * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by
            rw [← pow_add]; congr 1; omega
          have h2split : 2 ^ (27 * 3 ^ (r - 1)) = 2 ^ 81 * 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
            rw [← pow_add]; congr 1; omega
          rw [h3split, h2split]
          calc 3 ^ 51 * 3 ^ (17 * (3 ^ (r - 1) - 3)) * 64 ^ 5
              = (3 ^ 51 * 64 ^ 5) * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by ring
            _ ≤ (3 ^ 51 * 64 ^ 5) * 2 ^ (27 * (3 ^ (r - 1) - 3)) :=
                Nat.mul_le_mul_left _ hpow_tail
            _ < (2 ^ 81 * 63 ^ 5) * 2 ^ (27 * (3 ^ (r - 1) - 3)) :=
                Nat.mul_lt_mul_of_pos_right hbase_const (Nat.pow_pos (by omega))
            _ = 2 ^ 81 * 2 ^ (27 * (3 ^ (r - 1) - 3)) * 63 ^ 5 := by ring
        have hexp2 : 17 * 3 ^ (r - 1) + 5 * (2 * 3 ^ (r - 1) + 1 - 1) = 27 * 3 ^ (r - 1) := by
          omega
        rw [hexp2]
        have hpos_R : 0 < (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5 := by
          have hge2 : 2 ≤ 3 ^ r * 2 ^ r := by
            have h1 : 3 ≤ 3 ^ r := by
              calc 3 = 3 ^ 1 := by decide
                _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
            nlinarith
          exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
        have hmul :
            63 ^ 5 * (3 ^ (17 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 5) <
              63 ^ 5 * (2 ^ (27 * 3 ^ (r - 1)) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5) := by
          calc 63 ^ 5 * (3 ^ (17 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 5)
              = 3 ^ (17 * 3 ^ (r - 1)) * (63 ^ 5 * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 5) := by ring
            _ ≤ 3 ^ (17 * 3 ^ (r - 1)) * (64 ^ 5 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5) :=
                Nat.mul_le_mul_left _ hrat5
            _ = (3 ^ (17 * 3 ^ (r - 1)) * 64 ^ 5) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5 := by ring
            _ < (2 ^ (27 * 3 ^ (r - 1)) * 63 ^ 5) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5 :=
                Nat.mul_lt_mul_of_pos_right hmain_64 hpos_R
            _ = 63 ^ 5 * (2 ^ (27 * 3 ^ (r - 1)) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 5) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact rational_slope_engine_clean_57 (dmin := 2 * 3 ^ (r - 1) + 1) hm (by omega)
        (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hhyp j hj).1)
        (fun j hj => (hd_lb j hj).2) (fun j hj => (ht_lift j hj).2) hcrit
    · -- Sharp [MN2B] 41 * 3^(r-1) * m < 12 * k for ALL r >= 3!
      intro hr3
      have hcrit41 :
          3 ^ (41 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 12 <
            2 ^ (41 * 3 ^ (r - 1) + 12 * (2 * 3 ^ (r - 1) + 1 - 1)) *
              (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12 := by
        have hrat := ratio_301_300_all_r_ge3_57 r hr3
        rw [show 2 * r = r + r by omega, pow_add] at hrat
        have hrat12 := pow_le_pow_left_57 hrat 12
        rw [mul_pow 300, mul_pow 301] at hrat12
        have hmain_301 := pow_41_12_301_all_r_ge3_57 r hr3
        have hexp2 : 41 * 3 ^ (r - 1) + 12 * (2 * 3 ^ (r - 1) + 1 - 1) = 65 * 3 ^ (r - 1) := by
          omega
        rw [hexp2]
        have hpos_R : 0 < (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12 := by
          have hge2 : 2 ≤ 3 ^ r * 2 ^ r := by
            have h1 : 3 ≤ 3 ^ r := by
              calc 3 = 3 ^ 1 := by decide
                _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
            nlinarith
          exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
        have hmul :
            300 ^ 12 * (3 ^ (41 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 12) <
              300 ^ 12 * (2 ^ (65 * 3 ^ (r - 1)) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12) := by
          calc 300 ^ 12 * (3 ^ (41 * 3 ^ (r - 1)) * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 12)
              = 3 ^ (41 * 3 ^ (r - 1)) * (300 ^ 12 * (2 ^ r * (3 ^ r * 3 ^ r - 1)) ^ 12) := by ring
            _ ≤ 3 ^ (41 * 3 ^ (r - 1)) * (301 ^ 12 * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12) :=
                Nat.mul_le_mul_left _ hrat12
            _ = (3 ^ (41 * 3 ^ (r - 1)) * 301 ^ 12) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12 := by ring
            _ < (2 ^ (65 * 3 ^ (r - 1)) * 300 ^ 12) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12 :=
                Nat.mul_lt_mul_of_pos_right hmain_301 hpos_R
            _ = 300 ^ 12 * (2 ^ (65 * 3 ^ (r - 1)) * (3 ^ r * (3 ^ r * 2 ^ r - 1)) ^ 12) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact rational_slope_engine_clean_57 (dmin := 2 * 3 ^ (r - 1) + 1) hm (by omega)
        (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hhyp j hj).1)
        (fun j hj => (hd_lb j hj).2) (fun j hj => (ht_lift j hj).2) hcrit41
  · -- Tower 2: All (±1 mod 3^r) with T = 1!
    intro r m x a d hr hm hC hhyp
    have hd_lb : ∀ j < m, 3 ^ (r - 1) ∣ d j - 1 ∧ 3 ^ (r - 1) + 1 ≤ d j := by
      intro j hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hvc := three_x_plus_one_valley_carry_congruence_57 hm hC hj
      have h3r_vc : 3 ^ r ∣ 2 ^ (d j - 1) * x ((j + 1) % m) + 1 :=
        Nat.dvd_trans (Nat.pow_dvd_pow 3 (hhyp j hj).1) hvc
      obtain ⟨w, hw⟩ := h3r_vc
      have hdj2 : 2 ≤ d j := (hhyp j hj).2.1
      have hord : 3 ^ (r - 1) ∣ d j - 1 := by
        rcases (hhyp _ hj').2.2 with ⟨s, hs⟩ | ⟨s, hs⟩
        · have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
          have hsub_dvd : 3 ^ r ∣ 2 ^ (d j - 1) - 1 := by
            refine ⟨2 ^ (d j - 1) * s - w, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            have hEq : 2 ^ (d j - 1) * (x ((j + 1) % m) + 1) =
                (2 ^ (d j - 1) * x ((j + 1) % m) + 1) + (2 ^ (d j - 1) - 1) := by
              zify [h1d]; ring
            rw [hs, hw] at hEq
            have hcomm : 3 ^ r * (2 ^ (d j - 1) * s) = 2 ^ (d j - 1) * (3 ^ r * s) := by ring
            rw [← hcomm] at hEq
            omega
          have h2ord := (three_adic_two_pow_sub_one_dvd_iff_57 r (by omega) (d j - 1)).mp hsub_dvd
          exact Nat.dvd_trans (Nat.dvd_mul_left _ 2) h2ord
        · have hx1 : 1 ≤ x ((j + 1) % m) := (hC.1 _ hj').2.2.1
          have hadd_dvd : 3 ^ r ∣ 2 ^ (d j - 1) + 1 := by
            refine ⟨w - 2 ^ (d j - 1) * s, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            have hEq : 2 ^ (d j - 1) * x ((j + 1) % m) + 1 =
                (2 ^ (d j - 1) + 1) + 2 ^ (d j - 1) * (x ((j + 1) % m) - 1) := by
              zify [hx1]; ring
            rw [hw, hs] at hEq
            have hcomm : 3 ^ r * (2 ^ (d j - 1) * s) = 2 ^ (d j - 1) * (3 ^ r * s) := by ring
            rw [← hcomm] at hEq
            exact Nat.eq_sub_of_add_eq hEq.symm
          exact ((three_adic_two_pow_add_one_dvd_iff_57 r (by omega) (d j - 1)).mp hadd_dvd).1
      exact ⟨hord, by have := Nat.le_of_dvd (by omega : 0 < d j - 1) hord; omega⟩
    refine ⟨hd_lb, ?_⟩
    have hcrit :
        3 ^ (17 * 3 ^ (r - 1) - 4) * (2 ^ r * (1 * 3 ^ r - 1)) ^ 10 <
          2 ^ (17 * 3 ^ (r - 1) - 4 + 10 * (3 ^ (r - 1) + 1 - 1)) *
            (3 ^ r * (1 * 2 ^ r - 1)) ^ 10 := by
      simp only [one_mul]
      have hrat := ratio_32_27_all_r_57 r hr
      have hrat10 := pow_le_pow_left_57 hrat 10
      rw [mul_pow 27, mul_pow 32] at hrat10
      have h317_lt : 3 ^ 17 < 2 ^ 27 := by decide
      have hbase_const : 3 ^ 47 * 32 ^ 10 < 2 ^ 77 * 27 ^ 10 := by decide
      have h3r_ge3 : 3 ≤ 3 ^ (r - 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_tail : 3 ^ (17 * (3 ^ (r - 1) - 3)) ≤ 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
        rw [pow_mul 3 17, pow_mul 2 27]
        exact pow_le_pow_left_57 (Nat.le_of_lt h317_lt) _
      have hmain_32 :
          3 ^ (17 * 3 ^ (r - 1) - 4) * 32 ^ 10 < 2 ^ (27 * 3 ^ (r - 1) - 4) * 27 ^ 10 := by
        have h3split : 3 ^ (17 * 3 ^ (r - 1) - 4) = 3 ^ 47 * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by
          rw [← pow_add]; congr 1; omega
        have h2split : 2 ^ (27 * 3 ^ (r - 1) - 4) = 2 ^ 77 * 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
          rw [← pow_add]; congr 1; omega
        rw [h3split, h2split]
        calc 3 ^ 47 * 3 ^ (17 * (3 ^ (r - 1) - 3)) * 32 ^ 10
            = (3 ^ 47 * 32 ^ 10) * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by ring
          _ ≤ (3 ^ 47 * 32 ^ 10) * 2 ^ (27 * (3 ^ (r - 1) - 3)) :=
              Nat.mul_le_mul_left _ hpow_tail
          _ < (2 ^ 77 * 27 ^ 10) * 2 ^ (27 * (3 ^ (r - 1) - 3)) :=
              Nat.mul_lt_mul_of_pos_right hbase_const (Nat.pow_pos (by omega))
          _ = 2 ^ 77 * 2 ^ (27 * (3 ^ (r - 1) - 3)) * 27 ^ 10 := by ring
      have hexp2 : 17 * 3 ^ (r - 1) - 4 + 10 * (3 ^ (r - 1) + 1 - 1) = 27 * 3 ^ (r - 1) - 4 := by
        omega
      rw [hexp2]
      have hpos_R : 0 < (3 ^ r * (2 ^ r - 1)) ^ 10 := by
        have h2r : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
      have hmul :
          27 ^ 10 * (3 ^ (17 * 3 ^ (r - 1) - 4) * (2 ^ r * (3 ^ r - 1)) ^ 10) <
            27 ^ 10 * (2 ^ (27 * 3 ^ (r - 1) - 4) * (3 ^ r * (2 ^ r - 1)) ^ 10) := by
        calc 27 ^ 10 * (3 ^ (17 * 3 ^ (r - 1) - 4) * (2 ^ r * (3 ^ r - 1)) ^ 10)
            = 3 ^ (17 * 3 ^ (r - 1) - 4) * (27 ^ 10 * (2 ^ r * (3 ^ r - 1)) ^ 10) := by ring
          _ ≤ 3 ^ (17 * 3 ^ (r - 1) - 4) * (32 ^ 10 * (3 ^ r * (2 ^ r - 1)) ^ 10) :=
              Nat.mul_le_mul_left _ hrat10
          _ = (3 ^ (17 * 3 ^ (r - 1) - 4) * 32 ^ 10) * (3 ^ r * (2 ^ r - 1)) ^ 10 := by ring
          _ < (2 ^ (27 * 3 ^ (r - 1) - 4) * 27 ^ 10) * (3 ^ r * (2 ^ r - 1)) ^ 10 :=
              Nat.mul_lt_mul_of_pos_right hmain_32 hpos_R
          _ = 27 ^ 10 * (2 ^ (27 * 3 ^ (r - 1) - 4) * (3 ^ r * (2 ^ r - 1)) ^ 10) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact rational_slope_engine_clean_57 (dmin := 3 ^ (r - 1) + 1) hm (by omega) le_rfl
      (Nat.succ_pos _) hC (fun j hj => (hhyp j hj).1) (fun j hj => (hd_lb j hj).2)
      (fun j hj => by
        have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
        simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
        by_contra h0
        have hzero : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [hzero, mul_zero] at hdiv; omega) hcrit

/-! ## §4. `[MM2B]` / `[MN2B]` Sharp `m = 1` Super-Exponential Horizons & Extra-Descent `4/5` Contraction -/

private theorem check_m1_mod9_to_mod729_sharp_57 :
    ((9 * 2 ^ 11 - 1) * 2 ^ 6 + 1 ≤ 9 * 3 ^ 11) ∧
    ((27 * 2 ^ 31 - 1) * 2 ^ 18 + 1 ≤ 27 * 3 ^ 31) ∧
    ((81 * pow128_57 2 93 - 1) * pow128_57 2 54 + 1 ≤ 81 * pow128_57 3 93) ∧
    ((243 * pow128_57 2 277 - 1) * pow128_57 2 162 + 1 ≤ 243 * pow128_57 3 277) ∧
    ((729 * pow128_57 2 831 - 1) * pow128_57 2 486 + 1 ≤ 729 * pow128_57 3 831) := by
  decide

/-- **Public Theorem 6 (Sharp `[MM2B]` / `[MN2B]` `m = 1` Super-Exponential Kill Horizons for
`mod 9`, `mod 27`, `mod 81`, `mod 243`, `mod 729`, & ALL `r ≥ 2`, with Automatic `2 ≤ d 0`)**:
For EVERY `m = 1` `3x + 1` circuit (`2 ≤ d 0` proved automatically — NOT assumed!):
1. ALL `r ≥ 2` (`a 0 ≥ r`, `3 ^ r ∣ x 0 + 1`): **`17 * 3 ^ (r - 1) < 5 * a 0`** (and ALL `r ≥ 3`:
   **`41 * 3 ^ (r - 1) < 12 * a 0`**);
2. `r = 2` (`mod 9`, `a 0 ≥ 2`): **`11 ≤ a 0`** (SHARP at `11`!);
3. `r = 3` (`mod 27`, `a 0 ≥ 3`, **`[MM2B]`**): **`31 ≤ a 0`** (kills `3 ≤ a 0 ≤ 30`, **SHARP at `31`!**);
4. `r = 4` (`mod 81`, `a 0 ≥ 4`, **`[MN2B]`**): **`93 ≤ a 0`** (kills `4 ≤ a 0 ≤ 92`, **SHARP at `93`!**);
5. `r = 5` (`mod 243`, `a 0 ≥ 5`, **`[MN2B]`**): **`277 ≤ a 0`** (kills `5 ≤ a 0 ≤ 276`, **SHARP at `277`!**);
6. `r = 6` (`mod 729`, `a 0 ≥ 6`, **`[MN2B]`**): **`831 ≤ a 0`** (kills `6 ≤ a 0 ≤ 830`, **SHARP at `831`!**);
7. Exact sharpness witnesses confirming `a = 11, 31, 93, 277, 831` are the EXACT minimal survivors! -/
theorem three_x_plus_one_one_circuit_mod_3powr_exact_horizons :
    (∀ {r : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → HetWaveCircuitPlus57 3 1 1 x a d →
      r ≤ a 0 → 3 ^ r ∣ x 0 + 1 →
      2 ≤ d 0 ∧ 17 * 3 ^ (r - 1) < 5 * a 0 ∧ (3 ≤ r → 41 * 3 ^ (r - 1) < 12 * a 0)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 1 x a d →
      2 ≤ a 0 → 9 ∣ x 0 + 1 → 11 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 1 x a d →
      3 ≤ a 0 → 27 ∣ x 0 + 1 → 31 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 1 x a d →
      4 ≤ a 0 → 81 ∣ x 0 + 1 → 93 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 1 x a d →
      5 ≤ a 0 → 243 ∣ x 0 + 1 → 277 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus57 3 1 1 x a d →
      6 ≤ a 0 → 729 ∣ x 0 + 1 → 831 ≤ a 0) ∧
    ((9 * 2 ^ 11 - 1) * 2 ^ 6 + 1 ≤ 9 * 3 ^ 11 ∧
     (27 * 2 ^ 31 - 1) * 2 ^ 18 + 1 ≤ 27 * 3 ^ 31 ∧
     (81 * 2 ^ 93 - 1) * 2 ^ 54 + 1 ≤ 81 * 3 ^ 93 ∧
     (243 * 2 ^ 277 - 1) * 2 ^ 162 + 1 ≤ 243 * 3 ^ 277 ∧
     (729 * 2 ^ 831 - 1) * 2 ^ 486 + 1 ≤ 729 * 3 ^ 831) := by
  have hsh := check_m1_mod9_to_mod729_sharp_57
  simp only [pow128_57_eq] at hsh
  have hall : ∀ {r : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → HetWaveCircuitPlus57 3 1 1 x a d →
      r ≤ a 0 → 3 ^ r ∣ x 0 + 1 →
      2 ≤ d 0 ∧ 17 * 3 ^ (r - 1) < 5 * a 0 ∧ (3 ≤ r → 41 * 3 ^ (r - 1) < 12 * a 0) := by
    intro r x a d hr hC ha h3r
    have hd2 := ((exact_all_m_waveCarryNum_cyclic_divisibility_plus_and_minus
      (by omega : 3 ≤ 3) le_rfl le_rfl).2.2.1 hC).1
    have htw := universal_all_r_three_adic_lte_and_exponential_mod_3powr_coupled_towers.2.1
      hr le_rfl hC (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; exact ⟨ha, hd2, h3r⟩)
    have hsum : sumPref57 a 1 = a 0 := by simp [sumPref57]
    have h17 := htw.2.2.1
    rw [hsum, mul_one] at h17
    refine ⟨hd2, h17, ?_⟩
    intro hr3
    have h41 := htw.2.2.2 hr3
    rw [hsum, mul_one] at h41
    exact h41
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_, hsh⟩
  · intro x a d hC ha h9
    have h := (hall (r := 2) (by omega) hC ha h9).2.1; omega
  · intro x a d hC ha h27
    have h := (hall (r := 3) (by omega) hC ha h27).2.2 (by omega); omega
  · intro x a d hC ha h81
    have h := (hall (r := 4) (by omega) hC ha h81).2.2 (by omega); omega
  · intro x a d hC ha h243
    have h := (hall (r := 5) (by omega) hC ha h243).2.2 (by omega); omega
  · intro x a d hC ha h729
    have h := (hall (r := 6) (by omega) hC ha h729).2.2 (by omega); omega

/-- **Public Theorem 7 (`[MM2B]` General-Shift Extra-Descent Step Ceiling & `3x + 1` `V ≥ 5`
Strict `4/5` Contraction)**:
1. For EVERY odd `q ≥ 3`, `c ≥ 1`, `V ≥ 1`, `d_e ≥ 1`, and step `2 ^ d_e * x' = q * x + c` with
   `V ≤ x`: **`2 ^ d_e * V * x' ≤ (q * V + c) * x`** (strictly contracting `x' < x` whenever
   `q * V + c < 2 ^ d_e * V`!);
2. For `3x + 1` at `V ≥ 5` (`5 ≤ x`) and ANY extra-descent step `d_e ≥ 2`:
   **`5 * x' ≤ 4 * x`** (exact `4/5` contraction factor `16 / (4 * 5) = 4 / 5 < 1`!),
   and across any `E` extra-descent steps `2 ^ (d_e j) * x_out j = 3 * x_in j + 1` (`5 ≤ x_in j`,
   `2 ≤ d_e j`): **`5 ^ E * prodPref57 x_out E ≤ 4 ^ E * prodPref57 x_in E`**! -/
theorem general_shift_extra_descent_contraction_and_five_valley_four_fifths :
    (∀ {q c V d_e x x' : ℕ}, 1 ≤ V → V ≤ x → 2 ^ d_e * x' = q * x + c →
      2 ^ d_e * V * x' ≤ (q * V + c) * x ∧
      (q * V + c < 2 ^ d_e * V → x' < x)) ∧
    (∀ {d_e x x' : ℕ}, 5 ≤ x → 2 ≤ d_e → 2 ^ d_e * x' = 3 * x + 1 →
      5 * x' ≤ 4 * x ∧ x' < x) ∧
    (∀ {E : ℕ} {x_in x_out d_e : ℕ → ℕ},
      (∀ j < E, 5 ≤ x_in j ∧ 2 ≤ d_e j ∧ 2 ^ d_e j * x_out j = 3 * x_in j + 1) →
      5 ^ E * prodPref57 x_out E ≤ 4 ^ E * prodPref57 x_in E) := by
  have hgen : ∀ {q c V d_e x x' : ℕ}, 1 ≤ V → V ≤ x → 2 ^ d_e * x' = q * x + c →
      2 ^ d_e * V * x' ≤ (q * V + c) * x ∧ (q * V + c < 2 ^ d_e * V → x' < x) := by
    intro q c V d_e x x' hV hVx hstep
    have h1 : 2 ^ d_e * V * x' ≤ (q * V + c) * x := by
      have hc : c * V ≤ c * x := Nat.mul_le_mul_left c hVx
      calc 2 ^ d_e * V * x'
          = V * (2 ^ d_e * x') := by ring
        _ = V * (q * x + c) := by rw [hstep]
        _ = q * V * x + c * V := by ring
        _ ≤ q * V * x + c * x := by omega
        _ = (q * V + c) * x := by ring
    refine ⟨h1, ?_⟩
    intro hlt
    have hmul : (q * V + c) * x < (2 ^ d_e * V) * x :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have h2 : (2 ^ d_e * V) * x' < (2 ^ d_e * V) * x := lt_of_le_of_lt h1 hmul
    exact Nat.lt_of_mul_lt_mul_left h2
  have hfive : ∀ {d_e x x' : ℕ}, 5 ≤ x → 2 ≤ d_e → 2 ^ d_e * x' = 3 * x + 1 →
      5 * x' ≤ 4 * x ∧ x' < x := by
    intro d_e x x' hx hd hstep
    have h4le : 4 ≤ 2 ^ d_e := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ d_e := Nat.pow_le_pow_right (by omega) hd
    have hmul := (hgen (q := 3) (c := 1) (V := 5) (by omega) hx hstep).1
    have h20 : 4 * 5 * x' ≤ 2 ^ d_e * 5 * x' :=
      Nat.mul_le_mul_right x' (Nat.mul_le_mul_right 5 h4le)
    have h5x' : 5 * x' ≤ 4 * x := by omega
    exact ⟨h5x', by omega⟩
  refine ⟨hgen, hfive, ?_⟩
  intro E x_in x_out d_e hall
  have hprod := prodPref57_le E (fun j hj => by
    rcases hall j hj with ⟨hx, hd, hstep⟩
    exact (hfive hx hd hstep).1)
  rw [prodPref57_mul (fun _ => 5), prodPref57_mul (fun _ => 4),
      prodPref57_const, prodPref57_const] at hprod
  exact hprod

/-! ## §5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 8 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Verifies exact `waveCarryNum57`, odd-`t_j` parity, exact `D * t r = W_r`, and sharp failure of
every `3x + 1` exclusion across ALL four mandatory falsification axes:
1. `3x + 1 {1}` (`m = 1, a = 1, d = 2, D = 1, t = 1, W = 1`);
2. ALL THREE genuine positive `5x + 1` cycles:
   - `{1, 3}` (`m = 1, a = 2, d = 4, D = 7, t = 1, W = 7`),
   - `{13, 33, 83}` (`m = 1, a = 3, d = 5, D = 3, t = 5, W = 15`),
   - `{17, 43, 27}` (`m = 2, a = [2,1], d = [3,3], D = 3, t = [13,41], W = [39,123]`);
3. BOTH genuine positive `3x - 1` cycles:
   - `{5, 7}` (`m = 1, a = 2, d = 2, D = 1, t = 1, W = 1`),
   - `{17..91}` (`m = 2, a = [4,3], d = [2,4], D = 139, t = [1,5], W = [139,695]`);
4. Affine `3x + 5 {23, 37, 29}` (`m = 2, a = [2,1], d = [2,2], D = 5, t = [7,17], W = [35,85]`)
   & `ℤ_{(2)} {5/7, 11/7}` (`m = 1, a = 2, d = 3, D = 7, W = 3`, `¬ (7 ∣ 3)` — fails integer `D ∣ W`!). -/
theorem wave57_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}
    ((2 ^ 2 - 3 ^ 1) * 1 = waveCarryNum57 3 1 1 (fun _ => 1) (fun _ => 2) 1 ∧ 1 % 2 = 1) ∧
    -- (2a) 5x + 1 {1, 3}
    ((2 ^ 5 - 5 ^ 2) * 1 = waveCarryNum57 5 1 1 (fun _ => 2) (fun _ => 4) 1 ∧ 1 % 2 = 1) ∧
    -- (2b) 5x + 1 {13, 33, 83}
    ((2 ^ 7 - 5 ^ 3) * 5 = waveCarryNum57 5 1 1 (fun _ => 3) (fun _ => 5) 1 ∧ 5 % 2 = 1) ∧
    -- (2c) 5x + 1 {17, 43, 27} (both rotations!)
    ((2 ^ 7 - 5 ^ 3) * 13 =
        waveCarryNum57 5 1 2 (fun j => if j = 0 then 2 else 1) (fun _ => 3) 2 ∧
     (2 ^ 7 - 5 ^ 3) * 41 =
        waveCarryNum57 5 1 2 (fun j => if j = 0 then 1 else 2) (fun _ => 3) 2 ∧
     13 % 2 = 1 ∧ 41 % 2 = 1) ∧
    -- (3a) 3x - 1 {5, 7}
    ((3 ^ 2 - 2 ^ 3) * 1 = waveCarryNum57 3 1 1 (fun _ => 2) (fun _ => 2) 1 ∧ 1 % 2 = 1) ∧
    -- (3b) 3x - 1 {17, 25, 37, 55, 41, 61, 91} (both rotations!)
    ((3 ^ 7 - 2 ^ 11) * 1 =
        waveCarryNum57 3 1 2 (fun j => if j = 0 then 4 else 3)
          (fun j => if j = 0 then 2 else 4) 2 ∧
     (3 ^ 7 - 2 ^ 11) * 5 =
        waveCarryNum57 3 1 2 (fun j => if j = 0 then 3 else 4)
          (fun j => if j = 0 then 4 else 2) 2 ∧
     1 % 2 = 1 ∧ 5 % 2 = 1) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29} (both rotations!)
    ((2 ^ 5 - 3 ^ 3) * 7 =
        waveCarryNum57 3 5 2 (fun j => if j = 0 then 2 else 1) (fun _ => 2) 2 ∧
     (2 ^ 5 - 3 ^ 3) * 17 =
        waveCarryNum57 3 5 2 (fun j => if j = 0 then 1 else 2) (fun _ => 2) 2 ∧
     7 % 2 = 1 ∧ 17 % 2 = 1) ∧
    -- (4b) Z_(2) {5/7, 11/7}: exact rational cycle (m=1, a=2, d=3), D = 7, W = 3, 7 ∤ 3!
    (2 ^ 4 - 3 ^ 2 = 7 ∧
     waveCarryNum57 3 1 1 (fun _ => 2) (fun _ => 3) 1 = 3 ∧
     ¬ ((2 ^ 4 - 3 ^ 2) ∣ waveCarryNum57 3 1 1 (fun _ => 2) (fun _ => 3) 1)) := by
  decide

end UniversalAllMWaveCarryNumeratorOddParityAndAllRModThreePowRTower

end
