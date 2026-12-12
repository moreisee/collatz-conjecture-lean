module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal `1`-Line `q`-Adic Valuation Conservation (`[MO2B]`, Eliminating `a_j ≥ r` Completely!), General `m`-Circuit Minimum-`v_3` Law, Zero-Ascent-Floor All-`r` `3`-Adic (`41·3^{r-1} m < 12 k`) & `5`-Adic (`34·5^{r-1} m < 5 k`) Exponential Towers, All-Odd-Prime `D`-Valuation Law & Sharp `8`-Prime-Power Order-Ascent Atlas (`[MP2A]`: `5, 25, 7, 49, 11, 121, 13, 19`), & Exact `2`-Adic Coupled Valley-Peak Valuation Laws (`[MP2B]`: `y_j ≡ 5 mod 8` vs `9 mod 16` & `3x - 1` Dual, ZERO `Collatz/` Deps, ZERO Baker/PNT/`Real.log`/Sieves)

This completely self-contained (`0` `Collatz/` deps, `2` pure-Mathlib imports) Phase 25 Pillar 2 pure-theory
module proves Reports `MO` `[MO2B]` and `MP` `[MP2A]` + `[MP2B]` at maximum all-`m` / all-`r` / all-odd-`q`
generality, COMPLETELY ELIMINATING the `a_j ≥ r` ascent-floor hypothesis:

1. **§1. Universal `1`-Line `q`-Adic Valuation Conservation & `m`-Circuit Minimum-`v_3` Law (`[MO2B]`, BOTH `q x ± c`)**:
   - Proves for EVERY `q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`, and EVERY wave `j < m`:
     * `q x + c`: `2 ^ (a j - 1 + d j) * ((q - 2) * x j' + c) = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c`,
     * `q x - c`: `2 ^ (a j - 1 + d j) * ((q - 2) * x j' - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c = q ^ a j * ((q - 2) * x j - c)`.
   - Deduces the **Zero-`a_j ≥ r` All-Odd-Modulus Divisibility Law**: for ANY odd modulus `M` (`Nat.Coprime M 2`),
     `M ∣ ((q - 2) * x j ± c) ∧ M ∣ ((q - 2) * x j' ± c) ⇒ M ∣ (2 ^ (d j - 1) - 1) * c` (for EVERY `a j ≥ 1`!).
   - Proves the **Exact `m`-Circuit Minimum-`v_3` Conservation Law**: if `∀ j < m, 3 ^ r ∣ x j + 1` and
     `¬ (3 ^ (r + 1) ∣ x j_min + 1)`, then at the wave `j_prev` entering `j_min`:
     **`3 ^ r ∣ 2 ^ (d j_prev - 1) - 1 ∧ ¬ (3 ^ (r + 1) ∣ 2 ^ (d j_prev - 1) - 1)`**
     (forcing `d j_prev % 2 = 0` whenever `r = 0`, and exact `m = 1` equality `3 ^ e ∣ x 0 + 1 ↔ 3 ^ e ∣ 2 ^ (d 0 - 1) - 1` for EVERY `a 0 ≥ 1`!).

2. **§2. Zero-Ascent-Floor All-`r` Exponential `mod 3^r` Towers & Sharp `m = 1` Horizons (`[MO2B]`, ONLY `1 ≤ a j`!)**:
   - Using `A = 1` + Automatic `T = 3^r` Lift (exact `52/51` and `160/159` uniform ratios!), eliminates `r ≤ a j` completely:
     * ALL `r ≥ 2`, ALL `m ≥ 1`, ONLY `1 ≤ a j`, `2 ≤ d j`, `3 ^ r ∣ x j + 1`:
       **`17 * 3 ^ (r - 1) * m < 5 * k`** AND (`3 ≤ r →`) **`41 * 3 ^ (r - 1) * m < 12 * k`**!
     * `m = 1` (ZERO `r ≤ a 0` hypothesis, `2 ≤ d 0` automatic!): kills ALL `1 ≤ a 0 ≤ 10` (`mod 9`),
       `1 ≤ a 0 ≤ 30` (`mod 27`), `1 ≤ a 0 ≤ 92` (`mod 81`), `1 ≤ a 0 ≤ 276` (`mod 243`),
       `1 ≤ a 0 ≤ 830` (`mod 729`) — ALL SHARP!

3. **§3. All-Odd-Prime `D`-Valuation Law, Infinite All-`r` `5`-Adic Exponential Tower, & Sharp `8`-Prime-Power Order-Ascent Atlas (`[MP2A]`, ZERO `a_j ≥ r`!)**:
   - Exact `m = 1` `D`-valuation identity: `(2 ^ (a 0 - 1 + d 0) - q ^ a 0) * ((q - 2) * x 0 + c) = 2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c`
     (and Minus dual), forcing **`M ∣ D * (x 0 + 1) ↔ M ∣ 2 ^ (d 0 - 1) - 1`** for EVERY odd `M` (`q = 3, c = 1`),
     so EVERY odd prime `p ∣ D` obeys `v_p(D) + v_p(x 0 + 1) = v_p(2 ^ (d 0 - 1) - 1)` and `ord_p(2) ∣ d 0 - 1`!
   - First-principles pure-`ℕ` `5`-adic LTE (`5 ^ r ∣ 2 ^ n - 1 ↔ 4 * 5 ^ (r - 1) ∣ n`, `∀ r ≥ 1`) +
     **Zero-`a_j ≥ r` Infinite All-`r` `5`-Adic Exponential Tower**:
     **`(34 * 5 ^ (r - 1) - 1) * m < 5 * k`** (`∀ r ≥ 1`) & **`34 * 5 ^ (r - 1) * m < 5 * k`** (`∀ r ≥ 2`)!
   - Complete ZERO-`a_j ≥ r` ALL-`m` & SHARP `m = 1` order-ascent kills for ALL `8` `[MP2A]` prime powers:
     `5 (6 m < k, a_0 ≥ 7)`, `25 (34 m < k, a_0 ≥ 35)`, `7 (5 m < k, a_0 ≥ 6)`, `49 (35 m < k, a_0 ≥ 36)`,
     `11 (17 m < k, a_0 ≥ 18)`, `121 (188 m < k, a_0 ≥ 189)`, `13 (20 m < k, a_0 ≥ 21)`, `19 (30 m < k, a_0 ≥ 31)`!

4. **§4. Exact `2`-Adic Coupled Valley-Peak Valuation Laws (`[MP2B]`, `3x + 1` & `3x - 1` Dual + All-Odd-`q` Peak Law)**:
   - Universal all-odd-`q`, all-odd-`c` peak exact `v_2 = 1` law (`((q - 2) * y j + c) % 4 = 2`, hence `y j % 4 = 1` for `3x + 1`);
   - Exact `3x + 1` valley-peak dichotomy: `3 ≤ d j ⇒ y j % 8 = 5` (`v_2(y j - 1) = 2`),
     `d j = 2 ⇒ (∀ e, 2 ^ (e + 2) ∣ y j - 1 ↔ 2 ^ e ∣ x j' - 1)` (`a j' ≥ 2 ⇒ y j % 16 = 9`; `x j' % 4 = 1 ⇒ 16 ∣ y j - 1`);
   - Dual `3x - 1` valley-peak dichotomy: `3 ≤ d j ⇒ y j % 8 = 3` (`v_2(y j + 1) = 2`),
     `d j = 2 ⇒ (∀ e, 2 ^ (e + 2) ∣ y j + 1 ↔ 2 ^ e ∣ x j' + 1)`!

5. **§5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies `[MO2B]`, `[MP2A]`, and `[MP2B]` across `3x + 1 {1}`, ALL THREE `5x + 1` cycles (`100 == 100`, `5000 == 5000`, `{17, 43, 27}`), BOTH `3x - 1` cycles (`{5, 7}`, `{17..91}`), affine `3x + 5 {23, 37, 29}`, & `ℤ_{(2)} {5/7, 11/7}` (`108 == 108` over `7`)!
-/

@[expose] public section

namespace UniversalZeroAscentFloorQAdicValuationAllPrimeTowersAndTwoAdicPeakLaw

/-! ## §0. Self-Contained Pure-`ℕ` Sums, Products, Wave/Peak Circuits, & `pow128_58` -/

/-- Pure-`ℕ` prefix sum `∑_{j < n} f j`. -/
def sumPref58 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref58 f n + f n

/-- Pure-`ℕ` prefix product `∏_{j < n} f j`. -/
def prodPref58 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref58 f n * f n

/-- Self-contained pure-`ℕ` `m`-wave `q x + c` circuit (`m ≥ 1`, `a j ≥ 1`, `d j ≥ 1`, odd valleys). -/
def HetWaveCircuitPlus58 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
    q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Self-contained pure-`ℕ` `m`-wave `q x - c` circuit (`m ≥ 1`, `c ≤ (q - 2) * x j`, odd valleys). -/
def HetWaveCircuitMinus58 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
    q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-- Explicit valley-to-peak-to-valley wave decomposition (`q x + c`) with peaks `y j`:
`2 ^ (a j - 1) * ((q - 2) * y j + c) = q ^ (a j - 1) * ((q - 2) * x j + c)` and
`2 ^ d j * x ((j + 1) % m) = q * y j + c`. -/
def HetWavePeakPlus58 (q c m : ℕ) (x y a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ y j ∧ y j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1) * ((q - 2) * y j + c) = q ^ (a j - 1) * ((q - 2) * x j + c)) ∧
  (∀ j < m, 2 ^ d j * x ((j + 1) % m) = q * y j + c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Threshold-safe exponentiation `(b ^ 128) ^ (e / 128) * b ^ (e % 128)`. -/
def pow128_58 (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

/-- Linear-time `O(ordM)` checker carrying `cur = 2 ^ k % M`: verifies `cur ≠ 1` for all `rem`
intermediate steps and `cur = 1` at the final step. -/
def checkOrderLoop58 (M : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (cur = 1)
  | rem + 1, cur => decide (cur ≠ 1) && checkOrderLoop58 M rem ((2 * cur) % M)

/-- Exact multiplicative order predicate `ord_M(2) = ordM` as a linear-time decidable `Bool`. -/
def isExactOrder2_58 (M ordM : ℕ) : Bool :=
  decide (3 ≤ M) && decide (M % 2 = 1) && decide (1 ≤ ordM) &&
  checkOrderLoop58 M (ordM - 1) (2 % M)

/-! ## §0b. Private Helpers: Prefix Sums/Products, Power Lemmas, & Unified `A = 1` `T`-Lock -/

private theorem pow128_58_eq (b e : ℕ) : pow128_58 b e = b ^ e := by
  unfold pow128_58
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem sumPref58_add_fun (f g : ℕ → ℕ) :
    ∀ n, sumPref58 (fun j => f j + g j) n = sumPref58 f n + sumPref58 g n := by
  intro n
  induction n with
  | zero => simp [sumPref58]
  | succ n ih => simp only [sumPref58, ih]; omega

private theorem sumPref58_const (c : ℕ) :
    ∀ n, sumPref58 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref58]
  | succ n ih => simp only [sumPref58, ih, Nat.succ_mul]

private theorem sumPref58_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → sumPref58 f n ≤ sumPref58 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [sumPref58]
    have h1 := ih (fun j hj => hle j (by omega))
    have h2 := hle n (Nat.lt_succ_self n)
    omega

private theorem prodPref58_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref58 (fun j => f j * g j) n = prodPref58 f n * prodPref58 g n := by
  intro n
  induction n with
  | zero => simp [prodPref58]
  | succ n ih => simp only [prodPref58, ih]; ring

private theorem prodPref58_const (c : ℕ) :
    ∀ n, prodPref58 (fun _ => c) n = c ^ n := by
  intro n
  induction n with
  | zero => simp [prodPref58]
  | succ n ih => simp only [prodPref58, ih, pow_succ]

private theorem prodPref58_pow (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodPref58 (fun j => b ^ e j) n = b ^ sumPref58 e n := by
  intro n
  induction n with
  | zero => simp [prodPref58, sumPref58]
  | succ n ih => simp only [prodPref58, sumPref58, ih, pow_add]

private theorem prodPref58_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 0 < f j) → 0 < prodPref58 f n := by
  intro n
  induction n with
  | zero => intro _; simp [prodPref58]
  | succ n ih =>
    intro hpos
    simp only [prodPref58]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPref58_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPref58 f n ≤ prodPref58 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPref58]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPref58_shift_cyclic (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref58 (fun j => f ((j + 1) % m)) m = prodPref58 f m := by
  have haux : ∀ n, n < m → prodPref58 (fun j => f ((j + 1) % m)) n * f 0 =
      prodPref58 f n * f n := by
    intro n
    induction n with
    | zero => intro _; simp [prodPref58]
    | succ n ih =>
      intro hlt
      simp only [prodPref58]
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hprev := ih (by omega)
      calc prodPref58 (fun j => f ((j + 1) % m)) n * f (n + 1) * f 0
          = (prodPref58 (fun j => f ((j + 1) % m)) n * f 0) * f (n + 1) := by ring
        _ = (prodPref58 f n * f n) * f (n + 1) := by rw [hprev]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [prodPref58]
  have h0 : (m' + 1) % (m' + 1) = 0 := Nat.mod_self _
  rw [h0]
  exact haux m' (Nat.lt_succ_self m')

private theorem pow_le_pow_left_58 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_left_58 {a b : ℕ} (h : a < b) : ∀ n, 1 ≤ n → a ^ n < b ^ n := by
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

private theorem le_of_pow_le_pow_left_58 {a b n : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hgt
  have hlt : b < a := Nat.lt_of_not_ge hgt
  have hpow : b ^ n < a ^ n := pow_lt_pow_left_58 hlt n hn
  omega

private theorem pow_odd_mod_two_58 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_58 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem coprime_odd_two_pow_58 {M : ℕ} (hModd : M % 2 = 1) (a : ℕ) :
    Nat.Coprime M (2 ^ a) := by
  have h2 : Nat.Coprime M 2 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hModd]; rfl
  exact h2.pow_right a

private theorem checkOrderLoop58_sound {M : ℕ} :
    ∀ rem k, checkOrderLoop58 M rem (2 ^ k % M) = true →
      2 ^ (k + rem) % M = 1 ∧ ∀ t < rem, 2 ^ (k + t) % M ≠ 1 := by
  intro rem
  induction rem with
  | zero =>
    intro k h
    simp only [checkOrderLoop58, decide_eq_true_eq] at h
    exact ⟨by simpa using h, fun t ht => by omega⟩
  | succ rem ih =>
    intro k h
    simp only [checkOrderLoop58, Bool.and_eq_true, decide_eq_true_eq] at h
    have hstep : (2 * (2 ^ k % M)) % M = 2 ^ (k + 1) % M := by
      rw [pow_succ, mul_comm (2 ^ k) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hstep] at h
    have ⟨hfin, hlt⟩ := ih (k + 1) h.2
    refine ⟨by rw [show k + (rem + 1) = k + 1 + rem by omega]; exact hfin, ?_⟩
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa using h.1
    · have := hlt (t - 1) (by omega)
      rwa [show k + 1 + (t - 1) = k + t by omega] at this

private theorem two_pow_mod_one_of_mul_58 {M a : ℕ} (hM : M ∣ 2 ^ a - 1) :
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

private theorem exactOrder2_dvd_of_dvd_two_pow_sub_one_58 {M ordM n : ℕ}
    (hord : isExactOrder2_58 M ordM = true) (hdvd : M ∣ 2 ^ n - 1) : ordM ∣ n := by
  unfold isExactOrder2_58 at hord
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
  rcases hord with ⟨⟨⟨hM3, _⟩, hord1⟩, hloop⟩
  have hloop' := checkOrderLoop58_sound (ordM - 1) 1 (by simpa using hloop)
  have hmod1 : 2 ^ ordM % M = 1 := by
    have := hloop'.1
    rwa [show 1 + (ordM - 1) = ordM by omega] at this
  have hsmall' : ∀ r, 1 ≤ r → r < ordM → 2 ^ r % M ≠ 1 := by
    intro r hr1 hrlt
    have := hloop'.2 (r - 1) (by omega)
    rwa [show 1 + (r - 1) = r by omega] at this
  have hdvd_ord : M ∣ 2 ^ ordM - 1 := by
    have h1 : 1 ≤ 2 ^ ordM := Nat.one_le_pow _ _ (by omega)
    have hdiv := (Nat.div_add_mod (2 ^ ordM) M).symm
    rw [hmod1] at hdiv
    exact ⟨2 ^ ordM / M, by omega⟩
  set q := n / ordM
  set rem := n % ordM
  have hneq : n = ordM * q + rem := (Nat.div_add_mod n ordM).symm
  have hrem_lt : rem < ordM := Nat.mod_lt n (by omega)
  have hper := two_pow_mod_one_of_mul_58 hdvd_ord q
  obtain ⟨w, hw⟩ := hper
  have h1per : 1 ≤ 2 ^ (ordM * q) := Nat.one_le_pow _ _ (by omega)
  have h2per : 2 ^ (ordM * q) = 1 + M * w := by omega
  obtain ⟨z, hz⟩ := hdvd
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
  have hmod_n : 2 ^ n % M = 1 := by
    have h2n : 2 ^ n = 1 + M * z := by omega
    rw [h2n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hper1 : (1 + M * w) % M = 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hneq, pow_add, Nat.mul_mod, h2per, hper1, one_mul, Nat.mod_mod] at hmod_n
  have hrem0 : rem = 0 := by
    by_contra hne0
    exact hsmall' rem (by omega) hrem_lt hmod_n
  exact ⟨q, by omega⟩

private theorem one_add_pow_mod_58 (B u : ℕ) :
    ∀ k, ∃ w, (1 + B * u) ^ k = 1 + B * (k * u + B * w) := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + k * u ^ 2 + B * w * u, ?_⟩
    rw [pow_succ, hw]; ring

private theorem dvd_of_one_add_mod_eq_one_58 {M X : ℕ} (hmod : (1 + X) % M = 1) : M ∣ X := by
  have h1 : 1 + X = M * ((1 + X) / M) + (1 + X) % M := (Nat.div_add_mod (1 + X) M).symm
  rw [hmod] at h1
  exact ⟨(1 + X) / M, by omega⟩

/-! ### Unified `A = 1` `T`-Lifted Heterogeneous Lock & Rational-Slope Engine (Shared by `§§2–3`) -/

private theorem two_mul_two_pow_lt_three_pow_58 : ∀ a, 1 ≤ a → 4 * 2 ^ a < 3 ^ (a + 1) := by
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0; decide
    · have hih := ih (by omega)
      calc 4 * 2 ^ (a + 1) = 2 * (4 * 2 ^ a) := by rw [pow_succ]; ring
        _ < 2 * 3 ^ (a + 1) := by omega
        _ ≤ 3 * 3 ^ (a + 1) := by omega
        _ = 3 ^ (a + 2) := by rw [pow_succ]; ring

private theorem lifted_ratio_monotone_A1_58 {T : ℕ} (hT : 1 ≤ T) :
    ∀ a, 1 ≤ a →
      2 ^ (a - 1) * (T * 3 ^ a - 1) * (2 * T - 1) ≤
        3 ^ (a - 1) * (T * 2 ^ a - 1) * (3 * T - 1) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by omega⟩
  clear ha
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have h2pos : 1 < T * 2 ^ (1 + k) := by
      have h2 : 2 ≤ 2 ^ (1 + k) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (1 + k) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h3pos : 1 < T * 3 ^ (1 + k) := by
      have h23 : 2 ^ (1 + k) ≤ 3 ^ (1 + k) := pow_le_pow_left_58 (by omega) _
      nlinarith
    have h2pos' : 1 < T * 2 ^ (1 + k + 1) := by
      have : 2 ^ (1 + k) ≤ 2 ^ (1 + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h3pos' : 1 < T * 3 ^ (1 + k + 1) := by
      have : 3 ^ (1 + k) ≤ 3 ^ (1 + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hkey := two_mul_two_pow_lt_three_pow_58 (1 + k) (by omega)
    have hstep :
        2 * (T * 3 ^ (1 + k + 1) - 1) * (T * 2 ^ (1 + k) - 1) ≤
          3 * (T * 2 ^ (1 + k + 1) - 1) * (T * 3 ^ (1 + k) - 1) := by
      have hz :
          2 * (T * 3 ^ (1 + k + 1) - 1) * (T * 2 ^ (1 + k) - 1) +
              (T * (3 ^ (1 + k + 1) - 4 * 2 ^ (1 + k)) + 1) =
            3 * (T * 2 ^ (1 + k + 1) - 1) * (T * 3 ^ (1 + k) - 1) := by
        zify [Nat.le_of_lt h2pos, Nat.le_of_lt h3pos, Nat.le_of_lt h2pos', Nat.le_of_lt h3pos',
          Nat.le_of_lt hkey]
        ring
      omega
    have hpos : 0 < (T * 2 ^ (1 + k) - 1) * (T * 3 ^ (1 + k) - 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hmul :
        (2 ^ (k + 1) * (T * 3 ^ (1 + (k + 1)) - 1) * (2 * T - 1)) *
            ((T * 2 ^ (1 + k) - 1) * (T * 3 ^ (1 + k) - 1)) ≤
          (3 ^ (k + 1) * (T * 2 ^ (1 + (k + 1)) - 1) * (3 * T - 1)) *
            ((T * 2 ^ (1 + k) - 1) * (T * 3 ^ (1 + k) - 1)) := by
      calc (2 ^ (k + 1) * (T * 3 ^ (1 + (k + 1)) - 1) * (2 * T - 1)) *
              ((T * 2 ^ (1 + k) - 1) * (T * 3 ^ (1 + k) - 1))
          = (2 * (T * 3 ^ (1 + k + 1) - 1) * (T * 2 ^ (1 + k) - 1)) *
              (2 ^ k * (T * 3 ^ (1 + k) - 1) * (2 * T - 1)) := by
            rw [show 1 + (k + 1) = 1 + k + 1 by omega, pow_succ]; ring
        _ ≤ (3 * (T * 2 ^ (1 + k + 1) - 1) * (T * 3 ^ (1 + k) - 1)) *
              (3 ^ k * (T * 2 ^ (1 + k) - 1) * (3 * T - 1)) :=
            Nat.mul_le_mul hstep ih
        _ = (3 ^ (k + 1) * (T * 2 ^ (1 + (k + 1)) - 1) * (3 * T - 1)) *
              ((T * 2 ^ (1 + k) - 1) * (T * 3 ^ (1 + k) - 1)) := by
            rw [show 1 + (k + 1) = 1 + k + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem universal_A1_T_lifted_lock_58 {m T : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hC : HetWaveCircuitPlus58 3 1 m x a d)
    (htT : ∀ j < m, T ≤ (x j + 1) / 2 ^ a j) :
    3 ^ m * (2 * T - 1) ^ m * 2 ^ sumPref58 (fun j => a j - 1 + d j) m ≤
      2 ^ m * (3 * T - 1) ^ m * 3 ^ sumPref58 a m := by
  have hwave : ∀ j < m,
      3 * (2 * T - 1) * (2 ^ (a j - 1 + d j) * x ((j + 1) % m)) ≤
        2 * (3 * T - 1) * (3 ^ a j * x j) := by
    intro j hj
    have haj : 1 ≤ a j := (hC.1 j hj).1
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
    set tj := (x j + 1) / 2 ^ a j
    have htge : T ≤ tj := htT j hj
    have h23a : 2 ^ a j ≤ 3 ^ a j := pow_le_pow_left_58 (by omega) (a j)
    have hT2a : 1 < T * 2 ^ a j := by
      have h2 : 2 ≤ 2 ^ a j := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ a j := Nat.pow_le_pow_right (by omega) haj
      nlinarith
    have hT3a : 1 < T * 3 ^ a j := lt_of_lt_of_le hT2a (Nat.mul_le_mul_left T h23a)
    have hbase :
        (T * 2 ^ a j - 1) * (2 ^ (a j - 1 + d j) * x ((j + 1) % m)) ≤
          2 ^ a j * (T * 3 ^ a j - 1) * x j := by
      have hW' := hC.2.1 j hj
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hW'
      have h3t : 3 ^ a j * x j + (3 ^ a j - 2 ^ a j) = 2 ^ a j * (3 ^ a j * tj - 1) := by
        have h1le : 1 ≤ 3 ^ a j * tj := by
          calc 1 ≤ T * 3 ^ a j := Nat.le_of_lt hT3a
            _ ≤ tj * 3 ^ a j := Nat.mul_le_mul_right _ htge
            _ = 3 ^ a j * tj := by ring
        zify [h23a, h1le]
        have h1z : (x j : ℤ) = (2 ^ a j : ℤ) * (tj : ℤ) - 1 := by
          have : (x j : ℤ) + 1 = (2 ^ a j : ℤ) * (tj : ℤ) := by exact_mod_cast hdiv.symm
          linarith
        rw [h1z]; ring
      rw [hW', h3t]
      have hx : x j = 2 ^ a j * tj - 1 := by omega
      rw [hx]
      have h1_2t : 1 ≤ 2 ^ a j * tj := by
        calc 1 ≤ T * 2 ^ a j := Nat.le_of_lt hT2a
          _ ≤ tj * 2 ^ a j := Nat.mul_le_mul_right _ htge
          _ = 2 ^ a j * tj := by ring
      have h1_3t : 1 ≤ 3 ^ a j * tj := by
        calc 1 ≤ T * 3 ^ a j := Nat.le_of_lt hT3a
          _ ≤ tj * 3 ^ a j := Nat.mul_le_mul_right _ htge
          _ = 3 ^ a j * tj := by ring
      have hcore : (T * 2 ^ a j - 1) * (3 ^ a j * tj - 1) ≤
          (T * 3 ^ a j - 1) * (2 ^ a j * tj - 1) := by
        zify [Nat.le_of_lt hT2a, Nat.le_of_lt hT3a, h1_2t, h1_3t]
        have hdiff :
            ((T * 3 ^ a j - 1 : ℤ) * (2 ^ a j * tj - 1) -
              (T * 2 ^ a j - 1) * (3 ^ a j * tj - 1)) =
            ((tj : ℤ) - (T : ℤ)) * ((3 ^ a j : ℤ) - (2 ^ a j : ℤ)) := by ring
        have hnn : (0 : ℤ) ≤ ((tj : ℤ) - (T : ℤ)) * ((3 ^ a j : ℤ) - (2 ^ a j : ℤ)) := by
          apply mul_nonneg
          · have : (T : ℤ) ≤ (tj : ℤ) := Int.ofNat_le.mpr htge; linarith
          · have : (2 ^ a j : ℤ) ≤ (3 ^ a j : ℤ) := Int.ofNat_le.mpr h23a; linarith
        linarith
      calc (T * 2 ^ a j - 1) * (2 ^ a j * (3 ^ a j * tj - 1))
          = 2 ^ a j * ((T * 2 ^ a j - 1) * (3 ^ a j * tj - 1)) := by ring
        _ ≤ 2 ^ a j * ((T * 3 ^ a j - 1) * (2 ^ a j * tj - 1)) := Nat.mul_le_mul_left _ hcore
        _ = 2 ^ a j * (T * 3 ^ a j - 1) * (2 ^ a j * tj - 1) := by ring
    have hmon := lifted_ratio_monotone_A1_58 hT (a j) haj
    have h2split : 2 ^ a j = 2 * 2 ^ (a j - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel haj]
    have h3split : 3 ^ a j = 3 * 3 ^ (a j - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel haj]
    have hmul :
        (T * 2 ^ a j - 1) * (3 * (2 * T - 1) * (2 ^ (a j - 1 + d j) * x ((j + 1) % m))) ≤
          (T * 2 ^ a j - 1) * (2 * (3 * T - 1) * (3 ^ a j * x j)) := by
      calc (T * 2 ^ a j - 1) * (3 * (2 * T - 1) * (2 ^ (a j - 1 + d j) * x ((j + 1) % m)))
          = 3 * (2 * T - 1) * ((T * 2 ^ a j - 1) * (2 ^ (a j - 1 + d j) * x ((j + 1) % m))) := by
            ring
        _ ≤ 3 * (2 * T - 1) * (2 ^ a j * (T * 3 ^ a j - 1) * x j) :=
            Nat.mul_le_mul_left _ hbase
        _ = 6 * (2 ^ (a j - 1) * (T * 3 ^ a j - 1) * (2 * T - 1)) * x j := by rw [h2split]; ring
        _ ≤ 6 * (3 ^ (a j - 1) * (T * 2 ^ a j - 1) * (3 * T - 1)) * x j := by
            apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left 6 hmon
        _ = (T * 2 ^ a j - 1) * (2 * (3 * T - 1) * ((3 * 3 ^ (a j - 1)) * x j)) := by ring
        _ = (T * 2 ^ a j - 1) * (2 * (3 * T - 1) * (3 ^ a j * x j)) := by rw [← h3split]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hprod := prodPref58_le m hwave
  rw [prodPref58_mul (fun _ => 3 * (2 * T - 1)), prodPref58_mul (fun j => 2 ^ (a j - 1 + d j)),
      prodPref58_mul (fun _ => 2 * (3 * T - 1)), prodPref58_mul (fun j => 3 ^ a j)] at hprod
  rw [prodPref58_const, prodPref58_const, prodPref58_pow, prodPref58_pow,
      prodPref58_shift_cyclic x hm] at hprod
  have hxpos : 0 < prodPref58 x m := prodPref58_pos m (fun j hj => (hC.1 j hj).2.2.1)
  have hprod' :
      ((3 * (2 * T - 1)) ^ m * 2 ^ sumPref58 (fun j => a j - 1 + d j) m) * prodPref58 x m ≤
        ((2 * (3 * T - 1)) ^ m * 3 ^ sumPref58 a m) * prodPref58 x m := by
    simpa [mul_assoc] using hprod
  have hcancel := Nat.le_of_mul_le_mul_right hprod' hxpos
  rw [mul_pow 3, mul_pow 2] at hcancel
  exact hcancel

private theorem zero_ascent_floor_rational_slope_58 {m T dmin p u : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hdmin : 1 ≤ dmin)
    (hC : HetWaveCircuitPlus58 3 1 m x a d)
    (hdM : ∀ j < m, dmin ≤ d j)
    (htT : ∀ j < m, T ≤ (x j + 1) / 2 ^ a j)
    (hcrit : 3 ^ p * (2 * (3 * T - 1)) ^ u <
      2 ^ (p + u * (dmin - 1)) * (3 * (2 * T - 1)) ^ u) :
    p * m < u * sumPref58 a m := by
  set k := sumPref58 a m
  set S := sumPref58 (fun j => a j - 1 + d j) m
  have hlock := universal_A1_T_lifted_lock_58 hm hT hC htT
  have hSle : k + m * (dmin - 1) ≤ S := by
    have h1 : sumPref58 (fun j => a j + (dmin - 1)) m ≤
        sumPref58 (fun j => a j - 1 + d j) m := by
      apply sumPref58_le
      intro j hj
      have := (hC.1 j hj).1; have := hdM j hj; omega
    rw [sumPref58_add_fun, sumPref58_const] at h1
    exact h1
  have hcoupled :
      3 ^ m * (2 * T - 1) ^ m * 2 ^ (k + m * (dmin - 1)) ≤
        2 ^ m * (3 * T - 1) ^ m * 3 ^ k := by
    calc 3 ^ m * (2 * T - 1) ^ m * 2 ^ (k + m * (dmin - 1))
        ≤ 3 ^ m * (2 * T - 1) ^ m * 2 ^ S :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hSle)
      _ ≤ 2 ^ m * (3 * T - 1) ^ m * 3 ^ k := hlock
  by_contra hge
  have huk : u * k ≤ p * m := Nat.le_of_not_gt hge
  have hpowu := pow_le_pow_left_58 hcoupled u
  have h23 : 2 ^ (p * m - u * k) ≤ 3 ^ (p * m - u * k) := pow_le_pow_left_58 (by omega) _
  have hcomb := Nat.mul_le_mul hpowu h23
  have h2L : 2 ^ ((k + m * (dmin - 1)) * u) * 2 ^ (p * m - u * k) =
      2 ^ ((p + u * (dmin - 1)) * m) := by
    rw [← pow_add]; congr 1
    have h1 : (k + m * (dmin - 1)) * u = u * k + u * (dmin - 1) * m := by ring
    have h2 : (p + u * (dmin - 1)) * m = p * m + u * (dmin - 1) * m := by ring
    omega
  have h3R : 3 ^ (k * u) * 3 ^ (p * m - u * k) = 3 ^ (p * m) := by
    rw [← pow_add]; congr 1
    have : k * u = u * k := by ring
    omega
  have hL :
      (3 ^ m * (2 * T - 1) ^ m * 2 ^ (k + m * (dmin - 1))) ^ u * 2 ^ (p * m - u * k) =
        (2 ^ (p + u * (dmin - 1)) * (3 * (2 * T - 1)) ^ u) ^ m := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul 3, ← pow_mul (2 * T - 1), ← pow_mul 2,
        ← pow_mul 2, ← pow_mul (3 * (2 * T - 1)), mul_pow 3]
    rw [show m * u = u * m by ring]
    calc 3 ^ (u * m) * (2 * T - 1) ^ (u * m) * 2 ^ ((k + m * (dmin - 1)) * u) *
            2 ^ (p * m - u * k)
        = 3 ^ (u * m) * (2 * T - 1) ^ (u * m) *
            (2 ^ ((k + m * (dmin - 1)) * u) * 2 ^ (p * m - u * k)) := by ring
      _ = 3 ^ (u * m) * (2 * T - 1) ^ (u * m) * 2 ^ ((p + u * (dmin - 1)) * m) := by rw [h2L]
      _ = 2 ^ ((p + u * (dmin - 1)) * m) * (3 ^ (u * m) * (2 * T - 1) ^ (u * m)) := by ring
  have hR :
      (2 ^ m * (3 * T - 1) ^ m * 3 ^ k) ^ u * 3 ^ (p * m - u * k) =
        (3 ^ p * (2 * (3 * T - 1)) ^ u) ^ m := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul 2, ← pow_mul (3 * T - 1), ← pow_mul 3,
        ← pow_mul 3, ← pow_mul (2 * (3 * T - 1)), mul_pow 2]
    rw [show m * u = u * m by ring]
    calc 2 ^ (u * m) * (3 * T - 1) ^ (u * m) * 3 ^ (k * u) * 3 ^ (p * m - u * k)
        = 2 ^ (u * m) * (3 * T - 1) ^ (u * m) * (3 ^ (k * u) * 3 ^ (p * m - u * k)) := by ring
      _ = 2 ^ (u * m) * (3 * T - 1) ^ (u * m) * 3 ^ (p * m) := by rw [h3R]
      _ = 3 ^ (p * m) * (2 ^ (u * m) * (3 * T - 1) ^ (u * m)) := by ring
  rw [hL, hR] at hcomb
  have hroot := le_of_pow_le_pow_left_58 hm hcomb
  omega

/-! ## §1. Universal `1`-Line `q`-Adic Valuation Conservation & `m`-Circuit Minimum-`v_3` Law (`[MO2B]`) -/

private theorem one_line_conservation_plus_58 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus58 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_58 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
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

private theorem one_line_conservation_minus_58 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus58 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) := by
  rcases hC.1 j hj with ⟨ha, hd, _, _, hcx⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hcx' : c ≤ (q - 2) * x ((j + 1) % m) := (hC.1 _ hj').2.2.2.2
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_58 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [hcx, hcx', h2q, h1d] at hW ⊢
  have h2z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ a j : ℤ) * (2 ^ (d j - 1) : ℤ) := by
    exact_mod_cast h2split
  rw [h2z] at hW ⊢
  linarith

private theorem zero_ascent_floor_odd_mod_dvd_plus_58 {q c m M : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hModd : M % 2 = 1) (hC : HetWaveCircuitPlus58 q c m x a d)
    {j : ℕ} (hj : j < m)
    (hMj : M ∣ (q - 2) * x j + c)
    (hMj' : M ∣ (q - 2) * x ((j + 1) % m) + c) :
    M ∣ (2 ^ (d j - 1) - 1) * c := by
  have hcons := one_line_conservation_plus_58 hq hC hj
  obtain ⟨u, hu⟩ := hMj
  obtain ⟨v, hv⟩ := hMj'
  have hdvd_mul : M ∣ 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) := by
    rw [hu, hv] at hcons
    have hL : 2 ^ (a j - 1 + d j) * (M * v) = M * (2 ^ (a j - 1 + d j) * v) := by ring
    have hR : q ^ a j * (M * u) = M * (q ^ a j * u) := by ring
    rw [hL, hR] at hcons
    refine ⟨2 ^ (a j - 1 + d j) * v - q ^ a j * u, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hassoc : 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) = 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
      ring
    rw [hassoc]
    exact Nat.eq_sub_of_add_eq' hcons.symm
  exact (coprime_odd_two_pow_58 hModd (a j)).dvd_of_dvd_mul_left hdvd_mul

private theorem zero_ascent_floor_odd_mod_dvd_minus_58 {q c m M : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hModd : M % 2 = 1) (hC : HetWaveCircuitMinus58 q c m x a d)
    {j : ℕ} (hj : j < m)
    (hMj : M ∣ (q - 2) * x j - c)
    (hMj' : M ∣ (q - 2) * x ((j + 1) % m) - c) :
    M ∣ (2 ^ (d j - 1) - 1) * c := by
  have hcons := one_line_conservation_minus_58 hq hm hC hj
  obtain ⟨u, hu⟩ := hMj
  obtain ⟨v, hv⟩ := hMj'
  have hdvd_mul : M ∣ 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) := by
    rw [hu, hv] at hcons
    have hL : 2 ^ (a j - 1 + d j) * (M * v) = M * (2 ^ (a j - 1 + d j) * v) := by ring
    have hR : q ^ a j * (M * u) = M * (q ^ a j * u) := by ring
    rw [hL, hR] at hcons
    refine ⟨q ^ a j * u - 2 ^ (a j - 1 + d j) * v, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hassoc : 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) = 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
      ring
    rw [hassoc]
    exact Nat.eq_sub_of_add_eq' hcons
  exact (coprime_odd_two_pow_58 hModd (a j)).dvd_of_dvd_mul_left hdvd_mul

/-- **Public Theorem 1 (`[MO2B]` Universal `1`-Line `q`-Adic Valuation Conservation Law,
Zero-Ascent-Floor All-Odd-Modulus Divisibility, & Exact `m`-Circuit Minimum-`v_3` Law)**:
1. Exact `1`-line shift-carry conservation identity for ALL `q ≥ 3` odd, `c ≥ 1`, `m ≥ 1` (BOTH `q x ± c`);
2. **Zero-`a_j ≥ r` All-Odd-Modulus Divisibility Law**: for ANY odd modulus `M`,
   `M ∣ ((q - 2) * x j ± c) ∧ M ∣ ((q - 2) * x j' ± c) ⇒ M ∣ (2 ^ (d j - 1) - 1) * c` (ONLY `1 ≤ a j`!);
3. **Exact `m`-Circuit Minimum-`v_3` Conservation Law**: for ANY `3x + 1` circuit (`m ≥ 1`, ONLY `1 ≤ a j`),
   if `∀ j < m, 3 ^ r ∣ x j + 1` and `¬ (3 ^ (r + 1) ∣ x j_min + 1)`, then at `j_prev = (j_min + m - 1) % m`:
   **`3 ^ r ∣ 2 ^ (d j_prev - 1) - 1 ∧ ¬ (3 ^ (r + 1) ∣ 2 ^ (d j_prev - 1) - 1)`**
   (forcing `d j_prev % 2 = 0` whenever `r = 0`!);
4. **Exact `m = 1` `3`-Adic Valuation Equality (`∀ a 0 ≥ 1, ∀ e : ℕ`)**:
   **`3 ^ e ∣ x 0 + 1 ↔ 3 ^ e ∣ 2 ^ (d 0 - 1) - 1`** (ZERO `a 0 ≥ e` hypothesis!)! -/
theorem universal_one_line_q_adic_valuation_conservation_and_min_v3_law :
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus58 q c m x a d →
      ∀ j < m,
        2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
          q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c) ∧
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitMinus58 q c m x a d →
      ∀ j < m,
        2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
          q ^ a j * ((q - 2) * x j - c)) ∧
    (∀ {q c m M : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → M % 2 = 1 →
      HetWaveCircuitPlus58 q c m x a d →
      ∀ j < m, M ∣ (q - 2) * x j + c → M ∣ (q - 2) * x ((j + 1) % m) + c →
        M ∣ (2 ^ (d j - 1) - 1) * c) ∧
    (∀ {q c m M : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → M % 2 = 1 →
      HetWaveCircuitMinus58 q c m x a d →
      ∀ j < m, M ∣ (q - 2) * x j - c → M ∣ (q - 2) * x ((j + 1) % m) - c →
        M ∣ (2 ^ (d j - 1) - 1) * c) ∧
    (∀ {m r j_min : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → j_min < m →
      HetWaveCircuitPlus58 3 1 m x a d →
      (∀ j < m, 3 ^ r ∣ x j + 1) → ¬ (3 ^ (r + 1) ∣ x j_min + 1) →
      let j_prev := (j_min + m - 1) % m
      3 ^ r ∣ 2 ^ (d j_prev - 1) - 1 ∧
      ¬ (3 ^ (r + 1) ∣ 2 ^ (d j_prev - 1) - 1) ∧
      (r = 0 → d j_prev % 2 = 0)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d →
      ∀ e, 3 ^ e ∣ x 0 + 1 ↔ 3 ^ e ∣ 2 ^ (d 0 - 1) - 1) := by
  refine ⟨fun hq hC j hj => one_line_conservation_plus_58 hq hC hj,
    fun hq hm hC j hj => one_line_conservation_minus_58 hq hm hC hj,
    fun hq hModd hC j hj h1 h2 => zero_ascent_floor_odd_mod_dvd_plus_58 hq hModd hC hj h1 h2,
    fun hq hm hModd hC j hj h1 h2 => zero_ascent_floor_odd_mod_dvd_minus_58 hq hm hModd hC hj h1 h2,
    ?_, ?_⟩
  · -- Exact m-circuit minimum-v_3 conservation law!
    intro m r j_min x a d hm hj_min hC hall hnot
    dsimp only
    set j_prev := (j_min + m - 1) % m
    have hj_prev : j_prev < m := Nat.mod_lt _ (by omega)
    have hnext : (j_prev + 1) % m = j_min := by
      change ((j_min + m - 1) % m + 1) % m = j_min
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hj_min]
    have h3rodd : 3 ^ r % 2 = 1 := pow_odd_mod_two_58 (by decide) r
    have hdvd_r : 3 ^ r ∣ 2 ^ (d j_prev - 1) - 1 := by
      have h := zero_ascent_floor_odd_mod_dvd_plus_58 (by omega : 3 ≤ 3) h3rodd hC hj_prev
        (by simpa using hall j_prev hj_prev) (by rw [hnext]; simpa using hall j_min hj_min)
      simpa using h
    have hnot_r1 : ¬ (3 ^ (r + 1) ∣ 2 ^ (d j_prev - 1) - 1) := by
      intro hdvd_c
      have hcons := one_line_conservation_plus_58 (by omega : 3 ≤ 3) hC hj_prev
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hcons
      rw [hnext] at hcons
      have ha1 : 1 ≤ a j_prev := (hC.1 j_prev hj_prev).1
      have h3r1_term1 : 3 ^ (r + 1) ∣ 3 ^ a j_prev * (x j_prev + 1) := by
        have h3a : 3 ^ 1 ∣ 3 ^ a j_prev := Nat.pow_dvd_pow 3 ha1
        have hmul := Nat.mul_dvd_mul h3a (hall j_prev hj_prev)
        rw [pow_one, mul_comm 3 (3 ^ r), ← pow_succ] at hmul
        exact hmul
      have h3r1_term2 : 3 ^ (r + 1) ∣ 2 ^ a j_prev * (2 ^ (d j_prev - 1) - 1) :=
        Nat.dvd_trans hdvd_c (Nat.dvd_mul_left _ _)
      have h3r1_lhs : 3 ^ (r + 1) ∣ 2 ^ (a j_prev - 1 + d j_prev) * (x j_min + 1) := by
        rw [hcons]
        exact Nat.dvd_add h3r1_term1 h3r1_term2
      have hcop : Nat.Coprime (3 ^ (r + 1)) (2 ^ (a j_prev - 1 + d j_prev)) :=
        coprime_odd_two_pow_58 (pow_odd_mod_two_58 (by decide) (r + 1)) _
      exact hnot (hcop.dvd_of_dvd_mul_left h3r1_lhs)
    refine ⟨hdvd_r, hnot_r1, ?_⟩
    intro hr0
    subst hr0
    simp only [Nat.zero_add, pow_one] at hnot_r1
    have hd1 : 1 ≤ d j_prev := (hC.1 j_prev hj_prev).2.1
    by_contra hodd
    have hdm1_even : ∃ s, d j_prev - 1 = 2 * s := ⟨(d j_prev - 1) / 2, by omega⟩
    obtain ⟨s, hs⟩ := hdm1_even
    rw [hs] at hnot_r1
    exact hnot_r1 (two_pow_mod_one_of_mul_58 (by decide : 3 ∣ 2 ^ 2 - 1) s)
  · -- Exact m = 1 3-adic valuation equality for ALL e and ALL a 0 >= 1!
    intro x a d hC e
    constructor
    · intro h3e
      have h := zero_ascent_floor_odd_mod_dvd_plus_58 (by omega : 3 ≤ 3)
        (pow_odd_mod_two_58 (b := 3) (by decide) e) hC (by omega : 0 < 1)
        (by simpa using h3e) (by simpa [Nat.mod_one] using h3e)
      simpa using h
    · intro hdvd
      induction e with
      | zero => simp
      | succ e ih =>
        have hprev : 3 ^ e ∣ x 0 + 1 :=
          ih (Nat.dvd_trans ⟨3, by rw [pow_succ]⟩ hdvd)
        have hcons := one_line_conservation_plus_58 (by omega : 3 ≤ 3) hC (by omega : 0 < 1)
        simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, Nat.mod_one] at hcons
        have ha1 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
        have hterm1 : 3 ^ (e + 1) ∣ 3 ^ a 0 * (x 0 + 1) := by
          have hmul := Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 ha1) hprev
          rw [pow_one, mul_comm 3 (3 ^ e), ← pow_succ] at hmul
          exact hmul
        have hterm2 : 3 ^ (e + 1) ∣ 2 ^ a 0 * (2 ^ (d 0 - 1) - 1) :=
          Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
        have hlhs : 3 ^ (e + 1) ∣ 2 ^ (a 0 - 1 + d 0) * (x 0 + 1) := by
          rw [hcons]; exact Nat.dvd_add hterm1 hterm2
        have hcop := coprime_odd_two_pow_58 (pow_odd_mod_two_58 (b := 3) (by decide) (e + 1))
          (a 0 - 1 + d 0)
        exact hcop.dvd_of_dvd_mul_left hlhs

/-! ## §2. Zero-Ascent-Floor All-`r` `mod 3^r` Towers & Sharp `m = 1` Horizons (`[MO2B]`, ONLY `1 ≤ a j`!) -/

private theorem three_adic_two_pow_even_exact_58 :
    ∀ r, 1 ≤ r → ∃ u, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ (r - 1)) = 1 + 3 ^ r * u := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨1, by decide, by decide⟩
    · obtain ⟨u, hu3, huEq⟩ := ih (by omega)
      have hexp : 2 * 3 ^ r = (2 * 3 ^ (r - 1)) * 3 := by
        have : 3 ^ r = 3 ^ (r - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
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
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (1 + 3 ^ r * u) ^ 3
            = 1 + 3 * 3 ^ r * u + 3 * 3 ^ r * 3 ^ r * u ^ 2 + 3 ^ r * 3 ^ r * 3 ^ r * u ^ 3 := by
              ring
          _ = 1 + 3 ^ (r + 1) * u + 3 ^ (r + 1) * 3 ^ r * u ^ 2 +
                3 ^ (r + 1) * 3 ^ (2 * r - 1) * u ^ 3 := by
              rw [← h3a, ← h3b, pow_succ]; ring
          _ = 1 + 3 ^ (r + 1) * (u + 3 ^ r * u ^ 2 + 3 ^ (2 * r - 1) * u ^ 3) := by ring

private theorem three_adic_two_pow_sub_one_dvd_iff_58 :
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
      · intro hdvd
        exact exactOrder2_dvd_of_dvd_two_pow_sub_one_58 (by decide : isExactOrder2_58 3 2 = true)
          hdvd
      · intro ⟨s, hs⟩
        rw [hs]; exact two_pow_mod_one_of_mul_58 (by decide : 3 ∣ 2 ^ 2 - 1) s
    · intro n
      rw [Nat.add_sub_cancel]
      constructor
      · intro hdvd
        have hprev := (ih (by omega) n).mp (Nat.dvd_trans ⟨3, by rw [pow_succ]⟩ hdvd)
        obtain ⟨q, rfl⟩ := hprev
        obtain ⟨u, hu3, huEq⟩ := three_adic_two_pow_even_exact_58 r (by omega)
        obtain ⟨u', _, hu'Eq⟩ := three_adic_two_pow_even_exact_58 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        set s := q / 3
        set rem := q % 3
        have hqeq : q = 3 * s + rem := by omega
        have hrem_lt : rem < 3 := Nat.mod_lt q (by omega)
        have hexp : 2 * 3 ^ (r - 1) * q = (2 * 3 ^ r) * s + (2 * 3 ^ (r - 1)) * rem := by
          have h3r : 3 ^ r = 3 ^ (r - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hqeq, h3r]; ring
        have hper_dvd : 3 ^ (r + 1) ∣ 2 ^ ((2 * 3 ^ r) * s) - 1 :=
          two_pow_mod_one_of_mul_58 (M := 3 ^ (r + 1)) (a := 2 * 3 ^ r) ⟨u', by omega⟩ s
        obtain ⟨w, hw⟩ := hper_dvd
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
        have hper1 : (1 + 3 ^ (r + 1) * w) % 3 ^ (r + 1) = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hexp, pow_add, Nat.mul_mod, h2per, hper1, one_mul, Nat.mod_mod, pow_mul, huEq] at hmod_tot
        obtain ⟨wrem, hwrem⟩ := one_add_pow_mod_58 (3 ^ r) u rem
        rw [hwrem] at hmod_tot
        have hdvd_rem := dvd_of_one_add_mod_eq_one_58 hmod_tot
        obtain ⟨t, ht⟩ := hdvd_rem
        rw [pow_succ 3 r, mul_assoc] at ht
        have h3t : rem * u + 3 ^ r * wrem = 3 * t :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 3)) ht
        have h3r0 : 3 ^ r % 3 = 0 := by
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hr', pow_succ]; omega
        have hw0 : (3 ^ r * wrem) % 3 = 0 := by rw [Nat.mul_mod, h3r0]; simp
        have hru0 : (rem * u) % 3 = 0 := by omega
        have hrem0 : rem = 0 := by
          rw [Nat.mul_mod] at hru0
          have : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
          rcases this with h0 | h1 | h2
          · exact h0
          · rw [h1] at hru0; omega
          · rw [h2] at hru0; omega
        refine ⟨s, ?_⟩
        rw [hexp, hrem0, mul_zero, add_zero]
      · intro ⟨s, hs⟩
        rw [hs]
        obtain ⟨u', _, hu'Eq⟩ := three_adic_two_pow_even_exact_58 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        exact two_pow_mod_one_of_mul_58 ⟨u', by omega⟩ s

private theorem check_A1_mod3powr_consts_58 :
    3 ^ 17 < 2 ^ 27 ∧
    3 ^ 51 * 52 ^ 5 < 2 ^ 81 * 51 ^ 5 ∧
    3 ^ 41 < 2 ^ 65 ∧
    pow128_58 3 369 * 160 ^ 12 < pow128_58 2 585 * 159 ^ 12 := by
  decide

private theorem pow_41_12_160_all_r_ge3_58 (r : ℕ) (hr3 : 3 ≤ r) :
    3 ^ (41 * 3 ^ (r - 1)) * 160 ^ 12 < 2 ^ (65 * 3 ^ (r - 1)) * 159 ^ 12 := by
  have h341_lt : 3 ^ 41 < 2 ^ 65 := check_A1_mod3powr_consts_58.2.2.1
  have h3r_ge9 : 9 ≤ 3 ^ (r - 1) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_tail : 3 ^ (41 * (3 ^ (r - 1) - 9)) ≤ 2 ^ (65 * (3 ^ (r - 1) - 9)) := by
    rw [pow_mul 3 41, pow_mul 2 65]
    exact pow_le_pow_left_58 (Nat.le_of_lt h341_lt) _
  have h3split : 3 ^ (41 * 3 ^ (r - 1)) = 3 ^ 369 * 3 ^ (41 * (3 ^ (r - 1) - 9)) := by
    rw [← pow_add]; congr 1; omega
  have h2split : 2 ^ (65 * 3 ^ (r - 1)) = 2 ^ 585 * 2 ^ (65 * (3 ^ (r - 1) - 9)) := by
    rw [← pow_add]; congr 1; omega
  have hbase_const : 3 ^ 369 * 160 ^ 12 < 2 ^ 585 * 159 ^ 12 := by
    have h := check_A1_mod3powr_consts_58.2.2.2
    rw [pow128_58_eq, pow128_58_eq] at h
    exact h
  have hpos_tail : 0 < 2 ^ (65 * (3 ^ (r - 1) - 9)) := Nat.pow_pos (by decide)
  rw [h3split, h2split]
  calc 3 ^ 369 * 3 ^ (41 * (3 ^ (r - 1) - 9)) * 160 ^ 12
      = (3 ^ 369 * 160 ^ 12) * 3 ^ (41 * (3 ^ (r - 1) - 9)) := by rw [mul_right_comm]
    _ ≤ (3 ^ 369 * 160 ^ 12) * 2 ^ (65 * (3 ^ (r - 1) - 9)) :=
        Nat.mul_le_mul_left _ hpow_tail
    _ < (2 ^ 585 * 159 ^ 12) * 2 ^ (65 * (3 ^ (r - 1) - 9)) :=
        Nat.mul_lt_mul_of_pos_right hbase_const hpos_tail
    _ = 2 ^ 585 * 2 ^ (65 * (3 ^ (r - 1) - 9)) * 159 ^ 12 := by rw [mul_right_comm]

private theorem one_circuit_d_ge_two_58 {q c : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus58 q c 1 x a d) : 2 ≤ d 0 := by
  rcases hC.1 0 (by omega) with ⟨ha, hd, hx, _⟩
  by_contra hlt
  have hd1 : d 0 = 1 := by omega
  have hW0 := hC.2.1 0 (by omega)
  simp only [Nat.mod_one, hd1] at hW0
  have hexp : a 0 - 1 + 1 = a 0 := by omega
  rw [hexp] at hW0
  have h2ltq : 2 ^ a 0 < q ^ a 0 := pow_lt_pow_left_58 (by omega) (a 0) ha
  have hqx : 1 ≤ (q - 2) * x 0 := Nat.mul_pos (by omega) (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right h2ltq (by omega : 0 < (q - 2) * x 0)
  omega

/-- **Public Theorem 2 (`[MO2B]` Zero-Ascent-Floor All-`r` Exponential `mod 3^r` Towers &
Sharp `m = 1` Kill Horizons for `mod 9, 27, 81, 243, 729` — COMPLETELY ELIMINATING `a_j ≥ r`!)**:
1. For EVERY `r ≥ 2`, EVERY `m ≥ 1`, and ANY `3x + 1` circuit with `∀ j < m, 2 ≤ d j ∧ 3 ^ r ∣ x j + 1`
   (**ONLY `1 ≤ a j` — ZERO `a j ≥ r` hypothesis!**):
   - `∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j`,
   - **`17 * 3 ^ (r - 1) * m < 5 * sumPref58 a m`** (`∀ r ≥ 2`),
   - **`41 * 3 ^ (r - 1) * m < 12 * sumPref58 a m`** (`∀ r ≥ 3`);
2. For EVERY `m = 1` `3x + 1` circuit (**ZERO `a 0 ≥ r` hypothesis, `2 ≤ d 0` automatic!**):
   - `9 ∣ x 0 + 1 ⇒ 11 ≤ a 0` (kills ALL `1 ≤ a 0 ≤ 10`, SHARP!),
   - `27 ∣ x 0 + 1 ⇒ 31 ≤ a 0` (kills ALL `1 ≤ a 0 ≤ 30`, SHARP!),
   - `81 ∣ x 0 + 1 ⇒ 93 ≤ a 0` (kills ALL `1 ≤ a 0 ≤ 92`, SHARP!),
   - `243 ∣ x 0 + 1 ⇒ 277 ≤ a 0` (kills ALL `1 ≤ a 0 ≤ 276`, SHARP!),
   - `729 ∣ x 0 + 1 ⇒ 831 ≤ a 0` (kills ALL `1 ≤ a 0 ≤ 830`, SHARP!)! -/
theorem universal_zero_ascent_floor_all_r_mod_3powr_towers_and_sharp_one_circuit_horizons :
    (∀ {r m : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → 1 ≤ m →
      HetWaveCircuitPlus58 3 1 m x a d →
      (∀ j < m, 2 ≤ d j ∧ 3 ^ r ∣ x j + 1) →
      (∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j) ∧
      17 * 3 ^ (r - 1) * m < 5 * sumPref58 a m ∧
      (3 ≤ r → 41 * 3 ^ (r - 1) * m < 12 * sumPref58 a m)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d → 9 ∣ x 0 + 1 → 11 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d → 27 ∣ x 0 + 1 → 31 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d → 81 ∣ x 0 + 1 → 93 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d → 243 ∣ x 0 + 1 → 277 ≤ a 0) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d → 729 ∣ x 0 + 1 → 831 ≤ a 0) := by
  have hall : ∀ {r m : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → 1 ≤ m →
      HetWaveCircuitPlus58 3 1 m x a d →
      (∀ j < m, 2 ≤ d j ∧ 3 ^ r ∣ x j + 1) →
      (∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j) ∧
      17 * 3 ^ (r - 1) * m < 5 * sumPref58 a m ∧
      (3 ≤ r → 41 * 3 ^ (r - 1) * m < 12 * sumPref58 a m) := by
    intro r m x a d hr hm hC hhyp
    have h3rodd : 3 ^ r % 2 = 1 := pow_odd_mod_two_58 (by decide) r
    have ht_lift : ∀ j < m, 3 ^ r ≤ (x j + 1) / 2 ^ a j := by
      intro j hj
      have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
      have h3r_dvd : 3 ^ r ∣ 2 ^ a j * ((x j + 1) / 2 ^ a j) := by
        rw [hdiv]; exact (hhyp j hj).2
      have hdvd_t := (coprime_odd_two_pow_58 h3rodd (a j)).dvd_of_dvd_mul_left h3r_dvd
      have htpos : 0 < (x j + 1) / 2 ^ a j := by
        by_contra h0
        have hzero : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [hzero, mul_zero] at hdiv; omega
      exact Nat.le_of_dvd htpos hdvd_t
    have hd_lb : ∀ j < m, 2 * 3 ^ (r - 1) ∣ d j - 1 ∧ 2 * 3 ^ (r - 1) + 1 ≤ d j := by
      intro j hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hsub := zero_ascent_floor_odd_mod_dvd_plus_58 (by omega : 3 ≤ 3) h3rodd hC hj
        (by simpa using (hhyp j hj).2) (by simpa using (hhyp _ hj').2)
      simp only [mul_one] at hsub
      have hord := (three_adic_two_pow_sub_one_dvd_iff_58 r (by omega) (d j - 1)).mp hsub
      have hdj2 : 2 ≤ d j := (hhyp j hj).1
      exact ⟨hord, by have := Nat.le_of_dvd (by omega : 0 < d j - 1) hord; omega⟩
    have h3r_ge9 : 9 ≤ 3 ^ r := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
    refine ⟨hd_lb, ?_, ?_⟩
    · -- 17 * 3^(r-1) * m < 5 * k (ALL r >= 2, A = 1, T = 3^r, ratio 52/51!)
      have hrat : 51 * (2 * (3 * 3 ^ r - 1)) ≤ 52 * (3 * (2 * 3 ^ r - 1)) := by omega
      have hrat5 := pow_le_pow_left_58 hrat 5
      rw [mul_pow 51, mul_pow 52] at hrat5
      have h317 := check_A1_mod3powr_consts_58.1
      have hbase := check_A1_mod3powr_consts_58.2.1
      have h3r_ge3 : 3 ≤ 3 ^ (r - 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have htail : 3 ^ (17 * (3 ^ (r - 1) - 3)) ≤ 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
        rw [pow_mul 3 17, pow_mul 2 27]
        exact pow_le_pow_left_58 (Nat.le_of_lt h317) _
      have hmain : 3 ^ (17 * 3 ^ (r - 1)) * 52 ^ 5 < 2 ^ (27 * 3 ^ (r - 1)) * 51 ^ 5 := by
        have h3s : 3 ^ (17 * 3 ^ (r - 1)) = 3 ^ 51 * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by
          rw [← pow_add]; congr 1; omega
        have h2s : 2 ^ (27 * 3 ^ (r - 1)) = 2 ^ 81 * 2 ^ (27 * (3 ^ (r - 1) - 3)) := by
          rw [← pow_add]; congr 1; omega
        rw [h3s, h2s]
        calc 3 ^ 51 * 3 ^ (17 * (3 ^ (r - 1) - 3)) * 52 ^ 5
            = (3 ^ 51 * 52 ^ 5) * 3 ^ (17 * (3 ^ (r - 1) - 3)) := by ring
          _ ≤ (3 ^ 51 * 52 ^ 5) * 2 ^ (27 * (3 ^ (r - 1) - 3)) := Nat.mul_le_mul_left _ htail
          _ < (2 ^ 81 * 51 ^ 5) * 2 ^ (27 * (3 ^ (r - 1) - 3)) :=
              Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by omega))
          _ = 2 ^ 81 * 2 ^ (27 * (3 ^ (r - 1) - 3)) * 51 ^ 5 := by ring
      have hcrit :
          3 ^ (17 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 5 <
            2 ^ (17 * 3 ^ (r - 1) + 5 * (2 * 3 ^ (r - 1) + 1 - 1)) *
              (3 * (2 * 3 ^ r - 1)) ^ 5 := by
        rw [show 17 * 3 ^ (r - 1) + 5 * (2 * 3 ^ (r - 1) + 1 - 1) = 27 * 3 ^ (r - 1) by omega]
        have hposR : 0 < (3 * (2 * 3 ^ r - 1)) ^ 5 := Nat.pow_pos (by omega)
        have hmul :
            51 ^ 5 * (3 ^ (17 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 5) <
              51 ^ 5 * (2 ^ (27 * 3 ^ (r - 1)) * (3 * (2 * 3 ^ r - 1)) ^ 5) := by
          calc 51 ^ 5 * (3 ^ (17 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 5)
              = 3 ^ (17 * 3 ^ (r - 1)) * (51 ^ 5 * (2 * (3 * 3 ^ r - 1)) ^ 5) := by ring
            _ ≤ 3 ^ (17 * 3 ^ (r - 1)) * (52 ^ 5 * (3 * (2 * 3 ^ r - 1)) ^ 5) :=
                Nat.mul_le_mul_left _ hrat5
            _ = (3 ^ (17 * 3 ^ (r - 1)) * 52 ^ 5) * (3 * (2 * 3 ^ r - 1)) ^ 5 := by ring
            _ < (2 ^ (27 * 3 ^ (r - 1)) * 51 ^ 5) * (3 * (2 * 3 ^ r - 1)) ^ 5 :=
                Nat.mul_lt_mul_of_pos_right hmain hposR
            _ = 51 ^ 5 * (2 ^ (27 * 3 ^ (r - 1)) * (3 * (2 * 3 ^ r - 1)) ^ 5) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact zero_ascent_floor_rational_slope_58 (dmin := 2 * 3 ^ (r - 1) + 1) hm
        (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hd_lb j hj).2)
        ht_lift hcrit
    · -- 41 * 3^(r-1) * m < 12 * k (ALL r >= 3, A = 1, T = 3^r, ratio 160/159!)
      intro hr3
      have h3r_ge27 : 27 ≤ 3 ^ r := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr3
      have hrat : 159 * (2 * (3 * 3 ^ r - 1)) ≤ 160 * (3 * (2 * 3 ^ r - 1)) := by omega
      have hrat12 := pow_le_pow_left_58 hrat 12
      rw [mul_pow 159, mul_pow 160] at hrat12
      have hmain := pow_41_12_160_all_r_ge3_58 r hr3
      have hcrit :
          3 ^ (41 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 12 <
            2 ^ (41 * 3 ^ (r - 1) + 12 * (2 * 3 ^ (r - 1) + 1 - 1)) *
              (3 * (2 * 3 ^ r - 1)) ^ 12 := by
        rw [show 41 * 3 ^ (r - 1) + 12 * (2 * 3 ^ (r - 1) + 1 - 1) = 65 * 3 ^ (r - 1) by omega]
        have hposR : 0 < (3 * (2 * 3 ^ r - 1)) ^ 12 := Nat.pow_pos (by omega)
        have hmul :
            159 ^ 12 * (3 ^ (41 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 12) <
              159 ^ 12 * (2 ^ (65 * 3 ^ (r - 1)) * (3 * (2 * 3 ^ r - 1)) ^ 12) := by
          calc 159 ^ 12 * (3 ^ (41 * 3 ^ (r - 1)) * (2 * (3 * 3 ^ r - 1)) ^ 12)
              = 3 ^ (41 * 3 ^ (r - 1)) * (159 ^ 12 * (2 * (3 * 3 ^ r - 1)) ^ 12) := by ring
            _ ≤ 3 ^ (41 * 3 ^ (r - 1)) * (160 ^ 12 * (3 * (2 * 3 ^ r - 1)) ^ 12) :=
                Nat.mul_le_mul_left _ hrat12
            _ = (3 ^ (41 * 3 ^ (r - 1)) * 160 ^ 12) * (3 * (2 * 3 ^ r - 1)) ^ 12 := by ring
            _ < (2 ^ (65 * 3 ^ (r - 1)) * 159 ^ 12) * (3 * (2 * 3 ^ r - 1)) ^ 12 :=
                Nat.mul_lt_mul_of_pos_right hmain hposR
            _ = 159 ^ 12 * (2 ^ (65 * 3 ^ (r - 1)) * (3 * (2 * 3 ^ r - 1)) ^ 12) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact zero_ascent_floor_rational_slope_58 (dmin := 2 * 3 ^ (r - 1) + 1) hm
        (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hd_lb j hj).2)
        ht_lift hcrit
  have hm1_apply : ∀ {r : ℕ} {x a d : ℕ → ℕ}, 2 ≤ r → HetWaveCircuitPlus58 3 1 1 x a d →
      3 ^ r ∣ x 0 + 1 →
      17 * 3 ^ (r - 1) < 5 * a 0 ∧ (3 ≤ r → 41 * 3 ^ (r - 1) < 12 * a 0) := by
    intro r x a d hr hC h3r
    have hd2 := one_circuit_d_ge_two_58 (by omega : 3 ≤ 3) hC
    have htw := hall hr le_rfl hC (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; exact ⟨hd2, h3r⟩)
    have hsum : sumPref58 a 1 = a 0 := by simp [sumPref58]
    refine ⟨by have := htw.2.1; rw [hsum, mul_one] at this; exact this, ?_⟩
    intro hr3
    have := htw.2.2 hr3; rw [hsum, mul_one] at this; exact this
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a d hC h9; have := (hm1_apply (r := 2) (by omega) hC h9).1; omega
  · intro x a d hC h27; have := (hm1_apply (r := 3) (by omega) hC h27).2 (by omega); omega
  · intro x a d hC h81; have := (hm1_apply (r := 4) (by omega) hC h81).2 (by omega); omega
  · intro x a d hC h243; have := (hm1_apply (r := 5) (by omega) hC h243).2 (by omega); omega
  · intro x a d hC h729; have := (hm1_apply (r := 6) (by omega) hC h729).2 (by omega); omega

/-! ## §3. All-Odd-Prime `D`-Valuation Law, Infinite `5`-Adic Tower, & `8`-Prime-Power Atlas (`[MP2A]`) -/

/-- **Public Theorem 3 (`[MP2A]` Exact `m = 1` All-Odd-Prime `D`-Valuation Law — ZERO `a_0 ≥ r`!)**:
1. Exact `m = 1` `D`-valuation identity (BOTH `q x + c` & `q x - c`):
   - `(2 ^ (a 0 - 1 + d 0) - q ^ a 0) * ((q - 2) * x 0 + c) = 2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c` (`q x + c`),
   - `(q ^ a 0 - 2 ^ (a 0 - 1 + d 0)) * ((q - 2) * x 0 - c) = 2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c` (`q x - c`);
2. For `3x + 1` (`m = 1`, EVERY `a 0 ≥ 1`) and EVERY odd modulus `M` (`M % 2 = 1`, e.g., `M = p ^ e`):
   **`M ∣ (2 ^ (a 0 - 1 + d 0) - 3 ^ a 0) * (x 0 + 1) ↔ M ∣ 2 ^ (d 0 - 1) - 1`**
   (locking `v_p(D) + v_p(x 0 + 1) = v_p(2 ^ (d 0 - 1) - 1)` for EVERY odd prime `p`, AND forcing
   `M ∣ 2 ^ (d 0 - 1) - 1` whenever `M ∣ D` OR `M ∣ x 0 + 1`!)! -/
theorem universal_one_circuit_all_odd_prime_D_valuation_law :
    (∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus58 q c 1 x a d →
      2 ≤ d 0 ∧
      (2 ^ (a 0 - 1 + d 0) - q ^ a 0) * ((q - 2) * x 0 + c) =
        2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c) ∧
    (∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitMinus58 q c 1 x a d →
      (q ^ a 0 - 2 ^ (a 0 - 1 + d 0)) * ((q - 2) * x 0 - c) =
        2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c) ∧
    (∀ {M : ℕ} {x a d : ℕ → ℕ}, M % 2 = 1 → HetWaveCircuitPlus58 3 1 1 x a d →
      (M ∣ (2 ^ (a 0 - 1 + d 0) - 3 ^ a 0) * (x 0 + 1) ↔ M ∣ 2 ^ (d 0 - 1) - 1) ∧
      (M ∣ (2 ^ (a 0 - 1 + d 0) - 3 ^ a 0) → M ∣ 2 ^ (d 0 - 1) - 1) ∧
      (M ∣ (x 0 + 1) → M ∣ 2 ^ (d 0 - 1) - 1)) := by
  have hplus : ∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus58 q c 1 x a d →
      2 ≤ d 0 ∧
      (2 ^ (a 0 - 1 + d 0) - q ^ a 0) * ((q - 2) * x 0 + c) =
        2 ^ a 0 * (2 ^ (d 0 - 1) - 1) * c := by
    intro q c x a d hq hC
    have hd2 := one_circuit_d_ge_two_58 hq hC
    have hcons := one_line_conservation_plus_58 hq hC (by omega : 0 < 1)
    simp only [Nat.mod_one] at hcons
    refine ⟨hd2, ?_⟩
    rw [Nat.sub_mul]
    omega
  refine ⟨hplus, ?_, ?_⟩
  · intro q c x a d hq hC
    have hcons := one_line_conservation_minus_58 hq le_rfl hC (by omega : 0 < 1)
    simp only [Nat.mod_one] at hcons
    rw [Nat.sub_mul]
    omega
  · intro M x a d hModd hC
    have hid := (hplus (by omega : 3 ≤ 3) hC).2
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hid
    have hiff : M ∣ (2 ^ (a 0 - 1 + d 0) - 3 ^ a 0) * (x 0 + 1) ↔ M ∣ 2 ^ (d 0 - 1) - 1 := by
      rw [hid]
      constructor
      · exact (coprime_odd_two_pow_58 hModd (a 0)).dvd_of_dvd_mul_left
      · exact fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ _)
    refine ⟨hiff, ?_, ?_⟩
    · intro hD; exact hiff.mp (Nat.dvd_trans hD (Nat.dvd_mul_right _ _))
    · intro hx; exact hiff.mp (Nat.dvd_trans hx (Nat.dvd_mul_left _ _))

/-! ### First-Principles Pure-`ℕ` `5`-Adic LTE (`∀ r ≥ 1`) & Infinite `5`-Adic Exponential Tower -/

private theorem five_adic_two_pow_exact_58 :
    ∀ r, 1 ≤ r → ∃ u, u % 5 ≠ 0 ∧ 2 ^ (4 * 5 ^ (r - 1)) = 1 + 5 ^ r * u := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨3, by decide, by decide⟩
    · obtain ⟨u, hu5, huEq⟩ := ih (by omega)
      have hexp : 4 * 5 ^ r = (4 * 5 ^ (r - 1)) * 5 := by
        have : 5 ^ r = 5 ^ (r - 1) * 5 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this]; ring
      refine ⟨u + 2 * 5 ^ r * u ^ 2 + 2 * 5 ^ (2 * r) * u ^ 3 +
          5 ^ (3 * r) * u ^ 4 + 5 ^ (4 * r - 1) * u ^ 5, ?_, ?_⟩
      · have h5pos : ∀ e, 1 ≤ e → 5 ^ e % 5 = 0 := by
          intro e he
          obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          rw [pow_succ]; omega
        have h1 : (2 * 5 ^ r * u ^ 2) % 5 = 0 := by
          rw [show 2 * 5 ^ r * u ^ 2 = 5 ^ r * (2 * u ^ 2) by ring, Nat.mul_mod,
              h5pos r (by omega)]; simp
        have h2 : (2 * 5 ^ (2 * r) * u ^ 3) % 5 = 0 := by
          rw [show 2 * 5 ^ (2 * r) * u ^ 3 = 5 ^ (2 * r) * (2 * u ^ 3) by ring, Nat.mul_mod,
              h5pos (2 * r) (by omega)]; simp
        have h3 : (5 ^ (3 * r) * u ^ 4) % 5 = 0 := by
          rw [Nat.mul_mod, h5pos (3 * r) (by omega)]; simp
        have h4 : (5 ^ (4 * r - 1) * u ^ 5) % 5 = 0 := by
          rw [Nat.mul_mod, h5pos (4 * r - 1) (by omega)]; simp
        omega
      · rw [Nat.add_sub_cancel, hexp, pow_mul, huEq]
        have h5a : 5 ^ (r + 1) * 5 ^ r = 5 * 5 ^ r * 5 ^ r := by rw [pow_succ]; ring
        have h5b : 5 ^ (r + 1) * 5 ^ (2 * r) = 5 * 5 ^ r * 5 ^ r * 5 ^ r := by
          rw [pow_succ 5 r, show 2 * r = r + r by omega, pow_add]; ring
        have h5c : 5 ^ (r + 1) * 5 ^ (3 * r) = 5 * 5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r := by
          rw [pow_succ 5 r, show 3 * r = r + r + r by omega, pow_add, pow_add]; ring
        have h5d : 5 ^ (r + 1) * 5 ^ (4 * r - 1) = 5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (1 + 5 ^ r * u) ^ 5
            = 1 + 5 * 5 ^ r * u + 2 * (5 * 5 ^ r * 5 ^ r) * u ^ 2 +
                2 * (5 * 5 ^ r * 5 ^ r * 5 ^ r) * u ^ 3 +
                (5 * 5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r) * u ^ 4 +
                (5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r * 5 ^ r) * u ^ 5 := by ring
          _ = 1 + 5 ^ (r + 1) * u + 2 * (5 ^ (r + 1) * 5 ^ r) * u ^ 2 +
                2 * (5 ^ (r + 1) * 5 ^ (2 * r)) * u ^ 3 +
                (5 ^ (r + 1) * 5 ^ (3 * r)) * u ^ 4 +
                (5 ^ (r + 1) * 5 ^ (4 * r - 1)) * u ^ 5 := by
              rw [← h5d, ← h5c, ← h5b, ← h5a, pow_succ]; ring
          _ = 1 + 5 ^ (r + 1) * (u + 2 * 5 ^ r * u ^ 2 + 2 * 5 ^ (2 * r) * u ^ 3 +
                5 ^ (3 * r) * u ^ 4 + 5 ^ (4 * r - 1) * u ^ 5) := by ring

private theorem five_adic_two_pow_sub_one_dvd_iff_58 :
    ∀ r, 1 ≤ r → ∀ n, 5 ^ r ∣ 2 ^ n - 1 ↔ 4 * 5 ^ (r - 1) ∣ n := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      intro n
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      constructor
      · exact exactOrder2_dvd_of_dvd_two_pow_sub_one_58 (by decide : isExactOrder2_58 5 4 = true)
      · intro ⟨s, hs⟩
        rw [hs]; exact two_pow_mod_one_of_mul_58 (by decide : 5 ∣ 2 ^ 4 - 1) s
    · intro n
      rw [Nat.add_sub_cancel]
      constructor
      · intro hdvd
        have hprev := (ih (by omega) n).mp (Nat.dvd_trans ⟨5, by rw [pow_succ]⟩ hdvd)
        obtain ⟨q, rfl⟩ := hprev
        obtain ⟨u, hu5, huEq⟩ := five_adic_two_pow_exact_58 r (by omega)
        obtain ⟨u', _, hu'Eq⟩ := five_adic_two_pow_exact_58 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        set s := q / 5
        set rem := q % 5
        have hqeq : q = 5 * s + rem := by omega
        have hrem_lt : rem < 5 := Nat.mod_lt q (by omega)
        have hexp : 4 * 5 ^ (r - 1) * q = (4 * 5 ^ r) * s + (4 * 5 ^ (r - 1)) * rem := by
          have h5r : 5 ^ r = 5 ^ (r - 1) * 5 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hqeq, h5r]; ring
        have hper_dvd : 5 ^ (r + 1) ∣ 2 ^ ((4 * 5 ^ r) * s) - 1 :=
          two_pow_mod_one_of_mul_58 (M := 5 ^ (r + 1)) (a := 4 * 5 ^ r) ⟨u', by omega⟩ s
        obtain ⟨w, hw⟩ := hper_dvd
        have h1per : 1 ≤ 2 ^ ((4 * 5 ^ r) * s) := Nat.one_le_pow _ _ (by omega)
        have h2per : 2 ^ ((4 * 5 ^ r) * s) = 1 + 5 ^ (r + 1) * w := by omega
        have h1tot : 1 ≤ 2 ^ (4 * 5 ^ (r - 1) * q) := Nat.one_le_pow _ _ (by omega)
        obtain ⟨z, hz⟩ := hdvd
        have hge5 : 5 ≤ 5 ^ (r + 1) := by
          calc 5 = 5 ^ 1 := by decide
            _ ≤ 5 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmod_tot : 2 ^ (4 * 5 ^ (r - 1) * q) % 5 ^ (r + 1) = 1 := by
          have h2eq : 2 ^ (4 * 5 ^ (r - 1) * q) = 1 + 5 ^ (r + 1) * z := by omega
          rw [h2eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hper1 : (1 + 5 ^ (r + 1) * w) % 5 ^ (r + 1) = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hexp, pow_add, Nat.mul_mod, h2per, hper1, one_mul, Nat.mod_mod, pow_mul, huEq] at hmod_tot
        obtain ⟨wrem, hwrem⟩ := one_add_pow_mod_58 (5 ^ r) u rem
        rw [hwrem] at hmod_tot
        obtain ⟨t, ht⟩ := dvd_of_one_add_mod_eq_one_58 hmod_tot
        rw [pow_succ 5 r, mul_assoc] at ht
        have h5t : rem * u + 5 ^ r * wrem = 5 * t :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 5)) ht
        have h5r0 : 5 ^ r % 5 = 0 := by
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hr', pow_succ]; omega
        have hw0 : (5 ^ r * wrem) % 5 = 0 := by rw [Nat.mul_mod, h5r0]; simp
        have hru0 : (rem * u) % 5 = 0 := by omega
        have hrem0 : rem = 0 := by
          rw [Nat.mul_mod] at hru0
          have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4
          · exact h0
          · rw [h1] at hru0; omega
          · rw [h2] at hru0; omega
          · rw [h3] at hru0; omega
          · rw [h4] at hru0; omega
        refine ⟨s, ?_⟩
        rw [hexp, hrem0, mul_zero, add_zero]
      · intro ⟨s, hs⟩
        rw [hs]
        obtain ⟨u', _, hu'Eq⟩ := five_adic_two_pow_exact_58 (r + 1) (by omega)
        rw [Nat.add_sub_cancel] at hu'Eq
        exact two_pow_mod_one_of_mul_58 ⟨u', by omega⟩ s

private theorem check_five_adic_tower_consts_58 :
    3 ^ 34 < 2 ^ 54 ∧
    3 ^ 33 * 28 ^ 5 < 2 ^ 53 * 27 ^ 5 ∧
    pow128_58 3 170 * 148 ^ 5 < pow128_58 2 270 * 147 ^ 5 := by
  decide

private theorem pow_34_5_148_all_r_ge2_58 (r : ℕ) (hr2 : 2 ≤ r) :
    3 ^ (34 * 5 ^ (r - 1)) * 148 ^ 5 < 2 ^ (54 * 5 ^ (r - 1)) * 147 ^ 5 := by
  have h334 : 3 ^ 34 < 2 ^ 54 := check_five_adic_tower_consts_58.1
  have h5r_ge5 : 5 ≤ 5 ^ (r - 1) := by
    calc 5 = 5 ^ 1 := by decide
      _ ≤ 5 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have htail : 3 ^ (34 * (5 ^ (r - 1) - 5)) ≤ 2 ^ (54 * (5 ^ (r - 1) - 5)) := by
    rw [pow_mul 3 34, pow_mul 2 54]
    exact pow_le_pow_left_58 (Nat.le_of_lt h334) _
  have h3s : 3 ^ (34 * 5 ^ (r - 1)) = 3 ^ 170 * 3 ^ (34 * (5 ^ (r - 1) - 5)) := by
    rw [← pow_add]; congr 1; omega
  have h2s : 2 ^ (54 * 5 ^ (r - 1)) = 2 ^ 270 * 2 ^ (54 * (5 ^ (r - 1) - 5)) := by
    rw [← pow_add]; congr 1; omega
  have hbase : 3 ^ 170 * 148 ^ 5 < 2 ^ 270 * 147 ^ 5 := by
    have h := check_five_adic_tower_consts_58.2.2
    rw [pow128_58_eq, pow128_58_eq] at h
    exact h
  have hpos_tail : 0 < 2 ^ (54 * (5 ^ (r - 1) - 5)) := Nat.pow_pos (by decide)
  rw [h3s, h2s]
  calc 3 ^ 170 * 3 ^ (34 * (5 ^ (r - 1) - 5)) * 148 ^ 5
      = (3 ^ 170 * 148 ^ 5) * 3 ^ (34 * (5 ^ (r - 1) - 5)) := by rw [mul_right_comm]
    _ ≤ (3 ^ 170 * 148 ^ 5) * 2 ^ (54 * (5 ^ (r - 1) - 5)) := Nat.mul_le_mul_left _ htail
    _ < (2 ^ 270 * 147 ^ 5) * 2 ^ (54 * (5 ^ (r - 1) - 5)) :=
        Nat.mul_lt_mul_of_pos_right hbase hpos_tail
    _ = 2 ^ 270 * 2 ^ (54 * (5 ^ (r - 1) - 5)) * 147 ^ 5 := by rw [mul_right_comm]

/-- **Public Theorem 4 (First-Principles `5`-Adic LTE + Infinite Zero-Ascent-Floor All-`r`
`5`-Adic Exponential Tower `∀ r ≥ 1, ∀ m ≥ 1` TO INFINITY!)**:
1. Exact `5`-adic order of `2` (`∀ r ≥ 1`): **`5 ^ r ∣ 2 ^ n - 1 ↔ 4 * 5 ^ (r - 1) ∣ n`**;
2. For EVERY `r ≥ 1`, EVERY `m ≥ 1`, and ANY `3x + 1` circuit with `∀ j < m, 2 ≤ d j ∧ 5 ^ r ∣ x j + 1`
   (**ONLY `1 ≤ a j` — ZERO `a j ≥ r` hypothesis!**):
   - `∀ j < m, 4 * 5 ^ (r - 1) ∣ d j - 1 ∧ 4 * 5 ^ (r - 1) + 1 ≤ d j`,
   - **`(34 * 5 ^ (r - 1) - 1) * m < 5 * sumPref58 a m`** (`∀ r ≥ 1` TO INFINITY!),
   - **`34 * 5 ^ (r - 1) * m < 5 * sumPref58 a m`** (`∀ r ≥ 2` TO INFINITY!)! -/
theorem universal_all_r_five_adic_lte_and_zero_ascent_floor_exponential_tower :
    (∀ r, 1 ≤ r → ∀ n, 5 ^ r ∣ 2 ^ n - 1 ↔ 4 * 5 ^ (r - 1) ∣ n) ∧
    (∀ {r m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ r → 1 ≤ m →
      HetWaveCircuitPlus58 3 1 m x a d →
      (∀ j < m, 2 ≤ d j ∧ 5 ^ r ∣ x j + 1) →
      (∀ j < m, 4 * 5 ^ (r - 1) ∣ d j - 1 ∧ 4 * 5 ^ (r - 1) + 1 ≤ d j) ∧
      (34 * 5 ^ (r - 1) - 1) * m < 5 * sumPref58 a m ∧
      (2 ≤ r → 34 * 5 ^ (r - 1) * m < 5 * sumPref58 a m)) := by
  refine ⟨five_adic_two_pow_sub_one_dvd_iff_58, ?_⟩
  intro r m x a d hr hm hC hhyp
  have h5rodd : 5 ^ r % 2 = 1 := pow_odd_mod_two_58 (by decide) r
  have ht_lift : ∀ j < m, 5 ^ r ≤ (x j + 1) / 2 ^ a j := by
    intro j hj
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have h5r_dvd : 5 ^ r ∣ 2 ^ a j * ((x j + 1) / 2 ^ a j) := by
      rw [hdiv]; exact (hhyp j hj).2
    have hdvd_t := (coprime_odd_two_pow_58 h5rodd (a j)).dvd_of_dvd_mul_left h5r_dvd
    have htpos : 0 < (x j + 1) / 2 ^ a j := by
      by_contra h0
      have hzero : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hzero, mul_zero] at hdiv; omega
    exact Nat.le_of_dvd htpos hdvd_t
  have hd_lb : ∀ j < m, 4 * 5 ^ (r - 1) ∣ d j - 1 ∧ 4 * 5 ^ (r - 1) + 1 ≤ d j := by
    intro j hj
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hsub := zero_ascent_floor_odd_mod_dvd_plus_58 (by omega : 3 ≤ 3) h5rodd hC hj
      (by simpa using (hhyp j hj).2) (by simpa using (hhyp _ hj').2)
    simp only [mul_one] at hsub
    have hord := (five_adic_two_pow_sub_one_dvd_iff_58 r hr (d j - 1)).mp hsub
    have hdj2 : 2 ≤ d j := (hhyp j hj).1
    exact ⟨hord, by have := Nat.le_of_dvd (by omega : 0 < d j - 1) hord; omega⟩
  have h5r_ge5 : 5 ≤ 5 ^ r := by
    calc 5 = 5 ^ 1 := by decide
      _ ≤ 5 ^ r := Nat.pow_le_pow_right (by omega) hr
  refine ⟨hd_lb, ?_, ?_⟩
  · -- (34 * 5^(r-1) - 1) * m < 5 * k (ALL r >= 1)
    have hrat : 27 * (2 * (3 * 5 ^ r - 1)) ≤ 28 * (3 * (2 * 5 ^ r - 1)) := by omega
    have hrat5 := pow_le_pow_left_58 hrat 5
    rw [mul_pow 27, mul_pow 28] at hrat5
    have h334 := check_five_adic_tower_consts_58.1
    have hbase := check_five_adic_tower_consts_58.2.1
    have h5rm1 : 1 ≤ 5 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    have htail : 3 ^ (34 * (5 ^ (r - 1) - 1)) ≤ 2 ^ (54 * (5 ^ (r - 1) - 1)) := by
      rw [pow_mul 3 34, pow_mul 2 54]
      exact pow_le_pow_left_58 (Nat.le_of_lt h334) _
    have hmain : 3 ^ (34 * 5 ^ (r - 1) - 1) * 28 ^ 5 < 2 ^ (54 * 5 ^ (r - 1) - 1) * 27 ^ 5 := by
      have h3s : 3 ^ (34 * 5 ^ (r - 1) - 1) = 3 ^ 33 * 3 ^ (34 * (5 ^ (r - 1) - 1)) := by
        rw [← pow_add]; congr 1; omega
      have h2s : 2 ^ (54 * 5 ^ (r - 1) - 1) = 2 ^ 53 * 2 ^ (54 * (5 ^ (r - 1) - 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [h3s, h2s]
      calc 3 ^ 33 * 3 ^ (34 * (5 ^ (r - 1) - 1)) * 28 ^ 5
          = (3 ^ 33 * 28 ^ 5) * 3 ^ (34 * (5 ^ (r - 1) - 1)) := by ring
        _ ≤ (3 ^ 33 * 28 ^ 5) * 2 ^ (54 * (5 ^ (r - 1) - 1)) := Nat.mul_le_mul_left _ htail
        _ < (2 ^ 53 * 27 ^ 5) * 2 ^ (54 * (5 ^ (r - 1) - 1)) :=
            Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by omega))
        _ = 2 ^ 53 * 2 ^ (54 * (5 ^ (r - 1) - 1)) * 27 ^ 5 := by ring
    have hcrit :
        3 ^ (34 * 5 ^ (r - 1) - 1) * (2 * (3 * 5 ^ r - 1)) ^ 5 <
          2 ^ (34 * 5 ^ (r - 1) - 1 + 5 * (4 * 5 ^ (r - 1) + 1 - 1)) *
            (3 * (2 * 5 ^ r - 1)) ^ 5 := by
      rw [show 34 * 5 ^ (r - 1) - 1 + 5 * (4 * 5 ^ (r - 1) + 1 - 1) = 54 * 5 ^ (r - 1) - 1 by omega]
      have hposR : 0 < (3 * (2 * 5 ^ r - 1)) ^ 5 := Nat.pow_pos (by omega)
      have hmul :
          27 ^ 5 * (3 ^ (34 * 5 ^ (r - 1) - 1) * (2 * (3 * 5 ^ r - 1)) ^ 5) <
            27 ^ 5 * (2 ^ (54 * 5 ^ (r - 1) - 1) * (3 * (2 * 5 ^ r - 1)) ^ 5) := by
        calc 27 ^ 5 * (3 ^ (34 * 5 ^ (r - 1) - 1) * (2 * (3 * 5 ^ r - 1)) ^ 5)
            = 3 ^ (34 * 5 ^ (r - 1) - 1) * (27 ^ 5 * (2 * (3 * 5 ^ r - 1)) ^ 5) := by ring
          _ ≤ 3 ^ (34 * 5 ^ (r - 1) - 1) * (28 ^ 5 * (3 * (2 * 5 ^ r - 1)) ^ 5) :=
              Nat.mul_le_mul_left _ hrat5
          _ = (3 ^ (34 * 5 ^ (r - 1) - 1) * 28 ^ 5) * (3 * (2 * 5 ^ r - 1)) ^ 5 := by ring
          _ < (2 ^ (54 * 5 ^ (r - 1) - 1) * 27 ^ 5) * (3 * (2 * 5 ^ r - 1)) ^ 5 :=
              Nat.mul_lt_mul_of_pos_right hmain hposR
          _ = 27 ^ 5 * (2 ^ (54 * 5 ^ (r - 1) - 1) * (3 * (2 * 5 ^ r - 1)) ^ 5) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact zero_ascent_floor_rational_slope_58 (dmin := 4 * 5 ^ (r - 1) + 1) hm
      (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hd_lb j hj).2)
      ht_lift hcrit
  · -- 34 * 5^(r-1) * m < 5 * k (ALL r >= 2)
    intro hr2
    have h5r_ge25 : 25 ≤ 5 ^ r := by
      calc 25 = 5 ^ 2 := by decide
        _ ≤ 5 ^ r := Nat.pow_le_pow_right (by omega) hr2
    have hrat : 147 * (2 * (3 * 5 ^ r - 1)) ≤ 148 * (3 * (2 * 5 ^ r - 1)) := by omega
    have hrat5 := pow_le_pow_left_58 hrat 5
    rw [mul_pow 147, mul_pow 148] at hrat5
    have hmain := pow_34_5_148_all_r_ge2_58 r hr2
    have hcrit :
        3 ^ (34 * 5 ^ (r - 1)) * (2 * (3 * 5 ^ r - 1)) ^ 5 <
          2 ^ (34 * 5 ^ (r - 1) + 5 * (4 * 5 ^ (r - 1) + 1 - 1)) *
            (3 * (2 * 5 ^ r - 1)) ^ 5 := by
      rw [show 34 * 5 ^ (r - 1) + 5 * (4 * 5 ^ (r - 1) + 1 - 1) = 54 * 5 ^ (r - 1) by omega]
      have hposR : 0 < (3 * (2 * 5 ^ r - 1)) ^ 5 := Nat.pow_pos (by omega)
      have hmul :
          147 ^ 5 * (3 ^ (34 * 5 ^ (r - 1)) * (2 * (3 * 5 ^ r - 1)) ^ 5) <
            147 ^ 5 * (2 ^ (54 * 5 ^ (r - 1)) * (3 * (2 * 5 ^ r - 1)) ^ 5) := by
        calc 147 ^ 5 * (3 ^ (34 * 5 ^ (r - 1)) * (2 * (3 * 5 ^ r - 1)) ^ 5)
            = 3 ^ (34 * 5 ^ (r - 1)) * (147 ^ 5 * (2 * (3 * 5 ^ r - 1)) ^ 5) := by ring
          _ ≤ 3 ^ (34 * 5 ^ (r - 1)) * (148 ^ 5 * (3 * (2 * 5 ^ r - 1)) ^ 5) :=
              Nat.mul_le_mul_left _ hrat5
          _ = (3 ^ (34 * 5 ^ (r - 1)) * 148 ^ 5) * (3 * (2 * 5 ^ r - 1)) ^ 5 := by ring
          _ < (2 ^ (54 * 5 ^ (r - 1)) * 147 ^ 5) * (3 * (2 * 5 ^ r - 1)) ^ 5 :=
              Nat.mul_lt_mul_of_pos_right hmain hposR
          _ = 147 ^ 5 * (2 ^ (54 * 5 ^ (r - 1)) * (3 * (2 * 5 ^ r - 1)) ^ 5) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact zero_ascent_floor_rational_slope_58 (dmin := 4 * 5 ^ (r - 1) + 1) hm
      (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _) hC (fun j hj => (hd_lb j hj).2)
      ht_lift hcrit

/-! ### Complete `[MP2A]` `8`-Prime-Power Order-Ascent Atlas (`5, 25, 7, 49, 11, 121, 13, 19`) -/

/-- Decidable certificate verifying BOTH `ord_M(2) = ordM` AND the exact `A = 1, T = M` all-`m`
slope criterion `3 ^ p * (2 * (3 * M - 1)) < 2 ^ (p + ordM) * (3 * (2 * M - 1))` using `pow128_58`. -/
def checkPrimeOrderSlope58 (M ordM p : ℕ) : Bool :=
  isExactOrder2_58 M ordM &&
  decide (pow128_58 3 p * (2 * (3 * M - 1)) < pow128_58 2 (p + ordM) * (3 * (2 * M - 1)))

private theorem prime_order_slope_of_check_58 {M ordM p m : ℕ} {x a d : ℕ → ℕ}
    (hm : 1 ≤ m) (hC : HetWaveCircuitPlus58 3 1 m x a d)
    (hhyp : ∀ j < m, 2 ≤ d j ∧ M ∣ x j + 1)
    (hchk : checkPrimeOrderSlope58 M ordM p = true) :
    (∀ j < m, ordM ∣ d j - 1 ∧ ordM + 1 ≤ d j) ∧ p * m < sumPref58 a m := by
  unfold checkPrimeOrderSlope58 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hord_chk, hcrit_raw⟩
  have hord_parts := hord_chk
  unfold isExactOrder2_58 at hord_parts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hord_parts
  have hM3 : 3 ≤ M := hord_parts.1.1.1
  have hModd : M % 2 = 1 := hord_parts.1.1.2
  have ht_lift : ∀ j < m, M ≤ (x j + 1) / 2 ^ a j := by
    intro j hj
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hMdvd : M ∣ 2 ^ a j * ((x j + 1) / 2 ^ a j) := by rw [hdiv]; exact (hhyp j hj).2
    have hdvd_t := (coprime_odd_two_pow_58 hModd (a j)).dvd_of_dvd_mul_left hMdvd
    have htpos : 0 < (x j + 1) / 2 ^ a j := by
      by_contra h0
      have hzero : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hzero, mul_zero] at hdiv; omega
    exact Nat.le_of_dvd htpos hdvd_t
  have hd_lb : ∀ j < m, ordM ∣ d j - 1 ∧ ordM + 1 ≤ d j := by
    intro j hj
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hsub := zero_ascent_floor_odd_mod_dvd_plus_58 (by omega : 3 ≤ 3) hModd hC hj
      (by simpa using (hhyp j hj).2) (by simpa using (hhyp _ hj').2)
    simp only [mul_one] at hsub
    have hord := exactOrder2_dvd_of_dvd_two_pow_sub_one_58 hord_chk hsub
    have hdj2 : 2 ≤ d j := (hhyp j hj).1
    exact ⟨hord, by have := Nat.le_of_dvd (by omega : 0 < d j - 1) hord; omega⟩
  refine ⟨hd_lb, ?_⟩
  have hcrit : 3 ^ p * (2 * (3 * M - 1)) ^ 1 <
      2 ^ (p + 1 * (ordM + 1 - 1)) * (3 * (2 * M - 1)) ^ 1 := by
    rw [pow128_58_eq, pow128_58_eq] at hcrit_raw
    simpa only [pow_one, one_mul, Nat.add_sub_cancel] using hcrit_raw
  have hres := zero_ascent_floor_rational_slope_58 (dmin := ordM + 1) hm (by omega)
    (Nat.succ_pos _) hC (fun j hj => (hd_lb j hj).2) ht_lift hcrit
  simpa only [one_mul] using hres

private theorem check_eight_prime_powers_58 :
    checkPrimeOrderSlope58 5 4 6 = true ∧
    checkPrimeOrderSlope58 25 20 34 = true ∧
    checkPrimeOrderSlope58 7 3 5 = true ∧
    checkPrimeOrderSlope58 49 21 35 = true ∧
    checkPrimeOrderSlope58 11 10 17 = true ∧
    checkPrimeOrderSlope58 121 110 188 = true ∧
    checkPrimeOrderSlope58 13 12 20 = true ∧
    checkPrimeOrderSlope58 19 18 30 = true := by
  decide

private theorem check_eight_prime_powers_sharpness_58 :
    ((5 * 2 ^ 7 - 1) * 2 ^ 4 + 1 ≤ 5 * 3 ^ 7) ∧
    ((25 * 2 ^ 35 - 1) * 2 ^ 20 + 1 ≤ 25 * 3 ^ 35) ∧
    ((7 * 2 ^ 6 - 1) * 2 ^ 3 + 1 ≤ 7 * 3 ^ 6) ∧
    ((49 * 2 ^ 36 - 1) * 2 ^ 21 + 1 ≤ 49 * 3 ^ 36) ∧
    ((11 * 2 ^ 18 - 1) * 2 ^ 10 + 1 ≤ 11 * 3 ^ 18) ∧
    ((121 * pow128_58 2 189 - 1) * pow128_58 2 110 + 1 ≤ 121 * pow128_58 3 189) ∧
    ((13 * 2 ^ 21 - 1) * 2 ^ 12 + 1 ≤ 13 * 3 ^ 21) ∧
    ((19 * 2 ^ 31 - 1) * 2 ^ 18 + 1 ≤ 19 * 3 ^ 31) := by
  decide

/-- **Public Theorem 5 (`[MP2A]` Complete Zero-Ascent-Floor `8`-Prime-Power Order-Ascent Atlas
for ALL `m ≥ 1` & Sharp `m = 1` Kills: `5, 25, 7, 49, 11, 121, 13, 19`)**:
For EVERY `m ≥ 1`, ONLY `1 ≤ a j` (ZERO `a j ≥ r` hypothesis!), and `∀ j < m, 2 ≤ d j ∧ M ∣ x j + 1`:
- `M = 5` (`ord = 4`): `6 * m < k` (`m = 1 ⇒ 7 ≤ a 0`, SHARP!),
- `M = 25` (`ord = 20`): `34 * m < k` (`m = 1 ⇒ 35 ≤ a 0`, SHARP!),
- `M = 7` (`ord = 3`): `5 * m < k` (`m = 1 ⇒ 6 ≤ a 0`, SHARP!),
- `M = 49` (`ord = 21`): `35 * m < k` (`m = 1 ⇒ 36 ≤ a 0`, SHARP!),
- `M = 11` (`ord = 10`): `17 * m < k` (`m = 1 ⇒ 18 ≤ a 0`, SHARP!),
- `M = 121` (`ord = 110`): `188 * m < k` (`m = 1 ⇒ 189 ≤ a 0`, SHARP!),
- `M = 13` (`ord = 12`): `20 * m < k` (`m = 1 ⇒ 21 ≤ a 0`, SHARP!),
- `M = 19` (`ord = 18`): `30 * m < k` (`m = 1 ⇒ 31 ≤ a 0`, SHARP!),
plus exact sharpness witnesses confirming `{7, 35, 6, 36, 18, 189, 21, 31}` are ALL sharp! -/
theorem universal_all_m_and_one_circuit_prime_power_order_ascent_atlas :
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus58 3 1 m x a d →
      ((∀ j < m, 2 ≤ d j ∧ 5 ∣ x j + 1) → 6 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 25 ∣ x j + 1) → 34 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 7 ∣ x j + 1) → 5 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 49 ∣ x j + 1) → 35 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 11 ∣ x j + 1) → 17 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 121 ∣ x j + 1) → 188 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 13 ∣ x j + 1) → 20 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 19 ∣ x j + 1) → 30 * m < sumPref58 a m)) ∧
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus58 3 1 1 x a d →
      (5 ∣ x 0 + 1 → 7 ≤ a 0) ∧
      (25 ∣ x 0 + 1 → 35 ≤ a 0) ∧
      (7 ∣ x 0 + 1 → 6 ≤ a 0) ∧
      (49 ∣ x 0 + 1 → 36 ≤ a 0) ∧
      (11 ∣ x 0 + 1 → 18 ≤ a 0) ∧
      (121 ∣ x 0 + 1 → 189 ≤ a 0) ∧
      (13 ∣ x 0 + 1 → 21 ≤ a 0) ∧
      (19 ∣ x 0 + 1 → 31 ≤ a 0)) ∧
    ((5 * 2 ^ 7 - 1) * 2 ^ 4 + 1 ≤ 5 * 3 ^ 7 ∧
     (25 * 2 ^ 35 - 1) * 2 ^ 20 + 1 ≤ 25 * 3 ^ 35 ∧
     (7 * 2 ^ 6 - 1) * 2 ^ 3 + 1 ≤ 7 * 3 ^ 6 ∧
     (49 * 2 ^ 36 - 1) * 2 ^ 21 + 1 ≤ 49 * 3 ^ 36 ∧
     (11 * 2 ^ 18 - 1) * 2 ^ 10 + 1 ≤ 11 * 3 ^ 18 ∧
     (121 * 2 ^ 189 - 1) * 2 ^ 110 + 1 ≤ 121 * 3 ^ 189 ∧
     (13 * 2 ^ 21 - 1) * 2 ^ 12 + 1 ≤ 13 * 3 ^ 21 ∧
     (19 * 2 ^ 31 - 1) * 2 ^ 18 + 1 ≤ 19 * 3 ^ 31) := by
  have hc := check_eight_prime_powers_58
  have hsh := check_eight_prime_powers_sharpness_58
  rw [pow128_58_eq, pow128_58_eq, pow128_58_eq] at hsh
  have hallm : ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus58 3 1 m x a d →
      ((∀ j < m, 2 ≤ d j ∧ 5 ∣ x j + 1) → 6 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 25 ∣ x j + 1) → 34 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 7 ∣ x j + 1) → 5 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 49 ∣ x j + 1) → 35 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 11 ∣ x j + 1) → 17 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 121 ∣ x j + 1) → 188 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 13 ∣ x j + 1) → 20 * m < sumPref58 a m) ∧
      ((∀ j < m, 2 ≤ d j ∧ 19 ∣ x j + 1) → 30 * m < sumPref58 a m) := by
    intro m x a d hm hC
    exact ⟨fun h => (prime_order_slope_of_check_58 hm hC h hc.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.2.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.2.2.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.2.2.2.2.1).2,
      fun h => (prime_order_slope_of_check_58 hm hC h hc.2.2.2.2.2.2.2).2⟩
  refine ⟨hallm, ?_, hsh⟩
  intro x a d hC
  have hd2 := one_circuit_d_ge_two_58 (by omega : 3 ≤ 3) hC
  have hsum : sumPref58 a 1 = a 0 := by simp [sumPref58]
  have hm := hallm le_rfl hC
  have lift1 : ∀ {M : ℕ}, M ∣ x 0 + 1 → ∀ j < 1, 2 ≤ d j ∧ M ∣ x j + 1 := by
    intro M hM j hj
    have hj0 : j = 0 := by omega
    subst hj0; exact ⟨hd2, hM⟩
  refine ⟨fun h => by have := hm.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.2.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.2.2.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.2.2.2.2.1 (lift1 h); rw [hsum] at this; omega,
    fun h => by have := hm.2.2.2.2.2.2.2 (lift1 h); rw [hsum] at this; omega⟩

/-! ## §4. Exact `2`-Adic Coupled Valley-Peak Valuation Laws (`[MP2B]`: `3x + 1`, `3x - 1`, & All-Odd-`q`) -/

private theorem wave_peak_to_circuit_plus_58 {q c m : ℕ} {x y a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hP : HetWavePeakPlus58 q c m x y a d) :
    HetWaveCircuitPlus58 q c m x a d := by
  rcases hP with ⟨hB, hAsc, hDesc, hDiv⟩
  refine ⟨fun j hj => by rcases hB j hj with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩,
    ?_, hDiv⟩
  intro j hj
  rcases hB j hj with ⟨ha, _, _, _, _, _⟩
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_58 (by omega) (a j)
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

/-- **Public Theorem 6 (`[MP2B]` Exact `2`-Adic Coupled Valley-Peak Valuation Laws for `3x + 1`,
`3x - 1` Dual, & Universal All-Odd-`q` Peak Law)**:
1. **Universal All-Odd-`q`, All-Odd-`c` Peak Exact `v_2 = 1` Law**:
   In ANY `HetWavePeakPlus58 q c m x y a d` (`q ≥ 3` odd, `c ≥ 1` odd, `m ≥ 1`), at every wave
   `j < m` with `2 ≤ d j`, `(q - 2) * y j + c = 2 * q ^ (a j - 1) * t j` with `t j % 2 = 1`,
   forcing **`((q - 2) * y j + c) % 4 = 2`** (exact `v_2 = 1`; for `3x + 1`: `y j % 4 = 1` ALWAYS!);
2. **Exact `3x + 1` Valley-Peak `2`-Adic Dichotomy (`2 ^ d * x' = 3 * y + 1`, `x'` odd, `2 ≤ d`)**:
   - **`3 ≤ d ⇒ y % 8 = 5`** (`4 ∣ y - 1 ∧ ¬ (8 ∣ y - 1)`, exact `v_2(y - 1) = 2`!),
   - **`d = 2 ⇒ ∀ e, 2 ^ (e + 2) ∣ y - 1 ↔ 2 ^ e ∣ x' - 1`** (`v_2(y - 1) = v_2(x' - 1) + 2`!),
     forcing **`y % 16 = 9`** whenever `4 ∣ x' + 1` (i.e. `a' ≥ 2`) AND **`16 ∣ y - 1`** whenever `x' % 4 = 1`;
3. **Dual `3x - 1` Valley-Peak `2`-Adic Dichotomy (`2 ^ d * x' = 3 * y - 1`, `x'` odd, `2 ≤ d`)**:
   - **`3 ≤ d ⇒ y % 8 = 3`** (`4 ∣ y + 1 ∧ ¬ (8 ∣ y + 1)`, exact `v_2(y + 1) = 2`!),
   - **`d = 2 ⇒ ∀ e, 2 ^ (e + 2) ∣ y + 1 ↔ 2 ^ e ∣ x' + 1`** (`v_2(y + 1) = v_2(x' + 1) + 2`!)! -/
theorem universal_two_adic_coupled_valley_peak_valuation_law :
    (∀ {q c m : ℕ} {x y a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWavePeakPlus58 q c m x y a d →
      ∀ j < m, 2 ≤ d j →
        (q - 2) * y j + c = 2 * q ^ (a j - 1) * (((q - 2) * x j + c) / 2 ^ a j) ∧
        ((q - 2) * y j + c) % 4 = 2) ∧
    (∀ {d x' y : ℕ}, 1 ≤ y → 1 ≤ x' → x' % 2 = 1 → 2 ≤ d → 2 ^ d * x' = 3 * y + 1 →
      (3 ≤ d → y % 8 = 5 ∧ 4 ∣ y - 1 ∧ ¬ (8 ∣ y - 1)) ∧
      (d = 2 →
        (∀ e, 2 ^ (e + 2) ∣ y - 1 ↔ 2 ^ e ∣ x' - 1) ∧
        (4 ∣ x' + 1 → y % 16 = 9 ∧ 8 ∣ y - 1 ∧ ¬ (16 ∣ y - 1)) ∧
        (x' % 4 = 1 → 16 ∣ y - 1))) ∧
    (∀ {d x' y : ℕ}, 1 ≤ y → 1 ≤ x' → x' % 2 = 1 → 2 ≤ d → 2 ^ d * x' = 3 * y - 1 →
      (3 ≤ d → y % 8 = 3 ∧ 4 ∣ y + 1 ∧ ¬ (8 ∣ y + 1)) ∧
      (d = 2 → ∀ e, 2 ^ (e + 2) ∣ y + 1 ↔ 2 ^ e ∣ x' + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Universal all-odd-q peak exact v_2 = 1 law
    intro q c m x y a d hq hqodd hcodd hm hP j hj hd2
    have hC := wave_peak_to_circuit_plus_58 hq hP
    have hha : 1 ≤ a j := (hC.1 j hj).1
    have hdiv := Nat.mul_div_cancel' (hC.2.2 j hj)
    set tj := ((q - 2) * x j + c) / 2 ^ a j
    have h2s : 2 ^ a j = 2 ^ (a j - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hha]
    have hAsc := hP.2.1 j hj
    rw [← hdiv, h2s] at hAsc
    have hAsc' : 2 ^ (a j - 1) * ((q - 2) * y j + c) =
        2 ^ (a j - 1) * (2 * q ^ (a j - 1) * tj) := by
      calc 2 ^ (a j - 1) * ((q - 2) * y j + c)
          = q ^ (a j - 1) * (2 ^ (a j - 1) * 2 * tj) := hAsc
        _ = 2 ^ (a j - 1) * (2 * q ^ (a j - 1) * tj) := by ring
    have hpeak_eq : (q - 2) * y j + c = 2 * q ^ (a j - 1) * tj :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hAsc'
    -- Prove tj % 2 = 1 directly from the 1-line conservation law!
    have hcons := one_line_conservation_plus_58 hq hC hj
    have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    have hdiv' := Nat.mul_div_cancel' (hC.2.2 _ hj')
    set tj' := ((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)
    have ha' : 1 ≤ a ((j + 1) % m) := (hC.1 _ hj').1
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
      rw [Nat.mul_mod, two_pow_mod_two_58 (by omega)]; simp
    have h2d_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_58 (by omega)
    have h2d_ge2 : 2 ≤ 2 ^ (d j - 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hterm_odd : ((2 ^ (d j - 1) - 1) * c) % 2 = 1 := by
      rw [Nat.mul_mod, show (2 ^ (d j - 1) - 1) % 2 = 1 by omega, hcodd]
    have hqa_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_58 hqodd (a j)
    have hR0 : (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by rw [← hauto]; exact hLeven
    have hqtm : (q ^ a j * tj) % 2 = tj % 2 := by rw [Nat.mul_mod, hqa_odd]; simp
    have htodd : tj % 2 = 1 := by rw [Nat.add_mod, hqtm, hterm_odd] at hR0; omega
    have hprod_odd : (q ^ (a j - 1) * tj) % 2 = 1 := by
      rw [Nat.mul_mod, pow_odd_mod_two_58 hqodd (a j - 1), htodd]
    refine ⟨hpeak_eq, ?_⟩
    rw [hpeak_eq, mul_assoc]
    omega
  · -- Exact 3x + 1 valley-peak 2-adic dichotomy
    intro d x' y hy hx' hx'odd hd2 hstep
    refine ⟨?_, ?_⟩
    · intro hd3
      have h8dvd : 8 ∣ 2 ^ d * x' := by
        have h8p : 8 ∣ 2 ^ d := ⟨2 ^ (d - 3), by
          rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hd3]⟩
        exact Nat.dvd_trans h8p (Nat.dvd_mul_right _ _)
      obtain ⟨w, hw⟩ := h8dvd
      have h3y : 3 * y + 1 = 8 * w := by omega
      have hy8 : y % 8 = 5 := by omega
      exact ⟨hy8, ⟨(y - 1) / 4, by omega⟩, fun ⟨u, hu⟩ => by omega⟩
    · intro hd_eq
      subst hd_eq
      simp only [show (2 : ℕ) ^ 2 = 4 by decide] at hstep
      have h34 : 3 * (y - 1) = 4 * (x' - 1) := by omega
      have hiff : ∀ e, 2 ^ (e + 2) ∣ y - 1 ↔ 2 ^ e ∣ x' - 1 := by
        intro e
        have hcop : Nat.Coprime (2 ^ (e + 2)) 3 :=
          (coprime_odd_two_pow_58 (by decide : 3 % 2 = 1) (e + 2)).symm
        constructor
        · intro hy_dvd
          have hmul : 2 ^ (e + 2) ∣ 4 * (x' - 1) := by
            rw [← h34]; exact Nat.dvd_trans hy_dvd (Nat.dvd_mul_left _ _)
          obtain ⟨u, hu⟩ := hmul
          rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide] at hu
          have hcancel : x' - 1 = 2 ^ e * u :=
            Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) (by linarith)
          exact ⟨u, hcancel⟩
        · intro ⟨u, hu⟩
          have hmul : 2 ^ (e + 2) ∣ 3 * (y - 1) := by
            rw [h34, hu, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
            exact ⟨u, by ring⟩
          exact hcop.dvd_of_dvd_mul_left hmul
      refine ⟨hiff, ?_, ?_⟩
      · intro h4x
        have h1 : 2 ^ 1 ∣ x' - 1 := ⟨(x' - 1) / 2, by omega⟩
        have hnot2 : ¬ (2 ^ 2 ∣ x' - 1) := by
          intro ⟨u, hu⟩; obtain ⟨v, hv⟩ := h4x; omega
        have h8 : 8 ∣ y - 1 := (hiff 1).mpr h1
        have hnot16 : ¬ (16 ∣ y - 1) := fun h => hnot2 ((hiff 2).mp h)
        have hy16 : y % 16 = 9 := by
          obtain ⟨u, hu⟩ := h8
          have huodd : u % 2 = 1 := by
            by_contra hev
            exact hnot16 ⟨u / 2, by omega⟩
          omega
        exact ⟨hy16, h8, hnot16⟩
      · intro hx4
        exact (hiff 2).mpr ⟨(x' - 1) / 4, by omega⟩
  · -- Dual 3x - 1 valley-peak 2-adic dichotomy
    intro d x' y hy hx' hx'odd hd2 hstep
    refine ⟨?_, ?_⟩
    · intro hd3
      have h8dvd : 8 ∣ 2 ^ d * x' := by
        have h8p : 8 ∣ 2 ^ d := ⟨2 ^ (d - 3), by
          rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hd3]⟩
        exact Nat.dvd_trans h8p (Nat.dvd_mul_right _ _)
      obtain ⟨w, hw⟩ := h8dvd
      have h3y : 3 * y - 1 = 8 * w := by omega
      have hy8 : y % 8 = 3 := by omega
      exact ⟨hy8, ⟨(y + 1) / 4, by omega⟩, fun ⟨u, hu⟩ => by omega⟩
    · intro hd_eq
      subst hd_eq
      simp only [show (2 : ℕ) ^ 2 = 4 by decide] at hstep
      have h34 : 3 * (y + 1) = 4 * (x' + 1) := by omega
      intro e
      have hcop : Nat.Coprime (2 ^ (e + 2)) 3 :=
        (coprime_odd_two_pow_58 (by decide : 3 % 2 = 1) (e + 2)).symm
      constructor
      · intro hy_dvd
        have hmul : 2 ^ (e + 2) ∣ 4 * (x' + 1) := by
          rw [← h34]; exact Nat.dvd_trans hy_dvd (Nat.dvd_mul_left _ _)
        obtain ⟨u, hu⟩ := hmul
        rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide] at hu
        have hcancel : x' + 1 = 2 ^ e * u :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) (by linarith)
        exact ⟨u, hcancel⟩
      · intro ⟨u, hu⟩
        have hmul : 2 ^ (e + 2) ∣ 3 * (y + 1) := by
          rw [h34, hu, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
          exact ⟨u, by ring⟩
        exact hcop.dvd_of_dvd_mul_left hmul

/-! ## §5. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 7 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Verifies `[MO2B]`, `[MP2A]`, and `[MP2B]` literally across ALL four mandatory falsification axes:
1. `3x + 1 {1}` (`a = 1, d = 2, y = 1 ≡ 1 mod 16`, `D * (x + 1) = 2 == 2 * (2^1 - 1)`);
2. ALL THREE genuine positive `5x + 1` cycles:
   - `{1, 3}` (`[MO2B]` literal `100 == 100`, `[MP2A]` `D = 7 ∣ 2^3 - 1 = 7`, peak `y = 3`),
   - `{13, 33, 83}` (`[MO2B]` literal `5000 == 5000`, `[MP2A]` `3 * 40 = 8 * 15`, peak `y = 83`),
   - `{17, 43, 27}` (exact conservation on BOTH waves, peaks `y = 43, 27`);
3. BOTH genuine positive `3x - 1` cycles:
   - `{5, 7}` (`[MO2B]` Minus conservation, `[MP2B]` `d = 2, y = 7 ≡ 7 mod 16`, `v_2(8) = 3 = v_2(6) + 2`),
   - `{17..91}` (`[MP2B]` wave 0 `d = 2, y = 55 ≡ 7 mod 16`; wave 1 `d = 4 ≥ 3, y = 91 ≡ 3 mod 8`!);
4. Affine `3x + 5 {23, 37, 29}` (exact conservation on BOTH waves, `y = 37, 29`) &
   `ℤ_{(2)} {5/7, 11/7}` (`[MO2B]` cleared-denominator literal `108 == 108` over `7`, `D = 7 ∣ 2^2 - 1` FAILS `¬ (7 ∣ 3)`!)! -/
theorem wave58_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}
    (2 ^ 2 * (1 + 1) = 3 ^ 1 * (1 + 1) + 2 ^ 1 * (2 ^ 1 - 1) ∧
     (2 ^ 2 - 3 ^ 1) * (1 + 1) = 2 ^ 1 * (2 ^ 1 - 1) ∧
     1 % 16 = 1) ∧
    -- (2a) 5x + 1 {1, 3}: [MO2B] literal 100 == 100 & [MP2A] D = 7 | 7
    (4 * (8 * (3 * 1 + 1) - (8 - 1)) = 100 ∧ 25 * (3 * 1 + 1) = 100 ∧
     (2 ^ 5 - 5 ^ 2) * (3 * 1 + 1) = 2 ^ 2 * (2 ^ 3 - 1) ∧
     (3 * 3 + 1) % 4 = 2) ∧
    -- (2b) 5x + 1 {13, 33, 83}: [MO2B] literal 5000 == 5000 & [MP2A] 3 * 40 = 8 * 15
    (8 * (16 * (3 * 13 + 1) - (16 - 1)) = 5000 ∧ 125 * (3 * 13 + 1) = 5000 ∧
     (2 ^ 7 - 5 ^ 3) * (3 * 13 + 1) = 2 ^ 3 * (2 ^ 4 - 1) ∧
     (3 * 83 + 1) % 4 = 2) ∧
    -- (2c) 5x + 1 {17, 43, 27}: both waves exact conservation + peak v_2 = 1
    (2 ^ 4 * (3 * 27 + 1) = 5 ^ 2 * (3 * 17 + 1) + 2 ^ 2 * (2 ^ 2 - 1) ∧
     2 ^ 3 * (3 * 17 + 1) = 5 ^ 1 * (3 * 27 + 1) + 2 ^ 1 * (2 ^ 2 - 1) ∧
     (3 * 43 + 1) % 4 = 2 ∧ (3 * 27 + 1) % 4 = 2) ∧
    -- (3a) 3x - 1 {5, 7}: Minus conservation + dual [MP2B] d = 2, y = 7
    (2 ^ 3 * (5 - 1) + 2 ^ 2 * (2 ^ 1 - 1) = 3 ^ 2 * (5 - 1) ∧
     4 * 5 = 3 * 7 - 1 ∧ 8 ∣ 7 + 1 ∧ ¬ (16 ∣ 7 + 1)) ∧
    -- (3b) 3x - 1 {17..91}: Minus conservation + dual [MP2B] y = 55 (d=2), y = 91 ≡ 3 mod 8 (d=4)!
    (2 ^ 5 * (41 - 1) + 2 ^ 4 * (2 ^ 1 - 1) = 3 ^ 4 * (17 - 1) ∧
     2 ^ 6 * (17 - 1) + 2 ^ 3 * (2 ^ 3 - 1) = 3 ^ 3 * (41 - 1) ∧
     4 * 41 = 3 * 55 - 1 ∧ 55 % 16 = 7 ∧
     16 * 17 = 3 * 91 - 1 ∧ 91 % 8 = 3) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29}: both waves exact conservation + peak v_2 = 1
    (2 ^ 3 * (29 + 5) = 3 ^ 2 * (23 + 5) + 2 ^ 2 * (2 ^ 1 - 1) * 5 ∧
     2 ^ 2 * (23 + 5) = 3 ^ 1 * (29 + 5) + 2 ^ 1 * (2 ^ 1 - 1) * 5 ∧
     (37 + 5) % 4 = 2 ∧ (29 + 5) % 4 = 2) ∧
    -- (4b) Z_(2) {5/7, 11/7}: [MO2B] literal 108 == 108 over 7, D = 7 ∤ 3 (non-integer obstruction!)
    (4 * (4 * (5 + 7) - 7 * (4 - 1)) = 108 ∧ 9 * (5 + 7) = 108 ∧
     ¬ ((2 ^ 4 - 3 ^ 2) ∣ (2 ^ 2 - 1))) := by
  decide

end UniversalZeroAscentFloorQAdicValuationAllPrimeTowersAndTwoAdicPeakLaw

end
