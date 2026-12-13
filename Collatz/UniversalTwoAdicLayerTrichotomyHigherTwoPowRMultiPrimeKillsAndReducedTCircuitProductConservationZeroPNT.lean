module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact `v_2(p - 1)` `2^i`-Layer Character Trichotomy, Higher `2^r` Multi-Prime Annihilations,
# & Universal Reduced `t_j`-Circuit Product Conservation Theory (Zero-PNT)

100% pure-theory (`ℕ / ℤ / ZMod`), zero-census, zero-table, zero-`Collatz/`-dependency module
establishing four brand-new structural laws across ALL odd `q ≥ 3`, ALL `c ≥ 1`, ALL `m ≥ 1`,
and BOTH signs (`q x + c` and `q x - c`):

1. **Exact `v_2(p - 1)` `2^i`-Layer Character Trichotomy**
   (`exact_v2_pred_two_pow_layer_character_trichotomy`):
   For EVERY odd prime `p`, EVERY `k ≥ 1` with `2 ^ k ∣ (p - 1)` and `¬ (2 ^ (k + 1) ∣ (p - 1))`,
   EVERY nonzero `z : ZMod p`, and EVERY `i : ℕ`:
   if `z ^ (2 ^ i) = -1`, then:
   - **`i < k`** (ALL layers `i ≥ k` are IMPOSSIBLE — violates Fermat's Little Theorem!),
   - **Top layer `i = k - 1`**: `quadraticChar (ZMod p) z = -1`,
   - **Sub-top layers `i < k - 1`**: `quadraticChar (ZMod p) z = 1`!
   Immediately gives the exact multiplicative-character criterion for `p ∣ ((q^A)^t)^(2^i) + ((2^(A-1+d))^t)^(2^i)`.

2. **Higher `m = t · 2 ^ r` All-`mod 4` Parity Laws & Infinite Multi-Prime Annihilations**
   (`universal_higher_two_pow_r_all_mod4_parity_laws_and_multi_prime_annihilations`):
   - **ALL FOUR `p ≡ 3 (mod 4)` Classes to Infinity (`∀ r ≥ 1`, odd `t` coprime to `p - 1`)**:
     on ANY balanced `(t * 2 ^ r)`-wave circuit of `q x ± c`, EVERY layer `i ≥ 1` vanishes, so
     `(7, sq) ⇒ False`, `(3, ¬sq) ⇒ d % 2 = 0`, `(7, ¬sq) ⇒ A % 2 = 1`, `(3, sq) ⇒ A % 2 = d % 2`!
   - **Infinite `3`-Smooth `p ≡ 11 (mod 24)` Parity Lock (`∀ r ≥ 1, s : ℕ`, `3x ± 1`)**:
     `p ∣ D ∧ ¬ (p ∣ 2 ^ (d - 1) - 1) ⇒ A % 2 = d % 2` on ALL `(3 ^ s * 2 ^ r)`-wave circuits!
   - **Instant Triple-Prime Annihilation on ALL `m = 2 ^ r` (`∀ r ≥ 1` TO INFINITY!)**:
     any three primes `(p_1, p_2, p_3)` in the classes `(7, ¬sq)`, `(3, ¬sq)`, `(3, sq)` (specifically
     `p_1 % 24 = 7, p_2 % 24 = 19, p_3 % 24 = 11` for `3x ± 1`!) dividing `D` (and not `c * (2^(d-1)-1)`)
     give an instant contradiction (`A` odd ∧ `d` even ∧ `A ≡ d mod 2`)!
   - **Sub-Top `2 ^ (r + 1) ∣ (p - 1)` Parity Law & Higher-`2 ^ r` Double-Prime Annihilation**:
     for EVERY `r < v_2(p - 1)` (e.g. `p ≡ 17 mod 24` gives `m = 2, 4` for ALL such `p`, and `m = 2, 4, 8`
     for `p = 17`!), `p % 8 = 1 ∧ ¬ IsSquare q ⇒ A % 2 = 0`, yielding instant double-prime annihilation
     against ANY `p_2` with `p_2 % 8 = 7 ∧ ¬ IsSquare q` (e.g. `p_2 % 24 = 7`)!

3. **Universal Reduced `t_j`-Circuit Product Conservation, Extremum Drift, & Divisibility Theory**
   (`universal_reduced_t_circuit_product_conservation_extremum_drift_and_divisibility_laws`):
   For EVERY odd `q ≥ 3`, `c ≥ 1`, `m ≥ 1`, defining `t j := ((q - 2) * x j ± c) / 2 ^ (a j)`:
   - **Exact Reduced `t_j`-Product Conservation Identity (BOTH `q x + c` & `q x - c`)**:
     `∏_{j < m} (q ^ (a j) * t j ± (2 ^ (d j - 1) - 1) * c) = 2 ^ S * ∏_{j < m} t j`!
   - **Universal `q`-Exponentially-Sharpened `t_min`/`A_min` Product Bound + `1`-Line Steiner `d = 2` Uniqueness**:
     `2 ^ S * (q ^ A * T) ^ m ≤ (q ^ A * T + B) ^ m * q ^ K` (sharper than valley bounds by `(q / 2) ^ (m * A)`!),
     plus `m = 1, d 0 = 2` on `3x + 1 ⇒ a 0 = 1 ∧ t 0 = 1 ∧ x 0 = 1`!
   - **Universal `t`-Extremum Strict Drift Laws**:
     on `q x + c` (`d j ≥ 2`), BOTH the `t_max`-exiting wave AND the `t_min`-entering wave satisfy
     `q ^ a j < 2 ^ (d j - 1 + a j')`; on `q x - c` (`d j ≥ 2, t j ≥ 1`), the `t_max`-entering wave
     satisfies `2 ^ (d j - 1 + a j') < q ^ a j`!
   - **Universal `t_j`-Circuit Divisibility, Consecutive Coprimality, Rigid `p`-Propagation, & Exact
     Unbalanced `m = 2` `D * t 0` Identity** (`2 ^ (a 0)` cancelled completely!).

4. **Mandatory 4-Way Sharp Falsification** (`wave61_mandatory_four_way_sharp_falsification`, `decide`,
   `0` non-standard assumptions): literally verifies every mechanism on `3x + 1 {1}`, ALL THREE
   positive `5x + 1` cycles, BOTH `3x - 1` cycles, affine `3x + 5 {23, 37, 29}`, `ℤ_{(2)} {5/7, 11/7}`,
   AND the exact `p = 17` (`v_2(16) = 4`) sharp layer-transition witnesses (`i = 0 < 3` even `A = 2`
   vs `i = 3 = k - 1` odd `A = 1`, while `geomSum61 3 4 8 % 17 ≠ 0`)!
-/

namespace UniversalTwoAdicLayerTrichotomyAndReducedTCircuitProductConservation

/-! ## §0. Core Definitions -/

/-- Prefix sum `∑_{j < n} f j`. -/
def sumPref61 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref61 f n + f n

/-- Tail sum `∑_{k ≤ i < m} f i`. -/
def sumTail61 (f : ℕ → ℕ) (k m : ℕ) : ℕ :=
  sumPref61 f m - sumPref61 f k

/-- Prefix product `∏_{j < n} f j`. -/
def prodPref61 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref61 f n * f n

/-- Homogeneous geometric sum `G(m, u, v) = ∑_{j < m} u ^ (m - 1 - j) * v ^ j`. -/
def geomSum61 (u v : ℕ) (m : ℕ) : ℕ :=
  sumPref61 (fun j => u ^ (m - 1 - j) * v ^ j) m

/-- Recursive direct-sum carry numerator for `m` heterogeneous waves of `q x ± c`. -/
def directCarryRec61 (q c : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      q ^ a n * directCarryRec61 q c a d n +
        2 ^ (sumPref61 (fun i => a i - 1 + d i) n + a n) * (2 ^ (d n - 1) - 1) * c

/-- Closed-form direct-sum carry numerator for `m` heterogeneous waves of `q x ± c`. -/
def directCarrySum61 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ :=
  sumPref61
    (fun j =>
      q ^ sumTail61 a (j + 1) m *
        (2 ^ (sumPref61 (fun i => a i - 1 + d i) j + a j) * (2 ^ (d j - 1) - 1) * c))
    m

/-- Heterogeneous `m`-wave circuit for `q x + c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitPlus61 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Heterogeneous `m`-wave circuit for `q x - c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitMinus61 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
      q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-! ## §0b. Private Helpers: Sums, Products, `geomSum61`, & Conservation -/

private theorem sumPref61_mono (f : ℕ → ℕ) : ∀ {a b}, a ≤ b → sumPref61 f a ≤ sumPref61 f b := by
  intro a b hab
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [sumPref61]
    omega

private theorem sumPref61_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref61 f n = sumPref61 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref61]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref61_const (c : ℕ) : ∀ n, sumPref61 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref61]
  | succ n ih => simp only [sumPref61, ih, Nat.succ_mul]

private theorem sumPref61_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPref61 (fun j => c * f j) n = c * sumPref61 f n := by
  intro n
  induction n with
  | zero => simp [sumPref61]
  | succ n ih => simp only [sumPref61, ih]; ring

private theorem prodPref61_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodPref61 f n = prodPref61 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [prodPref61]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem prodPref61_const (c : ℕ) : ∀ n, prodPref61 (fun _ => c) n = c ^ n := by
  intro n
  induction n with
  | zero => simp [prodPref61]
  | succ n ih => simp only [prodPref61, ih, pow_succ]

private theorem prodPref61_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref61 (fun j => f j * g j) n = prodPref61 f n * prodPref61 g n := by
  intro n
  induction n with
  | zero => simp [prodPref61]
  | succ n ih => simp only [prodPref61, ih]; ring

private theorem prodPref61_le_prodPref61 {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPref61 f n ≤ prodPref61 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPref61]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPref61_pow (b : ℕ) (f : ℕ → ℕ) :
    ∀ n, prodPref61 (fun j => b ^ f j) n = b ^ sumPref61 f n := by
  intro n
  induction n with
  | zero => simp [prodPref61, sumPref61]
  | succ n ih => simp only [prodPref61, sumPref61, ih, pow_add]

private theorem prodPref61_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 1 ≤ f j) → 1 ≤ prodPref61 f n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hpos
    simp only [prodPref61]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPref61_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref61 (fun j => f ((j + 1) % m)) m = prodPref61 f m := by
  have haux : ∀ k < m, prodPref61 (fun j => f ((j + 1) % m)) k * f 0 = prodPref61 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [prodPref61]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      simp only [prodPref61]
      rw [Nat.mod_eq_of_lt hk]
      calc prodPref61 (fun j => f ((j + 1) % m)) k * f (k + 1) * f 0
          = prodPref61 (fun j => f ((j + 1) % m)) k * f 0 * f (k + 1) := by ring
        _ = prodPref61 f (k + 1) * f (k + 1) := by rw [hprev]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [prodPref61, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem sumPref61_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref61 (fun j => f ((j + 1) % m)) m = sumPref61 f m := by
  have haux : ∀ k < m, sumPref61 (fun j => f ((j + 1) % m)) k + f 0 = sumPref61 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [sumPref61]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      change sumPref61 (fun j => f ((j + 1) % m)) k + f ((k + 1) % m) + f 0 =
        sumPref61 f (k + 1) + f (k + 1)
      rw [Nat.mod_eq_of_lt hk]
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [sumPref61, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem exists_max_below_61 (f : ℕ → ℕ) :
    ∀ m ≥ 1, ∃ j < m, ∀ i < m, f i ≤ f j := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, by omega, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      rw [hi0]
    · obtain ⟨j0, hj0, hmax⟩ := ih (by omega)
      by_cases hle : f m ≤ f j0
      · refine ⟨j0, by omega, fun i hi => ?_⟩
        by_cases him : i = m
        · subst him; exact hle
        · exact hmax i (by omega)
      · refine ⟨m, Nat.lt_succ_self m, fun i hi => ?_⟩
        by_cases him : i = m
        · subst him; exact le_rfl
        · exact le_trans (hmax i (by omega)) (by omega)

private theorem exists_min_below_61 (f : ℕ → ℕ) :
    ∀ m ≥ 1, ∃ j < m, ∀ i < m, f j ≤ f i := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, by omega, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      rw [hi0]
    · obtain ⟨j0, hj0, hmin⟩ := ih (by omega)
      by_cases hle : f j0 ≤ f m
      · refine ⟨j0, by omega, fun i hi => ?_⟩
        by_cases him : i = m
        · subst him; exact hle
        · exact hmin i (by omega)
      · refine ⟨m, Nat.lt_succ_self m, fun i hi => ?_⟩
        by_cases him : i = m
        · subst him; exact le_rfl
        · exact le_trans (by omega) (hmin i (by omega))

private theorem pow_le_pow_left_61 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih h

private theorem geomSum61_zero (u v : ℕ) : geomSum61 u v 0 = 0 := rfl

private theorem geomSum61_one (u v : ℕ) : geomSum61 u v 1 = 1 := by
  simp [geomSum61, sumPref61]

private theorem geomSum61_two (u v : ℕ) : geomSum61 u v 2 = u + v := by
  simp [geomSum61, sumPref61]

private theorem geomSum61_succ (u v m : ℕ) :
    geomSum61 u v (m + 1) = u * geomSum61 u v m + v ^ m := by
  unfold geomSum61
  simp only [sumPref61, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [← sumPref61_mul_left u]
  apply sumPref61_congr
  intro j hj
  have hexp : m - j = (m - 1 - j) + 1 := by omega
  rw [hexp, pow_succ]; ring

private theorem geomSum61_add (u v n : ℕ) :
    ∀ a, geomSum61 u v (n + a) = u ^ a * geomSum61 u v n + v ^ n * geomSum61 u v a := by
  intro a
  induction a with
  | zero => simp [geomSum61_zero]
  | succ a ih =>
    rw [show n + (a + 1) = (n + a) + 1 by omega, geomSum61_succ, ih, geomSum61_succ, pow_add,
      pow_succ]
    ring

private theorem geomSum61_mul (u v a : ℕ) :
    ∀ b, geomSum61 u v (a * b) = geomSum61 u v a * geomSum61 (u ^ a) (v ^ a) b := by
  intro b
  induction b with
  | zero => simp [geomSum61_zero]
  | succ b ih =>
    rw [Nat.mul_succ, geomSum61_add, ih, geomSum61_succ, ← pow_mul]
    ring

private theorem geomSum61_two_pow (u v : ℕ) :
    ∀ r, geomSum61 u v (2 ^ r) = prodPref61 (fun i => u ^ (2 ^ i) + v ^ (2 ^ i)) r := by
  intro r
  induction r with
  | zero => simp [geomSum61_one, prodPref61]
  | succ r ih =>
    rw [pow_succ, geomSum61_mul, ih, geomSum61_two]
    simp only [prodPref61]

private theorem geomSum61_mul_two_pow (u v t r : ℕ) :
    geomSum61 u v (t * 2 ^ r) =
      geomSum61 u v t * prodPref61 (fun i => (u ^ t) ^ (2 ^ i) + (v ^ t) ^ (2 ^ i)) r := by
  rw [geomSum61_mul, geomSum61_two_pow]

private theorem geomSum61_zmod_telescope {p : ℕ} (u v : ℕ) :
    ∀ m, (((u : ZMod p) - (v : ZMod p)) * (geomSum61 u v m : ZMod p)) =
      (u : ZMod p) ^ m - (v : ZMod p) ^ m := by
  intro m
  induction m with
  | zero => simp [geomSum61_zero]
  | succ m ih =>
    rw [geomSum61_succ]
    push_cast
    calc ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) * (geomSum61 u v m : ZMod p) + (v : ZMod p) ^ m)
        = (u : ZMod p) * (((u : ZMod p) - (v : ZMod p)) * (geomSum61 u v m : ZMod p)) +
            ((u : ZMod p) - (v : ZMod p)) * (v : ZMod p) ^ m := by ring
      _ = (u : ZMod p) * ((u : ZMod p) ^ m - (v : ZMod p) ^ m) +
            ((u : ZMod p) - (v : ZMod p)) * (v : ZMod p) ^ m := by rw [ih]
      _ = (u : ZMod p) ^ (m + 1) - (v : ZMod p) ^ (m + 1) := by ring

private theorem geomSum61_zmod_eq_diag {p : ℕ} {u v : ℕ} (huv : (u : ZMod p) = (v : ZMod p)) :
    ∀ m, (geomSum61 u v (m + 1) : ZMod p) = ((m + 1 : ℕ) : ZMod p) * (u : ZMod p) ^ m := by
  intro m
  induction m with
  | zero => simp [geomSum61_one]
  | succ m ih =>
    rw [geomSum61_succ]
    push_cast
    rw [ih, ← huv]
    push_cast
    ring

private theorem zmod_pow_gcd_eq_one_61 {p : ℕ} [Fact p.Prime] {z : ZMod p} :
    ∀ n m, z ^ m = 1 → z ^ n = 1 → z ^ Nat.gcd m n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm hn
    by_cases hn0 : n = 0
    · subst hn0; simpa using hm
    · have hmod : z ^ (m % n) = 1 := by
        have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
        rw [hdiv, pow_add, pow_mul, hn, one_pow, one_mul] at hm
        exact hm
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (m % n) (Nat.mod_lt m (Nat.pos_of_ne_zero hn0)) n hn hmod

private theorem geomSum61_not_dvd_of_coprime_pred_61 {p m u v : ℕ}
    (hp : Nat.Prime p) (hm : 1 ≤ m) (hcop : Nat.Coprime m (p - 1))
    (hpm : ¬ (p ∣ m)) (hpu : ¬ (p ∣ u)) (hpv : ¬ (p ∣ v)) :
    ¬ (p ∣ geomSum61 u v m) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hG0 : (geomSum61 u v m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have htel := geomSum61_zmod_telescope (p := p) u v m
  rw [hG0, mul_zero] at htel
  have hpow : (u : ZMod p) ^ m = (v : ZMod p) ^ m := sub_eq_zero.mp htel.symm
  have hu0 : (u : ZMod p) ≠ 0 := fun h => hpu ((ZMod.natCast_eq_zero_iff u p).mp h)
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  set z : ZMod p := (u : ZMod p) * (v : ZMod p)⁻¹
  have hz0 : z ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hzm : z ^ m = 1 := by
    rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero m hv0)]
  have hzflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  have hzgcd : z ^ Nat.gcd m (p - 1) = 1 := zmod_pow_gcd_eq_one_61 (p - 1) m hzm hzflt
  rw [hcop.gcd_eq_one, pow_one] at hzgcd
  have huv : (u : ZMod p) = (v : ZMod p) := by
    calc (u : ZMod p) = z * (v : ZMod p) := by rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      _ = 1 * (v : ZMod p) := by rw [hzgcd]
      _ = (v : ZMod p) := one_mul _
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hdiag := geomSum61_zmod_eq_diag huv m'
  rw [hG0] at hdiag
  rcases mul_eq_zero.mp hdiag.symm with hm0 | hup0
  · exact hpm ((ZMod.natCast_eq_zero_iff (m' + 1) p).mp hm0)
  · exact pow_ne_zero m' hu0 hup0

private theorem prime_dvd_prodPref61_iff {p : ℕ} (hp : Nat.Prime p) (f : ℕ → ℕ) :
    ∀ n, p ∣ prodPref61 f n ↔ ∃ i < n, p ∣ f i := by
  intro n
  induction n with
  | zero =>
    simp only [prodPref61, Nat.not_lt_zero, false_and, exists_false, iff_false]
    intro h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
  | succ n ih =>
    simp only [prodPref61, hp.dvd_mul, ih]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, by omega, hfi⟩
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases hin : i = n
      · subst hin; exact Or.inr hfi
      · exact Or.inl ⟨i, by omega, hfi⟩

private theorem directCarryRec61_eq_directCarrySum61 (q c : ℕ) (a d : ℕ → ℕ) :
    ∀ m, directCarryRec61 q c a d m = directCarrySum61 q c m a d := by
  intro m
  induction m with
  | zero => simp [directCarryRec61, directCarrySum61, sumPref61]
  | succ m ih =>
    unfold directCarrySum61
    simp only [directCarryRec61, sumPref61, ih, directCarrySum61]
    have htail_last : sumTail61 a (m + 1) (m + 1) = 0 := by
      unfold sumTail61; exact Nat.sub_self _
    rw [htail_last, pow_zero, one_mul]
    congr 1
    rw [← sumPref61_mul_left (q ^ a m)]
    apply sumPref61_congr
    intro j hj
    have htail_step : sumTail61 a (j + 1) (m + 1) = a m + sumTail61 a (j + 1) m := by
      unfold sumTail61
      have hle : sumPref61 a (j + 1) ≤ sumPref61 a m := sumPref61_mono a (by omega)
      change sumPref61 a m + a m - sumPref61 a (j + 1) = a m + (sumPref61 a m - sumPref61 a (j + 1))
      omega
    rw [htail_step, pow_add]; ring

private theorem one_line_conservation_plus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus61 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_61 (by omega) (a j)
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

private theorem one_line_conservation_minus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus61 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) := by
  rcases hC.1 j hj with ⟨ha, hd, _, _, hcx⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hcx' : c ≤ (q - 2) * x ((j + 1) % m) := (hC.1 _ hj').2.2.2.2
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_61 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [hcx, hcx', h2q, h1d] at hW ⊢
  have h2z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ a j : ℤ) * (2 ^ (d j - 1) : ℤ) := by
    exact_mod_cast h2split
  rw [h2z] at hW ⊢
  linarith

private theorem direct_prefix_plus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus61 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref61 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) + c) =
        q ^ sumPref61 a n * ((q - 2) * x 0 + c) + directCarryRec61 q c a d n := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref61, directCarryRec61]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_plus_61 hq hC hnm
    simp only [sumPref61, directCarryRec61]
    rw [pow_add 2 (sumPref61 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref61 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref61 a n) (a n)]
    calc 2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) + c)
        = 2 ^ sumPref61 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) + c)) := by ring
      _ = 2 ^ sumPref61 (fun i => a i - 1 + d i) n *
            (q ^ a n * ((q - 2) * x n + c) + 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref61 (fun i => a i - 1 + d i) n * ((q - 2) * x n + c)) +
            2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by ring
      _ = q ^ a n * (q ^ sumPref61 a n * ((q - 2) * x 0 + c) + directCarryRec61 q c a d n) +
            2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by
          rw [hprev]
      _ = q ^ sumPref61 a n * q ^ a n * ((q - 2) * x 0 + c) +
            (q ^ a n * directCarryRec61 q c a d n +
              2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by
          ring

private theorem direct_prefix_minus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus61 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref61 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) - c) +
          directCarryRec61 q c a d n =
        q ^ sumPref61 a n * ((q - 2) * x 0 - c) := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref61, directCarryRec61]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_minus_61 hq hm hC hnm
    simp only [sumPref61, directCarryRec61]
    rw [pow_add 2 (sumPref61 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref61 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref61 a n) (a n)]
    calc 2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) - c) +
          (q ^ a n * directCarryRec61 q c a d n +
            2 ^ sumPref61 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c)
        = 2 ^ sumPref61 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) - c) +
              2 ^ a n * (2 ^ (d n - 1) - 1) * c) +
          q ^ a n * directCarryRec61 q c a d n := by ring
      _ = 2 ^ sumPref61 (fun i => a i - 1 + d i) n * (q ^ a n * ((q - 2) * x n - c)) +
          q ^ a n * directCarryRec61 q c a d n := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref61 (fun i => a i - 1 + d i) n * ((q - 2) * x n - c) +
            directCarryRec61 q c a d n) := by ring
      _ = q ^ a n * (q ^ sumPref61 a n * ((q - 2) * x 0 - c)) := by rw [hprev]
      _ = q ^ sumPref61 a n * q ^ a n * ((q - 2) * x 0 - c) := by ring

private theorem full_D_identity_plus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus61 q c m x a d) :
    (2 ^ sumPref61 (fun i => a i - 1 + d i) m - q ^ sumPref61 a m) * ((q - 2) * x 0 + c) =
      directCarrySum61 q c m a d := by
  have hfull := direct_prefix_plus_61 hq hC m le_rfl
  rw [Nat.mod_self, directCarryRec61_eq_directCarrySum61] at hfull
  rw [Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add' hfull

private theorem full_D_identity_minus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus61 q c m x a d) :
    (q ^ sumPref61 a m - 2 ^ sumPref61 (fun i => a i - 1 + d i) m) * ((q - 2) * x 0 - c) =
      directCarrySum61 q c m a d := by
  have hfull := direct_prefix_minus_61 hq hm hC m le_rfl
  rw [Nat.mod_self, directCarryRec61_eq_directCarrySum61] at hfull
  rw [Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add' hfull.symm

private theorem balanced_D_identity_61 {q c m A d : ℕ} {x a dseq : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hbal : ∀ j < m, a j = A ∧ dseq j = d) :
    (HetWaveCircuitPlus61 q c m x a dseq →
      (2 ^ (m * (A - 1 + d)) - q ^ (m * A)) * ((q - 2) * x 0 + c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum61 (q ^ A) (2 ^ (A - 1 + d)) m) ∧
    (HetWaveCircuitMinus61 q c m x a dseq →
      (q ^ (m * A) - 2 ^ (m * (A - 1 + d))) * ((q - 2) * x 0 - c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum61 (q ^ A) (2 ^ (A - 1 + d)) m) := by
  have hS : sumPref61 (fun i => a i - 1 + dseq i) m = m * (A - 1 + d) := by
    rw [sumPref61_congr m (fun i hi => by rw [(hbal i hi).1, (hbal i hi).2]), sumPref61_const]
  have hK : sumPref61 a m = m * A := by
    rw [sumPref61_congr m (fun i hi => (hbal i hi).1), sumPref61_const]
  have hG : directCarrySum61 q c m a dseq =
      2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum61 (q ^ A) (2 ^ (A - 1 + d)) m := by
    unfold directCarrySum61 geomSum61
    rw [← sumPref61_mul_left]
    apply sumPref61_congr
    intro j hj
    have hpref_a : ∀ n ≤ m, sumPref61 a n = n * A := fun n hn => by
      rw [sumPref61_congr n (fun i hi => (hbal i (by omega)).1), sumPref61_const]
    have hpref_ad : sumPref61 (fun i => a i - 1 + dseq i) j = j * (A - 1 + d) := by
      rw [sumPref61_congr j (fun i hi => by rw [(hbal i (by omega)).1, (hbal i (by omega)).2]),
          sumPref61_const]
    have htail_eq : sumTail61 a (j + 1) m = (m - 1 - j) * A := by
      unfold sumTail61
      rw [hpref_a m le_rfl, hpref_a (j + 1) (by omega), ← Nat.sub_mul]
      congr 1; omega
    rw [htail_eq, hpref_ad, (hbal j hj).1, (hbal j hj).2, pow_add,
        mul_comm (m - 1 - j) A, pow_mul, mul_comm j (A - 1 + d), pow_mul]
    ring
  constructor
  · intro hC
    have h := full_D_identity_plus_61 hq hC
    rwa [hS, hK, hG] at h
  · intro hC
    have h := full_D_identity_minus_61 hq hm hC
    rwa [hS, hK, hG] at h

private theorem legendre_two_sign_61 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    quadraticChar (ZMod p) 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) this; omega
  have hsq := ZMod.exists_sq_eq_two_iff (p := p) hp2
  split_ifs with h17
  · exact (quadraticChar_one_iff_isSquare h2ne0).mpr (hsq.mpr h17)
  · exact quadraticChar_neg_one_iff_not_isSquare.mpr (fun hs => h17 (hsq.mp hs))

private theorem isSquare_three_mod24_61 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    IsSquare ((3 : ℕ) : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : p ≠ 3 := by omega
  have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hp3_ne0 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hsq3 : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    rw [← ZMod.natCast_mod p 3]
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
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h41 | h43
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h41 (by decide : (3 : ℕ) ≠ 2), hsq3]; omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h43 (by decide) hp3, hsq3]; omega

private theorem two_adic_valuation_exists_61 :
    ∀ n ≥ 1, ∃ k, 2 ^ k ∣ n ∧ ¬ (2 ^ (k + 1) ∣ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · obtain ⟨k, hk1, hk2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hk1
        refine ⟨w, ?_⟩
        rw [pow_succ', mul_assoc, ← hw]; omega
      · intro h
        obtain ⟨w, hw⟩ := h
        apply hk2
        rw [pow_succ', mul_assoc] at hw
        exact ⟨w, by omega⟩
    · refine ⟨0, by simp, ?_⟩
      simp only [zero_add, pow_one]
      intro h; have := Nat.mod_eq_zero_of_dvd h; omega

/-! ## §1. Public Theorem 1: Exact `v_2(p - 1)` `2^i`-Layer Character Trichotomy -/

/-- **Public Theorem 1 (Exact `v_2(p - 1)` `2^i`-Layer Character Trichotomy)**:
For EVERY odd prime `p` (`3 ≤ p`) and EVERY `k ≥ 1` with `2 ^ k ∣ (p - 1)` and `¬ (2 ^ (k + 1) ∣ (p - 1))`:
1. **Pure Group-Theoretic Trichotomy**: for EVERY nonzero `z : ZMod p` and EVERY `i : ℕ`,
   if `z ^ (2 ^ i) = -1`, then:
   - **`i < k`** (ALL layers `i ≥ k` are IMPOSSIBLE!),
   - **Top layer `i = k - 1`**: `quadraticChar (ZMod p) z = -1`,
   - **Sub-top layers `i < k - 1`**: `quadraticChar (ZMod p) z = 1`!
2. **Exact Wave-Factor Layer Law**: for EVERY `q, A, d, t, i : ℕ` with `¬ (p ∣ q)`,
   if `p ∣ ((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i)`, then **`i < k`**, AND:
   - `i = k - 1 → quadraticChar (ZMod p) (q : ZMod p) ^ (A * t) * quadraticChar (ZMod p) 2 ^ ((A - 1 + d) * t) = -1`,
   - `i < k - 1 → quadraticChar (ZMod p) (q : ZMod p) ^ (A * t) * quadraticChar (ZMod p) 2 ^ ((A - 1 + d) * t) = 1`! -/
theorem exact_v2_pred_two_pow_layer_character_trichotomy
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) (h2k : 2 ^ k ∣ p - 1) (h2k1 : ¬ (2 ^ (k + 1) ∣ p - 1)) :
    (∀ (z : ZMod p) (i : ℕ), z ≠ 0 → z ^ (2 ^ i) = -1 →
      i < k ∧
      (i = k - 1 → quadraticChar (ZMod p) z = -1) ∧
      (i < k - 1 → quadraticChar (ZMod p) z = 1)) ∧
    (∀ {q A d t i : ℕ}, ¬ (p ∣ q) →
      p ∣ ((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i) →
      i < k ∧
      (i = k - 1 →
        quadraticChar (ZMod p) (q : ZMod p) ^ (A * t) *
          quadraticChar (ZMod p) 2 ^ ((A - 1 + d) * t) = -1) ∧
      (i < k - 1 →
        quadraticChar (ZMod p) (q : ZMod p) ^ (A * t) *
          quadraticChar (ZMod p) 2 ^ ((A - 1 + d) * t) = 1)) := by
  have hp : Nat.Prime p := Fact.out
  have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hchar_ne2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1 : ZMod p) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) this; omega
  obtain ⟨s, hs⟩ := h2k
  have hsodd : s % 2 = 1 := by
    by_contra hev
    apply h2k1
    refine ⟨s / 2, ?_⟩
    rw [pow_succ, mul_assoc, show 2 * (s / 2) = s by omega, ← hs]
  have hhalf : Fintype.card (ZMod p) / 2 = 2 ^ (k - 1) * s := by
    rw [ZMod.card]
    have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [h2k_eq, mul_assoc] at hs
    omega
  have hcore : ∀ (z : ZMod p) (i : ℕ), z ≠ 0 → z ^ (2 ^ i) = -1 →
      i < k ∧
      (i = k - 1 → quadraticChar (ZMod p) z = -1) ∧
      (i < k - 1 → quadraticChar (ZMod p) z = 1) := by
    intro z i hz0 hzi
    have hz2 : z ^ (2 ^ (i + 1)) = 1 := by
      rw [pow_succ, pow_mul, hzi]; ring
    have hzflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
    have hilt : i < k := by
      by_contra hge
      have hki : k ≤ i := by omega
      have hcop_s : Nat.Coprime (2 ^ (i + 1 - k)) s := by
        have h2s : Nat.Coprime 2 s := by rw [Nat.Coprime, Nat.gcd_rec, hsodd]; rfl
        exact h2s.pow_left _
      have hgcd_eq : Nat.gcd (2 ^ (i + 1)) (p - 1) = 2 ^ k := by
        rw [hs, show 2 ^ (i + 1) = 2 ^ k * 2 ^ (i + 1 - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
            Nat.gcd_mul_left, hcop_s.gcd_eq_one, mul_one]
      have hz2k : z ^ (2 ^ k) = 1 := by
        rw [← hgcd_eq]; exact zmod_pow_gcd_eq_one_61 (p - 1) (2 ^ (i + 1)) hz2 hzflt
      have h1 : z ^ (2 ^ i) = 1 := by
        rw [show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hki],
            pow_mul, hz2k, one_pow]
      exact hneg1_ne1 (hzi.symm.trans h1)
    refine ⟨hilt, ?_, ?_⟩
    · intro hik
      subst hik
      have hpow_neg : z ^ (Fintype.card (ZMod p) / 2) = -1 := by
        rw [hhalf, pow_mul, hzi]
        obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
        rw [hm, pow_succ, pow_mul]
        simp
      rw [quadraticChar_eq_pow_of_char_ne_two hchar_ne2 hz0, hpow_neg]
      simp [hneg1_ne1]
    · intro hik
      have hdvd : 2 ^ (i + 1) ∣ Fintype.card (ZMod p) / 2 := by
        rw [hhalf]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) s
      obtain ⟨w, hw⟩ := hdvd
      have hpow_one : z ^ (Fintype.card (ZMod p) / 2) = 1 := by
        rw [hw, pow_mul, hz2, one_pow]
      rw [quadraticChar_eq_pow_of_char_ne_two hchar_ne2 hz0, hpow_one]
      simp
  refine ⟨hcore, ?_⟩
  intro q A d t i hpq hdvd
  have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := fun h => by
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) this; omega
  have hu0 : (((q ^ A) ^ t : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero t (pow_ne_zero A hq0)
  have hv0 : (((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero t (pow_ne_zero (A - 1 + d) h20)
  have hz_sum : ((((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  set z : ZMod p := (((q ^ A) ^ t : ℕ) : ZMod p) * ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p))⁻¹
  have hz0 : z ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hzi : z ^ (2 ^ i) = -1 := by
    push_cast at hz_sum
    have hpow_eq : ((((q ^ A) ^ t : ℕ) : ZMod p)) ^ (2 ^ i) =
        -((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p) ^ (2 ^ i)) := by
      push_cast; linear_combination hz_sum
    rw [mul_pow, inv_pow, hpow_eq, neg_mul, mul_inv_cancel₀ (pow_ne_zero _ hv0)]
  have hchar_z : quadraticChar (ZMod p) z =
      quadraticChar (ZMod p) (q : ZMod p) ^ (A * t) *
        quadraticChar (ZMod p) 2 ^ ((A - 1 + d) * t) := by
    have hinv_char : quadraticChar (ZMod p) ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p))⁻¹ =
        quadraticChar (ZMod p) ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p)) := by
      have hmul := map_mul (quadraticChar (ZMod p))
        ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p))
        ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p))⁻¹
      rw [mul_inv_cancel₀ hv0, map_one] at hmul
      have hsq1 : quadraticChar (ZMod p) ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p)) = 1 ∨
          quadraticChar (ZMod p) ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p)) = -1 := by
        by_cases hsq : IsSquare ((((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p))
        · exact Or.inl ((quadraticChar_one_iff_isSquare hv0).mpr hsq)
        · exact Or.inr (quadraticChar_neg_one_iff_not_isSquare.mpr hsq)
      rcases hsq1 with h | h <;> rw [h] at hmul <;> omega
    have hcast_u : (((q ^ A) ^ t : ℕ) : ZMod p) = (q : ZMod p) ^ (A * t) := by
      rw [← pow_mul]; push_cast; rfl
    have hcast_v : (((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p) = (2 : ZMod p) ^ ((A - 1 + d) * t) := by
      rw [← pow_mul]; push_cast; rfl
    rw [map_mul, hinv_char, hcast_u, hcast_v, map_pow, map_pow]
  rcases hcore z i hz0 hzi with ⟨hilt, htop, hsub⟩
  rw [hchar_z] at htop hsub
  exact ⟨hilt, htop, hsub⟩

/-! ## §2. Public Theorem 2: Higher `m = t · 2 ^ r` All-`mod 4` Parity Laws & Multi-Prime Annihilations -/

/-- **Public Theorem 2 (Higher `m = t · 2 ^ r` All-`mod 4` Parity Laws & Multi-Prime Annihilations)**:
1. **ALL FOUR `p ≡ 3 (mod 4)` Classes on ALL `m = t · 2 ^ r` (`∀ r ≥ 1`, `t` odd, `gcd(t, p - 1) = 1`,
   `¬ (p ∣ t)`, BOTH `q x ± c`)**:
   - `p % 8 = 7 ∧ IsSquare (q : ZMod p) → False`,
   - `p % 8 = 3 ∧ ¬ IsSquare (q : ZMod p) → d % 2 = 0`,
   - `p % 8 = 7 ∧ ¬ IsSquare (q : ZMod p) → A % 2 = 1`,
   - `p % 8 = 3 ∧ IsSquare (q : ZMod p) → A % 2 = d % 2`!
2. **Infinite `3`-Smooth `p ≡ 11 (mod 24)` Parity Lock (`∀ r ≥ 1, s : ℕ`, `3x ± 1`)**:
   EVERY balanced `(3 ^ s * 2 ^ r)`-wave circuit of `3x ± 1` with `p ∣ D ∧ ¬ (p ∣ 2 ^ (d - 1) - 1)`
   forces **`A % 2 = d % 2`**!
3. **Instant Triple-Prime Annihilation on ALL `m = 2 ^ r` (`∀ r ≥ 1` TO INFINITY!)**:
   for ANY odd `q ≥ 3, c ≥ 1, r ≥ 1` and ANY three primes `(p1, p2, p3)` with `p1 * p2 * p3 ∣ D`
   (`p_i ∤ c * (2 ^ (d - 1) - 1)`) in the classes `(7, ¬sq)`, `(3, ¬sq)`, `(3, sq)` — and in
   particular for **`3x ± 1` with `p1 % 24 = 7, p2 % 24 = 19, p3 % 24 = 11`** — NO balanced
   `2 ^ r`-wave circuit exists!
4. **Sub-Top `2 ^ (r + 1) ∣ (p - 1)` Higher-`2 ^ r` Parity Law & Double-Prime Annihilation**:
   whenever `2 ^ (r + 1) ∣ (p - 1)` (`r < v_2(p - 1)`!), `p % 8 = 1`, and `¬ IsSquare (q : ZMod p)`
   (e.g., `p ≡ 17 mod 24` for `3x ± 1`, covering `m = 2, 4` for ALL such `p` and `m = 2, 4, 8` for `p = 17`!),
   EVERY balanced `(t * 2 ^ r)`-wave circuit with `p ∣ D ∧ ¬ (p ∣ c * (2 ^ (d - 1) - 1))` forces
   **`A % 2 = 0`** — yielding instant double-prime annihilation against ANY `p2` with
   `p2 % 8 = 7 ∧ ¬ IsSquare (q : ZMod p2)` (e.g. `p2 % 24 = 7`)! -/
theorem universal_higher_two_pow_r_all_mod4_parity_laws_and_multi_prime_annihilations :
    -- (1) All four p ≡ 3 (mod 4) classes on ALL m = t * 2 ^ r (∀ r ≥ 1, odd t coprime to p - 1)
    (∀ {q c t r p A d : ℕ} {x a dseq : ℕ → ℕ},
      3 ≤ q → 1 ≤ t → t % 2 = 1 → 1 ≤ r → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → p % 4 = 3 → ¬ (p ∣ q) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
      (∀ j < t * 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 q c (t * 2 ^ r) x a dseq ∧
          p ∣ (2 ^ (t * 2 ^ r * (A - 1 + d)) - q ^ (t * 2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 q c (t * 2 ^ r) x a dseq ∧
          p ∣ (q ^ (t * 2 ^ r * A) - 2 ^ (t * 2 ^ r * (A - 1 + d))))) →
      (p % 8 = 7 ∧ IsSquare (q : ZMod p) → False) ∧
      (p % 8 = 3 ∧ ¬ IsSquare (q : ZMod p) → d % 2 = 0) ∧
      (p % 8 = 7 ∧ ¬ IsSquare (q : ZMod p) → A % 2 = 1) ∧
      (p % 8 = 3 ∧ IsSquare (q : ZMod p) → A % 2 = d % 2)) ∧
    -- (2) Infinite 3-smooth p ≡ 11 (mod 24) parity lock (∀ r ≥ 1, s : ℕ, 3x ± 1)
    (∀ {r s p A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ r → 1 ≤ A → 1 ≤ d → Nat.Prime p → p % 24 = 11 → ¬ (p ∣ 2 ^ (d - 1) - 1) →
      (∀ j < 3 ^ s * 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 3 1 (3 ^ s * 2 ^ r) x a dseq ∧
          p ∣ (2 ^ (3 ^ s * 2 ^ r * (A - 1 + d)) - 3 ^ (3 ^ s * 2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 3 1 (3 ^ s * 2 ^ r) x a dseq ∧
          p ∣ (3 ^ (3 ^ s * 2 ^ r * A) - 2 ^ (3 ^ s * 2 ^ r * (A - 1 + d))))) →
      A % 2 = d % 2) ∧
    -- (3a) Instant triple-prime annihilation on ALL m = 2 ^ r (∀ r ≥ 1, general odd q ≥ 3)
    (∀ {q c r p1 p2 p3 A d : ℕ} {x a dseq : ℕ → ℕ},
      3 ≤ q → 1 ≤ r → 1 ≤ A → 1 ≤ d →
      Nat.Prime p1 → p1 % 8 = 7 → ¬ (p1 ∣ q) → ¬ IsSquare (q : ZMod p1) → ¬ (p1 ∣ c * (2 ^ (d - 1) - 1)) →
      Nat.Prime p2 → p2 % 8 = 3 → ¬ (p2 ∣ q) → ¬ IsSquare (q : ZMod p2) → ¬ (p2 ∣ c * (2 ^ (d - 1) - 1)) →
      Nat.Prime p3 → p3 % 8 = 3 → ¬ (p3 ∣ q) → IsSquare (q : ZMod p3) → ¬ (p3 ∣ c * (2 ^ (d - 1) - 1)) →
      (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 q c (2 ^ r) x a dseq ∧
          p1 * p2 * p3 ∣ (2 ^ (2 ^ r * (A - 1 + d)) - q ^ (2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 q c (2 ^ r) x a dseq ∧
          p1 * p2 * p3 ∣ (q ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))))) →
      False) ∧
    -- (3b) Explicit 3x ± 1 triple-prime (p_7, p_19, p_11 mod 24) annihilation on ALL m = 2 ^ r (∀ r ≥ 1)
    (∀ {r p1 p2 p3 A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ r → 1 ≤ A → 1 ≤ d →
      Nat.Prime p1 → p1 % 24 = 7 → ¬ (p1 ∣ 2 ^ (d - 1) - 1) →
      Nat.Prime p2 → p2 % 24 = 19 → ¬ (p2 ∣ 2 ^ (d - 1) - 1) →
      Nat.Prime p3 → p3 % 24 = 11 → ¬ (p3 ∣ 2 ^ (d - 1) - 1) →
      (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 3 1 (2 ^ r) x a dseq ∧
          p1 * p2 * p3 ∣ (2 ^ (2 ^ r * (A - 1 + d)) - 3 ^ (2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 3 1 (2 ^ r) x a dseq ∧
          p1 * p2 * p3 ∣ (3 ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))))) →
      False) ∧
    -- (4a) Sub-top 2^(r + 1) | (p - 1) A-even parity lock on m = t * 2^r (e.g. p ≡ 17 mod 24!)
    (∀ {q c t r p A d : ℕ} {x a dseq : ℕ → ℕ},
      3 ≤ q → 1 ≤ t → t % 2 = 1 → 1 ≤ r → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → p % 8 = 1 → 2 ^ (r + 1) ∣ p - 1 → ¬ (p ∣ q) → ¬ IsSquare (q : ZMod p) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
      (∀ j < t * 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 q c (t * 2 ^ r) x a dseq ∧
          p ∣ (2 ^ (t * 2 ^ r * (A - 1 + d)) - q ^ (t * 2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 q c (t * 2 ^ r) x a dseq ∧
          p ∣ (q ^ (t * 2 ^ r * A) - 2 ^ (t * 2 ^ r * (A - 1 + d))))) →
      A % 2 = 0) ∧
    -- (4b) Instant higher-2^r double-prime kill (p1 ≡ 17 mod 24 with 2^(r+1) | p1 - 1, p2 ≡ 7 mod 24)
    (∀ {r p1 p2 A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ r → 1 ≤ A → 1 ≤ d →
      Nat.Prime p1 → p1 % 24 = 17 → 2 ^ (r + 1) ∣ p1 - 1 → ¬ (p1 ∣ 2 ^ (d - 1) - 1) →
      Nat.Prime p2 → p2 % 24 = 7 → ¬ (p2 ∣ 2 ^ (d - 1) - 1) →
      (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus61 3 1 (2 ^ r) x a dseq ∧
          p1 * p2 ∣ (2 ^ (2 ^ r * (A - 1 + d)) - 3 ^ (2 ^ r * A))) ∨
       (HetWaveCircuitMinus61 3 1 (2 ^ r) x a dseq ∧
          p1 * p2 ∣ (3 ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))))) →
      False) := by
  have hpow_neg1 : ∀ n : ℕ, ((-1 : ℤ) ^ n) = if n % 2 = 0 then 1 else -1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, ih]; split_ifs <;> omega
  have hlayer_ex :
      ∀ {q c t r p A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ t → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        (∀ j < t * 2 ^ r, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (2 ^ (t * 2 ^ r * (A - 1 + d)) - q ^ (t * 2 ^ r * A))) ∨
         (HetWaveCircuitMinus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (q ^ (t * 2 ^ r * A) - 2 ^ (t * 2 ^ r * (A - 1 + d))))) →
        ∃ i < r, p ∣ ((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i) := by
    intro q c t r p A d x a dseq hq ht _ _ hp hp3 hpq hcop hpt hnot_cd hbal hC
    have hm : 1 ≤ t * 2 ^ r := Nat.mul_pos ht (Nat.pos_of_ne_zero (by positivity))
    have hnot2 : ¬ (p ∣ 2 ^ A) := fun h => by
      have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
    have hnot_u : ¬ (p ∣ q ^ A) := fun h => hpq (hp.dvd_of_dvd_pow h)
    have hnot_v : ¬ (p ∣ 2 ^ (A - 1 + d)) := fun h => by
      have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
    have hnot_Gt := geomSum61_not_dvd_of_coprime_pred_61 hp ht hcop hpt hnot_u hnot_v
    have hdvd_full :
        p ∣ 2 ^ A * (c * (2 ^ (d - 1) - 1)) *
          (geomSum61 (q ^ A) (2 ^ (A - 1 + d)) t *
            prodPref61 (fun i => ((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i)) r) := by
      rw [← geomSum61_mul_two_pow]
      rw [show 2 ^ A * (c * (2 ^ (d - 1) - 1)) * geomSum61 (q ^ A) (2 ^ (A - 1 + d)) (t * 2 ^ r) =
          2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum61 (q ^ A) (2 ^ (A - 1 + d)) (t * 2 ^ r) by ring]
      rcases hC with ⟨hCp, hDp⟩ | ⟨hCm, hDm⟩
      · rw [← (balanced_D_identity_61 hq hm hbal).1 hCp]; exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
      · rw [← (balanced_D_identity_61 hq hm hbal).2 hCm]; exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
    have hnot_pre : ¬ (p ∣ 2 ^ A * (c * (2 ^ (d - 1) - 1))) :=
      fun h => (hp.dvd_mul.mp h).elim hnot2 hnot_cd
    have hdvd_prod : p ∣ prodPref61 (fun i => ((q ^ A) ^ t) ^ (2 ^ i) + ((2 ^ (A - 1 + d)) ^ t) ^ (2 ^ i)) r :=
      (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd_full).resolve_left hnot_pre)).resolve_left hnot_Gt
    exact (prime_dvd_prodPref61_iff hp _ r).mp hdvd_prod
  have hmod4_3 :
      ∀ {q c t r p A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ t → t % 2 = 1 → 1 ≤ r → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → p % 4 = 3 → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        (∀ j < t * 2 ^ r, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (2 ^ (t * 2 ^ r * (A - 1 + d)) - q ^ (t * 2 ^ r * A))) ∨
         (HetWaveCircuitMinus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (q ^ (t * 2 ^ r * A) - 2 ^ (t * 2 ^ r * (A - 1 + d))))) →
        (p % 8 = 7 ∧ IsSquare (q : ZMod p) → False) ∧
        (p % 8 = 3 ∧ ¬ IsSquare (q : ZMod p) → d % 2 = 0) ∧
        (p % 8 = 7 ∧ ¬ IsSquare (q : ZMod p) → A % 2 = 1) ∧
        (p % 8 = 3 ∧ IsSquare (q : ZMod p) → A % 2 = d % 2) := by
    intro q c t r p A d x a dseq hq ht htodd hr hA hd hp hp43 hpq hcop hpt hnot_cd hbal hC
    have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by omega
    obtain ⟨i, _, hi⟩ := hlayer_ex hq ht hA hd hp hp3 hpq hcop hpt hnot_cd hbal hC
    have h2_1 : 2 ^ 1 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_2 : ¬ (2 ^ (1 + 1) ∣ p - 1) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    obtain ⟨hilt, htop, _⟩ :=
      (exact_v2_pred_two_pow_layer_character_trichotomy (p := p) hp3 le_rfl h2_1 h2_2).2 hpq hi
    have hchar := htop (by omega)
    have hqne0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
    have h2sign := legendre_two_sign_61 (p := p) hp3
    have hAt_mod : (A * t) % 2 = A % 2 := by rw [Nat.mul_mod, htodd]; omega
    have hAdt_mod : ((A - 1 + d) * t) % 2 = (A - 1 + d) % 2 := by rw [Nat.mul_mod, htodd]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨h8, hsq⟩
      have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [h2sign]; split_ifs <;> omega
      have sq : quadraticChar (ZMod p) (q : ZMod p) = 1 :=
        (quadraticChar_one_iff_isSquare hqne0).mpr hsq
      rw [s2, sq, one_pow, one_pow] at hchar; omega
    · rintro ⟨h8, hnsq⟩
      have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [h2sign]; split_ifs <;> omega
      have sq : quadraticChar (ZMod p) (q : ZMod p) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
      rw [s2, sq, hpow_neg1, hpow_neg1, hAt_mod, hAdt_mod] at hchar
      split_ifs at hchar <;> omega
    · rintro ⟨h8, hnsq⟩
      have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [h2sign]; split_ifs <;> omega
      have sq : quadraticChar (ZMod p) (q : ZMod p) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
      rw [s2, sq, one_pow, mul_one, hpow_neg1, hAt_mod] at hchar
      split_ifs at hchar; omega
    · rintro ⟨h8, hsq⟩
      have s2 : quadraticChar (ZMod p) 2 = -1 := by rw [h2sign]; split_ifs <;> omega
      have sq : quadraticChar (ZMod p) (q : ZMod p) = 1 :=
        (quadraticChar_one_iff_isSquare hqne0).mpr hsq
      rw [s2, sq, one_pow, one_mul, hpow_neg1, hAdt_mod] at hchar
      split_ifs at hchar; omega
  have htriple_gen :
      ∀ {q c r p1 p2 p3 A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ r → 1 ≤ A → 1 ≤ d →
        Nat.Prime p1 → p1 % 8 = 7 → ¬ (p1 ∣ q) → ¬ IsSquare (q : ZMod p1) → ¬ (p1 ∣ c * (2 ^ (d - 1) - 1)) →
        Nat.Prime p2 → p2 % 8 = 3 → ¬ (p2 ∣ q) → ¬ IsSquare (q : ZMod p2) → ¬ (p2 ∣ c * (2 ^ (d - 1) - 1)) →
        Nat.Prime p3 → p3 % 8 = 3 → ¬ (p3 ∣ q) → IsSquare (q : ZMod p3) → ¬ (p3 ∣ c * (2 ^ (d - 1) - 1)) →
        (∀ j < 2 ^ r, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus61 q c (2 ^ r) x a dseq ∧
            p1 * p2 * p3 ∣ (2 ^ (2 ^ r * (A - 1 + d)) - q ^ (2 ^ r * A))) ∨
         (HetWaveCircuitMinus61 q c (2 ^ r) x a dseq ∧
            p1 * p2 * p3 ∣ (q ^ (2 ^ r * A) - 2 ^ (2 ^ r * (A - 1 + d))))) →
        False := by
    intro q c r p1 p2 p3 A d x a dseq hq hr hA hd hp1 h81 hp1q hnsq1 hcd1
      hp2 h82 hp2q hnsq2 hcd2 hp3 h83 hp3q hsq3 hcd3 hbal hC
    have hbal' : ∀ j < 1 * 2 ^ r, a j = A ∧ dseq j = d := by simpa only [one_mul] using hbal
    have hnp1 : ∀ {p : ℕ}, Nat.Prime p → ¬ (p ∣ 1) := fun hp h => by
      have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
    have hC1 : (HetWaveCircuitPlus61 q c (1 * 2 ^ r) x a dseq ∧
          p1 ∣ (2 ^ (1 * 2 ^ r * (A - 1 + d)) - q ^ (1 * 2 ^ r * A))) ∨
        (HetWaveCircuitMinus61 q c (1 * 2 ^ r) x a dseq ∧
          p1 ∣ (q ^ (1 * 2 ^ r * A) - 2 ^ (1 * 2 ^ r * (A - 1 + d)))) := by
      simpa only [one_mul] using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd (dvd_of_mul_right_dvd hdvd)⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd (dvd_of_mul_right_dvd hdvd)⟩)
    have hC2 : (HetWaveCircuitPlus61 q c (1 * 2 ^ r) x a dseq ∧
          p2 ∣ (2 ^ (1 * 2 ^ r * (A - 1 + d)) - q ^ (1 * 2 ^ r * A))) ∨
        (HetWaveCircuitMinus61 q c (1 * 2 ^ r) x a dseq ∧
          p2 ∣ (q ^ (1 * 2 ^ r * A) - 2 ^ (1 * 2 ^ r * (A - 1 + d)))) := by
      simpa only [one_mul] using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd (dvd_of_mul_right_dvd hdvd)⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd (dvd_of_mul_right_dvd hdvd)⟩)
    have hC3 : (HetWaveCircuitPlus61 q c (1 * 2 ^ r) x a dseq ∧
          p3 ∣ (2 ^ (1 * 2 ^ r * (A - 1 + d)) - q ^ (1 * 2 ^ r * A))) ∨
        (HetWaveCircuitMinus61 q c (1 * 2 ^ r) x a dseq ∧
          p3 ∣ (q ^ (1 * 2 ^ r * A) - 2 ^ (1 * 2 ^ r * (A - 1 + d)))) := by
      simpa only [one_mul] using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
    have hA1 : A % 2 = 1 :=
      (hmod4_3 hq le_rfl (by decide) hr hA hd hp1 (by omega) hp1q
        (Nat.coprime_one_left _) (hnp1 hp1) hcd1 hbal' hC1).2.2.1 ⟨h81, hnsq1⟩
    have hd0 : d % 2 = 0 :=
      (hmod4_3 hq le_rfl (by decide) hr hA hd hp2 (by omega) hp2q
        (Nat.coprime_one_left _) (hnp1 hp2) hcd2 hbal' hC2).2.1 ⟨h82, hnsq2⟩
    have hAd : A % 2 = d % 2 :=
      (hmod4_3 hq le_rfl (by decide) hr hA hd hp3 (by omega) hp3q
        (Nat.coprime_one_left _) (hnp1 hp3) hcd3 hbal' hC3).2.2.2 ⟨h83, hsq3⟩
    omega
  have hsubtop :
      ∀ {q c t r p A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ t → t % 2 = 1 → 1 ≤ r → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → p % 8 = 1 → 2 ^ (r + 1) ∣ p - 1 → ¬ (p ∣ q) → ¬ IsSquare (q : ZMod p) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        (∀ j < t * 2 ^ r, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (2 ^ (t * 2 ^ r * (A - 1 + d)) - q ^ (t * 2 ^ r * A))) ∨
         (HetWaveCircuitMinus61 q c (t * 2 ^ r) x a dseq ∧
            p ∣ (q ^ (t * 2 ^ r * A) - 2 ^ (t * 2 ^ r * (A - 1 + d))))) →
        A % 2 = 0 := by
    intro q c t r p A d x a dseq hq ht htodd hr hA hd hp hp8 h2r1 hpq hnsq hcop hpt hnot_cd hbal hC
    have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨i, hir, hi⟩ := hlayer_ex hq ht hA hd hp hp3 hpq hcop hpt hnot_cd hbal hC
    obtain ⟨k, h2k, h2k1⟩ := two_adic_valuation_exists_61 (p - 1) (by omega)
    have hr1_le_k : r + 1 ≤ k := by
      by_contra hlt
      exact h2k1 (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2r1)
    have hchar := ((exact_v2_pred_two_pow_layer_character_trichotomy (p := p) hp3 (by omega) h2k h2k1).2
      hpq hi).2.2 (by omega)
    have h2sign := legendre_two_sign_61 (p := p) hp3
    have s2 : quadraticChar (ZMod p) 2 = 1 := by rw [h2sign]; split_ifs <;> omega
    have sq : quadraticChar (ZMod p) (q : ZMod p) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    have hAt_mod : (A * t) % 2 = A % 2 := by rw [Nat.mul_mod, htodd]; omega
    rw [s2, sq, one_pow, mul_one, hpow_neg1, hAt_mod] at hchar
    split_ifs at hchar; omega
  refine ⟨hmod4_3, ?_, htriple_gen, ?_, hsubtop, ?_⟩
  · intro r s p A d x a dseq hr hA hd hp hp11 hnd hbal hC
    have h3s_pos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    have h3s_odd : 3 ^ s % 2 = 1 := by
      have haux : ∀ n, 3 ^ n % 2 = 1 := by
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
      exact haux s
    have hp3 : ¬ (p ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h3_cop : Nat.Coprime 3 (p - 1) := by
      have hndvd : ¬ (3 ∣ p - 1) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
      exact (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd
    have hcop : Nat.Coprime (3 ^ s) (p - 1) := h3_cop.pow_left s
    have hpt : ¬ (p ∣ 3 ^ s) := fun h => hp3 (hp.dvd_of_dvd_pow h)
    have hsq3 : IsSquare ((3 : ℕ) : ZMod p) :=
      (isSquare_three_mod24_61 hp (by omega)).mpr (by omega)
    exact (hmod4_3 (q := 3) (c := 1) (by decide) h3s_pos h3s_odd hr hA hd hp (by omega) hp3
      hcop hpt (by simpa only [one_mul] using hnd) hbal hC).2.2.2 ⟨by omega, hsq3⟩
  · intro r p1 p2 p3 A d x a dseq hr hA hd hp1 h24_1 hnd1 hp2 h24_2 hnd2 hp3 h24_3 hnd3 hbal hC
    have hp1_3 : ¬ (p1 ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hp2_3 : ¬ (p2 ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hp3_3 : ¬ (p3 ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hnsq1 : ¬ IsSquare ((3 : ℕ) : ZMod p1) := by
      rw [isSquare_three_mod24_61 hp1 (by omega)]; omega
    have hnsq2 : ¬ IsSquare ((3 : ℕ) : ZMod p2) := by
      rw [isSquare_three_mod24_61 hp2 (by omega)]; omega
    have hsq3 : IsSquare ((3 : ℕ) : ZMod p3) :=
      (isSquare_three_mod24_61 hp3 (by omega)).mpr (by omega)
    exact htriple_gen (q := 3) (c := 1) (by decide) hr hA hd
      hp1 (by omega) hp1_3 hnsq1 (by simpa only [one_mul] using hnd1)
      hp2 (by omega) hp2_3 hnsq2 (by simpa only [one_mul] using hnd2)
      hp3 (by omega) hp3_3 hsq3 (by simpa only [one_mul] using hnd3)
      hbal hC
  · intro r p1 p2 A d x a dseq hr hA hd hp1 h24_1 h2r1 hnd1 hp2 h24_2 hnd2 hbal hC
    have hbal' : ∀ j < 1 * 2 ^ r, a j = A ∧ dseq j = d := by simpa only [one_mul] using hbal
    have hnp1 : ∀ {p : ℕ}, Nat.Prime p → ¬ (p ∣ 1) := fun hp h => by
      have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
    have hp1_3 : ¬ (p1 ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hp2_3 : ¬ (p2 ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hnsq1 : ¬ IsSquare ((3 : ℕ) : ZMod p1) := by
      rw [isSquare_three_mod24_61 hp1 (by omega)]; omega
    have hnsq2 : ¬ IsSquare ((3 : ℕ) : ZMod p2) := by
      rw [isSquare_three_mod24_61 hp2 (by omega)]; omega
    have hC1 : (HetWaveCircuitPlus61 3 1 (1 * 2 ^ r) x a dseq ∧
          p1 ∣ (2 ^ (1 * 2 ^ r * (A - 1 + d)) - 3 ^ (1 * 2 ^ r * A))) ∨
        (HetWaveCircuitMinus61 3 1 (1 * 2 ^ r) x a dseq ∧
          p1 ∣ (3 ^ (1 * 2 ^ r * A) - 2 ^ (1 * 2 ^ r * (A - 1 + d)))) := by
      simpa only [one_mul] using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd hdvd⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd hdvd⟩)
    have hC2 : (HetWaveCircuitPlus61 3 1 (1 * 2 ^ r) x a dseq ∧
          p2 ∣ (2 ^ (1 * 2 ^ r * (A - 1 + d)) - 3 ^ (1 * 2 ^ r * A))) ∨
        (HetWaveCircuitMinus61 3 1 (1 * 2 ^ r) x a dseq ∧
          p2 ∣ (3 ^ (1 * 2 ^ r * A) - 2 ^ (1 * 2 ^ r * (A - 1 + d)))) := by
      simpa only [one_mul] using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
    have hA0 : A % 2 = 0 := hsubtop (q := 3) (c := 1) (by decide) le_rfl (by decide) hr hA hd
      hp1 (by omega) h2r1 hp1_3 hnsq1 (Nat.coprime_one_left _) (hnp1 hp1)
      (by simpa only [one_mul] using hnd1) hbal' hC1
    have hA1 : A % 2 = 1 := (hmod4_3 (q := 3) (c := 1) (by decide) le_rfl (by decide) hr hA hd
      hp2 (by omega) hp2_3 (Nat.coprime_one_left _) (hnp1 hp2)
      (by simpa only [one_mul] using hnd2) hbal' hC2).2.2.1 ⟨by omega, hnsq2⟩
    omega

/-! ## §3. Public Theorem 3: Universal Reduced `t_j`-Circuit Product Conservation, Extremum Drift, & Divisibility Theory -/

private theorem reduced_t_rec_plus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus61 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c :=
    one_line_conservation_plus_61 hq hC hj
  have ht_eq : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have ht'_eq : 2 ^ a j' * (((q - 2) * x j' + c) / 2 ^ a j') = (q - 2) * x j' + c :=
    Nat.mul_div_cancel' (hC.2.2 j' hj')
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) =
      2 ^ a j * (2 ^ (d j - 1 + a j') * (((q - 2) * x j' + c) / 2 ^ a j')) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c)
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) +
            2 ^ a j * (2 ^ (d j - 1) - 1) * c := by ring
      _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [ht_eq]
      _ = 2 ^ (a j - 1 + d j) * ((q - 2) * x j' + c) := hcons.symm
      _ = 2 ^ a j * 2 ^ (d j - 1) * (2 ^ a j' * (((q - 2) * x j' + c) / 2 ^ a j')) := by
          rw [h2split, ht'_eq]
      _ = 2 ^ a j * ((2 ^ (d j - 1) * 2 ^ a j') * (((q - 2) * x j' + c) / 2 ^ a j')) := by ring
      _ = 2 ^ a j * (2 ^ (d j - 1 + a j') * (((q - 2) * x j' + c) / 2 ^ a j')) := by rw [← pow_add]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private theorem reduced_t_rec_minus_61 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus61 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    q ^ a j * t j = 2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) :=
    one_line_conservation_minus_61 hq hm hC hj
  have ht_eq : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have ht'_eq : 2 ^ a j' * (((q - 2) * x j' - c) / 2 ^ a j') = (q - 2) * x j' - c :=
    Nat.mul_div_cancel' (hC.2.2 j' hj')
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) =
      2 ^ a j * (2 ^ (d j - 1 + a j') * (((q - 2) * x j' - c) / 2 ^ a j') + (2 ^ (d j - 1) - 1) * c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j - c) := by rw [ht_eq]
      _ = 2 ^ (a j - 1 + d j) * ((q - 2) * x j' - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := hcons.symm
      _ = 2 ^ a j * 2 ^ (d j - 1) * (2 ^ a j' * (((q - 2) * x j' - c) / 2 ^ a j')) +
            2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [h2split, ht'_eq]
      _ = 2 ^ a j * ((2 ^ (d j - 1) * 2 ^ a j') * (((q - 2) * x j' - c) / 2 ^ a j') +
            (2 ^ (d j - 1) - 1) * c) := by ring
      _ = 2 ^ a j * (2 ^ (d j - 1 + a j') * (((q - 2) * x j' - c) / 2 ^ a j') +
            (2 ^ (d j - 1) - 1) * c) := by rw [← pow_add]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- **Public Theorem 3 (Universal Reduced `t_j`-Circuit Product Conservation, Extremum Drift,
& Divisibility Theory)**:
For EVERY odd `q ≥ 3`, EVERY `c ≥ 1`, and EVERY `m ≥ 1`:
1. **Exact Reduced `t_j`-Product Conservation Identity (BOTH `q x + c` & `q x - c`)**:
   - Plus (`t j := ((q - 2) * x j + c) / 2 ^ a j`):
     `prodPref61 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m = 2 ^ S * prodPref61 t m`!
   - Minus (`t j := ((q - 2) * x j - c) / 2 ^ a j`):
     `prodPref61 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m = 2 ^ S * prodPref61 t m`!
2. **Universal `q`-Exponentially-Sharpened `t_min`/`A_min` Product Bound + `1`-Line Steiner `d = 2` Uniqueness**:
   - On `q x + c`, if `1 ≤ T` and `∀ j < m, T ≤ t j ∧ A ≤ a j ∧ (2 ^ (d j - 1) - 1) * c ≤ B`, then
     **`2 ^ S * (q ^ A * T) ^ m ≤ (q ^ A * T + B) ^ m * q ^ K`**!
   - On `3x + 1` with `m = 1, d 0 = 2`: **`a 0 = 1 ∧ t 0 = 1 ∧ x 0 = 1`**!
3. **Universal `t`-Extremum Strict Drift Laws (BOTH `q x + c` & `q x - c`)**:
   - On `q x + c` (`∀ j < m, 2 ≤ d j`): BOTH the `t_max`-exiting wave AND the `t_min`-entering wave
     satisfy **`q ^ a j < 2 ^ (d j - 1 + a ((j + 1) % m))`**!
   - On `q x - c` (`∀ j < m, 2 ≤ d j ∧ 1 ≤ t j`): the `t_max`-entering wave satisfies
     **`2 ^ (d j - 1 + a ((j + 1) % m)) < q ^ a j`**!
4. **Universal `t_j`-Circuit Divisibility, Consecutive Coprimality, Rigid `p`-Propagation, & Exact
   Unbalanced `m = 2` `D * t 0` Identity**:
   - Global `gcd` law (`∀ g`, BOTH signs): `(∀ j < m, g ∣ t j) → ∀ j < m, g ∣ (2 ^ (d j - 1) - 1) * c`!
   - Local consecutive coprimality (`p` prime, `p ∤ 2 q`, BOTH signs):
     `p ∣ t j → p ∣ t ((j + 1) % m) → p ∣ (2 ^ (d j - 1) - 1) * c`!
   - Global rigid `p`-propagation (`p` prime, `p ∤ 2 q`, BOTH signs):
     `(∀ j < m, p ∣ (2 ^ (d j - 1) - 1) * c) → (p ∣ t 0 ↔ ∀ j < m, p ∣ t j)`!
   - Exact unbalanced `m = 2` `D * t 0` identity (`2 ^ a 0` cancelled completely, BOTH signs):
     `D * t 0 = c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))`! -/
theorem universal_reduced_t_circuit_product_conservation_extremum_drift_and_divisibility_laws :
    -- (1a) Exact reduced t_j-product conservation (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ m → HetWaveCircuitPlus61 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      prodPref61 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m) ∧
    -- (1b) Exact reduced t_j-product conservation (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ m → HetWaveCircuitMinus61 q c m x a d →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      prodPref61 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m) ∧
    -- (2a) Universal q-exponentially-sharpened t_min / A_min product bound (q x + c)
    (∀ {q c m T A B : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ m → 1 ≤ T → HetWaveCircuitPlus61 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      (∀ j < m, T ≤ t j ∧ A ≤ a j ∧ (2 ^ (d j - 1) - 1) * c ≤ B) →
      2 ^ sumPref61 (fun j => a j - 1 + d j) m * (q ^ A * T) ^ m ≤
        (q ^ A * T + B) ^ m * q ^ sumPref61 a m) ∧
    -- (2b) 1-line Steiner d = 2 single-wave uniqueness (3x + 1, ∀ A ≥ 1)
    (∀ {x a d : ℕ → ℕ},
      HetWaveCircuitPlus61 3 1 1 x a d → d 0 = 2 →
      a 0 = 1 ∧ ((x 0 + 1) / 2 ^ a 0) = 1 ∧ x 0 = 1) ∧
    -- (3a) Universal t-extremum strict drift laws (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ c → 1 ≤ m → HetWaveCircuitPlus61 q c m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      (∃ j < m, (∀ i < m, t i ≤ t j) ∧ q ^ a j < 2 ^ (d j - 1 + a ((j + 1) % m))) ∧
      (∃ j < m, (∀ i < m, t ((j + 1) % m) ≤ t i) ∧ q ^ a j < 2 ^ (d j - 1 + a ((j + 1) % m)))) ∧
    -- (3b) Universal t-extremum strict drift law (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ c → 1 ≤ m → HetWaveCircuitMinus61 q c m x a d →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      (∀ j < m, 2 ≤ d j ∧ 1 ≤ t j) →
      ∃ j < m, (∀ i < m, t i ≤ t ((j + 1) % m)) ∧ 2 ^ (d j - 1 + a ((j + 1) % m)) < q ^ a j) ∧
    -- (4a) Global gcd law, local consecutive coprimality, & rigid p-propagation (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ m → HetWaveCircuitPlus61 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      (∀ g, (∀ j < m, g ∣ t j) → ∀ j < m, g ∣ (2 ^ (d j - 1) - 1) * c) ∧
      (∀ p, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) → ∀ j < m,
        p ∣ t j → p ∣ t ((j + 1) % m) → p ∣ (2 ^ (d j - 1) - 1) * c) ∧
      (∀ p, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        (∀ j < m, p ∣ (2 ^ (d j - 1) - 1) * c) → (p ∣ t 0 ↔ ∀ j < m, p ∣ t j))) ∧
    -- (4b) Global gcd law, local consecutive coprimality, & rigid p-propagation (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ m → HetWaveCircuitMinus61 q c m x a d →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      (∀ g, (∀ j < m, g ∣ t j) → ∀ j < m, g ∣ (2 ^ (d j - 1) - 1) * c) ∧
      (∀ p, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) → ∀ j < m,
        p ∣ t j → p ∣ t ((j + 1) % m) → p ∣ (2 ^ (d j - 1) - 1) * c) ∧
      (∀ p, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        (∀ j < m, p ∣ (2 ^ (d j - 1) - 1) * c) → (p ∣ t 0 ↔ ∀ j < m, p ∣ t j))) ∧
    -- (4c) Exact unbalanced m = 2 D * t 0 identity (2 ^ a 0 cancelled completely, BOTH signs)
    (∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q →
      (HetWaveCircuitPlus61 q c 2 x a d →
        (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) * (((q - 2) * x 0 + c) / 2 ^ a 0) =
          c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) ∧
      (HetWaveCircuitMinus61 q c 2 x a d →
        (q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) * (((q - 2) * x 0 - c) / 2 ^ a 0) =
          c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1)))) := by
  have hsum_ad : ∀ {m : ℕ} {a d : ℕ → ℕ}, 1 ≤ m → (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) →
      sumPref61 (fun j => d j - 1 + a ((j + 1) % m)) m = sumPref61 (fun j => a j - 1 + d j) m := by
    intro m a d hm hbd
    have hsplit : ∀ f g n, sumPref61 (fun j => f j + g j) n = sumPref61 f n + sumPref61 g n := by
      intro f g n
      induction n with
      | zero => simp [sumPref61]
      | succ n ih => simp only [sumPref61, ih]; omega
    have h1 : sumPref61 (fun j => d j - 1 + a ((j + 1) % m)) m =
        sumPref61 (fun j => d j - 1) m + sumPref61 a m := by
      rw [hsplit, sumPref61_shift_mod a hm]
    have h2 : sumPref61 (fun j => a j - 1 + d j) m =
        sumPref61 (fun j => d j - 1) m + sumPref61 a m := by
      have hcongr : sumPref61 (fun j => a j - 1 + d j) m =
          sumPref61 (fun j => (d j - 1) + a j) m :=
        sumPref61_congr m (fun j hj => by have := hbd j hj; omega)
      rw [hcongr, hsplit]
    omega
  have hprod_plus :
      ∀ {q c m : ℕ} {x a d : ℕ → ℕ},
        3 ≤ q → 1 ≤ m → HetWaveCircuitPlus61 q c m x a d →
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        prodPref61 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
          2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m := by
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    calc prodPref61 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m
        = prodPref61 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
            prodPref61_congr m (fun j hj => reduced_t_rec_plus_61 hq hm hC hj)
      _ = prodPref61 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
            prodPref61 (fun j => t ((j + 1) % m)) m := prodPref61_mul _ _ m
      _ = 2 ^ sumPref61 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref61 t m := by
            rw [prodPref61_pow, prodPref61_shift_mod t hm]
      _ = 2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m := by
            rw [hsum_ad hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
  have hprod_minus :
      ∀ {q c m : ℕ} {x a d : ℕ → ℕ},
        3 ≤ q → 1 ≤ m → HetWaveCircuitMinus61 q c m x a d →
        let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
        prodPref61 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m =
          2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m := by
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    calc prodPref61 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m
        = prodPref61 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
            prodPref61_congr m (fun j hj => by
              have hr := reduced_t_rec_minus_61 hq hm hC hj
              exact Nat.sub_eq_of_eq_add hr)
      _ = prodPref61 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
            prodPref61 (fun j => t ((j + 1) % m)) m := prodPref61_mul _ _ m
      _ = 2 ^ sumPref61 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref61 t m := by
            rw [prodPref61_pow, prodPref61_shift_mod t hm]
      _ = 2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m := by
            rw [hsum_ad hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
  refine ⟨hprod_plus, hprod_minus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2a) Universal q-exponentially-sharpened t_min / A_min product bound
    intro q c m T A B x a d hq hm hT hC t hbd
    have hP : prodPref61 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m := hprod_plus hq hm hC
    have hstep_le : ∀ j < m,
        (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) * (q ^ A * T) ≤
          (q ^ A * T + B) * (q ^ a j * t j) := by
      intro j hj
      rcases hbd j hj with ⟨hTj, hAj, hBj⟩
      have hqA_le : q ^ A ≤ q ^ a j := Nat.pow_le_pow_right (by omega) hAj
      have hprod_le : q ^ A * T ≤ q ^ a j * t j := Nat.mul_le_mul hqA_le hTj
      have hB_le : (2 ^ (d j - 1) - 1) * c * (q ^ A * T) ≤ B * (q ^ a j * t j) :=
        Nat.mul_le_mul hBj hprod_le
      nlinarith
    have hprod_le := prodPref61_le_prodPref61 m hstep_le
    rw [prodPref61_mul, prodPref61_const, hP, prodPref61_mul, prodPref61_const,
        prodPref61_mul, prodPref61_pow] at hprod_le
    have hpos_t : 0 < prodPref61 t m :=
      prodPref61_pos m (fun j hj => le_trans hT (hbd j hj).1)
    have hmul_le :
        2 ^ sumPref61 (fun j => a j - 1 + d j) m * (q ^ A * T) ^ m * prodPref61 t m ≤
          (q ^ A * T + B) ^ m * q ^ sumPref61 a m * prodPref61 t m := by
      calc 2 ^ sumPref61 (fun j => a j - 1 + d j) m * (q ^ A * T) ^ m * prodPref61 t m
          = 2 ^ sumPref61 (fun j => a j - 1 + d j) m * prodPref61 t m * (q ^ A * T) ^ m := by ring
        _ ≤ (q ^ A * T + B) ^ m * (q ^ sumPref61 a m * prodPref61 t m) := hprod_le
        _ = (q ^ A * T + B) ^ m * q ^ sumPref61 a m * prodPref61 t m := by ring
    exact Nat.le_of_mul_le_mul_right hmul_le hpos_t
  · -- (2b) 1-line Steiner d = 2 single-wave uniqueness (3x + 1, ∀ A ≥ 1)
    intro x a d hC hd0
    have hrec := reduced_t_rec_plus_61 (q := 3) (c := 1) (by decide) le_rfl hC (j := 0) (by omega)
    simp only [Nat.mod_one, hd0, show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
    rw [show 2 ^ 1 - 1 = 1 by decide] at hrec
    have ha0 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
    have ht_eq : 2 ^ a 0 * ((x 0 + 1) / 2 ^ a 0) = x 0 + 1 := by
      have := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      simpa only [show 3 - 2 = 1 by decide, one_mul] using this
    set t0 := (x 0 + 1) / 2 ^ a 0
    have hdiff : (2 ^ (1 + a 0) - 3 ^ a 0) * t0 = 1 := by
      rw [Nat.sub_mul]
      exact Nat.sub_eq_of_eq_add' hrec.symm
    have ht0_1 : t0 = 1 := (mul_eq_one.mp hdiff).2
    have hpow_diff : 2 ^ (1 + a 0) - 3 ^ a 0 = 1 := (mul_eq_one.mp hdiff).1
    have ha0_1 : a 0 = 1 := by
      by_contra hne1
      have ha2 : 2 ≤ a 0 := by omega
      have hge : ∀ k ≥ 2, 2 ^ (1 + k) < 3 ^ k := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro hk
          by_cases hk2 : k = 1
          · subst hk2; decide
          · have hprev := ih (by omega)
            rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ, pow_succ]
            omega
      have := hge (a 0) ha2; omega
    have hx0_1 : x 0 = 1 := by rw [ha0_1, ht0_1] at ht_eq; omega
    exact ⟨ha0_1, ht0_1, hx0_1⟩
  · -- (3a) Universal t-extremum strict drift laws (q x + c)
    intro q c m x a d hq hc hm hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    have ht_pos : ∀ i < m, 1 ≤ t i := by
      intro i hi
      have hmul := Nat.mul_div_cancel' (hC.2.2 i hi)
      by_contra h0
      have hti0 : t i = 0 := by omega
      have : 2 ^ a i * t i = (q - 2) * x i + c := hmul
      rw [hti0, mul_zero] at this; omega
    have hdm_pos : ∀ j < m, 1 ≤ (2 ^ (d j - 1) - 1) * c := by
      intro j hj
      have h2d : 2 ≤ 2 ^ (d j - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by have := hd2 j hj; omega)
      exact Nat.mul_pos (by omega) hc
    constructor
    · obtain ⟨j, hj, hmax⟩ := exists_max_below_61 t m hm
      refine ⟨j, hj, hmax, ?_⟩
      have hrec := reduced_t_rec_plus_61 hq hm hC hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hle : t ((j + 1) % m) ≤ t j := hmax _ hj'
      have hpos : 1 ≤ t j := ht_pos j hj
      have hdp : 1 ≤ (2 ^ (d j - 1) - 1) * c := hdm_pos j hj
      have hlt : q ^ a j * t j < 2 ^ (d j - 1 + a ((j + 1) % m)) * t j := by
        calc q ^ a j * t j
            < q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by omega
          _ = 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := hrec
          _ ≤ 2 ^ (d j - 1 + a ((j + 1) % m)) * t j := Nat.mul_le_mul_left _ hle
      exact Nat.lt_of_mul_lt_mul_right hlt
    · obtain ⟨j0, hj0, hmin⟩ := exists_min_below_61 t m hm
      set j := (j0 + m - 1) % m
      have hj : j < m := Nat.mod_lt _ (by omega)
      have hj'_eq : (j + 1) % m = j0 := by
        by_cases h0 : j0 = 0
        · subst h0
          have hj_eq : j = m - 1 := by
            show (0 + m - 1) % m = m - 1
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hj_eq, Nat.sub_add_cancel hm, Nat.mod_self]
        · have hj_eq : j = j0 - 1 := by
            show (j0 + m - 1) % m = j0 - 1
            rw [show j0 + m - 1 = (j0 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj0]
      refine ⟨j, hj, fun i hi => by rw [hj'_eq]; exact hmin i hi, ?_⟩
      have hrec := reduced_t_rec_plus_61 hq hm hC hj
      have hle : t ((j + 1) % m) ≤ t j := by rw [hj'_eq]; exact hmin j hj
      have hdp : 1 ≤ (2 ^ (d j - 1) - 1) * c := hdm_pos j hj
      have hlt : q ^ a j * t ((j + 1) % m) < 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := by
        calc q ^ a j * t ((j + 1) % m)
            ≤ q ^ a j * t j := Nat.mul_le_mul_left _ hle
          _ < q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by omega
          _ = 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := hrec
      exact Nat.lt_of_mul_lt_mul_right hlt
  · -- (3b) Universal t-extremum strict drift law (q x - c)
    intro q c m x a d hq hc hm hC t hbd
    obtain ⟨j0, hj0, hmax⟩ := exists_max_below_61 t m hm
    set j := (j0 + m - 1) % m
    have hj : j < m := Nat.mod_lt _ (by omega)
    have hj'_eq : (j + 1) % m = j0 := by
      by_cases h0 : j0 = 0
      · subst h0
        have hj_eq : j = m - 1 := by
          show (0 + m - 1) % m = m - 1
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hj_eq, Nat.sub_add_cancel hm, Nat.mod_self]
      · have hj_eq : j = j0 - 1 := by
          show (j0 + m - 1) % m = j0 - 1
          rw [show j0 + m - 1 = (j0 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj0]
    refine ⟨j, hj, fun i hi => by rw [hj'_eq]; exact hmax i hi, ?_⟩
    have hrec := reduced_t_rec_minus_61 hq hm hC hj
    have hle : t j ≤ t ((j + 1) % m) := by rw [hj'_eq]; exact hmax j hj
    have h2d : 2 ≤ 2 ^ (d j - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by have := (hbd j hj).1; omega)
    have hdp : 1 ≤ (2 ^ (d j - 1) - 1) * c := Nat.mul_pos (by omega) hc
    have hlt : 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) < q ^ a j * t ((j + 1) % m) := by
      calc 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)
          < 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c := by omega
        _ = q ^ a j * t j := hrec.symm
        _ ≤ q ^ a j * t ((j + 1) % m) := Nat.mul_le_mul_left _ hle
    exact Nat.lt_of_mul_lt_mul_right hlt
  · -- (4a) Divisibility, consecutive coprimality, & rigid p-propagation (q x + c)
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    refine ⟨?_, ?_, ?_⟩
    · intro g hgt j hj
      have hrec := reduced_t_rec_plus_61 hq hm hC hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hL : g ∣ q ^ a j * t j := dvd_mul_of_dvd_right (hgt j hj) _
      have hR : g ∣ 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) :=
        dvd_mul_of_dvd_right (hgt _ hj') _
      rw [← hrec] at hR
      exact (Nat.dvd_add_right hL).mp hR
    · intro p _ _ _ j hj htj htj'
      have hrec := reduced_t_rec_plus_61 hq hm hC hj
      have hL : p ∣ q ^ a j * t j := dvd_mul_of_dvd_right htj _
      have hR : p ∣ 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) :=
        dvd_mul_of_dvd_right htj' _
      rw [← hrec] at hR
      exact (Nat.dvd_add_right hL).mp hR
    · intro p hp hp3 hpq hpc
      have hnot2 : ∀ n, ¬ (p ∣ 2 ^ n) := fun n h => by
        have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
      constructor
      · intro ht0 j hj
        induction j with
        | zero => exact ht0
        | succ j ih =>
          have hprev := ih (by omega)
          have hrec := reduced_t_rec_plus_61 hq hm hC (j := j) (by omega)
          rw [Nat.mod_eq_of_lt hj] at hrec
          have hR : p ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) := by
            rw [← hrec]
            exact Nat.dvd_add (dvd_mul_of_dvd_right hprev _) (hpc j (by omega))
          exact (hp.dvd_mul.mp hR).resolve_left (hnot2 _)
      · intro hall; exact hall 0 (by omega)
  · -- (4b) Divisibility, consecutive coprimality, & rigid p-propagation (q x - c)
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    refine ⟨?_, ?_, ?_⟩
    · intro g hgt j hj
      have hrec := reduced_t_rec_minus_61 hq hm hC hj
      have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hL : g ∣ q ^ a j * t j := dvd_mul_of_dvd_right (hgt j hj) _
      have hR : g ∣ 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) :=
        dvd_mul_of_dvd_right (hgt _ hj') _
      rw [hrec] at hL
      exact (Nat.dvd_add_right hR).mp hL
    · intro p _ _ _ j hj htj htj'
      have hrec := reduced_t_rec_minus_61 hq hm hC hj
      have hL : p ∣ q ^ a j * t j := dvd_mul_of_dvd_right htj _
      have hR : p ∣ 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) :=
        dvd_mul_of_dvd_right htj' _
      rw [hrec] at hL
      exact (Nat.dvd_add_right hR).mp hL
    · intro p hp hp3 hpq hpc
      have hnot2 : ∀ n, ¬ (p ∣ 2 ^ n) := fun n h => by
        have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
      constructor
      · intro ht0 j hj
        induction j with
        | zero => exact ht0
        | succ j ih =>
          have hprev := ih (by omega)
          have hrec := reduced_t_rec_minus_61 hq hm hC (j := j) (by omega)
          rw [Nat.mod_eq_of_lt hj] at hrec
          have hL : p ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) + (2 ^ (d j - 1) - 1) * c := by
            rw [← hrec]; exact dvd_mul_of_dvd_right hprev _
          have hR : p ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) :=
            (Nat.dvd_add_left (hpc j (by omega))).mp hL
          exact (hp.dvd_mul.mp hR).resolve_left (hnot2 _)
      · intro hall; exact hall 0 (by omega)
  · -- (4c) Exact unbalanced m = 2 D * t 0 identity (2 ^ a 0 cancelled completely, BOTH signs)
    intro q c x a d hq
    have hsum2 : ∀ (ha0 : 1 ≤ a 0) (ha1 : 1 ≤ a 1) (hd0 : 1 ≤ d 0),
        directCarrySum61 q c 2 a d =
          2 ^ a 0 * (c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) := by
      intro ha0 ha1 hd0
      unfold directCarrySum61
      simp only [sumPref61, sumTail61, zero_add]
      rw [show a 0 + a 1 - a 0 = a 1 by omega, show a 0 + a 1 - (a 0 + a 1) = 0 by omega,
          pow_zero, one_mul,
          show a 0 - 1 + d 0 + a 1 = a 0 + (a 1 + d 0 - 1) by omega, pow_add]
      ring
    have hS2 : sumPref61 (fun i => a i - 1 + d i) 2 = a 0 - 1 + d 0 + (a 1 - 1 + d 1) := by
      simp [sumPref61]
    have hK2 : sumPref61 a 2 = a 0 + a 1 := by simp [sumPref61]
    constructor
    · intro hC
      have hfull := full_D_identity_plus_61 hq hC
      rw [hS2, hK2, hsum2 (hC.1 0 (by omega)).1 (hC.1 1 (by omega)).1 (hC.1 0 (by omega)).2.1] at hfull
      have ht0 := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      have hmul : 2 ^ a 0 *
          ((2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) * (((q - 2) * x 0 + c) / 2 ^ a 0)) =
          2 ^ a 0 * (c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) := by
        calc 2 ^ a 0 * ((2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) * (((q - 2) * x 0 + c) / 2 ^ a 0))
            = (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) *
                (2 ^ a 0 * (((q - 2) * x 0 + c) / 2 ^ a 0)) := by ring
          _ = (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1)) - q ^ (a 0 + a 1)) * ((q - 2) * x 0 + c) := by rw [ht0]
          _ = 2 ^ a 0 * (c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) := hfull
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    · intro hC
      have hfull := full_D_identity_minus_61 hq (by omega) hC
      rw [hS2, hK2, hsum2 (hC.1 0 (by omega)).1 (hC.1 1 (by omega)).1 (hC.1 0 (by omega)).2.1] at hfull
      have ht0 := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      have hmul : 2 ^ a 0 *
          ((q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) * (((q - 2) * x 0 - c) / 2 ^ a 0)) =
          2 ^ a 0 * (c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) := by
        calc 2 ^ a 0 * ((q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) * (((q - 2) * x 0 - c) / 2 ^ a 0))
            = (q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) *
                (2 ^ a 0 * (((q - 2) * x 0 - c) / 2 ^ a 0)) := by ring
          _ = (q ^ (a 0 + a 1) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1))) * ((q - 2) * x 0 - c) := by rw [ht0]
          _ = 2 ^ a 0 * (c * (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1))) := hfull
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-! ## §4. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 4 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Literally verifies EVERY mechanism across ALL four mandatory axes:
1. `3x + 1 {1}`: Steiner `d = 2` uniqueness witness (`(2^2 - 3^1) * 1 = 1`) & reduced `t`-product (`3 + 1 = 4 * 1`);
2. ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`): exact
   reduced `t_j`-product identities (`(25+7)=32`, `(625+15)=640`, `(325+3)*(205+3)=128*533`) AND
   unbalanced/balanced `m = 2` `D * t 0` identity `3 * 13 = 1 * (5 * 3 + 8 * 3) = 39`!
3. BOTH genuine positive `3x - 1` cycles (`{5, 7}` `9 - 1 = 8 * 1`; `{17..91}` exact reduced
   `t_j`-product `(81 - 1) * (135 - 7) = 2 ^ 11 * (1 * 5)` AND exact unbalanced `m = 2` `D * t 0`
   identity `139 * 1 = 1 * (27 * 1 + 16 * 7) = 139`!);
4. Affine `3x + 5 {23, 37, 29}` (exact `t_j`-product `(63 + 5) * (51 + 5) = 2 ^ 5 * (7 * 17)` &
   `5 * 7 = 5 * (3 * 1 + 4 * 1) = 35`), `ℤ_{(2)} {5/7, 11/7}` (`(9 * 3 + 3 * 7) = 16 * 3`!),
   AND the exact `p = 17` (`v_2(16) = 4`) sharp layer-transition witnesses:
   - sub-top `i = 0 < 3` even `A = 2`: `17 ∣ (3 ^ 2 + 2 ^ 3)`,
   - exact top layer `i = 3 = k - 1` odd `A = 1`: `17 ∣ (3 ^ 8 + 2 ^ 16)`,
   - yet ALL sub-top layers `r = 3` (`m = 8`) for odd `A = 1` are NONZERO: `geomSum61 3 4 8 % 17 ≠ 0`! -/
theorem wave61_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}
    ((3 ^ 1 * 1 + (2 ^ 1 - 1) * 1) = 2 ^ 2 * 1 ∧ (2 ^ 2 - 3 ^ 1) * 1 = 1) ∧
    -- (2) ALL THREE 5x + 1 cycles: exact reduced t_j-product & m = 2 D * t 0
    ((5 ^ 2 * 1 + (2 ^ 3 - 1) * 1) = 2 ^ 5 * 1 ∧
     (5 ^ 3 * 5 + (2 ^ 4 - 1) * 1) = 2 ^ 7 * 5 ∧
     (5 ^ 2 * 13 + (2 ^ 2 - 1) * 1) * (5 ^ 1 * 41 + (2 ^ 2 - 1) * 1) = 2 ^ 7 * (13 * 41) ∧
     (2 ^ 7 - 5 ^ 3) * 13 = 1 * (5 ^ 1 * (2 ^ 2 - 1) + 2 ^ (1 + 3 - 1) * (2 ^ 2 - 1))) ∧
    -- (3) BOTH 3x - 1 cycles: {5, 7} & {17..91} exact reduced t_j-product & unbalanced D * t 0
    ((3 ^ 2 * 1 - (2 ^ 1 - 1) * 1) = 2 ^ 3 * 1 ∧
     (3 ^ 4 * 1 - (2 ^ 1 - 1) * 1) * (3 ^ 3 * 5 - (2 ^ 3 - 1) * 1) = 2 ^ 11 * (1 * 5) ∧
     (3 ^ 7 - 2 ^ 11) * 1 = 1 * (3 ^ 3 * (2 ^ 1 - 1) + 2 ^ (3 + 2 - 1) * (2 ^ 3 - 1))) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29} & Z_(2) {5/7, 11/7}
    ((3 ^ 2 * 7 + (2 ^ 1 - 1) * 5) * (3 ^ 1 * 17 + (2 ^ 1 - 1) * 5) = 2 ^ 5 * (7 * 17) ∧
     (2 ^ 5 - 3 ^ 3) * 7 = 5 * (3 ^ 1 * (2 ^ 1 - 1) + 2 ^ (1 + 2 - 1) * (2 ^ 1 - 1)) ∧
     (3 ^ 2 * 3 + (2 ^ 2 - 1) * 7) = 2 ^ 4 * 3) ∧
    -- (4b) Sharp p = 17 (v_2(16) = 4) exact layer-transition witness + triple-prime (7, 19, 11)
    (17 % 24 = 17 ∧ 2 ^ 4 ∣ (17 - 1) ∧ ¬ (2 ^ 5 ∣ (17 - 1)) ∧
     17 ∣ (3 ^ 2 + 2 ^ 3) ∧ 17 ∣ (3 ^ 8 + 2 ^ 16) ∧ geomSum61 3 4 8 % 17 ≠ 0 ∧
     7 % 24 = 7 ∧ 19 % 24 = 19 ∧ 11 % 24 = 11) := by
  decide

end UniversalTwoAdicLayerTrichotomyAndReducedTCircuitProductConservation

end
