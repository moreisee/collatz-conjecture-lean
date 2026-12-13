module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General Prime `v_r(p - 1)` `r^i`-Layer Character Trichotomy, Cubic & Quintic `p ≡ 1 (mod r)`
# Unconditional Annihilations, & Reduced `t_j` Harmonic / AM–GM Duality (Zero-PNT)

100% pure-theory (`ℕ / ℤ / ℚ / ZMod`), zero-census, zero-table, zero-`ℝ`, zero-`Collatz/`-dependency
module establishing four foundational laws across ALL primes `r`, ALL odd `q ≥ 3`, ALL `c ≥ 1`,
ALL `m ≥ 1`, and BOTH signs (`q x + c` and `q x - c`):

1. **Exact `v_r(p - 1)` `r^i`-Layer Character Trichotomy**
   (`exact_vr_pred_r_pow_layer_character_trichotomy`):
   For EVERY prime `r`, EVERY prime `p ≠ r`, EVERY `k : ℕ` with `r ^ k ∣ (p - 1)` and
   `¬ (r ^ (k + 1) ∣ (p - 1))`, EVERY nonzero `z : ZMod p`, and EVERY `i : ℕ`:
   if `z ^ (r ^ (i + 1)) = 1` and `z ^ (r ^ i) ≠ 1` (the exact vanishing condition for the `i`-th
   cyclotomic layer `geomSum62 (u^(r^i)) (v^(r^i)) r`), then:
   - **`i < k`** (ALL layers `i ≥ k` are IMPOSSIBLE — at `k = 0` recovering all `(r - 2)/(r - 1)`
     `p ≢ 1 (mod r)` kills at one stroke, and for every `k ≥ 1` killing all layers `i ≥ k`!),
   - **Top layer `i = k - 1` (`1 ≤ k`)**: `z ^ ((p - 1) / r) ≠ 1` AND `¬ ∃ w : ZMod p, w ^ r = z`
     (`z` is a strict `r`-th power non-residue in `(ZMod p)ˣ`!),
   - **Sub-top layers `i < k - 1`**: `z ^ ((p - 1) / r) = 1`!

2. **Universal `r`-th Power Residue, Odd `r`-th Power `q = b ^ r`, Cubic (`r = 3`), & Quintic
   (`r = 5`) `p ≡ 1 (mod r)` Balanced-Circuit Annihilations**
   (`universal_general_prime_r_adic_and_cubic_quintic_balanced_circuit_annihilations`):
   - **Universal `r`-th Power Residue Unconditional Annihilation (`∀` prime `r`, `∀` odd `q, c, s`)**:
     for EVERY prime `p ≠ r` (`p ∤ 2 q`) with EITHER `¬ (r ∣ p - 1)` OR (`v_r(p - 1) = 1` AND
     `(q : ZMod p)^((p - 1) / r) = 1 ∧ (2 : ZMod p)^((p - 1) / r) = 1`), EVERY balanced
     `(t * r ^ s)`-wave circuit (`Nat.Coprime t (p - 1), ¬ (p ∣ t)`) of `q x ± c` satisfies
     **`p ∣ D ⇒ p ∣ c * (2 ^ (d - 1) - 1)`**!
   - **Odd `r`-th Power `q = b ^ r` Collapse**: `v_r(p - 1) = 1 ∧ (2 : ZMod p)^((p - 1) / r) = 1`
     kills ALL balanced `(t * r ^ s)`-wave circuits!
   - **Complete Cubic (`r = 3`, `p ≡ 1 mod 3`) Classification + Instant Cubic Double-Prime Kill**:
     `v_3(p - 1) = 1` forces `3 ∤ A` (`c_2 = 1, c_q ≠ 1`, e.g. `p = 31, 43`), `3 ∤ (A - 1 + d)`
     (`c_2 ≠ 1, c_q = 1`), or `3 ∤ (d - 1)` (`c_2 = c_q ≠ 1`, e.g. `p = 13, 79, 97`) for ALL `m = 3 ^ s`;
     `3 ^ (s + 1) ∣ (p - 1)` with `c_2 = c_q ≠ 1` (e.g. `p = 19, 199` at `s = 1`) forces `3 ∣ (d - 1)`;
     hence **`p_1 * p_2 ∣ D`** (`13 * 19 ∣ D` at `m = 3`) gives an instant cubic double-prime kill!
   - **First-Ever `p ≡ 1 (mod r)` Unconditional Infinite Kills on `3x ± 1`**:
     **`p = 439, 499`** (`v_3 = 1`, cubic) kill ALL balanced `3 ^ s`-wave circuits (`∀ s : ℕ`) and
     **`p = 431`** (`v_5 = 1`, quintic) kills ALL balanced `5 ^ s`-wave circuits (`∀ s : ℕ`)!

3. **Reduced `t_j`-Circuit Higher-Order Conservation: All-`m` & Unbalanced `m = 3` `D * t 0`
   Identities, Exact Pure-`ℚ` Two-Sided Harmonic / AM–GM Sandwich, & Simultaneous `(2, q)`-Adic Locks**
   (`universal_reduced_t_all_m_and_m3_D_identities_harmonic_amgm_sandwich_and_two_q_adic_locks`):
   - All-`m` reduced `D * t 0` identity (`2 ^ a 0` cancelled completely from EVERY term!) + explicit
     unbalanced `m = 3` `D * t 0` identity (BOTH `q x + c` & `q x - c`);
   - Exact pure-`ℚ` two-sided Harmonic / AM–GM sandwich (`H := ∑_{j < m} ((2^(d j - 1) - 1) * c : ℚ) / (q ^ a j * t j)`,
     proved via self-contained pure-`ℚ` Cauchy backward-induction AM–GM with ZERO `ℝ`!):
     * `q x + c`: **`1 + H ≤ (2 ^ S : ℚ) / (q ^ K : ℚ) ≤ (1 + H / m) ^ m`**;
     * `q x - c`: **`1 - H ≤ (2 ^ S : ℚ) / (q ^ K : ℚ) ≤ (1 - H / m) ^ m`**;
   - Simultaneous `(2, q)`-adic `t_j` valuation locks: exact `v_2 = d j - 1 + a j'` on the reduced
     recurrence, exact `p ^ r ∣ t j' ↔ p ^ r ∣ (2 ^ (d j - 1) - 1)` (`∀ p ∣ q, p ∤ c, r ≤ a j`),
     exact `q ^ a j` divisibility lock, & rigid `p ^ e`-valuation propagation (`p ∤ 2 q`).

4. **Mandatory 4-Way Sharp Falsification** (`wave62_mandatory_four_way_sharp_falsification`, `decide`,
   `0` non-standard assumptions): verifies EVERY mechanism across `3x + 1 {1}`, ALL THREE `5x + 1`
   cycles, BOTH `3x - 1` cycles, affine `3x + 5 {23, 37, 29}`, `ℤ_{(2)} {5/7, 11/7}`, exact
   unbalanced `m = 3` algebra, sharp two-sided Harmonic / AM–GM inequalities, and explicit cubic
   (`p = 439, 499, 13, 19, 31`) & quintic (`p = 431`) witnesses!
-/

namespace UniversalGeneralPrimeRAdicLayerTrichotomyAndReducedTHarmonicAMGMDuality

/-! ## §0. Core Definitions -/

/-- Prefix sum `∑_{j < n} f j` over `ℕ`. -/
def sumPref62 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref62 f n + f n

/-- Tail sum `∑_{k ≤ i < m} f i` over `ℕ`. -/
def sumTail62 (f : ℕ → ℕ) (k m : ℕ) : ℕ :=
  sumPref62 f m - sumPref62 f k

/-- Prefix product `∏_{j < n} f j` over `ℕ`. -/
def prodPref62 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref62 f n * f n

/-- Prefix sum `∑_{j < n} f j` over `ℚ`. -/
def sumPrefQ62 (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumPrefQ62 f n + f n

/-- Prefix product `∏_{j < n} f j` over `ℚ`. -/
def prodPrefQ62 (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => prodPrefQ62 f n * f n

/-- Homogeneous geometric sum `G(m, u, v) = ∑_{j < m} u ^ (m - 1 - j) * v ^ j`. -/
def geomSum62 (u v : ℕ) (m : ℕ) : ℕ :=
  sumPref62 (fun j => u ^ (m - 1 - j) * v ^ j) m

/-- Recursive direct-sum carry numerator for `m` heterogeneous waves of `q x ± c`. -/
def directCarryRec62 (q c : ℕ) (a d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      q ^ a n * directCarryRec62 q c a d n +
        2 ^ (sumPref62 (fun i => a i - 1 + d i) n + a n) * (2 ^ (d n - 1) - 1) * c

/-- Closed-form direct-sum carry numerator for `m` heterogeneous waves of `q x ± c`. -/
def directCarrySum62 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ :=
  sumPref62
    (fun j =>
      q ^ sumTail62 a (j + 1) m *
        (2 ^ (sumPref62 (fun i => a i - 1 + d i) j + a j) * (2 ^ (d j - 1) - 1) * c))
    m

/-- Reduced `2 ^ a 0`-cancelled direct-sum carry numerator (`D * t 0`). -/
def reducedCarrySum62 (q c m : ℕ) (a d : ℕ → ℕ) : ℕ :=
  sumPref62
    (fun j =>
      q ^ sumTail62 a (j + 1) m *
        (2 ^ (sumPref62 (fun i => a i - 1 + d i) j + a j - a 0) * (2 ^ (d j - 1) - 1) * c))
    m

/-- Reduced `t_j` harmonic sum `H = ∑_{j < m} ((2 ^ (d j - 1) - 1) * c : ℚ) / (q ^ a j * t j)`. -/
def reducedHarmonicSum62 (q c m : ℕ) (a d t : ℕ → ℕ) : ℚ :=
  sumPrefQ62 (fun j => (((2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) / ((q ^ a j * t j : ℕ) : ℚ)) m

/-- Heterogeneous `m`-wave circuit for `q x + c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitPlus62 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Heterogeneous `m`-wave circuit for `q x - c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitMinus62 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
      q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-! ## §0b. Private Helpers: `ℕ` Sums, Products, `geomSum62`, & `r`-Adic Factorization -/

private theorem sumPref62_mono (f : ℕ → ℕ) : ∀ {a b}, a ≤ b → sumPref62 f a ≤ sumPref62 f b := by
  intro a b hab
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [sumPref62]
    omega

private theorem sumPref62_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref62 f n = sumPref62 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref62]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref62_const (c : ℕ) : ∀ n, sumPref62 (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [sumPref62]
  | succ n ih => simp only [sumPref62, ih, Nat.succ_mul]

private theorem sumPref62_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ n, sumPref62 (fun j => c * f j) n = c * sumPref62 f n := by
  intro n
  induction n with
  | zero => simp [sumPref62]
  | succ n ih => simp only [sumPref62, ih]; ring

private theorem prodPref62_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodPref62 f n = prodPref62 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [prodPref62]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem prodPref62_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref62 (fun j => f j * g j) n = prodPref62 f n * prodPref62 g n := by
  intro n
  induction n with
  | zero => simp [prodPref62]
  | succ n ih => simp only [prodPref62, ih]; ring

private theorem prodPref62_pow (b : ℕ) (f : ℕ → ℕ) :
    ∀ n, prodPref62 (fun j => b ^ f j) n = b ^ sumPref62 f n := by
  intro n
  induction n with
  | zero => simp [prodPref62, sumPref62]
  | succ n ih => simp only [prodPref62, sumPref62, ih, pow_add]

private theorem prodPref62_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref62 (fun j => f ((j + 1) % m)) m = prodPref62 f m := by
  have haux : ∀ k < m, prodPref62 (fun j => f ((j + 1) % m)) k * f 0 = prodPref62 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [prodPref62]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      simp only [prodPref62]
      rw [Nat.mod_eq_of_lt hk]
      calc prodPref62 (fun j => f ((j + 1) % m)) k * f (k + 1) * f 0
          = prodPref62 (fun j => f ((j + 1) % m)) k * f 0 * f (k + 1) := by ring
        _ = prodPref62 f (k + 1) * f (k + 1) := by rw [hprev]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [prodPref62, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem sumPref62_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref62 (fun j => f ((j + 1) % m)) m = sumPref62 f m := by
  have haux : ∀ k < m, sumPref62 (fun j => f ((j + 1) % m)) k + f 0 = sumPref62 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [sumPref62]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      change sumPref62 (fun j => f ((j + 1) % m)) k + f ((k + 1) % m) + f 0 =
        sumPref62 f (k + 1) + f (k + 1)
      rw [Nat.mod_eq_of_lt hk]
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [sumPref62, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem pow_le_pow_left_62 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih h

private theorem pow_odd_mod_two_62 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_62 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem nat_coprime_two_pow_odd_62 {b : ℕ} (hb : b % 2 = 1) (e : ℕ) :
    Nat.Coprime (2 ^ e) b := by
  have h2b : Nat.Coprime 2 b := by
    rw [Nat.Coprime, Nat.gcd_rec, hb]; rfl
  exact h2b.pow_left e

private theorem geomSum62_zero (u v : ℕ) : geomSum62 u v 0 = 0 := rfl

private theorem geomSum62_one (u v : ℕ) : geomSum62 u v 1 = 1 := by
  simp [geomSum62, sumPref62]

private theorem geomSum62_succ (u v m : ℕ) :
    geomSum62 u v (m + 1) = u * geomSum62 u v m + v ^ m := by
  unfold geomSum62
  simp only [sumPref62, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [← sumPref62_mul_left u]
  apply sumPref62_congr
  intro j hj
  have hexp : m - j = (m - 1 - j) + 1 := by omega
  rw [hexp, pow_succ]; ring

private theorem geomSum62_add (u v n : ℕ) :
    ∀ a, geomSum62 u v (n + a) = u ^ a * geomSum62 u v n + v ^ n * geomSum62 u v a := by
  intro a
  induction a with
  | zero => simp [geomSum62_zero]
  | succ a ih =>
    rw [show n + (a + 1) = (n + a) + 1 by omega, geomSum62_succ, ih, geomSum62_succ, pow_add,
      pow_succ]
    ring

private theorem geomSum62_mul (u v a : ℕ) :
    ∀ b, geomSum62 u v (a * b) = geomSum62 u v a * geomSum62 (u ^ a) (v ^ a) b := by
  intro b
  induction b with
  | zero => simp [geomSum62_zero]
  | succ b ih =>
    rw [Nat.mul_succ, geomSum62_add, ih, geomSum62_succ, ← pow_mul]
    ring

private theorem geomSum62_prime_pow (u v r : ℕ) :
    ∀ s, geomSum62 u v (r ^ s) = prodPref62 (fun i => geomSum62 (u ^ (r ^ i)) (v ^ (r ^ i)) r) s := by
  intro s
  induction s with
  | zero => simp [geomSum62_one, prodPref62]
  | succ s ih =>
    rw [pow_succ, geomSum62_mul, ih]
    simp only [prodPref62]

private theorem geomSum62_mul_prime_pow (u v t r s : ℕ) :
    geomSum62 u v (t * r ^ s) =
      geomSum62 u v t * prodPref62 (fun i => geomSum62 ((u ^ t) ^ (r ^ i)) ((v ^ t) ^ (r ^ i)) r) s := by
  rw [geomSum62_mul, geomSum62_prime_pow]

private theorem geomSum62_zmod_telescope {p : ℕ} (u v : ℕ) :
    ∀ m, (((u : ZMod p) - (v : ZMod p)) * (geomSum62 u v m : ZMod p)) =
      (u : ZMod p) ^ m - (v : ZMod p) ^ m := by
  intro m
  induction m with
  | zero => simp [geomSum62_zero]
  | succ m ih =>
    rw [geomSum62_succ]
    push_cast
    calc ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) * (geomSum62 u v m : ZMod p) + (v : ZMod p) ^ m)
        = (u : ZMod p) * (((u : ZMod p) - (v : ZMod p)) * (geomSum62 u v m : ZMod p)) +
            ((u : ZMod p) - (v : ZMod p)) * (v : ZMod p) ^ m := by ring
      _ = (u : ZMod p) * ((u : ZMod p) ^ m - (v : ZMod p) ^ m) +
            ((u : ZMod p) - (v : ZMod p)) * (v : ZMod p) ^ m := by rw [ih]
      _ = (u : ZMod p) ^ (m + 1) - (v : ZMod p) ^ (m + 1) := by ring

private theorem geomSum62_zmod_eq_diag {p : ℕ} {u v : ℕ} (huv : (u : ZMod p) = (v : ZMod p)) :
    ∀ m, (geomSum62 u v (m + 1) : ZMod p) = ((m + 1 : ℕ) : ZMod p) * (u : ZMod p) ^ m := by
  intro m
  induction m with
  | zero => simp [geomSum62_one]
  | succ m ih =>
    rw [geomSum62_succ]
    push_cast
    rw [ih, ← huv]
    push_cast
    ring

private theorem zmod_pow_gcd_eq_one_62 {p : ℕ} [Fact p.Prime] {z : ZMod p} :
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

private theorem geomSum62_not_dvd_of_coprime_pred_62 {p m u v : ℕ}
    (hp : Nat.Prime p) (hm : 1 ≤ m) (hcop : Nat.Coprime m (p - 1))
    (hpm : ¬ (p ∣ m)) (hpu : ¬ (p ∣ u)) (hpv : ¬ (p ∣ v)) :
    ¬ (p ∣ geomSum62 u v m) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hG0 : (geomSum62 u v m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have htel := geomSum62_zmod_telescope (p := p) u v m
  rw [hG0, mul_zero] at htel
  have hpow : (u : ZMod p) ^ m = (v : ZMod p) ^ m := sub_eq_zero.mp htel.symm
  have hu0 : (u : ZMod p) ≠ 0 := fun h => hpu ((ZMod.natCast_eq_zero_iff u p).mp h)
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  set z : ZMod p := (u : ZMod p) * (v : ZMod p)⁻¹
  have hz0 : z ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hzm : z ^ m = 1 := by
    rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero m hv0)]
  have hzflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  have hzgcd : z ^ Nat.gcd m (p - 1) = 1 := zmod_pow_gcd_eq_one_62 (p - 1) m hzm hzflt
  rw [hcop.gcd_eq_one, pow_one] at hzgcd
  have huv : (u : ZMod p) = (v : ZMod p) := by
    calc (u : ZMod p) = z * (v : ZMod p) := by rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      _ = 1 * (v : ZMod p) := by rw [hzgcd]
      _ = (v : ZMod p) := one_mul _
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hdiag := geomSum62_zmod_eq_diag huv m'
  rw [hG0] at hdiag
  rcases mul_eq_zero.mp hdiag.symm with hm0 | hup0
  · exact hpm ((ZMod.natCast_eq_zero_iff (m' + 1) p).mp hm0)
  · exact pow_ne_zero m' hu0 hup0

private theorem prime_dvd_prodPref62_iff {p : ℕ} (hp : Nat.Prime p) (f : ℕ → ℕ) :
    ∀ n, p ∣ prodPref62 f n ↔ ∃ i < n, p ∣ f i := by
  intro n
  induction n with
  | zero =>
    simp only [prodPref62, Nat.not_lt_zero, false_and, exists_false, iff_false]
    intro h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
  | succ n ih =>
    simp only [prodPref62, hp.dvd_mul, ih]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, by omega, hfi⟩
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases hin : i = n
      · subst hin; exact Or.inr hfi
      · exact Or.inl ⟨i, by omega, hfi⟩

private theorem prime_adic_valuation_exists_62 {r : ℕ} (hr : Nat.Prime r) :
    ∀ n ≥ 1, ∃ k, r ^ k ∣ n ∧ ¬ (r ^ (k + 1) ∣ n) := by
  have hr2 : 2 ≤ r := hr.two_le
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : r ∣ n
    · obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hqlt : q < n := by nlinarith
      obtain ⟨k, hk1, hk2⟩ := ih q hqlt hq1
      refine ⟨k + 1, ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hk1
        refine ⟨w, ?_⟩
        rw [hq, hw, pow_succ', mul_assoc]
      · intro h
        obtain ⟨w, hw⟩ := h
        apply hk2
        rw [hq, pow_succ', mul_assoc] at hw
        exact ⟨w, Nat.eq_of_mul_eq_mul_left (by omega) hw⟩
    · refine ⟨0, by simp, ?_⟩
      simpa only [zero_add, pow_one] using hdvd

private theorem directCarryRec62_eq_directCarrySum62 (q c : ℕ) (a d : ℕ → ℕ) :
    ∀ m, directCarryRec62 q c a d m = directCarrySum62 q c m a d := by
  intro m
  induction m with
  | zero => simp [directCarryRec62, directCarrySum62, sumPref62]
  | succ m ih =>
    unfold directCarrySum62
    simp only [directCarryRec62, sumPref62, ih, directCarrySum62]
    have htail_last : sumTail62 a (m + 1) (m + 1) = 0 := by
      unfold sumTail62; exact Nat.sub_self _
    rw [htail_last, pow_zero, one_mul]
    congr 1
    rw [← sumPref62_mul_left (q ^ a m)]
    apply sumPref62_congr
    intro j hj
    have htail_step : sumTail62 a (j + 1) (m + 1) = a m + sumTail62 a (j + 1) m := by
      unfold sumTail62
      have hle : sumPref62 a (j + 1) ≤ sumPref62 a m := sumPref62_mono a (by omega)
      change sumPref62 a m + a m - sumPref62 a (j + 1) = a m + (sumPref62 a m - sumPref62 a (j + 1))
      omega
    rw [htail_step, pow_add]; ring

private theorem one_line_conservation_plus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus62 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_62 (by omega) (a j)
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

private theorem one_line_conservation_minus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus62 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) := by
  rcases hC.1 j hj with ⟨ha, hd, _, _, hcx⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hcx' : c ≤ (q - 2) * x ((j + 1) % m) := (hC.1 _ hj').2.2.2.2
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_62 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [hcx, hcx', h2q, h1d] at hW ⊢
  have h2z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ a j : ℤ) * (2 ^ (d j - 1) : ℤ) := by
    exact_mod_cast h2split
  rw [h2z] at hW ⊢
  linarith

private theorem direct_prefix_plus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus62 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref62 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) + c) =
        q ^ sumPref62 a n * ((q - 2) * x 0 + c) + directCarryRec62 q c a d n := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref62, directCarryRec62]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_plus_62 hq hC hnm
    simp only [sumPref62, directCarryRec62]
    rw [pow_add 2 (sumPref62 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref62 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref62 a n) (a n)]
    calc 2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) + c)
        = 2 ^ sumPref62 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) + c)) := by ring
      _ = 2 ^ sumPref62 (fun i => a i - 1 + d i) n *
            (q ^ a n * ((q - 2) * x n + c) + 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref62 (fun i => a i - 1 + d i) n * ((q - 2) * x n + c)) +
            2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by ring
      _ = q ^ a n * (q ^ sumPref62 a n * ((q - 2) * x 0 + c) + directCarryRec62 q c a d n) +
            2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c := by
          rw [hprev]
      _ = q ^ sumPref62 a n * q ^ a n * ((q - 2) * x 0 + c) +
            (q ^ a n * directCarryRec62 q c a d n +
              2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c) := by
          ring

private theorem direct_prefix_minus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus62 q c m x a d) :
    ∀ n ≤ m,
      2 ^ sumPref62 (fun i => a i - 1 + d i) n * ((q - 2) * x (n % m) - c) +
          directCarryRec62 q c a d n =
        q ^ sumPref62 a n * ((q - 2) * x 0 - c) := by
  intro n
  induction n with
  | zero => intro _; simp [sumPref62, directCarryRec62]
  | succ n ih =>
    intro hle
    have hnm : n < m := by omega
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnm] at hprev
    have hstep := one_line_conservation_minus_62 hq hm hC hnm
    simp only [sumPref62, directCarryRec62]
    rw [pow_add 2 (sumPref62 (fun i => a i - 1 + d i) n) (a n - 1 + d n),
        pow_add 2 (sumPref62 (fun i => a i - 1 + d i) n) (a n),
        pow_add q (sumPref62 a n) (a n)]
    calc 2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ (a n - 1 + d n) *
            ((q - 2) * x ((n + 1) % m) - c) +
          (q ^ a n * directCarryRec62 q c a d n +
            2 ^ sumPref62 (fun i => a i - 1 + d i) n * 2 ^ a n * (2 ^ (d n - 1) - 1) * c)
        = 2 ^ sumPref62 (fun i => a i - 1 + d i) n *
            (2 ^ (a n - 1 + d n) * ((q - 2) * x ((n + 1) % m) - c) +
              2 ^ a n * (2 ^ (d n - 1) - 1) * c) +
          q ^ a n * directCarryRec62 q c a d n := by ring
      _ = 2 ^ sumPref62 (fun i => a i - 1 + d i) n * (q ^ a n * ((q - 2) * x n - c)) +
          q ^ a n * directCarryRec62 q c a d n := by rw [hstep]
      _ = q ^ a n * (2 ^ sumPref62 (fun i => a i - 1 + d i) n * ((q - 2) * x n - c) +
            directCarryRec62 q c a d n) := by ring
      _ = q ^ a n * (q ^ sumPref62 a n * ((q - 2) * x 0 - c)) := by rw [hprev]
      _ = q ^ sumPref62 a n * q ^ a n * ((q - 2) * x 0 - c) := by ring

private theorem full_D_identity_plus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus62 q c m x a d) :
    (2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) * ((q - 2) * x 0 + c) =
      directCarrySum62 q c m a d := by
  have hfull := direct_prefix_plus_62 hq hC m le_rfl
  rw [Nat.mod_self, directCarryRec62_eq_directCarrySum62] at hfull
  rw [Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add' hfull

private theorem full_D_identity_minus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus62 q c m x a d) :
    (q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) * ((q - 2) * x 0 - c) =
      directCarrySum62 q c m a d := by
  have hfull := direct_prefix_minus_62 hq hm hC m le_rfl
  rw [Nat.mod_self, directCarryRec62_eq_directCarrySum62] at hfull
  rw [Nat.sub_mul]
  exact Nat.sub_eq_of_eq_add' hfull.symm

private theorem balanced_D_identity_62 {q c m A d : ℕ} {x a dseq : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hbal : ∀ j < m, a j = A ∧ dseq j = d) :
    (HetWaveCircuitPlus62 q c m x a dseq →
      (2 ^ (m * (A - 1 + d)) - q ^ (m * A)) * ((q - 2) * x 0 + c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum62 (q ^ A) (2 ^ (A - 1 + d)) m) ∧
    (HetWaveCircuitMinus62 q c m x a dseq →
      (q ^ (m * A) - 2 ^ (m * (A - 1 + d))) * ((q - 2) * x 0 - c) =
        2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum62 (q ^ A) (2 ^ (A - 1 + d)) m) := by
  have hS : sumPref62 (fun i => a i - 1 + dseq i) m = m * (A - 1 + d) := by
    rw [sumPref62_congr m (fun i hi => by rw [(hbal i hi).1, (hbal i hi).2]), sumPref62_const]
  have hK : sumPref62 a m = m * A := by
    rw [sumPref62_congr m (fun i hi => (hbal i hi).1), sumPref62_const]
  have hG : directCarrySum62 q c m a dseq =
      2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum62 (q ^ A) (2 ^ (A - 1 + d)) m := by
    unfold directCarrySum62 geomSum62
    rw [← sumPref62_mul_left]
    apply sumPref62_congr
    intro j hj
    have hpref_a : ∀ n ≤ m, sumPref62 a n = n * A := fun n hn => by
      rw [sumPref62_congr n (fun i hi => (hbal i (by omega)).1), sumPref62_const]
    have hpref_ad : sumPref62 (fun i => a i - 1 + dseq i) j = j * (A - 1 + d) := by
      rw [sumPref62_congr j (fun i hi => by rw [(hbal i (by omega)).1, (hbal i (by omega)).2]),
          sumPref62_const]
    have htail_eq : sumTail62 a (j + 1) m = (m - 1 - j) * A := by
      unfold sumTail62
      rw [hpref_a m le_rfl, hpref_a (j + 1) (by omega), ← Nat.sub_mul]
      congr 1; omega
    rw [htail_eq, hpref_ad, (hbal j hj).1, (hbal j hj).2, pow_add,
        mul_comm (m - 1 - j) A, pow_mul, mul_comm j (A - 1 + d), pow_mul]
    ring
  constructor
  · intro hC
    have h := full_D_identity_plus_62 hq hC
    rwa [hS, hK, hG] at h
  · intro hC
    have h := full_D_identity_minus_62 hq hm hC
    rwa [hS, hK, hG] at h

private theorem reduced_t_rec_plus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus62 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c :=
    one_line_conservation_plus_62 hq hC hj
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

private theorem reduced_t_rec_minus_62 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus62 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    q ^ a j * t j = 2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) :=
    one_line_conservation_minus_62 hq hm hC hj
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

/-! ## §0c. Private Self-Contained Pure-`ℚ` AM–GM & Bernoulli Helpers (ZERO `ℝ`!) -/

private theorem prime_of_no_small_dvd_62 {p b : ℕ} (hp2 : 2 ≤ p) (hb : p < b * b)
    (h : ∀ d < b, 2 ≤ d → p % d ≠ 0) : Nat.Prime p := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun d hd2 hdp hdvd => ?_⟩
  by_cases hdb : d < b
  · exact h d hdb hd2 (Nat.mod_eq_zero_of_dvd hdvd)
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqb : q < b := by nlinarith
    exact h q hqb hq2 (Nat.mod_eq_zero_of_dvd ⟨d, by linarith⟩)

private theorem zmod_pow_439_499_431_62 :
    ((2 : ZMod 439) ^ 146 = 1 ∧ (3 : ZMod 439) ^ 146 = 1) ∧
    ((2 : ZMod 499) ^ 166 = 1 ∧ (3 : ZMod 499) ^ 166 = 1) ∧
    ((2 : ZMod 431) ^ 86 = 1 ∧ (3 : ZMod 431) ^ 86 = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show (146 : ℕ) = 12 * 12 + 2 by rfl, pow_add, pow_mul]; decide
  · rw [show (146 : ℕ) = 12 * 12 + 2 by rfl, pow_add, pow_mul]; decide
  · rw [show (166 : ℕ) = 13 * 12 + 10 by rfl, pow_add, pow_mul]; decide
  · rw [show (166 : ℕ) = 13 * 12 + 10 by rfl, pow_add, pow_mul]; decide
  · rw [show (86 : ℕ) = 9 * 9 + 5 by rfl, pow_add, pow_mul]; decide
  · rw [show (86 : ℕ) = 9 * 9 + 5 by rfl, pow_add, pow_mul]; decide

private theorem sumPrefQ62_congr {f g : ℕ → ℚ} :
    ∀ n, (∀ j < n, f j = g j) → sumPrefQ62 f n = sumPrefQ62 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPrefQ62]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem prodPrefQ62_congr {f g : ℕ → ℚ} :
    ∀ n, (∀ j < n, f j = g j) → prodPrefQ62 f n = prodPrefQ62 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [prodPrefQ62]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPrefQ62_nonneg {f : ℕ → ℚ} :
    ∀ n, (∀ j < n, 0 ≤ f j) → 0 ≤ sumPrefQ62 f n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hf
    simp only [sumPrefQ62]
    exact add_nonneg (ih (fun j hj => hf j (by omega))) (hf n (Nat.lt_succ_self n))

private theorem prodPrefQ62_nonneg {f : ℕ → ℚ} :
    ∀ n, (∀ j < n, 0 ≤ f j) → 0 ≤ prodPrefQ62 f n := by
  intro n
  induction n with
  | zero => intro _; norm_num [prodPrefQ62]
  | succ n ih =>
    intro hf
    simp only [prodPrefQ62]
    exact mul_nonneg (ih (fun j hj => hf j (by omega))) (hf n (Nat.lt_succ_self n))

private theorem sumPrefQ62_add_split (f : ℕ → ℚ) (n : ℕ) :
    ∀ k, sumPrefQ62 f (n + k) = sumPrefQ62 f n + sumPrefQ62 (fun j => f (n + j)) k := by
  intro k
  induction k with
  | zero => simp [sumPrefQ62]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega]
    simp only [sumPrefQ62, ih]
    ring

private theorem prodPrefQ62_add_split (f : ℕ → ℚ) (n : ℕ) :
    ∀ k, prodPrefQ62 f (n + k) = prodPrefQ62 f n * prodPrefQ62 (fun j => f (n + j)) k := by
  intro k
  induction k with
  | zero => simp [prodPrefQ62]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega]
    simp only [prodPrefQ62, ih]
    ring

private theorem sumPrefQ62_const (c : ℚ) : ∀ n, sumPrefQ62 (fun _ => c) n = (n : ℚ) * c := by
  intro n
  induction n with
  | zero => simp [sumPrefQ62]
  | succ n ih =>
    simp only [sumPrefQ62, ih, Nat.cast_succ]
    ring

private theorem sumPrefQ62_add (f g : ℕ → ℚ) :
    ∀ n, sumPrefQ62 (fun j => f j + g j) n = sumPrefQ62 f n + sumPrefQ62 g n := by
  intro n
  induction n with
  | zero => simp [sumPrefQ62]
  | succ n ih => simp only [sumPrefQ62, ih]; ring

private theorem sumPrefQ62_sub (f g : ℕ → ℚ) :
    ∀ n, sumPrefQ62 (fun j => f j - g j) n = sumPrefQ62 f n - sumPrefQ62 g n := by
  intro n
  induction n with
  | zero => simp [sumPrefQ62]
  | succ n ih => simp only [sumPrefQ62, ih]; ring

private theorem prodPrefQ62_natCast (f : ℕ → ℕ) :
    ∀ n, (prodPref62 f n : ℚ) = prodPrefQ62 (fun j => (f j : ℚ)) n := by
  intro n
  induction n with
  | zero => simp [prodPref62, prodPrefQ62]
  | succ n ih => simp only [prodPref62, prodPrefQ62, Nat.cast_mul, ih]

private theorem prodPrefQ62_div (f g : ℕ → ℚ) :
    ∀ n, prodPrefQ62 (fun j => f j / g j) n = prodPrefQ62 f n / prodPrefQ62 g n := by
  intro n
  induction n with
  | zero => simp [prodPrefQ62]
  | succ n ih =>
    simp only [prodPrefQ62, ih]
    rw [div_mul_div_comm]

private theorem amgm_pow2_62 :
    ∀ k (f : ℕ → ℚ), (∀ j < 2 ^ k, 0 ≤ f j) →
      prodPrefQ62 f (2 ^ k) ≤ (sumPrefQ62 f (2 ^ k) / ((2 ^ k : ℕ) : ℚ)) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp [prodPrefQ62, sumPrefQ62]
  | succ k ih =>
    intro f hf
    set n := 2 ^ k
    have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
    have h2n : 2 ^ (k + 1) = n + n := by rw [pow_succ]; ring
    rw [h2n, prodPrefQ62_add_split, sumPrefQ62_add_split]
    have h1 := ih f (fun j hj => hf j (by omega))
    have h2 := ih (fun j => f (n + j)) (fun j hj => hf (n + j) (by omega))
    set A1 : ℚ := sumPrefQ62 f n / (n : ℚ)
    set A2 : ℚ := sumPrefQ62 (fun j => f (n + j)) n / (n : ℚ)
    have hA1 : 0 ≤ A1 := div_nonneg (sumPrefQ62_nonneg n (fun j hj => hf j (by omega))) (le_of_lt hn_pos)
    have hA2 : 0 ≤ A2 :=
      div_nonneg (sumPrefQ62_nonneg n (fun j hj => hf (n + j) (by omega))) (le_of_lt hn_pos)
    have hP1 : 0 ≤ prodPrefQ62 f n := prodPrefQ62_nonneg n (fun j hj => hf j (by omega))
    have hP2 : 0 ≤ prodPrefQ62 (fun j => f (n + j)) n :=
      prodPrefQ62_nonneg n (fun j hj => hf (n + j) (by omega))
    have hmul : prodPrefQ62 f n * prodPrefQ62 (fun j => f (n + j)) n ≤ (A1 * A2) ^ n := by
      rw [mul_pow]
      exact mul_le_mul h1 h2 hP2 (pow_nonneg hA1 n)
    have h2amgm : A1 * A2 ≤ ((A1 + A2) / 2) ^ 2 := by nlinarith [sq_nonneg (A1 - A2)]
    have hpow : (A1 * A2) ^ n ≤ (((A1 + A2) / 2) ^ 2) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hA1 hA2) h2amgm n
    have havg : (A1 + A2) / 2 =
        (sumPrefQ62 f n + sumPrefQ62 (fun j => f (n + j)) n) / (((n + n : ℕ) : ℚ)) := by
      have hne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
      have hne2 : ((n + n : ℕ) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
      rw [hne2]
      dsimp only [A1, A2]
      field_simp
    have hpow_eq : (((A1 + A2) / 2) ^ 2) ^ n = ((A1 + A2) / 2) ^ (n + n) := by
      rw [← pow_mul, show 2 * n = n + n by omega]
    calc prodPrefQ62 f n * prodPrefQ62 (fun j => f (n + j)) n
        ≤ (A1 * A2) ^ n := hmul
      _ ≤ (((A1 + A2) / 2) ^ 2) ^ n := hpow
      _ = ((A1 + A2) / 2) ^ (n + n) := hpow_eq
      _ = ((sumPrefQ62 f n + sumPrefQ62 (fun j => f (n + j)) n) / ((n + n : ℕ) : ℚ)) ^ (n + n) := by
          rw [havg]

private theorem amgm_step_down_62 {n : ℕ} (hn : 1 ≤ n)
    (hsucc : ∀ g : ℕ → ℚ, (∀ j < n + 1, 0 ≤ g j) →
      prodPrefQ62 g (n + 1) ≤ (sumPrefQ62 g (n + 1) / ((n + 1 : ℕ) : ℚ)) ^ (n + 1)) :
    ∀ f : ℕ → ℚ, (∀ j < n, 0 ≤ f j) →
      prodPrefQ62 f n ≤ (sumPrefQ62 f n / (n : ℚ)) ^ n := by
  intro f hf
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  set μ : ℚ := sumPrefQ62 f n / (n : ℚ)
  have hμ0 : 0 ≤ μ := div_nonneg (sumPrefQ62_nonneg n hf) (le_of_lt hn_pos)
  by_cases hμz : μ = 0
  · have hS0 : sumPrefQ62 f n = 0 := by
      have : sumPrefQ62 f n = μ * (n : ℚ) := by
        dsimp only [μ]; field_simp
      rw [hμz, zero_mul] at this; exact this
    have hf0 : f 0 = 0 := by
      have hsplit : sumPrefQ62 f n = f 0 + sumPrefQ62 (fun j => f (1 + j)) (n - 1) := by
        have := sumPrefQ62_add_split f 1 (n - 1)
        rw [Nat.add_sub_cancel' hn] at this
        simpa [sumPrefQ62] using this
      have hrest : 0 ≤ sumPrefQ62 (fun j => f (1 + j)) (n - 1) :=
        sumPrefQ62_nonneg (n - 1) (fun j hj => hf (1 + j) (by omega))
      have h0 : 0 ≤ f 0 := hf 0 (by omega)
      linarith
    have hP0 : prodPrefQ62 f n = 0 := by
      have hsplit := prodPrefQ62_add_split f 1 (n - 1)
      rw [Nat.add_sub_cancel' hn] at hsplit
      simp only [prodPrefQ62, one_mul, hf0, zero_mul] at hsplit
      exact hsplit
    rw [hP0, hμz]
    exact pow_nonneg le_rfl n
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    set g : ℕ → ℚ := fun j => if j < n then f j else μ
    have hg_nonneg : ∀ j < n + 1, 0 ≤ g j := by
      intro j hj
      dsimp only [g]
      split_ifs with hjn
      · exact hf j hjn
      · exact hμ0
    have hP_g : prodPrefQ62 g (n + 1) = prodPrefQ62 f n * μ := by
      simp only [prodPrefQ62]
      have hgn : g n = μ := by simp [g]
      rw [hgn, prodPrefQ62_congr (g := f) n (fun j hj => by simp [g, hj])]
    have hS_g : sumPrefQ62 g (n + 1) = ((n + 1 : ℕ) : ℚ) * μ := by
      simp only [sumPrefQ62]
      have hgn : g n = μ := by simp [g]
      rw [hgn, sumPrefQ62_congr (g := f) n (fun j hj => by simp [g, hj])]
      have hSf : sumPrefQ62 f n = (n : ℚ) * μ := by
        dsimp only [μ]; field_simp
      rw [hSf]; push_cast; ring
    have hbound := hsucc g hg_nonneg
    have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hP_g, hS_g, mul_div_cancel_left₀ μ hne1, pow_succ] at hbound
    exact le_of_mul_le_mul_right hbound hμ_pos

private theorem amgm_rat_62 {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℚ) (hf : ∀ j < m, 0 ≤ f j) :
    prodPrefQ62 f m ≤ (sumPrefQ62 f m / (m : ℚ)) ^ m := by
  have hdesc : ∀ d n, 1 ≤ n →
      (∀ g : ℕ → ℚ, (∀ j < n + d, 0 ≤ g j) →
        prodPrefQ62 g (n + d) ≤ (sumPrefQ62 g (n + d) / ((n + d : ℕ) : ℚ)) ^ (n + d)) →
      ∀ g : ℕ → ℚ, (∀ j < n, 0 ≤ g j) →
        prodPrefQ62 g n ≤ (sumPrefQ62 g n / (n : ℚ)) ^ n := by
    intro d
    induction d with
    | zero => intro n _ h; simpa using h
    | succ d ih =>
      intro n hn h
      apply amgm_step_down_62 hn
      apply ih (n + 1) (by omega)
      intro g hg
      have heq : n + 1 + d = n + (d + 1) := by omega
      rw [heq]
      exact h g (by rwa [← heq])
  have hle : m ≤ 2 ^ m := by
    have haux : ∀ k, k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [pow_succ]; omega
    exact haux m
  refine hdesc (2 ^ m - m) m hm ?_ f hf
  rw [Nat.add_sub_cancel' hle]
  exact amgm_pow2_62 m

private theorem bernoulli_plus_rat_62 (δ : ℕ → ℚ) :
    ∀ m, (∀ j < m, 0 ≤ δ j) → 1 + sumPrefQ62 δ m ≤ prodPrefQ62 (fun j => 1 + δ j) m := by
  intro m
  induction m with
  | zero => intro _; simp [sumPrefQ62, prodPrefQ62]
  | succ m ih =>
    intro hδ
    have hprev := ih (fun j hj => hδ j (by omega))
    have hS : 0 ≤ sumPrefQ62 δ m := sumPrefQ62_nonneg m (fun j hj => hδ j (by omega))
    have hdm : 0 ≤ δ m := hδ m (Nat.lt_succ_self m)
    simp only [sumPrefQ62, prodPrefQ62]
    nlinarith

private theorem bernoulli_minus_rat_62 (δ : ℕ → ℚ) :
    ∀ m, (∀ j < m, 0 ≤ δ j ∧ δ j ≤ 1) → 1 - sumPrefQ62 δ m ≤ prodPrefQ62 (fun j => 1 - δ j) m := by
  intro m
  induction m with
  | zero => intro _; simp [sumPrefQ62, prodPrefQ62]
  | succ m ih =>
    intro hδ
    have hprev := ih (fun j hj => hδ j (by omega))
    have hS : 0 ≤ sumPrefQ62 δ m := sumPrefQ62_nonneg m (fun j hj => (hδ j (by omega)).1)
    rcases hδ m (Nat.lt_succ_self m) with ⟨hdm0, hdm1⟩
    simp only [sumPrefQ62, prodPrefQ62]
    nlinarith

/-! ## §1. Public Theorem 1: Exact `v_r(p - 1)` `r^i`-Layer Character Trichotomy -/

/-- **Public Theorem 1 (Exact `v_r(p - 1)` `r^i`-Layer Character Trichotomy)**:
For EVERY prime `r`, EVERY prime `p ≠ r`, and EVERY `k : ℕ` with `r ^ k ∣ (p - 1)` and
`¬ (r ^ (k + 1) ∣ (p - 1))`:
1. **Pure `(ZMod p)ˣ` Trichotomy**: for EVERY nonzero `z : ZMod p` and EVERY `i : ℕ`,
   if `z ^ (r ^ (i + 1)) = 1` and `z ^ (r ^ i) ≠ 1`, then:
   - **`i < k`** (ALL layers `i ≥ k` are IMPOSSIBLE — and at `k = 0`, EVERY `i` is impossible!),
   - **Top layer `i = k - 1` (`1 ≤ k`)**: `z ^ ((p - 1) / r) ≠ 1` AND `¬ ∃ w : ZMod p, w ^ r = z`,
   - **Sub-top layers `i < k - 1`**: `z ^ ((p - 1) / r) = 1`!
2. **Exact Cyclotomic Wave-Factor Layer Law**: for EVERY `q, A, d, t, i : ℕ` with `¬ (p ∣ 2)` and
   `¬ (p ∣ q)`, if `p ∣ geomSum62 (((q ^ A) ^ t) ^ (r ^ i)) (((2 ^ (A - 1 + d)) ^ t) ^ (r ^ i)) r`,
   then **`i < k`**, AND:
   - **Top layer `1 ≤ k ∧ i = k - 1`**:
     `(q : ZMod p) ^ ((p - 1) / r * (A * t)) ≠ (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t))`,
   - **Sub-top layer `i + 1 < k`**:
     `(q : ZMod p) ^ ((p - 1) / r * (A * t)) = (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t))`! -/
theorem exact_vr_pred_r_pow_layer_character_trichotomy
    {r p k : ℕ} (hr : Nat.Prime r) [Fact p.Prime] (hpr : p ≠ r)
    (hrk : r ^ k ∣ p - 1) (hrk1 : ¬ (r ^ (k + 1) ∣ p - 1)) :
    (∀ (z : ZMod p) (i : ℕ), z ≠ 0 → z ^ (r ^ (i + 1)) = 1 → z ^ (r ^ i) ≠ 1 →
      i < k ∧
      (1 ≤ k → i = k - 1 → z ^ ((p - 1) / r) ≠ 1 ∧ ¬ ∃ w : ZMod p, w ^ r = z) ∧
      (i + 1 < k → z ^ ((p - 1) / r) = 1)) ∧
    (∀ {q A d t i : ℕ}, ¬ (p ∣ 2) → ¬ (p ∣ q) →
      p ∣ geomSum62 (((q ^ A) ^ t) ^ (r ^ i)) (((2 ^ (A - 1 + d)) ^ t) ^ (r ^ i)) r →
      i < k ∧
      (1 ≤ k → i = k - 1 →
        (q : ZMod p) ^ ((p - 1) / r * (A * t)) ≠
          (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t))) ∧
      (i + 1 < k →
        (q : ZMod p) ^ ((p - 1) / r * (A * t)) =
          (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t)))) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨s, hs⟩ := hrk
  have hrs : ¬ (r ∣ s) := by
    intro h
    obtain ⟨w, rfl⟩ := h
    apply hrk1
    refine ⟨w, ?_⟩
    rw [hs, pow_succ, mul_assoc]
  have hcop_r_s : Nat.Coprime r s := hr.coprime_iff_not_dvd.mpr hrs
  have hcore : ∀ (z : ZMod p) (i : ℕ), z ≠ 0 → z ^ (r ^ (i + 1)) = 1 → z ^ (r ^ i) ≠ 1 →
      i < k ∧
      (1 ≤ k → i = k - 1 → z ^ ((p - 1) / r) ≠ 1 ∧ ¬ ∃ w : ZMod p, w ^ r = z) ∧
      (i + 1 < k → z ^ ((p - 1) / r) = 1) := by
    intro z i hz0 hz1 hzne
    have hzflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
    have hilt : i < k := by
      by_contra hge
      have hki : k ≤ i := by omega
      have hcop_pow : Nat.Coprime (r ^ (i + 1 - k)) s := hcop_r_s.pow_left _
      have hgcd_eq : Nat.gcd (r ^ (i + 1)) (p - 1) = r ^ k := by
        rw [hs, show r ^ (i + 1) = r ^ k * r ^ (i + 1 - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
            Nat.gcd_mul_left, hcop_pow.gcd_eq_one, mul_one]
      have hzrk : z ^ (r ^ k) = 1 := by
        rw [← hgcd_eq]; exact zmod_pow_gcd_eq_one_62 (p - 1) (r ^ (i + 1)) hz1 hzflt
      have h1 : z ^ (r ^ i) = 1 := by
        rw [show r ^ i = r ^ k * r ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hki],
            pow_mul, hzrk, one_pow]
      exact hzne h1
    refine ⟨hilt, ?_, ?_⟩
    · intro hk1 hik
      subst hik
      have hdiv_r : (p - 1) / r = r ^ (k - 1) * s := by
        have hrk_eq : r ^ k = r * r ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        rw [hs, hrk_eq, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
      have hne_char : z ^ ((p - 1) / r) ≠ 1 := by
        intro h1
        rw [hdiv_r, pow_mul] at h1
        set ω := z ^ (r ^ (k - 1))
        have hωr : ω ^ r = 1 := by
          dsimp only [ω]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk1]
          simpa [Nat.sub_add_cancel hk1] using hz1
        have hωgcd : ω ^ Nat.gcd r s = 1 := zmod_pow_gcd_eq_one_62 s r hωr h1
        rw [hcop_r_s.gcd_eq_one, pow_one] at hωgcd
        exact hzne hωgcd
      refine ⟨hne_char, ?_⟩
      rintro ⟨w, hw⟩
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow hr.ne_zero] at hw; exact hz0 hw.symm
      have hr_dvd : r ∣ p - 1 := by
        rw [hs]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) s
      have h1 : z ^ ((p - 1) / r) = 1 := by
        rw [← hw, ← pow_mul, Nat.mul_div_cancel' hr_dvd]
        exact ZMod.pow_card_sub_one_eq_one hw0
      exact hne_char h1
    · intro hik
      have hk1 : 1 ≤ k := by omega
      have hdiv_r : (p - 1) / r = r ^ (k - 1) * s := by
        have hrk_eq : r ^ k = r * r ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        rw [hs, hrk_eq, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
      have hdvd : r ^ (i + 1) ∣ (p - 1) / r := by
        rw [hdiv_r]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow r (by omega)) s
      obtain ⟨w, hw⟩ := hdvd
      rw [hw, pow_mul, hz1, one_pow]
  refine ⟨hcore, ?_⟩
  intro q A d t i hp2 hpq hdvd
  have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hu0 : (((q ^ A) ^ t : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero t (pow_ne_zero A hq0)
  have hv0 : (((2 ^ (A - 1 + d)) ^ t : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero t (pow_ne_zero (A - 1 + d) h20)
  set U := (q ^ A) ^ t
  set V := (2 ^ (A - 1 + d)) ^ t
  have hG0 : (geomSum62 (U ^ (r ^ i)) (V ^ (r ^ i)) r : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have htel := geomSum62_zmod_telescope (p := p) (U ^ (r ^ i)) (V ^ (r ^ i)) r
  rw [hG0, mul_zero] at htel
  have hpow_eq : ((U : ZMod p) ^ (r ^ i)) ^ r = ((V : ZMod p) ^ (r ^ i)) ^ r := by
    have := sub_eq_zero.mp htel.symm
    push_cast at this
    exact this
  set z : ZMod p := (U : ZMod p) * (V : ZMod p)⁻¹
  have hz0 : z ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hz1 : z ^ (r ^ (i + 1)) = 1 := by
    rw [pow_succ, pow_mul, mul_pow, inv_pow, mul_pow, inv_pow, hpow_eq,
        mul_inv_cancel₀ (pow_ne_zero r (pow_ne_zero (r ^ i) hv0))]
  have hzne : z ^ (r ^ i) ≠ 1 := by
    intro h1
    have hUV : ((U ^ (r ^ i) : ℕ) : ZMod p) = ((V ^ (r ^ i) : ℕ) : ZMod p) := by
      push_cast
      calc (U : ZMod p) ^ (r ^ i)
          = z ^ (r ^ i) * (V : ZMod p) ^ (r ^ i) := by
              rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv0), mul_one]
        _ = 1 * (V : ZMod p) ^ (r ^ i) := by rw [h1]
        _ = (V : ZMod p) ^ (r ^ i) := one_mul _
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hr.two_le; omega⟩
    have hdiag := geomSum62_zmod_eq_diag hUV r'
    rw [← hr', hG0] at hdiag
    rcases mul_eq_zero.mp hdiag.symm with hr0 | hup0
    · have hdvd_pr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
      rcases hr.eq_one_or_self_of_dvd p hdvd_pr with h | h
      · have := hp.two_le; omega
      · exact hpr h
    · push_cast at hup0
      exact pow_ne_zero r' (pow_ne_zero (r ^ i) hu0) hup0
  rcases hcore z i hz0 hz1 hzne with ⟨hilt, htop, hsub⟩
  have hchar_iff : z ^ ((p - 1) / r) = 1 ↔
      (q : ZMod p) ^ ((p - 1) / r * (A * t)) = (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t)) := by
    have hUcast : (U : ZMod p) ^ ((p - 1) / r) = (q : ZMod p) ^ ((p - 1) / r * (A * t)) := by
      dsimp only [U]; push_cast
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hVcast : (V : ZMod p) ^ ((p - 1) / r) = (2 : ZMod p) ^ ((p - 1) / r * ((A - 1 + d) * t)) := by
      dsimp only [V]; push_cast
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hVpow0 : (V : ZMod p) ^ ((p - 1) / r) ≠ 0 := pow_ne_zero _ hv0
    rw [mul_pow, inv_pow, ← hUcast, ← hVcast]
    constructor
    · intro h1
      calc (U : ZMod p) ^ ((p - 1) / r)
          = (U : ZMod p) ^ ((p - 1) / r) * ((V : ZMod p) ^ ((p - 1) / r))⁻¹ *
              (V : ZMod p) ^ ((p - 1) / r) := by rw [mul_assoc, inv_mul_cancel₀ hVpow0, mul_one]
        _ = 1 * (V : ZMod p) ^ ((p - 1) / r) := by rw [h1]
        _ = (V : ZMod p) ^ ((p - 1) / r) := one_mul _
    · intro heq
      rw [heq, mul_inv_cancel₀ hVpow0]
  refine ⟨hilt, ?_, ?_⟩
  · intro hk1 hik hEq
    exact (htop hk1 hik).1 (hchar_iff.mpr hEq)
  · intro hik
    exact hchar_iff.mp (hsub hik)

/-! ## §2. Public Theorem 2: Universal `r`-Adic, Cubic, & Quintic `p ≡ 1 (mod r)` Annihilations -/

/-- **Public Theorem 2 (Universal `r`-Adic, Odd `r`-th Power `q = b ^ r`, Complete Cubic `p ≡ 1 (mod 3)`,
& Explicit Cubic/Quintic Unconditional Infinite Annihilations)**:
1. **Universal `r`-th Power Residue Unconditional Annihilation (`∀` prime `r`, `∀` odd `q ≥ 3, c ≥ 1, s : ℕ`)**:
   for EVERY prime `p ≠ r` (`p ∤ 2 q`) and `t ≥ 1` (`Nat.Coprime t (p - 1), ¬ (p ∣ t)`), if EITHER:
   - `¬ (r ∣ p - 1)` (`k = 0`, killing `(r - 2)/(r - 1)` of ALL primes!), OR
   - `r ∣ (p - 1) ∧ ¬ (r ^ 2 ∣ p - 1)` (`v_r(p - 1) = 1`) AND BOTH `q` and `2` are `r`-th power
     residues mod `p` (`(q : ZMod p)^((p - 1) / r) = 1 ∧ (2 : ZMod p)^((p - 1) / r) = 1`),
   then EVERY balanced `(t * r ^ s)`-wave circuit of `q x + c` or `q x - c` satisfies
   **`p ∣ D ⇒ p ∣ c * (2 ^ (d - 1) - 1)`**!
2. **Odd `r`-th Power `q = b ^ r` (`27x ± c, 125x ± c, ...`) Annihilation**:
   whenever `v_r(p - 1) = 1` and `(2 : ZMod p)^((p - 1) / r) = 1`, `p ∣ D ⇒ p ∣ c * (2 ^ (d - 1) - 1)`
   on ALL balanced `(t * r ^ s)`-wave circuits!
3. **Complete Cubic (`r = 3`, `p ≡ 1 mod 3`) Classification (`∀` odd `q ≥ 3, c ≥ 1, s ≥ 1`, `3 ∤ t`)**:
   - `v_3(p - 1) = 1`: `c_2 = 1 ∧ c_q ≠ 1 ⇒ 3 ∤ A`; `c_2 ≠ 1 ∧ c_q = 1 ⇒ 3 ∤ (A - 1 + d)`;
     `c_2 = c_q ∧ c_2 ≠ 1 ⇒ 3 ∤ (d - 1)` (ALL `s ≥ 1` to infinity!);
   - `3 ^ (s + 1) ∣ (p - 1)`: `c_2 = c_q ∧ c_2 ≠ 1 ⇒ 3 ∣ (d - 1)`;
   - **Instant Cubic Double-Prime Annihilation**: `p_1 * p_2 ∣ D` (`v_3(p_1 - 1) = 1`, `3^(s+1) ∣ p_2 - 1`,
     both `c_2 = c_q ≠ 1`) ⇒ **`False`** (explicitly **`13 * 19 ∣ D`** kills ALL balanced `3`-wave
     circuits of `3x ± 1` with `13, 19 ∤ 2 ^ (d - 1) - 1`!)!
4. **First-Ever `p ≡ 1 (mod r)` Unconditional Infinite Kills on `3x ± 1`**:
   - **`p = 439`** & **`p = 499`** (`439 ≡ 499 ≡ 1 mod 3`, `v_3 = 1`): `p ∣ D ⇒ p ∣ 2 ^ (d - 1) - 1`
     on ALL balanced `3 ^ s`-wave circuits (`∀ s : ℕ`)!
   - **`p = 431`** (`431 ≡ 1 mod 5`, `v_5 = 1`): `431 ∣ D ⇒ 431 ∣ 2 ^ (d - 1) - 1` on ALL balanced
     `5 ^ s`-wave circuits (`∀ s : ℕ`)! -/
theorem universal_general_prime_r_adic_and_cubic_quintic_balanced_circuit_annihilations :
    -- (1) Universal r-th power residue unconditional annihilation (∀ prime r, odd q, c, s, coprime t)
    (∀ {r q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
      Nat.Prime r → 3 ≤ q → 1 ≤ t → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → 3 ≤ p → p ≠ r → ¬ (p ∣ q) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) →
      (¬ (r ∣ p - 1) ∨
        (r ∣ p - 1 ∧ ¬ (r ^ 2 ∣ p - 1) ∧
          (q : ZMod p) ^ ((p - 1) / r) = 1 ∧ (2 : ZMod p) ^ ((p - 1) / r) = 1)) →
      (∀ j < t * r ^ s, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 q c (t * r ^ s) x a dseq ∧
          p ∣ (2 ^ (t * r ^ s * (A - 1 + d)) - q ^ (t * r ^ s * A))) ∨
       (HetWaveCircuitMinus62 q c (t * r ^ s) x a dseq ∧
          p ∣ (q ^ (t * r ^ s * A) - 2 ^ (t * r ^ s * (A - 1 + d))))) →
      p ∣ c * (2 ^ (d - 1) - 1)) ∧
    -- (2) Odd r-th power q = b ^ r collapse (v_r(p - 1) = 1 ∧ 2 is an r-th power residue)
    (∀ {r b c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
      Nat.Prime r → 3 ≤ b → 1 ≤ t → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → 3 ≤ p → p ≠ r → ¬ (p ∣ b) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) →
      r ∣ p - 1 → ¬ (r ^ 2 ∣ p - 1) → (2 : ZMod p) ^ ((p - 1) / r) = 1 →
      (∀ j < t * r ^ s, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 (b ^ r) c (t * r ^ s) x a dseq ∧
          p ∣ (2 ^ (t * r ^ s * (A - 1 + d)) - (b ^ r) ^ (t * r ^ s * A))) ∨
       (HetWaveCircuitMinus62 (b ^ r) c (t * r ^ s) x a dseq ∧
          p ∣ ((b ^ r) ^ (t * r ^ s * A) - 2 ^ (t * r ^ s * (A - 1 + d))))) →
      p ∣ c * (2 ^ (d - 1) - 1)) ∧
    -- (3a) Complete cubic (r = 3, v_3(p - 1) = 1) residue-class locks on ALL m = t * 3 ^ s
    (∀ {q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
      3 ≤ q → 1 ≤ t → ¬ (3 ∣ t) → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → 5 ≤ p → ¬ (p ∣ q) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
      3 ∣ p - 1 → ¬ (9 ∣ p - 1) →
      (∀ j < t * 3 ^ s, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 q c (t * 3 ^ s) x a dseq ∧
          p ∣ (2 ^ (t * 3 ^ s * (A - 1 + d)) - q ^ (t * 3 ^ s * A))) ∨
       (HetWaveCircuitMinus62 q c (t * 3 ^ s) x a dseq ∧
          p ∣ (q ^ (t * 3 ^ s * A) - 2 ^ (t * 3 ^ s * (A - 1 + d))))) →
      ((2 : ZMod p) ^ ((p - 1) / 3) = 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 → A % 3 ≠ 0) ∧
      ((2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) = 1 → (A - 1 + d) % 3 ≠ 0) ∧
      ((2 : ZMod p) ^ ((p - 1) / 3) = (q : ZMod p) ^ ((p - 1) / 3) ∧
        (2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 → (d - 1) % 3 ≠ 0)) ∧
    -- (3b) Sub-top cubic (3 ^ (s + 1) | (p - 1)) lock & instant cubic double-prime kill (incl. 13 * 19!)
    (∀ {q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
      3 ≤ q → 1 ≤ t → ¬ (3 ∣ t) → 1 ≤ A → 1 ≤ d →
      Nat.Prime p → 5 ≤ p → ¬ (p ∣ q) →
      Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
      3 ^ (s + 1) ∣ p - 1 →
      (2 : ZMod p) ^ ((p - 1) / 3) = (q : ZMod p) ^ ((p - 1) / 3) →
      (2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 →
      (∀ j < t * 3 ^ s, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 q c (t * 3 ^ s) x a dseq ∧
          p ∣ (2 ^ (t * 3 ^ s * (A - 1 + d)) - q ^ (t * 3 ^ s * A))) ∨
       (HetWaveCircuitMinus62 q c (t * 3 ^ s) x a dseq ∧
          p ∣ (q ^ (t * 3 ^ s * A) - 2 ^ (t * 3 ^ s * (A - 1 + d))))) →
      (d - 1) % 3 = 0) ∧
    (∀ {A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ A → 1 ≤ d → ¬ (13 ∣ 2 ^ (d - 1) - 1) → ¬ (19 ∣ 2 ^ (d - 1) - 1) →
      (∀ j < 3, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 3 1 3 x a dseq ∧ 13 * 19 ∣ (2 ^ (3 * (A - 1 + d)) - 3 ^ (3 * A))) ∨
       (HetWaveCircuitMinus62 3 1 3 x a dseq ∧ 13 * 19 ∣ (3 ^ (3 * A) - 2 ^ (3 * (A - 1 + d))))) →
      False) ∧
    -- (4) First-ever p ≡ 1 (mod r) unconditional infinite kills on 3x ± 1: p = 439, 499 (3^s) & 431 (5^s)
    (∀ {s A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ A → 1 ≤ d →
      (∀ j < 3 ^ s, a j = A ∧ dseq j = d) →
      (((HetWaveCircuitPlus62 3 1 (3 ^ s) x a dseq ∧
          439 ∣ (2 ^ (3 ^ s * (A - 1 + d)) - 3 ^ (3 ^ s * A))) ∨
        (HetWaveCircuitMinus62 3 1 (3 ^ s) x a dseq ∧
          439 ∣ (3 ^ (3 ^ s * A) - 2 ^ (3 ^ s * (A - 1 + d))))) → 439 ∣ 2 ^ (d - 1) - 1) ∧
      (((HetWaveCircuitPlus62 3 1 (3 ^ s) x a dseq ∧
          499 ∣ (2 ^ (3 ^ s * (A - 1 + d)) - 3 ^ (3 ^ s * A))) ∨
        (HetWaveCircuitMinus62 3 1 (3 ^ s) x a dseq ∧
          499 ∣ (3 ^ (3 ^ s * A) - 2 ^ (3 ^ s * (A - 1 + d))))) → 499 ∣ 2 ^ (d - 1) - 1)) ∧
    (∀ {s A d : ℕ} {x a dseq : ℕ → ℕ},
      1 ≤ A → 1 ≤ d →
      (∀ j < 5 ^ s, a j = A ∧ dseq j = d) →
      ((HetWaveCircuitPlus62 3 1 (5 ^ s) x a dseq ∧
          431 ∣ (2 ^ (5 ^ s * (A - 1 + d)) - 3 ^ (5 ^ s * A))) ∨
       (HetWaveCircuitMinus62 3 1 (5 ^ s) x a dseq ∧
          431 ∣ (3 ^ (5 ^ s * A) - 2 ^ (5 ^ s * (A - 1 + d))))) →
      431 ∣ 2 ^ (d - 1) - 1) := by
  have hlayer_ex :
      ∀ {r q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
        Nat.Prime r → 3 ≤ q → 1 ≤ t → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        (∀ j < t * r ^ s, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus62 q c (t * r ^ s) x a dseq ∧
            p ∣ (2 ^ (t * r ^ s * (A - 1 + d)) - q ^ (t * r ^ s * A))) ∨
         (HetWaveCircuitMinus62 q c (t * r ^ s) x a dseq ∧
            p ∣ (q ^ (t * r ^ s * A) - 2 ^ (t * r ^ s * (A - 1 + d))))) →
        ∃ i < s, p ∣ geomSum62 (((q ^ A) ^ t) ^ (r ^ i)) (((2 ^ (A - 1 + d)) ^ t) ^ (r ^ i)) r := by
    intro r q c t s p A d x a dseq hr hq ht _ _ hp hp3 hpq hcop hpt hnot_cd hbal hC
    have hm : 1 ≤ t * r ^ s := Nat.mul_pos ht (Nat.one_le_pow s r hr.pos)
    have hnot2 : ¬ (p ∣ 2 ^ A) := fun h => by
      have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
    have hnot_u : ¬ (p ∣ q ^ A) := fun h => hpq (hp.dvd_of_dvd_pow h)
    have hnot_v : ¬ (p ∣ 2 ^ (A - 1 + d)) := fun h => by
      have := hp.dvd_of_dvd_pow h; have := Nat.le_of_dvd (by decide) this; omega
    have hnot_Gt := geomSum62_not_dvd_of_coprime_pred_62 hp ht hcop hpt hnot_u hnot_v
    have hdvd_full :
        p ∣ 2 ^ A * (c * (2 ^ (d - 1) - 1)) *
          (geomSum62 (q ^ A) (2 ^ (A - 1 + d)) t *
            prodPref62 (fun i => geomSum62 (((q ^ A) ^ t) ^ (r ^ i)) (((2 ^ (A - 1 + d)) ^ t) ^ (r ^ i)) r) s) := by
      rw [← geomSum62_mul_prime_pow]
      rw [show 2 ^ A * (c * (2 ^ (d - 1) - 1)) * geomSum62 (q ^ A) (2 ^ (A - 1 + d)) (t * r ^ s) =
          2 ^ A * (2 ^ (d - 1) - 1) * c * geomSum62 (q ^ A) (2 ^ (A - 1 + d)) (t * r ^ s) by ring]
      rcases hC with ⟨hCp, hDp⟩ | ⟨hCm, hDm⟩
      · rw [← (balanced_D_identity_62 hq hm hbal).1 hCp]; exact Nat.dvd_trans hDp (Nat.dvd_mul_right _ _)
      · rw [← (balanced_D_identity_62 hq hm hbal).2 hCm]; exact Nat.dvd_trans hDm (Nat.dvd_mul_right _ _)
    have hnot_pre : ¬ (p ∣ 2 ^ A * (c * (2 ^ (d - 1) - 1))) :=
      fun h => (hp.dvd_mul.mp h).elim hnot2 hnot_cd
    have hdvd_prod := (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd_full).resolve_left hnot_pre)).resolve_left hnot_Gt
    exact (prime_dvd_prodPref62_iff hp _ s).mp hdvd_prod
  have huniv :
      ∀ {r q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
        Nat.Prime r → 3 ≤ q → 1 ≤ t → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → 3 ≤ p → p ≠ r → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) →
        (¬ (r ∣ p - 1) ∨
          (r ∣ p - 1 ∧ ¬ (r ^ 2 ∣ p - 1) ∧
            (q : ZMod p) ^ ((p - 1) / r) = 1 ∧ (2 : ZMod p) ^ ((p - 1) / r) = 1)) →
        (∀ j < t * r ^ s, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus62 q c (t * r ^ s) x a dseq ∧
            p ∣ (2 ^ (t * r ^ s * (A - 1 + d)) - q ^ (t * r ^ s * A))) ∨
         (HetWaveCircuitMinus62 q c (t * r ^ s) x a dseq ∧
            p ∣ (q ^ (t * r ^ s * A) - 2 ^ (t * r ^ s * (A - 1 + d))))) →
        p ∣ c * (2 ^ (d - 1) - 1) := by
    intro r q c t s p A d x a dseq hr hq ht hA hd hp hp3 hpr hpq hcop hpt hcond hbal hC
    by_contra hnot_cd
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    obtain ⟨i, _, hi⟩ := hlayer_ex hr hq ht hA hd hp hp3 hpq hcop hpt hnot_cd hbal hC
    rcases hcond with hndvd | ⟨h1, h2, hcq, hc2⟩
    · have h0 : r ^ 0 ∣ p - 1 := by simp
      have h01 : ¬ (r ^ (0 + 1) ∣ p - 1) := by simpa using hndvd
      have hilt := ((exact_vr_pred_r_pow_layer_character_trichotomy hr hpr h0 h01).2 hp2 hpq hi).1
      omega
    · have h1' : r ^ 1 ∣ p - 1 := by simpa using h1
      have h2' : ¬ (r ^ (1 + 1) ∣ p - 1) := by simpa using h2
      obtain ⟨hilt, htop, _⟩ :=
        (exact_vr_pred_r_pow_layer_character_trichotomy hr hpr h1' h2').2 hp2 hpq hi
      have hne := htop le_rfl (by omega)
      apply hne
      rw [pow_mul (q : ZMod p), pow_mul (2 : ZMod p), hcq, hc2, one_pow, one_pow]
  have hcubic_k1 :
      ∀ {q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ t → ¬ (3 ∣ t) → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → 5 ≤ p → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        3 ∣ p - 1 → ¬ (9 ∣ p - 1) →
        (∀ j < t * 3 ^ s, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus62 q c (t * 3 ^ s) x a dseq ∧
            p ∣ (2 ^ (t * 3 ^ s * (A - 1 + d)) - q ^ (t * 3 ^ s * A))) ∨
         (HetWaveCircuitMinus62 q c (t * 3 ^ s) x a dseq ∧
            p ∣ (q ^ (t * 3 ^ s * A) - 2 ^ (t * 3 ^ s * (A - 1 + d))))) →
        ((2 : ZMod p) ^ ((p - 1) / 3) = 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 → A % 3 ≠ 0) ∧
        ((2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) = 1 → (A - 1 + d) % 3 ≠ 0) ∧
        ((2 : ZMod p) ^ ((p - 1) / 3) = (q : ZMod p) ^ ((p - 1) / 3) ∧
          (2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 → (d - 1) % 3 ≠ 0) := by
    intro q c t s p A d x a dseq hq ht ht3 hA hd hp hp5 hpq hcop hpt hnot_cd h3 h9 hbal hC
    have : Fact p.Prime := ⟨hp⟩
    have hr3 : Nat.Prime 3 := by decide
    have hp2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    obtain ⟨i, _, hi⟩ := hlayer_ex hr3 hq ht hA hd hp (by omega) hpq hcop hpt hnot_cd hbal hC
    have h1' : 3 ^ 1 ∣ p - 1 := by simpa using h3
    have h2' : ¬ (3 ^ (1 + 1) ∣ p - 1) := by simpa using h9
    obtain ⟨hilt, htop, _⟩ :=
      (exact_vr_pred_r_pow_layer_character_trichotomy hr3 (by omega : p ≠ 3) h1' h2').2 hp2 hpq hi
    have hne := htop le_rfl (by omega)
    rw [pow_mul (q : ZMod p), pow_mul (2 : ZMod p)] at hne
    have hq_cube : ((q : ZMod p) ^ ((p - 1) / 3)) ^ 3 = 1 := by
      have hq0 : (q : ZMod p) ≠ 0 := fun h => hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
      rw [← pow_mul, Nat.div_mul_cancel h3]
      exact ZMod.pow_card_sub_one_eq_one hq0
    have h2_cube : ((2 : ZMod p) ^ ((p - 1) / 3)) ^ 3 = 1 := by
      have h20 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      rw [← pow_mul, Nat.div_mul_cancel h3]
      exact ZMod.pow_card_sub_one_eq_one h20
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hc2, _⟩ hA0
      apply hne
      obtain ⟨w, hw⟩ : ∃ w, A = 3 * w := ⟨A / 3, by omega⟩
      rw [hc2, one_pow, hw, show 3 * w * t = 3 * (w * t) by ring, pow_mul, hq_cube, one_pow]
    · rintro ⟨_, hcq⟩ hAd0
      apply hne
      obtain ⟨w, hw⟩ : ∃ w, A - 1 + d = 3 * w := ⟨(A - 1 + d) / 3, by omega⟩
      rw [hcq, one_pow, hw, show 3 * w * t = 3 * (w * t) by ring, pow_mul, h2_cube, one_pow]
    · rintro ⟨hce, _⟩ hd0
      apply hne
      obtain ⟨w, hw⟩ : ∃ w, d - 1 = 3 * w := ⟨(d - 1) / 3, by omega⟩
      have hexp : (A - 1 + d) * t = A * t + 3 * (w * t) := by
        have : A - 1 + d = A + 3 * w := by omega
        rw [this]; ring
      rw [← hce, hexp, pow_add, pow_mul ((2 : ZMod p) ^ ((p - 1) / 3)) 3 (w * t),
          h2_cube, one_pow, mul_one]
  have hcubic_sub :
      ∀ {q c t s p A d : ℕ} {x a dseq : ℕ → ℕ},
        3 ≤ q → 1 ≤ t → ¬ (3 ∣ t) → 1 ≤ A → 1 ≤ d →
        Nat.Prime p → 5 ≤ p → ¬ (p ∣ q) →
        Nat.Coprime t (p - 1) → ¬ (p ∣ t) → ¬ (p ∣ c * (2 ^ (d - 1) - 1)) →
        3 ^ (s + 1) ∣ p - 1 →
        (2 : ZMod p) ^ ((p - 1) / 3) = (q : ZMod p) ^ ((p - 1) / 3) →
        (2 : ZMod p) ^ ((p - 1) / 3) ≠ 1 →
        (∀ j < t * 3 ^ s, a j = A ∧ dseq j = d) →
        ((HetWaveCircuitPlus62 q c (t * 3 ^ s) x a dseq ∧
            p ∣ (2 ^ (t * 3 ^ s * (A - 1 + d)) - q ^ (t * 3 ^ s * A))) ∨
         (HetWaveCircuitMinus62 q c (t * 3 ^ s) x a dseq ∧
            p ∣ (q ^ (t * 3 ^ s * A) - 2 ^ (t * 3 ^ s * (A - 1 + d))))) →
        (d - 1) % 3 = 0 := by
    intro q c t s p A d x a dseq hq ht ht3 hA hd hp hp5 hpq hcop hpt hnot_cd h3s1 hce hc2ne1 hbal hC
    have : Fact p.Prime := ⟨hp⟩
    have hr3 : Nat.Prime 3 := by decide
    have hp2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    obtain ⟨i, his, hi⟩ := hlayer_ex hr3 hq ht hA hd hp (by omega) hpq hcop hpt hnot_cd hbal hC
    obtain ⟨k, h3k, h3k1⟩ := prime_adic_valuation_exists_62 hr3 (p - 1) (by omega)
    have hs1_le_k : s + 1 ≤ k := by
      by_contra hlt
      exact h3k1 (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h3s1)
    have heq := ((exact_vr_pred_r_pow_layer_character_trichotomy hr3 (by omega : p ≠ 3) h3k h3k1).2
      hp2 hpq hi).2.2 (by omega)
    rw [pow_mul (q : ZMod p), pow_mul (2 : ZMod p), ← hce] at heq
    set ω := (2 : ZMod p) ^ ((p - 1) / 3)
    have h3_dvd : 3 ∣ p - 1 := Nat.dvd_trans (by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ∣ 3 ^ (s + 1) := Nat.pow_dvd_pow 3 (by omega)) h3s1
    have hω3 : ω ^ 3 = 1 := by
      have h20 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      dsimp only [ω]
      rw [← pow_mul, Nat.div_mul_cancel h3_dvd]
      exact ZMod.pow_card_sub_one_eq_one h20
    have hω0 : ω ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hω3; exact zero_ne_one hω3
    have hω_diff : ω ^ ((d - 1) * t) = 1 := by
      have hexp : (A - 1 + d) * t = A * t + (d - 1) * t := by
        have : A - 1 + d = A + (d - 1) := by omega
        rw [this]; ring
      rw [hexp, pow_add] at heq
      have hmul : ω ^ (A * t) * 1 = ω ^ (A * t) * ω ^ ((d - 1) * t) := by
        rw [mul_one]; exact heq
      exact (mul_left_cancel₀ (pow_ne_zero _ hω0) hmul).symm
    by_contra hdne0
    have hcop3 : Nat.Coprime ((d - 1) * t) 3 := by
      have h3dt : ¬ (3 ∣ (d - 1) * t) := by
        intro h
        rcases hr3.dvd_mul.mp h with h1 | h2
        · exact hdne0 (Nat.mod_eq_zero_of_dvd h1)
        · exact ht3 h2
      exact (hr3.coprime_iff_not_dvd.mpr h3dt).symm
    have hω1 : ω ^ Nat.gcd ((d - 1) * t) 3 = 1 := zmod_pow_gcd_eq_one_62 3 ((d - 1) * t) hω_diff hω3
    rw [hcop3.gcd_eq_one, pow_one] at hω1
    exact hc2ne1 hω1
  refine ⟨huniv, ?_, hcubic_k1, hcubic_sub, ?_, ?_, ?_⟩
  · -- (2) Odd r-th power q = b ^ r collapse
    intro r b c t s p A d x a dseq hr hb ht hA hd hp hp3 hpr hpb hcop hpt h1 h2 hc2 hbal hC
    have : Fact p.Prime := ⟨hp⟩
    have hbr3 : 3 ≤ b ^ r := by
      calc 3 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) (by have := hr.two_le; omega)
    have hpbr : ¬ (p ∣ b ^ r) := fun h => hpb (hp.dvd_of_dvd_pow h)
    have hcb : ((b ^ r : ℕ) : ZMod p) ^ ((p - 1) / r) = 1 := by
      have hb0 : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
      push_cast
      rw [← pow_mul, Nat.mul_div_cancel' h1]
      exact ZMod.pow_card_sub_one_eq_one hb0
    exact huniv hr hbr3 ht hA hd hp hp3 hpr hpbr hcop hpt (Or.inr ⟨h1, h2, hcb, hc2⟩) hbal hC
  · -- (3b') Explicit 13 * 19 cubic double-prime kill at m = 3
    intro A d x a dseq hA hd hnd13 hnd19 hbal hC
    have hbal' : ∀ j < 1 * 3 ^ 1, a j = A ∧ dseq j = d := by simpa using hbal
    have hC13 : (HetWaveCircuitPlus62 3 1 (1 * 3 ^ 1) x a dseq ∧
          13 ∣ (2 ^ (1 * 3 ^ 1 * (A - 1 + d)) - 3 ^ (1 * 3 ^ 1 * A))) ∨
        (HetWaveCircuitMinus62 3 1 (1 * 3 ^ 1) x a dseq ∧
          13 ∣ (3 ^ (1 * 3 ^ 1 * A) - 2 ^ (1 * 3 ^ 1 * (A - 1 + d)))) := by
      simpa using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd hdvd⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_right_dvd hdvd⟩)
    have hC19 : (HetWaveCircuitPlus62 3 1 (1 * 3 ^ 1) x a dseq ∧
          19 ∣ (2 ^ (1 * 3 ^ 1 * (A - 1 + d)) - 3 ^ (1 * 3 ^ 1 * A))) ∨
        (HetWaveCircuitMinus62 3 1 (1 * 3 ^ 1) x a dseq ∧
          19 ∣ (3 ^ (1 * 3 ^ 1 * A) - 2 ^ (1 * 3 ^ 1 * (A - 1 + d)))) := by
      simpa using hC.imp
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
        (fun ⟨h, hdvd⟩ => ⟨h, dvd_of_mul_left_dvd hdvd⟩)
    have hne0 : (d - 1) % 3 ≠ 0 :=
      (hcubic_k1 (q := 3) (c := 1) (t := 1) (s := 1) (p := 13) (by decide) le_rfl (by decide)
        hA hd (by decide) (by decide) (by decide) (Nat.coprime_one_left _) (by decide)
        (by simpa only [one_mul] using hnd13) (by decide) (by decide) hbal' hC13).2.2
        ⟨by decide, by decide⟩
    have heq0 : (d - 1) % 3 = 0 :=
      hcubic_sub (q := 3) (c := 1) (t := 1) (s := 1) (p := 19) (by decide) le_rfl (by decide)
        hA hd (by decide) (by decide) (by decide) (Nat.coprime_one_left _) (by decide)
        (by simpa only [one_mul] using hnd19) (by decide) (by decide) (by decide) hbal' hC19
    exact hne0 heq0
  · -- (4a) Explicit p = 439 & p = 499 (p ≡ 1 mod 3, v_3 = 1) unconditional ALL-3^s kills
    intro s A d x a dseq hA hd hbal
    have hp439 : Nat.Prime 439 := prime_of_no_small_dvd_62 (b := 23) (by decide) (by decide) (by decide)
    have hp499 : Nat.Prime 499 := prime_of_no_small_dvd_62 (b := 23) (by decide) (by decide) (by decide)
    have hbal' : ∀ j < 1 * 3 ^ s, a j = A ∧ dseq j = d := by simpa only [one_mul] using hbal
    constructor
    · intro hC
      have hC' : (HetWaveCircuitPlus62 3 1 (1 * 3 ^ s) x a dseq ∧
            439 ∣ (2 ^ (1 * 3 ^ s * (A - 1 + d)) - 3 ^ (1 * 3 ^ s * A))) ∨
          (HetWaveCircuitMinus62 3 1 (1 * 3 ^ s) x a dseq ∧
            439 ∣ (3 ^ (1 * 3 ^ s * A) - 2 ^ (1 * 3 ^ s * (A - 1 + d)))) := by
        simpa only [one_mul] using hC
      have hres := huniv (r := 3) (q := 3) (c := 1) (t := 1) (s := s) (p := 439)
        (by decide) (by decide) le_rfl hA hd hp439 (by decide) (by decide) (by decide)
        (Nat.coprime_one_left _) (by decide)
        (Or.inr ⟨by decide, by decide, zmod_pow_439_499_431_62.1.2, zmod_pow_439_499_431_62.1.1⟩)
        hbal' hC'
      simpa only [one_mul] using hres
    · intro hC
      have hC' : (HetWaveCircuitPlus62 3 1 (1 * 3 ^ s) x a dseq ∧
            499 ∣ (2 ^ (1 * 3 ^ s * (A - 1 + d)) - 3 ^ (1 * 3 ^ s * A))) ∨
          (HetWaveCircuitMinus62 3 1 (1 * 3 ^ s) x a dseq ∧
            499 ∣ (3 ^ (1 * 3 ^ s * A) - 2 ^ (1 * 3 ^ s * (A - 1 + d)))) := by
        simpa only [one_mul] using hC
      have hres := huniv (r := 3) (q := 3) (c := 1) (t := 1) (s := s) (p := 499)
        (by decide) (by decide) le_rfl hA hd hp499 (by decide) (by decide) (by decide)
        (Nat.coprime_one_left _) (by decide)
        (Or.inr ⟨by decide, by decide, zmod_pow_439_499_431_62.2.1.2, zmod_pow_439_499_431_62.2.1.1⟩)
        hbal' hC'
      simpa only [one_mul] using hres
  · -- (4b) Explicit p = 431 (p ≡ 1 mod 5, v_5 = 1) unconditional ALL-5^s kill
    intro s A d x a dseq hA hd hbal hC
    have hp431 : Nat.Prime 431 := prime_of_no_small_dvd_62 (b := 23) (by decide) (by decide) (by decide)
    have hbal' : ∀ j < 1 * 5 ^ s, a j = A ∧ dseq j = d := by simpa only [one_mul] using hbal
    have hC' : (HetWaveCircuitPlus62 3 1 (1 * 5 ^ s) x a dseq ∧
          431 ∣ (2 ^ (1 * 5 ^ s * (A - 1 + d)) - 3 ^ (1 * 5 ^ s * A))) ∨
        (HetWaveCircuitMinus62 3 1 (1 * 5 ^ s) x a dseq ∧
          431 ∣ (3 ^ (1 * 5 ^ s * A) - 2 ^ (1 * 5 ^ s * (A - 1 + d)))) := by
      simpa only [one_mul] using hC
    have hres := huniv (r := 5) (q := 3) (c := 1) (t := 1) (s := s) (p := 431)
      (by decide) (by decide) le_rfl hA hd hp431 (by decide) (by decide) (by decide)
      (Nat.coprime_one_left _) (by decide)
      (Or.inr ⟨by decide, by decide, zmod_pow_439_499_431_62.2.2.2, zmod_pow_439_499_431_62.2.2.1⟩)
      hbal' hC'
    simpa only [one_mul] using hres

/-! ## §3. Public Theorem 3: Reduced `t_j` All-`m`/`m = 3` `D * t 0` Identities, Pure-`ℚ` Harmonic / AM–GM Sandwich, & Simultaneous `(2, q)`-Adic Locks -/

/-- **Public Theorem 3 (Reduced `t_j`-Circuit Higher-Order Conservation: All-`m` & Unbalanced `m = 3`
`D * t 0` Identities, Exact Pure-`ℚ` Harmonic / AM–GM Sandwich, & Simultaneous `(2, q)`-Adic Locks)**:
1. **All-`m` & Explicit Unbalanced `m = 3` Reduced `D * t 0` Identities (`2 ^ a 0` cancelled completely!)**:
   - All-`m` (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`, BOTH `q x ± c`): `D * t 0 = reducedCarrySum62 q c m a d`;
   - Unbalanced `m = 3` (BOTH `q x ± c`):
     `D * t 0 = c * (q ^ (a 1 + a 2) * (2 ^ (d 0 - 1) - 1) + q ^ a 2 * 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1) + 2 ^ (a 1 + d 0 - 1 + a 2 + d 1 - 1) * (2 ^ (d 2 - 1) - 1))`!
2. **Exact Two-Sided Pure-`ℚ` Reduced-`t_j` Harmonic / AM–GM Sandwich (ZERO `ℝ`!)**:
   Defining `H := reducedHarmonicSum62 q c m a d t`:
   - Plus (`q x + c`, `1 ≤ c`): **`1 + H ≤ (2 ^ S : ℚ) / (q ^ K : ℚ) ≤ (1 + H / m) ^ m`**!
   - Minus (`q x - c`, `∀ j < m, 1 ≤ t j`): **`1 - H ≤ (2 ^ S : ℚ) / (q ^ K : ℚ) ≤ (1 - H / m) ^ m`**!
3. **Simultaneous `(2, q)`-Adic `t_j` Valuation Locks (BOTH `q x ± c`)**:
   - Exact `2`-adic lock: when `c % 2 = 1` and `∀ j < m, 2 ≤ d j`, `t j % 2 = 1`,
     `2 ^ (d j - 1 + a j') ∣ (q ^ a j * t j ± (2 ^ (d j - 1) - 1) * c)`, AND
     `¬ (2 ^ (d j - 1 + a j' + 1) ∣ (q ^ a j * t j ± (2 ^ (d j - 1) - 1) * c))` (exact `v_2 = d j - 1 + a j'`!);
   - Exact `q`-adic lock (`∀` prime `p ∣ q`, `p ∤ c`, `∀ r ≤ a j`):
     `p ^ r ∣ t j' ↔ p ^ r ∣ (2 ^ (d j - 1) - 1)`, AND `q ^ a j ∣ (2 ^ (d j - 1 + a j') * t j' ∓ (2 ^ (d j - 1) - 1) * c)`!
   - Rigid `p ^ e`-valuation propagation (`∀` prime `p ∤ 2 q`, `e ≥ 1`):
     `(∀ j < m, p ^ e ∣ (2 ^ (d j - 1) - 1) * c) → (p ^ e ∣ t 0 ↔ ∀ j < m, p ^ e ∣ t j)`! -/
theorem universal_reduced_t_all_m_and_m3_D_identities_harmonic_amgm_sandwich_and_two_q_adic_locks :
    -- (1a) All-m reduced D * t 0 identity (2 ^ a 0 cancelled completely, BOTH signs)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m →
      (HetWaveCircuitPlus62 q c m x a d →
        (2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) * (((q - 2) * x 0 + c) / 2 ^ a 0) =
          reducedCarrySum62 q c m a d) ∧
      (HetWaveCircuitMinus62 q c m x a d →
        (q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) * (((q - 2) * x 0 - c) / 2 ^ a 0) =
          reducedCarrySum62 q c m a d)) ∧
    -- (1b) Explicit unbalanced m = 3 D * t 0 identity (BOTH signs)
    (∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q →
      (HetWaveCircuitPlus62 q c 3 x a d →
        (2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1) + (a 2 - 1 + d 2)) - q ^ (a 0 + a 1 + a 2)) *
            (((q - 2) * x 0 + c) / 2 ^ a 0) =
          c * (q ^ (a 1 + a 2) * (2 ^ (d 0 - 1) - 1) +
               q ^ a 2 * 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1) +
               2 ^ (a 1 + d 0 - 1 + a 2 + d 1 - 1) * (2 ^ (d 2 - 1) - 1))) ∧
      (HetWaveCircuitMinus62 q c 3 x a d →
        (q ^ (a 0 + a 1 + a 2) - 2 ^ (a 0 - 1 + d 0 + (a 1 - 1 + d 1) + (a 2 - 1 + d 2))) *
            (((q - 2) * x 0 - c) / 2 ^ a 0) =
          c * (q ^ (a 1 + a 2) * (2 ^ (d 0 - 1) - 1) +
               q ^ a 2 * 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1) +
               2 ^ (a 1 + d 0 - 1 + a 2 + d 1 - 1) * (2 ^ (d 2 - 1) - 1)))) ∧
    -- (2a) Exact pure-ℚ two-sided Harmonic / AM-GM sandwich (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ c → 1 ≤ m → HetWaveCircuitPlus62 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      let H := reducedHarmonicSum62 q c m a d t
      1 + H ≤ ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) ∧
      ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) ≤
        (1 + H / (m : ℚ)) ^ m) ∧
    -- (2b) Exact pure-ℚ two-sided Harmonic / AM-GM sandwich (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitMinus62 q c m x a d →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      (∀ j < m, 1 ≤ t j) →
      let H := reducedHarmonicSum62 q c m a d t
      1 - H ≤ ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) ∧
      ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) ≤
        (1 - H / (m : ℚ)) ^ m) ∧
    -- (3a) Simultaneous (2, q)-adic t_j valuation locks (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → HetWaveCircuitPlus62 q c m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      (∀ j < m,
        let j' := (j + 1) % m
        t j % 2 = 1 ∧
        2 ^ (d j - 1 + a j') ∣ (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) ∧
        ¬ (2 ^ (d j - 1 + a j' + 1) ∣ (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c)) ∧
        q ^ a j ∣ (2 ^ (d j - 1 + a j') * t j' - (2 ^ (d j - 1) - 1) * c)) ∧
      (∀ p r, Nat.Prime p → p ∣ q → ¬ (p ∣ c) → ∀ j < m, r ≤ a j →
        (p ^ r ∣ t ((j + 1) % m) ↔ p ^ r ∣ (2 ^ (d j - 1) - 1))) ∧
      (∀ p e, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        (∀ j < m, p ^ e ∣ (2 ^ (d j - 1) - 1) * c) → (p ^ e ∣ t 0 ↔ ∀ j < m, p ^ e ∣ t j))) ∧
    -- (3b) Simultaneous (2, q)-adic t_j valuation locks (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → HetWaveCircuitMinus62 q c m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      (∀ j < m,
        let j' := (j + 1) % m
        t j % 2 = 1 ∧
        2 ^ (d j - 1 + a j') ∣ (q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) ∧
        ¬ (2 ^ (d j - 1 + a j' + 1) ∣ (q ^ a j * t j - (2 ^ (d j - 1) - 1) * c)) ∧
        q ^ a j ∣ (2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c)) ∧
      (∀ p r, Nat.Prime p → p ∣ q → ¬ (p ∣ c) → ∀ j < m, r ≤ a j →
        (p ^ r ∣ t ((j + 1) % m) ↔ p ^ r ∣ (2 ^ (d j - 1) - 1))) ∧
      (∀ p e, Nat.Prime p → 3 ≤ p → ¬ (p ∣ q) →
        (∀ j < m, p ^ e ∣ (2 ^ (d j - 1) - 1) * c) → (p ^ e ∣ t 0 ↔ ∀ j < m, p ^ e ∣ t j))) := by
  have hcarry_fact : ∀ {q c m : ℕ} {a d : ℕ → ℕ}, 1 ≤ m → (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) →
      directCarrySum62 q c m a d = 2 ^ a 0 * reducedCarrySum62 q c m a d := by
    intro q c m a d hm hbd
    unfold directCarrySum62 reducedCarrySum62
    rw [← sumPref62_mul_left (2 ^ a 0)]
    apply sumPref62_congr
    intro j hj
    have hge : a 0 ≤ sumPref62 (fun i => a i - 1 + d i) j + a j := by
      by_cases hj0 : j = 0
      · subst hj0; simp [sumPref62]
      · have h1 : sumPref62 (fun i => a i - 1 + d i) 1 ≤ sumPref62 (fun i => a i - 1 + d i) j :=
          sumPref62_mono _ (by omega)
        simp only [sumPref62, zero_add] at h1
        have := hbd 0 (by omega)
        have := hbd j hj
        omega
    have h2split : 2 ^ (sumPref62 (fun i => a i - 1 + d i) j + a j) =
        2 ^ a 0 * 2 ^ (sumPref62 (fun i => a i - 1 + d i) j + a j - a 0) := by
      rw [← pow_add, Nat.add_sub_cancel' hge]
    rw [h2split]; ring
  have hall_m :
      ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m →
        (HetWaveCircuitPlus62 q c m x a d →
          (2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) * (((q - 2) * x 0 + c) / 2 ^ a 0) =
            reducedCarrySum62 q c m a d) ∧
        (HetWaveCircuitMinus62 q c m x a d →
          (q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) * (((q - 2) * x 0 - c) / 2 ^ a 0) =
            reducedCarrySum62 q c m a d) := by
    intro q c m x a d hq hm
    constructor
    · intro hC
      have hfull := full_D_identity_plus_62 hq hC
      rw [hcarry_fact hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)] at hfull
      have ht0 := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      have hmul : 2 ^ a 0 * ((2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) *
          (((q - 2) * x 0 + c) / 2 ^ a 0)) = 2 ^ a 0 * reducedCarrySum62 q c m a d := by
        calc 2 ^ a 0 * ((2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) *
              (((q - 2) * x 0 + c) / 2 ^ a 0))
            = (2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) *
                (2 ^ a 0 * (((q - 2) * x 0 + c) / 2 ^ a 0)) := by ring
          _ = (2 ^ sumPref62 (fun i => a i - 1 + d i) m - q ^ sumPref62 a m) * ((q - 2) * x 0 + c) := by
              rw [ht0]
          _ = 2 ^ a 0 * reducedCarrySum62 q c m a d := hfull
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    · intro hC
      have hfull := full_D_identity_minus_62 hq hm hC
      rw [hcarry_fact hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)] at hfull
      have ht0 := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      have hmul : 2 ^ a 0 * ((q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) *
          (((q - 2) * x 0 - c) / 2 ^ a 0)) = 2 ^ a 0 * reducedCarrySum62 q c m a d := by
        calc 2 ^ a 0 * ((q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) *
              (((q - 2) * x 0 - c) / 2 ^ a 0))
            = (q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) *
                (2 ^ a 0 * (((q - 2) * x 0 - c) / 2 ^ a 0)) := by ring
          _ = (q ^ sumPref62 a m - 2 ^ sumPref62 (fun i => a i - 1 + d i) m) * ((q - 2) * x 0 - c) := by
              rw [ht0]
          _ = 2 ^ a 0 * reducedCarrySum62 q c m a d := hfull
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hsum_ad : ∀ {m : ℕ} {a d : ℕ → ℕ}, 1 ≤ m → (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) →
      sumPref62 (fun j => d j - 1 + a ((j + 1) % m)) m = sumPref62 (fun j => a j - 1 + d j) m := by
    intro m a d hm hbd
    have hsplit : ∀ f g n, sumPref62 (fun j => f j + g j) n = sumPref62 f n + sumPref62 g n := by
      intro f g n
      induction n with
      | zero => simp [sumPref62]
      | succ n ih => simp only [sumPref62, ih]; omega
    have h1 : sumPref62 (fun j => d j - 1 + a ((j + 1) % m)) m =
        sumPref62 (fun j => d j - 1) m + sumPref62 a m := by
      rw [hsplit, sumPref62_shift_mod a hm]
    have h2 : sumPref62 (fun j => a j - 1 + d j) m =
        sumPref62 (fun j => d j - 1) m + sumPref62 a m := by
      have hcongr : sumPref62 (fun j => a j - 1 + d j) m =
          sumPref62 (fun j => (d j - 1) + a j) m :=
        sumPref62_congr m (fun j hj => by have := hbd j hj; omega)
      rw [hcongr, hsplit]
    omega
  refine ⟨hall_m, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1b) Explicit unbalanced m = 3 D * t 0 identity
    intro q c x a d hq
    have hred3 : ∀ (ha0 : 1 ≤ a 0) (ha1 : 1 ≤ a 1) (ha2 : 1 ≤ a 2) (hd0 : 1 ≤ d 0) (hd1 : 1 ≤ d 1),
        reducedCarrySum62 q c 3 a d =
          c * (q ^ (a 1 + a 2) * (2 ^ (d 0 - 1) - 1) +
               q ^ a 2 * 2 ^ (a 1 + d 0 - 1) * (2 ^ (d 1 - 1) - 1) +
               2 ^ (a 1 + d 0 - 1 + a 2 + d 1 - 1) * (2 ^ (d 2 - 1) - 1)) := by
      intro ha0 ha1 ha2 hd0 hd1
      unfold reducedCarrySum62
      simp only [sumPref62, sumTail62, zero_add]
      rw [show a 0 + a 1 + a 2 - a 0 = a 1 + a 2 by omega,
          show a 0 + a 1 + a 2 - (a 0 + a 1) = a 2 by omega,
          show a 0 + a 1 + a 2 - (a 0 + a 1 + a 2) = 0 by omega,
          show a 0 - a 0 = 0 by omega,
          show a 0 - 1 + d 0 + a 1 - a 0 = a 1 + d 0 - 1 by omega,
          show a 0 - 1 + d 0 + (a 1 - 1 + d 1) + a 2 - a 0 = a 1 + d 0 - 1 + a 2 + d 1 - 1 by omega,
          pow_zero, one_mul]
      ring
    have hS3 : sumPref62 (fun i => a i - 1 + d i) 3 =
        a 0 - 1 + d 0 + (a 1 - 1 + d 1) + (a 2 - 1 + d 2) := by simp [sumPref62]
    have hK3 : sumPref62 a 3 = a 0 + a 1 + a 2 := by simp [sumPref62]
    constructor
    · intro hC
      have h := (hall_m hq (by decide)).1 hC
      rw [hS3, hK3, hred3 (hC.1 0 (by decide)).1 (hC.1 1 (by decide)).1 (hC.1 2 (by decide)).1
        (hC.1 0 (by decide)).2.1 (hC.1 1 (by decide)).2.1] at h
      exact h
    · intro hC
      have h := (hall_m hq (by decide)).2 hC
      rw [hS3, hK3, hred3 (hC.1 0 (by decide)).1 (hC.1 1 (by decide)).1 (hC.1 2 (by decide)).1
        (hC.1 0 (by decide)).2.1 (hC.1 1 (by decide)).2.1] at h
      exact h
  · -- (2a) Exact pure-ℚ two-sided Harmonic / AM-GM sandwich (q x + c)
    intro q c m x a d hq hc hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    set δ : ℕ → ℚ := fun j => (((2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) / ((q ^ a j * t j : ℕ) : ℚ)
    have ht_pos : ∀ j < m, 1 ≤ t j := by
      intro j hj
      have hmul : 2 ^ a j * t j = (q - 2) * x j + c := Nat.mul_div_cancel' (hC.2.2 j hj)
      by_contra h0
      have htj0 : t j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [htj0, mul_zero] at hmul; omega
    have hprod_nat : prodPref62 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref62 (fun j => a j - 1 + d j) m * prodPref62 t m := by
      calc prodPref62 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m
          = prodPref62 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
              prodPref62_congr m (fun j hj => reduced_t_rec_plus_62 hq hm hC hj)
        _ = prodPref62 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
              prodPref62 (fun j => t ((j + 1) % m)) m := prodPref62_mul _ _ m
        _ = 2 ^ sumPref62 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref62 t m := by
              rw [prodPref62_pow, prodPref62_shift_mod t hm]
        _ = 2 ^ sumPref62 (fun j => a j - 1 + d j) m * prodPref62 t m := by
              rw [hsum_ad hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
    have hprod_ratio : prodPrefQ62 (fun j => 1 + δ j) m =
        ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) := by
      have hterm : ∀ j < m, 1 + δ j =
          ((q ^ a j * t j + (2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) / ((q ^ a j * t j : ℕ) : ℚ) := by
        intro j hj
        have hden0 : ((q ^ a j * t j : ℕ) : ℚ) ≠ 0 := by
          have : 0 < q ^ a j * t j := Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)
          positivity
        dsimp only [δ]
        rw [Nat.cast_add, add_div, div_self hden0]
      rw [prodPrefQ62_congr m hterm, prodPrefQ62_div, ← prodPrefQ62_natCast, ← prodPrefQ62_natCast,
          hprod_nat, prodPref62_mul, prodPref62_pow]
      have hpt0 : (prodPref62 t m : ℚ) ≠ 0 := by
        have hpos : ∀ n ≤ m, 0 < prodPref62 t n := by
          intro n
          induction n with
          | zero => intro _; simp [prodPref62]
          | succ n ih =>
            intro hn; simp only [prodPref62]
            exact Nat.mul_pos (ih (by omega)) (ht_pos n (by omega))
        have := hpos m le_rfl; positivity
      push_cast
      rw [mul_div_mul_right _ _ hpt0]
    have hδ0 : ∀ j < m, 0 ≤ δ j := fun j _ => by dsimp only [δ]; positivity
    have h1δ0 : ∀ j < m, 0 ≤ 1 + δ j := fun j hj => by linarith [hδ0 j hj]
    have hsum1 : sumPrefQ62 (fun j => 1 + δ j) m / (m : ℚ) =
        1 + reducedHarmonicSum62 q c m a d t / (m : ℚ) := by
      rw [sumPrefQ62_add, sumPrefQ62_const]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      rw [add_div, mul_one, div_self hm0]
      rfl
    rw [← hprod_ratio]
    refine ⟨bernoulli_plus_rat_62 δ m hδ0, ?_⟩
    rw [← hsum1]
    exact amgm_rat_62 hm (fun j => 1 + δ j) h1δ0
  · -- (2b) Exact pure-ℚ two-sided Harmonic / AM-GM sandwich (q x - c)
    intro q c m x a d hq hm hC t ht_pos
    dsimp only
    set δ : ℕ → ℚ := fun j => (((2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) / ((q ^ a j * t j : ℕ) : ℚ)
    have hprod_nat : prodPref62 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref62 (fun j => a j - 1 + d j) m * prodPref62 t m := by
      calc prodPref62 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m
          = prodPref62 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
              prodPref62_congr m (fun j hj => Nat.sub_eq_of_eq_add (reduced_t_rec_minus_62 hq hm hC hj))
        _ = prodPref62 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
              prodPref62 (fun j => t ((j + 1) % m)) m := prodPref62_mul _ _ m
        _ = 2 ^ sumPref62 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref62 t m := by
              rw [prodPref62_pow, prodPref62_shift_mod t hm]
        _ = 2 ^ sumPref62 (fun j => a j - 1 + d j) m * prodPref62 t m := by
              rw [hsum_ad hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
    have hle_sub : ∀ j < m, (2 ^ (d j - 1) - 1) * c ≤ q ^ a j * t j := by
      intro j hj
      have hrec := reduced_t_rec_minus_62 hq hm hC hj
      change q ^ a j * t j = _ + (2 ^ (d j - 1) - 1) * c at hrec
      omega
    have hprod_ratio : prodPrefQ62 (fun j => 1 - δ j) m =
        ((2 ^ sumPref62 (fun j => a j - 1 + d j) m : ℕ) : ℚ) / ((q ^ sumPref62 a m : ℕ) : ℚ) := by
      have hterm : ∀ j < m, 1 - δ j =
          ((q ^ a j * t j - (2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) / ((q ^ a j * t j : ℕ) : ℚ) := by
        intro j hj
        have hden0 : ((q ^ a j * t j : ℕ) : ℚ) ≠ 0 := by
          have : 0 < q ^ a j * t j := Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)
          positivity
        dsimp only [δ]
        rw [Nat.cast_sub (hle_sub j hj), sub_div, div_self hden0]
      rw [prodPrefQ62_congr m hterm, prodPrefQ62_div, ← prodPrefQ62_natCast, ← prodPrefQ62_natCast,
          hprod_nat, prodPref62_mul, prodPref62_pow]
      have hpt0 : (prodPref62 t m : ℚ) ≠ 0 := by
        have hpos : ∀ n ≤ m, 0 < prodPref62 t n := by
          intro n
          induction n with
          | zero => intro _; simp [prodPref62]
          | succ n ih =>
            intro hn; simp only [prodPref62]
            exact Nat.mul_pos (ih (by omega)) (ht_pos n (by omega))
        have := hpos m le_rfl; positivity
      push_cast
      rw [mul_div_mul_right _ _ hpt0]
    have hδ01 : ∀ j < m, 0 ≤ δ j ∧ δ j ≤ 1 := by
      intro j hj
      have hden_pos : (0 : ℚ) < ((q ^ a j * t j : ℕ) : ℚ) := by
        have : 0 < q ^ a j * t j := Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)
        positivity
      have hle_q : (((2 ^ (d j - 1) - 1) * c : ℕ) : ℚ) ≤ ((q ^ a j * t j : ℕ) : ℚ) := by
        exact_mod_cast hle_sub j hj
      refine ⟨by dsimp only [δ]; positivity, ?_⟩
      dsimp only [δ]
      exact (div_le_one hden_pos).mpr hle_q
    have h1δ0 : ∀ j < m, 0 ≤ 1 - δ j := fun j hj => by linarith [(hδ01 j hj).2]
    have hsum1 : sumPrefQ62 (fun j => 1 - δ j) m / (m : ℚ) =
        1 - reducedHarmonicSum62 q c m a d t / (m : ℚ) := by
      rw [sumPrefQ62_sub, sumPrefQ62_const]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      rw [sub_div, mul_one, div_self hm0]
      rfl
    rw [← hprod_ratio]
    refine ⟨bernoulli_minus_rat_62 δ m hδ01, ?_⟩
    rw [← hsum1]
    exact amgm_rat_62 hm (fun j => 1 - δ j) h1δ0
  · -- (3a) Simultaneous (2, q)-adic t_j valuation locks (q x + c)
    intro q c m x a d hq hqodd hcodd hm hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    have ht_odd : ∀ j < m, t j % 2 = 1 := by
      intro j hj
      have hrec : q ^ a j * t j + (2 ^ (d j - 1) - 1) * c =
          2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := reduced_t_rec_plus_62 hq hm hC hj
      have hdj : 2 ≤ d j := hd2 j hj
      have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
      have h2d : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_62 (by omega)
      have hdm : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
      have h2r : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_62 (by omega)
      have hqa : q ^ a j % 2 = 1 := pow_odd_mod_two_62 hqodd (a j)
      have hmod := congrArg (· % 2) hrec
      rw [Nat.add_mod, Nat.mul_mod (q ^ a j), hqa, Nat.mul_mod (2 ^ (d j - 1) - 1), hdm, hcodd,
          Nat.mul_mod (2 ^ _), h2r] at hmod
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      set j' := (j + 1) % m
      have hj' : j' < m := Nat.mod_lt _ (by omega)
      have hrec : q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' :=
        reduced_t_rec_plus_62 hq hm hC hj
      refine ⟨ht_odd j hj, ⟨t j', hrec⟩, ?_, ?_⟩
      · intro h
        rw [hrec, pow_succ] at h
        have h2t : 2 ∣ t j' := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
        have := Nat.mod_eq_zero_of_dvd h2t
        have := ht_odd j' hj'
        omega
      · exact ⟨t j, Nat.sub_eq_of_eq_add hrec.symm⟩
    · intro p r hp hpq hpc j hj hra
      set j' := (j + 1) % m
      have hrec : q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' :=
        reduced_t_rec_plus_62 hq hm hC hj
      have hpodd : p % 2 = 1 := by
        obtain ⟨k, hk⟩ := hpq
        have h2 := congrArg (· % 2) hk
        rw [hqodd, Nat.mul_mod] at h2
        by_contra h; have hp0 : p % 2 = 0 := by omega
        rw [hp0] at h2; omega
      have hcop2 : Nat.Coprime (p ^ r) (2 ^ (d j - 1 + a j')) :=
        (nat_coprime_two_pow_odd_62 hpodd _).pow_right r |>.symm
      have hcopc : Nat.Coprime (p ^ r) c := (hp.coprime_iff_not_dvd.mpr hpc).pow_left r
      have hpr_q : p ^ r ∣ q ^ a j * t j :=
        dvd_mul_of_dvd_left (Nat.dvd_trans (pow_dvd_pow_of_dvd hpq r) (Nat.pow_dvd_pow q hra)) _
      constructor
      · intro htj'
        have hR : p ^ r ∣ 2 ^ (d j - 1 + a j') * t j' := dvd_mul_of_dvd_right htj' _
        rw [← hrec] at hR
        exact hcopc.dvd_of_dvd_mul_right ((Nat.dvd_add_right hpr_q).mp hR)
      · intro hdm
        have hR : p ^ r ∣ 2 ^ (d j - 1 + a j') * t j' := by
          rw [← hrec]; exact Nat.dvd_add hpr_q (dvd_mul_of_dvd_left hdm c)
        exact hcop2.dvd_of_dvd_mul_left hR
    · intro p e hp hp3 hpq hpc
      have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
      have hcop2 : ∀ n, Nat.Coprime (p ^ e) (2 ^ n) := fun n =>
        (nat_coprime_two_pow_odd_62 hpodd n).pow_right e |>.symm
      constructor
      · intro ht0 j hj
        induction j with
        | zero => exact ht0
        | succ j ih =>
          have hprev := ih (by omega)
          have hrec : q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) := by
            have := reduced_t_rec_plus_62 hq hm hC (j := j) (by omega)
            rwa [Nat.mod_eq_of_lt hj] at this
          have hR : p ^ e ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) := by
            rw [← hrec]
            exact Nat.dvd_add (dvd_mul_of_dvd_right hprev _) (hpc j (by omega))
          exact (hcop2 _).dvd_of_dvd_mul_left hR
      · intro hall; exact hall 0 (by omega)
  · -- (3b) Simultaneous (2, q)-adic t_j valuation locks (q x - c)
    intro q c m x a d hq hqodd hcodd hm hC hd2
    dsimp only
    set t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    have ht_odd : ∀ j < m, t j % 2 = 1 := by
      intro j hj
      have hrec : q ^ a j * t j =
          2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c :=
        reduced_t_rec_minus_62 hq hm hC hj
      have hdj : 2 ≤ d j := hd2 j hj
      have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
      have h2d : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_62 (by omega)
      have hdm : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
      have h2r : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_62 (by omega)
      have hqa : q ^ a j % 2 = 1 := pow_odd_mod_two_62 hqodd (a j)
      have hmod := congrArg (· % 2) hrec
      rw [Nat.mul_mod (q ^ a j), hqa, Nat.add_mod, Nat.mul_mod (2 ^ _), h2r,
          Nat.mul_mod (2 ^ (d j - 1) - 1), hdm, hcodd] at hmod
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      set j' := (j + 1) % m
      have hj' : j' < m := Nat.mod_lt _ (by omega)
      have hrec : q ^ a j * t j = 2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c :=
        reduced_t_rec_minus_62 hq hm hC hj
      have hsub : q ^ a j * t j - (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' :=
        Nat.sub_eq_of_eq_add hrec
      refine ⟨ht_odd j hj, ⟨t j', hsub⟩, ?_, ?_⟩
      · intro h
        rw [hsub, pow_succ] at h
        have h2t : 2 ∣ t j' := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
        have := Nat.mod_eq_zero_of_dvd h2t
        have := ht_odd j' hj'
        omega
      · exact ⟨t j, hrec.symm⟩
    · intro p r hp hpq hpc j hj hra
      set j' := (j + 1) % m
      have hrec : q ^ a j * t j = 2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c :=
        reduced_t_rec_minus_62 hq hm hC hj
      have hpodd : p % 2 = 1 := by
        obtain ⟨k, hk⟩ := hpq
        have h2 := congrArg (· % 2) hk
        rw [hqodd, Nat.mul_mod] at h2
        by_contra h; have hp0 : p % 2 = 0 := by omega
        rw [hp0] at h2; omega
      have hcop2 : Nat.Coprime (p ^ r) (2 ^ (d j - 1 + a j')) :=
        (nat_coprime_two_pow_odd_62 hpodd _).pow_right r |>.symm
      have hcopc : Nat.Coprime (p ^ r) c := (hp.coprime_iff_not_dvd.mpr hpc).pow_left r
      have hpr_q : p ^ r ∣ q ^ a j * t j :=
        dvd_mul_of_dvd_left (Nat.dvd_trans (pow_dvd_pow_of_dvd hpq r) (Nat.pow_dvd_pow q hra)) _
      constructor
      · intro htj'
        have hR : p ^ r ∣ 2 ^ (d j - 1 + a j') * t j' := dvd_mul_of_dvd_right htj' _
        rw [hrec] at hpr_q
        exact hcopc.dvd_of_dvd_mul_right ((Nat.dvd_add_right hR).mp hpr_q)
      · intro hdm
        rw [hrec] at hpr_q
        have hR : p ^ r ∣ 2 ^ (d j - 1 + a j') * t j' :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left hdm c)).mp hpr_q
        exact hcop2.dvd_of_dvd_mul_left hR
    · intro p e hp hp3 hpq hpc
      have hpodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
      have hcop2 : ∀ n, Nat.Coprime (p ^ e) (2 ^ n) := fun n =>
        (nat_coprime_two_pow_odd_62 hpodd n).pow_right e |>.symm
      constructor
      · intro ht0 j hj
        induction j with
        | zero => exact ht0
        | succ j ih =>
          have hprev := ih (by omega)
          have hrec : q ^ a j * t j = 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) + (2 ^ (d j - 1) - 1) * c := by
            have := reduced_t_rec_minus_62 hq hm hC (j := j) (by omega)
            rwa [Nat.mod_eq_of_lt hj] at this
          have hL : p ^ e ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) + (2 ^ (d j - 1) - 1) * c := by
            rw [← hrec]; exact dvd_mul_of_dvd_right hprev _
          have hR : p ^ e ∣ 2 ^ (d j - 1 + a (j + 1)) * t (j + 1) :=
            (Nat.dvd_add_left (hpc j (by omega))).mp hL
          exact (hcop2 _).dvd_of_dvd_mul_left hR
      · intro hall; exact hall 0 (by omega)

/-! ## §4. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 4 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Literally verifies EVERY mechanism across ALL four mandatory axes:
1. `3x + 1 {1}`: exact `m = 1` Harmonic / AM–GM equality (`1 + 1/3 = 4/3 = (1 + 1/3)^1`) & exact `v_2 = 2`;
2. ALL THREE positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), INCLUDING the sharp
   two-sided Harmonic / AM–GM sandwich on `{17, 43, 27}` (`1 + 318/13325 < 128/125 < (1 + 159/13325)^2`)
   and exact `2`-adic locks (`2^3 ∣ 328, 2^4 ∤ 328`; `2^4 ∣ 208, 2^5 ∤ 208`);
3. BOTH positive `3x - 1` cycles (`{5, 7}` exact equality `1 - 1/9 = 8/9`; `{17..91}` sharp two-sided
   sandwich `1 - 26/405 < 2048/2187 < (1 - 13/405)^2` & exact `2`-adic locks `2^4 ∣ 80, 2^5 ∤ 80`
   & `2^7 ∣ 128, 2^8 ∤ 128`);
4. Affine `3x + 5 {23, 37, 29}` (sharp sandwich `1 + 190/1071 < 32/27 < (1 + 95/1071)^2`),
   `ℤ_{(2)} {5/7, 11/7}` (exact equality `1 + 7/9 = 16/9`), exact unbalanced `m = 3` `2 ^ a 0`-cancelled
   algebra, AND explicit `p ≡ 1 (mod r)` cubic (`p = 439, 499, 13, 19, 31`) & quintic (`p = 431`)
   witnesses (`439 ∤ geomSum62 3 4 3`, `499 ∤ geomSum62 3 4 3`, `431 ∤ geomSum62 3 4 5`)! -/
theorem wave62_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}
    ((1 : ℚ) + 1 / 3 = 4 / 3 ∧ 2 ^ 2 ∣ (3 ^ 1 * 1 + 1) ∧ ¬ (2 ^ 3 ∣ (3 ^ 1 * 1 + 1))) ∧
    -- (2) ALL THREE 5x + 1 cycles: exact sandwich & 2-adic locks
    (((1 : ℚ) + 7 / 25 = 32 / 25) ∧
     ((1 : ℚ) + 3 / 125 = 128 / 125) ∧
     ((1 : ℚ) + 318 / 13325 < 128 / 125 ∧ (128 : ℚ) / 125 < (1 + 159 / 13325) ^ 2) ∧
     (2 ^ 3 ∣ (5 ^ 2 * 13 + 3) ∧ ¬ (2 ^ 4 ∣ (5 ^ 2 * 13 + 3))) ∧
     (2 ^ 4 ∣ (5 ^ 1 * 41 + 3) ∧ ¬ (2 ^ 5 ∣ (5 ^ 1 * 41 + 3)))) ∧
    -- (3) BOTH 3x - 1 cycles: {5, 7} & {17..91} exact sandwich & 2-adic locks
    (((1 : ℚ) - 1 / 9 = 8 / 9) ∧
     ((1 : ℚ) - 26 / 405 < 2048 / 2187 ∧ (2048 : ℚ) / 2187 < (1 - 13 / 405) ^ 2) ∧
     (2 ^ 4 ∣ (3 ^ 4 * 1 - 1) ∧ ¬ (2 ^ 5 ∣ (3 ^ 4 * 1 - 1))) ∧
     (2 ^ 7 ∣ (3 ^ 3 * 5 - 7) ∧ ¬ (2 ^ 8 ∣ (3 ^ 3 * 5 - 7)))) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29}, Z_(2) {5/7, 11/7}, & exact unbalanced m = 3 algebra
    (((1 : ℚ) + 190 / 1071 < 32 / 27 ∧ (32 : ℚ) / 27 < (1 + 95 / 1071) ^ 2) ∧
     ((1 : ℚ) + 7 / 9 = 16 / 9) ∧
     (directCarrySum62 3 1 3 (fun j => if j = 0 then 2 else if j = 1 then 1 else 3)
        (fun j => if j = 0 then 2 else if j = 1 then 3 else 4) =
      2 ^ 2 * (3 ^ 4 * 1 + 3 ^ 3 * 2 ^ 2 * 3 + 2 ^ 7 * 7))) ∧
    -- (4b) First-ever p ≡ 1 (mod r) cubic (439, 499, 13, 19, 31) & quintic (431) witnesses
    ((439 % 9 = 7 ∧ (2 : ZMod 439) ^ 146 = 1 ∧ (3 : ZMod 439) ^ 146 = 1 ∧ geomSum62 3 4 3 % 439 ≠ 0) ∧
     (499 % 9 = 4 ∧ (2 : ZMod 499) ^ 166 = 1 ∧ (3 : ZMod 499) ^ 166 = 1 ∧ geomSum62 3 4 3 % 499 ≠ 0) ∧
     (431 % 25 = 6 ∧ (2 : ZMod 431) ^ 86 = 1 ∧ (3 : ZMod 431) ^ 86 = 1 ∧ geomSum62 3 4 5 % 431 ≠ 0) ∧
     ((2 : ZMod 13) ^ 4 = (3 : ZMod 13) ^ 4 ∧ (2 : ZMod 13) ^ 4 ≠ 1) ∧
     ((2 : ZMod 19) ^ 6 = (3 : ZMod 19) ^ 6 ∧ (2 : ZMod 19) ^ 6 ≠ 1) ∧
     ((2 : ZMod 31) ^ 10 = 1 ∧ (3 : ZMod 31) ^ 10 ≠ 1)) := by
  refine ⟨⟨by norm_num, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩,
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by decide⟩,
    ⟨⟨by decide, zmod_pow_439_499_431_62.1.1, zmod_pow_439_499_431_62.1.2, by decide⟩,
     ⟨by decide, zmod_pow_439_499_431_62.2.1.1, zmod_pow_439_499_431_62.2.1.2, by decide⟩,
     ⟨by decide, zmod_pow_439_499_431_62.2.2.1, zmod_pow_439_499_431_62.2.2.2, by decide⟩,
     by decide, by decide, by decide⟩⟩

end UniversalGeneralPrimeRAdicLayerTrichotomyAndReducedTHarmonicAMGMDuality

end
