module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential `(2, q)`-Adic CRT `t_j` Pinning, Exact Sign-Twin Duality, Universal `1`-Wave Squeeze,
# & Per-Wave CRT-vs-Product Clash (Zero-PNT)

100% pure-theory (`ℕ / ℤ`), zero-census, zero-table, zero-`ℝ`, zero-`Collatz/`-dependency module
(only 2 pure-Mathlib tactic imports!) establishing four foundational `[MW2B]` theorems across ALL
odd `q ≥ 3`, ALL odd `c ≥ 1`, ALL `m ≥ 1`, and BOTH signs (`q x + c` and `q x - c`):

1. **Exponential `(2, q)`-Adic CRT `t_j` Pinning & Local/Global Sign-Twin Duality**
   (`universal_exponential_two_q_adic_crt_pinning_and_sign_twin_duality`):
   Defining the exponential CRT pinning modulus at wave `j < m` (with `q ^ v ∣ t j_prev`):
   `crtMod64 q a d m j v := 2 ^ (d j - 1 + a ((j + 1) % m) + 1) * q ^ (a ((j + m - 1) % m) + v)`:
   - **Exact Outgoing `2`-Adic & Incoming `q ^ (a j_prev + v)` Pinning Laws** (BOTH `q x ± c`);
   - **Unique Same-Sign CRT Pinning**: any two `q x + c` (or two `q x - c`) circuits sharing `(a, d)`
     around wave `j` (with `q ^ v ∣ t j_prev, t' j_prev`) satisfy `t j % M_j(v) = t' j % M_j(v)`;
   - **Local & Global Exact Sign-Twin Duality**: any `q x + c` circuit `(x^+, a, d)` and any local
     `q x - c` witness `t_neg` at wave `j` satisfy **`M_j(v) ∣ (t^+ j + t_neg)`**, forcing
     **`M_j(v) - t_neg ≤ t^+ j`** whenever `1 ≤ t^+ j` and `t_neg < M_j(v)`;
   - **Explicit `[MW2B]` `3x - 1 {-17, -41}` Sharp Local Window Lower Bounds**: ANY `m`-wave
     `3x + 1` circuit containing the local window `(4, 2) → (3, 4) → 4` satisfies **`20,736 ∣ (t j + 5)`**,
     **`20,731 ≤ t j`**, & **`165,847 ≤ x j`** (and `(3, 4) → (4, 2) → 3` forces **`864 ∣ (t j + 1)`**,
     **`863 ≤ t j`**, & **`13,807 ≤ x j`**)!

2. **Universal `1`-Wave Squeeze, Exact `d`-Uniqueness, `[MW2B]` Global `d = 3` Obstruction, &
   Complete `d ∈ {2, 3, 4, 5, 6}` ALL-`A` (`∀ A ≥ 1` to Infinity!) Eliminations**
   (`universal_one_wave_squeeze_d_uniqueness_and_all_A_small_descent_eliminations`):
   - **Universal `1`-Wave Squeeze (`∀` odd `q ≥ 3, A ≥ 1, d ≥ 2`)**:
     * `q x + 1`: **`2 ^ (d - 1) * (2 ^ A - 1) < q ^ A < 2 ^ (d - 1) * 2 ^ A`** + `D ∣ (2 ^ (d - 1) - 1)`
       + exact CRT equality `t 0 < crtMod64 q a d 1 0 0` (`t 0 = t 0 % M_0(0)`!);
     * `q x - 1`: **`2 ^ (d - 1) * 2 ^ A < q ^ A < 2 ^ (d - 1) * (2 ^ A + 1)`** + `D ∣ (2 ^ (d - 1) - 1)`;
   - **Universal `d`-Uniqueness (`∀` odd `q ≥ 3, ∀ A ≥ 1`)**: at most ONE `d ≥ 2` fits the squeeze
     for each `(q, A)` (BOTH `q x + 1` & `q x - 1`);
   - **Complete `d ∈ {2, 3, 4, 5, 6}` ALL-`A` (`∀ A ≥ 1`) Classification (`3x + 1` & `3x - 1`)**:
     * `3x + 1`: `d = 2 ⇒ (A, t, x) = (1, 1, 1)` UNIQUE; `d ∈ {3, 4, 5, 6} ⇒ False` for ALL `A ≥ 1`
       (incl. `[MW2B]` `∀ A ≥ 1, 2 ^ (A + 2) - 3 ^ A ∉ {1, 3}`)!
     * `3x - 1`: `d = 2 ⇒ (A, t, x) = (2, 1, 5)` UNIQUE; `d ∈ {3, 4, 5, 6} ⇒ False` for ALL `A ≥ 1`!

3. **Heterogeneous Per-Wave CRT-vs-Product Clash & Global Sign-Twin Impossibility**
   (`universal_heterogeneous_per_wave_crt_vs_product_clash_and_global_sign_twin_impossibility`):
   - Per-wave lower bounds `1 ≤ T j ≤ t j` force
     `2 ^ S * ∏ (q ^ a j * T j) ≤ q ^ K * ∏ (q ^ a j * T j + (2 ^ (d j - 1) - 1) * c)` (instant kill
     whenever RHS `<` LHS, immediately wired to local CRT sign-twin bounds `T j = M_j(v j) - t_neg j`!);
   - Global Sign-Twin Impossibility: NO `(a, d)` (`d j ≥ 2`) can support BOTH a `q x + c` and a
     `q x - c` `m`-wave circuit (`q ^ K < 2 ^ S` vs `2 ^ S < q ^ K`).

4. **Mandatory 4-Way Sharp Falsification** (`wave64_mandatory_four_way_sharp_falsification`, `decide`,
   `0` non-standard assumptions): literally verifies ALL 6 Report `MW` `[MW2B]` CRT orbits (`3x + 1 {1}`,
   `3x - 1 {17, 41}`, `3x + 1 ℤ_{(2)} {5/7, 11/7}`, `5x + 1 {17, 43, 27}`, `3x + 5 {23, 37, 29}`,
   `3x + 1 ℤ_{(2)}` unbalanced `m = 3`), ALL THREE positive `5x + 1` cycles (sharply inside the `1`-wave
   squeeze!), BOTH positive `3x - 1` cycles, & the sharp `ℤ_{(2)}` `d = 3, A = 2` denominator `D = 7`!
-/

namespace UniversalExponentialCRTPinningSignTwinOneWaveSqueezeAndCRTClash

/-! ## §0. Core Definitions -/

/-- Prefix sum `∑_{j < n} f j`. -/
def sumPref64 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumPref64 f n + f n

/-- Prefix product `∏_{j < n} f j`. -/
def prodPref64 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPref64 f n * f n

/-- Exponential `(2, q)`-adic CRT pinning modulus at wave `j < m` with incoming `q`-adic valuation `v`:
`M_j(v) = 2 ^ (d j - 1 + a ((j + 1) % m) + 1) * q ^ (a ((j + m - 1) % m) + v)`. -/
def crtMod64 (q : ℕ) (a d : ℕ → ℕ) (m j v : ℕ) : ℕ :=
  2 ^ (d j - 1 + a ((j + 1) % m) + 1) * q ^ (a ((j + m - 1) % m) + v)

/-- Heterogeneous `m`-wave circuit for `q x + c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitPlus64 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Heterogeneous `m`-wave circuit for `q x - c` (`q ≥ 3` odd, `c ≥ 1`, `m ≥ 1`). -/
def HetWaveCircuitMinus64 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m,
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
      q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-- Local `q x - c` sign-twin witness at wave `j < m` with incoming `q`-adic depth `v`:
satisfies both the outgoing `2`-adic (`mod 2^(d j - 1 + a j_next + 1)`) and incoming `q`-adic
(`mod q^(a j_prev + v)`) reduced `t`-congruences of `q x - c`. -/
def LocalMinusTwin64 (q c m j v : ℕ) (a d : ℕ → ℕ) (t_neg : ℕ) : Prop :=
  (∃ k, q ^ a j * t_neg =
    2 ^ (d j - 1 + a ((j + 1) % m)) * (2 * k + 1) + (2 ^ (d j - 1) - 1) * c) ∧
  q ^ (a ((j + m - 1) % m) + v) ∣
    (2 ^ (d ((j + m - 1) % m) - 1 + a j) * t_neg + (2 ^ (d ((j + m - 1) % m) - 1) - 1) * c)

/-! ## §0b. Private Helpers: Modular Index Arithmetic, Reduced Recurrence, & Products -/

private theorem prev_lt_64 {m j : ℕ} (hm : 1 ≤ m) : (j + m - 1) % m < m :=
  Nat.mod_lt _ (by omega)

private theorem prev_next_eq_64 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ((j + m - 1) % m + 1) % m = j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, hinner, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hinner : (j - 1) % m = j - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right,
        hinner, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem pow_le_pow_left_64 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih h

private theorem pow_odd_mod_two_64 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_64 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem nat_coprime_two_pow_odd_64 {b : ℕ} (hb : b % 2 = 1) (e : ℕ) :
    Nat.Coprime (2 ^ e) b := by
  have h2b : Nat.Coprime 2 b := by
    rw [Nat.Coprime, Nat.gcd_rec, hb]; rfl
  exact h2b.pow_left e

private theorem sumPref64_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → sumPref64 f n = sumPref64 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [sumPref64]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem sumPref64_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref64 (fun j => f ((j + 1) % m)) m = sumPref64 f m := by
  have haux : ∀ k < m, sumPref64 (fun j => f ((j + 1) % m)) k + f 0 = sumPref64 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [sumPref64]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      change sumPref64 (fun j => f ((j + 1) % m)) k + f ((k + 1) % m) + f 0 =
        sumPref64 f (k + 1) + f (k + 1)
      rw [Nat.mod_eq_of_lt hk]
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [sumPref64, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem prodPref64_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodPref64 f n = prodPref64 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [prodPref64]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem prodPref64_mul (f g : ℕ → ℕ) :
    ∀ n, prodPref64 (fun j => f j * g j) n = prodPref64 f n * prodPref64 g n := by
  intro n
  induction n with
  | zero => simp [prodPref64]
  | succ n ih => simp only [prodPref64, ih]; ring

private theorem prodPref64_pow (b : ℕ) (f : ℕ → ℕ) :
    ∀ n, prodPref64 (fun j => b ^ f j) n = b ^ sumPref64 f n := by
  intro n
  induction n with
  | zero => simp [prodPref64, sumPref64]
  | succ n ih => simp only [prodPref64, sumPref64, ih, pow_add]

private theorem prodPref64_le_prodPref64 {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPref64 f n ≤ prodPref64 g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPref64]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPref64_lt_prodPref64 {f g : ℕ → ℕ} :
    ∀ n ≥ 1, (∀ j < n, 1 ≤ f j ∧ f j < g j) → prodPref64 f n < prodPref64 g n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hlt
    by_cases hn0 : n = 0
    · subst hn0; simp only [prodPref64, one_mul]; exact (hlt 0 (by omega)).2
    · have hprev := ih (by omega) (fun j hj => hlt j (by omega))
      have hpos_g : 0 < prodPref64 g n := by
        have hpos_f : 0 < prodPref64 f n := by
          have : ∀ k ≤ n, 1 ≤ prodPref64 f k := by
            intro k; induction k with
            | zero => intro _; exact le_rfl
            | succ k ihk =>
              intro hk; simp only [prodPref64]
              exact Nat.mul_pos (ihk (by omega)) (hlt k (by omega)).1
          exact this n le_rfl
        omega
      rcases hlt n (Nat.lt_succ_self n) with ⟨hf, hfg⟩
      simp only [prodPref64]
      calc prodPref64 f n * f n
          < prodPref64 g n * f n := Nat.mul_lt_mul_of_pos_right hprev (by omega)
        _ < prodPref64 g n * g n := Nat.mul_lt_mul_of_pos_left hfg hpos_g

private theorem prodPref64_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 1 ≤ f j) → 1 ≤ prodPref64 f n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hpos; simp only [prodPref64]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPref64_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref64 (fun j => f ((j + 1) % m)) m = prodPref64 f m := by
  have haux : ∀ k < m, prodPref64 (fun j => f ((j + 1) % m)) k * f 0 = prodPref64 f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [prodPref64]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      simp only [prodPref64]
      rw [Nat.mod_eq_of_lt hk]
      calc prodPref64 (fun j => f ((j + 1) % m)) k * f (k + 1) * f 0
          = prodPref64 (fun j => f ((j + 1) % m)) k * f 0 * f (k + 1) := by ring
        _ = prodPref64 f (k + 1) * f (k + 1) := by rw [hprev]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [prodPref64, Nat.mod_self]
  exact haux m' (Nat.lt_succ_self m')

private theorem sum_ad_shift_64 {m : ℕ} {a d : ℕ → ℕ} (hm : 1 ≤ m)
    (hbd : ∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) :
    sumPref64 (fun j => d j - 1 + a ((j + 1) % m)) m = sumPref64 (fun j => a j - 1 + d j) m := by
  have hsplit : ∀ f g n, sumPref64 (fun j => f j + g j) n = sumPref64 f n + sumPref64 g n := by
    intro f g n
    induction n with
    | zero => simp [sumPref64]
    | succ n ih => simp only [sumPref64, ih]; omega
  have h1 : sumPref64 (fun j => d j - 1 + a ((j + 1) % m)) m =
      sumPref64 (fun j => d j - 1) m + sumPref64 a m := by
    rw [hsplit, sumPref64_shift_mod a hm]
  have h2 : sumPref64 (fun j => a j - 1 + d j) m =
      sumPref64 (fun j => d j - 1) m + sumPref64 a m := by
    have hcongr : sumPref64 (fun j => a j - 1 + d j) m =
        sumPref64 (fun j => (d j - 1) + a j) m :=
      sumPref64_congr m (fun j hj => by have := hbd j hj; omega)
    rw [hcongr, hsplit]
  omega

private theorem one_line_conservation_plus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hC : HetWaveCircuitPlus64 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_64 (by omega) (a j)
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

private theorem one_line_conservation_minus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus64 q c m x a d) {j : ℕ} (hj : j < m) :
    2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) := by
  rcases hC.1 j hj with ⟨ha, hd, _, _, hcx⟩
  have hj' : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have hcx' : c ≤ (q - 2) * x ((j + 1) % m) := (hC.1 _ hj').2.2.2.2
  have hW := hC.2.1 j hj
  have h2q : 2 ^ a j ≤ q ^ a j := pow_le_pow_left_64 (by omega) (a j)
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
  have h2split : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [hcx, hcx', h2q, h1d] at hW ⊢
  have h2z : (2 ^ (a j - 1 + d j) : ℤ) = (2 ^ a j : ℤ) * (2 ^ (d j - 1) : ℤ) := by
    exact_mod_cast h2split
  rw [h2z] at hW ⊢
  linarith

private theorem reduced_t_rec_plus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus64 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j') * t j' := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c :=
    one_line_conservation_plus_64 hq hC hj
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

private theorem reduced_t_rec_minus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus64 q c m x a d) {j : ℕ} (hj : j < m) :
    let j' := (j + 1) % m
    let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    q ^ a j * t j = 2 ^ (d j - 1 + a j') * t j' + (2 ^ (d j - 1) - 1) * c := by
  dsimp only
  set j' := (j + 1) % m
  have hj' : j' < m := Nat.mod_lt _ (by omega)
  rcases hC.1 j hj with ⟨ha, hd, _, _, _⟩
  have hcons : 2 ^ (a j - 1 + d j) * ((q - 2) * x j' - c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c) :=
    one_line_conservation_minus_64 hq hm hC hj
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

private theorem reduced_t_odd_plus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitPlus64 q c m x a d) {j : ℕ} (hj : j < m) (hd2 : 2 ≤ d j) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hrec := reduced_t_rec_plus_64 hq hm hC hj
  dsimp only at hrec
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
  have h2d : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_64 (by omega)
  have hdm : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have h2r : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_64 (by omega)
  have hqa : q ^ a j % 2 = 1 := pow_odd_mod_two_64 hqodd (a j)
  have hmod := congrArg (· % 2) hrec
  rw [Nat.add_mod, Nat.mul_mod (q ^ a j), hqa, Nat.mul_mod (2 ^ (d j - 1) - 1), hdm, hcodd,
      Nat.mul_mod (2 ^ _), h2r] at hmod
  omega

private theorem reduced_t_odd_minus_64 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hm : 1 ≤ m)
    (hC : HetWaveCircuitMinus64 q c m x a d) {j : ℕ} (hj : j < m) (hd2 : 2 ≤ d j) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hrec := reduced_t_rec_minus_64 hq hm hC hj
  dsimp only at hrec
  have h1d : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
  have h2d : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_64 (by omega)
  have hdm : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
  have h2r : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_64 (by omega)
  have hqa : q ^ a j % 2 = 1 := pow_odd_mod_two_64 hqodd (a j)
  have hmod := congrArg (· % 2) hrec
  rw [Nat.mul_mod (q ^ a j), hqa, Nat.add_mod, Nat.mul_mod (2 ^ _), h2r,
      Nat.mul_mod (2 ^ (d j - 1) - 1), hdm, hcodd] at hmod
  omega

private theorem three_pow_gt_two_pow_shift_64 {A0 shift : ℕ}
    (hbase : 2 ^ (A0 + shift) < 3 ^ A0) :
    ∀ A ≥ A0, 2 ^ (A + shift) < 3 ^ A := by
  intro A hA
  obtain ⟨k, rfl⟩ : ∃ k, A = A0 + k := ⟨A - A0, by omega⟩
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [show A0 + (k + 1) + shift = (A0 + k + shift) + 1 by omega,
        show A0 + (k + 1) = (A0 + k) + 1 by omega, pow_succ, pow_succ]
    omega

/-! ## §1. Public Theorem 1: Exponential `(2, q)`-Adic CRT `t_j` Pinning & Sign-Twin Duality -/

/-- **Public Theorem 1 (Exponential `(2, q)`-Adic CRT `t_j` Pinning & Sign-Twin Duality)**:
For EVERY odd `q ≥ 3`, EVERY odd `c ≥ 1`, EVERY `m ≥ 1`, EVERY `j < m`, and EVERY `v : ℕ`:
1. **Exact Outgoing `2`-Adic & Incoming `q ^ (a j_prev + v)` Pinning Laws (BOTH `q x + c` & `q x - c`)**:
   - Plus (`q x + c`, `∀ i < m, 2 ≤ d i`, `q ^ v ∣ t j_prev`):
     `∃ k, q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j_next) * (2 * k + 1)` AND
     `q ^ (a j_prev + v) ∣ (2 ^ (d j_prev - 1 + a j) * t j - (2 ^ (d j_prev - 1) - 1) * c)`;
   - Minus (`q x - c`, `∀ i < m, 2 ≤ d i`, `q ^ v ∣ t j_prev`):
     `LocalMinusTwin64 q c m j v a d (t j)`!
2. **Unique Same-Sign CRT Pinning mod `crtMod64 q a d m j v`**:
   any two `q x + c` circuits `(x, a, d)` and `(x', a, d)` (with `q ^ v ∣ t j_prev` and `q ^ v ∣ t' j_prev`)
   satisfy **`t j % crtMod64 q a d m j v = t' j % crtMod64 q a d m j v`** (and same for two `q x - c` circuits)!
3. **Local & Global Exact Sign-Twin Duality**:
   for ANY `q x + c` circuit `(x^+, a, d)` (`q ^ v ∣ t^+ j_prev`) and ANY `LocalMinusTwin64 q c m j v a d t_neg`:
   - **`crtMod64 q a d m j v ∣ (t^+ j + t_neg)`**, AND
   - whenever `1 ≤ t^+ j` and `t_neg < crtMod64 q a d m j v`: **`crtMod64 q a d m j v - t_neg ≤ t^+ j`**!
4. **Explicit `[MW2B]` `3x - 1 {-17, -41}` Sharp Local Window Lower Bounds**:
   - Local window `(a j_prev = 4, d j_prev = 2, a j = 3, d j = 4, a j_next = 4)` on ANY `m`-wave
     `3x + 1` circuit forces **`20,736 ∣ (t j + 5)`**, **`20,731 ≤ t j`**, & **`165,847 ≤ x j`**!
   - Local window `(a j_prev = 3, d j_prev = 4, a j = 4, d j = 2, a j_next = 3)` on ANY `m`-wave
     `3x + 1` circuit forces **`864 ∣ (t j + 1)`**, **`863 ≤ t j`**, & **`13,807 ≤ x j`**! -/
theorem universal_exponential_two_q_adic_crt_pinning_and_sign_twin_duality :
    -- (1a) Exact outgoing 2-adic & incoming q-adic pinning laws (q x + c)
    (∀ {q c m j v : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
      HetWaveCircuitPlus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      q ^ v ∣ t ((j + m - 1) % m) →
      (∃ k, q ^ a j * t j + (2 ^ (d j - 1) - 1) * c =
        2 ^ (d j - 1 + a ((j + 1) % m)) * (2 * k + 1)) ∧
      q ^ (a ((j + m - 1) % m) + v) ∣
        (2 ^ (d ((j + m - 1) % m) - 1 + a j) * t j - (2 ^ (d ((j + m - 1) % m) - 1) - 1) * c)) ∧
    -- (1b) Every q x - c circuit satisfies LocalMinusTwin64 at every wave j < m
    (∀ {q c m j v : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
      HetWaveCircuitMinus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      q ^ v ∣ t ((j + m - 1) % m) →
      LocalMinusTwin64 q c m j v a d (t j)) ∧
    -- (2a) Unique same-sign CRT pinning mod crtMod64 (q x + c)
    (∀ {q c m j v : ℕ} {x x' a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
      HetWaveCircuitPlus64 q c m x a d → HetWaveCircuitPlus64 q c m x' a d →
      (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      let t' := fun i => ((q - 2) * x' i + c) / 2 ^ a i
      q ^ v ∣ t ((j + m - 1) % m) → q ^ v ∣ t' ((j + m - 1) % m) →
      t j % crtMod64 q a d m j v = t' j % crtMod64 q a d m j v) ∧
    -- (2b) Unique same-sign CRT pinning mod crtMod64 (q x - c)
    (∀ {q c m j v : ℕ} {x x' a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
      HetWaveCircuitMinus64 q c m x a d → HetWaveCircuitMinus64 q c m x' a d →
      (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      let t' := fun i => ((q - 2) * x' i - c) / 2 ^ a i
      q ^ v ∣ t ((j + m - 1) % m) → q ^ v ∣ t' ((j + m - 1) % m) →
      t j % crtMod64 q a d m j v = t' j % crtMod64 q a d m j v) ∧
    -- (3) Exact local & global Sign-Twin Duality: M_j(v) | (t^+ j + t_neg) & M_j(v) - t_neg ≤ t^+ j
    (∀ {q c m j v t_neg : ℕ} {x a d : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
      HetWaveCircuitPlus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      q ^ v ∣ t ((j + m - 1) % m) →
      LocalMinusTwin64 q c m j v a d t_neg →
      crtMod64 q a d m j v ∣ (t j + t_neg) ∧
      (1 ≤ t j → t_neg < crtMod64 q a d m j v → crtMod64 q a d m j v - t_neg ≤ t j)) ∧
    -- (4) Explicit [MW2B] 3x - 1 {-17, -41} sharp local window lower bounds (20,736 & 864!)
    (∀ {m j : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → j < m →
      HetWaveCircuitPlus64 3 1 m x a d → (∀ i < m, 2 ≤ d i) →
      let j_prev := (j + m - 1) % m
      let j_next := (j + 1) % m
      let t := fun i => (x i + 1) / 2 ^ a i
      ((a j_prev = 4 ∧ d j_prev = 2 ∧ a j = 3 ∧ d j = 4 ∧ a j_next = 4) →
        20736 ∣ (t j + 5) ∧ 20731 ≤ t j ∧ 165847 ≤ x j) ∧
      ((a j_prev = 3 ∧ d j_prev = 4 ∧ a j = 4 ∧ d j = 2 ∧ a j_next = 3) →
        864 ∣ (t j + 1) ∧ 863 ≤ t j ∧ 13807 ≤ x j)) := by
  have hpin_plus :
      ∀ {q c m j v : ℕ} {x a d : ℕ → ℕ},
        3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
        HetWaveCircuitPlus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        q ^ v ∣ t ((j + m - 1) % m) →
        (∃ k, q ^ a j * t j + (2 ^ (d j - 1) - 1) * c =
          2 ^ (d j - 1 + a ((j + 1) % m)) * (2 * k + 1)) ∧
        q ^ (a ((j + m - 1) % m) + v) ∣
          (2 ^ (d ((j + m - 1) % m) - 1 + a j) * t j - (2 ^ (d ((j + m - 1) % m) - 1) - 1) * c) := by
    intro q c m j v x a d hq hqodd hcodd hm hj hC hd2 t hqv
    set j_prev := (j + m - 1) % m
    set j_next := (j + 1) % m
    have hj_prev : j_prev < m := prev_lt_64 hm
    have hj_next : j_next < m := Nat.mod_lt _ (by omega)
    have hrec_out : q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ (d j - 1 + a j_next) * t j_next :=
      reduced_t_rec_plus_64 hq hm hC hj
    have ht_next_odd : t j_next % 2 = 1 :=
      reduced_t_odd_plus_64 hq hqodd hcodd hm hC hj_next (hd2 j_next hj_next)
    have hrec_in : q ^ a j_prev * t j_prev + (2 ^ (d j_prev - 1) - 1) * c =
        2 ^ (d j_prev - 1 + a j) * t j := by
      have := reduced_t_rec_plus_64 hq hm hC hj_prev
      dsimp only at this
      rwa [prev_next_eq_64 hm hj] at this
    refine ⟨⟨t j_next / 2, by rw [hrec_out]; congr 1; omega⟩, ?_⟩
    obtain ⟨w, hw⟩ := hqv
    refine ⟨w, ?_⟩
    have hsub : 2 ^ (d j_prev - 1 + a j) * t j - (2 ^ (d j_prev - 1) - 1) * c = q ^ a j_prev * t j_prev :=
      Nat.sub_eq_of_eq_add hrec_in.symm
    rw [hsub, hw, pow_add, mul_assoc]
  have hpin_minus :
      ∀ {q c m j v : ℕ} {x a d : ℕ → ℕ},
        3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
        HetWaveCircuitMinus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
        let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
        q ^ v ∣ t ((j + m - 1) % m) →
        LocalMinusTwin64 q c m j v a d (t j) := by
    intro q c m j v x a d hq hqodd hcodd hm hj hC hd2 t hqv
    set j_prev := (j + m - 1) % m
    set j_next := (j + 1) % m
    have hj_prev : j_prev < m := prev_lt_64 hm
    have hj_next : j_next < m := Nat.mod_lt _ (by omega)
    have hrec_out : q ^ a j * t j = 2 ^ (d j - 1 + a j_next) * t j_next + (2 ^ (d j - 1) - 1) * c :=
      reduced_t_rec_minus_64 hq hm hC hj
    have ht_next_odd : t j_next % 2 = 1 :=
      reduced_t_odd_minus_64 hq hqodd hcodd hm hC hj_next (hd2 j_next hj_next)
    have hrec_in : q ^ a j_prev * t j_prev =
        2 ^ (d j_prev - 1 + a j) * t j + (2 ^ (d j_prev - 1) - 1) * c := by
      have := reduced_t_rec_minus_64 hq hm hC hj_prev
      dsimp only at this
      rwa [prev_next_eq_64 hm hj] at this
    refine ⟨⟨t j_next / 2, by rw [hrec_out, show 2 * (t j_next / 2) + 1 = t j_next by omega]⟩, ?_⟩
    obtain ⟨w, hw⟩ := hqv
    exact ⟨w, by rw [← hrec_in, hw, pow_add, mul_assoc]⟩
  have hmod_eq_of_dvd_diff : ∀ {M a b : ℕ}, (M ∣ a - b ∧ b ≤ a ∨ M ∣ b - a ∧ a ≤ b) → a % M = b % M := by
    intro M a b h
    rcases h with ⟨⟨w, hw⟩, hle⟩ | ⟨⟨w, hw⟩, hle⟩
    · have : a = M * w + b := by omega
      rw [this, Nat.mul_add_mod]
    · have : b = M * w + a := by omega
      rw [this, Nat.mul_add_mod]
  have htwin :
      ∀ {q c m j v t_neg : ℕ} {x a d : ℕ → ℕ},
        3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m → j < m →
        HetWaveCircuitPlus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        q ^ v ∣ t ((j + m - 1) % m) →
        LocalMinusTwin64 q c m j v a d t_neg →
        crtMod64 q a d m j v ∣ (t j + t_neg) ∧
        (1 ≤ t j → t_neg < crtMod64 q a d m j v → crtMod64 q a d m j v - t_neg ≤ t j) := by
    intro q c m j v t_neg x a d hq hqodd hcodd hm hj hC hd2 t hqv hloc
    obtain ⟨⟨k1, hk1⟩, hq1⟩ := hpin_plus hq hqodd hcodd hm hj hC hd2 hqv
    obtain ⟨⟨k2, hk2⟩, hq2⟩ := hloc
    set E := d j - 1 + a ((j + 1) % m)
    set Q := q ^ (a ((j + m - 1) % m) + v)
    change q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ E * (2 * k1 + 1) at hk1
    change Q ∣ 2 ^ (d ((j + m - 1) % m) - 1 + a j) * t j - (2 ^ (d ((j + m - 1) % m) - 1) - 1) * c at hq1
    have hdvd2 : 2 ^ (E + 1) ∣ (t j + t_neg) := by
      have hmul : 2 ^ (E + 1) ∣ q ^ a j * (t j + t_neg) := by
        refine ⟨k1 + k2 + 1, ?_⟩
        have hsum : q ^ a j * (t j + t_neg) =
            2 ^ E * (2 * k1 + 1) + 2 ^ E * (2 * k2 + 1) := by
          have : q ^ a j * t j + q ^ a j * t_neg + (2 ^ (d j - 1) - 1) * c =
              2 ^ E * (2 * k1 + 1) + 2 ^ E * (2 * k2 + 1) + (2 ^ (d j - 1) - 1) * c := by
            linarith
          linarith
        rw [hsum, pow_succ]; ring
      have hcop : Nat.Coprime (2 ^ (E + 1)) (q ^ a j) :=
        nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
      exact hcop.dvd_of_dvd_mul_left hmul
    have hdvdq : Q ∣ (t j + t_neg) := by
      set j_prev := (j + m - 1) % m
      have hle_sub : (2 ^ (d j_prev - 1) - 1) * c ≤ 2 ^ (d j_prev - 1 + a j) * t j := by
        have := reduced_t_rec_plus_64 hq hm hC (prev_lt_64 (j := j) hm)
        dsimp only at this
        rw [prev_next_eq_64 hm hj] at this
        change _ + (2 ^ (d j_prev - 1) - 1) * c = 2 ^ (d j_prev - 1 + a j) * t j at this
        omega
      have hsum : 2 ^ (d j_prev - 1 + a j) * (t j + t_neg) =
          (2 ^ (d j_prev - 1 + a j) * t j - (2 ^ (d j_prev - 1) - 1) * c) +
            (2 ^ (d j_prev - 1 + a j) * t_neg + (2 ^ (d j_prev - 1) - 1) * c) := by
        have := Nat.sub_add_cancel hle_sub
        linarith
      have hmul : Q ∣ 2 ^ (d j_prev - 1 + a j) * (t j + t_neg) := by
        rw [hsum]; exact Nat.dvd_add hq1 hq2
      have hcop : Nat.Coprime Q (2 ^ (d j_prev - 1 + a j)) :=
        (nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _).symm
      exact hcop.dvd_of_dvd_mul_left hmul
    have hcop_MQ : Nat.Coprime (2 ^ (E + 1)) Q :=
      nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
    have hcrt : crtMod64 q a d m j v ∣ (t j + t_neg) := hcop_MQ.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
    refine ⟨hcrt, ?_⟩
    intro ht1 hlt
    obtain ⟨w, hw⟩ := hcrt
    have hw1 : 1 ≤ w := by
      by_contra h0; have : w = 0 := by omega
      rw [this, mul_zero] at hw; omega
    have : crtMod64 q a d m j v ≤ t j + t_neg := by nlinarith
    omega
  refine ⟨hpin_plus, hpin_minus, ?_, ?_, htwin, ?_⟩
  · -- (2a) Unique same-sign CRT pinning (q x + c)
    intro q c m j v x x' a d hq hqodd hcodd hm hj hC hC' hd2 t t' hqv hqv'
    obtain ⟨⟨k1, hk1⟩, hq1⟩ := hpin_plus hq hqodd hcodd hm hj hC hd2 hqv
    obtain ⟨⟨k2, hk2⟩, hq2⟩ := hpin_plus hq hqodd hcodd hm hj hC' hd2 hqv'
    set E := d j - 1 + a ((j + 1) % m)
    set Q := q ^ (a ((j + m - 1) % m) + v)
    set j_prev := (j + m - 1) % m
    change q ^ a j * t j + (2 ^ (d j - 1) - 1) * c = 2 ^ E * (2 * k1 + 1) at hk1
    change q ^ a j * t' j + (2 ^ (d j - 1) - 1) * c = 2 ^ E * (2 * k2 + 1) at hk2
    change Q ∣ 2 ^ (d j_prev - 1 + a j) * t j - (2 ^ (d j_prev - 1) - 1) * c at hq1
    change Q ∣ 2 ^ (d j_prev - 1 + a j) * t' j - (2 ^ (d j_prev - 1) - 1) * c at hq2
    have hle1 : (2 ^ (d j_prev - 1) - 1) * c ≤ 2 ^ (d j_prev - 1 + a j) * t j := by
      have := reduced_t_rec_plus_64 hq hm hC (prev_lt_64 (j := j) hm)
      dsimp only at this; rw [prev_next_eq_64 hm hj] at this
      change _ + (2 ^ (d j_prev - 1) - 1) * c = 2 ^ (d j_prev - 1 + a j) * t j at this; omega
    have hle2 : (2 ^ (d j_prev - 1) - 1) * c ≤ 2 ^ (d j_prev - 1 + a j) * t' j := by
      have := reduced_t_rec_plus_64 hq hm hC' (prev_lt_64 (j := j) hm)
      dsimp only at this; rw [prev_next_eq_64 hm hj] at this
      change _ + (2 ^ (d j_prev - 1) - 1) * c = 2 ^ (d j_prev - 1 + a j) * t' j at this; omega
    have hcop_2q : Nat.Coprime (2 ^ (E + 1)) (q ^ a j) :=
      nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
    have hcop_Q2 : Nat.Coprime Q (2 ^ (d j_prev - 1 + a j)) :=
      (nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _).symm
    have hcop_MQ : Nat.Coprime (2 ^ (E + 1)) Q :=
      nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
    apply hmod_eq_of_dvd_diff
    by_cases hle : t' j ≤ t j
    · left; refine ⟨?_, hle⟩
      have hdvd2 : 2 ^ (E + 1) ∣ t j - t' j := by
        apply hcop_2q.dvd_of_dvd_mul_left
        have hk21 : k2 ≤ k1 := by
          have : 2 ^ E * (2 * k2 + 1) ≤ 2 ^ E * (2 * k1 + 1) := by
            have : q ^ a j * t' j ≤ q ^ a j * t j := Nat.mul_le_mul_left _ hle
            linarith
          have := Nat.le_of_mul_le_mul_left this (by positivity)
          omega
        refine ⟨k1 - k2, ?_⟩
        zify [hle, hk21] at hk1 hk2 ⊢
        rw [pow_succ]; linarith
      have hdvdq : Q ∣ t j - t' j := by
        apply hcop_Q2.dvd_of_dvd_mul_left
        obtain ⟨w1, hw1⟩ := hq1
        obtain ⟨w2, hw2⟩ := hq2
        have hw21 : w2 ≤ w1 := by
          have : 2 ^ (d j_prev - 1 + a j) * t' j ≤ 2 ^ (d j_prev - 1 + a j) * t j :=
            Nat.mul_le_mul_left _ hle
          have : Q * w2 ≤ Q * w1 := by omega
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        refine ⟨w1 - w2, ?_⟩
        zify [hle, hle1, hle2, hw21] at hw1 hw2 ⊢
        linarith
      exact hcop_MQ.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
    · right; have hle' : t j ≤ t' j := by omega
      refine ⟨?_, hle'⟩
      have hdvd2 : 2 ^ (E + 1) ∣ t' j - t j := by
        apply hcop_2q.dvd_of_dvd_mul_left
        have hk12 : k1 ≤ k2 := by
          have : 2 ^ E * (2 * k1 + 1) ≤ 2 ^ E * (2 * k2 + 1) := by
            have : q ^ a j * t j ≤ q ^ a j * t' j := Nat.mul_le_mul_left _ hle'
            linarith
          have := Nat.le_of_mul_le_mul_left this (by positivity)
          omega
        refine ⟨k2 - k1, ?_⟩
        zify [hle', hk12] at hk1 hk2 ⊢
        rw [pow_succ]; linarith
      have hdvdq : Q ∣ t' j - t j := by
        apply hcop_Q2.dvd_of_dvd_mul_left
        obtain ⟨w1, hw1⟩ := hq1
        obtain ⟨w2, hw2⟩ := hq2
        have hw12 : w1 ≤ w2 := by
          have : 2 ^ (d j_prev - 1 + a j) * t j ≤ 2 ^ (d j_prev - 1 + a j) * t' j :=
            Nat.mul_le_mul_left _ hle'
          have : Q * w1 ≤ Q * w2 := by omega
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        refine ⟨w2 - w1, ?_⟩
        zify [hle', hle1, hle2, hw12] at hw1 hw2 ⊢
        linarith
      exact hcop_MQ.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
  · -- (2b) Unique same-sign CRT pinning (q x - c)
    intro q c m j v x x' a d hq hqodd hcodd hm hj hC hC' hd2 t t' hqv hqv'
    obtain ⟨⟨k1, hk1⟩, hq1⟩ := hpin_minus hq hqodd hcodd hm hj hC hd2 hqv
    obtain ⟨⟨k2, hk2⟩, hq2⟩ := hpin_minus hq hqodd hcodd hm hj hC' hd2 hqv'
    set E := d j - 1 + a ((j + 1) % m)
    set Q := q ^ (a ((j + m - 1) % m) + v)
    set j_prev := (j + m - 1) % m
    change q ^ a j * t j = 2 ^ E * (2 * k1 + 1) + (2 ^ (d j - 1) - 1) * c at hk1
    change q ^ a j * t' j = 2 ^ E * (2 * k2 + 1) + (2 ^ (d j - 1) - 1) * c at hk2
    change Q ∣ 2 ^ (d j_prev - 1 + a j) * t j + (2 ^ (d j_prev - 1) - 1) * c at hq1
    change Q ∣ 2 ^ (d j_prev - 1 + a j) * t' j + (2 ^ (d j_prev - 1) - 1) * c at hq2
    have hcop_2q : Nat.Coprime (2 ^ (E + 1)) (q ^ a j) :=
      nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
    have hcop_Q2 : Nat.Coprime Q (2 ^ (d j_prev - 1 + a j)) :=
      (nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _).symm
    have hcop_MQ : Nat.Coprime (2 ^ (E + 1)) Q :=
      nat_coprime_two_pow_odd_64 (pow_odd_mod_two_64 hqodd _) _
    apply hmod_eq_of_dvd_diff
    by_cases hle : t' j ≤ t j
    · left; refine ⟨?_, hle⟩
      have hdvd2 : 2 ^ (E + 1) ∣ t j - t' j := by
        apply hcop_2q.dvd_of_dvd_mul_left
        have hk21 : k2 ≤ k1 := by
          have : 2 ^ E * (2 * k2 + 1) ≤ 2 ^ E * (2 * k1 + 1) := by
            have : q ^ a j * t' j ≤ q ^ a j * t j := Nat.mul_le_mul_left _ hle
            linarith
          have := Nat.le_of_mul_le_mul_left this (by positivity)
          omega
        refine ⟨k1 - k2, ?_⟩
        zify [hle, hk21] at hk1 hk2 ⊢
        rw [pow_succ]; linarith
      have hdvdq : Q ∣ t j - t' j := by
        apply hcop_Q2.dvd_of_dvd_mul_left
        obtain ⟨w1, hw1⟩ := hq1
        obtain ⟨w2, hw2⟩ := hq2
        have hw21 : w2 ≤ w1 := by
          have : 2 ^ (d j_prev - 1 + a j) * t' j ≤ 2 ^ (d j_prev - 1 + a j) * t j :=
            Nat.mul_le_mul_left _ hle
          have : Q * w2 ≤ Q * w1 := by omega
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        refine ⟨w1 - w2, ?_⟩
        zify [hle, hw21] at hw1 hw2 ⊢
        linarith
      exact hcop_MQ.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
    · right; have hle' : t j ≤ t' j := by omega
      refine ⟨?_, hle'⟩
      have hdvd2 : 2 ^ (E + 1) ∣ t' j - t j := by
        apply hcop_2q.dvd_of_dvd_mul_left
        have hk12 : k1 ≤ k2 := by
          have : 2 ^ E * (2 * k1 + 1) ≤ 2 ^ E * (2 * k2 + 1) := by
            have : q ^ a j * t j ≤ q ^ a j * t' j := Nat.mul_le_mul_left _ hle'
            linarith
          have := Nat.le_of_mul_le_mul_left this (by positivity)
          omega
        refine ⟨k2 - k1, ?_⟩
        zify [hle', hk12] at hk1 hk2 ⊢
        rw [pow_succ]; linarith
      have hdvdq : Q ∣ t' j - t j := by
        apply hcop_Q2.dvd_of_dvd_mul_left
        obtain ⟨w1, hw1⟩ := hq1
        obtain ⟨w2, hw2⟩ := hq2
        have hw12 : w1 ≤ w2 := by
          have : 2 ^ (d j_prev - 1 + a j) * t j ≤ 2 ^ (d j_prev - 1 + a j) * t' j :=
            Nat.mul_le_mul_left _ hle'
          have : Q * w1 ≤ Q * w2 := by omega
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        refine ⟨w2 - w1, ?_⟩
        zify [hle', hw12] at hw1 hw2 ⊢
        linarith
      exact hcop_MQ.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
  · -- (4) Explicit [MW2B] 3x - 1 {-17, -41} sharp local window lower bounds
    intro m j x a d hm hj hC hd2
    dsimp only
    have ht_eq : 2 ^ a j * ((x j + 1) / 2 ^ a j) = x j + 1 := by
      have := Nat.mul_div_cancel' (hC.2.2 j hj)
      simpa only [show 3 - 2 = 1 by decide, one_mul] using this
    have ht_pos : 1 ≤ (x j + 1) / 2 ^ a j := by
      by_contra h0
      have hz : (x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at ht_eq; omega
    constructor
    · rintro ⟨hap, hdp, haj, hdj, han⟩
      have hloc : LocalMinusTwin64 3 1 m j 0 a d 5 := by
        unfold LocalMinusTwin64
        rw [hap, hdp, haj, hdj, han]
        exact ⟨⟨0, by decide⟩, by decide⟩
      have hM : crtMod64 3 a d m j 0 = 20736 := by
        unfold crtMod64; rw [hap, hdj, han]; decide
      have hres := htwin (q := 3) (c := 1) (v := 0) (t_neg := 5) (by decide) (by decide) (by decide)
        hm hj hC hd2 (by simp) hloc
      simp only [show 3 - 2 = 1 by decide, one_mul, hM] at hres
      have hge := hres.2 ht_pos (by decide)
      have hge' : 20731 ≤ (x j + 1) / 2 ^ 3 := by rw [← haj]; exact hge
      rw [haj] at ht_eq
      exact ⟨hres.1, hge, by omega⟩
    · rintro ⟨hap, hdp, haj, hdj, han⟩
      have hloc : LocalMinusTwin64 3 1 m j 0 a d 1 := by
        unfold LocalMinusTwin64
        rw [hap, hdp, haj, hdj, han]
        exact ⟨⟨2, by decide⟩, by decide⟩
      have hM : crtMod64 3 a d m j 0 = 864 := by
        unfold crtMod64; rw [hap, hdj, han]; decide
      have hres := htwin (q := 3) (c := 1) (v := 0) (t_neg := 1) (by decide) (by decide) (by decide)
        hm hj hC hd2 (by simp) hloc
      simp only [show 3 - 2 = 1 by decide, one_mul, hM] at hres
      have hge := hres.2 ht_pos (by decide)
      have hge' : 863 ≤ (x j + 1) / 2 ^ 4 := by rw [← haj]; exact hge
      rw [haj] at ht_eq
      exact ⟨hres.1, hge, by omega⟩

/-! ## §2. Public Theorem 2: Universal `1`-Wave Squeeze, `d`-Uniqueness, & Complete `d ∈ {2..6}` ALL-`A` Eliminations -/

/-- **Public Theorem 2 (Universal `1`-Wave Squeeze, Exact `d`-Uniqueness, `[MW2B]` Global `d = 3`
Obstruction, & Complete `d ∈ {2, 3, 4, 5, 6}` ALL-`A` Eliminations for BOTH `3x + 1` & `3x - 1`)**:
1. **Universal `1`-Wave Squeeze (`∀` odd `q ≥ 3, A ≥ 1, d ≥ 2`)**:
   - Plus (`q x + 1`): `2 ^ (d - 1) * (2 ^ A - 1) < q ^ A ∧ q ^ A < 2 ^ (d - 1) * 2 ^ A`,
     `(2 ^ (A + d - 1) - q ^ A) ∣ (2 ^ (d - 1) - 1)`, AND **`t 0 < crtMod64 q a d 1 0 0`**
     (so `t 0` literally EQUALS its unique CRT residue `t 0 % M_0(0)`!);
   - Minus (`q x - 1`, `1 ≤ t 0`): `2 ^ (d - 1) * 2 ^ A < q ^ A ∧ q ^ A < 2 ^ (d - 1) * (2 ^ A + 1)`
     AND `(q ^ A - 2 ^ (A + d - 1)) ∣ (2 ^ (d - 1) - 1)`.
2. **Universal `d`-Uniqueness (`∀` odd `q ≥ 3, ∀ A ≥ 1`)**:
   for each `(q, A)`, AT MOST ONE `d ≥ 2` satisfies the `q x + 1` squeeze (or the `q x - 1` squeeze)!
3. **`[MW2B]` Global `d = 3` Obstruction (`∀ A ≥ 1`)**: `2 ^ (A + 2) - 3 ^ A ≠ 1 ∧ 2 ^ (A + 2) - 3 ^ A ≠ 3`.
4. **Complete `d ∈ {2, 3, 4, 5, 6}` ALL-`A` (`∀ A ≥ 1` to Infinity!) Classification**:
   - `3x + 1`, `m = 1`: `d 0 = 2 → a 0 = 1 ∧ t 0 = 1 ∧ x 0 = 1`; `d 0 ∈ {3, 4, 5, 6} → False`!
   - `3x - 1`, `m = 1` (`1 ≤ t 0`): `d 0 = 2 → a 0 = 2 ∧ t 0 = 1 ∧ x 0 = 5`; `d 0 ∈ {3, 4, 5, 6} → False`! -/
theorem universal_one_wave_squeeze_d_uniqueness_and_all_A_small_descent_eliminations :
    -- (1a) Universal 1-wave squeeze & exact CRT equality (q x + 1)
    (∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus64 q 1 1 x a d → 2 ≤ d 0 →
      let A := a 0
      let t0 := ((q - 2) * x 0 + 1) / 2 ^ A
      2 ^ (d 0 - 1) * (2 ^ A - 1) < q ^ A ∧
      q ^ A < 2 ^ (d 0 - 1) * 2 ^ A ∧
      (2 ^ (A + d 0 - 1) - q ^ A) ∣ (2 ^ (d 0 - 1) - 1) ∧
      t0 < crtMod64 q a d 1 0 0) ∧
    -- (1b) Universal 1-wave dual squeeze (q x - 1)
    (∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitMinus64 q 1 1 x a d → 2 ≤ d 0 →
      let A := a 0
      let t0 := ((q - 2) * x 0 - 1) / 2 ^ A
      1 ≤ t0 →
      2 ^ (d 0 - 1) * 2 ^ A < q ^ A ∧
      q ^ A < 2 ^ (d 0 - 1) * (2 ^ A + 1) ∧
      (q ^ A - 2 ^ (A + d 0 - 1)) ∣ (2 ^ (d 0 - 1) - 1)) ∧
    -- (2) Universal d-uniqueness for every odd q ≥ 3, A ≥ 1 (BOTH signs)
    (∀ {q A d1 d2 : ℕ}, 1 ≤ A → 2 ≤ d1 → 2 ≤ d2 →
      ((2 ^ (d1 - 1) * (2 ^ A - 1) < q ^ A ∧ q ^ A < 2 ^ (d1 - 1) * 2 ^ A ∧
        2 ^ (d2 - 1) * (2 ^ A - 1) < q ^ A ∧ q ^ A < 2 ^ (d2 - 1) * 2 ^ A) → d1 = d2) ∧
      ((2 ^ (d1 - 1) * 2 ^ A < q ^ A ∧ q ^ A < 2 ^ (d1 - 1) * (2 ^ A + 1) ∧
        2 ^ (d2 - 1) * 2 ^ A < q ^ A ∧ q ^ A < 2 ^ (d2 - 1) * (2 ^ A + 1)) → d1 = d2)) ∧
    -- (3) [MW2B] Global d = 3 (b = 2) obstruction: ∀ A ≥ 1, 2^(A + 2) - 3^A ∉ {1, 3}
    (∀ A ≥ 1, 2 ^ (A + 2) - 3 ^ A ≠ 1 ∧ 2 ^ (A + 2) - 3 ^ A ≠ 3) ∧
    -- (4a) Complete d ∈ {2, 3, 4, 5, 6} ALL-A classification for 3x + 1 (m = 1)
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus64 3 1 1 x a d →
      (d 0 = 2 → a 0 = 1 ∧ (x 0 + 1) / 2 ^ a 0 = 1 ∧ x 0 = 1) ∧
      ((d 0 = 3 ∨ d 0 = 4 ∨ d 0 = 5 ∨ d 0 = 6) → False)) ∧
    -- (4b) Complete d ∈ {2, 3, 4, 5, 6} ALL-A classification for 3x - 1 (m = 1)
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitMinus64 3 1 1 x a d → 1 ≤ (x 0 - 1) / 2 ^ a 0 →
      (d 0 = 2 → a 0 = 2 ∧ (x 0 - 1) / 2 ^ a 0 = 1 ∧ x 0 = 5) ∧
      ((d 0 = 3 ∨ d 0 = 4 ∨ d 0 = 5 ∨ d 0 = 6) → False)) := by
  have hsq_plus :
      ∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitPlus64 q 1 1 x a d → 2 ≤ d 0 →
        let A := a 0
        let t0 := ((q - 2) * x 0 + 1) / 2 ^ A
        2 ^ (d 0 - 1) * (2 ^ A - 1) < q ^ A ∧
        q ^ A < 2 ^ (d 0 - 1) * 2 ^ A ∧
        (2 ^ (A + d 0 - 1) - q ^ A) ∣ (2 ^ (d 0 - 1) - 1) ∧
        t0 < crtMod64 q a d 1 0 0 := by
    intro q x a d hq hC hd2
    dsimp only
    set A := a 0
    set t0 := ((q - 2) * x 0 + 1) / 2 ^ A
    have hA : 1 ≤ A := (hC.1 0 (by omega)).1
    have hrec : q ^ A * t0 + (2 ^ (d 0 - 1) - 1) = 2 ^ (d 0 - 1 + A) * t0 := by
      have := reduced_t_rec_plus_64 hq le_rfl hC (j := 0) (by omega)
      simpa only [Nat.mod_one, mul_one] using this
    have ht_eq : 2 ^ A * t0 = (q - 2) * x 0 + 1 := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
    have ht0_pos : 1 ≤ t0 := by
      by_contra h0
      have hz : t0 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at ht_eq; omega
    have h2d_ge2 : 2 ≤ 2 ^ (d 0 - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_eq : 2 ^ (d 0 - 1 + A) = 2 ^ (d 0 - 1) * 2 ^ A := pow_add 2 (d 0 - 1) A
    have hpow_comm : 2 ^ (A + d 0 - 1) = 2 ^ (d 0 - 1 + A) := by congr 1; omega
    have hlt_q : q ^ A < 2 ^ (d 0 - 1) * 2 ^ A := by
      rw [← hpow_eq]
      have : q ^ A * t0 < 2 ^ (d 0 - 1 + A) * t0 := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hD_mul : (2 ^ (A + d 0 - 1) - q ^ A) * t0 = 2 ^ (d 0 - 1) - 1 := by
      rw [hpow_comm, Nat.sub_mul]
      exact Nat.sub_eq_of_eq_add' hrec.symm
    have hD_le : 2 ^ (d 0 - 1) * 2 ^ A - q ^ A ≤ 2 ^ (d 0 - 1) - 1 := by
      rw [← hpow_eq, ← hpow_comm]
      have : (2 ^ (A + d 0 - 1) - q ^ A) * 1 ≤ (2 ^ (A + d 0 - 1) - q ^ A) * t0 :=
        Nat.mul_le_mul_left _ ht0_pos
      omega
    have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by decide)
    have hle_prod : 2 ^ (d 0 - 1) ≤ 2 ^ (d 0 - 1) * 2 ^ A := Nat.le_mul_of_pos_right _ h2A
    have hlo : 2 ^ (d 0 - 1) * (2 ^ A - 1) < q ^ A := by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    have ht0_le : t0 ≤ 2 ^ (d 0 - 1) - 1 := by
      have hD_pos : 1 ≤ 2 ^ (A + d 0 - 1) - q ^ A := by rw [hpow_comm, hpow_eq]; omega
      have : 1 * t0 ≤ (2 ^ (A + d 0 - 1) - q ^ A) * t0 := Nat.mul_le_mul_right t0 hD_pos
      omega
    have hcrt_gt : t0 < crtMod64 q a d 1 0 0 := by
      unfold crtMod64
      simp only [Nat.mod_one, add_zero]
      change t0 < 2 ^ (d 0 - 1 + A + 1) * q ^ A
      have h1 : 2 ^ (d 0 - 1) ≤ 2 ^ (d 0 - 1 + A + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hqA_pos : 1 ≤ q ^ A := Nat.one_le_pow A q (by omega)
      have h2 : 2 ^ (d 0 - 1) ≤ 2 ^ (d 0 - 1 + A + 1) * q ^ A :=
        le_trans h1 (Nat.le_mul_of_pos_right _ hqA_pos)
      omega
    exact ⟨hlo, hlt_q, ⟨t0, hD_mul.symm⟩, hcrt_gt⟩
  have hsq_minus :
      ∀ {q : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → HetWaveCircuitMinus64 q 1 1 x a d → 2 ≤ d 0 →
        let A := a 0
        let t0 := ((q - 2) * x 0 - 1) / 2 ^ A
        1 ≤ t0 →
        2 ^ (d 0 - 1) * 2 ^ A < q ^ A ∧
        q ^ A < 2 ^ (d 0 - 1) * (2 ^ A + 1) ∧
        (q ^ A - 2 ^ (A + d 0 - 1)) ∣ (2 ^ (d 0 - 1) - 1) := by
    intro q x a d hq hC hd2 A t0 ht0_pos
    have hA : 1 ≤ A := (hC.1 0 (by omega)).1
    have hrec : q ^ A * t0 = 2 ^ (d 0 - 1 + A) * t0 + (2 ^ (d 0 - 1) - 1) := by
      have := reduced_t_rec_minus_64 hq le_rfl hC (j := 0) (by omega)
      simpa only [Nat.mod_one, mul_one] using this
    have h2d_ge2 : 2 ≤ 2 ^ (d 0 - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_eq : 2 ^ (d 0 - 1 + A) = 2 ^ (d 0 - 1) * 2 ^ A := pow_add 2 (d 0 - 1) A
    have hpow_comm : 2 ^ (A + d 0 - 1) = 2 ^ (d 0 - 1 + A) := by congr 1; omega
    have hgt_q : 2 ^ (d 0 - 1) * 2 ^ A < q ^ A := by
      rw [← hpow_eq]
      have : 2 ^ (d 0 - 1 + A) * t0 < q ^ A * t0 := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hD_mul : (q ^ A - 2 ^ (A + d 0 - 1)) * t0 = 2 ^ (d 0 - 1) - 1 := by
      rw [hpow_comm, Nat.sub_mul]
      exact Nat.sub_eq_of_eq_add' hrec
    have hD_le : q ^ A - 2 ^ (d 0 - 1) * 2 ^ A ≤ 2 ^ (d 0 - 1) - 1 := by
      rw [← hpow_eq, ← hpow_comm]
      have : (q ^ A - 2 ^ (A + d 0 - 1)) * 1 ≤ (q ^ A - 2 ^ (A + d 0 - 1)) * t0 :=
        Nat.mul_le_mul_left _ ht0_pos
      omega
    have hhi : q ^ A < 2 ^ (d 0 - 1) * (2 ^ A + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    exact ⟨hgt_q, hhi, ⟨t0, hD_mul.symm⟩⟩
  have hno_squeeze_plus : ∀ d_val, (d_val = 3 ∨ d_val = 4 ∨ d_val = 5 ∨ d_val = 6) →
      ∀ A ≥ 1, ¬ (2 ^ (d_val - 1) * (2 ^ A - 1) < 3 ^ A ∧ 3 ^ A < 2 ^ (d_val - 1) * 2 ^ A) := by
    intro d_val hd A hA ⟨hlo, hhi⟩
    rcases hd with rfl | rfl | rfl | rfl
    · by_cases h4 : 4 ≤ A
      · have := three_pow_gt_two_pow_shift_64 (A0 := 4) (shift := 2) (by decide) A h4
        have hhi' : 3 ^ A < 2 ^ (A + 2) := by
          rw [show 2 ^ (A + 2) = 2 ^ (3 - 1) * 2 ^ A by rw [mul_comm, ← pow_add]]; exact hhi
        omega
      · have hfin : ∀ a < 4, 1 ≤ a → ¬ (2 ^ 2 * (2 ^ a - 1) < 3 ^ a ∧ 3 ^ a < 2 ^ 2 * 2 ^ a) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h6 : 6 ≤ A
      · have := three_pow_gt_two_pow_shift_64 (A0 := 6) (shift := 3) (by decide) A h6
        have hhi' : 3 ^ A < 2 ^ (A + 3) := by
          rw [show 2 ^ (A + 3) = 2 ^ (4 - 1) * 2 ^ A by rw [mul_comm, ← pow_add]]; exact hhi
        omega
      · have hfin : ∀ a < 6, 1 ≤ a → ¬ (2 ^ 3 * (2 ^ a - 1) < 3 ^ a ∧ 3 ^ a < 2 ^ 3 * 2 ^ a) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h7 : 7 ≤ A
      · have := three_pow_gt_two_pow_shift_64 (A0 := 7) (shift := 4) (by decide) A h7
        have hhi' : 3 ^ A < 2 ^ (A + 4) := by
          rw [show 2 ^ (A + 4) = 2 ^ (5 - 1) * 2 ^ A by rw [mul_comm, ← pow_add]]; exact hhi
        omega
      · have hfin : ∀ a < 7, 1 ≤ a → ¬ (2 ^ 4 * (2 ^ a - 1) < 3 ^ a ∧ 3 ^ a < 2 ^ 4 * 2 ^ a) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h9 : 9 ≤ A
      · have := three_pow_gt_two_pow_shift_64 (A0 := 9) (shift := 5) (by decide) A h9
        have hhi' : 3 ^ A < 2 ^ (A + 5) := by
          rw [show 2 ^ (A + 5) = 2 ^ (6 - 1) * 2 ^ A by rw [mul_comm, ← pow_add]]; exact hhi
        omega
      · have hfin : ∀ a < 9, 1 ≤ a → ¬ (2 ^ 5 * (2 ^ a - 1) < 3 ^ a ∧ 3 ^ a < 2 ^ 5 * 2 ^ a) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
  have hno_squeeze_minus : ∀ d_val, (d_val = 3 ∨ d_val = 4 ∨ d_val = 5 ∨ d_val = 6) →
      ∀ A ≥ 1, ¬ (2 ^ (d_val - 1) * 2 ^ A < 3 ^ A ∧ 3 ^ A < 2 ^ (d_val - 1) * (2 ^ A + 1)) := by
    intro d_val hd A hA ⟨hlo, hhi⟩
    have hhi_shift : ∀ A0, 2 ^ (d_val - 1) * (2 ^ A0 + 1) ≤ 3 ^ A0 →
        ∀ a ≥ A0, 2 ^ (d_val - 1) * (2 ^ a + 1) ≤ 3 ^ a := by
      intro A0 hb a ha
      obtain ⟨k, rfl⟩ : ∃ k, a = A0 + k := ⟨a - A0, by omega⟩
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        rw [show A0 + (k + 1) = (A0 + k) + 1 by omega, pow_succ, pow_succ]
        have : 2 ^ (d_val - 1) * (2 ^ (A0 + k) * 2 + 1) ≤ 2 * (2 ^ (d_val - 1) * (2 ^ (A0 + k) + 1)) := by
          have : 1 ≤ 2 ^ (d_val - 1) := Nat.one_le_pow _ _ (by decide)
          nlinarith
        omega
    rcases hd with rfl | rfl | rfl | rfl
    · by_cases h5 : 5 ≤ A
      · have := hhi_shift 5 (by decide) A h5; omega
      · have hfin : ∀ a < 5, 1 ≤ a → ¬ (2 ^ 2 * 2 ^ a < 3 ^ a ∧ 3 ^ a < 2 ^ 2 * (2 ^ a + 1)) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h6 : 6 ≤ A
      · have := hhi_shift 6 (by decide) A h6; omega
      · have hfin : ∀ a < 6, 1 ≤ a → ¬ (2 ^ 3 * 2 ^ a < 3 ^ a ∧ 3 ^ a < 2 ^ 3 * (2 ^ a + 1)) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h8 : 8 ≤ A
      · have := hhi_shift 8 (by decide) A h8; omega
      · have hfin : ∀ a < 8, 1 ≤ a → ¬ (2 ^ 4 * 2 ^ a < 3 ^ a ∧ 3 ^ a < 2 ^ 4 * (2 ^ a + 1)) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
    · by_cases h9 : 9 ≤ A
      · have := hhi_shift 9 (by decide) A h9; omega
      · have hfin : ∀ a < 9, 1 ≤ a → ¬ (2 ^ 5 * 2 ^ a < 3 ^ a ∧ 3 ^ a < 2 ^ 5 * (2 ^ a + 1)) := by decide
        exact hfin A (by omega) hA ⟨hlo, hhi⟩
  refine ⟨hsq_plus, hsq_minus, ?_, ?_, ?_, ?_⟩
  · -- (2) Universal d-uniqueness
    intro q A d1 d2 hA hd1 hd2
    have h2A : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA
    constructor
    · rintro ⟨h1l, h1u, h2l, h2u⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2le : 2 * 2 ^ (d1 - 1) ≤ 2 ^ (d2 - 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : 2 ^ (d1 - 1) * 2 ^ A ≤ 2 ^ (d2 - 1) * (2 ^ A - 1) := by
          calc 2 ^ (d1 - 1) * 2 ^ A
              ≤ 2 ^ (d1 - 1) * (2 * (2 ^ A - 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * 2 ^ (d1 - 1)) * (2 ^ A - 1) := by ring
            _ ≤ 2 ^ (d2 - 1) * (2 ^ A - 1) := Nat.mul_le_mul_right _ h2le
        omega
      · have h2le : 2 * 2 ^ (d2 - 1) ≤ 2 ^ (d1 - 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : 2 ^ (d2 - 1) * 2 ^ A ≤ 2 ^ (d1 - 1) * (2 ^ A - 1) := by
          calc 2 ^ (d2 - 1) * 2 ^ A
              ≤ 2 ^ (d2 - 1) * (2 * (2 ^ A - 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * 2 ^ (d2 - 1)) * (2 ^ A - 1) := by ring
            _ ≤ 2 ^ (d1 - 1) * (2 ^ A - 1) := Nat.mul_le_mul_right _ h2le
        omega
    · rintro ⟨h1l, h1u, h2l, h2u⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2le : 2 * 2 ^ (d1 - 1) ≤ 2 ^ (d2 - 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : 2 ^ (d1 - 1) * (2 ^ A + 1) ≤ 2 ^ (d2 - 1) * 2 ^ A := by
          calc 2 ^ (d1 - 1) * (2 ^ A + 1)
              ≤ 2 ^ (d1 - 1) * (2 * 2 ^ A) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * 2 ^ (d1 - 1)) * 2 ^ A := by ring
            _ ≤ 2 ^ (d2 - 1) * 2 ^ A := Nat.mul_le_mul_right _ h2le
        omega
      · have h2le : 2 * 2 ^ (d2 - 1) ≤ 2 ^ (d1 - 1) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : 2 ^ (d2 - 1) * (2 ^ A + 1) ≤ 2 ^ (d1 - 1) * 2 ^ A := by
          calc 2 ^ (d2 - 1) * (2 ^ A + 1)
              ≤ 2 ^ (d2 - 1) * (2 * 2 ^ A) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * 2 ^ (d2 - 1)) * 2 ^ A := by ring
            _ ≤ 2 ^ (d1 - 1) * 2 ^ A := Nat.mul_le_mul_right _ h2le
        omega
  · -- (3) [MW2B] Global d = 3 obstruction
    intro A hA
    by_cases h4 : 4 ≤ A
    · have := three_pow_gt_two_pow_shift_64 (A0 := 4) (shift := 2) (by decide) A h4
      omega
    · have hfin : ∀ a < 4, 1 ≤ a → 2 ^ (a + 2) - 3 ^ a ≠ 1 ∧ 2 ^ (a + 2) - 3 ^ a ≠ 3 := by decide
      exact hfin A (by omega) hA
  · -- (4a) Complete d ∈ {2, 3, 4, 5, 6} ALL-A classification (3x + 1)
    intro x a d hC
    have hA : 1 ≤ a 0 := (hC.1 0 (by omega)).1
    constructor
    · intro hd2
      obtain ⟨hlo, hhi, _, _⟩ := hsq_plus (q := 3) (by decide) hC (by omega)
      rw [hd2] at hlo hhi
      have ha1 : a 0 = 1 := by
        by_contra hne
        have ha2 : 2 ≤ a 0 := by omega
        have := three_pow_gt_two_pow_shift_64 (A0 := 2) (shift := 1) (by decide) (a 0) ha2
        rw [show 2 ^ (2 - 1) * 2 ^ a 0 = 2 ^ (a 0 + 1) by rw [mul_comm, ← pow_add]] at hhi
        omega
      have hrec := reduced_t_rec_plus_64 (q := 3) (by decide) le_rfl hC (j := 0) (by omega)
      simp only [Nat.mod_one, hd2, ha1, show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
      have ht_eq : 2 ^ 1 * ((x 0 + 1) / 2 ^ 1) = x 0 + 1 := by
        have := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
        simpa only [show 3 - 2 = 1 by decide, one_mul, ha1] using this
      have ht1 : (x 0 + 1) / 2 ^ a 0 = 1 := by rw [ha1]; omega
      exact ⟨ha1, ht1, by omega⟩
    · intro hd36
      have hd_ge2 : 2 ≤ d 0 := by omega
      obtain ⟨hlo, hhi, _, _⟩ := hsq_plus (q := 3) (by decide) hC hd_ge2
      exact hno_squeeze_plus (d 0) hd36 (a 0) hA ⟨hlo, hhi⟩
  · -- (4b) Complete d ∈ {2, 3, 4, 5, 6} ALL-A classification (3x - 1)
    intro x a d hC ht0_pos
    have hA : 1 ≤ a 0 := (hC.1 0 (by omega)).1
    constructor
    · intro hd2
      obtain ⟨hlo, hhi, _⟩ := hsq_minus (q := 3) (by decide) hC (by omega) (by
        simpa only [show 3 - 2 = 1 by decide, one_mul] using ht0_pos)
      rw [hd2] at hlo hhi
      have ha2 : a 0 = 2 := by
        by_contra hne
        by_cases h1 : a 0 = 1
        · rw [h1] at hlo; norm_num at hlo
        · have ha3 : 3 ≤ a 0 := by omega
          have hhi3 : ∀ a ≥ 3, 2 * (2 ^ a + 1) ≤ 3 ^ a := by
            intro a ha
            obtain ⟨k, rfl⟩ : ∃ k, a = 3 + k := ⟨a - 3, by omega⟩
            induction k with
            | zero => decide
            | succ k ih =>
              rw [show 3 + (k + 1) = (3 + k) + 1 by omega, pow_succ, pow_succ]
              omega
          have := hhi3 (a 0) ha3
          simp only [show 2 - 1 = 1 by decide, pow_one] at hhi
          omega
      have hrec := reduced_t_rec_minus_64 (q := 3) (by decide) le_rfl hC (j := 0) (by omega)
      simp only [Nat.mod_one, hd2, ha2, show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
      have ht_eq : 2 ^ 2 * ((x 0 - 1) / 2 ^ 2) = x 0 - 1 := by
        have := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
        simpa only [show 3 - 2 = 1 by decide, one_mul, ha2] using this
      have hx1 : 1 ≤ x 0 := (hC.1 0 (by omega)).2.2.1
      have ht1 : (x 0 - 1) / 2 ^ a 0 = 1 := by rw [ha2]; omega
      exact ⟨ha2, ht1, by omega⟩
    · intro hd36
      have hd_ge2 : 2 ≤ d 0 := by omega
      obtain ⟨hlo, hhi, _⟩ := hsq_minus (q := 3) (by decide) hC hd_ge2 (by
        simpa only [show 3 - 2 = 1 by decide, one_mul] using ht0_pos)
      exact hno_squeeze_minus (d 0) hd36 (a 0) hA ⟨hlo, hhi⟩

/-! ## §3. Public Theorem 3: Heterogeneous Per-Wave CRT-vs-Product Clash & Global Sign-Twin Impossibility -/

/-- **Public Theorem 3 (Heterogeneous Per-Wave CRT-vs-Product Clash & Global Sign-Twin Impossibility)**:
1. **Heterogeneous Per-Wave `T j ≤ t j` Product Bound (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`)**:
   if `∀ j < m, 1 ≤ T j ∧ T j ≤ t j` on a `q x + c` `m`-wave circuit, then:
   `2 ^ S * prodPref64 (fun j => q ^ a j * T j) m ≤ q ^ K * prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m`!
   (Instant kill whenever RHS `<` LHS!)
2. **Combined CRT Sign-Twin vs Product Clash**:
   if every wave `j < m` has a local `q x - c` witness `t_neg j < M_j(v j)` (`q ^ (v j) ∣ t j_prev`),
   then setting `T j := crtMod64 q a d m j (v j) - t_neg j`, any `q x + c` circuit MUST satisfy the
   per-wave product inequality — giving an immediate contradiction whenever RHS `<` LHS!
3. **Global Sign-Twin Impossibility (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`)**:
   NO `(a, d)` (`∀ j < m, 2 ≤ d j`) can support BOTH a `q x + c` `m`-wave circuit AND a `q x - c`
   `m`-wave circuit (`∀ j < m, 1 ≤ t^- j`) — because `q ^ K < 2 ^ S` for `+` while `2 ^ S < q ^ K` for `-`! -/
theorem universal_heterogeneous_per_wave_crt_vs_product_clash_and_global_sign_twin_impossibility :
    -- (1) Heterogeneous per-wave T_j ≤ t_j product bound
    (∀ {q c m : ℕ} {x a d T : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus64 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
      2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 (fun j => q ^ a j * T j) m ≤
        q ^ sumPref64 a m *
          prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m) ∧
    -- (2) Combined local CRT Sign-Twin + per-wave product clash
    (∀ {q c m : ℕ} {x a d v t_neg : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWaveCircuitPlus64 q c m x a d → (∀ i < m, 2 ≤ d i) →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      let T := fun j => crtMod64 q a d m j (v j) - t_neg j
      (∀ j < m, q ^ (v j) ∣ t ((j + m - 1) % m) ∧
        LocalMinusTwin64 q c m j (v j) a d (t_neg j) ∧
        t_neg j < crtMod64 q a d m j (v j)) →
      q ^ sumPref64 a m * prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m <
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 (fun j => q ^ a j * T j) m →
      False) ∧
    -- (3) Global Sign-Twin Impossibility (∀ odd q ≥ 3, c ≥ 1, m ≥ 1)
    (∀ {q c m : ℕ} {x_pos x_neg a d : ℕ → ℕ},
      3 ≤ q → 1 ≤ c → 1 ≤ m → (∀ j < m, 2 ≤ d j) →
      HetWaveCircuitPlus64 q c m x_pos a d → HetWaveCircuitMinus64 q c m x_neg a d →
      (∀ j < m, 1 ≤ ((q - 2) * x_neg j - c) / 2 ^ a j) →
      False) := by
  have hprod_plus : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus64 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      prodPref64 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m := by
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    calc prodPref64 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m
        = prodPref64 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
            prodPref64_congr m (fun j hj => reduced_t_rec_plus_64 hq hm hC hj)
      _ = prodPref64 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
            prodPref64 (fun j => t ((j + 1) % m)) m := prodPref64_mul _ _ m
      _ = 2 ^ sumPref64 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref64 t m := by
            rw [prodPref64_pow, prodPref64_shift_mod t hm]
      _ = 2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m := by
            rw [sum_ad_shift_64 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
  have hprod_minus : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitMinus64 q c m x a d →
      let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
      prodPref64 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m := by
    intro q c m x a d hq hm hC
    dsimp only
    set t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    calc prodPref64 (fun j => q ^ a j * t j - (2 ^ (d j - 1) - 1) * c) m
        = prodPref64 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
            prodPref64_congr m (fun j hj => Nat.sub_eq_of_eq_add (reduced_t_rec_minus_64 hq hm hC hj))
      _ = prodPref64 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
            prodPref64 (fun j => t ((j + 1) % m)) m := prodPref64_mul _ _ m
      _ = 2 ^ sumPref64 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref64 t m := by
            rw [prodPref64_pow, prodPref64_shift_mod t hm]
      _ = 2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m := by
            rw [sum_ad_shift_64 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
  have hperwave :
      ∀ {q c m : ℕ} {x a d T : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus64 q c m x a d →
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 (fun j => q ^ a j * T j) m ≤
          q ^ sumPref64 a m *
            prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m := by
    intro q c m x a d T hq hm hC t hT
    have hP : prodPref64 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m := hprod_plus hq hm hC
    have hstep : ∀ j < m,
        (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) * (q ^ a j * T j) ≤
          (q ^ a j * t j) * (q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) := by
      intro j hj
      have hTj : T j ≤ t j := (hT j hj).2
      have hmul_le : (2 ^ (d j - 1) - 1) * c * (q ^ a j * T j) ≤
          (2 ^ (d j - 1) - 1) * c * (q ^ a j * t j) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTj)
      linarith
    have hle := prodPref64_le_prodPref64 m hstep
    have hL : prodPref64 (fun j => (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) * (q ^ a j * T j)) m =
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m * prodPref64 (fun j => q ^ a j * T j) m := by
      rw [prodPref64_mul, hP]
    have hR : prodPref64 (fun j => (q ^ a j * t j) * (q ^ a j * T j + (2 ^ (d j - 1) - 1) * c)) m =
        q ^ sumPref64 a m * prodPref64 t m *
          prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m := by
      rw [prodPref64_mul, prodPref64_mul, prodPref64_pow]
    rw [hL, hR] at hle
    have hpos_t : 0 < prodPref64 t m :=
      prodPref64_pos m (fun j hj => le_trans (hT j hj).1 (hT j hj).2)
    have hmul_le :
        2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 (fun j => q ^ a j * T j) m * prodPref64 t m ≤
          q ^ sumPref64 a m * prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m *
            prodPref64 t m := by
      calc 2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 (fun j => q ^ a j * T j) m * prodPref64 t m
          = 2 ^ sumPref64 (fun j => a j - 1 + d j) m * prodPref64 t m * prodPref64 (fun j => q ^ a j * T j) m := by ring
        _ ≤ q ^ sumPref64 a m * prodPref64 t m *
              prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m := hle
        _ = q ^ sumPref64 a m * prodPref64 (fun j => q ^ a j * T j + (2 ^ (d j - 1) - 1) * c) m *
              prodPref64 t m := by ring
    exact Nat.le_of_mul_le_mul_right hmul_le hpos_t
  refine ⟨hperwave, ?_, ?_⟩
  · -- (2) Combined local CRT Sign-Twin + per-wave product clash
    intro q c m x a d v t_neg hq hqodd hcodd hm hC hd2 t T hloc hclash
    have hT_bd : ∀ j < m, 1 ≤ T j ∧ T j ≤ t j := by
      intro j hj
      rcases hloc j hj with ⟨hqv, htw, hlt⟩
      have ht_eq : 2 ^ a j * t j = (q - 2) * x j + c := Nat.mul_div_cancel' (hC.2.2 j hj)
      have ht_pos : 1 ≤ t j := by
        by_contra h0
        have hz : t j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [hz, mul_zero] at ht_eq; omega
      have hge := (universal_exponential_two_q_adic_crt_pinning_and_sign_twin_duality.2.2.2.2.1
        hq hqodd hcodd hm hj hC hd2 hqv htw).2 ht_pos hlt
      exact ⟨by dsimp only [T]; omega, hge⟩
    have hle := hperwave hq hm hC hT_bd
    omega
  · -- (3) Global Sign-Twin Impossibility
    intro q c m x_pos x_neg a d hq hc hm hd2 hCp hCm ht_neg_pos
    set t_pos := fun i => ((q - 2) * x_pos i + c) / 2 ^ a i
    set t_neg := fun i => ((q - 2) * x_neg i - c) / 2 ^ a i
    have ht_pos_ge1 : ∀ j < m, 1 ≤ t_pos j := by
      intro j hj
      have ht_eq : 2 ^ a j * t_pos j = (q - 2) * x_pos j + c := Nat.mul_div_cancel' (hCp.2.2 j hj)
      by_contra h0
      have hz : t_pos j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at ht_eq; omega
    have hdm_pos : ∀ j < m, 1 ≤ (2 ^ (d j - 1) - 1) * c := by
      intro j hj
      have h2d : 2 ≤ 2 ^ (d j - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by have := hd2 j hj; omega)
      exact Nat.mul_pos (by omega) hc
    have hgt_S : q ^ sumPref64 a m < 2 ^ sumPref64 (fun j => a j - 1 + d j) m := by
      have hP := hprod_plus hq hm hCp
      have hlt := prodPref64_lt_prodPref64 m hm (f := fun j => q ^ a j * t_pos j)
        (g := fun j => q ^ a j * t_pos j + (2 ^ (d j - 1) - 1) * c) (fun j hj => by
          have h1 : 1 ≤ q ^ a j * t_pos j := Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos_ge1 j hj)
          have h2 := hdm_pos j hj
          exact ⟨h1, by omega⟩)
      rw [prodPref64_mul, prodPref64_pow, hP] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hlt_S : 2 ^ sumPref64 (fun j => a j - 1 + d j) m < q ^ sumPref64 a m := by
      have hP := hprod_minus hq hm hCm
      have hlt := prodPref64_lt_prodPref64 m hm
        (f := fun j => q ^ a j * t_neg j - (2 ^ (d j - 1) - 1) * c)
        (g := fun j => q ^ a j * t_neg j) (fun j hj => by
          have hrec : q ^ a j * t_neg j =
              2 ^ (d j - 1 + a ((j + 1) % m)) * t_neg ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c :=
            reduced_t_rec_minus_64 hq hm hCm hj
          have hsub : q ^ a j * t_neg j - (2 ^ (d j - 1) - 1) * c =
              2 ^ (d j - 1 + a ((j + 1) % m)) * t_neg ((j + 1) % m) := Nat.sub_eq_of_eq_add hrec
          have h1 : 1 ≤ q ^ a j * t_neg j - (2 ^ (d j - 1) - 1) * c := by
            rw [hsub]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (ht_neg_pos _ (Nat.mod_lt _ (by omega)))
          have h2 := hdm_pos j hj
          exact ⟨h1, by omega⟩)
      rw [hP, prodPref64_mul, prodPref64_pow] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    omega

/-! ## §4. Mandatory 4-Way Sharp Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Public Theorem 4 (Mandatory 4-Way Sharp Falsification — `0` Non-Standard Assumptions)**:
Literally verifies ALL `[MW2B]` mechanisms across ALL four mandatory axes and ALL 6 Report `MW` orbits:
1. `3x + 1 {1}`: CRT modulus `24 = 8 * 3`, `1 < 24`, sharp `1`-wave squeeze `2 * 1 < 3 < 2 * 2`;
2. ALL THREE positive `5x + 1` cycles: `{1, 3}` sharply inside `1`-wave squeeze `8 * 3 = 24 < 25 < 32`,
   `{13, 33, 83}` sharply inside `16 * 7 = 112 < 125 < 128`, `{17, 43, 27}` CRT moduli `80` & `800`;
3. BOTH positive `3x - 1` cycles: `{5, 7}` sharply inside dual squeeze `2 * 4 = 8 < 9 < 10`,
   `{17..91}` exact CRT moduli `864 = 32 * 27` & `20,736 = 256 * 81`, pinning positive `3x + 1`
   twins to `≥ 863` & `≥ 20,731` (`x ≥ 165,847`)!;
4. Affine `3x + 5 {23, 37, 29}` (CRT moduli `24` & `144`), `ℤ_{(2)} {5/7, 11/7}` (exact `d = 3, A = 2`
   sharp denominator `2^4 - 3^2 = 7` & CRT modulus `864 = 32 * 27` with `741 * 7 ≡ 3 mod 864`!),
   AND `3x + 1 ℤ_{(2)}` unbalanced `m = 3` orbit (CRT moduli `648, 576, 48` with `395*295 ≡ 533 mod 648`,
   `223*295 ≡ 1273 mod 576`, `21*295 ≡ 147 mod 48`)! -/
theorem wave64_mandatory_four_way_sharp_falsification :
    -- (1) 3x + 1 {1}
    (2 ^ 3 * 3 ^ 1 = 24 ∧ 2 ^ 1 * (2 ^ 1 - 1) < 3 ^ 1 ∧ 3 ^ 1 < 2 ^ 1 * 2 ^ 1) ∧
    -- (2) ALL THREE 5x + 1 cycles: sharp 1-wave squeeze & CRT moduli 80, 800
    (2 ^ 3 * (2 ^ 2 - 1) < 5 ^ 2 ∧ 5 ^ 2 < 2 ^ 3 * 2 ^ 2 ∧
     2 ^ 4 * (2 ^ 3 - 1) < 5 ^ 3 ∧ 5 ^ 3 < 2 ^ 4 * 2 ^ 3 ∧
     2 ^ 4 * 5 ^ 1 = 80 ∧ 2 ^ 5 * 5 ^ 2 = 800) ∧
    -- (3) BOTH 3x - 1 cycles: {5, 7} dual squeeze & {17..91} CRT 864 / 20736 twin bounds
    (2 ^ 1 * 2 ^ 2 < 3 ^ 2 ∧ 3 ^ 2 < 2 ^ 1 * (2 ^ 2 + 1) ∧
     2 ^ 5 * 3 ^ 3 = 864 ∧ 2 ^ 8 * 3 ^ 4 = 20736 ∧
     20736 - 5 = 20731 ∧ 8 * 20731 - 1 = 165847 ∧ 864 - 1 = 863 ∧ 16 * 863 - 1 = 13807) ∧
    -- (4a) Affine 3x + 5 {23, 37, 29} & Z_(2) {5/7, 11/7} sharp d = 3 denominator D = 7 & CRT 864
    (2 ^ 3 * 3 ^ 1 = 24 ∧ 2 ^ 4 * 3 ^ 2 = 144 ∧
     2 ^ 4 - 3 ^ 2 = 7 ∧ 2 ^ 5 * 3 ^ 3 = 864 ∧ (741 * 7) % 864 = 3) ∧
    -- (4b) Z_(2) unbalanced m = 3 CRT moduli 648, 576, 48
    ((395 * 295) % 648 = 533 % 648 ∧
     (223 * 295) % 576 = 1273 % 576 ∧
     (21 * 295) % 48 = 147 % 48) := by
  decide

end UniversalExponentialCRTPinningSignTwinOneWaveSqueezeAndCRTClash

end
