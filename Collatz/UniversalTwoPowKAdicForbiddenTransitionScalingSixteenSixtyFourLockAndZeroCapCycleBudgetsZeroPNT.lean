module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal ALL-Odd-`q ≥ 3`, ALL-`k ≥ 3` `2^k`-Adic Forbidden-Edge Scaling Law (`→ 100%`), Exact `16`-State `r_8` & `64`-State `r_{16}` Lock Matrices, Complete Zero-Cap `{r_8 ∈ {3, 5, 7}}` & `r_{16}` Circuit Budgets, and Exact `1/3` Local Rigidity Ceiling (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes the complete Pillar 2 discoveries of
Reports `NP` (`[NP2B]` rigidity ceiling), `NQ` (`[NQ2B]`), `NR` (`[NR2B]`), `NS` (`[NS2B]`),
and `NT` (`[NT2B]` universal all-odd-`q ≥ 3` `2^k`-adic scaling law)
in **100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports** (`Linarith` + `Ring`),
**ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**, **ZERO Baker/Rhin/PNT**,
and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_three_x_plus_one_all_k_two_adic_wave_lock_and_exponential_forbidden_scaling`)**:
   - **Universal ALL-`k ≥ 3` `3x + 1` & ALL-Odd-`q ≥ 3` `q x + 1` Wave-Transition Algebraic Lock (`[NS2B + NT2B]`)**:
     For EVERY odd `q ≥ 3`, EVERY `k ≥ 3`, EVERY `m ≥ 1`, and EVERY `q x + 1` wave `j < m` with
     `t j := ((q - 2) * x j + 1) / 2 ^ a j` and `r_k := (q ^ a j * t j) % 2 ^ k`:
     - Universal `V_q` invariant: `(2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1) % q = 2 ^ (d j - 1) % q` & `(t nxt * 2 ^ a nxt) % q ≠ 1`;
     - Exact `r_k = 1` lock (`k ≤ d j - 1`);
     - Exact `r_k ≠ 1` lock (`b = d j - 1 = v_2(r_k - 1) < k`, `rhs = r_k + 2^b - 1`):
       - `rhs % 2^k = 0 → k - b ≤ a nxt ∧ (t nxt * 2^(b + a nxt)) % q = (2^b - 1) % q`;
       - `rhs % 2^k ≠ 0` (`e = v_2(rhs) < k`): **`a nxt = e - b`**, **`t nxt % 2^(k - e) = (rhs / 2^e) % 2^(k - e)`**,
         AND **`(t nxt * 2^e) % q = (2^b - 1) % q`**!
   - **EXACT CLOSED-FORM ALL-`k ≥ 3` `3x + 1` & ALL-ODD-`q ≥ 3` FORBIDDEN-EDGE SCALING LAWS (`→ 100%`!)**:
     Proves by a pure-`ℕ` doubling induction (`k → k + 1`) that:
     - `hitCount72 k = k - 1`, `reachSum72 k = 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))`;
     - For **EVERY** odd `q ≥ 3` (with `o = ord_q(2) ≥ 1`, `L = lcm(ord_{2^k}(q), o) ≥ 1`, `|S_{q,k}| = o · 2^{k-1} · L`):
       `reachSumGen72 o L k = 2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2))`, giving
       **`F_forb(q, k) ≡ 1 - 2^{-(k-1)} (1 + (k - 1)/o) - (k - 1)(k - 2) / (2^k · o · L) → 100%`** exponentially!

2. **Flagship Theorem 2 (`universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices`)**:
   - Exact `4`-way `r_8` lock (`144/256` allowed, **`112/256 = 7/16 = 43.75%` forbidden**) & exact `8`-way `r_{16}` lock
     (`1,472/4,096` allowed, **`2,624/4,096 = 41/64 = 64.0625%` forbidden**), plus exact edge counts at `k = 3, 4, 5, 6`.

3. **Flagship Theorem 3 (`universal_three_x_plus_one_zero_cap_all_m_r8_r16_cycle_kills_and_b_le_two_budget`)**:
   - Pure `{r_8 = 7}`, `{r_{16} = 5}`, `{r_{16} = 15}` EMPTY; pure `{r_8 = 3}` UNIQUELY `{1}`;
   - Universal `{r_8 ∈ {3, 5, 7}}` (`b_j ≤ 2` everywhere!) zero-cap budget **`5 * n_3 + 17 * n_5 > 2 * n_7`**
     (`{3, 7} → 7 * n_3 > 2 * m`, `{5, 7} → 19 * n_5 > 2 * m`).

4. **Flagship Theorem 4 (`universal_three_x_plus_one_refined_r16_cycle_budget_and_local_one_third_rigidity_ceiling`)**:
   - Refined `r_{16}` zero-cap budget **`5 * n_{3,11} + 17 * n_5 + 10 * n_{13} > 2 * n_7 + 9 * n_{15}`**
     (`{3, 11, 15} → 14 * n_{3,11} > 9 * m`) + exact `[NP2B]` `1/3` local rigidity ceiling (`mod 24, 72, 216` & `mod 24, 48, 96, 192`).

5. **Flagship Theorem 5 (`wave72_mandatory_four_way_sharp_falsification`)**:
   - Pure-kernel `decide` (`0` axioms): sharp falsifications on `3x - 1`, `5x + 1`, `3x - 1 {5, 7}`, exact `F_forb(q, k)`
     across `q ∈ {3, 5, 7, 9, 11}` (`59,432` constructive edges at `k = 3`), sharp falsification `ord_8(5) = 2 < L_5(3) = 4`,
     `k = 3..10` values, `3 ^ 12 > 2 ^ 19`, and exact `1/3` local rigidity!
-/

@[expose] public section

namespace Collatz.UniversalTwoPowKAdicForbiddenTransitionScalingSixteenSixtyFourLockAndZeroCapCycleBudgets

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus72 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Fuel-bounded `2`-adic valuation `v_2(n)` (exact whenever `0 < n < 2 ^ f`). -/
def v2Aux72 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 2 == 0 then 1 + v2Aux72 f (n / 2) else 0

/-- Exact `2^k`-adic out-degree count `out_k(r)` for an odd residue `r < 2 ^ k` (`k ≥ 3`). -/
def outCount72 (k r : ℕ) : ℕ :=
  if r == 1 then 2 ^ (2 * k - 2)
  else
    let b := v2Aux72 k (r - 1)
    let rhs := r + 2 ^ b - 1
    if rhs % 2 ^ k == 0 then 2 ^ (2 * k - 3)
    else 2 ^ (v2Aux72 k rhs)

/-- Recursive sum of `f (2 * i + 1)` over `0 ≤ i < n` (i.e., over all odd `r < 2 * n`). -/
def sumOdd72 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumOdd72 n f + f (2 * n + 1)

/-- Total fiber-reduced reachable out-degree sum `∑_{r odd < 2^k} outCount72 k r`. -/
def reachSum72 (k : ℕ) : ℕ := sumOdd72 (2 ^ (k - 1)) (outCount72 k)

/-- Count of odd `r ∈ (1, 2^k)` hitting `2^k ∣ (r + 2^{v_2(r-1)} - 1)`. -/
def hitCount72 (k : ℕ) : ℕ :=
  sumOdd72 (2 ^ (k - 1)) (fun r =>
    if r == 1 then 0
    else if (r + 2 ^ (v2Aux72 k (r - 1)) - 1) % 2 ^ k == 0 then 1 else 0)

/-- General all-odd-`q ≥ 3` (`o = ord_q(2)`, `L = lcm(ord_{2^k}(q), o)`) `2^k`-adic out-degree count (`[NT2B]`). -/
def outCountGen72 (o L k r : ℕ) : ℕ :=
  if r == 1 then o * 2 ^ (k - 1) * L
  else
    let b := v2Aux72 k (r - 1)
    let rhs := r + 2 ^ b - 1
    if rhs % 2 ^ k == 0 then 2 ^ (k - 1) * L
    else 2 ^ (v2Aux72 k rhs)

/-- Total fiber-reduced reachable out-degree sum for general odd `q ≥ 3` (`[NT2B]`). -/
def reachSumGen72 (o L k : ℕ) : ℕ := sumOdd72 (2 ^ (k - 1)) (outCountGen72 o L k)

/-- Sum of `f j` over `0 ≤ j < m`. -/
def sumNat72 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => sumNat72 m f + f m

/-- Product of `f j` over `0 ≤ j < m`. -/
def prodNat72 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, f => prodNat72 m f * f m

/-- Count of indices `j < m` satisfying decidable predicate `p j`. -/
def countNat72 (m : ℕ) (p : ℕ → Bool) : ℕ :=
  sumNat72 m (fun j => if p j then 1 else 0)

private theorem pow_succ_sub_one_72 {b k : ℕ} (hk : 1 ≤ k) :
    b ^ k = b * b ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [pow_succ]; ring

private theorem pow_dvd_pow_72 {b i j : ℕ} (hij : i ≤ j) : b ^ i ∣ b ^ j :=
  ⟨b ^ (j - i), by rw [← pow_add, Nat.add_sub_of_le hij]⟩

private theorem unique_odd_part_72 {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (heq : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 2 = 1 → q % 2 = 1 → 2 ^ u * p = 2 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 2 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h2 : 2 ^ (v - u) = 2 * 2 ^ (v - u - 1) := pow_succ_sub_one_72 (by omega)
      rw [h2, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have := hle b a y x hy hx heq.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩

private theorem q_sub_two_dvd_pow_sub_pow_72 {q : ℕ} (hq : 3 ≤ q) :
    ∀ n, (q - 2) ∣ (q ^ n - 2 ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hle : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
    have hle1 : 2 ^ (k + 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
    refine ⟨q * w + 2 ^ k, ?_⟩
    have h1 : (q - 2) * (q * w + 2 ^ k) = q * ((q - 2) * w) + (q - 2) * 2 ^ k := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib]
    have h2 : (q - 2) * 2 ^ k + 2 * 2 ^ k = q * 2 ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
    have h3 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h5 : q * 2 ^ k ≤ q * q ^ k := Nat.mul_le_mul_left q hle
    omega

private theorem reduced_step_plus_72 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitPlus72 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_72 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j =
      q ^ a j * ((q - 2) * x j + c) := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    rw [hsub] at hmul
    have hring : (q - 2) * (q ^ a j * x j) + c * q ^ a j = q ^ a j * ((q - 2) * x j + c) := by ring
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j := by rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) =
      q ^ a j * ((q - 2) * x j + c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j + c) := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem t_plus_odd_72 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus72 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem two_pow_mod_three_72 :
    ∀ n, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    exact ⟨fun h => by have := ih.2 (by omega); omega, fun h => by have := ih.1 (by omega); omega⟩

private theorem v2Aux72_spec :
    ∀ f n, 1 ≤ n → n < 2 ^ f →
      v2Aux72 f n < f ∧ ∃ u, u % 2 = 1 ∧ n = 2 ^ (v2Aux72 f n) * u := by
  intro f
  induction f with
  | zero => intro n hn hlt; simp at hlt; omega
  | succ k ih =>
    intro n hn hlt
    unfold v2Aux72
    by_cases he : n % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rcases ih (n / 2) (by omega) (by omega) with ⟨hlt_k, u, huo, heq⟩
      refine ⟨by omega, u, huo, ?_⟩
      calc n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ v2Aux72 k (n / 2) * u) := by conv_lhs => rw [heq]
        _ = 2 ^ (1 + v2Aux72 k (n / 2)) * u := by rw [add_comm, pow_succ]; ring
    · simp only [beq_iff_eq, he, ↓reduceIte]
      exact ⟨by omega, n, by omega, by simp⟩

private theorem v2Aux72_eq_of_eq_mul_odd :
    ∀ f n e u, u % 2 = 1 → e < f → n = 2 ^ e * u → v2Aux72 f n = e := by
  intro f
  induction f with
  | zero => intro _ _ _ _ he; omega
  | succ k ih =>
    intro n e u huo he hneq
    unfold v2Aux72
    cases e with
    | zero =>
      simp at hneq
      have hno : n % 2 ≠ 0 := by omega
      simp only [beq_iff_eq, hno, ↓reduceIte]
    | succ e' =>
      have hpow : 2 ^ (e' + 1) = 2 * 2 ^ e' := by rw [pow_succ]; ring
      have hn2 : n % 2 = 0 := by rw [hneq, hpow, mul_assoc]; omega
      simp only [hn2, beq_self_eq_true, ↓reduceIte]
      have hdiv : n / 2 = 2 ^ e' * u := by rw [hneq, hpow, mul_assoc]; omega
      rw [ih (n / 2) e' u huo (by omega) hdiv]; omega

private theorem v2Aux72_add_pow_of_lt {k n : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ k) :
    v2Aux72 (k + 1) (n + 2 ^ k) = v2Aux72 k n ∧ v2Aux72 (k + 1) n = v2Aux72 k n := by
  rcases v2Aux72_spec k n hn hlt with ⟨hv_lt, u, huo, hneq⟩
  set v := v2Aux72 k n
  have h1 : v2Aux72 (k + 1) n = v := v2Aux72_eq_of_eq_mul_odd (k + 1) n v u huo (by omega) hneq
  have hpow : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hadd : n + 2 ^ k = 2 ^ v * (u + 2 ^ (k - v)) := by rw [hneq, hpow]; ring
  have hodd : (u + 2 ^ (k - v)) % 2 = 1 := by
    have h2 : 2 ^ (k - v) = 2 * 2 ^ (k - v - 1) := pow_succ_sub_one_72 (by omega)
    omega
  have h2 : v2Aux72 (k + 1) (n + 2 ^ k) = v :=
    v2Aux72_eq_of_eq_mul_odd (k + 1) (n + 2 ^ k) v (u + 2 ^ (k - v)) hodd (by omega) hadd
  exact ⟨h2, h1⟩

/-! ## §1. Private Exact Doubling Induction for `hitCount72` & `reachSum72` + Flagship Public Theorem 1 (`[NS2B]`) -/

private theorem sumOdd72_add (n : ℕ) (f g : ℕ → ℕ) :
    sumOdd72 n (fun r => f r + g r) = sumOdd72 n f + sumOdd72 n g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumOdd72; rw [ih]; ring

private theorem sumOdd72_mul_left (c n : ℕ) (f : ℕ → ℕ) :
    sumOdd72 n (fun r => c * f r) = c * sumOdd72 n f := by
  induction n with
  | zero => simp [sumOdd72]
  | succ k ih => unfold sumOdd72; rw [ih]; ring

private theorem sumOdd72_double (n : ℕ) (f : ℕ → ℕ) :
    sumOdd72 (2 * n) f = sumOdd72 n (fun r => f r + f (r + 2 * n)) := by
  have hshift : ∀ m a, sumOdd72 (a + m) f = sumOdd72 a f + sumOdd72 m (fun r => f (r + 2 * a)) := by
    intro m
    induction m with
    | zero => intro a; simp [sumOdd72]
    | succ j ih =>
      intro a
      rw [show a + (j + 1) = (a + j) + 1 by omega]
      change sumOdd72 (a + j) f + f (2 * (a + j) + 1) =
        sumOdd72 a f + (sumOdd72 j (fun r => f (r + 2 * a)) + f (2 * j + 1 + 2 * a))
      rw [ih a, show 2 * (a + j) + 1 = 2 * j + 1 + 2 * a by omega]
      ring
  conv_lhs => rw [show 2 * n = n + n by omega]
  rw [hshift n n, sumOdd72_add]

private theorem sumOdd72_congr (n : ℕ) {f g : ℕ → ℕ}
    (h : ∀ r, r % 2 = 1 → r < 2 * n → f r = g r) :
    sumOdd72 n f = sumOdd72 n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumOdd72
    rw [ih (fun r ho hlt => h r ho (by omega)), h (2 * k + 1) (by omega) (by omega)]

/-- Exact closed-form `hitCount72 k = k - 1` for ALL `k ≥ 1` (by pure-`ℕ` doubling induction)! -/
private theorem hitCount72_eq : ∀ k, 1 ≤ k → hitCount72 k = k - 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have hm1 : 1 ≤ m := by omega
      have hprev := ih hm1
      unfold hitCount72
      have hpow_sub : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow_sub, sumOdd72_double]
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hpair : ∀ r, r % 2 = 1 → r < 2 ^ m →
          (if r == 1 then 0 else if (r + 2 ^ v2Aux72 (m + 1) (r - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0) +
          (if r + 2 ^ m == 1 then 0 else if (r + 2 ^ m + 2 ^ v2Aux72 (m + 1) (r + 2 ^ m - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0) =
          (if r == 1 then 1 else 0) +
          (if r == 1 then 0 else if (r + 2 ^ v2Aux72 m (r - 1) - 1) % 2 ^ m == 0 then 1 else 0) := by
        intro r hro hrlt
        by_cases hr1 : r = 1
        · subst hr1
          have hne1 : 1 + 2 ^ m ≠ 1 := by have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega); omega
          have hsub : 1 + 2 ^ m - 1 = 2 ^ m := by omega
          have hv : v2Aux72 (m + 1) (2 ^ m) = m :=
            v2Aux72_eq_of_eq_mul_odd (m + 1) (2 ^ m) m 1 (by decide) (by omega) (by ring)
          have hmod0 : (1 + 2 ^ m + 2 ^ m - 1) % 2 ^ (m + 1) = 0 := by
            have h1 : 1 + 2 ^ m + 2 ^ m - 1 = 2 ^ (m + 1) := by rw [pow_succ]; omega
            rw [h1, Nat.mod_self]
          rw [hsub, hv]
          simp [hmod0]
        · have hr3 : 3 ≤ r := by omega
          have hv_pair := v2Aux72_add_pow_of_lt (by omega : 1 ≤ r - 1) (by omega : r - 1 < 2 ^ m)
          have hsub_eq : r + 2 ^ m - 1 = (r - 1) + 2 ^ m := by omega
          have hv1 : v2Aux72 (m + 1) (r - 1) = v2Aux72 m (r - 1) := hv_pair.2
          have hv2 : v2Aux72 (m + 1) (r + 2 ^ m - 1) = v2Aux72 m (r - 1) := by rw [hsub_eq]; exact hv_pair.1
          have hne1' : r + 2 ^ m ≠ 1 := by omega
          have hv_lt : v2Aux72 m (r - 1) < m := (v2Aux72_spec m (r - 1) (by omega) (by omega)).1
          have h2b_le : 2 ^ v2Aux72 m (r - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2m_split : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          set rhs := r + 2 ^ v2Aux72 m (r - 1) - 1 with hrhs_def
          have h2v_pos : 1 ≤ 2 ^ v2Aux72 m (r - 1) := Nat.one_le_pow _ _ (by omega)
          have hrhs_pos : 1 ≤ rhs := by rw [hrhs_def]; omega
          have hrhs_lt : rhs < 2 ^ (m + 1) := by
            have : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hrhs_def]; omega
          have hmod1_ne : rhs % 2 ^ (m + 1) ≠ 0 := by
            rw [Nat.mod_eq_of_lt hrhs_lt]; omega
          have hrhs2_eq : r + 2 ^ m + 2 ^ v2Aux72 m (r - 1) - 1 = rhs + 2 ^ m := by rw [hrhs_def]; omega
          have hiff : (rhs + 2 ^ m) % 2 ^ (m + 1) = 0 ↔ rhs % 2 ^ m = 0 := by
            constructor
            · intro h0
              have hlt3 : rhs + 2 ^ m < 2 * 2 ^ (m + 1) := by omega
              have heq : rhs + 2 ^ m = 2 ^ (m + 1) := by
                rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                have hq_pos : 1 ≤ q := by
                  by_contra hq0
                  have hq0' : q = 0 := by omega
                  rw [hq0', mul_zero] at hq; omega
                have hq_lt2 : q < 2 := by
                  by_contra hge
                  have : 2 ^ (m + 1) * 2 ≤ 2 ^ (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
                  omega
                have hq1 : q = 1 := by omega
                rw [hq1, mul_one] at hq; exact hq
              have hrhs_eq : rhs = 2 ^ m := by omega
              rw [hrhs_eq, Nat.mod_self]
            · intro h0
              have hlt2 : rhs < 2 * 2 ^ m := by omega
              have hrhs_eq : rhs = 2 ^ m := by
                rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                have hq_pos : 1 ≤ q := by
                  by_contra hq0
                  have hq0' : q = 0 := by omega
                  rw [hq0', mul_zero] at hq; omega
                have hq_lt2 : q < 2 := by
                  by_contra hge
                  have : 2 ^ m * 2 ≤ 2 ^ m * q := Nat.mul_le_mul_left _ (by omega)
                  omega
                have hq1 : q = 1 := by omega
                rw [hq1, mul_one] at hq; exact hq
              rw [hrhs_eq, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring, Nat.mod_self]
          simp only [beq_iff_eq, hr1, hne1', ↓reduceIte, hv1, hv2, hrhs2_eq]
          rw [← hrhs_def]
          simp only [hmod1_ne, ↓reduceIte]
          by_cases h0 : rhs % 2 ^ m = 0
          · have h0' := hiff.mpr h0; simp [h0, h0']
          · have h0' : ¬ (rhs + 2 ^ m) % 2 ^ (m + 1) = 0 := fun hx => h0 (hiff.mp hx)
            simp [h0, h0']
      have hcongr := sumOdd72_congr (2 ^ (m - 1)) (fun r hro hrlt => hpair r hro (by rw [← h2m]; exact hrlt))
      rw [show (fun r => (if r == 1 then 0 else if (r + 2 ^ v2Aux72 (m + 1) (r - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0) +
          (if r + 2 * 2 ^ (m - 1) == 1 then 0 else if (r + 2 * 2 ^ (m - 1) + 2 ^ v2Aux72 (m + 1) (r + 2 * 2 ^ (m - 1) - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0)) =
          (fun r => (if r == 1 then 0 else if (r + 2 ^ v2Aux72 (m + 1) (r - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0) +
          (if r + 2 ^ m == 1 then 0 else if (r + 2 ^ m + 2 ^ v2Aux72 (m + 1) (r + 2 ^ m - 1) - 1) % 2 ^ (m + 1) == 0 then 1 else 0)) by
            funext r; rw [h2m]]
      rw [hcongr, sumOdd72_add]
      have hone : sumOdd72 (2 ^ (m - 1)) (fun r => if r == 1 then 1 else 0) = 1 := by
        have hgen : ∀ n, 1 ≤ n → sumOdd72 n (fun r => if r == 1 then 1 else 0) = 1 := fun n hn => by
          induction n with
          | zero => omega
          | succ t iht =>
            unfold sumOdd72
            by_cases ht0 : t = 0
            · subst ht0; decide
            · rw [iht (by omega)]; simp [ht0]
        exact hgen _ (Nat.one_le_pow _ _ (by omega))
      rw [hone]
      change 1 + hitCount72 m = m + 1 - 1
      omega

/-- **EXACT CLOSED-FORM ALL-`k ≥ 3` FORBIDDEN-EDGE SCALING LAW (`∀ k ≥ 3` TO `+∞`!)**:
`reachSum72 k = 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))`! -/
private theorem reachSum72_closed_form :
    ∀ k, 3 ≤ k →
      reachSum72 k = 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · have hm2 : m = 2 := by omega
      subst hm2; decide
    · have hm_ge3 : 3 ≤ m := by omega
      have hprev := ih hm_ge3
      unfold reachSum72
      have hpow_sub : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      conv_lhs => rw [hpow_sub, sumOdd72_double]
      -- EXACT verified pointwise doubling identity:
      --   * `r = 1`: LHS = `2^(2m) + 2^(2m-1)`, `2 * out_m(1) = 2^(2m-1)` ==> extra = `2^(2m)`!
      --   * `r` hit: LHS = `2^m + 2^(2m-1)`, `2 * out_m(r) = 2^(2m-2)` ==> extra = `2^(2m-2) + 2^m`!
      --   * `r` non-hit: LHS = `2 * 2^e = 2 * out_m(r)` ==> extra = `0`!
      -- Total: `S(m+1) = 2 * S(m) + 2^(2m) + (m - 1) * (2^(2m-2) + 2^m)`!
      have hpair_exact : ∀ r, r % 2 = 1 → r < 2 ^ m →
          outCount72 (m + 1) r + outCount72 (m + 1) (r + 2 ^ m) =
          2 * outCount72 m r +
          (if r == 1 then 2 ^ (2 * m) else 0) +
          (2 ^ (2 * m - 2) + 2 ^ m) *
            (if r == 1 then 0 else if (r + 2 ^ v2Aux72 m (r - 1) - 1) % 2 ^ m == 0 then 1 else 0) := by
        intro r hro hrlt
        by_cases hr1 : r = 1
        · subst hr1
          unfold outCount72
          have hne1 : 1 + 2 ^ m ≠ 1 := by have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega); omega
          have hsub : 1 + 2 ^ m - 1 = 2 ^ m := by omega
          have hv : v2Aux72 (m + 1) (2 ^ m) = m :=
            v2Aux72_eq_of_eq_mul_odd (m + 1) (2 ^ m) m 1 (by decide) (by omega) (by ring)
          have hmod0 : (1 + 2 ^ m + 2 ^ m - 1) % 2 ^ (m + 1) = 0 := by
            have h1 : 1 + 2 ^ m + 2 ^ m - 1 = 2 ^ (m + 1) := by rw [pow_succ]; omega
            rw [h1, Nat.mod_self]
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne1, hsub, hv, hmod0, mul_zero, add_zero]
          have h1 : 2 ^ (2 * (m + 1) - 2) = 2 ^ (2 * m) := by apply congrArg (2 ^ ·); omega
          have h2 : 2 ^ (2 * (m + 1) - 3) = 2 ^ (2 * m - 1) := by apply congrArg (2 ^ ·); omega
          have h3 : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
            conv_lhs => rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega]
            rw [pow_succ]; ring
          omega
        · unfold outCount72
          have hr3 : 3 ≤ r := by omega
          have hne1' : r + 2 ^ m ≠ 1 := by omega
          have hv_pair := v2Aux72_add_pow_of_lt (by omega : 1 ≤ r - 1) (by omega : r - 1 < 2 ^ m)
          have hsub_eq : r + 2 ^ m - 1 = (r - 1) + 2 ^ m := by omega
          have hv1 : v2Aux72 (m + 1) (r - 1) = v2Aux72 m (r - 1) := hv_pair.2
          have hv2 : v2Aux72 (m + 1) (r + 2 ^ m - 1) = v2Aux72 m (r - 1) := by rw [hsub_eq]; exact hv_pair.1
          have hv_lt : v2Aux72 m (r - 1) < m := (v2Aux72_spec m (r - 1) (by omega) (by omega)).1
          have h2b_le : 2 ^ v2Aux72 m (r - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2m_split : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          set rhs := r + 2 ^ v2Aux72 m (r - 1) - 1 with hrhs_def
          have h2v_pos : 1 ≤ 2 ^ v2Aux72 m (r - 1) := Nat.one_le_pow _ _ (by omega)
          have hrhs_pos : 1 ≤ rhs := by rw [hrhs_def]; omega
          have hrhs_lt : rhs < 2 ^ (m + 1) := by
            have : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hrhs_def]; omega
          have hmod1_ne : rhs % 2 ^ (m + 1) ≠ 0 := by rw [Nat.mod_eq_of_lt hrhs_lt]; omega
          have hrhs2_eq : r + 2 ^ m + 2 ^ v2Aux72 m (r - 1) - 1 = rhs + 2 ^ m := by rw [hrhs_def]; omega
          simp only [beq_iff_eq, hr1, hne1', ↓reduceIte, hv1, hv2, hrhs2_eq, add_zero]
          rw [← hrhs_def]
          simp only [hmod1_ne, ↓reduceIte]
          by_cases hhit : rhs % 2 ^ m = 0
          · have hrhs_eq : rhs = 2 ^ m := by
              rcases Nat.dvd_of_mod_eq_zero hhit with ⟨q, hq⟩
              have hq1 : 1 ≤ q := by
                by_contra hq0
                have hq0' : q = 0 := by omega
                rw [hq0', mul_zero] at hq; omega
              have hq2 : q < 2 := by
                by_contra hge
                have : 2 ^ m * 2 ≤ 2 ^ m * q := Nat.mul_le_mul_left _ (by omega)
                omega
              have hq_eq : q = 1 := by omega
              rw [hq_eq, mul_one] at hq; exact hq
            have hmod2 : (rhs + 2 ^ m) % 2 ^ (m + 1) = 0 := by
              rw [hrhs_eq, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring, Nat.mod_self]
            have hv_rhs : v2Aux72 (m + 1) rhs = m :=
              v2Aux72_eq_of_eq_mul_odd (m + 1) rhs m 1 (by decide) (by omega) (by rw [hrhs_eq, mul_one])
            simp only [hhit, hmod2, ↓reduceIte, hv_rhs, mul_one]
            have h1 : 2 ^ (2 * (m + 1) - 3) = 2 * 2 ^ (2 * m - 2) := by
              conv_lhs => rw [show 2 * (m + 1) - 3 = (2 * m - 2) + 1 by omega]
              rw [pow_succ]; ring
            have h2 : 2 ^ (2 * m - 2) = 2 * 2 ^ (2 * m - 3) := by
              conv_lhs => rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega]
              rw [pow_succ]; ring
            omega
          · -- Non-hit case: `rhs % 2 ^ m ≠ 0`, so `v2(rhs) < m`!
            have hmod2_ne : (rhs + 2 ^ m) % 2 ^ (m + 1) ≠ 0 := by
              intro h0
              have hlt3 : rhs + 2 ^ m < 2 * 2 ^ (m + 1) := by omega
              have heq : rhs + 2 ^ m = 2 ^ (m + 1) := by
                rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                have hq1 : 1 ≤ q := by
                  by_contra hq0
                  have hq0' : q = 0 := by omega
                  rw [hq0', mul_zero] at hq; omega
                have hq2 : q < 2 := by
                  by_contra hge
                  have : 2 ^ (m + 1) * 2 ≤ 2 ^ (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
                  omega
                have hq_eq : q = 1 := by omega
                rw [hq_eq, mul_one] at hq; exact hq
              have hrhs_eq : rhs = 2 ^ m := by omega
              rw [hrhs_eq, Nat.mod_self] at hhit; exact hhit rfl
            simp only [hhit, hmod2_ne, ↓reduceIte, mul_zero, add_zero]
            -- Prove `v2Aux72 (m+1) rhs = v2Aux72 m rhs` AND `v2Aux72 (m+1) (rhs + 2^m) = v2Aux72 m rhs`!
            have hrem_pos : 1 ≤ rhs % 2 ^ m := by omega
            have hrem_lt : rhs % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
            rcases v2Aux72_spec m (rhs % 2 ^ m) hrem_pos hrem_lt with ⟨he_lt, u, huo, hrem_eq⟩
            set e := v2Aux72 m (rhs % 2 ^ m)
            set qm := rhs / 2 ^ m
            have hpow_split : 2 ^ m = 2 ^ e * 2 ^ (m - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hrhs_fact : rhs = 2 ^ e * (u + qm * 2 ^ (m - e)) := by
              have hdm : rhs = 2 ^ m * qm + rhs % 2 ^ m := (Nat.div_add_mod rhs (2 ^ m)).symm
              rw [hrem_eq] at hdm
              calc rhs = 2 ^ m * qm + 2 ^ e * u := hdm
                _ = (2 ^ e * 2 ^ (m - e)) * qm + 2 ^ e * u := by rw [hpow_split]
                _ = 2 ^ e * (u + qm * 2 ^ (m - e)) := by ring
            have hrhs2_fact : rhs + 2 ^ m = 2 ^ e * (u + (qm + 1) * 2 ^ (m - e)) := by
              calc rhs + 2 ^ m = 2 ^ e * (u + qm * 2 ^ (m - e)) + 2 ^ e * 2 ^ (m - e) := by rw [hrhs_fact, hpow_split]
                _ = 2 ^ e * (u + (qm + 1) * 2 ^ (m - e)) := by ring
            have hu1_odd : (u + qm * 2 ^ (m - e)) % 2 = 1 := by
              have h2 : 2 ^ (m - e) = 2 * 2 ^ (m - e - 1) := pow_succ_sub_one_72 (by omega)
              rw [h2]; have : qm * (2 * 2 ^ (m - e - 1)) = 2 * (qm * 2 ^ (m - e - 1)) := by ring
              omega
            have hu2_odd : (u + (qm + 1) * 2 ^ (m - e)) % 2 = 1 := by
              have h2 : 2 ^ (m - e) = 2 * 2 ^ (m - e - 1) := pow_succ_sub_one_72 (by omega)
              rw [h2]; have : (qm + 1) * (2 * 2 ^ (m - e - 1)) = 2 * ((qm + 1) * 2 ^ (m - e - 1)) := by ring
              omega
            have hv_m : v2Aux72 m rhs = e := v2Aux72_eq_of_eq_mul_odd m rhs e _ hu1_odd he_lt hrhs_fact
            have hv_m1 : v2Aux72 (m + 1) rhs = e := v2Aux72_eq_of_eq_mul_odd (m + 1) rhs e _ hu1_odd (by omega) hrhs_fact
            have hv_m2 : v2Aux72 (m + 1) (rhs + 2 ^ m) = e := v2Aux72_eq_of_eq_mul_odd (m + 1) (rhs + 2 ^ m) e _ hu2_odd (by omega) hrhs2_fact
            rw [hv_m, hv_m1, hv_m2]; ring
      have hcongr := sumOdd72_congr (2 ^ (m - 1)) (fun r hro hrlt => hpair_exact r hro (by rw [← h2m]; exact hrlt))
      rw [show (fun r => outCount72 (m + 1) r + outCount72 (m + 1) (r + 2 * 2 ^ (m - 1))) =
          (fun r => outCount72 (m + 1) r + outCount72 (m + 1) (r + 2 ^ m)) by funext r; rw [h2m]]
      rw [hcongr, sumOdd72_add, sumOdd72_add, sumOdd72_mul_left, sumOdd72_mul_left]
      have hconst1 : sumOdd72 (2 ^ (m - 1)) (fun r => if r == 1 then 2 ^ (2 * m) else 0) = 2 ^ (2 * m) := by
        have hgen : ∀ n c, 1 ≤ n → sumOdd72 n (fun r => if r == 1 then c else 0) = c := fun n c hn => by
          induction n with
          | zero => omega
          | succ t iht =>
            unfold sumOdd72
            by_cases ht0 : t = 0
            · subst ht0; simp [sumOdd72]
            · rw [iht (by omega)]; simp [ht0]
        exact hgen _ _ (Nat.one_le_pow _ _ (by omega))
      rw [hconst1]
      have hhit_m : sumOdd72 (2 ^ (m - 1)) (fun r => if r == 1 then 0 else if (r + 2 ^ v2Aux72 m (r - 1) - 1) % 2 ^ m == 0 then 1 else 0) = m - 1 :=
        hitCount72_eq m (by omega)
      rw [hhit_m]
      change 2 * reachSum72 m + 2 ^ (2 * m) + (2 ^ (2 * m - 2) + 2 ^ m) * (m - 1) =
        2 ^ (m + 1 - 2) * ((m + 1 + 1) * 2 ^ (m + 1 - 1) + (m + 1 - 1) * (m + 1 - 2))
      rw [hprev]
      -- Pure algebraic power identities closing the doubling step!
      have hp1 : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m + 1 - 2 = (m - 2) + 1 by omega]
        rw [pow_succ]; ring
      have hp2 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hp3 : 2 ^ (2 * m) = 4 * (2 ^ (m - 1) * 2 ^ (m - 1)) := by
        rw [← pow_add, show 2 * m = (m - 1 + (m - 1)) + 2 by omega, pow_add]; ring
      have hp4 : 2 ^ (2 * m - 2) = 2 ^ (m - 1) * 2 ^ (m - 1) := by
        rw [← pow_add, show 2 * m - 2 = (m - 1) + (m - 1) by omega]
      have hp5 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
        rw [pow_succ]; ring
      have hp6 : 2 ^ m = 4 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m = (m - 2) + 2 by omega]
        rw [pow_add]; ring
      have hsub_m : m + 1 - 1 = m := by omega
      have hsub_m2 : m + 1 - 2 = m - 1 := by omega
      have hsub_m1 : m = (m - 1) + 1 := by omega
      have hsub_m2' : m - 1 = (m - 2) + 1 := by omega
      rw [hp1, hp2, hp3, hp4, hp6, hsub_m, hsub_m2]
      rw [hp5]
      -- Now everything is a polynomial in `2 ^ (m - 2)` and `m - 2`!
      set P := 2 ^ (m - 2)
      set t := m - 2
      have hm_eq : m = t + 2 := by omega
      have hm1_eq : m - 1 = t + 1 := by omega
      rw [hm1_eq]
      have hm2_eq : m + 1 + 1 = t + 4 := by omega
      rw [hm2_eq, hm_eq]
      ring

private theorem two_pow_gt_linear_quad_72 :
    ∀ N, 1 ≤ N → ∃ k, 3 ≤ k ∧ N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)) < 2 ^ (2 * k - 1) := by
  -- Helper: `2 ^ (k - 1) > 4 * k` for all `k ≥ 7` (and `2 ^ (k - 1) ≥ 2 * (k + 1)` for `k ≥ 5`),
  -- wait even simpler: `((k + 1) * 2^(k-1) + (k-1)*(k-2)) ≤ (k + 2) * 2^(k-1)` for all `k ≥ 3`
  -- since `(k-1)*(k-2) ≤ 2^(k-1)`? Check: k=3: 2≤4, k=4: 6≤8, k=5: 12≤16, k=6: 20≤32, k=7: 30≤64! YES!!
  have hquad : ∀ k, 3 ≤ k → (k - 1) * (k - 2) ≤ 2 ^ (k - 1) := fun k hk => by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m < 4
      · have hm23 : m = 2 ∨ m = 3 := by omega
        rcases hm23 with rfl | rfl <;> decide
      · have hprev := ih (by omega)
        have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        have hstep : m * (m - 1) ≤ 2 * ((m - 1) * (m - 2)) := by
          set s := m - 2
          have hm : m = s + 2 := by omega
          have hm1 : m - 1 = s + 1 := by omega
          rw [hm1, hm]
          have hs : 2 ≤ s := by omega
          nlinarith
        have h1 : m + 1 - 1 = m := by omega
        have h2 : m + 1 - 2 = m - 1 := by omega
        rw [hpow]
        calc (m + 1 - 1) * (m + 1 - 2) = m * (m - 1) := by rw [h1, h2]
          _ ≤ 2 * ((m - 1) * (m - 2)) := hstep
          _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 hprev
  -- And `2 ^ k > (k + 2) * N` for `k = N + 4`? Even simpler: `2 ^ n > 2 * n^2` for `n ≥ 7`, so pick `k = 2 * N + 7`!
  have hexp : ∀ n, 7 ≤ n → n * n < 2 ^ n := fun n hn => by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm7 : m < 7
      · have hm6 : m = 6 := by omega
        subst hm6; decide
      · have hprev := ih (by omega)
        rw [pow_succ]; nlinarith
  intro N hN
  refine ⟨N + 7, by omega, ?_⟩
  set k := N + 7
  have hq := hquad k (by omega)
  have h1 : (k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2) ≤ (k + 2) * 2 ^ (k - 1) := by
    have : (k + 2) * 2 ^ (k - 1) = (k + 1) * 2 ^ (k - 1) + 2 ^ (k - 1) := by ring
    omega
  have h2 : N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)) ≤ (N * (k + 2)) * 2 ^ (k - 1) := by
    calc N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))
        ≤ N * ((k + 2) * 2 ^ (k - 1)) := Nat.mul_le_mul_left N h1
      _ = (N * (k + 2)) * 2 ^ (k - 1) := by ring
  have h3 : N * (k + 2) < 2 ^ k := by
    have hlt : N * (k + 2) ≤ k * k := by
      have : k = N + 7 := rfl; nlinarith
    have := hexp k (by omega)
    omega
  have h4 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  rw [h4]
  have h5 : (N * (k + 2)) * 2 ^ (k - 1) < 2 ^ k * 2 ^ (k - 1) :=
    Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega))
  omega

/-- Pure-`ℕ` sum of non-hit out-degrees `∑_{r≠1, non-hit} 2^{v_2(rhs)} = 2^{k-2} (k-1)(k-2)` (`∀ k ≥ 3`). -/
private def nonHitSum72 (k : ℕ) : ℕ :=
  sumOdd72 (2 ^ (k - 1)) (fun r =>
    if r == 1 then 0
    else if (r + 2 ^ (v2Aux72 k (r - 1)) - 1) % 2 ^ k == 0 then 0
    else 2 ^ (v2Aux72 k (r + 2 ^ (v2Aux72 k (r - 1)) - 1)))

private theorem sumOdd72_const_one_72 (n c : ℕ) (hn : 1 ≤ n) :
    sumOdd72 n (fun r => if r == 1 then c else 0) = c := by
  induction n with
  | zero => omega
  | succ t iht =>
    unfold sumOdd72
    by_cases ht0 : t = 0
    · subst ht0; simp [sumOdd72]
    · rw [iht (by omega)]; simp [ht0]

private theorem nonHitSum72_eq (k : ℕ) (hk : 3 ≤ k) :
    nonHitSum72 k = 2 ^ (k - 2) * (k - 1) * (k - 2) := by
  have hdecomp : reachSum72 k = 2 ^ (2 * k - 2) + 2 ^ (2 * k - 3) * hitCount72 k + nonHitSum72 k := by
    unfold reachSum72 hitCount72 nonHitSum72
    rw [← sumOdd72_const_one_72 (2 ^ (k - 1)) (2 ^ (2 * k - 2)) (Nat.one_le_pow _ _ (by omega))]
    rw [← sumOdd72_mul_left, ← sumOdd72_add, ← sumOdd72_add]
    apply sumOdd72_congr
    intro r _ _
    unfold outCount72
    by_cases hr1 : r = 1
    · subst hr1; simp
    · simp only [beq_iff_eq, hr1, ↓reduceIte]
      by_cases hhit : (r + 2 ^ v2Aux72 k (r - 1) - 1) % 2 ^ k = 0 <;> simp [hhit]
  have hclosed := reachSum72_closed_form k hk
  have hhit := hitCount72_eq k (by omega)
  rw [hclosed, hhit] at hdecomp
  have hpow1 : 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 3) := by
    conv_lhs => rw [show 2 * k - 2 = (2 * k - 3) + 1 by omega]
    rw [pow_succ]; ring
  have hpow2 : 2 ^ (k - 2) * 2 ^ (k - 1) = 2 ^ (2 * k - 3) := by
    rw [← pow_add]; apply congrArg (2 ^ ·); omega
  have hrew : 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)) =
      2 ^ (2 * k - 2) + 2 ^ (2 * k - 3) * (k - 1) + 2 ^ (k - 2) * (k - 1) * (k - 2) := by
    have hk1 : k + 1 = 2 + (k - 1) := by omega
    calc 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))
        = (k + 1) * (2 ^ (k - 2) * 2 ^ (k - 1)) + 2 ^ (k - 2) * (k - 1) * (k - 2) := by ring
      _ = (2 + (k - 1)) * 2 ^ (2 * k - 3) + 2 ^ (k - 2) * (k - 1) * (k - 2) := by rw [hk1, hpow2]
      _ = 2 * 2 ^ (2 * k - 3) + 2 ^ (2 * k - 3) * (k - 1) + 2 ^ (k - 2) * (k - 1) * (k - 2) := by ring
      _ = 2 ^ (2 * k - 2) + 2 ^ (2 * k - 3) * (k - 1) + 2 ^ (k - 2) * (k - 1) * (k - 2) := by rw [← hpow1]
  omega

/-- **EXACT UNIVERSAL ALL-ODD-`q ≥ 3` CLOSED-FORM SCALING LAW (`[NT2B]`)**:
`reachSumGen72 o L k = 2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2))`! -/
private theorem reachSumGen72_closed_form (o L k : ℕ) (hk : 3 ≤ k) :
    reachSumGen72 o L k = 2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2)) := by
  have hdecomp : reachSumGen72 o L k =
      o * 2 ^ (k - 1) * L + (2 ^ (k - 1) * L) * hitCount72 k + nonHitSum72 k := by
    unfold reachSumGen72 hitCount72 nonHitSum72
    rw [← sumOdd72_const_one_72 (2 ^ (k - 1)) (o * 2 ^ (k - 1) * L) (Nat.one_le_pow _ _ (by omega))]
    rw [← sumOdd72_mul_left, ← sumOdd72_add, ← sumOdd72_add]
    apply sumOdd72_congr
    intro r _ _
    unfold outCountGen72
    by_cases hr1 : r = 1
    · subst hr1; simp
    · simp only [beq_iff_eq, hr1, ↓reduceIte]
      by_cases hhit : (r + 2 ^ v2Aux72 k (r - 1) - 1) % 2 ^ k = 0 <;> simp [hhit]
  rw [hdecomp, hitCount72_eq k (by omega), nonHitSum72_eq k hk]
  have hp : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
    rw [pow_succ]; ring
  have hsub : o + k - 1 = o + (k - 1) := by omega
  rw [hp, hsub]; ring

private theorem two_pow_gt_gen_72 (o L N : ℕ) (ho : 1 ≤ o) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    ∃ k, 3 ≤ k ∧ N * (o * L * reachSumGen72 o L k) < (o * 2 ^ (k - 1) * L) ^ 2 := by
  have hcub : ∀ n, 14 ≤ n → 4 * n * n * n < 2 ^ n := fun n hn => by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm14 : m < 14
      · have hm13 : m = 13 := by omega
        subst hm13; decide
      · have hprev := ih (by omega)
        have hstep : 4 * (m + 1) * (m + 1) * (m + 1) ≤ 2 * (4 * m * m * m) := by
          have hm_ge : 14 ≤ m := by omega
          nlinarith [mul_nonneg (show (0 : ℕ) ≤ m by omega) (show (0 : ℕ) ≤ m by omega)]
        rw [pow_succ]; omega
  set k := N + 2 * o + 14
  have hk3 : 3 ≤ k := by omega
  have hk14 : 14 ≤ k := by omega
  refine ⟨k, hk3, ?_⟩
  rw [reachSumGen72_closed_form o L k hk3]
  have hpoly : 2 * L * (o + k - 1) + (k - 1) * (k - 2) ≤ (2 * o + 2 * k + k * k) * (o * L) := by
    have h1 : o + k - 1 ≤ o + k := by omega
    have h2 : (k - 1) * (k - 2) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * L * (o + k - 1) ≤ 2 * L * (o + k) := Nat.mul_le_mul_left _ h1
    have h4 : 1 ≤ o * L := Nat.mul_pos ho hL
    have h5 : L ≤ o * L := by
      calc L = 1 * L := by ring
        _ ≤ o * L := Nat.mul_le_mul_right L ho
    have h6 : 2 * L * (o + k) ≤ (2 * o + 2 * k) * (o * L) := by
      calc 2 * L * (o + k) = (2 * o + 2 * k) * L := by ring
        _ ≤ (2 * o + 2 * k) * (o * L) := Nat.mul_le_mul_left _ h5
    have h7 : k * k ≤ k * k * (o * L) := by
      calc k * k = k * k * 1 := by ring
        _ ≤ k * k * (o * L) := Nat.mul_le_mul_left _ h4
    have h8 : (2 * o + 2 * k) * (o * L) + k * k * (o * L) = (2 * o + 2 * k + k * k) * (o * L) := by ring
    omega
  have hNbound : N * (2 * o + 2 * k + k * k) < 2 ^ k := by
    have hle1 : N * (2 * o + 2 * k + k * k) ≤ 4 * k * k * k := by
      have hNk : N ≤ k := by omega
      have h2ok : 2 * o ≤ k := by omega
      have h2k : 2 * k ≤ k * k := by nlinarith
      nlinarith
    have := hcub k hk14
    omega
  have hmid : N * (2 * L * (o + k - 1) + (k - 1) * (k - 2)) < 2 ^ k * (o * L) := by
    calc N * (2 * L * (o + k - 1) + (k - 1) * (k - 2))
        ≤ N * ((2 * o + 2 * k + k * k) * (o * L)) := Nat.mul_le_mul_left N hpoly
      _ = (N * (2 * o + 2 * k + k * k)) * (o * L) := by ring
      _ < 2 ^ k * (o * L) := Nat.mul_lt_mul_of_pos_right hNbound (Nat.mul_pos ho hL)
  have hfac_pos : 0 < o * L * 2 ^ (k - 2) := Nat.mul_pos (Nat.mul_pos ho hL) (Nat.pow_pos (by omega))
  have hl : N * (o * L * (2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2)))) =
      (o * L * 2 ^ (k - 2)) * (N * (2 * L * (o + k - 1) + (k - 1) * (k - 2))) := by ring
  have hr : (o * 2 ^ (k - 1) * L) ^ 2 = (o * L * 2 ^ (k - 2)) * (2 ^ k * (o * L)) := by
    have hp : 2 ^ (k - 1) * 2 ^ (k - 1) = 2 ^ (k - 2) * 2 ^ k := by
      rw [← pow_add, ← pow_add]; apply congrArg (2 ^ ·); omega
    calc (o * 2 ^ (k - 1) * L) ^ 2 = (o * L) * (o * L) * (2 ^ (k - 1) * 2 ^ (k - 1)) := by ring
      _ = (o * L) * (o * L) * (2 ^ (k - 2) * 2 ^ k) := by rw [hp]
      _ = (o * L * 2 ^ (k - 2)) * (2 ^ k * (o * L)) := by ring
  rw [hl, hr]
  exact Nat.mul_lt_mul_of_pos_left hmid hfac_pos

/-- Universal ALL-odd-`q ≥ 3`, ALL-`k ≥ 3` `q x + 1` wave-transition algebraic lock (`[NT2B]`). -/
private theorem universal_odd_q_wave_lock_72 :
    ∀ q k m, 3 ≤ q → q % 2 = 1 → 3 ≤ k → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let rk := (q ^ a j * t j) % 2 ^ k
        (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1) % q = 2 ^ (d j - 1) % q ∧
        (t nxt * 2 ^ a nxt) % q ≠ 1 ∧
        (rk = 1 → k ≤ d j - 1) ∧
        (rk ≠ 1 →
          let b := v2Aux72 k (rk - 1)
          let rhs := rk + 2 ^ b - 1
          d j - 1 = b ∧ 1 ≤ b ∧ b < k ∧
          (rhs % 2 ^ k = 0 → k - b ≤ a nxt ∧ (t nxt * 2 ^ (b + a nxt)) % q = (2 ^ b - 1) % q) ∧
          (rhs % 2 ^ k ≠ 0 →
            let e := v2Aux72 k (rhs % 2 ^ k)
            b < e ∧ e < k ∧ a nxt = e - b ∧
            t nxt % 2 ^ (k - e) = (rhs / 2 ^ e) % 2 ^ (k - e) ∧
            (t nxt * 2 ^ e) % q = (2 ^ b - 1) % q)) := by
  intro q k m hq3 hqo hk3 hm x a d hC hd2 t j hj nxt rk
  have hnxt : nxt < m := Nat.mod_lt _ (by omega)
  have hdj2 := hd2 j hj
  have hpar_j := hC.1 j hj
  have hpar_n := hC.1 nxt hnxt
  have hv2 := reduced_step_plus_72 hq3 hm hC hj
  change 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j at hv2
  have hdiv_n := hC.2.2.1 nxt hnxt
  have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' hdiv_n
  have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
    calc 2 ^ ((d j - 1) + a nxt) * t nxt
        = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
      _ = 2 ^ (d j - 1) * ((q - 2) * x nxt + 1) := by rw [hmul_n]
      _ = (2 ^ (d j - 1) * ((q - 2) * x nxt) + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
  have hqa_dvd : q ∣ q ^ a j := by simpa only [pow_one] using (pow_dvd_pow_72 (b := q) hpar_j.2.2.1)
  have hmodq_eq : (t nxt * 2 ^ ((d j - 1) + a nxt)) % q = (2 ^ (d j - 1) - 1) % q := by
    rcases hqa_dvd with ⟨wq, hwq⟩
    rw [mul_comm, hstep, hwq, mul_assoc, Nat.mul_add_mod]
  have hVq : (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1) % q = 2 ^ (d j - 1) % q := by
    rcases hqa_dvd with ⟨wq, hwq⟩
    have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1 = q * (wq * t j) + 2 ^ (d j - 1) := by
      have hl : 2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [pow_add]; ring
      have ha : q * wq * t j = q * (wq * t j) := by ring
      rw [hl, hstep, hwq, ha]; omega
    rw [h2, Nat.mul_add_mod]
  have hnot1 : (t nxt * 2 ^ a nxt) % q ≠ 1 := by
    intro h1
    have hmul1 : (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1) % q = (2 ^ (d j - 1) + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, h1, mul_one, Nat.mod_mod, ← Nat.add_mod]
    rw [hmul1] at hVq
    have hq_dvd_1 : (2 ^ (d j - 1) + 1) % q ≠ 2 ^ (d j - 1) % q := by
      have hlt : 2 ^ (d j - 1) % q < q := Nat.mod_lt _ (by omega)
      by_cases hlast : 2 ^ (d j - 1) % q + 1 < q
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt hlast]; omega
      · have htop : 2 ^ (d j - 1) % q + 1 = q := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), htop, Nat.mod_self]; omega
    exact hq_dvd_1 hVq
  have hqx_odd : ((q - 2) * x nxt) % 2 = 1 := by
    rw [Nat.mul_mod, hpar_n.2.1, show (q - 2) % 2 = 1 by omega]
  refine ⟨hVq, hnot1, ?_, ?_⟩
  · intro hrk1
    by_contra hlt
    have h2k_split : 2 ^ k = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    set qk := (q ^ a j * t j) / 2 ^ k
    have hdm : q ^ a j * t j = 2 ^ k * qk + 1 := by
      have h := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm; change _ = _ + rk at h; rw [hrk1] at h; exact h
    rw [← hv2, h2k_split] at hdm
    have hcancel : (q - 2) * x nxt = 2 ^ (k - (d j - 1)) * qk := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (d j - 1))
      calc 2 ^ (d j - 1) * ((q - 2) * x nxt) = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) * qk := by omega
        _ = 2 ^ (d j - 1) * (2 ^ (k - (d j - 1)) * qk) := by ring
    have h2pos : 2 ^ (k - (d j - 1)) = 2 * 2 ^ (k - (d j - 1) - 1) := pow_succ_sub_one_72 (by omega)
    rw [h2pos, mul_assoc] at hcancel; omega
  · intro hrk_ne1
    have hrk_odd : rk % 2 = 1 := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_succ_sub_one_72 (by omega)
      set qk := (q ^ a j * t j) / 2 ^ k
      have hdm : q ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
      have h2b_ev : 2 ^ (d j - 1) = 2 * 2 ^ (d j - 1 - 1) := pow_succ_sub_one_72 (by omega)
      rw [← hv2, h2b_ev, h2k, mul_assoc, mul_assoc] at hdm; omega
    have hrk_lt : rk < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hrk_ge3 : 3 ≤ rk := by omega
    rcases v2Aux72_spec k (rk - 1) (by omega) (by omega) with ⟨hb_lt, u, huo, hu_eq⟩
    set b := v2Aux72 k (rk - 1)
    have hb_ge1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, one_mul] at hu_eq; omega
    have hdj_eq_b : d j - 1 = b := by
      set qk := (q ^ a j * t j) / 2 ^ k
      have hdm : q ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
      have h2k_split : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2_ev : 2 ^ (k - b) = 2 * 2 ^ (k - b - 1) := pow_succ_sub_one_72 (by omega)
      have hmul_eq : 2 ^ (d j - 1) * ((q - 2) * x nxt) = 2 ^ b * (2 ^ (k - b) * qk + u) := by
        have h1 : rk = 2 ^ b * u + 1 := by omega
        rw [← hv2, h1, h2k_split] at hdm
        have : 2 ^ b * 2 ^ (k - b) * qk + (2 ^ b * u + 1) = 2 ^ b * (2 ^ (k - b) * qk + u) + 1 := by ring
        omega
      have hodd_rhs : (2 ^ (k - b) * qk + u) % 2 = 1 := by rw [h2_ev, mul_assoc]; omega
      exact (unique_odd_part_72 hqx_odd hodd_rhs hmul_eq).1
    rw [hdj_eq_b] at hstep hmodq_eq
    set rhs := rk + 2 ^ b - 1
    have hstep_mod_k : 2 ^ (b + a nxt) * t nxt = 2 ^ k * ((q ^ a j * t j) / 2 ^ k) + rhs := by
      have hdm := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
      change q ^ a j * t j = 2 ^ k * ((q ^ a j * t j) / 2 ^ k) + rk at hdm
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
      omega
    have htn_odd : t nxt % 2 = 1 := t_plus_odd_72 hC hnxt
    refine ⟨hdj_eq_b, hb_ge1, hb_lt, ?_, ?_⟩
    · intro hrhs0
      refine ⟨?_, hmodq_eq⟩
      rcases Nat.dvd_of_mod_eq_zero hrhs0 with ⟨w, hw⟩
      change rhs = 2 ^ k * w at hw
      have h2k_dvd : 2 ^ k ∣ 2 ^ (b + a nxt) * t nxt :=
        ⟨(q ^ a j * t j) / 2 ^ k + w, by rw [hstep_mod_k, hw]; ring⟩
      by_contra hlt
      have h2k_s : 2 ^ k = 2 ^ (b + a nxt) * 2 ^ (k - (b + a nxt)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rcases h2k_dvd with ⟨v, hv⟩
      rw [h2k_s, mul_assoc] at hv
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (b + a nxt)) hv
      have h2pos : 2 ^ (k - (b + a nxt)) = 2 * 2 ^ (k - (b + a nxt) - 1) := pow_succ_sub_one_72 (by omega)
      rw [h2pos, mul_assoc] at hcancel; omega
    · intro hrhs_ne0
      change rhs % 2 ^ k ≠ 0 at hrhs_ne0
      have hrem_pos : 1 ≤ rhs % 2 ^ k := by omega
      have hrem_lt : rhs % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
      rcases v2Aux72_spec k (rhs % 2 ^ k) hrem_pos hrem_lt with ⟨he_lt, v, hvo, hv_eq⟩
      set e := v2Aux72 k (rhs % 2 ^ k)
      have hrhs_eq_u : rhs = 2 ^ b * (u + 1) := by
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        have h2 : rk = 2 ^ b * u + 1 := by omega
        calc rhs = rk + 2 ^ b - 1 := rfl
          _ = (2 ^ b * u + 1) + 2 ^ b - 1 := by rw [h2]
          _ = 2 ^ b * (u + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hb1_dvd_rhs : 2 ^ (b + 1) ∣ rhs := by
        refine ⟨(u + 1) / 2, ?_⟩
        calc rhs = 2 ^ b * (u + 1) := hrhs_eq_u
          _ = 2 ^ b * (2 * ((u + 1) / 2)) := by congr 1; omega
          _ = 2 ^ (b + 1) * ((u + 1) / 2) := by rw [pow_succ]; ring
      have hb_lt_e : b < e := by
        by_contra hle
        have h2e_s : 2 ^ (b + 1) = 2 ^ e * 2 ^ (b + 1 - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2k_s : 2 ^ k = 2 ^ (b + 1) * 2 ^ (k - (b + 1)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        set qr := rhs / 2 ^ k
        have hdm_r : rhs = 2 ^ k * qr + rhs % 2 ^ k := (Nat.div_add_mod rhs (2 ^ k)).symm
        rcases hb1_dvd_rhs with ⟨w, hw⟩
        rw [hv_eq, hw, h2k_s] at hdm_r
        have h2b1_dvd_rem : 2 ^ (b + 1) ∣ 2 ^ e * v := by
          refine ⟨w - 2 ^ (k - (b + 1)) * qr, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have : 2 ^ (b + 1) * (2 ^ (k - (b + 1)) * qr) = 2 ^ (b + 1) * 2 ^ (k - (b + 1)) * qr := by ring
          omega
        rcases h2b1_dvd_rem with ⟨z, hz⟩
        rw [h2e_s, mul_assoc] at hz
        have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ e) hz
        have h2pos : 2 ^ (b + 1 - e) = 2 * 2 ^ (b + 1 - e - 1) := pow_succ_sub_one_72 (by omega)
        rw [h2pos, mul_assoc] at hcancel; omega
      have h2k_e : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2ke_ev : 2 ^ (k - e) = 2 * 2 ^ (k - e - 1) := pow_succ_sub_one_72 (by omega)
      have hdm_r := (Nat.div_add_mod rhs (2 ^ k)).symm
      set Q := (q ^ a j * t j) / 2 ^ k + rhs / 2 ^ k
      have hfull_eq : 2 ^ (b + a nxt) * t nxt = 2 ^ e * (2 ^ (k - e) * Q + v) := by
        rw [hstep_mod_k]
        calc 2 ^ k * ((q ^ a j * t j) / 2 ^ k) + rhs
            = 2 ^ k * ((q ^ a j * t j) / 2 ^ k) + (2 ^ k * (rhs / 2 ^ k) + rhs % 2 ^ k) := by rw [← hdm_r]
          _ = 2 ^ k * Q + 2 ^ e * v := by rw [hv_eq]; ring
          _ = 2 ^ e * (2 ^ (k - e) * Q + v) := by rw [h2k_e]; ring
      have hodd_qv : (2 ^ (k - e) * Q + v) % 2 = 1 := by rw [h2ke_ev, mul_assoc]; omega
      have huniq := unique_odd_part_72 htn_odd hodd_qv hfull_eq
      have hba_eq : b + a nxt = e := huniq.1
      have htn_eq : t nxt = 2 ^ (k - e) * Q + v := huniq.2
      have hdiv_rhs : rhs / 2 ^ e = 2 ^ (k - e) * (rhs / 2 ^ k) + v := by
        set qr := rhs / 2 ^ k
        have h1 : rhs = 2 ^ e * (2 ^ (k - e) * qr + v) := by
          calc rhs = 2 ^ k * qr + rhs % 2 ^ k := hdm_r
            _ = 2 ^ e * 2 ^ (k - e) * qr + 2 ^ e * v := by rw [hv_eq, h2k_e]
            _ = 2 ^ e * (2 ^ (k - e) * qr + v) := by ring
        rw [h1, Nat.mul_div_right _ (Nat.pow_pos (by omega))]
      refine ⟨hb_lt_e, he_lt, by omega, ?_, ?_⟩
      · rw [htn_eq, hdiv_rhs, Nat.mul_add_mod, Nat.mul_add_mod]
      · rw [← hba_eq]; exact hmodq_eq

/-! ### Flagship Public Theorem 1 (`[NS2B]`): Universal ALL-`k ≥ 3` `2^k`-Adic Wave Lock & Exponential Forbidden-Edge Scaling Law (`→ 100%`) -/

/-- **Flagship Theorem 1 (`[NS2B]`, Universal ALL-`k ≥ 3` `2^k`-Adic Wave-Transition Lock & Exact Closed-Form Forbidden-Edge Scaling Law `F_forb(k) → 100%`)**:
1. **Universal ALL-`k ≥ 3` `3x + 1` Wave-Transition Algebraic Lock (`∀ k ≥ 3, ∀ m ≥ 1, ∀ j < m`)**:
   - Universal `3 ∤ x_{j+1}` invariant: `(t nxt * 2 ^ a nxt) % 3 ≠ 1`;
   - Exact `r_k := (3 ^ a j * t j) % 2 ^ k` transition lock:
     - `r_k = 1 → k ≤ d j - 1 ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)`;
     - `r_k ≠ 1`: `b = d j - 1 = v2Aux72 k (r_k - 1)` (`1 ≤ b < k`), with `rhs := r_k + 2 ^ b - 1`:
       - `rhs % 2 ^ k = 0 → k - b ≤ a nxt ∧ (t nxt % 3 = 0 ↔ b % 2 = 0)`;
       - `rhs % 2 ^ k ≠ 0` (`e := v2Aux72 k (rhs % 2 ^ k)`): `a nxt = e - b`,
         `t nxt % 2 ^ (k - e) = (rhs / 2 ^ e) % 2 ^ (k - e)`, AND `(t nxt * 2 ^ e) % 3 = (2 ^ b - 1) % 3`!
2. **Exact Closed-Form ALL-`k ≥ 3` Forbidden-Edge Scaling Law (`∀ k ≥ 3` TO `+∞`!)**:
   - `hitCount72 k = k - 1` (`∀ k ≥ 1`);
   - `reachSum72 k = 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))`;
   - Exact denominator-cleared scaling identity over the `|S_k|^2 = (2 ^ (2k - 2)) ^ 2` valid edge space:
     `(2 ^ (k - 1) * reachSum72 k) * 2 ^ (2 * k - 1) = (2 ^ (2 * k - 2)) ^ 2 * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))`;
   - **Exponential Convergence to `100%` Forbidden**:
     `∀ N ≥ 1, ∃ k ≥ 3, N * (2 ^ (k - 1) * reachSum72 k) < (2 ^ (2 * k - 2)) ^ 2`! -/
theorem universal_three_x_plus_one_all_k_two_adic_wave_lock_and_exponential_forbidden_scaling :
    -- (1) Universal ALL-k >= 3 3x+1 Wave-Transition Algebraic Lock
    (∀ k m, 3 ≤ k → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let rk := (3 ^ a j * t j) % 2 ^ k
        (t nxt * 2 ^ a nxt) % 3 ≠ 1 ∧
        (rk = 1 → k ≤ d j - 1 ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)) ∧
        (rk ≠ 1 →
          let b := v2Aux72 k (rk - 1)
          let rhs := rk + 2 ^ b - 1
          d j - 1 = b ∧ 1 ≤ b ∧ b < k ∧
          (rhs % 2 ^ k = 0 → k - b ≤ a nxt ∧ (t nxt % 3 = 0 ↔ b % 2 = 0)) ∧
          (rhs % 2 ^ k ≠ 0 →
            let e := v2Aux72 k (rhs % 2 ^ k)
            b < e ∧ e < k ∧ a nxt = e - b ∧
            t nxt % 2 ^ (k - e) = (rhs / 2 ^ e) % 2 ^ (k - e) ∧
            (t nxt * 2 ^ e) % 3 = (2 ^ b - 1) % 3))) ∧
    -- (2) Exact Closed-Form ALL-k >= 3 3x+1 Forbidden-Edge Scaling Law (F_forb(k) -> 100% Exponentially!)
    ((∀ k, 1 ≤ k → hitCount72 k = k - 1) ∧
     (∀ k, 3 ≤ k → reachSum72 k = 2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) ∧
     (∀ k, 3 ≤ k →
       (2 ^ (k - 1) * reachSum72 k) * 2 ^ (2 * k - 1) =
       (2 ^ (2 * k - 2)) ^ 2 * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) ∧
     (∀ N, 1 ≤ N → ∃ k, 3 ≤ k ∧ N * (2 ^ (k - 1) * reachSum72 k) < (2 ^ (2 * k - 2)) ^ 2)) ∧
    -- (3) [NT2B] Universal ALL-Odd-q >= 3 Wave-Transition Lock & Exact Closed-Form F_forb(q, k) -> 100%!
    ((∀ q k m, 3 ≤ q → q % 2 = 1 → 3 ≤ k → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let rk := (q ^ a j * t j) % 2 ^ k
        (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt) + 1) % q = 2 ^ (d j - 1) % q ∧
        (t nxt * 2 ^ a nxt) % q ≠ 1 ∧
        (rk = 1 → k ≤ d j - 1) ∧
        (rk ≠ 1 →
          let b := v2Aux72 k (rk - 1)
          let rhs := rk + 2 ^ b - 1
          d j - 1 = b ∧ 1 ≤ b ∧ b < k ∧
          (rhs % 2 ^ k = 0 → k - b ≤ a nxt ∧ (t nxt * 2 ^ (b + a nxt)) % q = (2 ^ b - 1) % q) ∧
          (rhs % 2 ^ k ≠ 0 →
            let e := v2Aux72 k (rhs % 2 ^ k)
            b < e ∧ e < k ∧ a nxt = e - b ∧
            t nxt % 2 ^ (k - e) = (rhs / 2 ^ e) % 2 ^ (k - e) ∧
            (t nxt * 2 ^ e) % q = (2 ^ b - 1) % q))) ∧
     (∀ o L k, 3 ≤ k → reachSumGen72 o L k = 2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2))) ∧
     (∀ o L k, 3 ≤ k →
       (o * L * reachSumGen72 o L k) * (2 ^ k * o * L) =
       (o * 2 ^ (k - 1) * L) ^ 2 * (2 * L * (o + k - 1) + (k - 1) * (k - 2))) ∧
     (∀ o L N, 1 ≤ o → 1 ≤ L → 1 ≤ N →
       ∃ k, 3 ≤ k ∧ N * (o * L * reachSumGen72 o L k) < (o * 2 ^ (k - 1) * L) ^ 2)) := by
  refine ⟨?_, ⟨hitCount72_eq, reachSum72_closed_form, ?_, ?_⟩,
    ⟨universal_odd_q_wave_lock_72, reachSumGen72_closed_form, ?_, two_pow_gt_gen_72⟩⟩
  · -- Part (1): Universal ALL-k Wave-Transition Lock
    intro k m hk3 hm x a d hC hd2 t j hj nxt rk
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hpar_j := hC.1 j hj
    have hpar_n := hC.1 nxt hnxt
    have hv2 := reduced_step_plus_72 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ ((d j - 1) + a nxt) * t nxt
          = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * (x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    -- Universal mod-3 relation: `(t nxt * 2 ^ ((d j - 1) + a nxt)) % 3 = (2 ^ (d j - 1) - 1) % 3`!
    have hmod3_eq : (t nxt * 2 ^ ((d j - 1) + a nxt)) % 3 = (2 ^ (d j - 1) - 1) % 3 := by
      have h3a : 3 ∣ 3 ^ a j := by rw [show (3 : ℕ) = 3 ^ 1 by decide]; exact pow_dvd_pow_72 hpar_j.2.2.1
      rcases h3a with ⟨w3, hw3⟩
      rw [mul_comm, hstep, hw3, mul_assoc, Nat.mul_add_mod]
    have h3_iff : t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0 := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have h2_ndiv3 : 2 ^ ((d j - 1) + a nxt) % 3 = 1 ∨ 2 ^ ((d j - 1) + a nxt) % 3 = 2 := by
        by_cases hp : ((d j - 1) + a nxt) % 2 = 0
        · exact Or.inl ((two_pow_mod_three_72 _).1 hp)
        · exact Or.inr ((two_pow_mod_three_72 _).2 (by omega))
      constructor
      · intro ht0
        have h0 : (t nxt * 2 ^ ((d j - 1) + a nxt)) % 3 = 0 := by rw [Nat.mul_mod, ht0]; simp
        rw [h0] at hmod3_eq
        by_contra hodd
        have h2b := (two_pow_mod_three_72 (d j - 1)).2 (by omega); omega
      · intro hbev
        have h2b := (two_pow_mod_three_72 (d j - 1)).1 hbev
        have h0 : (2 ^ (d j - 1) - 1) % 3 = 0 := by omega
        rw [h0] at hmod3_eq
        rw [Nat.mul_mod] at hmod3_eq
        rcases h2_ndiv3 with h2 | h2 <;> rw [h2] at hmod3_eq <;> omega
    have hnot1 : (t nxt * 2 ^ a nxt) % 3 ≠ 1 := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hrew : (t nxt * 2 ^ a nxt) * 2 ^ (d j - 1) = t nxt * 2 ^ ((d j - 1) + a nxt) := by rw [pow_add]; ring
      by_cases hbev : (d j - 1) % 2 = 0
      · have h2b := (two_pow_mod_three_72 (d j - 1)).1 hbev
        have h0 : (2 ^ (d j - 1) - 1) % 3 = 0 := by omega
        rw [← hrew, h0, Nat.mul_mod, h2b] at hmod3_eq; omega
      · have h2b := (two_pow_mod_three_72 (d j - 1)).2 (by omega)
        have h1' : (2 ^ (d j - 1) - 1) % 3 = 1 := by omega
        rw [← hrew, h1', Nat.mul_mod, h2b] at hmod3_eq; omega
    refine ⟨hnot1, ?_, ?_⟩
    · intro hrk1
      refine ⟨?_, h3_iff⟩
      by_contra hlt
      have h2k_split : 2 ^ k = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      set qk := (3 ^ a j * t j) / 2 ^ k
      have hdm : 3 ^ a j * t j = 2 ^ k * qk + 1 := by
        have h := (Nat.div_add_mod (3 ^ a j * t j) (2 ^ k)).symm; change _ = _ + rk at h; rw [hrk1] at h; exact h
      rw [← hv2, h2k_split] at hdm
      have hcancel : x nxt = 2 ^ (k - (d j - 1)) * qk := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (d j - 1))
        calc 2 ^ (d j - 1) * x nxt = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) * qk := by omega
          _ = 2 ^ (d j - 1) * (2 ^ (k - (d j - 1)) * qk) := by ring
      have h2pos : 2 ^ (k - (d j - 1)) = 2 * 2 ^ (k - (d j - 1) - 1) := pow_succ_sub_one_72 (by omega)
      rw [h2pos, mul_assoc] at hcancel; omega
    · intro hrk_ne1
      dsimp only
      have hrk_odd : rk % 2 = 1 := by
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_succ_sub_one_72 (by omega)
        have hdm := (Nat.div_add_mod (3 ^ a j * t j) (2 ^ k)).symm
        change 3 ^ a j * t j = 2 ^ k * ((3 ^ a j * t j) / 2 ^ k) + rk at hdm
        have h2b_ev : 2 ^ (d j - 1) = 2 * 2 ^ (d j - 1 - 1) := pow_succ_sub_one_72 (by omega)
        rw [← hv2, h2b_ev, h2k, mul_assoc, mul_assoc] at hdm; omega
      have hrk_lt : rk < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hrk_ge3 : 3 ≤ rk := by omega
      rcases v2Aux72_spec k (rk - 1) (by omega) (by omega) with ⟨hb_lt, u, huo, hu_eq⟩
      set b := v2Aux72 k (rk - 1)
      have hb_ge1 : 1 ≤ b := by
        by_contra h0; have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hu_eq; omega
      -- Prove `d j - 1 = b` by matching odd parts mod `2^k`!
      have hdj_eq_b : d j - 1 = b := by
        set qk := (3 ^ a j * t j) / 2 ^ k
        have hdm : 3 ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (3 ^ a j * t j) (2 ^ k)).symm
        have h2k_split : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2_ev : 2 ^ (k - b) = 2 * 2 ^ (k - b - 1) := pow_succ_sub_one_72 (by omega)
        have hmul_eq : 2 ^ (d j - 1) * x nxt = 2 ^ b * (2 ^ (k - b) * qk + u) := by
          have h1 : rk = 2 ^ b * u + 1 := by omega
          rw [← hv2, h1, h2k_split] at hdm
          have : 2 ^ b * 2 ^ (k - b) * qk + (2 ^ b * u + 1) =
              2 ^ b * (2 ^ (k - b) * qk + u) + 1 := by ring
          omega
        have hodd_rhs : (2 ^ (k - b) * qk + u) % 2 = 1 := by
          rw [h2_ev, mul_assoc]; omega
        exact (unique_odd_part_72 hpar_n.2.1 hodd_rhs hmul_eq).1
      rw [hdj_eq_b] at hstep h3_iff hmod3_eq
      set rhs := rk + 2 ^ b - 1
      have hstep_mod_k : 2 ^ (b + a nxt) * t nxt = 2 ^ k * ((3 ^ a j * t j) / 2 ^ k) + rhs := by
        have hdm := (Nat.div_add_mod (3 ^ a j * t j) (2 ^ k)).symm
        change 3 ^ a j * t j = 2 ^ k * ((3 ^ a j * t j) / 2 ^ k) + rk at hdm
        have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        omega
      refine ⟨hdj_eq_b, hb_ge1, hb_lt, ?_, ?_⟩
      · intro hrhs0
        refine ⟨?_, h3_iff⟩
        rcases Nat.dvd_of_mod_eq_zero hrhs0 with ⟨w, hw⟩
        have h2k_dvd : 2 ^ k ∣ 2 ^ (b + a nxt) * t nxt :=
          ⟨(3 ^ a j * t j) / 2 ^ k + w, by rw [hstep_mod_k, hw]; ring⟩
        have htn_odd : t nxt % 2 = 1 := by
          have h := t_plus_odd_72 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
        by_contra hlt
        have h2k_s : 2 ^ k = 2 ^ (b + a nxt) * 2 ^ (k - (b + a nxt)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rcases h2k_dvd with ⟨v, hv⟩
        rw [h2k_s, mul_assoc] at hv
        have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (b + a nxt)) hv
        have h2pos : 2 ^ (k - (b + a nxt)) = 2 * 2 ^ (k - (b + a nxt) - 1) := pow_succ_sub_one_72 (by omega)
        rw [h2pos, mul_assoc] at hcancel; omega
      · intro hrhs_ne0
        have hrem_pos : 1 ≤ rhs % 2 ^ k := by omega
        have hrem_lt : rhs % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
        rcases v2Aux72_spec k (rhs % 2 ^ k) hrem_pos hrem_lt with ⟨he_lt, v, hvo, hv_eq⟩
        set e := v2Aux72 k (rhs % 2 ^ k)
        have hrhs_eq_u : rhs = 2 ^ b * (u + 1) := by
          have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
          have h2 : rk = 2 ^ b * u + 1 := by omega
          calc rhs = rk + 2 ^ b - 1 := rfl
            _ = (2 ^ b * u + 1) + 2 ^ b - 1 := by rw [h2]
            _ = 2 ^ b * (u + 1) := by rw [Nat.mul_add, mul_one]; omega
        -- `2 ^ (b + 1) ∣ rhs`, hence `b < e`!
        have hb1_dvd_rhs : 2 ^ (b + 1) ∣ rhs := by
          refine ⟨(u + 1) / 2, ?_⟩
          calc rhs = 2 ^ b * (u + 1) := hrhs_eq_u
            _ = 2 ^ b * (2 * ((u + 1) / 2)) := by congr 1; omega
            _ = 2 ^ (b + 1) * ((u + 1) / 2) := by rw [pow_succ]; ring
        have hb_lt_e : b < e := by
          by_contra hle
          have h2e_s : 2 ^ (b + 1) = 2 ^ e * 2 ^ (b + 1 - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have h2k_s : 2 ^ k = 2 ^ (b + 1) * 2 ^ (k - (b + 1)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          set qr := rhs / 2 ^ k
          have hdm_r : rhs = 2 ^ k * qr + rhs % 2 ^ k := (Nat.div_add_mod rhs (2 ^ k)).symm
          rcases hb1_dvd_rhs with ⟨w, hw⟩
          rw [hv_eq, hw, h2k_s] at hdm_r
          have h2b1_dvd_rem : 2 ^ (b + 1) ∣ 2 ^ e * v := by
            refine ⟨w - 2 ^ (k - (b + 1)) * qr, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            have : 2 ^ (b + 1) * (2 ^ (k - (b + 1)) * qr) = 2 ^ (b + 1) * 2 ^ (k - (b + 1)) * qr := by ring
            omega
          rcases h2b1_dvd_rem with ⟨z, hz⟩
          rw [h2e_s, mul_assoc] at hz
          have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ e) hz
          have h2pos : 2 ^ (b + 1 - e) = 2 * 2 ^ (b + 1 - e - 1) := pow_succ_sub_one_72 (by omega)
          rw [h2pos, mul_assoc] at hcancel; omega
        -- Write `2 ^ (b + a nxt) * t nxt = 2 ^ e * (2 ^ (k - e) * Q + v)` with `v` odd!
        have h2k_e : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2ke_ev : 2 ^ (k - e) = 2 * 2 ^ (k - e - 1) := pow_succ_sub_one_72 (by omega)
        have hdm_r := (Nat.div_add_mod rhs (2 ^ k)).symm
        set Q := (3 ^ a j * t j) / 2 ^ k + rhs / 2 ^ k
        have hfull_eq : 2 ^ (b + a nxt) * t nxt = 2 ^ e * (2 ^ (k - e) * Q + v) := by
          rw [hstep_mod_k]
          calc 2 ^ k * ((3 ^ a j * t j) / 2 ^ k) + rhs
              = 2 ^ k * ((3 ^ a j * t j) / 2 ^ k) + (2 ^ k * (rhs / 2 ^ k) + rhs % 2 ^ k) := by rw [← hdm_r]
            _ = 2 ^ k * Q + 2 ^ e * v := by rw [hv_eq]; ring
            _ = 2 ^ e * (2 ^ (k - e) * Q + v) := by rw [h2k_e]; ring
        have hodd_qv : (2 ^ (k - e) * Q + v) % 2 = 1 := by rw [h2ke_ev, mul_assoc]; omega
        have htn_odd : t nxt % 2 = 1 := by
          have h := t_plus_odd_72 hC hnxt; simpa [show 3 - 2 = 1 by decide, t] using h
        have huniq := unique_odd_part_72 htn_odd hodd_qv hfull_eq
        have hba_eq : b + a nxt = e := huniq.1
        have htn_eq : t nxt = 2 ^ (k - e) * Q + v := huniq.2
        have hdiv_rhs : rhs / 2 ^ e = 2 ^ (k - e) * (rhs / 2 ^ k) + v := by
          set qr := rhs / 2 ^ k
          have h1 : rhs = 2 ^ e * (2 ^ (k - e) * qr + v) := by
            calc rhs = 2 ^ k * qr + rhs % 2 ^ k := hdm_r
              _ = 2 ^ e * 2 ^ (k - e) * qr + 2 ^ e * v := by rw [hv_eq, h2k_e]
              _ = 2 ^ e * (2 ^ (k - e) * qr + v) := by ring
          rw [h1, Nat.mul_div_right _ (Nat.pow_pos (by omega))]
        refine ⟨hb_lt_e, he_lt, by omega, ?_, ?_⟩
        · rw [htn_eq, hdiv_rhs, Nat.mul_add_mod, Nat.mul_add_mod]
        · rw [← hba_eq]; exact hmod3_eq
  · -- Part (2c): Denominator-cleared exact ratio identity
    intro k hk
    rw [reachSum72_closed_form k hk]
    have hl : 2 ^ (k - 1) * (2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) * 2 ^ (2 * k - 1) =
        (2 ^ (k - 1) * 2 ^ (k - 2) * 2 ^ (2 * k - 1)) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)) := by ring
    rw [hl]
    congr 1
    rw [pow_two, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  · -- Part (2d): Exponential convergence to `100%` forbidden
    intro N hN
    rcases two_pow_gt_linear_quad_72 N hN with ⟨k, hk3, hlt⟩
    refine ⟨k, hk3, ?_⟩
    rw [reachSum72_closed_form k hk3]
    have hpow : (2 ^ (2 * k - 2)) ^ 2 = 2 ^ (2 * k - 3) * 2 ^ (2 * k - 1) := by
      rw [pow_two, ← pow_add, ← pow_add]; congr 1; omega
    have hl : N * (2 ^ (k - 1) * (2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2)))) =
        2 ^ (2 * k - 3) * (N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) := by
      have hp : 2 ^ (k - 1) * 2 ^ (k - 2) = 2 ^ (2 * k - 3) := by rw [← pow_add]; congr 1; omega
      calc N * (2 ^ (k - 1) * (2 ^ (k - 2) * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))))
          = (2 ^ (k - 1) * 2 ^ (k - 2)) * (N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) := by ring
        _ = 2 ^ (2 * k - 3) * (N * ((k + 1) * 2 ^ (k - 1) + (k - 1) * (k - 2))) := by rw [hp]
    rw [hl, hpow]
    exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega))
  · -- Part (3c): General ALL-odd-q denominator-cleared exact ratio identity
    intro o L k hk
    rw [reachSumGen72_closed_form o L k hk]
    have hp : 2 ^ (k - 2) * 2 ^ k = 2 ^ (k - 1) * 2 ^ (k - 1) := by
      rw [← pow_add, ← pow_add]; apply congrArg (2 ^ ·); omega
    calc o * L * (2 ^ (k - 2) * (2 * L * (o + k - 1) + (k - 1) * (k - 2))) * (2 ^ k * o * L)
        = (o * L) * (o * L) * (2 ^ (k - 2) * 2 ^ k) * (2 * L * (o + k - 1) + (k - 1) * (k - 2)) := by ring
      _ = (o * L) * (o * L) * (2 ^ (k - 1) * 2 ^ (k - 1)) * (2 * L * (o + k - 1) + (k - 1) * (k - 2)) := by rw [hp]
      _ = (o * 2 ^ (k - 1) * L) ^ 2 * (2 * L * (o + k - 1) + (k - 1) * (k - 2)) := by ring

/-! ## §2. Flagship Public Theorem 2 (`[NQ2B + NR2B]`): Exact `16`-State `r_8` (`43.75%`) & `64`-State `r_{16}` (`64.06%`) Lock Matrices -/

/-- **Flagship Theorem 2 (`[NQ2B + NR2B]`, Exact `16`-State `r_8` & `64`-State `r_{16}` Lock Transition Matrices)**:
For EVERY `m ≥ 1`, EVERY `3x + 1` circuit `HetWaveCircuitPlus72 3 1 m x a d` (`2 ≤ d j`), and EVERY `j < m`:
1. **Exact `16`-State `4`-Way `r_8 := (3 ^ a j * t j) % 8` Lock** (`144/256` allowed, **`112/256 = 7/16 = 43.75%` forbidden**!):
   - `r_8 = 3`: `d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_8 = 5`: `d j = 3 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3`;
   - `r_8 = 7`: `d j = 2 ∧ 2 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_8 = 1`: `4 ≤ d j ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)`.
2. **Exact `64`-State `8`-Way `r_{16} := (3 ^ a j * t j) % 16` Lock** (`1,472/4,096` allowed, **`2,624/4,096 = 41/64 = 64.0625%` forbidden**!):
   - `r_{16} = 3`:  `d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ t nxt % 4 = 1 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_{16} = 11`: `d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ t nxt % 4 = 3 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_{16} = 5`:  `d j = 3 ∧ a nxt = 1 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3`;
   - `r_{16} = 7`:  `d j = 2 ∧ a nxt = 2 ∧ t nxt % 3 = 2 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_{16} = 9`:  `d j = 4 ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) ∣ 7`;
   - `r_{16} = 13`: `d j = 3 ∧ 2 ≤ a nxt ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3`;
   - `r_{16} = 15`: `d j = 2 ∧ 3 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_{16} = 1`:  `5 ≤ d j`.
3. **Exact Forbidden-Edge Counts Across `k = 3, 4, 5, 6, 8, 10`** (`7/16`, `41/64`, `101/128`, `451/512`, `15787/16384`, `259819/262144`)! -/
theorem universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices :
    -- (1) Exact 16-State r_8 = (3^a t) % 8 Lock
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let r8 := (3 ^ a j * t j) % 8
        ((r8 = 3 → d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r8 = 5 → d j = 3 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
         (r8 = 7 → d j = 2 ∧ 2 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r8 = 1 → 4 ≤ d j ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)))) ∧
    -- (2) Exact 64-State r_16 = (3^a t) % 16 Lock
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let r16 := (3 ^ a j * t j) % 16
        ((r16 = 3 → d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ t nxt % 4 = 1 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r16 = 11 → d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 1 ∧ t nxt % 4 = 3 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r16 = 5 → d j = 3 ∧ a nxt = 1 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
         (r16 = 7 → d j = 2 ∧ a nxt = 2 ∧ t nxt % 3 = 2 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r16 = 9 → d j = 4 ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) ∣ 7) ∧
         (r16 = 13 → d j = 3 ∧ 2 ≤ a nxt ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
         (r16 = 15 → d j = 2 ∧ 3 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
         (r16 = 1 → 5 ≤ d j))) ∧
    -- (3) Exact Total Edge Counts & Forbidden Numerators Across k = 3, 4, 5, 6, 8, 10!
    (2 ^ 2 * reachSum72 3 = 144 ∧ 256 - 2 ^ 2 * reachSum72 3 = 112 ∧
     2 ^ 3 * reachSum72 4 = 1472 ∧ 4096 - 2 ^ 3 * reachSum72 4 = 2624 ∧
     2 ^ 4 * reachSum72 5 = 13824 ∧ 65536 - 2 ^ 4 * reachSum72 5 = 51712 ∧
     2 ^ 5 * reachSum72 6 = 124928 ∧ 1048576 - 2 ^ 5 * reachSum72 6 = 923648) := by
  have hgcd_step : ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      ∀ j < m, Nat.gcd (t j) (t ((j + 1) % m)) ∣ (2 ^ (d j - 1) - 1) := by
    intro m hm x a d hC hd2 t j hj
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 := reduced_step_plus_72 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ ((d j - 1) + a nxt) * t nxt = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * (x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    set g := Nat.gcd (t j) (t nxt)
    rcases Nat.gcd_dvd_left (t j) (t nxt) with ⟨wj, hwj⟩
    rcases Nat.gcd_dvd_right (t j) (t nxt) with ⟨wn, hwn⟩
    refine ⟨2 ^ ((d j - 1) + a nxt) * wn - 3 ^ a j * wj, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hl : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
    have hr : g * (3 ^ a j * wj) = 3 ^ a j * t j := by rw [hwj]; ring
    omega
  refine ⟨?_, ?_, by decide⟩
  · -- Part (1): Exact 16-state r_8 lock (direct instantiation of Theorem 1 at k = 3!)
    intro m hm x a d hC hd2 t j hj nxt r8
    have hlock := universal_three_x_plus_one_all_k_two_adic_wave_lock_and_exponential_forbidden_scaling.1
      3 m (by omega) hm x a d hC hd2 j hj
    dsimp only at hlock
    have hdj2 := hd2 j hj
    have hgd := hgcd_step m hm x a d hC hd2 j hj
    change Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) at hgd
    have hr8_eq : (3 ^ a j * t j) % 2 ^ 3 = r8 := rfl
    rw [hr8_eq] at hlock
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h3
      have hne := hlock.2.2 (by omega)
      rw [h3] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have ha1 : a nxt = 1 := (hne.2.2.2.2 (by decide)).2.2.1
      have hm3 : (t nxt * 2 ^ 2) % 3 = 1 := (hne.2.2.2.2 (by decide)).2.2.2.2
      rw [hb1] at hgd
      exact ⟨by omega, ha1, by omega, Nat.eq_one_of_dvd_one hgd⟩
    · intro h5
      have hne := hlock.2.2 (by omega)
      rw [h5] at hne
      have hb2 : d j - 1 = 2 := hne.1
      have h3t := (hne.2.2.2.1 (by decide)).2.mpr (by decide)
      rw [hb2] at hgd
      exact ⟨by omega, h3t, hgd⟩
    · intro h7
      have hne := hlock.2.2 (by omega)
      rw [h7] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have h2a : 2 ≤ a nxt := (hne.2.2.2.1 (by decide)).1
      have h3nt : t nxt % 3 ≠ 0 := fun h0 => by
        have := (hne.2.2.2.1 (by decide)).2.mp h0; omega
      rw [hb1] at hgd
      exact ⟨by omega, h2a, h3nt, Nat.eq_one_of_dvd_one hgd⟩
    · intro h1
      have hres := hlock.2.1 h1
      exact ⟨by omega, hres.2⟩
  · -- Part (2): Exact 64-state r_16 lock (direct instantiation of Theorem 1 at k = 4!)
    intro m hm x a d hC hd2 t j hj nxt r16
    have hlock := universal_three_x_plus_one_all_k_two_adic_wave_lock_and_exponential_forbidden_scaling.1
      4 m (by omega) hm x a d hC hd2 j hj
    dsimp only at hlock
    have hdj2 := hd2 j hj
    have hgd := hgcd_step m hm x a d hC hd2 j hj
    change Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) at hgd
    have hr16_eq : (3 ^ a j * t j) % 2 ^ 4 = r16 := rfl
    rw [hr16_eq] at hlock
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h3
      have hne := hlock.2.2 (by omega); rw [h3] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have hm3 : (t nxt * 4) % 3 = 1 := hsub.2.2.2.2
      rw [hb1] at hgd
      exact ⟨by omega, hsub.2.2.1, by omega, hsub.2.2.2.1, Nat.eq_one_of_dvd_one hgd⟩
    · intro h11
      have hne := hlock.2.2 (by omega); rw [h11] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have hm3 : (t nxt * 4) % 3 = 1 := hsub.2.2.2.2
      rw [hb1] at hgd
      exact ⟨by omega, hsub.2.2.1, by omega, hsub.2.2.2.1, Nat.eq_one_of_dvd_one hgd⟩
    · intro h5
      have hne := hlock.2.2 (by omega); rw [h5] at hne
      have hb2 : d j - 1 = 2 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have hm3 : (t nxt * 8) % 3 = 0 := hsub.2.2.2.2
      rw [hb2] at hgd
      exact ⟨by omega, hsub.2.2.1, by omega, hgd⟩
    · intro h7
      have hne := hlock.2.2 (by omega); rw [h7] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have hm3 : (t nxt * 8) % 3 = 1 := hsub.2.2.2.2
      rw [hb1] at hgd
      exact ⟨by omega, hsub.2.2.1, by omega, Nat.eq_one_of_dvd_one hgd⟩
    · intro h9
      have hne := hlock.2.2 (by omega); rw [h9] at hne
      have hb3 : d j - 1 = 3 := hne.1
      have h3nt : t nxt % 3 ≠ 0 := fun h0 => by
        have := (hne.2.2.2.1 (by decide)).2.mp h0; omega
      rw [hb3] at hgd
      exact ⟨by omega, h3nt, hgd⟩
    · intro h13
      have hne := hlock.2.2 (by omega); rw [h13] at hne
      have hb2 : d j - 1 = 2 := hne.1
      have hsub := hne.2.2.2.1 (by decide)
      have h2a : 2 ≤ a nxt := hsub.1
      rw [hb2] at hgd
      exact ⟨by omega, h2a, hsub.2.mpr (by decide), hgd⟩
    · intro h15
      have hne := hlock.2.2 (by omega); rw [h15] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have hsub := hne.2.2.2.1 (by decide)
      have h3a : 3 ≤ a nxt := hsub.1
      have h3nt : t nxt % 3 ≠ 0 := fun h0 => by have := hsub.2.mp h0; omega
      rw [hb1] at hgd
      exact ⟨by omega, h3a, h3nt, Nat.eq_one_of_dvd_one hgd⟩
    · intro h1
      have := (hlock.2.1 h1).1; omega

/-! ## §3. Private Circuit Sum/Product Helpers + Flagship Public Theorem 3 (`[NR2B + NS2B]`) -/

private theorem sumNat72_add (m : ℕ) (f g : ℕ → ℕ) :
    sumNat72 m (fun j => f j + g j) = sumNat72 m f + sumNat72 m g := by
  induction m with
  | zero => rfl
  | succ k ih => unfold sumNat72; rw [ih]; ring

private theorem sumNat72_le_sumNat72 (m : ℕ) {f g : ℕ → ℕ} (h : ∀ j < m, f j ≤ g j) :
    sumNat72 m f ≤ sumNat72 m g := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold sumNat72
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem sumNat72_congr (m : ℕ) {f g : ℕ → ℕ} (h : ∀ j < m, f j = g j) :
    sumNat72 m f = sumNat72 m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumNat72
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumNat72_mul_left (c m : ℕ) (f : ℕ → ℕ) :
    sumNat72 m (fun j => c * f j) = c * sumNat72 m f := by
  induction m with
  | zero => simp [sumNat72]
  | succ k ih => unfold sumNat72; rw [ih]; ring

private theorem sumNat72_const (m c : ℕ) : sumNat72 m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumNat72]
  | succ k ih => unfold sumNat72; rw [ih]; ring

/-- Cyclic shift invariance of `sumNat72 m` and `prodNat72 m` (`(j + 1) % m`). -/
private theorem sumNat72_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat72 m (fun j => f ((j + 1) % m)) = sumNat72 m f := by
  have hprefix : ∀ k, k < m → sumNat72 k (fun j => f ((j + 1) % m)) + f 0 = sumNat72 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [sumNat72]
    | succ r ih =>
      intro hr
      change (sumNat72 r (fun j => f ((j + 1) % m)) + f ((r + 1) % m)) + f 0 = sumNat72 (r + 1) f + f (r + 1)
      have hmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt hr
      rw [hmod]
      have hprev := ih (by omega)
      omega
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : sumNat72 m (fun j => f ((j + 1) % m)) =
      sumNat72 (m - 1) (fun j => f ((j + 1) % m)) + f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat72_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    prodNat72 m (fun j => f ((j + 1) % m)) = prodNat72 m f := by
  have hprefix : ∀ k, k < m → prodNat72 k (fun j => f ((j + 1) % m)) * f 0 = prodNat72 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [prodNat72]
    | succ r ih =>
      intro hr
      change (prodNat72 r (fun j => f ((j + 1) % m)) * f ((r + 1) % m)) * f 0 = prodNat72 (r + 1) f * f (r + 1)
      have hmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt hr
      rw [hmod]
      have hprev := ih (by omega)
      calc prodNat72 r (fun j => f ((j + 1) % m)) * f (r + 1) * f 0
          = (prodNat72 r (fun j => f ((j + 1) % m)) * f 0) * f (r + 1) := by ring
        _ = prodNat72 (r + 1) f * f (r + 1) := by rw [hprev]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : prodNat72 m (fun j => f ((j + 1) % m)) =
      prodNat72 (m - 1) (fun j => f ((j + 1) % m)) * f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat72_pos (m : ℕ) {f : ℕ → ℕ} (h : ∀ j < m, 1 ≤ f j) :
    1 ≤ prodNat72 m f := by
  induction m with
  | zero => simp [prodNat72]
  | succ k ih =>
    unfold prodNat72
    exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem prodNat72_pow (b m : ℕ) (f : ℕ → ℕ) :
    prodNat72 m (fun j => b ^ f j) = b ^ (sumNat72 m f) := by
  induction m with
  | zero => simp [prodNat72, sumNat72]
  | succ k ih => unfold prodNat72 sumNat72; rw [ih, pow_add]

private theorem prodNat72_mul (m : ℕ) (f g : ℕ → ℕ) :
    prodNat72 m (fun j => f j * g j) = prodNat72 m f * prodNat72 m g := by
  induction m with
  | zero => simp [prodNat72]
  | succ k ih => unfold prodNat72; rw [ih]; ring

private theorem prodNat72_lt_prodNat72 {m : ℕ} (hm : 1 ≤ m) {f g : ℕ → ℕ}
    (hf : ∀ j < m, 1 ≤ f j) (hlt : ∀ j < m, f j < g j) :
    prodNat72 m f < prodNat72 m g := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [prodNat72]; exact hlt 0 (by omega)
    · unfold prodNat72
      have h1 := ih (by omega) (fun j hj => hf j (by omega)) (fun j hj => hlt j (by omega))
      have h2 := hlt k (by omega)
      have hp1 : 1 ≤ prodNat72 k f := prodNat72_pos k (fun j hj => hf j (by omega))
      have hp2 : 1 ≤ f k := hf k (by omega)
      calc prodNat72 k f * f k < prodNat72 k g * f k := Nat.mul_lt_mul_of_pos_right h1 hp2
        _ < prodNat72 k g * g k := Nat.mul_lt_mul_of_pos_left h2 (by omega)

/-- Universal `3x + 1` circuit exponent inequality: `3 ^ (∑ a_j) < 2 ^ (∑ (d_j - 1) + ∑ a_j)`! -/
private theorem circuit_three_pow_lt_two_pow_72 {m : ℕ} (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus72 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    3 ^ (sumNat72 m a) < 2 ^ (sumNat72 m (fun j => d j - 1) + sumNat72 m a) := by
  set t := fun j => (x j + 1) / 2 ^ a j
  have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
    have hodd := t_plus_odd_72 hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hodd
    change t j % 2 = 1 at hodd; omega
  have hstep_lt : ∀ j < m, 3 ^ a j * t j < 2 ^ ((d j - 1) + a ((j + 1) % m)) * t ((j + 1) % m) := fun j hj => by
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 := reduced_step_plus_72 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
    have h1 : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      calc 2 ^ ((d j - 1) + a nxt) * t nxt = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * (x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * x nxt + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = 3 ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    omega
  have hprod_lt := prodNat72_lt_prodNat72 hm
    (fun j hj => Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)) hstep_lt
  rw [prodNat72_mul, prodNat72_mul, prodNat72_pow, prodNat72_pow, prodNat72_shift hm t] at hprod_lt
  rw [sumNat72_add, sumNat72_shift hm a] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Exact `3 ^ 12 > 2 ^ 19` linear exponent bound: `7 * ∑ a_j < 12 * ∑ (d_j - 1)`! -/
private theorem circuit_seven_K_lt_twelve_B_72 {m : ℕ} (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus72 3 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    7 * sumNat72 m a < 12 * sumNat72 m (fun j => d j - 1) := by
  have hlt := circuit_three_pow_lt_two_pow_72 hm hC hd2
  set K := sumNat72 m a
  set B := sumNat72 m (fun j => d j - 1)
  have h3_12 : 2 ^ 19 < 3 ^ 12 := by decide
  have hpow_le : (2 ^ 19) ^ K ≤ (3 ^ 12) ^ K := Nat.pow_le_pow_left (by omega) K
  have hpow_lt : (3 ^ K) ^ 12 < (2 ^ (B + K)) ^ 12 := by
    have hpos : 1 ≤ 12 := by omega
    -- Strict monotonicity of `n ↦ n ^ 12`:
    have hmono : ∀ (u v k : ℕ), 1 ≤ k → u < v → u ^ k < v ^ k := by
      intro u v k hk huv
      induction k with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; rw [pow_one, pow_one]; exact huv
        · have h1 := ih (by omega)
          rw [pow_succ, pow_succ]
          calc u ^ r * u ≤ u ^ r * v := Nat.mul_le_mul_left _ (by omega)
            _ < v ^ r * v := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    exact hmono _ _ 12 hpos hlt
  have hrew1 : (3 ^ 12) ^ K = (3 ^ K) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hrew2 : (2 ^ 19) ^ K = 2 ^ (19 * K) := by rw [← pow_mul]
  have hrew3 : (2 ^ (B + K)) ^ 12 = 2 ^ (12 * (B + K)) := by rw [← pow_mul, mul_comm]
  rw [hrew1] at hpow_le
  have h2lt : 2 ^ (19 * K) < 2 ^ (12 * (B + K)) := by rw [← hrew2, ← hrew3]; exact lt_of_le_of_lt hpow_le hpow_lt
  by_contra hge
  have hle : 2 ^ (12 * (B + K)) ≤ 2 ^ (19 * K) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem exists_max_lt_72 (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j0 < m, ∀ j < m, f j ≤ f j0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by omega, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact le_refl _
    · rcases ih (by omega) with ⟨j0, hj0, hmax⟩
      by_cases hle : f k ≤ f j0
      · exact ⟨j0, by omega, fun j hj => if hjk : j = k then by rw [hjk]; exact hle else hmax j (by omega)⟩
      · exact ⟨k, by omega, fun j hj => if hjk : j = k then by rw [hjk] else Nat.le_trans (hmax j (by omega)) (by omega)⟩

/-! ### Flagship Public Theorem 3 (`[NR2B + NS2B]`): Zero-Cap ALL-`m` `{r_8}` & `{r_{16}}` Cycle Kills and `{r_8 ∈ {3, 5, 7}}` Budget -/

/-- **Flagship Theorem 3 (`[NR2B + NS2B]`, Universal Zero-Cap ALL-`m` `{r_8}` & `{r_{16}}` Cycle Kills & `{r_8 ∈ {3, 5, 7}}` Budget)**:
For EVERY `m ≥ 1` and EVERY `3x + 1` circuit `HetWaveCircuitPlus72 3 1 m x a d` (`2 ≤ d j`):
1. **Pure `{r_8 = 7}` is 100% EMPTY** (`False`);
2. **Pure `{r_8 = 3}` is UNIQUELY `{1}`** (`∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1`);
3. **Pure `{r_{16} = 5}` is 100% EMPTY** (`False`);
4. **Pure `{r_{16} = 15}` is 100% EMPTY** (`False`);
5. **Universal `{r_8 ∈ {3, 5, 7}}` (`b_j ≤ 2` everywhere!) Zero-Cap Wave-Class Budget**:
   With `n_r := countNat72 m (fun j => (3 ^ a j * t j) % 8 == r)`, whenever every `j < m` has
   `(3 ^ a j * t j) % 8 ∈ {3, 5, 7}`:
   - **`5 * n_3 + 17 * n_5 > 2 * n_7`**;
   - On `{r_8 ∈ {3, 7}}` (`b_j = 1` everywhere): **`7 * n_3 > 2 * m`** (`n_3 > 28.57%`)!
   - On `{r_8 ∈ {5, 7}}`: **`19 * n_5 > 2 * m`** (`n_5 > 10.53%`)! -/
theorem universal_three_x_plus_one_zero_cap_all_m_r8_r16_cycle_kills_and_b_le_two_budget :
    ∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      -- (1) Pure {r_8 = 7} EMPTY
      ((∀ j < m, (3 ^ a j * t j) % 8 = 7) → False) ∧
      -- (2) Pure {r_8 = 3} UNIQUELY {1}
      ((∀ j < m, (3 ^ a j * t j) % 8 = 3) → ∀ j < m, a j = 1 ∧ d j = 2 ∧ x j = 1) ∧
      -- (3) Pure {r_16 = 5} EMPTY
      ((∀ j < m, (3 ^ a j * t j) % 16 = 5) → False) ∧
      -- (4) Pure {r_16 = 15} EMPTY
      ((∀ j < m, (3 ^ a j * t j) % 16 = 15) → False) ∧
      -- (5) Universal {r_8 in {3, 5, 7}} (b_j <= 2) Zero-Cap Budget: 5*n_3 + 17*n_5 > 2*n_7!
      ((∀ j < m, (3 ^ a j * t j) % 8 = 3 ∨ (3 ^ a j * t j) % 8 = 5 ∨ (3 ^ a j * t j) % 8 = 7) →
        let n3 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 3)
        let n5 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 5)
        let n7 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 7)
        n3 + n5 + n7 = m ∧
        2 * n7 < 5 * n3 + 17 * n5 ∧
        (n5 = 0 → 2 * m < 7 * n3) ∧
        (n3 = 0 → 2 * m < 19 * n5)) := by
  intro m hm x a d hC hd2 t
  have hr8_lock := universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices.1
    m hm x a d hC hd2
  have hr16_lock := universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices.2.1
    m hm x a d hC hd2
  have hbudget : (∀ j < m, (3 ^ a j * t j) % 8 = 3 ∨ (3 ^ a j * t j) % 8 = 5 ∨ (3 ^ a j * t j) % 8 = 7) →
      let n3 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 3)
      let n5 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 5)
      let n7 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 7)
      n3 + n5 + n7 = m ∧
      2 * n7 < 5 * n3 + 17 * n5 ∧
      (n5 = 0 → 2 * m < 7 * n3) ∧
      (n3 = 0 → 2 * m < 19 * n5) := by
    intro hall n3 n5 n7
    have hsum_m : n3 + n5 + n7 = m := by
      unfold n3 n5 n7 countNat72
      rw [← sumNat72_add, ← sumNat72_add]
      have h1 : sumNat72 m (fun j => (if ((3 ^ a j * t j) % 8 == 3) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 8 == 5) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 8 == 7) = true then 1 else 0)) = sumNat72 m (fun _ => 1) := by
        apply sumNat72_congr
        intro j hj
        rcases hall j hj with h | h | h <;> simp [h]
      rw [h1, sumNat72_const, mul_one]
    have hB_eq : sumNat72 m (fun j => d j - 1) = n3 + 2 * n5 + n7 := by
      unfold n3 n5 n7 countNat72
      rw [← sumNat72_mul_left, ← sumNat72_add, ← sumNat72_add]
      apply sumNat72_congr
      intro j hj
      have hl := hr8_lock j hj
      dsimp only at hl
      rcases hall j hj with h3 | h5 | h7
      · have := (hl.1 h3).1; simp [h3]; omega
      · have := (hl.2.1 h5).1; simp [h5]; omega
      · have := (hl.2.2.1 h7).1; simp [h7]; omega
    have hK_ge : n3 + n5 + 2 * n7 ≤ sumNat72 m a := by
      rw [← sumNat72_shift hm a]
      unfold n3 n5 n7 countNat72
      rw [← sumNat72_mul_left, ← sumNat72_add, ← sumNat72_add]
      apply sumNat72_le_sumNat72
      intro j hj
      have hl := hr8_lock j hj
      dsimp only at hl
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have ha1 := (hC.1 _ hnxt).2.2.1
      rcases hall j hj with h3 | h5 | h7
      · simp [h3]; omega
      · simp [h5]; omega
      · have := (hl.2.2.1 h7).2.1; simp [h7]; omega
    have hineq := circuit_seven_K_lt_twelve_B_72 hm hC hd2
    refine ⟨hsum_m, by omega, fun h5 => by omega, fun h3 => by omega⟩
  refine ⟨?_, ?_, ?_, ?_, hbudget⟩
  · -- (1) Pure {r_8 = 7} EMPTY
    intro hall7
    have hb := hbudget (fun j hj => Or.inr (Or.inr (hall7 j hj)))
    have hn3 : countNat72 m (fun j => (3 ^ a j * t j) % 8 == 3) = 0 := by
      unfold countNat72
      rw [sumNat72_congr m (g := fun _ => 0) (fun j hj => by simp [hall7 j hj]), sumNat72_const, mul_zero]
    have hn5 : countNat72 m (fun j => (3 ^ a j * t j) % 8 == 5) = 0 := by
      unfold countNat72
      rw [sumNat72_congr m (g := fun _ => 0) (fun j hj => by simp [hall7 j hj]), sumNat72_const, mul_zero]
    dsimp only at hb; omega
  · -- (2) Pure {r_8 = 3} UNIQUELY {1}
    intro hall3
    have hstep4 : ∀ j < m, d j = 2 ∧ a ((j + 1) % m) = 1 ∧ 4 * t ((j + 1) % m) = 3 * t j + 1 := by
      intro j hj
      have hl := (hr8_lock j hj).1 (hall3 j hj)
      dsimp only at hl
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hpred : ∃ i < m, (i + 1) % m = j := by
        by_cases hj0 : j = 0
        · refine ⟨m - 1, by omega, ?_⟩; rw [hj0, Nat.sub_add_cancel hm, Nat.mod_self]
        · refine ⟨j - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
      rcases hpred with ⟨i, hi, hij⟩
      have haj1 : a j = 1 := by
        have := ((hr8_lock i hi).1 (hall3 i hi)).2.1
        rw [hij] at this; exact this
      have hv2 := reduced_step_plus_72 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
      have hdiv_n := hC.2.2.1 nxt hnxt
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      rw [hl.1, haj1] at hv2
      rw [hl.2.1] at hmul_n
      refine ⟨hl.1, hl.2.1, ?_⟩
      omega
    rcases exists_max_lt_72 t hm with ⟨j0, hj0, hmax⟩
    have hpred0 : ∃ i0 < m, (i0 + 1) % m = j0 := by
      by_cases hj00 : j0 = 0
      · refine ⟨m - 1, by omega, ?_⟩; rw [hj00, Nat.sub_add_cancel hm, Nat.mod_self]
      · refine ⟨j0 - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj0]
    rcases hpred0 with ⟨i0, hi0, hi0j0⟩
    have heq0 := (hstep4 i0 hi0).2.2
    rw [hi0j0] at heq0
    have hle0 := hmax i0 hi0
    have htmax_le1 : t j0 ≤ 1 := by omega
    intro j hj
    have hpred : ∃ i < m, (i + 1) % m = j := by
      by_cases hj0' : j = 0
      · refine ⟨m - 1, by omega, ?_⟩; rw [hj0', Nat.sub_add_cancel hm, Nat.mod_self]
      · refine ⟨j - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
    rcases hpred with ⟨i, hi, hij⟩
    have haj1 : a j = 1 := by have := (hstep4 i hi).2.1; rw [hij] at this; exact this
    have hdj2 : d j = 2 := (hstep4 j hj).1
    have htj_odd : t j % 2 = 1 := by
      have h := t_plus_odd_72 hC hj; simpa [show 3 - 2 = 1 by decide, t] using h
    have htj1 : t j = 1 := by have := hmax j hj; omega
    have hdiv := hC.2.2.1 j hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv
    have hmul : 2 ^ a j * t j = x j + 1 := Nat.mul_div_cancel' hdiv
    rw [haj1, htj1] at hmul
    exact ⟨haj1, hdj2, by omega⟩
  · -- (3) Pure {r_16 = 5} EMPTY (`8 * t nxt = 3 * t j + 3` ==> `5 * t_max ≤ 3`, impossible!)
    intro hall5
    have hstep8 : ∀ j < m, 8 * t ((j + 1) % m) = 3 * t j + 3 := by
      intro j hj
      have hl := (hr16_lock j hj).2.2.1 (hall5 j hj)
      dsimp only at hl
      set nxt := (j + 1) % m
      have hnxt : nxt < m := Nat.mod_lt _ (by omega)
      have hpred : ∃ i < m, (i + 1) % m = j := by
        by_cases hj0 : j = 0
        · refine ⟨m - 1, by omega, ?_⟩; rw [hj0, Nat.sub_add_cancel hm, Nat.mod_self]
        · refine ⟨j - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
      rcases hpred with ⟨i, hi, hij⟩
      have haj1 : a j = 1 := by
        have := ((hr16_lock i hi).2.2.1 (hall5 i hi)).2.1
        rw [hij] at this; exact this
      have hv2 := reduced_step_plus_72 (by omega) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
      change 2 ^ (d j - 1) * x nxt + 1 = 3 ^ a j * t j at hv2
      have hdiv_n := hC.2.2.1 nxt hnxt
      simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
      have hmul_n : 2 ^ a nxt * t nxt = x nxt + 1 := Nat.mul_div_cancel' hdiv_n
      rw [hl.1, haj1] at hv2
      rw [hl.2.1] at hmul_n
      omega
    rcases exists_max_lt_72 t hm with ⟨j0, hj0, hmax⟩
    have hpred0 : ∃ i0 < m, (i0 + 1) % m = j0 := by
      by_cases hj00 : j0 = 0
      · refine ⟨m - 1, by omega, ?_⟩; rw [hj00, Nat.sub_add_cancel hm, Nat.mod_self]
      · refine ⟨j0 - 1, by omega, ?_⟩; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj0]
    rcases hpred0 with ⟨i0, hi0, hi0j0⟩
    have heq0 := hstep8 i0 hi0
    rw [hi0j0] at heq0
    have hle0 := hmax i0 hi0
    have ht_odd : t j0 % 2 = 1 := by
      have h := t_plus_odd_72 hC hj0; simpa [show 3 - 2 = 1 by decide, t] using h
    omega
  · -- (4) Pure {r_16 = 15} EMPTY (`r_16 = 15 ⇒ r_8 = 7`, killed by (1)!)
    intro hall15
    have hall7 : ∀ j < m, (3 ^ a j * t j) % 8 = 7 := fun j hj => by have := hall15 j hj; omega
    have hb := hbudget (fun j hj => Or.inr (Or.inr (hall7 j hj)))
    have hn3 : countNat72 m (fun j => (3 ^ a j * t j) % 8 == 3) = 0 := by
      unfold countNat72
      rw [sumNat72_congr m (g := fun _ => 0) (fun j hj => by simp [hall7 j hj]), sumNat72_const, mul_zero]
    have hn5 : countNat72 m (fun j => (3 ^ a j * t j) % 8 == 5) = 0 := by
      unfold countNat72
      rw [sumNat72_congr m (g := fun _ => 0) (fun j hj => by simp [hall7 j hj]), sumNat72_const, mul_zero]
    dsimp only at hb; omega

/-! ## §4. Public Local Mod-`24`/`72`/`216` Rigidity Verifier + Flagship Public Theorem 4 (`[NP2B + NR2B + NS2B]`) -/

/-- Binary modular exponentiation (`fuel = 6` handles all exponents `< 64` at depth `≤ 6`). -/
def powModBin72 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, n, a, m =>
    if n == 0 then 1 % m
    else
      let half := powModBin72 f (n / 2) a m
      let sq := (half * half) % m
      if n % 2 == 1 then (sq * a) % m else sq

/-- Exact local `1`-wave solvability test modulo `8 * M3` (`M3 = 3^k`, `ord3 = ord_{M3}(2)`). -/
def hasLocalSol3k72 (M3 ord3 t_res : ℕ) : Bool :=
  let rec loopA : ℕ → ℕ → Bool
    | 0, _ => false
    | rem + 1, A =>
      if (powModBin72 6 A 3 8 * t_res) % 8 != 1 then loopA rem (A + 1)
      else
        let t3A := powModBin72 6 A 3 M3
        let rec loopB : ℕ → ℕ → Bool
          | 0, _ => false
          | rb + 1, b =>
            let lhs := (t_res * (powModBin72 6 (b + A) 2 M3 + M3 - t3A)) % M3
            let rhs := (powModBin72 6 b 2 M3 + M3 - 1) % M3
            if lhs == rhs then true else loopB rb (b + 1)
        if loopB ord3 3 then true else loopA rem (A + 1)
  loopA (ord3 + 2) 1

/-- Exact local `1`-wave surviving odd-residue count modulo `8 * M3` (4-way unrolled for low depth `≤ M3`). -/
def countLocalSurv3k72 (M3 ord3 : ℕ) : ℕ :=
  let rec loop : ℕ → ℕ → ℕ
    | 0, _ => 0
    | rem + 1, i =>
      (if hasLocalSol3k72 M3 ord3 (2 * i + 1) then 1 else 0) +
      (if hasLocalSol3k72 M3 ord3 (2 * (i + M3) + 1) then 1 else 0) +
      (if hasLocalSol3k72 M3 ord3 (2 * (i + 2 * M3) + 1) then 1 else 0) +
      (if hasLocalSol3k72 M3 ord3 (2 * (i + 3 * M3) + 1) then 1 else 0) +
      loop rem (i + 1)
  loop M3 0

/-- Exact `2`-adic coupled local `1`-wave solvability test modulo `3 * M2` (`M2 = 2^j`, `j = 3..6`). -/
def hasLocalSol2j72 (M2 perA t_res : ℕ) : Bool :=
  let rec loopA : ℕ → ℕ → Bool
    | 0, _ => false
    | rem + 1, A =>
      let v := (powModBin72 6 A 3 M2 * t_res + M2 - 1) % M2
      let ok :=
        if v == 0 then (t_res * powModBin72 6 A 2 3) % 3 != 1
        else
          let b := v2Aux72 8 v
          Nat.ble 3 b && ((t_res * powModBin72 6 (b + A) 2 3) % 3 == (powModBin72 6 b 2 3 + 3 - 1) % 3)
      if ok then true else loopA rem (A + 1)
  loopA perA 1

/-- Exact `2`-adic coupled local `1`-wave surviving odd-residue count modulo `3 * M2` (3-way unrolled). -/
def countLocalSurv2j72 (M2 perA : ℕ) : ℕ :=
  let half := M2 / 2
  let rec loop : ℕ → ℕ → ℕ
    | 0, _ => 0
    | rem + 1, i =>
      (if hasLocalSol2j72 M2 perA (2 * i + 1) then 1 else 0) +
      (if hasLocalSol2j72 M2 perA (2 * (i + half) + 1) then 1 else 0) +
      (if hasLocalSol2j72 M2 perA (2 * (i + M2) + 1) then 1 else 0) +
      loop rem (i + 1)
  loop half 0

private theorem np2b_local_one_third_rigidity_cert_72 :
    (countLocalSurv3k72 3 2 = 4 ∧ 4 * 3 = 12) ∧
    (countLocalSurv3k72 9 6 = 12 ∧ 12 * 3 = 36) ∧
    (countLocalSurv3k72 27 18 = 36 ∧ 36 * 3 = 108) ∧
    (countLocalSurv2j72 8 2 = 4 ∧
     countLocalSurv2j72 16 4 = 8 ∧
     countLocalSurv2j72 32 8 = 16 ∧
     countLocalSurv2j72 64 16 = 32) := by
  decide

/-! ### Flagship Public Theorem 4 (`[NP2B + NR2B + NS2B]`): Refined `r_{16}` Zero-Cap ALL-`m` Budget & Exact `1/3` Local Rigidity Ceiling -/

/-- **Flagship Theorem 4 (`[NP2B + NR2B + NS2B]`, Refined `r_{16}` Zero-Cap ALL-`m` Budget & Exact `1/3` Local Rigidity Ceiling)**:
1. **Refined `r_{16}` Zero-Cap ALL-`m` Circuit Budget (`∀ m ≥ 1`, `b_j ≤ 2` everywhere!)**:
   Splitting `r_8 ∈ {3, 5, 7}` into `r_{16} ∈ {3, 11}, {5}, {13}, {7}, {15}` sharpens Theorem 3's budget to:
   **`5 * n_{3,11} + 17 * n_5 + 10 * n_{13} > 2 * n_7 + 9 * n_{15}`**,
   immediately forcing:
   - On `{r_{16} ∈ {3, 11, 15}}` (`n_5 = n_{13} = n_7 = 0`): **`14 * n_{3,11} > 9 * m`** (`> 64.28%`!)!
   - On `{r_{16} ∈ {5, 13, 15}}` (`n_{3,11} = n_7 = 0`): **`9 * n_{15} < 17 * n_5 + 10 * n_{13}`**!
2. **Exact `[NP2B]` `1/3` Local Finite-Modulus Rigidity Ceiling**:
   The local `1`-wave surviving odd-residue count is IDENTICALLY `1/3` across `mod 24` (`4/12`),
   `mod 72` (`12/36`), and `mod 216` (`36/108`), AND across `2`-adic coupled `mod 24, 48, 96, 192`
   (`4/12, 8/24, 16/48, 32/96`), proving why global product/archimedean bounds are essential! -/
theorem universal_three_x_plus_one_refined_r16_cycle_budget_and_local_one_third_rigidity_ceiling :
    -- (1) Refined r_16 Zero-Cap ALL-m Circuit Budget (b_j <= 2 everywhere!)
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus72 3 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j + 1) / 2 ^ a j
      (∀ j < m, (3 ^ a j * t j) % 8 = 3 ∨ (3 ^ a j * t j) % 8 = 5 ∨ (3 ^ a j * t j) % 8 = 7) →
      let n311 := countNat72 m (fun j => (3 ^ a j * t j) % 8 == 3)
      let n5 := countNat72 m (fun j => (3 ^ a j * t j) % 16 == 5)
      let n13 := countNat72 m (fun j => (3 ^ a j * t j) % 16 == 13)
      let n7 := countNat72 m (fun j => (3 ^ a j * t j) % 16 == 7)
      let n15 := countNat72 m (fun j => (3 ^ a j * t j) % 16 == 15)
      n311 + n5 + n13 + n7 + n15 = m ∧
      2 * n7 + 9 * n15 < 5 * n311 + 17 * n5 + 10 * n13 ∧
      (n5 = 0 → n13 = 0 → n7 = 0 → 9 * m < 14 * n311)) ∧
    -- (2) Exact [NP2B] 1/3 Local Finite-Modulus Rigidity Ceiling Across mod (8*3^k) & mod (3*2^j)
    ((countLocalSurv3k72 3 2 = 4 ∧ countLocalSurv3k72 9 6 = 12 ∧ countLocalSurv3k72 27 18 = 36) ∧
     (countLocalSurv2j72 8 2 = 4 ∧ countLocalSurv2j72 16 4 = 8 ∧
      countLocalSurv2j72 32 8 = 16 ∧ countLocalSurv2j72 64 16 = 32)) := by
  refine ⟨?_, ?_⟩
  · intro m hm x a d hC hd2 t hall n311 n5 n13 n7 n15
    have hr8_lock := universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices.1
      m hm x a d hC hd2
    have hr16_lock := universal_three_x_plus_one_sixteen_state_r8_and_sixtyfour_state_r16_exact_lock_matrices.2.1
      m hm x a d hC hd2
    -- Clean 5-way disjoint partition helper
    have hsum_m : n311 + n5 + n13 + n7 + n15 = m := by
      unfold n311 n5 n13 n7 n15 countNat72
      rw [← sumNat72_add, ← sumNat72_add, ← sumNat72_add, ← sumNat72_add]
      have h1 : sumNat72 m (fun j =>
          (if ((3 ^ a j * t j) % 8 == 3) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 16 == 5) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 16 == 13) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 16 == 7) = true then 1 else 0) +
          (if ((3 ^ a j * t j) % 16 == 15) = true then 1 else 0)) = sumNat72 m (fun _ => 1) := by
        apply sumNat72_congr
        intro j hj
        rcases hall j hj with h3 | h5 | h7
        · have hne5 : (3 ^ a j * t j) % 16 ≠ 5 := by omega
          have hne13 : (3 ^ a j * t j) % 16 ≠ 13 := by omega
          have hne7 : (3 ^ a j * t j) % 16 ≠ 7 := by omega
          have hne15 : (3 ^ a j * t j) % 16 ≠ 15 := by omega
          simp [h3, hne5, hne13, hne7, hne15]
        · by_cases h5' : (3 ^ a j * t j) % 16 = 5
          · simp [h5, h5']
          · have h13 : (3 ^ a j * t j) % 16 = 13 := by omega
            simp [h5, h13]
        · by_cases h7' : (3 ^ a j * t j) % 16 = 7
          · simp [h7, h7']
          · have h15 : (3 ^ a j * t j) % 16 = 15 := by omega
            simp [h7, h15]
      rw [h1, sumNat72_const, mul_one]
    have hB_eq : sumNat72 m (fun j => d j - 1) = n311 + 2 * n5 + 2 * n13 + n7 + n15 := by
      unfold n311 n5 n13 n7 n15 countNat72
      rw [← sumNat72_mul_left, ← sumNat72_mul_left, ← sumNat72_add, ← sumNat72_add, ← sumNat72_add, ← sumNat72_add]
      apply sumNat72_congr
      intro j hj
      have hl8 := hr8_lock j hj; dsimp only at hl8
      rcases hall j hj with h3 | h5 | h7
      · have hd := (hl8.1 h3).1
        have hne5 : (3 ^ a j * t j) % 16 ≠ 5 := by omega
        have hne13 : (3 ^ a j * t j) % 16 ≠ 13 := by omega
        have hne7 : (3 ^ a j * t j) % 16 ≠ 7 := by omega
        have hne15 : (3 ^ a j * t j) % 16 ≠ 15 := by omega
        simp [h3, hne5, hne13, hne7, hne15]; omega
      · have hd := (hl8.2.1 h5).1
        by_cases h5' : (3 ^ a j * t j) % 16 = 5
        · simp [h5, h5']; omega
        · have h13 : (3 ^ a j * t j) % 16 = 13 := by omega
          simp [h5, h13]; omega
      · have hd := (hl8.2.2.1 h7).1
        by_cases h7' : (3 ^ a j * t j) % 16 = 7
        · simp [h7, h7']; omega
        · have h15 : (3 ^ a j * t j) % 16 = 15 := by omega
          simp [h7, h15]; omega
    have hK_ge : n311 + n5 + 2 * n13 + 2 * n7 + 3 * n15 ≤ sumNat72 m a := by
      rw [← sumNat72_shift hm a]
      unfold n311 n5 n13 n7 n15 countNat72
      rw [← sumNat72_mul_left, ← sumNat72_mul_left, ← sumNat72_mul_left,
          ← sumNat72_add, ← sumNat72_add, ← sumNat72_add, ← sumNat72_add]
      apply sumNat72_le_sumNat72
      intro j hj
      have hl16 := hr16_lock j hj; dsimp only at hl16
      have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have ha1 := (hC.1 _ hnxt).2.2.1
      rcases hall j hj with h3 | h5 | h7
      · have hne5 : (3 ^ a j * t j) % 16 ≠ 5 := by omega
        have hne13 : (3 ^ a j * t j) % 16 ≠ 13 := by omega
        have hne7 : (3 ^ a j * t j) % 16 ≠ 7 := by omega
        have hne15 : (3 ^ a j * t j) % 16 ≠ 15 := by omega
        simp [h3, hne5, hne13, hne7, hne15]; omega
      · by_cases h5' : (3 ^ a j * t j) % 16 = 5
        · simp [h5, h5']; omega
        · have h13 : (3 ^ a j * t j) % 16 = 13 := by omega
          have ha2 := (hl16.2.2.2.2.2.1 h13).2.1
          simp [h5, h13]; omega
      · by_cases h7' : (3 ^ a j * t j) % 16 = 7
        · have ha2 := (hl16.2.2.2.1 h7').2.1
          simp [h7, h7']; omega
        · have h15 : (3 ^ a j * t j) % 16 = 15 := by omega
          have ha3 := (hl16.2.2.2.2.2.2.1 h15).2.1
          simp [h7, h15]; omega
    have hineq := circuit_seven_K_lt_twelve_B_72 hm hC hd2
    exact ⟨hsum_m, by omega, fun h5 h13 h7 => by omega⟩
  · have hc := np2b_local_one_third_rigidity_cert_72
    exact ⟨⟨hc.1.1, hc.2.1.1, hc.2.2.1.1⟩, hc.2.2.2⟩

/-! ## §5. Flagship Public Theorem 5 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 5 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 72)**:
1. **Sharp Falsification of the `r_8` Lock (`[NQ2B]`)**:
   - `3x - 1` (`t = 3, A = 2`): `3^2 * 3 = 27 ≡ 3 (mod 8)` yet `v_2(27 + 1) = 2` (`b = 2 ≠ 1`!) and `(27 - 3) / 8 = 3` (`3 ∣ t'`, breaking `t' ≡ 1 mod 3`!);
   - `5x + 1` (`t = 1, A = 1`): `5^1 * 1 = 5 ≡ 5 (mod 8)` yet `(5 + 3) / 8 = 1` (`3 ∤ t'`, breaking `3 ∣ t'`!).
2. **Sharp Falsification of Pure `{r_8 = 7}` / `{b_j = 1, A_j ≥ 2}` EMPTY (`[NR2B]`) & Naive Period `ord_8(5) = 2 < L_5(3) = 4` (`[NT2B]`)**:
   - `3x - 1 {5, 7}` (`1`-wave with `b = 1, A = 2, t_0 = 1`) CYCLES because `2 ^ 3 = 8 = 3 ^ 2 - 1`!
   - At `q = 5, k = 3`: `5^2 ≡ 1 (mod 8)` (`ord_8(5) = 2`) yet `2^2 ≡ 4 ≢ 1 (mod 5)` (`o_5 = 4`), so `L_5(3) = 4 > 2`!
3. **Exact Closed-Form `2^k`-Adic Forbidden-Edge Scaling Across ALL Odd `q ∈ {3, 5, 7, 9, 11}` (`[NT2B]`) & `k = 3, 4, 5, 6, 8, 10` (`[NS2B]`)**:
   - Exact `k = 3` reachable edge counts `144 + 1600 + 2232 + 7056 + 48400 = 59,432` across `q ∈ {3, 5, 7, 9, 11}`!
   - Exact `3x + 1` fractions `7/16` (`43.75%`), `41/64` (`64.0625%`), `101/128` (`78.90625%`), `451/512` (`88.0859%`),
     `15787/16384` (`96.356%`), `259819/262144` (`98.912%`)!
4. **Sharpness of `3 ^ 12 > 2 ^ 19` Budget & `[NP2B]` `1/3` Local Rigidity Ceiling (`mod 24, 72`)**! -/
theorem wave72_mandatory_four_way_sharp_falsification :
    -- (1) Sharp Falsification of r_8 Lock on 3x-1 & 5x+1
    ((3 ^ 2 * 3 % 8 = 3 ∧ (3 ^ 2 * 3 + 1) % 4 = 0 ∧ (3 ^ 2 * 3 + 1) % 8 ≠ 0 ∧ (3 ^ 2 * 3 - 3) / 8 = 3) ∧
     (5 ^ 1 * 1 % 8 = 5 ∧ (5 ^ 1 * 1 - 1) % 4 = 0 ∧ (5 ^ 1 * 1 + 3) / 8 = 1 ∧ 1 % 3 ≠ 0)) ∧
    -- (2) Sharp Falsification of Pure {b_j = 1, A_j >= 2} EMPTY on 3x-1 {5, 7} & Naive Period ord_8(5) = 2 < L_5(3) = 4
    ((2 ^ 1 * 5 = 3 ^ 2 * 1 + 1 ∧ 2 ^ 2 * 1 + 1 = 5 ∧ 2 ^ (1 + 2) * 1 + (2 ^ 1 - 1) = 3 ^ 2 * 1) ∧
     (5 ^ 2 % 8 = 1 ∧ 2 ^ 2 % 5 ≠ 1 ∧ 2 ^ 4 % 5 = 1 ∧ Nat.lcm 2 4 = 4)) ∧
    -- (3) Exact All-Odd-q in {3, 5, 7, 9, 11} k = 3 Reachable Edges (59,432 Total) & 3x+1 k = 3..10 Scaling!
    (((2 * 2 * reachSumGen72 2 2 3 = 144 ∧
       4 * 4 * reachSumGen72 4 4 3 = 1600 ∧
       3 * 6 * reachSumGen72 3 6 3 = 2232 ∧
       6 * 6 * reachSumGen72 6 6 3 = 7056 ∧
       10 * 10 * reachSumGen72 10 10 3 = 48400 ∧
       144 + 1600 + 2232 + 7056 + 48400 = 59432)) ∧
     ((2 ^ 5 - (4 * 2 ^ 2 + 2 * 1) = 14 ∧ 14 * 16 = 7 * 2 ^ 5) ∧
      (2 ^ 7 - (5 * 2 ^ 3 + 3 * 2) = 82 ∧ 82 * 64 = 41 * 2 ^ 7) ∧
      (2 ^ 9 - (6 * 2 ^ 4 + 4 * 3) = 404 ∧ 404 * 128 = 101 * 2 ^ 9) ∧
      (2 ^ 11 - (7 * 2 ^ 5 + 5 * 4) = 1804 ∧ 1804 * 512 = 451 * 2 ^ 11) ∧
      (2 ^ 15 - (9 * 2 ^ 7 + 7 * 6) = 31574 ∧ 31574 * 10000 > 9635 * 2 ^ 15) ∧
      (2 ^ 19 - (11 * 2 ^ 9 + 9 * 8) = 518584 ∧ 518584 * 10000 > 9891 * 2 ^ 19))) ∧
    -- (4) Exact 3^12 > 2^19 Budget Witness & Exact 1/3 Local Rigidity Ceiling!
    (2 ^ 19 = 524288 ∧ 3 ^ 12 = 531441 ∧ 2 ^ 19 < 3 ^ 12 ∧
     countLocalSurv3k72 3 2 * 3 = 12 ∧ countLocalSurv3k72 9 6 * 3 = 36) := by
  decide

end Collatz.UniversalTwoPowKAdicForbiddenTransitionScalingSixteenSixtyFourLockAndZeroCapCycleBudgets

end
