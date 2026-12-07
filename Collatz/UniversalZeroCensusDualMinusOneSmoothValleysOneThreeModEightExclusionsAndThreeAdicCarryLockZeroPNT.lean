module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 33: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Dual `{2, 3}`-Smooth `(x_j - 1)` Valley Exclusion via `Φ(j) = min(b_j / 2, 5)` Telescoping Potential, All-Prime `p ≥ 11` Infinite Varying-`D_j` `(x_j - 1)` Mod-`8` (`D_j ≡ 1, 3 mod 8`) & All-Powers Composite Kill, Universal Dual `3`-Adic `v_3(x_j - 1)` / `d_j = 1` Mod-`9` `IFF` Law, & Sharp All-Valley `3^r ∣ (x_j ± 1)` Locks

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Catalan lemma, ZERO Baker,
ZERO Zsigmondy, ZERO PNT, ZERO sieve! Every theorem in this module is proved in 100%
standalone pure `ℕ / ℤ / ℚ` algebraic number theory and paired with mandatory brutal
double falsification against `ℤ_{(2)}` rational circuits AND integral `3x - 1` / `5x + 1` cycles.

## Headline Public Theorems
1. **`universal_zero_census_dual_two_three_smooth_minus_one_valley_exclusion`** (`§2`):
   Exact mirror dual to `[LL2]` (`x_j + 1 = 2^a 3^e`): for EVERY `m ≥ 1` and EVERY nontrivial
   positive integer `3x + 1` `m`-circuit `c`, NO circuit can have every valley satisfy
   `c.x j - 1 = 2^{b_j} · 3^{g_j}` — proved via the pointwise telescoping potential
   `Φ(j) = min (b_j / 2) 5` satisfying `3 · a_j + Φ(j) ≤ 4 · d_j + Φ(next j)` everywhere,
   contradicting `4 B < 3 K`!
2. **`universal_zero_census_dual_one_three_mod8_all_prime_ge11_minus_one_exclusion`** (`§3`):
   Exact mirror dual to Wave 32's `D ≡ 5, 7 (mod 8)` theorem — closing the complementary
   mod-`8` subgroup `{1, 3}` on `x_j - 1`:
   - For EVERY prime `p ≥ 11` (100% of ALL primes `≥ 11`, regardless of `p mod 8`!), NO
     `m`-circuit can have `c.x j - 1 = 2^{b_j} · 3^{g_j} · D_j` with `p ∣ D_j`,
     `D_j % 8 ∈ {1, 3}`, and `¬(3 ∣ D_j)` everywhere;
   - Instant corollary for EVERY odd integer `D ≡ 1, 3 (mod 8)` with `gcd(D, 210) = 1`
     (prime OR composite!), killing ALL positive powers `D^{f_j}` (`∀ f_j ≥ 1`, EVEN *and* ODD!);
   - Sharp `p = 5` (`d_j ≠ 1` at `b_j = 1`) and `p = 7` (`d_j ≠ 2` at `b_j = 1`) step
     exclusions + universal `¬(∀ j, 4 ∣ c.x j - 1)` all-valley exclusion.
3. **`universal_zero_census_dual_three_adic_minus_one_law_and_three_pow_r_locks`** (`§4`, ZERO smoothness!):
   - Exact universal `3`-adic congruence `3^{a_j + e_j} ∣ (2^{d_j} · x_{next j} + 1)`;
   - Exact dual parity–mod-`3` `IFF` (`d_j % 2 = 1 ↔ 3 ∣ x_{next j} - 1 ↔ x_{next j} % 3 = 1`);
   - Exact `d_j = 1` mod-`9` `IFF` (`9 ∣ x_{next j} - 1 ↔ a_j = 1 ∧ e_j = 0`) & `a_j + e_j ≥ 2`
     rigidity (`v_3(x_{next j} - 1) = 1`), giving `m < 4 · #{x_j % 9 = 1}` and
     `¬(∀ j, 9 ∣ x_j - 1)` on every `d_j = 1` circuit;
   - Exact dual `3`-adic LTE `v_3(2^d + 1) = 1 + v_3(d)` (`∀ d ≥ 1` odd), exact non-resonance
     `v_3(x_{next j} - 1) = min(a_j + e_j, 1 + v_3(d_j))`, & resonance divisibility
     `3^{a_j + e_j - 1} ∣ d_j`;
   - Universal all-valley `3^r ∣ (x_j + 1)` lock (`∀ j, 2 · 3^{r-1} ∣ d_j ∧ 8 · 3^{r-1} · m < 3 K`)
     AND `3^r ∣ (x_j - 1)` lock (`∀ j, d_j` odd, `r ≤ a_j → 3^{r-1} ∣ d_j`, and `r = 2 → ∃ j, 3 ∣ d_j`).
4. **`wave33_mandatory_double_falsification`** (`§5`) & Capstone
   **`phase25_pillar2_wave33_zero_census_dual_minus_one_smooth_valleys_one_three_mod8_and_three_adic_locks_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusDualMinusOneSmoothValleys

-- ============================================================================
-- §1. Self-Contained `MCircuitW33` Infrastructure & Pure-`ℕ` Exact Tools
-- ============================================================================

/-- Cyclic successor on `Fin m` (`m ≥ 1`). -/
def nextIdxW33 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- A nontrivial positive integer `3x + 1` `m`-circuit (`m ≥ 1` valleys `x_j ≥ 3` odd). -/
structure MCircuitW33 (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ x j + 1
  hx_quot_odd : ∀ j : Fin m, ((x j + 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x (nextIdxW33 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Total odd steps `K = ∑ a_j`. -/
def circuitSumAW33 {m : ℕ} (c : MCircuitW33 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total down-run excess `B = ∑ d_j`. -/
def circuitSumDW33 {m : ℕ} (c : MCircuitW33 m) : ℕ := ∑ j : Fin m, c.d j

/-- Odd valley quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Exact `3`-adic valley exponent `e_j = v_3(x_j + 1)`. -/
def valleyV3W33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) : ℕ :=
  (c.x j + 1).factorization 3

/-- Exact dual `3`-adic valley exponent `v_3(x_j - 1)`. -/
def valleyMinusV3W33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) : ℕ :=
  (c.x j - 1).factorization 3

private lemma nextIdx_bijective_w33 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW33 hm) := by
  have hinj : Function.Injective (nextIdxW33 hm) := by
    intro i j hij
    have hval : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi' : i.val + 1 < m <;> by_cases hj' : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval; omega
    · have hj_eq : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi', hj_eq, Nat.mod_self] at hval; omega
    · have hi_eq : i.val + 1 = m := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval; omega
    · omega
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma two_pow_lt_three_pow_w33 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hih := ih (by omega)
      rw [pow_succ, pow_succ]
      have hpos : 0 < 2 ^ k := by positivity
      omega

private lemma valley_eq_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    2 ^ (c.a j) * valleyQuotW33 c j = c.x j + 1 :=
  Nat.mul_div_cancel' (c.hx_dvd j)

private lemma valleyQuot_pos_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    0 < valleyQuotW33 c j := by
  have h := valley_eq_w33 c j
  have hge3 := c.hx_ge3 j
  by_contra h0
  have hq0 : valleyQuotW33 c j = 0 := by omega
  rw [hq0, mul_zero] at h
  omega

/-- Exact compressed valley transition `3^{a_j} · q_j - 1 = 2^{d_j} · x_{next j}`. -/
private lemma valley_q_step_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    3 ^ (c.a j) * valleyQuotW33 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) := by
  have hs := c.hstep j
  have hv := valley_eq_w33 c j
  have hlt := two_pow_lt_three_pow_w33 (c.ha_pos j)
  have hmul : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW33 c j - 1) =
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW33 c.hm j)) := by
    have hge1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW33 c j :=
      Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c j))
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hL : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW33 c j) = 3 ^ (c.a j) * (c.x j + 1) := by
      calc 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW33 c j)
          = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW33 c j) := by ring
        _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [hv]
    have hR : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW33 c.hm j)) =
        c.x (nextIdxW33 c.hm j) * 2 ^ (c.a j + c.d j) := by
      rw [pow_add]; ring
    rw [hL, hR, hs, mul_add, mul_one]
    omega
  exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul

/-- Exact `+1`-shifted universal valley transition:
`2^{d_j} · (x_{next j} + 1) = 3^{a_j} · q_j + (2^{d_j} - 1)`. -/
private lemma valley_q_step_add_one_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) + 1) =
      3 ^ (c.a j) * valleyQuotW33 c j + (2 ^ (c.d j) - 1) := by
  have hs := valley_q_step_w33 c j
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW33 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c j))
  have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  rw [mul_add, mul_one, ← hs]
  omega

/-- Exact `-1`-shifted universal valley transition:
`2^{d_j} · (x_{next j} - 1) + (2^{d_j} + 1) = 3^{a_j} · q_j`. -/
private lemma valley_q_step_sub_one_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1) + (2 ^ (c.d j) + 1) =
      3 ^ (c.a j) * valleyQuotW33 c j := by
  have hs := valley_q_step_w33 c j
  have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW33 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c j))
  have hsub : 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1) + 2 ^ (c.d j) =
      2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ (c.d j) ≤ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

private lemma circuit_three_not_dvd_x_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    ¬(3 ∣ c.x j) := by
  obtain ⟨i, rfl⟩ := (nextIdx_bijective_w33 c.hm).surjective j
  intro h3x
  have hs := valley_q_step_w33 c i
  have h3rhs : 3 ∣ 2 ^ (c.d i) * c.x (nextIdxW33 c.hm i) := dvd_mul_of_dvd_right h3x _
  rw [← hs] at h3rhs
  have h3lhs : 3 ∣ 3 ^ (c.a i) * valleyQuotW33 c i :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos i; omega)) _
  have hpos : 1 ≤ 3 ^ (c.a i) * valleyQuotW33 c i :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c i))
  obtain ⟨r, hr⟩ := h3lhs
  obtain ⟨s, hs'⟩ := h3rhs
  omega

private lemma finset_prod_pos_w33 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) : 0 < ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.mul_pos (hf_pos x (Finset.mem_insert_self x t))
      (ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_le_prod_w33 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hle : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact Nat.mul_le_mul (hle x (Finset.mem_insert_self x t))
      (ih (fun a ha => hle a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_lt_prod_pos_w33 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) (hle : ∀ a ∈ s, f a ≤ g a)
    (hlt : ∃ a ∈ s, f a < g a) : ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, hmem, _⟩ := hlt; simp at hmem
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 < f x := hf_pos x (Finset.mem_insert_self x t)
    have hft : 0 < ∏ a ∈ t, f a :=
      finset_prod_pos_w33 t f (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
    have hgt : ∏ a ∈ t, f a ≤ ∏ a ∈ t, g a :=
      finset_prod_le_prod_w33 t f g (fun a ha => hle a (Finset.mem_insert_of_mem ha))
    obtain ⟨a0, ha0_mem, ha0_lt⟩ := hlt
    rcases Finset.mem_insert.mp ha0_mem with rfl | ha0_t
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha0_lt hft)
        (Nat.mul_le_mul_left (g a0) hgt)
    · have ht_lt := ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
        (fun a ha => hle a (Finset.mem_insert_of_mem ha)) ⟨a0, ha0_t, ha0_lt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle x (Finset.mem_insert_self x t)))
        (Nat.mul_lt_mul_of_pos_left ht_lt (lt_of_lt_of_le hfx (hle x (Finset.mem_insert_self x t))))

private lemma circuit_K_pos_w33 {m : ℕ} (c : MCircuitW33 m) :
    1 ≤ circuitSumAW33 c := by
  have hm := c.hm
  have hsum : ∑ _j : Fin m, (1 : ℕ) ≤ ∑ j : Fin m, c.a j :=
    Finset.sum_le_sum (fun j _ => c.ha_pos j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  exact le_trans hm hsum

/-- Pure-`ℕ` `3^K < 2^{K + B}`. -/
private lemma circuit_three_pow_lt_two_pow_w33 {m : ℕ} (c : MCircuitW33 m) :
    3 ^ (circuitSumAW33 c) < 2 ^ (circuitSumAW33 c + circuitSumDW33 c) := by
  have hstep_lt : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j < c.x (nextIdxW33 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hs := c.hstep j
    have hlt := two_pow_lt_three_pow_w33 (c.ha_pos j)
    omega
  have hprod_lt : ∏ j : Fin m, (3 ^ (c.a j) * c.x j) <
      ∏ j : Fin m, (c.x (nextIdxW33 c.hm j) * 2 ^ (c.a j + c.d j)) :=
    finset_prod_lt_prod_pos_w33 Finset.univ _ _
      (fun j _ => Nat.mul_pos (by positivity) (by have := c.hx_ge3 j; omega))
      (fun j _ => le_of_lt (hstep_lt j))
      ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _, hstep_lt _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum] at hprod_lt
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW33 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW33 c.hm) (nextIdx_bijective_w33 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm, mul_comm (∏ j : Fin m, c.x j)] at hprod_lt
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW33 c + circuitSumDW33 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Pure-`ℕ` `4 * B < 3 * K` (from `3^K · 2^B ≤ 5^K` and `625 < 648`). -/
private lemma circuit_four_B_lt_three_K_w33 {m : ℕ} (c : MCircuitW33 m) :
    4 * circuitSumDW33 c < 3 * circuitSumAW33 c := by
  have hstep_le : ∀ (a x : ℕ), 1 ≤ a → 3 ≤ x →
      3 ^ a * (3 ^ a * x + (3 ^ a - 2 ^ a)) ≤ 10 ^ a * x := by
    intro a x ha hx
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num; omega
      · have hih := ih (by omega)
        have h23 : 2 ^ k ≤ 3 ^ k := le_of_lt (two_pow_lt_three_pow_w33 (by omega))
        have hinner : 3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1))) ≤
            10 * (3 ^ k * x + (3 ^ k - 2 ^ k)) := by
          have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          have h3 : 4 * 2 ^ k ≤ 3 ^ k * (x + 1) := by
            calc 4 * 2 ^ k ≤ 4 * 3 ^ k := Nat.mul_le_mul_left 4 h23
              _ = 3 ^ k * 4 := mul_comm _ _
              _ ≤ 3 ^ k * (x + 1) := Nat.mul_le_mul_left _ (by omega)
          have h4 : 3 ^ k * (x + 1) = 3 ^ k * x + 3 ^ k := by ring
          have h5 : 3 ^ (k + 1) * x = 3 * (3 ^ k * x) := by rw [h1]; ring
          rw [h5, h1, h2]; omega
        calc 3 ^ (k + 1) * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))
            = 3 ^ k * (3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))) := by rw [pow_succ]; ring
          _ ≤ 3 ^ k * (10 * (3 ^ k * x + (3 ^ k - 2 ^ k))) := Nat.mul_le_mul_left _ hinner
          _ = 10 * (3 ^ k * (3 ^ k * x + (3 ^ k - 2 ^ k))) := by ring
          _ ≤ 10 * (10 ^ k * x) := Nat.mul_le_mul_left 10 hih
          _ = 10 ^ (k + 1) * x := by rw [pow_succ]; ring
  have hblk : ∀ j : Fin m,
      c.x (nextIdxW33 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j)) ≤ c.x j * 10 ^ (c.a j) := by
    intro j
    have hs := c.hstep j
    have hle := hstep_le (c.a j) (c.x j) (c.ha_pos j) (c.hx_ge3 j)
    calc c.x (nextIdxW33 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))
        = 3 ^ (c.a j) * (c.x (nextIdxW33 c.hm j) * 2 ^ (c.a j + c.d j)) := by ring
      _ = 3 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by rw [hs]
      _ ≤ 10 ^ (c.a j) * c.x j := hle
      _ = c.x j * 10 ^ (c.a j) := mul_comm _ _
  have hprod : ∏ j : Fin m, (c.x (nextIdxW33 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))) ≤
      ∏ j : Fin m, (c.x j * 10 ^ (c.a j)) :=
    finset_prod_le_prod_w33 Finset.univ _ _ (fun j _ => hblk j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW33 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW33 c.hm) (nextIdx_bijective_w33 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm] at hprod
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW33 c + circuitSumDW33 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod
  have hx_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w33 Finset.univ c.x (fun j _ => by have := c.hx_ge3 j; omega)
  have h10 : 3 ^ (circuitSumAW33 c) * 2 ^ (circuitSumAW33 c + circuitSumDW33 c) ≤
      10 ^ (circuitSumAW33 c) := Nat.le_of_mul_le_mul_left hprod hx_pos
  have hsplit : 3 ^ (circuitSumAW33 c) * 2 ^ (circuitSumAW33 c + circuitSumDW33 c) =
      2 ^ (circuitSumAW33 c) * (3 ^ (circuitSumAW33 c) * 2 ^ (circuitSumDW33 c)) := by
    rw [pow_add]; ring
  have h10_eq : 10 ^ (circuitSumAW33 c) = 2 ^ (circuitSumAW33 c) * 5 ^ (circuitSumAW33 c) := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  rw [hsplit, h10_eq] at h10
  have h5K : 3 ^ (circuitSumAW33 c) * 2 ^ (circuitSumDW33 c) ≤ 5 ^ (circuitSumAW33 c) :=
    Nat.le_of_mul_le_mul_left h10 (by positivity)
  set K := circuitSumAW33 c
  set B := circuitSumDW33 c
  have hK1 : 1 ≤ K := circuit_K_pos_w33 c
  by_contra hge
  have h3K_le_4B : 3 * K ≤ 4 * B := by omega
  have hpow4 : (3 ^ K * 2 ^ B) ^ 4 ≤ (5 ^ K) ^ 4 := Nat.pow_le_pow_left h5K 4
  have hL : (3 ^ K * 2 ^ B) ^ 4 = 3 ^ (4 * K) * 2 ^ (4 * B) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K 4, mul_comm B 4]
  have hR : (5 ^ K) ^ 4 = 625 ^ K := by
    rw [← pow_mul, mul_comm K 4, pow_mul]; norm_num
  have hge648 : 648 ^ K ≤ 3 ^ (4 * K) * 2 ^ (4 * B) := by
    calc 648 ^ K = (3 ^ 4 * 2 ^ 3) ^ K := by norm_num
      _ = 3 ^ (4 * K) * 2 ^ (3 * K) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 3 ^ (4 * K) * 2 ^ (4 * B) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3K_le_4B)
  have hlt : 625 ^ K < 648 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [hL, hR] at hpow4
  omega

private lemma seven_B_le_four_K_contradiction_w33 {m : ℕ} (c : MCircuitW33 m)
    (h7B : 7 * circuitSumDW33 c ≤ 4 * circuitSumAW33 c) : False := by
  set K := circuitSumAW33 c
  set B := circuitSumDW33 c
  have hK1 : 1 ≤ K := circuit_K_pos_w33 c
  have hlt : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w33 c
  have hpow7 : (3 ^ K) ^ 7 < (2 ^ (K + B)) ^ 7 := Nat.pow_lt_pow_left hlt (by decide)
  have hL : (3 ^ K) ^ 7 = 2187 ^ K := by
    rw [← pow_mul, mul_comm K 7, pow_mul]; norm_num
  have hR : (2 ^ (K + B)) ^ 7 ≤ 2048 ^ K := by
    rw [← pow_mul]
    have hexp : (K + B) * 7 ≤ 11 * K := by omega
    calc 2 ^ ((K + B) * 7) ≤ 2 ^ (11 * K) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ 11) ^ K := by rw [pow_mul]
      _ = 2048 ^ K := by norm_num
  have h2048_lt : 2048 ^ K < 2187 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

private lemma two_pow_sub_one_dvd_of_dvd_w33 {a b : ℕ} (hab : a ∣ b) :
    2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ (a * r) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hid : 2 ^ (a * (r + 1)) - 1 = 2 ^ a * (2 ^ (a * r) - 1) + (2 ^ a - 1) := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (a * r)) (2 ^ a),
        Nat.mul_sub_left_distrib, mul_one]
      have : 2 ^ a ≤ 2 ^ a * 2 ^ (a * r) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

private lemma two_pow_mod3_eq_one_iff_even_w33 (u : ℕ) :
    2 ^ u % 3 = 1 ↔ u % 2 = 0 := by
  have hmod : 2 ^ u % 3 = if u % 2 = 0 then 1 else 2 := by
    induction u with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
      · simp [hk, show (k + 1) % 2 = 0 by omega]
  rw [hmod]
  split_ifs with h <;> simp [h]

private lemma three_pow_mod16_w33 (g : ℕ) :
    3 ^ g % 16 = if g % 4 = 0 then 1 else if g % 4 = 1 then 3 else if g % 4 = 2 then 9 else 11 := by
  induction g with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · simp [h, show (k + 1) % 4 = 1 by omega]
    · simp [h, show (k + 1) % 4 = 2 by omega]
    · simp [h, show (k + 1) % 4 = 3 by omega]
    · simp [h, show (k + 1) % 4 = 0 by omega]

/-- Exact `3`-adic Lifting-the-Exponent Lemma for `2^d - 1` (`∀ d ≥ 2` even). -/
private lemma three_adic_lte_two_pow_sub_one_w33 :
    ∀ d : ℕ, 2 ≤ d → d % 2 = 0 →
      (2 ^ d - 1).factorization 3 = 1 + d.factorization 3 := by
  have h4_mod9 : ∀ u : ℕ, (4 ^ u) % 9 = (1 + 3 * u) % 9 := by
    intro u
    induction u with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      have h1 : ((1 + 3 * k) % 9 * (4 % 9)) % 9 = ((1 + 3 * k) * 4) % 9 := (Nat.mul_mod _ _ 9).symm
      rw [h1]
      have h2 : (1 + 3 * k) * 4 = 9 * k + (1 + 3 * (k + 1)) := by ring
      rw [h2, Nat.mul_add_mod]
  have haux : ∀ r u : ℕ, 1 ≤ u → u % 3 ≠ 0 →
      (2 ^ (2 * 3 ^ r * u) - 1).factorization 3 = 1 + r := by
    intro r
    induction r with
    | zero =>
      intro u hu h3nu
      simp only [pow_zero, mul_one, add_zero]
      have hpow : 2 ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
      have hmod := h4_mod9 u
      have h4_ge4 : 4 ≤ 4 ^ u := calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ u := Nat.pow_le_pow_right (by decide) hu
      rw [hpow]
      have h3d : 3 ∣ 4 ^ u - 1 := by omega
      have h9nd : ¬(3 ^ 2 ∣ 4 ^ u - 1) := by omega
      have hge1 : 1 ≤ (4 ^ u - 1).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3d
      have hlt2 : ¬(2 ≤ (4 ^ u - 1).factorization 3) := fun h =>
        h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr h)
      omega
    | succ r' ih =>
      intro u hu h3nu
      set t := 2 * 3 ^ r' * u
      have ht_ge2 : 2 ≤ t := by
        have h1 : 1 ≤ 3 ^ r' := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ 3 ^ r' * u := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
        dsimp only [t]; rw [mul_assoc]; omega
      have h2t_ge4 : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_ge2
      have hfac : 2 ^ (2 * 3 ^ (r' + 1) * u) - 1 = (2 ^ t - 1) * (2 ^ (2 * t) + 2 ^ t + 1) := by
        have hpow3 : 2 ^ (2 * 3 ^ (r' + 1) * u) = 2 ^ t * (2 ^ t * 2 ^ t) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [t]; rw [pow_succ]; ring
        have hpow2 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
        have hbig1 : 1 ≤ 2 ^ (2 * 3 ^ (r' + 1) * u) := Nat.one_le_pow _ _ (by decide)
        have hz : ((2 ^ (2 * 3 ^ (r' + 1) * u) - 1 : ℕ) : ℤ) =
            (((2 ^ t - 1) * (2 ^ (2 * t) + 2 ^ t + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hbig1, Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast
          have h3z : (2 : ℤ) ^ (2 * 3 ^ (r' + 1) * u) = (2 : ℤ) ^ t * ((2 : ℤ) ^ t * (2 : ℤ) ^ t) := by
            exact_mod_cast hpow3
          have h2z : (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ t * (2 : ℤ) ^ t := by exact_mod_cast hpow2
          rw [h3z, h2z]; ring
        exact Int.ofNat.inj hz
      rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, ih u hu h3nu]
      have h3_dvd_2tm1 : 3 ∣ 2 ^ t - 1 := by
        have hte : 2 ∣ t := by dsimp only [t]; rw [mul_assoc]; exact dvd_mul_right 2 _
        have := two_pow_sub_one_dvd_of_dvd_w33 hte
        simpa using this
      obtain ⟨m, hm⟩ := h3_dvd_2tm1
      have h2t_eq : 2 ^ t = 3 * m + 1 := by omega
      have hquad : 2 ^ (2 * t) + 2 ^ t + 1 = 3 * (3 * (m * m) + 3 * m + 1) := by
        rw [two_mul, pow_add, h2t_eq]; ring
      rw [hquad, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(3 ∣ 3 * (m * m) + 3 * m + 1)), add_zero]
      omega
  intro d hd2 hdev
  set r := d.factorization 3
  have h3r_dvd : 3 ^ r ∣ d := Nat.ordProj_dvd d 3
  have h2_dvd : 2 ∣ d := by omega
  have hcop : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
  have h23r_dvd : 2 * 3 ^ r ∣ d := hcop.mul_dvd_of_dvd_of_dvd h2_dvd h3r_dvd
  set u := d / (2 * 3 ^ r)
  have hd_eq : d = 2 * 3 ^ r * u := (Nat.mul_div_cancel' h23r_dvd).symm
  have hu_pos : 1 ≤ u :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  have hu_nd3 : u % 3 ≠ 0 := by
    intro h3u
    have h3d : 3 ∣ u := by omega
    have h3rp1 : 3 ^ (r + 1) ∣ d := by
      obtain ⟨k, hk⟩ := h3d
      refine ⟨2 * k, ?_⟩; rw [hd_eq, hk, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3rp1
    omega
  have hval := haux r u hu_pos hu_nd3
  rwa [← hd_eq] at hval

/-- Exact dual `3`-adic Lifting-the-Exponent Lemma for `2^d + 1` (`∀ d ≥ 1` odd):
`v_3(2^d + 1) = 1 + v_3(d)` (5-line deduction from `2^{2d} - 1 = (2^d - 1)(2^d + 1)`!). -/
private lemma three_adic_lte_two_pow_add_one_w33 {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) :
    (2 ^ d + 1).factorization 3 = 1 + d.factorization 3 := by
  have h2d_ge2 : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hfac : 2 ^ (2 * d) - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
    have hpow : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
    have hbig : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ (2 * d) - 1 : ℕ) : ℤ) = (((2 ^ d - 1) * (2 ^ d + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hbig, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      have h2z : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by exact_mod_cast hpow
      rw [h2z]; ring
    exact Int.ofNat.inj hz
  have h3nd : ¬(3 ∣ 2 ^ d - 1) := by
    have hnot1 : 2 ^ d % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w33]; omega
    omega
  have hlte := three_adic_lte_two_pow_sub_one_w33 (2 * d) (by omega) (by omega)
  rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3nd, zero_add,
    Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), zero_add] at hlte
  exact hlte

private lemma factorization_add_eq_min_of_ne_w33 {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hlt_case : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → x.factorization p < y.factorization p →
      (x + y).factorization p = x.factorization p := by
    intro x y hx hy hlt
    set k := x.factorization p
    have hpk_x : p ^ k ∣ x := Nat.ordProj_dvd x p
    have hpk1_y : p ^ (k + 1) ∣ y :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hy).mpr (by omega)
    have hpk_y : p ^ k ∣ y := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpk1_y
    have hge : k ≤ (x + y).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (dvd_add hpk_x hpk_y)
    have hpk1_nx : ¬(p ^ (k + 1) ∣ x) := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp hx).mp h; omega
    have hpk1_nsum : ¬(p ^ (k + 1) ∣ x + y) := fun h =>
      hpk1_nx ((Nat.dvd_add_left hpk1_y).mp h)
    have hle : (x + y).factorization p ≤ k := by
      by_contra hgt
      exact hpk1_nsum ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega))
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hlt_case a b ha hb hlt, min_eq_left (le_of_lt hlt)]
  · rw [add_comm, hlt_case b a hb ha hgt, min_eq_right (le_of_lt hgt)]

/-- Universal `p`-adic ultrametric equality for `s + b = a` (`s ≠ 0, b ≠ 0`):
if `v_p(a) ≠ v_p(b)`, then `v_p(s) = min(v_p(a), v_p(b))`! -/
private lemma factorization_left_of_add_eq_of_ne_w33 {p s b a : ℕ} (hp : p.Prime)
    (hs : s ≠ 0) (hb : b ≠ 0) (heq : s + b = a) (hne : a.factorization p ≠ b.factorization p) :
    s.factorization p = min (a.factorization p) (b.factorization p) := by
  by_cases hsb : s.factorization p = b.factorization p
  · have hge : b.factorization p ≤ a.factorization p := by
      have h1 : p ^ (b.factorization p) ∣ s := by rw [← hsb]; exact Nat.ordProj_dvd s p
      have h2 : p ^ (b.factorization p) ∣ b := Nat.ordProj_dvd b p
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (heq ▸ dvd_add h1 h2)
    rw [hsb, min_eq_right hge]
  · have hmin := factorization_add_eq_min_of_ne_w33 hp hs hb hsb
    rw [heq] at hmin
    have hlt_or : s.factorization p < b.factorization p ∨ b.factorization p < s.factorization p :=
      lt_or_gt_of_ne hsb
    rcases hlt_or with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt)] at hmin
      rw [hmin, min_eq_left (le_of_lt hlt)]
    · rw [min_eq_right (le_of_lt hgt)] at hmin
      exact absurd hmin hne

-- ============================================================================
-- §2. HEADLINE THEOREM 1 — COMPLETE ZERO-EXCEPTION ALL-`m`, ALL-`K` DUAL
--     `{2, 3}`-SMOOTH `(x_j - 1)` VALLEY EXCLUSION VIA `Φ(j) = min(b_j/2, 5)`!
-- ============================================================================

/-- Universal small-valley exclusions (`c.x j ≠ 3`, `c.x j ≠ 5`, `c.x j ≠ 7`) on EVERY `m`-circuit! -/
private lemma circuit_x_ne_3_5_7_w33 {m : ℕ} (c : MCircuitW33 m) :
    (∀ j : Fin m, c.x j ≠ 3) ∧ (∀ j : Fin m, c.x j ≠ 5) ∧ (∀ j : Fin m, c.x j ≠ 7) := by
  have hne3 : ∀ j : Fin m, c.x j ≠ 3 := by
    intro j hx3
    have hv := valley_eq_w33 c j; rw [hx3] at hv
    have ha2 : c.a j = 2 := by
      have h2a_dvd : 2 ^ (c.a j) ∣ 4 := ⟨valleyQuotW33 c j, hv.symm⟩
      have hq_odd : valleyQuotW33 c j % 2 = 1 := c.hx_quot_odd j
      have hne1 : c.a j ≠ 1 := fun h => by rw [h] at hv; omega
      have hle2 : c.a j ≤ 2 := by
        by_contra hgt
        exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3 ≤ c.a j)) h2a_dvd) (by decide)
      have := c.ha_pos j; omega
    rw [ha2] at hv; norm_num at hv
    have hq1 : valleyQuotW33 c j = 1 := by omega
    have hs := valley_q_step_w33 c j; rw [ha2, hq1] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW33 c.hm j) ∣ 8 := ⟨2 ^ (c.d j), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW33 c.hm j); have := c.hx_odd (nextIdxW33 c.hm j)
    have h3 : c.x (nextIdxW33 c.hm j) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h5 : c.x (nextIdxW33 c.hm j) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h7 : c.x (nextIdxW33 c.hm j) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hne5 : ∀ j : Fin m, c.x j ≠ 5 := by
    intro j hx5
    have hv := valley_eq_w33 c j; rw [hx5] at hv
    have ha1 : c.a j = 1 := by
      have h2a_dvd : 2 ^ (c.a j) ∣ 6 := ⟨valleyQuotW33 c j, hv.symm⟩
      by_contra hne1
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) h2a_dvd) (by decide)
    rw [ha1] at hv; norm_num at hv
    have hq3 : valleyQuotW33 c j = 3 := by omega
    have hs := valley_q_step_w33 c j; rw [ha1, hq3] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW33 c.hm j) ∣ 8 := ⟨2 ^ (c.d j), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW33 c.hm j); have := c.hx_odd (nextIdxW33 c.hm j)
    have h3 : c.x (nextIdxW33 c.hm j) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h5 : c.x (nextIdxW33 c.hm j) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h7 : c.x (nextIdxW33 c.hm j) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hne7 : ∀ j : Fin m, c.x j ≠ 7 := by
    intro j hx7
    have hv := valley_eq_w33 c j; rw [hx7] at hv
    have ha3 : c.a j = 3 := by
      have h2a_dvd : 2 ^ (c.a j) ∣ 8 := ⟨valleyQuotW33 c j, hv.symm⟩
      have hq_odd : valleyQuotW33 c j % 2 = 1 := c.hx_quot_odd j
      have hne1 : c.a j ≠ 1 := fun h => by rw [h] at hv; omega
      have hne2 : c.a j ≠ 2 := fun h => by rw [h] at hv; omega
      have hle3 : c.a j ≤ 3 := by
        by_contra hgt
        exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ c.a j)) h2a_dvd) (by decide)
      have := c.ha_pos j; omega
    rw [ha3] at hv; norm_num at hv
    have hq1 : valleyQuotW33 c j = 1 := by omega
    have hs := valley_q_step_w33 c j; rw [ha3, hq1] at hs; norm_num at hs
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega))
        ⟨c.x (nextIdxW33 c.hm j), hs⟩
      exact absurd h4d (by decide)
    rw [hd1] at hs; norm_num at hs
    set j1 := nextIdxW33 c.hm j
    have hx13 : c.x j1 = 13 := by omega
    have hv1 := valley_eq_w33 c j1; rw [hx13] at hv1
    have ha1 : c.a j1 = 1 := by
      have h2a_dvd : 2 ^ (c.a j1) ∣ 14 := ⟨valleyQuotW33 c j1, hv1.symm⟩
      by_contra hne1
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j1; omega : 2 ≤ c.a j1)) h2a_dvd) (by decide)
    rw [ha1] at hv1; norm_num at hv1
    have hq7 : valleyQuotW33 c j1 = 7 := by omega
    have hs1 := valley_q_step_w33 c j1; rw [ha1, hq7] at hs1; norm_num at hs1
    have hodd2 := c.hx_odd (nextIdxW33 c.hm j1)
    have hd2 : c.d j1 = 2 := by
      have hne1 : c.d j1 ≠ 1 := fun h => by rw [h] at hs1; omega
      have hlt3 : ¬(3 ≤ c.d j1) := fun h => by
        have h8d : 8 ∣ 20 := dvd_trans (Nat.pow_dvd_pow 2 h) ⟨c.x (nextIdxW33 c.hm j1), hs1⟩
        exact absurd h8d (by decide)
      have := c.hd_pos j1; omega
    rw [hd2] at hs1; norm_num at hs1
    exact hne5 (nextIdxW33 c.hm j1) (by omega)
  exact ⟨hne3, hne5, hne7⟩

/-- Universal step classification for `c.x j - 1 = 2^b * u` (`b ≥ 1`, `u` odd) when `u % 8 ∈ {1, 3}`! -/
private lemma minus_one_mod8_step_class_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m)
    {b u : ℕ} (_hb1 : 1 ≤ b) (hu_odd : u % 2 = 1) (hxj : c.x j - 1 = 2 ^ b * u) :
    -- (1) b ≥ 3: a_j = 1, d_j = 1, x_{next j} - 1 = 2^{b - 2} * (3 * u)
    (3 ≤ b → c.a j = 1 ∧ c.d j = 1 ∧ c.x (nextIdxW33 c.hm j) - 1 = 2 ^ (b - 2) * (3 * u)) ∧
    -- (2) b = 2: a_j = 1, 2 ≤ d_j
    (b = 2 → c.a j = 1 ∧ 2 ≤ c.d j) ∧
    -- (3) b = 1, u % 8 = 1: a_j = 2, 2 ≤ d_j
    (b = 1 → u % 8 = 1 → c.a j = 2 ∧ 2 ≤ c.d j) ∧
    -- (4) b = 1, u % 16 = 11: a_j = 3, 2 ≤ d_j, and if d_j = 2 then 16 * (x_{next j} - 1) = 27 * u + 7
    (b = 1 → u % 16 = 11 → c.a j = 3 ∧ 2 ≤ c.d j ∧
      (c.d j = 2 → 16 * (c.x (nextIdxW33 c.hm j) - 1) = 27 * u + 7)) ∧
    -- (5) b = 1, u % 16 = 3: a_j = 3, d_j = 1, and 8 * (x_{next j} - 1) = 3 * (9 * u + 5)
    (b = 1 → u % 16 = 3 → c.a j = 3 ∧ c.d j = 1 ∧
      8 * (c.x (nextIdxW33 c.hm j) - 1) = 3 * (9 * u + 5)) := by
  have hx3 := c.hx_ge3 j
  have hxj_eq : c.x j = 2 ^ b * u + 1 := by omega
  have hodd_nx := c.hx_odd (nextIdxW33 c.hm j)
  have hxnx3 := c.hx_ge3 (nextIdxW33 c.hm j)
  -- Helper: when 2 ≤ b, a_j = 1 and valleyQuot = 2^{b-1} * u + 1!
  have ha1_of_b2 : 2 ≤ b → c.a j = 1 ∧ valleyQuotW33 c j = 2 ^ (b - 1) * u + 1 := by
    intro hb2
    have h4d : 4 ∣ 2 ^ b * u := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb2) u
    have ha1 : c.a j = 1 := by
      by_contra hne1
      have h4x : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) (c.hx_dvd j)
      obtain ⟨k, hk⟩ := h4d; obtain ⟨r, hr⟩ := h4x; omega
    have hv := valley_eq_w33 c j; rw [ha1, pow_one, hxj_eq] at hv
    have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    rw [h2b, mul_assoc] at hv; exact ⟨ha1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) b ≥ 3
    intro hb3
    obtain ⟨ha1, hq⟩ := ha1_of_b2 (by omega)
    have hs := valley_q_step_w33 c j; rw [ha1, pow_one, hq] at hs
    have h2bm1 : 2 ^ (b - 1) = 2 * 2 ^ (b - 2) := by
      conv_lhs => rw [show b - 1 = (b - 2) + 1 by omega, pow_succ]
      ring
    rw [h2bm1] at hs
    have hstep_eq : 2 * (2 ^ (b - 2) * (3 * u) + 1) = 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) := by
      have hlin : 3 * (2 * 2 ^ (b - 2) * u + 1) = 2 * (2 ^ (b - 2) * (3 * u) + 1) + 1 := by ring
      have : 3 * (2 * 2 ^ (b - 2) * u + 1) - 1 = 2 * (2 ^ (b - 2) * (3 * u) + 1) := by omega
      rw [← this]; exact hs
    have hbm2_ge1 : 1 ≤ b - 2 := by omega
    have h2_dvd : 2 ∣ 2 ^ (b - 2) * (3 * u) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have h4d : 4 ∣ 2 * (2 ^ (b - 2) * (3 * u) + 1) := by
        rw [hstep_eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
      obtain ⟨k, hk⟩ := h2_dvd; obtain ⟨r, hr⟩ := h4d; omega
    rw [hd1, pow_one] at hstep_eq
    exact ⟨ha1, hd1, by omega⟩
  · -- (2) b = 2
    intro hb2
    obtain ⟨ha1, hq⟩ := ha1_of_b2 (by omega)
    rw [hb2] at hq; norm_num at hq
    have hs := valley_q_step_w33 c j; rw [ha1, pow_one, hq] at hs
    have h4d : 4 ∣ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) := by rw [← hs]; omega
    have hd2 : 2 ≤ c.d j := by
      by_contra hlt2
      have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
      rw [hd1, pow_one] at h4d; omega
    exact ⟨ha1, hd2⟩
  · -- (3) b = 1, u % 8 = 1
    intro hb1' hu1
    rw [hb1', pow_one] at hxj_eq
    have ha2 : c.a j = 2 := by
      have h4x : 4 ∣ c.x j + 1 := by omega
      have h8nx : ¬(8 ∣ c.x j + 1) := by omega
      have hge2 : 2 ≤ c.a j := by
        by_contra hlt2
        have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
        have hv := valley_eq_w33 c j; rw [ha1, pow_one] at hv
        have hq_odd : valleyQuotW33 c j % 2 = 1 := c.hx_quot_odd j
        omega
      have hle2 : c.a j ≤ 2 := by
        by_contra hgt2
        exact h8nx (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3 ≤ c.a j)) (c.hx_dvd j))
      omega
    have hv := valley_eq_w33 c j; rw [ha2, hxj_eq] at hv; norm_num at hv
    have hs := valley_q_step_w33 c j; rw [ha2] at hs; norm_num at hs
    have h4d : 4 ∣ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) := by
      rw [← hs]; omega
    have hd2 : 2 ≤ c.d j := by
      by_contra hlt2
      have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
      rw [hd1, pow_one] at h4d; omega
    exact ⟨ha2, hd2⟩
  · -- (4) b = 1, u % 16 = 11
    intro hb1' hu11
    rw [hb1', pow_one] at hxj_eq
    have ha3 : c.a j = 3 := by
      have h8x : 8 ∣ c.x j + 1 := by omega
      have h16nx : ¬(16 ∣ c.x j + 1) := by omega
      have hge3 : 3 ≤ c.a j := by
        by_contra hlt3
        have hv := valley_eq_w33 c j
        have hq_odd : valleyQuotW33 c j % 2 = 1 := c.hx_quot_odd j
        have ha12 : c.a j = 1 ∨ c.a j = 2 := by have := c.ha_pos j; omega
        rcases ha12 with ha1 | ha2
        · rw [ha1] at hv; omega
        · rw [ha2] at hv; omega
      have hle3 : c.a j ≤ 3 := by
        by_contra hgt3
        exact h16nx (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ c.a j)) (c.hx_dvd j))
      omega
    have hv := valley_eq_w33 c j; rw [ha3, hxj_eq] at hv; norm_num at hv
    have hs := valley_q_step_w33 c j; rw [ha3] at hs; norm_num at hs
    have h4q : 4 * valleyQuotW33 c j = u + 1 := by omega
    have h4step : 4 * (2 ^ (c.d j) * c.x (nextIdxW33 c.hm j)) = 27 * u + 23 := by omega
    have hd2 : 2 ≤ c.d j := by
      by_contra hlt2
      have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
      rw [hd1, pow_one] at h4step; omega
    refine ⟨ha3, hd2, ?_⟩
    intro hd2_eq
    rw [hd2_eq] at h4step; norm_num at h4step; omega
  · -- (5) b = 1, u % 16 = 3
    intro hb1' hu3
    rw [hb1', pow_one] at hxj_eq
    have ha3 : c.a j = 3 := by
      have h8x : 8 ∣ c.x j + 1 := by omega
      have h16nx : ¬(16 ∣ c.x j + 1) := by omega
      have hge3 : 3 ≤ c.a j := by
        by_contra hlt3
        have hv := valley_eq_w33 c j
        have hq_odd : valleyQuotW33 c j % 2 = 1 := c.hx_quot_odd j
        have ha12 : c.a j = 1 ∨ c.a j = 2 := by have := c.ha_pos j; omega
        rcases ha12 with ha1 | ha2
        · rw [ha1] at hv; omega
        · rw [ha2] at hv; omega
      have hle3 : c.a j ≤ 3 := by
        by_contra hgt3
        exact h16nx (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ c.a j)) (c.hx_dvd j))
      omega
    have hv := valley_eq_w33 c j; rw [ha3, hxj_eq] at hv; norm_num at hv
    have hs := valley_q_step_w33 c j; rw [ha3] at hs; norm_num at hs
    have h4step : 4 * (2 ^ (c.d j) * c.x (nextIdxW33 c.hm j)) = 27 * u + 23 := by omega
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have h4_dvd : 4 ∣ 2 ^ (c.d j) := Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)
      have h16d : 16 ∣ 27 * u + 23 := by
        rw [← h4step]; obtain ⟨r, hr⟩ := h4_dvd; exact ⟨r * c.x (nextIdxW33 c.hm j), by rw [hr]; ring⟩
      omega
    rw [hd1, pow_one] at h4step
    exact ⟨ha3, hd1, by omega⟩

/-- **HEADLINE THEOREM 1 — COMPLETE ZERO-EXCEPTION ALL-`m`, ALL-`K` DUAL `{2, 3}`-SMOOTH
`(x_j - 1)` VALLEY EXCLUSION (`∀ m ≥ 1`, ZERO CENSUS!)**:
For EVERY `m ≥ 1` and EVERY nontrivial positive integer `3x + 1` `m`-circuit `c`,
it is IMPOSSIBLE that every valley satisfies `c.x j - 1 = 2^{b_j} · 3^{g_j}`!
Proved via the pointwise telescoping potential `Φ(j) = min (b_j / 2) 5` satisfying
`3 · c.a j + Φ(j) ≤ 4 · c.d j + Φ(next j)` for every `j : Fin m`, contradicting `4 B < 3 K`! -/
theorem universal_zero_census_dual_two_three_smooth_minus_one_valley_exclusion
    {m : ℕ} (c : MCircuitW33 m) :
    ¬(∀ j : Fin m, ∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g) := by
  intro hall
  choose b g hx_eq using hall
  obtain ⟨hne3, _, hne7⟩ := circuit_x_ne_3_5_7_w33 c
  have hb_pos : ∀ j : Fin m, 1 ≤ b j := by
    intro j
    by_contra h0; have hb0 : b j = 0 := by omega
    have h := hx_eq j; rw [hb0, pow_zero, one_mul] at h
    have h3_odd : 3 ^ (g j) % 2 = 1 := by
      have : ¬(2 ∣ 3 ^ (g j)) := fun hd => absurd (Nat.prime_two.dvd_of_dvd_pow hd) (by decide)
      omega
    have := c.hx_odd j; have := c.hx_ge3 j; omega
  have h3_odd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
    have : ¬(2 ∣ 3 ^ k) := fun hd => absurd (Nat.prime_two.dvd_of_dvd_pow hd) (by decide)
    omega
  -- Pointwise telescoping potential Φ(j) := min (b j / 2) 5!
  let Φ : Fin m → ℕ := fun j => min (b j / 2) 5
  have hpt : ∀ j : Fin m, 3 * c.a j + Φ j ≤ 4 * c.d j + Φ (nextIdxW33 c.hm j) := by
    intro j
    have hcls := minus_one_mod8_step_class_w33 c j (hb_pos j) (h3_odd (g j)) (hx_eq j)
    by_cases hb3 : 3 ≤ b j
    · obtain ⟨ha1, hd1, hnx⟩ := hcls.1 hb3
      have hbnx_eq : b (nextIdxW33 c.hm j) = b j - 2 := by
        have hv := hx_eq (nextIdxW33 c.hm j)
        rw [hv] at hnx
        have hfac := congrArg (fun t => t.factorization 2) hnx
        have h3v2 : ∀ k : ℕ, (3 ^ k).factorization 2 = 0 := fun k => by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero]
        have h3u_v2 : (3 * 3 ^ (g j)).factorization 2 = 0 := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), h3v2]
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same, Finsupp.single_eq_same, h3v2, h3u_v2, add_zero, add_zero] at hfac
        exact hfac
      dsimp only [Φ]; rw [ha1, hd1, hbnx_eq]; omega
    · by_cases hb2 : b j = 2
      · obtain ⟨ha1, hd2⟩ := hcls.2.1 hb2
        dsimp only [Φ]; rw [ha1, hb2]; omega
      · have hb1 : b j = 1 := by have := hb_pos j; omega
        have hm16 := three_pow_mod16_w33 (g j)
        have h4 : g j % 4 = 0 ∨ g j % 4 = 1 ∨ g j % 4 = 2 ∨ g j % 4 = 3 := by omega
        rcases h4 with h0 | h1 | h2 | h3
        · -- g j % 4 = 0 ⇒ 3^{g j} % 8 = 1 ⇒ a_j = 2, d_j ≥ 2!
          have hu1 : 3 ^ (g j) % 8 = 1 := by simp [h0] at hm16; omega
          obtain ⟨ha2, hd2⟩ := hcls.2.2.1 hb1 hu1
          dsimp only [Φ]; rw [ha2, hb1]; omega
        · -- g j % 4 = 1 ⇒ 3^{g j} % 16 = 3 ⇒ g_j ≥ 5 (since g_j = 1 ⇒ x = 7!), a_j = 3, d_j = 1, b_{next j} ≥ 10!
          have hu3 : 3 ^ (g j) % 16 = 3 := by simp [h1] at hm16; omega
          obtain ⟨ha3, hd1, h8eq⟩ := hcls.2.2.2.2 hb1 hu3
          have hg_ne1 : g j ≠ 1 := by
            intro hg1
            have hx := hx_eq j; rw [hb1, hg1] at hx; norm_num at hx
            exact hne7 j (by have := c.hx_ge3 j; omega)
          have hg5 : 5 ≤ g j := by omega
          set j1 := nextIdxW33 c.hm j
          rw [hx_eq j1] at h8eq
          -- 8 * 2^{b1} * 3^{g1} = 3 * (3^{g+2} + 5) ⇒ g1 = 1 and 2^{b1 + 3} = 3^{g+2} + 5!
          have h9_eq : 9 * 3 ^ (g j) = 3 ^ (g j + 2) := by
            rw [pow_add]; norm_num; ring
          rw [h9_eq] at h8eq
          have h8mul : 8 * (2 ^ (b j1) * 3 ^ (g j1)) = 2 ^ (b j1 + 3) * 3 ^ (g j1) := by
            rw [pow_add]; norm_num; ring
          rw [h8mul] at h8eq
          have hg1_eq1 : g j1 = 1 := by
            have h3L : 3 ∣ 2 ^ (b j1 + 3) * 3 ^ (g j1) := ⟨3 ^ (g j + 2) + 5, h8eq⟩
            have hg1_pos : 1 ≤ g j1 := by
              by_contra h0'; have : g j1 = 0 := by omega
              rw [this, pow_zero, mul_one] at h3L
              exact absurd (Nat.prime_three.dvd_of_dvd_pow h3L) (by decide)
            by_contra hne1
            have h9L : 9 ∣ 2 ^ (b j1 + 3) * 3 ^ (g j1) :=
              dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega : 2 ≤ g j1)) _
            rw [h8eq] at h9L
            have h3R : 3 ∣ 3 ^ (g j + 2) + 5 := by obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
            have h3g : 3 ∣ 3 ^ (g j + 2) := dvd_pow_self 3 (by omega)
            exact absurd ((Nat.dvd_add_right h3g).mp h3R) (by decide)
          rw [hg1_eq1, pow_one] at h8eq
          have h2pow : 2 ^ (b j1 + 3) = 3 ^ (g j + 2) + 5 := by omega
          have hbig : 2192 ≤ 2 ^ (b j1 + 3) := by
            have : 3 ^ 7 ≤ 3 ^ (g j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
            norm_num at this; omega
          have hb1_ge9 : 9 ≤ b j1 := by
            by_contra hlt9
            have : b j1 + 3 ≤ 11 := by omega
            have : 2 ^ (b j1 + 3) ≤ 2048 := calc 2 ^ (b j1 + 3) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) this
              _ = 2048 := by decide
            omega
          have hb1_even : b j1 % 2 = 0 := by
            have hmod3 : 2 ^ (b j1 + 3) % 3 = 2 := by
              rw [h2pow]
              have h3g : 3 ∣ 3 ^ (g j + 2) := dvd_pow_self 3 (by omega)
              obtain ⟨k, hk⟩ := h3g; rw [hk]; omega
            have hnot_ev : ¬((b j1 + 3) % 2 = 0) := fun h => by
              have := (two_pow_mod3_eq_one_iff_even_w33 (b j1 + 3)).mpr h; omega
            omega
          have hb1_ge10 : 10 ≤ b j1 := by omega
          dsimp only [Φ]; rw [ha3, hd1, hb1]; change 9 + 0 ≤ 4 + min (b j1 / 2) 5; omega
        · -- g j % 4 = 2 ⇒ 3^{g j} % 8 = 1 ⇒ a_j = 2, d_j ≥ 2!
          have hu1 : 3 ^ (g j) % 8 = 1 := by simp [h2] at hm16; omega
          obtain ⟨ha2, hd2⟩ := hcls.2.2.1 hb1 hu1
          dsimp only [Φ]; rw [ha2, hb1]; omega
        · -- g j % 4 = 3 ⇒ 3^{g j} % 16 = 11 ⇒ a_j = 3, d_j ≥ 2; if d_j = 2 then b_{next j} ≥ 6!
          have hu11 : 3 ^ (g j) % 16 = 11 := by simp [h3] at hm16; omega
          obtain ⟨ha3, hd2, hd2_eq⟩ := hcls.2.2.2.1 hb1 hu11
          by_cases hd3 : 3 ≤ c.d j
          · dsimp only [Φ]; rw [ha3, hb1]; omega
          · have hd_eq2 : c.d j = 2 := by omega
            have h16eq := hd2_eq hd_eq2
            set j1 := nextIdxW33 c.hm j
            rw [hx_eq j1] at h16eq
            have h27_eq : 27 * 3 ^ (g j) = 3 ^ (g j + 3) := by
              rw [pow_add]; norm_num; ring
            rw [h27_eq] at h16eq
            have h16mul : 16 * (2 ^ (b j1) * 3 ^ (g j1)) = 2 ^ (b j1 + 4) * 3 ^ (g j1) := by
              rw [pow_add]; norm_num; ring
            rw [h16mul] at h16eq
            have hg1_0 : g j1 = 0 := by
              by_contra hne0
              have h3L : 3 ∣ 2 ^ (b j1 + 4) * 3 ^ (g j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
              rw [h16eq] at h3L
              have : 3 ∣ 7 := (Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L
              exact absurd this (by decide)
            rw [hg1_0, pow_zero, mul_one] at h16eq
            have hbig : 736 ≤ 2 ^ (b j1 + 4) := by
              have hg3 : 3 ≤ g j := by omega
              have : 3 ^ 6 ≤ 3 ^ (g j + 3) := Nat.pow_le_pow_right (by decide) (by omega)
              norm_num at this; omega
            have hb1_ge6 : 6 ≤ b j1 := by
              by_contra hlt6
              have : b j1 + 4 ≤ 9 := by omega
              have : 2 ^ (b j1 + 4) ≤ 512 := calc 2 ^ (b j1 + 4) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) this
                _ = 512 := by decide
              omega
            dsimp only [Φ]; rw [ha3, hd_eq2, hb1]; change 9 + 0 ≤ 8 + min (b j1 / 2) 5; omega
  -- Sum 3*a_j + Φ(j) ≤ 4*d_j + Φ(next j) over Fin m ⇒ 3*K ≤ 4*B, contradicting 4*B < 3*K!
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hperm : ∑ j : Fin m, Φ (nextIdxW33 c.hm j) = ∑ j : Fin m, Φ j :=
    Fintype.sum_bijective (nextIdxW33 c.hm) (nextIdx_bijective_w33 c.hm) _ _ (fun _ => rfl)
  rw [hperm] at hsum
  have h4B := circuit_four_B_lt_three_K_w33 c
  dsimp only [circuitSumAW33, circuitSumDW33] at h4B
  omega

-- ============================================================================
-- §3. HEADLINE THEOREM 2 — ALL-PRIME `p ≥ 11` INFINITE VARYING-`D_j`
--     `{2, 3, p·ℤ}`-SMOOTH `(x_j - 1)` MOD-`8` (`D_j ≡ 1, 3 mod 8`) EXCLUSION
--     & ALL-POWERS (`∀ f_j ≥ 1`, EVEN & ODD!) COMPOSITE ODD `D ≡ 1, 3 (mod 8)`
--     (`gcd(D, 210) = 1`) KILL!
-- ============================================================================

/-- **HEADLINE THEOREM 2 — UNIVERSAL ALL-PRIME `p ≥ 11` INFINITE VARYING-`D_j`
`{2, 3, p·ℤ}`-SMOOTH `(x_j - 1)` MOD-`8` (`D_j ≡ 1, 3 mod 8`) EXCLUSION & ALL-POWERS
COMPOSITE ODD `D ≡ 1, 3 (mod 8)` (`gcd(D, 210) = 1`) KILL (100% ZERO-CENSUS!)**:
Exact mirror dual to Wave 32's `D ≡ 5, 7 (mod 8)` theorem on `x_j + 1`:
1. **Master All-Prime `p ≥ 11` Infinite Varying-`D_j` `(x_j - 1)` Kill**:
   For EVERY `m ≥ 1`, EVERY `c : MCircuitW33 m`, and EVERY prime `p ≥ 11`, NO `m`-circuit
   can have every valley satisfy `c.x j - 1 = 2^b · 3^g · D` with
   `p ∣ D ∧ (D % 8 = 1 ∨ D % 8 = 3) ∧ ¬(3 ∣ D)`!
2. **Complete Composite Odd `D ≡ 1, 3 (mod 8)` (`gcd(D, 210) = 1`) ALL-POWERS Kill**:
   For EVERY `m ≥ 1`, EVERY `c : MCircuitW33 m`, and EVERY odd `D ≡ 1, 3 (mod 8)` with
   `¬(3 ∣ D) ∧ ¬(5 ∣ D) ∧ ¬(7 ∣ D)` (prime OR composite!), NO `m`-circuit can have every
   valley satisfy `∃ b g f, 1 ≤ f ∧ c.x j - 1 = 2^b · 3^g · D^f` (ARBITRARY `f ≥ 1`, EVEN & ODD!).
3. **Sharp `p = 5` & `p = 7` One-Step Exclusions** (`p ≥ 7 ⇒` no `b = 1, u % 16 = 3` step;
   `p ≠ 7, 5 ≤ p ⇒` no `b = 1, u % 16 = 11, d = 2` step) + **Universal `4 ∣ (x_j - 1)` All-Valley Kill**! -/
theorem universal_zero_census_dual_one_three_mod8_all_prime_ge11_minus_one_exclusion :
    -- (1) Master All-Prime p ≥ 11 Infinite Varying-D_j (x_j - 1) Kill
    (∀ {m : ℕ} (c : MCircuitW33 m) {p : ℕ}, p.Prime → 11 ≤ p →
      ¬(∀ j : Fin m, ∃ b g D : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g * D ∧
        p ∣ D ∧ (D % 8 = 1 ∨ D % 8 = 3) ∧ ¬(3 ∣ D))) ∧
    -- (2) Complete Composite Odd D ≡ 1, 3 (mod 8) (gcd(D, 210) = 1) ALL-POWERS (∀ f ≥ 1) Kill
    (∀ {m : ℕ} (c : MCircuitW33 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) →
      ¬(3 ∣ D) → ¬(5 ∣ D) → ¬(7 ∣ D) →
      ¬(∀ j : Fin m, ∃ b g f : ℕ, 1 ≤ f ∧ c.x j - 1 = 2 ^ b * 3 ^ g * D ^ f)) ∧
    -- (3) Sharp p ≥ 7 / p ≠ 7 One-Step Non-Persistence & Universal 4 ∣ (x_j - 1) Kill
    (∀ {m : ℕ} (c : MCircuitW33 m) (j : Fin m) {p b u : ℕ}, p.Prime → 1 ≤ b → u % 2 = 1 →
      p ∣ u → p ∣ c.x (nextIdxW33 c.hm j) - 1 → c.x j - 1 = 2 ^ b * u →
      (7 ≤ p → ¬(b = 1 ∧ u % 16 = 3)) ∧
      (5 ≤ p → p ≠ 7 → ¬(b = 1 ∧ u % 16 = 11 ∧ c.d j = 2))) ∧
    (∀ {m : ℕ} (c : MCircuitW33 m), ¬(∀ j : Fin m, 4 ∣ c.x j - 1)) := by
  have hstep_excl : ∀ {m : ℕ} (c : MCircuitW33 m) (j : Fin m) {p b u : ℕ},
      p.Prime → 1 ≤ b → u % 2 = 1 → p ∣ u → p ∣ c.x (nextIdxW33 c.hm j) - 1 →
      c.x j - 1 = 2 ^ b * u →
      (7 ≤ p → ¬(b = 1 ∧ u % 16 = 3)) ∧
      (5 ≤ p → p ≠ 7 → ¬(b = 1 ∧ u % 16 = 11 ∧ c.d j = 2)) := by
    intro m c j p b u hp hb1 hu_odd hpu hpnx hxj
    have hcls := minus_one_mod8_step_class_w33 c j hb1 hu_odd hxj
    constructor
    · rintro hp7 ⟨hb1', hu3⟩
      obtain ⟨_, _, h8eq⟩ := hcls.2.2.2.2 hb1' hu3
      have hp_rhs : p ∣ 3 * (9 * u + 5) := h8eq ▸ dvd_mul_of_dvd_right hpnx 8
      have hp_27u : p ∣ 27 * u + 15 := by convert hp_rhs using 1; ring
      have hp_15 : p ∣ 15 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpu 27)).mp hp_27u
      have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hp_15
      have hne7 : p ≠ 7 := fun h => by subst h; exact absurd hp_15 (by decide)
      have hne11 : p ≠ 11 := fun h => by subst h; exact absurd hp_15 (by decide)
      have hne13 : p ≠ 13 := fun h => by subst h; exact absurd hp_15 (by decide)
      have hne8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
      have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
      have hne10 : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
      have hne12 : p ≠ 12 := fun h => by subst h; exact absurd hp (by decide)
      have hne14 : p ≠ 14 := fun h => by subst h; exact absurd hp (by decide)
      have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hp (by decide)
      omega
    · rintro hp5 hpne7 ⟨hb1', hu11, hd2⟩
      obtain ⟨_, _, h16eq⟩ := hcls.2.2.2.1 hb1' hu11
      have h16 := h16eq hd2
      have hp_rhs : p ∣ 27 * u + 7 := h16 ▸ dvd_mul_of_dvd_right hpnx 16
      have hp_7 : p ∣ 7 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpu 27)).mp hp_rhs
      have := Nat.le_of_dvd (by decide) hp_7
      have hne5 : p ≠ 5 := fun h => by subst h; exact absurd hp_7 (by decide)
      have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
      omega
  have h1 : ∀ {m : ℕ} (c : MCircuitW33 m) {p : ℕ}, p.Prime → 11 ≤ p →
      ¬(∀ j : Fin m, ∃ b g D : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g * D ∧
        p ∣ D ∧ (D % 8 = 1 ∨ D % 8 = 3) ∧ ¬(3 ∣ D)) := by
    intro m c p hp hp11 hall
    choose b g D hx_eq hpD hD13 h3nD using hall
    have hpt : ∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j := by
      intro j
      set u := 3 ^ (g j) * D j
      have hu_mod8 : u % 8 = 1 ∨ u % 8 = 3 := by
        have h3m := three_pow_mod16_w33 (g j)
        have h3_13 : 3 ^ (g j) % 8 = 1 ∨ 3 ^ (g j) % 8 = 3 := by
          have h4 : g j % 4 = 0 ∨ g j % 4 = 1 ∨ g j % 4 = 2 ∨ g j % 4 = 3 := by omega
          rcases h4 with h | h | h | h <;> simp [h] at h3m <;> omega
        have hmul : u % 8 = ((3 ^ (g j) % 8) * (D j % 8)) % 8 := Nat.mul_mod _ _ 8
        rcases h3_13 with ha | ha <;> rcases hD13 j with hb | hb <;> rw [ha, hb] at hmul <;> omega
      have hu_odd : u % 2 = 1 := by omega
      have hxj : c.x j - 1 = 2 ^ (b j) * u := by rw [hx_eq j]; dsimp only [u]; ring
      have hb1 : 1 ≤ b j := by
        by_contra h0; have hb0 : b j = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hxj
        have := c.hx_odd j; have := c.hx_ge3 j; omega
      have hpu : p ∣ u := dvd_mul_of_dvd_right (hpD j) _
      have hpnx : p ∣ c.x (nextIdxW33 c.hm j) - 1 := by
        rw [hx_eq (nextIdxW33 c.hm j)]; exact dvd_mul_of_dvd_right (hpD (nextIdxW33 c.hm j)) _
      have hcls := minus_one_mod8_step_class_w33 c j hb1 hu_odd hxj
      have hexcl := hstep_excl c j hp hb1 hu_odd hpu hpnx hxj
      by_cases hb3 : 3 ≤ b j
      · obtain ⟨ha1, hd1, _⟩ := hcls.1 hb3; omega
      · by_cases hb2 : b j = 2
        · obtain ⟨ha1, hd2⟩ := hcls.2.1 hb2; omega
        · have hb_eq1 : b j = 1 := by omega
          rcases hu_mod8 with hu1 | hu3
          · obtain ⟨ha2, hd2⟩ := hcls.2.2.1 hb_eq1 hu1; omega
          · have hu16 : u % 16 = 3 ∨ u % 16 = 11 := by omega
            rcases hu16 with hu16_3 | hu16_11
            · exact absurd ⟨hb_eq1, hu16_3⟩ (hexcl.1 (by omega))
            · obtain ⟨ha3, hd2, _⟩ := hcls.2.2.2.1 hb_eq1 hu16_11
              have hd_ne2 : c.d j ≠ 2 := fun h2 => hexcl.2 (by omega) (by omega) ⟨hb_eq1, hu16_11, h2⟩
              omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have h4B := circuit_four_B_lt_three_K_w33 c
    dsimp only [circuitSumAW33, circuitSumDW33] at h4B
    omega
  have h2 : ∀ {m : ℕ} (c : MCircuitW33 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) →
      ¬(3 ∣ D) → ¬(5 ∣ D) → ¬(7 ∣ D) →
      ¬(∀ j : Fin m, ∃ b g f : ℕ, 1 ≤ f ∧ c.x j - 1 = 2 ^ b * 3 ^ g * D ^ f) := by
    intro m c D hD13 h3nD h5nD h7nD hall
    have hD_ne1 : D ≠ 1 := by
      intro h1; subst h1
      exact universal_zero_census_dual_two_three_smooth_minus_one_valley_exclusion c (fun j => by
        obtain ⟨b, g, f, _, hx⟩ := hall j
        exact ⟨b, g, by simpa using hx⟩)
    set p := D.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpD : p ∣ D := Nat.minFac_dvd D
    have hp11 : 11 ≤ p := by
      have hge2 := hp.two_le
      have hne2 : p ≠ 2 := fun h => by rw [h] at hpD; omega
      have hne3 : p ≠ 3 := fun h => by rw [h] at hpD; exact h3nD hpD
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne5 : p ≠ 5 := fun h => by rw [h] at hpD; exact h5nD hpD
      have hne6 : p ≠ 6 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne7 : p ≠ 7 := fun h => by rw [h] at hpD; exact h7nD hpD
      have hne8 : p ≠ 8 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne9 : p ≠ 9 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne10 : p ≠ 10 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hpow13 : ∀ f : ℕ, D ^ f % 8 = 1 ∨ D ^ f % 8 = 3 := by
      intro f
      induction f with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with ha | ha <;> rcases hD13 with hb | hb <;> rw [ha, hb] <;> decide
    apply h1 c hp hp11
    intro j
    obtain ⟨b, g, f, hf1, hx⟩ := hall j
    exact ⟨b, g, D ^ f, hx, dvd_trans hpD (dvd_pow_self D (by omega)), hpow13 f,
      fun h3f => h3nD (Nat.prime_three.dvd_of_dvd_pow h3f)⟩
  have h4 : ∀ {m : ℕ} (c : MCircuitW33 m), ¬(∀ j : Fin m, 4 ∣ c.x j - 1) := by
    intro m c hall4
    have ha1 : ∀ j : Fin m, c.a j = 1 := by
      intro j
      by_contra hne1
      have h4p : 4 ∣ c.x j + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) (c.hx_dvd j)
      obtain ⟨r, hr⟩ := hall4 j; obtain ⟨s, hs⟩ := h4p; have := c.hx_ge3 j; omega
    have hK_le_B : circuitSumAW33 c ≤ circuitSumDW33 c :=
      Finset.sum_le_sum (fun j _ => by rw [ha1 j]; exact c.hd_pos j)
    have h4B := circuit_four_B_lt_three_K_w33 c
    omega
  exact ⟨h1, h2, hstep_excl, h4⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 3 — UNIVERSAL DUAL `3`-ADIC `v_3(x_j - 1)` LAW,
--     `d_j = 1` MOD-`9` `IFF`, `3^{a_j + e_j} ∣ (2^{d_j} · x_{next j} + 1)`,
--     & SHARP ALL-VALLEY `3^r ∣ (x_j ± 1)` LOCKS (ZERO SMOOTHNESS!)
-- ============================================================================

private lemma v3_three_pow_mul_valleyQuot_w33 {m : ℕ} (c : MCircuitW33 m) (j : Fin m) :
    (3 ^ (c.a j) * valleyQuotW33 c j).factorization 3 = c.a j + valleyV3W33 c j := by
  have hv := valley_eq_w33 c j
  have hq_pos := valleyQuot_pos_w33 c j
  have hq_v3 : (valleyQuotW33 c j).factorization 3 = valleyV3W33 c j := by
    dsimp only [valleyV3W33]
    rw [← hv, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, hq_v3]

/-- **HEADLINE THEOREM 3 — UNIVERSAL DUAL `3`-ADIC `v_3(x_j - 1)` LAW, `d_j = 1`
MOD-`9` `IFF`, `3^{a_j + e_j} ∣ (2^{d_j} · x_{next j} + 1)` CONGRUENCE, & ALL-VALLEY
`3^r ∣ (x_j ± 1)` LOCKS (`∀ m ≥ 1`, `∀ r ≥ 1`, ZERO SMOOTHNESS!)**:
For EVERY `m ≥ 1` and EVERY nontrivial positive integer `3x + 1` `m`-circuit `c`:
1. **Exact `3`-Adic Valley Congruence**:
   `3^{a_j + e_j} ∣ (2^{d_j} · x_{next j} + 1)` and `3^{a_j + e_j} ≤ 2^{d_j} · x_{next j} + 1`.
2. **Exact Dual Parity–Mod-`3` `IFF`**:
   `(d_j % 2 = 1 ↔ 3 ∣ x_{next j} - 1) ∧ (d_j % 2 = 1 ↔ x_{next j} % 3 = 1) ∧ (d_j % 2 = 0 ↔ v_3(x_{next j} - 1) = 0)`.
3. **Exact `d_j = 1` Mod-`9` `IFF` & `a_j + e_j ≥ 2` Rigidity**:
   `d_j = 1 → (9 ∣ x_{next j} - 1 ↔ a_j = 1 ∧ e_j = 0) ∧ (2 ≤ a_j + e_j → v_3(x_{next j} - 1) = 1)`.
4. **Exact Non-Resonance `v_3(x_{next j} - 1)` Law & Resonance Divisibility (`∀` odd `d_j`)**:
   - `a_j + e_j ≠ 1 + v_3(d_j) → v_3(x_{next j} - 1) = min(a_j + e_j, 1 + v_3(d_j))`,
   - `1 + v_3(d_j) < v_3(x_{next j} - 1) → a_j + e_j = 1 + v_3(d_j) ∧ 3^{a_j + e_j - 1} ∣ d_j`.
5. **Exact `d_j = 1` Everywhere Mod-`9` Density Law**:
   `(∀ j, d_j = 1) → #{x_j % 9 = 1} = #{a_j = 1} ∧ m < 4 · #{x_j % 9 = 1} ∧ ¬(∀ j, 9 ∣ x_j - 1)`.
6. **Universal All-Valley `3^r ∣ (x_j + 1)` & `3^r ∣ (x_j - 1)` Locks (`∀ r ≥ 1`)**:
   - Plus lock: `(∀ j, 3^r ∣ x_j + 1) → (∀ j, 2 · 3^{r-1} ∣ d_j) ∧ 8 · 3^{r-1} · m < 3 K`;
   - Minus lock: `(∀ j, 3^r ∣ x_j - 1) → (∀ j, d_j % 2 = 1) ∧ (∀ j, r ≤ a_j → 3^{r-1} ∣ d_j)`,
     and for `r = 2`: `(∀ j, 9 ∣ x_j - 1) → ∃ j, 3 ∣ d_j ∧ d_j % 2 = 1`. -/
theorem universal_zero_census_dual_three_adic_minus_one_law_and_three_pow_r_locks
    {m : ℕ} (c : MCircuitW33 m) :
    -- (1) Exact 3-adic valley congruence
    (∀ j : Fin m,
      3 ^ (c.a j + valleyV3W33 c j) ∣ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1 ∧
      3 ^ (c.a j + valleyV3W33 c j) ≤ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1) ∧
    -- (2) Exact dual parity-mod-3 IFF for x_{next j} - 1
    (∀ j : Fin m,
      (c.d j % 2 = 1 ↔ 3 ∣ c.x (nextIdxW33 c.hm j) - 1) ∧
      (c.d j % 2 = 1 ↔ c.x (nextIdxW33 c.hm j) % 3 = 1) ∧
      (c.d j % 2 = 0 ↔ valleyMinusV3W33 c (nextIdxW33 c.hm j) = 0)) ∧
    -- (3) Exact d_j = 1 mod-9 IFF & a_j + e_j ≥ 2 rigidity
    (∀ j : Fin m, c.d j = 1 →
      (9 ∣ c.x (nextIdxW33 c.hm j) - 1 ↔ c.a j = 1 ∧ valleyV3W33 c j = 0) ∧
      (2 ≤ c.a j + valleyV3W33 c j → valleyMinusV3W33 c (nextIdxW33 c.hm j) = 1)) ∧
    -- (4) Exact non-resonance v_3(x_{next j} - 1) law & resonance divisibility (odd d_j)
    (∀ j : Fin m, c.d j % 2 = 1 →
      (c.a j + valleyV3W33 c j ≠ 1 + (c.d j).factorization 3 →
        valleyMinusV3W33 c (nextIdxW33 c.hm j) = min (c.a j + valleyV3W33 c j) (1 + (c.d j).factorization 3)) ∧
      (1 + (c.d j).factorization 3 < valleyMinusV3W33 c (nextIdxW33 c.hm j) →
        c.a j + valleyV3W33 c j = 1 + (c.d j).factorization 3 ∧
        3 ^ (c.a j + valleyV3W33 c j - 1) ∣ c.d j)) ∧
    -- (5) Exact d_j = 1 everywhere mod-9 density law
    ((∀ j : Fin m, c.d j = 1) →
      (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card =
        (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card ∧
      m < 4 * (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card ∧
      ¬(∀ j : Fin m, 9 ∣ c.x j - 1)) ∧
    -- (6) Universal all-valley 3^r ∣ (x_j + 1) & 3^r ∣ (x_j - 1) locks (∀ r ≥ 1)
    (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
      (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j) ∧ 8 * 3 ^ (r - 1) * m < 3 * circuitSumAW33 c) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1) →
      (∀ j : Fin m, c.d j % 2 = 1) ∧ (∀ j : Fin m, r ≤ c.a j → 3 ^ (r - 1) ∣ c.d j)) ∧
    ((∀ j : Fin m, 9 ∣ c.x j - 1) → ∃ j : Fin m, 3 ∣ c.d j ∧ c.d j % 2 = 1) ∧
    -- (7) Unified Global 3-Adic Ultrametric Weight Bound ([LP2B] + Minus-One Dual!)
    ((∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0),
        2 * 3 ^ (min (c.a j + valleyV3W33 c j) (valleyV3W33 c (nextIdxW33 c.hm j)) - 1)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1),
        3 ^ (min (c.a j + valleyV3W33 c j) (valleyMinusV3W33 c (nextIdxW33 c.hm j)) - 1)) ≤
      circuitSumDW33 c) := by
  -- (1) Exact 3-adic valley congruence
  have h1 : ∀ j : Fin m,
      3 ^ (c.a j + valleyV3W33 c j) ∣ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1 ∧
      3 ^ (c.a j + valleyV3W33 c j) ≤ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1 := by
    intro j
    have hs := valley_q_step_w33 c j
    have h1_le : 1 ≤ 3 ^ (c.a j) * valleyQuotW33 c j :=
      Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c j))
    have heq : 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1 = 3 ^ (c.a j) * valleyQuotW33 c j := by omega
    have hv := v3_three_pow_mul_valleyQuot_w33 c j
    have hdvd : 3 ^ (c.a j + valleyV3W33 c j) ∣ 3 ^ (c.a j) * valleyQuotW33 c j := by
      rw [← hv]; exact Nat.ordProj_dvd _ 3
    rw [← heq] at hdvd
    exact ⟨hdvd, Nat.le_of_dvd (by positivity) hdvd⟩
  -- (2) Exact dual parity-mod-3 IFF for x_{next j} - 1
  have h2 : ∀ j : Fin m,
      (c.d j % 2 = 1 ↔ 3 ∣ c.x (nextIdxW33 c.hm j) - 1) ∧
      (c.d j % 2 = 1 ↔ c.x (nextIdxW33 c.hm j) % 3 = 1) ∧
      (c.d j % 2 = 0 ↔ valleyMinusV3W33 c (nextIdxW33 c.hm j) = 0) := by
    intro j
    have hsub := valley_q_step_sub_one_w33 c j
    have h3n_dvd : 3 ∣ 3 ^ (c.a j) * valleyQuotW33 c j :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _
    have hcop23 : Nat.Coprime (2 ^ (c.d j)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hiff_div : c.d j % 2 = 1 ↔ 3 ∣ c.x (nextIdxW33 c.hm j) - 1 := by
      constructor
      · intro hodd
        have h3_2dp1 : 3 ∣ 2 ^ (c.d j) + 1 := by
          have hnot1 : 2 ^ (c.d j) % 3 ≠ 1 := by
            rw [ne_eq, two_pow_mod3_eq_one_iff_even_w33]; omega
          have hnd3 : ¬(3 ∣ 2 ^ (c.d j)) := fun h =>
            absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
          omega
        have h3L : 3 ∣ 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1) :=
          (Nat.dvd_add_left h3_2dp1).mp (hsub.symm ▸ h3n_dvd)
        exact hcop23.symm.dvd_of_dvd_mul_left h3L
      · intro h3x
        have h3_2dp1 : 3 ∣ 2 ^ (c.d j) + 1 :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right h3x _)).mp (hsub.symm ▸ h3n_dvd)
        have hnot_ev : ¬(c.d j % 2 = 0) := fun hev => by
          have := (two_pow_mod3_eq_one_iff_even_w33 (c.d j)).mpr hev; omega
        omega
    have hnd3 := circuit_three_not_dvd_x_w33 c (nextIdxW33 c.hm j)
    have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
    have hiff_mod : c.d j % 2 = 1 ↔ c.x (nextIdxW33 c.hm j) % 3 = 1 := by
      rw [hiff_div]; constructor <;> intro h <;> omega
    have hiff_v3 : c.d j % 2 = 0 ↔ valleyMinusV3W33 c (nextIdxW33 c.hm j) = 0 := by
      constructor
      · intro hev
        have hnd : ¬(3 ∣ c.x (nextIdxW33 c.hm j) - 1) := fun h => by
          have := hiff_div.mpr h; omega
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      · intro hv0
        by_contra hne0
        have h3x : 3 ∣ c.x (nextIdxW33 c.hm j) - 1 := hiff_div.mp (by omega)
        have hpos : 1 ≤ valleyMinusV3W33 c (nextIdxW33 c.hm j) :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3x
        omega
    exact ⟨hiff_div, hiff_mod, hiff_v3⟩
  -- (3) Exact d_j = 1 mod-9 IFF & a_j + e_j ≥ 2 rigidity
  have h3 : ∀ j : Fin m, c.d j = 1 →
      (9 ∣ c.x (nextIdxW33 c.hm j) - 1 ↔ c.a j = 1 ∧ valleyV3W33 c j = 0) ∧
      (2 ≤ c.a j + valleyV3W33 c j → valleyMinusV3W33 c (nextIdxW33 c.hm j) = 1) := by
    intro j hd1
    have hsub := valley_q_step_sub_one_w33 c j; rw [hd1, pow_one] at hsub
    have hiff9 : 9 ∣ c.x (nextIdxW33 c.hm j) - 1 ↔ c.a j = 1 ∧ valleyV3W33 c j = 0 := by
      constructor
      · intro h9x
        have h9n : ¬(9 ∣ 3 ^ (c.a j) * valleyQuotW33 c j) := by
          intro h9R
          have h9_3 : 9 ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h9x 2)).mp (hsub.symm ▸ h9R)
          exact absurd h9_3 (by decide)
        have hv := v3_three_pow_mul_valleyQuot_w33 c j
        have hlt2 : c.a j + valleyV3W33 c j < 2 := by
          by_contra hge2
          have h9R : 3 ^ 2 ∣ 3 ^ (c.a j) * valleyQuotW33 c j :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three
              (ne_of_gt (Nat.mul_pos (by positivity) (valleyQuot_pos_w33 c j)))).mpr (by omega)
          exact h9n h9R
        have := c.ha_pos j; omega
      · rintro ⟨ha1, he0⟩
        rw [ha1, pow_one] at hsub
        have hv := valley_eq_w33 c j; rw [ha1, pow_one] at hv
        have hq_nd3 : ¬(3 ∣ valleyQuotW33 c j) := by
          intro h3q
          have h3x1 : 3 ∣ c.x j + 1 := by rw [← hv]; exact dvd_mul_of_dvd_right h3q 2
          have hpos : 1 ≤ valleyV3W33 c j :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3x1
          omega
        have hx_nd3 := circuit_three_not_dvd_x_w33 c j
        have hq_mod3 : valleyQuotW33 c j % 3 = 1 := by omega
        have h9_2x : 9 ∣ 2 * (c.x (nextIdxW33 c.hm j) - 1) := by omega
        exact (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9_2x
    refine ⟨hiff9, ?_⟩
    intro hge2
    have h3x : 3 ∣ c.x (nextIdxW33 c.hm j) - 1 := (h2 j).1.mp (by omega)
    have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
    have hge1 : 1 ≤ valleyMinusV3W33 c (nextIdxW33 c.hm j) :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3x
    have h9nx : ¬(9 ∣ c.x (nextIdxW33 c.hm j) - 1) := fun h => by
      have := hiff9.mp h; omega
    have hle1 : valleyMinusV3W33 c (nextIdxW33 c.hm j) ≤ 1 := by
      by_contra hgt
      dsimp only [valleyMinusV3W33] at hgt
      have h9 : 3 ^ 2 ∣ c.x (nextIdxW33 c.hm j) - 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
      exact h9nx h9
    omega
  -- (4) Exact non-resonance v_3(x_{next j} - 1) law & resonance divisibility (odd d_j)
  have h4 : ∀ j : Fin m, c.d j % 2 = 1 →
      (c.a j + valleyV3W33 c j ≠ 1 + (c.d j).factorization 3 →
        valleyMinusV3W33 c (nextIdxW33 c.hm j) = min (c.a j + valleyV3W33 c j) (1 + (c.d j).factorization 3)) ∧
      (1 + (c.d j).factorization 3 < valleyMinusV3W33 c (nextIdxW33 c.hm j) →
        c.a j + valleyV3W33 c j = 1 + (c.d j).factorization 3 ∧
        3 ^ (c.a j + valleyV3W33 c j - 1) ∣ c.d j) := by
    intro j hodd
    have hsub := valley_q_step_sub_one_w33 c j
    have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
    have hv_s : (2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1)).factorization 3 =
        valleyMinusV3W33 c (nextIdxW33 c.hm j) := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add]; rfl
    have hv_a := v3_three_pow_mul_valleyQuot_w33 c j
    have hv_b := three_adic_lte_two_pow_add_one_w33 (c.hd_pos j) hodd
    have hnonres : c.a j + valleyV3W33 c j ≠ 1 + (c.d j).factorization 3 →
        valleyMinusV3W33 c (nextIdxW33 c.hm j) = min (c.a j + valleyV3W33 c j) (1 + (c.d j).factorization 3) := by
      intro hne
      have hne' : (3 ^ (c.a j) * valleyQuotW33 c j).factorization 3 ≠ (2 ^ (c.d j) + 1).factorization 3 := by
        rw [hv_a, hv_b]; exact hne
      have hmin := factorization_left_of_add_eq_of_ne_w33 Nat.prime_three
        (ne_of_gt (Nat.mul_pos (by positivity) (by omega))) (by positivity) hsub hne'
      rw [hv_s, hv_a, hv_b] at hmin
      exact hmin
    refine ⟨hnonres, ?_⟩
    intro hgt
    have heq : c.a j + valleyV3W33 c j = 1 + (c.d j).factorization 3 := by
      by_contra hne
      have := hnonres hne
      have : min (c.a j + valleyV3W33 c j) (1 + (c.d j).factorization 3) ≤ 1 + (c.d j).factorization 3 :=
        min_le_right _ _
      omega
    have h3r : 3 ^ (c.a j + valleyV3W33 c j - 1) ∣ c.d j := by
      have : c.a j + valleyV3W33 c j - 1 = (c.d j).factorization 3 := by omega
      rw [this]; exact Nat.ordProj_dvd (c.d j) 3
    exact ⟨heq, h3r⟩
  -- (5) Exact d_j = 1 everywhere mod-9 density law
  have h5 : (∀ j : Fin m, c.d j = 1) →
      (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card =
        (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card ∧
      m < 4 * (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card ∧
      ¬(∀ j : Fin m, 9 ∣ c.x j - 1) := by
    intro hd1
    have he0 : ∀ j : Fin m, valleyV3W33 c j = 0 := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective_w33 c.hm).surjective j
      have h3m : 3 ∣ c.x (nextIdxW33 c.hm i) - 1 := (h2 i).1.mp (by rw [hd1 i])
      have hx3 := c.hx_ge3 (nextIdxW33 c.hm i)
      exact Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(3 ∣ c.x (nextIdxW33 c.hm i) + 1))
    have hcard_eq : (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card =
        (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card := by
      have hiff : ∀ j : Fin m, c.x (nextIdxW33 c.hm j) % 9 = 1 ↔ c.a j = 1 := by
        intro j
        have h9 := (h3 j (hd1 j)).1
        have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
        have hmod9 : c.x (nextIdxW33 c.hm j) % 9 = 1 ↔ 9 ∣ c.x (nextIdxW33 c.hm j) - 1 := by
          constructor <;> intro h <;> omega
        rw [hmod9, h9]; simp [he0 j]
      have hsum1 : (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card =
          ∑ j : Fin m, if c.x (nextIdxW33 c.hm j) % 9 = 1 then (1 : ℕ) else 0 := by
        have hperm : ∑ j : Fin m, (if c.x (nextIdxW33 c.hm j) % 9 = 1 then (1 : ℕ) else 0) =
            ∑ j : Fin m, (if c.x j % 9 = 1 then (1 : ℕ) else 0) :=
          Fintype.sum_bijective (nextIdxW33 c.hm) (nextIdx_bijective_w33 c.hm) _ _ (fun _ => rfl)
        rw [hperm, Finset.sum_boole, Nat.cast_id]
      rw [hsum1]
      calc ∑ j : Fin m, (if c.x (nextIdxW33 c.hm j) % 9 = 1 then (1 : ℕ) else 0)
          = ∑ j : Fin m, (if c.a j = 1 then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun j _ => by simp [hiff j])
        _ = (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
    have hB : circuitSumDW33 c = m := by
      dsimp only [circuitSumDW33]
      calc ∑ j : Fin m, c.d j = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => hd1 j)
        _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h4K_lt_7m : 4 * circuitSumAW33 c < 7 * m := by
      by_contra hge; exact seven_B_le_four_K_contradiction_w33 c (by omega)
    set A1 := Finset.univ.filter (fun j : Fin m => c.a j = 1)
    have hA_lower : 2 * m ≤ circuitSumAW33 c + A1.card := by
      have hpt : ∀ j : Fin m, 2 ≤ c.a j + (if c.a j = 1 then 1 else 0) := by
        intro j; have := c.ha_pos j; split_ifs <;> omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
        Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
      exact hsum
    have hnot_all9 : ¬(∀ j : Fin m, 9 ∣ c.x j - 1) := by
      intro hall9
      have hall_a1 : ∀ j : Fin m, c.a j = 1 := fun j => ((h3 j (hd1 j)).1.mp (hall9 (nextIdxW33 c.hm j))).1
      have hK : circuitSumAW33 c = m := by
        dsimp only [circuitSumAW33]
        calc ∑ j : Fin m, c.a j = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => hall_a1 j)
          _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have h4B := circuit_four_B_lt_three_K_w33 c; omega
    exact ⟨hcard_eq, by rw [hcard_eq]; omega, hnot_all9⟩
  -- (6a) Universal all-valley 3^r ∣ (x_j + 1) lock (∀ r ≥ 1)
  have h6p : ∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
      (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j) ∧ 8 * 3 ^ (r - 1) * m < 3 * circuitSumAW33 c := by
    intro r hr hall
    have h23 : ∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j := by
      intro j
      have h3r_j : 3 ^ r ∣ c.x j + 1 := hall j
      have h3r_nx : 3 ^ r ∣ c.x (nextIdxW33 c.hm j) + 1 := hall (nextIdxW33 c.hm j)
      have hej : r ≤ valleyV3W33 c j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3r_j
      have hadd := valley_q_step_add_one_w33 c j
      have h3r_term : 3 ^ r ∣ 3 ^ (c.a j) * valleyQuotW33 c j := by
        have hv := v3_three_pow_mul_valleyQuot_w33 c j
        have hpos := Nat.mul_pos (by positivity : 0 < 3 ^ (c.a j)) (valleyQuot_pos_w33 c j)
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (ne_of_gt hpos)).mpr (by omega)
      have h3r_lhs : 3 ^ r ∣ 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) + 1) := dvd_mul_of_dvd_right h3r_nx _
      have h3r_2d : 3 ^ r ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3r_term).mp (hadd ▸ h3r_lhs)
      have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 := dvd_trans (Nat.pow_dvd_pow 3 hr) (by simpa using h3r_2d)
      have h2d1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      have hdev : c.d j % 2 = 0 := (two_pow_mod3_eq_one_iff_even_w33 (c.d j)).mp (by omega)
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hlte := three_adic_lte_two_pow_sub_one_w33 (c.d j) hd2 hdev
      have hr_le : r ≤ 1 + (c.d j).factorization 3 := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3r_2d
      have h3rm1 : 3 ^ (r - 1) ∣ c.d j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by have := c.hd_pos j; omega)).mpr (by omega)
      have hcop : Nat.Coprime 2 (3 ^ (r - 1)) := (by decide : Nat.Coprime 2 3).pow_right _
      exact hcop.mul_dvd_of_dvd_of_dvd (by omega) h3rm1
    have hB_ge : 2 * 3 ^ (r - 1) * m ≤ circuitSumDW33 c := by
      have hpt : ∀ j : Fin m, 2 * 3 ^ (r - 1) ≤ c.d j := fun j =>
        Nat.le_of_dvd (by have := c.hd_pos j; omega) (h23 j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4B := circuit_four_B_lt_three_K_w33 c
    exact ⟨h23, by nlinarith⟩
  -- (6b) Universal all-valley 3^r ∣ (x_j - 1) lock (∀ r ≥ 1)
  have h6m : ∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1) →
      (∀ j : Fin m, c.d j % 2 = 1) ∧ (∀ j : Fin m, r ≤ c.a j → 3 ^ (r - 1) ∣ c.d j) := by
    intro r hr hall
    have hodd : ∀ j : Fin m, c.d j % 2 = 1 := fun j =>
      (h2 j).1.mpr (dvd_trans (by simpa using Nat.pow_dvd_pow 3 hr) (hall (nextIdxW33 c.hm j)))
    refine ⟨hodd, ?_⟩
    intro j haj
    have hsub := valley_q_step_sub_one_w33 c j
    have h3r_lhs : 3 ^ r ∣ 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1) :=
      dvd_mul_of_dvd_right (hall (nextIdxW33 c.hm j)) _
    have h3r_rhs : 3 ^ r ∣ 3 ^ (c.a j) * valleyQuotW33 c j :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 haj) _
    have h3r_2dp1 : 3 ^ r ∣ 2 ^ (c.d j) + 1 := (Nat.dvd_add_right h3r_lhs).mp (hsub.symm ▸ h3r_rhs)
    have hlte := three_adic_lte_two_pow_add_one_w33 (c.hd_pos j) (hodd j)
    have hr_le : r ≤ 1 + (c.d j).factorization 3 := by
      rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h3r_2dp1
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by have := c.hd_pos j; omega)).mpr (by omega)
  have h6m2 : (∀ j : Fin m, 9 ∣ c.x j - 1) → ∃ j : Fin m, 3 ∣ c.d j ∧ c.d j % 2 = 1 := by
    intro hall9
    obtain ⟨hodd, hdiv⟩ := h6m 2 (by decide) (fun j => by simpa using hall9 j)
    have hex_a2 : ∃ j : Fin m, 2 ≤ c.a j := by
      by_contra hno
      have hall1 : ∀ j : Fin m, c.a j = 1 := fun j => by
        have := c.ha_pos j; by_contra hne1; exact hno ⟨j, by omega⟩
      have hK_le_B : circuitSumAW33 c ≤ circuitSumDW33 c :=
        Finset.sum_le_sum (fun j _ => by rw [hall1 j]; exact c.hd_pos j)
      have h4B := circuit_four_B_lt_three_K_w33 c; omega
    obtain ⟨j, hj2⟩ := hex_a2
    exact ⟨j, by simpa using hdiv j hj2, hodd j⟩
  -- (7) Unified Global 3-Adic Ultrametric Weight Bound ([LP2B] + Minus-One Dual!)
  have h7 :
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0),
        2 * 3 ^ (min (c.a j + valleyV3W33 c j) (valleyV3W33 c (nextIdxW33 c.hm j)) - 1)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1),
        3 ^ (min (c.a j + valleyV3W33 c j) (valleyMinusV3W33 c (nextIdxW33 c.hm j)) - 1)) ≤
      circuitSumDW33 c := by
    have hev_le : ∀ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0),
        2 * 3 ^ (min (c.a j + valleyV3W33 c j) (valleyV3W33 c (nextIdxW33 c.hm j)) - 1) ≤ c.d j := by
      intro j hj
      have hdev : c.d j % 2 = 0 := (Finset.mem_filter.mp hj).2
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      set k := min (c.a j + valleyV3W33 c j) (valleyV3W33 c (nextIdxW33 c.hm j))
      have hadd := valley_q_step_add_one_w33 c j
      have h3k_term : 3 ^ k ∣ 3 ^ (c.a j) * valleyQuotW33 c j := by
        have hv := v3_three_pow_mul_valleyQuot_w33 c j
        have hpos := Nat.mul_pos (by positivity : 0 < 3 ^ (c.a j)) (valleyQuot_pos_w33 c j)
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (ne_of_gt hpos)).mpr
          (by rw [hv]; exact min_le_left _ _)
      have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) + 1) :=
        dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
          (min_le_right _ _)) _
      have h3k_2d : 3 ^ k ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3k_term).mp (hadd ▸ h3k_lhs)
      have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hlte := three_adic_lte_two_pow_sub_one_w33 (c.d j) hd2 hdev
      have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3k_2d
      have h3km1 : 3 ^ (k - 1) ∣ c.d j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
      have hcop : Nat.Coprime 2 (3 ^ (k - 1)) := (by decide : Nat.Coprime 2 3).pow_right _
      exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd (by omega) h3km1)
    have hodd_le : ∀ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1),
        3 ^ (min (c.a j + valleyV3W33 c j) (valleyMinusV3W33 c (nextIdxW33 c.hm j)) - 1) ≤ c.d j := by
      intro j hj
      have hodd : c.d j % 2 = 1 := (Finset.mem_filter.mp hj).2
      set k := min (c.a j + valleyV3W33 c j) (valleyMinusV3W33 c (nextIdxW33 c.hm j))
      have hsub := valley_q_step_sub_one_w33 c j
      have h3k_rhs : 3 ^ k ∣ 3 ^ (c.a j) * valleyQuotW33 c j := by
        have hv := v3_three_pow_mul_valleyQuot_w33 c j
        have hpos := Nat.mul_pos (by positivity : 0 < 3 ^ (c.a j)) (valleyQuot_pos_w33 c j)
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (ne_of_gt hpos)).mpr
          (by rw [hv]; exact min_le_left _ _)
      have hx3 := c.hx_ge3 (nextIdxW33 c.hm j)
      have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW33 c.hm j) - 1) :=
        dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
          (min_le_right _ _)) _
      have h3k_2dp1 : 3 ^ k ∣ 2 ^ (c.d j) + 1 := (Nat.dvd_add_right h3k_lhs).mp (hsub.symm ▸ h3k_rhs)
      have hlte := three_adic_lte_two_pow_add_one_w33 (c.hd_pos j) hodd
      have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h3k_2dp1
      have h3km1 : 3 ^ (k - 1) ∣ c.d j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by have := c.hd_pos j; omega)).mpr (by omega)
      exact Nat.le_of_dvd (by have := c.hd_pos j; omega) h3km1
    have hsum1 := Finset.sum_le_sum hev_le
    have hsum2 := Finset.sum_le_sum hodd_le
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0))
        (Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro j hj0 hj1
      have h0 := (Finset.mem_filter.mp hj0).2; have h1' := (Finset.mem_filter.mp hj1).2; omega
    have hunion : Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0) ∪
        Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (by omega)
    have hB_split : (∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 0), c.d j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => c.d j % 2 = 1), c.d j) = circuitSumDW33 c := by
      rw [← Finset.sum_union hdisj, hunion]; rfl
    omega
  exact ⟨h1, h2, h3, h4, h5, h6p, h6m, h6m2, h7⟩

-- ============================================================================
-- §5. MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!) &
--     UNIFIED CAPSTONE MASTER
-- ============================================================================

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!)**:
1. **`ℤ_{(2)}` `1`-circuit `65/47`** (`a = 4, d = 3`): `65/47 - 1 = 2 · 3^2 / 47` (`{2, 3}`-smooth
   numerator of `x - 1`, AND `9 ∣ num(x - 1)` attaining sharp minimum `d = 3` odd of Headline 3!).
2. **`ℤ_{(2)}` `1`-circuit `211/13`** (`a = 5, d = 3`): `211/13 - 1 = 2 · 3^2 · 11 / 13`
   (`p = 11 ≡ 3 mod 8`, `gcd(11, 210) = 1`, falsifying Headline 2 over `ℤ_{(2)}`!).
3. **`ℤ_{(2)}` `1`-circuit `19171/13085`** (`a = 9, d = 6`): `19171/13085 + 1 = 2^9 · 3^2 · 7 / 13085`,
   `gcd(32256, 13085) = 1` — **EXACT UNIMPROVABLE SHARPNESS (`d = 6, a = 9`)** of Headline 3's
   `r = 2` all-valley `9 ∣ x_j + 1` lock (`6 ∣ d ∧ 8 m < K`)!
4. **Sharp `d = 1` mod-`9` `IFF` transition witnesses**: `13 → 19` (`a = 1, e = 0, d = 1`, `9 ∣ 19 - 1`)
   vs `7 → 13` (`a = 3, e = 0, d = 1`, `v_3(13 - 1) = 1`).
5. **Integral `3x - 1` `1`-circuit `{5, 7}`**: BOTH `5 - 1 = 2^2 · 3^0` and `7 - 1 = 2^1 · 3^1` are
   `{2, 3}`-smooth `(x - 1)` — directly falsifying Headline 1 on `3x - 1`!
6. **Integral `3x - 1` `2`-circuit `{17..91}`**: `17 - 1 = 2^4 · 3^0`, `41 - 1 = 2^3 · 5`.
7. **Integral `5x + 1` cycles `{1, 3}` & `{13, 33, 83}`**: `3 - 1 = 2`, `13 - 1 = 2^2 · 3`, `33 - 1 = 2^5`. -/
theorem wave33_mandatory_double_falsification :
    -- (1) Z_(2) 1-circuit 65/47 ({2,3}-smooth num(x-1) & sharp r=2 9 | num(x-1) at d=3)
    ((3 ^ 4 * (65 / 47 : ℚ) + (3 ^ 4 - 2 ^ 4)) / 2 ^ (4 + 3) = 65 / 47 ∧
      (65 / 47 : ℚ) - 1 = (2 ^ 1 * 3 ^ 2 : ℚ) / 47 ∧ Nat.gcd (2 ^ 1 * 3 ^ 2) 47 = 1) ∧
    -- (2) Z_(2) 1-circuit 211/13 (p = 11 ≡ 3 mod 8, gcd(11, 210) = 1)
    ((3 ^ 5 * (211 / 13 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 3) = 211 / 13 ∧
      (211 / 13 : ℚ) - 1 = (2 ^ 1 * 3 ^ 2 * 11 : ℚ) / 13 ∧
      Nat.gcd (2 ^ 1 * 3 ^ 2 * 11) 13 = 1 ∧ 11 % 8 = 3 ∧ Nat.gcd 11 210 = 1) ∧
    -- (3) Z_(2) 1-circuit 19171/13085 (EXACT unimprovable sharpness d = 6, a = 9 for 9 | x + 1!)
    ((3 ^ 9 * (19171 / 13085 : ℚ) + (3 ^ 9 - 2 ^ 9)) / 2 ^ (9 + 6) = 19171 / 13085 ∧
      (19171 / 13085 : ℚ) + 1 = (2 ^ 9 * 3 ^ 2 * 7 : ℚ) / 13085 ∧
      Nat.gcd (2 ^ 9 * 3 ^ 2 * 7) 13085 = 1 ∧ 6 ∣ 6 ∧ 8 * 1 < 9) ∧
    -- (4) Sharp d = 1 mod-9 IFF witnesses: 13 → 19 vs 7 → 13
    (13 + 1 = 2 ^ 1 * 7 ∧ 3 ^ 1 * 7 - 1 = 2 ^ 1 * 10 ∧
      25 + 1 = 2 ^ 1 * 13 ∧ 3 ^ 1 * 13 - 1 = 2 ^ 1 * 19 ∧ 9 ∣ 19 - 1 ∧
      7 + 1 = 2 ^ 3 * 1 ∧ 3 ^ 3 * 1 - 1 = 2 ^ 1 * 13 ∧ (13 - 1 : ℕ).factorization 3 = 1) ∧
    -- (5) Integral 3x - 1 1-circuit {5, 7}: BOTH 5 - 1 = 2^2 and 7 - 1 = 2*3 are {2, 3}-smooth!
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 5 - 1 = 2 ^ 2 * 3 ^ 0 ∧ 7 - 1 = 2 ^ 1 * 3 ^ 1) ∧
    -- (6) Integral 3x - 1 2-circuit {17..91}
    (3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17 ∧
      17 - 1 = 2 ^ 4 * 3 ^ 0 ∧ 41 - 1 = 2 ^ 3 * 5) ∧
    -- (7) Integral 5x + 1 cycles {1, 3} & {13, 33, 83}
    (5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1 ∧
      5 * 13 + 1 = 2 * 33 ∧ 5 * 33 + 1 = 2 * 83 ∧ 5 * 83 + 1 = 32 * 13 ∧
      13 - 1 = 2 ^ 2 * 3 ∧ 33 - 1 = 2 ^ 5 * 1) := by
  have hv3_12 : (13 - 1 : ℕ).factorization 3 = 1 := by
    rw [show (13 - 1 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add,
      Nat.Prime.factorization_self Nat.prime_three]
  exact ⟨⟨by norm_num, by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hv3_12⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- **PHASE 25 PILLAR 2 WAVE 33 UNIFIED CAPSTONE MASTER**:
Combines:
1. Complete Zero-Exception Dual `{2, 3}`-Smooth `(x_j - 1)` Valley Exclusion (`Φ(j) = min(b_j/2, 5)`);
2. All-Prime `p ≥ 11` Infinite Varying-`D_j` `(x_j - 1)` Mod-`8` (`D_j ≡ 1, 3 mod 8`) &
   All-Powers (`∀ f_j ≥ 1`, even & odd!) Composite Odd `D ≡ 1, 3 (mod 8)` (`gcd(D, 210) = 1`) Kill
   + Universal `4 ∣ (x_j - 1)` All-Valley Kill;
3. Universal Dual `3`-Adic `v_3(x_j - 1)` Law (`d_j = 1` Mod-`9` `IFF`, `m < 4 · #{x_j % 9 = 1}`,
   `3^{a_j + e_j} ∣ 2^{d_j} x_{next j} + 1`) & Sharp All-Valley `3^r ∣ (x_j ± 1)` Locks;
4. Mandatory 7-Witness Brutal Double Falsification (`ℤ_{(2)}` `65/47`, `211/13`, `19171/13085`,
   integral `3x - 1 {5, 7}` + `{17..91}`, & `5x + 1 {1, 3}` + `{13, 33, 83}`). -/
theorem phase25_pillar2_wave33_zero_census_dual_minus_one_smooth_valleys_one_three_mod8_and_three_adic_locks_master :
    -- (1) Headline 1: Complete Dual {2, 3}-Smooth (x_j - 1) Valley Exclusion
    (∀ {m : ℕ} (c : MCircuitW33 m), ¬(∀ j : Fin m, ∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g)) ∧
    -- (2) Headline 2: All-Prime p ≥ 11 & All-Powers Composite Odd D ≡ 1, 3 (mod 8) (x_j - 1) Kills
    ((∀ {m : ℕ} (c : MCircuitW33 m) {p : ℕ}, p.Prime → 11 ≤ p →
        ¬(∀ j : Fin m, ∃ b g D : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g * D ∧
          p ∣ D ∧ (D % 8 = 1 ∨ D % 8 = 3) ∧ ¬(3 ∣ D))) ∧
      (∀ {m : ℕ} (c : MCircuitW33 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) →
        ¬(3 ∣ D) → ¬(5 ∣ D) → ¬(7 ∣ D) →
        ¬(∀ j : Fin m, ∃ b g f : ℕ, 1 ≤ f ∧ c.x j - 1 = 2 ^ b * 3 ^ g * D ^ f)) ∧
      (∀ {m : ℕ} (c : MCircuitW33 m), ¬(∀ j : Fin m, 4 ∣ c.x j - 1))) ∧
    -- (3) Headline 3: Dual 3-Adic v_3(x_j - 1) Law & All-Valley 3^r ∣ (x_j ± 1) Locks
    (∀ {m : ℕ} (c : MCircuitW33 m),
      (∀ j : Fin m, 3 ^ (c.a j + valleyV3W33 c j) ∣ 2 ^ (c.d j) * c.x (nextIdxW33 c.hm j) + 1) ∧
      (∀ j : Fin m, c.d j = 1 → (9 ∣ c.x (nextIdxW33 c.hm j) - 1 ↔ c.a j = 1 ∧ valleyV3W33 c j = 0)) ∧
      ((∀ j : Fin m, c.d j = 1) →
        m < 4 * (Finset.univ.filter (fun j : Fin m => c.x j % 9 = 1)).card ∧
        ¬(∀ j : Fin m, 9 ∣ c.x j - 1)) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
        (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j) ∧ 8 * 3 ^ (r - 1) * m < 3 * circuitSumAW33 c) ∧
      ((∀ j : Fin m, 9 ∣ c.x j - 1) → ∃ j : Fin m, 3 ∣ c.d j ∧ c.d j % 2 = 1)) ∧
    -- (4) Headline 4: Mandatory 7-Witness Double Falsification
    ((3 ^ 4 * (65 / 47 : ℚ) + (3 ^ 4 - 2 ^ 4)) / 2 ^ (4 + 3) = 65 / 47 ∧
      (3 ^ 5 * (211 / 13 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 3) = 211 / 13 ∧
      (3 ^ 9 * (19171 / 13085 : ℚ) + (3 ^ 9 - 2 ^ 9)) / 2 ^ (9 + 6) = 19171 / 13085 ∧
      3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5) := by
  refine ⟨fun {_m} c => universal_zero_census_dual_two_three_smooth_minus_one_valley_exclusion c,
    ⟨universal_zero_census_dual_one_three_mod8_all_prime_ge11_minus_one_exclusion.1,
      universal_zero_census_dual_one_three_mod8_all_prime_ge11_minus_one_exclusion.2.1,
      universal_zero_census_dual_one_three_mod8_all_prime_ge11_minus_one_exclusion.2.2.2⟩,
    fun {_m} c => ?_, ?_⟩
  · have h := universal_zero_census_dual_three_adic_minus_one_law_and_three_pow_r_locks c
    exact ⟨fun j => (h.1 j).1, fun j hd => (h.2.2.1 j hd).1,
      fun hd => ⟨(h.2.2.2.2.1 hd).2.1, (h.2.2.2.2.1 hd).2.2⟩,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  · have hf := wave33_mandatory_double_falsification
    exact ⟨hf.1.1, hf.2.1.1, hf.2.2.1.1, hf.2.2.2.2.1.1, hf.2.2.2.2.1.2.1⟩

end UniversalZeroCensusDualMinusOneSmoothValleys

end
