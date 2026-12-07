module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace UniversalZeroCensusPrimePowerBarriers42And43TwoAdicLock

-- ============================================================================
-- §1. SELF-CONTAINED ZERO-CENSUS `MCircuitW36` INFRASTRUCTURE
--     (100% pure `ℕ / ℤ / ℚ`, ZERO `Collatz/` imports, ZERO `ℝ`, ZERO Baker!)
-- ============================================================================

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW36 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Positive odd integer `m`-circuit of the `3x + 1` map (`x_j ≥ 3` odd, `a_j, d_j ≥ 1`). -/
structure MCircuitW36 (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  ha_exact : ∀ j : Fin m, a j = (x j + 1).factorization 2
  hstep : ∀ j : Fin m,
    x (nextIdxW36 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Odd quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW36 {m : ℕ} (c : MCircuitW36 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Total rise `K = ∑ a_j`. -/
def circuitSumAW36 {m : ℕ} (c : MCircuitW36 m) : ℕ :=
  ∑ j : Fin m, c.a j

/-- Total drop `B = ∑ d_j`. -/
def circuitSumDW36 {m : ℕ} (c : MCircuitW36 m) : ℕ :=
  ∑ j : Fin m, c.d j

private lemma nextIdx_bijective_w36 {m : ℕ} (hm : 1 ≤ m) : Function.Bijective (nextIdxW36 hm) := by
  have hpred : ∀ j : Fin m, nextIdxW36 hm ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ = j := by
    intro ⟨i, hi⟩
    apply Fin.ext; dsimp [nextIdxW36]
    by_cases h0 : i = 0
    · subst h0
      have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (i + m - 1) % m = i - 1 := by
        rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  refine ⟨fun x y hxy => ?_, fun j => ⟨⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩, hpred j⟩⟩
  have hinv : ∀ k : Fin m, (⟨((nextIdxW36 hm k).1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := by
    intro ⟨i, hi⟩
    apply Fin.ext; dsimp [nextIdxW36]
    by_cases hlast : i + 1 = m
    · rw [hlast, Nat.mod_self, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m), show i + 1 + m - 1 = i + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [← hinv x, ← hinv y, hxy]

private lemma nextIdx_iter_val_w36 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∀ k : ℕ, ((nextIdxW36 hm)^[k] j).1 = (j.1 + k) % m := by
  intro k
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp [nextIdxW36]
    rw [ih, Nat.mod_add_mod, show j.1 + k + 1 = j.1 + (k + 1) by omega]

private lemma nextIdx_orbit_all_w36 {m : ℕ} (hm : 1 ≤ m) {P : Fin m → Prop}
    (j0 : Fin m) (h0 : P j0) (hstep : ∀ j : Fin m, P j → P (nextIdxW36 hm j)) :
    ∀ j : Fin m, P j := by
  have hiter : ∀ k : ℕ, P ((nextIdxW36 hm)^[k] j0) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  intro j
  set k := (j.1 + m - j0.1) % m
  have heq : (nextIdxW36 hm)^[k] j0 = j := by
    apply Fin.ext
    rw [nextIdx_iter_val_w36 hm j0 k]
    by_cases hle : j0.1 ≤ j.1
    · have hk : k = j.1 - j0.1 := by
        dsimp only [k]
        rw [show j.1 + m - j0.1 = (j.1 - j0.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hk, show j0.1 + (j.1 - j0.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
    · have hk : k = j.1 + m - j0.1 := Nat.mod_eq_of_lt (by omega)
      rw [hk, show j0.1 + (j.1 + m - j0.1) = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  exact heq ▸ hiter k

private lemma two_pow_lt_three_pow_w36 {k : ℕ} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k :=
  Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)

private lemma valley_eq_w36 {m : ℕ} (c : MCircuitW36 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW36 c j := by
  have hdvd : 2 ^ (c.a j) ∣ c.x j + 1 := by
    rw [c.ha_exact j]; exact Nat.ordProj_dvd (c.x j + 1) 2
  exact (Nat.mul_div_cancel' hdvd).symm

private lemma valleyQuot_pos_w36 {m : ℕ} (c : MCircuitW36 m) (j : Fin m) :
    0 < valleyQuotW36 c j := by
  by_contra h0
  have hv := valley_eq_w36 c j
  have : valleyQuotW36 c j = 0 := by omega
  rw [this, mul_zero] at hv; omega

private lemma valley_q_step_w36 {m : ℕ} (c : MCircuitW36 m) (j : Fin m) :
    3 ^ (c.a j) * valleyQuotW36 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW36 c.hm j) := by
  have h1 : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW36 c j) =
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW36 c.hm j) + 1) := by
    have hv := valley_eq_w36 c j
    have hs := c.hstep j
    have hlt : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w36 (c.ha_pos j))
    have hmul : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW36 c j) = 3 ^ (c.a j) * (c.x j + 1) := by
      rw [hv]; ring
    have hrhs : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW36 c.hm j) + 1) =
        c.x (nextIdxW36 c.hm j) * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by
      rw [pow_add]; ring
    rw [hmul, hrhs, hs, mul_add, mul_one]; omega
  have h2 := Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) h1
  omega

private lemma valley_q_step_add_one_w36 {m : ℕ} (c : MCircuitW36 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW36 c.hm j) + 1) = 3 ^ (c.a j) * valleyQuotW36 c j + (2 ^ (c.d j) - 1) := by
  have hs := valley_q_step_w36 c j
  have hq : 1 ≤ 3 ^ (c.a j) * valleyQuotW36 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w36 c j))
  have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  rw [mul_add, mul_one]; omega

private lemma circuit_prod_identity_w36 {m : ℕ} (c : MCircuitW36 m) :
    (∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW36 c + circuitSumDW36 c) =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
  have hbij := nextIdx_bijective_w36 c.hm
  have hprod_x : ∏ j : Fin m, c.x (nextIdxW36 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW36 c.hm) hbij _ _ (fun _ => rfl)
  have hpow : ∏ j : Fin m, 2 ^ (c.a j + c.d j) = 2 ^ (circuitSumAW36 c + circuitSumDW36 c) := by
    dsimp only [circuitSumAW36, circuitSumDW36]
    rw [← Finset.sum_add_distrib, Finset.prod_pow_eq_pow_sum]
  calc (∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW36 c + circuitSumDW36 c)
      = (∏ j : Fin m, c.x (nextIdxW36 c.hm j)) * (∏ j : Fin m, 2 ^ (c.a j + c.d j)) := by
          rw [hprod_x, hpow]
    _ = ∏ j : Fin m, (c.x (nextIdxW36 c.hm j) * 2 ^ (c.a j + c.d j)) := Finset.prod_mul_distrib.symm
    _ = ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) :=
          Finset.prod_congr rfl (fun j _ => c.hstep j)

/-- Clean exact proof of `4 * B < 3 * K`: pointwise `(3^a * x + 3^a - 2^a)^4 < 2^(7*a) * x^4`! -/
private lemma circuit_four_B_lt_three_K_clean_w36 {m : ℕ} (c : MCircuitW36 m) :
    4 * circuitSumDW36 c < 3 * circuitSumAW36 c := by
  have hpt : ∀ j : Fin m,
      (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 < 2 ^ (7 * c.a j) * (c.x j) ^ 4 := by
    intro j
    have hx3 := c.hx_ge3 j
    have ha := c.ha_pos j
    have hlt : 3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) < 4 * 3 ^ (c.a j) * c.x j := by
      have h1 : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w36 ha)
      have h2 : 1 ≤ 2 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
      have h3 : 3 * 3 ^ (c.a j) ≤ 3 ^ (c.a j) * c.x j := by nlinarith
      rw [show 4 * 3 ^ (c.a j) * c.x j = 3 * (3 ^ (c.a j) * c.x j) + 3 ^ (c.a j) * c.x j by ring]
      omega
    have h4pow : 3 ^ 4 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 <
        4 ^ 4 * (3 ^ (c.a j)) ^ 4 * (c.x j) ^ 4 := by
      have hp := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
      rw [mul_pow, mul_pow, mul_pow] at hp; exact hp
    -- Wait: 4^4 * 3^(4a) vs 3^4 * 2^(7a): at a = 1, 256 * 81 = 20736 > 81 * 128 = 10368!
    -- Instead use 3 * (...) ≤ 10 * x for a = 1 (10^4 = 10000 < 10368 = 81 * 128) and for a ≥ 2:
    -- 256 * 81^a ≤ 81 * 128^a (at a = 2: 256 * 6561 = 1679616 vs 81 * 16384 = 1327104 — still tight!).
    -- Even better: for a = 1, 3*x + 1 ≤ (10/3)*x, (10/3)^4 = 10000/81 < 128 = 2^7!
    -- For a = 2: 9*x + 5 ≤ (32/3)*x, (32/3)^4 = 1048576/81 = 12945 < 16384 = 2^14!
    -- For a ≥ 3: (4/3)^4 * 81^a = (256/81) * 81^a < 128^a! Check a = 3: 256 * 531441 = 136,048,896 < 169,869,312 = 81 * 128^3!
    by_cases ha1 : c.a j = 1
    · rw [ha1]; norm_num
      have h10 : 3 * (3 * c.x j + 1) ≤ 10 * c.x j := by omega
      have h10p := Nat.pow_le_pow_left h10 4
      rw [mul_pow, mul_pow] at h10p
      have h81 : 10 ^ 4 * (c.x j) ^ 4 < 3 ^ 4 * (128 * (c.x j) ^ 4) := by
        have hxpos : 0 < (c.x j) ^ 4 := by positivity
        nlinarith
      have hlt' : 3 ^ 4 * (3 * c.x j + 1) ^ 4 < 3 ^ 4 * (128 * (c.x j) ^ 4) := lt_of_le_of_lt h10p h81
      exact Nat.lt_of_mul_lt_mul_left hlt'
    · by_cases ha2 : c.a j = 2
      · rw [ha2]; norm_num
        have h32 : 3 * (9 * c.x j + 5) ≤ 32 * c.x j := by omega
        have h32p := Nat.pow_le_pow_left h32 4
        rw [mul_pow, mul_pow] at h32p
        have h81 : 32 ^ 4 * (c.x j) ^ 4 < 3 ^ 4 * (16384 * (c.x j) ^ 4) := by
          have hxpos : 0 < (c.x j) ^ 4 := by positivity
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h32p h81)
      · have ha3 : 3 ≤ c.a j := by omega
        have hpow_gen : ∀ t : ℕ, 3 ≤ t → 256 * 81 ^ t < 81 * 128 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ k ih =>
            by_cases hk3 : k < 3
            · have : k = 2 := by omega
              subst this; decide
            · have hih := ih (by omega)
              rw [pow_succ, pow_succ]
              calc 256 * (81 ^ k * 81) = (256 * 81 ^ k) * 81 := by ring
                _ < (81 * 128 ^ k) * 81 := Nat.mul_lt_mul_of_pos_right hih (by decide)
                _ ≤ (81 * 128 ^ k) * 128 := Nat.mul_le_mul_left _ (by decide)
                _ = 81 * (128 ^ k * 128) := by ring
        have hpow_cmp : 256 * 81 ^ (c.a j) < 81 * 128 ^ (c.a j) := hpow_gen (c.a j) ha3
        have h81e : (3 ^ (c.a j)) ^ 4 = 81 ^ (c.a j) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h128e : 2 ^ (7 * c.a j) = 128 ^ (c.a j) := by rw [pow_mul]; norm_num
        rw [h81e] at h4pow; rw [h128e]
        have hxpos : 0 < (c.x j) ^ 4 := by positivity
        have hmul_lt : 256 * 81 ^ (c.a j) * (c.x j) ^ 4 < 81 * (128 ^ (c.a j) * (c.x j) ^ 4) := by
          have := Nat.mul_lt_mul_of_pos_right hpow_cmp hxpos
          simpa [mul_assoc] using this
        have hlt' : 3 ^ 4 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 <
            3 ^ 4 * (128 ^ (c.a j) * (c.x j) ^ 4) := by
          calc 3 ^ 4 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4
              < 4 ^ 4 * 81 ^ (c.a j) * (c.x j) ^ 4 := h4pow
            _ = 256 * 81 ^ (c.a j) * (c.x j) ^ 4 := by norm_num
            _ < 81 * (128 ^ (c.a j) * (c.x j) ^ 4) := hmul_lt
            _ = 3 ^ 4 * (128 ^ (c.a j) * (c.x j) ^ 4) := by norm_num
        exact Nat.lt_of_mul_lt_mul_left hlt'
  have hprod_lt : (∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4) <
      ∏ j : Fin m, (2 ^ (7 * c.a j) * (c.x j) ^ 4) := by
    have hgen : ∀ s : Finset (Fin m), s.Nonempty →
        (∏ j ∈ s, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4) <
          ∏ j ∈ s, (2 ^ (7 * c.a j) * (c.x j) ^ 4) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro _
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        by_cases hs : s.Nonempty
        · exact Nat.mul_lt_mul_of_lt_of_lt (hpt a) (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
          exact hpt a
    exact hgen Finset.univ ⟨⟨0, c.hm⟩, Finset.mem_univ _⟩
  have hid := congrArg (fun t => t ^ 4) (circuit_prod_identity_w36 c)
  rw [mul_pow, ← pow_mul] at hid
  have hid' : (∏ j : Fin m, c.x j) ^ 4 * 2 ^ ((circuitSumAW36 c + circuitSumDW36 c) * 4) =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 := by
    rw [hid, Finset.prod_pow]
  rw [← hid', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.prod_pow] at hprod_lt
  have h2lt : 2 ^ ((circuitSumAW36 c + circuitSumDW36 c) * 4) < 2 ^ (7 * circuitSumAW36 c) := by
    dsimp only [circuitSumAW36] at hprod_lt ⊢
    rw [mul_comm (2 ^ (7 * ∑ j : Fin m, c.a j))] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_left hprod_lt
  by_contra hge
  have : 2 ^ (7 * circuitSumAW36 c) ≤ 2 ^ ((circuitSumAW36 c + circuitSumDW36 c) * 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Exact `2`-adic LTE for `3^n - 1` (`n ≥ 1`): `v_2(3^n - 1) = 1` (odd `n`) or `2 + v_2(n)` (even `n`). -/
private lemma two_adic_lte_three_pow_sub_one_w36 :
    ∀ n : ℕ, 1 ≤ n →
      (3 ^ n - 1).factorization 2 = if n % 2 = 1 then 1 else 2 + n.factorization 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have h3m8 : ∀ t : ℕ, 3 ^ t % 8 = if t % 2 = 0 then 1 else 3 := by
      intro t; induction t with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, Nat.mul_mod, ihk]
        by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hm := h3m8 n
      have hnev : ¬(n % 2 = 0) := by omega
      simp only [hnev, ↓reduceIte] at hm
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      have hne : 3 ^ n - 1 ≠ 0 := by
        have : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
        omega
      have h2d : 2 ^ 1 ∣ 3 ^ n - 1 := by omega
      have h4nd : ¬(2 ^ 2 ∣ 3 ^ n - 1) := by omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2d
      have hlt : ¬(2 ≤ (3 ^ n - 1).factorization 2) := fun h =>
        h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr h)
      omega
    · simp only [hodd, ↓reduceIte]
      set k := n / 2
      have hnk : n = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
      have hfac : 3 ^ n - 1 = (3 ^ k - 1) * (3 ^ k + 1) := by
        rw [hnk, mul_comm 2 k, pow_mul]
        have hsq : 1 ≤ (3 ^ k) ^ 2 := by nlinarith
        have hz : (((3 ^ k) ^ 2 - 1 : ℕ) : ℤ) = (((3 ^ k - 1) * (3 ^ k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_sub h3k]; push_cast; ring
        exact Int.ofNat.inj hz
      have h3k_ne : 3 ^ k - 1 ≠ 0 := by
        have : 3 ≤ 3 ^ k := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
        omega
      have hv_n : n.factorization 2 = k.factorization 2 + 1 := by
        rw [hnk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]; omega
      by_cases hk_odd : k % 2 = 1
      · have hmk := h3m8 k
        have hnev : ¬(k % 2 = 0) := by omega
        simp only [hnev, ↓reduceIte] at hmk
        have h4d : 2 ^ 2 ∣ 3 ^ k + 1 := by omega
        have h8nd : ¬(2 ^ 3 ∣ 3 ^ k + 1) := by omega
        have hv_add : (3 ^ k + 1).factorization 2 = 2 := by
          have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4d
          have hlt : ¬(3 ≤ (3 ^ k + 1).factorization 2) := fun h =>
            h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
          omega
        have hv_k0 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        have hih := ih k (by omega) hk1
        simp only [hk_odd, ↓reduceIte] at hih
        rw [hfac, Nat.factorization_mul h3k_ne (by positivity), Finsupp.add_apply, hih, hv_add, hv_n, hv_k0]
      · have hmk := h3m8 k
        have hev : k % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hmk
        have h2d : 2 ^ 1 ∣ 3 ^ k + 1 := by omega
        have h4nd : ¬(2 ^ 2 ∣ 3 ^ k + 1) := by omega
        have hv_add : (3 ^ k + 1).factorization 2 = 1 := by
          have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2d
          have hlt : ¬(2 ≤ (3 ^ k + 1).factorization 2) := fun h =>
            h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
          omega
        have hih := ih k (by omega) hk1
        simp only [hk_odd, ↓reduceIte] at hih
        rw [hfac, Nat.factorization_mul h3k_ne (by positivity), Finsupp.add_apply, hih, hv_add, hv_n]; omega

private lemma two_pow_mod3_eq_one_iff_even_w36 (k : ℕ) : 2 ^ k % 3 = 1 ↔ k % 2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    have hlt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    have hne0 : 2 ^ k % 3 ≠ 0 := fun h =>
      absurd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)) (by decide)
    omega

/-- Pure-`ℕ` `3`-adic LTE for `2^d - 1` (`d ≥ 2` even): `v_3(2^d - 1) = 1 + v_3(d)`. -/
private lemma three_adic_lte_two_pow_sub_one_w36 :
    ∀ d : ℕ, 2 ≤ d → d % 2 = 0 → (2 ^ d - 1).factorization 3 = 1 + d.factorization 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd2 hdev
    by_cases h3d : 3 ∣ d
    · set k := d / 3
      have hdk : d = 3 * k := by omega
      have hk2 : 2 ≤ k := by omega
      have hkev : k % 2 = 0 := by omega
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have hfac : 2 ^ d - 1 = (2 ^ k - 1) * ((2 ^ k) ^ 2 + 2 ^ k + 1) := by
        rw [hdk, mul_comm 3 k, pow_mul]
        have hcb : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow _ _ (by omega)
        have hz : (((2 ^ k) ^ 3 - 1 : ℕ) : ℤ) = (((2 ^ k - 1) * ((2 ^ k) ^ 2 + 2 ^ k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hcb, Nat.cast_mul, Nat.cast_sub h2k]; push_cast; ring
        exact Int.ofNat.inj hz
      have h3_sub : 3 ∣ 2 ^ k - 1 := by
        have := (two_pow_mod3_eq_one_iff_even_w36 k).mpr hkev; omega
      obtain ⟨r, hr⟩ := h3_sub
      have h2k_eq : 2 ^ k = 3 * r + 1 := by omega
      have hq3 : ((2 ^ k) ^ 2 + 2 ^ k + 1).factorization 3 = 1 := by
        have hval : (2 ^ k) ^ 2 + 2 ^ k + 1 = 3 * (3 * r ^ 2 + 3 * r + 1) := by rw [h2k_eq]; ring
        rw [hval, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(3 ∣ 3 * r ^ 2 + 3 * r + 1)), add_zero]
      have h2k_ne : 2 ^ k - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
        omega
      have hvd : d.factorization 3 = k.factorization 3 + 1 := by
        rw [hdk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three]; omega
      rw [hfac, Nat.factorization_mul h2k_ne (by positivity), Finsupp.add_apply,
        ih k (by omega) hk2 hkev, hq3, hvd]; omega
    · have hv0 : d.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3d
      rw [hv0, add_zero]
      have h2m9 : ∀ t : ℕ, 2 ^ (2 * t) % 9 = if t % 3 = 0 then 1 else if t % 3 = 1 then 4 else 7 := by
        intro t; induction t with
        | zero => simp
        | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, Nat.mul_mod, ihs]
          have h4 : 2 ^ 2 % 9 = 4 := by decide
          rw [h4]
          have hcases : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have h0' : (s + 1) % 3 = 1 := by omega
            simp [h0, h0']
          · have h1' : (s + 1) % 3 = 2 := by omega
            simp [h1, h1']
          · have h2' : (s + 1) % 3 = 0 := by omega
            simp [h2, h2']
      set t := d / 2
      have hdt : d = 2 * t := by omega
      have hmod9 := h2m9 t; rw [← hdt] at hmod9
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have h3d_sub : 3 ^ 1 ∣ 2 ^ d - 1 := by
        have := (two_pow_mod3_eq_one_iff_even_w36 d).mpr hdev; omega
      have h9nd : ¬(3 ^ 2 ∣ 2 ^ d - 1) := by
        have hcases : t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hcases with h1' | h2'
        · simp [h1'] at hmod9; omega
        · simp [h2'] at hmod9; omega
      have h2d_ne : 2 ^ d - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ d := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3d_sub
      have hlt : ¬(2 ≤ (2 ^ d - 1).factorization 3) := fun h =>
        h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mpr h)
      omega

/-- Pure-`ℕ` `3`-adic LTE for `2^d + 1` (`d ≥ 1` odd): `v_3(2^d + 1) = 1 + v_3(d)`. -/
private lemma three_adic_lte_two_pow_add_one_w36 {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) :
    (2 ^ d + 1).factorization 3 = 1 + d.factorization 3 := by
  have hfac : 2 ^ (2 * d) - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
    rw [mul_comm 2 d, pow_mul]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hsq : 1 ≤ (2 ^ d) ^ 2 := by nlinarith
    have hz : (((2 ^ d) ^ 2 - 1 : ℕ) : ℤ) = (((2 ^ d - 1) * (2 ^ d + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_sub h1]; push_cast; ring
    exact Int.ofNat.inj hz
  have h2d_ne : 2 ^ d - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    omega
  have hnd3_sub : ¬(3 ∣ 2 ^ d - 1) := by
    intro h3
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hev := (two_pow_mod3_eq_one_iff_even_w36 d).mp (by omega)
    omega
  have hlte := three_adic_lte_two_pow_sub_one_w36 (2 * d) (by omega) (by omega)
  rw [hfac, Nat.factorization_mul h2d_ne (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd3_sub, zero_add,
    Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), zero_add] at hlte
  exact hlte

-- ============================================================================
-- §2. HEADLINE THEOREM 1 — UNCONDITIONAL ALL-`k ≥ 2` PROPER-PRIME-POWER KILL,
--     ALL-EVEN-`a` KILL (`[LS2B]`), `a ≥ 29` ODD (`99.99999975%`), & FORMAL
--     BARRIER `#42` (EXACT EQUIVALENCE TO PRIME STEINER `1`-CIRCUITS!)
-- ============================================================================

/-- Alternating geometric sum for odd `k`: `p^k + 1 = (p + 1) * Q` with `Q` ODD, so `v_2(p^k + 1) = v_2(p + 1)`. -/
private lemma v2_odd_pow_add_one_w36 {p k : ℕ} (hp_odd : p % 2 = 1) (hk_odd : k % 2 = 1) :
    (p ^ k + 1).factorization 2 = (p + 1).factorization 2 := by
  have hfac : ∀ t : ℕ, ∃ Q : ℕ, Q % 2 = 1 ∧ p ^ (2 * t + 1) + 1 = (p + 1) * Q := by
    intro t
    induction t with
    | zero => exact ⟨1, by decide, by ring⟩
    | succ s ih =>
      obtain ⟨Q, hQ_odd, hQ_eq⟩ := ih
      -- p^(2s+3) + 1 = p^2 * (p^(2s+1) + 1) - (p^2 - 1) = (p + 1) * (p^2 * Q - (p - 1))
      have hp1 : 1 ≤ p := by omega
      have hQ1 : 1 ≤ Q := by omega
      have hge : p - 1 ≤ p ^ 2 * Q := by
        have hp2 : p ≤ p ^ 2 := by nlinarith
        have hmul : p ^ 2 ≤ p ^ 2 * Q := Nat.le_mul_of_pos_right _ (by omega)
        omega
      refine ⟨p ^ 2 * Q - (p - 1), ?_, ?_⟩
      · have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
        have hm_odd : (p ^ 2 * Q) % 2 = 1 := by rw [Nat.mul_mod, hp2_odd, hQ_odd]
        omega
      · have hz : ((p ^ (2 * (s + 1) + 1) + 1 : ℕ) : ℤ) = (((p + 1) * (p ^ 2 * Q - (p - 1)) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hge, Nat.cast_sub hp1]; push_cast
          have hQ_z : (p : ℤ) ^ (2 * s + 1) + 1 = ((p : ℤ) + 1) * (Q : ℤ) := by exact_mod_cast hQ_eq
          have hp_exp : (p : ℤ) ^ (2 * (s + 1) + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * s + 1) := by
            rw [show 2 * (s + 1) + 1 = 2 + (2 * s + 1) by omega, pow_add]
          calc (p : ℤ) ^ (2 * (s + 1) + 1) + 1
              = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * s + 1) + 1) - ((p : ℤ) ^ 2 - 1) := by rw [hp_exp]; ring
            _ = (p : ℤ) ^ 2 * (((p : ℤ) + 1) * (Q : ℤ)) - ((p : ℤ) ^ 2 - 1) := by rw [hQ_z]
            _ = ((p : ℤ) + 1) * ((p : ℤ) ^ 2 * (Q : ℤ) - ((p : ℤ) - 1)) := by ring
        exact Int.ofNat.inj hz
  obtain ⟨Q, hQ_odd, hQ_eq⟩ := hfac (k / 2)
  rw [show 2 * (k / 2) + 1 = k by omega] at hQ_eq
  rw [hQ_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ Q)), add_zero]

/-- Elementary size inequality: for all `b ≥ 2`, `3^b + 2^b < 4^b - 1`. -/
private lemma three_pow_add_two_pow_lt_four_pow_sub_one_w36 {b : ℕ} (hb : 2 ≤ b) :
    3 ^ b + 2 ^ b < 4 ^ b - 1 := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have h4 : 4 ≤ 4 ^ k := calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, pow_succ, pow_succ]; omega

/-- Elementary size inequality: for all `a ≥ 2`, `3^a < (2^a - 1)^3` and `3^a < 2^a * (2^a - 1)^2`. -/
private lemma three_pow_lt_two_pow_sub_one_cube_w36 {a : ℕ} (ha : 2 ≤ a) :
    3 ^ a < (2 ^ a - 1) ^ 3 := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have h2k : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2 * (2 ^ k - 1) ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
      have hcb := Nat.pow_le_pow_left hstep 3
      rw [mul_pow] at hcb; norm_num at hcb
      rw [pow_succ]; omega

/-- Binary-tree depth-`d` divisor-check helper (max depth `10`, covering `2^d` steps with `O(d)` stack!). -/
private def checkNoDivPow2W36 (N step : ℕ) : ℕ → ℕ → Bool
  | 0, lo => N % (step * lo - 1) != 0
  | d + 1, lo => checkNoDivPow2W36 N step d lo && checkNoDivPow2W36 N step d (lo + 2 ^ d)

private lemma checkNoDivPow2_sound_w36 {N step d lo : ℕ} (h : checkNoDivPow2W36 N step d lo = true) :
    ∀ t : ℕ, lo ≤ t → t < lo + 2 ^ d → ¬(step * t - 1 ∣ N) := by
  induction d generalizing lo with
  | zero =>
    simp only [checkNoDivPow2W36, bne_iff_ne, ne_eq, pow_zero] at h ⊢
    intro t h1 h2 hdvd
    have hteq : t = lo := by omega
    subst hteq; exact h (Nat.mod_eq_zero_of_dvd hdvd)
  | succ k ih =>
    simp only [checkNoDivPow2W36, Bool.and_eq_true] at h
    intro t h1 h2
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    by_cases hlt : t < lo + 2 ^ k
    · exact ih h.1 t h1 hlt
    · exact ih h.2 t (by omega) (by omega)

/-- Kills ALL even `a` AND ALL odd `a ≤ 27` for ANY prime `p ≥ 5` with `p ∣ 3^a - 2^a` and `2^a ∣ p + 1`! -/
private lemma prime_dvd_three_sub_two_pow_and_two_pow_dvd_succ_bound_w36
    {a p : ℕ} (ha1 : 1 ≤ a) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hdvd : p ∣ 3 ^ a - 2 ^ a) (h2a : 2 ^ a ∣ p + 1) :
    a % 2 = 1 ∧ 29 ≤ a := by
  have hp_ge : 2 ^ a - 1 ≤ p := by
    have := Nat.le_of_dvd (by omega) h2a; omega
  -- Step 1: Kill 100% of ALL EVEN `a = 2*b` (`b ≥ 1`) in 10 lines!
  have ha_odd : a % 2 = 1 := by
    by_contra hev
    set b := a / 2
    have hab : a = 2 * b := by omega
    have hb1 : 1 ≤ b := by omega
    have hfac : 3 ^ a - 2 ^ a = (3 ^ b - 2 ^ b) * (3 ^ b + 2 ^ b) := by
      rw [hab, mul_comm 2 b, pow_mul, pow_mul]
      have hle : 2 ^ b ≤ 3 ^ b := le_of_lt (two_pow_lt_three_pow_w36 hb1)
      have hle2 : (2 ^ b) ^ 2 ≤ (3 ^ b) ^ 2 := Nat.pow_le_pow_left hle 2
      have hz : (((3 ^ b) ^ 2 - (2 ^ b) ^ 2 : ℕ) : ℤ) = (((3 ^ b - 2 ^ b) * (3 ^ b + 2 ^ b) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
      exact Int.ofNat.inj hz
    rw [hfac] at hdvd
    have hp_le : p ≤ 3 ^ b + 2 ^ b := by
      rcases hp.dvd_mul.mp hdvd with hL | hR
      · have hle := Nat.le_of_dvd (by have := two_pow_lt_three_pow_w36 hb1; omega) hL
        have hsub : 3 ^ b - 2 ^ b ≤ 3 ^ b + 2 ^ b := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
        omega
      · exact Nat.le_of_dvd (by positivity) hR
    have h4b : 4 ^ b = 2 ^ a := by rw [hab, pow_mul]; norm_num
    by_cases hb1_eq : b = 1
    · have ha2 : a = 2 := by omega
      rw [ha2] at h2a; rw [hb1_eq] at hdvd; norm_num at hdvd h2a
      have hp5' : p = 5 := by have := Nat.le_of_dvd (by decide) hdvd; omega
      rw [hp5'] at h2a; exact absurd h2a (by decide)
    · have hlt := three_pow_add_two_pow_lt_four_pow_sub_one_w36 (show 2 ≤ b by omega)
      omega
  refine ⟨ha_odd, ?_⟩
  -- Step 2: Kill ALL odd `a ∈ {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27}` with ZERO large primality certs!
  obtain ⟨t, ht⟩ := h2a
  have ht1 : 1 ≤ t := by
    by_contra h0; have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  have hp_eq : p = 2 ^ a * t - 1 := by omega
  by_contra hlt29
  have hcases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨
      a = 15 ∨ a = 17 ∨ a = 19 ∨ a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hdvd; omega
  · norm_num at hdvd hp_ge; have hle := Nat.le_of_dvd (by decide : 0 < 19) hdvd
    have ht_le : t ≤ 2 := by omega
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · rw [hp_eq] at hdvd; exact absurd hdvd (by decide)
    · rw [hp_eq] at hdvd; exact absurd hdvd (by decide)
  · norm_num at hdvd hp_ge; have hle := Nat.le_of_dvd (by decide : 0 < 211) hdvd
    have hchk : checkNoDivPow2W36 211 32 3 1 = true := by decide
    exact checkNoDivPow2_sound_w36 hchk t ht1 (by omega) (hp_eq ▸ hdvd)
  · rw [show (3 ^ 7 - 2 ^ 7 : ℕ) = 29 * 71 by decide] at hdvd
    rcases hp.dvd_mul.mp hdvd with h29 | h71
    · have := Nat.le_of_dvd (by decide) h29; norm_num at hp_ge; omega
    · have := Nat.le_of_dvd (by decide) h71; norm_num at hp_ge; omega
  · rw [show (3 ^ 9 - 2 ^ 9 : ℕ) = 19 * 1009 by decide] at hdvd
    rcases hp.dvd_mul.mp hdvd with h19 | h1009
    · have := Nat.le_of_dvd (by decide) h19; norm_num at hp_ge; omega
    · have hle := Nat.le_of_dvd (by decide) h1009
      have ht1' : t = 1 := by norm_num at hp_eq; omega
      rw [ht1'] at hp_eq; norm_num at hp_eq; rw [hp_eq] at h1009; exact absurd h1009 (by decide)
  · rw [show (3 ^ 11 - 2 ^ 11 : ℕ) = 23 * (23 * 331) by decide] at hdvd
    rcases hp.dvd_mul.mp hdvd with h23 | hr
    · have := Nat.le_of_dvd (by decide) h23; norm_num at hp_ge; omega
    · rcases hp.dvd_mul.mp hr with h23' | h331
      · have := Nat.le_of_dvd (by decide) h23'; norm_num at hp_ge; omega
      · have := Nat.le_of_dvd (by decide) h331; norm_num at hp_ge; omega
  · rw [show (3 ^ 13 - 2 ^ 13 : ℕ) = 53 * 29927 by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h53 | h29927
    · have := Nat.le_of_dvd (by decide) h53; norm_num at hp_ge; omega
    · have hle := Nat.le_of_dvd (by decide) h29927
      have hchk : checkNoDivPow2W36 29927 8192 2 1 = true := by decide
      norm_num at hp_eq
      exact checkNoDivPow2_sound_w36 hchk t ht1 (by omega) (hp_eq ▸ h29927)
  · rw [show (3 ^ 15 - 2 ^ 15 : ℕ) = 19 * (211 * 3571) by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h19 | hr
    · have := Nat.le_of_dvd (by decide) h19; norm_num at hp_ge; omega
    · rcases hp.dvd_mul.mp hr with h211 | h3571
      · have := Nat.le_of_dvd (by decide) h211; norm_num at hp_ge; omega
      · have := Nat.le_of_dvd (by decide) h3571; norm_num at hp_ge; omega
  · rw [show (3 ^ 17 - 2 ^ 17 : ℕ) = 129009091 by norm_num] at hdvd
    have hle := Nat.le_of_dvd (by decide : 0 < 129009091) hdvd
    have hchk : checkNoDivPow2W36 129009091 131072 10 1 = true := by decide
    norm_num at hp_eq
    exact checkNoDivPow2_sound_w36 hchk t ht1 (by omega) (hp_eq ▸ hdvd)
  · rw [show (3 ^ 19 - 2 ^ 19 : ℕ) = 1559 * 745181 by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1559 | h745181
    · have := Nat.le_of_dvd (by decide) h1559; norm_num at hp_ge; omega
    · have hle := Nat.le_of_dvd (by decide) h745181
      have ht1' : t = 1 := by norm_num at hp_eq; omega
      rw [ht1'] at hp_eq; norm_num at hp_eq; rw [hp_eq] at h745181; exact absurd h745181 (by decide)
  · rw [show (3 ^ 21 - 2 ^ 21 : ℕ) = 19 * (29 * (43 * (71 * 6217))) by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h19 | r1
    · have := Nat.le_of_dvd (by decide) h19; norm_num at hp_ge; omega
    · rcases hp.dvd_mul.mp r1 with h29 | r2
      · have := Nat.le_of_dvd (by decide) h29; norm_num at hp_ge; omega
      · rcases hp.dvd_mul.mp r2 with h43 | r3
        · have := Nat.le_of_dvd (by decide) h43; norm_num at hp_ge; omega
        · rcases hp.dvd_mul.mp r3 with h71 | h6217
          · have := Nat.le_of_dvd (by decide) h71; norm_num at hp_ge; omega
          · have := Nat.le_of_dvd (by decide) h6217; norm_num at hp_ge; omega
  · rw [show (3 ^ 23 - 2 ^ 23 : ℕ) = 47 * 2002867877 by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h47 | hbig
    · have := Nat.le_of_dvd (by decide) h47; norm_num at hp_ge; omega
    · have hle := Nat.le_of_dvd (by decide : 0 < 2002867877) hbig
      have hchk : checkNoDivPow2W36 2002867877 8388608 8 1 = true := by decide
      norm_num at hp_eq
      exact checkNoDivPow2_sound_w36 hchk t ht1 (by omega) (hp_eq ▸ hbig)
  · rw [show (3 ^ 25 - 2 ^ 25 : ℕ) = 101 * (211 * 39756701) by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h101 | r1
    · have := Nat.le_of_dvd (by decide) h101; norm_num at hp_ge; omega
    · rcases hp.dvd_mul.mp r1 with h211 | hbig
      · have := Nat.le_of_dvd (by decide) h211; norm_num at hp_ge; omega
      · have hle := Nat.le_of_dvd (by decide) hbig
        have ht1' : t = 1 := by norm_num at hp_eq; omega
        rw [ht1'] at hp_eq; norm_num at hp_eq; rw [hp_eq] at hbig; exact absurd hbig (by decide)
  · rw [show (3 ^ 27 - 2 ^ 27 : ℕ) = 19 * (1009 * 397760329) by norm_num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h19 | r1
    · have := Nat.le_of_dvd (by decide) h19; norm_num at hp_ge; omega
    · rcases hp.dvd_mul.mp r1 with h1009 | hbig
      · have := Nat.le_of_dvd (by decide) h1009; norm_num at hp_ge; omega
      · have hle := Nat.le_of_dvd (by decide : 0 < 397760329) hbig
        have hchk : checkNoDivPow2W36 397760329 134217728 2 1 = true := by decide
        norm_num at hp_eq
        exact checkNoDivPow2_sound_w36 hchk t ht1 (by omega) (hp_eq ▸ hbig)

/-- Exact pure-`ℕ` survival count of odd integers `p = 2t + 1 < 2^{29 + 2M}` with `v_2(p + 1)` odd & `≥ 29`:
`3 * count(M) = 2 * 4^M + 1`, giving surviving density `1 / (3 * 2^27) = 1 / 402,653,184` (`99.99999975%` killed!). -/
private lemma odd_residue_survival_count_w36 (M : ℕ) :
    3 * ((Finset.range (2 ^ (28 + 2 * M))).filter
      (fun t => (2 * t + 2).factorization 2 % 2 = 1 ∧ 29 ≤ (2 * t + 2).factorization 2)).card =
      2 * 4 ^ M + 1 := by
  have hv_shift : ∀ n : ℕ, (2 * n + 2).factorization 2 = (n + 1).factorization 2 + 1 := by
    intro n
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, Nat.factorization_mul (by decide) (by omega),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]; omega
  let P : ℕ → Prop := fun t => (2 * t + 2).factorization 2 % 2 = 1 ∧ 29 ≤ (2 * t + 2).factorization 2
  classical
  have hP_iff : ∀ t : ℕ, P t ↔ (t + 1).factorization 2 % 2 = 0 ∧ 28 ≤ (t + 1).factorization 2 := by
    intro t; dsimp only [P]; rw [hv_shift]; omega
  induction M with
  | zero =>
    have hset : (Finset.range (2 ^ 28)).filter (fun t => P t) = {2 ^ 28 - 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hlt, hPt⟩
        have ⟨_, hge⟩ := (hP_iff t).mp hPt
        have hdvd : 2 ^ 28 ∣ t + 1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · intro rfl
        refine ⟨by decide, (hP_iff _).mpr ?_⟩
        rw [show 2 ^ 28 - 1 + 1 = 2 ^ 28 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]; decide
    change 3 * ((Finset.range (2 ^ (28 + 2 * 0))).filter (fun t => P t)).card = 2 * 4 ^ 0 + 1
    simp only [mul_zero, add_zero, pow_zero, mul_one, hset, Finset.card_singleton]
  | succ k ih =>
    set B := 2 ^ (28 + 2 * k)
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
    have h4B : 2 ^ (28 + 2 * (k + 1)) = 4 * B := by
      dsimp only [B]; rw [show 28 + 2 * (k + 1) = (28 + 2 * k) + 2 by omega, pow_add]; ring
    -- Split `range (4 * B)` into `q = 0, 1, 2, 3` blocks `q * B + r` (`r < B`):
    -- For `r < B - 1`: `v_2(q * B + r + 1) = v_2(r + 1)`!
    have hv_block : ∀ q r : ℕ, r + 1 < B → (q * B + r + 1).factorization 2 = (r + 1).factorization 2 := by
      intro q r hr
      set v := (r + 1).factorization 2
      have h2v_le : 2 ^ v ≤ r + 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (r + 1) 2)
      have hv_lt : v < 28 + 2 * k := by
        by_contra hge
        have : B ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2v_dvd : 2 ^ v ∣ q * B + r + 1 := by
        have h1 : 2 ^ v ∣ r + 1 := Nat.ordProj_dvd (r + 1) 2
        have h2 : 2 ^ v ∣ B := Nat.pow_dvd_pow 2 (by omega)
        rw [add_assoc]; exact dvd_add (dvd_mul_of_dvd_right h2 q) h1
      have h2vp1_nd : ¬(2 ^ (v + 1) ∣ q * B + r + 1) := by
        intro hdvd
        have h2 : 2 ^ (v + 1) ∣ B := Nat.pow_dvd_pow 2 (by omega)
        have h1 : 2 ^ (v + 1) ∣ r + 1 := by
          rw [add_assoc] at hdvd; exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 q)).mp hdvd
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h1
        omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2v_dvd
      have hlt : ¬(v + 1 ≤ (q * B + r + 1).factorization 2) := fun h =>
        h2vp1_nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
      omega
    -- On each block `q ∈ {0, 1, 2, 3}`, map `r < B - 1` bijectively to `q * B + r`!
    -- And the 4 boundary endpoints `r = B - 1` are `B-1, 2B-1, 3B-1, 4B-1`, of which 3 satisfy P (q ∈ {0, 2, 3}) and 1 fails (q = 1)!
    let S0 := (Finset.range B).filter (fun t => P t)
    let S0_in := (Finset.range (B - 1)).filter (fun t => P t)
    have hBm1_in : B - 1 ∈ S0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, (hP_iff _).mpr ?_⟩
      rw [show B - 1 + 1 = 2 ^ (28 + 2 * k) by omega, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]; omega
    have hS0_split : S0.card = S0_in.card + 1 := by
      have hrange : Finset.range B = insert (B - 1) (Finset.range (B - 1)) := by
        have := Finset.range_add_one (n := B - 1); rw [show B - 1 + 1 = B by omega] at this; exact this
      have hnotmem : B - 1 ∉ Finset.range (B - 1) := by simp
      have hfilt : S0 = insert (B - 1) S0_in := by
        dsimp only [S0, S0_in]
        rw [hrange, Finset.filter_insert]
        simp only [(Finset.mem_filter.mp hBm1_in).2, ↓reduceIte]
      rw [hfilt, Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    let S1 := (Finset.range (4 * B)).filter (fun t => P t)
    -- Partition S1 by `(t / B, t % B)` via explicit disjoint union of 4 shifted copies of `S0_in` + `{B-1, 3B-1, 4B-1}`!
    let blk (q : ℕ) : Finset ℕ := S0_in.image (fun r => q * B + r)
    let ends : Finset ℕ := {B - 1, 3 * B - 1, 4 * B - 1}
    have hS1_eq : S1 = blk 0 ∪ blk 1 ∪ blk 2 ∪ blk 3 ∪ ends := by
      ext t
      simp only [S1, blk, ends, S0_in, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hlt, hPt⟩
        set q := t / B
        set r := t % B
        have ht_eq : t = q * B + r := by dsimp only [q, r]; rw [mul_comm]; exact (Nat.div_add_mod t B).symm
        have hr_ltB : r < B := Nat.mod_lt t (by omega)
        have hq_lt4 : q < 4 := by
          by_contra hge
          have hmul : 4 * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
          omega
        have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
          match q, hq_lt4 with
          | 0, _ => Or.inl rfl
          | 1, _ => Or.inr (Or.inl rfl)
          | 2, _ => Or.inr (Or.inr (Or.inl rfl))
          | 3, _ => Or.inr (Or.inr (Or.inr rfl))
          | _ + 4, h => absurd h (by omega)
        by_cases hrend : r = B - 1
        · right
          rcases hq4 with hq | hq | hq | hq
          · left; rw [hq, hrend] at ht_eq; omega
          · exfalso
            have ht2 : t + 1 = 2 * 2 ^ (28 + 2 * k) := by rw [hq, hrend] at ht_eq; dsimp only [B] at *; omega
            have ⟨hev, _⟩ := (hP_iff t).mp hPt
            rw [ht2, show 2 * 2 ^ (28 + 2 * k) = 2 ^ (29 + 2 * k) by rw [show 29 + 2 * k = (28 + 2 * k) + 1 by omega, pow_succ]; ring,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hev; omega
          · right; left; rw [hq, hrend] at ht_eq; omega
          · right; right; rw [hq, hrend] at ht_eq; omega
        · left
          have hr_lt : r < B - 1 := by omega
          have hPr : P r := by
            rw [hP_iff]; rw [hP_iff] at hPt
            have hv := hv_block q r (by omega)
            rw [← ht_eq] at hv; rwa [← hv]
          rcases hq4 with hq | hq | hq | hq
          · left; left; left; exact ⟨r, ⟨hr_lt, hPr⟩, by rw [hq] at ht_eq; omega⟩
          · left; left; right; exact ⟨r, ⟨hr_lt, hPr⟩, by rw [hq] at ht_eq; omega⟩
          · left; right; exact ⟨r, ⟨hr_lt, hPr⟩, by rw [hq] at ht_eq; omega⟩
          · right; exact ⟨r, ⟨hr_lt, hPr⟩, by rw [hq] at ht_eq; omega⟩
      · intro h
        rcases h with ((((⟨r, ⟨hr, hPr⟩, rfl⟩ | ⟨r, ⟨hr, hPr⟩, rfl⟩) | ⟨r, ⟨hr, hPr⟩, rfl⟩) | ⟨r, ⟨hr, hPr⟩, rfl⟩) | (rfl | rfl | rfl))
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩; rw [hv_block 0 r (by omega)]; exact (hP_iff r).mp hPr
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩; rw [hv_block 1 r (by omega)]; exact (hP_iff r).mp hPr
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩; rw [hv_block 2 r (by omega)]; exact (hP_iff r).mp hPr
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩; rw [hv_block 3 r (by omega)]; exact (hP_iff r).mp hPr
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩
          rw [show B - 1 + 1 = 2 ^ (28 + 2 * k) by omega, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; omega
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩
          rw [show 3 * B - 1 + 1 = 3 * 2 ^ (28 + 2 * k) by omega,
            Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), zero_add,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; omega
        · refine ⟨by omega, (hP_iff _).mpr ?_⟩
          have h4Beq : 4 * B - 1 + 1 = 2 ^ (30 + 2 * k) := by
            have h1 : 4 * B - 1 + 1 = 4 * B := by omega
            rw [h1]; dsimp only [B]; rw [show 30 + 2 * k = (28 + 2 * k) + 2 by omega, pow_add]; ring
          rw [h4Beq, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]; omega
    have hblk_card : ∀ q : ℕ, (blk q).card = S0_in.card := fun q =>
      Finset.card_image_of_injective _ (fun a b hab => by omega)
    have hdisj_blk : ∀ q1 q2 : ℕ, q1 ≠ q2 → Disjoint (blk q1) (blk q2) := by
      intro q1 q2 hne
      refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
      obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hx2
      have h1 : r1 < B - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
      have h2 : r2 < B - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)
      have hq : q1 = q2 := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have hmul : (q1 + 1) * B ≤ q2 * B := Nat.mul_le_mul_right B hlt
          have hexp : (q1 + 1) * B = q1 * B + B := by ring
          omega
        · have hmul : (q2 + 1) * B ≤ q1 * B := Nat.mul_le_mul_right B hgt
          have hexp : (q2 + 1) * B = q2 * B + B := by ring
          omega
      exact hne hq
    have hdisj_ends : ∀ q : ℕ, Disjoint (blk q) ends := by
      intro q
      refine Finset.disjoint_left.mpr (fun x hxq hxe => ?_)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxq
      have hrlt : r < B - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hmod : (q * B + r) % B = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with he | he | he
      · rw [he, Nat.mod_eq_of_lt (by omega : B - 1 < B)] at hmod; omega
      · rw [he, show 3 * B - 1 = 2 * B + (B - 1) by omega, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega : B - 1 < B)] at hmod; omega
      · rw [he, show 4 * B - 1 = 3 * B + (B - 1) by omega, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega : B - 1 < B)] at hmod; omega
    have hends_card : ends.card = 3 := by
      dsimp only [ends]
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
    have hS1_card : S1.card = 4 * S0_in.card + 3 := by
      rw [hS1_eq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj_ends 0, hdisj_ends 1⟩, hdisj_ends 2⟩, hdisj_ends 3⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hdisj_blk 0 3 (by decide), hdisj_blk 1 3 (by decide)⟩, hdisj_blk 2 3 (by decide)⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_blk 0 2 (by decide), hdisj_blk 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj_blk 0 1 (by decide)),
        hblk_card 0, hblk_card 1, hblk_card 2, hblk_card 3, hends_card]
      omega
    change 3 * ((Finset.range (2 ^ (28 + 2 * (k + 1)))).filter (fun t => P t)).card = 2 * 4 ^ (k + 1) + 1
    rw [h4B]
    change 3 * S1.card = 2 * 4 ^ (k + 1) + 1
    change 3 * S0.card = 2 * 4 ^ k + 1 at ih
    rw [hS1_card, pow_succ]; omega

/-- **HEADLINE THEOREM 1 — UNCONDITIONAL ALL-`k ≥ 2` PROPER-PRIME-POWER KILL, ALL-EVEN-`a` KILL
(`[LS2B]`), `a ≥ 29` ODD (`99.99999975%` = `402,653,183 / 402,653,184`), & FORMAL BARRIER `#42`**:
1. **Unconditional All-`k ≥ 2` Proper-Prime-Power Exclusion & Exact `1`-Circuit Collapse (`∀ m ≥ 1, ∀ p ≥ 5` prime)**:
   If EVERY valley of a positive `3x + 1` `m`-circuit is a prime power `c.x j = p ^ (k j)` (`k j ≥ 1`), then:
   - **EVERY valley collapses literally to `c.x j = p` (`k j = 1` IDENTICALLY — 100% of ALL proper prime powers `k ≥ 2` killed unconditionally!)**;
   - Constant rise `c.a j = (p + 1).factorization 2` and constant drop `c.d j = c.d 0`;
   - Exact Steiner `1`-circuit identity `(2^(a + d) - 3^a) * p = 3^a - 2^a`, `2^a ∣ p + 1`, and pure-`ℕ` Steiner inequality `(2^(a + d) - 3^a) * (2^a - 1) < 3^a`;
   - **`a` MUST BE ODD (`100%` of ALL even `v_2(p + 1)` killed!) AND `29 ≤ a` (`p % 2^29 = 2^29 - 1`)**!
2. **Exact Converse / Formal Barrier `#42` Equivalence**:
   ANY prime `p ≥ 5` with `2^a ∥ p + 1` and `(2^(a + d) - 3^a) * p = 3^a - 2^a` (`3^a < 2^(a + d)`) builds an explicit `1`-circuit `c : MCircuitW36 1` with `c.x 0 = p`!
3. **Exact Pure-`ℕ` Residue-Class Survival Count**:
   `3 * #{t < 2^(28 + 2M) : v_2(2t+2) odd ∧ ≥ 29} = 2 * 4^M + 1` (`402,653,183 / 402,653,184 = 99.99999975%` killed!). -/
theorem universal_zero_census_prime_power_collapse_all_even_a_kill_and_formal_barrier_42 :
    -- (1) Unconditional All-k ≥ 2 Kill + Exact 1-Circuit Collapse + All-Even-a Kill + a ≥ 29 Odd
    (∀ {m : ℕ} (c : MCircuitW36 m) {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, ∃ k : ℕ, 1 ≤ k ∧ c.x j = p ^ k) →
        (∀ j : Fin m, c.x j = p) ∧
        (∀ j : Fin m, c.a j = (p + 1).factorization 2 ∧ c.d j = c.d ⟨0, c.hm⟩) ∧
        (2 ^ ((p + 1).factorization 2 + c.d ⟨0, c.hm⟩) - 3 ^ ((p + 1).factorization 2)) * p =
          3 ^ ((p + 1).factorization 2) - 2 ^ ((p + 1).factorization 2) ∧
        2 ^ ((p + 1).factorization 2) ∣ p + 1 ∧
        (2 ^ ((p + 1).factorization 2 + c.d ⟨0, c.hm⟩) - 3 ^ ((p + 1).factorization 2)) *
          (2 ^ ((p + 1).factorization 2) - 1) < 3 ^ ((p + 1).factorization 2) ∧
        (p + 1).factorization 2 % 2 = 1 ∧ 29 ≤ (p + 1).factorization 2 ∧ p % 2 ^ 29 = 2 ^ 29 - 1) ∧
    -- (2) Formal Barrier #42 Converse: prime Steiner 1-circuit solution <-> prime-power MCircuitW36 1
    (∀ {a d p : ℕ}, 1 ≤ a → 1 ≤ d → p.Prime → 5 ≤ p →
      2 ^ a ∣ p + 1 → ¬(2 ^ (a + 1) ∣ p + 1) →
      3 ^ a < 2 ^ (a + d) → (2 ^ (a + d) - 3 ^ a) * p = 3 ^ a - 2 ^ a →
        ∃ c : MCircuitW36 1, c.x ⟨0, by decide⟩ = p ∧ c.a ⟨0, by decide⟩ = a ∧ c.d ⟨0, by decide⟩ = d) ∧
    -- (3) Exact Pure-ℕ Residue-Class Density Formula (99.99999975% = 402,653,183 / 402,653,184 killed!)
    (∀ M : ℕ,
      3 * ((Finset.range (2 ^ (28 + 2 * M))).filter
        (fun t => (2 * t + 2).factorization 2 % 2 = 1 ∧ 29 ≤ (2 * t + 2).factorization 2)).card =
        2 * 4 ^ M + 1) := by
  refine ⟨?_, ?_, odd_residue_survival_count_w36⟩
  · intro m c p hp hp5 hall
    choose k hk1 hxk using hall
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    -- Step A: Every j has p ∣ 3^(a j) - 2^(a j), so a j ≥ 2, so k j MUST BE ODD!
    have hp_sub : ∀ j : Fin m, p ∣ 3 ^ (c.a j) - 2 ^ (c.a j) := by
      intro j
      have hs := c.hstep j
      have hpL : p ∣ c.x (nextIdxW36 c.hm j) * 2 ^ (c.a j + c.d j) := by
        rw [hxk]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by have := hk1 (nextIdxW36 c.hm j); omega)) _
      have hpR : p ∣ 3 ^ (c.a j) * c.x j := by
        rw [hxk]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by have := hk1 j; omega)) _
      rw [hs] at hpL
      exact (Nat.dvd_add_right hpR).mp hpL
    have ha_ge2 : ∀ j : Fin m, 2 ≤ c.a j := by
      intro j
      by_contra hlt2
      have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
      have hd := hp_sub j; rw [ha1] at hd; norm_num at hd; omega
    have hk_odd : ∀ j : Fin m, k j % 2 = 1 := by
      intro j
      by_contra hev
      -- k j even ⇒ p^(k j) = (p^(k j / 2))^2 ≡ 1 (mod 4) ⇒ p^(k j) + 1 ≡ 2 (mod 4) ⇒ a j = 1, contradiction!
      set r := k j / 2
      have hkr : k j = 2 * r := by omega
      have hmod4 : p ^ (k j) % 4 = 1 := by
        rw [hkr, mul_comm 2 r, pow_mul, sq, Nat.mul_mod]
        have hp2 : p ^ r % 2 = 1 := by
          have : ∀ t : ℕ, p ^ t % 2 = 1 := by
            intro t; induction t with | zero => simp | succ s ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
          exact this r
        have hlt4 : p ^ r % 4 < 4 := Nat.mod_lt _ (by decide)
        have h13 : p ^ r % 4 = 1 ∨ p ^ r % 4 = 3 := by omega
        rcases h13 with h | h <;> rw [h]
      have h4nd : ¬(2 ^ 2 ∣ c.x j + 1) := by rw [hxk j]; omega
      have h4d : 2 ^ 2 ∣ c.x j + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by rw [← c.ha_exact j]; exact ha_ge2 j)
      exact h4nd h4d
    -- Step B: Constant rise `c.a j = a := (p + 1).factorization 2` for ALL j!
    set a := (p + 1).factorization 2
    have ha_const : ∀ j : Fin m, c.a j = a := fun j => by
      rw [c.ha_exact j, hxk j, v2_odd_pow_add_one_w36 hp_odd (hk_odd j)]
    have ha_ge2' : 2 ≤ a := by rw [← ha_const ⟨0, c.hm⟩]; exact ha_ge2 ⟨0, c.hm⟩
    have h2a_dvd : 2 ^ a ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
    have hp_ge : 2 ^ a - 1 ≤ p := by have := Nat.le_of_dvd (by omega) h2a_dvd; omega
    -- Step C: Take `j0` minimizing `k j`: prove `k (next j0) = k j0`!
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, c.hm⟩, Finset.mem_univ _⟩
    obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image Finset.univ k hne
    have hmin_step : ∀ j : Fin m, k j = k j0 → k (nextIdxW36 c.hm j) = k j0 := by
      intro j hkj
      have hle : k j0 ≤ k (nextIdxW36 c.hm j) := hj0_min _ (Finset.mem_univ _)
      by_contra hneq
      -- Since both k j and k (next j) are odd, k (next j) ≥ k j0 + 2!
      have hge2 : k j0 + 2 ≤ k (nextIdxW36 c.hm j) := by
        have h1 := hk_odd j; have h2 := hk_odd (nextIdxW36 c.hm j); omega
      have hs := c.hstep j
      rw [ha_const j, hxk j, hxk (nextIdxW36 c.hm j), hkj] at hs
      have hpk_dvd : p ^ (k j0) ∣ 3 ^ a - 2 ^ a := by
        have hL : p ^ (k j0) ∣ p ^ (k (nextIdxW36 c.hm j)) * 2 ^ (a + c.d j) :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) _
        have hR : p ^ (k j0) ∣ 3 ^ a * p ^ (k j0) := dvd_mul_left _ _
        rw [hs] at hL; exact (Nat.dvd_add_right hR).mp hL
      obtain ⟨Q, hQ⟩ := hpk_dvd
      have hQ_lt : Q < 3 ^ a := by
        have h5 : 5 ≤ p ^ (k j0) := calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k j0) := Nat.pow_le_pow_right (by omega) (hk1 j0)
        have hle' : p ^ (k j0) * Q ≤ 3 ^ a := hQ ▸ Nat.sub_le _ _
        by_contra hge
        have hmul : 5 * 3 ^ a ≤ p ^ (k j0) * Q := Nat.mul_le_mul h5 (by omega)
        have h3pos : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
        omega
      have hdiv_eq : p ^ (k (nextIdxW36 c.hm j) - k j0) * 2 ^ (a + c.d j) = 3 ^ a + Q := by
        have hmul : p ^ (k j0) * (p ^ (k (nextIdxW36 c.hm j) - k j0) * 2 ^ (a + c.d j)) =
            p ^ (k j0) * (3 ^ a + Q) := by
          rw [← mul_assoc, ← pow_add, show k j0 + (k (nextIdxW36 c.hm j) - k j0) = k (nextIdxW36 c.hm j) by omega,
            hs, hQ]; ring
        exact Nat.mul_left_cancel (by positivity : 0 < p ^ (k j0)) hmul
      have hp2_le : (2 ^ a - 1) ^ 2 ≤ p ^ (k (nextIdxW36 c.hm j) - k j0) :=
        calc (2 ^ a - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
          _ ≤ p ^ (k (nextIdxW36 c.hm j) - k j0) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2_le : 2 * 2 ^ a ≤ 2 ^ (a + c.d j) := by
        have hd1 : a + 1 ≤ a + c.d j := by have := c.hd_pos j; omega
        calc 2 * 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ (a + c.d j) := Nat.pow_le_pow_right (by decide) hd1
      have hcb := three_pow_lt_two_pow_sub_one_cube_w36 ha_ge2'
      have h2a_gt : 2 ^ a - 1 < 2 ^ a := by have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide); omega
      have hprod_gt : 3 ^ a < 2 ^ a * (2 ^ a - 1) ^ 2 := by
        calc 3 ^ a < (2 ^ a - 1) ^ 3 := hcb
          _ = (2 ^ a - 1) * (2 ^ a - 1) ^ 2 := by ring
          _ ≤ 2 ^ a * (2 ^ a - 1) ^ 2 := Nat.mul_le_mul_right _ (le_of_lt h2a_gt)
      have hprod_le := Nat.mul_le_mul hp2_le h2_le
      have : 2 * (2 ^ a * (2 ^ a - 1) ^ 2) ≤ p ^ (k (nextIdxW36 c.hm j) - k j0) * 2 ^ (a + c.d j) := by
        calc 2 * (2 ^ a * (2 ^ a - 1) ^ 2) = (2 ^ a - 1) ^ 2 * (2 * 2 ^ a) := by ring
          _ ≤ p ^ (k (nextIdxW36 c.hm j) - k j0) * 2 ^ (a + c.d j) := hprod_le
      omega
    -- Step D: Orbit propagation ⇒ k j = k j0 CONSTANT for ALL j!
    have hk_const : ∀ j : Fin m, k j = k j0 := nextIdx_orbit_all_w36 c.hm j0 rfl hmin_step
    -- Step E: Constant valley ⇒ (2^(a + d j) - 3^a) * p^(k j0) = 3^a - 2^a!
    have h1cyc : ∀ j : Fin m, 3 ^ a < 2 ^ (a + c.d j) ∧
        (2 ^ (a + c.d j) - 3 ^ a) * p ^ (k j0) = 3 ^ a - 2 ^ a := by
      intro j
      have hs := c.hstep j
      rw [ha_const j, hxk j, hxk (nextIdxW36 c.hm j), hk_const j, hk_const (nextIdxW36 c.hm j)] at hs
      have hpos : 0 < 3 ^ a - 2 ^ a := by have := two_pow_lt_three_pow_w36 (by omega : 1 ≤ a); omega
      have hlt : 3 ^ a < 2 ^ (a + c.d j) := by
        by_contra hle
        have : p ^ (k j0) * 2 ^ (a + c.d j) ≤ 3 ^ a * p ^ (k j0) := by
          rw [mul_comm (3 ^ a)]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨hlt, ?_⟩
      have hz : (((2 ^ (a + c.d j) - 3 ^ a) * p ^ (k j0) : ℕ) : ℤ) = ((3 ^ a - 2 ^ a : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt), Nat.cast_sub (le_of_lt (two_pow_lt_three_pow_w36 (by omega : 1 ≤ a)))]
        have hsz : ((p ^ (k j0) : ℕ) : ℤ) * ((2 ^ (a + c.d j) : ℕ) : ℤ) =
            ((3 ^ a : ℕ) : ℤ) * ((p ^ (k j0) : ℕ) : ℤ) + (((3 ^ a - 2 ^ a : ℕ) : ℤ)) := by exact_mod_cast hs
        rw [Nat.cast_sub (le_of_lt (two_pow_lt_three_pow_w36 (by omega : 1 ≤ a)))] at hsz
        push_cast at hsz ⊢; linarith
      exact Int.ofNat.inj hz
    -- Step F: KILL ALL PROPER PRIME POWERS `k j0 ≥ 2` (`k j0` odd ⇒ `k j0 ≥ 3` ⇒ `(2^a - 1)^3 < 3^a`, IMPOSSIBLE!)
    have hk0_eq1 : k j0 = 1 := by
      by_contra hne1
      have hk3 : 3 ≤ k j0 := by have := hk1 j0; have := hk_odd j0; omega
      have ⟨hlt, heq⟩ := h1cyc ⟨0, c.hm⟩
      have hp3_le : (2 ^ a - 1) ^ 3 ≤ 3 ^ a - 2 ^ a := by
        have h1 : 1 ≤ 2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a := by omega
        calc (2 ^ a - 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge 3
          _ ≤ p ^ (k j0) := Nat.pow_le_pow_right (by omega) hk3
          _ = 1 * p ^ (k j0) := (one_mul _).symm
          _ ≤ (2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a) * p ^ (k j0) := Nat.mul_le_mul_right _ h1
          _ = 3 ^ a - 2 ^ a := heq
      have hcb := three_pow_lt_two_pow_sub_one_cube_w36 ha_ge2'
      have hsub_le : 3 ^ a - 2 ^ a ≤ 3 ^ a := Nat.sub_le _ _
      omega
    have hx_eq_p : ∀ j : Fin m, c.x j = p := fun j => by rw [hxk j, hk_const j, hk0_eq1, pow_one]
    have hd_const : ∀ j : Fin m, c.d j = c.d ⟨0, c.hm⟩ := by
      intro j
      have ⟨hlt_j, heq_j⟩ := h1cyc j
      have ⟨hlt_0, heq_0⟩ := h1cyc ⟨0, c.hm⟩
      rw [hk0_eq1, pow_one] at heq_j heq_0
      have hsub_eq : 2 ^ (a + c.d j) - 3 ^ a = 2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a :=
        Nat.mul_right_cancel (by omega : 0 < p) (heq_j.trans heq_0.symm)
      have h2_eq : 2 ^ (a + c.d j) = 2 ^ (a + c.d ⟨0, c.hm⟩) := by omega
      have hsum_eq := Nat.pow_right_injective (by decide : 2 ≤ 2) h2_eq
      omega
    have ⟨hlt_0, heq_0⟩ := h1cyc ⟨0, c.hm⟩
    rw [hk0_eq1, pow_one] at heq_0
    have hsteiner : (2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a) * (2 ^ a - 1) < 3 ^ a := by
      calc (2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a) * (2 ^ a - 1)
          ≤ (2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a) * p := Nat.mul_le_mul_left _ hp_ge
        _ = 3 ^ a - 2 ^ a := heq_0
        _ < 3 ^ a := by
            have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
            have := two_pow_lt_three_pow_w36 (by omega : 1 ≤ a); omega
    have ⟨ha_odd, ha_ge29⟩ :=
      prime_dvd_three_sub_two_pow_and_two_pow_dvd_succ_bound_w36 (by omega) hp hp5
        ⟨2 ^ (a + c.d ⟨0, c.hm⟩) - 3 ^ a, by rw [mul_comm]; exact heq_0.symm⟩ h2a_dvd
    have hp_mod29 : p % 2 ^ 29 = 2 ^ 29 - 1 := by
      have h29 : 2 ^ 29 ∣ p + 1 := dvd_trans (Nat.pow_dvd_pow 2 ha_ge29) h2a_dvd
      obtain ⟨q, hq⟩ := h29
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hp_q : p = 2 ^ 29 * (q - 1) + (2 ^ 29 - 1) := by
        have : 2 ^ 29 * q = 2 ^ 29 * (q - 1) + 2 ^ 29 := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hp_q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
    exact ⟨hx_eq_p, fun j => ⟨ha_const j, hd_const j⟩, heq_0, h2a_dvd, hsteiner, ha_odd, ha_ge29, hp_mod29⟩
  · -- (2) Formal Barrier #42 Converse: build explicit MCircuitW36 1!
    intro a d p ha hd hp hp5 h2a h2a_nd h3lt heq
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have ha_ex : a = (p + 1).factorization 2 := by
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2a
      have hlt : ¬(a + 1 ≤ (p + 1).factorization 2) := fun h =>
        h2a_nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
      omega
    refine ⟨{
      hm := by decide
      x := fun _ => p
      a := fun _ => a
      d := fun _ => d
      hx_ge3 := fun _ => by omega
      hx_odd := fun _ => hp_odd
      ha_pos := fun _ => ha
      hd_pos := fun _ => hd
      ha_exact := fun _ => ha_ex
      hstep := fun _ => by
        have hz : ((p * 2 ^ (a + d) : ℕ) : ℤ) = ((3 ^ a * p + (3 ^ a - 2 ^ a) : ℕ) : ℤ) := by
          have heqz : (((2 ^ (a + d) - 3 ^ a) * p : ℕ) : ℤ) = ((3 ^ a - 2 ^ a : ℕ) : ℤ) := by exact_mod_cast heq
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h3lt)] at heqz
          push_cast at heqz ⊢; linarith
        exact Int.ofNat.inj hz
    }, rfl, rfl, rfl⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 2 — FIRST-PRINCIPLES PURE-`ℕ` HENSEL `2`-ADIC ROOT
--     LOCK (`[LT2A]`), `d = 5` BOOTSTRAP PAST `b ≥ 5,381,430` & `n ≥ 3,587,624`,
--     & FORMAL BARRIER `#43` (`2`-ADIC MAHLER/BAKER EQUIVALENCE!)
-- ============================================================================

/-- Fast structural-fuel binary modular exponentiation `powModFuelW36 base exp mod fuel = base ^ exp % mod`. -/
private def powModFuelW36 (base exp mod : ℕ) : ℕ → ℕ
  | 0 => 1 % mod
  | fuel + 1 =>
    if exp = 0 then 1 % mod
    else
      let half := powModFuelW36 base (exp / 2) mod fuel
      let sq := (half * half) % mod
      if exp % 2 = 0 then sq else (sq * (base % mod)) % mod

private lemma powModFuel_eq_w36 (base exp mod fuel : ℕ) (hf : exp < 2 ^ fuel) :
    powModFuelW36 base exp mod fuel = base ^ exp % mod := by
  induction fuel generalizing exp with
  | zero =>
    have he0 : exp = 0 := by norm_num at hf; omega
    subst he0; simp [powModFuelW36]
  | succ k ih =>
    simp only [powModFuelW36]
    by_cases he0 : exp = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv_lt : exp / 2 < 2 ^ k := by rw [pow_succ] at hf; omega
      rw [ih (exp / 2) hdiv_lt]
      have hsq : (base ^ (exp / 2) % mod * (base ^ (exp / 2) % mod)) % mod =
          base ^ (2 * (exp / 2)) % mod := by
        rw [← Nat.mul_mod, ← pow_add, show exp / 2 + exp / 2 = 2 * (exp / 2) by omega]
      by_cases hev : exp % 2 = 0
      · simp only [hev, ↓reduceIte, hsq]
        rw [show 2 * (exp / 2) = exp by omega]
      · simp only [hev, ↓reduceIte, hsq]
        rw [← Nat.mul_mod, ← pow_succ, show 2 * (exp / 2) + 1 = exp by omega]

/-- First-principles `2`-adic logarithm congruence equivalence (`∀ d ≥ 4, ∀ b ≥ 1`):
`3^(2^(d-2) * r1) ≡ 3^(2^(d-2) * r2) (mod 2^(b + d)) ↔ r1 ≡ r2 (mod 2^b)`! -/
private lemma two_adic_exp_cong_iff_w36 {d b : ℕ} (hd4 : 4 ≤ d) (_hb1 : 1 ≤ b) (r1 r2 : ℕ) :
    3 ^ (2 ^ (d - 2) * r1) % 2 ^ (b + d) = 3 ^ (2 ^ (d - 2) * r2) % 2 ^ (b + d) ↔
      r1 % 2 ^ b = r2 % 2 ^ b := by
  have hmod_sub_iff : ∀ (M u v : ℕ), u ≤ v → (u % M = v % M ↔ M ∣ v - u) := by
    intro M u v huv
    constructor
    · intro hmod
      have hu := Nat.div_add_mod u M
      have hv := Nat.div_add_mod v M
      have hle_div : u / M ≤ v / M := Nat.div_le_div_right huv
      refine ⟨v / M - u / M, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    · intro ⟨k, hk⟩
      have hv : v = u + M * k := by omega
      rw [hv, Nat.add_mul_mod_self_left]
  have hordered : ∀ u v : ℕ, u ≤ v →
      (3 ^ (2 ^ (d - 2) * u) % 2 ^ (b + d) = 3 ^ (2 ^ (d - 2) * v) % 2 ^ (b + d) ↔
        u % 2 ^ b = v % 2 ^ b) := by
    intro u v huv
    have hpow_le : 3 ^ (2 ^ (d - 2) * u) ≤ 3 ^ (2 ^ (d - 2) * v) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ huv)
    rw [hmod_sub_iff (2 ^ b) u v huv, hmod_sub_iff (2 ^ (b + d)) _ _ hpow_le]
    have hfac : 3 ^ (2 ^ (d - 2) * v) - 3 ^ (2 ^ (d - 2) * u) =
        3 ^ (2 ^ (d - 2) * u) * (3 ^ (2 ^ (d - 2) * (v - u)) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, ← mul_add,
        show u + (v - u) = v by omega]
    rw [hfac]
    have hcop : Nat.Coprime (2 ^ (b + d)) (3 ^ (2 ^ (d - 2) * u)) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    have hcop_iff : 2 ^ (b + d) ∣ 3 ^ (2 ^ (d - 2) * u) * (3 ^ (2 ^ (d - 2) * (v - u)) - 1) ↔
        2 ^ (b + d) ∣ 3 ^ (2 ^ (d - 2) * (v - u)) - 1 :=
      ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
    rw [hcop_iff]
    by_cases hvu : v = u
    · subst hvu; simp
    · set Δ := v - u
      have hΔ_pos : 1 ≤ Δ := by omega
      have h2d2_ev : 2 ∣ 2 ^ (d - 2) := dvd_pow_self 2 (by omega)
      have hne_odd : ¬((2 ^ (d - 2) * Δ) % 2 = 1) := by obtain ⟨k, hk⟩ := h2d2_ev; rw [hk, mul_assoc]; omega
      have hlte := two_adic_lte_three_pow_sub_one_w36 (2 ^ (d - 2) * Δ)
        (Nat.mul_pos (by positivity) (by omega))
      simp only [hne_odd, ↓reduceIte] at hlte
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hlte
      have h3_ne : 3 ^ (2 ^ (d - 2) * Δ) - 1 ≠ 0 := by
        have h1 : 1 ≤ 2 ^ (d - 2) * Δ := Nat.mul_pos (by positivity) (by omega)
        have : 3 ≤ 3 ^ (2 ^ (d - 2) * Δ) := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (2 ^ (d - 2) * Δ) := Nat.pow_le_pow_right (by decide) h1
        omega
      rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h3_ne, hlte,
        Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)]
      omega
  rcases le_total r1 r2 with hle | hle
  · exact hordered r1 r2 hle
  · have := hordered r2 r1 hle
    exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩

/-- Universal Hensel existence & uniqueness of the `2`-adic root `rstar < 2^b` solving
`3^(2^(d-2) * rstar) ≡ 2^d + 1 (mod 2^(b + d))` (`∀ d ≥ 4, ∀ b ≥ 1`)! -/
private lemma two_adic_root_exists_unique_w36 {d : ℕ} (hd4 : 4 ≤ d) :
    ∀ b : ℕ, 1 ≤ b →
      ∃! rstar : ℕ, rstar < 2 ^ b ∧
        3 ^ (2 ^ (d - 2) * rstar) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d) := by
  intro b hb
  -- First prove existence by induction on b ≥ 1 (Hensel lifting!).
  have hex : ∃ rstar : ℕ, rstar < 2 ^ b ∧
      3 ^ (2 ^ (d - 2) * rstar) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d) := by
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨1, by decide, ?_⟩
        rw [mul_one]
        have h2d2_ev : 2 ∣ 2 ^ (d - 2) := dvd_pow_self 2 (by omega)
        have hne_odd : ¬(2 ^ (d - 2) % 2 = 1) := by obtain ⟨t, ht⟩ := h2d2_ev; rw [ht]; omega
        have hlte := two_adic_lte_three_pow_sub_one_w36 (2 ^ (d - 2)) (Nat.one_le_pow _ _ (by decide))
        simp only [hne_odd, ↓reduceIte, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hlte
        have hne0 : 3 ^ (2 ^ (d - 2)) - 1 ≠ 0 := by
          have : 3 ≤ 3 ^ (2 ^ (d - 2)) := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ (2 ^ (d - 2)) := Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide))
          omega
        have h2d : 2 ^ d ∣ 3 ^ (2 ^ (d - 2)) - 1 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mpr (by omega)
        have h2dp1 : ¬(2 ^ (d + 1) ∣ 3 ^ (2 ^ (d - 2)) - 1) := fun h => by
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp h; omega
        obtain ⟨q, hq⟩ := h2d
        have hq_odd : q % 2 = 1 := by
          by_contra hev
          have h2q : 2 ∣ q := by omega
          obtain ⟨q', hq'⟩ := h2q
          exact h2dp1 ⟨q', by rw [hq, hq', pow_succ]; ring⟩
        have h1 : 1 ≤ 3 ^ (2 ^ (d - 2)) := Nat.one_le_pow _ _ (by decide)
        have hmod : 3 ^ (2 ^ (d - 2)) = 2 ^ (1 + d) * (q / 2) + (2 ^ d + 1) := by
          have hpow : 2 ^ (1 + d) = 2 * 2 ^ d := by rw [pow_add, pow_one]
          have hq2 : q = 2 * (q / 2) + 1 := by omega
          have h3 : 3 ^ (2 ^ (d - 2)) = 2 ^ d * q + 1 := by omega
          calc 3 ^ (2 ^ (d - 2)) = 2 ^ d * q + 1 := h3
            _ = 2 ^ d * (2 * (q / 2) + 1) + 1 := by rw [← hq2]
            _ = (2 * 2 ^ d) * (q / 2) + (2 ^ d + 1) := by ring
            _ = 2 ^ (1 + d) * (q / 2) + (2 ^ d + 1) := by rw [← hpow]
        have hlt_mod : 2 ^ d + 1 < 2 ^ (1 + d) := by
          rw [pow_add, pow_one]
          have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
      · obtain ⟨r, hr_lt, hr_mod⟩ := ih (by omega)
        -- Lift `r` to either `r` or `r + 2^k` mod `2^(k + 1 + d)`!
        by_cases hhit : 3 ^ (2 ^ (d - 2) * r) % 2 ^ (k + 1 + d) = (2 ^ d + 1) % 2 ^ (k + 1 + d)
        · exact ⟨r, lt_trans hr_lt (by rw [pow_succ]; omega), hhit⟩
        · refine ⟨r + 2 ^ k, by rw [pow_succ]; omega, ?_⟩
          have hpow_step : 2 ^ (k + 1 + d) = 2 * 2 ^ (k + d) := by
            rw [show k + 1 + d = (k + d) + 1 by omega, pow_succ]; ring
          -- Since r already matches mod 2^(k+d) and fails mod 2^(k+1+d), they differ by EXACTLY 2^(k+d) mod 2^(k+1+d)!
          have hstep_v2 : (3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) - 3 ^ (2 ^ (d - 2) * r)).factorization 2 = k + d := by
            have hfac : 3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) - 3 ^ (2 ^ (d - 2) * r) =
                3 ^ (2 ^ (d - 2) * r) * (3 ^ (2 ^ (k + d - 2)) - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, mul_add]
              have hexp : 2 ^ (d - 2) * 2 ^ k = 2 ^ (k + d - 2) := by rw [← pow_add]; congr 1; omega
              rw [hexp]
            rw [hfac]
            have hne0 : 3 ^ (2 ^ (k + d - 2)) - 1 ≠ 0 := by
              have : 3 ≤ 3 ^ (2 ^ (k + d - 2)) := calc 3 = 3 ^ 1 := (pow_one 3).symm
                _ ≤ 3 ^ (2 ^ (k + d - 2)) := Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide))
              omega
            have h3nd : ¬(2 ∣ 3 ^ (2 ^ (d - 2) * r)) := fun h =>
              absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)
            have h2e : 2 ∣ 2 ^ (k + d - 2) := dvd_pow_self 2 (by omega)
            have hne_o : ¬(2 ^ (k + d - 2) % 2 = 1) := by obtain ⟨t, ht⟩ := h2e; rw [ht]; omega
            have hlte := two_adic_lte_three_pow_sub_one_w36 (2 ^ (k + d - 2)) (Nat.one_le_pow _ _ (by decide))
            simp only [hne_o, ↓reduceIte, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hlte
            rw [Nat.factorization_mul (by positivity) hne0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd h3nd, zero_add, hlte]; omega
          have hlt_pow : 3 ^ (2 ^ (d - 2) * r) < 3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) := by
            apply Nat.pow_lt_pow_right (by decide)
            have h1 : 0 < 2 ^ (d - 2) := by positivity
            have h2 : 0 < 2 ^ k := by positivity
            nlinarith
          have h2kd : 2 ^ (k + d) ∣ 3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) - 3 ^ (2 ^ (d - 2) * r) :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
          have h2kd1 : ¬(2 ^ (k + 1 + d) ∣ 3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) - 3 ^ (2 ^ (d - 2) * r)) := fun h => by
            have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h; omega
          obtain ⟨q, hq⟩ := h2kd
          have hq_odd : q % 2 = 1 := by
            by_contra hev
            have h2q : 2 ∣ q := by omega
            obtain ⟨q', hq'⟩ := h2q
            exact h2kd1 ⟨q', by rw [hq, hq', hpow_step]; ring⟩
          have hM : 3 ^ (2 ^ (d - 2) * (r + 2 ^ k)) = 3 ^ (2 ^ (d - 2) * r) + 2 ^ (k + d) * q := by omega
          set B := 2 ^ (k + d)
          have hB_pos : 0 < B := by positivity
          have hbit : (3 ^ (2 ^ (d - 2) * (r + 2 ^ k))) % (2 * B) =
              ((3 ^ (2 ^ (d - 2) * r)) % (2 * B) + B) % (2 * B) := by
            rw [hM, show q = 2 * (q / 2) + 1 by omega, mul_add, mul_one,
              show 3 ^ (2 ^ (d - 2) * r) + (B * (2 * (q / 2)) + B) =
                (3 ^ (2 ^ (d - 2) * r) + B) + (2 * B) * (q / 2) by ring,
              Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_of_lt (by omega : B < 2 * B)]
          set a := 3 ^ (2 ^ (d - 2) * r) % (2 * B)
          set c := (2 ^ d + 1) % (2 * B)
          have ha_lt : a < 2 * B := Nat.mod_lt _ (by omega)
          have hc_lt : c < 2 * B := Nat.mod_lt _ (by omega)
          have hmod_eq : a % B = c % B := by
            dsimp only [a, c]
            rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod]; exact hr_mod
          have ha_ne_c : a ≠ c := by rw [hpow_step] at hhit; exact hhit
          have ha_div : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
          have hc_div : c = B * (c / B) + c % B := (Nat.div_add_mod c B).symm
          have ha_lt2 : a / B < 2 := by
            by_contra hge
            have hmul : B * 2 ≤ B * (a / B) := Nat.mul_le_mul_left B (by omega)
            omega
          have hc_lt2 : c / B < 2 := by
            by_contra hge
            have hmul : B * 2 ≤ B * (c / B) := Nat.mul_le_mul_left B (by omega)
            omega
          have ha_q : a / B = 0 ∨ a / B = 1 :=
            match a / B, ha_lt2 with
            | 0, _ => Or.inl rfl
            | 1, _ => Or.inr rfl
            | _ + 2, h => absurd h (by omega)
          have hc_q : c / B = 0 ∨ c / B = 1 :=
            match c / B, hc_lt2 with
            | 0, _ => Or.inl rfl
            | 1, _ => Or.inr rfl
            | _ + 2, h => absurd h (by omega)
          rw [hpow_step, hbit]
          rcases ha_q with ha0 | ha1 <;> rcases hc_q with hc0 | hc1
          · exfalso; rw [ha0] at ha_div; rw [hc0] at hc_div; omega
          · rw [ha0] at ha_div; rw [hc1] at hc_div
            have : a + B = c := by omega
            rw [this, Nat.mod_eq_of_lt hc_lt]
          · rw [ha1] at ha_div; rw [hc0] at hc_div
            have : a + B = 2 * B + c := by omega
            rw [this, show 2 * B + c = c + (2 * B) * 1 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
          · exfalso; rw [ha1] at ha_div; rw [hc1] at hc_div; omega
  obtain ⟨rstar, hr_lt, hr_mod⟩ := hex
  refine ⟨rstar, ⟨hr_lt, hr_mod⟩, ?_⟩
  intro r' ⟨hr'_lt, hr'_mod⟩
  have hcong := (two_adic_exp_cong_iff_w36 hd4 hb r' rstar).mp (hr'_mod.trans hr_mod.symm)
  rwa [Nat.mod_eq_of_lt hr'_lt, Nat.mod_eq_of_lt hr_lt] at hcong

/-- **HEADLINE THEOREM 2 — FIRST-PRINCIPLES PURE-`ℕ` HENSEL `2`-ADIC ROOT LOCK (`[LT2A]`),
`d = 5` BOOTSTRAP PAST `b ≥ 5,381,430` & `n ≥ 3,587,624`, & FORMAL BARRIER `#43`**:
1. **Exact `2`-Adic Logarithm Congruence Equivalence (`∀ d ≥ 4, ∀ b ≥ 1`)**:
   `3^(2^(d-2) * r1) % 2^(b + d) = 3^(2^(d-2) * r2) % 2^(b + d) ↔ r1 % 2^b = r2 % 2^b`;
2. **Universal Hensel Existence & Uniqueness (`∀ d ≥ 4, ∀ b ≥ 1`)**:
   `∃! rstar < 2^b, 3^(2^(d-2) * rstar) % 2^(b + d) = (2^d + 1) % 2^(b + d)`;
3. **Universal Odd-`d ≥ 5` Mixed `{2, 3}`-Smooth Seam Lock**:
   Every solution `3^n - 1 = 2^d * (2^b * 3^g + 1)` (`d ≥ 5` odd, `b ≥ 1`) satisfies
   `g = 1 + d.factorization 3` AND `n = 2^(d - 2) * r` (`r` odd) locked to `r_*(d, b) mod 2^b`;
4. **Exact `d = 5` Bootstrap & Formal Barrier `#43` (`ZERO` Baker, `ZERO` Census!)**:
   Every solution `3^n - 1 = 2^5 * (2^b * 3^g + 1)` (`1 ≤ b`) forces:
   `g = 1`, `n = 8 * r` (`r` odd), **`r % 2^20 = 448453`**, **`448453 ≤ r`**, **`5381430 ≤ b`**, **`3587624 ≤ n`**,
   AND **`(3^(8 * r) - 33).factorization 2 = b + 5`** with **`12 * r < (3^(8 * r) - 33).factorization 2 + 2`**
   (Formal Barrier `#43`: closing all `b ≥ 1` at `d = 5` is equivalent to the `2`-adic Mahler/Baker bound
   `v_2(3^(8 * r) - 33) ≤ 12 * r - 2`!). -/
theorem universal_zero_census_two_adic_root_lock_and_formal_barrier_43 :
    -- (1) Exact 2-adic logarithm congruence equivalence
    (∀ {d b : ℕ}, 4 ≤ d → 1 ≤ b → ∀ r1 r2 : ℕ,
      3 ^ (2 ^ (d - 2) * r1) % 2 ^ (b + d) = 3 ^ (2 ^ (d - 2) * r2) % 2 ^ (b + d) ↔
        r1 % 2 ^ b = r2 % 2 ^ b) ∧
    -- (2) Universal Hensel existence & uniqueness of r_*(d, b) mod 2^b
    (∀ {d b : ℕ}, 4 ≤ d → 1 ≤ b →
      ∃! rstar : ℕ, rstar < 2 ^ b ∧
        3 ^ (2 ^ (d - 2) * rstar) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d)) ∧
    -- (3) Exact odd-d ≥ 5 Mixed {2,3}-Smooth Seam Lock
    (∀ {d n b g : ℕ}, 5 ≤ d → d % 2 = 1 → 1 ≤ b →
      3 ^ n - 1 = 2 ^ d * (2 ^ b * 3 ^ g + 1) →
        g = 1 + d.factorization 3 ∧
        ∃ r : ℕ, r % 2 = 1 ∧ n = 2 ^ (d - 2) * r ∧
          3 ^ (2 ^ (d - 2) * r) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d)) ∧
    -- (4) Exact d = 5 Bootstrap past b ≥ 5,381,430 & n ≥ 3,587,624 + Formal Barrier #43
    (∀ {n b g : ℕ}, 1 ≤ b → 3 ^ n - 1 = 2 ^ 5 * (2 ^ b * 3 ^ g + 1) →
      g = 1 ∧ ∃ r : ℕ, r % 2 = 1 ∧ n = 8 * r ∧ r % 2 ^ 20 = 448453 ∧
        448453 ≤ r ∧ 5381430 ≤ b ∧ 3587624 ≤ n ∧
        (3 ^ (8 * r) - 33).factorization 2 = b + 5 ∧
        12 * r < (3 ^ (8 * r) - 33).factorization 2 + 2) := by
  have h3 : ∀ {d n b g : ℕ}, 5 ≤ d → d % 2 = 1 → 1 ≤ b →
      3 ^ n - 1 = 2 ^ d * (2 ^ b * 3 ^ g + 1) →
        g = 1 + d.factorization 3 ∧
        ∃ r : ℕ, r % 2 = 1 ∧ n = 2 ^ (d - 2) * r ∧
          3 ^ (2 ^ (d - 2) * r) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d) := by
    intro d n b g hd5 hd_odd hb1 heq
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
    have hsum : 3 ^ n = 2 ^ (b + d) * 3 ^ g + (2 ^ d + 1) := by
      have hmul : 2 ^ d * (2 ^ b * 3 ^ g + 1) = 2 ^ (b + d) * 3 ^ g + 2 ^ d := by
        rw [mul_add, mul_one, pow_add]; ring
      omega
    have hn_gt_g : g < n := by
      by_contra hle
      have h3le : 3 ^ n ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) (by omega)
      have h2ge : 1 ≤ 2 ^ (b + d) := Nat.one_le_pow _ _ (by decide)
      have hmul : 3 ^ g ≤ 2 ^ (b + d) * 3 ^ g := by
        simpa using Nat.mul_le_mul_right (3 ^ g) h2ge
      have h2d1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    have hv3_2d1 : (2 ^ d + 1).factorization 3 = 1 + d.factorization 3 :=
      three_adic_lte_two_pow_add_one_w36 (by omega) hd_odd
    have hg_eq : g = 1 + d.factorization 3 := by
      set w := 1 + d.factorization 3
      have h3w_dvd : 3 ^ w ∣ 2 ^ d + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mpr (by omega)
      have h3wp1_nd : ¬(3 ^ (w + 1) ∣ 2 ^ d + 1) := fun h => by
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h; omega
      by_cases hlt : g < w
      · exfalso
        have h3gp1_n : 3 ^ (g + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
        have h3gp1_2d : 3 ^ (g + 1) ∣ 2 ^ d + 1 := dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h3w_dvd
        have h3gp1_t : 3 ^ (g + 1) ∣ 2 ^ (b + d) * 3 ^ g :=
          (Nat.dvd_add_left h3gp1_2d).mp (hsum ▸ h3gp1_n)
        obtain ⟨k, hk⟩ := h3gp1_t
        have h3_2 : 3 ∣ 2 ^ (b + d) := by
          have : 3 ^ g * (2 ^ (b + d)) = 3 ^ g * (3 * k) := by rw [pow_succ] at hk; linarith
          exact ⟨k, Nat.mul_left_cancel (by positivity : 0 < 3 ^ g) this⟩
        exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2) (by decide)
      · by_cases hgt : w < g
        · exfalso
          have h3wp1_n : 3 ^ (w + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
          have h3wp1_t : 3 ^ (w + 1) ∣ 2 ^ (b + d) * 3 ^ g :=
            dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) _
          exact h3wp1_nd ((Nat.dvd_add_right h3wp1_t).mp (hsum ▸ h3wp1_n))
        · omega
    have hodd_rhs : (2 ^ b * 3 ^ g + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := this; rw [hk, mul_assoc]; omega
    have hv2_lhs : (3 ^ n - 1).factorization 2 = d := by
      rw [heq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ b * 3 ^ g + 1)), add_zero]
    have hn1 : 1 ≤ n := by omega
    have hlte := two_adic_lte_three_pow_sub_one_w36 n hn1
    have hn_ev : ¬(n % 2 = 1) := fun h => by simp only [h, ↓reduceIte] at hlte; omega
    simp only [hn_ev, ↓reduceIte] at hlte
    have hv2_n : n.factorization 2 = d - 2 := by omega
    have h2d2_dvd : 2 ^ (d - 2) ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
    obtain ⟨r, hr_eq⟩ := h2d2_dvd
    have hr_odd : r % 2 = 1 := by
      by_contra hev
      have h2r : 2 ∣ r := by omega
      obtain ⟨r', hr'⟩ := h2r
      have h2d1 : 2 ^ (d - 1) ∣ n := ⟨r', by rw [hr_eq, hr', show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2d1; omega
    have hmod : 3 ^ (2 ^ (d - 2) * r) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d) := by
      rw [← hr_eq, hsum, Nat.mul_add_mod]
    exact ⟨hg_eq, r, hr_odd, hr_eq, hmod⟩
  refine ⟨fun hd4 hb1 => two_adic_exp_cong_iff_w36 hd4 hb1,
    fun hd4 hb1 => two_adic_root_exists_unique_w36 hd4 _ hb1,
    h3, ?_⟩
  -- (4) Exact d = 5 Bootstrap past b ≥ 5,381,430 & n ≥ 3,587,624 + Formal Barrier #43!
  intro n b g hb1 heq
  obtain ⟨hg_eq, r, hr_odd, hn_eq, hmod⟩ := h3 (by decide) (by decide) hb1 heq
  have hg1 : g = 1 := by
    rw [hg_eq, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 5))]
  norm_num at hn_eq hmod
  have h1 : 1 ≤ 3 ^ (8 * r) := Nat.one_le_pow _ _ (by decide)
  have hsum : 3 ^ (8 * r) = 3 * 2 ^ (b + 5) + 33 := by
    rw [hn_eq, hg1, pow_one] at heq
    have hmul : 2 ^ 5 * (2 ^ b * 3 + 1) = 3 * 2 ^ (b + 5) + 32 := by rw [pow_add]; ring
    omega
  -- Exact 2-adic valuation of 3^(8*r) - 33 = 3 * 2^(b+5):
  have hv2_33 : (3 ^ (8 * r) - 33).factorization 2 = b + 5 := by
    have hsub : 3 ^ (8 * r) - 33 = 3 * 2 ^ (b + 5) := by omega
    rw [hsub, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), zero_add,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  -- Size sandwich: 2^(12*r) < 3^(8*r) = 3*2^(b+5) + 33 < 4*2^(b+5) = 2^(b+7) ⇒ 12*r < b + 7!
  have h12r_lt : 12 * r < b + 7 := by
    have hr1 : 1 ≤ r := by omega
    have h2_12 : 2 ^ (12 * r) < 3 ^ (8 * r) := by
      rw [show 12 * r = 12 * r by rfl, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 2 ^ 12 < 3 ^ 8) (by omega)
    have hlt_b7 : 3 ^ (8 * r) < 2 ^ (b + 7) := by
      have h33_lt : 33 < 2 ^ (b + 5) := by
        have : 64 ≤ 2 ^ (b + 5) := calc 64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2b7 : 2 ^ (b + 7) = 4 * 2 ^ (b + 5) := by rw [show b + 7 = (b + 5) + 2 by omega, pow_add]; ring
      omega
    have hlt_pow : 2 ^ (12 * r) < 2 ^ (b + 7) := lt_trans h2_12 hlt_b7
    by_contra hge
    have : 2 ^ (b + 7) ≤ 2 ^ (12 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Step 1 of bootstrap: kill r = 1 ⇒ r ≥ 3 ⇒ 12*3 < b + 7 ⇒ b ≥ 30 ≥ 8!
  have hr_ne1 : r ≠ 1 := by
    intro hr1'; rw [hr1'] at hsum; norm_num at hsum
    have h17 : 17 ∣ 2 ^ (b + 5) := by
      have h17_mul : 17 ∣ 3 * 2 ^ (b + 5) := ⟨384, by omega⟩
      exact (by decide : Nat.Coprime 17 3).dvd_of_dvd_mul_left h17_mul
    exact absurd (Nat.le_of_dvd (by decide) ((by decide : Nat.Prime 17).dvd_of_dvd_pow h17)) (by decide)
  have hb_ge20 : 20 ≤ b := by omega
  -- Step 2 of bootstrap: since b ≥ 20, `3^(8*r) ≡ 33 (mod 2^25)` ⇒ UNIQUE root `r % 2^20 = 448453`!
  have hmod25 : 3 ^ (2 ^ (5 - 2) * r) % 2 ^ (20 + 5) = (2 ^ 5 + 1) % 2 ^ (20 + 5) := by
    have h25_dvd : 2 ^ 25 ∣ 2 ^ (b + 5) := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := h25_dvd
    have hsum25 : 3 ^ (8 * r) = 2 ^ 25 * (3 * q) + 33 := by rw [hsum, hq]; ring
    rw [show 2 ^ (5 - 2) = 8 by decide, show 2 ^ (20 + 5) = 2 ^ 25 by decide,
      show (2 ^ 5 + 1) % 2 ^ 25 = 33 by decide, hsum25, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hroot25 : 3 ^ (2 ^ (5 - 2) * 448453) % 2 ^ (20 + 5) = (2 ^ 5 + 1) % 2 ^ (20 + 5) := by
    rw [show 2 ^ (5 - 2) * 448453 = 3587624 by decide, show 2 ^ (20 + 5) = 33554432 by decide,
      show (2 ^ 5 + 1) % 33554432 = 33 by decide,
      ← powModFuel_eq_w36 3 3587624 33554432 25 (by decide)]
    decide
  have hr_mod20 : r % 2 ^ 20 = 448453 := by
    have hcong := (two_adic_exp_cong_iff_w36 (by decide : 4 ≤ 5) (by decide : 1 ≤ 20) r 448453).mp
      (hmod25.trans hroot25.symm)
    rw [Nat.mod_eq_of_lt (by decide : 448453 < 2 ^ 20)] at hcong
    exact hcong
  have hr_ge : 448453 ≤ r := by
    have : r % 2 ^ 20 ≤ r := Nat.mod_le _ _
    omega
  exact ⟨hg1, r, hr_odd, hn_eq, hr_mod20, hr_ge, by omega, by omega, hv2_33, by omega⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 3 — UNIVERSAL ZERO-SMOOTHNESS `2`-ADIC `(x_j - 1)`
--     DESCENT-CHAIN LAW, WEIGHTED RISE-SURPLUS INEQUALITY, & ODD-PRIME
--     `(x_j - 1)` LTE TRINITY COMPLETION (`∀ m ≥ 1`, `∀ p ≥ 3` PRIME!)
-- ============================================================================

private lemma geom_sum_mul_sub_w36 {x y : ℕ} (h : y ≤ x) (n : ℕ) :
    (x - y) * ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) = x ^ n - y ^ n := by
  have hle_pow : y ^ n ≤ x ^ n := Nat.pow_le_pow_left h n
  have hz : (((x - y) * ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) : ℕ) : ℤ) =
      ((x ^ n - y ^ n : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_sub hle_pow]
    push_cast
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, mul_one]
      have hshift : ∑ i ∈ Finset.range k, (x : ℤ) ^ i * (y : ℤ) ^ (k - i) =
          (y : ℤ) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i * (y : ℤ) ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]; ring
      rw [mul_add, hshift]
      have hmul : ((x : ℤ) - (y : ℤ)) * ((y : ℤ) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i * (y : ℤ) ^ (k - 1 - i)) =
          (y : ℤ) * (((x : ℤ) - (y : ℤ)) * ∑ i ∈ Finset.range k, (x : ℤ) ^ i * (y : ℤ) ^ (k - 1 - i)) := by ring
      rw [hmul, ih (Nat.pow_le_pow_left h k)]; rw [pow_succ, pow_succ]; ring
  exact Int.ofNat.inj hz

private lemma odd_prime_lte_coprime_step_w36 {p x y n : ℕ} (hp : p.Prime)
    (hyx : y < x) (hdvd : p ∣ x - y) (hpy : ¬(p ∣ y)) (hpn : ¬(p ∣ n)) (hn1 : 1 ≤ n) :
    (x ^ n - y ^ n).factorization p = (x - y).factorization p := by
  set S := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hfac : x ^ n - y ^ n = (x - y) * S := (geom_sum_mul_sub_w36 (le_of_lt hyx) n).symm
  have hS_pos : 0 < S := by
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hge : x ^ 0 * y ^ (n - 1 - 0) ≤ S :=
      Finset.single_le_sum (f := fun i => x ^ i * y ^ (n - 1 - i)) (fun _ _ => Nat.zero_le _) h0
    have hypos : 1 ≤ y := by
      by_contra h0'; have : y = 0 := by omega
      exact hpy (this ▸ dvd_zero p)
    have : 1 ≤ x ^ 0 * y ^ (n - 1 - 0) := by rw [pow_zero, one_mul]; exact Nat.one_le_pow _ _ hypos
    omega
  have hp_nd_S : ¬(p ∣ S) := by
    intro hpS
    have hxy_z : (x : ZMod p) = (y : ZMod p) := by
      have h0 : ((x - y : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (x - y) p).mpr hdvd
      rw [Nat.cast_sub (le_of_lt hyx)] at h0; exact sub_eq_zero.mp h0
    have hS_z : (S : ZMod p) = (n : ZMod p) * (y : ZMod p) ^ (n - 1) := by
      dsimp only [S]; push_cast
      have hterm : ∀ i ∈ Finset.range n, (x : ZMod p) ^ i * (y : ZMod p) ^ (n - 1 - i) = (y : ZMod p) ^ (n - 1) := by
        intro i hi; have hin : i < n := Finset.mem_range.mp hi
        rw [hxy_z, ← pow_add, show i + (n - 1 - i) = n - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hS0 : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
    rw [hS0] at hS_z
    have hp_mul : p ∣ n * y ^ (n - 1) := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hS_z.symm)
    rcases hp.dvd_mul.mp hp_mul with h1 | h2
    · exact hpn h1
    · exact hpy (hp.dvd_of_dvd_pow h2)
  rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp_nd_S, add_zero]

private lemma odd_prime_lte_prime_step_w36 {p x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hyx : y < x) (hdvd : p ∣ x - y) (hpy : ¬(p ∣ y)) :
    (x ^ p - y ^ p).factorization p = (x - y).factorization p + 1 := by
  set S := ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)
  have hfac : x ^ p - y ^ p = (x - y) * S := (geom_sum_mul_sub_w36 (le_of_lt hyx) p).symm
  have hy1 : 1 ≤ y := by
    by_contra h0; have : y = 0 := by omega
    exact hpy (this ▸ dvd_zero p)
  have hS_ne : S ≠ 0 := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hge : x ^ 0 * y ^ (p - 1 - 0) ≤ S :=
      Finset.single_le_sum (f := fun i => x ^ i * y ^ (p - 1 - i)) (fun _ _ => Nat.zero_le _) h0
    have : 1 ≤ x ^ 0 * y ^ (p - 1 - 0) := by rw [pow_zero, one_mul]; exact Nat.one_le_pow _ _ hy1
    omega
  set d := x - y
  have hx_eq : x = y + d := by omega
  have hd2_zero : (d : ZMod (p ^ 2)) ^ 2 = 0 := by
    have hsq : p ^ 2 ∣ d ^ 2 := by obtain ⟨k, hk⟩ := hdvd; exact ⟨k ^ 2, by rw [hk]; ring⟩
    exact_mod_cast (ZMod.natCast_eq_zero_iff (d ^ 2) (p ^ 2)).mpr hsq
  have hpow_z : ∀ i : ℕ, ((y + d : ZMod (p ^ 2)) ^ i) * (y : ZMod (p ^ 2)) =
      (y : ZMod (p ^ 2)) ^ (i + 1) + (i : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ i * (d : ZMod (p ^ 2)) := by
    intro i; induction i with
    | zero => simp
    | succ k ih =>
      calc ((y + d : ZMod (p ^ 2)) ^ (k + 1)) * (y : ZMod (p ^ 2))
          = (y + d : ZMod (p ^ 2)) * (((y + d : ZMod (p ^ 2)) ^ k) * (y : ZMod (p ^ 2))) := by rw [pow_succ]; ring
        _ = (y + d : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (k + 1) +
            (k : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ k * (d : ZMod (p ^ 2))) := by rw [ih]
        _ = (y : ZMod (p ^ 2)) ^ (k + 2) + ((k + 1 : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ (k + 1) * (d : ZMod (p ^ 2)) +
            (k : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ k * (d : ZMod (p ^ 2)) ^ 2 := by push_cast; ring
        _ = (y : ZMod (p ^ 2)) ^ (k + 2) + ((k + 1 : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ (k + 1) * (d : ZMod (p ^ 2)) := by
            rw [hd2_zero, mul_zero, add_zero]
  have hsum_i_dvd : p ∣ ∑ i ∈ Finset.range p, i := by
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have h2sum_all : ∀ N : ℕ, 2 * ∑ i ∈ Finset.range N, i = N * (N - 1) := by
      intro N; induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
    have h2sum := h2sum_all p
    refine ⟨(p - 1) / 2, ?_⟩
    have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
    have hmul : 2 * ∑ i ∈ Finset.range p, i = 2 * (p * ((p - 1) / 2)) := by
      calc 2 * ∑ i ∈ Finset.range p, i = p * (p - 1) := h2sum
        _ = p * (2 * ((p - 1) / 2)) := by rw [← hp1]
        _ = 2 * (p * ((p - 1) / 2)) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
  have hd_sum_zero : (d : ZMod (p ^ 2)) * ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) = 0 := by
    have hmul : p ^ 2 ∣ d * ∑ i ∈ Finset.range p, i := by
      obtain ⟨a, ha⟩ := hdvd; obtain ⟨b, hb⟩ := hsum_i_dvd; exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact_mod_cast (ZMod.natCast_eq_zero_iff (d * ∑ i ∈ Finset.range p, i) (p ^ 2)).mpr hmul
  have hyS_z : ((y * S : ℕ) : ZMod (p ^ 2)) = ((p * y ^ p : ℕ) : ZMod (p ^ 2)) := by
    dsimp only [S]; push_cast; rw [Finset.mul_sum]
    have hstep : ∑ i ∈ Finset.range p, (y : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i)) =
        ∑ i ∈ Finset.range p, ((y : ZMod (p ^ 2)) ^ p + (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2)))) := by
      apply Finset.sum_congr rfl; intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have hxz : (x : ZMod (p ^ 2)) = (y : ZMod (p ^ 2)) + (d : ZMod (p ^ 2)) := by rw [hx_eq]; push_cast; rfl
      calc (y : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i))
          = (((y + d : ZMod (p ^ 2)) ^ i) * (y : ZMod (p ^ 2))) * (y : ZMod (p ^ 2)) ^ (p - 1 - i) := by rw [hxz]; ring
        _ = ((y : ZMod (p ^ 2)) ^ (i + 1) + (i : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ i * (d : ZMod (p ^ 2))) *
            (y : ZMod (p ^ 2)) ^ (p - 1 - i) := by rw [hpow_z i]
        _ = (y : ZMod (p ^ 2)) ^ (i + 1) * (y : ZMod (p ^ 2)) ^ (p - 1 - i) +
            (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i) * (d : ZMod (p ^ 2))) := by ring
        _ = (y : ZMod (p ^ 2)) ^ p + (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2))) := by
            rw [← pow_add, ← pow_add, show i + 1 + (p - 1 - i) = p by omega, show i + (p - 1 - i) = p - 1 by omega]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have hkill : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2))) = 0 := by
      have hcast : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) = ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
      rw [hcast]
      calc ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2)))
          = (y : ZMod (p ^ 2)) ^ (p - 1) * ((d : ZMod (p ^ 2)) * ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2))) := by ring
        _ = 0 := by rw [hd_sum_zero, mul_zero]
    rw [hkill, add_zero]
  have hp_dvd_S : p ∣ S := by
    have hmod_eq : (y * S) % p ^ 2 = (p * y ^ p) % p ^ 2 := by
      have := congrArg ZMod.val hyS_z; rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    have hp_yS : p ∣ y * S := by
      have h1 : (y * S) % p = ((y * S) % (p ^ 2)) % p := by rw [sq]; exact (Nat.mod_mul_right_mod _ _ _).symm
      have h2 : (p * y ^ p) % p = ((p * y ^ p) % (p ^ 2)) % p := by rw [sq]; exact (Nat.mod_mul_right_mod _ _ _).symm
      rw [hmod_eq, ← h2] at h1; exact Nat.dvd_of_mod_eq_zero (by rw [h1, Nat.mul_mod_right])
    exact ((hp.coprime_iff_not_dvd).mpr hpy).dvd_of_dvd_mul_left hp_yS
  have hp2_nd_S : ¬(p ^ 2 ∣ S) := by
    intro hp2S
    have h0 : ((y * S : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr (dvd_mul_of_dvd_right hp2S y)
    rw [hyS_z] at h0
    have hp2_pyp : p ^ 2 ∣ p * y ^ p := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp h0
    have hp_yp : p ∣ y ^ p := by
      obtain ⟨t, ht⟩ := hp2_pyp; rw [sq] at ht
      exact ⟨t, Nat.mul_left_cancel (by omega : 0 < p) (by rw [← mul_assoc]; exact ht)⟩
    exact hpy (hp.dvd_of_dvd_pow hp_yp)
  have hS_v : S.factorization p = 1 := by
    have hge := (Nat.Prime.pow_dvd_iff_le_factorization hp hS_ne).mp (by rw [pow_one]; exact hp_dvd_S)
    have hlt : ¬(2 ≤ S.factorization p) := fun h => hp2_nd_S ((Nat.Prime.pow_dvd_iff_le_factorization hp hS_ne).mpr h)
    omega
  rw [hfac, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply, hS_v]

private lemma odd_prime_lte_w36 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ n : ℕ, 1 ≤ n → ∀ {x y : ℕ}, y < x → p ∣ x - y → ¬(p ∣ y) →
      (x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x y hyx hdvd hpy
    by_cases hpn : p ∣ n
    · obtain ⟨k, hnk⟩ := hpn
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        rw [this, mul_zero] at hnk; omega
      have hk_lt : k < n := by nlinarith
      have hlt_k : y ^ k < x ^ k := Nat.pow_lt_pow_left hyx (by omega)
      have hdvd_k : p ∣ x ^ k - y ^ k := by
        rw [← geom_sum_mul_sub_w36 (le_of_lt hyx) k]; exact dvd_mul_of_dvd_left hdvd _
      have hpy_k : ¬(p ∣ y ^ k) := fun h => hpy (hp.dvd_of_dvd_pow h)
      have hpow_eq : x ^ n - y ^ n = (x ^ k) ^ p - (y ^ k) ^ p := by rw [hnk, mul_comm p k, pow_mul, pow_mul]
      have hvn : n.factorization p = k.factorization p + 1 := by
        rw [hnk, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.Prime.factorization_self hp]; omega
      rw [hpow_eq, odd_prime_lte_prime_step_w36 hp hp3 hlt_k hdvd_k hpy_k,
        ih k hk_lt hk1 hyx hdvd hpy, hvn]; ring
    · rw [odd_prime_lte_coprime_step_w36 hp hyx hdvd hpy hpn hn,
        Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]

/-- **HEADLINE THEOREM 3 — UNIVERSAL ZERO-SMOOTHNESS `2`-ADIC `(x_j - 1)` DESCENT-CHAIN LAW,
WEIGHTED RISE-SURPLUS INEQUALITY, & ODD-PRIME `(x_j - 1)` LTE TRINITY COMPLETION (`∀ m ≥ 1`)**:
1. **Universal Zero-Smoothness `2`-Adic `(x_j - 1)` Step & Iterated `t`-Step Descent-Chain Law**:
   - `3 ≤ v_2(x_j - 1) → c.a j = 1 ∧ c.d j = 1 ∧ 4 * (x_{next j} - 1) = 3 * (x_j - 1) ∧ v_2(x_{next j} - 1) = v_2(x_j - 1) - 2`;
   - `v_2(x_j - 1) = 2 → c.a j = 1 ∧ 2 ≤ c.d j`;
   - Iterated `t`-step chain (`2 * t + 1 ≤ v_2(x_j - 1)`): `∀ s < t, a = d = 1`, `4^t (x_{next^t j} - 1) = 3^t (x_j - 1)`, `v_2(x_{next^t j} - 1) = v_2(x_j - 1) - 2t`!
2. **Universal Zero-Smoothness `4 ∣ x_j - 1` Global Exclusion & Weighted Rise-Surplus Inequality**:
   - `¬(∀ j : Fin m, 4 ∣ c.x j - 1)`!
   - `#{j : 3 ≤ b_j} + 5 * #{j : b_j = 2} + ∑_{b_j = 1} 4 * c.d j < ∑_{b_j = 1} 3 * c.a j`!
3. **Universal Zero-Smoothness Odd-Prime `p`-Adic `(x_j - 1)` Drop-Minus-One Law (`p = 3` & `∀ p ≥ 5` prime)**:
   - `p = 3`: `c.a j = 1 → 2 ≤ c.d j → 3 ∣ x_j - 1 → 3 ∣ x_{next j} - 1 → 2 * 3^(min(v_3(x_j-1), v_3(x_{next j}-1)) - 1) ∣ c.d j - 1`;
   - `∀ p ≥ 5` prime: `c.a j = 1 → 2 ≤ c.d j → p ∣ x_j - 1 → p ∣ x_{next j} - 1 → ord_p(2) * p^(min(v_p(x_j-1), v_p(x_{next j}-1)) - w_p) ∣ c.d j - 1`! -/
theorem universal_zero_census_two_adic_minus_one_descent_chain_and_general_odd_prime_minus_one_lte_laws
    {m : ℕ} (c : MCircuitW36 m) :
    -- (1) Universal 2-adic (x_j - 1) step & iterated t-step descent-chain laws
    ((∀ j : Fin m, 3 ≤ (c.x j - 1).factorization 2 →
        c.a j = 1 ∧ c.d j = 1 ∧ 4 * (c.x (nextIdxW36 c.hm j) - 1) = 3 * (c.x j - 1) ∧
        (c.x (nextIdxW36 c.hm j) - 1).factorization 2 = (c.x j - 1).factorization 2 - 2) ∧
      (∀ j : Fin m, (c.x j - 1).factorization 2 = 2 → c.a j = 1 ∧ 2 ≤ c.d j) ∧
      (∀ (j : Fin m) (t : ℕ), 2 * t + 1 ≤ (c.x j - 1).factorization 2 →
        (∀ s : ℕ, s < t → c.a ((nextIdxW36 c.hm)^[s] j) = 1 ∧ c.d ((nextIdxW36 c.hm)^[s] j) = 1) ∧
        4 ^ t * (c.x ((nextIdxW36 c.hm)^[t] j) - 1) = 3 ^ t * (c.x j - 1) ∧
        (c.x ((nextIdxW36 c.hm)^[t] j) - 1).factorization 2 = (c.x j - 1).factorization 2 - 2 * t)) ∧
    -- (2) Universal 4 ∣ (x_j - 1) exclusion & weighted rise-surplus inequality
    (¬(∀ j : Fin m, 4 ∣ c.x j - 1) ∧
      (Finset.univ.filter (fun j : Fin m => 3 ≤ (c.x j - 1).factorization 2)).card +
        5 * (Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 2)).card +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1), 4 * c.d j <
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1), 3 * c.a j) ∧
    -- (3) Odd-prime (p = 3 & ∀ p ≥ 5 prime) (x_j - 1) ultrametric drop-minus-one laws
    ((∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j → 3 ∣ c.x j - 1 → 3 ∣ c.x (nextIdxW36 c.hm j) - 1 →
        2 * 3 ^ (min ((c.x j - 1).factorization 3) ((c.x (nextIdxW36 c.hm j) - 1).factorization 3) - 1) ∣ c.d j - 1) ∧
      (∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j →
        p ∣ c.x j - 1 → p ∣ c.x (nextIdxW36 c.hm j) - 1 →
          orderOf (2 : ZMod p) *
            p ^ (min ((c.x j - 1).factorization p) ((c.x (nextIdxW36 c.hm j) - 1).factorization p) -
              (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j - 1)) := by
  have hb_ge1 : ∀ j : Fin m, 1 ≤ (c.x j - 1).factorization 2 := by
    intro j; have hx3 := c.hx_ge3 j; have hodd := c.hx_odd j
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by rw [pow_one]; omega)
  -- Helper: 2 ≤ v_2(x_j - 1) ⇒ c.a j = 1
  have ha1_of_b2 : ∀ j : Fin m, 2 ≤ (c.x j - 1).factorization 2 → c.a j = 1 := by
    intro j hb2
    have hx3 := c.hx_ge3 j
    have h4 : 4 ∣ c.x j - 1 := by
      simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hb2
    have h4nd : ¬(2 ^ 2 ∣ c.x j + 1) := by omega
    have hlt2 : ¬(2 ≤ c.a j) := fun h => by
      rw [c.ha_exact j] at h
      exact h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
    have := c.ha_pos j; omega
  -- (1a) 3 ≤ b_j ⇒ a_j = 1, d_j = 1, 4*(x_{next j} - 1) = 3*(x_j - 1), b_{next j} = b_j - 2
  have hstep_ge3 : ∀ j : Fin m, 3 ≤ (c.x j - 1).factorization 2 →
      c.a j = 1 ∧ c.d j = 1 ∧ 4 * (c.x (nextIdxW36 c.hm j) - 1) = 3 * (c.x j - 1) ∧
      (c.x (nextIdxW36 c.hm j) - 1).factorization 2 = (c.x j - 1).factorization 2 - 2 := by
    intro j hb3
    have hx3 := c.hx_ge3 j
    have ha1 := ha1_of_b2 j (by omega)
    have h8 : 8 ∣ c.x j - 1 := by
      simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hb3
    have hs := c.hstep j; rw [ha1, pow_one, show (3 - 2 ^ 1 : ℕ) = 1 by decide] at hs
    have hodd1 := c.hx_odd (nextIdxW36 c.hm j); have hx3_1 := c.hx_ge3 (nextIdxW36 c.hm j)
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have h8L : 8 ∣ c.x (nextIdxW36 c.hm j) * 2 ^ (1 + c.d j) :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 3 ≤ 1 + c.d j by have := c.hd_pos j; omega)) _
      rw [hs] at h8L; omega
    rw [hd1] at hs; norm_num at hs
    have h4eq : 4 * (c.x (nextIdxW36 c.hm j) - 1) = 3 * (c.x j - 1) := by omega
    have hv2_eq : (c.x (nextIdxW36 c.hm j) - 1).factorization 2 = (c.x j - 1).factorization 2 - 2 := by
      have hfac := congrArg (fun t => t.factorization 2) h4eq
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), zero_add] at hfac
      omega
    exact ⟨ha1, hd1, h4eq, hv2_eq⟩
  -- (1b) b_j = 2 ⇒ a_j = 1 ∧ 2 ≤ d_j
  have hstep_eq2 : ∀ j : Fin m, (c.x j - 1).factorization 2 = 2 → c.a j = 1 ∧ 2 ≤ c.d j := by
    intro j hb2
    have hx3 := c.hx_ge3 j
    have ha1 := ha1_of_b2 j (by omega)
    have h4 : 4 ∣ c.x j - 1 := by
      simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega : 2 ≤ (c.x j - 1).factorization 2)
    have h8nd : ¬(2 ^ 3 ∣ c.x j - 1) := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h; omega
    have hs := c.hstep j; rw [ha1, pow_one, show (3 - 2 ^ 1 : ℕ) = 1 by decide] at hs
    have hodd1 := c.hx_odd (nextIdxW36 c.hm j)
    have hd2 : 2 ≤ c.d j := by
      by_contra hlt2; have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
      rw [hd1] at hs; norm_num at hs; norm_num at h8nd; omega
    exact ⟨ha1, hd2⟩
  -- (1c) Iterated t-step descent chain
  have hchain : ∀ (j : Fin m) (t : ℕ), 2 * t + 1 ≤ (c.x j - 1).factorization 2 →
      (∀ s : ℕ, s < t → c.a ((nextIdxW36 c.hm)^[s] j) = 1 ∧ c.d ((nextIdxW36 c.hm)^[s] j) = 1) ∧
      4 ^ t * (c.x ((nextIdxW36 c.hm)^[t] j) - 1) = 3 ^ t * (c.x j - 1) ∧
      (c.x ((nextIdxW36 c.hm)^[t] j) - 1).factorization 2 = (c.x j - 1).factorization 2 - 2 * t := by
    intro j t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hle
      obtain ⟨hprev, hmul, hv2⟩ := ih (by omega)
      set jk := (nextIdxW36 c.hm)^[k] j
      have hbk_ge3 : 3 ≤ (c.x jk - 1).factorization 2 := by dsimp only [jk]; rw [hv2]; omega
      obtain ⟨hak, hdk, h4k, hvk⟩ := hstep_ge3 jk hbk_ge3
      refine ⟨fun s hs => ?_, ?_, ?_⟩
      · by_cases hsk : s = k
        · subst hsk; exact ⟨hak, hdk⟩
        · exact hprev s (by omega)
      · rw [Function.iterate_succ_apply']
        calc 4 ^ (k + 1) * (c.x (nextIdxW36 c.hm jk) - 1)
            = 4 ^ k * (4 * (c.x (nextIdxW36 c.hm jk) - 1)) := by rw [pow_succ]; ring
          _ = 4 ^ k * (3 * (c.x jk - 1)) := by rw [h4k]
          _ = 3 * (4 ^ k * (c.x jk - 1)) := by ring
          _ = 3 * (3 ^ k * (c.x j - 1)) := by rw [hmul]
          _ = 3 ^ (k + 1) * (c.x j - 1) := by rw [pow_succ]; ring
      · rw [Function.iterate_succ_apply']; change (c.x (nextIdxW36 c.hm jk) - 1).factorization 2 = _; rw [hvk, hv2]; omega
  -- (2) Weighted rise-surplus inequality & 4 ∣ x_j - 1 exclusion
  have hsurplus :
      (Finset.univ.filter (fun j : Fin m => 3 ≤ (c.x j - 1).factorization 2)).card +
        5 * (Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 2)).card +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1), 4 * c.d j <
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1), 3 * c.a j := by
    let S3 := Finset.univ.filter (fun j : Fin m => 3 ≤ (c.x j - 1).factorization 2)
    let S2 := Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 2)
    let S1 := Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1)
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun j h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun j h1 h3 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega)
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun j h2 h3 => by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega)
    have hunion : S1 ∪ S2 ∪ S3 = Finset.univ := by
      ext j; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hb_ge1 j; omega
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have h4B := circuit_four_B_lt_three_K_clean_w36 c
    have hsum_d : 4 * circuitSumDW36 c = (∑ j ∈ S1, 4 * c.d j) + (∑ j ∈ S2, 4 * c.d j) + (∑ j ∈ S3, 4 * c.d j) := by
      dsimp only [circuitSumDW36]; rw [Finset.mul_sum, ← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have hsum_a : 3 * circuitSumAW36 c = (∑ j ∈ S1, 3 * c.a j) + (∑ j ∈ S2, 3 * c.a j) + (∑ j ∈ S3, 3 * c.a j) := by
      dsimp only [circuitSumAW36]; rw [Finset.mul_sum, ← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have hS3_d : ∑ j ∈ S3, 4 * c.d j = 4 * S3.card := by
      have hpt : ∀ j ∈ S3, 4 * c.d j = 4 := fun j hj => by rw [(hstep_ge3 j (Finset.mem_filter.mp hj).2).2.1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS3_a : ∑ j ∈ S3, 3 * c.a j = 3 * S3.card := by
      have hpt : ∀ j ∈ S3, 3 * c.a j = 3 := fun j hj => by rw [(hstep_ge3 j (Finset.mem_filter.mp hj).2).1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS2_a : ∑ j ∈ S2, 3 * c.a j = 3 * S2.card := by
      have hpt : ∀ j ∈ S2, 3 * c.a j = 3 := fun j hj => by rw [(hstep_eq2 j (Finset.mem_filter.mp hj).2).1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hS2_d : 8 * S2.card ≤ ∑ j ∈ S2, 4 * c.d j := by
      have hpt : ∀ j ∈ S2, 8 ≤ 4 * c.d j := fun j hj => by have := (hstep_eq2 j (Finset.mem_filter.mp hj).2).2; omega
      have hle := Finset.sum_le_sum hpt
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle; exact hle
    change S3.card + 5 * S2.card + ∑ j ∈ S1, 4 * c.d j < ∑ j ∈ S1, 3 * c.a j
    omega
  have hno_all4 : ¬(∀ j : Fin m, 4 ∣ c.x j - 1) := by
    intro hall4
    have hS1_empty : Finset.univ.filter (fun j : Fin m => (c.x j - 1).factorization 2 = 1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hx3 := c.hx_ge3 j
      have h4_j : 2 ^ 2 ∣ c.x j - 1 := by simpa using hall4 j
      have hge2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4_j
      omega
    rw [hS1_empty, Finset.sum_empty, Finset.sum_empty] at hsurplus; omega
  -- (3) Odd-prime (p = 3 & ∀ p ≥ 5 prime) (x_j - 1) ultrametric drop-minus-one laws!
  have h4sub : ∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j →
      4 * (2 ^ (c.d j - 1) - 1) + 2 ^ (1 + c.d j) * (c.x (nextIdxW36 c.hm j) - 1) = 3 * (c.x j - 1) := by
    intro j ha1 hd2
    have hs := c.hstep j; rw [ha1, pow_one, show (3 - 2 ^ 1 : ℕ) = 1 by decide] at hs
    have hx3 := c.hx_ge3 j; have hx3_1 := c.hx_ge3 (nextIdxW36 c.hm j)
    have h1 : 1 ≤ 2 ^ (c.d j - 1) := Nat.one_le_pow _ _ (by decide)
    have h2p : 2 ^ (1 + c.d j) = 4 * 2 ^ (c.d j - 1) := by
      rw [show 1 + c.d j = (c.d j - 1) + 2 by omega, pow_add]; ring
    have hz : ((4 * (2 ^ (c.d j - 1) - 1) + 2 ^ (1 + c.d j) * (c.x (nextIdxW36 c.hm j) - 1) : ℕ) : ℤ) =
        ((3 * (c.x j - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_mul, Nat.cast_sub (by omega)]
      have hsz : ((c.x (nextIdxW36 c.hm j) : ℕ) : ℤ) * ((2 ^ (1 + c.d j) : ℕ) : ℤ) =
          3 * ((c.x j : ℕ) : ℤ) + 1 := by exact_mod_cast hs
      have h2pz : ((2 ^ (1 + c.d j) : ℕ) : ℤ) = 4 * ((2 ^ (c.d j - 1) : ℕ) : ℤ) := by exact_mod_cast h2p
      push_cast at hsz h2pz ⊢; linarith
    exact Int.ofNat.inj hz
  have hp3_law : ∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j → 3 ∣ c.x j - 1 → 3 ∣ c.x (nextIdxW36 c.hm j) - 1 →
      2 * 3 ^ (min ((c.x j - 1).factorization 3) ((c.x (nextIdxW36 c.hm j) - 1).factorization 3) - 1) ∣ c.d j - 1 := by
    intro j ha1 hd2 h3j h3nx
    have hx3 := c.hx_ge3 j; have hx3_1 := c.hx_ge3 (nextIdxW36 c.hm j)
    set k := min ((c.x j - 1).factorization 3) ((c.x (nextIdxW36 c.hm j) - 1).factorization 3)
    have hk1 : 1 ≤ k := le_min (Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3j)
      (Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3nx)
    have h3k_j : 3 ^ k ∣ c.x j - 1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (min_le_left _ _)
    have h3k_nx : 3 ^ k ∣ c.x (nextIdxW36 c.hm j) - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (min_le_right _ _)
    have heq := h4sub j ha1 hd2
    have h3k_4 : 3 ^ k ∣ 4 * (2 ^ (c.d j - 1) - 1) :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right h3k_nx _)).mp (heq.symm ▸ dvd_mul_of_dvd_right h3k_j 3)
    have hcop : Nat.Coprime (3 ^ k) 4 := (by decide : Nat.Coprime 3 4).pow_left k
    have h3k_2 : 3 ^ k ∣ 2 ^ (c.d j - 1) - 1 := hcop.dvd_of_dvd_mul_left h3k_4
    have h3_2 : 3 ∣ 2 ^ (c.d j - 1) - 1 := dvd_trans (dvd_pow_self 3 (by omega)) h3k_2
    have h1 : 1 ≤ 2 ^ (c.d j - 1) := Nat.one_le_pow _ _ (by decide)
    have hdm1_ev : (c.d j - 1) % 2 = 0 := (two_pow_mod3_eq_one_iff_even_w36 (c.d j - 1)).mp (by omega)
    have hdm1_ge2 : 2 ≤ c.d j - 1 := by omega
    have hlte := three_adic_lte_two_pow_sub_one_w36 (c.d j - 1) hdm1_ge2 hdm1_ev
    have h2ne : 2 ^ (c.d j - 1) - 1 ≠ 0 := by
      have : 4 ≤ 2 ^ (c.d j - 1) := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (c.d j - 1) := Nat.pow_le_pow_right (by decide) hdm1_ge2
      omega
    have hk_le : k ≤ 1 + (c.d j - 1).factorization 3 := by
      rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2ne).mp h3k_2
    have h3_dm1 : 3 ^ (k - 1) ∣ c.d j - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
    have h2_dm1 : 2 ∣ c.d j - 1 := by omega
    exact ((by decide : Nat.Coprime 2 3).pow_right (k - 1)).mul_dvd_of_dvd_of_dvd h2_dm1 h3_dm1
  have hp5_law : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j →
      p ∣ c.x j - 1 → p ∣ c.x (nextIdxW36 c.hm j) - 1 →
        orderOf (2 : ZMod p) *
          p ^ (min ((c.x j - 1).factorization p) ((c.x (nextIdxW36 c.hm j) - 1).factorization p) -
            (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j - 1 := by
    intro p hp hp5 j ha1 hd2 hpj hpnx
    have : NeZero p := ⟨by omega⟩
    have hx3 := c.hx_ge3 j; have hx3_1 := c.hx_ge3 (nextIdxW36 c.hm j)
    set o2 := orderOf (2 : ZMod p)
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have h2_val : (2 : ZMod p).val = 2 := by simpa using ZMod.val_natCast_of_lt (a := 2) (n := p) (by omega)
    have hgcd2 : Nat.gcd 2 p = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by rw [ZMod.mul_inv_eq_gcd, h2_val, hgcd2]; simp
    have hinv2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    let u2 : (ZMod p)ˣ := ⟨2, (2 : ZMod p)⁻¹, h2inv, hinv2⟩
    have ho2_pos : 0 < o2 := by
      dsimp only [o2]; change 0 < orderOf (u2 : ZMod p); rw [orderOf_units]; exact orderOf_pos u2
    have hp_dvd_2o : p ∣ 2 ^ o2 - 1 := by
      have hpow : (2 : ZMod p) ^ o2 = 1 := pow_orderOf_eq_one (2 : ZMod p)
      have h0 : ((2 ^ o2 - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; rw [hpow, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    set k := min ((c.x j - 1).factorization p) ((c.x (nextIdxW36 c.hm j) - 1).factorization p)
    have hk1 : 1 ≤ k := le_min (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpj)
      (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpnx)
    have hpk_j : p ^ k ∣ c.x j - 1 := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_left _ _)
    have hpk_nx : p ^ k ∣ c.x (nextIdxW36 c.hm j) - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_right _ _)
    have heq := h4sub j ha1 hd2
    have hpk_4 : p ^ k ∣ 4 * (2 ^ (c.d j - 1) - 1) :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right hpk_nx _)).mp (heq.symm ▸ dvd_mul_of_dvd_right hpk_j 3)
    have hcop : Nat.Coprime (p ^ k) 4 :=
      ((hp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).pow k 2
    have hpk_2 : p ^ k ∣ 2 ^ (c.d j - 1) - 1 := hcop.dvd_of_dvd_mul_left hpk_4
    have hp_2 : p ∣ 2 ^ (c.d j - 1) - 1 := dvd_trans (dvd_pow_self p (by omega)) hpk_2
    have ho2_dm1 : o2 ∣ c.d j - 1 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have h0 : ((2 ^ (c.d j - 1) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_2
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at h0; push_cast at h0; exact sub_eq_zero.mp h0
    obtain ⟨q, hq_eq⟩ := ho2_dm1
    have hq1 : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq_eq; omega
    have h2o_gt1 : 1 < 2 ^ o2 := by
      have : 2 ≤ 2 ^ o2 := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ o2 := Nat.pow_le_pow_right (by decide) ho2_pos
      omega
    have hlte := odd_prime_lte_w36 hp (by omega) q hq1 h2o_gt1 hp_dvd_2o
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    rw [one_pow, ← pow_mul, ← hq_eq] at hlte
    have h2ne : 2 ^ (c.d j - 1) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d j - 1) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk_le : k ≤ (2 ^ o2 - 1).factorization p + q.factorization p := by
      rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization hp h2ne).mp hpk_2
    have hpw_q : p ^ (k - (2 ^ o2 - 1).factorization p) ∣ q :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega)
    rw [hq_eq]; exact Nat.mul_dvd_mul_left o2 hpw_q
  exact ⟨⟨hstep_ge3, hstep_eq2, hchain⟩, ⟨hno_all4, hsurplus⟩, ⟨hp3_law, hp5_law⟩⟩

-- ============================================================================
-- §5. HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` SHARP
--     WITNESSES!) & UNIFIED CAPSTONE MASTER
-- ============================================================================

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!)**:
1. **Prime-Power Valley Falsification on `3x - 1` `{5, 7}` & `5x + 1` `{17, 43, 27}`**:
   Both `5 = 5^1, 7 = 7^1` (`3x - 1`) and `17 = 17^1, 43 = 43^1, 27 = 3^3` (`5x + 1`) are prime powers!
2. **Prime-Power Even-`a` Falsification on `ℤ_{(2)}` `1`-Circuit `5/7`**:
   `a = 2` EVEN, prime numerator `5`, breaking `a % 2 = 1` because denominator `7 > 1`!
3. **Formal Barrier `#42` Exact `ℤ_{(2)}` `1`-Circuit Witness `19/5`**:
   `a = 3 < 29`, `d = 2`, prime numerator `19`, `(2^5 - 3^3) * 19 = 5 * (3^3 - 2^3)`, breaking `2^a ∣ p + 1` & `29 ≤ a`!
4. **`[LT2A]` `2`-Adic Root Lock Verification Witnesses**:
   `3^(8 * 5) % 2^11 = 33`, `3^(8 * 197) % 2^13 = 33`, AND `3^(8 * 448453) % 2^25 = 33`!
5. **Universal `4 ∣ x_j - 1` Falsification on `ℤ_{(2)}` `1`-Circuit `1/13` & `5x + 1` `{13, 33, 83}`**:
   `1/13` has `a = 1, d = 3`, `4 ∣ (13 - 1)` everywhere (violating `4 B < 3 K`); `5x + 1` `{13, 33, 83}` has `13 ≡ 33 ≡ 1 (mod 4)`!
6. **Universal `2`-Adic `(x_j - 1)` Descent-Chain Witness on `ℤ_{(2)}` `2`-Circuit `(7/23, 11/23)`**:
   `a = (1, 1), d = (1, 2)`, `4 ∣ (23 - 7)` & `4 ∣ (23 - 11)` everywhere, obeying `4 * (11/23 - 1) = 3 * (7/23 - 1)`
   (`v_2: 4 → 2`) while violating `¬(∀ j, 4 ∣ x_j - 1)` via `4 * (1 + 2) > 3 * (1 + 1)`!
7. **Odd-Prime `p = 5` `(x_j - 1)` LTE Sharp Equality Witness `1/4194301`**:
   `a = 1, d = 21`, `5^2 ∣ (4194301 - 1)`, attaining **LITERAL EXACT EQUALITY**
   `d - 1 = 20 = ord_5(2) * 5^(2 - 1)`! -/
theorem wave36_mandatory_double_falsification :
    -- (1) Prime-power falsification on 3x - 1 {5, 7} & 5x + 1 {17, 43, 27}
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧
      5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * 27 ∧ 5 * 27 + 1 = 8 * 17 ∧ 27 = 3 ^ 3) ∧
    -- (2) Even-a prime-numerator Z_(2) 1-circuit 5/7 (a = 2 even!)
    ((3 ^ 2 * (5 / 7 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 2) = 5 / 7 ∧ Nat.Prime 5) ∧
    -- (3) Formal Barrier #42 Z_(2) witness 19/5 (a = 3 < 29, prime numerator 19)
    ((3 ^ 3 * (19 / 5 : ℚ) + (3 ^ 3 - 2 ^ 3)) / 2 ^ (3 + 2) = 19 / 5 ∧
      (2 ^ 5 - 3 ^ 3) * 19 = 5 * (3 ^ 3 - 2 ^ 3) ∧ Nat.Prime 19) ∧
    -- (4) [LT2A] exact 2-adic root lock witnesses (b = 6, 8, 20)
    (3 ^ (8 * 5) % 2 ^ 11 = 33 ∧ 3 ^ (8 * 197) % 2 ^ 13 = 33 ∧ 3 ^ (8 * 448453) % 2 ^ 25 = 33) ∧
    -- (5) 4 ∣ (x_j - 1) falsification on Z_(2) 1/13 & 5x + 1 {13, 33, 83}
    ((3 ^ 1 * (1 / 13 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 3) = 1 / 13 ∧ 4 ∣ 13 - 1 ∧
      5 * 13 + 1 = 2 * 33 ∧ 5 * 33 + 1 = 2 * 83 ∧ 5 * 83 + 1 = 32 * 13) ∧
    -- (6) 2-adic (x_j - 1) descent-chain Z_(2) 2-circuit (7/23, 11/23): 4*(x1 - 1) = 3*(x0 - 1) & 4*B > 3*K
    ((3 ^ 1 * (7 / 23 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 1) = 11 / 23 ∧
      (3 ^ 1 * (11 / 23 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 2) = 7 / 23 ∧
      4 * ((11 / 23 : ℚ) - 1) = 3 * ((7 / 23 : ℚ) - 1) ∧ 4 ∣ 23 - 7 ∧ 4 ∣ 23 - 11 ∧ 3 * (1 + 1) < 4 * (1 + 2)) ∧
    -- (7) Odd-prime p = 5 (x_j - 1) LTE literal exact equality witness 1/4194301 (d - 1 = 20 = 4*5!)
    ((3 ^ 1 * (1 / 4194301 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 21) = 1 / 4194301 ∧
      5 ^ 2 ∣ 4194301 - 1 ∧ ¬(5 ^ 3 ∣ 4194301 - 1) ∧ orderOf (2 : ZMod 5) * 5 ^ (2 - 1) = 21 - 1) := by
  have hord2 : orderOf (2 : ZMod 5) = 4 := by
    have hd4 : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle4 : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hne0 : orderOf (2 : ZMod 5) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd4; omega
    have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by rw [h] at hd4; exact absurd hd4 (by decide)
    omega
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide⟩,
    ⟨by norm_num, by decide, by decide⟩,
    ⟨by rw [← powModFuel_eq_w36 3 (8 * 5) (2 ^ 11) 25 (by decide)]; decide,
      by rw [← powModFuel_eq_w36 3 (8 * 197) (2 ^ 13) 25 (by decide)]; decide,
      by rw [← powModFuel_eq_w36 3 (8 * 448453) (2 ^ 25) 25 (by decide)]; decide⟩,
    ⟨by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by rw [hord2]; decide⟩⟩

/-- **PHASE 25 PILLAR 2 WAVE 36 UNIFIED CAPSTONE MASTER**:
Combines:
1. Unconditional All-`k ≥ 2` Proper-Prime-Power Kill, All-Even-`a` Kill (`[LS2B]`), `a ≥ 29` Odd
   (`99.99999975%` = `402,653,183 / 402,653,184`), & Exact Formal Barrier `#42` Equivalence;
2. First-Principles Pure-`ℕ` Hensel `2`-Adic Root Lock (`[LT2A]`), `d = 5` Bootstrap past `b ≥ 5,381,430`
   & `n ≥ 3,587,624`, & Formal Barrier `#43`;
3. Universal Zero-Smoothness `2`-Adic `(x_j - 1)` Descent-Chain Law, Weighted Rise-Surplus Inequality,
   `4 ∣ x_j - 1` Exclusion, & Odd-Prime `(x_j - 1)` LTE Completion;
4. 7-Witness Mandatory Brutal Double Falsification. -/
theorem phase25_pillar2_wave36_zero_census_prime_power_collapse_barriers_42_43_and_minus_one_laws_master :
    -- (1) Prime-power all-k ≥ 2 kill, a ≥ 29 odd, Barrier #42, & 99.99999975% density
    ((∀ {m : ℕ} (c : MCircuitW36 m) {p : ℕ}, p.Prime → 5 ≤ p →
        (∀ j : Fin m, ∃ k : ℕ, 1 ≤ k ∧ c.x j = p ^ k) →
          (∀ j : Fin m, c.x j = p) ∧ (p + 1).factorization 2 % 2 = 1 ∧ 29 ≤ (p + 1).factorization 2) ∧
      (∀ M : ℕ, 3 * ((Finset.range (2 ^ (28 + 2 * M))).filter
        (fun t => (2 * t + 2).factorization 2 % 2 = 1 ∧ 29 ≤ (2 * t + 2).factorization 2)).card =
        2 * 4 ^ M + 1)) ∧
    -- (2) First-principles Hensel 2-adic root lock + d = 5 bootstrap b ≥ 5,381,430 + Formal Barrier #43
    ((∀ {d b : ℕ}, 4 ≤ d → 1 ≤ b →
        ∃! rstar : ℕ, rstar < 2 ^ b ∧
          3 ^ (2 ^ (d - 2) * rstar) % 2 ^ (b + d) = (2 ^ d + 1) % 2 ^ (b + d)) ∧
      (∀ {n b g : ℕ}, 1 ≤ b → 3 ^ n - 1 = 2 ^ 5 * (2 ^ b * 3 ^ g + 1) →
        g = 1 ∧ 5381430 ≤ b ∧ 3587624 ≤ n)) ∧
    -- (3) Zero-smoothness 2-adic (x_j - 1) descent chain, 4 ∣ (x_j - 1) exclusion, & odd-prime (x_j - 1) LTE
    (∀ {m : ℕ} (c : MCircuitW36 m),
      ¬(∀ j : Fin m, 4 ∣ c.x j - 1) ∧
      (∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, c.a j = 1 → 2 ≤ c.d j →
        p ∣ c.x j - 1 → p ∣ c.x (nextIdxW36 c.hm j) - 1 →
          orderOf (2 : ZMod p) *
            p ^ (min ((c.x j - 1).factorization p) ((c.x (nextIdxW36 c.hm j) - 1).factorization p) -
              (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j - 1)) ∧
    -- (4) 7-Witness Mandatory Brutal Double Falsification highlights
    (3 ^ (8 * 448453) % 2 ^ 25 = 33 ∧
      (3 ^ 1 * (7 / 23 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 1) = 11 / 23 ∧
      (3 ^ 1 * (1 / 4194301 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 21) = 1 / 4194301) := by
  have h1 := universal_zero_census_prime_power_collapse_all_even_a_kill_and_formal_barrier_42
  have h2 := universal_zero_census_two_adic_root_lock_and_formal_barrier_43
  have hf := wave36_mandatory_double_falsification
  refine ⟨⟨fun {m} c {p} hp hp5 hall => ?_, h1.2.2⟩,
    ⟨h2.2.1, fun {n b g} hb1 heq => ?_⟩,
    fun {m} c => ?_,
    ⟨hf.2.2.2.1.2.2, hf.2.2.2.2.2.1.1, hf.2.2.2.2.2.2.1⟩⟩
  · have hr := h1.1 c hp hp5 hall
    exact ⟨hr.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1⟩
  · obtain ⟨hg1, r, _, _, _, _, hb5, hn3, _, _⟩ := h2.2.2.2 hb1 heq
    exact ⟨hg1, hb5, hn3⟩
  · have h3 := universal_zero_census_two_adic_minus_one_descent_chain_and_general_odd_prime_minus_one_lte_laws c
    exact ⟨h3.2.1.1, h3.2.2.2⟩

end UniversalZeroCensusPrimePowerBarriers42And43TwoAdicLock
end
