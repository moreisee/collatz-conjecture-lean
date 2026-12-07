module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace UniversalZeroCensusCRTSquareRunsAllQTwoStepSquareBarrier48

-- ============================================================================
-- §1. SELF-CONTAINED ZERO-CENSUS `MCircuitW38` CORE (100% pure `ℕ / ℤ / ℚ`,
--     `0` `Collatz/` deps, ZERO `ℝ`, ZERO `Real.log`, ZERO Baker, ZERO Sieves!)
-- ============================================================================

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW38 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Positive odd integer `m`-circuit of the `3x + 1` map (`x_j ≥ 3` odd, `a_j, d_j ≥ 1`). -/
structure MCircuitW38 (m : ℕ) where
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
    x (nextIdxW38 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Odd quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW38 {m : ℕ} (c : MCircuitW38 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Total odd-step count `K = ∑ a_j`. -/
def totalK_w38 {m : ℕ} (c : MCircuitW38 m) : ℕ :=
  ∑ j : Fin m, c.a j

/-- Total drop count `B = ∑ d_j`. -/
def totalB_w38 {m : ℕ} (c : MCircuitW38 m) : ℕ :=
  ∑ j : Fin m, c.d j

/-- Total halving count `S = K + B`. -/
def totalS_w38 {m : ℕ} (c : MCircuitW38 m) : ℕ :=
  totalK_w38 c + totalB_w38 c

private lemma nextIdx_bijective_w38 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW38 hm) := by
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    have hi := i.2
    have hj := j.2
    ext
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · have hj2 : j.1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi1, hj2, Nat.mod_self] at hval; omega
    · have hi2 : i.1 + 1 = m := by omega
      rw [hi2, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega
  · by_cases hj0 : j.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      ext
      simp only [nextIdxW38, hj0]
      have h1 : m - 1 + 1 = m := by omega
      rw [h1, Nat.mod_self]
    · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      ext
      simp only [nextIdxW38]
      have h1 : j.1 - 1 + 1 = j.1 := by omega
      rw [h1, Nat.mod_eq_of_lt j.2]

private lemma two_pow_lt_three_pow_w38 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a :=
  Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega)

private lemma prod_lt_prod_of_lt_w38 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hne : s.Nonempty) (hlt : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : f a < g a := hlt a (Finset.mem_insert_self a t)
      by_cases ht : t = ∅
      · subst ht; simpa using hfa
      · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        have iht := ih htne (fun x hx => hlt x (Finset.mem_insert_of_mem hx))
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) (le_of_lt iht))
          (Nat.mul_lt_mul_of_pos_right hfa (Nat.zero_lt_of_lt iht))

private lemma valley_q_spec_w38 {m : ℕ} (c : MCircuitW38 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW38 c j ∧ valleyQuotW38 c j % 2 = 1 := by
  have hne : c.x j + 1 ≠ 0 := by have := c.hx_ge3 j; omega
  have hdvd : 2 ^ (c.a j) ∣ c.x j + 1 := by
    rw [c.ha_exact j]
    exact Nat.ordProj_dvd (c.x j + 1) 2
  have hmul : 2 ^ (c.a j) * valleyQuotW38 c j = c.x j + 1 :=
    Nat.mul_div_cancel' hdvd
  have hndvd : ¬ 2 ^ (c.a j + 1) ∣ c.x j + 1 := by
    intro h
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h
    have := c.ha_exact j
    omega
  have hodd : valleyQuotW38 c j % 2 = 1 := by
    by_contra h
    have h2q : 2 ∣ valleyQuotW38 c j := by omega
    obtain ⟨t, ht⟩ := h2q
    apply hndvd
    refine ⟨t, ?_⟩
    calc
      c.x j + 1 = 2 ^ (c.a j) * valleyQuotW38 c j := hmul.symm
      _ = 2 ^ (c.a j) * (2 * t) := by rw [ht]
      _ = 2 ^ (c.a j + 1) * t := by ring
  exact ⟨hmul.symm, hodd⟩

private lemma valley_q_step_w38 {m : ℕ} (c : MCircuitW38 m) (j : Fin m) :
    2 ^ (c.d j) * c.x (nextIdxW38 c.hm j) + 1 = 3 ^ (c.a j) * valleyQuotW38 c j := by
  have hq := (valley_q_spec_w38 c j).1
  have hstep := c.hstep j
  have h2lt3 := two_pow_lt_three_pow_w38 (c.ha_pos j)
  have hmul : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW38 c.hm j) + 1) =
      2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW38 c j) := by
    calc
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW38 c.hm j) + 1)
          = c.x (nextIdxW38 c.hm j) * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by
              rw [pow_add]; ring
      _ = 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) := by rw [hstep]
      _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [mul_add, mul_one]; omega
      _ = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW38 c j) := by rw [hq]
      _ = 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW38 c j) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma valley_not_dvd_three_w38 {m : ℕ} (c : MCircuitW38 m) (j : Fin m) :
    ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j := by
  have hbij := nextIdx_bijective_w38 c.hm
  obtain ⟨i, hi⟩ := hbij.2 j
  have hqs := valley_q_step_w38 c i
  rw [hi] at hqs
  have h3a : 3 ∣ 3 ^ (c.a i) := dvd_pow_self 3 (by have := c.ha_pos i; omega)
  have hnd3 : ¬ 3 ∣ c.x j := by
    intro h3x
    have h3l : 3 ∣ 2 ^ (c.d i) * c.x j := dvd_mul_of_dvd_right h3x _
    have h3r : 3 ∣ 3 ^ (c.a i) * valleyQuotW38 c i := dvd_mul_of_dvd_left h3a _
    have h31 : 3 ∣ 1 := by
      have : 3 ∣ (2 ^ (c.d i) * c.x j + 1) - 2 ^ (c.d i) * c.x j := by
        rw [hqs]; exact Nat.dvd_sub h3r h3l
      simp at this
    omega
  have hge5 : 5 ≤ c.x j := by
    have h3 := c.hx_ge3 j
    have ho := c.hx_odd j
    by_contra hlt
    have : c.x j = 3 := by omega
    exact hnd3 (by omega)
  exact ⟨hnd3, hge5⟩

private lemma circuit_four_B_lt_three_K_w38 {m : ℕ} (c : MCircuitW38 m) :
    4 * totalB_w38 c < 3 * totalK_w38 c := by
  have hbij := nextIdx_bijective_w38 c.hm
  have hid : 2 ^ (totalS_w38 c) * (∏ j : Fin m, c.x j) =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
    have hperm : ∏ j : Fin m, c.x (nextIdxW38 c.hm j) = ∏ j : Fin m, c.x j :=
      Fintype.prod_bijective (nextIdxW38 c.hm) hbij _ _ (fun _ => rfl)
    have hstep_prod :
        ∏ j : Fin m, (c.x (nextIdxW38 c.hm j) * 2 ^ (c.a j + c.d j)) =
        ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) :=
      Finset.prod_congr rfl (fun j _ => c.hstep j)
    rw [Finset.prod_mul_distrib, hperm, Finset.prod_pow_eq_pow_sum] at hstep_prod
    have hsum : (∑ j : Fin m, (c.a j + c.d j)) = totalS_w38 c := by
      simp [totalS_w38, totalK_w38, totalB_w38, Finset.sum_add_distrib]
    rw [hsum, mul_comm] at hstep_prod
    exact hstep_prod
  have hpt : ∀ j : Fin m,
      (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 <
      2 ^ (7 * c.a j) * (c.x j) ^ 4 := by
    intro j
    have hx5 := (valley_not_dvd_three_w38 c j).2
    have ha1 := c.ha_pos j
    have h2lt3 := two_pow_lt_three_pow_w38 ha1
    by_cases ha_eq1 : c.a j = 1
    · rw [ha_eq1]
      norm_num
      have hlin1 : 5 * (3 * c.x j + 1) ≤ 16 * c.x j := by omega
      have hpow4 : (5 * (3 * c.x j + 1)) ^ 4 ≤ (16 * c.x j) ^ 4 :=
        Nat.pow_le_pow_left hlin1 4
      have h16 : (16 * c.x j) ^ 4 < 625 * (128 * (c.x j) ^ 4) := by
        have hx4pos : 0 < (c.x j) ^ 4 := by positivity
        have : (16 * c.x j) ^ 4 = 65536 * (c.x j) ^ 4 := by ring
        have : 625 * (128 * (c.x j) ^ 4) = 80000 * (c.x j) ^ 4 := by ring
        omega
      have hl : (5 * (3 * c.x j + 1)) ^ 4 = 625 * (3 * c.x j + 1) ^ 4 := by ring
      have hlt625 : 625 * (3 * c.x j + 1) ^ 4 < 625 * (128 * (c.x j) ^ 4) := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt625
    · have ha2 : 2 ≤ c.a j := by omega
      have hlin : 5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) <
          6 * (3 ^ (c.a j) * c.x j) := by
        have hsub : 3 ^ (c.a j) - 2 ^ (c.a j) < 3 ^ (c.a j) := by
          have : 0 < 2 ^ (c.a j) := by positivity
          omega
        have h5le : 5 * 3 ^ (c.a j) ≤ 3 ^ (c.a j) * c.x j := by
          nlinarith [Nat.one_le_pow (c.a j) 3 (by omega)]
        have hexp : 5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) =
            5 * (3 ^ (c.a j) * c.x j) + 5 * (3 ^ (c.a j) - 2 ^ (c.a j)) := by ring
        omega
      have hpow4 : (5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ^ 4 <
          (6 * (3 ^ (c.a j) * c.x j)) ^ 4 := Nat.pow_lt_pow_left hlin (by norm_num)
      have h81 : 1296 * 81 ^ (c.a j) ≤ 625 * 128 ^ (c.a j) := by
        have hbase : ∀ t : ℕ, 2 ≤ t → 1296 * 81 ^ t ≤ 625 * 128 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ n ih =>
              by_cases hn : n = 1
              · subst hn; norm_num
              · have ih' := ih (by omega)
                calc
                  1296 * 81 ^ (n + 1) = (1296 * 81 ^ n) * 81 := by ring
                  _ ≤ (625 * 128 ^ n) * 81 := Nat.mul_le_mul_right 81 ih'
                  _ ≤ (625 * 128 ^ n) * 128 := Nat.mul_le_mul_left _ (by norm_num)
                  _ = 625 * 128 ^ (n + 1) := by ring
        exact hbase (c.a j) ha2
      have hrhs : (6 * (3 ^ (c.a j) * c.x j)) ^ 4 ≤ 625 * (2 ^ (7 * c.a j) * (c.x j) ^ 4) := by
        have h1 : (6 * (3 ^ (c.a j) * c.x j)) ^ 4 = (1296 * 81 ^ (c.a j)) * (c.x j) ^ 4 := by
          have : (3 ^ (c.a j)) ^ 4 = 81 ^ (c.a j) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc
            (6 * (3 ^ (c.a j) * c.x j)) ^ 4 = 6 ^ 4 * (3 ^ (c.a j)) ^ 4 * (c.x j) ^ 4 := by ring
            _ = (1296 * 81 ^ (c.a j)) * (c.x j) ^ 4 := by rw [this]; ring
        have h2 : 625 * (2 ^ (7 * c.a j) * (c.x j) ^ 4) =
            (625 * 128 ^ (c.a j)) * (c.x j) ^ 4 := by
          have : 2 ^ (7 * c.a j) = 128 ^ (c.a j) := by rw [pow_mul]; norm_num
          rw [this]; ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ h81
      have hlt625 : 625 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 <
          625 * (2 ^ (7 * c.a j) * (c.x j) ^ 4) := by
        have hl : (5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ^ 4 =
            625 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hlt625
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod_lt :
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 <
      ∏ j : Fin m, (2 ^ (7 * c.a j) * (c.x j) ^ 4) :=
    prod_lt_prod_of_lt_w38 Finset.univ _ _ hne (fun j _ => hpt j)
  have hlhs : ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 =
      2 ^ (4 * totalS_w38 c) * (∏ j : Fin m, c.x j) ^ 4 := by
    calc
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4
          = (∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ^ 4 :=
            Finset.prod_pow Finset.univ 4 _
      _ = (2 ^ (totalS_w38 c) * ∏ j : Fin m, c.x j) ^ 4 := by rw [← hid]
      _ = 2 ^ (4 * totalS_w38 c) * (∏ j : Fin m, c.x j) ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm (totalS_w38 c) 4]
  have hrhs : ∏ j : Fin m, (2 ^ (7 * c.a j) * (c.x j) ^ 4) =
      2 ^ (7 * totalK_w38 c) * (∏ j : Fin m, c.x j) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.prod_pow]
    rfl
  rw [hlhs, hrhs] at hprod_lt
  have h2lt : 2 ^ (4 * totalS_w38 c) < 2 ^ (7 * totalK_w38 c) :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  have hexp : 4 * totalS_w38 c < 7 * totalK_w38 c :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2lt
  simp only [totalS_w38] at hexp
  omega

private lemma x_mod4_one_step_w38 {m : ℕ} (c : MCircuitW38 m) (j : Fin m)
    (h1 : c.x j % 4 = 1) :
    c.a j = 1 ∧ 2 ^ (c.d j + 1) * c.x (nextIdxW38 c.hm j) = 3 * c.x j + 1 := by
  have hne : c.x j + 1 ≠ 0 := by have := c.hx_ge3 j; omega
  have h2dvd : 2 ^ 1 ∣ c.x j + 1 := by rw [pow_one]; omega
  have h4ndvd : ¬ 2 ^ 2 ∣ c.x j + 1 := by omega
  have hge1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2dvd
  have hlt2 : ¬ 2 ≤ (c.x j + 1).factorization 2 := by
    intro hge2
    exact h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hge2)
  have ha1 : c.a j = 1 := by have := c.ha_exact j; omega
  have hstep := c.hstep j
  rw [ha1] at hstep
  have hcomm : 1 + c.d j = c.d j + 1 := by omega
  rw [hcomm, mul_comm] at hstep
  norm_num at hstep
  exact ⟨ha1, hstep⟩

-- ============================================================================
-- §2. HEADLINE THEOREM 1 (`[LZ2]` + ORIGINAL ALL-PRIME-POWER & ALL-`k` `t = 1`
--     GENERALIZATIONS + REFINED FORMAL BARRIER `#48`)
-- ============================================================================

private lemma int_dvd_of_coprime_w38 {M N : ℕ} {z : ℤ} (hcop : Nat.Coprime M N)
    (hM : (M : ℤ) ∣ z) (hN : (N : ℤ) ∣ z) : ((M * N : ℕ) : ℤ) ∣ z := by
  have hM' : M ∣ z.natAbs := Int.natCast_dvd.mp hM
  have hN' : N ∣ z.natAbs := Int.natCast_dvd.mp hN
  exact Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd hM' hN')

private lemma crt_step1_P_w38 {P Q a b yf vt : ℕ}
    (hP : P = 2 ^ vt) (hP_even : P % 2 = 0) (hQ_odd : Q % 2 = 1) (ha_odd : a % 2 = 1)
    (hsum : a + b = 2 * P * yf) (habZ : (a : ℤ) * (b : ℤ) = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2) :
    (P : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) ∨ (P : ℤ) ∣ ((a : ℤ) + (Q : ℤ)) := by
  have hsumZ : (a : ℤ) + (b : ℤ) = 2 * (P : ℤ) * (yf : ℤ) := by exact_mod_cast hsum
  have hprod : ((a : ℤ) - (Q : ℤ)) * ((a : ℤ) + (Q : ℤ)) =
      (2 * P : ℤ) * ((a : ℤ) * (yf : ℤ)) - (P : ℤ) ^ 2 := by
    have hbZ : (b : ℤ) = 2 * (P : ℤ) * (yf : ℤ) - (a : ℤ) := by linarith
    calc
      ((a : ℤ) - (Q : ℤ)) * ((a : ℤ) + (Q : ℤ)) = (a : ℤ) ^ 2 - (Q : ℤ) ^ 2 := by ring
      _ = (a : ℤ) ^ 2 + ((a : ℤ) * (b : ℤ) - (P : ℤ) ^ 2) := by linarith [habZ]
      _ = (a : ℤ) * ((a : ℤ) + (b : ℤ)) - (P : ℤ) ^ 2 := by ring
      _ = (a : ℤ) * (2 * (P : ℤ) * (yf : ℤ)) - (P : ℤ) ^ 2 := by rw [hsumZ]
      _ = (2 * P : ℤ) * ((a : ℤ) * (yf : ℤ)) - (P : ℤ) ^ 2 := by ring
  have h2P_dvd : ((2 * P : ℕ) : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) * ((a : ℤ) + (Q : ℤ)) := by
    have hP2_div : ((2 * P : ℕ) : ℤ) ∣ (P : ℤ) ^ 2 := by
      obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hP_even
      refine ⟨(u : ℤ), ?_⟩
      have huZ : (P : ℤ) = 2 * (u : ℤ) := by exact_mod_cast hu
      push_cast; rw [huZ]; ring
    rw [hprod]
    exact dvd_sub (dvd_mul_of_dvd_left (by push_cast; exact dvd_refl _) _) hP2_div
  have h4_not_both : ¬ ((4 : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) ∧ (4 : ℤ) ∣ ((a : ℤ) + (Q : ℤ))) := by
    rintro ⟨h1, h2⟩
    have hsum4 : (4 : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) + ((a : ℤ) + (Q : ℤ)) := dvd_add h1 h2
    have h2a : ((a : ℤ) - (Q : ℤ)) + ((a : ℤ) + (Q : ℤ)) = 2 * (a : ℤ) := by ring
    rw [h2a] at hsum4
    omega
  have h2_dvd_sub : (2 : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) := by omega
  have h2_dvd_add : (2 : ℤ) ∣ ((a : ℤ) + (Q : ℤ)) := by omega
  by_cases h4sub : (4 : ℤ) ∣ ((a : ℤ) - (Q : ℤ))
  · left
    have h4nadd : ¬ (4 : ℤ) ∣ ((a : ℤ) + (Q : ℤ)) := fun h => h4_not_both ⟨h4sub, h⟩
    obtain ⟨u, hu⟩ := h2_dvd_add
    have hu_odd : Nat.Coprime P u.natAbs := by
      have hodd : ¬ (2 : ℤ) ∣ u := fun h => h4nadd (by
        obtain ⟨w, hw⟩ := h; exact ⟨w, by rw [hu, hw]; ring⟩)
      have hodd' : ¬ 2 ∣ u.natAbs := fun h => hodd (Int.natCast_dvd.mpr h)
      rw [hP]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd').pow_left vt
    have hPu : (P : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) * u := by
      obtain ⟨k, hk⟩ := h2P_dvd
      refine ⟨k, ?_⟩
      have hk' : (2 : ℤ) * (((a : ℤ) - (Q : ℤ)) * u) = (2 : ℤ) * ((P : ℤ) * k) := by
        calc
          (2 : ℤ) * (((a : ℤ) - (Q : ℤ)) * u) = ((a : ℤ) - (Q : ℤ)) * (2 * u) := by ring
          _ = ((a : ℤ) - (Q : ℤ)) * ((a : ℤ) + (Q : ℤ)) := by rw [← hu]
          _ = ((2 * P : ℕ) : ℤ) * k := hk
          _ = (2 : ℤ) * ((P : ℤ) * k) := by push_cast; ring
      linarith
    have hPuN : P ∣ ((a : ℤ) - (Q : ℤ)).natAbs * u.natAbs := by
      have h1 := Int.natCast_dvd.mp hPu
      rw [Int.natAbs_mul] at h1
      exact h1
    exact Int.natCast_dvd.mpr (hu_odd.dvd_of_dvd_mul_right hPuN)
  · right
    obtain ⟨u, hu⟩ := h2_dvd_sub
    have hu_odd : Nat.Coprime P u.natAbs := by
      have hodd : ¬ (2 : ℤ) ∣ u := fun h => h4sub (by
        obtain ⟨w, hw⟩ := h; exact ⟨w, by rw [hu, hw]; ring⟩)
      have hodd' : ¬ 2 ∣ u.natAbs := fun h => hodd (Int.natCast_dvd.mpr h)
      rw [hP]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd').pow_left vt
    have hPu : (P : ℤ) ∣ ((a : ℤ) + (Q : ℤ)) * u := by
      obtain ⟨k, hk⟩ := h2P_dvd
      refine ⟨k, ?_⟩
      have hk' : (2 : ℤ) * (((a : ℤ) + (Q : ℤ)) * u) = (2 : ℤ) * ((P : ℤ) * k) := by
        calc
          (2 : ℤ) * (((a : ℤ) + (Q : ℤ)) * u) = (2 * u) * ((a : ℤ) + (Q : ℤ)) := by ring
          _ = ((a : ℤ) - (Q : ℤ)) * ((a : ℤ) + (Q : ℤ)) := by rw [← hu]
          _ = ((2 * P : ℕ) : ℤ) * k := hk
          _ = (2 : ℤ) * ((P : ℤ) * k) := by push_cast; ring
      linarith
    have hPuN : P ∣ ((a : ℤ) + (Q : ℤ)).natAbs * u.natAbs := by
      have h1 := Int.natCast_dvd.mp hPu
      rw [Int.natAbs_mul] at h1
      exact h1
    exact Int.natCast_dvd.mpr (hu_odd.dvd_of_dvd_mul_right hPuN)

private lemma crt_step2_Q_w38 {p P Q a b y0 vt et : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hP : P = 2 ^ vt) (hQ : Q = p ^ et)
    (ha_lt_P : a < P) (hab_le : a ≤ b)
    (hdiff : b - a = 2 * Q * y0) (habZ : (a : ℤ) * (b : ℤ) = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2) :
    (Q : ℤ) ∣ ((a : ℤ) - (P : ℤ)) ∨ (Q : ℤ) ∣ ((a : ℤ) + (P : ℤ)) := by
  have hdiffZ : (b : ℤ) - (a : ℤ) = 2 * (Q : ℤ) * (y0 : ℤ) := by
    zify [hab_le] at hdiff; exact hdiff
  have hprod : ((P : ℤ) - (a : ℤ)) * ((P : ℤ) + (a : ℤ)) =
      (Q : ℤ) * (2 * (a : ℤ) * (y0 : ℤ) + (Q : ℤ)) := by
    calc
      ((P : ℤ) - (a : ℤ)) * ((P : ℤ) + (a : ℤ)) = (P : ℤ) ^ 2 - (a : ℤ) ^ 2 := by ring
      _ = ((a : ℤ) * (b : ℤ) + (Q : ℤ) ^ 2) - (a : ℤ) ^ 2 := by linarith [habZ]
      _ = (a : ℤ) * ((b : ℤ) - (a : ℤ)) + (Q : ℤ) ^ 2 := by ring
      _ = (a : ℤ) * (2 * (Q : ℤ) * (y0 : ℤ)) + (Q : ℤ) ^ 2 := by rw [hdiffZ]
      _ = (Q : ℤ) * (2 * (a : ℤ) * (y0 : ℤ) + (Q : ℤ)) := by ring
  have hQ_dvd_prod : Q ∣ (P - a) * (P + a) := by
    have h1 : (Q : ℤ) ∣ ((P - a : ℕ) : ℤ) * ((P + a : ℕ) : ℤ) := by
      have hcast : ((P - a : ℕ) : ℤ) * ((P + a : ℕ) : ℤ) =
          ((P : ℤ) - (a : ℤ)) * ((P : ℤ) + (a : ℤ)) := by
        rw [Nat.cast_sub (le_of_lt ha_lt_P)]; push_cast; rfl
      rw [hcast, hprod]
      exact dvd_mul_right _ _
    exact Int.ofNat_dvd.mp (by exact_mod_cast h1)
  have hp_not_both : ¬ (p ∣ P - a ∧ p ∣ P + a) := by
    rintro ⟨h1, h2⟩
    have hsum : p ∣ (P - a) + (P + a) := Nat.dvd_add h1 h2
    have h2P : (P - a) + (P + a) = 2 * P := by omega
    rw [h2P] at hsum
    have hcop_p2P : Nat.Coprime p (2 * P) := by
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have h2p : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hnd2
      rw [hP]
      exact h2p.mul_right (h2p.pow_right vt)
    have hp1 : p ∣ 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one.mp hcop_p2P]
      exact Nat.dvd_gcd (dvd_refl p) hsum
    have := Nat.le_of_dvd (by norm_num) hp1
    omega
  by_cases hp_sub : p ∣ P - a
  · left
    have hcop_add : Nat.Coprime Q (P + a) := by
      rw [hQ]
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hp_not_both ⟨hp_sub, h⟩)).pow_left et
    have hQ_sub : Q ∣ P - a := hcop_add.dvd_of_dvd_mul_right hQ_dvd_prod
    have hZ : (Q : ℤ) ∣ ((P - a : ℕ) : ℤ) := Int.ofNat_dvd.mpr hQ_sub
    rw [Nat.cast_sub (le_of_lt ha_lt_P)] at hZ
    have hneg : (a : ℤ) - (P : ℤ) = -((P : ℤ) - (a : ℤ)) := by ring
    rw [hneg]; exact dvd_neg.mpr hZ
  · right
    have hcop_sub : Nat.Coprime Q (P - a) := by
      rw [hQ]
      exact (hp.coprime_iff_not_dvd.mpr hp_sub).pow_left et
    have hQ_add : Q ∣ P + a := hcop_sub.dvd_of_dvd_mul_left hQ_dvd_prod
    have hZ : (Q : ℤ) ∣ ((P + a : ℕ) : ℤ) := Int.ofNat_dvd.mpr hQ_add
    push_cast at hZ
    rw [add_comm]; exact hZ

private lemma all_prime_power_crt_square_run_core_w38 {p e v t P Q y0 yf : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (he : 1 ≤ e) (hv : 2 ≤ v) (ht : 1 ≤ t)
    (hP : P = 2 ^ (v * t)) (hQ : Q = (p ^ e) ^ t)
    (hq_lt : p ^ e < 2 ^ v) (hy0_odd : y0 % 2 = 1) (hyf_odd : yf % 2 = 1) :
    (P * yf) ^ 2 - (Q * y0) ^ 2 = P ^ 2 - Q ^ 2 ↔ y0 = 1 ∧ yf = 1 := by
  have hq3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hQ_ge3 : 3 ≤ Q := by rw [hQ]; exact le_trans hq3 (Nat.le_self_pow (by omega) (p ^ e))
  have hQ_lt_P : Q < P := by
    rw [hP, hQ, pow_mul]
    exact Nat.pow_lt_pow_left hq_lt (by omega)
  constructor
  · intro heq
    have hy0_pos : 1 ≤ y0 := by omega
    have hyf_pos : 1 ≤ yf := by omega
    have hQ2_lt_P2 : Q ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hQ_lt_P (by decide)
    have hQy_lt_Py : Q * y0 < P * yf := by
      by_contra hle
      have hle' : P * yf ≤ Q * y0 := by omega
      have hsq : (P * yf) ^ 2 ≤ (Q * y0) ^ 2 := Nat.pow_le_pow_left hle' 2
      omega
    set a := P * yf - Q * y0
    set b := P * yf + Q * y0
    have ha_pos : 1 ≤ a := by omega
    have hab : a * b = P ^ 2 - Q ^ 2 := by
      have haZ : (a : ℤ) = (P : ℤ) * (yf : ℤ) - (Q : ℤ) * (y0 : ℤ) := by
        change ((P * yf - Q * y0 : ℕ) : ℤ) = _
        rw [Nat.cast_sub (le_of_lt hQy_lt_Py)]; push_cast; rfl
      have hbZ : (b : ℤ) = (P : ℤ) * (yf : ℤ) + (Q : ℤ) * (y0 : ℤ) := by
        change ((P * yf + Q * y0 : ℕ) : ℤ) = _
        push_cast; rfl
      have heqZ : ((P * yf : ℕ) : ℤ) ^ 2 - ((Q * y0 : ℕ) : ℤ) ^ 2 =
          (P : ℤ) ^ 2 - (Q : ℤ) ^ 2 := by
        have hsq : (Q * y0) ^ 2 ≤ (P * yf) ^ 2 := Nat.pow_le_pow_left (le_of_lt hQy_lt_Py) 2
        zify [hsq, le_of_lt hQ2_lt_P2] at heq
        exact heq
      zify [le_of_lt hQ2_lt_P2]
      calc
        (a : ℤ) * (b : ℤ) = ((P : ℤ) * (yf : ℤ) - (Q : ℤ) * (y0 : ℤ)) *
            ((P : ℤ) * (yf : ℤ) + (Q : ℤ) * (y0 : ℤ)) := by rw [haZ, hbZ]
        _ = ((P * yf : ℕ) : ℤ) ^ 2 - ((Q * y0 : ℕ) : ℤ) ^ 2 := by push_cast; ring
        _ = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2 := heqZ
    have hb_gt_P : P < b := by
      have : P ≤ P * yf := Nat.le_mul_of_pos_right P (by omega)
      have : 1 ≤ Q * y0 := by nlinarith
      omega
    have ha_lt_P : a < P := by
      by_contra hge
      have hge' : P ≤ a := by omega
      have hmul : P * P < a * b :=
        lt_of_le_of_lt (Nat.mul_le_mul_right P hge') (Nat.mul_lt_mul_of_pos_left hb_gt_P (by omega))
      rw [← sq] at hmul
      omega
    have hP_even : P % 2 = 0 := by
      rw [hP]
      have hvt_pos : 1 ≤ v * t := by nlinarith
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | ho
      · omega
      · exact ho
    have hQ_odd : Q % 2 = 1 := by
      have hq_odd : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; rfl
      rw [hQ, Nat.pow_mod, hq_odd, one_pow]; rfl
    have ha_odd : a % 2 = 1 := by
      have hPy : (P * yf) % 2 = 0 := by rw [Nat.mul_mod, hP_even, zero_mul]; rfl
      have hQy : (Q * y0) % 2 = 1 := by rw [Nat.mul_mod, hQ_odd, hy0_odd]
      omega
    have habZ : (a : ℤ) * (b : ℤ) = (P : ℤ) ^ 2 - (Q : ℤ) ^ 2 := by
      zify [le_of_lt hQ2_lt_P2] at hab; exact hab
    -- Step 1: P ∣ (a - Q) or P ∣ (a + Q) in ℤ
    have hsum : a + b = 2 * P * yf := by
      have h1 : a + b = 2 * (P * yf) := by omega
      rw [h1, mul_assoc]
    have hP_or : (P : ℤ) ∣ ((a : ℤ) - (Q : ℤ)) ∨ (P : ℤ) ∣ ((a : ℤ) + (Q : ℤ)) :=
      crt_step1_P_w38 (yf := yf) hP hP_even hQ_odd ha_odd hsum habZ
    -- Step 2: Q ∣ (P - a) or Q ∣ (P + a) in ℤ (since Q = p^(e*t) is an odd prime power!)
    have hdiff : b - a = 2 * Q * y0 := by
      have h1 : b - a = 2 * (Q * y0) := by omega
      rw [h1, mul_assoc]
    have hQ_or : (Q : ℤ) ∣ ((a : ℤ) - (P : ℤ)) ∨ (Q : ℤ) ∣ ((a : ℤ) + (P : ℤ)) :=
      crt_step2_Q_w38 (y0 := y0) hp hp3 hP (by rw [hQ, ← pow_mul]) ha_lt_P (by omega) hdiff habZ
    -- Step 3: CRT mod (P * Q) eliminates 3 of 4 signs and forces a = P - Q!
    have hcop_PQ : Nat.Coprime P Q := by
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have h2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hnd2).symm
      rw [hP, hQ, ← pow_mul]
      exact (h2p.pow_left (v * t)).pow_right (e * t)
    have hPQ_bound : (3 : ℤ) * (P : ℤ) ≤ ((P * Q : ℕ) : ℤ) := by
      push_cast; nlinarith
    have ha_eq : a = P - Q := by
      rcases hP_or with hPm | hPp <;> rcases hQ_or with hQm | hQp
      · -- Case (+Q, +P): (P * Q) ∣ (a - (P + Q)), impossible since 0 < P + Q - a < 2 P < P * Q!
        have hM : (P : ℤ) ∣ (a : ℤ) - ((P : ℤ) + (Q : ℤ)) := by
          have : (a : ℤ) - ((P : ℤ) + (Q : ℤ)) = ((a : ℤ) - (Q : ℤ)) - (P : ℤ) := by ring
          rw [this]; exact dvd_sub hPm (dvd_refl _)
        have hN : (Q : ℤ) ∣ (a : ℤ) - ((P : ℤ) + (Q : ℤ)) := by
          have : (a : ℤ) - ((P : ℤ) + (Q : ℤ)) = ((a : ℤ) - (P : ℤ)) - (Q : ℤ) := by ring
          rw [this]; exact dvd_sub hQm (dvd_refl _)
        have hPQ := int_dvd_of_coprime_w38 hcop_PQ hM hN
        have hpos : 0 < ((P : ℤ) + (Q : ℤ)) - (a : ℤ) := by omega
        have hlt : ((P : ℤ) + (Q : ℤ)) - (a : ℤ) < ((P * Q : ℕ) : ℤ) := by omega
        have hneg := dvd_neg.mpr hPQ
        have heq_neg : -((a : ℤ) - ((P : ℤ) + (Q : ℤ))) = ((P : ℤ) + (Q : ℤ)) - (a : ℤ) := by ring
        rw [heq_neg] at hneg
        have hle := Int.le_of_dvd hpos hneg
        omega
      · -- Case (+Q, -P): (P * Q) ∣ (a + (P - Q)), impossible since 0 < a + P - Q < 2 P < P * Q!
        have hM : (P : ℤ) ∣ (a : ℤ) + ((P : ℤ) - (Q : ℤ)) := by
          have : (a : ℤ) + ((P : ℤ) - (Q : ℤ)) = ((a : ℤ) - (Q : ℤ)) + (P : ℤ) := by ring
          rw [this]; exact dvd_add hPm (dvd_refl _)
        have hN : (Q : ℤ) ∣ (a : ℤ) + ((P : ℤ) - (Q : ℤ)) := by
          have : (a : ℤ) + ((P : ℤ) - (Q : ℤ)) = ((a : ℤ) + (P : ℤ)) - (Q : ℤ) := by ring
          rw [this]; exact dvd_sub hQp (dvd_refl _)
        have hPQ := int_dvd_of_coprime_w38 hcop_PQ hM hN
        have hpos : 0 < (a : ℤ) + ((P : ℤ) - (Q : ℤ)) := by omega
        have hlt : (a : ℤ) + ((P : ℤ) - (Q : ℤ)) < ((P * Q : ℕ) : ℤ) := by omega
        have hle := Int.le_of_dvd hpos hPQ
        omega
      · -- Case (-Q, +P): (P * Q) ∣ (a - (P - Q)) -> a = P - Q!
        have hM : (P : ℤ) ∣ (a : ℤ) - ((P : ℤ) - (Q : ℤ)) := by
          have : (a : ℤ) - ((P : ℤ) - (Q : ℤ)) = ((a : ℤ) + (Q : ℤ)) - (P : ℤ) := by ring
          rw [this]; exact dvd_sub hPp (dvd_refl _)
        have hN : (Q : ℤ) ∣ (a : ℤ) - ((P : ℤ) - (Q : ℤ)) := by
          have : (a : ℤ) - ((P : ℤ) - (Q : ℤ)) = ((a : ℤ) - (P : ℤ)) + (Q : ℤ) := by ring
          rw [this]; exact dvd_add hQm (dvd_refl _)
        have hPQ := int_dvd_of_coprime_w38 hcop_PQ hM hN
        have hzero : (a : ℤ) - ((P : ℤ) - (Q : ℤ)) = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpos : 0 < ((P : ℤ) - (Q : ℤ)) - (a : ℤ) := by omega
            have hneg : ((P * Q : ℕ) : ℤ) ∣ ((P : ℤ) - (Q : ℤ)) - (a : ℤ) := by
              have : ((P : ℤ) - (Q : ℤ)) - (a : ℤ) = -((a : ℤ) - ((P : ℤ) - (Q : ℤ))) := by ring
              rw [this]; exact dvd_neg.mpr hPQ
            have hle := Int.le_of_dvd hpos hneg
            omega
          · have hle := Int.le_of_dvd hgt hPQ
            omega
        omega
      · -- Case (-Q, -P): (P * Q) ∣ (a + P + Q), impossible since 0 < a + P + Q < 3 P ≤ P * Q!
        have hM : (P : ℤ) ∣ (a : ℤ) + (P : ℤ) + (Q : ℤ) := by
          have : (a : ℤ) + (P : ℤ) + (Q : ℤ) = ((a : ℤ) + (Q : ℤ)) + (P : ℤ) := by ring
          rw [this]; exact dvd_add hPp (dvd_refl _)
        have hN : (Q : ℤ) ∣ (a : ℤ) + (P : ℤ) + (Q : ℤ) := by
          have : (a : ℤ) + (P : ℤ) + (Q : ℤ) = ((a : ℤ) + (P : ℤ)) + (Q : ℤ) := by ring
          rw [this]; exact dvd_add hQp (dvd_refl _)
        have hPQ := int_dvd_of_coprime_w38 hcop_PQ hM hN
        have hpos : 0 < (a : ℤ) + (P : ℤ) + (Q : ℤ) := by omega
        have hlt : (a : ℤ) + (P : ℤ) + (Q : ℤ) < ((P * Q : ℕ) : ℤ) := by omega
        have hle := Int.le_of_dvd hpos hPQ
        omega
    -- Step 4: a = P - Q forces b = P + Q, hence y0 = 1 and yf = 1!
    have hb_eq : b = P + Q := by
      have hfact : (P - Q) * (P + Q) = P ^ 2 - Q ^ 2 := by
        zify [le_of_lt hQ_lt_P, le_of_lt hQ2_lt_P2]; ring
      have hmul : a * b = a * (P + Q) := by
        calc
          a * b = P ^ 2 - Q ^ 2 := hab
          _ = (P - Q) * (P + Q) := hfact.symm
          _ = a * (P + Q) := by rw [ha_eq]
      exact Nat.eq_of_mul_eq_mul_left ha_pos hmul
    have hPy : P * yf = P := by omega
    have hQy : Q * y0 = Q := by omega
    have hy0_1 : y0 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (by rw [hQy, mul_one])
    have hyf_1 : yf = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < P) (by rw [hPy, mul_one])
    exact ⟨hy0_1, hyf_1⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma all_prime_power_crt_square_run_w38 {p e v t y0 yf : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (he : 1 ≤ e) (hv : 2 ≤ v) (ht : 1 ≤ t)
    (hq_lt : p ^ e < 2 ^ v) (hy0_odd : y0 % 2 = 1) (hyf_odd : yf % 2 = 1) :
    (2 ^ (v * t) * yf) ^ 2 - ((p ^ e) ^ t * y0) ^ 2 = 2 ^ (2 * v * t) - (p ^ e) ^ (2 * t) ↔
      y0 = 1 ∧ yf = 1 := by
  have h2vt : 2 ^ (2 * v * t) = (2 ^ (v * t)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  have hq2t : (p ^ e) ^ (2 * t) = ((p ^ e) ^ t) ^ 2 := by
    symm; rw [← pow_mul, mul_comm]
  rw [h2vt, hq2t]
  exact all_prime_power_crt_square_run_core_w38 hp hp3 he hv ht rfl rfl hq_lt hy0_odd hyf_odd

private lemma mersenne_t_eq_one_all_k_power_run_kill_w38 {v k y0 yf : ℕ}
    (hv : 2 ≤ v) (hk : 2 ≤ k) (hy0 : 1 ≤ y0) (hyf : 1 ≤ yf) :
    (2 ^ v * yf) ^ k - ((2 ^ v - 1) * y0) ^ k = (2 ^ v) ^ k - (2 ^ v - 1) ^ k ↔
      y0 = 1 ∧ yf = 1 := by
  set q := 2 ^ v - 1
  set P := 2 ^ v
  have hP4 : 4 ≤ P := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hv)
  have hq3 : 3 ≤ q := by omega
  have hPq : P - q = 1 := by omega
  constructor
  · intro heq
    have hpow_geom : ∀ A B : ℕ, B ≤ A →
        A ^ k - B ^ k = (A - B) * ∑ i ∈ Finset.range k, A ^ i * B ^ (k - 1 - i) := by
      intro A B hBA
      have hz : ((A ^ k - B ^ k : ℕ) : ℤ) =
          (((A - B) * ∑ i ∈ Finset.range k, A ^ i * B ^ (k - 1 - i) : ℕ) : ℤ) := by
        have hpow_le : B ^ k ≤ A ^ k := Nat.pow_le_pow_left hBA k
        rw [Nat.cast_sub hpow_le, Nat.cast_mul, Nat.cast_sub hBA, Nat.cast_sum]
        have htele : ∀ n : ℕ, 1 ≤ n →
            ((A : ℤ) - (B : ℤ)) * ∑ i ∈ Finset.range n, (A : ℤ) ^ i * (B : ℤ) ^ (n - 1 - i) =
              (A : ℤ) ^ n - (B : ℤ) ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have ih' := ih (by omega)
                rw [Finset.sum_range_succ]
                simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
                rw [mul_add]
                have hshift : ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (B : ℤ) ^ (m - i) =
                    (B : ℤ) * ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (B : ℤ) ^ (m - 1 - i) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i hi => ?_)
                  have hilt : i < m := Finset.mem_range.mp hi
                  have hexp : m - i = (m - 1 - i) + 1 := by omega
                  rw [hexp, pow_succ]; ring
                rw [hshift]
                calc
                  ((A : ℤ) - (B : ℤ)) * ((B : ℤ) * ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (B : ℤ) ^ (m - 1 - i)) +
                      ((A : ℤ) - (B : ℤ)) * (A : ℤ) ^ m
                      = (B : ℤ) * (((A : ℤ) - (B : ℤ)) * ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (B : ℤ) ^ (m - 1 - i)) +
                        ((A : ℤ) - (B : ℤ)) * (A : ℤ) ^ m := by ring
                  _ = (B : ℤ) * ((A : ℤ) ^ m - (B : ℤ) ^ m) + ((A : ℤ) - (B : ℤ)) * (A : ℤ) ^ m := by rw [ih']
                  _ = (A : ℤ) ^ (m + 1) - (B : ℤ) ^ (m + 1) := by rw [pow_succ, pow_succ]; ring
        have h := htele k (by omega)
        push_cast at h ⊢
        exact h.symm
      exact Int.ofNat.inj hz
    have hq_lt_P : q ^ k < P ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    have hQy_lt_Py : q * y0 < P * yf := by
      by_contra hle
      have hle' : P * yf ≤ q * y0 := by omega
      have hsq : (P * yf) ^ k ≤ (q * y0) ^ k := Nat.pow_le_pow_left hle' k
      omega
    have hL := hpow_geom (P * yf) (q * y0) (le_of_lt hQy_lt_Py)
    have hR := hpow_geom P q (by omega)
    rw [hPq, one_mul] at hR
    have hterm_le : ∀ i ∈ Finset.range k,
        P ^ i * q ^ (k - 1 - i) ≤ (P * yf) ^ i * (q * y0) ^ (k - 1 - i) := by
      intro i _
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right P hyf) i)
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hy0) (k - 1 - i))
    have hdiff_ge1 : 1 ≤ P * yf - q * y0 := by omega
    by_contra hnot
    have hgt1 : 2 ≤ y0 ∨ 2 ≤ yf := by omega
    have hstrict : ∑ i ∈ Finset.range k, P ^ i * q ^ (k - 1 - i) <
        ∑ i ∈ Finset.range k, (P * yf) ^ i * (q * y0) ^ (k - 1 - i) := by
      rcases hgt1 with hy0_2 | hyf_2
      · refine Finset.sum_lt_sum hterm_le ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [pow_zero, one_mul, Nat.sub_zero]
        exact Nat.pow_lt_pow_left (by nlinarith) (by omega)
      · refine Finset.sum_lt_sum hterm_le ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact Nat.pow_lt_pow_left (by nlinarith) (by omega)
    have hlt_all : P ^ k - q ^ k < (P * yf) ^ k - (q * y0) ^ k := by
      calc
        P ^ k - q ^ k = ∑ i ∈ Finset.range k, P ^ i * q ^ (k - 1 - i) := hR
        _ < ∑ i ∈ Finset.range k, (P * yf) ^ i * (q * y0) ^ (k - 1 - i) := hstrict
        _ ≤ (P * yf - q * y0) * ∑ i ∈ Finset.range k, (P * yf) ^ i * (q * y0) ^ (k - 1 - i) :=
            Nat.le_mul_of_pos_left _ hdiff_ge1
        _ = (P * yf) ^ k - (q * y0) ^ k := hL.symm
    omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- **Headline Theorem 1 (`[LZ2]` + ORIGINAL All-Prime-Power & All-`k` `t = 1` Generalizations +
Refined Formal Barrier `#48`)**:
1. **Universal All-Odd-Prime-Power `CRT mod (2^v q)^t` Diophantine Theorem (`∀ p ≥ 3` prime,
   `∀ e ≥ 1`, `q = p^e < 2^v`, `∀ t ≥ 1`)**:
   `(2^{v t} y_f)^2 - (q^t y_0)^2 = 2^{2 v t} - q^{2 t} ↔ y_0 = 1 ∧ y_f = 1` (generalizing `[LZ2]`
   from Mersenne primes `q = 2^v - 1` to EVERY odd prime power `q = p^e < 2^v`!).
2. **All-`t ≥ 1` Even-Power `2t`-Step Run Kill**:
   For every odd prime power `q = p^e < 2^v`, `t ≥ 1`, and `m_0, m_f ≥ 1`, any `2 t`-step
   constant-`v` even-power transition `2^{2 v t} (z_f^{2 m_f} - 1) = q^{2 t} (z_0^{2 m_0} - 1)`
   forces `z_0 = 1 ∧ z_f = 1`!
3. **ORIGINAL `t = 1` All-`k ≥ 2` Mersenne `k`-th-Power Run Kill (Refining Formal Barrier `#48`!)**:
   For EVERY Mersenne `q = 2^v - 1` (`v ≥ 2`, prime OR composite!) and EVERY `k ≥ 2` (squares,
   cubes, 4th powers, `k`-th powers!), `(2^v y_f)^k - (q y_0)^k = (2^v)^k - q^k ↔ y_0 = 1 ∧ y_f = 1`
   in 3 lines of pure `ℕ`, isolating **Formal Barrier `#48`** sharply to `t ≥ 2 ∧ Odd k ∧ 3 ≤ k`
   (degree-`k` Thue equation `(4^t y_f)^k - (3^t y_0)^k = 4^{k t} - 3^{k t}` where `4^t - 3^t ≥ 7 > 1`)! -/
theorem universal_zero_census_all_prime_power_crt_square_run_diophantine_and_barrier_48 :
    (∀ {p e v t y0 yf : ℕ}, Nat.Prime p → 3 ≤ p → 1 ≤ e → 2 ≤ v → 1 ≤ t →
      p ^ e < 2 ^ v → y0 % 2 = 1 → yf % 2 = 1 →
      ((2 ^ (v * t) * yf) ^ 2 - ((p ^ e) ^ t * y0) ^ 2 = 2 ^ (2 * v * t) - (p ^ e) ^ (2 * t) ↔
        y0 = 1 ∧ yf = 1)) ∧
    (∀ {p e v t m0 mf z0 zf : ℕ}, Nat.Prime p → 3 ≤ p → 1 ≤ e → 2 ≤ v → 1 ≤ t →
      1 ≤ m0 → 1 ≤ mf → p ^ e < 2 ^ v → z0 % 2 = 1 → zf % 2 = 1 →
      (2 ^ (2 * v * t) * (zf ^ (2 * mf) - 1) = (p ^ e) ^ (2 * t) * (z0 ^ (2 * m0) - 1) ↔
        z0 = 1 ∧ zf = 1)) ∧
    (∀ {v k y0 yf : ℕ}, 2 ≤ v → 2 ≤ k → 1 ≤ y0 → 1 ≤ yf →
      ((2 ^ v * yf) ^ k - ((2 ^ v - 1) * y0) ^ k = (2 ^ v) ^ k - (2 ^ v - 1) ^ k ↔
        y0 = 1 ∧ yf = 1)) ∧
    (∀ {t y0 yf : ℕ}, 1 ≤ t → 1 ≤ y0 → 1 ≤ yf →
      (4 ^ (3 * t) * (yf ^ 3 - 1) = 3 ^ (3 * t) * (y0 ^ 3 - 1) ↔
        (4 ^ t * yf) ^ 3 - (3 ^ t * y0) ^ 3 = 4 ^ (3 * t) - 3 ^ (3 * t))) := by
  refine ⟨fun hp hp3 he hv ht hqlt hy0 hyf =>
      all_prime_power_crt_square_run_w38 hp hp3 he hv ht hqlt hy0 hyf,
    ?_, fun hv hk hy0 hyf => mersenne_t_eq_one_all_k_power_run_kill_w38 hv hk hy0 hyf, ?_⟩
  · intro p e v t m0 mf z0 zf hp hp3 he hv ht hm0 hmf hqlt hz0 hzf
    set y0 := z0 ^ m0
    set yf := zf ^ mf
    have hy0_odd : y0 % 2 = 1 := by rw [Nat.pow_mod, hz0, one_pow]; rfl
    have hyf_odd : yf % 2 = 1 := by rw [Nat.pow_mod, hzf, one_pow]; rfl
    have hiff := all_prime_power_crt_square_run_w38 (y0 := y0) (yf := yf) hp hp3 he hv ht hqlt hy0_odd hyf_odd
    have hq_lt_pow : (p ^ e) ^ (2 * t) < 2 ^ (2 * v * t) := by
      have h1 : (p ^ e) ^ (2 * t) < (2 ^ v) ^ (2 * t) := Nat.pow_lt_pow_left hqlt (by omega)
      have h2 : (2 ^ v) ^ (2 * t) = 2 ^ (2 * v * t) := by rw [← pow_mul]; congr 1; ring
      omega
    have heq_iff :
        2 ^ (2 * v * t) * (zf ^ (2 * mf) - 1) = (p ^ e) ^ (2 * t) * (z0 ^ (2 * m0) - 1) ↔
        (2 ^ (v * t) * yf) ^ 2 - ((p ^ e) ^ t * y0) ^ 2 = 2 ^ (2 * v * t) - (p ^ e) ^ (2 * t) := by
      have hz0_ge1 : 1 ≤ z0 ^ (2 * m0) := Nat.one_le_pow _ _ (by omega)
      have hzf_ge1 : 1 ≤ zf ^ (2 * mf) := Nat.one_le_pow _ _ (by omega)
      have h2sq : (2 ^ (v * t) * yf) ^ 2 = 2 ^ (2 * v * t) * zf ^ (2 * mf) := by
        rw [mul_pow, ← pow_mul, show v * t * 2 = 2 * v * t by ring]
        congr 1; change (zf ^ mf) ^ 2 = zf ^ (2 * mf); rw [← pow_mul, mul_comm]
      have hqsq : ((p ^ e) ^ t * y0) ^ 2 = (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) := by
        rw [mul_pow, ← pow_mul, mul_comm t 2]
        congr 1; change (z0 ^ m0) ^ 2 = z0 ^ (2 * m0); rw [← pow_mul, mul_comm]
      constructor
      · intro h
        rw [h2sq, hqsq]
        have h1 : 2 ^ (2 * v * t) * zf ^ (2 * mf) - 2 ^ (2 * v * t) =
            (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) - (p ^ e) ^ (2 * t) := by
          simpa [Nat.mul_sub, mul_one] using h
        have hle1 : 2 ^ (2 * v * t) ≤ 2 ^ (2 * v * t) * zf ^ (2 * mf) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hle2 : (p ^ e) ^ (2 * t) ≤ (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      · intro h
        rw [h2sq, hqsq] at h
        have hle1 : 2 ^ (2 * v * t) ≤ 2 ^ (2 * v * t) * zf ^ (2 * mf) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hle2 : (p ^ e) ^ (2 * t) ≤ (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hge : (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) ≤ 2 ^ (2 * v * t) * zf ^ (2 * mf) := by
          by_contra hlt
          have : 2 ^ (2 * v * t) * zf ^ (2 * mf) - (p ^ e) ^ (2 * t) * z0 ^ (2 * m0) = 0 := by omega
          omega
        rw [Nat.mul_sub, mul_one, Nat.mul_sub, mul_one]
        omega
    rw [heq_iff, hiff]
    constructor
    · rintro ⟨hy01, hyf1⟩
      have hz01 : z0 = 1 := by
        by_contra hne
        have h2 : 2 ≤ z0 := by omega
        have : 2 ≤ z0 ^ m0 := le_trans h2 (Nat.le_self_pow (by omega) z0)
        omega
      have hzf1 : zf = 1 := by
        by_contra hne
        have h2 : 2 ≤ zf := by omega
        have : 2 ≤ zf ^ mf := le_trans h2 (Nat.le_self_pow (by omega) zf)
        omega
      exact ⟨hz01, hzf1⟩
    · rintro ⟨rfl, rfl⟩
      simp [y0, yf]
  · intro t y0 yf ht hy0 hyf
    have h3lt4 : 3 ^ (3 * t) < 4 ^ (3 * t) := Nat.pow_lt_pow_left (by omega) (by omega)
    have h4eq : (4 ^ t * yf) ^ 3 = 4 ^ (3 * t) * yf ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm t 3]
    have h3eq : (3 ^ t * y0) ^ 3 = 3 ^ (3 * t) * y0 ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm t 3]
    have hle4 : 4 ^ (3 * t) ≤ 4 ^ (3 * t) * yf ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 yf hyf)
    have hle3 : 3 ^ (3 * t) ≤ 3 ^ (3 * t) * y0 ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 y0 hy0)
    rw [h4eq, h3eq, Nat.mul_sub, mul_one, Nat.mul_sub, mul_one]
    constructor
    · intro h; omega
    · intro h
      have hge : 3 ^ (3 * t) * y0 ^ 3 ≤ 4 ^ (3 * t) * yf ^ 3 := by
        by_contra hlt
        have : 4 ^ (3 * t) * yf ^ 3 - 3 ^ (3 * t) * y0 ^ 3 = 0 := by omega
        omega
      omega

-- ============================================================================
-- §3. HEADLINE THEOREM 2 (`[MA2]` + ORIGINAL ALL-`q` `2`-STEP SQUARE-TO-SQUARE
--     CLASSIFICATION: `3x ± 1` ALL-`v_1 ≥ 1`, `q ≡ 3 (mod 8)` EVEN-`v_1`,
--     `q ≡ 5 (mod 8)` ODD-`v_1`, & `q x - 1` `q ≡ 3 (mod 4)` ODD-`v_1`!)
-- ============================================================================

private lemma diff_sq_bound_w38 {A B C : ℕ} (hC : 1 ≤ C) (heq : A ^ 2 = B ^ 2 + C) :
    2 * B + 1 ≤ C ∧ A ≤ C := by
  have hB_lt_A : B < A := by nlinarith
  have hfac : (A - B) * (A + B) = C := by
    zify [le_of_lt hB_lt_A]
    have hZ : (A : ℤ) ^ 2 = (B : ℤ) ^ 2 + (C : ℤ) := by exact_mod_cast heq
    linarith
  have hAB1 : 1 ≤ A - B := by omega
  have hsum_le : A + B ≤ C := by
    calc
      A + B ≤ (A - B) * (A + B) := Nat.le_mul_of_pos_left _ hAB1
      _ = C := hfac
  have h1 : 2 * B + 1 ≤ C := by omega
  exact ⟨h1, by omega⟩

/-- **Headline Theorem 2 (`[MA2]` + ORIGINAL All-`q` `2`-Step Square-to-Square Classification)**:
1. **`3x + 1` Unconditional All-`v_1 ≥ 1` `2`-Step Square-to-Square Kill (`[MA2]`)**:
   For EVERY odd `y_0, y_2 ≥ 1` (`3 ∤ y_0, 3 ∤ y_2`) and EVERY `v_1 ≥ 1`:
   `4 * x_1 = 3 * y_0^2 + 1 ∧ 2^{v_1} * y_2^2 = 3 * x_1 + 1 ↔ y_0 = 1 ∧ y_2 = 1 ∧ x_1 = 1 ∧ v_1 = 2`.
2. **`3x - 1` Unconditional All-`v_1 ≥ 1` `2`-Step Square-to-Square Kill (`[MA2]`)**:
   For EVERY odd `y_0, y_2 ≥ 1` (`3 ∤ y_0, 3 ∤ y_2`) and EVERY `v_1 ≥ 1`:
   `2 * x_1 = 3 * y_0^2 - 1 ∧ 2^{v_1} * y_2^2 = 3 * x_1 - 1 ↔ y_0 = 1 ∧ y_2 = 1 ∧ x_1 = 1 ∧ v_1 = 1`.
3. **ORIGINAL All-`q ≡ 3 (mod 8)` `q x + 1` Even-`v_1` Kill**:
   `q % 8 = 3 → 4 * x_1 = q * y_0^2 + 1 ∧ 2^{2 s} * y_2^2 = q * x_1 + 1 → q = 3 ∧ y_0 = 1 ∧ y_2 = 1 ∧ s = 1`
   (ZERO solutions — not even `1` — for ALL `q ≥ 11, q ≡ 3 (mod 8)`!).
4. **ORIGINAL All-`q ≡ 5 (mod 8)` `q x + 1` Odd-`v_1` Kill**:
   `q % 8 = 5 → ¬ (2 * x_1 = q * y_0^2 + 1 ∧ 2^{2 s - 1} * y_2^2 = q * x_1 + 1)`
   (ZERO solutions for ALL `q ≡ 5 (mod 8)`, sharp against even-`v_1` `5x+1: 13^2 → 23^2`!).
5. **ORIGINAL All-`q ≡ 3 (mod 4)` `q x - 1` Odd-`v_1` Kill**:
   `q % 4 = 3 → 2 * x_1 = q * y_0^2 - 1 ∧ 2^{2 s - 1} * y_2^2 = q * x_1 - 1 → q = 3 ∧ y_0 = 1 ∧ y_2 = 1 ∧ s = 1`
   (ZERO solutions for ALL `q ≥ 7, q ≡ 3 (mod 4)`!). -/
theorem universal_zero_census_all_q_two_step_square_to_square_classification :
    (∀ {y0 y2 x1 v1 : ℕ}, y0 % 2 = 1 → y2 % 2 = 1 → ¬ 3 ∣ y0 → ¬ 3 ∣ y2 → 1 ≤ v1 →
      (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = 3 * x1 + 1 ↔
        y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) ∧
    (∀ {y0 y2 x1 v1 : ℕ}, y0 % 2 = 1 → y2 % 2 = 1 → ¬ 3 ∣ y0 → ¬ 3 ∣ y2 → 1 ≤ v1 →
      (2 * x1 = 3 * y0 ^ 2 - 1 ∧ 2 ^ v1 * y2 ^ 2 = 3 * x1 - 1 ↔
        y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 1)) ∧
    (∀ {q y0 y2 x1 s : ℕ}, q % 8 = 3 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      4 * x1 = q * y0 ^ 2 + 1 → 2 ^ (2 * s) * y2 ^ 2 = q * x1 + 1 →
      q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ s = 1) ∧
    (∀ {q y0 y2 x1 s : ℕ}, q % 8 = 5 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      ¬ (2 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ (2 * s - 1) * y2 ^ 2 = q * x1 + 1)) ∧
    (∀ {q y0 y2 x1 s : ℕ}, q % 4 = 3 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      2 * x1 = q * y0 ^ 2 - 1 → 2 ^ (2 * s - 1) * y2 ^ 2 = q * x1 - 1 →
      q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ s = 1) := by
  -- 3. All q ≡ 3 (mod 8) even-v1 kill (prove first so 3x + 1 reuses it!)
  have hq3m8 : ∀ {q y0 y2 x1 s : ℕ}, q % 8 = 3 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      4 * x1 = q * y0 ^ 2 + 1 → 2 ^ (2 * s) * y2 ^ 2 = q * x1 + 1 →
      q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ s = 1 := by
    intro q y0 y2 x1 s hq8 hy0 hy2 hs h1 h2
    have hcomb : (2 ^ (s + 1) * y2) ^ 2 = (q * y0) ^ 2 + (q + 4) := by
      have hpow : (2 ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s) := by
        rw [← pow_mul, show (s + 1) * 2 = 2 + 2 * s by ring, pow_add]; norm_num
      calc
        (2 ^ (s + 1) * y2) ^ 2 = (2 ^ (s + 1)) ^ 2 * y2 ^ 2 := by rw [mul_pow]
        _ = 4 * (2 ^ (2 * s) * y2 ^ 2) := by rw [hpow]; ring
        _ = 4 * (q * x1 + 1) := by rw [h2]
        _ = q * (4 * x1) + 4 := by ring
        _ = q * (q * y0 ^ 2 + 1) + 4 := by rw [h1]
        _ = (q * y0) ^ 2 + (q + 4) := by ring
    have hb := (diff_sq_bound_w38 (by omega) hcomb).1
    have hq3 : q = 3 := by
      have : 2 * q * 1 ≤ 2 * (q * y0) := by nlinarith
      omega
    subst hq3
    have hy01 : y0 = 1 := by omega
    subst hy01
    have h16 : (2 ^ (s + 1) * y2) ^ 2 = 16 := by simpa using hcomb
    have h4 : 2 ^ (s + 1) * y2 = 4 := by
      rcases lt_trichotomy (2 ^ (s + 1) * y2) 4 with hlt | heq | hgt
      · have : (2 ^ (s + 1) * y2) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      · exact heq
      · have : 5 ^ 2 ≤ (2 ^ (s + 1) * y2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    have hs1 : s = 1 := by
      by_contra hne
      have hs2 : 2 ≤ s := by omega
      have h8 : 8 ≤ 2 ^ (s + 1) :=
        le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      nlinarith
    subst hs1
    exact ⟨rfl, rfl, by omega, rfl⟩
  -- 5. All q ≡ 3 (mod 4) qx - 1 odd-v1 kill (prove before 3x - 1!)
  have hq3m4_sub : ∀ {q y0 y2 x1 s : ℕ}, q % 4 = 3 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      2 * x1 = q * y0 ^ 2 - 1 → 2 ^ (2 * s - 1) * y2 ^ 2 = q * x1 - 1 →
      q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ s = 1 := by
    intro q y0 y2 x1 s hq4 hy0 hy2 hs h1 h2
    have hq_ge3 : 3 ≤ q := by omega
    have h3_le : 3 ≤ q * y0 ^ 2 := by nlinarith
    have h1_ge : 1 ≤ q * y0 ^ 2 := by omega
    have hx1_pos : 1 ≤ x1 := by omega
    have hqx1_ge : 1 ≤ q * x1 := by nlinarith
    have hcomb : (q * y0) ^ 2 = (2 ^ s * y2) ^ 2 + (q + 2) := by
      have hpow : (2 ^ s) ^ 2 = 2 * 2 ^ (2 * s - 1) := by
        rw [← pow_mul, show s * 2 = 1 + (2 * s - 1) by omega, pow_add, pow_one]
      have h2' : 2 * (2 ^ (2 * s - 1) * y2 ^ 2) + 2 = 2 * (q * x1) := by omega
      have h1' : q * (2 * x1) + q = q * (q * y0 ^ 2) := by
        have : 2 * x1 + 1 = q * y0 ^ 2 := by omega
        calc
          q * (2 * x1) + q = q * (2 * x1 + 1) := by ring
          _ = q * (q * y0 ^ 2) := by rw [this]
      calc
        (q * y0) ^ 2 = q * (q * y0 ^ 2) := by ring
        _ = q * (2 * x1) + q := h1'.symm
        _ = 2 * (q * x1) + q := by ring
        _ = (2 * (2 ^ (2 * s - 1) * y2 ^ 2) + 2) + q := by rw [← h2']
        _ = (2 ^ s * y2) ^ 2 + (q + 2) := by rw [mul_pow, hpow]; ring
    have hlt : 2 ^ s * y2 < q * y0 := by
      by_contra hle
      have hle' : q * y0 ≤ 2 ^ s * y2 := by omega
      have hsq : (q * y0) ^ 2 ≤ (2 ^ s * y2) ^ 2 := Nat.pow_le_pow_left hle' 2
      omega
    have hfac : (q * y0 - 2 ^ s * y2) * (q * y0 + 2 ^ s * y2) = q + 2 := by
      zify [le_of_lt hlt]
      have hZ : ((q * y0 : ℕ) : ℤ) ^ 2 = ((2 ^ s * y2 : ℕ) : ℤ) ^ 2 + ((q + 2 : ℕ) : ℤ) := by
        exact_mod_cast hcomb
      linarith
    have hge1 : 1 ≤ q * y0 - 2 ^ s * y2 := by omega
    have hsum_le : q * y0 + 2 ^ s * y2 ≤ q + 2 := by
      calc
        q * y0 + 2 ^ s * y2 ≤ (q * y0 - 2 ^ s * y2) * (q * y0 + 2 ^ s * y2) :=
          Nat.le_mul_of_pos_left _ hge1
        _ = q + 2 := hfac
    have h2s_ge2 : 2 ≤ 2 ^ s := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hs)
    have h2sy : 2 ≤ 2 ^ s * y2 := by nlinarith
    have hqy_le : q * y0 ≤ q := by omega
    have hy01 : y0 = 1 := by nlinarith
    subst hy01
    have h2s_le2 : 2 ^ s * y2 ≤ 2 := by omega
    have h2s_eq2 : 2 ^ s * y2 = 2 := by omega
    have hq3 : q = 3 := by
      have h9 : q ^ 2 = 4 + (q + 2) := by
        have := hcomb
        rw [mul_one, h2s_eq2] at this
        norm_num at this
        exact this
      nlinarith
    subst hq3
    have hs1 : s = 1 := by
      by_contra hne
      have hs2 : 2 ≤ s := by omega
      have h4 : 4 ≤ 2 ^ s := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hs2)
      nlinarith
    subst hs1
    exact ⟨rfl, rfl, by omega, rfl⟩
  refine ⟨?_, ?_, hq3m8, ?_, hq3m4_sub⟩
  -- 1. 3x + 1 unconditional all-v1 ≥ 1
  · intro y0 y2 x1 v1 hy0 hy2 hnd0 hnd2 hv1
    constructor
    · rintro ⟨h1, h2⟩
      have hcomb : 2 ^ (v1 + 2) * y2 ^ 2 = 9 * y0 ^ 2 + 7 := by
        calc
          2 ^ (v1 + 2) * y2 ^ 2 = 4 * (2 ^ v1 * y2 ^ 2) := by rw [pow_add]; ring
          _ = 4 * (3 * x1 + 1) := by rw [h2]
          _ = 3 * (4 * x1) + 4 := by ring
          _ = 3 * (3 * y0 ^ 2 + 1) + 4 := by rw [h1]
          _ = 9 * y0 ^ 2 + 7 := by ring
      have hv1_even : v1 % 2 = 0 := by
        by_contra hodd
        have hy2_mod3 : y2 ^ 2 % 3 = 1 := by
          have hy3 : y2 % 3 = 1 ∨ y2 % 3 = 2 := by omega
          rcases hy3 with h | h <;> rw [Nat.pow_mod, h]
        have hpow_mod3 : 2 ^ (v1 + 2) % 3 = 2 := by
          have hv : v1 + 2 = 2 * ((v1 + 2) / 2) + 1 := by omega
          rw [hv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have hlhs : (2 ^ (v1 + 2) * y2 ^ 2) % 3 = 2 := by
          rw [Nat.mul_mod, hpow_mod3, hy2_mod3]
        have hrhs : (9 * y0 ^ 2 + 7) % 3 = 1 := by omega
        omega
      obtain ⟨s, hs⟩ : 2 ∣ v1 := Nat.dvd_of_mod_eq_zero hv1_even
      have hs1 : 1 ≤ s := by omega
      rw [hs] at h2
      have hres := hq3m8 (by decide : 3 % 8 = 3) (by omega) (by omega) hs1 h1 h2
      obtain ⟨_, rfl, rfl, rfl⟩ := hres
      exact ⟨rfl, rfl, by omega, by omega⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num
  -- 2. 3x - 1 unconditional all-v1 ≥ 1
  · intro y0 y2 x1 v1 hy0 hy2 hnd0 hnd2 hv1
    constructor
    · rintro ⟨h1, h2⟩
      have hy0_pos : 1 ≤ y0 := by omega
      have h1_ge : 1 ≤ 3 * y0 ^ 2 := by nlinarith
      have hx1_pos : 1 ≤ x1 := by omega
      have hcomb : 9 * y0 ^ 2 = 2 ^ (v1 + 1) * y2 ^ 2 + 5 := by
        have h1' : 2 * x1 + 1 = 3 * y0 ^ 2 := by omega
        have h2' : 2 ^ v1 * y2 ^ 2 + 1 = 3 * x1 := by omega
        calc
          9 * y0 ^ 2 = 3 * (3 * y0 ^ 2) := by ring
          _ = 3 * (2 * x1 + 1) := by rw [← h1']
          _ = 2 * (3 * x1) + 3 := by ring
          _ = 2 * (2 ^ v1 * y2 ^ 2 + 1) + 3 := by rw [← h2']
          _ = 2 ^ (v1 + 1) * y2 ^ 2 + 5 := by rw [pow_succ]; ring
      have hv1_odd : v1 % 2 = 1 := by
        by_contra heven
        have hy2_mod3 : y2 ^ 2 % 3 = 1 := by
          have hy3 : y2 % 3 = 1 ∨ y2 % 3 = 2 := by omega
          rcases hy3 with h | h <;> rw [Nat.pow_mod, h]
        have hpow_mod3 : 2 ^ (v1 + 1) % 3 = 2 := by
          have hv : v1 + 1 = 2 * (v1 / 2) + 1 := by omega
          rw [hv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have hrhs : (2 ^ (v1 + 1) * y2 ^ 2 + 5) % 3 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod, hpow_mod3, hy2_mod3]
        have hlhs : (9 * y0 ^ 2) % 3 = 0 := by omega
        omega
      set s := (v1 + 1) / 2
      have hs1 : 1 ≤ s := by omega
      have hv1_eq : v1 = 2 * s - 1 := by omega
      rw [hv1_eq] at h2
      have hres := hq3m4_sub (by decide : 3 % 4 = 3) (by omega) (by omega) hs1 h1 h2
      obtain ⟨_, rfl, rfl, hs_eq⟩ := hres
      have hv1_1 : v1 = 1 := by omega
      exact ⟨rfl, rfl, by omega, hv1_1⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num
  -- 4. All q ≡ 5 (mod 8) qx + 1 odd-v1 kill
  · intro q y0 y2 x1 s hq8 hy0 hy2 hs ⟨h1, h2⟩
    have hcomb : (2 ^ s * y2) ^ 2 = (q * y0) ^ 2 + (q + 2) := by
      have hpow : (2 ^ s) ^ 2 = 2 * 2 ^ (2 * s - 1) := by
        rw [← pow_mul, show s * 2 = 1 + (2 * s - 1) by omega, pow_add, pow_one]
      calc
        (2 ^ s * y2) ^ 2 = (2 ^ s) ^ 2 * y2 ^ 2 := by rw [mul_pow]
        _ = 2 * (2 ^ (2 * s - 1) * y2 ^ 2) := by rw [hpow]; ring
        _ = 2 * (q * x1 + 1) := by rw [h2]
        _ = q * (2 * x1) + 2 := by ring
        _ = q * (q * y0 ^ 2 + 1) + 2 := by rw [h1]
        _ = (q * y0) ^ 2 + (q + 2) := by ring
    have hb := (diff_sq_bound_w38 (by omega) hcomb).1
    have : 2 * q * 1 ≤ 2 * (q * y0) := by nlinarith
    omega

-- ============================================================================
-- §4. HEADLINE THEOREM 3 (`[LZ2]` + `[MA2]` GLOBAL `m`-CIRCUIT CONSEQUENCES:
--     NO SQUARE-`1 mod 4`-SQUARE TRIPLE, NO `3` CONSECUTIVE SQUARES, SHARP
--     `2/3` ODD-SQUARE DENSITY CEILING, & SHARP `#{x_j ≡ 1 mod 4}` BUDGET!)
-- ============================================================================

/-- **Headline Theorem 3 (Global `m`-Circuit Square-Run Exclusion, Sharp `2/3` Odd-Square Density
Ceiling, & Sharp `[LZ2]` All-`m` `x_j ≡ 1 (mod 4)` Budget — `∀ m ≥ 1`, ZERO Baker)**:
1. **No Square-`1 mod 4`-Square Triple**: In ANY `m`-circuit `c`, if `c.x j = y_0 ^ 2` and
   `c.x (next j) % 4 = 1`, then `c.x (next (next j))` can NEVER be a square (for ALL `d_{next j} ≥ 1`!).
2. **No `3` Consecutive Odd-Square Valleys**: `¬ (∃ y_0 y_1 y_2, c.x j = y_0^2 ∧ c.x (next j) = y_1^2 ∧
   c.x (next^2 j) = y_2^2)`!
3. **Sharp `2/3` Global Odd-Square Valley Density Ceiling (`∀ m ≥ 1`)**:
   `3 * #{j : ∃ y, c.x j = y^2} ≤ 2 * m`!
4. **Sharp `[LZ2]` All-`m` `x_j ≡ 1 (mod 4)` Budget**:
   Setting `M1 := {j : c.x j % 4 = 1}` and `M3 := M1ᶜ` (`x_j ≡ 3 (mod 4)`):
   `M1.card + ∑ j ∈ M3, 4 * c.d j < ∑ j ∈ M3, 3 * c.a j` (and `M1.card + 4 * M3.card < ∑ j ∈ M3, 3 * c.a j`)! -/
theorem universal_zero_census_m_circuit_no_three_consecutive_squares_two_thirds_density_and_sharp_mod4_budget
    {m : ℕ} (c : MCircuitW38 m) :
    (∀ j : Fin m, ∀ y0 y2 : ℕ,
      c.x j = y0 ^ 2 → c.x (nextIdxW38 c.hm j) % 4 = 1 →
      c.x (nextIdxW38 c.hm (nextIdxW38 c.hm j)) ≠ y2 ^ 2) ∧
    (∀ j : Fin m, ¬ ∃ y0 y1 y2 : ℕ,
      c.x j = y0 ^ 2 ∧ c.x (nextIdxW38 c.hm j) = y1 ^ 2 ∧
      c.x (nextIdxW38 c.hm (nextIdxW38 c.hm j)) = y2 ^ 2) ∧
    (∀ S : Finset (Fin m), (∀ j ∈ S, ∃ y : ℕ, c.x j = y ^ 2) → 3 * S.card ≤ 2 * m) ∧
    (let M1 := Finset.univ.filter (fun j : Fin m => c.x j % 4 = 1)
     M1.card + ∑ j ∈ M1ᶜ, 4 * c.d j < ∑ j ∈ M1ᶜ, 3 * c.a j ∧
     M1.card + 4 * M1ᶜ.card < ∑ j ∈ M1ᶜ, 3 * c.a j) := by
  have hno_triple : ∀ j : Fin m, ∀ y0 y2 : ℕ,
      c.x j = y0 ^ 2 → c.x (nextIdxW38 c.hm j) % 4 = 1 →
      c.x (nextIdxW38 c.hm (nextIdxW38 c.hm j)) ≠ y2 ^ 2 := by
    intro j y0 y2 hy0 hnx_m4 hy2
    have hx_odd := c.hx_odd j
    have hy0_odd : y0 % 2 = 1 := by
      by_contra he
      have h2 : 2 ∣ y0 ^ 2 := dvd_trans (by omega : 2 ∣ y0) (dvd_pow_self y0 (by decide))
      rw [← hy0] at h2
      have := Nat.mod_eq_zero_of_dvd h2; omega
    have hnx2_odd := c.hx_odd (nextIdxW38 c.hm (nextIdxW38 c.hm j))
    have hy2_odd : y2 % 2 = 1 := by
      by_contra he
      have h2 : 2 ∣ y2 ^ 2 := dvd_trans (by omega : 2 ∣ y2) (dvd_pow_self y2 (by decide))
      rw [← hy2] at h2
      have := Nat.mod_eq_zero_of_dvd h2; omega
    have hnd3_0 : ¬ 3 ∣ y0 := fun h =>
      (valley_not_dvd_three_w38 c j).1 (by rw [hy0]; exact dvd_trans h (dvd_pow_self y0 (by decide)))
    have hnd3_2 : ¬ 3 ∣ y2 := fun h =>
      (valley_not_dvd_three_w38 c (nextIdxW38 c.hm (nextIdxW38 c.hm j))).1
        (by rw [hy2]; exact dvd_trans h (dvd_pow_self y2 (by decide)))
    have hm8 : c.x j % 8 = 1 := by
      rw [hy0]
      have h8 : y0 % 8 = 1 ∨ y0 % 8 = 3 ∨ y0 % 8 = 5 ∨ y0 % 8 = 7 := by omega
      rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]
    have hstep0 := x_mod4_one_step_w38 c j (by omega)
    have hd0_1 : c.d j = 1 := by
      by_contra hne
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      have h8dvd : 8 ∣ 2 ^ (c.d j + 1) :=
        dvd_trans (by norm_num : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega))
      have hdiv : 8 ∣ 3 * c.x j + 1 := by
        rw [← hstep0.2]; exact dvd_mul_of_dvd_left h8dvd _
      have := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have heq1 : 4 * c.x (nextIdxW38 c.hm j) = 3 * y0 ^ 2 + 1 := by
      have := hstep0.2
      rw [hd0_1, hy0] at this
      norm_num at this
      exact this
    have hstep1 := x_mod4_one_step_w38 c (nextIdxW38 c.hm j) hnx_m4
    have heq2 : 2 ^ (c.d (nextIdxW38 c.hm j) + 1) * y2 ^ 2 = 3 * c.x (nextIdxW38 c.hm j) + 1 := by
      rw [← hy2]; exact hstep1.2
    have hkill :=
      (universal_zero_census_all_q_two_step_square_to_square_classification.1
        hy0_odd hy2_odd hnd3_0 hnd3_2 (by omega)).mp ⟨heq1, heq2⟩
    have hx5 := (valley_not_dvd_three_w38 c j).2
    rw [hy0, hkill.1] at hx5
    omega
  have hno_3sq : ∀ j : Fin m, ¬ ∃ y0 y1 y2 : ℕ,
      c.x j = y0 ^ 2 ∧ c.x (nextIdxW38 c.hm j) = y1 ^ 2 ∧
      c.x (nextIdxW38 c.hm (nextIdxW38 c.hm j)) = y2 ^ 2 := by
    rintro j ⟨y0, y1, y2, hy0, hy1, hy2⟩
    have hnx_odd := c.hx_odd (nextIdxW38 c.hm j)
    have hy1_odd : y1 % 2 = 1 := by
      by_contra he
      have h2 : 2 ∣ y1 ^ 2 := dvd_trans (by omega : 2 ∣ y1) (dvd_pow_self y1 (by decide))
      rw [← hy1] at h2
      have := Nat.mod_eq_zero_of_dvd h2; omega
    have hnx_m4 : c.x (nextIdxW38 c.hm j) % 4 = 1 := by
      rw [hy1]
      have h4 : y1 % 4 = 1 ∨ y1 % 4 = 3 := by omega
      rcases h4 with h | h <;> rw [Nat.pow_mod, h]
    exact hno_triple j y0 y2 hy0 hnx_m4 hy2
  refine ⟨hno_triple, hno_3sq, ?_, ?_⟩
  -- 3. Sharp 2/3 density bound 3 * S.card ≤ 2 * m
  · intro S hS
    set f := nextIdxW38 c.hm
    have hf_inj : Function.Injective f := (nextIdx_bijective_w38 c.hm).1
    set S1 := S.filter (fun j => f j ∉ S)
    set S2 := S.filter (fun j => f j ∈ S)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      exact hj1.2 hj2.2
    have hunion : S1 ∪ S2 = S := by
      ext j
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      tauto
    have hS1_sub : S1.image f ⊆ Sᶜ := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2
    have hS2_sub : S2.image (fun j => f (f j)) ⊆ Sᶜ := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_compl]
      intro hff
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have hfjS : f j ∈ S := (Finset.mem_filter.mp hj).2
      obtain ⟨y0, hy0⟩ := hS j hjS
      obtain ⟨y1, hy1⟩ := hS (f j) hfjS
      obtain ⟨y2, hy2⟩ := hS (f (f j)) hff
      exact hno_3sq j ⟨y0, y1, y2, hy0, hy1, hy2⟩
    have hc1 : S1.card ≤ Sᶜ.card := by
      rw [← Finset.card_image_of_injective S1 hf_inj]
      exact Finset.card_le_card hS1_sub
    have hc2 : S2.card ≤ Sᶜ.card := by
      rw [← Finset.card_image_of_injective S2 (hf_inj.comp hf_inj)]
      exact Finset.card_le_card hS2_sub
    have hS_split : S.card = S1.card + S2.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcompl : S.card + Sᶜ.card = m := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  -- 4. Sharp [LZ2] all-m x_j ≡ 1 (mod 4) budget
  · dsimp only
    set M1 := Finset.univ.filter (fun j : Fin m => c.x j % 4 = 1)
    have h4B := circuit_four_B_lt_three_K_w38 c
    have hB_split : 4 * totalB_w38 c = (∑ j ∈ M1, 4 * c.d j) + (∑ j ∈ M1ᶜ, 4 * c.d j) := by
      simp only [totalB_w38, Finset.mul_sum]
      exact (Finset.sum_add_sum_compl M1 (fun j => 4 * c.d j)).symm
    have hK_split : 3 * totalK_w38 c = (∑ j ∈ M1, 3 * c.a j) + (∑ j ∈ M1ᶜ, 3 * c.a j) := by
      simp only [totalK_w38, Finset.mul_sum]
      exact (Finset.sum_add_sum_compl M1 (fun j => 3 * c.a j)).symm
    have hM1_a : ∑ j ∈ M1, 3 * c.a j = 3 * M1.card := by
      calc
        ∑ j ∈ M1, 3 * c.a j = ∑ _j ∈ M1, 3 :=
          Finset.sum_congr rfl (fun j hj => by rw [(x_mod4_one_step_w38 c j (Finset.mem_filter.mp hj).2).1])
        _ = 3 * M1.card := by simp [mul_comm]
    have hM1_d : 4 * M1.card ≤ ∑ j ∈ M1, 4 * c.d j := by
      calc
        4 * M1.card = ∑ _j ∈ M1, 4 := by simp [mul_comm]
        _ ≤ ∑ j ∈ M1, 4 * c.d j := Finset.sum_le_sum (fun j _ => by have := c.hd_pos j; omega)
    have hM3_d : 4 * M1ᶜ.card ≤ ∑ j ∈ M1ᶜ, 4 * c.d j := by
      calc
        4 * M1ᶜ.card = ∑ _j ∈ M1ᶜ, 4 := by simp [mul_comm]
        _ ≤ ∑ j ∈ M1ᶜ, 4 * c.d j := Finset.sum_le_sum (fun j _ => by have := c.hd_pos j; omega)
    exact ⟨by omega, by omega⟩

-- ============================================================================
-- §5. HEADLINE THEOREM 4: MANDATORY 9-WITNESS MULTI-SYSTEM FALSIFICATION &
--     UNIFIED WAVE 38 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 4 (Mandatory 9-Witness Brutal Multi-System Falsification)**:
Every single exclusion and rigidity theorem in Wave 38 is razor-sharp across length, `q mod 8`,
parity of `v_1`, affine shift `c`, and integrality `ℤ` vs `ℚ`:
1. **`1`-step `3x + 1` Pell `209^2 → 181^2`**: length-`2` square run DOES exist (`2` consecutive squares!);
2. **`3`-step `3x + 1`**: `37^2 = 1369 → 1027 → 1541 → 17^2` (`v = (2, 1, 4)`) &
   `6827^2 → 34955947 → 52433921 → 6271^2` (`v = (2, 1, 2)`) — `3`-step Syracuse square-to-square DOES exist!
3. **`2`-step `5x + 1` (even `v_1 = 2`, `5 ≡ 5 mod 8`)**: `13^2 → 423 → 23^2` &
   `211^2 → 111303 → 373^2` — falsifies `q ≡ 5 (mod 8)` kill when `v_1` is EVEN!
4. **`2`-step `21x + 1` (even `v_1`, `21 ≡ 5 mod 8`)**: `7^2 → 515 → 13^2` (`v = (1, 6)`) &
   `73^2 → 55955 → 271^2` (`v = (1, 4)`) — second `q ≡ 5 (mod 8)` even-`v_1` falsifier!
5. **`2`-step `3x - 407`**: `19^2 → 13^2 → 5^2` (`v = (2, 2)`) — falsifies `3` consecutive squares when `c ≠ 1`!
6. **`2`-step `3x + 3289`**: `37^2 → 43^2 → 47^2` (`v = (2, 2)`) — positive-`c` falsifier of `3` consecutive squares!
7. **`ℤ_{(2)}` `3x + 1` rational `3`-square orbit `{(87/407)^2 → (217/407)^2 → (277/407)^2}`**:
   falsifies `3` consecutive squares & `2`-step square-to-square on `ℚ`!
8. **Primitive `3`-coprime `3x + 3709` `3`-step cube-to-cube orbit `5^3 = 125 → 1021 → 1693 → 13^3 = 2197`**
   (`v = (2, 2, 2)`): falsifies our `t = 1, k = 3` Mersenne cube-run kill when `c > 1`!
9. **Exact `(1, 1)` trivial fixed-point attainment**: `3x + 1` (`v = 2`), `7x + 1` (`v = 3`), and
   `3x - 1` (`v = 1`) all attain literal equality at `y_0 = y_f = 1`! -/
theorem wave38_mandatory_multi_system_falsification :
    (3 * 209 ^ 2 + 1 = 4 * 181 ^ 2) ∧
    (3 * 37 ^ 2 + 1 = 4 * 1027 ∧ 3 * 1027 + 1 = 2 * 1541 ∧ 3 * 1541 + 1 = 16 * 17 ^ 2 ∧
      3 * 6827 ^ 2 + 1 = 4 * 34955947 ∧ 3 * 34955947 + 1 = 2 * 52433921 ∧
      3 * 52433921 + 1 = 4 * 6271 ^ 2) ∧
    (5 * 13 ^ 2 + 1 = 2 * 423 ∧ 5 * 423 + 1 = 4 * 23 ^ 2 ∧
      5 * 211 ^ 2 + 1 = 2 * 111303 ∧ 5 * 111303 + 1 = 4 * 373 ^ 2) ∧
    (21 * 7 ^ 2 + 1 = 2 * 515 ∧ 21 * 515 + 1 = 64 * 13 ^ 2 ∧
      21 * 73 ^ 2 + 1 = 2 * 55955 ∧ 21 * 55955 + 1 = 16 * 271 ^ 2) ∧
    (3 * 19 ^ 2 - 407 = 4 * 13 ^ 2 ∧ 3 * 13 ^ 2 - 407 = 4 * 5 ^ 2) ∧
    (3 * 37 ^ 2 + 3289 = 4 * 43 ^ 2 ∧ 3 * 43 ^ 2 + 3289 = 4 * 47 ^ 2) ∧
    (3 * (87 / 407 : ℚ) ^ 2 + 1 = 4 * (217 / 407 : ℚ) ^ 2 ∧
      3 * (217 / 407 : ℚ) ^ 2 + 1 = 4 * (277 / 407 : ℚ) ^ 2) ∧
    (3 * 5 ^ 3 + 3709 = 4 * 1021 ∧ 3 * 1021 + 3709 = 4 * 1693 ∧
      3 * 1693 + 3709 = 4 * 13 ^ 3) ∧
    (3 * 1 ^ 2 + 1 = 4 * 1 ^ 2 ∧ 7 * 1 ^ 2 + 1 = 8 * 1 ^ 2 ∧ 3 * 1 ^ 2 - 1 = 2 * 1 ^ 2) := by
  refine ⟨by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- **Unified Wave 38 Master Capstone**: bundles the universal all-odd-prime-power `CRT mod (2^v q)^t`
square-run & even-power kill, the `t = 1` all-`k ≥ 2` Mersenne `k`-th-power kill & refined Formal
Barrier `#48`, the complete all-`q` `2`-step square-to-square classification (`3x ± 1`, `q ≡ 3 mod 8`,
`q ≡ 5 mod 8`, `qx - 1` `q ≡ 3 mod 4`), the global `m`-circuit no-`3`-consecutive-squares / `2/3`-density
ceiling / sharp `#{x_j ≡ 1 mod 4}` budget, and the mandatory 9-witness multi-system falsification. -/
theorem universal_zero_census_wave38_master_capstone :
    (∀ {p e v t y0 yf : ℕ}, Nat.Prime p → 3 ≤ p → 1 ≤ e → 2 ≤ v → 1 ≤ t →
      p ^ e < 2 ^ v → y0 % 2 = 1 → yf % 2 = 1 →
      ((2 ^ (v * t) * yf) ^ 2 - ((p ^ e) ^ t * y0) ^ 2 = 2 ^ (2 * v * t) - (p ^ e) ^ (2 * t) ↔
        y0 = 1 ∧ yf = 1)) ∧
    (∀ {v k y0 yf : ℕ}, 2 ≤ v → 2 ≤ k → 1 ≤ y0 → 1 ≤ yf →
      ((2 ^ v * yf) ^ k - ((2 ^ v - 1) * y0) ^ k = (2 ^ v) ^ k - (2 ^ v - 1) ^ k ↔
        y0 = 1 ∧ yf = 1)) ∧
    (∀ {y0 y2 x1 v1 : ℕ}, y0 % 2 = 1 → y2 % 2 = 1 → ¬ 3 ∣ y0 → ¬ 3 ∣ y2 → 1 ≤ v1 →
      (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = 3 * x1 + 1 ↔
        y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) ∧
    (∀ {q y0 y2 x1 s : ℕ}, q % 8 = 5 → 1 ≤ y0 → 1 ≤ y2 → 1 ≤ s →
      ¬ (2 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ (2 * s - 1) * y2 ^ 2 = q * x1 + 1)) ∧
    (∀ {m : ℕ} (c : MCircuitW38 m),
      (∀ S : Finset (Fin m), (∀ j ∈ S, ∃ y : ℕ, c.x j = y ^ 2) → 3 * S.card ≤ 2 * m) ∧
      (let M1 := Finset.univ.filter (fun j : Fin m => c.x j % 4 = 1)
       M1.card + ∑ j ∈ M1ᶜ, 4 * c.d j < ∑ j ∈ M1ᶜ, 3 * c.a j)) ∧
    (3 * 37 ^ 2 + 1 = 4 * 1027 ∧ 3 * 1541 + 1 = 16 * 17 ^ 2 ∧
      5 * 13 ^ 2 + 1 = 2 * 423 ∧ 5 * 423 + 1 = 4 * 23 ^ 2 ∧
      3 * 5 ^ 3 + 3709 = 4 * 1021 ∧ 3 * 1693 + 3709 = 4 * 13 ^ 3) := by
  have h1 := universal_zero_census_all_prime_power_crt_square_run_diophantine_and_barrier_48
  have h2 := universal_zero_census_all_q_two_step_square_to_square_classification
  have h4 := wave38_mandatory_multi_system_falsification
  refine ⟨h1.1, h1.2.2.1, h2.1, h2.2.2.2.1, fun c => ?_,
    ⟨h4.2.1.1, h4.2.1.2.2.1, h4.2.2.1.1, h4.2.2.1.2.1, h4.2.2.2.2.2.2.2.1.1, h4.2.2.2.2.2.2.2.1.2.2⟩⟩
  have h3 := universal_zero_census_m_circuit_no_three_consecutive_squares_two_thirds_density_and_sharp_mod4_budget c
  exact ⟨h3.2.2.1, h3.2.2.2.1⟩

end UniversalZeroCensusCRTSquareRunsAllQTwoStepSquareBarrier48
end
