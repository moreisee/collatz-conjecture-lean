module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.FareyCycles
public import Collatz.Log23CF
public import Collatz.DeepCycleBound
public import Collatz.DeepMCycles
public import Collatz.SturmianCycles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eliahou (1993) Real-Log Cycle Theory, Unconditional `1,179,648` / `k ≥ 3,631` Record, Deep `m`-Cycle Length Breakthroughs & Modular/Catalan Obstructions

This module develops five unconditional and parametric pillars of Collatz cycle theory:

1. **General Parametric Real-Log Eliahou Unimodular Theorem (`eliahou_unimodular_real_log`,
   `eliahou_unimodular_of_nat_certs`)**:
   Using the 50-digit `Log23CF` logarithm bounds (no huge integer powers), for ANY verified range
   `∀ x, 0 < x → x < N₀ → ReachesOne x` and ANY unimodular Farey bracket
   `p_L / q_L < log₂ 3 < log₂(3 + 1 / N₀) < p_U / q_U` (`p_U * q_L = p_L * q_U + 1`), every
   nontrivial Syracuse cycle `(n, k)` satisfies:
   - exact positive linear-combination decomposition `k = a * q_U + b * q_L`, `S = a * p_U + b * p_L` (`a, b ≥ 1`),
   - odd-step bound `q_L + q_U ≤ k`, total halvings `p_L + p_U ≤ S`, standard Collatz period
     `q_L + q_U + p_L + p_U ≤ syracuseCollatzSteps k n`,
   - reduced-period bounds `q_L + q_U ≤ k / Nat.gcd S k` and `p_L + p_U ≤ S / Nat.gcd S k`,
   - exact standard Collatz cycle bridge `collatz_cycle_to_syracuse_cycle` (`collatzIter L n = n`,
     `n ≠ 1, 2, 4` ⇒ `∃ m k, 1 < m ∧ Odd m ∧ 0 < k ∧ syracuseIter k m = m ∧ syracuseCollatzSteps k m = L`).

2. **Unconditional Verification Past One Million (`1,179,648`) & New Unconditional Cycle Length Record**:
   Extending `DeepCycleBound.sieveTreeK16` by two pure-kernel `rfl` chunks (`q₀ = 14, 16`) proves
   `ReachesOne n` for every `1 ≤ n ≤ 1,179,648` (crossing `1,000,000` and `1,166,400`), immediately
   upgrading our unconditional nontrivial cycle lower bounds to:
   - odd steps **`3,631 ≤ k`** (and reduced period **`3,631 ≤ k / Nat.gcd S k`**),
   - total halvings **`5,755 ≤ S`**,
   - standard Collatz cycle length **`9,386 ≤ L`** (for both Syracuse and standard `collatzIter` cycles!),
   - 6-digit cycle ratio pinning **`1.5849625 < S / k < 1.5849630`**.

3. **Unconditional Deep `m`-Cycle Length Breakthroughs (`m ≤ 20`, `m ≤ 27`, `m ≤ 31`, `m ≤ 50`)**:
   Combining `reachesOne_lt_1179648` (`N₀ = 1,179,649`, `K ≥ 3,631`) with
   `DeepMCycles.mCycle_arc_partition_height` and multi-step `Log23CF` unimodular Farey pushes proves
   unconditionally for every nontrivial `C : MCycle m`:
   - `m ≤ 20` (specifically `19, 20`, as `m ≤ 18` is impossible): **`C.K ≥ 190,537`, `C.S ≥ 301,994`, `L ≥ 492,531`**,
   - `m ≤ 27`: **`C.K ≥ 79,335`, `C.S ≥ 125,743`, `L ≥ 205,078`**,
   - `m ≤ 31`: **`C.K ≥ 47,468`, `C.S ≥ 75,235`, `L ≥ 122,703`**,
   - `m ≤ 50`: **`C.K ≥ 15,601`, `C.S ≥ 24,727`, `L ≥ 40,328`**.

4. **Exact Conditional Historical & World-Record Eliahou Milestones (via `Log23CF`)**:
   - Eliahou (1993) `N₀ = 2^40`: **`k ≥ 10,781,274`, `S ≥ 17,087,915`, `L ≥ 27,869,189`**,
   - Simons–de Weger (2005) `N₀ = 2^50`: **`k ≥ 64,497,107`, `S ≥ 102,225,496`, `L ≥ 166,722,603`**,
   - Oliveira e Silva `N₀ = 2^60`: **`k ≥ 397,573,379`, `S ≥ 630,138,897`, `L ≥ 1,027,712,276`**,
   - Barina (2020 `2^68` & 2025 `2^71`) / Hercher (2023): **`k ≥ 72,057,431,991`, `S ≥ 114,208,327,604`, `L ≥ 186,265,759,595`**.

5. **Exact Modular, Prime-Divisor & Elementary Mod-8 Catalan Obstructions**:
   - Exact residue-parity coupling `syracuseStep n % 3 = 1 ↔ Even (syracuseVal n)` and
     `syracuseStep n % 3 = 2 ↔ Odd (syracuseVal n)` on every Syracuse step and cycle,
   - `Nat.Coprime (2^S - 3^k) 6` and every prime `p ∣ (2^S - 3^k)` satisfies `5 ≤ p` and `(2 : ZMod p)^S = (3 : ZMod p)^k`,
   - Elementary mod-8 Catalan theorem `2^S - 3^k = 1 ↔ S = 2 ∧ k = 1`, yielding `5 ≤ 2^S - 3^k` and
     `(2^S - 3^k) % 6 ∈ {1, 5}` for every nontrivial cycle.
-/

@[expose] public section

noncomputable section

/-!
## 1. General Parametric Real-Log Eliahou Unimodular Theorem & Standard Collatz Cycle Bridge
-/

section RealLogEliahou

/-- Exact real-log ratio sandwich for any nontrivial Syracuse cycle above a verified threshold `N₀`:
`Real.log 3 / Real.log 2 < (syracuseExpSum k n : ℝ) / k ≤ Real.log (3 + 1 / N₀) / Real.log 2`. -/
theorem syracuse_cycle_log_ratio_bounds {N₀ n k : ℕ} (hN₀ : 1 ≤ N₀)
    (hver : ∀ x, 0 < x → x < N₀ → ReachesOne x)
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    Real.log 3 / Real.log 2 < (syracuseExpSum k n : ℝ) / (k : ℝ) ∧
    (syracuseExpSum k n : ℝ) / (k : ℝ) ≤ Real.log (3 + 1 / (N₀ : ℝ)) / Real.log 2 := by
  rcases syracuse_cycle_exists_min (by omega) hodd hk hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, _, hm_cyc, hm_exp, _, hm_min_m⟩
  set m := syracuseIter j₀ n
  have hm_ge_N : N₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have hreach : ReachesOne m := hver m hm_pos hlt
    have hsyr : SyracuseReachesOne m :=
      (reachesOne_iff_syracuseReachesOne (Nat.odd_iff.mp hm_odd)).mp hreach
    have hm1 : m = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hm_cyc⟩).mp hsyr
    have hn1 : n = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hcyc⟩).mp ⟨j₀, hm1⟩
    omega
  have hprod : 2 ^ syracuseExpSum k m * m ^ k ≤ (3 * m + 1) ^ k :=
    syracuse_cycle_min_le hm_pos hm_cyc hm_min_m
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k m := syracuse_cycle_pow_lt hk hm_cyc
  rw [hm_exp] at hprod hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN₀_pos_R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  constructor
  · have hpos := real_log_sub_pos_of_pow_lt hpow
    rw [div_lt_div_iff₀ hlog2_pos hk_pos_R]
    linarith
  · have hprodR : (2 : ℝ) ^ syracuseExpSum k n * (m : ℝ) ^ k ≤ (3 * (m : ℝ) + 1) ^ k := by
      exact_mod_cast hprod
    have hdiv : (2 : ℝ) ^ syracuseExpSum k n ≤ (3 + 1 / (m : ℝ)) ^ k := by
      have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos_R k
      have hrew : (3 * (m : ℝ) + 1) / (m : ℝ) = 3 + 1 / (m : ℝ) := by field_simp
      rw [← hrew, div_pow, le_div_iff₀ hmk_pos]
      exact hprodR
    have hbase : 3 + 1 / (m : ℝ) ≤ 3 + 1 / (N₀ : ℝ) := by
      have h1 : 1 / (m : ℝ) ≤ 1 / (N₀ : ℝ) :=
        one_div_le_one_div_of_le hN₀_pos_R (Nat.cast_le.mpr hm_ge_N)
      linarith
    have h2S_le : (2 : ℝ) ^ syracuseExpSum k n ≤ (3 + 1 / (N₀ : ℝ)) ^ k :=
      le_trans hdiv (pow_le_pow_left₀ (by positivity) hbase k)
    have hlog := Real.log_le_log (by positivity) h2S_le
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_div_iff₀ hk_pos_R hlog2_pos]
    linarith

/-- **General Parametric Real-Log Eliahou (1993) Unimodular Farey Theorem**:
given ANY verified threshold `N₀ ≥ 1` (`∀ x, 0 < x → x < N₀ → ReachesOne x`) and ANY unimodular
Farey bracket `p_L / q_L < log₂ 3 < log₂(3 + 1 / N₀) < p_U / q_U` (`p_U * q_L = p_L * q_U + 1`),
every nontrivial Syracuse cycle `(n, k)` satisfies:
1. positive unimodular linear combination `k = a * q_U + b * q_L` and `S = a * p_U + b * p_L` (`a, b ≥ 1`),
2. `q_L + q_U ≤ k`,
3. `p_L + p_U ≤ syracuseExpSum k n`,
4. `(p_L + q_L) + (p_U + q_U) ≤ syracuseCollatzSteps k n`,
5. reduced-period bounds `q_L + q_U ≤ k / Nat.gcd S k` and `p_L + p_U ≤ S / Nat.gcd S k`. -/
theorem eliahou_unimodular_real_log {p_L q_L p_U q_U N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hunimod : p_U * q_L = p_L * q_U + 1)
    (hlow : (p_L : ℝ) * Real.log 2 < (q_L : ℝ) * Real.log 3)
    (hhigh : (q_U : ℝ) * Real.log (3 + 1 / (N₀ : ℝ)) < (p_U : ℝ) * Real.log 2)
    (hver : ∀ x, 0 < x → x < N₀ → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * q_U + b * q_L ∧ syracuseExpSum k n = a * p_U + b * p_L) ∧
      q_L + q_U ≤ k ∧
      p_L + p_U ≤ syracuseExpSum k n ∧
      (p_L + q_L) + (p_U + q_U) ≤ syracuseCollatzSteps k n ∧
      q_L + q_U ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      p_L + p_U ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k := by
  set S := syracuseExpSum k n
  have hrat_bounds := syracuse_cycle_log_ratio_bounds hN₀ hver hn hodd hk hcyc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h1 := hrat_bounds.1
    rw [div_lt_div_iff₀ hlog2_pos hk_pos_R] at h1
    linarith
  have hS_le_log : (S : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (3 + 1 / (N₀ : ℝ)) := by
    have h2 := hrat_bounds.2
    rw [div_le_div_iff₀ hk_pos_R hlog2_pos] at h2
    linarith
  have hratio : q_U * S < p_U * k := by
    have hmul1 : (q_U : ℝ) * ((S : ℝ) * Real.log 2) ≤
        (q_U : ℝ) * ((k : ℝ) * Real.log (3 + 1 / (N₀ : ℝ))) :=
      mul_le_mul_of_nonneg_left hS_le_log (Nat.cast_nonneg q_U)
    have hmul2 : (k : ℝ) * ((q_U : ℝ) * Real.log (3 + 1 / (N₀ : ℝ))) <
        (k : ℝ) * ((p_U : ℝ) * Real.log 2) :=
      mul_lt_mul_of_pos_left hhigh hk_pos_R
    have hltR : ((q_U * S : ℕ) : ℝ) * Real.log 2 < ((p_U * k : ℕ) : ℝ) * Real.log 2 := by
      push_cast; linarith
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hltR hlog2_pos.le)
  rcases real_farey_sandwich_of_ratio hunimod hlow hk hpos hratio with ⟨hdecomp, hk_ge, hS_ge⟩
  have hL_ge : (p_L + q_L) + (p_U + q_U) ≤ syracuseCollatzSteps k n := by
    rw [syracuseCollatzSteps_eq_expSum_add]; omega
  -- Reduced-period `(k', S') = (k / gcd S k, S / gcd S k)` satisfies the exact same strict ratio sandwich!
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S hk
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_right S k
  have hd_dvd_S : d ∣ S := Nat.gcd_dvd_left S k
  set k' := k / d
  set S' := S / d
  have hk_mul : d * k' = k := Nat.mul_div_cancel' hd_dvd_k
  have hS_mul : d * S' = S := Nat.mul_div_cancel' hd_dvd_S
  have hk'_pos : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk hd_dvd_k) hd_pos
  have hpos' : 0 < (S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 := by
    have hd_pos_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hmul : (d : ℝ) * ((S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) =
        (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      have h1 : (d : ℝ) * (S' : ℝ) = (S : ℝ) := by exact_mod_cast hS_mul
      have h2 : (d : ℝ) * (k' : ℝ) = (k : ℝ) := by exact_mod_cast hk_mul
      calc (d : ℝ) * ((S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3)
          = ((d : ℝ) * (S' : ℝ)) * Real.log 2 - ((d : ℝ) * (k' : ℝ)) * Real.log 3 := by ring
        _ = (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by rw [h1, h2]
    nlinarith
  have hratio' : q_U * S' < p_U * k' := by
    have h1 : d * (q_U * S') < d * (p_U * k') := by
      have hl : d * (q_U * S') = q_U * S := by rw [← hS_mul]; ring
      have hr : d * (p_U * k') = p_U * k := by rw [← hk_mul]; ring
      rw [hl, hr]; exact hratio
    exact Nat.lt_of_mul_lt_mul_left h1
  rcases real_farey_sandwich_of_ratio hunimod hlow hk'_pos hpos' hratio' with ⟨_, hk'_ge, hS'_ge⟩
  exact ⟨hdecomp, by omega, by omega, hL_ge, by omega, by omega⟩

/-- Pure-`ℕ` 50-digit `Log23CF` certificate wrapper for `eliahou_unimodular_real_log`:
certifies `q_U * log(3 + 1/N₀) < p_U * log 2` from `log(1 + 1/(3 N₀)) < 1/(3 N₀)` without any
large integer exponentiation! -/
theorem eliahou_unimodular_of_nat_certs {p_L q_L p_U q_U N₀ c : ℕ}
    (hN₀ : 1 ≤ N₀) (hqL : 0 < q_L) (hpU : 0 < p_U)
    (hunimod : p_U * q_L = p_L * q_U + 1)
    (hlow_nat : p_L * log2NumHi ≤ q_L * log3NumLo)
    (hgap_nat : q_U * log3NumHi + c ≤ p_U * log2NumLo)
    (hcert_nat : q_U * 10 ^ 50 ≤ 3 * N₀ * c)
    (hver : ∀ x, 0 < x → x < N₀ → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * q_U + b * q_L ∧ syracuseExpSum k n = a * p_U + b * p_L) ∧
      q_L + q_U ≤ k ∧
      p_L + p_U ≤ syracuseExpSum k n ∧
      (p_L + q_L) + (p_U + q_U) ≤ syracuseCollatzSteps k n ∧
      q_L + q_U ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      p_L + p_U ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k := by
  have hlow : (p_L : ℝ) * Real.log 2 < (q_L : ℝ) * Real.log 3 :=
    mul_log2_lt_mul_log3_of_nat hqL hlow_nat
  have hgap : (c : ℝ) / (10 : ℝ) ^ 50 < (p_U : ℝ) * Real.log 2 - (q_U : ℝ) * Real.log 3 :=
    mul_log2_sub_mul_log3_gt_of_nat hpU hgap_nat
  have hhigh : (q_U : ℝ) * Real.log (3 + 1 / (N₀ : ℝ)) < (p_U : ℝ) * Real.log 2 := by
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
    have hlog_step : Real.log (3 + 1 / (N₀ : ℝ)) - Real.log 3 < 1 / (3 * (N₀ : ℝ)) := by
      have hdiv : (3 + 1 / (N₀ : ℝ)) / 3 = 1 + 1 / (3 * (N₀ : ℝ)) := by field_simp
      rw [← Real.log_div (by positivity) (by norm_num), hdiv]
      have hpos_eps : (0 : ℝ) < 1 / (3 * (N₀ : ℝ)) := by positivity
      have h1 := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (3 * (N₀ : ℝ)))
        (by linarith)
      linarith
    have hqU_mul : (q_U : ℝ) * (Real.log (3 + 1 / (N₀ : ℝ)) - Real.log 3) ≤
        (q_U : ℝ) / (3 * (N₀ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog_step.le (Nat.cast_nonneg q_U)
      rwa [mul_one_div] at this
    have hcertR : (q_U : ℝ) / (3 * (N₀ : ℝ)) ≤ (c : ℝ) / (10 : ℝ) ^ 50 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((q_U * 10 ^ 50 : ℕ) : ℝ) ≤ ((3 * N₀ * c : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcert_nat
      push_cast at hcast
      linarith
    linarith
  exact eliahou_unimodular_real_log hN₀ hunimod hlow hhigh hver hn hodd hk hcyc

private theorem collatzStep_in_trivial {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 4) :
    collatzStep n = 1 ∨ collatzStep n = 2 ∨ collatzStep n = 4 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem collatzIter_in_trivial {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 4) (t : ℕ) :
    collatzIter t n = 1 ∨ collatzIter t n = 2 ∨ collatzIter t n = 4 := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih => rw [collatzIter_succ]; exact ih (collatzStep_in_trivial h)

private theorem collatzIter_periodic_reachesOne_trivial {n L : ℕ} (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hreach : ReachesOne n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  rcases hreach with ⟨t, ht⟩
  have hmod : ∀ r : ℕ, collatzIter (r * L) n = n := by
    intro r
    induction r with
    | zero => simp [collatzIter_zero]
    | succ r ih => rw [Nat.succ_mul, collatzIter_add, hcyc, ih]
  have hle : t ≤ t * L := Nat.le_mul_of_pos_right t hL
  have hsplit : t * L = (t * L - t) + t := by omega
  have heq : collatzIter (t * L - t) 1 = n := by
    rw [← ht, ← collatzIter_add, ← hsplit, hmod t]
  rw [← heq]
  exact collatzIter_in_trivial (Or.inl rfl) (t * L - t)

private theorem collatzIter_even_between_syracuse {n : ℕ} (hodd : n % 2 = 1)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ syracuseVal n) :
    collatzIter t n % 2 = 0 := by
  have hstep1 : collatzIter 1 n = 3 * n + 1 := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
  have hdvd_full : 2 ^ syracuseVal n ∣ 3 * n + 1 :=
    ⟨syracuseStep n, (syracuseVal_mul_syracuseStep n).symm⟩
  -- For `0 ≤ s ≤ syracuseVal n`, `collatzIter (s + 1) n = (3 * n + 1) / 2 ^ s`!
  have hdiv : ∀ s ≤ syracuseVal n, collatzIter (s + 1) n = (3 * n + 1) / 2 ^ s := by
    intro s hs
    induction s with
    | zero => simpa using hstep1
    | succ s ih =>
      have hs_lt : s < syracuseVal n := by omega
      have hcur := ih (le_of_lt hs_lt)
      have h2s1_dvd : 2 ^ (s + 1) ∣ 3 * n + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : s + 1 ≤ syracuseVal n)) hdvd_full
      have hcur_ev : collatzIter (s + 1) n % 2 = 0 := by
        rw [hcur]
        rcases h2s1_dvd with ⟨q, hq⟩
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
        omega
      rw [collatzIter_succ', collatzStep_even hcur_ev, hcur, Nat.div_div_eq_div_mul, ← pow_succ]
  set s := t - 1
  have ht_eq : t = s + 1 := by omega
  have hs_lt : s < syracuseVal n := by omega
  rw [ht_eq, hdiv s (le_of_lt hs_lt)]
  have h2s1_dvd : 2 ^ (s + 1) ∣ 3 * n + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : s + 1 ≤ syracuseVal n)) hdvd_full
  rcases h2s1_dvd with ⟨q, hq⟩
  rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
  omega

private theorem collatzIter_odd_eq_syracuse {m₁ m₂ L : ℕ} (hm1 : m₁ % 2 = 1) (hm2 : m₂ % 2 = 1)
    (h : collatzIter L m₁ = m₂) :
    ∃ k : ℕ, syracuseIter k m₁ = m₂ ∧ syracuseCollatzSteps k m₁ = L := by
  induction L using Nat.strong_induction_on generalizing m₁ with
  | ind L ih =>
    by_cases hL0 : L = 0
    · subst hL0
      simp only [collatzIter_zero] at h
      exact ⟨0, h, rfl⟩
    · have hL_ge : syracuseVal m₁ + 1 ≤ L := by
        by_contra hlt
        push Not at hlt
        have hev := collatzIter_even_between_syracuse hm1 (t := L) (by omega) (by omega)
        rw [h] at hev; omega
      set L' := L - (syracuseVal m₁ + 1)
      have hL_eq : L = L' + (syracuseVal m₁ + 1) := by omega
      have hnext : collatzIter L' (syracuseStep m₁) = m₂ := by
        rw [← collatzIter_syracuseStep hm1, ← collatzIter_add, ← hL_eq, h]
      have hstep_odd : syracuseStep m₁ % 2 = 1 := stripTwos_mod_two (by omega : 0 < 3 * m₁ + 1)
      have hval_pos : 1 ≤ syracuseVal m₁ := by
        have hmul := syracuseVal_mul_syracuseStep m₁
        by_contra h0
        have hv0 : syracuseVal m₁ = 0 := by omega
        rw [hv0, pow_zero, one_mul] at hmul
        omega
      rcases ih L' (by omega) hstep_odd hnext with ⟨k', hk'_iter, hk'_steps⟩
      refine ⟨k' + 1, ?_, ?_⟩
      · rw [syracuseIter_succ]; exact hk'_iter
      · rw [syracuseCollatzSteps, hk'_steps]; omega

/-- **Exact Standard-Collatz to Syracuse Cycle Bridge**:
for ANY positive integer `n ∉ {1, 2, 4}` on a standard Collatz cycle `collatzIter L n = n` (`L > 0`),
there exist an odd integer `m > 1` (namely `stripTwos n`) and `k > 0` such that
`syracuseIter k m = m` and `syracuseCollatzSteps k m = L`. -/
theorem collatz_cycle_to_syracuse_cycle {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ m k : ℕ, 1 < m ∧ Odd m ∧ 0 < k ∧ syracuseIter k m = m ∧ syracuseCollatzSteps k m = L := by
  have hnot_reach : ¬ ReachesOne n := fun hr => by
    have htriv := collatzIter_periodic_reachesOne_trivial hL hcyc hr
    rcases htriv with rfl | rfl | rfl <;> simp at hnt
  set m := stripTwos n
  have hm_odd_mod : m % 2 = 1 := stripTwos_mod_two hn
  have hm_odd : Odd m := Nat.odd_iff.mpr hm_odd_mod
  have hm_eq : collatzIter (twoVal n) n = m := collatzIter_twoVal n
  have hm_cyc : collatzIter L m = m := by
    rw [← hm_eq, ← collatzIter_add, add_comm, collatzIter_add, hcyc]
  have hm_gt1 : 1 < m := by
    have hm_pos : 0 < m := stripTwos_pos hn
    by_contra hle
    have hm1 : m = 1 := by omega
    exact hnot_reach ⟨twoVal n, hm_eq.trans hm1⟩
  rcases collatzIter_odd_eq_syracuse hm_odd_mod hm_odd_mod hm_cyc with ⟨k, hk_iter, hk_steps⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_steps
    simp [syracuseCollatzSteps] at hk_steps
    omega
  exact ⟨m, k, hm_gt1, hm_odd, hk_pos, hk_iter, hk_steps⟩

end RealLogEliahou

/-!
## 2. Unconditional Crossing of One Million (`1,179,648`) & New Cycle Length Record (`k ≥ 3,631, S ≥ 5,755, L ≥ 9,386`)
-/

section UnconditionalMillionAnd3631

/-- Chunk 7: `[917504, 1048576)` (`q ∈ [14, 16)`, stride `65536`, crossing `1,000,000`!) by pure kernel `rfl`. -/
private theorem check_k16_chunk7 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 14 = true := rfl

/-- Chunk 8: `[1048576, 1179648)` (`q ∈ [16, 18)`, stride `65536`, crossing `1,166,400`!) by pure kernel `rfl`. -/
private theorem check_k16_chunk8 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 16 = true := rfl

/-- **Unconditional Verification Past One Million (`n < 1,179,648`)**:
every positive natural number `n < 1179648` reaches `1` under `collatzStep`, verified purely by
Lean 4 kernel reduction (`DeepCycleBound.reachesOne_lt_917504` + two pure-kernel `sieveTreeK16` chunks). -/
theorem reachesOne_lt_1179648 : ∀ n, 0 < n → n < 1179648 → ReachesOne n := by
  apply reachesOne_lt_of_no_minimalCounterexample
  intro n hmin hlt
  have hthresh : sieveTreeK16.maxThreshold 0 0 ≤ 4 := by rw [sieveTreeK16_maxThreshold]
  by_cases h0 : n < 917504
  · exact hmin.2.1 (reachesOne_lt_917504 n (by have := hmin.1; omega) h0)
  · by_cases h7 : n < 1048576
    · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 14)
        sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk7 hmin (by omega) (by omega)
    · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 16)
        sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk8 hmin (by omega) (by omega)

/-- Every positive natural number `n ≤ 1,179,648` reaches `1` under `collatzStep`. -/
theorem reachesOne_le_1179648 : ∀ n, 0 < n → n ≤ 1179648 → ReachesOne n := by
  intro n hn hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact reachesOne_of_collatzStep (reachesOne_lt_1179648 589824 (by decide) (by decide))
  · exact reachesOne_lt_1179648 n hn hlt

/-- **One Million Milestone**: every positive integer `n ≤ 1,000,000` reaches `1` unconditionally! -/
theorem reachesOne_le_one_million : ∀ n, 0 < n → n ≤ 1000000 → ReachesOne n :=
  fun n hn hle => reachesOne_lt_1179648 n hn (by omega)

/-- Any odd periodic point of `syracuseStep` with `n ≤ 1,179,648` must equal `1`. -/
theorem syracuse_no_nontrivial_cycle_le_1179648 {n : ℕ} (hodd : Odd n) (hle : n ≤ 1179648)
    (hper : SyracusePeriodic n) : n = 1 := by
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hreach : SyracuseReachesOne n :=
    (reachesOne_iff_syracuseReachesOne hodd').mp (reachesOne_le_1179648 n (by omega) hle)
  exact (syracusePeriodic_reachesOne_iff hper).mp hreach

/-- **New Deepest Unconditional Cycle Lower Bound (`k ≥ 3,631`, `S ≥ 5,755`, `L ≥ 9,386`)**:
combining `reachesOne_le_1179648` (`N₀ = 1,179,649`) with the exact unimodular Farey bracket
`(1054 / 665, 4701 / 2966)` via 50-digit `Log23CF` bounds proves EVERY nontrivial Syracuse cycle
`(n, k)` satisfies:
- `k = 2966 * a + 665 * b` and `S = 4701 * a + 1054 * b` for integers `a, b ≥ 1`,
- odd-step count **`3,631 ≤ k`**,
- total halvings **`5,755 ≤ syracuseExpSum k n`**,
- standard Collatz cycle length **`9,386 ≤ syracuseCollatzSteps k n`**,
- reduced-period bounds **`3,631 ≤ k / Nat.gcd S k`** and **`5,755 ≤ S / Nat.gcd S k`**. -/
theorem nontrivial_cycle_length_ge_3631 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 2966 + b * 665 ∧ syracuseExpSum k n = a * 4701 + b * 1054) ∧
      3631 ≤ k ∧
      5755 ≤ syracuseExpSum k n ∧
      9386 ≤ syracuseCollatzSteps k n ∧
      3631 ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      5755 ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k := by
  have hver : ∀ x, 0 < x → x < 1179649 → ReachesOne x :=
    fun x hx hlt => reachesOne_le_1179648 x hx (by omega)
  exact eliahou_unimodular_of_nat_certs
    (p_L := 1054) (q_L := 665) (p_U := 4701) (q_U := 2966) (N₀ := 1179649)
    (c := 83810240729799005184310474273844734040944947749)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `3,631` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_3631 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 3631)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hge := (nontrivial_cycle_length_ge_3631 (by omega) hodd hk hcyc).2.1
  omega

/-- **Unconditional Standard Collatz Cycle Length Lower Bound (`L ≥ 9,386`)**:
every nontrivial standard Collatz cycle `collatzIter L n = n` (`n > 0`, `L > 0`, `n ≠ 1, 2, 4`)
has length **`9,386 ≤ L`**! -/
theorem nontrivial_collatz_cycle_length_ge_9386 {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    9386 ≤ L := by
  rcases collatz_cycle_to_syracuse_cycle hn hL hcyc hnt with ⟨m, k, hm, hodd, hk, hscyc, hsteps⟩
  rw [← hsteps]
  exact (nontrivial_cycle_length_ge_3631 hm hodd hk hscyc).2.2.2.1

/-- **Unconditional 6-Digit Cycle-Ratio Pinning**:
every nontrivial Syracuse cycle `(n, k)` has its halving-to-odd-step ratio `S / k` pinned strictly
inside **`(1.5849625, 1.5849630)`**! -/
theorem nontrivial_cycle_ratio_six_digits {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (15849625 / 10000000 : ℝ) < (syracuseExpSum k n : ℝ) / (k : ℝ) ∧
    (syracuseExpSum k n : ℝ) / (k : ℝ) < (15849630 / 10000000 : ℝ) := by
  have hver : ∀ x, 0 < x → x < 1179649 → ReachesOne x :=
    fun x hx hlt => reachesOne_le_1179648 x hx (by omega)
  have hrat := syracuse_cycle_log_ratio_bounds (by decide : 1 ≤ 1179649) hver hn hodd hk hcyc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hlo : (15849625 : ℝ) * Real.log 2 < (10000000 : ℝ) * Real.log 3 :=
      mul_log2_lt_mul_log3_of_nat (by decide) (Nat.le_of_ble_eq_true rfl)
    have h1 : (15849625 / 10000000 : ℝ) < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]; linarith
    exact lt_trans h1 hrat.1
  · have hdecomp := (nontrivial_cycle_length_ge_3631 hn hodd hk hcyc).1
    rcases hdecomp with ⟨a, b, ha, hb, hk_eq, hS_eq⟩
    have hlt_2966 : 2966 * syracuseExpSum k n < 4701 * k := by
      rw [hS_eq, hk_eq]
      have h1 : 2966 * (a * 4701 + b * 1054) + b = 4701 * (a * 2966 + b * 665) := by ring
      omega
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hltR : (syracuseExpSum k n : ℝ) / (k : ℝ) < (4701 : ℝ) / 2966 := by
      rw [div_lt_div_iff₀ hk_pos_R (by norm_num)]
      have hcast : ((syracuseExpSum k n * 2966 : ℕ) : ℝ) < ((4701 * k : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (by omega)
      push_cast at hcast; linarith
    linarith [show (4701 : ℝ) / 2966 < 15849630 / 10000000 by norm_num]

end UnconditionalMillionAnd3631

/-!
## 3. Unconditional Deep `m`-Cycle Length Breakthroughs (`m ≤ 20`, `m ≤ 27`, `m ≤ 31`, `m ≤ 50`)
-/

section DeepMCycleLengthBreakthroughs

private theorem arc_coeff_anti_gen {β : ℝ} (hβ : 1 ≤ β) {m r s : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) :
    ((s - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - s + 1) - 1) ≤
      ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - r + 1) - 1) := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hkm : k < m := by omega
    have hprev := ih (le_of_lt hkm)
    have hstep : ((k + 1 - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - (k + 1) + 1) - 1) ≤
        ((k - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - k + 1) - 1) := by
      have hk1 : (((k + 1 - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [this]; push_cast; rfl
      have hpow_step : β ^ (m - k + 1) = β * β ^ (m - (k + 1) + 1) := by
        have : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
        rw [this, pow_succ']
      have hge1 : 1 ≤ β ^ (m - (k + 1) + 1) := one_le_pow₀ hβ
      rw [hk1, hpow_step]
      nlinarith
    exact le_trans hstep hprev

private theorem mCycle_small_card_lt_gen {M m r sc E : ℕ} (hmM : m ≤ M) (hr1 : 1 ≤ r)
    (hcoeff : ((r - 1 : ℕ) : ℝ) * ((1584962 / 1000000 : ℝ) - 1) +
        ((1584963 / 1000000 : ℝ) ^ (M + 1 - r) - 1) ≤ (sc : ℝ) * ((1584962 / 1000000 : ℝ) - 1))
    (C : MCycle m) (hK_gt : sc * E < C.K) :
    (Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)).card < r := by
  set S := Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)
  by_cases hmr : m < r
  · have hle : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
    omega
  by_contra hge; push Not at hge
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_le : ∀ i ∈ S, C.x i + 1 ≤ 2 ^ E := fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
  have harc := mCycle_arc_partition_height C S hSne Nat.one_le_two_pow hS_le
  set β : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_lo : (1584962 / 1000000 : ℝ) < β := by
    dsimp only [β]; rw [lt_div_iff₀ hlog2_pos]
    have h2 := log3_gt_lo; unfold log3NumLo at h2
    have h3 := log2_lt_hi; unfold log2NumHi at h3
    nlinarith
  have hβ_hi : β < (1584963 / 1000000 : ℝ) := by
    dsimp only [β]; rw [div_lt_iff₀ hlog2_pos]
    have h2 := log3_lt_hi; unfold log3NumHi at h2
    have h3 := log2_gt_lo; unfold log2NumLo at h3
    nlinarith
  have hβ_ge1 : 1 ≤ β := by linarith
  have hS_le_m : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m
  have hanti := arc_coeff_anti_gen hβ_ge1 hr1 hge hS_le_m
  have hpow_le : β ^ (m - r + 1) ≤ (1584963 / 1000000 : ℝ) ^ (M + 1 - r) := by
    calc
      β ^ (m - r + 1) ≤ β ^ (M + 1 - r) := pow_le_pow_right₀ hβ_ge1 (by omega)
      _ ≤ (1584963 / 1000000 : ℝ) ^ (M + 1 - r) := pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) _
  have hsc_ge_r : (r - 1 : ℕ) ≤ sc := by
    have h19 : (1 : ℝ) ≤ (1584963 / 1000000 : ℝ) ^ (M + 1 - r) := one_le_pow₀ (by norm_num)
    have hlt : ((r - 1 : ℕ) : ℝ) * ((1584962 / 1000000 : ℝ) - 1) ≤
        (sc : ℝ) * ((1584962 / 1000000 : ℝ) - 1) := by linarith
    have hrR : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := by nlinarith
    exact Nat.cast_le.mp hrR
  have hcoeff_β : ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - r + 1) - 1) ≤ (sc : ℝ) * (β - 1) := by
    have hdiff_nn : (0 : ℝ) ≤ ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := Nat.cast_le.mpr hsc_ge_r
      linarith
    have hmon : ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) * ((1584962 / 1000000 : ℝ) - 1) ≤
        ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) * (β - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
    linarith
  have hlog2E : Real.log ((2 ^ E : ℕ) : ℝ) = (E : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2E_nn : 0 ≤ Real.log ((2 ^ E : ℕ) : ℝ) := by rw [hlog2E]; positivity
  have hcomb : (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤ (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2) := by
    rw [← hlog2E]
    exact le_trans harc (mul_le_mul_of_nonneg_right (le_trans hanti hcoeff_β) hlog2E_nn)
  have hβ1_eq : (β - 1) * Real.log 2 = Real.log 3 - Real.log 2 := by
    dsimp only [β]; field_simp [ne_of_gt hlog2_pos]
  have hrhs_eq : (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2) =
      ((sc * E : ℕ) : ℝ) * (Real.log 3 - Real.log 2) := by
    push_cast
    calc
      (sc : ℝ) * (β - 1) * ((E : ℝ) * Real.log 2)
          = (sc : ℝ) * (E : ℝ) * ((β - 1) * Real.log 2) := by ring
      _ = (sc : ℝ) * (E : ℝ) * (Real.log 3 - Real.log 2) := by rw [hβ1_eq]
  rw [hrhs_eq] at hcomb
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by
    have h2 := log2_lt_hi; unfold log2NumHi at h2
    have h3 := log3_gt_lo; unfold log3NumLo at h3
    linarith
  have hK_le_R : (C.K : ℝ) ≤ ((sc * E : ℕ) : ℝ) := by nlinarith
  have hK_le : C.K ≤ sc * E := Nat.cast_le.mp hK_le_R
  omega

private theorem mCycle_rat_gap_of_small_card_gen {M m r E L_lo M_num M_den : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r) (hE : 1 ≤ E) (hLlo : 1 ≤ L_lo) (hMd : 1 ≤ M_den)
    (C : MCycle m)
    (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i)
    (hcard : (Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)).card < r)
    (hdom : ((r - 1) * (2 ^ E - 1) + M * L_lo) * M_den ≤ M_num * L_lo * (2 ^ E - 1)) :
    (M_den : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ (M_num : ℝ) := by
  set S := Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)
  set T := Finset.univ.filter (fun i : Fin m => ¬ (C.x i + 1 < 2 ^ E))
  have hgap := mCycle_log_gap_lt_sum_inv C
  have hsplit : ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ) =
      (∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ)) + (∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => C.x i + 1 < 2 ^ E)
      (fun i => (1 : ℝ) / (C.x i : ℝ))).symm
  have h2E_pos : 1 ≤ 2 ^ E - 1 := by
    have : 2 ≤ 2 ^ E := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE
    omega
  have hS_bnd : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) := by
    have h1 : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ∑ _i ∈ S, (1 : ℝ) / (L_lo : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hLlo) (Nat.cast_le.mpr (hx_lo i))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
    have hcard_le : (S.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ r - 1)
    exact le_trans h1 (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))
  have hT_bnd : ∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ) ≤ (M : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) := by
    have h1 : ∑ i ∈ T, (1 : ℝ) / (C.x i : ℝ) ≤ ∑ _i ∈ T, (1 : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum; intro i hi
      have hge : 2 ^ E ≤ C.x i + 1 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hge' : 2 ^ E - 1 ≤ C.x i := by omega
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr h2E_pos) (Nat.cast_le.mpr hge')
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
    have hT_le : T.card ≤ M := by
      calc T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
      _ ≤ M := hmM
    have hT_R : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hT_le
    exact le_trans h1 (div_le_div_of_nonneg_right hT_R (Nat.cast_nonneg _))
  have hrat_sum : ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) + (M : ℝ) / ((2 ^ E - 1 : ℕ) : ℝ) ≤
      (M_num : ℝ) / (M_den : ℝ) := by
    have hL_pos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
    have h2_pos : (0 : ℝ) < ((2 ^ E - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h2E_pos
    have hM_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
    rw [div_add_div _ _ (ne_of_gt hL_pos) (ne_of_gt h2_pos),
      div_le_div_iff₀ (mul_pos hL_pos h2_pos) hM_pos]
    have hdom_R : ((((r - 1) * (2 ^ E - 1) + M * L_lo) * M_den : ℕ) : ℝ) ≤
        ((M_num * L_lo * (2 ^ E - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdom
    have hrew_l : ((((r - 1) * (2 ^ E - 1) + M * L_lo) * M_den : ℕ) : ℝ) =
        (((r - 1 : ℕ) : ℝ) * ((2 ^ E - 1 : ℕ) : ℝ) + (L_lo : ℝ) * (M : ℝ)) * (M_den : ℝ) := by
      push_cast; ring
    have hrew_r : ((M_num * L_lo * (2 ^ E - 1) : ℕ) : ℝ) =
        (M_num : ℝ) * ((L_lo : ℝ) * ((2 ^ E - 1 : ℕ) : ℝ)) := by
      push_cast; ring
    linarith
  have hΛ_le : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    linarith [hgap, hsplit, hS_bnd, hT_bnd, hrat_sum]
  have hM_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
  have hmul := mul_le_mul_of_nonneg_left hΛ_le (le_of_lt hM_pos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul

private theorem real_farey_push_full {p₀ q₀ p₁ q₁ c M_num M_den k₀ k S : ℕ}
    (hq₀ : 0 < q₀) (hp₁ : 0 < p₁) (hk₀ : 0 < k₀) (hMd : 0 < M_den)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow_nat : p₀ * log2NumHi ≤ q₀ * log3NumLo)
    (hgap_nat : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hcert_nat : q₁ * M_num * 10 ^ 50 ≤ k₀ * M_den * c)
    (hk_ge : k₀ ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hΛ : (M_den : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ (M_num : ℝ)) :
    q₁ + q₀ ≤ k ∧ p₁ + p₀ ≤ S ∧ (q₁ + q₀) + (p₁ + p₀) ≤ k + S := by
  have hlow := mul_log2_lt_mul_log3_of_nat hq₀ hlow_nat
  have hgap := mul_log2_sub_mul_log3_gt_of_nat hp₁ hgap_nat
  have hk_pos : 0 < k := by omega
  have hMd_pos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
  have hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    have h1 : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤
        (q₁ : ℝ) * ((M_num : ℝ) / (M_den : ℝ)) := by
      have hdiv : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
        rw [le_div_iff₀ hMd_pos]; linarith
      exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg q₁)
    have h2 : (q₁ : ℝ) * ((M_num : ℝ) / (M_den : ℝ)) ≤ (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) := by
      have hcertR : (q₁ : ℝ) * (M_num : ℝ) * (10 : ℝ) ^ 50 ≤ (k₀ : ℝ) * (M_den : ℝ) * (c : ℝ) := by
        have hcast : ((q₁ * M_num * 10 ^ 50 : ℕ) : ℝ) ≤ ((k₀ * M_den * c : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcert_nat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hk0R : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      have hkc : (k₀ : ℝ) * (M_den : ℝ) * (c : ℝ) ≤ (k : ℝ) * (M_den : ℝ) * (c : ℝ) := by
        have hMc : 0 ≤ (M_den : ℝ) * (c : ℝ) := by positivity
        nlinarith
      have h3 : (q₁ : ℝ) * (M_num : ℝ) * (10 : ℝ) ^ 50 ≤ (k : ℝ) * (M_den : ℝ) * (c : ℝ) :=
        le_trans hcertR hkc
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hMd_pos (by positivity)]
      linarith
    have h3 : (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50) <
        (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr hk_pos)
    linarith
  rcases real_farey_sandwich_step hunimod hlow hk_pos hpos hbound with ⟨_, hk', hS'⟩
  exact ⟨hk', hS', by omega⟩

private theorem mCycle_min_ge_1179649 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) :
    1179649 ≤ C.x i := by
  have h1 := mCycle_min_ge_917505 C hnt i
  by_contra hlt; push Not at hlt
  set D := C.rotate i
  have hper : SyracusePeriodic (C.x i) := by
    refine ⟨D.K, D.K_pos, ?_⟩
    have hcyc := D.syracuseIter_K
    rwa [C.rotate_x_zero i] at hcyc
  have heq1 := syracuse_no_nontrivial_cycle_le_1179648 (C.x_odd i) (by omega) hper
  omega

private theorem mCycle_K_ge_3631 {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : 3631 ≤ C.K :=
  (nontrivial_cycle_length_ge_3631 hnt (C.x_odd ⟨0, C.hm⟩) C.K_pos C.syracuseIter_K).2.1

/-- **Unconditional Deep `m`-Cycle Length Breakthrough for `m ≤ 20` (`K ≥ 190,537`, `S ≥ 301,994`, `L ≥ 492,531`)**:
every nontrivial Collatz `m`-cycle with `m ≤ 20` (in particular, every `19`-cycle and `20`-cycle,
as `m ≤ 18` is already eliminated) must have odd-step count **`C.K ≥ 190,537`**, total halvings
**`C.S ≥ 301,994`**, and standard Collatz length **`C.K + C.S ≥ 492,531`**! -/
theorem mCycle_le_20_K_ge_190537 {m : ℕ} (hm20 : m ≤ 20) (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) :
    190537 ≤ C.K ∧ 301994 ≤ C.S ∧ 492531 ≤ C.K + C.S := by
  have hK3631 : 3631 ≤ C.K := mCycle_K_ge_3631 C hnt
  have hmin : ∀ i : Fin m, 1179649 ≤ C.x i := mCycle_min_ge_1179649 C hnt
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt (mCycle_pow_lt C)
  -- Step 1 (`3,631 → 15,601`): `r = 12, sc = 118, E = 30`.
  have hK15601 : 15601 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 20) (r := 12) (sc := 118) (E := 30) hm20 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 20) (M_num := 94) (M_den := 10000000)
      hm20 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 1054) (q₀ := 665) (p₁ := 23673) (q₁ := 14936)
      (c := 3866659322500688515560451666207656293032222529)
      (M_num := 94) (M_den := 10000000) (k₀ := 3631)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK3631 hpos hrat).1
  -- Step 2 (`15,601 → 47,468`): `r = 8, sc = 687, E = 22`.
  have hK47468 : 47468 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 20) (r := 8) (sc := 687) (E := 22) hm20 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 20) (M_num := 108) (M_den := 10000000)
      hm20 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
      (c := 1080000000000000000000000000000000000000000000)
      (M_num := 108) (M_den := 10000000) (k₀ := 15601)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK15601 hpos hrat).1
  -- Step 3 (`47,468 → 79,335`): `r = 6, sc = 1714, E = 27`.
  have hK79335 : 79335 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 20) (r := 6) (sc := 1714) (E := 27) hm20 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 20) (M_num := 44) (M_den := 10000000)
      hm20 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 50508) (q₀ := 31867) (p₁ := 75235) (q₁ := 47468)
      (c := 440000000000000000000000000000000000000000000)
      (M_num := 44) (M_den := 10000000) (k₀ := 47468)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK47468 hpos hrat).1
  -- Step 4 (`79,335 → 190,537`, `S ≥ 301,994`, `L ≥ 492,531`): `r = 5, sc = 2714, E = 29`.
  have hcard := mCycle_small_card_lt_gen (M := 20) (r := 5) (sc := 2714) (E := 29) hm20 (by omega)
    (by norm_num) C (by omega)
  have hrat := mCycle_rat_gap_of_small_card_gen (M := 20) (M_num := 35) (M_den := 10000000)
    hm20 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
  exact real_farey_push_full
    (p₀ := 176251) (q₀ := 111202) (p₁ := 125743) (q₁ := 79335)
    (c := 350000000000000000000000000000000000000000000)
    (M_num := 35) (M_den := 10000000) (k₀ := 79335)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hK79335 hpos hrat

/-- **Unconditional Deep `m`-Cycle Length Breakthrough for `m ≤ 27` (`K ≥ 79,335`, `S ≥ 125,743`, `L ≥ 205,078`)**:
every nontrivial Collatz `m`-cycle with `m ≤ 27` satisfies `79,335 ≤ C.K`, `125,743 ≤ C.S`,
and `205,078 ≤ C.K + C.S`. -/
theorem mCycle_le_27_K_ge_79335 {m : ℕ} (hm27 : m ≤ 27) (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) :
    79335 ≤ C.K ∧ 125743 ≤ C.S ∧ 205078 ≤ C.K + C.S := by
  have hK3631 : 3631 ≤ C.K := mCycle_K_ge_3631 C hnt
  have hmin : ∀ i : Fin m, 1179649 ≤ C.x i := mCycle_min_ge_1179649 C hnt
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt (mCycle_pow_lt C)
  have hK14936 : 14936 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 27) (r := 19) (sc := 125) (E := 29) hm27 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 27) (M_num := 154) (M_den := 10000000)
      hm27 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 1054) (q₀ := 665) (p₁ := 22619) (q₁ := 14271)
      (c := 6052696226934728724869182043514183420545304324)
      (M_num := 154) (M_den := 10000000) (k₀ := 3631)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK3631 hpos hrat).1
  have hK47468 : 47468 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 27) (r := 16) (sc := 443) (E := 33) hm27 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 27) (M_num := 128) (M_den := 10000000)
      hm27 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
      (c := 1336989823245848955543652919121585431173004821)
      (M_num := 128) (M_den := 10000000) (k₀ := 14936)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK14936 hpos hrat).1
  have hcard := mCycle_small_card_lt_gen (M := 27) (r := 13) (sc := 1721) (E := 27) hm27 (by omega)
    (by norm_num) C (by omega)
  have hrat := mCycle_rat_gap_of_small_card_gen (M := 27) (M_num := 104) (M_den := 10000000)
    hm27 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
  exact real_farey_push_full
    (p₀ := 50508) (q₀ := 31867) (p₁ := 75235) (q₁ := 47468)
    (c := 1040000000000000000000000000000000000000000000)
    (M_num := 104) (M_den := 10000000) (k₀ := 47468)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hK47468 hpos hrat

/-- **Unconditional Deep `m`-Cycle Length Breakthrough for `m ≤ 31` (`K ≥ 47,468`, `S ≥ 75,235`, `L ≥ 122,703`)**:
every nontrivial Collatz `m`-cycle with `m ≤ 31` satisfies `47,468 ≤ C.K`, `75,235 ≤ C.S`,
and `122,703 ≤ C.K + C.S`. -/
theorem mCycle_le_31_K_ge_47468 {m : ℕ} (hm31 : m ≤ 31) (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) :
    47468 ≤ C.K ∧ 75235 ≤ C.S ∧ 122703 ≤ C.K + C.S := by
  have hK3631 : 3631 ≤ C.K := mCycle_K_ge_3631 C hnt
  have hmin : ∀ i : Fin m, 1179649 ≤ C.x i := mCycle_min_ge_1179649 C hnt
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt (mCycle_pow_lt C)
  have hK14936 : 14936 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 31) (r := 23) (sc := 129) (E := 28) hm31 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 31) (M_num := 188) (M_den := 10000000)
      hm31 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 1054) (q₀ := 665) (p₁ := 22619) (q₁ := 14271)
      (c := 7389005783530707793996144312861470669237124760)
      (M_num := 188) (M_den := 10000000) (k₀ := 3631)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK3631 hpos hrat).1
  have hcard := mCycle_small_card_lt_gen (M := 31) (r := 20) (sc := 447) (E := 33) hm31 (by omega)
    (by norm_num) C (by omega)
  have hrat := mCycle_rat_gap_of_small_card_gen (M := 31) (M_num := 162) (M_den := 10000000)
    hm31 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
  exact real_farey_push_full
    (p₀ := 50508) (q₀ := 31867) (p₁ := 24727) (q₁ := 15601)
    (c := 1692127745045527584359935725763256561328334227)
    (M_num := 162) (M_den := 10000000) (k₀ := 14936)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hK14936 hpos hrat

/-- **Unconditional Deep `m`-Cycle Length Breakthrough for `m ≤ 50` (`K ≥ 15,601`, `S ≥ 24,727`, `L ≥ 40,328`)**:
every nontrivial Collatz `m`-cycle with `m ≤ 50` satisfies `15,601 ≤ C.K`, `24,727 ≤ C.S`,
and `40,328 ≤ C.K + C.S`. -/
theorem mCycle_le_50_K_ge_15601 {m : ℕ} (hm50 : m ≤ 50) (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) :
    15601 ≤ C.K ∧ 24727 ≤ C.S ∧ 40328 ≤ C.K + C.S := by
  have hK3631 : 3631 ≤ C.K := mCycle_K_ge_3631 C hnt
  have hmin : ∀ i : Fin m, 1179649 ≤ C.x i := mCycle_min_ge_1179649 C hnt
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt (mCycle_pow_lt C)
  have hK14271 : 14271 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 50) (r := 42) (sc := 148) (E := 24) hm50 (by omega)
      (by norm_num) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 50) (M_num := 378) (M_den := 10000000)
      hm50 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
    exact (real_farey_push_full
      (p₀ := 1054) (q₀ := 665) (p₁ := 21565) (q₁ := 13606)
      (c := 14164329385844120077113742770586615257504819609)
      (M_num := 378) (M_den := 10000000) (k₀ := 3631)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hK3631 hpos hrat).1
  have hcard := mCycle_small_card_lt_gen (M := 50) (r := 39) (sc := 466) (E := 30) hm50 (by omega)
    (by norm_num) C (by omega)
  have hrat := mCycle_rat_gap_of_small_card_gen (M := 50) (M_num := 323) (M_den := 10000000)
    hm50 (by omega) (by omega) (by omega) (by omega) C hmin hcard (by decide)
  exact real_farey_push_full
    (p₀ := 1054) (q₀ := 665) (p₁ := 23673) (q₁ := 14936)
    (c := 3380511526872678859225001751804358489243921239)
    (M_num := 323) (M_den := 10000000) (k₀ := 14271)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hK14271 hpos hrat

end DeepMCycleLengthBreakthroughs

/-!
## 4. Exact Conditional Historical & World-Record Eliahou Milestones (`2^40`, `2^50`, `2^60`, `2^68`, `2^71`)
-/

section ConditionalWorldRecordMilestones

/-- **Eliahou (1993) Milestone (`N₀ = 2^40`)**:
conditional on `∀ x, 0 < x → x < 2^40 → ReachesOne x`, every nontrivial Syracuse cycle satisfies
`k ≥ 10,781,274`, `S ≥ 17,087,915`, and `L ≥ 27,869,189` (Eliahou's classic 1993 theorem!). -/
theorem eliahou_1993_milestone_2_pow_40
    (hver : ∀ x, 0 < x → x < 2 ^ 40 → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 190537 + b * 10590737 ∧ syracuseExpSum k n = a * 301994 + b * 16785921) ∧
      10781274 ≤ k ∧
      17087915 ≤ syracuseExpSum k n ∧
      27869189 ≤ syracuseCollatzSteps k n ∧
      10781274 ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      17087915 ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k :=
  eliahou_unimodular_of_nat_certs
    (p_L := 16785921) (q_L := 10590737) (p_U := 301994) (q_U := 190537) (N₀ := 2 ^ 40)
    (c := 5776413066390280922253926595052083333333334)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hver hn hodd hk hcyc

/-- **Simons–de Weger (2005) Milestone (`N₀ = 2^50`)**:
conditional on `∀ x, 0 < x → x < 2^50 → ReachesOne x`, every nontrivial Syracuse cycle satisfies
`k ≥ 64,497,107`, `S ≥ 102,225,496`, and `L ≥ 166,722,603`. -/
theorem simons_deWeger_milestone_2_pow_50
    (hver : ∀ x, 0 < x → x < 2 ^ 50 → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 10781274 + b * 53715833 ∧ syracuseExpSum k n = a * 17087915 + b * 85137581) ∧
      64497107 ≤ k ∧
      102225496 ≤ syracuseExpSum k n ∧
      166722603 ≤ syracuseCollatzSteps k n ∧
      64497107 ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      102225496 ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k :=
  eliahou_unimodular_of_nat_certs
    (p_L := 85137581) (q_L := 53715833) (p_U := 17087915) (q_U := 10781274) (N₀ := 2 ^ 50)
    (c := 319189830122468265471979975700378417968750)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hver hn hodd hk hcyc

/-- **Oliveira e Silva Milestone (`N₀ = 2^60`)**:
conditional on `∀ x, 0 < x → x < 2^60 → ReachesOne x`, every nontrivial Syracuse cycle satisfies
`k ≥ 397,573,379`, `S ≥ 630,138,897`, and **`L ≥ 1,027,712,276`** (over one billion steps!). -/
theorem oliveira_e_silva_milestone_2_pow_60
    (hver : ∀ x, 0 < x → x < 2 ^ 60 → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 171928773 + b * 225644606 ∧ syracuseExpSum k n = a * 272500658 + b * 357638239) ∧
      397573379 ≤ k ∧
      630138897 ≤ syracuseExpSum k n ∧
      1027712276 ≤ syracuseCollatzSteps k n ∧
      397573379 ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      630138897 ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k :=
  eliahou_unimodular_of_nat_certs
    (p_L := 357638239) (q_L := 225644606) (p_U := 272500658) (q_U := 171928773) (N₀ := 2 ^ 60)
    (c := 4970814645316457003332288877572864294053)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hver hn hodd hk hcyc

/-- **Barina (2020) / Hercher (2023) World-Record Milestone (`N₀ = 2^68`)**:
conditional on `∀ x, 0 < x → x < 2^68 → ReachesOne x`, every nontrivial Syracuse cycle satisfies:
- `k = a * 6,586,818,670 + b * 65,470,613,321` and `S = a * 10,439,860,591 + b * 103,768,467,013` (`a, b ≥ 1`),
- odd steps **`72,057,431,991 ≤ k`**,
- halvings **`114,208,327,604 ≤ syracuseExpSum k n`**,
- total standard Collatz length **`186,265,759,595 ≤ syracuseCollatzSteps k n`** (exact published record!). -/
theorem barina_hercher_world_record_2_pow_68
    (hver : ∀ x, 0 < x → x < 2 ^ 68 → ReachesOne x)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 6586818670 + b * 65470613321 ∧
        syracuseExpSum k n = a * 10439860591 + b * 103768467013) ∧
      72057431991 ≤ k ∧
      114208327604 ≤ syracuseExpSum k n ∧
      186265759595 ≤ syracuseCollatzSteps k n ∧
      72057431991 ≤ k / Nat.gcd (syracuseExpSum k n) k ∧
      114208327604 ≤ syracuseExpSum k n / Nat.gcd (syracuseExpSum k n) k :=
  eliahou_unimodular_of_nat_certs
    (p_L := 103768467013) (q_L := 65470613321) (p_U := 10439860591) (q_U := 6586818670)
    (N₀ := 2 ^ 68) (c := 743900324143966761488340940407700448608)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    hver hn hodd hk hcyc

/-- **Barina (2025) World-Record Standard Collatz Length Corollary (`N₀ = 2^71` ⇒ `L ≥ 186,265,759,595`)**:
conditional on `∀ x, 0 < x → x < 2^71 → ReachesOne x`, every nontrivial standard Collatz cycle
`collatzIter L n = n` (`n > 0`, `L > 0`, `n ≠ 1, 2, 4`) has length **`186,265,759,595 ≤ L`**! -/
theorem barina_2025_world_record_collatz_cycle_2_pow_71
    (hver : ∀ x, 0 < x → x < 2 ^ 71 → ReachesOne x)
    {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ L := by
  have hver68 : ∀ x, 0 < x → x < 2 ^ 68 → ReachesOne x :=
    fun x hx hlt => hver x hx (lt_trans hlt (by decide))
  rcases collatz_cycle_to_syracuse_cycle hn hL hcyc hnt with ⟨m, k, hm, hodd, hk, hscyc, hsteps⟩
  rw [← hsteps]
  exact (barina_hercher_world_record_2_pow_68 hver68 hm hodd hk hscyc).2.2.2.1

end ConditionalWorldRecordMilestones

/-!
## 5. Exact Modular, Prime-Divisor & Elementary Mod-8 Catalan Obstructions on Nontrivial Cycles
-/

section ModularAndCatalanObstructions

private theorem two_pow_mod_three_of_even {v : ℕ} (hv : Even v) : 2 ^ v % 3 = 1 := by
  rcases hv with ⟨t, rfl⟩
  rw [← two_mul, pow_mul]
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide

private theorem two_pow_mod_three_of_odd {v : ℕ} (hv : Odd v) : 2 ^ v % 3 = 2 := by
  rcases hv with ⟨t, rfl⟩
  rw [pow_succ, Nat.mul_mod, two_pow_mod_three_of_even ⟨t, by omega⟩]

/-- **Exact Residue-Parity Coupling (Even Valuation)**:
for EVERY natural number `n`, `syracuseStep n % 3 = 1 ↔ Even (syracuseVal n)`! -/
theorem syracuseStep_mod_three_eq_one_iff_even_val (n : ℕ) :
    syracuseStep n % 3 = 1 ↔ Even (syracuseVal n) := by
  have hmul := syracuseVal_mul_syracuseStep n
  have hmod : (2 ^ syracuseVal n * syracuseStep n) % 3 = 1 := by
    rw [hmul]; omega
  rw [Nat.mul_mod] at hmod
  constructor
  · intro h1
    by_contra hnot
    have hodd : Odd (syracuseVal n) := Nat.not_even_iff_odd.mp hnot
    rw [two_pow_mod_three_of_odd hodd, h1] at hmod
    omega
  · intro hev
    rw [two_pow_mod_three_of_even hev] at hmod
    have hlt : syracuseStep n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

/-- **Exact Residue-Parity Coupling (Odd Valuation)**:
for EVERY natural number `n`, `syracuseStep n % 3 = 2 ↔ Odd (syracuseVal n)`! -/
theorem syracuseStep_mod_three_eq_two_iff_odd_val (n : ℕ) :
    syracuseStep n % 3 = 2 ↔ Odd (syracuseVal n) := by
  have hmul := syracuseVal_mul_syracuseStep n
  have hmod : (2 ^ syracuseVal n * syracuseStep n) % 3 = 1 := by
    rw [hmul]; omega
  rw [Nat.mul_mod] at hmod
  constructor
  · intro h2
    by_contra hnot
    have hev : Even (syracuseVal n) := Nat.not_odd_iff_even.mp hnot
    rw [two_pow_mod_three_of_even hev, h2] at hmod
    omega
  · intro hodd
    rw [two_pow_mod_three_of_odd hodd] at hmod
    have hlt : syracuseStep n % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

/-- **Cycle-Wide Non-Divisibility by `3` & Valuation-Residue Coupling**:
on EVERY Syracuse cycle (`0 < k`, `syracuseIter k n₀ = n₀`), every cycle element `syracuseIter j n₀`
satisfies `¬ (3 ∣ syracuseIter j n₀)`, and every transition obeys the exact mod-3 parity coupling! -/
theorem syracuse_cycle_not_dvd_three_and_parity_coupling {n₀ k : ℕ}
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    ¬ (3 ∣ syracuseIter j n₀) ∧
    (syracuseIter (j + 1) n₀ % 3 = 1 ↔ Even (syracuseVal (syracuseIter j n₀))) ∧
    (syracuseIter (j + 1) n₀ % 3 = 2 ↔ Odd (syracuseVal (syracuseIter j n₀))) := by
  have hnot3 : ¬ (3 ∣ syracuseIter j n₀) := by
    have hprev : ∃ m : ℕ, syracuseStep m = syracuseIter j n₀ := by
      have hmod : syracuseIter (j + k) n₀ = syracuseIter j n₀ := by
        rw [syracuseIter_add, hcyc]
      refine ⟨syracuseIter (j + k - 1) n₀, ?_⟩
      have heq : j + k = (j + k - 1) + 1 := by omega
      rw [← syracuseIter_succ', ← heq, hmod]
    rcases hprev with ⟨m, hm⟩
    rw [← hm]
    rcases Nat.even_or_odd (syracuseVal m) with hev | hodd
    · have h1 := (syracuseStep_mod_three_eq_one_iff_even_val m).mpr hev
      omega
    · have h2 := (syracuseStep_mod_three_eq_two_iff_odd_val m).mpr hodd
      omega
  refine ⟨hnot3, ?_, ?_⟩
  · rw [syracuseIter_succ']; exact syracuseStep_mod_three_eq_one_iff_even_val _
  · rw [syracuseIter_succ']; exact syracuseStep_mod_three_eq_two_iff_odd_val _

/-- **Exact Coprimality `Nat.Coprime (2^S - 3^k) 6`**:
whenever `1 ≤ k` and `3 ^ k < 2 ^ S`, the cycle denominator `2^S - 3^k` is coprime to `6`. -/
theorem coprime_two_pow_sub_three_pow_six {k S : ℕ} (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ k) 6 := by
  have hS : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 3 ≤ 3 ^ k := by calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have h2dvd : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hnot2 : ¬ (2 ∣ (2 ^ S - 3 ^ k)) := by
    intro h2
    have hsum : 2 ∣ (2 ^ S - 3 ^ k) + 3 ^ k := by
      rw [Nat.sub_add_cancel (le_of_lt hpow)]; exact h2dvd
    have h2_3k : 2 ∣ 3 ^ k := (Nat.dvd_add_right h2).mp hsum
    have h2_3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2_3k
    omega
  have hnot3 : ¬ (3 ∣ (2 ^ S - 3 ^ k)) := by
    intro h3
    have h3_2S : 3 ∣ 2 ^ S := by
      have := Nat.dvd_add h3 h3dvd
      rwa [Nat.sub_add_cancel (le_of_lt hpow)] at this
    have h3_2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_2S
    omega
  have hc2 : Nat.Coprime (2 ^ S - 3 ^ k) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hc3 : Nat.Coprime (2 ^ S - 3 ^ k) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  exact hc2.mul_right hc3

/-- **Prime-Divisor Congruence Obstruction**:
every prime divisor `p ∣ (2^S - 3^k)` (`1 ≤ k`, `3^k < 2^S`) satisfies `5 ≤ p` and
`(2 : ZMod p) ^ S = (3 : ZMod p) ^ k`! -/
theorem prime_dvd_two_pow_sub_three_pow_ge_five_and_zmod {k S p : ℕ}
    (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) (hp : Nat.Prime p) (hdvd : p ∣ (2 ^ S - 3 ^ k)) :
    5 ≤ p ∧ (2 : ZMod p) ^ S = (3 : ZMod p) ^ k := by
  have hcop6 := coprime_two_pow_sub_three_pow_six hk hpow
  have hp_ge5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hne2 : p ≠ 2 := fun h => by
      subst h
      have h1 : 2 ∣ Nat.gcd (2 ^ S - 3 ^ k) 6 := Nat.dvd_gcd hdvd (by decide)
      rw [hcop6.gcd_eq_one] at h1; omega
    have hne3 : p ≠ 3 := fun h => by
      subst h
      have h1 : 3 ∣ Nat.gcd (2 ^ S - 3 ^ k) 6 := Nat.dvd_gcd hdvd (by decide)
      rw [hcop6.gcd_eq_one] at h1; omega
    have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have hzmod : (2 : ZMod p) ^ S = (3 : ZMod p) ^ k := by
    have h0 : ((2 ^ S - 3 ^ k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hadd : ((2 ^ S - 3 ^ k : ℕ) : ZMod p) + ((3 ^ k : ℕ) : ZMod p) = ((2 ^ S : ℕ) : ZMod p) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hpow)]
    rw [h0, zero_add] at hadd
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hadd.symm
  exact ⟨hp_ge5, hzmod⟩

private theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h1 | h3
    · right; rw [h1]
    · left; rw [h3]

/-- **Elementary Mod-8 Catalan Theorem (`2^S - 3^k = 1 ↔ S = 2 ∧ k = 1`)**:
the ONLY positive-exponent solution to `2^S - 3^k = 1` is the trivial Collatz cycle `(S, k) = (2, 1)`! -/
theorem two_pow_sub_three_pow_eq_one_iff {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    2 ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1 := by
  constructor
  · intro heq
    have hpow : 3 ^ k < 2 ^ S := by
      by_contra hle; push Not at hle
      have := Nat.sub_eq_zero_of_le hle
      omega
    have hadd : 2 ^ S = 3 ^ k + 1 := by omega
    by_cases hS1 : S = 1
    · subst hS1
      have h3 : 3 ≤ 3 ^ k := by calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    · by_cases hS2 : S = 2
      · subst hS2
        have hk1 : k = 1 := by
          by_contra hne
          have hk2 : 2 ≤ k := by omega
          have h9 : 9 ≤ 3 ^ k := by calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk2
          omega
        exact ⟨rfl, hk1⟩
      · exfalso
        have hS3 : 3 ≤ S := by omega
        have h8 : 8 ∣ 2 ^ S := by
          have : 2 ^ 3 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS3
          simpa using this
        have hmod8 : 2 ^ S % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
        rw [hadd] at hmod8
        rcases three_pow_mod_eight k with h1 | h3 <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Nontrivial Cycle Denominator Obstruction (`2^S - 3^k ≥ 5` and `≡ 1, 5 (mod 6)`)**:
for EVERY nontrivial Syracuse cycle `(n₀, k)`, the denominator `D = 2^S - 3^k` is coprime to `6`,
satisfies `5 ≤ D`, and `D % 6 = 1 ∨ D % 6 = 5`! -/
theorem nontrivial_cycle_denom_ge_five_and_mod_six {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    5 ≤ 2 ^ syracuseExpSum k n₀ - 3 ^ k ∧
    ((2 ^ syracuseExpSum k n₀ - 3 ^ k) % 6 = 1 ∨ (2 ^ syracuseExpSum k n₀ - 3 ^ k) % 6 = 5) ∧
    Nat.Coprime (2 ^ syracuseExpSum k n₀ - 3 ^ k) 6 := by
  set S := syracuseExpSum k n₀
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hcop6 := coprime_two_pow_sub_three_pow_six hk hpow
  have hmod6 : (2 ^ S - 3 ^ k) % 6 = 1 ∨ (2 ^ S - 3 ^ k) % 6 = 5 := by
    have hlt : (2 ^ S - 3 ^ k) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hnot2 : (2 ^ S - 3 ^ k) % 2 ≠ 0 := by
      intro h0
      have h2 : 2 ∣ Nat.gcd (2 ^ S - 3 ^ k) 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
      rw [hcop6.gcd_eq_one] at h2; omega
    have hnot3 : (2 ^ S - 3 ^ k) % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ Nat.gcd (2 ^ S - 3 ^ k) 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide)
      rw [hcop6.gcd_eq_one] at h3; omega
    omega
  have hne1 : 2 ^ S - 3 ^ k ≠ 1 := by
    intro h1
    have hS1 : 1 ≤ S := by
      by_contra h0
      have hS0 : S = 0 := by omega
      rw [hS0, pow_zero] at hpow
      have : 3 ≤ 3 ^ k := by calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hk1 := ((two_pow_sub_three_pow_eq_one_iff hk hS1).mp h1).2
    have hge3631 := (nontrivial_cycle_length_ge_3631 hn hodd hk hcyc).2.1
    omega
  exact ⟨by omega, hmod6, hcop6⟩

end ModularAndCatalanObstructions

end

end
