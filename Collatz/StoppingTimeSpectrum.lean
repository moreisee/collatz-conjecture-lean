module

public import Collatz.StoppingTimePowerSaving
public import Collatz.Terras
public import Collatz.LogDensity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Beatty-Sequence Spectrum Dichotomy of Real Collatz Stopping Times,
# Irrational-Slope Ballot Counts (OEIS A076227), and Exact Shannon-Entropy Decay Rate

This standalone module formalizes the complete spectral structure of compressed Collatz stopping
times `σ(n)` and Terras coefficient stopping times `σ_c(n)` across three sections:

1. **§1 Exact Beatty-Sequence Support of Coefficient Stopping Times (`beatty32`, `isBeatty32`)**:
   - Defines the Beatty sequence `beatty32 o = Nat.log 2 (3 ^ o) + 1 = ⌊o · log₂ 3⌋ + 1`
     (`1, 2, 4, 5, 7, 8, 10, 12, 13, 15, ...`) and predicate `isBeatty32 k ↔ ∃ o, k = beatty32 o`.
   - Proves that every minimal Terras stopping class `r ∈ terrasStopClasses k` ends on an even
     compressed step (`compOddCount k r.1 = compOddCount (k - 1) r.1`), forcing `isBeatty32 k`.
   - Proves the exact irrational-slope ballot characterization `mem_terrasStopClasses_beatty32_iff`,
     vanishing off `Beatty32` (`terrasStopClasses_eq_empty_of_not_isBeatty32`,
     `terrasDensity_eq_zero_of_not_isBeatty32`), strict positivity on `Beatty32` via the maximal
     ballot witness `1^o 0^{k-o}` (`one_le_card_terrasStopClasses_beatty32`,
     `terrasDensity_pos_of_isBeatty32`), and the exact equivalence
     `terrasDensity_pos_iff_isBeatty32 : 0 < terrasDensity k ↔ isBeatty32 k`.

2. **§2 Complete Binary Dichotomy for REAL Collatz Stopping Times `σ(n)`**:
   - **Allowed levels (`isBeatty32 k`)**: `{n ≥ 2 | HasFiniteStoppingTime n ∧ stoppingTime n = k}`
     has strictly positive exact natural density `terrasDensity k > 0` with `O_k(1 / X)` rate
     (via `StoppingTimePowerSaving.real_stoppingTime_density_error_le`).
   - **Forbidden levels (`¬ isBeatty32 k`)**: `{n ≥ 2 | HasFiniteStoppingTime n ∧ stoppingTime n = k}`
     is `Set.Finite` for every non-Beatty `k ≥ 1` (every element satisfies `n < max 2 ((8 * k) ^ 15)`),
     and for ALL `1 ≤ k ≤ 1538` with `¬ isBeatty32 k` (all `567` forbidden levels `3, 6, 9, 11, ...`),
     the real stopping-time fiber is **strictly empty** (via `stoppingTime_eq_of_coeffStoppingTime_le_1538`).
   - **Exact Density of Allowed vs Forbidden Levels**: exact counting formula
     `#{k ∈ Icc 1 K | isBeatty32 k} = Nat.log 3 (2 ^ K) + 1` (`971` allowed, `567` forbidden in
     `[1, 1538]`), proving asymptotic densities `Real.log 2 / Real.log 3` and
     `1 - Real.log 2 / Real.log 3`.

3. **§3 Exact Pure-Kernel `rfl` Irrational-Slope Ballot Counts (OEIS A076227), Raney's Cycle Lemma,
   and Exact Shannon-Entropy Decay Rate**:
   - Defines the `O(L · o)` dynamic-programming lattice-path counter `ballotDP L o` and proves
     `(terrasStopClasses (beatty32 o)).card = ballotDP (Nat.log 2 (3 ^ o)) o`.
   - Certifies OEIS A076227 for `o = 0..16` (`k = 1..26`, up to `108,950` classes at `k = 26`)
     via pure kernel `rfl` on `ballotDP`.
   - Proves Raney's exact cyclic-shift ballot bound: for every `o ≥ 1` with `L = Nat.log 2 (3 ^ o)`,
     `Nat.choose L o ≤ L * (terrasStopClasses (beatty32 o)).card` and
     `(terrasStopClasses (beatty32 o)).card ≤ Nat.choose L o`, together with the sharp uniform
     upper bound `terrasDensity k ≤ rhoHalf ^ k`.
   - Combines Raney's Lemma with an elementary zero-Stirling binomial-entropy sandwich to prove
     the **exact logarithmic decay limit**:
     `Real.log (terrasDensity (beatty32 o)) / (beatty32 o : ℝ) → -Real.log 2 + binEntropy (Real.log 2 / Real.log 3)`.
-/

@[expose] public section

/-! ## Section 1: The Beatty Sequence `B(o) = ⌊o · log₂ 3⌋ + 1` and Terras Support -/

/-- The `o`-th Beatty stopping-time level `B(o) = Nat.log 2 (3 ^ o) + 1 = ⌊o · log₂ 3⌋ + 1`
(`1, 2, 4, 5, 7, 8, 10, 12, 13, 15, ...`). -/
def beatty32 (o : ℕ) : ℕ :=
  Nat.log 2 (3 ^ o) + 1

/-- Predicate characterizing the Beatty stopping-time spectrum: `k = Nat.log 2 (3 ^ o) + 1`
for some odd-step count `o : ℕ`. -/
def isBeatty32 (k : ℕ) : Prop :=
  ∃ o : ℕ, k = beatty32 o

@[simp]
theorem beatty32_zero : beatty32 0 = 1 := by
  unfold beatty32
  norm_num

@[simp]
theorem beatty32_one : beatty32 1 = 2 := by
  unfold beatty32
  have : Nat.log 2 3 = 1 := by
    rw [Nat.log_eq_iff (by norm_num)]
    norm_num
  simp [this]

theorem beatty32_pos (o : ℕ) : 1 ≤ beatty32 o := by
  unfold beatty32
  omega

theorem two_pow_pred_le_three_pow (o : ℕ) : 2 ^ (beatty32 o - 1) ≤ 3 ^ o := by
  unfold beatty32
  simp only [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by positivity)

theorem three_pow_lt_two_pow_beatty32 (o : ℕ) : 3 ^ o < 2 ^ beatty32 o := by
  unfold beatty32
  exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ o)

theorem beatty32_eq_iff {k o : ℕ} :
    k = beatty32 o ↔ 1 ≤ k ∧ 2 ^ (k - 1) ≤ 3 ^ o ∧ 3 ^ o < 2 ^ k := by
  unfold beatty32
  constructor
  · rintro rfl
    refine ⟨by omega, ?_, Nat.lt_pow_succ_log_self (by norm_num) (3 ^ o)⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by positivity)
  · rintro ⟨hk1, hle, hlt⟩
    have hlog : Nat.log 2 (3 ^ o) = k - 1 := by
      rw [Nat.log_eq_iff (by norm_num)]
      have hsucc : k - 1 + 1 = k := by omega
      rw [hsucc]
      exact ⟨hle, hlt⟩
    omega

theorem beatty32_strictMono : StrictMono beatty32 := by
  refine strictMono_nat_of_lt_succ fun o => ?_
  unfold beatty32
  have h1 : 2 ^ (Nat.log 2 (3 ^ o) + 1) ≤ 3 ^ (o + 1) := by
    have hle : 2 ^ Nat.log 2 (3 ^ o) ≤ 3 ^ o := Nat.pow_log_le_self 2 (by positivity)
    calc
      2 ^ (Nat.log 2 (3 ^ o) + 1) = 2 * 2 ^ Nat.log 2 (3 ^ o) := by rw [pow_succ']
      _ ≤ 2 * 3 ^ o := Nat.mul_le_mul_left 2 hle
      _ ≤ 3 * 3 ^ o := by omega
      _ = 3 ^ (o + 1) := by rw [pow_succ']
  have hlog : Nat.log 2 (3 ^ o) + 1 ≤ Nat.log 2 (3 ^ (o + 1)) :=
    Nat.le_log_of_pow_le (by norm_num) h1
  omega

theorem beatty32_injective : Function.Injective beatty32 :=
  beatty32_strictMono.injective

theorem o_le_natLog_two_three_pow (o : ℕ) : o ≤ Nat.log 2 (3 ^ o) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  exact Nat.pow_le_pow_left (by norm_num) o

theorem o_lt_beatty32 (o : ℕ) : o < beatty32 o := by
  have := o_le_natLog_two_three_pow o
  unfold beatty32
  omega

/-- For `o ≥ 1`, `2 ^ L ≠ 3 ^ o`, hence `2 ^ (beatty32 o - 1) < 3 ^ o`. -/
theorem two_pow_pred_lt_three_pow {o : ℕ} (ho : 1 ≤ o) : 2 ^ (beatty32 o - 1) < 3 ^ o := by
  have hle := two_pow_pred_le_three_pow o
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h3dvd : 3 ∣ 3 ^ o := dvd_pow_self 3 (by omega)
  rw [← heq] at h3dvd
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
  omega

/-- Auxiliary right-step identity for `compOddCount`. -/
private theorem compOddCount_succ_right_spec (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + if compIter k n % 2 = 0 then 0 else 1 := by
  induction k generalizing n with
  | zero =>
    simp [compOddCount, compIter_zero]
    rfl
  | succ k ih =>
    conv_lhs => rw [compOddCount]
    conv_rhs => rw [compOddCount]
    rw [ih (compStep n), compIter_succ]
    omega

/-- Every element of `terrasStopClasses k` ends on an even compressed step:
`compOddCount k r.1 = compOddCount (k - 1) r.1`. -/
theorem even_last_step_of_mem_terrasStopClasses {k : ℕ} {r : Fin (2 ^ k)}
    (hr : r ∈ terrasStopClasses k) :
    compOddCount k r.1 = compOddCount (k - 1) r.1 := by
  simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨hk1, hlt, hmin⟩
  have hstep := compOddCount_succ_right_spec (k - 1) r.1
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hstep
  by_cases hev : compIter (k - 1) r.1 % 2 = 0
  · simp only [hev, ↓reduceIte, add_zero] at hstep
    exact hstep
  · exfalso
    simp only [hev, ↓reduceIte] at hstep
    rw [hstep, pow_succ] at hlt
    by_cases hk2 : 2 ≤ k
    · have hprev := hmin (k - 1) (by omega) (by omega)
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← hk_eq, pow_succ']
      omega
    · have hk1_eq : k = 1 := by omega
      subst hk1_eq
      simp [compOddCount] at hlt

/-- Every element of `terrasStopClasses k` forces `k = beatty32 (compOddCount k r.1)`. -/
theorem eq_beatty32_of_mem_terrasStopClasses {k : ℕ} {r : Fin (2 ^ k)}
    (hr : r ∈ terrasStopClasses k) :
    k = beatty32 (compOddCount k r.1) := by
  have hev := even_last_step_of_mem_terrasStopClasses hr
  simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨hk1, hlt, hmin⟩
  rw [beatty32_eq_iff]
  refine ⟨hk1, ?_, hlt⟩
  rw [hev]
  by_cases hk2 : 2 ≤ k
  · exact hmin (k - 1) (by omega) (by omega)
  · have hk1_eq : k = 1 := by omega
    subst hk1_eq
    simp [compOddCount]

/-- Every element of `terrasStopClasses k` witnesses `isBeatty32 k`. -/
theorem isBeatty32_of_mem_terrasStopClasses {k : ℕ} {r : Fin (2 ^ k)}
    (hr : r ∈ terrasStopClasses k) : isBeatty32 k :=
  ⟨compOddCount k r.1, eq_beatty32_of_mem_terrasStopClasses hr⟩

/-- Exact irrational-slope ballot characterization of `terrasStopClasses (beatty32 o)`:
`r ∈ terrasStopClasses (beatty32 o)` iff its parity vector has total weight `o` and every
strict prefix `1 ≤ j < beatty32 o` satisfies `2 ^ j ≤ 3 ^ compOddCount j r.1`. -/
theorem mem_terrasStopClasses_beatty32_iff (o : ℕ) (r : Fin (2 ^ beatty32 o)) :
    r ∈ terrasStopClasses (beatty32 o) ↔
      compOddCount (beatty32 o) r.1 = o ∧
      ∀ j, 1 ≤ j → j < beatty32 o → 2 ^ j ≤ 3 ^ compOddCount j r.1 := by
  constructor
  · intro hr
    have heq := eq_beatty32_of_mem_terrasStopClasses hr
    have ho : compOddCount (beatty32 o) r.1 = o := beatty32_injective heq.symm
    simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨ho, hr.2.2⟩
  · rintro ⟨ho, hpre⟩
    simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨beatty32_pos o, ?_, hpre⟩
    rw [ho]
    exact three_pow_lt_two_pow_beatty32 o

/-- Off the Beatty spectrum, `terrasStopClasses k` is empty. -/
theorem terrasStopClasses_eq_empty_of_not_isBeatty32 {k : ℕ} (hk : ¬ isBeatty32 k) :
    terrasStopClasses k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  exact hk (isBeatty32_of_mem_terrasStopClasses hr)

/-- Off the Beatty spectrum, `terrasDensity k = 0`. -/
theorem terrasDensity_eq_zero_of_not_isBeatty32 {k : ℕ} (hk : ¬ isBeatty32 k) :
    terrasDensity k = 0 := by
  unfold terrasDensity
  rw [terrasStopClasses_eq_empty_of_not_isBeatty32 hk]
  simp

/-- Prefix odd-count of `r` agrees with the Hamming weight of the first `j` bits of
`compParityVec k r`. -/
private theorem compOddCount_eq_prefix_card {j k n : ℕ} (hjk : j ≤ k) :
    compOddCount j n =
      ((Finset.univ : Finset (Fin k)).filter
        (fun i => i.1 < j ∧ compParityVec k n i = true)).card := by
  rw [compOddCount_eq_card_true j n]
  refine Finset.card_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hjk⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.2, by simpa [compParityVec] using hi⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, hi.1⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [compParityVec] using hi.2

/-- Every Beatty level `k = beatty32 o` has at least one stopping class, witnessed by the
maximal ballot vector `1^o 0^{k - o}` via Terras's parity-vector bijection. -/
theorem one_le_card_terrasStopClasses_beatty32 (o : ℕ) :
    1 ≤ (terrasStopClasses (beatty32 o)).card := by
  set k := beatty32 o
  let v : Fin k → Bool := fun i => decide (i.1 < o)
  obtain ⟨r, hr⟩ := (compParityVec_bijective k).2 v
  dsimp only at hr
  have hcard_pref : ∀ j ≤ k, compOddCount j r.1 = min j o := by
    intro j hjk
    rw [compOddCount_eq_prefix_card hjk, hr]
    have hset : (Finset.univ : Finset (Fin k)).filter (fun i => i.1 < j ∧ v i = true) =
        (Finset.univ : Finset (Fin k)).filter (fun i => i.1 < min j o) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, decide_eq_true_eq, lt_min_iff]
    rw [hset]
    have hmin_le : min j o ≤ k := le_trans (min_le_left j o) hjk
    calc
      ((Finset.univ : Finset (Fin k)).filter (fun i => i.1 < min j o)).card
          = (Finset.range (min j o)).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr hi
            · intro i₁ _ i₂ _ h
              exact Fin.ext h
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, lt_of_lt_of_le hm hmin_le⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm, rfl⟩
      _ = min j o := Finset.card_range _
  have hmem : r ∈ terrasStopClasses k := by
    rw [mem_terrasStopClasses_beatty32_iff]
    refine ⟨?_, ?_⟩
    · rw [hcard_pref k le_rfl]
      exact min_eq_right (le_of_lt (o_lt_beatty32 o))
    · intro j hj1 hjk
      rw [hcard_pref j (le_of_lt hjk)]
      by_cases hjo : j ≤ o
      · rw [min_eq_left hjo]
        exact Nat.pow_le_pow_left (by norm_num) j
      · rw [min_eq_right (by omega)]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ k - 1))
          (two_pow_pred_le_three_pow o)
  exact Finset.one_le_card.mpr ⟨r, hmem⟩

/-- Strict positivity of `terrasDensity` at every Beatty level `beatty32 o`. -/
theorem terrasDensity_pos_of_isBeatty32 (o : ℕ) : 0 < terrasDensity (beatty32 o) := by
  unfold terrasDensity
  have h1 : (1 : ℝ) ≤ ((terrasStopClasses (beatty32 o)).card : ℝ) := by
    exact_mod_cast one_le_card_terrasStopClasses_beatty32 o
  exact div_pos (by linarith) (by positivity)

/-- **Exact Support Theorem for Terras Stopping-Time Densities**:
`0 < terrasDensity k ↔ isBeatty32 k`. -/
theorem terrasDensity_pos_iff_isBeatty32 (k : ℕ) :
    0 < terrasDensity k ↔ isBeatty32 k := by
  constructor
  · intro hpos
    by_contra hnot
    rw [terrasDensity_eq_zero_of_not_isBeatty32 hnot] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨o, rfl⟩
    exact terrasDensity_pos_of_isBeatty32 o

/-- Equivalent zero-density characterization: `terrasDensity k = 0 ↔ ¬ isBeatty32 k`. -/
theorem terrasDensity_eq_zero_iff_not_isBeatty32 (k : ℕ) :
    terrasDensity k = 0 ↔ ¬ isBeatty32 k := by
  constructor
  · intro hz hB
    have hpos := (terrasDensity_pos_iff_isBeatty32 k).mpr hB
    linarith
  · exact terrasDensity_eq_zero_of_not_isBeatty32

/-! ## Section 2: Complete Binary Dichotomy for Real Stopping Times `σ(n)` and Level Density -/

section RealStoppingTimeDichotomy

open scoped Classical

/-- Every finite coefficient stopping time lies in the Beatty spectrum `Beatty32`. -/
theorem isBeatty32_coeffStoppingTime {n : ℕ} (hc : HasFiniteCoeffStoppingTime n) :
    isBeatty32 (coeffStoppingTime n) := by
  have hk1 : 1 ≤ coeffStoppingTime n := coeffStoppingTime_pos hc
  have hmem := (coeffStoppingTime_eq_iff_mem_terrasStopClasses hk1 n).mp ⟨hc, rfl⟩
  exact isBeatty32_of_mem_terrasStopClasses hmem

/-- **Finiteness of Every Forbidden Real Stopping-Time Fiber**:
for every `k ≥ 1` with `¬ isBeatty32 k`, every `n ≥ 2` with `stoppingTime n = k` satisfies
`n < max 2 ((8 * k) ^ 15)`, hence the fiber is `Set.Finite`. -/
theorem lt_threshold_of_stoppingTime_eq_not_isBeatty32 {k n : ℕ} (hk : 1 ≤ k)
    (hnot : ¬ isBeatty32 k) (hfin : HasFiniteStoppingTime n) (hst : stoppingTime n = k) :
    n < max 2 ((8 * k) ^ 15) := by
  by_contra hge
  push Not at hge
  have hc := (stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge k hk n hge).mp ⟨hfin, hst⟩
  exact hnot (hc.2 ▸ isBeatty32_coeffStoppingTime hc.1)

/-- For every non-Beatty `k ≥ 1`, the set of integers `n ≥ 2` with real stopping time `σ(n) = k`
is finite. -/
theorem real_stoppingTime_fiber_finite_of_not_isBeatty32 {k : ℕ} (hk : 1 ≤ k)
    (hnot : ¬ isBeatty32 k) :
    Set.Finite {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ stoppingTime n = k} := by
  refine (Set.finite_lt_nat (max 2 ((8 * k) ^ 15))).subset ?_
  intro n ⟨_, hfin, hst⟩
  exact lt_threshold_of_stoppingTime_eq_not_isBeatty32 hk hnot hfin hst

/-- **Exact Emptiness of All 567 Forbidden Stopping Times `1 ≤ k ≤ 1538`**:
no integer `n ≥ 2` has real stopping time `σ(n) = k` for any non-Beatty `k ≤ 1538`. -/
theorem real_stoppingTime_ne_of_not_isBeatty32_le_1538 {k n : ℕ}
    (hk1538 : k ≤ 1538) (hnot : ¬ isBeatty32 k) (hn : 2 ≤ n)
    (hfin : HasFiniteStoppingTime n) :
    stoppingTime n ≠ k := by
  intro hst
  rcases coeffStoppingTime_le_stoppingTime hfin with ⟨hc, hle⟩
  have hcle : coeffStoppingTime n ≤ 1538 := by omega
  have heq := (stoppingTime_eq_of_coeffStoppingTime_le_1538 hn hc hcle).2
  exact hnot ((heq.symm.trans hst) ▸ isBeatty32_coeffStoppingTime hc)

/-- Equivalent set-theoretic statement: for every non-Beatty `k ≤ 1538`, the real stopping-time
fiber `{n ≥ 2 | HasFiniteStoppingTime n ∧ stoppingTime n = k}` is empty. -/
theorem real_stoppingTime_fiber_empty_of_not_isBeatty32_le_1538 {k : ℕ}
    (hk1538 : k ≤ 1538) (hnot : ¬ isBeatty32 k) :
    {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ stoppingTime n = k} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hfin
  exact real_stoppingTime_ne_of_not_isBeatty32_le_1538 hk1538 hnot hn hfin

/-- **Complete Binary Dichotomy for Real Collatz Stopping Times `σ(n)`**:
for every `k ≥ 1`, either
- `isBeatty32 k` holds, in which case `terrasDensity k > 0` and the real stopping-time fiber
  converges to `terrasDensity k` at rate `O_k(1 / X)`, OR
- `¬ isBeatty32 k` holds, in which case `terrasDensity k = 0` and the real stopping-time fiber
  is finite (and strictly empty whenever `k ≤ 1538`). -/
theorem real_stoppingTime_spectrum_dichotomy (k : ℕ) (hk : 1 ≤ k) :
    (isBeatty32 k ∧ 0 < terrasDensity k ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 2 X).filter
            (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds (terrasDensity k))) ∨
    (¬ isBeatty32 k ∧ terrasDensity k = 0 ∧
      Set.Finite {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ stoppingTime n = k}) := by
  by_cases hB : isBeatty32 k
  · exact Or.inl ⟨hB, (terrasDensity_pos_iff_isBeatty32 k).mpr hB,
      tendsto_real_stoppingTime_density k⟩
  · exact Or.inr ⟨hB, terrasDensity_eq_zero_of_not_isBeatty32 hB,
      real_stoppingTime_fiber_finite_of_not_isBeatty32 hk hB⟩

/-! ### Exact Counting Formula and Asymptotic Density of Allowed vs Forbidden Levels -/

/-- `beatty32 o ≤ K` holds if and only if `o ≤ Nat.log 3 (2 ^ K)` (for `K ≥ 1`). -/
theorem beatty32_le_iff {o K : ℕ} (hK : 1 ≤ K) :
    beatty32 o ≤ K ↔ o ≤ Nat.log 3 (2 ^ K) := by
  unfold beatty32
  have h1 : Nat.log 2 (3 ^ o) + 1 ≤ K ↔ Nat.log 2 (3 ^ o) < K := by omega
  rw [h1, Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by positivity : 3 ^ o ≠ 0)]
  constructor
  · intro hlt
    exact Nat.le_log_of_pow_le (by norm_num) (le_of_lt hlt)
  · intro hle
    have hpow : 3 ^ o ≤ 2 ^ K :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hle) (Nat.pow_log_le_self 3 (by positivity))
    refine lt_of_le_of_ne hpow ?_
    intro heq
    by_cases ho0 : o = 0
    · subst ho0
      have : 2 ≤ 2 ^ K := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hK
        simpa using this
      omega
    · have h3dvd : 3 ∣ 2 ^ K := by
        rw [← heq]
        exact dvd_pow_self 3 ho0
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
      omega

/-- Exact count of allowed (Beatty) stopping-time levels in `[1, K]` for every `K ≥ 1`. -/
theorem card_isBeatty32_Icc {K : ℕ} (hK : 1 ≤ K) :
    ((Finset.Icc 1 K).filter (fun k => isBeatty32 k)).card = Nat.log 3 (2 ^ K) + 1 := by
  have hset : (Finset.Icc 1 K).filter (fun k => isBeatty32 k) =
      (Finset.range (Nat.log 3 (2 ^ K) + 1)).image beatty32 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hkK⟩, ⟨o, rfl⟩⟩
      exact ⟨o, by have := (beatty32_le_iff hK).mp hkK; omega, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨⟨beatty32_pos o, (beatty32_le_iff hK).mpr (by omega)⟩, ⟨o, rfl⟩⟩
  rw [hset, Finset.card_image_of_injective _ beatty32_injective, Finset.card_range]

/-- Exact count of forbidden (non-Beatty) stopping-time levels in `[1, K]` for every `K ≥ 1`. -/
theorem card_not_isBeatty32_Icc {K : ℕ} (hK : 1 ≤ K) :
    ((Finset.Icc 1 K).filter (fun k => ¬ isBeatty32 k)).card = K - (Nat.log 3 (2 ^ K) + 1) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 K)
    (p := fun k => isBeatty32 k)
  rw [card_isBeatty32_Icc hK] at hsum
  simp only [Nat.card_Icc] at hsum
  omega

private theorem natLog_three_two_pow_1538 : Nat.log 3 (2 ^ 1538) = 970 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by decide, (Nat.two_pow_pos 1538).ne'⟩)]
  constructor
  · have h1 : 3 ^ 41 ≤ 2 ^ 65 := by norm_num
    have h2 : 3 ^ 27 ≤ 2 ^ 43 := by norm_num
    calc
      3 ^ 970 = (3 ^ 41) ^ 23 * 3 ^ 27 := by rw [← pow_mul, ← pow_add]
      _ ≤ (2 ^ 65) ^ 23 * 2 ^ 43 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 23) h2
      _ = 2 ^ 1538 := by rw [← pow_mul, ← pow_add]
  · have h1 : 2 ^ 84 ≤ 3 ^ 53 := by norm_num
    have h2 : 2 ^ 26 < 3 ^ 17 := by norm_num
    have hpos : 0 < (3 ^ 53) ^ 18 := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 3))
    calc
      2 ^ 1538 = (2 ^ 84) ^ 18 * 2 ^ 26 := by rw [← pow_mul, ← pow_add]
      _ < (3 ^ 53) ^ 18 * 3 ^ 17 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left h1 18) h2 hpos
      _ = 3 ^ (970 + 1) := by rw [← pow_mul, ← pow_add]

/-- Exact counts inside `[1, 1538]`: `971` allowed Beatty levels and `567` strictly empty
forbidden stopping-time levels. -/
theorem card_isBeatty32_1538 :
    ((Finset.Icc 1 1538).filter (fun k => isBeatty32 k)).card = 971 := by
  rw [card_isBeatty32_Icc (by norm_num), natLog_three_two_pow_1538]

theorem card_not_isBeatty32_1538 :
    ((Finset.Icc 1 1538).filter (fun k => ¬ isBeatty32 k)).card = 567 := by
  rw [card_not_isBeatty32_Icc (by norm_num), natLog_three_two_pow_1538]

private theorem tendsto_of_abs_sub_le_inv_nat {f : ℕ → ℝ} {L C : ℝ}
    (h : ∀ K : ℕ, 1 ≤ K → |f K - L| ≤ C / (K : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max N₀ 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀_le : (N₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hK)
  rw [Real.dist_eq]
  have h1 := h K hK1
  have h2 : C / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hK_pos]
    have h3 : C < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h4 : (N₀ : ℝ) * ε ≤ (K : ℝ) * ε := mul_le_mul_of_nonneg_right hN₀_le hε.le
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Real logarithm sandwich for `Nat.log 3 (2 ^ K)`:
`K * (log 2 / log 3) - 1 < Nat.log 3 (2 ^ K) ≤ K * (log 2 / log 3)`. -/
theorem natLog_three_two_pow_bounds (K : ℕ) :
    (K : ℝ) * (Real.log 2 / Real.log 3) - 1 < (Nat.log 3 (2 ^ K) : ℝ) ∧
    (Nat.log 3 (2 ^ K) : ℝ) ≤ (K : ℝ) * (Real.log 2 / Real.log 3) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hle_nat : 3 ^ Nat.log 3 (2 ^ K) ≤ 2 ^ K := Nat.pow_log_le_self 3 (by positivity)
  have hlt_nat : 2 ^ K < 3 ^ (Nat.log 3 (2 ^ K) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (2 ^ K)
  have hle_real : ((3 : ℝ) ^ Nat.log 3 (2 ^ K)) ≤ (2 : ℝ) ^ K := by exact_mod_cast hle_nat
  have hlt_real : (2 : ℝ) ^ K < (3 : ℝ) ^ (Nat.log 3 (2 ^ K) + 1) := by exact_mod_cast hlt_nat
  have hlog_le : (Nat.log 3 (2 ^ K) : ℝ) * Real.log 3 ≤ (K : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hle_real
    rwa [Real.log_pow, Real.log_pow] at this
  have hlog_lt : (K : ℝ) * Real.log 2 < ((Nat.log 3 (2 ^ K) : ℝ) + 1) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) hlt_real
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  constructor
  · have hdiv : (K : ℝ) * Real.log 2 / Real.log 3 < (Nat.log 3 (2 ^ K) : ℝ) + 1 :=
      (div_lt_iff₀ hlog3_pos).mpr hlog_lt
    have heq : (K : ℝ) * Real.log 2 / Real.log 3 = (K : ℝ) * (Real.log 2 / Real.log 3) := by ring
    linarith
  · have hdiv : (Nat.log 3 (2 ^ K) : ℝ) ≤ (K : ℝ) * Real.log 2 / Real.log 3 :=
      (le_div_iff₀ hlog3_pos).mpr hlog_le
    have heq : (K : ℝ) * Real.log 2 / Real.log 3 = (K : ℝ) * (Real.log 2 / Real.log 3) := by ring
    linarith

/-- **Exact Asymptotic Density of Allowed (Beatty) Stopping-Time Levels**:
`#{k ∈ [1, K] | isBeatty32 k} / K → Real.log 2 / Real.log 3` (`≈ 0.63093`). -/
theorem tendsto_beatty32_density :
    Filter.Tendsto
      (fun K : ℕ =>
        (((Finset.Icc 1 K).filter (fun k => isBeatty32 k)).card : ℝ) / (K : ℝ))
      Filter.atTop (nhds (Real.log 2 / Real.log 3)) := by
  refine tendsto_of_abs_sub_le_inv_nat (C := 1) fun K hK => ?_
  rw [card_isBeatty32_Icc hK]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases natLog_three_two_pow_bounds K with ⟨hlo, hhi⟩
  have hsub : ((Nat.log 3 (2 ^ K) + 1 : ℕ) : ℝ) / (K : ℝ) - Real.log 2 / Real.log 3 =
      ((Nat.log 3 (2 ^ K) : ℝ) + 1 - (K : ℝ) * (Real.log 2 / Real.log 3)) / (K : ℝ) := by
    push_cast
    field_simp [ne_of_gt hK_pos]
  rw [hsub, abs_div, abs_of_pos hK_pos]
  apply div_le_div_of_nonneg_right _ hK_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- **Exact Asymptotic Density of Forbidden (Non-Beatty) Stopping-Time Levels**:
`#{k ∈ [1, K] | ¬ isBeatty32 k} / K → 1 - Real.log 2 / Real.log 3` (`≈ 0.36907`). -/
theorem tendsto_nonBeatty32_density :
    Filter.Tendsto
      (fun K : ℕ =>
        (((Finset.Icc 1 K).filter (fun k => ¬ isBeatty32 k)).card : ℝ) / (K : ℝ))
      Filter.atTop (nhds (1 - Real.log 2 / Real.log 3)) := by
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) (f := (Filter.atTop : Filter ℕ))
  have hsub := h1.sub tendsto_beatty32_density
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 K)
    (p := fun k => isBeatty32 k)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  have hsumR : (((Finset.Icc 1 K).filter (fun k => isBeatty32 k)).card : ℝ) +
      (((Finset.Icc 1 K).filter (fun k => ¬ isBeatty32 k)).card : ℝ) = (K : ℝ) := by
    exact_mod_cast hsum
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hK_ne]
  linarith

end RealStoppingTimeDichotomy

/-! ## Section 3: Exact Irrational-Slope Ballot Counts (OEIS A076227), Raney's Cycle Lemma,
and Exact Shannon-Entropy Decay Rate -/

section BallotDPAndOEIS

/-- Prefix Hamming weight of a binary word `v : Fin L → Bool` on its first `r` coordinates. -/
def boolPrefixWeight {L : ℕ} (v : Fin L → Bool) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter (fun i => i.1 < r ∧ v i = true)).card

/-- Total Hamming weight of a binary word `v : Fin L → Bool`. -/
def boolWordWeight {L : ℕ} (v : Fin L → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter (fun i => v i = true)).card

/-- The set of length-`j` binary words of weight `c` staying on or above the irrational slope
`log₃ 2` at every prefix `1 ≤ i ≤ j` (`2 ^ i ≤ 3 ^ boolPrefixWeight v i`). -/
def ballotWords (j c : ℕ) : Finset (Fin j → Bool) :=
  Finset.univ.filter fun v : Fin j → Bool =>
    boolWordWeight v = c ∧ ∀ i, 1 ≤ i → i ≤ j → 2 ^ i ≤ 3 ^ boolPrefixWeight v i

/-- Recurrence counting `ballotWords j c`. -/
def ballotRec : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, c =>
      if 2 ^ (j + 1) ≤ 3 ^ c then
        ballotRec j c + (match c with | 0 => 0 | c' + 1 => ballotRec j c')
      else 0

/-- Linear-time single-row update computing the `(j + 1)`-th ballot DP row from `prev`. -/
def nextBallotRowFrom (j : ℕ) (prev : List ℕ) (c : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 =>
      (if 2 ^ (j + 1) ≤ 3 ^ c then
        prev.getD c 0 + (if c = 0 then 0 else prev.getD (c - 1) 0)
      else 0) :: nextBallotRowFrom j prev (c + 1) rem

/-- The `j`-th row of the `O(L · o)` irrational-slope ballot DP table. -/
def ballotRow : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => nextBallotRowFrom j (ballotRow j) 0 (j + 2)

/-- Fast `O(L · o)` computable ballot counter at length `L` and odd-step count `o`. -/
def ballotDP (L o : ℕ) : ℕ :=
  (ballotRow L).getD o 0

/-- Exact OEIS A076227 ballot count at odd-step index `o` (`L = Nat.log 2 (3 ^ o)`). -/
def ballotCount32 (o : ℕ) : ℕ :=
  ballotDP (Nat.log 2 (3 ^ o)) o

private theorem ballotRec_eq_zero_of_lt {j c : ℕ} (h : j < c) : ballotRec j c = 0 := by
  induction j generalizing c with
  | zero =>
    cases c with
    | zero => omega
    | succ c => rfl
  | succ j ih =>
    simp only [ballotRec]
    split
    · cases c with
      | zero => omega
      | succ c' =>
        dsimp only
        rw [ih (by omega), ih (by omega)]
    · rfl

private theorem nextBallotRowFrom_getD (j : ℕ) (prev : List ℕ) (c rem idx : ℕ) :
    (nextBallotRowFrom j prev c rem).getD idx 0 =
      if idx < rem then
        if 2 ^ (j + 1) ≤ 3 ^ (c + idx) then
          prev.getD (c + idx) 0 + (if c + idx = 0 then 0 else prev.getD (c + idx - 1) 0)
        else 0
      else 0 := by
  induction rem generalizing c idx with
  | zero => simp [nextBallotRowFrom]
  | succ rem ih =>
    cases idx with
    | zero =>
      simp [nextBallotRowFrom]
    | succ idx =>
      simp only [nextBallotRowFrom, List.getD_cons_succ, ih (c + 1) idx]
      have hlt : (idx + 1 < rem + 1) ↔ (idx < rem) := by omega
      have hadd : c + 1 + idx = c + (idx + 1) := by omega
      simp only [hlt, hadd]

/-- Exact equivalence between the fast `O(L · o)` table `ballotDP` and the recurrence `ballotRec`. -/
theorem ballotDP_eq_ballotRec (j c : ℕ) : ballotDP j c = ballotRec j c := by
  unfold ballotDP
  induction j generalizing c with
  | zero =>
    cases c with
    | zero => rfl
    | succ c => simp [ballotRow, ballotRec]
  | succ j ih =>
    simp only [ballotRow, nextBallotRowFrom_getD, zero_add]
    by_cases hlt : c < j + 2
    · simp only [hlt, ↓reduceIte, ballotRec]
      split
      · cases c with
        | zero =>
          simp only [↓reduceIte, ih 0]
        | succ c' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, ih (c' + 1), ih c']
      · rfl
    · simp only [hlt, ↓reduceIte]
      exact (ballotRec_eq_zero_of_lt (by omega)).symm

private theorem boolPrefixWeight_eq_boolWordWeight {L : ℕ} (v : Fin L → Bool) :
    boolPrefixWeight v L = boolWordWeight v := by
  unfold boolPrefixWeight boolWordWeight
  congr 1
  ext i
  simp

private theorem boolPrefixWeight_snoc_of_le {j : ℕ} (w : Fin j → Bool) (b : Bool)
    {i : ℕ} (hi : i ≤ j) :
    boolPrefixWeight (Fin.snoc w b) i = boolPrefixWeight w i := by
  unfold boolPrefixWeight
  refine Finset.card_bij
    (fun idx hidx =>
      ⟨idx.1, lt_of_lt_of_le ((Finset.mem_filter.mp hidx).2.1) hi⟩) ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    refine ⟨hidx.1, ?_⟩
    have hlt : idx.1 < j := lt_of_lt_of_le hidx.1 hi
    have heq : idx = (⟨idx.1, hlt⟩ : Fin j).castSucc := Fin.ext rfl
    have h1 : Fin.snoc (α := fun _ => Bool) w b (⟨idx.1, hlt⟩ : Fin j).castSucc = w ⟨idx.1, hlt⟩ :=
      Fin.snoc_castSucc (α := fun _ => Bool) b w ⟨idx.1, hlt⟩
    have hsnoc : Fin.snoc (α := fun _ => Bool) w b idx = w ⟨idx.1, hlt⟩ :=
      (congrArg (Fin.snoc (α := fun _ => Bool) w b) heq).trans h1
    rw [← hsnoc]
    exact hidx.2
  · intro a _ b' _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    refine ⟨idx.castSucc, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.snoc_castSucc]
    exact hidx

private theorem boolWordWeight_snoc {j : ℕ} (w : Fin j → Bool) (b : Bool) :
    boolWordWeight (Fin.snoc w b) = boolWordWeight w + if b = true then 1 else 0 := by
  unfold boolWordWeight
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact combinatorial identity: `(ballotWords j c).card = ballotRec j c`. -/
theorem card_ballotWords_eq_ballotRec (j c : ℕ) :
    (ballotWords j c).card = ballotRec j c := by
  induction j generalizing c with
  | zero =>
    cases c with
    | zero =>
      have heq : ballotWords 0 0 = {Fin.elim0} := by
        ext v
        simp only [Finset.mem_singleton]
        unfold ballotWords
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro _
          funext i
          exact i.elim0
        · rintro rfl
          refine ⟨by simp [boolWordWeight], fun i hi1 hi0 => by omega⟩
      rw [heq]
      simp [ballotRec]
    | succ c =>
      have hempty : ballotWords 0 (c + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        unfold ballotWords at hv
        rw [Finset.mem_filter] at hv
        have h0 : boolWordWeight v = 0 := by simp [boolWordWeight]
        omega
      rw [hempty]
      simp [ballotRec]
  | succ j ih =>
    simp only [ballotRec]
    by_cases hpow : 2 ^ (j + 1) ≤ 3 ^ c
    · simp only [hpow, ↓reduceIte]
      let S0 := (ballotWords (j + 1) c).filter (fun v => v (Fin.last j) = false)
      let S1 := (ballotWords (j + 1) c).filter (fun v => v (Fin.last j) = true)
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun v h0 h1 => by
        simp only [S0, S1, Finset.mem_filter] at h0 h1
        have : false = true := h0.2.symm.trans h1.2
        cases this
      have hunion : S0 ∪ S1 = ballotWords (j + 1) c := by
        ext v
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        cases hlast : v (Fin.last j) <;> simp
      have hcard_split : (ballotWords (j + 1) c).card = S0.card + S1.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS0 : S0.card = (ballotWords j c).card := by
        refine Finset.card_bij (fun v _ => Fin.init v) ?_ ?_ ?_
        · intro v hv
          simp only [S0, Finset.mem_filter] at hv
          rcases hv with ⟨hvb, hvlast⟩
          unfold ballotWords at hvb ⊢
          rw [Finset.mem_filter] at hvb ⊢
          simp only [Finset.mem_univ, true_and] at hvb ⊢
          have hsnoc : Fin.snoc (Fin.init v) false = v := by
            rw [← hvlast]
            exact Fin.snoc_init_self v
          have hw := boolWordWeight_snoc (Fin.init v) false
          rw [hsnoc] at hw
          refine ⟨by simpa [hvb.1] using hw.symm, fun i hi1 hij => ?_⟩
          have hp := boolPrefixWeight_snoc_of_le (Fin.init v) false hij
          rw [hsnoc] at hp
          rw [← hp]
          exact hvb.2 i hi1 (by omega)
        · intro v₁ hv₁ v₂ hv₂ heq
          simp only [S0, Finset.mem_filter] at hv₁ hv₂
          calc
            v₁ = Fin.snoc (Fin.init v₁) (v₁ (Fin.last j)) := (Fin.snoc_init_self v₁).symm
            _ = Fin.snoc (Fin.init v₂) (v₂ (Fin.last j)) := by rw [heq, hv₁.2, hv₂.2]
            _ = v₂ := Fin.snoc_init_self v₂
        · intro w hw
          unfold ballotWords at hw
          rw [Finset.mem_filter] at hw
          simp only [Finset.mem_univ, true_and] at hw
          refine ⟨Fin.snoc w false, ?_, by ext i; simp [Fin.init_snoc]⟩
          simp only [S0, Finset.mem_filter, Fin.snoc_last, and_true]
          unfold ballotWords
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          refine ⟨by rw [boolWordWeight_snoc, hw.1]; simp, fun i hi1 hij => ?_⟩
          by_cases hlt : i ≤ j
          · rw [boolPrefixWeight_snoc_of_le w false hlt]
            exact hw.2 i hi1 hlt
          · have hi_eq : i = j + 1 := by omega
            subst hi_eq
            rw [boolPrefixWeight_eq_boolWordWeight, boolWordWeight_snoc, hw.1]
            simpa using hpow
      rw [hcard_split, hS0, ih c]
      cases c with
      | zero =>
        have hempty : S1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          simp only [S1, Finset.mem_filter] at hv
          rcases hv with ⟨hvb, hvlast⟩
          unfold ballotWords at hvb
          rw [Finset.mem_filter] at hvb
          have hsnoc : Fin.snoc (Fin.init v) true = v := by
            rw [← hvlast]; exact Fin.snoc_init_self v
          have hw := boolWordWeight_snoc (Fin.init v) true
          rw [hsnoc, hvb.2.1] at hw
          simp at hw
        have hS1z : S1.card = 0 := by rw [hempty]; simp
        rw [hS1z]
      | succ c' =>
        have hS1c : S1.card = (ballotWords j c').card := by
          refine Finset.card_bij (fun v _ => Fin.init v) ?_ ?_ ?_
          · intro v hv
            simp only [S1, Finset.mem_filter] at hv
            rcases hv with ⟨hvb, hvlast⟩
            unfold ballotWords at hvb ⊢
            rw [Finset.mem_filter] at hvb ⊢
            simp only [Finset.mem_univ, true_and] at hvb ⊢
            have hsnoc : Fin.snoc (Fin.init v) true = v := by
              rw [← hvlast]; exact Fin.snoc_init_self v
            have hw := boolWordWeight_snoc (Fin.init v) true
            rw [hsnoc, hvb.1] at hw
            refine ⟨by simp at hw; omega, fun i hi1 hij => ?_⟩
            have hp := boolPrefixWeight_snoc_of_le (Fin.init v) true hij
            rw [hsnoc] at hp
            rw [← hp]
            exact hvb.2 i hi1 (by omega)
          · intro v₁ hv₁ v₂ hv₂ heq
            simp only [S1, Finset.mem_filter] at hv₁ hv₂
            calc
              v₁ = Fin.snoc (Fin.init v₁) (v₁ (Fin.last j)) := (Fin.snoc_init_self v₁).symm
              _ = Fin.snoc (Fin.init v₂) (v₂ (Fin.last j)) := by rw [heq, hv₁.2, hv₂.2]
              _ = v₂ := Fin.snoc_init_self v₂
          · intro w hw
            unfold ballotWords at hw
            rw [Finset.mem_filter] at hw
            simp only [Finset.mem_univ, true_and] at hw
            refine ⟨Fin.snoc w true, ?_, by ext i; simp [Fin.init_snoc]⟩
            simp only [S1, Finset.mem_filter, Fin.snoc_last, and_true]
            unfold ballotWords
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            refine ⟨by rw [boolWordWeight_snoc, hw.1]; simp, fun i hi1 hij => ?_⟩
            by_cases hlt : i ≤ j
            · rw [boolPrefixWeight_snoc_of_le w true hlt]
              exact hw.2 i hi1 hlt
            · have hi_eq : i = j + 1 := by omega
              subst hi_eq
              rw [boolPrefixWeight_eq_boolWordWeight, boolWordWeight_snoc, hw.1]
              simpa using hpow
        dsimp only
        rw [hS1c, ih c']
    · simp only [hpow, ↓reduceIte]
      have hempty : ballotWords (j + 1) c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        unfold ballotWords at hv
        rw [Finset.mem_filter] at hv
        have hlast := hv.2.2 (j + 1) (by omega) le_rfl
        rw [boolPrefixWeight_eq_boolWordWeight, hv.2.1] at hlast
        exact hpow hlast
      rw [hempty]
      simp

/-- **Exact Bijection Between Terras Stopping Classes and Irrational-Slope Ballot Words**:
`(terrasStopClasses (beatty32 o)).card = (ballotWords (Nat.log 2 (3 ^ o)) o).card`. -/
theorem card_terrasStopClasses_beatty32_eq_ballotWords (o : ℕ) :
    (terrasStopClasses (beatty32 o)).card = (ballotWords (Nat.log 2 (3 ^ o)) o).card := by
  set L := Nat.log 2 (3 ^ o)
  change (terrasStopClasses (L + 1)).card = (ballotWords L o).card
  refine Finset.card_bij (fun r _ => Fin.init (compParityVec (L + 1) r.1)) ?_ ?_ ?_
  · intro r hr
    have hr' : compOddCount (L + 1) r.1 = o ∧
        ∀ j, 1 ≤ j → j < L + 1 → 2 ^ j ≤ 3 ^ compOddCount j r.1 :=
      (mem_terrasStopClasses_beatty32_iff o r).mp hr
    have hev := even_last_step_of_mem_terrasStopClasses hr
    simp only [Nat.add_sub_cancel] at hev
    have hlast_false : compParityVec (L + 1) r.1 (Fin.last L) = false := by
      have hstep := compOddCount_succ_right_spec L r.1
      rw [hev] at hstep
      have hpar : compIter L r.1 % 2 = 0 := by
        by_contra hne
        simp [hne] at hstep
      simp [compParityVec, hpar]
    have hsnoc : Fin.snoc (Fin.init (compParityVec (L + 1) r.1)) false =
        compParityVec (L + 1) r.1 := by
      rw [← hlast_false]
      exact Fin.snoc_init_self _
    unfold ballotWords
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · have hw := boolWordWeight_snoc (Fin.init (compParityVec (L + 1) r.1)) false
      rw [hsnoc] at hw
      have hwt : boolWordWeight (compParityVec (L + 1) r.1) = o := by
        unfold boolWordWeight
        rw [← compOddCount_eq_card_true (L + 1) r.1]
        exact hr'.1
      rw [hwt] at hw
      simpa using hw.symm
    · intro i hi1 hiL
      have hp := boolPrefixWeight_snoc_of_le (Fin.init (compParityVec (L + 1) r.1)) false hiL
      rw [hsnoc] at hp
      have hpref : boolPrefixWeight (compParityVec (L + 1) r.1) i = compOddCount i r.1 := by
        unfold boolPrefixWeight
        exact (compOddCount_eq_prefix_card (by omega)).symm
      rw [← hp, hpref]
      exact hr'.2 i hi1 (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    have hlast : ∀ r ∈ terrasStopClasses (L + 1), compParityVec (L + 1) r.1 (Fin.last L) = false := by
      intro r hr
      have hev := even_last_step_of_mem_terrasStopClasses hr
      simp only [Nat.add_sub_cancel] at hev
      have hstep := compOddCount_succ_right_spec L r.1
      rw [hev] at hstep
      have hpar : compIter L r.1 % 2 = 0 := by
        by_contra hne
        simp [hne] at hstep
      simp [compParityVec, hpar]
    have hvec : compParityVec (L + 1) r₁.1 = compParityVec (L + 1) r₂.1 := by
      calc
        compParityVec (L + 1) r₁.1
            = Fin.snoc (Fin.init (compParityVec (L + 1) r₁.1))
                (compParityVec (L + 1) r₁.1 (Fin.last L)) := (Fin.snoc_init_self _).symm
        _ = Fin.snoc (Fin.init (compParityVec (L + 1) r₂.1))
                (compParityVec (L + 1) r₂.1 (Fin.last L)) := by
              rw [heq, hlast r₁ hr₁, hlast r₂ hr₂]
        _ = compParityVec (L + 1) r₂.1 := Fin.snoc_init_self _
    exact (compParityVec_bijective (L + 1)).1 hvec
  · intro w hw
    unfold ballotWords at hw
    rw [Finset.mem_filter] at hw
    simp only [Finset.mem_univ, true_and] at hw
    obtain ⟨r, hr⟩ := (compParityVec_bijective (L + 1)).2 (Fin.snoc w false)
    dsimp only at hr
    refine ⟨r, ?_, by rw [hr]; ext i; simp [Fin.init_snoc]⟩
    exact (mem_terrasStopClasses_beatty32_iff o r).mpr ⟨by
      change compOddCount (L + 1) r.1 = o
      rw [compOddCount_eq_card_true (L + 1) r.1, hr]
      change boolWordWeight (Fin.snoc w false) = o
      rw [boolWordWeight_snoc, hw.1]
      simp,
    fun i hi1 hik => by
      have hiL : i ≤ L := by change i < L + 1 at hik; omega
      rw [compOddCount_eq_prefix_card (k := L + 1) (by omega), hr]
      change 2 ^ i ≤ 3 ^ boolPrefixWeight (Fin.snoc w false) i
      rw [boolPrefixWeight_snoc_of_le w false hiL]
      exact hw.2 i hi1 hiL⟩

/-- **Master Ballot Counting Formula**:
`(terrasStopClasses (beatty32 o)).card = ballotCount32 o = ballotDP (Nat.log 2 (3 ^ o)) o`. -/
theorem card_terrasStopClasses_beatty32_eq_ballotCount32 (o : ℕ) :
    (terrasStopClasses (beatty32 o)).card = ballotCount32 o := by
  unfold ballotCount32
  rw [card_terrasStopClasses_beatty32_eq_ballotWords, card_ballotWords_eq_ballotRec,
    ballotDP_eq_ballotRec]

/-! ### Exact Pure-Kernel `rfl` Verification of OEIS A076227 (`o = 0..16`, `k = 1..26`) -/

theorem ballotDP_0 : ballotDP 0 0 = 1 := rfl
theorem ballotDP_1 : ballotDP 1 1 = 1 := rfl
theorem ballotDP_2 : ballotDP 3 2 = 1 := rfl
theorem ballotDP_3 : ballotDP 4 3 = 2 := rfl
theorem ballotDP_4 : ballotDP 6 4 = 3 := rfl
theorem ballotDP_5 : ballotDP 7 5 = 7 := rfl
theorem ballotDP_6 : ballotDP 9 6 = 12 := rfl
theorem ballotDP_7 : ballotDP 11 7 = 30 := rfl
theorem ballotDP_8 : ballotDP 12 8 = 85 := rfl
theorem ballotDP_9 : ballotDP 14 9 = 173 := rfl
theorem ballotDP_10 : ballotDP 15 10 = 476 := rfl
theorem ballotDP_11 : ballotDP 17 11 = 961 := rfl
theorem ballotDP_12 : ballotDP 19 12 = 2652 := rfl
theorem ballotDP_13 : ballotDP 20 13 = 8045 := rfl
theorem ballotDP_14 : ballotDP 22 14 = 17637 := rfl
theorem ballotDP_15 : ballotDP 23 15 = 51033 := rfl
theorem ballotDP_16 : ballotDP 25 16 = 108950 := rfl

private theorem natLog_two_three_pow_eq {o L : ℕ}
    (hle : 2 ^ L ≤ 3 ^ o) (hlt : 3 ^ o < 2 ^ (L + 1)) :
    Nat.log 2 (3 ^ o) = L :=
  (Nat.log_eq_iff (by norm_num)).mpr ⟨hle, hlt⟩

/-- **Certified OEIS A076227 Table (`o = 0..16`, stopping times `k = 1..26`)**:
exact cardinalities of `terrasStopClasses (beatty32 o)` proved from `ballotDP` by kernel `rfl`. -/
theorem oeis_A076227_table :
    (terrasStopClasses 1).card = 1 ∧
    (terrasStopClasses 2).card = 1 ∧
    (terrasStopClasses 4).card = 1 ∧
    (terrasStopClasses 5).card = 2 ∧
    (terrasStopClasses 7).card = 3 ∧
    (terrasStopClasses 8).card = 7 ∧
    (terrasStopClasses 10).card = 12 ∧
    (terrasStopClasses 12).card = 30 ∧
    (terrasStopClasses 13).card = 85 ∧
    (terrasStopClasses 15).card = 173 ∧
    (terrasStopClasses 16).card = 476 ∧
    (terrasStopClasses 18).card = 961 ∧
    (terrasStopClasses 20).card = 2652 ∧
    (terrasStopClasses 21).card = 8045 ∧
    (terrasStopClasses 23).card = 17637 ∧
    (terrasStopClasses 24).card = 51033 ∧
    (terrasStopClasses 26).card = 108950 := by
  have hL : ∀ (o L val : ℕ), 2 ^ L ≤ 3 ^ o → 3 ^ o < 2 ^ (L + 1) → ballotDP L o = val →
      (terrasStopClasses (L + 1)).card = val := by
    intro o L val hle hlt hdp
    have hlog : Nat.log 2 (3 ^ o) = L := natLog_two_three_pow_eq hle hlt
    have hb : beatty32 o = L + 1 := by unfold beatty32; rw [hlog]
    rw [← hb, card_terrasStopClasses_beatty32_eq_ballotCount32, ballotCount32, hlog, hdp]
  exact ⟨
    hL 0 0 1 (by norm_num) (by norm_num) ballotDP_0,
    hL 1 1 1 (by norm_num) (by norm_num) ballotDP_1,
    hL 2 3 1 (by norm_num) (by norm_num) ballotDP_2,
    hL 3 4 2 (by norm_num) (by norm_num) ballotDP_3,
    hL 4 6 3 (by norm_num) (by norm_num) ballotDP_4,
    hL 5 7 7 (by norm_num) (by norm_num) ballotDP_5,
    hL 6 9 12 (by norm_num) (by norm_num) ballotDP_6,
    hL 7 11 30 (by norm_num) (by norm_num) ballotDP_7,
    hL 8 12 85 (by norm_num) (by norm_num) ballotDP_8,
    hL 9 14 173 (by norm_num) (by norm_num) ballotDP_9,
    hL 10 15 476 (by norm_num) (by norm_num) ballotDP_10,
    hL 11 17 961 (by norm_num) (by norm_num) ballotDP_11,
    hL 12 19 2652 (by norm_num) (by norm_num) ballotDP_12,
    hL 13 20 8045 (by norm_num) (by norm_num) ballotDP_13,
    hL 14 22 17637 (by norm_num) (by norm_num) ballotDP_14,
    hL 15 23 51033 (by norm_num) (by norm_num) ballotDP_15,
    hL 16 25 108950 (by norm_num) (by norm_num) ballotDP_16⟩

end BallotDPAndOEIS

/-! ### Raney's Exact Cyclic-Shift Ballot Bounds -/

section RaneyCycleLemma

/-- Cyclic left shift of a binary word `v : Fin L → Bool` by offset `r : Fin L`. -/
private def cyclicShift {L : ℕ} (hL : 0 < L) (v : Fin L → Bool) (r : Fin L) : Fin L → Bool :=
  fun i => v ⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩

private theorem cyclicShift_cyclicShift {L : ℕ} (hL : 0 < L) (v : Fin L → Bool) (r s : Fin L) :
    cyclicShift hL (cyclicShift hL v r) s =
      cyclicShift hL v ⟨(r.1 + s.1) % L, Nat.mod_lt _ hL⟩ := by
  funext i
  simp only [cyclicShift]
  congr 1
  apply Fin.ext
  simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private theorem cyclicShift_zero {L : ℕ} (hL : 0 < L) (v : Fin L → Bool) :
    cyclicShift hL v ⟨0, hL⟩ = v := by
  funext i
  simp only [cyclicShift, zero_add, Nat.mod_eq_of_lt i.2]

private theorem boolWordWeight_cyclicShift {L : ℕ} (hL : 0 < L) (v : Fin L → Bool) (r : Fin L) :
    boolWordWeight (cyclicShift hL v r) = boolWordWeight v := by
  unfold boolWordWeight
  refine Finset.card_bij (fun i _ => ⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ heq
    have hmod : (r.1 + i₁.1) % L = (r.1 + i₂.1) % L := congrArg Fin.val heq
    have h1 : i₁.1 < L := i₁.2
    have h2 : i₂.1 < L := i₂.2
    have hr : r.1 < L := r.2
    apply Fin.ext
    by_cases ha : r.1 + i₁.1 < L <;> by_cases hb : r.1 + i₂.1 < L
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
    · have hb' : (r.1 + i₂.1) % L = r.1 + i₂.1 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt ha, hb'] at hmod; omega
    · have ha' : (r.1 + i₁.1) % L = r.1 + i₁.1 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha', Nat.mod_eq_of_lt hb] at hmod; omega
    · have ha' : (r.1 + i₁.1) % L = r.1 + i₁.1 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hb' : (r.1 + i₂.1) % L = r.1 + i₂.1 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha', hb'] at hmod; omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    let i : Fin L := ⟨(j.1 + L - r.1) % L, Nat.mod_lt _ hL⟩
    have hidx : (r.1 + i.1) % L = j.1 := by
      have : r.1 + (j.1 + L - r.1) = j.1 + L := by omega
      dsimp only [i]
      rw [Nat.add_mod_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    refine ⟨i, ?_, Fin.ext hidx⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [cyclicShift]
    have hfin : (⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := Fin.ext hidx
    rw [hfin]
    exact hj.2

private theorem boolPrefixWeight_cyclicShift_no_wrap {L : ℕ} (hL : 0 < L)
    (v : Fin L → Bool) (r : Fin L) {j : ℕ} (hle : r.1 + j ≤ L) :
    boolPrefixWeight (cyclicShift hL v r) j + boolPrefixWeight v r.1 = boolPrefixWeight v (r.1 + j) := by
  unfold boolPrefixWeight
  let A := (Finset.univ : Finset (Fin L)).filter (fun i => i.1 < r.1 ∧ v i = true)
  let B := (Finset.univ : Finset (Fin L)).filter (fun i => r.1 ≤ i.1 ∧ i.1 < r.1 + j ∧ v i = true)
  let C := (Finset.univ : Finset (Fin L)).filter (fun i => i.1 < r.1 + j ∧ v i = true)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb => by
    simp only [A, B, Finset.mem_filter] at ha hb; omega
  have hunion : A ∪ B = C := by
    ext i
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : i.1 < r.1
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨by omega, h1, h2⟩
  have hB : ((Finset.univ : Finset (Fin L)).filter
      (fun i => i.1 < j ∧ cyclicShift hL v r i = true)).card = B.card := by
    refine Finset.card_bij
      (fun i hi => ⟨r.1 + i.1, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨_, hij, hvc⟩
      dsimp only [B]
      rw [Finset.mem_filter]
      have hmod : (r.1 + i.1) % L = r.1 + i.1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩
      have hfin : (⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨r.1 + i.1, by omega⟩ :=
        Fin.ext hmod
      dsimp only [cyclicShift] at hvc
      rw [← hfin]
      exact hvc
    · intro i₁ _ i₂ _ heq
      have := congrArg Fin.val heq
      dsimp only at this
      exact Fin.ext (by omega)
    · intro idx hidx
      dsimp only [B] at hidx
      rw [Finset.mem_filter] at hidx
      rcases hidx with ⟨_, hr_le, hidx_lt, hv⟩
      refine ⟨⟨idx.1 - r.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
      dsimp only [cyclicShift]
      have hmod : (r.1 + (idx.1 - r.1)) % L = idx.1 := by
        rw [show r.1 + (idx.1 - r.1) = idx.1 by omega, Nat.mod_eq_of_lt idx.2]
      have hfin : (⟨(r.1 + (idx.1 - r.1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = idx := Fin.ext hmod
      rw [hfin]
      exact hv
  rw [hB, add_comm, ← Finset.card_union_of_disjoint hdisj, hunion]

private theorem boolPrefixWeight_cyclicShift_wrap {L : ℕ} (hL : 0 < L)
    (v : Fin L → Bool) (r : Fin L) {j : ℕ} (hj : j ≤ L) (hgt : L < r.1 + j) :
    boolPrefixWeight (cyclicShift hL v r) j + boolPrefixWeight v r.1 =
      boolWordWeight v + boolPrefixWeight v (r.1 + j - L) := by
  unfold boolPrefixWeight boolWordWeight
  let S := (Finset.univ : Finset (Fin L)).filter
    (fun i => i.1 < j ∧ cyclicShift hL v r i = true)
  let S₁ := S.filter (fun i => i.1 < L - r.1)
  let S₂ := S.filter (fun i => L - r.1 ≤ i.1)
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hunionS : S₁ ∪ S₂ = S := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    by_cases h : i.1 < L - r.1
    · have h' : ¬ (L - r.1 ≤ i.1) := by omega
      simp [h, h']
    · have h' : L - r.1 ≤ i.1 := by omega
      simp [h, h']
  let A := (Finset.univ : Finset (Fin L)).filter (fun i => i.1 < r.1 ∧ v i = true)
  let T := (Finset.univ : Finset (Fin L)).filter (fun i => r.1 ≤ i.1 ∧ v i = true)
  have hdisjAT : Disjoint A T := Finset.disjoint_left.mpr fun i ha ht => by
    simp only [A, T, Finset.mem_filter] at ha ht; omega
  have hunionAT : A ∪ T = (Finset.univ : Finset (Fin L)).filter (fun i => v i = true) := by
    ext i
    simp only [A, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.1 < r.1
    · have h' : ¬ (r.1 ≤ i.1) := by omega
      simp [h, h']
    · have h' : r.1 ≤ i.1 := by omega
      simp [h, h']
  have hS₁_eq : S₁.card = T.card := by
    refine Finset.card_bij
      (fun i hi => ⟨r.1 + i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      dsimp only [S₁, S] at hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      rcases hi with ⟨⟨_, _, hvc⟩, hiLr⟩
      dsimp only [T]
      rw [Finset.mem_filter]
      have hmod : (r.1 + i.1) % L = r.1 + i.1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨r.1 + i.1, by omega⟩ :=
        Fin.ext hmod
      dsimp only [cyclicShift] at hvc
      exact ⟨Finset.mem_univ _, by dsimp only; omega, hfin ▸ hvc⟩
    · intro i₁ _ i₂ _ heq
      have := congrArg Fin.val heq
      dsimp only at this
      exact Fin.ext (by omega)
    · intro idx hidx
      dsimp only [T] at hidx
      rw [Finset.mem_filter] at hidx
      rcases hidx with ⟨_, hr_le, hv⟩
      refine ⟨⟨idx.1 - r.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      dsimp only [S₁, S]
      rw [Finset.mem_filter, Finset.mem_filter]
      have hmod : (r.1 + (idx.1 - r.1)) % L = idx.1 := by
        rw [show r.1 + (idx.1 - r.1) = idx.1 by omega, Nat.mod_eq_of_lt idx.2]
      have hfin : (⟨(r.1 + (idx.1 - r.1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = idx := Fin.ext hmod
      refine ⟨⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only [cyclicShift]
      rw [hfin]
      exact hv
  have hS₂_eq : S₂.card =
      ((Finset.univ : Finset (Fin L)).filter (fun i => i.1 < r.1 + j - L ∧ v i = true)).card := by
    refine Finset.card_bij
      (fun i hi => ⟨r.1 + i.1 - L, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1; omega⟩)
      ?_ ?_ ?_
    · intro i hi
      dsimp only [S₂, S] at hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      rcases hi with ⟨⟨_, hij, hvc⟩, hiLr⟩
      rw [Finset.mem_filter]
      have hmod : (r.1 + i.1) % L = r.1 + i.1 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(r.1 + i.1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨r.1 + i.1 - L, by omega⟩ :=
        Fin.ext hmod
      dsimp only [cyclicShift] at hvc
      exact ⟨Finset.mem_univ _, by dsimp only; omega, hfin ▸ hvc⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only [S₂] at hi₁ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      have := congrArg Fin.val heq
      dsimp only at this
      exact Fin.ext (by omega)
    · intro idx hidx
      rw [Finset.mem_filter] at hidx
      rcases hidx with ⟨_, hidx_lt, hv⟩
      refine ⟨⟨idx.1 + L - r.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      dsimp only [S₂, S]
      rw [Finset.mem_filter, Finset.mem_filter]
      have hmod : (r.1 + (idx.1 + L - r.1)) % L = idx.1 := by
        rw [show r.1 + (idx.1 + L - r.1) = idx.1 + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt idx.2]
      have hfin : (⟨(r.1 + (idx.1 + L - r.1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = idx := Fin.ext hmod
      refine ⟨⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only [cyclicShift]
      rw [hfin]
      exact hv
  have hS : S.card = S₁.card + S₂.card := by
    rw [← hunionS, Finset.card_union_of_disjoint hdisjS]
  have hAT : A.card + T.card =
      ((Finset.univ : Finset (Fin L)).filter (fun i => v i = true)).card := by
    rw [← hunionAT, Finset.card_union_of_disjoint hdisjAT]
  change S.card + A.card = _
  omega

/-- **Raney's Cyclic-Shift Lemma for the Irrational Slope `log₃ 2`**:
every binary word `v : Fin L → Bool` (`L > 0`, `2 ^ L ≤ 3 ^ o`) of exact weight `o`
possesses a cyclic shift `r₀ : Fin L` lying in `ballotWords L o`. -/
private theorem raney_exists_ballot_shift {L o : ℕ} (hL : 0 < L) (hpowL : 2 ^ L ≤ 3 ^ o)
    (v : Fin L → Bool) (hw : boolWordWeight v = o) :
    ∃ r₀ : Fin L, cyclicShift hL v r₀ ∈ ballotWords L o := by
  let h : Fin L → ℤ := fun r => (L : ℤ) * (boolPrefixWeight v r.1 : ℤ) - (o : ℤ) * (r.1 : ℤ)
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin L)) h hne
  refine ⟨r₀, ?_⟩
  unfold ballotWords
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  refine ⟨by rw [boolWordWeight_cyclicShift, hw], fun j hj1 hjL => ?_⟩
  have hslope : o * j ≤ L * boolPrefixWeight (cyclicShift hL v r₀) j := by
    have hZ : (o : ℤ) * (j : ℤ) ≤ (L : ℤ) * (boolPrefixWeight (cyclicShift hL v r₀) j : ℤ) := by
      by_cases hwrap : r₀.1 + j < L
      · have hpw := boolPrefixWeight_cyclicShift_no_wrap hL v r₀ (le_of_lt hwrap)
        have hpwZ : (boolPrefixWeight (cyclicShift hL v r₀) j : ℤ) + (boolPrefixWeight v r₀.1 : ℤ) =
            (boolPrefixWeight v (r₀.1 + j) : ℤ) := by exact_mod_cast hpw
        have hmin := hr₀_min ⟨r₀.1 + j, hwrap⟩ (Finset.mem_univ _)
        dsimp only [h] at hmin
        push_cast at hmin
        nlinarith
      · by_cases heq : r₀.1 + j = L
        · have hpw := boolPrefixWeight_cyclicShift_no_wrap hL v r₀ (le_of_eq heq)
          rw [heq, boolPrefixWeight_eq_boolWordWeight, hw] at hpw
          have hpwZ : (boolPrefixWeight (cyclicShift hL v r₀) j : ℤ) + (boolPrefixWeight v r₀.1 : ℤ) =
              (o : ℤ) := by exact_mod_cast hpw
          have hmin0 := hr₀_min ⟨0, hL⟩ (Finset.mem_univ _)
          have hp0 : boolPrefixWeight v 0 = 0 := by simp [boolPrefixWeight]
          dsimp only [h] at hmin0
          rw [hp0] at hmin0
          simp only [Nat.cast_zero, mul_zero, sub_zero] at hmin0
          have heqZ : (r₀.1 : ℤ) + (j : ℤ) = (L : ℤ) := by exact_mod_cast heq
          nlinarith
        · have hgt : L < r₀.1 + j := by omega
          have hpw := boolPrefixWeight_cyclicShift_wrap hL v r₀ hjL hgt
          rw [hw] at hpw
          have hpwZ : (boolPrefixWeight (cyclicShift hL v r₀) j : ℤ) + (boolPrefixWeight v r₀.1 : ℤ) =
              (o : ℤ) + (boolPrefixWeight v (r₀.1 + j - L) : ℤ) := by exact_mod_cast hpw
          have hltL : r₀.1 + j - L < L := by omega
          have hmin := hr₀_min ⟨r₀.1 + j - L, hltL⟩ (Finset.mem_univ _)
          dsimp only [h] at hmin
          have hsubZ : ((r₀.1 + j - L : ℕ) : ℤ) = (r₀.1 : ℤ) + (j : ℤ) - (L : ℤ) := by omega
          rw [hsubZ] at hmin
          nlinarith
    exact_mod_cast hZ
  have hpow_lift : (2 ^ j) ^ L ≤ (3 ^ boolPrefixWeight (cyclicShift hL v r₀) j) ^ L := by
    calc
      (2 ^ j) ^ L = (2 ^ L) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (3 ^ o) ^ j := Nat.pow_le_pow_left hpowL j
      _ = 3 ^ (o * j) := (pow_mul 3 o j).symm
      _ ≤ 3 ^ (L * boolPrefixWeight (cyclicShift hL v r₀) j) :=
          Nat.pow_le_pow_right (by norm_num) hslope
      _ = (3 ^ boolPrefixWeight (cyclicShift hL v r₀) j) ^ L := by rw [← pow_mul, mul_comm]
  by_contra hlt
  push Not at hlt
  have hstrict : (3 ^ boolPrefixWeight (cyclicShift hL v r₀) j) ^ L < (2 ^ j) ^ L :=
    Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Card of all length-`L` binary words of exact weight `o` equals `Nat.choose L o`. -/
private theorem card_weightWords_eq_choose (L o : ℕ) :
    ((Finset.univ : Finset (Fin L → Bool)).filter (fun v => boolWordWeight v = o)).card =
      Nat.choose L o := by
  rw [← card_compOddCount_eq L o]
  symm
  refine Finset.card_bij (fun r _ => compParityVec L r.1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    unfold boolWordWeight
    rw [← compOddCount_eq_card_true L r.1]
    exact hr
  · intro r₁ _ r₂ _ heq
    exact (compParityVec_bijective L).1 heq
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨r, hr⟩ := (compParityVec_bijective L).2 v
    dsimp only at hr
    refine ⟨r, ?_, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [compOddCount_eq_card_true L r.1, hr]
    exact hv

/-- **Raney Upper & Lower Ballot Bounds on `terrasStopClasses (beatty32 o)`**:
for every `o ≥ 1` with `L = Nat.log 2 (3 ^ o)`:
- Upper bound: `(terrasStopClasses (beatty32 o)).card ≤ Nat.choose L o`.
- Lower bound: `Nat.choose L o ≤ L * (terrasStopClasses (beatty32 o)).card`. -/
theorem raney_ballot_bounds {o : ℕ} (ho : 1 ≤ o) :
    let L := Nat.log 2 (3 ^ o)
    Nat.choose L o ≤ L * (terrasStopClasses (beatty32 o)).card ∧
    (terrasStopClasses (beatty32 o)).card ≤ Nat.choose L o := by
  intro L
  rw [card_terrasStopClasses_beatty32_eq_ballotWords o]
  have hL : 0 < L := by have := o_le_natLog_two_three_pow o; omega
  have hpowL : 2 ^ L ≤ 3 ^ o := Nat.pow_log_le_self 2 (by positivity)
  let W := (Finset.univ : Finset (Fin L → Bool)).filter (fun v => boolWordWeight v = o)
  have hW_card : W.card = Nat.choose L o := card_weightWords_eq_choose L o
  constructor
  · let P := (Finset.univ : Finset (Fin L)) ×ˢ ballotWords L o
    have hsub : W ⊆ P.image (fun rw => cyclicShift hL rw.2 rw.1) := by
      intro v hv
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨r₀, hr₀⟩ := raney_exists_ballot_shift hL hpowL v hv
      let s : Fin L := ⟨(L - r₀.1) % L, Nat.mod_lt _ hL⟩
      refine Finset.mem_image.mpr ⟨(s, cyclicShift hL v r₀), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ s, hr₀⟩
      · rw [cyclicShift_cyclicShift]
        have hzero : (r₀.1 + s.1) % L = 0 := by
          dsimp only [s]
          rw [Nat.add_mod_mod, show r₀.1 + (L - r₀.1) = L by omega, Nat.mod_self]
        have hfin : (⟨(r₀.1 + s.1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext hzero
        rw [hfin, cyclicShift_zero]
    calc
      Nat.choose L o = W.card := hW_card.symm
      _ ≤ (P.image (fun rw => cyclicShift hL rw.2 rw.1)).card := Finset.card_le_card hsub
      _ ≤ P.card := Finset.card_image_le
      _ = L * (ballotWords L o).card := by simp [P]
  · have hsub : ballotWords L o ⊆ W := by
      intro v hv
      unfold ballotWords at hv
      rw [Finset.mem_filter] at hv
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv.2.1
    rw [← hW_card]
    exact Finset.card_le_card hsub

/-- **Two-Sided Raney Density Sandwich**:
for every `o ≥ 1` with `L = Nat.log 2 (3 ^ o)`:
`Nat.choose L o / (L * 2 ^ (L + 1)) ≤ terrasDensity (beatty32 o) ≤ Nat.choose L o / 2 ^ (L + 1)`. -/
theorem terrasDensity_raney_sandwich {o : ℕ} (ho : 1 ≤ o) :
    let L := Nat.log 2 (3 ^ o)
    (Nat.choose L o : ℝ) / ((L : ℝ) * (2 : ℝ) ^ (L + 1)) ≤ terrasDensity (beatty32 o) ∧
    terrasDensity (beatty32 o) ≤ (Nat.choose L o : ℝ) / (2 : ℝ) ^ (L + 1) := by
  intro L
  have hL : 0 < L := by have := o_le_natLog_two_three_pow o; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rcases raney_ballot_bounds ho with ⟨hlo, hhi⟩
  have hloR : (Nat.choose L o : ℝ) ≤ (L : ℝ) * ((terrasStopClasses (beatty32 o)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : ((terrasStopClasses (beatty32 o)).card : ℝ) ≤ (Nat.choose L o : ℝ) := by
    exact_mod_cast hhi
  have hb : beatty32 o = L + 1 := rfl
  unfold terrasDensity
  rw [hb] at hloR hhiR ⊢
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L + 1) := by positivity
    nlinarith
  · exact div_le_div_of_nonneg_right hhiR (by positivity)

/-- Uniform exponential decay upper bound `terrasDensity k ≤ rhoHalf ^ k` for every `k : ℕ`,
bridging to `LogDensity.card_non_coeff_stopping_exp_bound`. -/
theorem terrasDensity_le_rhoHalf_pow (k : ℕ) :
    terrasDensity k ≤ rhoHalf ^ k := by
  cases k with
  | zero =>
    rw [terrasDensity_zero, pow_zero]
    norm_num
  | succ m =>
    have hcard_le : (terrasStopClasses (m + 1)).card ≤
        ((Finset.univ : Finset (Fin (2 ^ m))).filter
          (fun r => 2 ^ m ≤ 3 ^ compOddCount m r.1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun r : Fin (2 ^ (m + 1)) => ⟨r.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩) ?_ ?_
      · intro r hr
        rw [Finset.mem_coe] at hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod_odd : compOddCount m (r.1 % 2 ^ m) = compOddCount m r.1 := compOddCount_mod m r.1
        rw [hmod_odd]
        cases m with
        | zero => simp [compOddCount]
        | succ m' =>
          unfold terrasStopClasses at hr
          rw [Finset.mem_filter] at hr
          exact hr.2.2.2 (m' + 1) (by omega) (by omega)
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_coe] at hr₁ hr₂
        have hmod : r₁.1 % 2 ^ m = r₂.1 % 2 ^ m := congrArg Fin.val heq
        have hpref : compParityVec m r₁.1 = compParityVec m r₂.1 := by
          rw [← compParityVec_mod m r₁.1, ← compParityVec_mod m r₂.1, hmod]
        have hlast : ∀ r ∈ terrasStopClasses (m + 1),
            compParityVec (m + 1) r.1 (Fin.last m) = false := by
          intro r hr
          have hev := even_last_step_of_mem_terrasStopClasses hr
          simp only [Nat.add_sub_cancel] at hev
          have hstep := compOddCount_succ_right_spec m r.1
          rw [hev] at hstep
          have hpar : compIter m r.1 % 2 = 0 := by
            by_contra hne
            simp [hne] at hstep
          simp [compParityVec, hpar]
        have hvec : compParityVec (m + 1) r₁.1 = compParityVec (m + 1) r₂.1 := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hlast r₁ hr₁, hlast r₂ hr₂]
          · intro j
            have hj := congrFun hpref j
            simpa [compParityVec] using hj
        exact (compParityVec_bijective (m + 1)).1 hvec
    have hbound := card_non_coeff_stopping_exp_bound m
    have hcardR : ((terrasStopClasses (m + 1)).card : ℝ) ≤
        (((Finset.univ : Finset (Fin (2 ^ m))).filter
          (fun r => 2 ^ m ≤ 3 ^ compOddCount m r.1)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hhalf_le : (1 : ℝ) / 2 ≤ rhoHalf := by
      unfold rhoHalf
      have hsq2 : Real.sqrt 2 < Real.sqrt 3 + 1 := by
        have h1 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
        linarith
      have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hrho_nn : 0 ≤ rhoHalf ^ m := pow_nonneg rhoHalf_pos.le m
    have h2succ : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ (2 : ℝ) m
    unfold terrasDensity
    calc
      ((terrasStopClasses (m + 1)).card : ℝ) / (2 : ℝ) ^ (m + 1)
          = ((terrasStopClasses (m + 1)).card : ℝ) / (2 : ℝ) ^ m * (1 / 2) := by
            rw [h2succ]; ring
      _ ≤ (((Finset.univ : Finset (Fin (2 ^ m))).filter
            (fun r => 2 ^ m ≤ 3 ^ compOddCount m r.1)).card : ℝ) / (2 : ℝ) ^ m * (1 / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            exact div_le_div_of_nonneg_right hcardR (by positivity)
      _ ≤ rhoHalf ^ m * (1 / 2) := mul_le_mul_of_nonneg_right hbound (by norm_num)
      _ ≤ rhoHalf ^ m * rhoHalf := mul_le_mul_of_nonneg_left hhalf_le hrho_nn
      _ = rhoHalf ^ (m + 1) := by rw [pow_succ]

end RaneyCycleLemma

/-! ### Exact Zero-Stirling Binomial-Entropy Sandwich and Shannon-Entropy Decay Limit -/

section ShannonEntropyDecayRate

/-- Binary Shannon entropy in nats: `H_e(p) = -p log p - (1 - p) log (1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

/-- Exact Terras logarithmic decay rate (in nats per step):
`terrasEntropyRate = -log 2 + H_e(log 2 / log 3) ≈ -0.034688` nats/step
(`≈ -0.050044` bits/step). -/
noncomputable def terrasEntropyRate : ℝ :=
  -Real.log 2 + binEntropy (Real.log 2 / Real.log 3)

private theorem exp_mul_binEntropy_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    Real.exp ((n : ℝ) * binEntropy p) = (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub (le_of_lt hkn)]
    field_simp [ne_of_gt hn_pos]
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; exact div_pos hnk_pos hn_pos
  have hprod_pos : 0 < p ^ k * (1 - p) ^ (n - k) := mul_pos (pow_pos hp_pos k) (pow_pos h1p_pos _)
  have hlog : Real.log ((p ^ k * (1 - p) ^ (n - k))⁻¹) = (n : ℝ) * binEntropy p := by
    rw [Real.log_inv, Real.log_mul (ne_of_gt (pow_pos hp_pos k)) (ne_of_gt (pow_pos h1p_pos _)),
      Real.log_pow, Real.log_pow]
    unfold binEntropy
    have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have hn1p : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by
      rw [h1p_eq]
      exact mul_div_cancel₀ _ (ne_of_gt hn_pos)
    calc
      -((k : ℝ) * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p))
          = -((n : ℝ) * p * Real.log p + (n : ℝ) * (1 - p) * Real.log (1 - p)) := by
            rw [hnp, hn1p]
      _ = (n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) := by ring
  rw [← hlog, Real.exp_log (inv_pos.mpr hprod_pos)]

/-- **Elementary Zero-Stirling Binomial-Entropy Sandwich**:
for every `1 ≤ k < n` with `p = k / n`,
`exp(n · H_e(p)) / (n + 1) ≤ Nat.choose n k ≤ exp(n · H_e(p))`. -/
theorem choose_binEntropy_sandwich {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    Real.exp ((n : ℝ) * binEntropy p) / ((n + 1 : ℕ) : ℝ) ≤ (Nat.choose n k : ℝ) ∧
    (Nat.choose n k : ℝ) ≤ Real.exp ((n : ℝ) * binEntropy p) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub (le_of_lt hkn)]
    field_simp [ne_of_gt hn_pos]
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; exact div_pos hnk_pos hn_pos
  have hprod_pos : 0 < p ^ k * (1 - p) ^ (n - k) := mul_pos (pow_pos hp_pos k) (pow_pos h1p_pos _)
  let T : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ)
  have hsum_one : ∑ j ∈ Finset.range (n + 1), T j = 1 := by
    have hpow := add_pow p (1 - p) n
    have hadd : p + (1 - p) = 1 := by ring
    rw [hadd, one_pow] at hpow
    exact hpow.symm
  have hT_nn : ∀ j, 0 ≤ T j := fun j => by
    dsimp only [T]
    exact mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le j) (pow_nonneg h1p_pos.le _))
      (Nat.cast_nonneg _)
  -- Step ratios: T is nondecreasing for j < k and nonincreasing for j ≥ k
  have hstep_inc : ∀ j < k, T j ≤ T (j + 1) := by
    intro j hjk
    have hjn : j < n := lt_trans hjk hkn
    have hch : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
      have h := Nat.add_one_mul_choose_eq n j
      have hsub : n - j = (n - j - 1) + 1 := by omega
      -- Standard identity: (j + 1) * C(n, j + 1) = (n - j) * C(n, j)
      have h1 := Nat.choose_succ_right_eq n j
      linarith
    have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hch
    have hsub_eq : n - j = (n - (j + 1)) + 1 := by omega
    have hpow1 : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      rw [hsub_eq, pow_succ]
    have hpow2 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hratio : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
      rw [h1p_eq]
      dsimp only [p]
      have hnat : (j + 1) * (n - k) ≤ (n - j) * k := by
        have h1 : j + 1 ≤ k := hjk
        have h2 : n - k ≤ n - j := by omega
        calc
          (j + 1) * (n - k) ≤ k * (n - j) := Nat.mul_le_mul h1 h2
          _ = (n - j) * k := mul_comm _ _
      have hnatR : ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hnat
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hnatR hn_pos.le
    have hjp1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_le : ((j + 1 : ℕ) : ℝ) * T j ≤ ((j + 1 : ℕ) : ℝ) * T (j + 1) := by
      dsimp only [T]
      rw [hpow1, hpow2]
      calc
        ((j + 1 : ℕ) : ℝ) * (p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) * (Nat.choose n j : ℝ))
            = (p ^ j * (1 - p) ^ (n - (j + 1)) * (Nat.choose n j : ℝ)) *
                (((j + 1 : ℕ) : ℝ) * (1 - p)) := by ring
        _ ≤ (p ^ j * (1 - p) ^ (n - (j + 1)) * (Nat.choose n j : ℝ)) *
                (((n - j : ℕ) : ℝ) * p) := by
              apply mul_le_mul_of_nonneg_left hratio
              exact mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _))
                (Nat.cast_nonneg _)
        _ = p ^ j * p * (1 - p) ^ (n - (j + 1)) * (((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by
              ring
        _ = p ^ j * p * (1 - p) ^ (n - (j + 1)) *
              (((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ)) := by rw [← hchR]
        _ = ((j + 1 : ℕ) : ℝ) * (p ^ j * p * (1 - p) ^ (n - (j + 1)) * (Nat.choose n (j + 1) : ℝ)) := by
              ring
    exact le_of_mul_le_mul_left hmul_le hjp1_pos
  have hstep_dec : ∀ j, k ≤ j → j < n → T (j + 1) ≤ T j := by
    intro j hkj hjn
    have hch : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
      have h1 := Nat.choose_succ_right_eq n j
      linarith
    have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hch
    have hsub_eq : n - j = (n - (j + 1)) + 1 := by omega
    have hpow1 : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      rw [hsub_eq, pow_succ]
    have hpow2 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hratio : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1p_eq]
      dsimp only [p]
      have hnat : (n - j) * k ≤ (j + 1) * (n - k) := by
        have h1 : n - j ≤ n - k := by omega
        have h2 : k ≤ j + 1 := by omega
        calc
          (n - j) * k ≤ (n - k) * (j + 1) := Nat.mul_le_mul h1 h2
          _ = (j + 1) * (n - k) := mul_comm _ _
      have hnatR : ((n - j : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hnatR hn_pos.le
    have hjp1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_le : ((j + 1 : ℕ) : ℝ) * T (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * T j := by
      dsimp only [T]
      rw [hpow1, hpow2]
      calc
        ((j + 1 : ℕ) : ℝ) * (p ^ j * p * (1 - p) ^ (n - (j + 1)) * (Nat.choose n (j + 1) : ℝ))
            = p ^ j * p * (1 - p) ^ (n - (j + 1)) *
                (((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ)) := by ring
        _ = p ^ j * p * (1 - p) ^ (n - (j + 1)) *
                (((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ)) := by rw [hchR]
        _ = (p ^ j * (1 - p) ^ (n - (j + 1)) * (Nat.choose n j : ℝ)) *
                (((n - j : ℕ) : ℝ) * p) := by ring
        _ ≤ (p ^ j * (1 - p) ^ (n - (j + 1)) * (Nat.choose n j : ℝ)) *
                (((j + 1 : ℕ) : ℝ) * (1 - p)) := by
              apply mul_le_mul_of_nonneg_left hratio
              exact mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _))
                (Nat.cast_nonneg _)
        _ = ((j + 1 : ℕ) : ℝ) *
              (p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) * (Nat.choose n j : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul_le hjp1_pos
  have hT_le_Tk : ∀ j ≤ n, T j ≤ T k := by
    intro j hjn
    by_cases hjk : j ≤ k
    · have haux : ∀ d, j + d ≤ k → T j ≤ T (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hstep_inc (j + d) (by omega))
      have heq : j + (k - j) = k := by omega
      rw [← heq]
      exact haux (k - j) (by omega)
    · have hkj : k ≤ j := by omega
      have haux : ∀ d, k + d ≤ n → T (k + d) ≤ T k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (hstep_dec (k + d) (by omega) (by omega)) (ih (by omega))
      have heq : k + (j - k) = j := by omega
      rw [← heq]
      exact haux (j - k) (by omega)
  rw [exp_mul_binEntropy_eq hk hkn]
  constructor
  · -- Lower bound: 1 = ∑ T j ≤ (n + 1) * T k
    have hsum_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * T k := by
      rw [← hsum_one]
      calc
        ∑ j ∈ Finset.range (n + 1), T j
            ≤ ∑ _j ∈ Finset.range (n + 1), T k :=
              Finset.sum_le_sum fun j hj => hT_le_Tk j (by rw [Finset.mem_range] at hj; omega)
        _ = ((n + 1 : ℕ) : ℝ) * T k := by simp
    dsimp only [T] at hsum_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    rw [inv_le_iff_one_le_mul₀' hprod_pos]
    linarith
  · -- Upper bound: T k ≤ ∑ T j = 1
    have hTk_le : T k ≤ 1 := by
      rw [← hsum_one]
      exact Finset.single_le_sum (fun j _ => hT_nn j) (Finset.mem_range.mpr (by omega))
    dsimp only [T] at hTk_le
    rw [← one_div, le_div_iff₀ hprod_pos]
    linarith

private theorem natLog_two_three_pow_bounds (o : ℕ) :
    (o : ℝ) * (Real.log 3 / Real.log 2) - 1 < (Nat.log 2 (3 ^ o) : ℝ) ∧
    (Nat.log 2 (3 ^ o) : ℝ) ≤ (o : ℝ) * (Real.log 3 / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle_nat : 2 ^ Nat.log 2 (3 ^ o) ≤ 3 ^ o := Nat.pow_log_le_self 2 (by positivity)
  have hlt_nat : 3 ^ o < 2 ^ (Nat.log 2 (3 ^ o) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (3 ^ o)
  have hle_real : ((2 : ℝ) ^ Nat.log 2 (3 ^ o)) ≤ (3 : ℝ) ^ o := by exact_mod_cast hle_nat
  have hlt_real : (3 : ℝ) ^ o < (2 : ℝ) ^ (Nat.log 2 (3 ^ o) + 1) := by exact_mod_cast hlt_nat
  have hlog_le : (Nat.log 2 (3 ^ o) : ℝ) * Real.log 2 ≤ (o : ℝ) * Real.log 3 := by
    have := Real.log_le_log (by positivity) hle_real
    rwa [Real.log_pow, Real.log_pow] at this
  have hlog_lt : (o : ℝ) * Real.log 3 < ((Nat.log 2 (3 ^ o) : ℝ) + 1) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hlt_real
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  constructor
  · have hdiv : (o : ℝ) * Real.log 3 / Real.log 2 < (Nat.log 2 (3 ^ o) : ℝ) + 1 :=
      (div_lt_iff₀ hlog2_pos).mpr hlog_lt
    have heq : (o : ℝ) * Real.log 3 / Real.log 2 = (o : ℝ) * (Real.log 3 / Real.log 2) := by ring
    linarith
  · have hdiv : (Nat.log 2 (3 ^ o) : ℝ) ≤ (o : ℝ) * Real.log 3 / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    have heq : (o : ℝ) * Real.log 3 / Real.log 2 = (o : ℝ) * (Real.log 3 / Real.log 2) := by ring
    linarith

private theorem tendsto_natLog_two_three_pow_div :
    Filter.Tendsto (fun o : ℕ => (o : ℝ) / (Nat.log 2 (3 ^ o) : ℝ))
      Filter.atTop (nhds (Real.log 2 / Real.log 3)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- First show L(o) / o → log 3 / log 2, then invert
  have hL_div : Filter.Tendsto (fun o : ℕ => (Nat.log 2 (3 ^ o) : ℝ) / (o : ℝ))
      Filter.atTop (nhds (Real.log 3 / Real.log 2)) := by
    refine tendsto_of_abs_sub_le_inv_nat (C := 1) fun o ho => ?_
    have ho_pos : (0 : ℝ) < (o : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases natLog_two_three_pow_bounds o with ⟨hlo, hhi⟩
    have hsub : (Nat.log 2 (3 ^ o) : ℝ) / (o : ℝ) - Real.log 3 / Real.log 2 =
        ((Nat.log 2 (3 ^ o) : ℝ) - (o : ℝ) * (Real.log 3 / Real.log 2)) / (o : ℝ) := by
      field_simp [ne_of_gt ho_pos]
    rw [hsub, abs_div, abs_of_pos ho_pos]
    apply div_le_div_of_nonneg_right _ ho_pos.le
    rw [abs_le]
    constructor <;> linarith
  have hinv := hL_div.inv₀ (ne_of_gt (div_pos hlog3_pos hlog2_pos))
  rw [inv_div] at hinv
  refine hinv.congr fun o => ?_
  rw [inv_div]

private theorem tendsto_L_div_L_add_one :
    Filter.Tendsto (fun o : ℕ => (Nat.log 2 (3 ^ o) : ℝ) / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_abs_sub_le_inv_nat (C := 1) fun o ho => ?_
  have hL : o ≤ Nat.log 2 (3 ^ o) := o_le_natLog_two_three_pow o
  have hL_pos : (0 : ℝ) < ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ) := by positivity
  have ho_pos : (0 : ℝ) < (o : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (Nat.log 2 (3 ^ o) : ℝ) / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ) - 1 =
      -(1 / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hL_pos]
    ring
  rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hL_pos)]
  have hle : (o : ℝ) ≤ ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : o ≤ Nat.log 2 (3 ^ o) + 1)
  exact one_div_le_one_div_of_le ho_pos hle

private theorem tendsto_log_poly_div_beatty32 :
    Filter.Tendsto
      (fun o : ℕ =>
        Real.log ((Nat.log 2 (3 ^ o) : ℝ) * ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ)) /
          ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  -- Use elementary log y ≤ 2 * √y (from log √y ≤ √y - 1) to get 0 ≤ log(L(L+1)) / (L+1) ≤ 4 / √o → 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / ε) ^ 2)
  refine ⟨max N₀ 2, fun o ho => ?_⟩
  have ho2 : 2 ≤ o := le_trans (le_max_right _ _) ho
  have hoN : N₀ ≤ o := le_trans (le_max_left _ _) ho
  have hL_ge : o ≤ Nat.log 2 (3 ^ o) := o_le_natLog_two_three_pow o
  set m : ℕ := Nat.log 2 (3 ^ o) + 1
  have hm_ge : (o : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : o ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (Nat.log 2 (3 ^ o) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_ge1 : (1 : ℝ) ≤ (Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Nat.log 2 (3 ^ o) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 (3 ^ o))
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) := Real.log_nonneg hprod_ge1
  have hlog_le : Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) ≤ 4 * Real.sqrt (m : ℝ) := by
    have hprod_le : (Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hLm : (Nat.log 2 (3 ^ o) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.log 2 (3 ^ o) ≤ m)
      nlinarith
    have h1 : Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
      calc
        Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (mul_pos hL_pos hm_pos) hprod_le
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have h2 : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hlog_sq : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have hlog_m : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]
        norm_num
      linarith
    linarith
  have hquot_le : Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) / (m : ℝ) ≤ 4 / Real.sqrt (m : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc
      Real.log ((Nat.log 2 (3 ^ o) : ℝ) * (m : ℝ)) / (m : ℝ)
          ≤ (4 * Real.sqrt (m : ℝ)) / (m : ℝ) := div_le_div_of_nonneg_right hlog_le hm_pos.le
      _ = (4 * Real.sqrt (m : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by rw [hsq]
      _ = 4 / Real.sqrt (m : ℝ) := by field_simp [ne_of_gt hsq_pos]
  have hlt_eps : 4 / Real.sqrt (m : ℝ) < ε := by
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have h4eps_lt : 4 / ε < Real.sqrt (m : ℝ) := by
      have h1 : (4 / ε) ^ 2 < (m : ℝ) := by
        have hNo : (N₀ : ℝ) ≤ (o : ℝ) := Nat.cast_le.mpr hoN
        linarith
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_iff₀ hsq_pos]
    have h3 : 4 < Real.sqrt (m : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp h4eps_lt
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hm_pos.le)]
  exact lt_of_le_of_lt hquot_le hlt_eps

/-- **Exact Shannon-Entropy Exponential Decay Rate of Terras Stopping-Time Densities**:
as `o → ∞` along the Beatty spectrum `B(o) = Nat.log 2 (3 ^ o) + 1`,
`Real.log (terrasDensity (beatty32 o)) / (beatty32 o : ℝ)` converges to
`terrasEntropyRate = -Real.log 2 - θ * Real.log θ - (1 - θ) * Real.log (1 - θ)`
where `θ = Real.log 2 / Real.log 3`. -/
theorem tendsto_log_terrasDensity_div_beatty32 :
    Filter.Tendsto
      (fun o : ℕ => Real.log (terrasDensity (beatty32 o)) / (beatty32 o : ℝ))
      Filter.atTop (nhds terrasEntropyRate) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htheta_pos : 0 < Real.log 2 / Real.log 3 := div_pos hlog2_pos hlog3_pos
  have htheta_lt1 : Real.log 2 / Real.log 3 < 1 := by
    rw [div_lt_one hlog3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hcont_H : ContinuousAt binEntropy (Real.log 2 / Real.log 3) := by
    unfold binEntropy
    refine ContinuousAt.sub ?_ ?_
    · exact ContinuousAt.mul continuousAt_id.neg (Real.continuousAt_log (ne_of_gt htheta_pos))
    · exact ContinuousAt.mul (continuousAt_const.sub continuousAt_id)
        ((Real.continuousAt_log (by linarith)).comp (continuousAt_const.sub continuousAt_id))
  have hH_tendsto :
      Filter.Tendsto (fun o : ℕ => binEntropy ((o : ℝ) / (Nat.log 2 (3 ^ o) : ℝ)))
        Filter.atTop (nhds (binEntropy (Real.log 2 / Real.log 3))) :=
    hcont_H.tendsto.comp tendsto_natLog_two_three_pow_div
  have hupper_tendsto :
      Filter.Tendsto
        (fun o : ℕ =>
          -Real.log 2 +
            ((Nat.log 2 (3 ^ o) : ℝ) / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ)) *
              binEntropy ((o : ℝ) / (Nat.log 2 (3 ^ o) : ℝ)))
        Filter.atTop (nhds terrasEntropyRate) := by
    unfold terrasEntropyRate
    have hmul := tendsto_L_div_L_add_one.mul hH_tendsto
    rw [one_mul] at hmul
    exact tendsto_const_nhds.add hmul
  have hlower_tendsto :
      Filter.Tendsto
        (fun o : ℕ =>
          -Real.log 2 +
            ((Nat.log 2 (3 ^ o) : ℝ) / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ)) *
              binEntropy ((o : ℝ) / (Nat.log 2 (3 ^ o) : ℝ)) -
            Real.log ((Nat.log 2 (3 ^ o) : ℝ) * ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ)) /
              ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ))
        Filter.atTop (nhds terrasEntropyRate) := by
    simpa using hupper_tendsto.sub tendsto_log_poly_div_beatty32
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · -- Eventually lower bound (for all o ≥ 2, so 1 ≤ o < L = Nat.log 2 (3 ^ o))
    filter_upwards [Filter.eventually_ge_atTop 2] with o ho
    set L := Nat.log 2 (3 ^ o)
    have ho_lt_L : o < L := by
      have hpow : 2 ^ (o + 1) ≤ 3 ^ o := by
        have hbase : 2 ^ (2 + 1) ≤ 3 ^ 2 := by norm_num
        have hstep : ∀ d, 2 ^ (2 + d + 1) ≤ 3 ^ (2 + d) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            calc
              2 ^ (2 + (d + 1) + 1) = 2 * 2 ^ (2 + d + 1) := by
                rw [show 2 + (d + 1) + 1 = (2 + d + 1) + 1 by omega, pow_succ']
              _ ≤ 2 * 3 ^ (2 + d) := Nat.mul_le_mul_left 2 ih
              _ ≤ 3 * 3 ^ (2 + d) := by omega
              _ = 3 ^ (2 + (d + 1)) := by
                rw [show 2 + (d + 1) = (2 + d) + 1 by omega, pow_succ']
        have heq : 2 + (o - 2) = o := by omega
        rw [← heq]
        exact hstep (o - 2)
      have := Nat.le_log_of_pow_le (by norm_num) hpow
      omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (Nat.choose L o : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt ho_lt_L))
    have hraney := (terrasDensity_raney_sandwich (by omega : 1 ≤ o)).1
    have hent := (choose_binEntropy_sandwich (by omega : 1 ≤ o) ho_lt_L).1
    have htd_pos : 0 < terrasDensity (beatty32 o) := terrasDensity_pos_of_isBeatty32 o
    have hcomb :
        Real.exp ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ))) /
            ((L : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L + 1)) ≤
          terrasDensity (beatty32 o) := by
      calc
        Real.exp ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ))) /
            ((L : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L + 1))
            = (Real.exp ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ))) / ((L + 1 : ℕ) : ℝ)) /
                ((L : ℝ) * (2 : ℝ) ^ (L + 1)) := by ring
        _ ≤ (Nat.choose L o : ℝ) / ((L : ℝ) * (2 : ℝ) ^ (L + 1)) :=
            div_le_div_of_nonneg_right hent (by positivity)
        _ ≤ terrasDensity (beatty32 o) := hraney
    have hlog := Real.log_le_log (by positivity) hcomb
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hL1_pos.le
    have hb : (beatty32 o : ℝ) = ((L + 1 : ℕ) : ℝ) := rfl
    rw [hb]
    have hrew :
        ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ)) -
          (Real.log ((L : ℝ) * ((L + 1 : ℕ) : ℝ)) + ((L + 1 : ℕ) : ℝ) * Real.log 2)) /
            ((L + 1 : ℕ) : ℝ) =
        -Real.log 2 + ((L : ℝ) / ((L + 1 : ℕ) : ℝ)) * binEntropy ((o : ℝ) / (L : ℝ)) -
          Real.log ((L : ℝ) * ((L + 1 : ℕ) : ℝ)) / ((L + 1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hL1_pos]
      ring
    linarith
  · -- Eventually upper bound (for all o ≥ 2)
    filter_upwards [Filter.eventually_ge_atTop 2] with o ho
    set L := Nat.log 2 (3 ^ o)
    have ho_lt_L : o < L := by
      have hpow : 2 ^ (o + 1) ≤ 3 ^ o := by
        have hbase : 2 ^ (2 + 1) ≤ 3 ^ 2 := by norm_num
        have hstep : ∀ d, 2 ^ (2 + d + 1) ≤ 3 ^ (2 + d) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            calc
              2 ^ (2 + (d + 1) + 1) = 2 * 2 ^ (2 + d + 1) := by
                rw [show 2 + (d + 1) + 1 = (2 + d + 1) + 1 by omega, pow_succ']
              _ ≤ 2 * 3 ^ (2 + d) := Nat.mul_le_mul_left 2 ih
              _ ≤ 3 * 3 ^ (2 + d) := by omega
              _ = 3 ^ (2 + (d + 1)) := by
                rw [show 2 + (d + 1) = (2 + d) + 1 by omega, pow_succ']
        have heq : 2 + (o - 2) = o := by omega
        rw [← heq]
        exact hstep (o - 2)
      have := Nat.le_log_of_pow_le (by norm_num) hpow
      omega
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hraney := (terrasDensity_raney_sandwich (by omega : 1 ≤ o)).2
    have hent := (choose_binEntropy_sandwich (by omega : 1 ≤ o) ho_lt_L).2
    have htd_pos : 0 < terrasDensity (beatty32 o) := terrasDensity_pos_of_isBeatty32 o
    have hcomb :
        terrasDensity (beatty32 o) ≤
          Real.exp ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ))) / (2 : ℝ) ^ (L + 1) :=
      le_trans hraney (div_le_div_of_nonneg_right hent (by positivity))
    have hlog := Real.log_le_log htd_pos hcomb
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hL1_pos.le
    have hb : (beatty32 o : ℝ) = ((L + 1 : ℕ) : ℝ) := rfl
    rw [hb]
    have hrew :
        ((L : ℝ) * binEntropy ((o : ℝ) / (L : ℝ)) - ((L + 1 : ℕ) : ℝ) * Real.log 2) /
            ((L + 1 : ℕ) : ℝ) =
        -Real.log 2 + ((L : ℝ) / ((L + 1 : ℕ) : ℝ)) * binEntropy ((o : ℝ) / (L : ℝ)) := by
      field_simp [ne_of_gt hL1_pos]
      ring
    linarith

end ShannonEntropyDecayRate

end

