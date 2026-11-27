module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.Terras
public import Collatz.LogDensity
public import Collatz.ExtremalOrbitsAndTotalStoppingTime
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Exact Syracuse–Compressed–Standard Renewal Duality, General-`p` Geometric Renewal Theory, & The Unconditional Collatz Inspection Paradox

Establishes the complete deterministic, algebraic, finite `2`-adic cylinder, and unconditional
`4.82×`-past-Terras renewal theory of the Collatz / Syracuse process:

1. **Part 1 — Exact Pure-`ℕ` Deterministic Syracuse–Compressed–Standard Renewal Duality**:
   - Exact renewal count `syrRenewalCount t n` (largest `k` with `syracuseExpSum k n ≤ t`),
     renewal indicator `syrHitsHeight t n`, age `syrAge t n`, overshoot `syrOvershoot t n`,
     and straddling `2`-adic valuation `syrStraddleVal t n = syrAge t n + syrOvershoot t n`.
   - Exact deterministic compressed duality (`syracuseExpSum k n ≤ t ↔ k + 1 ≤ compOddCount (t + 1) n`,
     `syrRenewalCount t n = compOddCount (t + 1) n - 1`, `syrHitsHeight t n ↔ Odd (compIter t n)`),
     exact uncompressed duality (`syracuseExpSum k n ≤ t ↔ k + 1 ≤ stdOddCount (t + k + 1) n`),
     and disjoint compressed-parity characterizations of `syrAge t n` and `syrOvershoot t n`.
2. **Part 2 — Exact General-`p` Geometric Renewal Theory & Closed-Form Inspection Paradox**:
   - For ANY real `p > 1`, exact finite-sum closed forms for Blackwell renewal mass `(p - 1) / p`,
     binomial renewal count `Bin(t, (p - 1)/p)` mean & variance, truncated-geometric age
     `E[A_t] = (1 - p^{-t}) / (p - 1)` and exact variance, exact shift duality `min(R_t, M) = 1 + A_{M - 1}`,
     exact general-`p` Inspection Paradox mean `(p + 1) / (p - 1) - (1 / (p - 1)) * p^{-t}`
     (ratio `(p + 1) / p`: `3/2×` for Collatz `p = 2`, `4/3×` for `p = 3`), and exact variance
     inflation `(2 p - (2 t (p - 1) + p - 1) p^{-t} - p^{-2 t}) / (p - 1)^2`
     (at `p = 2`: `4 - (2 t + 1) 2^{-t} - 2^{-2 t} → 4 = 2 · Var(v_1)`).
3. **Part 3 — Exact Zero-Error `2`-Adic Cylinder Renewal & Independence on `OddRes(t + 1)`**:
   - Exact finite-cylinder Blackwell renewal (`1 / 2`), exact binomial renewal count (`C(t, k) / 2^t`),
     exact truncated-geometric age, exact joint age–overshoot independence on `OddRes(t + M + 1)`,
     and exact closed-form straddling mean & variance converging exponentially to `3 - 2^{-t}` and
     `4 - (2 t + 1) 2^{-t} - 2^{-2 t}`.
4. **Part 4 — Unconditional `4.82×`-Past-Terras Renewal Laws & Collatz Inspection Paradox on `[1, X]`**:
   - Transported via `CollatzMultiBlockTV` (`0 < c < 1 / log(4/3)`):
     * Unconditional Collatz Blackwell Renewal Theorem (`probOddIcc X (syrHitsHeight t) → 1 / 2`
       with superpolynomial `O((log X)^{-A})` error),
     * Unconditional Elementary Renewal LLN (`syrRenewalCount t_X n / t_X → 1 / 2` in probability),
     * Unconditional Joint Age–Overshoot Independence Law (`→ 2^{-(a+1)} · 2^{-r}`),
     * Unconditional Collatz Inspection Paradox (`E[min(syrStraddleVal t_X n, M_X)] → 3` vs `2`
       and `Var[min(syrStraddleVal t_X n, M_X)] → 4` vs `2`).
5. **Part 5 — Master Capstone (`collatz_renewal_and_inspection_paradox_master`)**.
-/

@[expose] public section

/-! ## §1. Exact Pure-`ℕ` Deterministic Syracuse–Compressed–Standard Renewal Duality -/

section DeterministicRenewalDuality

/-- Exact bridge between `LogDensity.syracuseVals` list sum and `Core.syracuseExpSum`. -/
theorem syracuseVals_sum_eq_expSum (k n : ℕ) :
    (syracuseVals k n).sum = syracuseExpSum k n := by
  induction k with
  | zero => simp [syracuseVals, syracuseExpSum]
  | succ k ih =>
    rw [syracuseVals_sum_succ, syracuseExpSum, ih]

/-- Renewal count `N_t(n)`: largest Syracuse index `k` with cumulative `2`-adic valuation
`syracuseExpSum k n ≤ t`. -/
def syrRenewalCount (t n : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun k => syracuseExpSum k n ≤ t)).card - 1

/-- Renewal indicator at height `t`: there exists `k ≥ 1` with `syracuseExpSum k n = t`. -/
def syrHitsHeight (t n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ syracuseExpSum k n = t

/-- Current age (backward recurrence time) `A_t(n) = t - S_{N_t(n)}(n)` at height `t`. -/
def syrAge (t n : ℕ) : ℕ :=
  t - syracuseExpSum (syrRenewalCount t n) n

/-- Residual overshoot (forward recurrence time) `R_t(n) = S_{N_t(n) + 1}(n) - t` at height `t`. -/
def syrOvershoot (t n : ℕ) : ℕ :=
  syracuseExpSum (syrRenewalCount t n + 1) n - t

/-- Straddling `2`-adic valuation `v_{N_t(n) + 1}(n) = A_t(n) + R_t(n)` covering height `t`. -/
def syrStraddleVal (t n : ℕ) : ℕ :=
  syrAge t n + syrOvershoot t n

/-! ### 1.1 Exact Monotonicity & Characterization of `syrRenewalCount`, `syrAge`, `syrOvershoot`, `syrStraddleVal` -/

theorem syrRenewalCount_spec {t n : ℕ} (hodd : Odd n) :
    syracuseExpSum (syrRenewalCount t n) n ≤ t ∧
    t < syracuseExpSum (syrRenewalCount t n + 1) n := by
  have hmono : StrictMono (fun k => syracuseExpSum k n) := syracuseExpSum_strictMono_of_odd hodd
  have h0 : syracuseExpSum 0 n ≤ t := by simp [syracuseExpSum]
  have hgt_top : t < syracuseExpSum (t + 1) n := by
    have := syracuseExpSum_ge_of_odd hodd (t + 1)
    omega
  set S : Finset ℕ := (Finset.range (t + 1)).filter (fun k => syracuseExpSum k n ≤ t)
  have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), h0⟩
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
  have hS_eq : S = Finset.range S.card := by
    -- Downward-closed subset of `Finset.range (t + 1)` equals `Finset.range S.card`!
    have hdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_le⟩
      rw [Finset.mem_range] at hb_lt
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), le_trans (hmono.monotone hab) hb_le⟩
    have hsub : ∀ m : ℕ, (∀ k < m, k ∈ S) ∨ (∃ k < m, k ∉ S) := fun m => by
      by_cases h : ∀ k < m, k ∈ S
      · exact Or.inl h
      · right
        by_contra hnone
        apply h
        intro k hk
        by_contra hnot
        exact hnone ⟨k, hk, hnot⟩
    -- Prove by strong induction that `S = Finset.range (S.max' + 1)`
    have hne : S.Nonempty := ⟨0, h0mem⟩
    set M := S.max' hne
    have hS_range : S = Finset.range (M + 1) := by
      ext k
      rw [Finset.mem_range]
      constructor
      · intro hk
        have hle := Finset.le_max' S k hk
        omega
      · intro hk
        exact hdown k M (by omega) (Finset.max'_mem S hne)
    have hcard : S.card = M + 1 := by rw [hS_range, Finset.card_range]
    rw [hcard, hS_range]
  have hS_mem : ∀ k : ℕ, k ∈ S ↔ k < S.card := fun k => by
    conv_lhs => rw [hS_eq]
    exact Finset.mem_range
  have hN_in : syrRenewalCount t n ∈ S := by
    change S.card - 1 ∈ S
    rw [hS_mem]
    omega
  have hN1_not : syrRenewalCount t n + 1 ∉ S := by
    change S.card - 1 + 1 ∉ S
    rw [hS_mem]
    omega
  refine ⟨(Finset.mem_filter.mp hN_in).2, ?_⟩
  by_contra hle
  have hle' : syracuseExpSum (syrRenewalCount t n + 1) n ≤ t := Nat.le_of_not_lt hle
  have hlt_top : syrRenewalCount t n + 1 < t + 1 := by
    have hge := syracuseExpSum_ge_of_odd hodd (syrRenewalCount t n + 1)
    omega
  exact hN1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_top, hle'⟩)

theorem le_syrRenewalCount_iff {t n k : ℕ} (hodd : Odd n) :
    k ≤ syrRenewalCount t n ↔ syracuseExpSum k n ≤ t := by
  have hmono := syracuseExpSum_strictMono_of_odd hodd
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  constructor
  · intro hk
    exact le_trans (hmono.monotone hk) hle
  · intro hS
    by_contra hnot
    have hk_ge : syrRenewalCount t n + 1 ≤ k := by omega
    have := le_trans (hmono.monotone hk_ge) hS
    omega

theorem syrRenewalCount_eq_iff {t n k : ℕ} (hodd : Odd n) :
    syrRenewalCount t n = k ↔ syracuseExpSum k n ≤ t ∧ t < syracuseExpSum (k + 1) n := by
  constructor
  · rintro rfl; exact syrRenewalCount_spec hodd
  · rintro ⟨hle, hgt⟩
    have h1 : k ≤ syrRenewalCount t n := (le_syrRenewalCount_iff hodd).mpr hle
    have h2 : ¬ (k + 1 ≤ syrRenewalCount t n) := fun h => by
      have := (le_syrRenewalCount_iff hodd).mp h
      omega
    omega

theorem syrRenewalCount_le (t n : ℕ) : syrRenewalCount t n ≤ t := by
  unfold syrRenewalCount
  have hle : ((Finset.range (t + 1)).filter (fun k => syracuseExpSum k n ≤ t)).card ≤
      (Finset.range (t + 1)).card := Finset.card_filter_le _ _
  rw [Finset.card_range] at hle
  omega

theorem syrStraddleVal_eq_syracuseVal {t n : ℕ} (hodd : Odd n) :
    syrStraddleVal t n = syracuseVal (syracuseIter (syrRenewalCount t n) n) ∧
    1 ≤ syrOvershoot t n ∧
    syrAge t n ≤ t := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  unfold syrStraddleVal syrAge syrOvershoot
  have hstep : syracuseExpSum (syrRenewalCount t n + 1) n =
      syracuseExpSum (syrRenewalCount t n) n + syracuseVal (syracuseIter (syrRenewalCount t n) n) :=
    rfl
  omega

/-! ### 1.2 Exact One-Step Compressed & Standard Synchronization Between Syracuse Renewals -/

private theorem compIter_two_pow_mul_ren (k m : ℕ) : compIter k (2 ^ k * m) = m := by
  induction k with
  | zero => simp [compIter_zero]
  | succ k ih =>
    rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega)]
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact ih

private theorem compIter_two_pow_mul_lt_even {k r m : ℕ} (hr : r < k) :
    compIter r (2 ^ k * m) % 2 = 0 := by
  have hsplit : k = r + (k - r) := by omega
  have hpow : 2 ^ k * m = 2 ^ r * (2 ^ (k - r) * m) := by
    conv_lhs => rw [hsplit, pow_add]
    ring
  rw [hpow, compIter_two_pow_mul_ren]
  have hge1 : 1 ≤ k - r := by omega
  have h2dvd : 2 ∣ 2 ^ (k - r) := by
    obtain ⟨d, hd⟩ : ∃ d, k - r = d + 1 := ⟨k - r - 1, by omega⟩
    rw [hd, pow_succ']
    exact ⟨2 ^ d, rfl⟩
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, mul_assoc]
  exact Nat.mul_mod_right 2 (q * m)

private theorem compOddCount_two_pow_mul_le {k r m : ℕ} (hr : r ≤ k) :
    compOddCount r (2 ^ k * m) = 0 := by
  induction r generalizing k with
  | zero => simp [compOddCount]
  | succ r ih =>
    have hk1 : 1 ≤ k := by omega
    have hev : (2 ^ k * m) % 2 = 0 := by
      have := compIter_two_pow_mul_lt_even (k := k) (r := 0) (m := m) (by omega)
      simpa [compIter_zero] using this
    rw [compOddCount]
    simp only [hev, ↓reduceIte, zero_add, compStep_even hev]
    have hdiv : 2 ^ k * m / 2 = 2 ^ (k - 1) * m := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv]
    exact ih (by omega)

theorem compOddCount_add (j l n : ℕ) :
    compOddCount (j + l) n = compOddCount j n + compOddCount l (compIter j n) := by
  induction j generalizing n with
  | zero => simp [compOddCount, compIter_zero]
  | succ j ih =>
    rw [Nat.succ_add, compOddCount, compOddCount, compIter_succ, ih (compStep n)]
    omega

theorem compOddCount_mono {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    compOddCount j n ≤ compOddCount k n := by
  have hsplit : k = j + (k - j) := by omega
  rw [hsplit, compOddCount_add]
  omega

theorem compOddCount_eq_card_odd (L n : ℕ) :
    compOddCount L n = ((Finset.range L).filter (fun j => Odd (compIter j n))).card := by
  induction L with
  | zero => simp [compOddCount]
  | succ L ih =>
    rw [show L + 1 = L + 1 from rfl, compOddCount_add L 1 n, ih, Finset.range_add_one,
        Finset.filter_insert]
    have hnot : L ∉ Finset.range L := by simp
    have h1 : compOddCount 1 (compIter L n) = if Odd (compIter L n) then 1 else 0 := by
      unfold compOddCount
      simp only [compOddCount, add_zero]
      by_cases hodd : Odd (compIter L n)
      · have hm : compIter L n % 2 = 1 := Nat.odd_iff.mp hodd
        simp [hodd, hm]
      · have hm : compIter L n % 2 = 0 := by
          have := Nat.not_odd_iff_even.mp hodd
          exact Nat.even_iff.mp this
        simp [hodd, hm]
    rw [h1]
    by_cases hodd : Odd (compIter L n)
    · simp only [hodd, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    · simp [hodd]

private theorem compIter_one_syracuse {n : ℕ} (hodd : Odd n) :
    compIter (syracuseVal n) n = syracuseStep n ∧
    (∀ r, 1 ≤ r → r < syracuseVal n → compIter r n % 2 = 0) ∧
    compOddCount (syracuseVal n) n = 1 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have ha1 : 1 ≤ syracuseVal n := syracuseVal_pos hmod
  have hfac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 := syracuseVal_mul_syracuseStep n
  set a : ℕ := syracuseVal n
  have ha_eq : (a - 1) + 1 = a := by omega
  have hstep : compStep n = 2 ^ (a - 1) * syracuseStep n := by
    rw [compStep_odd hmod, ← hfac]
    have hfac' : 2 ^ a * syracuseStep n = 2 * (2 ^ (a - 1) * syracuseStep n) := by
      conv_lhs => rw [← ha_eq, pow_succ', mul_assoc]
    rw [hfac', Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← ha_eq, compIter_succ, hstep, compIter_two_pow_mul_ren]
  · intro r hr1 hrlt
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [← hr_eq, compIter_succ, hstep]
    exact compIter_two_pow_mul_lt_even (by omega)
  · rw [← ha_eq, compOddCount]
    simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hstep]
    rw [compOddCount_two_pow_mul_le le_rfl]

/-- Exact compressed-Collatz synchronization at Syracuse renewal heights:
`compIter (syracuseExpSum k n) n = syracuseIter k n` and `compOddCount (syracuseExpSum k n) n = k`. -/
theorem compIter_and_oddCount_syracuseExpSum {n : ℕ} (hodd : Odd n) (k : ℕ) :
    compIter (syracuseExpSum k n) n = syracuseIter k n ∧
    compOddCount (syracuseExpSum k n) n = k := by
  induction k with
  | zero => simp [syracuseExpSum, compIter_zero, syracuseIter_zero, compOddCount]
  | succ k ih =>
    have hodd_k : Odd (syracuseIter k n) :=
      Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
    have hone := compIter_one_syracuse hodd_k
    rw [syracuseExpSum]
    constructor
    · rw [add_comm, compIter_add, ih.1, syracuseIter_succ']
      exact hone.1
    · rw [compOddCount_add, ih.1, ih.2, hone.2.2]

private theorem compIter_between_syracuse {n k t : ℕ} (hodd : Odd n)
    (hle : syracuseExpSum k n ≤ t) (hlt : t < syracuseExpSum (k + 1) n) :
    compOddCount (t + 1) n = k + 1 ∧
    (t = syracuseExpSum k n → Odd (compIter t n)) ∧
    (syracuseExpSum k n < t → compIter t n % 2 = 0) := by
  have hodd_k : Odd (syracuseIter k n) :=
    Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
  have hmod_k : syracuseIter k n % 2 = 1 := Nat.odd_iff.mp hodd_k
  have hsync := compIter_and_oddCount_syracuseExpSum hodd k
  have hone := compIter_one_syracuse hodd_k
  set s := syracuseExpSum k n
  set d := t - s
  have ht_eq : t = s + d := by omega
  have hd_lt : d < syracuseVal (syracuseIter k n) := by
    have : syracuseExpSum (k + 1) n = s + syracuseVal (syracuseIter k n) := rfl
    omega
  have hcomp_t : compIter t n = compIter d (syracuseIter k n) := by
    rw [ht_eq, add_comm s d, compIter_add, hsync.1]
  have hodd_cnt : compOddCount (t + 1) n = k + 1 := by
    rw [show t + 1 = s + (d + 1) by omega, compOddCount_add, hsync.1, hsync.2]
    rw [compOddCount]
    simp only [hmod_k, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have ha1 : 1 ≤ syracuseVal (syracuseIter k n) := syracuseVal_pos hmod_k
    have hfac := syracuseVal_mul_syracuseStep (syracuseIter k n)
    set a := syracuseVal (syracuseIter k n)
    have hstep : compStep (syracuseIter k n) = 2 ^ (a - 1) * syracuseStep (syracuseIter k n) := by
      rw [compStep_odd hmod_k, ← hfac]
      have hfac' : 2 ^ a * syracuseStep (syracuseIter k n) =
          2 * (2 ^ (a - 1) * syracuseStep (syracuseIter k n)) := by
        have ha_eq : (a - 1) + 1 = a := by omega
        conv_lhs => rw [← ha_eq, pow_succ', mul_assoc]
      rw [hfac', Nat.mul_div_cancel_left _ (by decide)]
    rw [hstep, compOddCount_two_pow_mul_le (by omega)]
  refine ⟨hodd_cnt, ?_, ?_⟩
  · intro hts
    rw [hts, hsync.1]
    exact hodd_k
  · intro hgt
    rw [hcomp_t]
    exact hone.2.1 d (by omega) hd_lt

/-- **Exact Compressed Renewal Duality (`syracuseExpSum_le_iff_compOddCount`)**:
For EVERY odd `n ≥ 1` and ALL `k, t : ℕ`,
`syracuseExpSum k n ≤ t ↔ k + 1 ≤ compOddCount (t + 1) n`! -/
theorem syracuseExpSum_le_iff_compOddCount {n k t : ℕ} (hodd : Odd n) :
    syracuseExpSum k n ≤ t ↔ k + 1 ≤ compOddCount (t + 1) n := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  have hcnt := (compIter_between_syracuse hodd hle hgt).1
  rw [hcnt, Nat.add_le_add_iff_right]
  exact (le_syrRenewalCount_iff hodd).symm

/-- **Exact Compressed Renewal Count Formula (`syrRenewalCount_eq_compOddCount_sub_one`)**:
For EVERY odd `n ≥ 1` and EVERY `t : ℕ`,
`syrRenewalCount t n = compOddCount (t + 1) n - 1 = #{1 ≤ j ≤ t : Odd (compIter j n)}`. -/
theorem syrRenewalCount_eq_compOddCount_sub_one {t n : ℕ} (hodd : Odd n) :
    syrRenewalCount t n = compOddCount (t + 1) n - 1 ∧
    syrRenewalCount t n = ((Finset.Icc 1 t).filter (fun j => Odd (compIter j n))).card := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  have hcnt := (compIter_between_syracuse hodd hle hgt).1
  have h1 : syrRenewalCount t n = compOddCount (t + 1) n - 1 := by omega
  have h2 : compOddCount (t + 1) n =
      1 + ((Finset.Icc 1 t).filter (fun j => Odd (compIter j n))).card := by
    rw [compOddCount_eq_card_odd]
    have hsplit : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 t := by simp
    rw [hsplit, Finset.filter_insert]
    simp only [compIter_zero, hodd, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    omega
  exact ⟨h1, by omega⟩

/-- **Exact Renewal Indicator Equivalence (`syrHitsHeight_iff_odd_compIter`)**:
For EVERY odd `n ≥ 1` and EVERY `t ≥ 1`, `syrHitsHeight t n ↔ Odd (compIter t n)`. -/
theorem syrHitsHeight_iff_odd_compIter {t n : ℕ} (hodd : Odd n) (ht : 1 ≤ t) :
    syrHitsHeight t n ↔ Odd (compIter t n) := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  have hbet := compIter_between_syracuse hodd hle hgt
  constructor
  · rintro ⟨k, hk1, hSk⟩
    have hkeq : syrRenewalCount t n = k :=
      (syrRenewalCount_eq_iff hodd).mpr ⟨le_of_eq hSk, by
        rw [← hSk]; exact syracuseExpSum_strictMono_of_odd hodd (Nat.lt_succ_self k)⟩
    rw [← hkeq] at hSk
    exact hbet.2.1 hSk.symm
  · intro hodd_t
    have hnot_lt : ¬ (syracuseExpSum (syrRenewalCount t n) n < t) := by
      intro hlt
      have hev := hbet.2.2 hlt
      have hmod := Nat.odd_iff.mp hodd_t
      omega
    have heq : syracuseExpSum (syrRenewalCount t n) n = t := by omega
    have hN1 : 1 ≤ syrRenewalCount t n := by
      by_contra h0
      have hN0 : syrRenewalCount t n = 0 := by omega
      rw [hN0, syracuseExpSum] at heq
      omega
    exact ⟨syrRenewalCount t n, hN1, heq⟩

/-! ### 1.3 Exact Uncompressed Standard-Collatz Renewal Duality (`[BI2]` Catch #1!) -/

private theorem stdOddCount_add (j l n : ℕ) :
    stdOddCount (j + l) n = stdOddCount j n + stdOddCount l (collatzIter j n) := by
  induction j generalizing n with
  | zero => simp [stdOddCount, collatzIter_zero]
  | succ j ih =>
    rw [Nat.succ_add, stdOddCount, stdOddCount, collatzIter_succ, ih (collatzStep n)]
    omega

private theorem stdOddCount_mono {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    stdOddCount j n ≤ stdOddCount k n := by
  have hsplit : k = j + (k - j) := by omega
  rw [hsplit, stdOddCount_add]
  omega

private theorem collatzIter_two_pow_mul_ren (k m : ℕ) : collatzIter k (2 ^ k * m) = m := by
  induction k with
  | zero => simp [collatzIter_zero]
  | succ k ih =>
    rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_even (by omega),
        Nat.mul_div_cancel_left _ (by decide)]
    exact ih

private theorem stdOddCount_two_pow_mul_le {k r m : ℕ} (hr : r ≤ k) :
    stdOddCount r (2 ^ k * m) = 0 := by
  induction r generalizing k with
  | zero => simp [stdOddCount]
  | succ r ih =>
    have hk1 : 1 ≤ k := by omega
    have hev : (2 ^ k * m) % 2 = 0 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, pow_succ', mul_assoc]
      omega
    rw [stdOddCount]
    simp only [show (2 ^ k * m) % 2 ≠ 1 by omega, ↓reduceIte, zero_add, collatzStep_even hev]
    have hdiv : 2 ^ k * m / 2 = 2 ^ (k - 1) * m := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv]
    exact ih (by omega)

private theorem collatzIter_and_stdOddCount_one_syracuse {n : ℕ} (hodd : Odd n) :
    collatzIter (syracuseVal n + 1) n = syracuseStep n ∧
    stdOddCount (syracuseVal n + 1) n = 1 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hfac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 := syracuseVal_mul_syracuseStep n
  have hstep : collatzStep n = 2 ^ syracuseVal n * syracuseStep n := by
    rw [collatzStep_odd hmod, hfac]
  constructor
  · rw [collatzIter_succ, hstep, collatzIter_two_pow_mul_ren]
  · rw [stdOddCount]
    simp only [hmod, ↓reduceIte, hstep, stdOddCount_two_pow_mul_le le_rfl]

theorem collatzIter_and_stdOddCount_syracuseExpSum {n : ℕ} (hodd : Odd n) (k : ℕ) :
    collatzIter (k + syracuseExpSum k n) n = syracuseIter k n ∧
    stdOddCount (k + syracuseExpSum k n) n = k ∧
    stdOddCount (k + syracuseExpSum k n + 1) n = k + 1 := by
  have hcore : collatzIter (k + syracuseExpSum k n) n = syracuseIter k n ∧
      stdOddCount (k + syracuseExpSum k n) n = k := by
    induction k with
    | zero => simp [syracuseExpSum, collatzIter_zero, syracuseIter_zero, stdOddCount]
    | succ k ih =>
      have hodd_k : Odd (syracuseIter k n) :=
        Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hodd) k)
      have hone := collatzIter_and_stdOddCount_one_syracuse hodd_k
      rw [syracuseExpSum, show k + 1 + (syracuseExpSum k n + syracuseVal (syracuseIter k n)) =
        (k + syracuseExpSum k n) + (syracuseVal (syracuseIter k n) + 1) by omega]
      constructor
      · rw [add_comm, collatzIter_add, ih.1, syracuseIter_succ']
        exact hone.1
      · rw [stdOddCount_add, ih.1, ih.2, hone.2]
  refine ⟨hcore.1, hcore.2, ?_⟩
  rw [stdOddCount_add, hcore.1, hcore.2]
  have hmod_k : syracuseIter k n % 2 = 1 := syracuseIter_mod_two (Nat.odd_iff.mp hodd) k
  simp [stdOddCount, hmod_k]

/-- **Exact Standard-Collatz Odd-Count Threshold (`le_stdOddCount_iff_syracuseExpSum`)**:
For EVERY odd `n ≥ 1` and ALL `k, L : ℕ`,
`k + 1 ≤ stdOddCount L n ↔ k + syracuseExpSum k n + 1 ≤ L`. -/
theorem le_stdOddCount_iff_syracuseExpSum {n k L : ℕ} (hodd : Odd n) :
    k + 1 ≤ stdOddCount L n ↔ k + syracuseExpSum k n + 1 ≤ L := by
  have hsync := collatzIter_and_stdOddCount_syracuseExpSum hodd k
  constructor
  · intro hge
    by_contra hlt
    have hL_le : L ≤ k + syracuseExpSum k n := by omega
    have hmono := stdOddCount_mono hL_le n
    rw [hsync.2.1] at hmono
    omega
  · intro hle
    have hmono := stdOddCount_mono hle n
    rw [hsync.2.2] at hmono
    exact hmono

/-- **Exact Uncompressed Standard-Collatz Renewal Duality (`syracuseExpSum_le_iff_stdOddCount`,
`[BI2]` Catch #1)**:
For EVERY odd `n ≥ 1` and ALL `k, t : ℕ`,
`syracuseExpSum k n ≤ t ↔ k + 1 ≤ stdOddCount (t + k + 1) n`! -/
theorem syracuseExpSum_le_iff_stdOddCount {n k t : ℕ} (hodd : Odd n) :
    syracuseExpSum k n ≤ t ↔ k + 1 ≤ stdOddCount (t + k + 1) n := by
  rw [le_stdOddCount_iff_syracuseExpSum hodd]
  omega

/-- Explicit `[BI2]` Catch #1 witness showing naive `stdOddCount (t + k) n ≥ k` fails at
`n = 1, k = 1, t = 1` (`S_1(1) = 2 > 1`, yet `stdOddCount 2 1 = 1`), while exact `+ 1` duality holds. -/
theorem syr_stdOddCount_catch1_witness :
    syracuseExpSum 1 1 = 2 ∧ stdOddCount 2 1 = 1 ∧ stdOddCount 3 1 = 1 := by
  decide

/-! ### 1.4 Disjoint Compressed-Parity Characterizations of `syrAge` and `syrOvershoot` -/

/-- Exact compressed-parity characterization of zero renewals (`syrAge t n = t`):
depends strictly on `compIter j n % 2` for `j ∈ {1, ..., t}`. -/
theorem syrAge_eq_self_iff {t n : ℕ} (hodd : Odd n) :
    syrAge t n = t ↔ ∀ j ∈ Finset.Icc 1 t, compIter j n % 2 = 0 := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  have hcnt := (syrRenewalCount_eq_compOddCount_sub_one (t := t) hodd).2
  unfold syrAge
  constructor
  · intro hage j hj
    have hS0 : syracuseExpSum (syrRenewalCount t n) n = 0 := by omega
    have hN0 : syrRenewalCount t n = 0 := by
      have := syracuseExpSum_ge_of_odd hodd (syrRenewalCount t n)
      omega
    rw [hN0] at hcnt
    have hemp : (Finset.Icc 1 t).filter (fun i => Odd (compIter i n)) = ∅ :=
      Finset.card_eq_zero.mp hcnt.symm
    have hnot : j ∉ (Finset.Icc 1 t).filter (fun i => Odd (compIter i n)) := by
      rw [hemp]; simp
    have hnot_odd : ¬ Odd (compIter j n) := fun ho => hnot (Finset.mem_filter.mpr ⟨hj, ho⟩)
    exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot_odd)
  · intro hall
    have hemp : (Finset.Icc 1 t).filter (fun i => Odd (compIter i n)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hj, ho⟩
      have hev := hall j hj
      have hmod := Nat.odd_iff.mp ho
      omega
    rw [hemp, Finset.card_empty] at hcnt
    rw [hcnt, syracuseExpSum, Nat.sub_zero]

/-- Exact compressed-parity characterization of `syrAge t n = a` for `a < t`:
`compIter (t - a) n` is odd and `compIter j n` is even for all `j ∈ (t - a, t]`. -/
theorem syrAge_eq_lt_iff {t a n : ℕ} (hodd : Odd n) (ha : a < t) :
    syrAge t n = a ↔
      compIter (t - a) n % 2 = 1 ∧ ∀ j ∈ Finset.Ioc (t - a) t, compIter j n % 2 = 0 := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  have hbet := compIter_between_syracuse hodd hle hgt
  unfold syrAge
  constructor
  · intro hage
    have hS_eq : syracuseExpSum (syrRenewalCount t n) n = t - a := by omega
    refine ⟨?_, ?_⟩
    · rw [← hS_eq]
      have hsync := (compIter_and_oddCount_syracuseExpSum hodd (syrRenewalCount t n)).1
      rw [hsync]
      exact syracuseIter_mod_two (Nat.odd_iff.mp hodd) _
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      exact (compIter_between_syracuse hodd (k := syrRenewalCount t n) (t := j)
        (by omega) (by omega)).2.2 (by omega)
  · rintro ⟨hodd_ta, hall_ev⟩
    have hta_pos : 1 ≤ t - a := by omega
    have hhit : syrHitsHeight (t - a) n :=
      (syrHitsHeight_iff_odd_compIter hodd hta_pos).mpr (Nat.odd_iff.mpr hodd_ta)
    rcases hhit with ⟨k, _, hSk⟩
    have hN_ge : k ≤ syrRenewalCount t n := (le_syrRenewalCount_iff hodd).mpr (by omega)
    have hS_le : t - a ≤ syracuseExpSum (syrRenewalCount t n) n := by
      rw [← hSk]; exact (syracuseExpSum_strictMono_of_odd hodd).monotone hN_ge
    have hS_eq : syracuseExpSum (syrRenewalCount t n) n = t - a := by
      by_contra hne
      have hlt_S : t - a < syracuseExpSum (syrRenewalCount t n) n := by omega
      have hev := hall_ev (syracuseExpSum (syrRenewalCount t n) n)
        (Finset.mem_Ioc.mpr ⟨hlt_S, hle⟩)
      have hsync := (compIter_and_oddCount_syracuseExpSum hodd (syrRenewalCount t n)).1
      rw [hsync] at hev
      have hmod := syracuseIter_mod_two (Nat.odd_iff.mp hodd) (syrRenewalCount t n)
      omega
    omega

/-- Exact compressed-parity characterization of `syrOvershoot t n = r` (`1 ≤ r`):
depends strictly on the FUTURE block `compIter j n % 2` for `j ∈ {t + 1, ..., t + r}`! -/
theorem syrOvershoot_eq_iff {t r n : ℕ} (hodd : Odd n) (hr : 1 ≤ r) :
    syrOvershoot t n = r ↔
      (∀ j ∈ Finset.Ico (t + 1) (t + r), compIter j n % 2 = 0) ∧ compIter (t + r) n % 2 = 1 := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  unfold syrOvershoot
  constructor
  · intro hov
    have hS1 : syracuseExpSum (syrRenewalCount t n + 1) n = t + r := by omega
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact (compIter_between_syracuse hodd (k := syrRenewalCount t n) (t := j)
        (by omega) (by omega)).2.2 (by omega)
    · rw [← hS1]
      have hsync := (compIter_and_oddCount_syracuseExpSum hodd (syrRenewalCount t n + 1)).1
      rw [hsync]
      exact syracuseIter_mod_two (Nat.odd_iff.mp hodd) _
  · rintro ⟨hall_ev, hodd_tr⟩
    have htr_pos : 1 ≤ t + r := by omega
    have hhit : syrHitsHeight (t + r) n :=
      (syrHitsHeight_iff_odd_compIter hodd htr_pos).mpr (Nat.odd_iff.mpr hodd_tr)
    rcases hhit with ⟨k, _, hSk⟩
    have hk_gt : syrRenewalCount t n < k := by
      by_contra hle_k
      have hmono := (syracuseExpSum_strictMono_of_odd hodd).monotone (show k ≤ syrRenewalCount t n by omega)
      omega
    have hS1_le : syracuseExpSum (syrRenewalCount t n + 1) n ≤ t + r := by
      rw [← hSk]
      exact (syracuseExpSum_strictMono_of_odd hodd).monotone (by omega)
    have hS1_eq : syracuseExpSum (syrRenewalCount t n + 1) n = t + r := by
      by_contra hne
      have hlt_S1 : syracuseExpSum (syrRenewalCount t n + 1) n < t + r := by omega
      have hev := hall_ev (syracuseExpSum (syrRenewalCount t n + 1) n)
        (Finset.mem_Ico.mpr ⟨hgt, hlt_S1⟩)
      have hsync := (compIter_and_oddCount_syracuseExpSum hodd (syrRenewalCount t n + 1)).1
      rw [hsync] at hev
      have hmod := syracuseIter_mod_two (Nat.odd_iff.mp hodd) (syrRenewalCount t n + 1)
      omega
    omega

/-- Exact compressed-parity characterization of tail overshoot `M ≤ syrOvershoot t n`:
`compIter j n` is even for all `j ∈ [t + 1, t + M)`. -/
theorem syrOvershoot_ge_iff {t M n : ℕ} (hodd : Odd n) :
    M ≤ syrOvershoot t n ↔ ∀ j ∈ Finset.Ico (t + 1) (t + M), compIter j n % 2 = 0 := by
  have ⟨hle, hgt⟩ := syrRenewalCount_spec (t := t) hodd
  unfold syrOvershoot
  constructor
  · intro hge j hj
    rw [Finset.mem_Ico] at hj
    exact (compIter_between_syracuse hodd (k := syrRenewalCount t n) (t := j)
      (by omega) (by omega)).2.2 (by omega)
  · intro hall
    by_contra hlt
    have hS1_lt : syracuseExpSum (syrRenewalCount t n + 1) n < t + M := by omega
    have hev := hall (syracuseExpSum (syrRenewalCount t n + 1) n)
      (Finset.mem_Ico.mpr ⟨hgt, hS1_lt⟩)
    have hsync := (compIter_and_oddCount_syracuseExpSum hodd (syrRenewalCount t n + 1)).1
    rw [hsync] at hev
    have hmod := syracuseIter_mod_two (Nat.odd_iff.mp hodd) (syrRenewalCount t n + 1)
    omega

end DeterministicRenewalDuality

/-! ## §2. Exact General-`p` Geometric Renewal Theory & Closed-Form Inspection Paradox -/

section GeneralPGeometricRenewal

/-- Exact finite-sum Blackwell renewal mass `u_p(t) = ∑_{k=1}^t C(t-1, k-1) q^k (1 - q)^{t - k}`
for a geometric inter-arrival law with parameter `q = (p - 1) / p` (`p > 1`). -/
noncomputable def geomRenMass (p : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 t,
    (Nat.choose (t - 1) (k - 1) : ℝ) * ((p - 1) / p) ^ k * (1 / p) ^ (t - k)

/-- Exact binomial renewal count PMF `Bin(t, (p - 1)/p)` at `k`. -/
noncomputable def geomBinomPMF (p : ℝ) (t k : ℕ) : ℝ :=
  (Nat.choose t k : ℝ) * ((p - 1) / p) ^ k * (1 / p) ^ (t - k)

/-- Exact truncated-geometric age PMF `ℙ(A_t = a)` for parameter `p > 1`:
`((p - 1)/p) · p^{-a}` for `0 ≤ a < t`, `p^{-t}` for `a = t`, `0` otherwise. -/
noncomputable def geomAgePMF (p : ℝ) (t a : ℕ) : ℝ :=
  if a < t then ((p - 1) / p) * p⁻¹ ^ a else if a = t then p⁻¹ ^ t else 0

/-- Exact memoryless geometric overshoot PMF `ℙ(R_t = r) = ((p - 1)/p) · p^{-(r - 1)}` (`r ≥ 1`). -/
noncomputable def geomOvershootPMF (p : ℝ) (r : ℕ) : ℝ :=
  if 1 ≤ r then ((p - 1) / p) * p⁻¹ ^ (r - 1) else 0

/-- Exact truncated overshoot PMF `ℙ(min(R_t, M) = r)` on `{1, ..., M}` (`M ≥ 1`). -/
noncomputable def geomTruncOvershootPMF (p : ℝ) (M r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r < M then ((p - 1) / p) * p⁻¹ ^ (r - 1)
  else if r = M ∧ 1 ≤ M then p⁻¹ ^ (M - 1)
  else 0

/-- Exact closed-form mean of `A_t`: `(1 - p^{-t}) / (p - 1)`. -/
noncomputable def geomAgeMean (p : ℝ) (t : ℕ) : ℝ :=
  (1 - p⁻¹ ^ t) / (p - 1)

/-- Exact closed-form variance of `A_t`:
`(p - (2 t (p - 1) + p - 1) p^{-t} - p^{-2 t}) / (p - 1)^2`. -/
noncomputable def geomAgeVar (p : ℝ) (t : ℕ) : ℝ :=
  (p - (2 * (t : ℝ) * (p - 1) + p - 1) * p⁻¹ ^ t - p⁻¹ ^ (2 * t)) / (p - 1) ^ 2

/-! ### 2.1 Exact Blackwell Renewal Mass & Binomial Renewal Count Moments -/

/-- **Exact General-`p` Blackwell Renewal Mass (`geomRenMass_eq`)**:
For EVERY `p > 1` and EVERY `t ≥ 1`, `u_p(t) = (p - 1) / p` identically (`1 / 2` for Collatz `p = 2`). -/
theorem geomRenMass_eq {p : ℝ} (hp : 1 < p) {t : ℕ} (ht : 1 ≤ t) :
    geomRenMass p t = (p - 1) / p := by
  have hp0 : p ≠ 0 := by linarith
  unfold geomRenMass
  have hbij :
      ∑ k ∈ Finset.Icc 1 t,
        (Nat.choose (t - 1) (k - 1) : ℝ) * ((p - 1) / p) ^ k * (1 / p) ^ (t - k) =
      ((p - 1) / p) * ∑ j ∈ Finset.range t,
        ((p - 1) / p) ^ j * (1 / p) ^ ((t - 1) - j) * (Nat.choose (t - 1) j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_eq : k = (k - 1) + 1 := by omega
      have hsub : t - k = (t - 1) - (k - 1) := by omega
      have hpow : ((p - 1) / p) ^ k = ((p - 1) / p) * ((p - 1) / p) ^ (k - 1) := by
        conv_lhs => rw [hk_eq, pow_succ']
      rw [hsub, hpow]
      ring
  rw [hbij]
  have hr : Finset.range t = Finset.range ((t - 1) + 1) := by congr 1; omega
  rw [hr, ← add_pow]
  have hsum : (p - 1) / p + 1 / p = 1 := by field_simp; ring
  rw [hsum, one_pow, mul_one]

theorem geomBinomPMF_sum_one {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), geomBinomPMF p t k = 1 := by
  have hp0 : p ≠ 0 := by linarith
  have hrew : ∑ k ∈ Finset.range (t + 1), geomBinomPMF p t k =
      ∑ k ∈ Finset.range (t + 1), ((p - 1) / p) ^ k * (1 / p) ^ (t - k) * (Nat.choose t k : ℝ) :=
    Finset.sum_congr rfl fun k _ => by unfold geomBinomPMF; ring
  rw [hrew, ← add_pow]
  have hsum : (p - 1) / p + 1 / p = 1 := by field_simp; ring
  rw [hsum, one_pow]

theorem geomBinomPMF_mean {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (k : ℝ) * geomBinomPMF p t k = (t : ℝ) * ((p - 1) / p) := by
  cases t with
  | zero => simp [geomBinomPMF]
  | succ t =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (t + 1),
        ((j + 1 : ℕ) : ℝ) * geomBinomPMF p (t + 1) (j + 1) =
        ((t + 1 : ℕ) : ℝ) * ((p - 1) / p) * geomBinomPMF p t j := by
      intro j _
      unfold geomBinomPMF
      have hch : (j + 1) * Nat.choose (t + 1) (j + 1) = (t + 1) * Nat.choose t j := by
        have := Nat.add_one_mul_choose_eq t j
        linarith
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (t + 1) (j + 1) : ℝ) =
          ((t + 1 : ℕ) : ℝ) * (Nat.choose t j : ℝ) := by exact_mod_cast hch
      have hsub : t + 1 - (j + 1) = t - j := by omega
      rw [hsub, pow_succ']
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (t + 1) (j + 1) : ℝ) *
              (((p - 1) / p) * ((p - 1) / p) ^ j) * (1 / p) ^ (t - j))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (t + 1) (j + 1) : ℝ)) *
              ((p - 1) / p) * ((p - 1) / p) ^ j * (1 / p) ^ (t - j) := by ring
        _ = (((t + 1 : ℕ) : ℝ) * (Nat.choose t j : ℝ)) *
              ((p - 1) / p) * ((p - 1) / p) ^ j * (1 / p) ^ (t - j) := by rw [hchR]
        _ = ((t + 1 : ℕ) : ℝ) * ((p - 1) / p) *
              ((Nat.choose t j : ℝ) * ((p - 1) / p) ^ j * (1 / p) ^ (t - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomBinomPMF_sum_one hp, mul_one]

theorem geomBinomPMF_var {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
      ((k : ℝ) - (t : ℝ) * ((p - 1) / p)) ^ 2 * geomBinomPMF p t k =
    (t : ℝ) * (p - 1) / p ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hfall : ∑ k ∈ Finset.range (t + 1), (k : ℝ) * ((k : ℝ) - 1) * geomBinomPMF p t k =
      (t : ℝ) * ((t : ℝ) - 1) * ((p - 1) / p) ^ 2 := by
    match t with
    | 0 => simp [geomBinomPMF]
    | 1 => simp [Finset.sum_range_succ, geomBinomPMF]
    | t + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, zero_add,
        sub_self, mul_zero]
      have hterm : ∀ j ∈ Finset.range (t + 1),
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * geomBinomPMF p (t + 2) (j + 2) =
          ((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * ((p - 1) / p) ^ 2 *
            geomBinomPMF p t j := by
        intro j _
        unfold geomBinomPMF
        have hch1 : (j + 2) * Nat.choose (t + 2) (j + 2) = (t + 2) * Nat.choose (t + 1) (j + 1) := by
          have := Nat.add_one_mul_choose_eq (t + 1) (j + 1); linarith
        have hch2 : (j + 1) * Nat.choose (t + 1) (j + 1) = (t + 1) * Nat.choose t j := by
          have := Nat.add_one_mul_choose_eq t j; linarith
        have hch : (j + 2) * (j + 1) * Nat.choose (t + 2) (j + 2) =
            (t + 2) * (t + 1) * Nat.choose t j := by
          calc (j + 2) * (j + 1) * Nat.choose (t + 2) (j + 2)
              = (j + 1) * ((j + 2) * Nat.choose (t + 2) (j + 2)) := by ring
            _ = (j + 1) * ((t + 2) * Nat.choose (t + 1) (j + 1)) := by rw [hch1]
            _ = (t + 2) * ((j + 1) * Nat.choose (t + 1) (j + 1)) := by ring
            _ = (t + 2) * ((t + 1) * Nat.choose t j) := by rw [hch2]
            _ = (t + 2) * (t + 1) * Nat.choose t j := by ring
        have hchR : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
              (Nat.choose (t + 2) (j + 2) : ℝ) =
            ((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * (Nat.choose t j : ℝ) := by
          have hR : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (Nat.choose (t + 2) (j + 2) : ℝ) =
              ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * (Nat.choose t j : ℝ) := by exact_mod_cast hch
          have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          have ht1 : (((t + 2 : ℕ) : ℝ) - 1) = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hj1, ht1]; exact hR
        have hsub : t + 2 - (j + 2) = t - j := by omega
        rw [hsub, pow_add]
        calc ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
                ((Nat.choose (t + 2) (j + 2) : ℝ) *
                  (((p - 1) / p) ^ j * ((p - 1) / p) ^ 2) * (1 / p) ^ (t - j))
            = (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose (t + 2) (j + 2) : ℝ)) *
                ((p - 1) / p) ^ 2 * ((p - 1) / p) ^ j * (1 / p) ^ (t - j) := by ring
          _ = (((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * (Nat.choose t j : ℝ)) *
                ((p - 1) / p) ^ 2 * ((p - 1) / p) ^ j * (1 / p) ^ (t - j) := by rw [hchR]
          _ = ((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * ((p - 1) / p) ^ 2 *
                ((Nat.choose t j : ℝ) * ((p - 1) / p) ^ j * (1 / p) ^ (t - j)) := by ring
      have hterm' : ∀ j ∈ Finset.range (t + 1),
          ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 1 - 1) * geomBinomPMF p (t + 2) (j + 1 + 1) =
          ((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * ((p - 1) / p) ^ 2 *
            geomBinomPMF p t j := fun j hj => by
        have h := hterm j hj
        have h1 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 1 + 1 := by push_cast; ring
        rw [← h1]
        exact h
      rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum, geomBinomPMF_sum_one hp, mul_one]
      push_cast; ring
  set μ : ℝ := (t : ℝ) * ((p - 1) / p)
  have hexp : ∀ k ∈ Finset.range (t + 1),
      ((k : ℝ) - μ) ^ 2 * geomBinomPMF p t k =
      ((k : ℝ) * ((k : ℝ) - 1) * geomBinomPMF p t k) +
      (1 - 2 * μ) * ((k : ℝ) * geomBinomPMF p t k) +
      μ ^ 2 * geomBinomPMF p t k := fun k _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hfall, geomBinomPMF_mean hp, geomBinomPMF_sum_one hp]
  dsimp only [μ]
  field_simp
  ring

/-! ### 2.2 Exact Telescoping Age Law, Shift Duality `min(R_t, M) = 1 + A_{M - 1}`, & General-`p` Inspection Paradox -/

/-- Exact 1-step telescoping law for ANY observable `g : ℕ → ℝ` under `geomAgePMF p t`. -/
theorem geomAgePMF_succ_sum {p : ℝ} (hp : 1 < p) (t : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ Finset.range (t + 2), g a * geomAgePMF p (t + 1) a =
      (∑ a ∈ Finset.range (t + 1), g a * geomAgePMF p t a) +
      (g (t + 1) - g t) * p⁻¹ ^ (t + 1) := by
  have hp0 : p ≠ 0 := by linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hprefix : ∑ a ∈ Finset.range t, g a * geomAgePMF p (t + 1) a =
      ∑ a ∈ Finset.range t, g a * geomAgePMF p t a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    unfold geomAgePMF
    simp [ha, show a < t + 1 by omega]
  rw [hprefix]
  have hAt : geomAgePMF p (t + 1) t = ((p - 1) / p) * p⁻¹ ^ t := by
    unfold geomAgePMF; simp
  have hAt1 : geomAgePMF p (t + 1) (t + 1) = p⁻¹ ^ (t + 1) := by
    unfold geomAgePMF; simp
  have hBt : geomAgePMF p t t = p⁻¹ ^ t := by
    unfold geomAgePMF; simp
  rw [hAt, hAt1, hBt, pow_succ]
  field_simp
  ring

theorem geomAgePMF_sum_one {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ a ∈ Finset.range (t + 1), geomAgePMF p t a = 1 := by
  induction t with
  | zero => simp [geomAgePMF]
  | succ t ih =>
    have h := geomAgePMF_succ_sum hp t (fun _ => (1 : ℝ))
    simp only [one_mul, sub_self, zero_mul, add_zero] at h
    rw [h, ih]

/-- **Exact General-`p` Age Mean (`geomAgePMF_mean`)**:
`𝔼[A_t] = (1 - p^{-t}) / (p - 1)` for EVERY `p > 1` and EVERY `t : ℕ`. -/
theorem geomAgePMF_mean {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ a ∈ Finset.range (t + 1), (a : ℝ) * geomAgePMF p t a = geomAgeMean p t := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  induction t with
  | zero => simp [geomAgePMF, geomAgeMean]
  | succ t ih =>
    rw [geomAgePMF_succ_sum hp t (fun a => (a : ℝ)), ih]
    unfold geomAgeMean
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Exact second moment of `A_t`:
`𝔼[A_t^2] = (p + 1 - (2 t (p - 1) + p + 1) p^{-t}) / (p - 1)^2`. -/
theorem geomAgePMF_second_moment {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ a ∈ Finset.range (t + 1), (a : ℝ) ^ 2 * geomAgePMF p t a =
      (p + 1 - (2 * (t : ℝ) * (p - 1) + p + 1) * p⁻¹ ^ t) / (p - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  induction t with
  | zero =>
    simp [geomAgePMF]
  | succ t ih =>
    rw [geomAgePMF_succ_sum hp t (fun a => (a : ℝ) ^ 2), ih]
    push_cast
    simp only [pow_succ, inv_eq_one_div]
    field_simp
    ring

/-- **Exact General-`p` Age Variance (`geomAgePMF_var`)**:
`Var(A_t) = (p - (2 t (p - 1) + p - 1) p^{-t} - p^{-2 t}) / (p - 1)^2`. -/
theorem geomAgePMF_var {p : ℝ} (hp : 1 < p) (t : ℕ) :
    ∑ a ∈ Finset.range (t + 1), ((a : ℝ) - geomAgeMean p t) ^ 2 * geomAgePMF p t a =
      geomAgeVar p t := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hexp : ∀ a ∈ Finset.range (t + 1),
      ((a : ℝ) - geomAgeMean p t) ^ 2 * geomAgePMF p t a =
      (a : ℝ) ^ 2 * geomAgePMF p t a -
      2 * geomAgeMean p t * ((a : ℝ) * geomAgePMF p t a) +
      (geomAgeMean p t) ^ 2 * geomAgePMF p t a := fun a _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, geomAgePMF_second_moment hp, geomAgePMF_mean hp,
      geomAgePMF_sum_one hp]
  unfold geomAgeMean geomAgeVar
  have hpow2 : p⁻¹ ^ (2 * t) = (p⁻¹ ^ t) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow2]
  field_simp
  ring

/-- **Exact Shift Duality `min(R_t, M) = 1 + A_{M - 1}` (`geomTruncOvershoot_eq_shift_age`)**. -/
theorem geomTruncOvershoot_eq_shift_age (p : ℝ) {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    geomTruncOvershootPMF p M (a + 1) = geomAgePMF p (M - 1) a := by
  unfold geomTruncOvershootPMF geomAgePMF
  by_cases h1 : a < M - 1
  · have hlt : a + 1 < M := by omega
    simp [h1, hlt]
  · by_cases h2 : a = M - 1
    · have heq : a + 1 = M := by omega
      simp [h2, hM]
    · have hgt : ¬ (a + 1 < M) ∧ a + 1 ≠ M := by omega
      simp [h1, h2, hgt.1, hgt.2]

theorem geomTruncOvershoot_sum_one {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Finset.Icc 1 M, geomTruncOvershootPMF p M r = 1 := by
  have hbij : ∑ r ∈ Finset.Icc 1 M, geomTruncOvershootPMF p M r =
      ∑ a ∈ Finset.range ((M - 1) + 1), geomAgePMF p (M - 1) a := by
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro a ha; rw [Finset.mem_range] at ha
      exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq]
      exact geomTruncOvershoot_eq_shift_age p hM (r - 1)
  rw [hbij, geomAgePMF_sum_one hp]

theorem geomTruncOvershoot_mean {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Finset.Icc 1 M, (r : ℝ) * geomTruncOvershootPMF p M r =
      1 + geomAgeMean p (M - 1) := by
  have hbij : ∑ r ∈ Finset.Icc 1 M, (r : ℝ) * geomTruncOvershootPMF p M r =
      ∑ a ∈ Finset.range ((M - 1) + 1), ((a : ℝ) + 1) * geomAgePMF p (M - 1) a := by
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro a ha; rw [Finset.mem_range] at ha
      exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      have hr_eq : r = (r - 1) + 1 := by omega
      have hcast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hr_eq
      rw [hcast]
      conv_lhs => arg 2; rw [hr_eq]
      rw [geomTruncOvershoot_eq_shift_age p hM (r - 1)]
  rw [hbij]
  have hsplit : ∑ a ∈ Finset.range ((M - 1) + 1), ((a : ℝ) + 1) * geomAgePMF p (M - 1) a =
      (∑ a ∈ Finset.range ((M - 1) + 1), (a : ℝ) * geomAgePMF p (M - 1) a) +
      (∑ a ∈ Finset.range ((M - 1) + 1), geomAgePMF p (M - 1) a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, geomAgePMF_mean hp, geomAgePMF_sum_one hp]
  ring

theorem geomTruncOvershoot_var {p : ℝ} (hp : 1 < p) {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Finset.Icc 1 M,
      ((r : ℝ) - (1 + geomAgeMean p (M - 1))) ^ 2 * geomTruncOvershootPMF p M r =
      geomAgeVar p (M - 1) := by
  have hbij :
      ∑ r ∈ Finset.Icc 1 M,
        ((r : ℝ) - (1 + geomAgeMean p (M - 1))) ^ 2 * geomTruncOvershootPMF p M r =
      ∑ a ∈ Finset.range ((M - 1) + 1),
        ((a : ℝ) - geomAgeMean p (M - 1)) ^ 2 * geomAgePMF p (M - 1) a := by
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro a ha; rw [Finset.mem_range] at ha
      exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      have hr_eq : r = (r - 1) + 1 := by omega
      have hcast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hr_eq
      rw [hcast]
      conv_lhs => arg 2; rw [hr_eq]
      rw [geomTruncOvershoot_eq_shift_age p hM (r - 1)]
      ring
  rw [hbij, geomAgePMF_var hp]

/-- **Exact General-`p` Joint Age + Truncated-Overshoot Inspection Paradox Mean & Variance
(`geomStraddle_mean_and_var`, `[BI2]` Catches #2 & #3!)**:
Under the independent product law `geomAgePMF p t a * geomTruncOvershootPMF p M r` (`p > 1, M ≥ 1`):
1. Exact mean: `(p + 1) / (p - 1) - (p^{-t} + p^{-(M - 1)}) / (p - 1)`,
2. Exact variance: `geomAgeVar p t + geomAgeVar p (M - 1)`,
3. Exact `M → ∞` limits:
   - Mean `→ (p + 1) / (p - 1) - (1 / (p - 1)) * p^{-t}` (strictly increasing in `t` from
     `p / (p - 1)` to `(p + 1) / (p - 1)`, ratio `(p + 1) / p`: `3/2×` at `p = 2`, `4/3×` at `p = 3`!),
   - Variance `→ (2 * p - (2 * t * (p - 1) + p - 1) * p^{-t} - p^{-2 t}) / (p - 1)^2`
     (at `p = 2`: `4 - (2 t + 1) 2^{-t} - 2^{-2 t} → 4 = 2 * Var(v_1)`!). -/
theorem geomStraddle_mean_and_var {p : ℝ} (hp : 1 < p) (t : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    let μA := geomAgeMean p t
    let μR := 1 + geomAgeMean p (M - 1)
    (∑ a ∈ Finset.range (t + 1), ∑ r ∈ Finset.Icc 1 M,
      ((a : ℝ) + (r : ℝ)) * (geomAgePMF p t a * geomTruncOvershootPMF p M r) =
      (p + 1) / (p - 1) - (p⁻¹ ^ t + p⁻¹ ^ (M - 1)) / (p - 1)) ∧
    (∑ a ∈ Finset.range (t + 1), ∑ r ∈ Finset.Icc 1 M,
      (((a : ℝ) + (r : ℝ)) - (μA + μR)) ^ 2 * (geomAgePMF p t a * geomTruncOvershootPMF p M r) =
      geomAgeVar p t + geomAgeVar p (M - 1)) := by
  dsimp only
  have hp1 : p - 1 ≠ 0 := by linarith
  set μA := geomAgeMean p t
  set μR := 1 + geomAgeMean p (M - 1)
  constructor
  · have hsplit :
        ∑ a ∈ Finset.range (t + 1), ∑ r ∈ Finset.Icc 1 M,
          ((a : ℝ) + (r : ℝ)) * (geomAgePMF p t a * geomTruncOvershootPMF p M r) =
        (∑ a ∈ Finset.range (t + 1), (a : ℝ) * geomAgePMF p t a) *
          (∑ r ∈ Finset.Icc 1 M, geomTruncOvershootPMF p M r) +
        (∑ a ∈ Finset.range (t + 1), geomAgePMF p t a) *
          (∑ r ∈ Finset.Icc 1 M, (r : ℝ) * geomTruncOvershootPMF p M r) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit, geomAgePMF_mean hp, geomTruncOvershoot_sum_one hp hM,
        geomAgePMF_sum_one hp, geomTruncOvershoot_mean hp hM]
    unfold geomAgeMean
    field_simp
    ring
  · have hzeroA : ∑ a ∈ Finset.range (t + 1), ((a : ℝ) - μA) * geomAgePMF p t a = 0 := by
      have h := Finset.sum_congr (s₁ := Finset.range (t + 1)) rfl
        (f := fun a => ((a : ℝ) - μA) * geomAgePMF p t a)
        (g := fun a => (a : ℝ) * geomAgePMF p t a - μA * geomAgePMF p t a)
        (fun a _ => by ring)
      rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, geomAgePMF_mean hp, geomAgePMF_sum_one hp]
      dsimp only [μA]; ring
    have hsplit :
        ∑ a ∈ Finset.range (t + 1), ∑ r ∈ Finset.Icc 1 M,
          (((a : ℝ) + (r : ℝ)) - (μA + μR)) ^ 2 * (geomAgePMF p t a * geomTruncOvershootPMF p M r) =
        (∑ a ∈ Finset.range (t + 1), ((a : ℝ) - μA) ^ 2 * geomAgePMF p t a) *
          (∑ r ∈ Finset.Icc 1 M, geomTruncOvershootPMF p M r) +
        2 * (∑ a ∈ Finset.range (t + 1), ((a : ℝ) - μA) * geomAgePMF p t a) *
          (∑ r ∈ Finset.Icc 1 M, ((r : ℝ) - μR) * geomTruncOvershootPMF p M r) +
        (∑ a ∈ Finset.range (t + 1), geomAgePMF p t a) *
          (∑ r ∈ Finset.Icc 1 M, ((r : ℝ) - μR) ^ 2 * geomTruncOvershootPMF p M r) := by
      rw [Finset.mul_sum (a := 2), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit, hzeroA, geomAgePMF_var hp, geomTruncOvershoot_sum_one hp hM,
        geomAgePMF_sum_one hp, geomTruncOvershoot_var hp hM]
    ring

/-- Exact `M → ∞` asymptotic limits for general-`p` Inspection Paradox mean & variance. -/
theorem geomStraddle_tendsto_limits {p : ℝ} (hp : 1 < p) (t : ℕ) :
    Filter.Tendsto
      (fun M : ℕ => (p + 1) / (p - 1) - (p⁻¹ ^ t + p⁻¹ ^ (M - 1)) / (p - 1))
      Filter.atTop
      (nhds ((p + 1) / (p - 1) - (1 / (p - 1)) * p⁻¹ ^ t)) ∧
    Filter.Tendsto
      (fun M : ℕ => geomAgeVar p t + geomAgeVar p (M - 1))
      Filter.atTop
      (nhds ((2 * p - (2 * (t : ℝ) * (p - 1) + p - 1) * p⁻¹ ^ t - p⁻¹ ^ (2 * t)) / (p - 1) ^ 2)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hinv_nn : 0 ≤ p⁻¹ := by positivity
  have hinv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hpow0 : Filter.Tendsto (fun n : ℕ => p⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  have hpow_shift : Filter.Tendsto (fun M : ℕ => p⁻¹ ^ (M - 1)) Filter.atTop (nhds 0) :=
    hpow0.comp (Filter.tendsto_sub_atTop_nat 1)
  have hpow2_shift : Filter.Tendsto (fun M : ℕ => p⁻¹ ^ (2 * (M - 1))) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun M : ℕ => (p⁻¹ ^ (M - 1)) ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
      hpow_shift.pow 2
    have hrew : (fun M : ℕ => (p⁻¹ ^ (M - 1)) ^ 2) = fun M : ℕ => p⁻¹ ^ (2 * (M - 1)) := by
      funext M; rw [← pow_mul, mul_comm]
    rw [hrew] at h2
    simpa using h2
  have hnpow0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p⁻¹ ^ n) Filter.atTop (nhds 0) := by
    have hinv_nat : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun n : ℕ => (4 / (p - 1) ^ 2) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have hmul := (tendsto_const_nhds (x := 4 / (p - 1) ^ 2)).mul hinv_nat
      have hrew : (fun n : ℕ => 4 / (p - 1) ^ 2 * ((n : ℝ))⁻¹) =
          fun n : ℕ => (4 / (p - 1) ^ 2) / (n : ℝ) := by
        funext n; ring
      rw [hrew] at hmul
      simpa using hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hinv_nn n))
      ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbin : ((n : ℝ) * ((n : ℝ) - 1) / 2) * (p - 1) ^ 2 ≤ p ^ n := by
      have h1 : p = 1 + (p - 1) := by ring
      have hge2 : (Nat.choose n 2 : ℝ) * (p - 1) ^ 2 ≤ (1 + (p - 1)) ^ n := by
        rw [add_pow]
        have hsingle := Finset.single_le_sum (f := fun k => (1 : ℝ) ^ k * (p - 1) ^ (n - k) * (Nat.choose n k : ℝ))
          (fun k _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _))
          (show n - 2 ∈ Finset.range (n + 1) by rw [Finset.mem_range]; omega)
        have hsub : n - (n - 2) = 2 := by omega
        have hch_symm : Nat.choose n (n - 2) = Nat.choose n 2 := Nat.choose_symm (by omega)
        rw [hsub, hch_symm, one_pow, one_mul, mul_comm] at hsingle
        exact hsingle
      have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat : 2 * Nat.choose n 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hR : 2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
        linarith
      rw [← h1, hch2] at hge2
      exact hge2
    have hhalf_n : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hpn_ge : ((n : ℝ) ^ 2 * (p - 1) ^ 2) / 4 ≤ p ^ n := by
      have := mul_le_mul_of_nonneg_right hhalf_n (sq_nonneg (p - 1))
      linarith
    have hpn_pos : 0 < p ^ n := pow_pos hp0 n
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hpn_pos hn_pos]
    have hsq_pos : 0 < (p - 1) ^ 2 := sq_pos_of_ne_zero hp1
    have hmul : (n : ℝ) ^ 2 * (p - 1) ^ 2 ≤ 4 * p ^ n := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hsq_pos)
    have hl : (n : ℝ) ^ 2 * (p - 1) ^ 2 / (p - 1) ^ 2 = (n : ℝ) * (n : ℝ) := by
      field_simp
    have hr : 4 * p ^ n / (p - 1) ^ 2 = 4 / (p - 1) ^ 2 * p ^ n := by ring
    linarith
  have hnpow_shift : Filter.Tendsto (fun M : ℕ => ((M - 1 : ℕ) : ℝ) * p⁻¹ ^ (M - 1)) Filter.atTop (nhds 0) :=
    hnpow0.comp (Filter.tendsto_sub_atTop_nat 1)
  constructor
  · have hlim : Filter.Tendsto
        (fun M : ℕ => (p + 1) / (p - 1) - (p⁻¹ ^ t + p⁻¹ ^ (M - 1)) / (p - 1))
        Filter.atTop
        (nhds ((p + 1) / (p - 1) - (p⁻¹ ^ t + 0) / (p - 1))) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.add hpow_shift).div_const (p - 1))
    have hsimp : (p + 1) / (p - 1) - (p⁻¹ ^ t + 0) / (p - 1) =
        (p + 1) / (p - 1) - (1 / (p - 1)) * p⁻¹ ^ t := by ring
    rwa [hsimp] at hlim
  · have hvarM : Filter.Tendsto (fun M : ℕ => geomAgeVar p (M - 1))
        Filter.atTop (nhds (p / (p - 1) ^ 2)) := by
      have hrew : (fun M : ℕ => geomAgeVar p (M - 1)) =
          fun M : ℕ =>
            (p - (2 * (p - 1) * (((M - 1 : ℕ) : ℝ) * p⁻¹ ^ (M - 1)) +
              (p - 1) * p⁻¹ ^ (M - 1)) - p⁻¹ ^ (2 * (M - 1))) / (p - 1) ^ 2 := by
        funext M; unfold geomAgeVar; ring
      rw [hrew]
      have hlim : Filter.Tendsto
          (fun M : ℕ =>
            (p - (2 * (p - 1) * (((M - 1 : ℕ) : ℝ) * p⁻¹ ^ (M - 1)) +
              (p - 1) * p⁻¹ ^ (M - 1)) - p⁻¹ ^ (2 * (M - 1))) / (p - 1) ^ 2)
          Filter.atTop
          (nhds ((p - (2 * (p - 1) * 0 + (p - 1) * 0) - 0) / (p - 1) ^ 2)) :=
        ((tendsto_const_nhds.sub
          ((tendsto_const_nhds.mul hnpow_shift).add (tendsto_const_nhds.mul hpow_shift))).sub
          hpow2_shift).div_const ((p - 1) ^ 2)
      simpa using hlim
    have hsum := (tendsto_const_nhds (x := geomAgeVar p t)).add hvarM
    have htarget : geomAgeVar p t + p / (p - 1) ^ 2 =
        (2 * p - (2 * (t : ℝ) * (p - 1) + p - 1) * p⁻¹ ^ t - p⁻¹ ^ (2 * t)) / (p - 1) ^ 2 := by
      unfold geomAgeVar; field_simp; ring
    rwa [htarget] at hsum

/-- **Exact Collatz `p = 2` Specialization of the Inspection Paradox (`geomStraddle_collatz_p2`)**:
1. Exact mean `3 - 2^{-t}` (`t = 0`: `2`; `t → ∞`: `3`, exact `3/2×` Inspection Paradox!),
2. Exact variance `4 - (2 t + 1) 2^{-t} - 2^{-2 t}` (`t = 0`: `2`; `t → ∞`: `4`, exact `2×` inflation!). -/
theorem geomStraddle_collatz_p2 (t : ℕ) :
    ((2 + 1 : ℝ) / (2 - 1) - (1 / (2 - 1)) * (2 : ℝ)⁻¹ ^ t = 3 - (2 : ℝ)⁻¹ ^ t) ∧
    ((2 * (2 : ℝ) - (2 * (t : ℝ) * (2 - 1) + 2 - 1) * (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (2 * t)) /
        (2 - 1) ^ 2 =
      4 - (2 * (t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (2 * t)) := by
  constructor <;> ring

end GeneralPGeometricRenewal

/-! ## §3. Exact Zero-Error `2`-Adic Cylinder Renewal & Independence on `OddRes(t + 1)` -/

section FiniteCylinderRenewal

open Classical

/-- Uniform probability on the odd residue class space `OddRes(k + 1) = {2 m + 1 : m < 2^k}`. -/
noncomputable def oddResProb (k : ℕ) (P : ℕ → Prop) : ℝ :=
  (((Finset.range (2 ^ k)).filter (fun m => P (2 * m + 1))).card : ℝ) / (2 : ℝ) ^ k

/-- Uniform expectation on the odd residue class space `OddRes(k + 1) = {2 m + 1 : m < 2^k}`. -/
noncomputable def oddResAvg (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Finset.range (2 ^ k), f (2 * m + 1)) / (2 : ℝ) ^ k

/-- Length-`k` post-initial parity vector `(compIter 1 n % 2, ..., compIter k n % 2)` on `OddRes`. -/
def oddCompParityTail (k n : ℕ) : Fin k → Bool :=
  fun i => decide (compIter (i.val + 1) n % 2 = 1)

/-- **Odd-Residue Terras Parity-Vector Bijection (`oddCompParityTail_bijective`)**:
The map `m : Fin (2^k) ↦ oddCompParityTail k (2 m + 1)` is an EXACT bijection onto `Fin k → Bool`! -/
theorem oddCompParityTail_bijective (k : ℕ) :
    Function.Bijective (fun m : Fin (2 ^ k) => oddCompParityTail k (2 * m.val + 1)) := by
  have hinj : Function.Injective (fun m : Fin (2 ^ k) => oddCompParityTail k (2 * m.val + 1)) := by
    intro m₁ m₂ heq
    have hlt1 : 2 * m₁.val + 1 < 2 ^ (k + 1) := by
      have := m₁.isLt; rw [pow_succ]; omega
    have hlt2 : 2 * m₂.val + 1 < 2 ^ (k + 1) := by
      have := m₂.isLt; rw [pow_succ]; omega
    have hvec : compParityVec (k + 1) (2 * m₁.val + 1) = compParityVec (k + 1) (2 * m₂.val + 1) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [compParityVec, compIter_zero]
      · intro j
        have hj := congrFun heq j
        simpa [compParityVec, oddCompParityTail] using hj
    have hfin := (compParityVec_bijective (k + 1)).1
      (a₁ := ⟨2 * m₁.val + 1, hlt1⟩) (a₂ := ⟨2 * m₂.val + 1, hlt2⟩) hvec
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    exact Fin.ext (by omega)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩

/-- Exact reduction of `oddResProb k` for any predicate of `oddCompParityTail k` to exact
boolean-cube counting on `Fin k → Bool`. -/
theorem oddResProb_eq_bool_card (k : ℕ) (Q : (Fin k → Bool) → Prop) [DecidablePred Q] :
    oddResProb k (fun n => Q (oddCompParityTail k n)) =
      (((Finset.univ : Finset (Fin k → Bool)).filter Q).card : ℝ) / (2 : ℝ) ^ k := by
  unfold oddResProb
  congr 1
  norm_cast
  refine Finset.card_bij (fun m hm => oddCompParityTail k (2 * m + 1)) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, hm.2⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    have hf := (oddCompParityTail_bijective k).1 (a₁ := ⟨m₁, hm₁.1⟩) (a₂ := ⟨m₂, hm₂.1⟩) heq
    exact congrArg Fin.val hf
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, hQv⟩
    rcases (oddCompParityTail_bijective k).2 v with ⟨m, hm⟩
    dsimp only at hm
    refine ⟨m.val, ?_, hm⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨m.isLt, by rwa [hm]⟩

/-- **Exact Finite-Cylinder Blackwell Renewal (`oddResProb_syrHitsHeight`)**:
For EVERY `t ≥ 1`, `oddResProb t (syrHitsHeight t) = 1 / 2` IDENTICALLY on `OddRes(t + 1)`! -/
theorem oddResProb_syrHitsHeight {t : ℕ} (ht : 1 ≤ t) :
    oddResProb t (syrHitsHeight t) = 1 / 2 := by
  have heq : oddResProb t (syrHitsHeight t) =
      oddResProb t (fun n => oddCompParityTail t n ⟨t - 1, by omega⟩ = true) := by
    unfold oddResProb
    congr 3
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hhit⟩
      refine ⟨hm, ?_⟩
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have hcomp := (syrHitsHeight_iff_odd_compIter hodd ht).mp hhit
      unfold oddCompParityTail
      simp [show t - 1 + 1 = t by omega, Nat.odd_iff.mp hcomp]
    · rintro ⟨hm, hbit⟩
      refine ⟨hm, ?_⟩
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      unfold oddCompParityTail at hbit
      simp only [show t - 1 + 1 = t by omega, decide_eq_true_eq] at hbit
      exact (syrHitsHeight_iff_odd_compIter hodd ht).mpr (Nat.odd_iff.mpr hbit)
  rw [heq, oddResProb_eq_bool_card t (fun v => v ⟨t - 1, by omega⟩ = true)]
  -- Half of all `2^t` boolean vectors have coordinate `t - 1` equal to `true`!
  let i₀ : Fin t := ⟨t - 1, by omega⟩
  let flip : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun v j => if j = i₀ then !(v j) else v j
      invFun := fun v j => if j = i₀ then !(v j) else v j
      left_inv := fun v => by funext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun v => by funext j; by_cases h : j = i₀ <;> simp [h] }
  have hcompl :
      ((Finset.univ : Finset (Fin t → Bool)).filter (fun v => v i₀ = true)).card =
      ((Finset.univ : Finset (Fin t → Bool)).filter (fun v => v i₀ ≠ true)).card := by
    refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, h1]⟩
    · intro v₁ _ v₂ _ h; exact flip.injective h
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      have hf : v i₀ = false := Bool.eq_false_iff.mpr h1
      refine ⟨flip v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, hf]⟩,
        flip.apply_symm_apply v⟩
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → Bool)))
    (p := fun v => v i₀ = true)
  rw [← hcompl, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have hcardR : (2 : ℝ) * (((Finset.univ : Finset (Fin t → Bool)).filter
      (fun v => v i₀ = true)).card : ℝ) = (2 : ℝ) ^ t := by
    have : 2 * ((Finset.univ : Finset (Fin t → Bool)).filter (fun v => v i₀ = true)).card =
        2 ^ t := by omega
    exact_mod_cast this
  have h2t_ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  dsimp only [i₀] at hcardR
  field_simp
  linarith

/-- **Exact Finite-Cylinder Binomial Renewal Count (`oddResProb_syrRenewalCount`)**:
For EVERY `t : ℕ` and `k : ℕ`,
`oddResProb t (fun n => syrRenewalCount t n = k) = Nat.choose t k / 2^t` IDENTICALLY! -/
theorem oddResProb_syrRenewalCount (t k : ℕ) :
    oddResProb t (fun n => syrRenewalCount t n = k) = (Nat.choose t k : ℝ) / (2 : ℝ) ^ t := by
  have heq : oddResProb t (fun n => syrRenewalCount t n = k) =
      oddResProb t (fun n =>
        ((Finset.univ : Finset (Fin t)).filter (fun i => oddCompParityTail t n i = true)).card = k) := by
    unfold oddResProb
    congr 3
    ext m
    simp only [Finset.mem_filter]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hcnt := (syrRenewalCount_eq_compOddCount_sub_one (t := t) hodd).2
    have hbij :
        ((Finset.Icc 1 t).filter (fun j => Odd (compIter j (2 * m + 1)))).card =
        ((Finset.univ : Finset (Fin t)).filter
          (fun i => oddCompParityTail t (2 * m + 1) i = true)).card := by
      refine Finset.card_bij (fun j hj => ⟨j - 1, by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1; omega⟩) ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hIcc, hjo⟩
        rw [Finset.mem_Icc] at hIcc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold oddCompParityTail
        simp [show j - 1 + 1 = j by omega, Nat.odd_iff.mp hjo]
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · intro i hi
        have hbit := (Finset.mem_filter.mp hi).2
        unfold oddCompParityTail at hbit
        simp only [decide_eq_true_eq] at hbit
        refine ⟨i.val + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr hbit⟩, Fin.ext (by simp)⟩
    rw [hcnt, hbij]
  rw [heq, oddResProb_eq_bool_card t
    (fun v => ((Finset.univ : Finset (Fin t)).filter (fun i => v i = true)).card = k)]
  congr 1
  -- Bijection between weight-`k` boolean vectors on `Fin t` and `k`-subsets of `Fin t` (`powersetCard`)
  have hcard :
      ((Finset.univ : Finset (Fin t → Bool)).filter
        (fun v => ((Finset.univ : Finset (Fin t)).filter (fun i => v i = true)).card = k)).card =
      Nat.choose t k := by
    have hpc : (Finset.powersetCard k (Finset.univ : Finset (Fin t))).card = Nat.choose t k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpc]
    refine Finset.card_bij
      (fun v _ => (Finset.univ : Finset (Fin t)).filter (fun i => v i = true)) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ heq
      funext i
      have hiff : v₁ i = true ↔ v₂ i = true := by
        have hmem := congrArg (fun S : Finset (Fin t) => i ∈ S) heq
        simpa using hmem
      cases hv1 : v₁ i <;> cases hv2 : v₂ i <;> simp_all
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
      refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have : (Finset.univ : Finset (Fin t)).filter (fun i => decide (i ∈ S) = true) = S := by
          ext i; simp
        rw [this, hScard]
      · ext i; simp
  exact_mod_cast hcard

/-- Universal fixed-coordinate boolean-cube counting lemma: fixing the coordinates in `S ⊆ Fin n`
leaves exact cardinality `2 ^ (n - S.card)` vectors in `Fin n → Bool`. -/
private theorem card_bool_fixed_set (n : ℕ) (S : Finset (Fin n)) (val : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun v => ∀ i ∈ S, v i = val i)).card =
      2 ^ (n - S.card) := by
  let Sc : Finset (Fin n) := Finset.univ \ S
  have hSc_card : Sc.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have htarget : Fintype.card ({i : Fin n // i ∈ Sc} → Bool) = 2 ^ (n - S.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hSc_card]
  rw [← htarget, ← Finset.card_univ]
  refine Finset.card_bij (fun v _ (i : {i : Fin n // i ∈ Sc}) => v i.val) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    funext i
    by_cases hi : i ∈ S
    · rw [h1 i hi, h2 i hi]
    · have hiSc : i ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact congrFun heq ⟨i, hiSc⟩
  · intro w _
    let v : Fin n → Bool := fun i =>
      if h : i ∈ Sc then w ⟨i, h⟩ else val i
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
    · have hnot : i ∉ Sc := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [v, hnot]
    · funext ⟨i, hi⟩
      simp [v, hi]

/-- **Exact Finite-Cylinder Truncated-Geometric Age Law (`oddResProb_syrAge`)**:
For EVERY `t : ℕ` and EVERY `a ≤ t`,
`oddResProb t (fun n => syrAge t n = a) = geomAgePMF 2 t a` IDENTICALLY on `OddRes(t + 1)`! -/
theorem oddResProb_syrAge (t : ℕ) {a : ℕ} (ha : a ≤ t) :
    oddResProb t (fun n => syrAge t n = a) = geomAgePMF 2 t a := by
  by_cases halt : a < t
  · let S : Finset (Fin t) := Finset.univ.filter (fun i : Fin t => t - a - 1 ≤ i.val)
    let val : Fin t → Bool := fun i => decide (i.val = t - a - 1)
    have hS_card : S.card = a + 1 := by
      have hbij : S.card = (Finset.Ico (t - a - 1) t).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have heq : oddResProb t (fun n => syrAge t n = a) =
        oddResProb t (fun n => ∀ i ∈ S, oddCompParityTail t n i = val i) := by
      unfold oddResProb
      congr 3
      ext m
      simp only [Finset.mem_filter]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [syrAge_eq_lt_iff hodd halt]
      constructor
      · rintro ⟨hm, hodd_ta, hall_ev⟩
        refine ⟨hm, fun i hi => ?_⟩
        have hge : t - a - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        unfold oddCompParityTail val
        by_cases heqi : i.val = t - a - 1
        · simp [heqi, show t - a - 1 + 1 = t - a by omega, hodd_ta]
        · have hj : i.val + 1 ∈ Finset.Ioc (t - a) t := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          have hev := hall_ev (i.val + 1) hj
          simp [heqi, show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
      · rintro ⟨hm, hall⟩
        refine ⟨hm, ?_, ?_⟩
        · have hmem : (⟨t - a - 1, by omega⟩ : Fin t) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          have hbit := hall ⟨t - a - 1, by omega⟩ hmem
          unfold oddCompParityTail val at hbit
          simpa [show t - a - 1 + 1 = t - a by omega] using hbit
        · intro j hj
          rw [Finset.mem_Ioc] at hj
          have hmem : (⟨j - 1, by omega⟩ : Fin t) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          have hbit := hall ⟨j - 1, by omega⟩ hmem
          unfold oddCompParityTail val at hbit
          have hne : j - 1 ≠ t - a - 1 := by omega
          simp only [show j - 1 + 1 = j by omega, hne, decide_false, decide_eq_false_iff_not] at hbit
          omega
    rw [heq, oddResProb_eq_bool_card t (fun v => ∀ i ∈ S, v i = val i),
        card_bool_fixed_set t S val, hS_card]
    unfold geomAgePMF
    simp only [halt, ↓reduceIte]
    have hsplit : t = (t - (a + 1)) + (a + 1) := by omega
    conv_lhs => arg 2; rw [hsplit, pow_add]
    have hpos1 : (2 : ℝ) ^ (t - (a + 1)) ≠ 0 := by positivity
    push_cast
    rw [inv_pow, pow_succ']
    field_simp
    ring
  · have hat : t = a := by omega
    rcases hat with rfl
    have heq : oddResProb t (fun n => syrAge t n = t) =
        oddResProb t (fun n => ∀ i ∈ (Finset.univ : Finset (Fin t)),
          oddCompParityTail t n i = false) := by
      unfold oddResProb
      congr 3
      ext m
      simp only [Finset.mem_filter]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [syrAge_eq_self_iff hodd]
      constructor
      · rintro ⟨hm, hall⟩
        refine ⟨hm, fun i _ => ?_⟩
        have hev := hall (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        unfold oddCompParityTail
        simp [show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
      · rintro ⟨hm, hall⟩
        refine ⟨hm, fun j hj => ?_⟩
        rw [Finset.mem_Icc] at hj
        have hbit := hall ⟨j - 1, by omega⟩ (Finset.mem_univ _)
        unfold oddCompParityTail at hbit
        simp only [show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
        omega
    rw [heq, oddResProb_eq_bool_card t (fun v => ∀ i ∈ (Finset.univ : Finset (Fin t)), v i = false),
        card_bool_fixed_set t Finset.univ (fun _ => false)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, Nat.cast_one]
    unfold geomAgePMF
    simp [inv_pow, div_eq_mul_inv]

/-- **Exact Finite-Cylinder Joint Age–Overshoot Independence (`oddResProb_syrAge_and_syrOvershoot`)**:
On `OddRes(t + M + 1)` (`2^(t + M)` odd residues), for EVERY `a ≤ t` and EVERY `1 ≤ r ≤ M`:
`oddResProb (t + M) (fun n => syrAge t n = a ∧ syrOvershoot t n = r) = geomAgePMF 2 t a * geomOvershootPMF 2 r`
IDENTICALLY! -/
theorem oddResProb_syrAge_and_syrOvershoot (t M : ℕ) {a r : ℕ} (ha : a ≤ t)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    oddResProb (t + M) (fun n => syrAge t n = a ∧ syrOvershoot t n = r) =
      geomAgePMF 2 t a * geomOvershootPMF 2 r := by
  -- Fixed coordinates in `[0, t)` for `syrAge t = a`, disjoint from `[t, t + r)` for `syrOvershoot t = r`!
  let Sage : Finset (Fin (t + M)) :=
    if a < t then Finset.univ.filter (fun i : Fin (t + M) => t - a - 1 ≤ i.val ∧ i.val < t)
    else Finset.univ.filter (fun i : Fin (t + M) => i.val < t)
  let Sov : Finset (Fin (t + M)) :=
    Finset.univ.filter (fun i : Fin (t + M) => t ≤ i.val ∧ i.val < t + r)
  let S : Finset (Fin (t + M)) := Sage ∪ Sov
  let val : Fin (t + M) → Bool := fun i =>
    if i.val < t then decide (a < t ∧ i.val = t - a - 1)
    else decide (i.val = t + r - 1)
  have hdisj : Disjoint Sage Sov := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h2 : t ≤ i.val := (Finset.mem_filter.mp hi2).2.1
    dsimp only [Sage] at hi1
    split_ifs at hi1
    · have := (Finset.mem_filter.mp hi1).2.2; omega
    · have := (Finset.mem_filter.mp hi1).2; omega
  have hSov_card : Sov.card = r := by
    have hbij : Sov.card = (Finset.Ico t (t + r)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hSage_card : Sage.card = if a < t then a + 1 else t := by
    dsimp only [Sage]
    split_ifs with halt
    · have hbij : (Finset.univ.filter (fun i : Fin (t + M) => t - a - 1 ≤ i.val ∧ i.val < t)).card =
          (Finset.Ico (t - a - 1) t).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    · have hbij : (Finset.univ.filter (fun i : Fin (t + M) => i.val < t)).card =
          (Finset.range t).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      rw [hbij, Finset.card_range]
  have hS_card : S.card = (if a < t then a + 1 else t) + r := by
    rw [Finset.card_union_of_disjoint hdisj, hSage_card, hSov_card]
  have heq : oddResProb (t + M) (fun n => syrAge t n = a ∧ syrOvershoot t n = r) =
      oddResProb (t + M) (fun n => ∀ i ∈ S, oddCompParityTail (t + M) n i = val i) := by
    unfold oddResProb
    congr 3
    ext m
    simp only [Finset.mem_filter]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [syrOvershoot_eq_iff hodd hr1]
    constructor
    · rintro ⟨hm, hage, hall_ov, hodd_tr⟩
      refine ⟨hm, fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hiA | hiO
      · by_cases halt : a < t
        · rw [syrAge_eq_lt_iff hodd halt] at hage
          dsimp only [Sage] at hiA; simp only [halt, ↓reduceIte, Finset.mem_filter] at hiA
          unfold oddCompParityTail val
          simp only [hiA.2.2, ↓reduceIte, halt, true_and]
          by_cases heqi : i.val = t - a - 1
          · simp [heqi, show t - a - 1 + 1 = t - a by omega, hage.1]
          · have hev := hage.2 (i.val + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
            simp [heqi, show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
        · have hat : t = a := by omega
          rcases hat with rfl
          rw [syrAge_eq_self_iff hodd] at hage
          dsimp only [Sage] at hiA; simp only [lt_irrefl, ↓reduceIte, Finset.mem_filter] at hiA
          unfold oddCompParityTail val
          simp only [hiA.2, ↓reduceIte, lt_irrefl, false_and, decide_false]
          have hev := hage (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp [show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
      · have h2 := (Finset.mem_filter.mp hiO).2
        unfold oddCompParityTail val
        simp only [show ¬ (i.val < t) by omega, ↓reduceIte]
        by_cases heqi : i.val = t + r - 1
        · simp [heqi, show t + r - 1 + 1 = t + r by omega, hodd_tr]
        · have hev := hall_ov (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          simp [heqi, show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
    · rintro ⟨hm, hall⟩
      refine ⟨hm, ?_, ?_, ?_⟩
      · by_cases halt : a < t
        · rw [syrAge_eq_lt_iff hodd halt]
          refine ⟨?_, ?_⟩
          · have hmem : (⟨t - a - 1, by omega⟩ : Fin (t + M)) ∈ S :=
              Finset.mem_union_left _ (by dsimp only [Sage]; simp [halt]; omega)
            have hbit := hall ⟨t - a - 1, by omega⟩ hmem
            unfold oddCompParityTail val at hbit
            simpa [show t - a - 1 < t by omega, halt, show t - a - 1 + 1 = t - a by omega] using hbit
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
              Finset.mem_union_left _ (by dsimp only [Sage]; simp [halt]; omega)
            have hbit := hall ⟨j - 1, by omega⟩ hmem
            unfold oddCompParityTail val at hbit
            have hlt : j - 1 < t := by omega
            have hne : j - 1 ≠ t - a - 1 := by omega
            simp only [hlt, ↓reduceIte, halt, hne, and_false, decide_false,
              show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
            omega
        · have hat : t = a := by omega
          rcases hat with rfl
          rw [syrAge_eq_self_iff hodd]
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
            Finset.mem_union_left _ (by dsimp only [Sage]; simp; omega)
          have hbit := hall ⟨j - 1, by omega⟩ hmem
          unfold oddCompParityTail val at hbit
          have hlt : j - 1 < t := by omega
          simp only [hlt, ↓reduceIte, lt_irrefl, false_and, decide_false,
            show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
          omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
        have hbit := hall ⟨j - 1, by omega⟩ hmem
        unfold oddCompParityTail val at hbit
        have hnlt : ¬ (j - 1 < t) := by omega
        have hne : j - 1 ≠ t + r - 1 := by omega
        simp only [hnlt, ↓reduceIte, hne, decide_false, show j - 1 + 1 = j by omega,
          decide_eq_false_iff_not] at hbit
        omega
      · have hmem : (⟨t + r - 1, by omega⟩ : Fin (t + M)) ∈ S :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
        have hbit := hall ⟨t + r - 1, by omega⟩ hmem
        unfold oddCompParityTail val at hbit
        have hnlt : ¬ (t + r - 1 < t) := by omega
        simpa [hnlt, show t + r - 1 + 1 = t + r by omega] using hbit
  rw [heq, oddResProb_eq_bool_card (t + M) (fun v => ∀ i ∈ S, v i = val i),
      card_bool_fixed_set (t + M) S val, hS_card]
  unfold geomAgePMF geomOvershootPMF
  by_cases halt : a < t
  · simp only [halt, ↓reduceIte, hr1]
    have hsplit : t + M = (t + M - (a + 1 + r)) + (a + 1 + r) := by omega
    conv_lhs => arg 2; rw [hsplit, pow_add]
    push_cast
    have hpos : (2 : ℝ) ^ (t + M - (a + 1 + r)) ≠ 0 := by positivity
    have hr_eq : r = (r - 1) + 1 := by omega
    rw [inv_pow, inv_pow, show a + 1 + r = a + (r - 1) + 2 by omega, pow_add, pow_add]
    field_simp
    ring
  · have hat : t = a := by omega
    rcases hat with rfl
    simp only [lt_irrefl, ↓reduceIte, hr1]
    have hsplit : t + M = (t + M - (t + r)) + (t + r) := by omega
    conv_lhs => arg 2; rw [hsplit, pow_add]
    push_cast
    have hpos : (2 : ℝ) ^ (t + M - (t + r)) ≠ 0 := by positivity
    rw [inv_pow, inv_pow, show t + r = t + (r - 1) + 1 by omega, pow_add, pow_add]
    field_simp
    ring

/-- **Exact Finite-Cylinder Joint Age & Truncated-Overshoot Independence
(`oddResProb_syrAge_and_truncOvershoot`)**:
On `OddRes(t + M + 1)` (`M ≥ 1`), for EVERY `a ≤ t` and EVERY `1 ≤ r ≤ M`,
`oddResProb (t + M) (fun n => syrAge t n = a ∧ min (syrOvershoot t n) M = r) = geomAgePMF 2 t a * geomTruncOvershootPMF 2 M r`! -/
theorem oddResProb_syrAge_and_truncOvershoot (t : ℕ) {M a r : ℕ} (hM : 1 ≤ M) (ha : a ≤ t)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    oddResProb (t + M) (fun n => syrAge t n = a ∧ min (syrOvershoot t n) M = r) =
      geomAgePMF 2 t a * geomTruncOvershootPMF 2 M r := by
  by_cases hlt : r < M
  · have heq : oddResProb (t + M) (fun n => syrAge t n = a ∧ min (syrOvershoot t n) M = r) =
        oddResProb (t + M) (fun n => syrAge t n = a ∧ syrOvershoot t n = r) := by
      unfold oddResProb; congr 3; ext m
      simp only [Finset.mem_filter]; constructor
      · rintro ⟨hm, h1, h2⟩; exact ⟨hm, h1, by omega⟩
      · rintro ⟨hm, h1, h2⟩; exact ⟨hm, h1, by omega⟩
    rw [heq, oddResProb_syrAge_and_syrOvershoot t M ha hr1 hrM]
    unfold geomOvershootPMF geomTruncOvershootPMF
    simp [hr1, hlt]
  · have hr_eq : M = r := by omega
    rcases hr_eq with rfl
    -- `min (syrOvershoot t n) M = M ↔ M ≤ syrOvershoot t n`, which fixes `M - 1` bits in `[t, t + M - 1)`!
    let Sage : Finset (Fin (t + M)) :=
      if a < t then Finset.univ.filter (fun i : Fin (t + M) => t - a - 1 ≤ i.val ∧ i.val < t)
      else Finset.univ.filter (fun i : Fin (t + M) => i.val < t)
    let Sov : Finset (Fin (t + M)) :=
      Finset.univ.filter (fun i : Fin (t + M) => t ≤ i.val ∧ i.val < t + M - 1)
    let S : Finset (Fin (t + M)) := Sage ∪ Sov
    let val : Fin (t + M) → Bool := fun i =>
      if i.val < t then decide (a < t ∧ i.val = t - a - 1) else false
    have hdisj : Disjoint Sage Sov := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h2 : t ≤ i.val := (Finset.mem_filter.mp hi2).2.1
      dsimp only [Sage] at hi1
      split_ifs at hi1
      · have := (Finset.mem_filter.mp hi1).2.2; omega
      · have := (Finset.mem_filter.mp hi1).2; omega
    have hSov_card : Sov.card = M - 1 := by
      have hbij : Sov.card = (Finset.Ico t (t + M - 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hSage_card : Sage.card = if a < t then a + 1 else t := by
      dsimp only [Sage]
      split_ifs with halt
      · have hbij : (Finset.univ.filter (fun i : Fin (t + M) => t - a - 1 ≤ i.val ∧ i.val < t)).card =
            (Finset.Ico (t - a - 1) t).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      · have hbij : (Finset.univ.filter (fun i : Fin (t + M) => i.val < t)).card =
            (Finset.range t).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        rw [hbij, Finset.card_range]
    have hS_card : S.card = (if a < t then a + 1 else t) + (M - 1) := by
      rw [Finset.card_union_of_disjoint hdisj, hSage_card, hSov_card]
    have heq : oddResProb (t + M) (fun n => syrAge t n = a ∧ min (syrOvershoot t n) M = M) =
        oddResProb (t + M) (fun n => ∀ i ∈ S, oddCompParityTail (t + M) n i = val i) := by
      unfold oddResProb; congr 3; ext m
      simp only [Finset.mem_filter]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have hmin_iff : min (syrOvershoot t (2 * m + 1)) M = M ↔ M ≤ syrOvershoot t (2 * m + 1) :=
        min_eq_right_iff
      rw [hmin_iff, syrOvershoot_ge_iff hodd]
      constructor
      · rintro ⟨hm, hage, hall_ov⟩
        refine ⟨hm, fun i hi => ?_⟩
        rcases Finset.mem_union.mp hi with hiA | hiO
        · by_cases halt : a < t
          · rw [syrAge_eq_lt_iff hodd halt] at hage
            dsimp only [Sage] at hiA; simp only [halt, ↓reduceIte, Finset.mem_filter] at hiA
            unfold oddCompParityTail val
            simp only [hiA.2.2, ↓reduceIte, halt, true_and]
            by_cases heqi : i.val = t - a - 1
            · simp [heqi, show t - a - 1 + 1 = t - a by omega, hage.1]
            · have hev := hage.2 (i.val + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
              simp [heqi, show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
          · have hat : t = a := by omega
            rcases hat with rfl
            rw [syrAge_eq_self_iff hodd] at hage
            dsimp only [Sage] at hiA; simp only [lt_irrefl, ↓reduceIte, Finset.mem_filter] at hiA
            unfold oddCompParityTail val
            simp only [hiA.2, ↓reduceIte, lt_irrefl, false_and, decide_false]
            have hev := hage (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            simp [show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
        · have h2 := (Finset.mem_filter.mp hiO).2
          unfold oddCompParityTail val
          simp only [show ¬ (i.val < t) by omega, ↓reduceIte]
          have hev := hall_ov (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          simp [show compIter (i.val + 1) (2 * m + 1) % 2 ≠ 1 by omega]
      · rintro ⟨hm, hall⟩
        refine ⟨hm, ?_, ?_⟩
        · by_cases halt : a < t
          · rw [syrAge_eq_lt_iff hodd halt]
            refine ⟨?_, ?_⟩
            · have hmem : (⟨t - a - 1, by omega⟩ : Fin (t + M)) ∈ S :=
                Finset.mem_union_left _ (by dsimp only [Sage]; simp [halt]; omega)
              have hbit := hall ⟨t - a - 1, by omega⟩ hmem
              unfold oddCompParityTail val at hbit
              simpa [show t - a - 1 < t by omega, halt, show t - a - 1 + 1 = t - a by omega] using hbit
            · intro j hj
              rw [Finset.mem_Ioc] at hj
              have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
                Finset.mem_union_left _ (by dsimp only [Sage]; simp [halt]; omega)
              have hbit := hall ⟨j - 1, by omega⟩ hmem
              unfold oddCompParityTail val at hbit
              have hlt' : j - 1 < t := by omega
              have hne : j - 1 ≠ t - a - 1 := by omega
              simp only [hlt', ↓reduceIte, halt, hne, and_false, decide_false,
                show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
              omega
          · have hat : t = a := by omega
            rcases hat with rfl
            rw [syrAge_eq_self_iff hodd]
            intro j hj
            rw [Finset.mem_Icc] at hj
            have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
              Finset.mem_union_left _ (by dsimp only [Sage]; simp; omega)
            have hbit := hall ⟨j - 1, by omega⟩ hmem
            unfold oddCompParityTail val at hbit
            have hlt' : j - 1 < t := by omega
            simp only [hlt', ↓reduceIte, lt_irrefl, false_and, decide_false,
              show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
            omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have hmem : (⟨j - 1, by omega⟩ : Fin (t + M)) ∈ S :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
          have hbit := hall ⟨j - 1, by omega⟩ hmem
          unfold oddCompParityTail val at hbit
          have hnlt : ¬ (j - 1 < t) := by omega
          simp only [hnlt, ↓reduceIte, show j - 1 + 1 = j by omega, decide_eq_false_iff_not] at hbit
          omega
    rw [heq, oddResProb_eq_bool_card (t + M) (fun v => ∀ i ∈ S, v i = val i),
      card_bool_fixed_set (t + M) S val, hS_card]
    unfold geomAgePMF geomTruncOvershootPMF
    by_cases halt : a < t
    · simp only [halt, ↓reduceIte, lt_irrefl, and_false, hM, true_and]
      have hsplit : t + M = (t + M - (a + 1 + (M - 1))) + (a + 1 + (M - 1)) := by omega
      conv_lhs => arg 2; rw [hsplit, pow_add]
      push_cast
      have hpos : (2 : ℝ) ^ (t + M - (a + 1 + (M - 1))) ≠ 0 := by positivity
      rw [inv_pow, inv_pow, show a + 1 + (M - 1) = a + (M - 1) + 1 by omega, pow_add, pow_add]
      field_simp
      ring
    · have hat : t = a := by omega
      rcases hat with rfl
      simp only [lt_irrefl, ↓reduceIte, and_false, hM, true_and]
      have hsplit : t + M = (t + M - (t + (M - 1))) + (t + (M - 1)) := by omega
      conv_lhs => arg 2; rw [hsplit, pow_add]
      push_cast
      have hpos : (2 : ℝ) ^ (t + M - (t + (M - 1))) ≠ 0 := by positivity
      rw [inv_pow, inv_pow, pow_add]
      field_simp

/-- **Exact Finite-Cylinder Straddling Mean & Variance (`oddResAvg_straddle_mean_and_var`)**:
On `OddRes(t + M + 1)` (`M ≥ 1`), letting `V_{t, M}(n) := syrAge t n + min (syrOvershoot t n) M`:
1. Exact mean: `3 - 2^{-t} - 2^{-(M - 1)}` (`→ 3 - 2^{-t}` as `M → ∞`!),
2. Exact variance: `geomAgeVar 2 t + geomAgeVar 2 (M - 1)`
   (`→ 4 - (2 t + 1) 2^{-t} - 2^{-2 t}` as `M → ∞`!). -/
theorem oddResAvg_straddle_mean_and_var (t : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    let μ := 3 - (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (M - 1)
    (oddResAvg (t + M) (fun n => ((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ)) = μ) ∧
    (oddResAvg (t + M)
        (fun n => (((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ) - μ) ^ 2) =
      geomAgeVar 2 t + geomAgeVar 2 (M - 1)) := by
  dsimp only
  set μ : ℝ := 3 - (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (M - 1)
  have hfiber : ∀ F : ℕ → ℕ → ℝ,
      oddResAvg (t + M) (fun n => F (syrAge t n) (min (syrOvershoot t n) M)) =
      ∑ a ∈ Finset.range (t + 1), ∑ r ∈ Finset.Icc 1 M,
        F a r * (geomAgePMF 2 t a * geomTruncOvershootPMF 2 M r) := by
    intro F
    unfold oddResAvg
    have hmaps : ∀ m ∈ Finset.range (2 ^ (t + M)),
        (syrAge t (2 * m + 1), min (syrOvershoot t (2 * m + 1)) M) ∈
          Finset.range (t + 1) ×ˢ Finset.Icc 1 M := by
      intro m _
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have hstr := syrStraddleVal_eq_syracuseVal (t := t) hodd
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨?_, min_le_right _ _⟩⟩
      exact le_min hstr.2.1 hM
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have ha_le : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hr_mem := Finset.mem_Icc.mp hr
    have hconst :
        ∑ m ∈ (Finset.range (2 ^ (t + M))).filter
            (fun m => (syrAge t (2 * m + 1), min (syrOvershoot t (2 * m + 1)) M) = (a, r)),
          F (syrAge t (2 * m + 1)) (min (syrOvershoot t (2 * m + 1)) M) =
        (((Finset.range (2 ^ (t + M))).filter
            (fun m => syrAge t (2 * m + 1) = a ∧ min (syrOvershoot t (2 * m + 1)) M = r)).card : ℝ) *
          F a r := by
      have hfilt_eq :
          (Finset.range (2 ^ (t + M))).filter
            (fun m => (syrAge t (2 * m + 1), min (syrOvershoot t (2 * m + 1)) M) = (a, r)) =
          (Finset.range (2 ^ (t + M))).filter
            (fun m => syrAge t (2 * m + 1) = a ∧ min (syrOvershoot t (2 * m + 1)) M = r) := by
        ext m; simp [Prod.mk.injEq]
      rw [hfilt_eq]
      have hpt : ∀ m ∈ (Finset.range (2 ^ (t + M))).filter
          (fun m => syrAge t (2 * m + 1) = a ∧ min (syrOvershoot t (2 * m + 1)) M = r),
          F (syrAge t (2 * m + 1)) (min (syrOvershoot t (2 * m + 1)) M) = F a r := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
        rw [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, mul_div_right_comm]
    have hprob := oddResProb_syrAge_and_truncOvershoot t hM ha_le hr_mem.1 hr_mem.2
    unfold oddResProb at hprob
    have hprob' :
        (((Finset.range (2 ^ (t + M))).filter
            (fun m => syrAge t (2 * m + 1) = a ∧ min (syrOvershoot t (2 * m + 1)) M = r)).card : ℝ) /
          (2 : ℝ) ^ (t + M) =
        geomAgePMF 2 t a * geomTruncOvershootPMF 2 M r := by
      rw [← hprob]
      congr 3
      ext m; simp
    rw [hprob', mul_comm]
  have hmv := geomStraddle_mean_and_var (p := 2) (by norm_num) t hM
  have hμ_eq : geomAgeMean 2 t + (1 + geomAgeMean 2 (M - 1)) = μ := by
    unfold geomAgeMean; dsimp only [μ]; ring
  constructor
  · have h1 := hfiber (fun a r => (a : ℝ) + (r : ℝ))
    have hcast : (fun n => ((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ)) =
        (fun n => (syrAge t n : ℝ) + ((min (syrOvershoot t n) M : ℕ) : ℝ)) := by
      funext n; exact Nat.cast_add _ _
    rw [hcast, h1, hmv.1]
    dsimp only [μ]; ring
  · have h2 := hfiber (fun a r => ((a : ℝ) + (r : ℝ) - μ) ^ 2)
    have hcast : (fun n => (((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ) - μ) ^ 2) =
        (fun n => ((syrAge t n : ℝ) + ((min (syrOvershoot t n) M : ℕ) : ℝ) - μ) ^ 2) := by
      funext n; rw [Nat.cast_add]
    rw [hcast, h2, ← hμ_eq]
    exact hmv.2

end FiniteCylinderRenewal

/-! ## §4. Unconditional `4.82×`-Past-Terras Renewal Laws & Collatz Inspection Paradox on `[1, X]` -/

section UnconditionalRenewalAndInspectionParadox

open Classical

/-! ### 4.1 Exact `syrSumProb` Renewal Mass Bridge & Two-Sided Exponential Chernoff Tails -/

/-- Exact bridge from Part 2 (`geomRenMass_eq` at `p = 2`) to `CollatzMultiBlockTV.syrSumProb`:
for EVERY `t ≥ 1`, `∑ k ∈ Finset.Icc 1 t, syrSumProb k t = 1 / 2`. -/
theorem syrSumProb_sum_Icc_eq_half {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, syrSumProb k t = 1 / 2 := by
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      syrSumProb k t =
        (Nat.choose (t - 1) (k - 1) : ℝ) * (((2 : ℝ) - 1) / 2) ^ k * (1 / (2 : ℝ)) ^ (t - k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold syrSumProb
    simp only [show k ≠ 0 by omega, show ¬ t < k by omega, ↓reduceIte]
    have h12 : (((2 : ℝ) - 1) / 2) = (1 / 2 : ℝ) := by norm_num
    rw [h12, mul_assoc, ← pow_add, show k + (t - k) = t by omega]
  rw [Finset.sum_congr rfl hterm]
  have h := geomRenMass_eq (p := 2) (by norm_num) ht
  unfold geomRenMass at h
  linarith

/-- Singleton evaluation of `syrSumLaw`: `syrSumLaw m (fun S => S = S₀) = syrSumProb m S₀`. -/
theorem syrSumLaw_eq_syrSumProb (m S₀ : ℕ) :
    syrSumLaw m (fun S => S = S₀) = syrSumProb m S₀ := by
  rw [syrSumLaw_eq_trunc_of_bdd (L := S₀ + 1) (fun S h => by omega)]
  unfold syrSumLawTrunc
  rw [Finset.sum_eq_single S₀]
  · intro S hS hne
    exfalso; simp only [Finset.mem_filter] at hS; exact hne hS.2
  · intro hnot
    exfalso; apply hnot
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self S₀, trivial⟩

/-- Singleton evaluation of `syrSumExp`: for `0 ≤ c ≤ 1`,
`syrSumExp m (fun S => if S = S₀ then c else 0) = syrSumProb m S₀ * c`. -/
theorem syrSumExp_singleton (m S₀ : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun S => if S = S₀ then c else 0) = syrSumProb m S₀ * c := by
  have htr : ∀ L : ℕ,
      syrSumExpTrunc m (fun S => if S = S₀ then c else 0) L =
        if S₀ < L then syrSumProb m S₀ * c else 0 := by
    intro L
    unfold syrSumExpTrunc
    by_cases hlt : S₀ < L
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single S₀]
      · simp
      · intro S _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S ≠ S₀ := by have := Finset.mem_range.mp hS; omega
      simp [hne]
  have hnn : 0 ≤ syrSumProb m S₀ * c := mul_nonneg (syrSumProb_nonneg m S₀) hc0
  have hv1 : ∀ S : ℕ, (if S = S₀ then c else 0) ≤ 1 := fun S => by
    split_ifs <;> linarith
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    rw [htr L]
    split_ifs <;> linarith
  · have h := syrSumExpTrunc_le_syrSumExp m hv1 (S₀ + 1)
    rw [htr (S₀ + 1)] at h
    simpa using h

/-- Elementary finite geometric series upper bound for `0 ≤ q < 1`:
`∑ a : Fin P, q ^ (a.val + 1) ≤ q / (1 - q)`. -/
private theorem sum_geom_pow_le_ratio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (P : ℕ) :
    ∑ a : Fin P, q ^ (a.val + 1) ≤ q / (1 - q) := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => q ^ (a + 1)) P]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : 1 - q ≠ 0 := ne_of_gt h1q
  have hclosed : ∀ k : ℕ, ∑ a ∈ Finset.range k, q ^ (a + 1) = q * (1 - q ^ k) / (1 - q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [hclosed P]
  have hpow_nn : 0 ≤ q ^ P := pow_nonneg hq0 P
  have hnum : q * (1 - q ^ P) ≤ q := by nlinarith
  exact div_le_div_of_nonneg_right hnum (le_of_lt h1q)

/-- **General-`r` Moment Generating Function Bound for `syrSumProb` (`syrSumProb_mgf_le`)**:
For EVERY `m ≥ 1`, EVERY `0 < r < 2`, and EVERY `L : ℕ`,
`∑ S ∈ Finset.range L, r ^ S * syrSumProb m S ≤ (r / (2 - r)) ^ m`. -/
theorem syrSumProb_mgf_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (L : ℕ) :
    ∑ S ∈ Finset.range L, r ^ S * syrSumProb m S ≤ (r / (2 - r)) ^ m := by
  have hterm : ∀ S ∈ Finset.range L,
      r ^ S * syrSumProb m S =
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
          ∏ i : Fin m, (r / 2) ^ ((u i).val + 1) := by
    intro S hS
    have hSL : S ≤ L := le_of_lt (Finset.mem_range.mp hS)
    rw [syrSumProb_eq_trunc hm hSL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hsum : (∑ i : Fin m, ((u i).val + 1)) = S := (Finset.mem_filter.mp hu).2
    unfold geomTupleWeight
    rw [hsum, ← mul_pow, show r * (1 / 2 : ℝ) = r / 2 by ring, ← hsum, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m → Fin L)).filter
      (fun u => (∑ i : Fin m, ((u i).val + 1)) < L))
    (t := Finset.range L)
    (g := fun u : Fin m → Fin L => ∑ i : Fin m, ((u i).val + 1))
    (f := fun u : Fin m → Fin L => ∏ i : Fin m, (r / 2) ^ ((u i).val + 1))
    (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
  have hcongr :
      ∑ S ∈ Finset.range L,
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
            (fun u => (∑ i : Fin m, ((u i).val + 1)) = S),
          ∏ i : Fin m, (r / 2) ^ ((u i).val + 1) =
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) < L),
        ∏ i : Fin m, (r / 2) ^ ((u i).val + 1) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hS ⊢
    exact ⟨fun heq => ⟨by omega, heq⟩, fun h => h.2⟩
  rw [hcongr]
  have hle_univ :
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) < L),
        ∏ i : Fin m, (r / 2) ^ ((u i).val + 1) ≤
      ∑ u : Fin m → Fin L, ∏ i : Fin m, (r / 2) ^ ((u i).val + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun u _ _ => Finset.prod_nonneg fun i _ => by positivity)
  have hprod :
      (∑ u : Fin m → Fin L, ∏ i : Fin m, (r / 2) ^ ((u i).val + 1)) =
      (∑ a : Fin L, (r / 2) ^ (a.val + 1)) ^ m := by
    have := (Fintype.prod_sum (fun (_ : Fin m) (a : Fin L) => (r / 2) ^ (a.val + 1))).symm
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have h1 : ∑ a : Fin L, (r / 2) ^ (a.val + 1) ≤ r / (2 - r) := by
    have hq := sum_geom_pow_le_ratio (q := r / 2) (by positivity) (by linarith) L
    have hrat : (r / 2) / (1 - r / 2) = r / (2 - r) := by
      have : 2 - r ≠ 0 := by linarith
      field_simp
    rwa [hrat] at hq
  have hsum_nn : 0 ≤ ∑ a : Fin L, (r / 2) ^ (a.val + 1) :=
    Finset.sum_nonneg fun a _ => by positivity
  exact le_trans hle_univ (by rw [hprod]; exact pow_le_pow_left₀ hsum_nn h1 m)

/-- **Two-Sided Exponential Chernoff Decay for `syrSumLaw` (`syrSumLaw_chernoff_two_sided`)**:
For EVERY `δ > 0`, there exists `θ ∈ (0, 1)` such that for EVERY `m ≥ 1`:
1. Upper tail: `syrSumLaw m (fun S => (2 + δ) * (m : ℝ) < (S : ℝ)) ≤ θ ^ m`,
2. Lower tail: `syrSumLaw m (fun S => (S : ℝ) ≤ (2 - δ) * (m : ℝ)) ≤ θ ^ m`. -/
theorem syrSumLaw_chernoff_two_sided {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ {m : ℕ}, 1 ≤ m →
        syrSumLaw m (fun S => (2 + δ) * (m : ℝ) < (S : ℝ)) ≤ θ ^ m ∧
        syrSumLaw m (fun S => (S : ℝ) ≤ (2 - δ) * (m : ℝ)) ≤ θ ^ m := by
  set d : ℝ := min (1 / 4 : ℝ) (δ / 4)
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd14 : d ≤ 1 / 4 := min_le_left _ _
  have hdδ4 : d ≤ δ / 4 := min_le_right _ _
  -- Upper Chernoff base `θ_hi = ((1 + d) / (1 - d)) * (1 + d) ^ (-(2 + δ)) < 1`
  set r₁ : ℝ := 1 + d
  have hr₁_gt1 : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_lt2 : r₁ < 2 := by dsimp only [r₁]; linarith
  set θ₁ : ℝ := (r₁ / (2 - r₁)) * r₁ ^ (-(2 + δ))
  have hθ₁_pos : 0 < θ₁ := by
    dsimp only [θ₁]
    have h2r : 0 < 2 - r₁ := by linarith
    positivity
  have hθ₁_lt1 : θ₁ < 1 := by
    have hlog_neg : Real.log θ₁ < 0 := by
      have h2r : 0 < 2 - r₁ := by linarith
      have hlog_eq : Real.log θ₁ = -(1 + δ) * Real.log (1 + d) - Real.log (1 - d) := by
        dsimp only [θ₁, r₁]
        have h1d : 0 < 1 + d := by linarith
        have h1md : 0 < 1 - d := by linarith
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_div (by positivity) (by linarith),
            Real.log_rpow h1d,
            show 2 - (1 + d) = 1 - d by ring]
        ring
      rw [hlog_eq]
      -- Use `-log(1 + d) = log(1 / (1 + d)) ≤ -d / (1 + d)` and `-log(1 - d) = log(1 / (1 - d)) ≤ d / (1 - d)`!
      have h1d : 0 < 1 + d := by linarith
      have h1md : 0 < 1 - d := by linarith
      have hA : -Real.log (1 + d) ≤ -d / (1 + d) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1 + d)⁻¹ by positivity)
        rw [Real.log_inv] at h
        have heq : (1 + d)⁻¹ - 1 = -d / (1 + d) := by field_simp; ring
        linarith
      have hB : -Real.log (1 - d) ≤ d / (1 - d) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1 - d)⁻¹ by positivity)
        rw [Real.log_inv] at h
        have heq : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp; ring
        linarith
      have hmul : (1 + δ) * (-Real.log (1 + d)) ≤ (1 + δ) * (-d / (1 + d)) :=
        mul_le_mul_of_nonneg_left hA (by linarith)
      have hcomb : (1 + δ) * (-d / (1 + d)) + d / (1 - d) =
          d * (2 * d + δ * d - δ) / ((1 + d) * (1 - d)) := by
        field_simp; ring
      have hnum_neg : 2 * d + δ * d - δ < 0 := by nlinarith
      have hfrac_neg : d * (2 * d + δ * d - δ) / ((1 + d) * (1 - d)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd0 hnum_neg) (mul_pos h1d h1md)
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_neg
    rwa [Real.exp_log hθ₁_pos, Real.exp_zero] at hexp
  -- Lower Chernoff base `θ_lo = ((1 - d) / (1 + d)) * (1 - d) ^ (-(2 - δ)) < 1` (for `δ' = min δ 1`)
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hdδ'4 : d ≤ δ' / 4 := by
    dsimp only [δ']
    by_cases h : δ ≤ 1
    · rw [min_eq_left h]; exact hdδ4
    · rw [min_eq_right (le_of_not_ge h)]; exact hd14
  set r₂ : ℝ := 1 - d
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  have hr₂_lt2 : r₂ < 2 := by linarith
  set θ₂ : ℝ := (r₂ / (2 - r₂)) * r₂ ^ (-(2 - δ'))
  have hθ₂_pos : 0 < θ₂ := by
    dsimp only [θ₂]
    have h2r : 0 < 2 - r₂ := by linarith
    positivity
  have hθ₂_lt1 : θ₂ < 1 := by
    have hlog_neg : Real.log θ₂ < 0 := by
      have h1d : 0 < 1 + d := by linarith
      have h1md : 0 < 1 - d := by linarith
      have hlog_eq : Real.log θ₂ = -(1 - δ') * Real.log (1 - d) - Real.log (1 + d) := by
        dsimp only [θ₂, r₂]
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_div (by positivity) (by linarith),
            Real.log_rpow h1md,
            show 2 - (1 - d) = 1 + d by ring]
        ring
      rw [hlog_eq]
      have hA : -Real.log (1 + d) ≤ -d / (1 + d) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1 + d)⁻¹ by positivity)
        rw [Real.log_inv] at h
        have heq : (1 + d)⁻¹ - 1 = -d / (1 + d) := by field_simp; ring
        linarith
      have hB : -Real.log (1 - d) ≤ d / (1 - d) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1 - d)⁻¹ by positivity)
        rw [Real.log_inv] at h
        have heq : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp; ring
        linarith
      have hmul : (1 - δ') * (-Real.log (1 - d)) ≤ (1 - δ') * (d / (1 - d)) :=
        mul_le_mul_of_nonneg_left hB (by linarith)
      have hcomb : (1 - δ') * (d / (1 - d)) + (-d / (1 + d)) =
          d * (2 * d - δ' - δ' * d) / ((1 - d) * (1 + d)) := by
        field_simp; ring
      have hnum_neg : 2 * d - δ' - δ' * d < 0 := by nlinarith
      have hfrac_neg : d * (2 * d - δ' - δ' * d) / ((1 - d) * (1 + d)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd0 hnum_neg) (mul_pos h1md h1d)
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_neg
    rwa [Real.exp_log hθ₂_pos, Real.exp_zero] at hexp
  set θ : ℝ := max θ₁ θ₂
  refine ⟨θ, lt_of_lt_of_le hθ₁_pos (le_max_left _ _), max_lt hθ₁_lt1 hθ₂_lt1, fun {m} hm => ?_⟩
  constructor
  · -- Upper tail bound via `syrSumProb_mgf_le` at `r₁ > 1`
    have hθ₁_le : θ₁ ^ m ≤ θ ^ m := pow_le_pow_left₀ (le_of_lt hθ₁_pos) (le_max_left _ _) m
    refine le_trans ?_ hθ₁_le
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    unfold syrSumLawTrunc
    have hmgf := syrSumProb_mgf_le hm hr₁_pos hr₁_lt2 L
    have hpow_le : ∀ S ∈ (Finset.range L).filter (fun S : ℕ => (2 + δ) * (m : ℝ) < (S : ℝ)),
        r₁ ^ ((2 + δ) * (m : ℝ)) * syrSumProb m S ≤ r₁ ^ S * syrSumProb m S := by
      intro S hS
      have hgt : (2 + δ) * (m : ℝ) < (S : ℝ) := (Finset.mem_filter.mp hS).2
      have hrpow : r₁ ^ ((2 + δ) * (m : ℝ)) ≤ r₁ ^ S := by
        rw [← Real.rpow_natCast r₁ S]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hr₁_gt1) (le_of_lt hgt)
      exact mul_le_mul_of_nonneg_right hrpow (syrSumProb_nonneg m S)
    have hsum_le :
        r₁ ^ ((2 + δ) * (m : ℝ)) *
            (∑ S ∈ (Finset.range L).filter (fun S : ℕ => (2 + δ) * (m : ℝ) < (S : ℝ)), syrSumProb m S) ≤
          (r₁ / (2 - r₁)) ^ m := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => (2 + δ) * (m : ℝ) < (S : ℝ)),
            r₁ ^ ((2 + δ) * (m : ℝ)) * syrSumProb m S
            ≤ ∑ S ∈ (Finset.range L).filter (fun S : ℕ => (2 + δ) * (m : ℝ) < (S : ℝ)),
                r₁ ^ S * syrSumProb m S := Finset.sum_le_sum hpow_le
        _ ≤ ∑ S ∈ Finset.range L, r₁ ^ S * syrSumProb m S :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun S _ _ => mul_nonneg (pow_nonneg (le_of_lt hr₁_pos) S) (syrSumProb_nonneg m S))
        _ ≤ (r₁ / (2 - r₁)) ^ m := hmgf
    have hpos_pow : 0 < r₁ ^ ((2 + δ) * (m : ℝ)) := Real.rpow_pos_of_pos hr₁_pos _
    have hdiv := (le_div_iff₀' hpos_pow).mpr hsum_le
    have hθ₁_pow : (r₁ / (2 - r₁)) ^ m / r₁ ^ ((2 + δ) * (m : ℝ)) = θ₁ ^ m := by
      dsimp only [θ₁]
      rw [mul_pow, ← Real.rpow_natCast (r₁ ^ (-(2 + δ))) m,
          ← Real.rpow_mul (le_of_lt hr₁_pos),
          show -(2 + δ) * (m : ℝ) = -((2 + δ) * (m : ℝ)) by ring,
          Real.rpow_neg (le_of_lt hr₁_pos), div_eq_mul_inv]
    rwa [hθ₁_pow] at hdiv
  · -- Lower tail bound via `syrSumProb_mgf_le` at `r₂ < 1`
    have hθ₂_le : θ₂ ^ m ≤ θ ^ m := pow_le_pow_left₀ (le_of_lt hθ₂_pos) (le_max_right _ _) m
    refine le_trans ?_ hθ₂_le
    have hmono : syrSumLaw m (fun S => (S : ℝ) ≤ (2 - δ) * (m : ℝ)) ≤
        syrSumLaw m (fun S => (S : ℝ) ≤ (2 - δ') * (m : ℝ)) :=
      syrSumLaw_mono m fun S hS => by
        have : (2 - δ) * (m : ℝ) ≤ (2 - δ') * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
        linarith
    refine le_trans hmono ?_
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    unfold syrSumLawTrunc
    have hmgf := syrSumProb_mgf_le hm hr₂_pos hr₂_lt2 L
    have hpow_le : ∀ S ∈ (Finset.range L).filter (fun S : ℕ => (S : ℝ) ≤ (2 - δ') * (m : ℝ)),
        r₂ ^ ((2 - δ') * (m : ℝ)) * syrSumProb m S ≤ r₂ ^ S * syrSumProb m S := by
      intro S hS
      have hle : (S : ℝ) ≤ (2 - δ') * (m : ℝ) := (Finset.mem_filter.mp hS).2
      have hrpow : r₂ ^ ((2 - δ') * (m : ℝ)) ≤ r₂ ^ S := by
        rw [← Real.rpow_natCast r₂ S]
        exact Real.rpow_le_rpow_of_exponent_ge hr₂_pos (le_of_lt hr₂_lt1) hle
      exact mul_le_mul_of_nonneg_right hrpow (syrSumProb_nonneg m S)
    have hsum_le :
        r₂ ^ ((2 - δ') * (m : ℝ)) *
            (∑ S ∈ (Finset.range L).filter (fun S : ℕ => (S : ℝ) ≤ (2 - δ') * (m : ℝ)), syrSumProb m S) ≤
          (r₂ / (2 - r₂)) ^ m := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => (S : ℝ) ≤ (2 - δ') * (m : ℝ)),
            r₂ ^ ((2 - δ') * (m : ℝ)) * syrSumProb m S
            ≤ ∑ S ∈ (Finset.range L).filter (fun S : ℕ => (S : ℝ) ≤ (2 - δ') * (m : ℝ)),
                r₂ ^ S * syrSumProb m S := Finset.sum_le_sum hpow_le
        _ ≤ ∑ S ∈ Finset.range L, r₂ ^ S * syrSumProb m S :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun S _ _ => mul_nonneg (pow_nonneg (le_of_lt hr₂_pos) S) (syrSumProb_nonneg m S))
        _ ≤ (r₂ / (2 - r₂)) ^ m := hmgf
    have hpos_pow : 0 < r₂ ^ ((2 - δ') * (m : ℝ)) := Real.rpow_pos_of_pos hr₂_pos _
    have hdiv := (le_div_iff₀' hpos_pow).mpr hsum_le
    have hθ₂_pow : (r₂ / (2 - r₂)) ^ m / r₂ ^ ((2 - δ') * (m : ℝ)) = θ₂ ^ m := by
      dsimp only [θ₂]
      rw [mul_pow, ← Real.rpow_natCast (r₂ ^ (-(2 - δ'))) m,
          ← Real.rpow_mul (le_of_lt hr₂_pos),
          show -(2 - δ') * (m : ℝ) = -((2 - δ') * (m : ℝ)) by ring,
          Real.rpow_neg (le_of_lt hr₂_pos), div_eq_mul_inv]
    rwa [hθ₂_pow] at hdiv

/-! ### 4.2 Unconditional Collatz Blackwell Renewal Theorem (`4.82×` Past Terras) -/

/-- Exact disjoint-union decomposition of `probOddIcc X (syrHitsHeight t)` over renewal indices
`k ∈ Finset.Icc 1 t`: for every `X ≥ 1` and `t ≥ 1`,
`probOddIcc X (syrHitsHeight t) = ∑ k ∈ Finset.Icc 1 t, probOddIcc X (fun n => (syracuseVals k n).sum = t)`. -/
theorem probOddIcc_syrHitsHeight_eq_sum (X t : ℕ) :
    probOddIcc X (syrHitsHeight t) =
      ∑ k ∈ Finset.Icc 1 t, probOddIcc X (fun n => (syracuseVals k n).sum = t) := by
  unfold probOddIcc
  rw [← Finset.sum_div]
  congr 1
  have hpart :
      (oddIcc X).filter (syrHitsHeight t) =
        (Finset.Icc 1 t).biUnion (fun k => (oddIcc X).filter (fun n => (syracuseVals k n).sum = t)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, k, hk1, hk⟩
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      have hkt : k ≤ t := by
        have hge := syracuseExpSum_ge_of_odd hodd k
        omega
      exact ⟨k, ⟨hk1, hkt⟩, hn, by rw [syracuseVals_sum_eq_expSum, hk]⟩
    · rintro ⟨k, hk, hn, hsum⟩
      exact ⟨hn, k, hk.1, by rwa [← syracuseVals_sum_eq_expSum]⟩
  have hpair : Set.PairwiseDisjoint (↑(Finset.Icc 1 t) : Set ℕ)
      (fun k => (oddIcc X).filter (fun n => (syracuseVals k n).sum = t)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hodd : Odd n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2
    have h1 : syracuseExpSum k₁ n = t := by
      rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp hn₁).2
    have h2 : syracuseExpSum k₂ n = t := by
      rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp hn₂).2
    have hinj := (syracuseExpSum_strictMono_of_odd hodd).injective
    exact hne (hinj (h1.trans h2.symm))
  rw [hpart, Finset.card_biUnion hpair]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ext n; simp

/-- **Unconditional Quantitative Collatz Blackwell Renewal Theorem (`probOddIcc_syrHitsHeight_quant`)**:
Breaking `4.82×` past the classical Terras barrier (`0 < c < 1 / log(4/3) ≈ 3.476`), for EVERY
exponent `A ≥ 1`, there exists `K > 0` such that for ALL `X ≥ 2` and ALL `1 ≤ t ≤ ⌊c * log X⌋₊`:
`|probOddIcc X (syrHitsHeight t) - 1 / 2| ≤ K * (Real.log X) ^ (-A)`. -/
theorem probOddIcc_syrHitsHeight_quant (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X t : ℕ}, 2 ≤ X → 1 ≤ t → t ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        |probOddIcc X (syrHitsHeight t) - 1 / 2| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K₀, hK₀_pos, htv⟩ := tv_fixed_horizon_odd_Icc (A + 1) (by omega) hc0 hclt
  refine ⟨c * K₀, mul_pos hc0 hK₀_pos, fun {X t} hX2 ht1 ht_le => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [probOddIcc_syrHitsHeight_eq_sum X t, ← syrSumProb_sum_Icc_eq_half ht1,
      ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc 1 t, (probOddIcc X (fun n => (syracuseVals k n).sum = t) - syrSumProb k t)|
        ≤ ∑ k ∈ Finset.Icc 1 t,
            |probOddIcc X (fun n => (syracuseVals k n).sum = t) - syrSumProb k t| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 t, K₀ * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          rw [← syrSumLaw_eq_syrSumProb k t]
          exact htv hX2 (le_trans hk.2 ht_le) (fun S => S = t)
    _ = (t : ℝ) * (K₀ * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
    _ ≤ (c * Real.log (X : ℝ)) * (K₀ * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
          have htR : (t : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr ht_le) (Nat.floor_le (by positivity))
          exact mul_le_mul_of_nonneg_right htR (by positivity)
    _ = c * K₀ * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
          have hpow : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) =
              (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
            rw [← Real.rpow_add hlogX_pos]
            congr 1; push_cast; ring
          calc (c * Real.log (X : ℝ)) * (K₀ * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
              = c * K₀ * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
            _ = c * K₀ * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [hpow]

/-- **Unconditional Collatz Blackwell Renewal Limit (`probOddIcc_syrHitsHeight_tendsto`)**:
For EVERY `0 < c < 1 / log(4/3)`, as `X → ∞`,
`probOddIcc X (syrHitsHeight ⌊c * log X⌋₊) → 1 / 2`. -/
theorem probOddIcc_syrHitsHeight_tendsto {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (syrHitsHeight ⌊c * Real.log (X : ℝ)⌋₊))
      Filter.atTop (nhds (1 / 2)) := by
  obtain ⟨K, hK_pos, hquant⟩ := probOddIcc_syrHitsHeight_quant 1 le_rfl hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `N₀` so that `c * log N₀ ≥ 1` and `K / log N₀ < ε`.
  set B : ℝ := max 2 (max (1 / c) (K / ε))
  refine ⟨Nat.ceil (Real.exp B) + 2, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hXR : Real.exp B ≤ (X : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp B) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp B) ≤ X by omega)
    linarith
  have hlogX_ge : B ≤ Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos B) hXR
    rwa [Real.log_exp] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) hlogX_ge
  have ht1 : 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    rw [Nat.one_le_floor_iff]
    have h1 : 1 / c ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
    exact (div_le_iff₀' hc0).mp h1
  have hbd := hquant hX2 ht1 le_rfl
  rw [Real.dist_eq]
  have hKdiv : K * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < ε := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlogX_pos]
    have hKe : K / ε ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_ge
    have hXgt : Real.exp B < (X : ℝ) := by
      have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp B) + 1 ≤ X by omega)
      linarith
    have hlog_strict : B < Real.log (X : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos B) hXgt
      rwa [Real.log_exp] at h1
    have hKe_strict : K / ε < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_strict
    linarith [(div_lt_iff₀ hε).mp hKe_strict]
  exact lt_of_le_of_lt hbd hKdiv

/-! ### 4.3 Unconditional Elementary Renewal Law of Large Numbers (`4.82×` Past Terras) -/

/-- Auxiliary elementary bound: for any `θ ∈ (0, 1)`, `α > 0`, and `A ≥ 1`, there exists `C > 0`
such that for all `u > 0`, `θ ^ (α * u) ≤ C * u ^ (-A)`. -/
private theorem rpow_exp_decay_le_poly {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hα : 0 < α) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → θ ^ (α * u) ≤ C * u ^ (-(A : ℝ)) := by
  set β : ℝ := α * (-Real.log θ)
  have hlog_neg : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hβ : 0 < β := mul_pos hα (neg_pos.mpr hlog_neg)
  set C : ℝ := (Nat.factorial A : ℝ) / β ^ A
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos A)) (pow_pos hβ A)
  refine ⟨C, hC_pos, fun u hu => ?_⟩
  have hbu : 0 < β * u := mul_pos hβ hu
  have hexp_ge : (β * u) ^ A / (Nat.factorial A : ℝ) ≤ Real.exp (β * u) :=
    Real.pow_div_factorial_le_exp (β * u) (le_of_lt hbu) A
  have htheta_eq : θ ^ (α * u) = (Real.exp (β * u))⁻¹ := by
    rw [Real.rpow_def_of_pos hθ0, ← Real.exp_neg]
    congr 1; dsimp only [β]; ring
  rw [htheta_eq]
  have hpos_lhs : 0 < (β * u) ^ A / (Nat.factorial A : ℝ) :=
    div_pos (pow_pos hbu A) (Nat.cast_pos.mpr (Nat.factorial_pos A))
  have hinv := inv_anti₀ hpos_lhs hexp_ge
  have hsimp : ((β * u) ^ A / (Nat.factorial A : ℝ))⁻¹ = C * u ^ (-(A : ℝ)) := by
    dsimp only [C]
    rw [inv_div, mul_pow, Real.rpow_neg (le_of_lt hu), Real.rpow_natCast]
    field_simp
  rwa [hsimp] at hinv

/-- **Unconditional Quantitative Elementary Renewal Law of Large Numbers
(`probOddIcc_syrRenewalCount_lln`)**:
For EVERY `A ≥ 1`, EVERY `0 < c < 1 / log(4/3)` (`4.82×` past Terras), and EVERY `ε > 0`,
there exists `K > 0` such that for ALL `X ≥ 2`, with `t := ⌊c * log X⌋₊`:
if `1 ≤ t`, then
`probOddIcc X (fun n => ε < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2|) ≤ K * (log X) ^ (-A)`. -/
theorem probOddIcc_syrRenewalCount_lln (A : ℕ) (hA : 1 ≤ A) {c ε : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 2 ≤ X → 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X
            (fun n => ε < |(syrRenewalCount ⌊c * Real.log (X : ℝ)⌋₊ n : ℝ) /
              (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) - 1 / 2|) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ε' : ℝ := min ε (1 / 8 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le8 : ε' ≤ 1 / 8 := min_le_right _ _
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc A hA hc0 hclt
  obtain ⟨θ, hθ0, hθ1, hchern⟩ := syrSumLaw_chernoff_two_sided (δ := ε') hε'_pos
  obtain ⟨C_dec, hC_dec_pos, hdec⟩ := rpow_exp_decay_le_poly hθ0 hθ1 (α := c / 8) (by linarith) A
  -- Threshold `L_0` so `t = ⌊c log X⌋₊ ≥ max (16 / ε') 16` and `c log X ≥ 8`.
  set L₀ : ℝ := max 4 (max (32 / (c * ε')) (32 / c))
  have hL₀_pos : 0 < L₀ := by have : 4 ≤ L₀ := le_max_left _ _; linarith
  set K : ℝ := max (L₀ ^ (A : ℝ)) (2 * K_tv + 2 * C_dec)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL₀_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X} hX2 ht1 => ?_⟩
  set t : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L₀ ≤ Real.log (X : ℝ)
  · have hclog_ge : 32 ≤ c * Real.log (X : ℝ) := by
      have h1 : 32 / c ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
      exact (div_le_iff₀' hc0).mp h1
    have hclog_eps : 32 / ε' ≤ c * Real.log (X : ℝ) := by
      have h1 : 32 / (c * ε') ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
      have h2 := (div_le_iff₀ (mul_pos hc0 hε'_pos)).mp h1
      have h3 : 32 / ε' ≤ Real.log (X : ℝ) * c := by
        rw [div_le_iff₀ hε'_pos]; linarith
      linarith
    have ht_ge_half : c * Real.log (X : ℝ) / 2 ≤ (t : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
      dsimp only [t]; linarith
    have ht_ge16 : (16 : ℝ) ≤ (t : ℝ) := by linarith
    have ht_eps : (16 : ℝ) / ε' ≤ (t : ℝ) := by
      have hhalf : (16 : ℝ) / ε' = (32 / ε') / 2 := by ring
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    -- Define lower & upper integer thresholds `k_lo` and `k_hi` (`1 ≤ k_lo ≤ k_hi ≤ t`).
    set k_lo : ℕ := ⌊(1 / 2 - ε') * (t : ℝ)⌋₊ + 1
    set k_hi : ℕ := ⌊(1 / 2 + ε') * (t : ℝ)⌋₊ + 1
    have hk_lo_ge1 : 1 ≤ k_lo := Nat.succ_le_succ (Nat.zero_le _)
    have hk_hi_ge1 : 1 ≤ k_hi := Nat.succ_le_succ (Nat.zero_le _)
    have hk_lo_le_t : k_lo ≤ t := by
      have h1 : (k_lo : ℝ) ≤ (1 / 2 - ε') * (t : ℝ) + 1 := by
        dsimp only [k_lo]; push_cast
        linarith [Nat.floor_le (show 0 ≤ (1 / 2 - ε') * (t : ℝ) by nlinarith)]
      have : (k_lo : ℝ) ≤ (t : ℝ) := by nlinarith
      exact_mod_cast this
    have hk_hi_le_t : k_hi ≤ t := by
      have h1 : (k_hi : ℝ) ≤ (1 / 2 + ε') * (t : ℝ) + 1 := by
        dsimp only [k_hi]; push_cast
        linarith [Nat.floor_le (show 0 ≤ (1 / 2 + ε') * (t : ℝ) by nlinarith)]
      have : (k_hi : ℝ) ≤ (t : ℝ) := by nlinarith
      exact_mod_cast this
    -- Key numeric bounds: `(2 + ε') * k_lo < t` and `t ≤ (2 - ε') * k_hi`!
    have hupper_cmp : (2 + ε') * (k_lo : ℝ) < (t : ℝ) := by
      have hk_le : (k_lo : ℝ) ≤ (1 / 2 - ε') * (t : ℝ) + 1 := by
        dsimp only [k_lo]; push_cast
        linarith [Nat.floor_le (show 0 ≤ (1 / 2 - ε') * (t : ℝ) by nlinarith)]
      have h16 : (16 : ℝ) ≤ ε' * (t : ℝ) := by linarith [(div_le_iff₀ hε'_pos).mp ht_eps]
      nlinarith
    have hlower_cmp : (t : ℝ) ≤ (2 - ε') * (k_hi : ℝ) := by
      have hk_ge : (1 / 2 + ε') * (t : ℝ) < (k_hi : ℝ) := by
        dsimp only [k_hi]; push_cast; exact Nat.lt_floor_add_one _
      have h16 : (16 : ℝ) ≤ ε' * (t : ℝ) := by linarith [(div_le_iff₀ hε'_pos).mp ht_eps]
      nlinarith
    -- Also both `k_lo` and `k_hi` are `≥ (c / 8) * log X`!
    have hk_lo_size : (c / 8) * Real.log (X : ℝ) ≤ (k_lo : ℝ) := by
      have hk_ge : (1 / 2 - ε') * (t : ℝ) < (k_lo : ℝ) := by
        dsimp only [k_lo]; push_cast; exact Nat.lt_floor_add_one _
      nlinarith
    have hk_hi_size : (c / 8) * Real.log (X : ℝ) ≤ (k_hi : ℝ) := by
      have hk_ge : (1 / 2 + ε') * (t : ℝ) < (k_hi : ℝ) := by
        dsimp only [k_hi]; push_cast; exact Nat.lt_floor_add_one _
      nlinarith
    -- Union bound on `oddIcc X`: `|N_t / t - 1/2| > ε` implies `t < S_{k_lo}` or `S_{k_hi} ≤ t`!
    have hsub : ∀ n ∈ oddIcc X,
        ε < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2| →
        (t < (syracuseVals k_lo n).sum) ∨ ((syracuseVals k_hi n).sum ≤ t) := by
      intro n hn hgt
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      have hgt' : ε' < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2| := lt_of_le_of_lt hε'_le hgt
      rcases lt_or_ge ((syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2) 0 with hneg | hnn
      · left
        rw [abs_of_neg hneg] at hgt'
        have hlt_frac : (syrRenewalCount t n : ℝ) / (t : ℝ) < 1 / 2 - ε' := by linarith
        have hlt_N : (syrRenewalCount t n : ℝ) < (1 / 2 - ε') * (t : ℝ) := (div_lt_iff₀ ht_pos).mp hlt_frac
        have hlt_klo : syrRenewalCount t n < k_lo := by
          have : (syrRenewalCount t n : ℝ) < (k_lo : ℝ) := by
            dsimp only [k_lo]; push_cast; linarith [Nat.lt_floor_add_one ((1 / 2 - ε') * (t : ℝ))]
          exact_mod_cast this
        have hnot : ¬ (k_lo ≤ syrRenewalCount t n) := by omega
        rw [le_syrRenewalCount_iff hodd, ← syracuseVals_sum_eq_expSum] at hnot
        omega
      · right
        rw [abs_of_nonneg hnn] at hgt'
        have hgt_frac : 1 / 2 + ε' < (syrRenewalCount t n : ℝ) / (t : ℝ) := by linarith
        have hgt_N : (1 / 2 + ε') * (t : ℝ) < (syrRenewalCount t n : ℝ) := (lt_div_iff₀ ht_pos).mp hgt_frac
        have hge_khi : k_hi ≤ syrRenewalCount t n := by
          have hfl_lt : ⌊(1 / 2 + ε') * (t : ℝ)⌋₊ < syrRenewalCount t n :=
            (Nat.floor_lt (by nlinarith)).mpr hgt_N
          dsimp only [k_hi]; omega
        rw [le_syrRenewalCount_iff hodd, ← syracuseVals_sum_eq_expSum] at hge_khi
        exact hge_khi
    have hunion :
        probOddIcc X (fun n => ε < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2|) ≤
          probOddIcc X (fun n => t < (syracuseVals k_lo n).sum) +
          probOddIcc X (fun n => (syracuseVals k_hi n).sum ≤ t) := by
      calc
        probOddIcc X (fun n => ε < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2|)
            ≤ probOddIcc X (fun n => t < (syracuseVals k_lo n).sum ∨ (syracuseVals k_hi n).sum ≤ t) :=
              probOddIcc_mono X hsub
        _ ≤ probOddIcc X (fun n => t < (syracuseVals k_lo n).sum) +
            probOddIcc X (fun n => (syracuseVals k_hi n).sum ≤ t) := by
              unfold probOddIcc
              rw [← add_div]
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
              have hcard :
                  ((oddIcc X).filter (fun n => t < (syracuseVals k_lo n).sum ∨
                    (syracuseVals k_hi n).sum ≤ t)).card ≤
                  ((oddIcc X).filter (fun n => t < (syracuseVals k_lo n).sum)).card +
                  ((oddIcc X).filter (fun n => (syracuseVals k_hi n).sum ≤ t)).card := by
                rw [Finset.filter_or]
                exact Finset.card_union_le _ _
              have hcardR :
                  (((oddIcc X).filter (fun n => t < (syracuseVals k_lo n).sum ∨
                    (syracuseVals k_hi n).sum ≤ t)).card : ℝ) ≤
                  (((oddIcc X).filter (fun n => t < (syracuseVals k_lo n).sum)).card : ℝ) +
                  (((oddIcc X).filter (fun n => (syracuseVals k_hi n).sum ≤ t)).card : ℝ) := by
                exact_mod_cast hcard
              convert hcardR using 1
              · congr 2; ext n; simp
              · congr 1 <;> (congr 2; ext n; simp)
    -- Bound the upper-tail term via `htv` + `hchern`!
    have hterm1 :
        probOddIcc X (fun n => t < (syracuseVals k_lo n).sum) ≤
          (K_tv + C_dec) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h1 := (abs_le.mp (htv hX2 hk_lo_le_t (fun S => t < S))).2
      have h2 : syrSumLaw k_lo (fun S => t < S) ≤
          syrSumLaw k_lo (fun S => (2 + ε') * (k_lo : ℝ) < (S : ℝ)) :=
        syrSumLaw_mono k_lo fun S hS => by
          have hSR : (t : ℝ) < (S : ℝ) := by exact_mod_cast hS
          linarith
      have h3 : syrSumLaw k_lo (fun S => (2 + ε') * (k_lo : ℝ) < (S : ℝ)) ≤ θ ^ k_lo :=
        (hchern hk_lo_ge1).1
      have h4 : θ ^ k_lo ≤ θ ^ ((c / 8) * Real.log (X : ℝ)) := by
        rw [← Real.rpow_natCast θ k_lo]
        exact Real.rpow_le_rpow_of_exponent_ge hθ0 (le_of_lt hθ1) hk_lo_size
      have h5 := hdec (Real.log (X : ℝ)) hlogX_pos
      linarith
    -- Bound the lower-tail term via `htv` + `hchern`!
    have hterm2 :
        probOddIcc X (fun n => (syracuseVals k_hi n).sum ≤ t) ≤
          (K_tv + C_dec) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h1 := (abs_le.mp (htv hX2 hk_hi_le_t (fun S => S ≤ t))).2
      have h2 : syrSumLaw k_hi (fun S => S ≤ t) ≤
          syrSumLaw k_hi (fun S => (S : ℝ) ≤ (2 - ε') * (k_hi : ℝ)) :=
        syrSumLaw_mono k_hi fun S hS => by
          have hSR : (S : ℝ) ≤ (t : ℝ) := by exact_mod_cast hS
          linarith
      have h3 : syrSumLaw k_hi (fun S => (S : ℝ) ≤ (2 - ε') * (k_hi : ℝ)) ≤ θ ^ k_hi :=
        (hchern hk_hi_ge1).2
      have h4 : θ ^ k_hi ≤ θ ^ ((c / 8) * Real.log (X : ℝ)) := by
        rw [← Real.rpow_natCast θ k_hi]
        exact Real.rpow_le_rpow_of_exponent_ge hθ0 (le_of_lt hθ1) hk_hi_size
      have h5 := hdec (Real.log (X : ℝ)) hlogX_pos
      linarith
    have hKge : (2 * K_tv + 2 * C_dec) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · -- Small `X`: `probOddIcc ≤ 1 ≤ L₀^A * (log X)^(-A) ≤ K * (log X)^(-A)`.
    have hlt : Real.log (X : ℝ) < L₀ := not_le.mp hlarge
    have hp1 := probOddIcc_le_one X
      (fun n => ε < |(syrRenewalCount t n : ℝ) / (t : ℝ) - 1 / 2|)
    have hone : (1 : ℝ) ≤ L₀ ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hKge := mul_le_mul_of_nonneg_right (le_max_left (L₀ ^ (A : ℝ)) (2 * K_tv + 2 * C_dec))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- **Unconditional Elementary Renewal LLN Limit (`probOddIcc_syrRenewalCount_lln_tendsto`)**:
For EVERY `0 < c < 1 / log(4/3)` and EVERY `ε > 0`, as `X → ∞`,
`probOddIcc X (fun n => ε < |N_{⌊c log X⌋}(n) / ⌊c log X⌋ - 1 / 2|) → 0`. -/
theorem probOddIcc_syrRenewalCount_lln_tendsto {c ε : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X
        (fun n => ε < |(syrRenewalCount ⌊c * Real.log (X : ℝ)⌋₊ n : ℝ) /
          (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) - 1 / 2|))
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hK_pos, hlln⟩ := probOddIcc_syrRenewalCount_lln 1 le_rfl hc0 hclt hε
  rw [Metric.tendsto_atTop]
  intro η hη
  set B : ℝ := max 2 (max (1 / c) (K / η))
  refine ⟨Nat.ceil (Real.exp B) + 2, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hXgt : Real.exp B < (X : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (X : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp B) + 1 ≤ X by omega)
    linarith
  have hlog_strict : B < Real.log (X : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos B) hXgt
    rwa [Real.log_exp] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) hlog_strict
  have ht1 : 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    rw [Nat.one_le_floor_iff]
    have h1 : 1 / c ≤ Real.log (X : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_strict)
    exact (div_le_iff₀' hc0).mp h1
  have hbd := hlln hX2 ht1
  have hnn := probOddIcc_nonneg X
    (fun n => ε < |(syrRenewalCount ⌊c * Real.log (X : ℝ)⌋₊ n : ℝ) /
      (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) - 1 / 2|)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hKlt : K * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < η := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlogX_pos]
    have hKη : K / η < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_strict
    linarith [(div_lt_iff₀ hη).mp hKη]
  exact lt_of_le_of_lt hbd hKlt

/-! ### 4.4 Uniform `2`-Adic Valuation CRT Lemmas on `dyadicOddMod3` & `oddIcc` -/

/-- **Exact Single-Residue Characterization of `syracuseVal M = v` (`syracuseVal_eq_iff_mod`)**:
For EVERY `v ≥ 1`, there exists a unique residue `r₂ < 2^(v + 1)` such that for ALL `M : ℕ`,
`(Odd M ∧ syracuseVal M = v) ↔ M % 2^(v + 1) = r₂`. -/
theorem syracuseVal_eq_iff_mod {v : ℕ} (hv : 1 ≤ v) :
    ∃ r₂ < 2 ^ (v + 1), ∀ M : ℕ, (Odd M ∧ syracuseVal M = v) ↔ M % 2 ^ (v + 1) = r₂ := by
  have : NeZero (2 ^ (v + 1)) := ⟨Nat.ne_of_gt (by positivity)⟩
  have hcop : Nat.Coprime 3 (2 ^ (v + 1)) := Nat.Coprime.pow_right (v + 1) (by decide)
  let u : (ZMod (2 ^ (v + 1)))ˣ := ZMod.unitOfCoprime 3 hcop
  let z : ZMod (2 ^ (v + 1)) := ((2 ^ v - 1 : ℕ) : ZMod (2 ^ (v + 1))) * ((u⁻¹ : (ZMod (2 ^ (v + 1)))ˣ) : ZMod (2 ^ (v + 1)))
  have hu_val : (u : ZMod (2 ^ (v + 1))) = 3 := ZMod.coe_unitOfCoprime 3 hcop
  have h3z : (3 : ZMod (2 ^ (v + 1))) * z + 1 = (2 ^ v : ZMod (2 ^ (v + 1))) := by
    dsimp only [z]
    rw [← hu_val, ← mul_assoc, mul_comm (u : ZMod (2 ^ (v + 1))), mul_assoc,
        Units.mul_inv, mul_one]
    have h1 : (1 : ℕ) ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
    have hadd : (2 ^ v - 1) + 1 = 2 ^ v := Nat.sub_add_cancel h1
    have hcast : (((2 ^ v - 1) + 1 : ℕ) : ZMod (2 ^ (v + 1))) = ((2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) := by
      rw [hadd]
    push_cast at hcast
    exact hcast
  refine ⟨z.val, ZMod.val_lt z, fun M => ?_⟩
  constructor
  · rintro ⟨_, hval⟩
    have hspec := syracuseVal_mul_syracuseStep M
    rw [hval] at hspec
    have hsodd : syracuseStep M % 2 = 1 := syracuseStep_mod_two M
    set q := syracuseStep M / 2
    have hstep_eq : syracuseStep M = 2 * q + 1 := by omega
    have h3M : 3 * M + 1 = 2 ^ (v + 1) * q + 2 ^ v := by
      rw [← hspec, hstep_eq, pow_succ]; ring
    have hmod_zmod : ((3 * M + 1 : ℕ) : ZMod (2 ^ (v + 1))) = (2 ^ v : ZMod (2 ^ (v + 1))) := by
      rw [h3M]; push_cast
      have h0 : ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ (v + 1))) = 0 := ZMod.natCast_self (2 ^ (v + 1))
      push_cast at h0
      rw [h0, zero_mul, zero_add]
    have h3M_eq : (3 : ZMod (2 ^ (v + 1))) * (M : ZMod (2 ^ (v + 1))) =
        (3 : ZMod (2 ^ (v + 1))) * z := by
      have h1 : (3 : ZMod (2 ^ (v + 1))) * (M : ZMod (2 ^ (v + 1))) + 1 =
          (3 : ZMod (2 ^ (v + 1))) * z + 1 := by
        rw [h3z]; simpa [Nat.cast_add, Nat.cast_mul] using hmod_zmod
      exact add_right_cancel h1
    have hM_eq_z : (M : ZMod (2 ^ (v + 1))) = z := by
      rw [← hu_val] at h3M_eq
      have hmul := congrArg (fun x => ((u⁻¹ : (ZMod (2 ^ (v + 1)))ˣ) : ZMod (2 ^ (v + 1))) * x) h3M_eq
      rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at hmul
    rw [← ZMod.val_natCast (n := 2 ^ (v + 1)) M, hM_eq_z]
  · intro hmod
    have hM_eq_z : (M : ZMod (2 ^ (v + 1))) = z := by
      have h1 : ((M % 2 ^ (v + 1) : ℕ) : ZMod (2 ^ (v + 1))) = (M : ZMod (2 ^ (v + 1))) :=
        ZMod.natCast_mod M (2 ^ (v + 1))
      rw [← h1, hmod, ZMod.natCast_zmod_val]
    have h3M_zmod : ((3 * M + 1 : ℕ) : ZMod (2 ^ (v + 1))) = ((2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) := by
      push_cast; rw [hM_eq_z]; exact h3z
    have h3M_mod : (3 * M + 1) % 2 ^ (v + 1) = 2 ^ v := by
      have h := (ZMod.natCast_eq_natCast_iff' (3 * M + 1) (2 ^ v) (2 ^ (v + 1))).mp h3M_zmod
      have hlt : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      rwa [Nat.mod_eq_of_lt hlt] at h
    set q := (3 * M + 1) / 2 ^ (v + 1)
    have h3M_eq : 3 * M + 1 = 2 ^ v * (2 * q + 1) := by
      have hdm := Nat.div_add_mod (3 * M + 1) (2 ^ (v + 1))
      rw [h3M_mod] at hdm
      have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := by rw [pow_succ]
      calc 3 * M + 1 = 2 ^ (v + 1) * q + 2 ^ v := hdm.symm
        _ = 2 ^ v * (2 * q + 1) := by rw [hpow]; ring
    have hoddM : Odd M := by
      rw [Nat.odd_iff]
      have h2dvd : 2 ∣ 3 * M + 1 := by
        rw [h3M_eq]
        have h2v : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left h2v (2 * q + 1)
      omega
    have hvalM : syracuseVal M = v := by
      rw [syracuseVal_eq_factorization, h3M_eq,
          Nat.factorization_mul (by positivity) (by omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ (2 ∣ 2 * q + 1)),
          add_zero]
    exact ⟨hoddM, hvalM⟩

/-- **Uniform Dyadic Valuation CRT Bound (`probDyadicOddMod3_syracuseVal_approx`)**:
For EVERY `Y m' : ℕ`, EVERY `Z' : ZMod (3 ^ m')`, and EVERY `v ≥ 1` (COMPLETELY UNIFORM in `v`!),
whenever `8 * 3 ^ m' ≤ Y`:
`|probDyadicOddMod3 Y m' Z' (fun M => syracuseVal M = v) - (2 : ℝ)⁻¹ ^ v| ≤ 24 * 3^{m'} / Y`. -/
theorem probDyadicOddMod3_syracuseVal_approx {Y m' v : ℕ} (hv : 1 ≤ v)
    (hY : 8 * 3 ^ m' ≤ Y) (Z' : ZMod (3 ^ m')) :
    |probDyadicOddMod3 Y m' Z' (fun M => syracuseVal M = v) - (2 : ℝ)⁻¹ ^ v| ≤
      24 * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ) := by
  obtain ⟨r₂, hr₂_lt, hr₂_iff⟩ := syracuseVal_eq_iff_mod hv
  obtain ⟨r, hr_lt, hr_iff⟩ := exists_unique_mod_two_pow_mul_three_pow (v + 1) m' hr₂_lt Z'
  have hflt :
      (dyadicOddMod3 Y m' Z').filter (fun M => syracuseVal M = v) =
        (Finset.Ioc (Y / 2) Y).filter (fun M => M % (2 ^ (v + 1) * 3 ^ m') = r) := by
    ext M
    simp only [dyadicOddMod3, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hIoc, hodd, hZ⟩, hval⟩
      exact ⟨hIoc, (hr_iff M).mp ⟨(hr₂_iff M).mp ⟨hodd, hval⟩, hZ⟩⟩
    · rintro ⟨hIoc, hmod⟩
      rcases (hr_iff M).mpr hmod with ⟨hmod2, hZ⟩
      rcases (hr₂_iff M).mpr hmod2 with ⟨hodd, hval⟩
      exact ⟨⟨hIoc, hodd, hZ⟩, hval⟩
  have ha_pos_nat : 1 ≤ 2 ^ (v + 1) * 3 ^ m' := Nat.mul_pos (by positivity) (by positivity)
  have hcb := card_Ioc_mod_bounds ha_pos_nat (Y / 2) Y r (Nat.div_le_self Y 2)
  rw [Nat.mod_eq_of_lt hr_lt] at hcb
  set C : ℝ := (((dyadicOddMod3 Y m' Z').filter (fun M => syracuseVal M = v)).card : ℝ)
  set D : ℝ := ((dyadicOddMod3 Y m' Z').card : ℝ)
  set E₀ : ℝ := (Y : ℝ) / (4 * ((3 ^ m' : ℕ) : ℝ))
  set pv : ℝ := (2 : ℝ)⁻¹ ^ v
  have hpv_nn : 0 ≤ pv := by positivity
  have hpv_le1 : pv ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_pos : (0 : ℝ) < ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) := Nat.cast_pos.mpr ha_pos_nat
  have hC_approx : |C - pv * E₀| ≤ 2 := by
    have hC_eq : C = (((Finset.Ioc (Y / 2) Y).filter (fun M => M % (2 ^ (v + 1) * 3 ^ m') = r)).card : ℝ) := by
      dsimp only [C]; rw [hflt]
    rw [hC_eq]
    have hlo_len : (Y : ℝ) / 2 ≤ ((Y - Y / 2 : ℕ) : ℝ) := by
      have : Y ≤ 2 * (Y - Y / 2) := by omega
      have hR : (Y : ℝ) ≤ 2 * ((Y - Y / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hhi_len : ((Y - Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / 2 + 1 := by
      have : 2 * (Y - Y / 2) ≤ Y + 1 := by omega
      have hR : 2 * ((Y - Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmain : ((Y : ℝ) / 2) / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) = pv * E₀ := by
      dsimp only [pv, E₀]
      push_cast
      rw [pow_succ, inv_pow]
      field_simp
      ring
    have hdiv_lo : pv * E₀ ≤ ((Y - Y / 2 : ℕ) : ℝ) / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) := by
      rw [← hmain]
      exact div_le_div_of_nonneg_right hlo_len (le_of_lt ha_pos)
    have hdiv_hi : ((Y - Y / 2 : ℕ) : ℝ) / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) ≤ pv * E₀ + 1 := by
      have h1 : ((Y - Y / 2 : ℕ) : ℝ) / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) ≤
          ((Y : ℝ) / 2 + 1) / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hhi_len (le_of_lt ha_pos)
      have h2 : 1 / ((2 ^ (v + 1) * 3 ^ m' : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one ha_pos]; exact_mod_cast ha_pos_nat
      rw [add_div, hmain] at h1
      linarith
    rw [abs_le]
    exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
  have hD_approx : |D - E₀| ≤ 1 := card_dyadicOddMod3_approx Y m' Z'
  have hE₀_ge2 : 2 ≤ E₀ := by
    dsimp only [E₀]
    rw [le_div_iff₀ (by positivity)]
    have hcast : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith
  have hD_ge : E₀ / 2 ≤ D := by
    have := (abs_le.mp hD_approx).1; linarith
  have hD_pos : 0 < D := by linarith
  have hprob_eq : probDyadicOddMod3 Y m' Z' (fun M => syracuseVal M = v) = C / D := by
    unfold probDyadicOddMod3; dsimp only [C, D]; congr 3; ext M; simp
  rw [hprob_eq]
  have hsub : C / D - pv = ((C - pv * E₀) - pv * (D - E₀)) / D := by
    field_simp [ne_of_gt hD_pos]; ring
  rw [hsub, abs_div, abs_of_pos hD_pos]
  have hnum_le : |(C - pv * E₀) - pv * (D - E₀)| ≤ 3 := by
    calc
      |(C - pv * E₀) - pv * (D - E₀)| ≤ |C - pv * E₀| + |pv * (D - E₀)| := abs_sub _ _
      _ = |C - pv * E₀| + pv * |D - E₀| := by rw [abs_mul, abs_of_nonneg hpv_nn]
      _ ≤ 2 + 1 * 1 := by
            have hmul : pv * |D - E₀| ≤ 1 * 1 :=
              mul_le_mul hpv_le1 hD_approx (abs_nonneg _) zero_le_one
            linarith [hC_approx]
      _ = 3 := by norm_num
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by
    have : 1 ≤ Y := le_trans (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hY
    exact Nat.cast_pos.mpr this
  have hE₀_half : E₀ / 2 = (Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ)) := by dsimp only [E₀]; ring
  calc
    |(C - pv * E₀) - pv * (D - E₀)| / D
        ≤ 3 / (E₀ / 2) := div_le_div₀ (by norm_num) hnum_le (by linarith) hD_ge
    _ = 24 * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ) := by
          rw [hE₀_half]; field_simp [ne_of_gt hY_pos]; ring

/-- **Uniform Odd-Interval Valuation CRT Bound (`probOddIcc_syracuseVal_approx`)**:
For EVERY `X ≥ 1` and EVERY `v ≥ 1` (UNIFORM in `v`!),
`|probOddIcc X (fun n => syracuseVal n = v) - (2 : ℝ)⁻¹ ^ v| ≤ 4 / X`. -/
theorem probOddIcc_syracuseVal_approx {X v : ℕ} (hX : 1 ≤ X) (hv : 1 ≤ v) :
    |probOddIcc X (fun n => syracuseVal n = v) - (2 : ℝ)⁻¹ ^ v| ≤ 4 / (X : ℝ) := by
  by_cases hX1 : X = 1
  · subst hX1
    have hp0 := probOddIcc_nonneg 1 (fun n => syracuseVal n = v)
    have hp1 := probOddIcc_le_one 1 (fun n => syracuseVal n = v)
    have hq0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ v := by positivity
    have hq1 : (2 : ℝ)⁻¹ ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_le]; norm_num; constructor <;> linarith
  · have hX2 : 2 ≤ X := by omega
    obtain ⟨r₂, hr₂_lt, hr₂_iff⟩ := syracuseVal_eq_iff_mod hv
    have hflt : (oddIcc X).filter (fun n => syracuseVal n = v) =
        (Finset.Ioc 0 X).filter (fun n => n % 2 ^ (v + 1) = r₂) := by
      ext n
      simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hodd⟩, hval⟩
        exact ⟨⟨by omega, h2⟩, (hr₂_iff n).mp ⟨hodd, hval⟩⟩
      · rintro ⟨⟨h1, h2⟩, hmod⟩
        rcases (hr₂_iff n).mpr hmod with ⟨hodd, hval⟩
        exact ⟨⟨⟨by omega, h2⟩, hodd⟩, hval⟩
    have ha_pos_nat : 1 ≤ 2 ^ (v + 1) := Nat.one_le_pow (v + 1) 2 (by decide)
    have hcb := card_Ioc_mod_bounds ha_pos_nat 0 X r₂ (Nat.zero_le X)
    rw [Nat.mod_eq_of_lt hr₂_lt, Nat.sub_zero] at hcb
    set C : ℝ := (((oddIcc X).filter (fun n => syracuseVal n = v)).card : ℝ)
    set D : ℝ := ((oddIcc X).card : ℝ)
    set E₀ : ℝ := (X : ℝ) / 2
    set pv : ℝ := (2 : ℝ)⁻¹ ^ v
    have hpv_nn : 0 ≤ pv := by positivity
    have hpv_le1 : pv ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hC_approx : |C - pv * E₀| ≤ 1 := by
      have hC_eq : C = (((Finset.Ioc 0 X).filter (fun n => n % 2 ^ (v + 1) = r₂)).card : ℝ) := by
        dsimp only [C]; rw [hflt]
      rw [hC_eq]
      have hmain : (X : ℝ) / ((2 ^ (v + 1) : ℕ) : ℝ) = pv * E₀ := by
        dsimp only [pv, E₀]; push_cast; rw [pow_succ, inv_pow]; field_simp
      rw [hmain] at hcb
      rw [abs_le]; exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
    have hD_eq : D = (((X + 1) / 2 : ℕ) : ℝ) := by
      dsimp only [D]; rw [oddIcc_card_eq]
    have hD_ge : E₀ ≤ D := by
      rw [hD_eq]; dsimp only [E₀]
      have : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hD_approx : |D - E₀| ≤ 1 / 2 := by
      rw [hD_eq]; dsimp only [E₀]
      have h1 : X ≤ 2 * ((X + 1) / 2) := by omega
      have h2 : 2 * ((X + 1) / 2) ≤ X + 1 := by omega
      have h1R : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : 2 * (((X + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; linarith
    have hD_pos : 0 < D := lt_of_lt_of_le hE₀_pos hD_ge
    have hprob_eq : probOddIcc X (fun n => syracuseVal n = v) = C / D := by
      unfold probOddIcc; dsimp only [C, D]; congr 3; ext n; simp
    rw [hprob_eq]
    have hsub : C / D - pv = ((C - pv * E₀) - pv * (D - E₀)) / D := by
      field_simp [ne_of_gt hD_pos]; ring
    rw [hsub, abs_div, abs_of_pos hD_pos]
    have hnum_le : |(C - pv * E₀) - pv * (D - E₀)| ≤ 2 := by
      calc
        |(C - pv * E₀) - pv * (D - E₀)| ≤ |C - pv * E₀| + |pv * (D - E₀)| := abs_sub _ _
        _ = |C - pv * E₀| + pv * |D - E₀| := by rw [abs_mul, abs_of_nonneg hpv_nn]
        _ ≤ 1 + 1 * (1 / 2) := by
              have hmul : pv * |D - E₀| ≤ 1 * (1 / 2) :=
                mul_le_mul hpv_le1 hD_approx (abs_nonneg _) zero_le_one
              linarith [hC_approx]
        _ ≤ 2 := by norm_num
    calc
      |(C - pv * E₀) - pv * (D - E₀)| / D
          ≤ 2 / E₀ := div_le_div₀ (by norm_num) hnum_le hE₀_pos hD_ge
      _ = 4 / (X : ℝ) := by dsimp only [E₀]; field_simp [ne_of_gt hX_pos]; ring

/-! ### 4.5 Unconditional Joint Age–Overshoot Independence Law (`4.82×` Past Terras) -/

/-- Exact deterministic decomposition of the joint age–overshoot event `{A_t = a, R_t = r}`
(`a < t, 1 ≤ r`) over the renewal index `k ∈ Finset.Icc 1 (t - a)`. -/
theorem syrAge_and_syrOvershoot_iff_exists_k {t a r n : ℕ} (hodd : Odd n)
    (halt : a < t) (hr : 1 ≤ r) :
    (syrAge t n = a ∧ syrOvershoot t n = r) ↔
      ∃ k ∈ Finset.Icc 1 (t - a),
        (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r := by
  constructor
  · rintro ⟨hage, hov⟩
    set k := syrRenewalCount t n with hk_def
    have hspec := syrRenewalCount_spec (t := t) hodd
    rw [← hk_def] at hspec
    unfold syrAge at hage; rw [← hk_def] at hage
    unfold syrOvershoot at hov; rw [← hk_def] at hov
    have hSk : syracuseExpSum k n = t - a := by
      have := hspec.1
      omega
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hSk
      simp [syracuseExpSum] at hSk
      omega
    have hkle : k ≤ t - a := by
      have := syracuseExpSum_ge_of_odd hodd k
      omega
    have hval : syracuseVal (syracuseIter k n) = a + r := by
      have hstep : syracuseExpSum (k + 1) n = syracuseExpSum k n + syracuseVal (syracuseIter k n) := rfl
      have := hspec.2
      omega
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkle⟩, by rw [syracuseVals_sum_eq_expSum, hSk], hval⟩
  · rintro ⟨k, _, hsum, hval⟩
    have hSk : syracuseExpSum k n = t - a := by rwa [← syracuseVals_sum_eq_expSum]
    have hSk1 : syracuseExpSum (k + 1) n = t + r := by
      have hstep : syracuseExpSum (k + 1) n = syracuseExpSum k n + syracuseVal (syracuseIter k n) := rfl
      rw [hstep, hSk, hval]; omega
    have hN : syrRenewalCount t n = k :=
      (syrRenewalCount_eq_iff hodd).mpr ⟨by omega, by omega⟩
    unfold syrAge syrOvershoot
    rw [hN, hSk, hSk1]
    exact ⟨by omega, by omega⟩

/-- Disjoint-union decomposition of `probOddIcc X (syrAge t = a ∧ syrOvershoot t = r)` over `k ∈ [1, t - a]`. -/
theorem probOddIcc_syrAge_and_syrOvershoot_eq_sum (X : ℕ) {t a r : ℕ}
    (halt : a < t) (hr : 1 ≤ r) :
    probOddIcc X (fun n => syrAge t n = a ∧ syrOvershoot t n = r) =
      ∑ k ∈ Finset.Icc 1 (t - a),
        probOddIcc X (fun n => (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r) := by
  unfold probOddIcc
  rw [← Finset.sum_div]
  congr 1
  have hpart :
      (oddIcc X).filter (fun n => syrAge t n = a ∧ syrOvershoot t n = r) =
        (Finset.Icc 1 (t - a)).biUnion
          (fun k => (oddIcc X).filter
            (fun n => (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, hboth⟩
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      rcases (syrAge_and_syrOvershoot_iff_exists_k hodd halt hr).mp hboth with ⟨k, hk, h1, h2⟩
      exact ⟨k, Finset.mem_Icc.mp hk, hn, h1, h2⟩
    · rintro ⟨k, hk, hn, h1, h2⟩
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      exact ⟨hn, (syrAge_and_syrOvershoot_iff_exists_k hodd halt hr).mpr ⟨k, Finset.mem_Icc.mpr hk, h1, h2⟩⟩
  have hpair : Set.PairwiseDisjoint (↑(Finset.Icc 1 (t - a)) : Set ℕ)
      (fun k => (oddIcc X).filter
        (fun n => (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hodd : Odd n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2
    have h1 : syracuseExpSum k₁ n = t - a := by
      rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp hn₁).2.1
    have h2 : syracuseExpSum k₂ n = t - a := by
      rw [← syracuseVals_sum_eq_expSum]; exact (Finset.mem_filter.mp hn₂).2.1
    exact hne ((syracuseExpSum_strictMono_of_odd hodd).injective (h1.trans h2.symm))
  have hcard_eq :
      ((oddIcc X).filter (fun n => syrAge t n = a ∧ syrOvershoot t n = r)).card =
        ∑ k ∈ Finset.Icc 1 (t - a),
          ((oddIcc X).filter
            (fun n => (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r)).card := by
    rw [hpart, Finset.card_biUnion hpair]
  have hcardR :
      (((oddIcc X).filter (fun n => syrAge t n = a ∧ syrOvershoot t n = r)).card : ℝ) =
        ∑ k ∈ Finset.Icc 1 (t - a),
          (((oddIcc X).filter
            (fun n => (syracuseVals k n).sum = t - a ∧ syracuseVal (syracuseIter k n) = a + r)).card : ℝ) := by
    exact_mod_cast hcard_eq
  convert hcardR using 1
  · congr 2; ext n; simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; ext n; simp

/-- Elementary `log u ≤ 2 * sqrt u` bound for all `u > 0`. -/
private theorem log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
  have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hlog_sq : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]; norm_num
  have hle : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  linarith

/-- Elementary `Real.log u ≤ 4 * Real.sqrt (Real.sqrt u)` bound for all `u > 0`. -/
private theorem log_le_four_sqrt_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  have hpos1 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hlog1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hu)]
    rw [Real.log_pow]; norm_num
  have h2 : Real.log (Real.sqrt u) ≤ 2 * Real.sqrt (Real.sqrt u) := log_le_two_sqrt hpos1
  linarith

/-- Terminal dyadic CRT bound for `dynamic_pushforward_transfer_general` (split out for fast compilation). -/
private theorem dyadic_syrVal_terminal_bound {ρ L_cur : ℝ} {s v Y m' : ℕ}
    (hv1 : 1 ≤ v) (hL400 : 400 ≤ L_cur) (hY_lo : L_cur ≤ Real.log (Y : ℝ))
    (hm'_le : m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊)
    (Z' : ZMod (3 ^ m')) (S : ℕ) :
    |probDyadicOddMod3 Y m' Z' (fun M => S = s ∧ syracuseVal M = v) -
      (if S = s then (2 : ℝ)⁻¹ ^ v else 0)| ≤ Real.exp (-(L_cur / 2)) := by
  by_cases hSs : S = s
  · subst S
    have hcongr : probDyadicOddMod3 Y m' Z' (fun M => s = s ∧ syracuseVal M = v) =
        probDyadicOddMod3 Y m' Z' (fun M => syracuseVal M = v) :=
      probDyadicOddMod3_congr Y m' Z' (fun M _ => by simp)
    rw [hcongr]; simp only [↓reduceIte]
    have hlogY_ge400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL400 hY_lo
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by
      by_contra hle
      have hY0 : Y = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (not_lt.mp hle))
      rw [hY0, Nat.cast_zero, Real.log_zero] at hlogY_pos; linarith
    have hm'_le_sqrt : (m' : ℝ) ≤ Real.sqrt (Real.log (Y : ℝ)) := by
      have hfl := Nat.floor_le (Real.sqrt_nonneg (min 1 (100 * ρ) * Real.log (Y : ℝ)))
      have h1 : (m' : ℝ) ≤ Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ)) :=
        le_trans (Nat.cast_le.mpr hm'_le) hfl
      have h2 : min 1 (100 * ρ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) := by
        have hmin1 := min_le_left (1 : ℝ) (100 * ρ)
        have hmul := mul_le_mul_of_nonneg_right hmin1 (le_of_lt hlogY_pos)
        linarith
      exact le_trans h1 (Real.sqrt_le_sqrt h2)
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hlog24_le5 : Real.log 24 ≤ 5 := by
      have h24 : (24 : ℝ) ≤ 2 ^ 5 := by norm_num
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 24) h24
      rw [Real.log_pow] at h1; push_cast at h1
      have h2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have h24_3m_le : 24 * ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp (Real.log (Y : ℝ) / 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < 24 * ((3 ^ m' : ℕ) : ℝ) by positivity)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hsqrt_le : 2 * Real.sqrt (Real.log (Y : ℝ)) ≤ Real.log (Y : ℝ) / 4 := by
        have h20 : 20 ≤ Real.sqrt (Real.log (Y : ℝ)) := by
          have := Real.sqrt_le_sqrt hlogY_ge400
          rwa [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)] at this
        have hsq : Real.sqrt (Real.log (Y : ℝ)) * Real.sqrt (Real.log (Y : ℝ)) = Real.log (Y : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hlogY_pos)
        have hmul := mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg (Real.log (Y : ℝ)))
        linarith
      have hm3 : (m' : ℝ) * Real.log 3 ≤ 2 * Real.sqrt (Real.log (Y : ℝ)) := by
        have h := mul_le_mul hm'_le_sqrt hlog3_le2 (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
        linarith only [h]
      linarith
    have h8_3m_le : 8 * 3 ^ m' ≤ Y := by
      have h1 : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp (Real.log (Y : ℝ)) := by
        have hexp_mono : Real.exp (Real.log (Y : ℝ) / 2) ≤ Real.exp (Real.log (Y : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h3nn : (0 : ℝ) ≤ ((3 ^ m' : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      rw [Real.exp_log hY_pos] at h1
      exact_mod_cast h1
    have hcrt := probDyadicOddMod3_syracuseVal_approx hv1 h8_3m_le Z'
    have hratio : 24 * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ) ≤ Real.exp (-(L_cur / 2)) := by
      calc
        24 * ((3 ^ m' : ℕ) : ℝ) / (Y : ℝ)
            ≤ Real.exp (Real.log (Y : ℝ) / 2) / (Y : ℝ) :=
              div_le_div_of_nonneg_right h24_3m_le (le_of_lt hY_pos)
        _ = Real.exp (Real.log (Y : ℝ) / 2) / Real.exp (Real.log (Y : ℝ)) := by
              rw [Real.exp_log hY_pos]
        _ = Real.exp (-(Real.log (Y : ℝ) / 2)) := by
              rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (-(L_cur / 2)) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans hcrt hratio
  · simp only [hSs, false_and, ↓reduceIte, sub_zero]
    have hzero : probDyadicOddMod3 Y m' Z' (fun _ => False) = 0 := by
      unfold probDyadicOddMod3; simp
    rw [hzero, abs_zero]
    exact le_of_lt (Real.exp_pos _)

/-- **Large-`k` Joint Valuation-Sum & Next-Valuation Coupling on `oddIcc X`
(`probOddIcc_syrSum_and_nextVal_large_k`)**:
Lifts `CollatzMultiBlockTV.dynamic_pushforward_transfer_general` from `dyadicOddMod3` to `oddIcc X`
via `probOddIcc_sub_le_of_dyadic` for ALL `ρ * log X ≤ k ≤ ⌊c * log X⌋₊` (`0 < c < 1 / log(4/3)`),
ALL `s : ℕ`, and ALL `v ≥ 1` (UNIFORM in BOTH `s` AND `v`!!). -/
theorem probOddIcc_syrSum_and_nextVal_large_k (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    let ρ : ℝ := min (c / 32) ((2 / 5 : ℝ) * tvBeta)
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k s v : ℕ}, 2 ≤ X → 1 ≤ v →
        ρ * Real.log (X : ℝ) ≤ (k : ℝ) → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        |probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v) -
          syrSumProb k s * (2 : ℝ)⁻¹ ^ v| ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  dsimp only
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set ρ : ℝ := min (c / 32) ((2 / 5 : ℝ) * tvBeta)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  -- Get multi-block dynamic transfer constants
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_ge, hC_dyn_pos, hdyn⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith
  have h1mη_pos : 0 < 1 - η / 2 := by linarith
  set δ_gap : ℝ := 1 - c' * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ_gap := by
    dsimp only [δ_gap]
    have h1 := (lt_div_iff₀ hlog43_pos).mp hc'_lt
    linarith
  -- Exponential decay vs polynomial: `exp(-u / 2) ≤ (2^A * A!) * u^(-A)` for `u > 0`.
  set C_exp : ℝ := (2 : ℝ) ^ A * (Nat.factorial A : ℝ)
  have hC_exp_pos : 0 < C_exp := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos A))
  have hexp_le : ∀ u : ℝ, 0 < u → Real.exp (-(u / 2)) ≤ C_exp * u ^ (-(A : ℝ)) := by
    intro u hu
    have hu2 : 0 < u / 2 := by linarith
    have hfac := Real.pow_div_factorial_le_exp (u / 2) (le_of_lt hu2) A
    have hpos : 0 < (u / 2) ^ A / (Nat.factorial A : ℝ) :=
      div_pos (pow_pos hu2 A) (Nat.cast_pos.mpr (Nat.factorial_pos A))
    rw [Real.exp_neg]
    have hinv := inv_anti₀ hpos hfac
    have hsimp : ((u / 2) ^ A / (Nat.factorial A : ℝ))⁻¹ = C_exp * u ^ (-(A : ℝ)) := by
      dsimp only [C_exp]
      rw [inv_div, div_pow, Real.rpow_neg (le_of_lt hu), Real.rpow_natCast]
      field_simp
    rwa [hsimp] at hinv
  -- Large threshold `L_big` covering ALL shell & slack requirements simultaneously!
  set B_sh : ℝ := (16 * (A : ℝ) / η) ^ 4
  set B_cur : ℝ := (2 * L_0) / (δ_gap * (1 - η / 2))
  set B_sl : ℝ := (8 * D_A ^ 2 / δ_gap ^ 2) ^ 2 / (1 - η / 2)
  set B_min : ℝ := 16 / η
  set L_big : ℝ := max (max 400 B_sh) (max (max B_cur B_sl) B_min)
  have hL_big_pos : 0 < L_big := by
    have : 400 ≤ L_big := le_trans (le_max_left _ _) (le_max_left _ _); linarith
  set C_sh : ℝ := (C_dyn + C_exp) * ((δ_gap / 2) * (1 - η / 2)) ^ (-(A : ℝ))
  have hC_sh_pos : 0 < C_sh := by positivity
  set K : ℝ := max (L_big ^ (A : ℝ)) (C_sh + 4)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_big_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X k s v} hX2 hv1 hk_lo hk_hi => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_big ≤ Real.log (X : ℝ)
  · have h400 : 400 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlarge
    have hBsh : B_sh ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlarge
    have hBcur : B_cur ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlarge
    have hBsl : B_sl ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hlarge
    have hBmin : B_min ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    -- Number of dyadic shells `K_sh` so core fraction `≤ 4 * (log X)^(-A)` and `K_sh * log 2 + 2 ≤ (η/2) log X`
    set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hKsh_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; linarith
      have := (div_le_iff₀ hlog2_pos).mp h1
      linarith
    have hKsh_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
      have hfl_le : (K_sh : ℝ) ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := by
        dsimp only [K_sh]; push_cast
        have hnn : 0 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))) (le_of_lt hlog2_pos)
        linarith [Nat.floor_le hnn]
      have hKlog : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have hmul := mul_le_mul_of_nonneg_right hfl_le (le_of_lt hlog2_pos)
        rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul] at hmul
      -- Bound `(A : ℝ) * log(log X) ≤ (η / 4) * log X` via `log(log X) ≤ 4 * (log X)^(1/4)`!
      have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) :=
        log_le_four_sqrt_sqrt hlogX_pos
      have h4th_ge : 16 * (A : ℝ) / η ≤ Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by
        have h1 : ((16 * (A : ℝ) / η) ^ 2) ^ 2 ≤ Real.log (X : ℝ) := by
          dsimp only [B_sh] at hBsh; linarith [show ((16 * (A : ℝ) / η) ^ 2) ^ 2 = (16 * (A : ℝ) / η) ^ 4 by ring]
        have h2 : (16 * (A : ℝ) / η) ^ 2 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at this
        have h3 := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at h3
      have h16A : 16 * (A : ℝ) ≤ η * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by
        have := (div_le_iff₀ hη_pos).mp h4th_ge; linarith
      have hsq4_le : Real.sqrt (Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
        have h1 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by nlinarith)
          rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
        exact h1
      have hA_term : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
        calc
          (A : ℝ) * Real.log (Real.log (X : ℝ))
              ≤ (A : ℝ) * (4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) :=
                mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg A)
          _ = (1 / 4 : ℝ) * (16 * (A : ℝ)) * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by ring
          _ ≤ (1 / 4 : ℝ) * (η * Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) *
                Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by
                have := mul_le_mul_of_nonneg_left h16A (by norm_num : (0 : ℝ) ≤ 1 / 4)
                exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
          _ = (η / 4) * (Real.sqrt (Real.sqrt (Real.log (X : ℝ))) *
                Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) := by ring
          _ ≤ (η / 4) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hsq4_le (by linarith)
      have hlog2_lt2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hconst_le : (4 : ℝ) ≤ (η / 4) * Real.log (X : ℝ) := by
        dsimp only [B_min] at hBmin
        have := (div_le_iff₀ hη_pos).mp hBmin
        linarith
      linarith
    -- Check `2 ^ K_sh ≤ X / 2` so every shell `Y_j = X / 2^j` (`j < K_sh`) has `Real.log Y_j ≥ (1 - η / 2) log X`!
    have h2Ksh_le : ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / 4 := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hlog_le : Real.log ((2 ^ K_sh : ℕ) : ℝ) ≤ Real.log ((X : ℝ) / 4) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_div (ne_of_gt hX_pos) (by norm_num)]
        have hlog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h4, Real.log_pow]; push_cast
          have h2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          linarith
        have hhalf_ge : (η / 2) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) - 2 := by
          have : (1 - η / 2) * Real.log (X : ℝ) ≥ 2 := by nlinarith only [h400, hη_lt1]
          linarith only [this]
        linarith only [hKsh_le, hlog4, hhalf_ge]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    -- Apply `probOddIcc_sub_le_of_dyadic` on the `K_sh` dyadic shells!
    have hp_val_nn : 0 ≤ syrSumProb k s * (2 : ℝ)⁻¹ ^ v :=
      mul_nonneg (syrSumProb_nonneg k s) (by positivity)
    have hp_val_le1 : syrSumProb k s * (2 : ℝ)⁻¹ ^ v ≤ 1 := by
      have h1 : syrSumProb k s ≤ 1 := by
        rw [← syrSumLaw_eq_syrSumProb k s]; exact syrSumLaw_le_one k _
      have h2 : (2 : ℝ)⁻¹ ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [h1, h2, syrSumProb_nonneg k s]
    have hshells : ∀ j < K_sh,
        |probDyadicOddMod3 (X / 2 ^ j) 0 0
            (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v) -
          syrSumProb k s * (2 : ℝ)⁻¹ ^ v| ≤
        C_sh * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro j hj
      set Yj : ℕ := X / 2 ^ j
      have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hj)
      have hYj_lower : (X : ℝ) / (2 * ((2 ^ j : ℕ) : ℝ)) ≤ (Yj : ℝ) := by
        have hq : 4 * 2 ^ j ≤ X := by
          have : 4 * ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by linarith only [h2j_le, h2Ksh_le]
          exact_mod_cast this
        have hdiv : X / 2 ^ j ≥ 4 := Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith only [hq])
        have hdm := Nat.div_add_mod X (2 ^ j)
        have hlt := Nat.mod_lt X (show 0 < 2 ^ j by positivity)
        have h2j_le_mul : 2 ^ j ≤ 2 ^ j * (X / 2 ^ j) := Nat.le_mul_of_pos_right _ (by omega)
        have h2Yj : X ≤ 2 * (2 ^ j * (X / 2 ^ j)) := by omega
        have hR : (X : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) * (Yj : ℝ) := by
          have hnat : X ≤ 2 * 2 ^ j * Yj := by rw [mul_assoc]; exact h2Yj
          have hcast : ((X : ℕ) : ℝ) ≤ ((2 * 2 ^ j * Yj : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
        exact (div_le_iff₀' (by positivity)).mpr (by linarith only [hR])
      have hYj_pos : (0 : ℝ) < (Yj : ℝ) := lt_of_lt_of_le (by positivity) hYj_lower
      have hYj_le_X : (Yj : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X (2 ^ j)
      have hlogYj_le : Real.log (Yj : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hYj_pos hYj_le_X
      have hlogYj_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Yj : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hYj_lower
        rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        have hj_le : (j : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt hj)) (le_of_lt hlog2_pos)
        have hlog2_le2 : Real.log 2 ≤ 2 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith
      have hlogYj_pos : 0 < Real.log (Yj : ℝ) := lt_of_lt_of_le (by positivity) hlogYj_ge
      set L_cur : ℝ := (δ_gap / 2) * Real.log (Yj : ℝ)
      have hLcur_pos : 0 < L_cur := by positivity
      have hLcur_ge_L0 : L_0 ≤ L_cur := by
        dsimp only [L_cur]
        have h1 : (2 * L_0) / (δ_gap * (1 - η / 2)) ≤ Real.log (X : ℝ) := hBcur
        have h2 := (div_le_iff₀ (mul_pos hδ_pos h1mη_pos)).mp h1
        have h3 : L_0 ≤ (δ_gap / 2) * ((1 - η / 2) * Real.log (X : ℝ)) := by linarith
        exact le_trans h3 (mul_le_mul_of_nonneg_left hlogYj_ge (by linarith))
      have hslack :
          L_cur + D_A * Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ))) ≤
            Real.log (Yj : ℝ) - (k : ℝ) * Real.log (4 / 3 : ℝ) := by
        -- First show `k ≤ c' * log Yj`, giving `log Yj - k * log(4/3) ≥ δ_gap * log Yj`.
        have hk_le_c' : (k : ℝ) ≤ c' * Real.log (Yj : ℝ) := by
          have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hk_hi) (Nat.floor_le (by positivity))
          have hc_eq : c = c' * (1 - η) := by dsimp only [η]; field_simp [ne_of_gt hc'_pos]; ring
          have h1 : c * Real.log (X : ℝ) ≤ c' * ((1 - η / 2) * Real.log (X : ℝ)) := by
            rw [hc_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogX_pos)) (le_of_lt hc'_pos)
          exact le_trans (le_trans hkR h1) (mul_le_mul_of_nonneg_left hlogYj_ge (le_of_lt hc'_pos))
        have hrhs : δ_gap * Real.log (Yj : ℝ) ≤ Real.log (Yj : ℝ) - (k : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hk_le_c' (le_of_lt hlog43_pos)
          dsimp only [δ_gap]; linarith
        -- Second show `D_A * sqrt(u * log u) ≤ (δ_gap / 2) * u` at `u = log Yj`.
        have hDterm : D_A * Real.sqrt (Real.log (Yj : ℝ) * Real.log (Real.log (Yj : ℝ))) ≤
            (δ_gap / 2) * Real.log (Yj : ℝ) := by
          set u := Real.log (Yj : ℝ)
          have hu_ge : (8 * D_A ^ 2 / δ_gap ^ 2) ^ 2 ≤ u := by
            dsimp only [u, B_sl] at hBsl ⊢
            have h1 := (div_le_iff₀ h1mη_pos).mp hBsl
            linarith
          have hsqrt_ge : 8 * D_A ^ 2 / δ_gap ^ 2 ≤ Real.sqrt u := by
            have := Real.sqrt_le_sqrt hu_ge
            rwa [Real.sqrt_sq (by positivity)] at this
          have hsq_ineq : (D_A * Real.sqrt (u * Real.log u)) ^ 2 ≤ ((δ_gap / 2) * u) ^ 2 := by
            have hlog_u : Real.log u ≤ 2 * Real.sqrt u := log_le_two_sqrt hlogYj_pos
            have hu1 : 1 ≤ u := by
              have h400' : 400 ≤ L_cur := le_trans hL_0_ge hLcur_ge_L0
              dsimp only [L_cur] at h400'
              have hδ1 : δ_gap ≤ 1 := by
                dsimp only [δ_gap]; linarith [mul_pos hc'_pos hlog43_pos]
              have hu_pos : 0 < u := hlogYj_pos
              have hmul_le : (δ_gap / 2) * u ≤ u := by
                have := mul_le_mul_of_nonneg_right (show δ_gap / 2 ≤ 1 by linarith) (le_of_lt hu_pos)
                linarith
              linarith
            have hnn_ul : 0 ≤ u * Real.log u := mul_nonneg (le_of_lt hlogYj_pos) (Real.log_nonneg hu1)
            rw [mul_pow, Real.sq_sqrt hnn_ul]
            have h1 : D_A ^ 2 * (u * Real.log u) ≤ D_A ^ 2 * (u * (2 * Real.sqrt u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_u (le_of_lt hlogYj_pos)) (sq_nonneg D_A)
            have h2 : 8 * D_A ^ 2 ≤ δ_gap ^ 2 * Real.sqrt u := by
              have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hsqrt_ge; linarith
            have h3 : (2 * D_A ^ 2) * (u * Real.sqrt u) ≤ ((δ_gap ^ 2 / 4) * Real.sqrt u) * (u * Real.sqrt u) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h4 : ((δ_gap ^ 2 / 4) * Real.sqrt u) * (u * Real.sqrt u) = ((δ_gap / 2) * u) ^ 2 := by
              have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hlogYj_pos)
              calc ((δ_gap ^ 2 / 4) * Real.sqrt u) * (u * Real.sqrt u)
                  = (δ_gap ^ 2 / 4) * u * (Real.sqrt u * Real.sqrt u) := by ring
                _ = (δ_gap ^ 2 / 4) * u * u := by rw [hss]
                _ = ((δ_gap / 2) * u) ^ 2 := by ring
            linarith
          have hrt := Real.sqrt_le_sqrt hsq_ineq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
        dsimp only [L_cur]; linarith
      have hk_case : k = 0 ∨ ρ * Real.log (Yj : ℝ) ≤ (k : ℝ) :=
        Or.inr (le_trans (mul_le_mul_of_nonneg_left hlogYj_le (le_of_lt hρ0)) hk_lo)
      have hdyn_app := hdyn hLcur_ge_L0 (X := Yj) (m := k) (m₀ := 0) hslack hk_case (Nat.zero_le _)
        (0 : ZMod (3 ^ 0))
        (fun S M => S = s ∧ syracuseVal M = v)
        (fun S => if S = s then (2 : ℝ)⁻¹ ^ v else 0)
        (Real.exp (-(L_cur / 2)))
        (fun S => by
          split_ifs
          · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
          · exact ⟨le_rfl, zero_le_one⟩)
        (le_of_lt (Real.exp_pos _))
        (fun Y m' Z' S hY_lo _ hm'_le =>
          dyadic_syrVal_terminal_bound hv1 (le_trans hL_0_ge hLcur_ge_L0) hY_lo hm'_le Z' S)
      rw [syrSumExp_singleton k s (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))] at hdyn_app
      have hLcur_pow : L_cur ^ (-(A : ℝ)) ≤
          ((δ_gap / 2) * (1 - η / 2)) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hlo : (δ_gap / 2) * (1 - η / 2) * Real.log (X : ℝ) ≤ L_cur := by
          dsimp only [L_cur]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogYj_ge (by linarith)
        have hneg_mono := Real.rpow_le_rpow_of_nonpos (by positivity) hlo
          (show (-(A : ℝ)) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) A])
        rwa [Real.mul_rpow (by positivity) (le_of_lt hlogX_pos)] at hneg_mono
      have hexp_cur := hexp_le L_cur hLcur_pos
      calc
        |probDyadicOddMod3 Yj 0 0
            (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v) -
          syrSumProb k s * (2 : ℝ)⁻¹ ^ v|
            ≤ C_dyn * L_cur ^ (-(A : ℝ)) + Real.exp (-(L_cur / 2)) := hdyn_app
        _ ≤ (C_dyn + C_exp) * L_cur ^ (-(A : ℝ)) := by linarith
        _ ≤ (C_dyn + C_exp) * (((δ_gap / 2) * (1 - η / 2)) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
              mul_le_mul_of_nonneg_left hLcur_pow (by positivity)
        _ = C_sh * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by dsimp only [C_sh]; ring
    have hlift := probOddIcc_sub_le_of_dyadic (K := K_sh) hX1
      (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v)
      hp_val_nn hp_val_le1 (by positivity) hshells
    -- Bound core fraction `((oddIcc (X / 2^K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 * (log X)^(-A)`.
    have hcore : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have h2K_pos : (0 : ℝ) < ((2 ^ K_sh : ℕ) : ℝ) := by positivity
      have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) := by
        have h4le : 4 ≤ X / 2 ^ K_sh := by
          have : 4 * 2 ^ K_sh ≤ X := by
            have : 4 * ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) := by linarith
            exact_mod_cast this
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
        have hnat : (X / 2 ^ K_sh + 1) / 2 ≤ X / 2 ^ K_sh := by omega
        have hR1 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) := by exact_mod_cast hnat
        have hR2 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
          rw [le_div_iff₀ h2K_pos]
          have : (X / 2 ^ K_sh) * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
          exact_mod_cast this
        linarith
      have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
        have : X ≤ 2 * ((X + 1) / 2) := by omega
        have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpow_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos hlogX_pos _), ← Real.exp_log h2K_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_rpow hlogX_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        exact hKsh_ge
      calc
        (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
            ≤ (2 * ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ))) / ((X : ℝ) / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 4 / ((2 ^ K_sh : ℕ) : ℝ) := by field_simp [ne_of_gt hX_pos, ne_of_gt h2K_pos]; ring
        _ ≤ 4 / (Real.log (X : ℝ)) ^ (A : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hlogX_pos _) hpow_ge
        _ = 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
              rw [Real.rpow_neg (le_of_lt hlogX_pos), div_eq_mul_inv]
    have hKge : (C_sh + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith only [hlift, hcore, hKge]
  · -- Small `X`: difference of two probabilities in `[0, 1]` is `≤ 1 ≤ L_big^A * (log X)^(-A)`.
    have hlt : Real.log (X : ℝ) < L_big := not_le.mp hlarge
    have hp0 := probOddIcc_nonneg X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v)
    have hp1 := probOddIcc_le_one X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v)
    have hq0 : 0 ≤ syrSumProb k s * (2 : ℝ)⁻¹ ^ v := mul_nonneg (syrSumProb_nonneg k s) (by positivity)
    have hq1 : syrSumProb k s * (2 : ℝ)⁻¹ ^ v ≤ 1 := by
      have h1 : syrSumProb k s ≤ 1 := by rw [← syrSumLaw_eq_syrSumProb k s]; exact syrSumLaw_le_one k _
      have h2 : (2 : ℝ)⁻¹ ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [h1, h2, syrSumProb_nonneg k s]
    have habs1 : |probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = v) -
        syrSumProb k s * (2 : ℝ)⁻¹ ^ v| ≤ 1 := abs_le.mpr ⟨by linarith only [hp0, hq1], by linarith only [hp1, hq0]⟩
    have hone : (1 : ℝ) ≤ L_big ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hKge := mul_le_mul_of_nonneg_right (le_max_left (L_big ^ (A : ℝ)) (C_sh + 4))
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith only [habs1, hone, hKge]

/-- **Unconditional Quantitative Joint Age–Overshoot Independence Law
(`probOddIcc_syrAge_and_syrOvershoot_quant`)**:
Breaking `4.82×` past Terras (`0 < c < 1 / log(4/3)`), for EVERY `A ≥ 1`, there exists `K > 0`
such that for ALL `X ≥ 2`, letting `t := ⌊c * log X⌋₊`, for ALL `a ≤ t / 2` with `a < t`, and ALL `r ≥ 1`
(UNIFORM in BOTH `a` AND `r`!):
`|probOddIcc X (syrAge t = a ∧ syrOvershoot t = r) - 2^{-(a + 1)} · 2^{-r}| ≤ K * (log X) ^ (-A)`. -/
theorem probOddIcc_syrAge_and_syrOvershoot_quant (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X a r : ℕ}, 2 ≤ X → a ≤ ⌊c * Real.log (X : ℝ)⌋₊ / 2 →
        a < ⌊c * Real.log (X : ℝ)⌋₊ → 1 ≤ r →
        |probOddIcc X (fun n => syrAge ⌊c * Real.log (X : ℝ)⌋₊ n = a ∧
            syrOvershoot ⌊c * Real.log (X : ℝ)⌋₊ n = r) -
          (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r| ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set ρ : ℝ := min (c / 32) ((2 / 5 : ℝ) * tvBeta)
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc (A + 1) (by omega) hc0 hclt
  obtain ⟨K_lg, hK_lg_pos, hlg⟩ := probOddIcc_syrSum_and_nextVal_large_k (A + 1) (by omega) hc0 hclt
  obtain ⟨C_sm, hC_sm_pos, hsm_dec⟩ :=
    rpow_exp_decay_le_poly (θ := 3 / 4) (by norm_num) (by norm_num) (α := c / 8) (by linarith) (A + 1)
  set L₀ : ℝ := max 4 (8 / c)
  have hL₀_pos : 0 < L₀ := by have : 4 ≤ L₀ := le_max_left _ _; linarith
  set C_tot : ℝ := c * (K_lg + K_tv + 2 * C_sm)
  set K : ℝ := max (L₀ ^ (A : ℝ)) C_tot
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL₀_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X a r} hX2 ha_half halt hr1 => ?_⟩
  set t : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  set s : ℕ := t - a
  have hs1 : 1 ≤ s := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L₀ ≤ Real.log (X : ℝ)
  · have hclog_ge8 : 8 ≤ c * Real.log (X : ℝ) := by
      have h1 : 8 / c ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
      exact (div_le_iff₀' hc0).mp h1
    have ht_ge : c * Real.log (X : ℝ) / 2 ≤ (t : ℝ) := by
      dsimp only [t]; linarith [Nat.lt_floor_add_one (c * Real.log (X : ℝ))]
    have hs_ge : (c / 4) * Real.log (X : ℝ) ≤ (s : ℝ) := by
      have h2s : t ≤ 2 * s := by omega
      have h2sR : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h2s
      linarith
    -- Rewrite both empirical probability and target `(1/2) * 2^{-(a+r)}` as sums over `k ∈ Icc 1 s`!
    rw [probOddIcc_syrAge_and_syrOvershoot_eq_sum X halt hr1]
    have htarget : (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r =
        ∑ k ∈ Finset.Icc 1 s, syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r) := by
      rw [← Finset.sum_mul, syrSumProb_sum_Icc_eq_half hs1]
      rw [pow_succ', pow_add]; ring
    rw [htarget, ← Finset.sum_sub_distrib]
    have hterm_bd : ∀ k ∈ Finset.Icc 1 s,
        |probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r) -
          syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r)| ≤
        (K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hbig : ρ * Real.log (X : ℝ) ≤ (k : ℝ)
      · have hk_le_t : k ≤ t := by omega
        have h1 := hlg (s := s) (v := a + r) hX2 (by omega) hbig hk_le_t
        have hnn : 0 ≤ (K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by positivity
        linarith
      · -- Small `k < ρ * log X`: `3 * k ≤ s / 2`, so `syrSumProb k s ≤ (3 / 4)^(s / 2) ≤ C_sm * (log X)^(-(A+1))`!
        have hk_lt : (k : ℝ) < ρ * Real.log (X : ℝ) := not_le.mp hbig
        have hρ_le : ρ ≤ c / 32 := min_le_left _ _
        have h6k_le_s : 6 * k ≤ s := by
          have h1 : 6 * (k : ℝ) ≤ (s : ℝ) := by nlinarith
          exact_mod_cast h1
        -- `syrSumProb k s ≤ 2^k * (3/4)^s` (via `syrSumLaw_tail_four_thirds` on `S > s - 1`!)
        have hprob_sm : syrSumProb k s ≤ (3 / 4 : ℝ) ^ ((c / 8) * Real.log (X : ℝ)) := by
          have htail : syrSumProb k s ≤ (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ s := by
            have h1 : syrSumProb k s = syrSumLaw k (fun S => S = s) := (syrSumLaw_eq_syrSumProb k s).symm
            have h2 : syrSumLaw k (fun S => S = s) ≤ syrSumLaw k (fun S => s - 1 < S) :=
              syrSumLaw_mono k fun S hS => by omega
            have h3 := syrSumLaw_tail_four_thirds hk.1 (s - 1)
            rw [show s - 1 + 1 = s by omega] at h3
            linarith
          -- Use `2 ≤ (4 / 3)^3`, so `2^k * (3/4)^s ≤ (3/4)^{s - 3 k} ≤ (3/4)^{s / 2}`!
          have h2_le : (2 : ℝ) ^ k ≤ ((4 / 3 : ℝ) ^ 3) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) k
          have hpow_comb : (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ (s - 3 * k) := by
            have h1 : ((4 / 3 : ℝ) ^ 3) ^ k * (3 / 4 : ℝ) ^ s = (3 / 4 : ℝ) ^ (s - 3 * k) := by
              have hs_eq : s = (s - 3 * k) + 3 * k := by omega
              have hinv : (4 / 3 : ℝ) ^ (3 * k) * (3 / 4 : ℝ) ^ (3 * k) = 1 := by
                rw [← mul_pow]; norm_num
              calc ((4 / 3 : ℝ) ^ 3) ^ k * (3 / 4 : ℝ) ^ s
                  = (4 / 3 : ℝ) ^ (3 * k) * (3 / 4 : ℝ) ^ ((s - 3 * k) + 3 * k) := by
                      rw [← pow_mul, ← hs_eq]
                _ = (3 / 4 : ℝ) ^ (s - 3 * k) * ((4 / 3 : ℝ) ^ (3 * k) * (3 / 4 : ℝ) ^ (3 * k)) := by
                      rw [pow_add]; ring
                _ = (3 / 4 : ℝ) ^ (s - 3 * k) := by rw [hinv, mul_one]
            have h2 := mul_le_mul_of_nonneg_right h2_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) s)
            linarith
          have hexp_ge : (c / 8) * Real.log (X : ℝ) ≤ ((s - 3 * k : ℕ) : ℝ) := by
            have h2 : s ≤ 2 * (s - 3 * k) := by omega
            have h2R : (s : ℝ) ≤ 2 * ((s - 3 * k : ℕ) : ℝ) := by exact_mod_cast h2
            linarith
          have hrpow_le : (3 / 4 : ℝ) ^ (s - 3 * k) ≤ (3 / 4 : ℝ) ^ ((c / 8) * Real.log (X : ℝ)) := by
            rw [← Real.rpow_natCast (3 / 4 : ℝ) (s - 3 * k)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
          linarith
        have hprob_poly : syrSumProb k s ≤ C_sm * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) :=
          le_trans hprob_sm (hsm_dec (Real.log (X : ℝ)) hlogX_pos)
        have hemp_le :
            probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r) ≤
              syrSumProb k s + K_tv * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
          have hmono :
              probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r) ≤
                probOddIcc X (fun n => (syracuseVals k n).sum = s) :=
            probOddIcc_mono X fun _ _ h => h.1
          have htv_k := (abs_le.mp (htv hX2 (by omega : k ≤ t) (fun S => S = s))).2
          rw [syrSumLaw_eq_syrSumProb k s] at htv_k
          linarith
        have hemp_nn := probOddIcc_nonneg X
          (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r)
        have hq_nn : 0 ≤ syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r) :=
          mul_nonneg (syrSumProb_nonneg k s) (by positivity)
        have hq_le : syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r) ≤ syrSumProb k s := by
          have h1 : (2 : ℝ)⁻¹ ^ (a + r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [syrSumProb_nonneg k s]
        have hKlg_nn : 0 ≤ K_lg * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by positivity
        rw [abs_le]
        constructor <;> linarith
    calc
      |∑ k ∈ Finset.Icc 1 s,
          (probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r) -
            syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r))|
          ≤ ∑ k ∈ Finset.Icc 1 s,
              |probOddIcc X (fun n => (syracuseVals k n).sum = s ∧ syracuseVal (syracuseIter k n) = a + r) -
                syrSumProb k s * (2 : ℝ)⁻¹ ^ (a + r)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 s,
            (K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_bd
      _ = (s : ℝ) * ((K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, show s + 1 - 1 = s by omega, nsmul_eq_mul]
      _ ≤ (c * Real.log (X : ℝ)) *
            ((K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
            have hsR : (s : ℝ) ≤ c * Real.log (X : ℝ) :=
              le_trans (Nat.cast_le.mpr (by omega : s ≤ t)) (Nat.floor_le (by positivity))
            exact mul_le_mul_of_nonneg_right hsR (by positivity)
      _ = C_tot * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
            have hpow : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) =
                (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
              rw [← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
            dsimp only [C_tot]
            calc (c * Real.log (X : ℝ)) * ((K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
                = c * (K_lg + K_tv + 2 * C_sm) *
                    (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
              _ = c * (K_lg + K_tv + 2 * C_sm) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [hpow]
      _ ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlt : Real.log (X : ℝ) < L₀ := not_le.mp hlarge
    have hp0 := probOddIcc_nonneg X (fun n => syrAge t n = a ∧ syrOvershoot t n = r)
    have hp1 := probOddIcc_le_one X (fun n => syrAge t n = a ∧ syrOvershoot t n = r)
    have hq0 : 0 ≤ (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r := by positivity
    have hq1 : (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r ≤ 1 := by
      have h1 : (2 : ℝ)⁻¹ ^ (a + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
      nlinarith
    have habs1 : |probOddIcc X (fun n => syrAge t n = a ∧ syrOvershoot t n = r) -
        (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hone : (1 : ℝ) ≤ L₀ ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rw [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hKge := mul_le_mul_of_nonneg_right (le_max_left (L₀ ^ (A : ℝ)) C_tot)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith

/-- **Unconditional Joint Age–Overshoot Independence Limit
(`probOddIcc_syrAge_and_syrOvershoot_tendsto`)**:
For EVERY `0 < c < 1 / log(4/3)`, EVERY `a : ℕ`, and EVERY `r ≥ 1`, as `X → ∞`:
`probOddIcc X (syrAge ⌊c log X⌋ n = a ∧ syrOvershoot ⌊c log X⌋ n = r) → 2^{-(a + 1)} · 2^{-r}`. -/
theorem probOddIcc_syrAge_and_syrOvershoot_tendsto {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) (a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun n =>
        syrAge ⌊c * Real.log (X : ℝ)⌋₊ n = a ∧ syrOvershoot ⌊c * Real.log (X : ℝ)⌋₊ n = r))
      Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r)) := by
  obtain ⟨K, hK_pos, hquant⟩ := probOddIcc_syrAge_and_syrOvershoot_quant 1 le_rfl hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B : ℝ := max 2 (max ((2 * (a : ℝ) + 4) / c) (K / ε))
  refine ⟨Nat.ceil (Real.exp B) + 2, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hXgt : Real.exp B < (X : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (X : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp B) + 1 ≤ X by omega)
    linarith
  have hlog_strict : B < Real.log (X : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos B) hXgt
    rwa [Real.log_exp] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) hlog_strict
  have h2a_le : 2 * a + 2 ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    have h1 : (2 * (a : ℝ) + 4) / c < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_strict
    have h2 : 2 * (a : ℝ) + 4 < c * Real.log (X : ℝ) := by linarith [(div_lt_iff₀ hc0).mp h1]
    have hfl := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
    have hR : ((2 * a + 2 : ℕ) : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hbd := hquant (a := a) (r := r) hX2 (by omega) (by omega) hr
  rw [Real.dist_eq]
  have hKlt : K * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < ε := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlogX_pos]
    have hKe : K / ε < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_strict
    linarith [(div_lt_iff₀ hε).mp hKe]
  exact lt_of_le_of_lt hbd hKlt

/-! ### 4.6 Unconditional Collatz Inspection Paradox (`E → 3` vs `2`, `Var → 4` vs `2`, `4.82×` Past Terras) -/

/-- Empirical expectation of a real-valued observable `f : ℕ → ℝ` over odd integers in `[1, X]`. -/
noncomputable def expOddIcc (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ oddIcc X, f n) / ((oddIcc X).card : ℝ)

/-- Empirical variance of a real-valued observable `f : ℕ → ℝ` over odd integers in `[1, X]`. -/
noncomputable def varOddIcc (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  expOddIcc X (fun n => (f n - expOddIcc X f) ^ 2)

/-- Ideal truncated straddling PMF `q_M(v) = v * 2^{-(v+1)}` for `1 ≤ v < M` and `(M + 1) * 2^{-M}` at `v = M`. -/
noncomputable def idealTruncStraddlePMF (M v : ℕ) : ℝ :=
  if 1 ≤ v ∧ v < M then (v : ℝ) * (2 : ℝ)⁻¹ ^ (v + 1)
  else if v = M ∧ 1 ≤ M then ((M : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M
  else 0

/-- Exact 1-step telescoping law for `idealTruncStraddlePMF`:
for EVERY `M ≥ 1` and ANY observable `g : ℕ → ℝ`,
`∑_{v=1}^{M+1} g(v) q_{M+1}(v) = (∑_{v=1}^M g(v) q_M(v)) + (g(M + 1) - g(M)) * (M + 2) * 2^{-(M + 1)}`. -/
theorem idealTruncStraddlePMF_succ_sum {M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℝ) :
    ∑ v ∈ Finset.Icc 1 (M + 1), g v * idealTruncStraddlePMF (M + 1) v =
      (∑ v ∈ Finset.Icc 1 M, g v * idealTruncStraddlePMF M v) +
      (g (M + 1) - g M) * ((M : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (M + 1) := by
  have hIcc1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot1 : M + 1 ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
  have hnot2 : M ∉ Finset.Ico 1 M := by simp only [Finset.mem_Ico]; omega
  rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2, Finset.sum_insert hnot2]
  have hprefix :
      ∑ v ∈ Finset.Ico 1 M, g v * idealTruncStraddlePMF (M + 1) v =
      ∑ v ∈ Finset.Ico 1 M, g v * idealTruncStraddlePMF M v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_Ico] at hv
    unfold idealTruncStraddlePMF
    simp [hv.1, hv.2, show v < M + 1 by omega]
  rw [hprefix]
  have h1 : idealTruncStraddlePMF (M + 1) (M + 1) = ((M : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (M + 1) := by
    unfold idealTruncStraddlePMF
    simp only [lt_irrefl, and_false, ↓reduceIte, true_and, show 1 ≤ M + 1 by omega]
    push_cast; ring
  have h2 : idealTruncStraddlePMF (M + 1) M = (M : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1) := by
    unfold idealTruncStraddlePMF
    simp [hM]
  have h3 : idealTruncStraddlePMF M M = ((M : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M := by
    unfold idealTruncStraddlePMF
    simp [hM]
  rw [h1, h2, h3, pow_succ]
  ring

/-- Exact closed forms for total mass (`1`), mean (`3 - (M + 3) 2^{-M}`), and second moment
(`13 - (2 M^2 + 9 M + 13) 2^{-M}`) of `idealTruncStraddlePMF M` for ALL `M ≥ 1`! -/
theorem idealTruncStraddlePMF_moments {M : ℕ} (hM : 1 ≤ M) :
    (∑ v ∈ Finset.Icc 1 M, idealTruncStraddlePMF M v = 1) ∧
    (∑ v ∈ Finset.Icc 1 M, (v : ℝ) * idealTruncStraddlePMF M v =
      3 - ((M : ℝ) + 3) * (2 : ℝ)⁻¹ ^ M) ∧
    (∑ v ∈ Finset.Icc 1 M, (v : ℝ) ^ 2 * idealTruncStraddlePMF M v =
      13 - (2 * (M : ℝ) ^ 2 + 9 * (M : ℝ) + 13) * (2 : ℝ)⁻¹ ^ M) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, one_pow, pow_one]
    unfold idealTruncStraddlePMF
    norm_num
  | succ k hk ih =>
    refine ⟨?_, ?_, ?_⟩
    · have h := idealTruncStraddlePMF_succ_sum hk (fun _ => (1 : ℝ))
      simp only [one_mul, sub_self, zero_mul, add_zero] at h
      rw [h, ih.1]
    · have h := idealTruncStraddlePMF_succ_sum hk (fun v => (v : ℝ))
      rw [h, ih.2.1]
      push_cast; rw [pow_succ]; ring
    · have h := idealTruncStraddlePMF_succ_sum hk (fun v => (v : ℝ) ^ 2)
      rw [h, ih.2.2]
      push_cast; rw [pow_succ]; ring

/-- Exact fiberwise identity for `expOddIcc` on a bounded `ℕ`-valued observable `h : ℕ → ℕ`. -/
theorem expOddIcc_eq_sum_probOddIcc (X M : ℕ) (h : ℕ → ℕ) (g : ℕ → ℝ)
    (hrange : ∀ n ∈ oddIcc X, h n ∈ Finset.Icc 1 M) :
    expOddIcc X (fun n => g (h n)) =
      ∑ v ∈ Finset.Icc 1 M, g v * probOddIcc X (fun n => h n = v) := by
  unfold expOddIcc probOddIcc
  rw [← Finset.sum_fiberwise_of_maps_to hrange, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ n ∈ (oddIcc X).filter (fun n => h n = v), g (h n) =
      g v * (((oddIcc X).filter (fun n => h n = v)).card : ℝ) := by
    have hpt : ∀ n ∈ (oddIcc X).filter (fun n => h n = v), g (h n) = g v := fun n hn => by
      rw [(Finset.mem_filter.mp hn).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst, mul_div_assoc]
  congr 2; congr 2; ext n; simp

/-- Standard `Var = E[f^2] - (E[f])^2` identity for `varOddIcc` (`X ≥ 1`). -/
theorem varOddIcc_eq_sub_sq {X : ℕ} (hX : 1 ≤ X) (f : ℕ → ℝ) :
    varOddIcc X f = expOddIcc X (fun n => f n ^ 2) - (expOddIcc X f) ^ 2 := by
  unfold varOddIcc expOddIcc
  set μ : ℝ := (∑ n ∈ oddIcc X, f n) / ((oddIcc X).card : ℝ)
  have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hD_ne : ((oddIcc X).card : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hexp : ∑ n ∈ oddIcc X, (f n - μ) ^ 2 =
      (∑ n ∈ oddIcc X, f n ^ 2) - 2 * μ * (∑ n ∈ oddIcc X, f n) +
      μ ^ 2 * ((oddIcc X).card : ℝ) := by
    have h1 : ∀ n ∈ oddIcc X, (f n - μ) ^ 2 = f n ^ 2 - 2 * μ * f n + μ ^ 2 := fun n _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm ((oddIcc X).card : ℝ)]
  rw [hexp]
  have hsum_eq : ∑ n ∈ oddIcc X, f n = μ * ((oddIcc X).card : ℝ) := by
    dsimp only [μ]; field_simp [hD_ne]
  rw [hsum_eq]
  field_simp [hD_ne]
  ring

/-- Elementary `M^k * 2^{-M} → 0` for `k ≤ 2` along any `M : ℕ → ℕ` tending to `atTop`. -/
private theorem tendsto_poly_inv_two_pow {M : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun X => (2 : ℝ)⁻¹ ^ (M X - 1)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X => ((M X : ℝ) + 3) * (2 : ℝ)⁻¹ ^ (M X)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X => (2 * (M X : ℝ) ^ 2 + 9 * (M X : ℝ) + 13) * (2 : ℝ)⁻¹ ^ (M X))
      Filter.atTop (nhds 0) := by
  have hinv_nat : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- `n^2 * 2^{-n} ≤ 24 / n` for all `n ≥ 3` (since `2^n = (1 + 1)^n ≥ C(n, 3) = n(n-1)(n-2)/6 ≥ n^3 / 24` for `n ≥ 6`!)
  have hn2pow0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun n : ℕ => (24 : ℝ) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (24 : ℝ))).mul hinv_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    have hch3 : Nat.choose n 3 ≤ 2 ^ n := by
      have h := Finset.single_le_sum (f := fun k => Nat.choose n k) (fun _ _ => Nat.zero_le _)
        (show 3 ∈ Finset.range (n + 1) by rw [Finset.mem_range]; omega)
      rwa [Nat.sum_range_choose] at h
    have h6ch : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
      have h1 : n * (n - 1) * (n - 2) = Nat.descFactorial n 3 := by
        simp [Nat.descFactorial_succ]; ring
      have h2 := Nat.descFactorial_eq_factorial_mul_choose n 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at h2
      omega
    have hcub : n ^ 3 ≤ 24 * 2 ^ n := by
      have h1 : n ^ 3 ≤ 4 * (n * (n - 1) * (n - 2)) := by
        have ha : n ≤ 2 * (n - 1) := by omega
        have hb : n ≤ 2 * (n - 2) := by omega
        have hmul := Nat.mul_le_mul ha hb
        have hmul2 := Nat.mul_le_mul_left n hmul
        calc n ^ 3 = n * (n * n) := by ring
          _ ≤ n * (2 * (n - 1) * (2 * (n - 2))) := hmul2
          _ = 4 * (n * (n - 1) * (n - 2)) := by ring
      omega
    have hcubR : (n : ℝ) ^ 3 ≤ 24 * (2 : ℝ) ^ n := by exact_mod_cast hcub
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ h2n_pos hn_pos]
    linarith [show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring]
  have hnpow0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn2pow0
      (Filter.Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · exact (hpow0.comp (Filter.tendsto_sub_atTop_nat 1)).comp hM
  · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 3) * (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ => ((n : ℝ) + 3) * (2 : ℝ)⁻¹ ^ n) =
          fun n : ℕ => (n : ℝ) * (2 : ℝ)⁻¹ ^ n + 3 * (2 : ℝ)⁻¹ ^ n := by funext n; ring
      rw [heq]
      simpa using hnpow0.add ((tendsto_const_nhds (x := (3 : ℝ))).mul hpow0)
    exact h1.comp hM
  · have h2 : Filter.Tendsto
        (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 13) * (2 : ℝ)⁻¹ ^ n)
        Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 13) * (2 : ℝ)⁻¹ ^ n) =
          fun n : ℕ => 2 * ((n : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ n) + 9 * ((n : ℝ) * (2 : ℝ)⁻¹ ^ n) +
            13 * (2 : ℝ)⁻¹ ^ n := by funext n; ring
      rw [heq]
      simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hn2pow0).add
        ((tendsto_const_nhds (x := (9 : ℝ))).mul hnpow0)).add
        ((tendsto_const_nhds (x := (13 : ℝ))).mul hpow0)
    exact h2.comp hM

/-- **THE UNCONDITIONAL COLLATZ INSPECTION PARADOX (`collatz_inspection_paradox_oddIcc`)**:
Breaking `4.82×` past the classical Terras barrier (`0 < c < 1 / log(4/3) ≈ 3.476`), with
`t_X = ⌊c * log X⌋₊` and growing truncation `M_X = ⌊log(log X)⌋₊`, as `X → ∞` over odd `n ∈ [1, X]`:
1. **Straddling Mean → `3`** (`expOddIcc X (min (syrStraddleVal t_X n) M_X) → 3`),
2. **Straddling Variance → `4`** (`varOddIcc X (min (syrStraddleVal t_X n) M_X) → 4`),
3. **First-Step Mean → `2`** (`expOddIcc X (min (syracuseVal n) M_X) → 2`),
4. **First-Step Variance → `2`** (`varOddIcc X (min (syracuseVal n) M_X) → 2`).
Simultaneously establishing the exact **`3/2×` Mean Inspection Paradox (`3` vs `2`)** and the exact
**`2×` Variance Inflation (`4` vs `2`)** unconditionally on `[1, X]`! -/
theorem collatz_inspection_paradox_oddIcc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    let t : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
    let M : ℕ → ℕ := fun X => ⌊Real.log (Real.log (X : ℝ))⌋₊
    Filter.Tendsto
      (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
      Filter.atTop (nhds 3) ∧
    Filter.Tendsto
      (fun X : ℕ => varOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
      Filter.atTop (nhds 4) ∧
    Filter.Tendsto
      (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
      Filter.atTop (nhds 2) ∧
    Filter.Tendsto
      (fun X : ℕ => varOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
      Filter.atTop (nhds 2) := by
  dsimp only
  set t : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
  set M : ℕ → ℕ := fun X => ⌊Real.log (Real.log (X : ℝ))⌋₊
  obtain ⟨K, hK_pos, hjoint⟩ := probOddIcc_syrAge_and_syrOvershoot_quant 2 (by omega) hc0 hclt
  -- Show `M X → ∞` as `X → ∞`.
  have hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (Real.exp (Real.exp (b : ℝ))) + 2, fun X hX => ?_⟩
    have hXR : Real.exp (Real.exp (b : ℝ)) ≤ (X : ℝ) := by
      have h1 := Nat.le_ceil (Real.exp (Real.exp (b : ℝ)))
      have h2 : (Nat.ceil (Real.exp (Real.exp (b : ℝ))) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (Real.exp (b : ℝ))) ≤ X by omega)
      linarith
    have hlog1 : Real.exp (b : ℝ) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hXR; rwa [Real.log_exp] at this
    have hlog2 : (b : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hlog1; rwa [Real.log_exp] at this
    exact Nat.le_floor hlog2
  -- Show `Real.log (X : ℝ) → ∞` as `X → ∞`.
  have hlogX_atTop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Show `M X ^ 4 * K * (log X)^(-2) → 0` (since `M X ≤ log(log X) ≤ 4 * (log X)^(1/4)`, so `M X^4 ≤ 256 * log X`!).
  have hM4_err0 : Filter.Tendsto
      (fun X : ℕ => (2 * ((M X : ℝ) ^ 4) * K) * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv_log : Filter.Tendsto (fun X : ℕ => (512 * K) * (Real.log (X : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 512 * K)).mul (tendsto_inv_atTop_zero.comp hlogX_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_log
      (Filter.Eventually.of_forall fun X => by positivity) ?_
    filter_upwards [hlogX_atTop.eventually_ge_atTop 4] with X hlog4
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hM_le : (M X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) :=
      le_trans (Nat.floor_le (Real.log_nonneg (by linarith))) (log_le_four_sqrt_sqrt hlogX_pos)
    have hM4_le : (M X : ℝ) ^ 4 ≤ 256 * Real.log (X : ℝ) := by
      have h1 : (M X : ℝ) ^ 4 ≤ (4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 4
      have h2 : (4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4 = 256 * Real.log (X : ℝ) := by
        have hs1 : Real.sqrt (Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.sqrt (Real.log (X : ℝ)) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        have hs2 : Real.sqrt (Real.log (X : ℝ)) ^ 2 = Real.log (X : ℝ) :=
          Real.sq_sqrt (le_of_lt hlogX_pos)
        calc (4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4
            = 256 * ((Real.sqrt (Real.sqrt (Real.log (X : ℝ))) ^ 2) ^ 2) := by ring
          _ = 256 * Real.log (X : ℝ) := by rw [hs1, hs2]
      linarith
    have hrpow : (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) = ((Real.log (X : ℝ)) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast]
    rw [hrpow]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM4_le (by norm_num : (0 : ℝ) ≤ 2)) (le_of_lt hK_pos))
      (show 0 ≤ ((Real.log (X : ℝ)) ^ 2)⁻¹ by positivity)
    have hsimp : 2 * (256 * Real.log (X : ℝ)) * K * ((Real.log (X : ℝ)) ^ 2)⁻¹ =
        512 * K * (Real.log (X : ℝ))⁻¹ := by
      field_simp [ne_of_gt hlogX_pos]; ring
    linarith
  -- Similarly `8 * M X ^ 3 / X → 0` for the baseline `min (syracuseVal n) (M X)`.
  have hM3_X_err0 : Filter.Tendsto (fun X : ℕ => 8 * (M X : ℝ) ^ 3 / (X : ℝ)) Filter.atTop (nhds 0) := by
    have hinv_sqrt : Filter.Tendsto (fun X : ℕ => 512 * (Real.sqrt (X : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 ^ 2) + 1, fun X hX => by
          have h1 : max b 0 ^ 2 ≤ (X : ℝ) := by
            have := Nat.le_ceil (max b 0 ^ 2)
            have h2 : (Nat.ceil (max b 0 ^ 2) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Nat.ceil (max b 0 ^ 2) ≤ X)
            linarith
          have h3 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (le_max_right b 0)] at h3
          exact le_trans (le_max_left b 0) h3⟩
      simpa using (tendsto_const_nhds (x := (512 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt
      (Filter.Eventually.of_forall fun X => by positivity) ?_
    filter_upwards [hlogX_atTop.eventually_ge_atTop 4] with X hlog4
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      by_contra hle; have hX0 : X = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp hle)
      rw [hX0, Nat.cast_zero, Real.log_zero] at hlog4; linarith
    have hM_le : (M X : ℝ) ≤ Real.log (Real.log (X : ℝ)) :=
      Nat.floor_le (Real.log_nonneg (by linarith))
    have hM_le_4 : (M X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : Real.log (Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) :=
        log_le_four_sqrt_sqrt (by linarith)
      have h2 : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := log_le_two_sqrt hX_pos
      have h3 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (2 * Real.sqrt (X : ℝ)) := Real.sqrt_le_sqrt h2
      have h4 : Real.sqrt (Real.sqrt (Real.log (X : ℝ))) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
        have hX1 : 1 ≤ (X : ℝ) := by
          have := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ Real.log (X : ℝ) by linarith)
          rwa [Real.exp_zero, Real.exp_log hX_pos] at this
        have hlog_le_X : Real.log (X : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact h2
        -- Wait: `Real.log (Real.log X) ≤ Real.log X` and `Real.log X ≤ 6 * X^(1/6)`!
        have hlog6 : Real.log ((X : ℝ) ^ (1 / 6 : ℝ)) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 6 : ℝ))]
        rw [Real.log_rpow hX_pos] at hlog6
        have hlog_le6 : Real.log (X : ℝ) ≤ 6 * (X : ℝ) ^ (1 / 6 : ℝ) := by linarith
        -- Actually even cleaner: `Real.log (Real.log X) ≤ Real.sqrt (Real.log X)`? Wait: prove directly below!
        have hsub : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (X : ℝ) by linarith)]
        -- Use `M X ≤ 6 * X^(1/6)` directly!
        have h1' : (Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4 = Real.log (X : ℝ) := by
          have hs1 := Real.sq_sqrt (Real.sqrt_nonneg (Real.log (X : ℝ)))
          have hs2 := Real.sq_sqrt (show 0 ≤ Real.log (X : ℝ) by linarith)
          calc (Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4
              = ((Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 2) ^ 2 := by ring
            _ = Real.log (X : ℝ) := by rw [hs1, hs2]
        have h2' : (Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4 ≤ ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 4 := by
          rw [h1', ← Real.rpow_natCast ((X : ℝ) ^ (1 / 6 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hX_pos)]
          have hlog23 : Real.log ((X : ℝ) ^ (2 / 3 : ℝ)) ≤ (X : ℝ) ^ (2 / 3 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (2 / 3 : ℝ))
          rw [Real.log_rpow hX_pos] at hlog23
          have hX23 : (2 / 3 : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) - 1 := hlog23
          have hlog32 : Real.log ((X : ℝ) ^ (1 / 2 : ℝ)) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ))]
          -- Compare `log X` vs `X^(2/3)` using `log (X^(1/3)) ≤ X^(1/3)` ⇒ `log X ≤ 3 X^(1/3) ≤ X^(2/3)` for `X ≥ 27` (`log X ≥ 4` ⇒ `X ≥ e^4 > 54 > 27`!)
          have hX27 : (27 : ℝ) ≤ (X : ℝ) := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have he4 : (27 : ℝ) ≤ Real.exp 4 := by
              have h1 : (2.5 : ℝ) ≤ Real.exp 1 := by
                have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
                simp [Finset.sum_range_succ, Nat.factorial] at this
                linarith
              have hpow : (2.5 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
              rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
            have := Real.exp_le_exp.mpr hlog4
            rw [Real.exp_log hX_pos] at this; linarith
          have hX13_ge3 : (3 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
            have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 27) hX27 (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
              rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
            linarith
          have hlog_le3 : Real.log (X : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 3 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 3 : ℝ))
            rw [Real.log_rpow hX_pos] at this; linarith
          have h3_le : 3 * (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hX13_ge3 (by positivity)
          rw [← Real.rpow_add hX_pos] at h3_le
          have hexp : (1 / 6 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 3 + 1 / 3 := by norm_num
          rw [hexp]; linarith
        have hsq := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h2')
        have hA : Real.sqrt (Real.sqrt ((Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4)) =
            Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by
          rw [show (Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 4 =
              ((Real.sqrt (Real.sqrt (Real.log (X : ℝ)))) ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)]
        have hB : Real.sqrt (Real.sqrt (((X : ℝ) ^ (1 / 6 : ℝ)) ^ 4)) = (X : ℝ) ^ (1 / 6 : ℝ) := by
          rw [show ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 4 = (((X : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
        linarith
      linarith
    have hM3_le : (M X : ℝ) ^ 3 ≤ 64 * Real.sqrt (X : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_4 3
      have h2 : (4 * (X : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = 64 * Real.sqrt (X : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 6 : ℝ)) 3,
            ← Real.rpow_mul (le_of_lt hX_pos), Real.sqrt_eq_rpow]
        norm_num
      linarith
    have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    calc
      8 * (M X : ℝ) ^ 3 / (X : ℝ)
          ≤ 8 * (64 * Real.sqrt (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM3_le (by norm_num)) (le_of_lt hX_pos)
      _ = 512 * (Real.sqrt (X : ℝ))⁻¹ := by
            have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hX_pos)
            conv_lhs => arg 2; rw [← hsq]
            field_simp [ne_of_gt hsqrt_pos]; ring
  -- Eventually `X ≥ 2`, `M X ≥ 1`, and `M X ≤ t X / 2`!
  have hev_setup : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ X ∧ 1 ≤ M X ∧ M X ≤ t X / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2, hM_atTop.eventually_ge_atTop 1,
        hlogX_atTop.eventually_ge_atTop (max 4 ((32 / c) ^ 2))] with X hX2 hM1 hlog_ge
    refine ⟨hX2, hM1, ?_⟩
    have hlog4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_ge
    have hM_le : (M X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) :=
      le_trans (Nat.floor_le (Real.log_nonneg (by linarith))) (log_le_four_sqrt_sqrt (by linarith))
    have hsqrt4_le : Real.sqrt (Real.sqrt (Real.log (X : ℝ))) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have h1 := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h1
    have h32 : 32 / c ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hlog_ge)
      rwa [Real.sqrt_sq (by positivity)] at this
    have h4sqrt_le : 4 * Real.sqrt (Real.log (X : ℝ)) ≤ (c / 8) * Real.log (X : ℝ) := by
      have h1 : 32 ≤ c * Real.sqrt (Real.log (X : ℝ)) := by linarith [(div_le_iff₀ hc0).mp h32]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      nlinarith
    have ht_ge : c * Real.log (X : ℝ) / 2 ≤ (t X : ℝ) := by
      have hclog : 8 ≤ c * Real.log (X : ℝ) := by
        have h1 : 32 ≤ c * Real.sqrt (Real.log (X : ℝ)) := by linarith [(div_le_iff₀ hc0).mp h32]
        have h2 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by nlinarith)
          rwa [Real.sqrt_sq (by linarith)] at this
        nlinarith
      dsimp only [t]; linarith [Nat.lt_floor_add_one (c * Real.log (X : ℝ))]
    have h2M_le : 2 * (M X : ℝ) ≤ (t X : ℝ) := by linarith
    have h2M_nat : 2 * M X ≤ t X := by exact_mod_cast h2M_le
    omega
  -- Prove uniform moment approximation for `min (syrStraddleVal (t X) n) (M X)` (`g(v) = v` and `g(v) = v^2`)!
  have hstraddle_mom : ∀ p_exp : ℕ, p_exp ≤ 2 →
      ∀ᶠ X : ℕ in Filter.atTop,
        |expOddIcc X (fun n => (((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ) ^ p_exp)) -
          ∑ v ∈ Finset.Icc 1 (M X), (v : ℝ) ^ p_exp * idealTruncStraddlePMF (M X) v| ≤
        (2 * (M X : ℝ) ^ 4 * K) * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
    intro p_exp hp_le
    filter_upwards [hev_setup] with X ⟨hX2, hM1, hM_half⟩
    have hX1 : 1 ≤ X := by omega
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hrange : ∀ n ∈ oddIcc X, min (syrStraddleVal (t X) n) (M X) ∈ Finset.Icc 1 (M X) := by
      intro n hn
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      have hstr := syrStraddleVal_eq_syracuseVal (t := t X) hodd
      have hge1 : 1 ≤ syrStraddleVal (t X) n := by unfold syrStraddleVal; omega
      exact Finset.mem_Icc.mpr ⟨le_min hge1 hM1, min_le_right _ _⟩
    rw [expOddIcc_eq_sum_probOddIcc X (M X) (fun n => min (syrStraddleVal (t X) n) (M X))
          (fun v => (v : ℝ) ^ p_exp) hrange]
    -- Pointwise PMF bound for every `1 ≤ v < M X`!
    have hpmf_lt : ∀ v ∈ Finset.Ico 1 (M X),
        |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
          idealTruncStraddlePMF (M X) v| ≤
        (v : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
      intro v hv
      rw [Finset.mem_Ico] at hv
      have hsum_prob :
          probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) =
          ∑ a ∈ Finset.range v,
            probOddIcc X (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a) := by
        unfold probOddIcc
        rw [← Finset.sum_div]
        congr 1
        have hpart :
            (oddIcc X).filter (fun n => min (syrStraddleVal (t X) n) (M X) = v) =
              (Finset.range v).biUnion
                (fun a => (oddIcc X).filter
                  (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a)) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hn, hmin⟩
            have hodd : Odd n := (Finset.mem_filter.mp hn).2
            have hstr := syrStraddleVal_eq_syracuseVal (t := t X) hodd
            have hval : syrAge (t X) n + syrOvershoot (t X) n = v := by
              unfold syrStraddleVal at hmin; omega
            exact ⟨syrAge (t X) n, by omega, hn, rfl, by omega⟩
          · rintro ⟨a, ha, hn, hage, hov⟩
            refine ⟨hn, ?_⟩
            unfold syrStraddleVal; rw [hage, hov]
            have : a + (v - a) = v := by omega
            rw [this]; omega
        have hpair : Set.PairwiseDisjoint (↑(Finset.range v) : Set ℕ)
            (fun a => (oddIcc X).filter
              (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a)) := by
          intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro n hn₁ hn₂
          exact hne ((Finset.mem_filter.mp hn₁).2.1.symm.trans (Finset.mem_filter.mp hn₂).2.1)
        have hcard_eq :
            ((oddIcc X).filter (fun n => min (syrStraddleVal (t X) n) (M X) = v)).card =
              ∑ a ∈ Finset.range v,
                ((oddIcc X).filter (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a)).card := by
          rw [hpart, Finset.card_biUnion hpair]
        have hcardR :
            (((oddIcc X).filter (fun n => min (syrStraddleVal (t X) n) (M X) = v)).card : ℝ) =
              ∑ a ∈ Finset.range v,
                (((oddIcc X).filter (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a)).card : ℝ) := by
          exact_mod_cast hcard_eq
        convert hcardR using 1
        · congr 2; ext n; simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          congr 2; ext n; simp
      have hideal_eq : idealTruncStraddlePMF (M X) v =
          ∑ a ∈ Finset.range v, (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ (v - a) := by
        unfold idealTruncStraddlePMF
        simp only [hv.1, hv.2, and_self, ↓reduceIte]
        have hpt : ∀ a ∈ Finset.range v,
            (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ (v - a) = (2 : ℝ)⁻¹ ^ (v + 1) := by
          intro a ha
          rw [Finset.mem_range] at ha
          rw [← pow_add, show a + 1 + (v - a) = v + 1 by omega]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_prob, hideal_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ a ∈ Finset.range v,
            (probOddIcc X (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a) -
              (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ (v - a))|
            ≤ ∑ a ∈ Finset.range v,
                |probOddIcc X (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = v - a) -
                  (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ (v - a)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Finset.range v, K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [Finset.mem_range] at ha
              have hM_half' : M X ≤ ⌊c * Real.log (X : ℝ)⌋₊ / 2 := hM_half
              exact hjoint (a := a) (r := v - a) hX2 (by omega) (by omega) (by omega)
        _ = (v : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    -- Boundary atom `v = M X`: both probabilities sum to `1` over `Icc 1 (M X)`!
    have hsum_emp_one :
        ∑ v ∈ Finset.Icc 1 (M X), probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) = 1 := by
      have h1 := expOddIcc_eq_sum_probOddIcc X (M X) (fun n => min (syrStraddleVal (t X) n) (M X))
        (fun _ => (1 : ℝ)) hrange
      simp only [one_mul] at h1
      rw [← h1]
      unfold expOddIcc
      have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self (ne_of_gt hD_pos)]
    have hsum_id_one := (idealTruncStraddlePMF_moments hM1).1
    have hIcc_split : Finset.Icc 1 (M X) = insert (M X) (Finset.Ico 1 (M X)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotM : M X ∉ Finset.Ico 1 (M X) := by simp only [Finset.mem_Ico]; omega
    have hpmf_M :
        |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = M X) -
          idealTruncStraddlePMF (M X) (M X)| ≤
        ((M X : ℝ) ^ 2) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
      rw [hIcc_split, Finset.sum_insert hnotM] at hsum_emp_one hsum_id_one
      have hdiff_eq :
          probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = M X) -
            idealTruncStraddlePMF (M X) (M X) =
          -(∑ v ∈ Finset.Ico 1 (M X),
              (probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                idealTruncStraddlePMF (M X) v)) := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [hdiff_eq, abs_neg]
      calc
        |∑ v ∈ Finset.Ico 1 (M X),
            (probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
              idealTruncStraddlePMF (M X) v)|
            ≤ ∑ v ∈ Finset.Ico 1 (M X),
                |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                  idealTruncStraddlePMF (M X) v| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ Finset.Ico 1 (M X), (M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have h1 := hpmf_lt v hv
              have hv_le : (v : ℝ) ≤ (M X : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hv).2
              have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (le_of_lt hK_pos))
                (show 0 ≤ (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) by positivity)
              linarith
        _ = ((M X - 1 : ℕ) : ℝ) * ((M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (M X : ℝ) * ((M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
              have hle : ((M X - 1 : ℕ) : ℝ) ≤ (M X : ℝ) := by exact_mod_cast Nat.sub_le (M X) 1
              exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (M X : ℝ) ^ 2 * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by ring
    -- Combine over all `v ∈ Finset.Icc 1 (M X)`!
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ v ∈ Finset.Icc 1 (M X),
          ((v : ℝ) ^ p_exp * probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
            (v : ℝ) ^ p_exp * idealTruncStraddlePMF (M X) v)|
          ≤ ∑ v ∈ Finset.Icc 1 (M X),
              (v : ℝ) ^ p_exp *
                |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                  idealTruncStraddlePMF (M X) v| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (M X : ℝ) ^ 2 *
            (∑ v ∈ Finset.Icc 1 (M X),
              |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                idealTruncStraddlePMF (M X) v|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun v hv => ?_
            have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).1
            have hvM : (v : ℝ) ≤ (M X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
            have hpow_le : (v : ℝ) ^ p_exp ≤ (M X : ℝ) ^ 2 := by
              calc (v : ℝ) ^ p_exp ≤ (v : ℝ) ^ 2 := pow_le_pow_right₀ hv1 hp_le
                _ ≤ (M X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hvM 2
            exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      _ ≤ (M X : ℝ) ^ 2 * (2 * (M X : ℝ) ^ 2 * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [hIcc_split, Finset.sum_insert hnotM]
            have hrest :
                ∑ v ∈ Finset.Ico 1 (M X),
                  |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                    idealTruncStraddlePMF (M X) v| ≤
                (M X : ℝ) ^ 2 * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
              calc
                ∑ v ∈ Finset.Ico 1 (M X),
                    |probOddIcc X (fun n => min (syrStraddleVal (t X) n) (M X) = v) -
                      idealTruncStraddlePMF (M X) v|
                    ≤ ∑ _v ∈ Finset.Ico 1 (M X), (M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
                      refine Finset.sum_le_sum fun v hv => ?_
                      have hv_le : (v : ℝ) ≤ (M X : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hv).2
                      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (le_of_lt hK_pos))
                        (show 0 ≤ (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) by positivity)
                      linarith [hpmf_lt v hv]
                _ = ((M X - 1 : ℕ) : ℝ) * ((M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ))) := by
                      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                _ ≤ (M X : ℝ) * ((M X : ℝ) * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (M X) 1) (by positivity)
                _ = (M X : ℝ) ^ 2 * K * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by ring
            linarith
      _ = (2 * (M X : ℝ) ^ 4 * K) * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by ring
  -- Same 25-line moment approximation for the baseline `min (syracuseVal n) (M X)` vs `geomTruncOvershootPMF 2 (M X)`!
  have hbase_mom : ∀ p_exp : ℕ, p_exp ≤ 2 →
      ∀ᶠ X : ℕ in Filter.atTop,
        |expOddIcc X (fun n => (((min (syracuseVal n) (M X) : ℕ) : ℝ) ^ p_exp)) -
          ∑ v ∈ Finset.Icc 1 (M X), (v : ℝ) ^ p_exp * geomTruncOvershootPMF 2 (M X) v| ≤
        8 * (M X : ℝ) ^ 3 / (X : ℝ) := by
    intro p_exp hp_le
    filter_upwards [hev_setup] with X ⟨hX2, hM1, _⟩
    have hX1 : 1 ≤ X := by omega
    have hrange : ∀ n ∈ oddIcc X, min (syracuseVal n) (M X) ∈ Finset.Icc 1 (M X) := by
      intro n hn
      have hodd : Odd n := (Finset.mem_filter.mp hn).2
      have hv1 : 1 ≤ syracuseVal n := syracuseVal_pos (Nat.odd_iff.mp hodd)
      exact Finset.mem_Icc.mpr ⟨le_min hv1 hM1, min_le_right _ _⟩
    rw [expOddIcc_eq_sum_probOddIcc X (M X) (fun n => min (syracuseVal n) (M X))
          (fun v => (v : ℝ) ^ p_exp) hrange]
    have hpmf_lt : ∀ v ∈ Finset.Ico 1 (M X),
        |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
          geomTruncOvershootPMF 2 (M X) v| ≤ 4 / (X : ℝ) := by
      intro v hv
      rw [Finset.mem_Ico] at hv
      have hcongr : probOddIcc X (fun n => min (syracuseVal n) (M X) = v) =
          probOddIcc X (fun n => syracuseVal n = v) :=
        probOddIcc_congr X fun n _ => ⟨fun h => by omega, fun h => by omega⟩
      rw [hcongr]
      have hpmf_eq : geomTruncOvershootPMF 2 (M X) v = (2 : ℝ)⁻¹ ^ v := by
        unfold geomTruncOvershootPMF
        simp only [hv.1, hv.2, and_self, ↓reduceIte]
        have hv_eq : v = (v - 1) + 1 := by omega
        conv_rhs => rw [hv_eq, pow_succ']
        ring
      rw [hpmf_eq]
      exact probOddIcc_syracuseVal_approx hX1 hv.1
    have hsum_emp_one :
        ∑ v ∈ Finset.Icc 1 (M X), probOddIcc X (fun n => min (syracuseVal n) (M X) = v) = 1 := by
      have h1 := expOddIcc_eq_sum_probOddIcc X (M X) (fun n => min (syracuseVal n) (M X))
        (fun _ => (1 : ℝ)) hrange
      simp only [one_mul] at h1
      rw [← h1]; unfold expOddIcc
      have hD_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self (ne_of_gt hD_pos)]
    have hsum_id_one := geomTruncOvershoot_sum_one (p := 2) (by norm_num) hM1
    have hIcc_split : Finset.Icc 1 (M X) = insert (M X) (Finset.Ico 1 (M X)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotM : M X ∉ Finset.Ico 1 (M X) := by simp only [Finset.mem_Ico]; omega
    have hpmf_M :
        |probOddIcc X (fun n => min (syracuseVal n) (M X) = M X) -
          geomTruncOvershootPMF 2 (M X) (M X)| ≤ (M X : ℝ) * (4 / (X : ℝ)) := by
      rw [hIcc_split, Finset.sum_insert hnotM] at hsum_emp_one hsum_id_one
      have hdiff_eq :
          probOddIcc X (fun n => min (syracuseVal n) (M X) = M X) -
            geomTruncOvershootPMF 2 (M X) (M X) =
          -(∑ v ∈ Finset.Ico 1 (M X),
              (probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                geomTruncOvershootPMF 2 (M X) v)) := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [hdiff_eq, abs_neg]
      calc
        |∑ v ∈ Finset.Ico 1 (M X),
            (probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
              geomTruncOvershootPMF 2 (M X) v)|
            ≤ ∑ v ∈ Finset.Ico 1 (M X),
                |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                  geomTruncOvershootPMF 2 (M X) v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ Finset.Ico 1 (M X), 4 / (X : ℝ) := Finset.sum_le_sum hpmf_lt
        _ = ((M X - 1 : ℕ) : ℝ) * (4 / (X : ℝ)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (M X : ℝ) * (4 / (X : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (M X) 1) (by positivity)
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ v ∈ Finset.Icc 1 (M X),
          ((v : ℝ) ^ p_exp * probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
            (v : ℝ) ^ p_exp * geomTruncOvershootPMF 2 (M X) v)|
          ≤ ∑ v ∈ Finset.Icc 1 (M X),
              (v : ℝ) ^ p_exp *
                |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                  geomTruncOvershootPMF 2 (M X) v| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (M X : ℝ) ^ 2 *
            (∑ v ∈ Finset.Icc 1 (M X),
              |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                geomTruncOvershootPMF 2 (M X) v|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun v hv => ?_
            have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).1
            have hvM : (v : ℝ) ≤ (M X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
            have hpow_le : (v : ℝ) ^ p_exp ≤ (M X : ℝ) ^ 2 :=
              le_trans (pow_le_pow_right₀ hv1 hp_le) (pow_le_pow_left₀ (by linarith) hvM 2)
            exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      _ ≤ (M X : ℝ) ^ 2 * (2 * (M X : ℝ) * (4 / (X : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [hIcc_split, Finset.sum_insert hnotM]
            have hrest :
                ∑ v ∈ Finset.Ico 1 (M X),
                  |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                    geomTruncOvershootPMF 2 (M X) v| ≤ (M X : ℝ) * (4 / (X : ℝ)) := by
              calc
                ∑ v ∈ Finset.Ico 1 (M X),
                    |probOddIcc X (fun n => min (syracuseVal n) (M X) = v) -
                      geomTruncOvershootPMF 2 (M X) v|
                    ≤ ∑ _v ∈ Finset.Ico 1 (M X), 4 / (X : ℝ) := Finset.sum_le_sum hpmf_lt
                _ = ((M X - 1 : ℕ) : ℝ) * (4 / (X : ℝ)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                _ ≤ (M X : ℝ) * (4 / (X : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (M X) 1) (by positivity)
            linarith
      _ = 8 * (M X : ℝ) ^ 3 / (X : ℝ) := by ring
  -- Extract all 4 limits cleanly via `tendsto_of_tendsto_of_tendsto_of_le_of_le'` & `tendsto_poly_inv_two_pow`!
  obtain ⟨hdec_shift, hdec_lin, hdec_quad⟩ := tendsto_poly_inv_two_pow hM_atTop
  have hstraddle_mean :
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 3) := by
    have hdiff0 : Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)) -
          (3 - ((M X : ℝ) + 3) * (2 : ℝ)⁻¹ ^ (M X)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hM4_err0
      filter_upwards [hev_setup, hstraddle_mom 1 (by omega)] with X ⟨_, hM1, _⟩ hmom
      rw [Real.norm_eq_abs, ← (idealTruncStraddlePMF_moments hM1).2.1]
      simpa only [pow_one] using hmom
    have hideal : Filter.Tendsto (fun X : ℕ => 3 - ((M X : ℝ) + 3) * (2 : ℝ)⁻¹ ^ (M X))
        Filter.atTop (nhds 3) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub hdec_lin
    have hsum := hdiff0.add hideal
    simpa only [sub_add_cancel, zero_add] using hsum
  have hstraddle_m2 :
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ) ^ 2))
        Filter.atTop (nhds 13) := by
    have hdiff0 : Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ) ^ 2) -
          (13 - (2 * (M X : ℝ) ^ 2 + 9 * (M X : ℝ) + 13) * (2 : ℝ)⁻¹ ^ (M X)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hM4_err0
      filter_upwards [hev_setup, hstraddle_mom 2 (by omega)] with X ⟨_, hM1, _⟩ hmom
      rw [Real.norm_eq_abs, ← (idealTruncStraddlePMF_moments hM1).2.2]
      exact hmom
    have hideal : Filter.Tendsto
        (fun X : ℕ => 13 - (2 * (M X : ℝ) ^ 2 + 9 * (M X : ℝ) + 13) * (2 : ℝ)⁻¹ ^ (M X))
        Filter.atTop (nhds 13) := by
      simpa using (tendsto_const_nhds (x := (13 : ℝ))).sub hdec_quad
    have hsum := hdiff0.add hideal
    simpa only [sub_add_cancel, zero_add] using hsum
  have hstraddle_var :
      Filter.Tendsto
        (fun X : ℕ => varOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 4) := by
    have hlim : Filter.Tendsto
        (fun X : ℕ =>
          expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ) ^ 2) -
          (expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ))) ^ 2)
        Filter.atTop (nhds (13 - 3 ^ 2)) :=
      hstraddle_m2.sub (hstraddle_mean.pow 2)
    have h4 : (13 : ℝ) - 3 ^ 2 = 4 := by norm_num
    rw [h4] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    exact (varOddIcc_eq_sub_sq hX1 _).symm
  -- Baseline `min (syracuseVal n) (M X)`: mean `→ 2`, second moment `→ 6`, variance `→ 2`!
  have hbase_mean :
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 2) := by
    have hdiff0 : Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)) -
          (2 - (2 : ℝ)⁻¹ ^ (M X - 1)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hM3_X_err0
      filter_upwards [hev_setup, hbase_mom 1 (by omega)] with X ⟨_, hM1, _⟩ hmom
      rw [Real.norm_eq_abs]
      have hid := geomTruncOvershoot_mean (p := 2) (by norm_num) hM1
      have hid' : (1 + geomAgeMean 2 (M X - 1)) = 2 - (2 : ℝ)⁻¹ ^ (M X - 1) := by
        unfold geomAgeMean; ring
      rw [← hid', ← hid]
      simpa only [pow_one] using hmom
    have hideal : Filter.Tendsto (fun X : ℕ => 2 - (2 : ℝ)⁻¹ ^ (M X - 1)) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdec_shift
    have hsum := hdiff0.add hideal
    simpa only [sub_add_cancel, zero_add] using hsum
  have hbase_m2 :
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ) ^ 2))
        Filter.atTop (nhds 6) := by
    -- Express `∑ v^2 * geomTruncOvershootPMF 2 M v = Var + Mean^2 = geomAgeVar 2 (M - 1) + (2 - 2^{-(M-1)})^2`!
    have hideal_m2 : ∀ {m : ℕ}, 1 ≤ m →
        ∑ v ∈ Finset.Icc 1 m, (v : ℝ) ^ 2 * geomTruncOvershootPMF 2 m v =
          geomAgeVar 2 (m - 1) + (1 + geomAgeMean 2 (m - 1)) ^ 2 := by
      intro m hm
      set μ := 1 + geomAgeMean 2 (m - 1)
      have hvar := geomTruncOvershoot_var (p := 2) (by norm_num) hm
      have hmean := geomTruncOvershoot_mean (p := 2) (by norm_num) hm
      have hone := geomTruncOvershoot_sum_one (p := 2) (by norm_num) hm
      have hexp : ∑ v ∈ Finset.Icc 1 m, ((v : ℝ) - μ) ^ 2 * geomTruncOvershootPMF 2 m v =
          (∑ v ∈ Finset.Icc 1 m, (v : ℝ) ^ 2 * geomTruncOvershootPMF 2 m v) -
          2 * μ * (∑ v ∈ Finset.Icc 1 m, (v : ℝ) * geomTruncOvershootPMF 2 m v) +
          μ ^ 2 * (∑ v ∈ Finset.Icc 1 m, geomTruncOvershootPMF 2 m v) := by
        have hpt : ∀ v ∈ Finset.Icc 1 m,
            ((v : ℝ) - μ) ^ 2 * geomTruncOvershootPMF 2 m v =
            (v : ℝ) ^ 2 * geomTruncOvershootPMF 2 m v -
            2 * μ * ((v : ℝ) * geomTruncOvershootPMF 2 m v) +
            μ ^ 2 * geomTruncOvershootPMF 2 m v := fun v _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [μ] at hexp
      rw [hvar, hmean, hone] at hexp
      linarith
    have hdiff0 : Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ) ^ 2) -
          (geomAgeVar 2 (M X - 1) + (1 + geomAgeMean 2 (M X - 1)) ^ 2))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hM3_X_err0
      filter_upwards [hev_setup, hbase_mom 2 (by omega)] with X ⟨_, hM1, _⟩ hmom
      rw [Real.norm_eq_abs, ← hideal_m2 hM1]
      exact hmom
    have hvar_lim : Filter.Tendsto (fun X : ℕ => geomAgeVar 2 (M X - 1)) Filter.atTop (nhds 2) := by
      have h := (geomStraddle_tendsto_limits (p := 2) (by norm_num) 0).2
      have h0 : geomAgeVar 2 0 = 0 := by unfold geomAgeVar; norm_num
      simp only [h0, zero_add] at h
      have h2 : Filter.Tendsto (fun m : ℕ => geomAgeVar 2 (m - 1)) Filter.atTop (nhds 2) := by
        convert h using 1; norm_num
      exact h2.comp hM_atTop
    have hmean_lim : Filter.Tendsto (fun X : ℕ => 1 + geomAgeMean 2 (M X - 1)) Filter.atTop (nhds 2) := by
      have heq : (fun X : ℕ => 1 + geomAgeMean 2 (M X - 1)) = fun X => 2 - (2 : ℝ)⁻¹ ^ (M X - 1) := by
        funext X; unfold geomAgeMean; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdec_shift
    have hideal : Filter.Tendsto
        (fun X : ℕ => geomAgeVar 2 (M X - 1) + (1 + geomAgeMean 2 (M X - 1)) ^ 2)
        Filter.atTop (nhds 6) := by
      have h := hvar_lim.add (hmean_lim.pow 2)
      norm_num at h
      exact h
    have hsum := hdiff0.add hideal
    simpa only [sub_add_cancel, zero_add] using hsum
  have hbase_var :
      Filter.Tendsto
        (fun X : ℕ => varOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 2) := by
    have hlim : Filter.Tendsto
        (fun X : ℕ =>
          expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ) ^ 2) -
          (expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ))) ^ 2)
        Filter.atTop (nhds (6 - 2 ^ 2)) :=
      hbase_m2.sub (hbase_mean.pow 2)
    have h2 : (6 : ℝ) - 2 ^ 2 = 2 := by norm_num
    rw [h2] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    exact (varOddIcc_eq_sub_sq hX1 _).symm
  exact ⟨hstraddle_mean, hstraddle_var, hbase_mean, hbase_var⟩

end UnconditionalRenewalAndInspectionParadox

/-! ## §5. Master Capstone Theorem -/

section MasterCapstone

/-- **Master Capstone Theorem (`collatz_renewal_and_inspection_paradox_master`)**:
Unifies all four pillars of Collatz / Syracuse renewal theory and the Inspection Paradox:
1. **Exact Deterministic Renewal Duality**: compressed duality
   `S_k(n) ≤ t ↔ k + 1 ≤ compOddCount (t + 1) n`, `syrHitsHeight t n ↔ Odd (compIter t n)`,
   uncompressed duality `S_k(n) ≤ t ↔ k + 1 ≤ stdOddCount (t + k + 1) n`, and the exact
   sharp-offset boundary witness at `n = 1, k = 1, t = 1`;
2. **Exact General-`p` Geometric Renewal & Inspection Paradox**: for EVERY `p > 1`, exact
   Blackwell mass `(p - 1) / p`, exact truncated straddling mean & variance, exact `M → ∞`
   mean `(p + 1)/(p - 1) - p^{-t}/(p - 1)` (`3 - 2^{-t}` at `p = 2`) and variance
   `(2 p - (2 t (p - 1) + p - 1) p^{-t} - p^{-2 t}) / (p - 1)^2`
   (`4 - (2 t + 1) 2^{-t} - 2^{-2 t}` at `p = 2`);
3. **Exact Zero-Error `2`-Adic Cylinder Renewal & Independence**: on `OddRes(t + M + 1)`, exact
   Blackwell renewal (`1/2`), exact Binomial(`t, 1/2`) renewal count, exact joint age–overshoot
   independence `geomAgePMF 2 t a * geomOvershootPMF 2 r`, and exact straddling mean & variance;
4. **Unconditional `4.82×`-Past-Terras Renewal Laws & Collatz Inspection Paradox on `[1, X]`**:
   for EVERY `0 < c < 1 / log(4/3)` (`≈ 3.476`), unconditional Blackwell renewal (`→ 1 / 2`),
   unconditional Elementary Renewal LLN (`N_{⌊c log X⌋} / ⌊c log X⌋ → 1 / 2`), unconditional
   joint age–overshoot independence (`→ 2^{-(a + 1)} · 2^{-r}`), and the unconditional
   Collatz Inspection Paradox (`E[V_{t_X, M_X}] → 3` vs `E[v_{1, M_X}] → 2`, and
   `Var(V_{t_X, M_X}) → 4` vs `Var(v_{1, M_X}) → 2`). -/
theorem collatz_renewal_and_inspection_paradox_master :
    -- (1) Deterministic Syracuse–Compressed–Standard Renewal Dualities
    ((∀ {n : ℕ}, Odd n → ∀ k t : ℕ,
        (syracuseExpSum k n ≤ t ↔ k + 1 ≤ compOddCount (t + 1) n) ∧
        (syracuseExpSum k n ≤ t ↔ k + 1 ≤ stdOddCount (t + k + 1) n)) ∧
      (∀ {n t : ℕ}, Odd n → 1 ≤ t → (syrHitsHeight t n ↔ Odd (compIter t n))) ∧
      (syracuseExpSum 1 1 = 2 ∧ stdOddCount 2 1 = 1 ∧ stdOddCount 3 1 = 1)) ∧
    -- (2) General-`p` Exact Blackwell Mass & Inspection Paradox
    ((∀ {p : ℝ}, 1 < p → ∀ {t : ℕ}, 1 ≤ t → geomRenMass p t = (p - 1) / p) ∧
      (∀ {p : ℝ}, 1 < p → ∀ t : ℕ,
        Filter.Tendsto
          (fun M : ℕ => (p + 1) / (p - 1) - (p⁻¹ ^ t + p⁻¹ ^ (M - 1)) / (p - 1))
          Filter.atTop (nhds ((p + 1) / (p - 1) - (1 / (p - 1)) * p⁻¹ ^ t)) ∧
        Filter.Tendsto
          (fun M : ℕ => geomAgeVar p t + geomAgeVar p (M - 1))
          Filter.atTop
          (nhds ((2 * p - (2 * (t : ℝ) * (p - 1) + p - 1) * p⁻¹ ^ t - p⁻¹ ^ (2 * t)) / (p - 1) ^ 2))) ∧
      (∀ t : ℕ,
        ((2 + 1 : ℝ) / (2 - 1) - (1 / (2 - 1)) * (2 : ℝ)⁻¹ ^ t = 3 - (2 : ℝ)⁻¹ ^ t) ∧
        ((2 * (2 : ℝ) - (2 * (t : ℝ) * (2 - 1) + 2 - 1) * (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (2 * t)) /
            (2 - 1) ^ 2 =
          4 - (2 * (t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (2 * t)))) ∧
    -- (3) Exact Zero-Error `2`-Adic Cylinder Renewal & Independence
    ((∀ {t : ℕ}, 1 ≤ t → oddResProb t (syrHitsHeight t) = 1 / 2) ∧
      (∀ t k : ℕ, oddResProb t (fun n => syrRenewalCount t n = k) = (Nat.choose t k : ℝ) / (2 : ℝ) ^ t) ∧
      (∀ (t M : ℕ) {a r : ℕ}, a ≤ t → 1 ≤ r → r ≤ M →
        oddResProb (t + M) (fun n => syrAge t n = a ∧ syrOvershoot t n = r) =
          geomAgePMF 2 t a * geomOvershootPMF 2 r) ∧
      (∀ (t : ℕ) {M : ℕ}, 1 ≤ M →
        let μ := 3 - (2 : ℝ)⁻¹ ^ t - (2 : ℝ)⁻¹ ^ (M - 1)
        oddResAvg (t + M) (fun n => ((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ)) = μ ∧
        oddResAvg (t + M) (fun n => (((syrAge t n + min (syrOvershoot t n) M : ℕ) : ℝ) - μ) ^ 2) =
          geomAgeVar 2 t + geomAgeVar 2 (M - 1))) ∧
    -- (4) Unconditional `4.82×`-Past-Terras Renewal Laws & Collatz Inspection Paradox
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      let t : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
      let M : ℕ → ℕ := fun X => ⌊Real.log (Real.log (X : ℝ))⌋₊
      Filter.Tendsto (fun X : ℕ => probOddIcc X (syrHitsHeight (t X))) Filter.atTop (nhds (1 / 2)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Filter.Tendsto
          (fun X : ℕ => probOddIcc X (fun n => ε < |(syrRenewalCount (t X) n : ℝ) / (t X : ℝ) - 1 / 2|))
          Filter.atTop (nhds 0)) ∧
      (∀ (a : ℕ) {r : ℕ}, 1 ≤ r →
        Filter.Tendsto
          (fun X : ℕ => probOddIcc X (fun n => syrAge (t X) n = a ∧ syrOvershoot (t X) n = r))
          Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ r))) ∧
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 3) ∧
      Filter.Tendsto
        (fun X : ℕ => varOddIcc X (fun n => ((min (syrStraddleVal (t X) n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 4) ∧
      Filter.Tendsto
        (fun X : ℕ => expOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 2) ∧
      Filter.Tendsto
        (fun X : ℕ => varOddIcc X (fun n => ((min (syracuseVal n) (M X) : ℕ) : ℝ)))
        Filter.atTop (nhds 2)) := by
  refine ⟨⟨fun {_n} hodd k t => ⟨syracuseExpSum_le_iff_compOddCount (k := k) (t := t) hodd,
      syracuseExpSum_le_iff_stdOddCount (k := k) (t := t) hodd⟩,
    fun {_n _t} hodd ht => syrHitsHeight_iff_odd_compIter hodd ht,
    syr_stdOddCount_catch1_witness⟩,
    ⟨fun {_p} hp {_t} ht => geomRenMass_eq hp ht,
      fun {_p} hp t => geomStraddle_tendsto_limits hp t,
      geomStraddle_collatz_p2⟩,
    ⟨fun {_t} ht => oddResProb_syrHitsHeight ht,
      oddResProb_syrRenewalCount,
      fun t M {_a _r} ha hr1 hrM => oddResProb_syrAge_and_syrOvershoot t M ha hr1 hrM,
      fun t {_M} hM => oddResAvg_straddle_mean_and_var t hM⟩,
    fun {_c} hc0 hclt => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := collatz_inspection_paradox_oddIcc hc0 hclt
  exact ⟨probOddIcc_syrHitsHeight_tendsto hc0 hclt,
    fun {_ε} hε => probOddIcc_syrRenewalCount_lln_tendsto hc0 hclt hε,
    fun a {_r} hr => probOddIcc_syrAge_and_syrOvershoot_tendsto hc0 hclt a hr,
    h1, h2, h3, h4⟩

end MasterCapstone

end

