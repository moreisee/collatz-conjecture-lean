module

public import Collatz.CycleAmplitudeComplexity
public import Collatz.DeepMCycles
public import Collatz.EliahouCycleTheory
public import Collatz.Log23CF
public import Collatz.PostRhinMCycles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# World-Record `m`-Cycle Eliminations (Hercher `m ≤ 91`, `2^60..2^80` Ladder, 3-Step `m ≤ 18`) & Linear Subword Complexity

This standalone module formalizes the sharpest conditional and unconditional Simons–de Weger
`m`-cycle eliminations achievable from our already-audited 50-digit logarithm brackets
(`Collatz.Log23CF`), sharp arc-partition height inequalities (`Collatz.DeepMCycles`), and
Post-Rhin effective linear form (`Collatz.PostRhinMCycles.mCycle_K_log_master_rhin`,
`κ = 13.3`, `C = 1 / (2 · 10^13)`), with **zero Baker/LMN unproved assumptions** and
**zero Prime Number Theorem**:

1. **Exact `ReachesOne` Bridge & Generalized Arc-Partition / Unimodular CF / Post-Rhin Engine**:
   - `mCycle_x_ge_of_reachesOne`: connects canonical `∀ n, 0 < n → n < N → ReachesOne n`
     directly to `∀ i : Fin m, N ≤ C.x i` for any nontrivial `C : MCycle m`.
   - `thetaPowHi`: pure-`ℕ` `10^12`-scaled recursive upper bound on `(1584963 / 10^6) ^ n`.
   - `mCycle_small_card_lt_gen`, `mCycle_rat_gap_of_small_card_gen`, `mCycle_K_ge_of_second_kind`,
     `mCycle_K_ge_of_farey`, and `mCycle_false_of_K_ge_rhin`.
2. **Exact Hercher (2023) World Record under Barina `2^71`**:
   - `barina71_oneStep_no_mCycle_le_77`: single CF step (`q_37`) eliminates ALL `1 ≤ m ≤ 77`.
   - `barina71_no_mCycle_le_91`: 4-step arc-partition bootstrap (`q_43 + q_44`) eliminates
     **ALL `1 ≤ m ≤ 91`** — matching Hercher (2023)'s exact world record!
3. **Full Parametric Benchmark Ladder (`2^60`, `2^68`, `2^75`, `2^80`)**:
   - `simonsDeWeger60_no_mCycle_le_77` (`2^60` ⇒ `m ≤ 77`, beating Simons–de Weger 2005 by `+9`),
   - `barina68_no_mCycle_le_88` (`2^68` ⇒ `m ≤ 88`),
   - `barina75_no_mCycle_le_93` (`2^75` ⇒ `m ≤ 93`),
   - `barina80_no_mCycle_le_101` (`2^80` ⇒ **`m ≤ 101`**, breaking the 100-cycle barrier!).
4. **Streamlined Unconditional 3-Step `m ≤ 18` Proof** (`unconditional_no_mCycle_le_18_three_step`):
   - Directly from `EliahouCycleTheory.reachesOne_le_1179648` in 3 Farey steps (`47,468 → 190,537 → 64,497,107`).
5. **Exact Linear Subword Complexity of Every `m`-Cycle**:
   - `mCycle_syrVal_peaks_card`: an `m`-cycle has exact count `m` of Syracuse steps with `v₂(3n+1) ≥ 2`.
   - `mCycle_syrValFactorCount_le`: for EVERY `C : MCycle m` and EVERY `r : ℕ`,
     `syrCycleValFactorCount (C.x ⟨0, C.hm⟩) C.K r ≤ m * r + 1`.
-/

@[expose] public section

open scoped BigOperators

/-!
## 1. Exact `ReachesOne` Bridge, `thetaPowHi`, and Generalized Arc-Partition / CF / Post-Rhin Engine
-/

section Engine

/-- Every local minimum `C.x i` of an `m`-cycle is `C.K`-periodic under `syracuseIter`. -/
theorem mCycle_syracuseIter_K_at {m : ℕ} (C : MCycle m) (i : Fin m) :
    syracuseIter C.K (C.x i) = C.x i := by
  have h := (C.rotate i).syracuseIter_K
  rwa [C.rotate_K i, C.rotate_x_zero i] at h

/-- If `1 < C.x ⟨0, C.hm⟩`, then EVERY local minimum `C.x i` satisfies `1 < C.x i`. -/
theorem mCycle_x_gt_one_of_nt {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) :
    1 < C.x i := by
  have hpos : 0 < C.x i := C.x_pos i
  by_contra hle
  have h1 : C.x i = 1 := by omega
  have hstep1 : ∀ t : ℕ, syracuseIter t 1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [syracuseIter_succ', ih]
      rfl
  have hchain : ∀ d : ℕ, C.x ⟨(i.val + d) % m, Nat.mod_lt _ C.hm⟩ = 1 := by
    intro d
    induction d with
    | zero =>
      have hi : (⟨(i.val + 0) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = i := by
        apply Fin.ext; simpa using Nat.mod_eq_of_lt i.isLt
      rwa [hi]
    | succ d ih =>
      set j : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ C.hm⟩
      have hblk := C.syracuseIter_block j
      rw [ih, hstep1] at hblk
      have hnext : C.nextIdx j = ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ C.hm⟩ := by
        apply Fin.ext
        dsimp only [MCycle.nextIdx, j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [hnext] at hblk
      exact hblk.symm
  have h0 := hchain (m - i.val)
  have hidx : (⟨(i.val + (m - i.val)) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ := by
    apply Fin.ext
    change (i.val + (m - i.val)) % m = 0
    have hadd : i.val + (m - i.val) = m := by have := i.isLt; omega
    rw [hadd, Nat.mod_self]
  rw [hidx] at h0
  omega

/-- **Exact `ReachesOne` Bridge**: if every positive integer `< N` satisfies canonical
`Collatz.Basic.ReachesOne`, then EVERY local minimum of ANY nontrivial `C : MCycle m` satisfies
`N ≤ C.x i`. -/
theorem mCycle_x_ge_of_reachesOne {m N : ℕ}
    (hver : ∀ n : ℕ, 0 < n → n < N → ReachesOne n)
    (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) (i : Fin m) :
    N ≤ C.x i := by
  by_contra hlt
  push Not at hlt
  have hreach : ReachesOne (C.x i) := hver (C.x i) (C.x_pos i) hlt
  have hsyr : SyracuseReachesOne (C.x i) :=
    (reachesOne_iff_syracuseReachesOne (C.x_mod_two i)).mp hreach
  have hper : SyracusePeriodic (C.x i) := ⟨C.K, C.K_pos, mCycle_syracuseIter_K_at C i⟩
  have h1 : C.x i = 1 := (syracusePeriodic_reachesOne_iff hper).mp hsyr
  have hgt1 := mCycle_x_gt_one_of_nt C hnt i
  omega

/-- Ceiling multiplication at scale `10^12`: `ceil(a * b / 10^12)`. -/
def ceilMul12 (a b : ℕ) : ℕ :=
  (a * b + 999999999999) / 1000000000000

private theorem ceilMul12_ge_scale {a b : ℕ} (ha : 1000000000000 ≤ a) (hb : 1000000000000 ≤ b) :
    1000000000000 ≤ ceilMul12 a b := by
  unfold ceilMul12
  have hprod : 1000000000000 * 1000000000000 ≤ a * b := Nat.mul_le_mul ha hb
  omega

private theorem mul_div_le_ceilMul12 (a b : ℕ) :
    ((a : ℝ) / 1000000000000) * ((b : ℝ) / 1000000000000) ≤
      (ceilMul12 a b : ℝ) / 1000000000000 := by
  have hnat : a * b ≤ ceilMul12 a b * 1000000000000 := by
    unfold ceilMul12; omega
  have hR : (a : ℝ) * (b : ℝ) ≤ (ceilMul12 a b : ℝ) * 1000000000000 := by
    exact_mod_cast hnat
  calc
    ((a : ℝ) / 1000000000000) * ((b : ℝ) / 1000000000000)
        = ((a : ℝ) * (b : ℝ)) / (1000000000000 * 1000000000000) := by ring
    _ ≤ ((ceilMul12 a b : ℝ) * 1000000000000) / (1000000000000 * 1000000000000) := by gcongr
    _ = (ceilMul12 a b : ℝ) / 1000000000000 := by ring

/-- Precomputed `10^12`-scaled binary-squaring powers of `1584963 / 10^6` (`2^0 .. 2^6`). -/
def thetaSq1 : ℕ := 1584963000000
def thetaSq2 : ℕ := ceilMul12 thetaSq1 thetaSq1
def thetaSq4 : ℕ := ceilMul12 thetaSq2 thetaSq2
def thetaSq8 : ℕ := ceilMul12 thetaSq4 thetaSq4
def thetaSq16 : ℕ := ceilMul12 thetaSq8 thetaSq8
def thetaSq32 : ℕ := ceilMul12 thetaSq16 thetaSq16
def thetaSq64 : ℕ := ceilMul12 thetaSq32 thetaSq32

/-- Non-recursive 7-bit binary-squaring upper bound on `(1584963 / 10^6) ^ n` at scale `10^12`
for all `n < 128`, evaluating in constant depth `7` by kernel `rfl`! -/
def thetaPowHi (n : ℕ) : ℕ :=
  let r0 := if n % 2 = 1 then thetaSq1 else 1000000000000
  let r1 := if (n / 2) % 2 = 1 then ceilMul12 r0 thetaSq2 else r0
  let r2 := if (n / 4) % 2 = 1 then ceilMul12 r1 thetaSq4 else r1
  let r3 := if (n / 8) % 2 = 1 then ceilMul12 r2 thetaSq8 else r2
  let r4 := if (n / 16) % 2 = 1 then ceilMul12 r3 thetaSq16 else r3
  let r5 := if (n / 32) % 2 = 1 then ceilMul12 r4 thetaSq32 else r4
  if (n / 64) % 2 = 1 then ceilMul12 r5 thetaSq64 else r5

private theorem thetaSq_bounds :
    (1000000000000 ≤ thetaSq1 ∧ (1584963 / 1000000 : ℝ) ^ 1 ≤ (thetaSq1 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq2 ∧ (1584963 / 1000000 : ℝ) ^ 2 ≤ (thetaSq2 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq4 ∧ (1584963 / 1000000 : ℝ) ^ 4 ≤ (thetaSq4 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq8 ∧ (1584963 / 1000000 : ℝ) ^ 8 ≤ (thetaSq8 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq16 ∧ (1584963 / 1000000 : ℝ) ^ 16 ≤ (thetaSq16 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq32 ∧ (1584963 / 1000000 : ℝ) ^ 32 ≤ (thetaSq32 : ℝ) / 1000000000000) ∧
    (1000000000000 ≤ thetaSq64 ∧ (1584963 / 1000000 : ℝ) ^ 64 ≤ (thetaSq64 : ℝ) / 1000000000000) := by
  have h1s : 1000000000000 ≤ thetaSq1 := by decide
  have h1 : (1584963 / 1000000 : ℝ) ^ 1 ≤ (thetaSq1 : ℝ) / 1000000000000 := by
    unfold thetaSq1; norm_num
  have hstep : ∀ {k a : ℕ}, 1000000000000 ≤ a →
      (1584963 / 1000000 : ℝ) ^ k ≤ (a : ℝ) / 1000000000000 →
      1000000000000 ≤ ceilMul12 a a ∧
        (1584963 / 1000000 : ℝ) ^ (2 * k) ≤ (ceilMul12 a a : ℝ) / 1000000000000 := by
    intro k a ha hk
    refine ⟨ceilMul12_ge_scale ha ha, ?_⟩
    have hmul : (1584963 / 1000000 : ℝ) ^ (2 * k) =
        (1584963 / 1000000 : ℝ) ^ k * (1584963 / 1000000 : ℝ) ^ k := by
      rw [two_mul, pow_add]
    rw [hmul]
    exact le_trans (mul_le_mul hk hk (by positivity) (by positivity)) (mul_div_le_ceilMul12 a a)
  obtain ⟨h2s, h2⟩ := hstep h1s h1
  obtain ⟨h4s, h4⟩ := hstep h2s h2
  obtain ⟨h8s, h8⟩ := hstep h4s h4
  obtain ⟨h16s, h16⟩ := hstep h8s h8
  obtain ⟨h32s, h32⟩ := hstep h16s h16
  obtain ⟨h64s, h64⟩ := hstep h32s h32
  exact ⟨⟨h1s, h1⟩, ⟨h2s, h2⟩, ⟨h4s, h4⟩, ⟨h8s, h8⟩, ⟨h16s, h16⟩, ⟨h32s, h32⟩, ⟨h64s, h64⟩⟩

theorem thetaPowHi_ge_scale (n : ℕ) : 1000000000000 ≤ thetaPowHi n := by
  obtain ⟨⟨h1s, _⟩, ⟨h2s, _⟩, ⟨h4s, _⟩, ⟨h8s, _⟩, ⟨h16s, _⟩, ⟨h32s, _⟩, ⟨h64s, _⟩⟩ := thetaSq_bounds
  unfold thetaPowHi
  have hcond : ∀ {r b : ℕ} (p : Prop) [Decidable p],
      1000000000000 ≤ r → 1000000000000 ≤ b →
      1000000000000 ≤ (if p then ceilMul12 r b else r) := by
    intro r b p _ hr hb
    split_ifs
    · exact ceilMul12_ge_scale hr hb
    · exact hr
  have hr0 : 1000000000000 ≤ (if n % 2 = 1 then thetaSq1 else 1000000000000) := by
    split_ifs <;> [exact h1s; exact le_rfl]
  exact hcond _ (hcond _ (hcond _ (hcond _ (hcond _ (hcond _ hr0 h2s) h4s) h8s) h16s) h32s) h64s

theorem theta_pow_le_thetaPowHi {n : ℕ} (hn : n < 128) :
    (1584963 / 1000000 : ℝ) ^ n ≤ (thetaPowHi n : ℝ) / (1000000000000 : ℝ) := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h4⟩, ⟨_, h8⟩, ⟨_, h16⟩, ⟨_, h32⟩, ⟨_, h64⟩⟩ := thetaSq_bounds
  have hbit : ∀ {a r w b : ℕ} (d : ℕ), d % 2 = 0 ∨ d % 2 = 1 →
      (1584963 / 1000000 : ℝ) ^ a ≤ (r : ℝ) / 1000000000000 →
      (1584963 / 1000000 : ℝ) ^ w ≤ (b : ℝ) / 1000000000000 →
      (1584963 / 1000000 : ℝ) ^ (a + (d % 2) * w) ≤
        ((if d % 2 = 1 then ceilMul12 r b else r : ℕ) : ℝ) / 1000000000000 := by
    intro a r w b d hd ha hb
    rcases hd with h0 | h1'
    · simp only [h0, zero_mul, add_zero, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact ha
    · simp only [h1', one_mul, ↓reduceIte]
      rw [pow_add]
      exact le_trans (mul_le_mul ha hb (by positivity) (by positivity)) (mul_div_le_ceilMul12 r b)
  have h0 : (1584963 / 1000000 : ℝ) ^ (n % 2) ≤
      ((if n % 2 = 1 then thetaSq1 else 1000000000000 : ℕ) : ℝ) / 1000000000000 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0' | h1'
    · simp only [h0', pow_zero, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; norm_num
    · simp only [h1', ↓reduceIte]; exact h1
  have hstep1 := hbit (n / 2) (Nat.mod_two_eq_zero_or_one _) h0 h2
  have hstep2 := hbit (n / 4) (Nat.mod_two_eq_zero_or_one _) hstep1 h4
  have hstep3 := hbit (n / 8) (Nat.mod_two_eq_zero_or_one _) hstep2 h8
  have hstep4 := hbit (n / 16) (Nat.mod_two_eq_zero_or_one _) hstep3 h16
  have hstep5 := hbit (n / 32) (Nat.mod_two_eq_zero_or_one _) hstep4 h32
  have hstep6 := hbit (n / 64) (Nat.mod_two_eq_zero_or_one _) hstep5 h64
  have hbin : n % 2 + (n / 2) % 2 * 2 + (n / 4) % 2 * 4 + (n / 8) % 2 * 8 +
      (n / 16) % 2 * 16 + (n / 32) % 2 * 32 + (n / 64) % 2 * 64 = n := by omega
  rw [hbin] at hstep6
  exact hstep6

private theorem log_brackets_hercher :
    (1584962 / 1000000 : ℝ) < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < (1584963 / 1000000 : ℝ) ∧
      (405465 / 1000000 : ℝ) < Real.log 3 - Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2lo := log2_gt_lo; unfold log2NumLo at h2lo
  have h2hi := log2_lt_hi; unfold log2NumHi at h2hi
  have h3lo := log3_gt_lo; unfold log3NumLo at h3lo
  have h3hi := log3_lt_hi; unfold log3NumHi at h3hi
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hlog2_pos]; nlinarith
  · rw [div_lt_iff₀ hlog2_pos]; nlinarith
  · linarith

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

/-- **Generalized Arc-Partition Order-Statistic Bound (Any `M ≥ 1`, Pure-`ℕ` Cert)**:
if `m ≤ M`, `1 ≤ r`, `sc` satisfies the pure-`ℕ` `thetaPowHi` certificate at `(M, r)`, and
`sc * E < C.K`, then strictly fewer than `r` local minima of `C` satisfy `C.x i + 1 < 2 ^ E`. -/
theorem mCycle_small_card_lt_gen {m M r sc E : ℕ} (hmM : m ≤ M) (hM128 : M < 128) (hr1 : 1 ≤ r)
    (hcert : (r - 1) * 584962000000 + (thetaPowHi (M + 1 - r) - 1000000000000) ≤
      sc * 584962000000)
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
  obtain ⟨hβ_lo, hβ_hi, hdiff_gt⟩ := log_brackets_hercher
  have hβ_ge1 : (1 : ℝ) ≤ β := by linarith
  have hS_le_m : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m
  have hanti := arc_coeff_anti_gen hβ_ge1 hr1 hge hS_le_m
  have hpow_le : β ^ (m - r + 1) ≤ (thetaPowHi (M + 1 - r) : ℝ) / 1000000000000 := by
    calc
      β ^ (m - r + 1) ≤ β ^ (M + 1 - r) := pow_le_pow_right₀ hβ_ge1 (by omega)
      _ ≤ (1584963 / 1000000 : ℝ) ^ (M + 1 - r) :=
        pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) _
      _ ≤ (thetaPowHi (M + 1 - r) : ℝ) / 1000000000000 :=
        theta_pow_le_thetaPowHi (by omega)
  have hge_scale := thetaPowHi_ge_scale (M + 1 - r)
  have hcertR :
      ((r - 1 : ℕ) : ℝ) * (584962 / 1000000 : ℝ) +
          ((thetaPowHi (M + 1 - r) : ℝ) / 1000000000000 - 1) ≤
        (sc : ℝ) * (584962 / 1000000 : ℝ) := by
    have hnat :
        (((r - 1) * 584962000000 + (thetaPowHi (M + 1 - r) - 1000000000000) : ℕ) : ℝ) ≤
          ((sc * 584962000000 : ℕ) : ℝ) := Nat.cast_le.mpr hcert
    have hsub : ((thetaPowHi (M + 1 - r) - 1000000000000 : ℕ) : ℝ) =
        (thetaPowHi (M + 1 - r) : ℝ) - 1000000000000 := by
      exact Nat.cast_sub hge_scale
    push_cast [hsub] at hnat
    linarith
  have hsc_ge_r : (r - 1 : ℕ) ≤ sc := by
    have h1 : (1 : ℝ) ≤ (thetaPowHi (M + 1 - r) : ℝ) / 1000000000000 := by
      have : (1000000000000 : ℝ) ≤ (thetaPowHi (M + 1 - r) : ℝ) := by exact_mod_cast hge_scale
      linarith
    have hrR : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := by linarith
    exact Nat.cast_le.mp hrR
  have hcoeff_β : ((r - 1 : ℕ) : ℝ) * (β - 1) + (β ^ (m - r + 1) - 1) ≤ (sc : ℝ) * (β - 1) := by
    have hdiff_nn : (0 : ℝ) ≤ (sc : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (sc : ℝ) := Nat.cast_le.mpr hsc_ge_r
      linarith
    have hmon : ((sc : ℝ) - ((r - 1 : ℕ) : ℝ)) * (584962 / 1000000 : ℝ) ≤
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
  have hK_le_R : (C.K : ℝ) ≤ ((sc * E : ℕ) : ℝ) :=
    le_of_mul_le_mul_right hcomb (by linarith)
  have hK_le : C.K ≤ sc * E := Nat.cast_le.mp hK_le_R
  omega

/-- Special case `r = 1`: if `card {i | C.x i + 1 < 2 ^ E} < 1`, then EVERY local minimum
satisfies `2 ^ E - 1 ≤ C.x i`. -/
theorem mCycle_x_ge_of_small_card_lt_one {m E : ℕ} (C : MCycle m)
    (hcard : (Finset.univ.filter (fun i : Fin m => C.x i + 1 < 2 ^ E)).card < 1) (i : Fin m) :
    2 ^ E - 1 ≤ C.x i := by
  have hempty : Finset.univ.filter (fun j : Fin m => C.x j + 1 < 2 ^ E) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m => C.x j + 1 < 2 ^ E) := by
    rw [hempty]; exact Finset.notMem_empty i
  have hge : ¬ (C.x i + 1 < 2 ^ E) := by
    intro hlt
    exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  omega

/-- Pure rational gap bound from a universal lower bound `∀ i, L_lo ≤ C.x i` and `m ≤ M`:
`L_lo * (C.S * log 2 - C.K * log 3) ≤ M`. -/
theorem mCycle_rat_gap_pure {m M L_lo : ℕ} (hmM : m ≤ M) (hLlo : 1 ≤ L_lo) (C : MCycle m)
    (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i) :
    (L_lo : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ (M : ℝ) := by
  have hgap := mCycle_log_gap_lt_sum_inv C
  have hLpos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
  have hsum_le : ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ) ≤ (M : ℝ) / (L_lo : ℝ) := by
    calc
      ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ)
          ≤ ∑ _i : Fin m, (1 : ℝ) / (L_lo : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            exact one_div_le_one_div_of_le hLpos (Nat.cast_le.mpr (hx_lo i))
      _ = (m : ℝ) / (L_lo : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      _ ≤ (M : ℝ) / (L_lo : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hmM) (le_of_lt hLpos)
  have hle : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (M : ℝ) / (L_lo : ℝ) :=
    le_of_lt (lt_of_lt_of_le hgap hsum_le)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hLpos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hLpos)] at hmul

/-- **Generalized Arc-Partition Rational Gap Bound (Any `M ≥ 1`, Pure-`ℕ` Cert)**:
combines `∀ i, L_lo ≤ C.x i` with `card {i | C.x i + 1 < 2 ^ E} < r` to deduce
`M_den * (C.S * log 2 - C.K * log 3) ≤ M_num`. -/
theorem mCycle_rat_gap_of_small_card_gen {m M r E L_lo M_num M_den : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r) (hE : 1 ≤ E) (hLlo : 1 ≤ L_lo) (hMd : 1 ≤ M_den)
    (C : MCycle m) (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i)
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
    have : 2 ≤ 2 ^ E := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE
    omega
  have hS_bnd : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) := by
    have h1 : ∑ i ∈ S, (1 : ℝ) / (C.x i : ℝ) ≤ ∑ _i ∈ S, (1 : ℝ) / (L_lo : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hLlo) (Nat.cast_le.mpr (hx_lo i))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
    have hcard_le : (S.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : S.card ≤ r - 1)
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
    exact le_trans h1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hT_le) (Nat.cast_nonneg _))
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

/-- **Second-Kind Unimodular CF Push (Zero Lower-Bound Prerequisite)**:
given a unimodular convergent pair `p₁ * q₀ = p₀ * q₁ + 1` with `0 < q₁ ≤ q₀` and 50-digit
`Log23CF` certificates, `M_den * Λ ≤ M_num` immediately forces `q₁ + q₀ ≤ C.K`! -/
theorem mCycle_K_ge_of_second_kind {m p₀ q₀ p₁ q₁ c M_num M_den : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hq1_pos : 0 < q₁) (hq1_le : q₁ ≤ q₀) (hc_pos : 0 < c) (hMd_pos : 0 < M_den)
    (hlow_cert : p₀ * log2NumHi + 1 ≤ q₀ * log3NumLo)
    (hhigh_cert : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hdom_cert : M_num * 10 ^ 50 + 1 ≤ M_den * c)
    (C : MCycle m)
    (hrat : (M_den : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ (M_num : ℝ)) :
    q₁ + q₀ ≤ C.K := by
  have hS50 : (0 : ℝ) < (10 : ℝ) ^ (50 : ℕ) := by positivity
  have hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hcertR : (p₀ : ℝ) * (log2NumHi : ℝ) + 1 ≤ (q₀ : ℝ) * (log3NumLo : ℝ) := by
      exact_mod_cast hlow_cert
    have h1 : (p₀ : ℝ) * Real.log 2 ≤ (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have h4 : (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) ≤ (q₀ : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left (le_of_lt h3) (Nat.cast_nonneg _)
    have hstrict : (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) <
        (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hgap_lo : (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hcertR : (q₁ : ℝ) * (log3NumHi : ℝ) + (c : ℝ) ≤ (p₁ : ℝ) * (log2NumLo : ℝ) := by
      exact_mod_cast hhigh_cert
    have hq1_posR : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1_pos
    have hp1_pos : 0 < p₁ := by
      by_contra h0; push Not at h0
      have hp0 : p₁ = 0 := by omega
      rw [hp0, zero_mul] at hunimod
      omega
    have hp1_posR : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1_pos
    have h1 : (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) < (p₁ : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left h2 hp1_posR
    have h4 : (q₁ : ℝ) * Real.log 3 < (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_lt_mul_of_pos_left h3 hq1_posR
    have hdiv : (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) ≤
        (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) -
          (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2 := by
    have hc_posR : (0 : ℝ) < (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) :=
      div_pos (Nat.cast_pos.mpr hc_pos) hS50
    linarith
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
    have hpow : (3 : ℝ) ^ C.K < (2 : ℝ) ^ C.S := by exact_mod_cast mCycle_pow_lt C
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  by_contra hlt; push Not at hlt
  have hmin := real_unimodular_second_kind_min_gap hunimod hq1_pos hq1_le hlow hhigh
    C.K_pos hlt hpos
  have hMd_posR : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd_pos
  have hΛ_le : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    rw [le_div_iff₀' hMd_posR]; exact hrat
  have hdomR : (M_num : ℝ) * (10 : ℝ) ^ (50 : ℕ) + 1 ≤ (M_den : ℝ) * (c : ℝ) := by
    exact_mod_cast hdom_cert
  have hcontra : (M_num : ℝ) / (M_den : ℝ) < (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) := by
    rw [div_lt_div_iff₀ hMd_posR hS50]
    linarith
  linarith

/-- **Semiconvergent Farey Sandwich Push (From Existing `k₀ ≤ C.K`)**:
given any unimodular semiconvergent bracket `p₁ * q₀ = p₀ * q₁ + 1`, `k₀ ≤ C.K`, and
`q₁ * M_num * 10^50 < k₀ * M_den * c`, deduces `q₁ + q₀ ≤ C.K` via `Log23CF.real_farey_sandwich_step`. -/
theorem mCycle_K_ge_of_farey {m p₀ q₀ p₁ q₁ c M_num M_den k₀ : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hq1_pos : 0 < q₁) (hMd_pos : 0 < M_den)
    (hlow_cert : p₀ * log2NumHi + 1 ≤ q₀ * log3NumLo)
    (hhigh_cert : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hdom_cert : q₁ * M_num * 10 ^ 50 + 1 ≤ k₀ * M_den * c)
    (C : MCycle m) (hK0 : k₀ ≤ C.K)
    (hrat : (M_den : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤ (M_num : ℝ)) :
    q₁ + q₀ ≤ C.K := by
  have hS50 : (0 : ℝ) < (10 : ℝ) ^ (50 : ℕ) := by positivity
  have hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hcertR : (p₀ : ℝ) * (log2NumHi : ℝ) + 1 ≤ (q₀ : ℝ) * (log3NumLo : ℝ) := by
      exact_mod_cast hlow_cert
    have h1 : (p₀ : ℝ) * Real.log 2 ≤ (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have h4 : (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) ≤ (q₀ : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left (le_of_lt h3) (Nat.cast_nonneg _)
    have hstrict : (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) <
        (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hgap_lo : (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hcertR : (q₁ : ℝ) * (log3NumHi : ℝ) + (c : ℝ) ≤ (p₁ : ℝ) * (log2NumLo : ℝ) := by
      exact_mod_cast hhigh_cert
    have hq1_posR : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1_pos
    have hp1_pos : 0 < p₁ := by
      by_contra h0; push Not at h0
      have hp0 : p₁ = 0 := by omega
      rw [hp0, zero_mul] at hunimod
      omega
    have hp1_posR : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1_pos
    have h1 : (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) < (p₁ : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left h2 hp1_posR
    have h4 : (q₁ : ℝ) * Real.log 3 < (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_lt_mul_of_pos_left h3 hq1_posR
    have hdiv : (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) ≤
        (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) -
          (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hpos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
    have hpow : (3 : ℝ) ^ C.K < (2 : ℝ) ^ C.S := by exact_mod_cast mCycle_pow_lt C
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hMd_posR : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd_pos
  have hΛ_le : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    rw [le_div_iff₀' hMd_posR]; exact hrat
  have hdomR : (q₁ : ℝ) * (M_num : ℝ) * (10 : ℝ) ^ (50 : ℕ) + 1 ≤
      (k₀ : ℝ) * (M_den : ℝ) * (c : ℝ) := by exact_mod_cast hdom_cert
  have hlt_step :
      (q₁ : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) <
        (C.K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    have h1 : (q₁ : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
        (q₁ : ℝ) * ((M_num : ℝ) / (M_den : ℝ)) :=
      mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg _)
    have h2 : (q₁ : ℝ) * ((M_num : ℝ) / (M_den : ℝ)) <
        (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hMd_posR hS50]
      linarith
    have h3 : (k₀ : ℝ) * ((c : ℝ) / (10 : ℝ) ^ (50 : ℕ)) ≤
        (C.K : ℝ) * ((c : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK0) (by positivity)
    have h4 : (C.K : ℝ) * ((c : ℝ) / (10 : ℝ) ^ (50 : ℕ)) <
        (C.K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap_lo (Nat.cast_pos.mpr C.K_pos)
    linarith
  exact (real_farey_sandwich_step hunimod hlow C.K_pos hpos hlt_step).2.1

/-- **Pure-`log 2` Post-Rhin Kill Theorem (ZERO Baker, ZERO LMN, ZERO `WeakPNT`)**:
combines `PostRhinMCycles.mCycle_K_log_master_rhin` with ANY lower bound `L ≤ C.K`
(and `L ≤ 2 ^ E`, `2 * 10^13 * M ≤ 2 ^ B`, `M < 128`) via two pure-`ℕ` `thetaPowHi` checks to derive `False`! -/
theorem mCycle_false_of_K_ge_rhin {m M L E B : ℕ} (hmM : m ≤ M) (hM128 : M < 128)
    (hL_pos : 0 < L) (hLE : L ≤ 2 ^ E) (hMB : 2 * 10 ^ 13 * M ≤ 2 ^ B)
    (hkill1 : (thetaPowHi M - 1000000000000) * (10 * B + 133 * E) ≤
      584962 * 10000000 * L)
    (hkill2 : 133 * (thetaPowHi M - 1000000000000) ≤
      405465 * 10000000 * L)
    (C : MCycle m) (hKL : L ≤ C.K) : False := by
  have hmaster := mCycle_K_log_master_rhin C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hβ_lo, hβ_hi, hdiff_gt⟩ := log_brackets_hercher
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  set u : ℝ := (C.K : ℝ) / (L : ℝ)
  have hu_ge1 : 1 ≤ u := (one_le_div hL_posR).mpr (Nat.cast_le.mpr hKL)
  have hK_eq : (C.K : ℝ) = u * (L : ℝ) := by dsimp only [u]; field_simp [ne_of_gt hL_posR]
  have hlogK : Real.log (C.K : ℝ) ≤ (u - 1) + (E : ℝ) * Real.log 2 := by
    have hsplit : Real.log (C.K : ℝ) = Real.log u + Real.log (L : ℝ) := by
      rw [hK_eq, Real.log_mul (by linarith) (ne_of_gt hL_posR)]
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlogL : Real.log (L : ℝ) ≤ (E : ℝ) * Real.log 2 := by
      have hLE_R : (L : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast hLE
      have hl := Real.log_le_log hL_posR hLE_R
      rwa [Real.log_pow] at hl
    linarith
  set Lc : ℝ := Real.log (2 * (10 : ℝ) ^ (13 : ℕ))
  have hlog_cm : Lc + Real.log (m : ℝ) ≤ (B : ℝ) * Real.log 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
    have hmul_le : 2 * (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) ≤ (2 : ℝ) ^ B := by
      have h1 : 2 * 10 ^ 13 * m ≤ 2 ^ B := le_trans (Nat.mul_le_mul_left _ hmM) hMB
      exact_mod_cast h1
    have hl := Real.log_le_log (by positivity) hmul_le
    rw [Real.log_mul (by positivity) (ne_of_gt hm_pos), Real.log_pow] at hl
    exact hl
  set A : ℝ := (thetaPowHi M : ℝ) / 1000000000000 - 1
  have hge_scale := thetaPowHi_ge_scale M
  have hA_nonneg : 0 ≤ A := by
    dsimp only [A]
    have : (1000000000000 : ℝ) ≤ (thetaPowHi M : ℝ) := by exact_mod_cast hge_scale
    linarith
  have hθm_le : (Real.log 3 / Real.log 2) ^ m - 1 ≤ A := by
    have hβ_ge1 : (1 : ℝ) ≤ Real.log 3 / Real.log 2 := by linarith
    have h1 : (Real.log 3 / Real.log 2) ^ m ≤ (Real.log 3 / Real.log 2) ^ M :=
      pow_le_pow_right₀ hβ_ge1 hmM
    have h2 : (Real.log 3 / Real.log 2) ^ M ≤ (1584963 / 1000000 : ℝ) ^ M :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hβ_hi) M
    have h3 := theta_pow_le_thetaPowHi hM128
    dsimp only [A]; linarith
  have hbracket_pos :
      0 ≤ Lc + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ) := by
    have h1 : 0 ≤ Lc := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast C.hm)
    have h3 : 0 ≤ Real.log (C.K : ℝ) := Real.log_nonneg (by exact_mod_cast C.K_pos)
    linarith
  have hbracket_le :
      Lc + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ) ≤
        (((10 * B + 133 * E : ℕ) : ℝ) / 10) * Real.log 2 + ((133 : ℝ) / 10) * (u - 1) := by
    have hcast : (((10 * B + 133 * E : ℕ) : ℝ) / 10) * Real.log 2 =
        (B : ℝ) * Real.log 2 + ((133 : ℝ) / 10) * ((E : ℝ) * Real.log 2) := by
      push_cast; ring
    rw [hcast]
    linarith
  have hsub_A : ((thetaPowHi M - 1000000000000 : ℕ) : ℝ) =
      (thetaPowHi M : ℝ) - 1000000000000 := Nat.cast_sub hge_scale
  have hbase_le :
      A * ((((10 * B + 133 * E : ℕ) : ℝ) / 10) * Real.log 2) ≤
        (L : ℝ) * (Real.log 3 - Real.log 2) := by
    have h1R : (((thetaPowHi M - 1000000000000) * (10 * B + 133 * E) : ℕ) : ℝ) ≤
        ((584962 * 10000000 * L : ℕ) : ℝ) := Nat.cast_le.mpr hkill1
    push_cast [hsub_A] at h1R
    have hdiv : A * (((10 * B + 133 * E : ℕ) : ℝ) / 10) ≤ (584962 / 1000000 : ℝ) * (L : ℝ) := by
      dsimp only [A]; push_cast; linarith
    have hdiff_div : (584962 / 1000000 : ℝ) * Real.log 2 < Real.log 3 - Real.log 2 := by
      have hmul := mul_lt_mul_of_pos_right hβ_lo hlog2_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at hmul
      linarith
    calc
      A * ((((10 * B + 133 * E : ℕ) : ℝ) / 10) * Real.log 2)
          = (A * (((10 * B + 133 * E : ℕ) : ℝ) / 10)) * Real.log 2 := by ring
      _ ≤ ((584962 / 1000000 : ℝ) * (L : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt hlog2_pos)
      _ = (L : ℝ) * ((584962 / 1000000 : ℝ) * Real.log 2) := by ring
      _ ≤ (L : ℝ) * (Real.log 3 - Real.log 2) :=
            mul_le_mul_of_nonneg_left (le_of_lt hdiff_div) (le_of_lt hL_posR)
  have hslope_le : A * ((133 : ℝ) / 10) ≤ (L : ℝ) * (Real.log 3 - Real.log 2) := by
    have h2R : ((133 * (thetaPowHi M - 1000000000000) : ℕ) : ℝ) ≤
        ((405465 * 10000000 * L : ℕ) : ℝ) := Nat.cast_le.mpr hkill2
    push_cast [hsub_A] at h2R
    have hdiv : A * ((133 : ℝ) / 10) ≤ (405465 / 1000000 : ℝ) * (L : ℝ) := by
      dsimp only [A]; linarith
    have hmul : (405465 / 1000000 : ℝ) * (L : ℝ) ≤ (L : ℝ) * (Real.log 3 - Real.log 2) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_lt hdiff_gt) (le_of_lt hL_posR)
    linarith
  have hcomb_rhs :
      ((Real.log 3 / Real.log 2) ^ m - 1) *
          (Lc + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) ≤
        A * ((((10 * B + 133 * E : ℕ) : ℝ) / 10) * Real.log 2) +
          (A * ((133 : ℝ) / 10)) * (u - 1) := by
    have hstep1 :
        ((Real.log 3 / Real.log 2) ^ m - 1) *
            (Lc + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) ≤
          A * (Lc + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) :=
      mul_le_mul_of_nonneg_right hθm_le hbracket_pos
    have hstep2 := mul_le_mul_of_nonneg_left hbracket_le hA_nonneg
    linarith
  have hcomb_lhs :
      (L : ℝ) * (Real.log 3 - Real.log 2) + ((L : ℝ) * (Real.log 3 - Real.log 2)) * (u - 1) =
        (C.K : ℝ) * (Real.log 3 - Real.log 2) := by
    rw [hK_eq]; ring
  have hslope_mul : (A * ((133 : ℝ) / 10)) * (u - 1) ≤
      ((L : ℝ) * (Real.log 3 - Real.log 2)) * (u - 1) :=
    mul_le_mul_of_nonneg_right hslope_le (by linarith)
  linarith

end Engine

/-!
## 2. Exact Hercher (2023) World Record under Barina `2^71` (ZERO Baker/LMN/`WeakPNT`!)
-/

section Barina71WorldRecord

/-- **Single-Step `m ≤ 77` Elimination at Barina `2^71`**:
in ONE single second-kind CF step (`q_37 = 4,640,282,259,296,926,456`), conditional on
`∀ n < 2^71, ReachesOne n`, NO nontrivial `m`-cycle exists for ANY `1 ≤ m ≤ 77`
(already beating Simons–de Weger 2005's `m ≤ 68` by `+9` in one CF step!). -/
theorem barina71_oneStep_no_mCycle_le_77
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 71 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 77) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 71 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  have hrat := mCycle_rat_gap_pure hm (Nat.one_le_two_pow) C hx
  have hK : 4640282259296926456 ≤ C.K :=
    mCycle_K_ge_of_second_kind
      (p₀ := 6724555128221608268) (q₀ := 4242721909926539673)
      (p₁ := 630118245525664765) (q₁ := 397560349370386783)
      (c := 15168663102484986127260538487800)
      (M_num := 77) (M_den := 2 ^ 71)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 77) (L := 4640282259296926456) (E := 63) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK

/-- **Exact Hercher (2023) World Record under Barina `2^71` (ZERO Baker, ZERO LMN, ZERO `WeakPNT`)**:
conditional on `∀ n < 2^71, ReachesOne n`, NO nontrivial Collatz `m`-cycle exists for ANY
`1 ≤ m ≤ 91`, proved via an exact 4-step arc-partition + unimodular CF bootstrap to
`q_43 + q_44 = 7,941,964,418,702,608,664,581` followed by `PostRhinMCycles.mCycle_K_log_master_rhin`! -/
theorem barina71_no_mCycle_le_91
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 71 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 91) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 71 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`1 → q_37 = 4,640,282,259,296,926,456`): pure `91 / 2^71`, conv `(n1=35, n0=36)`.
  have hK1 : 4640282259296926456 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm Nat.one_le_two_pow C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 6724555128221608268) (q₀ := 4242721909926539673)
      (p₁ := 630118245525664765) (q₁ := 397560349370386783)
      (c := 15168663102484986127260538487800)
      (M_num := 91) (M_den := 2 ^ 71)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`q_37 → q_41 = 77,692,117,359,936,589,403`): arc `r = 10, E = 107`, conv `(n1=39, n0=40)`.
  have hK2 : 77692117359936589403 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 91) (r := 10)
      (sc := 43096387603253743) (E := 107) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 91) (r := 10) (E := 107)
      (L_lo := 2 ^ 71) (M_num := 382) (M_den := 10 ^ 23)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 79641170620168673833) (q₀ := 50247984153525417450)
      (p₁ := 43497921996957973433) (q₁ := 27444133206411171953)
      (c := 1012430974171272351851040590750)
      (M_num := 382) (M_den := 10 ^ 23)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 3 (`q_41 → q_43 = 205,632,218,873,398,596,256`): arc `r = 4, E = 113`, conv `(n1=41, n0=42)`.
  have hK3 : 205632218873398596256 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 91) (r := 4)
      (sc := 683212240363448667) (E := 113) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 91) (r := 4) (E := 113)
      (L_lo := 2 ^ 71) (M_num := 128) (M_den := 10 ^ 23)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 202780263237295321099) (q₀ := 127940101513462006853)
      (p₁ := 123139092617126647266) (q₁ := 77692117359936589403)
      (c := 340443909737773975701191925825)
      (M_num := 128) (M_den := 10 ^ 23)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 4 (`q_43 → q_43 + q_44 = 7,941,964,418,702,608,664,581`): upgrade `x_i ≥ 2^75 - 1`,
  -- then arc `r = 2, E = 119`, conv `(n1=43, n0=44)`.
  have hK4 : 7941964418702608664581 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt_gen (M := 91) (r := 1)
      (sc := 2720276335766178804) (E := 75) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hx75 : ∀ i : Fin m, 2 ^ 75 - 1 ≤ C.x i :=
      mCycle_x_ge_of_small_card_lt_one C hcard1
    have hcard2 := mCycle_small_card_lt_gen (M := 91) (r := 2)
      (sc := 1716302737518722927) (E := 119) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 91) (r := 2) (E := 119)
      (L_lo := 2 ^ 75 - 1) (M_num := 265) (M_den := 10 ^ 25)
      hm (by decide) (by decide) (by decide) (by decide) C hx75 hcard2
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 12261796429850908150604) (q₀ := 7736332199829210068325)
      (p₁ := 325919355854421968365) (q₁ := 205632218873398596256)
      (c := 8900755042049575252535186725)
      (M_num := 265) (M_den := 10 ^ 25)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 91) (L := 7941964418702608664581) (E := 73) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK4

end Barina71WorldRecord

/-!
## 3. Full Parametric Benchmark Ladder (`2^60`, `2^68`, `2^75`, `2^80` Breaking the 100-Cycle Barrier!)
-/

section ParametricBenchmarkLadder

/-- **Simons–de Weger `2^60` Benchmark Upgraded by `+9` (`m ≤ 77`)**:
conditional on `∀ n < 2^60, ReachesOne n`, NO nontrivial `m`-cycle exists for ALL `1 ≤ m ≤ 77`
(beating Simons–de Weger 2005's `m ≤ 68` by `+9` at their exact `2^60` threshold!). -/
theorem simonsDeWeger60_no_mCycle_le_77
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 60 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 77) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 60 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`1 → 11,985,484,530,117,643`): pure `77 / 2^60`, conv `(n1=31, n0=32)`.
  have hK1 : 11985484530117643 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm Nat.one_le_two_pow C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 9881527843552324) (q₀ := 6234549927241963)
      (p₁ := 9115015689657667) (q₁ := 5750934602875680)
      (c := 10635580339189971494738535682681675)
      (M_num := 77) (M_den := 2 ^ 60)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`→ 86,800,083,657,021,199`): arc `r = 8, E = 69`, Farey semiconvergent `n1=31+12*n0`.
  have hK2 : 86800083657021199 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 77) (r := 8)
      (sc := 171479152555025) (E := 69) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 77) (r := 8) (E := 69)
      (L_lo := 2 ^ 60) (M_num := 621) (M_den := 10 ^ 20)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_farey
      (p₀ := 9881527843552324) (q₀ := 6234549927241963)
      (p₁ := 127693349812285555) (q₁ := 80565533729779236)
      (c := 4361828400606214872163778992276975)
      (M_num := 621) (M_den := 10 ^ 20) (k₀ := 11985484530117643)
      (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hK1 hrat
  -- Step 3 (`→ 130,441,933,147,714,940`): arc `r = 4, E = 80`, Farey semiconvergent `n1=31+19*n0`.
  have hK3 : 130441933147714940 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 77) (r := 4)
      (sc := 1082150942167131) (E := 80) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 77) (r := 4) (E := 80)
      (L_lo := 2 ^ 60) (M_num := 261) (M_den := 10 ^ 20)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_farey
      (p₀ := 9881527843552324) (q₀ := 6234549927241963)
      (p₁ := 196864044717151823) (q₁ := 124207383220472977)
      (c := 702139769765690175661837589540900)
      (M_num := 261) (M_den := 10 ^ 20) (k₀ := 86800083657021199)
      (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hK2 hrat
  -- Step 4 (`→ q_35 = 397,560,349,370,386,783`): arc `r = 3, E = 76`, conv `(n1=33, n0=34)`.
  have hK4 : 397560349370386783 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 77) (r := 3)
      (sc := 1715169203750224) (E := 76) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 77) (r := 3) (E := 76)
      (L_lo := 2 ^ 60) (M_num := 174) (M_den := 10 ^ 20)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 423372672964960618) (q₀ := 267118416222671843)
      (p₁ := 206745572560704147) (q₁ := 130441933147714940)
      (c := 179327108217043790447274532007175)
      (M_num := 174) (M_den := 10 ^ 20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 5 (`→ q_45 + q_46 = 1,752,190,149,218,482,586,763,461`): upgrade `x_i ≥ 2^92 - 1`!
  have hK5 : 1752190149218482586763461 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt_gen (M := 77) (r := 1)
      (sc := 4308689783043560) (E := 92) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hx92 : ∀ i : Fin m, 2 ^ 92 - 1 ≤ C.x i :=
      mCycle_x_ge_of_small_card_lt_one C hcard1
    have hrat := mCycle_rat_gap_pure hm (by decide) C hx92
    exact mCycle_K_ge_of_second_kind
      (p₀ := 2727782575569043909543559) (q₀ := 1721039188200292347893905)
      (p₁ := 49373105075258054570781) (q₁ := 31150961018190238869556)
      (c := 39882482489110833115865625)
      (M_num := 77) (M_den := 2 ^ 92 - 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 77) (L := 1752190149218482586763461) (E := 81) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK5

/-- **Barina (2020) `2^68` Benchmark (`m ≤ 88`)**:
conditional on `∀ n < 2^68, ReachesOne n`, NO nontrivial `m`-cycle exists for ALL `1 ≤ m ≤ 88`! -/
theorem barina68_no_mCycle_le_88
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 88) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 68 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`→ q_35 = 397,560,349,370,386,783`)
  have hK1 : 397560349370386783 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm Nat.one_le_two_pow C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 423372672964960618) (q₀ := 267118416222671843)
      (p₁ := 206745572560704147) (q₁ := 130441933147714940)
      (c := 179327108217043790447274532007175)
      (M_num := 88) (M_den := 2 ^ 68)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`→ q_37 = 4,640,282,259,296,926,456`): arc `r = 12, E = 92`
  have hK2 : 4640282259296926456 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 88) (r := 12)
      (sc := 4308689783043571) (E := 92) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 88) (r := 12) (E := 92)
      (L_lo := 2 ^ 68) (M_num := 373) (M_den := 10 ^ 22)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 6724555128221608268) (q₀ := 4242721909926539673)
      (p₁ := 630118245525664765) (q₁ := 397560349370386783)
      (c := 15168663102484986127260538487800)
      (M_num := 373) (M_den := 10 ^ 22)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 3 (`→ q_39 = 27,444,133,206,411,171,953`): arc `r = 7, E = 107`
  have hK3 : 27444133206411171953 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 88) (r := 7)
      (sc := 43096387603253740) (E := 107) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 88) (r := 7) (E := 107)
      (L_lo := 2 ^ 68) (M_num := 204) (M_den := 10 ^ 22)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 36143248623210700400) (q₀ := 22803850947114245497)
      (p₁ := 7354673373747273033) (q₁ := 4640282259296926456)
      (c := 2696849012776043079851929846425)
      (M_num := 204) (M_den := 10 ^ 22)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 4 (`→ q_41 = 77,692,117,359,936,589,403`): arc `r = 3, E = 100`
  have hK4 : 77692117359936589403 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 88) (r := 3)
      (sc := 271967733418206099) (E := 100) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 88) (r := 3) (E := 100)
      (L_lo := 2 ^ 68) (M_num := 678) (M_den := 10 ^ 23)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 79641170620168673833) (q₀ := 50247984153525417450)
      (p₁ := 43497921996957973433) (q₁ := 27444133206411171953)
      (c := 1012430974171272351851040590750)
      (M_num := 678) (M_den := 10 ^ 23)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 5 (`→ q_45 + q_46`): upgrade `x_i ≥ 2^113 - 1`!
  have hK5 : 1752190149218482586763461 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt_gen (M := 88) (r := 1)
      (sc := 683212240363448664) (E := 113) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hx113 : ∀ i : Fin m, 2 ^ 113 - 1 ≤ C.x i :=
      mCycle_x_ge_of_small_card_lt_one C hcard1
    have hrat := mCycle_rat_gap_pure hm (by decide) C hx113
    exact mCycle_K_ge_of_second_kind
      (p₀ := 2727782575569043909543559) (q₀ := 1721039188200292347893905)
      (p₁ := 49373105075258054570781) (q₁ := 31150961018190238869556)
      (c := 39882482489110833115865625)
      (M_num := 88) (M_den := 2 ^ 113 - 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 88) (L := 1752190149218482586763461) (E := 81) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK5

/-- **Future `2^75` Benchmark (`m ≤ 93`)**:
conditional on `∀ n < 2^75, ReachesOne n`, NO nontrivial `m`-cycle exists for ALL `1 ≤ m ≤ 93`
in just 2 CF steps! -/
theorem barina75_no_mCycle_le_93
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 75 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 93) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 75 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`→ q_43 = 205,632,218,873,398,596,256`)
  have hK1 : 205632218873398596256 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm Nat.one_le_two_pow C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 202780263237295321099) (q₀ := 127940101513462006853)
      (p₁ := 123139092617126647266) (q₁ := 77692117359936589403)
      (c := 340443909737773975701191925825)
      (M_num := 93) (M_den := 2 ^ 75)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`→ q_43 + q_44 = 7,941,964,418,702,608,664,581`): arc `r = 4, E = 119`
  have hK2 : 7941964418702608664581 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 93) (r := 4)
      (sc := 1716302737518722929) (E := 119) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 93) (r := 4) (E := 119)
      (L_lo := 2 ^ 75) (M_num := 795) (M_den := 10 ^ 25)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 12261796429850908150604) (q₀ := 7736332199829210068325)
      (p₁ := 325919355854421968365) (q₁ := 205632218873398596256)
      (c := 8900755042049575252535186725)
      (M_num := 795) (M_den := 10 ^ 25)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 93) (L := 7941964418702608664581) (E := 73) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK2

/-- **Breaking the 100-Cycle Barrier at `2^80` (`m ≤ 101`)**:
conditional on `∀ n < 2^80, ReachesOne n`, NO nontrivial `m`-cycle exists for ALL `1 ≤ m ≤ 101`,
proved in 3 steps reaching `q_45 + q_46 = 1,752,190,149,218,482,586,763,461` strictly within
`Log23CF.lean`'s existing 50-digit precision! -/
theorem barina80_no_mCycle_le_101
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 80 → ReachesOne n)
    {m : ℕ} (hm : m ≤ 101) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hx : ∀ i : Fin m, 2 ^ 80 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`→ q_43 + q_44 = 7,941,964,418,702,608,664,581`)
  have hK1 : 7941964418702608664581 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm Nat.one_le_two_pow C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 12261796429850908150604) (q₀ := 7736332199829210068325)
      (p₁ := 325919355854421968365) (q₁ := 205632218873398596256)
      (c := 8900755042049575252535186725)
      (M_num := 101) (M_den := 2 ^ 80)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`→ q_45 = 31,150,961,018,190,238,869,556`): arc `r = 4, E = 116`, Farey `n1=43+3*n0`
  have hK2 : 31150961018190238869556 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 101) (r := 4)
      (sc := 68351322480490732205) (E := 116) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 101) (r := 4) (E := 116)
      (L_lo := 2 ^ 80) (M_num := 249) (M_den := 10 ^ 26)
      hm (by decide) (by decide) Nat.one_le_two_pow (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_farey
      (p₀ := 12261796429850908150604) (q₀ := 7736332199829210068325)
      (p₁ := 37111308645407146420177) (q₁ := 23414628818361028801231)
      (c := 2255100622379226937970695900)
      (M_num := 249) (M_den := 10 ^ 26) (k₀ := 7941964418702608664581)
      (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hK1 hrat
  -- Step 3 (`→ q_45 + q_46 = 1,752,190,149,218,482,586,763,461`): upgrade `x_i ≥ 2^114 - 1`!
  have hK3 : 1752190149218482586763461 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt_gen (M := 101) (r := 1)
      (sc := 272147473474845402602) (E := 114) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hx114 : ∀ i : Fin m, 2 ^ 114 - 1 ≤ C.x i :=
      mCycle_x_ge_of_small_card_lt_one C hcard1
    have hrat := mCycle_rat_gap_pure hm (by decide) C hx114
    exact mCycle_K_ge_of_second_kind
      (p₀ := 2727782575569043909543559) (q₀ := 1721039188200292347893905)
      (p₁ := 49373105075258054570781) (q₁ := 31150961018190238869556)
      (c := 39882482489110833115865625)
      (M_num := 101) (M_den := 2 ^ 114 - 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 101) (L := 1752190149218482586763461) (E := 81) (B := 51)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK3

end ParametricBenchmarkLadder

/-!
## 4. Streamlined Unconditional 3-Step `m ≤ 18` Elimination (ZERO Baker, ZERO LMN, ZERO `WeakPNT`!)
-/

section UnconditionalThreeStep18

/-- **Streamlined 3-Step Unconditional `m ≤ 18` Elimination**:
directly from `EliahouCycleTheory.reachesOne_le_1179648` (`n_min ≥ 1,179,649`), a compact
3-step unimodular CF + arc-partition push (`47,468 → 190,537 → 64,497,107`) followed by
`PostRhinMCycles.mCycle_K_log_master_rhin` eliminates ALL nontrivial `m`-cycles for `1 ≤ m ≤ 18`
with ZERO Baker/LMN and ZERO `10^24` CF push! -/
theorem unconditional_no_mCycle_le_18_three_step {m : ℕ} (hm : m ≤ 18)
    (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hver : ∀ n : ℕ, 0 < n → n < 1179649 → ReachesOne n :=
    fun n hn hlt => reachesOne_le_1179648 n hn (by omega)
  have hx : ∀ i : Fin m, 1179649 ≤ C.x i := mCycle_x_ge_of_reachesOne hver C hnt
  -- Step 1 (`1 → 47,468`): pure `18 / 1,179,649`, conv `(n1=9, n0=10)`.
  have hK1 : 47468 ≤ C.K := by
    have hrat := mCycle_rat_gap_pure hm (by decide) C hx
    exact mCycle_K_ge_of_second_kind
      (p₀ := 50508) (q₀ := 31867)
      (p₁ := 24727) (q₁ := 15601)
      (c := 1819458837050267772606800848059739162973317900)
      (M_num := 18) (M_den := 1179649)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 2 (`47,468 → 190,537`): arc `r = 4, sc = 1,712, E = 27`, conv `(n1=11, n0=12)`.
  have hK2 : 190537 ≤ C.K := by
    have hcard := mCycle_small_card_lt_gen (M := 18) (r := 4)
      (sc := 1712) (E := 27) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 18) (r := 4) (E := 27)
      (L_lo := 1179649) (M_num := 268) (M_den := 10 ^ 8)
      hm (by decide) (by decide) (by decide) (by decide) C hx hcard
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 176251) (q₀ := 111202)
      (p₁ := 125743) (q₁ := 79335)
      (c := 366472067520923777726691942130894998999304450)
      (M_num := 268) (M_den := 10 ^ 8)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  -- Step 3 (`190,537 → 64,497,107`): upgrade `x_i ≥ 2^27 - 1`, arc `r = 2, E = 44`, conv `(n1=15, n0=16)`.
  have hK3 : 64497107 ≤ C.K := by
    have hcard1 := mCycle_small_card_lt_gen (M := 18) (r := 1)
      (sc := 6810) (E := 27) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hx27 : ∀ i : Fin m, 2 ^ 27 - 1 ≤ C.x i :=
      mCycle_x_ge_of_small_card_lt_one C hcard1
    have hcard2 := mCycle_small_card_lt_gen (M := 18) (r := 2)
      (sc := 4297) (E := 44) hm (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) C (by omega)
    have hrat := mCycle_rat_gap_of_small_card_gen (M := 18) (r := 2) (E := 44)
      (L_lo := 2 ^ 27 - 1) (M_num := 746) (M_den := 10 ^ 11)
      hm (by decide) (by decide) (by decide) (by decide) C hx27 hcard2
      (Nat.le_of_ble_eq_true rfl)
    exact mCycle_K_ge_of_second_kind
      (p₀ := 85137581) (q₀ := 53715833)
      (p₁ := 17087915) (q₁ := 10781274)
      (c := 1220698278083029033085641819076213662019525)
      (M_num := 746) (M_den := 10 ^ 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      C hrat
  exact mCycle_false_of_K_ge_rhin (M := 18) (L := 64497107) (E := 26) (B := 49)
    hm (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK3

end UnconditionalThreeStep18

/-!
## 5. Exact Linear Subword Complexity of Every `m`-Cycle (`p_C(r) ≤ m * r + 1`)
-/

section LinearSubwordComplexity

open scoped Classical

private theorem twoVal_two_pow_mul_odd {a y : ℕ} (hy : y % 2 = 1) :
    twoVal (2 ^ a * y) = a := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    exact twoVal_odd hy
  | succ a ih =>
    have hne : 2 ^ (a + 1) * y ≠ 0 := by
      have hy0 : 0 < y := by omega
      have h2 : 0 < 2 ^ (a + 1) := Nat.two_pow_pos _
      positivity
    have heven : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
    rw [twoVal_even hne heven]
    have hdiv : 2 ^ (a + 1) * y / 2 = 2 ^ a * y := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv, ih]

/-- Prefix Syracuse step offset of the `r`-th local minimum in `C : MCycle m`. -/
def MCycle.blockStart {m : ℕ} (C : MCycle m) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if h : j < m then C.k ⟨j, h⟩ else 0

/-- Syracuse step index of the peak (last step, valuation `C.ℓ i + 1 ≥ 2`) in block `i : Fin m`. -/
def MCycle.peakPos {m : ℕ} (C : MCycle m) (i : Fin m) : ℕ :=
  C.blockStart i.val + (C.k i - 1)

private theorem blockStart_zero {m : ℕ} (C : MCycle m) : C.blockStart 0 = 0 := by
  simp [MCycle.blockStart]

private theorem blockStart_succ {m : ℕ} (C : MCycle m) {r : ℕ} (hr : r < m) :
    C.blockStart (r + 1) = C.blockStart r + C.k ⟨r, hr⟩ := by
  unfold MCycle.blockStart
  rw [Finset.sum_range_succ, dite_eq_left hr]

private theorem blockStart_end {m : ℕ} (C : MCycle m) : C.blockStart m = C.K := by
  unfold MCycle.blockStart MCycle.K
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then C.k ⟨j, h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

private theorem blockStart_mono {m : ℕ} (C : MCycle m) {a b : ℕ} (hab : a ≤ b) :
    C.blockStart a ≤ C.blockStart b := by
  unfold MCycle.blockStart
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem syracuseIter_blockStart {m : ℕ} (C : MCycle m) {r : ℕ} (hr : r ≤ m) :
    syracuseIter (C.blockStart r) (C.x ⟨0, C.hm⟩) = C.x ⟨r % m, Nat.mod_lt _ C.hm⟩ := by
  induction r with
  | zero =>
    simp [blockStart_zero, syracuseIter_zero]
  | succ r ih =>
    have hrl : r < m := by omega
    rw [blockStart_succ C hrl, add_comm, syracuseIter_add, ih (by omega)]
    have hrmod : (⟨r % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨r, hrl⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hrl)
    rw [hrmod]
    exact C.syracuseIter_block ⟨r, hrl⟩

/-- Exact valuation profile along block `i` of `C : MCycle m`:
every step `j < C.k i - 1` has `syracuseVal = 1`, and the peak `j = C.k i - 1` has
`syracuseVal = C.ℓ i + 1` (hence `≥ 2`). -/
theorem mCycle_block_syrVal {m : ℕ} (C : MCycle m) (i : Fin m) :
    (∀ j : ℕ, j < C.k i - 1 → syracuseVal (syracuseIter j (C.x i)) = 1) ∧
      syracuseVal (syracuseIter (C.k i - 1) (C.x i)) = C.ℓ i + 1 := by
  have hpre : ∀ j ≤ C.k i - 1,
      syracuseIter j (C.x i) + 1 = C.h i * 3 ^ j * 2 ^ (C.k i - j) := by
    intro j hj
    induction j with
    | zero => simpa using C.hx_eq i
    | succ j ih =>
      have hj_le : j ≤ C.k i - 1 := by omega
      have hprev := ih hj_le
      have hkj : C.k i - j = (C.k i - (j + 1)) + 1 := by omega
      have hge1 : 1 ≤ C.k i - (j + 1) := by omega
      have h3step : 3 * syracuseIter j (C.x i) + 1 =
          2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) := by
        have hpos_rhs : 1 ≤ C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) :=
          Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
        zify [hpos_rhs] at hprev ⊢
        rw [hkj, pow_succ'] at hprev
        rw [pow_one, pow_succ (3 : ℤ) j]
        linarith
      have hodd_next : (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ (C.k i - (j + 1)) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨q, hq⟩
        have hpos : 1 ≤ C.h i * 3 ^ (j + 1) * (2 * q) := by
          rw [← hq]
          exact Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
        have hmul : C.h i * 3 ^ (j + 1) * (2 * q) = 2 * (C.h i * 3 ^ (j + 1) * q) := by ring
        rw [hq]
        rw [hmul] at hpos ⊢
        omega
      rw [syracuseIter_succ']
      unfold syracuseStep
      have hstrip : stripTwos (2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1)) =
          C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1 := by
        have hne : 2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) ≠ 0 := by omega
        have hev : (2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1)) % 2 = 0 := by omega
        rw [stripTwos_even hne hev]
        have hdiv : 2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) / 2 =
            C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1 := by omega
        rw [hdiv, stripTwos_odd_self hodd_next]
      rw [h3step, hstrip]
      have hpos : 1 ≤ C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) :=
        Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
      omega
  constructor
  · intro j hj
    have hprev := hpre j (le_of_lt hj)
    have hkj : C.k i - j = (C.k i - (j + 1)) + 1 := by omega
    have hge1 : 1 ≤ C.k i - (j + 1) := by omega
    have h3step : 3 * syracuseIter j (C.x i) + 1 =
        2 ^ 1 * (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) := by
      have hpos_rhs : 1 ≤ C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) :=
        Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
      zify [hpos_rhs] at hprev ⊢
      rw [hkj, pow_succ'] at hprev
      rw [pow_one, pow_succ (3 : ℤ) j]
      linarith
    have hodd_next : (C.h i * 3 ^ (j + 1) * 2 ^ (C.k i - (j + 1)) - 1) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (C.k i - (j + 1)) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨q, hq⟩
      have hpos : 1 ≤ C.h i * 3 ^ (j + 1) * (2 * q) := by
        rw [← hq]
        exact Nat.mul_pos (Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))) (Nat.two_pow_pos _)
      have hmul : C.h i * 3 ^ (j + 1) * (2 * q) = 2 * (C.h i * 3 ^ (j + 1) * q) := by ring
      rw [hq]
      rw [hmul] at hpos ⊢
      omega
    unfold syracuseVal
    rw [h3step, twoVal_two_pow_mul_odd hodd_next]
  · have hlast := hpre (C.k i - 1) le_rfl
    have hk_sub : C.k i - (C.k i - 1) = 1 := by have := C.hk i; omega
    rw [hk_sub, pow_one] at hlast
    have h3last : 3 * syracuseIter (C.k i - 1) (C.x i) + 1 =
        2 ^ (C.ℓ i + 1) * C.x (C.nextIdx i) := by
      have hst := C.hstep i
      change 2 ^ C.ℓ i * C.x (C.nextIdx i) = C.h i * 3 ^ C.k i - 1 at hst
      have h1 : 1 ≤ C.h i * 3 ^ C.k i := Nat.mul_pos (C.hh_pos i) (Nat.pow_pos (by omega))
      have hk1 : C.k i = (C.k i - 1) + 1 := by have := C.hk i; omega
      zify [h1] at hlast hst ⊢
      rw [pow_succ']
      have h3pow : (3 : ℤ) ^ C.k i = (3 : ℤ) ^ (C.k i - 1) * 3 := by
        nth_rw 1 [hk1]; rw [pow_succ]
      rw [h3pow] at hst
      linarith
    unfold syracuseVal
    rw [h3last, twoVal_two_pow_mul_odd (C.x_mod_two (C.nextIdx i))]

private theorem mCycle_step_decomp {m : ℕ} (C : MCycle m) {t : ℕ} (ht : t < C.K) :
    ∃ i : Fin m, ∃ j : ℕ, j < C.k i ∧ t = C.blockStart i.val + j := by
  have haux : ∀ r ≤ m, t < C.blockStart r →
      ∃ i : Fin m, i.val < r ∧ ∃ j : ℕ, j < C.k i ∧ t = C.blockStart i.val + j := by
    intro r hr htr
    induction r with
    | zero =>
      rw [blockStart_zero] at htr; omega
    | succ r ih =>
      have hrl : r < m := by omega
      by_cases hlt : t < C.blockStart r
      · obtain ⟨i, hir, j, hj, hteq⟩ := ih (by omega) hlt
        exact ⟨i, by omega, j, hj, hteq⟩
      · refine ⟨⟨r, hrl⟩, by dsimp; omega, t - C.blockStart r, ?_, by dsimp; omega⟩
        rw [blockStart_succ C hrl] at htr
        omega
  obtain ⟨i, _, j, hj, hteq⟩ := haux m le_rfl (by rwa [blockStart_end])
  exact ⟨i, j, hj, hteq⟩

private theorem peakPos_lt_K {m : ℕ} (C : MCycle m) (i : Fin m) : C.peakPos i < C.K := by
  unfold MCycle.peakPos
  have h1 : C.blockStart i.val + (C.k i - 1) < C.blockStart (i.val + 1) := by
    rw [blockStart_succ C i.isLt]
    simp only [Fin.eta]
    have := C.hk i; omega
  have h2 : C.blockStart (i.val + 1) ≤ C.K := by
    rw [← blockStart_end C]
    exact blockStart_mono C (by have := i.isLt; omega)
  omega

private theorem peakPos_injective {m : ℕ} (C : MCycle m) : Function.Injective C.peakPos := by
  intro i₁ i₂ h
  by_contra hne
  have hlt_aux : ∀ a b : Fin m, a.val < b.val → C.peakPos a < C.peakPos b := by
    intro a b hab
    unfold MCycle.peakPos
    have h1 : C.blockStart a.val + (C.k a - 1) < C.blockStart (a.val + 1) := by
      rw [blockStart_succ C a.isLt]
      simp only [Fin.eta]
      have := C.hk a; omega
    have h2 : C.blockStart (a.val + 1) ≤ C.blockStart b.val := blockStart_mono C (by omega)
    omega
  rcases lt_trichotomy i₁.val i₂.val with h1 | h2 | h3
  · exact absurd h (ne_of_lt (hlt_aux i₁ i₂ h1))
  · exact hne (Fin.ext h2)
  · exact absurd h.symm (ne_of_lt (hlt_aux i₂ i₁ h3))

private theorem mCycle_syrVal_at_decomp {m : ℕ} (C : MCycle m) (i : Fin m) (j : ℕ) :
    syracuseIter (C.blockStart i.val + j) (C.x ⟨0, C.hm⟩) = syracuseIter j (C.x i) := by
  rw [add_comm, syracuseIter_add, syracuseIter_blockStart C (le_of_lt i.isLt)]
  have hmod : (⟨i.val % m, Nat.mod_lt _ C.hm⟩ : Fin m) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hmod]

/-- Exact characterization of the `≥ 2` valuation positions around any `m`-cycle:
they are precisely the `m` peak positions `C.peakPos i` (`i : Fin m`). -/
theorem mCycle_syrVal_peaks_eq {m : ℕ} (C : MCycle m) :
    (Finset.range C.K).filter (fun t => 2 ≤ syracuseVal (syracuseIter t (C.x ⟨0, C.hm⟩))) =
      Finset.univ.image C.peakPos := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨htK, hge2⟩
    obtain ⟨i, j, hj, rfl⟩ := mCycle_step_decomp C htK
    rw [mCycle_syrVal_at_decomp] at hge2
    by_cases hlast : j = C.k i - 1
    · exact ⟨i, by unfold MCycle.peakPos; omega⟩
    · have hjlt : j < C.k i - 1 := by omega
      have h1 := (mCycle_block_syrVal C i).1 j hjlt
      omega
  · rintro ⟨i, rfl⟩
    refine ⟨peakPos_lt_K C i, ?_⟩
    unfold MCycle.peakPos
    rw [mCycle_syrVal_at_decomp, (mCycle_block_syrVal C i).2]
    have := C.hℓ i; omega

/-- Every `m`-cycle has **EXACTLY `m`** Syracuse steps with `2`-adic valuation `≥ 2`. -/
theorem mCycle_syrVal_peaks_card {m : ℕ} (C : MCycle m) :
    ((Finset.range C.K).filter (fun t => 2 ≤ syracuseVal (syracuseIter t (C.x ⟨0, C.hm⟩)))).card = m := by
  rw [mCycle_syrVal_peaks_eq C, Finset.card_image_of_injective _ (peakPos_injective C),
    Finset.card_univ, Fintype.card_fin]

private theorem syracuseIter_mod_K {m : ℕ} (C : MCycle m) (t : ℕ) :
    syracuseIter (t % C.K) (C.x ⟨0, C.hm⟩) = syracuseIter t (C.x ⟨0, C.hm⟩) := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * C.K) (C.x ⟨0, C.hm⟩) =
      syracuseIter r (C.x ⟨0, C.hm⟩) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * C.K = (r + q * C.K) + C.K by ring,
        syracuseIter_add, C.syracuseIter_K, ih]
  conv_rhs => rw [← Nat.mod_add_div t C.K, mul_comm]
  exact (hmul (t / C.K) (t % C.K)).symm

/-- **Exact Linear Subword Complexity of Every `m`-Cycle (Report W `[B3]` Hybrid)**:
for EVERY `m ≥ 1`, EVERY `C : MCycle m`, and EVERY window length `r : ℕ`, the Syracuse
valuation factor complexity of `C` satisfies **`p_C(r) ≤ m * r + 1`**!
(Bridges `MCycles` directly to `CycleAmplitudeComplexity` & `QuantileCycleObstructions`.) -/
theorem mCycle_syrValFactorCount_le {m : ℕ} (C : MCycle m) (r : ℕ) :
    syrCycleValFactorCount (C.x ⟨0, C.hm⟩) C.K r ≤ m * r + 1 := by
  set n₀ := C.x ⟨0, C.hm⟩
  set P : Finset ℕ := Finset.univ.image C.peakPos
  have hP_card : P.card = m := by
    rw [Finset.card_image_of_injective _ (peakPos_injective C), Finset.card_univ, Fintype.card_fin]
  let nearPos : Finset ℕ := (P ×ˢ Finset.range r).image (fun pu => (pu.1 + (r * C.K - pu.2)) % C.K)
  have hnear_card : nearPos.card ≤ m * r := by
    calc
      nearPos.card ≤ (P ×ˢ Finset.range r).card := Finset.card_image_le
      _ = P.card * (Finset.range r).card := Finset.card_product _ _
      _ = m * r := by rw [hP_card, Finset.card_range]
  let allOnes : List ℕ := List.ofFn (fun _ : Fin r => (1 : ℕ))
  have hsub :
      (Finset.range C.K).image (fun j => syrValWord n₀ r j) ⊆
        insert allOnes (nearPos.image (fun j => syrValWord n₀ r j)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hjK, rfl⟩
    have hj_lt : j < C.K := Finset.mem_range.mp hjK
    by_cases hjn : j ∈ nearPos
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hjn)
    · have hall : syrValWord n₀ r j = allOnes := by
        -- Since j ∉ nearPos, every step j + u (u < r) avoids P mod C.K, hence has valuation 1!
        unfold syrValWord allOnes
        congr 1
        funext u
        set t := (j + u.1) % C.K
        have htK : t < C.K := Nat.mod_lt _ C.K_pos
        have ht_notP : t ∉ P := by
          intro htP
          apply hjn
          refine Finset.mem_image.mpr ⟨(t, u.1),
            Finset.mem_product.mpr ⟨htP, Finset.mem_range.mpr u.isLt⟩, ?_⟩
          have hu_le : u.1 ≤ r * C.K := by
            have h1 : u.1 < r := u.isLt
            have h2 : 1 ≤ C.K := C.K_pos
            nlinarith
          have hmod : (t + (r * C.K - u.1)) % C.K = j := by
            dsimp only [t]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : j + u.1 + (r * C.K - u.1) = j + r * C.K := by omega
            rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
          exact hmod
        have hnot_ge2 : ¬ (2 ≤ syracuseVal (syracuseIter t n₀)) := by
          intro hge2
          have hmem : t ∈ (Finset.range C.K).filter
              (fun s => 2 ≤ syracuseVal (syracuseIter s n₀)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htK, hge2⟩
          rw [mCycle_syrVal_peaks_eq C] at hmem
          exact ht_notP hmem
        have hpos_val : 0 < syracuseVal (syracuseIter t n₀) := by
          apply syracuseVal_pos
          exact syracuseIter_mod_two (C.x_mod_two ⟨0, C.hm⟩) t
        have hval1 : syracuseVal (syracuseIter t n₀) = 1 := by omega
        rw [← syracuseIter_mod_K C (j + u.1)]
        exact hval1
      rw [hall]
      exact Finset.mem_insert_self _ _
  unfold syrCycleValFactorCount
  calc
    ((Finset.range C.K).image (fun j => syrValWord n₀ r j)).card
        ≤ (insert allOnes (nearPos.image (fun j => syrValWord n₀ r j))).card :=
          Finset.card_le_card hsub
    _ ≤ (nearPos.image (fun j => syrValWord n₀ r j)).card + 1 := Finset.card_insert_le _ _
    _ ≤ nearPos.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ m * r + 1 := Nat.add_le_add_right hnear_card 1

/-- Combined trivial + linear complexity upper bound `p_C(r) ≤ min C.K (m * r + 1)`. -/
theorem mCycle_syrValFactorCount_le_min {m : ℕ} (C : MCycle m) (r : ℕ) :
    syrCycleValFactorCount (C.x ⟨0, C.hm⟩) C.K r ≤ min C.K (m * r + 1) := by
  refine le_min ?_ (mCycle_syrValFactorCount_le C r)
  unfold syrCycleValFactorCount
  exact le_trans Finset.card_image_le (by simp)

end LinearSubwordComplexity
