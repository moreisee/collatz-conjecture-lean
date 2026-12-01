module

public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.NineAndSevenXMinusHigherCyclesZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.Log23CF
public import Collatz.MCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Next-Wave ZERO-PNT Higher Odd-`a` & `3x+1 m=9` Cycle Eliminations (`17` Sign-Cases)

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker**,
**ZERO `N₀` bounded `ReachesOne` sieve**, **ZERO compiler option overrides**, and
**ONLY committed `87f5373` dependencies** — all **17** next-wave odd-`a` / `3x+1` cycle records:

1. **§1. `3x + 1`, `m = 9` (ZERO-`N₀`-sieve via `SubsteppedSixFactorRhinLog23` Family A)**:
   `K_max ≤ 16,449 → K ≤ 1,728` (`2` Farey brackets) `→ T_max+ < 9,627` (`stepDepth = 6`, `3 ∤ x`):
   ONLY `9×{1}` on both `AxbMCycle 3 1 9` and committed `MCycle 9`, ZERO primitive `9`-cycles.
2. **§2. `9x ± 1`, `m = 6` (ZERO-PNT via `SubsteppedSixFactorRhinLog23` Family A + `3 ∤ x`)**:
   `K_max ≤ 86,099 → K' ≤ 8,408` (`2` Farey brackets) `→ T_max+ < 13,860`, `T_max- < 33,670` (`stepDepth = 6`):
   `9x + 1` **EMPTY (`False`)**; `9x - 1` **ONLY `6×{1}`** (ZERO primitive `6`-cycles).
3. **§3. Higher Route-C Records (`11x ± 1 m = 6`, `13x ± 1 m = 6`, `17x ± 1 m = 5`)**:
   - `11x ± 1, m = 6` (`K' ≤ 12,015`, `T+ < 16,059`, `T- < 15,447`): **BOTH EMPTY (`False`)**.
   - `13x ± 1, m = 6` (`K' ≤ 16,485`, `T+ < 42,812` [`stepDepth = 6`], `T- < 6,109`): **BOTH EMPTY (`False`)**.
   - `17x ± 1, m = 5` (`K' ≤ 6,461`, `T+ < 2,205`, `T- < 17,626`): `17x + 1` **EMPTY**, `17x - 1` **ONLY `5×{1}`**.
4. **§4. Extended Odd-`a` `m = 4` Classification (`a ∈ {25, 27, 29, 31, 33}`, `10` Sign-Cases)**:
   `31x + 1` and `33x - 1`: **ONLY `4×{1}`**; ALL OTHER `8` signs: **100% EMPTY (`False`)**.
5. **§5. Master Capstone**: `higher_odd_a_cycles_and_nine_cycles_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT

namespace HigherOddACyclesAndNineCyclesZeroPNT

/-! ## §0. Shared Fast Syracuse Drop Verifier, `3 ∤ t_i` Lemma & `log9 / log31 / log33` Brackets -/

section SharedHelpers

/-- Universal `3 ∤ t_i` divisibility barrier whenever `3 ∣ a` (`a` odd, `b = ±1`). -/
theorem cycle_not_dvd_three {a m : ℕ} {b : ℤ} (ha_odd : a % 2 = 1) (ha3 : 3 ∣ a) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i : Fin m) : ¬ (3 ∣ C.t i) := by
  obtain ⟨i₀, hi₀⟩ := (nextIdx_bijective C.hm).surjective i
  have hpeak := C.peak_eq_pow_mul_next i₀
  rw [hi₀] at hpeak
  have hk1 : 1 ≤ C.k i₀ := C.hk_pos i₀
  set k' := C.k i₀ - 1
  have hk_eq : C.k i₀ = k' + 1 := by omega
  have hodd : compIterPM a b k' (C.t i₀) % 2 = 1 := C.hodd i₀ k' (by omega)
  have hstep := compStepPM_odd_int ha_odd hodd hb
  have hpeak' : compStepPM a b (compIterPM a b k' (C.t i₀)) = 2 ^ C.l i₀ * C.t i := by
    rw [← compIterPM_succ, ← hk_eq]; exact hpeak
  rw [hpeak'] at hstep
  rintro ⟨q, hq⟩
  rcases ha3 with ⟨a', rfl⟩
  rw [hq] at hstep
  push_cast at hstep
  have hL : 2 * ((2 : ℤ) ^ C.l i₀ * (3 * (q : ℤ))) = 3 * (2 * (2 : ℤ) ^ C.l i₀ * (q : ℤ)) := by ring
  have hR : 3 * (a' : ℤ) * (compIterPM (3 * a') b k' (C.t i₀) : ℤ) =
      3 * ((a' : ℤ) * (compIterPM (3 * a') b k' (C.t i₀) : ℤ)) := by ring
  rw [hL, hR] at hstep
  rcases hb with rfl | rfl <;> omega


private theorem log_le_of_smooth_frac {M : ℝ} (hM : 0 < M)
    (a2 a3 a5 a7 b2 b3 b5 b7 : ℕ)
    (hcmp : M * ((2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7) ≤
      (2 : ℝ) ^ a2 * (3 : ℝ) ^ a3 * (5 : ℝ) ^ a5 * (7 : ℝ) ^ a7) :
    Real.log M ≤ ((a2 : ℝ) - (b2 : ℝ)) * Real.log 2 + ((a3 : ℝ) - (b3 : ℝ)) * Real.log 3 +
      ((a5 : ℝ) - (b5 : ℝ)) * Real.log 5 + ((a7 : ℝ) - (b7 : ℝ)) * Real.log 7 := by
  have hden_pos : 0 < (2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7 := by positivity
  have hdiv : M ≤ ((2 : ℝ) ^ a2 * (3 : ℝ) ^ a3 * (5 : ℝ) ^ a5 * (7 : ℝ) ^ a7) /
      ((2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7) :=
    (le_div_iff₀ hden_pos).mpr hcmp
  have hlog := Real.log_le_log hM hdiv
  rw [Real.log_div (by positivity) (ne_of_gt hden_pos),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  linarith

private theorem Kprime_pos_of_cycle {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    1 ≤ C.K / Nat.gcd C.S C.K := by
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hmul : C.K = Nat.gcd C.S C.K * (C.K / Nat.gcd C.S C.K) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

/-- Certified 45-digit bracket for `Real.log 9`. -/
theorem log9_45 :
    ((2197224577336219382790490473845051409294981114 : ℝ) / (SCALE45 : ℝ)) < Real.log 9 ∧ Real.log 9 < ((2197224577336219382790490473845051409294981116 : ℝ) / (SCALE45 : ℝ)) := by
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 := log3_45; unfold SCALE45 at h3 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 31` (via `atanh(1/1921)` on `961/960`). -/
theorem log31_45 :
    ((3433987204485146245929164324542357210449938925 : ℝ) / (SCALE45 : ℝ)) < Real.log 31 ∧ Real.log 31 < ((3433987204485146245929164324542357210449938934 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 1921) (by norm_num) (by norm_num) 7
    (lo := (1041124508410569358931350186941668273785142 : ℚ) / (SCALE45 : ℚ))
    (hi := (1041124508410569358931350186941668273785143 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 1921 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 1921 : ℚ) : ℝ)) = (961 : ℝ) / 960 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have h961 : Real.log (961 : ℝ) = 2 * Real.log 31 := by
    rw [show (961 : ℝ) = (31 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h960 : Real.log (960 : ℝ) = 6 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (960 : ℝ) = (2 : ℝ) ^ 6 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45
  unfold SCALE45 at hr h2 h3 h5 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 33` (`log 3 + log 11`). -/
theorem log33_45 :
    ((3496507561466480235457188814887655004469197406 : ℝ) / (SCALE45 : ℝ)) < Real.log 33 ∧ Real.log 33 < ((3496507561466480235457188814887655004469197415 : ℝ) / (SCALE45 : ℝ)) := by
  have h33 : Real.log (33 : ℝ) = Real.log 3 + Real.log 11 := by
    rw [show (33 : ℝ) = 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h11 := log11_45; unfold SCALE45 at h3 h11 ⊢; constructor <;> linarith

private theorem fp_ratio_of_45_loc {a La Ua L U : ℕ}
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hL : L * 693147180559945309417232121458176568075500135 < FP_SCALE * La)
    (hU : FP_SCALE * Ua < U * 693147180559945309417232121458176568075500134) :
    ((L : ℝ) / (FP_SCALE : ℝ)) < Real.log (a : ℝ) / Real.log 2 ∧
      Real.log (a : ℝ) / Real.log 2 < ((U : ℝ) / (FP_SCALE : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFP_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hS45_pos : (0 : ℝ) < (SCALE45 : ℝ) := by unfold SCALE45; norm_num
  have hL2 := log2_45.1; have hU2 := log2_45.2
  constructor
  · rw [div_lt_div_iff₀ hFP_pos hlog2_pos]
    have h1 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have h2 : (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) < (FP_SCALE : ℝ) * Real.log (a : ℝ) :=
      mul_lt_mul_of_pos_left hloga.1 hFP_pos
    have h3 : ((L * 693147180559945309417232121458176568075500135 : ℕ) : ℝ) < ((FP_SCALE * La : ℕ) : ℝ) := by exact_mod_cast hL
    push_cast at h3
    have h4 : (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) < (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith
  · rw [div_lt_div_iff₀ hlog2_pos hFP_pos]
    have h1 : Real.log (a : ℝ) * (FP_SCALE : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) :=
      mul_lt_mul_of_pos_right hloga.2 hFP_pos
    have h2 : (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (U : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h3 : ((FP_SCALE * Ua : ℕ) : ℝ) < ((U * 693147180559945309417232121458176568075500134 : ℕ) : ℝ) := by exact_mod_cast hU
    push_cast at h3
    have h4 : ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) < (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) := by
      rw [mul_comm, ← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith

/-- Predicate expressing the `gcd`-weighted FP gap bound for `b = +1`. -/
def fpGapOkPlus (m L U cgap k : ℕ) : Prop :=
  k * U ≤ FP_SCALE * ((k * L) / FP_SCALE + 1) ∧
  cgap ≤ ((m + k - 1) / k) * (FP_SCALE * ((k * L) / FP_SCALE + 1) - k * U)

/-- Predicate expressing the `gcd`-weighted FP gap bound for `b = -1`. -/
def fpGapOkMinus (m L U cgap k : ℕ) : Prop :=
  FP_SCALE * ((k * U) / FP_SCALE) ≤ k * L ∧
  cgap ≤ ((m + k - 1) / k) * (k * L - FP_SCALE * ((k * U) / FP_SCALE))

private theorem checkFPPlusTree_mem_local {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPPlusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      fpGapOkPlus m L U cgap k := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPPlusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPPlusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem checkFPMinusTree_mem_local {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPMinusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      fpGapOkMinus m L U cgap k := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPMinusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPMinusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem fpPlus_step {m L U cgap d lo cnt hi : ℕ}
    (hcnt : cnt ≤ 2 ^ d)
    (hchk : checkFPPlusTree m L U cgap d lo cnt = true)
    (hrest : ∀ k, lo + cnt ≤ k → k ≤ hi → fpGapOkPlus m L U cgap k)
    (k : ℕ) (hlo : lo ≤ k) (hhi : k ≤ hi) : fpGapOkPlus m L U cgap k := by
  by_cases hk : k < lo + cnt
  · exact checkFPPlusTree_mem_local d lo cnt k hcnt hchk hlo hk
  · exact hrest k (by omega) hhi

private theorem fpMinus_step {m L U cgap d lo cnt hi : ℕ}
    (hcnt : cnt ≤ 2 ^ d)
    (hchk : checkFPMinusTree m L U cgap d lo cnt = true)
    (hrest : ∀ k, lo + cnt ≤ k → k ≤ hi → fpGapOkMinus m L U cgap k)
    (k : ℕ) (hlo : lo ≤ k) (hhi : k ≤ hi) : fpGapOkMinus m L U cgap k := by
  by_cases hk : k < lo + cnt
  · exact checkFPMinusTree_mem_local d lo cnt k hcnt hchk hlo hk
  · exact hrest k (by omega) hhi

/-- Fast structural 7-bit-per-step 2-adic stripper (early exit when odd). -/
def strip2FastDrop : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n =>
      if n % 2 = 0 then
        let n1 := if n % 16 = 0 then n / 16 else n
        let n2 := if n1 % 4 = 0 then n1 / 4 else n1
        let n3 := if n2 % 2 = 0 then n2 / 2 else n2
        strip2FastDrop d n3
      else n

private theorem strip2FastDrop_spec (d : ℕ) :
    ∀ n : ℕ, ∃ v : ℕ, n = 2 ^ v * strip2FastDrop d n := by
  induction d with
  | zero => intro n; exact ⟨0, by simp [strip2FastDrop]⟩
  | succ d ih =>
    intro n
    have hdef : strip2FastDrop (d + 1) n =
        if n % 2 = 0 then
          let n1 := if n % 16 = 0 then n / 16 else n
          let n2 := if n1 % 4 = 0 then n1 / 4 else n1
          let n3 := if n2 % 2 = 0 then n2 / 2 else n2
          strip2FastDrop d n3
        else n := rfl
    rw [hdef]
    by_cases hne : n % 2 = 0
    · simp only [hne, ↓reduceIte]
      let n1 := if n % 16 = 0 then n / 16 else n
      let n2 := if n1 % 4 = 0 then n1 / 4 else n1
      let n3 := if n2 % 2 = 0 then n2 / 2 else n2
      have h1 : ∃ v1, n = 2 ^ v1 * n1 := by
        dsimp only [n1]; split_ifs with h
        · exact ⟨4, by omega⟩
        · exact ⟨0, by simp⟩
      have h2 : ∃ v2, n1 = 2 ^ v2 * n2 := by
        dsimp only [n2]; split_ifs with h
        · exact ⟨2, by omega⟩
        · exact ⟨0, by simp⟩
      have h3 : ∃ v3, n2 = 2 ^ v3 * n3 := by
        dsimp only [n3]; split_ifs with h
        · exact ⟨1, by omega⟩
        · exact ⟨0, by simp⟩
      obtain ⟨v1, hv1⟩ := h1; obtain ⟨v2, hv2⟩ := h2; obtain ⟨v3, hv3⟩ := h3
      set r3 := strip2FastDrop d n3
      obtain ⟨vd, hvd⟩ := ih n3
      change n3 = 2 ^ vd * r3 at hvd
      refine ⟨v1 + v2 + v3 + vd, ?_⟩
      calc n = 2 ^ v1 * n1 := hv1
        _ = 2 ^ v1 * (2 ^ v2 * n2) := by rw [hv2]
        _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * n3)) := by rw [hv3]
        _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * (2 ^ vd * r3))) := by rw [hvd]
        _ = 2 ^ (v1 + v2 + v3 + vd) * r3 := by rw [pow_add, pow_add, pow_add]; ring
    · simp only [hne, ↓reduceIte]; exact ⟨0, by simp⟩

/-- Depth-5 fast 2-adic stripper (up to `35` halvings). -/
def strip2FiveDrop (n : ℕ) : ℕ := strip2FastDrop 5 n

private theorem strip2FiveDrop_spec (n : ℕ) : ∃ v : ℕ, n = 2 ^ v * strip2FiveDrop n :=
  strip2FastDrop_spec 5 n

/-- Fast single Syracuse drop step with `v_2 = 1` fast-path. -/
def syrStepDropFast (a : ℕ) (bPos : Bool) (x₀ cur dropsLeft : ℕ) : Sum Bool (ℕ × ℕ) :=
  let y := if bPos then a * cur + 1 else a * cur - 1
  if y % 4 = 0 then
    let nxt := strip2FiveDrop y
    if nxt % 2 = 0 then Sum.inl false
    else if nxt < x₀ then Sum.inl true
    else if nxt = x₀ then Sum.inl false
    else if dropsLeft ≤ 1 then Sum.inl true
    else Sum.inr (nxt, dropsLeft - 1)
  else if y % 2 = 0 then
    let nxt := y / 2
    if nxt < x₀ then Sum.inl true
    else if nxt = x₀ then Sum.inl false
    else Sum.inr (nxt, dropsLeft)
  else Sum.inl false

/-- Balanced-binary `2 ^ stepDepth`-step fast drop checker (`O(stepDepth)` stack). -/
def syrCheckDropLoopFast (step : ℕ → ℕ → Sum Bool (ℕ × ℕ)) : ℕ → ℕ → ℕ → Sum Bool (ℕ × ℕ)
  | 0, cur, dl => step cur dl
  | d + 1, cur, dl =>
      match syrCheckDropLoopFast step d cur dl with
      | Sum.inl r => Sum.inl r
      | Sum.inr (cur', dl') => syrCheckDropLoopFast step d cur' dl'

/-- Run `syrCheckDropLoopFast` up to `2 ^ stepDepth` Syracuse steps from valley `x₀`. -/
def syrCheckDropFast (a : ℕ) (bPos : Bool) (m stepDepth x₀ : ℕ) : Bool :=
  match syrCheckDropLoopFast (syrStepDropFast a bPos x₀) stepDepth x₀ m with
  | Sum.inl true => true
  | _ => false

/-- Structurally recursive odd-range verifier with optional `3 ∣ x` skip (`skip3`). -/
def checkOddTreeFast (a : ℕ) (bPos skip3 : Bool) (m stepDepth : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count =>
      if count = 0 then true
      else if skip3 && start % 3 = 0 then true
      else syrCheckDropFast a bPos m stepDepth start
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true
        else if skip3 && start % 3 = 0 then true
        else syrCheckDropFast a bPos m stepDepth start
      else
        let half := count / 2
        checkOddTreeFast a bPos skip3 m stepDepth d start half &&
        checkOddTreeFast a bPos skip3 m stepDepth d (start + 2 * half) (count - half)

private theorem odd_eq_of_pow2_mul_eq_loc {v₁ v₂ x₁ x₂ : ℕ}
    (h1 : x₁ % 2 = 1) (h2 : x₂ % 2 = 1) (heq : 2 ^ v₁ * x₁ = 2 ^ v₂ * x₂) : x₁ = x₂ := by
  have hv : v₁ = v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ v₁ * x₁ = 2 ^ v₁ * (2 ^ (v₂ - v₁) * x₂) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq
      have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₁) hmul
      have h2dvd : 2 ∣ 2 ^ (v₂ - v₁) := dvd_pow_self 2 (by omega)
      have h2x1 : 2 ∣ x₁ := by rw [hcan]; exact dvd_mul_of_dvd_left h2dvd _
      omega
    · have hmul : 2 ^ v₂ * (2 ^ (v₁ - v₂) * x₁) = 2 ^ v₂ * x₂ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₂) hmul
      have h2dvd : 2 ∣ 2 ^ (v₁ - v₂) := dvd_pow_self 2 (by omega)
      have h2x2 : 2 ∣ x₂ := by rw [← hcan]; exact dvd_mul_of_dvd_left h2dvd _
      omega
  subst hv
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v₁) heq

private inductive SyrInvFast {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) (i₀ : Fin m) :
    Sum Bool (ℕ × ℕ) → Prop
  | false_branch : SyrInvFast C i₀ (Sum.inl false)
  | step_branch (cur' dl' : ℕ)
      (h : ∃ (i' : Fin m) (j' : ℕ), j' < C.k i' ∧ 1 ≤ dl' ∧
        shiftIdx C.hm i' dl' = i₀ ∧ cur' = compIterPM a b j' (C.t i')) :
      SyrInvFast C i₀ (Sum.inr (cur', dl'))

private theorem syrStepDropFast_sound {a m : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1 ∧ 5 ≤ a))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    {i : Fin m} {j dl : ℕ} (hj : j < C.k i) (hdl : 1 ≤ dl)
    (hshift : shiftIdx C.hm i dl = i₀) :
    SyrInvFast C i₀ (syrStepDropFast a bPos (C.t i₀) (compIterPM a b j (C.t i)) dl) := by
  set cur := compIterPM a b j (C.t i)
  have hcur_odd : cur % 2 = 1 := C.hodd i j hj
  have hcur_pos : 1 ≤ cur := by omega
  have hy_eq : (if bPos then a * cur + 1 else a * cur - 1) = 2 * compStepPM a b cur := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · have hst := compStepPM_odd_int ha_odd hcur_odd (Or.inl rfl)
      simp only [↓reduceIte]; omega
    · have hst := compStepPM_odd_int ha_odd hcur_odd (Or.inr rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  set y := if bPos then a * cur + 1 else a * cur - 1
  have hy_val : y = if bPos then a * cur + 1 else a * cur - 1 := rfl
  have hstep_iter : compIterPM a b (j + 1) (C.t i) = compStepPM a b cur := compIterPM_succ _ _ _ _
  have hdef : syrStepDropFast a bPos (C.t i₀) cur dl =
      if y % 4 = 0 then
        let nxt := strip2FiveDrop y
        if nxt % 2 = 0 then Sum.inl false
        else if nxt < C.t i₀ then Sum.inl true
        else if nxt = C.t i₀ then Sum.inl false
        else if dl ≤ 1 then Sum.inl true
        else Sum.inr (nxt, dl - 1)
      else if y % 2 = 0 then
        let nxt := y / 2
        if nxt < C.t i₀ then Sum.inl true
        else if nxt = C.t i₀ then Sum.inl false
        else Sum.inr (nxt, dl)
      else Sum.inl false := rfl
  rw [hdef]
  by_cases h4 : y % 4 = 0
  · simp only [h4, ↓reduceIte]
    have hspec := strip2FiveDrop_spec y
    generalize strip2FiveDrop y = nxt at hspec ⊢
    obtain ⟨v, hv⟩ := hspec
    by_cases hn_ev : nxt % 2 = 0
    · simp only [hn_ev, ↓reduceIte]; exact SyrInvFast.false_branch
    · simp only [hn_ev, ↓reduceIte]
      have hn_odd : nxt % 2 = 1 := by omega
      have hv_pos : 1 ≤ v := by
        by_contra hv0
        have : v = 0 := by omega
        rw [this, pow_zero, one_mul] at hv
        rw [hy_eq] at hv; omega
      have hstep_eq : compStepPM a b cur = 2 ^ (v - 1) * nxt := by
        have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
          have hsub : v = (v - 1) + 1 := by omega
          conv_lhs => rw [hsub, pow_succ']
        rw [h2v, mul_assoc] at hv
        omega
      have hstep_ev : compStepPM a b cur % 2 = 0 := by omega
      have hj1 : j + 1 = C.k i := by
        by_contra hne
        have hlt : j + 1 < C.k i := by omega
        have hodd := C.hodd i (j + 1) hlt
        rw [hstep_iter] at hodd; omega
      have hpeak := C.peak_eq_pow_mul_next i
      rw [← hj1, hstep_iter, hstep_eq] at hpeak
      have hnxt_eq : nxt = C.t (nextIdx C.hm i) :=
        odd_eq_of_pow2_mul_eq_loc hn_odd (C.ht_odd _) hpeak
      have hnxt_ge : C.t i₀ ≤ nxt := by rw [hnxt_eq]; exact hmin _
      have hnot_lt : ¬ nxt < C.t i₀ := by omega
      simp only [hnot_lt, ↓reduceIte]
      by_cases hnxt_eq0 : nxt = C.t i₀
      · simp only [hnxt_eq0, ↓reduceIte]; exact SyrInvFast.false_branch
      · simp only [hnxt_eq0, ↓reduceIte]
        by_cases hdl1 : dl ≤ 1
        · exfalso
          have hdl_eq : dl = 1 := by omega
          rw [hdl_eq] at hshift
          have hs1 : shiftIdx C.hm i 1 = nextIdx C.hm i := by
            rw [show (1 : ℕ) = 0 + 1 by rfl, shiftIdx_succ, shiftIdx_zero]
          rw [hs1] at hshift
          rw [hshift] at hnxt_eq
          exact hnxt_eq0 hnxt_eq
        · simp only [hdl1, ↓reduceIte]
          apply SyrInvFast.step_branch
          refine ⟨nextIdx C.hm i, 0, C.hk_pos _, by omega, ?_, ?_⟩
          · have hrew : shiftIdx C.hm (nextIdx C.hm i) (dl - 1) = shiftIdx C.hm i dl := by
              ext; simp only [shiftIdx, nextIdx]
              rw [Nat.mod_add_mod, show i.1 + 1 + (dl - 1) = i.1 + dl by omega]
            rw [hrew, hshift]
          · rw [compIterPM_zero]; exact hnxt_eq
  · have hy_ev : y % 2 = 0 := by rw [hy_eq]; omega
    simp only [h4, ↓reduceIte, hy_ev]
    set nxt := y / 2
    have hstep_eq : compStepPM a b cur = nxt := by dsimp only [nxt]; omega
    have hstep_odd : compStepPM a b cur % 2 = 1 := by omega
    have hnxt_eq : nxt = compIterPM a b (j + 1) (C.t i) := by rw [hstep_iter, hstep_eq]
    have hj1_lt : j + 1 < C.k i := by
      by_contra hge
      have hj1_eq : j + 1 = C.k i := by omega
      have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
      rw [← hj1_eq, hstep_iter] at hev; omega
    have hcur_ge_ti : C.t i ≤ cur := by
      have hinc : ∀ r ≤ C.k i, C.t i ≤ compIterPM a b r (C.t i) := by
        intro r hr
        induction r with
        | zero => simp [compIterPM_zero]
        | succ r ihr =>
          have hrodd := C.hodd i r (by omega)
          set prev := compIterPM a b r (C.t i)
          have hprev := ihr (by omega)
          have hrpos : 1 ≤ prev := le_trans (C.ht_pos i) hprev
          rw [compIterPM_succ]
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ha5⟩
          · have hst := compStepPM_odd_int ha_odd hrodd (Or.inl rfl)
            have h3r : 3 * prev ≤ a * prev := Nat.mul_le_mul_right _ ha
            change C.t i ≤ compStepPM a 1 prev
            omega
          · have hst := compStepPM_odd_int ha_odd hrodd (Or.inr rfl)
            have h5r : 5 * prev ≤ a * prev := Nat.mul_le_mul_right _ ha5
            change C.t i ≤ compStepPM a (-1) prev
            omega
      exact hinc j (le_of_lt hj)
    have hnxt_gt : C.t i₀ < nxt := by
      have h1 : C.t i₀ ≤ cur := le_trans (hmin i) hcur_ge_ti
      have h2 : cur < compStepPM a b cur := by
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ha5⟩
        · have h3c : 3 * cur ≤ a * cur := Nat.mul_le_mul_right cur ha
          simp only [↓reduceIte] at hy_val; omega
        · have h5c : 5 * cur ≤ a * cur := Nat.mul_le_mul_right cur ha5
          simp only [Bool.false_eq_true, ↓reduceIte] at hy_val; omega
      rw [hstep_eq] at h2; omega
    simp only [show ¬ nxt < C.t i₀ by omega, show nxt ≠ C.t i₀ by omega, ↓reduceIte]
    exact SyrInvFast.step_branch _ _ ⟨i, j + 1, hj1_lt, hdl, hshift, hnxt_eq⟩

private theorem syrCheckDropLoopFast_sound {a m : ℕ} {b : ℤ}
    (C : AxbMCycle a b m) (i₀ : Fin m)
    (step : ℕ → ℕ → Sum Bool (ℕ × ℕ))
    (hstep_sound : ∀ (i : Fin m) (j dl : ℕ), j < C.k i → 1 ≤ dl → shiftIdx C.hm i dl = i₀ →
      SyrInvFast C i₀ (step (compIterPM a b j (C.t i)) dl))
    (d : ℕ) :
    ∀ {i : Fin m} {j dl : ℕ}, j < C.k i → 1 ≤ dl → shiftIdx C.hm i dl = i₀ →
      SyrInvFast C i₀ (syrCheckDropLoopFast step d (compIterPM a b j (C.t i)) dl) := by
  induction d with
  | zero =>
    intro i j dl hj hdl hsh
    exact hstep_sound i j dl hj hdl hsh
  | succ d ih =>
    intro i j dl hj hdl hsh
    have hstep : syrCheckDropLoopFast step (d + 1) (compIterPM a b j (C.t i)) dl =
        match syrCheckDropLoopFast step d (compIterPM a b j (C.t i)) dl with
        | Sum.inl r => Sum.inl r
        | Sum.inr (cur', dl') => syrCheckDropLoopFast step d cur' dl' := rfl
    rw [hstep]
    have h1 := ih hj hdl hsh
    generalize syrCheckDropLoopFast step d (compIterPM a b j (C.t i)) dl = r at h1 ⊢
    rcases r with (b | ⟨cur', dl'⟩)
    · exact h1
    · cases h1 with
      | step_branch _ _ h =>
        rcases h with ⟨i', j', hj', hdl', hsh', rfl⟩
        exact ih hj' hdl' hsh'

/-- Soundness of fast `syrCheckDropFast` (`a = 3, b = 1` and all `a ≥ 5, b = ±1`). -/
theorem syrCheckDropFast_sound {a m stepDepth : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1 ∧ 5 ≤ a))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hchk : syrCheckDropFast a bPos m stepDepth (C.t i₀) = true) : False := by
  unfold syrCheckDropFast at hchk
  have h1 := syrCheckDropLoopFast_sound C i₀ (syrStepDropFast a bPos (C.t i₀))
    (fun i j dl hj hdl hsh =>
      syrStepDropFast_sound ha ha_odd hb C i₀ hmin (i := i) (j := j) (dl := dl) hj hdl hsh)
    stepDepth (i := i₀) (j := 0) (dl := m) (C.hk_pos i₀) C.hm (shiftIdx_m C.hm i₀)
  rw [compIterPM_zero] at h1
  generalize syrCheckDropLoopFast (syrStepDropFast a bPos (C.t i₀)) stepDepth (C.t i₀) m = r at hchk h1
  rcases r with (b | p)
  · cases b
    · simp at hchk
    · cases h1
  · simp at hchk

private theorem checkOddTreeFast_mem {a m stepDepth : ℕ} {bPos skip3 : Bool} :
    ∀ (d start count x : ℕ),
      count ≤ 2 ^ d →
      checkOddTreeFast a bPos skip3 m stepDepth d start count = true →
      start % 2 = 1 → x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) →
      start ≤ x → x < start + 2 * count →
      syrCheckDropFast a bPos m stepDepth x = true := by
  intro d
  induction d with
  | zero =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hlo hhi
    have hc1 : count = 1 := by omega
    have hx : x = start := by omega
    subst hc1; subst hx
    simp only [checkOddTreeFast, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hchk
    rcases hsk with rfl | hndvd
    · simpa using hchk
    · have hf : decide (x % 3 = 0) = false :=
        decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
      exact hchk
  | succ d ih =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hlo hhi
    simp only [checkOddTreeFast] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hx : x = start := by omega
      subst hceq; subst hx
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hchk
      rcases hsk with rfl | hndvd
      · simpa using hchk
      · have hf : decide (x % 3 = 0) = false :=
          decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
        simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hx_lt : x < start + 2 * half
      · exact ih start half x (by omega) hchk.1 hs_odd hx_odd hsk hlo hx_lt
      · exact ih (start + 2 * half) (count - half) x (by omega) hchk.2
          (by omega) hx_odd hsk (by omega) (by omega)

private theorem oddDropFast_step {a m stepDepth d lo cnt hi : ℕ} {bPos skip3 : Bool}
    (hcnt : cnt ≤ 2 ^ d) (hlo_odd : lo % 2 = 1)
    (hchk : checkOddTreeFast a bPos skip3 m stepDepth d lo cnt = true)
    (hrest : ∀ x, x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) → lo + 2 * cnt ≤ x → x < hi →
      syrCheckDropFast a bPos m stepDepth x = true)
    (x : ℕ) (hx_odd : x % 2 = 1) (hsk : skip3 = false ∨ ¬ (3 ∣ x)) (hlo : lo ≤ x) (hhi : x < hi) :
    syrCheckDropFast a bPos m stepDepth x = true := by
  by_cases hx : x < lo + 2 * cnt
  · exact checkOddTreeFast_mem d lo cnt x hcnt hchk hlo_odd hx_odd hsk hlo hx
  · exact hrest x hx_odd hsk (by omega) hhi

private theorem fp_ratio_9 :
    ((3169925001442 : ℝ) / (FP_SCALE : ℝ)) < Real.log 9 / Real.log 2 ∧
      Real.log 9 / Real.log 2 < ((3169925001443 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log9_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_11 :
    ((3459431618637 : ℝ) / (FP_SCALE : ℝ)) < Real.log 11 / Real.log 2 ∧
      Real.log 11 / Real.log 2 < ((3459431618638 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log11_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_13 :
    ((3700439718141 : ℝ) / (FP_SCALE : ℝ)) < Real.log 13 / Real.log 2 ∧
      Real.log 13 / Real.log 2 < ((3700439718142 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log13_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_17 :
    ((4087462841250 : ℝ) / (FP_SCALE : ℝ)) < Real.log 17 / Real.log 2 ∧
      Real.log 17 / Real.log 2 < ((4087462841251 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log17_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_25 :
    ((4643856189774 : ℝ) / (FP_SCALE : ℝ)) < Real.log 25 / Real.log 2 ∧
      Real.log 25 / Real.log 2 < ((4643856189775 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log25_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_27 :
    ((4754887502163 : ℝ) / (FP_SCALE : ℝ)) < Real.log 27 / Real.log 2 ∧
      Real.log 27 / Real.log 2 < ((4754887502164 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log27_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_29 :
    ((4857980995127 : ℝ) / (FP_SCALE : ℝ)) < Real.log 29 / Real.log 2 ∧
      Real.log 29 / Real.log 2 < ((4857980995128 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log29_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_31 :
    ((4954196310386 : ℝ) / (FP_SCALE : ℝ)) < Real.log 31 / Real.log 2 ∧
      Real.log 31 / Real.log 2 < ((4954196310387 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log31_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_33 :
    ((5044394119358 : ℝ) / (FP_SCALE : ℝ)) < Real.log 33 / Real.log 2 ∧
      Real.log 33 / Real.log 2 < ((5044394119359 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log33_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

end SharedHelpers

/-! ## §1. `3x + 1`, `m = 9` ZERO-`N₀`-Sieve Complete Classification -/

section ThreeXPlusOneNineCycles

private theorem three_nine_D_lt :
    (∑ j ∈ Finset.range 9, (Real.log 3 / Real.log 2) ^ j) < (10620 : ℝ) / 100 := by
  have h2 := log2_45; have h3 := log3_45; unfold SCALE45 at h2 h3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth_lt : Real.log 3 / Real.log 2 <
      ((1098612288668110 : ℝ) / 693147180559945 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2lo := (log257_bounds_15).1
    have h3hi := (NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15).2
    push_cast at h2lo h3hi
    nlinarith
  have hsum_lt : (∑ j ∈ Finset.range 9, (Real.log 3 / Real.log 2) ^ j) ≤
      ∑ j ∈ Finset.range 9, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (le_of_lt hth_pos) (le_of_lt hth_lt) j
  have hnum : (∑ j ∈ Finset.range 9, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j) <
      (10620 : ℝ) / 100 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem three_plus_nine_K_le_16449 (C : AxbMCycle 3 1 9) : C.K ≤ 16449 := by
  by_contra hgt
  have hK : 16450 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_ge_two (Or.inl rfl) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog := lt_trans
    (SixCyclesAndSevenXFiveCyclesZeroPNT.three_K_mul_log2_lt_sum_geom_mul_log_u (Or.inl rfl) (by omega) C i₀)
    (mul_lt_mul_of_pos_right three_nine_D_lt hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (16450 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) hu2 (by omega) hKlog (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (9 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hgap.2.2.1] at hlf
    exact le_trans hlf (le_of_lt hgap.2.2.2)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (16450 : ℝ)) (by norm_num) 9 2 2 0 0 0 0 1 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (9 : ℕ)) (by norm_num) 0 0 0 4 4 1 1 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 9) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (10620 : ℝ) / 100) (K₀ := 16450)
    (logCm := 4 * Real.log 7 - (4 * Real.log 2 + Real.log 3 + Real.log 5))
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hKlog hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (16450 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem three_plus_nine_K_le_1728 (C : AxbMCycle 3 1 9) : C.K ≤ 1728 := by
  have hKmax := three_plus_nine_K_le_16449 C
  have hD := three_nine_D_lt
  obtain ⟨h2lo, h2hi, h3lo, h3hi, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log237_bounds_25
  obtain ⟨_, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi15⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi h3hi15
  have hK2309 : C.K ≤ 2309 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (9 : ℝ) * (16266 : ℕ) / ((2310 : ℕ) * ((254594 : ℝ) / 10000000000))) (by norm_num)
      6 4 0 4 0 0 1 0 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (9 : ℝ) * (15601 : ℕ) / ((2310 : ℕ) * ((181944 : ℝ) / 10000000000))) (by norm_num)
      18 0 4 0 0 0 0 2 (by norm_num)
    norm_num at hlogL hlogR
    exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (10620 : ℝ) / 100)
      (gL := (254594 : ℝ) / 10000000000) (gR := (181944 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 2310) (pL := 25781) (qL := 16266) (pR := 24727) (qR := 15601)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_frac
    (M := (9 : ℝ) * (665 : ℕ) / ((1729 : ℕ) * ((436540 : ℝ) / 10000000000))) (by norm_num)
    7 5 3 0 0 0 0 2 (by norm_num)
  have hlogR := log_le_of_smooth_frac
    (M := 1 + (9 : ℝ) * (2301 : ℕ) / ((1729 : ℕ) * ((8912766 : ℝ) / 10000000000))) (by norm_num)
    7 1 1 1 0 0 0 0 (by norm_num)
  norm_num at hlogL hlogR
  exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
    (D := (10620 : ℝ) / 100)
    (gL := (436540 : ℝ) / 10000000000) (gR := (8912766 : ℝ) / 10000000000)
    (by norm_num) hD (lo := 1729) (pL := 1054) (qL := 665) (pR := 3647) (qR := 2301)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem fpChk_3p_m9 :
    NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange
      1584962500721 1584962500722 (10 ^ 12) 1348818808 9 1728 11 = true := rfl

private theorem oddChk_3p_m9_0 : checkOddTreeFast 3 true true 9 6 9 3 512 = true := rfl
private theorem oddChk_3p_m9_1 : checkOddTreeFast 3 true true 9 6 9 1027 512 = true := rfl
private theorem oddChk_3p_m9_2 : checkOddTreeFast 3 true true 9 6 9 2051 512 = true := rfl
private theorem oddChk_3p_m9_3 : checkOddTreeFast 3 true true 9 6 9 3075 512 = true := rfl
private theorem oddChk_3p_m9_4 : checkOddTreeFast 3 true true 9 6 9 4099 512 = true := rfl
private theorem oddChk_3p_m9_5 : checkOddTreeFast 3 true true 9 6 9 5123 512 = true := rfl
private theorem oddChk_3p_m9_6 : checkOddTreeFast 3 true true 9 6 9 6147 512 = true := rfl
private theorem oddChk_3p_m9_7 : checkOddTreeFast 3 true true 9 6 9 7171 512 = true := rfl
private theorem oddChk_3p_m9_8 : checkOddTreeFast 3 true true 9 6 9 8195 512 = true := rfl
private theorem oddChk_3p_m9_9 : checkOddTreeFast 3 true true 9 6 8 9219 204 = true := rfl
private theorem oddChk_3p_m9_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 9627) :
    syrCheckDropFast 3 true 9 6 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChk_3p_m9_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  exact checkOddTreeFast_mem 8 9219 204 x9 (by decide) oddChk_3p_m9_9 (by decide) hx9 hs9 hlo9 (lt_of_lt_of_le hhi9 (by decide))

/-- **Record 1 (`three_x_plus_one_nine_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N₀`-sieve complete classification of positive `9`-cycles of `3x + 1`:
ONLY `9×{1}` (`∀ i, C.t i = 1`), hence ZERO primitive `9`-cycles! -/
theorem three_x_plus_one_nine_cycles_complete_zero_sieve (C : AxbMCycle 3 1 9) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_nine_K_le_1728 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (1 : ℝ) * (C.t i₀ : ℝ) := by
    have h := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_cast (Or.inl rfl) C i₀
    have hR : (C.u i₀ : ℝ) = (C.t i₀ : ℝ) + 1 := by exact_mod_cast h
    linarith
  rw [hu_eq] at hub
  obtain ⟨hL3, hU3, _, _, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap := NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange_sound
    1584962500721 1584962500722 (10 ^ 12) 1348818808 11 9 1728 fpChk_3p_m9 C.K C.m_le_K hK
  have ht := NineAndSevenXMinusHigherCyclesZeroPNT.t_min_lt_of_fpGap_plus
    (a := 3) (d := 1) (m := 9) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 9627)
    (L := 1584962500721) (U := 1584962500722) (M := 10 ^ 12) (C := 1348818808)
    (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3) (by simpa using hpos) (by simpa using hub)
    hgap (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChk_3p_m9_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (SixCyclesAndSevenXFiveCyclesZeroPNT.step_3p1_1 C i hi).2.2)
  exact ⟨hall, not_primitive_of_all_eq (by decide) C hall⟩

/-- Unconditional ZERO-`N₀`-sieve non-existence of primitive `9`-cycles of `3x + 1`. -/
theorem three_x_plus_one_no_primitive_nine_cycle_zero_sieve (C : AxbMCycle 3 1 9) :
    ¬ C.IsPrimitive :=
  (three_x_plus_one_nine_cycles_complete_zero_sieve C).2

/-- Direct lift to committed `MCycle 9`: EVERY `C : MCycle 9` satisfies `∀ i, C.x i = 1`,
`¬ Function.Injective C.x`, and `¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive`. -/
theorem mCycle_nine_all_one_zero_sieve (C : MCycle 9) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive := by
  have h := three_x_plus_one_nine_cycles_complete_zero_sieve
    (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C)
  have hx : ∀ i, C.x i = 1 := h.1
  refine ⟨hx, ?_, h.2⟩
  intro hinj
  have h01 : C.x ⟨0, by decide⟩ = C.x ⟨1, by decide⟩ := by rw [hx, hx]
  have heq := hinj h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

end ThreeXPlusOneNineCycles

/-! ## §2. `9x ± 1`, `m = 6` ZERO-PNT Complete Classification -/

section NineXOneSixCycles

private theorem nine_six_D :
    ∑ j ∈ Finset.range 6, (((2197224577336219382790490473845051409294981116 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((46712 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem nine_six_K_le_86099 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b 6) : C.K ≤ 86099 := by
  by_contra hgt
  have hK : 86100 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log9_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact nine_six_D)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (86100 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hD_bound
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have h2K_pos : 1 ≤ 2 * C.K := by have := C.K_pos; omega
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat (2 * C.K) C.S h2K_pos
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hlog9 : (C.K : ℝ) * Real.log (9 : ℕ) = ((2 * C.K : ℕ) : ℝ) * Real.log 3 := by
    push_cast; rw [NineAndSevenXMinusHigherCyclesZeroPNT.log_nine_eq_two_mul_log_three]; ring
  rw [hlog9] at hgap
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
    rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
      show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
  have h2_exp : (2 : ℝ) ^ (-(886 / 100 : ℝ)) = Real.exp (-(((886 : ℝ) / 100) * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hmul_rpow : ((2 * C.K : ℕ) : ℝ) ^ (-(886 / 100 : ℝ)) =
      (2 : ℝ) ^ (-(886 / 100 : ℝ)) * (C.K : ℝ) ^ (-(886 / 100 : ℝ)) := by
    push_cast; exact Real.mul_rpow (by positivity) (le_of_lt hK_pos)
  rw [hmul_rpow, h10_exp, h2_exp, Real.rpow_neg (le_of_lt hK_pos), ← mul_assoc,
    ← Real.exp_add, ← div_eq_mul_inv] at hlf
  have hrew : -(8 * Real.log 10) + -((886 : ℝ) / 100 * Real.log 2) =
      -(8 * Real.log 10 + (886 : ℝ) / 100 * Real.log 2) := by ring
  rw [hrew] at hlf
  have hbound := le_trans hlf (le_of_lt hgap)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (86100 : ℝ)) (by norm_num) 0 2 5 2 4 0 0 0 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (6 : ℕ)) (by norm_num) 0 0 0 4 3 2 1 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 6) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2) (B := 886 / 100)
    (D := (46712 : ℝ) / 100) (K₀ := 86100)
    (logCm := 4 * Real.log 7 - (3 * Real.log 2 + 2 * Real.log 3 + Real.log 5))
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hD_bound hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (86100 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem fareyChk_9_m6 :
    checkFareyChain 6 46712 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2197224577336219382790490473845051409294981114 2197224577336219382790490473845051409294981116 86099 8408
      [(10861, 176251, 55601, 251486, 79335, 93, 91),
       (8409, 25781, 8133, 23673, 7468, 72, 66)] = true := rfl

private theorem nine_six_Kprime_le_8408 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b 6) (i₀ : Fin 6) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 8408 := by
  have hKmax := nine_six_K_le_86099 hb C
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log9_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact nine_six_D)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log9_45 hD_bound
    [(10861, 176251, 55601, 251486, 79335, 93, 91),
     (8409, 25781, 8133, 23673, 7468, 72, 66)]
    86099 8408 fareyChk_9_m6 (Nat.div_le_of_le_mul (calc C.K ≤ 86099 := hKmax
      _ ≤ Nat.gcd C.S C.K * 86099 := Nat.le_mul_of_pos_left 86099
          (Nat.gcd_pos_of_pos_right C.S C.K_pos)))

private theorem fpChkP_9_m6_0 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 1 1024 = true := rfl
private theorem fpChkP_9_m6_1 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 1025 1024 = true := rfl
private theorem fpChkP_9_m6_2 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 2049 1024 = true := rfl
private theorem fpChkP_9_m6_3 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 3073 1024 = true := rfl
private theorem fpChkP_9_m6_4 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 4097 1024 = true := rfl
private theorem fpChkP_9_m6_5 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 5121 1024 = true := rfl
private theorem fpChkP_9_m6_6 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 6145 1024 = true := rfl
private theorem fpChkP_9_m6_7 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 10 7169 1024 = true := rfl
private theorem fpChkP_9_m6_8 : checkFPPlusTree 6 3169925001442 3169925001443 89223676 8 8193 216 = true := rfl
private theorem fpChkP_9_m6_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8408) :
    fpGapOkPlus 6 3169925001442 3169925001443 89223676 k := by
  refine fpPlus_step (by decide) fpChkP_9_m6_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_9_m6_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_9_m6_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_9_m6_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_9_m6_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_9_m6_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_9_m6_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_9_m6_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  exact checkFPPlusTree_mem_local 8 8193 216 k8 (by decide) fpChkP_9_m6_8 hlo8 (Nat.lt_of_le_of_lt hhi8 (by decide))
private theorem oddChkP_9_m6_0 : checkOddTreeFast 9 true true 6 5 9 1 512 = true := rfl
private theorem oddChkP_9_m6_1 : checkOddTreeFast 9 true true 6 5 9 1025 512 = true := rfl
private theorem oddChkP_9_m6_2 : checkOddTreeFast 9 true true 6 5 9 2049 512 = true := rfl
private theorem oddChkP_9_m6_3 : checkOddTreeFast 9 true true 6 5 9 3073 512 = true := rfl
private theorem oddChkP_9_m6_4 : checkOddTreeFast 9 true true 6 5 9 4097 512 = true := rfl
private theorem oddChkP_9_m6_5 : checkOddTreeFast 9 true true 6 5 9 5121 512 = true := rfl
private theorem oddChkP_9_m6_6 : checkOddTreeFast 9 true true 6 5 9 6145 512 = true := rfl
private theorem oddChkP_9_m6_7 : checkOddTreeFast 9 true true 6 5 9 7169 512 = true := rfl
private theorem oddChkP_9_m6_8 : checkOddTreeFast 9 true true 6 5 9 8193 512 = true := rfl
private theorem oddChkP_9_m6_9 : checkOddTreeFast 9 true true 6 5 9 9217 512 = true := rfl
private theorem oddChkP_9_m6_10 : checkOddTreeFast 9 true true 6 5 9 10241 512 = true := rfl
private theorem oddChkP_9_m6_11 : checkOddTreeFast 9 true true 6 5 9 11265 512 = true := rfl
private theorem oddChkP_9_m6_12 : checkOddTreeFast 9 true true 6 5 9 12289 512 = true := rfl
private theorem oddChkP_9_m6_13 : checkOddTreeFast 9 true true 6 5 9 13313 274 = true := rfl
private theorem oddChkP_9_m6_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 13860) :
    syrCheckDropFast 9 true 6 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkP_9_m6_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  exact checkOddTreeFast_mem 9 13313 274 x13 (by decide) oddChkP_9_m6_13 (by decide) hx13 hs13 hlo13 (lt_of_lt_of_le hhi13 (by decide))
private theorem fpChkM_9_m6_0 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 1 1024 = true := rfl
private theorem fpChkM_9_m6_1 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 1025 1024 = true := rfl
private theorem fpChkM_9_m6_2 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 2049 1024 = true := rfl
private theorem fpChkM_9_m6_3 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 3073 1024 = true := rfl
private theorem fpChkM_9_m6_4 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 4097 1024 = true := rfl
private theorem fpChkM_9_m6_5 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 5121 1024 = true := rfl
private theorem fpChkM_9_m6_6 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 6145 1024 = true := rfl
private theorem fpChkM_9_m6_7 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 10 7169 1024 = true := rfl
private theorem fpChkM_9_m6_8 : checkFPMinusTree 6 3169925001442 3169925001443 36727786 8 8193 216 = true := rfl
private theorem fpChkM_9_m6_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8408) :
    fpGapOkMinus 6 3169925001442 3169925001443 36727786 k := by
  refine fpMinus_step (by decide) fpChkM_9_m6_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_9_m6_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_9_m6_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_9_m6_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_9_m6_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_9_m6_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_9_m6_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_9_m6_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  exact checkFPMinusTree_mem_local 8 8193 216 k8 (by decide) fpChkM_9_m6_8 hlo8 (Nat.lt_of_le_of_lt hhi8 (by decide))
private theorem oddChkM_9_m6_0 : checkOddTreeFast 9 false true 6 6 9 3 512 = true := rfl
private theorem oddChkM_9_m6_1 : checkOddTreeFast 9 false true 6 6 9 1027 512 = true := rfl
private theorem oddChkM_9_m6_2 : checkOddTreeFast 9 false true 6 6 9 2051 512 = true := rfl
private theorem oddChkM_9_m6_3 : checkOddTreeFast 9 false true 6 6 9 3075 512 = true := rfl
private theorem oddChkM_9_m6_4 : checkOddTreeFast 9 false true 6 6 9 4099 512 = true := rfl
private theorem oddChkM_9_m6_5 : checkOddTreeFast 9 false true 6 6 9 5123 512 = true := rfl
private theorem oddChkM_9_m6_6 : checkOddTreeFast 9 false true 6 6 9 6147 512 = true := rfl
private theorem oddChkM_9_m6_7 : checkOddTreeFast 9 false true 6 6 9 7171 512 = true := rfl
private theorem oddChkM_9_m6_8 : checkOddTreeFast 9 false true 6 6 9 8195 512 = true := rfl
private theorem oddChkM_9_m6_9 : checkOddTreeFast 9 false true 6 6 9 9219 512 = true := rfl
private theorem oddChkM_9_m6_10 : checkOddTreeFast 9 false true 6 6 9 10243 512 = true := rfl
private theorem oddChkM_9_m6_11 : checkOddTreeFast 9 false true 6 6 9 11267 512 = true := rfl
private theorem oddChkM_9_m6_12 : checkOddTreeFast 9 false true 6 6 9 12291 512 = true := rfl
private theorem oddChkM_9_m6_13 : checkOddTreeFast 9 false true 6 6 9 13315 512 = true := rfl
private theorem oddChkM_9_m6_14 : checkOddTreeFast 9 false true 6 6 9 14339 512 = true := rfl
private theorem oddChkM_9_m6_15 : checkOddTreeFast 9 false true 6 6 9 15363 512 = true := rfl
private theorem oddChkM_9_m6_16 : checkOddTreeFast 9 false true 6 6 9 16387 512 = true := rfl
private theorem oddChkM_9_m6_17 : checkOddTreeFast 9 false true 6 6 9 17411 512 = true := rfl
private theorem oddChkM_9_m6_18 : checkOddTreeFast 9 false true 6 6 9 18435 512 = true := rfl
private theorem oddChkM_9_m6_19 : checkOddTreeFast 9 false true 6 6 9 19459 512 = true := rfl
private theorem oddChkM_9_m6_20 : checkOddTreeFast 9 false true 6 6 9 20483 512 = true := rfl
private theorem oddChkM_9_m6_21 : checkOddTreeFast 9 false true 6 6 9 21507 512 = true := rfl
private theorem oddChkM_9_m6_22 : checkOddTreeFast 9 false true 6 6 9 22531 512 = true := rfl
private theorem oddChkM_9_m6_23 : checkOddTreeFast 9 false true 6 6 9 23555 512 = true := rfl
private theorem oddChkM_9_m6_24 : checkOddTreeFast 9 false true 6 6 9 24579 512 = true := rfl
private theorem oddChkM_9_m6_25 : checkOddTreeFast 9 false true 6 6 9 25603 512 = true := rfl
private theorem oddChkM_9_m6_26 : checkOddTreeFast 9 false true 6 6 9 26627 512 = true := rfl
private theorem oddChkM_9_m6_27 : checkOddTreeFast 9 false true 6 6 9 27651 512 = true := rfl
private theorem oddChkM_9_m6_28 : checkOddTreeFast 9 false true 6 6 9 28675 512 = true := rfl
private theorem oddChkM_9_m6_29 : checkOddTreeFast 9 false true 6 6 9 29699 512 = true := rfl
private theorem oddChkM_9_m6_30 : checkOddTreeFast 9 false true 6 6 9 30723 512 = true := rfl
private theorem oddChkM_9_m6_31 : checkOddTreeFast 9 false true 6 6 9 31747 512 = true := rfl
private theorem oddChkM_9_m6_32 : checkOddTreeFast 9 false true 6 6 9 32771 450 = true := rfl
private theorem oddChkM_9_m6_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 33670) :
    syrCheckDropFast 9 false 6 6 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFast_step (by decide) (by decide) oddChkM_9_m6_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  exact checkOddTreeFast_mem 9 32771 450 x32 (by decide) oddChkM_9_m6_32 (by decide) hx32 hs32 hlo32 (lt_of_lt_of_le hhi32 (by decide))

/-- **Record 2A (`nine_x_plus_one_no_six_cycle`)**:
There are **ZERO (`∅`)** positive `6`-cycles of `9x + 1` in all of `ℕ⁺`! -/
theorem nine_x_plus_one_no_six_cycle (C : AxbMCycle 9 1 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nine_six_Kprime_le_8408 (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_9_m6_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 89223676) (Tcert := 13860) (by omega) (by decide) C i₀ hmin
    fp_ratio_9 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_9_m6_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

/-- **Record 2B (`nine_x_minus_one_six_cycles_complete`)**:
Every positive `6`-cycle of `9x - 1` satisfies `∀ i, C.t i = 1` (`6×{1}` only), hence ZERO primitive `6`-cycles! -/
theorem nine_x_minus_one_six_cycles_complete (C : AxbMCycle 9 (-1) 6) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nine_six_Kprime_le_8408 (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_9_m6_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 36727786) (Tcert := 33670) (by omega) (by decide) C i₀ hmin
    fp_ratio_9 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
    exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_9_m6_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 3) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

/-- Unconditional ZERO-PNT non-existence of primitive `6`-cycles of `9x - 1`. -/
theorem nine_x_minus_one_no_primitive_six_cycle (C : AxbMCycle 9 (-1) 6) :
    ¬ C.IsPrimitive :=
  (nine_x_minus_one_six_cycles_complete C).2

end NineXOneSixCycles

/-! ## §3. Higher Route-C Records (`11x ± 1 m = 6`, `13x ± 1 m = 6`, `17x ± 1 m = 5`) -/

section HigherRouteCSixAndFiveCycles

private theorem eleven_six_D :
    ∑ j ∈ Finset.range 6, (((2397895272798370544061943577965129299821706857 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((69654 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eleven_six :
    checkFareyChain 6 69654 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 52 - 1) 12015
      [(65824, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 359, 378),
       (15324, 57091, 16503, 188072, 54365, 88, 77),
       (12016, 40292, 11647, 16799, 4856, 69, 64)] = true := rfl

private theorem eleven_six_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 6) (i₀ : Fin 6) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 12015 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log11_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eleven_six_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 11) (m := 6) (Dnum := 69654) (E := 52)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log11_45 hD_bound
    [(65824, 14201015305814581, 4105014022912959, 6232792196884418, 1801680993867881, 359, 378),
       (15324, 57091, 16503, 188072, 54365, 88, 77),
       (12016, 40292, 11647, 16799, 4856, 69, 64)] (2 ^ 52 - 1) 12015 fareyChk_eleven_six (by omega)

private theorem fpChkP_eleven_six_0 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 1 1024 = true := rfl
private theorem fpChkP_eleven_six_1 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 1025 1024 = true := rfl
private theorem fpChkP_eleven_six_2 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 2049 1024 = true := rfl
private theorem fpChkP_eleven_six_3 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 3073 1024 = true := rfl
private theorem fpChkP_eleven_six_4 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 4097 1024 = true := rfl
private theorem fpChkP_eleven_six_5 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 5121 1024 = true := rfl
private theorem fpChkP_eleven_six_6 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 6145 1024 = true := rfl
private theorem fpChkP_eleven_six_7 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 7169 1024 = true := rfl
private theorem fpChkP_eleven_six_8 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 8193 1024 = true := rfl
private theorem fpChkP_eleven_six_9 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 9217 1024 = true := rfl
private theorem fpChkP_eleven_six_10 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 10241 1024 = true := rfl
private theorem fpChkP_eleven_six_11 : checkFPPlusTree 6 3459431618637 3459431618638 59893872 10 11265 751 = true := rfl
private theorem fpChkP_eleven_six_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 12015) :
    fpGapOkPlus 6 3459431618637 3459431618638 59893872 k := by
  refine fpPlus_step (by decide) fpChkP_eleven_six_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_eleven_six_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_eleven_six_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_eleven_six_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_eleven_six_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_eleven_six_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_eleven_six_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_eleven_six_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_eleven_six_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_eleven_six_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_eleven_six_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPPlusTree_mem_local 10 11265 751 k11 (by decide) fpChkP_eleven_six_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkP_eleven_six_0 : checkOddTreeFast 11 true false 6 5 9 1 512 = true := rfl
private theorem oddChkP_eleven_six_1 : checkOddTreeFast 11 true false 6 5 9 1025 512 = true := rfl
private theorem oddChkP_eleven_six_2 : checkOddTreeFast 11 true false 6 5 9 2049 512 = true := rfl
private theorem oddChkP_eleven_six_3 : checkOddTreeFast 11 true false 6 5 9 3073 512 = true := rfl
private theorem oddChkP_eleven_six_4 : checkOddTreeFast 11 true false 6 5 9 4097 512 = true := rfl
private theorem oddChkP_eleven_six_5 : checkOddTreeFast 11 true false 6 5 9 5121 512 = true := rfl
private theorem oddChkP_eleven_six_6 : checkOddTreeFast 11 true false 6 5 9 6145 512 = true := rfl
private theorem oddChkP_eleven_six_7 : checkOddTreeFast 11 true false 6 5 9 7169 512 = true := rfl
private theorem oddChkP_eleven_six_8 : checkOddTreeFast 11 true false 6 5 9 8193 512 = true := rfl
private theorem oddChkP_eleven_six_9 : checkOddTreeFast 11 true false 6 5 9 9217 512 = true := rfl
private theorem oddChkP_eleven_six_10 : checkOddTreeFast 11 true false 6 5 9 10241 512 = true := rfl
private theorem oddChkP_eleven_six_11 : checkOddTreeFast 11 true false 6 5 9 11265 512 = true := rfl
private theorem oddChkP_eleven_six_12 : checkOddTreeFast 11 true false 6 5 9 12289 512 = true := rfl
private theorem oddChkP_eleven_six_13 : checkOddTreeFast 11 true false 6 5 9 13313 512 = true := rfl
private theorem oddChkP_eleven_six_14 : checkOddTreeFast 11 true false 6 5 9 14337 512 = true := rfl
private theorem oddChkP_eleven_six_15 : checkOddTreeFast 11 true false 6 5 9 15361 349 = true := rfl
private theorem oddChkP_eleven_six_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 16059) :
    syrCheckDropFast 11 true 6 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFast_step (by decide) (by decide) oddChkP_eleven_six_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  exact checkOddTreeFast_mem 9 15361 349 x15 (by decide) oddChkP_eleven_six_15 (by decide) hx15 hs15 hlo15 (lt_of_lt_of_le hhi15 (by decide))

/-- **11x + 1, m = 6: EMPTY (False)** -/
theorem eleven_x_plus_one_no_six_cycle (C : AxbMCycle 11 1 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eleven_six_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eleven_six_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 59893872) (Tcert := 16059) (by omega) (by decide) C i₀ hmin
    fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eleven_six_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eleven_six_0 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 1 1024 = true := rfl
private theorem fpChkM_eleven_six_1 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 1025 1024 = true := rfl
private theorem fpChkM_eleven_six_2 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 2049 1024 = true := rfl
private theorem fpChkM_eleven_six_3 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 3073 1024 = true := rfl
private theorem fpChkM_eleven_six_4 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 4097 1024 = true := rfl
private theorem fpChkM_eleven_six_5 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 5121 1024 = true := rfl
private theorem fpChkM_eleven_six_6 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 6145 1024 = true := rfl
private theorem fpChkM_eleven_six_7 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 7169 1024 = true := rfl
private theorem fpChkM_eleven_six_8 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 8193 1024 = true := rfl
private theorem fpChkM_eleven_six_9 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 9217 1024 = true := rfl
private theorem fpChkM_eleven_six_10 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 10241 1024 = true := rfl
private theorem fpChkM_eleven_six_11 : checkFPMinusTree 6 3459431618637 3459431618638 62265139 10 11265 751 = true := rfl
private theorem fpChkM_eleven_six_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 12015) :
    fpGapOkMinus 6 3459431618637 3459431618638 62265139 k := by
  refine fpMinus_step (by decide) fpChkM_eleven_six_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_eleven_six_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_eleven_six_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_eleven_six_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_eleven_six_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_eleven_six_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_eleven_six_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_eleven_six_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_eleven_six_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_eleven_six_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_eleven_six_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPMinusTree_mem_local 10 11265 751 k11 (by decide) fpChkM_eleven_six_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkM_eleven_six_0 : checkOddTreeFast 11 false false 6 5 9 1 512 = true := rfl
private theorem oddChkM_eleven_six_1 : checkOddTreeFast 11 false false 6 5 9 1025 512 = true := rfl
private theorem oddChkM_eleven_six_2 : checkOddTreeFast 11 false false 6 5 9 2049 512 = true := rfl
private theorem oddChkM_eleven_six_3 : checkOddTreeFast 11 false false 6 5 9 3073 512 = true := rfl
private theorem oddChkM_eleven_six_4 : checkOddTreeFast 11 false false 6 5 9 4097 512 = true := rfl
private theorem oddChkM_eleven_six_5 : checkOddTreeFast 11 false false 6 5 9 5121 512 = true := rfl
private theorem oddChkM_eleven_six_6 : checkOddTreeFast 11 false false 6 5 9 6145 512 = true := rfl
private theorem oddChkM_eleven_six_7 : checkOddTreeFast 11 false false 6 5 9 7169 512 = true := rfl
private theorem oddChkM_eleven_six_8 : checkOddTreeFast 11 false false 6 5 9 8193 512 = true := rfl
private theorem oddChkM_eleven_six_9 : checkOddTreeFast 11 false false 6 5 9 9217 512 = true := rfl
private theorem oddChkM_eleven_six_10 : checkOddTreeFast 11 false false 6 5 9 10241 512 = true := rfl
private theorem oddChkM_eleven_six_11 : checkOddTreeFast 11 false false 6 5 9 11265 512 = true := rfl
private theorem oddChkM_eleven_six_12 : checkOddTreeFast 11 false false 6 5 9 12289 512 = true := rfl
private theorem oddChkM_eleven_six_13 : checkOddTreeFast 11 false false 6 5 9 13313 512 = true := rfl
private theorem oddChkM_eleven_six_14 : checkOddTreeFast 11 false false 6 5 9 14337 512 = true := rfl
private theorem oddChkM_eleven_six_15 : checkOddTreeFast 11 false false 6 5 6 15361 43 = true := rfl
private theorem oddChkM_eleven_six_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 15447) :
    syrCheckDropFast 11 false 6 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFast_step (by decide) (by decide) oddChkM_eleven_six_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  exact checkOddTreeFast_mem 6 15361 43 x15 (by decide) oddChkM_eleven_six_15 (by decide) hx15 hs15 hlo15 (lt_of_lt_of_le hhi15 (by decide))

/-- **11x - 1, m = 6: EMPTY (False)** -/
theorem eleven_x_minus_one_no_six_cycle (C : AxbMCycle 11 (-1) 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eleven_six_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eleven_six_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 62265139) (Tcert := 15447) (by omega) (by decide) C i₀ hmin
    fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eleven_six_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirteen_six_D :
    ∑ j ∈ Finset.range 6, (((2564949357461536736053487441565318604805267948 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((95043 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirteen_six :
    checkFareyChain 6 95043 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 52 - 1) 16485
      [(85777, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 358, 361),
       (25900, 201130, 54353, 221327, 59811, 109, 81),
       (16486, 79948, 21605, 20197, 5458, 67, 69)] = true := rfl

private theorem thirteen_six_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 6) (i₀ : Fin 6) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 16485 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log13_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirteen_six_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 13) (m := 6) (Dnum := 95043) (E := 52)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log13_45 hD_bound
    [(85777, 11180674623207347, 3021444875427922, 6337846637785233, 1712727978438475, 358, 361),
       (25900, 201130, 54353, 221327, 59811, 109, 81),
       (16486, 79948, 21605, 20197, 5458, 67, 69)] (2 ^ 52 - 1) 16485 fareyChk_thirteen_six (by omega)

private theorem fpChkP_thirteen_six_0 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 1 1024 = true := rfl
private theorem fpChkP_thirteen_six_1 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 1025 1024 = true := rfl
private theorem fpChkP_thirteen_six_2 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 2049 1024 = true := rfl
private theorem fpChkP_thirteen_six_3 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 3073 1024 = true := rfl
private theorem fpChkP_thirteen_six_4 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 4097 1024 = true := rfl
private theorem fpChkP_thirteen_six_5 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 5121 1024 = true := rfl
private theorem fpChkP_thirteen_six_6 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 6145 1024 = true := rfl
private theorem fpChkP_thirteen_six_7 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 7169 1024 = true := rfl
private theorem fpChkP_thirteen_six_8 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 8193 1024 = true := rfl
private theorem fpChkP_thirteen_six_9 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 9217 1024 = true := rfl
private theorem fpChkP_thirteen_six_10 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 10241 1024 = true := rfl
private theorem fpChkP_thirteen_six_11 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 11265 1024 = true := rfl
private theorem fpChkP_thirteen_six_12 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 12289 1024 = true := rfl
private theorem fpChkP_thirteen_six_13 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 13313 1024 = true := rfl
private theorem fpChkP_thirteen_six_14 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 14337 1024 = true := rfl
private theorem fpChkP_thirteen_six_15 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 10 15361 1024 = true := rfl
private theorem fpChkP_thirteen_six_16 : checkFPPlusTree 6 3700439718141 3700439718142 18380964 7 16385 101 = true := rfl
private theorem fpChkP_thirteen_six_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 16485) :
    fpGapOkPlus 6 3700439718141 3700439718142 18380964 k := by
  refine fpPlus_step (by decide) fpChkP_thirteen_six_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirteen_six_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_thirteen_six_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_thirteen_six_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_thirteen_six_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_thirteen_six_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_thirteen_six_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_thirteen_six_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_thirteen_six_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_thirteen_six_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_thirteen_six_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_thirteen_six_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_thirteen_six_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_thirteen_six_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_thirteen_six_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_thirteen_six_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  exact checkFPPlusTree_mem_local 7 16385 101 k16 (by decide) fpChkP_thirteen_six_16 hlo16 (Nat.lt_of_le_of_lt hhi16 (by decide))

private theorem oddChkP_thirteen_six_0 : checkOddTreeFast 13 true false 6 6 9 1 512 = true := rfl
private theorem oddChkP_thirteen_six_1 : checkOddTreeFast 13 true false 6 6 9 1025 512 = true := rfl
private theorem oddChkP_thirteen_six_2 : checkOddTreeFast 13 true false 6 6 9 2049 512 = true := rfl
private theorem oddChkP_thirteen_six_3 : checkOddTreeFast 13 true false 6 6 9 3073 512 = true := rfl
private theorem oddChkP_thirteen_six_4 : checkOddTreeFast 13 true false 6 6 9 4097 512 = true := rfl
private theorem oddChkP_thirteen_six_5 : checkOddTreeFast 13 true false 6 6 9 5121 512 = true := rfl
private theorem oddChkP_thirteen_six_6 : checkOddTreeFast 13 true false 6 6 9 6145 512 = true := rfl
private theorem oddChkP_thirteen_six_7 : checkOddTreeFast 13 true false 6 6 9 7169 512 = true := rfl
private theorem oddChkP_thirteen_six_8 : checkOddTreeFast 13 true false 6 6 9 8193 512 = true := rfl
private theorem oddChkP_thirteen_six_9 : checkOddTreeFast 13 true false 6 6 9 9217 512 = true := rfl
private theorem oddChkP_thirteen_six_10 : checkOddTreeFast 13 true false 6 6 9 10241 512 = true := rfl
private theorem oddChkP_thirteen_six_11 : checkOddTreeFast 13 true false 6 6 9 11265 512 = true := rfl
private theorem oddChkP_thirteen_six_12 : checkOddTreeFast 13 true false 6 6 9 12289 512 = true := rfl
private theorem oddChkP_thirteen_six_13 : checkOddTreeFast 13 true false 6 6 9 13313 512 = true := rfl
private theorem oddChkP_thirteen_six_14 : checkOddTreeFast 13 true false 6 6 9 14337 512 = true := rfl
private theorem oddChkP_thirteen_six_15 : checkOddTreeFast 13 true false 6 6 9 15361 512 = true := rfl
private theorem oddChkP_thirteen_six_16 : checkOddTreeFast 13 true false 6 6 9 16385 512 = true := rfl
private theorem oddChkP_thirteen_six_17 : checkOddTreeFast 13 true false 6 6 9 17409 512 = true := rfl
private theorem oddChkP_thirteen_six_18 : checkOddTreeFast 13 true false 6 6 9 18433 512 = true := rfl
private theorem oddChkP_thirteen_six_19 : checkOddTreeFast 13 true false 6 6 9 19457 512 = true := rfl
private theorem oddChkP_thirteen_six_20 : checkOddTreeFast 13 true false 6 6 9 20481 512 = true := rfl
private theorem oddChkP_thirteen_six_21 : checkOddTreeFast 13 true false 6 6 9 21505 512 = true := rfl
private theorem oddChkP_thirteen_six_22 : checkOddTreeFast 13 true false 6 6 9 22529 512 = true := rfl
private theorem oddChkP_thirteen_six_23 : checkOddTreeFast 13 true false 6 6 9 23553 512 = true := rfl
private theorem oddChkP_thirteen_six_24 : checkOddTreeFast 13 true false 6 6 9 24577 512 = true := rfl
private theorem oddChkP_thirteen_six_25 : checkOddTreeFast 13 true false 6 6 9 25601 512 = true := rfl
private theorem oddChkP_thirteen_six_26 : checkOddTreeFast 13 true false 6 6 9 26625 512 = true := rfl
private theorem oddChkP_thirteen_six_27 : checkOddTreeFast 13 true false 6 6 9 27649 512 = true := rfl
private theorem oddChkP_thirteen_six_28 : checkOddTreeFast 13 true false 6 6 9 28673 512 = true := rfl
private theorem oddChkP_thirteen_six_29 : checkOddTreeFast 13 true false 6 6 9 29697 512 = true := rfl
private theorem oddChkP_thirteen_six_30 : checkOddTreeFast 13 true false 6 6 9 30721 512 = true := rfl
private theorem oddChkP_thirteen_six_31 : checkOddTreeFast 13 true false 6 6 9 31745 512 = true := rfl
private theorem oddChkP_thirteen_six_32 : checkOddTreeFast 13 true false 6 6 9 32769 512 = true := rfl
private theorem oddChkP_thirteen_six_33 : checkOddTreeFast 13 true false 6 6 9 33793 512 = true := rfl
private theorem oddChkP_thirteen_six_34 : checkOddTreeFast 13 true false 6 6 9 34817 512 = true := rfl
private theorem oddChkP_thirteen_six_35 : checkOddTreeFast 13 true false 6 6 9 35841 512 = true := rfl
private theorem oddChkP_thirteen_six_36 : checkOddTreeFast 13 true false 6 6 9 36865 512 = true := rfl
private theorem oddChkP_thirteen_six_37 : checkOddTreeFast 13 true false 6 6 9 37889 512 = true := rfl
private theorem oddChkP_thirteen_six_38 : checkOddTreeFast 13 true false 6 6 9 38913 512 = true := rfl
private theorem oddChkP_thirteen_six_39 : checkOddTreeFast 13 true false 6 6 9 39937 512 = true := rfl
private theorem oddChkP_thirteen_six_40 : checkOddTreeFast 13 true false 6 6 9 40961 512 = true := rfl
private theorem oddChkP_thirteen_six_41 : checkOddTreeFast 13 true false 6 6 9 41985 414 = true := rfl
private theorem oddChkP_thirteen_six_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 42812) :
    syrCheckDropFast 13 true 6 6 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFast_step (by decide) (by decide) oddChkP_thirteen_six_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  exact checkOddTreeFast_mem 9 41985 414 x41 (by decide) oddChkP_thirteen_six_41 (by decide) hx41 hs41 hlo41 (lt_of_lt_of_le hhi41 (by decide))

/-- **13x + 1, m = 6: EMPTY (False, stepDepth = 6)** -/
theorem thirteen_x_plus_one_no_six_cycle (C : AxbMCycle 13 1 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirteen_six_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirteen_six_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 18380964) (Tcert := 42812) (by omega) (by decide) C i₀ hmin
    fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirteen_six_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirteen_six_0 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 1 1024 = true := rfl
private theorem fpChkM_thirteen_six_1 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 1025 1024 = true := rfl
private theorem fpChkM_thirteen_six_2 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 2049 1024 = true := rfl
private theorem fpChkM_thirteen_six_3 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 3073 1024 = true := rfl
private theorem fpChkM_thirteen_six_4 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 4097 1024 = true := rfl
private theorem fpChkM_thirteen_six_5 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 5121 1024 = true := rfl
private theorem fpChkM_thirteen_six_6 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 6145 1024 = true := rfl
private theorem fpChkM_thirteen_six_7 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 7169 1024 = true := rfl
private theorem fpChkM_thirteen_six_8 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 8193 1024 = true := rfl
private theorem fpChkM_thirteen_six_9 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 9217 1024 = true := rfl
private theorem fpChkM_thirteen_six_10 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 10241 1024 = true := rfl
private theorem fpChkM_thirteen_six_11 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 11265 1024 = true := rfl
private theorem fpChkM_thirteen_six_12 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 12289 1024 = true := rfl
private theorem fpChkM_thirteen_six_13 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 13313 1024 = true := rfl
private theorem fpChkM_thirteen_six_14 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 14337 1024 = true := rfl
private theorem fpChkM_thirteen_six_15 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 10 15361 1024 = true := rfl
private theorem fpChkM_thirteen_six_16 : checkFPMinusTree 6 3700439718141 3700439718142 128822727 7 16385 101 = true := rfl
private theorem fpChkM_thirteen_six_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 16485) :
    fpGapOkMinus 6 3700439718141 3700439718142 128822727 k := by
  refine fpMinus_step (by decide) fpChkM_thirteen_six_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirteen_six_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_thirteen_six_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_thirteen_six_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_thirteen_six_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_thirteen_six_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_thirteen_six_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_thirteen_six_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_thirteen_six_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_thirteen_six_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_thirteen_six_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpMinus_step (by decide) fpChkM_thirteen_six_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpMinus_step (by decide) fpChkM_thirteen_six_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpMinus_step (by decide) fpChkM_thirteen_six_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpMinus_step (by decide) fpChkM_thirteen_six_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpMinus_step (by decide) fpChkM_thirteen_six_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  exact checkFPMinusTree_mem_local 7 16385 101 k16 (by decide) fpChkM_thirteen_six_16 hlo16 (Nat.lt_of_le_of_lt hhi16 (by decide))

private theorem oddChkM_thirteen_six_0 : checkOddTreeFast 13 false false 6 5 9 1 512 = true := rfl
private theorem oddChkM_thirteen_six_1 : checkOddTreeFast 13 false false 6 5 9 1025 512 = true := rfl
private theorem oddChkM_thirteen_six_2 : checkOddTreeFast 13 false false 6 5 9 2049 512 = true := rfl
private theorem oddChkM_thirteen_six_3 : checkOddTreeFast 13 false false 6 5 9 3073 512 = true := rfl
private theorem oddChkM_thirteen_six_4 : checkOddTreeFast 13 false false 6 5 9 4097 512 = true := rfl
private theorem oddChkM_thirteen_six_5 : checkOddTreeFast 13 false false 6 5 9 5121 494 = true := rfl
private theorem oddChkM_thirteen_six_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6109) :
    syrCheckDropFast 13 false 6 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_thirteen_six_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkM_thirteen_six_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkM_thirteen_six_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkM_thirteen_six_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkM_thirteen_six_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  exact checkOddTreeFast_mem 9 5121 494 x5 (by decide) oddChkM_thirteen_six_5 (by decide) hx5 hs5 hlo5 (lt_of_lt_of_le hhi5 (by decide))

/-- **13x - 1, m = 6: EMPTY (False)** -/
theorem thirteen_x_minus_one_no_six_cycle (C : AxbMCycle 13 (-1) 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirteen_six_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirteen_six_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 128822727) (Tcert := 6109) (by omega) (by decide) C i₀ hmin
    fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirteen_six_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventeen_five_D :
    ∑ j ∈ Finset.range 5, (((2833213344056216080249534617873126535588203015 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((36923 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventeen_five :
    checkFareyChain 5 36923 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 6461
      [(36831, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 386, 399),
       (10247, 149875, 36667, 133378, 32631, 111, 79),
       (6462, 16497, 4036, 34396, 8415, 70, 63)] = true := rfl

private theorem seventeen_five_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 6461 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log17_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventeen_five_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 17) (m := 5) (Dnum := 36923) (E := 55)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log17_45 hD_bound
    [(36831, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 386, 399),
       (10247, 149875, 36667, 133378, 32631, 111, 79),
       (6462, 16497, 4036, 34396, 8415, 70, 63)] (2 ^ 55 - 1) 6461 fareyChk_seventeen_five (by omega)

private theorem fpChkP_seventeen_five_0 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 1 1024 = true := rfl
private theorem fpChkP_seventeen_five_1 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 1025 1024 = true := rfl
private theorem fpChkP_seventeen_five_2 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 2049 1024 = true := rfl
private theorem fpChkP_seventeen_five_3 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 3073 1024 = true := rfl
private theorem fpChkP_seventeen_five_4 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 4097 1024 = true := rfl
private theorem fpChkP_seventeen_five_5 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 10 5121 1024 = true := rfl
private theorem fpChkP_seventeen_five_6 : checkFPPlusTree 5 4087462841250 4087462841251 218161871 9 6145 317 = true := rfl
private theorem fpChkP_seventeen_five_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 6461) :
    fpGapOkPlus 5 4087462841250 4087462841251 218161871 k := by
  refine fpPlus_step (by decide) fpChkP_seventeen_five_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_seventeen_five_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_seventeen_five_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_seventeen_five_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_seventeen_five_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_seventeen_five_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  exact checkFPPlusTree_mem_local 9 6145 317 k6 (by decide) fpChkP_seventeen_five_6 hlo6 (Nat.lt_of_le_of_lt hhi6 (by decide))

private theorem oddChkP_seventeen_five_0 : checkOddTreeFast 17 true false 5 5 9 1 512 = true := rfl
private theorem oddChkP_seventeen_five_1 : checkOddTreeFast 17 true false 5 5 9 1025 512 = true := rfl
private theorem oddChkP_seventeen_five_2 : checkOddTreeFast 17 true false 5 5 7 2049 78 = true := rfl
private theorem oddChkP_seventeen_five_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2205) :
    syrCheckDropFast 17 true 5 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkP_seventeen_five_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkP_seventeen_five_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  exact checkOddTreeFast_mem 7 2049 78 x2 (by decide) oddChkP_seventeen_five_2 (by decide) hx2 hs2 hlo2 (lt_of_lt_of_le hhi2 (by decide))

/-- **17x + 1, m = 5: EMPTY (False)** -/
theorem seventeen_x_plus_one_no_five_cycle (C : AxbMCycle 17 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventeen_five_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventeen_five_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 218161871) (Tcert := 2205) (by omega) (by decide) C i₀ hmin
    fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventeen_five_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventeen_five_0 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 1 1024 = true := rfl
private theorem fpChkM_seventeen_five_1 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 1025 1024 = true := rfl
private theorem fpChkM_seventeen_five_2 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 2049 1024 = true := rfl
private theorem fpChkM_seventeen_five_3 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 3073 1024 = true := rfl
private theorem fpChkM_seventeen_five_4 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 4097 1024 = true := rfl
private theorem fpChkM_seventeen_five_5 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 10 5121 1024 = true := rfl
private theorem fpChkM_seventeen_five_6 : checkFPMinusTree 5 4087462841250 4087462841251 27285000 9 6145 317 = true := rfl
private theorem fpChkM_seventeen_five_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 6461) :
    fpGapOkMinus 5 4087462841250 4087462841251 27285000 k := by
  refine fpMinus_step (by decide) fpChkM_seventeen_five_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_seventeen_five_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_seventeen_five_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_seventeen_five_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_seventeen_five_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_seventeen_five_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  exact checkFPMinusTree_mem_local 9 6145 317 k6 (by decide) fpChkM_seventeen_five_6 hlo6 (Nat.lt_of_le_of_lt hhi6 (by decide))

private theorem oddChkM_seventeen_five_0 : checkOddTreeFast 17 false false 5 5 9 3 512 = true := rfl
private theorem oddChkM_seventeen_five_1 : checkOddTreeFast 17 false false 5 5 9 1027 512 = true := rfl
private theorem oddChkM_seventeen_five_2 : checkOddTreeFast 17 false false 5 5 9 2051 512 = true := rfl
private theorem oddChkM_seventeen_five_3 : checkOddTreeFast 17 false false 5 5 9 3075 512 = true := rfl
private theorem oddChkM_seventeen_five_4 : checkOddTreeFast 17 false false 5 5 9 4099 512 = true := rfl
private theorem oddChkM_seventeen_five_5 : checkOddTreeFast 17 false false 5 5 9 5123 512 = true := rfl
private theorem oddChkM_seventeen_five_6 : checkOddTreeFast 17 false false 5 5 9 6147 512 = true := rfl
private theorem oddChkM_seventeen_five_7 : checkOddTreeFast 17 false false 5 5 9 7171 512 = true := rfl
private theorem oddChkM_seventeen_five_8 : checkOddTreeFast 17 false false 5 5 9 8195 512 = true := rfl
private theorem oddChkM_seventeen_five_9 : checkOddTreeFast 17 false false 5 5 9 9219 512 = true := rfl
private theorem oddChkM_seventeen_five_10 : checkOddTreeFast 17 false false 5 5 9 10243 512 = true := rfl
private theorem oddChkM_seventeen_five_11 : checkOddTreeFast 17 false false 5 5 9 11267 512 = true := rfl
private theorem oddChkM_seventeen_five_12 : checkOddTreeFast 17 false false 5 5 9 12291 512 = true := rfl
private theorem oddChkM_seventeen_five_13 : checkOddTreeFast 17 false false 5 5 9 13315 512 = true := rfl
private theorem oddChkM_seventeen_five_14 : checkOddTreeFast 17 false false 5 5 9 14339 512 = true := rfl
private theorem oddChkM_seventeen_five_15 : checkOddTreeFast 17 false false 5 5 9 15363 512 = true := rfl
private theorem oddChkM_seventeen_five_16 : checkOddTreeFast 17 false false 5 5 9 16387 512 = true := rfl
private theorem oddChkM_seventeen_five_17 : checkOddTreeFast 17 false false 5 5 7 17411 108 = true := rfl
private theorem oddChkM_seventeen_five_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 17626) :
    syrCheckDropFast 17 false 5 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFast_step (by decide) (by decide) oddChkM_seventeen_five_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  exact checkOddTreeFast_mem 7 17411 108 x17 (by decide) oddChkM_seventeen_five_17 (by decide) hx17 hs17 hlo17 (lt_of_lt_of_le hhi17 (by decide))

/-- **17x - 1, m = 5: ONLY 5*{1}** -/
theorem seventeen_x_minus_one_five_cycles_complete (C : AxbMCycle 17 (-1) 5) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventeen_five_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventeen_five_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 27285000) (Tcert := 17626) (by omega) (by decide) C i₀ hmin
    fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_seventeen_five_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 4) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

end HigherRouteCSixAndFiveCycles

/-- Unconditional ZERO-PNT non-existence of primitive `5`-cycles of `17x - 1`. -/
theorem seventeen_x_minus_one_no_primitive_five_cycle (C : AxbMCycle 17 (-1) 5) : ¬ C.IsPrimitive :=
  (seventeen_x_minus_one_five_cycles_complete C).2

/-! ## §4. Extended Odd-`a` `m = 4` Classification (`a ∈ {25, 27, 29, 31, 33}`) -/

section ExtendedOddAFourCycles

private theorem twenty_five_four_D :
    ∑ j ∈ Finset.range 4, (((3218875824868200749201518666452375279051202714 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((12736 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_five_four :
    checkFareyChain 4 12736 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3218875824868200749201518666452375279051202696 3218875824868200749201518666452375279051202714 (2 ^ 55 - 1) 2037
      [(12768, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 392, 401),
       (2707, 58768, 12655, 49471, 10653, 74, 85),
       (2038, 9297, 2002, 12283, 2645, 64, 58)] = true := rfl

private theorem twenty_five_four_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 25 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2037 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log25_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_five_four_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 25) (m := 4) (Dnum := 12736) (E := 55)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log25_45 hD_bound
    [(12768, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 392, 401),
       (2707, 58768, 12655, 49471, 10653, 74, 85),
       (2038, 9297, 2002, 12283, 2645, 64, 58)] (2 ^ 55 - 1) 2037 fareyChk_twenty_five_four (by omega)

private theorem fpChkP_twenty_five_four_0 : checkFPPlusTree 4 4643856189774 4643856189775 469974675 10 1 1024 = true := rfl
private theorem fpChkP_twenty_five_four_1 : checkFPPlusTree 4 4643856189774 4643856189775 469974675 10 1025 1013 = true := rfl
private theorem fpChkP_twenty_five_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2037) :
    fpGapOkPlus 4 4643856189774 4643856189775 469974675 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_five_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPPlusTree_mem_local 10 1025 1013 k1 (by decide) fpChkP_twenty_five_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkP_twenty_five_four_0 : checkOddTreeFast 25 true false 4 5 9 1 267 = true := rfl
private theorem oddChkP_twenty_five_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 534) :
    syrCheckDropFast 25 true 4 5 x = true := by
  exact checkOddTreeFast_mem 9 1 267 x (by decide) oddChkP_twenty_five_four_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **25x + 1, m = 4: EMPTY (False)** -/
theorem twenty_five_plus_m4_empty (C : AxbMCycle 25 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_five_four_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_five_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 469974675) (Tcert := 534) (by omega) (by decide) C i₀ hmin
    fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_five_four_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_five_four_0 : checkFPMinusTree 4 4643856189774 4643856189775 91927548 10 1 1024 = true := rfl
private theorem fpChkM_twenty_five_four_1 : checkFPMinusTree 4 4643856189774 4643856189775 91927548 10 1025 1013 = true := rfl
private theorem fpChkM_twenty_five_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2037) :
    fpGapOkMinus 4 4643856189774 4643856189775 91927548 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_five_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPMinusTree_mem_local 10 1025 1013 k1 (by decide) fpChkM_twenty_five_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkM_twenty_five_four_0 : checkOddTreeFast 25 false false 4 5 9 1 512 = true := rfl
private theorem oddChkM_twenty_five_four_1 : checkOddTreeFast 25 false false 4 5 9 1025 512 = true := rfl
private theorem oddChkM_twenty_five_four_2 : checkOddTreeFast 25 false false 4 5 9 2049 341 = true := rfl
private theorem oddChkM_twenty_five_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2730) :
    syrCheckDropFast 25 false 4 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_twenty_five_four_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFast_step (by decide) (by decide) oddChkM_twenty_five_four_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  exact checkOddTreeFast_mem 9 2049 341 x2 (by decide) oddChkM_twenty_five_four_2 (by decide) hx2 hs2 hlo2 (lt_of_lt_of_le hhi2 (by decide))

/-- **25x - 1, m = 4: EMPTY (False)** -/
theorem twenty_five_minus_m4_empty (C : AxbMCycle 25 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_five_four_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_five_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 91927548) (Tcert := 2730) (by omega) (by decide) C i₀ hmin
    fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_five_four_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem twenty_seven_four_D :
    ∑ j ∈ Finset.range 4, (((3295836866004329074185735710767577113942471674 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((13587 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_seven_four :
    checkFareyChain 4 13587 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3295836866004329074185735710767577113942471671 3295836866004329074185735710767577113942471674 (2 ^ 55 - 1) 1834
      [(13350, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 387, 393),
       (2514, 25781, 5422, 48400, 10179, 74, 71),
       (1835, 3162, 665, 9971, 2097, 54, 52)] = true := rfl

private theorem twenty_seven_four_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 27 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1834 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log27_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_seven_four_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 27) (m := 4) (Dnum := 13587) (E := 55)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log27_45 hD_bound
    [(13350, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 387, 393),
       (2514, 25781, 5422, 48400, 10179, 74, 71),
       (1835, 3162, 665, 9971, 2097, 54, 52)] (2 ^ 55 - 1) 1834 fareyChk_twenty_seven_four (by omega)

private theorem fpChkP_twenty_seven_four_0 : checkFPPlusTree 4 4754887502163 4754887502164 1096901152 10 1 1024 = true := rfl
private theorem fpChkP_twenty_seven_four_1 : checkFPPlusTree 4 4754887502163 4754887502164 1096901152 10 1025 810 = true := rfl
private theorem fpChkP_twenty_seven_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1834) :
    fpGapOkPlus 4 4754887502163 4754887502164 1096901152 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_seven_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPPlusTree_mem_local 10 1025 810 k1 (by decide) fpChkP_twenty_seven_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkP_twenty_seven_four_0 : checkOddTreeFast 27 true true 4 5 7 1 105 = true := rfl
private theorem oddChkP_twenty_seven_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 211) :
    syrCheckDropFast 27 true 4 5 x = true := by
  exact checkOddTreeFast_mem 7 1 105 x (by decide) oddChkP_twenty_seven_four_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **27x + 1, m = 4: EMPTY (False)** -/
theorem twenty_seven_plus_m4_empty (C : AxbMCycle 27 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_seven_four_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_seven_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1096901152) (Tcert := 211) (by omega) (by decide) C i₀ hmin
    fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_seven_four_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_seven_four_0 : checkFPMinusTree 4 4754887502163 4754887502164 188938395 10 1 1024 = true := rfl
private theorem fpChkM_twenty_seven_four_1 : checkFPMinusTree 4 4754887502163 4754887502164 188938395 10 1025 810 = true := rfl
private theorem fpChkM_twenty_seven_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1834) :
    fpGapOkMinus 4 4754887502163 4754887502164 188938395 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_seven_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPMinusTree_mem_local 10 1025 810 k1 (by decide) fpChkM_twenty_seven_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkM_twenty_seven_four_0 : checkOddTreeFast 27 false true 4 5 9 1 512 = true := rfl
private theorem oddChkM_twenty_seven_four_1 : checkOddTreeFast 27 false true 4 5 7 1025 99 = true := rfl
private theorem oddChkM_twenty_seven_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 1222) :
    syrCheckDropFast 27 false 4 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkM_twenty_seven_four_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  exact checkOddTreeFast_mem 7 1025 99 x1 (by decide) oddChkM_twenty_seven_four_1 (by decide) hx1 hs1 hlo1 (lt_of_lt_of_le hhi1 (by decide))

/-- **27x - 1, m = 4: EMPTY (False)** -/
theorem twenty_seven_minus_m4_empty (C : AxbMCycle 27 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_seven_four_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_seven_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 188938395) (Tcert := 1222) (by omega) (by decide) C i₀ hmin
    fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_seven_four_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem twenty_nine_four_D :
    ∑ j ∈ Finset.range 4, (((3367295829986474027183272032361911605494512918 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((14411 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_nine_four :
    checkFareyChain 4 14411 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3367295829986474027183272032361911605494512907 3367295829986474027183272032361911605494512918 (2 ^ 55 - 1) 1981
      [(14375, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 399, 389),
       (2667, 24013, 4943, 52165, 10738, 70, 74),
       (1982, 11596, 2387, 4139, 852, 54, 55)] = true := rfl

private theorem twenty_nine_four_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 29 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1981 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log29_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_nine_four_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 29) (m := 4) (Dnum := 14411) (E := 55)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log29_45 hD_bound
    [(14375, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 399, 389),
       (2667, 24013, 4943, 52165, 10738, 70, 74),
       (1982, 11596, 2387, 4139, 852, 54, 55)] (2 ^ 55 - 1) 1981 fareyChk_twenty_nine_four (by omega)

private theorem fpChkP_twenty_nine_four_0 : checkFPPlusTree 4 4857980995127 4857980995128 192150944 10 1 1024 = true := rfl
private theorem fpChkP_twenty_nine_four_1 : checkFPPlusTree 4 4857980995127 4857980995128 192150944 10 1025 957 = true := rfl
private theorem fpChkP_twenty_nine_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1981) :
    fpGapOkPlus 4 4857980995127 4857980995128 192150944 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_nine_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPPlusTree_mem_local 10 1025 957 k1 (by decide) fpChkP_twenty_nine_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkP_twenty_nine_four_0 : checkOddTreeFast 29 true false 4 5 9 1 512 = true := rfl
private theorem oddChkP_twenty_nine_four_1 : checkOddTreeFast 29 true false 4 5 6 1025 44 = true := rfl
private theorem oddChkP_twenty_nine_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 1113) :
    syrCheckDropFast 29 true 4 5 x = true := by
  refine oddDropFast_step (by decide) (by decide) oddChkP_twenty_nine_four_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  exact checkOddTreeFast_mem 6 1025 44 x1 (by decide) oddChkP_twenty_nine_four_1 (by decide) hx1 hs1 hlo1 (lt_of_lt_of_le hhi1 (by decide))

/-- **29x + 1, m = 4: EMPTY (False)** -/
theorem twenty_nine_plus_m4_empty (C : AxbMCycle 29 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_nine_four_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_nine_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 192150944) (Tcert := 1113) (by omega) (by decide) C i₀ hmin
    fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_nine_four_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_nine_four_0 : checkFPMinusTree 4 4857980995127 4857980995128 827519945 10 1 1024 = true := rfl
private theorem fpChkM_twenty_nine_four_1 : checkFPMinusTree 4 4857980995127 4857980995128 827519945 10 1025 957 = true := rfl
private theorem fpChkM_twenty_nine_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1981) :
    fpGapOkMinus 4 4857980995127 4857980995128 827519945 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_nine_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPMinusTree_mem_local 10 1025 957 k1 (by decide) fpChkM_twenty_nine_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkM_twenty_nine_four_0 : checkOddTreeFast 29 false false 4 5 8 1 129 = true := rfl
private theorem oddChkM_twenty_nine_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 259) :
    syrCheckDropFast 29 false 4 5 x = true := by
  exact checkOddTreeFast_mem 8 1 129 x (by decide) oddChkM_twenty_nine_four_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **29x - 1, m = 4: EMPTY (False)** -/
theorem twenty_nine_minus_m4_empty (C : AxbMCycle 29 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_nine_four_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_nine_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 827519945) (Tcert := 259) (by omega) (by decide) C i₀ hmin
    fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_nine_four_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_one_four_D :
    ∑ j ∈ Finset.range 4, (((3433987204485146245929164324542357210449938934 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((15210 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_one_four :
    checkFareyChain 4 15210 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3433987204485146245929164324542357210449938925 3433987204485146245929164324542357210449938934 (2 ^ 55 - 1) 1635
      [(15020, 139286981775639587, 28114950044190439, 103597412019374182, 20911042988380131, 395, 394),
       (2738, 17414, 3515, 70305, 14191, 72, 71),
       (1868, 13520, 2729, 649, 131, 49, 42),
       (1636, 8977, 1812, 649, 131, 43, 43)] = true := rfl

private theorem thirty_one_four_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 31 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 1635 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log31_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_one_four_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 31) (m := 4) (Dnum := 15210) (E := 55)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log31_45 hD_bound
    [(15020, 139286981775639587, 28114950044190439, 103597412019374182, 20911042988380131, 395, 394),
       (2738, 17414, 3515, 70305, 14191, 72, 71),
       (1868, 13520, 2729, 649, 131, 49, 42),
       (1636, 8977, 1812, 649, 131, 43, 43)] (2 ^ 55 - 1) 1635 fareyChk_thirty_one_four (by omega)

private theorem fpChkP_thirty_one_four_0 : checkFPPlusTree 4 4954196310386 4954196310387 283339303 10 1 1024 = true := rfl
private theorem fpChkP_thirty_one_four_1 : checkFPPlusTree 4 4954196310386 4954196310387 283339303 10 1025 611 = true := rfl
private theorem fpChkP_thirty_one_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1635) :
    fpGapOkPlus 4 4954196310386 4954196310387 283339303 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_one_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPPlusTree_mem_local 10 1025 611 k1 (by decide) fpChkP_thirty_one_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkP_thirty_one_four_0 : checkOddTreeFast 31 true false 4 5 9 3 350 = true := rfl
private theorem oddChkP_thirty_one_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 703) :
    syrCheckDropFast 31 true 4 5 x = true := by
  exact checkOddTreeFast_mem 9 3 350 x (by decide) oddChkP_thirty_one_four_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **31x + 1, m = 4: ONLY 4*{1}** -/
theorem thirty_one_plus_m4_only_one (C : AxbMCycle 31 1 4) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_one_four_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_one_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 283339303) (Tcert := 703) (by omega) (by decide) C i₀ hmin
    fp_ratio_31 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChkP_thirty_one_four_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_plus (s := 5) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_thirty_one_four_0 : checkFPMinusTree 4 4954196310386 4954196310387 4281098300 10 1 1024 = true := rfl
private theorem fpChkM_thirty_one_four_1 : checkFPMinusTree 4 4954196310386 4954196310387 4281098300 10 1025 611 = true := rfl
private theorem fpChkM_thirty_one_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 1635) :
    fpGapOkMinus 4 4954196310386 4954196310387 4281098300 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_one_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  exact checkFPMinusTree_mem_local 10 1025 611 k1 (by decide) fpChkM_thirty_one_four_1 hlo1 (Nat.lt_of_le_of_lt hhi1 (by decide))

private theorem oddChkM_thirty_one_four_0 : checkOddTreeFast 31 false false 4 5 5 1 23 = true := rfl
private theorem oddChkM_thirty_one_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 47) :
    syrCheckDropFast 31 false 4 5 x = true := by
  exact checkOddTreeFast_mem 5 1 23 x (by decide) oddChkM_thirty_one_four_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **31x - 1, m = 4: EMPTY (False)** -/
theorem thirty_one_minus_m4_empty (C : AxbMCycle 31 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_one_four_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_one_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 4281098300) (Tcert := 47) (by omega) (by decide) C i₀ hmin
    fp_ratio_31 hgap_k (by unfold FP_SCALE; decide)
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirty_one_four_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_three_four_D :
    ∑ j ∈ Finset.range 4, (((3496507561466480235457188814887655004469197415 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((15985 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_three_four :
    checkFareyChain 4 15985 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3496507561466480235457188814887655004469197406 3496507561466480235457188814887655004469197415 (2 ^ 58 - 1) 2237
      [(16225, 1432910912156782524, 284060063161563649, 49348595588993185, 9782858837221336, 401, 406),
       (2918, 22271, 4415, 73517, 14574, 72, 73),
       (2238, 8863, 1757, 6704, 1329, 53, 56)] = true := rfl

private theorem thirty_three_four_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 33 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2237 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log33_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_three_four_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 33) (m := 4) (Dnum := 15985) (E := 58)
    (by omega) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log33_45 hD_bound
    [(16225, 1432910912156782524, 284060063161563649, 49348595588993185, 9782858837221336, 401, 406),
       (2918, 22271, 4415, 73517, 14574, 72, 73),
       (2238, 8863, 1757, 6704, 1329, 53, 56)] (2 ^ 58 - 1) 2237 fareyChk_thirty_three_four (by omega)

private theorem fpChkP_thirty_three_four_0 : checkFPPlusTree 4 5044394119358 5044394119359 215371889 10 1 1024 = true := rfl
private theorem fpChkP_thirty_three_four_1 : checkFPPlusTree 4 5044394119358 5044394119359 215371889 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_three_four_2 : checkFPPlusTree 4 5044394119358 5044394119359 215371889 8 2049 189 = true := rfl
private theorem fpChkP_thirty_three_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2237) :
    fpGapOkPlus 4 5044394119358 5044394119359 215371889 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_three_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_three_four_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 8 2049 189 k2 (by decide) fpChkP_thirty_three_four_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_thirty_three_four_0 : checkOddTreeFast 33 true true 4 5 9 1 432 = true := rfl
private theorem oddChkP_thirty_three_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 865) :
    syrCheckDropFast 33 true 4 5 x = true := by
  exact checkOddTreeFast_mem 9 1 432 x (by decide) oddChkP_thirty_three_four_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **33x + 1, m = 4: EMPTY (False)** -/
theorem thirty_three_plus_m4_empty (C : AxbMCycle 33 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_three_four_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_three_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 215371889) (Tcert := 865) (by omega) (by decide) C i₀ hmin
    fp_ratio_33 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrCheckDropFast_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirty_three_four_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirty_three_four_0 : checkFPMinusTree 4 5044394119358 5044394119359 467712006 10 1 1024 = true := rfl
private theorem fpChkM_thirty_three_four_1 : checkFPMinusTree 4 5044394119358 5044394119359 467712006 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_three_four_2 : checkFPMinusTree 4 5044394119358 5044394119359 467712006 8 2049 189 = true := rfl
private theorem fpChkM_thirty_three_four_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2237) :
    fpGapOkMinus 4 5044394119358 5044394119359 467712006 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_three_four_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_three_four_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 8 2049 189 k2 (by decide) fpChkM_thirty_three_four_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_thirty_three_four_0 : checkOddTreeFast 33 false true 4 5 8 3 198 = true := rfl
private theorem oddChkM_thirty_three_four_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 399) :
    syrCheckDropFast 33 false 4 5 x = true := by
  exact checkOddTreeFast_mem 8 3 198 x (by decide) oddChkM_thirty_three_four_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **33x - 1, m = 4: ONLY 4*{1}** -/
theorem thirty_three_minus_m4_only_one (C : AxbMCycle 33 (-1) 4) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_three_four_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_three_four_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 467712006) (Tcert := 399) (by omega) (by decide) C i₀ hmin
    fp_ratio_33 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
    exact syrCheckDropFast_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_thirty_three_four_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 5) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

end ExtendedOddAFourCycles

/-! ## §5. Master Capstone -/

/-- **Master Capstone (`higher_odd_a_cycles_and_nine_cycles_zero_pnt_master`)**:
Unifies all **17** unconditional ZERO-PNT / ZERO-`N₀`-sieve cycle classifications and eliminations:
1. `3x + 1, m = 9` (`AxbMCycle` & `MCycle 9`, ZERO-`N₀`-sieve): ONLY `9×{1}`, ZERO primitive `9`-cycles;
2. `9x ± 1, m = 6` (FamA + `3 ∤ x`): `9x + 1` EMPTY, `9x - 1` ONLY `6×{1}`;
3. `11x ± 1, m = 6` & `13x ± 1, m = 6`: ALL `4` signs EMPTY (`False`);
4. `17x ± 1, m = 5`: `17x + 1` EMPTY, `17x - 1` ONLY `5×{1}`;
5. `a ∈ {25, 27, 29, 31, 33}, m = 4` (`10` signs): `31x + 1` and `33x - 1` ONLY `4×{1}`, all other `8` EMPTY. -/
theorem higher_odd_a_cycles_and_nine_cycles_zero_pnt_master :
    (∀ C : AxbMCycle 3 1 9, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : MCycle 9, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive) ∧
    (AxbMCycle 9 1 6 → False) ∧
    (∀ C : AxbMCycle 9 (-1) 6, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 11 1 6 → False) ∧
    (AxbMCycle 11 (-1) 6 → False) ∧
    (AxbMCycle 13 1 6 → False) ∧
    (AxbMCycle 13 (-1) 6 → False) ∧
    (AxbMCycle 17 1 5 → False) ∧
    (∀ C : AxbMCycle 17 (-1) 5, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 25 1 4 → False) ∧
    (AxbMCycle 25 (-1) 4 → False) ∧
    (AxbMCycle 27 1 4 → False) ∧
    (AxbMCycle 27 (-1) 4 → False) ∧
    (AxbMCycle 29 1 4 → False) ∧
    (AxbMCycle 29 (-1) 4 → False) ∧
    (∀ C : AxbMCycle 31 1 4, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 31 (-1) 4 → False) ∧
    (AxbMCycle 33 1 4 → False) ∧
    (∀ C : AxbMCycle 33 (-1) 4, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) :=
  ⟨three_x_plus_one_nine_cycles_complete_zero_sieve,
   mCycle_nine_all_one_zero_sieve,
   nine_x_plus_one_no_six_cycle,
   nine_x_minus_one_six_cycles_complete,
   eleven_x_plus_one_no_six_cycle,
   eleven_x_minus_one_no_six_cycle,
   thirteen_x_plus_one_no_six_cycle,
   thirteen_x_minus_one_no_six_cycle,
   seventeen_x_plus_one_no_five_cycle,
   seventeen_x_minus_one_five_cycles_complete,
   twenty_five_plus_m4_empty,
   twenty_five_minus_m4_empty,
   twenty_seven_plus_m4_empty,
   twenty_seven_minus_m4_empty,
   twenty_nine_plus_m4_empty,
   twenty_nine_minus_m4_empty,
   thirty_one_plus_m4_only_one,
   thirty_one_minus_m4_empty,
   thirty_three_plus_m4_empty,
   thirty_three_minus_m4_only_one⟩

end HigherOddACyclesAndNineCyclesZeroPNT

end
