module

public import Collatz.KrasikovLagarias
public import Collatz.UniversalBasin
public import Collatz.MonksSufficiency
public import Collatz.KrasikovCert13.Data
public import Collatz.KrasikovCert13.APEngine
public import Collatz.KrasikovCert13.S00
public import Collatz.KrasikovCert13.S01
public import Collatz.KrasikovCert13.S02
public import Collatz.KrasikovCert13.S03
public import Collatz.KrasikovCert13.S04
public import Collatz.KrasikovCert13.S05
public import Collatz.KrasikovCert13.S06
public import Collatz.KrasikovCert13.S07
public import Collatz.KrasikovCert13.S08
public import Collatz.KrasikovCert13.S09
public import Collatz.KrasikovCert13.S10
public import Collatz.KrasikovCert13.S11
public import Collatz.KrasikovCert13.S12
public import Collatz.KrasikovCert13.S13
public import Collatz.KrasikovCert13.S14
public import Collatz.KrasikovCert13.S15
public import Collatz.KrasikovCert13.S16
public import Collatz.KrasikovCert13.S17
public import Collatz.KrasikovCert13.S18
public import Collatz.KrasikovCert13.S19
public import Collatz.KrasikovCert13.S20
public import Collatz.KrasikovCert13.S21
public import Collatz.KrasikovCert13.S22
public import Collatz.KrasikovCert13.S23
public import Collatz.KrasikovCert13.S24
public import Collatz.KrasikovCert13.S25
public import Collatz.KrasikovCert13.S26

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional World-Record Krasikov–Lagarias Lower Bounds & Zero-One Dichotomies (`k = 13`, `γ = 43/50 = 0.86`)

This module combines all 27 parallel pure-kernel verification slices (`531,441 = 3^12` compressed
residue classes modulo `3^13 = 1,594,323`) for `cert13` and upgrades our machine-checked world
record from `0.852` (`213/250`) to **`0.86` (`43/50`)** (`+0.020` above Krasikov–Lagarias 2003's
`0.84`):

1. **Unconditional `ReachesOne` & Local `piStar` World Record (`γ = 43/50 = 0.86`)**:
   - `cert13_checkSubW`: full pure-kernel `checkSubW` verification across all `531,441` classes.
   - `piStar_lower_bound_086`: uniform local Krasikov–Lagarias Theorem 2.1 lower bound for every
     convergent root `a ≥ 5` with `a % 1594323 = 3 * i + 2` and every `X ≥ a`.
   - `reachesOneCount_crisp_lower_bound_086` / `reachesOneCount_lower_bound_086`:
     `(1000 / (32 * 217621)) * X^(43/50) ≤ reachesOneCount X` for ALL `X ≥ 1`.
2. **Upgraded Global `X^{43/50}` (`0.86`) Zero-One Power-Law Dichotomies**:
   - `piStar_lower_bound_cycleFree_086`, `backwardTree_card_lower_bound_cycleFree_086`,
     `orbit_invariant_zero_one_086`, `not_reachesOne_zero_one_086`,
     `collatzConjecture_of_little_o_086`, `divergentOrbit_zero_one_086`,
     `no_divergentOrbit_of_little_o_086`, `reachesNontrivialCycle_zero_one_086`,
     `no_nontrivialCycle_of_little_o_086`, `oscillatingUnboundedOrbit_zero_one_086`,
     `no_oscillatingUnbounded_of_little_o_086` (`no_oscillatingUnboundedOrbit_of_little_o_086`).
3. **Upgraded Every-AP `X^{43/50}` (`0.86`) Zero-One Power-Law Dichotomies**:
   - `piStarNoThree_lower_bound_cycleFree_086`, `orbit_invariant_ap_zero_one_086`,
     `not_reachesOne_ap_zero_one_086`, `collatzConjecture_of_ap_little_o_086`,
     `divergentOrbit_ap_zero_one_086`, `no_divergentOrbit_of_ap_little_o_086`,
     `reachesNontrivialCycle_ap_zero_one_086`, `no_nontrivialCycle_of_ap_little_o_086`,
     `oscillatingUnboundedOrbit_ap_zero_one_086`, `no_oscillatingUnbounded_of_ap_little_o_086`.
-/

@[expose] public section

/-!
## 1. Pure-Kernel Assembly of All 27 Slices (`531,441` Compressed Classes mod `3^13`)
-/

private theorem cert13_c10_0_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 0 c13_10_0 = true :=
  checkSubW_node slice13_00_ok slice13_01_ok slice13_02_ok

private theorem cert13_c10_1_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 59049 c13_10_1 = true :=
  checkSubW_node slice13_03_ok slice13_04_ok slice13_05_ok

private theorem cert13_c10_2_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 118098 c13_10_2 = true :=
  checkSubW_node slice13_06_ok slice13_07_ok slice13_08_ok

private theorem cert13_c10_3_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 177147 c13_10_3 = true :=
  checkSubW_node slice13_09_ok slice13_10_ok slice13_11_ok

private theorem cert13_c10_4_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 236196 c13_10_4 = true :=
  checkSubW_node slice13_12_ok slice13_13_ok slice13_14_ok

private theorem cert13_c10_5_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 295245 c13_10_5 = true :=
  checkSubW_node slice13_15_ok slice13_16_ok slice13_17_ok

private theorem cert13_c10_6_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 354294 c13_10_6 = true :=
  checkSubW_node slice13_18_ok slice13_19_ok slice13_20_ok

private theorem cert13_c10_7_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 413343 c13_10_7 = true :=
  checkSubW_node slice13_21_ok slice13_22_ok slice13_23_ok

private theorem cert13_c10_8_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 10 19683 472392 c13_10_8 = true :=
  checkSubW_node slice13_24_ok slice13_25_ok slice13_26_ok

private theorem cert13_t0_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 11 59049 0 t13_0 = true :=
  checkSubW_node cert13_c10_0_ok cert13_c10_1_ok cert13_c10_2_ok

private theorem cert13_t1_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 11 59049 177147 t13_1 = true :=
  checkSubW_node cert13_c10_3_ok cert13_c10_4_ok cert13_c10_5_ok

private theorem cert13_t2_ok : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 11 59049 354294 t13_2 = true :=
  checkSubW_node cert13_c10_6_ok cert13_c10_7_ok cert13_c10_8_ok

/-- Full pure-kernel `checkSubW` verification across all `531,441 = 3^12` compressed classes mod `3^13`. -/
theorem cert13_checkSubW : checkSubW 531441 177147 177147 59049 30353 78079 141718 100000 1000 217621 cTree13 wTree13 12 11 12 177147 0 cTree13 = true :=
  checkSubW_node cert13_t0_ok cert13_t1_ok cert13_t2_ok

/-!
## 2. Unconditional World-Record `piStar` & `ReachesOne` Lower Bounds (`γ = 43/50 = 0.86`)
-/

/-- **Uniform Local Krasikov–Lagarias Theorem 2.1 World Record (`k = 13`, `γ = 43/50 = 0.86`)**:
for EVERY `i < 531441`, EVERY convergent root `a ≥ 5` with `a % 1594323 = 3 * i + 2`, and EVERY `X ≥ a`,
`(1 / (4 * 217621)) * c(i) * (X / a)^(43/50) ≤ piStar a X`. -/
theorem piStar_lower_bound_086 :
    ∀ (i : ℕ) (_ : i < 531441) (a : ℕ),
      5 ≤ a → a % 1594323 = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * 217621) *
          (TriTree.get 12 cTree13 i : ℝ) *
          (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤
          (piStar a X : ℝ) := by
  simpa [cert13] using
    piStar_lower_bound_of_cert_wtree cert13 t13_0 t13_1 t13_2 cTree13 wTree13
      rfl rfl cert13_checkParams cert13_checkZip cert13_checkSubW

/-- **Crisp-Constant World-Record Global Lower Bound (`k = 13`, `γ = 43/50 = 0.86`)**:
for EVERY `X ≥ 1`, `(1000 / (32 * 217621)) * X^(43/50) ≤ reachesOneCount X`. -/
theorem reachesOneCount_crisp_lower_bound_086 :
    ∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ) := by
  simpa [cert13] using
    reachesOneCount_crisp_lower_bound_of_cert_wtree cert13 t13_0 t13_1 t13_2 cTree13 wTree13
      rfl rfl cert13_checkParams cert13_checkZip cert13_checkSubW

/-- **Unconditional World-Record `ReachesOne` Lower Bound (`γ = 43/50 = 0.86`)**:
beats the Krasikov–Lagarias (2003) world record `0.84` by `+0.020`. -/
theorem reachesOneCount_lower_bound_086 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ) :=
  ⟨(1000 : ℝ) / (32 * 217621), by norm_num, reachesOneCount_crisp_lower_bound_086⟩

/-!
## 3. Upgraded Global `X^{43/50}` (`0.86`) Universal Basin & Zero-One Dichotomies
-/

section GlobalZeroOne086

open scoped Classical

/-- **Universal Cycle-Free Basin World Record (`γ = 43/50 = 0.86`)**:
for EVERY cycle-free natural number `a ≥ 5` with `a % 3 = 2` and EVERY `X ≥ a`,
`(1000 / (4 * 217621)) * (X / a)^(43/50) ≤ piStar a X`. -/
theorem piStar_lower_bound_cycleFree_086 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤ (piStar a X : ℝ) := by
  have hcert := piStar_lower_bound_cycleFree_of_cert_wtree cert13 t13_0 t13_1 t13_2 cTree13 wTree13
    rfl rfl cert13_checkParams cert13_checkZip cert13_checkSubW
  intro a ha5 ha3 hcf X haX
  let i : ℕ := (a % 1594323) / 3
  have hi_lt : i < 531441 := by
    have hlt : a % 1594323 < 1594323 := Nat.mod_lt a (by decide)
    dsimp only [i]; omega
  have ha_mod3 : (a % 1594323) % 3 = 2 := by
    have hdvd : 3 ∣ 1594323 := by decide
    rw [Nat.mod_mod_of_dvd a hdvd]; exact ha3
  have hamod : a % 1594323 = 3 * i + 2 := by dsimp only [i]; omega
  simpa [cert13] using hcert i hi_lt a ha5 hamod hcf X haX

/-- **Universal Backward-Tree Growth World Record (`γ = 43/50 = 0.86`)**:
for EVERY cycle-free `a ≥ 5` with `a % 3 = 2` and EVERY `X ≥ a`,
`(1000 / (4 * 217621)) * (X / a)^(43/50) ≤ #{n ∈ [1, X] | BackwardTree a n}`. -/
theorem backwardTree_card_lower_bound_cycleFree_086 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℕ, a ≤ X →
        (1000 : ℝ) / (4 * 217621) * ((X : ℝ) / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  intro a ha5 ha3 hcf X haX
  have h1 := piStar_lower_bound_cycleFree_086 a ha5 ha3 hcf (X : ℝ) (by exact_mod_cast haX)
  have h2 : (piStar a (X : ℝ) : ℝ) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) :=
    Nat.cast_le.mpr (piStar_le_backwardTree_card a X)
  exact le_trans h1 h2

/-- **Master Global Zero-One Power-Law Dichotomy (`γ = 43/50 = 0.86`)**:
for any `collatzIter`-invariant predicate `P` with `¬ P 1`, if `P` holds for even ONE positive
integer then `|{n ∈ [1, X] | P n}| ≥ c * X^(43/50)` for all `X ≥ X₀`. -/
theorem orbit_invariant_zero_one_086 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hnot1 : ¬ P 1)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases exists_cycleFree_seed_of_collatz_invariant hinv hnot1 hex with ⟨b, hb5, hb3, hcf, hPb⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (1000 : ℝ) / (4 * 217621) / (b : ℝ) ^ ((43 : ℝ) / 50)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, b, fun X hbX => ?_⟩
  have h1 := backwardTree_card_lower_bound_cycleFree_086 b hb5 hb3 hcf X hbX
  have hrew : c * (X : ℝ) ^ ((43 : ℝ) / 50) =
      (1000 : ℝ) / (4 * 217621) * ((X : ℝ) / (b : ℝ)) ^ ((43 : ℝ) / 50) := by
    dsimp only [c]
    rw [Real.div_rpow (Nat.cast_nonneg X) hb_pos.le]
    ring
  rw [hrew]
  have hsub : ((Finset.Icc 1 X).filter (BackwardTree b)).card ≤ ((Finset.Icc 1 X).filter P).card := by
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rcases hn.2 with ⟨k, hk⟩
    exact (hinv k n).mp (hk.symm ▸ hPb)
  exact le_trans h1 (Nat.cast_le.mpr hsub)

/-- **Global Zero-One Law #1 (`¬ ReachesOne`, `γ = 43/50 = 0.86`)**. -/
theorem not_reachesOne_zero_one_086 (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
  have hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne n₀ := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_zero_one_086 (P := fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n))
    (not_not.mpr reachesOne_one) hex with ⟨c, hc, X₀, hlb⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hfeq :
      @Finset.filter ℕ (fun n : ℕ => ¬ ReachesOne n)
        (Classical.decPred _) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne n) := by
    ext n; simp only [Finset.mem_filter]
  simpa only [hfeq] using hlb X hX

/-- **Contrapositive Reduction of `CollatzConjecture` (`γ = 43/50 = 0.86`)**:
proving `liminf |{n ≤ X | ¬ ReachesOne n}| / X^(43/50) = 0` proves the full `CollatzConjecture`. -/
theorem collatzConjecture_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_zero_one_086 hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Global Zero-One Law #2 (`DivergentOrbit`, `γ = 43/50 = 0.86`)**. -/
theorem divergentOrbit_zero_one_086 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) :=
  orbit_invariant_zero_one_086 divergentOrbit_collatzIter_iff
    (fun h => divergentOrbit_not_reachesOne h reachesOne_one) hex

/-- **Contrapositive Reduction of `NoDivergentOrbits` (`γ = 43/50 = 0.86`)**. -/
theorem no_divergentOrbit_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → ¬ DivergentOrbit n := by
  intro n hn hdiv
  rcases divergentOrbit_zero_one_086 ⟨n, hn, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

private theorem reachesNontrivialCycle_collatzIter_iff_086 (k n : ℕ) :
    ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]

/-- **Global Zero-One Law #3 (`ReachesNontrivialCycle`, `γ = 43/50 = 0.86`)**. -/
theorem reachesNontrivialCycle_zero_one_086 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) :=
  orbit_invariant_zero_one_086 reachesNontrivialCycle_collatzIter_iff_086
    (fun h => (reachesNontrivialCycle_iff_bounded_and_not_reachesOne.mp h).2 reachesOne_one) hex

/-- **Contrapositive Reduction of `NoNontrivialCycles` (`γ = 43/50 = 0.86`)**. -/
theorem no_nontrivialCycle_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n := by
  intro n hn hper
  by_contra hnr
  have hrc : ReachesNontrivialCycle n := ⟨0, by simpa using hper, by simpa using hnr⟩
  rcases reachesNontrivialCycle_zero_one_086 ⟨n, hn, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Global Zero-One Law #4 (`OscillatingUnboundedOrbit`, `γ = 43/50 = 0.86`)**. -/
theorem oscillatingUnboundedOrbit_zero_one_086
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) :=
  orbit_invariant_zero_one_086 oscillatingUnboundedOrbit_collatzIter_iff
    (fun h => h.1 (isBoundedOrbit_of_reachesOne reachesOne_one)) hex

/-- **Contrapositive Reduction of `NoOscillatingUnboundedOrbits` (`γ = 43/50 = 0.86`)**. -/
theorem no_oscillatingUnbounded_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n := by
  intro n hn hosc
  rcases oscillatingUnboundedOrbit_zero_one_086 ⟨n, hn, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- Alias matching the `UniversalBasin` naming convention (`no_oscillatingUnboundedOrbit_of_little_o_086`). -/
theorem no_oscillatingUnboundedOrbit_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n :=
  no_oscillatingUnbounded_of_little_o_086 ho

end GlobalZeroOne086

/-!
## 4. Upgraded Every-AP `X^{43/50}` (`0.86`) Zero-One Power-Law Dichotomies
-/

section APZeroOne086

open scoped Classical

private theorem exists_pow_two_mul_odd_086 {B : ℕ} (hB : 1 ≤ B) :
    ∃ e B_odd : ℕ, 2 ^ e * B_odd = B ∧ B_odd % 2 = 1 := by
  induction B using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n % 2 = 0
    · rcases ih (n / 2) (by omega) (by omega) with ⟨e, m, hmul, hm⟩
      exact ⟨e + 1, m, by rw [pow_succ', mul_assoc, hmul]; omega, hm⟩
    · exact ⟨0, n, by simp, by omega⟩

/-- **Sharp Non-Multiple-of-3 Cycle-Free Basin World Record (`γ = 43/50 = 0.86`)**:
for EVERY cycle-free `a ≥ 5` with `a % 3 = 2` and EVERY `X ≥ a`,
`(1000 / (4 * 217621)) * (X / a)^(43/50) ≤ piStarNoThree a X`. -/
theorem piStarNoThree_lower_bound_cycleFree_086 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤ (piStarNoThree a X : ℝ) := by
  have hcert := piStarNoThree_lower_bound_cycleFree_of_cert_wtree cert13 t13_0 t13_1 t13_2 cTree13 wTree13
    rfl rfl cert13_checkParams cert13_checkZip cert13_checkSubW
  intro a ha5 ha3 hcf X haX
  let i : ℕ := (a % 1594323) / 3
  have hi_lt : i < 531441 := by
    have hlt : a % 1594323 < 1594323 := Nat.mod_lt a (by decide)
    dsimp only [i]; omega
  have ha_mod3 : (a % 1594323) % 3 = 2 := by
    have hdvd : 3 ∣ 1594323 := by decide
    rw [Nat.mod_mod_of_dvd a hdvd]; exact ha3
  have hamod : a % 1594323 = 3 * i + 2 := by dsimp only [i]; omega
  simpa [cert13] using hcert i hi_lt a ha5 hamod hcf X haX

/-- **Master Sharp Pointwise `X^{43/50}` (`0.86`) Zero-One Power-Law Dichotomy on EVERY AP `A + B ℕ`**:
for EVERY `A : ℕ`, EVERY `B ≥ 1` (zero coprimality), and EVERY `collatzIter`-invariant
predicate `P` with `¬ P 1`, if `∃ m > 0, P m`, then there exist `c > 0` and `X₀ : ℕ` such that
for ALL `X ≥ X₀`,
`c * X^(43/50) ≤ #{n ∈ Finset.Icc 1 X | P (A + B * n)}`. -/
theorem orbit_invariant_ap_zero_one_086 (A B : ℕ) (hB : 1 ≤ B) {P : ℕ → Prop}
    (hinv : IsCollatzInvariant P) (hnot1 : ¬ P 1)
    (hex : ∃ m : ℕ, 0 < m ∧ P m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card : ℝ) := by
  rcases exists_cycleFree_seed_of_collatz_invariant hinv hnot1 hex with ⟨b, hb5, hb3, hcf, hPb⟩
  rcases exists_pow_two_mul_odd_086 hB with ⟨e, B_odd, hB_eq, hB_odd_m2⟩
  set A₁ := compIter e A
  set M := 3 ^ compOddCount e A * B_odd
  have hM_odd : M % 2 = 1 := by
    have h3 : 3 ^ compOddCount e A % 2 = 1 := by
      induction compOddCount e A with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    dsimp only [M]; rw [Nat.mul_mod, h3, hB_odd_m2]
  set g := M.factorization 3
  set Q := M / 3 ^ g
  set E_Q := Q.totient
  set v := E_Q.factorization 3
  set s := (v + 1 + Q) * E_Q
  set M_tot := 3 ^ s * M
  have hM_tot_pos : 1 ≤ M_tot := by
    have hM1 : 1 ≤ M := by omega
    exact Nat.mul_pos (Nat.pow_pos (by decide)) hM1
  let U : Finset ℕ := (Finset.range M_tot).filter (fun z₀ : ℕ => z₀ % 3 ≠ 0)
  have hU_le : U.card ≤ M_tot := by
    calc U.card ≤ (Finset.range M_tot).card := Finset.card_filter_le _ _
      _ = M_tot := Finset.card_range M_tot
  have hfam_raw := monks_odd_modulus_affine_family A₁ M hM_odd
  let N_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (hfam_raw z₀ hz) else 0
  let cv_fn : ℕ → ℕ := fun z₀ =>
    if hz : z₀ % 3 ≠ 0 then Classical.choose (Classical.choose_spec (hfam_raw z₀ hz)) else 0
  have hfam_spec : ∀ z₀ : ℕ, z₀ % 3 ≠ 0 →
      cv_fn z₀ + 3 ^ s * A₁ < 2 ^ N_fn z₀ ∧
      ∀ z : ℕ, 1 ≤ z → z % M_tot = z₀ % M_tot →
        let t := (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
        1 ≤ t ∧ t ≤ 2 ^ N_fn z₀ * z ∧
        M_tot * t + (cv_fn z₀ + 3 ^ s * A₁) = 2 ^ N_fn z₀ * z ∧
        compIter (N_fn z₀) (A₁ + M * t) = z := by
    intro z₀ hz₀
    have hsp := Classical.choose_spec (Classical.choose_spec (hfam_raw z₀ hz₀))
    simpa [N_fn, cv_fn, hz₀] using hsp
  let C_max : ℕ := U.sup (fun z₀ => 2 ^ N_fn z₀) + 1
  have hCmax_pos : 1 ≤ C_max := Nat.succ_pos _
  have hpow_le_Cmax : ∀ z₀ ∈ U, 2 ^ N_fn z₀ ≤ C_max := fun z₀ hz₀ =>
    le_trans (Finset.le_sup (f := fun z₀ => 2 ^ N_fn z₀) hz₀) (Nat.le_succ _)
  let X₀ : ℕ := max (2 * C_max) (C_max * b + C_max)
  let c : ℝ := ((1000 : ℝ) / (4 * 217621)) /
    ((M_tot : ℝ) * (2 * (C_max : ℝ) * (b : ℝ)) ^ ((43 : ℝ) / 50))
  have hc_pos : 0 < c := by
    have hMtotR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
    have hCmaxR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [c]; positivity
  refine ⟨c, hc_pos, X₀, fun X hX => ?_⟩
  have hX_2C : 2 * C_max ≤ X := le_trans (le_max_left _ _) hX
  have hX_Cb : C_max * b + C_max ≤ X := le_trans (le_max_right _ _) hX
  set Y : ℕ := X / C_max
  have hb_le_Y : b ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr (by rw [mul_comm]; omega)
  have hY_ge2 : 2 ≤ Y := Nat.le_div_iff_mul_le hCmax_pos |>.mpr hX_2C
  have hCY_le_X : C_max * Y ≤ X := Nat.mul_div_le X C_max
  have hX_le_2CY : X ≤ 2 * C_max * Y := by
    have hdm : C_max * Y + X % C_max = X := Nat.div_add_mod X C_max
    have hml : X % C_max < C_max := Nat.mod_lt X hCmax_pos
    have h1 : C_max ≤ C_max * Y := Nat.le_mul_of_pos_right C_max (by omega)
    have h2 : C_max * Y + C_max * Y = 2 * C_max * Y := by ring
    omega
  have hpi_lb := piStarNoThree_lower_bound_cycleFree_086 b hb5 hb3 hcf (Y : ℝ) (by exact_mod_cast hb_le_Y)
  have hmaps_U : ∀ z ∈ piStarNoThreeSet b Y, z % M_tot ∈ U := by
    intro z hz
    simp only [piStarNoThreeSet, Finset.mem_filter] at hz
    simp only [U, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt z hM_tot_pos, ?_⟩
    have h3dvd : 3 ∣ M_tot := by
      have hs1 : 1 ≤ s := by
        have hM1 : 1 ≤ M := by omega
        have hMQ : 3 ^ g * Q = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M 3)
        have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 => by rw [hQ0, mul_zero] at hMQ; omega
        have hEQ1 : 1 ≤ E_Q := Nat.totient_pos.mpr hQ_pos
        exact Nat.mul_pos (by omega : 0 < v + 1 + Q) hEQ1
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
    rw [Nat.mod_mod_of_dvd z h3dvd]
    exact hz.2
  have hU_nonempty : U.Nonempty := by
    have hpos : 0 < (piStarNoThreeSet b Y).card := by
      have h0 : (0 : ℝ) < (piStarNoThree b Y : ℝ) := by
        have hlb_pos : (0 : ℝ) < (1000 : ℝ) / (4 * 217621) * ((Y : ℝ) / (b : ℝ)) ^ ((43 : ℝ) / 50) := by
          have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
          have hYR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        linarith
      exact Nat.cast_pos.mp h0
    rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
    exact ⟨z % M_tot, hmaps_U z hz⟩
  have hsum_fib : (piStarNoThreeSet b Y).card =
      ∑ z₀ ∈ U, ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_U
  have hex_fib : ∃ z₀ ∈ U,
      (piStarNoThreeSet b Y).card ≤
        M_tot * ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card := by
    by_contra hlt_all
    push Not at hlt_all
    have hsum_lt :
        ∑ z₀ ∈ U, M_tot * ((piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)).card <
        ∑ _z₀ ∈ U, (piStarNoThreeSet b Y).card :=
      Finset.sum_lt_sum_of_nonempty hU_nonempty fun z₀ hz₀ => hlt_all z₀ hz₀
    rw [← Finset.mul_sum, ← hsum_fib, Finset.sum_const, smul_eq_mul] at hsum_lt
    have hle_mul : U.card * (piStarNoThreeSet b Y).card ≤ M_tot * (piStarNoThreeSet b Y).card :=
      Nat.mul_le_mul_right _ hU_le
    omega
  rcases hex_fib with ⟨z₀, hz₀U, hfib_ge⟩
  have hz₀_lt : z₀ < M_tot := Finset.mem_range.mp (Finset.mem_filter.mp hz₀U).1
  have hz₀_m3 : z₀ % 3 ≠ 0 := (Finset.mem_filter.mp hz₀U).2
  set F := (piStarNoThreeSet b Y).filter (fun z : ℕ => z % M_tot = z₀)
  let tMap : ℕ → ℕ := fun z => (2 ^ N_fn z₀ * z - (cv_fn z₀ + 3 ^ s * A₁)) / M_tot
  have hcard_le : F.card ≤ ((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card := by
    refine Finset.card_le_card_of_injOn tMap ?_ ?_
    · intro z hz
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz
      have hz_pi := hz.1.1
      unfold piStarSet at hz_pi
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast] at hz_pi
      have hz1 : 1 ≤ z := hz_pi.1.1
      have hzY : z ≤ Y := hz_pi.1.2
      have hz_mod : z % M_tot = z₀ % M_tot := by rw [hz.2, Nat.mod_eq_of_lt hz₀_lt]
      rcases (hfam_spec z₀ hz₀_m3).2 z hz1 hz_mod with ⟨ht1, ht_le, _, hcompN⟩
      have ht_leX : tMap z ≤ X := by
        have h1 : 2 ^ N_fn z₀ * z ≤ C_max * Y :=
          Nat.mul_le_mul (hpow_le_Cmax z₀ hz₀U) hzY
        exact le_trans ht_le (le_trans h1 hCY_le_X)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht1, ht_leX⟩, ?_⟩
      have hcomp_e : compIter e (A + B * tMap z) = A₁ + M * tMap z := by
        have hBt : A + B * tMap z = A + 2 ^ e * (B_odd * tMap z) := by rw [← hB_eq]; ring
        rw [hBt]
        change (compStep^[e]) (A + 2 ^ e * (B_odd * tMap z)) = A₁ + M * tMap z
        rw [compIter_add_pow_two]
        dsimp only [A₁, M, compIter]; ring
      have hcomp_tot : compIter (N_fn z₀ + e) (A + B * tMap z) = z := by
        rw [compIter_add, hcomp_e, hcompN]
      rcases hz_pi.2 with ⟨j, hj, _⟩
      have hcomp_b : compIter (j + (N_fn z₀ + e)) (A + B * tMap z) = b := by
        rw [compIter_add, hcomp_tot, hj]
      have hcol_b : collatzIter (j + (N_fn z₀ + e) + compOddCount (j + (N_fn z₀ + e)) (A + B * tMap z))
          (A + B * tMap z) = b := by
        rw [collatzIter_compIter, hcomp_b]
      exact (hinv _ _).mp (hcol_b.symm ▸ hPb)
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [F, piStarNoThreeSet, Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hz₁1 : 1 ≤ z₁ := by
        have h := hz₁.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hz₂1 : 1 ≤ z₂ := by
        have h := hz₂.1.1; unfold piStarSet at h; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      have hm1 : z₁ % M_tot = z₀ % M_tot := by rw [hz₁.2, Nat.mod_eq_of_lt hz₀_lt]
      have hm2 : z₂ % M_tot = z₀ % M_tot := by rw [hz₂.2, Nat.mod_eq_of_lt hz₀_lt]
      have heq1 := ((hfam_spec z₀ hz₀_m3).2 z₁ hz₁1 hm1).2.2.1
      have heq2 := ((hfam_spec z₀ hz₀_m3).2 z₂ hz₂1 hm2).2.2.1
      dsimp only [tMap] at heq
      have h2N_eq : 2 ^ N_fn z₀ * z₁ = 2 ^ N_fn z₀ * z₂ := by
        rw [← heq1, ← heq2, heq]
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (N_fn z₀)) h2N_eq
  have hMtot_posR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr hM_tot_pos
  have hCmax_posR : (0 : ℝ) < (C_max : ℝ) := Nat.cast_pos.mpr hCmax_pos
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge : (X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ)) ≤ (Y : ℝ) / (b : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hb_posR]
    have hXR : (X : ℝ) ≤ 2 * (C_max : ℝ) * (Y : ℝ) := by exact_mod_cast hX_le_2CY
    nlinarith only [hXR, hb_posR]
  have hrpow_ge : ((X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ))) ^ ((43 : ℝ) / 50) ≤
      ((Y : ℝ) / (b : ℝ)) ^ ((43 : ℝ) / 50) :=
    Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num)
  have hfib_geR : (piStarNoThree b (Y : ℝ) : ℝ) / (M_tot : ℝ) ≤ (F.card : ℝ) := by
    rw [div_le_iff₀ hMtot_posR, mul_comm]
    exact_mod_cast hfib_ge
  have hcard_leR : (F.card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n : ℕ => P (A + B * n))).card : ℝ) := Nat.cast_le.mpr hcard_le
  have hstep1 : c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
      (1000 : ℝ) / (4 * 217621) * ((Y : ℝ) / (b : ℝ)) ^ ((43 : ℝ) / 50) / (M_tot : ℝ) := by
    have hrew : c * (X : ℝ) ^ ((43 : ℝ) / 50) =
        (1000 : ℝ) / (4 * 217621) *
          ((X : ℝ) / (2 * (C_max : ℝ) * (b : ℝ))) ^ ((43 : ℝ) / 50) / (M_tot : ℝ) := by
      dsimp only [c]
      rw [Real.div_rpow (Nat.cast_nonneg X) (by positivity)]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)) hMtot_posR.le
  exact le_trans hstep1 (le_trans (div_le_div_of_nonneg_right hpi_lb hMtot_posR.le)
    (le_trans hfib_geR hcard_leR))

/-- **AP Zero-One Law #1 (`¬ ReachesOne` on `A + B ℕ`, `γ = 43/50 = 0.86`)**. -/
theorem not_reachesOne_ap_zero_one_086 (A B : ℕ) (hB : 1 ≤ B) (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n))).card : ℝ) := by
  have hex : ∃ m : ℕ, 0 < m ∧ ¬ ReachesOne m := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_ap_zero_one_086 A B hB
      (fun k n => not_congr (reachesOne_collatzIter_iff k n)) (not_not.mpr reachesOne_one) hex with
    ⟨c, hc, X₀, hlb⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hfeq :
      @Finset.filter ℕ (fun n : ℕ => ¬ ReachesOne (A + B * n))
        (Classical.decPred _) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n)) := by
    ext n; simp only [Finset.mem_filter]
  simpa only [hfeq] using hlb X hX

/-- **AP Contrapositive Reduction #1 (`collatzConjecture_of_ap_little_o_086`)**:
if on ANY single arithmetic progression `A + B ℕ` (`B ≥ 1`),
`liminf #{n ∈ [1, X] | ¬ ReachesOne (A + B * n)} / X^(43/50) = 0`, then full `CollatzConjecture` holds. -/
theorem collatzConjecture_of_ap_little_o_086 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ ReachesOne (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_ap_zero_one_086 A B hB hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #2 (`DivergentOrbit` on `A + B ℕ`, `γ = 43/50 = 0.86`)**. -/
theorem divergentOrbit_ap_zero_one_086 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ DivergentOrbit m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => DivergentOrbit (A + B * n))).card : ℝ) :=
  orbit_invariant_ap_zero_one_086 A B hB divergentOrbit_collatzIter_iff
    (fun h => divergentOrbit_not_reachesOne h reachesOne_one) hex

/-- **AP Contrapositive Reduction #2 (`no_divergentOrbit_of_ap_little_o_086`)**. -/
theorem no_divergentOrbit_of_ap_little_o_086 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => DivergentOrbit (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ m : ℕ, 0 < m → ¬ DivergentOrbit m := by
  intro m hm hdiv
  rcases divergentOrbit_ap_zero_one_086 A B hB ⟨m, hm, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #3 (`ReachesNontrivialCycle` on `A + B ℕ`, `γ = 43/50 = 0.86`)**. -/
theorem reachesNontrivialCycle_ap_zero_one_086 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ ReachesNontrivialCycle m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesNontrivialCycle (A + B * n))).card : ℝ) :=
  orbit_invariant_ap_zero_one_086 A B hB reachesNontrivialCycle_collatzIter_iff_086
    (fun h => (reachesNontrivialCycle_iff_bounded_and_not_reachesOne.mp h).2 reachesOne_one) hex

/-- **AP Contrapositive Reduction #3 (`no_nontrivialCycle_of_ap_little_o_086`)**. -/
theorem no_nontrivialCycle_of_ap_little_o_086 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => ReachesNontrivialCycle (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ m : ℕ, 0 < m → ¬ ReachesNontrivialCycle m := by
  intro m hm hrc
  rcases reachesNontrivialCycle_ap_zero_one_086 A B hB ⟨m, hm, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **AP Zero-One Law #4 (`OscillatingUnboundedOrbit` on `A + B ℕ`, `γ = 43/50 = 0.86`)**. -/
theorem oscillatingUnboundedOrbit_ap_zero_one_086 (A B : ℕ) (hB : 1 ≤ B)
    (hex : ∃ m : ℕ, 0 < m ∧ OscillatingUnboundedOrbit m) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => OscillatingUnboundedOrbit (A + B * n))).card : ℝ) :=
  orbit_invariant_ap_zero_one_086 A B hB oscillatingUnboundedOrbit_collatzIter_iff
    (fun h => h.1 (isBoundedOrbit_of_reachesOne reachesOne_one)) hex

/-- **AP Contrapositive Reduction #4 (`no_oscillatingUnbounded_of_ap_little_o_086`)**. -/
theorem no_oscillatingUnbounded_of_ap_little_o_086 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ => OscillatingUnboundedOrbit (A + B * n))).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ m : ℕ, 0 < m → ¬ OscillatingUnboundedOrbit m := by
  intro m hm hosc
  rcases oscillatingUnboundedOrbit_ap_zero_one_086 A B hB ⟨m, hm, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end APZeroOne086

end
