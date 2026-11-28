module

public import Collatz.CycleAmplitudeStrip
public import Collatz.NegativeCollatzMCycles
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Negative `3x + 1` (`3x - 1`) `m`-Cycle World Records: Pure-Kernel `2 ^ 22` Sieve, Unconditional `1 ≤ m ≤ 27`, & Conditional `2 ^ 71 ⇒ 97` / `2 ^ 80 ⇒ 110`

This standalone module pushes the complete unconditional classification and conditional scaling
ladder for negative `3x + 1` (`ℤ_{< 0}`, equivalently positive `3x - 1` on `ℕ⁺`) `m`-cycles to
new formal world records, using standard Lean foundations only (`{propext, Classical.choice, Quot.sound}`):

1. **Part 1 — Pure-Kernel `rfl` `3x - 1` Verification up to `2 ^ 22 = 4,194,304`** (default heartbeats):
   - Extends `NegativeCollatzMCycles.reachesNegAttractors_le_two_pow_20` across `[2 ^ 20, 2 ^ 22)`
     via `48` balanced kernel-checked `negSieveTree14` chunks (`q₀ = 64, 68, …, 252`, `stepDepth = 5`,
     since every surviving residue in `[2 ^ 20, 2 ^ 22)` drops strictly below `n` within `≤ 24`
     `negStep3` steps!), proving:
     * `reachesNegAttractors_le_two_pow_22 : ∀ n, 1 ≤ n → n ≤ 2 ^ 22 → ReachesNegAttractors n`,
     * `compIterInt_neg_reaches_attractors_le_two_pow_22 : ∀ n, 1 ≤ n → n ≤ 2 ^ 22 → ∃ k, compIterInt k (-(n : ℤ)) ∈ ({-1, -5, -17} : Finset ℤ)`.
2. **Part 2 — Single-Step Lower-Side Semiconvergent Engine & Exact 1-Cut / 2-Cut Sorted-Valleys Bounds**:
   - Proves the inductive lower-side semiconvergent minimum-gap theorem
     `real_semiconvergent_min_gap_lower`: any unimodular convergent bracket `p_hi * q_lo = p_lo * q_hi + 1`
     and any semiconvergent index `t : ℕ` yields `q_lo + (t + 1) * q_hi ≤ K` in a single step,
     packaged with both 50-digit `Log23CF` (`negMCycle_K_ge_of_semiconvergent_lower`) and
     145-digit `CycleAmplitudeStrip` (`negMCycle_K_ge_of_semiconvergent_lower145`) pure-`ℕ` certificates.
   - Proves the exact **2-cut sorted-valleys bound** (`negMCycle_log_gap_two_cut`,
     `negMCycle_rat_gap_two_cut`) via 3-tier Abel summation:
     `C.K * log 3 - C.S * log 2 < (r₁ - 1) / L_lo + (r₂ - r₁) / B₁ + (M + 1 - r₂) / B₂`,
     plus its sharp 1-cut specialization (`negMCycle_log_gap_one_cut`, `negMCycle_rat_gap_one_cut`).
3. **Part 3 — Unconditional Complete Negative `3x + 1` `m`-Cycle Classification for ALL `1 ≤ m ≤ 27`** (`+7` New Unconditional `m`-Cycles!):
   - Certifies the 6-step sharp `-c₀` single-cut lower-side CF chain
     (`111,202 → 3,350,331 → 8,685,367 → 10,209,663 → 32,153,285 → 225,644,606 → False`), proving
     `no_negMCycle_le_27_of_min_ge_two_pow_22`, `no_nonAttractor_negMCycle_le_27_unconditional`,
     `classify_negMCycle_le_27_unconditional`, `classify_primitive_negMCycle_le_27_unconditional`,
     and `no_primitive_negMCycle_3_to_27_unconditional`.
4. **Part 4 — Conditional World-Record Ladder (`2 ^ 71 ⇒ m ≤ 97`, `2 ^ 80 ⇒ m ≤ 110`)**:
   - Under `2 ^ 71`, where 1-cut stalls, the 2-cut sorted-valleys engine breaks through in 5 steps
     (`2.28e19 → 1.28e20 → 9.50e20 → 4.86e21 → 7.00e22 → False`), proving
     `neg_cond_2pow71_no_mCycle_le_97` (`+6` above Hercher `91`!).
   - Under `2 ^ 80`, a 4-step sharp 1-cut chain culminating in a 145-digit convergent certificate
     (`7.74e21 → 9.73e23 → 1.69e24 → 1.75e26 → False`) proves
     `neg_cond_2pow80_no_mCycle_le_110` (`+8` above `102`!).
5. **Part 5 — Master Capstone**: `negative_collatz_mcycles_record27_master`.
-/

@[expose] public section

open scoped BigOperators

namespace NegativeCollatzMCyclesRecord27

/-!
## Part 1: Pure-Kernel `rfl` `3x - 1` Verification up to `2 ^ 22 = 4,194,304`
-/

section Part1TwoPow22Sieve

private theorem neg_chunk_16 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 64 = true := rfl
private theorem neg_chunk_17 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 68 = true := rfl
private theorem neg_chunk_18 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 72 = true := rfl
private theorem neg_chunk_19 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 76 = true := rfl
private theorem neg_chunk_20 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 80 = true := rfl
private theorem neg_chunk_21 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 84 = true := rfl
private theorem neg_chunk_22 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 88 = true := rfl
private theorem neg_chunk_23 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 92 = true := rfl
private theorem neg_chunk_24 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 96 = true := rfl
private theorem neg_chunk_25 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 100 = true := rfl
private theorem neg_chunk_26 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 104 = true := rfl
private theorem neg_chunk_27 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 108 = true := rfl
private theorem neg_chunk_28 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 112 = true := rfl
private theorem neg_chunk_29 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 116 = true := rfl
private theorem neg_chunk_30 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 120 = true := rfl
private theorem neg_chunk_31 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 124 = true := rfl

private theorem neg_chunk_32 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 128 = true := rfl
private theorem neg_chunk_33 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 132 = true := rfl
private theorem neg_chunk_34 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 136 = true := rfl
private theorem neg_chunk_35 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 140 = true := rfl
private theorem neg_chunk_36 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 144 = true := rfl
private theorem neg_chunk_37 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 148 = true := rfl
private theorem neg_chunk_38 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 152 = true := rfl
private theorem neg_chunk_39 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 156 = true := rfl
private theorem neg_chunk_40 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 160 = true := rfl
private theorem neg_chunk_41 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 164 = true := rfl
private theorem neg_chunk_42 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 168 = true := rfl
private theorem neg_chunk_43 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 172 = true := rfl
private theorem neg_chunk_44 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 176 = true := rfl
private theorem neg_chunk_45 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 180 = true := rfl
private theorem neg_chunk_46 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 184 = true := rfl
private theorem neg_chunk_47 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 188 = true := rfl

private theorem neg_chunk_48 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 192 = true := rfl
private theorem neg_chunk_49 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 196 = true := rfl
private theorem neg_chunk_50 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 200 = true := rfl
private theorem neg_chunk_51 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 204 = true := rfl
private theorem neg_chunk_52 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 208 = true := rfl
private theorem neg_chunk_53 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 212 = true := rfl
private theorem neg_chunk_54 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 216 = true := rfl
private theorem neg_chunk_55 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 220 = true := rfl
private theorem neg_chunk_56 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 224 = true := rfl
private theorem neg_chunk_57 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 228 = true := rfl
private theorem neg_chunk_58 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 232 = true := rfl
private theorem neg_chunk_59 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 236 = true := rfl
private theorem neg_chunk_60 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 240 = true := rfl
private theorem neg_chunk_61 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 244 = true := rfl
private theorem neg_chunk_62 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 248 = true := rfl
private theorem neg_chunk_63 : checkNegPow2Blocks 7 (2 ^ 14) negSieveTree14 2 252 = true := rfl

private theorem no_negMinCounterexample_slab1 {n : ℕ} (hmin : NegMinCounterexample n)
    (hlo : 64 * 2 ^ 14 ≤ n) (hhi : n < 128 * 2 ^ 14) : False := by
  by_cases h96 : n < 96 * 2 ^ 14
  · by_cases h80 : n < 80 * 2 ^ 14
    · by_cases h72 : n < 72 * 2 ^ 14
      · by_cases h68 : n < 68 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_16 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_17 hmin (by omega) (by omega)
      · by_cases h76 : n < 76 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_18 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_19 hmin (by omega) (by omega)
    · by_cases h88 : n < 88 * 2 ^ 14
      · by_cases h84 : n < 84 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_20 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_21 hmin (by omega) (by omega)
      · by_cases h92 : n < 92 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_22 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_23 hmin (by omega) (by omega)
  · by_cases h112 : n < 112 * 2 ^ 14
    · by_cases h104 : n < 104 * 2 ^ 14
      · by_cases h100 : n < 100 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_24 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_25 hmin (by omega) (by omega)
      · by_cases h108 : n < 108 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_26 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_27 hmin (by omega) (by omega)
    · by_cases h120 : n < 120 * 2 ^ 14
      · by_cases h116 : n < 116 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_28 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_29 hmin (by omega) (by omega)
      · by_cases h124 : n < 124 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_30 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_31 hmin (by omega) (by omega)

private theorem no_negMinCounterexample_slab2 {n : ℕ} (hmin : NegMinCounterexample n)
    (hlo : 128 * 2 ^ 14 ≤ n) (hhi : n < 192 * 2 ^ 14) : False := by
  by_cases h160 : n < 160 * 2 ^ 14
  · by_cases h144 : n < 144 * 2 ^ 14
    · by_cases h136 : n < 136 * 2 ^ 14
      · by_cases h132 : n < 132 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_32 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_33 hmin (by omega) (by omega)
      · by_cases h140 : n < 140 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_34 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_35 hmin (by omega) (by omega)
    · by_cases h152 : n < 152 * 2 ^ 14
      · by_cases h148 : n < 148 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_36 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_37 hmin (by omega) (by omega)
      · by_cases h156 : n < 156 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_38 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_39 hmin (by omega) (by omega)
  · by_cases h176 : n < 176 * 2 ^ 14
    · by_cases h168 : n < 168 * 2 ^ 14
      · by_cases h164 : n < 164 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_40 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_41 hmin (by omega) (by omega)
      · by_cases h172 : n < 172 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_42 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_43 hmin (by omega) (by omega)
    · by_cases h184 : n < 184 * 2 ^ 14
      · by_cases h180 : n < 180 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_44 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_45 hmin (by omega) (by omega)
      · by_cases h188 : n < 188 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_46 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_47 hmin (by omega) (by omega)

private theorem no_negMinCounterexample_slab3 {n : ℕ} (hmin : NegMinCounterexample n)
    (hlo : 192 * 2 ^ 14 ≤ n) (hhi : n < 256 * 2 ^ 14) : False := by
  by_cases h224 : n < 224 * 2 ^ 14
  · by_cases h208 : n < 208 * 2 ^ 14
    · by_cases h200 : n < 200 * 2 ^ 14
      · by_cases h196 : n < 196 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_48 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_49 hmin (by omega) (by omega)
      · by_cases h204 : n < 204 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_50 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_51 hmin (by omega) (by omega)
    · by_cases h216 : n < 216 * 2 ^ 14
      · by_cases h212 : n < 212 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_52 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_53 hmin (by omega) (by omega)
      · by_cases h220 : n < 220 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_54 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_55 hmin (by omega) (by omega)
  · by_cases h240 : n < 240 * 2 ^ 14
    · by_cases h232 : n < 232 * 2 ^ 14
      · by_cases h228 : n < 228 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_56 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_57 hmin (by omega) (by omega)
      · by_cases h236 : n < 236 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_58 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_59 hmin (by omega) (by omega)
    · by_cases h248 : n < 248 * 2 ^ 14
      · by_cases h244 : n < 244 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_60 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_61 hmin (by omega) (by omega)
      · by_cases h252 : n < 252 * 2 ^ 14
        · exact not_negMinCounterexample_of_chunk neg_chunk_62 hmin (by omega) (by omega)
        · exact not_negMinCounterexample_of_chunk neg_chunk_63 hmin (by omega) (by omega)

private theorem no_negMinCounterexample_lt_two_pow_22 {n : ℕ}
    (hmin : NegMinCounterexample n) (hlt : n < 2 ^ 22) : False := by
  by_cases h20 : n ≤ 2 ^ 20
  · exact hmin.not_reaches (reachesNegAttractors_le_two_pow_20 n hmin.pos h20)
  · by_cases h128 : n < 128 * 2 ^ 14
    · exact no_negMinCounterexample_slab1 hmin (by omega) h128
    · by_cases h192 : n < 192 * 2 ^ 14
      · exact no_negMinCounterexample_slab2 hmin (by omega) h192
      · exact no_negMinCounterexample_slab3 hmin (by omega) (by omega)

/-- **Pure-Kernel Unconditional Bounded `3x - 1` Verification up to `2 ^ 22 = 4,194,304`**:
every positive integer `1 ≤ n ≤ 2 ^ 22` reaches `{1, 5, 17}` under `negCompIter`. -/
theorem reachesNegAttractors_le_two_pow_22 (n : ℕ) (h1 : 1 ≤ n) (hle : n ≤ 2 ^ 22) :
    ReachesNegAttractors n := by
  classical
  have hlt_all : ∀ m, 1 ≤ m → m < 2 ^ 22 → ReachesNegAttractors m := by
    by_contra hfail
    push Not at hfail
    have hex : ∃ m, 1 ≤ m ∧ m < 2 ^ 22 ∧ ¬ ReachesNegAttractors m := hfail
    let m₀ := Nat.find hex
    have hm₀ := Nat.find_spec hex
    have hmin : NegMinCounterexample m₀ :=
      ⟨hm₀.1, hm₀.2.2, fun k hk1 hkm => by
        by_contra hnr
        exact Nat.find_min hex hkm ⟨hk1, lt_trans hkm hm₀.2.1, hnr⟩⟩
    exact no_negMinCounterexample_lt_two_pow_22 hmin hm₀.2.1
  by_cases hlt : n < 2 ^ 22
  · exact hlt_all n h1 hlt
  · have heq : n = 2 ^ 22 := by omega
    subst heq
    have hhalf := hlt_all (2 ^ 21) (by omega) (by omega)
    rcases hhalf with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [negCompIter_succ]
    have hstep : negCompStep (2 ^ 22) = 2 ^ 21 := by decide
    rwa [hstep]

/-- **Reflected Negative `3x + 1` Bounded Verification up to `-2 ^ 22 = -4,194,304`**:
every negative integer `-2 ^ 22 ≤ -n ≤ -1` reaches `{-1, -5, -17}` under `compIterInt`. -/
theorem compIterInt_neg_reaches_attractors_le_two_pow_22 (n : ℕ) (h1 : 1 ≤ n) (hle : n ≤ 2 ^ 22) :
    ∃ k, compIterInt k (-(n : ℤ)) ∈ ({-1, -5, -17} : Finset ℤ) := by
  rcases reachesNegAttractors_le_two_pow_22 n h1 hle with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [compIterInt_neg_ofNat]
  simp only [negAttractorSeeds, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
  rcases hk with h | h | h <;> rw [h] <;> decide

end Part1TwoPow22Sieve

/-!
## Part 2: Single-Step Lower-Side Semiconvergent Engine & Exact 1-Cut / 2-Cut Sorted-Valleys Bounds
-/

section Part2SemiconvergentAndTwoCutEngine

/-- **Inductive Lower-Side Semiconvergent Minimum-Gap Theorem**:
for any unimodular convergent bracket `p_hi * q_lo = p_lo * q_hi + 1` with `0 < q_lo ≤ q_hi` and
`q_hi * log 3 < p_hi * log 2`, and ANY semiconvergent index `t : ℕ`, whenever
`0 < K * log 3 - S * log 2 < (q_lo + t * q_hi) * log 3 - (p_lo + t * p_hi) * log 2` (`0 < K`),
we immediately obtain `q_lo + (t + 1) * q_hi ≤ K` in a single step with zero prior lower bound on `K`. -/
theorem real_semiconvergent_min_gap_lower {p_lo q_lo p_hi q_hi K S : ℕ}
    (hunimod : p_hi * q_lo = p_lo * q_hi + 1)
    (hq_pos : 0 < q_lo) (hq_le : q_lo ≤ q_hi)
    (hhigh : (q_hi : ℝ) * Real.log 3 < (p_hi : ℝ) * Real.log 2)
    (hK : 0 < K) (hpos : 0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) :
    ∀ t : ℕ,
      (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 <
        ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 - ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 →
      q_lo + (t + 1) * q_hi ≤ K := by
  intro t
  induction t with
  | zero =>
    intro hlt_gap
    simp only [zero_mul, add_zero, zero_add, one_mul] at hlt_gap ⊢
    have hlow : (p_lo : ℝ) * Real.log 2 < (q_lo : ℝ) * Real.log 3 := by linarith
    by_contra hltK; push Not at hltK
    have hmin := real_unimodular_second_kind_min_gap_lower hunimod hq_pos hq_le hlow hhigh hK hltK hpos
    linarith
  | succ t ih =>
    intro hlt_gap
    have hstep_dec :
        ((q_lo + (t + 1) * q_hi : ℕ) : ℝ) * Real.log 3 -
            ((p_lo + (t + 1) * p_hi : ℕ) : ℝ) * Real.log 2 <
          ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 -
            ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      linarith
    have hK_ge : q_lo + (t + 1) * q_hi ≤ K := ih (lt_trans hlt_gap hstep_dec)
    set p₀ : ℕ := p_lo + (t + 1) * p_hi
    set q₀ : ℕ := q_lo + (t + 1) * q_hi
    have hunimod' : p_hi * q₀ = p₀ * q_hi + 1 := by
      dsimp only [p₀, q₀]
      calc
        p_hi * (q_lo + (t + 1) * q_hi) = p_hi * q_lo + (t + 1) * p_hi * q_hi := by ring
        _ = (p_lo * q_hi + 1) + (t + 1) * p_hi * q_hi := by rw [hunimod]
        _ = (p_lo + (t + 1) * p_hi) * q_hi + 1 := by ring
    have hq0_posR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by dsimp only [q₀]; omega)
    have hgap0_pos : 0 < (q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2 := by
      dsimp only [p₀, q₀]; linarith
    have hbound :
        (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
          (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) := by
      have h1 : (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
          (q₀ : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) :=
        mul_lt_mul_of_pos_left hlt_gap hq0_posR
      have h2 : (q₀ : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) ≤
          (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK_ge) (le_of_lt hgap0_pos)
      linarith
    have hpush := real_farey_sandwich_step_lower hunimod' hhigh hK hpos hbound
    have heq : q₀ + q_hi = q_lo + (t + 1 + 1) * q_hi := by dsimp only [q₀]; ring
    omega

/-- **50-Digit Lower-Side Semiconvergent Push (`Log23CF`)**:
certifies `q_lo + (t + 1) * q_hi ≤ C.K` directly from `(M_den : ℝ) * (C.K * log 3 - C.S * log 2) ≤ M_num`
for any even/odd convergent bracket `(p_lo, q_lo), (p_hi, q_hi)` and semiconvergent index `t : ℕ`. -/
theorem negMCycle_K_ge_of_semiconvergent_lower {m p_lo q_lo p_hi q_hi t c M_num M_den : ℕ}
    (hunimod : p_hi * q_lo = p_lo * q_hi + 1)
    (hq_pos : 0 < q_lo) (hq_le : q_lo ≤ q_hi) (hMd_pos : 0 < M_den)
    (hhigh_cert : q_hi * log3NumHi + 1 ≤ p_hi * log2NumLo)
    (hlow_cert : (p_lo + t * p_hi) * log2NumHi + c ≤ (q_lo + t * q_hi) * log3NumLo)
    (hdom_cert : M_num * 10 ^ 50 + 1 ≤ M_den * c)
    (C : NegMCycle m)
    (hrat : (M_den : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) ≤ (M_num : ℝ)) :
    q_lo + (t + 1) * q_hi ≤ C.K := by
  have hS50 : (0 : ℝ) < (10 : ℝ) ^ (50 : ℕ) := by positivity
  have hhigh : (q_hi : ℝ) * Real.log 3 < (p_hi : ℝ) * Real.log 2 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hcertR : (q_hi : ℝ) * (log3NumHi : ℝ) + 1 ≤ (p_hi : ℝ) * (log2NumLo : ℝ) := by
      exact_mod_cast hhigh_cert
    have h1 : (q_hi : ℝ) * Real.log 3 ≤ (q_hi : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h3) (Nat.cast_nonneg _)
    have h4 : (p_hi : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) ≤ (p_hi : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have hstrict : (q_hi : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) <
        (p_hi : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hgap_lo :
      (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) <
        ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 - ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hcertR :
        ((p_lo + t * p_hi : ℕ) : ℝ) * (log2NumHi : ℝ) + (c : ℝ) ≤
          ((q_lo + t * q_hi : ℕ) : ℝ) * (log3NumLo : ℝ) := by exact_mod_cast hlow_cert
    have hqt_posR : (0 : ℝ) < ((q_lo + t * q_hi : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 :
        ((q_lo + t * q_hi : ℕ) : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) <
          ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 := mul_lt_mul_of_pos_left h3 hqt_posR
    have h4 :
        ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 ≤
          ((p_lo + t * p_hi : ℕ) : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have hdiv :
        (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) ≤
          ((q_lo + t * q_hi : ℕ) : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ (50 : ℕ)) -
            ((p_lo + t * p_hi : ℕ) : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ (50 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right hS50]
      linarith
    linarith
  have hMd_posR : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd_pos
  have hΛ_le : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    rw [le_div_iff₀' hMd_posR]; exact hrat
  have hdomR : (M_num : ℝ) * (10 : ℝ) ^ (50 : ℕ) + 1 ≤ (M_den : ℝ) * (c : ℝ) := by
    exact_mod_cast hdom_cert
  have hlt_c : (M_num : ℝ) / (M_den : ℝ) < (c : ℝ) / (10 : ℝ) ^ (50 : ℕ) := by
    rw [div_lt_div_iff₀ hMd_posR hS50]; linarith
  exact real_semiconvergent_min_gap_lower hunimod hq_pos hq_le hhigh C.K_pos
    (negMCycle_log_gap_pos C) t (lt_trans (lt_of_le_of_lt hΛ_le hlt_c) hgap_lo)

/-- **145-Digit Lower-Side Semiconvergent Push (`CycleAmplitudeStrip`)**:
high-precision counterpart of `negMCycle_K_ge_of_semiconvergent_lower` using the committed
145-digit `log2NumLo145 / log2NumHi145 / log3NumLo145 / log3NumHi145` bounds for convergents
past `q_{46} ≈ 10^{24}`. -/
theorem negMCycle_K_ge_of_semiconvergent_lower145 {m p_lo q_lo p_hi q_hi t c M_num M_den : ℕ}
    (hunimod : p_hi * q_lo = p_lo * q_hi + 1)
    (hq_pos : 0 < q_lo) (hq_le : q_lo ≤ q_hi) (hMd_pos : 0 < M_den)
    (hhigh_cert : q_hi * log3NumHi145 + 1 ≤ p_hi * log2NumLo145)
    (hlow_cert : (p_lo + t * p_hi) * log2NumHi145 + c ≤ (q_lo + t * q_hi) * log3NumLo145)
    (hdom_cert : M_num * 10 ^ 145 + 1 ≤ M_den * c)
    (C : NegMCycle m)
    (hrat : (M_den : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) ≤ (M_num : ℝ)) :
    q_lo + (t + 1) * q_hi ≤ C.K := by
  have hS145 : (0 : ℝ) < (10 : ℝ) ^ (145 : ℕ) := by positivity
  have hhigh : (q_hi : ℝ) * Real.log 3 < (p_hi : ℝ) * Real.log 2 := by
    have h2 := log2_gt_lo145
    have h3 := log3_lt_hi145
    have hcertR : (q_hi : ℝ) * (log3NumHi145 : ℝ) + 1 ≤ (p_hi : ℝ) * (log2NumLo145 : ℝ) := by
      exact_mod_cast hhigh_cert
    have h1 : (q_hi : ℝ) * Real.log 3 ≤ (q_hi : ℝ) * ((log3NumHi145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h3) (Nat.cast_nonneg _)
    have h4 : (p_hi : ℝ) * ((log2NumLo145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) ≤ (p_hi : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have hstrict : (q_hi : ℝ) * ((log3NumHi145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) <
        (p_hi : ℝ) * ((log2NumLo145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS145]
      linarith
    linarith
  have hgap_lo :
      (c : ℝ) / (10 : ℝ) ^ (145 : ℕ) <
        ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 - ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 := by
    have h2 := log2_lt_hi145
    have h3 := log3_gt_lo145
    have hcertR :
        ((p_lo + t * p_hi : ℕ) : ℝ) * (log2NumHi145 : ℝ) + (c : ℝ) ≤
          ((q_lo + t * q_hi : ℕ) : ℝ) * (log3NumLo145 : ℝ) := by exact_mod_cast hlow_cert
    have hqt_posR : (0 : ℝ) < ((q_lo + t * q_hi : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 :
        ((q_lo + t * q_hi : ℕ) : ℝ) * ((log3NumLo145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) <
          ((q_lo + t * q_hi : ℕ) : ℝ) * Real.log 3 := mul_lt_mul_of_pos_left h3 hqt_posR
    have h4 :
        ((p_lo + t * p_hi : ℕ) : ℝ) * Real.log 2 ≤
          ((p_lo + t * p_hi : ℕ) : ℝ) * ((log2NumHi145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg _)
    have hdiv :
        (c : ℝ) / (10 : ℝ) ^ (145 : ℕ) ≤
          ((q_lo + t * q_hi : ℕ) : ℝ) * ((log3NumLo145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) -
            ((p_lo + t * p_hi : ℕ) : ℝ) * ((log2NumHi145 : ℝ) / (10 : ℝ) ^ (145 : ℕ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right hS145]
      linarith
    linarith
  have hMd_posR : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd_pos
  have hΛ_le : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ≤ (M_num : ℝ) / (M_den : ℝ) := by
    rw [le_div_iff₀' hMd_posR]; exact hrat
  have hdomR : (M_num : ℝ) * (10 : ℝ) ^ (145 : ℕ) + 1 ≤ (M_den : ℝ) * (c : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hdom_cert
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hlt_c : (M_num : ℝ) / (M_den : ℝ) < (c : ℝ) / (10 : ℝ) ^ (145 : ℕ) := by
    rw [div_lt_div_iff₀ hMd_posR hS145]; linarith
  exact real_semiconvergent_min_gap_lower hunimod hq_pos hq_le hhigh C.K_pos
    (negMCycle_log_gap_pos C) t (lt_trans (lt_of_le_of_lt hΛ_le hlt_c) hgap_lo)

/-- **Exact 2-Cut Sorted-Valleys Logarithmic Gap Bound**:
for any `C : NegMCycle m` (`m ≤ M`), any two sorted valley thresholds `1 ≤ r₁ ≤ r₂ ≤ M + 1` and
monotone lower bounds `1 ≤ L_lo ≤ B₁ ≤ B₂`, if every valley satisfies `L_lo ≤ C.x i - 1`, fewer
than `r₁` valleys fall below `B₁`, and fewer than `r₂` valleys fall below `B₂`, then by 3-tier
Abel summation:
`C.K * Real.log 3 - C.S * Real.log 2 < (r₁ - 1) / L_lo + (r₂ - r₁) / B₁ + (M + 1 - r₂) / B₂`. -/
theorem negMCycle_log_gap_two_cut {m M r₁ r₂ L_lo B₁ B₂ : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2M : r₂ ≤ M + 1)
    (hLlo : 1 ≤ L_lo) (hLB1 : L_lo ≤ B₁) (hB12 : B₁ ≤ B₂)
    (C : NegMCycle m) (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i - 1)
    (hcard1 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₁)).card < r₁)
    (hcard2 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₂)).card < r₂) :
    (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 <
      ((r₁ - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) / (B₁ : ℝ) +
        ((M + 1 - r₂ : ℕ) : ℝ) / (B₂ : ℝ) := by
  set S₁ := Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₁)
  set S₁₂ := Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₂)
  set S₂ := S₁₂ \ S₁
  set S₃ := (Finset.univ : Finset (Fin m)) \ S₁₂
  have hsub : S₁ ⊆ S₁₂ := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hB12⟩
  let f : Fin m → ℝ := fun i => (1 : ℝ) / ((C.x i - 1 : ℕ) : ℝ)
  have hsum_split : ∑ i : Fin m, f i = (∑ i ∈ S₁, f i) + (∑ i ∈ S₂, f i) + (∑ i ∈ S₃, f i) := by
    have h1 : ∑ i ∈ S₂, f i + ∑ i ∈ S₁, f i = ∑ i ∈ S₁₂, f i := Finset.sum_sdiff hsub
    have h2 : ∑ i ∈ S₃, f i + ∑ i ∈ S₁₂, f i = ∑ i ∈ (Finset.univ : Finset (Fin m)), f i :=
      Finset.sum_sdiff (Finset.subset_univ S₁₂)
    linarith
  have hLpos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
  have hB1pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB2pos : (0 : ℝ) < (B₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_le : ∑ i ∈ S₁, f i ≤ (S₁.card : ℝ) / (L_lo : ℝ) := by
    calc
      ∑ i ∈ S₁, f i ≤ ∑ _i ∈ S₁, (1 : ℝ) / (L_lo : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        exact one_div_le_one_div_of_le hLpos (Nat.cast_le.mpr (hx_lo i))
      _ = (S₁.card : ℝ) / (L_lo : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hS2_le : ∑ i ∈ S₂, f i ≤ (S₂.card : ℝ) / (B₁ : ℝ) := by
    calc
      ∑ i ∈ S₂, f i ≤ ∑ _i ∈ S₂, (1 : ℝ) / (B₁ : ℝ) := by
        apply Finset.sum_le_sum; intro i hi
        have hnot1 : i ∉ S₁ := (Finset.mem_sdiff.mp hi).2
        have hge : B₁ ≤ C.x i - 1 := by
          by_contra hlt; push Not at hlt
          exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact one_div_le_one_div_of_le hB1pos (Nat.cast_le.mpr hge)
      _ = (S₂.card : ℝ) / (B₁ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hS3_le : ∑ i ∈ S₃, f i ≤ (S₃.card : ℝ) / (B₂ : ℝ) := by
    calc
      ∑ i ∈ S₃, f i ≤ ∑ _i ∈ S₃, (1 : ℝ) / (B₂ : ℝ) := by
        apply Finset.sum_le_sum; intro i hi
        have hnot12 : i ∉ S₁₂ := (Finset.mem_sdiff.mp hi).2
        have hge : B₂ ≤ C.x i - 1 := by
          by_contra hlt; push Not at hlt
          exact hnot12 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact one_div_le_one_div_of_le hB2pos (Nat.cast_le.mpr hge)
      _ = (S₃.card : ℝ) / (B₂ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard12 : S₂.card + S₁.card = S₁₂.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  have hcard123 : S₃.card + S₁₂.card = m := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ S₁₂), Finset.card_univ, Fintype.card_fin]
  have ha_le : (S₁.card : ℝ) ≤ ((r₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S₁.card ≤ r₁ - 1)
  have hab_le : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ ((r₂ - 1 : ℕ) : ℝ) := by
    have : S₁.card + S₂.card ≤ r₂ - 1 := by omega
    exact_mod_cast this
  have habc_le : (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) ≤ (M : ℝ) := by
    have : S₁.card + S₂.card + S₃.card ≤ M := by omega
    exact_mod_cast this
  have hinv1 : (1 : ℝ) / (B₁ : ℝ) ≤ (1 : ℝ) / (L_lo : ℝ) :=
    one_div_le_one_div_of_le hLpos (Nat.cast_le.mpr hLB1)
  have hinv2 : (1 : ℝ) / (B₂ : ℝ) ≤ (1 : ℝ) / (B₁ : ℝ) :=
    one_div_le_one_div_of_le hB1pos (Nat.cast_le.mpr hB12)
  have hinv3 : (0 : ℝ) ≤ (1 : ℝ) / (B₂ : ℝ) := by positivity
  have hr12_cast : ((r₁ - 1 : ℕ) : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) = ((r₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (r₁ - 1) + (r₂ - r₁) = r₂ - 1)
  have hr2M_cast : ((r₂ - 1 : ℕ) : ℝ) + ((M + 1 - r₂ : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast (by omega : (r₂ - 1) + (M + 1 - r₂) = M)
  have habel_lhs :
      (S₁.card : ℝ) / (L_lo : ℝ) + (S₂.card : ℝ) / (B₁ : ℝ) + (S₃.card : ℝ) / (B₂ : ℝ) =
        (S₁.card : ℝ) * ((1 : ℝ) / (L_lo : ℝ) - (1 : ℝ) / (B₁ : ℝ)) +
          ((S₁.card : ℝ) + (S₂.card : ℝ)) * ((1 : ℝ) / (B₁ : ℝ) - (1 : ℝ) / (B₂ : ℝ)) +
          ((S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ)) * ((1 : ℝ) / (B₂ : ℝ)) := by ring
  have habel_rhs :
      ((r₁ - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) / (B₁ : ℝ) +
          ((M + 1 - r₂ : ℕ) : ℝ) / (B₂ : ℝ) =
        ((r₁ - 1 : ℕ) : ℝ) * ((1 : ℝ) / (L_lo : ℝ) - (1 : ℝ) / (B₁ : ℝ)) +
          ((r₂ - 1 : ℕ) : ℝ) * ((1 : ℝ) / (B₁ : ℝ) - (1 : ℝ) / (B₂ : ℝ)) +
          (M : ℝ) * ((1 : ℝ) / (B₂ : ℝ)) := by
    rw [← hr12_cast, ← hr2M_cast, ← hr12_cast]; ring
  have hm1 := mul_le_mul_of_nonneg_right ha_le (sub_nonneg.mpr hinv1)
  have hm2 := mul_le_mul_of_nonneg_right hab_le (sub_nonneg.mpr hinv2)
  have hm3 := mul_le_mul_of_nonneg_right habc_le hinv3
  have hgap := negMCycle_log_gap_lt_sum_inv C
  linarith

/-- **Pure-`ℕ` Certified 2-Cut Sorted-Valleys Rational Gap Bound**:
converts `negMCycle_log_gap_two_cut` directly into `(M_den : ℝ) * (C.K * log 3 - C.S * log 2) ≤ M_num`
via a single integer cross-multiplication certificate. -/
theorem negMCycle_rat_gap_two_cut {m M r₁ r₂ L_lo B₁ B₂ M_num M_den : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2M : r₂ ≤ M + 1)
    (hLlo : 1 ≤ L_lo) (hLB1 : L_lo ≤ B₁) (hB12 : B₁ ≤ B₂) (hMd : 1 ≤ M_den)
    (C : NegMCycle m) (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i - 1)
    (hcard1 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₁)).card < r₁)
    (hcard2 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B₂)).card < r₂)
    (hdom : ((r₁ - 1) * B₁ * B₂ + (r₂ - r₁) * L_lo * B₂ + (M + 1 - r₂) * L_lo * B₁) * M_den ≤
      M_num * L_lo * B₁ * B₂) :
    (M_den : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) ≤ (M_num : ℝ) := by
  have htwo := negMCycle_log_gap_two_cut hmM hr1 hr12 hr2M hLlo hLB1 hB12 C hx_lo hcard1 hcard2
  have hLpos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
  have hB1pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB2pos : (0 : ℝ) < (B₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
  have hrat :
      ((r₁ - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) / (B₁ : ℝ) +
          ((M + 1 - r₂ : ℕ) : ℝ) / (B₂ : ℝ) ≤ (M_num : ℝ) / (M_den : ℝ) := by
    have hdomR :
        ((((r₁ - 1) * B₁ * B₂ + (r₂ - r₁) * L_lo * B₂ + (M + 1 - r₂) * L_lo * B₁) * M_den : ℕ) : ℝ) ≤
          ((M_num * L_lo * B₁ * B₂ : ℕ) : ℝ) := Nat.cast_le.mpr hdom
    have hrew :
        ((r₁ - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) / (B₁ : ℝ) +
            ((M + 1 - r₂ : ℕ) : ℝ) / (B₂ : ℝ) =
          (((r₁ - 1 : ℕ) : ℝ) * (B₁ : ℝ) * (B₂ : ℝ) + ((r₂ - r₁ : ℕ) : ℝ) * (L_lo : ℝ) * (B₂ : ℝ) +
            ((M + 1 - r₂ : ℕ) : ℝ) * (L_lo : ℝ) * (B₁ : ℝ)) / ((L_lo : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hB1pos, ne_of_gt hB2pos]
    rw [hrew, div_le_div_iff₀ (by positivity) hMpos]
    push_cast at hdomR
    linarith
  have hle : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ≤ (M_num : ℝ) / (M_den : ℝ) :=
    le_of_lt (lt_of_lt_of_le htwo hrat)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hMpos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hMpos)] at hmul

/-- **Exact Sharp 1-Cut Sorted-Valleys Logarithmic Gap Bound** (using `M + 1 - r` rather than `M`):
`C.K * Real.log 3 - C.S * Real.log 2 < (r - 1) / L_lo + (M + 1 - r) / B`. -/
theorem negMCycle_log_gap_one_cut {m M r L_lo B : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r) (hrM : r ≤ M + 1)
    (hLlo : 1 ≤ L_lo) (hLB : L_lo ≤ B)
    (C : NegMCycle m) (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i - 1)
    (hcard : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B)).card < r) :
    (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 <
      ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((M + 1 - r : ℕ) : ℝ) / (B : ℝ) := by
  have h := negMCycle_log_gap_two_cut hmM hr1 le_rfl hrM hLlo hLB le_rfl C hx_lo hcard hcard
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, add_zero] at h
  exact h

/-- **Pure-`ℕ` Certified Sharp 1-Cut Rational Gap Bound**:
converts `negMCycle_log_gap_one_cut` into `(M_den : ℝ) * (C.K * log 3 - C.S * log 2) ≤ M_num`. -/
theorem negMCycle_rat_gap_one_cut {m M r L_lo B M_num M_den : ℕ}
    (hmM : m ≤ M) (hr1 : 1 ≤ r) (hrM : r ≤ M + 1)
    (hLlo : 1 ≤ L_lo) (hLB : L_lo ≤ B) (hMd : 1 ≤ M_den)
    (C : NegMCycle m) (hx_lo : ∀ i : Fin m, L_lo ≤ C.x i - 1)
    (hcard : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < B)).card < r)
    (hdom : ((r - 1) * B + (M + 1 - r) * L_lo) * M_den ≤ M_num * L_lo * B) :
    (M_den : ℝ) * ((C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2) ≤ (M_num : ℝ) := by
  have hone := negMCycle_log_gap_one_cut hmM hr1 hrM hLlo hLB C hx_lo hcard
  have hLpos : (0 : ℝ) < (L_lo : ℝ) := Nat.cast_pos.mpr hLlo
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M_den : ℝ) := Nat.cast_pos.mpr hMd
  have hrat :
      ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((M + 1 - r : ℕ) : ℝ) / (B : ℝ) ≤ (M_num : ℝ) / (M_den : ℝ) := by
    have hdomR :
        ((((r - 1) * B + (M + 1 - r) * L_lo) * M_den : ℕ) : ℝ) ≤ ((M_num * L_lo * B : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdom
    have hrew :
        ((r - 1 : ℕ) : ℝ) / (L_lo : ℝ) + ((M + 1 - r : ℕ) : ℝ) / (B : ℝ) =
          (((r - 1 : ℕ) : ℝ) * (B : ℝ) + ((M + 1 - r : ℕ) : ℝ) * (L_lo : ℝ)) / ((L_lo : ℝ) * (B : ℝ)) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hBpos]
    rw [hrew, div_le_div_iff₀ (by positivity) hMpos]
    push_cast at hdomR
    linarith
  have hle : (C.K : ℝ) * Real.log 3 - (C.S : ℝ) * Real.log 2 ≤ (M_num : ℝ) / (M_den : ℝ) :=
    le_of_lt (lt_of_lt_of_le hone hrat)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hMpos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hMpos)] at hmul

end Part2SemiconvergentAndTwoCutEngine

/-!
## Part 3: Unconditional Complete Negative `3x + 1` `m`-Cycle Classification for ALL `1 ≤ m ≤ 27`
-/

section Part3UnconditionalRecord27

/-- **Complete Elimination for `1 ≤ m ≤ 27` Above `2 ^ 22 = 4,194,304`**:
no `C : NegMCycle m` with `m ≤ 27` satisfies `∀ i, 2 ^ 22 ≤ C.x i - 1`
(6 certified lower-side semiconvergent + sharp `-c₀` 1-cut steps:
`111,202 → 3,350,331 → 8,685,367 → 10,209,663 → 32,153,285 → 225,644,606 → False`). -/
theorem no_negMCycle_le_27_of_min_ge_two_pow_22 {m : ℕ} (hm27 : m ≤ 27)
    (C : NegMCycle m) (hmin : ∀ i : Fin m, 2 ^ 22 ≤ C.x i - 1) : False := by
  have hrat0 := negMCycle_rat_gap_pure hm27 (Nat.two_pow_pos 22) C hmin
  -- Step 1 (`0 → 111,202`): pure `27 / 2^22`, convergent `i = 10, t = 0`.
  have hK1 : 111202 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 50508) (q_lo := 31867) (p_hi := 125743) (q_hi := 79335) (t := 0)
      (c := 726493384764671997440054452964422081986924350) (M_num := 27) (M_den := 2 ^ 22)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 22)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat0
  -- Step 2 (`111,202 → 3,350,331`): sharp 1-cut `r = 11, E = 27`, semiconvergent `i = 12, t = 16`.
  have hcard11 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 27)).card < 11 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 11) (E := 27) (K_ub := 111201)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat11 := negMCycle_rat_gap_one_cut (M := 27) (r := 11) (L_lo := 2 ^ 22) (B := 2 ^ 27)
    (M_num := 337) (M_den := 134217728)
    hm27 (by decide) (by decide) (Nat.two_pow_pos 22) (by decide) (by decide) C hmin hcard11
    (Nat.le_of_ble_eq_true rfl)
  have hK2 : 3350331 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 176251) (q_lo := 111202) (p_hi := 301994) (q_hi := 190537) (t := 16)
      (c := 256809312808939291500091610075640426793899526) (M_num := 337) (M_den := 134217728)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat11
  -- Step 3 (`3,350,331 → 8,685,367`): sharp 1-cut `r = 4, E = 32`, semiconvergent `i = 12, t = 44`.
  have hcard4 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 32)).card < 4 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 4) (E := 32) (K_ub := 3350330)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat4 := negMCycle_rat_gap_one_cut (M := 27) (r := 4) (L_lo := 2 ^ 22) (B := 2 ^ 32)
    (M_num := 387) (M_den := 536870912)
    hm27 (by decide) (by decide) (Nat.two_pow_pos 22) (by decide) (by decide) C hmin hcard4
    (Nat.le_of_ble_eq_true rfl)
  have hK3 : 8685367 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 176251) (q_lo := 111202) (p_hi := 301994) (q_hi := 190537) (t := 44)
      (c := 76188305048023667126867533749338778455247758) (M_num := 387) (M_den := 536870912)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat4
  -- Step 4 (`8,685,367 → 10,209,663`): sharp 1-cut `r = 2, E = 33`, semiconvergent `i = 12, t = 52`.
  have hcard2a : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 33)).card < 2 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 2) (E := 33) (K_ub := 8685366)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat2a := negMCycle_rat_gap_one_cut (M := 27) (r := 2) (L_lo := 2 ^ 22) (B := 2 ^ 33)
    (M_num := 1037) (M_den := 4294967296)
    hm27 (by decide) (by decide) (Nat.two_pow_pos 22) (by decide) (by decide) C hmin hcard2a
    (Nat.le_of_ble_eq_true rfl)
  have hK4 : 10209663 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 176251) (q_lo := 111202) (p_hi := 301994) (q_hi := 190537) (t := 52)
      (c := 24582302830619203020232083370395450358490110) (M_num := 1037) (M_den := 4294967296)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat2a
  -- Step 5 (`10,209,663 → 32,153,285`): raise ALL valleys to `2^25` + 1-cut `r = 2, E = 39`, `i = 14, t = 1`.
  have hcard1a : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 25)).card < 1 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 1) (E := 25) (K_ub := 10209662)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hx25 : ∀ i : Fin m, 2 ^ 25 ≤ C.x i - 1 :=
    negMCycle_x_sub_one_ge_of_small_card_lt_one C hcard1a
  have hcard2b : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 39)).card < 2 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 2) (E := 39) (K_ub := 10209662)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat2b := negMCycle_rat_gap_one_cut (M := 27) (r := 2) (L_lo := 2 ^ 25) (B := 2 ^ 39)
    (M_num := 8205) (M_den := 274877906944)
    hm27 (by decide) (by decide) (Nat.two_pow_pos 25) (by decide) (by decide) C hx25 hcard2b
    (Nat.le_of_ble_eq_true rfl)
  have hK5 : 32153285 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 16785921) (q_lo := 10590737) (p_hi := 17087915) (q_hi := 10781274) (t := 1)
      (c := 4009353721009499947158147659215488632317278) (M_num := 8205) (M_den := 274877906944)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat2b
  -- Step 6 (`32,153,285 → 225,644,606 → False`): raise ALL valleys to `2^76`, convergent `q_{18} = 225,644,606` kills!
  have hcard1b : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 76)).card < 1 :=
    negMCycle_small_card_lt_c0 (M := 27) (r := 1) (E := 76) (K_ub := 32153284)
      hm27 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hx76 : ∀ i : Fin m, 2 ^ 76 ≤ C.x i - 1 :=
    negMCycle_x_sub_one_ge_of_small_card_lt_one C hcard1b
  have hrat76 := negMCycle_rat_gap_pure hm27 (Nat.two_pow_pos 76) C hx76
  have hK6 : 225644606 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 85137581) (q_lo := 53715833) (p_hi := 272500658) (q_hi := 171928773) (t := 0)
      (c := 347258886760412847901222201986847562651136) (M_num := 27) (M_den := 2 ^ 76)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 76)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat76
  exact negMCycle_false_of_K_ge_rhin_c0 (M := 27) (L := 225644606) (E_L := 28) (B_m := 48)
    hm27 (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK6

/-- **100% Unconditional Non-Existence of Non-Attractor Negative `m`-Cycles for ALL `1 ≤ m ≤ 27`**:
no non-attractor `C : NegMCycle m` exists for any `m ≤ 27` (`+7` new unconditional `m`-cycles!). -/
theorem no_nonAttractor_negMCycle_le_27_unconditional {m : ℕ} (hm27 : m ≤ 27)
    (C : NegMCycle m) (hna : C.IsNonAttractor) : False :=
  no_negMCycle_le_27_of_min_ge_two_pow_22 hm27 C
    (C.x_sub_one_ge_of_reaches reachesNegAttractors_le_two_pow_22 hna)

/-- **Complete Unconditional Classification of ALL `NegMCycle m` for `1 ≤ m ≤ 27`**:
every `C : NegMCycle m` (`m ≤ 27`) is either a winding of `{5, 7, 10}` (`∀ i, C.x i = 5`)
or a winding of `{17, …, 34}` (`∀ i, C.x i = 17 ∨ C.x i = 41`). -/
theorem classify_negMCycle_le_27_unconditional {m : ℕ} (hm27 : m ≤ 27) (C : NegMCycle m) :
    (∀ i : Fin m, C.x i = 5) ∨ (∀ i : Fin m, C.x i = 17 ∨ C.x i = 41) := by
  rcases C.attractor_or_gt reachesNegAttractors_le_two_pow_22 with h5 | h17 | hgt
  · left; exact h5
  · right; exact h17
  · exact False.elim (no_negMCycle_le_27_of_min_ge_two_pow_22 hm27 C hgt)

/-- **Complete Unconditional Classification of Primitive `NegMCycle m` for ALL `1 ≤ m ≤ 27`**:
every primitive `C : NegMCycle m` (`Function.Injective C.x`, `m ≤ 27`) is EITHER
`m = 1` with unique valley `5` (`{-5, -7, -10}`), OR `m = 2` with valleys `{17, 41}` (`{-17, …, -34}`)! -/
theorem classify_primitive_negMCycle_le_27_unconditional {m : ℕ} (hm27 : m ≤ 27)
    (C : NegMCycle m) (hinj : Function.Injective C.x) :
    (m = 1 ∧ ∀ i : Fin m, C.x i = 5) ∨
    (m = 2 ∧ ∀ i : Fin m, C.x i = 17 ∨ C.x i = 41) := by
  have hm2 : m ≤ 2 := by
    rcases classify_negMCycle_le_27_unconditional hm27 C with h5 | h17
    · have hsub : Finset.image C.x Finset.univ ⊆ ({5} : Finset ℕ) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        simp [h5 i]
      have hcard : m ≤ ({5} : Finset ℕ).card := by
        calc
          m = (Finset.univ : Finset (Fin m)).card := by simp
          _ = (Finset.image C.x Finset.univ).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ ({5} : Finset ℕ).card := Finset.card_le_card hsub
      simpa using (le_trans hcard (by decide : ({5} : Finset ℕ).card ≤ 2))
    · have hsub : Finset.image C.x Finset.univ ⊆ ({17, 41} : Finset ℕ) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact h17 i
      have hcard : m ≤ ({17, 41} : Finset ℕ).card := by
        calc
          m = (Finset.univ : Finset (Fin m)).card := by simp
          _ = (Finset.image C.x Finset.univ).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ ({17, 41} : Finset ℕ).card := Finset.card_le_card hsub
      simpa using hcard
  exact classify_primitive_negMCycle_le_20_unconditional (by omega) C hinj

/-- **Unconditional Zero-Existence Corollary for ALL `3 ≤ m ≤ 27`**:
NO primitive negative `3x + 1` (positive `3x - 1`) `m`-cycle exists for ANY `3 ≤ m ≤ 27`! -/
theorem no_primitive_negMCycle_3_to_27_unconditional {m : ℕ} (hm3 : 3 ≤ m) (hm27 : m ≤ 27)
    (C : NegMCycle m) (hinj : Function.Injective C.x) : False := by
  rcases classify_primitive_negMCycle_le_27_unconditional hm27 C hinj with ⟨hm1, _⟩ | ⟨hm2, _⟩ <;> omega

end Part3UnconditionalRecord27

/-!
## Part 4: Conditional World-Record Ladder (`2 ^ 71 ⇒ m ≤ 97` & `2 ^ 80 ⇒ m ≤ 110`)
-/

section Part4ConditionalRecordLadder

/-- **Conditional Negative `m`-Cycle World Record under `N₀ = 2 ^ 71` (`m ≤ 97`, `+6` Above Hercher `91`!)**:
uses the exact **2-cut sorted-valleys** engine (Steps 2–4) where 1-cut stalls, reaching
`K ≥ 70,038,254,236,209,687,807,437 > K_hi(97)` in 5 certified steps! -/
theorem neg_cond_2pow71_no_mCycle_le_97_of_min {m : ℕ} (hm97 : m ≤ 97)
    (C : NegMCycle m) (hmin : ∀ i : Fin m, 2 ^ 71 ≤ C.x i - 1) : False := by
  have hrat0 := negMCycle_rat_gap_pure hm97 (Nat.two_pow_pos 71) C hmin
  -- Step 1 (`0 → 22,803,850,947,114,245,497`): pure `97 / 2^71`, semiconvergent `i = 36, t = 3`.
  have hK1 : 22803850947114245497 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 6724555128221608268) (q_lo := 4242721909926539673)
      (p_hi := 7354673373747273033) (q_hi := 4640282259296926456) (t := 3)
      (c := 4381267051333861663915538355692) (M_num := 97) (M_den := 2 ^ 71)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 71)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat0
  -- Step 2 (`2.28e19 → 127,940,101,513,462,006,853`): 2-cut `(r₁ = 12, E₁ = 85; r₂ = 13, E₂ = 134)`, `i = 40, t = 0`.
  have hcard12 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 85)).card < 12 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 12) (E := 85) (K_ub := 22803850947114245496)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hcard13 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 134)).card < 13 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 13) (E := 134) (K_ub := 22803850947114245496)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat2 := negMCycle_rat_gap_two_cut (M := 97) (r₁ := 12) (r₂ := 13)
    (L_lo := 2 ^ 71) (B₁ := 2 ^ 85) (B₂ := 2 ^ 134)
    (M_num := 101457655355355955285) (M_den := 21778071482940061661655974875633165533184)
    hm97 (by decide) (by decide) (by decide)
    (Nat.two_pow_pos 71) (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega)) (by decide)
    C hmin hcard12 hcard13 (Nat.le_of_ble_eq_true rfl)
  have hK2 : 127940101513462006853 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 79641170620168673833) (q_lo := 50247984153525417450)
      (p_hi := 123139092617126647266) (q_hi := 77692117359936589403) (t := 0)
      (c := 671987064303609221376154573642)
      (M_num := 101457655355355955285) (M_den := 21778071482940061661655974875633165533184)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat2
  -- Step 3 (`1.28e20 → 950,468,977,007,056,391,877`): 2-cut `(r₁ = 8, E₁ = 76; r₂ = 9, E₂ = 119)`, `i = 42, t = 3`.
  have hcard8 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 76)).card < 8 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 8) (E := 76) (K_ub := 127940101513462006852)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hcard9 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 119)).card < 9 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 9) (E := 119) (K_ub := 127940101513462006852)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat3 := negMCycle_rat_gap_two_cut (M := 97) (r₁ := 8) (r₂ := 9)
    (L_lo := 2 ^ 71) (B₁ := 2 ^ 76) (B₂ := 2 ^ 119)
    (M_num := 1979120929996889) (M_den := 664613997892457936451903530140172288)
    hm97 (by decide) (by decide) (by decide)
    (Nat.two_pow_pos 71) (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega)) (by decide)
    C hmin hcard8 hcard9 (Nat.le_of_ble_eq_true rfl)
  have hK3 : 950468977007056391877 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 202780263237295321099) (q_lo := 127940101513462006853)
      (p_hi := 325919355854421968365) (q_hi := 205632218873398596256) (t := 3)
      (c := 304840887644200585756832157110)
      (M_num := 1979120929996889) (M_den := 664613997892457936451903530140172288)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat3
  -- Step 4 (`9.50e20 → 4,857,481,135,601,629,720,741`): 2-cut `(r₁ = 4, E₁ = 89; r₂ = 5, E₂ = 140)`, `i = 42, t = 22`.
  have hcard4 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 89)).card < 4 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 4) (E := 89) (K_ub := 950468977007056391876)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hcard5 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 140)).card < 5 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 5) (E := 140) (K_ub := 950468977007056391876)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat4 := negMCycle_rat_gap_two_cut (M := 97) (r₁ := 4) (r₂ := 5)
    (L_lo := 2 ^ 71) (B₁ := 2 ^ 89) (B₂ := 2 ^ 140)
    (M_num := 1770889682875930640477) (M_den := 1393796574908163946345982392040522594123776)
    hm97 (by decide) (by decide) (by decide)
    (Nat.two_pow_pos 71) (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega)) (by decide)
    C hmin hcard4 hcard5 (Nat.le_of_ble_eq_true rfl)
  have hK4 : 4857481135601629720741 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 202780263237295321099) (q_lo := 127940101513462006853)
      (p_hi := 325919355854421968365) (q_hi := 205632218873398596256) (t := 22)
      (c := 135726531745778736130072881536)
      (M_num := 1770889682875930640477) (M_den := 1393796574908163946345982392040522594123776)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat4
  -- Step 5 (`4.86e21 → 70,038,254,236,209,687,807,437 → False`): raise ALL valleys to `2^114`, `i = 44, t = 1` kills!
  have hcard1 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 114)).card < 1 :=
    negMCycle_small_card_lt_c0 (M := 97) (r := 1) (E := 114) (K_ub := 4857481135601629720740)
      hm97 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hx114 : ∀ i : Fin m, 2 ^ 114 ≤ C.x i - 1 :=
    negMCycle_x_sub_one_ge_of_small_card_lt_one C hcard1
  have hrat114 := negMCycle_rat_gap_pure hm97 (Nat.two_pow_pos 114) C hx114
  have hK5 : 70038254236209687807437 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 12261796429850908150604) (q_lo := 7736332199829210068325)
      (p_hi := 49373105075258054570781) (q_hi := 31150961018190238869556) (t := 1)
      (c := 2175235135206282143327305384) (M_num := 97) (M_den := 2 ^ 114)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 114)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat114
  exact negMCycle_false_of_K_ge_rhin_c0 (M := 97) (L := 70038254236209687807437) (E_L := 76) (B_m := 50)
    hm97 (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK5

/-- Canonical `ReachesNegAttractors` form of the `2 ^ 71` ⇒ `m ≤ 97` world-record elimination. -/
theorem neg_cond_2pow71_no_mCycle_le_97
    (hver : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 71 → ReachesNegAttractors n)
    {m : ℕ} (hm97 : m ≤ 97) (C : NegMCycle m) (hna : C.IsNonAttractor) : False :=
  neg_cond_2pow71_no_mCycle_le_97_of_min hm97 C (C.x_sub_one_ge_of_reaches hver hna)

/-- **Conditional Negative `m`-Cycle World Record under `N₀ = 2 ^ 80` (`m ≤ 110`, `+8` Above `102`!)**:
4 certified steps (Steps 1–3 via 50-digit `Log23CF` + sharp 1-cut, Step 4 via 145-digit
`CycleAmplitudeStrip` convergent `q_{48} + q_{49} = 175,413,657,020,157,229,319,631,761 > K_hi(110)`!). -/
theorem neg_cond_2pow80_no_mCycle_le_110_of_min {m : ℕ} (hm110 : m ≤ 110)
    (C : NegMCycle m) (hmin : ∀ i : Fin m, 2 ^ 80 ≤ C.x i - 1) : False := by
  have hrat0 := negMCycle_rat_gap_pure hm110 (Nat.two_pow_pos 80) C hmin
  -- Step 1 (`0 → 7,736,332,199,829,210,068,325`): pure `110 / 2^80`, semiconvergent `i = 42, t = 36`.
  have hK1 : 7736332199829210068325 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 202780263237295321099) (q_lo := 127940101513462006853)
      (p_hi := 325919355854421968365) (q_hi := 205632218873398596256) (t := 36)
      (c := 11115953715362636405092362692) (M_num := 110) (M_den := 2 ^ 80)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 80)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat0
  -- Step 2 (`7.74e21 → 973,416,123,763,726,615,024,561`): sharp 1-cut `r = 13, E = 114`, `i = 44, t = 30`.
  have hcard13 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 114)).card < 13 :=
    negMCycle_small_card_lt_c0 (M := 110) (r := 13) (E := 114) (K_ub := 7736332199829210068324)
      hm110 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat13 := negMCycle_rat_gap_one_cut (M := 110) (r := 13) (L_lo := 2 ^ 80) (B := 2 ^ 114)
    (M_num := 103079215153) (M_den := 10384593717069655257060992658440192)
    hm110 (by decide) (by decide) (Nat.two_pow_pos 80) (Nat.pow_le_pow_right (by omega) (by omega))
    (by decide) C hmin hcard13 (Nat.le_of_ble_eq_true rfl)
  have hK2 : 973416123763726615024561 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 12261796429850908150604) (q_lo := 7736332199829210068325)
      (p_hi := 49373105075258054570781) (q_hi := 31150961018190238869556) (t := 30)
      (c := 1016307945105357982457432486)
      (M_num := 103079215153) (M_den := 10384593717069655257060992658440192)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat13
  -- Step 3 (`9.73e23 → 1,689,888,227,182,102,109,024,349`): sharp 1-cut `r = 2, E = 91`, `i = 44, t = 53`.
  have hcard2 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 91)).card < 2 :=
    negMCycle_small_card_lt_c0 (M := 110) (r := 2) (E := 91) (K_ub := 973416123763726615024560)
      hm110 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hrat2 := negMCycle_rat_gap_one_cut (M := 110) (r := 2) (L_lo := 2 ^ 80) (B := 2 ^ 91)
    (M_num := 2157) (M_den := 2475880078570760549798248448)
    hm110 (by decide) (by decide) (Nat.two_pow_pos 80) (Nat.pow_le_pow_right (by omega) (by omega))
    (by decide) C hmin hcard2 (Nat.le_of_ble_eq_true rfl)
  have hK3 : 1689888227182102109024349 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower
      (p_lo := 12261796429850908150604) (q_lo := 7736332199829210068325)
      (p_hi := 49373105075258054570781) (q_hi := 31150961018190238869556) (t := 53)
      (c := 97158794335659510043395360)
      (M_num := 2157) (M_den := 2475880078570760549798248448)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat2
  -- Step 4 (`1.69e24 → 175,413,657,020,157,229,319,631,761 → False`): raise ALL valleys to `2^100`, 145-digit `i = 48, t = 0` kills!
  have hcard1 : (Finset.univ.filter (fun i : Fin m => C.x i - 1 < 2 ^ 100)).card < 1 :=
    negMCycle_small_card_lt_c0 (M := 110) (r := 1) (E := 100) (K_ub := 1689888227182102109024348)
      hm110 (by decide) (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) C (by omega)
  have hx100 : ∀ i : Fin m, 2 ^ 100 ≤ C.x i - 1 :=
    negMCycle_x_sub_one_ge_of_small_card_lt_one C hcard1
  have hrat100 := negMCycle_rat_gap_pure hm110 (Nat.two_pow_pos 100) C hx100
  have hK4 : 175413657020157229319631761 ≤ C.K :=
    negMCycle_K_ge_of_semiconvergent_lower145
      (p_lo := 5504938256213345873657899) (q_lo := 3473229337418774934657366)
      (p_hi := 272519130235098249773351391) (q_hi := 171940427682738454384974395) (t := 0)
      (c := 39793738108221165367992880654258134401862800213602555965602697987853982264646405540494490491478435392530003074318214096)
      (M_num := 110) (M_den := 2 ^ 100)
      (by decide) (by decide) (by decide) (Nat.two_pow_pos 100)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hrat100
  exact negMCycle_false_of_K_ge_rhin_c0 (M := 110) (L := 175413657020157229319631761) (E_L := 88) (B_m := 50)
    hm110 (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) C hK4

/-- Canonical `ReachesNegAttractors` form of the `2 ^ 80` ⇒ `m ≤ 110` world-record elimination. -/
theorem neg_cond_2pow80_no_mCycle_le_110
    (hver : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 80 → ReachesNegAttractors n)
    {m : ℕ} (hm110 : m ≤ 110) (C : NegMCycle m) (hna : C.IsNonAttractor) : False :=
  neg_cond_2pow80_no_mCycle_le_110_of_min hm110 C (C.x_sub_one_ge_of_reaches hver hna)

end Part4ConditionalRecordLadder

/-!
## Part 5: Master Capstone — Negative `3x + 1` (`3x - 1`) `2 ^ 22` / `m ≤ 27` & World-Record Ladder
-/

section Part5MasterCapstone

/-- **Master Capstone Theorem (`negative_collatz_mcycles_record27_master`)**:
unites all four pillars of this module into a single unconditional theorem:
1. Pure-kernel unconditional bounded verification up to `-2 ^ 22 = -4,194,304`: every negative
   integer `-2 ^ 22 ≤ -n ≤ -1` reaches `{-1, -5, -17}` under `compIterInt` (and equivalently
   `1 ≤ n ≤ 2 ^ 22` reaches `{1, 5, 17}` under `negCompIter`).
2. Complete unconditional classification of ALL negative `3x + 1` (`3x - 1`) `m`-cycles for
   **ALL `1 ≤ m ≤ 27`** (`+7` above `20`), together with complete primitive classification and
   zero primitive negative `m`-cycles for ANY `3 ≤ m ≤ 27`.
3. Conditional world-record ladder via the exact 2-cut sorted-valleys engine and 145-digit
   semiconvergent certificates:
   * `2 ^ 71 ⇒ m ≤ 97` (`+6` above Hercher `91`),
   * `2 ^ 80 ⇒ m ≤ 110` (`+8` above `102`). -/
theorem negative_collatz_mcycles_record27_master :
    ((∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 22 → ReachesNegAttractors n) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 22 → ∃ k, compIterInt k (-(n : ℤ)) ∈ ({-1, -5, -17} : Finset ℤ))) ∧
    ((∀ {m : ℕ}, m ≤ 27 → ∀ C : NegMCycle m, C.IsNonAttractor → False) ∧
      (∀ {m : ℕ}, m ≤ 27 → ∀ C : NegMCycle m,
        (∀ i : Fin m, C.x i = 5) ∨ (∀ i : Fin m, C.x i = 17 ∨ C.x i = 41)) ∧
      (∀ {m : ℕ}, 3 ≤ m → m ≤ 27 → ∀ C : NegMCycle m, Function.Injective C.x → False)) ∧
    (((∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 71 → ReachesNegAttractors n) →
        ∀ {m : ℕ}, m ≤ 97 → ∀ C : NegMCycle m, C.IsNonAttractor → False) ∧
      ((∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 80 → ReachesNegAttractors n) →
        ∀ {m : ℕ}, m ≤ 110 → ∀ C : NegMCycle m, C.IsNonAttractor → False)) :=
  ⟨⟨reachesNegAttractors_le_two_pow_22, compIterInt_neg_reaches_attractors_le_two_pow_22⟩,
    ⟨fun hm C hna => no_nonAttractor_negMCycle_le_27_unconditional hm C hna,
      fun hm C => classify_negMCycle_le_27_unconditional hm C,
      fun hm3 hm27 C hinj => no_primitive_negMCycle_3_to_27_unconditional hm3 hm27 C hinj⟩,
    ⟨fun hver {_} hm C hna => neg_cond_2pow71_no_mCycle_le_97 hver hm C hna,
      fun hver {_} hm C hna => neg_cond_2pow80_no_mCycle_le_110 hver hm C hna⟩⟩

end Part5MasterCapstone

end NegativeCollatzMCyclesRecord27

end
