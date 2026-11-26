module

public import Collatz.SieveCert
public import Collatz.BoundedCheck
public import Collatz.FareyCycles

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fast Sieve-Accelerated Kernel-Verified Bounded Collatz Check (`N = 393,216`)

This file combines the depth-14 binary-trie certificate `sieveTreeK14` from `Collatz.SieveCert`
(`436 / 16384 = 2.661%`) with the mod-`9` obstruction (`5 / 9`, leaving only `2180 / 147456 = 1.478%`
of positive integers), an `O(log fuel)`-stack balanced binary stepper `advancePow2`, and balanced
`2^depth` block traversal to verify `ReachesOne n` purely by Lean 4 kernel reduction (`rfl`,
default `maxRecDepth`, default `maxHeartbeats`, standard axioms only) up to **`N = 393,216`**.

Plugging this range into `Collatz.FareyCycles` yields unconditional pure-`ℕ` lower bounds on every
nontrivial positive Collatz/Syracuse cycle:
- `reachesOne_le_100000` and `reachesOne_le_393216` (`∀ n, 0 < n → n ≤ 393216 → ReachesOne n`).
- `nontrivial_cycle_length_ge_971` (`k ≥ 971`, `S ≥ 1539`, `L ≥ 2510`) and
  `no_nontrivial_syracuse_cycle_lt_971`.
- `nontrivial_cycle_length_ge_1636` (`k ≥ 1636`, `S ≥ 2593`, `L ≥ 4229` via upper semiconvergent
  `(1539, 971)` / `(1054, 665)` at `N = 330,750 ≤ 393,216`) and
  `no_nontrivial_syracuse_cycle_lt_1636`.
-/

@[expose] public section

/-!
## 1. `O(log fuel)`-Stack Binary Stepper and Sieve-Filtered Block Verifier
-/

/-- Advances `cur` by at most `2^depth` steps of `compStepFast`, short-circuiting to sentinel `0`
as soon as any iterate drops strictly below `start`. Uses only `O(depth)` kernel recursion stack
(e.g., `depth = 8` checks up to `256` compressed steps in only `8` stack frames!). -/
def advancePow2 (start : ℕ) : ℕ → ℕ → ℕ
  | 0, cur =>
      if cur == 0 then 0
      else
        let next := compStepFast cur
        if Nat.blt next start then 0 else next
  | depth + 1, cur =>
      let mid := advancePow2 start depth cur
      if mid == 0 then 0 else advancePow2 start depth mid

/-- Traverses a `SieveTree` over a single block `[base, base + 2^D)`: `.drop` and `.coalesce`
leaves are already certified by `SieveTree.sound`, and `.survive` leaves are checked with
`advancePow2` (`2^stepDepth` steps) only when `base + r` passes the mod-`9` filter
(`n % 9 ∈ {0, 1, 3, 6, 7}`). -/
def checkTreeBlock (stepDepth base : ℕ) : ℕ → ℕ → SieveTree → Bool
  | _, _, .drop _ _ => true
  | _, _, .coalesce _ _ _ _ _ => true
  | _, r, .survive =>
      let n := base + r
      let m9 := n % 9
      if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 then true
      else advancePow2 n stepDepth n == 0
  | d, r, .split ev od =>
      checkTreeBlock stepDepth base (d + 1) r ev &&
      checkTreeBlock stepDepth base (d + 1) (r + 2 ^ d) od

/-- Balanced binary-tree traversal checking `2^depth` consecutive blocks `q, ..., q + 2^depth - 1`
of stride `step = 2^D` (`O(depth)` kernel recursion stack). -/
def checkPow2Blocks (stepDepth step : ℕ) (t : SieveTree) : ℕ → ℕ → Bool
  | 0, q => checkTreeBlock stepDepth (q * step) 0 0 t
  | depth + 1, q =>
      checkPow2Blocks stepDepth step t depth q &&
      checkPow2Blocks stepDepth step t depth (q + 2 ^ depth)

section FastCheckSoundness

private theorem advancePow2_spec (start depth cur : ℕ) (hcur : 0 < cur) :
    (advancePow2 start depth cur = 0 → ∃ k, compIter k cur < start) ∧
    (advancePow2 start depth cur ≠ 0 → ∃ k, compIter k cur = advancePow2 start depth cur) := by
  induction depth generalizing cur with
  | zero =>
    have hne0 : (cur == 0) = false := beq_false_of_ne (by omega)
    simp only [advancePow2, hne0, Bool.false_eq_true, ↓reduceIte]
    cases hlt : Nat.blt (compStepFast cur) start
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < compStepFast cur := by
        rw [compStepFast_eq]; exact compStep_pos hcur
      refine ⟨fun h => by omega, fun _ => ⟨1, ?_⟩⟩
      rw [compIter_succ, compIter_zero, compStepFast_eq]
    · simp only [↓reduceIte]
      refine ⟨fun _ => ⟨1, ?_⟩, fun h => False.elim (h rfl)⟩
      rw [compIter_succ, compIter_zero, ← compStepFast_eq]
      exact Nat.blt_eq.mp hlt
  | succ depth ih =>
    simp only [advancePow2]
    rcases ih cur hcur with ⟨ih_zero, ih_nz⟩
    by_cases hmid : advancePow2 start depth cur = 0
    · simp only [hmid, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun _ => ih_zero hmid, fun h => False.elim (h rfl)⟩
    · have hmid_beq : (advancePow2 start depth cur == 0) = false := beq_false_of_ne hmid
      simp only [hmid_beq, Bool.false_eq_true, ↓reduceIte]
      rcases ih_nz hmid with ⟨k₁, hk₁⟩
      rcases ih (advancePow2 start depth cur) (Nat.pos_of_ne_zero hmid) with ⟨ih2_zero, ih2_nz⟩
      constructor
      · intro h0
        rcases ih2_zero h0 with ⟨k₂, hk₂⟩
        refine ⟨k₂ + k₁, ?_⟩
        rw [compIter_add, hk₁]
        exact hk₂
      · intro hnz
        rcases ih2_nz hnz with ⟨k₂, hk₂⟩
        refine ⟨k₂ + k₁, ?_⟩
        rw [compIter_add, hk₁]
        exact hk₂

theorem advancePow2_sound (start depth cur : ℕ) (hcur : 0 < cur)
    (h : advancePow2 start depth cur = 0) :
    ∃ k, compIter k cur < start :=
  (advancePow2_spec start depth cur hcur).1 h

private theorem checkTreeBlock_sound (stepDepth D q d r n : ℕ) (t : SieveTree)
    (hblock : checkTreeBlock stepDepth (q * 2 ^ D) d r t = true)
    (hunif : t.uniformDepth D d = true)
    (hsurv : t.survives n d r)
    (hq : n / 2 ^ D = q)
    (hmin : MinimalCounterexample n) :
    False := by
  induction t generalizing d r with
  | drop _ _ => exact False.elim hsurv
  | coalesce _ _ _ _ _ => exact False.elim hsurv
  | survive =>
    simp only [SieveTree.uniformDepth, decide_eq_true_eq] at hunif
    subst hunif
    simp only [SieveTree.survives] at hsurv
    have hn_eq : q * 2 ^ d + r = n := by
      have hdiv := Nat.div_add_mod n (2 ^ d)
      rw [hq, hsurv, mul_comm] at hdiv
      exact hdiv
    simp only [checkTreeBlock, hn_eq] at hblock
    have hmod9_false :
        (n % 9 == 2 || n % 9 == 4 || n % 9 == 5 || n % 9 == 8) = false := by
      rcases hmin.mod_nine_cases with h | h | h | h | h <;> simp [h]
    rw [hmod9_false] at hblock
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hblock
    rcases advancePow2_sound n stepDepth n hmin.pos hblock with ⟨k, hk⟩
    have hnd := hmin.no_drop k
    omega
  | split ev od ihev ihod =>
    simp only [checkTreeBlock, Bool.and_eq_true] at hblock
    simp only [SieveTree.uniformDepth, Bool.and_eq_true] at hunif
    simp only [SieveTree.survives] at hsurv
    split at hsurv
    · exact ihev (d + 1) r hblock.1 hunif.1 hsurv
    · exact ihod (d + 1) (r + 2 ^ d) hblock.2 hunif.2 hsurv

private theorem checkPow2Blocks_sound (stepDepth step : ℕ) (t : SieveTree) (depth q₀ : ℕ)
    (h : checkPow2Blocks stepDepth step t depth q₀ = true) :
    ∀ q, q₀ ≤ q → q < q₀ + 2 ^ depth → checkTreeBlock stepDepth (q * step) 0 0 t = true := by
  induction depth generalizing q₀ with
  | zero =>
    intro q hlo hhi
    simp only [pow_zero] at hhi
    have hq : q = q₀ := by omega
    subst hq
    exact h
  | succ depth ih =>
    intro q hlo hhi
    simp only [checkPow2Blocks, Bool.and_eq_true] at h
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ]; ring
    by_cases hlt : q < q₀ + 2 ^ depth
    · exact ih q₀ h.1 q hlo hlt
    · exact ih (q₀ + 2 ^ depth) h.2 q (by omega) (by omega)

/-- Any minimal counterexample `n` lying in `[q₀ * 2^D, (q₀ + 2^depth) * 2^D)` is ruled out by a
single verified `checkPow2Blocks` chunk. -/
theorem not_minimalCounterexample_of_checkPow2Blocks {stepDepth D depth q₀ : ℕ} {t : SieveTree}
    (hcheck : t.check 0 0 = true)
    (hunif : t.uniformDepth D 0 = true)
    (hthresh : t.maxThreshold 0 0 ≤ 4)
    (hblocks : checkPow2Blocks stepDepth (2 ^ D) t depth q₀ = true)
    {n : ℕ} (hmin : MinimalCounterexample n)
    (hlo : q₀ * 2 ^ D ≤ n) (hhi : n < (q₀ + 2 ^ depth) * 2 ^ D) :
    False := by
  let q := n / 2 ^ D
  have hpos2 : 0 < 2 ^ D := Nat.two_pow_pos D
  have hq_lo : q₀ ≤ q := (Nat.le_div_iff_mul_le hpos2).mpr hlo
  have hq_hi : q < q₀ + 2 ^ depth := (Nat.div_lt_iff_lt_mul hpos2).mpr hhi
  have hblk := checkPow2Blocks_sound stepDepth (2 ^ D) t depth q₀ hblocks q hq_lo hq_hi
  have hgt : t.maxThreshold 0 0 ≤ n :=
    le_trans hthresh (le_trans (by decide : 4 ≤ 5) hmin.ge_five)
  have hsurv : t.survives n 0 0 := t.sound 0 0 n hcheck hmin (by simp [Nat.mod_one]) hgt
  exact checkTreeBlock_sound stepDepth D q 0 0 n t hblk hunif hsurv rfl hmin

/-- If no `MinimalCounterexample` exists strictly below `N`, then every `0 < n < N` reaches `1`. -/
theorem reachesOne_lt_of_no_minimalCounterexample {N : ℕ}
    (hno : ∀ n, MinimalCounterexample n → ¬ (n < N)) :
    ∀ n, 0 < n → n < N → ReachesOne n := by
  classical
  by_contra hfail
  push Not at hfail
  have hex : ∃ n, 0 < n ∧ n < N ∧ ¬ ReachesOne n := by
    rcases hfail with ⟨n, hn, hlt, hnr⟩
    exact ⟨n, hn, hlt, hnr⟩
  let n := Nat.find hex
  have hspec : 0 < n ∧ n < N ∧ ¬ ReachesOne n := Nat.find_spec hex
  have hgt1 : 1 < n := by
    by_contra hle
    have h1 : n = 1 := by omega
    exact hspec.2.2 (h1 ▸ reachesOne_one)
  have hmin : MinimalCounterexample n := by
    refine ⟨hgt1, hspec.2.2, fun m hm0 hmn => ?_⟩
    by_contra hnr
    exact Nat.find_min hex hmn ⟨hm0, lt_trans hmn hspec.2.1, hnr⟩
  exact hno n hmin hspec.2.1

end FastCheckSoundness

/-!
## 2. Pure-Kernel Verification up to `N = 393,216` (`3 × 131,072` via `sieveTreeK14` + mod `9`)
-/

section VerifiedRange393216

/-- Chunk 0: verifies `[0, 131072)` (`q ∈ [0, 8)`, stride `16384`, up to `2^8 = 256` steps) by pure kernel `rfl`. -/
private theorem check_k14_chunk0 :
    checkPow2Blocks 8 16384 sieveTreeK14 3 0 = true := rfl

/-- Chunk 1: verifies `[131072, 262144)` (`q ∈ [8, 16)`, stride `16384`, up to `2^8 = 256` steps) by pure kernel `rfl`. -/
private theorem check_k14_chunk1 :
    checkPow2Blocks 8 16384 sieveTreeK14 3 8 = true := rfl

/-- Chunk 2: verifies `[262144, 393216)` (`q ∈ [16, 24)`, stride `16384`, up to `2^8 = 256` steps) by pure kernel `rfl`. -/
private theorem check_k14_chunk2 :
    checkPow2Blocks 8 16384 sieveTreeK14 3 16 = true := rfl

/-- Every positive natural number `n < 393216` reaches `1` under `collatzStep`, verified purely
by Lean 4 kernel reduction using `sieveTreeK14` + mod-`9` (`1.478%` density). -/
theorem reachesOne_lt_393216 : ∀ n, 0 < n → n < 393216 → ReachesOne n := by
  apply reachesOne_lt_of_no_minimalCounterexample
  intro n hmin hlt
  have hthresh : sieveTreeK14.maxThreshold 0 0 ≤ 4 := by rw [sieveTreeK14_maxThreshold]
  by_cases h1 : n < 131072
  · exact not_minimalCounterexample_of_checkPow2Blocks (D := 14) (depth := 3) (q₀ := 0)
      sieveTreeK14_check sieveTreeK14_uniform hthresh check_k14_chunk0 hmin (by omega) (by omega)
  · by_cases h2 : n < 262144
    · exact not_minimalCounterexample_of_checkPow2Blocks (D := 14) (depth := 3) (q₀ := 8)
        sieveTreeK14_check sieveTreeK14_uniform hthresh check_k14_chunk1 hmin (by omega) (by omega)
    · exact not_minimalCounterexample_of_checkPow2Blocks (D := 14) (depth := 3) (q₀ := 16)
        sieveTreeK14_check sieveTreeK14_uniform hthresh check_k14_chunk2 hmin (by omega) (by omega)

/-- Every positive natural number `n ≤ 393216` reaches `1` under `collatzStep`. -/
theorem reachesOne_le_393216 : ∀ n, 0 < n → n ≤ 393216 → ReachesOne n := by
  intro n hn hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact reachesOne_of_collatzStep (reachesOne_lt_393216 196608 (by decide) (by decide))
  · exact reachesOne_lt_393216 n hn hlt

/-- Every positive natural number `n ≤ 100000` reaches `1` under `collatzStep`. -/
theorem reachesOne_le_100000 : ∀ n, 0 < n → n ≤ 100000 → ReachesOne n :=
  fun n hn hle => reachesOne_le_393216 n hn (by omega)

/-- Any odd periodic point of `syracuseStep` with `n ≤ 393216` must equal `1`. -/
theorem syracuse_no_nontrivial_cycle_le_393216 {n : ℕ} (hodd : Odd n) (hle : n ≤ 393216)
    (hper : SyracusePeriodic n) : n = 1 := by
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hreach : SyracuseReachesOne n :=
    (reachesOne_iff_syracuseReachesOne hodd').mp (reachesOne_le_393216 n (by omega) hle)
  exact (syracusePeriodic_reachesOne_iff hper).mp hreach

end VerifiedRange393216

/-!
## 3. Unconditional Nontrivial Cycle Lower Bounds (`k ≥ 971, L ≥ 2510` and `k ≥ 1636, L ≥ 4229`)
-/

section UnconditionalCycleBounds

/-- **Unconditional Eliahou-Style Cycle Lower Bound (`k ≥ 971`, `S ≥ 1539`, `L ≥ 2510`)**:
plugging `reachesOne_le_100000` into `farey_971_of_reachesOne_le_99781` eliminates all nontrivial
Syracuse cycles with fewer than `971` odd steps (`2510` total Collatz steps). -/
theorem nontrivial_cycle_length_ge_971 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 306 + b * 665 ∧ syracuseExpSum k n = a * 485 + b * 1054) ∧
      971 ≤ k ∧
      1539 ≤ syracuseExpSum k n ∧
      2510 ≤ syracuseCollatzSteps k n := by
  have hver : ∀ x, 0 < x → x < 99781 → ReachesOne x :=
    fun x hx hlt => reachesOne_le_100000 x hx (by omega)
  exact farey_971_of_reachesOne_le_99781 hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `971` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_971 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 971)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hge := (nontrivial_cycle_length_ge_971 (by omega) hodd hk hcyc).2.1
  omega

set_option exponentiation.threshold 2048 in
private theorem farey_971_low : 2 ^ 1054 < 3 ^ 665 :=
  Nat.blt_eq.mp rfl

set_option exponentiation.threshold 2048 in
private theorem farey_971_thresh : (3 * 330750 + 1) ^ 971 < 2 ^ 1539 * 330750 ^ 971 :=
  Nat.blt_eq.mp rfl

/-- **Stronger Unconditional Cycle Lower Bound (`k ≥ 1636`, `S ≥ 2593`, `L ≥ 4229`)**:
combining `reachesOne_le_393216` (`330750 ≤ 393216`) with the upper Farey semiconvergent
`(1539, 971)` / `(1054, 665)` proves every nontrivial odd Syracuse cycle (`n > 1`) satisfies:
- `k = 971 * a + 665 * b` and `S = 1539 * a + 1054 * b` for integers `a, b ≥ 1`,
- odd-step count **`k ≥ 1636`**,
- total halvings / compressed cycle length **`S ≥ 2593`**,
- total standard Collatz cycle length **`L = S + k ≥ 4229`**. -/
theorem nontrivial_cycle_length_ge_1636 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 971 + b * 665 ∧ syracuseExpSum k n = a * 1539 + b * 1054) ∧
      1636 ≤ k ∧
      2593 ≤ syracuseExpSum k n ∧
      4229 ≤ syracuseCollatzSteps k n := by
  have hver : ∀ x, 0 < x → x < 330750 → ReachesOne x :=
    fun x hx hlt => reachesOne_lt_393216 x hx (by omega)
  exact farey_sandwich_syracuse_cycle (p₀ := 1054) (q₀ := 665) (p₁ := 1539) (q₁ := 971)
    (N := 330750) (by omega) farey_971_low (by norm_num) farey_971_thresh hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `1636` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_1636 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 1636)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hge := (nontrivial_cycle_length_ge_1636 (by omega) hodd hk hcyc).2.1
  omega

end UnconditionalCycleBounds

end
