module

public import Collatz.Core

/-!
# Kernel-Verified Bounded Collatz Verification

This file implements a purely computable, structurally recursive range verifier `checkAllBelow`
for the Collatz conjecture using the compressed map `compStep`, proved sound with standard
Lean foundations and verified purely by kernel reduction (`rfl` / `decide`).

Key design:
- Even numbers, `n ≡ 1 (mod 4)` (`n > 1`), `n ≡ 3 (mod 16)`, `n ≡ 11 (mod 32)`, and
  `n ≡ 23 (mod 32)` are proved analytically to drop strictly below `n` in at most 5 compressed
  steps, leaving only the 4 residue classes `{7, 15, 27, 31} (mod 32)` (12.5% of integers).
- Surviving classes are checked over a balanced binary tree (`checkBlocksAux`) so kernel
  recursion depth is `O(log N)`.
-/

@[expose] public section

/-!
## 1. Fast Computable Step and Fuel-Bounded Verifiers
-/

/-- Bool-branching compressed Collatz step (definitionally equal in value to `compStep`). -/
def compStepFast (n : ℕ) : ℕ :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

theorem compStepFast_eq (n : ℕ) : compStepFast n = compStep n := by
  unfold compStepFast compStep
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h]

theorem compIter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < compIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [compIter_succ]
    exact ih (compStep_pos hn)

/-- Returns `true` if iterating `compStepFast` from `cur` drops strictly below `start` within
at most `fuel` steps. -/
def reachesBelowFuel (start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, cur =>
      let next := compStepFast cur
      if Nat.blt next start then true
      else reachesBelowFuel start fuel next

/-- Returns `true` if iterating `compStepFast` from `n` reaches `1` within at most `fuel`
steps. -/
def reachesOneFuel : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n =>
      if n == 1 then true
      else reachesOneFuel fuel (compStepFast n)

theorem reachesBelowFuel_sound (start fuel cur : ℕ)
    (h : reachesBelowFuel start fuel cur = true) :
    ∃ k, compIter k cur < start := by
  induction fuel generalizing cur with
  | zero => simp [reachesBelowFuel] at h
  | succ fuel ih =>
    simp only [reachesBelowFuel] at h
    cases hlt : Nat.blt (compStepFast cur) start
    · rw [hlt] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (compStepFast cur) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [compIter_succ, ← compStepFast_eq]
      exact hk
    · refine ⟨1, ?_⟩
      rw [compIter_succ, compIter_zero, ← compStepFast_eq]
      exact Nat.blt_eq.mp hlt

theorem reachesOneFuel_sound (fuel n : ℕ) (h : reachesOneFuel fuel n = true) :
    CompReachesOne n := by
  induction fuel generalizing n with
  | zero =>
    simp only [reachesOneFuel, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ fuel ih =>
    simp only [reachesOneFuel] at h
    cases h1 : (n == 1)
    · rw [h1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (compStepFast n) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [compIter_succ, ← compStepFast_eq]
      exact hk
    · exact ⟨0, beq_iff_eq.mp h1⟩

theorem reachesOne_of_reachesOneFuel {fuel n : ℕ} (hn : 0 < n)
    (h : reachesOneFuel fuel n = true) : ReachesOne n :=
  (reachesOne_iff_compReachesOne hn).mpr (reachesOneFuel_sound fuel n h)

/-!
## 2. Analytic Residue-Class Drop Lemmas (Mod 32 Sieve)
-/

section Mod32AnalyticDrops

theorem compIter_drop_even {n : ℕ} (hgt : 1 < n) (h : n % 2 = 0) :
    ∃ k, compIter k n < n := by
  refine ⟨1, ?_⟩
  rw [compIter_succ, compIter_zero, compStep_even h]
  omega

theorem compIter_drop_mod4_eq1 {n : ℕ} (hgt : 1 < n) (h : n % 4 = 1) :
    ∃ k, compIter k n < n := by
  refine ⟨2, ?_⟩
  rw [compIter_succ, compIter_succ, compIter_zero]
  have h1 : n % 2 = 1 := by omega
  rw [compStep_odd h1]
  have h2 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  rw [compStep_even h2]
  omega

theorem compIter_drop_mod16_eq3 {n : ℕ} (h : n % 16 = 3) :
    ∃ k, compIter k n < n := by
  refine ⟨4, ?_⟩
  rw [compIter_succ, compIter_succ, compIter_succ, compIter_succ, compIter_zero]
  have h1 : n % 2 = 1 := by omega
  rw [compStep_odd h1]
  have h2 : ((3 * n + 1) / 2) % 2 = 1 := by omega
  rw [compStep_odd h2]
  have h3 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 0 := by omega
  rw [compStep_even h3]
  have h4 : (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) % 2 = 0 := by omega
  rw [compStep_even h4]
  omega

theorem compIter_drop_mod32_eq11 {n : ℕ} (h : n % 32 = 11) :
    ∃ k, compIter k n < n := by
  refine ⟨5, ?_⟩
  rw [compIter_succ, compIter_succ, compIter_succ, compIter_succ, compIter_succ, compIter_zero]
  have h1 : n % 2 = 1 := by omega
  rw [compStep_odd h1]
  have h2 : ((3 * n + 1) / 2) % 2 = 1 := by omega
  rw [compStep_odd h2]
  have h3 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 0 := by omega
  rw [compStep_even h3]
  have h4 : (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) % 2 = 1 := by omega
  rw [compStep_odd h4]
  have h5 : ((3 * (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) + 1) / 2) % 2 = 0 := by omega
  rw [compStep_even h5]
  omega

theorem compIter_drop_mod32_eq23 {n : ℕ} (h : n % 32 = 23) :
    ∃ k, compIter k n < n := by
  refine ⟨5, ?_⟩
  rw [compIter_succ, compIter_succ, compIter_succ, compIter_succ, compIter_succ, compIter_zero]
  have h1 : n % 2 = 1 := by omega
  rw [compStep_odd h1]
  have h2 : ((3 * n + 1) / 2) % 2 = 1 := by omega
  rw [compStep_odd h2]
  have h3 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 1 := by omega
  rw [compStep_odd h3]
  have h4 : ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) % 2 = 0 := by omega
  rw [compStep_even h4]
  have h5 : (((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) / 2) % 2 = 0 := by omega
  rw [compStep_even h5]
  omega

end Mod32AnalyticDrops

/-!
## 3. Balanced Binary-Tree Range Checker and Sound Reflection Theorem
-/

/-- Checks the 4 surviving mod-32 residue classes in block `m`:
`32 * m + 7`, `32 * m + 15`, `32 * m + 27`, and `32 * m + 31`. -/
def checkBlock32 (fuel m : ℕ) : Bool :=
  reachesBelowFuel (32 * m + 7) fuel (32 * m + 7) &&
  reachesBelowFuel (32 * m + 15) fuel (32 * m + 15) &&
  reachesBelowFuel (32 * m + 27) fuel (32 * m + 27) &&
  reachesBelowFuel (32 * m + 31) fuel (32 * m + 31)

/-- Balanced binary-tree traversal checking `checkBlock32 fuel m` for all `m ∈ [lo, hi)`.
Structurally recursive on `depth` so kernel reduction depth is `O(log (hi - lo))`. -/
def checkBlocksAux (fuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
      if Nat.ble hi lo then true
      else if lo + 1 == hi then checkBlock32 fuel lo
      else false
  | depth + 1, lo, hi =>
      if Nat.ble hi lo then true
      else if lo + 1 == hi then checkBlock32 fuel lo
      else
        let mid := (lo + hi) / 2
        checkBlocksAux fuel depth lo mid && checkBlocksAux fuel depth mid hi

/-- Top-level range verifier checking all integers `1 ≤ n ≤ N` with step budget `fuel`.
Supports ranges up to `32 * 2^24` (over `5 * 10^8`); returns `false` if exceeded. -/
def checkAllBelow (fuel N : ℕ) : Bool :=
  checkBlocksAux fuel 24 0 (N / 32 + 1)

private theorem checkBlock32_sound {fuel m : ℕ} (h : checkBlock32 fuel m = true) :
    (∃ k, compIter k (32 * m + 7) < 32 * m + 7) ∧
    (∃ k, compIter k (32 * m + 15) < 32 * m + 15) ∧
    (∃ k, compIter k (32 * m + 27) < 32 * m + 27) ∧
    (∃ k, compIter k (32 * m + 31) < 32 * m + 31) := by
  unfold checkBlock32 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨reachesBelowFuel_sound _ _ _ h.1.1.1,
         reachesBelowFuel_sound _ _ _ h.1.1.2,
         reachesBelowFuel_sound _ _ _ h.1.2,
         reachesBelowFuel_sound _ _ _ h.2⟩

private theorem checkBlocksAux_sound (fuel depth lo hi : ℕ)
    (h : checkBlocksAux fuel depth lo hi = true) :
    ∀ m, lo ≤ m → m < hi → checkBlock32 fuel m = true := by
  induction depth generalizing lo hi with
  | zero =>
    intro m hlo hhi
    simp only [checkBlocksAux] at h
    cases hle : Nat.ble hi lo
    · rw [hle] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases heq : (lo + 1 == hi)
      · rw [heq] at h; simp at h
      · rw [heq] at h
        simp only [↓reduceIte] at h
        have hhi' : lo + 1 = hi := beq_iff_eq.mp heq
        have hm : m = lo := by omega
        subst hm
        exact h
    · have : hi ≤ lo := Nat.le_of_ble_eq_true hle
      omega
  | succ depth ih =>
    intro m hlo hhi
    simp only [checkBlocksAux] at h
    cases hle : Nat.ble hi lo
    · rw [hle] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases heq : (lo + 1 == hi)
      · rw [heq] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hmid : m < (lo + hi) / 2
        · exact ih lo ((lo + hi) / 2) h.1 m hlo hmid
        · exact ih ((lo + hi) / 2) hi h.2 m (by omega) hhi
      · rw [heq] at h
        simp only [↓reduceIte] at h
        have hhi' : lo + 1 = hi := beq_iff_eq.mp heq
        have hm : m = lo := by omega
        subst hm
        exact h
    · have : hi ≤ lo := Nat.le_of_ble_eq_true hle
      omega

/-- **Sound Reflection Theorem**: if `checkAllBelow fuel N = true`, then every positive natural
number `n ≤ N` reaches `1` under `collatzStep`. -/
theorem checkAllBelow_sound (fuel N : ℕ) (h : checkAllBelow fuel N = true) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  have hblocks : ∀ m, m < N / 32 + 1 → checkBlock32 fuel m = true :=
    fun m hm => checkBlocksAux_sound fuel 24 0 (N / 32 + 1) h m (Nat.zero_le m) hm
  intro n hn hnN
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact reachesOne_one
    · have hgt : 1 < n := by omega
      have hdrop : ∃ k, compIter k n < n := by
        by_cases heven : n % 2 = 0
        · exact compIter_drop_even hgt heven
        · by_cases h4 : n % 4 = 1
          · exact compIter_drop_mod4_eq1 hgt h4
          · by_cases h16 : n % 16 = 3
            · exact compIter_drop_mod16_eq3 h16
            · by_cases h11 : n % 32 = 11
              · exact compIter_drop_mod32_eq11 h11
              · by_cases h23 : n % 32 = 23
                · exact compIter_drop_mod32_eq23 h23
                · let q := n / 32
                  have hq : q < N / 32 + 1 := by omega
                  have hb := checkBlock32_sound (hblocks q hq)
                  have hr : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
                  rcases hr with hr | hr | hr | hr
                  · have hn_eq : n = 32 * q + 7 := by omega
                    rw [hn_eq]; exact hb.1
                  · have hn_eq : n = 32 * q + 15 := by omega
                    rw [hn_eq]; exact hb.2.1
                  · have hn_eq : n = 32 * q + 27 := by omega
                    rw [hn_eq]; exact hb.2.2.1
                  · have hn_eq : n = 32 * q + 31 := by omega
                    rw [hn_eq]; exact hb.2.2.2
      rcases hdrop with ⟨k, hk⟩
      have hreach_k : ReachesOne (compIter k n) :=
        ih (compIter k n) hk (compIter_pos hn k) (by omega)
      rw [← collatzIter_compIter k n] at hreach_k
      exact reachesOne_of_collatzIter hreach_k

/-!
## 4. Concrete Kernel-Verified Range Theorem
-/

private theorem checkAllBelow_25000 : checkAllBelow 250 25000 = true :=
  rfl

/-- Every positive natural number `n ≤ 25000` reaches `1` under `collatzStep`,
verified purely by Lean 4 kernel reduction. -/
theorem reachesOne_le_25000 : ∀ n, 0 < n → n ≤ 25000 → ReachesOne n :=
  checkAllBelow_sound 250 25000 checkAllBelow_25000

/-- Every positive natural number `n ≤ 10000` reaches `1` under `collatzStep`. -/
theorem reachesOne_le_10000 : ∀ n, 0 < n → n ≤ 10000 → ReachesOne n :=
  fun n hn hle => reachesOne_le_25000 n hn (by omega)

/-- Any periodic point of `syracuseStep` that is odd and `≤ 25000` must equal `1`. -/
theorem syracuse_no_nontrivial_cycle_le_25000 {n : ℕ} (hodd : Odd n) (hle : n ≤ 25000)
    (hper : SyracusePeriodic n) : n = 1 := by
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hreach : SyracuseReachesOne n :=
    (reachesOne_iff_syracuseReachesOne hodd').mp (reachesOne_le_25000 n (by omega) hle)
  exact (syracusePeriodic_reachesOne_iff hper).mp hreach

end
