module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalPureNatHarmonicProductAMGMWeierstrassEnergyAndModQSquareMarkovBudgetZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Dual-Prefix Ballot / Sturmian Dominance, Upward/Downward Arc Product & Amplitude Bounds, and Exact `r`-Step Rolling-Window Laws (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`, ZERO `Real.log`, ZERO Baker/PNT/Sieves)

This module proves three universal pure-`ℕ` dynamical laws for generalized affine Syracuse cycles
`2 ^ v_j * x_{j+1} = q * x_j ± c` (`∀ q ≥ 3` odd, `∀ c ≥ 1` odd, `∀ k ≥ 1`), with ZERO real
numbers, ZERO `Real.log`, ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Universal Dual-Prefix Ballot / Sturmian Dominance at Global Extrema (`BOTH q x + c` & `q x - c`)**:
   - `exists_cycle_min_and_max`: Every `k ≥ 1` cycle attains both a global minimum `j_min < k` and
     a global maximum `j_max < k`.
   - `universal_affine_plus_dual_prefix_ballot_dominance`: On EVERY positive `k`-step `q x + c` cycle
     (`1 ≤ c, 1 ≤ k, x k = x 0`), for EVERY step horizon `r ≥ 1`:
     - **Forward Ballot Dominance at `x_max`**: **`q ^ r < 2 ^ fwdWinSum v k j_max r`**!
     - **Backward Ballot Dominance at `x_min`**: **`q ^ r < 2 ^ backWinSum v k j_min r`**!
     - **Local Step Monotonicity**: `x ((j + 1) % k) ≤ x j → q < 2 ^ v j` AND `2 ^ v j < q → x j < x ((j + 1) % k)`.
   - `universal_affine_minus_dual_prefix_ballot_dominance`: On EVERY positive `k`-step `q x - c` cycle,
     for EVERY `r ≥ 1`:
     - **Forward Ballot Dominance at `x_min`**: **`2 ^ fwdWinSum v k j_min r < q ^ r`**!
     - **Backward Ballot Dominance at `x_max`**: **`2 ^ backWinSum v k j_max r < q ^ r`**!
     - In particular, on EVERY `3x - c` cycle, **`v j_min = 1`** AND **`v ((j_max + k - 1) % k) = 1`**!
   - `collatz_and_five_x_explicit_ballot_floors`: Explicit sharp `r = 1..7` shift-sum floors for `3x + c`
     (`2, 4, 5, 7, 8, 10, 12`), ceilings for `3x - c` (`1, 3, 4, 6, 7, 9, 11`, attaining `4/7` exact
     equalities on `3x - 1 {17..91}`!), and floors for `5x + c` (`3, 5, 7`, exact on all 3 `5x + 1` cycles!).
2. **§2. Exact Upward/Downward Arc Product & Sharp Amplitude Bounds (`BOTH q x + c` & `q x - c`)**:
   - `universal_affine_plus_upward_downward_arc_bounds` & `minus`: Splitting ANY non-constant cycle
     at `j_min` and `j_max` into upward arc `(d_up, S_up)` and downward arc `(d_dn, S_dn)` (`d_up + d_dn = k`,
     `S_up + S_dn = S`):
     - On `q x + c`: **`2 ^ S_up * x_max * x_min ^ (d_up - 1) ≤ (q * x_min + c) ^ d_up`**,
       **`(q * x_max + c) ^ d_dn ≤ 2 ^ S_dn * x_min * x_max ^ (d_dn - 1)`**, and **`q ^ d_dn * x_max < 2 ^ S_dn * x_min`**!
     - On `q x - c`: **`(q * x_min - c) ^ d_up ≤ 2 ^ S_up * x_max * x_min ^ (d_up - 1)`**,
       **`2 ^ S_dn * x_min * x_max ^ (d_dn - 1) ≤ (q * x_max - c) ^ d_dn`**, and **`2 ^ S_dn * x_min < q ^ d_dn * x_max`**!
3. **§3. Exact `r`-Step Rolling-Window Conservation & Universal Two-Sided Window Existence (`∀ r ≥ 1, ∀ k ≥ 1`)**:
   - `exact_rolling_window_sum_conservation`: **`sumSeq (fun j => fwdWinSum v k j r) k = r * qShiftSum v k`**.
   - `universal_rolling_window_pigeonhole_sandwich`:
     `(∃ j_lo < k, k * fwdWinSum v k j_lo r ≤ r * S) ∧ (∃ j_hi < k, r * S ≤ k * fwdWinSum v k j_hi r)`.
   - `collatz_universal_all_r_two_sided_window_existence`: On EVERY nontrivial `3x + 1` cycle (`∀ j ≤ k, 2 ≤ x j`),
     for EVERY window width `r ≥ 1`:
     **`(∃ j_lo < k, 2 ^ fwdWinSum v k j_lo r * 3 ^ r < 10 ^ r) ∧ (∃ j_hi < k, 3 ^ r < 2 ^ fwdWinSum v k j_hi r)`**,
     plus explicit `r = 1..4` brackets (`1 / ≥ 2`, `≤ 3 / ≥ 4`, `≤ 5 / ≥ 5`, `≤ 6 / ≥ 7`)!
4. **§4. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` & `{17..91}` exact ballot equalities & arc bounds,
   - ALL 3 genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`),
   - `3x + 1 {1}`, `ℤ_{(2)}` `1 / 13` (`3x + 13 {1}`), & `3x + 7 {5, 11}` separating `2^{W_r} * 3^r < 10^r`!
-/

@[expose] public section

namespace UniversalBallotDominanceArcAndRollingWindowTheory

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalHarmonicProductEnergyAndModQSquareTheory

/-! ## §0. Forward & Backward `r`-Step Rolling-Window Shift Sums -/

/-- Forward `r`-step rolling-window shift sum starting at offset `j` on a `k`-cycle:
`fwdWinSum v k j r = ∑_{t=0}^{r-1} v ((j + t) % k)`. -/
def fwdWinSum (v : ℕ → ℕ) (k j : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => fwdWinSum v k j r + v ((j + r) % k)

/-- Backward `r`-step rolling-window shift sum ending at offset `j` on a `k`-cycle:
`backWinSum v k j r = ∑_{t=1}^{r} v ((j - t) mod k)`, written subtraction-safely via `j + k * t - t`. -/
def backWinSum (v : ℕ → ℕ) (k j : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => backWinSum v k j r + v ((j + k * (r + 1) - (r + 1)) % k)

/-! ### Private Modular, Window, & Arc Helpers -/

private theorem mod_add_one_eq {k n : ℕ} : (n + 1) % k = (n % k + 1) % k := by
  rw [Nat.add_mod n 1 k, ← Nat.mod_mod n k, ← Nat.add_mod, Nat.mod_mod]

private theorem back_idx_succ_mod {k j r : ℕ} (hk : 1 ≤ k) :
    ((j + k * (r + 1) - (r + 1)) % k + 1) % k = (j + k * r - r) % k := by
  have hkr : r ≤ k * r := Nat.le_mul_of_pos_left r hk
  have hkr1 : r + 1 ≤ k * (r + 1) := Nat.le_mul_of_pos_left (r + 1) hk
  have heq : j + k * (r + 1) - (r + 1) + 1 = (j + k * r - r) + k := by
    rw [Nat.mul_succ]; omega
  rw [← mod_add_one_eq, heq, Nat.add_mod_right]

private theorem fwdWinSum_add (v : ℕ → ℕ) (k j a : ℕ) :
    ∀ b, fwdWinSum v k j (a + b) = fwdWinSum v k j a + fwdWinSum v k ((j + a) % k) b
  | 0 => by simp [fwdWinSum]
  | b + 1 => by
    rw [← Nat.add_assoc, fwdWinSum, fwdWinSum_add v k j a b, fwdWinSum]
    have hmod : ((j + a) % k + b) % k = (j + (a + b)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hmod]; omega

private theorem fwdWinSum_zero_eq_qShiftSum {v : ℕ → ℕ} {k : ℕ} :
    ∀ r ≤ k, fwdWinSum v k 0 r = qShiftSum v r
  | 0, _ => rfl
  | r + 1, hr => by
    rw [fwdWinSum, qShiftSum, fwdWinSum_zero_eq_qShiftSum r (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]

private theorem fwdWinSum_full_eq_qShiftSum {v : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    fwdWinSum v k j k = qShiftSum v k := by
  have h1 := fwdWinSum_add v k j (k - j) j
  rw [show k - j + j = k by omega, show (j + (k - j)) % k = 0 by rw [show j + (k - j) = k by omega, Nat.mod_self]] at h1
  have h2 := fwdWinSum_add v k 0 j (k - j)
  rw [show j + (k - j) = k by omega, zero_add, Nat.mod_eq_of_lt hj] at h2
  have h3 := fwdWinSum_zero_eq_qShiftSum (v := v) (k := k) k le_rfl
  omega

private theorem sumSeq_rot_one {f : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    sumSeq (fun j => f ((j + 1) % k)) k = sumSeq f k := by
  have hgen : ∀ n ≤ k, sumSeq (fun j => f ((j + 1) % k)) n =
      if n = k then sumSeq (fun j => f (j + 1)) (k - 1) + f 0 else sumSeq (fun j => f (j + 1)) n := by
    intro n; induction n with
    | zero => intro _; simp [sumSeq, show (0 : ℕ) ≠ k by omega]
    | succ n ih =>
      intro hnk
      by_cases hlast : n + 1 = k
      · have hne : n ≠ k := by omega
        have hprev := ih (by omega)
        simp only [hne, ↓reduceIte] at hprev
        rw [sumSeq, hprev]
        simp only [hlast, ↓reduceIte, Nat.mod_self, show k - 1 = n by omega]
      · have hne : n ≠ k := by omega
        have hprev := ih (by omega)
        simp only [hne, ↓reduceIte] at hprev
        rw [sumSeq, hprev, sumSeq]
        simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt (by omega : n + 1 < k)]
  have h1 := hgen k le_rfl
  simp only [↓reduceIte] at h1
  have h2 : sumSeq f k = f 0 + sumSeq (fun j => f (j + 1)) (k - 1) := by
    have hshift : ∀ m, sumSeq f (m + 1) = f 0 + sumSeq (fun j => f (j + 1)) m := by
      intro m; induction m with
      | zero => simp [sumSeq]
      | succ m ihm => rw [sumSeq, ihm, sumSeq]; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa using hshift m
  omega

private theorem sumSeq_add_local (f g : ℕ → ℕ) :
    ∀ k, sumSeq (fun j => f j + g j) k = sumSeq f k + sumSeq g k
  | 0 => rfl
  | k + 1 => by rw [sumSeq, sumSeq, sumSeq, sumSeq_add_local f g k]; omega

private theorem sumSeq_congr_local {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumSeq f k = sumSeq g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [sumSeq, sumSeq, sumSeq_congr_local k (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private theorem sumSeq_rot_general {f : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    ∀ r, sumSeq (fun j => f ((j + r) % k)) k = sumSeq f k
  | 0 => sumSeq_congr_local k (fun j hj => by rw [add_zero, Nat.mod_eq_of_lt hj])
  | r + 1 => by
    have hstep : sumSeq (fun j => f ((j + (r + 1)) % k)) k =
        sumSeq (fun j => f (((j + 1) % k + r) % k)) k :=
      sumSeq_congr_local k (fun j _ => by
        congr 1
        rw [show j + (r + 1) = (j + 1) + r by omega, Nat.add_mod (j + 1) r k,
          ← Nat.mod_mod (j + 1) k, ← Nat.add_mod, Nat.mod_mod])
    rw [hstep, sumSeq_rot_one (f := fun j => f ((j + r) % k)) hk, sumSeq_rot_general hk r]

private theorem stepX_plus_mod {q c k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) (n : ℕ) :
    2 ^ v (n % k) * x ((n + 1) % k) = q * x (n % k) + c := by
  have hlt : n % k < k := Nat.mod_lt _ (by omega)
  have hst := (hchain.2 (n % k) hlt).2
  rw [mod_add_one_eq]
  by_cases hlast : n % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlast]; exact hst
  · have heq : n % k + 1 = k := by omega
    have hx_eq : x (n % k + 1) = x 0 := by rw [heq, hcyc]
    rw [heq, Nat.mod_self, ← hx_eq]; exact hst

private theorem stepX_minus_mod {q c k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) (n : ℕ) :
    2 ^ v (n % k) * x ((n + 1) % k) = q * x (n % k) - c ∧ c < q * x (n % k) := by
  have hlt : n % k < k := Nat.mod_lt _ (by omega)
  have h1 := (hchain.2 (n % k) hlt).2.1
  have hst := (hchain.2 (n % k) hlt).2.2
  refine ⟨?_, h1⟩
  rw [mod_add_one_eq]
  by_cases hlast : n % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlast]; exact hst
  · have heq : n % k + 1 = k := by omega
    have hx_eq : x (n % k + 1) = x 0 := by rw [heq, hcyc]
    rw [heq, Nat.mod_self, ← hx_eq]; exact hst

/-- Forward `r`-step strict growth on a `q x + c` cycle (`1 ≤ c, 1 ≤ r`). -/
private theorem fwd_r_step_plus_strict {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) (j : ℕ) :
    ∀ r, 1 ≤ r → q ^ r * x (j % k) < 2 ^ fwdWinSum v k j r * x ((j + r) % k) := by
  intro r; induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    cases r with
    | zero =>
      simp only [fwdWinSum, zero_add, add_zero, pow_one]
      have h0 := stepX_plus_mod hk hchain hcyc j; omega
    | succ r' =>
      set m := r' + 1
      by_cases hq0 : q = 0
      · subst hq0
        simp only [zero_pow (Nat.succ_ne_zero m), zero_mul]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (hchain.1 ((j + (m + 1)) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).1
      · have hprev := ih (Nat.succ_pos r')
        have hst := stepX_plus_mod hk hchain hcyc (j + m)
        have h2pos : 0 < 2 ^ fwdWinSum v k j m := Nat.pow_pos (by decide)
        have hwin : fwdWinSum v k j (m + 1) = fwdWinSum v k j m + v ((j + m) % k) := rfl
        have hstep_gt : q * x ((j + m) % k) < 2 ^ v ((j + m) % k) * x ((j + (m + 1)) % k) := by
          rw [show j + (m + 1) = (j + m) + 1 by omega, hst]; omega
        calc q ^ (m + 1) * x (j % k) = q * (q ^ m * x (j % k)) := by rw [pow_succ']; ring
          _ < q * (2 ^ fwdWinSum v k j m * x ((j + m) % k)) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = 2 ^ fwdWinSum v k j m * (q * x ((j + m) % k)) := by ring
          _ < 2 ^ fwdWinSum v k j m * (2 ^ v ((j + m) % k) * x ((j + (m + 1)) % k)) :=
              Nat.mul_lt_mul_of_pos_left hstep_gt h2pos
          _ = 2 ^ fwdWinSum v k j (m + 1) * x ((j + (m + 1)) % k) := by rw [hwin, pow_add]; ring

/-- Backward `r`-step strict growth on a `q x + c` cycle (`1 ≤ c, 1 ≤ r`). -/
private theorem back_r_step_plus_strict {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) (j : ℕ) :
    ∀ r, 1 ≤ r → q ^ r * x ((j + k * r - r) % k) < 2 ^ backWinSum v k j r * x (j % k) := by
  intro r; induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    have hstep_b : 2 ^ v ((j + k * (r + 1) - (r + 1)) % k) * x ((j + k * r - r) % k) =
        q * x ((j + k * (r + 1) - (r + 1)) % k) + c := by
      have hst := stepX_plus_mod hk hchain hcyc (j + k * (r + 1) - (r + 1))
      rw [mod_add_one_eq, back_idx_succ_mod hk] at hst
      exact hst
    cases r with
    | zero =>
      simp only [backWinSum, zero_add, pow_one]
      have h0 : j + k * 0 - 0 = j := by omega
      rw [h0, show (0 : ℕ) + 1 = 1 by decide] at hstep_b; omega
    | succ r' =>
      set m := r' + 1
      by_cases hq0 : q = 0
      · subst hq0
        simp only [zero_pow (Nat.succ_ne_zero m), zero_mul]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (hchain.1 (j % k) (le_of_lt (Nat.mod_lt _ (by omega)))).1
      · have hprev := ih (Nat.succ_pos r')
        have h2v : 0 < 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) := Nat.pow_pos (by decide)
        have hwin : backWinSum v k j (m + 1) = backWinSum v k j m + v ((j + k * (m + 1) - (m + 1)) % k) := rfl
        calc q ^ (m + 1) * x ((j + k * (m + 1) - (m + 1)) % k)
            = q ^ m * (q * x ((j + k * (m + 1) - (m + 1)) % k)) := by rw [pow_succ]; ring
          _ < q ^ m * (2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * x ((j + k * m - m) % k)) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
          _ = 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * (q ^ m * x ((j + k * m - m) % k)) := by ring
          _ < 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * (2 ^ backWinSum v k j m * x (j % k)) :=
              Nat.mul_lt_mul_of_pos_left hprev h2v
          _ = 2 ^ backWinSum v k j (m + 1) * x (j % k) := by rw [hwin, pow_add]; ring

/-- Forward `r`-step strict drop on a `q x - c` cycle (`1 ≤ c, 1 ≤ r`). -/
private theorem fwd_r_step_minus_strict {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) (j : ℕ) :
    ∀ r, 1 ≤ r → 2 ^ fwdWinSum v k j r * x ((j + r) % k) < q ^ r * x (j % k) := by
  have hqpos : 0 < q := by
    have h1 := (hchain.2 0 (by omega)).2.1
    by_contra hq0
    have hq : q = 0 := by omega
    rw [hq, zero_mul] at h1; omega
  intro r; induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    cases r with
    | zero =>
      simp only [fwdWinSum, zero_add, add_zero, pow_one]
      obtain ⟨h0, hlt0⟩ := stepX_minus_mod hk hchain hcyc j; omega
    | succ r' =>
      set m := r' + 1
      have hprev := ih (Nat.succ_pos r')
      obtain ⟨hst, hlt⟩ := stepX_minus_mod hk hchain hcyc (j + m)
      have h2pos : 0 < 2 ^ fwdWinSum v k j m := Nat.pow_pos (by decide)
      have hwin : fwdWinSum v k j (m + 1) = fwdWinSum v k j m + v ((j + m) % k) := rfl
      have hstep_lt : 2 ^ v ((j + m) % k) * x ((j + (m + 1)) % k) < q * x ((j + m) % k) := by
        rw [show j + (m + 1) = (j + m) + 1 by omega]; omega
      calc 2 ^ fwdWinSum v k j (m + 1) * x ((j + (m + 1)) % k)
          = 2 ^ fwdWinSum v k j m * (2 ^ v ((j + m) % k) * x ((j + (m + 1)) % k)) := by rw [hwin, pow_add]; ring
        _ < 2 ^ fwdWinSum v k j m * (q * x ((j + m) % k)) := Nat.mul_lt_mul_of_pos_left hstep_lt h2pos
        _ = q * (2 ^ fwdWinSum v k j m * x ((j + m) % k)) := by ring
        _ < q * (q ^ m * x (j % k)) := Nat.mul_lt_mul_of_pos_left hprev hqpos
        _ = q ^ (m + 1) * x (j % k) := by rw [pow_succ']; ring

/-- Backward `r`-step strict drop on a `q x - c` cycle (`1 ≤ c, 1 ≤ r`). -/
private theorem back_r_step_minus_strict {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) (j : ℕ) :
    ∀ r, 1 ≤ r → 2 ^ backWinSum v k j r * x (j % k) < q ^ r * x ((j + k * r - r) % k) := by
  have hqpos : 0 < q := by
    have h1 := (hchain.2 0 (by omega)).2.1
    by_contra hq0
    have hq : q = 0 := by omega
    rw [hq, zero_mul] at h1; omega
  intro r; induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    obtain ⟨hst, hlt⟩ := stepX_minus_mod hk hchain hcyc (j + k * (r + 1) - (r + 1))
    rw [mod_add_one_eq, back_idx_succ_mod hk] at hst
    cases r with
    | zero =>
      simp only [backWinSum, zero_add, pow_one]
      have h0 : j + k * 0 - 0 = j := by omega
      rw [h0] at hst; rw [show (0 : ℕ) + 1 = 1 by decide] at hst hlt; omega
    | succ r' =>
      set m := r' + 1
      have hprev := ih (Nat.succ_pos r')
      have h2v : 0 < 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) := Nat.pow_pos (by decide)
      have hwin : backWinSum v k j (m + 1) = backWinSum v k j m + v ((j + k * (m + 1) - (m + 1)) % k) := rfl
      calc 2 ^ backWinSum v k j (m + 1) * x (j % k)
          = 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * (2 ^ backWinSum v k j m * x (j % k)) := by rw [hwin, pow_add]; ring
        _ < 2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * (q ^ m * x ((j + k * m - m) % k)) :=
            Nat.mul_lt_mul_of_pos_left hprev h2v
        _ = q ^ m * (2 ^ v ((j + k * (m + 1) - (m + 1)) % k) * x ((j + k * m - m) % k)) := by ring
        _ < q ^ m * (q * x ((j + k * (m + 1) - (m + 1)) % k)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hqpos)
        _ = q ^ (m + 1) * x ((j + k * (m + 1) - (m + 1)) % k) := by rw [pow_succ]; ring

/-! ## §1. Extrema Existence & Universal Dual-Prefix Ballot / Sturmian Dominance -/

section DualPrefixBallotDominance

/-- Every finite non-empty sequence `x : ℕ → ℕ` on `{0, ..., k - 1}` (`1 ≤ k`) attains both a global
minimum index `j_min < k` and a global maximum index `j_max < k`. -/
theorem exists_cycle_min_and_max (x : ℕ → ℕ) :
    ∀ k, 1 ≤ k → (∃ j_min < k, ∀ i < k, x j_min ≤ x i) ∧ (∃ j_max < k, ∀ i < k, x i ≤ x j_max)
  | 0, hk => by omega
  | 1, _ => ⟨⟨0, by decide, fun i hi => by have hi0 : i = 0 := (by omega); rw [hi0]⟩,
             ⟨0, by decide, fun i hi => by have hi0 : i = 0 := (by omega); rw [hi0]⟩⟩
  | k + 2, _ => by
    obtain ⟨⟨jmin, hjmin, hle⟩, ⟨jmax, hjmax, hge⟩⟩ := exists_cycle_min_and_max x (k + 1) (Nat.succ_pos k)
    refine ⟨?_, ?_⟩
    · by_cases h : x (k + 1) ≤ x jmin
      · refine ⟨k + 1, Nat.lt_succ_self (k + 1), fun i hi => ?_⟩
        by_cases hik : i = k + 1
        · rw [hik]
        · exact le_trans h (hle i (by omega))
      · refine ⟨jmin, by omega, fun i hi => ?_⟩
        by_cases hik : i = k + 1
        · rw [hik]; omega
        · exact hle i (by omega)
    · by_cases h : x jmax ≤ x (k + 1)
      · refine ⟨k + 1, Nat.lt_succ_self (k + 1), fun i hi => ?_⟩
        by_cases hik : i = k + 1
        · rw [hik]
        · exact le_trans (hge i (by omega)) h
      · refine ⟨jmax, by omega, fun i hi => ?_⟩
        by_cases hik : i = k + 1
        · rw [hik]; omega
        · exact hge i (by omega)

/-- **UNIVERSAL `q x + c` DUAL-PREFIX BALLOT / STURMIAN DOMINANCE (`∀ q, c, k ≥ 1`)**:
On EVERY positive `k`-step `q x + c` cycle (`1 ≤ c, 1 ≤ k, x k = x 0`):
1. **Forward Ballot Dominance at ANY global maximum `j_max < k`**:
   **`∀ r, 1 ≤ r → q ^ r < 2 ^ fwdWinSum v k j_max r`**!
2. **Backward Ballot Dominance at ANY global minimum `j_min < k`**:
   **`∀ r, 1 ≤ r → q ^ r < 2 ^ backWinSum v k j_min r`**!
3. **Local Step Monotonicity (`∀ j < k`)**:
   `(x ((j + 1) % k) ≤ x j → q < 2 ^ v j) ∧ (2 ^ v j < q → x j < x ((j + 1) % k))`! -/
theorem universal_affine_plus_dual_prefix_ballot_dominance {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) :
    (∀ j_max < k, (∀ i < k, x i ≤ x j_max) → ∀ r, 1 ≤ r → q ^ r < 2 ^ fwdWinSum v k j_max r) ∧
    (∀ j_min < k, (∀ i < k, x j_min ≤ x i) → ∀ r, 1 ≤ r → q ^ r < 2 ^ backWinSum v k j_min r) ∧
    (∀ j < k, (x ((j + 1) % k) ≤ x j → q < 2 ^ v j) ∧ (2 ^ v j < q → x j < x ((j + 1) % k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro jmax hjmax hmax r hr
    have hst := fwd_r_step_plus_strict hc hk hchain hcyc jmax r hr
    rw [Nat.mod_eq_of_lt hjmax] at hst
    have hle : x ((jmax + r) % k) ≤ x jmax := hmax ((jmax + r) % k) (Nat.mod_lt _ (by omega))
    have hmul : q ^ r * x ((jmax + r) % k) < 2 ^ fwdWinSum v k jmax r * x ((jmax + r) % k) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (q ^ r) hle) hst
    exact Nat.lt_of_mul_lt_mul_right hmul
  · intro jmin hjmin hmin r hr
    have hst := back_r_step_plus_strict hc hk hchain hcyc jmin r hr
    rw [Nat.mod_eq_of_lt hjmin] at hst
    have hle : x jmin ≤ x ((jmin + k * r - r) % k) := hmin ((jmin + k * r - r) % k) (Nat.mod_lt _ (by omega))
    have hmul : q ^ r * x jmin < 2 ^ backWinSum v k jmin r * x jmin :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (q ^ r) hle) hst
    exact Nat.lt_of_mul_lt_mul_right hmul
  · intro j hj
    have hst := fwd_r_step_plus_strict hc hk hchain hcyc j 1 le_rfl
    simp only [fwdWinSum, zero_add, add_zero, pow_one, Nat.mod_eq_of_lt hj] at hst
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left q hle) hst)
    · have : 2 ^ v j * x j < 2 ^ v j * x ((j + 1) % k) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (hchain.1 j (by omega)).1) (le_of_lt hst)
      exact Nat.lt_of_mul_lt_mul_left this

/-- **UNIVERSAL DUAL `q x - c` DUAL-PREFIX BALLOT / STURMIAN DOMINANCE (`∀ q, c, k ≥ 1`)**:
On EVERY positive `k`-step `q x - c` cycle (`1 ≤ c, 1 ≤ k, x k = x 0`):
1. **Forward Ballot Dominance at ANY global minimum `j_min < k`**:
   **`∀ r, 1 ≤ r → 2 ^ fwdWinSum v k j_min r < q ^ r`**!
2. **Backward Ballot Dominance at ANY global maximum `j_max < k`**:
   **`∀ r, 1 ≤ r → 2 ^ backWinSum v k j_max r < q ^ r`**!
3. **Forced `v = 1` Extrema on EVERY `3x - c` Cycle**: when `q = 3`, **`v j_min = 1`** AND
   **`v ((j_max + k - 1) % k) = 1`**! -/
theorem universal_affine_minus_dual_prefix_ballot_dominance {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) :
    (∀ j_min < k, (∀ i < k, x j_min ≤ x i) → ∀ r, 1 ≤ r → 2 ^ fwdWinSum v k j_min r < q ^ r) ∧
    (∀ j_max < k, (∀ i < k, x i ≤ x j_max) → ∀ r, 1 ≤ r → 2 ^ backWinSum v k j_max r < q ^ r) ∧
    (q = 3 → ∀ j_min < k, (∀ i < k, x j_min ≤ x i) → v j_min = 1) ∧
    (q = 3 → ∀ j_max < k, (∀ i < k, x i ≤ x j_max) → v ((j_max + k - 1) % k) = 1) := by
  have hfwd : ∀ j_min < k, (∀ i < k, x j_min ≤ x i) → ∀ r, 1 ≤ r → 2 ^ fwdWinSum v k j_min r < q ^ r := by
    intro jmin hjmin hmin r hr
    have hst := fwd_r_step_minus_strict hc hk hchain hcyc jmin r hr
    rw [Nat.mod_eq_of_lt hjmin] at hst
    have hle : x jmin ≤ x ((jmin + r) % k) := hmin ((jmin + r) % k) (Nat.mod_lt _ (by omega))
    have hmul : 2 ^ fwdWinSum v k jmin r * x jmin < q ^ r * x jmin :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ fwdWinSum v k jmin r) hle) hst
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hback : ∀ j_max < k, (∀ i < k, x i ≤ x j_max) → ∀ r, 1 ≤ r → 2 ^ backWinSum v k j_max r < q ^ r := by
    intro jmax hjmax hmax r hr
    have hst := back_r_step_minus_strict hc hk hchain hcyc jmax r hr
    rw [Nat.mod_eq_of_lt hjmax] at hst
    have hle : x ((jmax + k * r - r) % k) ≤ x jmax := hmax ((jmax + k * r - r) % k) (Nat.mod_lt _ (by omega))
    have hmul : 2 ^ backWinSum v k jmax r * x jmax < q ^ r * x jmax :=
      lt_of_lt_of_le hst (Nat.mul_le_mul_left (q ^ r) hle)
    exact Nat.lt_of_mul_lt_mul_right hmul
  refine ⟨hfwd, hback, ?_, ?_⟩
  · intro hq3 jmin hjmin hmin
    have h1 := hfwd jmin hjmin hmin 1 le_rfl
    rw [hq3] at h1
    simp only [fwdWinSum, zero_add, add_zero, pow_one, Nat.mod_eq_of_lt hjmin] at h1
    have hv1 := (hchain.2 jmin hjmin).1
    by_contra hne
    have : 2 ^ 2 ≤ 2 ^ v jmin := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro hq3 jmax hjmax hmax
    have h1 := hback jmax hjmax hmax 1 le_rfl
    rw [hq3] at h1
    simp only [backWinSum, zero_add, mul_one, pow_one] at h1
    have hv1 := (hchain.2 ((jmax + k - 1) % k) (Nat.mod_lt _ (by omega))).1
    by_contra hne
    have : 2 ^ 2 ≤ 2 ^ v ((jmax + k - 1) % k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **EXPLICIT SHARP BALLOT FLOORS & CEILINGS (`3x + c`, `3x - c`, `5x + c`, `r = 1..7`)**:
1. On EVERY `3x + c` cycle, at BOTH `j_max` (forward) AND `j_min` (backward):
   `W_1 ≥ 2, W_2 ≥ 4, W_3 ≥ 5, W_4 ≥ 7, W_5 ≥ 8, W_6 ≥ 10, W_7 ≥ 12`!
2. On EVERY `3x - c` cycle, at BOTH `j_min` (forward) AND `j_max` (backward):
   `W_1 = 1, W_2 ≤ 3, W_3 ≤ 4, W_4 ≤ 6, W_5 ≤ 7, W_6 ≤ 9, W_7 ≤ 11`!
3. On EVERY `5x + c` cycle, at BOTH `j_max` (forward) AND `j_min` (backward):
   `W_1 ≥ 3, W_2 ≥ 5, W_3 ≥ 7`! -/
theorem collatz_and_five_x_explicit_ballot_floors :
    (∀ {c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → AffinePlusCycleChain 3 c x v k → x k = x 0 →
      ∀ W : ℕ → ℕ, (∀ r, 1 ≤ r → 3 ^ r < 2 ^ W r) →
        2 ≤ W 1 ∧ 4 ≤ W 2 ∧ 5 ≤ W 3 ∧ 7 ≤ W 4 ∧ 8 ≤ W 5 ∧ 10 ≤ W 6 ∧ 12 ≤ W 7) ∧
    (∀ {c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → AffineMinusCycleChain 3 c x v k → x k = x 0 →
      ∀ W : ℕ → ℕ, (∀ r, 1 ≤ r → 2 ^ W r < 3 ^ r) →
        W 1 ≤ 1 ∧ W 2 ≤ 3 ∧ W 3 ≤ 4 ∧ W 4 ≤ 6 ∧ W 5 ≤ 7 ∧ W 6 ≤ 9 ∧ W 7 ≤ 11) ∧
    (∀ {c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → AffinePlusCycleChain 5 c x v k → x k = x 0 →
      ∀ W : ℕ → ℕ, (∀ r, 1 ≤ r → 5 ^ r < 2 ^ W r) →
        3 ≤ W 1 ∧ 5 ≤ W 2 ∧ 7 ≤ W 3) := by
  have hge_of_pow : ∀ a b : ℕ, 2 ^ a < 2 ^ b → a < b := fun a b h => by
    by_contra hle; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : b ≤ a); omega
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ W hW
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hge_of_pow 1 (W 1) (lt_trans (by decide : 2 ^ 1 < 3 ^ 1) (hW 1 (by decide))); omega
    · have := hge_of_pow 3 (W 2) (lt_trans (by decide : 2 ^ 3 < 3 ^ 2) (hW 2 (by decide))); omega
    · have := hge_of_pow 4 (W 3) (lt_trans (by decide : 2 ^ 4 < 3 ^ 3) (hW 3 (by decide))); omega
    · have := hge_of_pow 6 (W 4) (lt_trans (by decide : 2 ^ 6 < 3 ^ 4) (hW 4 (by decide))); omega
    · have := hge_of_pow 7 (W 5) (lt_trans (by decide : 2 ^ 7 < 3 ^ 5) (hW 5 (by decide))); omega
    · have := hge_of_pow 9 (W 6) (lt_trans (by decide : 2 ^ 9 < 3 ^ 6) (hW 6 (by decide))); omega
    · have := hge_of_pow 11 (W 7) (lt_trans (by decide : 2 ^ 11 < 3 ^ 7) (hW 7 (by decide))); omega
  · intro _ _ _ _ _ _ _ _ W hW
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hge_of_pow (W 1) 2 (lt_trans (hW 1 (by decide)) (by decide : 3 ^ 1 < 2 ^ 2)); omega
    · have := hge_of_pow (W 2) 4 (lt_trans (hW 2 (by decide)) (by decide : 3 ^ 2 < 2 ^ 4)); omega
    · have := hge_of_pow (W 3) 5 (lt_trans (hW 3 (by decide)) (by decide : 3 ^ 3 < 2 ^ 5)); omega
    · have := hge_of_pow (W 4) 7 (lt_trans (hW 4 (by decide)) (by decide : 3 ^ 4 < 2 ^ 7)); omega
    · have := hge_of_pow (W 5) 8 (lt_trans (hW 5 (by decide)) (by decide : 3 ^ 5 < 2 ^ 8)); omega
    · have := hge_of_pow (W 6) 10 (lt_trans (hW 6 (by decide)) (by decide : 3 ^ 6 < 2 ^ 10)); omega
    · have := hge_of_pow (W 7) 12 (lt_trans (hW 7 (by decide)) (by decide : 3 ^ 7 < 2 ^ 12)); omega
  · intro _ _ _ _ _ _ _ _ W hW
    refine ⟨?_, ?_, ?_⟩
    · have := hge_of_pow 2 (W 1) (lt_trans (by decide : 2 ^ 2 < 5 ^ 1) (hW 1 (by decide))); omega
    · have := hge_of_pow 4 (W 2) (lt_trans (by decide : 2 ^ 4 < 5 ^ 2) (hW 2 (by decide))); omega
    · have := hge_of_pow 6 (W 3) (lt_trans (by decide : 2 ^ 6 < 5 ^ 3) (hW 3 (by decide))); omega

end DualPrefixBallotDominance

/-! ## §2. Exact Upward/Downward Arc Product & Sharp Amplitude Bounds (`BOTH q x ± c`) -/

section UpwardDownwardArcBounds

/-- General `r`-step arc product sandwich on `q x + c` cycles. -/
private theorem arc_product_sandwich_plus {q c k m M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0)
    (hm : ∀ i < k, m ≤ x i) (hM : ∀ i < k, x i ≤ M) (j : ℕ) :
    ∀ r, 2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r ≤ (q * m + c) ^ r * x (j % k) ∧
         (q * M + c) ^ r * x (j % k) ≤ 2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r := by
  intro r; induction r with
  | zero => simp [fwdWinSum]
  | succ r ih =>
    have hxr_pos : 0 < x ((j + r) % k) := (hchain.1 ((j + r) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).1
    have hst := stepX_plus_mod hk hchain hcyc (j + r)
    rw [show j + r + 1 = j + (r + 1) by omega] at hst
    have hlow_step : (q * x ((j + r) % k) + c) * m ≤ x ((j + r) % k) * (q * m + c) := by
      have hmr := hm ((j + r) % k) (Nat.mod_lt _ (by omega))
      have h1 : (q * x ((j + r) % k) + c) * m = q * x ((j + r) % k) * m + c * m := by ring
      have h2 : x ((j + r) % k) * (q * m + c) = q * x ((j + r) % k) * m + c * x ((j + r) % k) := by ring
      rw [h1, h2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left c hmr) _
    have hhi_step : x ((j + r) % k) * (q * M + c) ≤ (q * x ((j + r) % k) + c) * M := by
      have hrM := hM ((j + r) % k) (Nat.mod_lt _ (by omega))
      have h1 : x ((j + r) % k) * (q * M + c) = q * x ((j + r) % k) * M + c * x ((j + r) % k) := by ring
      have h2 : (q * x ((j + r) % k) + c) * M = q * x ((j + r) % k) * M + c * M := by ring
      rw [h1, h2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left c hrM) _
    refine ⟨?_, ?_⟩
    · have hmul : x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * m ^ (r + 1)) ≤
          x ((j + r) % k) * ((q * m + c) ^ (r + 1) * x (j % k)) := by
        calc x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * m ^ (r + 1))
            = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r) *
              ((2 ^ v ((j + r) % k) * x ((j + (r + 1)) % k)) * m) := by rw [fwdWinSum, pow_add, pow_succ]; ring
          _ = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r) * ((q * x ((j + r) % k) + c) * m) := by rw [hst]
          _ ≤ ((q * m + c) ^ r * x (j % k)) * (x ((j + r) % k) * (q * m + c)) := Nat.mul_le_mul ih.1 hlow_step
          _ = x ((j + r) % k) * ((q * m + c) ^ (r + 1) * x (j % k)) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul hxr_pos
    · have hmul : x ((j + r) % k) * ((q * M + c) ^ (r + 1) * x (j % k)) ≤
          x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * M ^ (r + 1)) := by
        calc x ((j + r) % k) * ((q * M + c) ^ (r + 1) * x (j % k))
            = ((q * M + c) ^ r * x (j % k)) * (x ((j + r) % k) * (q * M + c)) := by rw [pow_succ]; ring
          _ ≤ (2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r) * ((q * x ((j + r) % k) + c) * M) :=
              Nat.mul_le_mul ih.2 hhi_step
          _ = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r) *
              ((2 ^ v ((j + r) % k) * x ((j + (r + 1)) % k)) * M) := by rw [hst]
          _ = x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * M ^ (r + 1)) := by
              rw [fwdWinSum, pow_add, pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul hxr_pos

/-- General `r`-step arc product sandwich on `q x - c` cycles. -/
private theorem arc_product_sandwich_minus {q c k m M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0)
    (hm : ∀ i < k, m ≤ x i) (hqm : c ≤ q * m)
    (hM : ∀ i < k, x i ≤ M) (hqM : c ≤ q * M) (j : ℕ) :
    ∀ r, (q * m - c) ^ r * x (j % k) ≤ 2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r ∧
         2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r ≤ (q * M - c) ^ r * x (j % k) := by
  intro r; induction r with
  | zero => simp [fwdWinSum]
  | succ r ih =>
    have hxr_pos : 0 < x ((j + r) % k) := (hchain.1 ((j + r) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).1
    obtain ⟨hst, hqx⟩ := stepX_minus_mod hk hchain hcyc (j + r)
    rw [show j + r + 1 = j + (r + 1) by omega] at hst
    have hlow_step : x ((j + r) % k) * (q * m - c) ≤ (q * x ((j + r) % k) - c) * m := by
      have hmr := hm ((j + r) % k) (Nat.mod_lt _ (by omega))
      have h1 : x ((j + r) % k) * (q * m - c) + c * x ((j + r) % k) = q * x ((j + r) % k) * m := by
        rw [Nat.mul_sub_left_distrib]
        have : x ((j + r) % k) * c ≤ x ((j + r) % k) * (q * m) := Nat.mul_le_mul_left _ hqm
        have : x ((j + r) % k) * (q * m) = q * x ((j + r) % k) * m := by ring
        have : c * x ((j + r) % k) = x ((j + r) % k) * c := mul_comm _ _
        omega
      have h2 : (q * x ((j + r) % k) - c) * m + c * m = q * x ((j + r) % k) * m := by
        rw [Nat.mul_sub_right_distrib]
        have : c * m ≤ q * x ((j + r) % k) * m := Nat.mul_le_mul_right m (le_of_lt hqx)
        omega
      have h3 : c * m ≤ c * x ((j + r) % k) := Nat.mul_le_mul_left c hmr
      omega
    have hhi_step : (q * x ((j + r) % k) - c) * M ≤ x ((j + r) % k) * (q * M - c) := by
      have hrM := hM ((j + r) % k) (Nat.mod_lt _ (by omega))
      have h1 : (q * x ((j + r) % k) - c) * M + c * M = q * x ((j + r) % k) * M := by
        rw [Nat.mul_sub_right_distrib]
        have : c * M ≤ q * x ((j + r) % k) * M := Nat.mul_le_mul_right M (le_of_lt hqx)
        omega
      have h2 : x ((j + r) % k) * (q * M - c) + c * x ((j + r) % k) = q * x ((j + r) % k) * M := by
        rw [Nat.mul_sub_left_distrib]
        have : x ((j + r) % k) * c ≤ x ((j + r) % k) * (q * M) := Nat.mul_le_mul_left _ hqM
        have : x ((j + r) % k) * (q * M) = q * x ((j + r) % k) * M := by ring
        have : c * x ((j + r) % k) = x ((j + r) % k) * c := mul_comm _ _
        omega
      have h3 : c * x ((j + r) % k) ≤ c * M := Nat.mul_le_mul_left c hrM
      omega
    refine ⟨?_, ?_⟩
    · have hmul : x ((j + r) % k) * ((q * m - c) ^ (r + 1) * x (j % k)) ≤
          x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * m ^ (r + 1)) := by
        calc x ((j + r) % k) * ((q * m - c) ^ (r + 1) * x (j % k))
            = ((q * m - c) ^ r * x (j % k)) * (x ((j + r) % k) * (q * m - c)) := by rw [pow_succ]; ring
          _ ≤ (2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r) * ((q * x ((j + r) % k) - c) * m) :=
              Nat.mul_le_mul ih.1 hlow_step
          _ = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * m ^ r) *
              ((2 ^ v ((j + r) % k) * x ((j + (r + 1)) % k)) * m) := by rw [hst]
          _ = x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * m ^ (r + 1)) := by
              rw [fwdWinSum, pow_add, pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul hxr_pos
    · have hmul : x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * M ^ (r + 1)) ≤
          x ((j + r) % k) * ((q * M - c) ^ (r + 1) * x (j % k)) := by
        calc x ((j + r) % k) * (2 ^ fwdWinSum v k j (r + 1) * x ((j + (r + 1)) % k) * M ^ (r + 1))
            = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r) *
              ((2 ^ v ((j + r) % k) * x ((j + (r + 1)) % k)) * M) := by rw [fwdWinSum, pow_add, pow_succ]; ring
          _ = (2 ^ fwdWinSum v k j r * x ((j + r) % k) * M ^ r) * ((q * x ((j + r) % k) - c) * M) := by rw [hst]
          _ ≤ ((q * M - c) ^ r * x (j % k)) * (x ((j + r) % k) * (q * M - c)) := Nat.mul_le_mul ih.2 hhi_step
          _ = x ((j + r) % k) * ((q * M - c) ^ (r + 1) * x (j % k)) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul hxr_pos

/-- **UNIVERSAL `q x + c` UPWARD/DOWNWARD ARC PRODUCT & AMPLITUDE BOUNDS (`∀ q, c, k`)**:
On EVERY non-constant `k`-step `q x + c` cycle (`1 ≤ c, 1 ≤ k, x k = x 0`) with global extrema
`j_min, j_max < k` (`x j_min < x j_max`), setting `d_up := (j_max + k - j_min) % k`,
`d_dn := (j_min + k - j_max) % k`, `S_up := fwdWinSum v k j_min d_up`, `S_dn := fwdWinSum v k j_max d_dn`:
1. **`1 ≤ d_up ∧ 1 ≤ d_dn ∧ d_up + d_dn = k ∧ S_up + S_dn = qShiftSum v k`**,
2. **Upward Arc Product Ceiling**: **`2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1) ≤ (q * x j_min + c) ^ d_up`**,
3. **Downward Arc Product Floor**: **`(q * x j_max + c) ^ d_dn ≤ 2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1)`**,
4. **Sharp Downward Amplitude Ceiling**: **`q ^ d_dn * x j_max < 2 ^ S_dn * x j_min`**! -/
theorem universal_affine_plus_upward_downward_arc_bounds {q c k j_min j_max : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0)
    (hjmin : j_min < k) (hjmax : j_max < k)
    (hmin : ∀ i < k, x j_min ≤ x i) (hmax : ∀ i < k, x i ≤ x j_max) (hlt : x j_min < x j_max) :
    let d_up := (j_max + k - j_min) % k
    let d_dn := (j_min + k - j_max) % k
    let S_up := fwdWinSum v k j_min d_up
    let S_dn := fwdWinSum v k j_max d_dn
    1 ≤ d_up ∧ 1 ≤ d_dn ∧ d_up + d_dn = k ∧ S_up + S_dn = qShiftSum v k ∧
    2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1) ≤ (q * x j_min + c) ^ d_up ∧
    (q * x j_max + c) ^ d_dn ≤ 2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1) ∧
    q ^ d_dn * x j_max < 2 ^ S_dn * x j_min := by
  have hne : j_min ≠ j_max := fun h => by subst h; omega
  set d_up := (j_max + k - j_min) % k
  set d_dn := (j_min + k - j_max) % k
  set S_up := fwdWinSum v k j_min d_up
  set S_dn := fwdWinSum v k j_max d_dn
  have hsplit_d : 1 ≤ d_up ∧ 1 ≤ d_dn ∧ d_up + d_dn = k ∧
      (j_min + d_up) % k = j_max ∧ (j_max + d_dn) % k = j_min := by
    by_cases hord : j_min < j_max
    · have h1 : d_up = j_max - j_min := by
        dsimp only [d_up]
        rw [show j_max + k - j_min = (j_max - j_min) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : d_dn = k - (j_max - j_min) := by
        dsimp only [d_dn]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [h1, show j_min + (j_max - j_min) = j_max by omega, Nat.mod_eq_of_lt hjmax]
      · rw [h2, show j_max + (k - (j_max - j_min)) = j_min + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjmin]
    · have h1 : d_up = k - (j_min - j_max) := by
        dsimp only [d_up]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : d_dn = j_min - j_max := by
        dsimp only [d_dn]
        rw [show j_min + k - j_max = (j_min - j_max) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [h1, show j_min + (k - (j_min - j_max)) = j_max + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjmax]
      · rw [h2, show j_max + (j_min - j_max) = j_min by omega, Nat.mod_eq_of_lt hjmin]
  have hS_add : S_up + S_dn = qShiftSum v k := by
    have h := fwdWinSum_add v k j_min d_up d_dn
    rw [hsplit_d.2.2.1, hsplit_d.2.2.2.1, fwdWinSum_full_eq_qShiftSum hjmin] at h
    exact h.symm
  have hup_raw := (arc_product_sandwich_plus hk hchain hcyc hmin hmax j_min d_up).1
  rw [Nat.mod_eq_of_lt hjmin, hsplit_d.2.2.2.1] at hup_raw
  have hup : 2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1) ≤ (q * x j_min + c) ^ d_up := by
    have hpow : (x j_min) ^ d_up = (x j_min) ^ (d_up - 1) * x j_min := by
      conv_lhs => rw [show d_up = (d_up - 1) + 1 by omega, pow_succ]
    rw [hpow] at hup_raw
    exact Nat.le_of_mul_le_mul_right (by linarith : (2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1)) * x j_min ≤
      (q * x j_min + c) ^ d_up * x j_min) (hchain.1 j_min (by omega)).1
  have hdn_raw := (arc_product_sandwich_plus hk hchain hcyc hmin hmax j_max d_dn).2
  rw [Nat.mod_eq_of_lt hjmax, hsplit_d.2.2.2.2] at hdn_raw
  have hdn : (q * x j_max + c) ^ d_dn ≤ 2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1) := by
    have hpow : (x j_max) ^ d_dn = (x j_max) ^ (d_dn - 1) * x j_max := by
      conv_lhs => rw [show d_dn = (d_dn - 1) + 1 by omega, pow_succ]
    rw [hpow] at hdn_raw
    exact Nat.le_of_mul_le_mul_right (by linarith : (q * x j_max + c) ^ d_dn * x j_max ≤
      (2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1)) * x j_max) (hchain.1 j_max (by omega)).1
  have hamp : q ^ d_dn * x j_max < 2 ^ S_dn * x j_min := by
    have h := fwd_r_step_plus_strict hc hk hchain hcyc j_max d_dn hsplit_d.2.1
    rwa [Nat.mod_eq_of_lt hjmax, hsplit_d.2.2.2.2] at h
  exact ⟨hsplit_d.1, hsplit_d.2.1, hsplit_d.2.2.1, hS_add, hup, hdn, hamp⟩

/-- **UNIVERSAL DUAL `q x - c` UPWARD/DOWNWARD ARC PRODUCT & AMPLITUDE BOUNDS (`∀ q, c, k`)**:
Exact dual of `universal_affine_plus_upward_downward_arc_bounds` on EVERY non-constant `q x - c` cycle! -/
theorem universal_affine_minus_upward_downward_arc_bounds {q c k j_min j_max : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0)
    (hjmin : j_min < k) (hjmax : j_max < k)
    (hmin : ∀ i < k, x j_min ≤ x i) (hmax : ∀ i < k, x i ≤ x j_max) (hlt : x j_min < x j_max) :
    let d_up := (j_max + k - j_min) % k
    let d_dn := (j_min + k - j_max) % k
    let S_up := fwdWinSum v k j_min d_up
    let S_dn := fwdWinSum v k j_max d_dn
    1 ≤ d_up ∧ 1 ≤ d_dn ∧ d_up + d_dn = k ∧ S_up + S_dn = qShiftSum v k ∧
    (q * x j_min - c) ^ d_up ≤ 2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1) ∧
    2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1) ≤ (q * x j_max - c) ^ d_dn ∧
    2 ^ S_dn * x j_min < q ^ d_dn * x j_max := by
  have hne : j_min ≠ j_max := fun h => by subst h; omega
  set d_up := (j_max + k - j_min) % k
  set d_dn := (j_min + k - j_max) % k
  set S_up := fwdWinSum v k j_min d_up
  set S_dn := fwdWinSum v k j_max d_dn
  have hsplit_d : 1 ≤ d_up ∧ 1 ≤ d_dn ∧ d_up + d_dn = k ∧
      (j_min + d_up) % k = j_max ∧ (j_max + d_dn) % k = j_min := by
    by_cases hord : j_min < j_max
    · have h1 : d_up = j_max - j_min := by
        dsimp only [d_up]
        rw [show j_max + k - j_min = (j_max - j_min) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : d_dn = k - (j_max - j_min) := by
        dsimp only [d_dn]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [h1, show j_min + (j_max - j_min) = j_max by omega, Nat.mod_eq_of_lt hjmax]
      · rw [h2, show j_max + (k - (j_max - j_min)) = j_min + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjmin]
    · have h1 : d_up = k - (j_min - j_max) := by
        dsimp only [d_up]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : d_dn = j_min - j_max := by
        dsimp only [d_dn]
        rw [show j_min + k - j_max = (j_min - j_max) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [h1, show j_min + (k - (j_min - j_max)) = j_max + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjmax]
      · rw [h2, show j_max + (j_min - j_max) = j_min by omega, Nat.mod_eq_of_lt hjmin]
  have hS_add : S_up + S_dn = qShiftSum v k := by
    have h := fwdWinSum_add v k j_min d_up d_dn
    rw [hsplit_d.2.2.1, hsplit_d.2.2.2.1, fwdWinSum_full_eq_qShiftSum hjmin] at h
    exact h.symm
  have hqm : c ≤ q * x j_min := le_of_lt (hchain.2 j_min hjmin).2.1
  have hqM : c ≤ q * x j_max := le_of_lt (hchain.2 j_max hjmax).2.1
  have hup_raw := (arc_product_sandwich_minus hk hchain hcyc hmin hqm hmax hqM j_min d_up).1
  rw [Nat.mod_eq_of_lt hjmin, hsplit_d.2.2.2.1] at hup_raw
  have hup : (q * x j_min - c) ^ d_up ≤ 2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1) := by
    have hpow : (x j_min) ^ d_up = (x j_min) ^ (d_up - 1) * x j_min := by
      conv_lhs => rw [show d_up = (d_up - 1) + 1 by omega, pow_succ]
    rw [hpow] at hup_raw
    exact Nat.le_of_mul_le_mul_right (by linarith : (q * x j_min - c) ^ d_up * x j_min ≤
      (2 ^ S_up * x j_max * (x j_min) ^ (d_up - 1)) * x j_min) (hchain.1 j_min (by omega)).1
  have hdn_raw := (arc_product_sandwich_minus hk hchain hcyc hmin hqm hmax hqM j_max d_dn).2
  rw [Nat.mod_eq_of_lt hjmax, hsplit_d.2.2.2.2] at hdn_raw
  have hdn : 2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1) ≤ (q * x j_max - c) ^ d_dn := by
    have hpow : (x j_max) ^ d_dn = (x j_max) ^ (d_dn - 1) * x j_max := by
      conv_lhs => rw [show d_dn = (d_dn - 1) + 1 by omega, pow_succ]
    rw [hpow] at hdn_raw
    exact Nat.le_of_mul_le_mul_right (by linarith : (2 ^ S_dn * x j_min * (x j_max) ^ (d_dn - 1)) * x j_max ≤
      (q * x j_max - c) ^ d_dn * x j_max) (hchain.1 j_max (by omega)).1
  have hamp : 2 ^ S_dn * x j_min < q ^ d_dn * x j_max := by
    have h := fwd_r_step_minus_strict hc hk hchain hcyc j_max d_dn hsplit_d.2.1
    rwa [Nat.mod_eq_of_lt hjmax, hsplit_d.2.2.2.2] at h
  exact ⟨hsplit_d.1, hsplit_d.2.1, hsplit_d.2.2.1, hS_add, hup, hdn, hamp⟩

end UpwardDownwardArcBounds

/-! ## §3. Exact `r`-Step Rolling-Window Conservation & Universal Two-Sided Window Existence -/

section RollingWindowLaws

/-- **EXACT `r`-STEP ROLLING-WINDOW SUM CONSERVATION (`∀ k ≥ 1, ∀ r, ∀ v`)**:
**`sumSeq (fun j => fwdWinSum v k j r) k = r * qShiftSum v k`**! -/
theorem exact_rolling_window_sum_conservation {k : ℕ} (hk : 1 ≤ k) (v : ℕ → ℕ) :
    ∀ r, sumSeq (fun j => fwdWinSum v k j r) k = r * qShiftSum v k := by
  have hv_sum : sumSeq v k = qShiftSum v k := by
    have hgen : ∀ n, sumSeq v n = qShiftSum v n := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [sumSeq, qShiftSum, ihn]
    exact hgen k
  intro r; induction r with
  | zero =>
    simp only [fwdWinSum, zero_mul]
    have h0 : ∀ n, sumSeq (fun _ => 0) n = 0 := by intro n; induction n with | zero => rfl | succ n ihn => rw [sumSeq, ihn]
    exact h0 k
  | succ r ih =>
    have hpt : ∀ j < k, fwdWinSum v k j (r + 1) = fwdWinSum v k j r + v ((j + r) % k) := fun _ _ => rfl
    rw [sumSeq_congr_local k hpt, sumSeq_add_local, ih, sumSeq_rot_general hk r, hv_sum, Nat.succ_mul]

/-- **UNIVERSAL `r`-STEP ROLLING-WINDOW PIGEONHOLE SANDWICH (`∀ k ≥ 1, ∀ r, ∀ v`)**:
1. **`∃ j_lo < k, k * fwdWinSum v k j_lo r ≤ r * qShiftSum v k`**,
2. **`∃ j_hi < k, r * qShiftSum v k ≤ k * fwdWinSum v k j_hi r`**! -/
theorem universal_rolling_window_pigeonhole_sandwich {k : ℕ} (hk : 1 ≤ k) (v : ℕ → ℕ) (r : ℕ) :
    (∃ j_lo < k, k * fwdWinSum v k j_lo r ≤ r * qShiftSum v k) ∧
    (∃ j_hi < k, r * qShiftSum v k ≤ k * fwdWinSum v k j_hi r) := by
  have hcons := exact_rolling_window_sum_conservation hk v r
  obtain ⟨⟨jlo, hjlo, hmin⟩, ⟨jhi, hjhi, hmax⟩⟩ := exists_cycle_min_and_max (fun j => fwdWinSum v k j r) k hk
  have hsum_ge : ∀ n ≤ k, n * fwdWinSum v k jlo r ≤ sumSeq (fun j => fwdWinSum v k j r) n := by
    intro n; induction n with
    | zero => intro _; simp [sumSeq]
    | succ n ihn =>
      intro hnk; rw [sumSeq, Nat.succ_mul]
      exact Nat.add_le_add (ihn (by omega)) (hmin n (by omega))
  have hsum_le : ∀ n ≤ k, sumSeq (fun j => fwdWinSum v k j r) n ≤ n * fwdWinSum v k jhi r := by
    intro n; induction n with
    | zero => intro _; simp [sumSeq]
    | succ n ihn =>
      intro hnk; rw [sumSeq, Nat.succ_mul]
      exact Nat.add_le_add (ihn (by omega)) (hmax n (by omega))
  exact ⟨⟨jlo, hjlo, by rw [← hcons]; exact hsum_ge k le_rfl⟩,
         ⟨jhi, hjhi, by rw [← hcons]; exact hsum_le k le_rfl⟩⟩

/-- **UNIVERSAL NONTRIVIAL `3x + 1` ALL-`r` TWO-SIDED WINDOW EXISTENCE (`∀ k ≥ 1, ∀ r ≥ 1`)**:
On EVERY nontrivial `k`-step `3x + 1` cycle (`1 ≤ k`, `∀ j ≤ k, 2 ≤ x j`):
1. For EVERY window width `r ≥ 1`:
   - **`∃ j_lo < k, 2 ^ fwdWinSum v k j_lo r * 3 ^ r < 10 ^ r`** (`W_r / r < log_2(10/3)`!),
   - **`∃ j_hi < k, 3 ^ r < 2 ^ fwdWinSum v k j_hi r`** (`W_r / r > log_2 3`!),
2. Explicit two-sided window brackets for `r = 1..4`:
   - `r = 1`: `(∃ j < k, v j = 1) ∧ (∃ j < k, 2 ≤ v j)`,
   - `r = 2`: `(∃ j < k, fwdWinSum v k j 2 ≤ 3) ∧ (∃ j < k, 4 ≤ fwdWinSum v k j 2)`,
   - `r = 3`: `(∃ j < k, fwdWinSum v k j 3 ≤ 5) ∧ (∃ j < k, 5 ≤ fwdWinSum v k j 3)`,
   - `r = 4`: `(∃ j < k, fwdWinSum v k j 4 ≤ 6) ∧ (∃ j < k, 7 ≤ fwdWinSum v k j 4)`! -/
theorem collatz_universal_all_r_two_sided_window_existence {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) (hge2 : ∀ j ≤ k, 2 ≤ x j) :
    (∀ r, 1 ≤ r →
      (∃ j_lo < k, 2 ^ fwdWinSum v k j_lo r * 3 ^ r < 10 ^ r) ∧
      (∃ j_hi < k, 3 ^ r < 2 ^ fwdWinSum v k j_hi r)) ∧
    ((∃ j < k, v j = 1) ∧ (∃ j < k, 2 ≤ v j)) ∧
    ((∃ j < k, fwdWinSum v k j 2 ≤ 3) ∧ (∃ j < k, 4 ≤ fwdWinSum v k j 2)) ∧
    ((∃ j < k, fwdWinSum v k j 3 ≤ 5) ∧ (∃ j < k, 5 ≤ fwdWinSum v k j 3)) ∧
    ((∃ j < k, fwdWinSum v k j 4 ≤ 6) ∧ (∃ j < k, 7 ≤ fwdWinSum v k j 4)) := by
  have haff : AffinePlusCycleChain 3 1 x v k := hchain
  have hge3 : ∀ j < k, 3 ≤ x j := fun j hj => by have := hge2 j (by omega); have := (hchain.1 j (by omega)).2; omega
  obtain ⟨_, ⟨jmax, hjmax, hmax⟩⟩ := exists_cycle_min_and_max x k hk
  have hex_gt3 : ∃ j < k, 3 < x j := by
    by_cases hx0 : 3 < x 0
    · exact ⟨0, by omega, hx0⟩
    · have hx0eq : x 0 = 3 := by have := hge3 0 (by omega); omega
      have hst0 := (hchain.2 0 (by omega)).2
      rw [hx0eq] at hst0
      have hx1_gt3 : 3 < x 1 := by
        by_contra hle3
        have hx1eq : x 1 = 3 := by have := hge2 1 (by omega); have := (hchain.1 1 (by omega)).2; omega
        rw [hx1eq] at hst0; omega
      by_cases hk1 : k = 1
      · rw [← hk1, hcyc, hx0eq] at hx1_gt3; omega
      · exact ⟨1, by omega, hx1_gt3⟩
  have hS_lt_10 : 2 ^ qShiftSum v k * 3 ^ k < 10 ^ k := by
    have h := (universal_affine_plus_xmin_xmax_exponential_sandwich haff hcyc hge3
      (fun j hj => hmax j hj)).2.2.1 (by decide) (by decide) hex_gt3
    simpa using h
  have hall_r : ∀ r, 1 ≤ r →
      (∃ j_lo < k, 2 ^ fwdWinSum v k j_lo r * 3 ^ r < 10 ^ r) ∧
      (∃ j_hi < k, 3 ^ r < 2 ^ fwdWinSum v k j_hi r) := by
    intro r hr
    refine ⟨?_, ?_⟩
    · obtain ⟨jlo, hjlo, hle⟩ := (universal_rolling_window_pigeonhole_sandwich hk v r).1
      refine ⟨jlo, hjlo, ?_⟩
      have hpow_k : (2 ^ fwdWinSum v k jlo r * 3 ^ r) ^ k < (10 ^ r) ^ k := by
        calc (2 ^ fwdWinSum v k jlo r * 3 ^ r) ^ k
            = 2 ^ (k * fwdWinSum v k jlo r) * (3 ^ k) ^ r := by
                rw [Nat.mul_pow, ← pow_mul 2 (fwdWinSum v k jlo r) k, mul_comm (fwdWinSum v k jlo r) k,
                  ← pow_mul 3 r k, ← pow_mul 3 k r, mul_comm r k]
          _ ≤ 2 ^ (r * qShiftSum v k) * (3 ^ k) ^ r :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
          _ = (2 ^ qShiftSum v k * 3 ^ k) ^ r := by
              rw [Nat.mul_pow, ← pow_mul 2 (qShiftSum v k) r, mul_comm (qShiftSum v k) r]
          _ < (10 ^ k) ^ r := Nat.pow_lt_pow_left hS_lt_10 (by omega)
          _ = (10 ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k r]
      by_contra hnot
      have hge_k := Nat.pow_le_pow_left (by omega : 10 ^ r ≤ 2 ^ fwdWinSum v k jlo r * 3 ^ r) k
      omega
    · exact ⟨jmax, hjmax, (universal_affine_plus_dual_prefix_ballot_dominance (by decide) hk haff hcyc).1
        jmax hjmax hmax r hr⟩
  have hlt_of_pow2 : ∀ a b : ℕ, 2 ^ a < 2 ^ b → a < b := fun a b h => by
    by_contra hle; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : b ≤ a); omega
  refine ⟨hall_r, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨j1, hj1, hlo1⟩, ⟨j2, hj2, hhi1⟩⟩ := hall_r 1 (by decide)
    simp only [fwdWinSum, zero_add, add_zero, pow_one, Nat.mod_eq_of_lt hj1] at hlo1
    simp only [fwdWinSum, zero_add, add_zero, pow_one, Nat.mod_eq_of_lt hj2] at hhi1
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · have hv1 := (hchain.2 j1 hj1).1
      have : 2 ^ v j1 < 2 ^ 2 := by omega
      have := hlt_of_pow2 _ _ this; omega
    · have : 2 ^ 1 < 2 ^ v j2 := by omega
      have := hlt_of_pow2 _ _ this; omega
  · obtain ⟨⟨j1, hj1, hlo2⟩, ⟨j2, hj2, hhi2⟩⟩ := hall_r 2 (by decide)
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · have : 2 ^ fwdWinSum v k j1 2 < 2 ^ 4 := by omega
      have := hlt_of_pow2 _ _ this; omega
    · have : 2 ^ 3 < 2 ^ fwdWinSum v k j2 2 := by omega
      have := hlt_of_pow2 _ _ this; omega
  · obtain ⟨⟨j1, hj1, hlo3⟩, ⟨j2, hj2, hhi3⟩⟩ := hall_r 3 (by decide)
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · have : 2 ^ fwdWinSum v k j1 3 < 2 ^ 6 := by omega
      have := hlt_of_pow2 _ _ this; omega
    · have : 2 ^ 4 < 2 ^ fwdWinSum v k j2 3 := by omega
      have := hlt_of_pow2 _ _ this; omega
  · obtain ⟨⟨j1, hj1, hlo4⟩, ⟨j2, hj2, hhi4⟩⟩ := hall_r 4 (by decide)
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · have : 2 ^ fwdWinSum v k j1 4 < 2 ^ 7 := by omega
      have := hlt_of_pow2 _ _ this; omega
    · have : 2 ^ 6 < 2 ^ fwdWinSum v k j2 4 := by omega
      have := hlt_of_pow2 _ _ this; omega

end RollingWindowLaws

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` & `{17..91}`: Exact Ballot Equalities & Arc Bounds)**:
1. `3x - 1 {5, 7}` (`v = (1, 2)`, `j_min = 0`, `j_max = 1`): `v 0 = 1` (exact!), `W_2 = 3 ≤ 3` (exact!),
   upward arc `(3*5 - 1)^1 ≤ 2^1 * 7`, downward arc `2^2 * 5 ≤ (3*7 - 1)^1` (BOTH LITERAL EXACT EQUALITY `14 = 14` & `20 = 20`!)!
2. `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`v = (1, 1, 1, 2, 1, 1, 4)`, `j_min = 0 (17)`, `j_max = 6 (91)`):
   attains **4/7 EXACT ballot equalities** backward from `91` (`1 = 1, 4 = 4, 7 = 7, 11 = 11`) AND exact downward
   arc `2^4 * 17 = 272 == (3 * 91 - 1)^1 = 272`! -/
theorem falsification_three_x_minus_one_ballot_exact_equality_and_arcs :
    syracuseMinusIter 2 5 = 5 ∧
    (3 * 5 - 1) ^ 1 = 2 ^ 1 * 7 ∧
    2 ^ 2 * 5 = (3 * 7 - 1) ^ 1 ∧
    syracuseMinusIter 7 17 = 17 ∧
    2 ^ 1 < 3 ^ 1 ∧ 2 ^ (1 + 1 + 2) < 3 ^ 3 ∧ 2 ^ (1 + 1 + 2 + 1 + 1 + 1) < 3 ^ 5 ∧
    2 ^ (1 + 1 + 2 + 1 + 1 + 1 + 4) < 3 ^ 7 ∧
    2 ^ 4 * 17 = (3 * 91 - 1) ^ 1 ∧
    (3 * 17 - 1) ^ 6 ≤ 2 ^ 7 * 91 * 17 ^ 5 := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles: Exact Ballot Equalities & Exact Downward Arcs)**:
1. `{1, 3}` (`v = (1, 4)`): exact ballot `W_2 = 5`, exact upward `2^1 * 3 = 6 = (5*1+1)^1`, exact downward `16 = 2^4 * 1`!
2. `{13, 33, 83}` (`v = (1, 1, 5)`): exact ballot `W_3 = 7`, exact downward `(5*83 + 1)^1 = 416 = 2^5 * 13`!
3. `{17, 43, 27}` (`v = (1, 3, 3)`): exact ballot `W_1 = 3` (`j_max = 1`) AND `W_3 = 7`, exact upward `2^1 * 43 = 86 = (5*17+1)^1`! -/
theorem falsification_five_x_plus_one_all_three_ballot_and_arcs :
    syracuseFiveIter 2 1 = 1 ∧
    2 ^ 1 * 3 = (5 * 1 + 1) ^ 1 ∧
    (5 * 3 + 1) ^ 1 = 2 ^ 4 * 1 ∧
    syracuseFiveIter 3 13 = 13 ∧
    (5 * 83 + 1) ^ 1 = 2 ^ 5 * 13 ∧
    2 ^ 2 * 83 * 13 ^ 1 ≤ (5 * 13 + 1) ^ 2 ∧
    syracuseFiveIter 3 17 = 17 ∧
    5 ^ 1 < 2 ^ 3 ∧ 5 ^ 3 < 2 ^ 7 ∧
    2 ^ 1 * 43 = (5 * 17 + 1) ^ 1 ∧
    (5 * 43 + 1) ^ 2 ≤ 2 ^ 6 * 17 * 43 ^ 1 := by
  decide

/-- **Falsification 3 (Trivial `{1}`, `ℤ_{(2)}` `1 / 13`, & Affine `3x + 7 {5, 11}` Window Separation)**:
1. `3x + 1 {1}` (`v = (2)`): breaks `∃ j, v j = 1` and `2 ^ W_1 * 3 < 10` (`12 > 10`)!
2. `ℤ_{(2)}` rational `1`-cycle `1 / 13` (`3x + 13 {1}`, `v = (4)`): breaks `2 ^ W_1 * 3 < 10` (`48 > 10`)!
3. Affine `2`-cycle `3x + 7 {5, 11}` (`v = (1, 3)`): `W_2(0) = W_2(1) = 4`, breaking `∃ j, W_2(j) ≤ 3`
   (`2 ^ 4 * 3 ^ 2 = 144 > 100 = 10 ^ 2`), proving `c = 1` and `x ≥ 2` are BOTH indispensable! -/
theorem falsification_rational_and_trivial_cycles_window_separation :
    (2 ^ 2 * 1 = 3 * 1 + 1 ∧ 10 < 2 ^ 2 * 3) ∧
    (2 ^ 4 * 1 = 3 * 1 + 13 ∧ 10 < 2 ^ 4 * 3) ∧
    (2 ^ 1 * 11 = 3 * 5 + 7 ∧ 2 ^ 3 * 5 = 3 * 11 + 7 ∧ 10 ^ 2 < 2 ^ (1 + 3) * 3 ^ 2) := by
  decide

end TripleFalsificationAndSharpness

end UniversalBallotDominanceArcAndRollingWindowTheory

end
