module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal `2`-Adic Orbit Ultrametric, Same-Cycle & Mutual Self-Repulsion, and Pre-Periodic Basin Lifting (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module develops the complete pure-theory `2`-adic two-orbit ultrametric and pre-periodic
basin-lifting framework for positive `q x ± 1` Syracuse chains and cycles across ALL odd `q ≥ 3`
and ALL lengths `k ≥ 1`, with ZERO Baker/Rhin/PNT/log machinery and ZERO valley sieves:

1. **§1. Universal Two-Orbit `2`-Adic Ultrametric Shift-Prefix & First-Disagreement Identity**:
   - `two_orbit_plus_prefix_lock` & `two_orbit_minus_prefix_lock`: For ANY two positive `q x ± 1`
     chains `(x, v)` and `(y, u)` with `x 0 ≠ y 0`, `a := twoVal |(x 0 : ℤ) - y 0|`, as long as
     `qShiftSum u t < a`, EVERY shift matches `v r = u r` (`r < t`) and
     `|(x t : ℤ) - y t| = 2 ^ (a - qShiftSum u t) * (q ^ t * stripTwos |(x 0 : ℤ) - y 0|)`.
   - `two_orbit_plus_exact_ultrametric` & `two_orbit_minus_exact_ultrametric`: At the FIRST step
     `t` where `v t ≠ u t`, **`twoVal |(x 0 : ℤ) - y 0| = qShiftSum v t + min (v t) (u t)` EXACTLY**!
2. **§2. Universal Same-Cycle & Two-Distinct-Cycles `2`-Adic Self-Repulsion (ZERO Constants!)**:
   - `universal_same_cycle_plus_two_adic_self_repulsion` & `universal_same_cycle_minus_two_adic_self_repulsion`:
     For EVERY `k`-step `q x ± 1` cycle (`x k = x 0`) and EVERY two distinct nodes `x i ≠ x j`:
     - **`twoVal |(x i : ℤ) - x j| < qShiftSum v k`** (strictly `≤ S - 1`, ZERO constant!),
     - Exact first-disagreement ultrametric equality,
     - Universal shift-eliminated pure-`ℕ` bounds:
       - Nontrivial `3x + 1`: **`2 * 3 ^ k * 2 ^ twoVal |(x i : ℤ) - x j| < 10 ^ k`** (`< 1.737 k - 1`)
         and `2 * M ^ k * 2 ^ twoVal |(x i : ℤ) - x j| < (3 * M + 1) ^ k` (`∀ x_r ≥ M`),
       - ALL odd `q ≥ 3` (`q x - 1`): **`2 * 2 ^ twoVal |(x i : ℤ) - x j| < q ^ k`** (`< (log₂ q) k - 1`)!
   - `universal_two_distinct_cycles_plus_two_adic_repulsion` & `minus`: For ANY two positive
     `q x ± 1` cycles `(x, v, k)` and `(y, u, m)` with `x i ≠ y j`:
     `twoVal |(x i : ℤ) - y j| ≤ min (m * S_x) (k * S_y)` (strictly `<` when `m * S_x = k * S_y`).
3. **§3. Universal Pre-Periodic Basin `2`-Adic Repulsion Lifting (`B_3(1)` & `B_q(±r₀ / d)`)**:
   - `collatz_cycle_repulsion_from_one_basin`: EVERY nontrivial `3x + 1` cycle is AUTOMATICALLY
     disjoint from EVERY `y ∈ B_3(1)` (reaching `1` in `L` odd steps with total shift `W`) AND
     satisfies **`4 ^ k * 2 ^ twoVal |(x j : ℤ) - y| < 4 * 2 ^ W * 9 ^ k`** (`< 1.170 k + W + 2`)!
   - Certified headlines for `3` (`W = 5`), `5` (`W = 4`), `7` (`W = 11`), `27` (`L = 41, W = 70`),
     plus universal pre-periodic basin lifting for EVERY positive `ℤ_{(2)}` rational `K₀`-cycle
     (`universal_preperiodic_positive_rational_basin_repulsion`) and EVERY negative `ℤ_{(2)}`
     rational `K₀`-cycle (`universal_preperiodic_negative_rational_basin_repulsion`, e.g.
     `-3 → -1` giving `twoVal (x j + 3) ≤ k + 3` and `-11 → -1` giving `twoVal (x j + 11) ≤ k + 5`!).
4. **§4. Mandatory Triple Falsification & Exact Ultrametric Verification**:
   - Exact ultrametric verification across ALL 5 genuine positive integral cycles (`3x - 1`
     `{5, 7}` + `{17..91}`, `5x + 1` `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), `3x - 1` separation,
     and the genuine positive `ℤ_{(2)}` rational `4`-cycle `(3, 4, 4, 4)` attaining `twoVal = 11 = S - 4`!
-/

@[expose] public section

namespace UniversalTwoAdicUltrametricAndBasinLifting

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Periodic Cycle Extension & Shift-Sum Helpers -/

section PeriodicExtensionHelpers

private theorem qShiftSum_mono_loc (u : ℕ → ℕ) : ∀ {a b : ℕ}, a ≤ b → qShiftSum u a ≤ qShiftSum u b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      simp only [qShiftSum]; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

private theorem qShiftSum_add_loc (u : ℕ → ℕ) (a b : ℕ) :
    qShiftSum u (a + b) = qShiftSum u a + qShiftSum (fun i => u (a + i)) b := by
  induction b with
  | zero => simp [qShiftSum]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [qShiftSum, ih]; omega

private theorem qShiftSum_congr_loc {u w : ℕ → ℕ} :
    ∀ n, (∀ i < n, u i = w i) → qShiftSum u n = qShiftSum w n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [qShiftSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem qShiftSum_rot_eq {v : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    qShiftSum (fun n => v ((j + n) % k)) k = qShiftSum v k := by
  have h1 := qShiftSum_add_loc (fun n => v ((j + n) % k)) (k - j) j
  rw [show k - j + j = k by omega] at h1
  have hA : qShiftSum (fun n => v ((j + n) % k)) (k - j) = qShiftSum (fun n => v (j + n)) (k - j) := by
    apply qShiftSum_congr_loc; intro i hi
    rw [Nat.mod_eq_of_lt (by omega)]
  have hB : qShiftSum (fun i => v ((j + ((k - j) + i)) % k)) j = qShiftSum v j := by
    apply qShiftSum_congr_loc; intro i hi
    have : (j + ((k - j) + i)) % k = i := by
      rw [show j + (k - j + i) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
  have hC := qShiftSum_add_loc v j (k - j)
  rw [show j + (k - j) = k by omega] at hC
  omega

private theorem qShiftSum_periodic_mul {v : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    ∀ m : ℕ, qShiftSum (fun n => v ((j + n) % k)) (m * k) = m * qShiftSum v k := by
  intro m; induction m with
  | zero => simp [qShiftSum]
  | succ m ih =>
    rw [Nat.succ_mul, qShiftSum_add_loc, ih]
    have hblk : qShiftSum (fun i => v ((j + (m * k + i)) % k)) k =
        qShiftSum (fun i => v ((j + i) % k)) k := by
      apply qShiftSum_congr_loc; intro i _
      have : (j + (m * k + i)) % k = (j + i) % k := by
        rw [show j + (m * k + i) = (j + i) + k * m by ring, Nat.add_mul_mod_self_left]
      rw [this]
    rw [hblk, qShiftSum_rot_eq hj]; ring

private theorem posQSyrChain_periodic_extend {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) (L : ℕ) :
    PosQSyrChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) L := by
  refine ⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  set r := (j + i) % k
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
  refine ⟨hv1, ?_⟩
  dsimp only
  have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
    dsimp only [r]
    rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
  by_cases hlast : r + 1 < k
  · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
    rw [hmod]; exact hstep
  · have hreq : r + 1 = k := by omega
    have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
    have hstep' : 2 ^ v r * x k = q * x r + 1 := by rwa [hreq] at hstep
    rw [hmod, ← hcyc]; exact hstep'

private theorem posQSyrMinusChain_periodic_extend {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) (L : ℕ) :
    PosQSyrMinusChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) L := by
  refine ⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  set r := (j + i) % k
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
  refine ⟨hv1, ?_⟩
  dsimp only
  have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
    dsimp only [r]
    rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
  by_cases hlast : r + 1 < k
  · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
    rw [hmod]; exact hstep
  · have hreq : r + 1 = k := by omega
    have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
    have hstep' : 2 ^ v r * x k = q * x r - 1 := by rwa [hreq] at hstep
    rw [hmod, ← hcyc]; exact hstep'

private theorem posQSyrChain_shift_product_bound {q M k : ℕ} {x v : ℕ → ℕ}
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hgeM : ∀ i ≤ k, M ≤ x i) :
    M ^ k * 2 ^ qShiftSum v k ≤ (q * M + 1) ^ k := by
  have hall : ∀ t ≤ k, M ^ t * 2 ^ qShiftSum v t * x t ≤ (q * M + 1) ^ t * x 0 := by
    intro t; induction t with
    | zero => intro _; simp [qShiftSum]
    | succ t ih =>
      intro htk
      have hprev := ih (by omega)
      have hxt_ge : M ≤ x t := hgeM t (by omega)
      have hstep := (hchain.2 t (by omega)).2
      have hstep_le : M * (2 ^ v t * x (t + 1)) ≤ (q * M + 1) * x t := by
        rw [hstep, Nat.mul_add, mul_one, Nat.add_mul, one_mul]
        have : M * (q * x t) = q * M * x t := by ring
        omega
      simp only [qShiftSum]
      calc M ^ (t + 1) * 2 ^ (qShiftSum v t + v t) * x (t + 1)
          = (M ^ t * 2 ^ qShiftSum v t) * (M * (2 ^ v t * x (t + 1))) := by rw [pow_succ', pow_add]; ring
        _ ≤ (M ^ t * 2 ^ qShiftSum v t) * ((q * M + 1) * x t) := Nat.mul_le_mul_left _ hstep_le
        _ = (q * M + 1) * (M ^ t * 2 ^ qShiftSum v t * x t) := by ring
        _ ≤ (q * M + 1) * ((q * M + 1) ^ t * x 0) := Nat.mul_le_mul_left _ hprev
        _ = (q * M + 1) ^ (t + 1) * x 0 := by rw [pow_succ']; ring
  have hk_bd := hall k le_rfl
  rw [hcyc] at hk_bd
  have hx0_pos : 0 < x 0 := (hchain.1 0 (Nat.zero_le k)).1
  exact Nat.le_of_mul_le_mul_right hk_bd hx0_pos

private theorem posQSyrMinusChain_shift_product_bound {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    2 ^ qShiftSum v k < q ^ k := by
  have hall : ∀ t ≤ k, 1 ≤ t → 2 ^ qShiftSum v t * x t < q ^ t * x 0 := by
    intro t; induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro htk _
      have hstep := (hchain.2 t (by omega)).2
      have h1 : 2 ^ v t * x (t + 1) < q * x t := by
        have hqx : 1 ≤ q * x t := Nat.mul_pos (by omega) (hchain.1 t (by omega)).1
        omega
      cases t with
      | zero => simpa [qShiftSum] using h1
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        simp only [qShiftSum]
        calc 2 ^ (qShiftSum v (t' + 1) + v (t' + 1)) * x (t' + 1 + 1)
            = 2 ^ qShiftSum v (t' + 1) * (2 ^ v (t' + 1) * x (t' + 1 + 1)) := by rw [pow_add, mul_assoc]
          _ < 2 ^ qShiftSum v (t' + 1) * (q * x (t' + 1)) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          _ = q * (2 ^ qShiftSum v (t' + 1) * x (t' + 1)) := by ring
          _ < q * (q ^ (t' + 1) * x 0) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = q ^ (t' + 1 + 1) * x 0 := by rw [pow_succ']; ring
  have hk_bd := hall k le_rfl hk
  rw [hcyc] at hk_bd
  exact Nat.lt_of_mul_lt_mul_right hk_bd

end PeriodicExtensionHelpers

/-! ## §1. Universal Two-Orbit `2`-Adic Ultrametric Shift-Prefix & First-Disagreement Theory -/

section TwoOrbitUltrametricTheory

/-- Shared 1-step `2`-adic lock lemma for two odd numbers satisfying
`2 ^ v * x' - 2 ^ u * y' = q * (x - y)` (holds identically for BOTH `q x + 1` AND `q x - 1`!). -/
private theorem two_orbit_one_step_lock {q v u A B x' y' : ℕ}
    (hqodd : q % 2 = 1) (hBodd : B % 2 = 1) (hx'odd : x' % 2 = 1) (hy'odd : y' % 2 = 1)
    (huA : u < A)
    (hstep : ((2 : ℤ) ^ v * (x' : ℤ) - (2 : ℤ) ^ u * (y' : ℤ)).natAbs = 2 ^ A * (q * B)) :
    v = u ∧ ((x' : ℤ) - (y' : ℤ)).natAbs = 2 ^ (A - u) * (q * B) := by
  have hBpos : 0 < B := by omega
  have hqpos : 0 < q := by omega
  have hqBodd : (q * B) % 2 = 1 := by rw [Nat.mul_mod, hqodd, hBodd]
  have hv_eq : v = u := by
    by_contra hne
    by_cases hlt : v < u
    · have hexp1 : 2 ^ u = 2 ^ v * 2 ^ (u - v) := by rw [← pow_add]; congr 1; omega
      have hexp2 : 2 ^ A = 2 ^ v * 2 ^ (A - v) := by rw [← pow_add]; congr 1; omega
      have hdiv : 2 ^ v * (((x' : ℤ) - (2 : ℤ) ^ (u - v) * (y' : ℤ)).natAbs) =
          2 ^ v * (2 ^ (A - v) * (q * B)) := by
        have h1 : (2 : ℤ) ^ v * (x' : ℤ) - (2 : ℤ) ^ u * (y' : ℤ) =
            (2 : ℤ) ^ v * ((x' : ℤ) - (2 : ℤ) ^ (u - v) * (y' : ℤ)) := by
          have : (2 : ℤ) ^ u = (2 : ℤ) ^ v * (2 : ℤ) ^ (u - v) := by exact_mod_cast hexp1
          rw [this]; ring
        rw [h1, Int.natAbs_mul, Int.natAbs_pow] at hstep
        simpa [hexp2, mul_assoc] using hstep
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hdiv
      have hlhs_odd : ((x' : ℤ) - (2 : ℤ) ^ (u - v) * (y' : ℤ)).natAbs % 2 = 1 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u - v by omega)
        have h2 : ((2 : ℤ) ^ (u - v)) % 2 = 0 := by
          rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
        have hx'z : (x' : ℤ) % 2 = 1 := by exact_mod_cast hx'odd
        have hsub : ((x' : ℤ) - (2 : ℤ) ^ (u - v) * (y' : ℤ)) % 2 = 1 := by
          have : ((2 : ℤ) ^ (u - v) * (y' : ℤ)) % 2 = 0 := by rw [Int.mul_emod, h2]; simp
          omega
        omega
      have hrhs_ev : (2 ^ (A - v) * (q * B)) % 2 = 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - v by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      omega
    · have hgt : u < v := by omega
      have hexp1 : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add]; congr 1; omega
      have hexp2 : 2 ^ A = 2 ^ u * 2 ^ (A - u) := by rw [← pow_add]; congr 1; omega
      have hdiv : 2 ^ u * (((2 : ℤ) ^ (v - u) * (x' : ℤ) - (y' : ℤ)).natAbs) =
          2 ^ u * (2 ^ (A - u) * (q * B)) := by
        have h1 : (2 : ℤ) ^ v * (x' : ℤ) - (2 : ℤ) ^ u * (y' : ℤ) =
            (2 : ℤ) ^ u * ((2 : ℤ) ^ (v - u) * (x' : ℤ) - (y' : ℤ)) := by
          have : (2 : ℤ) ^ v = (2 : ℤ) ^ u * (2 : ℤ) ^ (v - u) := by exact_mod_cast hexp1
          rw [this]; ring
        rw [h1, Int.natAbs_mul, Int.natAbs_pow] at hstep
        simpa [hexp2, mul_assoc] using hstep
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hdiv
      have hlhs_odd : ((2 : ℤ) ^ (v - u) * (x' : ℤ) - (y' : ℤ)).natAbs % 2 = 1 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ v - u by omega)
        have h2 : ((2 : ℤ) ^ (v - u)) % 2 = 0 := by
          rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
        have hy'z : (y' : ℤ) % 2 = 1 := by exact_mod_cast hy'odd
        have hsub : ((2 : ℤ) ^ (v - u) * (x' : ℤ) - (y' : ℤ)) % 2 = 1 := by
          have : ((2 : ℤ) ^ (v - u) * (x' : ℤ)) % 2 = 0 := by rw [Int.mul_emod, h2]; simp
          omega
        omega
      have hrhs_ev : (2 ^ (A - u) * (q * B)) % 2 = 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - u by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      omega
  refine ⟨hv_eq, ?_⟩
  subst hv_eq
  have hexp : 2 ^ A = 2 ^ v * 2 ^ (A - v) := by rw [← pow_add]; congr 1; omega
  have h1 : (2 : ℤ) ^ v * (x' : ℤ) - (2 : ℤ) ^ v * (y' : ℤ) = (2 : ℤ) ^ v * ((x' : ℤ) - (y' : ℤ)) := by ring
  rw [h1, Int.natAbs_mul, Int.natAbs_pow] at hstep
  have hdiv : 2 ^ v * ((x' : ℤ) - (y' : ℤ)).natAbs = 2 ^ v * (2 ^ (A - v) * (q * B)) := by
    simpa [hexp, mul_assoc] using hstep
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hdiv

/-- **UNIVERSAL TWO-ORBIT `q x + 1` `2`-ADIC PREFIX-LOCK THEOREM (`∀ q ≥ 3` Odd, `∀ L : ℕ`)**:
For ANY two positive `q x + 1` chains `(x, v)` and `(y, u)` of length `L` with `x 0 ≠ y 0`,
`diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs`, `a := twoVal diff`, `B₀ := stripTwos diff`:
for EVERY `t ≤ L` with **`qShiftSum u t < a`**:
1. ALL `t` shifts match identically: `∀ r < t, v r = u r`,
2. `((x t : ℤ) - (y t : ℤ)).natAbs = 2 ^ (a - qShiftSum u t) * (q ^ t * B₀)`,
3. `twoVal ((x t : ℤ) - (y t : ℤ)).natAbs = a - qShiftSum u t` AND `x t ≠ y t`! -/
theorem two_orbit_plus_prefix_lock {q L : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hx : PosQSyrChain q x v L) (hy : PosQSyrChain q y u L) (hne : x 0 ≠ y 0) :
    let diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs
    let a := twoVal diff
    let B₀ := stripTwos diff
    ∀ t ≤ L, qShiftSum u t < a →
      (∀ r < t, v r = u r) ∧
      ((x t : ℤ) - (y t : ℤ)).natAbs = 2 ^ (a - qShiftSum u t) * (q ^ t * B₀) ∧
      twoVal ((x t : ℤ) - (y t : ℤ)).natAbs = a - qShiftSum u t ∧
      x t ≠ y t := by
  set diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs
  set a := twoVal diff
  set B₀ := stripTwos diff
  have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
  obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hdiff_pos
  change 2 ^ a * B₀ = diff at hpm
  have hBpos : 0 < B₀ := by omega
  have hqpos : 0 < q := by omega
  dsimp only
  intro t; induction t with
  | zero =>
    intro _ _
    refine ⟨fun r hr => by omega, ?_, ?_, hne⟩
    · simpa [qShiftSum] using hpm.symm
    · simp [qShiftSum, diff]
  | succ t ih =>
    intro htL hUt1
    have hUt : qShiftSum u t < a := by
      have := qShiftSum_mono_loc u (show t ≤ t + 1 by omega); omega
    obtain ⟨hmatch, hdiff_t, _, _⟩ := ih (by omega) hUt
    have hstep_x := (hx.2 t (by omega)).2
    have hstep_y := (hy.2 t (by omega)).2
    have hz_step : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ) =
        (q : ℤ) * ((x t : ℤ) - (y t : ℤ)) := by
      have hxz : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) = (q : ℤ) * (x t : ℤ) + 1 := by exact_mod_cast hstep_x
      have hyz : (2 : ℤ) ^ u t * (y (t + 1) : ℤ) = (q : ℤ) * (y t : ℤ) + 1 := by exact_mod_cast hstep_y
      linarith
    have habs_step : ((2 : ℤ) ^ v t * (x (t + 1) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ)).natAbs =
        2 ^ (a - qShiftSum u t) * (q * (q ^ t * B₀)) := by
      rw [hz_step, Int.natAbs_mul, Int.natAbs_natCast, hdiff_t]; ring
    have hqtB_odd : (q ^ t * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have hu_lt : u t < a - qShiftSum u t := by simp only [qShiftSum] at hUt1; omega
    obtain ⟨hvt_eq, hdiff_t1⟩ := two_orbit_one_step_lock hqodd hqtB_odd
      (hx.1 (t + 1) htL).2 (hy.1 (t + 1) htL).2 hu_lt habs_step
    have hsub : a - qShiftSum u t - u t = a - qShiftSum u (t + 1) := by simp only [qShiftSum]; omega
    have hqpow : q * (q ^ t * B₀) = q ^ (t + 1) * B₀ := by rw [pow_succ']; ring
    rw [hsub, hqpow] at hdiff_t1
    have hodd_rhs : (q ^ (t + 1) * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have htv_eq : twoVal ((x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = a - qShiftSum u (t + 1) := by
      have h1 := twoVal_unique hodd_rhs hdiff_t1.symm
      exact h1.1
    have hne_t1 : x (t + 1) ≠ y (t + 1) := by
      intro heq
      have h0 : ((x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = 0 := by rw [heq]; simp
      rw [h0] at hdiff_t1
      have hpos : 0 < 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos hqpos) hBpos)
      omega
    refine ⟨fun r hr => ?_, hdiff_t1, htv_eq, hne_t1⟩
    by_cases hrt : r < t
    · exact hmatch r hrt
    · have : r = t := by omega
      subst this; exact hvt_eq

/-- **UNIVERSAL TWO-ORBIT `q x - 1` `2`-ADIC PREFIX-LOCK THEOREM (`∀ q ≥ 3` Odd, `∀ L : ℕ`)**:
Exact `q x - 1` twin of `two_orbit_plus_prefix_lock`! -/
theorem two_orbit_minus_prefix_lock {q L : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hx : PosQSyrMinusChain q x v L) (hy : PosQSyrMinusChain q y u L) (hne : x 0 ≠ y 0) :
    let diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs
    let a := twoVal diff
    let B₀ := stripTwos diff
    ∀ t ≤ L, qShiftSum u t < a →
      (∀ r < t, v r = u r) ∧
      ((x t : ℤ) - (y t : ℤ)).natAbs = 2 ^ (a - qShiftSum u t) * (q ^ t * B₀) ∧
      twoVal ((x t : ℤ) - (y t : ℤ)).natAbs = a - qShiftSum u t ∧
      x t ≠ y t := by
  set diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs
  set a := twoVal diff
  set B₀ := stripTwos diff
  have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
  obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hdiff_pos
  change 2 ^ a * B₀ = diff at hpm
  have hBpos : 0 < B₀ := by omega
  have hqpos : 0 < q := by omega
  dsimp only
  intro t; induction t with
  | zero =>
    intro _ _
    refine ⟨fun r hr => by omega, ?_, ?_, hne⟩
    · simpa [qShiftSum] using hpm.symm
    · simp [qShiftSum, diff]
  | succ t ih =>
    intro htL hUt1
    have hUt : qShiftSum u t < a := by
      have := qShiftSum_mono_loc u (show t ≤ t + 1 by omega); omega
    obtain ⟨hmatch, hdiff_t, _, _⟩ := ih (by omega) hUt
    have hstep_x := (hx.2 t (by omega)).2
    have hstep_y := (hy.2 t (by omega)).2
    have hqx1 : 1 ≤ q * x t := Nat.mul_pos hqpos (hx.1 t (by omega)).1
    have hqy1 : 1 ≤ q * y t := Nat.mul_pos hqpos (hy.1 t (by omega)).1
    have hz_step : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ) =
        (q : ℤ) * ((x t : ℤ) - (y t : ℤ)) := by
      have hxz : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) = (q : ℤ) * (x t : ℤ) - 1 := by
        have := congrArg (Nat.cast (R := ℤ)) hstep_x
        rw [Nat.cast_sub hqx1] at this; push_cast at this ⊢; exact this
      have hyz : (2 : ℤ) ^ u t * (y (t + 1) : ℤ) = (q : ℤ) * (y t : ℤ) - 1 := by
        have := congrArg (Nat.cast (R := ℤ)) hstep_y
        rw [Nat.cast_sub hqy1] at this; push_cast at this ⊢; exact this
      linarith
    have habs_step : ((2 : ℤ) ^ v t * (x (t + 1) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ)).natAbs =
        2 ^ (a - qShiftSum u t) * (q * (q ^ t * B₀)) := by
      rw [hz_step, Int.natAbs_mul, Int.natAbs_natCast, hdiff_t]; ring
    have hqtB_odd : (q ^ t * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have hu_lt : u t < a - qShiftSum u t := by simp only [qShiftSum] at hUt1; omega
    obtain ⟨hvt_eq, hdiff_t1⟩ := two_orbit_one_step_lock hqodd hqtB_odd
      (hx.1 (t + 1) htL).2 (hy.1 (t + 1) htL).2 hu_lt habs_step
    have hsub : a - qShiftSum u t - u t = a - qShiftSum u (t + 1) := by simp only [qShiftSum]; omega
    have hqpow : q * (q ^ t * B₀) = q ^ (t + 1) * B₀ := by rw [pow_succ']; ring
    rw [hsub, hqpow] at hdiff_t1
    have hodd_rhs : (q ^ (t + 1) * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have htv_eq : twoVal ((x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = a - qShiftSum u (t + 1) := by
      have h1 := twoVal_unique hodd_rhs hdiff_t1.symm
      exact h1.1
    have hne_t1 : x (t + 1) ≠ y (t + 1) := by
      intro heq
      have h0 : ((x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = 0 := by rw [heq]; simp
      rw [h0] at hdiff_t1
      have hpos : 0 < 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos hqpos) hBpos)
      omega
    refine ⟨fun r hr => ?_, hdiff_t1, htv_eq, hne_t1⟩
    by_cases hrt : r < t
    · exact hmatch r hrt
    · have : r = t := by omega
      subst this; exact hvt_eq

/-- Shared exact first-disagreement helper: if two chains agree on `0..t-1` and disagree at `t`,
their initial `2`-adic distance equals `qShiftSum v t + min (v t) (u t)`! -/
private theorem exact_first_disagreement_core {q L t : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (ht : t < L)
    (hx_odd : ∀ i ≤ L, x i % 2 = 1) (hy_odd : ∀ i ≤ L, y i % 2 = 1)
    (hstep_z : ∀ r < L, (2 : ℤ) ^ v r * (x (r + 1) : ℤ) - (2 : ℤ) ^ u r * (y (r + 1) : ℤ) =
      (q : ℤ) * ((x r : ℤ) - (y r : ℤ)))
    (hmatch : ∀ r < t, v r = u r) (hdis : v t ≠ u t)
    (hlock_xy : ∀ s ≤ L, qShiftSum u s < twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs →
      (∀ r < s, v r = u r) ∧
      ((x s : ℤ) - (y s : ℤ)).natAbs = 2 ^ (twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs - qShiftSum u s) *
        (q ^ s * stripTwos ((x 0 : ℤ) - (y 0 : ℤ)).natAbs))
    (hlock_yx : ∀ s ≤ L, qShiftSum v s < twoVal ((y 0 : ℤ) - (x 0 : ℤ)).natAbs →
      (∀ r < s, u r = v r)) :
    twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs = qShiftSum v t + min (v t) (u t) := by
  set diff := ((x 0 : ℤ) - (y 0 : ℤ)).natAbs
  set a := twoVal diff
  set B₀ := stripTwos diff
  have hsymm : ((y 0 : ℤ) - (x 0 : ℤ)).natAbs = diff := by
    dsimp only [diff]; rw [← Int.natAbs_neg]; congr 1; ring
  have hVt_eq : qShiftSum v t = qShiftSum u t := qShiftSum_congr_loc t hmatch
  have ha_le : a ≤ qShiftSum v t + min (v t) (u t) := by
    by_contra hgt; push Not at hgt
    by_cases huv : u t < v t
    · have h1 : qShiftSum u (t + 1) < a := by simp only [qShiftSum]; rw [← hVt_eq]; omega
      have hm := (hlock_xy (t + 1) (by omega) h1).1 t (by omega)
      exact hdis hm
    · have h1 : qShiftSum v (t + 1) < twoVal ((y 0 : ℤ) - (x 0 : ℤ)).natAbs := by
        rw [hsymm]; simp only [qShiftSum]; omega
      have hm := hlock_yx (t + 1) (by omega) h1 t (by omega)
      exact hdis hm.symm
  -- Also prove `x 0 ≠ y 0` (if equal, all shifts would match by `hstep_z`, contradicting `hdis`!):
  have hne0 : x 0 ≠ y 0 := by
    intro heq
    have hall_eq : ∀ s ≤ t, x s = y s := by
      intro s; induction s with
      | zero => intro _; exact heq
      | succ s ih =>
        intro hst
        have hprev := ih (by omega)
        have hstz := hstep_z s (by omega)
        rw [hprev, sub_self, mul_zero, hmatch s (by omega)] at hstz
        have hfac : (2 : ℤ) ^ u s * ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)) = 0 := by linarith
        have h2nz : ((2 : ℤ) ^ u s) ≠ 0 := pow_ne_zero _ (by decide)
        have h0 : (x (s + 1) : ℤ) - (y (s + 1) : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left h2nz
        omega
    have hxt := hall_eq t le_rfl
    have hstz := hstep_z t ht
    rw [hxt, sub_self, mul_zero] at hstz
    have heq_pow : 2 ^ v t * x (t + 1) = 2 ^ u t * y (t + 1) := by
      have : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) = (2 : ℤ) ^ u t * (y (t + 1) : ℤ) := by linarith
      exact_mod_cast this
    have h1 := twoVal_unique (hx_odd (t + 1) (by omega)) heq_pow
    have h2 := twoVal_unique (hy_odd (t + 1) (by omega)) (rfl : 2 ^ u t * y (t + 1) = 2 ^ u t * y (t + 1))
    exact hdis (h1.1.symm.trans h2.1)
  have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
  have hBodd : B₀ % 2 = 1 := (twoVal_mul_stripTwos hdiff_pos).2
  have ha_ge : qShiftSum v t + min (v t) (u t) ≤ a := by
    by_contra hlt; push Not at hlt
    by_cases hleV : a ≤ qShiftSum v t
    · -- Find the unique step `s < t` where `qShiftSum u s < a ≤ qShiftSum u (s + 1)`!
      have hex : ∃ s < t, qShiftSum u s < a ∧ a ≤ qShiftSum u (s + 1) := by
        have hpos_a : 0 < a := by
          have hpm := (twoVal_mul_stripTwos hdiff_pos).1
          change 2 ^ a * B₀ = diff at hpm
          have hev : diff % 2 = 0 := by
            have hx0 : (x 0 : ℤ) % 2 = 1 := by exact_mod_cast hx_odd 0 (Nat.zero_le L)
            have hy0 : (y 0 : ℤ) % 2 = 1 := by exact_mod_cast hy_odd 0 (Nat.zero_le L)
            dsimp only [diff]; omega
          by_contra h0; have : a = 0 := by omega
          rw [this, pow_zero, one_mul] at hpm; omega
        have hgen : ∀ n ≤ t, a ≤ qShiftSum u n → ∃ s < n, qShiftSum u s < a ∧ a ≤ qShiftSum u (s + 1) := by
          intro n; induction n with
          | zero => intro _ h; simp [qShiftSum] at h; omega
          | succ n ih =>
            intro hnt han
            by_cases hprev : a ≤ qShiftSum u n
            · obtain ⟨s, hsn, hs1, hs2⟩ := ih (by omega) hprev
              exact ⟨s, by omega, hs1, hs2⟩
            · exact ⟨n, by omega, by omega, han⟩
        exact hgen t le_rfl (by rw [← hVt_eq]; exact hleV)
      obtain ⟨s, hst, hUs_lt, ha_le_Us1⟩ := hex
      have hdiff_s := (hlock_xy s (by omega) hUs_lt).2
      have hstz := hstep_z s (by omega)
      rw [hmatch s hst] at hstz
      have habs : 2 ^ u s * ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)).natAbs =
          2 ^ (a - qShiftSum u s) * (q ^ (s + 1) * B₀) := by
        have h1 : (2 : ℤ) ^ u s * (x (s + 1) : ℤ) - (2 : ℤ) ^ u s * (y (s + 1) : ℤ) =
            (2 : ℤ) ^ u s * ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)) := by ring
        have h2 := congrArg Int.natAbs hstz
        rw [h1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, hdiff_s] at h2
        simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using h2
      have hodd_rhs : (q ^ (s + 1) * B₀) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
      have ha_sub_le : a - qShiftSum u s ≤ u s := by simp only [qShiftSum] at ha_le_Us1; omega
      have hpow_split : 2 ^ u s = 2 ^ (a - qShiftSum u s) * 2 ^ (u s - (a - qShiftSum u s)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split, mul_assoc] at habs
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) habs
      by_cases heq_sub : a - qShiftSum u s = u s
      · rw [heq_sub, Nat.sub_self, pow_zero, one_mul] at hcancel
        have hev_lhs : ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)).natAbs % 2 = 0 := by
          have hx1 : (x (s + 1) : ℤ) % 2 = 1 := by exact_mod_cast hx_odd (s + 1) (by omega)
          have hy1 : (y (s + 1) : ℤ) % 2 = 1 := by exact_mod_cast hy_odd (s + 1) (by omega)
          omega
        omega
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u s - (a - qShiftSum u s) by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hcancel
        omega
    · -- `qShiftSum u t < a < qShiftSum u t + min (v t) (u t)`!
      have hUt_lt : qShiftSum u t < a := by rw [← hVt_eq]; omega
      have hdiff_t := (hlock_xy t (by omega) hUt_lt).2
      have hstz := hstep_z t ht
      set m := min (v t) (u t)
      have hsub_lt : a - qShiftSum u t < m := by dsimp only [m]; omega
      have hdiv_lhs : (2 : ℤ) ^ m ∣ ((2 : ℤ) ^ v t * (x (t + 1) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ)) := by
        have h1 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ v t := pow_dvd_pow 2 (Nat.min_le_left _ _)
        have h2 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ u t := pow_dvd_pow 2 (Nat.min_le_right _ _)
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      have hdiv_nat : 2 ^ m ∣ 2 ^ (a - qShiftSum u t) * (q ^ (t + 1) * B₀) := by
        obtain ⟨c, hc⟩ := hdiv_lhs
        have h2 := congrArg Int.natAbs hstz
        rw [hc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, hdiff_t] at h2
        refine ⟨c.natAbs, ?_⟩
        simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using h2.symm
      obtain ⟨c, hc⟩ := hdiv_nat
      have hpow_split : 2 ^ m = 2 ^ (a - qShiftSum u t) * 2 ^ (m - (a - qShiftSum u t)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split, mul_assoc] at hc
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hc
      have hodd_lhs : (q ^ (t + 1) * B₀) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - (a - qShiftSum u t) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ' 2 e, mul_assoc] at hcancel
      omega
  omega

/-- **EXACT FIRST-DISAGREEMENT `2`-ADIC ULTRAMETRIC IDENTITY (`q x + 1`, `∀ q ≥ 3` Odd, `∀ L : ℕ`)**:
For ANY two positive `q x + 1` chains `(x, v)` and `(y, u)` of length `L`, if `t < L` is the
FIRST index where `v t ≠ u t`, then:
**`twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs = qShiftSum v t + min (v t) (u t)` EXACTLY!** -/
theorem two_orbit_plus_exact_ultrametric {q L t : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hx : PosQSyrChain q x v L) (hy : PosQSyrChain q y u L)
    (ht : t < L) (hmatch : ∀ r < t, v r = u r) (hdis : v t ≠ u t) :
    twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs = qShiftSum v t + min (v t) (u t) := by
  have hstep_z : ∀ r < L, (2 : ℤ) ^ v r * (x (r + 1) : ℤ) - (2 : ℤ) ^ u r * (y (r + 1) : ℤ) =
      (q : ℤ) * ((x r : ℤ) - (y r : ℤ)) := by
    intro r hr
    have hxz : (2 : ℤ) ^ v r * (x (r + 1) : ℤ) = (q : ℤ) * (x r : ℤ) + 1 := by exact_mod_cast (hx.2 r hr).2
    have hyz : (2 : ℤ) ^ u r * (y (r + 1) : ℤ) = (q : ℤ) * (y r : ℤ) + 1 := by exact_mod_cast (hy.2 r hr).2
    linarith
  have hne0 : x 0 ≠ y 0 := by
    intro heq
    have hall : ∀ s ≤ t, x s = y s := by
      intro s; induction s with
      | zero => intro _; exact heq
      | succ s ih =>
        intro hst
        have hstz := hstep_z s (by omega)
        rw [ih (by omega), sub_self, mul_zero, hmatch s (by omega)] at hstz
        have hfac : (2 : ℤ) ^ u s * ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)) = 0 := by linarith
        have h0 : (x (s + 1) : ℤ) - (y (s + 1) : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (by decide))
        omega
    have hstz := hstep_z t ht
    rw [hall t le_rfl, sub_self, mul_zero] at hstz
    have heq_pow : 2 ^ v t * x (t + 1) = 2 ^ u t * y (t + 1) := by
      have : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) = (2 : ℤ) ^ u t * (y (t + 1) : ℤ) := by linarith
      exact_mod_cast this
    have h1 := twoVal_unique (hx.1 (t + 1) (by omega)).2 heq_pow
    have h2 := twoVal_unique (hy.1 (t + 1) (by omega)).2 (rfl : 2 ^ u t * y (t + 1) = 2 ^ u t * y (t + 1))
    exact hdis (h1.1.symm.trans h2.1)
  exact exact_first_disagreement_core hqodd ht (fun i hi => (hx.1 i hi).2) (fun i hi => (hy.1 i hi).2)
    hstep_z hmatch hdis
    (fun s hs hUs => ⟨(two_orbit_plus_prefix_lock hqodd hx hy hne0 s hs hUs).1,
                      (two_orbit_plus_prefix_lock hqodd hx hy hne0 s hs hUs).2.1⟩)
    (fun s hs hVs => (two_orbit_plus_prefix_lock hqodd hy hx hne0.symm s hs hVs).1)

/-- **EXACT FIRST-DISAGREEMENT `2`-ADIC ULTRAMETRIC IDENTITY (`q x - 1`, `∀ q ≥ 3` Odd, `∀ L : ℕ`)**:
Exact `q x - 1` twin of `two_orbit_plus_exact_ultrametric`! -/
theorem two_orbit_minus_exact_ultrametric {q L t : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hx : PosQSyrMinusChain q x v L) (hy : PosQSyrMinusChain q y u L)
    (ht : t < L) (hmatch : ∀ r < t, v r = u r) (hdis : v t ≠ u t) :
    twoVal ((x 0 : ℤ) - (y 0 : ℤ)).natAbs = qShiftSum v t + min (v t) (u t) := by
  have hqpos : 0 < q := by omega
  have hstep_z : ∀ r < L, (2 : ℤ) ^ v r * (x (r + 1) : ℤ) - (2 : ℤ) ^ u r * (y (r + 1) : ℤ) =
      (q : ℤ) * ((x r : ℤ) - (y r : ℤ)) := by
    intro r hr
    have hqx1 : 1 ≤ q * x r := Nat.mul_pos hqpos (hx.1 r (by omega)).1
    have hqy1 : 1 ≤ q * y r := Nat.mul_pos hqpos (hy.1 r (by omega)).1
    have hxz : (2 : ℤ) ^ v r * (x (r + 1) : ℤ) = (q : ℤ) * (x r : ℤ) - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) (hx.2 r hr).2
      rw [Nat.cast_sub hqx1] at this; push_cast at this ⊢; exact this
    have hyz : (2 : ℤ) ^ u r * (y (r + 1) : ℤ) = (q : ℤ) * (y r : ℤ) - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) (hy.2 r hr).2
      rw [Nat.cast_sub hqy1] at this; push_cast at this ⊢; exact this
    linarith
  have hne0 : x 0 ≠ y 0 := by
    intro heq
    have hall : ∀ s ≤ t, x s = y s := by
      intro s; induction s with
      | zero => intro _; exact heq
      | succ s ih =>
        intro hst
        have hstz := hstep_z s (by omega)
        rw [ih (by omega), sub_self, mul_zero, hmatch s (by omega)] at hstz
        have hfac : (2 : ℤ) ^ u s * ((x (s + 1) : ℤ) - (y (s + 1) : ℤ)) = 0 := by linarith
        have h0 : (x (s + 1) : ℤ) - (y (s + 1) : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (by decide))
        omega
    have hstz := hstep_z t ht
    rw [hall t le_rfl, sub_self, mul_zero] at hstz
    have heq_pow : 2 ^ v t * x (t + 1) = 2 ^ u t * y (t + 1) := by
      have : (2 : ℤ) ^ v t * (x (t + 1) : ℤ) = (2 : ℤ) ^ u t * (y (t + 1) : ℤ) := by linarith
      exact_mod_cast this
    have h1 := twoVal_unique (hx.1 (t + 1) (by omega)).2 heq_pow
    have h2 := twoVal_unique (hy.1 (t + 1) (by omega)).2 (rfl : 2 ^ u t * y (t + 1) = 2 ^ u t * y (t + 1))
    exact hdis (h1.1.symm.trans h2.1)
  exact exact_first_disagreement_core hqodd ht (fun i hi => (hx.1 i hi).2) (fun i hi => (hy.1 i hi).2)
    hstep_z hmatch hdis
    (fun s hs hUs => ⟨(two_orbit_minus_prefix_lock hqodd hx hy hne0 s hs hUs).1,
                      (two_orbit_minus_prefix_lock hqodd hx hy hne0 s hs hUs).2.1⟩)
    (fun s hs hVs => (two_orbit_minus_prefix_lock hqodd hy hx hne0.symm s hs hVs).1)

end TwoOrbitUltrametricTheory

/-! ## §2. Universal Same-Cycle & Two-Distinct-Cycles `2`-Adic Self-Repulsion (ZERO Constants!) -/

section CycleSelfRepulsionTheory

/-- Helper: if two chains of length `k` disagree on at least one index `< k`, there is a FIRST disagreement. -/
private theorem exists_first_disagreement {v u : ℕ → ℕ} :
    ∀ k, (∃ r < k, v r ≠ u r) → ∃ t < k, (∀ r < t, v r = u r) ∧ v t ≠ u t := by
  intro k; induction k with
  | zero => rintro ⟨r, hr, _⟩; omega
  | succ k ih =>
    rintro ⟨r, hr, hne⟩
    by_cases hex : ∃ s < k, v s ≠ u s
    · obtain ⟨t, htk, hm, hd⟩ := ih hex
      exact ⟨t, by omega, hm, hd⟩
    · push Not at hex
      have hrk : r = k := by
        by_contra h
        exact hne (hex r (by omega))
      subst hrk
      exact ⟨r, by omega, hex, hne⟩

/-- **UNIVERSAL SAME-CYCLE `2`-ADIC SELF-REPULSION (`q x + 1`, `∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`, `S := qShiftSum v k`) and EVERY two
distinct nodes `x i ≠ x j` (`i, j ≤ k`):
1. **`twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < qShiftSum v k`** (STRICTLY `≤ S - 1`, ZERO constant!),
2. **Exact first-disagreement ultrametric equality**: with `i' := i % k`, `j' := j % k`,
   `∃ t < k, twoVal ((x i : ℤ) - (x j : ℤ)).natAbs = qShiftSum (fun n => v ((i' + n) % k)) t + min (v ((i' + t) % k)) (v ((j' + t) % k))`,
3. **Parametric shift-eliminated pure-`ℕ` bound**: whenever `∀ r ≤ k, M ≤ x r` (`1 ≤ M`),
   **`2 * M ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs ≤ (q * M + 1) ^ k`**! -/
theorem universal_same_cycle_plus_two_adic_self_repulsion {q k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hne : x i ≠ x j) :
    let a := twoVal ((x i : ℤ) - (x j : ℤ)).natAbs
    let i' := i % k
    let j' := j % k
    a < qShiftSum v k ∧
    (∃ t < k, a = qShiftSum (fun n => v ((i' + n) % k)) t + min (v ((i' + t) % k)) (v ((j' + t) % k))) ∧
    (∀ M : ℕ, 1 ≤ M → (∀ r ≤ k, M ≤ x r) → 2 * M ^ k * 2 ^ a ≤ (q * M + 1) ^ k) := by
  set i' := i % k
  set j' := j % k
  have hi'_lt : i' < k := Nat.mod_lt i (by omega)
  have hj'_lt : j' < k := Nat.mod_lt j (by omega)
  have hxi_eq : x i' = x i := by
    by_cases h : i = k
    · subst h; simp [i', hcyc]
    · simp [i', Nat.mod_eq_of_lt (by omega : i < k)]
  have hxj_eq : x j' = x j := by
    by_cases h : j = k
    · subst h; simp [j', hcyc]
    · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
  set xi := fun n => x ((i' + n) % k)
  set vi := fun n => v ((i' + n) % k)
  set xj := fun n => x ((j' + n) % k)
  set vj := fun n => v ((j' + n) % k)
  have hchi : PosQSyrChain q xi vi k := posQSyrChain_periodic_extend hk hchain hcyc k
  have hchj : PosQSyrChain q xj vj k := posQSyrChain_periodic_extend hk hchain hcyc k
  have hxi0 : xi 0 = x i := by dsimp only [xi]; rw [add_zero, Nat.mod_eq_of_lt hi'_lt]; exact hxi_eq
  have hxj0 : xj 0 = x j := by dsimp only [xj]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
  have hxik : xi k = xi 0 := by dsimp only [xi]; rw [Nat.add_mod_right, add_zero]
  have hxjk : xj k = xj 0 := by dsimp only [xj]; rw [Nat.add_mod_right, add_zero]
  have hSi : qShiftSum vi k = qShiftSum v k := qShiftSum_rot_eq hi'_lt
  have hSj : qShiftSum vj k = qShiftSum v k := qShiftSum_rot_eq hj'_lt
  -- Prove the two rotated shift vectors MUST disagree somewhere in `[0, k)`:
  have hex_dis : ∃ r < k, vi r ≠ vj r := by
    by_contra hall; push Not at hall
    -- If all `k` shifts match, then `2 ^ S * (xi k - xj k) = q ^ k * (xi 0 - xj 0)`, so `2 ^ S = q ^ k`, impossible!
    have htele : ∀ t ≤ k, (2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (xj t : ℤ)) =
        (q : ℤ) ^ t * ((xi 0 : ℤ) - (xj 0 : ℤ)) := by
      intro t; induction t with
      | zero => intro _; simp [qShiftSum]
      | succ t ih =>
        intro htk
        have hprev := ih (by omega)
        have hxz : (2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) = (q : ℤ) * (xi t : ℤ) + 1 := by
          exact_mod_cast (hchi.2 t (by omega)).2
        have hyz : (2 : ℤ) ^ vj t * (xj (t + 1) : ℤ) = (q : ℤ) * (xj t : ℤ) + 1 := by
          exact_mod_cast (hchj.2 t (by omega)).2
        rw [← hall t (by omega)] at hyz
        simp only [qShiftSum]
        calc (2 : ℤ) ^ (qShiftSum vi t + vi t) * ((xi (t + 1) : ℤ) - (xj (t + 1) : ℤ))
            = (2 : ℤ) ^ qShiftSum vi t * ((2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) - (2 : ℤ) ^ vi t * (xj (t + 1) : ℤ)) := by
                rw [pow_add]; ring
          _ = (2 : ℤ) ^ qShiftSum vi t * ((q : ℤ) * ((xi t : ℤ) - (xj t : ℤ))) := by congr 1; linarith
          _ = (q : ℤ) * ((2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (xj t : ℤ))) := by ring
          _ = (q : ℤ) * ((q : ℤ) ^ t * ((xi 0 : ℤ) - (xj 0 : ℤ))) := by rw [hprev]
          _ = (q : ℤ) ^ (t + 1) * ((xi 0 : ℤ) - (xj 0 : ℤ)) := by rw [pow_succ']; ring
    have hk_eq := htele k le_rfl
    rw [hxik, hxjk] at hk_eq
    have hdiff_nz : (xi 0 : ℤ) - (xj 0 : ℤ) ≠ 0 := by rw [hxi0, hxj0]; omega
    have h2eq : (2 : ℤ) ^ qShiftSum vi k = (q : ℤ) ^ k := mul_right_cancel₀ hdiff_nz hk_eq
    have h2eq_nat : 2 ^ qShiftSum vi k = q ^ k := by exact_mod_cast h2eq
    have hSpos : 1 ≤ qShiftSum vi k := by
      have h1 := qShiftSum_mono_loc vi hk
      have h2 : qShiftSum vi 1 = vi 0 := by simp [qShiftSum]
      have h3 : 1 ≤ vi 0 := (hchi.2 0 (by omega)).1
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hSpos
    rw [he, show 1 + e = e + 1 by omega, pow_succ'] at h2eq_nat
    have hodd_q : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
    omega
  obtain ⟨t, htk, hmatch, hdis⟩ := exists_first_disagreement k hex_dis
  have hexact := two_orbit_plus_exact_ultrametric hqodd hchi hchj htk hmatch hdis
  rw [hxi0, hxj0] at hexact
  have halt_lt : qShiftSum vi t + min (vi t) (vj t) < qShiftSum v k := by
    by_cases hlt : vi t < vj t
    · have h1 : qShiftSum vi t + vj t = qShiftSum vj (t + 1) := by
        simp only [qShiftSum]; rw [qShiftSum_congr_loc t hmatch]
      have h2 : qShiftSum vj (t + 1) ≤ qShiftSum vj k := qShiftSum_mono_loc vj (by omega)
      rw [hSj] at h2; omega
    · have h1 : qShiftSum vi t + vi t = qShiftSum vi (t + 1) := by simp only [qShiftSum]
      have h2 : qShiftSum vi (t + 1) ≤ qShiftSum vi k := qShiftSum_mono_loc vi (by omega)
      rw [hSi] at h2; omega
  have ha_lt : twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < qShiftSum v k := by rw [hexact]; exact halt_lt
  refine ⟨ha_lt, ⟨t, htk, hexact⟩, ?_⟩
  intro M _ hgeM
  have hprod := posQSyrChain_shift_product_bound hchain hcyc hgeM
  have hpow_le : 2 * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs ≤ 2 ^ qShiftSum v k := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 2 * M ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs
      = M ^ k * (2 * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs) := by ring
    _ ≤ M ^ k * 2 ^ qShiftSum v k := Nat.mul_le_mul_left _ hpow_le
    _ ≤ (q * M + 1) ^ k := hprod

/-- **HEADLINE `3x + 1` SAME-CYCLE `2`-ADIC SELF-REPULSION (`∀ k ≥ 1`, ZERO Constants!)**:
On EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`), EVERY two distinct nodes `x i ≠ x j`:
1. **`twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < qShiftSum v k`**,
2. **`2 * 3 ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < 10 ^ k`** (`< 1.737 k - 1`, ZERO constant!),
3. For any floor `M ≥ 1` (`∀ r ≤ k, M ≤ x r`): **`2 * M ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs ≤ (3 * M + 1) ^ k`**! -/
theorem collatz_same_cycle_two_adic_self_repulsion {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hne : x i ≠ x j) :
    let a := twoVal ((x i : ℤ) - (x j : ℤ)).natAbs
    a < qShiftSum v k ∧
    2 * 3 ^ k * 2 ^ a < 10 ^ k ∧
    (∀ M : ℕ, 1 ≤ M → (∀ r ≤ k, M ≤ x r) → 2 * M ^ k * 2 ^ a ≤ (3 * M + 1) ^ k) := by
  have h := universal_same_cycle_plus_two_adic_self_repulsion (by decide) hk hchain hcyc hi hj hne
  have hge3 : ∀ r ≤ k, 3 ≤ x r := by
    intro r hr
    have h1 := hnontriv r hr
    have hodd := (hchain.1 r hr).2
    omega
  have hle10 : 2 * 3 ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs ≤ 10 ^ k := h.2.2 3 (by decide) hge3
  have hlt10 : 2 * 3 ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < 10 ^ k := by
    have hne10 : 2 * 3 ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs ≠ 10 ^ k := by
      intro heq
      have h5div : 5 ∣ 10 ^ k := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
        rw [he, show 1 + e = e + 1 by omega, pow_succ']
        exact dvd_mul_of_dvd_left ⟨2, by decide⟩ _
      rw [← heq] at h5div
      have hcop : Nat.Coprime 5 (2 * 3 ^ k * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs) := by
        apply Nat.Coprime.mul_right
        · apply Nat.Coprime.mul_right (by decide)
          exact Nat.Coprime.pow_right _ (by decide)
        · exact Nat.Coprime.pow_right _ (by decide)
      have h5dvd1 : 5 ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl 5) h5div
        rwa [hcop.gcd_eq_one] at this
      omega
    omega
  exact ⟨h.1, hlt10, h.2.2⟩

/-- **UNIVERSAL DUAL `q x - 1` SAME-CYCLE `2`-ADIC SELF-REPULSION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For EVERY positive `k`-step `q x - 1` cycle (`x k = x 0`) and EVERY two distinct nodes `x i ≠ x j`:
1. **`twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < qShiftSum v k`** (`≤ S - 1`),
2. Exact first-disagreement ultrametric equality,
3. **`2 * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < q ^ k`** (`< (log₂ q) · k - 1`, ZERO `M`, ZERO constant!)! -/
theorem universal_same_cycle_minus_two_adic_self_repulsion {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hne : x i ≠ x j) :
    let a := twoVal ((x i : ℤ) - (x j : ℤ)).natAbs
    let i' := i % k
    let j' := j % k
    a < qShiftSum v k ∧
    (∃ t < k, a = qShiftSum (fun n => v ((i' + n) % k)) t + min (v ((i' + t) % k)) (v ((j' + t) % k))) ∧
    2 * 2 ^ a < q ^ k := by
  set i' := i % k
  set j' := j % k
  have hi'_lt : i' < k := Nat.mod_lt i (by omega)
  have hj'_lt : j' < k := Nat.mod_lt j (by omega)
  have hxi_eq : x i' = x i := by
    by_cases h : i = k
    · subst h; simp [i', hcyc]
    · simp [i', Nat.mod_eq_of_lt (by omega : i < k)]
  have hxj_eq : x j' = x j := by
    by_cases h : j = k
    · subst h; simp [j', hcyc]
    · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
  set xi := fun n => x ((i' + n) % k)
  set vi := fun n => v ((i' + n) % k)
  set xj := fun n => x ((j' + n) % k)
  set vj := fun n => v ((j' + n) % k)
  have hchi : PosQSyrMinusChain q xi vi k := posQSyrMinusChain_periodic_extend hk hchain hcyc k
  have hchj : PosQSyrMinusChain q xj vj k := posQSyrMinusChain_periodic_extend hk hchain hcyc k
  have hxi0 : xi 0 = x i := by dsimp only [xi]; rw [add_zero, Nat.mod_eq_of_lt hi'_lt]; exact hxi_eq
  have hxj0 : xj 0 = x j := by dsimp only [xj]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
  have hxik : xi k = xi 0 := by dsimp only [xi]; rw [Nat.add_mod_right, add_zero]
  have hxjk : xj k = xj 0 := by dsimp only [xj]; rw [Nat.add_mod_right, add_zero]
  have hSi : qShiftSum vi k = qShiftSum v k := qShiftSum_rot_eq hi'_lt
  have hSj : qShiftSum vj k = qShiftSum v k := qShiftSum_rot_eq hj'_lt
  have hex_dis : ∃ r < k, vi r ≠ vj r := by
    by_contra hall; push Not at hall
    have htele : ∀ t ≤ k, (2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (xj t : ℤ)) =
        (q : ℤ) ^ t * ((xi 0 : ℤ) - (xj 0 : ℤ)) := by
      intro t; induction t with
      | zero => intro _; simp [qShiftSum]
      | succ t ih =>
        intro htk
        have hprev := ih (by omega)
        have hqx1 : 1 ≤ q * xi t := Nat.mul_pos (by omega) (hchi.1 t (by omega)).1
        have hqy1 : 1 ≤ q * xj t := Nat.mul_pos (by omega) (hchj.1 t (by omega)).1
        have hxz : (2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) = (q : ℤ) * (xi t : ℤ) - 1 := by
          have := congrArg (Nat.cast (R := ℤ)) (hchi.2 t (by omega)).2
          rw [Nat.cast_sub hqx1] at this; push_cast at this ⊢; exact this
        have hyz : (2 : ℤ) ^ vj t * (xj (t + 1) : ℤ) = (q : ℤ) * (xj t : ℤ) - 1 := by
          have := congrArg (Nat.cast (R := ℤ)) (hchj.2 t (by omega)).2
          rw [Nat.cast_sub hqy1] at this; push_cast at this ⊢; exact this
        rw [← hall t (by omega)] at hyz
        simp only [qShiftSum]
        calc (2 : ℤ) ^ (qShiftSum vi t + vi t) * ((xi (t + 1) : ℤ) - (xj (t + 1) : ℤ))
            = (2 : ℤ) ^ qShiftSum vi t * ((2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) - (2 : ℤ) ^ vi t * (xj (t + 1) : ℤ)) := by
                rw [pow_add]; ring
          _ = (2 : ℤ) ^ qShiftSum vi t * ((q : ℤ) * ((xi t : ℤ) - (xj t : ℤ))) := by congr 1; linarith
          _ = (q : ℤ) * ((2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (xj t : ℤ))) := by ring
          _ = (q : ℤ) * ((q : ℤ) ^ t * ((xi 0 : ℤ) - (xj 0 : ℤ))) := by rw [hprev]
          _ = (q : ℤ) ^ (t + 1) * ((xi 0 : ℤ) - (xj 0 : ℤ)) := by rw [pow_succ']; ring
    have hk_eq := htele k le_rfl
    rw [hxik, hxjk] at hk_eq
    have hdiff_nz : (xi 0 : ℤ) - (xj 0 : ℤ) ≠ 0 := by rw [hxi0, hxj0]; omega
    have h2eq : (2 : ℤ) ^ qShiftSum vi k = (q : ℤ) ^ k := mul_right_cancel₀ hdiff_nz hk_eq
    have h2eq_nat : 2 ^ qShiftSum vi k = q ^ k := by exact_mod_cast h2eq
    have hSpos : 1 ≤ qShiftSum vi k := by
      have h1 := qShiftSum_mono_loc vi hk
      have h2 : qShiftSum vi 1 = vi 0 := by simp [qShiftSum]
      have h3 : 1 ≤ vi 0 := (hchi.2 0 (by omega)).1
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hSpos
    rw [he, show 1 + e = e + 1 by omega, pow_succ'] at h2eq_nat
    have hodd_q : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
    omega
  obtain ⟨t, htk, hmatch, hdis⟩ := exists_first_disagreement k hex_dis
  have hexact := two_orbit_minus_exact_ultrametric hqodd hchi hchj htk hmatch hdis
  rw [hxi0, hxj0] at hexact
  have halt_lt : qShiftSum vi t + min (vi t) (vj t) < qShiftSum v k := by
    by_cases hlt : vi t < vj t
    · have h1 : qShiftSum vi t + vj t = qShiftSum vj (t + 1) := by
        simp only [qShiftSum]; rw [qShiftSum_congr_loc t hmatch]
      have h2 : qShiftSum vj (t + 1) ≤ qShiftSum vj k := qShiftSum_mono_loc vj (by omega)
      rw [hSj] at h2; omega
    · have h1 : qShiftSum vi t + vi t = qShiftSum vi (t + 1) := by simp only [qShiftSum]
      have h2 : qShiftSum vi (t + 1) ≤ qShiftSum vi k := qShiftSum_mono_loc vi (by omega)
      rw [hSi] at h2; omega
  have ha_lt : twoVal ((x i : ℤ) - (x j : ℤ)).natAbs < qShiftSum v k := by rw [hexact]; exact halt_lt
  refine ⟨ha_lt, ⟨t, htk, hexact⟩, ?_⟩
  have hprod := posQSyrMinusChain_shift_product_bound hq hk hchain hcyc
  calc 2 * 2 ^ twoVal ((x i : ℤ) - (x j : ℤ)).natAbs
      = 2 ^ (twoVal ((x i : ℤ) - (x j : ℤ)).natAbs + 1) := by rw [pow_succ']
    _ ≤ 2 ^ qShiftSum v k := Nat.pow_le_pow_right (by decide) (by omega)
    _ < q ^ k := hprod

/-- **UNIVERSAL TWO-DISTINCT-CYCLES `2`-ADIC MUTUAL REPULSION (`q x + 1`, `∀ q ≥ 3` Odd, `∀ k, m ≥ 1`)**:
For ANY two positive `q x + 1` cycles `(x, v, k)` (shift sum `S_x := qShiftSum v k`) and
`(y, u, m)` (shift sum `S_y := qShiftSum u m`) and ANY two distinct nodes `x i ≠ y j` (`i ≤ k, j ≤ m`):
1. **`twoVal ((x i : ℤ) - (y j : ℤ)).natAbs ≤ min (m * S_x) (k * S_y)`**,
2. When `m * S_x = k * S_y`: **`twoVal ((x i : ℤ) - (y j : ℤ)).natAbs < k * S_y`** (strictly `≤ k * S_y - 1`!)! -/
theorem universal_two_distinct_cycles_plus_two_adic_repulsion {q k m : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hx : PosQSyrChain q x v k) (hcx : x k = x 0)
    (hy : PosQSyrChain q y u m) (hcy : y m = y 0)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ m) (hne : x i ≠ y j) :
    let a := twoVal ((x i : ℤ) - (y j : ℤ)).natAbs
    a ≤ min (m * qShiftSum v k) (k * qShiftSum u m) ∧
    (m * qShiftSum v k = k * qShiftSum u m → a < k * qShiftSum u m) := by
  set i' := i % k
  set j' := j % m
  have hi'_lt : i' < k := Nat.mod_lt i (by omega)
  have hj'_lt : j' < m := Nat.mod_lt j (by omega)
  have hxi_eq : x i' = x i := by
    by_cases h : i = k
    · subst h; simp [i', hcx]
    · simp [i', Nat.mod_eq_of_lt (by omega : i < k)]
  have hyj_eq : y j' = y j := by
    by_cases h : j = m
    · subst h; simp [j', hcy]
    · simp [j', Nat.mod_eq_of_lt (by omega : j < m)]
  set L := m * k
  have hL_pos : 1 ≤ L := Nat.mul_pos hm hk
  set xi := fun n => x ((i' + n) % k)
  set vi := fun n => v ((i' + n) % k)
  set yj := fun n => y ((j' + n) % m)
  set uj := fun n => u ((j' + n) % m)
  have hchi : PosQSyrChain q xi vi L := posQSyrChain_periodic_extend hk hx hcx L
  have hchj : PosQSyrChain q yj uj L := posQSyrChain_periodic_extend hm hy hcy L
  have hxi0 : xi 0 = x i := by dsimp only [xi]; rw [add_zero, Nat.mod_eq_of_lt hi'_lt]; exact hxi_eq
  have hyj0 : yj 0 = y j := by dsimp only [yj]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hyj_eq
  have hxiL : xi L = xi 0 := by
    dsimp only [xi, L]; rw [Nat.mul_comm, Nat.add_mul_mod_self_left, add_zero]
  have hyjL : yj L = yj 0 := by
    dsimp only [yj, L]; rw [Nat.add_mul_mod_self_left, add_zero]
  have hSx : qShiftSum vi L = m * qShiftSum v k := qShiftSum_periodic_mul hi'_lt m
  have hSy : qShiftSum uj L = k * qShiftSum u m := by
    rw [show L = k * m by dsimp only [L]; ring]
    exact qShiftSum_periodic_mul hj'_lt k
  have hex_dis : ∃ r < L, vi r ≠ uj r := by
    by_contra hall; push Not at hall
    have htele : ∀ t ≤ L, (2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (yj t : ℤ)) =
        (q : ℤ) ^ t * ((xi 0 : ℤ) - (yj 0 : ℤ)) := by
      intro t; induction t with
      | zero => intro _; simp [qShiftSum]
      | succ t ih =>
        intro htL
        have hprev := ih (by omega)
        have hxz : (2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) = (q : ℤ) * (xi t : ℤ) + 1 := by
          exact_mod_cast (hchi.2 t (by omega)).2
        have hyz : (2 : ℤ) ^ uj t * (yj (t + 1) : ℤ) = (q : ℤ) * (yj t : ℤ) + 1 := by
          exact_mod_cast (hchj.2 t (by omega)).2
        rw [← hall t (by omega)] at hyz
        simp only [qShiftSum]
        calc (2 : ℤ) ^ (qShiftSum vi t + vi t) * ((xi (t + 1) : ℤ) - (yj (t + 1) : ℤ))
            = (2 : ℤ) ^ qShiftSum vi t * ((2 : ℤ) ^ vi t * (xi (t + 1) : ℤ) - (2 : ℤ) ^ vi t * (yj (t + 1) : ℤ)) := by
                rw [pow_add]; ring
          _ = (2 : ℤ) ^ qShiftSum vi t * ((q : ℤ) * ((xi t : ℤ) - (yj t : ℤ))) := by congr 1; linarith
          _ = (q : ℤ) * ((2 : ℤ) ^ qShiftSum vi t * ((xi t : ℤ) - (yj t : ℤ))) := by ring
          _ = (q : ℤ) * ((q : ℤ) ^ t * ((xi 0 : ℤ) - (yj 0 : ℤ))) := by rw [hprev]
          _ = (q : ℤ) ^ (t + 1) * ((xi 0 : ℤ) - (yj 0 : ℤ)) := by rw [pow_succ']; ring
    have hL_eq := htele L le_rfl
    rw [hxiL, hyjL] at hL_eq
    have hdiff_nz : (xi 0 : ℤ) - (yj 0 : ℤ) ≠ 0 := by rw [hxi0, hyj0]; omega
    have h2eq_nat : 2 ^ qShiftSum vi L = q ^ L := by exact_mod_cast mul_right_cancel₀ hdiff_nz hL_eq
    have hSpos : 1 ≤ qShiftSum vi L := by
      have h1 := qShiftSum_mono_loc vi hL_pos
      have h2 : qShiftSum vi 1 = vi 0 := by simp [qShiftSum]
      have h3 : 1 ≤ vi 0 := (hchi.2 0 (by omega)).1
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hSpos
    rw [he, show 1 + e = e + 1 by omega, pow_succ'] at h2eq_nat
    have hodd_q : q ^ L % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
    omega
  obtain ⟨t, htL, hmatch, hdis⟩ := exists_first_disagreement L hex_dis
  have hexact := two_orbit_plus_exact_ultrametric hqodd hchi hchj htL hmatch hdis
  rw [hxi0, hyj0] at hexact
  have hle_x : qShiftSum vi t + min (vi t) (uj t) ≤ m * qShiftSum v k := by
    have h1 : qShiftSum vi t + vi t = qShiftSum vi (t + 1) := by simp only [qShiftSum]
    have h2 : qShiftSum vi (t + 1) ≤ qShiftSum vi L := qShiftSum_mono_loc vi (by omega)
    rw [hSx] at h2; omega
  have hle_y : qShiftSum vi t + min (vi t) (uj t) ≤ k * qShiftSum u m := by
    have h1 : qShiftSum vi t + uj t = qShiftSum uj (t + 1) := by
      simp only [qShiftSum]; rw [qShiftSum_congr_loc t hmatch]
    have h2 : qShiftSum uj (t + 1) ≤ qShiftSum uj L := qShiftSum_mono_loc uj (by omega)
    rw [hSy] at h2; omega
  refine ⟨by rw [hexact]; exact le_min hle_x hle_y, ?_⟩
  intro heq_S
  rw [hexact]
  by_cases hlt : vi t < uj t
  · have h1 : qShiftSum vi t + uj t = qShiftSum uj (t + 1) := by
      simp only [qShiftSum]; rw [qShiftSum_congr_loc t hmatch]
    have h2 : qShiftSum uj (t + 1) ≤ qShiftSum uj L := qShiftSum_mono_loc uj (by omega)
    rw [hSy] at h2; omega
  · have h1 : qShiftSum vi t + vi t = qShiftSum vi (t + 1) := by simp only [qShiftSum]
    have h2 : qShiftSum vi (t + 1) ≤ qShiftSum vi L := qShiftSum_mono_loc vi (by omega)
    rw [hSx, heq_S] at h2; omega

end CycleSelfRepulsionTheory

/-! ## §3. Universal Pre-Periodic Basin `2`-Adic Repulsion Lifting (`B_3(1)` & `B_q(±r₀ / d)`) -/

section PreperiodicBasinLiftingTheory

/-- Determinism of `PosQSyrChain`: equal starting nodes force identical trajectories! -/
private theorem posQSyrChain_eq_of_start {q L : ℕ} {x v y u : ℕ → ℕ}
    (hx : PosQSyrChain q x v L) (hy : PosQSyrChain q y u L) (h0 : x 0 = y 0) :
    ∀ t ≤ L, x t = y t := by
  intro t; induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro htL
    have hprev := ih (by omega)
    have hx_step := (hx.2 t (by omega)).2
    have hy_step := (hy.2 t (by omega)).2
    rw [hprev] at hx_step
    have heq : 2 ^ v t * x (t + 1) = 2 ^ u t * y (t + 1) := hx_step.trans hy_step.symm
    have h1 := twoVal_unique (hx.1 (t + 1) htL).2 heq
    have h2 := twoVal_unique (hy.1 (t + 1) htL).2 (rfl : 2 ^ u t * y (t + 1) = 2 ^ u t * y (t + 1))
    exact h1.2.symm.trans h2.2

/-- **AUTOMATIC DISJOINTNESS OF EVERY NONTRIVIAL `3x + 1` CYCLE FROM THE ENTIRE `1`-BASIN `B_3(1)`**:
If `y 0` reaches `1` in `L` odd `3x + 1` steps (`PosQSyrChain 3 y u L`, `y L = 1`), then NO node
`x j` of ANY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`) can equal `y 0`! -/
theorem collatz_cycle_disjoint_from_one_basin {k L : ℕ} {x v y u : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) (hy : PosQSyrChain 3 y u L) (hy1 : y L = 1)
    {j : ℕ} (hj : j ≤ k) :
    x j ≠ y 0 := by
  set j' := j % k
  have hj'_lt : j' < k := Nat.mod_lt j (by omega)
  have hxj_eq : x j' = x j := by
    by_cases h : j = k
    · subst h; simp [j', hcyc]
    · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
  set xper := fun n => x ((j' + n) % k)
  set vper := fun n => v ((j' + n) % k)
  have hch_per : PosQSyrChain 3 xper vper L := posQSyrChain_periodic_extend hk hchain hcyc L
  intro heq
  have h0 : xper 0 = y 0 := by
    dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt, hxj_eq]; exact heq
  have hL := posQSyrChain_eq_of_start hch_per hy h0 L le_rfl
  rw [hy1] at hL
  have hgt1 := hnontriv ((j' + L) % k) (le_of_lt (Nat.mod_lt _ (by omega)))
  dsimp only [xper] at hL
  omega

/-- **UNIVERSAL `B_3(1)` PRE-PERIODIC BASIN `9/4`-SLOPE `2`-ADIC REPULSION THEOREM (`∀ k ≥ 1`, `∀ L ≥ 0`)**:
For EVERY positive odd integer `y 0 ∈ B_3(1)` reaching `1` in `L` odd `3x + 1` steps with total
`2`-adic shift `W := qShiftSum u L`, EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`),
and EVERY node `x j` (`j ≤ k`):
1. **`x j ≠ y 0`** (automatically disjoint!),
2. **`4 ^ k * 2 ^ twoVal ((x j : ℤ) - (y 0 : ℤ)).natAbs < 4 * 2 ^ W * 9 ^ k`**
   (`twoVal |x j - y 0| < log₂(9/4) · k + W + 2 ≈ 1.170 k + W + 2` — lifting Wave 30's `9/4`
   trailing-zero entropy from `y = 1` to EVERY single integer `y ∈ B_3(1)`!)! -/
theorem collatz_cycle_repulsion_from_one_basin {k L : ℕ} {x v y u : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) (hy : PosQSyrChain 3 y u L) (hy1 : y L = 1)
    {j : ℕ} (hj : j ≤ k) :
    let W := qShiftSum u L
    let a := twoVal ((x j : ℤ) - (y 0 : ℤ)).natAbs
    x j ≠ y 0 ∧ 4 ^ k * 2 ^ a < 4 * 2 ^ W * 9 ^ k := by
  have hne := collatz_cycle_disjoint_from_one_basin hk hchain hcyc hnontriv hy hy1 hj
  refine ⟨hne, ?_⟩
  set W := qShiftSum u L
  set a := twoVal ((x j : ℤ) - (y 0 : ℤ)).natAbs
  by_cases haW : a ≤ W
  · have h2a : 2 ^ a ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) haW
    have h49 : 4 ^ k < 4 * 9 ^ k := by
      have h1 : 4 ^ k < 9 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    calc 4 ^ k * 2 ^ a ≤ 4 ^ k * 2 ^ W := Nat.mul_le_mul_left _ h2a
      _ < (4 * 9 ^ k) * 2 ^ W := Nat.mul_lt_mul_of_pos_right h49 (Nat.pow_pos (by decide))
      _ = 4 * 2 ^ W * 9 ^ k := by ring
  · have hW_lt : W < a := by omega
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrChain 3 xper vper L := posQSyrChain_periodic_extend hk hchain hcyc L
    have hxper0 : xper 0 = x j := by
      dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
    have hlock := two_orbit_plus_prefix_lock (by decide) hch_per hy (by rw [hxper0]; exact hne) L le_rfl
      (by rw [hxper0]; exact hW_lt)
    rw [hxper0, hy1] at hlock
    set idx := (j' + L) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hgt1 : 1 < x idx := hnontriv idx (le_of_lt hidx_lt)
    have habs_eq : ((x idx : ℤ) - (1 : ℤ)).natAbs = x idx - 1 := by
      have hz : (x idx : ℤ) - (1 : ℤ) = ((x idx - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [hz, Int.natAbs_natCast]
    have htv_eq : twoVal (x idx - 1) = a - W := by
      have htv := hlock.2.2.1
      dsimp only [xper] at htv
      push_cast at htv
      change twoVal ((x idx : ℤ) - 1).natAbs = a - W at htv
      rwa [habs_eq] at htv
    have h94 := (collatz_cycle_trailing_zeros_nine_fourths_entropy hk hchain hcyc hnontriv idx (le_of_lt hidx_lt)).2.2
    rw [htv_eq] at h94
    have hpow : 2 ^ a = 2 ^ (a - W) * 2 ^ W := by rw [← pow_add]; congr 1; omega
    calc 4 ^ k * 2 ^ a = (4 ^ k * 2 ^ (a - W)) * 2 ^ W := by rw [hpow]; ring
      _ < (4 * 9 ^ k) * 2 ^ W := Nat.mul_lt_mul_of_pos_right h94 (Nat.pow_pos (by decide))
      _ = 4 * 2 ^ W * 9 ^ k := by ring

/-- Concrete `3x + 1` odd Syracuse step `stripTwos (3 * n + 1)` and iteration for certified `B_3(1)` witnesses. -/
def syr3Step (n : ℕ) : ℕ := stripTwos (3 * n + 1)

def syr3Iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => syr3Iter t (syr3Step n)

private theorem syr3Iter_succ (t n : ℕ) : syr3Iter (t + 1) n = syr3Step (syr3Iter t n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact ih (syr3Step n)

/-- Any odd `n₀ ≥ 1` generates a valid `PosQSyrChain 3` of ANY length `L` via `syr3Iter`! -/
theorem syr3Iter_posQSyrChain {n₀ : ℕ} (hn₀_odd : n₀ % 2 = 1) (L : ℕ) :
    PosQSyrChain 3 (fun t => syr3Iter t n₀) (fun t => twoVal (3 * syr3Iter t n₀ + 1)) L := by
  have hall_odd : ∀ t, 0 < syr3Iter t n₀ ∧ syr3Iter t n₀ % 2 = 1 := by
    intro t; induction t with
    | zero => exact ⟨by dsimp only [syr3Iter]; omega, hn₀_odd⟩
    | succ t ih =>
      rw [syr3Iter_succ]
      have hpm := twoVal_mul_stripTwos (show 0 < 3 * syr3Iter t n₀ + 1 by omega)
      exact ⟨by dsimp only [syr3Step]; omega, hpm.2⟩
  refine ⟨fun i _ => hall_odd i, fun i _ => ?_⟩
  dsimp only
  rw [syr3Iter_succ]
  have hpm := twoVal_mul_stripTwos (show 0 < 3 * syr3Iter i n₀ + 1 by omega)
  have hv1 : 1 ≤ twoVal (3 * syr3Iter i n₀ + 1) := by
    have hev : (3 * syr3Iter i n₀ + 1) % 2 = 0 := by have := (hall_odd i).2; omega
    by_contra h0; have hz : twoVal (3 * syr3Iter i n₀ + 1) = 0 := by omega
    rw [hz, pow_zero, one_mul] at hpm; omega
  exact ⟨hv1, hpm.1⟩

/-- **CONCRETE CERTIFIED `B_3(1)` REPULSION HEADLINES (`y ∈ {3, 5, 7, 27}`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
Every nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`) is quantitatively `2`-adically repelled
with `log₂(9/4) ≈ 1.170 k` slope from `3` (`W = 5`), `5` (`W = 4`), `7` (`W = 11`), AND `27` (`L = 41, W = 70`)! -/
theorem collatz_cycle_repulsion_from_three_five_seven_twentyseven {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) {j : ℕ} (hj : j ≤ k) :
    4 ^ k * 2 ^ twoVal ((x j : ℤ) - 3).natAbs < 4 * 2 ^ 5 * 9 ^ k ∧
    4 ^ k * 2 ^ twoVal ((x j : ℤ) - 5).natAbs < 4 * 2 ^ 4 * 9 ^ k ∧
    4 ^ k * 2 ^ twoVal ((x j : ℤ) - 7).natAbs < 4 * 2 ^ 11 * 9 ^ k ∧
    4 ^ k * 2 ^ twoVal ((x j : ℤ) - 27).natAbs < 4 * 2 ^ 70 * 9 ^ k := by
  have h3_end : syr3Iter 2 3 = 1 := by decide
  have h3_W : qShiftSum (fun t => twoVal (3 * syr3Iter t 3 + 1)) 2 = 5 := by decide
  have h5_end : syr3Iter 1 5 = 1 := by decide
  have h5_W : qShiftSum (fun t => twoVal (3 * syr3Iter t 5 + 1)) 1 = 4 := by decide
  have h7_end : syr3Iter 5 7 = 1 := by decide
  have h7_W : qShiftSum (fun t => twoVal (3 * syr3Iter t 7 + 1)) 5 = 11 := by decide
  have h27_end : syr3Iter 41 27 = 1 := by decide
  have h27_W : qShiftSum (fun t => twoVal (3 * syr3Iter t 27 + 1)) 41 = 70 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (collatz_cycle_repulsion_from_one_basin hk hchain hcyc hnontriv (syr3Iter_posQSyrChain (by decide) 2) h3_end hj).2
    simpa [syr3Iter, h3_W] using h
  · have h := (collatz_cycle_repulsion_from_one_basin hk hchain hcyc hnontriv (syr3Iter_posQSyrChain (by decide) 1) h5_end hj).2
    simpa [syr3Iter, h5_W] using h
  · have h := (collatz_cycle_repulsion_from_one_basin hk hchain hcyc hnontriv (syr3Iter_posQSyrChain (by decide) 5) h7_end hj).2
    simpa [syr3Iter, h7_W] using h
  · have h := (collatz_cycle_repulsion_from_one_basin hk hchain hcyc hnontriv (syr3Iter_posQSyrChain (by decide) 41) h27_end hj).2
    simpa [syr3Iter, h27_W] using h

/-- Positive `ℤ_{(2)}` rational pre-periodic chain of length `L` with odd denominator `d`:
`2 ^ u i * y (i + 1) = q * y i + d` (all `y i` positive odd, all `u i ≥ 1`). -/
def RationalQPlusPreChain (q L d : ℕ) (y u : ℕ → ℕ) : Prop :=
  (∀ i ≤ L, 0 < y i ∧ y i % 2 = 1) ∧
  (∀ i < L, 1 ≤ u i ∧ 2 ^ u i * y (i + 1) = q * y i + d)

/-- Negative `ℤ_{(2)}` rational pre-periodic chain of length `L` with odd denominator `d`:
`2 ^ u i * y (i + 1) = q * y i - d` (all `y i` positive odd, `d < q * y i`, all `u i ≥ 1`). -/
def RationalQMinusPreChain (q L d : ℕ) (y u : ℕ → ℕ) : Prop :=
  (∀ i ≤ L, 0 < y i ∧ y i % 2 = 1) ∧
  (∀ i < L, 1 ≤ u i ∧ d < q * y i ∧ 2 ^ u i * y (i + 1) = q * y i - d)

private theorem two_orbit_rational_plus_prefix_lock {q L d : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hdodd : d % 2 = 1)
    (hx : PosQSyrChain q x v L) (hy : RationalQPlusPreChain q L d y u) (hne : d * x 0 ≠ y 0) :
    let diff := ((d * x 0 : ℤ) - (y 0 : ℤ)).natAbs
    let a := twoVal diff
    let B₀ := stripTwos diff
    ∀ t ≤ L, qShiftSum u t < a →
      ((d * x t : ℤ) - (y t : ℤ)).natAbs = 2 ^ (a - qShiftSum u t) * (q ^ t * B₀) ∧
      twoVal ((d * x t : ℤ) - (y t : ℤ)).natAbs = a - qShiftSum u t ∧
      d * x t ≠ y t := by
  set diff := ((d * x 0 : ℤ) - (y 0 : ℤ)).natAbs
  set a := twoVal diff
  set B₀ := stripTwos diff
  have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
  obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hdiff_pos
  change 2 ^ a * B₀ = diff at hpm
  have hBpos : 0 < B₀ := by omega
  have hqpos : 0 < q := by omega
  dsimp only
  intro t; induction t with
  | zero =>
    intro _ _
    refine ⟨?_, ?_, hne⟩
    · simpa [qShiftSum] using hpm.symm
    · simp [qShiftSum, diff]
  | succ t ih =>
    intro htL hUt1
    have hUt : qShiftSum u t < a := by
      have := qShiftSum_mono_loc u (show t ≤ t + 1 by omega); omega
    obtain ⟨hdiff_t, _, _⟩ := ih (by omega) hUt
    have hz_step : (2 : ℤ) ^ v t * ((d * x (t + 1) : ℕ) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ) =
        (q : ℤ) * ((d * x t : ℤ) - (y t : ℤ)) := by
      have hxz : (2 : ℤ) ^ v t * ((d * x (t + 1) : ℕ) : ℤ) = (q : ℤ) * (d * x t : ℤ) + (d : ℤ) := by
        have h1 : 2 ^ v t * (d * x (t + 1)) = q * (d * x t) + d := by
          calc 2 ^ v t * (d * x (t + 1)) = d * (2 ^ v t * x (t + 1)) := by ring
            _ = d * (q * x t + 1) := by rw [(hx.2 t (by omega)).2]
            _ = q * (d * x t) + d := by ring
        exact_mod_cast h1
      have hyz : (2 : ℤ) ^ u t * (y (t + 1) : ℤ) = (q : ℤ) * (y t : ℤ) + (d : ℤ) := by
        exact_mod_cast (hy.2 t (by omega)).2
      linarith
    have habs_step : ((2 : ℤ) ^ v t * ((d * x (t + 1) : ℕ) : ℤ) - (2 : ℤ) ^ u t * (y (t + 1) : ℤ)).natAbs =
        2 ^ (a - qShiftSum u t) * (q * (q ^ t * B₀)) := by
      rw [hz_step, Int.natAbs_mul, Int.natAbs_natCast, hdiff_t]; ring
    have hqtB_odd : (q ^ t * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have hdx_odd : (d * x (t + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd, (hx.1 (t + 1) htL).2]
    have hu_lt : u t < a - qShiftSum u t := by simp only [qShiftSum] at hUt1; omega
    obtain ⟨_, hdiff_t1⟩ := two_orbit_one_step_lock hqodd hqtB_odd hdx_odd (hy.1 (t + 1) htL).2 hu_lt habs_step
    have hsub : a - qShiftSum u t - u t = a - qShiftSum u (t + 1) := by simp only [qShiftSum]; omega
    have hqpow : q * (q ^ t * B₀) = q ^ (t + 1) * B₀ := by rw [pow_succ']; ring
    have hcast : ((d * x (t + 1) : ℕ) : ℤ) = (d : ℤ) * (x (t + 1) : ℤ) := by push_cast; rfl
    rw [hsub, hqpow, hcast] at hdiff_t1
    have hodd_rhs : (q ^ (t + 1) * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have htv_eq : twoVal ((d * x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = a - qShiftSum u (t + 1) := by
      have h1 := twoVal_unique hodd_rhs hdiff_t1.symm
      exact h1.1
    have hne_t1 : d * x (t + 1) ≠ y (t + 1) := by
      intro heq
      have h0 : ((d * x (t + 1) : ℤ) - (y (t + 1) : ℤ)).natAbs = 0 := by
        have : (d : ℤ) * (x (t + 1) : ℤ) = (y (t + 1) : ℤ) := by exact_mod_cast heq
        rw [this]; simp
      rw [h0] at hdiff_t1
      have hpos : 0 < 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos hqpos) hBpos)
      omega
    exact ⟨hdiff_t1, htv_eq, hne_t1⟩

private theorem two_orbit_rational_minus_prefix_lock {q L d : ℕ} {x v y u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hx : PosQSyrChain q x v L) (hy : RationalQMinusPreChain q L d y u) :
    let a := twoVal (d * x 0 + y 0)
    let B₀ := stripTwos (d * x 0 + y 0)
    ∀ t ≤ L, qShiftSum u t < a →
      d * x t + y t = 2 ^ (a - qShiftSum u t) * (q ^ t * B₀) ∧
      twoVal (d * x t + y t) = a - qShiftSum u t := by
  have hsum_pos : 0 < d * x 0 + y 0 := by have := (hy.1 0 (Nat.zero_le L)).1; omega
  obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hsum_pos
  set a := twoVal (d * x 0 + y 0)
  set B₀ := stripTwos (d * x 0 + y 0)
  change 2 ^ a * B₀ = d * x 0 + y 0 at hpm
  have hqpos : 0 < q := by omega
  dsimp only
  intro t; induction t with
  | zero =>
    intro _ _
    refine ⟨by simpa [qShiftSum] using hpm.symm, by simp [qShiftSum, a]⟩
  | succ t ih =>
    intro htL hUt1
    have hUt : qShiftSum u t < a := by
      have := qShiftSum_mono_loc u (show t ≤ t + 1 by omega); omega
    obtain ⟨hsum_t, _⟩ := ih (by omega) hUt
    obtain ⟨_, hd_lt, hstep_y⟩ := hy.2 t (by omega)
    have hstep_x := (hx.2 t (by omega)).2
    have hdx_step : 2 ^ v t * (d * x (t + 1)) = q * (d * x t) + d := by
      calc 2 ^ v t * (d * x (t + 1)) = d * (2 ^ v t * x (t + 1)) := by ring
        _ = d * (q * x t + 1) := by rw [hstep_x]
        _ = q * (d * x t) + d := by ring
    have hsum_step : 2 ^ v t * (d * x (t + 1)) + 2 ^ u t * y (t + 1) =
        2 ^ u t * (2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀)) := by
      have hcancel : (q * (d * x t) + d) + (q * y t - d) = q * (d * x t + y t) := by
        rw [Nat.mul_add]; omega
      have hexp : 2 ^ u t * 2 ^ (a - qShiftSum u (t + 1)) = 2 ^ (a - qShiftSum u t) := by
        rw [← pow_add]; congr 1; simp only [qShiftSum] at hUt1 ⊢; omega
      calc 2 ^ v t * (d * x (t + 1)) + 2 ^ u t * y (t + 1)
          = (q * (d * x t) + d) + (q * y t - d) := by rw [hdx_step, hstep_y]
        _ = q * (d * x t + y t) := hcancel
        _ = q * (2 ^ (a - qShiftSum u t) * (q ^ t * B₀)) := by rw [hsum_t]
        _ = (2 ^ u t * 2 ^ (a - qShiftSum u (t + 1))) * (q ^ (t + 1) * B₀) := by rw [hexp, pow_succ']; ring
        _ = 2 ^ u t * (2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀)) := by ring
    have hlt_y : y (t + 1) < 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) := by
      have hpos_dx : 0 < 2 ^ v t * (d * x (t + 1)) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hdpos (hx.1 (t + 1) htL).1)
      have : 2 ^ u t * y (t + 1) < 2 ^ u t * (2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀)) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set target := 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) - y (t + 1)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      have hy_odd := (hy.1 (t + 1) htL).2
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - qShiftSum u (t + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hlt_y ⊢; omega
    have hdx_odd : (d * x (t + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd, (hx.1 (t + 1) htL).2]
    have hdx_eq : 2 ^ v t * (d * x (t + 1)) = 2 ^ u t * target := by
      dsimp only [target]; rw [Nat.mul_sub_left_distrib]; omega
    have h1 := twoVal_unique hdx_odd hdx_eq
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ u t * target = 2 ^ u t * target)
    have hdx_val : d * x (t + 1) = target := h1.2.symm.trans h2.2
    have hsum_t1 : d * x (t + 1) + y (t + 1) = 2 ^ (a - qShiftSum u (t + 1)) * (q ^ (t + 1) * B₀) := by
      rw [hdx_val]; dsimp only [target]; omega
    have hodd_rhs : (q ^ (t + 1) * B₀) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hqodd, hBodd]; simp
    have htv_eq : twoVal (d * x (t + 1) + y (t + 1)) = a - qShiftSum u (t + 1) := by
      have htv := twoVal_unique hodd_rhs hsum_t1.symm
      exact htv.1
    exact ⟨hsum_t1, htv_eq⟩

/-- **UNIVERSAL PRE-PERIODIC POSITIVE `ℤ_{(2)}` RATIONAL BASIN `2`-ADIC REPULSION LIFTING (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ L ≥ 0`, `∀ k ≥ 1`)**:
Lifts Wave 32's `universal_rational_cycle_two_adic_repulsion` from ANY positive rational `K₀`-cycle
`r 0 / d` (`RationalQCycle q K₀ d r w`, `S₀ > K₀`) to EVERY pre-periodic rational `y 0 / d` reaching
`r 0 / d` in `L` steps with total shift `W := qShiftSum u L` (`RationalQPlusPreChain q L d y u`, `y L = r 0`):
for EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`) and EVERY node `x j` with `d * x j ≠ y 0`:
**`2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀) < R ^ (S₀ - K₀) * 2 ^ ((W + S₀) * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ * q ^ (S₀ * k)`**! -/
theorem universal_preperiodic_positive_rational_basin_repulsion
    {q K₀ d R L k : ℕ} {r w y u x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hK₀ : 1 ≤ K₀) (hdodd : d % 2 = 1)
    (hrc : RationalQCycle q K₀ d r w) (hS₀_gt : K₀ < qShiftSum w K₀)
    (hR1 : 1 ≤ R) (hR : ∀ i < K₀, r i ≤ R)
    (hy : RationalQPlusPreChain q L d y u) (hy_end : y L = r 0)
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hne : d * x j ≠ y 0) :
    let S₀ := qShiftSum w K₀
    let W := qShiftSum u L
    let a := twoVal ((d * x j : ℤ) - (y 0 : ℤ)).natAbs
    2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀) <
      R ^ (S₀ - K₀) * 2 ^ ((W + S₀) * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ * q ^ (S₀ * k) := by
  set S₀ := qShiftSum w K₀
  set W := qShiftSum u L
  set a := twoVal ((d * x j : ℤ) - (y 0 : ℤ)).natAbs
  by_cases haW : a ≤ W
  · have h2a : (2 ^ a) ^ (S₀ - K₀) ≤ (2 ^ W) ^ (S₀ - K₀) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) haW) _
    have h2ltq : 2 ^ (S₀ * k) < q ^ (S₀ * k) :=
      Nat.pow_lt_pow_left (by omega) (by have := Nat.mul_pos (show 0 < S₀ by omega) hk; omega)
    have h1le : 1 ≤ R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hR1) (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))
    have hpowW : 2 ^ ((W + S₀) * (S₀ - K₀)) = (2 ^ W) ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    calc 2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀)
        ≤ 2 ^ (S₀ * k) * (2 ^ W) ^ (S₀ - K₀) := Nat.mul_le_mul_left _ h2a
      _ < q ^ (S₀ * k) * (2 ^ W) ^ (S₀ - K₀) := Nat.mul_lt_mul_of_pos_right h2ltq (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ ≤ q ^ (S₀ * k) * ((2 ^ W) ^ (S₀ - K₀) * (R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h1le)
      _ = R ^ (S₀ - K₀) * 2 ^ ((W + S₀) * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ * q ^ (S₀ * k) := by
          rw [hpowW]; ring
  · have hW_lt : W < a := by omega
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrChain q xper vper L := posQSyrChain_periodic_extend hk hchain hcyc L
    have hxper0 : xper 0 = x j := by
      dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
    have hlock := two_orbit_rational_plus_prefix_lock hqodd hdodd hch_per hy (by rw [hxper0]; exact hne) L le_rfl
      (by rw [hxper0]; exact hW_lt)
    rw [hxper0, hy_end] at hlock
    set idx := (j' + L) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hne_end : d * x idx ≠ r 0 := hlock.2.2
    have htv_eq : twoVal ((d * x idx : ℤ) - (r 0 : ℤ)).natAbs = a - W := hlock.2.1
    have hrep := universal_rational_cycle_two_adic_repulsion hq hqodd hK₀ hdodd hrc hS₀_gt hR1 hR
      hk hchain hcyc (le_of_lt hidx_lt) hne_end
    dsimp only at hrep
    rw [htv_eq] at hrep
    have hpow_a : (2 ^ a) ^ (S₀ - K₀) = (2 ^ (a - W)) ^ (S₀ - K₀) * (2 ^ W) ^ (S₀ - K₀) := by
      rw [← Nat.mul_pow, ← pow_add]; congr 2; omega
    have hpowW : 2 ^ ((W + S₀) * (S₀ - K₀)) = (2 ^ W) ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    calc 2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀)
        = (2 ^ (S₀ * k) * (2 ^ (a - W)) ^ (S₀ - K₀)) * (2 ^ W) ^ (S₀ - K₀) := by rw [hpow_a]; ring
      _ < (R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ * q ^ (S₀ * k)) * (2 ^ W) ^ (S₀ - K₀) :=
          Nat.mul_lt_mul_of_pos_right hrep (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = R ^ (S₀ - K₀) * 2 ^ ((W + S₀) * (S₀ - K₀)) * (r 0 + d + 1) ^ S₀ * q ^ (S₀ * k) := by
          rw [hpowW]; ring

/-- **UNIVERSAL PRE-PERIODIC NEGATIVE `ℤ_{(2)}` RATIONAL BASIN `2`-ADIC REPULSION LIFTING (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ L ≥ 0`, `∀ k ≥ 1`)**:
Lifts Wave 33's `universal_negative_rational_cycle_two_adic_repulsion` from ANY negative rational
`K₀`-cycle `-r 0 / d` (`RationalQMinusCycle q K₀ d r w`) to EVERY pre-periodic negative rational
`-y 0 / d` reaching `-r 0 / d` in `L` steps with total shift `W := qShiftSum u L`:
1. **Exact ZERO-EXTRA-CONSTANT bound when `K₀ ∣ k`**: **`K₀ * twoVal (d * x j + y 0) ≤ K₀ * W + S₀ * k`**,
2. **Universal ALL-`k` bound**: **`2 ^ (K₀ * twoVal (d * x j + y 0)) ≤ R ^ K₀ * 2 ^ (K₀ * (W + S₀)) * 2 ^ (S₀ * k)`**! -/
theorem universal_preperiodic_negative_rational_basin_repulsion
    {q K₀ d R L k : ℕ} {r w y u x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hK₀ : 1 ≤ K₀) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w)
    (hR1 : 1 ≤ R) (hR : ∀ i < K₀, r i ≤ R)
    (hy : RationalQMinusPreChain q L d y u) (hy_end : y L = r 0)
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    let S₀ := qShiftSum w K₀
    let W := qShiftSum u L
    let a := twoVal (d * x j + y 0)
    (K₀ ∣ k → K₀ * a ≤ K₀ * W + S₀ * k) ∧
    2 ^ (K₀ * a) ≤ R ^ K₀ * 2 ^ (K₀ * (W + S₀)) * 2 ^ (S₀ * k) := by
  set S₀ := qShiftSum w K₀
  set W := qShiftSum u L
  set a := twoVal (d * x j + y 0)
  by_cases haW : a ≤ W
  · refine ⟨fun _ => ?_, ?_⟩
    · have h1 : K₀ * a ≤ K₀ * W := Nat.mul_le_mul_left K₀ haW
      omega
    · have h1 : 2 ^ (K₀ * a) ≤ 2 ^ (K₀ * (W + S₀)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K₀ (by omega))
      calc 2 ^ (K₀ * a) ≤ 2 ^ (K₀ * (W + S₀)) := h1
        _ ≤ R ^ K₀ * 2 ^ (K₀ * (W + S₀)) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hR1)
        _ ≤ R ^ K₀ * 2 ^ (K₀ * (W + S₀)) * 2 ^ (S₀ * k) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  · have hW_lt : W < a := by omega
    set j' := j % k
    have hj'_lt : j' < k := Nat.mod_lt j (by omega)
    have hxj_eq : x j' = x j := by
      by_cases h : j = k
      · subst h; simp [j', hcyc]
      · simp [j', Nat.mod_eq_of_lt (by omega : j < k)]
    set xper := fun n => x ((j' + n) % k)
    set vper := fun n => v ((j' + n) % k)
    have hch_per : PosQSyrChain q xper vper L := posQSyrChain_periodic_extend hk hchain hcyc L
    have hxper0 : xper 0 = x j := by
      dsimp only [xper]; rw [add_zero, Nat.mod_eq_of_lt hj'_lt]; exact hxj_eq
    have hlock := two_orbit_rational_minus_prefix_lock hqodd hdpos hdodd hch_per hy L le_rfl
      (by rw [hxper0]; exact hW_lt)
    rw [hxper0, hy_end] at hlock
    set idx := (j' + L) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have htv_eq : twoVal (d * x idx + r 0) = a - W := hlock.2
    have hrep := universal_negative_rational_cycle_two_adic_repulsion hqodd hK₀ hdpos hdodd hrc hR1 hR
      hk hchain hcyc (le_of_lt hidx_lt)
    dsimp only at hrep
    rw [htv_eq] at hrep
    refine ⟨fun hdiv => ?_, ?_⟩
    · have h1 := hrep.1 hdiv
      have hmul : K₀ * a = K₀ * (a - W) + K₀ * W := by rw [← Nat.mul_add]; congr 1; omega
      dsimp only [S₀] at *; omega
    · have h2 := hrep.2
      have hpow_a : 2 ^ (K₀ * a) = 2 ^ (K₀ * (a - W)) * 2 ^ (K₀ * W) := by
        rw [← pow_add, ← Nat.mul_add]; congr 2; omega
      have hpowWS : 2 ^ (K₀ * (W + S₀)) = 2 ^ (K₀ * S₀) * 2 ^ (K₀ * W) := by
        rw [← pow_add]; congr 1; ring
      calc 2 ^ (K₀ * a) = 2 ^ (K₀ * (a - W)) * 2 ^ (K₀ * W) := hpow_a
        _ ≤ (R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) * 2 ^ (K₀ * W) := Nat.mul_le_mul_right _ h2
        _ = R ^ K₀ * 2 ^ (K₀ * (W + S₀)) * 2 ^ (S₀ * k) := by rw [hpowWS]; ring

/-- **HEADLINE `3x + 1` NEGATIVE `-1`-BASIN PREIMAGE REPULSION (`-3 → -1` & `-11 → -1`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
On EVERY positive `k`-step `3x + 1` cycle (`∀ k ≥ 1`), at EVERY node `x j`:
1. **`twoVal (x j + 3) ≤ k + 3`** (from `-3 → -1` in `1` step, `W = 3`),
2. **`twoVal (x j + 11) ≤ k + 5`** (from `-11 → -1` in `1` step, `W = 5`)! -/
theorem collatz_cycle_repulsion_from_neg_three_and_neg_eleven {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    twoVal (x j + 3) ≤ k + 3 ∧ twoVal (x j + 11) ≤ k + 5 := by
  have hrc : RationalQMinusCycle 3 1 1 (fun _ => 1) (fun _ => 1) :=
    ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨le_rfl, by dsimp only; omega, rfl⟩⟩
  have hS : qShiftSum (fun _ => 1) 1 = 1 := by simp [qShiftSum]
  refine ⟨?_, ?_⟩
  · let y3 : ℕ → ℕ := fun i => if i = 0 then 3 else 1
    let u3 : ℕ → ℕ := fun _ => 3
    have hy3 : RationalQMinusPreChain 3 1 1 y3 u3 := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · have : i = 0 := by omega
        subst this; decide
    have h := (universal_preperiodic_negative_rational_basin_repulsion (by decide) (by decide : 1 ≤ 1)
      (by decide) (by decide) hrc (R := 1) (by decide) (fun _ _ => le_rfl) hy3 rfl hk hchain hcyc hj).1 (one_dvd k)
    have hW : qShiftSum u3 1 = 3 := by simp [qShiftSum, u3]
    simp only [y3, ↓reduceIte, one_mul] at h; rw [hS, hW] at h; omega
  · let y11 : ℕ → ℕ := fun i => if i = 0 then 11 else 1
    let u11 : ℕ → ℕ := fun _ => 5
    have hy11 : RationalQMinusPreChain 3 1 1 y11 u11 := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · have : i = 0 := by omega
        subst this; decide
    have h := (universal_preperiodic_negative_rational_basin_repulsion (by decide) (by decide : 1 ≤ 1)
      (by decide) (by decide) hrc (R := 1) (by decide) (fun _ _ => le_rfl) hy11 rfl hk hchain hcyc hj).1 (one_dvd k)
    have hW : qShiftSum u11 1 = 5 := by simp [qShiftSum, u11]
    simp only [y11, ↓reduceIte, one_mul] at h; rw [hS, hW] at h; omega

end PreperiodicBasinLiftingTheory

/-! ## §4. Mandatory Triple Falsification & Exact Ultrametric Verification -/

section TripleFalsificationAndUltrametricChecks

/-- **Falsification 1 (EXACT Ultrametric Identity Across ALL 5 Genuine Positive Integral Cycles!)**:
Verifies `twoVal |x i - x j| == V_t + min(v t, u t) < S` on EVERY genuine positive cycle:
1. `3x - 1 {5, 7}` (`k = 2, S = 3`): `twoVal (7 - 5) = 1 == 0 + min 1 2 < 3`,
2. `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`k = 7, S = 11`): `twoVal (41 - 25) = 4 == 2 + min 2 4 < 11`,
3. `5x + 1 {1, 3}` (`k = 2, S = 5`): `twoVal (3 - 1) = 1 == 0 + min 1 4 < 5`,
4. `5x + 1 {13, 33, 83}` (`k = 3, S = 7`): `twoVal (33 - 13) = 2 == 1 + min 1 5 < 7`,
5. `5x + 1 {17, 43, 27}` (`k = 3, S = 7`): `twoVal (43 - 27) = 4 == 3 + min 3 1 < 7`! -/
theorem falsification_exact_ultrametric_on_all_five_genuine_cycles :
    (syracuseMinusIter 2 5 = 5 ∧ twoVal (7 - 5) = 0 + min 1 2) ∧
    (syracuseMinusIter 7 17 = 17 ∧ twoVal (41 - 25) = (1 + 1) + min 2 4) ∧
    (syracuseFiveIter 2 1 = 1 ∧ twoVal (3 - 1) = 0 + min 1 4) ∧
    (syracuseFiveIter 3 13 = 13 ∧ twoVal (33 - 13) = 1 + min 1 5) ∧
    (syracuseFiveIter 3 17 = 17 ∧ twoVal (43 - 27) = 3 + min 3 1) := by
  decide

/-- **Falsification 2 (`3x - 1` Separation from `3x + 1` Basin Bounds & `5x + 1` Check)**:
In `3x - 1 {5, 7}` (`k = 2`), node `5` IS LITERALLY IN `B_3(1)` (`5 → 1` in `3x + 1`!), breaking
`collatz_cycle_disjoint_from_one_basin` (`x j ≠ 5`), while `7` breaks `3x + 1`'s `twoVal (x + 1) ≤ k`
(`3 > 2`) and `5` satisfies `twoVal (5 + 3) = 3 ≤ 5 = k + 3`! -/
theorem falsification_three_x_minus_one_hits_one_basin_node_five :
    syracuseMinusIter 2 5 = 5 ∧
    syr3Iter 1 5 = 1 ∧
    twoVal (7 + 1) = 3 ∧
    twoVal (5 + 3) = 3 ∧
    syracuseFiveIter 3 13 = 13 ∧
    2 * 2 ^ twoVal (33 - 13) < 6 ^ 3 := by
  decide

/-- **Falsification 3 (Rational `ℤ_{(2)}` `4`-Cycle `(3, 4, 4, 4)` Attaining `twoVal = 11 = S - 4`!)**:
Certifies the genuine positive `ℤ_{(2)}` rational `4`-cycle `RationalQCycle 3 4 32687 r w` with
shifts `(3, 4, 4, 4)` (`S = 15`), `r = [2531, 5035, 2987, 2603]`, where **`r 1 - r 2 = 2048 = 2 ^ 11`**,
attaining `twoVal (r 1 - r 2) = 11 = 4 + 4 + min 4 3 = S - 4` (`11 / 15 > 0.733`), showing `S - 1`
cannot be sharpened to `c * S` for any `c < 1` uniformly on rational cycles! -/
theorem falsification_z2_rational_four_cycle_ultrametric_sharpness :
    let r : ℕ → ℕ := fun i => match i % 4 with | 0 => 2531 | 1 => 5035 | 2 => 2987 | _ => 2603
    let w : ℕ → ℕ := fun i => if i % 4 = 0 then 3 else 4
    RationalQCycle 3 4 32687 r w ∧
    qShiftSum w 4 = 15 ∧
    r 1 - r 2 = 2 ^ 11 ∧
    twoVal (r 1 - r 2) = 11 := by
  refine ⟨⟨?_, by decide, ?_⟩, by decide, by decide, by decide⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

end TripleFalsificationAndUltrametricChecks

end UniversalTwoAdicUltrametricAndBasinLifting

end
