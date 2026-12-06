module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Phase 25 Pillar 2 Wave 7: ALL-`d`, ALL-`m` Cyclotomic Equi-Sloped Block Cycles (`K = d · m`),
# Arbitrary-`v` & `{1, 2}` Hyperbolic Obstructions, Mod-`3` / Mod-`4` Dichotomies, &
# Doubled-Modulus Common-Prefix `2`-Adic Rigidity (ZERO Sieves, ZERO Baker, ZERO Necklaces, ZERO PNT!)

This module develops the complete pure-algebraic theory of `d`-fold equi-sloped (balanced-block)
odd `3x + 1` cycles (`K = d · m`, `S = d · r`, every `m`-step block having equal valuation sum `r`),
generalizing Report JC `[JC2B]` (`d = 2`, four finite `{1, 2}` pairs) to ALL `d ≥ 2`, ALL `m ≥ 1`,
ALL `r ≥ 1`, and ARBITRARY unbounded valuations `v_j ≥ 1`:

1. **§1. Exact ALL-`d`, ALL-`m` Cyclotomic Equi-Sloped Block Identity**:
   - `cyclotomic_balanced_block_sum_and_diff_identities`: cancelling `(2^r - 3^m) > 0` yields BOTH
     `(2^r - 3^m) * ∑ x_{i m} = ∑ W_i` AND the exact cyclotomic difference identity
     `P_d(2^r, 3^m) * (x_m - x_0) = ∑_{j < d-1} 3^{m(d-2-j)} 2^{r j} (W_0 - W_{j+1})`.
   - `cyclotomic_balanced_block_spread_floor`: rotating to the minimum-weight block forces
     `2 * P_d(2^r, 3^m) ≤ (W_max - W_min) * P_{d-1}(2^r, 3^m)` AND the universal ALL-`d` spread
     floor **`2 * 2^r < W_max - W_min`** (`∀ d ≥ 2, m ≥ 1, r ≥ 1`!), plus at `d = 2`:
     `2 * (2^r + 3^m) ≤ |W_0 - W_1|` and `(2^r + 3^m) ∣ (W_0 - W_1)`.
2. **§2. ZERO-Restriction Arbitrary-`v` (`∀ v_j ≥ 1`) Exclusions for ALL `d ≥ 2, r ≥ 1`**:
   - `blockWeight_arbitrary_v_sandwich`: sharp global bounds
     `3^m - 2^m ≤ W ≤ 3^{m-1} + 2^{r - m + 1} (3^{m-1} - 2^{m-1})`.
   - `no_primitive_all_d_balanced_block_m_le_three_arbitrary_v`: **100% IMPOSSIBLE** for EVERY
     `d ≥ 2`, EVERY `r ≥ 1`, and ARBITRARY `v_j ≥ 1` whenever **`m ∈ {1, 2, 3}`** (`K = d, 2d, 3d`)!
   - `no_primitive_balanced_half_arbitrary_v_m4_and_m5`: at `d = 2` with ARBITRARY `v_j ≥ 1`,
     kills `(m = 4, r ∈ {7, 8, 9})` (`K = 8, S ∈ {14, 16, 18}`) AND `(m = 5, r = 8)` (`K = 10, S = 16`)!
3. **§3. Exact `{1, 2}`-Block Weight Sandwich, ALL-`d` Kills Through `m ≤ 7`, & Infinite Hyperbolic Laws**:
   - `blockWeight_one_two_exact_sandwich`: 10-line direct induction proving exact bounds
     `3^m + 2^r - 2 · 2^a 3^b ≤ W ≤ 2 · 3^a 4^b - 3^m - 2^r` (`a = 2m - r, b = r - m`) and exact
     spread **`W_max^{1,2} - W_min^{1,2} = 2 · (3^a - 2^a) · (4^b - 3^b)`** (automatically active
     whenever `3 * x_max < 8 * x_min` via `amp_lt_eight_thirds_implies_val_le_two`).
   - `all_d_one_two_balanced_block_hyperbolic_obstruction_and_m_le_seven`: proves
     `2^a · 4^b < (3^a - 2^a)(4^b - 3^b)` for EVERY `d ≥ 2`, killing ALL `a ≤ 1`, ALL `b ≤ 1`,
     AND **ALL SEVEN BLOCK LENGTHS `m ∈ {1, 2, 3, 4, 5, 6, 7}`** for EVERY `d ≥ 2` and EVERY `r`!
   - `balanced_half_one_two_hyperbolic_obstruction`: at `d = 2`, proves
     `2 (2^a 4^b + 3^a 3^b) ≤ 3^a 4^b + 2^a 3^b`, forcing `2 ≤ a`, `3 ≤ b`, `a = 2 → 10 ≤ b`, and
     `b = 3 → 6 ≤ a`!
4. **§4. Mod-`3` / Mod-`4` Dichotomies & Doubled-Modulus Common-Prefix `2`-Adic Rigidity (`∀ m ≥ 1`)**:
   - `balanced_half_mod_three_parity_dichotomy`: for ALL `m ≥ 1` and ARBITRARY `v_j ≥ 1`,
     same end-valuation parity (`v_{m-1} % 2 = v_{2m-1} % 2`) forces **`6 ∣ (x_m - x_0)`** and
     `6 * (2^r + 3^m) ≤ |W_0 - W_1|` (killing ALL `{1, 2}` balanced halves with **`m ≤ 12, K ≤ 24`**!),
     while opposite end-valuation parity forces **`6 ∣ (x_m + x_0)`** and `6 * (2^r - 3^m) ∣ (W_0 + W_1)`!
   - `balanced_half_common_prefix_two_adic_rigidity`: if the two halves share a common prefix of
     `t ≤ m` valuations with sum `s_t`, then **`2^{s_t + 1} ∣ (x_m - x_0)`**, forcing BOTH:
     * **Arbitrary-`v` prefix ceiling (`∀ m ≥ 1`)**: **`2^{s_t + m} < 3^{m - 1}`** (so `m = 4 ⇒ v_0 ≠ v_4`!),
     * **`{1, 2}` prefix ceiling (`∀ m ≥ 1`)**: **`2^{s_t + a} < 3^a`** (and `x_0 ≡ x_m (mod 4)` kills
       ALL `{1, 2}` balanced halves with **`m ≤ 10, K ≤ 20`**!).
5. **§5. Mandatory Double Brutal Falsification**:
   - SIX explicit primitive positive `ℤ_{(2)}` balanced-block `3x + 1` rational cycles across
     `(d=2, m=3)`, `(d=3, m=2)`, `(d=4, m=3)`, `(d=2, m=4, s_t=1 & 6|diff)`, `(d=2, m=5, {1,2} & 6|diff)`,
     and `(d=2, m=7, {1,2} & 12|diff)`, PLUS `3x - 1` `{5, 7}` & `{17..91}`!
-/

@[expose] public section

namespace CyclotomicBalancedBlockCyclesPrefixRigidityAndModThreeFourAllDAllMZeroPNT

open scoped BigOperators

/-!
## §0. Standalone Syracuse Orbit Core, Block Sums & Affine Block Weights
-/

section OrbitAndBlockCore

/-- `2`-adic valuation at step `j` of the accelerated Syracuse orbit from `n₀`. -/
def orbitVal (n₀ j : ℕ) : ℕ := twoVal (3 * syracuseIter j n₀ + 1)

/-- Cumulative sum of `2`-adic valuations over the first `K` odd steps. -/
def orbitSumVal (n₀ K : ℕ) : ℕ := ∑ j ∈ Finset.range K, orbitVal n₀ j

/-- Valuation sum across the `m`-step block starting at index `i`. -/
def blockSum (n₀ i m : ℕ) : ℕ := ∑ j ∈ Finset.range m, orbitVal n₀ (i + j)

/-- Exact affine block weight `W(i, m) = ∑_{j < m} 3^{m - 1 - j} * 2^{blockSum n₀ i j}`. -/
def blockWeight (n₀ i m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ (blockSum n₀ i j)

/-- Homogeneous cyclotomic polynomial `P_d(X, Y) = ∑_{j < d} X^{d - 1 - j} * Y^j`. -/
def cycPoly (d X Y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, X ^ (d - 1 - j) * Y ^ j

private theorem stripTwos_pos {n : ℕ} (hn : 0 < n) : 0 < stripTwos n := by
  have h := twoVal_mul_stripTwos n
  by_contra h0
  have hzero : stripTwos n = 0 := by omega
  rw [hzero, mul_zero] at h
  omega

theorem orbit_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : Odd (syracuseIter j n₀) := by
  induction j with
  | zero => simpa [syracuseIter_zero] using hodd
  | succ j ih =>
    rw [syracuseIter_succ']
    exact Nat.odd_iff.mpr (stripTwos_mod_two (by omega))

theorem orbitVal_pos {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : 1 ≤ orbitVal n₀ j := by
  rcases orbit_odd hodd j with ⟨m, hm⟩
  unfold orbitVal
  rw [hm, twoVal_even (by omega) (by omega)]
  omega

private theorem nat_prod_pos (f : ℕ → ℕ) :
    ∀ n, (∀ j < n, 0 < f j) → 0 < ∏ j ∈ Finset.range n, f j := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h; rw [Finset.prod_range_succ]
    exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h n (by omega))

private theorem nat_prod_lt_prod (f g : ℕ → ℕ) :
    ∀ n, 1 ≤ n → (∀ j < n, 0 < g j) → (∀ j < n, f j < g j) →
      ∏ j ∈ Finset.range n, f j < ∏ j ∈ Finset.range n, g j := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hpos hlt
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    cases n with
    | zero => simpa using hlt 0 (by omega)
    | succ m =>
      have h1 := ih (by omega) (fun j hj => hpos j (by omega)) (fun j hj => hlt j (by omega))
      have h2 := hlt (m + 1) (by omega)
      have h3 : 0 < ∏ j ∈ Finset.range (m + 1), g j := nat_prod_pos g (m + 1) (fun j hj => hpos j (by omega))
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left h2 h3)

theorem orbit_prod_identity {n₀ : ℕ} (K : ℕ) :
    2 ^ orbitSumVal n₀ K * ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) := by
  induction K with
  | zero => simp [orbitSumVal]
  | succ K ih =>
    have hsum : orbitSumVal n₀ (K + 1) = orbitSumVal n₀ K + orbitVal n₀ K := by
      unfold orbitSumVal; rw [Finset.sum_range_succ]
    rw [hsum, pow_add, Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : 2 ^ orbitVal n₀ K * syracuseIter (K + 1) n₀ = 3 * syracuseIter K n₀ + 1 := by
      rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter K n₀ + 1)
    calc 2 ^ orbitSumVal n₀ K * 2 ^ orbitVal n₀ K *
          ((∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) * syracuseIter (K + 1) n₀)
        = (2 ^ orbitSumVal n₀ K * ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) *
          (2 ^ orbitVal n₀ K * syracuseIter (K + 1) n₀) := by ring
      _ = (∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1)) * (3 * syracuseIter K n₀ + 1) := by
          rw [ih, hstep]

private theorem prod_shift_cycle {n₀ K : ℕ} (hcyc : syracuseIter K n₀ = n₀) :
    ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.prod_range_succ, hcyc, Finset.prod_range_succ', syracuseIter_zero, mul_comm]

theorem cycle_three_pow_lt_two_pow_sum {n₀ K : ℕ} (hn : 0 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) :
    3 ^ K < 2 ^ orbitSumVal n₀ K := by
  have hid := orbit_prod_identity (n₀ := n₀) K
  rw [prod_shift_cycle hcyc] at hid
  set P := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hpos_j : ∀ j, 0 < syracuseIter j n₀ := by
    intro j; induction j with
    | zero => simpa [syracuseIter_zero] using hn
    | succ j ih => rw [syracuseIter_succ']; exact stripTwos_pos (by omega)
  have hPpos : 0 < P := nat_prod_pos (fun j => syracuseIter j n₀) K (fun j _ => hpos_j j)
  have hlt : ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀) <
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) :=
    nat_prod_lt_prod (fun j => 3 * syracuseIter j n₀) (fun j => 3 * syracuseIter j n₀ + 1)
      K hK (fun _ _ => by omega) (fun _ _ => by omega)
  have h3P : ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀) = 3 ^ K * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h3P, ← hid] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem blockSum_zero (n₀ i : ℕ) : blockSum n₀ i 0 = 0 := by simp [blockSum]

theorem blockSum_succ (n₀ i m : ℕ) :
    blockSum n₀ i (m + 1) = blockSum n₀ i m + orbitVal n₀ (i + m) := by
  unfold blockSum; rw [Finset.sum_range_succ]

theorem blockSum_succ_front (n₀ i m : ℕ) :
    blockSum n₀ i (m + 1) = orbitVal n₀ i + blockSum n₀ (i + 1) m := by
  unfold blockSum
  rw [Finset.sum_range_succ', add_comm, add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega])

theorem blockWeight_zero (n₀ i : ℕ) : blockWeight n₀ i 0 = 0 := by simp [blockWeight]

theorem blockWeight_succ (n₀ i m : ℕ) :
    blockWeight n₀ i (m + 1) = 3 * blockWeight n₀ i m + 2 ^ (blockSum n₀ i m) := by
  unfold blockWeight
  rw [Finset.sum_range_succ]
  have h0 : m + 1 - 1 - m = 0 := by omega
  rw [h0, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjm : j < m := Finset.mem_range.mp hj
  have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']; ring

theorem blockWeight_succ_front (n₀ i m : ℕ) :
    blockWeight n₀ i (m + 1) = 3 ^ m + 2 ^ (orbitVal n₀ i) * blockWeight n₀ (i + 1) m := by
  unfold blockWeight
  rw [Finset.sum_range_succ', blockSum_zero, pow_zero, mul_one,
      show m + 1 - 1 - 0 = m by omega, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjm : j < m := Finset.mem_range.mp hj
  rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega, blockSum_succ_front, pow_add]
  ring

/-- **Exact `m`-step affine orbit equation** starting from index `i`:
`2 ^ blockSum n₀ i m * syracuseIter (i + m) n₀ = 3 ^ m * syracuseIter i n₀ + blockWeight n₀ i m`. -/
theorem exact_block_affine_eq (n₀ i m : ℕ) :
    2 ^ blockSum n₀ i m * syracuseIter (i + m) n₀ =
      3 ^ m * syracuseIter i n₀ + blockWeight n₀ i m := by
  induction m with
  | zero => simp [blockSum_zero, blockWeight_zero]
  | succ m ih =>
    rw [blockSum_succ, blockWeight_succ, pow_add, show i + (m + 1) = (i + m) + 1 by omega]
    have hstep : 2 ^ orbitVal n₀ (i + m) * syracuseIter ((i + m) + 1) n₀ =
        3 * syracuseIter (i + m) n₀ + 1 := by
      rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter (i + m) n₀ + 1)
    calc 2 ^ blockSum n₀ i m * 2 ^ orbitVal n₀ (i + m) * syracuseIter ((i + m) + 1) n₀
        = 2 ^ blockSum n₀ i m * (2 ^ orbitVal n₀ (i + m) * syracuseIter ((i + m) + 1) n₀) := by ring
      _ = 2 ^ blockSum n₀ i m * (3 * syracuseIter (i + m) n₀ + 1) := by rw [hstep]
      _ = 3 * (2 ^ blockSum n₀ i m * syracuseIter (i + m) n₀) + 2 ^ blockSum n₀ i m := by ring
      _ = 3 * (3 ^ m * syracuseIter i n₀ + blockWeight n₀ i m) + 2 ^ blockSum n₀ i m := by rw [ih]
      _ = 3 ^ (m + 1) * syracuseIter i n₀ + (3 * blockWeight n₀ i m + 2 ^ blockSum n₀ i m) := by
          rw [pow_succ']; ring

/-- Periodicity shift for `syracuseIter`, `orbitVal`, `blockSum`, and `blockWeight`. -/
private theorem syracuseIter_add_apply (n₀ a b : ℕ) :
    syracuseIter (a + b) n₀ = syracuseIter b (syracuseIter a n₀) := by
  dsimp only [syracuseIter]
  rw [add_comm, Function.iterate_add_apply]

private theorem syracuseIter_mod_eq {n₀ K : ℕ} (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) :
    syracuseIter t n₀ = syracuseIter (t % K) n₀ := by
  have haux : ∀ q s, syracuseIter (K * q + s) n₀ = syracuseIter s n₀ := by
    intro q s; induction q with
    | zero => simp
    | succ q ih =>
      rw [show K * (q + 1) + s = (K * q + s) + K by ring]
      dsimp only [syracuseIter]
      rw [Function.iterate_add_apply]
      have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
      rw [hcyc']; exact ih
  conv_lhs => rw [← Nat.div_add_mod t K]
  exact haux (t / K) (t % K)

private theorem orbitVal_shift (n₀ a j : ℕ) :
    orbitVal (syracuseIter a n₀) j = orbitVal n₀ (a + j) := by
  unfold orbitVal; rw [syracuseIter_add_apply]

private theorem blockSum_shift (n₀ a i m : ℕ) :
    blockSum (syracuseIter a n₀) i m = blockSum n₀ (a + i) m := by
  unfold blockSum
  refine Finset.sum_congr rfl (fun j _ => by rw [orbitVal_shift, add_assoc])

private theorem blockWeight_shift (n₀ a i m : ℕ) :
    blockWeight (syracuseIter a n₀) i m = blockWeight n₀ (a + i) m := by
  unfold blockWeight
  refine Finset.sum_congr rfl (fun j _ => by rw [blockSum_shift])

private theorem blockSum_mod {n₀ K : ℕ} (hcyc : syracuseIter K n₀ = n₀) (i m : ℕ) :
    blockSum n₀ i m = blockSum n₀ (i % K) m := by
  unfold blockSum orbitVal
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hmod : (i + j) % K = (i % K + j) % K := by
    rw [Nat.add_mod i j K, Nat.add_mod (i % K) j K, Nat.mod_mod]
  rw [syracuseIter_mod_eq hcyc (i + j), syracuseIter_mod_eq hcyc (i % K + j), hmod]

private theorem blockWeight_mod {n₀ K : ℕ} (hcyc : syracuseIter K n₀ = n₀) (i m : ℕ) :
    blockWeight n₀ i m = blockWeight n₀ (i % K) m := by
  unfold blockWeight
  refine Finset.sum_congr rfl (fun j _ => by rw [blockSum_mod hcyc i j])

/-- Reversal identity `cycPoly k X Y = ∑_{j < k} Y^{k - 1 - j} * X^j`. -/
private theorem cycPoly_eq_rev (k X Y : ℕ) :
    cycPoly k X Y = ∑ j ∈ Finset.range k, Y ^ (k - 1 - j) * X ^ j := by
  induction k with
  | zero => simp [cycPoly]
  | succ k ih =>
    have h1 : cycPoly (k + 1) X Y = Y * cycPoly k X Y + X ^ k := by
      unfold cycPoly
      rw [Finset.sum_range_succ', show k + 1 - 1 - 0 = k by omega, pow_zero, mul_one, add_comm]
      have hterm : ∑ j ∈ Finset.range k, X ^ (k + 1 - 1 - (j + 1)) * Y ^ (j + 1) =
          Y * ∑ j ∈ Finset.range k, X ^ (k - 1 - j) * Y ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ']; ring
      rw [hterm, add_comm]
    rw [h1, ih, Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ']; ring

/-- Geometric identity `(X - Y) * cycPoly d X Y = X ^ d - Y ^ d` in `ℤ`. -/
theorem cycPoly_mul_sub_int (d X Y : ℕ) :
    ((X : ℤ) - (Y : ℤ)) * (cycPoly d X Y : ℤ) = (X : ℤ) ^ d - (Y : ℤ) ^ d := by
  induction d with
  | zero => simp [cycPoly]
  | succ d ih =>
    have hsplit : cycPoly (d + 1) X Y = X * cycPoly d X Y + Y ^ d := by
      unfold cycPoly
      rw [Finset.sum_range_succ, show d + 1 - 1 - d = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d := Finset.mem_range.mp hj
      rw [show d + 1 - 1 - j = (d - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hsplit]
    push_cast
    calc ((X : ℤ) - Y) * (X * cycPoly d X Y + Y ^ d)
        = X * (((X : ℤ) - Y) * cycPoly d X Y) + ((X : ℤ) - Y) * Y ^ d := by ring
      _ = X * ((X : ℤ) ^ d - Y ^ d) + ((X : ℤ) - Y) * Y ^ d := by rw [ih]
      _ = (X : ℤ) ^ (d + 1) - Y ^ (d + 1) := by rw [pow_succ', pow_succ']; ring

theorem cycPoly_succ (d X Y : ℕ) :
    cycPoly (d + 1) X Y = X * cycPoly d X Y + Y ^ d := by
  unfold cycPoly
  rw [Finset.sum_range_succ, show d + 1 - 1 - d = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjd : j < d := Finset.mem_range.mp hj
  rw [show d + 1 - 1 - j = (d - 1 - j) + 1 by omega, pow_succ']; ring

theorem cycPoly_pos {d X Y : ℕ} (hd : 1 ≤ d) (hY : 0 < Y) : 0 < cycPoly d X Y := by
  cases d with
  | zero => omega
  | succ d => rw [cycPoly_succ]; exact Nat.add_pos_right _ (Nat.pow_pos hY)

theorem cycPoly_gt_mul_pred {d X Y : ℕ} (hd : 2 ≤ d) (hY : 0 < Y) :
    X * cycPoly (d - 1) X Y < cycPoly d X Y := by
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_rhs => rw [hd_eq, cycPoly_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos hY)

end OrbitAndBlockCore

/-!
## §1. Exact ALL-`d`, ALL-`m` Cyclotomic Equi-Sloped Block Identity & Universal Spread Floor
-/

section CyclotomicBalancedBlocks

/-- Sum of `d` consecutive `m`-step blocks equals `orbitSumVal n₀ (d * m)`. -/
theorem orbitSumVal_mul_eq_sum_blocks (n₀ d m : ℕ) :
    orbitSumVal n₀ (d * m) = ∑ i ∈ Finset.range d, blockSum n₀ (i * m) m := by
  induction d with
  | zero => simp [orbitSumVal]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih, show (d + 1) * m = d * m + m by ring]
    unfold orbitSumVal blockSum
    rw [Finset.sum_range_add]

/-- Exact `k`-block telescoping equation when the first `k` blocks each have valuation sum `r`. -/
private theorem block_telescope_eq {n₀ m r : ℕ} :
    ∀ k, (∀ i < k, blockSum n₀ (i * m) m = r) →
      (2 ^ r) ^ k * syracuseIter (k * m) n₀ =
        (3 ^ m) ^ k * n₀ +
          ∑ j ∈ Finset.range k, (3 ^ m) ^ (k - 1 - j) * (2 ^ r) ^ j * blockWeight n₀ (j * m) m := by
  intro k
  induction k with
  | zero => intro _; simp [syracuseIter_zero]
  | succ k ih =>
    intro hbal
    have hprev := ih (fun i hi => hbal i (by omega))
    have hlast := exact_block_affine_eq n₀ (k * m) m
    rw [hbal k (by omega), show k * m + m = (k + 1) * m by ring] at hlast
    rw [pow_succ, mul_assoc, hlast, mul_add]
    calc (2 ^ r) ^ k * (3 ^ m * syracuseIter (k * m) n₀) + (2 ^ r) ^ k * blockWeight n₀ (k * m) m
        = 3 ^ m * ((2 ^ r) ^ k * syracuseIter (k * m) n₀) + (2 ^ r) ^ k * blockWeight n₀ (k * m) m := by ring
      _ = 3 ^ m * ((3 ^ m) ^ k * n₀ +
            ∑ j ∈ Finset.range k, (3 ^ m) ^ (k - 1 - j) * (2 ^ r) ^ j * blockWeight n₀ (j * m) m) +
            (2 ^ r) ^ k * blockWeight n₀ (k * m) m := by rw [hprev]
      _ = (3 ^ m) ^ (k + 1) * n₀ +
            ((3 ^ m) * (∑ j ∈ Finset.range k, (3 ^ m) ^ (k - 1 - j) * (2 ^ r) ^ j * blockWeight n₀ (j * m) m) +
              (2 ^ r) ^ k * blockWeight n₀ (k * m) m) := by rw [pow_succ']; ring
      _ = (3 ^ m) ^ (k + 1) * n₀ +
            ∑ j ∈ Finset.range (k + 1), (3 ^ m) ^ (k + 1 - 1 - j) * (2 ^ r) ^ j * blockWeight n₀ (j * m) m := by
          congr 1
          rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjk : j < k := Finset.mem_range.mp hj
          rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ']; ring

/-- **Theorem 1.1 (`cyclotomic_balanced_block_sum_and_diff_identities`) — Exact ALL-`d`, ALL-`m`
Cyclotomic Balanced-Block Identities**:
for ANY odd `3x + 1` cycle (`0 < n₀`, `d ≥ 2`, `m ≥ 1`, `syracuseIter (d * m) n₀ = n₀`) whose `d`
consecutive `m`-step blocks all have equal valuation sum `r`:
1. **`3 ^ m < 2 ^ r`**,
2. **Exact Sum Identity**: `(2 ^ r - 3 ^ m) * ∑_{i < d} x_{i m} = ∑_{i < d} W_i`,
3. **Exact Cyclotomic Difference Identity (`ℤ`)**: cancelling `(2 ^ r - 3 ^ m) > 0`,
   `(cycPoly d (2 ^ r) (3 ^ m) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) =
     ∑ j ∈ Finset.range (d - 1), ((3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j *
       ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ ((j + 1) * m) m : ℤ)))`! -/
theorem cyclotomic_balanced_block_sum_and_diff_identities {n₀ d m r : ℕ}
    (hn : 0 < n₀) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hbal : ∀ i < d, blockSum n₀ (i * m) m = r) :
    3 ^ m < 2 ^ r ∧
    (2 ^ r - 3 ^ m) * (∑ i ∈ Finset.range d, syracuseIter (i * m) n₀) =
      ∑ i ∈ Finset.range d, blockWeight n₀ (i * m) m ∧
    (cycPoly d (2 ^ r) (3 ^ m) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) =
      ∑ j ∈ Finset.range (d - 1),
        ((3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j *
          ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ ((j + 1) * m) m : ℤ))) := by
  set X := 2 ^ r
  set Y := 3 ^ m
  have hK : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
  -- 1. Prove `Y < X` from `3^(d*m) < 2^(d*r)`:
  have hYltX : Y < X := by
    have hsum : orbitSumVal n₀ (d * m) = d * r := by
      rw [orbitSumVal_mul_eq_sum_blocks]
      have hcongr : ∑ i ∈ Finset.range d, blockSum n₀ (i * m) m = ∑ _i ∈ Finset.range d, r :=
        Finset.sum_congr rfl (fun i hi => hbal i (Finset.mem_range.mp hi))
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h3lt := cycle_three_pow_lt_two_pow_sum hn hK hcyc
    rw [hsum, mul_comm d m, mul_comm d r, pow_mul, pow_mul] at h3lt
    by_contra hle
    have : X ^ d ≤ Y ^ d := Nat.pow_le_pow_left (by omega) d
    exact lt_irrefl _ (lt_of_lt_of_le h3lt this)
  -- 2. Sum identity:
  have hsum_id : (X - Y) * (∑ i ∈ Finset.range d, syracuseIter (i * m) n₀) =
      ∑ i ∈ Finset.range d, blockWeight n₀ (i * m) m := by
    have heach : ∀ i ∈ Finset.range d,
        X * syracuseIter ((i + 1) * m) n₀ = Y * syracuseIter (i * m) n₀ + blockWeight n₀ (i * m) m := by
      intro i hi
      have h := exact_block_affine_eq n₀ (i * m) m
      rw [hbal i (Finset.mem_range.mp hi), show i * m + m = (i + 1) * m by ring] at h
      exact h
    have htot := Finset.sum_congr rfl heach
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have hshift : ∑ i ∈ Finset.range d, syracuseIter ((i + 1) * m) n₀ =
        ∑ i ∈ Finset.range d, syracuseIter (i * m) n₀ := by
      cases d with
      | zero => omega
      | succ d' =>
        rw [Finset.sum_range_succ, hcyc, Finset.sum_range_succ', zero_mul, syracuseIter_zero, add_comm]
    rw [hshift] at htot
    rw [Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact htot)
  -- 3. Exact cyclotomic difference identity:
  have htel0 := block_telescope_eq d hbal
  rw [hcyc] at htel0
  -- Apply `block_telescope_eq` shifted by 1 block (`n₁ := syracuseIter m n₀`):
  set n₁ := syracuseIter m n₀
  have hcyc1 : syracuseIter (d * m) n₁ = n₁ := by
    change syracuseIter (d * m) (syracuseIter m n₀) = syracuseIter m n₀
    rw [← syracuseIter_add_apply, add_comm, syracuseIter_add_apply, hcyc]
  have hbal1 : ∀ i < d, blockSum n₁ (i * m) m = r := by
    intro i hi
    rw [blockSum_shift, show m + i * m = (i + 1) * m by ring]
    by_cases hlast : i + 1 < d
    · exact hbal (i + 1) hlast
    · have hid : i + 1 = d := by omega
      rw [hid, blockSum_mod hcyc (d * m) m, Nat.mod_self]
      simpa using hbal 0 (by omega)
  have htel1 := block_telescope_eq d hbal1
  rw [hcyc1] at htel1
  -- Rewrite shifted weights `blockWeight n₁ (j * m) m`:
  have hW1_eq : ∀ j < d - 1, blockWeight n₁ (j * m) m = blockWeight n₀ ((j + 1) * m) m := by
    intro j _
    rw [blockWeight_shift, show m + j * m = (j + 1) * m by ring]
  have hW1_last : blockWeight n₁ ((d - 1) * m) m = blockWeight n₀ 0 m := by
    rw [blockWeight_shift, show m + (d - 1) * m = d * m by
      have : 1 + (d - 1) = d := by omega
      calc m + (d - 1) * m = (1 + (d - 1)) * m := by ring
        _ = d * m := by rw [this]]
    rw [blockWeight_mod hcyc (d * m) m, Nat.mod_self]
  -- Convert `htel0` and `htel1` to `ℤ` and cancel `(X - Y) ≠ 0`:
  have hXY_ne : (X : ℤ) - (Y : ℤ) ≠ 0 := by omega
  have hdiff_id : (cycPoly d X Y : ℤ) * ((n₁ : ℤ) - (n₀ : ℤ)) =
      ∑ j ∈ Finset.range (d - 1),
        ((Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j *
          ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ ((j + 1) * m) m : ℤ))) := by
    apply mul_left_cancel₀ hXY_ne
    have hlhs : ((X : ℤ) - Y) * ((cycPoly d X Y : ℤ) * ((n₁ : ℤ) - n₀)) =
        ((X : ℤ) ^ d - Y ^ d) * n₁ - ((X : ℤ) ^ d - Y ^ d) * n₀ := by
      calc ((X : ℤ) - Y) * ((cycPoly d X Y : ℤ) * ((n₁ : ℤ) - n₀))
          = (((X : ℤ) - Y) * cycPoly d X Y) * ((n₁ : ℤ) - n₀) := by ring
        _ = ((X : ℤ) ^ d - Y ^ d) * ((n₁ : ℤ) - n₀) := by rw [cycPoly_mul_sub_int]
        _ = ((X : ℤ) ^ d - Y ^ d) * n₁ - ((X : ℤ) ^ d - Y ^ d) * n₀ := by ring
    have h0z : ((X : ℤ) ^ d - Y ^ d) * n₀ =
        ∑ j ∈ Finset.range d, (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₀ (j * m) m : ℤ) := by
      have h : ((X ^ d * n₀ : ℕ) : ℤ) =
          ((Y ^ d * n₀ + ∑ j ∈ Finset.range d, Y ^ (d - 1 - j) * X ^ j * blockWeight n₀ (j * m) m : ℕ) : ℤ) :=
        congrArg (Nat.cast (R := ℤ)) htel0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] at h
      linarith
    have h1z : ((X : ℤ) ^ d - Y ^ d) * n₁ =
        ∑ j ∈ Finset.range d, (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₁ (j * m) m : ℤ) := by
      have h : ((X ^ d * n₁ : ℕ) : ℤ) =
          ((Y ^ d * n₁ + ∑ j ∈ Finset.range d, Y ^ (d - 1 - j) * X ^ j * blockWeight n₁ (j * m) m : ℕ) : ℤ) :=
        congrArg (Nat.cast (R := ℤ)) htel1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] at h
      linarith
    have hd_eq : d = (d - 1) + 1 := by omega
    have hsum0_split :
        ∑ j ∈ Finset.range d, (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₀ (j * m) m : ℤ) =
        (Y : ℤ) ^ (d - 1) * (blockWeight n₀ 0 m : ℤ) +
        ∑ j ∈ Finset.range (d - 1), (Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ (j + 1) * (blockWeight n₀ ((j + 1) * m) m : ℤ) := by
      conv_lhs => rw [hd_eq, Finset.sum_range_succ']
      rw [show (d - 1) + 1 - 1 - 0 = d - 1 by omega, pow_zero, mul_one, zero_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d - 1 := Finset.mem_range.mp hj
      rw [show (d - 1) + 1 - 1 - (j + 1) = d - 2 - j by omega]
    have hsum1_split :
        ∑ j ∈ Finset.range d, (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₁ (j * m) m : ℤ) =
        (X : ℤ) ^ (d - 1) * (blockWeight n₀ 0 m : ℤ) +
        ∑ j ∈ Finset.range (d - 1), (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ) := by
      conv_lhs => rw [hd_eq, Finset.sum_range_succ]
      rw [show (d - 1) + 1 - 1 - (d - 1) = 0 by omega, pow_zero, one_mul, hW1_last, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d - 1 := Finset.mem_range.mp hj
      rw [show (d - 1) + 1 - 1 - j = d - 1 - j by omega, hW1_eq j hjd]
    -- Now expand `((X : ℤ) - Y) * RHS`:
    have hrhs_exp :
        ((X : ℤ) - Y) * ∑ j ∈ Finset.range (d - 1),
          ((Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j *
            ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ ((j + 1) * m) m : ℤ))) =
        (((X : ℤ) ^ (d - 1) - Y ^ (d - 1)) * (blockWeight n₀ 0 m : ℤ)) +
        ∑ j ∈ Finset.range (d - 1),
          ((Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ) -
           (Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ (j + 1) * (blockWeight n₀ ((j + 1) * m) m : ℤ)) := by
      have hsplit_sum :
          ∑ j ∈ Finset.range (d - 1),
            ((Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j *
              ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ ((j + 1) * m) m : ℤ))) =
          (cycPoly (d - 1) X Y : ℤ) * (blockWeight n₀ 0 m : ℤ) -
          ∑ j ∈ Finset.range (d - 1),
            ((Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ)) := by
        have hcyc_rev : (cycPoly (d - 1) X Y : ℤ) =
            ∑ j ∈ Finset.range (d - 1), (Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j := by
          rw [cycPoly_eq_rev (d - 1) X Y]
          simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjd : j < d - 1 := Finset.mem_range.mp hj
          rw [show d - 1 - 1 - j = d - 2 - j by omega]
        rw [hcyc_rev, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsplit_sum, mul_sub, ← mul_assoc, cycPoly_mul_sub_int, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d - 1 := Finset.mem_range.mp hj
      have hYpow : (Y : ℤ) * (Y : ℤ) ^ (d - 2 - j) = (Y : ℤ) ^ (d - 1 - j) := by
        rw [← pow_succ', show d - 2 - j + 1 = d - 1 - j by omega]
      have hXpow : (X : ℤ) * (X : ℤ) ^ j = (X : ℤ) ^ (j + 1) := by rw [pow_succ']
      calc -(((X : ℤ) - Y) * ((Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ)))
          = ((Y : ℤ) * (Y : ℤ) ^ (d - 2 - j)) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ) -
            (Y : ℤ) ^ (d - 2 - j) * ((X : ℤ) * (X : ℤ) ^ j) * (blockWeight n₀ ((j + 1) * m) m : ℤ) := by ring
        _ = (Y : ℤ) ^ (d - 1 - j) * (X : ℤ) ^ j * (blockWeight n₀ ((j + 1) * m) m : ℤ) -
            (Y : ℤ) ^ (d - 2 - j) * (X : ℤ) ^ (j + 1) * (blockWeight n₀ ((j + 1) * m) m : ℤ) := by
            rw [hYpow, hXpow]
    rw [hlhs, h1z, h0z, hsum1_split, hsum0_split, hrhs_exp, Finset.sum_sub_distrib]
    ring
  exact ⟨hYltX, hsum_id, hdiff_id⟩

/-- **Theorem 1.2 (`cyclotomic_balanced_block_spread_floor`) — Universal ALL-`d` Spread Floor**:
for ANY `m`-primitive odd `3x + 1` cycle (`1 < n₀`, `Odd n₀`, `d ≥ 2`, `m ≥ 1`,
`syracuseIter (d * m) n₀ = n₀`, `syracuseIter m n₀ ≠ n₀`) whose `d` blocks all have valuation sum `r`
and weights lying in `[W_min, W_max]`:
1. **`2 * cycPoly d (2 ^ r) (3 ^ m) ≤ (W_max - W_min) * cycPoly (d - 1) (2 ^ r) (3 ^ m)`**,
2. **Universal ALL-`d` Floor (`∀ d ≥ 2`)**: **`2 * 2 ^ r < W_max - W_min`**!
3. **Special `d = 2` (Balanced-Half) Law**: **`2 * (2 ^ r + 3 ^ m) ≤ W_max - W_min`**! -/
theorem cyclotomic_balanced_block_spread_floor {n₀ d m r W_min W_max : ℕ}
    (hodd : Odd n₀) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < d, blockSum n₀ (i * m) m = r)
    (hWbd : ∀ i < d, W_min ≤ blockWeight n₀ (i * m) m ∧ blockWeight n₀ (i * m) m ≤ W_max) :
    2 * cycPoly d (2 ^ r) (3 ^ m) ≤ (W_max - W_min) * cycPoly (d - 1) (2 ^ r) (3 ^ m) ∧
    2 * 2 ^ r < W_max - W_min := by
  have hK : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
  -- Pick `i₀ < d` minimizing `blockWeight n₀ (i * m) m`:
  set S := (Finset.range d).image (fun i => blockWeight n₀ (i * m) m)
  have hne : S.Nonempty := ⟨blockWeight n₀ 0 m, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
  rw [Finset.mem_range] at hi₀_mem
  -- Rotate to `n₁ := syracuseIter (i₀ * m) n₀`:
  set n₁ := syracuseIter (i₀ * m) n₀
  have hodd1 : Odd n₁ := orbit_odd hodd (i₀ * m)
  have hn1_pos : 0 < n₁ := by rcases hodd1 with ⟨k, hk⟩; omega
  have hcyc1 : syracuseIter (d * m) n₁ = n₁ := by
    change syracuseIter (d * m) (syracuseIter (i₀ * m) n₀) = syracuseIter (i₀ * m) n₀
    rw [← syracuseIter_add_apply, add_comm, syracuseIter_add_apply, hcyc]
  have hprim1 : syracuseIter m n₁ ≠ n₁ := by
    intro heq
    have hrep : ∀ k, syracuseIter (k * m) n₁ = n₁ := by
      intro k; induction k with
      | zero => simp [syracuseIter_zero]
      | succ k ih =>
        rw [show (k + 1) * m = k * m + m by ring, syracuseIter_add_apply, ih, heq]
    have hn0_eq : n₀ = n₁ := by
      have h1 := hrep (d - i₀)
      have h2 : syracuseIter ((d - i₀) * m) n₁ = syracuseIter (d * m) n₀ := by
        change syracuseIter ((d - i₀) * m) (syracuseIter (i₀ * m) n₀) = _
        rw [← syracuseIter_add_apply, ← add_mul, Nat.add_sub_of_le (by omega)]
      rw [h2, hcyc] at h1
      exact h1
    rw [← hn0_eq] at heq
    exact hprim heq
  have hbal1 : ∀ i < d, blockSum n₁ (i * m) m = r := by
    intro i _
    rw [blockSum_shift, ← add_mul, blockSum_mod hcyc ((i₀ + i) * m) m]
    have hmod : (i₀ + i) * m % (d * m) = ((i₀ + i) % d) * m := by
      rw [Nat.mul_mod_mul_right]
    rw [hmod]
    exact hbal ((i₀ + i) % d) (Nat.mod_lt _ (by omega))
  have hW1_eq : ∀ j < d, blockWeight n₁ (j * m) m = blockWeight n₀ (((i₀ + j) % d) * m) m := by
    intro j _
    rw [blockWeight_shift, ← add_mul, blockWeight_mod hcyc ((i₀ + j) * m) m, Nat.mul_mod_mul_right]
  have hW1_0 : blockWeight n₁ 0 m = blockWeight n₀ (i₀ * m) m := by
    simpa [zero_mul, Nat.mod_eq_of_lt hi₀_mem] using hW1_eq 0 (by omega)
  have hW1_min : ∀ j < d, blockWeight n₁ 0 m ≤ blockWeight n₁ (j * m) m := by
    intro j hj
    rw [hW1_0, hW1_eq j hj, hi₀_eq]
    exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨(i₀ + j) % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
  have hW1_gap : ∀ j < d, blockWeight n₁ (j * m) m - blockWeight n₁ 0 m ≤ W_max - W_min := by
    intro j hj
    have h0 := hWbd i₀ hi₀_mem
    have hj' := hWbd ((i₀ + j) % d) (Nat.mod_lt _ (by omega))
    rw [hW1_0, hW1_eq j hj]
    omega
  -- Apply Theorem 1.1 at `n₁`:
  have hdiff := (cyclotomic_balanced_block_sum_and_diff_identities hn1_pos hd hm hcyc1 hbal1).2.2
  -- Negate both sides so every RHS summand is `≥ 0`:
  have hneg : (cycPoly d (2 ^ r) (3 ^ m) : ℤ) * ((n₁ : ℤ) - (syracuseIter m n₁ : ℤ)) =
      ∑ j ∈ Finset.range (d - 1),
        ((3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j *
          ((blockWeight n₁ ((j + 1) * m) m : ℤ) - (blockWeight n₁ 0 m : ℤ))) := by
    have h := congrArg Neg.neg hdiff
    rw [← mul_neg, neg_sub, ← Finset.sum_neg_distrib] at h
    rw [h]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  have hrhs_nn : 0 ≤ ∑ j ∈ Finset.range (d - 1),
      ((3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j *
        ((blockWeight n₁ ((j + 1) * m) m : ℤ) - (blockWeight n₁ 0 m : ℤ))) := by
    apply Finset.sum_nonneg
    intro j hj
    have hjd : j < d - 1 := Finset.mem_range.mp hj
    have hle := hW1_min (j + 1) (by omega)
    have h1 : (0 : ℤ) ≤ (blockWeight n₁ ((j + 1) * m) m : ℤ) - (blockWeight n₁ 0 m : ℤ) := by omega
    positivity
  have hP_pos : (0 : ℤ) < (cycPoly d (2 ^ r) (3 ^ m) : ℤ) := by
    exact_mod_cast cycPoly_pos (by omega) (Nat.pow_pos (by decide))
  have hx_ge : (syracuseIter m n₁ : ℤ) ≤ (n₁ : ℤ) := by nlinarith
  have hx_odd_m : Odd (syracuseIter m n₁) := orbit_odd hodd1 m
  have hx_diff_ge2 : (2 : ℤ) ≤ (n₁ : ℤ) - (syracuseIter m n₁ : ℤ) := by
    rcases hodd1 with ⟨a, ha⟩
    rcases hx_odd_m with ⟨b, hb⟩
    omega
  have hrhs_le : ∑ j ∈ Finset.range (d - 1),
      ((3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j *
        ((blockWeight n₁ ((j + 1) * m) m : ℤ) - (blockWeight n₁ 0 m : ℤ))) ≤
      ((W_max - W_min : ℕ) : ℤ) * (cycPoly (d - 1) (2 ^ r) (3 ^ m) : ℤ) := by
    have hcyc_rev : (cycPoly (d - 1) (2 ^ r) (3 ^ m) : ℤ) =
        ∑ j ∈ Finset.range (d - 1), (3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j := by
      rw [cycPoly_eq_rev (d - 1) (2 ^ r) (3 ^ m)]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d - 1 := Finset.mem_range.mp hj
      rw [show d - 1 - 1 - j = d - 2 - j by omega]
    rw [hcyc_rev, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjd : j < d - 1 := Finset.mem_range.mp hj
    have hgap := hW1_gap (j + 1) (by omega)
    have hle := hW1_min (j + 1) (by omega)
    have hgapz : (blockWeight n₁ ((j + 1) * m) m : ℤ) - (blockWeight n₁ 0 m : ℤ) ≤ ((W_max - W_min : ℕ) : ℤ) := by
      omega
    have hcoeff_nn : (0 : ℤ) ≤ (3 ^ m : ℤ) ^ (d - 2 - j) * (2 ^ r : ℤ) ^ j := by positivity
    nlinarith
  have hmain_z : 2 * (cycPoly d (2 ^ r) (3 ^ m) : ℤ) ≤
      ((W_max - W_min : ℕ) : ℤ) * (cycPoly (d - 1) (2 ^ r) (3 ^ m) : ℤ) := by nlinarith
  have hmain : 2 * cycPoly d (2 ^ r) (3 ^ m) ≤ (W_max - W_min) * cycPoly (d - 1) (2 ^ r) (3 ^ m) := by
    exact_mod_cast hmain_z
  have hgt : 2 * 2 ^ r < W_max - W_min := by
    have hlt := cycPoly_gt_mul_pred (X := 2 ^ r) (Y := 3 ^ m) hd (Nat.pow_pos (by decide))
    have hmul : (2 * 2 ^ r) * cycPoly (d - 1) (2 ^ r) (3 ^ m) <
        (W_max - W_min) * cycPoly (d - 1) (2 ^ r) (3 ^ m) := by
      calc (2 * 2 ^ r) * cycPoly (d - 1) (2 ^ r) (3 ^ m)
          = 2 * (2 ^ r * cycPoly (d - 1) (2 ^ r) (3 ^ m)) := by ring
        _ < 2 * cycPoly d (2 ^ r) (3 ^ m) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
        _ ≤ (W_max - W_min) * cycPoly (d - 1) (2 ^ r) (3 ^ m) := hmain
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hmain, hgt⟩

end CyclotomicBalancedBlocks

/-!
## §2. ZERO-Restriction Arbitrary-`v` (`∀ v_j ≥ 1`) Exclusions for ALL `d ≥ 2, r ≥ 1`
-/

section ArbitraryVExclusions

private theorem geom_three_two_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, 3 ^ (m - 1 - j) * 2 ^ j = 3 ^ m - 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul]
    have hprev : ∑ j ∈ Finset.range m, 3 ^ (m + 1 - 1 - j) * 2 ^ j = 3 * (3 ^ m - 2 ^ m) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hprev]
    have hle : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    rw [Nat.mul_sub, show 3 * 3 ^ m = 3 ^ (m + 1) by rw [pow_succ']]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega

/-- **Lemma 2.1 (`blockWeight_arbitrary_v_sandwich`) — Sharp Global Arbitrary-`v` Weight Bounds**:
for ANY odd orbit `n₀`, ANY `i`, ANY `m ≥ 1`, and ANY positive valuations `v_j ≥ 1` with sum
`r = blockSum n₀ i m`:
- **`m ≤ r`**,
- **`3 ^ m - 2 ^ m ≤ blockWeight n₀ i m`**,
- **`blockWeight n₀ i m ≤ 3 ^ (m - 1) + 2 ^ (r - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1))`**! -/
theorem blockWeight_arbitrary_v_sandwich {n₀ : ℕ} (hodd : Odd n₀) (i m : ℕ) (hm : 1 ≤ m) :
    m ≤ blockSum n₀ i m ∧
    3 ^ m - 2 ^ m ≤ blockWeight n₀ i m ∧
    blockWeight n₀ i m ≤
      3 ^ (m - 1) + 2 ^ (blockSum n₀ i m - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) := by
  have hsum_ge : ∀ a k, k ≤ blockSum n₀ a k := by
    intro a k; induction k with
    | zero => simp [blockSum_zero]
    | succ k ih =>
      rw [blockSum_succ]
      have := orbitVal_pos hodd (a + k)
      omega
  have hsum_add : ∀ a k₁ k₂, blockSum n₀ a (k₁ + k₂) = blockSum n₀ a k₁ + blockSum n₀ (a + k₁) k₂ := by
    intro a k₁ k₂
    unfold blockSum
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => by rw [add_assoc])
  have hm_le : m ≤ blockSum n₀ i m := hsum_ge i m
  -- Lower bound: `j ≤ blockSum n₀ i j` term by term!
  have hlo : 3 ^ m - 2 ^ m ≤ blockWeight n₀ i m := by
    rw [← geom_three_two_sum m]
    unfold blockWeight
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hsum_ge i j))
  -- Upper bound: split off `j = 0` (`3^{m-1}`); for `j = k + 1` (`k < m - 1`), `blockSum n₀ i (k+1) ≤ r - m + 1 + k`!
  have hhi : blockWeight n₀ i m ≤
      3 ^ (m - 1) + 2 ^ (blockSum n₀ i m - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [show m' + 1 - 1 = m' by omega, ← geom_three_two_sum m', Finset.mul_sum]
      unfold blockWeight
      rw [Finset.sum_range_succ', blockSum_zero, pow_zero, mul_one,
          show m' + 1 - 1 - 0 = m' by omega, add_comm]
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k < m' := Finset.mem_range.mp hk
      have hrem : blockSum n₀ i (m' + 1) = blockSum n₀ i (k + 1) + blockSum n₀ (i + (k + 1)) (m' - k) := by
        rw [← hsum_add, show k + 1 + (m' - k) = m' + 1 by omega]
      have hrem_ge : m' - k ≤ blockSum n₀ (i + (k + 1)) (m' - k) := hsum_ge _ _
      have hexp_le : blockSum n₀ i (k + 1) ≤ (blockSum n₀ i (m' + 1) - (m' + 1) + 1) + k := by omega
      rw [show m' + 1 - 1 - (k + 1) = m' - 1 - k by omega]
      calc 3 ^ (m' - 1 - k) * 2 ^ blockSum n₀ i (k + 1)
          ≤ 3 ^ (m' - 1 - k) * 2 ^ ((blockSum n₀ i (m' + 1) - (m' + 1) + 1) + k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_le)
        _ = 2 ^ (blockSum n₀ i (m' + 1) - (m' + 1) + 1) * (3 ^ (m' - 1 - k) * 2 ^ k) := by
            rw [pow_add]; ring
  exact ⟨hm_le, hlo, hhi⟩

/-- **Theorem 2.1 (`no_primitive_all_d_balanced_block_m_le_three_arbitrary_v`) — ZERO-Restriction
Arbitrary-`v` Elimination for ALL `d ≥ 2`, ALL `r ≥ 1`, and `m ∈ {1, 2, 3}`**:
NO `m`-primitive odd `3x + 1` cycle (`1 < n₀`, `d ≥ 2`, `K = d * m`) with ARBITRARY unbounded
valuations `v_j ≥ 1` can have equal `m`-step block valuation sums `r` whenever **`m ≤ 3`**
(covering `K = d`, `K = 2d`, and `K = 3d` for EVERY `d ≥ 2` and EVERY `r`!)! -/
theorem no_primitive_all_d_balanced_block_m_le_three_arbitrary_v {n₀ d m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hd : 2 ≤ d) (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < d, blockSum n₀ (i * m) m = r) :
    False := by
  have hYltX := (cyclotomic_balanced_block_sum_and_diff_identities hn hd hm1 hcyc hbal).1
  have hWbd : ∀ i < d,
      3 ^ m - 2 ^ m ≤ blockWeight n₀ (i * m) m ∧
      blockWeight n₀ (i * m) m ≤ 3 ^ (m - 1) + 2 ^ (r - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) := by
    intro i hi
    have hs := blockWeight_arbitrary_v_sandwich hodd (i * m) m hm1
    rw [hbal i hi] at hs
    exact ⟨hs.2.1, hs.2.2⟩
  have hspread := (cyclotomic_balanced_block_spread_floor hodd hd hm1 hcyc hprim hbal hWbd).2
  have hm_eq : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_eq with rfl | rfl | rfl
  · -- `m = 1`: `W_max - W_min = 0 < 2 * 2^r`!
    norm_num at hspread
  · -- `m = 2`: `3^2 < 2^r ⇒ 4 ≤ r`, `W_max - W_min = 2^{r-1} - 2 < 2 * 2^r`!
    have hr4 : 4 ≤ r := by
      by_contra hlt
      have : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hYltX this; omega
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    norm_num [show r - 2 + 1 = r - 1 by omega] at hspread
    rw [hpow] at hspread
    omega
  · -- `m = 3`: `3^3 < 2^r ⇒ 5 ≤ r`, `W_max - W_min = 5 * 2^{r-2} - 10 < 8 * 2^{r-2} = 2 * 2^r`!
    have hr5 : 5 ≤ r := by
      by_contra hlt
      have : 2 ^ r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hYltX this; omega
    have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
      rw [show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]
    norm_num [show r - 3 + 1 = r - 2 by omega] at hspread
    rw [hpow] at hspread
    omega

/-- **Theorem 2.2 (`no_primitive_balanced_half_arbitrary_v_m4_and_m5`) — Arbitrary-`v` Balanced-Half
Kills at `(m = 4, r ≤ 9)` & `(m = 5, r = 8)`**:
NO `m`-primitive odd `3x + 1` balanced-half `2m`-cycle (`d = 2`, ARBITRARY unbounded `v_j ≥ 1`,
ZERO `{1, 2}` assumption!) exists with `(m = 4, r ≤ 9)` (`K = 8, S ≤ 18`) OR `(m = 5, r = 8)`
(`K = 10, S = 16`)! -/
theorem no_primitive_balanced_half_arbitrary_v_m4_and_m5 {n₀ m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀)
    (hcase : (m = 4 ∧ r ≤ 9) ∨ (m = 5 ∧ r = 8))
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < 2, blockSum n₀ (i * m) m = r) :
    False := by
  have hm1 : 1 ≤ m := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hYltX := (cyclotomic_balanced_block_sum_and_diff_identities hn (d := 2) (by decide) hm1 hcyc hbal).1
  have hWbd : ∀ i < 2,
      3 ^ m - 2 ^ m ≤ blockWeight n₀ (i * m) m ∧
      blockWeight n₀ (i * m) m ≤ 3 ^ (m - 1) + 2 ^ (r - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) := by
    intro i hi
    have hs := blockWeight_arbitrary_v_sandwich hodd (i * m) m hm1
    rw [hbal i hi] at hs
    exact ⟨hs.2.1, hs.2.2⟩
  have hmain := (cyclotomic_balanced_block_spread_floor hodd (d := 2) (by decide) hm1 hcyc hprim hbal hWbd).1
  have hP2 : cycPoly 2 (2 ^ r) (3 ^ m) = 2 ^ r + 3 ^ m := by
    unfold cycPoly; simp [Finset.sum_range_succ]
  have hP1 : cycPoly 1 (2 ^ r) (3 ^ m) = 1 := by
    unfold cycPoly; simp
  rw [hP2, show 2 - 1 = 1 by rfl, hP1, mul_one] at hmain
  rcases hcase with ⟨rfl, hr9⟩ | ⟨rfl, rfl⟩
  · have hr7 : 7 ≤ r := by
      by_contra hlt
      have : 2 ^ r ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hYltX this; omega
    have hr_cases : r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases hr_cases with rfl | rfl | rfl <;> norm_num at hmain
  · norm_num at hmain

end ArbitraryVExclusions

/-!
## §3. Exact `{1, 2}`-Block Weight Sandwich, ALL-`d` Kills Through `m ≤ 7`, & Infinite Hyperbolic Laws
-/

section OneTwoHyperbolicLaws

/-- Automatic bridge: `3 * x_max + 1 < 8 * x_min` forces `orbitVal x j ∈ {1, 2}` at EVERY step! -/
theorem amp_lt_eight_thirds_implies_val_le_two {n₀ K x_min x_max : ℕ}
    (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀)
    (hbd : ∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max)
    (hamp : 3 * x_max + 1 < 8 * x_min) (j : ℕ) :
    orbitVal n₀ j ≤ 2 := by
  have hxj := hbd (j % K) (Nat.mod_lt _ (by omega))
  have hxj1 := hbd ((j + 1) % K) (Nat.mod_lt _ (by omega))
  rw [← syracuseIter_mod_eq hcyc j] at hxj
  rw [← syracuseIter_mod_eq hcyc (j + 1)] at hxj1
  have hstep : 2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀ = 3 * syracuseIter j n₀ + 1 := by
    rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter j n₀ + 1)
  by_contra hge3
  have h8 : 8 ≤ 2 ^ orbitVal n₀ j := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ orbitVal n₀ j := Nat.pow_le_pow_right (by decide) (by omega)
  have hlhs : 8 * x_min ≤ 2 ^ orbitVal n₀ j * syracuseIter (j + 1) n₀ :=
    Nat.mul_le_mul h8 hxj1.1
  omega

/-- **Lemma 3.1 (`blockWeight_one_two_exact_sandwich`) — Sharp `{1, 2}`-Block Weight Sandwich**:
for ANY `m`-step block where every step has `v_j ∈ {1, 2}` (`a = 2 * m - r` ones, `b = r - m` twos,
so `m = a + b` and `r = a + 2 * b`):
- **`3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b ≤ blockWeight n₀ i (a + b)`**,
- **`blockWeight n₀ i (a + b) ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)`**,
with exact spread **`W_max - W_min = 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)`**! -/
theorem blockWeight_one_two_exact_sandwich {n₀ : ℕ} (hodd : Odd n₀) :
    ∀ (m i a b : ℕ),
      m = a + b →
      blockSum n₀ i m = a + 2 * b →
      (∀ j < m, orbitVal n₀ (i + j) ≤ 2) →
      3 ^ (a + b) + 2 ^ (a + 2 * b) ≤ blockWeight n₀ i m + 2 * 2 ^ a * 3 ^ b ∧
      blockWeight n₀ i m + 3 ^ (a + b) + 2 ^ (a + 2 * b) ≤ 2 * 3 ^ a * 4 ^ b := by
  intro m
  induction m with
  | zero =>
    intro i a b hm hsum _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [blockWeight_zero]
  | succ m ih =>
    intro i a b hm hsum hvle
    have hv0_pos : 1 ≤ orbitVal n₀ i := orbitVal_pos hodd i
    have hv0_le : orbitVal n₀ i ≤ 2 := by simpa using hvle 0 (by omega)
    have htail_le : ∀ j < m, orbitVal n₀ (i + 1 + j) ≤ 2 := fun j hj => by
      have := hvle (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have htail_bd : m ≤ blockSum n₀ (i + 1) m ∧ blockSum n₀ (i + 1) m ≤ 2 * m := by
      have h1 : ∑ _j ∈ Finset.range m, 1 ≤ blockSum n₀ (i + 1) m :=
        Finset.sum_le_sum (fun j _ => orbitVal_pos hodd (i + 1 + j))
      have h2 : blockSum n₀ (i + 1) m ≤ ∑ _j ∈ Finset.range m, 2 :=
        Finset.sum_le_sum (fun j hj => htail_le j (Finset.mem_range.mp hj))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1 h2
      omega
    rw [blockSum_succ_front] at hsum
    rw [blockWeight_succ_front]
    have hv_cases : orbitVal n₀ i = 1 ∨ orbitVal n₀ i = 2 := by omega
    rcases hv_cases with hv1 | hv2
    · -- `v_0 = 1`: `a ≥ 1`, tail has `(a - 1, b)`!
      rw [hv1] at hsum ⊢
      have ha1 : 1 ≤ a := by omega
      have ⟨hlo, hhi⟩ := ih (i + 1) (a - 1) b (by omega) (by omega) htail_le
      have h3a : 3 ^ a = 3 * 3 ^ (a - 1) := by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have h3m : 3 ^ (a + b) = 3 * 3 ^ (a - 1 + b) := by
        conv_lhs => rw [show a + b = (a - 1 + b) + 1 by omega, pow_succ']
      have h2r : 2 ^ (a + 2 * b) = 2 * 2 ^ (a - 1 + 2 * b) := by
        conv_lhs => rw [show a + 2 * b = (a - 1 + 2 * b) + 1 by omega, pow_succ']
      have h3_eq : 3 ^ m = 3 ^ (a - 1 + b) := by rw [show m = a - 1 + b by omega]
      have h3b_le_4b : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
      have h3ab_le : 3 ^ (a - 1 + b) ≤ 3 ^ (a - 1) * 4 ^ b := by
        rw [pow_add]; exact Nat.mul_le_mul_left _ h3b_le_4b
      rw [h3_eq, h3a, h2a, h3m, h2r]
      constructor
      · nlinarith
      · nlinarith
    · -- `v_0 = 2`: `b ≥ 1`, tail has `(a, b - 1)`!
      rw [hv2] at hsum ⊢
      have hb1 : 1 ≤ b := by omega
      have ⟨hlo, hhi⟩ := ih (i + 1) a (b - 1) (by omega) (by omega) htail_le
      have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      have h4b : 4 ^ b = 4 * 4 ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      have h3m : 3 ^ (a + b) = 3 * 3 ^ (a + (b - 1)) := by
        conv_lhs => rw [show a + b = (a + (b - 1)) + 1 by omega, pow_succ']
      have h2r : 2 ^ (a + 2 * b) = 4 * 2 ^ (a + 2 * (b - 1)) := by
        conv_lhs => rw [show a + 2 * b = (a + 2 * (b - 1)) + 2 by omega, pow_add]
        ring
      have h3_eq : 3 ^ m = 3 ^ (a + (b - 1)) := by rw [show m = a + (b - 1) by omega]
      have h2a_le_3a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
      have h2a3b_le : 2 ^ a * 3 ^ (b - 1) ≤ 3 ^ (a + (b - 1)) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ h2a_le_3a
      rw [h3_eq, h3b, h4b, h3m, h2r]
      constructor
      · nlinarith
      · nlinarith

/-- Helper: exact spread of the `{1, 2}` sandwich endpoints equals `2 * (3^a - 2^a) * (4^b - 3^b)`. -/
private theorem one_two_endpoints_spread (a b : ℕ) :
    (2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)) -
      (3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b) =
    2 * ((3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) := by
  have h2a3a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h3b4b : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
  have h3ab : 3 ^ (a + b) = 3 ^ a * 3 ^ b := pow_add 3 a b
  have h2r : 2 ^ (a + 2 * b) = 2 ^ a * 4 ^ b := by
    rw [pow_add, pow_mul]; norm_num
  have hle1 : 2 * 2 ^ a * 3 ^ b ≤ 3 ^ (a + b) + 2 ^ (a + 2 * b) := by
    rw [h3ab, h2r]
    have h1 : 2 ^ a * 3 ^ b ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul_right _ h2a3a
    have h2 : 2 ^ a * 3 ^ b ≤ 2 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h3b4b
    linarith
  have hle2 : 3 ^ (a + b) + 2 ^ (a + 2 * b) ≤ 2 * 3 ^ a * 4 ^ b := by
    rw [h3ab, h2r]
    have h1 : 3 ^ a * 3 ^ b ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h3b4b
    have h2 : 2 ^ a * 4 ^ b ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_right _ h2a3a
    linarith
  have hle3 : 3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b ≤
      2 * 3 ^ a * 4 ^ b - (3 ^ (a + b) + 2 ^ (a + 2 * b)) := by
    have hprod_nn : (0 : ℤ) ≤ ((3 ^ a : ℤ) - 2 ^ a) * ((4 ^ b : ℤ) - 3 ^ b) := by
      have h1 : (0 : ℤ) ≤ (3 ^ a : ℤ) - 2 ^ a := by
        have : ((2 ^ a : ℕ) : ℤ) ≤ ((3 ^ a : ℕ) : ℤ) := Int.ofNat_le.mpr h2a3a
        push_cast at this; linarith
      have h2 : (0 : ℤ) ≤ (4 ^ b : ℤ) - 3 ^ b := by
        have : ((3 ^ b : ℕ) : ℤ) ≤ ((4 ^ b : ℕ) : ℤ) := Int.ofNat_le.mpr h3b4b
        push_cast at this; linarith
      nlinarith
    zify [hle1, hle2]
    have h3z : ((3 ^ (a + b) : ℕ) : ℤ) = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by rw [h3ab]; push_cast; rfl
    have h2z : ((2 ^ (a + 2 * b) : ℕ) : ℤ) = (2 : ℤ) ^ a * (4 : ℤ) ^ b := by rw [h2r]; push_cast; rfl
    push_cast at h3z h2z ⊢
    rw [h3z, h2z]; linarith
  have hsub_eq : 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b) =
      2 * 3 ^ a * 4 ^ b - (3 ^ (a + b) + 2 ^ (a + 2 * b)) := Nat.sub_sub _ _ _
  rw [hsub_eq]
  zify [h2a3a, h3b4b, hle1, hle2, hle3]
  have h3z : ((3 ^ (a + b) : ℕ) : ℤ) = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by rw [h3ab]; push_cast; rfl
  have h2z : ((2 ^ (a + 2 * b) : ℕ) : ℤ) = (2 : ℤ) ^ a * (4 : ℤ) ^ b := by rw [h2r]; push_cast; rfl
  push_cast at h3z h2z ⊢
  rw [h3z, h2z]; ring

/-- **Theorem 3.1 (`all_d_one_two_balanced_block_hyperbolic_obstruction_and_m_le_seven`)**:
for EVERY `d ≥ 2`, EVERY `m ≥ 1`, EVERY `r` (`a = 2 * m - r`, `b = r - m`), and EVERY
`m`-primitive odd `3x + 1` `d`-fold balanced-block cycle (`K = d * m`, `S = d * r`) with
`v_j ∈ {1, 2}` (which holds automatically whenever `3 * x_max < 8 * x_min`!):
1. **Universal ALL-`d` Hyperbolic Inequality**: **`2 ^ a * 4 ^ b < (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)`**,
2. **Infinite ALL-`d` Boundary Kills**: **`2 ≤ a ∧ 2 ≤ b`** ALWAYS (no `d`-fold balanced `{1, 2}`
   cycle can have `≤ 1` one OR `≤ 1` two per block for ANY `d ≥ 2, m ≥ 1`!),
3. **Complete `m ∈ {1, 2, 3, 4, 5, 6, 7}` ALL-`d` Kill**: **`8 ≤ m`** FOR EVERY SINGLE `d ≥ 2`
   (`K = d, 2d, 3d, 4d, 5d, 6d, 7d`, ALL `r`, ZERO necklaces!)! -/
theorem all_d_one_two_balanced_block_hyperbolic_obstruction_and_m_le_seven {n₀ d m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < d, blockSum n₀ (i * m) m = r)
    (hvle2 : ∀ j < d * m, orbitVal n₀ j ≤ 2) :
    let a := 2 * m - r
    let b := r - m
    2 ^ a * 4 ^ b < (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) ∧
    2 ≤ a ∧ 2 ≤ b ∧ 8 ≤ m := by
  have hYltX := (cyclotomic_balanced_block_sum_and_diff_identities hn hd hm hcyc hbal).1
  have hr_bd : m ≤ r ∧ r ≤ 2 * m := by
    have h1 : ∑ _j ∈ Finset.range m, 1 ≤ blockSum n₀ 0 m :=
      Finset.sum_le_sum (fun j _ => orbitVal_pos hodd (0 + j))
    have h2 : blockSum n₀ 0 m ≤ ∑ _j ∈ Finset.range m, 2 :=
      Finset.sum_le_sum (fun j hj => hvle2 (0 + j) (by
        have hjm := Finset.mem_range.mp hj; nlinarith))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1 h2
    have h0 := hbal 0 (by omega); simp only [zero_mul] at h0
    omega
  set a := 2 * m - r
  set b := r - m
  have hab_m : m = a + b := by omega
  have hab_r : r = a + 2 * b := by omega
  set Wmin := 3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b
  set Wmax := 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)
  have hWbd : ∀ i < d, Wmin ≤ blockWeight n₀ (i * m) m ∧ blockWeight n₀ (i * m) m ≤ Wmax := by
    intro i hi
    have hs := blockWeight_one_two_exact_sandwich hodd m (i * m) a b hab_m
      (by rw [hbal i hi, hab_r])
      (fun j hj => hvle2 (i * m + j) (by nlinarith))
    exact ⟨by omega, by omega⟩
  have hspread := (cyclotomic_balanced_block_spread_floor hodd hd hm hcyc hprim hbal hWbd).2
  rw [one_two_endpoints_spread a b, hab_r] at hspread
  have h2r_eq : 2 ^ (a + 2 * b) = 2 ^ a * 4 ^ b := by rw [pow_add, pow_mul]; norm_num
  rw [h2r_eq] at hspread
  have hhyp : 2 ^ a * 4 ^ b < (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := by omega
  -- Prove `2 ≤ a`:
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with ha0 | ha1
    · rw [ha0] at hhyp; simp at hhyp
    · rw [ha1] at hhyp
      have : 4 ^ b - 3 ^ b ≤ 4 ^ b := Nat.sub_le _ _
      norm_num at hhyp; omega
  -- Prove `2 ≤ b`:
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with hb0 | hb1
    · rw [hb0] at hhyp; simp at hhyp
    · -- `b = 1` contradicts `3 ^ (a + 1) < 2 ^ (a + 2)` when `a ≥ 2`!
      rw [hab_m, hab_r, hb1] at hYltX
      have hpow : 2 ^ (a + 2 * 1) < 3 ^ (a + 1) := by
        have hbase : 2 ^ 4 < 3 ^ 3 := by decide
        have hstep : ∀ k, 2 ^ (k + 4) < 3 ^ (k + 3) := by
          intro k; induction k with
          | zero => exact hbase
          | succ k ih =>
            calc 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
                  conv_lhs => rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ']
              _ < 3 * 3 ^ (k + 3) := by omega
              _ = 3 ^ (k + 1 + 3) := by
                  conv_rhs => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
        simpa [show a - 2 + 4 = a + 2 * 1 by omega, show a - 2 + 3 = a + 1 by omega] using hstep (a - 2)
      omega
  -- Prove `8 ≤ m`: check all `(a, b)` with `2 ≤ a, 2 ≤ b, a + b ≤ 7` directly via `decide`!
  have hm8 : 8 ≤ m := by
    by_contra hlt
    have hcheck : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8,
        a + b ≤ 7 → 2 ≤ a → 2 ≤ b →
        (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) ≤ 2 ^ a * 4 ^ b ∨ 2 ^ (a + 2 * b) ≤ 3 ^ (a + b) := by
      decide
    have hres := hcheck a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
      (by omega) ha2 hb2
    rw [hab_m, hab_r] at hYltX
    rcases hres with h1 | h2 <;> omega
  exact ⟨hhyp, ha2, hb2, hm8⟩

/-- **Theorem 3.2 (`balanced_half_one_two_hyperbolic_obstruction`) — Sharp `d = 2` Hyperbolic Law**:
for EVERY `m`-primitive odd `3x + 1` balanced-half `2m`-cycle (`d = 2`, `v_j ∈ {1, 2}`,
`a = 2 * m - r`, `b = r - m`):
1. **`2 ^ a * 4 ^ b + 3 ^ a * 3 ^ b ≤ (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)`**,
2. **`2 ≤ a ∧ 3 ≤ b`** FOR ALL `m ≥ 1`,
3. **`a = 2 → 10 ≤ b`** (so `m ≥ 12, K ≥ 24`) AND **`b = 3 → 6 ≤ a`**! -/
theorem balanced_half_one_two_hyperbolic_obstruction {n₀ m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < 2, blockSum n₀ (i * m) m = r)
    (hvle2 : ∀ j < 2 * m, orbitVal n₀ j ≤ 2) :
    let a := 2 * m - r
    let b := r - m
    2 ^ a * 4 ^ b + 3 ^ a * 3 ^ b ≤ (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) ∧
    2 ≤ a ∧ 3 ≤ b ∧ (a = 2 → 10 ≤ b) ∧ (b = 3 → 6 ≤ a) := by
  have hall := all_d_one_two_balanced_block_hyperbolic_obstruction_and_m_le_seven
    hn hodd (d := 2) (by decide) hm hcyc hprim hbal hvle2
  have hr_bd : m ≤ r ∧ r ≤ 2 * m := by
    have h1 : ∑ _j ∈ Finset.range m, 1 ≤ blockSum n₀ 0 m :=
      Finset.sum_le_sum (fun j _ => orbitVal_pos hodd (0 + j))
    have h2 : blockSum n₀ 0 m ≤ ∑ _j ∈ Finset.range m, 2 :=
      Finset.sum_le_sum (fun j hj => hvle2 (0 + j) (by have hjm := Finset.mem_range.mp hj; omega))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1 h2
    have h0 := hbal 0 (by omega); simp only [zero_mul] at h0
    omega
  set a := 2 * m - r
  set b := r - m
  have hab_m : m = a + b := by omega
  have hab_r : r = a + 2 * b := by omega
  set Wmin := 3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b
  set Wmax := 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)
  have hWbd : ∀ i < 2, Wmin ≤ blockWeight n₀ (i * m) m ∧ blockWeight n₀ (i * m) m ≤ Wmax := by
    intro i hi
    have hs := blockWeight_one_two_exact_sandwich hodd m (i * m) a b hab_m
      (by rw [hbal i hi, hab_r])
      (fun j hj => hvle2 (i * m + j) (by nlinarith))
    exact ⟨by omega, by omega⟩
  have hmain := (cyclotomic_balanced_block_spread_floor hodd (d := 2) (by decide) hm hcyc hprim hbal hWbd).1
  have hP2 : cycPoly 2 (2 ^ r) (3 ^ m) = 2 ^ r + 3 ^ m := by
    unfold cycPoly; simp [Finset.sum_range_succ]
  have hP1 : cycPoly 1 (2 ^ r) (3 ^ m) = 1 := by unfold cycPoly; simp
  rw [hP2, show 2 - 1 = 1 by rfl, hP1, mul_one, one_two_endpoints_spread a b, hab_m, hab_r] at hmain
  have h2r_eq : 2 ^ (a + 2 * b) = 2 ^ a * 4 ^ b := by rw [pow_add, pow_mul]; norm_num
  have h3m_eq : 3 ^ (a + b) = 3 ^ a * 3 ^ b := pow_add 3 a b
  rw [h2r_eq, h3m_eq] at hmain
  have hhyp2 : 2 ^ a * 4 ^ b + 3 ^ a * 3 ^ b ≤ (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := by omega
  -- `b = 2` is impossible for ALL `a`: `7 * (3^a - 2^a) < 16 * 2^a + 9 * 3^a`!
  have hb3 : 3 ≤ b := by
    by_contra hlt
    have hb2 : b = 2 := by omega
    rw [hb2] at hhyp2
    have h2a_le : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    have h3a_pos : 0 < 3 ^ a := Nat.pow_pos (by decide)
    have h1 : (3 ^ a - 2 ^ a) * (4 ^ 2 - 3 ^ 2) = 7 * (3 ^ a - 2 ^ a) := by norm_num; ring
    have h2 : 2 ^ a * 4 ^ 2 + 3 ^ a * 3 ^ 2 = 16 * 2 ^ a + 9 * 3 ^ a := by norm_num; ring
    rw [h1, h2] at hhyp2
    omega
  have ha2_imp : a = 2 → 10 ≤ b := by
    intro ha2
    rw [ha2] at hhyp2
    by_contra hlt
    have hchk : ∀ b ∈ List.range 10, (3 ^ 2 - 2 ^ 2) * (4 ^ b - 3 ^ b) < 2 ^ 2 * 4 ^ b + 3 ^ 2 * 3 ^ b := by
      decide
    have := hchk b (List.mem_range.mpr (by omega))
    omega
  have hb3_imp : b = 3 → 6 ≤ a := by
    intro hb3
    rw [hb3] at hhyp2
    by_contra hlt
    have hchk : ∀ a ∈ List.range 6, (3 ^ a - 2 ^ a) * (4 ^ 3 - 3 ^ 3) < 2 ^ a * 4 ^ 3 + 3 ^ a * 3 ^ 3 := by
      decide
    have := hchk a (List.mem_range.mpr (by omega))
    omega
  exact ⟨hhyp2, hall.2.1, hb3, ha2_imp, hb3_imp⟩

end OneTwoHyperbolicLaws

/-!
## §4. Mod-`3` / Mod-`4` Dichotomies & Doubled-Modulus Common-Prefix `2`-Adic Rigidity (`∀ m ≥ 1`)
-/

section ModThreeAndPrefixRigidity

private theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ', Nat.mul_mod, ih]
    split_ifs with h1 h2 <;> omega

private theorem int_dvd_of_nat_coprime {a b : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (a : ℤ) ∣ (b : ℤ) * x) : (a : ℤ) ∣ x := by
  have h1 : a ∣ b * x.natAbs := by
    have := Int.natCast_dvd.mp hdvd
    simpa [Int.natAbs_mul] using this
  exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left h1)

private theorem int_abs_mul (x y : ℤ) : |x * y| = |x| * |y| := by
  have h1 : |x * y| = ((x * y).natAbs : ℤ) := Int.natCast_natAbs (x * y) |>.symm
  have h2 : |x| = (x.natAbs : ℤ) := Int.natCast_natAbs x |>.symm
  have h3 : |y| = (y.natAbs : ℤ) := Int.natCast_natAbs y |>.symm
  rw [h1, h2, h3, Int.natAbs_mul, Nat.cast_mul]

/-- Exact mod-`3` congruence of any `m`-step affine block weight (`m ≥ 1`):
`blockWeight n₀ i m % 3 = 2 ^ (blockSum n₀ i (m - 1)) % 3`. -/
theorem blockWeight_mod_three (n₀ i m : ℕ) (hm : 1 ≤ m) :
    blockWeight n₀ i m % 3 = 2 ^ (blockSum n₀ i (m - 1)) % 3 := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [blockWeight_succ, show m' + 1 - 1 = m' by omega]
    omega

/-- **Theorem 4.1 (`balanced_half_mod_three_parity_dichotomy`) — ALL-`m`, ARBITRARY-`v` Mod-`3` Dichotomy**:
for EVERY `m`-primitive odd `3x + 1` balanced-half `2m`-cycle (`m ≥ 1`, ARBITRARY `v_j ≥ 1`,
`blockSum n₀ 0 m = r`, `blockSum n₀ m m = r`):
1. **Same end-valuation parity (`orbitVal n₀ (m - 1) % 2 = orbitVal n₀ (2 * m - 1) % 2`)**:
   **`(6 : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ))`** AND
   **`6 * (2 ^ r + 3 ^ m : ℤ) ≤ |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)|`**!
2. **Opposite end-valuation parity (`orbitVal n₀ (m - 1) % 2 ≠ orbitVal n₀ (2 * m - 1) % 2`)**:
   **`6 ∣ (syracuseIter m n₀ + n₀)`** AND
   **`6 * (2 ^ r - 3 ^ m) ∣ (blockWeight n₀ 0 m + blockWeight n₀ m m)`**! -/
theorem balanced_half_mod_three_parity_dichotomy {n₀ m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < 2, blockSum n₀ (i * m) m = r) :
    (orbitVal n₀ (m - 1) % 2 = orbitVal n₀ (2 * m - 1) % 2 →
      (6 : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) ∧
      6 * ((2 ^ r + 3 ^ m : ℕ) : ℤ) ≤ |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)|) ∧
    (orbitVal n₀ (m - 1) % 2 ≠ orbitVal n₀ (2 * m - 1) % 2 →
      6 ∣ (syracuseIter m n₀ + n₀) ∧
      6 * (2 ^ r - 3 ^ m) ∣ (blockWeight n₀ 0 m + blockWeight n₀ m m)) := by
  have hids := cyclotomic_balanced_block_sum_and_diff_identities hn (d := 2) (by decide) hm hcyc hbal
  have hP2 : cycPoly 2 (2 ^ r) (3 ^ m) = 2 ^ r + 3 ^ m := by
    unfold cycPoly; simp [Finset.sum_range_succ]
  have hsum_id : (2 ^ r - 3 ^ m) * (n₀ + syracuseIter m n₀) = blockWeight n₀ 0 m + blockWeight n₀ m m := by
    have h := hids.2.1
    simp [Finset.sum_range_succ, syracuseIter_zero] at h
    exact h
  have hdiff_id : ((2 ^ r + 3 ^ m : ℕ) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) =
      (blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ) := by
    have h := hids.2.2
    rw [hP2] at h
    simp at h
    exact h
  -- Relate `blockSum n₀ 0 (m - 1)` and `blockSum n₀ m (m - 1)` to `r - v_{end}`:
  have hs0 : blockSum n₀ 0 (m - 1) + orbitVal n₀ (m - 1) = r := by
    have h0 := hbal 0 (by omega); simp only [zero_mul] at h0
    have hsplit := blockSum_succ n₀ 0 (m - 1)
    rw [show m - 1 + 1 = m by omega, zero_add] at hsplit; omega
  have hs1 : blockSum n₀ m (m - 1) + orbitVal n₀ (2 * m - 1) = r := by
    have h1 := hbal 1 (by omega); simp only [one_mul] at h1
    have hsplit := blockSum_succ n₀ m (m - 1)
    rw [show m - 1 + 1 = m by omega, show m + (m - 1) = 2 * m - 1 by omega] at hsplit; omega
  have hW0_mod : blockWeight n₀ 0 m % 3 = if blockSum n₀ 0 (m - 1) % 2 = 0 then 1 else 2 := by
    rw [blockWeight_mod_three n₀ 0 m hm, two_pow_mod_three]
  have hW1_mod : blockWeight n₀ m m % 3 = if blockSum n₀ m (m - 1) % 2 = 0 then 1 else 2 := by
    rw [blockWeight_mod_three n₀ m m hm, two_pow_mod_three]
  have h3m_mod : 3 ^ m % 3 = 0 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  have h2r_mod : 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2 := by
    rw [two_pow_mod_three]; split_ifs <;> simp
  have hodd_m : Odd (syracuseIter m n₀) := orbit_odd hodd m
  constructor
  · -- Same end-valuation parity ⇒ `3 ∣ (W_0 - W_1)` ⇒ `6 ∣ (x_m - x_0)`!
    intro hpar
    have hspar : blockSum n₀ 0 (m - 1) % 2 = blockSum n₀ m (m - 1) % 2 := by omega
    have hWmod_eq : blockWeight n₀ 0 m % 3 = blockWeight n₀ m m % 3 := by
      rw [hW0_mod, hW1_mod, hspar]
    have h3dvd_rhs : (3 : ℤ) ∣ ((blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)) := by
      omega
    have h3dvd_lhs : (3 : ℤ) ∣ ((2 ^ r + 3 ^ m : ℕ) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) := by
      rwa [hdiff_id]
    have hnot3 : ¬ (3 ∣ (2 ^ r + 3 ^ m)) := by omega
    have h3dvd_dx : (3 : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) :=
      int_dvd_of_nat_coprime ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3) h3dvd_lhs
    have h2dvd_dx : (2 : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) := by
      rcases hodd with ⟨a, ha⟩; rcases hodd_m with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
    have h6dvd_dx : (6 : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) := by
      rcases h3dvd_dx with ⟨u, hu⟩; rcases h2dvd_dx with ⟨v, hv⟩
      exact ⟨2 * u - v, by omega⟩
    have hne0 : ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) ≠ 0 := by omega
    have habs6 : (6 : ℤ) ≤ |(syracuseIter m n₀ : ℤ) - (n₀ : ℤ)| := by
      rcases h6dvd_dx with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; exact hne0 hq
      rw [hq, int_abs_mul]
      have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
      have h6abs : |(6 : ℤ)| = 6 := by decide
      rw [h6abs]; nlinarith
    have hbound : 6 * ((2 ^ r + 3 ^ m : ℕ) : ℤ) ≤ |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| := by
      rw [← hdiff_id, int_abs_mul]
      have hpos : (0 : ℤ) ≤ ((2 ^ r + 3 ^ m : ℕ) : ℤ) := by positivity
      rw [abs_of_nonneg hpos]
      nlinarith
    exact ⟨h6dvd_dx, hbound⟩
  · -- Opposite end-valuation parity ⇒ `3 ∣ (W_0 + W_1)` ⇒ `6 ∣ (x_m + x_0)`!
    intro hpar
    have hspar : blockSum n₀ 0 (m - 1) % 2 ≠ blockSum n₀ m (m - 1) % 2 := by omega
    have h3dvd_sumW : 3 ∣ (blockWeight n₀ 0 m + blockWeight n₀ m m) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hW0_mod, hW1_mod]
      split_ifs <;> omega
    have h3dvd_lhs : 3 ∣ (2 ^ r - 3 ^ m) * (n₀ + syracuseIter m n₀) := by
      rwa [hsum_id]
    have h3ndvd_D : ¬ (3 ∣ (2 ^ r - 3 ^ m)) := by
      have hlt := hids.1; omega
    have hcop3 : Nat.Coprime 3 (2 ^ r - 3 ^ m) :=
      (Nat.prime_three.coprime_iff_not_dvd).mpr h3ndvd_D
    have h3dvd_sx : 3 ∣ (n₀ + syracuseIter m n₀) := hcop3.dvd_of_dvd_mul_left h3dvd_lhs
    have h2dvd_sx : 2 ∣ (n₀ + syracuseIter m n₀) := by
      rcases hodd with ⟨a, ha⟩; rcases hodd_m with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
    have h6dvd_sx : 6 ∣ (syracuseIter m n₀ + n₀) := by
      rcases h3dvd_sx with ⟨u, hu⟩; rcases h2dvd_sx with ⟨v, hv⟩
      exact ⟨2 * u - v, by omega⟩
    have h6mul : 6 * (2 ^ r - 3 ^ m) ∣ (blockWeight n₀ 0 m + blockWeight n₀ m m) := by
      rcases h6dvd_sx with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [← hsum_id, add_comm n₀, hq]; ring
    exact ⟨h6dvd_sx, h6mul⟩

/-- **Corollary 4.1 (`balanced_half_one_two_same_end_parity_kills_m_le_twelve`)**:
NO `m`-primitive `{1, 2}` balanced-half `2m`-cycle with same end-valuation (`v_{m-1} = v_{2m-1}`)
can have **`m ≤ 12` (`K ≤ 24`, EVERY `r`!)**! -/
theorem balanced_half_one_two_same_end_parity_kills_m_le_twelve {n₀ m r : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hm1 : 1 ≤ m) (hm12 : m ≤ 12)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < 2, blockSum n₀ (i * m) m = r)
    (hvle2 : ∀ j < 2 * m, orbitVal n₀ j ≤ 2)
    (hend : orbitVal n₀ (m - 1) % 2 = orbitVal n₀ (2 * m - 1) % 2) :
    False := by
  have hYltX := (cyclotomic_balanced_block_sum_and_diff_identities hn (d := 2) (by decide) hm1 hcyc hbal).1
  have hmod3 := (balanced_half_mod_three_parity_dichotomy hn hodd hm1 hcyc hprim hbal).1 hend
  have hr_bd : m ≤ r ∧ r ≤ 2 * m := by
    have h1 : ∑ _j ∈ Finset.range m, 1 ≤ blockSum n₀ 0 m :=
      Finset.sum_le_sum (fun j _ => orbitVal_pos hodd (0 + j))
    have h2 : blockSum n₀ 0 m ≤ ∑ _j ∈ Finset.range m, 2 :=
      Finset.sum_le_sum (fun j hj => hvle2 (0 + j) (by have hjm := Finset.mem_range.mp hj; omega))
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1 h2
    have h0 := hbal 0 (by omega); simp only [zero_mul] at h0
    omega
  set a := 2 * m - r
  set b := r - m
  have hab_m : m = a + b := by omega
  have hab_r : r = a + 2 * b := by omega
  set Wmin := 3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b
  set Wmax := 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)
  have hW0 := blockWeight_one_two_exact_sandwich hodd m 0 a b hab_m
    (by have := hbal 0 (by omega); simpa [hab_r] using this)
    (fun j hj => hvle2 (0 + j) (by omega))
  have hW1 := blockWeight_one_two_exact_sandwich hodd m m a b hab_m
    (by have := hbal 1 (by omega); simpa [hab_r] using this)
    (fun j hj => hvle2 (m + j) (by omega))
  have hgap : |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| ≤ ((Wmax - Wmin : ℕ) : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hcomb_z : 6 * ((2 ^ r + 3 ^ m : ℕ) : ℤ) ≤ ((Wmax - Wmin : ℕ) : ℤ) := le_trans hmod3.2 hgap
  have hcomb : 6 * (2 ^ r + 3 ^ m) ≤ Wmax - Wmin := by exact_mod_cast hcomb_z
  rw [one_two_endpoints_spread a b, hab_m, hab_r] at hcomb
  have hchk : ∀ a ∈ List.range 13, ∀ b ∈ List.range 13,
      a + b ≤ 12 → 3 ^ (a + b) < 2 ^ (a + 2 * b) →
      (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) < 3 * (2 ^ (a + 2 * b) + 3 ^ (a + b)) := by
    decide
  have hfail := hchk a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    (by omega) (by rwa [← hab_m, ← hab_r])
  omega

/-- **Theorem 4.2 (`balanced_half_common_prefix_two_adic_rigidity`) — Doubled-Modulus Common-Prefix
`2`-Adic Rigidity (`∀ m ≥ 1`, ARBITRARY `v_j ≥ 1`!)**:
if the two halves of an `m`-primitive balanced-half `2m`-cycle share a common prefix of `t ≤ m`
valuations (`∀ j < t, orbitVal n₀ j = orbitVal n₀ (m + j)`) with prefix sum `s_t = blockSum n₀ 0 t`:
1. **Doubled-Modulus `2`-Adic Divisibility**: **`(2 ^ (s_t + 1) : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ))`**,
2. **Exact Prefix Spread Bound**: **`2 ^ (s_t + 1) * (2 ^ r + 3 ^ m) ≤ |W_0 - W_1|`**,
3. **Universal Arbitrary-`v` Prefix Ceiling (`∀ m ≥ 1`, ZERO `{1, 2}` cap!)**:
   **`2 ^ (s_t + m) < 3 ^ (m - 1)`** (in particular **`m = 4 ⇒ v_0 ≠ v_4`**!),
4. **Universal `{1, 2}` Prefix Ceiling (`∀ m ≥ 1`)**:
   if `∀ j < 2 * m, orbitVal n₀ j ≤ 2`, then **`2 ^ (s_t + (2 * m - r)) < 3 ^ (2 * m - r)`**,
   AND if `1 ≤ s_t` (e.g. `v_0 = v_m`), then **`11 ≤ m`** (`K ≥ 22`, killing ALL `m ≤ 10`!)! -/
theorem balanced_half_common_prefix_two_adic_rigidity {n₀ m r t : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : syracuseIter m n₀ ≠ n₀)
    (hbal : ∀ i < 2, blockSum n₀ (i * m) m = r)
    (hpref : ∀ j < t, orbitVal n₀ j = orbitVal n₀ (m + j)) :
    let st := blockSum n₀ 0 t
    (2 ^ (st + 1) : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) ∧
    ((2 ^ (st + 1) * (2 ^ r + 3 ^ m) : ℕ) : ℤ) ≤ |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| ∧
    2 ^ (st + m) < 3 ^ (m - 1) ∧
    ((∀ j < 2 * m, orbitVal n₀ j ≤ 2) →
      2 ^ (st + (2 * m - r)) < 3 ^ (2 * m - r) ∧ (1 ≤ st → 11 ≤ m)) := by
  set st := blockSum n₀ 0 t
  have hids := cyclotomic_balanced_block_sum_and_diff_identities hn (d := 2) (by decide) hm hcyc hbal
  have hP2 : cycPoly 2 (2 ^ r) (3 ^ m) = 2 ^ r + 3 ^ m := by
    unfold cycPoly; simp [Finset.sum_range_succ]
  have hdiff_id : ((2 ^ r + 3 ^ m : ℕ) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) =
      (blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ) := by
    have h := hids.2.2; rw [hP2] at h; simp at h; exact h
  -- Matching prefix sums & weights across `0..t-1` and `m..m+t-1`:
  have hsum_eq : ∀ k ≤ t, blockSum n₀ m k = blockSum n₀ 0 k := by
    intro k hk; unfold blockSum
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk := Finset.mem_range.mp hj
    rw [zero_add, (hpref j (by omega)).symm]
  have hW_eq : blockWeight n₀ m t = blockWeight n₀ 0 t := by
    unfold blockWeight
    refine Finset.sum_congr rfl (fun j hj => by rw [hsum_eq j (by have := Finset.mem_range.mp hj; omega)])
  have haff0 := exact_block_affine_eq n₀ 0 t
  have haff1 := exact_block_affine_eq n₀ m t
  rw [zero_add] at haff0
  rw [hsum_eq t le_rfl, hW_eq] at haff1
  -- Subtract in `ℤ`: `2^st * (x_{m+t} - x_t) = 3^t * (x_m - x_0)`, and BOTH `x_t, x_{m+t}` are odd!
  have hodd_t : Odd (syracuseIter t n₀) := orbit_odd hodd t
  have hodd_mt : Odd (syracuseIter (m + t) n₀) := orbit_odd hodd (m + t)
  have h2dvd_xt : (2 : ℤ) ∣ ((syracuseIter (m + t) n₀ : ℤ) - (syracuseIter t n₀ : ℤ)) := by
    rcases hodd_t with ⟨a, ha⟩; rcases hodd_mt with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
  have hdvd_mul : ((2 ^ (st + 1) : ℕ) : ℤ) ∣ ((3 ^ t : ℕ) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) := by
    rcases h2dvd_xt with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h0z : ((2 ^ st : ℕ) : ℤ) * (syracuseIter t n₀ : ℤ) =
        ((3 ^ t : ℕ) : ℤ) * (n₀ : ℤ) + (blockWeight n₀ 0 t : ℤ) := by exact_mod_cast haff0
    have h1z : ((2 ^ st : ℕ) : ℤ) * (syracuseIter (m + t) n₀ : ℤ) =
        ((3 ^ t : ℕ) : ℤ) * (syracuseIter m n₀ : ℤ) + (blockWeight n₀ 0 t : ℤ) := by exact_mod_cast haff1
    have hpow : ((2 ^ (st + 1) : ℕ) : ℤ) = ((2 ^ st : ℕ) : ℤ) * 2 := by
      push_cast; rw [pow_succ]
    rw [hpow]
    calc ((3 ^ t : ℕ) : ℤ) * ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ))
        = ((2 ^ st : ℕ) : ℤ) * ((syracuseIter (m + t) n₀ : ℤ) - (syracuseIter t n₀ : ℤ)) := by linarith
      _ = ((2 ^ st : ℕ) : ℤ) * (2 * q) := by rw [hq]
      _ = ((2 ^ st : ℕ) : ℤ) * 2 * q := by ring
  have hdvd_dx : ((2 ^ (st + 1) : ℕ) : ℤ) ∣ ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) :=
    int_dvd_of_nat_coprime (Nat.Coprime.pow (st + 1) t (by decide)) hdvd_mul
  -- Lower bound `|(W_0 : ℤ) - W_1|`:
  have hne0 : ((syracuseIter m n₀ : ℤ) - (n₀ : ℤ)) ≠ 0 := by omega
  have habs_dx : ((2 ^ (st + 1) : ℕ) : ℤ) ≤ |(syracuseIter m n₀ : ℤ) - (n₀ : ℤ)| := by
    rcases hdvd_dx with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; exact hne0 hq
    rw [hq, int_abs_mul]
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    have hp : (0 : ℤ) ≤ ((2 ^ (st + 1) : ℕ) : ℤ) := by positivity
    rw [abs_of_nonneg hp]; nlinarith
  have hbound_W : ((2 ^ (st + 1) * (2 ^ r + 3 ^ m) : ℕ) : ℤ) ≤
      |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| := by
    rw [← hdiff_id, int_abs_mul]
    have hpos : (0 : ℤ) ≤ ((2 ^ r + 3 ^ m : ℕ) : ℤ) := by positivity
    rw [abs_of_nonneg hpos, Nat.cast_mul, mul_comm ((2 ^ r + 3 ^ m : ℕ) : ℤ)]
    exact mul_le_mul_of_nonneg_right habs_dx hpos
  -- Arbitrary-`v` prefix ceiling `2 ^ (st + m) < 3 ^ (m - 1)`:
  have harb_ceil : 2 ^ (st + m) < 3 ^ (m - 1) := by
    have hs0 := blockWeight_arbitrary_v_sandwich hodd 0 m hm
    have hs1 := blockWeight_arbitrary_v_sandwich hodd m m hm
    have hb0 := hbal 0 (by omega); simp only [zero_mul] at hb0
    have hb1 := hbal 1 (by omega); simp only [one_mul] at hb1
    rw [hb0] at hs0; rw [hb1] at hs1
    set Wlo := 3 ^ m - 2 ^ m
    set Whi := 3 ^ (m - 1) + 2 ^ (r - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1))
    have hgap : |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| ≤ ((Whi - Wlo : ℕ) : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have hle_nat : 2 ^ (st + 1) * (2 ^ r + 3 ^ m) ≤ Whi - Wlo := by
      exact_mod_cast le_trans hbound_W hgap
    -- Note `Whi - Wlo < 2 ^ (r - m + 1) * 3 ^ (m - 1)` since `3^(m-1) ≤ 3^m - 2^m` (for `m ≥ 1`)!
    have hW_lt : Whi - Wlo < 2 ^ (r - m + 1) * 3 ^ (m - 1) := by
      have h3m_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h2m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have h2le3 : 2 ^ (m - 1) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_left (by decide) (m - 1)
      have h3_le_Wlo : 3 ^ (m - 1) ≤ Wlo := by omega
      have hsub_lt : 2 ^ (r - m + 1) * (3 ^ (m - 1) - 2 ^ (m - 1)) < 2 ^ (r - m + 1) * 3 ^ (m - 1) := by
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
        have : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
        omega
      omega
    have hstrict : 2 ^ (st + 1) * 2 ^ r < 2 ^ (r - m + 1) * 3 ^ (m - 1) := by
      have h1 : 2 ^ (st + 1) * 2 ^ r < 2 ^ (st + 1) * (2 ^ r + 3 ^ m) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
      exact lt_trans h1 (lt_of_le_of_lt hle_nat hW_lt)
    have hr_ge : m ≤ r := hs0.1
    have hmul : 2 ^ (st + m) * 2 ^ (r - m + 1) < 3 ^ (m - 1) * 2 ^ (r - m + 1) := by
      have hpow_l : 2 ^ (st + m) * 2 ^ (r - m + 1) = 2 ^ (st + 1) * 2 ^ r := by
        rw [← pow_add, ← pow_add, show st + m + (r - m + 1) = st + 1 + r by omega]
      rw [hpow_l, mul_comm (3 ^ (m - 1))]; exact hstrict
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- `{1, 2}` prefix ceiling & `1 ≤ st ⇒ 11 ≤ m`:
  have h12_ceil : (∀ j < 2 * m, orbitVal n₀ j ≤ 2) →
      2 ^ (st + (2 * m - r)) < 3 ^ (2 * m - r) ∧ (1 ≤ st → 11 ≤ m) := by
    intro hvle2
    have hr_bd : m ≤ r ∧ r ≤ 2 * m := by
      have h1 : ∑ _j ∈ Finset.range m, 1 ≤ blockSum n₀ 0 m :=
        Finset.sum_le_sum (fun j _ => orbitVal_pos hodd (0 + j))
      have h2 : blockSum n₀ 0 m ≤ ∑ _j ∈ Finset.range m, 2 :=
        Finset.sum_le_sum (fun j hj => hvle2 (0 + j) (by have := Finset.mem_range.mp hj; omega))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1 h2
      have h0 := hbal 0 (by omega); simp only [zero_mul] at h0
      omega
    set a := 2 * m - r
    set b := r - m
    have hab_m : m = a + b := by omega
    have hab_r : r = a + 2 * b := by omega
    set Wmin := 3 ^ (a + b) + 2 ^ (a + 2 * b) - 2 * 2 ^ a * 3 ^ b
    set Wmax := 2 * 3 ^ a * 4 ^ b - 3 ^ (a + b) - 2 ^ (a + 2 * b)
    have hW0 := blockWeight_one_two_exact_sandwich hodd m 0 a b hab_m
      (by have := hbal 0 (by omega); simpa [hab_r] using this)
      (fun j hj => hvle2 (0 + j) (by omega))
    have hW1 := blockWeight_one_two_exact_sandwich hodd m m a b hab_m
      (by have := hbal 1 (by omega); simpa [hab_r] using this)
      (fun j hj => hvle2 (m + j) (by omega))
    have hgap : |(blockWeight n₀ 0 m : ℤ) - (blockWeight n₀ m m : ℤ)| ≤ ((Wmax - Wmin : ℕ) : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have hcomb : 2 ^ (st + 1) * (2 ^ r + 3 ^ m) ≤ 2 * ((3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) := by
      have h := le_trans hbound_W hgap
      have hnat : 2 ^ (st + 1) * (2 ^ r + 3 ^ m) ≤ Wmax - Wmin := by exact_mod_cast h
      rwa [one_two_endpoints_spread a b] at hnat
    have h2st_a : 2 ^ (st + a) < 3 ^ a := by
      have hlt1 : 2 ^ (st + 1) * 2 ^ r < 2 * 3 ^ a * 4 ^ b := by
        have h1 : 2 ^ (st + 1) * 2 ^ r < 2 ^ (st + 1) * (2 ^ r + 3 ^ m) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
        have h2 : 2 * ((3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) ≤ 2 * 3 ^ a * 4 ^ b := by
          have : (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) ≤ 3 ^ a * 4 ^ b :=
            Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
          linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 hcomb) h2
      have h2r_eq : 2 ^ r = 2 ^ a * 4 ^ b := by rw [hab_r, pow_add, pow_mul]; norm_num
      rw [h2r_eq] at hlt1
      have hmul : 2 ^ (st + a) * (2 * 4 ^ b) < 3 ^ a * (2 * 4 ^ b) := by
        have hl : 2 ^ (st + a) * (2 * 4 ^ b) = 2 ^ (st + 1) * (2 ^ a * 4 ^ b) := by
          rw [pow_succ, pow_add]; ring
        rw [hl]; linarith
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hm11 : 1 ≤ st → 11 ≤ m := by
      intro hst1
      have h4 : 4 ≤ 2 ^ (st + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (st + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4comb : 2 * (2 ^ r + 3 ^ m) ≤ (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := by
        have h1 : 4 * (2 ^ r + 3 ^ m) ≤ 2 * ((3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) :=
          le_trans (Nat.mul_le_mul_right _ h4) hcomb
        omega
      by_contra hlt
      have hchk : ∀ a ∈ List.range 11, ∀ b ∈ List.range 11,
          a + b ≤ 10 → 3 ^ (a + b) < 2 ^ (a + 2 * b) →
          (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) < 2 * (2 ^ (a + 2 * b) + 3 ^ (a + b)) := by
        decide
      have hfail := hchk a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
        (by omega) (by rw [← hab_m, ← hab_r]; exact hids.1)
      rw [hab_m, hab_r] at h4comb
      omega
    exact ⟨h2st_a, hm11⟩
  exact ⟨hdvd_dx, hbound_W, harb_ceil, h12_ceil⟩

end ModThreeAndPrefixRigidity

/-!
## §5. Mandatory Double Brutal Falsification (`ℤ_{(2)}` Balanced Cycles at `d = 2, 3, 4` + `3x - 1`)
-/

section DoubleFalsification

/-- Accelerated `3x - 1` odd step for sharp contrast. -/
def syrMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- Exact positive `ℤ_{(2)}` rational `3x + 1` balanced-block cycle verifier: checks closure,
step-by-step oddness, AND primitivity `x_m ≠ x_0`! -/
def stepZ2List : List ℕ → ℕ → ℕ → Option ℕ
  | [], pCur, _ => some pCur
  | v₀ :: vs, pCur, q =>
    let y := 3 * pCur + q
    let d := 2 ^ v₀
    if y % d = 0 ∧ (y / d) % 2 = 1 then stepZ2List vs (y / d) q else none

def IsZ2PrimitiveBalancedCycle (v : List ℕ) (m p0 pm q : ℕ) : Prop :=
  0 < p0 ∧ q % 2 = 1 ∧ pm ≠ p0 ∧
  stepZ2List (v.take m) p0 q = some pm ∧
  stepZ2List (v.drop m) pm q = some p0

/-- **Theorem 5.1 (`double_falsification_cyclotomic_balanced_blocks`) — Complete Double Falsification**:
1. **`3x - 1` Contrast**: `{5, 7}` (`K = 2`) & `{17..91}` (`K = 7`).
2. **SIX Explicit Primitive Positive `ℤ_{(2)}` Balanced-Block `3x + 1` Rational Cycles**:
   - `d = 2, m = 3, r = 5` (`[JC2B]` `v = [1,2,2, 2,1,2]`, `x_0 = 1549/295 ≠ 1519/295 = x_3`):
     falsifies `m = 3` arbitrary-`v` AND `{1, 2}` kills!
   - `d = 3, m = 2, r = 4` (`v = [1,3, 2,2, 3,1]`, `x_0 = 4229/3367 ≠ 3431/3367 = x_2`):
     falsifies `d = 3, m = 2` arbitrary-`v` kill!
   - `d = 4, m = 3, r = 5` (`v = [1,2,2, 2,1,2, 2,2,1, 1,3,1]`, `x_0 = 10739/1753 ≠ 10321/1753 = x_3`):
     falsifies `d = 4, m = 3` arbitrary-`v` kill!
   - `d = 2, m = 4, r = 7` (`v = [1,2,2,2, 1,1,3,2]`, `v_0 = v_4 = 1`, `v_3 = v_7 = 2`, `x_0 = 19573/9823`):
     falsifies BOTH `m = 4` arbitrary-`v` kill AND `s_t = 0` common-prefix rigidity!
   - `d = 2, m = 5, r = 8` (`v = [1,2,1,2,2, 2,1,2,1,2]`, `{1,2}`, `v_4 = v_9 = 2`, `x_0 = 185293/6487`):
     falsifies `m = 5` arbitrary-`v`, `{1, 2}`, AND mod-`3` `6 ∣ diff` kills!
   - `d = 2, m = 7, r = 12` (`v = [1,1,2,2,2,2,2, 1,2,2,1,2,2,2]`, `{1,2}`, `v_0 = v_7 = 1`, `v_6 = v_13 = 2`):
     falsifies `m = 7` ALL-`d`, mod-`4` (`m ≤ 10`), AND mod-`3` (`m ≤ 12`) kills!
   Proving `ℤ`-integrality is 100% essential for EVERY theorem in §§2–4! -/
theorem double_falsification_cyclotomic_balanced_blocks :
    (syrMinusStep 5 = 7 ∧ syrMinusStep 7 = 5 ∧ syrMinusStep 91 = 17) ∧
    IsZ2PrimitiveBalancedCycle [1, 2, 2, 2, 1, 2] 3 1549 1519 295 ∧
    IsZ2PrimitiveBalancedCycle [1, 3, 2, 2, 3, 1] 2 4229 3431 3367 ∧
    IsZ2PrimitiveBalancedCycle [1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 3, 1] 3 10739 10321 1753 ∧
    IsZ2PrimitiveBalancedCycle [1, 2, 2, 2, 1, 1, 3, 2] 4 19573 20137 9823 ∧
    IsZ2PrimitiveBalancedCycle [1, 2, 1, 2, 2, 2, 1, 2, 1, 2] 5 185293 183967 6487 ∧
    IsZ2PrimitiveBalancedCycle [1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2] 7 30358513 28915309 11994247 := by
  unfold IsZ2PrimitiveBalancedCycle
  decide

end DoubleFalsification

/-!
## §6. Master Capstone
-/

/-- **Master Capstone (`cyclotomic_balanced_block_cycles_prefix_rigidity_master`)**:
bundles all Phase 25 Pillar 2 Wave 7 pure-algebraic ALL-`d`, ALL-`m` cyclotomic balanced-block
obstructions, mod-`3`/mod-`4`/prefix rigidity theorems, and their 6-witness `ℤ_{(2)}` + `3x - 1`
double falsification. -/
theorem cyclotomic_balanced_block_cycles_prefix_rigidity_master :
    -- 1. ALL-`d` (`∀ d ≥ 2`), ALL-`r`, ARBITRARY-`v` kill of `m ∈ {1, 2, 3}` (`K = d, 2d, 3d`)
    (∀ n₀ d m r, 0 < n₀ → Odd n₀ → 2 ≤ d → 1 ≤ m → m ≤ 3 →
      syracuseIter (d * m) n₀ = n₀ → syracuseIter m n₀ ≠ n₀ →
      (∀ i < d, blockSum n₀ (i * m) m = r) → False) ∧
    -- 2. ALL-`d` (`∀ d ≥ 2`) `{1, 2}` hyperbolic obstruction & complete `m ≤ 7` kill
    (∀ n₀ d m r, 0 < n₀ → Odd n₀ → 2 ≤ d → 1 ≤ m →
      syracuseIter (d * m) n₀ = n₀ → syracuseIter m n₀ ≠ n₀ →
      (∀ i < d, blockSum n₀ (i * m) m = r) → (∀ j < d * m, orbitVal n₀ j ≤ 2) →
      2 ^ (2 * m - r) * 4 ^ (r - m) < (3 ^ (2 * m - r) - 2 ^ (2 * m - r)) * (4 ^ (r - m) - 3 ^ (r - m)) ∧
      2 ≤ 2 * m - r ∧ 2 ≤ r - m ∧ 8 ≤ m) ∧
    -- 3. ALL-`m` balanced-half same-end-parity `{1, 2}` kill through `m ≤ 12` (`K ≤ 24`)
    (∀ n₀ m r, 0 < n₀ → Odd n₀ → 1 ≤ m → m ≤ 12 →
      syracuseIter (2 * m) n₀ = n₀ → syracuseIter m n₀ ≠ n₀ →
      (∀ i < 2, blockSum n₀ (i * m) m = r) → (∀ j < 2 * m, orbitVal n₀ j ≤ 2) →
      orbitVal n₀ (m - 1) % 2 = orbitVal n₀ (2 * m - 1) % 2 → False) ∧
    -- 4. ALL-`m`, ARBITRARY-`v` doubled-modulus common-prefix ceiling `2^(s_t + m) < 3^(m - 1)`
    (∀ n₀ m r t, 0 < n₀ → Odd n₀ → 1 ≤ m →
      syracuseIter (2 * m) n₀ = n₀ → syracuseIter m n₀ ≠ n₀ →
      (∀ i < 2, blockSum n₀ (i * m) m = r) →
      (∀ j < t, orbitVal n₀ j = orbitVal n₀ (m + j)) →
      2 ^ (blockSum n₀ 0 t + m) < 3 ^ (m - 1)) ∧
    -- 5. Complete 6-witness `ℤ_{(2)}` + `3x - 1` double falsification
    (syrMinusStep 5 = 7 ∧
     IsZ2PrimitiveBalancedCycle [1, 2, 2, 2, 1, 2] 3 1549 1519 295 ∧
     IsZ2PrimitiveBalancedCycle [1, 3, 2, 2, 3, 1] 2 4229 3431 3367 ∧
     IsZ2PrimitiveBalancedCycle [1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2] 7 30358513 28915309 11994247) := by
  refine ⟨fun _ _ _ _ hn hodd hd hm1 hm3 hcyc hprim hbal =>
      no_primitive_all_d_balanced_block_m_le_three_arbitrary_v hn hodd hd hm1 hm3 hcyc hprim hbal,
    fun _ _ _ _ hn hodd hd hm hcyc hprim hbal hv =>
      all_d_one_two_balanced_block_hyperbolic_obstruction_and_m_le_seven hn hodd hd hm hcyc hprim hbal hv,
    fun _ _ _ hn hodd hm1 hm12 hcyc hprim hbal hv hend =>
      balanced_half_one_two_same_end_parity_kills_m_le_twelve hn hodd hm1 hm12 hcyc hprim hbal hv hend,
    fun _ _ _ _ hn hodd hm hcyc hprim hbal hpref =>
      (balanced_half_common_prefix_two_adic_rigidity hn hodd hm hcyc hprim hbal hpref).2.2.1,
    ?_⟩
  have h := double_falsification_cyclotomic_balanced_blocks
  exact ⟨h.1.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩

end CyclotomicBalancedBlockCyclesPrefixRigidityAndModThreeFourAllDAllMZeroPNT

end
