module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.LinearCombination

/-!
# Phase 25 Pillar 2 Wave 9: Universal ALL-`(u, r)` Two-Block `m`-Circuit Conservation Laws & Complete 4-Parameter Zero-Baker Annihilation of ALL Balanced Two-Block `2r`-Circuits (`∀ r ≥ 3`, ALL `a, d, δ, Δ ≥ 1`)

Proves two universal `2×2` block-recurrence conservation laws holding for **ALL** two-block
`(u, r)` equal-ascent and equal-drop `(u + r)`-circuits (`∀ u, r ≥ 1`), and derives **TWO
COMPLETELY UNCONDITIONAL 4-PARAMETER ZERO-BAKER ANNIHILATION THEOREMS** ruling out **100%** of
all balanced two-block `2r`-circuits for **EVERY `r ≥ 3`** (`m = 6, 8, 10, 12, ...`) and **EVERY**
unbounded `(a, d, δ)` / `(a, d, Δ) ∈ ℕ_{≥ 1}^3` — ZERO Baker, ZERO sieves, ZERO PNT, ZERO
case-splits — plus `r = 2` (`m = 4`) annihilations and full `m = 4, 6` `ℤ_{(2)}` + `3x - 1`
double brutal falsification!

## Main Results

1. **§0. Universal Linear-Block Recurrence & Geometric-Sum Factoring Engine (`geomSumW9`, `linear_block_recurrence_w9`)**:
   - `geomSumW9 x y r := ∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j)` satisfying exact `ℕ` and `ℤ`
     identities `(x - y) * geomSumW9 x y r = x ^ r - y ^ r`.
   - `linear_block_recurrence_w9`: any `L`-step affine recurrence `2^P Z_{j+1} - 3^Q Z_j = R` collapses
     to `2^(P * L) Z_L - 3^(Q * L) Z_0 = R * geomSumW9 (2^P) (3^Q) L`.

2. **§1. ALL-`(u, r)` Two-Block Equal-Ascent `m`-Circuits (`a_j = a`, `u` drops `d`, `r` drops `d + δ`)**:
   - **THEOREM 1 (`two_block_equal_ascent_exact_conservation_and_divisibility`)**:
     `D * ((2^(d+δ+a) - 3^a) * w_u - (2^(d+δ) - 1)) = 2^((d+δ+a)*r + d) * (3^a - 2^a) * (2^δ - 1) * geomSumW9 (2^(d+a)) (3^a) u`,
     yielding `D ∣ (3^a - 2^a) * (2^δ - 1) * geomSumW9 (2^(d+a)) (3^a) u`!
   - **THEOREM 2 (`no_balanced_two_block_equal_ascent_r_ge_3_all_params`)**:
     **COMPLETE 4-PARAMETER ANNIHILATION**: for **EVERY `r ≥ 3, a ≥ 1, d ≥ 1, δ ≥ 1`**,
     `4 * T[0] < H[1]`, `4 * T[j] ≤ H[j]` (`1 ≤ j ≤ r - 2`), `4 * T[r - 1] < H[r - 1]` ⇒
     `RHS < H_r ≤ D` ⇒ **`False`** (100% IMPOSSIBLE, ZERO Baker, ZERO search!)!
   - **THEOREM 3 (`no_balanced_two_block_equal_ascent_r2_of_two_mul_three_pow_le`)**:
     For `r = 2` (`m = 4`), ALL `a, d, δ ≥ 1` with `2 * 3^a ≤ 2^(a + d)`: **`False`**!

3. **§2. ALL-`(u, r)` Two-Block Equal-Drop `m`-Circuits (`d_j = d`, `u` ascents `a`, `r` ascents `a + Δ`)**:
   - **THEOREM 4 (`two_block_equal_drop_exact_conservation_and_divisibility`)**:
     `D * (2^Δ * (2^d - 1) - (2^(d+a+Δ) - 3^(a+Δ)) * (2^Δ * w_u)) = 2^((d+a+Δ)*r) * 3^a * (2^d - 1) * (3^Δ - 2^Δ) * geomSumW9 (2^(d+a)) (3^a) u`,
     yielding `D ∣ (2^d - 1) * (3^Δ - 2^Δ) * geomSumW9 (2^(d+a)) (3^a) u`!
   - **THEOREM 5 (`no_balanced_two_block_equal_drop_r_ge_3_all_params`)**:
     **COMPLETE 4-PARAMETER ANNIHILATION**: for **EVERY `r ≥ 3, a ≥ 1, d ≥ 1, Δ ≥ 1`**,
     `4 * T[0] ≤ H[1]`, `4 * T[j] ≤ H[j]` (`1 ≤ j ≤ r - 2`), `4 * T[r - 1] < H[r - 1]` ⇒
     `RHS < H_r ≤ D` ⇒ **`False`** (100% IMPOSSIBLE, ZERO Baker, ZERO search!)!
   - **THEOREM 6 (`no_balanced_two_block_equal_drop_r2_unit_gap`)**:
     For `r = 2` (`m = 4`), `Δ = 1`, ALL `a ≥ 1, d ≥ 1` (pure AM-GM `2 * 2^d * 3^a ≤ 2^(2d) + 3^(2a)`): **`False`**!

4. **§3. Mandatory Double Brutal Falsification (`3x - 1` + ALL 6 Explicit `m = 4, 6` Positive `ℤ_{(2)}` Balanced Two-Block Rational Cycles) & Wave 9 Master Capstone**.
-/

@[expose] public section

namespace TwoBlockBalancedMCircuitConservationAndCompleteAnnihilationZeroPNT

/-! ## §0. General `m`-Circuit Framework, Geometric-Sum Engine, & Linear-Block Recurrence -/

section BlockFramework

/-- Self-contained positive `3x + 1` general `m`-circuit (`m ≥ 2`, odd valleys `w : Fin m → ℕ`). -/
structure W9GeneralMCircuitPos (m : ℕ) where
  hm : 2 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hw_odd : ∀ j, w j % 2 = 1
  hstep : ∀ j : Fin m,
    3 ^ a j * w j - 1 = 2 ^ d j * (2 ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
      w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

/-- Pure-`ℕ` geometric sum `∑_{j < r} x^j * y^(r - 1 - j)`. -/
def geomSumW9 (x y r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j)

private lemma geomSumW9_zero (x y : ℕ) : geomSumW9 x y 0 = 0 := by
  simp [geomSumW9]

private lemma geomSumW9_succ (x y r : ℕ) :
    geomSumW9 x y (r + 1) = x ^ r + y * geomSumW9 x y r := by
  unfold geomSumW9
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < r := Finset.mem_range.mp hj
  have hexp : r - j = (r - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']
  ring

private lemma geomSumW9_succ_alt (x y r : ℕ) :
    geomSumW9 x y (r + 1) = x * geomSumW9 x y r + y ^ r := by
  induction r with
  | zero => simp [geomSumW9]
  | succ r ih =>
      conv_lhs => rw [geomSumW9_succ, ih]
      conv_rhs => rw [geomSumW9_succ]
      rw [pow_succ', pow_succ']
      ring

private lemma geomSumW9_mul_sub_int (x y r : ℕ) :
    ((x : ℤ) - (y : ℤ)) * (geomSumW9 x y r : ℤ) = (x : ℤ) ^ r - (y : ℤ) ^ r := by
  induction r with
  | zero => simp [geomSumW9_zero]
  | succ r ih =>
      rw [geomSumW9_succ]
      push_cast
      calc ((x : ℤ) - (y : ℤ)) * ((x : ℤ) ^ r + (y : ℤ) * (geomSumW9 x y r : ℤ))
          = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * (((x : ℤ) - (y : ℤ)) * (geomSumW9 x y r : ℤ)) := by ring
        _ = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * ((x : ℤ) ^ r - (y : ℤ) ^ r) := by rw [ih]
        _ = (x : ℤ) ^ (r + 1) - (y : ℤ) ^ (r + 1) := by rw [pow_succ', pow_succ']; ring

private lemma geomSumW9_mul_sub_nat {x y : ℕ} (hyx : y ≤ x) (r : ℕ) :
    (x - y) * geomSumW9 x y r = x ^ r - y ^ r := by
  have hpow : y ^ r ≤ x ^ r := Nat.pow_le_pow_left hyx r
  zify [hyx, hpow]
  exact geomSumW9_mul_sub_int x y r

private lemma geomSumW9_pos {x y r : ℕ} (hx : 0 < x) (hr : 1 ≤ r) : 0 < geomSumW9 x y r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1 + r' = r' + 1 by omega, geomSumW9_succ]
  have : 0 < x ^ r' := pow_pos hx r'
  omega

/-- **Universal `L`-Step Linear-Block Recurrence Engine**:
If `∀ j < L, 2^P * Z (j + 1) - 3^Q * Z j = R`, then
`2^(P * L) * Z L - 3^(Q * L) * Z 0 = R * geomSumW9 (2^P) (3^Q) L`! -/
private lemma linear_block_recurrence_w9 (P Q : ℕ) (R : ℤ) (Z : ℕ → ℤ) :
    ∀ L : ℕ, (∀ j, j < L → (2 : ℤ) ^ P * Z (j + 1) - (3 : ℤ) ^ Q * Z j = R) →
      (2 : ℤ) ^ (P * L) * Z L - (3 : ℤ) ^ (Q * L) * Z 0 =
        R * (geomSumW9 (2 ^ P) (3 ^ Q) L : ℤ) := by
  intro L
  induction L with
  | zero =>
      intro _
      simp [geomSumW9_zero]
  | succ L ih =>
      intro hrec
      have hprev := ih (fun j hj => hrec j (by omega))
      have hlast := hrec L (by omega)
      rw [geomSumW9_succ]
      push_cast
      have h2L : (2 : ℤ) ^ (P * (L + 1)) = (2 : ℤ) ^ (P * L) * (2 : ℤ) ^ P := by
        rw [← pow_add, show P * L + P = P * (L + 1) by ring]
      have h2Lp : ((2 : ℤ) ^ P) ^ L = (2 : ℤ) ^ (P * L) := by rw [← pow_mul]
      have h3L : (3 : ℤ) ^ (Q * (L + 1)) = (3 : ℤ) ^ Q * (3 : ℤ) ^ (Q * L) := by
        rw [← pow_add, show Q + Q * L = Q * (L + 1) by ring]
      rw [h2L, h2Lp, h3L]
      linear_combination (2 : ℤ) ^ (P * L) * hlast + (3 : ℤ) ^ Q * hprev

/-- Universal strict inequality `3 ^ (∑ a_j) < 2 ^ (∑ (a_j + d_j))` for every `W9GeneralMCircuitPos m`. -/
private lemma w9_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W9GeneralMCircuitPos m) :
    3 ^ (∑ j : Fin m, c.a j) < 2 ^ (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm := c.hm
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  have hy_pos : ∀ j : Fin m, 0 < y j := by
    intro j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2 : 2 ≤ 2 ^ c.a j := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    have hmul : 2 ≤ 2 ^ c.a j * c.w j := by nlinarith
    show 0 < 2 ^ c.a j * c.w j - 1
    omega
  have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j
    have hs := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2a_lt : 2 ^ c.a j < 3 ^ c.a j := Nat.pow_lt_pow_left (by decide) (by have := c.ha_pos j; omega)
    have h3w_ge : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2w_ge : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hid : 3 ^ c.a j * (2 ^ c.a j * c.w j - 1) + (3 ^ c.a j - 2 ^ c.a j) =
        2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      zify [h2w_ge, h3w_ge, le_of_lt h2a_lt]
      ring
    have hdiff_pos : 0 < 3 ^ c.a j - 2 ^ c.a j := Nat.sub_pos_of_lt h2a_lt
    have hmul_eq : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
      rw [hs, ← mul_assoc, ← pow_add]
    show 3 ^ c.a j * (2 ^ c.a j * c.w j - 1) < 2 ^ (c.a j + c.d j) * y (nxt j)
    omega
  have hprod_lt : ∏ j : Fin m, (3 ^ c.a j * y j) < ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) := by
    let j0 : Fin m := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hrest : ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) ≤
        ∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j)) :=
      Finset.prod_le_prod (fun j _ => le_of_lt (hstep_lt j))
    have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) := by
      have hgen : ∀ (s : Finset (Fin m)), 0 < ∏ j ∈ s, (3 ^ c.a j * y j) := fun s =>
        Finset.induction_on s (by simp) (fun a s ha ih => by
          rw [Finset.prod_insert ha]
          exact Nat.mul_pos (Nat.mul_pos (by positivity) (hy_pos a)) ih)
      exact hgen _
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hstep_lt j0) hpos_rest)
      (Nat.mul_le_mul_left _ hrest)
  have hbij : Function.Bijective nxt := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hv : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
      apply Fin.ext
      by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
      · have hj' : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
      · have hi' : i.1 + 1 = m := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
      · have hi' : i.1 + 1 = m := by omega
        have hj' : j.1 + 1 = m := by omega
        omega
    · intro j
      by_cases hj0 : j.1 = 0
      · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
        show (m - 1 + 1) % m = j.1
        rw [show m - 1 + 1 = m by omega, Nat.mod_self, hj0]
      · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
        show (j.1 - 1 + 1) % m = j.1
        rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hy_prod_eq : ∏ j : Fin m, y (nxt j) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt hbij _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod_eq,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Linearize step `j` (modulo `m`) of a `W9GeneralMCircuitPos m` into `ℤ`. -/
private lemma w9_step_int {m : ℕ} (c : W9GeneralMCircuitPos m) (j : Fin m) :
    (2 : ℤ) ^ c.d j * (2 : ℤ) ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
        (c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℤ) -
      (3 : ℤ) ^ c.a j * (c.w j : ℤ) =
    (2 : ℤ) ^ c.d j - 1 := by
  have hm := c.hm
  have hs := c.hstep j
  have hwj : 1 ≤ c.w j := by have := c.hw_odd j; omega
  have hwn : 1 ≤ c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    have := c.hw_odd ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩; omega
  have hL : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hwj
  have hR : 1 ≤ 2 ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
      c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Nat.mul_pos (by positivity) hwn
  zify [hL, hR] at hs
  linarith

/-- Sum of a two-block function `f : Fin (u + r) → ℕ` taking `x` on `< u` and `y` on `≥ u`. -/
private lemma sum_fin_two_block_w9 {u r : ℕ} (f : Fin (u + r) → ℕ) (x y : ℕ)
    (h1 : ∀ j : Fin (u + r), j.1 < u → f j = x)
    (h2 : ∀ j : Fin (u + r), u ≤ j.1 → f j = y) :
    (∑ j : Fin (u + r), f j) = u * x + r * y := by
  have hsplit : ∑ j : Fin (u + r), f j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (u + r) => j.1 < u), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (u + r) => ¬(j.1 < u)), f j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (u + r) => j.1 < u) f).symm
  rw [hsplit]
  have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (u + r) => j.1 < u), f j =
      (Finset.univ.filter (fun j : Fin (u + r) => j.1 < u)).card * x := by
    rw [Finset.sum_congr rfl (fun j hj => h1 j (Finset.mem_filter.mp hj).2),
        Finset.sum_const, smul_eq_mul]
  have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (u + r) => ¬(j.1 < u)), f j =
      (Finset.univ.filter (fun j : Fin (u + r) => ¬(j.1 < u))).card * y := by
    rw [Finset.sum_congr rfl (fun j hj => h2 j (by have := (Finset.mem_filter.mp hj).2; omega)),
        Finset.sum_const, smul_eq_mul]
  have hcard1 : (Finset.univ.filter (fun j : Fin (u + r) => j.1 < u)).card = u := by
    have hbij : (Finset.univ.filter (fun j : Fin (u + r) => j.1 < u)).card =
        (Finset.range u).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        have hklt : k < u := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun j : Fin (u + r) => ¬(j.1 < u))).card = r := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (u + r))))
      (p := fun j : Fin (u + r) => j.1 < u)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [hs1, hs2, hcard1, hcard2]

private lemma two_pow_mod_three_w9 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs with h1 h2 <;> omega

private lemma coprime_two_pow_mul_three_pow_of_sub_w9 {S K e f : ℕ}
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ e * 3 ^ f) := by
  set D := 2 ^ S - 3 ^ K
  have hsub : D + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
  have hD_odd : D % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS
    have h0 := Nat.mod_eq_zero_of_dvd h2
    have h3o : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have h3ndvdD : ¬(3 ∣ D) := by
    intro h3D
    have h3p : 3 ∣ 3 ^ K := by
      calc 3 = 3 ^ 1 := by decide
        _ ∣ 3 ^ K := Nat.pow_dvd_pow 3 hK
    have hm := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
    rw [two_pow_mod_three_w9] at hm
    split_ifs at hm
  have hcop2 : Nat.Coprime D (2 ^ e) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD_odd)).pow_right e
  have hcop3 : Nat.Coprime D (3 ^ f) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3ndvdD).symm.pow_right f
  exact hcop2.mul_right hcop3

/-- **Shared Term-by-Term Summation Lemma for `r ≥ 3`**:
If `4 * T 0 ≤ H 1`, `∀ j ∈ [1..r-2], 4 * T j ≤ H j`, and `4 * T (r - 1) < H (r - 1)`, then
`∑ j < r, T j < ∑ k < r, H k`! -/
private lemma sum_lt_of_shifted_quarter_bounds_clean_w9 {r : ℕ} (hr3 : 3 ≤ r) (T H : ℕ → ℕ)
    (h0 : 4 * T 0 ≤ H 1)
    (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ r - 2 → 4 * T j ≤ H j)
    (hlast : 4 * T (r - 1) < H (r - 1)) :
    (∑ j ∈ Finset.range r, T j) < ∑ k ∈ Finset.range r, H k := by
  have hT_split : ∑ j ∈ Finset.range r, T j =
      (∑ j ∈ Finset.range (r - 2), T (j + 1)) + T 0 + T (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ]; arg 1; rw [h2, Finset.sum_range_succ']
  have hH_split : ∑ k ∈ Finset.range r, H k =
      (∑ k ∈ Finset.range (r - 2), H (k + 1)) + H 0 + H (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ]; arg 1; rw [h2, Finset.sum_range_succ']
  have hmid_sum : 4 * (∑ j ∈ Finset.range (r - 2), T (j + 1)) ≤
      ∑ k ∈ Finset.range (r - 2), H (k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hmid (j + 1) (by omega) (by
      have := Finset.mem_range.mp hj; omega))
  have hH1_le : H 1 ≤ ∑ k ∈ Finset.range (r - 2), H (k + 1) :=
    Finset.single_le_sum (f := fun k => H (k + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [hT_split, hH_split]
  omega

end BlockFramework

/-! ## §1. ALL-`(u, r)` Two-Block Equal-Ascent `m`-Circuits & Complete 4-Parameter `r ≥ 3` Annihilation -/

section TwoBlockEqualAscent

/-- Predicate: `(u + r)`-circuit with uniform ascent `a`, `u` drops of `d`, and `r` drops of `d + δ`. -/
def IsTwoBlockEqualAscent {u r : ℕ} (c : W9GeneralMCircuitPos (u + r)) (a d δ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ δ ∧
  (∀ j : Fin (u + r), c.a j = a) ∧
  (∀ j : Fin (u + r), j.1 < u → c.d j = d) ∧
  (∀ j : Fin (u + r), u ≤ j.1 → c.d j = d + δ)

/-- **THEOREM 1 (ALL-`(u, r)` TWO-BLOCK EQUAL-ASCENT EXACT CONSERVATION & DIVISIBILITY LAW!)**:
For **EVERY `u, r, a, d, δ ≥ 1`** and ANY `(u + r)`-circuit `c` satisfying `IsTwoBlockEqualAscent c a d δ`:
1. `3 ^ ((u + r) * a) < 2 ^ (u * (d + a) + r * (d + δ + a))`;
2. **EXACT `2×2` CONSERVATION IDENTITY**:
   `D * ((2^(d+δ+a) - 3^a) * w_u - (2^(d+δ) - 1)) = 2^((d+δ+a)*r + d) * (3^a - 2^a) * (2^δ - 1) * geomSumW9 (2^(d+a)) (3^a) u`;
3. **UNIVERSAL DIVISIBILITY**:
   `D ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u`! -/
theorem two_block_equal_ascent_exact_conservation_and_divisibility {u r a d δ : ℕ}
    (c : W9GeneralMCircuitPos (u + r)) (hc : IsTwoBlockEqualAscent c a d δ) :
    let K := (u + r) * a
    let S := u * (d + a) + r * (d + δ + a)
    3 ^ K < 2 ^ S ∧
    ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * (c.w ⟨u, by have := hc.2.1; omega⟩ : ℤ) -
        ((2 : ℤ) ^ (d + δ) - 1)) =
      (2 : ℤ) ^ ((d + δ + a) * r + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) *
        (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) ∧
    (2 ^ S - 3 ^ K) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u := by
  intro K S
  obtain ⟨hu, hr, ha, hd, hδ, ha_all, hd1, hd2⟩ := hc
  have hm_pos : 0 < u + r := by omega
  have hsum_a : (∑ j : Fin (u + r), c.a j) = K := by simp [ha_all]; rfl
  have hsum_d : (∑ j : Fin (u + r), c.d j) = u * d + r * (d + δ) :=
    sum_fin_two_block_w9 c.d d (d + δ) hd1 hd2
  have hsum_ad : (∑ j : Fin (u + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (u + r) * a + (u * d + r * (d + δ)) = u * (d + a) + r * (d + δ + a)
    ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w9_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  -- Define cyclic valley sequence `Z k = w (k % (u + r))`!
  let Z : ℕ → ℤ := fun k => (c.w ⟨k % (u + r), Nat.mod_lt k hm_pos⟩ : ℤ)
  -- Block 1 (`u` steps `0 .. u - 1`): `2^((d+a)*u) * Z u - 3^(a*u) * Z 0 = (2^d - 1) * G_u`!
  have hblk1 : (2 : ℤ) ^ ((d + a) * u) * Z u - (3 : ℤ) ^ (a * u) * Z 0 =
      ((2 : ℤ) ^ d - 1) * (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    apply linear_block_recurrence_w9 (d + a) a ((2 : ℤ) ^ d - 1) Z u
    intro j hj
    have hst := w9_step_int c ⟨j, by omega⟩
    rw [ha_all _, ha_all _, hd1 ⟨j, by omega⟩ hj] at hst
    have hZ1 : Z (j + 1) = (c.w ⟨(j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
    have hZ0 : Z j = (c.w ⟨j, by omega⟩ : ℤ) := by
      dsimp only [Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hZ1, hZ0, pow_add 2 d a]
    exact hst
  -- Block 2 (`r` steps `u .. u + r - 1`): `2^((d+δ+a)*r) * Z (u + r) - 3^(a*r) * Z u = (2^(d+δ) - 1) * G_r`!
  let Z2 : ℕ → ℤ := fun k => Z (u + k)
  have hblk2 : (2 : ℤ) ^ ((d + δ + a) * r) * Z 0 - (3 : ℤ) ^ (a * r) * Z u =
      ((2 : ℤ) ^ (d + δ) - 1) * (geomSumW9 (2 ^ (d + δ + a)) (3 ^ a) r : ℤ) := by
    have hrec := linear_block_recurrence_w9 (d + δ + a) a ((2 : ℤ) ^ (d + δ) - 1) Z2 r (by
      intro j hj
      have hst := w9_step_int c ⟨u + j, by omega⟩
      rw [ha_all _, ha_all _, hd2 ⟨u + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ1 : Z2 (j + 1) = (c.w ⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z2 j = (c.w ⟨u + j, by omega⟩ : ℤ) := by
        dsimp only [Z2, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 (d + δ) a]
      exact hst)
    have hZ2_r : Z2 r = Z 0 := by
      dsimp only [Z2, Z]; congr 2; exact Fin.ext (by simp)
    have hZ2_0 : Z2 0 = Z u := by dsimp only [Z2]; rw [add_zero]
    rwa [hZ2_r, hZ2_0] at hrec
  -- Eliminate `Z 0` and substitute `(2^(d+δ+a) - 3^a) * G_r = 2^((d+δ+a)*r) - 3^(a*r)`!
  have hG1 := geomSumW9_mul_sub_int (2 ^ (d + a)) (3 ^ a) u
  have hG2 := geomSumW9_mul_sub_int (2 ^ (d + δ + a)) (3 ^ a) r
  push_cast at hG1 hG2
  rw [← pow_mul, ← pow_mul] at hG1 hG2
  have hZu : Z u = (c.w ⟨u, by omega⟩ : ℤ) := by
    dsimp only [Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * (c.w ⟨u, by omega⟩ : ℤ) -
        ((2 : ℤ) ^ (d + δ) - 1)) =
      (2 : ℤ) ^ ((d + δ + a) * r + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) *
        (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    rw [← hZu]
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a) * u) * (2 : ℤ) ^ ((d + δ + a) * r) := by
      rw [← pow_add]; congr 1; show u * (d + a) + r * (d + δ + a) = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ (a * r) := by
      rw [← pow_add]; congr 1; show (u + r) * a = _; ring
    have h2exp : (2 : ℤ) ^ ((d + δ + a) * r + d) = (2 : ℤ) ^ ((d + δ + a) * r) * (2 : ℤ) ^ d :=
      pow_add 2 _ d
    have h2da : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2dδ : (2 : ℤ) ^ (d + δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ := pow_add 2 d δ
    have h2dδa : (2 : ℤ) ^ (d + δ + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a := by
      rw [← pow_add, ← pow_add]
    rw [h2S, h3K, h2exp]
    rw [h2da] at hG1
    rw [h2dδa] at hG2
    rw [h2dδ] at hblk2
    rw [h2dδa, h2dδ]
    linear_combination
      (2 : ℤ) ^ ((d + δ + a) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hblk1 +
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hblk2 +
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ - 1) * hG2 +
      (2 : ℤ) ^ ((d + δ + a) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ - 1) * hG1
  have hdvd : (2 ^ S - 3 ^ K) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u := by
    set Dm := 2 ^ S - 3 ^ K
    have h23 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + δ + a) * r + d) * 3 ^ 0) *
          ((3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) : ℕ) : ℤ) := by
      refine ⟨((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * (c.w ⟨u, by omega⟩ : ℤ) -
        ((2 : ℤ) ^ (d + δ) - 1), ?_⟩
      dsimp only [Dm]
      push_cast [le_of_lt h3lt, h23, h1δ]
      linear_combination -hcons
    have hdvd_nat : Dm ∣ (2 ^ ((d + δ + a) * r + d) * 3 ^ 0) *
        ((3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w9
      (e := (d + δ + a) * r + d) (f := 0)
      (show 1 ≤ S by show 1 ≤ u * (d + a) + r * (d + δ + a); nlinarith)
      (show 1 ≤ K by show 1 ≤ (u + r) * a; nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  exact ⟨h3lt, hcons, hdvd⟩

/-- **THEOREM 2 (COMPLETE 4-PARAMETER ZERO-BAKER ANNIHILATION OF ALL BALANCED TWO-BLOCK EQUAL-ASCENT `2r`-CIRCUITS FOR EVERY `r ≥ 3`!)**:
For **EVERY `r ≥ 3`** (`m = 2 * r ∈ {6, 8, 10, 12, ...}`), **EVERY `a ≥ 1`**, **EVERY `d ≥ 1`**,
and **EVERY `δ ≥ 1`** (ALL FOUR PARAMETERS COMPLETELY UNBOUNDED, ZERO Baker, ZERO search!):
NO balanced two-block equal-ascent `(r + r)`-circuit exists!
Falsified over `ℤ_{(2)}` at `r = 3` (`m = 6`) by `(a=1, d=1, δ=1)` (`den = 32039`) & `(a=2, d=1, δ=2)` (`den = 464165`)! -/
theorem no_balanced_two_block_equal_ascent_r_ge_3_all_params {r a d δ : ℕ} (hr3 : 3 ≤ r)
    (c : W9GeneralMCircuitPos (r + r)) (hc : IsTwoBlockEqualAscent c a d δ) : False := by
  have ha := hc.2.2.1
  have hd := hc.2.2.2.1
  have hδ := hc.2.2.2.2.1
  obtain ⟨h3lt, _, hdvd⟩ := two_block_equal_ascent_exact_conservation_and_divisibility c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := 2 ^ (2 * a + 2 * d + δ)
  set Y := 3 ^ (2 * a)
  have hS_eq : r * (d + a) + r * (d + δ + a) = (2 * a + 2 * d + δ) * r := by ring
  have hK_eq : (r + r) * a = (2 * a) * r := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    dsimp only [X, Y] at hpow
    rw [← pow_mul, ← pow_mul] at hpow
    omega
  have hD_ge_H : geomSumW9 X Y r ≤ 2 ^ ((2 * a + 2 * d + δ) * r) - 3 ^ ((2 * a) * r) := by
    have hfac := geomSumW9_mul_sub_nat (le_of_lt hXY) r
    have hXpow : X ^ r = 2 ^ ((2 * a + 2 * d + δ) * r) := by dsimp only [X]; rw [← pow_mul]
    have hYpow : Y ^ r = 3 ^ ((2 * a) * r) := by dsimp only [Y]; rw [← pow_mul]
    rw [hXpow, hYpow] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 A B r := by
    have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ δ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ
    have h3 : 0 < geomSumW9 A B r := geomSumW9_pos (by positivity) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hD_le : 2 ^ ((2 * a + 2 * d + δ) * r) - 3 ^ ((2 * a) * r) ≤
      (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 A B r := Nat.le_of_dvd hrhs_pos hdvd
  -- Bound RHS strictly by `∑ j < r, T j` where `T j = 2^δ * A^j * B^(r - j)`!
  let T : ℕ → ℕ := fun j => 2 ^ δ * A ^ j * B ^ (r - j)
  let H : ℕ → ℕ := fun k => X ^ k * Y ^ (r - 1 - k)
  have hrhs_le_T : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 A B r ≤ ∑ j ∈ Finset.range r, T j := by
    have hcoeff : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) ≤ B * 2 ^ δ :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    calc (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 A B r
        ≤ (B * 2 ^ δ) * geomSumW9 A B r := Nat.mul_le_mul_right _ hcoeff
      _ = ∑ j ∈ Finset.range r, (B * 2 ^ δ) * (A ^ j * B ^ (r - 1 - j)) := by
            unfold geomSumW9; rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range r, T j := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjlt : j < r := Finset.mem_range.mp hj
            dsimp only [T]
            have hB : B * B ^ (r - 1 - j) = B ^ (r - j) := by
              rw [← pow_succ', show r - 1 - j + 1 = r - j by omega]
            calc (B * 2 ^ δ) * (A ^ j * B ^ (r - 1 - j))
                = 2 ^ δ * A ^ j * (B * B ^ (r - 1 - j)) := by ring
              _ = 2 ^ δ * A ^ j * B ^ (r - j) := by rw [hB]
  -- Useful structural factorizations `X = 2^δ * A^2`, `Y = B^2`, and `4 * B < A^2`!
  have hX_eq : X = 2 ^ δ * A ^ 2 := by
    dsimp only [X, A]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hY_eq : Y = B ^ 2 := by dsimp only [Y, B]; rw [← pow_mul]; congr 1; ring
  have h4B_lt_A2 : 4 * B < A ^ 2 := by
    dsimp only [A, B]
    have h4a : 3 ^ a < 2 ^ (2 * a) := by
      calc 3 ^ a < 4 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = (2 ^ 2) ^ a := by norm_num
        _ = 2 ^ (2 * a) := by rw [← pow_mul]
    have h4d : 4 ≤ 2 ^ (2 * d) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
    have hA2 : (2 ^ (d + a)) ^ 2 = 2 ^ (2 * d) * 2 ^ (2 * a) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hA2]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h4a (by decide)) (Nat.mul_le_mul_right _ h4d)
  have hA4 : 4 ≤ A := by
    dsimp only [A]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (d + a) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Check the 3 shifted-quarter bounds!
  have hT_lt_H : (∑ j ∈ Finset.range r, T j) < geomSumW9 X Y r := by
    change (∑ j ∈ Finset.range r, T j) < ∑ k ∈ Finset.range r, H k
    apply sum_lt_of_shifted_quarter_bounds_clean_w9 hr3 T H
    · -- `j = 0`: `4 * (2^δ * B^r) ≤ (2^δ * A^2) * B^(2*(r - 2))`!
      dsimp only [T, H]
      rw [Nat.sub_zero, pow_zero, mul_one, pow_one]
      conv_rhs => rw [hX_eq, hY_eq, ← pow_mul B 2]
      have hBr : B ^ r = B * B ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hBexp : B ^ (r - 1) ≤ B ^ (2 * (r - 1 - 1)) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      calc 4 * (2 ^ δ * B ^ r)
          = 2 ^ δ * (4 * B) * B ^ (r - 1) := by rw [hBr]; ring
        _ ≤ 2 ^ δ * A ^ 2 * B ^ (r - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_lt h4B_lt_A2))
        _ ≤ 2 ^ δ * A ^ 2 * B ^ (2 * (r - 1 - 1)) := Nat.mul_le_mul_left _ hBexp
    · -- `1 ≤ j ≤ r - 2`: `4 * (2^δ * A^j * B^(r - j)) ≤ (2^δ * A^2)^j * B^(2*(r - 1 - j))`!
      intro j hj1 hj2
      dsimp only [T, H]
      conv_rhs => rw [hX_eq, hY_eq, mul_pow, ← pow_mul 2 δ j, ← pow_mul A 2 j, ← pow_mul B 2]
      have h2j : 2 ^ δ ≤ 2 ^ (δ * j) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right δ (by omega))
      have hAj : 4 * A ^ j ≤ A ^ (2 * j) := by
        have h4Aj : 4 ≤ A ^ j := le_trans hA4 (by
          calc A = A ^ 1 := (pow_one A).symm
            _ ≤ A ^ j := Nat.pow_le_pow_right (by positivity) hj1)
        calc 4 * A ^ j ≤ A ^ j * A ^ j := Nat.mul_le_mul_right _ h4Aj
          _ = A ^ (2 * j) := by rw [← pow_add, two_mul]
      have hBj : B ^ (r - j) ≤ B ^ (2 * (r - 1 - j)) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      calc 4 * (2 ^ δ * A ^ j * B ^ (r - j))
          = 2 ^ δ * (4 * A ^ j) * B ^ (r - j) := by ring
        _ ≤ 2 ^ (δ * j) * A ^ (2 * j) * B ^ (r - j) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2j hAj)
        _ ≤ 2 ^ (δ * j) * A ^ (2 * j) * B ^ (2 * (r - 1 - j)) := Nat.mul_le_mul_left _ hBj
    · -- `j = r - 1`: `4 * (2^δ * A^(r - 1) * B) < (2^δ * A^2)^(r - 1)`!
      dsimp only [T, H]
      rw [Nat.sub_self, pow_zero, mul_one, show r - (r - 1) = 1 by omega, pow_one]
      conv_rhs => rw [hX_eq, mul_pow, ← pow_mul 2 δ, ← pow_mul A 2]
      have h2r : 2 ^ δ ≤ 2 ^ (δ * (r - 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right δ (by omega))
      have hA2_le : A ^ 2 ≤ A ^ (r - 1) := Nat.pow_le_pow_right (by positivity) (by omega)
      have h4B_lt : 4 * B < A ^ (r - 1) := lt_of_lt_of_le h4B_lt_A2 hA2_le
      have hAA : A ^ (r - 1) * A ^ (r - 1) = A ^ (2 * (r - 1)) := by rw [← pow_add, two_mul]
      calc 4 * (2 ^ δ * A ^ (r - 1) * B)
          = 2 ^ δ * A ^ (r - 1) * (4 * B) := by ring
        _ < 2 ^ δ * A ^ (r - 1) * A ^ (r - 1) :=
            Nat.mul_lt_mul_of_pos_left h4B_lt (by positivity)
        _ = 2 ^ δ * A ^ (2 * (r - 1)) := by rw [mul_assoc, hAA]
        _ ≤ 2 ^ (δ * (r - 1)) * A ^ (2 * (r - 1)) := Nat.mul_le_mul_right _ h2r
  omega

/-- **THEOREM 3 (`r = 2`, `m = 4` BALANCED TWO-BLOCK EQUAL-ASCENT ANNIHILATION WHEN `2 * 3^a ≤ 2^(a + d)`)**:
For `r = 2` (`m = 4`) and ANY `a, d, δ ≥ 1` with `2 * 3^a ≤ 2^(a + d)` (in particular ALL `a = 1, d ≥ 2`,
and ALL `d ≥ a`): NO balanced two-block equal-ascent `4`-circuit exists!
Falsified over `ℤ_{(2)}` at `(a=1, d=2, δ=1)` by `w₀ = 8809/16303`! -/
theorem no_balanced_two_block_equal_ascent_r2_of_two_mul_three_pow_le {a d δ : ℕ}
    (c : W9GeneralMCircuitPos (2 + 2)) (hc : IsTwoBlockEqualAscent c a d δ)
    (hdom : 2 * 3 ^ a ≤ 2 ^ (a + d)) : False := by
  have ha := hc.2.2.1
  have hδ := hc.2.2.2.2.1
  obtain ⟨h3lt, _, hdvd⟩ := two_block_equal_ascent_exact_conservation_and_divisibility c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := 2 ^ (2 * a + 2 * d + δ)
  set Y := 3 ^ (2 * a)
  have hS_eq : 2 * (d + a) + 2 * (d + δ + a) = (2 * a + 2 * d + δ) * 2 := by ring
  have hK_eq : (2 + 2) * a = (2 * a) * 2 := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle 2
    dsimp only [X, Y] at hpow
    rw [← pow_mul, ← pow_mul] at hpow
    omega
  have hD_ge : X + Y ≤ 2 ^ ((2 * a + 2 * d + δ) * 2) - 3 ^ ((2 * a) * 2) := by
    have hfac := geomSumW9_mul_sub_nat (le_of_lt hXY) 2
    have hG2 : geomSumW9 X Y 2 = X + Y := by simp [geomSumW9, Finset.sum_range_succ, add_comm]
    have hX2 : X ^ 2 = 2 ^ ((2 * a + 2 * d + δ) * 2) := by dsimp only [X]; rw [← pow_mul]
    have hY2 : Y ^ 2 = 3 ^ ((2 * a) * 2) := by dsimp only [Y]; rw [← pow_mul]
    rw [hG2, hX2, hY2] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hG2A : geomSumW9 A B 2 = A + B := by simp [geomSumW9, Finset.sum_range_succ, add_comm]
  rw [hG2A] at hdvd
  have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B) := by
    have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ δ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ
    have h3 : 0 < A + B := by positivity
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hD_le : 2 ^ ((2 * a + 2 * d + δ) * 2) - 3 ^ ((2 * a) * 2) ≤
      (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B) := Nat.le_of_dvd hrhs_pos hdvd
  have hX_eq : X = 2 ^ δ * A ^ 2 := by dsimp only [X, A]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2BA : 2 * B ≤ A := by simpa [A, B, add_comm] using hdom
  have h4BA : 4 * (B * (A + B)) ≤ 3 * A ^ 2 := by nlinarith
  have hrhs_lt : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B) < X := by
    have h1 : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B) ≤ 2 ^ δ * (B * (A + B)) := by
      calc (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B)
          ≤ B * 2 ^ δ * (A + B) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
        _ = 2 ^ δ * (B * (A + B)) := by ring
    have h2 : 4 * (2 ^ δ * (B * (A + B))) ≤ 3 * X := by
      rw [hX_eq]
      calc 4 * (2 ^ δ * (B * (A + B))) = 2 ^ δ * (4 * (B * (A + B))) := by ring
        _ ≤ 2 ^ δ * (3 * A ^ 2) := Nat.mul_le_mul_left _ h4BA
        _ = 3 * (2 ^ δ * A ^ 2) := by ring
    have hXpos : 0 < X := by positivity
    omega
  exact absurd (lt_of_le_of_lt (le_trans hD_ge hD_le) hrhs_lt) (Nat.not_lt_of_ge (Nat.le_add_right X Y))

end TwoBlockEqualAscent

/-! ## §2. ALL-`(u, r)` Two-Block Equal-Drop `m`-Circuits & Complete 4-Parameter `r ≥ 3` Annihilation -/

section TwoBlockEqualDrop

/-- Predicate: `(u + r)`-circuit with uniform drop `d`, `u` ascents of `a`, and `r` ascents of `a + Δ`. -/
def IsTwoBlockEqualDrop {u r : ℕ} (c : W9GeneralMCircuitPos (u + r)) (a d Δ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ Δ ∧
  (∀ j : Fin (u + r), c.d j = d) ∧
  (∀ j : Fin (u + r), j.1 < u → c.a j = a) ∧
  (∀ j : Fin (u + r), u ≤ j.1 → c.a j = a + Δ)

/-- **THEOREM 4 (ALL-`(u, r)` TWO-BLOCK EQUAL-DROP EXACT CONSERVATION & DIVISIBILITY LAW!)**:
For **EVERY `u, r, a, d, Δ ≥ 1`** and ANY `(u + r)`-circuit `c` satisfying `IsTwoBlockEqualDrop c a d Δ`:
1. `3 ^ (u * a + r * (a + Δ)) < 2 ^ (u * (d + a) + r * (d + a + Δ))`;
2. **EXACT `2×2` CONSERVATION IDENTITY**:
   `D * (2^Δ * (2^d - 1) - (2^(d+a+Δ) - 3^(a+Δ)) * (2^Δ * w_u)) = 2^((d+a+Δ)*r) * 3^a * (2^d - 1) * (3^Δ - 2^Δ) * geomSumW9 (2^(d+a)) (3^a) u`;
3. **UNIVERSAL DIVISIBILITY**:
   `D ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u`! -/
theorem two_block_equal_drop_exact_conservation_and_divisibility {u r a d Δ : ℕ}
    (c : W9GeneralMCircuitPos (u + r)) (hc : IsTwoBlockEqualDrop c a d Δ) :
    let K := u * a + r * (a + Δ)
    let S := u * (d + a) + r * (d + a + Δ)
    3 ^ K < 2 ^ S ∧
    ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) *
          ((2 : ℤ) ^ Δ * (c.w ⟨u, by have := hc.2.1; omega⟩ : ℤ))) =
      (2 : ℤ) ^ ((d + a + Δ) * r) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) *
        (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) ∧
    (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u := by
  intro K S
  obtain ⟨hu, hr, ha, hd, hΔ, hd_all, ha1, ha2⟩ := hc
  have hm_pos : 0 < u + r := by omega
  have hsum_a : (∑ j : Fin (u + r), c.a j) = K :=
    sum_fin_two_block_w9 c.a a (a + Δ) ha1 ha2
  have hsum_d : (∑ j : Fin (u + r), c.d j) = (u + r) * d := by simp [hd_all]
  have hsum_ad : (∑ j : Fin (u + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (u * a + r * (a + Δ)) + (u + r) * d = u * (d + a) + r * (d + a + Δ)
    ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w9_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  -- Scaled block-1 sequence `Z1 j`: `w_j` for `j < u`, and `2^Δ * w_u` at `j = u`!
  let Z1 : ℕ → ℤ := fun j =>
    if hj : j < u then (c.w ⟨j, by omega⟩ : ℤ)
    else (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)
  have hblk1 : (2 : ℤ) ^ ((d + a) * u) * ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)) -
      (3 : ℤ) ^ (a * u) * (c.w ⟨0, by omega⟩ : ℤ) =
      ((2 : ℤ) ^ d - 1) * (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    have hrec := linear_block_recurrence_w9 (d + a) a ((2 : ℤ) ^ d - 1) Z1 u (by
      intro j hj
      have hst := w9_step_int c ⟨j, by omega⟩
      rw [hd_all _, ha1 ⟨j, by omega⟩ hj] at hst
      have hZ1j : Z1 j = (c.w ⟨j, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [hj]
      rw [hZ1j]
      by_cases hju : j + 1 < u
      · have hZ1n : Z1 (j + 1) = (c.w ⟨j + 1, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [hju]
        have hidx : (⟨(j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hidx, ha1 ⟨j + 1, by omega⟩ hju] at hst
        rw [hZ1n, pow_add 2 d a]
        exact hst
      · have hjeq : j + 1 = u := by omega
        have hZ1n : Z1 (j + 1) = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by
          dsimp only [Z1]; simp [hjeq]
        have hidx : (⟨(j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) = ⟨u, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq, Nat.mod_eq_of_lt (by omega)])
        rw [hidx, ha2 ⟨u, by omega⟩ (le_refl u)] at hst
        rw [pow_add 2 a Δ] at hst
        rw [hZ1n, pow_add 2 d a]
        linarith)
    have hZu : Z1 u = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by dsimp only [Z1]; simp
    have hZ0 : Z1 0 = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [show 0 < u by omega]
    rwa [hZu, hZ0] at hrec
  -- Scaled block-2 sequence `Z2 j`: `2^Δ * w_{u+j}` for `j < r`, and `w_0` at `j = r`!
  let Z2 : ℕ → ℤ := fun j =>
    if hj : j < r then (2 : ℤ) ^ Δ * (c.w ⟨u + j, by omega⟩ : ℤ)
    else (c.w ⟨0, by omega⟩ : ℤ)
  have hblk2 : (2 : ℤ) ^ ((d + a + Δ) * r) * (c.w ⟨0, by omega⟩ : ℤ) -
      (3 : ℤ) ^ ((a + Δ) * r) * ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)) =
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1)) * (geomSumW9 (2 ^ (d + a + Δ)) (3 ^ (a + Δ)) r : ℤ) := by
    have hrec := linear_block_recurrence_w9 (d + a + Δ) (a + Δ)
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1)) Z2 r (by
      intro j hj
      have hst := w9_step_int c ⟨u + j, by omega⟩
      rw [hd_all _, ha2 ⟨u + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ2j : Z2 j = (2 : ℤ) ^ Δ * (c.w ⟨u + j, by omega⟩ : ℤ) := by dsimp only [Z2]; simp [hj]
      rw [hZ2j]
      by_cases hjr : j + 1 < r
      · have hZ2n : Z2 (j + 1) = (2 : ℤ) ^ Δ * (c.w ⟨u + (j + 1), by omega⟩ : ℤ) := by
          dsimp only [Z2]; simp [hjr]
        have hidx : (⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) =
            ⟨u + (j + 1), by omega⟩ :=
          Fin.ext (by dsimp; rw [show u + j + 1 = u + (j + 1) by omega, Nat.mod_eq_of_lt (by omega)])
        rw [hidx, ha2 ⟨u + (j + 1), by omega⟩ (by dsimp; omega)] at hst
        rw [pow_add 2 a Δ] at hst
        rw [hZ2n, pow_add 2 (d + a) Δ, pow_add 2 d a]
        linear_combination (2 : ℤ) ^ Δ * hst
      · have hjreq : j + 1 = r := by omega
        have hZ2n : Z2 (j + 1) = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z2]; simp [hjreq]
        have hidx : (⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show u + j + 1 = u + r by omega, Nat.mod_self])
        rw [hidx, ha1 ⟨0, by omega⟩ (by dsimp; omega)] at hst
        rw [hZ2n, pow_add 2 (d + a) Δ, pow_add 2 d a]
        linear_combination (2 : ℤ) ^ Δ * hst)
    have hZ2r : Z2 r = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z2]; simp
    have hZ20 : Z2 0 = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by
      dsimp only [Z2]; simp [show 0 < r by omega]
    rwa [hZ2r, hZ20] at hrec
  -- Eliminate `w_0` via our `2×2` determinant identity!
  have hG1 := geomSumW9_mul_sub_int (2 ^ (d + a)) (3 ^ a) u
  have hG2 := geomSumW9_mul_sub_int (2 ^ (d + a + Δ)) (3 ^ (a + Δ)) r
  push_cast at hG1 hG2
  rw [← pow_mul, ← pow_mul] at hG1 hG2
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) *
          ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ))) =
      (2 : ℤ) ^ ((d + a + Δ) * r) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) *
        (geomSumW9 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a) * u) * (2 : ℤ) ^ ((d + a + Δ) * r) := by
      rw [← pow_add]; congr 1; show u * (d + a) + r * (d + a + Δ) = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ ((a + Δ) * r) := by
      rw [← pow_add]; congr 1; show u * a + r * (a + Δ) = _; ring
    have h2da : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2daΔ : (2 : ℤ) ^ (d + a + Δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add]
    have h3aΔ : (3 : ℤ) ^ (a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := pow_add 3 a Δ
    rw [h2S, h3K]
    rw [h2da] at hG1
    rw [h2daΔ, h3aΔ] at hG2 ⊢
    linear_combination
      -(2 : ℤ) ^ ((d + a + Δ) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hblk1 -
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hblk2 -
      (3 : ℤ) ^ (a * u) * (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) * hG2 -
      (2 : ℤ) ^ ((d + a + Δ) * r) * (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) * hG1
  have hdvd : (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u := by
    set Dm := 2 ^ S - 3 ^ K
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + a + Δ) * r) * 3 ^ a) *
          ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) : ℕ) : ℤ) := by
      refine ⟨(2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) *
          ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)), ?_⟩
      dsimp only [Dm]
      push_cast [le_of_lt h3lt, h1d, h23]
      linear_combination -hcons
    have hdvd_nat : Dm ∣ (2 ^ ((d + a + Δ) * r) * 3 ^ a) *
        ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w9
      (e := (d + a + Δ) * r) (f := a)
      (show 1 ≤ S by show 1 ≤ u * (d + a) + r * (d + a + Δ); nlinarith)
      (show 1 ≤ K by show 1 ≤ u * a + r * (a + Δ); nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  exact ⟨h3lt, hcons, hdvd⟩

/-- **THEOREM 5 (COMPLETE 4-PARAMETER ZERO-BAKER ANNIHILATION OF ALL BALANCED TWO-BLOCK EQUAL-DROP `2r`-CIRCUITS FOR EVERY `r ≥ 3`!)**:
For **EVERY `r ≥ 3`** (`m = 2 * r ∈ {6, 8, 10, 12, ...}`), **EVERY `a ≥ 1`**, **EVERY `d ≥ 1`**,
and **EVERY `Δ ≥ 1`** (ALL FOUR PARAMETERS COMPLETELY UNBOUNDED, ZERO Baker, ZERO search!):
NO balanced two-block equal-drop `(r + r)`-circuit exists!
Falsified over `ℤ_{(2)}` at `r = 3` (`m = 6`) by `(a=1, d=2, Δ=1)` (`den = 2077469`) & `(a=1, d=2, Δ=2)` (`den = 16245775`)! -/
theorem no_balanced_two_block_equal_drop_r_ge_3_all_params {r a d Δ : ℕ} (hr3 : 3 ≤ r)
    (c : W9GeneralMCircuitPos (r + r)) (hc : IsTwoBlockEqualDrop c a d Δ) : False := by
  have ha := hc.2.2.1
  have hd := hc.2.2.2.1
  have hΔ := hc.2.2.2.2.1
  obtain ⟨h3lt, _, hdvd⟩ := two_block_equal_drop_exact_conservation_and_divisibility c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := 2 ^ (2 * a + 2 * d + Δ)
  set Y := 3 ^ (2 * a + Δ)
  have hS_eq : r * (d + a) + r * (d + a + Δ) = (2 * a + 2 * d + Δ) * r := by ring
  have hK_eq : r * a + r * (a + Δ) = (2 * a + Δ) * r := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    dsimp only [X, Y] at hpow
    rw [← pow_mul, ← pow_mul] at hpow
    omega
  have hD_ge_H : geomSumW9 X Y r ≤ 2 ^ ((2 * a + 2 * d + Δ) * r) - 3 ^ ((2 * a + Δ) * r) := by
    have hfac := geomSumW9_mul_sub_nat (le_of_lt hXY) r
    have hXpow : X ^ r = 2 ^ ((2 * a + 2 * d + Δ) * r) := by dsimp only [X]; rw [← pow_mul]
    have hYpow : Y ^ r = 3 ^ ((2 * a + Δ) * r) := by dsimp only [Y]; rw [← pow_mul]
    rw [hXpow, hYpow] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 A B r := by
    have h1 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have h2 : 2 ^ Δ < 3 ^ Δ := Nat.pow_lt_pow_left (by decide) (by omega)
    have h3 : 0 < geomSumW9 A B r := geomSumW9_pos (by positivity) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hD_le : 2 ^ ((2 * a + 2 * d + Δ) * r) - 3 ^ ((2 * a + Δ) * r) ≤
      (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 A B r := Nat.le_of_dvd hrhs_pos hdvd
  let T : ℕ → ℕ := fun j => 2 ^ d * 3 ^ Δ * (A ^ j * B ^ (r - 1 - j))
  let H : ℕ → ℕ := fun k => X ^ k * Y ^ (r - 1 - k)
  have hrhs_le_T : (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 A B r ≤ ∑ j ∈ Finset.range r, T j := by
    have hcoeff : (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) ≤ 2 ^ d * 3 ^ Δ :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    calc (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 A B r
        ≤ (2 ^ d * 3 ^ Δ) * geomSumW9 A B r := Nat.mul_le_mul_right _ hcoeff
      _ = ∑ j ∈ Finset.range r, T j := by unfold geomSumW9; rw [Finset.mul_sum]
  have hX_eq : X = 2 ^ Δ * A ^ 2 := by dsimp only [X, A]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hY_eq : Y = 3 ^ Δ * B ^ 2 := by dsimp only [Y, B]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hT_lt_H : (∑ j ∈ Finset.range r, T j) < geomSumW9 X Y r := by
    change (∑ j ∈ Finset.range r, T j) < ∑ k ∈ Finset.range r, H k
    apply sum_lt_of_shifted_quarter_bounds_clean_w9 hr3 T H
    · -- `j = 0`: `4 * (2^d * 3^Δ * B^(r-1)) ≤ (2^Δ * A^2) * (3^Δ * B^2)^(r - 2)`!
      dsimp only [T, H]
      rw [Nat.sub_zero, pow_zero, one_mul, pow_one]
      conv_rhs => rw [hX_eq, hY_eq, mul_pow, ← pow_mul 3, ← pow_mul B]
      have h2_le : 4 * 2 ^ d ≤ 2 ^ Δ * A ^ 2 := by
        dsimp only [A]
        rw [← pow_mul, ← pow_add]
        have h4eq : 4 * 2 ^ d = 2 ^ (d + 2) := by rw [pow_add]; norm_num; ring
        rw [h4eq]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h3_le : 3 ^ Δ ≤ 3 ^ (Δ * (r - 1 - 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right Δ (by omega))
      have hB_le : B ^ (r - 1) ≤ B ^ (2 * (r - 1 - 1)) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      calc 4 * (2 ^ d * 3 ^ Δ * B ^ (r - 1))
          = (4 * 2 ^ d) * 3 ^ Δ * B ^ (r - 1) := by ring
        _ ≤ (2 ^ Δ * A ^ 2) * 3 ^ (Δ * (r - 1 - 1)) * B ^ (r - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2_le h3_le)
        _ ≤ (2 ^ Δ * A ^ 2) * (3 ^ (Δ * (r - 1 - 1)) * B ^ (2 * (r - 1 - 1))) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB_le)
    · -- `1 ≤ j ≤ r - 2`: `4 * (2^d * 3^Δ * A^j * B^(r-1-j)) ≤ (2^Δ * A^2)^j * (3^Δ * B^2)^(r-1-j)`!
      intro j hj1 hj2
      dsimp only [T, H]
      conv_rhs => rw [hX_eq, hY_eq, mul_pow, mul_pow, ← pow_mul 2, ← pow_mul A, ← pow_mul 3, ← pow_mul B]
      have h2A : 4 * 2 ^ d ≤ 2 ^ (Δ * j) * A ^ j := by
        have h2j : 2 ≤ 2 ^ (Δ * j) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (Δ * j) := Nat.pow_le_pow_right (by decide) (le_trans hΔ (Nat.le_mul_of_pos_right Δ (by omega)))
        have hAj : 2 * 2 ^ d ≤ A ^ j := by
          have h2dA : 2 * 2 ^ d ≤ A := by
            dsimp only [A]
            rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          calc 2 * 2 ^ d ≤ A := h2dA
            _ = A ^ 1 := (pow_one A).symm
            _ ≤ A ^ j := Nat.pow_le_pow_right (by positivity) hj1
        calc 4 * 2 ^ d = 2 * (2 * 2 ^ d) := by ring
          _ ≤ 2 ^ (Δ * j) * A ^ j := Nat.mul_le_mul h2j hAj
      have h3_le : 3 ^ Δ ≤ 3 ^ (Δ * (r - 1 - j)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right Δ (by omega))
      have hB_le : B ^ (r - 1 - j) ≤ B ^ (2 * (r - 1 - j)) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      have hAA : A ^ j * A ^ j = A ^ (2 * j) := by rw [← pow_add, two_mul]
      calc 4 * (2 ^ d * 3 ^ Δ * (A ^ j * B ^ (r - 1 - j)))
          = (4 * 2 ^ d) * A ^ j * (3 ^ Δ * B ^ (r - 1 - j)) := by ring
        _ ≤ (2 ^ (Δ * j) * A ^ j) * A ^ j * (3 ^ (Δ * (r - 1 - j)) * B ^ (2 * (r - 1 - j))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h2A) (Nat.mul_le_mul h3_le hB_le)
        _ = 2 ^ (Δ * j) * A ^ (2 * j) * (3 ^ (Δ * (r - 1 - j)) * B ^ (2 * (r - 1 - j))) := by
            rw [mul_assoc (2 ^ (Δ * j)), hAA]
    · -- `j = r - 1`: `4 * (2^d * 3^Δ * A^(r - 1)) < (2^Δ * A^2)^(r - 1)`!
      dsimp only [T, H]
      simp only [Nat.sub_self, pow_zero, mul_one]
      conv_rhs => rw [hX_eq, mul_pow, ← pow_mul 2, ← pow_mul A]
      have h4d_le : 4 * 2 ^ d ≤ A ^ (r - 1) := by
        have h1 : 4 * 2 ^ d ≤ A ^ 2 := by
          dsimp only [A]
          rw [← pow_mul, show 4 * 2 ^ d = 2 ^ (d + 2) by rw [pow_add]; norm_num; ring]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 4 * 2 ^ d ≤ A ^ 2 := h1
          _ ≤ A ^ (r - 1) := Nat.pow_le_pow_right (by positivity) (by omega)
      have h3_lt : 3 ^ Δ < 2 ^ (Δ * (r - 1)) := by
        calc 3 ^ Δ < 4 ^ Δ := Nat.pow_lt_pow_left (by decide) (by omega)
          _ = (2 ^ 2) ^ Δ := by norm_num
          _ = 2 ^ (2 * Δ) := by rw [← pow_mul]
          _ ≤ 2 ^ (Δ * (r - 1)) := Nat.pow_le_pow_right (by decide) (by
              calc 2 * Δ = Δ * 2 := mul_comm 2 Δ
                _ ≤ Δ * (r - 1) := Nat.mul_le_mul_left Δ (by omega))
      have hAA : A ^ (r - 1) * A ^ (r - 1) = A ^ (2 * (r - 1)) := by rw [← pow_add, two_mul]
      calc 4 * (2 ^ d * 3 ^ Δ * A ^ (r - 1))
          = 3 ^ Δ * (4 * 2 ^ d) * A ^ (r - 1) := by ring
        _ ≤ 3 ^ Δ * A ^ (r - 1) * A ^ (r - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4d_le)
        _ = 3 ^ Δ * A ^ (2 * (r - 1)) := by rw [mul_assoc, hAA]
        _ < 2 ^ (Δ * (r - 1)) * A ^ (2 * (r - 1)) :=
            Nat.mul_lt_mul_of_pos_right h3_lt (by positivity)
  omega

/-- **THEOREM 6 (`r = 2`, `m = 4` BALANCED TWO-BLOCK EQUAL-DROP UNIT-GAP `Δ = 1` UNCONDITIONAL ANNIHILATION!)**:
For `r = 2` (`m = 4`), `Δ = 1`, and **ALL `a ≥ 1, d ≥ 1`** (pure AM-GM `2 * 2^d * 3^a ≤ 2^(2d) + 3^(2a)`!):
NO balanced two-block equal-drop `4`-circuit with `Δ = 1` exists!
Falsified over `ℤ_{(2)}` at `(a=1, d=2)` by `w₀ = 12273/15655`! -/
theorem no_balanced_two_block_equal_drop_r2_unit_gap {a d : ℕ}
    (c : W9GeneralMCircuitPos (2 + 2)) (hc : IsTwoBlockEqualDrop c a d 1) : False := by
  have ha := hc.2.2.1
  have hd := hc.2.2.2.1
  obtain ⟨h3lt, _, hdvd⟩ := two_block_equal_drop_exact_conservation_and_divisibility c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := 2 ^ (2 * a + 2 * d + 1)
  set Y := 3 ^ (2 * a + 1)
  have hS_eq : 2 * (d + a) + 2 * (d + a + 1) = (2 * a + 2 * d + 1) * 2 := by ring
  have hK_eq : 2 * a + 2 * (a + 1) = (2 * a + 1) * 2 := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle 2
    dsimp only [X, Y] at hpow
    rw [← pow_mul, ← pow_mul] at hpow
    omega
  have hD_ge : X + Y ≤ 2 ^ ((2 * a + 2 * d + 1) * 2) - 3 ^ ((2 * a + 1) * 2) := by
    have hfac := geomSumW9_mul_sub_nat (le_of_lt hXY) 2
    have hG2 : geomSumW9 X Y 2 = X + Y := by simp [geomSumW9, Finset.sum_range_succ, add_comm]
    have hX2 : X ^ 2 = 2 ^ ((2 * a + 2 * d + 1) * 2) := by dsimp only [X]; rw [← pow_mul]
    have hY2 : Y ^ 2 = 3 ^ ((2 * a + 1) * 2) := by dsimp only [Y]; rw [← pow_mul]
    rw [hG2, hX2, hY2] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hG2A : geomSumW9 A B 2 = A + B := by simp [geomSumW9, Finset.sum_range_succ, add_comm]
  rw [hG2A, show 3 ^ 1 - 2 ^ 1 = 1 by decide, mul_one] at hdvd
  have hrhs_pos : 0 < (2 ^ d - 1) * (A + B) := by
    have h1 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    exact Nat.mul_pos (by omega) (by positivity)
  have hD_le : 2 ^ ((2 * a + 2 * d + 1) * 2) - 3 ^ ((2 * a + 1) * 2) ≤ (2 ^ d - 1) * (A + B) :=
    Nat.le_of_dvd hrhs_pos hdvd
  -- Pure AM-GM: `2 * (2^d * B) ≤ 2^(2*d) + B^2`, and `4 * (2^d * A) ≤ X`!
  have h1 : 4 * (2 ^ d * A) ≤ X := by
    dsimp only [A, X]
    rw [show 4 * (2 ^ d * 2 ^ (d + a)) = 2 ^ (a + 2 * d + 2) by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 4 * 2 ^ (2 * d) ≤ X := by
    dsimp only [X]
    rw [show 4 * 2 ^ (2 * d) = 2 ^ (2 * d + 2) by rw [pow_add]; norm_num; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hY3 : Y = 3 * B ^ 2 := by
    dsimp only [Y, B]; rw [pow_succ, ← pow_mul]; ring
  have hamgm : 2 * (2 ^ d * B) ≤ 2 ^ (2 * d) + B ^ 2 := by
    have hsq : (0 : ℤ) ≤ ((2 : ℤ) ^ d - (B : ℤ)) ^ 2 := sq_nonneg _
    have hz : 2 * ((2 : ℤ) ^ d * (B : ℤ)) ≤ (2 : ℤ) ^ (2 * d) + (B : ℤ) ^ 2 := by
      have : (2 : ℤ) ^ (2 * d) = ((2 : ℤ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [this]; linarith
    exact_mod_cast hz
  have hrhs_lt : (2 ^ d - 1) * (A + B) < X + Y := by
    have hle : (2 ^ d - 1) * (A + B) ≤ 2 ^ d * A + 2 ^ d * B := by
      calc (2 ^ d - 1) * (A + B) ≤ 2 ^ d * (A + B) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 2 ^ d * A + 2 ^ d * B := mul_add _ _ _
    have hXpos : 0 < X := by positivity
    omega
  exact absurd (lt_of_le_of_lt (le_trans hD_ge hD_le) hrhs_lt) (lt_irrefl (X + Y))

end TwoBlockEqualDrop

/-! ## §3. Mandatory Double Brutal Falsification (`3x - 1` + ALL 6 Explicit `m = 4, 6` Positive `ℤ_{(2)}` Rational Cycles) & Wave 9 Master Capstone -/

section Wave9DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `4`-circuit certifying why `ℤ`-integrality is ESSENTIAL
for Theorems 3 & 6 (`r = 2, m = 4`)! -/
structure W9RatFourCircuit (a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  w₃ : ℚ
  hy0_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1
  hy1_pos : 0 < (2 : ℚ) ^ a₁ * w₁ - 1
  hy2_pos : 0 < (2 : ℚ) ^ a₂ * w₂ - 1
  hy3_pos : 0 < (2 : ℚ) ^ a₃ * w₃ - 1
  hw0_z2 : w₀.den % 2 = 1
  hw1_z2 : w₁.den % 2 = 1
  hw2_z2 : w₂.den % 2 = 1
  hw3_z2 : w₃.den % 2 = 1
  hstep0 : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1)
  hstep1 : (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₂ * w₂ - 1)
  hstep2 : (3 : ℚ) ^ a₂ * w₂ - 1 = (2 : ℚ) ^ d₂ * ((2 : ℚ) ^ a₃ * w₃ - 1)
  hstep3 : (3 : ℚ) ^ a₃ * w₃ - 1 = (2 : ℚ) ^ d₃ * ((2 : ℚ) ^ a₀ * w₀ - 1)

/-- Explicit positive `ℤ_{(2)}` rational `6`-circuit certifying why `ℤ`-integrality is ESSENTIAL
for BOTH complete 4-parameter `r ≥ 3` annihilation theorems (Theorems 2 & 5)! -/
structure W9RatSixCircuit (a₀ a₁ a₂ a₃ a₄ a₅ d₀ d₁ d₂ d₃ d₄ d₅ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  w₃ : ℚ
  w₄ : ℚ
  w₅ : ℚ
  hy0_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1
  hy1_pos : 0 < (2 : ℚ) ^ a₁ * w₁ - 1
  hy2_pos : 0 < (2 : ℚ) ^ a₂ * w₂ - 1
  hy3_pos : 0 < (2 : ℚ) ^ a₃ * w₃ - 1
  hy4_pos : 0 < (2 : ℚ) ^ a₄ * w₄ - 1
  hy5_pos : 0 < (2 : ℚ) ^ a₅ * w₅ - 1
  hw0_z2 : w₀.den % 2 = 1
  hw1_z2 : w₁.den % 2 = 1
  hw2_z2 : w₂.den % 2 = 1
  hw3_z2 : w₃.den % 2 = 1
  hw4_z2 : w₄.den % 2 = 1
  hw5_z2 : w₅.den % 2 = 1
  hstep0 : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1)
  hstep1 : (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₂ * w₂ - 1)
  hstep2 : (3 : ℚ) ^ a₂ * w₂ - 1 = (2 : ℚ) ^ d₂ * ((2 : ℚ) ^ a₃ * w₃ - 1)
  hstep3 : (3 : ℚ) ^ a₃ * w₃ - 1 = (2 : ℚ) ^ d₃ * ((2 : ℚ) ^ a₄ * w₄ - 1)
  hstep4 : (3 : ℚ) ^ a₄ * w₄ - 1 = (2 : ℚ) ^ d₄ * ((2 : ℚ) ^ a₅ * w₅ - 1)
  hstep5 : (3 : ℚ) ^ a₅ * w₅ - 1 = (2 : ℚ) ^ d₅ * ((2 : ℚ) ^ a₀ * w₀ - 1)

/-- **THEOREM 7 (MANDATORY DOUBLE BRUTAL FALSIFICATION FOR ALL WAVE 9 BALANCED TWO-BLOCK ANNIHILATIONS!)**:
Explicitly constructs ALL 6 positive `ℤ_{(2)}` rational balanced two-block `m = 4` & `m = 6` cycles
violating Theorems 2, 3, 5, and 6 over `ℤ_{(2)}` (proving `ℤ`-integrality is 100% ESSENTIAL!),
paired with `3x - 1` integer cycles `{5, 7}` and `{17..91}`:
1. `EA r = 3 (m = 6)`, `a = 1, d = 1, δ = 1` (`den = 32039`) — falsifies Theorem 2 over `ℤ_{(2)}`;
2. `EA r = 3 (m = 6)`, `a = 2, d = 1, δ = 2` (`den = 464165`) — falsifies Theorem 2 over `ℤ_{(2)}`;
3. `ED r = 3 (m = 6)`, `a = 1, d = 2, Δ = 1` (`den = 2077469`) — falsifies Theorem 5 over `ℤ_{(2)}`;
4. `ED r = 3 (m = 6)`, `a = 1, d = 2, Δ = 2` (`den = 16245775`) — falsifies Theorem 5 over `ℤ_{(2)}`;
5. `EA r = 2 (m = 4)`, `a = 1, d = 2, δ = 1` (`2*3^1 ≤ 2^3`, `den = 16303`) — falsifies Theorem 3 over `ℤ_{(2)}`;
6. `ED r = 2 (m = 4)`, `a = 1, d = 2, Δ = 1` (`den = 15655`) — falsifies Theorem 6 over `ℤ_{(2)}`;
7. `3x - 1` integer cycles `{5, 7}` & `{17..91}`! -/
theorem wave9_double_falsification_witnesses :
    Nonempty (W9RatSixCircuit 1 1 1 1 1 1 1 1 1 2 2 2) ∧
    Nonempty (W9RatSixCircuit 2 2 2 2 2 2 1 1 1 3 3 3) ∧
    Nonempty (W9RatSixCircuit 1 1 1 2 2 2 2 2 2 2 2 2) ∧
    Nonempty (W9RatSixCircuit 1 1 1 3 3 3 2 2 2 2 2 2) ∧
    Nonempty (W9RatFourCircuit 1 1 1 1 2 2 3 3) ∧
    Nonempty (W9RatFourCircuit 1 1 2 2 2 2 2 2) ∧
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5) ∧
      (3 ^ 3 * 2 + 1 = 55 ∧ 3 * 55 - 1 = 4 * 41 ∧ 3 ^ 2 * 10 + 1 = 91 ∧ 3 * 91 - 1 = 16 * 17)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · -- 1. `EA r = 3 (m = 6)`: `a = 1, d = 1, δ = 1`
    exact ⟨{
      w₀ := 19623 / 32039, w₁ := 22727 / 32039, w₂ := 25055 / 32039
      w₃ := 26801 / 32039, w₄ := 22065 / 32039, w₅ := 20289 / 32039
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hy3_pos := by norm_num, hy4_pos := by norm_num, hy5_pos := by norm_num
      hw0_z2 := by rw [show (19623 / 32039 : ℚ) = mkRat 19623 32039 by norm_num]; decide
      hw1_z2 := by rw [show (22727 / 32039 : ℚ) = mkRat 22727 32039 by norm_num]; decide
      hw2_z2 := by rw [show (25055 / 32039 : ℚ) = mkRat 25055 32039 by norm_num]; decide
      hw3_z2 := by rw [show (26801 / 32039 : ℚ) = mkRat 26801 32039 by norm_num]; decide
      hw4_z2 := by rw [show (22065 / 32039 : ℚ) = mkRat 22065 32039 by norm_num]; decide
      hw5_z2 := by rw [show (20289 / 32039 : ℚ) = mkRat 20289 32039 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num
      hstep3 := by norm_num, hstep4 := by norm_num, hstep5 := by norm_num }⟩
  · -- 2. `EA r = 3 (m = 6)`: `a = 2, d = 1, δ = 2`
    exact ⟨{
      w₀ := 147163 / 464165, w₁ := 223579 / 464165, w₂ := 309547 / 464165
      w₃ := 406261 / 464165, w₄ := 215797 / 464165, w₅ := 162229 / 464165
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hy3_pos := by norm_num, hy4_pos := by norm_num, hy5_pos := by norm_num
      hw0_z2 := by rw [show (147163 / 464165 : ℚ) = mkRat 147163 464165 by norm_num]; decide
      hw1_z2 := by rw [show (223579 / 464165 : ℚ) = mkRat 223579 464165 by norm_num]; decide
      hw2_z2 := by rw [show (309547 / 464165 : ℚ) = mkRat 309547 464165 by norm_num]; decide
      hw3_z2 := by rw [show (406261 / 464165 : ℚ) = mkRat 406261 464165 by norm_num]; decide
      hw4_z2 := by rw [show (215797 / 464165 : ℚ) = mkRat 215797 464165 by norm_num]; decide
      hw5_z2 := by rw [show (162229 / 464165 : ℚ) = mkRat 162229 464165 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num
      hstep3 := by norm_num, hstep4 := by norm_num, hstep5 := by norm_num }⟩
  · -- 3. `ED r = 3 (m = 6)`: `a = 1, d = 2, Δ = 1`
    exact ⟨{
      w₀ := 1689771 / 2077469, w₁ := 1412715 / 2077469, w₂ := 1308819 / 2077469
      w₃ := 634929 / 2077469, w₄ := 746673 / 2077469, w₅ := 809529 / 2077469
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hy3_pos := by norm_num, hy4_pos := by norm_num, hy5_pos := by norm_num
      hw0_z2 := by rw [show (1689771 / 2077469 : ℚ) = mkRat 1689771 2077469 by norm_num]; decide
      hw1_z2 := by rw [show (1412715 / 2077469 : ℚ) = mkRat 1412715 2077469 by norm_num]; decide
      hw2_z2 := by rw [show (1308819 / 2077469 : ℚ) = mkRat 1308819 2077469 by norm_num]; decide
      hw3_z2 := by rw [show (634929 / 2077469 : ℚ) = mkRat 634929 2077469 by norm_num]; decide
      hw4_z2 := by rw [show (746673 / 2077469 : ℚ) = mkRat 746673 2077469 by norm_num]; decide
      hw5_z2 := by rw [show (809529 / 2077469 : ℚ) = mkRat 809529 2077469 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num
      hstep3 := by norm_num, hstep4 := by norm_num, hstep5 := by norm_num }⟩
  · -- 4. `ED r = 3 (m = 6)`: `a = 1, d = 2, Δ = 2`
    exact ⟨{
      w₀ := 21806601 / 16245775, w₁ := 14269641 / 16245775, w₂ := 11443281 / 16245775
      w₃ := 2595849 / 16245775, w₄ := 3713289 / 16245775, w₅ := 4656129 / 16245775
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hy3_pos := by norm_num, hy4_pos := by norm_num, hy5_pos := by norm_num
      hw0_z2 := by rw [show (21806601 / 16245775 : ℚ) = mkRat 21806601 16245775 by norm_num]; decide
      hw1_z2 := by rw [show (14269641 / 16245775 : ℚ) = mkRat 14269641 16245775 by norm_num]; decide
      hw2_z2 := by rw [show (11443281 / 16245775 : ℚ) = mkRat 11443281 16245775 by norm_num]; decide
      hw3_z2 := by rw [show (2595849 / 16245775 : ℚ) = mkRat 2595849 16245775 by norm_num]; decide
      hw4_z2 := by rw [show (3713289 / 16245775 : ℚ) = mkRat 3713289 16245775 by norm_num]; decide
      hw5_z2 := by rw [show (4656129 / 16245775 : ℚ) = mkRat 4656129 16245775 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num
      hstep3 := by norm_num, hstep4 := by norm_num, hstep5 := by norm_num }⟩
  · -- 5. `EA r = 2 (m = 4)`: `a = 1, d = 2, δ = 1`
    exact ⟨{
      w₀ := 8809 / 16303, w₁ := 9417 / 16303, w₂ := 9645 / 16303, w₃ := 8941 / 16303
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num, hy3_pos := by norm_num
      hw0_z2 := by rw [show (8809 / 16303 : ℚ) = mkRat 8809 16303 by norm_num]; decide
      hw1_z2 := by rw [show (9417 / 16303 : ℚ) = mkRat 9417 16303 by norm_num]; decide
      hw2_z2 := by rw [show (9645 / 16303 : ℚ) = mkRat 9645 16303 by norm_num]; decide
      hw3_z2 := by rw [show (8941 / 16303 : ℚ) = mkRat 8941 16303 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num, hstep3 := by norm_num }⟩
  · -- 6. `ED r = 2 (m = 4)`: `a = 1, d = 2, Δ = 1`
    exact ⟨{
      w₀ := 12273 / 15655, w₁ := 10473 / 15655, w₂ := 4899 / 15655, w₃ := 5691 / 15655
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num, hy3_pos := by norm_num
      hw0_z2 := by rw [show (12273 / 15655 : ℚ) = mkRat 12273 15655 by norm_num]; decide
      hw1_z2 := by rw [show (10473 / 15655 : ℚ) = mkRat 10473 15655 by norm_num]; decide
      hw2_z2 := by rw [show (4899 / 15655 : ℚ) = mkRat 4899 15655 by norm_num]; decide
      hw3_z2 := by rw [show (5691 / 15655 : ℚ) = mkRat 5691 15655 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num, hstep3 := by norm_num }⟩

/-- **WAVE 9 MASTER CAPSTONE**: Unified ALL-`(u, r)`, ZERO-Baker, ZERO-PNT, ZERO-search capstone
bundling BOTH complete 4-parameter balanced two-block `2r`-circuit annihilation theorems (`∀ r ≥ 3`,
ALL `a, d, δ ≥ 1` and ALL `a, d, Δ ≥ 1`), BOTH `r = 2` (`m = 4`) annihilations, BOTH universal
ALL-`(u, r)` two-block conservation/divisibility laws, and ALL 6 positive `ℤ_{(2)}` `m = 4, 6`
falsification witnesses! -/
theorem phase25_pillar2_wave9_two_block_complete_annihilation_master :
    (∀ {r a d δ : ℕ} (c : W9GeneralMCircuitPos (r + r)), 3 ≤ r →
      IsTwoBlockEqualAscent c a d δ → False) ∧
    (∀ {a d δ : ℕ} (c : W9GeneralMCircuitPos (2 + 2)),
      IsTwoBlockEqualAscent c a d δ → 2 * 3 ^ a ≤ 2 ^ (a + d) → False) ∧
    (∀ {r a d Δ : ℕ} (c : W9GeneralMCircuitPos (r + r)), 3 ≤ r →
      IsTwoBlockEqualDrop c a d Δ → False) ∧
    (∀ {a d : ℕ} (c : W9GeneralMCircuitPos (2 + 2)),
      IsTwoBlockEqualDrop c a d 1 → False) ∧
    (∀ {u r a d δ : ℕ} (c : W9GeneralMCircuitPos (u + r)),
      IsTwoBlockEqualAscent c a d δ →
      (2 ^ (u * (d + a) + r * (d + δ + a)) - 3 ^ ((u + r) * a)) ∣
        (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) ∧
    (∀ {u r a d Δ : ℕ} (c : W9GeneralMCircuitPos (u + r)),
      IsTwoBlockEqualDrop c a d Δ →
      (2 ^ (u * (d + a) + r * (d + a + Δ)) - 3 ^ (u * a + r * (a + Δ))) ∣
        (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW9 (2 ^ (d + a)) (3 ^ a) u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r a d δ c hr3 hc
    exact no_balanced_two_block_equal_ascent_r_ge_3_all_params hr3 c hc
  · intro a d δ c hc hdom
    exact no_balanced_two_block_equal_ascent_r2_of_two_mul_three_pow_le c hc hdom
  · intro r a d Δ c hr3 hc
    exact no_balanced_two_block_equal_drop_r_ge_3_all_params hr3 c hc
  · intro a d c hc
    exact no_balanced_two_block_equal_drop_r2_unit_gap c hc
  · intro u r a d δ c hc
    exact (two_block_equal_ascent_exact_conservation_and_divisibility c hc).2.2
  · intro u r a d Δ c hc
    exact (two_block_equal_drop_exact_conservation_and_divisibility c hc).2.2

end Wave9DoubleFalsificationAndMaster

end TwoBlockBalancedMCircuitConservationAndCompleteAnnihilationZeroPNT
end
