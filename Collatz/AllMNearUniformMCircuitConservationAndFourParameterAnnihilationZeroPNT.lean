module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.LinearCombination

/-!
# Phase 25 Pillar 2 Wave 8: Universal ALL-`m` (`∀ m ≥ 2`) Near-Uniform `m`-Circuit Conservation Identities & Unconditional 4-Parameter Zero-Baker Family Annihilation

Establishes **FOUR exact `m`-circuit conservation laws** holding for **ALL `m ≥ 2`** simultaneously
whose divisibility right-hand side is **100% INDEPENDENT of `m`** — yielding unconditional,
ZERO-Baker, ZERO-sieve, ZERO-`decide` annihilations of infinite 3-parameter and 4-parameter
families of `3x + 1` `m`-circuits across ALL `m ≥ 2`, paired with mandatory double brutal
falsification over `ℤ_{(2)}` (at `m = 3` and `m = 4`) and `3x - 1`!

## Main Results

1. **§0. General `m`-Circuit Product Positivity & Universal `m`-th Power Lower Bounds (`∀ m ≥ 2`)**:
   - `w8_general_m_circuit_three_pow_lt_two_pow`: `3 ^ (∑ j, c.a j) < 2 ^ (∑ j, (c.a j + c.d j))`.
   - `pow_sub_pow_gt_mul_top_w8`: for all `m ≥ 2` and `0 < y < x`, `(x - y) * x ^ (m - 1) < x ^ m - y ^ m`.

2. **§1. ALL-`m` (`∀ m ≥ 2`) Equal-Drop Near-Uniform `m`-Circuits (`+Δ` & `-Δ`)**:
   - **THEOREM 1 (`all_m_equal_drop_near_uniform_pos_conservation_and_divisibility`)**:
     For EVERY `m ≥ 2`, `a, d, Δ ≥ 1`, `d_j = d`, `a_0 = ... = a_{m-2} = a`, `a_{m-1} = a + Δ`:
     `D_m * ((2^(d+a) - 3^a) * w_0 - (2^d - 1)) = 2^((d+a)(m-1)) * 3^a * (2^d - 1) * (3^Δ - 2^Δ)`,
     yielding the **`m`-independent divisibility law `D_m ∣ (2^d - 1) * (3^Δ - 2^Δ)`**!
   - **THEOREM 2 (`all_m_equal_drop_pos_multiple_gap_rigidity_and_unit_m_impossibility`)**:
     For EVERY `m ≥ 2`, `a, d, k ≥ 1` with `Δ = m * k`:
     - `2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)) < 3 ^ (m * k) - 2 ^ (m * k)`;
     - **100% ZERO-BAKER IMPOSSIBILITY of `Δ = m` (`k = 1`) for ALL `m ≥ 2, a ≥ 1, d ≥ 1`**;
     - **100% ZERO-BAKER IMPOSSIBILITY of `Δ = 2 * m` (`k = 2`) for ALL `m ≥ 7, a ≥ 1, d ≥ 1`**!
   - **THEOREM 3 (`all_m_equal_drop_unit_excess_complete_parity_qr_fermat_dichotomy`)**:
     For EVERY `m ≥ 2`, `a, d ≥ 1` with `Δ = 1`: `D_m ∣ (2^d - 1)`, AND:
     - If `2 ∣ m * a`: `D_m % 8 = 5`, killing **100% of odd `d`** (QR `(2/p) = +1`) AND **100% of `d = 2^t` (`t ≥ 1`)** (Fermat);
     - If `(m * a) % 2 = 1` (odd `m ≥ 3`, odd `a`): killing **100% of ALL even `d`** in 5 lines via difference of squares `D_m > 2^{m d / 2} > 2^d - 1`!
   - **THEOREM 4 (`all_m_equal_drop_odd_K_prime_gap_fermat_drop_exclusion`)**:
     For EVERY `m ≥ 2`, `a, Δ ≥ 1`, `t ≥ 2`, `d = 2^t` with `(m * a + Δ) % 2 = 1`:
     `D_m % 8 = 5 ∧ ¬(3 ∣ D_m) ∧ ¬(5 ∣ D_m) ⇒ ∃ g ∣ (3^Δ - 2^Δ), g % 8 = 5`, ruling out ALL Fermat
     drops `d = 2^t (t ≥ 2)` whenever `Δ = 1 ∨ (3^Δ - 2^Δ).Prime` across ALL `m ≥ 2`!
   - **THEOREM 5 (`all_m_equal_drop_near_uniform_neg_conservation_and_all_k_m_ge_4_annihilation`)**:
     For EVERY `m ≥ 2`, `a, d, Δ ≥ 1`, `d_j = d`, `a_0 = ... = a_{m-2} = a + Δ`, `a_{m-1} = a`:
     `D_m * ((2^d - 1) - (2^(d+a+Δ) - 3^(a+Δ)) * w_0) = 2^((d+a+Δ)(m-2) + d + a) * 3^a * (2^d - 1) * (3^Δ - 2^Δ)`
     ⇒ `D_m ∣ (2^d - 1) * (3^Δ - 2^Δ)`, proving **4-PARAMETER FAMILY ANNIHILATION** at `Δ = m * k`:
     **IMPOSSIBLE for ALL `m ≥ 4, k ≥ 1, a ≥ 1, d ≥ 1` (COMPLETELY UNBOUNDED `k`!)** AND for `m = 3, k = 1`!

3. **§2. ALL-`m` (`∀ m ≥ 2`) Equal-Ascent Near-Uniform `m`-Circuits (`+δ` & `-δ`)**:
   - **THEOREM 6 (`all_m_equal_ascent_near_uniform_pos_conservation_and_annihilation`)**:
     For EVERY `m ≥ 2`, `a, d, δ ≥ 1`, `a_j = a`, `d_0 = ... = d_{m-2} = d`, `d_{m-1} = d + δ`:
     `D_m * ((2^d - 1) - (2^(d+a) - 3^a) * w_0) = 2^((d+a)(m-1) + d) * (3^a - 2^a) * (2^δ - 1)`
     ⇒ `D_m ∣ (3^a - 2^a) * (2^δ - 1)`, forcing `(m - 2) * (a + d) < 2 * s` when `δ = m * s` (`m ≥ 3`),
     killing **ALL `m ≥ 3, δ = m`**, **ALL `m ≥ 4, δ = 2 * m`**, and **ALL `2 * s ≤ (m - 2) * (a + d)`**!
   - **THEOREM 7 (`all_m_equal_ascent_near_uniform_neg_conservation_and_all_s_m_ge_4_annihilation`)**:
     For EVERY `m ≥ 2`, `a, d, δ ≥ 1`, `a_j = a`, `d_0 = ... = d_{m-2} = d + δ`, `d_{m-1} = d`:
     `D_m * ((2^(d+δ+a) - 3^a) * w_0 - (2^(d+δ) - 1)) = 2^((d+δ+a)(m-1) + d) * (3^a - 2^a) * (2^δ - 1)`
     ⇒ `D_m ∣ (3^a - 2^a) * (2^δ - 1)`, proving **4-PARAMETER FAMILY ANNIHILATION** at `δ = m * s`:
     **IMPOSSIBLE for ALL `m ≥ 4, s ≥ 1, a ≥ 1, d ≥ 1` (COMPLETELY UNBOUNDED `s`!)** AND at `m = 3`
     whenever `s ≤ a + d` (in particular ALL `s ∈ {1, 2}` ∀ `a, d ≥ 1`)!

4. **§3. Mandatory Double Brutal Falsification (`3x - 1` + ALL 7 Explicit `m = 3, 4` Positive `ℤ_{(2)}` Rational Cycles) & Wave 8 Master Capstone**.
-/

@[expose] public section

namespace AllMNearUniformMCircuitConservationAndFourParameterAnnihilationZeroPNT

/-! ## §0. General `m`-Circuit Framework, Telescoping Engine, & Elementary Number-Theory Helpers -/

section FrameworkAndHelpers

/-- Self-contained positive `3x + 1` general `m`-circuit (`m ≥ 2`, odd valleys `w : Fin m → ℕ`). -/
structure W8GeneralMCircuitPos (m : ℕ) where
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

/-- Universal strict inequality `3 ^ (∑ a_j) < 2 ^ (∑ (a_j + d_j))` for every `W8GeneralMCircuitPos m`. -/
private lemma w8_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W8GeneralMCircuitPos m) :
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
    have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) :=
      Finset.prod_pos (fun j _ => Nat.mul_pos (by positivity) (hy_pos j))
    have hpos_r0 : 0 < 2 ^ (c.a j0 + c.d j0) * y (nxt j0) :=
      Nat.mul_pos (by positivity) (hy_pos (nxt j0))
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

/-- Linearize step `j < m - 1` of a `W8GeneralMCircuitPos m` into `ℤ`. -/
private lemma w8_step_int {m : ℕ} (c : W8GeneralMCircuitPos m) (j : Fin m) (hj : j.1 + 1 < m) :
    (3 : ℤ) ^ c.a j * (c.w j : ℤ) - 1 =
      (2 : ℤ) ^ c.d j * ((2 : ℤ) ^ c.a ⟨j.1 + 1, hj⟩ * (c.w ⟨j.1 + 1, hj⟩ : ℤ) - 1) := by
  have hm := c.hm
  have hs := c.hstep j
  have hidx : (⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.1 + 1, hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hj)
  rw [hidx] at hs
  have hwj : 1 ≤ c.w j := by have := c.hw_odd j; omega
  have hwn : 1 ≤ c.w ⟨j.1 + 1, hj⟩ := by have := c.hw_odd ⟨j.1 + 1, hj⟩; omega
  have hL : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hwj
  have hR : 1 ≤ 2 ^ c.a ⟨j.1 + 1, hj⟩ * c.w ⟨j.1 + 1, hj⟩ := Nat.mul_pos (by positivity) hwn
  zify [hL, hR] at hs
  exact hs

/-- Linearize the wrap-around step `j = m - 1 → 0` of a `W8GeneralMCircuitPos m` into `ℤ`. -/
private lemma w8_last_step_int {m : ℕ} (c : W8GeneralMCircuitPos m) :
    let ilast : Fin m := ⟨m - 1, by have := c.hm; omega⟩
    let i0 : Fin m := ⟨0, by have := c.hm; omega⟩
    (3 : ℤ) ^ c.a ilast * (c.w ilast : ℤ) - 1 =
      (2 : ℤ) ^ c.d ilast * ((2 : ℤ) ^ c.a i0 * (c.w i0 : ℤ) - 1) := by
  intro ilast i0
  have hm := c.hm
  have hs := c.hstep ilast
  have hidx : (⟨(ilast.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 := by
    apply Fin.ext
    show (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  rw [hidx] at hs
  have hwl : 1 ≤ c.w ilast := by have := c.hw_odd ilast; omega
  have hw0 : 1 ≤ c.w i0 := by have := c.hw_odd i0; omega
  have hL : 1 ≤ 3 ^ c.a ilast * c.w ilast := Nat.mul_pos (by positivity) hwl
  have hR : 1 ≤ 2 ^ c.a i0 * c.w i0 := Nat.mul_pos (by positivity) hw0
  zify [hL, hR] at hs
  exact hs

/-- **Universal Uniform-Segment Telescoping Engine (`∀ L < m`)**:
If steps `0 .. L - 1` have uniform ascent `A`, uniform drop `D0`, and uniform target ascent `A`,
then with `C := 2^(D0 + A) - 3^A` and `E := 2^D0 - 1`:
`3 ^ (A * L) * (C * w_0 - E) = 2 ^ ((D0 + A) * L) * (C * w_L - E)`! -/
private lemma uniform_segment_telescope_w8 {m A D0 : ℕ} (c : W8GeneralMCircuitPos m)
    (L : ℕ) (hLm : L < m)
    (hseg : ∀ j : ℕ, (hj : j < L) →
      c.a ⟨j, by omega⟩ = A ∧ c.d ⟨j, by omega⟩ = D0 ∧ c.a ⟨j + 1, by omega⟩ = A) :
    let C : ℤ := (2 : ℤ) ^ (D0 + A) - (3 : ℤ) ^ A
    let E : ℤ := (2 : ℤ) ^ D0 - 1
    (3 : ℤ) ^ (A * L) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ ((D0 + A) * L) * (C * (c.w ⟨L, hLm⟩ : ℤ) - E) := by
  intro C E
  induction L with
  | zero => simp
  | succ r ihr =>
      have hprev := ihr (by omega) (fun j hj => hseg j (by omega))
      obtain ⟨ha_r, hd_r, ha_next⟩ := hseg r (by omega)
      have hsr := w8_step_int c ⟨r, by omega⟩ hLm
      rw [ha_r, hd_r, ha_next] at hsr
      have hstep : (3 : ℤ) ^ A * (C * (c.w ⟨r, by omega⟩ : ℤ) - E) =
          (2 : ℤ) ^ (D0 + A) * (C * (c.w ⟨r + 1, hLm⟩ : ℤ) - E) := by
        have h2da : (2 : ℤ) ^ (D0 + A) = (2 : ℤ) ^ D0 * (2 : ℤ) ^ A := pow_add 2 D0 A
        dsimp only [C, E]
        rw [h2da]
        linear_combination ((2 : ℤ) ^ D0 * (2 : ℤ) ^ A - (3 : ℤ) ^ A) * hsr
      calc (3 : ℤ) ^ (A * (r + 1)) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E)
          = (3 : ℤ) ^ A * ((3 : ℤ) ^ (A * r) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E)) := by
              rw [← mul_assoc, ← pow_add, show A + A * r = A * (r + 1) by ring]
        _ = (3 : ℤ) ^ A * ((2 : ℤ) ^ ((D0 + A) * r) * (C * (c.w ⟨r, by omega⟩ : ℤ) - E)) := by
              rw [hprev]
        _ = (2 : ℤ) ^ ((D0 + A) * r) * ((3 : ℤ) ^ A * (C * (c.w ⟨r, by omega⟩ : ℤ) - E)) := by ring
        _ = (2 : ℤ) ^ ((D0 + A) * r) *
              ((2 : ℤ) ^ (D0 + A) * (C * (c.w ⟨r + 1, hLm⟩ : ℤ) - E)) := by rw [hstep]
        _ = (2 : ℤ) ^ ((D0 + A) * (r + 1)) * (C * (c.w ⟨r + 1, hLm⟩ : ℤ) - E) := by
              rw [← mul_assoc, ← pow_add, show (D0 + A) * r + (D0 + A) = (D0 + A) * (r + 1) by ring]

/-- **Universal `m`-th Power Geometric Lower Bound (`∀ m ≥ 2, 0 < y < x`)**:
`(x - y) * x ^ (m - 1) < x ^ m - y ^ m`! -/
private lemma pow_sub_pow_gt_mul_top_w8 {m x y : ℕ} (hm : 2 ≤ m) (hy : 0 < y) (hxy : y < x) :
    (x - y) * x ^ (m - 1) < x ^ m - y ^ m := by
  have hy_pow_lt : y ^ m < x ^ m := Nat.pow_lt_pow_left hxy (by omega)
  have h1 : x ^ m = x * x ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h2 : y ^ m < y * x ^ (m - 1) := by
    have hpow : y ^ (m - 1) < x ^ (m - 1) := Nat.pow_lt_pow_left hxy (by omega)
    calc y ^ m = y * y ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      _ < y * x ^ (m - 1) := Nat.mul_lt_mul_of_pos_left hpow hy
  have hmul : (x - y) * x ^ (m - 1) + y * x ^ (m - 1) = x * x ^ (m - 1) := by
    rw [← add_mul, Nat.sub_add_cancel (le_of_lt hxy)]
  omega

/-- Pure-`ℕ` sum over `Fin m` when `j < m - 1` takes `u` and `j = m - 1` takes `v`. -/
private lemma sum_fin_almost_const_w8 {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℕ) (u v : ℕ)
    (hinit : ∀ j : Fin m, j.1 + 1 < m → f j = u)
    (hlast : f ⟨m - 1, by omega⟩ = v) :
    (∑ j : Fin m, f j) = (m - 1) * u + v := by
  let ilast : Fin m := ⟨m - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ilast), hlast]
  have hsum_eq : ∑ j ∈ Finset.univ.erase ilast, f j = ∑ _j ∈ Finset.univ.erase ilast, u := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hne : j ≠ ilast := (Finset.mem_erase.mp hj).1
    have hlt : j.1 + 1 < m := by
      have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
      omega
    exact hinit j hlt
  rw [hsum_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ilast),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_comm]

private lemma three_pow_mod_eight_w8 (n : ℕ) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs with h1 h2 <;> omega

private lemma two_pow_mod_three_w8 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs with h1 h2 <;> omega

private lemma two_pow_mod_five_w8 (n : ℕ) :
    2 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs <;> omega

private lemma three_pow_mod_five_w8 (n : ℕ) :
    3 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 4 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs <;> omega

private lemma prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one_w8 {d p : ℕ}
    (hd_odd : d % 2 = 1) (hp : p.Prime) (hdvd : p ∣ 2 ^ d - 1) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd : (2 ^ d - 1) % 2 = 1 := by
      have h2d : 2 ∣ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
      have h0 := Nat.mod_eq_zero_of_dvd h2d
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have h2pow : (2 : ZMod p) ^ d = 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ ((d + 1) / 2), ?_⟩
    rw [← pow_add, show (d + 1) / 2 + (d + 1) / 2 = d + 1 by omega, pow_succ, h2pow, one_mul]
  exact (ZMod.exists_sq_eq_two_iff hp_ne2).mp hsq

private lemma prime_dvd_two_pow_two_pow_sub_one_w8 {p t : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 2 ^ (2 ^ t) - 1) : p = 3 ∨ p = 5 ∨ p % 8 = 1 := by
  induction t with
  | zero =>
      have : p ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using hdvd)
      exact absurd this (by have := hp.two_le; omega)
  | succ t ih =>
      have hfac : 2 ^ (2 ^ (t + 1)) - 1 = (2 ^ (2 ^ t) - 1) * (2 ^ (2 ^ t) + 1) := by
        have h1 : 1 ≤ 2 ^ (2 ^ t) := Nat.one_le_pow _ _ (by decide)
        have hsq : 2 ^ (2 ^ (t + 1)) = (2 ^ (2 ^ t)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hsq]
        zify [h1, (show 1 ≤ (2 ^ (2 ^ t)) ^ 2 from Nat.one_le_pow _ _ h1)]
        ring
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with hleft | hright
      · exact ih hleft
      · by_cases ht0 : t = 0
        · subst ht0
          have h3 : p ∣ 3 := by simpa using hright
          exact Or.inl ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hp.ne_one)
        · by_cases ht1 : t = 1
          · subst ht1
            have h5 : p ∣ 5 := by simpa using hright
            exact Or.inr (Or.inl ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hp.ne_one))
          · right; right
            have : Fact p.Prime := ⟨hp⟩
            have h2pow_eq : ((2 : ZMod p) ^ (2 ^ t)) = -1 := by
              have hz : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr hright
              push_cast at hz
              exact eq_neg_of_add_eq_zero_left hz
            have h2pow_sq : ((2 : ZMod p) ^ (2 ^ (t + 1))) = 1 := by
              rw [pow_succ, pow_mul, h2pow_eq]; norm_num
            have hp_ne2 : p ≠ 2 := by
              intro hp2; subst hp2
              have h2e : 2 ∣ 2 ^ (2 ^ t) := by
                calc 2 = 2 ^ 1 := by decide
                  _ ∣ 2 ^ (2 ^ t) := Nat.pow_dvd_pow 2 (Nat.one_le_pow _ _ (by decide))
              have := Nat.mod_eq_zero_of_dvd h2e
              have := Nat.mod_eq_zero_of_dvd hright
              omega
            have h2ne0 : (2 : ZMod p) ≠ 0 := by
              intro h0
              have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
              exact hp_ne2 ((Nat.dvd_prime (by decide)).mp h2dvd |>.resolve_left hp.ne_one)
            have hord : orderOf (2 : ZMod p) = 2 ^ (t + 1) := by
              have hdvd_ord : orderOf (2 : ZMod p) ∣ 2 ^ (t + 1) :=
                orderOf_dvd_of_pow_eq_one h2pow_sq
              rcases (Nat.dvd_prime_pow (by decide)).mp hdvd_ord with ⟨k, hk_le, hk_eq⟩
              by_cases hkt : k ≤ t
              · exfalso
                have hdvd_t : orderOf (2 : ZMod p) ∣ 2 ^ t := by
                  rw [hk_eq]; exact Nat.pow_dvd_pow 2 hkt
                have h1 : (2 : ZMod p) ^ (2 ^ t) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_t
                rw [h2pow_eq] at h1
                have h2eq0 : (2 : ZMod p) = 0 := by
                  have hsub : (1 : ZMod p) - (-1 : ZMod p) = 2 := by ring
                  rw [← hsub, h1, sub_self]
                exact h2ne0 h2eq0
              · have : k = t + 1 := by omega
                rw [hk_eq, this]
            have hord_dvd : orderOf (2 : ZMod p) ∣ p - 1 :=
              orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
            rw [hord] at hord_dvd
            have h8dvd : 8 ∣ p - 1 := dvd_trans (by
              calc 8 = 2 ^ 3 := by decide
                _ ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega)) hord_dvd
            have hp_ge2 : 2 ≤ p := hp.two_le
            have := Nat.mod_eq_zero_of_dvd h8dvd
            omega

private lemma dvd_mod_closed_w8 {N M : ℕ} (P : ℕ → Prop)
    (h1 : P (1 % M))
    (hmul : ∀ x y, P (x % M) → P (y % M) → P ((x * y) % M))
    (hprime : ∀ p, p.Prime → p ∣ N → P (p % M)) :
    ∀ D : ℕ, 0 < D → D ∣ N → P (D % M) := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
      intro hDpos hDN
      by_cases hD1 : D = 1
      · subst hD1; exact h1
      · obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hD1
        set D' := D / p
        have hD_eq : p * D' = D := Nat.mul_div_cancel' hpD
        have hD'_pos : 0 < D' :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hD_eq; omega)
        have hD'_lt : D' < D := by have := hp.two_le; nlinarith
        have hD'N : D' ∣ N := dvd_trans ⟨p, by rw [mul_comm, hD_eq]⟩ hDN
        rw [← hD_eq]
        exact hmul p D' (hprime p hp (dvd_trans hpD hDN)) (ih D' hD'_lt hD'_pos hD'N)

private lemma exists_dvd_mod8_of_dvd_mul_one_mod8_w8 :
    ∀ D A B : ℕ, 0 < D → D ∣ A * B →
    (∀ p : ℕ, p.Prime → p ∣ D → p ∣ A → p % 8 = 1) →
    ∃ g : ℕ, g ∣ B ∧ g % 8 = D % 8 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
      intro A B hDpos hDAB hA1
      by_cases hD1 : D = 1
      · subst hD1; exact ⟨1, one_dvd B, rfl⟩
      · obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hD1
        have hp_pos : 0 < p := hp.pos
        set D' := D / p
        have hD_eq : p * D' = D := Nat.mul_div_cancel' hpD
        have hD'_pos : 0 < D' :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hD_eq; omega)
        have hD'_lt : D' < D := by have := hp.two_le; nlinarith
        rcases hp.dvd_mul.mp (dvd_trans hpD hDAB) with hpA | hpB
        · have hp1 : p % 8 = 1 := hA1 p hp hpD hpA
          set A' := A / p
          have hA_eq : p * A' = A := Nat.mul_div_cancel' hpA
          have hD'AB : D' ∣ A' * B := by
            rcases hDAB with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hmul : p * (A' * B) = p * (D' * c) := by
              calc p * (A' * B) = (p * A') * B := by ring
                _ = A * B := by rw [hA_eq]
                _ = D * c := hc
                _ = (p * D') * c := by rw [hD_eq]
                _ = p * (D' * c) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
          have hA'1 : ∀ q : ℕ, q.Prime → q ∣ D' → q ∣ A' → q % 8 = 1 := fun q hq hqD' hqA' =>
            hA1 q hq (dvd_trans hqD' ⟨p, by rw [mul_comm, hD_eq]⟩)
              (dvd_trans hqA' ⟨p, by rw [mul_comm, hA_eq]⟩)
          obtain ⟨g, hgB, hg8⟩ := ih D' hD'_lt A' B hD'_pos hD'AB hA'1
          refine ⟨g, hgB, ?_⟩
          rw [← hD_eq, Nat.mul_mod, hp1, one_mul, Nat.mod_mod, hg8]
        · set B' := B / p
          have hB_eq : p * B' = B := Nat.mul_div_cancel' hpB
          have hD'AB : D' ∣ A * B' := by
            rcases hDAB with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hmul : p * (A * B') = p * (D' * c) := by
              calc p * (A * B') = A * (p * B') := by ring
                _ = A * B := by rw [hB_eq]
                _ = D * c := hc
                _ = (p * D') * c := by rw [hD_eq]
                _ = p * (D' * c) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
          have hA1' : ∀ q : ℕ, q.Prime → q ∣ D' → q ∣ A → q % 8 = 1 := fun q hq hqD' hqA =>
            hA1 q hq (dvd_trans hqD' ⟨p, by rw [mul_comm, hD_eq]⟩) hqA
          obtain ⟨g, hgB', hg8⟩ := ih D' hD'_lt A B' hD'_pos hD'AB hA1'
          refine ⟨p * g, ?_, ?_⟩
          · rw [← hB_eq]; exact Nat.mul_dvd_mul_left p hgB'
          · rw [← hD_eq, Nat.mul_mod, Nat.mul_mod p D', hg8]

/-- Helper: `Nat.Coprime D (2 ^ e * 3 ^ f)` when `D = 2 ^ S - 3 ^ K` (`1 ≤ S, 1 ≤ K, 3^K < 2^S`). -/
private lemma coprime_two_pow_mul_three_pow_of_sub_w8 {S K e f : ℕ}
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
    rw [two_pow_mod_three_w8] at hm
    split_ifs at hm
  have hcop2 : Nat.Coprime D (2 ^ e) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD_odd)).pow_right e
  have hcop3 : Nat.Coprime D (3 ^ f) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3ndvdD).symm.pow_right f
  exact hcop2.mul_right hcop3

end FrameworkAndHelpers

/-! ## §1. ALL-`m` (`∀ m ≥ 2`) Equal-Drop Near-Uniform `m`-Circuits (`+Δ` & `-Δ`) -/

section AllMEqualDropNearUniform

/-- Predicate: equal-drop (`∀ j, d j = d`) near-uniform `m`-circuit with ONE LARGER ascent
`a_{m-1} = a + Δ` and `a_0 = ... = a_{m-2} = a`. -/
def IsEqualDropNearUniformPos {m : ℕ} (c : W8GeneralMCircuitPos m) (a d Δ : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ Δ ∧
  (∀ j : Fin m, c.d j = d) ∧
  (∀ j : Fin m, j.1 + 1 < m → c.a j = a) ∧
  c.a ⟨m - 1, by have := c.hm; omega⟩ = a + Δ

/-- Predicate: equal-drop (`∀ j, d j = d`) near-uniform `m`-circuit with ONE SMALLER ascent
`a_{m-1} = a` and `a_0 = ... = a_{m-2} = a + Δ`. -/
def IsEqualDropNearUniformNeg {m : ℕ} (c : W8GeneralMCircuitPos m) (a d Δ : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ Δ ∧
  (∀ j : Fin m, c.d j = d) ∧
  (∀ j : Fin m, j.1 + 1 < m → c.a j = a + Δ) ∧
  c.a ⟨m - 1, by have := c.hm; omega⟩ = a

/-- **THEOREM 1 (ALL-`m` EQUAL-DROP NEAR-UNIFORM `+Δ` CONSERVATION LAW & `m`-INDEPENDENT DIVISIBILITY!)**:
For **EVERY `m ≥ 2`**, `a, d, Δ ≥ 1`, and ANY `m`-circuit `c` satisfying `IsEqualDropNearUniformPos c a d Δ`:
1. `3 ^ (m * a + Δ) < 2 ^ (m * (a + d) + Δ)`;
2. **EXACT ALL-`m` CONSERVATION IDENTITY**:
   `D_m * ((2^(d+a) - 3^a) * w_0 - (2^d - 1)) = 2^((d+a)(m-1)) * 3^a * (2^d - 1) * (3^Δ - 2^Δ)`;
3. **UNIVERSAL `m`-INDEPENDENT DIVISIBILITY**:
   `(2 ^ (m * (a + d) + Δ) - 3 ^ (m * a + Δ)) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)`! -/
theorem all_m_equal_drop_near_uniform_pos_conservation_and_divisibility {m a d Δ : ℕ}
    (c : W8GeneralMCircuitPos m) (hc : IsEqualDropNearUniformPos c a d Δ) :
    3 ^ (m * a + Δ) < 2 ^ (m * (a + d) + Δ) ∧
    ((2 : ℤ) ^ (m * (a + d) + Δ) - (3 : ℤ) ^ (m * a + Δ)) *
      (((2 : ℤ) ^ (d + a) - (3 : ℤ) ^ a) * (c.w ⟨0, by have := c.hm; omega⟩ : ℤ) -
        ((2 : ℤ) ^ d - 1)) =
      (2 : ℤ) ^ ((d + a) * (m - 1)) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) *
        ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) ∧
    (2 ^ (m * (a + d) + Δ) - 3 ^ (m * a + Δ)) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) := by
  obtain ⟨ha, hd, hΔ, hd_all, ha_init, ha_last⟩ := hc
  have hm := c.hm
  -- Step 1: exact sums `K = m * a + Δ` and `S = m * (a + d) + Δ`:
  have hsum_a : (∑ j : Fin m, c.a j) = m * a + Δ := by
    rw [sum_fin_almost_const_w8 hm c.a a (a + Δ) ha_init ha_last]
    have hmul : (m - 1) * a + a = m * a := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  have hsum_ad : (∑ j : Fin m, (c.a j + c.d j)) = m * (a + d) + Δ := by
    rw [Finset.sum_add_distrib, hsum_a]
    have hsum_d : (∑ j : Fin m, c.d j) = m * d := by
      simp [hd_all]
    rw [hsum_d]; ring
  have h3lt : 3 ^ (m * a + Δ) < 2 ^ (m * (a + d) + Δ) := by
    have h := w8_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  -- Step 2: telescope steps `0 .. m - 3` (`L = m - 2`):
  set C : ℤ := (2 : ℤ) ^ (d + a) - (3 : ℤ) ^ a
  set E : ℤ := (2 : ℤ) ^ d - 1
  have htel := uniform_segment_telescope_w8 (A := a) (D0 := d) c (m - 2) (by omega) (fun j hj =>
    ⟨ha_init ⟨j, by omega⟩ (by dsimp; omega), hd_all _,
     ha_init ⟨j + 1, by omega⟩ (by dsimp; omega)⟩)
  -- Step 3: closing two steps `j = m - 2` and `j = m - 1`:
  have hm2_lt : (m - 2) + 1 < m := by omega
  have hs1 := w8_step_int c ⟨m - 2, by omega⟩ hm2_lt
  have hidx_last : (⟨(m - 2) + 1, hm2_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_last, ha_init ⟨m - 2, by omega⟩ (by dsimp; omega), hd_all _, ha_last] at hs1
  have hs2 := w8_last_step_int c
  dsimp only at hs2
  rw [ha_last, hd_all _, ha_init ⟨0, by omega⟩ (by dsimp; omega)] at hs2
  have hclose : (3 : ℤ) ^ (2 * a + Δ) * (C * (c.w ⟨m - 2, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ (2 * (d + a) + Δ) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) -
        (2 : ℤ) ^ (d + a) * (3 : ℤ) ^ a * E * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have h3_1 : (3 : ℤ) ^ (2 * a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3_2 : (3 : ℤ) ^ (a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := pow_add 3 a Δ
    have h2_1 : (2 : ℤ) ^ (2 * (d + a) + Δ) =
        (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h2_2 : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2_3 : (2 : ℤ) ^ (a + Δ) = (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := pow_add 2 a Δ
    dsimp only [C, E]
    rw [h2_3] at hs1
    rw [h3_2] at hs2
    rw [h3_1, h2_1, h2_2]
    linear_combination (3 : ℤ) ^ a * (3 : ℤ) ^ Δ * ((2 : ℤ) ^ d * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hs1 +
      (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hs2
  -- Step 4: combine `htel` and `hclose`!
  have hcons : ((2 : ℤ) ^ (m * (a + d) + Δ) - (3 : ℤ) ^ (m * a + Δ)) *
      (C * (c.w ⟨0, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ ((d + a) * (m - 1)) * (3 : ℤ) ^ a * E * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have hpow3 : (3 : ℤ) ^ (m * a + Δ) = (3 : ℤ) ^ (2 * a + Δ) * (3 : ℤ) ^ (a * (m - 2)) := by
      rw [← pow_add]; congr 1
      have hma : a * (m - 2) + 2 * a = m * a := by
        zify [show 2 ≤ m by omega]; ring
      omega
    have hpow2a : (2 : ℤ) ^ (m * (a + d) + Δ) =
        (2 : ℤ) ^ ((d + a) * (m - 2)) * (2 : ℤ) ^ (2 * (d + a) + Δ) := by
      rw [← pow_add]; congr 1
      have hmd : (d + a) * (m - 2) + 2 * (d + a) = m * (a + d) := by
        zify [show 2 ≤ m by omega]; ring
      omega
    have hpow2b : (2 : ℤ) ^ ((d + a) * (m - 1)) =
        (2 : ℤ) ^ ((d + a) * (m - 2)) * (2 : ℤ) ^ (d + a) := by
      rw [← pow_add]; congr 1
      zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
    rw [hpow3, hpow2a, hpow2b]
    linear_combination -(2 : ℤ) ^ ((d + a) * (m - 2)) * hclose - (3 : ℤ) ^ (2 * a + Δ) * htel
  -- Step 5: strip `2^((d+a)(m-1)) * 3^a` using `gcd(D_m, 6) = 1`!
  have hdvd : (2 ^ (m * (a + d) + Δ) - 3 ^ (m * a + Δ)) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) := by
    set Dm := 2 ^ (m * (a + d) + Δ) - 3 ^ (m * a + Δ)
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + a) * (m - 1)) * 3 ^ a) * ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)) : ℕ) : ℤ) := by
      refine ⟨C * (c.w ⟨0, by omega⟩ : ℤ) - E, ?_⟩
      dsimp only [Dm, C, E] at hcons ⊢
      push_cast [le_of_lt h3lt, h1d, h23]
      linear_combination -hcons
    have hdvd_nat : Dm ∣ (2 ^ ((d + a) * (m - 1)) * 3 ^ a) * ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w8
      (e := (d + a) * (m - 1)) (f := a) (by nlinarith) (by nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  exact ⟨h3lt, hcons, hdvd⟩

/-- Helper: `3 ^ m < 2 ^ (3 * m - 4)` for all `m ≥ 3` (`8^m / 16 > 3^m`). -/
private lemma three_pow_lt_two_pow_three_mul_sub_four_w8 :
    ∀ m : ℕ, 3 ≤ m → 3 ^ m < 2 ^ (3 * m - 4) := by
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => decide
  | succ r ih =>
      have hexp : 3 * (3 + (r + 1)) - 4 = (3 * (3 + r) - 4) + 3 := by omega
      rw [hexp, pow_add 2, show 2 ^ 3 = 8 by decide, show 3 + (r + 1) = (3 + r) + 1 by omega, pow_succ]
      omega

/-- Helper: `9 ^ m < 2 ^ (4 * m - 5)` for all `m ≥ 7` (`16^m / 32 > 9^m`). -/
private lemma nine_pow_lt_two_pow_four_mul_sub_five_w8 :
    ∀ m : ℕ, 7 ≤ m → 9 ^ m < 2 ^ (4 * m - 5) := by
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => decide
  | succ r ih =>
      have hexp : 4 * (7 + (r + 1)) - 5 = (4 * (7 + r) - 5) + 4 := by omega
      rw [hexp, pow_add 2, show 2 ^ 4 = 16 by decide, show 7 + (r + 1) = (7 + r) + 1 by omega, pow_succ]
      omega

/-- **THEOREM 2 (ALL-`m` EQUAL-DROP `Δ = m * k` EXPONENTIAL RIGIDITY + `100%` ZERO-BAKER IMPOSSIBILITY OF `Δ = m` ∀ `m ≥ 2` & `Δ = 2 * m` ∀ `m ≥ 7`!)**:
For **EVERY `m ≥ 2`**, `a, d, k ≥ 1`, and ANY `m`-circuit `c` with `IsEqualDropNearUniformPos c a d (m * k)`:
1. **`2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)) < 3 ^ (m * k) - 2 ^ (m * k)`**;
2. **`k = 1` (`Δ = m`) → `False`** for **ALL `m ≥ 2, a ≥ 1, d ≥ 1`** (ZERO Baker, ZERO search!);
3. **`k = 2` (`Δ = 2 * m`) ∧ `7 ≤ m` → `False`** for **ALL `m ≥ 7, a ≥ 1, d ≥ 1`** (ZERO Baker, ZERO search!)! -/
theorem all_m_equal_drop_pos_multiple_gap_rigidity_and_unit_m_impossibility {m a d k : ℕ}
    (c : W8GeneralMCircuitPos m) (hk : 1 ≤ k) (hc : IsEqualDropNearUniformPos c a d (m * k)) :
    2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)) <
      3 ^ (m * k) - 2 ^ (m * k) ∧
    (k = 1 → False) ∧
    (k = 2 → 7 ≤ m → False) := by
  have hm := c.hm
  have ha := hc.1
  have hd := hc.2.1
  obtain ⟨h3lt, _, hdvd⟩ := all_m_equal_drop_near_uniform_pos_conservation_and_divisibility c hc
  have hS : m * (a + d) + m * k = (a + d + k) * m := by ring
  have hK : m * a + m * k = (a + k) * m := by ring
  rw [hS, hK] at h3lt hdvd
  have h3lt_base : 3 ^ (a + k) < 2 ^ (a + d + k) := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle m
    rw [← pow_mul, ← pow_mul] at hpow
    omega
  have hD_gt : (2 ^ (a + d + k) - 3 ^ (a + k)) * (2 ^ (a + d + k)) ^ (m - 1) <
      2 ^ ((a + d + k) * m) - 3 ^ ((a + k) * m) := by
    rw [pow_mul, pow_mul]
    exact pow_sub_pow_gt_mul_top_w8 hm (by positivity) h3lt_base
  have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := by
    have h2d : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have h23 : 2 ^ (m * k) < 3 ^ (m * k) := Nat.pow_lt_pow_left (by decide) (by nlinarith)
    exact Nat.mul_pos (by omega) (by omega)
  have hD_le : 2 ^ ((a + d + k) * m) - 3 ^ ((a + k) * m) ≤
      (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := Nat.le_of_dvd hrhs_pos hdvd
  have htop_eq : (2 ^ (a + d + k)) ^ (m - 1) =
      2 ^ d * 2 ^ ((m - 1) * (a + k) + (m - 2) * d) := by
    rw [← pow_mul, ← pow_add]; congr 1
    zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
  have hmain : 2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)) <
      3 ^ (m * k) - 2 ^ (m * k) := by
    have hstrict : (2 ^ d - 1) *
        (2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k))) <
        (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := by
      have hsub : (2 ^ d - 1) * 2 ^ ((m - 1) * (a + k) + (m - 2) * d) ≤
          (2 ^ (a + d + k)) ^ (m - 1) := by
        rw [htop_eq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      calc (2 ^ d - 1) *
              (2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)))
          = (2 ^ (a + d + k) - 3 ^ (a + k)) *
              ((2 ^ d - 1) * 2 ^ ((m - 1) * (a + k) + (m - 2) * d)) := by ring
        _ ≤ (2 ^ (a + d + k) - 3 ^ (a + k)) * (2 ^ (a + d + k)) ^ (m - 1) :=
            Nat.mul_le_mul_left _ hsub
        _ < 2 ^ ((a + d + k) * m) - 3 ^ ((a + k) * m) := hD_gt
        _ ≤ (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := hD_le
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have hdiff_ge1 : 1 ≤ 2 ^ (a + d + k) - 3 ^ (a + k) := by omega
  have hpow_lt : 2 ^ ((m - 1) * (a + k) + (m - 2) * d) < 3 ^ (m * k) - 2 ^ (m * k) := by
    calc 2 ^ ((m - 1) * (a + k) + (m - 2) * d)
        = 2 ^ ((m - 1) * (a + k) + (m - 2) * d) * 1 := (mul_one _).symm
      _ ≤ 2 ^ ((m - 1) * (a + k) + (m - 2) * d) * (2 ^ (a + d + k) - 3 ^ (a + k)) :=
          Nat.mul_le_mul_left _ hdiff_ge1
      _ < 3 ^ (m * k) - 2 ^ (m * k) := hmain
  refine ⟨hmain, ?_, ?_⟩
  · -- `k = 1` (`Δ = m`): ALL `m ≥ 2` → `False`!
    intro hk1
    subst hk1
    rw [mul_one] at hmain hpow_lt
    by_cases hm2 : m = 2
    · subst hm2
      simp only [show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide, one_mul, zero_mul, add_zero,
        show 3 ^ 2 - 2 ^ 2 = 5 by decide] at hmain hpow_lt
      have ha1 : a = 1 := by
        by_contra hne
        have h8 : 8 ≤ 2 ^ (a + 1) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      subst ha1
      have hdiff1 : 2 ^ (1 + d + 1) - 3 ^ (1 + 1) = 1 := by
        have h4 : 2 ^ (1 + 1) = 4 := by decide
        rw [h4] at hmain
        omega
      have h2eq10 : 2 ^ (1 + d + 1) = 10 := by
        have h9 : 3 ^ (1 + 1) = 9 := by decide
        rw [h9] at hdiff1 h3lt_base
        omega
      have h4dvd : 4 ∣ 2 ^ (1 + d + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ (1 + d + 1) := Nat.pow_dvd_pow 2 (by omega)
      rw [h2eq10] at h4dvd
      omega
    · have hm3 : 3 ≤ m := by omega
      have hexp_ge : 3 * m - 4 ≤ (m - 1) * (a + 1) + (m - 2) * d := by
        have h1 : (m - 1) * 2 ≤ (m - 1) * (a + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : (m - 2) * 1 ≤ (m - 2) * d := Nat.mul_le_mul_left _ hd
        omega
      have h3m_lt := three_pow_lt_two_pow_three_mul_sub_four_w8 m hm3
      have h2le : 2 ^ (3 * m - 4) ≤ 2 ^ ((m - 1) * (a + 1) + (m - 2) * d) :=
        Nat.pow_le_pow_right (by decide) hexp_ge
      have hsub_le : 3 ^ m - 2 ^ m ≤ 3 ^ m := Nat.sub_le _ _
      omega
  · -- `k = 2` (`Δ = 2 * m`), `7 ≤ m` → `False`!
    intro hk2 hm7
    subst hk2
    have hexp_ge : 4 * m - 5 ≤ (m - 1) * (a + 2) + (m - 2) * d := by
      have h1 : (m - 1) * 3 ≤ (m - 1) * (a + 2) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (m - 2) * 1 ≤ (m - 2) * d := Nat.mul_le_mul_left _ hd
      omega
    have h9m_lt := nine_pow_lt_two_pow_four_mul_sub_five_w8 m hm7
    have h9eq : 3 ^ (m * 2) = 9 ^ m := by rw [mul_comm, pow_mul]; norm_num
    have h2le : 2 ^ (4 * m - 5) ≤ 2 ^ ((m - 1) * (a + 2) + (m - 2) * d) :=
      Nat.pow_le_pow_right (by decide) hexp_ge
    have hsub_le : 3 ^ (m * 2) - 2 ^ (m * 2) ≤ 3 ^ (m * 2) := Nat.sub_le _ _
    omega

/-- **THEOREM 3 (ALL-`m` EQUAL-DROP UNIT-EXCESS `Δ = 1` COMPLETE PARITY / QR / FERMAT DICHOTOMY!)**:
For **EVERY `m ≥ 2`**, `a, d ≥ 1`, and ANY `m`-circuit `c` with `IsEqualDropNearUniformPos c a d 1`:
1. `D_m := 2 ^ (m * (a + d) + 1) - 3 ^ (m * a + 1)` divides `2 ^ d - 1`;
2. **Even `m * a` Branch (`(m * a) % 2 = 0` — ALL even `m` OR ALL even `a`)**:
   `D_m % 8 = 5`, **`d % 2 = 1 → False`** (100% of odd `d` killed by QR!) AND
   **`∀ t ≥ 1, d = 2 ^ t → False`** (100% of `d = 2^t` killed by Fermat!);
3. **Odd `m * a` Branch (`(m * a) % 2 = 1` — ALL odd `m ≥ 3`, ALL odd `a`)**:
   **`d % 2 = 0 → False`** (100% of ALL even `d` killed in 5 lines by difference of squares!)! -/
theorem all_m_equal_drop_unit_excess_complete_parity_qr_fermat_dichotomy {m a d : ℕ}
    (c : W8GeneralMCircuitPos m) (hc : IsEqualDropNearUniformPos c a d 1) :
    let Dm := 2 ^ (m * (a + d) + 1) - 3 ^ (m * a + 1)
    (Dm ∣ 2 ^ d - 1) ∧
    ((m * a) % 2 = 0 →
      Dm % 8 = 5 ∧ (d % 2 = 1 → False) ∧ (∀ t : ℕ, 1 ≤ t → d = 2 ^ t → False)) ∧
    ((m * a) % 2 = 1 → d % 2 = 0 → False) := by
  intro Dm
  have hm := c.hm
  have ha := hc.1
  have hd := hc.2.1
  obtain ⟨h3lt, _, hdvd⟩ := all_m_equal_drop_near_uniform_pos_conservation_and_divisibility c hc
  have hdvd' : Dm ∣ 2 ^ d - 1 := by simpa using hdvd
  have hDpos : 0 < Dm := Nat.sub_pos_of_lt h3lt
  have hsub : Dm + 3 ^ (m * a + 1) = 2 ^ (m * (a + d) + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
  refine ⟨hdvd', ?_, ?_⟩
  · -- Branch A: `(m * a) % 2 = 0` ⇒ `K = m * a + 1` is odd ⇒ `Dm % 8 = 5`!
    intro hma_even
    have hK_odd : (m * a + 1) % 2 = 1 := by omega
    have hD5 : Dm % 8 = 5 := by
      have h80 : 2 ^ (m * (a + d) + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by
        calc 8 = 2 ^ 3 := by decide
          _ ∣ 2 ^ (m * (a + d) + 1) := Nat.pow_dvd_pow 2 (by nlinarith))
      have h3m8 : 3 ^ (m * a + 1) % 8 = 3 := by rw [three_pow_mod_eight_w8]; simp [hK_odd]
      have hm8 := congrArg (· % 8) hsub
      rw [h80, Nat.add_mod, h3m8] at hm8
      omega
    have h3ndvdD : ¬(3 ∣ Dm) := by
      intro h3D
      have h3p : 3 ∣ 3 ^ (m * a + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ∣ 3 ^ (m * a + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hm3 := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
      rw [two_pow_mod_three_w8] at hm3
      split_ifs at hm3
    refine ⟨hD5, ?_, ?_⟩
    · intro hd_odd
      have hD17 : Dm % 8 = 1 ∨ Dm % 8 = 7 := by
        apply dvd_mod_closed_w8 (N := 2 ^ d - 1) (M := 8) (fun r => r = 1 ∨ r = 7)
        · left; decide
        · intro x y hx hy
          rw [Nat.mul_mod]
          rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
        · intro p hp hpN
          exact prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one_w8 hd_odd hp hpN
        · exact hDpos
        · exact hdvd'
      omega
    · intro t ht hdt
      by_cases ht1 : t = 1
      · subst ht1
        have hd2 : d = 2 := by simpa using hdt
        rw [hd2] at hdvd'
        have hle3 : Dm ≤ 3 := Nat.le_of_dvd (by decide) hdvd'
        omega
      · have ht2 : 2 ≤ t := by omega
        have h5ndvdD : ¬(5 ∣ Dm) := by
          intro h5D
          have h4md : 4 ∣ m * d := by
            rw [hdt]
            have : 4 ∣ 2 ^ t := by
              calc 4 = 2 ^ 2 := by decide
                _ ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht2
            exact dvd_mul_of_dvd_right this m
          rcases h4md with ⟨q, hq⟩
          have hmod4 : (m * (a + d) + 1) % 4 = (m * a + 1) % 4 := by
            have : m * (a + d) + 1 = m * a + 1 + 4 * q := by
              calc m * (a + d) + 1 = m * a + m * d + 1 := by ring
                _ = m * a + 4 * q + 1 := by rw [hq]
                _ = m * a + 1 + 4 * q := by ring
            rw [this]; omega
          have hD50 := Nat.mod_eq_zero_of_dvd h5D
          have hm5 := congrArg (· % 5) hsub
          rw [Nat.add_mod, hD50, zero_add, Nat.mod_mod,
              two_pow_mod_five_w8, three_pow_mod_five_w8, hmod4] at hm5
          have hK13 : (m * a + 1) % 4 = 1 ∨ (m * a + 1) % 4 = 3 := by omega
          rcases hK13 with h1 | h3
          · simp [h1] at hm5
          · simp [h3] at hm5
        rw [hdt] at hdvd'
        have hD1 : Dm % 8 = 1 := by
          apply dvd_mod_closed_w8 (N := Dm) (M := 8) (fun r => r = 1)
          · decide
          · intro x y hx hy; rw [Nat.mul_mod, hx, hy]
          · intro p hp hpD
            rcases prime_dvd_two_pow_two_pow_sub_one_w8 hp (dvd_trans hpD hdvd') with rfl | rfl | h1
            · exact absurd hpD h3ndvdD
            · exact absurd hpD h5ndvdD
            · exact h1
          · exact hDpos
          · exact dvd_refl Dm
        omega
  · -- Branch B: `(m * a) % 2 = 1` (odd `m ≥ 3`, odd `a`) and `d % 2 = 0` (`d = 2 * r`)!
    -- `K = m * a + 1 = 2 * N` is EVEN and `S = 2 * N + 2 * m * r` is EVEN ⇒ difference of squares > `2^d - 1`!
    intro hma_odd hd_even
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have hm2 : m = 2 := by omega
      rw [hm2] at hma_odd; omega
    set N := (m * a + 1) / 2
    set r := d / 2
    have h2N : 2 * N = m * a + 1 := by omega
    have h2r : 2 * r = d := by omega
    have hS_eq : m * (a + d) + 1 = 2 * (N + m * r) := by
      calc m * (a + d) + 1 = (m * a + 1) + m * d := by ring
        _ = 2 * N + m * (2 * r) := by rw [← h2N, ← h2r]
        _ = 2 * (N + m * r) := by ring
    have hK_eq : m * a + 1 = 2 * N := h2N.symm
    have h3lt_sq : 3 ^ (2 * N) < 2 ^ (2 * (N + m * r)) := by
      rw [← hK_eq, ← hS_eq]; exact h3lt
    have h3lt_half : 3 ^ N < 2 ^ (N + m * r) := by
      by_contra hle
      push Not at hle
      have hsq := Nat.pow_le_pow_left hle 2
      rw [← pow_mul, ← pow_mul, mul_comm (N + m * r) 2, mul_comm N 2] at hsq
      omega
    have hD_gt : 2 ^ (N + m * r) < Dm := by
      have hfac : Dm = (2 ^ (N + m * r) - 3 ^ N) * (2 ^ (N + m * r) + 3 ^ N) := by
        show 2 ^ (m * (a + d) + 1) - 3 ^ (m * a + 1) = _
        rw [hS_eq, hK_eq]
        have h1 : 2 ^ (2 * (N + m * r)) = (2 ^ (N + m * r)) ^ 2 := by rw [← pow_mul, mul_comm]
        have h2 : 3 ^ (2 * N) = (3 ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [h1, h2] at h3lt_sq ⊢
        zify [le_of_lt h3lt_sq, le_of_lt h3lt_half]
        ring
      rw [hfac]
      have hdiff1 : 1 ≤ 2 ^ (N + m * r) - 3 ^ N := by omega
      have h3pos : 0 < 3 ^ N := by positivity
      calc 2 ^ (N + m * r)
          < 2 ^ (N + m * r) + 3 ^ N := by omega
        _ = 1 * (2 ^ (N + m * r) + 3 ^ N) := (one_mul _).symm
        _ ≤ (2 ^ (N + m * r) - 3 ^ N) * (2 ^ (N + m * r) + 3 ^ N) := Nat.mul_le_mul_right _ hdiff1
    have h2d_le : 2 ^ d ≤ 2 ^ (N + m * r) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hrhs_pos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      omega
    have hD_le : Dm ≤ 2 ^ d - 1 := Nat.le_of_dvd hrhs_pos hdvd'
    omega

/-- **THEOREM 4 (ALL-`m` EQUAL-DROP ODD-`K` FERMAT-DROP `d = 2^t` EXCLUSION & UNIVERSAL PRIME-`(3^Δ - 2^Δ)` COROLLARY!)**:
Generalizes Wave 7's `m = 2` prime-gap Fermat exclusion to **EVERY `m ≥ 2`**!
For EVERY `m ≥ 2`, `a, Δ ≥ 1`, `t ≥ 2`, `d = 2 ^ t` with `(m * a + Δ) % 2 = 1`:
1. `D_m % 8 = 5 ∧ ¬(3 ∣ D_m) ∧ ¬(5 ∣ D_m)`;
2. `∃ g : ℕ, g ∣ (3 ^ Δ - 2 ^ Δ) ∧ g % 8 = 5`;
3. Whenever `Δ = 1 ∨ (3 ^ Δ - 2 ^ Δ).Prime` (with `Δ` odd): **`False`**! -/
theorem all_m_equal_drop_odd_K_prime_gap_fermat_drop_exclusion {m a Δ t : ℕ}
    (c : W8GeneralMCircuitPos m) (ht2 : 2 ≤ t)
    (hc : IsEqualDropNearUniformPos c a (2 ^ t) Δ) (hK_odd : (m * a + Δ) % 2 = 1) :
    let Dm := 2 ^ (m * (a + 2 ^ t) + Δ) - 3 ^ (m * a + Δ)
    (Dm % 8 = 5 ∧ ¬(3 ∣ Dm) ∧ ¬(5 ∣ Dm)) ∧
    (∃ g : ℕ, g ∣ (3 ^ Δ - 2 ^ Δ) ∧ g % 8 = 5) ∧
    (Δ % 2 = 1 → (Δ = 1 ∨ (3 ^ Δ - 2 ^ Δ).Prime) → False) := by
  intro Dm
  have hm := c.hm
  have ha := hc.1
  have hΔ := hc.2.2.1
  obtain ⟨h3lt, _, hdvd⟩ := all_m_equal_drop_near_uniform_pos_conservation_and_divisibility c hc
  set K := m * a + Δ
  set d := 2 ^ t
  have hDpos : 0 < Dm := Nat.sub_pos_of_lt h3lt
  have hS_eq : m * (a + d) + Δ = K + m * d := by ring
  have hsub : Dm + 3 ^ K = 2 ^ (K + m * d) := by
    rw [← hS_eq]; exact Nat.sub_add_cancel (le_of_lt h3lt)
  have hD5 : Dm % 8 = 5 := by
    have h80 : 2 ^ (K + m * d) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (K + m * d) := Nat.pow_dvd_pow 2 (by
          have hd4 : 4 ≤ d := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht2
          nlinarith))
    have h3m8 : 3 ^ K % 8 = 3 := by rw [three_pow_mod_eight_w8]; simp [hK_odd]
    have hm8 := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, h3m8] at hm8
    omega
  have h3ndvdD : ¬(3 ∣ Dm) := by
    intro h3D
    have h3p : 3 ∣ 3 ^ K := by
      calc 3 = 3 ^ 1 := by decide
        _ ∣ 3 ^ K := Nat.pow_dvd_pow 3 (by omega)
    have hm3 := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
    rw [two_pow_mod_three_w8] at hm3
    split_ifs at hm3
  have h5ndvdD : ¬(5 ∣ Dm) := by
    intro h5D
    have h4md : 4 ∣ m * d := by
      have : 4 ∣ 2 ^ t := by
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht2
      exact dvd_mul_of_dvd_right this m
    rcases h4md with ⟨q, hq⟩
    have hmod4 : (K + m * d) % 4 = K % 4 := by rw [hq]; omega
    have hD50 := Nat.mod_eq_zero_of_dvd h5D
    have hm5 := congrArg (· % 5) hsub
    rw [Nat.add_mod, hD50, zero_add, Nat.mod_mod,
        two_pow_mod_five_w8, three_pow_mod_five_w8, hmod4] at hm5
    have hK13 : K % 4 = 1 ∨ K % 4 = 3 := by omega
    rcases hK13 with h1 | h3
    · simp [h1] at hm5
    · simp [h3] at hm5
  have hex : ∃ g : ℕ, g ∣ (3 ^ Δ - 2 ^ Δ) ∧ g % 8 = 5 := by
    obtain ⟨g, hgB, hg8⟩ := exists_dvd_mod8_of_dvd_mul_one_mod8_w8 Dm (2 ^ (2 ^ t) - 1) (3 ^ Δ - 2 ^ Δ)
      hDpos hdvd (fun p hp hpD hpA => by
        rcases prime_dvd_two_pow_two_pow_sub_one_w8 hp hpA with rfl | rfl | h1
        · exact absurd hpD h3ndvdD
        · exact absurd hpD h5ndvdD
        · exact h1)
    exact ⟨g, hgB, by rw [hg8, hD5]⟩
  refine ⟨⟨hD5, h3ndvdD, h5ndvdD⟩, hex, ?_⟩
  intro hΔ_odd hprime_or_1
  rcases hex with ⟨g, hg_dvd, hg5⟩
  rcases hprime_or_1 with h1 | hprime
  · rw [h1] at hg_dvd
    have : g ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using hg_dvd)
    omega
  · rcases (Nat.dvd_prime hprime).mp hg_dvd with rfl | rfl
    · omega
    · have hΔ3 : 3 ≤ Δ := by
        by_contra hlt3
        have hΔ1 : Δ = 1 := by omega
        rw [hΔ1] at hprime
        norm_num at hprime
        exact Nat.not_prime_one hprime
      have h2m8 : 2 ^ Δ % 8 = 0 := Nat.mod_eq_zero_of_dvd (by
        calc 8 = 2 ^ 3 := by decide
          _ ∣ 2 ^ Δ := Nat.pow_dvd_pow 2 hΔ3)
      have h3m8 : 3 ^ Δ % 8 = 3 := by rw [three_pow_mod_eight_w8]; simp [hΔ_odd]
      have h2le3 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
      have hsubΔ : (3 ^ Δ - 2 ^ Δ) + 2 ^ Δ = 3 ^ Δ := Nat.sub_add_cancel h2le3
      have hm8 := congrArg (· % 8) hsubΔ
      rw [Nat.add_mod, h2m8, hg5, h3m8] at hm8
      omega

/-- **THEOREM 5 (ALL-`m` EQUAL-DROP NEAR-UNIFORM `-Δ` CONSERVATION LAW & UNCONDITIONAL 4-PARAMETER `m ≥ 4`, ALL-`k` ANNIHILATION!)**:
For **EVERY `m ≥ 2`**, `a, d, Δ ≥ 1`, and ANY `m`-circuit `c` with `IsEqualDropNearUniformNeg c a d Δ`
(`d_j = d`, `a_0 = ... = a_{m-2} = a + Δ`, `a_{m-1} = a` — ONE SMALLER ascent!):
1. **EXACT ALL-`m` CONSERVATION IDENTITY**:
   `D_m * ((2^d - 1) - (2^(d+a+Δ) - 3^(a+Δ)) * w_0) = 2^((d+a+Δ)(m-2) + d + a) * 3^a * (2^d - 1) * (3^Δ - 2^Δ)`;
2. **UNIVERSAL `m`-INDEPENDENT DIVISIBILITY**:
   `D_m ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)` where `D_m = 2 ^ (m * d + (m - 1) * (a + Δ) + a) - 3 ^ ((m - 1) * (a + Δ) + a)`;
3. **UNCONDITIONAL 4-PARAMETER ZERO-BAKER ANNIHILATION (`Δ = m * k`)**:
   - **FOR ALL `m ≥ 4`, ALL `k ≥ 1`, ALL `a ≥ 1`, ALL `d ≥ 1` (COMPLETELY UNBOUNDED `k`!)**: **`False`**!
   - **FOR `m = 3, k = 1` (`Δ = 3`), ALL `a ≥ 1, d ≥ 1`**: **`False`**! -/
theorem all_m_equal_drop_near_uniform_neg_conservation_and_all_k_m_ge_4_annihilation {m a d Δ : ℕ}
    (c : W8GeneralMCircuitPos m) (hc : IsEqualDropNearUniformNeg c a d Δ) :
    let K := (m - 1) * (a + Δ) + a
    let S := m * d + K
    3 ^ K < 2 ^ S ∧
    ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) * (c.w ⟨0, by have := c.hm; omega⟩ : ℤ)) =
      (2 : ℤ) ^ ((d + a + Δ) * (m - 2) + d + a) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) *
        ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) ∧
    (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) ∧
    (∀ k : ℕ, 1 ≤ k → Δ = m * k → 4 ≤ m → False) ∧
    (m = 3 → Δ = 3 → False) := by
  intro K S
  obtain ⟨ha, hd, hΔ, hd_all, ha_init, ha_last⟩ := hc
  have hm := c.hm
  have hsum_a : (∑ j : Fin m, c.a j) = K :=
    sum_fin_almost_const_w8 hm c.a (a + Δ) a ha_init ha_last
  have hsum_ad : (∑ j : Fin m, (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a]
    have hsum_d : (∑ j : Fin m, c.d j) = m * d := by simp [hd_all]
    rw [hsum_d]; show K + m * d = m * d + K; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w8_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  set C : ℤ := (2 : ℤ) ^ (d + (a + Δ)) - (3 : ℤ) ^ (a + Δ)
  set E : ℤ := (2 : ℤ) ^ d - 1
  have htel := uniform_segment_telescope_w8 (A := a + Δ) (D0 := d) c (m - 2) (by omega) (fun j hj =>
    ⟨ha_init ⟨j, by omega⟩ (by dsimp; omega), hd_all _,
     ha_init ⟨j + 1, by omega⟩ (by dsimp; omega)⟩)
  have hm2_lt : (m - 2) + 1 < m := by omega
  have hs1 := w8_step_int c ⟨m - 2, by omega⟩ hm2_lt
  have hidx_last : (⟨(m - 2) + 1, hm2_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_last, ha_init ⟨m - 2, by omega⟩ (by dsimp; omega), hd_all _, ha_last] at hs1
  have hs2 := w8_last_step_int c
  dsimp only at hs2
  rw [ha_last, hd_all _, ha_init ⟨0, by omega⟩ (by dsimp; omega)] at hs2
  have hclose : (3 : ℤ) ^ (2 * a + Δ) * (C * (c.w ⟨m - 2, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ (2 * d + 2 * a + Δ) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) +
        (2 : ℤ) ^ (d + a) * (3 : ℤ) ^ a * E * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have h3_1 : (3 : ℤ) ^ (2 * a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3_2 : (3 : ℤ) ^ (a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := pow_add 3 a Δ
    have h2_1 : (2 : ℤ) ^ (2 * d + 2 * a + Δ) =
        (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h2_2 : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2_3 : (2 : ℤ) ^ (a + Δ) = (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := pow_add 2 a Δ
    have h2_4 : (2 : ℤ) ^ (d + (a + Δ)) = (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    dsimp only [C, E]
    rw [h3_2] at hs1
    rw [h2_3] at hs2
    rw [h3_1, h3_2, h2_1, h2_2, h2_4]
    linear_combination (3 : ℤ) ^ a * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hs1 +
      (2 : ℤ) ^ d * (2 : ℤ) ^ a * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hs2
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (E - C * (c.w ⟨0, by omega⟩ : ℤ)) =
      (2 : ℤ) ^ ((d + a + Δ) * (m - 2) + d + a) * (3 : ℤ) ^ a * E * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have hpow3 : (3 : ℤ) ^ K = (3 : ℤ) ^ (2 * a + Δ) * (3 : ℤ) ^ ((a + Δ) * (m - 2)) := by
      rw [← pow_add]; congr 1
      show (m - 1) * (a + Δ) + a = 2 * a + Δ + (a + Δ) * (m - 2)
      zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
    have hpow2a : (2 : ℤ) ^ S =
        (2 : ℤ) ^ ((d + (a + Δ)) * (m - 2)) * (2 : ℤ) ^ (2 * d + 2 * a + Δ) := by
      rw [← pow_add]; congr 1
      show m * d + ((m - 1) * (a + Δ) + a) = (d + (a + Δ)) * (m - 2) + (2 * d + 2 * a + Δ)
      zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
    have hpow2b : (2 : ℤ) ^ ((d + a + Δ) * (m - 2) + d + a) =
        (2 : ℤ) ^ ((d + (a + Δ)) * (m - 2)) * (2 : ℤ) ^ (d + a) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow3, hpow2a, hpow2b]
    linear_combination (2 : ℤ) ^ ((d + (a + Δ)) * (m - 2)) * hclose + (3 : ℤ) ^ (2 * a + Δ) * htel
  have hcons' : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) * (c.w ⟨0, by omega⟩ : ℤ)) =
      (2 : ℤ) ^ ((d + a + Δ) * (m - 2) + d + a) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) *
        ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    dsimp only [C, E] at hcons
    rwa [show d + (a + Δ) = d + a + Δ by omega] at hcons
  have hdvd : (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) := by
    set Dm := 2 ^ S - 3 ^ K
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + a + Δ) * (m - 2) + d + a) * 3 ^ a) * ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)) : ℕ) : ℤ) := by
      refine ⟨E - C * (c.w ⟨0, by omega⟩ : ℤ), ?_⟩
      dsimp only [Dm, C, E] at hcons ⊢
      push_cast [le_of_lt h3lt, h1d, h23]
      linear_combination -hcons
    have hdvd_nat : Dm ∣
        (2 ^ ((d + a + Δ) * (m - 2) + d + a) * 3 ^ a) * ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ)) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w8
      (e := (d + a + Δ) * (m - 2) + d + a) (f := a)
      (show 1 ≤ S by show 1 ≤ m * d + ((m - 1) * (a + Δ) + a); nlinarith)
      (show 1 ≤ K by show 1 ≤ (m - 1) * (a + Δ) + a; nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  -- Helper lower bound for `Δ = m * k` (`m ≥ 3`):
  have hmult_bound : ∀ k : ℕ, 1 ≤ k → Δ = m * k →
      2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d) < 3 ^ (m * k) - 2 ^ (m * k) := by
    intro k hk hΔ_eq
    have hK_eq : K = (a + (m - 1) * k) * m := by
      show (m - 1) * (a + Δ) + a = (a + (m - 1) * k) * m
      rw [hΔ_eq]
      zify [show 1 ≤ m by omega]; ring
    have hS_eq : S = (a + d + (m - 1) * k) * m := by
      show m * d + K = _
      rw [hK_eq]; ring
    have h3lt_m : 3 ^ ((a + (m - 1) * k) * m) < 2 ^ ((a + d + (m - 1) * k) * m) := by
      rwa [hK_eq, hS_eq] at h3lt
    have h3lt_base : 3 ^ (a + (m - 1) * k) < 2 ^ (a + d + (m - 1) * k) := by
      by_contra hle
      push Not at hle
      have hpow := Nat.pow_le_pow_left hle m
      rw [← pow_mul, ← pow_mul] at hpow
      omega
    have hD_gt : (2 ^ (a + d + (m - 1) * k)) ^ (m - 1) < 2 ^ S - 3 ^ K := by
      rw [hS_eq, hK_eq, pow_mul, pow_mul]
      have hgt := pow_sub_pow_gt_mul_top_w8 hm (by positivity) h3lt_base
      have h1le : 1 ≤ 2 ^ (a + d + (m - 1) * k) - 3 ^ (a + (m - 1) * k) := by omega
      calc (2 ^ (a + d + (m - 1) * k)) ^ (m - 1)
          = 1 * (2 ^ (a + d + (m - 1) * k)) ^ (m - 1) := (one_mul _).symm
        _ ≤ (2 ^ (a + d + (m - 1) * k) - 3 ^ (a + (m - 1) * k)) *
            (2 ^ (a + d + (m - 1) * k)) ^ (m - 1) := Nat.mul_le_mul_right _ h1le
        _ < (2 ^ (a + d + (m - 1) * k)) ^ m - (3 ^ (a + (m - 1) * k)) ^ m := hgt
    have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := by
      have h2d : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      have h23 : 2 ^ (m * k) < 3 ^ (m * k) :=
        Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.mul_pos (by omega) hk))
      exact Nat.mul_pos (by omega) (by omega)
    have hD_le : 2 ^ S - 3 ^ K ≤ (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := by
      rw [← hΔ_eq] at hrhs_pos ⊢
      exact Nat.le_of_dvd hrhs_pos hdvd
    have htop_eq : (2 ^ (a + d + (m - 1) * k)) ^ (m - 1) =
        2 ^ d * 2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d) := by
      rw [← pow_mul, ← pow_add]; congr 1
      zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
    have hstrict : (2 ^ d - 1) * 2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d) <
        (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := by
      calc (2 ^ d - 1) * 2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d)
          ≤ 2 ^ d * 2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = (2 ^ (a + d + (m - 1) * k)) ^ (m - 1) := htop_eq.symm
        _ < 2 ^ S - 3 ^ K := hD_gt
        _ ≤ (2 ^ d - 1) * (3 ^ (m * k) - 2 ^ (m * k)) := hD_le
    exact Nat.lt_of_mul_lt_mul_left hstrict
  refine ⟨h3lt, hcons', hdvd, ?_, ?_⟩
  · -- **4-PARAMETER ANNIHILATION**: ALL `m ≥ 4, k ≥ 1, a ≥ 1, d ≥ 1` → `False`!
    intro k hk hΔ_eq hm4
    have hlt := hmult_bound k hk hΔ_eq
    have hexp_ge : 2 * (m * k) ≤ (m - 1) * (a + (m - 1) * k) + (m - 2) * d := by
      have hm_sq : 2 * m ≤ (m - 1) * (m - 1) := by
        have h3 : 3 * (m - 1) ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
        omega
      have hmk : 2 * (m * k) ≤ (m - 1) * ((m - 1) * k) := by
        calc 2 * (m * k) = (2 * m) * k := by ring
          _ ≤ ((m - 1) * (m - 1)) * k := Nat.mul_le_mul_right k hm_sq
          _ = (m - 1) * ((m - 1) * k) := by ring
      have hle2 : (m - 1) * ((m - 1) * k) ≤ (m - 1) * (a + (m - 1) * k) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h3lt4 : 3 ^ (m * k) < 2 ^ (2 * (m * k)) := by
      calc 3 ^ (m * k) < 4 ^ (m * k) :=
            Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.mul_pos (by omega) hk))
        _ = (2 ^ 2) ^ (m * k) := by norm_num
        _ = 2 ^ (2 * (m * k)) := by rw [← pow_mul]
    have h2le : 2 ^ (2 * (m * k)) ≤ 2 ^ ((m - 1) * (a + (m - 1) * k) + (m - 2) * d) :=
      Nat.pow_le_pow_right (by decide) hexp_ge
    have hsub_le : 3 ^ (m * k) - 2 ^ (m * k) ≤ 3 ^ (m * k) := Nat.sub_le _ _
    omega
  · -- `m = 3, Δ = 3` (`k = 1`) → `False`!
    intro hm3 hΔ3
    have hlt := hmult_bound 1 (by decide) (by rw [hm3, hΔ3])
    rw [hm3] at hlt
    have hexp7 : 7 ≤ (3 - 1) * (a + (3 - 1) * 1) + (3 - 2) * d := by omega
    have h128 : 128 ≤ 2 ^ ((3 - 1) * (a + (3 - 1) * 1) + (3 - 2) * d) := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ ((3 - 1) * (a + (3 - 1) * 1) + (3 - 2) * d) := Nat.pow_le_pow_right (by decide) hexp7
    have h19 : 3 ^ (3 * 1) - 2 ^ (3 * 1) = 19 := by decide
    omega

end AllMEqualDropNearUniform

/-! ## §2. ALL-`m` (`∀ m ≥ 2`) Equal-Ascent Near-Uniform `m`-Circuits (`+δ` & `-δ`) -/

section AllMEqualAscentNearUniform

/-- Predicate: equal-ascent (`∀ j, a j = a`) near-uniform `m`-circuit with ONE LARGER drop
`d_{m-1} = d + δ` and `d_0 = ... = d_{m-2} = d`. -/
def IsEqualAscentNearUniformPos {m : ℕ} (c : W8GeneralMCircuitPos m) (a d δ : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ δ ∧
  (∀ j : Fin m, c.a j = a) ∧
  (∀ j : Fin m, j.1 + 1 < m → c.d j = d) ∧
  c.d ⟨m - 1, by have := c.hm; omega⟩ = d + δ

/-- Predicate: equal-ascent (`∀ j, a j = a`) near-uniform `m`-circuit with ONE SMALLER drop
`d_{m-1} = d` and `d_0 = ... = d_{m-2} = d + δ`. -/
def IsEqualAscentNearUniformNeg {m : ℕ} (c : W8GeneralMCircuitPos m) (a d δ : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ δ ∧
  (∀ j : Fin m, c.a j = a) ∧
  (∀ j : Fin m, j.1 + 1 < m → c.d j = d + δ) ∧
  c.d ⟨m - 1, by have := c.hm; omega⟩ = d

/-- **THEOREM 6 (ALL-`m` EQUAL-ASCENT NEAR-UNIFORM `+δ` CONSERVATION LAW & ZERO-BAKER `δ = m * s` ANNIHILATION!)**:
For **EVERY `m ≥ 2`**, `a, d, δ ≥ 1`, and ANY `m`-circuit `c` with `IsEqualAscentNearUniformPos c a d δ`:
1. **EXACT ALL-`m` CONSERVATION IDENTITY**:
   `D_m * ((2^d - 1) - (2^(d+a) - 3^a) * w_0) = 2^((d+a)(m-1) + d) * (3^a - 2^a) * (2^δ - 1)`;
2. **UNIVERSAL `m`-INDEPENDENT DIVISIBILITY**:
   `(2 ^ (m * (a + d) + δ) - 3 ^ (m * a)) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1)`;
3. **UNCONDITIONAL ALL-`m` (`m ≥ 3`), ALL-`s` RIGIDITY (`δ = m * s`)**:
   `(m - 2) * (a + d) < 2 * s` — instantaneously proving **`False`** whenever **`2 * s ≤ (m - 2) * (a + d)`**,
   in particular for **ALL `m ≥ 3, δ = m` (`s = 1`)** AND **ALL `m ≥ 4, δ = 2 * m` (`s = 2`)** across ALL `a, d ≥ 1`! -/
theorem all_m_equal_ascent_near_uniform_pos_conservation_and_annihilation {m a d δ : ℕ}
    (c : W8GeneralMCircuitPos m) (hc : IsEqualAscentNearUniformPos c a d δ) :
    3 ^ (m * a) < 2 ^ (m * (a + d) + δ) ∧
    ((2 : ℤ) ^ (m * (a + d) + δ) - (3 : ℤ) ^ (m * a)) *
      (((2 : ℤ) ^ d - 1) - ((2 : ℤ) ^ (d + a) - (3 : ℤ) ^ a) * (c.w ⟨0, by have := c.hm; omega⟩ : ℤ)) =
      (2 : ℤ) ^ ((d + a) * (m - 1) + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) ∧
    (2 ^ (m * (a + d) + δ) - 3 ^ (m * a)) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) ∧
    (∀ s : ℕ, 1 ≤ s → δ = m * s → 3 ≤ m → (m - 2) * (a + d) < 2 * s) ∧
    (3 ≤ m → δ = m → False) ∧
    (4 ≤ m → δ = 2 * m → False) := by
  obtain ⟨ha, hd, hδ, ha_all, hd_init, hd_last⟩ := hc
  have hm := c.hm
  have hsum_a : (∑ j : Fin m, c.a j) = m * a := by simp [ha_all]
  have hsum_d : (∑ j : Fin m, c.d j) = m * d + δ := by
    rw [sum_fin_almost_const_w8 hm c.d d (d + δ) hd_init hd_last]
    have hmul : (m - 1) * d + d = m * d := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  have hsum_ad : (∑ j : Fin m, (c.a j + c.d j)) = m * (a + d) + δ := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]; ring
  have h3lt : 3 ^ (m * a) < 2 ^ (m * (a + d) + δ) := by
    have h := w8_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  -- Telescope ALL `m - 1` uniform steps `0 .. m - 2` (`L = m - 1`)!
  set C : ℤ := (2 : ℤ) ^ (d + a) - (3 : ℤ) ^ a
  set E : ℤ := (2 : ℤ) ^ d - 1
  have htel := uniform_segment_telescope_w8 (A := a) (D0 := d) c (m - 1) (by omega) (fun j hj =>
    ⟨ha_all _, hd_init ⟨j, by omega⟩ (by dsimp; omega), ha_all _⟩)
  -- Closing wrap-around step `j = m - 1`:
  have hlast := w8_last_step_int c
  dsimp only at hlast
  rw [ha_all _, hd_last, ha_all _] at hlast
  have hclose : (3 : ℤ) ^ a * (C * (c.w ⟨m - 1, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ (d + δ + a) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) +
        (2 : ℤ) ^ d * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) := by
    have h2_1 : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2_2 : (2 : ℤ) ^ (d + δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ := pow_add 2 d δ
    have h2_3 : (2 : ℤ) ^ (d + δ + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a := by
      rw [← pow_add, ← pow_add]
    dsimp only [C, E]
    rw [h2_2] at hlast
    rw [h2_1, h2_3]
    linear_combination ((2 : ℤ) ^ d * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hlast
  have hcons : ((2 : ℤ) ^ (m * (a + d) + δ) - (3 : ℤ) ^ (m * a)) * (E - C * (c.w ⟨0, by omega⟩ : ℤ)) =
      (2 : ℤ) ^ ((d + a) * (m - 1) + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) := by
    have hpow3 : (3 : ℤ) ^ (m * a) = (3 : ℤ) ^ a * (3 : ℤ) ^ (a * (m - 1)) := by
      rw [← pow_add]; congr 1
      zify [show 1 ≤ m by omega]; ring
    have hpow2a : (2 : ℤ) ^ (m * (a + d) + δ) =
        (2 : ℤ) ^ ((d + a) * (m - 1)) * (2 : ℤ) ^ (d + δ + a) := by
      rw [← pow_add]; congr 1
      zify [show 1 ≤ m by omega]; ring
    have hpow2b : (2 : ℤ) ^ ((d + a) * (m - 1) + d) =
        (2 : ℤ) ^ ((d + a) * (m - 1)) * (2 : ℤ) ^ d := pow_add 2 _ d
    rw [hpow3, hpow2a, hpow2b]
    linear_combination (2 : ℤ) ^ ((d + a) * (m - 1)) * hclose + (3 : ℤ) ^ a * htel
  have hdvd : (2 ^ (m * (a + d) + δ) - 3 ^ (m * a)) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := by
    set Dm := 2 ^ (m * (a + d) + δ) - 3 ^ (m * a)
    have h23 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + a) * (m - 1) + d) * 3 ^ 0) * ((3 ^ a - 2 ^ a) * (2 ^ δ - 1)) : ℕ) : ℤ) := by
      refine ⟨E - C * (c.w ⟨0, by omega⟩ : ℤ), ?_⟩
      dsimp only [Dm, C, E] at hcons ⊢
      push_cast [le_of_lt h3lt, h23, h1δ]
      linear_combination -hcons
    have hdvd_nat : Dm ∣
        (2 ^ ((d + a) * (m - 1) + d) * 3 ^ 0) * ((3 ^ a - 2 ^ a) * (2 ^ δ - 1)) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w8
      (e := (d + a) * (m - 1) + d) (f := 0) (by nlinarith) (by nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  -- Rigidity bound for `δ = m * s` (`m ≥ 3`):
  have hrig : ∀ s : ℕ, 1 ≤ s → δ = m * s → 3 ≤ m → (m - 2) * (a + d) < 2 * s := by
    intro s hs hδ_eq hm3
    have hS_eq : m * (a + d) + δ = (a + d + s) * m := by rw [hδ_eq]; ring
    have hK_eq : m * a = a * m := mul_comm m a
    have h3lt_m : 3 ^ (a * m) < 2 ^ ((a + d + s) * m) := by rwa [hS_eq, hK_eq] at h3lt
    have h3lt_base : 3 ^ a < 2 ^ (a + d + s) := by
      by_contra hle
      push Not at hle
      have hpow := Nat.pow_le_pow_left hle m
      rw [← pow_mul, ← pow_mul] at hpow
      omega
    have hD_gt : 3 ^ a * 2 ^ ((m - 2) * (a + d + s)) < 2 ^ (m * (a + d) + δ) - 3 ^ (m * a) := by
      conv_rhs => rw [hS_eq, hK_eq, pow_mul, pow_mul]
      have hgt := pow_sub_pow_gt_mul_top_w8 hm (by positivity) h3lt_base
      have h1le : 1 ≤ 2 ^ (a + d + s) - 3 ^ a := by omega
      have htop_eq : (2 ^ (a + d + s)) ^ (m - 1) =
          2 ^ (a + d + s) * 2 ^ ((m - 2) * (a + d + s)) := by
        rw [← pow_mul, ← pow_add]; congr 1
        zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
      calc 3 ^ a * 2 ^ ((m - 2) * (a + d + s))
          < 2 ^ (a + d + s) * 2 ^ ((m - 2) * (a + d + s)) :=
            Nat.mul_lt_mul_of_pos_right h3lt_base (by positivity)
        _ = 1 * (2 ^ (a + d + s)) ^ (m - 1) := by rw [one_mul, htop_eq]
        _ ≤ (2 ^ (a + d + s) - 3 ^ a) * (2 ^ (a + d + s)) ^ (m - 1) := Nat.mul_le_mul_right _ h1le
        _ < (2 ^ (a + d + s)) ^ m - (3 ^ a) ^ m := hgt
    have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := by
      have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
      have h2 : 2 ≤ 2 ^ δ := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ
      exact Nat.mul_pos (by omega) (by omega)
    have hD_le : 2 ^ (m * (a + d) + δ) - 3 ^ (m * a) < 3 ^ a * 2 ^ (m * s) := by
      have hle := Nat.le_of_dvd hrhs_pos hdvd
      have hsub1 : 3 ^ a - 2 ^ a ≤ 3 ^ a := Nat.sub_le _ _
      have hsub2 : 2 ^ δ - 1 < 2 ^ (m * s) := by
        rw [hδ_eq]; have : 1 ≤ 2 ^ (m * s) := Nat.one_le_pow _ _ (by decide); omega
      have h3pos : 0 < 3 ^ a := by positivity
      calc 2 ^ (m * (a + d) + δ) - 3 ^ (m * a)
          ≤ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := hle
        _ ≤ 3 ^ a * (2 ^ δ - 1) := Nat.mul_le_mul_right _ hsub1
        _ < 3 ^ a * 2 ^ (m * s) := Nat.mul_lt_mul_of_pos_left hsub2 h3pos
    have hpow_lt : 2 ^ ((m - 2) * (a + d + s)) < 2 ^ (m * s) :=
      Nat.lt_of_mul_lt_mul_left (lt_trans hD_gt hD_le)
    have hexp_lt : (m - 2) * (a + d + s) < m * s := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    zify [show 2 ≤ m by omega] at hexp_lt ⊢
    linarith
  refine ⟨h3lt, hcons, hdvd, hrig, ?_, ?_⟩
  · intro hm3 hδm
    have hlt := hrig 1 (by decide) (by rw [hδm, mul_one]) hm3
    have : 1 * 2 ≤ (m - 2) * (a + d) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro hm4 hδ2m
    have hlt := hrig 2 (by decide) (by rw [hδ2m, mul_comm]) (by omega)
    have : 2 * 2 ≤ (m - 2) * (a + d) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **THEOREM 7 (ALL-`m` EQUAL-ASCENT NEAR-UNIFORM `-δ` CONSERVATION LAW & UNCONDITIONAL 4-PARAMETER `m ≥ 4`, ALL-`s` ANNIHILATION!)**:
For **EVERY `m ≥ 2`**, `a, d, δ ≥ 1`, and ANY `m`-circuit `c` with `IsEqualAscentNearUniformNeg c a d δ`
(`a_j = a`, `d_0 = ... = d_{m-2} = d + δ`, `d_{m-1} = d` — ONE SMALLER drop!):
1. **EXACT ALL-`m` CONSERVATION IDENTITY**:
   `D_m * ((2^(d+δ+a) - 3^a) * w_0 - (2^(d+δ) - 1)) = 2^((d+δ+a)(m-1) + d) * (3^a - 2^a) * (2^δ - 1)`;
2. **UNIVERSAL `m`-INDEPENDENT DIVISIBILITY**:
   `D_m ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1)` where `D_m = 2 ^ (m * a + (m - 1) * (d + δ) + d) - 3 ^ (m * a)`;
3. **UNCONDITIONAL 4-PARAMETER ZERO-BAKER ANNIHILATION (`δ = m * s`)**:
   - **FOR ALL `m ≥ 4`, ALL `s ≥ 1`, ALL `a ≥ 1`, ALL `d ≥ 1` (COMPLETELY UNBOUNDED `s`!)**: **`False`**!
   - **FOR `m = 3`, ALL `s ≤ a + d` (in particular ALL `s ∈ {1, 2}` ∀ `a, d ≥ 1`)**: **`False`**! -/
theorem all_m_equal_ascent_near_uniform_neg_conservation_and_all_s_m_ge_4_annihilation {m a d δ : ℕ}
    (c : W8GeneralMCircuitPos m) (hc : IsEqualAscentNearUniformNeg c a d δ) :
    let K := m * a
    let S := m * a + (m - 1) * (d + δ) + d
    3 ^ K < 2 ^ S ∧
    ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * (c.w ⟨0, by have := c.hm; omega⟩ : ℤ) -
        ((2 : ℤ) ^ (d + δ) - 1)) =
      (2 : ℤ) ^ ((d + δ + a) * (m - 1) + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) ∧
    (2 ^ S - 3 ^ K) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) ∧
    (∀ s : ℕ, 1 ≤ s → δ = m * s → 4 ≤ m → False) ∧
    (∀ s : ℕ, 1 ≤ s → δ = 3 * s → m = 3 → s ≤ a + d → False) := by
  intro K S
  obtain ⟨ha, hd, hδ, ha_all, hd_init, hd_last⟩ := hc
  have hm := c.hm
  have hsum_a : (∑ j : Fin m, c.a j) = K := by simp [ha_all]; rfl
  have hsum_d : (∑ j : Fin m, c.d j) = (m - 1) * (d + δ) + d :=
    sum_fin_almost_const_w8 hm c.d (d + δ) d hd_init hd_last
  have hsum_ad : (∑ j : Fin m, (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show m * a + ((m - 1) * (d + δ) + d) = m * a + (m - 1) * (d + δ) + d; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w8_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  set C : ℤ := (2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a
  set E : ℤ := (2 : ℤ) ^ (d + δ) - 1
  have htel := uniform_segment_telescope_w8 (A := a) (D0 := d + δ) c (m - 1) (by omega) (fun j hj =>
    ⟨ha_all _, hd_init ⟨j, by omega⟩ (by dsimp; omega), ha_all _⟩)
  have hlast := w8_last_step_int c
  dsimp only at hlast
  rw [ha_all _, hd_last, ha_all _] at hlast
  have hclose : (3 : ℤ) ^ a * (C * (c.w ⟨m - 1, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ (d + a) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) -
        (2 : ℤ) ^ d * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) := by
    have h2_1 : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2_2 : (2 : ℤ) ^ (d + δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ := pow_add 2 d δ
    have h2_3 : (2 : ℤ) ^ (d + δ + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a := by
      rw [← pow_add, ← pow_add]
    dsimp only [C, E]
    rw [h2_1, h2_2, h2_3]
    linear_combination ((2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hlast
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (C * (c.w ⟨0, by omega⟩ : ℤ) - E) =
      (2 : ℤ) ^ ((d + δ + a) * (m - 1) + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) := by
    have hpow3 : (3 : ℤ) ^ K = (3 : ℤ) ^ a * (3 : ℤ) ^ (a * (m - 1)) := by
      rw [← pow_add]; congr 1
      show m * a = a + a * (m - 1)
      zify [show 1 ≤ m by omega]; ring
    have hpow2a : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + δ + a) * (m - 1)) * (2 : ℤ) ^ (d + a) := by
      rw [← pow_add]; congr 1
      show m * a + (m - 1) * (d + δ) + d = (d + δ + a) * (m - 1) + (d + a)
      zify [show 1 ≤ m by omega]; ring
    have hpow2b : (2 : ℤ) ^ ((d + δ + a) * (m - 1) + d) =
        (2 : ℤ) ^ ((d + δ + a) * (m - 1)) * (2 : ℤ) ^ d := pow_add 2 _ d
    rw [hpow3, hpow2a, hpow2b]
    linear_combination -(2 : ℤ) ^ ((d + δ + a) * (m - 1)) * hclose - (3 : ℤ) ^ a * htel
  have hdvd : (2 ^ S - 3 ^ K) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := by
    set Dm := 2 ^ S - 3 ^ K
    have h23 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
    have hdvd_z : (Dm : ℤ) ∣
        (((2 ^ ((d + δ + a) * (m - 1) + d) * 3 ^ 0) * ((3 ^ a - 2 ^ a) * (2 ^ δ - 1)) : ℕ) : ℤ) := by
      refine ⟨C * (c.w ⟨0, by omega⟩ : ℤ) - E, ?_⟩
      dsimp only [Dm, C, E] at hcons ⊢
      push_cast [le_of_lt h3lt, h23, h1δ]
      linear_combination -hcons
    have hdvd_nat : Dm ∣
        (2 ^ ((d + δ + a) * (m - 1) + d) * 3 ^ 0) * ((3 ^ a - 2 ^ a) * (2 ^ δ - 1)) :=
      Int.natCast_dvd_natCast.mp hdvd_z
    have hcop := coprime_two_pow_mul_three_pow_of_sub_w8
      (e := (d + δ + a) * (m - 1) + d) (f := 0)
      (show 1 ≤ S by show 1 ≤ m * a + (m - 1) * (d + δ) + d; nlinarith)
      (show 1 ≤ K by show 1 ≤ m * a; nlinarith) h3lt
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  -- Shared exponent inequality for `δ = m * s` (`m ≥ 3`): `(m - 2) * (a + d + (m - 1) * s) < m * s`!
  have hmult_lt : ∀ s : ℕ, 1 ≤ s → δ = m * s → 3 ≤ m →
      (m - 2) * (a + d + (m - 1) * s) < m * s := by
    intro s hs hδ_eq hm3
    have hS_eq : S = (a + d + (m - 1) * s) * m := by
      show m * a + (m - 1) * (d + δ) + d = _
      rw [hδ_eq]
      zify [show 1 ≤ m by omega]; ring
    have hK_eq : K = a * m := mul_comm m a
    have h3lt_m : 3 ^ (a * m) < 2 ^ ((a + d + (m - 1) * s) * m) := by rwa [hS_eq, hK_eq] at h3lt
    have h3lt_base : 3 ^ a < 2 ^ (a + d + (m - 1) * s) := by
      by_contra hle
      push Not at hle
      have hpow := Nat.pow_le_pow_left hle m
      rw [← pow_mul, ← pow_mul] at hpow
      omega
    have hD_gt : 3 ^ a * 2 ^ ((m - 2) * (a + d + (m - 1) * s)) < 2 ^ S - 3 ^ K := by
      conv_rhs => rw [hS_eq, hK_eq, pow_mul, pow_mul]
      have hgt := pow_sub_pow_gt_mul_top_w8 hm (by positivity) h3lt_base
      have h1le : 1 ≤ 2 ^ (a + d + (m - 1) * s) - 3 ^ a := by omega
      have htop_eq : (2 ^ (a + d + (m - 1) * s)) ^ (m - 1) =
          2 ^ (a + d + (m - 1) * s) * 2 ^ ((m - 2) * (a + d + (m - 1) * s)) := by
        rw [← pow_mul, ← pow_add]; congr 1
        zify [show 2 ≤ m by omega, show 1 ≤ m by omega]; ring
      calc 3 ^ a * 2 ^ ((m - 2) * (a + d + (m - 1) * s))
          < 2 ^ (a + d + (m - 1) * s) * 2 ^ ((m - 2) * (a + d + (m - 1) * s)) :=
            Nat.mul_lt_mul_of_pos_right h3lt_base (by positivity)
        _ = 1 * (2 ^ (a + d + (m - 1) * s)) ^ (m - 1) := by rw [one_mul, htop_eq]
        _ ≤ (2 ^ (a + d + (m - 1) * s) - 3 ^ a) * (2 ^ (a + d + (m - 1) * s)) ^ (m - 1) :=
            Nat.mul_le_mul_right _ h1le
        _ < (2 ^ (a + d + (m - 1) * s)) ^ m - (3 ^ a) ^ m := hgt
    have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := by
      have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
      have h2 : 2 ≤ 2 ^ δ := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ
      exact Nat.mul_pos (by omega) (by omega)
    have hD_le : 2 ^ S - 3 ^ K < 3 ^ a * 2 ^ (m * s) := by
      have hle := Nat.le_of_dvd hrhs_pos hdvd
      have hsub1 : 3 ^ a - 2 ^ a ≤ 3 ^ a := Nat.sub_le _ _
      have hsub2 : 2 ^ δ - 1 < 2 ^ (m * s) := by
        rw [hδ_eq]; have : 1 ≤ 2 ^ (m * s) := Nat.one_le_pow _ _ (by decide); omega
      have h3pos : 0 < 3 ^ a := by positivity
      calc 2 ^ S - 3 ^ K ≤ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) := hle
        _ ≤ 3 ^ a * (2 ^ δ - 1) := Nat.mul_le_mul_right _ hsub1
        _ < 3 ^ a * 2 ^ (m * s) := Nat.mul_lt_mul_of_pos_left hsub2 h3pos
    have hpow_lt : 2 ^ ((m - 2) * (a + d + (m - 1) * s)) < 2 ^ (m * s) :=
      Nat.lt_of_mul_lt_mul_left (lt_trans hD_gt hD_le)
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  refine ⟨h3lt, hcons, hdvd, ?_, ?_⟩
  · -- **4-PARAMETER ANNIHILATION**: ALL `m ≥ 4, s ≥ 1, a ≥ 1, d ≥ 1` → `False`!
    intro s hs hδ_eq hm4
    have hlt := hmult_lt s hs hδ_eq (by omega)
    have hm_ineq : m ≤ (m - 2) * (m - 1) := by
      have h2 : 2 * (m - 1) ≤ (m - 2) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
      omega
    have hms : m * s ≤ (m - 2) * ((m - 1) * s) := by
      calc m * s ≤ ((m - 2) * (m - 1)) * s := Nat.mul_le_mul_right s hm_ineq
        _ = (m - 2) * ((m - 1) * s) := by ring
    have hle : (m - 2) * ((m - 1) * s) ≤ (m - 2) * (a + d + (m - 1) * s) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · -- `m = 3`: ALL `s ≤ a + d` (in particular ALL `s ∈ {1, 2}` ∀ `a, d ≥ 1`) → `False`!
    intro s hs hδ_eq hm3 hs_le
    have hlt := hmult_lt s hs (by rw [hm3, hδ_eq]) (by omega)
    rw [hm3] at hlt
    omega

end AllMEqualAscentNearUniform

/-! ## §3. Mandatory Double Brutal Falsification (`3x - 1` + ALL 7 Explicit `m = 3, 4` Positive `ℤ_{(2)}` Rational Cycles) & Wave 8 Master Capstone -/

section Wave8DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `3`-circuit certifying why `ℤ`-integrality is ESSENTIAL
for ALL `m = 3` theorems in §§1–2! -/
structure W8RatThreeCircuit (a₀ a₁ a₂ d₀ d₁ d₂ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  hy0_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1
  hy1_pos : 0 < (2 : ℚ) ^ a₁ * w₁ - 1
  hy2_pos : 0 < (2 : ℚ) ^ a₂ * w₂ - 1
  hw0_z2 : w₀.den % 2 = 1
  hw1_z2 : w₁.den % 2 = 1
  hw2_z2 : w₂.den % 2 = 1
  hstep0 : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1)
  hstep1 : (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₂ * w₂ - 1)
  hstep2 : (3 : ℚ) ^ a₂ * w₂ - 1 = (2 : ℚ) ^ d₂ * ((2 : ℚ) ^ a₀ * w₀ - 1)

/-- Explicit positive `ℤ_{(2)}` rational `4`-circuit certifying why `ℤ`-integrality is ESSENTIAL
for BOTH 4-parameter `m ≥ 4` annihilation theorems (Theorems 5 & 7)! -/
structure W8RatFourCircuit (a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℕ) where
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

/-- **THEOREM 8 (MANDATORY DOUBLE BRUTAL FALSIFICATION ACROSS `m = 3`, `m = 4`, `ℤ_{(2)}`, & `3x - 1`!)**:
Explicitly witnesses ALL 7 positive `ℤ_{(2)}` near-uniform `3`-circuits and `4`-circuits violating
Theorems 2–7 over `ℤ_{(2)}` (proving `ℤ`-integrality is 100% ESSENTIAL!), PLUS the `3x - 1`
integer `1`-circuit `{5, 7}` and `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`:
1. `ED+ m = 3, Δ = 3` (`a = [1,1,4], d = [2,2,2]`, den `3367`) — falsifies Theorem 2 over `ℤ_{(2)}`;
2. `ED+ m = 3, Δ = 1`, odd `m = 3`, odd `a = 1`, EVEN `d = 2` (`a = [1,1,2], d = [2,2,2]`, den `943`) — falsifies Theorem 3 Branch B over `ℤ_{(2)}`;
3. `ED+ m = 3, Δ = 1`, even `a = 2`, ODD `d = 3` (`a = [2,2,3], d = [3,3,3]`, den `63349`) — falsifies Theorem 3 Branch A over `ℤ_{(2)}`;
4. `ED+ m = 3, Δ = 3` (prime `19`), Fermat `d = 4 = 2^2` (`a = [2,2,5], d = [4,4,4]`, den `2077469`) — falsifies Theorem 4 over `ℤ_{(2)}`;
5. `EA+ m = 3, δ = 3` (`a = [1,1,1], d = [1,1,4]`, den `485`) — falsifies Theorem 6 over `ℤ_{(2)}`;
6. `ED- m = 4, Δ = 4` (`a = [5,5,5,1], d = [3,3,3,3]`, den `45077747`) — falsifies Theorem 5 (4-parameter annihilation!) over `ℤ_{(2)}`;
7. `EA- m = 4, δ = 4` (`a = [1,1,1,1], d = [5,5,5,1]`, den `209699`) — falsifies Theorem 7 (4-parameter annihilation!) over `ℤ_{(2)}`;
8. `3x - 1` integer `1`-circuit `{5, 7}` & `2`-circuit `{17..91}` (`a = [3, 2], d = [2, 4]`)! -/
theorem wave8_double_falsification_witnesses :
    Nonempty (W8RatThreeCircuit 1 1 4 2 2 2) ∧
    Nonempty (W8RatThreeCircuit 1 1 2 2 2 2) ∧
    Nonempty (W8RatThreeCircuit 2 2 3 3 3 3) ∧
    (Nat.Prime (3 ^ 3 - 2 ^ 3) ∧ Nonempty (W8RatThreeCircuit 2 2 5 4 4 4)) ∧
    Nonempty (W8RatThreeCircuit 1 1 1 1 1 4) ∧
    Nonempty (W8RatFourCircuit 5 5 5 1 3 3 3 3) ∧
    Nonempty (W8RatFourCircuit 1 1 1 1 5 5 5 1) ∧
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5) ∧
      (3 ^ 3 * 2 + 1 = 55 ∧ 3 * 55 - 1 = 4 * 41 ∧ 3 ^ 2 * 10 + 1 = 91 ∧ 3 * 91 - 1 = 16 * 17)) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, ?_, by decide⟩
  · -- 1. `ED+ m = 3, Δ = 3`
    exact ⟨{
      w₀ := 4209 / 3367, w₁ := 2841 / 3367, w₂ := 291 / 3367
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hw0_z2 := by rw [show (4209 / 3367 : ℚ) = mkRat 4209 3367 by norm_num]; decide
      hw1_z2 := by rw [show (2841 / 3367 : ℚ) = mkRat 2841 3367 by norm_num]; decide
      hw2_z2 := by rw [show (291 / 3367 : ℚ) = mkRat 291 3367 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num }⟩
  · -- 2. `ED+ m = 3, Δ = 1`, odd `m = 3`, odd `a = 1`, even `d = 2`
    exact ⟨{
      w₀ := 681 / 943, w₁ := 609 / 943, w₂ := 291 / 943
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hw0_z2 := by rw [show (681 / 943 : ℚ) = mkRat 681 943 by norm_num]; decide
      hw1_z2 := by rw [show (609 / 943 : ℚ) = mkRat 609 943 by norm_num]; decide
      hw2_z2 := by rw [show (291 / 943 : ℚ) = mkRat 291 943 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num }⟩
  · -- 3. `ED+ m = 3, Δ = 1`, even `a = 2`, odd `d = 3`
    exact ⟨{
      w₀ := 22085 / 63349, w₁ := 20069 / 63349, w₂ := 9751 / 63349
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hw0_z2 := by rw [show (22085 / 63349 : ℚ) = mkRat 22085 63349 by norm_num]; decide
      hw1_z2 := by rw [show (20069 / 63349 : ℚ) = mkRat 20069 63349 by norm_num]; decide
      hw2_z2 := by rw [show (9751 / 63349 : ℚ) = mkRat 9751 63349 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num }⟩
  · -- 4. `ED+ m = 3, Δ = 3` (prime `19`), Fermat `d = 4 = 2^2`
    exact ⟨{
      w₀ := 757605 / 2077469, w₁ := 593445 / 2077469, w₂ := 71295 / 2077469
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hw0_z2 := by rw [show (757605 / 2077469 : ℚ) = mkRat 757605 2077469 by norm_num]; decide
      hw1_z2 := by rw [show (593445 / 2077469 : ℚ) = mkRat 593445 2077469 by norm_num]; decide
      hw2_z2 := by rw [show (71295 / 2077469 : ℚ) = mkRat 71295 2077469 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num }⟩
  · -- 5. `EA+ m = 3, δ = 3`
    exact ⟨{
      w₀ := 261 / 485, w₁ := 317 / 485, w₂ := 359 / 485
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num
      hw0_z2 := by rw [show (261 / 485 : ℚ) = mkRat 261 485 by norm_num]; decide
      hw1_z2 := by rw [show (317 / 485 : ℚ) = mkRat 317 485 by norm_num]; decide
      hw2_z2 := by rw [show (359 / 485 : ℚ) = mkRat 359 485 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num }⟩
  · -- 6. `ED- m = 4, Δ = 4`
    exact ⟨{
      w₀ := 2252537 / 45077747, w₁ := 3370745 / 45077747
      w₂ := 4432169 / 45077747, w₃ := 87035081 / 45077747
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num, hy3_pos := by norm_num
      hw0_z2 := by rw [show (2252537 / 45077747 : ℚ) = mkRat 2252537 45077747 by norm_num]; decide
      hw1_z2 := by rw [show (3370745 / 45077747 : ℚ) = mkRat 3370745 45077747 by norm_num]; decide
      hw2_z2 := by rw [show (4432169 / 45077747 : ℚ) = mkRat 4432169 45077747 by norm_num]; decide
      hw3_z2 := by rw [show (87035081 / 45077747 : ℚ) = mkRat 87035081 45077747 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num, hstep3 := by norm_num }⟩
  · -- 7. `EA- m = 4, δ = 4`
    exact ⟨{
      w₀ := 132353 / 209699, w₁ := 107777 / 209699
      w₂ := 106625 / 209699, w₃ := 106571 / 209699
      hy0_pos := by norm_num, hy1_pos := by norm_num, hy2_pos := by norm_num, hy3_pos := by norm_num
      hw0_z2 := by rw [show (132353 / 209699 : ℚ) = mkRat 132353 209699 by norm_num]; decide
      hw1_z2 := by rw [show (107777 / 209699 : ℚ) = mkRat 107777 209699 by norm_num]; decide
      hw2_z2 := by rw [show (106625 / 209699 : ℚ) = mkRat 106625 209699 by norm_num]; decide
      hw3_z2 := by rw [show (106571 / 209699 : ℚ) = mkRat 106571 209699 by norm_num]; decide
      hstep0 := by norm_num, hstep1 := by norm_num, hstep2 := by norm_num, hstep3 := by norm_num }⟩

/-- **WAVE 8 MASTER CAPSTONE**: Unified ALL-`m` (`∀ m ≥ 2`), ZERO-Baker, ZERO-PNT, ZERO-search
result bundling ALL FOUR near-uniform `m`-circuit conservation laws, the `100%` `Δ = m` (`∀ m ≥ 2`)
and `Δ = 2 * m` (`∀ m ≥ 7`) impossibilities, the `Δ = 1` complete parity/QR/Fermat dichotomy,
the ALL-`m` prime-`(3^Δ - 2^Δ)` Fermat-drop exclusion, the `δ = m` (`∀ m ≥ 3`) and `δ = 2 * m`
(`∀ m ≥ 4`) impossibilities, AND BOTH 4-parameter `m ≥ 4` ALL-`k`/ALL-`s` annihilations! -/
theorem phase25_pillar2_wave8_all_m_near_uniform_conservation_master :
    (∀ {m a d : ℕ} (c : W8GeneralMCircuitPos m), IsEqualDropNearUniformPos c a d m → False) ∧
    (∀ {m a d : ℕ} (c : W8GeneralMCircuitPos m), 7 ≤ m →
      IsEqualDropNearUniformPos c a d (2 * m) → False) ∧
    (∀ {m a d : ℕ} (c : W8GeneralMCircuitPos m), IsEqualDropNearUniformPos c a d 1 →
      (((m * a) % 2 = 0 → (d % 2 = 1 → False) ∧ (∀ t, 1 ≤ t → d = 2 ^ t → False)) ∧
        ((m * a) % 2 = 1 → d % 2 = 0 → False))) ∧
    (∀ {m a Δ t : ℕ} (c : W8GeneralMCircuitPos m), 2 ≤ t →
      IsEqualDropNearUniformPos c a (2 ^ t) Δ → (m * a + Δ) % 2 = 1 → Δ % 2 = 1 →
      (Δ = 1 ∨ (3 ^ Δ - 2 ^ Δ).Prime) → False) ∧
    (∀ {m a d k : ℕ} (c : W8GeneralMCircuitPos m), 4 ≤ m → 1 ≤ k →
      IsEqualDropNearUniformNeg c a d (m * k) → False) ∧
    (∀ {m a d : ℕ} (c : W8GeneralMCircuitPos m), 3 ≤ m →
      IsEqualAscentNearUniformPos c a d m → False) ∧
    (∀ {m a d : ℕ} (c : W8GeneralMCircuitPos m), 4 ≤ m →
      IsEqualAscentNearUniformPos c a d (2 * m) → False) ∧
    (∀ {m a d s : ℕ} (c : W8GeneralMCircuitPos m), 4 ≤ m → 1 ≤ s →
      IsEqualAscentNearUniformNeg c a d (m * s) → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m a d c hc
    exact (all_m_equal_drop_pos_multiple_gap_rigidity_and_unit_m_impossibility c (k := 1)
      (by decide) (by simpa using hc)).2.1 rfl
  · intro m a d c hm7 hc
    exact (all_m_equal_drop_pos_multiple_gap_rigidity_and_unit_m_impossibility c (k := 2)
      (by decide) (by simpa [mul_comm] using hc)).2.2 rfl hm7
  · intro m a d c hc
    have h := all_m_equal_drop_unit_excess_complete_parity_qr_fermat_dichotomy c hc
    exact ⟨fun hev => ⟨(h.2.1 hev).2.1, (h.2.1 hev).2.2⟩, h.2.2⟩
  · intro m a Δ t c ht2 hc hKo hΔo hpr
    exact (all_m_equal_drop_odd_K_prime_gap_fermat_drop_exclusion c ht2 hc hKo).2.2 hΔo hpr
  · intro m a d k c hm4 hk hc
    exact (all_m_equal_drop_near_uniform_neg_conservation_and_all_k_m_ge_4_annihilation c hc).2.2.2.1
      k hk rfl hm4
  · intro m a d c hm3 hc
    exact (all_m_equal_ascent_near_uniform_pos_conservation_and_annihilation c hc).2.2.2.2.1 hm3 rfl
  · intro m a d c hm4 hc
    exact (all_m_equal_ascent_near_uniform_pos_conservation_and_annihilation c hc).2.2.2.2.2 hm4 rfl
  · intro m a d s c hm4 hs hc
    exact (all_m_equal_ascent_near_uniform_neg_conservation_and_all_s_m_ge_4_annihilation c hc).2.2.2.1
      s hs rfl hm4

end Wave8DoubleFalsificationAndMaster

end AllMNearUniformMCircuitConservationAndFourParameterAnnihilationZeroPNT
end
