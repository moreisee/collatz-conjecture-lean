module

public import Collatz.Wall1FourierCoboundaryBarrier
public import Collatz.Wall1SobolevAndSpectralGap
public import Collatz.Wall1AmenabilityAndCoboundaryBarriers
public import Collatz.KrasikovTaoDuality
public import Collatz.TaoFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Rational `K_2`-Recurrences, Coupled `2 · 3^{d-1}`-Channel Perron–Frobenius Renewal Tower,
# and Anti-Coincidence `min h_m` Renewal Geometry

Extending `Collatz.Wall1FourierCoboundaryBarrier` and `Collatz.Wall1SobolevAndSpectralGap`, this
module establishes four exact pillars of the Wall-1 renewal tower on `ℤ / 3^m ℤ`, using strictly
standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), purely finite sums, and
default compiler limits:

1. **Part 1 — Exact Rational `K_2`-Recurrences for `h_m = K_2^m(1) = taoDensity (m + 1)` (`[BJ1]`)**:
   - All `7` exact algebraic `K_2`-recurrences across all `m : ℕ`:
     * `h_{m+1}(-1)   = (3 / 2) * h_m(-1) + (1 / 4) * h_{m+1}(-2)`,
     * `h_{m+1}(0)    = (3 / 4) * h_m(0) + (1 / 4) * h_{m+1}(2)`,
     * `h_{m+1}(-1/2) = (1 / 4) * h_{m+1}(0)`,
     * `h_{m+1}(1)    = (1 / 4) * h_{m+1}(6)`,
     * `h_{m+1}(1/2)  = (3 / 2) * h_m(0) + (1 / 4) * h_{m+1}(4)`,
     * `h_{m+1}(2)    = (3 / 2) * h_m(1) + (1 / 4) * h_{m+1}(10)`,
     * `h_{m+1}(-2)   = (3 / 16) * h_m(-8) + (1 / 16) * h_{m+1}(-22)`.
   - Exact closed-form strictly increasing series
     `h_m(-1) / (3 / 2)^m = 1 + (1 / 4) * ∑_{k < m} (2 / 3)^(k + 1) * h_{k + 1}(-2)`
     with exact lower brackets `≥ 22 / 21` (`m ≥ 1`), `≥ 93140 / 87381` (`m ≥ 2`), and
     conditional upper bracket `≤ 1 + M / 2` from any uniform bound `h_{k+1}(-2) ≤ M`.
   - Exact EMA representation
     `h_m(0) = (3 / 4)^m + (1 / 4) * ∑_{k < m} (3 / 4)^(m - 1 - k) * h_{k + 1}(2)`
     with unconditional floor `h_m(0) ≥ (3 / 4)^m` and conditional uniform floor
     `(∀ k, c₂ ≤ h_{k+1}(2)) → ∀ m, min 1 c₂ ≤ h_m(0)`.
   - Unconditional sup bound `taoDensity (m + 1) x ≤ (11 / 7)^m`.
2. **Part 2 — Exact `mod 3^d` Coupled `2 · 3^{d-1}`-Channel Renewal Tower (`[BH1]`)**:
   - Residue-class Haar averages `avgModPow d r F` on `Fin (3 ^ (d + m))`.
   - General `1 / 4`-shift symmetry on stripped `s_k = h_k / w(· mod 3^(k+1))` for every
     admissible weight `w` (including `taoDensity (k + 2)` at every level `k : ℕ`), collapsing
     all `3^(k + 1)` residue classes identically into `2 · 3^k` coupled active channels
     `{r : r % 3 ≠ 1}` (explicitly yielding `E_4 = E_0, E_7 = E_3, E_1 = E_6` at `mod 9`).
   - Exact zero-loss convex-combination + weighted AM-GM coupled matrix renewal inequality
     `X' ≤ P_self · X' + M_d(q, ρ, s_wt) · X` at arbitrary modulus `3^(k + 1)` (`mod 3` `2×2`,
     `mod 9` `6×6`, `mod 27` `18×18`).
3. **Part 3 — General Positive-Matrix Perron–Frobenius Wall-1 Closure & Certified Threshold Elevation (`[BH1]`, `[BJ1]`)**:
   - General finite-dimensional Perron–Frobenius Wall-1 Closure Theorems for arbitrary `N ≥ 1`,
     non-negative `P, M`, positive sub-eigenvector `u > 0` with `M u ≤ θ (u - P u)` (`0 ≤ θ < 1`),
     and sublinear perturbation `C * (max_j v_k j)^β` (`0 ≤ β < 1`) or tail cutoff.
   - Pure-kernel certified rational sub-eigenvectors proving strict monotonic elevation
     `unsplit → mod 3 → mod 9 → mod 27` for BOTH `q = 1`
     (`239 / 770 < 51 / 100 < 65 / 100 < 73 / 100`) and `q = 2`
     (`-40505 / 201586 < 0 < 7 / 100 < 28 / 100 < 43 / 100`).
   - Direct Wall-1 closure theorems (`∃ B > 0, ∀ k ≥ 1, E[h_k^(-q)] ≤ B`) from uniform
     channel-wise `T_{2y+1}` decoupling at `mod 3`, `mod 9`, and `mod 27`.
4. **Part 4 — Anti-Coincidence `min h_m` Renewal Geometry (`[BL1]`)**:
   - Exact renewal minimum identities `min_{1(3)} (R f) = min_{0(3)} (R f) ≥ min M_0(f)`.
   - Exact **1-step anti-coincidence floor doubling** (`mod 3`):
     `min M_0(K_2 f) ≥ (4 / 7) * min (R f) = 2 * (2 / 7) * min (R f)` and
     `min (K_2^2 f) ≥ (8 / 49) * min (R f)` (`2×` over naive `(4 / 49) * min (R f)`).
   - Exact **2-step anti-coincidence floor tripling** (`mod 9`, `h_2 = taoDensity 3`):
     `min h_2 = 1598 / 9709` at `7 (mod 9)` with `h_2(6) / h_2(7) = 8632 / 799 > 10.8`,
     `min M_0(h_2) = 4794 / 9709 = 3 * min h_2`, and
     `min M_0(f) ≥ (4794 / 9709) * min (f / h_2)`.
5. **Part 5 — Master Capstone**: `wall1_perron_frobenius_renewal_tower_master`.
-/

@[expose] public section

/-!
===============================================================================
PART 1: EXACT RATIONAL `K_2`-RECURRENCES FOR `h_m = K_2^m(1) = taoDensity (m + 1)`
===============================================================================
-/

section ExactK2Recurrences

/-- Canonical embedding `ZMod (3^m) → Fin (3^m)` via `ZMod.val`. -/
def zmodToFin3 (m : ℕ) (a : ZMod (3 ^ m)) : Fin (3 ^ m) :=
  ⟨a.val, ZMod.val_lt a⟩

/-- Evaluation of `h_m := K_2^m(1) = taoDensity (m + 1)` at a `ZMod (3^m)` residue `a`. -/
noncomputable def taoDensityAt (m : ℕ) (a : ZMod (3 ^ m)) : ℝ :=
  taoDensity (m + 1) (zmodToFin3 m a)

/-- Exact inverse of `2` in `ZMod (3^m)`, given by `((3^m + 1) / 2 : ℕ)`. -/
def invTwoMod3Pow (m : ℕ) : ZMod (3 ^ m) :=
  (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))

theorem two_mul_invTwoMod3Pow (m : ℕ) : (2 : ZMod (3 ^ m)) * invTwoMod3Pow m = 1 := by
  unfold invTwoMod3Pow
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hnat : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  have hcast : ((2 * ((3 ^ m + 1) / 2) : ℕ) : ZMod (3 ^ m)) = ((3 ^ m + 1 : ℕ) : ZMod (3 ^ m)) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at hcast
  simpa using hcast

theorem taoDensityAt_zero_eq_one (a : ZMod (3 ^ 0)) : taoDensityAt 0 a = 1 :=
  taoDensity_one_eq_one (zmodToFin3 0 a)

theorem taoDensityAt_pos (m : ℕ) (a : ZMod (3 ^ m)) : 0 < taoDensityAt m a :=
  taoDensity_pos (by omega : 1 ≤ m + 1) (zmodToFin3 m a)

/-- Exact 1-step `K_2` functional equation on `Fin (3^(n + 1))` (public version of `taoK2Step_spec`). -/
theorem taoK2Step_eq_next4_add_branch {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    taoK2Step f i =
      (1 / 4 : ℝ) * taoK2Step f (taoNext4 (n + 2) i) +
      (if i.val % 3 = 0 then (3 / 4 : ℝ) * f ⟨r1 (n + 2) i.val, r1_lt (n + 2) i.val⟩ else 0) +
      (if i.val % 3 = 2 then (3 / 2 : ℝ) * f ⟨r3 (n + 2) i.val, r3_lt (n + 2) i.val⟩ else 0) := by
  have h1 := taoK2Step_iter_resolvent f 1 i
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one,
    Function.iterate_zero_apply, Function.iterate_one] at h1
  unfold taoNormBranchLam at h1
  have h34 : (3 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 2) = 3 / 4 := by norm_num
  have h32 : (3 * ((2 : ℝ) - 1) / (2 : ℝ)) = 3 / 2 := by norm_num
  rw [h34, h32] at h1
  linarith only [h1]

private theorem taoNext4_zmodToFin3 (m : ℕ) (a : ZMod (3 ^ (m + 1))) :
    taoNext4 (m + 2) (zmodToFin3 (m + 1) a) = zmodToFin3 (m + 1) (4 * a + 2) := by
  apply Fin.ext
  change (4 * a.val + 2) % 3 ^ (m + 2 - 1) = (4 * a + 2).val
  rw [show m + 2 - 1 = m + 1 by omega]
  have hcast : ((4 * a.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = 4 * a + 2 := by
    push_cast; simp
  rw [← hcast, ZMod.val_natCast]

private theorem zmod_val_mod3_zero {m : ℕ} {a : ZMod (3 ^ (m + 1))} {q : ZMod (3 ^ m)}
    (hq : ((3 * q.val : ℕ) : ZMod (3 ^ (m + 1))) = a) :
    a.val = 3 * q.val := by
  have hlt : 3 * q.val < 3 ^ (m + 1) := by
    rw [pow_succ']; have := ZMod.val_lt q; omega
  rw [← hq, ZMod.val_natCast_of_lt hlt]

private theorem zmod_val_mod3_two {m : ℕ} {a : ZMod (3 ^ (m + 1))} {q : ZMod (3 ^ m)}
    (hq : ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = a) :
    a.val = 3 * q.val + 2 := by
  have hlt : 3 * q.val + 2 < 3 ^ (m + 1) := by
    rw [pow_succ']; have := ZMod.val_lt q; omega
  rw [← hq, ZMod.val_natCast_of_lt hlt]

/-- `K_2` branch equation at any `a : ZMod (3^(m+1))` with `a.val % 3 = 1`. -/
theorem taoDensityAt_step_mod3_one (m : ℕ) {a : ZMod (3 ^ (m + 1))} (ha : a.val % 3 = 1) :
    taoDensityAt (m + 1) a = (1 / 4 : ℝ) * taoDensityAt (m + 1) (4 * a + 2) := by
  unfold taoDensityAt
  rw [← taoK2Step_taoDensity m]
  have hs := taoK2Step_eq_next4_add_branch (n := m) (taoDensity (m + 1)) (zmodToFin3 (m + 1) a)
  rw [taoNext4_zmodToFin3 m a] at hs
  have hval : (zmodToFin3 (m + 1) a).val % 3 = 1 := ha
  simp only [hval, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
    add_zero] at hs
  exact hs

/-- `K_2` branch equation at any `a = 3 * q` (`0 mod 3`) in `ZMod (3^(m+1))`. -/
theorem taoDensityAt_step_mod3_zero (m : ℕ) {a : ZMod (3 ^ (m + 1))} {q : ZMod (3 ^ m)}
    (hq : ((3 * q.val : ℕ) : ZMod (3 ^ (m + 1))) = a) :
    taoDensityAt (m + 1) a =
      (3 / 4 : ℝ) * taoDensityAt m (4 * q) + (1 / 4 : ℝ) * taoDensityAt (m + 1) (4 * a + 2) := by
  unfold taoDensityAt
  rw [← taoK2Step_taoDensity m]
  have hs := taoK2Step_eq_next4_add_branch (n := m) (taoDensity (m + 1)) (zmodToFin3 (m + 1) a)
  rw [taoNext4_zmodToFin3 m a] at hs
  have hav : a.val = 3 * q.val := zmod_val_mod3_zero hq
  have hm0 : (zmodToFin3 (m + 1) a).val % 3 = 0 := by change a.val % 3 = 0; omega
  simp only [hm0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at hs
  have hr1 : (⟨r1 (m + 2) (zmodToFin3 (m + 1) a).val, r1_lt (m + 2) _⟩ : Fin (3 ^ m)) =
      zmodToFin3 m (4 * q) := by
    apply Fin.ext
    change (4 * (a.val / 3)) % 3 ^ (m + 2 - 2) = (4 * q).val
    rw [hav, show 3 * q.val / 3 = q.val by omega, show m + 2 - 2 = m by omega]
    have hcast : ((4 * q.val : ℕ) : ZMod (3 ^ m)) = 4 * q := by push_cast; simp
    rw [← hcast, ZMod.val_natCast]
  rw [hr1] at hs
  linarith only [hs]

/-- `K_2` branch equation at any `a = 3 * q + 2` (`2 mod 3`) in `ZMod (3^(m+1))`. -/
theorem taoDensityAt_step_mod3_two (m : ℕ) {a : ZMod (3 ^ (m + 1))} {q : ZMod (3 ^ m)}
    (hq : ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = a) :
    taoDensityAt (m + 1) a =
      (3 / 2 : ℝ) * taoDensityAt m (2 * q + 1) + (1 / 4 : ℝ) * taoDensityAt (m + 1) (4 * a + 2) := by
  unfold taoDensityAt
  rw [← taoK2Step_taoDensity m]
  have hs := taoK2Step_eq_next4_add_branch (n := m) (taoDensity (m + 1)) (zmodToFin3 (m + 1) a)
  rw [taoNext4_zmodToFin3 m a] at hs
  have hav : a.val = 3 * q.val + 2 := zmod_val_mod3_two hq
  have hm2 : (zmodToFin3 (m + 1) a).val % 3 = 2 := by change a.val % 3 = 2; omega
  simp only [hm2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at hs
  have hr3 : (⟨r3 (m + 2) (zmodToFin3 (m + 1) a).val, r3_lt (m + 2) _⟩ : Fin (3 ^ m)) =
      zmodToFin3 m (2 * q + 1) := by
    apply Fin.ext
    change (2 * (a.val / 3) + 1) % 3 ^ (m + 2 - 2) = (2 * q + 1).val
    rw [hav, show (3 * q.val + 2) / 3 = q.val by omega, show m + 2 - 2 = m by omega]
    have hcast : ((2 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = 2 * q + 1 := by push_cast; simp
    rw [← hcast, ZMod.val_natCast]
  rw [hr3] at hs
  linarith only [hs]

private theorem zmod_neg_one_val (m : ℕ) : ((-1 : ZMod (3 ^ m))).val = 3 ^ m - 1 := by
  have h1 : ((3 ^ m - 1 : ℕ) : ZMod (3 ^ m)) = (-1 : ZMod (3 ^ m)) := by
    have hp : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hadd : ((3 ^ m - 1 + 1 : ℕ) : ZMod (3 ^ m)) = 0 := by
      rw [Nat.sub_add_cancel hp, ZMod.natCast_self]
    push_cast at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  rw [← h1]
  exact ZMod.val_natCast_of_lt (by have := Nat.pow_pos (a := 3) (n := m) (by decide); omega)

/-- **Exact Recurrence 1 (`[BJ1]`)**:
`h_{m+1}(-1) = (3 / 2) * h_m(-1) + (1 / 4) * h_{m+1}(-2)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_neg_one_rec (m : ℕ) :
    taoDensityAt (m + 1) (-1) =
      (3 / 2 : ℝ) * taoDensityAt m (-1) + (1 / 4 : ℝ) * taoDensityAt (m + 1) (-2) := by
  have hq : ((3 * (-1 : ZMod (3 ^ m)).val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = (-1 : ZMod (3 ^ (m + 1))) := by
    rw [zmod_neg_one_val m]
    have hp : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hnat : 3 * (3 ^ m - 1) + 2 + 1 = 3 ^ (m + 1) := by rw [pow_succ']; omega
    have hadd : ((3 * (3 ^ m - 1) + 2 : ℕ) : ZMod (3 ^ (m + 1))) + 1 = 0 := by
      have : ((3 * (3 ^ m - 1) + 2 + 1 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [hnat, ZMod.natCast_self]
      rwa [Nat.cast_add, Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left hadd
  have hs := taoDensityAt_step_mod3_two m hq
  have h1 : (2 : ZMod (3 ^ m)) * (-1) + 1 = -1 := by ring
  have h2 : (4 : ZMod (3 ^ (m + 1))) * (-1) + 2 = -2 := by ring
  rw [h1, h2] at hs
  exact hs

/-- **Exact Recurrence 2 (`[BJ1]`)**:
`h_{m+1}(0) = (3 / 4) * h_m(0) + (1 / 4) * h_{m+1}(2)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_zero_rec (m : ℕ) :
    taoDensityAt (m + 1) 0 =
      (3 / 4 : ℝ) * taoDensityAt m 0 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 2 := by
  have hq : ((3 * (0 : ZMod (3 ^ m)).val : ℕ) : ZMod (3 ^ (m + 1))) = (0 : ZMod (3 ^ (m + 1))) := by
    simp
  have hs := taoDensityAt_step_mod3_zero m hq
  have h1 : (4 : ZMod (3 ^ m)) * 0 = 0 := by ring
  have h2 : (4 : ZMod (3 ^ (m + 1))) * 0 + 2 = 2 := by ring
  rw [h1, h2] at hs
  exact hs

private theorem zmod_neg_invTwo_val (m : ℕ) :
    (-invTwoMod3Pow (m + 1)).val = (3 ^ (m + 1) - 1) / 2 := by
  have hodd : 3 ^ (m + 1) % 2 = 1 := by
    induction m with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h1 : (((3 ^ (m + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (m + 1))) = -invTwoMod3Pow (m + 1) := by
    unfold invTwoMod3Pow
    have hsum : (3 ^ (m + 1) - 1) / 2 + (3 ^ (m + 1) + 1) / 2 = 3 ^ (m + 1) := by
      have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ 3 (by decide); omega
    have hz : (((3 ^ (m + 1) - 1) / 2 + (3 ^ (m + 1) + 1) / 2 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      rw [hsum, ZMod.natCast_self]
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h3 : 3 ≤ 3 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow m 3 (by decide); omega
  rw [← h1]
  exact ZMod.val_natCast_of_lt (by omega)

/-- **Exact Recurrence 3 (`[BJ1]`)**:
`h_{m+1}(-1/2) = (1 / 4) * h_{m+1}(0)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_neg_half_rec (m : ℕ) :
    taoDensityAt (m + 1) (-invTwoMod3Pow (m + 1)) = (1 / 4 : ℝ) * taoDensityAt (m + 1) 0 := by
  have hodd : 3 ^ (m + 1) % 2 = 1 := by
    induction m with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hv := zmod_neg_invTwo_val m
  have hmod3 : (-invTwoMod3Pow (m + 1)).val % 3 = 1 := by
    rw [hv]
    set q := (3 ^ (m + 1) - 1) / 2
    have hge1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ 3 (by decide)
    have hmul : 2 * q + 1 = 3 * 3 ^ m := by
      have : 2 * q + 1 = 3 ^ (m + 1) := by dsimp only [q]; omega
      rw [this, pow_succ']
    omega
  have hs := taoDensityAt_step_mod3_one m hmod3
  have h4 : (4 : ZMod (3 ^ (m + 1))) * (-invTwoMod3Pow (m + 1)) + 2 = 0 := by
    have hmul : (4 : ZMod (3 ^ (m + 1))) * (-invTwoMod3Pow (m + 1)) =
        -(2 * (2 * invTwoMod3Pow (m + 1))) := by ring
    rw [hmul, two_mul_invTwoMod3Pow]; ring
  rw [h4] at hs
  exact hs

/-- **Exact Recurrence 4 (`[BJ1]`)**:
`h_{m+1}(1) = (1 / 4) * h_{m+1}(6)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_one_rec (m : ℕ) :
    taoDensityAt (m + 1) 1 = (1 / 4 : ℝ) * taoDensityAt (m + 1) 6 := by
  have h3 : 1 < 3 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow m 3 (by decide); omega
  have hmod : (1 : ZMod (3 ^ (m + 1))).val % 3 = 1 := by
    have hv : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
      simpa using ZMod.val_natCast_of_lt h3
    rw [hv]
  have hs := taoDensityAt_step_mod3_one m hmod
  have h6 : (4 : ZMod (3 ^ (m + 1))) * 1 + 2 = 6 := by ring
  rw [h6] at hs
  exact hs

/-- **Exact Recurrence 5 (`[BJ1]`)**:
`h_{m+1}(1/2) = (3 / 2) * h_m(0) + (1 / 4) * h_{m+1}(4)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_half_rec (m : ℕ) :
    taoDensityAt (m + 1) (invTwoMod3Pow (m + 1)) =
      (3 / 2 : ℝ) * taoDensityAt m 0 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 4 := by
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hq_val : (-invTwoMod3Pow m).val = (3 ^ m - 1) / 2 := by
    have hsum : (3 ^ m - 1) / 2 + (3 ^ m + 1) / 2 = 3 ^ m := by omega
    have hz : (((3 ^ m - 1) / 2 + (3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) = 0 := by
      rw [hsum, ZMod.natCast_self]
    push_cast at hz
    have heq : (((3 ^ m - 1) / 2 : ℕ) : ZMod (3 ^ m)) = -invTwoMod3Pow m :=
      eq_neg_of_add_eq_zero_left hz
    rw [← heq]
    exact ZMod.val_natCast_of_lt (by omega)
  have hq : ((3 * (-invTwoMod3Pow m).val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = invTwoMod3Pow (m + 1) := by
    rw [hq_val]
    unfold invTwoMod3Pow
    congr 1
    rw [pow_succ']
    omega
  have hs := taoDensityAt_step_mod3_two m hq
  have h2q : (2 : ZMod (3 ^ m)) * (-invTwoMod3Pow m) + 1 = 0 := by
    have : (2 : ZMod (3 ^ m)) * (-invTwoMod3Pow m) = -(2 * invTwoMod3Pow m) := by ring
    rw [this, two_mul_invTwoMod3Pow]; ring
  have h4 : (4 : ZMod (3 ^ (m + 1))) * invTwoMod3Pow (m + 1) + 2 = 4 := by
    have : (4 : ZMod (3 ^ (m + 1))) * invTwoMod3Pow (m + 1) =
        2 * (2 * invTwoMod3Pow (m + 1)) := by ring
    rw [this, two_mul_invTwoMod3Pow]; ring
  rw [h2q, h4] at hs
  exact hs

/-- **Exact Recurrence 6 (`[BJ1]`)**:
`h_{m+1}(2) = (3 / 2) * h_m(1) + (1 / 4) * h_{m+1}(10)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_two_rec (m : ℕ) :
    taoDensityAt (m + 1) 2 =
      (3 / 2 : ℝ) * taoDensityAt m 1 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 10 := by
  have hq : ((3 * (0 : ZMod (3 ^ m)).val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = (2 : ZMod (3 ^ (m + 1))) := by
    simp
  have hs := taoDensityAt_step_mod3_two m hq
  have h1 : (2 : ZMod (3 ^ m)) * 0 + 1 = 1 := by ring
  have h10 : (4 : ZMod (3 ^ (m + 1))) * 2 + 2 = 10 := by ring
  rw [h1, h10] at hs
  exact hs

/-- **Exact Recurrence 7 (`[BJ1]`)**:
`h_{m+1}(-2) = (3 / 16) * h_m(-8) + (1 / 16) * h_{m+1}(-22)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_neg_two_rec (m : ℕ) :
    taoDensityAt (m + 1) (-2) =
      (3 / 16 : ℝ) * taoDensityAt m (-8) + (1 / 16 : ℝ) * taoDensityAt (m + 1) (-22) := by
  have h3 : 3 ≤ 3 ^ (m + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow m 3 (by decide); omega
  have hm2_val : (-2 : ZMod (3 ^ (m + 1))).val = 3 ^ (m + 1) - 2 := by
    have hcast : ((3 ^ (m + 1) - 2 : ℕ) : ZMod (3 ^ (m + 1))) = (-2 : ZMod (3 ^ (m + 1))) := by
      have hadd : ((3 ^ (m + 1) - 2 + 2 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      push_cast at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    rw [← hcast]
    exact ZMod.val_natCast_of_lt (by omega)
  have hmod1 : (-2 : ZMod (3 ^ (m + 1))).val % 3 = 1 := by
    rw [hm2_val]
    have hdiv3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    rcases hdiv3 with ⟨k, hk⟩
    omega
  have hstep1 := taoDensityAt_step_mod3_one m hmod1
  have h4m2 : (4 : ZMod (3 ^ (m + 1))) * (-2) + 2 = (-6 : ZMod (3 ^ (m + 1))) := by ring
  rw [h4m2] at hstep1
  have hq : ((3 * (-2 : ZMod (3 ^ m)).val : ℕ) : ZMod (3 ^ (m + 1))) = (-6 : ZMod (3 ^ (m + 1))) := by
    have hnat : ∃ k : ℕ, (-2 : ZMod (3 ^ m)).val + 2 = k * 3 ^ m := by
      have hz : ((((-2 : ZMod (3 ^ m)).val + 2 : ℕ) : ZMod (3 ^ m))) = 0 := by
        push_cast; simp
      rw [ZMod.natCast_eq_zero_iff] at hz
      rcases hz with ⟨k, hk⟩
      exact ⟨k, by rw [hk, mul_comm]⟩
    rcases hnat with ⟨k, hk⟩
    have hsum : 3 * (-2 : ZMod (3 ^ m)).val + 6 = k * 3 ^ (m + 1) := by
      rw [pow_succ']; linarith only [hk]
    have hz : ((3 * (-2 : ZMod (3 ^ m)).val : ℕ) : ZMod (3 ^ (m + 1))) + 6 = 0 := by
      have h0 : ((3 * (-2 : ZMod (3 ^ m)).val + 6 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [hsum, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rwa [Nat.cast_add, Nat.cast_ofNat] at h0
    exact eq_neg_of_add_eq_zero_left hz
  have hstep2 := taoDensityAt_step_mod3_zero m hq
  have h4m2' : (4 : ZMod (3 ^ m)) * (-2) = (-8 : ZMod (3 ^ m)) := by ring
  have h4m6 : (4 : ZMod (3 ^ (m + 1))) * (-6) + 2 = (-22 : ZMod (3 ^ (m + 1))) := by ring
  rw [h4m2', h4m6] at hstep2
  linarith only [hstep1, hstep2]

/-- **Exact Closed-Form Series for `h_m(-1) / (3 / 2)^m` (`[BJ1]`)**:
for EVERY `m : ℕ`,
`h_m(-1) / (3 / 2)^m = 1 + (1 / 4) * ∑ k ∈ Finset.range m, (2 / 3)^(k + 1) * h_{k + 1}(-2)`. -/
theorem taoDensityAt_neg_one_series (m : ℕ) :
    taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m =
      1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (2 / 3 : ℝ) ^ (k + 1) * taoDensityAt (k + 1) (-2) := by
  induction m with
  | zero =>
    rw [taoDensityAt_zero_eq_one, pow_zero, div_one, Finset.range_zero, Finset.sum_empty]
    norm_num
  | succ m ih =>
    rw [taoDensityAt_neg_one_rec m, Finset.sum_range_succ, pow_succ (3 / 2 : ℝ) m]
    have hpow : (3 / 2 : ℝ) ^ m ≠ 0 := by positivity
    have hinv : ((3 / 2 : ℝ) ^ (m + 1))⁻¹ = (2 / 3 : ℝ) ^ (m + 1) := by
      rw [← inv_pow]; norm_num
    have hsplit :
        ((3 / 2 : ℝ) * taoDensityAt m (-1) + (1 / 4 : ℝ) * taoDensityAt (m + 1) (-2)) /
            ((3 / 2 : ℝ) ^ m * (3 / 2 : ℝ)) =
          taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m +
            (1 / 4 : ℝ) * ((2 / 3 : ℝ) ^ (m + 1) * taoDensityAt (m + 1) (-2)) := by
      rw [add_div]
      have h1 : (3 / 2 : ℝ) * taoDensityAt m (-1) / ((3 / 2 : ℝ) ^ m * (3 / 2 : ℝ)) =
          taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m := by
        field_simp [hpow]
      have h2 : (1 / 4 : ℝ) * taoDensityAt (m + 1) (-2) / ((3 / 2 : ℝ) ^ m * (3 / 2 : ℝ)) =
          (1 / 4 : ℝ) * ((2 / 3 : ℝ) ^ (m + 1) * taoDensityAt (m + 1) (-2)) := by
        rw [← pow_succ (3 / 2 : ℝ) m, div_eq_mul_inv, hinv]; ring
      rw [h1, h2]
    rw [hsplit, ih]
    ring

/-- Strict monotonicity of `m ↦ h_m(-1) / (3 / 2)^m`. -/
theorem taoDensityAt_neg_one_ratio_strictMono (m : ℕ) :
    taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m < taoDensityAt (m + 1) (-1) / (3 / 2 : ℝ) ^ (m + 1) := by
  rw [taoDensityAt_neg_one_series m, taoDensityAt_neg_one_series (m + 1), Finset.sum_range_succ]
  have hterm : 0 < (1 / 4 : ℝ) * ((2 / 3 : ℝ) ^ (m + 1) * taoDensityAt (m + 1) (-2)) :=
    mul_pos (by norm_num) (mul_pos (by positivity) (taoDensityAt_pos (m + 1) (-2)))
  linarith only [hterm]

theorem taoDensityAt_neg_one_ratio_mono {m n : ℕ} (hmn : m ≤ n) :
    taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m ≤ taoDensityAt n (-1) / (3 / 2 : ℝ) ^ n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (taoDensityAt_neg_one_ratio_strictMono _))

theorem taoDensityAt_one_neg_two : taoDensityAt 1 (-2) = 2 / 7 := by
  unfold taoDensityAt zmodToFin3
  have hval : ((-2 : ZMod (3 ^ 1))).val = 1 := by decide
  have hfin : (⟨((-2 : ZMod (3 ^ 1))).val, ZMod.val_lt _⟩ : Fin (3 ^ 1)) = ⟨1, by decide⟩ :=
    Fin.ext hval
  rw [hfin, taoDensity_two_exact]
  dsimp [taoDensity2Num]; norm_num

theorem taoDensityAt_two_neg_two : taoDensityAt 2 (-2) = 1598 / 9709 := by
  unfold taoDensityAt zmodToFin3
  have hval : ((-2 : ZMod (3 ^ 2))).val = 7 := by decide
  have hfin : (⟨((-2 : ZMod (3 ^ 2))).val, ZMod.val_lt _⟩ : Fin (3 ^ 2)) = ⟨7, by decide⟩ :=
    Fin.ext hval
  rw [hfin, taoDensity_three_exact]
  dsimp [taoDensity3Num]; norm_num

/-- **Unconditional `m ≥ 1` Lower Bracket on `h_m(-1) / (3 / 2)^m`**:
`22 / 21 ≤ h_m(-1) / (3 / 2)^m` for ALL `m ≥ 1`! -/
theorem taoDensityAt_neg_one_ratio_ge_22_div_21 {m : ℕ} (hm : 1 ≤ m) :
    (22 / 21 : ℝ) ≤ taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m := by
  have h1 : taoDensityAt 1 (-1) / (3 / 2 : ℝ) ^ 1 = 22 / 21 := by
    rw [taoDensityAt_neg_one_series 1, Finset.range_one, Finset.sum_singleton,
      taoDensityAt_one_neg_two]
    norm_num
  rw [← h1]
  exact taoDensityAt_neg_one_ratio_mono hm

/-- **Sharpened `m ≥ 2` Lower Bracket on `h_m(-1) / (3 / 2)^m`**:
`93140 / 87381 ≤ h_m(-1) / (3 / 2)^m` (`> 1.0659`) for ALL `m ≥ 2`! -/
theorem taoDensityAt_neg_one_ratio_ge_mod9 {m : ℕ} (hm : 2 ≤ m) :
    (93140 / 87381 : ℝ) ≤ taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m := by
  have h2 : taoDensityAt 2 (-1) / (3 / 2 : ℝ) ^ 2 = 93140 / 87381 := by
    rw [taoDensityAt_neg_one_series 2, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, taoDensityAt_one_neg_two, taoDensityAt_two_neg_two]
    norm_num
  rw [← h2]
  exact taoDensityAt_neg_one_ratio_mono hm

/-- Conditional upper bracket on `C_max`: if `h_{k+1}(-2) ≤ M` for all `k`, then
`h_m(-1) / (3 / 2)^m ≤ 1 + M / 2` for ALL `m : ℕ`! -/
theorem taoDensityAt_neg_one_ratio_le_of_bound {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : ℕ, taoDensityAt (k + 1) (-2) ≤ M) (m : ℕ) :
    taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m ≤ 1 + M / 2 := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 / 3 : ℝ) ^ (k + 1) = 2 * (1 - (2 / 3 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [taoDensityAt_neg_one_series m]
  have hsum_le : ∑ k ∈ Finset.range m, (2 / 3 : ℝ) ^ (k + 1) * taoDensityAt (k + 1) (-2) ≤
      M * ∑ k ∈ Finset.range m, (2 / 3 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := hM k
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (k + 1) := by positivity
    nlinarith only [hk, hpow]
  have hgeom_le : ∑ k ∈ Finset.range m, (2 / 3 : ℝ) ^ (k + 1) ≤ 2 := by
    rw [hgeom m]
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
    linarith only [hpow]
  nlinarith only [hsum_le, hgeom_le, hM0]

/-- **Exact EMA Representation for `h_m(0)` (`[BJ1]`)**:
for EVERY `m : ℕ`,
`h_m(0) = (3 / 4)^m + (1 / 4) * ∑ k ∈ Finset.range m, (3 / 4)^(m - 1 - k) * h_{k + 1}(2)`. -/
theorem taoDensityAt_zero_ema (m : ℕ) :
    taoDensityAt m 0 =
      (3 / 4 : ℝ) ^ m +
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) * taoDensityAt (k + 1) 2 := by
  induction m with
  | zero =>
    rw [taoDensityAt_zero_eq_one, pow_zero, Finset.range_zero, Finset.sum_empty]
    norm_num
  | succ m ih =>
    rw [taoDensityAt_zero_rec m, ih, Finset.sum_range_succ]
    have hshift :
        ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m + 1 - 1 - k) * taoDensityAt (k + 1) 2 =
          (3 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) * taoDensityAt (k + 1) 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hexp : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [hexp, pow_succ (3 / 4 : ℝ)]; ring
    rw [hshift, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, pow_succ (3 / 4 : ℝ) m]
    ring

/-- Unconditional geometric floor `(3 / 4)^m ≤ h_m(0)` for EVERY `m : ℕ`. -/
theorem taoDensityAt_zero_ge_pow (m : ℕ) :
    (3 / 4 : ℝ) ^ m ≤ taoDensityAt m 0 := by
  rw [taoDensityAt_zero_ema m]
  have hsum : 0 ≤ ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) * taoDensityAt (k + 1) 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (le_of_lt (taoDensityAt_pos (k + 1) 2))
  linarith only [hsum]

/-- Exact EMA weight partition: `(3 / 4)^m + (1 / 4) * ∑_{k < m} (3 / 4)^(m - 1 - k) = 1`. -/
theorem ema_three_fourths_weights_sum (m : ℕ) :
    (3 / 4 : ℝ) ^ m + (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero]
    have hshift : ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m + 1 - 1 - k) =
        (3 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega, pow_succ]; ring
    rw [hshift, pow_succ]
    linarith only [ih]

/-- **Conditional Uniform Floor for `h_m(0)` (`[BJ1]`)**:
any uniform lower bound `∀ k, c₂ ≤ h_{k+1}(2)` implies `∀ m, min 1 c₂ ≤ h_m(0)`! -/
theorem taoDensityAt_zero_ge_of_two_floor {c₂ : ℝ}
    (hc₂ : ∀ k : ℕ, c₂ ≤ taoDensityAt (k + 1) 2) (m : ℕ) :
    min 1 c₂ ≤ taoDensityAt m 0 := by
  rw [taoDensityAt_zero_ema m]
  have hsum : c₂ * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) ≤
      ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) * taoDensityAt (k + 1) 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := hc₂ k
    have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (m - 1 - k) := by positivity
    nlinarith only [hk, hpow]
  have h1 : min 1 c₂ * (3 / 4 : ℝ) ^ m ≤ 1 * (3 / 4 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have h2 : min 1 c₂ * ((1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k)) ≤
      (1 / 4 : ℝ) * (c₂ * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k)) := by
    have hsnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hle := min_le_right 1 c₂
    nlinarith only [hle, hsnn]
  have hwt := ema_three_fourths_weights_sum m
  have hmin_eq : min 1 c₂ = min 1 c₂ * (3 / 4 : ℝ) ^ m +
      min 1 c₂ * ((1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k)) := by
    calc min 1 c₂ = min 1 c₂ * 1 := (mul_one _).symm
      _ = min 1 c₂ * ((3 / 4 : ℝ) ^ m + (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - 1 - k)) := by rw [hwt]
      _ = _ := by ring
  linarith only [h1, h2, hsum, hmin_eq]

/-- **Unconditional Sup-Norm Step Bound for `K_2`**:
if `∀ x, f x ≤ M` (with `0 ≤ M`), then `∀ i, taoK2Step f i ≤ (11 / 7) * M`! -/
theorem taoK2Step_le_eleven_sevenths_mul {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, f x ≤ M) (i : Fin (3 ^ (n + 1))) :
    taoK2Step f i ≤ (11 / 7 : ℝ) * M := by
  have h0_bound : ∀ q : Fin (3 ^ n),
      taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ ≤ M := by
    obtain ⟨qmax, _, hqmax⟩ := Finset.exists_max_image Finset.univ
      (fun q : Fin (3 ^ n) => taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩)
      Finset.univ_nonempty
    set y0 : Fin (3 ^ n) := ⟨(4 * qmax.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    set qret : Fin (3 ^ n) := ⟨(64 * qmax.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hrec := taoRenewalOp_mod3_eq_zero f qmax
    have hmix_le : taoMix0 f y0 ≤ M := by
      unfold taoMix0
      have h1 := hf y0
      have h2 := hf (shift2Add1Equiv n y0)
      linarith only [h1, h2]
    have hret_le :
        taoRenewalOp f ⟨3 * qret.val + (0 : Fin 3).val, three_mul_add_lt qret 0⟩ ≤
          taoRenewalOp f ⟨3 * qmax.val + (0 : Fin 3).val, three_mul_add_lt qmax 0⟩ :=
      hqmax qret (Finset.mem_univ qret)
    have hmax_le : taoRenewalOp f ⟨3 * qmax.val + (0 : Fin 3).val, three_mul_add_lt qmax 0⟩ ≤ M := by
      linarith only [hrec, hmix_le, hret_le]
    intro q
    exact (hqmax q (Finset.mem_univ q)).trans hmax_le
  have hilt : i.val < 3 * 3 ^ n := by simpa [pow_succ'] using i.isLt
  set q : Fin (3 ^ n) := ⟨i.val / 3, by omega⟩
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hi : i = ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_zero]; omega)
    rw [hi, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (0 : Fin 3).val) = 8 / 7 := by
      unfold h2Weight; have : (3 * q.val + (0 : Fin 3).val) % 3 = 0 := by simp
      simp only [this, ↓reduceIte]
    rw [hw]
    have hle := h0_bound q
    linarith only [hle, hM]
  · have hi : i = ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_one]; omega)
    rw [hi, taoK2Step_eq_h2Weight_mul_renewal, taoRenewalOp_mod3_eq_one]
    have hw : h2Weight (3 * q.val + (1 : Fin 3).val) = 2 / 7 := by
      unfold h2Weight; have : (3 * q.val + (1 : Fin 3).val) % 3 = 1 := by simp
      simp only [this, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [hw]
    have hle := h0_bound ⟨(4 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    linarith only [hle, hM]
  · have hi : i = ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_two]; omega)
    rw [hi, taoK2Step_eq_h2Weight_mul_renewal, taoRenewalOp_mod3_eq_two]
    have hw : h2Weight (3 * q.val + (2 : Fin 3).val) = 11 / 7 := by
      unfold h2Weight; have : (3 * q.val + (2 : Fin 3).val) % 3 = 2 := by simp
      simp only [this, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hw]
    have hf1 := hf (shift2Add1Equiv n q)
    have hle := h0_bound ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    linarith only [hf1, hle, hM]

/-- **Unconditional All-`m` Sup Bound**: `taoDensity (m + 1) x ≤ (11 / 7)^m` for ALL `m, x`. -/
theorem taoDensity_le_eleven_sevenths_pow (m : ℕ) (x : Fin (3 ^ m)) :
    taoDensity (m + 1) x ≤ (11 / 7 : ℝ) ^ m := by
  induction m with
  | zero =>
    rw [taoDensity_one_eq_one, pow_zero]
  | succ m ih =>
    rw [← taoK2Step_taoDensity m, pow_succ']
    exact taoK2Step_le_eleven_sevenths_mul (by positivity) ih x

end ExactK2Recurrences

/-!
===============================================================================
PART 2: EXACT `mod 3^d` COUPLED `2 · 3^{d-1}`-CHANNEL RENEWAL TOWER (`[BH1]`)
===============================================================================
-/

section ModThreePowRenewalTower

theorem threePow_mul_add_lt {d m : ℕ} (t : Fin (3 ^ m)) (r : Fin (3 ^ d)) :
    3 ^ d * t.val + r.val < 3 ^ (d + m) := by
  rw [pow_add]
  have ht := t.isLt
  have hr := r.isLt
  have h1 : 3 ^ d * (t.val + 1) ≤ 3 ^ d * 3 ^ m := Nat.mul_le_mul_left (3 ^ d) ht
  rw [Nat.mul_add, mul_one] at h1
  omega

/-- Conditional Haar average on the residue class `{i ≡ r (mod 3^d)} ⊆ Fin (3^(d + m))`. -/
noncomputable def avgModPow (d : ℕ) {m : ℕ} (r : Fin (3 ^ d)) (F : Fin (3 ^ (d + m)) → ℝ) : ℝ :=
  taoHaarAvg (fun t : Fin (3 ^ m) => F ⟨3 ^ d * t.val + r.val, threePow_mul_add_lt t r⟩)

/-- Exact `mod 3^d` partition of Haar expectation:
`E[F] = (1 / 3^d) * ∑ r : Fin (3^d), avgModPow d r F`. -/
theorem taoHaarAvg_eq_avgModPow_sum (d : ℕ) {m : ℕ} (F : Fin (3 ^ (d + m)) → ℝ) :
    taoHaarAvg F = (1 / ((3 ^ d : ℕ) : ℝ)) * ∑ r : Fin (3 ^ d), avgModPow d r F := by
  have hpow : 3 ^ d * 3 ^ m = 3 ^ (d + m) := (pow_add 3 d m).symm
  have hd_pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
  let eMod : Fin (3 ^ d) × Fin (3 ^ m) ≃ Fin (3 ^ (d + m)) :=
    { toFun := fun p => ⟨3 ^ d * p.2.val + p.1.val, threePow_mul_add_lt p.2 p.1⟩
      invFun := fun i =>
        (⟨i.val % 3 ^ d, Nat.mod_lt _ hd_pos⟩,
         ⟨i.val / 3 ^ d, by
           have hi : i.val < 3 ^ d * 3 ^ m := by rw [hpow]; exact i.isLt
           exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hi)⟩)
      left_inv := fun ⟨r, t⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 ^ d * t.val + r.val) % 3 ^ d = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        · change (3 ^ d * t.val + r.val) / 3 ^ d = t.val
          rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      right_inv := fun i => by
        apply Fin.ext
        change 3 ^ d * (i.val / 3 ^ d) + i.val % 3 ^ d = i.val
        exact Nat.div_add_mod i.val (3 ^ d) }
  unfold avgModPow taoHaarAvg
  rw [← Equiv.sum_comp eMod, Fintype.sum_prod_type, ← Finset.mul_sum]
  have hpowR : ((3 ^ (d + m) : ℕ) : ℝ) = ((3 ^ d : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hpow.symm
  rw [hpowR]
  have hsum : ∑ x : Fin (3 ^ d), ∑ y : Fin (3 ^ m), F (eMod (x, y)) =
      ∑ r : Fin (3 ^ d), ∑ t : Fin (3 ^ m), F ⟨3 ^ d * t.val + r.val, threePow_mul_add_lt t r⟩ := rfl
  rw [hsum]; ring

/-- Modular arithmetic helper: `(3^d * a + r) % 3^(d + m) = 3^d * (a % 3^m) + r` when `r < 3^d`. -/
private theorem threePow_mul_add_mod {d m a r : ℕ} (hr : r < 3 ^ d) :
    (3 ^ d * a + r) % 3 ^ (d + m) = 3 ^ d * (a % 3 ^ m) + r := by
  have hm_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hdm : a = 3 ^ m * (a / 3 ^ m) + a % 3 ^ m := (Nat.div_add_mod a (3 ^ m)).symm
  have hlt : 3 ^ d * (a % 3 ^ m) + r < 3 ^ (d + m) := by
    rw [pow_add]
    have h1 : 3 ^ d * (a % 3 ^ m + 1) ≤ 3 ^ d * 3 ^ m :=
      Nat.mul_le_mul_left (3 ^ d) (Nat.mod_lt a hm_pos)
    rw [Nat.mul_add, mul_one] at h1
    omega
  calc (3 ^ d * a + r) % 3 ^ (d + m)
      = (3 ^ (d + m) * (a / 3 ^ m) + (3 ^ d * (a % 3 ^ m) + r)) % 3 ^ (d + m) := by
        congr 1; rw [pow_add]; (conv_lhs => rw [hdm]); ring
    _ = (3 ^ d * (a % 3 ^ m) + r) % 3 ^ (d + m) := Nat.mul_add_mod _ _ _
    _ = 3 ^ d * (a % 3 ^ m) + r := Nat.mod_eq_of_lt hlt

/-- Exact affine map action on a residue class `r mod 3^d` inside `Fin (3^(d + m))`:
for any `a` coprime to `3`, `x ↦ (a * x + b) % 3^(d + m)` maps `x ≡ r (mod 3^d)` bijectively onto
`x' ≡ (a * r + b) % 3^d (mod 3^d)`! -/
theorem avgModPow_affine_comp {d m a b : ℕ} (ha : Nat.Coprime a 3)
    (r : Fin (3 ^ d)) (F : Fin (3 ^ (d + m)) → ℝ) :
    avgModPow d r (fun x : Fin (3 ^ (d + m)) =>
        F ⟨(a * x.val + b) % 3 ^ (d + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
      avgModPow d ⟨(a * r.val + b) % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ F := by
  unfold avgModPow taoHaarAvg
  congr 1
  set c : ℕ := (a * r.val + b) / 3 ^ d
  set r' : ℕ := (a * r.val + b) % 3 ^ d
  have hsplit : a * r.val + b = 3 ^ d * c + r' := (Nat.div_add_mod (a * r.val + b) (3 ^ d)).symm
  have hr'_lt : r' < 3 ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide))
  let e : Fin (3 ^ m) ≃ Fin (3 ^ m) := affineFin3Equiv m a c ha
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  congr 1
  apply Fin.ext
  change (a * (3 ^ d * t.val + r.val) + b) % 3 ^ (d + m) =
    3 ^ d * ((a * t.val + c) % 3 ^ m) + r'
  have hrew : a * (3 ^ d * t.val + r.val) + b = 3 ^ d * (a * t.val + c) + r' := by
    calc a * (3 ^ d * t.val + r.val) + b
        = 3 ^ d * (a * t.val) + (a * r.val + b) := by ring
      _ = 3 ^ d * (a * t.val) + (3 ^ d * c + r') := by rw [hsplit]
      _ = 3 ^ d * (a * t.val + c) + r' := by ring
  rw [hrew, threePow_mul_add_mod hr'_lt]

/-! ### Active `2 · 3^k` Channel Bijection & Admissible Weights at Modulus `3^(k + 1)` -/

/-- Canonical `ci`-th active residue (`r % 3 ≠ 1`) in `Fin (3^(k + 1))` for `ci : Fin (2 * 3^k)`:
maps `0, 1, 2, 3, 4, 5, ...` to `0, 2, 3, 5, 6, 8, ...`! -/
def activeRes (k : ℕ) (ci : Fin (2 * 3 ^ k)) : Fin (3 ^ (k + 1)) :=
  ⟨3 * (ci.val / 2) + 2 * (ci.val % 2), by
    rw [pow_succ']; have := ci.isLt; omega⟩

theorem activeRes_mod3_ne_one (k : ℕ) (ci : Fin (2 * 3 ^ k)) :
    (activeRes k ci).val % 3 ≠ 1 := by
  dsimp only [activeRes]; omega

theorem activeRes_mod3_eq_zero_iff (k : ℕ) (ci : Fin (2 * 3 ^ k)) :
    (activeRes k ci).val % 3 = 0 ↔ ci.val % 2 = 0 := by
  dsimp only [activeRes]; omega

/-- Active channel index of any residue `r : Fin (3^(k + 1))` with `r % 3 ≠ 1`. -/
def activeIdx (k : ℕ) (r : Fin (3 ^ (k + 1))) : Fin (2 * 3 ^ k) :=
  ⟨2 * (r.val / 3) + (if r.val % 3 = 2 then 1 else 0), by
    have hr : r.val < 3 * 3 ^ k := by rw [← pow_succ']; exact r.isLt
    split_ifs <;> omega⟩

/-- Collapsed active channel index `chOf k r : Fin (2 * 3^k)` for ANY residue `r : Fin (3^(k + 1))`:
maps `r ≡ 1 (mod 3)` to `(4 r + 2) mod 3^(k + 1)` (which is `0 mod 3`), and leaves `r % 3 ≠ 1` fixed. -/
def chOf (k : ℕ) (r : Fin (3 ^ (k + 1))) : Fin (2 * 3 ^ k) :=
  if r.val % 3 = 1 then
    activeIdx k ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else
    activeIdx k r

theorem activeIdx_activeRes (k : ℕ) (ci : Fin (2 * 3 ^ k)) :
    activeIdx k (activeRes k ci) = ci := by
  apply Fin.ext
  dsimp only [activeIdx, activeRes]
  have hdiv : (3 * (ci.val / 2) + 2 * (ci.val % 2)) / 3 = ci.val / 2 := by omega
  have hmod : (3 * (ci.val / 2) + 2 * (ci.val % 2)) % 3 = 2 * (ci.val % 2) := by omega
  simp only [hdiv, hmod]
  split_ifs <;> omega

theorem activeRes_activeIdx (k : ℕ) {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 ≠ 1) :
    activeRes k (activeIdx k r) = r := by
  apply Fin.ext
  dsimp only [activeRes, activeIdx]
  split_ifs <;> omega

theorem chOf_activeRes (k : ℕ) (ci : Fin (2 * 3 ^ k)) :
    chOf k (activeRes k ci) = ci := by
  unfold chOf
  have hne := activeRes_mod3_ne_one k ci
  simp only [hne, ↓reduceIte, activeIdx_activeRes]

theorem activeRes_chOf_ne_one (k : ℕ) {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 ≠ 1) :
    activeRes k (chOf k r) = r := by
  unfold chOf
  simp only [hr, ↓reduceIte, activeRes_activeIdx k hr]

theorem activeRes_chOf_eq_one (k : ℕ) {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 = 1) :
    activeRes k (chOf k r) = ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  unfold chOf
  simp only [hr, ↓reduceIte]
  apply activeRes_activeIdx
  change ((4 * r.val + 2) % 3 ^ (k + 1)) % 3 ≠ 1
  have hdiv : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdiv]
  omega

/-- An admissible positive weight `w : Fin (3^(k + 1)) → ℝ` for the `mod 3^(k + 1)` renewal tower:
strictly positive everywhere, satisfies the exact `1 / 4`-shift law on `r ≡ 1 (mod 3)`, and has
sub-unit self-feedback ratios `w(64r + 42) < 64 w(r)` (`r ≡ 0 mod 3`) and
`w(16r + 10) < 16 w(r)` (`r ≡ 2 mod 3`). -/
structure AdmissibleWeight (k : ℕ) (w : Fin (3 ^ (k + 1)) → ℝ) : Prop where
  pos : ∀ r, 0 < w r
  shift_one : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 1 →
    w r = (1 / 4 : ℝ) * w ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  ret0_lt : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 0 →
    w ⟨(64 * r.val + 42) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ < 64 * w r
  ret2_lt : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 2 →
    w ⟨(16 * r.val + 10) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ < 16 * w r

/-- Exact raw `K_2` equation on `1 mod 3`:
`K_2 f x = (1 / 4) * K_2 f ((4 x + 2) % 3^(n + 1))`. -/
theorem taoK2Step_mod3_eq_one_raw {n : ℕ} (f : Fin (3 ^ n) → ℝ) {x : Fin (3 ^ (n + 1))}
    (hx : x.val % 3 = 1) :
    taoK2Step f x =
      (1 / 4 : ℝ) * taoK2Step f ⟨(4 * x.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  have hs := taoK2Step_eq_next4_add_branch f x
  have hn : taoNext4 (n + 2) x =
      ⟨(4 * x.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    apply Fin.ext
    change (4 * x.val + 2) % 3 ^ (n + 2 - 1) = (4 * x.val + 2) % 3 ^ (n + 1)
    rw [show n + 2 - 1 = n + 1 by omega]
  rw [hn] at hs
  simp only [hx, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
    add_zero] at hs
  exact hs

/-- Exact raw `K_2` equation on `0 mod 3`:
`K_2 f x = (9 / 8) * M_0(f)((4 * (x / 3)) % 3^n) + (1 / 64) * K_2 f ((64 x + 42) % 3^(n + 1))`. -/
theorem taoK2Step_mod3_eq_zero_raw {n : ℕ} (f : Fin (3 ^ n) → ℝ) {x : Fin (3 ^ (n + 1))}
    (hx : x.val % 3 = 0) :
    taoK2Step f x =
      (9 / 8 : ℝ) * taoMix0 f ⟨(4 * (x.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
      (1 / 64 : ℝ) * taoK2Step f ⟨(64 * x.val + 42) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  have hxlt : x.val < 3 * 3 ^ n := by simpa [pow_succ'] using x.isLt
  set q : Fin (3 ^ n) := ⟨x.val / 3, by omega⟩
  have hxq : x = ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ :=
    Fin.ext (by dsimp only [q]; simp only [Fin.val_zero]; omega)
  have hren := taoRenewalOp_mod3_eq_zero f q
  have h64 : (3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) = (64 * x.val + 42) % 3 ^ (n + 1) := by
    have hq_eq : 3 * q.val = x.val := by dsimp only [q]; omega
    have hrew : 64 * x.val + 42 = 3 ^ 1 * (64 * q.val + 14) + 0 := by rw [pow_one]; linarith only [hq_eq]
    rw [hrew, show 3 ^ (n + 1) = 3 ^ (1 + n) by rw [add_comm], threePow_mul_add_mod (by decide : 0 < 3 ^ 1)]
    simp only [Fin.val_zero, pow_one, add_zero]
  have hidx64 :
      (⟨3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(64 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :
        Fin (3 ^ (n + 1))) =
      ⟨(64 * x.val + 42) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    Fin.ext h64
  have hK2_x : taoK2Step f x = (8 / 7 : ℝ) * taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ := by
    rw [hxq, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (0 : Fin 3).val) = 8 / 7 := by
      unfold h2Weight; have : (3 * q.val + (0 : Fin 3).val) % 3 = 0 := by simp
      simp only [this, ↓reduceIte]
    rw [hw]
  have hK2_ret : taoK2Step f ⟨(64 * x.val + 42) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      (8 / 7 : ℝ) * taoRenewalOp f ⟨3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(64 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
    rw [← hidx64, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) = 8 / 7 := by
      unfold h2Weight; have : (3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) % 3 = 0 := by simp
      simp only [this, ↓reduceIte]
    rw [hw]
  rw [hK2_x, hK2_ret, hren]
  ring

/-- Exact raw `K_2` equation on `2 mod 3`:
`K_2 f x = (3 / 2) * f ((2 * (x / 3) + 1) % 3^n) + (1 / 16) * K_2 f ((16 x + 10) % 3^(n + 1))`. -/
theorem taoK2Step_mod3_eq_two_raw {n : ℕ} (f : Fin (3 ^ n) → ℝ) {x : Fin (3 ^ (n + 1))}
    (hx : x.val % 3 = 2) :
    taoK2Step f x =
      (3 / 2 : ℝ) * f ⟨(2 * (x.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
      (1 / 16 : ℝ) * taoK2Step f ⟨(16 * x.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  have hxlt : x.val < 3 * 3 ^ n := by simpa [pow_succ'] using x.isLt
  set q : Fin (3 ^ n) := ⟨x.val / 3, by omega⟩
  have hxq : x = ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ :=
    Fin.ext (by dsimp only [q]; simp only [Fin.val_two]; omega)
  have hren := taoRenewalOp_mod3_eq_two f q
  have h16 : (3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) = (16 * x.val + 10) % 3 ^ (n + 1) := by
    have hq_eq : 3 * q.val + 2 = x.val := by dsimp only [q]; omega
    have hrew : 16 * x.val + 10 = 3 ^ 1 * (16 * q.val + 14) + 0 := by rw [pow_one]; linarith only [hq_eq]
    rw [hrew, show 3 ^ (n + 1) = 3 ^ (1 + n) by rw [add_comm], threePow_mul_add_mod (by decide : 0 < 3 ^ 1)]
    simp only [Fin.val_zero, pow_one, add_zero]
  have hidx16 :
      (⟨3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :
        Fin (3 ^ (n + 1))) =
      ⟨(16 * x.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    Fin.ext h16
  have hK2_x : taoK2Step f x = (11 / 7 : ℝ) * taoRenewalOp f ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ := by
    rw [hxq, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (2 : Fin 3).val) = 11 / 7 := by
      unfold h2Weight; have : (3 * q.val + (2 : Fin 3).val) % 3 = 2 := by simp
      simp only [this, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hw]
  have hK2_ret : taoK2Step f ⟨(16 * x.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      (8 / 7 : ℝ) * taoRenewalOp f ⟨3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
    rw [← hidx16, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) = 8 / 7 := by
      unfold h2Weight; have : (3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val) % 3 = 0 := by simp
      simp only [this, ↓reduceIte]
    rw [hw]
  have hsh : shift2Add1Equiv n q = ⟨(2 * (x.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    Fin.ext rfl
  rw [hK2_x, hK2_ret, hren, hsh]
  ring

/-- **Every Exact Level Density `taoDensity (k + 2)` Is an Admissible Weight (`∀ k : ℕ`)!** -/
theorem admissibleWeight_taoDensity (k : ℕ) : AdmissibleWeight k (taoDensity (k + 2)) := by
  refine ⟨fun r => taoDensity_pos (by omega : 1 ≤ k + 2) r, ?_, ?_, ?_⟩
  · intro r hr
    rw [← taoK2Step_taoDensity k]
    exact taoK2Step_mod3_eq_one_raw (n := k) (taoDensity (k + 1)) hr
  · intro r hr
    rw [← taoK2Step_taoDensity k]
    have hraw := taoK2Step_mod3_eq_zero_raw (n := k) (taoDensity (k + 1)) hr
    have hmix_pos : 0 < taoMix0 (taoDensity (k + 1))
        ⟨(4 * (r.val / 3)) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
      taoMix0_pos (taoDensity_pos (by omega : 1 ≤ k + 1)) _
    linarith only [hraw, hmix_pos]
  · intro r hr
    rw [← taoK2Step_taoDensity k]
    have hraw := taoK2Step_mod3_eq_two_raw (n := k) (taoDensity (k + 1)) hr
    have hf_pos : 0 < taoDensity (k + 1)
        ⟨(2 * (r.val / 3) + 1) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
      taoDensity_pos (by omega : 1 ≤ k + 1) _
    linarith only [hraw, hf_pos]

/-- Stripped `mod 3^(k + 1)` renewal density `s(i) := f(i) / w(i mod 3^(k + 1))`. -/
noncomputable def strippedModPow {k m : ℕ} (w : Fin (3 ^ (k + 1)) → ℝ)
    (f : Fin (3 ^ (k + 1 + m)) → ℝ) (i : Fin (3 ^ (k + 1 + m))) : ℝ :=
  f i / w ⟨i.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem strippedModPow_pos {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} {f : Fin (3 ^ (k + 1 + m)) → ℝ}
    (hw : ∀ r, 0 < w r) (hf : ∀ i, 0 < f i) (i : Fin (3 ^ (k + 1 + m))) :
    0 < strippedModPow w f i :=
  div_pos (hf i) (hw _)

theorem eq_weight_mul_strippedModPow {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ}
    (hw : ∀ r, 0 < w r) (f : Fin (3 ^ (k + 1 + m)) → ℝ) (i : Fin (3 ^ (k + 1 + m))) :
    f i = w ⟨i.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * strippedModPow w f i := by
  unfold strippedModPow
  exact (mul_div_cancel₀ _ (ne_of_gt (hw _))).symm

/-- **Exact `1 / 4`-Shift Pointwise Identity on `strippedModPow` (`r ≡ 1 mod 3`)**:
for any admissible weight `w` and any `f : Fin (3^(k + m)) → ℝ`, on `x ≡ 1 (mod 3)`:
`s(x) = s((4 x + 2) % 3^(k + 1 + m))` where `s := strippedModPow w (taoK2Step f)`! -/
theorem strippedModPow_taoK2Step_mod3_one {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ}
    (hw : AdmissibleWeight k w) (f : Fin (3 ^ (k + m)) → ℝ)
    {x : Fin (3 ^ (k + 1 + m))} (hx : x.val % 3 = 1) :
    let f' : Fin (3 ^ (k + 1 + m)) → ℝ := fun i =>
      taoK2Step f ⟨i.val, by rw [show k + m + 1 = k + 1 + m by omega]; exact i.isLt⟩
    strippedModPow w f' x =
      strippedModPow w f' ⟨(4 * x.val + 2) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  intro f'
  have hpow : k + 1 + m = k + m + 1 := by omega
  have hdiv : 3 ^ (k + 1) ∣ 3 ^ (k + 1 + m) := pow_dvd_pow 3 (by omega)
  have hdiv3 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
  have hrx1 : (x.val % 3 ^ (k + 1)) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ hdiv3]; exact hx
  have hmod_next : ((4 * x.val + 2) % 3 ^ (k + 1 + m)) % 3 ^ (k + 1) =
      (4 * (x.val % 3 ^ (k + 1)) + 2) % 3 ^ (k + 1) := by
    rw [Nat.mod_mod_of_dvd _ hdiv]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hf'_eq : f' x =
      (1 / 4 : ℝ) * f' ⟨(4 * x.val + 2) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    dsimp only [f']
    have hraw := taoK2Step_mod3_eq_one_raw f
      (x := ⟨x.val, by rw [← hpow]; exact x.isLt⟩) hx
    rw [hraw]
    congr 2; apply Fin.ext; simp only [hpow]
  have hw_eq := hw.shift_one ⟨x.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ hrx1
  have hw_idx :
      (⟨((4 * x.val + 2) % 3 ^ (k + 1 + m)) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
        Fin (3 ^ (k + 1))) =
      ⟨(4 * (x.val % 3 ^ (k + 1)) + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    Fin.ext hmod_next
  unfold strippedModPow
  rw [hf'_eq, hw_eq, hw_idx]
  have hne : w ⟨(4 * (x.val % 3 ^ (k + 1)) + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≠ 0 :=
    ne_of_gt (hw.pos _)
  field_simp [hne]

/-- **General `mod 3^(k + 1)` Channel-Collapse Theorem (`[BH1]`)**:
for EVERY admissible weight `w`, EVERY `f : Fin (3^(k + m)) → ℝ`, EVERY observable `Φ : ℝ → ℝ`,
and EVERY residue `r : Fin (3^(k + 1))` with `r % 3 = 1`:
`avgModPow (k + 1) r (Φ ∘ s) = avgModPow (k + 1) ((4 r + 2) % 3^(k + 1)) (Φ ∘ s)`,
collapsing all `3^(k + 1)` residue classes identically into `2 · 3^k` active channels! -/
theorem avgModPow_one_collapse {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ}
    (hw : AdmissibleWeight k w) (f : Fin (3 ^ (k + m)) → ℝ) (Φ : ℝ → ℝ)
    {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 = 1) :
    let f' : Fin (3 ^ (k + 1 + m)) → ℝ := fun i =>
      taoK2Step f ⟨i.val, by rw [show k + m + 1 = k + 1 + m by omega]; exact i.isLt⟩
    let s := strippedModPow w f'
    avgModPow (k + 1) r (fun i => Φ (s i)) =
      avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (fun i => Φ (s i)) := by
  intro f' s
  have hpt : ∀ x : Fin (3 ^ (k + 1 + m)), x.val % 3 ^ (k + 1) = r.val →
      Φ (s x) = Φ (s ⟨(4 * x.val + 2) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
    intro x hxr
    have hx1 : x.val % 3 = 1 := by
      have hdiv3 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
      rw [← Nat.mod_mod_of_dvd x.val hdiv3, hxr]; exact hr
    congr 1
    exact strippedModPow_taoK2Step_mod3_one hw f hx1
  have hrew : avgModPow (k + 1) r (fun i => Φ (s i)) =
      avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + m)) =>
        Φ (s ⟨(4 * x.val + 2) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) := by
    unfold avgModPow taoHaarAvg
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    apply hpt
    change (3 ^ (k + 1) * t.val + r.val) % 3 ^ (k + 1) = r.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [hrew]
  exact avgModPow_affine_comp (by decide : Nat.Coprime 4 3) r (fun i => Φ (s i))

private theorem taoDensity_eq_cast {a b : ℕ} (hab : a = b) (i : Fin (3 ^ (a - 1))) :
    taoDensity a i = taoDensity b ⟨i.val, by rw [← hab]; exact i.isLt⟩ := by
  subst hab; rfl

/-- **Explicit `mod 9` Channel-Collapse Symmetry (`[BH1]`)**:
on `s := strippedModPow (taoDensity 3) (taoDensity (3 + m))`,
`E_4[Φ ∘ s] = E_0[Φ ∘ s]`, `E_7[Φ ∘ s] = E_3[Φ ∘ s]`, and `E_1[Φ ∘ s] = E_6[Φ ∘ s]` identically! -/
theorem mod9_channel_collapse_symmetries (m : ℕ) (Φ : ℝ → ℝ) :
    let h : Fin (3 ^ (2 + m)) → ℝ := fun i =>
      taoDensity (3 + m) ⟨i.val, by rw [show 3 + m - 1 = 2 + m by omega]; exact i.isLt⟩
    let s := strippedModPow (taoDensity 3) h
    avgModPow 2 ⟨4, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨0, by decide⟩ (fun i => Φ (s i)) ∧
    avgModPow 2 ⟨7, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨3, by decide⟩ (fun i => Φ (s i)) ∧
    avgModPow 2 ⟨1, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨6, by decide⟩ (fun i => Φ (s i)) := by
  intro h s
  let f0 : Fin (3 ^ (1 + m)) → ℝ := fun i =>
    taoDensity (1 + m + 1) ⟨i.val, by rw [show 1 + m + 1 - 1 = 1 + m by omega]; exact i.isLt⟩
  have hf_eq : h = fun i : Fin (3 ^ (1 + 1 + m)) =>
      taoK2Step f0 ⟨i.val, by rw [show 1 + m + 1 = 1 + 1 + m by omega]; exact i.isLt⟩ := by
    funext i
    dsimp only [h]
    have hK2 := congrFun (taoK2Step_taoDensity (1 + m))
      ⟨i.val, by have hi := i.isLt; rw [show 1 + m + 1 - 1 + 1 = 1 + 1 + m by omega]; exact hi⟩
    have hf0_eq : f0 = taoDensity (1 + m + 1) := by funext j; rfl
    rw [hf0_eq, hK2]
    exact taoDensity_eq_cast (by omega : 3 + m = 1 + m + 2)
      ⟨i.val, by have hi := i.isLt; rw [show 3 + m - 1 = 1 + 1 + m by omega]; exact hi⟩
  have hw := admissibleWeight_taoDensity 1
  have hc4 := avgModPow_one_collapse hw f0 Φ (r := ⟨4, by decide⟩) (by decide)
  have hc7 := avgModPow_one_collapse hw f0 Φ (r := ⟨7, by decide⟩) (by decide)
  have hc1 := avgModPow_one_collapse hw f0 Φ (r := ⟨1, by decide⟩) (by decide)
  dsimp only [s]
  rw [hf_eq]
  exact ⟨hc4, hc7, hc1⟩

/-- Exact channel-collapsed value `avgModPow (k + 1) r (Φ ∘ s) = avgModPow (k + 1) (activeRes k (chOf k r)) (Φ ∘ s)`
whenever `s` satisfies the `1 mod 3` channel collapse. -/
theorem avgModPow_eq_activeRes_chOf {k m : ℕ} {g : Fin (3 ^ (k + 1 + m)) → ℝ}
    (hcoll : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 1 →
      avgModPow (k + 1) r g =
        avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ g)
    (r : Fin (3 ^ (k + 1))) :
    avgModPow (k + 1) r g = avgModPow (k + 1) (activeRes k (chOf k r)) g := by
  by_cases h1 : r.val % 3 = 1
  · rw [activeRes_chOf_eq_one k h1]
    exact hcoll r h1
  · rw [activeRes_chOf_ne_one k h1]

/-! ### Exact Coupled `2 · 3^k`-Channel Renewal Matrices & Master Step Bound -/

/-- Exact `0 mod 3` return residue `(64 r + 42) % 3^(k + 1)` (always `0 mod 3`). -/
def retRes0 (k : ℕ) (r : Fin (3 ^ (k + 1))) : Fin (3 ^ (k + 1)) :=
  ⟨(64 * r.val + 42) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Exact `2 mod 3` return residue `(16 r + 10) % 3^(k + 1)` (always `0 mod 3`). -/
def retRes2 (k : ℕ) (r : Fin (3 ^ (k + 1))) : Fin (3 ^ (k + 1)) :=
  ⟨(16 * r.val + 10) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem retRes0_mod3_eq_zero (k : ℕ) (r : Fin (3 ^ (k + 1))) (hr : r.val % 3 = 0) :
    (retRes0 k r).val % 3 = 0 := by
  dsimp only [retRes0]
  have hdiv : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdiv]; omega

theorem retRes2_mod3_eq_zero (k : ℕ) (r : Fin (3 ^ (k + 1))) (hr : r.val % 3 = 2) :
    (retRes2 k r).val % 3 = 0 := by
  dsimp only [retRes2]
  have hdiv : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdiv]; omega

/-- Three `mod 3^(k + 1)` source residues feeding a `0 mod 3` channel `r` under `4 * (x / 3)`. -/
def srcRes0 (k : ℕ) (r : Fin (3 ^ (k + 1))) (t : Fin 3) : Fin (3 ^ (k + 1)) :=
  ⟨(4 * (r.val / 3) + 4 * 3 ^ k * t.val) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Three `mod 3^(k + 1)` source residues feeding a `2 mod 3` channel `r` under `2 * (x / 3) + 1`. -/
def srcRes2 (k : ℕ) (r : Fin (3 ^ (k + 1))) (t : Fin 3) : Fin (3 ^ (k + 1)) :=
  ⟨(2 * (r.val / 3) + 1 + 2 * 3 ^ k * t.val) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Exact `3`-way lifting average for `4 * (x / 3)` on `{x ≡ r (mod 3^(k+1))}` (`r % 3 = 0`). -/
theorem avgModPow_div3_mul4 {k m : ℕ} {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 = 0)
    (G : Fin (3 ^ (k + 1 + m)) → ℝ) :
    avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
        G ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
      (1 / 3 : ℝ) * ∑ t : Fin 3, avgModPow (k + 1) (srcRes0 k r t) G := by
  unfold avgModPow taoHaarAvg
  let eSplit : Fin 3 × Fin (3 ^ m) ≃ Fin (3 ^ (m + 1)) :=
    { toFun := fun p => ⟨3 * p.2.val + p.1.val, three_mul_add_lt p.2 p.1⟩
      invFun := fun u =>
        (⟨u.val % 3, Nat.mod_lt _ (by decide)⟩,
         ⟨u.val / 3, by
           have hu : u.val < 3 * 3 ^ m := by simpa [pow_succ'] using u.isLt
           omega⟩)
      left_inv := fun ⟨t, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> have := t.isLt <;> omega
      right_inv := fun u => by apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (pow_succ' 3 m)
  rw [hpowR, ← Finset.mul_sum]
  have hfac : (1 / (3 * ((3 ^ m : ℕ) : ℝ))) *
      ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
        G ⟨(4 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3)) % 3 ^ (k + 1 + m),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      (1 / 3 : ℝ) * ((1 / ((3 ^ m : ℕ) : ℝ)) *
        ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
          G ⟨(4 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3)) % 3 ^ (k + 1 + m),
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by ring
  change (1 / (3 * ((3 ^ m : ℕ) : ℝ))) *
      ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
        G ⟨(4 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3)) % 3 ^ (k + 1 + m),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ = _
  rw [hfac]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  set b : ℕ := 4 * (r.val / 3) + 4 * 3 ^ k * t.val
  set c : ℕ := b / 3 ^ (k + 1)
  have hsplit : b = 3 ^ (k + 1) * c + (srcRes0 k r t).val :=
    (Nat.div_add_mod b (3 ^ (k + 1))).symm
  let e4 : Fin (3 ^ m) ≃ Fin (3 ^ m) := affineFin3Equiv m 4 c (by decide)
  conv_rhs => rw [← Equiv.sum_comp e4]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1; apply Fin.ext
  change (4 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3)) % 3 ^ (k + 1 + m) =
    3 ^ (k + 1) * ((4 * q.val + c) % 3 ^ m) + (srcRes0 k r t).val
  have hdiv : (3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3 =
      3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3 := by
    have h1 : 3 ^ (k + 1) * (3 * q.val + t.val) + r.val =
        3 * (3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3) := by
      have hr3 : 3 * (r.val / 3) = r.val := by omega
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      nlinarith only [hr3, hpow3]
    omega
  have hrew : 4 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) =
      3 ^ (k + 1) * (4 * q.val + c) + (srcRes0 k r t).val := by
    rw [hdiv]
    have hb : 4 * (3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3) =
        3 ^ (k + 1) * (4 * q.val) + b := by dsimp only [b]; ring
    rw [hb, hsplit]; ring
  rw [hrew, threePow_mul_add_mod (srcRes0 k r t).isLt]

/-- Exact `3`-way lifting average for `2 * (x / 3) + 1` on `{x ≡ r (mod 3^(k+1))}` (`r % 3 = 2`). -/
theorem avgModPow_div3_mul2_add1 {k m : ℕ} {r : Fin (3 ^ (k + 1))} (hr : r.val % 3 = 2)
    (G : Fin (3 ^ (k + 1 + m)) → ℝ) :
    avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
        G ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
      (1 / 3 : ℝ) * ∑ t : Fin 3, avgModPow (k + 1) (srcRes2 k r t) G := by
  unfold avgModPow taoHaarAvg
  let eSplit : Fin 3 × Fin (3 ^ m) ≃ Fin (3 ^ (m + 1)) :=
    { toFun := fun p => ⟨3 * p.2.val + p.1.val, three_mul_add_lt p.2 p.1⟩
      invFun := fun u =>
        (⟨u.val % 3, Nat.mod_lt _ (by decide)⟩,
         ⟨u.val / 3, by
           have hu : u.val < 3 * 3 ^ m := by simpa [pow_succ'] using u.isLt
           omega⟩)
      left_inv := fun ⟨t, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> have := t.isLt <;> omega
      right_inv := fun u => by apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (pow_succ' 3 m)
  rw [hpowR, ← Finset.mul_sum]
  have hfac : (1 / (3 * ((3 ^ m : ℕ) : ℝ))) *
      ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
        G ⟨(2 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) + 1) % 3 ^ (k + 1 + m),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      (1 / 3 : ℝ) * ((1 / ((3 ^ m : ℕ) : ℝ)) *
        ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
          G ⟨(2 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) + 1) % 3 ^ (k + 1 + m),
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by ring
  change (1 / (3 * ((3 ^ m : ℕ) : ℝ))) *
      ∑ t : Fin 3, ∑ q : Fin (3 ^ m),
        G ⟨(2 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) + 1) % 3 ^ (k + 1 + m),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ = _
  rw [hfac]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  set b : ℕ := 2 * (r.val / 3) + 1 + 2 * 3 ^ k * t.val
  set c : ℕ := b / 3 ^ (k + 1)
  have hsplit : b = 3 ^ (k + 1) * c + (srcRes2 k r t).val :=
    (Nat.div_add_mod b (3 ^ (k + 1))).symm
  let e2 : Fin (3 ^ m) ≃ Fin (3 ^ m) := affineFin3Equiv m 2 c (by decide)
  conv_rhs => rw [← Equiv.sum_comp e2]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1; apply Fin.ext
  change (2 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) + 1) % 3 ^ (k + 1 + m) =
    3 ^ (k + 1) * ((2 * q.val + c) % 3 ^ m) + (srcRes2 k r t).val
  have hdiv : (3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3 =
      3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3 := by
    have h1 : 3 ^ (k + 1) * (3 * q.val + t.val) + r.val =
        3 * (3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3) + 2 := by
      have hr3 : 3 * (r.val / 3) + 2 = r.val := by omega
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      nlinarith only [hr3, hpow3]
    omega
  have hrew : 2 * ((3 ^ (k + 1) * (3 * q.val + t.val) + r.val) / 3) + 1 =
      3 ^ (k + 1) * (2 * q.val + c) + (srcRes2 k r t).val := by
    rw [hdiv]
    have hb : 2 * (3 ^ (k + 1) * q.val + 3 ^ k * t.val + r.val / 3) + 1 =
        3 ^ (k + 1) * (2 * q.val) + b := by dsimp only [b]; ring
    rw [hb, hsplit]; ring
  rw [hrew, threePow_mul_add_mod (srcRes2 k r t).isLt]

/-- Per-residue `T_{2y+1}` shift cross-correlation on `s` at modulus `3^(k + 1)`:
`I_r(s, q) := E_{y ≡ r (mod 3^(k+1))}[s(y)^(-q/2) * s(2y + 1)^(-q/2)]`. -/
noncomputable def crossModPow (k : ℕ) {m : ℕ} (r : Fin (3 ^ (k + 1)))
    (s : Fin (3 ^ (k + 1 + m)) → ℝ) (q : ℝ) : ℝ :=
  avgModPow (k + 1) r (fun y => halfNegPow s q y * halfNegPow s q (shift2Add1Equiv _ y))

/-- Per-residue normalized raw `T_{2y+1}` correlation on `s` at modulus `3^(k + 1)`:
`ρ_raw^{(3^(k+1))}(r; s, q) := I_r(s, q) / √(E_r[s^(-q)] * E_{2r+1}[s^(-q)])`. -/
noncomputable def rhoRawModPow (k : ℕ) {m : ℕ} (r : Fin (3 ^ (k + 1)))
    (s : Fin (3 ^ (k + 1 + m)) → ℝ) (q : ℝ) : ℝ :=
  crossModPow k r s q /
    Real.sqrt (avgModPow (k + 1) r (fun y => (s y) ^ (-q)) *
      avgModPow (k + 1) ⟨(2 * r.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (fun y => (s y) ^ (-q)))

/-- Universal Cauchy–Schwarz bound `ρ_raw^{(3^(k+1))}(r; s, q) ≤ 1` for EVERY `s > 0`! -/
theorem rhoRawModPow_le_one {k m : ℕ} {s : Fin (3 ^ (k + 1 + m)) → ℝ}
    (hs : ∀ y, 0 < s y) (r : Fin (3 ^ (k + 1))) (q : ℝ) :
    rhoRawModPow k r s q ≤ 1 := by
  set r2 : Fin (3 ^ (k + 1)) :=
    ⟨(2 * r.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  set E1 : ℝ := avgModPow (k + 1) r (fun y => (s y) ^ (-q))
  set E2 : ℝ := avgModPow (k + 1) r2 (fun y => (s y) ^ (-q))
  have hE1_pos : 0 < E1 := by
    dsimp only [E1]; unfold avgModPow taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun t _ => Real.rpow_pos_of_pos (hs _) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  have hE2_pos : 0 < E2 := by
    dsimp only [E2]; unfold avgModPow taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun t _ => Real.rpow_pos_of_pos (hs _) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  have hsqrt_pos : 0 < Real.sqrt (E1 * E2) := Real.sqrt_pos.mpr (mul_pos hE1_pos hE2_pos)
  unfold rhoRawModPow
  change crossModPow k r s q / Real.sqrt (E1 * E2) ≤ 1
  rw [div_le_one hsqrt_pos]
  -- Weighted AM-GM: for `λ = √(E2 / E1) > 0`, `a * b ≤ (λ/2) a^2 + (1/(2λ)) b^2`, summing to `√(E1 E2)`!
  set lam : ℝ := Real.sqrt (E2 / E1)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hE2_pos hE1_pos)
  have hE2_eq : avgModPow (k + 1) r (fun y => (s (shift2Add1Equiv _ y)) ^ (-q)) = E2 :=
    avgModPow_affine_comp (by decide : Nat.Coprime 2 3) r (fun y => (s y) ^ (-q))
  have hpt : ∀ t : Fin (3 ^ m),
      let y : Fin (3 ^ (k + 1 + m)) := ⟨3 ^ (k + 1) * t.val + r.val, threePow_mul_add_lt t r⟩
      halfNegPow s q y * halfNegPow s q (shift2Add1Equiv _ y) ≤
        (lam / 2) * (s y) ^ (-q) + (1 / (2 * lam)) * (s (shift2Add1Equiv _ y)) ^ (-q) := by
    intro t y
    set a := halfNegPow s q y
    set b := halfNegPow s q (shift2Add1Equiv _ y)
    have hsq : 0 ≤ (lam * a - b) ^ 2 := sq_nonneg _
    have ha2 : a ^ 2 = (s y) ^ (-q) := halfNegPow_sq hs q y
    have hb2 : b ^ 2 = (s (shift2Add1Equiv _ y)) ^ (-q) := halfNegPow_sq hs q _
    have h2 : 2 * lam * (a * b) ≤ lam ^ 2 * (s y) ^ (-q) + (s (shift2Add1Equiv _ y)) ^ (-q) := by
      nlinarith only [hsq, ha2, hb2]
    have h2lam : 0 < 2 * lam := by positivity
    have hdiv : a * b ≤ (lam ^ 2 * (s y) ^ (-q) + (s (shift2Add1Equiv _ y)) ^ (-q)) / (2 * lam) :=
      (le_div_iff₀' h2lam).mpr h2
    have hrew : (lam ^ 2 * (s y) ^ (-q) + (s (shift2Add1Equiv _ y)) ^ (-q)) / (2 * lam) =
        (lam / 2) * (s y) ^ (-q) + (1 / (2 * lam)) * (s (shift2Add1Equiv _ y)) ^ (-q) := by
      field_simp [ne_of_gt hlam_pos]
    linarith only [hdiv, hrew]
  have havg : crossModPow k r s q ≤ (lam / 2) * E1 + (1 / (2 * lam)) * E2 := by
    rw [← hE2_eq]
    unfold crossModPow avgModPow taoHaarAvg
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ m : ℕ) : ℝ))
    dsimp only [E1]; unfold avgModPow taoHaarAvg
    linarith only [hmul]
  have hid : (lam / 2) * E1 + (1 / (2 * lam)) * E2 = Real.sqrt (E1 * E2) := by
    have hlam2 : lam ^ 2 = E2 / E1 := Real.sq_sqrt (le_of_lt (div_pos hE2_pos hE1_pos))
    have hmul_eq : lam * E1 = Real.sqrt (E1 * E2) := by
      dsimp only [lam]
      rw [Real.sqrt_div (le_of_lt hE2_pos), Real.sqrt_mul (le_of_lt hE1_pos)]
      have hsq1 : Real.sqrt E1 * Real.sqrt E1 = E1 := Real.mul_self_sqrt (le_of_lt hE1_pos)
      have hne1 : Real.sqrt E1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hE1_pos)
      calc Real.sqrt E2 / Real.sqrt E1 * E1
          = Real.sqrt E2 / Real.sqrt E1 * (Real.sqrt E1 * Real.sqrt E1) := by rw [hsq1]
        _ = Real.sqrt E1 * Real.sqrt E2 := by field_simp [hne1]
    have hdiv_eq : E2 / lam = Real.sqrt (E1 * E2) := by
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      rw [div_eq_iff hne]
      have : Real.sqrt (E1 * E2) * lam = (lam * E1) * lam := by rw [hmul_eq]
      rw [this]
      calc E2 = (E2 / E1) * E1 := by field_simp [ne_of_gt hE1_pos]
        _ = lam ^ 2 * E1 := by rw [hlam2]
        _ = lam * E1 * lam := by ring
    calc (lam / 2) * E1 + (1 / (2 * lam)) * E2
        = (lam * E1) / 2 + (E2 / lam) / 2 := by field_simp [ne_of_gt hlam_pos]
      _ = Real.sqrt (E1 * E2) / 2 + Real.sqrt (E1 * E2) / 2 := by rw [hmul_eq, hdiv_eq]
      _ = Real.sqrt (E1 * E2) := by ring
  linarith only [havg, hid]

/-- Exact sparse self-feedback matrix `P_self : Fin (2 * 3^k) → Fin (2 * 3^k) → ℝ` at modulus
`3^(k + 1)`: one positive entry per row (`eps_r = w(ret0) / (64 w(r))` for `r ≡ 0 mod 3`,
`eps_r = w(ret2) / (16 w(r))` for `r ≡ 2 mod 3`). -/
noncomputable def pfSelfMat (k : ℕ) (w : Fin (3 ^ (k + 1)) → ℝ)
    (ci cj : Fin (2 * 3 ^ k)) : ℝ :=
  let r := activeRes k ci
  if r.val % 3 = 0 then
    if cj = chOf k (retRes0 k r) then w (retRes0 k r) / (64 * w r) else 0
  else
    if cj = chOf k (retRes2 k r) then w (retRes2 k r) / (16 * w r) else 0

theorem pfSelfMat_nonneg {k : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} (hw : ∀ r, 0 < w r)
    (ci cj : Fin (2 * 3 ^ k)) : 0 ≤ pfSelfMat k w ci cj := by
  unfold pfSelfMat; dsimp only
  split_ifs
  · exact div_nonneg (le_of_lt (hw _)) (mul_nonneg (by norm_num) (le_of_lt (hw _)))
  · exact le_rfl
  · exact div_nonneg (le_of_lt (hw _)) (mul_nonneg (by norm_num) (le_of_lt (hw _)))
  · exact le_rfl

/-- Single-residue linearized `M_0` weight contribution to channel `cj` at residue `ry`, using
positive linearization square-root weights `s_wt : Fin (2 * 3^k) → ℝ` (`u_c = (s_wt c)^2`). -/
noncomputable def pfMix0Coef (k : ℕ) (w : Fin (3 ^ (k + 1)) → ℝ) (q ρ : ℝ)
    (s_wt : Fin (2 * 3 ^ k) → ℝ) (ry : Fin (3 ^ (k + 1))) (cj : Fin (2 * 3 ^ k)) : ℝ :=
  let ry2 : Fin (3 ^ (k + 1)) := ⟨(2 * ry.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let a := (2 / 3 : ℝ) * w ry
  let b := (1 / 3 : ℝ) * w ry2
  let S := a + b
  let p := a / S
  let c1 := chOf k ry
  let c2 := chOf k ry2
  let wDom := S ^ (-q) * |2 * p - 1|
  let wCr := S ^ (-q) * (2 * min p (1 - p) * ρ)
  let domC := if (1 / 2 : ℝ) ≤ p then c1 else c2
  (if cj = domC then wDom else 0) +
    (if cj = c1 then wCr * (s_wt c2 / (2 * s_wt c1)) else 0) +
    (if cj = c2 then wCr * (s_wt c1 / (2 * s_wt c2)) else 0)

theorem pfMix0Coef_nonneg {k : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} {q ρ : ℝ}
    {s_wt : Fin (2 * 3 ^ k) → ℝ}
    (hw : ∀ r, 0 < w r) (hρ : 0 ≤ ρ) (hs : ∀ c, 0 < s_wt c)
    (ry : Fin (3 ^ (k + 1))) (cj : Fin (2 * 3 ^ k)) :
    0 ≤ pfMix0Coef k w q ρ s_wt ry cj := by
  unfold pfMix0Coef
  dsimp only
  set ry2 : Fin (3 ^ (k + 1)) := ⟨(2 * ry.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have ha : 0 < (2 / 3 : ℝ) * w ry := mul_pos (by norm_num) (hw ry)
  have hb : 0 < (1 / 3 : ℝ) * w ry2 := mul_pos (by norm_num) (hw ry2)
  have hS : 0 < (2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2 := add_pos ha hb
  have hp0 : 0 ≤ ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) :=
    div_nonneg (le_of_lt ha) (le_of_lt hS)
  have hp1 : ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ≤ 1 :=
    (div_le_one hS).mpr (by linarith only [hb])
  have hmin : 0 ≤ min (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2))
      (1 - ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) :=
    le_min hp0 (by linarith only [hp1])
  have hS_pow : 0 ≤ ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) :=
    Real.rpow_nonneg (le_of_lt hS) (-q)
  have hwDom : 0 ≤ ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) *
      |2 * (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) - 1| :=
    mul_nonneg hS_pow (abs_nonneg _)
  have hwCr : 0 ≤ ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) *
      (2 * min (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2))
        (1 - ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) * ρ) :=
    mul_nonneg hS_pow (mul_nonneg (mul_nonneg (by norm_num) hmin) hρ)
  have hs1 : 0 ≤ s_wt (chOf k ry2) / (2 * s_wt (chOf k ry)) :=
    div_nonneg (le_of_lt (hs _)) (mul_nonneg (by norm_num) (le_of_lt (hs _)))
  have hs2 : 0 ≤ s_wt (chOf k ry) / (2 * s_wt (chOf k ry2)) :=
    div_nonneg (le_of_lt (hs _)) (mul_nonneg (by norm_num) (le_of_lt (hs _)))
  have h1 : 0 ≤ if cj = (if (1 / 2 : ℝ) ≤ ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)
      then chOf k ry else chOf k ry2) then
      ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) *
        |2 * (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) - 1| else 0 := by
    split_ifs <;> linarith only [hwDom]
  have h2 : 0 ≤ if cj = chOf k ry then
      ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) *
        (2 * min (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2))
          (1 - ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) * ρ) *
        (s_wt (chOf k ry2) / (2 * s_wt (chOf k ry))) else 0 := by
    split_ifs
    · exact mul_nonneg hwCr hs1
    · exact le_rfl
  have h3 : 0 ≤ if cj = chOf k ry2 then
      ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2) ^ (-q) *
        (2 * min (((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2))
          (1 - ((2 / 3 : ℝ) * w ry) / ((2 / 3 : ℝ) * w ry + (1 / 3 : ℝ) * w ry2)) * ρ) *
        (s_wt (chOf k ry) / (2 * s_wt (chOf k ry2))) else 0 := by
    split_ifs
    · exact mul_nonneg hwCr hs2
    · exact le_rfl
  linarith only [h1, h2, h3]

/-- Exact coupled `2 · 3^k × 2 · 3^k` non-negative transfer matrix `M_{3^(k+1)}(q, ρ, s_wt)` at
modulus `3^(k + 1)` (`mod 3`: `2×2`, `mod 9`: `6×6`, `mod 27`: `18×18`)! -/
noncomputable def pfTransMat (k : ℕ) (w : Fin (3 ^ (k + 1)) → ℝ) (q ρ : ℝ)
    (s_wt : Fin (2 * 3 ^ k) → ℝ) (ci cj : Fin (2 * 3 ^ k)) : ℝ :=
  let r := activeRes k ci
  if r.val % 3 = 0 then
    let eps := w (retRes0 k r) / (64 * w r)
    let scale := (9 / 8 : ℝ) / (w r - w (retRes0 k r) / 64)
    (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) * ∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj
  else
    let eps := w (retRes2 k r) / (16 * w r)
    let scale := (3 / 2 : ℝ) / (w r - w (retRes2 k r) / 16)
    (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
      ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) else 0

theorem pfTransMat_nonneg {k : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} {q ρ : ℝ}
    {s_wt : Fin (2 * 3 ^ k) → ℝ}
    (hw : AdmissibleWeight k w) (hρ : 0 ≤ ρ) (hs : ∀ c, 0 < s_wt c)
    (ci cj : Fin (2 * 3 ^ k)) :
    0 ≤ pfTransMat k w q ρ s_wt ci cj := by
  unfold pfTransMat
  dsimp only
  set r := activeRes k ci
  split_ifs with hr0
  · have hret : w (retRes0 k r) < 64 * w r := hw.ret0_lt r hr0
    have hwr := hw.pos r
    have heps : 0 ≤ 1 - w (retRes0 k r) / (64 * w r) := by
      have : w (retRes0 k r) / (64 * w r) < 1 := (div_lt_one (by positivity)).mpr hret
      linarith only [this]
    have hsc : 0 < (9 / 8 : ℝ) / (w r - w (retRes0 k r) / 64) :=
      div_pos (by norm_num) (by linarith only [hret])
    have hsum : 0 ≤ ∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj :=
      Finset.sum_nonneg fun t _ => pfMix0Coef_nonneg hw.pos hρ hs _ cj
    exact mul_nonneg (mul_nonneg (mul_nonneg heps (Real.rpow_nonneg (le_of_lt hsc) _)) (by norm_num)) hsum
  · have hr2 : r.val % 3 = 2 := by
      have hne := activeRes_mod3_ne_one k ci; dsimp only [r] at hr0 ⊢; omega
    have hret : w (retRes2 k r) < 16 * w r := hw.ret2_lt r hr2
    have hwr := hw.pos r
    have heps : 0 ≤ 1 - w (retRes2 k r) / (16 * w r) := by
      have : w (retRes2 k r) / (16 * w r) < 1 := (div_lt_one (by positivity)).mpr hret
      linarith only [this]
    have hsc : 0 < (3 / 2 : ℝ) / (w r - w (retRes2 k r) / 16) :=
      div_pos (by norm_num) (by linarith only [hret])
    have hsum : 0 ≤ ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) else 0 :=
      Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact Real.rpow_nonneg (le_of_lt (hw.pos _)) _
        · exact le_rfl
    exact mul_nonneg (mul_nonneg (mul_nonneg heps (Real.rpow_nonneg (le_of_lt hsc) _)) (by norm_num)) hsum

/-- Per-residue `M_0(f)^(-q)` upper bound in terms of `pfMix0Coef` and active channel vector `X`. -/
theorem avgModPow_mix0_le_pfMix0Coef {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} {q ρ : ℝ}
    {s_wt : Fin (2 * 3 ^ k) → ℝ} {f : Fin (3 ^ (k + 1 + m)) → ℝ}
    (hw : ∀ r, 0 < w r) (hq : 0 < q) (hρ : 0 ≤ ρ) (hs_wt : ∀ c, 0 < s_wt c)
    (hf : ∀ y, 0 < f y)
    (hcoll : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 1 →
      avgModPow (k + 1) r (fun y => (strippedModPow w f y) ^ (-q)) =
        avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          (fun y => (strippedModPow w f y) ^ (-q)))
    (ry : Fin (3 ^ (k + 1)))
    (hrho : rhoRawModPow k ry (strippedModPow w f) q ≤ ρ) :
    let s := strippedModPow w f
    let X : Fin (2 * 3 ^ k) → ℝ := fun c => avgModPow (k + 1) (activeRes k c) (fun y => (s y) ^ (-q))
    avgModPow (k + 1) ry (fun y => (taoMix0 f y) ^ (-q)) ≤
      ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w q ρ s_wt ry cj * X cj := by
  intro s X
  have hs_pos : ∀ y, 0 < s y := strippedModPow_pos hw hf
  set ry2 : Fin (3 ^ (k + 1)) := ⟨(2 * ry.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  set a := (2 / 3 : ℝ) * w ry
  set b := (1 / 3 : ℝ) * w ry2
  set S := a + b
  set p := a / S
  set c1 := chOf k ry
  set c2 := chOf k ry2
  have ha_pos : 0 < a := mul_pos (by norm_num) (hw ry)
  have hb_pos : 0 < b := mul_pos (by norm_num) (hw ry2)
  have hS_pos : 0 < S := add_pos ha_pos hb_pos
  have hp_pos : 0 < p := div_pos ha_pos hS_pos
  have hp_lt1 : p < 1 := (div_lt_one hS_pos).mpr (by dsimp only [S]; linarith only [hb_pos])
  have h1mp_eq : 1 - p = b / S := by
    dsimp only [p, S]; field_simp [ne_of_gt hS_pos]; ring
  have hE1 : avgModPow (k + 1) ry (fun y => (s y) ^ (-q)) = X c1 :=
    avgModPow_eq_activeRes_chOf hcoll ry
  have hE2 : avgModPow (k + 1) ry2 (fun y => (s y) ^ (-q)) = X c2 :=
    avgModPow_eq_activeRes_chOf hcoll ry2
  have hE2_shift : avgModPow (k + 1) ry (fun y => (s (shift2Add1Equiv _ y)) ^ (-q)) = X c2 := by
    rw [← hE2]
    exact avgModPow_affine_comp (by decide : Nat.Coprime 2 3) ry (fun y => (s y) ^ (-q))
  have hX1_nn : 0 ≤ X c1 := by
    dsimp only [X]; unfold avgModPow taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_of_lt (hs_pos _)) _)
  have hX2_nn : 0 ≤ X c2 := by
    dsimp only [X]; unfold avgModPow taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_of_lt (hs_pos _)) _)
  -- Step 1: Pointwise AM-GM Hellinger inequality on `y ≡ ry (mod 3^(k + 1))`
  have hmix_eq : ∀ t : Fin (3 ^ m),
      let y : Fin (3 ^ (k + 1 + m)) := ⟨3 ^ (k + 1) * t.val + ry.val, threePow_mul_add_lt t ry⟩
      taoMix0 f y = S * (p * s y + (1 - p) * s (shift2Add1Equiv _ y)) := by
    intro t y
    have hy_mod : (⟨y.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = ry := by
      apply Fin.ext
      change (3 ^ (k + 1) * t.val + ry.val) % 3 ^ (k + 1) = ry.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ry.isLt]
    have hy2_mod : (⟨(shift2Add1Equiv _ y).val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
        Fin (3 ^ (k + 1))) = ry2 := by
      apply Fin.ext
      change ((2 * (3 ^ (k + 1) * t.val + ry.val) + 1) % 3 ^ (k + 1 + m)) % 3 ^ (k + 1) =
        (2 * ry.val + 1) % 3 ^ (k + 1)
      have hdiv : 3 ^ (k + 1) ∣ 3 ^ (k + 1 + m) := pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdiv]
      have hrew : 2 * (3 ^ (k + 1) * t.val + ry.val) + 1 = 3 ^ (k + 1) * (2 * t.val) + (2 * ry.val + 1) := by ring
      rw [hrew, Nat.mul_add_mod]
    unfold taoMix0
    rw [eq_weight_mul_strippedModPow hw f y, eq_weight_mul_strippedModPow hw f (shift2Add1Equiv _ y),
      hy_mod, hy2_mod]
    change (2 / 3 : ℝ) * (w ry * s y) + (1 / 3 : ℝ) * (w ry2 * s (shift2Add1Equiv _ y)) = _
    rw [h1mp_eq]
    dsimp only [p, a, b]
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hSne]
  -- Step 2: Average the pointwise Hellinger bound over `t : Fin (3^m)`!
  have hcr_le : crossModPow k ry s q ≤ ρ * Real.sqrt (X c1 * X c2) := by
    have hX1_pos : 0 < X c1 := by
      dsimp only [X]; unfold avgModPow taoHaarAvg
      apply mul_pos (by positivity)
      exact Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (hs_pos _) (-q))
        ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
    have hX2_pos : 0 < X c2 := by
      dsimp only [X]; unfold avgModPow taoHaarAvg
      apply mul_pos (by positivity)
      exact Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (hs_pos _) (-q))
        ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
    have hsq_pos : 0 < Real.sqrt (X c1 * X c2) := Real.sqrt_pos.mpr (mul_pos hX1_pos hX2_pos)
    unfold rhoRawModPow at hrho
    change crossModPow k ry s q / Real.sqrt (avgModPow (k + 1) ry (fun y => (s y) ^ (-q)) *
      avgModPow (k + 1) ry2 (fun y => (s y) ^ (-q))) ≤ ρ at hrho
    rw [hE1, hE2] at hrho
    exact (div_le_iff₀ hsq_pos).mp hrho
  have hamgm_X : Real.sqrt (X c1 * X c2) ≤
      (s_wt c2 / (2 * s_wt c1)) * X c1 + (s_wt c1 / (2 * s_wt c2)) * X c2 := by
    have hs1 := hs_wt c1
    have hs2 := hs_wt c2
    have hsq : 0 ≤ (s_wt c2 * Real.sqrt (X c1) - s_wt c1 * Real.sqrt (X c2)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (X c1) ^ 2 = X c1 := Real.sq_sqrt hX1_nn
    have h2 : Real.sqrt (X c2) ^ 2 = X c2 := Real.sq_sqrt hX2_nn
    have hmul : Real.sqrt (X c1 * X c2) = Real.sqrt (X c1) * Real.sqrt (X c2) := Real.sqrt_mul hX1_nn _
    have hexp : (s_wt c2 * Real.sqrt (X c1) - s_wt c1 * Real.sqrt (X c2)) ^ 2 =
        s_wt c2 ^ 2 * Real.sqrt (X c1) ^ 2 + s_wt c1 ^ 2 * Real.sqrt (X c2) ^ 2 -
          2 * s_wt c1 * s_wt c2 * (Real.sqrt (X c1) * Real.sqrt (X c2)) := by ring
    rw [h1, h2, ← hmul] at hexp
    have h2s : 2 * s_wt c1 * s_wt c2 * Real.sqrt (X c1 * X c2) ≤
        s_wt c2 ^ 2 * X c1 + s_wt c1 ^ 2 * X c2 := by
      linarith only [hsq, hexp]
    have hden : 0 < 2 * s_wt c1 * s_wt c2 := by positivity
    have hdiv : Real.sqrt (X c1 * X c2) ≤ (s_wt c2 ^ 2 * X c1 + s_wt c1 ^ 2 * X c2) / (2 * s_wt c1 * s_wt c2) :=
      (le_div_iff₀' hden).mpr h2s
    have hrew : (s_wt c2 ^ 2 * X c1 + s_wt c1 ^ 2 * X c2) / (2 * s_wt c1 * s_wt c2) =
        (s_wt c2 / (2 * s_wt c1)) * X c1 + (s_wt c1 / (2 * s_wt c2)) * X c2 := by
      field_simp [ne_of_gt hs1, ne_of_gt hs2]
    linarith only [hdiv, hrew]
  -- Evaluate the RHS sum explicitly!
  have hrhs_eq : ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w q ρ s_wt ry cj * X cj =
      S ^ (-q) * |2 * p - 1| * X (if (1 / 2 : ℝ) ≤ p then c1 else c2) +
      S ^ (-q) * (2 * min p (1 - p) * ρ) *
        ((s_wt c2 / (2 * s_wt c1)) * X c1 + (s_wt c1 / (2 * s_wt c2)) * X c2) := by
    unfold pfMix0Coef
    dsimp only
    have hpt_sum : ∀ cj : Fin (2 * 3 ^ k),
        ((if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-q) * |2 * p - 1| else 0) +
          (if cj = c1 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) else 0) +
          (if cj = c2 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) else 0)) * X cj =
        (if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-q) * |2 * p - 1| * X cj else 0) +
        (if cj = c1 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) * X cj else 0) +
        (if cj = c2 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) * X cj else 0) := by
      intro cj; split_ifs <;> ring
    change ∑ cj : Fin (2 * 3 ^ k),
        ((if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-q) * |2 * p - 1| else 0) +
          (if cj = c1 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) else 0) +
          (if cj = c2 then S ^ (-q) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) else 0)) * X cj = _
    simp_rw [hpt_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hrhs_eq]
  -- Split `1/2 ≤ p` vs `p < 1/2`!
  by_cases hp_half : (1 / 2 : ℝ) ≤ p
  · have habs : |2 * p - 1| = 2 * p - 1 := abs_of_nonneg (by linarith only [hp_half])
    have hmin : min p (1 - p) = 1 - p := min_eq_right (by linarith only [hp_half])
    simp only [hp_half, ↓reduceIte, habs, hmin]
    have hpt : ∀ t : Fin (3 ^ m),
        let y : Fin (3 ^ (k + 1 + m)) := ⟨3 ^ (k + 1) * t.val + ry.val, threePow_mul_add_lt t ry⟩
        (taoMix0 f y) ^ (-q) ≤
          S ^ (-q) * (2 * p - 1) * (s y) ^ (-q) +
          S ^ (-q) * (2 * (1 - p)) * (halfNegPow s q y * halfNegPow s q (shift2Add1Equiv _ y)) := by
      intro t y
      rw [hmix_eq t]
      have hin_pos : 0 < p * s y + (1 - p) * s (shift2Add1Equiv _ y) := by
        have := hs_pos y; have := hs_pos (shift2Add1Equiv _ y)
        nlinarith only [hp_pos, hp_lt1, this, hs_pos y]
      rw [Real.mul_rpow (le_of_lt hS_pos) (le_of_lt hin_pos)]
      have ham := amgm_hellinger_rpow_neg_le hp_half (le_of_lt hp_lt1) hq (hs_pos y) (hs_pos (shift2Add1Equiv _ y))
      have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg (le_of_lt hS_pos) (-q))
      unfold halfNegPow; linarith only [hmul]
    have havg : avgModPow (k + 1) ry (fun y => (taoMix0 f y) ^ (-q)) ≤
        S ^ (-q) * (2 * p - 1) * X c1 + S ^ (-q) * (2 * (1 - p)) * crossModPow k ry s q := by
      rw [← hE1]
      unfold crossModPow avgModPow taoHaarAvg
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ m : ℕ) : ℝ))
      linarith only [hmul]
    have hcoef_nn : 0 ≤ S ^ (-q) * (2 * (1 - p)) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hS_pos) (-q)) (by linarith only [hp_lt1])
    have hcr_full : crossModPow k ry s q ≤
        ρ * ((s_wt c2 / (2 * s_wt c1)) * X c1 + (s_wt c1 / (2 * s_wt c2)) * X c2) :=
      hcr_le.trans (mul_le_mul_of_nonneg_left hamgm_X hρ)
    have hmul_cr := mul_le_mul_of_nonneg_left hcr_full hcoef_nn
    linarith only [havg, hmul_cr]
  · have hp_lt_half : p < 1 / 2 := lt_of_not_ge hp_half
    have habs : |2 * p - 1| = 1 - 2 * p := by
      rw [abs_of_neg (by linarith only [hp_lt_half])]; ring
    have hmin : min p (1 - p) = p := min_eq_left (by linarith only [hp_lt_half])
    simp only [hp_half, ↓reduceIte, habs, hmin]
    have hpt : ∀ t : Fin (3 ^ m),
        let y : Fin (3 ^ (k + 1 + m)) := ⟨3 ^ (k + 1) * t.val + ry.val, threePow_mul_add_lt t ry⟩
        (taoMix0 f y) ^ (-q) ≤
          S ^ (-q) * (1 - 2 * p) * (s (shift2Add1Equiv _ y)) ^ (-q) +
          S ^ (-q) * (2 * p) * (halfNegPow s q y * halfNegPow s q (shift2Add1Equiv _ y)) := by
      intro t y
      rw [hmix_eq t]
      have hin_pos : 0 < p * s y + (1 - p) * s (shift2Add1Equiv _ y) := by
        have := hs_pos y; have := hs_pos (shift2Add1Equiv _ y)
        nlinarith only [hp_pos, hp_lt1, this, hs_pos y]
      rw [Real.mul_rpow (le_of_lt hS_pos) (le_of_lt hin_pos)]
      have hswap : p * s y + (1 - p) * s (shift2Add1Equiv _ y) =
          (1 - p) * s (shift2Add1Equiv _ y) + (1 - (1 - p)) * s y := by ring
      rw [hswap]
      have ham := amgm_hellinger_rpow_neg_le (p := 1 - p) (by linarith only [hp_lt_half])
        (by linarith only [hp_pos]) hq (hs_pos (shift2Add1Equiv _ y)) (hs_pos y)
      have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg (le_of_lt hS_pos) (-q))
      unfold halfNegPow
      have hrew1 : 2 * (1 - p) - 1 = 1 - 2 * p := by ring
      have hrew2 : 2 * (1 - (1 - p)) = 2 * p := by ring
      rw [hrew1, hrew2, mul_comm ((s (shift2Add1Equiv _ y)) ^ (-q / 2))] at hmul
      linarith only [hmul]
    have havg : avgModPow (k + 1) ry (fun y => (taoMix0 f y) ^ (-q)) ≤
        S ^ (-q) * (1 - 2 * p) * X c2 + S ^ (-q) * (2 * p) * crossModPow k ry s q := by
      rw [← hE2_shift]
      unfold crossModPow avgModPow taoHaarAvg
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ m : ℕ) : ℝ))
      linarith only [hmul]
    have hcoef_nn : 0 ≤ S ^ (-q) * (2 * p) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hS_pos) (-q)) (by linarith only [hp_pos])
    have hcr_full : crossModPow k ry s q ≤
        ρ * ((s_wt c2 / (2 * s_wt c1)) * X c1 + (s_wt c1 / (2 * s_wt c2)) * X c2) :=
      hcr_le.trans (mul_le_mul_of_nonneg_left hamgm_X hρ)
    have hmul_cr := mul_le_mul_of_nonneg_left hcr_full hcoef_nn
    linarith only [havg, hmul_cr]

/-- **Master Coupled `2 · 3^k`-Channel Renewal Step Bound at Modulus `3^(k + 1)` (`[BH1]`)**:
for EVERY `k m : ℕ`, EVERY admissible weight `w : Fin (3^(k + 1)) → ℝ`, EVERY `q > 0`, `ρ ≥ 0`,
positive linearization weight `s_wt`, and EVERY `f : Fin (3^(k + 1 + m)) → ℝ` (`f > 0`) whose
stripped density `s := strippedModPow w f` satisfies `1 mod 3` collapse and uniform per-residue
decoupling `∀ r, rhoRawModPow k r s q ≤ ρ`:
letting `f' := taoK2Step f` (reindexed to `Fin (3^(k + 1 + (m + 1)))`), `s' := strippedModPow w f'`,
`X c := E_{activeRes k c}[s^(-q)]`, and `X' c := E_{activeRes k c}[s'^(-q)]`:
`∀ ci : Fin (2 * 3^k), X' ci ≤ ∑ cj, P_self ci cj * X' cj + ∑ cj, M_d(q, ρ, s_wt) ci cj * X cj`! -/
theorem mod3Pow_renewal_step_matrix_bound {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ} {q ρ : ℝ}
    {s_wt : Fin (2 * 3 ^ k) → ℝ} {f : Fin (3 ^ (k + 1 + m)) → ℝ}
    (hw : AdmissibleWeight k w) (hq : 0 < q) (hρ : 0 ≤ ρ) (hs_wt : ∀ c, 0 < s_wt c)
    (hf : ∀ y, 0 < f y)
    (hcoll : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 1 →
      avgModPow (k + 1) r (fun y => (strippedModPow w f y) ^ (-q)) =
        avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          (fun y => (strippedModPow w f y) ^ (-q)))
    (hrho : ∀ r : Fin (3 ^ (k + 1)), rhoRawModPow k r (strippedModPow w f) q ≤ ρ) :
    let f' : Fin (3 ^ (k + 1 + (m + 1))) → ℝ := fun i =>
      taoK2Step f ⟨i.val, by rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega]; exact i.isLt⟩
    let s := strippedModPow w f
    let s' := strippedModPow w f'
    let X : Fin (2 * 3 ^ k) → ℝ := fun c => avgModPow (k + 1) (activeRes k c) (fun y => (s y) ^ (-q))
    let X' : Fin (2 * 3 ^ k) → ℝ := fun c => avgModPow (k + 1) (activeRes k c) (fun y => (s' y) ^ (-q))
    ∀ ci : Fin (2 * 3 ^ k),
      X' ci ≤
        (∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * X' cj) +
        (∑ cj : Fin (2 * 3 ^ k), pfTransMat k w q ρ s_wt ci cj * X cj) := by
  intro f' s s' X X' ci
  have hf'_pos : ∀ i, 0 < f' i := fun i => taoK2Iter_pos hf 1 _
  have hs'_pos : ∀ i, 0 < s' i := strippedModPow_pos hw.pos hf'_pos
  set r := activeRes k ci
  have hpow_eq : k + 1 + m + 1 = k + 1 + (m + 1) := by omega
  by_cases hr0 : r.val % 3 = 0
  · -- Case `r ≡ 0 (mod 3)`: `s'(x) = (1 - eps) * (scale * M_0(f)(4*(x/3))) + eps * s'(64x + 42)`
    set ret := retRes0 k r
    set eps := w ret / (64 * w r)
    set scale := (9 / 8 : ℝ) / (w r - w ret / 64)
    have hret_lt : w ret < 64 * w r := hw.ret0_lt r hr0
    have hwr := hw.pos r
    have hwret := hw.pos ret
    have heps_nn : 0 ≤ eps := div_nonneg (le_of_lt hwret) (by positivity)
    have heps_lt1 : eps < 1 := (div_lt_one (by positivity)).mpr hret_lt
    have h1meps_nn : 0 ≤ 1 - eps := by linarith only [heps_lt1]
    have hscale_pos : 0 < scale := div_pos (by norm_num) (by linarith only [hret_lt])
    have hpt : ∀ t : Fin (3 ^ (m + 1)),
        let x : Fin (3 ^ (k + 1 + (m + 1))) := ⟨3 ^ (k + 1) * t.val + r.val, threePow_mul_add_lt t r⟩
        (s' x) ^ (-q) ≤
          (1 - eps) * scale ^ (-q) *
            (taoMix0 f ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q) +
          eps * (s' ⟨(64 * x.val + 42) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q) := by
      intro t x
      have hx_mod : (⟨x.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = r := by
        apply Fin.ext
        change (3 ^ (k + 1) * t.val + r.val) % 3 ^ (k + 1) = r.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hx0 : x.val % 3 = 0 := by
        have hdiv3 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        rw [← Nat.mod_mod_of_dvd x.val hdiv3,
          show x.val % 3 ^ (k + 1) = r.val from congrArg Fin.val hx_mod]
        exact hr0
      have hret_mod : (⟨((64 * x.val + 42) % 3 ^ (k + 1 + (m + 1))) % 3 ^ (k + 1),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = ret := by
        apply Fin.ext
        have hdiv : 3 ^ (k + 1) ∣ 3 ^ (k + 1 + (m + 1)) := pow_dvd_pow 3 (by omega)
        change ((64 * x.val + 42) % 3 ^ (k + 1 + (m + 1))) % 3 ^ (k + 1) = (64 * r.val + 42) % 3 ^ (k + 1)
        rw [Nat.mod_mod_of_dvd _ hdiv]
        have hrew : 64 * x.val + 42 = 3 ^ (k + 1) * (64 * t.val) + (64 * r.val + 42) := by
          change 64 * (3 ^ (k + 1) * t.val + r.val) + 42 = _; ring
        rw [hrew, Nat.mul_add_mod]
      have hraw := taoK2Step_mod3_eq_zero_raw f (x := ⟨x.val, by rw [hpow_eq]; exact x.isLt⟩) hx0
      have hfx : f' x =
          (9 / 8 : ℝ) * taoMix0 f ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
          (1 / 64 : ℝ) * f' ⟨(64 * x.val + 42) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [f']
        rw [hraw]
        congr 3
      have hs'_eq : s' x =
          (1 - eps) * (scale * taoMix0 f ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) +
          eps * s' ⟨(64 * x.val + 42) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [s', strippedModPow]
        rw [hx_mod, hret_mod, hfx]
        dsimp only [eps, scale]
        have hne1 : w r ≠ 0 := ne_of_gt hwr
        have hne2 : w ret ≠ 0 := ne_of_gt hwret
        have hne3 : w r - w ret / 64 ≠ 0 := ne_of_gt (by linarith only [hret_lt])
        have hne4 : 64 * w r - w ret ≠ 0 := ne_of_gt (by linarith only [hret_lt])
        field_simp [hne1, hne2, hne3, hne4]
      rw [hs'_eq]
      have hmix_pos : 0 < taoMix0 f
          ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
        taoMix0_pos hf _
      have hcvx := rpow_neg_convex_le hq h1meps_nn heps_nn (by ring)
        (mul_pos hscale_pos hmix_pos)
        (hs'_pos ⟨(64 * x.val + 42) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      rw [Real.mul_rpow (le_of_lt hscale_pos) (le_of_lt hmix_pos)] at hcvx
      linarith only [hcvx]
    have havg : X' ci ≤
        (1 - eps) * scale ^ (-q) *
          avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
            (taoMix0 f ⟨(4 * (x.val / 3)) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q)) +
        eps * avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) := by
      have hret_avg : avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
          (s' ⟨(64 * x.val + 42) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q)) =
          avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) :=
        avgModPow_affine_comp (by decide : Nat.Coprime 64 3) r (fun y => (s' y) ^ (-q))
      rw [← hret_avg]
      dsimp only [X']; unfold avgModPow taoHaarAvg
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ (m + 1) : ℕ) : ℝ))
      linarith only [hmul]
    have hret_ch : avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) = X' (chOf k ret) := by
      dsimp only [X']
      rw [activeRes_chOf_ne_one k (by have := retRes0_mod3_eq_zero k r hr0; dsimp only [ret]; omega)]
    rw [avgModPow_div3_mul4 hr0 (fun y => (taoMix0 f y) ^ (-q)), hret_ch] at havg
    have hmix_sum : ∑ t : Fin 3, avgModPow (k + 1) (srcRes0 k r t) (fun y => (taoMix0 f y) ^ (-q)) ≤
        ∑ t : Fin 3, ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj * X cj :=
      Finset.sum_le_sum fun t _ =>
        avgModPow_mix0_le_pfMix0Coef hw.pos hq hρ hs_wt hf hcoll (srcRes0 k r t) (hrho _)
    have hself_sum : ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * X' cj = eps * X' (chOf k ret) := by
      unfold pfSelfMat
      simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
      have hpt_s : ∀ cj : Fin (2 * 3 ^ k),
          (if cj = chOf k ret then eps else 0) * X' cj =
          if cj = chOf k ret then eps * X' cj else 0 := fun cj => by split_ifs <;> ring
      change ∑ cj : Fin (2 * 3 ^ k), (if cj = chOf k ret then eps else 0) * X' cj = _
      simp_rw [hpt_s]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htrans_sum : ∑ cj : Fin (2 * 3 ^ k), pfTransMat k w q ρ s_wt ci cj * X cj =
        (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
          ∑ t : Fin 3, ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj * X cj := by
      unfold pfTransMat
      simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
      change ∑ cj : Fin (2 * 3 ^ k),
          ((1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) * ∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj) * X cj = _
      calc ∑ cj : Fin (2 * 3 ^ k),
            ((1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) * ∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj) * X cj
          = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ cj : Fin (2 * 3 ^ k), (∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj) * X cj := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cj _ => by ring
        _ = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ cj : Fin (2 * 3 ^ k), ∑ t : Fin 3, pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj * X cj := by
            congr 1; refine Finset.sum_congr rfl fun cj _ => Finset.sum_mul _ _ _
        _ = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ t : Fin 3, ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w q ρ s_wt (srcRes0 k r t) cj * X cj := by
            rw [Finset.sum_comm]
    rw [hself_sum, htrans_sum]
    have hfac_nn : 0 ≤ (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg h1meps_nn (Real.rpow_nonneg (le_of_lt hscale_pos) _)) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hmix_sum hfac_nn
    linarith only [havg, hmul]
  · -- Case `r ≡ 2 (mod 3)`: `s'(x) = (1 - eps) * (scale * f(2*(x/3) + 1)) + eps * s'(16x + 10)`
    have hr2 : r.val % 3 = 2 := by
      have hne := activeRes_mod3_ne_one k ci; dsimp only [r] at hr0 ⊢; omega
    set ret := retRes2 k r
    set eps := w ret / (16 * w r)
    set scale := (3 / 2 : ℝ) / (w r - w ret / 16)
    have hret_lt : w ret < 16 * w r := hw.ret2_lt r hr2
    have hwr := hw.pos r
    have hwret := hw.pos ret
    have heps_nn : 0 ≤ eps := div_nonneg (le_of_lt hwret) (by positivity)
    have heps_lt1 : eps < 1 := (div_lt_one (by positivity)).mpr hret_lt
    have h1meps_nn : 0 ≤ 1 - eps := by linarith only [heps_lt1]
    have hscale_pos : 0 < scale := div_pos (by norm_num) (by linarith only [hret_lt])
    have hpt : ∀ t : Fin (3 ^ (m + 1)),
        let x : Fin (3 ^ (k + 1 + (m + 1))) := ⟨3 ^ (k + 1) * t.val + r.val, threePow_mul_add_lt t r⟩
        (s' x) ^ (-q) ≤
          (1 - eps) * scale ^ (-q) *
            (f ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q) +
          eps * (s' ⟨(16 * x.val + 10) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q) := by
      intro t x
      have hx_mod : (⟨x.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = r := by
        apply Fin.ext
        change (3 ^ (k + 1) * t.val + r.val) % 3 ^ (k + 1) = r.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hx2 : x.val % 3 = 2 := by
        have hdiv3 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        rw [← Nat.mod_mod_of_dvd x.val hdiv3,
          show x.val % 3 ^ (k + 1) = r.val from congrArg Fin.val hx_mod]
        exact hr2
      have hret_mod : (⟨((16 * x.val + 10) % 3 ^ (k + 1 + (m + 1))) % 3 ^ (k + 1),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = ret := by
        apply Fin.ext
        have hdiv : 3 ^ (k + 1) ∣ 3 ^ (k + 1 + (m + 1)) := pow_dvd_pow 3 (by omega)
        change ((16 * x.val + 10) % 3 ^ (k + 1 + (m + 1))) % 3 ^ (k + 1) = (16 * r.val + 10) % 3 ^ (k + 1)
        rw [Nat.mod_mod_of_dvd _ hdiv]
        have hrew : 16 * x.val + 10 = 3 ^ (k + 1) * (16 * t.val) + (16 * r.val + 10) := by
          change 16 * (3 ^ (k + 1) * t.val + r.val) + 10 = _; ring
        rw [hrew, Nat.mul_add_mod]
      have hraw := taoK2Step_mod3_eq_two_raw f (x := ⟨x.val, by rw [hpow_eq]; exact x.isLt⟩) hx2
      have hfx : f' x =
          (3 / 2 : ℝ) * f ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
          (1 / 16 : ℝ) * f' ⟨(16 * x.val + 10) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [f']
        rw [hraw]
        congr 3
      have hs'_eq : s' x =
          (1 - eps) * (scale * f ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) +
          eps * s' ⟨(16 * x.val + 10) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [s', strippedModPow]
        rw [hx_mod, hret_mod, hfx]
        dsimp only [eps, scale]
        have hne1 : w r ≠ 0 := ne_of_gt hwr
        have hne2 : w ret ≠ 0 := ne_of_gt hwret
        have hne3 : w r - w ret / 16 ≠ 0 := ne_of_gt (by linarith only [hret_lt])
        have hne4 : 16 * w r - w ret ≠ 0 := ne_of_gt (by linarith only [hret_lt])
        field_simp [hne1, hne2, hne3, hne4]
      rw [hs'_eq]
      have hfy_pos : 0 < f ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
        hf _
      have hcvx := rpow_neg_convex_le hq h1meps_nn heps_nn (by ring)
        (mul_pos hscale_pos hfy_pos)
        (hs'_pos ⟨(16 * x.val + 10) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      rw [Real.mul_rpow (le_of_lt hscale_pos) (le_of_lt hfy_pos)] at hcvx
      linarith only [hcvx]
    have havg : X' ci ≤
        (1 - eps) * scale ^ (-q) *
          avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
            (f ⟨(2 * (x.val / 3) + 1) % 3 ^ (k + 1 + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q)) +
        eps * avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) := by
      have hret_avg : avgModPow (k + 1) r (fun x : Fin (3 ^ (k + 1 + (m + 1))) =>
          (s' ⟨(16 * x.val + 10) % 3 ^ (k + 1 + (m + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q)) =
          avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) :=
        avgModPow_affine_comp (by decide : Nat.Coprime 16 3) r (fun y => (s' y) ^ (-q))
      rw [← hret_avg]
      dsimp only [X']; unfold avgModPow taoHaarAvg
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ (m + 1) : ℕ) : ℝ))
      linarith only [hmul]
    have hret_ch : avgModPow (k + 1) ret (fun y => (s' y) ^ (-q)) = X' (chOf k ret) := by
      dsimp only [X']
      rw [activeRes_chOf_ne_one k (by have := retRes2_mod3_eq_zero k r hr2; dsimp only [ret]; omega)]
    rw [avgModPow_div3_mul2_add1 hr2 (fun y => (f y) ^ (-q)), hret_ch] at havg
    have hf_pull : ∀ t : Fin 3,
        avgModPow (k + 1) (srcRes2 k r t) (fun y => (f y) ^ (-q)) =
          (w (srcRes2 k r t)) ^ (-q) * X (chOf k (srcRes2 k r t)) := by
      intro t
      have hpull : avgModPow (k + 1) (srcRes2 k r t) (fun y => (f y) ^ (-q)) =
          (w (srcRes2 k r t)) ^ (-q) * avgModPow (k + 1) (srcRes2 k r t) (fun y => (s y) ^ (-q)) := by
        unfold avgModPow taoHaarAvg
        have hpt_f : ∀ u : Fin (3 ^ m),
            (f ⟨3 ^ (k + 1) * u.val + (srcRes2 k r t).val, threePow_mul_add_lt u (srcRes2 k r t)⟩) ^ (-q) =
              (w (srcRes2 k r t)) ^ (-q) *
                (s ⟨3 ^ (k + 1) * u.val + (srcRes2 k r t).val, threePow_mul_add_lt u (srcRes2 k r t)⟩) ^ (-q) := by
          intro u
          set y : Fin (3 ^ (k + 1 + m)) :=
            ⟨3 ^ (k + 1) * u.val + (srcRes2 k r t).val, threePow_mul_add_lt u (srcRes2 k r t)⟩
          have hym : (⟨y.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) =
              srcRes2 k r t := by
            apply Fin.ext
            change (3 ^ (k + 1) * u.val + (srcRes2 k r t).val) % 3 ^ (k + 1) = (srcRes2 k r t).val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (srcRes2 k r t).isLt]
          rw [eq_weight_mul_strippedModPow hw.pos f y, hym]
          exact Real.mul_rpow (le_of_lt (hw.pos _)) (le_of_lt (strippedModPow_pos hw.pos hf y))
        simp_rw [hpt_f, ← Finset.mul_sum]; ring
      rw [hpull, avgModPow_eq_activeRes_chOf hcoll (srcRes2 k r t)]
    have hself_sum : ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * X' cj = eps * X' (chOf k ret) := by
      unfold pfSelfMat
      simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
      have hpt_s : ∀ cj : Fin (2 * 3 ^ k),
          (if cj = chOf k ret then eps else 0) * X' cj =
          if cj = chOf k ret then eps * X' cj else 0 := fun cj => by split_ifs <;> ring
      change ∑ cj : Fin (2 * 3 ^ k), (if cj = chOf k ret then eps else 0) * X' cj = _
      simp_rw [hpt_s]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htrans_sum : ∑ cj : Fin (2 * 3 ^ k), pfTransMat k w q ρ s_wt ci cj * X cj =
        (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
          ∑ t : Fin 3, (w (srcRes2 k r t)) ^ (-q) * X (chOf k (srcRes2 k r t)) := by
      unfold pfTransMat
      simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
      change ∑ cj : Fin (2 * 3 ^ k),
          ((1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
            ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) else 0) * X cj = _
      calc ∑ cj : Fin (2 * 3 ^ k),
            ((1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) else 0) * X cj
          = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ cj : Fin (2 * 3 ^ k),
                (∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) else 0) * X cj := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cj _ => by ring
        _ = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ cj : Fin (2 * 3 ^ k),
                ∑ t : Fin 3, (if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) * X cj else 0) := by
            congr 1; refine Finset.sum_congr rfl fun cj _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        _ = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ t : Fin 3,
                ∑ cj : Fin (2 * 3 ^ k),
                  (if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-q) * X cj else 0) := by
            rw [Finset.sum_comm]
        _ = (1 - eps) * scale ^ (-q) * (1 / 3 : ℝ) *
              ∑ t : Fin 3, (w (srcRes2 k r t)) ^ (-q) * X (chOf k (srcRes2 k r t)) := by
            congr 1; refine Finset.sum_congr rfl fun t _ => by
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hf_pull] at havg
    rw [hself_sum, htrans_sum]
    linarith only [havg]

/-- Exact total moment recovery from the `2 · 3^k` active channel moments:
`E[f^(-q)] = (1 / 3^(k + 1)) * ∑ r : Fin (3^(k + 1)), w(r)^(-q) * X(chOf k r)`. -/
theorem taoHaarAvg_rpow_neg_eq_modPow_channels {k m : ℕ} {w : Fin (3 ^ (k + 1)) → ℝ}
    {f : Fin (3 ^ (k + 1 + m)) → ℝ} (hw : ∀ r, 0 < w r) (hf : ∀ y, 0 < f y) (q : ℝ)
    (hcoll : ∀ r : Fin (3 ^ (k + 1)), r.val % 3 = 1 →
      avgModPow (k + 1) r (fun y => (strippedModPow w f y) ^ (-q)) =
        avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          (fun y => (strippedModPow w f y) ^ (-q))) :
    let s := strippedModPow w f
    taoHaarAvg (fun y => (f y) ^ (-q)) =
      (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) *
        ∑ r : Fin (3 ^ (k + 1)), (w r) ^ (-q) *
          avgModPow (k + 1) (activeRes k (chOf k r)) (fun y => (s y) ^ (-q)) := by
  intro s
  rw [taoHaarAvg_eq_avgModPow_sum (k + 1)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpull : avgModPow (k + 1) r (fun y => (f y) ^ (-q)) =
      (w r) ^ (-q) * avgModPow (k + 1) r (fun y => (s y) ^ (-q)) := by
    unfold avgModPow taoHaarAvg
    have hpt : ∀ u : Fin (3 ^ m),
        (f ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩) ^ (-q) =
          (w r) ^ (-q) * (s ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩) ^ (-q) := by
      intro u
      set y : Fin (3 ^ (k + 1 + m)) := ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩
      have hym : (⟨y.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = r := by
        apply Fin.ext
        change (3 ^ (k + 1) * u.val + r.val) % 3 ^ (k + 1) = r.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [eq_weight_mul_strippedModPow hw f y, hym]
      exact Real.mul_rpow (le_of_lt (hw r)) (le_of_lt (strippedModPow_pos hw hf y))
    simp_rw [hpt, ← Finset.mul_sum]; ring
  rw [hpull, avgModPow_eq_activeRes_chOf hcoll r]

end ModThreePowRenewalTower

/-!
===============================================================================
PART 3: GENERAL POSITIVE-MATRIX PERRON–FROBENIUS WALL-1 CLOSURE &
        CERTIFIED `unsplit → mod 3 → mod 9 → mod 27` THRESHOLD ELEVATION
===============================================================================
-/

section PerronFrobeniusWall1Closure

private theorem bounded_of_scalar_foster_lyapunov {u : ℕ → ℝ} {θ B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hstep : ∀ k, u (k + 1) ≤ θ * u k + B) (k : ℕ) :
    u k ≤ max (u 0) (B / (1 - θ)) := by
  set M := max (u 0) (B / (1 - θ))
  have h1mθ : 0 < 1 - θ := by linarith only [hθ1]
  have hBM : B ≤ (1 - θ) * M := by
    have h1 : B / (1 - θ) ≤ M := le_max_right _ _
    have h2 := (div_le_iff₀ h1mθ).mp h1
    linarith only [h2]
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hs := hstep k
    have hmul : θ * u k ≤ θ * M := mul_le_mul_of_nonneg_left ih hθ0
    linarith only [hs, hmul, hBM]

private theorem young_sublinear_rpow {β δ C X : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hC : 0 ≤ C) (hX : 0 ≤ X) :
    C * X ^ β ≤ δ * X + C * (max 1 ((C / δ) ^ (1 / (1 - β)))) ^ β := by
  set X₀ : ℝ := max 1 ((C / δ) ^ (1 / (1 - β)))
  have hX₀_ge1 : 1 ≤ X₀ := le_max_left _ _
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le zero_lt_one hX₀_ge1
  by_cases hle : X ≤ X₀
  · have hpow : X ^ β ≤ X₀ ^ β := Real.rpow_le_rpow hX hle (le_of_lt hβ0)
    have h1 : C * X ^ β ≤ C * X₀ ^ β := mul_le_mul_of_nonneg_left hpow hC
    have h2 : 0 ≤ δ * X := mul_nonneg (le_of_lt hδ) hX
    linarith only [h1, h2]
  · have hgt : X₀ ≤ X := le_of_not_ge hle
    have h1mβ : 0 < 1 - β := by linarith only [hβ1]
    have hpow_ge : C / δ ≤ X ^ (1 - β) := by
      have h1 : (C / δ) ^ (1 / (1 - β)) ≤ X := le_trans (le_max_right _ _) hgt
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC (le_of_lt hδ)) _) h1 (le_of_lt h1mβ)
      rw [← Real.rpow_mul (div_nonneg hC (le_of_lt hδ)), one_div_mul_cancel (ne_of_gt h1mβ),
        Real.rpow_one] at h2
      exact h2
    have hC_le : C ≤ δ * X ^ (1 - β) := by
      have := (div_le_iff₀ hδ).mp hpow_ge
      linarith only [this]
    have hX_pos : 0 < X := lt_of_lt_of_le hX₀_pos hgt
    have hmul : C * X ^ β ≤ δ * X := by
      calc C * X ^ β ≤ (δ * X ^ (1 - β)) * X ^ β :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hX β)
        _ = δ * (X ^ (1 - β) * X ^ β) := by ring
        _ = δ * X ^ ((1 - β) + β) := by rw [← Real.rpow_add hX_pos]
        _ = δ * X := by rw [show (1 - β) + β = 1 by ring, Real.rpow_one]
    have hnn : 0 ≤ C * X₀ ^ β := mul_nonneg hC (Real.rpow_nonneg (le_of_lt hX₀_pos) β)
    linarith only [hmul, hnn]

/-- **General Finite-Dimensional Positive-Matrix Perron–Frobenius Closure Theorem (Implicit Self-Feedback + Sublinear Perturbation)**:
for ANY `N ≥ 1`, ANY entrywise non-negative `P, M : Fin N → Fin N → ℝ`, ANY strictly positive
sub-eigenvector `u : Fin N → ℝ` (`u > 0`), ANY `0 ≤ θ < 1`, `0 ≤ β < 1`, `0 ≤ C`:
if `u - P u > 0` and `M u ≤ θ (u - P u)` coordinatewise, then EVERY non-negative sequence
`v : ℕ → Fin N → ℝ` obeying
`v (k + 1) i ≤ (∑ j, P i j * v (k + 1) j) + (∑ j, M i j * v k j) + C * (max_j v k j)^β`
is uniformly bounded: `∃ B > 0, ∀ k i, v k i ≤ B`! -/
theorem pf_closure_implicit_sublinear {N : ℕ} [NeZero N]
    {P M : Fin N → Fin N → ℝ} {u : Fin N → ℝ} {θ β C : ℝ} {v : ℕ → Fin N → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hd_pos : ∀ i, 0 < u i - ∑ j : Fin N, P i j * u j)
    (hsub : ∀ i, ∑ j : Fin N, M i j * u j ≤ θ * (u i - ∑ j : Fin N, P i j * u j))
    (hv_nn : ∀ k i, 0 ≤ v k i)
    (hstep : ∀ k i, v (k + 1) i ≤
      (∑ j : Fin N, P i j * v (k + 1) j) + (∑ j : Fin N, M i j * v k j) +
      C * (Finset.univ.sup' Finset.univ_nonempty (v k)) ^ β) :
    ∃ B : ℝ, 0 < B ∧ ∀ k i, v k i ≤ B := by
  let U_max : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  let D_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => u i - ∑ j : Fin N, P i j * u j)
  have hU_pos : 0 < U_max := by
    have h0 : (0 : Fin N) ∈ Finset.univ := Finset.mem_univ 0
    exact lt_of_lt_of_le (hu 0) (Finset.le_sup' u h0)
  have hD_pos : 0 < D_min := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin N => u i - ∑ j : Fin N, P i j * u j)
    rw [show D_min = u i0 - ∑ j : Fin N, P i0 j * u j from hi0]
    exact hd_pos i0
  let L : ℕ → ℝ := fun k => Finset.univ.sup' Finset.univ_nonempty (fun i => v k i / u i)
  have hL_nn : ∀ k, 0 ≤ L k := fun k => by
    have h0 := Finset.le_sup' (fun i : Fin N => v k i / u i) (Finset.mem_univ (0 : Fin N))
    exact le_trans (div_nonneg (hv_nn k 0) (le_of_lt (hu 0))) h0
  have hv_le_Lu : ∀ k j, v k j ≤ L k * u j := fun k j => by
    have hle := Finset.le_sup' (fun i : Fin N => v k i / u i) (Finset.mem_univ j)
    exact (div_le_iff₀ (hu j)).mp hle
  have hsup_le : ∀ k, Finset.univ.sup' Finset.univ_nonempty (v k) ≤ U_max * L k := fun k => by
    refine Finset.sup'_le _ _ fun j _ => ?_
    have h1 := hv_le_Lu k j
    have h2 : u j ≤ U_max := Finset.le_sup' u (Finset.mem_univ j)
    have hLk := hL_nn k
    nlinarith only [h1, h2, hLk]
  -- Core scalar recurrence `L (k + 1) ≤ θ * L k + (C * U_max^β / D_min) * (L k)^β`:
  set C' : ℝ := C * U_max ^ β / D_min
  have hC'_nn : 0 ≤ C' := div_nonneg (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hU_pos) β)) (le_of_lt hD_pos)
  have hL_rec : ∀ k, L (k + 1) ≤ θ * L k + C' * (L k) ^ β := by
    intro k
    obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin N => v (k + 1) i / u i)
    have hv_istar : v (k + 1) istar = L (k + 1) * u istar := by
      have h1 : L (k + 1) = v (k + 1) istar / u istar := histar
      have hne : u istar ≠ 0 := ne_of_gt (hu istar)
      rw [h1, div_mul_cancel₀ _ hne]
    have hP_le : ∑ j : Fin N, P istar j * v (k + 1) j ≤
        L (k + 1) * ∑ j : Fin N, P istar j * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hv_le_Lu (k + 1) j
      have h2 := hP istar j
      nlinarith only [h1, h2]
    have hM_le : ∑ j : Fin N, M istar j * v k j ≤ L k * ∑ j : Fin N, M istar j * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hv_le_Lu k j
      have h2 := hM istar j
      nlinarith only [h1, h2]
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (v k) :=
      le_trans (hv_nn k 0) (Finset.le_sup' (v k) (Finset.mem_univ 0))
    have hpow_le : (Finset.univ.sup' Finset.univ_nonempty (v k)) ^ β ≤ U_max ^ β * (L k) ^ β := by
      have h1 := Real.rpow_le_rpow hsup_nn (hsup_le k) hβ0
      rw [Real.mul_rpow (le_of_lt hU_pos) (hL_nn k)] at h1
      exact h1
    have hst := hstep k istar
    rw [hv_istar] at hst
    have hsub_i := hsub istar
    have hd_i := hd_pos istar
    have hLk_nn := hL_nn k
    have hmul_sub : L k * ∑ j : Fin N, M istar j * u j ≤
        θ * L k * (u istar - ∑ j : Fin N, P istar j * u j) := by
      nlinarith only [hsub_i, hLk_nn]
    have hC_term : C * (Finset.univ.sup' Finset.univ_nonempty (v k)) ^ β ≤
        C * U_max ^ β * (L k) ^ β := by
      have := mul_le_mul_of_nonneg_left hpow_le hC
      linarith only [this]
    have hcomb : L (k + 1) * (u istar - ∑ j : Fin N, P istar j * u j) ≤
        θ * L k * (u istar - ∑ j : Fin N, P istar j * u j) + C * U_max ^ β * (L k) ^ β := by
      linarith only [hst, hP_le, hM_le, hmul_sub, hC_term]
    have hD_le : D_min ≤ u istar - ∑ j : Fin N, P istar j * u j :=
      Finset.inf'_le (fun i => u i - ∑ j : Fin N, P i j * u j) (Finset.mem_univ istar)
    have hdiv := (le_div_iff₀ hd_i).mpr hcomb
    have hrew : (θ * L k * (u istar - ∑ j : Fin N, P istar j * u j) + C * U_max ^ β * (L k) ^ β) /
          (u istar - ∑ j : Fin N, P istar j * u j) =
        θ * L k + (C * U_max ^ β * (L k) ^ β) / (u istar - ∑ j : Fin N, P istar j * u j) := by
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hd_i)]
    have hfrac_le : (C * U_max ^ β * (L k) ^ β) / (u istar - ∑ j : Fin N, P istar j * u j) ≤
        C' * (L k) ^ β := by
      have hnum_nn : 0 ≤ C * U_max ^ β * (L k) ^ β :=
        mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hU_pos) β)) (Real.rpow_nonneg hLk_nn β)
      have h1 := div_le_div_of_nonneg_left hnum_nn hD_pos hD_le
      have h2 : C * U_max ^ β * (L k) ^ β / D_min = C' * (L k) ^ β := by
        dsimp only [C']; rw [mul_div_right_comm]
      linarith only [h1, h2]
    linarith only [hdiv, hrew, hfrac_le]
  -- Reduce `0 ≤ β < 1` to linear Foster–Lyapunov contraction `L (k + 1) ≤ θ' * L k + B_add`!
  have hL_bdd : ∃ B_L : ℝ, 0 < B_L ∧ ∀ k, L k ≤ B_L := by
    by_cases hβ_eq : β = 0
    · have hlin : ∀ k, L (k + 1) ≤ θ * L k + C' := fun k => by
        have hk := hL_rec k
        rw [hβ_eq, Real.rpow_zero, mul_one] at hk
        exact hk
      refine ⟨max 1 (max (L 0) (C' / (1 - θ))), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k =>
        (bounded_of_scalar_foster_lyapunov hθ0 hθ1 hlin k).trans (le_max_right _ _)⟩
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_eq)
      set δ : ℝ := (1 - θ) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith only [hθ1]
      set θ' : ℝ := (1 + θ) / 2
      have hθ'0 : 0 ≤ θ' := by dsimp only [θ']; linarith only [hθ0]
      have hθ'1 : θ' < 1 := by dsimp only [θ']; linarith only [hθ1]
      set B_add : ℝ := C' * (max 1 ((C' / δ) ^ (1 / (1 - β)))) ^ β
      have hlin : ∀ k, L (k + 1) ≤ θ' * L k + B_add := fun k => by
        have hk := hL_rec k
        have hy := young_sublinear_rpow hβ_pos hβ1 hδ hC'_nn (hL_nn k)
        dsimp only [θ', δ, B_add] at hy ⊢
        linarith only [hk, hy]
      refine ⟨max 1 (max (L 0) (B_add / (1 - θ'))), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun k => (bounded_of_scalar_foster_lyapunov hθ'0 hθ'1 hlin k).trans (le_max_right _ _)⟩
  obtain ⟨B_L, hBL_pos, hBL⟩ := hL_bdd
  refine ⟨B_L * U_max, mul_pos hBL_pos hU_pos, fun k i => ?_⟩
  have h1 := hv_le_Lu k i
  have h2 : u i ≤ U_max := Finset.le_sup' u (Finset.mem_univ i)
  have h3 := hBL k
  have hLk := hL_nn k
  have hui := hu i
  nlinarith only [h1, h2, h3, hLk, hui, hBL_pos]

/-- **General Positive-Matrix Perron–Frobenius Closure Theorem (`P = 0` Specialization)**:
for ANY `N ≥ 1`, non-negative `M : Fin N → Fin N → ℝ`, strictly positive `u : Fin N → ℝ` with
`∑ j, M i j * u j ≤ θ * u i` (`0 ≤ θ < 1`), and sublinear perturbation `C * (max_j v k j)^β`
(`0 ≤ β < 1`), every non-negative sequence `v` obeying `v (k + 1) ≤ M v k + C (max v k)^β`
satisfies `∃ B > 0, ∀ k i, v k i ≤ B`! -/
theorem pf_closure_matrix_sublinear {N : ℕ} [NeZero N]
    {M : Fin N → Fin N → ℝ} {u : Fin N → ℝ} {θ β C : ℝ} {v : ℕ → Fin N → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hsub : ∀ i, ∑ j : Fin N, M i j * u j ≤ θ * u i)
    (hv_nn : ∀ k i, 0 ≤ v k i)
    (hstep : ∀ k i, v (k + 1) i ≤
      (∑ j : Fin N, M i j * v k j) +
      C * (Finset.univ.sup' Finset.univ_nonempty (v k)) ^ β) :
    ∃ B : ℝ, 0 < B ∧ ∀ k i, v k i ≤ B := by
  refine pf_closure_implicit_sublinear (P := fun _ _ => 0) (M := M) (u := u)
    (fun _ _ => le_rfl) hM hu hθ0 hθ1 hβ0 hβ1 hC ?_ ?_ hv_nn ?_
  · intro i; simp only [zero_mul, Finset.sum_const_zero, sub_zero]; exact hu i
  · intro i; simp only [zero_mul, Finset.sum_const_zero, sub_zero]; exact hsub i
  · intro k i; simp only [zero_mul, Finset.sum_const_zero, zero_add]; exact hstep k i

/-- **General Implicit PF Closure Under Tail Cutoff**:
if on every step `k`, EITHER `v (k + 1) ≤ P v (k + 1) + M v k` OR `v (k + 1) ≤ K_small`,
with `P, M ≥ 0`, `u > 0`, `u - P u > 0`, and `M u ≤ θ (u - P u)` (`0 ≤ θ < 1`), then
`∃ B > 0, ∀ k i, v k i ≤ B`! -/
theorem pf_closure_implicit_tail {N : ℕ} [NeZero N]
    {P M : Fin N → Fin N → ℝ} {u : Fin N → ℝ} {θ K_small : ℝ} {v : ℕ → Fin N → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hK : 0 ≤ K_small)
    (hd_pos : ∀ i, 0 < u i - ∑ j : Fin N, P i j * u j)
    (hsub : ∀ i, ∑ j : Fin N, M i j * u j ≤ θ * (u i - ∑ j : Fin N, P i j * u j))
    (hv_nn : ∀ k i, 0 ≤ v k i)
    (hstep : ∀ k, (∀ i, v (k + 1) i ≤
        (∑ j : Fin N, P i j * v (k + 1) j) + (∑ j : Fin N, M i j * v k j)) ∨
      (∀ i, v (k + 1) i ≤ K_small)) :
    ∃ B : ℝ, 0 < B ∧ ∀ k i, v k i ≤ B := by
  let U_min : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let U_max : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have hU_min_pos : 0 < U_min := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    rw [show U_min = u i0 from hi0]; exact hu i0
  have hU_max_pos : 0 < U_max :=
    lt_of_lt_of_le (hu 0) (Finset.le_sup' u (Finset.mem_univ 0))
  let L : ℕ → ℝ := fun k => Finset.univ.sup' Finset.univ_nonempty (fun i => v k i / u i)
  have hL_nn : ∀ k, 0 ≤ L k := fun k =>
    le_trans (div_nonneg (hv_nn k 0) (le_of_lt (hu 0)))
      (Finset.le_sup' (fun i : Fin N => v k i / u i) (Finset.mem_univ (0 : Fin N)))
  have hv_le_Lu : ∀ k j, v k j ≤ L k * u j := fun k j =>
    (div_le_iff₀ (hu j)).mp (Finset.le_sup' (fun i : Fin N => v k i / u i) (Finset.mem_univ j))
  have hL_step : ∀ k, L (k + 1) ≤ θ * L k + K_small / U_min := by
    intro k
    have hK_div_nn : 0 ≤ K_small / U_min := div_nonneg hK (le_of_lt hU_min_pos)
    rcases hstep k with hmat | hsmall
    · obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin N => v (k + 1) i / u i)
      have hv_istar : v (k + 1) istar = L (k + 1) * u istar := by
        have h1 : L (k + 1) = v (k + 1) istar / u istar := histar
        rw [h1, div_mul_cancel₀ _ (ne_of_gt (hu istar))]
      have hP_le : ∑ j : Fin N, P istar j * v (k + 1) j ≤
          L (k + 1) * ∑ j : Fin N, P istar j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hv_le_Lu (k + 1) j; have := hP istar j; nlinarith only [this, hv_le_Lu (k + 1) j]
      have hM_le : ∑ j : Fin N, M istar j * v k j ≤ L k * ∑ j : Fin N, M istar j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hv_le_Lu k j; have := hM istar j; nlinarith only [this, hv_le_Lu k j]
      have hst := hmat istar
      rw [hv_istar] at hst
      have hd_i := hd_pos istar
      have hsub_i := hsub istar
      have hLk := hL_nn k
      have hmul : L (k + 1) * (u istar - ∑ j : Fin N, P istar j * u j) ≤
          θ * L k * (u istar - ∑ j : Fin N, P istar j * u j) := by
        nlinarith only [hst, hP_le, hM_le, hsub_i, hLk]
      have hle : L (k + 1) ≤ θ * L k := le_of_mul_le_mul_right hmul hd_i
      linarith only [hle, hK_div_nn]
    · have hle : L (k + 1) ≤ K_small / U_min := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        have h1 : v (k + 1) i / u i ≤ K_small / u i :=
          div_le_div_of_nonneg_right (hsmall i) (le_of_lt (hu i))
        have h2 : K_small / u i ≤ K_small / U_min :=
          div_le_div_of_nonneg_left hK hU_min_pos (Finset.inf'_le u (Finset.mem_univ i))
        exact h1.trans h2
      have hθL : 0 ≤ θ * L k := mul_nonneg hθ0 (hL_nn k)
      linarith only [hle, hθL]
  set B_L : ℝ := max 1 (max (L 0) ((K_small / U_min) / (1 - θ)))
  have hBL_pos : 0 < B_L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B_L * U_max, mul_pos hBL_pos hU_max_pos, fun k i => ?_⟩
  have h1 := hv_le_Lu k i
  have h2 : u i ≤ U_max := Finset.le_sup' u (Finset.mem_univ i)
  have h3 : L k ≤ B_L :=
    (bounded_of_scalar_foster_lyapunov hθ0 hθ1 hL_step k).trans (le_max_right _ _)
  have hLk := hL_nn k
  have hui := hu i
  nlinarith only [h1, h2, h3, hLk, hui, hBL_pos]

/-! ### Pure-`ℕ` Cleared-Denominator Perron–Frobenius Certificate & Real Bridge -/

/-- Cleared-denominator `ℕ` numerator for a single residue `y` in the `M_0` Hellinger bound. -/
def pfNatMix0Num (k : ℕ) (Nvec : Fin (3 ^ (k + 1)) → ℕ) (rhoN rhoD : ℕ)
    (sVec : Fin (2 * 3 ^ k) → ℕ) (y : Fin (3 ^ (k + 1))) : ℕ :=
  let y2 : Fin (3 ^ (k + 1)) := ⟨(2 * y.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let c1 := chOf k y
  let c2 := chOf k y2
  if Nvec y2 ≤ 2 * Nvec y then
    (2 * Nvec y - Nvec y2) * rhoD * (sVec c1) ^ 2 + 2 * Nvec y2 * rhoN * sVec c1 * sVec c2
  else
    (Nvec y2 - 2 * Nvec y) * rhoD * (sVec c2) ^ 2 + 4 * Nvec y * rhoN * sVec c1 * sVec c2

/-- Pure-`ℕ` cleared-denominator row certificate for active channel `ci : Fin (2 * 3^k)`:
checks strict positivity of `u - P u` and `M u ≤ (thetaN / thetaD) * (u - P u)` with zero
divisions and zero rational `gcd` overhead! -/
def pfNatCertRow (k : ℕ) (Nvec : Fin (3 ^ (k + 1)) → ℕ) (qNat rhoN rhoD thetaN thetaD : ℕ)
    (sVec : Fin (2 * 3 ^ k) → ℕ) (ci : Fin (2 * 3 ^ k)) : Prop :=
  let r := activeRes k ci
  if r.val % 3 = 0 then
    let ret := retRes0 k r
    let retC := chOf k ret
    let y0 := srcRes0 k r 0
    let y1 := srcRes0 k r 1
    let y2 := srcRes0 k r 2
    let T0 := 2 * Nvec y0 + Nvec ⟨(2 * y0.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let T1 := 2 * Nvec y1 + Nvec ⟨(2 * y1.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let T2 := 2 * Nvec y2 + Nvec ⟨(2 * y2.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let m0 := pfNatMix0Num k Nvec rhoN rhoD sVec y0
    let m1 := pfNatMix0Num k Nvec rhoN rhoD sVec y1
    let m2 := pfNatMix0Num k Nvec rhoN rhoD sVec y2
    let delta := 64 * Nvec r - Nvec ret
    let p := qNat + 1
    Nvec ret < 64 * Nvec r ∧
    Nvec ret * (sVec retC) ^ 2 < 64 * Nvec r * (sVec ci) ^ 2 ∧
    thetaD * delta ^ p * (m0 * (T1 * T2) ^ p + m1 * (T0 * T2) ^ p + m2 * (T0 * T1) ^ p) ≤
      thetaN * 24 ^ qNat * 3 * rhoD * (T0 * T1 * T2) ^ p *
        (64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2)
  else
    let ret := retRes2 k r
    let retC := chOf k ret
    let y0 := srcRes2 k r 0
    let y1 := srcRes2 k r 1
    let y2 := srcRes2 k r 2
    let N0 := Nvec y0
    let N1 := Nvec y1
    let N2 := Nvec y2
    let c0 := chOf k y0
    let c1 := chOf k y1
    let c2 := chOf k y2
    let delta := 16 * Nvec r - Nvec ret
    Nvec ret < 16 * Nvec r ∧
    Nvec ret * (sVec retC) ^ 2 < 16 * Nvec r * (sVec ci) ^ 2 ∧
    thetaD * delta ^ (qNat + 1) *
        ((sVec c0) ^ 2 * (N1 * N2) ^ qNat + (sVec c1) ^ 2 * (N0 * N2) ^ qNat +
          (sVec c2) ^ 2 * (N0 * N1) ^ qNat) ≤
      thetaN * 24 ^ qNat * 3 * (N0 * N1 * N2) ^ qNat *
        (16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2)

instance pfNatCertRow_decidable (k : ℕ) (Nvec : Fin (3 ^ (k + 1)) → ℕ)
    (qNat rhoN rhoD thetaN thetaD : ℕ) (sVec : Fin (2 * 3 ^ k) → ℕ) (ci : Fin (2 * 3 ^ k)) :
    Decidable (pfNatCertRow k Nvec qNat rhoN rhoD thetaN thetaD sVec ci) := by
  unfold pfNatCertRow
  dsimp only
  infer_instance

/-- Evaluation of `∑ cj, pfMix0Coef ... ry cj * (s_wt cj)^2` in closed rational form for integer
weight numerators `w r = Nvec r / D` and integer `q = qNat`. -/
private theorem pfMix0Coef_sum_sq_eq_nat {k : ℕ} {Nvec : Fin (3 ^ (k + 1)) → ℕ}
    {w : Fin (3 ^ (k + 1)) → ℝ} {D : ℝ} {qNat rhoN rhoD : ℕ}
    {sVec : Fin (2 * 3 ^ k) → ℕ}
    (hD : 0 < D) (hNpos : ∀ r, 0 < Nvec r) (hw : ∀ r, w r = (Nvec r : ℝ) / D)
    (hrhoD : 0 < rhoD) (hspos : ∀ c, 0 < sVec c) (y : Fin (3 ^ (k + 1))) :
    let s_wt : Fin (2 * 3 ^ k) → ℝ := fun c => (sVec c : ℝ)
    let y2 : Fin (3 ^ (k + 1)) := ⟨(2 * y.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let T : ℕ := 2 * Nvec y + Nvec y2
    ∑ cj : Fin (2 * 3 ^ k),
      pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt y cj * (s_wt cj) ^ 2 =
      ((3 * D) ^ qNat / ((rhoD : ℝ) * (T : ℝ) ^ (qNat + 1))) *
        (pfNatMix0Num k Nvec rhoN rhoD sVec y : ℝ) := by
  intro s_wt y2 T
  set c1 := chOf k y
  set c2 := chOf k y2
  set ρ : ℝ := (rhoN : ℝ) / (rhoD : ℝ)
  set a : ℝ := (2 / 3 : ℝ) * w y
  set b : ℝ := (1 / 3 : ℝ) * w y2
  set S : ℝ := a + b
  set p : ℝ := a / S
  have hNy : (0 : ℝ) < (Nvec y : ℝ) := Nat.cast_pos.mpr (hNpos y)
  have hNy2 : (0 : ℝ) < (Nvec y2 : ℝ) := Nat.cast_pos.mpr (hNpos y2)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by dsimp only [T]; push_cast; linarith only [hNy, hNy2]
  have hrhoD_pos : (0 : ℝ) < (rhoD : ℝ) := Nat.cast_pos.mpr hrhoD
  have hs1 : 0 < s_wt c1 := Nat.cast_pos.mpr (hspos c1)
  have hs2 : 0 < s_wt c2 := Nat.cast_pos.mpr (hspos c2)
  have hS_eq : S = (T : ℝ) / (3 * D) := by
    dsimp only [S, a, b, T]; rw [hw y, hw y2]; push_cast; field_simp [ne_of_gt hD]
  have hS_pos : 0 < S := by rw [hS_eq]; positivity
  have hp_eq : p = 2 * (Nvec y : ℝ) / (T : ℝ) := by
    dsimp only [p, a]; rw [hS_eq, hw y]; field_simp [ne_of_gt hD, ne_of_gt hT_pos]
  have h1mp_eq : 1 - p = (Nvec y2 : ℝ) / (T : ℝ) := by
    rw [hp_eq]; dsimp only [T]; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hS_rpow : S ^ (-(qNat : ℝ)) = (3 * D) ^ qNat / (T : ℝ) ^ qNat := by
    rw [hS_eq, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
  -- Evaluate the finite sum over `cj : Fin (2 * 3^k)`:
  have hsum_eval : ∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w (qNat : ℝ) ρ s_wt y cj * (s_wt cj) ^ 2 =
      S ^ (-(qNat : ℝ)) * |2 * p - 1| * (s_wt (if (1 / 2 : ℝ) ≤ p then c1 else c2)) ^ 2 +
      S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c1 * s_wt c2) := by
    unfold pfMix0Coef; dsimp only
    have hpt : ∀ cj : Fin (2 * 3 ^ k),
        ((if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-(qNat : ℝ)) * |2 * p - 1| else 0) +
          (if cj = c1 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) else 0) +
          (if cj = c2 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) else 0)) *
          (s_wt cj) ^ 2 =
        (if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-(qNat : ℝ)) * |2 * p - 1| * (s_wt cj) ^ 2 else 0) +
        (if cj = c1 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) * (s_wt cj) ^ 2 else 0) +
        (if cj = c2 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) * (s_wt cj) ^ 2 else 0) :=
      fun cj => by split_ifs <;> ring
    change ∑ cj : Fin (2 * 3 ^ k),
        ((if cj = (if (1 / 2 : ℝ) ≤ p then c1 else c2) then S ^ (-(qNat : ℝ)) * |2 * p - 1| else 0) +
          (if cj = c1 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c2 / (2 * s_wt c1)) else 0) +
          (if cj = c2 then S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * (s_wt c1 / (2 * s_wt c2)) else 0)) *
          (s_wt cj) ^ 2 = _
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hmid : (s_wt c2 / (2 * s_wt c1)) * (s_wt c1) ^ 2 + (s_wt c1 / (2 * s_wt c2)) * (s_wt c2) ^ 2 =
        s_wt c1 * s_wt c2 := by
      field_simp [ne_of_gt hs1, ne_of_gt hs2]; ring
    linear_combination S ^ (-(qNat : ℝ)) * (2 * min p (1 - p) * ρ) * hmid
  rw [hsum_eval, hS_rpow]
  unfold pfNatMix0Num; dsimp only
  change ((3 * D) ^ qNat / (T : ℝ) ^ qNat) * |2 * p - 1| * (s_wt (if (1 / 2 : ℝ) ≤ p then c1 else c2)) ^ 2 +
      ((3 * D) ^ qNat / (T : ℝ) ^ qNat) * (2 * min p (1 - p) * ρ) * (s_wt c1 * s_wt c2) =
    (3 * D) ^ qNat / ((rhoD : ℝ) * (T : ℝ) ^ (qNat + 1)) *
      ((if Nvec y2 ≤ 2 * Nvec y then
          (2 * Nvec y - Nvec y2) * rhoD * sVec c1 ^ 2 + 2 * Nvec y2 * rhoN * sVec c1 * sVec c2
        else
          (Nvec y2 - 2 * Nvec y) * rhoD * sVec c2 ^ 2 + 4 * Nvec y * rhoN * sVec c1 * sVec c2 : ℕ) : ℝ)
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hTp_ne : (T : ℝ) ^ qNat ≠ 0 := pow_ne_zero qNat hT_ne
  have hrhoD_ne : (rhoD : ℝ) ≠ 0 := ne_of_gt hrhoD_pos
  by_cases hle : Nvec y2 ≤ 2 * Nvec y
  · have hleR : (Nvec y2 : ℝ) ≤ 2 * (Nvec y : ℝ) := by exact_mod_cast hle
    have hp_ge : (1 / 2 : ℝ) ≤ p := by
      rw [hp_eq, le_div_iff₀ hT_pos]; dsimp only [T]; push_cast; linarith only [hleR]
    have habs : |2 * p - 1| = (2 * (Nvec y : ℝ) - (Nvec y2 : ℝ)) / (T : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hp_ge]), hp_eq]
      dsimp only [T]; push_cast; field_simp [hT_ne]; ring
    have hmin : min p (1 - p) = (Nvec y2 : ℝ) / (T : ℝ) := by
      rw [min_eq_right (by linarith only [hp_ge]), h1mp_eq]
    simp only [hle, hp_ge, ↓reduceIte, habs, hmin]
    have hsubR : (((2 * Nvec y - Nvec y2 : ℕ) : ℝ)) = 2 * (Nvec y : ℝ) - (Nvec y2 : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    push_cast
    rw [hsubR, pow_succ]
    dsimp only [ρ, s_wt]
    field_simp [hT_ne, hTp_ne, hrhoD_ne]
    ring
  · have hlt : 2 * Nvec y < Nvec y2 := Nat.lt_of_not_ge hle
    have hltR : 2 * (Nvec y : ℝ) < (Nvec y2 : ℝ) := by exact_mod_cast hlt
    have hp_lt : ¬ ((1 / 2 : ℝ) ≤ p) := by
      intro hge
      rw [hp_eq, le_div_iff₀ hT_pos] at hge
      dsimp only [T] at hge; push_cast at hge; linarith only [hge, hltR]
    have hp_lt' : p < 1 / 2 := lt_of_not_ge hp_lt
    have habs : |2 * p - 1| = ((Nvec y2 : ℝ) - 2 * (Nvec y : ℝ)) / (T : ℝ) := by
      rw [abs_of_neg (by linarith only [hp_lt']), hp_eq]
      dsimp only [T]; push_cast; field_simp [hT_ne]; ring
    have hmin : min p (1 - p) = 2 * (Nvec y : ℝ) / (T : ℝ) := by
      rw [min_eq_left (by linarith only [hp_lt']), hp_eq]
    simp only [hle, hp_lt, ↓reduceIte, habs, hmin]
    have hsubR : (((Nvec y2 - 2 * Nvec y : ℕ) : ℝ)) = (Nvec y2 : ℝ) - 2 * (Nvec y : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
    push_cast
    rw [hsubR, pow_succ]
    dsimp only [ρ, s_wt]
    field_simp [hT_ne, hTp_ne, hrhoD_ne]
    ring

/-- **Generic Pure-`ℕ` Certificate Bridge (`pfNatCertRow` → Real Sub-Eigenvector Inequality)**:
for ANY `k : ℕ`, ANY rational weight `w r = Nvec r / D` (`D > 0`), ANY integer `q = qNat`,
`ρ = rhoN / rhoD`, `θ = thetaN / thetaD`, and positive integer `sVec : Fin (2 * 3^k) → ℕ`:
if `∀ ci, pfNatCertRow k Nvec qNat rhoN rhoD thetaN thetaD sVec ci` holds, then `u c := (sVec c : ℝ)^2`
satisfies BOTH `0 < u ci - ∑ cj, P ci cj * u cj` AND
`∑ cj, M ci cj * u cj ≤ (thetaN / thetaD) * (u ci - ∑ cj, P ci cj * u cj)` for ALL `ci`! -/
theorem pf_subeigenvector_of_natCert {k : ℕ} {Nvec : Fin (3 ^ (k + 1)) → ℕ}
    {w : Fin (3 ^ (k + 1)) → ℝ} {D : ℝ} {qNat rhoN rhoD thetaN thetaD : ℕ}
    {sVec : Fin (2 * 3 ^ k) → ℕ}
    (hD : 0 < D) (hNpos : ∀ r, 0 < Nvec r) (hw : ∀ r, w r = (Nvec r : ℝ) / D)
    (hrhoD : 0 < rhoD) (hthetaD : 0 < thetaD) (hspos : ∀ c, 0 < sVec c)
    (hcert : ∀ ci : Fin (2 * 3 ^ k), pfNatCertRow k Nvec qNat rhoN rhoD thetaN thetaD sVec ci) :
    let s_wt : Fin (2 * 3 ^ k) → ℝ := fun c => (sVec c : ℝ)
    let u : Fin (2 * 3 ^ k) → ℝ := fun c => (s_wt c) ^ 2
    (∀ ci, 0 < u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj) ∧
    (∀ ci, ∑ cj : Fin (2 * 3 ^ k),
        pfTransMat k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt ci cj * u cj ≤
      ((thetaN : ℝ) / (thetaD : ℝ)) *
        (u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj)) := by
  intro s_wt u
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hrhoD_pos : (0 : ℝ) < (rhoD : ℝ) := Nat.cast_pos.mpr hrhoD
  have hthetaD_pos : (0 : ℝ) < (thetaD : ℝ) := Nat.cast_pos.mpr hthetaD
  have hrow : ∀ ci : Fin (2 * 3 ^ k),
      0 < u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj ∧
      ∑ cj : Fin (2 * 3 ^ k),
          pfTransMat k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt ci cj * u cj ≤
        ((thetaN : ℝ) / (thetaD : ℝ)) *
          (u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj) := by
    intro ci
    have hc := hcert ci
    unfold pfNatCertRow at hc
    dsimp only at hc
    set r := activeRes k ci
    have hNr_pos : (0 : ℝ) < (Nvec r : ℝ) := Nat.cast_pos.mpr (hNpos r)
    by_cases hr0 : r.val % 3 = 0
    · simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte] at hc
      obtain ⟨hret_lt, hu_lt, hineq⟩ := hc
      set ret := retRes0 k r
      set retC := chOf k ret
      have hself_sum : ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj =
          (w ret / (64 * w r)) * u retC := by
        unfold pfSelfMat; simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
        have hpt : ∀ cj : Fin (2 * 3 ^ k),
            (if cj = retC then w ret / (64 * w r) else 0) * u cj =
            if cj = retC then (w ret / (64 * w r)) * u cj else 0 := fun cj => by split_ifs <;> ring
        change ∑ cj : Fin (2 * 3 ^ k), (if cj = retC then w ret / (64 * w r) else 0) * u cj = _
        simp_rw [hpt]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdiff_eq : u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj =
          ((64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) / (64 * (Nvec r : ℝ)) := by
        rw [hself_sum, hw ret, hw r, Nat.cast_sub (le_of_lt hu_lt)]
        dsimp only [u, s_wt]; push_cast
        field_simp [hD_ne, ne_of_gt hNr_pos]
      have hdiff_pos : 0 < u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj := by
        rw [hdiff_eq]
        have hnum_pos : (0 : ℝ) < ((64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hu_lt)
        positivity
      refine ⟨hdiff_pos, ?_⟩
      -- Rewrite the LHS `∑ cj, pfTransMat ... ci cj * u cj`!
      set y0 := srcRes0 k r 0
      set y1 := srcRes0 k r 1
      set y2 := srcRes0 k r 2
      set T0 : ℕ := 2 * Nvec y0 + Nvec ⟨(2 * y0.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      set T1 : ℕ := 2 * Nvec y1 + Nvec ⟨(2 * y1.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      set T2 : ℕ := 2 * Nvec y2 + Nvec ⟨(2 * y2.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      set m0 : ℕ := pfNatMix0Num k Nvec rhoN rhoD sVec y0
      set m1 : ℕ := pfNatMix0Num k Nvec rhoN rhoD sVec y1
      set m2 : ℕ := pfNatMix0Num k Nvec rhoN rhoD sVec y2
      set delta : ℕ := 64 * Nvec r - Nvec ret
      set p : ℕ := qNat + 1
      have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by dsimp only [T0]; have := hNpos y0; omega)
      have hT1_pos : (0 : ℝ) < (T1 : ℝ) := Nat.cast_pos.mpr (by dsimp only [T1]; have := hNpos y1; omega)
      have hT2_pos : (0 : ℝ) < (T2 : ℝ) := Nat.cast_pos.mpr (by dsimp only [T2]; have := hNpos y2; omega)
      have hdelta_eq : (delta : ℝ) = 64 * (Nvec r : ℝ) - (Nvec ret : ℝ) := by
        dsimp only [delta]; rw [Nat.cast_sub (le_of_lt hret_lt)]; push_cast; rfl
      have hdelta_pos : (0 : ℝ) < (delta : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hret_lt)
      have hpref_eq : (1 - w ret / (64 * w r)) * ((9 / 8 : ℝ) / (w r - w ret / 64)) ^ (-(qNat : ℝ)) =
          (delta : ℝ) ^ p / (64 * (Nvec r : ℝ) * (72 : ℝ) ^ qNat * D ^ qNat) := by
        have h1m : 1 - w ret / (64 * w r) = (delta : ℝ) / (64 * (Nvec r : ℝ)) := by
          rw [hw ret, hw r, hdelta_eq]; field_simp [hD_ne, ne_of_gt hNr_pos]
        have hsc : (9 / 8 : ℝ) / (w r - w ret / 64) = (72 * D) / (delta : ℝ) := by
          rw [hw ret, hw r, hdelta_eq]
          have hne : (64 * (Nvec r : ℝ) - (Nvec ret : ℝ)) ≠ 0 := by rw [← hdelta_eq]; exact ne_of_gt hdelta_pos
          field_simp [hD_ne, hne]; ring
        rw [h1m, hsc, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, mul_pow,
          show p = qNat + 1 from rfl, pow_succ']
        field_simp [ne_of_gt hNr_pos, hD_ne]
      have hlhs_eq : ∑ cj : Fin (2 * 3 ^ k),
            pfTransMat k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt ci cj * u cj =
          ((delta : ℝ) ^ p * ((m0 : ℝ) * ((T1 : ℝ) * (T2 : ℝ)) ^ p +
            (m1 : ℝ) * ((T0 : ℝ) * (T2 : ℝ)) ^ p + (m2 : ℝ) * ((T0 : ℝ) * (T1 : ℝ)) ^ p)) /
          (64 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) * ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p) := by
        unfold pfTransMat; simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
        have hswap : ∑ cj : Fin (2 * 3 ^ k),
              ((1 - w ret / (64 * w r)) * ((9 / 8 : ℝ) / (w r - w ret / 64)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ t : Fin 3, pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj) * u cj =
            (1 - w ret / (64 * w r)) * ((9 / 8 : ℝ) / (w r - w ret / 64)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
              ∑ t : Fin 3, ∑ cj : Fin (2 * 3 ^ k),
                pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj * u cj := by
          calc _ = (1 - w ret / (64 * w r)) * ((9 / 8 : ℝ) / (w r - w ret / 64)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ cj : Fin (2 * 3 ^ k),
                  (∑ t : Fin 3, pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj) * u cj := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cj _ => by ring
            _ = _ := by
                congr 1
                have h1 : ∀ cj : Fin (2 * 3 ^ k),
                    (∑ t : Fin 3, pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj) * u cj =
                    ∑ t : Fin 3, pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj * u cj :=
                  fun cj => Finset.sum_mul _ _ _
                simp_rw [h1]; rw [Finset.sum_comm]
        change ∑ cj : Fin (2 * 3 ^ k),
              ((1 - w ret / (64 * w r)) * ((9 / 8 : ℝ) / (w r - w ret / 64)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ t : Fin 3, pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt (srcRes0 k r t) cj) * u cj = _
        rw [hswap, hpref_eq, Fin.sum_univ_three]
        change (delta : ℝ) ^ p / (64 * (Nvec r : ℝ) * (72 : ℝ) ^ qNat * D ^ qNat) * (1 / 3 : ℝ) *
            ((∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt y0 cj * (s_wt cj) ^ 2) +
             (∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt y1 cj * (s_wt cj) ^ 2) +
             (∑ cj : Fin (2 * 3 ^ k), pfMix0Coef k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt y2 cj * (s_wt cj) ^ 2)) = _
        rw [pfMix0Coef_sum_sq_eq_nat hD hNpos hw hrhoD hspos y0,
          pfMix0Coef_sum_sq_eq_nat hD hNpos hw hrhoD hspos y1,
          pfMix0Coef_sum_sq_eq_nat hD hNpos hw hrhoD hspos y2]
        have h72 : (72 : ℝ) ^ qNat = (3 : ℝ) ^ qNat * (24 : ℝ) ^ qNat := by
          rw [← mul_pow]; norm_num
        rw [mul_pow, h72]
        have hD_p : D ^ qNat ≠ 0 := pow_ne_zero qNat hD_ne
        have h3_p : (3 : ℝ) ^ qNat ≠ 0 := by positivity
        have h24_p : (24 : ℝ) ^ qNat ≠ 0 := by positivity
        have hT0p : (T0 : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hT0_pos)
        have hT1p : (T1 : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hT1_pos)
        have hT2p : (T2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hT2_pos)
        change (delta : ℝ) ^ p / (64 * (Nvec r : ℝ) * ((3 : ℝ) ^ qNat * (24 : ℝ) ^ qNat) * D ^ qNat) * (1 / 3 : ℝ) *
            ((3 : ℝ) ^ qNat * D ^ qNat / ((rhoD : ℝ) * (T0 : ℝ) ^ p) * (m0 : ℝ) +
             (3 : ℝ) ^ qNat * D ^ qNat / ((rhoD : ℝ) * (T1 : ℝ) ^ p) * (m1 : ℝ) +
             (3 : ℝ) ^ qNat * D ^ qNat / ((rhoD : ℝ) * (T2 : ℝ) ^ p) * (m2 : ℝ)) =
          ((delta : ℝ) ^ p * ((m0 : ℝ) * ((T1 : ℝ) * (T2 : ℝ)) ^ p +
            (m1 : ℝ) * ((T0 : ℝ) * (T2 : ℝ)) ^ p + (m2 : ℝ) * ((T0 : ℝ) * (T1 : ℝ)) ^ p)) /
          (64 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) * ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p)
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [ne_of_gt hNr_pos, hD_p, h3_p, h24_p, ne_of_gt hrhoD_pos, hT0p, hT1p, hT2p]
      rw [hlhs_eq, hdiff_eq]
      have hineqR : ((thetaD : ℝ) * (delta : ℝ) ^ p *
          ((m0 : ℝ) * ((T1 : ℝ) * (T2 : ℝ)) ^ p + (m1 : ℝ) * ((T0 : ℝ) * (T2 : ℝ)) ^ p +
            (m2 : ℝ) * ((T0 : ℝ) * (T1 : ℝ)) ^ p)) ≤
          (thetaN : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) * ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p *
            ((64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hineq
      have hden1 : (0 : ℝ) < 64 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) *
          ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p := by positivity
      have hden2 : (0 : ℝ) < (thetaD : ℝ) * (64 * (Nvec r : ℝ)) := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ hden1 hden2]
      have h1 : (delta : ℝ) ^ p * ((m0 : ℝ) * ((T1 : ℝ) * (T2 : ℝ)) ^ p +
            (m1 : ℝ) * ((T0 : ℝ) * (T2 : ℝ)) ^ p + (m2 : ℝ) * ((T0 : ℝ) * (T1 : ℝ)) ^ p) *
            ((thetaD : ℝ) * (64 * (Nvec r : ℝ))) =
          (64 * (Nvec r : ℝ)) * ((thetaD : ℝ) * (delta : ℝ) ^ p *
            ((m0 : ℝ) * ((T1 : ℝ) * (T2 : ℝ)) ^ p + (m1 : ℝ) * ((T0 : ℝ) * (T2 : ℝ)) ^ p +
              (m2 : ℝ) * ((T0 : ℝ) * (T1 : ℝ)) ^ p)) := by ring
      have h2 : (thetaN : ℝ) * ((64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) *
            (64 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) * ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p) =
          (64 * (Nvec r : ℝ)) * ((thetaN : ℝ) * (24 : ℝ) ^ qNat * 3 * (rhoD : ℝ) *
            ((T0 : ℝ) * (T1 : ℝ) * (T2 : ℝ)) ^ p *
            ((64 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hineqR (by positivity)
    · -- Case `r ≡ 2 (mod 3)`:
      simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte] at hc
      obtain ⟨hret_lt, hu_lt, hineq⟩ := hc
      set ret := retRes2 k r
      set retC := chOf k ret
      have hself_sum : ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj =
          (w ret / (16 * w r)) * u retC := by
        unfold pfSelfMat; simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
        have hpt : ∀ cj : Fin (2 * 3 ^ k),
            (if cj = retC then w ret / (16 * w r) else 0) * u cj =
            if cj = retC then (w ret / (16 * w r)) * u cj else 0 := fun cj => by split_ifs <;> ring
        change ∑ cj : Fin (2 * 3 ^ k), (if cj = retC then w ret / (16 * w r) else 0) * u cj = _
        simp_rw [hpt]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdiff_eq : u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj =
          ((16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) / (16 * (Nvec r : ℝ)) := by
        rw [hself_sum, hw ret, hw r, Nat.cast_sub (le_of_lt hu_lt)]
        dsimp only [u, s_wt]; push_cast
        field_simp [hD_ne, ne_of_gt hNr_pos]
      have hdiff_pos : 0 < u ci - ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * u cj := by
        rw [hdiff_eq]
        have hnum_pos : (0 : ℝ) < ((16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hu_lt)
        positivity
      refine ⟨hdiff_pos, ?_⟩
      set y0 := srcRes2 k r 0
      set y1 := srcRes2 k r 1
      set y2 := srcRes2 k r 2
      set N0 : ℕ := Nvec y0
      set N1 : ℕ := Nvec y1
      set N2 : ℕ := Nvec y2
      set c0 := chOf k y0
      set c1 := chOf k y1
      set c2 := chOf k y2
      set delta : ℕ := 16 * Nvec r - Nvec ret
      have hN0_pos : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr (hNpos y0)
      have hN1_pos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr (hNpos y1)
      have hN2_pos : (0 : ℝ) < (N2 : ℝ) := Nat.cast_pos.mpr (hNpos y2)
      have hdelta_eq : (delta : ℝ) = 16 * (Nvec r : ℝ) - (Nvec ret : ℝ) := by
        dsimp only [delta]; rw [Nat.cast_sub (le_of_lt hret_lt)]; push_cast; rfl
      have hdelta_pos : (0 : ℝ) < (delta : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hret_lt)
      have hpref_eq : (1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) =
          (delta : ℝ) ^ (qNat + 1) / (16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * D ^ qNat) := by
        have h1m : 1 - w ret / (16 * w r) = (delta : ℝ) / (16 * (Nvec r : ℝ)) := by
          rw [hw ret, hw r, hdelta_eq]; field_simp [hD_ne, ne_of_gt hNr_pos]
        have hsc : (3 / 2 : ℝ) / (w r - w ret / 16) = (24 * D) / (delta : ℝ) := by
          rw [hw ret, hw r, hdelta_eq]
          have hne : (16 * (Nvec r : ℝ) - (Nvec ret : ℝ)) ≠ 0 := by rw [← hdelta_eq]; exact ne_of_gt hdelta_pos
          field_simp [hD_ne, hne]; ring
        rw [h1m, hsc, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, mul_pow, pow_succ']
        field_simp [ne_of_gt hNr_pos, hD_ne]
      have hlhs_eq : ∑ cj : Fin (2 * 3 ^ k),
            pfTransMat k w (qNat : ℝ) ((rhoN : ℝ) / (rhoD : ℝ)) s_wt ci cj * u cj =
          ((delta : ℝ) ^ (qNat + 1) *
            ((sVec c0 : ℝ) ^ 2 * ((N1 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c1 : ℝ) ^ 2 * ((N0 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c2 : ℝ) ^ 2 * ((N0 : ℝ) * (N1 : ℝ)) ^ qNat)) /
          (16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * ((N0 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) ^ qNat) := by
        unfold pfTransMat; simp only [show activeRes k ci = r from rfl, hr0, ↓reduceIte]
        have hswap : ∑ cj : Fin (2 * 3 ^ k),
              ((1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) else 0) * u cj =
            (1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
              ∑ t : Fin 3, (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) * u (chOf k (srcRes2 k r t)) := by
          calc _ = (1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ cj : Fin (2 * 3 ^ k),
                  (∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) else 0) * u cj := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cj _ => by ring
            _ = (1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ cj : Fin (2 * 3 ^ k),
                  ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) * u cj else 0 := by
                congr 1; refine Finset.sum_congr rfl fun cj _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
            _ = (1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ t : Fin 3, ∑ cj : Fin (2 * 3 ^ k),
                  if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) * u cj else 0 := by
                rw [Finset.sum_comm]
            _ = _ := by
                congr 1; refine Finset.sum_congr rfl fun t _ => by
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change ∑ cj : Fin (2 * 3 ^ k),
              ((1 - w ret / (16 * w r)) * ((3 / 2 : ℝ) / (w r - w ret / 16)) ^ (-(qNat : ℝ)) * (1 / 3 : ℝ) *
                ∑ t : Fin 3, if cj = chOf k (srcRes2 k r t) then (w (srcRes2 k r t)) ^ (-(qNat : ℝ)) else 0) * u cj = _
        rw [hswap, hpref_eq, Fin.sum_univ_three]
        have hwrpow : ∀ y : Fin (3 ^ (k + 1)), (w y) ^ (-(qNat : ℝ)) = D ^ qNat / (Nvec y : ℝ) ^ qNat := fun y => by
          rw [hw y, Real.rpow_neg (by have := Nat.cast_pos (α := ℝ).mpr (hNpos y); positivity),
            Real.rpow_natCast, div_pow, inv_div]
        change (delta : ℝ) ^ (qNat + 1) / (16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * D ^ qNat) * (1 / 3 : ℝ) *
            ((w y0) ^ (-(qNat : ℝ)) * (sVec c0 : ℝ) ^ 2 +
             (w y1) ^ (-(qNat : ℝ)) * (sVec c1 : ℝ) ^ 2 +
             (w y2) ^ (-(qNat : ℝ)) * (sVec c2 : ℝ) ^ 2) = _
        rw [hwrpow y0, hwrpow y1, hwrpow y2]
        have hD_p : D ^ qNat ≠ 0 := pow_ne_zero qNat hD_ne
        have h24_p : (24 : ℝ) ^ qNat ≠ 0 := by positivity
        have hN0p : (N0 : ℝ) ^ qNat ≠ 0 := pow_ne_zero qNat (ne_of_gt hN0_pos)
        have hN1p : (N1 : ℝ) ^ qNat ≠ 0 := pow_ne_zero qNat (ne_of_gt hN1_pos)
        have hN2p : (N2 : ℝ) ^ qNat ≠ 0 := pow_ne_zero qNat (ne_of_gt hN2_pos)
        change (delta : ℝ) ^ (qNat + 1) / (16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * D ^ qNat) * (1 / 3 : ℝ) *
            (D ^ qNat / (N0 : ℝ) ^ qNat * (sVec c0 : ℝ) ^ 2 +
             D ^ qNat / (N1 : ℝ) ^ qNat * (sVec c1 : ℝ) ^ 2 +
             D ^ qNat / (N2 : ℝ) ^ qNat * (sVec c2 : ℝ) ^ 2) = _
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [ne_of_gt hNr_pos, hD_p, h24_p, hN0p, hN1p, hN2p]
      rw [hlhs_eq, hdiff_eq]
      have hineqR : ((thetaD : ℝ) * (delta : ℝ) ^ (qNat + 1) *
          ((sVec c0 : ℝ) ^ 2 * ((N1 : ℝ) * (N2 : ℝ)) ^ qNat +
           (sVec c1 : ℝ) ^ 2 * ((N0 : ℝ) * (N2 : ℝ)) ^ qNat +
           (sVec c2 : ℝ) ^ 2 * ((N0 : ℝ) * (N1 : ℝ)) ^ qNat)) ≤
          (thetaN : ℝ) * (24 : ℝ) ^ qNat * 3 * ((N0 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) ^ qNat *
            ((16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hineq
      have hden1 : (0 : ℝ) < 16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 *
          ((N0 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) ^ qNat := by positivity
      have hden2 : (0 : ℝ) < (thetaD : ℝ) * (16 * (Nvec r : ℝ)) := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ hden1 hden2]
      have h1 : (delta : ℝ) ^ (qNat + 1) *
            ((sVec c0 : ℝ) ^ 2 * ((N1 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c1 : ℝ) ^ 2 * ((N0 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c2 : ℝ) ^ 2 * ((N0 : ℝ) * (N1 : ℝ)) ^ qNat) *
            ((thetaD : ℝ) * (16 * (Nvec r : ℝ))) =
          (16 * (Nvec r : ℝ)) * ((thetaD : ℝ) * (delta : ℝ) ^ (qNat + 1) *
            ((sVec c0 : ℝ) ^ 2 * ((N1 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c1 : ℝ) ^ 2 * ((N0 : ℝ) * (N2 : ℝ)) ^ qNat +
             (sVec c2 : ℝ) ^ 2 * ((N0 : ℝ) * (N1 : ℝ)) ^ qNat)) := by ring
      have h2 : (thetaN : ℝ) * ((16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ) *
            (16 * (Nvec r : ℝ) * (24 : ℝ) ^ qNat * 3 * ((N0 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) ^ qNat) =
          (16 * (Nvec r : ℝ)) * ((thetaN : ℝ) * (24 : ℝ) ^ qNat * 3 *
            ((N0 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) ^ qNat *
            ((16 * Nvec r * (sVec ci) ^ 2 - Nvec ret * (sVec retC) ^ 2 : ℕ) : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hineqR (by positivity)
  exact ⟨fun ci => (hrow ci).1, fun ci => (hrow ci).2⟩

/-! ### Explicit Pure-Kernel Certified Rational Sub-Eigenvectors (`mod 3`, `mod 9`, `mod 27`; `q = 1, 2`) -/

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 3` (`2` channels), `q = 1`, `ρ = 51 / 100`. -/
def certS_mod3_q1 (ci : Fin (2 * 3 ^ 0)) : ℕ :=
  match ci.val with
  | 0 => 1000
  | _ => 1345

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 3` (`2` channels), `q = 2`, `ρ = 7 / 100`. -/
def certS_mod3_q2 (ci : Fin (2 * 3 ^ 0)) : ℕ :=
  match ci.val with
  | 0 => 1000
  | _ => 2198

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 9` (`6` channels), `q = 1`, `ρ = 65 / 100`. -/
def certS_mod9_q1 (ci : Fin (2 * 3 ^ 1)) : ℕ :=
  match ci.val with
  | 0 => 1102
  | 1 => 1161
  | 2 => 1000
  | 3 => 1157
  | 4 => 1171
  | _ => 1469

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 9` (`6` channels), `q = 2`, `ρ = 28 / 100`. -/
def certS_mod9_q2 (ci : Fin (2 * 3 ^ 1)) : ℕ :=
  match ci.val with
  | 0 => 1265
  | 1 => 1423
  | 2 => 1000
  | 3 => 1413
  | 4 => 1444
  | _ => 2684

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 27` (`18` channels), `q = 1`, `ρ = 73 / 100`. -/
def certS_mod27_q1 (ci : Fin (2 * 3 ^ 2)) : ℕ :=
  match ci.val with
  | 0 => 1094
  | 1 => 1208
  | 2 => 1037
  | 3 => 1064
  | 4 => 1253
  | 5 => 1219
  | 6 => 1038
  | 7 => 1093
  | 8 => 1136
  | 9 => 1167
  | 10 => 1067
  | 11 => 1204
  | 12 => 1185
  | 13 => 1194
  | 14 => 1000
  | 15 => 1218
  | 16 => 1164
  | _ => 1510

/-- Certified positive `s`-vector (`u_i = s_i^2`) for `mod 27` (`18` channels), `q = 2`, `ρ = 43 / 100`. -/
def certS_mod27_q2 (ci : Fin (2 * 3 ^ 2)) : ℕ :=
  match ci.val with
  | 0 => 1261
  | 1 => 1603
  | 2 => 1118
  | 3 => 1177
  | 4 => 1751
  | 5 => 1638
  | 6 => 1122
  | 7 => 1268
  | 8 => 1398
  | 9 => 1484
  | 10 => 1192
  | 11 => 1604
  | 12 => 1528
  | 13 => 1571
  | 14 => 1000
  | 15 => 1631
  | 16 => 1472
  | _ => 2926

/-- Pure-kernel certificate: `mod 3` (`2`-channel) contracts at `q = 1, ρ = 51 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod3_q1 :
    ∀ ci : Fin (2 * 3 ^ 0), pfNatCertRow 0 taoDensity2Num 1 51 100 999 1000 certS_mod3_q1 ci := by
  decide

/-- Pure-kernel certificate: `mod 3` (`2`-channel) contracts at `q = 2, ρ = 7 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod3_q2 :
    ∀ ci : Fin (2 * 3 ^ 0), pfNatCertRow 0 taoDensity2Num 2 7 100 999 1000 certS_mod3_q2 ci := by
  decide

/-- Pure-kernel certificate: `mod 9` (`6`-channel) contracts at `q = 1, ρ = 65 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod9_q1 :
    ∀ ci : Fin (2 * 3 ^ 1), pfNatCertRow 1 taoDensity3Num 1 65 100 999 1000 certS_mod9_q1 ci := by
  decide

/-- Pure-kernel certificate: `mod 9` (`6`-channel) contracts at `q = 2, ρ = 28 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod9_q2 :
    ∀ ci : Fin (2 * 3 ^ 1), pfNatCertRow 1 taoDensity3Num 2 28 100 999 1000 certS_mod9_q2 ci := by
  decide

/-- Pure-kernel certificate: `mod 27` (`18`-channel) contracts at `q = 1, ρ = 73 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod27_q1 :
    ∀ ci : Fin (2 * 3 ^ 2), pfNatCertRow 2 taoDensity4Num 1 73 100 999 1000 certS_mod27_q1 ci := by
  decide

/-- Pure-kernel certificate: `mod 27` (`18`-channel) contracts at `q = 2, ρ = 43 / 100, θ = 999 / 1000`! -/
theorem pfCert_mod27_q2 :
    ∀ ci : Fin (2 * 3 ^ 2), pfNatCertRow 2 taoDensity4Num 2 43 100 999 1000 certS_mod27_q2 ci := by
  decide

/-- Exact unsplit `q = 2` critical threshold `ρ_crit(2) = -40505 / 201586 < 0` (proving the
unsplit method fails even at `ρ = 0`, whereas `mod 3, 9, 27` lift it strictly above `0`!). -/
theorem rhoCrit_two_eq :
    rhoCrit 2 = -(40505 / 201586 : ℝ) ∧ rhoCrit 2 < 0 := by
  have hval : rhoCrit 2 = -(40505 / 201586 : ℝ) := by
    unfold rhoCrit taoW01 taoW2; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Strict Monotonic Threshold Elevation (`unsplit → mod 3 → mod 9 → mod 27`) at `q = 1` and `q = 2`**:
certifies strictly positive Perron–Frobenius contraction sub-eigenvectors (`θ = 999 / 1000 < 1`)
along the strict ladders:
- `q = 1`: `rhoCrit 1 = 239 / 770 < 51 / 100 (mod 3) < 65 / 100 (mod 9) < 73 / 100 (mod 27)`,
- `q = 2`: `rhoCrit 2 = -40505 / 201586 < 0 < 7 / 100 (mod 3) < 28 / 100 (mod 9) < 43 / 100 (mod 27)`! -/
theorem pf_tower_strict_threshold_elevation :
    (rhoCrit 1 < 51 / 100 ∧ (51 / 100 : ℝ) < 65 / 100 ∧ (65 / 100 : ℝ) < 73 / 100) ∧
    (rhoCrit 2 < 0 ∧ (0 : ℝ) < 7 / 100 ∧ (7 / 100 : ℝ) < 28 / 100 ∧ (28 / 100 : ℝ) < 43 / 100) ∧
    -- Certified `q = 1` contraction at `mod 3 (51/100)`, `mod 9 (65/100)`, `mod 27 (73/100)`:
    (∃ u3 : Fin (2 * 3 ^ 0) → ℝ, (∀ i, 0 < u3 i) ∧
      ∀ ci, ∑ cj, pfTransMat 0 (taoDensity 2) 1 (51 / 100) (fun c => (certS_mod3_q1 c : ℝ)) ci cj * u3 cj ≤
        (999 / 1000 : ℝ) * (u3 ci - ∑ cj, pfSelfMat 0 (taoDensity 2) ci cj * u3 cj)) ∧
    (∃ u9 : Fin (2 * 3 ^ 1) → ℝ, (∀ i, 0 < u9 i) ∧
      ∀ ci, ∑ cj, pfTransMat 1 (taoDensity 3) 1 (65 / 100) (fun c => (certS_mod9_q1 c : ℝ)) ci cj * u9 cj ≤
        (999 / 1000 : ℝ) * (u9 ci - ∑ cj, pfSelfMat 1 (taoDensity 3) ci cj * u9 cj)) ∧
    (∃ u27 : Fin (2 * 3 ^ 2) → ℝ, (∀ i, 0 < u27 i) ∧
      ∀ ci, ∑ cj, pfTransMat 2 (taoDensity 4) 1 (73 / 100) (fun c => (certS_mod27_q1 c : ℝ)) ci cj * u27 cj ≤
        (999 / 1000 : ℝ) * (u27 ci - ∑ cj, pfSelfMat 2 (taoDensity 4) ci cj * u27 cj)) ∧
    -- Certified `q = 2` contraction at `mod 3 (7/100)`, `mod 9 (28/100)`, `mod 27 (43/100)`:
    (∃ u3 : Fin (2 * 3 ^ 0) → ℝ, (∀ i, 0 < u3 i) ∧
      ∀ ci, ∑ cj, pfTransMat 0 (taoDensity 2) 2 (7 / 100) (fun c => (certS_mod3_q2 c : ℝ)) ci cj * u3 cj ≤
        (999 / 1000 : ℝ) * (u3 ci - ∑ cj, pfSelfMat 0 (taoDensity 2) ci cj * u3 cj)) ∧
    (∃ u9 : Fin (2 * 3 ^ 1) → ℝ, (∀ i, 0 < u9 i) ∧
      ∀ ci, ∑ cj, pfTransMat 1 (taoDensity 3) 2 (28 / 100) (fun c => (certS_mod9_q2 c : ℝ)) ci cj * u9 cj ≤
        (999 / 1000 : ℝ) * (u9 ci - ∑ cj, pfSelfMat 1 (taoDensity 3) ci cj * u9 cj)) ∧
    (∃ u27 : Fin (2 * 3 ^ 2) → ℝ, (∀ i, 0 < u27 i) ∧
      ∀ ci, ∑ cj, pfTransMat 2 (taoDensity 4) 2 (43 / 100) (fun c => (certS_mod27_q2 c : ℝ)) ci cj * u27 cj ≤
        (999 / 1000 : ℝ) * (u27 ci - ∑ cj, pfSelfMat 2 (taoDensity 4) ci cj * u27 cj)) := by
  have hN2 : ∀ r : Fin (3 ^ 1), 0 < taoDensity2Num r := by decide
  have hN3 : ∀ r : Fin (3 ^ 2), 0 < taoDensity3Num r := by decide
  have hN4 : ∀ r : Fin (3 ^ 3), 0 < taoDensity4Num r := by decide
  have hs3_1 : ∀ c : Fin (2 * 3 ^ 0), 0 < certS_mod3_q1 c := by decide
  have hs3_2 : ∀ c : Fin (2 * 3 ^ 0), 0 < certS_mod3_q2 c := by decide
  have hs9_1 : ∀ c : Fin (2 * 3 ^ 1), 0 < certS_mod9_q1 c := by decide
  have hs9_2 : ∀ c : Fin (2 * 3 ^ 1), 0 < certS_mod9_q2 c := by decide
  have hs27_1 : ∀ c : Fin (2 * 3 ^ 2), 0 < certS_mod27_q1 c := by decide
  have hs27_2 : ∀ c : Fin (2 * 3 ^ 2), 0 < certS_mod27_q2 c := by decide
  have h3_1 := pf_subeigenvector_of_natCert (k := 0) (D := 7) (by norm_num) hN2 taoDensity_two_exact
    (by decide) (by decide) hs3_1 pfCert_mod3_q1
  have h3_2 := pf_subeigenvector_of_natCert (k := 0) (D := 7) (by norm_num) hN2 taoDensity_two_exact
    (by decide) (by decide) hs3_2 pfCert_mod3_q2
  have h9_1 := pf_subeigenvector_of_natCert (k := 1) (D := 9709) (by norm_num) hN3 taoDensity_three_exact
    (by decide) (by decide) hs9_1 pfCert_mod9_q1
  have h9_2 := pf_subeigenvector_of_natCert (k := 1) (D := 9709) (by norm_num) hN3 taoDensity_three_exact
    (by decide) (by decide) hs9_2 pfCert_mod9_q2
  have h27_1 := pf_subeigenvector_of_natCert (k := 2) (D := 222399981598543) (by norm_num) hN4
    taoDensity_four_exact (by decide) (by decide) hs27_1 pfCert_mod27_q1
  have h27_2 := pf_subeigenvector_of_natCert (k := 2) (D := 222399981598543) (by norm_num) hN4
    taoDensity_four_exact (by decide) (by decide) hs27_2 pfCert_mod27_q2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [rhoCrit_one]; norm_num, by norm_num, by norm_num⟩
  · refine ⟨rhoCrit_two_eq.2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨fun c => (certS_mod3_q1 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs3_1 c); positivity,
      by simpa using h3_1.2⟩
  · exact ⟨fun c => (certS_mod9_q1 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs9_1 c); positivity,
      by simpa using h9_1.2⟩
  · exact ⟨fun c => (certS_mod27_q1 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs27_1 c); positivity,
      by simpa using h27_1.2⟩
  · exact ⟨fun c => (certS_mod3_q2 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs3_2 c); positivity,
      by simpa using h3_2.2⟩
  · exact ⟨fun c => (certS_mod9_q2 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs9_2 c); positivity,
      by simpa using h9_2.2⟩
  · exact ⟨fun c => (certS_mod27_q2 c : ℝ) ^ 2, fun c => by have := Nat.cast_pos (α := ℝ).mpr (hs27_2 c); positivity,
      by simpa using h27_2.2⟩

/-! ### Direct Wall-1 Closure Theorems from Coupled `mod 3^(k + 1)` Decoupling -/

/-- Canonical shifted density `h_{k + 2 + m}` viewed on `Fin (3 ^ (k + 1 + m))`. -/
noncomputable def taoDensityShifted (k m : ℕ) (i : Fin (3 ^ (k + 1 + m))) : ℝ :=
  taoDensity (k + 2 + m) ⟨i.val, by rw [show k + 2 + m - 1 = k + 1 + m by omega]; exact i.isLt⟩

theorem taoDensityShifted_pos (k m : ℕ) (i : Fin (3 ^ (k + 1 + m))) :
    0 < taoDensityShifted k m i :=
  taoDensity_pos (by omega : 1 ≤ k + 2 + m) _

theorem taoDensityShifted_succ (k m : ℕ) (i : Fin (3 ^ (k + 1 + (m + 1)))) :
    taoDensityShifted k (m + 1) i =
      taoK2Step (taoDensityShifted k m)
        ⟨i.val, by rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega]; exact i.isLt⟩ := by
  unfold taoDensityShifted
  have hK2 := congrFun (taoK2Step_taoDensity (k + 1 + m))
    ⟨i.val, by have hi := i.isLt; rw [show k + 1 + m + 1 - 1 + 1 = k + 1 + (m + 1) by omega]; exact hi⟩
  have hfeq : (fun j : Fin (3 ^ (k + 1 + m)) =>
      taoDensity (k + 2 + m) ⟨j.val, by rw [show k + 2 + m - 1 = k + 1 + m by omega]; exact j.isLt⟩) =
      taoDensity (k + 1 + m + 1) := by
    funext j
    exact taoDensity_eq_cast (by omega : k + 2 + m = k + 1 + m + 1) _
  rw [hfeq, hK2]
  exact taoDensity_eq_cast (by omega : k + 2 + (m + 1) = k + 1 + m + 2) _

theorem taoDensityShifted_one_collapse (k m : ℕ) (q : ℝ) (r : Fin (3 ^ (k + 1))) (hr : r.val % 3 = 1) :
    avgModPow (k + 1) r (fun y => (strippedModPow (taoDensity (k + 2)) (taoDensityShifted k m) y) ^ (-q)) =
      avgModPow (k + 1) ⟨(4 * r.val + 2) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (fun y => (strippedModPow (taoDensity (k + 2)) (taoDensityShifted k m) y) ^ (-q)) := by
  let f0 : Fin (3 ^ (k + m)) → ℝ := fun j =>
    taoDensity (k + m + 1) ⟨j.val, by rw [show k + m + 1 - 1 = k + m by omega]; exact j.isLt⟩
  have hfeq : taoDensityShifted k m = fun i : Fin (3 ^ (k + 1 + m)) =>
      taoK2Step f0 ⟨i.val, by rw [show k + m + 1 = k + 1 + m by omega]; exact i.isLt⟩ := by
    funext i
    unfold taoDensityShifted
    have hK2 := congrFun (taoK2Step_taoDensity (k + m))
      ⟨i.val, by have hi := i.isLt; rw [show k + m + 1 - 1 + 1 = k + 1 + m by omega]; exact hi⟩
    have hf0_eq : f0 = taoDensity (k + m + 1) := by funext j; rfl
    rw [hf0_eq, hK2]
    exact taoDensity_eq_cast (by omega : k + 2 + m = k + m + 2) _
  have hcoll := avgModPow_one_collapse (admissibleWeight_taoDensity k) f0 (fun t => t ^ (-q)) hr
  rw [hfeq]
  exact hcoll

theorem taoHaarAvg_taoDensityShifted_eq (k m : ℕ) (q : ℝ) :
    taoHaarAvg (fun i => (taoDensityShifted k m i) ^ (-q)) =
      taoHaarAvg (fun i => (taoDensity (k + 2 + m) i) ^ (-q)) := by
  unfold taoDensityShifted taoHaarAvg
  have hdim : k + 2 + m - 1 = k + 1 + m := by omega
  let e : Fin (3 ^ (k + 1 + m)) ≃ Fin (3 ^ (k + 2 + m - 1)) :=
    { toFun := fun i => ⟨i.val, by rw [hdim]; exact i.isLt⟩
      invFun := fun i => ⟨i.val, by rw [← hdim]; exact i.isLt⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  rw [show ((3 ^ (k + 2 + m - 1) : ℕ) : ℝ) = ((3 ^ (k + 1 + m) : ℕ) : ℝ) by rw [hdim]]
  congr 1
  exact Equiv.sum_comp e (fun i => (taoDensity (k + 2 + m) i) ^ (-q))

/-- **Master Coupled `mod 3^(k + 1)` Perron–Frobenius Wall-1 Closure Theorem**:
at ANY modulus `3^(k + 1)` (`k : ℕ`), for ANY `q > 0`, `ρ ≥ 0`, `0 ≤ θ < 1`, `M_cut ≥ 0`, and
positive `s_wt : Fin (2 * 3^k) → ℝ` certifying `M u ≤ θ (u - P u)` (`u_c = (s_wt c)^2`):
if every large-moment level `m : ℕ` (`M_cut ≤ E[h_{k + 2 + m}^(-q)]`) satisfies uniform channel-wise
`T_{2y+1}` decoupling `∀ r : Fin (3^(k + 1)), rhoRawModPow k r s_m q ≤ ρ` on
`s_m := strippedModPow (taoDensity (k + 2)) (taoDensityShifted k m)`, then
`∃ B > 0, ∀ n ≥ 1, E[h_n^(-q)] ≤ B` unconditionally! -/
theorem wall1_closure_of_mod3Pow_pf {k : ℕ} {q ρ θ M_cut : ℝ} {s_wt : Fin (2 * 3 ^ k) → ℝ}
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M_cut)
    (hs_wt : ∀ c, 0 < s_wt c)
    (hd_pos : ∀ ci, 0 < (s_wt ci) ^ 2 -
      ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k (taoDensity (k + 2)) ci cj * (s_wt cj) ^ 2)
    (hsub : ∀ ci, ∑ cj : Fin (2 * 3 ^ k),
        pfTransMat k (taoDensity (k + 2)) q ρ s_wt ci cj * (s_wt cj) ^ 2 ≤
      θ * ((s_wt ci) ^ 2 -
        ∑ cj : Fin (2 * 3 ^ k), pfSelfMat k (taoDensity (k + 2)) ci cj * (s_wt cj) ^ 2))
    (hrho : ∀ m : ℕ,
      M_cut ≤ taoHaarAvg (fun i => (taoDensity (k + 2 + m) i) ^ (-q)) →
      ∀ r : Fin (3 ^ (k + 1)),
        rhoRawModPow k r (strippedModPow (taoDensity (k + 2)) (taoDensityShifted k m)) q ≤ ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-q)) ≤ B := by
  have hNe : NeZero (2 * 3 ^ k) := ⟨by positivity⟩
  set w := taoDensity (k + 2)
  have hw := admissibleWeight_taoDensity k
  let v : ℕ → Fin (2 * 3 ^ k) → ℝ := fun m ci =>
    avgModPow (k + 1) (activeRes k ci)
      (fun y => (strippedModPow w (taoDensityShifted k m) y) ^ (-q))
  have hv_nn : ∀ m ci, 0 ≤ v m ci := fun m ci => by
    dsimp only [v]; unfold avgModPow taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (le_of_lt (strippedModPow_pos hw.pos (taoDensityShifted_pos k m) _)) _)
  -- Upper bound on `v (m + 1) ci` when `E[h_{k + 2 + m}^(-q)] ≤ M_cut`:
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (3 ^ (k + 1)) => (w r) ^ q)
  have hW_pos : 0 < W_max :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (hw.pos ⟨0, Nat.pow_pos (by decide)⟩) q)
      (Finset.le_sup' (fun r : Fin (3 ^ (k + 1)) => (w r) ^ q) (Finset.mem_univ _))
  set Z2 : ℝ := taoW01 q + taoW2 q
  have hZ2_pos : 0 < Z2 := add_pos (taoW01_pos q) (taoW2_pos q)
  set K_small : ℝ := ((3 ^ (k + 1) : ℕ) : ℝ) * W_max * Z2 * M_cut
  have hK_nn : 0 ≤ K_small := by positivity
  have hstep : ∀ m : ℕ,
      (∀ ci, v (m + 1) ci ≤
        (∑ cj : Fin (2 * 3 ^ k), pfSelfMat k w ci cj * v (m + 1) cj) +
        (∑ cj : Fin (2 * 3 ^ k), pfTransMat k w q ρ s_wt ci cj * v m cj)) ∨
      (∀ ci, v (m + 1) ci ≤ K_small) := by
    intro m
    by_cases hge : M_cut ≤ taoHaarAvg (fun i => (taoDensity (k + 2 + m) i) ^ (-q))
    · left
      have hbd := mod3Pow_renewal_step_matrix_bound (k := k) (m := m) (w := w) (q := q) (ρ := ρ)
        (s_wt := s_wt) (f := taoDensityShifted k m) hw hq hρ hs_wt (taoDensityShifted_pos k m)
        (taoDensityShifted_one_collapse k m q) (hrho m hge)
      have hsucc : (fun i : Fin (3 ^ (k + 1 + (m + 1))) =>
          taoK2Step (taoDensityShifted k m)
            ⟨i.val, by rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega]; exact i.isLt⟩) =
          taoDensityShifted k (m + 1) := by
        funext i; exact (taoDensityShifted_succ k m i).symm
      intro ci
      have hci := hbd ci
      dsimp only at hci
      rw [hsucc] at hci
      exact hci
    · right
      have hlt : taoHaarAvg (fun i => (taoDensityShifted k m i) ^ (-q)) ≤ M_cut := by
        rw [taoHaarAvg_taoDensityShifted_eq k m q]
        exact le_of_not_ge hge
      have hK2_le : taoHaarAvg (fun i => (taoDensityShifted k (m + 1) i) ^ (-q)) ≤ Z2 * M_cut := by
        have hstep1 := taoK2Step_rpow_neg_le_mix0_and_self (taoDensityShifted_pos k m) hq
        have hmix := taoHaarAvg_mix0_rpow_neg_le (taoDensityShifted_pos k m) hq
        have hZstep : taoHaarAvg (fun i => (taoK2Step (taoDensityShifted k m) i) ^ (-q)) ≤
            Z2 * taoHaarAvg (fun i => (taoDensityShifted k m i) ^ (-q)) := by
          dsimp only [Z2]
          have hw01 := le_of_lt (taoW01_pos q)
          nlinarith only [hstep1, hmix, hw01]
        have hEq : taoHaarAvg (fun i => (taoDensityShifted k (m + 1) i) ^ (-q)) =
            taoHaarAvg (fun i => (taoK2Step (taoDensityShifted k m) i) ^ (-q)) := by
          unfold taoHaarAvg
          have hdim : k + 1 + m + 1 = k + 1 + (m + 1) := by omega
          let e : Fin (3 ^ (k + 1 + (m + 1))) ≃ Fin (3 ^ (k + 1 + m + 1)) :=
            { toFun := fun i => ⟨i.val, by rw [hdim]; exact i.isLt⟩
              invFun := fun i => ⟨i.val, by rw [← hdim]; exact i.isLt⟩
              left_inv := fun _ => Fin.ext rfl
              right_inv := fun _ => Fin.ext rfl }
          rw [show ((3 ^ (k + 1 + m + 1) : ℕ) : ℝ) = ((3 ^ (k + 1 + (m + 1)) : ℕ) : ℝ) by rw [hdim]]
          congr 1
          have hcomp := Equiv.sum_comp e (fun i => (taoK2Step (taoDensityShifted k m) i) ^ (-q))
          rw [← hcomp]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          rw [taoDensityShifted_succ k m i]; rfl
        rw [hEq]
        exact hZstep.trans (mul_le_mul_of_nonneg_left hlt (le_of_lt hZ2_pos))
      intro ci
      set r := activeRes k ci
      have hpull : avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) =
          (w r) ^ (-q) * v (m + 1) ci := by
        dsimp only [v]; unfold avgModPow taoHaarAvg
        have hpt : ∀ u : Fin (3 ^ (m + 1)),
            (taoDensityShifted k (m + 1) ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩) ^ (-q) =
              (w r) ^ (-q) *
                (strippedModPow w (taoDensityShifted k (m + 1))
                  ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩) ^ (-q) := by
          intro u
          set y : Fin (3 ^ (k + 1 + (m + 1))) := ⟨3 ^ (k + 1) * u.val + r.val, threePow_mul_add_lt u r⟩
          have hym : (⟨y.val % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k + 1))) = r := by
            apply Fin.ext; change (3 ^ (k + 1) * u.val + r.val) % 3 ^ (k + 1) = r.val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          rw [eq_weight_mul_strippedModPow hw.pos (taoDensityShifted k (m + 1)) y, hym]
          exact Real.mul_rpow (le_of_lt (hw.pos r))
            (le_of_lt (strippedModPow_pos hw.pos (taoDensityShifted_pos k (m + 1)) y))
        simp_rw [hpt, ← Finset.mul_sum]; ring
      have hterm_le : avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) ≤
          ((3 ^ (k + 1) : ℕ) : ℝ) * taoHaarAvg (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) := by
        rw [taoHaarAvg_eq_avgModPow_sum (k + 1)]
        have hsum_ge : avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) ≤
            ∑ r' : Fin (3 ^ (k + 1)), avgModPow (k + 1) r' (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) :=
          Finset.single_le_sum (f := fun r' => avgModPow (k + 1) r' (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)))
            (fun r' _ => by
              unfold avgModPow taoHaarAvg
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
                Real.rpow_nonneg (le_of_lt (taoDensityShifted_pos k (m + 1) _)) _))
            (Finset.mem_univ r)
        have h3p : (0 : ℝ) < ((3 ^ (k + 1) : ℕ) : ℝ) := by positivity
        have hcancel : ((3 ^ (k + 1) : ℕ) : ℝ) *
            ((1 / ((3 ^ (k + 1) : ℕ) : ℝ)) *
              ∑ r' : Fin (3 ^ (k + 1)), avgModPow (k + 1) r' (fun y => (taoDensityShifted k (m + 1) y) ^ (-q))) =
            ∑ r' : Fin (3 ^ (k + 1)), avgModPow (k + 1) r' (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) := by
          field_simp [ne_of_gt h3p]
        rw [hcancel]; exact hsum_ge
      have hvr : v (m + 1) ci = (w r) ^ q *
          avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) := by
        rw [hpull, ← mul_assoc, ← Real.rpow_add (hw.pos r), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hvr]
      have hwrq_le : (w r) ^ q ≤ W_max :=
        Finset.le_sup' (fun r' : Fin (3 ^ (k + 1)) => (w r') ^ q) (Finset.mem_univ r)
      have havg_nn : 0 ≤ avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) := by
        unfold avgModPow taoHaarAvg
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (le_of_lt (taoDensityShifted_pos k (m + 1) _)) _)
      have h1 : (w r) ^ q * avgModPow (k + 1) r (fun y => (taoDensityShifted k (m + 1) y) ^ (-q)) ≤
          W_max * (((3 ^ (k + 1) : ℕ) : ℝ) * (Z2 * M_cut)) := by
        have ha := mul_le_mul hwrq_le (hterm_le.trans (mul_le_mul_of_nonneg_left hK2_le (by positivity)))
          havg_nn (le_of_lt hW_pos)
        exact ha
      dsimp only [K_small]; linarith only [h1]
  obtain ⟨B_v, hBv_pos, hBv⟩ := pf_closure_implicit_tail (N := 2 * 3 ^ k)
    (P := pfSelfMat k w) (M := pfTransMat k w q ρ s_wt) (u := fun c => (s_wt c) ^ 2)
    (pfSelfMat_nonneg hw.pos) (pfTransMat_nonneg hw hρ hs_wt)
    (fun c => sq_pos_of_pos (hs_wt c)) hθ0 hθ1 hK_nn hd_pos hsub hv_nn hstep
  -- Recover uniform bound on `E[h_n^(-q)]` for all `n ≥ k + 2` and combine with finite prefix `n < k + 2`!
  set W_sum : ℝ := (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) * ∑ r : Fin (3 ^ (k + 1)), (w r) ^ (-q)
  have hWsum_pos : 0 < W_sum := by
    dsimp only [W_sum]
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun r _ => Real.rpow_pos_of_pos (hw.pos r) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  set B_init : ℝ := ∑ j ∈ Finset.range (k + 2),
    if 1 ≤ j then taoHaarAvg (fun i => (taoDensity j i) ^ (-q)) else 0
  refine ⟨max 1 (max B_init (W_sum * B_v)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn
  by_cases hlt : n < k + 2
  · have hle : taoHaarAvg (fun i => (taoDensity n i) ^ (-q)) ≤ B_init := by
      have hterm : (if 1 ≤ n then taoHaarAvg (fun i => (taoDensity n i) ^ (-q)) else 0) =
          taoHaarAvg (fun i => (taoDensity n i) ^ (-q)) := by simp only [hn, ↓reduceIte]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun j =>
          if 1 ≤ j then taoHaarAvg (fun i => (taoDensity j i) ^ (-q)) else 0)
        (fun j _ => by
          split_ifs with hj
          · unfold taoHaarAvg
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
              Real.rpow_nonneg (le_of_lt (taoDensity_pos hj i)) _)
          · exact le_rfl)
        (Finset.mem_range.mpr hlt)
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  · set m : ℕ := n - (k + 2)
    have hnm : n = k + 2 + m := by omega
    rw [hnm, ← taoHaarAvg_taoDensityShifted_eq k m q,
      taoHaarAvg_rpow_neg_eq_modPow_channels hw.pos (taoDensityShifted_pos k m) q
        (taoDensityShifted_one_collapse k m q)]
    have hsum_le : ∑ r : Fin (3 ^ (k + 1)), (w r) ^ (-q) * v m (chOf k r) ≤
        (∑ r : Fin (3 ^ (k + 1)), (w r) ^ (-q)) * B_v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hBv m (chOf k r)) (Real.rpow_nonneg (le_of_lt (hw.pos r)) (-q))
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ (k + 1) : ℕ) : ℝ))
    have hbd : (1 / ((3 ^ (k + 1) : ℕ) : ℝ)) *
        ∑ r : Fin (3 ^ (k + 1)), (w r) ^ (-q) * v m (chOf k r) ≤ W_sum * B_v := by
      dsimp only [W_sum]; linarith only [hmul]
    exact hbd.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Direct Wall-1 Closure (`q = 1`, `mod 3` at `ρ ≤ 51 / 100`)**:
uniform `mod-3` channel-wise decoupling `ρ ≤ 51 / 100` unconditionally yields `sup_n E[h_n^(-1)] < ∞`! -/
theorem wall1_closure_q1_of_mod3_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (2 + m) i) ^ (-(1 : ℝ))) →
      ∀ r : Fin (3 ^ 1),
        rhoRawModPow 0 r (strippedModPow (taoDensity 2) (taoDensityShifted 0 m)) 1 ≤ 51 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(1 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 1), 0 < taoDensity2Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 0), 0 < certS_mod3_q1 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 0) (D := 7) (by norm_num) hN taoDensity_two_exact
    (by decide) (by decide) hs pfCert_mod3_q1
  exact wall1_closure_of_mod3Pow_pf (k := 0) (q := 1) (ρ := 51 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod3_q1 c : ℝ))
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

/-- **Direct Wall-1 Closure (`q = 1`, `mod 9` at `ρ ≤ 65 / 100`)**:
uniform `mod-9` channel-wise decoupling `ρ ≤ 65 / 100` unconditionally yields `sup_n E[h_n^(-1)] < ∞`! -/
theorem wall1_closure_q1_of_mod9_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (3 + m) i) ^ (-(1 : ℝ))) →
      ∀ r : Fin (3 ^ 2),
        rhoRawModPow 1 r (strippedModPow (taoDensity 3) (taoDensityShifted 1 m)) 1 ≤ 65 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(1 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 2), 0 < taoDensity3Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 1), 0 < certS_mod9_q1 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 1) (D := 9709) (by norm_num) hN taoDensity_three_exact
    (by decide) (by decide) hs pfCert_mod9_q1
  exact wall1_closure_of_mod3Pow_pf (k := 1) (q := 1) (ρ := 65 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod9_q1 c : ℝ))
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

/-- **Direct Wall-1 Closure (`q = 1`, `mod 27` at `ρ ≤ 73 / 100`)**:
uniform `mod-27` channel-wise decoupling `ρ ≤ 73 / 100` unconditionally yields `sup_n E[h_n^(-1)] < ∞`! -/
theorem wall1_closure_q1_of_mod27_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (4 + m) i) ^ (-(1 : ℝ))) →
      ∀ r : Fin (3 ^ 3),
        rhoRawModPow 2 r (strippedModPow (taoDensity 4) (taoDensityShifted 2 m)) 1 ≤ 73 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(1 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 3), 0 < taoDensity4Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 2), 0 < certS_mod27_q1 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 2) (D := 222399981598543) (by norm_num) hN
    taoDensity_four_exact (by decide) (by decide) hs pfCert_mod27_q1
  exact wall1_closure_of_mod3Pow_pf (k := 2) (q := 1) (ρ := 73 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod27_q1 c : ℝ))
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

/-- **Direct Wall-1 Closure (`q = 2`, `mod 3` at `ρ ≤ 7 / 100`)**:
uniform `mod-3` channel-wise decoupling `ρ ≤ 7 / 100` unconditionally yields `sup_n E[h_n^(-2)] < ∞`! -/
theorem wall1_closure_q2_of_mod3_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (2 + m) i) ^ (-(2 : ℝ))) →
      ∀ r : Fin (3 ^ 1),
        rhoRawModPow 0 r (strippedModPow (taoDensity 2) (taoDensityShifted 0 m)) 2 ≤ 7 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(2 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 1), 0 < taoDensity2Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 0), 0 < certS_mod3_q2 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 0) (D := 7) (by norm_num) hN taoDensity_two_exact
    (by decide) (by decide) hs pfCert_mod3_q2
  exact wall1_closure_of_mod3Pow_pf (k := 0) (q := 2) (ρ := 7 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod3_q2 c : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

/-- **Direct Wall-1 Closure (`q = 2`, `mod 9` at `ρ ≤ 28 / 100`)**:
uniform `mod-9` channel-wise decoupling `ρ ≤ 28 / 100` unconditionally yields `sup_n E[h_n^(-2)] < ∞`! -/
theorem wall1_closure_q2_of_mod9_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (3 + m) i) ^ (-(2 : ℝ))) →
      ∀ r : Fin (3 ^ 2),
        rhoRawModPow 1 r (strippedModPow (taoDensity 3) (taoDensityShifted 1 m)) 2 ≤ 28 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(2 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 2), 0 < taoDensity3Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 1), 0 < certS_mod9_q2 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 1) (D := 9709) (by norm_num) hN taoDensity_three_exact
    (by decide) (by decide) hs pfCert_mod9_q2
  exact wall1_closure_of_mod3Pow_pf (k := 1) (q := 2) (ρ := 28 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod9_q2 c : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

/-- **Direct Wall-1 Closure (`q = 2`, `mod 27` at `ρ ≤ 43 / 100`)**:
uniform `mod-27` channel-wise decoupling `ρ ≤ 43 / 100` unconditionally yields `sup_n E[h_n^(-2)] < ∞`! -/
theorem wall1_closure_q2_of_mod27_decoupling {M_cut : ℝ} (hM : 0 ≤ M_cut)
    (hrho : ∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (4 + m) i) ^ (-(2 : ℝ))) →
      ∀ r : Fin (3 ^ 3),
        rhoRawModPow 2 r (strippedModPow (taoDensity 4) (taoDensityShifted 2 m)) 2 ≤ 43 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      taoHaarAvg (fun i => (taoDensity n i) ^ (-(2 : ℝ))) ≤ B := by
  have hN : ∀ r : Fin (3 ^ 3), 0 < taoDensity4Num r := by decide
  have hs : ∀ c : Fin (2 * 3 ^ 2), 0 < certS_mod27_q2 c := by decide
  have hcert := pf_subeigenvector_of_natCert (k := 2) (D := 222399981598543) (by norm_num) hN
    taoDensity_four_exact (by decide) (by decide) hs pfCert_mod27_q2
  exact wall1_closure_of_mod3Pow_pf (k := 2) (q := 2) (ρ := 43 / 100) (θ := 999 / 1000)
    (s_wt := fun c => (certS_mod27_q2 c : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM
    (fun c => Nat.cast_pos.mpr (hs c)) hcert.1 (by simpa using hcert.2) hrho

end PerronFrobeniusWall1Closure

/-!
===============================================================================
PART 4: ANTI-COINCIDENCE `min h_m` RENEWAL GEOMETRY (`[BL1]`)
===============================================================================
-/

section AntiCoincidenceMinGeometry

/-- Minimum of a real-valued function on a nonempty finite index set `Fin N`. -/
noncomputable def finMin {N : ℕ} [NeZero N] (g : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty g

theorem finMin_le {N : ℕ} [NeZero N] (g : Fin N → ℝ) (x : Fin N) : finMin g ≤ g x :=
  Finset.inf'_le g (Finset.mem_univ x)

theorem le_finMin {N : ℕ} [NeZero N] {g : Fin N → ℝ} {c : ℝ} (h : ∀ x : Fin N, c ≤ g x) :
    c ≤ finMin g :=
  Finset.le_inf' Finset.univ_nonempty g fun x _ => h x

theorem exists_eq_finMin {N : ℕ} [NeZero N] (g : Fin N → ℝ) : ∃ x : Fin N, g x = finMin g := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  exact ⟨x, hx.symm⟩

theorem finMin_pos {N : ℕ} [NeZero N] {g : Fin N → ℝ} (hg : ∀ x : Fin N, 0 < g x) :
    0 < finMin g := by
  obtain ⟨x, hx⟩ := exists_eq_finMin g
  rw [← hx]; exact hg x

theorem finMin_comp_equiv {N : ℕ} [NeZero N] (g : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    finMin (fun x => g (e x)) = finMin g := by
  apply le_antisymm
  · exact le_finMin fun y => by
      have h := finMin_le (fun x => g (e x)) (e.symm y)
      simpa using h
  · exact le_finMin fun x => finMin_le g (e x)

/-- Residue-class minimum `min_{x ≡ r (mod 3)} F(x)` on `Fin (3^(n + 1))`. -/
noncomputable def finMinMod3 {n : ℕ} (r : Fin 3) (F : Fin (3 ^ (n + 1)) → ℝ) : ℝ :=
  finMin (fun q : Fin (3 ^ n) => F ⟨3 * q.val + r.val, three_mul_add_lt q r⟩)

theorem finMin_le_mix0 {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    finMin f ≤ finMin (taoMix0 f) := by
  apply le_finMin
  intro y
  unfold taoMix0
  have h1 := finMin_le f y
  have h2 := finMin_le f (shift2Add1Equiv n y)
  linarith only [h1, h2]

/-- **Exact `1 mod 3` = `0 mod 3` Renewal Minimum Identity (`[BL1]`)**:
`min_{x ≡ 1 (mod 3)} (R f)(x) = min_{x ≡ 0 (mod 3)} (R f)(x)` for EVERY `f : Fin (3^n) → ℝ`! -/
theorem finMinMod3_one_renewal_eq_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    finMinMod3 1 (taoRenewalOp f) = finMinMod3 0 (taoRenewalOp f) := by
  unfold finMinMod3
  let e42 : Fin (3 ^ n) ≃ Fin (3 ^ n) := affineFin3Equiv n 4 2 (by decide)
  have hfun : (fun q : Fin (3 ^ n) =>
      taoRenewalOp f ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩) =
      (fun q : Fin (3 ^ n) =>
        taoRenewalOp f ⟨3 * (e42 q).val + (0 : Fin 3).val, three_mul_add_lt (e42 q) 0⟩) := by
    funext q
    exact taoRenewalOp_mod3_eq_one f q
  rw [hfun]
  exact finMin_comp_equiv
    (fun y : Fin (3 ^ n) => taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) e42

/-- **Exact `0 mod 3` Renewal Minimum ≥ `M_0` Minimum (`[BL1]`)**:
for EVERY `f : Fin (3^n) → ℝ`, `min_y M_0(f)(y) ≤ min_{x ≡ 0 (mod 3)} (R f)(x)`! -/
theorem finMin_mix0_le_finMinMod3_zero_renewal {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    finMin (taoMix0 f) ≤ finMinMod3 0 (taoRenewalOp f) := by
  set m0 := finMinMod3 0 (taoRenewalOp f)
  obtain ⟨qstar, hqstar⟩ := exists_eq_finMin
    (fun q : Fin (3 ^ n) => taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩)
  have hrec := taoRenewalOp_mod3_eq_zero f qstar
  have hmix := finMin_le (taoMix0 f) ⟨(4 * qstar.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hret : m0 ≤ taoRenewalOp f ⟨3 * ((64 * qstar.val + 14) % 3 ^ n) + (0 : Fin 3).val,
      three_mul_add_lt ⟨(64 * qstar.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :=
    finMin_le (fun q : Fin (3 ^ n) => taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩)
      ⟨(64 * qstar.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hq : taoRenewalOp f ⟨3 * qstar.val + (0 : Fin 3).val, three_mul_add_lt qstar 0⟩ = m0 := hqstar
  linarith only [hrec, hmix, hret, hq]

/-- Corollary: `min_y M_0(f)(y) ≤ min_{x ≡ 1 (mod 3)} (R f)(x)`. -/
theorem finMin_mix0_le_finMinMod3_one_renewal {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    finMin (taoMix0 f) ≤ finMinMod3 1 (taoRenewalOp f) := by
  rw [finMinMod3_one_renewal_eq_zero]
  exact finMin_mix0_le_finMinMod3_zero_renewal f

/-- Exact `2 mod 3` renewal minimum lower bound:
`(21 / 22) * min f + (1 / 22) * min M_0(f) ≤ min_{x ≡ 2 (mod 3)} (R f)(x)`. -/
theorem finMin_two_renewal_ge {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    (21 / 22 : ℝ) * finMin f + (1 / 22 : ℝ) * finMin (taoMix0 f) ≤
      finMinMod3 2 (taoRenewalOp f) := by
  unfold finMinMod3
  apply le_finMin
  intro q
  rw [taoRenewalOp_mod3_eq_two f q]
  have hf_le := finMin_le f (shift2Add1Equiv n q)
  have h0_le : finMinMod3 0 (taoRenewalOp f) ≤
      taoRenewalOp f ⟨3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :=
    finMin_le (fun y : Fin (3 ^ n) => taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩)
      ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hmix_le := finMin_mix0_le_finMinMod3_zero_renewal f
  linarith only [hf_le, h0_le, hmix_le]

/-- **Residue-Wise 1-Step Anti-Coincidence Lower Bounds on `M_0(K_2 f)` (`[BL1]`)**:
for EVERY `f : Fin (3^n) → ℝ` and EVERY `y : Fin (3^(n + 1))`, letting `m_r := finMin (taoRenewalOp f)`:
- `y ≡ 0 (mod 3)` (`2y + 1 ≡ 1`): `(6 / 7) * m_r ≤ M_0(K_2 f)(y)`,
- `y ≡ 1 (mod 3)` (`2y + 1 ≡ 0`): `(4 / 7) * m_r ≤ M_0(K_2 f)(y)`,
- `y ≡ 2 (mod 3)` (`2y + 1 ≡ 2`): `(11 / 7) * m_r ≤ M_0(K_2 f)(y)`! -/
theorem anti_coincidence_mix0_residue_bounds {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    let m_r := finMin (taoRenewalOp f)
    (y.val % 3 = 0 → (6 / 7 : ℝ) * m_r ≤ taoMix0 (taoK2Step f) y) ∧
    (y.val % 3 = 1 → (4 / 7 : ℝ) * m_r ≤ taoMix0 (taoK2Step f) y) ∧
    (y.val % 3 = 2 → (11 / 7 : ℝ) * m_r ≤ taoMix0 (taoK2Step f) y) := by
  intro m_r
  have hdiv3 : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
  have hpair_mod : (shift2Add1Equiv (n + 1) y).val % 3 = (2 * (y.val % 3) + 1) % 3 := by
    rw [shift2Add1Equiv_val, Nat.mod_mod_of_dvd _ hdiv3]
    omega
  have hr1 : m_r ≤ taoRenewalOp f y := finMin_le (taoRenewalOp f) y
  have hr2 : m_r ≤ taoRenewalOp f (shift2Add1Equiv (n + 1) y) :=
    finMin_le (taoRenewalOp f) (shift2Add1Equiv (n + 1) y)
  have hmix : taoMix0 (taoK2Step f) y =
      (2 / 3 : ℝ) * (h2Weight y.val * taoRenewalOp f y) +
      (1 / 3 : ℝ) * (h2Weight (shift2Add1Equiv (n + 1) y).val * taoRenewalOp f (shift2Add1Equiv (n + 1) y)) := by
    unfold taoMix0
    rw [taoK2Step_eq_h2Weight_mul_renewal f y, taoK2Step_eq_h2Weight_mul_renewal f (shift2Add1Equiv (n + 1) y)]
  refine ⟨?_, ?_, ?_⟩
  · intro hy0
    have hy1 : (shift2Add1Equiv (n + 1) y).val % 3 = 1 := by rw [hpair_mod, hy0]
    have hw1 : h2Weight y.val = 8 / 7 := by unfold h2Weight; simp only [hy0, ↓reduceIte]
    have hw2 : h2Weight (shift2Add1Equiv (n + 1) y).val = 2 / 7 := by
      unfold h2Weight; simp only [hy1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [hmix, hw1, hw2]; linarith only [hr1, hr2]
  · intro hy1
    have hy0 : (shift2Add1Equiv (n + 1) y).val % 3 = 0 := by rw [hpair_mod, hy1]
    have hw1 : h2Weight y.val = 2 / 7 := by
      unfold h2Weight; simp only [hy1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hw2 : h2Weight (shift2Add1Equiv (n + 1) y).val = 8 / 7 := by
      unfold h2Weight; simp only [hy0, ↓reduceIte]
    rw [hmix, hw1, hw2]; linarith only [hr1, hr2]
  · intro hy2
    have hy2' : (shift2Add1Equiv (n + 1) y).val % 3 = 2 := by rw [hpair_mod, hy2]
    have hw1 : h2Weight y.val = 11 / 7 := by
      unfold h2Weight; simp only [hy2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hw2 : h2Weight (shift2Add1Equiv (n + 1) y).val = 11 / 7 := by
      unfold h2Weight; simp only [hy2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hmix, hw1, hw2]; linarith only [hr1, hr2]

/-- **1-Step Anti-Coincidence Floor Doubling Theorem (`[BL1]`)**:
for EVERY `f : Fin (3^n) → ℝ` with `f > 0`:
`(4 / 7) * finMin (taoRenewalOp f) ≤ finMin (taoMix0 (taoK2Step f))`
(`= 2 * (2 / 7) * min (R f)` — exact factor-`2` anti-coincidence boost over naive `(2 / 7) * min (R f)`)! -/
theorem anti_coincidence_mix0_floor_doubling {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    (4 / 7 : ℝ) * finMin (taoRenewalOp f) ≤ finMin (taoMix0 (taoK2Step f)) := by
  have hmr_pos : 0 < finMin (taoRenewalOp f) := finMin_pos (taoRenewalOp_pos hf)
  apply le_finMin
  intro y
  obtain ⟨h0, h1, h2⟩ := anti_coincidence_mix0_residue_bounds f y
  have hmod : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  rcases hmod with hy0 | hy1 | hy2
  · have := h0 hy0; linarith only [this, hmr_pos]
  · exact h1 hy1
  · have := h2 hy2; linarith only [this, hmr_pos]

/-- **2-Step Anti-Coincidence Floor Theorem (`8 / 49` vs Naive `4 / 49`, `[BL1]`)**:
for EVERY `f : Fin (3^n) → ℝ` with `f > 0`:
`(8 / 49) * finMin (taoRenewalOp f) ≤ finMin (taoK2Step (taoK2Step f))`
(exact factor-`2` boost over the naive two-step Harnack floor `(2 / 7)^2 = 4 / 49`)! -/
theorem anti_coincidence_k2_two_step_floor {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    (8 / 49 : ℝ) * finMin (taoRenewalOp f) ≤ finMin (taoK2Step (taoK2Step f)) := by
  set h := taoK2Step f
  set m_r := finMin (taoRenewalOp f)
  have hmr_pos : 0 < m_r := finMin_pos (taoRenewalOp_pos hf)
  have hmix_ge : (4 / 7 : ℝ) * m_r ≤ finMin (taoMix0 h) := anti_coincidence_mix0_floor_doubling hf
  have hR0_ge : (4 / 7 : ℝ) * m_r ≤ finMinMod3 0 (taoRenewalOp h) :=
    hmix_ge.trans (finMin_mix0_le_finMinMod3_zero_renewal h)
  have hR1_ge : (4 / 7 : ℝ) * m_r ≤ finMinMod3 1 (taoRenewalOp h) := by
    rw [finMinMod3_one_renewal_eq_zero]; exact hR0_ge
  have hh_ge : (2 / 7 : ℝ) * m_r ≤ finMin h := by
    apply le_finMin
    intro y
    dsimp only [h]
    rw [taoK2Step_eq_h2Weight_mul_renewal f y]
    have hw_ge : (2 / 7 : ℝ) ≤ h2Weight y.val := by
      unfold h2Weight; split_ifs <;> norm_num
    have hr_ge : m_r ≤ taoRenewalOp f y := finMin_le (taoRenewalOp f) y
    have hr_pos : 0 < taoRenewalOp f y := taoRenewalOp_pos hf y
    nlinarith only [hw_ge, hr_ge, hr_pos, hmr_pos]
  have hR2_ge : (23 / 77 : ℝ) * m_r ≤ finMinMod3 2 (taoRenewalOp h) := by
    have h2 := finMin_two_renewal_ge h
    linarith only [h2, hh_ge, hmix_ge]
  apply le_finMin
  intro x
  have hxlt : x.val < 3 * 3 ^ (n + 1) := by simpa [pow_succ'] using x.isLt
  set q : Fin (3 ^ (n + 1)) := ⟨x.val / 3, by omega⟩
  have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  rcases hmod with hx0 | hx1 | hx2
  · have hx : x = ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_zero]; omega)
    rw [hx, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (0 : Fin 3).val) = 8 / 7 := by
      unfold h2Weight; have : (3 * q.val + (0 : Fin 3).val) % 3 = 0 := by simp
      simp only [this, ↓reduceIte]
    have hq_ge : finMinMod3 0 (taoRenewalOp h) ≤
        taoRenewalOp h ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ :=
      finMin_le (fun y : Fin (3 ^ (n + 1)) => taoRenewalOp h ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) q
    rw [hw]; linarith only [hR0_ge, hq_ge, hmr_pos]
  · have hx : x = ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_one]; omega)
    rw [hx, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (1 : Fin 3).val) = 2 / 7 := by
      unfold h2Weight; have : (3 * q.val + (1 : Fin 3).val) % 3 = 1 := by simp
      simp only [this, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hq_ge : finMinMod3 1 (taoRenewalOp h) ≤
        taoRenewalOp h ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ :=
      finMin_le (fun y : Fin (3 ^ (n + 1)) => taoRenewalOp h ⟨3 * y.val + (1 : Fin 3).val, three_mul_add_lt y 1⟩) q
    rw [hw]; linarith only [hR1_ge, hq_ge]
  · have hx : x = ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ :=
      Fin.ext (by dsimp only [q]; simp only [Fin.val_two]; omega)
    rw [hx, taoK2Step_eq_h2Weight_mul_renewal]
    have hw : h2Weight (3 * q.val + (2 : Fin 3).val) = 11 / 7 := by
      unfold h2Weight; have : (3 * q.val + (2 : Fin 3).val) % 3 = 2 := by simp
      simp only [this, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hq_ge : finMinMod3 2 (taoRenewalOp h) ≤
        taoRenewalOp h ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ :=
      finMin_le (fun y : Fin (3 ^ (n + 1)) => taoRenewalOp h ⟨3 * y.val + (2 : Fin 3).val, three_mul_add_lt y 2⟩) q
    rw [hw]; linarith only [hR2_ge, hq_ge, hmr_pos]

/-- Direct `taoDensity` instantiation of 1-step & 2-step anti-coincidence floor doubling:
for EVERY `m : ℕ`:
1. `(4 / 7) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoMix0 (taoDensity (m + 2)))`,
2. `(8 / 49) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoDensity (m + 3))`! -/
theorem anti_coincidence_taoDensity_floor_doubling (m : ℕ) :
    (4 / 7 : ℝ) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoMix0 (taoDensity (m + 2))) ∧
    (8 / 49 : ℝ) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoDensity (m + 3)) := by
  have hf := taoDensity_pos (by omega : 1 ≤ m + 1)
  have h1 := anti_coincidence_mix0_floor_doubling hf
  have h2 := anti_coincidence_k2_two_step_floor hf
  rw [taoK2Step_taoDensity m] at h1 h2
  rw [taoK2Step_taoDensity (m + 1)] at h2
  exact ⟨h1, h2⟩

/-! ### Exact `mod 9` Anti-Coincidence Floor Tripling on `h_2 = taoDensity 3` (`[BL1]`) -/

/-- Exact global minimum of `h_2 = taoDensity 3` on `Fin 9`: `min h_2 = 1598 / 9709` (at `7 mod 9`). -/
theorem finMin_taoDensity_three_eq :
    finMin (taoDensity 3) = 1598 / 9709 ∧ taoDensity 3 ⟨7, by decide⟩ = 1598 / 9709 := by
  have h7 : taoDensity 3 ⟨7, by decide⟩ = 1598 / 9709 := by
    rw [taoDensity_three_exact]; dsimp [taoDensity3Num]; norm_num
  have hge : ∀ r : Fin 9, (1598 / 9709 : ℝ) ≤ taoDensity 3 r := fun r => by
    rw [taoDensity_three_exact]
    fin_cases r <;> dsimp [taoDensity3Num] <;> norm_num
  refine ⟨le_antisymm ?_ (le_finMin hge), h7⟩
  rw [← h7]; exact finMin_le (taoDensity 3) ⟨7, by decide⟩

/-- **Exact `7 → 6 (mod 9)` Cold-to-Warm Escape (`[BL1]`)**:
at the global minimizer `y = 7 (mod 9)` of `h_2 = taoDensity 3`, `2 y + 1 ≡ 6 (mod 9)` is
**`8632 / 799 > 10.8×` warmer** (`17264 / 1598`)! -/
theorem taoDensity_three_cold_to_warm_escape :
    taoDensity 3 (shift2Add1Equiv 2 ⟨7, by decide⟩) / taoDensity 3 ⟨7, by decide⟩ = 8632 / 799 ∧
    (108 / 10 : ℝ) < 8632 / 799 := by
  have hsh : shift2Add1Equiv 2 ⟨7, by decide⟩ = ⟨6, by decide⟩ := by
    apply Fin.ext; rw [shift2Add1Equiv_val]; decide
  rw [hsh, taoDensity_three_exact, taoDensity_three_exact]
  dsimp [taoDensity3Num]
  constructor <;> norm_num

/-- **Exact Factor-`3` Anti-Coincidence Floor Tripling on `h_2 = taoDensity 3` (`[BL1]`)**:
`min_y M_0(h_2)(y) = 4794 / 9709 = 3 * min h_2` (attained at `y = 3 → 2 y + 1 = 7` via `h_2(3) = 4 h_2(7)`)! -/
theorem finMin_mix0_taoDensity_three_eq :
    finMin (taoMix0 (taoDensity 3)) = 4794 / 9709 ∧
    finMin (taoMix0 (taoDensity 3)) = 3 * finMin (taoDensity 3) := by
  have hge : ∀ y : Fin 9, (4794 / 9709 : ℝ) ≤ taoMix0 (taoDensity 3) y := by
    intro y
    unfold taoMix0
    have hval : ∀ r : Fin 9, taoDensity 3 r = (taoDensity3Num r : ℝ) / 9709 := taoDensity_three_exact
    rw [hval y, hval (shift2Add1Equiv 2 y)]
    have hnat : ∀ r : Fin 9,
        3 * 4794 ≤ 2 * taoDensity3Num r + taoDensity3Num ⟨(2 * r.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ := by
      decide
    have hsh : shift2Add1Equiv 2 y = ⟨(2 * y.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (shift2Add1Equiv_val 2 y)
    rw [hsh]
    have hR : (3 * 4794 : ℝ) ≤
        2 * (taoDensity3Num y : ℝ) + (taoDensity3Num ⟨(2 * y.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      exact_mod_cast hnat y
    linarith only [hR]
  have h3 : taoMix0 (taoDensity 3) ⟨3, by decide⟩ = 4794 / 9709 := by
    unfold taoMix0
    have hsh : shift2Add1Equiv 2 ⟨3, by decide⟩ = ⟨7, by decide⟩ := by
      apply Fin.ext; rw [shift2Add1Equiv_val]; decide
    rw [hsh, taoDensity_three_exact, taoDensity_three_exact]
    dsimp [taoDensity3Num]; norm_num
  have heq : finMin (taoMix0 (taoDensity 3)) = 4794 / 9709 := by
    apply le_antisymm
    · rw [← h3]; exact finMin_le (taoMix0 (taoDensity 3)) ⟨3, by decide⟩
    · exact le_finMin hge
  refine ⟨heq, ?_⟩
  rw [heq, finMin_taoDensity_three_eq.1]; norm_num

/-- **All-Level `mod 9` Anti-Coincidence Floor Tripling (`[BL1]`)**:
for EVERY `m : ℕ` and EVERY `f : Fin (3 ^ (2 + m)) → ℝ` (`f > 0`):
`(4794 / 9709) * finMin (strippedModPow (taoDensity 3) f) ≤ finMin (taoMix0 f)`
(exact **factor-`3`** boost over the naive `h_2`-floor `(1598 / 9709) * min (f / h_2)`)! -/
theorem anti_coincidence_mod9_floor_tripling {m : ℕ} {f : Fin (3 ^ (2 + m)) → ℝ}
    (hf : ∀ x, 0 < f x) :
    (4794 / 9709 : ℝ) * finMin (strippedModPow (taoDensity 3) f) ≤ finMin (taoMix0 f) := by
  have hw := (admissibleWeight_taoDensity 1).pos
  set m_s := finMin (strippedModPow (taoDensity 3) f)
  have hms_pos : 0 < m_s := finMin_pos (strippedModPow_pos hw hf)
  apply le_finMin
  intro y
  set ry : Fin 9 := ⟨y.val % 9, Nat.mod_lt _ (by decide)⟩
  set y' : Fin (3 ^ (2 + m)) := shift2Add1Equiv (2 + m) y
  have hy'_mod : (⟨y'.val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = shift2Add1Equiv 2 ry := by
    apply Fin.ext
    dsimp only [y', ry]
    rw [shift2Add1Equiv_val, shift2Add1Equiv_val]
    have hdiv : 9 ∣ 3 ^ (2 + m) := by
      have : 9 = 3 ^ 2 := by decide
      rw [this]; exact pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdiv]
    change (2 * y.val + 1) % 9 = (2 * (y.val % 9) + 1) % 9
    omega
  have h1 : m_s ≤ strippedModPow (taoDensity 3) f y := finMin_le _ y
  have h2 : m_s ≤ strippedModPow (taoDensity 3) f y' := finMin_le _ y'
  have hmix_eq : taoMix0 f y =
      (2 / 3 : ℝ) * (taoDensity 3 ry * strippedModPow (taoDensity 3) f y) +
      (1 / 3 : ℝ) * (taoDensity 3 (shift2Add1Equiv 2 ry) * strippedModPow (taoDensity 3) f y') := by
    unfold taoMix0
    rw [eq_weight_mul_strippedModPow hw f y, eq_weight_mul_strippedModPow hw f y']
    change (2 / 3 : ℝ) * (taoDensity 3 ry * strippedModPow (taoDensity 3) f y) +
      (1 / 3 : ℝ) * (taoDensity 3 ⟨y'.val % 9, Nat.mod_lt _ (by decide)⟩ * strippedModPow (taoDensity 3) f y') = _
    rw [hy'_mod]
  have hmix_ge : taoMix0 (taoDensity 3) ry * m_s ≤ taoMix0 f y := by
    rw [hmix_eq]; unfold taoMix0
    have hw1 := hw ry
    have hw2 := hw (shift2Add1Equiv 2 ry)
    nlinarith only [h1, h2, hw1, hw2]
  have h3_ge : (4794 / 9709 : ℝ) ≤ taoMix0 (taoDensity 3) ry := by
    rw [← finMin_mix0_taoDensity_three_eq.1]
    exact finMin_le (taoMix0 (taoDensity 3)) ry
  nlinarith only [hmix_ge, h3_ge, hms_pos]

end AntiCoincidenceMinGeometry

/-!
===============================================================================
PART 5: MASTER CAPSTONE (`wall1_perron_frobenius_renewal_tower_master`)
===============================================================================
-/

/-- **Master Capstone (`wall1_perron_frobenius_renewal_tower_master`)**:
unites all four pillars of the Wall-1 Perron–Frobenius renewal tower:
1. **Exact Rational `K_2`-Recurrences (`[BJ1]`)**: all 7 algebraic `K_2`-recurrences across all `m`,
   exact monotone series `h_m(-1) / (3 / 2)^m = 1 + (1 / 4) ∑ (2 / 3)^{k+1} h_{k+1}(-2) ≥ 22 / 21`,
   exact EMA `h_m(0) = (3 / 4)^m + (1 / 4) ∑ (3 / 4)^{m-1-k} h_{k+1}(2) ≥ (3 / 4)^m`, and
   unconditional `h_m ≤ (11 / 7)^m`.
2. **Exact `mod 3^d` Coupled `2 · 3^{d-1}`-Channel Renewal Tower (`[BH1]`)**: exact `1 / 4`-shift
   channel collapse (including `E_4 = E_0, E_7 = E_3, E_1 = E_6` at `mod 9`) and coupled matrix
   renewal step bound at arbitrary modulus `3^(k + 1)`.
3. **General Positive-Matrix PF Wall-1 Closure & Strict Monotonic Elevation (`[BH1]`, `[BJ1]`)**:
   strict certified elevation `unsplit → mod 3 → mod 9 → mod 27` for BOTH `q = 1`
   (`239 / 770 < 51 / 100 < 65 / 100 < 73 / 100`) and `q = 2`
   (`-40505 / 201586 < 0 < 7 / 100 < 28 / 100 < 43 / 100`), with unconditional `mod 27` Wall-1
   closure at `ρ ≤ 73 / 100` (`q = 1`) and `ρ ≤ 43 / 100` (`q = 2`).
4. **Anti-Coincidence `min h_m` Renewal Geometry (`[BL1]`)**: exact renewal minimum identities,
   factor-`2` `mod 3` floor doubling (`(4 / 7) min(R f) ≤ min M_0(K_2 f)`,
   `(8 / 49) min(R f) ≤ min(K_2^2 f)`), and factor-`3` `mod 9` floor tripling
   (`min M_0(h_2) = 4794 / 9709 = 3 * min h_2`, `(4794 / 9709) min(f / h_2) ≤ min M_0(f)`). -/
theorem wall1_perron_frobenius_renewal_tower_master :
    -- (1) All 7 exact rational `K_2`-recurrences + monotone series + EMA floor
    (∀ m : ℕ,
      taoDensityAt (m + 1) (-1) = (3 / 2 : ℝ) * taoDensityAt m (-1) + (1 / 4 : ℝ) * taoDensityAt (m + 1) (-2) ∧
      taoDensityAt (m + 1) 0 = (3 / 4 : ℝ) * taoDensityAt m 0 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 2 ∧
      taoDensityAt (m + 1) (-invTwoMod3Pow (m + 1)) = (1 / 4 : ℝ) * taoDensityAt (m + 1) 0 ∧
      taoDensityAt (m + 1) 1 = (1 / 4 : ℝ) * taoDensityAt (m + 1) 6 ∧
      taoDensityAt (m + 1) (invTwoMod3Pow (m + 1)) = (3 / 2 : ℝ) * taoDensityAt m 0 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 4 ∧
      taoDensityAt (m + 1) 2 = (3 / 2 : ℝ) * taoDensityAt m 1 + (1 / 4 : ℝ) * taoDensityAt (m + 1) 10 ∧
      taoDensityAt (m + 1) (-2) = (3 / 16 : ℝ) * taoDensityAt m (-8) + (1 / 16 : ℝ) * taoDensityAt (m + 1) (-22) ∧
      (3 / 4 : ℝ) ^ m ≤ taoDensityAt m 0 ∧
      (1 ≤ m → (22 / 21 : ℝ) ≤ taoDensityAt m (-1) / (3 / 2 : ℝ) ^ m)) ∧
    -- (2) Exact `mod 9` channel collapse symmetries `E_4 = E_0, E_7 = E_3, E_1 = E_6`
    (∀ (m : ℕ) (Φ : ℝ → ℝ),
      let h : Fin (3 ^ (2 + m)) → ℝ := fun i =>
        taoDensity (3 + m) ⟨i.val, by rw [show 3 + m - 1 = 2 + m by omega]; exact i.isLt⟩
      let s := strippedModPow (taoDensity 3) h
      avgModPow 2 ⟨4, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨0, by decide⟩ (fun i => Φ (s i)) ∧
      avgModPow 2 ⟨7, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨3, by decide⟩ (fun i => Φ (s i)) ∧
      avgModPow 2 ⟨1, by decide⟩ (fun i => Φ (s i)) = avgModPow 2 ⟨6, by decide⟩ (fun i => Φ (s i))) ∧
    -- (3) Strict monotonic threshold elevation `unsplit < mod 3 < mod 9 < mod 27` (`q = 1, 2`)
    ((rhoCrit 1 < 51 / 100 ∧ (51 / 100 : ℝ) < 65 / 100 ∧ (65 / 100 : ℝ) < 73 / 100) ∧
     (rhoCrit 2 < 0 ∧ (0 : ℝ) < 7 / 100 ∧ (7 / 100 : ℝ) < 28 / 100 ∧ (28 / 100 : ℝ) < 43 / 100) ∧
     (∀ {M_cut : ℝ}, 0 ≤ M_cut →
       (∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (4 + m) i) ^ (-(1 : ℝ))) →
         ∀ r : Fin (3 ^ 3),
           rhoRawModPow 2 r (strippedModPow (taoDensity 4) (taoDensityShifted 2 m)) 1 ≤ 73 / 100) →
       ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
         taoHaarAvg (fun i => (taoDensity n i) ^ (-(1 : ℝ))) ≤ B) ∧
     (∀ {M_cut : ℝ}, 0 ≤ M_cut →
       (∀ m : ℕ, M_cut ≤ taoHaarAvg (fun i => (taoDensity (4 + m) i) ^ (-(2 : ℝ))) →
         ∀ r : Fin (3 ^ 3),
           rhoRawModPow 2 r (strippedModPow (taoDensity 4) (taoDensityShifted 2 m)) 2 ≤ 43 / 100) →
       ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
         taoHaarAvg (fun i => (taoDensity n i) ^ (-(2 : ℝ))) ≤ B)) ∧
    -- (4) Anti-coincidence `min h_m` floor doubling (`mod 3`, `2×`) & tripling (`mod 9`, `3×`)
    ((∀ (m : ℕ),
       (4 / 7 : ℝ) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoMix0 (taoDensity (m + 2))) ∧
       (8 / 49 : ℝ) * finMin (taoRenewalOp (taoDensity (m + 1))) ≤ finMin (taoDensity (m + 3))) ∧
     (finMin (taoMix0 (taoDensity 3)) = 4794 / 9709 ∧
      finMin (taoMix0 (taoDensity 3)) = 3 * finMin (taoDensity 3)) ∧
     (∀ {m : ℕ} {f : Fin (3 ^ (2 + m)) → ℝ}, (∀ x, 0 < f x) →
       (4794 / 9709 : ℝ) * finMin (strippedModPow (taoDensity 3) f) ≤ finMin (taoMix0 f))) := by
  refine ⟨?_, mod9_channel_collapse_symmetries, ?_, ?_⟩
  · intro m
    exact ⟨taoDensityAt_neg_one_rec m, taoDensityAt_zero_rec m, taoDensityAt_neg_half_rec m,
      taoDensityAt_one_rec m, taoDensityAt_half_rec m, taoDensityAt_two_rec m,
      taoDensityAt_neg_two_rec m, taoDensityAt_zero_ge_pow m, taoDensityAt_neg_one_ratio_ge_22_div_21⟩
  · exact ⟨pf_tower_strict_threshold_elevation.1, pf_tower_strict_threshold_elevation.2.1,
      fun hM hrho => wall1_closure_q1_of_mod27_decoupling hM hrho,
      fun hM hrho => wall1_closure_q2_of_mod27_decoupling hM hrho⟩
  · exact ⟨anti_coincidence_taoDensity_floor_doubling, finMin_mix0_taoDensity_three_eq,
      fun hf => anti_coincidence_mod9_floor_tripling hf⟩

end
