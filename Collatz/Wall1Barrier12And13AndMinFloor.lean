module

public import Collatz.Wall1PerronFrobeniusRenewalTower
public import Collatz.Wall1FourierCoboundaryBarrier
public import Collatz.Wall1SobolevAndSpectralGap
public import Collatz.Wall1AmenabilityAndCoboundaryBarriers
public import Collatz.KrasikovTaoDuality
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall-1 Nonlinear-PF Min-Floor Tower (`(4/5)^m`), Barrier 12 (Profile-Cone No-Go),
# 10-Line Finitary Barrier 13 (`M_m(2) → +∞`), Exact `L^{3/2}` Shell-Energy Duality,
# and Non-Normal Nilpotent `P_0 (P_d K_2) P_0` Pseudospectral Trap

Extending `Collatz.Wall1PerronFrobeniusRenewalTower`, this self-contained module formalizes five
unconditional Wall-1 structural theorems on `ℤ / 3^m ℤ` (Reports BP `[BP1]`, BT `[BT1]`, BU `[BU1]`,
BV `[BV1]`, BW `[BW1]`) using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`),
purely finite sums, and default compiler limits:

1. **Part 1 — Exact `h_m` Martingale Engine & Hull–Dobell `T_4(y) = 4 y + 2` Single `3^d`-Cycle Theorem**:
   - Exact branch operator `k2Branch`, comparison/uniqueness principles (`t4_contraction_nonneg`,
     `taoK2Step_eq_of_spec`, `le_taoK2Step_of_subsolution`), tiling commutation
     `taoK2Step (tileOne f) = tileOne (taoK2Step f)` (`n ≥ 1`), and exact projection commutation
     `projOne (taoK2Step f) = taoK2Step (projOne f)` (`n ≥ 1`).
   - All `7` audited finitary lemmas (`L1`–`L7`): positivity & `h_m = (1/4) h_m ∘ T_4 + b_m`,
     `𝔼[h_m] = 1` & `𝔼[b_m] = 3/4`, `𝔼[b_m^p]` universal formula (`𝔼[b_m^2] = (15/16) M_{m-1}(2)`),
     exact `L^2` martingale-increment identity `E_m = M_m(2) - M_{m-1}(2) = (8/15) 𝔼[h_m(T_4 y) b_m(y)]`
     (plus `≥ (1/5) 𝔼[h_{m-1}(2x + 1) h_{m-1}(x)]`), exact `3`-adic martingale `P_d(h_m) = h_d`,
     exact Pythagorean orthogonality `‖h_m - h_d^{(m)}‖_2^2 = M_m(2) - M_d(2)`, and the
     **Hull–Dobell Single `3^d`-Cycle Theorem** proving `(1/3^d) ∑_{j=1}^{3^d} h_d^{(m)}(T_4^j y) = 1`.
2. **Part 2 — BARRIER 13 (`M_m(2) → +∞` Unconditionally!) & Exact `L^{3/2}` Shell-Energy Duality**:
   - **Barrier 13 (`wall1_barrier13_L2_blowup`)**: 10-line finitary proof (zero measure theory!)
     that `Filter.Tendsto secondMoment Filter.atTop Filter.atTop` (`h_∞ ∉ L^2(ℤ_3)` unconditionally).
   - **Exact `L^{3/2}` Shell-Energy Duality (`wall1_L32_shell_energy_duality`)**: pure-algebraic
     pointwise `(a + b)^{3/2} - a^{3/2} - b^{3/2} ≤ (2√2 - 2)(ab)^{3/4}` + double-Cauchy–Schwarz
     Jensen proving `M_{m+1}(3/2) ≤ r_{3/2} M_m(3/2) + (8/7)(2√2 - 2)((15/32) E_{m+1})^{3/4}`
     with `r_{3/2} = √3/(2√2 - 1) < 19/20 < 1`, so ANY uniform bound `E_m ≤ C_E` forces
     `sup_m M_m(3/2) < ∞`!
3. **Part 3 — Unconditional Nonlinear-PF Min-Floor Tower (`57/100`, `71/100`, `3/4`, `4/5`)**:
   - Pure-kernel certified rational sub-eigenvectors via the `T_4` comparison principle proving
     `min h_m ≥ c · α^m` for `α ∈ {57/100, 71/100, 3/4, 4/5}` (`d = 1, 2, 3, 4`), smashing `2/7`
     by `> 2.8×`.
4. **Part 4 — BARRIER 12 (Finite-Modulus Profile-Cone No-Go) & Non-Normal Nilpotent `M_0` Trap**:
   - **Barrier 12 (`wall1_barrier12_no_invariant_profile_cone`)**: for ALL `d ≥ 1, s ≥ 1`,
     `α_d^*(K_2^s) < 1`, `β_d^*(K_2^s) > (3/2)^s > 1`, and NO nonempty positive `mod 3^d` profile
     cone is `K_2^s`-invariant.
   - **Non-Normal Nilpotent Pseudospectral Trap (`wall1_projected_K2_nilpotent_yet_norm_gt_one`)**:
     `M_0 = P_0 (P_d K_2) P_0` is **EXACTLY nilpotent of index `d`** (`M_0^d = 0` for ALL `d ≥ 1`,
     spectral radius `0`!), YET `‖M_0 v_d‖_2 > (1077/1000) ‖v_d‖_2 > ‖v_d‖_2` for EVERY `d ≥ 2`!
5. **Part 5 — Master Capstone**: `wall1_barrier12_and_13_and_min_floor_master`.
-/

@[expose] public section

namespace Wall1Barrier12And13AndMinFloor

open scoped BigOperators

/-!
===============================================================================
PART 1: EXACT `h_m` MARTINGALE ENGINE & HULL–DOBELL `T_4(y) = 4 y + 2` THEOREM
===============================================================================
-/

section Part1MartingaleAndHullDobell

/-- The critical `3`-adic shift map `T_4(y) = (4 y + 2) mod 3^n` on `Fin (3^n)`. -/
def T4Map (n : ℕ) (y : Fin (3 ^ n)) : Fin (3 ^ n) :=
  ⟨(4 * y.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Canonical `K_2` branch input `b(f)(y)` on `Fin (3^(n+1))`:
`b(f)(3q) = (3/4) f(4q)`, `b(f)(3q+1) = 0`, `b(f)(3q+2) = (3/2) f(2q+1)`. -/
noncomputable def k2Branch {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) : ℝ :=
  if y.val % 3 = 0 then
    (3 / 4 : ℝ) * f ⟨(4 * (y.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else if y.val % 3 = 2 then
    (3 / 2 : ℝ) * f ⟨(2 * (y.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else 0

/-- Canonical Tao density `h_m = K_2^m(1) = taoDensity (m + 1)` on `Fin (3^m)`. -/
noncomputable def hm (m : ℕ) : Fin (3 ^ m) → ℝ := taoDensity (m + 1)

/-- Branch forcing `b_{m+1} := k2Branch (hm m)` on `Fin (3^(m+1))`. -/
noncomputable def bm (m : ℕ) : Fin (3 ^ (m + 1)) → ℝ := k2Branch (hm m)

/-- Exact second moment `M_m(2) = 𝔼[h_m^2]` on `Fin (3^m)`. -/
noncomputable def secondMoment (m : ℕ) : ℝ :=
  taoHaarAvg (fun y : Fin (3 ^ m) => (hm m y) ^ 2)

/-- Exact `3/2`-moment `M_m(3/2) = 𝔼[h_m^{3/2}]` on `Fin (3^m)`. -/
noncomputable def moment32 (m : ℕ) : ℝ :=
  taoHaarAvg (fun y : Fin (3 ^ m) => (hm m y) ^ ((3 : ℝ) / 2))

/-- Periodic lift of `f : Fin (3^n) → ℝ` by one `3`-adic level (`Fin (3^(n+1))`). -/
def tileOne {n : ℕ} (f : Fin (3 ^ n) → ℝ) : Fin (3 ^ (n + 1)) → ℝ :=
  fun y => f ⟨y.val % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Periodic lift of `f : Fin (3^d) → ℝ` by `k` levels (`Fin (3^(d + k))`). -/
def tilePow {d : ℕ} (k : ℕ) (f : Fin (3 ^ d) → ℝ) : Fin (3 ^ (d + k)) → ℝ :=
  fun y => f ⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Exact 1-level `3`-adic Haar conditional expectation `P_n : (Fin (3^(n+1)) → ℝ) → (Fin (3^n) → ℝ)`. -/
noncomputable def projOne {n : ℕ} (f : Fin (3 ^ (n + 1)) → ℝ) : Fin (3 ^ n) → ℝ :=
  fun r => avgModPow n (m := 1) r f

/-- Exact `k`-level `3`-adic Haar conditional expectation `P_d : (Fin (3^(d+k)) → ℝ) → (Fin (3^d) → ℝ)`. -/
noncomputable def projPow (d : ℕ) {k : ℕ} (f : Fin (3 ^ (d + k)) → ℝ) : Fin (3 ^ d) → ℝ :=
  fun r => avgModPow d (m := k) r f

/-! ### Basic Properties of `T4Map`, `k2Branch`, and `taoK2Step` -/

theorem T4Map_eq_taoNext4 (n : ℕ) (y : Fin (3 ^ (n + 1))) :
    T4Map (n + 1) y = taoNext4 (n + 2) y := by
  apply Fin.ext
  change (4 * y.val + 2) % 3 ^ (n + 1) = (4 * y.val + 2) % 3 ^ (n + 2 - 1)
  rw [show n + 2 - 1 = n + 1 by omega]

theorem affine_mul_add_bijective {n a b : ℕ} (ha : Nat.Coprime a 3) :
    Function.Bijective (fun x : Fin (3 ^ n) =>
      (⟨(a * x.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n))) := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  have hval : (a * x.val + b) % 3 ^ n = (a * y.val + b) % 3 ^ n := congrArg Fin.val hxy
  have hmodZ : ((a * x.val + b : ℕ) : ZMod (3 ^ n)) = ((a * y.val + b : ℕ) : ZMod (3 ^ n)) := by
    rw [← ZMod.natCast_mod (a * x.val + b), ← ZMod.natCast_mod (a * y.val + b), hval]
  push_cast at hmodZ
  have hmul : (a : ZMod (3 ^ n)) * (x.val : ZMod (3 ^ n)) =
      (a : ZMod (3 ^ n)) * (y.val : ZMod (3 ^ n)) := add_right_cancel hmodZ
  have hu : IsUnit (a : ZMod (3 ^ n)) := (ZMod.isUnit_iff_coprime a (3 ^ n)).mpr (ha.pow_right n)
  have hxyZ : (x.val : ZMod (3 ^ n)) = (y.val : ZMod (3 ^ n)) := hu.mul_left_cancel hmul
  have hx' : ((x.val : ZMod (3 ^ n))).val = x.val := ZMod.val_natCast_of_lt x.isLt
  have hy' : ((y.val : ZMod (3 ^ n))).val = y.val := ZMod.val_natCast_of_lt y.isLt
  apply Fin.ext
  rw [← hx', ← hy', hxyZ]

theorem T4Map_bijective (n : ℕ) : Function.Bijective (T4Map n) :=
  affine_mul_add_bijective (a := 4) (b := 2) (by decide)

theorem sum_comp_T4Map {n : ℕ} (g : Fin (3 ^ n) → ℝ) :
    ∑ y : Fin (3 ^ n), g (T4Map n y) = ∑ y : Fin (3 ^ n), g y :=
  Fintype.sum_bijective (T4Map n) (T4Map_bijective n) (fun y => g (T4Map n y)) g (fun _ => rfl)

theorem taoHaarAvg_comp_T4Map {n : ℕ} (g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun y => g (T4Map n y)) = taoHaarAvg g := by
  unfold taoHaarAvg
  rw [sum_comp_T4Map]

theorem taoHaarAvg_add {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun y => f y + g y) = taoHaarAvg f + taoHaarAvg g := by
  unfold taoHaarAvg; rw [Finset.sum_add_distrib, mul_add]

theorem taoHaarAvg_sub {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun y => f y - g y) = taoHaarAvg f - taoHaarAvg g := by
  unfold taoHaarAvg; rw [Finset.sum_sub_distrib, mul_sub]

theorem taoHaarAvg_const_mul {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun y => c * f y) = c * taoHaarAvg f := by
  unfold taoHaarAvg; rw [← Finset.mul_sum]; ring

theorem taoHaarAvg_const {n : ℕ} (c : ℝ) :
    taoHaarAvg (fun _ : Fin (3 ^ n) => c) = c := by
  unfold taoHaarAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  field_simp

theorem taoHaarAvg_mono {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (h : ∀ y, f y ≤ g y) :
    taoHaarAvg f ≤ taoHaarAvg g := by
  unfold taoHaarAvg
  have hpos : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) hpos

theorem taoHaarAvg_nonneg {n : ℕ} {f : Fin (3 ^ n) → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ taoHaarAvg f := by
  rw [← taoHaarAvg_const (n := n) 0]
  exact taoHaarAvg_mono h

/-- Exact functional equation `K_2 f y = (1/4) K_2 f (T_4 y) + k2Branch f y` on `Fin (3^(n+1))`. -/
theorem taoK2Step_eq_quarter_T4_add_k2Branch {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    taoK2Step f y = (1 / 4 : ℝ) * taoK2Step f (T4Map (n + 1) y) + k2Branch f y := by
  have hs := taoK2Step_eq_next4_add_branch f y
  rw [← T4Map_eq_taoNext4] at hs
  unfold k2Branch
  have hmod : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  rcases hmod with h | h | h
  · simp only [h, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at hs ⊢
    have hr1 : (⟨r1 (n + 2) y.val, r1_lt (n + 2) y.val⟩ : Fin (3 ^ n)) =
        ⟨(4 * (y.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      apply Fin.ext
      change (4 * (y.val / 3)) % 3 ^ (n + 2 - 2) = (4 * (y.val / 3)) % 3 ^ n
      rw [show n + 2 - 2 = n by omega]
    rw [hr1] at hs
    exact hs
  · simp only [h, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at hs ⊢
    exact hs
  · simp only [h, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at hs ⊢
    have hr3 : (⟨r3 (n + 2) y.val, r3_lt (n + 2) y.val⟩ : Fin (3 ^ n)) =
        ⟨(2 * (y.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      apply Fin.ext
      change (2 * (y.val / 3) + 1) % 3 ^ (n + 2 - 2) = (2 * (y.val / 3) + 1) % 3 ^ n
      rw [show n + 2 - 2 = n by omega]
    rw [hr3] at hs
    exact hs

/-- **Core Minimum Principle for `(I - (1/4) T_4)`**: if `(1/4) u(T_4 y) ≤ u y` for all `y`,
then `0 ≤ u y` for all `y`! -/
theorem t4_contraction_nonneg {n : ℕ} {u : Fin (3 ^ n) → ℝ}
    (hu : ∀ y, (1 / 4 : ℝ) * u (T4Map n y) ≤ u y) : ∀ y, 0 ≤ u y := by
  have hne : (Finset.univ : Finset (Fin (3 ^ n))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_min_image Finset.univ u hne
  have h1 : u y₀ ≤ u (T4Map n y₀) := hy₀ (T4Map n y₀) (Finset.mem_univ _)
  have h2 : (1 / 4 : ℝ) * u (T4Map n y₀) ≤ u y₀ := hu y₀
  have h0 : 0 ≤ u y₀ := by linarith
  intro y
  exact le_trans h0 (hy₀ y (Finset.mem_univ _))

/-- Exact uniqueness of fixed points of `(1/4) T_4`: `u = (1/4) u ∘ T_4 ⇒ u = 0`. -/
theorem t4_contraction_eq_zero {n : ℕ} {u : Fin (3 ^ n) → ℝ}
    (hu : ∀ y, u y = (1 / 4 : ℝ) * u (T4Map n y)) : ∀ y, u y = 0 := by
  have hge : ∀ y, 0 ≤ u y := t4_contraction_nonneg (fun y => (hu y).ge)
  have hle : ∀ y, 0 ≤ -u y := t4_contraction_nonneg (fun y => by linarith [hu y])
  intro y
  linarith [hge y, hle y]

/-- Exact specification characterization of `taoK2Step`. -/
theorem taoK2Step_eq_of_spec {n : ℕ} {f : Fin (3 ^ n) → ℝ} {g : Fin (3 ^ (n + 1)) → ℝ}
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (T4Map (n + 1) y) + k2Branch f y) :
    g = taoK2Step f := by
  funext y
  have hzero : ∀ z, g z - taoK2Step f z = 0 := by
    apply t4_contraction_eq_zero
    intro z
    linarith [hg z, taoK2Step_eq_quarter_T4_add_k2Branch f z]
  linarith [hzero y]

/-- **Subsolution Comparison Principle for `K_2`**: any `w` satisfying
`w y ≤ (1/4) w(T_4 y) + k2Branch f y` everywhere satisfies `w y ≤ taoK2Step f y` everywhere! -/
theorem le_taoK2Step_of_subsolution {n : ℕ} {f : Fin (3 ^ n) → ℝ} {w : Fin (3 ^ (n + 1)) → ℝ}
    (hw : ∀ y, w y ≤ (1 / 4 : ℝ) * w (T4Map (n + 1) y) + k2Branch f y) :
    ∀ y, w y ≤ taoK2Step f y := by
  have hnn : ∀ y, 0 ≤ taoK2Step f y - w y := by
    apply t4_contraction_nonneg
    intro y
    linarith [hw y, taoK2Step_eq_quarter_T4_add_k2Branch f y]
  intro y; linarith [hnn y]

theorem k2Branch_add {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    k2Branch (fun x => f x + g x) y = k2Branch f y + k2Branch g y := by
  unfold k2Branch
  split_ifs <;> ring

theorem k2Branch_smul {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    k2Branch (fun x => c * f x) y = c * k2Branch f y := by
  unfold k2Branch
  split_ifs <;> ring

theorem k2Branch_mono {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (h : ∀ x, f x ≤ g x)
    (y : Fin (3 ^ (n + 1))) : k2Branch f y ≤ k2Branch g y := by
  unfold k2Branch
  split_ifs
  · linarith [h ⟨(4 * (y.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩]
  · linarith [h ⟨(2 * (y.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩]
  · exact le_rfl

theorem k2Branch_nonneg {n : ℕ} {f : Fin (3 ^ n) → ℝ} (h : ∀ x, 0 ≤ f x)
    (y : Fin (3 ^ (n + 1))) : 0 ≤ k2Branch f y := by
  unfold k2Branch
  split_ifs
  · exact mul_nonneg (by norm_num) (h _)
  · exact mul_nonneg (by norm_num) (h _)
  · exact le_rfl

theorem taoK2Step_add {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoK2Step (fun x => f x + g x) = fun y => taoK2Step f y + taoK2Step g y := by
  symm
  apply taoK2Step_eq_of_spec
  intro y
  rw [k2Branch_add]
  linarith [taoK2Step_eq_quarter_T4_add_k2Branch f y, taoK2Step_eq_quarter_T4_add_k2Branch g y]

theorem taoK2Step_smul {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    taoK2Step (fun x => c * f x) = fun y => c * taoK2Step f y := by
  symm
  apply taoK2Step_eq_of_spec
  intro y
  rw [k2Branch_smul, taoK2Step_eq_quarter_T4_add_k2Branch f y]
  ring

theorem taoK2Step_mono {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (h : ∀ x, f x ≤ g x)
    (y : Fin (3 ^ (n + 1))) : taoK2Step f y ≤ taoK2Step g y := by
  apply le_taoK2Step_of_subsolution
  intro z
  linarith [taoK2Step_eq_quarter_T4_add_k2Branch f z, k2Branch_mono h z]

theorem taoK2Iter_smul {n : ℕ} (m : ℕ) (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    taoK2Iter m (fun x => c * f x) = fun y => c * taoK2Iter m f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change taoK2Step (taoK2Iter m (fun x => c * f x)) = fun y => c * taoK2Step (taoK2Iter m f) y
    rw [ih, taoK2Step_smul]

theorem taoK2Iter_mono {n : ℕ} (m : ℕ) {f g : Fin (3 ^ n) → ℝ} (h : ∀ x, f x ≤ g x)
    (y : Fin (3 ^ (n + m))) : taoK2Iter m f y ≤ taoK2Iter m g y := by
  induction m with
  | zero => exact h y
  | succ m ih => exact taoK2Step_mono ih y

theorem taoHaarAvg_taoK2Step {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (taoK2Step f) = taoHaarAvg f :=
  taoHaarAvg_taoNormStepLam (by norm_num : (1 : ℝ) < 2) (by omega : 2 ≤ n + 2) f

theorem taoHaarAvg_taoK2Iter {n : ℕ} (m : ℕ) (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (taoK2Iter m f) = taoHaarAvg f := by
  induction m with
  | zero => rfl
  | succ m ih => exact (taoHaarAvg_taoK2Step _).trans ih

/-! ### Exact Tiling Commutation & `3`-Adic Projection Commutation -/

theorem taoHaarAvg_tilePow {d : ℕ} (k : ℕ) (f : Fin (3 ^ d) → ℝ) :
    taoHaarAvg (tilePow k f) = taoHaarAvg f := by
  rw [taoHaarAvg_eq_avgModPow_sum d]
  have havg : ∀ r : Fin (3 ^ d), avgModPow d (m := k) r (tilePow k f) = f r := by
    intro r
    unfold avgModPow tilePow
    have hfun : (fun t : Fin (3 ^ k) =>
        f ⟨(3 ^ d * t.val + r.val) % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
        fun _ => f r := by
      funext t
      congr 1
      apply Fin.ext; dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hfun, taoHaarAvg_const]
  simp only [havg]
  rfl

theorem taoHaarAvg_tileOne {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (tileOne f) = taoHaarAvg f :=
  taoHaarAvg_tilePow 1 f

theorem projOne_tileOne {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    projOne (tileOne f) = f := by
  funext r
  unfold projOne avgModPow tileOne
  have hfun : (fun t : Fin (3 ^ 1) =>
      f ⟨(3 ^ n * t.val + r.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
      fun _ => f r := by
    funext t
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [hfun, taoHaarAvg_const]

theorem taoHaarAvg_projOne {n : ℕ} (f : Fin (3 ^ (n + 1)) → ℝ) :
    taoHaarAvg (projOne f) = taoHaarAvg f :=
  (taoHaarAvg_eq_avgModPow_sum n f).symm

/-- **Exact Tiling Commutation (`n ≥ 1`)**: `K_2 (tileOne f) = tileOne (K_2 f)`. -/
theorem taoK2Step_tileOne {n : ℕ} (hn : 1 ≤ n) (f : Fin (3 ^ n) → ℝ) :
    taoK2Step (tileOne f) = tileOne (taoK2Step f) := by
  symm
  apply taoK2Step_eq_of_spec
  intro y
  have h3_dvd_succ : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
  set r : Fin (3 ^ (n + 1)) := ⟨y.val % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hT4 : (T4Map (n + 2) y).val % 3 ^ (n + 1) = (T4Map (n + 1) r).val := by
    change ((4 * y.val + 2) % 3 ^ (n + 2)) % 3 ^ (n + 1) = (4 * (y.val % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1)
    have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, by rw [pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hdiv := Nat.div_add_mod y.val (3 ^ (n + 1))
    have hrew : 4 * y.val + 2 = 3 ^ (n + 1) * (4 * (y.val / 3 ^ (n + 1))) + (4 * (y.val % 3 ^ (n + 1)) + 2) := by
      linarith [hdiv]
    rw [hrew, Nat.mul_add_mod]
  have hstep := taoK2Step_eq_quarter_T4_add_k2Branch f r
  have hT4_eq : tileOne (taoK2Step f) (T4Map (n + 2) y) = taoK2Step f (T4Map (n + 1) r) := by
    unfold tileOne; congr 1; exact Fin.ext hT4
  have hbr : k2Branch (tileOne f) y = k2Branch f r := by
    unfold k2Branch tileOne
    have hmod3 : y.val % 3 = r.val % 3 := (Nat.mod_mod_of_dvd y.val h3_dvd_succ).symm
    have hdiv3 : (y.val / 3) % 3 ^ n = r.val / 3 := by
      have hy : y.val = 3 ^ (n + 1) * (y.val / 3 ^ (n + 1)) + r.val := (Nat.div_add_mod _ _).symm
      have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hrew : y.val = 3 * (3 ^ n * (y.val / 3 ^ (n + 1))) + r.val := by
        rw [← mul_assoc, ← h3p]; exact hy
      have hq : y.val / 3 = 3 ^ n * (y.val / 3 ^ (n + 1)) + r.val / 3 := by
        conv_lhs => rw [hrew]
        rw [Nat.mul_add_div (by decide : 0 < 3)]
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have hr_lt : r.val < 3 * 3 ^ n := by have h := r.isLt; omega
      omega
    simp only [hmod3]
    split_ifs with h0 h2
    · congr 2; apply Fin.ext; dsimp only
      have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, by rw [pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have h1 := Nat.div_add_mod (y.val / 3) (3 ^ n)
      have hrew : 4 * (y.val / 3) = 3 ^ n * (4 * ((y.val / 3) / 3 ^ n)) + 4 * (r.val / 3) := by
        linarith [h1, hdiv3]
      rw [hrew, Nat.mul_add_mod]
    · congr 2; apply Fin.ext; dsimp only
      have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, by rw [pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have h1 := Nat.div_add_mod (y.val / 3) (3 ^ n)
      have hrew : 2 * (y.val / 3) + 1 = 3 ^ n * (2 * ((y.val / 3) / 3 ^ n)) + (2 * (r.val / 3) + 1) := by
        linarith [h1, hdiv3]
      rw [hrew, Nat.mul_add_mod]
    · rfl
  change taoK2Step f r = (1 / 4 : ℝ) * tileOne (taoK2Step f) (T4Map (n + 2) y) + k2Branch (tileOne f) y
  rw [hT4_eq, hbr]
  exact hstep

/-- Exact `k`-fold tiling commutation (`n ≥ 1`): `K_2 (tilePow k f) = tilePow k (K_2 f)`
(modulo `Fin (3^(n + k + 1)) ≃ Fin (3^(n + 1 + k))`). -/
theorem taoK2Step_tilePow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + k + 1))) :
    taoK2Step (tilePow k f) y =
      taoK2Step f ⟨y.val % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  induction k with
  | zero =>
    have hfun : tilePow 0 f = f := by
      funext x; unfold tilePow; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt x.isLt
    rw [hfun]
    congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt y.isLt).symm
  | succ k ih =>
    have htile : tilePow (k + 1) f = tileOne (tilePow k f) := by
      funext x; unfold tilePow tileOne; congr 1; apply Fin.ext
      have hdvd : 3 ^ n ∣ 3 ^ (n + k) := Nat.pow_dvd_pow 3 (by omega)
      exact (Nat.mod_mod_of_dvd x.val hdvd).symm
    rw [htile, taoK2Step_tileOne (by omega : 1 ≤ n + k)]
    unfold tileOne
    rw [ih]
    congr 1; apply Fin.ext
    have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + k + 1) := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.mod_mod_of_dvd y.val hdvd

/-- Fiber-averaging bijection for any affine map `x ↦ a * x + b` with `gcd(a, 3) = 1`:
averaging over the `3`-element fiber `3^k * t + z` permutes the output fiber `3^k * t' + (a*z+b) % 3^k`. -/
private theorem sum_fiber_affine {k a b : ℕ} (ha : Nat.Coprime a 3)
    (g : Fin (3 ^ (k + 1)) → ℝ) (z : ℕ) :
    ∑ t : Fin (3 ^ 1),
      g ⟨(a * (3 ^ k * t.val + z) + b) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
    ∑ t : Fin (3 ^ 1),
      g ⟨3 ^ k * t.val + (a * z + b) % 3 ^ k,
        threePow_mul_add_lt t ⟨(a * z + b) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩ := by
  let q := (a * z + b) / 3 ^ k
  let rem := (a * z + b) % 3 ^ k
  let e : Fin (3 ^ 1) → Fin (3 ^ 1) := fun t =>
    ⟨(a * t.val + q) % 3 ^ 1, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hbij : Function.Bijective e := affine_mul_add_bijective (n := 1) (a := a) (b := q) ha
  refine Fintype.sum_bijective e hbij _ _ fun t => ?_
  congr 1; apply Fin.ext
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hdiv : 3 ^ k * q + rem = a * z + b := Nat.div_add_mod (a * z + b) (3 ^ k)
  have hrem_lt : rem < 3 ^ k := Nat.mod_lt _ hpos
  have h1 : a * (3 ^ k * t.val + z) + b = 3 ^ k * (a * t.val + q) + rem := by
    have : a * (3 ^ k * t.val + z) + b = 3 ^ k * (a * t.val) + (a * z + b) := by ring
    rw [this, ← hdiv]; ring
  have hdiv3 : 3 * ((a * t.val + q) / 3) + (a * t.val + q) % 3 = a * t.val + q :=
    Nat.div_add_mod (a * t.val + q) 3
  have h2 : 3 ^ k * (a * t.val + q) + rem =
      3 ^ (k + 1) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by
    have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    calc 3 ^ k * (a * t.val + q) + rem
        = 3 ^ k * (3 * ((a * t.val + q) / 3) + (a * t.val + q) % 3) + rem := by rw [hdiv3]
      _ = (3 ^ k * 3) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by ring
      _ = 3 ^ (k + 1) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by rw [← hpow]
  have hlt : 3 ^ k * ((a * t.val + q) % 3) + rem < 3 ^ (k + 1) := by
    have hmod3 : (a * t.val + q) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    nlinarith
  change (a * (3 ^ k * t.val + z) + b) % 3 ^ (k + 1) = 3 ^ k * ((a * t.val + q) % 3 ^ 1) + rem
  rw [h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rfl

/-- **Exact Projection Commutation (`m + 1 ≥ 1`)**: `projOne (taoK2Step f) = taoK2Step (projOne f)`! -/
theorem projOne_taoK2Step (m : ℕ) (f : Fin (3 ^ (m + 1)) → ℝ) :
    projOne (taoK2Step f) = taoK2Step (projOne f) := by
  apply taoK2Step_eq_of_spec
  intro r
  unfold projOne avgModPow
  have hstep : ∀ t : Fin (3 ^ 1),
      taoK2Step f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩ =
        (1 / 4 : ℝ) * taoK2Step f (T4Map (m + 2) ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩) +
        k2Branch f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩ :=
    fun t => taoK2Step_eq_quarter_T4_add_k2Branch f _
  have hfun : (fun t : Fin (3 ^ 1) => taoK2Step f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩) =
      fun t : Fin (3 ^ 1) =>
        (1 / 4 : ℝ) * taoK2Step f (T4Map (m + 2) ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩) +
        k2Branch f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩ := funext hstep
  rw [hfun, taoHaarAvg_add, taoHaarAvg_const_mul]
  congr 1
  · congr 1
    unfold taoHaarAvg
    congr 1
    exact sum_fiber_affine (k := m + 1) (a := 4) (b := 2) (by decide) (taoK2Step f) r.val
  · unfold k2Branch
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hmod3 : ∀ t : Fin (3 ^ 1), (3 ^ (m + 1) * t.val + r.val) % 3 = r.val % 3 := by
      intro t
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by
        rw [← mul_assoc, ← h3p]
      rw [hrew, Nat.mul_add_mod]
    have hdiv3 : ∀ t : Fin (3 ^ 1), (3 ^ (m + 1) * t.val + r.val) / 3 = 3 ^ m * t.val + r.val / 3 := by
      intro t
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by
        rw [← mul_assoc, ← h3p]
      rw [hrew, Nat.mul_add_div (by decide : 0 < 3)]
    have hmod : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    rcases hmod with hr | hr | hr
    · simp only [hmod3, hr, ↓reduceIte]
      rw [taoHaarAvg_const_mul]
      congr 1
      unfold taoHaarAvg
      congr 1
      simp only [hdiv3]
      exact sum_fiber_affine (k := m) (a := 4) (b := 0) (by decide) f (r.val / 3)
    · simp only [hmod3, hr, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
        taoHaarAvg_const]
    · simp only [hmod3, hr, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [taoHaarAvg_const_mul]
      congr 1
      unfold taoHaarAvg
      congr 1
      simp only [hdiv3]
      exact sum_fiber_affine (k := m) (a := 2) (b := 1) (by decide) f (r.val / 3)

/-! ### All 7 Audited Finitary Martingale Lemmas (`L1`–`L7`, Report BW `[BW1]`) -/

/-- **(L1)**: `h_{m+1} = (1/4) h_{m+1} ∘ T_4 + b_{m+1}` and `h_m > 0`, `b_{m+1} ≥ 0`. -/
theorem hm_L1_spec (m : ℕ) :
    (∀ y : Fin (3 ^ m), 0 < hm m y) ∧
    (∀ y : Fin (3 ^ (m + 1)), 0 ≤ bm m y) ∧
    (∀ y : Fin (3 ^ (m + 1)), hm (m + 1) y = (1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y) + bm m y) := by
  have hpos : ∀ y : Fin (3 ^ m), 0 < hm m y := fun y => taoDensity_pos (by omega : 1 ≤ m + 1) y
  refine ⟨hpos, fun y => k2Branch_nonneg (fun x => (hpos x).le) y, fun y => ?_⟩
  unfold hm bm
  rw [← taoK2Step_taoDensity m]
  exact taoK2Step_eq_quarter_T4_add_k2Branch (taoDensity (m + 1)) y

/-- **(L2)**: Exact expectations `𝔼[h_m] = 1` and `𝔼[b_{m+1}] = 3 / 4`. -/
theorem hm_L2_expectations (m : ℕ) :
    taoHaarAvg (hm m) = 1 ∧ taoHaarAvg (bm m) = 3 / 4 := by
  have h1 : ∀ k : ℕ, taoHaarAvg (hm k) = 1 := by
    intro k
    induction k with
    | zero =>
      have hfun : hm 0 = fun _ => (1 : ℝ) := funext taoDensity_one_eq_one
      rw [hfun, taoHaarAvg_const]
    | succ k ih =>
      unfold hm
      rw [← taoK2Step_taoDensity k, taoHaarAvg_taoK2Step]
      exact ih
  refine ⟨h1 m, ?_⟩
  have hspec := (hm_L1_spec m).2.2
  have havg : taoHaarAvg (hm (m + 1)) =
      (1 / 4 : ℝ) * taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y)) + taoHaarAvg (bm m) := by
    rw [← taoHaarAvg_const_mul, ← taoHaarAvg_add]
    exact congrArg taoHaarAvg (funext hspec)
  rw [taoHaarAvg_comp_T4Map, h1 (m + 1)] at havg
  linarith

/-- Universal exact `L^p` expectation of `k2Branch f` for ANY nonnegative `f` and ANY `p > 0`:
`𝔼[(k2Branch f)^p] = ((1/3) * ((3/4)^p + (3/2)^p)) * 𝔼[f^p]`!
Unifies both (L3) (`p = 2 ⇒ 15/16`) and the `L^{3/2}` shell-energy duality (`p = 3/2`)! -/
theorem taoHaarAvg_k2Branch_rpow {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 < p) :
    taoHaarAvg (fun y : Fin (3 ^ (n + 1)) => (k2Branch f y) ^ p) =
      ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) *
        taoHaarAvg (fun x : Fin (3 ^ n) => (f x) ^ p) := by
  let e3 : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; omega⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ n := by simpa [pow_succ'] using y.isLt
        omega⟩,
        ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by
        apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  unfold taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ n),
      ∑ r : Fin 3, (k2Branch f (e3 (q, r))) ^ p =
        (3 / 4 : ℝ) ^ p * (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p +
        (3 / 2 : ℝ) ^ p * (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p := by
    intro q
    rw [Fin.sum_univ_three]
    have h0 : k2Branch f (e3 (q, 0)) =
        (3 / 4 : ℝ) * f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      simp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by decide : 0 < 3), ↓reduceIte]
    have h1 : k2Branch f (e3 (q, 1)) = 0 := by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
      have hm1 : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : k2Branch f (e3 (q, 2)) =
        (3 / 2 : ℝ) * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
      have hm2 : (3 * q.val + 2) % 3 = 2 := by omega
      have hd2 : (3 * q.val + 2) / 3 = q.val := by omega
      simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [h0, h1, h2, Real.zero_rpow hp.ne', add_zero,
      Real.mul_rpow (by norm_num) (hf _), Real.mul_rpow (by norm_num) (hf _)]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij4 : Function.Bijective (fun q : Fin (3 ^ n) =>
      (⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n))) :=
    affine_mul_add_bijective (a := 4) (b := 0) (by decide)
  have hbij2 : Function.Bijective (fun q : Fin (3 ^ n) =>
      (⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n))) :=
    affine_mul_add_bijective (a := 2) (b := 1) (by decide)
  have hsum4 : ∑ q : Fin (3 ^ n), (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p =
      ∑ x : Fin (3 ^ n), (f x) ^ p :=
    Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : ∑ q : Fin (3 ^ n), (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p =
      ∑ x : Fin (3 ^ n), (f x) ^ p :=
    Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpowR]; ring

/-- **(L3)**: Exact second moment of `b_{m+1}`: `𝔼[b_{m+1}^2] = (15 / 16) * M_m(2)`. -/
theorem hm_L3_bm_sq (m : ℕ) :
    taoHaarAvg (fun y : Fin (3 ^ (m + 1)) => (bm m y) ^ 2) = (15 / 16 : ℝ) * secondMoment m := by
  have h := taoHaarAvg_k2Branch_rpow (fun x => ((hm_L1_spec m).1 x).le) (by norm_num : (0 : ℝ) < 2)
  have hr1 : (fun y : Fin (3 ^ (m + 1)) => (k2Branch (hm m) y) ^ (2 : ℝ)) =
      fun y => (bm m y) ^ 2 := by
    funext y; exact Real.rpow_two (bm m y)
  have hr2 : (fun x : Fin (3 ^ m) => (hm m x) ^ (2 : ℝ)) =
      fun x => (hm m x) ^ 2 := by
    funext x; exact Real.rpow_two (hm m x)
  rw [hr1, hr2] at h
  have hc : (1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ (2 : ℝ) + (3 / 2 : ℝ) ^ (2 : ℝ)) = 15 / 16 := by
    rw [Real.rpow_two, Real.rpow_two]; norm_num
  rw [hc] at h
  exact h

/-- **(L4)**: Exact `L^2` martingale-increment identity AND explicit positive correlation floor:
1. `M_{m+1}(2) - M_m(2) = (8 / 15) * 𝔼[h_{m+1}(T_4 y) * b_{m+1}(y)]`,
2. `0 ≤ M_{m+1}(2) - M_m(2)`,
3. `(1 / 5) * 𝔼[h_m(2x + 1) * h_m(x)] ≤ M_{m+1}(2) - M_m(2)`! -/
theorem hm_L4_shell_energy (m : ℕ) :
    secondMoment (m + 1) - secondMoment m =
      (8 / 15 : ℝ) * taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y) ∧
    0 ≤ secondMoment (m + 1) - secondMoment m ∧
    (1 / 5 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
        hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x) ≤
      secondMoment (m + 1) - secondMoment m := by
  have hspec := (hm_L1_spec m).2.2
  have hsq_fun : (fun y : Fin (3 ^ (m + 1)) => (hm (m + 1) y) ^ 2) =
      fun y => (1 / 16 : ℝ) * (hm (m + 1) (T4Map (m + 1) y)) ^ 2 +
        ((1 / 2 : ℝ) * (hm (m + 1) (T4Map (m + 1) y) * bm m y) + (bm m y) ^ 2) := by
    funext y; rw [hspec y]; ring
  have heq : secondMoment (m + 1) =
      (1 / 16 : ℝ) * secondMoment (m + 1) +
        (1 / 2 : ℝ) * taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y) +
        (15 / 16 : ℝ) * secondMoment m := by
    conv_lhs => unfold secondMoment
    rw [hsq_fun, taoHaarAvg_add, taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_const_mul,
      taoHaarAvg_comp_T4Map (fun y => (hm (m + 1) y) ^ 2), hm_L3_bm_sq]
    change (1 / 16 : ℝ) * secondMoment (m + 1) +
        ((1 / 2 : ℝ) * taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y) +
          (15 / 16 : ℝ) * secondMoment m) = _
    ring
  have hL4 : secondMoment (m + 1) - secondMoment m =
      (8 / 15 : ℝ) * taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y) := by linarith
  have hnn : 0 ≤ secondMoment (m + 1) - secondMoment m := by
    rw [hL4]
    exact mul_nonneg (by norm_num) (taoHaarAvg_nonneg fun y =>
      mul_nonneg ((hm_L1_spec (m + 1)).1 _).le ((hm_L1_spec m).2.1 y))
  have hlb : (1 / 5 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
        hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x) ≤
      secondMoment (m + 1) - secondMoment m := by
    rw [hL4]
    have hpt : ∀ y : Fin (3 ^ (m + 1)),
        bm m (T4Map (m + 1) y) * bm m y ≤ hm (m + 1) (T4Map (m + 1) y) * bm m y := by
      intro y
      have hge : bm m (T4Map (m + 1) y) ≤ hm (m + 1) (T4Map (m + 1) y) := by
        have h1 := (hm_L1_spec m).2.2 (T4Map (m + 1) y)
        have h2 := (hm_L1_spec (m + 1)).1 (T4Map (m + 1) (T4Map (m + 1) y))
        linarith
      exact mul_le_mul_of_nonneg_right hge ((hm_L1_spec m).2.1 y)
    have havg_ge := taoHaarAvg_mono hpt
    -- Restrict sum to y = 3 * q (where bm(3q) = (3/4) hm(4q) and bm(T4(3q)) = (3/2) hm(8q+1))
    have hsum_restrict :
        (3 / 8 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
            hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x) ≤
          taoHaarAvg (fun y => bm m (T4Map (m + 1) y) * bm m y) := by
      let e3 : Fin (3 ^ m) × Fin 3 ≃ Fin (3 ^ (m + 1)) :=
        { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
            have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; omega⟩
          invFun := fun y => (⟨y.val / 3, by
            have hy : y.val < 3 * 3 ^ m := by simpa [pow_succ'] using y.isLt
            omega⟩,
            ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨q, r⟩ => by
            apply Prod.ext <;> apply Fin.ext
            · change (3 * q.val + r.val) / 3 = q.val
              rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
            · change (3 * q.val + r.val) % 3 = r.val
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
      unfold taoHaarAvg
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      have hterm0 : ∀ q : Fin (3 ^ m),
          (9 / 8 : ℝ) * (hm m ⟨(2 * ((4 * q.val) % 3 ^ m) + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            hm m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ≤
          ∑ r : Fin 3, bm m (T4Map (m + 1) (e3 (q, r))) * bm m (e3 (q, r)) := by
        intro q
        rw [Fin.sum_univ_three]
        have hnn1 : 0 ≤ bm m (T4Map (m + 1) (e3 (q, 1))) * bm m (e3 (q, 1)) :=
          mul_nonneg ((hm_L1_spec m).2.1 _) ((hm_L1_spec m).2.1 _)
        have hnn2 : 0 ≤ bm m (T4Map (m + 1) (e3 (q, 2))) * bm m (e3 (q, 2)) :=
          mul_nonneg ((hm_L1_spec m).2.1 _) ((hm_L1_spec m).2.1 _)
        have hb0 : bm m (e3 (q, 0)) =
            (3 / 4 : ℝ) * hm m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          simp only [e3, bm, k2Branch, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right,
            Nat.mul_div_cancel_left _ (by decide : 0 < 3), ↓reduceIte]
        have hbT0 : bm m (T4Map (m + 1) (e3 (q, 0))) =
            (3 / 2 : ℝ) * hm m ⟨(2 * ((4 * q.val) % 3 ^ m) + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          have h3_dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
          have hm2 : ((4 * (3 * q.val) + 2) % 3 ^ (m + 1)) % 3 = 2 := by
            rw [Nat.mod_mod_of_dvd _ h3_dvd]; omega
          have hd2 : ((4 * (3 * q.val) + 2) % 3 ^ (m + 1)) / 3 = (4 * q.val) % 3 ^ m := by
            have hdiv := Nat.div_add_mod (4 * q.val) (3 ^ m)
            have hlt : 3 * ((4 * q.val) % 3 ^ m) + 2 < 3 ^ (m + 1) := by
              rw [pow_succ']; have := Nat.mod_lt (4 * q.val) (Nat.pow_pos (a := 3) (n := m) (by decide)); omega
            have hrew : 4 * (3 * q.val) + 2 =
                3 ^ (m + 1) * ((4 * q.val) / 3 ^ m) + (3 * ((4 * q.val) % 3 ^ m) + 2) := by
              rw [pow_succ']; linarith [hdiv]
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3)]
            simp
          simp only [e3, bm, k2Branch, T4Map, Equiv.coe_fn_mk, Fin.val_zero, add_zero,
            hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [hb0, hbT0]
        linarith
      have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun q _ => hterm0 q
      rw [← Finset.mul_sum] at hsum_ge
      have hbij4 : Function.Bijective (fun q : Fin (3 ^ m) =>
          (⟨(4 * q.val + 0) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m))) :=
        affine_mul_add_bijective (a := 4) (b := 0) (by decide)
      have hsum4 : ∑ q : Fin (3 ^ m),
            hm m ⟨(2 * ((4 * q.val) % 3 ^ m) + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
              hm m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
          ∑ x : Fin (3 ^ m),
            hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x :=
        Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
      rw [hsum4] at hsum_ge
      have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      rw [hpowR]
      have hpos3 : (0 : ℝ) < 1 / (3 * ((3 ^ m : ℕ) : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_ge hpos3.le
      calc (3 / 8 : ℝ) * (1 / ((3 ^ m : ℕ) : ℝ) *
            ∑ x : Fin (3 ^ m), hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x)
          = 1 / (3 * ((3 ^ m : ℕ) : ℝ)) *
              ((9 / 8 : ℝ) * ∑ x : Fin (3 ^ m),
                hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x) := by ring
        _ ≤ _ := hmul
    linarith
  exact ⟨hL4, hnn, hlb⟩

/-- **(L5)**: Exact `3`-adic martingale property `projOne (hm (m + 1)) = hm m` and
`projPow d (hm (d + k)) = hm d` for ALL `d, k : ℕ`! -/
theorem hm_L5_martingale_one (m : ℕ) : projOne (hm (m + 1)) = hm m := by
  induction m with
  | zero =>
    funext r
    have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by have := r.isLt; omega)
    subst hr0
    have havg : projOne (hm 1) ⟨0, by decide⟩ = taoHaarAvg (hm 1) := by
      unfold projOne avgModPow taoHaarAvg
      simp [pow_zero]
    rw [havg, (hm_L2_expectations 1).1]
    exact (taoDensity_one_eq_one _).symm
  | succ m ih =>
    unfold hm
    rw [← taoK2Step_taoDensity (m + 1), projOne_taoK2Step]
    change taoK2Step (projOne (hm (m + 1))) = taoDensity (m + 2)
    rw [ih, ← taoK2Step_taoDensity m]
    rfl

theorem hm_L5_martingale_pow (d k : ℕ) : projPow d (hm (d + k)) = hm d := by
  induction k with
  | zero =>
    funext r
    unfold projPow avgModPow taoHaarAvg
    simp
  | succ k ih =>
    funext r
    have hcomp : projPow d (hm (d + (k + 1))) r = projPow d (projOne (hm (d + k + 1))) r := by
      unfold projPow projOne avgModPow taoHaarAvg
      let eSplit : Fin (3 ^ k) × Fin (3 ^ 1) ≃ Fin (3 ^ (k + 1)) :=
        { toFun := fun p => ⟨3 ^ k * p.2.val + p.1.val, threePow_mul_add_lt p.2 p.1⟩
          invFun := fun t =>
            (⟨t.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
             ⟨t.val / 3 ^ k, by
               have ht : t.val < 3 ^ k * 3 ^ 1 := by simpa [pow_succ] using t.isLt
               exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact ht)⟩)
          left_inv := fun ⟨a, b⟩ => by
            apply Prod.ext <;> apply Fin.ext
            · change (3 ^ k * b.val + a.val) % 3 ^ k = a.val
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
            · change (3 ^ k * b.val + a.val) / 3 ^ k = b.val
              rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt a.isLt, add_zero]
          right_inv := fun t => by apply Fin.ext; exact Nat.div_add_mod t.val (3 ^ k) }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      have hpowR : ((3 ^ (k + 1) : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) * ((3 ^ 1 : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      rw [hpowR]
      have hsum : ∑ x : Fin (3 ^ k), ∑ y : Fin (3 ^ 1),
            hm (d + (k + 1)) ⟨3 ^ d * (eSplit (x, y)).val + r.val, threePow_mul_add_lt _ r⟩ =
          ∑ x : Fin (3 ^ k), ∑ y : Fin (3 ^ 1),
            hm (d + k + 1) ⟨3 ^ (d + k) * y.val + (3 ^ d * x.val + r.val),
              threePow_mul_add_lt y ⟨3 ^ d * x.val + r.val, threePow_mul_add_lt x r⟩⟩ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1; apply Fin.ext
        change 3 ^ d * (3 ^ k * y.val + x.val) + r.val = 3 ^ (d + k) * y.val + (3 ^ d * x.val + r.val)
        rw [pow_add]; ring
      rw [hsum]; ring
    rw [hcomp, hm_L5_martingale_one (d + k)]
    exact congrFun ih r

/-- **(L6)**: Exact Pythagorean orthogonality for ALL `d, k : ℕ`:
`𝔼[(h_{d+k} - tilePow k h_d)^2] = M_{d+k}(2) - M_d(2)`. -/
theorem hm_L6_pythagorean (d k : ℕ) :
    taoHaarAvg (fun y : Fin (3 ^ (d + k)) => (hm (d + k) y - tilePow k (hm d) y) ^ 2) =
      secondMoment (d + k) - secondMoment d := by
  have hexp : (fun y : Fin (3 ^ (d + k)) => (hm (d + k) y - tilePow k (hm d) y) ^ 2) =
      fun y => (hm (d + k) y) ^ 2 + ((-2 : ℝ) * (hm (d + k) y * tilePow k (hm d) y) +
        (tilePow k (hm d) y) ^ 2) := by
    funext y; ring
  have hsq_tile : taoHaarAvg (fun y : Fin (3 ^ (d + k)) => (tilePow k (hm d) y) ^ 2) = secondMoment d := by
    have hfun : (fun y : Fin (3 ^ (d + k)) => (tilePow k (hm d) y) ^ 2) =
        tilePow k (fun x : Fin (3 ^ d) => (hm d x) ^ 2) := rfl
    rw [hfun, taoHaarAvg_tilePow]
    rfl
  have hcross : taoHaarAvg (fun y : Fin (3 ^ (d + k)) => hm (d + k) y * tilePow k (hm d) y) =
      secondMoment d := by
    rw [taoHaarAvg_eq_avgModPow_sum d]
    have hfiber : ∀ r : Fin (3 ^ d),
        avgModPow d (m := k) r (fun y => hm (d + k) y * tilePow k (hm d) y) =
          hm d r * hm d r := by
      intro r
      unfold avgModPow tilePow
      have hfun : (fun t : Fin (3 ^ k) =>
          hm (d + k) ⟨3 ^ d * t.val + r.val, threePow_mul_add_lt t r⟩ *
            hm d ⟨(3 ^ d * t.val + r.val) % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
          fun t : Fin (3 ^ k) =>
            hm d r * hm (d + k) ⟨3 ^ d * t.val + r.val, threePow_mul_add_lt t r⟩ := by
        funext t
        have hmod : (⟨(3 ^ d * t.val + r.val) % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ d)) = r := by
          apply Fin.ext; dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        rw [hmod, mul_comm]
      rw [hfun, taoHaarAvg_const_mul]
      have hmart : taoHaarAvg (fun t : Fin (3 ^ k) =>
            hm (d + k) ⟨3 ^ d * t.val + r.val, threePow_mul_add_lt t r⟩) = hm d r :=
        congrFun (hm_L5_martingale_pow d k) r
      rw [hmart]
    simp only [hfiber, ← sq]
    rfl
  rw [hexp, taoHaarAvg_add, taoHaarAvg_add, taoHaarAvg_const_mul, hcross, hsq_tile]
  unfold secondMoment; ring

/-! ### **(L7)**: Hull–Dobell Single `3^d`-Cycle Theorem for `T_4(z) = 4 z + 2` -/

/-- Exact `3`-adic lifting lemma for `4^(3^d)`:
`4^(3^d) = 1 + u * 3^(d + 1)` with `3 ∤ u` (for all `d : ℕ`). -/
private theorem four_pow_three_pow_mod (d : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ d) = 1 + u * 3 ^ (d + 1) ∧ u % 3 ≠ 0 := by
  induction d with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ d ih =>
    rcases ih with ⟨u, hu, hu3⟩
    have hpow : 4 ^ (3 ^ (d + 1)) = (1 + u * 3 ^ (d + 1)) ^ 3 := by
      calc 4 ^ (3 ^ (d + 1)) = (4 ^ (3 ^ d)) ^ 3 := by rw [pow_succ 3 d, pow_mul]
        _ = (1 + u * 3 ^ (d + 1)) ^ 3 := by rw [hu]
    have hexp : (1 + u * 3 ^ (d + 1)) ^ 3 =
        1 + (u + u ^ 2 * 3 ^ (d + 1) + u ^ 3 * 3 ^ (2 * d + 1)) * 3 ^ (d + 2) := by
      have h1 : 3 * 3 ^ (d + 1) = 3 ^ (d + 2) := (pow_succ' 3 (d + 1)).symm
      have h2 : (3 ^ (d + 1)) ^ 3 = 3 ^ (2 * d + 1) * 3 ^ (d + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h3 : 3 * (3 ^ (d + 1)) ^ 2 = 3 ^ (d + 1) * 3 ^ (d + 2) := by
        rw [← h1]; ring
      calc (1 + u * 3 ^ (d + 1)) ^ 3
          = 1 + u * (3 * 3 ^ (d + 1)) + u ^ 2 * (3 * (3 ^ (d + 1)) ^ 2) + u ^ 3 * (3 ^ (d + 1)) ^ 3 := by ring
        _ = 1 + u * 3 ^ (d + 2) + u ^ 2 * (3 ^ (d + 1) * 3 ^ (d + 2)) + u ^ 3 * (3 ^ (2 * d + 1) * 3 ^ (d + 2)) := by
            rw [h1, h3, h2]
        _ = 1 + (u + u ^ 2 * 3 ^ (d + 1) + u ^ 3 * 3 ^ (2 * d + 1)) * 3 ^ (d + 2) := by ring
    refine ⟨u + u ^ 2 * 3 ^ (d + 1) + u ^ 3 * 3 ^ (2 * d + 1), by rw [hpow, hexp], ?_⟩
    have h3_1 : 3 ∣ 3 ^ (d + 1) := dvd_pow_self 3 (by omega)
    have h3_2 : 3 ∣ 3 ^ (2 * d + 1) := dvd_pow_self 3 (by omega)
    rcases h3_1 with ⟨c1, hc1⟩
    rcases h3_2 with ⟨c2, hc2⟩
    rw [hc1, hc2]
    have hrew : u + u ^ 2 * (3 * c1) + u ^ 3 * (3 * c2) = u + 3 * (u ^ 2 * c1 + u ^ 3 * c2) := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
    exact hu3

/-- Elementary `3`-adic LTE for `4^t - 1`: `3^(d + 1) ∣ 4^t - 1 → 3^d ∣ t`. -/
theorem three_pow_dvd_of_dvd_four_pow_sub_one (d t : ℕ) (hdvd : 3 ^ (d + 1) ∣ 4 ^ t - 1) :
    3 ^ d ∣ t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hdvd_prev : 3 ^ (d + 1) ∣ 4 ^ t - 1 :=
      dvd_trans ⟨3, by rw [pow_succ]⟩ hdvd
    rcases ih hdvd_prev with ⟨q, rfl⟩
    rcases four_pow_three_pow_mod d with ⟨u, hu, hu3⟩
    have h4t : 4 ^ (3 ^ d * q) = (1 + u * 3 ^ (d + 1)) ^ q := by
      rw [pow_mul, hu]
    have hge_all : ∀ k : ℕ, 1 + k * u * 3 ^ (d + 1) ≤ (1 + u * 3 ^ (d + 1)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [pow_succ (1 + u * 3 ^ (d + 1)) k]
        have h1 : (1 + k * u * 3 ^ (d + 1)) * (1 + u * 3 ^ (d + 1)) ≤
            (1 + u * 3 ^ (d + 1)) ^ k * (1 + u * 3 ^ (d + 1)) :=
          Nat.mul_le_mul_right _ ih'
        have h2 : (1 + k * u * 3 ^ (d + 1)) * (1 + u * 3 ^ (d + 1)) =
            1 + (k + 1) * u * 3 ^ (d + 1) + k * u ^ 2 * (3 ^ (d + 1)) ^ 2 := by ring
        omega
    have hmod_q : ∀ k : ℕ, 3 ^ (d + 2) ∣ ((1 + u * 3 ^ (d + 1)) ^ k - (1 + k * u * 3 ^ (d + 1))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hge := hge_all k
        rcases ihk with ⟨c, hc⟩
        have hpow_k : (1 + u * 3 ^ (d + 1)) ^ k = 1 + k * u * 3 ^ (d + 1) + 3 ^ (d + 2) * c := by omega
        have hsq : 3 ^ (d + 2) ∣ (3 ^ (d + 1)) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_dvd_pow 3 (by omega)
        rcases hsq with ⟨s, hs⟩
        have hsucc : (1 + u * 3 ^ (d + 1)) ^ (k + 1) =
            1 + (k + 1) * u * 3 ^ (d + 1) + 3 ^ (d + 2) * (c * (1 + u * 3 ^ (d + 1)) + k * u ^ 2 * s) := by
          calc (1 + u * 3 ^ (d + 1)) ^ (k + 1)
              = (1 + k * u * 3 ^ (d + 1) + 3 ^ (d + 2) * c) * (1 + u * 3 ^ (d + 1)) := by
                  rw [pow_succ, hpow_k]
            _ = 1 + (k + 1) * u * 3 ^ (d + 1) + 3 ^ (d + 2) * (c * (1 + u * 3 ^ (d + 1))) +
                  k * u ^ 2 * (3 ^ (d + 1)) ^ 2 := by ring
            _ = 1 + (k + 1) * u * 3 ^ (d + 1) +
                  3 ^ (d + 2) * (c * (1 + u * 3 ^ (d + 1)) + k * u ^ 2 * s) := by
                  rw [hs]; ring
        refine ⟨c * (1 + u * 3 ^ (d + 1)) + k * u ^ 2 * s, ?_⟩
        omega
    rcases hmod_q q with ⟨c, hc⟩
    have hge_q : 1 + q * u * 3 ^ (d + 1) ≤ 4 ^ (3 ^ d * q) := by
      rw [h4t]; exact hge_all q
    have h4t_eq : 4 ^ (3 ^ d * q) - 1 = q * u * 3 ^ (d + 1) + 3 ^ (d + 2) * c := by
      rw [h4t] at hge_q ⊢; omega
    rw [h4t_eq] at hdvd
    have hdvd_qu : 3 ^ (d + 2) ∣ q * u * 3 ^ (d + 1) := (Nat.dvd_add_left ⟨c, rfl⟩).mp hdvd
    have h3_dvd_qu : 3 ∣ q * u := by
      rw [show 3 ^ (d + 2) = 3 * 3 ^ (d + 1) by rw [pow_succ']] at hdvd_qu
      exact (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by decide) : 0 < 3 ^ (d + 1))).mp hdvd_qu
    have h3_dvd_q : 3 ∣ q := by
      have : (q * u) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_qu
      have : (q % 3 * (u % 3)) % 3 = 0 := by rwa [← Nat.mul_mod]
      have hq3 : q % 3 = 0 := by
        have h1 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
        have h2 : u % 3 = 1 ∨ u % 3 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
      exact Nat.dvd_of_mod_eq_zero hq3
    rcases h3_dvd_q with ⟨q', rfl⟩
    exact ⟨q', by rw [pow_succ]; ring⟩

/-- Closed-form orbit identity: `3 * (T_4^j z).val + 2 ≡ 4^j * (3 * z.val + 2) (mod 3^(d + 1))`. -/
private theorem T4Map_iter_closed_mod (d j : ℕ) (z : Fin (3 ^ d)) :
    (3 * ((T4Map d)^[j] z).val + 2) % 3 ^ (d + 1) = (4 ^ j * (3 * z.val + 2)) % 3 ^ (d + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set w := (T4Map d)^[j] z
    have hmod_w : (3 * (T4Map d w).val + 2) % 3 ^ (d + 1) = (4 * (3 * w.val + 2)) % 3 ^ (d + 1) := by
      change (3 * ((4 * w.val + 2) % 3 ^ d) + 2) % 3 ^ (d + 1) = (4 * (3 * w.val + 2)) % 3 ^ (d + 1)
      have hdiv := Nat.div_add_mod (4 * w.val + 2) (3 ^ d)
      have hrew : 4 * (3 * w.val + 2) =
          3 ^ (d + 1) * ((4 * w.val + 2) / 3 ^ d) + (3 * ((4 * w.val + 2) % 3 ^ d) + 2) := by
        rw [pow_succ']; linarith [hdiv]
      rw [hrew, Nat.mul_add_mod]
    rw [hmod_w, pow_succ' 4 j, mul_assoc, Nat.mul_mod 4, ih, ← Nat.mul_mod 4]

/-- **(L7) Hull–Dobell Single `3^d`-Cycle Theorem**:
For EVERY `d : ℕ` and EVERY `z : Fin (3^d)`, `j ↦ ((T4Map d)^[j.val + 1]) z` is a **bijection**
`Fin (3^d) → Fin (3^d)`! -/
theorem T4Map_orbit_bijective (d : ℕ) (z : Fin (3 ^ d)) :
    Function.Bijective (fun j : Fin (3 ^ d) => (T4Map d)^[j.val + 1] z) := by
  rw [← Finite.injective_iff_bijective]
  have hlt_contra : ∀ i j : Fin (3 ^ d), i.val < j.val →
      (T4Map d)^[i.val + 1] z ≠ (T4Map d)^[j.val + 1] z := by
    intro i j hlt hij
    have h1 := T4Map_iter_closed_mod d (i.val + 1) z
    have h2 := T4Map_iter_closed_mod d (j.val + 1) z
    rw [hij] at h1
    have hmod_eq : (4 ^ (i.val + 1) * (3 * z.val + 2)) % 3 ^ (d + 1) =
        (4 ^ (j.val + 1) * (3 * z.val + 2)) % 3 ^ (d + 1) := h1.symm.trans h2
    set t := j.val - i.val
    have ht_pos : 0 < t := by omega
    have ht_lt : t < 3 ^ d := by have := j.isLt; omega
    have hj_eq : j.val + 1 = i.val + 1 + t := by omega
    have hle : 4 ^ (i.val + 1) * (3 * z.val + 2) ≤ 4 ^ (j.val + 1) * (3 * z.val + 2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hdiff_eq : 4 ^ (j.val + 1) * (3 * z.val + 2) - 4 ^ (i.val + 1) * (3 * z.val + 2) =
        4 ^ (i.val + 1) * (3 * z.val + 2) * (4 ^ t - 1) := by
      have hpow_ge : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
      have hle' : 4 ^ (i.val + 1) * (3 * z.val + 2) ≤ 4 ^ (i.val + 1) * 4 ^ t * (3 * z.val + 2) := by
        simpa [hj_eq, pow_add] using hle
      rw [hj_eq, pow_add]
      zify [hpow_ge, hle']
      ring
    have hdvd_diff : 3 ^ (d + 1) ∣ 4 ^ (j.val + 1) * (3 * z.val + 2) - 4 ^ (i.val + 1) * (3 * z.val + 2) :=
      (Nat.modEq_iff_dvd' hle).mp hmod_eq
    rw [hdiff_eq] at hdvd_diff
    have hcop1 : Nat.Coprime (3 ^ (d + 1)) (4 ^ (i.val + 1)) :=
      ((by decide : Nat.Coprime 3 4).pow_left (d + 1)).pow_right (i.val + 1)
    have hcop2 : Nat.Coprime (3 ^ (d + 1)) (3 * z.val + 2) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_comm]
      have h1 : Nat.Coprime 2 3 := by decide
      simpa [Nat.coprime_add_mul_left_left] using h1
    have hdvd_4t : 3 ^ (d + 1) ∣ 4 ^ t - 1 :=
      (hcop1.mul_right hcop2).dvd_of_dvd_mul_left hdvd_diff
    have hdvd_t : 3 ^ d ∣ t := three_pow_dvd_of_dvd_four_pow_sub_one d t hdvd_4t
    have hle_t : 3 ^ d ≤ t := Nat.le_of_dvd ht_pos hdvd_t
    omega
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd hij (hlt_contra i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (hlt_contra j i hgt)

/-- Exact `mod 3^d` commutation of `T4Map` iterates:
`(((T4Map (d + k))^[j]) y).val % 3^d = (((T4Map d)^[j]) (y mod 3^d)).val`. -/
theorem T4Map_iter_mod (d k j : ℕ) (y : Fin (3 ^ (d + k))) :
    (((T4Map (d + k))^[j]) y).val % 3 ^ d =
      (((T4Map d)^[j]) ⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set w := (T4Map (d + k))^[j] y
    have hdvd : 3 ^ d ∣ 3 ^ (d + k) := Nat.pow_dvd_pow 3 (by omega)
    change ((4 * w.val + 2) % 3 ^ (d + k)) % 3 ^ d =
      (4 * (((T4Map d)^[j]) ⟨y.val % 3 ^ d, _⟩).val + 2) % 3 ^ d
    rw [Nat.mod_mod_of_dvd _ hdvd, ← ih]
    have hdiv := Nat.div_add_mod w.val (3 ^ d)
    have hrew : 4 * w.val + 2 = 3 ^ d * (4 * (w.val / 3 ^ d)) + (4 * (w.val % 3 ^ d) + 2) := by
      linarith [hdiv]
    rw [hrew, Nat.mul_add_mod]

/-- **(L7 Corollary)**: Exact Hull–Dobell average identity:
for ALL `d, k : ℕ` and ALL `y : Fin (3^(d+k))`,
`(1 / 3^d) * ∑ j : Fin (3^d), tilePow k (hm d) (((T4Map (d + k))^[j.val + 1]) y) = 1` identically! -/
theorem hm_L7_hull_dobell_avg_eq_one (d k : ℕ) (y : Fin (3 ^ (d + k))) :
    (1 / ((3 ^ d : ℕ) : ℝ)) *
      ∑ j : Fin (3 ^ d), tilePow k (hm d) (((T4Map (d + k))^[j.val + 1]) y) = 1 := by
  set z : Fin (3 ^ d) := ⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hterm : ∀ j : Fin (3 ^ d),
      tilePow k (hm d) (((T4Map (d + k))^[j.val + 1]) y) = hm d (((T4Map d)^[j.val + 1]) z) := by
    intro j
    unfold tilePow
    congr 1; apply Fin.ext
    exact T4Map_iter_mod d k (j.val + 1) y
  simp only [hterm]
  rw [Fintype.sum_bijective _ (T4Map_orbit_bijective d z)
    (fun j => hm d (((T4Map d)^[j.val + 1]) z)) (hm d) (fun _ => rfl)]
  exact (hm_L2_expectations d).1

end Part1MartingaleAndHullDobell

/-!
===============================================================================
PART 2: BARRIER 13 (`M_m(2) → +∞` UNCONDITIONALLY!) & EXACT `L^{3/2}` DUALITY
===============================================================================
-/

section Part2Barrier13AndL32Duality

/-- **Step 1 of Barrier 13**: pointwise `T_4`-orbit lower bound:
`h_m(T_4 y) ≥ 4^{-(3^d - 1)} * (1 / 3^d) * ∑_{j=1}^{3^d} h_m(T_4^j y)`! -/
theorem hm_T4_ge_pow_orbit_avg (d k : ℕ) (y : Fin (3 ^ (d + k + 1))) :
    (1 / 4 : ℝ) ^ (3 ^ d - 1) *
        ((1 / ((3 ^ d : ℕ) : ℝ)) *
          ∑ j : Fin (3 ^ d), hm (d + k + 1) (((T4Map (d + k + 1))^[j.val + 1]) y)) ≤
      hm (d + k + 1) (T4Map (d + k + 1) y) := by
  have hstep_ge : ∀ (r : ℕ) (z : Fin (3 ^ (d + k + 1))),
      (1 / 4 : ℝ) ^ r * hm (d + k + 1) (((T4Map (d + k + 1))^[r]) z) ≤ hm (d + k + 1) z := by
    intro r
    induction r with
    | zero => intro z; simp
    | succ r ih =>
      intro z
      rw [Function.iterate_succ_apply, pow_succ']
      have h1 := ih (T4Map (d + k + 1) z)
      have h2 : (1 / 4 : ℝ) * hm (d + k + 1) (T4Map (d + k + 1) z) ≤ hm (d + k + 1) z := by
        linarith [(hm_L1_spec (d + k)).2.2 z, (hm_L1_spec (d + k)).2.1 z]
      nlinarith
  have hterm : ∀ j : Fin (3 ^ d),
      (1 / 4 : ℝ) ^ (3 ^ d - 1) * hm (d + k + 1) (((T4Map (d + k + 1))^[j.val + 1]) y) ≤
        hm (d + k + 1) (T4Map (d + k + 1) y) := by
    intro j
    have hj_le : j.val ≤ 3 ^ d - 1 := by have := j.isLt; omega
    have hpow_le : (1 / 4 : ℝ) ^ (3 ^ d - 1) ≤ (1 / 4 : ℝ) ^ j.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_le
    have hpos_hm : 0 ≤ hm (d + k + 1) (((T4Map (d + k + 1))^[j.val + 1]) y) :=
      ((hm_L1_spec (d + k + 1)).1 _).le
    have hrew : ((T4Map (d + k + 1))^[j.val + 1]) y =
        ((T4Map (d + k + 1))^[j.val]) (T4Map (d + k + 1) y) :=
      Function.iterate_succ_apply _ _ _
    rw [hrew]
    exact le_trans (mul_le_mul_of_nonneg_right hpow_le (hrew ▸ hpos_hm))
      (hstep_ge j.val (T4Map (d + k + 1) y))
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hpos3 : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ d : ℕ) : ℝ))
  have hrhs : (1 / ((3 ^ d : ℕ) : ℝ)) * (((3 ^ d : ℕ) : ℝ) * hm (d + k + 1) (T4Map (d + k + 1) y)) =
      hm (d + k + 1) (T4Map (d + k + 1) y) := by field_simp
  rw [hrhs] at hmul
  linarith [show (1 / 4 : ℝ) ^ (3 ^ d - 1) * ((1 / ((3 ^ d : ℕ) : ℝ)) *
      ∑ j : Fin (3 ^ d), hm (d + k + 1) (((T4Map (d + k + 1))^[j.val + 1]) y)) =
      (1 / ((3 ^ d : ℕ) : ℝ)) * ((1 / 4 : ℝ) ^ (3 ^ d - 1) *
      ∑ j : Fin (3 ^ d), hm (d + k + 1) (((T4Map (d + k + 1))^[j.val + 1]) y)) by ring]

/-- Finite Cauchy–Schwarz on `taoHaarAvg`: `|𝔼[f * g]| ≤ √(𝔼[f^2] * 𝔼[g^2])`. -/
theorem abs_taoHaarAvg_mul_le_sqrt {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    |taoHaarAvg (fun y => f y * g y)| ≤
      Real.sqrt (taoHaarAvg (fun y => (f y) ^ 2) * taoHaarAvg (fun y => (g y) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) f g
  have hN_pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hsq : (taoHaarAvg (fun y => f y * g y)) ^ 2 ≤
      taoHaarAvg (fun y => (f y) ^ 2) * taoHaarAvg (fun y => (g y) ^ 2) := by
    unfold taoHaarAvg
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (1 / ((3 ^ n : ℕ) : ℝ)) ^ 2)
    have hlhs : (1 / ((3 ^ n : ℕ) : ℝ) * ∑ y : Fin (3 ^ n), f y * g y) ^ 2 =
        (1 / ((3 ^ n : ℕ) : ℝ)) ^ 2 * (∑ y : Fin (3 ^ n), f y * g y) ^ 2 := by ring
    have hrhs : (1 / ((3 ^ n : ℕ) : ℝ)) ^ 2 * ((∑ y : Fin (3 ^ n), f y ^ 2) * (∑ y : Fin (3 ^ n), g y ^ 2)) =
        (1 / ((3 ^ n : ℕ) : ℝ) * ∑ y : Fin (3 ^ n), f y ^ 2) *
          (1 / ((3 ^ n : ℕ) : ℝ) * ∑ y : Fin (3 ^ n), g y ^ 2) := by ring
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Exact Step-3 quantitative lower bound for Barrier 13 (`d, k : ℕ`):
`(15 / 8) * (M_{d+k+1}(2) - M_{d+k}(2)) ≥ 4^{-(3^d - 1)} * (3/4 - √((15/16) M_{d+k}(2) * (M_{d+k+1}(2) - M_d(2))))`! -/
theorem wall1_barrier13_shell_lower_bound (d k : ℕ) :
    (1 / 4 : ℝ) ^ (3 ^ d - 1) *
        (3 / 4 - Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) *
          (secondMoment (d + k + 1) - secondMoment d))) ≤
      (15 / 8 : ℝ) * (secondMoment (d + k + 1) - secondMoment (d + k)) := by
  set m := d + k + 1
  set A : Fin (3 ^ m) → ℝ := fun y =>
    (1 / ((3 ^ d : ℕ) : ℝ)) * ∑ j : Fin (3 ^ d), hm m (((T4Map m)^[j.val + 1]) y)
  have h1 : ∀ y : Fin (3 ^ m),
      (1 / 4 : ℝ) ^ (3 ^ d - 1) * (A y * bm (d + k) y) ≤ hm m (T4Map m y) * bm (d + k) y := by
    intro y
    have hstep := hm_T4_ge_pow_orbit_avg d k y
    have hb_nn := (hm_L1_spec (d + k)).2.1 y
    have hmul := mul_le_mul_of_nonneg_right hstep hb_nn
    linarith
  have havg1 : (1 / 4 : ℝ) ^ (3 ^ d - 1) * taoHaarAvg (fun y => A y * bm (d + k) y) ≤
      (15 / 8 : ℝ) * (secondMoment m - secondMoment (d + k)) := by
    have hmono := taoHaarAvg_mono h1
    rw [taoHaarAvg_const_mul] at hmono
    have hL4 := (hm_L4_shell_energy (d + k)).1
    linarith
  -- Bound 𝔼[(A - 1)^2] ≤ M_m(2) - M_d(2)
  have hA_sub : ∀ y : Fin (3 ^ m),
      A y - 1 = (1 / ((3 ^ d : ℕ) : ℝ)) *
        ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
          tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) := by
    intro y
    have h7 : (1 / ((3 ^ d : ℕ) : ℝ)) *
        ∑ j : Fin (3 ^ d), tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y) = 1 :=
      hm_L7_hull_dobell_avg_eq_one d (k + 1) y
    calc A y - 1
        = (1 / ((3 ^ d : ℕ) : ℝ)) * ∑ j : Fin (3 ^ d), hm m (((T4Map m)^[j.val + 1]) y) -
          (1 / ((3 ^ d : ℕ) : ℝ)) *
            ∑ j : Fin (3 ^ d), tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y) := by
            rw [h7]
      _ = (1 / ((3 ^ d : ℕ) : ℝ)) *
            ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
              tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hA_sq_pt : ∀ y : Fin (3 ^ m),
      (A y - 1) ^ 2 ≤ (1 / ((3 ^ d : ℕ) : ℝ)) *
        ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
          tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2 := by
    intro y
    rw [hA_sub y]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun _ : Fin (3 ^ d) => (1 : ℝ))
      (fun j : Fin (3 ^ d) => hm m (((T4Map m)^[j.val + 1]) y) -
        tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hpos3 : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (1 / ((3 ^ d : ℕ) : ℝ)) ^ 2)
    have hlhs : ((1 / ((3 ^ d : ℕ) : ℝ)) *
        ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
          tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y))) ^ 2 =
        (1 / ((3 ^ d : ℕ) : ℝ)) ^ 2 *
          (∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
            tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y))) ^ 2 := by ring
    have hrhs : (1 / ((3 ^ d : ℕ) : ℝ)) ^ 2 * (((3 ^ d : ℕ) : ℝ) *
        ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
          tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2) =
        (1 / ((3 ^ d : ℕ) : ℝ)) *
          ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
            tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2 := by field_simp
    linarith
  have hT4_iter_avg : ∀ (r : ℕ) (g : Fin (3 ^ m) → ℝ),
      taoHaarAvg (fun y => g (((T4Map m)^[r]) y)) = taoHaarAvg g := by
    intro r
    induction r with
    | zero => intro g; rfl
    | succ r ih =>
      intro g
      have hfun : (fun y => g (((T4Map m)^[r + 1]) y)) =
          fun y => g (((T4Map m)^[r]) (T4Map m y)) := by
        funext y; rw [Function.iterate_succ_apply]
      rw [hfun, taoHaarAvg_comp_T4Map (fun y => g (((T4Map m)^[r]) y)), ih]
  have hA_L2 : taoHaarAvg (fun y => (A y - 1) ^ 2) ≤ secondMoment m - secondMoment d := by
    have h1' := taoHaarAvg_mono hA_sq_pt
    have hswap : taoHaarAvg (fun y : Fin (3 ^ m) =>
        (1 / ((3 ^ d : ℕ) : ℝ)) *
          ∑ j : Fin (3 ^ d), (hm m (((T4Map m)^[j.val + 1]) y) -
            tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2) =
        (1 / ((3 ^ d : ℕ) : ℝ)) *
          ∑ j : Fin (3 ^ d), taoHaarAvg (fun y : Fin (3 ^ m) =>
            (hm m (((T4Map m)^[j.val + 1]) y) -
              tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2) := by
      unfold taoHaarAvg
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]
      ring
    rw [hswap] at h1'
    have hconst : ∀ j : Fin (3 ^ d),
        taoHaarAvg (fun y : Fin (3 ^ m) =>
          (hm m (((T4Map m)^[j.val + 1]) y) -
            tilePow (k + 1) (hm d) (((T4Map m)^[j.val + 1]) y)) ^ 2) =
        secondMoment m - secondMoment d := by
      intro j
      rw [hT4_iter_avg (j.val + 1) (fun y => (hm m y - tilePow (k + 1) (hm d) y) ^ 2)]
      exact hm_L6_pythagorean d (k + 1)
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1'
    have hpos3 : ((3 ^ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    have hsimp : (1 / ((3 ^ d : ℕ) : ℝ)) * (((3 ^ d : ℕ) : ℝ) * (secondMoment m - secondMoment d)) =
        secondMoment m - secondMoment d := by field_simp
    linarith
  have hsplit : taoHaarAvg (fun y => A y * bm (d + k) y) =
      3 / 4 + taoHaarAvg (fun y => (A y - 1) * bm (d + k) y) := by
    have hfun : (fun y => A y * bm (d + k) y) = fun y => bm (d + k) y + (A y - 1) * bm (d + k) y := by
      funext y; ring
    rw [hfun, taoHaarAvg_add, (hm_L2_expectations (d + k)).2]
  have hcs := abs_taoHaarAvg_mul_le_sqrt (fun y => A y - 1) (bm (d + k))
  rw [hm_L3_bm_sq (d + k)] at hcs
  have hbm_nn : 0 ≤ (15 / 16 : ℝ) * secondMoment (d + k) := by
    have : 0 ≤ secondMoment (d + k) := taoHaarAvg_nonneg fun y => sq_nonneg _
    positivity
  have hprod_le : taoHaarAvg (fun y => (A y - 1) ^ 2) * ((15 / 16 : ℝ) * secondMoment (d + k)) ≤
      (15 / 16 : ℝ) * secondMoment (d + k) * (secondMoment m - secondMoment d) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hA_L2 hbm_nn
  have hsqrt_le : Real.sqrt (taoHaarAvg (fun y => (A y - 1) ^ 2) * ((15 / 16 : ℝ) * secondMoment (d + k))) ≤
      Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) * (secondMoment m - secondMoment d)) :=
    Real.sqrt_le_sqrt hprod_le
  have herr_ge : -(Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) * (secondMoment m - secondMoment d))) ≤
      taoHaarAvg (fun y => (A y - 1) * bm (d + k) y) := by
    have habs := neg_abs_le (taoHaarAvg (fun y => (A y - 1) * bm (d + k) y))
    linarith
  have hmid : 3 / 4 - Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) * (secondMoment m - secondMoment d)) ≤
      taoHaarAvg (fun y => A y * bm (d + k) y) := by linarith
  have hpow4_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 ^ d - 1) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left hmid hpow4_nn) havg1

/-- **HEADLINE THEOREM — BARRIER 13 (`wall1_barrier13_L2_blowup`)**:
10-line finitary proof (zero measure theory!) that `secondMoment m = 𝔼[h_m^2] → +∞`
unconditionally as `m → ∞` (`h_∞ ∉ L^2(ℤ_3)` — ruling out ALL `L^2(ℤ_3)` contraction strategies)! -/
theorem wall1_barrier13_L2_blowup :
    Filter.Tendsto secondMoment Filter.atTop Filter.atTop := by
  have hmono : Monotone secondMoment := by
    refine monotone_nat_of_le_succ fun m => ?_
    linarith [(hm_L4_shell_energy m).2.1]
  have h0_eq : secondMoment 0 = 1 := by
    unfold secondMoment hm
    have hfun : (fun y : Fin (3 ^ 0) => (taoDensity 1 y) ^ 2) = fun _ => (1 : ℝ) := by
      funext y; rw [taoDensity_one_eq_one]; norm_num
    rw [hfun, taoHaarAvg_const]
  rw [Filter.tendsto_atTop_atTop]
  intro B
  by_contra hnot
  push Not at hnot
  -- Since secondMoment is monotone and not eventually ≥ B, it is globally bounded above by max B 1
  set C : ℝ := max B 1
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  have hbdd : ∀ m : ℕ, secondMoment m ≤ C := by
    intro m
    obtain ⟨n, hmn, hnB⟩ := hnot m
    exact le_trans (hmono hmn) (le_trans hnB.le (le_max_left B 1))
  -- Take sSup of the bounded nonempty range of secondMoment
  have hne : (Set.range secondMoment).Nonempty := ⟨secondMoment 0, 0, rfl⟩
  have hbddAbove : BddAbove (Set.range secondMoment) := ⟨C, by rintro _ ⟨m, rfl⟩; exact hbdd m⟩
  set L : ℝ := sSup (Set.range secondMoment)
  have hle_L : ∀ m : ℕ, secondMoment m ≤ L := fun m => le_csSup hbddAbove ⟨m, rfl⟩
  have hL_le_C : L ≤ C := csSup_le hne (by rintro _ ⟨m, rfl⟩; exact hbdd m)
  -- Pick d with L - 1 / (16 * C) < secondMoment d
  have hlt_L : L - 1 / (16 * C) < L := by
    have : 0 < 1 / (16 * C) := by positivity
    linarith
  obtain ⟨y, ⟨d, rfl⟩, hd_gt⟩ := exists_lt_of_lt_csSup hne hlt_L
  -- For EVERY k : ℕ, E_{d + k + 1} ≥ (4 / 15) * (1 / 4)^(3^d - 1) > 0!
  set δ : ℝ := (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ (3 ^ d - 1)
  have hδ_pos : 0 < δ := by positivity
  have hstep_lb : ∀ k : ℕ, δ ≤ secondMoment (d + k + 1) - secondMoment (d + k) := by
    intro k
    have hlb := wall1_barrier13_shell_lower_bound d k
    have hdiff_lt : secondMoment (d + k + 1) - secondMoment d < 1 / (16 * C) := by
      linarith [hle_L (d + k + 1)]
    have hdiff_nn : 0 ≤ secondMoment (d + k + 1) - secondMoment d := by
      have := hmono (show d ≤ d + k + 1 by omega); linarith
    have hprod_lt : (15 / 16 : ℝ) * secondMoment (d + k) *
        (secondMoment (d + k + 1) - secondMoment d) < 1 / 16 := by
      have h1 : (15 / 16 : ℝ) * secondMoment (d + k) ≤ C := by
        have := hbdd (d + k)
        have hnn : 0 ≤ secondMoment (d + k) := by linarith [h0_eq, hmono (Nat.zero_le (d + k))]
        linarith
      calc (15 / 16 : ℝ) * secondMoment (d + k) * (secondMoment (d + k + 1) - secondMoment d)
          ≤ C * (secondMoment (d + k + 1) - secondMoment d) :=
            mul_le_mul_of_nonneg_right h1 hdiff_nn
        _ < C * (1 / (16 * C)) := mul_lt_mul_of_pos_left hdiff_lt hC_pos
        _ = 1 / 16 := by field_simp
    have hsqrt_lt : Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) *
        (secondMoment (d + k + 1) - secondMoment d)) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
    have hpow4_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (3 ^ d - 1) := by positivity
    have h12 : (1 / 4 : ℝ) ^ (3 ^ d - 1) * (1 / 2) ≤
        (15 / 8 : ℝ) * (secondMoment (d + k + 1) - secondMoment (d + k)) := by
      have : (1 / 2 : ℝ) < 3 / 4 - Real.sqrt ((15 / 16 : ℝ) * secondMoment (d + k) *
          (secondMoment (d + k + 1) - secondMoment d)) := by linarith
      nlinarith
    dsimp only [δ]
    linarith
  -- Summing N steps contradicts secondMoment (d + N) ≤ C
  have htel : ∀ N : ℕ, secondMoment d + (N : ℝ) * δ ≤ secondMoment (d + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep_lb N
      rw [show d + (N + 1) = d + N + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  have hNC : C < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  have hd_nn : 0 ≤ secondMoment d := by linarith [h0_eq, hmono (Nat.zero_le d)]
  linarith [htel N, hbdd (d + N)]

/-! ### Exact `L^{3/2}` Affine Contraction / Shell-Energy Duality (`[BW1]`) -/

/-- Exact sharp pointwise inequality (`a, b ≥ 0`, sharp at `a = b`):
`(a + b)^{3/2} - a^{3/2} - b^{3/2} ≤ (2√2 - 2) * (a * b)^{3/4}`. -/
theorem add_rpow_three_halves_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((3 : ℝ) / 2) - a ^ ((3 : ℝ) / 2) - b ^ ((3 : ℝ) / 2) ≤
      (2 * Real.sqrt 2 - 2) * (a * b) ^ ((3 : ℝ) / 4) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  set x : ℝ := a ^ ((1 : ℝ) / 4)
  set y : ℝ := b ^ ((1 : ℝ) / 4)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hax : a = x ^ 4 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hby : b = y ^ 4 := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have ha32 : a ^ ((3 : ℝ) / 2) = x ^ 6 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hb32 : b ^ ((3 : ℝ) / 2) = y ^ 6 := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hab34 : (a * b) ^ ((3 : ℝ) / 4) = x ^ 3 * y ^ 3 := by
    rw [Real.mul_rpow ha hb]
    have h1 : a ^ ((3 : ℝ) / 4) = x ^ 3 := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have h2 : b ^ ((3 : ℝ) / 4) = y ^ 3 := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    rw [h1, h2]
  have hrhs_nn : 0 ≤ x ^ 6 + y ^ 6 + (2 * Real.sqrt 2 - 2) * (x ^ 3 * y ^ 3) := by
    have h1 : 0 ≤ 2 * Real.sqrt 2 - 2 := by linarith
    positivity
  have hsum_sq : ((a + b) ^ ((3 : ℝ) / 2)) ^ 2 = (x ^ 4 + y ^ 4) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha hb)]
    have h3 : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by norm_num
    rw [h3, Real.rpow_natCast, hax, hby]
  have hpoly : (x ^ 6 + y ^ 6 + (2 * Real.sqrt 2 - 2) * (x ^ 3 * y ^ 3)) ^ 2 - (x ^ 4 + y ^ 4) ^ 3 =
      x ^ 3 * y ^ 3 * (x - y) ^ 2 *
        ((4 * Real.sqrt 2 - 4) * (x - y) ^ 4 +
         (24 * Real.sqrt 2 - 27) * x * y * (x - y) ^ 2 +
         (36 * Real.sqrt 2 - 48) * x ^ 2 * y ^ 2) := by
    ring_nf
    rw [hs2_sq]
    ring
  have hpoly_nn : 0 ≤ (x ^ 6 + y ^ 6 + (2 * Real.sqrt 2 - 2) * (x ^ 3 * y ^ 3)) ^ 2 - (x ^ 4 + y ^ 4) ^ 3 := by
    rw [hpoly]
    have hc1 : 0 ≤ 4 * Real.sqrt 2 - 4 := by linarith
    have hc2 : 0 ≤ 24 * Real.sqrt 2 - 27 := by linarith
    have hc3 : 0 ≤ 36 * Real.sqrt 2 - 48 := by linarith
    positivity
  have hmain : (a + b) ^ ((3 : ℝ) / 2) ≤ x ^ 6 + y ^ 6 + (2 * Real.sqrt 2 - 2) * (x ^ 3 * y ^ 3) := by
    have hnn_lhs : 0 ≤ (a + b) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (add_nonneg ha hb) _
    nlinarith [sq_nonneg ((x ^ 6 + y ^ 6 + (2 * Real.sqrt 2 - 2) * (x ^ 3 * y ^ 3)) - (a + b) ^ ((3 : ℝ) / 2))]
  rw [ha32, hb32, hab34]
  linarith

/-- Elementary finite concave Jensen for `z ↦ z^(3/4)` via double Cauchy–Schwarz (zero measure theory):
`𝔼[z^{3/4}] ≤ (𝔼[z])^{3/4}` for all nonnegative `z : Fin (3^n) → ℝ`. -/
theorem taoHaarAvg_rpow_three_fourths_le {n : ℕ} {z : Fin (3 ^ n) → ℝ} (hz : ∀ y, 0 ≤ z y) :
    taoHaarAvg (fun y => (z y) ^ ((3 : ℝ) / 4)) ≤ (taoHaarAvg z) ^ ((3 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  set S34 : ℝ := ∑ y : Fin (3 ^ n), (z y) ^ ((3 : ℝ) / 4)
  set S12 : ℝ := ∑ y : Fin (3 ^ n), (z y) ^ ((1 : ℝ) / 2)
  set S1 : ℝ := ∑ y : Fin (3 ^ n), z y
  have hS34_nn : 0 ≤ S34 := Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hz y) _
  have hS12_nn : 0 ≤ S12 := Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hz y) _
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun y _ => hz y
  -- CS #1: S34^2 ≤ S1 * S12
  have hcs1 : S34 ^ 2 ≤ S1 * S12 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun y : Fin (3 ^ n) => (z y) ^ ((1 : ℝ) / 2))
      (fun y : Fin (3 ^ n) => (z y) ^ ((1 : ℝ) / 4))
    have hprod : (∑ y : Fin (3 ^ n), (z y) ^ ((1 : ℝ) / 2) * (z y) ^ ((1 : ℝ) / 4)) = S34 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : z y = 0
      · rw [hy, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
          Real.zero_rpow (by norm_num), mul_zero]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hz y) (Ne.symm hy))]; norm_num
    have hsq1 : (∑ y : Fin (3 ^ n), ((z y) ^ ((1 : ℝ) / 2)) ^ 2) = S1 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz y)]; norm_num
    have hsq2 : (∑ y : Fin (3 ^ n), ((z y) ^ ((1 : ℝ) / 4)) ^ 2) = S12 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz y)]; norm_num
    rw [hprod, hsq1, hsq2] at h
    exact h
  -- CS #2: S12^2 ≤ S1 * N
  have hcs2 : S12 ^ 2 ≤ S1 * ((3 ^ n : ℕ) : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun y : Fin (3 ^ n) => (z y) ^ ((1 : ℝ) / 2))
      (fun _ : Fin (3 ^ n) => (1 : ℝ))
    have hsq1 : (∑ y : Fin (3 ^ n), ((z y) ^ ((1 : ℝ) / 2)) ^ 2) = S1 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz y)]; norm_num
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [hsq1] at h
    exact h
  -- Combine: S34^4 ≤ S1^3 * N
  have hpow4 : S34 ^ 4 ≤ S1 ^ 3 * ((3 ^ n : ℕ) : ℝ) := by
    have h1 : (S34 ^ 2) ^ 2 ≤ (S1 * S12) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : (S1 * S12) ^ 2 = S1 ^ 2 * S12 ^ 2 := by ring
    have h3 : S1 ^ 2 * S12 ^ 2 ≤ S1 ^ 2 * (S1 * ((3 ^ n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    linarith [show (S34 ^ 2) ^ 2 = S34 ^ 4 by ring, show S1 ^ 2 * (S1 * ((3 ^ n : ℕ) : ℝ)) = S1 ^ 3 * ((3 ^ n : ℕ) : ℝ) by ring]
  -- Divide by N^4: (taoHaarAvg (z^{3/4}))^4 ≤ (taoHaarAvg z)^3
  have havg4 : (taoHaarAvg (fun y => (z y) ^ ((3 : ℝ) / 4))) ^ 4 ≤ (taoHaarAvg z) ^ 3 := by
    unfold taoHaarAvg
    change (1 / ((3 ^ n : ℕ) : ℝ) * S34) ^ 4 ≤ (1 / ((3 ^ n : ℕ) : ℝ) * S1) ^ 3
    have hmul := mul_le_mul_of_nonneg_left hpow4 (by positivity : (0 : ℝ) ≤ (1 / ((3 ^ n : ℕ) : ℝ)) ^ 4)
    have hlhs : (1 / ((3 ^ n : ℕ) : ℝ) * S34) ^ 4 = (1 / ((3 ^ n : ℕ) : ℝ)) ^ 4 * S34 ^ 4 := by ring
    have hrhs : (1 / ((3 ^ n : ℕ) : ℝ)) ^ 4 * (S1 ^ 3 * ((3 ^ n : ℕ) : ℝ)) =
        (1 / ((3 ^ n : ℕ) : ℝ) * S1) ^ 3 := by field_simp
    linarith
  have havg_nn : 0 ≤ taoHaarAvg z := taoHaarAvg_nonneg hz
  have hlhs_nn : 0 ≤ taoHaarAvg (fun y => (z y) ^ ((3 : ℝ) / 4)) :=
    taoHaarAvg_nonneg fun y => Real.rpow_nonneg (hz y) _
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg hlhs_nn 4) havg4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hlhs_nn, ← Real.rpow_mul havg_nn,
    show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
    show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num] at hrpow_le
  exact hrpow_le

/-- **HEADLINE THEOREM — Exact `L^{3/2}` Shell-Energy Duality (`wall1_L32_shell_energy_duality`)**:
1. Exact affine-contraction inequality with `r_{3/2} = √3 / (2√2 - 1) < 19 / 20 < 1`:
   `M_{m+1}(3/2) ≤ r_{3/2} * M_m(3/2) + (8/7) * (2√2 - 2) * ((15/32) * (M_{m+1}(2) - M_m(2)))^{3/4}`.
2. **Duality Criterion**: ANY uniform shell-energy upper bound `∀ m, M_{m+1}(2) - M_m(2) ≤ C_E`
   IMMEDIATELY implies `sup_m M_m(3/2) < ∞` (`∃ B > 0, ∀ m, moment32 m ≤ B`), dual to Barrier 13! -/
theorem wall1_L32_shell_energy_duality :
    let r32 : ℝ := Real.sqrt 3 / (2 * Real.sqrt 2 - 1)
    (0 < r32 ∧ r32 < 19 / 20) ∧
    (∀ m : ℕ, moment32 (m + 1) ≤ r32 * moment32 m +
      (8 / 7 : ℝ) * (2 * Real.sqrt 2 - 2) *
        ((15 / 32 : ℝ) * (secondMoment (m + 1) - secondMoment m)) ^ ((3 : ℝ) / 4)) ∧
    (∀ C_E : ℝ, 0 ≤ C_E → (∀ m : ℕ, secondMoment (m + 1) - secondMoment m ≤ C_E) →
      ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, moment32 m ≤ B) := by
  intro r32
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith
  have hr32_bounds : 0 < r32 ∧ r32 < 19 / 20 := by
    dsimp only [r32]
    refine ⟨div_pos hs3_pos hden_pos, ?_⟩
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hstep : ∀ m : ℕ, moment32 (m + 1) ≤ r32 * moment32 m +
      (8 / 7 : ℝ) * (2 * Real.sqrt 2 - 2) *
        ((15 / 32 : ℝ) * (secondMoment (m + 1) - secondMoment m)) ^ ((3 : ℝ) / 4) := by
    intro m
    set a : Fin (3 ^ (m + 1)) → ℝ := fun y => (1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)
    set b : Fin (3 ^ (m + 1)) → ℝ := bm m
    have ha_nn : ∀ y, 0 ≤ a y := fun y => mul_nonneg (by norm_num) ((hm_L1_spec (m + 1)).1 _).le
    have hb_nn : ∀ y, 0 ≤ b y := (hm_L1_spec m).2.1
    have hpt : ∀ y : Fin (3 ^ (m + 1)),
        (hm (m + 1) y) ^ ((3 : ℝ) / 2) ≤
          (a y) ^ ((3 : ℝ) / 2) + (b y) ^ ((3 : ℝ) / 2) +
            (2 * Real.sqrt 2 - 2) * (a y * b y) ^ ((3 : ℝ) / 4) := by
      intro y
      have h1 := (hm_L1_spec m).2.2 y
      have h2 := add_rpow_three_halves_sub_le (ha_nn y) (hb_nn y)
      change (hm (m + 1) y) ^ ((3 : ℝ) / 2) ≤ _
      rw [h1]
      linarith
    have havg := taoHaarAvg_mono hpt
    rw [taoHaarAvg_add, taoHaarAvg_add, taoHaarAvg_const_mul] at havg
    have ha_avg : taoHaarAvg (fun y => (a y) ^ ((3 : ℝ) / 2)) = (1 / 8 : ℝ) * moment32 (m + 1) := by
      have h14 : (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 8 := by
        have h4 : (1 / 4 : ℝ) = ((1 / 2 : ℝ) ^ 2) := by norm_num
        rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h3 : ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
        rw [h3, Real.rpow_natCast]; norm_num
      have hfun : (fun y => (a y) ^ ((3 : ℝ) / 2)) =
          fun y => (1 / 8 : ℝ) * (hm (m + 1) (T4Map (m + 1) y)) ^ ((3 : ℝ) / 2) := by
        funext y; dsimp only [a]
        rw [Real.mul_rpow (by norm_num) ((hm_L1_spec (m + 1)).1 _).le, h14]
      rw [hfun, taoHaarAvg_const_mul, taoHaarAvg_comp_T4Map (fun y => (hm (m + 1) y) ^ ((3 : ℝ) / 2))]
      rfl
    have hb_avg : taoHaarAvg (fun y => (b y) ^ ((3 : ℝ) / 2)) = (7 / 8 : ℝ) * r32 * moment32 m := by
      have h := taoHaarAvg_k2Branch_rpow (fun x => ((hm_L1_spec m).1 x).le) (by norm_num : (0 : ℝ) < 3 / 2)
      have hcoef : (1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ ((3 : ℝ) / 2) + (3 / 2 : ℝ) ^ ((3 : ℝ) / 2)) =
          (7 / 8 : ℝ) * r32 := by
        have h34 : (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 / 8 := by
          rw [Real.div_rpow (by norm_num) (by norm_num)]
          have h3p : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
              Real.rpow_one, ← Real.sqrt_eq_rpow]
          have h4p : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            norm_num
          rw [h3p, h4p]
        have h32 : (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) := by
          rw [Real.div_rpow (by norm_num) (by norm_num)]
          have h3p : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
              Real.rpow_one, ← Real.sqrt_eq_rpow]
          have h2p : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_one, ← Real.sqrt_eq_rpow]
          rw [h3p, h2p]
        rw [h34, h32]
        dsimp only [r32]
        have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hden_ne : 2 * Real.sqrt 2 - 1 ≠ 0 := hden_pos.ne'
        field_simp
        nlinarith [hs2_sq]
      rw [hcoef] at h
      exact h
    have hjens := taoHaarAvg_rpow_three_fourths_le (fun y => mul_nonneg (ha_nn y) (hb_nn y))
    have hab_avg : taoHaarAvg (fun y => a y * b y) =
        (15 / 32 : ℝ) * (secondMoment (m + 1) - secondMoment m) := by
      have hfun : (fun y => a y * b y) = fun y => (1 / 4 : ℝ) * (hm (m + 1) (T4Map (m + 1) y) * bm m y) := by
        funext y; dsimp only [a, b]; ring
      rw [hfun, taoHaarAvg_const_mul]
      linarith [(hm_L4_shell_energy m).1]
    rw [hab_avg] at hjens
    rw [ha_avg, hb_avg] at havg
    change moment32 (m + 1) ≤ _ at havg
    have hc_nn : 0 ≤ 2 * Real.sqrt 2 - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hjens hc_nn
    linarith
  refine ⟨hr32_bounds, hstep, fun C_E hCE hbound => ?_⟩
  set K : ℝ := (8 / 7 : ℝ) * (2 * Real.sqrt 2 - 2) * ((15 / 32 : ℝ) * C_E) ^ ((3 : ℝ) / 4)
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ 2 * Real.sqrt 2 - 2 := by linarith
    positivity
  set B : ℝ := max 1 (20 * K)
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  refine ⟨B, hB_pos, fun m => ?_⟩
  induction m with
  | zero =>
    have h0 : moment32 0 = 1 := by
      unfold moment32 hm
      have hfun : (fun y : Fin (3 ^ 0) => (taoDensity 1 y) ^ ((3 : ℝ) / 2)) = fun _ => (1 : ℝ) := by
        funext y; rw [taoDensity_one_eq_one, Real.one_rpow]
      rw [hfun, taoHaarAvg_const]
    rw [h0]; exact le_max_left 1 _
  | succ m ih =>
    have hs := hstep m
    have hE_le : ((15 / 32 : ℝ) * (secondMoment (m + 1) - secondMoment m)) ^ ((3 : ℝ) / 4) ≤
        ((15 / 32 : ℝ) * C_E) ^ ((3 : ℝ) / 4) := by
      apply Real.rpow_le_rpow
      · exact mul_nonneg (by norm_num) (hm_L4_shell_energy m).2.1
      · linarith [hbound m]
      · norm_num
    have hc_nn : 0 ≤ (8 / 7 : ℝ) * (2 * Real.sqrt 2 - 2) := by linarith
    have hK_bound : (8 / 7 : ℝ) * (2 * Real.sqrt 2 - 2) *
        ((15 / 32 : ℝ) * (secondMoment (m + 1) - secondMoment m)) ^ ((3 : ℝ) / 4) ≤ K :=
      mul_le_mul_of_nonneg_left hE_le hc_nn
    have hm_nn : 0 ≤ moment32 m := taoHaarAvg_nonneg fun y => Real.rpow_nonneg ((hm_L1_spec m).1 y).le _
    have hB_ge : 20 * K ≤ B := le_max_right 1 _
    have hstep1 : r32 * moment32 m ≤ (19 / 20 : ℝ) * B := by
      calc r32 * moment32 m ≤ (19 / 20 : ℝ) * moment32 m := mul_le_mul_of_nonneg_right hr32_bounds.2.le hm_nn
        _ ≤ (19 / 20 : ℝ) * B := mul_le_mul_of_nonneg_left ih (by norm_num)
    linarith

end Part2Barrier13AndL32Duality

/-!
===============================================================================
PART 3: UNCONDITIONAL NONLINEAR-PF MIN-FLOOR TOWER (`57/100`, `71/100`, `3/4`, `4/5`)
===============================================================================
-/

section Part3NonlinearPFMinFloorTower

/-- `k`-fold iterate `K_2^k` mapping `Fin (3^n) → ℝ` to `Fin (3^(n + k)) → ℝ`. -/
noncomputable def k2Iter : ∀ (k : ℕ) {n : ℕ}, (Fin (3 ^ n) → ℝ) → (Fin (3 ^ (n + k)) → ℝ)
  | 0, _, f => f
  | k + 1, _, f => taoK2Step (k2Iter k f)

theorem k2Iter_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) : k2Iter 0 f = f := rfl

theorem k2Iter_succ (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    k2Iter (k + 1) f = taoK2Step (k2Iter k f) := rfl

theorem k2Iter_hm (n k : ℕ) : k2Iter k (hm n) = hm (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [k2Iter_succ, ih]
    change taoK2Step (taoDensity (n + k + 1)) = taoDensity (n + k + 2)
    exact taoK2Step_taoDensity (n + k)

theorem k2Iter_smul (k : ℕ) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    k2Iter k (fun x => c * f x) = fun y => c * k2Iter k f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [k2Iter_succ, ih, taoK2Step_smul]
    rfl

theorem k2Iter_mono (k : ℕ) {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ y : Fin (3 ^ (n + k)), k2Iter k f y ≤ k2Iter k g y := by
  induction k with
  | zero => exact hfg
  | succ k ih => exact taoK2Step_mono ih

/-- Exact Haar average of `k2Branch f` for ANY (possibly signed) `f : Fin (3^n) → ℝ`:
`𝔼[k2Branch f] = (3 / 4) * 𝔼[f]`. -/
theorem taoHaarAvg_k2Branch {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (k2Branch f) = (3 / 4 : ℝ) * taoHaarAvg f := by
  let e3 : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; omega⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ n := by simpa [pow_succ'] using y.isLt
        omega⟩,
        ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  unfold taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ n),
      ∑ r : Fin 3, k2Branch f (e3 (q, r)) =
        (3 / 4 : ℝ) * f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
        (3 / 2 : ℝ) * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    intro q
    rw [Fin.sum_univ_three]
    have h0 : k2Branch f (e3 (q, 0)) =
        (3 / 4 : ℝ) * f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      simp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by decide : 0 < 3), ↓reduceIte]
    have h1 : k2Branch f (e3 (q, 1)) = 0 := by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
      have hm1 : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : k2Branch f (e3 (q, 2)) =
        (3 / 2 : ℝ) * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
      have hm2 : (3 * q.val + 2) % 3 = 2 := by omega
      have hd2 : (3 * q.val + 2) / 3 = q.val := by omega
      simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [h0, h1, h2, add_zero]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij4 : Function.Bijective (fun q : Fin (3 ^ n) =>
      (⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n))) :=
    affine_mul_add_bijective (a := 4) (b := 0) (by decide)
  have hbij2 : Function.Bijective (fun q : Fin (3 ^ n) =>
      (⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n))) :=
    affine_mul_add_bijective (a := 2) (b := 1) (by decide)
  have hsum4 : ∑ q : Fin (3 ^ n), f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ n), f x :=
    Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : ∑ q : Fin (3 ^ n), f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ n), f x :=
    Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpowR]; ring

/-- Exact Haar-mean preservation of `taoK2Step` for ALL (possibly signed) `f : Fin (3^n) → ℝ`. -/
theorem taoHaarAvg_k2Step {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (taoK2Step f) = taoHaarAvg f := by
  have hfun : taoK2Step f = fun y => (1 / 4 : ℝ) * taoK2Step f (T4Map (n + 1) y) + k2Branch f y :=
    funext (taoK2Step_eq_quarter_T4_add_k2Branch f)
  have havg : taoHaarAvg (taoK2Step f) =
      (1 / 4 : ℝ) * taoHaarAvg (taoK2Step f) + (3 / 4 : ℝ) * taoHaarAvg f := by
    conv_lhs => rw [hfun]
    rw [taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_comp_T4Map, taoHaarAvg_k2Branch]
  linarith

/-- Exact Haar-mean preservation of `k2Iter k` for ALL `k : ℕ` and ALL `f : Fin (3^n) → ℝ`. -/
theorem taoHaarAvg_k2Iter (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (k2Iter k f) = taoHaarAvg f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [k2Iter_succ, taoHaarAvg_k2Step, ih]

/-- General Nonlinear-PF Sub-Eigenvector Theorem:
if `d ≥ 1`, `u : Fin (3^d) → ℝ` is strictly positive, `α > 0`, and
`∀ y : Fin (3^(d+1)), α * tileOne u y ≤ taoK2Step u y`,
then `∃ c > 0, ∀ m ≥ d, ∀ y : Fin (3^m), c * α ^ m ≤ taoDensity (m + 1) y`! -/
theorem min_floor_of_subeigenvector {d : ℕ} (hd : 1 ≤ d) {u : Fin (3 ^ d) → ℝ}
    (hu_pos : ∀ r, 0 < u r) {α : ℝ} (hα : 0 < α)
    (hsub : ∀ y : Fin (3 ^ (d + 1)), α * tileOne u y ≤ taoK2Step u y) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, d ≤ m → ∀ y : Fin (3 ^ m), c * α ^ m ≤ taoDensity (m + 1) y := by
  -- Step 1: Inductive tiled floor α^k * tilePow k u ≤ k2Iter k u for ALL k : ℕ
  have hiter : ∀ (k : ℕ) (y : Fin (3 ^ (d + k))),
      α ^ k * tilePow k u y ≤ k2Iter k u y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp only [pow_zero, one_mul, k2Iter_zero]
      unfold tilePow
      have hy : (⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ d)) = y :=
        Fin.ext (Nat.mod_eq_of_lt y.isLt)
      rw [hy]
    | succ k ih =>
      intro y
      have hmono := taoK2Step_mono ih y
      rw [taoK2Step_smul] at hmono
      dsimp only at hmono
      rw [taoK2Step_tilePow hd k u y] at hmono
      set r' : Fin (3 ^ (d + 1)) := ⟨y.val % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hr' := hsub r'
      have htile_eq : tileOne u r' = tilePow (k + 1) u y := by
        unfold tileOne tilePow
        congr 1; apply Fin.ext; dsimp only [r']
        have hdvd : 3 ^ d ∣ 3 ^ (d + 1) := ⟨3, by rw [pow_succ]⟩
        exact Nat.mod_mod_of_dvd y.val hdvd
      rw [htile_eq] at hr'
      have hpow_nn : 0 ≤ α ^ k := pow_nonneg hα.le k
      have hmul := mul_le_mul_of_nonneg_left hr' hpow_nn
      calc α ^ (k + 1) * tilePow (k + 1) u y
          = α ^ k * (α * tilePow (k + 1) u y) := by rw [pow_succ]; ring
        _ ≤ α ^ k * taoK2Step u r' := hmul
        _ ≤ taoK2Step (k2Iter k u) y := hmono
        _ = k2Iter (k + 1) u y := rfl
  -- Step 2: Compare u with hm d = taoDensity (d + 1)
  have hne : (Finset.univ : Finset (Fin (3 ^ d))).Nonempty := Finset.univ_nonempty
  set uMax : ℝ := Finset.univ.sup' hne u
  set uMin : ℝ := Finset.univ.inf' hne u
  set hMin : ℝ := Finset.univ.inf' hne (hm d)
  have huMin_pos : 0 < uMin := (Finset.lt_inf'_iff hne).mpr fun r _ => hu_pos r
  have huMax_pos : 0 < uMax := by
    rcases hne with ⟨r0, hr0⟩
    exact lt_of_lt_of_le (hu_pos r0) (Finset.le_sup' u hr0)
  have hhMin_pos : 0 < hMin := (Finset.lt_inf'_iff hne).mpr fun r _ => (hm_L1_spec d).1 r
  have hscale : ∀ r : Fin (3 ^ d), (hMin / uMax) * u r ≤ hm d r := by
    intro r
    have h1 : u r ≤ uMax := Finset.le_sup' u (Finset.mem_univ r)
    have h2 : hMin ≤ hm d r := Finset.inf'_le (hm d) (Finset.mem_univ r)
    have h3 : (hMin / uMax) * u r ≤ (hMin / uMax) * uMax :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hhMin_pos.le huMax_pos.le)
    have h4 : (hMin / uMax) * uMax = hMin := div_mul_cancel₀ hMin huMax_pos.ne'
    linarith
  set c : ℝ := (hMin * uMin) / (uMax * α ^ d)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun m hm_ge y => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = d + k := ⟨m - d, by omega⟩
  have hcomp := k2Iter_mono k hscale y
  rw [k2Iter_smul, k2Iter_hm] at hcomp
  dsimp only at hcomp
  have hu_ge : uMin ≤ tilePow k u y := Finset.inf'_le u (Finset.mem_univ _)
  have h1 : α ^ k * uMin ≤ k2Iter k u y :=
    le_trans (mul_le_mul_of_nonneg_left hu_ge (pow_nonneg hα.le k)) (hiter k y)
  have h2 : (hMin / uMax) * (α ^ k * uMin) ≤ hm (d + k) y :=
    le_trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hhMin_pos.le huMax_pos.le)) hcomp
  have hceq : c * α ^ (d + k) = (hMin / uMax) * (α ^ k * uMin) := by
    dsimp only [c]
    rw [pow_add]
    have hαd_ne : α ^ d ≠ 0 := pow_ne_zero d hα.ne'
    have huMax_ne : uMax ≠ 0 := huMax_pos.ne'
    field_simp
  rw [hceq]
  exact h2

/-- Depth-`d` ternary lookup table of `3^d` natural numbers (O(d) kernel lookup, zero recursion blowup). -/
inductive TriTable : ℕ → Type
  | leaf : ℕ → TriTable 0
  | node {d : ℕ} : TriTable d → TriTable d → TriTable d → TriTable (d + 1)

/-- Fast O(d) lookup into a `TriTable d`. -/
def TriTable.get : ∀ {d : ℕ}, TriTable d → ℕ → ℕ
  | 0, .leaf v, _ => v
  | d + 1, .node t0 t1 t2, idx =>
      let p := 3 ^ d
      if idx < p then t0.get idx
      else if idx < 2 * p then t1.get (idx - p)
      else t2.get (idx - 2 * p)

/-- Depth-`d` ternary quantifier checking `f (base + i) = true` for all `i < 3^d`. -/
def allTri : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, f, base => f base
  | d + 1, f, base =>
      let p := 3 ^ d
      allTri d f base && allTri d f (base + p) && allTri d f (base + 2 * p)

theorem allTri_spec (d : ℕ) (f : ℕ → Bool) (base : ℕ) (h : allTri d f base = true) :
    ∀ i : ℕ, i < 3 ^ d → f (base + i) = true := by
  induction d generalizing base with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allTri] using h
  | succ d ih =>
    intro i hi
    simp only [allTri, Bool.and_eq_true] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
    by_cases hlt1 : i < 3 ^ d
    · exact ih base h0 i hlt1
    · by_cases hlt2 : i < 2 * 3 ^ d
      · have hsub := ih (base + 3 ^ d) h1 (i - 3 ^ d) (by omega)
        rwa [show base + 3 ^ d + (i - 3 ^ d) = base + i by omega] at hsub
      · have hsub := ih (base + 2 * 3 ^ d) h2 (i - 2 * 3 ^ d) (by omega)
        rwa [show base + 2 * 3 ^ d + (i - 2 * 3 ^ d) = base + i by omega] at hsub

/-- Integer `4 * k2Branch` forcing for a `TriTable d` certificate vector `u`. -/
def b4Nat (d : ℕ) (u : TriTable d) (y : ℕ) : ℕ :=
  if y % 3 = 0 then 3 * u.get ((4 * (y / 3)) % 3 ^ d)
  else if y % 3 = 2 then 6 * u.get ((2 * (y / 3) + 1) % 3 ^ d)
  else 0

theorem b4Nat_cast_eq (d : ℕ) (u : TriTable d) (y : Fin (3 ^ (d + 1))) :
    (b4Nat d u y.val : ℝ) = 4 * k2Branch (fun r : Fin (3 ^ d) => (u.get r.val : ℝ)) y := by
  unfold b4Nat k2Branch
  split_ifs with h0 h2 <;> push_cast <;> ring

/-- Pure-kernel Boolean verifier for a Nonlinear-PF min-floor certificate `(u, W)` at level `d`
certifying lower ratio `num / den`. -/
def minFloorCertValid (d num den : ℕ) (u : TriTable d) (W : TriTable (d + 1)) : Bool :=
  allTri d (fun r => decide (0 < u.get r)) 0 &&
  allTri (d + 1) (fun y =>
    decide (4 * W.get y ≤ W.get ((4 * y + 2) % 3 ^ (d + 1)) + b4Nat d u y)) 0 &&
  allTri (d + 1) (fun y =>
    decide (num * u.get (y % 3 ^ d) ≤ den * W.get y)) 0

/-- Soundness of `minFloorCertValid`: any verified `(u, W)` certificate immediately yields an
unconditional exponential min-floor `c * (num / den)^m ≤ taoDensity (m + 1) y` for ALL `m ≥ d`! -/
theorem min_floor_of_cert {d num den : ℕ} (hd : 1 ≤ d) (hnum : 0 < num) (hden : 0 < den)
    (u : TriTable d) (W : TriTable (d + 1))
    (hcert : minFloorCertValid d num den u W = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, d ≤ m → ∀ y : Fin (3 ^ m),
      c * ((num : ℝ) / (den : ℝ)) ^ m ≤ taoDensity (m + 1) y := by
  simp only [minFloorCertValid, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hpos_b, hsub_b⟩, hrat_b⟩
  let uR : Fin (3 ^ d) → ℝ := fun r => (u.get r.val : ℝ)
  let WR : Fin (3 ^ (d + 1)) → ℝ := fun y => (W.get y.val : ℝ)
  have hu_pos : ∀ r : Fin (3 ^ d), 0 < uR r := by
    intro r
    have h := allTri_spec d _ 0 hpos_b r.val r.isLt
    simp only [zero_add, decide_eq_true_eq] at h
    exact Nat.cast_pos.mpr h
  have hW_le : ∀ y : Fin (3 ^ (d + 1)), WR y ≤ taoK2Step uR y := by
    apply le_taoK2Step_of_subsolution
    intro y
    have h := allTri_spec (d + 1) _ 0 hsub_b y.val y.isLt
    simp only [zero_add, decide_eq_true_eq] at h
    have hR : (4 : ℝ) * WR y ≤ WR (T4Map (d + 1) y) + (b4Nat d u y.val : ℝ) := by
      have hcast : ((4 * W.get y.val : ℕ) : ℝ) ≤
          ((W.get ((4 * y.val + 2) % 3 ^ (d + 1)) + b4Nat d u y.val : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      push_cast at hcast
      exact hcast
    rw [b4Nat_cast_eq] at hR
    linarith
  have hsub : ∀ y : Fin (3 ^ (d + 1)), ((num : ℝ) / (den : ℝ)) * tileOne uR y ≤ taoK2Step uR y := by
    intro y
    have h := allTri_spec (d + 1) _ 0 hrat_b y.val y.isLt
    simp only [zero_add, decide_eq_true_eq] at h
    have hR : (num : ℝ) * tileOne uR y ≤ (den : ℝ) * WR y := by
      have hcast : ((num * u.get (y.val % 3 ^ d) : ℕ) : ℝ) ≤ ((den * W.get y.val : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      push_cast at hcast
      exact hcast
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hrat : ((num : ℝ) / (den : ℝ)) * tileOne uR y ≤ WR y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenR]
      linarith
    exact le_trans hrat (hW_le y)
  exact min_floor_of_subeigenvector hd hu_pos
    (div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)) hsub

/-! ### Exact Pure-Kernel Certificates for `d = 1, 2, 3, 4` (`57/100`, `71/100`, `3/4`, `4/5`) -/

def certU1 : TriTable 1 :=
  .node (.leaf 1505) (.leaf 376) (.leaf 1118)

def certW1 : TriTable 2 :=
  .node (.node (.leaf 1289) (.leaf 317) (.leaf 643))
    (.node (.leaf 866) (.leaf 322) (.leaf 2338))
    (.node (.leaf 1271) (.leaf 216) (.leaf 1731))

def certU2 : TriTable 2 :=
  .node (.node (.leaf 2308) (.leaf 890) (.leaf 1306))
    (.node (.leaf 1884) (.leaf 577) (.leaf 4106))
    (.node (.leaf 3561) (.leaf 471) (.leaf 2897))

def certW2 : TriTable 3 :=
  .node
    (.node (.node (.leaf 2104) (.leaf 820) (.leaf 1493))
      (.node (.leaf 1344) (.leaf 734) (.leaf 2928))
      (.node (.leaf 3280) (.leaf 336) (.leaf 6243)))
    (.node (.node (.leaf 1645) (.leaf 635) (.leaf 931))
      (.node (.leaf 1721) (.leaf 526) (.leaf 3645))
      (.node (.leaf 2540) (.leaf 430) (.leaf 2066)))
    (.node (.node (.leaf 2938) (.leaf 899) (.leaf 1070))
      (.node (.leaf 1399) (.leaf 411) (.leaf 5473))
      (.node (.leaf 3596) (.leaf 349) (.leaf 4432)))

def certU3 : TriTable 3 :=
  .node
    (.node (.node (.leaf 1016) (.leaf 567) (.leaf 763))
      (.node (.leaf 767) (.leaf 395) (.leaf 1378))
      (.node (.leaf 2267) (.leaf 192) (.leaf 2741)))
    (.node (.node (.leaf 819) (.leaf 348) (.leaf 458))
      (.node (.leaf 889) (.leaf 254) (.leaf 1690))
      (.node (.leaf 1390) (.leaf 222) (.leaf 950)))
    (.node (.node (.leaf 1579) (.leaf 394) (.leaf 572))
      (.node (.leaf 682) (.leaf 205) (.leaf 2810))
      (.node (.leaf 1577) (.leaf 171) (.leaf 1906)))

def certW3 : TriTable 4 :=
  .node
    (.node
      (.node (.node (.leaf 991) (.leaf 605) (.leaf 919))
        (.node (.leaf 622) (.leaf 323) (.leaf 1197))
        (.node (.leaf 2423) (.leaf 147) (.leaf 2115)))
      (.node (.node (.leaf 755) (.leaf 275) (.leaf 364))
        (.node (.leaf 1032) (.leaf 332) (.leaf 1304))
        (.node (.leaf 1071) (.leaf 171) (.leaf 732)))
      (.node (.node (.leaf 1293) (.leaf 584) (.leaf 532))
        (.node (.leaf 724) (.leaf 188) (.leaf 2168))
        (.node (.leaf 1216) (.leaf 181) (.leaf 1470))))
    (.node
      (.node (.node (.leaf 783) (.leaf 437) (.leaf 678))
        (.node (.leaf 591) (.leaf 458) (.leaf 1062))
        (.node (.leaf 1748) (.leaf 193) (.leaf 4253)))
      (.node (.node (.leaf 631) (.leaf 351) (.leaf 354))
        (.node (.leaf 731) (.leaf 247) (.leaf 1604))
        (.node (.leaf 1101) (.leaf 258) (.leaf 1187)))
      (.node (.node (.leaf 1833) (.leaf 304) (.leaf 701))
        (.node (.leaf 526) (.leaf 157) (.leaf 3462))
        (.node (.leaf 1564) (.leaf 131) (.leaf 4144))))
    (.node
      (.node (.node (.leaf 1331) (.leaf 538) (.leaf 588))
        (.node (.leaf 774) (.leaf 304) (.leaf 1375))
        (.node (.leaf 2154) (.leaf 155) (.leaf 2571)))
      (.node (.node (.leaf 666) (.leaf 267) (.leaf 479))
        (.node (.leaf 686) (.leaf 195) (.leaf 2483))
        (.node (.leaf 1406) (.leaf 182) (.leaf 922)))
      (.node (.node (.leaf 1217) (.leaf 391) (.leaf 442))
        (.node (.leaf 639) (.leaf 166) (.leaf 2414))
        (.node (.leaf 2338) (.leaf 159) (.leaf 2898))))

def certU4 : TriTable 4 :=
  .node
    (.node
      (.node (.node (.leaf 5484) (.leaf 2854) (.leaf 5023))
        (.node (.leaf 2954) (.leaf 1620) (.leaf 5732))
        (.node (.leaf 11415) (.leaf 848) (.leaf 10462)))
      (.node (.node (.leaf 3502) (.leaf 1308) (.leaf 1769))
        (.node (.leaf 5477) (.leaf 1545) (.leaf 6452))
        (.node (.leaf 6166) (.leaf 803) (.leaf 3511)))
      (.node (.node (.leaf 6479) (.leaf 2779) (.leaf 2659))
        (.node (.leaf 4083) (.leaf 876) (.leaf 10107))
        (.node (.leaf 6203) (.leaf 1021) (.leaf 6779))))
    (.node
      (.node (.node (.leaf 3842) (.leaf 2500) (.leaf 3346))
        (.node (.leaf 3391) (.leaf 2489) (.leaf 5507))
        (.node (.leaf 10000) (.leaf 918) (.leaf 19025)))
      (.node (.node (.leaf 3278) (.leaf 1600) (.leaf 2069))
        (.node (.leaf 3594) (.leaf 1371) (.leaf 7824))
        (.node (.leaf 5231) (.leaf 1369) (.leaf 5480)))
      (.node (.node (.leaf 9955) (.leaf 1551) (.leaf 3442))
        (.node (.leaf 2809) (.leaf 820) (.leaf 18924))
        (.node (.leaf 7599) (.leaf 702) (.leaf 19633))))
    (.node
      (.node (.node (.leaf 6179) (.leaf 3871) (.leaf 2816))
        (.node (.leaf 3672) (.leaf 1444) (.leaf 6194))
        (.node (.leaf 15485) (.leaf 739) (.leaf 12231)))
      (.node (.node (.leaf 3235) (.leaf 1542) (.leaf 2431))
        (.node (.leaf 3213) (.leaf 961) (.leaf 11680))
        (.node (.leaf 6399) (.leaf 898) (.leaf 5009)))
      (.node (.node (.leaf 5775) (.leaf 1900) (.leaf 2471))
        (.node (.leaf 3314) (.leaf 809) (.leaf 11766))
        (.node (.leaf 11116) (.leaf 828) (.leaf 12848))))

def certW4 : TriTable 5 :=
  .node
    (.node
      (.node
        (.node (.node (.leaf 5249) (.leaf 2303) (.leaf 4544))
          (.node (.leaf 2614) (.leaf 1307) (.leaf 4626))
          (.node (.leaf 9214) (.leaf 791) (.leaf 8881)))
        (.node (.node (.leaf 4586) (.leaf 1055) (.leaf 1584))
          (.node (.leaf 4421) (.leaf 1247) (.leaf 5596))
          (.node (.leaf 4977) (.leaf 758) (.leaf 2834)))
        (.node (.node (.leaf 5230) (.leaf 2243) (.leaf 3329))
          (.node (.leaf 3296) (.leaf 781) (.leaf 9596))
          (.node (.leaf 5117) (.leaf 1061) (.leaf 5472))))
      (.node
        (.node (.node (.leaf 3251) (.leaf 2094) (.leaf 4728))
          (.node (.leaf 3166) (.leaf 2348) (.leaf 6289))
          (.node (.leaf 8072) (.leaf 1134) (.leaf 15358)))
        (.node (.node (.leaf 2646) (.leaf 1500) (.leaf 1914))
          (.node (.leaf 2901) (.leaf 1412) (.leaf 6315))
          (.node (.leaf 4223) (.leaf 1640) (.leaf 5181)))
        (.node (.node (.leaf 12271) (.leaf 1251) (.leaf 4238))
          (.node (.leaf 2267) (.leaf 928) (.leaf 15276))
          (.node (.leaf 9866) (.leaf 622) (.leaf 28697))))
      (.node
        (.node (.node (.leaf 4988) (.leaf 4329) (.leaf 2792))
          (.node (.leaf 2964) (.leaf 1373) (.leaf 5589))
          (.node (.leaf 14495) (.leaf 653) (.leaf 11933)))
        (.node (.node (.leaf 2611) (.leaf 1244) (.leaf 2614))
          (.node (.leaf 3035) (.leaf 812) (.leaf 15519))
          (.node (.leaf 5166) (.leaf 725) (.leaf 5573)))
        (.node (.node (.leaf 5684) (.leaf 2466) (.leaf 2312))
          (.node (.leaf 3481) (.leaf 652) (.leaf 11601))
          (.node (.leaf 8973) (.leaf 870) (.leaf 29667)))))
    (.node
      (.node
        (.node (.node (.leaf 4426) (.leaf 4049) (.leaf 6180))
          (.node (.leaf 3168) (.leaf 1563) (.leaf 5684))
          (.node (.leaf 16198) (.leaf 783) (.leaf 9489)))
        (.node (.node (.leaf 3127) (.leaf 1496) (.leaf 1428))
          (.node (.leaf 5395) (.leaf 1389) (.leaf 5207))
          (.node (.leaf 5049) (.leaf 803) (.leaf 3949)))
        (.node (.node (.leaf 6254) (.leaf 3814) (.leaf 2147))
          (.node (.leaf 4246) (.leaf 706) (.leaf 10100))
          (.node (.leaf 5478) (.leaf 824) (.leaf 7719))))
      (.node
        (.node (.node (.leaf 3101) (.leaf 2451) (.leaf 3172))
          (.node (.leaf 3135) (.leaf 2009) (.leaf 5156))
          (.node (.leaf 8378) (.leaf 792) (.leaf 17798)))
        (.node (.node (.leaf 2975) (.leaf 2240) (.leaf 1729))
          (.node (.leaf 4849) (.leaf 1312) (.leaf 8552))
          (.node (.leaf 5987) (.leaf 1105) (.leaf 7724)))
        (.node (.node (.leaf 9393) (.leaf 1279) (.leaf 2953))
          (.node (.leaf 2553) (.leaf 661) (.leaf 17475))
          (.node (.leaf 6134) (.leaf 566) (.leaf 15848))))
      (.node
        (.node (.node (.leaf 5557) (.leaf 3623) (.leaf 2273))
          (.node (.leaf 4536) (.leaf 1421) (.leaf 8378))
          (.node (.leaf 12501) (.leaf 792) (.leaf 9873)))
        (.node (.node (.leaf 2900) (.leaf 1262) (.leaf 2158))
          (.node (.leaf 3213) (.leaf 775) (.leaf 10220))
          (.node (.leaf 6001) (.leaf 1212) (.leaf 4264)))
        (.node (.node (.leaf 4661) (.leaf 1533) (.leaf 2219))
          (.node (.leaf 3257) (.leaf 725) (.leaf 9498))
          (.node (.leaf 15259) (.leaf 814) (.leaf 10372)))))
    (.node
      (.node
        (.node (.node (.leaf 5648) (.leaf 2823) (.leaf 4055))
          (.node (.leaf 2385) (.leaf 2208) (.leaf 5373))
          (.node (.leaf 11294) (.leaf 684) (.leaf 8445)))
        (.node (.node (.leaf 2827) (.leaf 1220) (.leaf 1719))
          (.node (.leaf 6562) (.leaf 2008) (.leaf 5208))
          (.node (.leaf 6276) (.leaf 648) (.leaf 3332)))
        (.node (.node (.leaf 8835) (.leaf 2458) (.leaf 2632))
          (.node (.leaf 3297) (.leaf 1146) (.leaf 8158))
          (.node (.leaf 5007) (.leaf 824) (.leaf 8485))))
      (.node
        (.node (.node (.leaf 3808) (.leaf 2018) (.leaf 2701))
          (.node (.leaf 2737) (.leaf 3067) (.leaf 4445))
          (.node (.leaf 9807) (.leaf 741) (.leaf 28549)))
        (.node (.node (.leaf 3715) (.leaf 1291) (.leaf 1669))
          (.node (.leaf 3666) (.leaf 1106) (.leaf 9659))
          (.node (.leaf 4881) (.leaf 1348) (.leaf 4424)))
        (.node (.node (.leaf 8036) (.leaf 1369) (.leaf 2778))
          (.node (.leaf 2489) (.leaf 743) (.leaf 23555))
          (.node (.leaf 7799) (.leaf 638) (.leaf 18488))))
      (.node
        (.node (.node (.leaf 8034) (.leaf 3125) (.leaf 2628))
          (.node (.leaf 3170) (.leaf 1165) (.leaf 5000))
          (.node (.leaf 17317) (.leaf 596) (.leaf 17691)))
        (.node (.node (.leaf 3183) (.leaf 1569) (.leaf 1961))
          (.node (.leaf 2593) (.leaf 952) (.leaf 9429))
          (.node (.leaf 8960) (.leaf 916) (.leaf 4043)))
        (.node (.node (.leaf 5493) (.leaf 1949) (.leaf 1994))
          (.node (.leaf 2675) (.leaf 795) (.leaf 16912))
          (.node (.leaf 9835) (.leaf 668) (.leaf 19439)))))

theorem cert_d1_valid : minFloorCertValid 1 57 100 certU1 certW1 = true := by decide

theorem cert_d2_valid : minFloorCertValid 2 71 100 certU2 certW2 = true := by decide

theorem cert_d3_valid : minFloorCertValid 3 3 4 certU3 certW3 = true := by decide

theorem cert_d4_valid : minFloorCertValid 4 4 5 certU4 certW4 = true := by decide

/-- Level-`1` (`mod 3`) Nonlinear-PF floor: `∃ c > 0, ∀ m ≥ 1, ∀ y, c * (57/100)^m ≤ taoDensity (m + 1) y`. -/
theorem wall1_min_floor_d1 :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : Fin (3 ^ m),
      c * (57 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y := by
  simpa using min_floor_of_cert (by decide : 1 ≤ 1) (by decide) (by decide) certU1 certW1 cert_d1_valid

/-- Level-`2` (`mod 9`) Nonlinear-PF floor: `∃ c > 0, ∀ m ≥ 2, ∀ y, c * (71/100)^m ≤ taoDensity (m + 1) y`. -/
theorem wall1_min_floor_d2 :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → ∀ y : Fin (3 ^ m),
      c * (71 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y := by
  simpa using min_floor_of_cert (by decide : 1 ≤ 2) (by decide) (by decide) certU2 certW2 cert_d2_valid

/-- Level-`3` (`mod 27`) Nonlinear-PF floor: `∃ c > 0, ∀ m ≥ 3, ∀ y, c * (3/4)^m ≤ taoDensity (m + 1) y`. -/
theorem wall1_min_floor_d3 :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → ∀ y : Fin (3 ^ m),
      c * (3 / 4 : ℝ) ^ m ≤ taoDensity (m + 1) y := by
  simpa using min_floor_of_cert (by decide : 1 ≤ 3) (by decide) (by decide) certU3 certW3 cert_d3_valid

/-- Level-`4` (`mod 81`) Nonlinear-PF floor: `∃ c > 0, ∀ m ≥ 4, ∀ y, c * (4/5)^m ≤ taoDensity (m + 1) y`
(smashing the naive `2/7` floor by `> 2.8×`!). -/
theorem wall1_min_floor_d4 :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 4 ≤ m → ∀ y : Fin (3 ^ m),
      c * (4 / 5 : ℝ) ^ m ≤ taoDensity (m + 1) y := by
  simpa using min_floor_of_cert (by decide : 1 ≤ 4) (by decide) (by decide) certU4 certW4 cert_d4_valid

/-- **Wall-1 Nonlinear-PF Min-Floor Tower** (Report BP `[BP1]`, Reports BT–BU `[BT1]`, `[BU1]`):
all four unconditional certified exponential floors `(57/100)^m`, `(71/100)^m`, `(3/4)^m`, `(4/5)^m`,
strictly ascending and smashing `2/7` by `> 2.8×`! -/
theorem wall1_min_floor_tower :
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : Fin (3 ^ m), c * (57 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → ∀ y : Fin (3 ^ m), c * (71 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → ∀ y : Fin (3 ^ m), c * (3 / 4 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 4 ≤ m → ∀ y : Fin (3 ^ m), c * (4 / 5 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
    ((2 / 7 : ℝ) * (28 / 10) ≤ (4 / 5 : ℝ)) :=
  ⟨wall1_min_floor_d1, wall1_min_floor_d2, wall1_min_floor_d3, wall1_min_floor_d4, by norm_num⟩

end Part3NonlinearPFMinFloorTower

/-!
===============================================================================
PART 4: BARRIER 12 (FINITE-MODULUS PROFILE-CONE NO-GO) & NON-NORMAL NILPOTENT
        `M_0 = P_0 (P_d K_2) P_0` PSEUDOSPECTRAL TRAP
===============================================================================
-/

section Part4Barrier12AndNilpotentTrap

/-- Canonical corner residue `-1 mod 3^n` (`3^n - 1`) in `Fin (3^n)`. -/
def negOneFin (n : ℕ) : Fin (3 ^ n) :=
  ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩

/-- Strict positivity preservation of `taoK2Step`: if `∀ x, 0 < f x`, then `∀ y, 0 < taoK2Step f y`. -/
theorem taoK2Step_pos {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    ∀ y : Fin (3 ^ (n + 1)), 0 < taoK2Step f y := by
  have hnn : ∀ y : Fin (3 ^ (n + 1)), 0 ≤ taoK2Step f y := by
    intro y
    have h0 : taoK2Step (fun _ : Fin (3 ^ n) => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      symm
      apply taoK2Step_eq_of_spec
      intro z
      unfold k2Branch
      split_ifs <;> ring
    have hmono := taoK2Step_mono (fun x => (hf x).le) y
    rw [h0] at hmono
    exact hmono
  have hne : (Finset.univ : Finset (Fin (3 ^ n))).Nonempty := Finset.univ_nonempty
  set c : ℝ := Finset.univ.inf' hne f
  have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).mpr fun x _ => hf x
  have hge_c : ∀ x : Fin (3 ^ n), c ≤ f x := fun x => Finset.inf'_le f (Finset.mem_univ x)
  have hbr_0 : ∀ z : Fin (3 ^ (n + 1)), z.val % 3 = 0 → (3 / 4 : ℝ) * c ≤ k2Branch f z := by
    intro z hz
    unfold k2Branch
    simp only [hz, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hge_c _) (by norm_num)
  have hbr_2 : ∀ z : Fin (3 ^ (n + 1)), z.val % 3 = 2 → (3 / 2 : ℝ) * c ≤ k2Branch f z := by
    intro z hz
    unfold k2Branch
    simp only [hz, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hge_c _) (by norm_num)
  intro y
  have hmod : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  have hy_eq := taoK2Step_eq_quarter_T4_add_k2Branch f y
  rcases hmod with h0 | h1 | h2
  · have hb := hbr_0 y h0
    have hT := hnn (T4Map (n + 1) y)
    linarith
  · have hT_mod : (T4Map (n + 1) y).val % 3 = 0 := by
      change ((4 * y.val + 2) % 3 ^ (n + 1)) % 3 = 0
      have h3_dvd : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ h3_dvd]
      omega
    have hT_eq := taoK2Step_eq_quarter_T4_add_k2Branch f (T4Map (n + 1) y)
    have hT_nn := hnn (T4Map (n + 1) (T4Map (n + 1) y))
    have hT_br := hbr_0 (T4Map (n + 1) y) hT_mod
    have hbr_nn : 0 ≤ k2Branch f y := by
      unfold k2Branch; simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl
    linarith
  · have hb := hbr_2 y h2
    have hT := hnn (T4Map (n + 1) y)
    linarith

/-- Strict positivity preservation of `k2Iter s`. -/
theorem k2Iter_pos (s : ℕ) {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    ∀ y : Fin (3 ^ (n + s)), 0 < k2Iter s f y := by
  induction s with
  | zero => exact hf
  | succ s ih => exact taoK2Step_pos ih

/-- Exact strict corner spike at `-1 mod 3^(n+1)`:
for ANY positive `f : Fin (3^n) → ℝ`, `(3 / 2) * f (-1) < taoK2Step f (-1)`! -/
theorem taoK2Step_negOne_gt {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    (3 / 2 : ℝ) * f (negOneFin n) < taoK2Step f (negOneFin (n + 1)) := by
  have heq := taoK2Step_eq_quarter_T4_add_k2Branch f (negOneFin (n + 1))
  have hT_pos : 0 < taoK2Step f (T4Map (n + 1) (negOneFin (n + 1))) := taoK2Step_pos hf _
  have hbr : k2Branch f (negOneFin (n + 1)) = (3 / 2 : ℝ) * f (negOneFin n) := by
    unfold k2Branch negOneFin
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    have hpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
    have hmod3 : (3 ^ (n + 1) - 1) % 3 = 2 := by omega
    have hdiv3 : (3 ^ (n + 1) - 1) / 3 = 3 ^ n - 1 := by omega
    simp only [hmod3, hdiv3, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    congr 2
    apply Fin.ext; dsimp only
    have hrew : 2 * (3 ^ n - 1) + 1 = 3 ^ n * 1 + (3 ^ n - 1) := by omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  linarith

/-- Iterated strict corner spike: for ALL `s ≥ 1` and ANY positive `f : Fin (3^n) → ℝ`,
`(3 / 2)^s * f (-1) < k2Iter s f (-1)`! -/
theorem k2Iter_negOne_gt {n s : ℕ} (hs : 1 ≤ s) {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) :
    (3 / 2 : ℝ) ^ s * f (negOneFin n) < k2Iter s f (negOneFin (n + s)) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  induction k with
  | zero =>
    simpa [k2Iter] using taoK2Step_negOne_gt hf
  | succ k ih =>
    have hstep := taoK2Step_negOne_gt (k2Iter_pos (k + 1) hf)
    have hih := ih (by omega)
    rw [k2Iter_succ]
    calc (3 / 2 : ℝ) ^ (k + 1 + 1) * f (negOneFin n)
        = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (k + 1) * f (negOneFin n)) := by rw [pow_succ']; ring
      _ < (3 / 2 : ℝ) * k2Iter (k + 1) f (negOneFin (n + (k + 1))) :=
          mul_lt_mul_of_pos_left hih (by norm_num)
      _ < taoK2Step (k2Iter (k + 1) f) (negOneFin (n + (k + 1) + 1)) := hstep

/-- Exact `mod 3^d` residue of `negOneFin (d + s)`: `(3^(d+s) - 1) % 3^d = 3^d - 1`. -/
theorem tilePow_negOneFin (d s : ℕ) (u : Fin (3 ^ d) → ℝ) :
    tilePow s u (negOneFin (d + s)) = u (negOneFin d) := by
  unfold tilePow negOneFin
  congr 1; apply Fin.ext; dsimp only
  have h1 : 0 < 3 ^ d := Nat.pow_pos (by decide)
  have h2 : 0 < 3 ^ s := Nat.pow_pos (by decide)
  have hrew : 3 ^ (d + s) - 1 = 3 ^ d * (3 ^ s - 1) + (3 ^ d - 1) := by
    rw [pow_add]
    zify [show 1 ≤ 3 ^ d * 3 ^ s by nlinarith, show 1 ≤ 3 ^ s by omega, show 1 ≤ 3 ^ d by omega]
    ring
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Positive `mod 3^d` profile-cone membership predicate `Cone(lo, hi)`. -/
def InProfileCone (d : ℕ) (lo hi : Fin (3 ^ d) → ℝ) {m : ℕ} (f : Fin (3 ^ (d + m)) → ℝ) : Prop :=
  ∀ y : Fin (3 ^ (d + m)),
    lo ⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * taoHaarAvg f ≤ f y ∧
    f y ≤ hi ⟨y.val % 3 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * taoHaarAvg f

/-- **Barrier 12 — Part (a)**: Strict upper Perron–Frobenius envelope blow-up `β_d^*(K_2^s) > (3/2)^s > 1`
for ALL `d ≥ 1`, ALL `s ≥ 1`, and ALL positive profiles `u : Fin (3^d) → ℝ`! -/
theorem wall1_barrier12_beta_gt_three_halves_pow {d s : ℕ} (hs : 1 ≤ s)
    {u : Fin (3 ^ d) → ℝ} (hu : ∀ r, 0 < u r) {β : ℝ}
    (hβ : ∀ y : Fin (3 ^ (d + s)), k2Iter s u y ≤ β * tilePow s u y) :
    (3 / 2 : ℝ) ^ s < β := by
  have h1 := k2Iter_negOne_gt hs hu
  have h2 := hβ (negOneFin (d + s))
  rw [tilePow_negOneFin] at h2
  have hlt : (3 / 2 : ℝ) ^ s * u (negOneFin d) < β * u (negOneFin d) := lt_of_lt_of_le h1 h2
  exact lt_of_mul_lt_mul_right hlt (hu (negOneFin d)).le

/-- **Barrier 12 — Part (b)**: Strict lower Perron–Frobenius envelope deficit `α_d^*(K_2^s) < 1`
for ALL `d ≥ 1`, ALL `s ≥ 1`, and ALL positive profiles `u : Fin (3^d) → ℝ`! -/
theorem wall1_barrier12_alpha_lt_one {d s : ℕ} (hs : 1 ≤ s)
    {u : Fin (3 ^ d) → ℝ} (hu : ∀ r, 0 < u r) {α : ℝ}
    (hα : ∀ y : Fin (3 ^ (d + s)), α * tilePow s u y ≤ k2Iter s u y) :
    α < 1 := by
  by_contra hge
  push Not at hge
  have hle : ∀ y : Fin (3 ^ (d + s)), tilePow s u y ≤ k2Iter s u y := by
    intro y
    have hpos : 0 < tilePow s u y := hu _
    calc tilePow s u y = 1 * tilePow s u y := (one_mul _).symm
      _ ≤ α * tilePow s u y := mul_le_mul_of_nonneg_right hge hpos.le
      _ ≤ k2Iter s u y := hα y
  have hdiff_sum : ∑ y : Fin (3 ^ (d + s)), (k2Iter s u y - tilePow s u y) = 0 := by
    have havg : taoHaarAvg (fun y => k2Iter s u y - tilePow s u y) = 0 := by
      have hsub : (fun y => k2Iter s u y - tilePow s u y) =
          fun y => k2Iter s u y + (-1 : ℝ) * tilePow s u y := by funext y; ring
      rw [hsub, taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_k2Iter, taoHaarAvg_tilePow]
      ring
    unfold taoHaarAvg at havg
    have hpos : (0 : ℝ) < 1 / ((3 ^ (d + s) : ℕ) : ℝ) := by positivity
    exact (mul_eq_zero.mp havg).resolve_left hpos.ne'
  have hall_eq : ∀ y : Fin (3 ^ (d + s)), k2Iter s u y = tilePow s u y := by
    intro y
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sub_nonneg.mpr (hle z))).mp hdiff_sum y (Finset.mem_univ y)
    linarith
  have hspike := k2Iter_negOne_gt hs hu
  rw [hall_eq (negOneFin (d + s)), tilePow_negOneFin] at hspike
  have hpow_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ s := one_lt_pow₀ (by norm_num) (by omega)
  have hmul_gt : u (negOneFin d) < (3 / 2 : ℝ) ^ s * u (negOneFin d) := by
    nlinarith [hu (negOneFin d)]
  linarith

/-- **BARRIER 12 — Finite-Modulus Profile-Cone No-Go Theorem** (Reports BT `[BT1]`, BU `[BU1]`):
For ALL `d ≥ 1` and ALL `s ≥ 1`:
1. Every lower profile ratio satisfies **`α < 1`** (strictly below `1`!),
2. Every upper profile ratio satisfies **`(3 / 2)^s < β`** (strictly above `(3/2)^s > 1`!),
3. **NO nonempty positive `mod 3^d` profile cone `Cone(lo, hi)` is `K_2^s`-invariant**:
   for ANY profiles `lo, hi : Fin (3^d) → ℝ`, ANY `m_0 : ℕ`, and ANY positive seed
   `f_0 : Fin (3^(d + m_0)) → ℝ`, there exists `t : ℕ` such that `K_2^{s * t} f_0` escapes
   `InProfileCone d lo hi`! -/
theorem wall1_barrier12_no_invariant_profile_cone (d s : ℕ) (hs : 1 ≤ s) :
    (∀ (u : Fin (3 ^ d) → ℝ), (∀ r, 0 < u r) → ∀ α : ℝ,
      (∀ y : Fin (3 ^ (d + s)), α * tilePow s u y ≤ k2Iter s u y) → α < 1) ∧
    (∀ (u : Fin (3 ^ d) → ℝ), (∀ r, 0 < u r) → ∀ β : ℝ,
      (∀ y : Fin (3 ^ (d + s)), k2Iter s u y ≤ β * tilePow s u y) → (3 / 2 : ℝ) ^ s < β) ∧
    (∀ (lo hi : Fin (3 ^ d) → ℝ) (m0 : ℕ) (f0 : Fin (3 ^ (d + m0)) → ℝ),
      (∀ y, 0 < f0 y) →
      ∃ t : ℕ, ¬ InProfileCone d lo hi (m := m0 + s * t)
        (fun y => k2Iter (s * t) f0 ⟨y.val, by rw [add_assoc]; exact y.isLt⟩)) := by
  refine ⟨fun u hu α hα => wall1_barrier12_alpha_lt_one hs hu hα,
    fun u hu β hβ => wall1_barrier12_beta_gt_three_halves_pow hs hu hβ, ?_⟩
  intro lo hi m0 f0 hf0
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin (3 ^ d))).Nonempty := Finset.univ_nonempty
  set H : ℝ := max 0 (Finset.univ.sup' hne hi)
  have hH_nn : 0 ≤ H := le_max_left 0 _
  have hhi_le : ∀ r : Fin (3 ^ d), hi r ≤ H := fun r =>
    le_trans (Finset.le_sup' hi (Finset.mem_univ r)) (le_max_right 0 _)
  have havg_pos : 0 < taoHaarAvg f0 := by
    unfold taoHaarAvg
    have hsum_pos : 0 < ∑ y : Fin (3 ^ (d + m0)), f0 y :=
      Finset.sum_pos (fun y _ => hf0 y) Finset.univ_nonempty
    positivity
  have hseed_pos : 0 < f0 (negOneFin (d + m0)) := hf0 _
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (H * taoHaarAvg f0 / f0 (negOneFin (d + m0))) + 1)
  have ht1 : 1 ≤ t := by
    have hnn : 0 ≤ 2 * (H * taoHaarAvg f0 / f0 (negOneFin (d + m0))) := by positivity
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [Nat.cast_zero] at ht
    linarith
  have hst : 1 ≤ s * t := Nat.mul_le_mul hs ht1
  have hcone := hall t
  set g : Fin (3 ^ (d + (m0 + s * t))) → ℝ :=
    fun y => k2Iter (s * t) f0 ⟨y.val, by rw [add_assoc]; exact y.isLt⟩
  have hg_avg : taoHaarAvg g = taoHaarAvg f0 := by
    have hbij : Function.Bijective (fun y : Fin (3 ^ (d + (m0 + s * t))) =>
        (⟨y.val, by rw [add_assoc]; exact y.isLt⟩ : Fin (3 ^ (d + m0 + s * t)))) := by
      refine ⟨fun a b hab => Fin.ext (congrArg (fun x : Fin (3 ^ (d + m0 + s * t)) => x.val) hab), fun z =>
        ⟨⟨z.val, by rw [← add_assoc]; exact z.isLt⟩, Fin.ext rfl⟩⟩
    have hsum : ∑ y : Fin (3 ^ (d + (m0 + s * t))), g y =
        ∑ z : Fin (3 ^ (d + m0 + s * t)), k2Iter (s * t) f0 z :=
      Fintype.sum_bijective _ hbij g (k2Iter (s * t) f0) (fun _ => rfl)
    have hpow_eq : ((3 ^ (d + (m0 + s * t)) : ℕ) : ℝ) = ((3 ^ (d + m0 + s * t) : ℕ) : ℝ) := by
      rw [add_assoc]
    calc taoHaarAvg g = 1 / ((3 ^ (d + m0 + s * t) : ℕ) : ℝ) *
            ∑ z : Fin (3 ^ (d + m0 + s * t)), k2Iter (s * t) f0 z := by
            unfold taoHaarAvg; rw [hsum, hpow_eq]
      _ = taoHaarAvg (k2Iter (s * t) f0) := rfl
      _ = taoHaarAvg f0 := taoHaarAvg_k2Iter (s * t) f0
  have hub : k2Iter (s * t) f0 (negOneFin (d + m0 + s * t)) ≤ H * taoHaarAvg f0 := by
    have hpt := (hcone (negOneFin (d + (m0 + s * t)))).2
    rw [hg_avg] at hpt
    have heq_neg : g (negOneFin (d + (m0 + s * t))) =
        k2Iter (s * t) f0 (negOneFin (d + m0 + s * t)) := by
      dsimp only [g, negOneFin]
      congr 1; apply Fin.ext; dsimp only; rw [add_assoc]
    rw [heq_neg] at hpt
    exact le_trans hpt (mul_le_mul_of_nonneg_right (hhi_le _) havg_pos.le)
  have hlb := k2Iter_negOne_gt hst hf0
  have hbern : 1 + (t : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ (s * t) := by
    have h1 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ (s * t) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left t (by omega))
    have h2 : 1 + (t : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ t :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) t
    have h3 : (1 + (1 / 2 : ℝ)) ^ t = (3 / 2 : ℝ) ^ t := by norm_num
    linarith
  have hcontra : (1 + (t : ℝ) / 2) * f0 (negOneFin (d + m0)) < H * taoHaarAvg f0 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbern hseed_pos.le) (lt_of_lt_of_le hlb hub)
  have hbig : H * taoHaarAvg f0 < (1 + (t : ℝ) / 2) * f0 (negOneFin (d + m0)) := by
    have hdiv_lt : H * taoHaarAvg f0 / f0 (negOneFin (d + m0)) < (t : ℝ) / 2 := by linarith
    have hmul := (div_lt_iff₀ hseed_pos).mp hdiv_lt
    linarith
  linarith

/-! ### Non-Normal Nilpotent `M_0 = P_0 (P_d K_2) P_0` Pseudospectral Trap (Report BT `[BT1]`) -/

/-- Projected transfer operator `P_d K_2` on `Fin (3^d) → ℝ`, defined by `projOne (taoK2Step f)`. -/
noncomputable def projK2 (d : ℕ) (f : Fin (3 ^ d) → ℝ) : Fin (3 ^ d) → ℝ :=
  projOne (taoK2Step f)

/-- Zero-mean Haar projection `P_0 f (y) = f y - 𝔼[f]` on `Fin (3^d) → ℝ`. -/
noncomputable def projZeroMean (d : ℕ) (f : Fin (3 ^ d) → ℝ) : Fin (3 ^ d) → ℝ :=
  fun y => f y - taoHaarAvg f

/-- Mean-zero projected transfer operator `M_0 = P_0 (P_d K_2) P_0` on `Fin (3^d) → ℝ`. -/
noncomputable def M0Op (d : ℕ) (f : Fin (3 ^ d) → ℝ) : Fin (3 ^ d) → ℝ :=
  projZeroMean d (projK2 d (projZeroMean d f))

theorem taoHaarAvg_projK2 (d : ℕ) (f : Fin (3 ^ d) → ℝ) :
    taoHaarAvg (projK2 d f) = taoHaarAvg f := by
  unfold projK2
  rw [taoHaarAvg_projOne, taoHaarAvg_k2Step]

theorem taoHaarAvg_projZeroMean (d : ℕ) (f : Fin (3 ^ d) → ℝ) :
    taoHaarAvg (projZeroMean d f) = 0 := by
  unfold projZeroMean
  have hfun : (fun y : Fin (3 ^ d) => f y - taoHaarAvg f) =
      fun y => f y + (-1 : ℝ) * taoHaarAvg f := by funext y; ring
  rw [hfun, taoHaarAvg_add, taoHaarAvg_const]
  ring

theorem projZeroMean_eq_self_of_avg_zero {d : ℕ} {f : Fin (3 ^ d) → ℝ} (hf : taoHaarAvg f = 0) :
    projZeroMean d f = f := by
  funext y; unfold projZeroMean; rw [hf, sub_zero]

theorem taoK2Step_zero_fun (n : ℕ) : taoK2Step (fun _ : Fin (3 ^ n) => (0 : ℝ)) = fun _ => 0 := by
  symm
  apply taoK2Step_eq_of_spec
  intro y; unfold k2Branch; split_ifs <;> ring

/-- Exact one-step intertwining identity:
for ALL `m, k : ℕ` and ALL `g : Fin (3^(m+1)) → ℝ`,
`((projK2 (m + 1))^[k + 1]) g = taoK2Step (((projK2 m)^[k]) (projOne g))`! -/
theorem projK2_iterate_succ_eq (m k : ℕ) (g : Fin (3 ^ (m + 1)) → ℝ) :
    ((projK2 (m + 1))^[k + 1]) g = taoK2Step (((projK2 m)^[k]) (projOne g)) := by
  induction k generalizing g with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    unfold projK2
    exact projOne_taoK2Step m g
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (projK2 (m + 1) g)]
    have hcomm : projOne (projK2 (m + 1) g) = projK2 m (projOne g) := by
      unfold projK2
      rw [projOne_taoK2Step m g]
    rw [hcomm, ← Function.iterate_succ_apply]

/-- **Exact Nilpotency of `projK2 d` on Zero-Mean Functions**:
for ALL `d : ℕ` and ALL `g : Fin (3^d) → ℝ` with `𝔼[g] = 0`, `((projK2 d)^[d]) g = 0`! -/
theorem projK2_pow_eq_zero_of_avg_zero (d : ℕ) :
    ∀ g : Fin (3 ^ d) → ℝ, taoHaarAvg g = 0 → ((projK2 d)^[d]) g = fun _ => 0 := by
  induction d with
  | zero =>
    intro g hg
    simp only [Function.iterate_zero, id_eq]
    funext y
    have hy0 : y = ⟨0, by decide⟩ := Fin.ext (by have := y.isLt; omega)
    subst hy0
    have havg : taoHaarAvg g = g ⟨0, by decide⟩ := by
      unfold taoHaarAvg; simp [pow_zero]
    rw [← havg, hg]
  | succ d ih =>
    intro g hg
    rw [projK2_iterate_succ_eq d d g]
    have hproj_avg : taoHaarAvg (projOne g) = 0 := by rw [taoHaarAvg_projOne, hg]
    rw [ih (projOne g) hproj_avg, taoK2Step_zero_fun]

/-- **Exact Nilpotency of `M_0 = P_0 (P_d K_2) P_0` (`M_0^d = 0` for ALL `d ≥ 1`!)**:
despite having operator norm `> 1.077 > 1`, EVERY eigenvalue of `M_0` is `0` and `M_0^d = 0`! -/
theorem M0Op_nilpotent (d : ℕ) (hd : 1 ≤ d) (f : Fin (3 ^ d) → ℝ) :
    ((M0Op d)^[d]) f = fun _ => 0 := by
  have hiter : ∀ k : ℕ, 1 ≤ k →
      ((M0Op d)^[k]) f = ((projK2 d)^[k]) (projZeroMean d f) ∧
      taoHaarAvg (((M0Op d)^[k]) f) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    induction j with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one]
      have havg_pk : taoHaarAvg (projK2 d (projZeroMean d f)) = 0 := by
        rw [taoHaarAvg_projK2, taoHaarAvg_projZeroMean]
      have hM : M0Op d f = projK2 d (projZeroMean d f) := by
        unfold M0Op; exact projZeroMean_eq_self_of_avg_zero havg_pk
      exact ⟨hM, by rw [hM, havg_pk]⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨hih, havg_ih⟩
      set g := (M0Op d)^[j + 1] f
      have hM : M0Op d g = projK2 d g := by
        unfold M0Op
        rw [projZeroMean_eq_self_of_avg_zero havg_ih]
        exact projZeroMean_eq_self_of_avg_zero (by rw [taoHaarAvg_projK2, havg_ih])
      rw [Function.iterate_succ_apply' (M0Op d) (j + 1) f, hM, hih,
        ← Function.iterate_succ_apply' (projK2 d) (j + 1) (projZeroMean d f)]
      exact ⟨rfl, by rw [Function.iterate_succ_apply', taoHaarAvg_projK2, ← hih, havg_ih]⟩
  rw [(hiter d hd).1]
  exact projK2_pow_eq_zero_of_avg_zero d (projZeroMean d f) (taoHaarAvg_projZeroMean d f)

/-- Explicit `mod 3` zero-mean seed `u_3 = [-3, -2, 5]`. -/
def u3Vec : Fin (3 ^ 1) → ℝ
  | ⟨0, _⟩ => -3
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 5

/-- Exact integer numerators of `1387 * (K_2 u_3)` on `Fin (3^2)`. -/
def w9Num : Fin (3 ^ 2) → ℤ
  | ⟨0, _⟩ => -4040
  | ⟨1, _⟩ => 1936
  | ⟨2, _⟩ => -3677
  | ⟨3, _⟩ => -3704
  | ⟨4, _⟩ => -1010
  | ⟨5, _⟩ => -6494
  | ⟨6, _⟩ => 7744
  | ⟨7, _⟩ => -926
  | ⟨8, _⟩ => 10171

/-- Exact rational image `K_2 u_3 = w9Num / 1387` on `Fin (3^2)`. -/
noncomputable def w9Vec : Fin (3 ^ 2) → ℝ := fun y => (w9Num y : ℝ) / 1387

theorem taoK2Step_u3Vec : taoK2Step u3Vec = w9Vec := by
  symm
  apply taoK2Step_eq_of_spec
  intro y
  fin_cases y <;> norm_num [w9Vec, w9Num, u3Vec, T4Map, k2Branch]

theorem taoHaarAvg_u3Vec : taoHaarAvg u3Vec = 0 := by
  change (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ i : Fin 3, u3Vec i = 0
  rw [Fin.sum_univ_three]
  norm_num [u3Vec]

theorem taoHaarAvg_u3Vec_sq : taoHaarAvg (fun x => (u3Vec x) ^ 2) = 38 / 3 := by
  change (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ i : Fin 3, (u3Vec i) ^ 2 = 38 / 3
  rw [Fin.sum_univ_three]
  norm_num [u3Vec]

theorem taoHaarAvg_w9Vec : taoHaarAvg w9Vec = 0 := by
  rw [← taoK2Step_u3Vec, taoHaarAvg_k2Step, taoHaarAvg_u3Vec]

theorem taoHaarAvg_w9Vec_sq :
    taoHaarAvg (fun y => (w9Vec y) ^ 2) = 254778030 / (9 * 1387 ^ 2) := by
  change (1 / ((3 ^ 2 : ℕ) : ℝ)) * ∑ i : Fin 9, (w9Vec i) ^ 2 = 254778030 / (9 * 1387 ^ 2)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [w9Vec, w9Num]

/-- Periodically tiled witness `v_d` of `u_3 = [-3, -2, 5]` on `Fin (3^d)` (`d ≥ 1`). -/
def witnessV (d : ℕ) : Fin (3 ^ d) → ℝ :=
  fun y => u3Vec ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Periodically tiled image `w_d` of `K_2 u_3` on `Fin (3^d)` (`d ≥ 2`). -/
noncomputable def witnessW (d : ℕ) : Fin (3 ^ d) → ℝ :=
  fun y => w9Vec ⟨y.val % 9, Nat.mod_lt _ (by decide)⟩

theorem witnessV_one : witnessV 1 = u3Vec := by
  funext y; unfold witnessV; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt y.isLt

theorem witnessV_succ {d : ℕ} (hd : 1 ≤ d) : witnessV (d + 1) = tileOne (witnessV d) := by
  funext y; unfold witnessV tileOne; congr 1; apply Fin.ext
  exact (Nat.mod_mod_of_dvd y.val (dvd_pow_self 3 (by omega))).symm

theorem witnessW_two : witnessW 2 = w9Vec := by
  funext y; unfold witnessW; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt y.isLt

theorem witnessW_succ {d : ℕ} (hd : 2 ≤ d) : witnessW (d + 1) = tileOne (witnessW d) := by
  funext y; unfold witnessW tileOne; congr 1; apply Fin.ext
  have hdvd : 9 ∣ 3 ^ d := by
    have h9 : 9 = 3 ^ 2 := by decide
    rw [h9]
    exact Nat.pow_dvd_pow 3 hd
  exact (Nat.mod_mod_of_dvd y.val hdvd).symm

theorem taoHaarAvg_witnessV {d : ℕ} (hd : 1 ≤ d) : taoHaarAvg (witnessV d) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  induction k with
  | zero => rw [witnessV_one, taoHaarAvg_u3Vec]
  | succ k ih => rw [witnessV_succ (by omega), taoHaarAvg_tileOne, ih (by omega)]

theorem taoHaarAvg_witnessV_sq {d : ℕ} (hd : 1 ≤ d) :
    taoHaarAvg (fun y => (witnessV d y) ^ 2) = 38 / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  induction k with
  | zero =>
    have hfun : (fun y : Fin (3 ^ 1) => (witnessV 1 y) ^ 2) = fun y => (u3Vec y) ^ 2 := by
      rw [witnessV_one]
    rw [hfun, taoHaarAvg_u3Vec_sq]
  | succ k ih =>
    have hfun : (fun y : Fin (3 ^ (k + 1 + 1)) => (witnessV (k + 1 + 1) y) ^ 2) =
        tileOne (fun x : Fin (3 ^ (k + 1)) => (witnessV (k + 1) x) ^ 2) := by
      funext y; rw [witnessV_succ (by omega)]; rfl
    rw [hfun, taoHaarAvg_tileOne, ih (by omega)]

theorem taoHaarAvg_witnessW {d : ℕ} (hd : 2 ≤ d) : taoHaarAvg (witnessW d) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  induction k with
  | zero => rw [witnessW_two, taoHaarAvg_w9Vec]
  | succ k ih => rw [witnessW_succ (by omega), taoHaarAvg_tileOne, ih (by omega)]

theorem taoHaarAvg_witnessW_sq {d : ℕ} (hd : 2 ≤ d) :
    taoHaarAvg (fun y => (witnessW d y) ^ 2) = 254778030 / (9 * 1387 ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  induction k with
  | zero =>
    have hfun : (fun y : Fin (3 ^ 2) => (witnessW 2 y) ^ 2) = fun y => (w9Vec y) ^ 2 := by
      rw [witnessW_two]
    rw [hfun, taoHaarAvg_w9Vec_sq]
  | succ k ih =>
    have hfun : (fun y : Fin (3 ^ (k + 2 + 1)) => (witnessW (k + 2 + 1) y) ^ 2) =
        tileOne (fun x : Fin (3 ^ (k + 2)) => (witnessW (k + 2) x) ^ 2) := by
      funext y; rw [witnessW_succ (by omega)]; rfl
    rw [hfun, taoHaarAvg_tileOne, ih (by omega)]

theorem taoK2Step_witnessV {d : ℕ} (hd : 1 ≤ d) : taoK2Step (witnessV d) = witnessW (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  induction k with
  | zero => rw [witnessV_one, witnessW_two, taoK2Step_u3Vec]
  | succ k ih =>
    rw [witnessV_succ (by omega), taoK2Step_tileOne (by omega), ih (by omega),
      ← witnessW_succ (by omega : 2 ≤ k + 2)]

theorem M0Op_witnessV {d : ℕ} (hd : 2 ≤ d) : M0Op d (witnessV d) = witnessW d := by
  unfold M0Op
  rw [projZeroMean_eq_self_of_avg_zero (taoHaarAvg_witnessV (by omega))]
  have hpk : projK2 d (witnessV d) = witnessW d := by
    unfold projK2
    rw [taoK2Step_witnessV (by omega), witnessW_succ hd, projOne_tileOne]
  rw [hpk, projZeroMean_eq_self_of_avg_zero (taoHaarAvg_witnessW hd)]

/-- **Non-Normal Nilpotent `M_0 = P_0 (P_d K_2) P_0` Pseudospectral Trap** (Report BT `[BT1]`):
1. For EVERY `d ≥ 1`, `M_0` is **EXACTLY NILPOTENT of index `d`**: `((M0Op d)^[d]) f = 0` for all `f`
   (spectral radius `ρ(M_0) = 0`!),
2. YET for EVERY `d ≥ 2`, there exists an explicit nonzero zero-mean vector `v_d` (`witnessV d`)
   satisfying
   `‖M_0 v_d‖_2^2 > (1077 / 1000)^2 * ‖v_d‖_2^2 > ‖v_d‖_2^2`
   (so `‖M_0‖_{L^2 → L^2} > 1.077 > 1` for EVERY `d ≥ 2`, falsifying naive finite-level `L^2`
   contraction attempts)! -/
theorem wall1_projected_K2_nilpotent_yet_norm_gt_one :
    (∀ d : ℕ, 1 ≤ d → ∀ f : Fin (3 ^ d) → ℝ, ((M0Op d)^[d]) f = fun _ => 0) ∧
    (∀ d : ℕ, 2 ≤ d →
      ∃ v : Fin (3 ^ d) → ℝ,
        taoHaarAvg v = 0 ∧
        0 < taoHaarAvg (fun y => (v y) ^ 2) ∧
        (1077 / 1000 : ℝ) ^ 2 * taoHaarAvg (fun y => (v y) ^ 2) <
          taoHaarAvg (fun y => (M0Op d v y) ^ 2)) := by
  refine ⟨fun d hd f => M0Op_nilpotent d hd f, fun d hd => ?_⟩
  refine ⟨witnessV d, taoHaarAvg_witnessV (by omega), ?_, ?_⟩
  · rw [taoHaarAvg_witnessV_sq (by omega)]; norm_num
  · rw [M0Op_witnessV hd, taoHaarAvg_witnessV_sq (by omega), taoHaarAvg_witnessW_sq hd]
    norm_num

end Part4Barrier12AndNilpotentTrap

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section Part5MasterCapstone

/-- **Wall-1 Nonlinear-PF Min-Floor Tower (`(4/5)^m`), Barrier 12, Barrier 13 (`M_m(2) → +∞`),
Exact `L^{3/2}` Shell-Energy Duality, and Non-Normal Nilpotent `M_0` Pseudospectral Trap —
Master Capstone Theorem** (Reports BP `[BP1]`, BT `[BT1]`, BU `[BU1]`, BV `[BV1]`, BW `[BW1]`):

Unconditionally unifies all five Wall-1 structural breakthroughs in one theorem:
1. **Part 1 — Exact `h_m` Martingale & Hull–Dobell `T_4` Engine (`L1`–`L7`)**:
   `3`-adic martingale `projPow d (hm (d + k)) = hm d`, exact Pythagorean orthogonality
   `𝔼[(h_{d+k} - tilePow k h_d)^2] = M_{d+k}(2) - M_d(2)`, exact shell-energy increment
   `M_{m+1}(2) - M_m(2) = (8/15) 𝔼[h_{m+1}(T_4 y) b_{m+1}(y)]`, and Hull–Dobell single-cycle
   bijectivity of `T_4(z) = 4 z + 2 mod 3^d`.
2. **Part 2a — BARRIER 13 (`wall1_barrier13_L2_blowup`)**:
   `Filter.Tendsto secondMoment Filter.atTop Filter.atTop` (`M_m(2) = 𝔼[h_m^2] → +∞` unconditionally,
   proved purely finitarily with zero measure theory).
3. **Part 2b — Exact `L^{3/2}` Shell-Energy Duality (`wall1_L32_shell_energy_duality`)**:
   contraction factor `r_{3/2} = √3/(2√2 - 1) < 19/20 < 1` and conditional uniform `L^{3/2}`
   closure from any uniform shell-energy bound `E_m ≤ C_E`.
4. **Part 3 — Unconditional Nonlinear-PF Min-Floor Tower (`wall1_min_floor_tower`)**:
   pure-kernel certified floors `(57/100)^m`, `(71/100)^m`, `(3/4)^m`, `(4/5)^m` (`d = 1..4`),
   smashing `2/7` by `> 2.8×`.
5. **Part 4a — BARRIER 12 (`wall1_barrier12_no_invariant_profile_cone`)**:
   for all `d, s ≥ 1`, `α_d^*(K_2^s) < 1`, `β_d^*(K_2^s) > (3/2)^s > 1`, and NO nonempty positive
   `mod 3^d` profile cone is `K_2^s`-invariant.
6. **Part 4b — Non-Normal Nilpotent `M_0` Pseudospectral Trap (`wall1_projected_K2_nilpotent_yet_norm_gt_one`)**:
   `M_0^d = 0` for all `d ≥ 1`, YET `‖M_0 v_d‖_2 > (1077/1000) ‖v_d‖_2 > ‖v_d‖_2` for all `d ≥ 2`! -/
theorem wall1_barrier12_and_13_and_min_floor_master :
    -- (1) Exact martingale, Pythagorean orthogonality, shell energy & Hull–Dobell single 3^d-cycle
    ((∀ d k : ℕ, projPow d (hm (d + k)) = hm d) ∧
     (∀ d k : ℕ, taoHaarAvg (fun y => (hm (d + k) y - tilePow k (hm d) y) ^ 2) =
        secondMoment (d + k) - secondMoment d) ∧
     (∀ d : ℕ, ∀ z : Fin (3 ^ d), Function.Bijective (fun j : Fin (3 ^ d) => (T4Map d)^[j.val + 1] z))) ∧
    -- (2a) Barrier 13: unconditional L^2 blow-up M_m(2) → +∞
    Filter.Tendsto secondMoment Filter.atTop Filter.atTop ∧
    -- (2b) Exact L^{3/2} shell-energy duality with r_{3/2} < 19/20
    (∀ C_E : ℝ, 0 ≤ C_E → (∀ m : ℕ, secondMoment (m + 1) - secondMoment m ≤ C_E) →
      ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, moment32 m ≤ B) ∧
    -- (3) Nonlinear-PF Min-Floor Tower up to (4/5)^m (smashing 2/7 by > 2.8×)
    ((∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : Fin (3 ^ m), c * (57 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m → ∀ y : Fin (3 ^ m), c * (71 / 100 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → ∀ y : Fin (3 ^ m), c * (3 / 4 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
     (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 4 ≤ m → ∀ y : Fin (3 ^ m), c * (4 / 5 : ℝ) ^ m ≤ taoDensity (m + 1) y) ∧
     ((2 / 7 : ℝ) * (28 / 10) ≤ (4 / 5 : ℝ))) ∧
    -- (4a) Barrier 12: α < 1, β > (3/2)^s, no invariant positive mod 3^d profile cone
    (∀ d s : ℕ, 1 ≤ s →
      (∀ (u : Fin (3 ^ d) → ℝ), (∀ r, 0 < u r) → ∀ α : ℝ,
        (∀ y : Fin (3 ^ (d + s)), α * tilePow s u y ≤ k2Iter s u y) → α < 1) ∧
      (∀ (u : Fin (3 ^ d) → ℝ), (∀ r, 0 < u r) → ∀ β : ℝ,
        (∀ y : Fin (3 ^ (d + s)), k2Iter s u y ≤ β * tilePow s u y) → (3 / 2 : ℝ) ^ s < β) ∧
      (∀ (lo hi : Fin (3 ^ d) → ℝ) (m0 : ℕ) (f0 : Fin (3 ^ (d + m0)) → ℝ),
        (∀ y, 0 < f0 y) →
        ∃ t : ℕ, ¬ InProfileCone d lo hi (m := m0 + s * t)
          (fun y => k2Iter (s * t) f0 ⟨y.val, by rw [add_assoc]; exact y.isLt⟩))) ∧
    -- (4b) Non-Normal Nilpotent M_0^d = 0 (∀ d ≥ 1) yet ‖M_0‖_2 > 1.077 > 1 (∀ d ≥ 2)
    ((∀ d : ℕ, 1 ≤ d → ∀ f : Fin (3 ^ d) → ℝ, ((M0Op d)^[d]) f = fun _ => 0) ∧
     (∀ d : ℕ, 2 ≤ d →
       ∃ v : Fin (3 ^ d) → ℝ,
         taoHaarAvg v = 0 ∧
         0 < taoHaarAvg (fun y => (v y) ^ 2) ∧
         (1077 / 1000 : ℝ) ^ 2 * taoHaarAvg (fun y => (v y) ^ 2) <
           taoHaarAvg (fun y => (M0Op d v y) ^ 2))) :=
  ⟨⟨hm_L5_martingale_pow, hm_L6_pythagorean, T4Map_orbit_bijective⟩,
   wall1_barrier13_L2_blowup,
   wall1_L32_shell_energy_duality.2.2,
   wall1_min_floor_tower,
   fun d s hs => wall1_barrier12_no_invariant_profile_cone d s hs,
   wall1_projected_K2_nilpotent_yet_norm_gt_one⟩

end Part5MasterCapstone

end Wall1Barrier12And13AndMinFloor

end
