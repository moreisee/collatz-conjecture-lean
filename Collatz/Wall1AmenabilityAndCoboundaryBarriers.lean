module

public import Collatz.Wall1SobolevAndSpectralGap
public import Collatz.Wall1LaplaceAndBarriers
public import Collatz.SyracuseMeasureLpPhaseTransition
public import Collatz.TaoProp117

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-1 Barriers 9 & 10: Pure-`ℕ` `0^L`-Stopping-Time Dyadic `𝔽_3` Coboundary, Amenability `L^2(1^⊥)` Refutation, All-`m` All-`q` Pure Harnack-Cone Refutation, and Algebraic Fejér Fourier Spike

Completing the 10-barrier Wall-1 obstruction architecture on top of `Collatz.Wall1SobolevAndSpectralGap`,
`Collatz.Wall1LaplaceAndBarriers`, `Collatz.SyracuseMeasureLpPhaseTransition`, and `Collatz.TaoProp117`,
this module constructs a single elementary pure-`ℕ` `0^L`-stopping-time dyadic `𝔽_3` coboundary
function `cobVec L R j : Fin (3^j) → ℝ` (`∈ {-2, +1}`, exact fiber mean `0`, fiber variance `2`)
and proves four unconditional theorems using strictly standard Lean foundations and default compiler
limits:

1. **§1 — Pure-`ℕ` `0^L`-Stopping-Time Dyadic `𝔽_3` Coboundary & `B_max`-Free Invariance**:
   - Pure-`ℕ` dyadic remainder `dyadRem Np r a := (2^r * a) % Np`, quotient
     `dyadQuot Np r a := (2^r * a) / Np`, `0^L`-block test
     `hasZeroBlock L Np a r := L ≤ r ∧ 2^L * dyadRem Np (r - L) a < Np`, stopping time
     `cobStopTime L R Np a` (least `r ∈ [L, R]` with `hasZeroBlock L Np a r`, or `R`),
     `ZMod 3` shift `cobShift L R Np a := (-1)^(τ - 1) * (dyadQuot Np τ a : ZMod 3)`, and
     unified `1^⊥` vector `cobVec L R j x := if x / 3^(j-1) = (cobShift ...).val then -2 else 1`.
   - **`B_max`-Free Exact Coboundary Lock** (`cobVec_affine_lock`): whenever `a = t % 3^(j-1)`
     lies in `cobGoodSet L R V_max (3^(j-1))` (defined purely by `V_max + L ≤ τ`, `hasZeroBlock`,
     and `dyadRem Np τ a + 2^τ ≤ Np`), EVERY affine map `y = (2^v * t + B) % 3^j` with
     `v ≤ V_max` and `0 ≤ B < 2^v` satisfies **`cobVec L R j y = cobVec L R j t`** identically!
   - **Exact Pure-`ℕ` `Finset.card` Bad-Set Bound** (`cobBadSet_card_le`):
     `#Bad / 3^(j-1) ≤ V_max / 2^L + (1 - 2^(-L))^(R / L) + (V_max + 3 * 2^R) / 3^(j-1)`,
     yielding `#Bad / 3^(j-1) ≤ (V_max + 2) / 2^L` once `R = L^2 * 2^L` and
     `3^(j-1) ≥ 2^L * (V_max + 3 * 2^R)`.

2. **§2 — Wall-1 Barrier 9 (Unified `Aff(ℤ_3)` Amenability / Pairwise `L^2(1^⊥)` Spectral-Gap Refutation)**:
   - `barrier9_affine_l2_perp_refutation`: for EVERY finite symmetric positive affine-permutation
     operator `S = ∑ c_r T_{2^{v_r}, B_r}` (`c_r ≥ 0`, `0 ≤ B_r < 2^{v_r}`, total weight `Z = ∑ c_r`),
     `cobVec L R j ∈ 1^⊥` satisfies
     `⟨v_L, S v_L⟩ / ‖v_L‖_2^2 ≥ Z * (1 - 2 * #Bad / 3^(j-1))`, which exceeds `Z * (1 - η)`
     (and strictly exceeds `1` whenever `Z > 1`) for large `L, j` — proving Barrier 9 in 5 lines
     without Kesten's theorem, group amenability, or trigonometry.

3. **§3 — Wall-1 Barrier 10 (All-`m`, All-`q` Pure Harnack-Cone Refutation for Full `K_2^m`)**:
   - Multi-scale stacked Harnack witness `cobHarnackStack`: given ANY Harnack cone
     `InHarnackCone c_min c_max` (`0 < c_min < 1 < c_max`), set
     `ε := min ((1 - c_min) / 2) (c_max - 1) > 0`, `M_j := 1 + ε * cobVec L R j ∈ [c_min, c_max]`,
     and stack `K` consecutive scales `f_K := ∏_{s=0}^{K-1} M_{j_1 + s}`.
   - Proves `InHarnackCone c_min c_max f_K` EXACTLY and exact negative-moment growth
     `taoHaarAvg (f_K ^ (-q)) = ψ(-q)^K → +∞` for every `q > 0`.
   - Proves the inductive `m`-step full-`K_2` upper lock (`taoK2Iter_locked_le`) and strict
     Jensen excess `1 < Z_{m+1}(-q) := taoHaarAvg ((taoDensity (m + 1))^(-q))`, establishing
     **`barrier10_harnack_cone_refutation_all_m_all_q`**: for EVERY `0 < c_min < 1 < c_max`,
     EVERY `m ≥ 1`, EVERY `q > 0`, EVERY `M > 0`, and EVERY `η > 0`, there exist `n` and
     `f : Fin (3^n) → ℝ` with `InHarnackCone c_min c_max f`, `M ≤ taoHaarAvg (f ^ (-q))`, and
     `taoHaarAvg ((K_2^m f)^(-q)) ≥ (1 - η) * Z_{m+1}(-q) * taoHaarAvg (f ^ (-q))` — refuting
     EVERY pure Harnack-cone Foster–Lyapunov contraction `E[(K_2^m f)^(-q)] ≤ θ E[f^(-q)] + B`
     (`θ < 1`) across all `m ≥ 1, q > 0`!

4. **§4 — 8-Line Algebraic Fejér Proof of Persistent `Θ_L(1)` Fourier Spike & Master Capstone**:
   - Using `H := 3^(j-1) / 2^(L+1)`, discrete triangle kernel `T_H`, and `ψ(a + d N_p) = N_p * T_H(a) * ω^(-d)`,
     proves exact inner product `⟨v_L, ψ⟩ = -1`, exact Fourier `L^1` norm
     `∑_{ξ ≡ 1 mod 3} ‖normDft3 j ψ ξ‖ = N_p / H` via `dft3_plancherel (j - 1)`, and hence
     **`barrier10_fourier_spike_lower_bound`**: `∃ ξ : ZMod (3^j), ξ.val % 3 = 1 ∧ H / 3^(j-1) ≤ ‖normDft3 j v_L ξ‖`
     (and `ε * H / 3^(j-1) ≤ ‖normDft3 j M_j ξ‖`), proving Barrier 10 violates `TaoProp117`
     superpolynomial Fourier decay (`sup_{3 ∤ ξ} ‖syrCharFun m ξ‖ = O_A(m^{-A})`), bundled in
     **`wall1_barriers_9_10_master`**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Pure-`ℕ` `0^L`-Stopping-Time Dyadic `𝔽_3` Coboundary & `B_max`-Free Invariance
-/

section PureNatCoboundaryLock

/-- Pure-`ℕ` dyadic remainder `rem_r(a) = (2^r * a) % Np`. -/
def dyadRem (Np r a : ℕ) : ℕ :=
  (2 ^ r * a) % Np

/-- Pure-`ℕ` dyadic quotient `q_r(a) = (2^r * a) / Np`. -/
def dyadQuot (Np r a : ℕ) : ℕ :=
  (2 ^ r * a) / Np

/-- Pure-`ℕ` `0^L`-block test ending at step `r`: `L ≤ r` and the `L` consecutive binary digits
after step `r - L` are all `0`, which holds iff `2^L * dyadRem Np (r - L) a < Np`. -/
def hasZeroBlock (L Np a r : ℕ) : Prop :=
  L ≤ r ∧ 2 ^ L * dyadRem Np (r - L) a < Np

instance instDecidableHasZeroBlock (L Np a r : ℕ) : Decidable (hasZeroBlock L Np a r) := by
  unfold hasZeroBlock
  infer_instance

/-- First step `r ∈ [start, R]` satisfying `hasZeroBlock L Np a r`, or `R` if none exists. -/
def cobStopTimeAux (L R Np a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => R
  | fuel + 1, r =>
      if R < r then R
      else if hasZeroBlock L Np a r then r
      else cobStopTimeAux L R Np a fuel (r + 1)

/-- Pure-`ℕ` `0^L`-stopping time `τ(a) ∈ [L, R]`: the least `r` with `L ≤ r ≤ R` and
`hasZeroBlock L Np a r` (or `R` if no such `r` exists). -/
def cobStopTime (L R Np a : ℕ) : ℕ :=
  cobStopTimeAux L R Np a (R + 1) L

/-- Pure-`ℕ` dyadic `𝔽_3` coboundary shift:
`s_L(a) := (-1 : ZMod 3)^(τ(a) - 1) * (dyadQuot Np (τ(a)) a : ZMod 3)`. -/
def cobShift (L R Np a : ℕ) : ZMod 3 :=
  (-1 : ZMod 3) ^ (cobStopTime L R Np a - 1) * ((dyadQuot Np (cobStopTime L R Np a) a : ℕ) : ZMod 3)

/-- Unified `1^⊥` coboundary test vector `v_L : Fin (3^j) → ℝ`:
takes value `-2` on the cold top-trit `d = (cobShift L R (3^(j-1)) a).val` and `+1` on the
other two top-trits of each fiber `a < 3^(j-1)`. -/
def cobVec (L R j : ℕ) (x : Fin (3 ^ j)) : ℝ :=
  if x.val / 3 ^ (j - 1) = (cobShift L R (3 ^ (j - 1)) (x.val % 3 ^ (j - 1))).val then -2 else 1

/-- The `B_max`-free pure-`ℕ` good fiber set `G ⊆ Finset.range Np`:
fibers `a < Np` where `τ(a) ≥ V_max + L`, `hasZeroBlock L Np a τ(a)` holds, and
`dyadRem Np τ(a) a + 2^τ(a) ≤ Np`. -/
def cobGoodSet (L R V_max Np : ℕ) : Finset ℕ :=
  (Finset.range Np).filter fun a =>
    V_max + L ≤ cobStopTime L R Np a ∧
      hasZeroBlock L Np a (cobStopTime L R Np a) ∧
      dyadRem Np (cobStopTime L R Np a) a + 2 ^ cobStopTime L R Np a ≤ Np

/-- Complement bad fiber set `Bad = range Np \ G`. -/
def cobBadSet (L R V_max Np : ℕ) : Finset ℕ :=
  (Finset.range Np).filter fun a =>
    ¬ (V_max + L ≤ cobStopTime L R Np a ∧
      hasZeroBlock L Np a (cobStopTime L R Np a) ∧
      dyadRem Np (cobStopTime L R Np a) a + 2 ^ cobStopTime L R Np a ≤ Np)

/-! ### Elementary Properties of `cobStopTime` and `dyadRem` -/

private theorem cobStopTimeAux_le (L R Np a fuel r : ℕ) (hr : r ≤ R + 1) :
    cobStopTimeAux L R Np a fuel r ≤ R := by
  induction fuel generalizing r with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold cobStopTimeAux
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact ih (r + 1) (by omega)

private theorem cobStopTimeAux_ge (L R Np a fuel r : ℕ) (hL : r ≤ R) :
    r ≤ cobStopTimeAux L R Np a fuel r := by
  induction fuel generalizing r with
  | zero => exact hL
  | succ fuel ih =>
    unfold cobStopTimeAux
    split_ifs with h1 h2
    · omega
    · exact le_rfl
    · by_cases hnext : r + 1 ≤ R
      · exact le_trans (Nat.le_succ r) (ih (r + 1) hnext)
      · have hrR : r = R := by omega
        cases fuel with
        | zero => simp [cobStopTimeAux, hrR]
        | succ fuel' => simp [cobStopTimeAux, hrR]

private theorem cobStopTimeAux_min (L R Np a : ℕ) :
    ∀ fuel r, R + 1 ≤ r + fuel →
      ∀ s, r ≤ s → s < cobStopTimeAux L R Np a fuel r → ¬ hasZeroBlock L Np a s := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hrf s hrs hlt
    unfold cobStopTimeAux at hlt
    omega
  | succ fuel ih =>
    intro r hrf s hrs hlt
    unfold cobStopTimeAux at hlt
    split_ifs at hlt with h1 h2
    · omega
    · omega
    · rcases eq_or_lt_of_le hrs with rfl | hgt
      · exact h2
      · exact ih (r + 1) (by omega) s (by omega) hlt

private theorem cobStopTimeAux_le_of_hit (L R Np a : ℕ) :
    ∀ fuel r, R + 1 ≤ r + fuel →
      ∀ s, r ≤ s → s ≤ R → hasZeroBlock L Np a s →
        cobStopTimeAux L R Np a fuel r ≤ s ∧ hasZeroBlock L Np a (cobStopTimeAux L R Np a fuel r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hrf s hrs hsR _
    omega
  | succ fuel ih =>
    intro r hrf s hrs hsR hs
    unfold cobStopTimeAux
    split_ifs with h1 h2
    · omega
    · exact ⟨hrs, h2⟩
    · rcases eq_or_lt_of_le hrs with rfl | hgt
      · exact absurd hs h2
      · exact ih (r + 1) (by omega) s (by omega) hsR hs

theorem cobStopTime_le (L R Np a : ℕ) (hLR : L ≤ R) : cobStopTime L R Np a ≤ R :=
  cobStopTimeAux_le L R Np a (R + 1) L (by omega)

theorem cobStopTime_ge (L R Np a : ℕ) (hLR : L ≤ R) : L ≤ cobStopTime L R Np a :=
  cobStopTimeAux_ge L R Np a (R + 1) L hLR

theorem cobStopTime_min {L R Np a s : ℕ} (hLs : L ≤ s) (hlt : s < cobStopTime L R Np a) :
    ¬ hasZeroBlock L Np a s :=
  cobStopTimeAux_min L R Np a (R + 1) L (by omega) s hLs hlt

theorem cobStopTime_le_of_hit {L R Np a s : ℕ} (hLs : L ≤ s) (hsR : s ≤ R)
    (hs : hasZeroBlock L Np a s) :
    cobStopTime L R Np a ≤ s ∧ hasZeroBlock L Np a (cobStopTime L R Np a) :=
  cobStopTimeAux_le_of_hit L R Np a (R + 1) L (by omega) s hLs hsR hs

/-- Uniqueness characterization of `cobStopTime`: if `s ∈ [L, R]` satisfies `hasZeroBlock L Np a s`
and no earlier `r ∈ [L, s)` does, then `cobStopTime L R Np a = s`. -/
theorem cobStopTime_eq_of_spec {L R Np a s : ℕ} (hLs : L ≤ s) (hsR : s ≤ R)
    (hs : hasZeroBlock L Np a s) (hmin : ∀ r, L ≤ r → r < s → ¬ hasZeroBlock L Np a r) :
    cobStopTime L R Np a = s := by
  have hle := (cobStopTime_le_of_hit hLs hsR hs).1
  have hhit := (cobStopTime_le_of_hit hLs hsR hs).2
  have hge : L ≤ cobStopTime L R Np a := cobStopTime_ge L R Np a (le_trans hLs hsR)
  by_contra hne
  exact hmin (cobStopTime L R Np a) hge (by omega) hhit

/-! ### Exact Fiber Mean `0` and Fiber Variance `2` of `cobVec` -/

theorem cobVec_mem_values (L R j : ℕ) (x : Fin (3 ^ j)) :
    cobVec L R j x = -2 ∨ cobVec L R j x = 1 := by
  unfold cobVec
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cobVec_mul_ge_neg_two (L R j : ℕ) (x y : Fin (3 ^ j)) :
    (-2 : ℝ) ≤ cobVec L R j x * cobVec L R j y := by
  rcases cobVec_mem_values L R j x with hx | hx <;>
  rcases cobVec_mem_values L R j y with hy | hy <;>
  rw [hx, hy] <;> norm_num

theorem fiber_idx_lt {j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) (d : Fin 3) :
    a.val + d.val * 3 ^ (j - 1) < 3 ^ j := by
  have hpow : 3 * 3 ^ (j - 1) = 3 ^ j := by rw [← pow_succ']; congr 1; omega
  have ha := a.isLt
  have hd := d.isLt
  have hmul : d.val * 3 ^ (j - 1) ≤ 2 * 3 ^ (j - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- On every fiber `a < 3^(j - 1)`, the 3 top-trit lifts of `cobVec L R j` sum to `0`. -/
theorem cobVec_fiber_sum_zero {L R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    ∑ d : Fin 3, cobVec L R j ⟨a.val + d.val * 3 ^ (j - 1), fiber_idx_lt hj a d⟩ = 0 := by
  have hNp_pos : 0 < 3 ^ (j - 1) := Nat.pow_pos (by decide)
  rw [Fin.sum_univ_three]
  have hterm : ∀ d : Fin 3,
      cobVec L R j ⟨a.val + d.val * 3 ^ (j - 1), fiber_idx_lt hj a d⟩ =
        if d.val = (cobShift L R (3 ^ (j - 1)) a.val).val then -2 else 1 := by
    intro d
    unfold cobVec
    have hdiv : (a.val + d.val * 3 ^ (j - 1)) / 3 ^ (j - 1) = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * 3 ^ (j - 1)) % 3 ^ (j - 1) = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    simp only [hdiv, hmod]
  rw [hterm 0, hterm 1, hterm 2]
  have hlt3 : (cobShift L R (3 ^ (j - 1)) a.val).val < 3 := ZMod.val_lt _
  set s := (cobShift L R (3 ^ (j - 1)) a.val).val
  change (if 0 = s then (-2 : ℝ) else 1) + (if 1 = s then -2 else 1) + (if 2 = s then -2 else 1) = 0
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with hs | hs | hs <;> simp only [hs] <;> norm_num

/-- On every fiber `a < 3^(j - 1)`, the 3 top-trit lifts of `(cobVec L R j)^2` sum to `6`
(exact fiber variance `= 2`). -/
theorem cobVec_fiber_sq_sum_six {L R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    ∑ d : Fin 3, (cobVec L R j ⟨a.val + d.val * 3 ^ (j - 1), fiber_idx_lt hj a d⟩) ^ 2 = 6 := by
  have hNp_pos : 0 < 3 ^ (j - 1) := Nat.pow_pos (by decide)
  rw [Fin.sum_univ_three]
  have hterm : ∀ d : Fin 3,
      cobVec L R j ⟨a.val + d.val * 3 ^ (j - 1), fiber_idx_lt hj a d⟩ =
        if d.val = (cobShift L R (3 ^ (j - 1)) a.val).val then -2 else 1 := by
    intro d
    unfold cobVec
    have hdiv : (a.val + d.val * 3 ^ (j - 1)) / 3 ^ (j - 1) = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * 3 ^ (j - 1)) % 3 ^ (j - 1) = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    simp only [hdiv, hmod]
  rw [hterm 0, hterm 1, hterm 2]
  have hlt3 : (cobShift L R (3 ^ (j - 1)) a.val).val < 3 := ZMod.val_lt _
  set s := (cobShift L R (3 ^ (j - 1)) a.val).val
  change (if 0 = s then (-2 : ℝ) else 1) ^ 2 + (if 1 = s then -2 else 1) ^ 2 +
    (if 2 = s then -2 else 1) ^ 2 = 6
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with hs | hs | hs <;> simp only [hs] <;> norm_num

/-- Exact fiber-decomposition bijection `Fin (3^(j - 1)) × Fin 3 ≃ Fin (3^j)` for `j ≥ 1`. -/
def fiberEquiv3 {j : ℕ} (hj : 1 ≤ j) : Fin (3 ^ (j - 1)) × Fin 3 ≃ Fin (3 ^ j) where
  toFun p := ⟨p.1.val + p.2.val * 3 ^ (j - 1), fiber_idx_lt hj p.1 p.2⟩
  invFun x :=
    (⟨x.val % 3 ^ (j - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
     ⟨x.val / 3 ^ (j - 1), by
       have hpow : 3 * 3 ^ (j - 1) = 3 ^ j := by rw [← pow_succ']; congr 1; omega
       have hx := x.isLt
       exact Nat.div_lt_of_lt_mul (by linarith)⟩)
  left_inv p := by
    have hNp : 0 < 3 ^ (j - 1) := Nat.pow_pos (by decide)
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.add_mul_div_right _ _ hNp, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv x := by
    apply Fin.ext; dsimp only
    have h := Nat.mod_add_div x.val (3 ^ (j - 1))
    linarith only [h]

/-- Global Haar mean `0` (`cobVec L R j ∈ 1^⊥`) for every `j ≥ 1`. -/
theorem taoHaarAvg_cobVec_eq_zero {L R j : ℕ} (hj : 1 ≤ j) :
    taoHaarAvg (cobVec L R j) = 0 := by
  unfold taoHaarAvg
  rw [← Equiv.sum_comp (fiberEquiv3 hj), Fintype.sum_prod_type]
  have hzero : ∀ a : Fin (3 ^ (j - 1)), ∑ d : Fin 3, cobVec L R j (fiberEquiv3 hj (a, d)) = 0 :=
    fun a => cobVec_fiber_sum_zero hj a
  simp_rw [hzero, Finset.sum_const_zero, mul_zero]

/-- Global Haar `L^2` norm squared `= 2` (`‖cobVec L R j‖_2^2 = 2`) for every `j ≥ 1`. -/
theorem taoHaarAvg_cobVec_sq_eq_two {L R j : ℕ} (hj : 1 ≤ j) :
    taoHaarAvg (fun x => (cobVec L R j x) ^ 2) = 2 := by
  unfold taoHaarAvg
  rw [← Equiv.sum_comp (fiberEquiv3 hj), Fintype.sum_prod_type]
  have hsix : ∀ a : Fin (3 ^ (j - 1)), ∑ d : Fin 3, (cobVec L R j (fiberEquiv3 hj (a, d))) ^ 2 = 6 :=
    fun a => cobVec_fiber_sq_sum_six hj a
  simp_rw [hsix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  have hpowR : ((3 ^ j : ℕ) : ℝ) = 3 * ((3 ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hpow
  have hne : ((3 ^ (j - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
  rw [hpowR]
  field_simp [hne]
  norm_num

/-! ### The `B_max`-Free Exact Coboundary Lock Theorem (`cobVec_affine_lock`) -/

private theorem dyadRem_succ (Np r a : ℕ) :
    dyadRem Np (r + 1) a = (2 * dyadRem Np r a) % Np := by
  unfold dyadRem
  rw [pow_succ', mul_assoc, Nat.mul_mod_mod]

/-- **Backward Propagation of Carry-Freeness**:
if `dyadRem Np τ a + 2^τ ≤ Np`, then `dyadRem Np s a + 2^s ≤ Np` holds for EVERY earlier
step `s ≤ τ`! -/
theorem dyadRem_add_pow_two_le_of_le {Np τ a s : ℕ}
    (hτ : dyadRem Np τ a + 2 ^ τ ≤ Np) (hs : s ≤ τ) :
    dyadRem Np s a + 2 ^ s ≤ Np := by
  by_contra hgt
  have hgt_s : Np < dyadRem Np s a + 2 ^ s := by omega
  have hprop : ∀ k, s ≤ k → k ≤ τ → Np < dyadRem Np k a + 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro hsk _
      have hs0 : s = 0 := by omega
      subst hs0; exact hgt_s
    | succ k ih =>
      intro hsk hkτ
      rcases eq_or_lt_of_le hsk with rfl | hlt
      · exact hgt_s
      · have hk_gt := ih (by omega) (by omega)
        have h2k1_le : 2 ^ (k + 1) ≤ Np := by
          have h1 : 2 ^ (k + 1) ≤ 2 ^ τ := Nat.pow_le_pow_right (by decide) hkτ
          omega
        have hNp_pos : 0 < Np := lt_of_lt_of_le (Nat.two_pow_pos (k + 1)) h2k1_le
        have hrem_lt : dyadRem Np k a < Np := Nat.mod_lt _ hNp_pos
        have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have h2rem_ge : Np ≤ 2 * dyadRem Np k a := by omega
        have h2rem_lt : 2 * dyadRem Np k a < 2 * Np := by omega
        have hnext : dyadRem Np (k + 1) a = 2 * dyadRem Np k a - Np := by
          rw [dyadRem_succ]
          have hsub : 2 * dyadRem Np k a = Np + (2 * dyadRem Np k a - Np) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  have := hprop τ hs le_rfl
  omega

/-- Exact zero-block remainder propagation: when `2^L * dyadRem Np (τ - L) a < Np`,
we have `dyadRem Np τ a = 2^L * dyadRem Np (τ - L) a`. -/
private theorem dyadRem_of_hasZeroBlock {L Np a τ : ℕ} (h : hasZeroBlock L Np a τ) :
    dyadRem Np τ a = 2 ^ L * dyadRem Np (τ - L) a := by
  rcases h with ⟨hLτ, hlt⟩
  have heq : τ = (τ - L) + L := by omega
  unfold dyadRem at hlt ⊢
  conv_lhs => rw [heq, pow_add, mul_comm (2 ^ (τ - L)) (2 ^ L), mul_assoc]
  rw [← Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt hlt

/-- **Carry-Free Shifted Remainder & Quotient Identity**:
for `a_v = (2^v * a + B) % Np`, `q_v = (2^v * a + B) / Np`, `B < 2^v`, and any `s` with
`v ≤ s ≤ τ` where `dyadRem Np τ a + 2^τ ≤ Np`, we have BOTH:
1. `dyadRem Np (s - v) a_v = dyadRem Np s a + 2^(s - v) * B`, and
2. `dyadQuot Np (s - v) a_v + 2^(s - v) * q_v = dyadQuot Np s a`. -/
private theorem shifted_dyad_exact {Np a τ v B s : ℕ} (hB : B < 2 ^ v)
    (hτ : dyadRem Np τ a + 2 ^ τ ≤ Np) (hvs : v ≤ s) (hsτ : s ≤ τ) :
    let a_v := (2 ^ v * a + B) % Np
    let q_v := (2 ^ v * a + B) / Np
    dyadRem Np (s - v) a_v = dyadRem Np s a + 2 ^ (s - v) * B ∧
      dyadQuot Np (s - v) a_v + 2 ^ (s - v) * q_v = dyadQuot Np s a := by
  intro a_v q_v
  have hNp_pos : 0 < Np := lt_of_lt_of_le (Nat.two_pow_pos τ) (by omega)
  have hs_le : dyadRem Np s a + 2 ^ s ≤ Np := dyadRem_add_pow_two_le_of_le hτ hsτ
  have h2sv_B : 2 ^ (s - v) * B < 2 ^ s := by
    have hpow : 2 ^ (s - v) * 2 ^ v = 2 ^ s := by rw [← pow_add]; congr 1; omega
    calc 2 ^ (s - v) * B < 2 ^ (s - v) * 2 ^ v := Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos _)
      _ = 2 ^ s := hpow
  have hrem_sum_lt : dyadRem Np s a + 2 ^ (s - v) * B < Np := by omega
  have hdiv_v : Np * q_v + a_v = 2 ^ v * a + B := Nat.div_add_mod (2 ^ v * a + B) Np
  have hdiv_s : Np * dyadQuot Np s a + dyadRem Np s a = 2 ^ s * a := Nat.div_add_mod (2 ^ s * a) Np
  have hpow : 2 ^ (s - v) * 2 ^ v = 2 ^ s := by rw [← pow_add]; congr 1; omega
  have hid : Np * (2 ^ (s - v) * q_v) + 2 ^ (s - v) * a_v =
      Np * dyadQuot Np s a + (dyadRem Np s a + 2 ^ (s - v) * B) := by
    calc Np * (2 ^ (s - v) * q_v) + 2 ^ (s - v) * a_v
        = 2 ^ (s - v) * (Np * q_v + a_v) := by ring
      _ = 2 ^ (s - v) * (2 ^ v * a + B) := by rw [hdiv_v]
      _ = (2 ^ (s - v) * 2 ^ v) * a + 2 ^ (s - v) * B := by ring
      _ = 2 ^ s * a + 2 ^ (s - v) * B := by rw [hpow]
      _ = (Np * dyadQuot Np s a + dyadRem Np s a) + 2 ^ (s - v) * B := by rw [hdiv_s]
      _ = Np * dyadQuot Np s a + (dyadRem Np s a + 2 ^ (s - v) * B) := by ring
  have hq_le : 2 ^ (s - v) * q_v ≤ dyadQuot Np s a := by
    by_contra hlt
    have h1 : dyadQuot Np s a + 1 ≤ 2 ^ (s - v) * q_v := by omega
    have hmul : Np * (dyadQuot Np s a + 1) ≤ Np * (2 ^ (s - v) * q_v) :=
      Nat.mul_le_mul_left Np h1
    rw [Nat.mul_succ] at hmul
    omega
  have hident : 2 ^ (s - v) * a_v =
      (dyadRem Np s a + 2 ^ (s - v) * B) + Np * (dyadQuot Np s a - 2 ^ (s - v) * q_v) := by
    have hmul : Np * (dyadQuot Np s a - 2 ^ (s - v) * q_v) + Np * (2 ^ (s - v) * q_v) =
        Np * dyadQuot Np s a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
    omega
  constructor
  · change (2 ^ (s - v) * a_v) % Np = dyadRem Np s a + 2 ^ (s - v) * B
    rw [hident, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_sum_lt]
  · change (2 ^ (s - v) * a_v) / Np + 2 ^ (s - v) * q_v = dyadQuot Np s a
    rw [hident, Nat.add_mul_div_left _ _ hNp_pos, Nat.div_eq_of_lt hrem_sum_lt, zero_add]
    exact Nat.sub_add_cancel hq_le

/-- **Exact `ZMod 3` Coboundary Shift Identity**:
for `a ∈ cobGoodSet L R V_max Np`, `v ≤ V_max`, and `0 ≤ B < 2^v`, letting
`a_v = (2^v * a + B) % Np` and `q_v = (2^v * a + B) / Np`, we have:
1. `cobStopTime L R Np a_v = cobStopTime L R Np a - v`, and
2. `cobShift L R Np a_v = (q_v : ZMod 3) + (-1 : ZMod 3)^v * cobShift L R Np a`. -/
theorem cobShift_affine_identity {L R V_max Np a v B : ℕ}
    (hL : 1 ≤ L) (hLR : L ≤ R) (ha : a ∈ cobGoodSet L R V_max Np)
    (hv : v ≤ V_max) (hB : B < 2 ^ v) :
    let a_v := (2 ^ v * a + B) % Np
    let q_v := (2 ^ v * a + B) / Np
    cobStopTime L R Np a_v = cobStopTime L R Np a - v ∧
      cobShift L R Np a_v = (q_v : ZMod 3) + (-1 : ZMod 3) ^ v * cobShift L R Np a := by
  intro a_v q_v
  rcases (Finset.mem_filter.mp ha).2 with ⟨hτ_ge, hτ_hit, hτ_carry⟩
  set τ := cobStopTime L R Np a
  have hτ_leR : τ ≤ R := cobStopTime_le L R Np a hLR
  -- Step 1: Prove `cobStopTime L R Np a_v = τ - v`.
  have hhit_v : hasZeroBlock L Np a_v (τ - v) := by
    refine ⟨by omega, ?_⟩
    have hsh := (shifted_dyad_exact hB hτ_carry (s := τ - L) (by omega) (by omega)).1
    have hsub_eq : τ - v - L = τ - L - v := by omega
    rw [hsub_eq, hsh, mul_add]
    have hrem_τ : dyadRem Np τ a = 2 ^ L * dyadRem Np (τ - L) a := dyadRem_of_hasZeroBlock hτ_hit
    have h2L_B : 2 ^ L * (2 ^ (τ - L - v) * B) < 2 ^ τ := by
      have hpow : 2 ^ L * 2 ^ (τ - L - v) * 2 ^ v = 2 ^ τ := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 2 ^ L * (2 ^ (τ - L - v) * B)
          = (2 ^ L * 2 ^ (τ - L - v)) * B := by ring
        _ < (2 ^ L * 2 ^ (τ - L - v)) * 2 ^ v :=
            Nat.mul_lt_mul_of_pos_left hB (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        _ = 2 ^ τ := hpow
    omega
  have hmin_v : ∀ r', L ≤ r' → r' < τ - v → ¬ hasZeroBlock L Np a_v r' := by
    intro r' hLr' hr'_lt hbad
    have hsh := (shifted_dyad_exact hB hτ_carry (s := r' + v - L) (by omega) (by omega)).1
    have hsub_eq : r' + v - L - v = r' - L := by omega
    change dyadRem Np (r' + v - L - v) a_v = dyadRem Np (r' + v - L) a + 2 ^ (r' + v - L - v) * B at hsh
    rw [hsub_eq] at hsh
    have hge_rem : dyadRem Np (r' + v - L) a ≤ dyadRem Np (r' - L) a_v := by omega
    have hhit_a : hasZeroBlock L Np a (r' + v) := by
      refine ⟨by omega, lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ L) hge_rem) hbad.2⟩
    exact cobStopTime_min (by omega) (by omega : r' + v < τ) hhit_a
  have hτv_eq : cobStopTime L R Np a_v = τ - v :=
    cobStopTime_eq_of_spec (by omega) (by omega) hhit_v hmin_v
  refine ⟨hτv_eq, ?_⟩
  -- Step 2: 3-line `ZMod 3` algebra from `dyadQuot Np (τ - v) a_v + 2^(τ - v) * q_v = dyadQuot Np τ a`.
  have hquot := (shifted_dyad_exact hB hτ_carry (s := τ) (by omega) le_rfl).2
  have hquotZ : ((dyadQuot Np (τ - v) a_v : ℕ) : ZMod 3) +
      ((2 : ZMod 3) ^ (τ - v)) * (q_v : ZMod 3) = ((dyadQuot Np τ a : ℕ) : ZMod 3) := by
    have hc := congrArg (Nat.cast (R := ZMod 3)) hquot
    push_cast at hc
    exact hc
  have h2_eq : (2 : ZMod 3) = -1 := by decide
  rw [h2_eq] at hquotZ
  have hsq : ((-1 : ZMod 3) ^ 2) = 1 := by decide
  have hsign_prod : (-1 : ZMod 3) ^ (τ - v - 1) * (-1 : ZMod 3) ^ (τ - v) = -1 := by
    rw [← pow_add]
    have heven : τ - v - 1 + (τ - v) = 2 * (τ - v - 1) + 1 := by omega
    rw [heven, pow_succ, pow_mul, hsq, one_pow, one_mul]
  have hsign_split : (-1 : ZMod 3) ^ (τ - v - 1) = (-1 : ZMod 3) ^ v * (-1 : ZMod 3) ^ (τ - 1) := by
    rw [← pow_add]
    have hmul1 : (-1 : ZMod 3) ^ (v + (τ - 1)) = (-1 : ZMod 3) ^ (2 * v + (τ - v - 1)) := by
      congr 1; omega
    rw [hmul1, pow_add, pow_mul, hsq, one_pow, one_mul]
  unfold cobShift
  rw [hτv_eq]
  have hmul_z := congrArg (fun z : ZMod 3 => (-1 : ZMod 3) ^ (τ - v - 1) * z) hquotZ
  rw [mul_add, ← mul_assoc, hsign_prod, neg_one_mul] at hmul_z
  conv_rhs at hmul_z => rw [hsign_split, mul_assoc]
  have hsol : (-1 : ZMod 3) ^ (τ - v - 1) * ((dyadQuot Np (τ - v) a_v : ℕ) : ZMod 3) =
      (q_v : ZMod 3) + (-1 : ZMod 3) ^ v *
        ((-1 : ZMod 3) ^ (τ - 1) * ((dyadQuot Np τ a : ℕ) : ZMod 3)) := by
    linear_combination hmul_z
  exact hsol

/-- **`B_max`-Free Exact Coboundary Lock Theorem (`cobVec_affine_lock`)**:
for EVERY `j ≥ 1`, `1 ≤ L ≤ R`, `V_max : ℕ`, EVERY `t : Fin (3^j)` whose base fiber
`t.val % 3^(j - 1)` lies in `cobGoodSet L R V_max (3^(j - 1))`, and EVERY affine step
`y = (2^v * t + B) % 3^j` with `v ≤ V_max` and `0 ≤ B < 2^v`:
**`cobVec L R j y = cobVec L R j t`** identically! -/
theorem cobVec_affine_lock {L R V_max j v B : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hv : v ≤ V_max) (hB : B < 2 ^ v) (t : Fin (3 ^ j))
    (hgood : t.val % 3 ^ (j - 1) ∈ cobGoodSet L R V_max (3 ^ (j - 1))) :
    cobVec L R j ⟨(2 ^ v * t.val + B) % 3 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      cobVec L R j t := by
  set Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  have hpow : 3 * Np = 3 ^ j := by dsimp only [Np]; rw [← pow_succ']; congr 1; omega
  set a : ℕ := t.val % Np
  set d : ℕ := t.val / Np
  have ht_eq : t.val = a + d * Np := by
    have := Nat.mod_add_div t.val Np
    dsimp only [a, d]; linarith
  have hd_lt3 : d < 3 := by
    have ht_lt : t.val < 3 * Np := by rw [hpow]; exact t.isLt
    exact Nat.div_lt_of_lt_mul (by linarith)
  set a_v : ℕ := (2 ^ v * a + B) % Np
  set q_v : ℕ := (2 ^ v * a + B) / Np
  have hav_lt : a_v < Np := Nat.mod_lt _ hNp_pos
  have hdiv_v : Np * q_v + a_v = 2 ^ v * a + B := Nat.div_add_mod _ Np
  have hy_decomp : 2 ^ v * t.val + B = a_v + (2 ^ v * d + q_v) * Np := by
    calc 2 ^ v * t.val + B = 2 ^ v * (a + d * Np) + B := by rw [ht_eq]
      _ = (2 ^ v * a + B) + (2 ^ v * d) * Np := by ring
      _ = (Np * q_v + a_v) + (2 ^ v * d) * Np := by rw [← hdiv_v]
      _ = a_v + (2 ^ v * d + q_v) * Np := by ring
  set d_y : ℕ := (2 ^ v * d + q_v) % 3
  have hdy_lt3 : d_y < 3 := Nat.mod_lt _ (by decide)
  have hy_val : (2 ^ v * t.val + B) % 3 ^ j = a_v + d_y * Np := by
    set q3 : ℕ := (2 ^ v * d + q_v) / 3
    have hdiv3 : 3 * q3 + d_y = 2 ^ v * d + q_v := Nat.div_add_mod _ 3
    have hrew : 2 ^ v * t.val + B = (a_v + d_y * Np) + 3 ^ j * q3 := by
      calc 2 ^ v * t.val + B = a_v + (2 ^ v * d + q_v) * Np := hy_decomp
        _ = a_v + (3 * q3 + d_y) * Np := by rw [← hdiv3]
        _ = (a_v + d_y * Np) + (3 * Np) * q3 := by ring
        _ = (a_v + d_y * Np) + 3 ^ j * q3 := by rw [hpow]
    have hdy_mul : d_y * Np ≤ 2 * Np := Nat.mul_le_mul_right Np (by omega)
    have hlt_3j : a_v + d_y * Np < 3 ^ j := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_3j]
  have hy_mod : ((2 ^ v * t.val + B) % 3 ^ j) % Np = a_v := by
    rw [hy_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hav_lt]
  have hy_div : ((2 ^ v * t.val + B) % 3 ^ j) / Np = d_y := by
    rw [hy_val, Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt hav_lt, zero_add]
  have hshift := (cobShift_affine_identity hL hLR hgood hv hB).2
  have hdy_Z : (d_y : ZMod 3) = (q_v : ZMod 3) + (-1 : ZMod 3) ^ v * (d : ZMod 3) := by
    dsimp only [d_y]
    rw [ZMod.natCast_mod]
    push_cast
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2]; ring
  have hiff : d_y = (cobShift L R Np a_v).val ↔ d = (cobShift L R Np a).val := by
    have h1 : d_y = (cobShift L R Np a_v).val ↔ (d_y : ZMod 3) = cobShift L R Np a_v := by
      constructor
      · intro h; rw [h, ZMod.natCast_zmod_val]
      · intro h
        have hv1 : (d_y : ZMod 3).val = (cobShift L R Np a_v).val := congrArg ZMod.val h
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hdy_lt3] at hv1
    have h2 : d = (cobShift L R Np a).val ↔ (d : ZMod 3) = cobShift L R Np a := by
      constructor
      · intro h; rw [h, ZMod.natCast_zmod_val]
      · intro h
        have hv1 : (d : ZMod 3).val = (cobShift L R Np a).val := congrArg ZMod.val h
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt3] at hv1
    rw [h1, h2, hdy_Z, hshift]
    constructor
    · intro heq
      have hsub : (-1 : ZMod 3) ^ v * (d : ZMod 3) = (-1 : ZMod 3) ^ v * cobShift L R Np a := by
        linear_combination heq
      have hmul := congrArg (fun z : ZMod 3 => (-1 : ZMod 3) ^ v * z) hsub
      rw [← mul_assoc, ← mul_assoc, ← pow_add, show v + v = 2 * v by omega, pow_mul] at hmul
      have hsq : ((-1 : ZMod 3) ^ 2) = 1 := by decide
      simpa [hsq] using hmul
    · intro heq; rw [heq]
  unfold cobVec
  change (if ((2 ^ v * t.val + B) % 3 ^ j) / Np = (cobShift L R Np (((2 ^ v * t.val + B) % 3 ^ j) % Np)).val
      then -2 else 1) =
    (if d = (cobShift L R Np a).val then -2 else 1)
  rw [hy_div, hy_mod]
  by_cases h : d = (cobShift L R Np a).val
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, show ¬ (d_y = (cobShift L R Np a_v).val) from fun hc => h (hiff.mp hc), ↓reduceIte]

/-! ### Exact Pure-`ℕ` `Finset.card` Bad-Set Bound (`cobBadSet_card_le`) -/

/-- Exact bijection `a ↦ (2^r * a) % Np` on `Finset.range Np` whenever `Nat.Coprime (2^r) Np`. -/
private theorem dyadRem_bij_range {Np r : ℕ} (hNp : 0 < Np) (hcop : Nat.Coprime (2 ^ r) Np) :
    Set.BijOn (dyadRem Np r) (Finset.range Np : Set ℕ) (Finset.range Np : Set ℕ) := by
  have hinj : Set.InjOn (dyadRem Np r) (Finset.range Np : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ < Np := Finset.mem_range.mp (Finset.mem_coe.mp ha₁)
    have h2 : a₂ < Np := Finset.mem_range.mp (Finset.mem_coe.mp ha₂)
    have hmod : (2 ^ r * a₁) % Np = (2 ^ r * a₂) % Np := heq
    rcases le_total a₁ a₂ with hle | hle
    · have hm : Np ∣ 2 ^ r * (a₂ - a₁) := by
        have := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left (2 ^ r) hle)).mp hmod
        rwa [← Nat.mul_sub] at this
      have hd : Np ∣ a₂ - a₁ := hcop.symm.dvd_of_dvd_mul_left hm
      have hz : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hm : Np ∣ 2 ^ r * (a₁ - a₂) := by
        have := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left (2 ^ r) hle)).mp hmod.symm
        rwa [← Nat.mul_sub] at this
      have hd : Np ∣ a₁ - a₂ := hcop.symm.dvd_of_dvd_mul_left hm
      have hz : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  refine ⟨fun a _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNp)), hinj, ?_⟩
  intro y hy
  have hy_lt : y < Np := Finset.mem_range.mp (Finset.mem_coe.mp hy)
  have hsurj : (Finset.range Np).image (dyadRem Np r) = Finset.range Np := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hNp)
    · rw [Finset.card_image_of_injOn hinj]
  have hmem : y ∈ (Finset.range Np).image (dyadRem Np r) := hsurj.symm ▸ Finset.mem_range.mpr hy_lt
  rcases Finset.mem_image.mp hmem with ⟨a, ha, ha_eq⟩
  exact ⟨a, Finset.mem_coe.mpr ha, ha_eq⟩

private theorem card_range_filter_dyadRem {Np r : ℕ} (hNp : 0 < Np) (hcop : Nat.Coprime (2 ^ r) Np)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range Np).filter (fun a => P (dyadRem Np r a))).card =
      ((Finset.range Np).filter P).card := by
  have hbij := dyadRem_bij_range (Np := Np) (r := r) hNp hcop
  refine Finset.card_nbij (dyadRem Np r) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨Nat.mod_lt _ hNp, ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ h
    exact hbij.injOn (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1) h
  · intro y hy
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hy) with ⟨hy_r, hy_P⟩
    rcases hbij.surjOn (Finset.mem_coe.mpr hy_r) with ⟨a, ha_r, ha_eq⟩
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha_r, ha_eq.symm ▸ hy_P⟩), ha_eq⟩

/-- Base-`2^L` nonzero-digit counting: the number of `q < (2^L)^M` such that EVERY base-`2^L`
digit `(q / (2^L)^b) % 2^L` (`0 ≤ b < M`) is nonzero equals `(2^L - 1)^M`. -/
private theorem card_nonzero_digits_pow (L M : ℕ) :
    ((Finset.range ((2 ^ L) ^ M)).filter
      (fun q => ∀ b : ℕ, b < M → (q / (2 ^ L) ^ b) % 2 ^ L ≠ 0)).card = (2 ^ L - 1) ^ M := by
  have hB : 0 < 2 ^ L := Nat.two_pow_pos L
  induction M with
  | zero => simp
  | succ M ih =>
    let S := (Finset.range ((2 ^ L) ^ (M + 1))).filter
      (fun q => ∀ b : ℕ, b < M + 1 → (q / (2 ^ L) ^ b) % 2 ^ L ≠ 0)
    let S' := (Finset.range ((2 ^ L) ^ M)).filter
      (fun q => ∀ b : ℕ, b < M → (q / (2 ^ L) ^ b) % 2 ^ L ≠ 0)
    let D := Finset.Ico 1 (2 ^ L)
    have hbij : S.card = (S' ×ˢ D).card := by
      refine Finset.card_nbij (fun q => (q / 2 ^ L, q % 2 ^ L)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, S, S', D, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product, Finset.mem_Ico] at hq ⊢
        refine ⟨⟨Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hq; exact hq.1), ?_⟩, ?_, Nat.mod_lt _ hB⟩
        · intro b hb
          have hdiv : q / 2 ^ L / (2 ^ L) ^ b = q / (2 ^ L) ^ (b + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          rw [hdiv]
          exact hq.2 (b + 1) (by omega)
        · have h0 := hq.2 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h0
          omega
      · intro q₁ _ q₂ _ h
        have h1 : q₁ / 2 ^ L = q₂ / 2 ^ L := congrArg Prod.fst h
        have h2 : q₁ % 2 ^ L = q₂ % 2 ^ L := congrArg Prod.snd h
        have hd1 := Nat.div_add_mod q₁ (2 ^ L)
        have hd2 := Nat.div_add_mod q₂ (2 ^ L)
        rw [← hd1, ← hd2, h1, h2]
      · intro p hp
        simp only [Finset.mem_coe, S', D, Finset.mem_product, Finset.mem_filter,
          Finset.mem_range, Finset.mem_Ico] at hp
        refine ⟨2 ^ L * p.1 + p.2, ?_, ?_⟩
        · rw [Finset.mem_coe]
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · rw [pow_succ']
            have h1 : p.1 + 1 ≤ (2 ^ L) ^ M := hp.1.1
            have hmul : 2 ^ L * (p.1 + 1) ≤ 2 ^ L * (2 ^ L) ^ M := Nat.mul_le_mul_left _ h1
            rw [Nat.mul_succ] at hmul; omega
          · intro b hb
            cases b with
            | zero =>
              simp only [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.2]
              omega
            | succ b' =>
              have hdiv : (2 ^ L * p.1 + p.2) / (2 ^ L) ^ (b' + 1) = p.1 / (2 ^ L) ^ b' := by
                rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB,
                  Nat.div_eq_of_lt hp.2.2, add_zero]
              rw [hdiv]
              exact hp.1.2 b' (by omega)
        · apply Prod.ext
          · dsimp only; rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hp.2.2, add_zero]
          · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.2]
    rw [hbij, Finset.card_product, ih, Nat.card_Ico, pow_succ]

/-- Block-digit link: if `hasZeroBlock L Np a ((b + 1) * L)` fails (`b < M`), then the `b`-th
(from the top) base-`2^L` digit of `dyadQuot Np (M * L) a` is nonzero! -/
private theorem dyadQuot_block_digit_ne_zero {L M Np a b : ℕ} (hNp : 0 < Np) (hb : b < M)
    (hno : ¬ hasZeroBlock L Np a ((b + 1) * L)) :
    (dyadQuot Np (M * L) a / (2 ^ L) ^ (M - 1 - b)) % 2 ^ L ≠ 0 := by
  have hB : 0 < 2 ^ L := Nat.two_pow_pos L
  set k := M - 1 - b
  have hexp : M * L = (b + 1) * L + k * L := by
    have : M = (b + 1) + k := by omega
    rw [this, Nat.add_mul]
  -- `dyadQuot Np (M * L) a / (2^L)^k = dyadQuot Np ((b + 1) * L) a`:
  have hdiv_top : dyadQuot Np (M * L) a / (2 ^ L) ^ k = dyadQuot Np ((b + 1) * L) a := by
    unfold dyadQuot
    rw [Nat.div_div_eq_div_mul, mul_comm Np ((2 ^ L) ^ k), ← Nat.div_div_eq_div_mul]
    have hpow : 2 ^ (M * L) * a / (2 ^ L) ^ k = 2 ^ ((b + 1) * L) * a := by
      have h1 : (2 ^ L) ^ k = 2 ^ (k * L) := by rw [← pow_mul, mul_comm]
      rw [h1, hexp, pow_add, mul_assoc, mul_comm (2 ^ (k * L)) a, ← mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [hpow]
  rw [hdiv_top]
  -- Now `dyadQuot Np ((b + 1) * L) a = 2^L * dyadQuot Np (b * L) a + (2^L * dyadRem Np (b * L) a) / Np`:
  have hdiv_b : Np * dyadQuot Np (b * L) a + dyadRem Np (b * L) a = 2 ^ (b * L) * a :=
    Nat.div_add_mod _ Np
  have hstep : 2 ^ ((b + 1) * L) * a =
      Np * (2 ^ L * dyadQuot Np (b * L) a) + 2 ^ L * dyadRem Np (b * L) a := by
    calc 2 ^ ((b + 1) * L) * a = 2 ^ L * (2 ^ (b * L) * a) := by
          rw [Nat.succ_mul, pow_add, mul_comm (2 ^ (b * L)) (2 ^ L), mul_assoc]
      _ = 2 ^ L * (Np * dyadQuot Np (b * L) a + dyadRem Np (b * L) a) := by rw [hdiv_b]
      _ = Np * (2 ^ L * dyadQuot Np (b * L) a) + 2 ^ L * dyadRem Np (b * L) a := by ring
  have hq_eq : dyadQuot Np ((b + 1) * L) a =
      2 ^ L * dyadQuot Np (b * L) a + (2 ^ L * dyadRem Np (b * L) a) / Np := by
    change (2 ^ ((b + 1) * L) * a) / Np = _
    rw [hstep, Nat.mul_add_div hNp]
  have hrem_lt : dyadRem Np (b * L) a < Np := Nat.mod_lt _ hNp
  have hdig_lt : (2 ^ L * dyadRem Np (b * L) a) / Np < 2 ^ L := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm Np (2 ^ L)]
    exact Nat.mul_lt_mul_of_pos_left hrem_lt hB
  rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hdig_lt]
  -- Since `¬ hasZeroBlock L Np a ((b + 1) * L)`, we have `Np ≤ 2^L * dyadRem Np (b * L) a`!
  have hge : Np ≤ 2 ^ L * dyadRem Np (b * L) a := by
    by_contra hlt
    apply hno
    refine ⟨by nlinarith, ?_⟩
    have hsub : (b + 1) * L - L = b * L := by rw [Nat.succ_mul]; omega
    rw [hsub]; omega
  have hpos : 1 ≤ (2 ^ L * dyadRem Np (b * L) a) / Np := (Nat.le_div_iff_mul_le hNp).mpr (by omega)
  omega

/-- **Exact Pure-`ℕ` `Finset.card` Bad-Set Bound (`cobBadSet_card_le`)**:
for EVERY `1 ≤ L ≤ R`, `V_max : ℕ`, and odd `Np ≥ 1` (`Nat.Coprime 2 Np`, e.g. `Np = 3^(j - 1)`):
`((cobBadSet L R V_max Np).card : ℝ) / Np ≤ V_max / 2^L + (1 - 2^(-L))^(R / L) + (V_max + 3 * 2^R) / Np`. -/
theorem cobBadSet_card_le {L R V_max Np : ℕ} (hLR : L ≤ R) (hNp : 0 < Np)
    (hcop2 : Nat.Coprime 2 Np) :
    ((cobBadSet L R V_max Np).card : ℝ) / (Np : ℝ) ≤
      (V_max : ℝ) / (2 : ℝ) ^ L +
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) +
        ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) / (Np : ℝ) := by
  have hNpR : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  have hcop_pow : ∀ r : ℕ, Nat.Coprime (2 ^ r) Np := fun r => hcop2.pow_left r
  -- Decompose `cobBadSet` into `Bad_early ∪ Bad_late ∪ Bad_carry`:
  let BadEarly := (Finset.range Np).filter fun a =>
    ∃ s, s < V_max ∧ 2 ^ L * dyadRem Np s a < Np
  let BadLate := (Finset.range Np).filter fun a =>
    ∀ r, L ≤ r → r ≤ R → ¬ hasZeroBlock L Np a r
  let BadCarry := (Finset.range Np).filter fun a =>
    ∃ r, r ≤ R ∧ Np < dyadRem Np r a + 2 ^ r
  have hsub' : cobBadSet L R V_max Np ⊆ (BadEarly ∪ BadLate) ∪ BadCarry := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_r, hnot⟩
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h2 : hasZeroBlock L Np a (cobStopTime L R Np a)
    · by_cases h1 : V_max + L ≤ cobStopTime L R Np a
      · right
        refine Finset.mem_filter.mpr ⟨ha_r, cobStopTime L R Np a,
          cobStopTime_le L R Np a hLR, ?_⟩
        by_contra hle; exact hnot ⟨h1, h2, by omega⟩
      · left; left
        have hτ_ge : L ≤ cobStopTime L R Np a := cobStopTime_ge L R Np a hLR
        exact Finset.mem_filter.mpr ⟨ha_r, cobStopTime L R Np a - L, by omega, h2.2⟩
    · left; right
      refine Finset.mem_filter.mpr ⟨ha_r, fun r hLr hrR hr => h2 (cobStopTime_le_of_hit hLr hrR hr).2⟩
  -- 1. Bound `BadEarly.card`:
  have hEarly : (BadEarly.card : ℝ) ≤ (V_max : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ L + 1) := by
    have hcov : BadEarly ⊆ (Finset.range V_max).biUnion
        (fun s => (Finset.range Np).filter (fun a => 2 ^ L * dyadRem Np s a < Np)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_r, s, hs, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs, Finset.mem_filter.mpr ⟨ha_r, hlt⟩⟩
    have hle1 : BadEarly.card ≤ ∑ s ∈ Finset.range V_max,
        ((Finset.range Np).filter (fun a => 2 ^ L * dyadRem Np s a < Np)).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hterm : ∀ s ∈ Finset.range V_max,
        (((Finset.range Np).filter (fun a => 2 ^ L * dyadRem Np s a < Np)).card : ℝ) ≤
          (Np : ℝ) / (2 : ℝ) ^ L + 1 := by
      intro s _
      rw [card_range_filter_dyadRem hNp (hcop_pow s) (fun x => 2 ^ L * x < Np)]
      have hsub_x : (Finset.range Np).filter (fun x => 2 ^ L * x < Np) ⊆
          Finset.range (Np / 2 ^ L + 1) := by
        intro x hx
        have hlt : 2 ^ L * x < Np := (Finset.mem_filter.mp hx).2
        have hle_div : x ≤ Np / 2 ^ L := (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).mpr (by rw [mul_comm]; omega)
        exact Finset.mem_range.mpr (by omega)
      have hcard_x : ((Finset.range Np).filter (fun x => 2 ^ L * x < Np)).card ≤ Np / 2 ^ L + 1 := by
        simpa [Finset.card_range] using Finset.card_le_card hsub_x
      have hdivR : ((Np / 2 ^ L : ℕ) : ℝ) ≤ (Np : ℝ) / (2 : ℝ) ^ L := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
        exact_mod_cast Nat.div_mul_le_self Np (2 ^ L)
      have hcast : (((Finset.range Np).filter (fun x => 2 ^ L * x < Np)).card : ℝ) ≤
          ((Np / 2 ^ L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_x
      linarith only [hcast, hdivR]
    calc (BadEarly.card : ℝ)
        ≤ ∑ s ∈ Finset.range V_max,
            (((Finset.range Np).filter (fun a => 2 ^ L * dyadRem Np s a < Np)).card : ℝ) := by
          exact_mod_cast hle1
      _ ≤ ∑ _s ∈ Finset.range V_max, ((Np : ℝ) / (2 : ℝ) ^ L + 1) := Finset.sum_le_sum hterm
      _ = (V_max : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ L + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- 2. Bound `BadCarry.card ≤ 2 * 2^R`:
  have hCarry : (BadCarry.card : ℝ) ≤ 2 * (2 : ℝ) ^ R := by
    have hcov : BadCarry ⊆ (Finset.range (R + 1)).biUnion
        (fun r => (Finset.range Np).filter (fun a => Np < dyadRem Np r a + 2 ^ r)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_r, r, hr, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
        Finset.mem_filter.mpr ⟨ha_r, hlt⟩⟩
    have hle1 : BadCarry.card ≤ ∑ r ∈ Finset.range (R + 1),
        ((Finset.range Np).filter (fun a => Np < dyadRem Np r a + 2 ^ r)).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hterm : ∀ r ∈ Finset.range (R + 1),
        ((Finset.range Np).filter (fun a => Np < dyadRem Np r a + 2 ^ r)).card ≤ 2 ^ r := by
      intro r _
      rw [card_range_filter_dyadRem hNp (hcop_pow r) (fun x => Np < x + 2 ^ r)]
      have hinj : ((Finset.range Np).filter (fun x => Np < x + 2 ^ r)).card ≤ (Finset.range (2 ^ r)).card := by
        refine Finset.card_le_card_of_injOn (fun x => Np - 1 - x) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
          omega
        · intro x₁ hx₁ x₂ hx₂ h
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
          dsimp only at h; omega
      simpa [Finset.card_range] using hinj
    have hsum_nat : BadCarry.card ≤ ∑ r ∈ Finset.range (R + 1), 2 ^ r :=
      le_trans hle1 (Finset.sum_le_sum hterm)
    have hgeom : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ N - 1 := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    have hgeomR := hgeom R
    have hcast : (BadCarry.card : ℝ) ≤ ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r := by
      exact_mod_cast hsum_nat
    linarith only [hcast, hgeomR]
  -- 3. Bound `BadLate.card ≤ (1 - 2^(-L))^(R / L) * Np + 2^R`:
  have hLate : (BadLate.card : ℝ) ≤ (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) * (Np : ℝ) + (2 : ℝ) ^ R := by
    set M : ℕ := R / L
    have hML_le_R : M * L ≤ R := Nat.div_mul_le_self R L
    have hpow_ML : (2 ^ L) ^ M = 2 ^ (M * L) := by rw [← pow_mul, mul_comm]
    let Q := (Finset.range ((2 ^ L) ^ M)).filter
      (fun q => ∀ b : ℕ, b < M → (q / (2 ^ L) ^ b) % 2 ^ L ≠ 0)
    have hmaps : ∀ a ∈ BadLate, dyadQuot Np (M * L) a ∈ Q := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_r, hno⟩
      have ha_lt : a < Np := Finset.mem_range.mp ha_r
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · rw [hpow_ML]
        unfold dyadQuot
        apply Nat.div_lt_of_lt_mul
        rw [mul_comm Np (2 ^ (M * L))]
        exact Nat.mul_lt_mul_of_pos_left ha_lt (Nat.two_pow_pos _)
      · intro c hc
        set b := M - 1 - c
        have hb : b < M := by omega
        have hcb : M - 1 - b = c := by omega
        have hno_b : ¬ hasZeroBlock L Np a ((b + 1) * L) :=
          hno ((b + 1) * L) (by nlinarith) (le_trans (Nat.mul_le_mul_right L (by omega : b + 1 ≤ M)) hML_le_R)
        have hne := dyadQuot_block_digit_ne_zero hNp hb hno_b
        rwa [hcb] at hne
    have hfiber : ∀ q ∈ Q,
        (BadLate.filter (fun a => dyadQuot Np (M * L) a = q)).card ≤ Np / 2 ^ (M * L) + 1 := by
      intro q _
      let F := BadLate.filter (fun a => dyadQuot Np (M * L) a = q)
      by_cases hne : F.Nonempty
      · let a₀ := F.min' hne
        have ha₀ : a₀ ∈ F := Finset.min'_mem F hne
        have hq₀ : dyadQuot Np (M * L) a₀ = q := (Finset.mem_filter.mp ha₀).2
        have hinj : F.card ≤ (Finset.range (Np / 2 ^ (M * L) + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun a => a - a₀) ?_ ?_
          · intro a ha
            have haF : a ∈ F := Finset.mem_coe.mp ha
            have hle_a : a₀ ≤ a := Finset.min'_le F a haF
            have hqa : dyadQuot Np (M * L) a = q := (Finset.mem_filter.mp haF).2
            have h1 : Np * q ≤ 2 ^ (M * L) * a₀ := by
              rw [← hq₀]; unfold dyadQuot; exact Nat.mul_div_le _ _
            have h2 : 2 ^ (M * L) * a < Np * (q + 1) := by
              have hdm := Nat.div_add_mod (2 ^ (M * L) * a) Np
              have hlt := Nat.mod_lt (2 ^ (M * L) * a) hNp
              change Np * dyadQuot Np (M * L) a + (2 ^ (M * L) * a) % Np = 2 ^ (M * L) * a at hdm
              rw [hqa] at hdm; rw [Nat.mul_succ]; omega
            have hdiff : 2 ^ (M * L) * (a - a₀) < Np := by
              rw [Nat.mul_sub]; rw [Nat.mul_succ] at h2; omega
            have hdiv : a - a₀ ≤ Np / 2 ^ (M * L) :=
              (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [mul_comm]; omega)
            rw [Finset.mem_coe, Finset.mem_range]
            dsimp only; omega
          · intro a₁ ha₁ a₂ ha₂ h
            have hle1 : a₀ ≤ a₁ := Finset.min'_le F a₁ (Finset.mem_coe.mp ha₁)
            have hle2 : a₀ ≤ a₂ := Finset.min'_le F a₂ (Finset.mem_coe.mp ha₂)
            dsimp only at h; omega
        simpa [Finset.card_range] using hinj
      · change F.card ≤ Np / 2 ^ (M * L) + 1
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hcard_nat : BadLate.card ≤ Q.card * (Np / 2 ^ (M * L) + 1) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ q ∈ Q, (BadLate.filter (fun a => dyadQuot Np (M * L) a = q)).card
          ≤ ∑ _q ∈ Q, (Np / 2 ^ (M * L) + 1) := Finset.sum_le_sum hfiber
        _ = Q.card * (Np / 2 ^ (M * L) + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hQ_card : Q.card = (2 ^ L - 1) ^ M := card_nonzero_digits_pow L M
    have hQ_le_2R : (Q.card : ℝ) ≤ (2 : ℝ) ^ R := by
      rw [hQ_card]
      have h1 : (2 ^ L - 1) ^ M ≤ (2 ^ L) ^ M := Nat.pow_le_pow_left (Nat.sub_le _ _) M
      have h2 : (2 ^ L) ^ M ≤ 2 ^ R := by rw [hpow_ML]; exact Nat.pow_le_pow_right (by decide) hML_le_R
      exact_mod_cast le_trans h1 h2
    have hdivR : ((Np / 2 ^ (M * L) : ℕ) : ℝ) ≤ (Np : ℝ) / (2 : ℝ) ^ (M * L) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M * L))]
      exact_mod_cast Nat.div_mul_le_self Np (2 ^ (M * L))
    have hrat_eq : (Q.card : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ (M * L)) =
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ M * (Np : ℝ) := by
      rw [hQ_card]
      have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have hsubR : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
        rw [Nat.cast_sub h2L_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hpowR : (2 : ℝ) ^ (M * L) = ((2 : ℝ) ^ L) ^ M := by rw [mul_comm, pow_mul]
      have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
      have hbase : ((2 : ℝ) ^ L - 1) / (2 : ℝ) ^ L = 1 - ((2 : ℝ) ^ L)⁻¹ := by
        field_simp [hne]
      rw [Nat.cast_pow, hsubR, hpowR]
      calc ((2 : ℝ) ^ L - 1) ^ M * ((Np : ℝ) / ((2 : ℝ) ^ L) ^ M)
          = (((2 : ℝ) ^ L - 1) / (2 : ℝ) ^ L) ^ M * (Np : ℝ) := by rw [div_pow]; ring
        _ = (1 - ((2 : ℝ) ^ L)⁻¹) ^ M * (Np : ℝ) := by rw [hbase]
    have hcast : (BadLate.card : ℝ) ≤ (Q.card : ℝ) * (((Np / 2 ^ (M * L) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_nat
    calc (BadLate.card : ℝ)
        ≤ (Q.card : ℝ) * (((Np / 2 ^ (M * L) : ℕ) : ℝ) + 1) := hcast
      _ ≤ (Q.card : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ (M * L) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hdivR]) (Nat.cast_nonneg _)
      _ = (Q.card : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ (M * L)) + (Q.card : ℝ) := by ring
      _ ≤ (1 - ((2 : ℝ) ^ L)⁻¹) ^ M * (Np : ℝ) + (2 : ℝ) ^ R := by
          rw [hrat_eq]; linarith only [hQ_le_2R]
  -- 4. Combine the three bounds and divide by `Np`:
  have htot_nat : (cobBadSet L R V_max Np).card ≤ BadEarly.card + BadLate.card + BadCarry.card :=
    le_trans (Finset.card_le_card hsub')
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have htotR : ((cobBadSet L R V_max Np).card : ℝ) ≤
      (BadEarly.card : ℝ) + (BadLate.card : ℝ) + (BadCarry.card : ℝ) := by exact_mod_cast htot_nat
  have hnum : ((cobBadSet L R V_max Np).card : ℝ) ≤
      (V_max : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ L) +
      (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) * (Np : ℝ) +
      ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) := by
    linarith only [htotR, hEarly, hLate, hCarry]
  rw [div_le_iff₀ hNpR]
  have hrhs :
      ((V_max : ℝ) / (2 : ℝ) ^ L + (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) +
        ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) / (Np : ℝ)) * (Np : ℝ) =
      (V_max : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ L) +
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) * (Np : ℝ) +
        ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) := by
    field_simp [hNpR.ne']
  linarith only [hnum, hrhs]

/-- **Simplified Explicit Bad-Set Bound**:
for `R = L^2 * 2^L` (`L ≥ 1`) and any odd `Np ≥ 2^L * (V_max + 3 * 2^R)`:
`((cobBadSet L R V_max Np).card : ℝ) / Np ≤ (V_max + 2) / 2^L`! -/
theorem cobBadSet_card_le_simple {L V_max Np : ℕ} (hL : 1 ≤ L) (hcop2 : Nat.Coprime 2 Np)
    (hNp_large : 2 ^ L * (V_max + 3 * 2 ^ (L ^ 2 * 2 ^ L)) ≤ Np) :
    ((cobBadSet L (L ^ 2 * 2 ^ L) V_max Np).card : ℝ) / (Np : ℝ) ≤
      ((V_max : ℝ) + 2) / (2 : ℝ) ^ L := by
  set R : ℕ := L ^ 2 * 2 ^ L
  have hNp_pos : 0 < Np := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 1 ≤ 3 * 2 ^ R := by have := Nat.one_le_two_pow (n := R); omega
    have h3 : 1 ≤ 2 ^ L * (V_max + 3 * 2 ^ R) := Nat.mul_pos h1 (by omega)
    omega
  have hLR : L ≤ R := by
    dsimp only [R]
    have h1 : 1 ≤ L * 2 ^ L := Nat.mul_pos hL (Nat.two_pow_pos L)
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (L * 2 ^ L) := Nat.mul_le_mul_left L h1
      _ = L ^ 2 * 2 ^ L := by ring
  have hmain := cobBadSet_card_le (L := L) (R := R) (V_max := V_max) (Np := Np) hLR hNp_pos hcop2
  -- Term 2: `(1 - 2^(-L))^(R / L) ≤ 1 / 2^L` via `1 - x ≤ exp(-x)` and `R / L = L * 2^L`:
  have hRL : R / L = L * 2 ^ L := by
    dsimp only [R]
    rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hL]
  have hterm2 : (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) ≤ 1 / (2 : ℝ) ^ L := by
    rw [hRL]
    have hx_pos : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
    have hx_le1 : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h1x : 1 - ((2 : ℝ) ^ L)⁻¹ ≤ Real.exp (-((2 : ℝ) ^ L)⁻¹) := by
      linarith only [Real.add_one_le_exp (-((2 : ℝ) ^ L)⁻¹)]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hx_le1) h1x (L * 2 ^ L)
    rw [← Real.exp_nat_mul] at hpow
    have harg : ((L * 2 ^ L : ℕ) : ℝ) * -((2 : ℝ) ^ L)⁻¹ = -(L : ℝ) := by
      push_cast
      have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [hne]
    rw [harg] at hpow
    have hexp_le : Real.exp (-(L : ℝ)) ≤ 1 / (2 : ℝ) ^ L := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2_le_e L
        _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    exact le_trans hpow hexp_le
  -- Term 3: `(V_max + 3 * 2^R) / Np ≤ 1 / 2^L`:
  have hterm3 : ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) / (Np : ℝ) ≤ 1 / (2 : ℝ) ^ L := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hNp_pos) (by positivity)]
    rw [one_mul]
    have hR : ((2 ^ L * (V_max + 3 * 2 ^ R) : ℕ) : ℝ) ≤ (Np : ℝ) := by exact_mod_cast hNp_large
    push_cast at hR
    linarith only [hR]
  have hadd : (V_max : ℝ) / (2 : ℝ) ^ L + 1 / (2 : ℝ) ^ L + 1 / (2 : ℝ) ^ L =
      ((V_max : ℝ) + 2) / (2 : ℝ) ^ L := by ring
  linarith only [hmain, hterm2, hterm3, hadd]

end PureNatCoboundaryLock

/-!
===============================================================================
SECTION 2: WALL-1 BARRIER 9 — `Aff(ℤ_3)` AMENABILITY & PAIRWISE `L^2(1^⊥)`
           SPECTRAL-GAP REFUTATION (`[AR]`, `[AZ2]`)
===============================================================================

For EVERY finite nonnegative linear combination `S f(x) = ∑_{r < m} c_r f((2^{v_r} x + B_r) % 3^j)`
of Collatz/Syracuse-type affine permutations (`c_r ≥ 0`, `0 ≤ B_r < 2^{v_r}`), the
explicit pure-`ℕ` coboundary witness `v_L = cobVec L R j ∈ 1^⊥` satisfies:
  1. `⟨v_L, S v_L⟩ ≥ Z * (1 - 2 * #Bad / 3^(j - 1)) * ‖v_L‖_2^2`, and
  2. `‖S v_L‖_2^2 ≥ Z^2 * (1 - 2 * #Bad / 3^(j - 1)) * ‖v_L‖_2^2`,
where `Z = ∑_r c_r`. Hence NO positive affine-permutation operator on `Fin (3^j)` can have
ANY uniform `L^2(1^⊥)` spectral gap below `Z` — and whenever `Z > 1`, `S` expands `L^2(1^⊥)`
by `(1 - η) * Z > 1` on arbitrarily deep scales `3^j`.
-/

section Barrier9AffineL2Refutation

/-- Affine permutation `x ↦ (2^v * x + B) % 3^j` on `Fin (3^j)`. -/
def affineMap3 (j v B : ℕ) (x : Fin (3 ^ j)) : Fin (3 ^ j) :=
  ⟨(2 ^ v * x.val + B) % 3 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Composition closure of the `B < 2^v` affine monoid on `Fin (3^j)`. -/
theorem affineMap3_comp (j v₁ B₁ v₂ B₂ : ℕ) (x : Fin (3 ^ j)) :
    affineMap3 j v₁ B₁ (affineMap3 j v₂ B₂ x) =
      affineMap3 j (v₁ + v₂) (2 ^ v₁ * B₂ + B₁) x := by
  apply Fin.ext
  unfold affineMap3
  dsimp only
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  congr 1
  rw [pow_add]
  ring

theorem affine_offset_comp_lt {v₁ B₁ v₂ B₂ : ℕ} (hB₁ : B₁ < 2 ^ v₁) (hB₂ : B₂ < 2 ^ v₂) :
    2 ^ v₁ * B₂ + B₁ < 2 ^ (v₁ + v₂) := by
  have h1 : B₂ + 1 ≤ 2 ^ v₂ := hB₂
  have h2 : 2 ^ v₁ * (B₂ + 1) ≤ 2 ^ v₁ * 2 ^ v₂ := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_succ, ← pow_add] at h2
  omega

/-- Finite nonnegative linear combination of affine-permutation operators on `Fin (3^j)`:
`(affineOp j c v B f)(x) = ∑ r, c r * f ((2^(v r) * x + B r) % 3^j)`. -/
def affineOp (j : ℕ) {m : ℕ} (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (f : Fin (3 ^ j) → ℝ) (x : Fin (3 ^ j)) : ℝ :=
  ∑ r : Fin m, c r * f (affineMap3 j (v r) (B r) x)

/-- Pairwise affine Haar quadratic form:
`∑ r, c r * E_x[f (aff₁ r x) * f (aff₂ r x)]`. -/
noncomputable def affinePairQuad (j : ℕ) {m : ℕ} (c : Fin m → ℝ) (v₁ B₁ v₂ B₂ : Fin m → ℕ)
    (f : Fin (3 ^ j) → ℝ) : ℝ :=
  ∑ r : Fin m, c r *
    taoHaarAvg (fun x => f (affineMap3 j (v₁ r) (B₁ r) x) * f (affineMap3 j (v₂ r) (B₂ r) x))

/-- Single-term pairwise correlation lower bound on `cobVec L R j`:
for ANY two affine shifts `(v₁, B₁), (v₂, B₂)` with `v₁, v₂ ≤ V_max`, `B₁ < 2^v₁`, `B₂ < 2^v₂`,
`E_x[v_L(aff₁ x) * v_L(aff₂ x)] ≥ 2 * (1 - 2 * #Bad / 3^(j - 1))`. -/
theorem taoHaarAvg_cobVec_affine_pair_ge {L R V_max j v₁ B₁ v₂ B₂ : ℕ}
    (hj : 1 ≤ j) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hv₁ : v₁ ≤ V_max) (hB₁ : B₁ < 2 ^ v₁)
    (hv₂ : v₂ ≤ V_max) (hB₂ : B₂ < 2 ^ v₂) :
    2 * (1 - 2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ))) ≤
      taoHaarAvg (fun x =>
        cobVec L R j (affineMap3 j v₁ B₁ x) * cobVec L R j (affineMap3 j v₂ B₂ x)) := by
  set Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  have hNpR_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp_pos
  have h3pow : 3 ^ j = 3 * Np := by dsimp only [Np]; rw [← pow_succ']; congr 1; omega
  have h3powR : ((3 ^ j : ℕ) : ℝ) = 3 * (Np : ℝ) := by exact_mod_cast h3pow
  unfold taoHaarAvg
  rw [← Equiv.sum_comp (fiberEquiv3 hj), Fintype.sum_prod_type]
  -- Bound each fiber `a : Fin Np`: `= 6` if `a.val ∈ cobGoodSet`, `≥ -6` otherwise!
  have hfib : ∀ a : Fin Np,
      (if a.val ∈ cobGoodSet L R V_max Np then (6 : ℝ) else -6) ≤
        ∑ d : Fin 3,
          cobVec L R j (affineMap3 j v₁ B₁ (fiberEquiv3 hj (a, d))) *
          cobVec L R j (affineMap3 j v₂ B₂ (fiberEquiv3 hj (a, d))) := by
    intro a
    split_ifs with hgood
    · have hterm : ∀ d : Fin 3,
          cobVec L R j (affineMap3 j v₁ B₁ (fiberEquiv3 hj (a, d))) *
          cobVec L R j (affineMap3 j v₂ B₂ (fiberEquiv3 hj (a, d))) =
            (cobVec L R j (fiberEquiv3 hj (a, d))) ^ 2 := by
        intro d
        have hmod : (fiberEquiv3 hj (a, d)).val % Np = a.val := by
          change (a.val + d.val * Np) % Np = a.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        have hmem : (fiberEquiv3 hj (a, d)).val % 3 ^ (j - 1) ∈ cobGoodSet L R V_max (3 ^ (j - 1)) := by
          simpa [Np, hmod] using hgood
        have h1 := cobVec_affine_lock hj hL hLR hv₁ hB₁ (fiberEquiv3 hj (a, d)) hmem
        have h2 := cobVec_affine_lock hj hL hLR hv₂ hB₂ (fiberEquiv3 hj (a, d)) hmem
        change cobVec L R j ⟨(2 ^ v₁ * (fiberEquiv3 hj (a, d)).val + B₁) % 3 ^ j, _⟩ *
          cobVec L R j ⟨(2 ^ v₂ * (fiberEquiv3 hj (a, d)).val + B₂) % 3 ^ j, _⟩ = _
        rw [h1, h2, sq]
      simp_rw [hterm]
      exact le_of_eq (cobVec_fiber_sq_sum_six hj a).symm
    · have hterm : ∀ d : Fin 3,
          (-2 : ℝ) ≤ cobVec L R j (affineMap3 j v₁ B₁ (fiberEquiv3 hj (a, d))) *
            cobVec L R j (affineMap3 j v₂ B₂ (fiberEquiv3 hj (a, d))) :=
        fun d => cobVec_mul_ge_neg_two L R j _ _
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun d _ => hterm d)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      norm_num at hsum
      exact hsum
  have hsum_ge : ∑ a : Fin Np, (if a.val ∈ cobGoodSet L R V_max Np then (6 : ℝ) else -6) ≤
      ∑ a : Fin Np, ∑ d : Fin 3,
        cobVec L R j (affineMap3 j v₁ B₁ (fiberEquiv3 hj (a, d))) *
        cobVec L R j (affineMap3 j v₂ B₂ (fiberEquiv3 hj (a, d))) :=
    Finset.sum_le_sum (fun a _ => hfib a)
  -- Evaluate the LHS sum cleanly in terms of `cobBadSet.card`:
  have hval_eq : ∀ a : Fin Np,
      (if a.val ∈ cobGoodSet L R V_max Np then (6 : ℝ) else -6) =
        6 - (if a.val ∈ cobBadSet L R V_max Np then (12 : ℝ) else 0) := by
    intro a
    have ha_r : a.val ∈ Finset.range Np := Finset.mem_range.mpr a.isLt
    unfold cobGoodSet cobBadSet
    simp only [Finset.mem_filter, ha_r, true_and]
    split_ifs with h <;> norm_num
  have hbad_count : (Finset.univ.filter (fun a : Fin Np => a.val ∈ cobBadSet L R V_max Np)).card =
      (cobBadSet L R V_max Np).card := by
    refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro b hb
      have hb_lt : b < Np := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact ⟨⟨b, hb_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hlhs_eval : ∑ a : Fin Np, (if a.val ∈ cobGoodSet L R V_max Np then (6 : ℝ) else -6) =
      6 * (Np : ℝ) - 12 * ((cobBadSet L R V_max Np).card : ℝ) := by
    simp_rw [hval_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hbad_count]
    ring
  rw [hlhs_eval] at hsum_ge
  rw [h3powR, one_div]
  have hinv_pos : (0 : ℝ) ≤ (3 * (Np : ℝ))⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hinv_pos
  have halg : (3 * (Np : ℝ))⁻¹ * (6 * (Np : ℝ) - 12 * ((cobBadSet L R V_max Np).card : ℝ)) =
      2 * (1 - 2 * (((cobBadSet L R V_max Np).card : ℝ) / (Np : ℝ))) := by
    field_simp [hNpR_pos.ne']
    ring
  linarith only [hmul, halg]

/-- **Pairwise Affine Quadratic Form Lower Bound (`affinePairQuad_cobVec_ge`)**:
for ANY finite nonnegative combination of pairs of affine maps with shifts `≤ V_max` and
offsets `< 2^v`:
`affinePairQuad j c v₁ B₁ v₂ B₂ (cobVec L R j) ≥ 2 * (∑ r, c r) * (1 - 2 * #Bad / 3^(j - 1))`. -/
theorem affinePairQuad_cobVec_ge {L R V_max j m : ℕ}
    {c : Fin m → ℝ} {v₁ B₁ v₂ B₂ : Fin m → ℕ}
    (hj : 1 ≤ j) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hc : ∀ r, 0 ≤ c r)
    (hv₁ : ∀ r, v₁ r ≤ V_max) (hB₁ : ∀ r, B₁ r < 2 ^ (v₁ r))
    (hv₂ : ∀ r, v₂ r ≤ V_max) (hB₂ : ∀ r, B₂ r < 2 ^ (v₂ r)) :
    (∑ r : Fin m, c r) *
        (2 * (1 - 2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)))) ≤
      affinePairQuad j c v₁ B₁ v₂ B₂ (cobVec L R j) := by
  unfold affinePairQuad
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left
      (taoHaarAvg_cobVec_affine_pair_ge hj hL hLR (hv₁ r) (hB₁ r) (hv₂ r) (hB₂ r)) (hc r)

/-- Exact identity relating `⟨f, affineOp j c v B f⟩` to `affinePairQuad`. -/
theorem taoHaarAvg_mul_affineOp_eq_pairQuad (j : ℕ) {m : ℕ} (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (f : Fin (3 ^ j) → ℝ) :
    taoHaarAvg (fun x => f x * affineOp j c v B f x) =
      affinePairQuad j c (fun _ => 0) (fun _ => 0) v B f := by
  have hid : ∀ x : Fin (3 ^ j), affineMap3 j 0 0 x = x := by
    intro x; apply Fin.ext; unfold affineMap3; simp [Nat.mod_eq_of_lt x.isLt]
  unfold affinePairQuad affineOp taoHaarAvg
  simp_rw [hid, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Exact identity relating `‖affineOp j c v B f‖_2^2` to a product `affinePairQuad`. -/
theorem taoHaarAvg_affineOp_sq_eq_sum_pairs (j : ℕ) {m : ℕ} (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (f : Fin (3 ^ j) → ℝ) :
    taoHaarAvg (fun x => (affineOp j c v B f x) ^ 2) =
      ∑ r₁ : Fin m, ∑ r₂ : Fin m, (c r₁ * c r₂) *
        taoHaarAvg (fun x =>
          f (affineMap3 j (v r₁) (B r₁) x) * f (affineMap3 j (v r₂) (B r₂) x)) := by
  unfold taoHaarAvg affineOp
  have hsq : ∀ x : Fin (3 ^ j),
      (∑ r : Fin m, c r * f (affineMap3 j (v r) (B r) x)) ^ 2 =
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, (c r₁ * c r₂) *
          (f (affineMap3 j (v r₁) (B r₁) x) * f (affineMap3 j (v r₂) (B r₂) x)) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- Exact finite-scale `L^2(1^⊥)` inner-product and norm lower bounds for `affineOp` on `cobVec`. -/
theorem affineOp_cobVec_l2_lower_bounds {L R V_max j m : ℕ}
    {c : Fin m → ℝ} {v B : Fin m → ℕ}
    (hj : 1 ≤ j) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hc : ∀ r, 0 ≤ c r) (hv : ∀ r, v r ≤ V_max) (hB : ∀ r, B r < 2 ^ (v r)) :
    let Z : ℝ := ∑ r : Fin m, c r
    let β : ℝ := ((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)
    Z * (1 - 2 * β) * taoHaarAvg (fun x => (cobVec L R j x) ^ 2) ≤
        taoHaarAvg (fun x => cobVec L R j x * affineOp j c v B (cobVec L R j) x) ∧
      Z ^ 2 * (1 - 2 * β) * taoHaarAvg (fun x => (cobVec L R j x) ^ 2) ≤
        taoHaarAvg (fun x => (affineOp j c v B (cobVec L R j) x) ^ 2) := by
  intro Z β
  have hnorm : taoHaarAvg (fun x => (cobVec L R j x) ^ 2) = 2 := taoHaarAvg_cobVec_sq_eq_two hj
  constructor
  · rw [hnorm, taoHaarAvg_mul_affineOp_eq_pairQuad]
    have h1 := affinePairQuad_cobVec_ge (L := L) (R := R) (V_max := V_max) (j := j)
      (c := c) (v₁ := fun _ => 0) (B₁ := fun _ => 0) (v₂ := v) (B₂ := B)
      hj hL hLR hc (fun _ => Nat.zero_le _) (fun _ => by norm_num) hv hB
    dsimp only [Z, β]
    linarith only [h1]
  · rw [hnorm, taoHaarAvg_affineOp_sq_eq_sum_pairs]
    have hterm : ∀ r₁ r₂ : Fin m,
        (c r₁ * c r₂) * (2 * (1 - 2 * β)) ≤
          (c r₁ * c r₂) * taoHaarAvg (fun x =>
            cobVec L R j (affineMap3 j (v r₁) (B r₁) x) *
            cobVec L R j (affineMap3 j (v r₂) (B r₂) x)) :=
      fun r₁ r₂ => mul_le_mul_of_nonneg_left
        (taoHaarAvg_cobVec_affine_pair_ge hj hL hLR (hv r₁) (hB r₁) (hv r₂) (hB r₂))
        (mul_nonneg (hc r₁) (hc r₂))
    have hsum : ∑ r₁ : Fin m, ∑ r₂ : Fin m, (c r₁ * c r₂) * (2 * (1 - 2 * β)) ≤
        ∑ r₁ : Fin m, ∑ r₂ : Fin m, (c r₁ * c r₂) * taoHaarAvg (fun x =>
          cobVec L R j (affineMap3 j (v r₁) (B r₁) x) *
          cobVec L R j (affineMap3 j (v r₂) (B r₂) x)) :=
      Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => hterm r₁ r₂
    have hfac : ∑ r₁ : Fin m, ∑ r₂ : Fin m, (c r₁ * c r₂) * (2 * (1 - 2 * β)) =
        Z ^ 2 * (1 - 2 * β) * 2 := by
      have h1 : ∀ r₁ : Fin m,
          ∑ r₂ : Fin m, (c r₁ * c r₂) * (2 * (1 - 2 * β)) =
            c r₁ * Z * (2 * (1 - 2 * β)) := by
        intro r₁
        dsimp only [Z]
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [h1]
      dsimp only [Z]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    linarith only [hsum, hfac]

/-- Helper: given any `V_max : ℕ` and `η > 0`, choose explicit `L ≥ 1`, `R = L^2 * 2^L`, and
scale threshold `j₀ ≥ 1` such that `2 * #Bad / 3^(j - 1) ≤ η` for EVERY `j ≥ j₀`. -/
theorem exists_coboundary_params_for_eta (V_max : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L R j₀ : ℕ, 1 ≤ L ∧ L ≤ R ∧ 1 ≤ j₀ ∧
      ∀ j, j₀ ≤ j →
        2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)) ≤ η := by
  -- Choose `L ≥ 1` with `2 * (V_max + 2) / 2^L ≤ η` via `L < 2^L`:
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ((V_max : ℝ) + 2)) / η)
  set L : ℕ := max 1 N
  have hL1 : 1 ≤ L := le_max_left 1 N
  have hLN : N ≤ L := le_max_right 1 N
  set R : ℕ := L ^ 2 * 2 ^ L
  have hLR : L ≤ R := by
    dsimp only [R]
    have h1 : 1 ≤ L * 2 ^ L := Nat.mul_pos hL1 (Nat.two_pow_pos L)
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (L * 2 ^ L) := Nat.mul_le_mul_left L h1
      _ = L ^ 2 * 2 ^ L := by ring
  set M : ℕ := 2 ^ L * (V_max + 3 * 2 ^ R)
  refine ⟨L, R, M + 1, hL1, hLR, by omega, ?_⟩
  intro j hj
  have hM_le_Np : M ≤ 3 ^ (j - 1) := by
    have h1 : M < 3 ^ M := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ M ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcop : Nat.Coprime 2 (3 ^ (j - 1)) := (by decide : Nat.Coprime 2 3).pow_right (j - 1)
  have hbad := cobBadSet_card_le_simple hL1 hcop hM_le_Np
  have h2L_gt : (2 * ((V_max : ℝ) + 2)) / η < (2 : ℝ) ^ L := by
    have hL_lt_2L : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self (n := L)
    have hNR : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLN
    linarith only [hN, hNR, hL_lt_2L]
  have hfrac_le : 2 * (((V_max : ℝ) + 2) / (2 : ℝ) ^ L) ≤ η := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [div_lt_iff₀ hη] at h2L_gt
    rw [show 2 * (((V_max : ℝ) + 2) / (2 : ℝ) ^ L) = (2 * ((V_max : ℝ) + 2)) / (2 : ℝ) ^ L by ring,
      div_le_iff₀ h2L_pos]
    linarith only [h2L_gt]
  linarith only [hbad, hfrac_le]

/-- **Wall-1 Barrier 9 — Universal Pairwise `L^2(1^⊥)` Spectral-Gap Refutation (`[AZ2]`)**:
for EVERY finite nonnegative affine-permutation operator `S f(x) = ∑_{r < m} c_r f((2^{v_r} x + B_r) % 3^j)`
(`c_r ≥ 0`, `B_r < 2^{v_r}`, total mass `Z = ∑_r c_r`) and EVERY `η > 0`, there exist
explicit pure-`ℕ` parameters `(L, R, j₀)` such that on EVERY deep scale `j ≥ j₀`,
`v = cobVec L R j` satisfies:
  1. `taoHaarAvg v = 0` (`v ∈ 1^⊥`),
  2. `taoHaarAvg (v^2) = 2` (`v ≠ 0`),
  3. `⟨v, S v⟩ ≥ (1 - η) * Z * ‖v‖_2^2`, and
  4. `‖S v‖_2^2 ≥ (1 - η) * Z^2 * ‖v‖_2^2`. -/
theorem barrier9_affine_l2_perp_refutation {m : ℕ}
    (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (hc : ∀ r, 0 ≤ c r) (hB : ∀ r, B r < 2 ^ (v r))
    {η : ℝ} (hη : 0 < η) :
    ∃ L R j₀ : ℕ, 1 ≤ L ∧ L ≤ R ∧ 1 ≤ j₀ ∧
      ∀ j, j₀ ≤ j →
        let w := cobVec L R j
        let Z := ∑ r : Fin m, c r
        taoHaarAvg w = 0 ∧
        taoHaarAvg (fun x => (w x) ^ 2) = 2 ∧
        (1 - η) * Z * taoHaarAvg (fun x => (w x) ^ 2) ≤
          taoHaarAvg (fun x => w x * affineOp j c v B w x) ∧
        (1 - η) * Z ^ 2 * taoHaarAvg (fun x => (w x) ^ 2) ≤
          taoHaarAvg (fun x => (affineOp j c v B w x) ^ 2) := by
  set V_max : ℕ := Finset.univ.sup v
  have hv : ∀ r : Fin m, v r ≤ V_max := fun r => Finset.le_sup (Finset.mem_univ r)
  obtain ⟨L, R, j₀, hL1, hLR, hj₀, hbad⟩ := exists_coboundary_params_for_eta V_max hη
  refine ⟨L, R, j₀, hL1, hLR, hj₀, ?_⟩
  intro j hj
  have hj1 : 1 ≤ j := le_trans hj₀ hj
  have hZ_nonneg : 0 ≤ ∑ r : Fin m, c r := Finset.sum_nonneg (fun r _ => hc r)
  have hbounds := affineOp_cobVec_l2_lower_bounds (L := L) (R := R) (V_max := V_max) (j := j)
    hj1 hL1 hLR hc hv hB
  have hηj := hbad j hj
  have h1m : 1 - η ≤
      1 - 2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)) := by
    linarith only [hηj]
  have hnorm : taoHaarAvg (fun x => (cobVec L R j x) ^ 2) = 2 := taoHaarAvg_cobVec_sq_eq_two hj1
  refine ⟨taoHaarAvg_cobVec_eq_zero hj1, hnorm, ?_, ?_⟩
  · have h1 : (1 - η) * (∑ r : Fin m, c r) * 2 ≤
        (∑ r : Fin m, c r) *
          (1 - 2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ))) * 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1m (mul_nonneg hZ_nonneg (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [hmul]
    rw [hnorm] at hbounds ⊢
    linarith only [h1, hbounds.1]
  · have h2 : (1 - η) * (∑ r : Fin m, c r) ^ 2 * 2 ≤
        (∑ r : Fin m, c r) ^ 2 *
          (1 - 2 * (((cobBadSet L R V_max (3 ^ (j - 1))).card : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ))) * 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1m
        (mul_nonneg (sq_nonneg (∑ r : Fin m, c r)) (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [hmul]
    rw [hnorm] at hbounds ⊢
    linarith only [h2, hbounds.2]

/-- **Wall-1 Barrier 9 — Strict Spectral-Gap & Contraction Negation**:
for EVERY finite nonnegative affine-permutation operator `S` (`c_r ≥ 0`, `B_r < 2^{v_r}`):
1. Whenever `0 < Z = ∑ c_r`, `S` has **NO uniform `L^2(1^⊥)` spectral gap** below `Z`
   (neither in Rayleigh quotient `⟨w, S w⟩ ≤ θ ‖w‖_2^2` nor in operator norm `‖S w‖_2^2 ≤ θ^2 ‖w‖_2^2`
   for any `θ < Z`).
2. In particular, whenever `1 < Z` (the positive-mass Wall-1 regime), `S` CANNOT contract `L^2(1^⊥)`! -/
theorem barrier9_refutes_l2_perp_spectral_gap {m : ℕ}
    (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (hc : ∀ r, 0 ≤ c r) (hB : ∀ r, B r < 2 ^ (v r))
    (hZ : 0 < ∑ r : Fin m, c r) :
    (¬ ∃ θ : ℝ, θ < ∑ r : Fin m, c r ∧
        ∀ j, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ, taoHaarAvg w = 0 →
          taoHaarAvg (fun x => w x * affineOp j c v B w x) ≤
            θ * taoHaarAvg (fun x => (w x) ^ 2)) ∧
    (¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < ∑ r : Fin m, c r ∧
        ∀ j, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ, taoHaarAvg w = 0 →
          taoHaarAvg (fun x => (affineOp j c v B w x) ^ 2) ≤
            ρ ^ 2 * taoHaarAvg (fun x => (w x) ^ 2)) := by
  set Z : ℝ := ∑ r : Fin m, c r
  constructor
  · rintro ⟨θ, hθZ, hbound⟩
    set η : ℝ := (Z - θ) / (2 * Z)
    have hη_pos : 0 < η := div_pos (by linarith only [hθZ]) (by linarith only [hZ])
    obtain ⟨L, R, j₀, _, _, hj₀, hspec⟩ := barrier9_affine_l2_perp_refutation c v B hc hB hη_pos
    obtain ⟨hmean, hnorm, hray, _⟩ := hspec j₀ le_rfl
    have hub := hbound j₀ hj₀ (cobVec L R j₀) hmean
    rw [hnorm] at hray hub
    have h1m : (1 - η) * Z = (Z + θ) / 2 := by
      dsimp only [η]; field_simp [hZ.ne']; ring
    rw [h1m] at hray
    linarith only [hray, hub, hθZ]
  · rintro ⟨ρ, hρ0, hρZ, hbound⟩
    set η : ℝ := (Z ^ 2 - ρ ^ 2) / (2 * Z ^ 2)
    have hZ2 : 0 < Z ^ 2 := sq_pos_of_pos hZ
    have hρ2_lt : ρ ^ 2 < Z ^ 2 := by nlinarith only [hρ0, hρZ]
    have hη_pos : 0 < η := div_pos (by linarith only [hρ2_lt]) (by linarith only [hZ2])
    obtain ⟨L, R, j₀, _, _, hj₀, hspec⟩ := barrier9_affine_l2_perp_refutation c v B hc hB hη_pos
    obtain ⟨hmean, hnorm, _, hsq⟩ := hspec j₀ le_rfl
    have hub := hbound j₀ hj₀ (cobVec L R j₀) hmean
    rw [hnorm] at hsq hub
    have h1m : (1 - η) * Z ^ 2 = (Z ^ 2 + ρ ^ 2) / 2 := by
      dsimp only [η]; field_simp [hZ2.ne']; ring
    rw [h1m] at hsq
    linarith only [hsq, hub, hρ2_lt]

end Barrier9AffineL2Refutation

/-!
===============================================================================
SECTION 3: WALL-1 BARRIER 10 — ALL-`m`, ALL-`q` PURE HARNACK-CONE REFUTATION
           FOR THE FULL ITERATED TAO OPERATOR `K_2^m` (`[AY1-4]`)
===============================================================================

For EVERY Harnack cone `InHarnackCone c_min c_max` (`0 < c_min < 1 < c_max`),
EVERY iterate depth `m ≥ 1`, and EVERY negative moment `q > 0`:
1. Stacking `K` consecutive scales of the `0^L`-stopping-time multiplier
   `M_j = 1 + ε * cobVec L R j ∈ [c_min, c_max]` produces an exact multiplicative
   `3`-adic martingale `f_K ∈ InHarnackCone c_min c_max` with
   `E[f_K^(-q)] = ψ(ε, q)^K → +∞` (`ψ(ε, q) > 1` by strict convexity of `x ↦ x^(-q)`).
2. By `m`-step induction using the exact `J`-step iterated resolvent identity of `K_2`,
   every `(2 * m * J)`-affine-locked `t : Fin (3^n)` satisfies the pointwise lock bound
   `(K_2^m f)(3^m * t + c) ≤ taoDensity (m + 1) c * f t + m * 2^m * 4^(-J) * M_f`.
3. Consequently, for EVERY `M > 0` and `η > 0`, there exists `f_K ∈ InHarnackCone c_min c_max`
   with `E[f_K^(-q)] ≥ M` and `E[(K_2^m f_K)^(-q)] ≥ (1 - η) * Z_{m+1}(-q) * E[f_K^(-q)]`,
   where `Z_{m+1}(-q) = E[(taoDensity (m + 1))^(-q)] > 1` strictly for EVERY `m ≥ 1, q > 0` —
   refuting EVERY pure Harnack-cone Foster–Lyapunov drift inequality
   `E[(K_2^m f)^(-q)] ≤ θ E[f^(-q)] + B` for every `θ < Z_{m+1}(-q)` (in particular every `θ < 1`).
-/

section Barrier10HarnackConeRefutation

/-! ### Strict Convexity Tangent Bound for `x ↦ x ^ (-q)` (`q > 0`) -/

/-- Strict tangent inequality for `x ↦ x^(-q)` at `x = 1`:
for every `q > 0` and `x > 0` with `x ≠ 1`, `1 - q * (x - 1) < x ^ (-q)`. -/
theorem rpow_neg_gt_tangent {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hx1 : x ≠ 1) :
    1 - q * (x - 1) < x ^ (-q) := by
  have hlog : Real.log x < x - 1 := Real.log_lt_sub_one_of_pos hx hx1
  have hexp : -q * Real.log x + 1 ≤ Real.exp (-q * Real.log x) := Real.add_one_le_exp _
  have hrpow : x ^ (-q) = Real.exp (-q * Real.log x) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [hrpow]
  have hmul : q * Real.log x < q * (x - 1) := mul_lt_mul_of_pos_left hlog hq
  linarith only [hmul, hexp]

theorem rpow_neg_ge_tangent {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    1 - q * (x - 1) ≤ x ^ (-q) := by
  by_cases hx1 : x = 1
  · subst hx1; simp
  · exact le_of_lt (rpow_neg_gt_tangent hq hx hx1)

/-- Strict Jensen excess on `Fin (3^m)`: every non-constant positive mean-`1` density `p`
satisfies `1 < taoHaarAvg (fun c => (p c) ^ (-q))` for EVERY `q > 0`. -/
theorem taoHaarAvg_rpow_neg_gt_one {m : ℕ} {p : Fin (3 ^ m) → ℝ} {q : ℝ}
    (hq : 0 < q) (hp_pos : ∀ c, 0 < p c) (hp_avg : taoHaarAvg p = 1)
    (hp_ne : ∃ c₀, p c₀ ≠ 1) :
    1 < taoHaarAvg (fun c => (p c) ^ (-q)) := by
  rcases hp_ne with ⟨c₀, hc₀⟩
  have hsum_lt :
      ∑ c : Fin (3 ^ m), (1 - q * (p c - 1)) < ∑ c : Fin (3 ^ m), (p c) ^ (-q) :=
    Finset.sum_lt_sum (fun c _ => rpow_neg_ge_tangent hq (hp_pos c))
      ⟨c₀, Finset.mem_univ c₀, rpow_neg_gt_tangent hq (hp_pos c₀) hc₀⟩
  have hN_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hsum_p : ∑ c : Fin (3 ^ m), p c = ((3 ^ m : ℕ) : ℝ) := by
    unfold taoHaarAvg at hp_avg
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hN_pos.ne'] at hp_avg
    linarith only [hp_avg]
  have hlhs : ∑ c : Fin (3 ^ m), (1 - q * (p c - 1)) = ((3 ^ m : ℕ) : ℝ) := by
    have hexp : ∀ c : Fin (3 ^ m), 1 - q * (p c - 1) = (1 + q) - q * p c := fun c => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_p]
    ring
  rw [hlhs] at hsum_lt
  unfold taoHaarAvg
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hN_pos, one_mul]
  exact hsum_lt

/-- Exact strict positivity of the negative-moment excess `1 < Z_{m+1}(-q)` for EVERY
iterate depth `m ≥ 1` and EVERY exponent `q > 0`! -/
theorem taoDensity_neg_moment_gt_one {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) :
    1 < taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) := by
  have hpos : ∀ c : Fin (3 ^ m), 0 < taoDensity (m + 1) c := fun c =>
    taoDensity_pos (by omega : 1 ≤ m + 1) c
  have havg : taoHaarAvg (taoDensity (m + 1)) = 1 :=
    taoDensity_avg_eq_one (by omega : 1 ≤ m + 1)
  have hnotconst : ∃ c₀ : Fin (3 ^ m), taoDensity (m + 1) c₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hcontra : ∀ k : ℕ, 1 ≤ k → (∀ c : Fin (3 ^ k), taoDensity (k + 1) c = 1) → False := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ hkall
        cases k with
        | zero =>
          have h0 : taoDensity 2 0 = 1 := hkall 0
          have hex := taoDensity_two_exact 0
          have hnum : taoDensity2Num 0 = 8 := by decide
          rw [hnum] at hex
          norm_num at hex
          linarith only [h0, hex]
        | succ k' =>
          apply ih (by omega)
          intro r
          have hlm := taoLiftMean3_taoDensity (k := k' + 3) (by omega) r
          change taoDensity (k' + 3 - 1) r = 1
          rw [← hlm]
          unfold taoLiftMean3
          simp only [hkall]
          norm_num
    exact hcontra m hm hall
  exact taoHaarAvg_rpow_neg_gt_one hq hpos havg hnotconst

/-! ### Multiplicative `3`-Adic Coboundary Martingale Stack in `InHarnackCone c_min c_max` -/

/-- Single-scale Harnack coboundary multiplier `M_j(x) = 1 + ε * cobVec L R j x`. -/
def cobHarnackMult (ε : ℝ) (L R j : ℕ) (x : Fin (3 ^ j)) : ℝ :=
  1 + ε * cobVec L R j x

/-- Exact single-scale negative-moment growth factor
`ψ(ε, q) = (1/3) * ((1 - 2*ε)^(-q) + 2 * (1 + ε)^(-q))`. -/
noncomputable def cobHarnackPsi (ε q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((1 - 2 * ε) ^ (-q) + 2 * (1 + ε) ^ (-q))

theorem one_lt_cobHarnackPsi {ε q : ℝ} (hε0 : 0 < ε) (hε2 : 2 * ε < 1) (hq : 0 < q) :
    1 < cobHarnackPsi ε q := by
  have h1 : 1 - q * ((1 - 2 * ε) - 1) < (1 - 2 * ε) ^ (-q) :=
    rpow_neg_gt_tangent hq (by linarith only [hε2]) (by linarith only [hε0])
  have h2 : 1 - q * ((1 + ε) - 1) < (1 + ε) ^ (-q) :=
    rpow_neg_gt_tangent hq (by linarith only [hε0]) (by linarith only [hε0])
  unfold cobHarnackPsi
  linarith only [h1, h2]

theorem cobHarnackMult_bounds {c_min c_max ε : ℝ} {L R j : ℕ}
    (hε0 : 0 < ε) (hlo : c_min ≤ 1 - 2 * ε) (hhi : 1 + ε ≤ c_max) (x : Fin (3 ^ j)) :
    c_min ≤ cobHarnackMult ε L R j x ∧ cobHarnackMult ε L R j x ≤ c_max := by
  unfold cobHarnackMult
  rcases cobVec_mem_values L R j x with hx | hx <;> rw [hx] <;> constructor <;> linarith only [hε0, hlo, hhi]

theorem cobHarnackMult_fiber_avg {ε : ℝ} {L R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    (1 / 3 : ℝ) * ∑ d : Fin 3, cobHarnackMult ε L R j (fiberEquiv3 hj (a, d)) = 1 := by
  unfold cobHarnackMult
  have hsum : ∑ d : Fin 3, cobVec L R j (fiberEquiv3 hj (a, d)) = 0 := cobVec_fiber_sum_zero hj a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem cobHarnackMult_fiber_rpow_avg {ε q : ℝ} {L R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    (1 / 3 : ℝ) * ∑ d : Fin 3, (cobHarnackMult ε L R j (fiberEquiv3 hj (a, d))) ^ (-q) =
      cobHarnackPsi ε q := by
  have hNp_pos : 0 < 3 ^ (j - 1) := Nat.pow_pos (by decide)
  rw [Fin.sum_univ_three]
  have hterm : ∀ d : Fin 3,
      cobHarnackMult ε L R j (fiberEquiv3 hj (a, d)) =
        if d.val = (cobShift L R (3 ^ (j - 1)) a.val).val then 1 - 2 * ε else 1 + ε := by
    intro d
    unfold cobHarnackMult cobVec fiberEquiv3
    simp only [Equiv.coe_fn_mk]
    have hdiv : (a.val + d.val * 3 ^ (j - 1)) / 3 ^ (j - 1) = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * 3 ^ (j - 1)) % 3 ^ (j - 1) = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    simp only [hdiv, hmod]
    split_ifs <;> ring
  rw [hterm 0, hterm 1, hterm 2]
  have hlt3 : (cobShift L R (3 ^ (j - 1)) a.val).val < 3 := ZMod.val_lt _
  set s := (cobShift L R (3 ^ (j - 1)) a.val).val
  unfold cobHarnackPsi
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with hs | hs | hs <;> simp only [hs, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

/-- Tower law for `projMod3`: projecting to level `n` first, then to level `r ≤ n`, equals
projecting directly from `n + 1` to `r`. -/
private theorem projMod3_comp_succ {r n : ℕ} (hr : r ≤ n) (g : Fin (3 ^ (n + 1)) → ℝ)
    (a : Fin (3 ^ r)) :
    projMod3 (Nat.le_succ_of_le hr) g a = projMod3 hr (projMod3 (Nat.le_succ n) g) a := by
  unfold projMod3
  have hsub : n + 1 - r = (n - r) + 1 := by omega
  have hpow_split : 3 ^ (n + 1 - r) = 3 * 3 ^ (n - r) := by rw [hsub, pow_succ']
  have hpow_nr : 3 ^ (n - r) * 3 ^ r = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have hpos_nr : 0 < 3 ^ (n - r) := Nat.pow_pos (by decide)
  let e : Fin (3 ^ (n - r)) × Fin 3 ≃ Fin (3 ^ (n + 1 - r)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (n - r), by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith [hpow_split]⟩
      invFun := fun s =>
        (⟨s.val % 3 ^ (n - r), Nat.mod_lt _ hpos_nr⟩,
         ⟨s.val / 3 ^ (n - r), (Nat.div_lt_iff_lt_mul hpos_nr).mpr (by
           have := s.isLt; nlinarith [hpow_split])⟩)
      left_inv := fun ⟨u, d⟩ => by
        ext <;> dsimp only
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        · rw [Nat.add_mul_div_right _ _ hpos_nr, Nat.div_eq_of_lt u.isLt, zero_add]
      right_inv := fun s => by
        ext; dsimp only
        have := Nat.mod_add_div s.val (3 ^ (n - r)); linarith }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ u : Fin (3 ^ (n - r)),
      ∑ d : Fin 3, g ⟨a.val + (e (u, d)).val * 3 ^ r, by
        have h1 := (e (u, d)).isLt; have h2 := a.isLt
        have h3 : 3 ^ (n + 1 - r) * 3 ^ r = 3 ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        nlinarith⟩ =
      ∑ d : Fin (3 ^ (n + 1 - n)),
        g ⟨(a.val + u.val * 3 ^ r) + d.val * 3 ^ n, by
          have h1 : u.val + 1 ≤ 3 ^ (n - r) := u.isLt
          have h2 := a.isLt
          have h3 : d.val + 1 ≤ 3 ^ (n + 1 - n) := d.isLt
          have h4 : 3 ^ (n + 1 - n) = 3 := by rw [Nat.add_sub_cancel_left, pow_one]
          have h5 : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
          have hm1 : (u.val + 1) * 3 ^ r ≤ 3 ^ n := by
            calc (u.val + 1) * 3 ^ r ≤ 3 ^ (n - r) * 3 ^ r := Nat.mul_le_mul_right _ h1
              _ = 3 ^ n := hpow_nr
          have hm2 : (d.val + 1) * 3 ^ n ≤ 3 ^ (n + 1) := by
            calc (d.val + 1) * 3 ^ n ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
              _ = 3 ^ (n + 1) := h5.symm
          rw [Nat.succ_mul] at hm1 hm2
          omega⟩ := by
    intro u
    let ed : Fin 3 ≃ Fin (3 ^ (n + 1 - n)) := finCongr (by rw [Nat.add_sub_cancel_left, pow_one])
    refine Fintype.sum_equiv ed _ _ fun d => ?_
    congr 1; apply Fin.ext
    change a.val + (u.val + d.val * 3 ^ (n - r)) * 3 ^ r = a.val + u.val * 3 ^ r + d.val * 3 ^ n
    have hcalc : a.val + (u.val + d.val * 3 ^ (n - r)) * 3 ^ r =
        a.val + u.val * 3 ^ r + d.val * (3 ^ (n - r) * 3 ^ r) := by ring
    rw [hcalc, hpow_nr]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have h1 : (3 : ℝ) ^ (n + 1 - n) = 3 := by rw [Nat.add_sub_cancel_left, pow_one]
  have h2 : (3 : ℝ) ^ (n + 1 - r) = 3 * (3 : ℝ) ^ (n - r) := by rw [hsub, pow_succ']
  rw [h1, h2]
  have hne : (3 : ℝ) ^ (n - r) ≠ 0 := by positivity
  field_simp [hne]

/-- Constant `1` lies in `InHarnackCone c_min c_max` whenever `0 < c_min ≤ 1 ≤ c_max`. -/
theorem inHarnackCone_const_one {c_min c_max : ℝ} {n : ℕ}
    (hmin : c_min ≤ 1) (hmax : 1 ≤ c_max) :
    InHarnackCone c_min c_max (fun _ : Fin (3 ^ n) => (1 : ℝ)) := by
  have hproj : ∀ {m : ℕ} (hm : m ≤ n) (i : Fin (3 ^ m)),
      projMod3 hm (fun _ : Fin (3 ^ n) => (1 : ℝ)) i = 1 := by
    intro m hm i
    unfold projMod3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : (3 : ℝ) ^ (n - m) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  refine ⟨fun _ => zero_lt_one, ?_, ?_⟩
  · rw [haarMean_eq_taoHaarAvg]
    unfold taoHaarAvg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    field_simp [hne]
  · intro r i
    unfold lift3
    have h1 := hproj (Nat.le_of_lt r.isLt) ⟨i.val % 3 ^ r.val, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have h2 := hproj (Nat.succ_le_of_lt r.isLt) i
    rw [h1, h2, mul_one, mul_one]
    exact ⟨hmin, hmax⟩

/-- **1-Step Multiplicative Martingale Closure of `InHarnackCone`**:
multiplying `lift3 f` (`f ∈ InHarnackCone c_min c_max`) by ANY fiber-mean-`1` multiplier
`M ∈ [c_min, c_max]` preserves `InHarnackCone c_min c_max` identically! -/
theorem inHarnackCone_mul_lift3 {c_min c_max : ℝ} {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    {M : Fin (3 ^ (n + 1)) → ℝ}
    (hc_pos : 0 < c_min) (hf : InHarnackCone c_min c_max f)
    (hM_bounds : ∀ x, c_min ≤ M x ∧ M x ≤ c_max)
    (hM_avg : ∀ a : Fin (3 ^ n),
      (1 / 3 : ℝ) * ∑ d : Fin 3, M (fiberEquiv3 (Nat.succ_pos n) (a, d)) = 1) :
    InHarnackCone c_min c_max (fun x : Fin (3 ^ (n + 1)) => lift3 f x * M x) := by
  set g : Fin (3 ^ (n + 1)) → ℝ := fun x => lift3 f x * M x
  have hproj_top : projMod3 (Nat.le_succ n) g = f := by
    funext a
    unfold projMod3
    have h1 : (3 : ℝ) ^ (n + 1 - n) = 3 := by rw [Nat.add_sub_cancel_left, pow_one]
    rw [h1]
    let ed : Fin 3 ≃ Fin (3 ^ (n + 1 - n)) := finCongr (by rw [Nat.add_sub_cancel_left, pow_one])
    rw [← Fintype.sum_equiv ed _ _ (fun _ => rfl)]
    have hterm : ∀ d : Fin 3,
        g ⟨a.val + (ed d).val * 3 ^ n, by
          have hlt := (ed d).isLt; have ha := a.isLt
          have hpow : 3 ^ (n + 1 - n) = 3 := by rw [Nat.add_sub_cancel_left, pow_one]
          have hpow2 : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
          nlinarith⟩ = f a * M (fiberEquiv3 (Nat.succ_pos n) (a, d)) := by
      intro d
      dsimp only [g, lift3, ed, fiberEquiv3]
      congr 1
      · congr 1; apply Fin.ext; dsimp only
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    simp_rw [hterm, ← Finset.mul_sum]
    have havg := hM_avg a
    rw [show (1 / 3 : ℝ) * (f a * ∑ d : Fin 3, M (fiberEquiv3 (Nat.succ_pos n) (a, d))) =
        f a * ((1 / 3 : ℝ) * ∑ d : Fin 3, M (fiberEquiv3 (Nat.succ_pos n) (a, d))) by ring,
      havg, mul_one]
  have hproj_le : ∀ {r : ℕ} (hr : r ≤ n), projMod3 (Nat.le_succ_of_le hr) g = projMod3 hr f := by
    intro r hr
    funext a
    rw [projMod3_comp_succ hr g a, hproj_top]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact mul_pos (hf.1 _) (lt_of_lt_of_le hc_pos (hM_bounds x).1)
  · have h0 := congrFun (hproj_le (Nat.zero_le n)) ⟨0, by decide⟩
    rw [projMod3_zero_eq_haarMean, projMod3_zero_eq_haarMean] at h0
    rw [h0, hf.2.1]
  · intro r i
    by_cases hlt : r.val < n
    · have h1 := congrFun (hproj_le (Nat.le_of_lt hlt))
        ⟨i.val % 3 ^ r.val, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have h2 := congrFun (hproj_le (Nat.succ_le_of_lt hlt)) i
      let hr_fin : Fin n := ⟨r.val, hlt⟩
      have horig := hf.2.2 hr_fin i
      unfold lift3 at horig ⊢
      rw [h1, h2]
      exact horig
    · cases r with
      | mk rv hrv =>
        dsimp only at hlt ⊢
        have hrn : rv = n := by omega
        subst hrn
        have h1 : projMod3 (Nat.le_of_lt hrv) g = f := hproj_top
        have h2 : projMod3 (Nat.succ_le_of_lt hrv) g i = g i := projMod3_self g i
        rw [h1, h2]
        have hfpos : 0 < lift3 f i := hf.1 _
        have hMb := hM_bounds i
        dsimp only [g]
        exact ⟨by nlinarith only [hfpos, hMb.1], by nlinarith only [hfpos, hMb.2]⟩

/-- The `K`-scale multiplicative `0^L`-stopping-time coboundary martingale stack
`f_K : Fin (3^(j₀ + K)) → ℝ`. -/
def cobHarnackStack (ε : ℝ) (L R j₀ : ℕ) : (K : ℕ) → Fin (3 ^ (j₀ + K)) → ℝ
  | 0 => fun _ => 1
  | K + 1 => fun x => lift3 (cobHarnackStack ε L R j₀ K) x * cobHarnackMult ε L R (j₀ + K + 1) x

theorem inHarnackCone_cobHarnackStack {c_min c_max ε : ℝ} {L R j₀ : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min ≤ 1) (hc_hi : 1 ≤ c_max)
    (hε0 : 0 < ε) (hlo : c_min ≤ 1 - 2 * ε) (hhi : 1 + ε ≤ c_max) (K : ℕ) :
    InHarnackCone c_min c_max (cobHarnackStack ε L R j₀ K) := by
  induction K with
  | zero => exact inHarnackCone_const_one hc_lo hc_hi
  | succ K ih =>
    exact inHarnackCone_mul_lift3 hc_pos ih
      (fun x => cobHarnackMult_bounds hε0 hlo hhi x)
      (fun a => cobHarnackMult_fiber_avg (Nat.succ_pos (j₀ + K)) a)

theorem cobHarnackStack_bounds {c_min c_max ε : ℝ} {L R j₀ : ℕ}
    (hc_pos : 0 < c_min) (hε0 : 0 < ε) (hlo : c_min ≤ 1 - 2 * ε) (hhi : 1 + ε ≤ c_max)
    (K : ℕ) (x : Fin (3 ^ (j₀ + K))) :
    c_min ^ K ≤ cobHarnackStack ε L R j₀ K x ∧ cobHarnackStack ε L R j₀ K x ≤ c_max ^ K := by
  induction K with
  | zero => simp [cobHarnackStack]
  | succ K ih =>
    unfold cobHarnackStack
    have hprev := ih ⟨x.val % 3 ^ (j₀ + K), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hM := cobHarnackMult_bounds (L := L) (R := R) (j := j₀ + K + 1) hε0 hlo hhi x
    have hc_minK : 0 ≤ c_min ^ K := pow_nonneg hc_pos.le K
    have hM_pos : 0 ≤ cobHarnackMult ε L R (j₀ + K + 1) x := le_trans hc_pos.le hM.1
    have hprev_pos : 0 ≤ lift3 (cobHarnackStack ε L R j₀ K) x := le_trans hc_minK hprev.1
    constructor
    · rw [pow_succ]
      exact mul_le_mul hprev.1 hM.1 hc_pos.le hprev_pos
    · rw [pow_succ]
      exact mul_le_mul hprev.2 hM.2 hM_pos (pow_nonneg (le_trans hc_pos.le (le_trans hM.1 hM.2)) K)

/-- Exact closed-form negative moment of `cobHarnackStack`:
`taoHaarAvg ((cobHarnackStack ε L R j₀ K)^(-q)) = (cobHarnackPsi ε q)^K`. -/
theorem taoHaarAvg_cobHarnackStack_rpow {c_min c_max ε q : ℝ} {L R j₀ : ℕ}
    (hc_pos : 0 < c_min) (hε0 : 0 < ε) (hlo : c_min ≤ 1 - 2 * ε) (hhi : 1 + ε ≤ c_max) (K : ℕ) :
    taoHaarAvg (fun x => (cobHarnackStack ε L R j₀ K x) ^ (-q)) = (cobHarnackPsi ε q) ^ K := by
  induction K with
  | zero =>
    unfold cobHarnackStack taoHaarAvg
    simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, pow_zero]
    have hne : ((3 ^ (j₀ + 0) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    field_simp [hne]
  | succ K ih =>
    set n := j₀ + K
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow
    have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    unfold taoHaarAvg
    change (1 / ((3 ^ (n + 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (n + 1)), (cobHarnackStack ε L R j₀ (K + 1) i) ^ (-q) =
      (cobHarnackPsi ε q) ^ (K + 1)
    rw [← Equiv.sum_comp (fiberEquiv3 (Nat.succ_pos n)), Fintype.sum_prod_type]
    have hfib : ∀ a : Fin (3 ^ n),
        ∑ d : Fin 3, (cobHarnackStack ε L R j₀ (K + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d))) ^ (-q) =
          3 * cobHarnackPsi ε q * (cobHarnackStack ε L R j₀ K a) ^ (-q) := by
      intro a
      have ha_pos : 0 < cobHarnackStack ε L R j₀ K a :=
        lt_of_lt_of_le (pow_pos hc_pos K) (cobHarnackStack_bounds hc_pos hε0 hlo hhi K a).1
      have hterm : ∀ d : Fin 3,
          (cobHarnackStack ε L R j₀ (K + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d))) ^ (-q) =
            (cobHarnackStack ε L R j₀ K a) ^ (-q) *
              (cobHarnackMult ε L R (n + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d))) ^ (-q) := by
        intro d
        have hM_pos : 0 < cobHarnackMult ε L R (n + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d)) :=
          lt_of_lt_of_le hc_pos (cobHarnackMult_bounds hε0 hlo hhi _).1
        have hlift : lift3 (cobHarnackStack ε L R j₀ K) (fiberEquiv3 (Nat.succ_pos n) (a, d)) =
            cobHarnackStack ε L R j₀ K a := by
          unfold lift3 fiberEquiv3
          congr 1; apply Fin.ext
          simp only [Equiv.coe_fn_mk, Nat.succ_sub_one]
          change (a.val + d.val * 3 ^ n) % 3 ^ n = a.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        change (lift3 (cobHarnackStack ε L R j₀ K) (fiberEquiv3 (Nat.succ_pos n) (a, d)) *
          cobHarnackMult ε L R (n + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d))) ^ (-q) = _
        rw [hlift, Real.mul_rpow ha_pos.le hM_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      have havg := cobHarnackMult_fiber_rpow_avg (ε := ε) (q := q) (L := L) (R := R)
        (Nat.succ_pos n) a
      have hsum3 : ∑ d : Fin 3, (cobHarnackMult ε L R (n + 1) (fiberEquiv3 (Nat.succ_pos n) (a, d))) ^ (-q) =
          3 * cobHarnackPsi ε q := by linarith only [havg]
      rw [hsum3]; ring
    simp_rw [hfib, ← Finset.mul_sum]
    change 1 / ((3 ^ (n + 1) : ℕ) : ℝ) *
        (3 * cobHarnackPsi ε q * ∑ a : Fin (3 ^ n), (cobHarnackStack ε L R j₀ K a) ^ (-q)) =
      cobHarnackPsi ε q ^ (K + 1)
    rw [hpowR, pow_succ]
    unfold taoHaarAvg at ih
    have hsum_eq : ∑ a : Fin (3 ^ n), (cobHarnackStack ε L R j₀ K a) ^ (-q) =
        ((3 ^ n : ℕ) : ℝ) * cobHarnackPsi ε q ^ K := by
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hne] at ih
      linarith only [ih]
    rw [hsum_eq]
    field_simp [hne]

/-! ### Affine Locking Predicate & Stack Bad-Set Measure -/

/-- `V`-step affine locking predicate for `f : Fin (3^n) → ℝ` at `t : Fin (3^n)`:
every affine map `x ↦ (2^v * x + B) % 3^n` with `v ≤ V` and `0 ≤ B < 2^v` leaves `f t` invariant. -/
def AffineLocked {n : ℕ} (f : Fin (3 ^ n) → ℝ) (V : ℕ) (t : Fin (3 ^ n)) : Prop :=
  ∀ v B : ℕ, v ≤ V → B < 2 ^ v → f (affineMap3 n v B t) = f t

/-- Composition propagation of `AffineLocked`: stepping from a `(V + W)`-locked point `t` by any
affine map `(v₀, B₀)` with `v₀ ≤ W, B₀ < 2^v₀` lands at a `V`-locked point `t'` with `f t' = f t`. -/
theorem affineLocked_step {n V W v₀ B₀ : ℕ} {f : Fin (3 ^ n) → ℝ} {t : Fin (3 ^ n)}
    (ht : AffineLocked f (V + W) t) (hv₀ : v₀ ≤ W) (hB₀ : B₀ < 2 ^ v₀) :
    AffineLocked f V (affineMap3 n v₀ B₀ t) ∧ f (affineMap3 n v₀ B₀ t) = f t := by
  have hval : f (affineMap3 n v₀ B₀ t) = f t := ht v₀ B₀ (by omega) hB₀
  refine ⟨?_, hval⟩
  intro v B hv hB
  rw [affineMap3_comp, ht (v + v₀) (2 ^ v * B₀ + B) (by omega) (affine_offset_comp_lt hB hB₀), hval]

/-- The stack bad set on `Fin (3^(j₀ + K))`: points whose mod-`3^(j₀ + s)` projection falls in
`cobBadSet` for at least one stacked scale `s < K`. -/
noncomputable def stackBadSet (L R V_max j₀ K : ℕ) : Finset (Fin (3 ^ (j₀ + K))) :=
  Finset.univ.filter fun x =>
    ∃ s : Fin K, x.val % 3 ^ (j₀ + s.val) ∈ cobBadSet L R V_max (3 ^ (j₀ + s.val))

/-- Every point `x ∉ stackBadSet L R V_max j₀ K` is `V_max`-affine-locked for `cobHarnackStack`! -/
theorem affineLocked_cobHarnackStack {ε : ℝ} {L R V_max j₀ : ℕ}
    (hL : 1 ≤ L) (hLR : L ≤ R) :
    ∀ (K : ℕ) (x : Fin (3 ^ (j₀ + K))),
      x ∉ stackBadSet L R V_max j₀ K →
      AffineLocked (cobHarnackStack ε L R j₀ K) V_max x := by
  intro K
  induction K with
  | zero =>
    intro x _ v B _ _
    rfl
  | succ K ih =>
    intro x hx v B hv hB
    have hnot : ∀ s : Fin (K + 1),
        x.val % 3 ^ (j₀ + s.val) ∉ cobBadSet L R V_max (3 ^ (j₀ + s.val)) := by
      intro s hs
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, s, hs⟩)
    set x_lo : Fin (3 ^ (j₀ + K)) :=
      ⟨x.val % 3 ^ (j₀ + K), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hx_lo_good : x_lo ∉ stackBadSet L R V_max j₀ K := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨s, hs⟩
      have hdvd : 3 ^ (j₀ + s.val) ∣ 3 ^ (j₀ + K) := Nat.pow_dvd_pow 3 (by omega)
      have hmod : x_lo.val % 3 ^ (j₀ + s.val) = x.val % 3 ^ (j₀ + s.val) :=
        Nat.mod_mod_of_dvd x.val hdvd
      rw [hmod] at hs
      exact hnot ⟨s.val, by omega⟩ hs
    have hgood_top : x.val % 3 ^ (j₀ + K) ∈ cobGoodSet L R V_max (3 ^ (j₀ + K)) := by
      have hnotK := hnot ⟨K, Nat.lt_succ_self K⟩
      have hlt : x.val % 3 ^ (j₀ + K) < 3 ^ (j₀ + K) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      unfold cobBadSet at hnotK
      unfold cobGoodSet
      simp only [Finset.mem_filter, Finset.mem_range, hlt, true_and, not_not] at hnotK ⊢
      exact hnotK
    have htop : cobHarnackMult ε L R (j₀ + K + 1) (affineMap3 (j₀ + K + 1) v B x) =
        cobHarnackMult ε L R (j₀ + K + 1) x := by
      unfold cobHarnackMult
      congr 2
      exact cobVec_affine_lock (Nat.succ_pos (j₀ + K)) hL hLR hv hB x hgood_top
    have hlo_arg :
        (⟨(affineMap3 (j₀ + K + 1) v B x).val % 3 ^ (j₀ + K),
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (j₀ + K))) =
          affineMap3 (j₀ + K) v B x_lo := by
      apply Fin.ext
      unfold affineMap3
      dsimp only [x_lo]
      have hdvd : 3 ^ (j₀ + K) ∣ 3 ^ (j₀ + K + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ _)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod,
        Nat.add_mod (2 ^ v * (x.val % 3 ^ (j₀ + K))), Nat.mul_mod (2 ^ v), Nat.mod_mod]
    have hlo_eq : lift3 (cobHarnackStack ε L R j₀ K) (affineMap3 (j₀ + K + 1) v B x) =
        lift3 (cobHarnackStack ε L R j₀ K) x := by
      unfold lift3
      rw [hlo_arg]
      exact ih x_lo hx_lo_good v B hv hB
    change lift3 (cobHarnackStack ε L R j₀ K) (affineMap3 (j₀ + K + 1) v B x) *
        cobHarnackMult ε L R (j₀ + K + 1) (affineMap3 (j₀ + K + 1) v B x) =
      lift3 (cobHarnackStack ε L R j₀ K) x * cobHarnackMult ε L R (j₀ + K + 1) x
    rw [hlo_eq, htop]

/-- Exact union bound on the stack bad-set fraction:
`#stackBadSet / 3^(j₀ + K) ≤ ∑_{s < K} #cobBadSet(3^(j₀ + s)) / 3^(j₀ + s)`. -/
theorem stackBadSet_card_div_le (L R V_max j₀ K : ℕ) :
    ((stackBadSet L R V_max j₀ K).card : ℝ) / ((3 ^ (j₀ + K) : ℕ) : ℝ) ≤
      ∑ s : Fin K,
        ((cobBadSet L R V_max (3 ^ (j₀ + s.val))).card : ℝ) / ((3 ^ (j₀ + s.val) : ℕ) : ℝ) := by
  have hcov : stackBadSet L R V_max j₀ K ⊆
      Finset.univ.biUnion (fun s : Fin K =>
        Finset.univ.filter fun x : Fin (3 ^ (j₀ + K)) =>
          x.val % 3 ^ (j₀ + s.val) ∈ cobBadSet L R V_max (3 ^ (j₀ + s.val))) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs⟩⟩
  have hcard_le : (stackBadSet L R V_max j₀ K).card ≤
      ∑ s : Fin K,
        (Finset.univ.filter fun x : Fin (3 ^ (j₀ + K)) =>
          x.val % 3 ^ (j₀ + s.val) ∈ cobBadSet L R V_max (3 ^ (j₀ + s.val))).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hslice : ∀ s : Fin K,
      (Finset.univ.filter fun x : Fin (3 ^ (j₀ + K)) =>
        x.val % 3 ^ (j₀ + s.val) ∈ cobBadSet L R V_max (3 ^ (j₀ + s.val))).card =
      (cobBadSet L R V_max (3 ^ (j₀ + s.val))).card * 3 ^ (K - s.val) := by
    intro s
    set P : ℕ := 3 ^ (j₀ + s.val)
    set Q : ℕ := 3 ^ (K - s.val)
    have hP_pos : 0 < P := Nat.pow_pos (by decide)
    have hPQ : P * Q = 3 ^ (j₀ + K) := by
      dsimp only [P, Q]; rw [← pow_add]; congr 1; omega
    have hbij :
        (Finset.univ.filter fun x : Fin (3 ^ (j₀ + K)) => x.val % P ∈ cobBadSet L R V_max P).card =
        (cobBadSet L R V_max P ×ˢ Finset.range Q).card := by
      refine Finset.card_bij (fun x _ => (x.val % P, x.val / P)) ?_ ?_ ?_
      · intro x hx
        have hmem := (Finset.mem_filter.mp hx).2
        refine Finset.mem_product.mpr ⟨hmem, Finset.mem_range.mpr ?_⟩
        apply Nat.div_lt_of_lt_mul
        have hlt : x.val < 3 ^ (j₀ + K) := x.isLt
        omega
      · intro x₁ _ x₂ _ h
        have h1 : x₁.val % P = x₂.val % P := congrArg Prod.fst h
        have h2 : x₁.val / P = x₂.val / P := congrArg Prod.snd h
        have hd1 := Nat.mod_add_div x₁.val P
        have hd2 := Nat.mod_add_div x₂.val P
        exact Fin.ext (by rw [← hd1, ← hd2, h1, h2])
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1_lt : p.1 < P := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
        have h2_lt : p.2 < Q := Finset.mem_range.mp hp2
        have hbound : p.1 + p.2 * P < 3 ^ (j₀ + K) := by
          have hmul : (p.2 + 1) * P ≤ Q * P := Nat.mul_le_mul_right P h2_lt
          rw [mul_comm Q P, hPQ] at hmul
          nlinarith
        refine ⟨⟨p.1 + p.2 * P, hbound⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1_lt]
          exact hp1
        · apply Prod.ext <;> dsimp only
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1_lt]
          · rw [Nat.add_mul_div_right _ _ hP_pos, Nat.div_eq_of_lt h1_lt, zero_add]
    rw [hbij, Finset.card_product, Finset.card_range]
  have htot_pos : (0 : ℝ) < ((3 ^ (j₀ + K) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [div_le_iff₀ htot_pos, Finset.sum_mul]
  have hcast : ((stackBadSet L R V_max j₀ K).card : ℝ) ≤
      ∑ s : Fin K,
        ((cobBadSet L R V_max (3 ^ (j₀ + s.val))).card : ℝ) * ((3 ^ (K - s.val) : ℕ) : ℝ) := by
    have hnat : (stackBadSet L R V_max j₀ K).card ≤
        ∑ s : Fin K, (cobBadSet L R V_max (3 ^ (j₀ + s.val))).card * 3 ^ (K - s.val) := by
      simpa only [hslice] using hcard_le
    exact_mod_cast hnat
  refine le_trans hcast (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  have hpow : 3 ^ (j₀ + s.val) * 3 ^ (K - s.val) = 3 ^ (j₀ + K) := by
    rw [← pow_add]; congr 1; omega
  have hpowR : ((3 ^ (j₀ + s.val) : ℕ) : ℝ) * ((3 ^ (K - s.val) : ℕ) : ℝ) =
      ((3 ^ (j₀ + K) : ℕ) : ℝ) := by exact_mod_cast hpow
  have hne : ((3 ^ (j₀ + s.val) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  rw [← hpowR]
  field_simp [hne]

/-! ### Exact Iterated Critical Tao Operator `K_2^m` & 1-Step Inductive Lock Bound -/

/-- One critical Tao transfer step `K_2 : (Fin (3^n) → ℝ) → (Fin (3^(n + 1)) → ℝ)`. -/
noncomputable def taoK2Step {n : ℕ} (f : Fin (3 ^ n) → ℝ) : Fin (3 ^ (n + 1)) → ℝ :=
  taoNormStepLam (by omega : 2 ≤ n + 2) 2 f

/-- `m`-step iterated critical Tao transfer operator
`K_2^m : (Fin (3^n) → ℝ) → (Fin (3^(n + m)) → ℝ)`. -/
noncomputable def taoK2Iter : (m : ℕ) → {n : ℕ} → (Fin (3 ^ n) → ℝ) → Fin (3 ^ (n + m)) → ℝ
  | 0, _, f => f
  | m + 1, _, f => taoK2Step (taoK2Iter m f)

/-- Exact 1-step recursion `K_2 (taoDensity (m + 1)) = taoDensity (m + 2)`. -/
theorem taoK2Step_taoDensity (m : ℕ) :
    taoK2Step (taoDensity (m + 1)) = taoDensity (m + 2) := by
  unfold taoK2Step
  have hprev := taoNormDensityLam_two_eq_taoDensity (k := m + 1) (by omega)
  have hnext := taoNormDensityLam_two_eq_taoDensity (k := m + 2) (by omega)
  rw [← hprev, ← hnext]
  exact taoNormStepLam_taoNormDensityLam (by norm_num : (1 : ℝ) < 2) (by omega : 2 ≤ m + 2)

/-- `taoDensity 1 c = 1` identically. -/
theorem taoDensity_one_eq_one (c : Fin (3 ^ 0)) : taoDensity 1 c = 1 := by
  have h1 := taoNormDensityLam_two_eq_taoDensity (k := 1) (by decide)
  rw [← h1]
  unfold taoNormDensityLam taoDensityLam
  simp

/-- Exact constant resolvent identity: `taoResolventLam 2 k (const c) = const ((4 / 3) * c)`. -/
private theorem taoResolventLam_two_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    taoResolventLam 2 k (fun _ : Fin (3 ^ (k - 1)) => c) = fun _ => (4 / 3 : ℝ) * c := by
  symm
  apply taoResolventLam_eq_of_spec (by norm_num : (1 : ℝ) < 2) hk
  intro _
  have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h2m2]; ring

/-- Nonnegativity and pointwise `2 * M` sup bound for `taoK2Step`. -/
theorem taoK2Step_nonneg {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x) (y : Fin (3 ^ (n + 1))) :
    0 ≤ taoK2Step f y := by
  unfold taoK2Step
  have h0 : taoNormStepLam (by omega : 2 ≤ n + 2) 2 (fun _ : Fin (3 ^ n) => (0 : ℝ)) y = 0 := by
    have h := taoNormStepLam_const_mul (by omega : 2 ≤ n + 2) 2 (0 : ℝ)
      (fun _ : Fin (3 ^ (n + 2 - 2)) => (0 : ℝ)) y
    have hfun : (fun _ : Fin (3 ^ (n + 2 - 2)) => (0 : ℝ) * 0) =
        (fun _ : Fin (3 ^ (n + 2 - 2)) => (0 : ℝ)) := by
      funext _; ring
    rw [hfun, zero_mul] at h
    exact h
  rw [← h0]
  exact taoNormStepLam_mono (by omega : 2 ≤ n + 2) (by norm_num : (1 : ℝ) < 2) hf y

theorem taoK2Step_le_two_mul {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, f x ≤ M) (y : Fin (3 ^ (n + 1))) :
    taoK2Step f y ≤ 2 * M := by
  unfold taoK2Step taoNormStepLam
  have hbr : ∀ i : Fin (3 ^ (n + 1)),
      taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f i ≤ (3 / 2 : ℝ) * M := by
    intro i
    unfold taoNormBranchLam
    have h1 : f ⟨r1 (n + 2) i.val, r1_lt (n + 2) i.val⟩ ≤ M := hf _
    have h3 : f ⟨r3 (n + 2) i.val, r3_lt (n + 2) i.val⟩ ≤ M := hf _
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp only [h] <;> norm_num <;> linarith only [h1, h3, hM]
  have hres := taoResolventLam_mono (k := n + 2) (by norm_num : (1 : ℝ) < 2) hbr y
  have hconst := congrFun (taoResolventLam_two_const (k := n + 2) (by omega) ((3 / 2 : ℝ) * M)) y
  linarith only [hres, hconst]

theorem taoK2Iter_bounds {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (m : ℕ) (y : Fin (3 ^ (n + m))) :
    0 ≤ taoK2Iter m f y ∧ taoK2Iter m f y ≤ 2 ^ m * M := by
  induction m with
  | zero => simpa [taoK2Iter] using hf y
  | succ m ih =>
    have h0 : 0 ≤ taoK2Iter (m + 1) f y := taoK2Step_nonneg (fun x => (ih x).1) y
    have h1 : taoK2Iter (m + 1) f y ≤ 2 * (2 ^ m * M) :=
      taoK2Step_le_two_mul (mul_nonneg (pow_nonneg (by norm_num) m) hM) (fun x => (ih x).2) y
    rw [pow_succ']
    exact ⟨h0, by linarith only [h1]⟩

/-- Exact `J`-step iterated resolvent identity for `taoK2Step`:
`K_2 F i = ∑_{r < J} (1/4)^r * B̃_2 F (next4^[r] i) + (1/4)^J * K_2 F (next4^[J] i)`. -/
theorem taoK2Step_iter_resolvent {n : ℕ} (F : Fin (3 ^ n) → ℝ) (J : ℕ) (i : Fin (3 ^ (n + 1))) :
    taoK2Step F i =
      (∑ r ∈ Finset.range J,
        (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ n + 2) 2 F (((taoNext4 (n + 2))^[r]) i)) +
      (1 / 4 : ℝ) ^ J * taoK2Step F (((taoNext4 (n + 2))^[J]) i) := by
  have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hstep : ∀ x : Fin (3 ^ (n + 1)),
      taoK2Step F x = taoNormBranchLam (by omega : 2 ≤ n + 2) 2 F x +
        (1 / 4 : ℝ) * taoK2Step F (taoNext4 (n + 2) x) := by
    intro x
    have hspec := taoResolventLam_spec (by norm_num : (1 : ℝ) < 2) (by omega : 1 ≤ n + 2)
      (taoNormBranchLam (by omega : 2 ≤ n + 2) 2 F) x
    rw [h2m2] at hspec
    unfold taoK2Step taoNormStepLam
    linarith only [hspec]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hnext := hstep (((taoNext4 (n + 2))^[J]) i)
    rw [← Function.iterate_succ_apply' (taoNext4 (n + 2)) J i] at hnext
    rw [ih, hnext, pow_succ]
    ring

/-- Strict positivity preservation of `taoK2Step`: if `∀ x, 0 < f x`, then `∀ y, 0 < taoK2Step f y`
(immediate from the `J = 2` resolvent identity since `y % 3 = 1 ⇒ (next4 y) % 3 = 0`). -/
theorem taoK2Step_pos {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) (y : Fin (3 ^ (n + 1))) :
    0 < taoK2Step f y := by
  have hexp := taoK2Step_iter_resolvent f 2 y
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hexp
  have hbr_nn : ∀ i : Fin (3 ^ (n + 1)),
      0 ≤ taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f i := by
    intro i
    unfold taoNormBranchLam
    have h1 := (hf ⟨r1 (n + 2) i.val, r1_lt (n + 2) i.val⟩).le
    have h3 := (hf ⟨r3 (n + 2) i.val, r3_lt (n + 2) i.val⟩).le
    split_ifs <;> linarith only [h1, h3]
  have htail_nn : 0 ≤ (1 / 4 : ℝ) ^ 2 * taoK2Step f (((taoNext4 (n + 2))^[2]) y) :=
    mul_nonneg (by positivity) (taoK2Step_nonneg (fun x => (hf x).le) _)
  have hb0_nn := hbr_nn y
  have hb1_nn := hbr_nn (taoNext4 (n + 2) y)
  have hcases : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  rcases hcases with hy | hy | hy
  · have hb0_pos : 0 < taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f y := by
      unfold taoNormBranchLam
      simp only [hy, show ¬ ((0 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
      have hpos := hf ⟨r1 (n + 2) y.val, r1_lt (n + 2) y.val⟩
      linarith only [hpos]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, one_mul, pow_one] at hexp
    linarith only [hexp, hb0_pos, hb1_nn, htail_nn]
  · have hnext_mod : (taoNext4 (n + 2) y).val % 3 = 0 := by
      change ((4 * y.val + 2) % 3 ^ (n + 1)) % 3 = 0
      have hdvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [Nat.mod_mod_of_dvd _ hdvd]
      omega
    have hb1_pos : 0 < taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f (taoNext4 (n + 2) y) := by
      unfold taoNormBranchLam
      simp only [hnext_mod, show ¬ ((0 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
      have hpos := hf ⟨r1 (n + 2) (taoNext4 (n + 2) y).val, r1_lt (n + 2) _⟩
      linarith only [hpos]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, one_mul, pow_one] at hexp
    linarith only [hexp, hb0_nn, hb1_pos, htail_nn]
  · have hb0_pos : 0 < taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f y := by
      unfold taoNormBranchLam
      simp only [hy, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
      have hpos := hf ⟨r3 (n + 2) y.val, r3_lt (n + 2) y.val⟩
      linarith only [hpos]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, one_mul, pow_one] at hexp
    linarith only [hexp, hb0_pos, hb1_nn, htail_nn]

theorem taoK2Iter_pos {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) (m : ℕ)
    (y : Fin (3 ^ (n + m))) : 0 < taoK2Iter m f y := by
  induction m with
  | zero => exact hf y
  | succ m ih => exact taoK2Step_pos ih y

/-- Exact closed-form additive offset `u_r` of `(taoNext4 k)^[r]`: `u_0 = 0`, `u_{r+1} = 4 u_r + 2`. -/
private def next4Off : ℕ → ℕ
  | 0 => 0
  | r + 1 => 4 * next4Off r + 2

private theorem next4Off_lt (r : ℕ) : next4Off r < 4 ^ r := by
  induction r with
  | zero => simp [next4Off]
  | succ r ih =>
    unfold next4Off
    rw [pow_succ']
    omega

private theorem taoNext4_iter_val (k r : ℕ) (i : Fin (3 ^ (k - 1))) :
    (((taoNext4 k)^[r]) i).val = (4 ^ r * i.val + next4Off r) % 3 ^ (k - 1) := by
  induction r with
  | zero =>
    simp [next4Off, Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (4 * (((taoNext4 k)^[r]) i).val + 2) % 3 ^ (k - 1) =
      (4 ^ (r + 1) * i.val + (4 * next4Off r + 2)) % 3 ^ (k - 1)
    rw [ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    rw [pow_succ']
    ring

/-- Decomposition helper for `3^m * t + c < 3^(n + m)`. -/
theorem low_high_idx_lt {n m : ℕ} (t : Fin (3 ^ n)) (c : Fin (3 ^ m)) :
    3 ^ m * t.val + c.val < 3 ^ (n + m) := by
  have hpow : 3 ^ (n + m) = 3 ^ m * 3 ^ n := by rw [pow_add, mul_comm]
  have ht : t.val + 1 ≤ 3 ^ n := t.isLt
  have hmul : 3 ^ m * (t.val + 1) ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_left _ ht
  have hc := c.isLt
  rw [Nat.mul_succ] at hmul
  omega

/-- Exact 1-step orbit factorization of `taoNormBranchLam _ 2 F` along `i = 3^(m+1) * t + c`:
for every `r < J` (`2 * r + 2 ≤ 2 * J`), `i_r = next4^[r] (3^(m+1) * t + c)` satisfies:
`B̃_2 F i_r ≤ B̃_2 h (next4^[r] c) * f t + (3/2) * δ` whenever `t` is `(V + 2 * J)`-locked and
`F (3^m * t' + c') ≤ h c' * f t' + δ` on all `V`-locked `t'`. -/
private theorem taoNormBranchLam_locked_step {n m J V r : ℕ}
    {f : Fin (3 ^ n) → ℝ} {F : Fin (3 ^ (n + m)) → ℝ} {h : Fin (3 ^ m) → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hrJ : r < J)
    (hIH : ∀ (t' : Fin (3 ^ n)), AffineLocked f V t' → ∀ c' : Fin (3 ^ m),
      F ⟨3 ^ m * t'.val + c'.val, low_high_idx_lt t' c'⟩ ≤ h c' * f t' + δ)
    (t : Fin (3 ^ n)) (ht : AffineLocked f (V + 2 * J) t) (c : Fin (3 ^ (m + 1))) :
    taoNormBranchLam (by omega : 2 ≤ n + m + 2) 2 F
        (((taoNext4 (n + m + 2))^[r]) ⟨3 ^ (m + 1) * t.val + c.val, low_high_idx_lt t c⟩) ≤
      taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h (((taoNext4 (m + 2))^[r]) c) * f t +
        (3 / 2 : ℝ) * δ := by
  set i₀ : Fin (3 ^ (n + m + 1)) := ⟨3 ^ (m + 1) * t.val + c.val, low_high_idx_lt t c⟩
  set i_r := ((taoNext4 (n + m + 2))^[r]) i₀
  set c_r := ((taoNext4 (m + 2))^[r]) c
  have hP_pos : 0 < 3 ^ (m + 1) := Nat.pow_pos (by decide)
  have hPm_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hPn_pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hpow_nm1 : 3 ^ (n + m + 1) = 3 ^ (m + 1) * 3 ^ n := by
    rw [← pow_add]; congr 1; omega
  have hpow_nm : 3 ^ (n + m) = 3 ^ m * 3 ^ n := by
    rw [← pow_add]; congr 1; omega
  -- Exact decomposition of `i_r.val` in terms of `c_r.val` and `q_r < 4^r = 2^(2*r)`:
  set q_r : ℕ := (4 ^ r * c.val + next4Off r) / 3 ^ (m + 1)
  have hcr_val : c_r.val = (4 ^ r * c.val + next4Off r) % 3 ^ (m + 1) :=
    taoNext4_iter_val (m + 2) r c
  have hdiv_cr : 3 ^ (m + 1) * q_r + c_r.val = 4 ^ r * c.val + next4Off r := by
    rw [hcr_val]; exact Nat.div_add_mod _ _
  have hqr_lt : q_r < 2 ^ (2 * r) := by
    have h4eq : 4 ^ r = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [← h4eq]
    apply Nat.div_lt_of_lt_mul
    have hc_le : c.val + 1 ≤ 3 ^ (m + 1) := c.isLt
    have hu_lt : next4Off r < 4 ^ r := next4Off_lt r
    have hmul : 4 ^ r * (c.val + 1) ≤ 4 ^ r * 3 ^ (m + 1) := Nat.mul_le_mul_left _ hc_le
    rw [Nat.mul_succ] at hmul
    rw [mul_comm (3 ^ (m + 1)) (4 ^ r)]
    omega
  have hir_val : i_r.val = 3 ^ (m + 1) * ((4 ^ r * t.val + q_r) % 3 ^ n) + c_r.val := by
    have hraw : i_r.val = (4 ^ r * (3 ^ (m + 1) * t.val + c.val) + next4Off r) % 3 ^ (n + m + 1) :=
      taoNext4_iter_val (n + m + 2) r i₀
    rw [hraw]
    have hlin : 4 ^ r * (3 ^ (m + 1) * t.val + c.val) + next4Off r =
        3 ^ (m + 1) * (4 ^ r * t.val + q_r) + c_r.val := by linarith only [hdiv_cr]
    rw [hlin, hpow_nm1]
    have hmod_split :
        (3 ^ (m + 1) * (4 ^ r * t.val + q_r) + c_r.val) % (3 ^ (m + 1) * 3 ^ n) =
          3 ^ (m + 1) * ((4 ^ r * t.val + q_r) % 3 ^ n) + c_r.val := by
      set A := 4 ^ r * t.val + q_r
      have hA := Nat.div_add_mod A (3 ^ n)
      have hre : 3 ^ (m + 1) * A + c_r.val =
          (3 ^ (m + 1) * (A % 3 ^ n) + c_r.val) + (A / 3 ^ n) * (3 ^ (m + 1) * 3 ^ n) := by
        calc 3 ^ (m + 1) * A + c_r.val
            = 3 ^ (m + 1) * (3 ^ n * (A / 3 ^ n) + A % 3 ^ n) + c_r.val := by rw [hA]
          _ = (3 ^ (m + 1) * (A % 3 ^ n) + c_r.val) + (A / 3 ^ n) * (3 ^ (m + 1) * 3 ^ n) := by ring
      rw [hre, Nat.add_mul_mod_self_right]
      apply Nat.mod_eq_of_lt
      have h1 : A % 3 ^ n + 1 ≤ 3 ^ n := Nat.mod_lt _ hPn_pos
      have h2 := c_r.isLt
      have h3 : 3 ^ (m + 1) * (A % 3 ^ n + 1) ≤ 3 ^ (m + 1) * 3 ^ n := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_succ] at h3
      omega
    exact hmod_split
  -- Deduce `i_r.val % 3 = c_r.val % 3` and `i_r.val / 3 = 3^m * ((4^r * t + q_r) % 3^n) + c_r.val / 3`:
  have hmod3 : i_r.val % 3 = c_r.val % 3 := by
    rw [hir_val, pow_succ', mul_assoc, Nat.mul_add_mod]
  have hdiv3 : i_r.val / 3 = 3 ^ m * ((4 ^ r * t.val + q_r) % 3 ^ n) + c_r.val / 3 := by
    rw [hir_val, pow_succ', mul_assoc, Nat.mul_add_div (by decide : 0 < 3)]
  have hcr_div_lt : c_r.val / 3 < 3 ^ m := by
    apply Nat.div_lt_of_lt_mul
    have hlt : c_r.val < 3 ^ (m + 1) := c_r.isLt
    rw [pow_succ'] at hlt
    exact hlt
  -- Compute exact `r1` and `r3` factorizations:
  have hr1_eq : (⟨r1 (n + m + 2) i_r.val, r1_lt (n + m + 2) i_r.val⟩ : Fin (3 ^ (n + m))) =
      ⟨3 ^ m * (affineMap3 n (2 * r + 2) (4 * q_r + (4 * (c_r.val / 3)) / 3 ^ m) t).val +
        (⟨r1 (m + 2) c_r.val, r1_lt (m + 2) c_r.val⟩ : Fin (3 ^ m)).val,
        low_high_idx_lt _ _⟩ := by
    apply Fin.ext
    unfold r1 affineMap3
    dsimp only
    rw [hdiv3, show n + m + 2 - 2 = n + m by omega, show m + 2 - 2 = m by omega]
    set e₁ : ℕ := (4 * (c_r.val / 3)) / 3 ^ m
    set rem₁ : ℕ := (4 * (c_r.val / 3)) % 3 ^ m
    have hdiv_e1 : 3 ^ m * e₁ + rem₁ = 4 * (c_r.val / 3) := Nat.div_add_mod _ _
    have hrem1_lt : rem₁ < 3 ^ m := Nat.mod_lt _ hPm_pos
    have h4pow : 2 ^ (2 * r + 2) = 4 * 4 ^ r := by
      rw [pow_add, show 2 ^ (2 * r) = 4 ^ r by rw [pow_mul]; rfl]; ring
    rw [h4pow]
    have hlin : 4 * (3 ^ m * ((4 ^ r * t.val + q_r) % 3 ^ n) + c_r.val / 3) =
        3 ^ m * (4 * ((4 ^ r * t.val + q_r) % 3 ^ n) + e₁) + rem₁ := by linarith only [hdiv_e1]
    rw [hlin, hpow_nm]
    set A := 4 * ((4 ^ r * t.val + q_r) % 3 ^ n) + e₁
    have hA_mod : A % 3 ^ n = (4 * 4 ^ r * t.val + (4 * q_r + e₁)) % 3 ^ n := by
      dsimp only [A]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1; ring
    have hA_div := Nat.div_add_mod A (3 ^ n)
    have hre : 3 ^ m * A + rem₁ =
        (3 ^ m * (A % 3 ^ n) + rem₁) + (A / 3 ^ n) * (3 ^ m * 3 ^ n) := by
      calc 3 ^ m * A + rem₁ = 3 ^ m * (3 ^ n * (A / 3 ^ n) + A % 3 ^ n) + rem₁ := by rw [hA_div]
        _ = (3 ^ m * (A % 3 ^ n) + rem₁) + (A / 3 ^ n) * (3 ^ m * 3 ^ n) := by ring
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt, hA_mod]
    have h1 : A % 3 ^ n + 1 ≤ 3 ^ n := Nat.mod_lt _ hPn_pos
    have h3 : 3 ^ m * (A % 3 ^ n + 1) ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_succ] at h3; omega
  have hr3_eq : (⟨r3 (n + m + 2) i_r.val, r3_lt (n + m + 2) i_r.val⟩ : Fin (3 ^ (n + m))) =
      ⟨3 ^ m * (affineMap3 n (2 * r + 1) (2 * q_r + (2 * (c_r.val / 3) + 1) / 3 ^ m) t).val +
        (⟨r3 (m + 2) c_r.val, r3_lt (m + 2) c_r.val⟩ : Fin (3 ^ m)).val,
        low_high_idx_lt _ _⟩ := by
    apply Fin.ext
    unfold r3 affineMap3
    dsimp only
    rw [hdiv3, show n + m + 2 - 2 = n + m by omega, show m + 2 - 2 = m by omega]
    set e₃ : ℕ := (2 * (c_r.val / 3) + 1) / 3 ^ m
    set rem₃ : ℕ := (2 * (c_r.val / 3) + 1) % 3 ^ m
    have hdiv_e3 : 3 ^ m * e₃ + rem₃ = 2 * (c_r.val / 3) + 1 := Nat.div_add_mod _ _
    have hrem3_lt : rem₃ < 3 ^ m := Nat.mod_lt _ hPm_pos
    have h2pow : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
      rw [pow_add, show 2 ^ (2 * r) = 4 ^ r by rw [pow_mul]; rfl]; ring
    rw [h2pow]
    have hlin : 2 * (3 ^ m * ((4 ^ r * t.val + q_r) % 3 ^ n) + c_r.val / 3) + 1 =
        3 ^ m * (2 * ((4 ^ r * t.val + q_r) % 3 ^ n) + e₃) + rem₃ := by linarith only [hdiv_e3]
    rw [hlin, hpow_nm]
    set A := 2 * ((4 ^ r * t.val + q_r) % 3 ^ n) + e₃
    have hA_mod : A % 3 ^ n = (2 * 4 ^ r * t.val + (2 * q_r + e₃)) % 3 ^ n := by
      dsimp only [A]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1; ring
    have hA_div := Nat.div_add_mod A (3 ^ n)
    have hre : 3 ^ m * A + rem₃ =
        (3 ^ m * (A % 3 ^ n) + rem₃) + (A / 3 ^ n) * (3 ^ m * 3 ^ n) := by
      calc 3 ^ m * A + rem₃ = 3 ^ m * (3 ^ n * (A / 3 ^ n) + A % 3 ^ n) + rem₃ := by rw [hA_div]
        _ = (3 ^ m * (A % 3 ^ n) + rem₃) + (A / 3 ^ n) * (3 ^ m * 3 ^ n) := by ring
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt, hA_mod]
    have h1 : A % 3 ^ n + 1 ≤ 3 ^ n := Nat.mod_lt _ hPn_pos
    have h3 : 3 ^ m * (A % 3 ^ n + 1) ≤ 3 ^ m * 3 ^ n := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_succ] at h3; omega
  -- Check carry bounds `B₁ < 2^(2*r + 2)` and `B₃ < 2^(2*r + 1)`:
  have hB1_lt : 4 * q_r + (4 * (c_r.val / 3)) / 3 ^ m < 2 ^ (2 * r + 2) := by
    have he1_lt : (4 * (c_r.val / 3)) / 3 ^ m < 4 := by
      apply Nat.div_lt_of_lt_mul; omega
    have h2pow : 2 ^ (2 * r + 2) = 4 * 2 ^ (2 * r) := by rw [pow_add]; ring
    omega
  have hB3_lt : 2 * q_r + (2 * (c_r.val / 3) + 1) / 3 ^ m < 2 ^ (2 * r + 1) := by
    have he3_lt : (2 * (c_r.val / 3) + 1) / 3 ^ m < 2 := by
      apply Nat.div_lt_of_lt_mul; omega
    have h2pow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [pow_add]; ring
    omega
  -- Apply `affineLocked_step` + `hIH` to the two active branches:
  have hstep1 := affineLocked_step ht (v₀ := 2 * r + 2)
    (B₀ := 4 * q_r + (4 * (c_r.val / 3)) / 3 ^ m) (by omega) hB1_lt
  have hstep3 := affineLocked_step ht (v₀ := 2 * r + 1)
    (B₀ := 2 * q_r + (2 * (c_r.val / 3) + 1) / 3 ^ m) (by omega) hB3_lt
  have hF1 : F ⟨r1 (n + m + 2) i_r.val, r1_lt (n + m + 2) i_r.val⟩ ≤
      h ⟨r1 (m + 2) c_r.val, r1_lt (m + 2) c_r.val⟩ * f t + δ := by
    rw [hr1_eq]
    have hle := hIH _ hstep1.1 ⟨r1 (m + 2) c_r.val, r1_lt (m + 2) c_r.val⟩
    rwa [hstep1.2] at hle
  have hF3 : F ⟨r3 (n + m + 2) i_r.val, r3_lt (n + m + 2) i_r.val⟩ ≤
      h ⟨r3 (m + 2) c_r.val, r3_lt (m + 2) c_r.val⟩ * f t + δ := by
    rw [hr3_eq]
    have hle := hIH _ hstep3.1 ⟨r3 (m + 2) c_r.val, r3_lt (m + 2) c_r.val⟩
    rwa [hstep3.2] at hle
  -- Combine across the 3 mod-3 cases of `c_r.val % 3`:
  change taoNormBranchLam (by omega : 2 ≤ n + m + 2) 2 F i_r ≤
    taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h c_r * f t + (3 / 2 : ℝ) * δ
  unfold taoNormBranchLam
  rw [hmod3]
  have hcases : c_r.val % 3 = 0 ∨ c_r.val % 3 = 1 ∨ c_r.val % 3 = 2 := by omega
  rcases hcases with hc | hc | hc <;> simp only [hc] <;> norm_num <;>
    linarith only [hF1, hF3, hδ]

/-- **Exact `m`-Step Inductive `K_2^m` Affine-Lock Theorem (`taoK2Iter_locked_le`)**:
for EVERY `m, J, n : ℕ`, EVERY `f : Fin (3^n) → ℝ` with `0 ≤ f ≤ M_f`, EVERY `(2 * m * J)`-locked
`t : Fin (3^n)`, and EVERY `c : Fin (3^m)`:
`(K_2^m f)(3^m * t + c) ≤ taoDensity (m + 1) c * f t + m * 2^m * (1/4)^J * M_f`! -/
theorem taoK2Iter_locked_le {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M_f : ℝ} (hM : 0 ≤ M_f)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M_f) (J : ℕ) :
    ∀ (m : ℕ) (t : Fin (3 ^ n)), AffineLocked f (2 * m * J) t →
      ∀ c : Fin (3 ^ m),
        taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩ ≤
          taoDensity (m + 1) c * f t + (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * M_f := by
  intro m
  induction m with
  | zero =>
    intro t _ c
    have hidx : (⟨3 ^ 0 * t.val + c.val, low_high_idx_lt t c⟩ : Fin (3 ^ (n + 0))) = t :=
      Fin.ext (by have := c.isLt; simp at this ⊢)
    have hd1 : taoDensity 1 c = 1 := taoDensity_one_eq_one c
    change taoK2Iter 0 f _ ≤ _
    rw [hidx, hd1]
    simp [taoK2Iter]
  | succ m ih =>
    intro t ht c
    have ht' : AffineLocked f (2 * m * J + 2 * J) t := by
      have heq : 2 * (m + 1) * J = 2 * m * J + 2 * J := by ring
      rwa [heq] at ht
    set F : Fin (3 ^ (n + m)) → ℝ := taoK2Iter m f
    set h : Fin (3 ^ m) → ℝ := taoDensity (m + 1)
    set δ : ℝ := (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * M_f
    have hδ : 0 ≤ δ := by positivity
    have hF_bounds : ∀ x, 0 ≤ F x ∧ F x ≤ 2 ^ m * M_f := taoK2Iter_bounds hM hf m
    have hK2h : taoK2Step h = taoDensity (m + 2) := taoK2Step_taoDensity m
    set i₀ : Fin (3 ^ (n + m + 1)) := ⟨3 ^ (m + 1) * t.val + c.val, low_high_idx_lt t c⟩
    have hexpF := taoK2Step_iter_resolvent F J i₀
    have hexph := taoK2Step_iter_resolvent h J c
    -- Bound each head term `r < J`:
    have hhead : ∀ r ∈ Finset.range J,
        (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ n + m + 2) 2 F (((taoNext4 (n + m + 2))^[r]) i₀) ≤
          (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h (((taoNext4 (m + 2))^[r]) c) * f t +
          (1 / 4 : ℝ) ^ r * ((3 / 2 : ℝ) * δ) := by
      intro r hr
      have hstep := taoNormBranchLam_locked_step hδ (Finset.mem_range.mp hr) ih t ht' c
      have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ r := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep hpow_nn
      linarith only [hmul]
    have hsum_head :
        ∑ r ∈ Finset.range J,
          (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ n + m + 2) 2 F (((taoNext4 (n + m + 2))^[r]) i₀) ≤
        (∑ r ∈ Finset.range J,
          (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h (((taoNext4 (m + 2))^[r]) c)) * f t +
        (∑ r ∈ Finset.range J, (1 / 4 : ℝ) ^ r) * ((3 / 2 : ℝ) * δ) := by
      have hle := Finset.sum_le_sum hhead
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hle
      exact hle
    -- Geometric series bound `∑_{r < J} (1/4)^r ≤ 4/3`:
    have hgeom : ∑ r ∈ Finset.range J, (1 / 4 : ℝ) ^ r ≤ 4 / 3 := by
      have hclosed : ∀ K : ℕ, ∑ r ∈ Finset.range K, (1 / 4 : ℝ) ^ r = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by
        intro K
        induction K with
        | zero => simp
        | succ K ihK => rw [Finset.sum_range_succ, ihK, pow_succ]; ring
      rw [hclosed J]
      have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
      linarith only [hpow_nn]
    -- Head of `h` is `≤ taoK2Step h c = taoDensity (m + 2) c` (since tail of `h` is `≥ 0`):
    have htail_h_nn : 0 ≤ (1 / 4 : ℝ) ^ J * taoK2Step h (((taoNext4 (m + 2))^[J]) c) := by
      apply mul_nonneg (by positivity)
      exact taoK2Step_nonneg (fun x => le_of_lt (taoDensity_pos (by omega : 1 ≤ m + 1) x)) _
    have hhead_h_le :
        (∑ r ∈ Finset.range J,
          (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h (((taoNext4 (m + 2))^[r]) c)) * f t ≤
          taoDensity (m + 2) c * f t := by
      have hle : ∑ r ∈ Finset.range J,
          (1 / 4 : ℝ) ^ r * taoNormBranchLam (by omega : 2 ≤ m + 2) 2 h (((taoNext4 (m + 2))^[r]) c) ≤
          taoDensity (m + 2) c := by
        rw [← hK2h]; linarith only [hexph, htail_h_nn]
      exact mul_le_mul_of_nonneg_right hle (hf t).1
    -- Tail of `F` is `≤ 2 * (2^m * M_f) * (1/4)^J`:
    have htail_F_le : (1 / 4 : ℝ) ^ J * taoK2Step F (((taoNext4 (n + m + 2))^[J]) i₀) ≤
        (1 / 4 : ℝ) ^ J * (2 * (2 ^ m * M_f)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact taoK2Step_le_two_mul (mul_nonneg (pow_nonneg (by norm_num) m) hM)
        (fun x => (hF_bounds x).2) _
    have hgeom_δ : (∑ r ∈ Finset.range J, (1 / 4 : ℝ) ^ r) * ((3 / 2 : ℝ) * δ) ≤ 2 * δ := by
      have hmul := mul_le_mul_of_nonneg_right hgeom (by linarith only [hδ] : 0 ≤ (3 / 2 : ℝ) * δ)
      linarith only [hmul]
    have hcomb : 2 * δ + (1 / 4 : ℝ) ^ J * (2 * (2 ^ m * M_f)) =
        ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) * (1 / 4 : ℝ) ^ J * M_f := by
      dsimp only [δ]; push_cast; rw [pow_succ]; ring
    change taoK2Step F i₀ ≤ _
    linarith only [hexpF, hsum_head, hhead_h_le, hgeom_δ, htail_F_le, hcomb]

/-! ### Master Barrier 10 Theorems (All `m ≥ 1`, All `q > 0`, Every Harnack Cone) -/

/-- **Wall-1 Barrier 10 — All-`m`, All-`q` Pure Harnack-Cone Refutation for Full `K_2^m` (`[AY1-4]`)**:
for EVERY Harnack cone `InHarnackCone c_min c_max` (`0 < c_min < 1 < c_max`),
EVERY iterate depth `m ≥ 1`, EVERY negative moment `q > 0`, EVERY height threshold `M > 0`,
and EVERY tolerance `η > 0`, there exist `n : ℕ` and `f : Fin (3^n) → ℝ` such that:
1. `InHarnackCone c_min c_max f`,
2. `M ≤ taoHaarAvg (fun x => (f x) ^ (-q))`, and
3. `(1 - η) * Z_{m+1}(-q) * taoHaarAvg (fun x => (f x) ^ (-q)) ≤ taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q))`,
where `Z_{m+1}(-q) = taoHaarAvg (fun c => (taoDensity (m + 1) c) ^ (-q)) > 1` strictly! -/
theorem barrier10_harnack_cone_refutation_all_m_all_q
    {c_min c_max q M η : ℝ} {m : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min < 1) (hc_hi : 1 < c_max)
    (hm : 1 ≤ m) (hq : 0 < q) (hη : 0 < η) :
    ∃ (n : ℕ) (f : Fin (3 ^ n) → ℝ),
      InHarnackCone c_min c_max f ∧
      M ≤ taoHaarAvg (fun x => (f x) ^ (-q)) ∧
      (1 - η) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
        taoHaarAvg (fun x => (f x) ^ (-q)) ≤
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
  -- Step 1: Choose `ε := min ((1 - c_min) / 2) (c_max - 1) > 0` and verify `ψ(ε, q) > 1`:
  set ε : ℝ := min ((1 - c_min) / 2) (c_max - 1)
  have hε0 : 0 < ε := lt_min (by linarith only [hc_lo]) (by linarith only [hc_hi])
  have hlo : c_min ≤ 1 - 2 * ε := by
    have h := min_le_left ((1 - c_min) / 2) (c_max - 1)
    linarith only [h]
  have hhi : 1 + ε ≤ c_max := by
    have h := min_le_right ((1 - c_min) / 2) (c_max - 1)
    linarith only [h]
  have hε2 : 2 * ε < 1 := by linarith only [hc_pos, hlo]
  have hψ_gt1 : 1 < cobHarnackPsi ε q := one_lt_cobHarnackPsi hε0 hε2 hq
  -- Step 2: Choose stack depth `K ≥ 1` with `M ≤ ψ(ε, q)^K`:
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((M - 1) / (cobHarnackPsi ε q - 1))
  set K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have hψK_ge_M : M ≤ (cobHarnackPsi ε q) ^ K := by
    have hψ_sub : 0 < cobHarnackPsi ε q - 1 := by linarith only [hψ_gt1]
    have hbern : 1 + (K : ℝ) * (cobHarnackPsi ε q - 1) ≤ (cobHarnackPsi ε q) ^ K := by
      have h := one_add_mul_le_pow (by linarith only [hψ_sub] : (-2 : ℝ) ≤ cobHarnackPsi ε q - 1) K
      simpa only [add_sub_cancel] using h
    have hK₀_le : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 K₀
    rw [div_lt_iff₀ hψ_sub] at hK₀
    nlinarith only [hbern, hK₀, hK₀_le, hψ_sub]
  -- Step 3: Choose tolerance `γ := min (η / 2) (1 / 2) ∈ (0, 1/2]` and `α > 0` with `(1 + α)^(-q) = 1 - γ`:
  set γ : ℝ := min (η / 2) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith only [hη]) (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_eta : γ ≤ η / 2 := min_le_left _ _
  have h1mγ_pos : 0 < 1 - γ := by linarith only [hγ_le_half]
  have h1mγ_lt1 : 1 - γ < 1 := by linarith only [hγ_pos]
  set α : ℝ := (1 - γ) ^ (-(1 / q)) - 1
  have hα_pos : 0 < α := by
    have hgt : (1 : ℝ) < (1 - γ) ^ (-(1 / q)) := by
      have h := Real.rpow_lt_rpow_of_exponent_gt h1mγ_pos h1mγ_lt1
        (neg_lt_zero.mpr (one_div_pos.mpr hq))
      simpa [Real.rpow_zero] using h
    linarith only [hgt]
  have h1pα_rpow : (1 + α) ^ (-q) = 1 - γ := by
    have h1 : 1 + α = (1 - γ) ^ (-(1 / q)) := by dsimp only [α]; ring
    rw [h1, ← Real.rpow_mul h1mγ_pos.le]
    have hexp : -(1 / q) * -q = 1 := by field_simp [hq.ne']
    rw [hexp, Real.rpow_one]
  -- Step 4: Positive lower bound `d_min > 0` on `taoDensity (m + 1)` and resolvent depth `J`:
  have hne_fin : (Finset.univ : Finset (Fin (3 ^ m))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  set d_min : ℝ := Finset.univ.inf' hne_fin (fun c : Fin (3 ^ m) => taoDensity (m + 1) c)
  have hd_min_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    exact fun c _ => taoDensity_pos (by omega : 1 ≤ m + 1) c
  have hd_min_le : ∀ c : Fin (3 ^ m), d_min ≤ taoDensity (m + 1) c :=
    fun c => Finset.inf'_le _ (Finset.mem_univ c)
  set target_δ : ℝ := α * d_min * c_min ^ K
  have htarget_pos : 0 < target_δ := by positivity
  set num_δ : ℝ := (m : ℝ) * 2 ^ m * c_max ^ K
  have hnum_nn : 0 ≤ num_δ := by
    have hc_max_pos : 0 < c_max := lt_trans zero_lt_one hc_hi
    positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (num_δ / target_δ)
  have hδ_le : (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * c_max ^ K ≤ target_δ := by
    have h4J_gt : (J : ℝ) < (4 : ℝ) ^ J := by
      have h1 : J < 2 ^ J := Nat.lt_two_pow_self
      have h2 : 2 ^ J ≤ 4 ^ J := Nat.pow_le_pow_left (by decide) J
      exact_mod_cast lt_of_lt_of_le h1 h2
    have h4J_pos : (0 : ℝ) < (4 : ℝ) ^ J := by positivity
    rw [div_lt_iff₀ htarget_pos] at hJ
    have hmul : num_δ ≤ target_δ * (4 : ℝ) ^ J := by nlinarith only [hJ, h4J_gt, htarget_pos]
    have hpow : (1 / 4 : ℝ) ^ J = ((4 : ℝ) ^ J)⁻¹ := by rw [one_div, inv_pow]
    have hrew : (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * c_max ^ K = num_δ * ((4 : ℝ) ^ J)⁻¹ := by
      dsimp only [num_δ]; rw [hpow]; ring
    rw [hrew, ← div_eq_mul_inv, div_le_iff₀ h4J_pos]
    exact hmul
  -- Step 5: Choose `(L, R, j₀)` so that `C_top * K * ((V_max + 2) / 2^L) ≤ γ`:
  set V_max : ℕ := 2 * m * J
  set C_top : ℝ := (c_min ^ K) ^ (-q)
  have hCtop_pos : 0 < C_top := Real.rpow_pos_of_pos (pow_pos hc_pos K) _
  set η_bad : ℝ := 2 * γ / (C_top * (K : ℝ))
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_bad_pos : 0 < η_bad := by positivity
  obtain ⟨L, R, j₀, hL1, hLR, _, hbad_bound⟩ := exists_coboundary_params_for_eta V_max hη_bad_pos
  -- Step 6: Witness `f := cobHarnackStack ε L R j₀ K` on `Fin (3^(j₀ + K))`!
  set n : ℕ := j₀ + K
  set f : Fin (3 ^ n) → ℝ := cobHarnackStack ε L R j₀ K
  have hf_cone : InHarnackCone c_min c_max f :=
    inHarnackCone_cobHarnackStack hc_pos hc_lo.le hc_hi.le hε0 hlo hhi K
  have hf_bounds : ∀ x, c_min ^ K ≤ f x ∧ f x ≤ c_max ^ K :=
    cobHarnackStack_bounds hc_pos hε0 hlo hhi K
  have hf_nn_ub : ∀ x, 0 ≤ f x ∧ f x ≤ c_max ^ K := fun x =>
    ⟨le_trans (pow_nonneg hc_pos.le K) (hf_bounds x).1, (hf_bounds x).2⟩
  have hf_avg_rpow : taoHaarAvg (fun x => (f x) ^ (-q)) = (cobHarnackPsi ε q) ^ K :=
    taoHaarAvg_cobHarnackStack_rpow hc_pos hε0 hlo hhi K
  refine ⟨n, f, hf_cone, by linarith only [hψK_ge_M, hf_avg_rpow], ?_⟩
  -- Step 7: Lower bound `E[(K_2^m f)^(-q)]` over good points `t ∉ stackBadSet` and all `c : Fin (3^m)`:
  set Good : Finset (Fin (3 ^ n)) := (stackBadSet L R V_max j₀ K)ᶜ
  have hgood_pt : ∀ t ∈ Good, ∀ c : Fin (3 ^ m),
      (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) ≤
        (taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩) ^ (-q) := by
    intro t ht c
    have ht_not : t ∉ stackBadSet L R V_max j₀ K := Finset.mem_compl.mp ht
    have ht_lock : AffineLocked f (2 * m * J) t := affineLocked_cobHarnackStack hL1 hLR K t ht_not
    have hK2_le := taoK2Iter_locked_le (pow_nonneg (lt_trans zero_lt_one hc_hi).le K) hf_nn_ub J m t ht_lock c
    have hft_pos : 0 < f t := lt_of_lt_of_le (pow_pos hc_pos K) (hf_bounds t).1
    have hdc_pos : 0 < taoDensity (m + 1) c := taoDensity_pos (by omega : 1 ≤ m + 1) c
    have htarget_le : target_δ ≤ α * taoDensity (m + 1) c * f t := by
      dsimp only [target_δ]
      have h1 : d_min * c_min ^ K ≤ taoDensity (m + 1) c * f t :=
        mul_le_mul (hd_min_le c) (hf_bounds t).1 (pow_nonneg hc_pos.le K) hdc_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
      linarith only [h2]
    have hK2_mul : taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩ ≤
        (1 + α) * (taoDensity (m + 1) c * f t) := by
      linarith only [hK2_le, hδ_le, htarget_le]
    have hK2_pos : 0 < taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩ :=
      taoK2Iter_pos (fun x => lt_of_lt_of_le (pow_pos hc_pos K) (hf_bounds x).1) m _
    have hrpow_le : ((1 + α) * (taoDensity (m + 1) c * f t)) ^ (-q) ≤
        (taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hK2_pos hK2_mul (by linarith only [hq])
    have hsplit : ((1 + α) * (taoDensity (m + 1) c * f t)) ^ (-q) =
        (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) := by
      rw [Real.mul_rpow (by linarith only [hα_pos]) (mul_nonneg hdc_pos.le hft_pos.le),
        Real.mul_rpow hdc_pos.le hft_pos.le, h1pα_rpow]
      ring
    linarith only [hrpow_le, hsplit]
  -- Step 8: Sum over `(t, c) ∈ Fin (3^n) × Fin (3^m)` via bijection `lowHighEquiv`:
  let e : Fin (3 ^ n) × Fin (3 ^ m) ≃ Fin (3 ^ (n + m)) :=
    { toFun := fun p => ⟨3 ^ m * p.1.val + p.2.val, low_high_idx_lt p.1 p.2⟩
      invFun := fun y =>
        (⟨y.val / 3 ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
            (lt_of_lt_of_eq y.isLt (pow_add 3 n m))⟩,
         ⟨y.val % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      left_inv := fun ⟨t, c⟩ => by
        ext <;> dsimp only
        · rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt c.isLt, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      right_inv := fun y => by
        ext; dsimp only; exact Nat.div_add_mod y.val (3 ^ m) }
  have hsum_ge :
      (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) ≤
        ∑ y : Fin (3 ^ (n + m)), (taoK2Iter m f y) ^ (-q) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsub : ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (taoK2Iter m f (e (t, c))) ^ (-q) ≤
        ∑ t : Fin (3 ^ n), ∑ c : Fin (3 ^ m), (taoK2Iter m f (e (t, c))) ^ (-q) := by
      refine Finset.sum_le_univ_sum_of_nonneg fun t => Finset.sum_nonneg fun c _ => ?_
      exact Real.rpow_nonneg (taoK2Iter_bounds (pow_nonneg (lt_trans zero_lt_one hc_hi).le K) hf_nn_ub m _).1 _
    have hgood_sum :
        (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) ≤
          ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (taoK2Iter m f (e (t, c))) ^ (-q) := by
      have hfac : (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) =
          ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun c _ => hgood_pt t ht c
    exact le_trans hgood_sum hsub
  -- Step 9: Bound the missing bad-set weight `∑_{t ∈ stackBadSet} (f t)^(-q) ≤ γ * 3^n * E[f^(-q)]`:
  have hbad_avg :
      (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) ≤ γ := by
    have hpt : ∀ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) ≤ C_top := fun t _ =>
      Real.rpow_le_rpow_of_nonpos (pow_pos hc_pos K) (hf_bounds t).1 (by linarith only [hq])
    have hsum_le : ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) ≤
        ((stackBadSet L R V_max j₀ K).card : ℝ) * C_top := by
      calc ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q)
          ≤ ∑ _t ∈ stackBadSet L R V_max j₀ K, C_top := Finset.sum_le_sum hpt
        _ = ((stackBadSet L R V_max j₀ K).card : ℝ) * C_top := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_frac := stackBadSet_card_div_le L R V_max j₀ K
    have hslice_le : ∀ s : Fin K,
        ((cobBadSet L R V_max (3 ^ (j₀ + s.val))).card : ℝ) / ((3 ^ (j₀ + s.val) : ℕ) : ℝ) ≤
          η_bad / 2 := by
      intro s
      have hs := hbad_bound (j₀ + s.val + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      linarith only [hs]
    have hfrac_le : ((stackBadSet L R V_max j₀ K).card : ℝ) / ((3 ^ n : ℕ) : ℝ) ≤
        (K : ℝ) * (η_bad / 2) := by
      calc ((stackBadSet L R V_max j₀ K).card : ℝ) / ((3 ^ n : ℕ) : ℝ)
          ≤ ∑ s : Fin K, ((cobBadSet L R V_max (3 ^ (j₀ + s.val))).card : ℝ) /
              ((3 ^ (j₀ + s.val) : ℕ) : ℝ) := hcard_frac
        _ ≤ ∑ _s : Fin K, (η_bad / 2) := Finset.sum_le_sum fun s _ => hslice_le s
        _ = (K : ℝ) * (η_bad / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3n_pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    calc (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q)
        ≤ (1 / ((3 ^ n : ℕ) : ℝ)) * (((stackBadSet L R V_max j₀ K).card : ℝ) * C_top) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((stackBadSet L R V_max j₀ K).card : ℝ) / ((3 ^ n : ℕ) : ℝ)) * C_top := by ring
      _ ≤ ((K : ℝ) * (η_bad / 2)) * C_top := mul_le_mul_of_nonneg_right hfrac_le hCtop_pos.le
      _ = γ := by dsimp only [η_bad]; field_simp [hCtop_pos.ne', hK_posR.ne']
  -- Step 10: Deduce `(1 / 3^n) * ∑_{t ∈ Good} (f t)^(-q) ≥ (1 - γ) * E[f^(-q)]` and combine!
  have hgood_avg :
      (1 - γ) * taoHaarAvg (fun x => (f x) ^ (-q)) ≤
        (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q) := by
    have hsplit_sum :
        ∑ t ∈ Good, (f t) ^ (-q) + ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) =
          ∑ t : Fin (3 ^ n), (f t) ^ (-q) := by
      simpa only [Good, add_comm] using
        Finset.sum_add_sum_compl (stackBadSet L R V_max j₀ K) (fun t : Fin (3 ^ n) => (f t) ^ (-q))
    have havg_ge1 : (1 : ℝ) ≤ taoHaarAvg (fun x => (f x) ^ (-q)) := by
      rw [hf_avg_rpow]; exact one_le_pow₀ hψ_gt1.le
    have hbad_le_mul : (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) ≤
        γ * taoHaarAvg (fun x => (f x) ^ (-q)) := by
      nlinarith only [hbad_avg, havg_ge1, hγ_pos]
    unfold taoHaarAvg at hbad_le_mul ⊢
    have hmul_eq : (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q) +
        (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ stackBadSet L R V_max j₀ K, (f t) ^ (-q) =
        (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t : Fin (3 ^ n), (f t) ^ (-q) := by
      rw [← mul_add, hsplit_sum]
    linarith only [hmul_eq, hbad_le_mul]
  -- Divide `hsum_ge` by `3^(n + m) = 3^n * 3^m`:
  have hpow_nm : ((3 ^ (n + m) : ℕ) : ℝ) = ((3 ^ n : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_add 3 n m
  have hZ_nn : 0 ≤ taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) := by
    unfold taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ =>
      Real.rpow_nonneg (taoDensity_pos (by omega : 1 ≤ m + 1) c).le _)
  have havg_nn : 0 ≤ taoHaarAvg (fun x => (f x) ^ (-q)) := by
    rw [hf_avg_rpow]; exact pow_nonneg (le_trans zero_le_one hψ_gt1.le) K
  have hfinal1 :
      (1 - γ) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
        ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q)) ≤
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
    unfold taoHaarAvg
    rw [hpow_nm]
    have hinv : 0 ≤ (1 / (((3 ^ n : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hinv
    have halg : (1 / (((3 ^ n : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ))) *
        ((1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q))) =
        (1 - γ) * (1 / ((3 ^ m : ℕ) : ℝ) * ∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) *
          (1 / ((3 ^ n : ℕ) : ℝ) * ∑ t ∈ Good, (f t) ^ (-q)) := by
      have hne1 : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
      have hne2 : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
      field_simp [hne1, hne2]
    linarith only [hmul, halg]
  have hfinal2 :
      (1 - γ) ^ 2 * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
        taoHaarAvg (fun x => (f x) ^ (-q)) ≤
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
    have hmul := mul_le_mul_of_nonneg_left hgood_avg (mul_nonneg h1mγ_pos.le hZ_nn)
    linarith only [hfinal1, hmul]
  have h1m_eta : 1 - η ≤ (1 - γ) ^ 2 := by nlinarith only [hγ_le_eta, hγ_pos]
  have hfinal3 := mul_le_mul_of_nonneg_right h1m_eta (mul_nonneg hZ_nn havg_nn)
  linarith only [hfinal2, hfinal3]

/-- **Wall-1 Barrier 10 — Negation of ALL Pure Harnack-Cone Foster–Lyapunov Drifts**:
for EVERY Harnack cone `InHarnackCone c_min c_max` (`0 < c_min < 1 < c_max`),
EVERY iterate depth `m ≥ 1`, and EVERY negative moment `q > 0`, there do NOT exist ANY
`θ < Z_{m+1}(-q)` (in particular, NO `θ < 1`!) and `B : ℝ` such that
`E[(K_2^m f)^(-q)] ≤ θ * E[f^(-q)] + B` holds for all `f ∈ InHarnackCone c_min c_max`! -/
theorem barrier10_refutes_harnack_foster_lyapunov
    {c_min c_max q : ℝ} {m : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min < 1) (hc_hi : 1 < c_max)
    (hm : 1 ≤ m) (hq : 0 < q) :
    ¬ ∃ θ B : ℝ,
        θ < taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) ∧
        ∀ (n : ℕ) (f : Fin (3 ^ n) → ℝ), InHarnackCone c_min c_max f →
          taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) ≤
            θ * taoHaarAvg (fun x => (f x) ^ (-q)) + B := by
  rintro ⟨θ, B, hθZ, hdrift⟩
  set Z : ℝ := taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q))
  have hZ_gt1 : 1 < Z := taoDensity_neg_moment_gt_one hm hq
  have hZ_pos : 0 < Z := lt_trans zero_lt_one hZ_gt1
  set η : ℝ := (Z - θ) / (2 * Z)
  have hη_pos : 0 < η := div_pos (by linarith only [hθZ]) (by linarith only [hZ_pos])
  set gap : ℝ := (Z - θ) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith only [hθZ]
  set M : ℝ := max 1 ((B + 1) / gap)
  obtain ⟨n, f, hf_cone, hf_M, hf_exp⟩ :=
    barrier10_harnack_cone_refutation_all_m_all_q hc_pos hc_lo hc_hi hm hq hη_pos (M := M)
  have hub := hdrift n f hf_cone
  have h1m : (1 - η) * Z = θ + gap := by
    dsimp only [η, gap]; field_simp [hZ_pos.ne']; ring
  rw [h1m] at hf_exp
  have hBM : (B + 1) / gap ≤ taoHaarAvg (fun x => (f x) ^ (-q)) :=
    le_trans (le_max_right 1 _) hf_M
  have hgap_mul : B + 1 ≤ gap * taoHaarAvg (fun x => (f x) ^ (-q)) := by
    rwa [div_le_iff₀ hgap_pos, mul_comm] at hBM
  linarith only [hf_exp, hub, hgap_mul]

end Barrier10HarnackConeRefutation

/-!
===============================================================================
SECTION 4: 8-LINE ALGEBRAIC FEJÉR PROOF OF PERSISTENT `Θ_L(1)` FOURIER SPIKE
           (`TaoProp117` NON-DECAY CONTRAST) & WALL-1 BARRIERS 9–10 MASTER
           (`#581 [AZ3]`)
===============================================================================

For every `j = m + 1 ≥ 1`, `1 ≤ L ≤ R`, and discrete Fejér width `H ≥ 1` with
`2^L * (2 * H) ≤ 3^m`:
1. On the initial interval `0 ≤ a < 2 * H`, `2^L * a < 3^m`, so `cobStopTime L R (3^m) a = L`,
   `dyadQuot (3^m) L a = 0`, and `cobShift L R (3^m) a = 0` identically.
2. Defining the discrete Fejér triangle kernel `T_H = (H^2)⁻¹ * (I_H * I_H)` on `ZMod (3^m)`
   and the `1`-st harmonic test function
   `fejerPsi (m + 1) H x := 3^m * T_H (x % 3^m) * e3 (m + 1) ((x / 3^m) * 3^m)`:
   - Exact inner product: `(3^(m+1))⁻¹ * ∑ x, cobVecZMod L R (m + 1) x * fejerPsi (m + 1) H x = -1`.
   - Exact Fourier support & `L^1` norm (by `dft3_plancherel m`!):
     `normDft3 (m + 1) (fejerPsi (m + 1) H) (-ξ)` vanishes unless `ξ.val % 3 = 1`, and
     `∑_{ξ : ZMod (3^(m+1))} ‖normDft3 (m + 1) (fejerPsi (m + 1) H) (-ξ)‖ = 3^m / H`.
3. By Parseval duality, there exists a primitive frequency `ξ : ZMod (3^(m+1))`
   (`ξ.val % 3 = 1`, hence `¬ (3 ∣ ξ)`) with:
   `H / 3^m ≤ ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ‖` and
   `ε * (H / 3^m) ≤ ‖normDft3 (m + 1) (cobMultZMod ε L R (m + 1)) ξ‖`.
   Taking `H = 3^m / 2^(L + 1)` yields a scale-uniform `≥ ε / 2^(L + 2)` primitive Fourier spike
   for all large `j`, directly contrasting the unconditional superpolynomial decay `O_A(j^{-A})`
   of `syrCharFun` proved in `Collatz.TaoProp117.tao_prop_117`.
-/

section FejerFourierSpikeAndMaster

/-- Normalized (probability-scaled) discrete Fourier transform on `ZMod (3^m)`:
`normDft3 m f ξ = (3^m)⁻¹ * dft3 m f ξ`. -/
noncomputable def normDft3 (m : ℕ) (f : ZMod (3 ^ m) → ℂ) (ξ : ZMod (3 ^ m)) : ℂ :=
  ((3 ^ m : ℕ) : ℂ)⁻¹ * dft3 m f ξ

/-- Complex-valued `ZMod (3^j)` embedding of the `1^⊥` coboundary vector `cobVec L R j`. -/
noncomputable def cobVecZMod (L R j : ℕ) (x : ZMod (3 ^ j)) : ℂ :=
  (cobVec L R j ⟨x.val, ZMod.val_lt x⟩ : ℂ)

/-- Complex-valued `ZMod (3^j)` embedding of the Harnack multiplier `cobHarnackMult ε L R j`. -/
noncomputable def cobMultZMod (ε : ℝ) (L R j : ℕ) (x : ZMod (3 ^ j)) : ℂ :=
  (cobHarnackMult ε L R j ⟨x.val, ZMod.val_lt x⟩ : ℂ)

/-- Discrete Fejér box indicator `I_H` on `ZMod (3^m)`. -/
def fejerBox (m H : ℕ) (a : ZMod (3 ^ m)) : ℂ :=
  if a.val < H then 1 else 0

/-- Discrete Fejér triangle kernel `T_H = (H^2)⁻¹ * (I_H * I_H)` on `ZMod (3^m)`. -/
noncomputable def fejerTri (m H : ℕ) (a : ZMod (3 ^ m)) : ℂ :=
  (((H : ℂ) ^ 2)⁻¹) * ∑ u : ZMod (3 ^ m), fejerBox m H u * fejerBox m H (a - u)

/-- First-harmonic Fejér test function `ψ_H` on `ZMod (3^(m + 1))`. -/
noncomputable def fejerPsi (m H : ℕ) (x : ZMod (3 ^ (m + 1))) : ℂ :=
  ((3 ^ m : ℕ) : ℂ) *
    fejerTri m H ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)) *
    e3 (m + 1) (((x.val / 3 ^ m) * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))

/-- Exact Parseval duality on `ZMod (3^k)`:
`(3^k)⁻¹ * ∑ x, f x * g x = ∑ ξ, normDft3 k f ξ * normDft3 k g (-ξ)`. -/
theorem normDft3_parseval (k : ℕ) (f g : ZMod (3 ^ k) → ℂ) :
    ((3 ^ k : ℕ) : ℂ)⁻¹ * ∑ x : ZMod (3 ^ k), f x * g x =
      ∑ ξ : ZMod (3 ^ k), normDft3 k f ξ * normDft3 k g (-ξ) := by
  have hg : ∀ x : ZMod (3 ^ k),
      g x = ((3 ^ k : ℕ) : ℂ)⁻¹ * ∑ ξ : ZMod (3 ^ k), dft3 k g (-ξ) * e3 k (ξ * x) := by
    intro x
    rw [dft3_inversion k g x]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod (3 ^ k))) _ _ fun ξ => ?_
    simp [Equiv.neg_apply]
  have hsum : ∑ x : ZMod (3 ^ k), f x * g x =
      ((3 ^ k : ℕ) : ℂ)⁻¹ * ∑ ξ : ZMod (3 ^ k), dft3 k f ξ * dft3 k g (-ξ) := by
    calc ∑ x : ZMod (3 ^ k), f x * g x
        = ∑ x : ZMod (3 ^ k),
            f x * (((3 ^ k : ℕ) : ℂ)⁻¹ * ∑ ξ : ZMod (3 ^ k), dft3 k g (-ξ) * e3 k (ξ * x)) :=
          Finset.sum_congr rfl fun x _ => by rw [hg x]
      _ = ((3 ^ k : ℕ) : ℂ)⁻¹ *
            ∑ x : ZMod (3 ^ k), ∑ ξ : ZMod (3 ^ k), dft3 k g (-ξ) * (f x * e3 k (ξ * x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, mul_comm (f x), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ((3 ^ k : ℕ) : ℂ)⁻¹ *
            ∑ ξ : ZMod (3 ^ k), ∑ x : ZMod (3 ^ k), dft3 k g (-ξ) * (f x * e3 k (ξ * x)) := by
          rw [Finset.sum_comm]
      _ = ((3 ^ k : ℕ) : ℂ)⁻¹ * ∑ ξ : ZMod (3 ^ k), dft3 k f ξ * dft3 k g (-ξ) := by
          congr 1
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.mul_sum]
          unfold dft3
          ring
  rw [hsum]
  unfold normDft3
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => by ring

/-- For any nonzero frequency `ξ ≠ 0` on `ZMod (3^j)`,
`normDft3 j (cobMultZMod ε L R j) ξ = ε * normDft3 j (cobVecZMod L R j) ξ`. -/
theorem normDft3_cobMultZMod_of_ne_zero {ε : ℝ} {L R j : ℕ} {ξ : ZMod (3 ^ j)} (hξ : ξ ≠ 0) :
    normDft3 j (cobMultZMod ε L R j) ξ = (ε : ℂ) * normDft3 j (cobVecZMod L R j) ξ := by
  unfold normDft3 dft3 cobMultZMod cobHarnackMult cobVecZMod
  have h1 : ∑ x : ZMod (3 ^ j),
      ((1 + ε * cobVec L R j ⟨x.val, ZMod.val_lt x⟩ : ℝ) : ℂ) * e3 j (ξ * x) =
      (∑ x : ZMod (3 ^ j), e3 j (ξ * x)) +
      (ε : ℂ) * ∑ x : ZMod (3 ^ j), (cobVec L R j ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 j (ξ * x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  rw [h1, sum_e3_eq j ξ]
  simp only [hξ, ↓reduceIte, zero_add]
  ring

/-- Any `ξ : ZMod (3^(m + 1))` with `ξ.val % 3 = 1` is primitive (`¬ (3 ∣ ξ)`) and nonzero. -/
theorem not_three_dvd_of_val_mod_three_eq_one {m : ℕ} {ξ : ZMod (3 ^ (m + 1))}
    (h1 : ξ.val % 3 = 1) : ¬ ((3 : ZMod (3 ^ (m + 1))) ∣ ξ) ∧ ξ ≠ 0 := by
  constructor
  · rintro ⟨η, hη⟩
    have hval : ξ.val = (3 * η.val) % 3 ^ (m + 1) := by
      have hcast : ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1))) = ξ := by
        rw [hη]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast]
    have hdvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hmod : ξ.val % 3 = 0 := by
      rw [hval, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_right]
    omega
  · intro h0
    subst h0
    simp at h1

/-- Exact vanishing of `cobShift L R Np a` on the entire initial Fejér interval `2^L * a < Np`! -/
theorem cobShift_eq_zero_of_mul_lt {L R Np a : ℕ} (hLR : L ≤ R) (hlt : 2 ^ L * a < Np) :
    cobShift L R Np a = 0 := by
  have ha_lt : a < Np := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : a ≤ 2 ^ L * a := Nat.le_mul_of_pos_left a h1
    omega
  have hhit : hasZeroBlock L Np a L := by
    refine ⟨le_rfl, ?_⟩
    rw [Nat.sub_self]
    unfold dyadRem
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt ha_lt]
    exact hlt
  have hle : cobStopTime L R Np a ≤ L := (cobStopTime_le_of_hit le_rfl hLR hhit).1
  have hge : L ≤ cobStopTime L R Np a := cobStopTime_ge L R Np a hLR
  have hτ : cobStopTime L R Np a = L := le_antisymm hle hge
  unfold cobShift
  rw [hτ]
  have hq0 : dyadQuot Np L a = 0 := Nat.div_eq_of_lt hlt
  rw [hq0, Nat.cast_zero, mul_zero]

/-- Support of `fejerTri m H`: vanishes whenever `2 * H ≤ a.val` (provided `2 * H ≤ 3^m`). -/
private theorem fejerTri_eq_zero_of_ge {m H : ℕ} (h2H : 2 * H ≤ 3 ^ m)
    {a : ZMod (3 ^ m)} (ha : 2 * H ≤ a.val) : fejerTri m H a = 0 := by
  unfold fejerTri
  suffices hsum : ∑ u : ZMod (3 ^ m), fejerBox m H u * fejerBox m H (a - u) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro u _
  unfold fejerBox
  by_cases hu : u.val < H
  · by_cases hsub : (a - u).val < H
    · exfalso
      have hadd : u + (a - u) = a := add_sub_cancel u a
      have hcast : ((u.val + (a - u).val : ℕ) : ZMod (3 ^ m)) = a := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hadd]
      have hval : a.val = (u.val + (a - u).val) % 3 ^ m := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast.symm
      have hlt : u.val + (a - u).val < 3 ^ m := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · simp [hu, hsub]
  · simp [hu]

/-- Exact mass normalization of `fejerTri m H`: `∑ a, fejerTri m H a = 1` whenever `1 ≤ H ≤ 3^m`. -/
private theorem sum_fejerTri_eq_one {m H : ℕ} (hH1 : 1 ≤ H) (hH_le : H ≤ 3 ^ m) :
    ∑ a : ZMod (3 ^ m), fejerTri m H a = 1 := by
  have hbox_sum : ∑ u : ZMod (3 ^ m), fejerBox m H u = (H : ℂ) := by
    unfold fejerBox
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun u : ZMod (3 ^ m) => u.val < H)).card = H := by
      have hbij : (Finset.univ.filter (fun u : ZMod (3 ^ m) => u.val < H)).card =
          (Finset.range H).card := by
        refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h
          rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂, h]
        · intro k hk
          have hkH : k < H := Finset.mem_range.mp hk
          have hk3 : k < 3 ^ m := lt_of_lt_of_le hkH hH_le
          refine ⟨(k : ZMod (3 ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk3]; exact hkH
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk3]
      rwa [Finset.card_range] at hbij
    rw [hcard]
  unfold fejerTri
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ u : ZMod (3 ^ m),
      ∑ a : ZMod (3 ^ m), fejerBox m H u * fejerBox m H (a - u) = fejerBox m H u * (H : ℂ) := by
    intro u
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (Equiv.subRight u)
      (fun a => fejerBox m H (a - u)) (fun b => fejerBox m H b) (fun _ => rfl)]
    exact hbox_sum
  simp_rw [hinner, ← Finset.sum_mul, hbox_sum]
  have hH_ne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hH_ne]

/-- Exact fiber bijection `ZMod (3^m) × Fin 3 ≃ ZMod (3^(m + 1))` sending
`(a, d) ↦ (a.val + d.val * 3^m : ZMod (3^(m + 1)))`. -/
private def zmodFiberEquiv3 (m : ℕ) : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) where
  toFun p := ((p.1.val + p.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  invFun x :=
    (((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)),
     ⟨x.val / 3 ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
       (lt_of_lt_of_eq (ZMod.val_lt x) (pow_succ' 3 m))⟩)
  left_inv p := by
    have hP : 0 < 3 ^ m := Nat.pow_pos (by decide)
    have hlt : p.1.val + p.2.val * 3 ^ m < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt p.1
      have h2 : p.2.val + 1 ≤ 3 := p.2.isLt
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hmul : (p.2.val + 1) * 3 ^ m ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ h2
      rw [Nat.succ_mul] at hmul; omega
    apply Prod.ext
    · dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt p.1), ZMod.natCast_zmod_val]
    · apply Fin.ext; dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hP,
        Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]
  right_inv x := by
    have hP : 0 < 3 ^ m := Nat.pow_pos (by decide)
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt x.val hP)]
    have hdiv := Nat.mod_add_div x.val (3 ^ m)
    have heq : x.val % 3 ^ m + x.val / 3 ^ m * 3 ^ m = x.val := by linarith only [hdiv]
    rw [heq, ZMod.natCast_zmod_val]

private theorem zmodFiberEquiv3_val (m : ℕ) (a : ZMod (3 ^ m)) (d : Fin 3) :
    (zmodFiberEquiv3 m (a, d)).val = a.val + d.val * 3 ^ m := by
  have hlt : a.val + d.val * 3 ^ m < 3 ^ (m + 1) := by
    have h1 := ZMod.val_lt a
    have h2 : d.val + 1 ≤ 3 := d.isLt
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hmul : (d.val + 1) * 3 ^ m ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at hmul; omega
  change ((a.val + d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Exact cube-root-of-unity sum:
`∑ d : Fin 3, e3 (m + 1) ((k * d.val * 3^m : ℕ) : ZMod (3^(m + 1))) = if k % 3 = 0 then 3 else 0`. -/
private theorem sum_fin3_e3_top (m k : ℕ) :
    ∑ d : Fin 3, e3 (m + 1) (((k * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
      if k % 3 = 0 then 3 else 0 := by
  set ω : ℂ := e3 (m + 1) (((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
  have hterm : ∀ d : Fin 3,
      e3 (m + 1) (((k * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = ω ^ d.val := by
    intro d
    fin_cases d
    · simp
    · simp [ω]
    · dsimp only [Fin.val_two, ω]
      have heq : ((k * 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
          ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; ring
      rw [heq, e3_add, sq]
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    have h3 : (((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
        ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
        ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = 0 := by
      have h1 : (((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
          ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
          ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
          (((k * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1)))) := by
        rw [pow_succ']; push_cast; ring
      rw [h1]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
    calc ω ^ 3 = ω * ω * ω := by ring
      _ = e3 (m + 1) (((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
            ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
            ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by rw [← e3_add, ← e3_add]
      _ = e3 (m + 1) 0 := by rw [h3]
      _ = 1 := e3_zero (m + 1)
  by_cases hk : k % 3 = 0
  · simp only [hk, ↓reduceIte]
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hdvd : 3 ^ (m + 1) ∣ k * 3 ^ m := by
        rcases Nat.dvd_of_mod_eq_zero hk with ⟨q, rfl⟩
        refine ⟨q, ?_⟩; rw [pow_succ']; ring
      have hz : ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hz, e3_zero]
    rw [hω1]; norm_num
  · simp only [hk, ↓reduceIte]
    have hne0 : ((k * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) ≠ 0 := by
      intro hz
      have hdvd : 3 ^ (m + 1) ∣ k * 3 ^ m := (ZMod.natCast_eq_zero_iff _ _).mp hz
      rw [pow_succ'] at hdvd
      have hdvd3 : 3 ∣ k := (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by decide) : 0 < 3 ^ m)).mp hdvd
      exact hk (Nat.mod_eq_zero_of_dvd hdvd3)
    have hω_ne1 : ω ≠ 1 := e3_ne_one_of_ne_zero hne0
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hω3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)

/-- **Exact Fejér Inner Product (`fejer_inner_cobVec`)**:
for `1 ≤ L ≤ R`, `1 ≤ H`, and `2^L * (2 * H) ≤ 3^m`:
`(3^(m + 1))⁻¹ * ∑ x : ZMod (3^(m + 1)), cobVecZMod L R (m + 1) x * fejerPsi m H x = -1`! -/
theorem fejer_inner_cobVec {L R m H : ℕ} (hLR : L ≤ R) (hH1 : 1 ≤ H)
    (h2H : 2 ^ L * (2 * H) ≤ 3 ^ m) :
    ((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
      ∑ x : ZMod (3 ^ (m + 1)), cobVecZMod L R (m + 1) x * fejerPsi m H x = -1 := by
  have hP : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have h2H_le : 2 * H ≤ 3 ^ m := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 2 * H ≤ 2 ^ L * (2 * H) := Nat.le_mul_of_pos_left _ h1
    omega
  rw [← Equiv.sum_comp (zmodFiberEquiv3 m), Fintype.sum_prod_type]
  have hfib : ∀ a : ZMod (3 ^ m),
      ∑ d : Fin 3, cobVecZMod L R (m + 1) (zmodFiberEquiv3 m (a, d)) *
        fejerPsi m H (zmodFiberEquiv3 m (a, d)) =
      -3 * ((3 ^ m : ℕ) : ℂ) * fejerTri m H a := by
    intro a
    by_cases ha : a.val < 2 * H
    · have hshift0 : cobShift L R (3 ^ m) a.val = 0 :=
        cobShift_eq_zero_of_mul_lt hLR (by
          have hm : 2 ^ L * a.val < 2 ^ L * (2 * H) :=
            Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos L)
          omega)
      have hterm : ∀ d : Fin 3,
          cobVecZMod L R (m + 1) (zmodFiberEquiv3 m (a, d)) *
            fejerPsi m H (zmodFiberEquiv3 m (a, d)) =
          ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
            ((if d.val = 0 then (-2 : ℂ) else 1) *
              e3 (m + 1) (((1 * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) := by
        intro d
        have hval := zmodFiberEquiv3_val m a d
        have hmod : (zmodFiberEquiv3 m (a, d)).val % 3 ^ m = a.val := by
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt a)]
        have hdiv : (zmodFiberEquiv3 m (a, d)).val / 3 ^ m = d.val := by
          rw [hval, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
        have hcob : cobVecZMod L R (m + 1) (zmodFiberEquiv3 m (a, d)) =
            if d.val = 0 then (-2 : ℂ) else 1 := by
          unfold cobVecZMod cobVec
          simp only [Nat.add_sub_cancel, hdiv, hmod, hshift0, ZMod.val_zero]
          split_ifs <;> norm_num
        have hpsi : fejerPsi m H (zmodFiberEquiv3 m (a, d)) =
            ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
              e3 (m + 1) (((1 * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
          unfold fejerPsi
          rw [hmod, hdiv, ZMod.natCast_zmod_val, one_mul]
        rw [hcob, hpsi]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum3 : ∑ d : Fin 3, (if d.val = 0 then (-2 : ℂ) else 1) *
          e3 (m + 1) (((1 * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = -3 := by
        have h0 := sum_fin3_e3_top m 1
        simp only [show ¬ ((1 : ℕ) % 3 = 0) by decide, ↓reduceIte] at h0
        rw [Fin.sum_univ_three] at h0 ⊢
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, Nat.cast_zero,
          e3_zero, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((2 : ℕ) = 0) by decide] at h0 ⊢
        linear_combination h0
      rw [hsum3]; ring
    · have htri0 : fejerTri m H a = 0 := fejerTri_eq_zero_of_ge h2H_le (by omega)
      have hterm0 : ∀ d : Fin 3,
          cobVecZMod L R (m + 1) (zmodFiberEquiv3 m (a, d)) *
            fejerPsi m H (zmodFiberEquiv3 m (a, d)) = 0 := by
        intro d
        have hval := zmodFiberEquiv3_val m a d
        have hmod : (zmodFiberEquiv3 m (a, d)).val % 3 ^ m = a.val := by
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt a)]
        unfold fejerPsi
        rw [hmod, ZMod.natCast_zmod_val, htri0, mul_zero, zero_mul, mul_zero]
      simp_rw [hterm0, Finset.sum_const_zero, htri0, mul_zero]
  simp_rw [hfib, ← Finset.mul_sum, sum_fejerTri_eq_one hH1 (by omega : H ≤ 3 ^ m)]
  have hpow : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
    have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    exact_mod_cast this
  have hne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [hpow]
  field_simp [hne]

/-- Exact Fourier coefficients of `fejerPsi m H`:
1. Vanishes at `-ξ` whenever `ξ.val % 3 ≠ 1`;
2. At `ξ = (1 + 3 * η.val : ZMod (3^(m+1)))` (`η : ZMod (3^m)`),
   `normDft3 (m + 1) (fejerPsi m H) (-ξ) = ((H : ℂ)^2)⁻¹ * (dft3 m g_H (-η))^2`,
   where `g_H u = fejerBox m H u * e3 (m + 1) (-(u.val : ZMod (3^(m+1))))`. -/
private theorem normDft3_fejerPsi_eval {m H : ℕ} (h2H : 2 * H ≤ 3 ^ m) (ξ : ZMod (3 ^ (m + 1))) :
    normDft3 (m + 1) (fejerPsi m H) (-ξ) =
      if ξ.val % 3 = 1 then
        (((H : ℂ) ^ 2)⁻¹) *
          (dft3 m (fun u : ZMod (3 ^ m) =>
              fejerBox m H u * e3 (m + 1) (-((u.val : ℕ) : ZMod (3 ^ (m + 1)))))
            (-(((ξ.val / 3 : ℕ) : ZMod (3 ^ m))))) ^ 2
      else 0 := by
  have hP : 0 < 3 ^ m := Nat.pow_pos (by decide)
  unfold normDft3 dft3
  rw [← Equiv.sum_comp (zmodFiberEquiv3 m), Fintype.sum_prod_type]
  -- Factor every summand `(a, d)` into an `a`-factor times a `d`-character!
  have hsplit : ∀ (a : ZMod (3 ^ m)) (d : Fin 3),
      fejerPsi m H (zmodFiberEquiv3 m (a, d)) * e3 (m + 1) ((-ξ) * zmodFiberEquiv3 m (a, d)) =
        (((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
          e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1))))) *
        e3 (m + 1) ((((1 + 2 * ξ.val) * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
    intro a d
    have hval := zmodFiberEquiv3_val m a d
    have hmod : (zmodFiberEquiv3 m (a, d)).val % 3 ^ m = a.val := by
      rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt a)]
    have hdiv : (zmodFiberEquiv3 m (a, d)).val / 3 ^ m = d.val := by
      rw [hval, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
    have hpsi : fejerPsi m H (zmodFiberEquiv3 m (a, d)) =
        ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
          e3 (m + 1) (((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
      unfold fejerPsi; rw [hmod, hdiv, ZMod.natCast_zmod_val]
    have hz : zmodFiberEquiv3 m (a, d) =
        ((a.val : ℕ) : ZMod (3 ^ (m + 1))) + ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      change ((a.val + d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = _; push_cast; rfl
    have htop_eq :
        ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
          (-ξ) * ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        (((1 + 2 * ξ.val) * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      have h3m_zero : ((3 * (ξ.val * d.val * 3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        refine (ZMod.natCast_eq_zero_iff _ _).mpr ⟨ξ.val * d.val, ?_⟩
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        calc 3 * (ξ.val * d.val * 3 ^ m) = (3 * 3 ^ m) * (ξ.val * d.val) := by ring
          _ = 3 ^ (m + 1) * (ξ.val * d.val) := by rw [← hpow]
      have hξ_eq : ((ξ.val : ℕ) : ZMod (3 ^ (m + 1))) = ξ := ZMod.natCast_zmod_val ξ
      have hadd0 : (((1 + 2 * ξ.val) * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
          ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) -
          ((ξ.val : ℕ) : ZMod (3 ^ (m + 1))) * ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) +
          ((3 * (ξ.val * d.val * 3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; ring
      rw [hadd0, h3m_zero, add_zero, hξ_eq]; ring
    rw [hpsi, hz, mul_add, e3_add]
    have hcomb : e3 (m + 1) (((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) *
        (e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) *
          e3 (m + 1) ((-ξ) * ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) =
        e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) *
          e3 (m + 1) ((((1 + 2 * ξ.val) * d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
      rw [← htop_eq, e3_add]; ring
    calc ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
            e3 (m + 1) (((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) *
            (e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) *
              e3 (m + 1) ((-ξ) * ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))))
        = ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
            (e3 (m + 1) (((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) *
              (e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) *
                e3 (m + 1) ((-ξ) * ((d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))))) := by ring
      _ = _ := by rw [hcomb]; ring
  simp_rw [hsplit, ← Finset.mul_sum, sum_fin3_e3_top]
  have hmod_iff : (1 + 2 * ξ.val) % 3 = 0 ↔ ξ.val % 3 = 1 := by omega
  by_cases hξ1 : ξ.val % 3 = 1
  · have hmod0 : (1 + 2 * ξ.val) % 3 = 0 := hmod_iff.mpr hξ1
    simp only [hξ1, hmod0, ↓reduceIte]
    rw [← Finset.sum_mul]
    have hpow : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      exact_mod_cast this
    have hne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hcancel :
        ((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
          ((∑ a : ZMod (3 ^ m), ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
              e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1))))) * 3) =
        ∑ a : ZMod (3 ^ m), fejerTri m H a *
          e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) := by
      have hpull : ∑ a : ZMod (3 ^ m), ((3 ^ m : ℕ) : ℂ) * fejerTri m H a *
            e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) =
          ((3 ^ m : ℕ) : ℂ) * ∑ a : ZMod (3 ^ m), fejerTri m H a *
            e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, hpow]; field_simp [hne]
    rw [hcancel]
    -- Now expand `fejerTri m H a` and factor the convolution sum into a square!
    unfold fejerTri
    have hpull_H :
        ∑ a : ZMod (3 ^ m),
          (((H : ℂ) ^ 2)⁻¹ * ∑ u : ZMod (3 ^ m), fejerBox m H u * fejerBox m H (a - u)) *
            e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) =
        (((H : ℂ) ^ 2)⁻¹) *
          ∑ u : ZMod (3 ^ m), ∑ v : ZMod (3 ^ m),
            fejerBox m H u * fejerBox m H v *
              e3 (m + 1) ((-ξ) * (((u + v).val : ℕ) : ZMod (3 ^ (m + 1)))) := by
      have h1 : ∀ a : ZMod (3 ^ m),
          (((H : ℂ) ^ 2)⁻¹ * ∑ u : ZMod (3 ^ m), fejerBox m H u * fejerBox m H (a - u)) *
            e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) =
          (((H : ℂ) ^ 2)⁻¹) * ∑ u : ZMod (3 ^ m),
            fejerBox m H u * fejerBox m H (a - u) *
              e3 (m + 1) ((-ξ) * ((a.val : ℕ) : ZMod (3 ^ (m + 1)))) := by
        intro a; rw [mul_assoc, Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun a => ?_
      simp [Equiv.subRight_apply]
    rw [hpull_H]
    congr 1
    -- For every `(u, v)` with `u.val < H, v.val < H`, `(u + v).val = u.val + v.val` (no wrap mod `3^m`!):
    have hterm_uv : ∀ u v : ZMod (3 ^ m),
        fejerBox m H u * fejerBox m H v *
          e3 (m + 1) ((-ξ) * (((u + v).val : ℕ) : ZMod (3 ^ (m + 1)))) =
        (fejerBox m H u * e3 (m + 1) ((-ξ) * ((u.val : ℕ) : ZMod (3 ^ (m + 1))))) *
        (fejerBox m H v * e3 (m + 1) ((-ξ) * ((v.val : ℕ) : ZMod (3 ^ (m + 1))))) := by
      intro u v
      unfold fejerBox
      by_cases hu : u.val < H
      · by_cases hv : v.val < H
        · simp only [hu, hv, ↓reduceIte, one_mul]
          have hno_wrap : (u + v).val = u.val + v.val := by
            have hcast : ((u.val + v.val : ℕ) : ZMod (3 ^ m)) = u + v := by
              push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hno_wrap]
          have hadd : ((u.val + v.val : ℕ) : ZMod (3 ^ (m + 1))) =
              ((u.val : ℕ) : ZMod (3 ^ (m + 1))) + ((v.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; rfl
          rw [hadd, mul_add, e3_add]
        · simp [hu, hv]
      · simp [hu]
    simp_rw [hterm_uv, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    congr 1
    -- Finally rewrite `e3 (m + 1) ((-ξ) * u.val)` using `ξ = 1 + 3 * (ξ.val / 3)`:
    refine Finset.sum_congr rfl fun u _ => ?_
    have hξ_decomp : ξ = 1 + 3 * ((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hdiv := Nat.div_add_mod ξ.val 3
      rw [hξ1] at hdiv
      have hnat : ξ.val = 1 + 3 * (ξ.val / 3) := by omega
      have hcast : ((ξ.val : ℕ) : ZMod (3 ^ (m + 1))) =
          ((1 + 3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) := congrArg Nat.cast hnat
      rw [ZMod.natCast_zmod_val] at hcast
      push_cast at hcast
      exact hcast
    have he3_eq :
        e3 (m + 1) ((-ξ) * ((u.val : ℕ) : ZMod (3 ^ (m + 1)))) =
        e3 (m + 1) (-((u.val : ℕ) : ZMod (3 ^ (m + 1)))) *
          e3 m (-((ξ.val / 3 : ℕ) : ZMod (3 ^ m)) * u) := by
      have hlin : (-ξ) * ((u.val : ℕ) : ZMod (3 ^ (m + 1))) =
          -((u.val : ℕ) : ZMod (3 ^ (m + 1))) +
          3 * (-((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) * ((u.val : ℕ) : ZMod (3 ^ (m + 1)))) := by
        conv_lhs => rw [hξ_decomp]
        ring
      rw [hlin, e3_add, e3_three_mul]
      congr 2
      have hproj : projThree m
          (-((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) * ((u.val : ℕ) : ZMod (3 ^ (m + 1)))) =
          -((ξ.val / 3 : ℕ) : ZMod (3 ^ m)) * u := by
        rw [map_mul, map_neg, map_natCast, map_natCast, ZMod.natCast_zmod_val]
      exact hproj
    rw [he3_eq]; ring
  · have hmod_ne : ¬ ((1 + 2 * ξ.val) % 3 = 0) := fun h => hξ1 (hmod_iff.mp h)
    simp only [hξ1, hmod_ne, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- **Exact Fejér Fourier `L^1` Norm (`fejer_l1_normDft3`)** via `dft3_plancherel m`:
for `1 ≤ H` and `2 * H ≤ 3^m`,
`∑ ξ : ZMod (3^(m + 1)), ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ = 3^m / H`! -/
theorem fejer_l1_normDft3 {m H : ℕ} (hH1 : 1 ≤ H) (h2H : 2 * H ≤ 3 ^ m) :
    ∑ ξ : ZMod (3 ^ (m + 1)), ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ =
      ((3 ^ m : ℕ) : ℝ) / (H : ℝ) := by
  let g_H : ZMod (3 ^ m) → ℂ :=
    fun u => fejerBox m H u * e3 (m + 1) (-((u.val : ℕ) : ZMod (3 ^ (m + 1))))
  have hterm : ∀ ξ : ZMod (3 ^ (m + 1)),
      ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ =
        if ξ.val % 3 = 1 then
          ((H : ℝ) ^ 2)⁻¹ * ‖dft3 m g_H (-(((ξ.val / 3 : ℕ) : ZMod (3 ^ m))))‖ ^ 2
        else 0 := by
    intro ξ
    rw [normDft3_fejerPsi_eval h2H ξ]
    split_ifs
    · rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow]
    · exact norm_zero
  simp_rw [hterm]
  -- Reindex `ξ` with `ξ.val % 3 = 1` by `η : ZMod (3^m)` via `ξ = (1 + 3 * η.val : ZMod (3^(m+1)))`:
  let S1 : Finset (ZMod (3 ^ (m + 1))) := Finset.univ.filter (fun ξ => ξ.val % 3 = 1)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsum_eq : ∑ ξ ∈ S1, ((H : ℝ) ^ 2)⁻¹ * ‖dft3 m g_H (-(((ξ.val / 3 : ℕ) : ZMod (3 ^ m))))‖ ^ 2 =
      ((H : ℝ) ^ 2)⁻¹ * ∑ η : ZMod (3 ^ m), ‖dft3 m g_H (-η)‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun ξ _ => ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      have h1 : ξ₁.val % 3 = 1 := (Finset.mem_filter.mp hξ₁).2
      have h2 : ξ₂.val % 3 = 1 := (Finset.mem_filter.mp hξ₂).2
      have hlt1 : ξ₁.val / 3 < 3 ^ m :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt ξ₁) (pow_succ' 3 m))
      have hlt2 : ξ₂.val / 3 < 3 ^ m :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt ξ₂) (pow_succ' 3 m))
      have hv : ξ₁.val / 3 = ξ₂.val / 3 := by
        have hv1 := congrArg ZMod.val heq
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv1
      have hval_eq : ξ₁.val = ξ₂.val := by
        have d1 := Nat.div_add_mod ξ₁.val 3
        have d2 := Nat.div_add_mod ξ₂.val 3
        omega
      rw [← ZMod.natCast_zmod_val ξ₁, ← ZMod.natCast_zmod_val ξ₂, hval_eq]
    · intro η _
      have hlt : 1 + 3 * η.val < 3 ^ (m + 1) := by
        have h1 : η.val + 1 ≤ 3 ^ m := ZMod.val_lt η
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have hmul : 3 * (η.val + 1) ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 h1
        rw [Nat.mul_succ] at hmul; omega
      refine ⟨((1 + 3 * η.val : ℕ) : ZMod (3 ^ (m + 1))), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hdiv : (1 + 3 * η.val) / 3 = η.val := by omega
        rw [hdiv, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  change ∑ ξ ∈ S1, _ = _
  rw [hsum_eq]
  have hneg_sum : ∑ η : ZMod (3 ^ m), ‖dft3 m g_H (-η)‖ ^ 2 =
      ∑ η : ZMod (3 ^ m), ‖dft3 m g_H η‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg (ZMod (3 ^ m))) _ _ (fun _ => rfl)
  rw [hneg_sum, dft3_plancherel m g_H]
  have hg_l2 : ∑ u : ZMod (3 ^ m), ‖g_H u‖ ^ 2 = (H : ℝ) := by
    have hnorm_u : ∀ u : ZMod (3 ^ m), ‖g_H u‖ ^ 2 = if u.val < H then (1 : ℝ) else 0 := by
      intro u
      dsimp only [g_H, fejerBox]
      rw [norm_mul, e3_norm, mul_one]
      split_ifs <;> norm_num
    simp_rw [hnorm_u, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun u : ZMod (3 ^ m) => u.val < H)).card = H := by
      have hbij : (Finset.univ.filter (fun u : ZMod (3 ^ m) => u.val < H)).card =
          (Finset.range H).card := by
        refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h
          rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂, h]
        · intro k hk
          have hkH : k < H := Finset.mem_range.mp hk
          have hk3 : k < 3 ^ m := by omega
          refine ⟨(k : ZMod (3 ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk3]; exact hkH
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk3]
      rwa [Finset.card_range] at hbij
    rw [hcard]
  rw [hg_l2]
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hH_ne]

/-- **Persistent `Θ_L(1)` Primitive Fourier Spike Theorem (`barrier10_fourier_spike_lower_bound`)**:
for EVERY `j ≥ 1`, `1 ≤ L ≤ R`, `ε ≥ 0`, and discrete Fejér width `1 ≤ H` with
`2^L * (2 * H) ≤ 3^(j - 1)`, there exists a primitive frequency `ξ : ZMod (3^j)`
(`ξ.val % 3 = 1`, hence `¬ ((3 : ZMod (3^j)) ∣ ξ)`) satisfying BOTH:
1. `(H : ℝ) / (3^(j - 1) : ℝ) ≤ ‖normDft3 j (cobVecZMod L R j) ξ‖`, AND
2. `ε * ((H : ℝ) / (3^(j - 1) : ℝ)) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖`! -/
theorem barrier10_fourier_spike_lower_bound {L R j H : ℕ} {ε : ℝ}
    (hj : 1 ≤ j) (hLR : L ≤ R) (hH1 : 1 ≤ H) (h2H : 2 ^ L * (2 * H) ≤ 3 ^ (j - 1))
    (hε : 0 ≤ ε) :
    ∃ ξ : ZMod (3 ^ j),
      ξ.val % 3 = 1 ∧
      ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
      (H : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ) ≤ ‖normDft3 j (cobVecZMod L R j) ξ‖ ∧
      ε * ((H : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_sub_one] at h2H ⊢
  have h2H_le : 2 * H ≤ 3 ^ m := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 2 * H ≤ 2 ^ L * (2 * H) := Nat.le_mul_of_pos_left _ h1
    omega
  set S1 : Finset (ZMod (3 ^ (m + 1))) := Finset.univ.filter (fun ξ => ξ.val % 3 = 1)
  have hS1_ne : S1.Nonempty := by
    refine ⟨((1 : ℕ) : ZMod (3 ^ (m + 1))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlt : 1 < 3 ^ (m + 1) := by
      have : 1 ≤ 3 ^ m := Nat.pow_pos (by decide)
      rw [pow_succ']; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ :=
    Finset.exists_max_image S1 (fun ξ => ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ‖) hS1_ne
  have hξ₀_mod1 : ξ₀.val % 3 = 1 := (Finset.mem_filter.mp hξ₀_mem).2
  have hprim := not_three_dvd_of_val_mod_three_eq_one hξ₀_mod1
  -- Parseval + triangle inequality + `fejer_l1_normDft3`:
  have hinner := fejer_inner_cobVec hLR hH1 h2H
  have hpars := normDft3_parseval (m + 1) (cobVecZMod L R (m + 1)) (fejerPsi m H)
  have h1_le :
      (1 : ℝ) ≤ ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ *
        ∑ ξ : ZMod (3 ^ (m + 1)), ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ := by
    have hnorm1 : (1 : ℝ) =
        ‖∑ ξ : ZMod (3 ^ (m + 1)),
          normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ *
            normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ := by
      rw [← hpars, hinner]; norm_num
    rw [hnorm1]
    calc ‖∑ ξ : ZMod (3 ^ (m + 1)),
            normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ *
              normDft3 (m + 1) (fejerPsi m H) (-ξ)‖
        ≤ ∑ ξ : ZMod (3 ^ (m + 1)),
            ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ *
              normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ := norm_sum_le _ _
      _ = ∑ ξ : ZMod (3 ^ (m + 1)),
            ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ‖ *
              ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ := by
          refine Finset.sum_congr rfl fun ξ _ => norm_mul _ _
      _ ≤ ∑ ξ : ZMod (3 ^ (m + 1)),
            ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ *
              ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          by_cases hξ1 : ξ.val % 3 = 1
          · exact mul_le_mul_of_nonneg_right
              (hξ₀_max ξ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ1⟩)) (norm_nonneg _)
          · have hz : normDft3 (m + 1) (fejerPsi m H) (-ξ) = 0 := by
              rw [normDft3_fejerPsi_eval h2H_le ξ]; simp only [hξ1, ↓reduceIte]
            rw [hz, norm_zero, mul_zero, mul_zero]
      _ = ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ *
            ∑ ξ : ZMod (3 ^ (m + 1)), ‖normDft3 (m + 1) (fejerPsi m H) (-ξ)‖ :=
          (Finset.mul_sum _ _ _).symm
  rw [fejer_l1_normDft3 hH1 h2H_le] at h1_le
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hspike_vec : (H : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤
      ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ := by
    rw [div_le_iff₀ h3m_pos]
    have hmul := mul_le_mul_of_nonneg_right h1_le hH_pos.le
    have hsimp : ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ *
        (((3 ^ m : ℕ) : ℝ) / (H : ℝ)) * (H : ℝ) =
        ‖normDft3 (m + 1) (cobVecZMod L R (m + 1)) ξ₀‖ * ((3 ^ m : ℕ) : ℝ) := by
      field_simp [hH_pos.ne']
    linarith only [hmul, hsimp]
  have hspike_mult : ε * ((H : ℝ) / ((3 ^ m : ℕ) : ℝ)) ≤
      ‖normDft3 (m + 1) (cobMultZMod ε L R (m + 1)) ξ₀‖ := by
    rw [normDft3_cobMultZMod_of_ne_zero hprim.2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hspike_vec hε
  exact ⟨ξ₀, hξ₀_mod1, hprim.1, hspike_vec, hspike_mult⟩

/-- **Scale-Uniform `≥ ε / 2^(L + 2)` Primitive Fourier Spike (`TaoProp117` Non-Decay Contrast)**:
for EVERY `1 ≤ L ≤ R`, EVERY `ε > 0`, and EVERY deep scale `j` with `2^(L + 2) ≤ 3^(j - 1)`:
1. There exists a primitive frequency `ξ : ZMod (3^j)` (`¬ (3 ∣ ξ)`) with
   `ε / 2^(L + 2) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖` (strictly positive constant independent
   of `j`!).
2. Consequently, `cobMultZMod ε L R j` VIOLATES EVERY superpolynomial/polynomial decay bound
   `‖f̂(ξ)‖ ≤ C * j^(-A)` (`A ≥ 1`), in sharp structural contrast with `tao_prop_117` for the
   true Syracuse measure `syrCharFun`! -/
theorem barrier10_violates_taoProp117_decay {L R : ℕ} {ε : ℝ}
    (hLR : L ≤ R) (hε : 0 < ε) :
    (∀ j : ℕ, 1 ≤ j → 2 ^ (L + 2) ≤ 3 ^ (j - 1) →
      ∃ ξ : ZMod (3 ^ j), ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
        ε / (2 : ℝ) ^ (L + 2) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖) ∧
    (∀ A : ℕ, 1 ≤ A → ¬ ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ ξ : ZMod (3 ^ j),
        ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) →
          ‖normDft3 j (cobMultZMod ε L R j) ξ‖ ≤ C * (j : ℝ) ^ (-(A : ℝ))) := by
  have hunif : ∀ j : ℕ, 1 ≤ j → 2 ^ (L + 2) ≤ 3 ^ (j - 1) →
      ∃ ξ : ZMod (3 ^ j), ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
        ε / (2 : ℝ) ^ (L + 2) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖ := by
    intro j hj hlarge
    set H : ℕ := 3 ^ (j - 1) / 2 ^ (L + 1)
    have h2L1_pos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
    have hH2 : 2 ≤ H := by
      dsimp only [H]
      rw [Nat.le_div_iff_mul_le h2L1_pos]
      have : 2 * 2 ^ (L + 1) = 2 ^ (L + 2) := by rw [pow_succ']; ring
      omega
    have h2H_le : 2 ^ L * (2 * H) ≤ 3 ^ (j - 1) := by
      have h1 : 2 ^ L * (2 * H) = 2 ^ (L + 1) * H := by rw [pow_succ]; ring
      rw [h1]
      exact Nat.mul_div_le (3 ^ (j - 1)) (2 ^ (L + 1))
    obtain ⟨ξ, _, hprim, _, hmult⟩ :=
      barrier10_fourier_spike_lower_bound hj hLR (by omega : 1 ≤ H) h2H_le hε.le
    have hH_lb : (1 : ℝ) / (2 : ℝ) ^ (L + 2) ≤ (H : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ) := by
      have h3_pos : (0 : ℝ) < ((3 ^ (j - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      have h2L2_pos : (0 : ℝ) < (2 : ℝ) ^ (L + 2) := by positivity
      rw [div_le_div_iff₀ h2L2_pos h3_pos, one_mul]
      have hdiv_lt : 3 ^ (j - 1) < (H + 1) * 2 ^ (L + 1) := by
        have hrem := Nat.div_add_mod (3 ^ (j - 1)) (2 ^ (L + 1))
        have hmod := Nat.mod_lt (3 ^ (j - 1)) h2L1_pos
        dsimp only [H]
        rw [Nat.succ_mul, mul_comm (3 ^ (j - 1) / 2 ^ (L + 1)) (2 ^ (L + 1))]
        omega
      have hnat_le : 3 ^ (j - 1) ≤ H * 2 ^ (L + 2) := by
        have h1 : (H + 1) * 2 ^ (L + 1) ≤ (2 * H) * 2 ^ (L + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * H) * 2 ^ (L + 1) = H * 2 ^ (L + 2) := by rw [pow_succ]; ring
        omega
      have hcast : ((3 ^ (j - 1) : ℕ) : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ (L + 2) := by
        exact_mod_cast hnat_le
      linarith only [hcast]
    refine ⟨ξ, hprim, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hH_lb hε.le
    have hrew : ε * (1 / (2 : ℝ) ^ (L + 2)) = ε / (2 : ℝ) ^ (L + 2) := by ring
    linarith only [hmul, hrew, hmult]
  refine ⟨hunif, ?_⟩
  intro A hA
  rintro ⟨C, hbound⟩
  set δ : ℝ := ε / (2 : ℝ) ^ (L + 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / δ)
  set j : ℕ := max (max (2 ^ (L + 2) + 1) (N + 1)) 1
  have hj1 : 1 ≤ j := le_max_right _ _
  have hj_large : 2 ^ (L + 2) ≤ 3 ^ (j - 1) := by
    have h1 : 2 ^ (L + 2) ≤ j - 1 := by omega
    have h2 : 2 ^ (L + 2) < 3 ^ (2 ^ (L + 2)) := Nat.lt_pow_self (by decide : 1 < 3)
    have h3 : 3 ^ (2 ^ (L + 2)) ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by decide) h1
    omega
  obtain ⟨ξ, hprim, hlb⟩ := hunif j hj1 hj_large
  have hub := hbound j hj1 ξ hprim
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
  have hj_rpow_le : (j : ℝ) ^ (-(A : ℝ)) ≤ (j : ℝ)⁻¹ := by
    have h1 : (j : ℝ) ^ (-(A : ℝ)) ≤ (j : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hj_ge1 (by
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA
        linarith only [hA1])
    rwa [Real.rpow_neg_one] at h1
  have hC_le : C * (j : ℝ) ^ (-(A : ℝ)) ≤ max C 0 / (j : ℝ) := by
    have h1 : C * (j : ℝ) ^ (-(A : ℝ)) ≤ max C 0 * (j : ℝ) ^ (-(A : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hj_pos.le _)
    have h2 : max C 0 * (j : ℝ) ^ (-(A : ℝ)) ≤ max C 0 * (j : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hj_rpow_le (le_max_right C 0)
    rw [div_eq_mul_inv]
    linarith only [h1, h2]
  have hj_gt : max C 0 / δ < (j : ℝ) := by
    have hNj : (N : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : N < j)
    linarith only [hN, hNj]
  have hlt : max C 0 / (j : ℝ) < δ := by
    rw [div_lt_iff₀ hδ_pos] at hj_gt
    rw [div_lt_iff₀ hj_pos]
    linarith only [hj_gt]
  linarith only [hlb, hub, hC_le, hlt]

/-! ### Master Capstone: Complete Wall-1 Barriers 9 & 10 Architecture -/

/-- **Master Capstone (`wall1_barriers_9_10_master`)**:
bundles all four unconditional Wall-1 Barriers 9 & 10 theorems proved in this module into a
single master statement (completing the 10-barrier Wall-1 obstruction architecture):
1. **Barrier 9 (`Aff(ℤ_3)` Amenability / `L^2(1^⊥)` Spectral-Gap Refutation)**:
   every finite nonnegative affine-permutation operator `S` (`c_r ≥ 0`, `B_r < 2^{v_r}`, `Z > 0`)
   has ZERO uniform `L^2(1^⊥)` spectral gap below `Z`.
2. **Barrier 10 (All-`m`, All-`q` Pure Harnack-Cone Refutation for Full `K_2^m`)**:
   for every Harnack cone `0 < c_min < 1 < c_max`, every `m ≥ 1`, and every `q > 0`,
   NO Foster–Lyapunov drift `E[(K_2^m f)^(-q)] ≤ θ E[f^(-q)] + B` holds for any
   `θ < Z_{m+1}(-q)` (with `1 < Z_{m+1}(-q)` strictly).
3. **Persistent `Θ_L(1)` Primitive Fourier Spike (Fejér Witness)**:
   for every `1 ≤ L ≤ R` and `ε > 0`, the Barrier-10 multiplier `cobMultZMod ε L R j` exhibits a
   scale-uniform `≥ ε / 2^(L + 2)` primitive Fourier mode (`¬ (3 ∣ ξ)`) on every deep scale
   `2^(L + 2) ≤ 3^(j - 1)`, violating every polynomial decay bound `O(j^{-A})` (`A ≥ 1`).
4. **Sharp Structural Contrast with Tao's Syracuse Measure (`TaoProp117`)**:
   the true Syracuse characteristic function `syrCharFun` unconditionally satisfies
   superpolynomial decay `‖syrCharFun m ξ‖ ≤ C_A * m^(-A)` for ALL `A : ℕ` (`tao_prop_117`),
   pinpointing the exact harmonic-analytic obstruction (spectral/Fourier regularity) missing
   from pure Harnack cones and `Aff(ℤ_3)`-invariant `L^2(1^⊥)` methods! -/
theorem wall1_barriers_9_10_master :
    (∀ {m : ℕ} (c : Fin m → ℝ) (v B : Fin m → ℕ),
      (∀ r, 0 ≤ c r) → (∀ r, B r < 2 ^ (v r)) → 0 < ∑ r : Fin m, c r →
        (¬ ∃ θ : ℝ, θ < ∑ r : Fin m, c r ∧
            ∀ j, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ, taoHaarAvg w = 0 →
              taoHaarAvg (fun x => w x * affineOp j c v B w x) ≤
                θ * taoHaarAvg (fun x => (w x) ^ 2)) ∧
        (¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < ∑ r : Fin m, c r ∧
            ∀ j, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ, taoHaarAvg w = 0 →
              taoHaarAvg (fun x => (affineOp j c v B w x) ^ 2) ≤
                ρ ^ 2 * taoHaarAvg (fun x => (w x) ^ 2))) ∧
    (∀ {c_min c_max q : ℝ} {m : ℕ},
      0 < c_min → c_min < 1 → 1 < c_max → 1 ≤ m → 0 < q →
        1 < taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) ∧
        ¬ ∃ θ B : ℝ,
            θ < taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) ∧
            ∀ (n : ℕ) (f : Fin (3 ^ n) → ℝ), InHarnackCone c_min c_max f →
              taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) ≤
                θ * taoHaarAvg (fun x => (f x) ^ (-q)) + B) ∧
    (∀ {L R : ℕ} {ε : ℝ}, L ≤ R → 0 < ε →
      (∀ j : ℕ, 1 ≤ j → 2 ^ (L + 2) ≤ 3 ^ (j - 1) →
        ∃ ξ : ZMod (3 ^ j), ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
          ε / (2 : ℝ) ^ (L + 2) ≤ ‖normDft3 j (cobMultZMod ε L R j) ξ‖) ∧
      (∀ A : ℕ, 1 ≤ A → ¬ ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ ξ : ZMod (3 ^ j),
          ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) →
            ‖normDft3 j (cobMultZMod ε L R j) ξ‖ ≤ C * (j : ℝ) ^ (-(A : ℝ)))) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))) :=
  ⟨fun c v B hc hB hZ => barrier9_refutes_l2_perp_spectral_gap c v B hc hB hZ,
   fun hc0 hclo hchi hm hq =>
     ⟨taoDensity_neg_moment_gt_one hm hq,
      barrier10_refutes_harnack_foster_lyapunov hc0 hclo hchi hm hq⟩,
   fun hLR hε => barrier10_violates_taoProp117_decay hLR hε,
   tao_prop_117⟩

end FejerFourierSpikeAndMaster

end
