module

public import Collatz.Wall1AmenabilityAndCoboundaryBarriers
public import Collatz.Wall1SobolevAndSpectralGap
public import Collatz.TaoFourier
public import Collatz.KrasikovTaoDuality
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall-1 Barrier 11 (`ℋ ∩ L^∞ ∩ TaoProp117` Non-Contraction), Exact `K_2` Renewal Factorization,
# and the 2-Line Global AM-GM Hellinger–Parseval Wall-1 Closure Theorem

Extending `Collatz.Wall1AmenabilityAndCoboundaryBarriers` and `Collatz.Wall1SobolevAndSpectralGap`,
this module establishes both the sharpest static Wall-1 obstruction yet and the sharpest positive
dynamical closure criterion, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums/products, and default compiler limits:

1. **Part 1 — Post-`0^L` Twisted Dyadic `𝔽_3` Coboundary & 10-Line Riesz-Product Exponential `3`-Adic Fourier Decay**:
   - Pure-`ℕ` post-`0^L` sign-twisted shift
     `twistedShift L W R Np a := (-1)^(τ(a) - 1) * (dyadQuot Np τ(a) a + ∑_{i < W} dyadBit Np a (τ(a) + i + 1))`
     and `1^⊥` vector `twistedVec L W R j ∈ {-2, +1}`.
   - Exact `B_max`-free branch lock (`twistedVec_affine_lock`) on `twistedGoodSet L W R V_max Np`,
     and exact bad-set density bound (`twistedBadSet_card_le`).
   - Elementary 2-step Riesz-product bound (`riesz_two_step_cos_bound`):
     `∀ t : ℝ, |Real.cos (Real.pi * (1 / 3 + t)) * Real.cos (Real.pi * (1 / 3 + 2 * t))| ≤ 9 / 10`.
   - Exact 2-regime exponential `3`-adic Fourier decay (`normDft3_twistedVec_bound`) for all primitive `3 ∤ ξ`:
     `‖normDft3 j (twistedVecZMod L W R j) ξ‖ ≤ (9/10)^(W / 2) + (1 - 2^(-L))^(R / L) + 2^(-K₀) + 12 * 2^(R + W + K₀) / 3^(j - 1)`.
2. **Part 2 — Wall-1 Barrier 11 (`ℋ(c_min, c_max) ∩ {‖f‖_∞ ≤ 1 + δ} ∩ TaoProp117` Fails to Contract `K_2^m`)**:
   - Multi-scale cold-frozen `3`-adic Harnack martingale `coldFrozenStack` applying `M_{j_r}^*`
     exclusively on `{f_{r-1} ≤ 1}` along a linear-in-`R₀` scale ladder `j_r = (6 D)^r * (6 R₀)`.
   - Proves all five properties simultaneously: exact `InHarnackCone c_min c_max`, uniform `L^∞` bound
     `‖f‖_∞ ≤ 1 + δ` (and mean `1`), full `TaoProp117` superpolynomial Fourier decay `≤ n^(-A)` for
     all `A > 0`, cold-tail blowup `E[f^(-q)] ≥ M` via 2-line optional stopping, and full `K_2^m`
     non-contraction `E[(K_2^m f)^(-q)] ≥ (1 - η) * Z_{m+1}(-q) * E[f^(-q)]` for all `m ≥ 1, q > 0`.
3. **Part 3 — Exact Renewal Factorization of `K_2` & Zero-Loss Fixed-Point Convexity**:
   - Exact outer weight `h2Weight = (8/7, 2/7, 11/7)` (`taoDensity_two_eq_h2Weight`), renewal operator
     `taoRenewalOp f = taoK2Step f / h2Weight`, and 2-term mixture `taoMix0 f y = (2/3) f y + (1/3) f (2y + 1)`.
   - Exact residue identities `(R f)(3q + 1) = (R f)(φ(3q + 1))` (`E_1[(R f)^(-q)] = E_0[(R f)^(-q)]`),
     `(R f)(3q) = (63/64) M_0(4q) + (1/64) (R f)(φ^3(3q))`, and
     `(R f)(3q + 2) = (21/22) f(2q + 1) + (1/22) (R f)(φ^2(3q + 2))`.
   - Zero-loss fixed-point convexity: `E[(K_2 f)^(-q)] ≤ w01(q) E[M_0(f)^(-q)] + w2(q) E[f^(-q)]`.
4. **Part 4 — 2-Line Global AM-GM Hellinger–Parseval Wall-1 Closure Theorem & `y mod 3`-Split Upgrade**:
   - 2-line global AM-GM Hellinger-deficit inequality for all `p ∈ [1/2, 1], q > 0, u, v > 0`.
   - Exact `T_{2y+1}` correlation `ρ_⊥(f, q)`, exact multiplicative Dirichlet Parseval identity on
     `u = y + 1 ∈ (ℤ/3^n ℤ)^×`, exact global Foster–Lyapunov inequality, sharp `q = 1` threshold
     `ρ_crit(1) = 239 / 770` vs Barrier-11 escape limit `52 / 63`, exact `y mod 3`-split upgrade on
     stripped `r_k = R h_{k-1}` (`ρ_crit^(r)(1) = 1037 / 1694 > 61 / 100`, `ρ_crit^(r)(2) = 80849 / 367598 > 21 / 100`),
     and unconditional Wall-1 closure theorems.
5. **Part 5 — Master Capstone**: `wall1_barrier11_and_hellinger_closure_master`.
-/

@[expose] public section

/-!
===============================================================================
PART 1: POST-`0^L` TWISTED DYADIC `𝔽_3` COBOUNDARY & RIESZ-PRODUCT FOURIER DECAY
===============================================================================
-/

section TwistedCoboundaryAndRieszDecay

/-! ### Pure-`ℕ` Post-`0^L` Sign-Twisted Coboundary Definitions -/

/-- The `i`-th dyadic bit (`i ≥ 1`) of `a / Np`: equals `1` if `2 * dyadRem Np (i - 1) a ≥ Np`,
else `0`. -/
def dyadBit (Np a i : ℕ) : ℕ :=
  if Np ≤ 2 * dyadRem Np (i - 1) a then 1 else 0

/-- Sum of the `W` dyadic bits immediately following step `τ`:
`∑_{i = 0}^{W - 1} dyadBit Np a (τ + i + 1)`. -/
def twistBitTotal (W Np τ a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, dyadBit Np a (τ + i + 1)

/-- Pure-`ℕ` sign-twisted post-`0^L` `ZMod 3` coboundary shift:
`s*_{L, W}(a) := (-1)^(τ(a) - 1) * (dyadQuot Np τ(a) a + twistBitTotal W Np τ(a) a)`. -/
def twistedShift (L W R Np a : ℕ) : ZMod 3 :=
  (-1 : ZMod 3) ^ (cobStopTime L R Np a - 1) *
    ((dyadQuot Np (cobStopTime L R Np a) a + twistBitTotal W Np (cobStopTime L R Np a) a : ℕ) : ZMod 3)

/-- Post-`0^L` twisted `1^⊥` test vector `v*_{L, W} : Fin (3^j) → ℝ`:
takes value `-2` on the cold top-trit `d = (twistedShift L W R (3^(j - 1)) a).val` and `+1` on
the remaining two top-trits of each fiber `a < 3^(j - 1)`. -/
def twistedVec (L W R j : ℕ) (x : Fin (3 ^ j)) : ℝ :=
  if x.val / 3 ^ (j - 1) = (twistedShift L W R (3 ^ (j - 1)) (x.val % 3 ^ (j - 1))).val
  then -2 else 1

/-- Complex `ZMod (3^j)` embedding of `twistedVec L W R j`. -/
noncomputable def twistedVecZMod (L W R j : ℕ) (x : ZMod (3 ^ j)) : ℂ :=
  (twistedVec L W R j ⟨x.val, ZMod.val_lt x⟩ : ℂ)

/-- Single-scale twisted Harnack multiplier `M*_{ε, L, W, R, j}(x) := 1 + ε * twistedVec L W R j x`. -/
def twistedMult (ε : ℝ) (L W R j : ℕ) (x : Fin (3 ^ j)) : ℝ :=
  1 + ε * twistedVec L W R j x

/-- The `B_max`-free good fiber set `G_{L, W}`: fibers `a < Np` with `τ(a) ≥ V_max + L`,
`hasZeroBlock L Np a τ(a)`, and carry-freeness through step `τ(a) + W`
(`dyadRem Np (τ(a) + W) a + 2^(τ(a) + W) ≤ Np`). -/
def twistedGoodSet (L W R V_max Np : ℕ) : Finset ℕ :=
  (Finset.range Np).filter fun a =>
    V_max + L ≤ cobStopTime L R Np a ∧
      hasZeroBlock L Np a (cobStopTime L R Np a) ∧
      dyadRem Np (cobStopTime L R Np a + W) a + 2 ^ (cobStopTime L R Np a + W) ≤ Np

/-- Complement bad fiber set `Bad_{L, W} = range Np \ G_{L, W}`. -/
def twistedBadSet (L W R V_max Np : ℕ) : Finset ℕ :=
  (Finset.range Np).filter fun a =>
    ¬ (V_max + L ≤ cobStopTime L R Np a ∧
      hasZeroBlock L Np a (cobStopTime L R Np a) ∧
      dyadRem Np (cobStopTime L R Np a + W) a + 2 ^ (cobStopTime L R Np a + W) ≤ Np)

/-! ### Elementary Fiber Properties of `twistedVec` and `twistedMult` -/

theorem twistedShift_zero_twist (L R Np a : ℕ) :
    twistedShift L 0 R Np a = cobShift L R Np a := by
  unfold twistedShift cobShift twistBitTotal
  simp

theorem twistedVec_mem_values (L W R j : ℕ) (x : Fin (3 ^ j)) :
    twistedVec L W R j x = -2 ∨ twistedVec L W R j x = 1 := by
  unfold twistedVec
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem twistedVec_fiber_sum_zero {L W R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    ∑ d : Fin 3, twistedVec L W R j (fiberEquiv3 hj (a, d)) = 0 := by
  let Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  set s : ℕ := (twistedShift L W R Np a.val).val
  have hs_lt : s < 3 := ZMod.val_lt _
  have hval : ∀ d : Fin 3,
      twistedVec L W R j (fiberEquiv3 hj (a, d)) = if d.val = s then -2 else 1 := by
    intro d
    unfold twistedVec fiberEquiv3
    have hdiv : (a.val + d.val * Np) / Np = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * Np) % Np = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    change (if (a.val + d.val * Np) / Np = (twistedShift L W R Np ((a.val + d.val * Np) % Np)).val
      then -2 else 1) = _
    rw [hdiv, hmod]
  rw [Finset.sum_congr rfl fun d _ => hval d, Fin.sum_univ_three]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs_cases with h | h | h <;> rw [h] <;> norm_num

theorem twistedVec_fiber_sq_sum_six {L W R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    ∑ d : Fin 3, (twistedVec L W R j (fiberEquiv3 hj (a, d))) ^ 2 = 6 := by
  let Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  set s : ℕ := (twistedShift L W R Np a.val).val
  have hs_lt : s < 3 := ZMod.val_lt _
  have hval : ∀ d : Fin 3,
      twistedVec L W R j (fiberEquiv3 hj (a, d)) = if d.val = s then -2 else 1 := by
    intro d
    unfold twistedVec fiberEquiv3
    have hdiv : (a.val + d.val * Np) / Np = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * Np) % Np = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    change (if (a.val + d.val * Np) / Np = (twistedShift L W R Np ((a.val + d.val * Np) % Np)).val
      then -2 else 1) = _
    rw [hdiv, hmod]
  rw [Finset.sum_congr rfl fun d _ => by rw [hval d], Fin.sum_univ_three]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs_cases with h | h | h <;> rw [h] <;> norm_num

theorem taoHaarAvg_twistedVec_eq_zero {L W R j : ℕ} (hj : 1 ≤ j) :
    taoHaarAvg (twistedVec L W R j) = 0 := by
  unfold taoHaarAvg
  rw [← Equiv.sum_comp (fiberEquiv3 hj), Fintype.sum_prod_type]
  simp_rw [twistedVec_fiber_sum_zero hj]
  simp

theorem twistedMult_bounds {ε : ℝ} {L W R j : ℕ} (hε : 0 ≤ ε) (x : Fin (3 ^ j)) :
    1 - 2 * ε ≤ twistedMult ε L W R j x ∧ twistedMult ε L W R j x ≤ 1 + ε := by
  unfold twistedMult
  rcases twistedVec_mem_values L W R j x with h | h <;> rw [h] <;> constructor <;> linarith only [hε]

theorem twistedMult_fiber_avg {ε : ℝ} {L W R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    (1 / 3 : ℝ) * ∑ d : Fin 3, twistedMult ε L W R j (fiberEquiv3 hj (a, d)) = 1 := by
  unfold twistedMult
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, twistedVec_fiber_sum_zero hj a, mul_zero, add_zero]
  norm_num

theorem twistedMult_fiber_rpow_avg {ε q : ℝ} {L W R j : ℕ} (hj : 1 ≤ j) (a : Fin (3 ^ (j - 1))) :
    (1 / 3 : ℝ) * ∑ d : Fin 3, (twistedMult ε L W R j (fiberEquiv3 hj (a, d))) ^ (-q) =
      cobHarnackPsi ε q := by
  let Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  set s : ℕ := (twistedShift L W R Np a.val).val
  have hs_lt : s < 3 := ZMod.val_lt _
  have hval : ∀ d : Fin 3,
      twistedMult ε L W R j (fiberEquiv3 hj (a, d)) =
        if d.val = s then 1 - 2 * ε else 1 + ε := by
    intro d
    unfold twistedMult twistedVec fiberEquiv3
    have hdiv : (a.val + d.val * Np) / Np = d.val := by
      rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (a.val + d.val * Np) % Np = a.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    change 1 + ε * (if (a.val + d.val * Np) / Np =
        (twistedShift L W R Np ((a.val + d.val * Np) % Np)).val then -2 else 1) = _
    rw [hdiv, hmod]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun d _ => by rw [hval d], Fin.sum_univ_three]
  unfold cobHarnackPsi
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs_cases with h | h | h <;> rw [h] <;> norm_num <;> ring

/-! ### Exact `B_max`-Free Branch Locking & Bad-Set Density Bound for `twistedVec` -/

private theorem dyadQuot_succ_eq (Np a r : ℕ) (hNp : 0 < Np) :
    dyadQuot Np (r + 1) a = 2 * dyadQuot Np r a + dyadBit Np a (r + 1) := by
  unfold dyadQuot dyadBit dyadRem
  simp only [Nat.add_sub_cancel]
  have hdiv : Np * (2 ^ r * a / Np) + 2 ^ r * a % Np = 2 ^ r * a := Nat.div_add_mod _ _
  have hrem_lt : 2 ^ r * a % Np < Np := Nat.mod_lt _ hNp
  have h2 : 2 ^ (r + 1) * a = 2 * (2 ^ r * a % Np) + Np * (2 * (2 ^ r * a / Np)) := by
    rw [pow_succ']; linarith only [hdiv]
  rw [h2, Nat.add_mul_div_left _ _ hNp, add_comm]
  congr 1
  split_ifs with hge
  · have hlt : 2 * (2 ^ r * a % Np) < 2 * Np := by omega
    have h1 : 1 ≤ 2 * (2 ^ r * a % Np) / Np := (Nat.le_div_iff_mul_le hNp).mpr (by omega)
    have h2' : 2 * (2 ^ r * a % Np) / Np < 2 := (Nat.div_lt_iff_lt_mul hNp).mpr (by omega)
    omega
  · exact Nat.div_eq_of_lt (by omega)

private theorem shifted_dyad_exact_tw {Np a M v B s : ℕ} (hB : B < 2 ^ v)
    (hM : dyadRem Np M a + 2 ^ M ≤ Np) (hvs : v ≤ s) (hsM : s ≤ M) :
    let a_v := (2 ^ v * a + B) % Np
    let q_v := (2 ^ v * a + B) / Np
    dyadRem Np (s - v) a_v = dyadRem Np s a + 2 ^ (s - v) * B ∧
      dyadQuot Np (s - v) a_v + 2 ^ (s - v) * q_v = dyadQuot Np s a := by
  intro a_v q_v
  have hNp_pos : 0 < Np := lt_of_lt_of_le (Nat.two_pow_pos M) (by omega)
  have hs_le : dyadRem Np s a + 2 ^ s ≤ Np := dyadRem_add_pow_two_le_of_le hM hsM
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

/-- **Exact `ZMod 3` Sign-Twisted Coboundary Shift Identity**:
on `twistedGoodSet L W R V_max Np`, every affine shift `a_v = (2^v * a + B) % Np` (`v ≤ V_max, B < 2^v`)
preserves ALL `W` post-`0^L` twist bits identically and satisfies:
`twistedShift L W R Np a_v = (q_v : ZMod 3) + (-1)^v * twistedShift L W R Np a`! -/
theorem twistedShift_affine_identity {L W R V_max Np a v B : ℕ}
    (hL : 1 ≤ L) (hLR : L ≤ R) (ha : a ∈ twistedGoodSet L W R V_max Np)
    (hv : v ≤ V_max) (hB : B < 2 ^ v) :
    let a_v := (2 ^ v * a + B) % Np
    let q_v := (2 ^ v * a + B) / Np
    cobStopTime L R Np a_v = cobStopTime L R Np a - v ∧
      twistBitTotal W Np (cobStopTime L R Np a - v) a_v = twistBitTotal W Np (cobStopTime L R Np a) a ∧
      twistedShift L W R Np a_v =
        (q_v : ZMod 3) + (-1 : ZMod 3) ^ v * twistedShift L W R Np a := by
  intro a_v q_v
  rcases Finset.mem_filter.mp ha with ⟨ha_r, hτ_ge, hτ_hit, hτW_carry⟩
  set τ := cobStopTime L R Np a
  have hNp_pos : 0 < Np := lt_of_lt_of_le (Nat.two_pow_pos (τ + W)) (by omega)
  have hτ_carry : dyadRem Np τ a + 2 ^ τ ≤ Np :=
    dyadRem_add_pow_two_le_of_le hτW_carry (Nat.le_add_right τ W)
  have ha_cob : a ∈ cobGoodSet L R V_max Np :=
    Finset.mem_filter.mpr ⟨ha_r, hτ_ge, hτ_hit, hτ_carry⟩
  have hcob := cobShift_affine_identity hL hLR ha_cob hv hB
  have hτv_eq : cobStopTime L R Np a_v = τ - v := hcob.1
  have hshift_cob : cobShift L R Np a_v = (q_v : ZMod 3) + (-1 : ZMod 3) ^ v * cobShift L R Np a :=
    hcob.2
  -- Prove exact bit-for-bit equality of all `W` post-`0^L` twist bits:
  have hbits : ∀ i ∈ Finset.range W,
      dyadBit Np a_v (τ - v + i + 1) = dyadBit Np a (τ + i + 1) := by
    intro i hi
    have hiW : i < W := Finset.mem_range.mp hi
    have hq0 := (shifted_dyad_exact_tw hB hτW_carry (s := τ + i) (by omega) (by omega)).2
    have hq1 := (shifted_dyad_exact_tw hB hτW_carry (s := τ + i + 1) (by omega) (by omega)).2
    have hsub0 : τ + i - v = τ - v + i := by omega
    have hsub1 : τ + i + 1 - v = (τ - v + i) + 1 := by omega
    change dyadQuot Np (τ + i - v) a_v + 2 ^ (τ + i - v) * q_v = dyadQuot Np (τ + i) a at hq0
    change dyadQuot Np (τ + i + 1 - v) a_v + 2 ^ (τ + i + 1 - v) * q_v = dyadQuot Np (τ + i + 1) a at hq1
    rw [hsub0] at hq0
    rw [hsub1, pow_succ', mul_assoc] at hq1
    have hd_a := dyadQuot_succ_eq Np a (τ + i) hNp_pos
    have hd_av := dyadQuot_succ_eq Np a_v (τ - v + i) hNp_pos
    omega
  have htwist_eq : twistBitTotal W Np (τ - v) a_v = twistBitTotal W Np τ a :=
    Finset.sum_congr rfl hbits
  refine ⟨hτv_eq, htwist_eq, ?_⟩
  -- Sign-factor propagation `(-1)^(τ - v - 1) = (-1)^v * (-1)^(τ - 1)` in `ZMod 3`:
  have hsq : ((-1 : ZMod 3) ^ 2) = 1 := by decide
  have hsign_split : (-1 : ZMod 3) ^ (τ - v - 1) = (-1 : ZMod 3) ^ v * (-1 : ZMod 3) ^ (τ - 1) := by
    rw [← pow_add]
    have heq : v + (τ - 1) = 2 * v + (τ - v - 1) := by omega
    rw [heq, pow_add, pow_mul, hsq, one_pow, one_mul]
  unfold twistedShift
  rw [hτv_eq, htwist_eq]
  push_cast
  rw [mul_add, mul_add]
  have hcob_unfold :
      (-1 : ZMod 3) ^ (τ - v - 1) * (dyadQuot Np (τ - v) a_v : ZMod 3) =
        (q_v : ZMod 3) + (-1 : ZMod 3) ^ v *
          ((-1 : ZMod 3) ^ (τ - 1) * (dyadQuot Np τ a : ZMod 3)) := by
    simpa only [cobShift, hτv_eq] using hshift_cob
  rw [hcob_unfold, hsign_split]
  ring

/-- **`B_max`-Free Exact Twisted Coboundary Lock (`twistedVec_affine_lock`)**:
for every `j ≥ 1`, `1 ≤ L ≤ R`, `W, V_max : ℕ`, `t : Fin (3^j)` with
`t.val % 3^(j - 1) ∈ twistedGoodSet L W R V_max (3^(j - 1))`, and every affine branch
`y = (2^v * t + B) % 3^j` (`v ≤ V_max, B < 2^v`), **`twistedVec L W R j y = twistedVec L W R j t`**! -/
theorem twistedVec_affine_lock {L W R V_max j v B : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hv : v ≤ V_max) (hB : B < 2 ^ v) (t : Fin (3 ^ j))
    (hgood : t.val % 3 ^ (j - 1) ∈ twistedGoodSet L W R V_max (3 ^ (j - 1))) :
    twistedVec L W R j ⟨(2 ^ v * t.val + B) % 3 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      twistedVec L W R j t := by
  set Np : ℕ := 3 ^ (j - 1)
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  have hpow : 3 * Np = 3 ^ j := by dsimp only [Np]; rw [← pow_succ']; congr 1; omega
  set a : ℕ := t.val % Np
  set d : ℕ := t.val / Np
  have ht_decomp : t.val = a + d * Np := by
    have := Nat.div_add_mod t.val Np; dsimp only [a, d]; linarith only [this]
  have hd_lt : d < 3 := by
    have ht_lt : t.val < 3 * Np := by rw [hpow]; exact t.isLt
    dsimp only [d]; exact (Nat.div_lt_iff_lt_mul hNp_pos).mpr (by linarith only [ht_lt])
  set a_v : ℕ := (2 ^ v * a + B) % Np
  set q_v : ℕ := (2 ^ v * a + B) / Np
  have hav_lt : a_v < Np := Nat.mod_lt _ hNp_pos
  have hdiv_v : Np * q_v + a_v = 2 ^ v * a + B := Nat.div_add_mod (2 ^ v * a + B) Np
  have hy_eq : 2 ^ v * t.val + B = a_v + (2 ^ v * d + q_v) * Np := by
    calc 2 ^ v * t.val + B = 2 ^ v * (a + d * Np) + B := by rw [ht_decomp]
      _ = (2 ^ v * a + B) + 2 ^ v * d * Np := by ring
      _ = (Np * q_v + a_v) + 2 ^ v * d * Np := by rw [← hdiv_v]
      _ = a_v + (2 ^ v * d + q_v) * Np := by ring
  set d' : ℕ := (2 ^ v * d + q_v) % 3
  have hd'_lt : d' < 3 := Nat.mod_lt _ (by decide)
  have hy_mod : (2 ^ v * t.val + B) % 3 ^ j = a_v + d' * Np := by
    have hdiv3 : 2 ^ v * d + q_v = 3 * ((2 ^ v * d + q_v) / 3) + d' :=
      (Nat.div_add_mod (2 ^ v * d + q_v) 3).symm
    have h1 : 2 ^ v * t.val + B = (a_v + d' * Np) + 3 ^ j * ((2 ^ v * d + q_v) / 3) := by
      calc 2 ^ v * t.val + B = a_v + (2 ^ v * d + q_v) * Np := hy_eq
        _ = a_v + (3 * ((2 ^ v * d + q_v) / 3) + d') * Np := by rw [← hdiv3]
        _ = (a_v + d' * Np) + (3 * Np) * ((2 ^ v * d + q_v) / 3) := by ring
        _ = (a_v + d' * Np) + 3 ^ j * ((2 ^ v * d + q_v) / 3) := by rw [hpow]
    have hlt : a_v + d' * Np < 3 ^ j := by rw [← hpow]; nlinarith only [hav_lt, hd'_lt]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hy_base : ((2 ^ v * t.val + B) % 3 ^ j) % Np = a_v := by
    rw [hy_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hav_lt]
  have hy_top : ((2 ^ v * t.val + B) % 3 ^ j) / Np = d' := by
    rw [hy_mod, Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt hav_lt, zero_add]
  have hshift := (twistedShift_affine_identity hL hLR hgood hv hB).2.2
  have h2_eq : (2 : ZMod 3) = -1 := by decide
  have hd'_Z : (d' : ZMod 3) = (q_v : ZMod 3) + (-1 : ZMod 3) ^ v * (d : ZMod 3) := by
    have hc : (d' : ZMod 3) = ((2 ^ v * d + q_v : ℕ) : ZMod 3) := by
      dsimp only [d']; exact ZMod.natCast_mod _ 3
    rw [hc]; push_cast; rw [h2_eq]; ring
  have hiff : d' = (twistedShift L W R Np a_v).val ↔ d = (twistedShift L W R Np a).val := by
    have hleft : d' = (twistedShift L W R Np a_v).val ↔ (d' : ZMod 3) = twistedShift L W R Np a_v := by
      constructor
      · intro h; rw [h, ZMod.natCast_zmod_val]
      · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hd'_lt]
    have hright : d = (twistedShift L W R Np a).val ↔ (d : ZMod 3) = twistedShift L W R Np a := by
      constructor
      · intro h; rw [h, ZMod.natCast_zmod_val]
      · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
    rw [hleft, hright, hd'_Z, hshift]
    have hsq : ((-1 : ZMod 3) ^ 2) = 1 := by decide
    constructor
    · intro h
      have hsub : (-1 : ZMod 3) ^ v * ((d : ZMod 3) - twistedShift L W R Np a) = 0 := by
        linear_combination h
      have hmul := congrArg (fun z : ZMod 3 => (-1 : ZMod 3) ^ v * z) hsub
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, hsq, one_pow, one_mul, mul_zero] at hmul
      exact sub_eq_zero.mp hmul
    · intro h; rw [h]
  unfold twistedVec
  dsimp only
  change (if ((2 ^ v * t.val + B) % 3 ^ j) / Np =
      (twistedShift L W R Np (((2 ^ v * t.val + B) % 3 ^ j) % Np)).val then -2 else 1) =
    (if d = (twistedShift L W R Np a).val then -2 else 1)
  rw [hy_top, hy_base]
  by_cases h : d = (twistedShift L W R Np a).val
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · have h' : d' ≠ (twistedShift L W R Np a_v).val := fun hc => h (hiff.mp hc)
    simp only [h, h', ↓reduceIte]

private theorem card_dyadRem_tail_le {Np s : ℕ} (hNp : 0 < Np) (hcop2 : Nat.Coprime 2 Np) :
    ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s).card ≤ 2 ^ s := by
  have hcop : Nat.Coprime (2 ^ s) Np := hcop2.pow_left s
  have hinj : Set.InjOn (fun a => dyadRem Np s a)
      ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < Np := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < Np := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hmod : 2 ^ s * a ≡ 2 ^ s * b [MOD Np] := hab
    have hcancel : a ≡ b [MOD Np] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hcancel
  have himg : Finset.image (fun a => dyadRem Np s a)
      ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s) ⊆
      Finset.Ico (Np - 2 ^ s) Np := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hgt := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hNp⟩
  calc ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s).card
      = (Finset.image (fun a => dyadRem Np s a)
          ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (Np - 2 ^ s) Np).card := Finset.card_le_card himg
    _ = Np - (Np - 2 ^ s) := Nat.card_Ico _ _
    _ ≤ 2 ^ s := by
        rcases le_or_gt (2 ^ s) Np with h | h
        · rw [Nat.sub_sub_self h]
        · rw [Nat.sub_eq_zero_of_le (le_of_lt h), Nat.sub_zero]; omega

/-- **Exact Pure-`ℕ` Bad-Set Density Bound for `twistedBadSet`**:
for every `L ≤ R`, `W, V_max : ℕ`, and odd `Np ≥ 1`:
`#twistedBadSet / Np ≤ V_max / 2^L + (1 - 2^(-L))^(R / L) + (V_max + 5 * 2^(R + W)) / Np`! -/
theorem twistedBadSet_card_le {L W R V_max Np : ℕ} (hLR : L ≤ R) (hNp : 0 < Np)
    (hcop2 : Nat.Coprime 2 Np) :
    ((twistedBadSet L W R V_max Np).card : ℝ) / (Np : ℝ) ≤
      (V_max : ℝ) / (2 : ℝ) ^ L +
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) +
        ((V_max : ℝ) + 5 * (2 : ℝ) ^ (R + W)) / (Np : ℝ) := by
  have hNpR : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  let ExtraCarry := (Finset.range (R + W + 1)).biUnion fun s =>
    (Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s
  have hsub : twistedBadSet L W R V_max Np ⊆ cobBadSet L R V_max Np ∪ ExtraCarry := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_r, hnot⟩
    rw [Finset.mem_union]
    by_cases hcob : V_max + L ≤ cobStopTime L R Np a ∧
        hasZeroBlock L Np a (cobStopTime L R Np a) ∧
        dyadRem Np (cobStopTime L R Np a) a + 2 ^ cobStopTime L R Np a ≤ Np
    · right
      refine Finset.mem_biUnion.mpr ⟨cobStopTime L R Np a + W, ?_, ?_⟩
      · have hle := cobStopTime_le L R Np a hLR
        exact Finset.mem_range.mpr (by omega)
      · refine Finset.mem_filter.mpr ⟨ha_r, ?_⟩
        by_contra hle; exact hnot ⟨hcob.1, hcob.2.1, by omega⟩
    · left
      exact Finset.mem_filter.mpr ⟨ha_r, hcob⟩
  have hsum_pow2 : ∀ M : ℕ, ∑ s ∈ Finset.range M, (2 : ℕ) ^ s = 2 ^ M - 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
      omega
  have hextra_card : ExtraCarry.card ≤ 2 * 2 ^ (R + W) := by
    calc ExtraCarry.card
        ≤ ∑ s ∈ Finset.range (R + W + 1),
            ((Finset.range Np).filter fun a => Np < dyadRem Np s a + 2 ^ s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.range (R + W + 1), 2 ^ s :=
          Finset.sum_le_sum fun s _ => card_dyadRem_tail_le hNp hcop2
      _ = 2 ^ (R + W + 1) - 1 := hsum_pow2 (R + W + 1)
      _ ≤ 2 * 2 ^ (R + W) := by rw [pow_succ']; omega
  have hcard_nat : (twistedBadSet L W R V_max Np).card ≤
      (cobBadSet L R V_max Np).card + 2 * 2 ^ (R + W) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hextra_card _))
  have hcard_R : ((twistedBadSet L W R V_max Np).card : ℝ) / (Np : ℝ) ≤
      ((cobBadSet L R V_max Np).card : ℝ) / (Np : ℝ) +
        (2 * (2 : ℝ) ^ (R + W)) / (Np : ℝ) := by
    have hc : ((twistedBadSet L W R V_max Np).card : ℝ) ≤
        ((cobBadSet L R V_max Np).card : ℝ) + 2 * (2 : ℝ) ^ (R + W) := by
      exact_mod_cast hcard_nat
    rw [← add_div]
    exact div_le_div_of_nonneg_right hc (le_of_lt hNpR)
  have hcob_bd := cobBadSet_card_le (V_max := V_max) hLR hNp hcop2
  have h2R_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (R + W) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right R W)
  have hcomb : ((V_max : ℝ) + 3 * (2 : ℝ) ^ R) / (Np : ℝ) + (2 * (2 : ℝ) ^ (R + W)) / (Np : ℝ) ≤
      ((V_max : ℝ) + 5 * (2 : ℝ) ^ (R + W)) / (Np : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [h2R_le]) (le_of_lt hNpR)
  linarith only [hcard_R, hcob_bd, hcomb]

/-! ### Elementary 2-Step Riesz-Product Cosine Bound (`max ≤ 9 / 10`) -/

private theorem riesz_poly_sos (x : ℝ) :
    3 * x ^ 4 * (1 - x ^ 2) ≤ (9 / 10 - x * (2 * x ^ 2 - 1) / 2) ^ 2 := by
  have hident :
      1110000 * ((9 / 10 - x * (2 * x ^ 2 - 1) / 2) ^ 2 - 3 * x ^ 4 * (1 - x ^ 2)) =
        2775 * (40 * x ^ 3 - 23 * x - 10) ^ 2 +
        185 * (60 * x ^ 2 + 10 * x - 56) ^ 2 +
        (185 * x - 190) ^ 2 + 5340 := by ring
  have hnn : 0 ≤ 2775 * (40 * x ^ 3 - 23 * x - 10) ^ 2 +
      185 * (60 * x ^ 2 + 10 * x - 56) ^ 2 + (185 * x - 190) ^ 2 + 5340 := by positivity
  linarith only [hident, hnn]

/-- **Elementary 2-Step Riesz-Product Contraction (`riesz_two_step_cos_bound`)**:
for EVERY `t : ℝ`, `|cos(π(1/3 + t)) * cos(π(1/3 + 2t))| ≤ 9 / 10`
(exact maximum `≈ 0.893616 < 9/10`, proved via an explicit sum-of-squares certificate)! -/
theorem riesz_two_step_cos_bound (t : ℝ) :
    |Real.cos (Real.pi * (1 / 3 + t)) * Real.cos (Real.pi * (1 / 3 + 2 * t))| ≤ 9 / 10 := by
  set α : ℝ := Real.pi * (1 / 3 + t)
  set c : ℝ := Real.cos α
  set s : ℝ := Real.sin α
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have h2α : Real.pi * (1 / 3 + 2 * t) = 2 * α - Real.pi / 3 := by dsimp only [α]; ring
  have hcos2 : Real.cos (2 * α - Real.pi / 3) =
      (2 * c ^ 2 - 1) / 2 + c * s * Real.sqrt 3 := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_two_mul,
      Real.sin_two_mul]
    dsimp only [c, s]
    ring
  have hprod : Real.cos (Real.pi * (1 / 3 + t)) * Real.cos (Real.pi * (1 / 3 + 2 * t)) =
      c * (2 * c ^ 2 - 1) / 2 + c ^ 2 * s * Real.sqrt 3 := by
    rw [h2α, hcos2]; dsimp only [c]; ring
  rw [hprod]
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one α
  have hc_lo : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_hi : c ≤ 1 := (abs_le.mp hc_abs).2
  have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_lo, hc_hi]
  have h2c2_abs : |2 * c ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hc2_le], by nlinarith only [hc2_le]⟩
  have hA_abs : |c * (2 * c ^ 2 - 1) / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : |c| * |2 * c ^ 2 - 1| ≤ 1 * 1 :=
      mul_le_mul hc_abs h2c2_abs (abs_nonneg _) (by norm_num)
    linarith only [hmul]
  have hpos1 : 0 ≤ 9 / 10 - c * (2 * c ^ 2 - 1) / 2 := by linarith only [(abs_le.mp hA_abs).2]
  have hpos2 : 0 ≤ 9 / 10 + c * (2 * c ^ 2 - 1) / 2 := by linarith only [(abs_le.mp hA_abs).1]
  have hB_sq : (c ^ 2 * s * Real.sqrt 3) ^ 2 = 3 * c ^ 4 * (1 - c ^ 2) := by
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith only [hcs]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (c ^ 2 * s * Real.sqrt 3) ^ 2 = (Real.sqrt 3) ^ 2 * c ^ 4 * s ^ 2 := by ring
      _ = 3 * c ^ 4 * (1 - c ^ 2) := by rw [h3, hs2]
  have hB_le1 : |c ^ 2 * s * Real.sqrt 3| ≤ 9 / 10 - c * (2 * c ^ 2 - 1) / 2 := by
    have hsq := riesz_poly_sos c
    rw [← hB_sq] at hsq
    nlinarith [sq_abs (c ^ 2 * s * Real.sqrt 3), hpos1]
  have hB_le2 : |c ^ 2 * s * Real.sqrt 3| ≤ 9 / 10 + c * (2 * c ^ 2 - 1) / 2 := by
    have hsq := riesz_poly_sos (-c)
    have h1 : 3 * (-c) ^ 4 * (1 - (-c) ^ 2) = 3 * c ^ 4 * (1 - c ^ 2) := by ring
    have h2 : 9 / 10 - -c * (2 * (-c) ^ 2 - 1) / 2 = 9 / 10 + c * (2 * c ^ 2 - 1) / 2 := by ring
    rw [h1, h2, ← hB_sq] at hsq
    nlinarith [sq_abs (c ^ 2 * s * Real.sqrt 3), hpos2]
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp hB_le2).1]
  · linarith only [(abs_le.mp hB_le1).2]

/-- Multi-step Riesz product bound for ANY `W : ℕ`, sign `σ ∈ {-1, +1}`, and base angle `t : ℝ`:
`∏_{r < W} |cos(π(σ/3 + 2^r * t))| ≤ (9/10)^(W / 2)`! -/
theorem riesz_product_bound (W : ℕ) (σ t : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∏ r ∈ Finset.range W, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * t))| ≤
      (9 / 10 : ℝ) ^ (W / 2) := by
  have hpair : ∀ u : ℝ,
      |Real.cos (Real.pi * (σ / 3 + u))| * |Real.cos (Real.pi * (σ / 3 + 2 * u))| ≤ 9 / 10 := by
    intro u
    rw [← abs_mul]
    rcases hσ with rfl | rfl
    · exact riesz_two_step_cos_bound u
    · have h1 : Real.cos (Real.pi * (-1 / 3 + u)) = Real.cos (Real.pi * (1 / 3 + (-u))) := by
        rw [← Real.cos_neg]; congr 1; ring
      have h2 : Real.cos (Real.pi * (-1 / 3 + 2 * u)) = Real.cos (Real.pi * (1 / 3 + 2 * (-u))) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [h1, h2]
      exact riesz_two_step_cos_bound (-u)
  -- Strong induction stepping by 2:
  have hgen : ∀ n : ℕ, ∀ u : ℝ,
      ∏ r ∈ Finset.range n, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * u))| ≤
        (9 / 10 : ℝ) ^ (n / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u
      match n with
      | 0 => simp
      | 1 =>
        simp only [Finset.prod_range_one, pow_zero, one_mul]
        exact Real.abs_cos_le_one _
      | m + 2 =>
        have hsplit :
            (∏ r ∈ Finset.range (m + 2), |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * u))|) =
            (|Real.cos (Real.pi * (σ / 3 + u))| * |Real.cos (Real.pi * (σ / 3 + 2 * u))|) *
              (∏ r ∈ Finset.range m, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * (4 * u)))|) := by
          rw [Finset.prod_range_succ', Finset.prod_range_succ']
          simp only [pow_zero, one_mul]
          have hshift :
              (∏ x ∈ Finset.range m, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ (x + 1 + 1) * u))|) =
              (∏ r ∈ Finset.range m, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * (4 * u)))|) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            congr 2; rw [pow_succ, pow_succ]; ring
          have h1 : (2 : ℝ) ^ (0 + 1) * u = 2 * u := by ring
          rw [hshift, h1]; ring
        rw [hsplit]
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hdiv, pow_succ']
        have h1 := hpair u
        have h2 := ih m (by omega) (4 * u)
        have hnn1 : 0 ≤ ∏ r ∈ Finset.range m, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * (4 * u)))| :=
          Finset.prod_nonneg fun _ _ => abs_nonneg _
        exact mul_le_mul h1 h2 hnn1 (by norm_num)
  exact hgen W t

/-! ### Exact 2-Regime Exponential `3`-Adic Fourier Decay (`normDft3_twistedVec_bound`) -/

/-- Exact binary digit sum (popcount) of the lowest `W` bits of `u`. -/
def lowBitTotal (W u : ℕ) : ℕ :=
  ∑ r ∈ Finset.range W, (u / 2 ^ r) % 2

private theorem lowBitTotal_succ (W u : ℕ) :
    lowBitTotal (W + 1) u = u % 2 + lowBitTotal W (u / 2) := by
  unfold lowBitTotal
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

/-- Exact Riesz-product identity for binary popcount phase sums:
`‖∑_{u < 2^W} exp(i (σ * (2π/3) * lowBitTotal W u + 2π * θ * u))‖
  = 2^W * ∏_{r < W} |cos(π (σ / 3 + 2^r * θ))|`. -/
private theorem norm_sum_popcount_riesz (W : ℕ) (σ θ : ℝ) :
    ‖∑ u ∈ Finset.range (2 ^ W),
        Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ) +
          2 * Real.pi * θ * (u : ℝ)) * Complex.I)‖ =
      (2 : ℝ) ^ W * ∏ r ∈ Finset.range W, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * θ))| := by
  -- Helper: `‖1 + exp(i * (2 * φ))‖ = 2 * |cos φ|`
  have h1p : ∀ φ : ℝ, ‖(1 : ℂ) + Complex.exp (↑(2 * φ) * Complex.I)‖ = 2 * |Real.cos φ| := by
    intro φ
    have hfac : (1 : ℂ) + Complex.exp (↑(2 * φ) * Complex.I) =
        Complex.exp (↑φ * Complex.I) * (Complex.exp (↑(-φ) * Complex.I) + Complex.exp (↑φ * Complex.I)) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : (↑φ * Complex.I + ↑(-φ) * Complex.I : ℂ) = 0 := by push_cast; ring
      have h2 : (↑φ * Complex.I + ↑φ * Complex.I : ℂ) = ↑(2 * φ) * Complex.I := by push_cast; ring
      rw [h0, h2, Complex.exp_zero]
    have hcos : Complex.exp (↑(-φ) * Complex.I) + Complex.exp (↑φ * Complex.I) =
        ((2 * Real.cos φ : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      have hsc : Complex.cos ↑(-φ) = Complex.cos ↑φ ∧ Complex.sin ↑(-φ) = -Complex.sin ↑φ := by
        constructor <;> simp [Complex.cos_neg, Complex.sin_neg]
      rw [hsc.1, hsc.2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      ring
    rw [hfac, hcos, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  induction W generalizing θ with
  | zero =>
    simp [lowBitTotal]
  | succ W ih =>
    -- Split `u ∈ range (2^(W+1))` into `u = 2 * v` and `u = 2 * v + 1` (`v ∈ range (2^W)`):
    have hsplit :
        (∑ u ∈ Finset.range (2 ^ (W + 1)),
          Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal (W + 1) u : ℝ) +
            2 * Real.pi * θ * (u : ℝ)) * Complex.I)) =
        ((1 : ℂ) + Complex.exp (↑(2 * (Real.pi * (σ / 3 + θ))) * Complex.I)) *
          ∑ v ∈ Finset.range (2 ^ W),
            Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W v : ℝ) +
              2 * Real.pi * (2 * θ) * (v : ℝ)) * Complex.I) := by
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := pow_succ' 2 W
      rw [hpow, Finset.mul_sum]
      have hpair : ∀ f : ℕ → ℂ, ∀ M : ℕ,
          ∑ u ∈ Finset.range (2 * M), f u = ∑ v ∈ Finset.range M, (f (2 * v) + f (2 * v + 1)) := by
        intro f M
        induction M with
        | zero => simp
        | succ M ihM =>
          have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
          rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ihM, Finset.sum_range_succ]
          ring
      rw [hpair _ (2 ^ W)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hev_b : lowBitTotal (W + 1) (2 * v) = lowBitTotal W v := by
        rw [lowBitTotal_succ, Nat.mul_mod_right, zero_add, Nat.mul_div_right v (by decide)]
      have hodd_b : lowBitTotal (W + 1) (2 * v + 1) = 1 + lowBitTotal W v := by
        rw [lowBitTotal_succ]
        have hm : (2 * v + 1) % 2 = 1 := by omega
        have hd : (2 * v + 1) / 2 = v := by omega
        rw [hm, hd]
      rw [hev_b, hodd_b, add_mul, one_mul, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hsplit, norm_mul, h1p, ih (2 * θ), pow_succ', Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hprod_eq :
        (∏ r ∈ Finset.range W, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * (2 * θ)))|) =
        (∏ r ∈ Finset.range W, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ (r + 1) * θ))|) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 2; rw [pow_succ']; ring
    rw [hprod_eq]; ring

/-- Elementary linear lower bound `2 * |α| ≤ |sin (π * α)|` for `|α| ≤ 1 / 2`. -/
private theorem two_mul_abs_le_abs_sin_pi {α : ℝ} (hα : |α| ≤ 1 / 2) :
    2 * |α| ≤ |Real.sin (Real.pi * α)| := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi]
    linarith only [h, hsimp]
  by_cases h0 : 0 ≤ α
  · rw [abs_of_nonneg h0]
    have hle : α ≤ 1 / 2 := by rwa [abs_of_nonneg h0] at hα
    exact le_trans (hpos α h0 hle) (le_abs_self _)
  · have hneg : 0 ≤ -α := by linarith only [h0]
    have hle : -α ≤ 1 / 2 := by rwa [abs_of_neg (lt_of_not_ge h0)] at hα
    rw [abs_of_neg (lt_of_not_ge h0)]
    have h1 := hpos (-α) hneg hle
    have h2 : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * (-α))| := by
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [h2]
    exact le_trans h1 (le_abs_self _)

/-- Elementary geometric-series bound on an integer interval `Finset.Ico a b`:
for `α ∈ [-1/2, 1/2] \ {0}`, `‖∑ k ∈ Ico a b, exp(2π i α k)‖ ≤ 1 / (2 * |α|)`. -/
private theorem norm_sum_exp_Ico_le {α : ℝ} (hα0 : α ≠ 0) (hα : |α| ≤ 1 / 2) (a b : ℕ) :
    ‖∑ k ∈ Finset.Ico a b, Complex.exp (↑(2 * Real.pi * α * (k : ℝ)) * Complex.I)‖ ≤
      1 / (2 * |α|) := by
  have habs_pos : 0 < |α| := abs_pos.mpr hα0
  by_cases hab : a ≤ b
  · set z : ℂ := Complex.exp (↑(2 * Real.pi * α) * Complex.I)
    have hsum_z :
        (∑ k ∈ Finset.Ico a b, Complex.exp (↑(2 * Real.pi * α * (k : ℝ)) * Complex.I)) =
        z ^ a * ∑ r ∈ Finset.range (b - a), z ^ r := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hgeom : (1 - z) * (∑ r ∈ Finset.range (b - a), z ^ r) = 1 - z ^ (b - a) := by
      have h := geom_sum_mul z (b - a)
      linear_combination -h
    have h1mz_norm : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (Real.pi * α)| := by
      have hfac : (1 : ℂ) - z =
          Complex.exp (↑(Real.pi * α) * Complex.I) *
            (Complex.exp (↑(-(Real.pi * α)) * Complex.I) - Complex.exp (↑(Real.pi * α) * Complex.I)) := by
        dsimp only [z]
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h0 : (↑(Real.pi * α) * Complex.I + ↑(-(Real.pi * α)) * Complex.I : ℂ) = 0 := by
          push_cast; ring
        have h2 : (↑(Real.pi * α) * Complex.I + ↑(Real.pi * α) * Complex.I : ℂ) =
            ↑(2 * Real.pi * α) * Complex.I := by push_cast; ring
        rw [h0, h2, Complex.exp_zero]
      have hsin : Complex.exp (↑(-(Real.pi * α)) * Complex.I) - Complex.exp (↑(Real.pi * α) * Complex.I) =
          ((-2 * Real.sin (Real.pi * α) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        have hsc : Complex.cos ↑(-(Real.pi * α)) = Complex.cos ↑(Real.pi * α) ∧
            Complex.sin ↑(-(Real.pi * α)) = -Complex.sin ↑(Real.pi * α) := by
          constructor <;> simp [Complex.cos_neg, Complex.sin_neg]
        rw [hsc.1, hsc.2]
        push_cast; ring
      rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin_lb : 2 * |α| ≤ |Real.sin (Real.pi * α)| := two_mul_abs_le_abs_sin_pi hα
    have h1mz_lb : 4 * |α| ≤ ‖(1 : ℂ) - z‖ := by linarith only [h1mz_norm, hsin_lb]
    have h1mz_pos : 0 < ‖(1 : ℂ) - z‖ := by linarith only [h1mz_lb, habs_pos]
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hnum_le : ‖(1 : ℂ) - z ^ (b - a)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - z ^ (b - a)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (b - a)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_pow, hz_norm, one_pow]
        _ = 2 := by norm_num
    have hmul_norm : ‖(1 : ℂ) - z‖ * ‖∑ r ∈ Finset.range (b - a), z ^ r‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum_le
    have hsum_le : ‖∑ r ∈ Finset.range (b - a), z ^ r‖ ≤ 2 / ‖(1 : ℂ) - z‖ :=
      (le_div_iff₀' h1mz_pos).mpr hmul_norm
    rw [hsum_z, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    calc ‖∑ r ∈ Finset.range (b - a), z ^ r‖
        ≤ 2 / ‖(1 : ℂ) - z‖ := hsum_le
      _ ≤ 2 / (4 * |α|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mz_lb
      _ = 1 / (2 * |α|) := by field_simp [ne_of_gt habs_pos]; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

/-- Elementary Lipschitz bound on the unit circle: `‖exp(i * x) - exp(i * y)‖ ≤ |x - y|`. -/
private theorem norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I) =
      Complex.exp (↑((x + y) / 2) * Complex.I) *
        (Complex.exp (↑((x - y) / 2) * Complex.I) - Complex.exp (↑(-((x - y) / 2)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (↑((x + y) / 2) * Complex.I + ↑((x - y) / 2) * Complex.I : ℂ) = ↑x * Complex.I := by
      push_cast; ring
    have h2 : (↑((x + y) / 2) * Complex.I + ↑(-((x - y) / 2)) * Complex.I : ℂ) = ↑y * Complex.I := by
      push_cast; ring
    rw [h1, h2]
  have hsin : Complex.exp (↑((x - y) / 2) * Complex.I) - Complex.exp (↑(-((x - y) / 2)) * Complex.I) =
      ((2 * Real.sin ((x - y) / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have hsc : Complex.cos ↑(-((x - y) / 2)) = Complex.cos ↑((x - y) / 2) ∧
        Complex.sin ↑(-((x - y) / 2)) = -Complex.sin ↑((x - y) / 2) := by
      constructor <;> simp [Complex.cos_neg, Complex.sin_neg]
    rw [hsc.1, hsc.2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
    ring
  rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin_le : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith only [hsin_le]

/-- Exact characterization of `hasZeroBlock` purely via `dyadQuot`:
`hasZeroBlock L Np a r ↔ L ≤ r ∧ dyadQuot Np r a % 2^L = 0`. -/
private theorem hasZeroBlock_iff_dyadQuot_mod {L Np a r : ℕ} (hNp : 0 < Np) :
    hasZeroBlock L Np a r ↔ L ≤ r ∧ dyadQuot Np r a % 2 ^ L = 0 := by
  constructor
  · rintro ⟨hLr, hlt⟩
    refine ⟨hLr, ?_⟩
    have hdiv : dyadQuot Np r a = 2 ^ L * dyadQuot Np (r - L) a := by
      unfold dyadQuot
      unfold dyadRem at hlt
      have heq : 2 ^ r * a = 2 ^ L * (2 ^ (r - L) * a % Np) + Np * (2 ^ L * (2 ^ (r - L) * a / Np)) := by
        have hdm := Nat.div_add_mod (2 ^ (r - L) * a) Np
        have hpow : 2 ^ r = 2 ^ L * 2 ^ (r - L) := by rw [← pow_add]; congr 1; omega
        calc 2 ^ r * a = 2 ^ L * (2 ^ (r - L) * a) := by rw [hpow, mul_assoc]
          _ = 2 ^ L * (Np * (2 ^ (r - L) * a / Np) + 2 ^ (r - L) * a % Np) := by rw [hdm]
          _ = 2 ^ L * (2 ^ (r - L) * a % Np) + Np * (2 ^ L * (2 ^ (r - L) * a / Np)) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hNp, Nat.div_eq_of_lt hlt, zero_add]
    rw [hdiv, Nat.mul_mod_right]
  · rintro ⟨hLr, hmod⟩
    refine ⟨hLr, ?_⟩
    have hdiv : dyadQuot Np r a =
        2 ^ L * dyadQuot Np (r - L) a + (2 ^ L * dyadRem Np (r - L) a) / Np := by
      unfold dyadQuot dyadRem
      have heq : 2 ^ r * a = 2 ^ L * (2 ^ (r - L) * a % Np) + Np * (2 ^ L * (2 ^ (r - L) * a / Np)) := by
        have hdm := Nat.div_add_mod (2 ^ (r - L) * a) Np
        have hpow : 2 ^ r = 2 ^ L * 2 ^ (r - L) := by rw [← pow_add]; congr 1; omega
        calc 2 ^ r * a = 2 ^ L * (2 ^ (r - L) * a) := by rw [hpow, mul_assoc]
          _ = 2 ^ L * (Np * (2 ^ (r - L) * a / Np) + 2 ^ (r - L) * a % Np) := by rw [hdm]
          _ = 2 ^ L * (2 ^ (r - L) * a % Np) + Np * (2 ^ L * (2 ^ (r - L) * a / Np)) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hNp, add_comm]
    have hlt2L : (2 ^ L * dyadRem Np (r - L) a) / Np < 2 ^ L := by
      apply (Nat.div_lt_iff_lt_mul hNp).mpr
      have hrem := Nat.mod_lt (2 ^ (r - L) * a) hNp
      exact Nat.mul_lt_mul_of_pos_left hrem (Nat.two_pow_pos L)
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2L] at hmod
    by_contra hge
    have h1 : 1 ≤ (2 ^ L * dyadRem Np (r - L) a) / Np :=
      (Nat.le_div_iff_mul_le hNp).mpr (by omega)
    omega

/-- Prefix projection: for any `r ≤ τ`, `dyadQuot Np r a = dyadQuot Np τ a / 2^(τ - r)`. -/
private theorem dyadQuot_prefix {Np a r τ : ℕ} (hNp : 0 < Np) (hrτ : r ≤ τ) :
    dyadQuot Np r a = dyadQuot Np τ a / 2 ^ (τ - r) := by
  unfold dyadQuot
  have hpow : 2 ^ τ = 2 ^ (τ - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  have hdm : Np * (2 ^ r * a / Np) + 2 ^ r * a % Np = 2 ^ r * a := Nat.div_add_mod _ _
  have hrem_lt : 2 ^ r * a % Np < Np := Nat.mod_lt _ hNp
  have h1 : 2 ^ τ * a = 2 ^ (τ - r) * (2 ^ r * a % Np) + Np * (2 ^ (τ - r) * (2 ^ r * a / Np)) := by
    calc 2 ^ τ * a = 2 ^ (τ - r) * (2 ^ r * a) := by rw [hpow, mul_assoc]
      _ = 2 ^ (τ - r) * (Np * (2 ^ r * a / Np) + 2 ^ r * a % Np) := by rw [hdm]
      _ = 2 ^ (τ - r) * (2 ^ r * a % Np) + Np * (2 ^ (τ - r) * (2 ^ r * a / Np)) := by ring
  have hdiv : 2 ^ τ * a / Np =
      2 ^ (τ - r) * (2 ^ r * a / Np) + (2 ^ (τ - r) * (2 ^ r * a % Np)) / Np := by
    rw [h1, Nat.add_mul_div_left _ _ hNp, add_comm]
  have hlt : (2 ^ (τ - r) * (2 ^ r * a % Np)) / Np < 2 ^ (τ - r) :=
    (Nat.div_lt_iff_lt_mul hNp).mpr (Nat.mul_lt_mul_of_pos_left hrem_lt (Nat.two_pow_pos _))
  rw [hdiv, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, add_zero]

/-- Exact characterization of `twistBitTotal W Np τ a` via `lowBitTotal W u` where
`dyadQuot Np (τ + W) a = 2^W * dyadQuot Np τ a + u` (`u < 2^W`). -/
private theorem twistBitTotal_eq_lowBitTotal {Np a τ W u : ℕ} (hNp : 0 < Np) (_hu : u < 2 ^ W)
    (hquot : dyadQuot Np (τ + W) a = 2 ^ W * dyadQuot Np τ a + u) :
    twistBitTotal W Np τ a = lowBitTotal W u := by
  -- For each `i < W`, `dyadBit Np a (τ + i + 1) = (u / 2^(W - 1 - i)) % 2`:
  have hbit : ∀ i ∈ Finset.range W,
      dyadBit Np a (τ + i + 1) = (u / 2 ^ (W - 1 - i)) % 2 := by
    intro i hi
    have hiW : i < W := Finset.mem_range.mp hi
    have hq_i1 : dyadQuot Np (τ + i + 1) a =
        2 ^ (i + 1) * dyadQuot Np τ a + u / 2 ^ (W - 1 - i) := by
      rw [dyadQuot_prefix hNp (by omega : τ + i + 1 ≤ τ + W), hquot]
      have hsub : τ + W - (τ + i + 1) = W - 1 - i := by omega
      rw [hsub]
      have hpow : 2 ^ W = 2 ^ (W - 1 - i) * 2 ^ (i + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
    have hq_i0 : dyadQuot Np (τ + i) a =
        2 ^ i * dyadQuot Np τ a + u / 2 ^ (W - i) := by
      rw [dyadQuot_prefix hNp (by omega : τ + i ≤ τ + W), hquot]
      have hsub : τ + W - (τ + i) = W - i := by omega
      rw [hsub]
      have hpow : 2 ^ W = 2 ^ (W - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
    have hstep := dyadQuot_succ_eq Np a (τ + i) hNp
    have h2div : u / 2 ^ (W - 1 - i) = 2 * (u / 2 ^ (W - i)) + (u / 2 ^ (W - 1 - i)) % 2 := by
      have hpow : 2 ^ (W - i) = 2 ^ (W - 1 - i) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ 2).symm
    have h2pow : 2 ^ (i + 1) * dyadQuot Np τ a = 2 * (2 ^ i * dyadQuot Np τ a) := by
      rw [pow_succ', mul_assoc]
    omega
  unfold twistBitTotal lowBitTotal
  rw [Finset.sum_congr rfl hbit]
  -- Reverse index `r = W - 1 - i`:
  have hrev : ∑ i ∈ Finset.range W, (u / 2 ^ (W - 1 - i)) % 2 =
      ∑ r ∈ Finset.range W, (u / 2 ^ r) % 2 := by
    refine Finset.sum_bij (fun i _ => W - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp hi₁
      have h2 := Finset.mem_range.mp hi₂
      omega
    · intro r hr
      have hrW := Finset.mem_range.mp hr
      exact ⟨W - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  exact hrev

/-- Dyadic interval ceiling endpoint `ceilDiv (k * Np) (2^m)`. -/
private def dyadEnd (Np m k : ℕ) : ℕ :=
  (k * Np + 2 ^ m - 1) / 2 ^ m

private theorem dyadQuot_eq_iff_mem_Ico {Np m k a : ℕ} (hNp : 0 < Np) (hk : k < 2 ^ m) :
    (a < Np ∧ dyadQuot Np m a = k) ↔ a ∈ Finset.Ico (dyadEnd Np m k) (dyadEnd Np m (k + 1)) := by
  have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hceil : ∀ X : ℕ, X ≤ 2 ^ m * a ↔ (X + 2 ^ m - 1) / 2 ^ m ≤ a := by
    intro X
    constructor
    · intro hle
      exact (Nat.div_le_iff_le_mul_add_pred h2m).mpr (by omega)
    · intro hle
      have := (Nat.div_le_iff_le_mul_add_pred h2m).mp hle
      omega
  have hceil_lt : ∀ X : ℕ, 2 ^ m * a < X ↔ a < (X + 2 ^ m - 1) / 2 ^ m := by
    intro X
    constructor
    · intro hlt
      by_contra hge
      have h := (hceil X).mpr (by omega : (X + 2 ^ m - 1) / 2 ^ m ≤ a)
      omega
    · intro hlt
      by_contra hge
      have h := (hceil X).mp (by omega : X ≤ 2 ^ m * a)
      omega
  have htop : dyadEnd Np m (k + 1) ≤ Np := by
    unfold dyadEnd
    have hle : (k + 1) * Np ≤ 2 ^ m * Np := Nat.mul_le_mul_right Np hk
    exact (Nat.div_le_iff_le_mul_add_pred h2m).mpr (by omega)
  rw [Finset.mem_Ico]
  unfold dyadEnd dyadQuot
  constructor
  · rintro ⟨_, rfl⟩
    have h1 : (2 ^ m * a / Np) * Np ≤ 2 ^ m * a := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    have h2 : 2 ^ m * a < (2 ^ m * a / Np + 1) * Np := by
      have hdm := Nat.div_add_mod (2 ^ m * a) Np
      have hrm := Nat.mod_lt (2 ^ m * a) hNp
      rw [add_mul, one_mul, mul_comm (2 ^ m * a / Np) Np]
      omega
    exact ⟨(hceil _).mp h1, (hceil_lt _).mp h2⟩
  · rintro ⟨hlo, hhi⟩
    have ha_lt : a < Np := lt_of_lt_of_le hhi htop
    have h1 : k * Np ≤ 2 ^ m * a := (hceil _).mpr hlo
    have h2 : 2 ^ m * a < (k + 1) * Np := (hceil_lt _).mpr hhi
    refine ⟨ha_lt, ?_⟩
    have hge : k ≤ 2 ^ m * a / Np := (Nat.le_div_iff_mul_le hNp).mpr h1
    have hlt : 2 ^ m * a / Np < k + 1 := (Nat.div_lt_iff_lt_mul hNp).mpr h2
    omega

/-- Pure-`ℕ` predicate that `(τ, q)` is a minimal `0^L`-stopping prefix (`q < 2^τ`, `q % 2^L = 0`,
and no proper prefix `r ∈ [L, τ)` is divisible by `2^L`). -/
private def isStopPrefix (L τ q : ℕ) : Prop :=
  L ≤ τ ∧ q < 2 ^ τ ∧ q % 2 ^ L = 0 ∧ ∀ r, L ≤ r → r < τ → (q / 2 ^ (τ - r)) % 2 ^ L ≠ 0

private instance instDecidableIsStopPrefix (L τ q : ℕ) : Decidable (isStopPrefix L τ q) := by
  unfold isStopPrefix
  have : Decidable (∀ r ∈ Finset.Ico L τ, (q / 2 ^ (τ - r)) % 2 ^ L ≠ 0) := inferInstance
  exact decidable_of_iff (L ≤ τ ∧ q < 2 ^ τ ∧ q % 2 ^ L = 0 ∧
    ∀ r ∈ Finset.Ico L τ, (q / 2 ^ (τ - r)) % 2 ^ L ≠ 0) (by
      simp [Finset.mem_Ico])

private def stopPrefixSet (L R : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc L R).sigma fun τ => (Finset.range (2 ^ τ)).filter (isStopPrefix L τ)

private theorem stopPrefixSet_weight_le (L R : ℕ) :
    (∑ p ∈ stopPrefixSet L R, 2 ^ (R - p.1)) ≤ 2 ^ R := by
  -- Disjoint intervals `[q * 2^(R - τ), (q + 1) * 2^(R - τ)) ⊆ range (2^R)`:
  let block : (Σ _ : ℕ, ℕ) → Finset ℕ := fun p =>
    Finset.Ico (p.2 * 2 ^ (R - p.1)) ((p.2 + 1) * 2 ^ (R - p.1))
  have hsub : (stopPrefixSet L R).biUnion block ⊆ Finset.range (2 ^ R) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨⟨τ, q⟩, hp, hxI⟩
    rcases Finset.mem_sigma.mp hp with ⟨hτ, hq⟩
    have hτR : τ ≤ R := (Finset.mem_Icc.mp hτ).2
    have hq_lt : q < 2 ^ τ := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    have hx_lt : x < (q + 1) * 2 ^ (R - τ) := (Finset.mem_Ico.mp hxI).2
    have hpow : 2 ^ τ * 2 ^ (R - τ) = 2 ^ R := by rw [← pow_add]; congr 1; omega
    exact Finset.mem_range.mpr (lt_of_lt_of_le hx_lt (by rw [← hpow]; exact Nat.mul_le_mul_right _ hq_lt))
  have hdisj : Set.PairwiseDisjoint (stopPrefixSet L R : Set (Σ _ : ℕ, ℕ)) block := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases p₁ with ⟨τ₁, q₁⟩
    rcases p₂ with ⟨τ₂, q₂⟩
    rcases Finset.mem_sigma.mp hp₁ with ⟨hτ₁, hq₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hτ₂, hq₂⟩
    have hsp₁ := (Finset.mem_filter.mp hq₁).2
    have hsp₂ := (Finset.mem_filter.mp hq₂).2
    have hτ₁R : τ₁ ≤ R := (Finset.mem_Icc.mp hτ₁).2
    have hτ₂R : τ₂ ≤ R := (Finset.mem_Icc.mp hτ₂).2
    have hx₁_div : x / 2 ^ (R - τ₁) = q₁ := by
      dsimp only [block] at hx₁
      rcases Finset.mem_Ico.mp hx₁ with ⟨hlo, hhi⟩
      have hge := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hhi
      omega
    have hx₂_div : x / 2 ^ (R - τ₂) = q₂ := by
      dsimp only [block] at hx₂
      rcases Finset.mem_Ico.mp hx₂ with ⟨hlo, hhi⟩
      have hge := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hhi
      omega
    rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
    · have hrel : q₂ / 2 ^ (τ₂ - τ₁) = q₁ := by
        rw [← hx₂_div, Nat.div_div_eq_div_mul]
        have hpow : 2 ^ (R - τ₂) * 2 ^ (τ₂ - τ₁) = 2 ^ (R - τ₁) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, hx₁_div]
      exact hsp₂.2.2.2 τ₁ hsp₁.1 hlt (by rw [hrel]; exact hsp₁.2.2.1)
    · subst heq
      have : q₁ = q₂ := by rw [← hx₁_div, hx₂_div]
      exact hne (by simp [this])
    · have hrel : q₁ / 2 ^ (τ₁ - τ₂) = q₂ := by
        rw [← hx₁_div, Nat.div_div_eq_div_mul]
        have hpow : 2 ^ (R - τ₁) * 2 ^ (τ₁ - τ₂) = 2 ^ (R - τ₂) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, hx₂_div]
      exact hsp₁.2.2.2 τ₂ hsp₂.1 hgt (by rw [hrel]; exact hsp₂.2.2.1)
  have hcard_blk : ∀ p ∈ stopPrefixSet L R, (block p).card = 2 ^ (R - p.1) := by
    intro p _
    dsimp only [block]
    rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  calc ∑ p ∈ stopPrefixSet L R, 2 ^ (R - p.1)
      = ∑ p ∈ stopPrefixSet L R, (block p).card :=
        Finset.sum_congr rfl fun p hp => (hcard_blk p hp).symm
    _ = ((stopPrefixSet L R).biUnion block).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range (2 ^ R)).card := Finset.card_le_card hsub
    _ = 2 ^ R := Finset.card_range _

/-- **Exact 2-Regime Exponential `3`-Adic Fourier Decay Theorem (`normDft3_twistedVec_bound`)**:
for EVERY `j ≥ 1`, `1 ≤ L ≤ R`, `W, K₀ : ℕ`, and EVERY primitive frequency `ξ : ZMod (3^j)`
(`¬ (3 ∣ ξ.val)`):
`‖normDft3 j (twistedVecZMod L W R j) ξ‖ ≤ (9/10)^(W / 2) + (1 - 2^(-L))^(R / L) + 2^(-K₀) + 12 * 2^(R + W + K₀) / 3^(j - 1)`! -/
theorem normDft3_twistedVec_bound {L W R K₀ j : ℕ} (hj : 1 ≤ j) (hLR : L ≤ R)
    {ξ : ZMod (3 ^ j)} (hprim : ¬ (3 ∣ ξ.val)) :
    ‖normDft3 j (twistedVecZMod L W R j) ξ‖ ≤
      (9 / 10 : ℝ) ^ (W / 2) +
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) +
        ((2 : ℝ) ^ K₀)⁻¹ +
        12 * (2 : ℝ) ^ (R + W + K₀) / (3 : ℝ) ^ (j - 1) := by
  let Np : ℕ := 3 ^ (j - 1)
  let N : ℕ := 3 ^ j
  have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
  have hNpR_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp_pos
  have hpow : 3 * Np = N := by dsimp only [Np, N]; rw [← pow_succ']; congr 1; omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  -- Step 1: Exact fiber-sum reduction over `d ∈ Fin 3` for `3 ∤ ξ.val`:
  -- `normDft3 j v* ξ = - (1 / Np) * ∑_{a < Np} e3 j (ξ * a) * ω^(ξ * twistedShift(a))`.
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hω_pow_mod : ∀ n : ℕ, ω ^ n = ω ^ (n % 3) := by
    intro n
    have hdm := (Nat.div_add_mod n 3).symm
    conv_lhs => rw [hdm, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hξ_mod3 : ξ.val % 3 = 1 ∨ ξ.val % 3 = 2 := by
    have : ξ.val % 3 ≠ 0 := fun h => hprim (Nat.dvd_of_mod_eq_zero h)
    omega
  have hωξ_ne1 : ω ^ ξ.val ≠ 1 := by
    rw [hω_pow_mod]
    have hre1 : (ω ^ 1).re = -1 / 2 := by
      rw [pow_one]; dsimp only [ω]
      have : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
      have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hre2 : (ω ^ 2).re = -1 / 2 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = ↑(4 * Real.pi / 3) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
      have h4 : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
      rw [h4, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    rcases hξ_mod3 with h | h <;> rw [h] <;> intro h1
    · have hc := congrArg Complex.re h1
      rw [hre1, Complex.one_re] at hc; norm_num at hc
    · have hc := congrArg Complex.re h1
      rw [hre2, Complex.one_re] at hc; norm_num at hc
  have hsum_ωξ : 1 + ω ^ ξ.val + (ω ^ ξ.val) ^ 2 = 0 := by
    have hmul : (ω ^ ξ.val - 1) * (1 + ω ^ ξ.val + (ω ^ ξ.val) ^ 2) = (ω ^ ξ.val) ^ 3 - 1 := by ring
    have h3 : (ω ^ ξ.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
    rw [h3, sub_self] at hmul
    rcases mul_eq_zero.mp hmul with hz | hz
    · exact absurd (sub_eq_zero.mp hz) hωξ_ne1
    · exact hz
  -- Signed representative `ξs ∈ (-N/2, N/2]` with `α := ξs / N ∈ [-1/2, 1/2]`:
  let ξs : ℤ := if 2 * ξ.val ≤ N then (ξ.val : ℤ) else (ξ.val : ℤ) - (N : ℤ)
  set α : ℝ := (ξs : ℝ) / (N : ℝ)
  have hα_le_half : |α| ≤ 1 / 2 := by
    have hξlt : ξ.val < N := ZMod.val_lt ξ
    dsimp only [α, ξs]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hNR_pos, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have hleR : 2 * (ξ.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      exact (div_le_div_iff₀ hNR_pos (by norm_num)).mpr (by linarith only [hleR])
    · rw [abs_div, abs_of_pos hNR_pos, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      have h1 : (ξ.val : ℝ) - (N : ℝ) ≤ 0 := by
        have : (ξ.val : ℝ) < (N : ℝ) := by exact_mod_cast hξlt
        linarith only [this]
      rw [abs_of_nonpos h1]
      have h2 : 2 * ((N : ℝ) - (ξ.val : ℝ)) ≤ (N : ℝ) := by
        have : (N : ℝ) < 2 * (ξ.val : ℝ) := by exact_mod_cast (by omega : N < 2 * ξ.val)
        linarith only [this]
      exact (div_le_div_iff₀ hNR_pos (by norm_num)).mpr (by linarith only [h2])
  have hα_ne0 : α ≠ 0 := by
    have hξne : ξ.val ≠ 0 := fun h => hprim (by rw [h]; exact dvd_zero 3)
    have hξlt : ξ.val < N := ZMod.val_lt ξ
    dsimp only [α, ξs]
    apply div_ne_zero _ (ne_of_gt hNR_pos)
    split_ifs with hle
    · exact Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hξne)
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hξlt))
  have he3_eq_α : ∀ a : ℕ,
      e3 j (ξ * (a : ZMod N)) = Complex.exp (↑(2 * Real.pi * α * (a : ℝ)) * Complex.I) := by
    intro a
    have hcast : ξ * (a : ZMod N) = ((ξ.val * a : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hcast, e3_natCast]
    dsimp only [α, ξs, N]
    split_ifs with hle
    · congr 1; push_cast; ring
    · have hexp_diff :
          2 * Real.pi * Complex.I * ((ξ.val * a : ℕ) : ℂ) / ((3 ^ j : ℕ) : ℂ) =
            ↑(2 * Real.pi * (((((ξ.val : ℤ) - (3 ^ j : ℤ) : ℤ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (a : ℝ))) * Complex.I +
              ((a : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNC : ((3 ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (by decide)))
        push_cast; field_simp [hNC]; ring
      have hrearr : 2 * Real.pi * ((((ξ.val : ℤ) - ((3 ^ j : ℕ) : ℤ) : ℤ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (a : ℝ) =
          2 * Real.pi * (((((ξ.val : ℤ) - (3 ^ j : ℤ) : ℤ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (a : ℝ)) := by
        push_cast; ring
      rw [hrearr, hexp_diff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  -- Exact norm of `normDft3 j (twistedVecZMod L W R j) ξ`:
  have hdft_norm :
      ‖normDft3 j (twistedVecZMod L W R j) ξ‖ =
        (1 / (Np : ℝ)) *
          ‖∑ a ∈ Finset.range Np,
            Complex.exp (↑(2 * Real.pi * α * (a : ℝ)) * Complex.I) *
              ω ^ (ξ.val * (twistedShift L W R Np a).val)‖ := by
    unfold normDft3 dft3 twistedVecZMod
    -- Re-index `x : ZMod N` via `fiberEquiv3 hj : Fin Np × Fin 3 ≃ Fin N`:
    let eZ : Fin N ≃ ZMod N :=
      { toFun := fun y => (y.val : ZMod N)
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun y => Fin.ext (ZMod.val_cast_of_lt y.isLt)
        right_inv := fun x => ZMod.natCast_zmod_val x }
    have hval_eZ : ∀ y : Fin N, (eZ y).val = y.val := fun y => ZMod.val_cast_of_lt y.isLt
    have hsum_eq :
        ∑ x : ZMod N, (twistedVec L W R j ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 j (ξ * x) =
        ∑ a : Fin Np,
          Complex.exp (↑(2 * Real.pi * α * (a.val : ℝ)) * Complex.I) *
            ((-3 : ℂ) * ω ^ (ξ.val * (twistedShift L W R Np a.val).val)) := by
      rw [← Equiv.sum_comp eZ, ← Equiv.sum_comp (fiberEquiv3 hj), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      set s : ℕ := (twistedShift L W R Np a.val).val
      have hs_lt : s < 3 := ZMod.val_lt _
      have hterm : ∀ d : Fin 3,
          (twistedVec L W R j ⟨(eZ (fiberEquiv3 hj (a, d))).val, ZMod.val_lt _⟩ : ℂ) *
            e3 j (ξ * eZ (fiberEquiv3 hj (a, d))) =
          Complex.exp (↑(2 * Real.pi * α * (a.val : ℝ)) * Complex.I) *
            ((if d.val = s then (-2 : ℂ) else 1) * (ω ^ ξ.val) ^ d.val) := by
        intro d
        have hv : (eZ (fiberEquiv3 hj (a, d))).val = a.val + d.val * Np := hval_eZ _
        have hfin : (⟨(eZ (fiberEquiv3 hj (a, d))).val, ZMod.val_lt _⟩ : Fin N) =
            fiberEquiv3 hj (a, d) := Fin.ext hv
        rw [hfin]
        have htv : twistedVec L W R j (fiberEquiv3 hj (a, d)) = if d.val = s then -2 else 1 := by
          unfold twistedVec fiberEquiv3
          have hdiv : (a.val + d.val * Np) / Np = d.val := by
            rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
          have hmod : (a.val + d.val * Np) % Np = a.val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
          change (if (a.val + d.val * Np) / Np =
              (twistedShift L W R Np ((a.val + d.val * Np) % Np)).val then -2 else 1) = _
          rw [hdiv, hmod]
        have heZ_cast : eZ (fiberEquiv3 hj (a, d)) = ((a.val + d.val * Np : ℕ) : ZMod N) := by
          rw [← hv, ZMod.natCast_zmod_val]
        have he3_split : e3 j (ξ * eZ (fiberEquiv3 hj (a, d))) =
            Complex.exp (↑(2 * Real.pi * α * (a.val : ℝ)) * Complex.I) * (ω ^ ξ.val) ^ d.val := by
          rw [heZ_cast, Nat.cast_add, mul_add, e3_add, he3_eq_α]
          congr 1
          have h2 : ξ * ((d.val * Np : ℕ) : ZMod N) = ((ξ.val * d.val * Np : ℕ) : ZMod N) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [h2, e3_natCast]
          dsimp only [ω]
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          congr 1
          have hNpC : ((Np : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNp_pos)
          have hNC_eq : ((3 ^ j : ℕ) : ℂ) = 3 * ((Np : ℕ) : ℂ) := by exact_mod_cast hpow.symm
          rw [hNC_eq]; push_cast; field_simp [hNpC]
        rw [htv, he3_split]
        split_ifs <;> push_cast <;> ring
      have hterm' :
          ∑ d : Fin 3,
            (twistedVec L W R j ⟨(eZ (fiberEquiv3 hj (a, d))).val, ZMod.val_lt _⟩ : ℂ) *
              e3 j (ξ * eZ (fiberEquiv3 hj (a, d))) =
          Complex.exp (↑(2 * Real.pi * α * (a.val : ℝ)) * Complex.I) *
            ∑ d : Fin 3, (if d.val = s then (-2 : ℂ) else 1) * (ω ^ ξ.val) ^ d.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => hterm d
      rw [hterm']
      congr 1
      rw [Fin.sum_univ_three]
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs_cases with hs | hs | hs <;> (rw [hs]; norm_num; try rw [pow_mul]) <;>
        linear_combination hsum_ωξ
    rw [hsum_eq]
    have hfactor :
        ∑ a : Fin Np,
          Complex.exp (↑(2 * Real.pi * α * (a.val : ℝ)) * Complex.I) *
            ((-3 : ℂ) * ω ^ (ξ.val * (twistedShift L W R Np a.val).val)) =
        (-3 : ℂ) * ∑ a ∈ Finset.range Np,
          Complex.exp (↑(2 * Real.pi * α * (a : ℝ)) * Complex.I) *
            ω ^ (ξ.val * (twistedShift L W R Np a).val) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_; ring
    rw [hfactor, ← mul_assoc, norm_mul]
    have hcoeff : ‖(((N : ℕ) : ℂ))⁻¹ * (-3 : ℂ)‖ = 1 / (Np : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_neg, Complex.norm_ofNat]
      have hNR : (N : ℝ) = 3 * (Np : ℝ) := by exact_mod_cast hpow.symm
      rw [hNR]; field_simp [ne_of_gt hNpR_pos]
    rw [hcoeff]
  rw [hdft_norm]
  -- Step 2: Partition `Finset.range Np` into `HitSet` (`hasZeroBlock`) and `MissSet` (`¬ hasZeroBlock`):
  let HitSet := (Finset.range Np).filter fun a => hasZeroBlock L Np a (cobStopTime L R Np a)
  let MissSet := (Finset.range Np).filter fun a => ¬ hasZeroBlock L Np a (cobStopTime L R Np a)
  let f : ℕ → ℂ := fun a =>
    Complex.exp (↑(2 * Real.pi * α * (a : ℝ)) * Complex.I) *
      ω ^ (ξ.val * (twistedShift L W R Np a).val)
  have hf_norm : ∀ a : ℕ, ‖f a‖ = 1 := fun a => by
    dsimp only [f, ω]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
    have : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hpart : ∑ a ∈ Finset.range Np, f a = ∑ a ∈ HitSet, f a + ∑ a ∈ MissSet, f a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Np)
      (fun a => hasZeroBlock L Np a (cobStopTime L R Np a))]
  -- Bound `MissSet` via `cobBadSet_card_le` with `V_max := 0`:
  have hmiss_sub : MissSet ⊆ cobBadSet L R 0 Np := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_r, hno⟩
    exact Finset.mem_filter.mpr ⟨ha_r, fun h => hno h.2.1⟩
  have hcop2 : Nat.Coprime 2 Np := (by decide : Nat.Coprime 2 3).pow_right (j - 1)
  have hmiss_bd : (1 / (Np : ℝ)) * ‖∑ a ∈ MissSet, f a‖ ≤
      (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) + 3 * (2 : ℝ) ^ R / (Np : ℝ) := by
    have h1 : ‖∑ a ∈ MissSet, f a‖ ≤ (MissSet.card : ℝ) := by
      calc ‖∑ a ∈ MissSet, f a‖ ≤ ∑ a ∈ MissSet, ‖f a‖ := norm_sum_le _ _
        _ = ∑ _ ∈ MissSet, (1 : ℝ) := Finset.sum_congr rfl fun a _ => hf_norm a
        _ = (MissSet.card : ℝ) := by simp
    have h2 : (MissSet.card : ℝ) ≤ ((cobBadSet L R 0 Np).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hmiss_sub
    have h3 := cobBadSet_card_le (V_max := 0) hLR hNp_pos hcop2
    simp only [Nat.cast_zero, zero_div, zero_add] at h3
    calc (1 / (Np : ℝ)) * ‖∑ a ∈ MissSet, f a‖
        ≤ (1 / (Np : ℝ)) * ((cobBadSet L R 0 Np).card : ℝ) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = ((cobBadSet L R 0 Np).card : ℝ) / (Np : ℝ) := by ring
      _ ≤ (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) + 3 * (2 : ℝ) ^ R / (Np : ℝ) := h3
  -- Step 3: Exact partition of `HitSet` over `(τ, q) ∈ stopPrefixSet L R` and `u ∈ range (2^W)`:
  let subI : (Σ _ : ℕ, ℕ) → ℕ → Finset ℕ := fun p u =>
    Finset.Ico (dyadEnd Np (p.1 + W) (2 ^ W * p.2 + u))
      (dyadEnd Np (p.1 + W) (2 ^ W * p.2 + u + 1))
  have hmem_subI : ∀ p ∈ stopPrefixSet L R, ∀ u ∈ Finset.range (2 ^ W), ∀ a : ℕ,
      a ∈ subI p u ↔
        a ∈ HitSet ∧ cobStopTime L R Np a = p.1 ∧
          dyadQuot Np p.1 a = p.2 ∧ dyadQuot Np (p.1 + W) a = 2 ^ W * p.2 + u := by
    intro ⟨τ, q⟩ hp u hu a
    rcases Finset.mem_sigma.mp hp with ⟨hτI, hqF⟩
    have hτL : L ≤ τ := (Finset.mem_Icc.mp hτI).1
    have hτR : τ ≤ R := (Finset.mem_Icc.mp hτI).2
    have hsp := (Finset.mem_filter.mp hqF).2
    have huW : u < 2 ^ W := Finset.mem_range.mp hu
    have hk_lt : 2 ^ W * q + u < 2 ^ (τ + W) := by
      have hpow2 : 2 ^ (τ + W) = 2 ^ W * 2 ^ τ := by rw [pow_add, mul_comm]
      rw [hpow2]; nlinarith only [hsp.2.1, huW]
    dsimp only [subI]
    rw [← dyadQuot_eq_iff_mem_Ico hNp_pos hk_lt]
    constructor
    · rintro ⟨ha_lt, hqW⟩
      have hqτ : dyadQuot Np τ a = q := by
        rw [dyadQuot_prefix hNp_pos (Nat.le_add_right τ W), hqW]
        have hsub : τ + W - τ = W := by omega
        rw [hsub, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt huW, add_zero]
      have hhitτ : hasZeroBlock L Np a τ :=
        (hasZeroBlock_iff_dyadQuot_mod hNp_pos).mpr ⟨hτL, by rw [hqτ]; exact hsp.2.2.1⟩
      have hmin : ∀ r, L ≤ r → r < τ → ¬ hasZeroBlock L Np a r := by
        intro r hLr hrτ hbad
        have hmod := ((hasZeroBlock_iff_dyadQuot_mod hNp_pos).mp hbad).2
        rw [dyadQuot_prefix hNp_pos (le_of_lt hrτ), hqτ] at hmod
        exact hsp.2.2.2 r hLr hrτ hmod
      have hstop : cobStopTime L R Np a = τ := cobStopTime_eq_of_spec hτL hτR hhitτ hmin
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, by rwa [hstop]⟩, hstop, hqτ, hqW⟩
    · rintro ⟨haH, _, _, hqW⟩
      exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp haH).1, hqW⟩
  have hHit_eq : ∑ a ∈ HitSet, f a =
      ∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a := by
    have hbiU : HitSet = (stopPrefixSet L R).biUnion fun p => (Finset.range (2 ^ W)).biUnion (subI p) := by
      ext a
      rw [Finset.mem_biUnion]
      constructor
      · intro ha
        rcases Finset.mem_filter.mp ha with ⟨ha_r, hhit⟩
        have ha_lt : a < Np := Finset.mem_range.mp ha_r
        set τ := cobStopTime L R Np a
        set q := dyadQuot Np τ a
        have hτL : L ≤ τ := cobStopTime_ge L R Np a hLR
        have hτR : τ ≤ R := cobStopTime_le L R Np a hLR
        have hq_lt : q < 2 ^ τ := (Nat.div_lt_iff_lt_mul hNp_pos).mpr
          (Nat.mul_lt_mul_of_pos_left ha_lt (Nat.two_pow_pos τ))
        have hq_mod : q % 2 ^ L = 0 := ((hasZeroBlock_iff_dyadQuot_mod hNp_pos).mp hhit).2
        have hq_min : ∀ r, L ≤ r → r < τ → (q / 2 ^ (τ - r)) % 2 ^ L ≠ 0 := by
          intro r hLr hrτ h0
          have hbad : hasZeroBlock L Np a r :=
            (hasZeroBlock_iff_dyadQuot_mod hNp_pos).mpr ⟨hLr, by rwa [dyadQuot_prefix hNp_pos (le_of_lt hrτ)]⟩
          exact cobStopTime_min hLr hrτ hbad
        have hp_mem : (⟨τ, q⟩ : Σ _ : ℕ, ℕ) ∈ stopPrefixSet L R :=
          Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hτL, hτR⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hτL, hq_lt, hq_mod, hq_min⟩⟩
        set u := dyadQuot Np (τ + W) a % 2 ^ W
        have hu_lt : u < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
        have hqW : dyadQuot Np (τ + W) a = 2 ^ W * q + u := by
          have hpre := dyadQuot_prefix (a := a) hNp_pos (Nat.le_add_right τ W)
          have hsub : τ + W - τ = W := by omega
          rw [hsub] at hpre
          dsimp only [q, u]
          rw [hpre]
          exact (Nat.div_add_mod _ (2 ^ W)).symm
        refine ⟨⟨τ, q⟩, hp_mem, Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu_lt, ?_⟩⟩
        exact (hmem_subI ⟨τ, q⟩ hp_mem u (Finset.mem_range.mpr hu_lt) a).mpr ⟨ha, rfl, rfl, hqW⟩
      · rintro ⟨p, hp, haU⟩
        rcases Finset.mem_biUnion.mp haU with ⟨u, hu, haI⟩
        exact ((hmem_subI p hp u hu a).mp haI).1
    have hdisj_outer : Set.PairwiseDisjoint (stopPrefixSet L R : Set (Σ _ : ℕ, ℕ))
        (fun p => (Finset.range (2 ^ W)).biUnion (subI p)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_biUnion.mp ha₁ with ⟨u₁, hu₁, hI₁⟩
      rcases Finset.mem_biUnion.mp ha₂ with ⟨u₂, hu₂, hI₂⟩
      have h1 := (hmem_subI p₁ hp₁ u₁ hu₁ a).mp hI₁
      have h2 := (hmem_subI p₂ hp₂ u₂ hu₂ a).mp hI₂
      rcases p₁ with ⟨τ₁, q₁⟩
      rcases p₂ with ⟨τ₂, q₂⟩
      dsimp only at h1 h2
      have hτeq : τ₁ = τ₂ := by rw [← h1.2.1, h2.2.1]
      subst hτeq
      have hqeq : q₁ = q₂ := by rw [← h1.2.2.1, h2.2.2.1]
      exact hne (by simp [hqeq])
    have hdisj_inner : ∀ p ∈ stopPrefixSet L R,
        Set.PairwiseDisjoint (Finset.range (2 ^ W) : Set ℕ) (subI p) := by
      intro p hp u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a hI₁ hI₂
      have h1 := ((hmem_subI p hp u₁ hu₁ a).mp hI₁).2.2.2
      have h2 := ((hmem_subI p hp u₂ hu₂ a).mp hI₂).2.2.2
      exact hne (by omega)
    rw [hbiU, Finset.sum_biUnion hdisj_outer]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact Finset.sum_biUnion (hdisj_inner p hp)
  -- Helper: number of stopping prefixes `≤ 2^R` and sum of `2^(-τ) ≤ 1`:
  have hwt := stopPrefixSet_weight_le L R
  have hcard_pref : (stopPrefixSet L R).card ≤ 2 ^ R := by
    calc (stopPrefixSet L R).card
        = ∑ _ ∈ stopPrefixSet L R, 1 := by simp
      _ ≤ ∑ p ∈ stopPrefixSet L R, 2 ^ (R - p.1) :=
          Finset.sum_le_sum fun p _ => Nat.one_le_pow _ 2 (by decide)
      _ ≤ 2 ^ R := hwt
  have hsum_inv2 : ∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹ ≤ 1 := by
    have hmul : (2 : ℝ) ^ R * ∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹ ≤ (2 : ℝ) ^ R := by
      rw [Finset.mul_sum]
      have hterm : ∀ p ∈ stopPrefixSet L R,
          (2 : ℝ) ^ R * ((2 : ℝ) ^ p.1)⁻¹ = (2 : ℝ) ^ (R - p.1) := by
        intro p hp
        have hle : p.1 ≤ R := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2
        have hsplit : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - p.1) * (2 : ℝ) ^ p.1 := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rw [Finset.sum_congr rfl hterm]
      exact_mod_cast hwt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
    nlinarith only [hmul, hpos]
  -- Step 4: Two-regime bound on `(1 / Np) * ‖∑ a ∈ HitSet, f a‖`!
  have hhit_bd : (1 / (Np : ℝ)) * ‖∑ a ∈ HitSet, f a‖ ≤
      (9 / 10 : ℝ) ^ (W / 2) + ((2 : ℝ) ^ K₀)⁻¹ + 9 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := by
    rw [hHit_eq]
    -- On each `subI p u`, `twistedShift` is CONSTANT:
    have hconst : ∀ p ∈ stopPrefixSet L R, ∀ u ∈ Finset.range (2 ^ W), ∀ a ∈ subI p u,
        twistedShift L W R Np a =
          (-1 : ZMod 3) ^ (p.1 - 1) * ((p.2 + lowBitTotal W u : ℕ) : ZMod 3) := by
      intro p hp u hu a ha
      have hm := (hmem_subI p hp u hu a).mp ha
      have htw : twistBitTotal W Np p.1 a = lowBitTotal W u :=
        twistBitTotal_eq_lowBitTotal hNp_pos (Finset.mem_range.mp hu) (by rw [hm.2.2.1]; exact hm.2.2.2)
      unfold twistedShift
      rw [hm.2.1, hm.2.2.1, htw]
    by_cases hhigh : (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) ≤ |α|
    · -- REGIME 1 (High frequency): pure geometric series bound `≤ 1 / (2 * |α|)` on every `subI p u`!
      have hsub_bd : ∀ p ∈ stopPrefixSet L R, ∀ u ∈ Finset.range (2 ^ W),
          ‖∑ a ∈ subI p u, f a‖ ≤ 1 / (2 * |α|) := by
        intro p hp u hu
        set c : ℂ := ω ^ (ξ.val * ((-1 : ZMod 3) ^ (p.1 - 1) * ((p.2 + lowBitTotal W u : ℕ) : ZMod 3)).val)
        have hc_norm : ‖c‖ = 1 := by
          dsimp only [c, ω]
          rw [norm_pow]
          have : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
        have hrew : ∑ a ∈ subI p u, f a =
            (∑ a ∈ subI p u, Complex.exp (↑(2 * Real.pi * α * (a : ℝ)) * Complex.I)) * c := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          dsimp only [f, c]
          rw [hconst p hp u hu a ha]
        rw [hrew, norm_mul, hc_norm, mul_one]
        exact norm_sum_exp_Ico_le hα_ne0 hα_le_half _ _
      have hsum_bd : ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
          (2 : ℝ) ^ (R + W) * (1 / (2 * |α|)) := by
        calc ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖
            ≤ ∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ‖∑ a ∈ subI p u, f a‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ _ ∈ stopPrefixSet L R, ∑ _ ∈ Finset.range (2 ^ W), (1 / (2 * |α|)) :=
              Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun u hu => hsub_bd p hp u hu
          _ = ((stopPrefixSet L R).card : ℝ) * (2 : ℝ) ^ W * (1 / (2 * |α|)) := by
              simp [mul_assoc]
          _ ≤ (2 : ℝ) ^ R * (2 : ℝ) ^ W * (1 / (2 * |α|)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hcard_pref
          _ = (2 : ℝ) ^ (R + W) * (1 / (2 * |α|)) := by rw [pow_add]
      have h1 : (1 / (Np : ℝ)) * ((2 : ℝ) ^ (R + W) * (1 / (2 * |α|))) ≤ ((2 : ℝ) ^ K₀)⁻¹ := by
        have hpos_α : 0 < |α| := abs_pos.mpr hα_ne0
        have hmul : (2 : ℝ) ^ (R + W + K₀) ≤ |α| * (Np : ℝ) := (div_le_iff₀ hNpR_pos).mp hhigh
        have hpow_split : (2 : ℝ) ^ (R + W + K₀) = (2 : ℝ) ^ (R + W) * (2 : ℝ) ^ K₀ := by
          rw [pow_add]
        rw [hpow_split] at hmul
        have hdiv : (2 : ℝ) ^ (R + W) / ((Np : ℝ) * (2 * |α|)) ≤ ((2 : ℝ) ^ K₀)⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hmul, hNpR_pos, hpos_α]
        calc (1 / (Np : ℝ)) * ((2 : ℝ) ^ (R + W) * (1 / (2 * |α|)))
            = (2 : ℝ) ^ (R + W) / ((Np : ℝ) * (2 * |α|)) := by ring
          _ ≤ ((2 : ℝ) ^ K₀)⁻¹ := hdiv
      have hmain : (1 / (Np : ℝ)) *
          ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
          ((2 : ℝ) ^ K₀)⁻¹ :=
        (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans h1
      have hnn1 : 0 ≤ (9 / 10 : ℝ) ^ (W / 2) := by positivity
      have hnn2 : 0 ≤ 9 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := by positivity
      linarith only [hmain, hnn1, hnn2]
    · -- REGIME 2 (Low / Mid frequency): exact finite Riesz product on every stopping cylinder!
      have hα_lt : |α| < (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := lt_of_not_ge hhigh
      -- Fix a stopping prefix `p = (τ, q)` and compare each `subI p u` with its exact uniform grid:
      have hcyl : ∀ p ∈ stopPrefixSet L R,
          ‖∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
            ((Np : ℝ) / (2 : ℝ) ^ p.1) * (9 / 10 : ℝ) ^ (W / 2) +
              (2 : ℝ) ^ W * (1 + 2 * Real.pi * |α| * ((Np : ℝ) / (2 : ℝ) ^ (p.1 + W))) := by
        intro p hp
        set τ : ℕ := p.1
        set q : ℕ := p.2
        set m : ℕ := τ + W
        set M₀ : ℕ := Np / 2 ^ m
        set L₀ : ℝ := (Np : ℝ) / (2 : ℝ) ^ m
        have hM₀_le : (M₀ : ℝ) ≤ L₀ := by
          dsimp only [M₀, L₀]
          exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self Np (2 ^ m))
        -- Sign `σ ∈ {1, -1}` encoding `ξ.val * (-1)^(τ - 1) mod 3`:
        set z_sgn : ZMod 3 := (ξ.val : ZMod 3) * (-1 : ZMod 3) ^ (τ - 1)
        have hz_ne0 : z_sgn ≠ 0 := by
          intro hz
          have hsq : ((-1 : ZMod 3) ^ 2) = 1 := by decide
          have hmul : (ξ.val : ZMod 3) = 0 := by
            have h1 := congrArg (fun z : ZMod 3 => z * (-1 : ZMod 3) ^ (τ - 1)) hz
            dsimp only [z_sgn] at h1
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, hsq, one_pow, mul_one, zero_mul] at h1
            exact h1
          exact hprim ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hmul)
        let σ : ℝ := if z_sgn = 1 then 1 else -1
        have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
        have hz_cases : z_sgn = 1 ∨ z_sgn = 2 := by
          have hv := ZMod.val_lt z_sgn
          have hv0 : z_sgn.val ≠ 0 := fun h => hz_ne0 (by rw [← ZMod.natCast_zmod_val z_sgn, h]; rfl)
          have h12 : z_sgn.val = 1 ∨ z_sgn.val = 2 := by omega
          rcases h12 with h | h
          · left; rw [← ZMod.natCast_zmod_val z_sgn, h]; rfl
          · right; rw [← ZMod.natCast_zmod_val z_sgn, h]; rfl
        -- Common base phase `phase₀` independent of `u`:
        set phase₀ : ℂ :=
          Complex.exp (↑(2 * Real.pi * α * ((2 ^ W * q : ℕ) : ℝ) * L₀) * Complex.I) *
            ω ^ (z_sgn.val * q)
        have hphase₀_norm : ‖phase₀‖ = 1 := by
          dsimp only [phase₀, ω]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
          have : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
        -- Common inner sum `S₀ := ∑_{k < M₀} exp(2π i α k)` (with `‖S₀‖ ≤ M₀ ≤ L₀`):
        set S₀ : ℂ := ∑ k ∈ Finset.range M₀, Complex.exp (↑(2 * Real.pi * α * (k : ℝ)) * Complex.I)
        have hS₀_norm : ‖S₀‖ ≤ (M₀ : ℝ) := by
          calc ‖S₀‖ ≤ ∑ k ∈ Finset.range M₀, ‖Complex.exp (↑(2 * Real.pi * α * (k : ℝ)) * Complex.I)‖ :=
                norm_sum_le _ _
            _ = ∑ _ ∈ Finset.range M₀, (1 : ℝ) :=
                Finset.sum_congr rfl fun _ _ => Complex.norm_exp_ofReal_mul_I _
            _ = (M₀ : ℝ) := by simp
        -- Exact phase rewrite for `ω^(ξ.val * (twistedShift ...).val)`:
        have hω_shift : ∀ u : ℕ,
            ω ^ (ξ.val * ((-1 : ZMod 3) ^ (τ - 1) * ((q + lowBitTotal W u : ℕ) : ZMod 3)).val) =
              ω ^ (z_sgn.val * q) *
                Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ)) * Complex.I) := by
          intro u
          have hmod3 : (ξ.val * ((-1 : ZMod 3) ^ (τ - 1) * ((q + lowBitTotal W u : ℕ) : ZMod 3)).val) % 3 =
              (z_sgn.val * q + z_sgn.val * lowBitTotal W u) % 3 := by
            have hz1 : (((ξ.val * ((-1 : ZMod 3) ^ (τ - 1) * ((q + lowBitTotal W u : ℕ) : ZMod 3)).val : ℕ) : ZMod 3)) =
                ((z_sgn.val * q + z_sgn.val * lowBitTotal W u : ℕ) : ZMod 3) := by
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              dsimp only [z_sgn]
              ring
            have hval := congrArg ZMod.val hz1
            simpa only [ZMod.val_natCast] using hval
          rw [hω_pow_mod, hmod3, ← hω_pow_mod, pow_add]
          congr 1
          dsimp only [ω, σ]
          rw [← Complex.exp_nat_mul]
          rcases hz_cases with hz1 | hz2
          · simp only [hz1, ↓reduceIte, ZMod.val_one, one_mul]
            congr 1; push_cast; ring
          · have hval2 : z_sgn.val = 2 := by rw [hz2]; decide
            have hne : z_sgn ≠ 1 := by rw [hz2]; decide
            rw [hval2]
            have hσ_eq : (if z_sgn = 1 then (1 : ℝ) else -1) = -1 := by
              split_ifs with hc
              · exact absurd hc hne
              · rfl
            rw [hσ_eq]
            have hexp2 :
                ((2 * lowBitTotal W u : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
                  ↑(-1 * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ)) * Complex.I +
                    ((lowBitTotal W u : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [hexp2, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        -- Compare each `u`-interval sum `∑_{a ∈ subI p u} f a` to `phase₀ * S₀ * exp(...)`:
        let mainTerm : ℕ → ℂ := fun u =>
          phase₀ * S₀ *
            Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ) +
              2 * Real.pi * (α * L₀) * (u : ℝ)) * Complex.I)
        have hdiff_u : ∀ u ∈ Finset.range (2 ^ W),
            ‖(∑ a ∈ subI p u, f a) - mainTerm u‖ ≤ 1 + 2 * Real.pi * |α| * L₀ := by
          intro u hu
          set k : ℕ := 2 ^ W * q + u
          set aL : ℕ := dyadEnd Np m k
          set aR : ℕ := dyadEnd Np m (k + 1)
          have hlen_ge : M₀ ≤ aR - aL := by
            dsimp only [M₀, aL, aR, dyadEnd]
            have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
            have h1 : (k + 1) * Np + 2 ^ m - 1 = (k * Np + 2 ^ m - 1) + Np := by
              rw [Nat.succ_mul]; omega
            rw [h1]
            have hdiv : (k * Np + 2 ^ m - 1) / 2 ^ m + Np / 2 ^ m ≤
                ((k * Np + 2 ^ m - 1) + Np) / 2 ^ m := Nat.div_add_div_le_add_div
            omega
          have hlen_le : aR - aL ≤ M₀ + 1 := by
            dsimp only [M₀, aL, aR, dyadEnd]
            have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
            have h1 : (k + 1) * Np + 2 ^ m - 1 = (k * Np + 2 ^ m - 1) + Np := by
              rw [Nat.succ_mul]; omega
            rw [h1]
            have hdm1 := Nat.div_add_mod (k * Np + 2 ^ m - 1) (2 ^ m)
            have hdm2 := Nat.div_add_mod Np (2 ^ m)
            have hr1 := Nat.mod_lt (k * Np + 2 ^ m - 1) h2m
            have hr2 := Nat.mod_lt Np h2m
            have hlt : (k * Np + 2 ^ m - 1) + Np <
                ((k * Np + 2 ^ m - 1) / 2 ^ m + Np / 2 ^ m + 2) * 2 ^ m := by
              nlinarith only [hdm1, hdm2, hr1, hr2]
            have hdiv_lt : ((k * Np + 2 ^ m - 1) + Np) / 2 ^ m <
                (k * Np + 2 ^ m - 1) / 2 ^ m + Np / 2 ^ m + 2 :=
              (Nat.div_lt_iff_lt_mul h2m).mpr hlt
            have hle_sum : ((k * Np + 2 ^ m - 1) + Np) / 2 ^ m ≤
                (Np / 2 ^ m + 1) + (k * Np + 2 ^ m - 1) / 2 ^ m := by
              have := Nat.lt_succ_iff.mp hdiv_lt; omega
            exact Nat.sub_le_of_le_add hle_sum
          have haL_le_aR : aL + M₀ ≤ aR := by
            have haL_le : aL ≤ aR := by
              dsimp only [aL, aR, dyadEnd]
              exact Nat.div_le_div_right
                (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right Np (Nat.le_succ k)) _) 1)
            omega
          have hdist_aL : |(aL : ℝ) - (k : ℝ) * L₀| ≤ 1 := by
            have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            have h2mN : 0 < 2 ^ m := Nat.two_pow_pos m
            have hlo : k * Np ≤ aL * 2 ^ m := by
              dsimp only [aL, dyadEnd]
              have hdm := Nat.div_add_mod (k * Np + 2 ^ m - 1) (2 ^ m)
              have hr := Nat.mod_lt (k * Np + 2 ^ m - 1) h2mN
              have h1 : k * Np ≤ k * Np + 2 ^ m - 1 := by omega
              rw [mul_comm _ (2 ^ m)]
              omega
            have hhi : aL * 2 ^ m ≤ k * Np + 2 ^ m := by
              dsimp only [aL, dyadEnd]
              have := Nat.div_mul_le_self (k * Np + 2 ^ m - 1) (2 ^ m)
              omega
            have hloR : (k : ℝ) * (Np : ℝ) ≤ (aL : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hlo
            have hhiR : (aL : ℝ) * (2 : ℝ) ^ m ≤ (k : ℝ) * (Np : ℝ) + (2 : ℝ) ^ m := by exact_mod_cast hhi
            have hlo' : (k : ℝ) * L₀ ≤ (aL : ℝ) := by
              dsimp only [L₀]; rw [← mul_div_assoc]; exact (div_le_iff₀ h2m).mpr hloR
            have hhi' : (aL : ℝ) ≤ (k : ℝ) * L₀ + 1 := by
              dsimp only [L₀]
              have : (aL : ℝ) * (2 : ℝ) ^ m ≤ ((k : ℝ) * ((Np : ℝ) / (2 : ℝ) ^ m) + 1) * (2 : ℝ) ^ m := by
                field_simp [ne_of_gt h2m]; linarith only [hhiR]
              nlinarith only [this, h2m]
            exact abs_le.mpr ⟨by linarith only [hlo'], by linarith only [hhi']⟩
          -- Rewrite `∑_{a ∈ Ico aL aR} f a` as head of length `M₀` + tail of length `≤ 1`:
          have hsplit_I :
              ∑ a ∈ subI p u, f a =
                (∑ a ∈ Finset.Ico aL (aL + M₀), f a) +
                (∑ a ∈ Finset.Ico (aL + M₀) aR, f a) := by
            change ∑ a ∈ Finset.Ico aL aR, f a = _
            rw [Finset.sum_Ico_consecutive f (Nat.le_add_right aL M₀) haL_le_aR]
          have htail_norm : ‖∑ a ∈ Finset.Ico (aL + M₀) aR, f a‖ ≤ 1 := by
            calc ‖∑ a ∈ Finset.Ico (aL + M₀) aR, f a‖
                ≤ ∑ a ∈ Finset.Ico (aL + M₀) aR, ‖f a‖ := norm_sum_le _ _
              _ = ∑ _ ∈ Finset.Ico (aL + M₀) aR, (1 : ℝ) := Finset.sum_congr rfl fun a _ => hf_norm a
              _ = ((aR - (aL + M₀) : ℕ) : ℝ) := by simp [Nat.card_Ico]
              _ ≤ 1 := by exact_mod_cast (by omega : aR - (aL + M₀) ≤ 1)
          -- Rewrite head `∑_{a ∈ Ico aL (aL + M₀)} f a`:
          set c_u : ℂ := ω ^ (z_sgn.val * q) *
              Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ)) * Complex.I)
          have hhead_eq :
              ∑ a ∈ Finset.Ico aL (aL + M₀), f a =
                Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) * S₀ * c_u := by
            have hIsub : Finset.Ico aL (aL + M₀) ⊆ subI p u :=
              Finset.Ico_subset_Ico_right haL_le_aR
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
            dsimp only [S₀]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r hr => ?_
            have ha_mem : aL + r ∈ subI p u :=
              hIsub (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hr; omega⟩)
            dsimp only [f]
            rw [hconst p hp u hu (aL + r) ha_mem, hω_shift u]
            change Complex.exp (↑(2 * Real.pi * α * ((aL + r : ℕ) : ℝ)) * Complex.I) * c_u =
              Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) *
                Complex.exp (↑(2 * Real.pi * α * (r : ℝ)) * Complex.I) * c_u
            rw [← Complex.exp_add]
            congr 2; push_cast; ring
          have hmain_eq :
              mainTerm u =
                Complex.exp (↑(2 * Real.pi * α * ((k : ℝ) * L₀)) * Complex.I) * S₀ * c_u := by
            dsimp only [mainTerm, phase₀, c_u, k]
            have h1 : Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ) +
                2 * Real.pi * (α * L₀) * (u : ℝ)) * Complex.I) =
              Complex.exp (↑(σ * (2 * Real.pi / 3) * (lowBitTotal W u : ℝ)) * Complex.I) *
                Complex.exp (↑(2 * Real.pi * (α * L₀) * (u : ℝ)) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have h2 : Complex.exp (↑(2 * Real.pi * α * ((2 ^ W * q : ℕ) : ℝ) * L₀) * Complex.I) *
                Complex.exp (↑(2 * Real.pi * (α * L₀) * (u : ℝ)) * Complex.I) =
              Complex.exp (↑(2 * Real.pi * α * (((2 ^ W * q + u : ℕ) : ℝ) * L₀)) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [h1]
            calc Complex.exp (↑(2 * Real.pi * α * ↑(2 ^ W * q) * L₀) * Complex.I) *
                  ω ^ (z_sgn.val * q) * S₀ *
                  (Complex.exp (↑(σ * (2 * Real.pi / 3) * ↑(lowBitTotal W u)) * Complex.I) *
                    Complex.exp (↑(2 * Real.pi * (α * L₀) * ↑u) * Complex.I))
                = (Complex.exp (↑(2 * Real.pi * α * ↑(2 ^ W * q) * L₀) * Complex.I) *
                    Complex.exp (↑(2 * Real.pi * (α * L₀) * ↑u) * Complex.I)) * S₀ *
                    (ω ^ (z_sgn.val * q) *
                      Complex.exp (↑(σ * (2 * Real.pi / 3) * ↑(lowBitTotal W u)) * Complex.I)) := by ring
              _ = _ := by rw [h2]
          have hcu_norm : ‖c_u‖ = 1 := by
            dsimp only [c_u, ω]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
            have : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
          have hhead_diff :
              ‖(∑ a ∈ Finset.Ico aL (aL + M₀), f a) - mainTerm u‖ ≤ 2 * Real.pi * |α| * L₀ := by
            rw [hhead_eq, hmain_eq]
            have hfac :
                Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) * S₀ * c_u -
                  Complex.exp (↑(2 * Real.pi * α * ((k : ℝ) * L₀)) * Complex.I) * S₀ * c_u =
                (Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) -
                  Complex.exp (↑(2 * Real.pi * α * ((k : ℝ) * L₀)) * Complex.I)) * S₀ * c_u := by ring
            rw [hfac, norm_mul, norm_mul, hcu_norm, mul_one]
            have hexp_d := norm_exp_I_sub_le (2 * Real.pi * α * (aL : ℝ)) (2 * Real.pi * α * ((k : ℝ) * L₀))
            have habs_eq : |2 * Real.pi * α * (aL : ℝ) - 2 * Real.pi * α * ((k : ℝ) * L₀)| =
                2 * Real.pi * |α| * |(aL : ℝ) - (k : ℝ) * L₀| := by
              rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
            rw [habs_eq] at hexp_d
            have hexp_le : ‖Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) -
                Complex.exp (↑(2 * Real.pi * α * ((k : ℝ) * L₀)) * Complex.I)‖ ≤ 2 * Real.pi * |α| :=
              hexp_d.trans (by
                have hm := mul_le_mul_of_nonneg_left hdist_aL (by positivity : 0 ≤ 2 * Real.pi * |α|)
                linarith only [hm])
            calc ‖Complex.exp (↑(2 * Real.pi * α * (aL : ℝ)) * Complex.I) -
                    Complex.exp (↑(2 * Real.pi * α * ((k : ℝ) * L₀)) * Complex.I)‖ * ‖S₀‖
                ≤ (2 * Real.pi * |α|) * (M₀ : ℝ) :=
                  mul_le_mul hexp_le hS₀_norm (norm_nonneg _) (by positivity)
              _ ≤ (2 * Real.pi * |α|) * L₀ :=
                  mul_le_mul_of_nonneg_left hM₀_le (by positivity)
          rw [hsplit_I]
          have hrearr :
              (∑ a ∈ Finset.Ico aL (aL + M₀), f a) + (∑ a ∈ Finset.Ico (aL + M₀) aR, f a) - mainTerm u =
                ((∑ a ∈ Finset.Ico aL (aL + M₀), f a) - mainTerm u) +
                  (∑ a ∈ Finset.Ico (aL + M₀) aR, f a) := by ring
          rw [hrearr]
          exact (norm_add_le _ _).trans (by linarith only [hhead_diff, htail_norm])
        -- Sum over `u ∈ Finset.range (2^W)` and apply `norm_sum_popcount_riesz` + `riesz_product_bound`!
        have hmain_sum_bd : ‖∑ u ∈ Finset.range (2 ^ W), mainTerm u‖ ≤
            ((Np : ℝ) / (2 : ℝ) ^ τ) * (9 / 10 : ℝ) ^ (W / 2) := by
          dsimp only [mainTerm]
          rw [← Finset.mul_sum, norm_mul, norm_mul, hphase₀_norm, one_mul,
            norm_sum_popcount_riesz W σ (α * L₀)]
          have hriesz := riesz_product_bound W σ (α * L₀) hσ_cases
          have hS₀_L₀ : ‖S₀‖ ≤ L₀ := hS₀_norm.trans hM₀_le
          calc ‖S₀‖ * ((2 : ℝ) ^ W * ∏ r ∈ Finset.range W, |Real.cos (Real.pi * (σ / 3 + (2 : ℝ) ^ r * (α * L₀)))|)
              ≤ L₀ * ((2 : ℝ) ^ W * (9 / 10 : ℝ) ^ (W / 2)) :=
                mul_le_mul hS₀_L₀
                  (mul_le_mul_of_nonneg_left hriesz (by positivity))
                  (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
                  (by positivity)
            _ = ((Np : ℝ) / (2 : ℝ) ^ τ) * (9 / 10 : ℝ) ^ (W / 2) := by
                dsimp only [L₀, m]; rw [pow_add]; field_simp
        have htri : ‖∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
            ‖∑ u ∈ Finset.range (2 ^ W), mainTerm u‖ +
              ∑ u ∈ Finset.range (2 ^ W), ‖(∑ a ∈ subI p u, f a) - mainTerm u‖ := by
          have hrew : (∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a) =
              (∑ u ∈ Finset.range (2 ^ W), mainTerm u) +
                ∑ u ∈ Finset.range (2 ^ W), ((∑ a ∈ subI p u, f a) - mainTerm u) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
          rw [hrew]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        have herr_sum : ∑ u ∈ Finset.range (2 ^ W), ‖(∑ a ∈ subI p u, f a) - mainTerm u‖ ≤
            (2 : ℝ) ^ W * (1 + 2 * Real.pi * |α| * ((Np : ℝ) / (2 : ℝ) ^ (p.1 + W))) := by
          calc ∑ u ∈ Finset.range (2 ^ W), ‖(∑ a ∈ subI p u, f a) - mainTerm u‖
              ≤ ∑ _ ∈ Finset.range (2 ^ W), (1 + 2 * Real.pi * |α| * L₀) :=
                Finset.sum_le_sum hdiff_u
            _ = (2 : ℝ) ^ W * (1 + 2 * Real.pi * |α| * ((Np : ℝ) / (2 : ℝ) ^ (p.1 + W))) := by
                dsimp only [L₀, m, τ]
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith only [htri, hmain_sum_bd, herr_sum]
      -- Sum `hcyl` over all `p ∈ stopPrefixSet L R` and divide by `Np`:
      have htot :
          ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
            (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) +
              (2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ) := by
        calc ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖
            ≤ ∑ p ∈ stopPrefixSet L R, ‖∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p ∈ stopPrefixSet L R,
                (((Np : ℝ) / (2 : ℝ) ^ p.1) * (9 / 10 : ℝ) ^ (W / 2) +
                  ((2 : ℝ) ^ W + 2 * Real.pi * |α| * (Np : ℝ) * ((2 : ℝ) ^ p.1)⁻¹)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have h := hcyl p hp
              have halg : (2 : ℝ) ^ W * (1 + 2 * Real.pi * |α| * ((Np : ℝ) / (2 : ℝ) ^ (p.1 + W))) =
                  (2 : ℝ) ^ W + 2 * Real.pi * |α| * (Np : ℝ) * ((2 : ℝ) ^ p.1)⁻¹ := by
                rw [pow_add]; field_simp
              linarith only [h, halg]
          _ = (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) * (∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹) +
                ((stopPrefixSet L R).card : ℝ) * (2 : ℝ) ^ W +
                2 * Real.pi * |α| * (Np : ℝ) * (∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹) := by
              simp_rw [Finset.sum_add_distrib]
              rw [Finset.sum_const, nsmul_eq_mul]
              have h1 : ∑ p ∈ stopPrefixSet L R, ((Np : ℝ) / (2 : ℝ) ^ p.1) * (9 / 10 : ℝ) ^ (W / 2) =
                  (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) * ∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring
              have h2 : ∑ p ∈ stopPrefixSet L R, 2 * Real.pi * |α| * (Np : ℝ) * ((2 : ℝ) ^ p.1)⁻¹ =
                  2 * Real.pi * |α| * (Np : ℝ) * ∑ p ∈ stopPrefixSet L R, ((2 : ℝ) ^ p.1)⁻¹ := by
                rw [Finset.mul_sum]
              rw [h1, h2]; ring
          _ ≤ (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) * 1 +
                (2 : ℝ) ^ R * (2 : ℝ) ^ W +
                2 * Real.pi * |α| * (Np : ℝ) * 1 := by
              have h1 := mul_le_mul_of_nonneg_left hsum_inv2
                (by positivity : 0 ≤ (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2))
              have h2 : ((stopPrefixSet L R).card : ℝ) * (2 : ℝ) ^ W ≤ (2 : ℝ) ^ R * (2 : ℝ) ^ W :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pref) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left hsum_inv2
                (by positivity : 0 ≤ 2 * Real.pi * |α| * (Np : ℝ))
              linarith only [h1, h2, h3]
          _ = (Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) + (2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ) := by
              rw [pow_add]; ring
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h2RW_le : (2 : ℝ) ^ (R + W) ≤ (2 : ℝ) ^ (R + W + K₀) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      have hα_mul : 2 * Real.pi * |α| * (Np : ℝ) ≤ 8 * (2 : ℝ) ^ (R + W + K₀) := by
        have h1 : |α| * (Np : ℝ) ≤ (2 : ℝ) ^ (R + W + K₀) :=
          le_of_lt ((lt_div_iff₀ hNpR_pos).mp hα_lt)
        have h2 : 2 * Real.pi * (|α| * (Np : ℝ)) ≤ 8 * (2 : ℝ) ^ (R + W + K₀) := by
          have hpi2 : 0 ≤ 2 * Real.pi := by positivity
          calc 2 * Real.pi * (|α| * (Np : ℝ))
              ≤ 2 * Real.pi * (2 : ℝ) ^ (R + W + K₀) := mul_le_mul_of_nonneg_left h1 hpi2
            _ ≤ 8 * (2 : ℝ) ^ (R + W + K₀) := mul_le_mul_of_nonneg_right (by linarith only [hpi]) (by positivity)
        linarith only [h2]
      have hdiv : (1 / (Np : ℝ)) *
          ‖∑ p ∈ stopPrefixSet L R, ∑ u ∈ Finset.range (2 ^ W), ∑ a ∈ subI p u, f a‖ ≤
          (9 / 10 : ℝ) ^ (W / 2) + 9 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (Np : ℝ))
        have hsimp : (1 / (Np : ℝ)) * ((Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) +
            (2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ)) ≤
            (9 / 10 : ℝ) ^ (W / 2) + 9 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := by
          have htop : (2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ) ≤ 9 * (2 : ℝ) ^ (R + W + K₀) := by
            linarith only [h2RW_le, hα_mul]
          have hdiv' := div_le_div_of_nonneg_right htop (le_of_lt hNpR_pos)
          have hcancel : (1 / (Np : ℝ)) * ((Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2)) = (9 / 10 : ℝ) ^ (W / 2) := by
            field_simp [ne_of_gt hNpR_pos]
          have hrearr : (1 / (Np : ℝ)) * ((Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2) +
              (2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ)) =
            (1 / (Np : ℝ)) * ((Np : ℝ) * (9 / 10 : ℝ) ^ (W / 2)) +
              ((2 : ℝ) ^ (R + W) + 2 * Real.pi * |α| * (Np : ℝ)) / (Np : ℝ) := by ring
          linarith only [hrearr, hcancel, hdiv']
        linarith only [hmul, hsimp]
      have hnnK : 0 ≤ ((2 : ℝ) ^ K₀)⁻¹ := by positivity
      linarith only [hdiv, hnnK]
  -- Combine `HitSet` + `MissSet`:
  rw [hpart]
  have htri : (1 / (Np : ℝ)) * ‖∑ a ∈ HitSet, f a + ∑ a ∈ MissSet, f a‖ ≤
      (1 / (Np : ℝ)) * ‖∑ a ∈ HitSet, f a‖ + (1 / (Np : ℝ)) * ‖∑ a ∈ MissSet, f a‖ := by
    have := norm_add_le (∑ a ∈ HitSet, f a) (∑ a ∈ MissSet, f a)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (Np : ℝ))]
  have h2R_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (R + W + K₀) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3R : 3 * (2 : ℝ) ^ R / (Np : ℝ) ≤ 3 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [h2R_le]) (le_of_lt hNpR_pos)
  have h12 : 9 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) + 3 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) =
      12 * (2 : ℝ) ^ (R + W + K₀) / (Np : ℝ) := by ring
  have hNp_eq : (Np : ℝ) = (3 : ℝ) ^ (j - 1) := by dsimp only [Np]; push_cast; rfl
  rw [← hNp_eq]
  linarith only [htri, hhit_bd, hmiss_bd, h3R, h12]

end TwistedCoboundaryAndRieszDecay

/-!
===============================================================================
PART 2: WALL-1 BARRIER 11 (`ℋ(c_min, c_max) ∩ {‖f‖_∞ ≤ 1 + δ} ∩ TaoProp117`)
===============================================================================
-/

section Wall1Barrier11

/-! ### Linear-in-`m₀` Scale Ladder & Cold-Frozen `3`-Adic Harnack Martingale -/

/-- Ladder step factor `D(L) := 32 * L * 2^L` ensuring shell orthogonality beats `3^(j_{r-1})`
convolution growth on every scale. -/
def ladderFactor (L : ℕ) : ℕ :=
  32 * L * 2 ^ L

/-- Stopping horizon `R_r` at scale `r` along the Barrier 11 ladder (base `R₀ = m₀ * L * 2^L`). -/
def ladderR (L m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀ * (L * 2 ^ L)
  | r + 1 => ladderFactor L * (6 * ladderR L m₀ r)

/-- `3`-adic resolution `j_r := 6 * R_r` at scale `r`. -/
def ladderJ (L m₀ r : ℕ) : ℕ :=
  6 * ladderR L m₀ r

/-- Post-`0^L` twist length `W_r := 2 * R_r` at scale `r`. -/
def ladderW (L m₀ r : ℕ) : ℕ :=
  2 * ladderR L m₀ r

private theorem ladderR_closed (L m₀ r : ℕ) :
    ladderR L m₀ r = (6 * ladderFactor L) ^ r * (m₀ * (L * 2 ^ L)) := by
  induction r with
  | zero => simp [ladderR]
  | succ r ih =>
    simp only [ladderR, ih, pow_succ']
    ring

private theorem ladderJ_closed (L m₀ r : ℕ) :
    ladderJ L m₀ r = (6 * (6 * ladderFactor L) ^ r * (L * 2 ^ L)) * m₀ := by
  unfold ladderJ
  rw [ladderR_closed]
  ring

private theorem ladderFactor_ge (L : ℕ) (hL : 1 ≤ L) : 64 ≤ ladderFactor L := by
  unfold ladderFactor
  have h2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  nlinarith only [hL, h2]

private theorem ladderR_ge_base (L m₀ r : ℕ) (hL : 1 ≤ L) :
    m₀ * (L * 2 ^ L) ≤ ladderR L m₀ r := by
  rw [ladderR_closed]
  have h1 : 1 ≤ (6 * ladderFactor L) ^ r := Nat.one_le_pow r _ (by have := ladderFactor_ge L hL; omega)
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem ladderR_ge_L (L m₀ r : ℕ) (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) :
    L ≤ ladderR L m₀ r := by
  have hb := ladderR_ge_base L m₀ r hL
  have h1 : L ≤ L * 2 ^ L := Nat.le_mul_of_pos_right L (Nat.two_pow_pos L)
  have h2 : L * 2 ^ L ≤ m₀ * (L * 2 ^ L) := Nat.le_mul_of_pos_left _ hm₀
  exact le_trans (le_trans h1 h2) hb

theorem ladderJ_pos (L m₀ r : ℕ) (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) :
    1 ≤ ladderJ L m₀ r := by
  have := ladderR_ge_L L m₀ r hL hm₀
  unfold ladderJ; omega

theorem ladderJ_lt_succ (L m₀ r : ℕ) (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) :
    ladderJ L m₀ r < ladderJ L m₀ (r + 1) := by
  change 6 * ladderR L m₀ r < 6 * (ladderFactor L * (6 * ladderR L m₀ r))
  have hD := ladderFactor_ge L hL
  have hR := ladderR_ge_L L m₀ r hL hm₀
  nlinarith only [hD, hR, hL]

theorem ladderJ_mono {L m₀ a b : ℕ} (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) (hab : a ≤ b) :
    ladderJ L m₀ a ≤ ladderJ L m₀ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (le_of_lt (ladderJ_lt_succ L m₀ b hL hm₀))

/-- **Cold-Frozen Multi-Scale `3`-Adic Harnack Martingale (`coldFrozenStack`)**:
starts at `M*_0 = twistedMult ε L W_0 R_0 j_0` and at each higher scale `r + 1` multiplies
`taoLift f_r` by `M*_{r+1}` **EXCLUSIVELY** on the cold region `{f_r ≤ 1}`, freezing fibers
where `f_r > 1` so `‖f_K‖_∞ ≤ 1 + ε` uniformly across all depths `K`! -/
noncomputable def coldFrozenStack (ε : ℝ) (L m₀ : ℕ) (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) :
    (r : ℕ) → Fin (3 ^ ladderJ L m₀ r) → ℝ
  | 0 => twistedMult ε L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)
  | r + 1 => fun x =>
      let prev := taoLift (le_of_lt (ladderJ_lt_succ L m₀ r hL hm₀))
        (coldFrozenStack ε L m₀ hL hm₀ r) x
      if prev ≤ 1 then
        prev * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
          (ladderJ L m₀ (r + 1)) x
      else prev

/-- Complex `ZMod (3^(j_r))` embedding of `coldFrozenStack`. -/
noncomputable def coldFrozenStackZMod (ε : ℝ) (L m₀ : ℕ) (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) (r : ℕ)
    (x : ZMod (3 ^ ladderJ L m₀ r)) : ℂ :=
  (coldFrozenStack ε L m₀ hL hm₀ r ⟨x.val, ZMod.val_lt x⟩ : ℂ)

/-! ### Exact Harnack Cone Membership & Uniform `L^∞` Bounds -/

private theorem inHarnackCone_taoLift {c_min c_max : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hc_pos : 0 < c_min) (hc_lo : c_min ≤ 1) (hc_hi : 1 ≤ c_max)
    {f : Fin (3 ^ m) → ℝ} (hf : InHarnackCone c_min c_max f) :
    InHarnackCone c_min c_max (taoLift hmn f) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    have heq : taoLift hmn f = f := by
      funext x; unfold taoLift; congr 1; apply Fin.ext; simp
    rwa [heq]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have heq : taoLift hmn f = f := by
        funext x; unfold taoLift; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
      rwa [heq]
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hprev := ih hmn'
      have heq : taoLift hmn f = fun x : Fin (3 ^ (n + 1)) => lift3 (taoLift hmn' f) x * (1 : ℝ) := by
        funext x
        unfold taoLift lift3
        rw [mul_one]
        congr 1; apply Fin.ext; dsimp only
        exact (Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 3 hmn')).symm
      rw [heq]
      exact inHarnackCone_mul_lift3 hc_pos hprev (fun _ => ⟨hc_lo, hc_hi⟩) (fun _ => by norm_num)

private theorem taoLift_comp_lift3 {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ)
    (x : Fin (3 ^ (n + 1))) :
    taoLift (Nat.le_succ_of_le hmn) f x = lift3 (taoLift hmn f) x := by
  unfold taoLift lift3
  congr 1; apply Fin.ext; dsimp only
  exact (Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 3 hmn)).symm

/-- **Property (i)**: `coldFrozenStack` lies EXACTLY in `InHarnackCone c_min c_max` at every depth `r`! -/
theorem inHarnackCone_coldFrozenStack {c_min c_max ε : ℝ} {L m₀ : ℕ}
    (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀)
    (hc_pos : 0 < c_min) (hε0 : 0 ≤ ε) (hlo : c_min ≤ 1 - 2 * ε) (hhi : 1 + ε ≤ c_max) (r : ℕ) :
    InHarnackCone c_min c_max (coldFrozenStack ε L m₀ hL hm₀ r) := by
  have hc_lo1 : c_min ≤ 1 := by linarith only [hε0, hlo]
  have hc_hi1 : 1 ≤ c_max := by linarith only [hε0, hhi]
  have hgen_base : ∀ (k : ℕ) (W R : ℕ),
      InHarnackCone c_min c_max (twistedMult ε L W R (k + 1)) := by
    intro k W R
    have hbase : InHarnackCone c_min c_max (fun _ : Fin (3 ^ k) => (1 : ℝ)) :=
      inHarnackCone_const_one hc_lo1 hc_hi1
    have hmul := inHarnackCone_mul_lift3 hc_pos hbase
      (M := twistedMult ε L W R (k + 1))
      (fun x => by
        have hb := twistedMult_bounds (L := L) (W := W) (R := R) (j := k + 1) hε0 x
        exact ⟨le_trans hlo hb.1, le_trans hb.2 hhi⟩)
      (fun a => twistedMult_fiber_avg (Nat.succ_pos k) a)
    have hclean : (fun x : Fin (3 ^ (k + 1)) =>
        lift3 (fun _ : Fin (3 ^ k) => (1 : ℝ)) x * twistedMult ε L W R (k + 1) x) =
        twistedMult ε L W R (k + 1) := by
      funext x; simp [lift3]
    rwa [hclean] at hmul
  have hgen_step : ∀ {j1 k : ℕ} (hjk : j1 ≤ k) (W R : ℕ) (f : Fin (3 ^ j1) → ℝ),
      InHarnackCone c_min c_max f →
      InHarnackCone c_min c_max
        (fun x : Fin (3 ^ (k + 1)) =>
          let prev := taoLift (Nat.le_succ_of_le hjk) f x
          if prev ≤ 1 then prev * twistedMult ε L W R (k + 1) x else prev) := by
    intro j1 k hjk W R f hf
    let g : Fin (3 ^ k) → ℝ := taoLift hjk f
    have hlift : InHarnackCone c_min c_max g := inHarnackCone_taoLift hjk hc_pos hc_lo1 hc_hi1 hf
    let Mcond : Fin (3 ^ (k + 1)) → ℝ := fun x =>
      if lift3 g x ≤ 1 then twistedMult ε L W R (k + 1) x else 1
    have hMcond_bounds : ∀ x, c_min ≤ Mcond x ∧ Mcond x ≤ c_max := by
      intro x; dsimp only [Mcond]; split_ifs
      · have hb := twistedMult_bounds (L := L) (W := W) (R := R) (j := k + 1) hε0 x
        exact ⟨le_trans hlo hb.1, le_trans hb.2 hhi⟩
      · exact ⟨hc_lo1, hc_hi1⟩
    have hMcond_avg : ∀ a : Fin (3 ^ k),
        (1 / 3 : ℝ) * ∑ d : Fin 3, Mcond (fiberEquiv3 (Nat.succ_pos k) (a, d)) = 1 := by
      intro a
      have hlift_const : ∀ d : Fin 3,
          lift3 g (fiberEquiv3 (Nat.succ_pos k) (a, d)) = g a := by
        intro d
        unfold lift3
        congr 1; apply Fin.ext
        change (a.val + d.val * 3 ^ k) % 3 ^ k = a.val
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
      have hterm : ∀ d : Fin 3,
          Mcond (fiberEquiv3 (Nat.succ_pos k) (a, d)) =
            if g a ≤ 1 then twistedMult ε L W R (k + 1) (fiberEquiv3 (Nat.succ_pos k) (a, d))
            else 1 := fun d => by dsimp only [Mcond]; rw [hlift_const d]
      rw [Finset.sum_congr rfl fun d _ => hterm d]
      by_cases hga : g a ≤ 1
      · simp only [hga, ↓reduceIte]
        exact twistedMult_fiber_avg (Nat.succ_pos k) a
      · simp only [hga, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        norm_num
    have hres := inHarnackCone_mul_lift3 hc_pos hlift hMcond_bounds hMcond_avg
    have hclean : (fun x : Fin (3 ^ (k + 1)) => lift3 g x * Mcond x) =
        (fun x : Fin (3 ^ (k + 1)) =>
          let prev := taoLift (Nat.le_succ_of_le hjk) f x
          if prev ≤ 1 then prev * twistedMult ε L W R (k + 1) x else prev) := by
      funext x
      dsimp only [g, Mcond]
      rw [taoLift_comp_lift3 hjk]
      split_ifs <;> ring
    rwa [hclean] at hres
  induction r with
  | zero =>
    have hj0 : 1 ≤ ladderJ L m₀ 0 := ladderJ_pos L m₀ 0 hL hm₀
    have hsplit : ladderJ L m₀ 0 = (ladderJ L m₀ 0 - 1) + 1 := by omega
    change InHarnackCone c_min c_max (twistedMult ε L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0))
    rw [hsplit]
    exact hgen_base (ladderJ L m₀ 0 - 1) (ladderW L m₀ 0) (ladderR L m₀ 0)
  | succ r ih =>
    have hjlt : ladderJ L m₀ r < ladderJ L m₀ (r + 1) := ladderJ_lt_succ L m₀ r hL hm₀
    have hsplit : ladderJ L m₀ (r + 1) - 1 + 1 = ladderJ L m₀ (r + 1) := by omega
    have hstep := hgen_step (by omega : ladderJ L m₀ r ≤ ladderJ L m₀ (r + 1) - 1)
      (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1)) (coldFrozenStack ε L m₀ hL hm₀ r) ih
    have hcongr : ∀ {a b : ℕ} (hab : a = b) (g1 : Fin (3 ^ a) → ℝ) (g2 : Fin (3 ^ b) → ℝ),
        (∀ (x : Fin (3 ^ a)) (y : Fin (3 ^ b)), x.val = y.val → g1 x = g2 y) →
        InHarnackCone c_min c_max g1 → InHarnackCone c_min c_max g2 := by
      intro a b hab g1 g2 hfg hg1
      subst hab
      convert hg1 using 1
      funext x
      exact (hfg x x rfl).symm
    refine hcongr hsplit _ _ (fun x y hxy => ?_) hstep
    have hprev_eq : taoLift (by omega : ladderJ L m₀ r ≤ ladderJ L m₀ (r + 1) - 1 + 1)
        (coldFrozenStack ε L m₀ hL hm₀ r) x =
        taoLift (le_of_lt hjlt) (coldFrozenStack ε L m₀ hL hm₀ r) y := by
      unfold taoLift; congr 1; apply Fin.ext; exact congrArg (· % 3 ^ ladderJ L m₀ r) hxy
    have hM_eq : twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
        (ladderJ L m₀ (r + 1) - 1 + 1) x =
        twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
        (ladderJ L m₀ (r + 1)) y := by
      unfold twistedMult twistedVec
      congr 2; unfold twistedShift
      have hsub : ladderJ L m₀ (r + 1) - 1 + 1 - 1 = ladderJ L m₀ (r + 1) - 1 := by omega
      rw [hxy, hsub]
    dsimp only [coldFrozenStack]
    rw [hprev_eq, hM_eq]

/-- **Property (ii)**: uniform `L^∞` bound `‖f_r‖_∞ ≤ 1 + ε` and strict positivity
`(1 - 2 ε)^(r + 1) ≤ f_r x` for EVERY depth `r`! -/
theorem coldFrozenStack_bounds {ε : ℝ} {L m₀ : ℕ} (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀)
    (hε0 : 0 ≤ ε) (hε2 : 2 * ε ≤ 1) (r : ℕ) (x : Fin (3 ^ ladderJ L m₀ r)) :
    (1 - 2 * ε) ^ (r + 1) ≤ coldFrozenStack ε L m₀ hL hm₀ r x ∧
      coldFrozenStack ε L m₀ hL hm₀ r x ≤ 1 + ε := by
  induction r with
  | zero =>
    rw [pow_one]
    exact twistedMult_bounds hε0 x
  | succ r ih =>
    set prev := taoLift (le_of_lt (ladderJ_lt_succ L m₀ r hL hm₀))
      (coldFrozenStack ε L m₀ hL hm₀ r) x
    change (1 - 2 * ε) ^ (r + 2) ≤ (if prev ≤ 1 then
        prev * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
          (ladderJ L m₀ (r + 1)) x else prev) ∧
      (if prev ≤ 1 then
        prev * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
          (ladderJ L m₀ (r + 1)) x else prev) ≤ 1 + ε
    have hprev := ih ⟨x.val % 3 ^ ladderJ L m₀ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hM := twistedMult_bounds (L := L) (W := ladderW L m₀ (r + 1))
      (R := ladderR L m₀ (r + 1)) (j := ladderJ L m₀ (r + 1)) hε0 x
    have h1m2_nn : 0 ≤ 1 - 2 * ε := by linarith only [hε2]
    have h1m2_le1 : 1 - 2 * ε ≤ 1 := by linarith only [hε0]
    have hprev_nn : 0 ≤ prev := le_trans (pow_nonneg h1m2_nn _) hprev.1
    split_ifs with hle
    · constructor
      · rw [pow_succ]
        exact mul_le_mul hprev.1 hM.1 h1m2_nn hprev_nn
      · calc prev * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1))
              (ladderJ L m₀ (r + 1)) x
            ≤ 1 * (1 + ε) := mul_le_mul hle hM.2 (le_trans h1m2_nn hM.1) zero_le_one
          _ = 1 + ε := one_mul _
    · constructor
      · calc (1 - 2 * ε) ^ (r + 2) ≤ (1 - 2 * ε) ^ (r + 1) := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1m2_nn _) h1m2_le1
          _ ≤ prev := hprev.1
      · exact hprev.2

/-! ### 2-Line Optional-Stopping Cold Mass Lower Bound & Negative-Moment Blowup -/

private theorem taoHaarAvg_fiber_avg {n : ℕ} (hn : 1 ≤ n) (g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg g = taoHaarAvg (fun a : Fin (3 ^ (n - 1)) =>
      (1 / 3 : ℝ) * ∑ d : Fin 3, g (fiberEquiv3 hn (a, d))) := by
  unfold taoHaarAvg
  rw [← Equiv.sum_comp (fiberEquiv3 hn), Fintype.sum_prod_type, ← Finset.mul_sum]
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ n := by rw [← pow_succ']; congr 1; omega
  have hpowR : ((3 ^ n : ℕ) : ℝ) = 3 * ((3 ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast hpow.symm
  rw [hpowR]
  have hne : ((3 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  field_simp [hne]

/-- **Property (iv) — 2-Line Optional-Stopping Cold Mass & Linear Negative-Moment Blowup**:
for every `ε ∈ (0, 1/2)`, `q > 0`, and every depth `r : ℕ`:
1. `ℙ(f_r ≤ 1) ≥ (2 / 3) * ε`, and
2. `1 + ((r + 1 : ℕ) : ℝ) * (cobHarnackPsi ε q - 1) * (2 * ε / 3) ≤ E[f_r^(-q)]`! -/
theorem taoHaarAvg_coldFrozenStack_rpow_neg_ge {ε q : ℝ} {L m₀ : ℕ}
    (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) (hε0 : 0 < ε) (hε2 : 2 * ε < 1) (hq : 0 < q) (r : ℕ) :
    (2 * ε / 3 ≤ taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ r) =>
        if coldFrozenStack ε L m₀ hL hm₀ r x ≤ 1 then 1 else 0)) ∧
    (1 + ((r + 1 : ℕ) : ℝ) * (cobHarnackPsi ε q - 1) * (2 * ε / 3) ≤
      taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ r) =>
        (coldFrozenStack ε L m₀ hL hm₀ r x) ^ (-q))) := by
  -- Step 1: Martingale conditional expectation on the initial cold set `S₀ = {f_0 = 1 - 2 ε}`:
  have hS0_expect : ∀ k : ℕ,
      taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
        if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
        then coldFrozenStack ε L m₀ hL hm₀ k x else 0) = (1 - 2 * ε) / 3 := by
    intro k
    induction k with
    | zero =>
      have hj0 : 1 ≤ ladderJ L m₀ 0 := ladderJ_pos L m₀ 0 hL hm₀
      rw [taoHaarAvg_fiber_avg hj0]
      have hfib : ∀ a : Fin (3 ^ (ladderJ L m₀ 0 - 1)),
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le 0)) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj0 (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d)) else 0) =
          (1 - 2 * ε) / 3 := by
        intro a
        let Np : ℕ := 3 ^ (ladderJ L m₀ 0 - 1)
        have hNp_pos : 0 < Np := Nat.pow_pos (by decide)
        set s : ℕ := (twistedShift L (ladderW L m₀ 0) (ladderR L m₀ 0) Np a.val).val
        have hs_lt : s < 3 := ZMod.val_lt _
        have hval : ∀ d : Fin 3,
            coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d)) =
              if d.val = s then 1 - 2 * ε else 1 + ε := by
          intro d
          change twistedMult ε L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)
            (fiberEquiv3 hj0 (a, d)) = _
          unfold twistedMult twistedVec fiberEquiv3
          have hdiv : (a.val + d.val * Np) / Np = d.val := by
            rw [Nat.add_mul_div_right _ _ hNp_pos, Nat.div_eq_of_lt a.isLt, zero_add]
          have hmod : (a.val + d.val * Np) % Np = a.val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
          change 1 + ε * (if (a.val + d.val * Np) / Np =
              (twistedShift L (ladderW L m₀ 0) (ladderR L m₀ 0) Np
                ((a.val + d.val * Np) % Np)).val then -2 else 1) = _
          rw [hdiv, hmod]
          split_ifs <;> ring
        have hne_val : 1 + ε ≠ 1 - 2 * ε := by linarith only [hε0]
        have hterm : ∀ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le 0)) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj0 (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d)) else 0) =
            if d.val = s then 1 - 2 * ε else 0 := by
          intro d
          have hself : taoLift (ladderJ_mono hL hm₀ (Nat.zero_le 0)) (coldFrozenStack ε L m₀ hL hm₀ 0)
              (fiberEquiv3 hj0 (a, d)) = coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d)) := by
            unfold taoLift; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (fiberEquiv3 hj0 (a, d)).isLt]
          rw [hself, hval d]
          by_cases hd : d.val = s
          · simp only [hd, ↓reduceIte]
          · simp only [hd, ↓reduceIte, hne_val]
        rw [Finset.sum_congr rfl fun d _ => hterm d, Fin.sum_univ_three]
        have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs_cases with h | h | h <;> rw [h] <;> norm_num <;> ring
      rw [show (fun a : Fin (3 ^ (ladderJ L m₀ 0 - 1)) =>
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le 0)) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj0 (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d)) else 0)) =
          fun _ => (1 - 2 * ε) / 3 from funext hfib]
      unfold taoHaarAvg
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : ((3 ^ (ladderJ L m₀ 0 - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
      field_simp [hne]
    | succ k ih =>
      have hj_pos : 1 ≤ ladderJ L m₀ (k + 1) := ladderJ_pos L m₀ (k + 1) hL hm₀
      have hj_lt : ladderJ L m₀ k < ladderJ L m₀ (k + 1) := ladderJ_lt_succ L m₀ k hL hm₀
      have hj_le1 : ladderJ L m₀ k ≤ ladderJ L m₀ (k + 1) - 1 := by omega
      have hj_0le1 : ladderJ L m₀ 0 ≤ ladderJ L m₀ (k + 1) - 1 :=
        le_trans (ladderJ_mono hL hm₀ (Nat.zero_le k)) hj_le1
      rw [taoHaarAvg_fiber_avg hj_pos]
      have hfib : ∀ a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)),
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le (k + 1))) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj_pos (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d)) else 0) =
          (if taoLift hj_0le1 (coldFrozenStack ε L m₀ hL hm₀ 0) a = 1 - 2 * ε
           then taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a else 0) := by
        intro a
        have hlift_k : ∀ d : Fin 3,
            taoLift (le_of_lt hj_lt) (coldFrozenStack ε L m₀ hL hm₀ k) (fiberEquiv3 hj_pos (a, d)) =
              taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a := by
          intro d
          unfold taoLift
          congr 1; apply Fin.ext
          change (a.val + d.val * 3 ^ (ladderJ L m₀ (k + 1) - 1)) % 3 ^ ladderJ L m₀ k =
            a.val % 3 ^ ladderJ L m₀ k
          rcases Nat.pow_dvd_pow 3 hj_le1 with ⟨q, hq⟩
          generalize a.val = av
          rw [hq, show av + d.val * (3 ^ ladderJ L m₀ k * q) =
              av + 3 ^ ladderJ L m₀ k * (d.val * q) by ring, Nat.add_mul_mod_self_left]
        have hlift_0 : ∀ d : Fin 3,
            taoLift (ladderJ_mono hL hm₀ (Nat.zero_le (k + 1))) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj_pos (a, d)) =
              taoLift hj_0le1 (coldFrozenStack ε L m₀ hL hm₀ 0) a := by
          intro d
          unfold taoLift
          congr 1; apply Fin.ext
          change (a.val + d.val * 3 ^ (ladderJ L m₀ (k + 1) - 1)) % 3 ^ ladderJ L m₀ 0 =
            a.val % 3 ^ ladderJ L m₀ 0
          rcases Nat.pow_dvd_pow 3 hj_0le1 with ⟨q, hq⟩
          generalize a.val = av
          rw [hq, show av + d.val * (3 ^ ladderJ L m₀ 0 * q) =
              av + 3 ^ ladderJ L m₀ 0 * (d.val * q) by ring, Nat.add_mul_mod_self_left]
        have hterm : ∀ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le (k + 1))) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj_pos (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d)) else 0) =
            (if taoLift hj_0le1 (coldFrozenStack ε L m₀ hL hm₀ 0) a = 1 - 2 * ε then
              (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1 then
                taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a *
                  twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                    (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))
               else taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a)
             else 0) := by
          intro d
          rw [hlift_0 d]
          change (if _ then
            (let prev := taoLift (le_of_lt hj_lt) (coldFrozenStack ε L m₀ hL hm₀ k)
              (fiberEquiv3 hj_pos (a, d))
             if prev ≤ 1 then
               prev * twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                 (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))
             else prev)
            else 0) = _
          dsimp only
          rw [hlift_k d]
        rw [Finset.sum_congr rfl fun d _ => hterm d]
        by_cases h0 : taoLift hj_0le1 (coldFrozenStack ε L m₀ hL hm₀ 0) a = 1 - 2 * ε
        · simp only [h0, ↓reduceIte]
          by_cases hle1 : taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1
          · simp only [hle1, ↓reduceIte, ← Finset.mul_sum]
            rw [show (1 / 3 : ℝ) * (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a *
                ∑ d : Fin 3, twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                  (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))) =
              taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a *
                ((1 / 3 : ℝ) * ∑ d : Fin 3, twistedMult ε L (ladderW L m₀ (k + 1))
                  (ladderR L m₀ (k + 1)) (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))) by ring,
              twistedMult_fiber_avg hj_pos a, mul_one]
          · simp only [hle1, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            ring
        · simp only [h0, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [show (fun a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)) =>
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le (k + 1))) (coldFrozenStack ε L m₀ hL hm₀ 0)
                (fiberEquiv3 hj_pos (a, d)) = 1 - 2 * ε
             then coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d)) else 0)) =
          taoLift hj_le1 (fun y : Fin (3 ^ ladderJ L m₀ k) =>
            if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) y = 1 - 2 * ε
            then coldFrozenStack ε L m₀ hL hm₀ k y else 0) by
        funext a; rw [hfib a]
        unfold taoLift
        congr 1
        · congr 2; apply Fin.ext; dsimp only
          exact (Nat.mod_mod_of_dvd a.val (Nat.pow_dvd_pow 3 (ladderJ_mono hL hm₀ (Nat.zero_le k)))).symm]
      rw [taoHaarAvg_taoLift hj_le1, ih]
  -- Step 2: `ℙ(S₀) = 1 / 3`, hence `ℙ(f_k ≤ 1) ≥ 2 * ε / 3` at every depth `k`:
  have hS0_prob : ∀ k : ℕ,
      taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
        if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
        then (1 : ℝ) else 0) = 1 / 3 := by
    intro k
    have heq : (fun x : Fin (3 ^ ladderJ L m₀ k) =>
        if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
        then (1 : ℝ) else 0) =
      taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (fun y : Fin (3 ^ ladderJ L m₀ 0) =>
        if coldFrozenStack ε L m₀ hL hm₀ 0 y = 1 - 2 * ε then (1 : ℝ) else 0) := by
      funext x; rfl
    rw [heq, taoHaarAvg_taoLift]
    have h0 := hS0_expect 0
    have hmul : taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ 0) =>
        if coldFrozenStack ε L m₀ hL hm₀ 0 y = 1 - 2 * ε then coldFrozenStack ε L m₀ hL hm₀ 0 y else 0) =
      (1 - 2 * ε) * taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ 0) =>
        if coldFrozenStack ε L m₀ hL hm₀ 0 y = 1 - 2 * ε then (1 : ℝ) else 0) := by
      unfold taoHaarAvg
      rw [← mul_assoc, mul_comm (1 - 2 * ε), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h <;> simp [h]
    have h0' : taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ 0) =>
        if coldFrozenStack ε L m₀ hL hm₀ 0 y = 1 - 2 * ε then coldFrozenStack ε L m₀ hL hm₀ 0 y else 0) =
        (1 - 2 * ε) / 3 := by
      convert h0 using 2
      funext y; unfold taoLift
      have hself : (⟨y.val % 3 ^ ladderJ L m₀ 0, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
          Fin (3 ^ ladderJ L m₀ 0)) = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
      rw [hself]
    have hpos : 0 < 1 - 2 * ε := by linarith only [hε2]
    nlinarith only [hmul, h0', hpos]
  have hcold_prob : ∀ k : ℕ,
      2 * ε / 3 ≤ taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
        if coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 then 1 else 0) := by
    intro k
    have hpt : ∀ x : Fin (3 ^ ladderJ L m₀ k),
        (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
         then (1 : ℝ) else 0) -
        (if coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 then (1 : ℝ) else 0) ≤
        (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
         then coldFrozenStack ε L m₀ hL hm₀ k x else 0) := by
      intro x
      have hnn : 0 ≤ coldFrozenStack ε L m₀ hL hm₀ k x :=
        le_trans (pow_nonneg (by linarith only [hε2]) _)
          (coldFrozenStack_bounds hL hm₀ (le_of_lt hε0) (le_of_lt hε2) k x).1
      by_cases h0 : taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
      · by_cases hle : coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1
        · simp only [h0, hle, ↓reduceIte]; linarith only [hnn]
        · simp only [h0, hle, ↓reduceIte]; linarith only [hle]
      · by_cases hle : coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 <;> simp only [h0, hle, ↓reduceIte] <;> norm_num
    have havg : taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
           then (1 : ℝ) else 0) -
          (if coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 then (1 : ℝ) else 0)) ≤
        taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
          then coldFrozenStack ε L m₀ hL hm₀ k x else 0) := by
      unfold taoHaarAvg
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    have hsub : taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          (if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
           then (1 : ℝ) else 0) -
          (if coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 then (1 : ℝ) else 0)) =
        taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          if taoLift (ladderJ_mono hL hm₀ (Nat.zero_le k)) (coldFrozenStack ε L m₀ hL hm₀ 0) x = 1 - 2 * ε
          then (1 : ℝ) else 0) -
        taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          if coldFrozenStack ε L m₀ hL hm₀ k x ≤ 1 then (1 : ℝ) else 0) := by
      unfold taoHaarAvg; rw [Finset.sum_sub_distrib]; ring
    rw [hsub, hS0_prob k, hS0_expect k] at havg
    linarith only [havg]
  -- Step 3: Inductive negative-moment blowup `E[f_k^(-q)] ≥ 1 + (k + 1) * (ψ - 1) * (2 ε / 3)`:
  have hψ_gt1 : 1 < cobHarnackPsi ε q := one_lt_cobHarnackPsi hε0 hε2 hq
  have hblow : ∀ k : ℕ,
      1 + ((k + 1 : ℕ) : ℝ) * (cobHarnackPsi ε q - 1) * (2 * ε / 3) ≤
        taoHaarAvg (fun x : Fin (3 ^ ladderJ L m₀ k) =>
          (coldFrozenStack ε L m₀ hL hm₀ k x) ^ (-q)) := by
    intro k
    induction k with
    | zero =>
      have hj0 : 1 ≤ ladderJ L m₀ 0 := ladderJ_pos L m₀ 0 hL hm₀
      rw [taoHaarAvg_fiber_avg hj0]
      have hfib : (fun a : Fin (3 ^ (ladderJ L m₀ 0 - 1)) =>
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (coldFrozenStack ε L m₀ hL hm₀ 0 (fiberEquiv3 hj0 (a, d))) ^ (-q)) =
          fun _ => cobHarnackPsi ε q := funext fun a => twistedMult_fiber_rpow_avg hj0 a
      rw [hfib]
      have hconst : taoHaarAvg (fun _ : Fin (3 ^ (ladderJ L m₀ 0 - 1)) => cobHarnackPsi ε q) =
          cobHarnackPsi ε q := by
        unfold taoHaarAvg
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : ((3 ^ (ladderJ L m₀ 0 - 1) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
        field_simp [hne]
      rw [hconst]
      have h2e3 : 2 * ε / 3 ≤ 1 := by linarith only [hε2]
      push_cast
      nlinarith only [hψ_gt1, h2e3]
    | succ k ih =>
      have hj_pos : 1 ≤ ladderJ L m₀ (k + 1) := ladderJ_pos L m₀ (k + 1) hL hm₀
      have hj_lt : ladderJ L m₀ k < ladderJ L m₀ (k + 1) := ladderJ_lt_succ L m₀ k hL hm₀
      have hj_le1 : ladderJ L m₀ k ≤ ladderJ L m₀ (k + 1) - 1 := by omega
      rw [taoHaarAvg_fiber_avg hj_pos]
      have hfib : ∀ a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)),
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d))) ^ (-q) =
          (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) +
            (cobHarnackPsi ε q - 1) *
              (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1
               then (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) else 0) := by
        intro a
        have hlift_k : ∀ d : Fin 3,
            taoLift (le_of_lt hj_lt) (coldFrozenStack ε L m₀ hL hm₀ k) (fiberEquiv3 hj_pos (a, d)) =
              taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a := by
          intro d
          unfold taoLift
          congr 1; apply Fin.ext
          change (a.val + d.val * 3 ^ (ladderJ L m₀ (k + 1) - 1)) % 3 ^ ladderJ L m₀ k =
            a.val % 3 ^ ladderJ L m₀ k
          rcases Nat.pow_dvd_pow 3 hj_le1 with ⟨q', hq'⟩
          generalize a.val = av
          rw [hq', show av + d.val * (3 ^ ladderJ L m₀ k * q') =
              av + 3 ^ ladderJ L m₀ k * (d.val * q') by ring, Nat.add_mul_mod_self_left]
        set p := taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a
        have hp_pos : 0 < p :=
          lt_of_lt_of_le (pow_pos (by linarith only [hε2]) _)
            (coldFrozenStack_bounds hL hm₀ (le_of_lt hε0) (le_of_lt hε2) k _).1
        have hterm : ∀ d : Fin 3,
            (coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d))) ^ (-q) =
              if p ≤ 1 then
                p ^ (-q) * (twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                  (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))) ^ (-q)
              else p ^ (-q) := by
          intro d
          set prev := taoLift (le_of_lt hj_lt) (coldFrozenStack ε L m₀ hL hm₀ k)
              (fiberEquiv3 hj_pos (a, d))
          change (if prev ≤ 1 then
              prev * twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))
             else prev) ^ (-q) = _
          have hprev_eq : prev = p := hlift_k d
          rw [hprev_eq]
          by_cases hle : p ≤ 1
          · simp only [hle, ↓reduceIte]
            have hM_nn : 0 ≤ twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d)) :=
              le_trans (by linarith only [hε2]) (twistedMult_bounds (le_of_lt hε0) _).1
            exact Real.mul_rpow (le_of_lt hp_pos) hM_nn
          · simp only [hle, ↓reduceIte]
        rw [Finset.sum_congr rfl fun d _ => hterm d]
        by_cases hle : p ≤ 1
        · simp only [hle, ↓reduceIte, ← Finset.mul_sum]
          rw [show (1 / 3 : ℝ) * (p ^ (-q) * ∑ d : Fin 3,
              (twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))) ^ (-q)) =
            p ^ (-q) * ((1 / 3 : ℝ) * ∑ d : Fin 3,
              (twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1))
                (ladderJ L m₀ (k + 1)) (fiberEquiv3 hj_pos (a, d))) ^ (-q)) by ring,
            twistedMult_fiber_rpow_avg hj_pos a]
          ring
        · simp only [hle, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat]
          ring
      have hge_pt : ∀ a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)),
          (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) +
            (cobHarnackPsi ε q - 1) *
              (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1 then (1 : ℝ) else 0) ≤
          (1 / 3 : ℝ) * ∑ d : Fin 3,
            (coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d))) ^ (-q) := by
        intro a
        rw [hfib a]
        set p := taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a
        have hp_pos : 0 < p :=
          lt_of_lt_of_le (pow_pos (by linarith only [hε2]) _)
            (coldFrozenStack_bounds hL hm₀ (le_of_lt hε0) (le_of_lt hε2) k _).1
        by_cases hle : p ≤ 1
        · simp only [hle, ↓reduceIte]
          have h1le : 1 ≤ p ^ (-q) := by
            rw [Real.rpow_neg (le_of_lt hp_pos)]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hp_pos q)).mpr
              (Real.rpow_le_one (le_of_lt hp_pos) hle (le_of_lt hq))
          nlinarith only [hψ_gt1, h1le]
        · simp only [hle, ↓reduceIte]; linarith
      have havg_ge :
          taoHaarAvg (fun a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)) =>
            (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) +
              (cobHarnackPsi ε q - 1) *
                (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1 then (1 : ℝ) else 0)) ≤
          taoHaarAvg (fun a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)) =>
            (1 / 3 : ℝ) * ∑ d : Fin 3,
              (coldFrozenStack ε L m₀ hL hm₀ (k + 1) (fiberEquiv3 hj_pos (a, d))) ^ (-q)) := by
        unfold taoHaarAvg
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hge_pt a) (by positivity)
      have hsplit_avg :
          taoHaarAvg (fun a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)) =>
            (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) +
              (cobHarnackPsi ε q - 1) *
                (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1 then (1 : ℝ) else 0)) =
          taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ k) =>
            (coldFrozenStack ε L m₀ hL hm₀ k y) ^ (-q)) +
            (cobHarnackPsi ε q - 1) *
              taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ k) =>
                if coldFrozenStack ε L m₀ hL hm₀ k y ≤ 1 then (1 : ℝ) else 0) := by
        have hadd : taoHaarAvg (fun a : Fin (3 ^ (ladderJ L m₀ (k + 1) - 1)) =>
              (taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a) ^ (-q) +
                (cobHarnackPsi ε q - 1) *
                  (if taoLift hj_le1 (coldFrozenStack ε L m₀ hL hm₀ k) a ≤ 1 then (1 : ℝ) else 0)) =
            taoHaarAvg (taoLift hj_le1 (fun y : Fin (3 ^ ladderJ L m₀ k) =>
              (coldFrozenStack ε L m₀ hL hm₀ k y) ^ (-q))) +
            (cobHarnackPsi ε q - 1) *
              taoHaarAvg (taoLift hj_le1 (fun y : Fin (3 ^ ladderJ L m₀ k) =>
                if coldFrozenStack ε L m₀ hL hm₀ k y ≤ 1 then (1 : ℝ) else 0)) := by
          unfold taoHaarAvg taoLift
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hadd, taoHaarAvg_taoLift hj_le1, taoHaarAvg_taoLift hj_le1]
      have hprob_k := hcold_prob k
      have hstep_lb :
          1 + (((k + 1) + 1 : ℕ) : ℝ) * (cobHarnackPsi ε q - 1) * (2 * ε / 3) ≤
            taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ k) =>
              (coldFrozenStack ε L m₀ hL hm₀ k y) ^ (-q)) +
            (cobHarnackPsi ε q - 1) *
              taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ k) =>
                if coldFrozenStack ε L m₀ hL hm₀ k y ≤ 1 then (1 : ℝ) else 0) := by
        have hm : (cobHarnackPsi ε q - 1) * (2 * ε / 3) ≤
            (cobHarnackPsi ε q - 1) * taoHaarAvg (fun y : Fin (3 ^ ladderJ L m₀ k) =>
              if coldFrozenStack ε L m₀ hL hm₀ k y ≤ 1 then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hprob_k (by linarith only [hψ_gt1])
        push_cast at ih ⊢
        linarith only [ih, hm]
      linarith only [hstep_lb, hsplit_avg, havg_ge]
  exact ⟨hcold_prob r, hblow r⟩

/-! ### Shell Orthogonality & Exponential `3`-Adic Fourier Decay (`TaoProp117`) -/

private theorem normDft3_lift_eq {m n : ℕ} (hmn : m ≤ n) (g : ZMod (3 ^ m) → ℂ)
    (ξ : ZMod (3 ^ n)) :
    normDft3 n (fun x : ZMod (3 ^ n) => g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m))) ξ =
      if 3 ^ (n - m) ∣ ξ.val then
        normDft3 m g ((ξ.val / 3 ^ (n - m) : ℕ) : ZMod (3 ^ m))
      else 0 := by
  have hpow : 3 ^ m * 3 ^ (n - m) = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have h3d_pos : 0 < 3 ^ (n - m) := Nat.pow_pos (by decide)
  -- Re-index `x : ZMod (3^n)` via `(a, b) : Fin (3^m) × Fin (3^(n - m)) ↦ a + b * 3^m`:
  let eSplit : Fin (3 ^ m) × Fin (3 ^ (n - m)) ≃ ZMod (3 ^ n) :=
    { toFun := fun p => ((p.1.val + p.2.val * 3 ^ m : ℕ) : ZMod (3 ^ n))
      invFun := fun x =>
        (⟨x.val % 3 ^ m, Nat.mod_lt _ h3m_pos⟩,
         ⟨x.val / 3 ^ m, (Nat.div_lt_iff_lt_mul h3m_pos).mpr
           (by rw [mul_comm, hpow]; exact ZMod.val_lt x)⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hlt : a.val + b.val * 3 ^ m < 3 ^ n := by
          rw [← hpow]; nlinarith only [a.isLt, b.isLt]
        have hv : ((a.val + b.val * 3 ^ m : ℕ) : ZMod (3 ^ n)).val = a.val + b.val * 3 ^ m :=
          ZMod.val_cast_of_lt hlt
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [hv]
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        · rw [Nat.add_mul_div_right _ _ h3m_pos, Nat.div_eq_of_lt a.isLt, zero_add]
      right_inv := fun x => by
        dsimp only
        have hdm : x.val % 3 ^ m + x.val / 3 ^ m * 3 ^ m = x.val := by
          rw [mul_comm, add_comm]; exact Nat.div_add_mod x.val (3 ^ m)
        rw [hdm, ZMod.natCast_zmod_val] }
  unfold normDft3 dft3
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  -- Factor each `(a, b)` term as `(g a * e3 n (ξ * a)) * e3 (n - m) (ξ * b)`:
  have hterm : ∀ (a : Fin (3 ^ m)) (b : Fin (3 ^ (n - m))),
      g (((eSplit (a, b)).val % 3 ^ m : ℕ) : ZMod (3 ^ m)) * e3 n (ξ * eSplit (a, b)) =
        (g (a.val : ZMod (3 ^ m)) * e3 n (ξ * (a.val : ZMod (3 ^ n)))) *
          e3 (n - m) ((ξ.val : ZMod (3 ^ (n - m))) * (b.val : ZMod (3 ^ (n - m)))) := by
    intro a b
    have hlt : a.val + b.val * 3 ^ m < 3 ^ n := by
      rw [← hpow]; nlinarith only [a.isLt, b.isLt]
    have hv : (eSplit (a, b)).val = a.val + b.val * 3 ^ m := ZMod.val_cast_of_lt hlt
    have hmod : (eSplit (a, b)).val % 3 ^ m = a.val := by
      rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    rw [hmod]
    have hcast : eSplit (a, b) = (a.val : ZMod (3 ^ n)) + ((b.val * 3 ^ m : ℕ) : ZMod (3 ^ n)) := by
      change ((a.val + b.val * 3 ^ m : ℕ) : ZMod (3 ^ n)) = _; push_cast; rfl
    rw [hcast, mul_add, e3_add, mul_assoc]
    congr 1
    have h1 : ξ * ((b.val * 3 ^ m : ℕ) : ZMod (3 ^ n)) = ((ξ.val * b.val * 3 ^ m : ℕ) : ZMod (3 ^ n)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    have h2 : (ξ.val : ZMod (3 ^ (n - m))) * (b.val : ZMod (3 ^ (n - m))) =
        ((ξ.val * b.val : ℕ) : ZMod (3 ^ (n - m))) := by push_cast; rfl
    rw [h1, h2, e3_natCast, e3_natCast]
    congr 1
    have hpowC : ((3 ^ n : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ) := by
      exact_mod_cast hpow.symm
    have h3mC : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3m_pos)
    have h3dC : ((3 ^ (n - m) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3d_pos)
    rw [hpowC]; push_cast; field_simp [h3mC, h3dC]
  have hsum_b : ∀ a : Fin (3 ^ m),
      ∑ b : Fin (3 ^ (n - m)),
        g (((eSplit (a, b)).val % 3 ^ m : ℕ) : ZMod (3 ^ m)) * e3 n (ξ * eSplit (a, b)) =
      (g (a.val : ZMod (3 ^ m)) * e3 n (ξ * (a.val : ZMod (3 ^ n)))) *
        (if (ξ.val : ZMod (3 ^ (n - m))) = 0 then ((3 ^ (n - m) : ℕ) : ℂ) else 0) := by
    intro a
    rw [Finset.sum_congr rfl fun b _ => hterm a b, ← Finset.mul_sum]
    congr 1
    let eB : Fin (3 ^ (n - m)) ≃ ZMod (3 ^ (n - m)) :=
      { toFun := fun b => (b.val : ZMod (3 ^ (n - m)))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun b => Fin.ext (ZMod.val_cast_of_lt b.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hrew : ∑ b : Fin (3 ^ (n - m)),
        e3 (n - m) ((ξ.val : ZMod (3 ^ (n - m))) * (b.val : ZMod (3 ^ (n - m)))) =
      ∑ z : ZMod (3 ^ (n - m)), e3 (n - m) ((ξ.val : ZMod (3 ^ (n - m))) * z) :=
      Equiv.sum_comp eB (fun z => e3 (n - m) ((ξ.val : ZMod (3 ^ (n - m))) * z))
    rw [hrew, sum_e3_eq]
  simp_rw [hsum_b]
  have hdvd_iff : 3 ^ (n - m) ∣ ξ.val ↔ (ξ.val : ZMod (3 ^ (n - m))) = 0 :=
    (ZMod.natCast_eq_zero_iff ξ.val (3 ^ (n - m))).symm
  by_cases hdvd : 3 ^ (n - m) ∣ ξ.val
  · have hz : (ξ.val : ZMod (3 ^ (n - m))) = 0 := hdvd_iff.mp hdvd
    simp only [hdvd, hz, ↓reduceIte, ← Finset.sum_mul]
    rcases hdvd with ⟨q, hq⟩
    have hq_eq : ξ.val / 3 ^ (n - m) = q := by rw [hq, Nat.mul_div_cancel_left q h3d_pos]
    rw [hq_eq]
    have hrew_a : ∀ a : Fin (3 ^ m),
        e3 n (ξ * (a.val : ZMod (3 ^ n))) = e3 m ((q : ZMod (3 ^ m)) * (a.val : ZMod (3 ^ m))) := by
      intro a
      have h1 : ξ * (a.val : ZMod (3 ^ n)) = ((ξ.val * a.val : ℕ) : ZMod (3 ^ n)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have h2 : (q : ZMod (3 ^ m)) * (a.val : ZMod (3 ^ m)) = ((q * a.val : ℕ) : ZMod (3 ^ m)) := by
        push_cast; rfl
      rw [h1, h2, hq, e3_natCast, e3_natCast]
      congr 1
      have hpowC : ((3 ^ n : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ) := by
        exact_mod_cast hpow.symm
      have h3mC : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3m_pos)
      have h3dC : ((3 ^ (n - m) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3d_pos)
      rw [hpowC]; push_cast; field_simp [h3mC, h3dC]
    simp_rw [hrew_a]
    let eA : Fin (3 ^ m) ≃ ZMod (3 ^ m) :=
      { toFun := fun a => (a.val : ZMod (3 ^ m))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun a => Fin.ext (ZMod.val_cast_of_lt a.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hsumA : ∑ a : Fin (3 ^ m), g (a.val : ZMod (3 ^ m)) * e3 m ((q : ZMod (3 ^ m)) * (a.val : ZMod (3 ^ m))) =
        ∑ z : ZMod (3 ^ m), g z * e3 m ((q : ZMod (3 ^ m)) * z) :=
      Equiv.sum_comp eA (fun z => g z * e3 m ((q : ZMod (3 ^ m)) * z))
    rw [hsumA]
    have hpowC : ((3 ^ n : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ) := by
      exact_mod_cast hpow.symm
    have h3mC : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3m_pos)
    have h3dC : ((3 ^ (n - m) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3d_pos)
    rw [hpowC]; field_simp [h3mC, h3dC]
  · have hnz : (ξ.val : ZMod (3 ^ (n - m))) ≠ 0 := fun h => hdvd (hdvd_iff.mpr h)
    simp only [hdvd, hnz, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private theorem normDft3_eq_zero_of_fiber_zero {n : ℕ} (hn : 1 ≤ n)
    {h : ZMod (3 ^ n) → ℂ}
    (hfib : ∀ a : Fin (3 ^ (n - 1)),
      ∑ d : Fin 3, h (((a.val + d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n))) = 0)
    {ξ : ZMod (3 ^ n)} (hdvd : 3 ∣ ξ.val) :
    normDft3 n h ξ = 0 := by
  let eZ : Fin (3 ^ n) ≃ ZMod (3 ^ n) :=
    { toFun := fun y => (y.val : ZMod (3 ^ n))
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun y => Fin.ext (ZMod.val_cast_of_lt y.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  unfold normDft3 dft3
  rw [← Equiv.sum_comp eZ, ← Equiv.sum_comp (fiberEquiv3 hn), Fintype.sum_prod_type]
  rcases hdvd with ⟨q, hq⟩
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ n := by rw [← pow_succ']; congr 1; omega
  have hinner : ∀ a : Fin (3 ^ (n - 1)),
      ∑ d : Fin 3, h (eZ (fiberEquiv3 hn (a, d))) * e3 n (ξ * eZ (fiberEquiv3 hn (a, d))) = 0 := by
    intro a
    have he3_const : ∀ d : Fin 3,
        e3 n (ξ * eZ (fiberEquiv3 hn (a, d))) = e3 n (ξ * (a.val : ZMod (3 ^ n))) := by
      intro d
      change e3 n (ξ * ((a.val + d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n))) = _
      rw [Nat.cast_add, mul_add, e3_add]
      have hz : ξ * ((d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) = 0 := by
        have h1 : ξ * ((d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) =
            ((ξ.val * d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [h1, hq, show 3 * q * d.val * 3 ^ (n - 1) = 3 ^ n * (q * d.val) by rw [← hpow]; ring]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
      rw [hz, e3_zero, mul_one]
    rw [Finset.sum_congr rfl fun d _ => by rw [he3_const d], ← Finset.sum_mul]
    have h0 := hfib a
    change (∑ d : Fin 3, h (((a.val + d.val * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)))) * _ = 0
    rw [h0, zero_mul]
  simp_rw [hinner]
  simp

private theorem normDft3_mul_lift_le {m n : ℕ} (hmn : m < n)
    {g : ZMod (3 ^ m) → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {v : ZMod (3 ^ n) → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hv : ∀ η : ZMod (3 ^ n), ¬ (3 ∣ η.val) → ‖normDft3 n v η‖ ≤ B)
    {ξ : ZMod (3 ^ n)} (hprim : ¬ (3 ∣ ξ.val)) :
    ‖normDft3 n (fun x : ZMod (3 ^ n) =>
      g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)) * v x) ξ‖ ≤ (3 : ℝ) ^ m * B := by
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have h3n_pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hpow : 3 ^ m * 3 ^ (n - m) = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have h3dvd_shift : 3 ∣ 3 ^ (n - m) := dvd_pow_self 3 (by omega)
  -- Expand `g(x % 3^m)` by `dft3_inversion`:
  have hg_inv : ∀ x : ZMod (3 ^ n),
      g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)) =
        ∑ ζ : ZMod (3 ^ m), normDft3 m g ζ * e3 n (-(((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) * x) := by
    intro x
    have hinv := dft3_inversion m g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m))
    rw [hinv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    unfold normDft3
    rw [mul_assoc]
    congr 1
    have h1 : -(ζ * ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m))) =
        -(((ζ.val * (x.val % 3 ^ m) : ℕ) : ZMod (3 ^ m))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : -((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)) * x =
        -(((ζ.val * 3 ^ (n - m) * x.val : ℕ) : ZMod (3 ^ n))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [h1, h2, e3_neg, e3_neg]
    congr 1
    have hmod_eq : ((ζ.val * 3 ^ (n - m) * x.val : ℕ) : ZMod (3 ^ n)) =
        ((ζ.val * (x.val % 3 ^ m) * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)) := by
      have hdm : x.val = 3 ^ m * (x.val / 3 ^ m) + x.val % 3 ^ m := (Nat.div_add_mod x.val (3 ^ m)).symm
      have hdiff : ζ.val * 3 ^ (n - m) * x.val =
          ζ.val * (x.val % 3 ^ m) * 3 ^ (n - m) + 3 ^ n * (ζ.val * (x.val / 3 ^ m)) := by
        set xv := x.val
        have hdm' : xv = 3 ^ m * (xv / 3 ^ m) + xv % 3 ^ m := hdm
        calc ζ.val * 3 ^ (n - m) * xv
            = ζ.val * 3 ^ (n - m) * (3 ^ m * (xv / 3 ^ m) + xv % 3 ^ m) := by rw [← hdm']
          _ = ζ.val * (xv % 3 ^ m) * 3 ^ (n - m) + (3 ^ m * 3 ^ (n - m)) * (ζ.val * (xv / 3 ^ m)) := by ring
          _ = ζ.val * (xv % 3 ^ m) * 3 ^ (n - m) + 3 ^ n * (ζ.val * (xv / 3 ^ m)) := by rw [hpow]
      rw [hdiff, Nat.cast_add, Nat.cast_mul (3 ^ n), ZMod.natCast_self, zero_mul, add_zero]
    rw [hmod_eq, e3_natCast, e3_natCast]
    congr 1
    have hpowC : ((3 ^ n : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ) := by
      exact_mod_cast hpow.symm
    have h3mC : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3m_pos)
    have h3dC : ((3 ^ (n - m) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (by decide)))
    rw [hpowC]; push_cast; field_simp [h3mC, h3dC]
  -- Swap sums to express `normDft3 n (g_lift * v) ξ` as a finite convolution over `ζ : ZMod (3^m)`:
  have hconv : normDft3 n (fun x : ZMod (3 ^ n) =>
      g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)) * v x) ξ =
      ∑ ζ : ZMod (3 ^ m), normDft3 m g ζ *
        normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) := by
    calc normDft3 n (fun x : ZMod (3 ^ n) =>
            g ((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)) * v x) ξ
        = (((3 ^ n : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (3 ^ n),
            (∑ ζ : ZMod (3 ^ m), normDft3 m g ζ *
              e3 n (-(((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) * x)) * v x * e3 n (ξ * x) := by
          conv_lhs => unfold normDft3 dft3
          simp_rw [hg_inv]
      _ = ∑ ζ : ZMod (3 ^ m), (((3 ^ n : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (3 ^ n),
            (normDft3 m g ζ * e3 n (-(((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) * x) *
              v x * e3 n (ξ * x)) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ ζ : ZMod (3 ^ m), normDft3 m g ζ *
            normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          have hrhs : normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) =
              (((3 ^ n : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (3 ^ n),
                v x * e3 n ((ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) * x) := rfl
          rw [hrhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have he3 : e3 n (-((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)) * x) * e3 n (ξ * x) =
              e3 n ((ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) * x) := by
            rw [← e3_add]; congr 1; ring
          calc (((3 ^ n : ℕ) : ℂ))⁻¹ * (normDft3 m g ζ *
                  e3 n (-((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)) * x) * v x * e3 n (ξ * x))
              = normDft3 m g ζ * ((((3 ^ n : ℕ) : ℂ))⁻¹ * (v x *
                  (e3 n (-((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)) * x) * e3 n (ξ * x)))) := by ring
            _ = _ := by rw [he3]
  rw [hconv]
  have hcoeff_le : ∀ ζ : ZMod (3 ^ m), ‖normDft3 m g ζ‖ ≤ 1 := by
    intro ζ
    unfold normDft3 dft3
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ x : ZMod (3 ^ m), g x * e3 m (ζ * x)‖ ≤ ((3 ^ m : ℕ) : ℝ) := by
      calc ‖∑ x : ZMod (3 ^ m), g x * e3 m (ζ * x)‖
          ≤ ∑ x : ZMod (3 ^ m), ‖g x * e3 m (ζ * x)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : ZMod (3 ^ m), (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, e3_norm, mul_one]; exact hg x
        _ = ((3 ^ m : ℕ) : ℝ) := by simp [ZMod.card]
    have hpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr h3m_pos
    calc (((3 ^ m : ℕ) : ℝ))⁻¹ * ‖∑ x : ZMod (3 ^ m), g x * e3 m (ζ * x)‖
        ≤ (((3 ^ m : ℕ) : ℝ))⁻¹ * ((3 ^ m : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  have hprim_shift : ∀ ζ : ZMod (3 ^ m),
      ¬ (3 ∣ (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))).val) := by
    intro ζ h3
    have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    have hcast0 : (ZMod.castHom h3n (ZMod 3)) (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n))) = 0 := by
      rw [← ZMod.natCast_zmod_val (ξ - _), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ 3).mpr h3
    rw [map_sub, map_natCast] at hcast0
    have hshift0 : ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 3).mpr (dvd_mul_of_dvd_right h3dvd_shift _)
    rw [hshift0, sub_zero] at hcast0
    rw [← ZMod.natCast_zmod_val ξ, map_natCast] at hcast0
    exact hprim ((ZMod.natCast_eq_zero_iff ξ.val 3).mp hcast0)
  calc ‖∑ ζ : ZMod (3 ^ m), normDft3 m g ζ * normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)))‖
      ≤ ∑ ζ : ZMod (3 ^ m), ‖normDft3 m g ζ * normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)))‖ :=
        norm_sum_le _ _
    _ = ∑ ζ : ZMod (3 ^ m), ‖normDft3 m g ζ‖ * ‖normDft3 n v (ξ - ((ζ.val * 3 ^ (n - m) : ℕ) : ZMod (3 ^ n)))‖ :=
        Finset.sum_congr rfl fun _ _ => norm_mul _ _
    _ ≤ ∑ _ : ZMod (3 ^ m), (1 * B) := Finset.sum_le_sum fun ζ _ =>
        mul_le_mul (hcoeff_le ζ) (hv _ (hprim_shift ζ)) (norm_nonneg _) zero_le_one
    _ = (3 : ℝ) ^ m * B := by simp [ZMod.card]

private theorem one_sub_inv_pow_le_half (L : ℕ) (_hL : 1 ≤ L) :
    (1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L) ≤ 1 / 2 := by
  have hnn : 0 ≤ 1 - ((2 : ℝ) ^ L)⁻¹ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith only [this]
  have hexp : 1 - ((2 : ℝ) ^ L)⁻¹ ≤ Real.exp (-(((2 : ℝ) ^ L)⁻¹)) := by
    have h := Real.add_one_le_exp (-(((2 : ℝ) ^ L)⁻¹))
    linarith only [h]
  have hpow : (1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L) ≤ Real.exp (-1) := by
    calc (1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)
        ≤ (Real.exp (-(((2 : ℝ) ^ L)⁻¹))) ^ (2 ^ L) := pow_le_pow_left₀ hnn hexp _
      _ = Real.exp (((2 ^ L : ℕ) : ℝ) * -(((2 : ℝ) ^ L)⁻¹)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-1) := by
          congr 1; push_cast; field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he2
  exact hpow.trans hinv

/-- **Property (iii) — Uniform Exponential `3`-Adic Fourier Decay Across ALL Scales**:
for every `ε ∈ (0, 1/2)`, `L ≥ 1`, `m₀ ≥ 1`, `r : ℕ`, and EVERY `ξ ≠ 0` in `ZMod (3^(j_r))`:
`‖normDft3 (ladderJ L m₀ r) (coldFrozenStackZMod ε L m₀ hL hm₀ r) ξ‖ ≤ 40 * (9 / 10)^m₀`! -/
theorem normDft3_coldFrozenStack_le {ε : ℝ} {L m₀ : ℕ} (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀)
    (hε0 : 0 ≤ ε) (hε2 : 2 * ε ≤ 1) (r : ℕ)
    {ξ : ZMod (3 ^ ladderJ L m₀ r)} (hξ : ξ ≠ 0) :
    ‖normDft3 (ladderJ L m₀ r) (coldFrozenStackZMod ε L m₀ hL hm₀ r) ξ‖ ≤
      40 * (9 / 10 : ℝ) ^ m₀ := by
  have hε_le1 : ε ≤ 1 := by linarith only [hε0, hε2]
  have hhalf_le : (1 / 2 : ℝ) ≤ 9 / 10 := by norm_num
  have h1m2 := one_sub_inv_pow_le_half L hL
  -- Elementary bound for a single primitive shell `r`:
  have hshell0 : ∀ η : ZMod (3 ^ ladderJ L m₀ 0), ¬ (3 ∣ η.val) →
      ‖normDft3 (ladderJ L m₀ 0)
          (twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)) η‖ ≤
        40 * (9 / 10 : ℝ) ^ m₀ := by
    intro η hprim
    have hR0 : ladderR L m₀ 0 = m₀ * (L * 2 ^ L) := rfl
    have hj0 : 1 ≤ ladderJ L m₀ 0 := ladderJ_pos L m₀ 0 hL hm₀
    have hLR0 : L ≤ ladderR L m₀ 0 := ladderR_ge_L L m₀ 0 hL hm₀
    have hbd := normDft3_twistedVec_bound (L := L) (W := ladderW L m₀ 0)
      (R := ladderR L m₀ 0) (K₀ := 2 * ladderR L m₀ 0) (j := ladderJ L m₀ 0) hj0 hLR0 hprim
    have hR_ge_m : m₀ ≤ ladderR L m₀ 0 := by
      rw [hR0]
      have : 1 ≤ L * 2 ^ L := Nat.mul_pos hL (Nat.two_pow_pos L)
      exact Nat.le_mul_of_pos_right m₀ this
    have ht1 : (9 / 10 : ℝ) ^ (ladderW L m₀ 0 / 2) ≤ (9 / 10 : ℝ) ^ m₀ := by
      have hW : ladderW L m₀ 0 / 2 = ladderR L m₀ 0 := by unfold ladderW; omega
      rw [hW]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hR_ge_m
    have ht2 : (1 - ((2 : ℝ) ^ L)⁻¹) ^ (ladderR L m₀ 0 / L) ≤ (9 / 10 : ℝ) ^ m₀ := by
      have hdiv : ladderR L m₀ 0 / L = m₀ * 2 ^ L := by
        rw [hR0, show m₀ * (L * 2 ^ L) = L * (m₀ * 2 ^ L) by ring, Nat.mul_div_cancel_left _ hL]
      rw [hdiv, mul_comm, pow_mul]
      calc ((1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)) ^ m₀
          ≤ (1 / 2 : ℝ) ^ m₀ := pow_le_pow_left₀ (pow_nonneg (by
            have : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            linarith only [this]) _) h1m2 m₀
        _ ≤ (9 / 10 : ℝ) ^ m₀ := pow_le_pow_left₀ (by norm_num) hhalf_le m₀
    have ht3 : ((2 : ℝ) ^ (2 * ladderR L m₀ 0))⁻¹ ≤ (9 / 10 : ℝ) ^ m₀ := by
      rw [← inv_pow]
      calc ((2 : ℝ)⁻¹) ^ (2 * ladderR L m₀ 0)
          ≤ ((2 : ℝ)⁻¹) ^ m₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ (9 / 10 : ℝ) ^ m₀ := pow_le_pow_left₀ (by norm_num) (by norm_num) m₀
    have ht4 : 12 * (2 : ℝ) ^ (ladderR L m₀ 0 + ladderW L m₀ 0 + 2 * ladderR L m₀ 0) /
        (3 : ℝ) ^ (ladderJ L m₀ 0 - 1) ≤ 36 * (9 / 10 : ℝ) ^ m₀ := by
      set R := ladderR L m₀ 0
      have h5R : R + ladderW L m₀ 0 + 2 * R = 5 * R := by unfold ladderW; omega
      have h6R : ladderJ L m₀ 0 = 6 * R := rfl
      have hpow3 : (3 : ℝ) ^ (6 * R) = 3 * (3 : ℝ) ^ (6 * R - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hrew : 12 * (2 : ℝ) ^ (5 * R) / (3 : ℝ) ^ (6 * R - 1) =
          36 * ((32 / 729 : ℝ) ^ R) := by
        have h3ne : (3 : ℝ) ^ (6 * R - 1) ≠ 0 := by positivity
        have h25 : (2 : ℝ) ^ (5 * R) = (32 : ℝ) ^ R := by rw [pow_mul]; norm_num
        have h36 : (3 : ℝ) ^ (6 * R) = (729 : ℝ) ^ R := by rw [pow_mul]; norm_num
        rw [h25, div_pow, ← h36, hpow3]; field_simp [h3ne]; ring
      rw [h5R, h6R, hrew]
      have hle : (32 / 729 : ℝ) ^ R ≤ (9 / 10 : ℝ) ^ m₀ :=
        le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (32 / 729 : ℝ) ≤ 9 / 10) R)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR_ge_m)
      linarith only [hle]
    linarith only [hbd, ht1, ht2, ht3, ht4, show (0 : ℝ) ≤ (9 / 10 : ℝ) ^ m₀ by positivity]
  have hshell_succ : ∀ (k : ℕ) (η : ZMod (3 ^ ladderJ L m₀ (k + 1))), ¬ (3 ∣ η.val) →
      (3 : ℝ) ^ ladderJ L m₀ k *
        ‖normDft3 (ladderJ L m₀ (k + 1))
          (twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) (ladderJ L m₀ (k + 1))) η‖ ≤
        40 * (9 / 10 : ℝ) ^ m₀ := by
    intro k η hprim
    set u : ℕ := ladderJ L m₀ k
    have hu_ge_m : m₀ ≤ u := by
      have hR := ladderR_ge_base L m₀ k hL
      have h1 : 1 ≤ L * 2 ^ L := Nat.mul_pos hL (Nat.two_pow_pos L)
      have hmu : m₀ ≤ ladderR L m₀ k := le_trans (Nat.le_mul_of_pos_right m₀ h1) hR
      dsimp only [u, ladderJ]; omega
    have hRk : ladderR L m₀ (k + 1) = ladderFactor L * u := rfl
    have hj_pos : 1 ≤ ladderJ L m₀ (k + 1) := ladderJ_pos L m₀ (k + 1) hL hm₀
    have hLRk : L ≤ ladderR L m₀ (k + 1) := ladderR_ge_L L m₀ (k + 1) hL hm₀
    have hbd := normDft3_twistedVec_bound (L := L) (W := ladderW L m₀ (k + 1))
      (R := ladderR L m₀ (k + 1)) (K₀ := 2 * ladderR L m₀ (k + 1))
      (j := ladderJ L m₀ (k + 1)) hj_pos hLRk hprim
    have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ u)
    have hD32 : 32 ≤ ladderFactor L := by have := ladderFactor_ge L hL; omega
    have ht1 : (3 : ℝ) ^ u * (9 / 10 : ℝ) ^ (ladderW L m₀ (k + 1) / 2) ≤ (9 / 10 : ℝ) ^ m₀ := by
      have hW : ladderW L m₀ (k + 1) / 2 = ladderFactor L * u := by unfold ladderW; rw [hRk]; omega
      rw [hW, pow_mul, ← mul_pow]
      have hbase : (3 : ℝ) * (9 / 10 : ℝ) ^ ladderFactor L ≤ 1 / 2 := by
        have h1 : (9 / 10 : ℝ) ^ ladderFactor L ≤ (9 / 10 : ℝ) ^ 32 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hD32
        have h2 : (3 : ℝ) * (9 / 10 : ℝ) ^ 32 ≤ 1 / 2 := by norm_num
        linarith only [h1, h2]
      calc ((3 : ℝ) * (9 / 10 : ℝ) ^ ladderFactor L) ^ u
          ≤ (1 / 2 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) hbase u
        _ ≤ (9 / 10 : ℝ) ^ u := pow_le_pow_left₀ (by norm_num) hhalf_le u
        _ ≤ (9 / 10 : ℝ) ^ m₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge_m
    have ht2 : (3 : ℝ) ^ u * (1 - ((2 : ℝ) ^ L)⁻¹) ^ (ladderR L m₀ (k + 1) / L) ≤ (9 / 10 : ℝ) ^ m₀ := by
      have hdiv : ladderR L m₀ (k + 1) / L = 2 ^ L * (32 * u) := by
        rw [hRk]; unfold ladderFactor
        rw [show 32 * L * 2 ^ L * u = L * (2 ^ L * (32 * u)) by ring, Nat.mul_div_cancel_left _ hL]
      rw [hdiv, pow_mul, show (32 * u : ℕ) = 32 * u from rfl, pow_mul, ← mul_pow]
      have hbase : (3 : ℝ) * ((1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)) ^ 32 ≤ 1 / 2 := by
        have hnn : 0 ≤ (1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L) := pow_nonneg (by
          have : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          linarith only [this]) _
        have h1 : ((1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)) ^ 32 ≤ (1 / 2 : ℝ) ^ 32 :=
          pow_le_pow_left₀ hnn h1m2 32
        have h2 : (3 : ℝ) * (1 / 2 : ℝ) ^ 32 ≤ 1 / 2 := by norm_num
        linarith only [h1, h2]
      calc ((3 : ℝ) * ((1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)) ^ 32) ^ u
          ≤ (1 / 2 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) hbase u
        _ ≤ (9 / 10 : ℝ) ^ u := pow_le_pow_left₀ (by norm_num) hhalf_le u
        _ ≤ (9 / 10 : ℝ) ^ m₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge_m
    have ht3 : (3 : ℝ) ^ u * ((2 : ℝ) ^ (2 * ladderR L m₀ (k + 1)))⁻¹ ≤ (9 / 10 : ℝ) ^ m₀ := by
      rw [hRk, ← inv_pow, show 2 * (ladderFactor L * u) = (2 * ladderFactor L) * u by ring,
        pow_mul, ← mul_pow]
      have hbase : (3 : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * ladderFactor L) ≤ 1 / 2 := by
        have h1 : ((2 : ℝ)⁻¹) ^ (2 * ladderFactor L) ≤ ((2 : ℝ)⁻¹) ^ 64 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : (3 : ℝ) * ((2 : ℝ)⁻¹) ^ 64 ≤ 1 / 2 := by norm_num
        linarith only [h1, h2]
      calc ((3 : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * ladderFactor L)) ^ u
          ≤ (1 / 2 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) hbase u
        _ ≤ (9 / 10 : ℝ) ^ u := pow_le_pow_left₀ (by norm_num) hhalf_le u
        _ ≤ (9 / 10 : ℝ) ^ m₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge_m
    have ht4 : (3 : ℝ) ^ u * (12 * (2 : ℝ) ^ (ladderR L m₀ (k + 1) + ladderW L m₀ (k + 1) +
        2 * ladderR L m₀ (k + 1)) / (3 : ℝ) ^ (ladderJ L m₀ (k + 1) - 1)) ≤ 36 * (9 / 10 : ℝ) ^ m₀ := by
      set R := ladderR L m₀ (k + 1)
      have h5R : R + ladderW L m₀ (k + 1) + 2 * R = 5 * R := by unfold ladderW; omega
      have h6R : ladderJ L m₀ (k + 1) = 6 * R := rfl
      have hpow3 : (3 : ℝ) ^ (6 * R) = 3 * (3 : ℝ) ^ (6 * R - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hrew : 12 * (2 : ℝ) ^ (5 * R) / (3 : ℝ) ^ (6 * R - 1) =
          36 * ((32 / 729 : ℝ) ^ R) := by
        have h3ne : (3 : ℝ) ^ (6 * R - 1) ≠ 0 := by positivity
        have h25 : (2 : ℝ) ^ (5 * R) = (32 : ℝ) ^ R := by rw [pow_mul]; norm_num
        have h36 : (3 : ℝ) ^ (6 * R) = (729 : ℝ) ^ R := by rw [pow_mul]; norm_num
        rw [h25, div_pow, ← h36, hpow3]; field_simp [h3ne]; ring
      rw [h5R, h6R, hrew, show (3 : ℝ) ^ u * (36 * (32 / 729 : ℝ) ^ R) =
          36 * ((3 : ℝ) ^ u * (32 / 729 : ℝ) ^ (ladderFactor L * u)) by
            rw [hRk]; ring, pow_mul, ← mul_pow]
      have hbase : (3 : ℝ) * (32 / 729 : ℝ) ^ ladderFactor L ≤ 1 / 2 := by
        have h1 : (32 / 729 : ℝ) ^ ladderFactor L ≤ (32 / 729 : ℝ) ^ 32 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hD32
        have h2 : (3 : ℝ) * (32 / 729 : ℝ) ^ 32 ≤ 1 / 2 := by norm_num
        linarith only [h1, h2]
      have hle : ((3 : ℝ) * (32 / 729 : ℝ) ^ ladderFactor L) ^ u ≤ (9 / 10 : ℝ) ^ m₀ :=
        le_trans (pow_le_pow_left₀ (by positivity) hbase u)
          (le_trans (pow_le_pow_left₀ (by norm_num) hhalf_le u)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge_m))
      linarith only [hle]
    have hexpand : (3 : ℝ) ^ u * ((9 / 10 : ℝ) ^ (ladderW L m₀ (k + 1) / 2) +
        (1 - ((2 : ℝ) ^ L)⁻¹) ^ (ladderR L m₀ (k + 1) / L) +
        ((2 : ℝ) ^ (2 * ladderR L m₀ (k + 1)))⁻¹ +
        12 * (2 : ℝ) ^ (ladderR L m₀ (k + 1) + ladderW L m₀ (k + 1) + 2 * ladderR L m₀ (k + 1)) /
          (3 : ℝ) ^ (ladderJ L m₀ (k + 1) - 1)) ≤ 40 * (9 / 10 : ℝ) ^ m₀ := by
      linarith only [ht1, ht2, ht3, ht4, show (0 : ℝ) ≤ (9 / 10 : ℝ) ^ m₀ by positivity]
    exact hmul.trans hexpand
  -- Inductive shell-orthogonality proof across `r`:
  induction r with
  | zero =>
    by_cases h3 : 3 ∣ ξ.val
    · -- `coldFrozenStack 0 = 1 + ε * v*_0`; constant `1` vanishes for `ξ ≠ 0`, `v*_0` vanishes for `3 ∣ ξ`!
      have hsplit : coldFrozenStackZMod ε L m₀ hL hm₀ 0 =
          fun x => (1 : ℂ) + (ε : ℂ) * twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0)
            (ladderJ L m₀ 0) x := by
        funext x; unfold coldFrozenStackZMod coldFrozenStack twistedMult twistedVecZMod; push_cast; rfl
      have h1_zero : normDft3 (ladderJ L m₀ 0) (fun _ => (1 : ℂ)) ξ = 0 := by
        unfold normDft3 dft3
        simp only [one_mul, sum_e3_eq, hξ, ↓reduceIte, mul_zero]
      have hv_zero : normDft3 (ladderJ L m₀ 0)
          (twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)) ξ = 0 := by
        apply normDft3_eq_zero_of_fiber_zero (ladderJ_pos L m₀ 0 hL hm₀) _ h3
        intro a
        have hsumR := twistedVec_fiber_sum_zero (L := L) (W := ladderW L m₀ 0)
          (R := ladderR L m₀ 0) (ladderJ_pos L m₀ 0 hL hm₀) a
        have hcast : ∑ d : Fin 3, twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0)
            (ladderJ L m₀ 0) ((a.val + d.val * 3 ^ (ladderJ L m₀ 0 - 1) : ℕ) : ZMod (3 ^ ladderJ L m₀ 0)) =
            ((∑ d : Fin 3, twistedVec L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)
              (fiberEquiv3 (ladderJ_pos L m₀ 0 hL hm₀) (a, d)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold twistedVecZMod fiberEquiv3
          congr 2; apply Fin.ext
          have hlt : a.val + d.val * 3 ^ (ladderJ L m₀ 0 - 1) < 3 ^ ladderJ L m₀ 0 := by
            have hpow : 3 * 3 ^ (ladderJ L m₀ 0 - 1) = 3 ^ ladderJ L m₀ 0 := by
              rw [← pow_succ']; congr 1; have := ladderJ_pos L m₀ 0 hL hm₀; omega
            rw [← hpow]; nlinarith only [a.isLt, d.isLt]
          exact ZMod.val_cast_of_lt hlt
        rw [hcast, hsumR, Complex.ofReal_zero]
      have htot0 : normDft3 (ladderJ L m₀ 0) (coldFrozenStackZMod ε L m₀ hL hm₀ 0) ξ = 0 := by
        rw [hsplit]
        have hlin : normDft3 (ladderJ L m₀ 0)
            (fun x => (1 : ℂ) + (ε : ℂ) * twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0)
              (ladderJ L m₀ 0) x) ξ =
          normDft3 (ladderJ L m₀ 0) (fun _ => (1 : ℂ)) ξ +
            (ε : ℂ) * normDft3 (ladderJ L m₀ 0)
              (twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)) ξ := by
          unfold normDft3 dft3
          have hsum : ∑ x : ZMod (3 ^ ladderJ L m₀ 0),
              ((1 : ℂ) + (ε : ℂ) * twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0)
                (ladderJ L m₀ 0) x) * e3 (ladderJ L m₀ 0) (ξ * x) =
              (∑ x : ZMod (3 ^ ladderJ L m₀ 0), (1 : ℂ) * e3 (ladderJ L m₀ 0) (ξ * x)) +
              (ε : ℂ) * ∑ x : ZMod (3 ^ ladderJ L m₀ 0),
                twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0) x *
                  e3 (ladderJ L m₀ 0) (ξ * x) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum]; ring
        rw [hlin, h1_zero, hv_zero]; ring
      rw [htot0, norm_zero]; positivity
    · have hsplit : normDft3 (ladderJ L m₀ 0) (coldFrozenStackZMod ε L m₀ hL hm₀ 0) ξ =
          (ε : ℂ) * normDft3 (ladderJ L m₀ 0)
            (twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)) ξ := by
        unfold normDft3 dft3 coldFrozenStackZMod coldFrozenStack twistedMult twistedVecZMod
        have h1 : ∑ x : ZMod (3 ^ ladderJ L m₀ 0),
            ((1 + ε * twistedVec L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)
              ⟨x.val, ZMod.val_lt x⟩ : ℝ) : ℂ) * e3 (ladderJ L m₀ 0) (ξ * x) =
            (∑ x : ZMod (3 ^ ladderJ L m₀ 0), e3 (ladderJ L m₀ 0) (ξ * x)) +
            (ε : ℂ) * ∑ x : ZMod (3 ^ ladderJ L m₀ 0),
              (twistedVec L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)
                ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 (ladderJ L m₀ 0) (ξ * x) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_; push_cast; ring
        rw [h1, sum_e3_eq, show (if ξ = 0 then ((3 ^ ladderJ L m₀ 0 : ℕ) : ℂ) else 0) = 0 by simp [hξ],
          zero_add]; ring
      rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
      calc ε * ‖normDft3 (ladderJ L m₀ 0)
              (twistedVecZMod L (ladderW L m₀ 0) (ladderR L m₀ 0) (ladderJ L m₀ 0)) ξ‖
          ≤ 1 * (40 * (9 / 10 : ℝ) ^ m₀) :=
            mul_le_mul hε_le1 (hshell0 ξ h3) (norm_nonneg _) zero_le_one
        _ = 40 * (9 / 10 : ℝ) ^ m₀ := one_mul _
  | succ k ih =>
    let j1 := ladderJ L m₀ k
    let j2 := ladderJ L m₀ (k + 1)
    have hj_lt : j1 < j2 := ladderJ_lt_succ L m₀ k hL hm₀
    have hj_pos : 1 ≤ j2 := ladderJ_pos L m₀ (k + 1) hL hm₀
    -- Write `f_{k+1} = lift(f_k) + Δ_{k+1}` where `Δ_{k+1} = g_lift * (ε * v*_{k+1})` and `‖g‖_∞ ≤ 1`:
    let gPrev : ZMod (3 ^ j1) → ℂ := fun y =>
      let val := coldFrozenStack ε L m₀ hL hm₀ k ⟨y.val, ZMod.val_lt y⟩
      if val ≤ 1 then (val : ℂ) else 0
    have hg_le1 : ∀ y : ZMod (3 ^ j1), ‖gPrev y‖ ≤ 1 := by
      intro y
      dsimp only [gPrev]
      have hnn : 0 ≤ coldFrozenStack ε L m₀ hL hm₀ k ⟨y.val, ZMod.val_lt y⟩ :=
        le_trans (pow_nonneg (by linarith only [hε2]) _)
          (coldFrozenStack_bounds hL hm₀ hε0 hε2 k _).1
      split_ifs with hle
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
      · rw [norm_zero]; exact zero_le_one
    have hdecomp : coldFrozenStackZMod ε L m₀ hL hm₀ (k + 1) =
        fun x : ZMod (3 ^ j2) =>
          coldFrozenStackZMod ε L m₀ hL hm₀ k ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) +
          (ε : ℂ) * (gPrev ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
            twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 x) := by
      funext x
      unfold coldFrozenStackZMod twistedVecZMod
      set prev := taoLift (le_of_lt hj_lt) (coldFrozenStack ε L m₀ hL hm₀ k) ⟨x.val, ZMod.val_lt x⟩
      change ((if prev ≤ 1 then
          prev * twistedMult ε L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 ⟨x.val, ZMod.val_lt x⟩
        else prev : ℝ) : ℂ) = _
      have hmod_val : (((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1))).val = x.val % 3 ^ j1 :=
        ZMod.val_cast_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      have hfin : (⟨(((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1))).val, ZMod.val_lt _⟩ : Fin (3 ^ j1)) =
          ⟨x.val % 3 ^ j1, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext hmod_val
      dsimp only [prev, gPrev, taoLift, twistedMult]
      rw [hfin]
      by_cases hle : coldFrozenStack ε L m₀ hL hm₀ k ⟨x.val % 3 ^ j1, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤ 1
      · simp only [hle, ↓reduceIte]; push_cast; ring
      · simp only [hle, ↓reduceIte]; ring
    have hlin : normDft3 j2 (coldFrozenStackZMod ε L m₀ hL hm₀ (k + 1)) ξ =
        normDft3 j2 (fun x : ZMod (3 ^ j2) =>
          coldFrozenStackZMod ε L m₀ hL hm₀ k ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1))) ξ +
        (ε : ℂ) * normDft3 j2 (fun x : ZMod (3 ^ j2) =>
          gPrev ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
            twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 x) ξ := by
      rw [hdecomp]
      unfold normDft3 dft3
      have hsum : ∑ x : ZMod (3 ^ j2),
          (coldFrozenStackZMod ε L m₀ hL hm₀ k ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) +
            (ε : ℂ) * (gPrev ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
              twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 x)) *
            e3 j2 (ξ * x) =
          (∑ x : ZMod (3 ^ j2),
            coldFrozenStackZMod ε L m₀ hL hm₀ k ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
              e3 j2 (ξ * x)) +
          (ε : ℂ) * ∑ x : ZMod (3 ^ j2),
            (gPrev ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
              twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 x) *
              e3 j2 (ξ * x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]; ring
    rw [hlin]
    by_cases h3 : 3 ∣ ξ.val
    · -- Shell orthogonality Case 1 (`3 ∣ ξ`): top increment `Δ_{k+1}` vanishes identically!
      have hΔ0 : normDft3 j2 (fun x : ZMod (3 ^ j2) =>
          gPrev ((x.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) *
            twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2 x) ξ = 0 := by
        apply normDft3_eq_zero_of_fiber_zero hj_pos _ h3
        intro a
        have hg_const : ∀ d : Fin 3,
            gPrev (((((a.val + d.val * 3 ^ (j2 - 1) : ℕ) : ZMod (3 ^ j2)).val % 3 ^ j1 : ℕ) :
              ZMod (3 ^ j1))) =
            gPrev ((a.val % 3 ^ j1 : ℕ) : ZMod (3 ^ j1)) := by
          intro d
          congr 2
          have hpow : 3 * 3 ^ (j2 - 1) = 3 ^ j2 := by rw [← pow_succ']; congr 1; omega
          have hlt : a.val + d.val * 3 ^ (j2 - 1) < 3 ^ j2 := by
            rw [← hpow]; nlinarith only [a.isLt, d.isLt]
          rw [ZMod.val_cast_of_lt hlt]
          rcases Nat.pow_dvd_pow 3 (by omega : j1 ≤ j2 - 1) with ⟨q, hq⟩
          generalize a.val = av
          rw [hq, show av + d.val * (3 ^ j1 * q) = av + 3 ^ j1 * (d.val * q) by ring,
            Nat.add_mul_mod_self_left]
        rw [Finset.sum_congr rfl fun d _ => by rw [hg_const d], ← Finset.mul_sum]
        have hsumR := twistedVec_fiber_sum_zero (L := L) (W := ladderW L m₀ (k + 1))
          (R := ladderR L m₀ (k + 1)) hj_pos a
        have hcast : ∑ d : Fin 3, twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2
            ((a.val + d.val * 3 ^ (j2 - 1) : ℕ) : ZMod (3 ^ j2)) =
            ((∑ d : Fin 3, twistedVec L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2
              (fiberEquiv3 hj_pos (a, d)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold twistedVecZMod fiberEquiv3
          congr 2; apply Fin.ext
          have hpow : 3 * 3 ^ (j2 - 1) = 3 ^ j2 := by rw [← pow_succ']; congr 1; omega
          have hlt : a.val + d.val * 3 ^ (j2 - 1) < 3 ^ j2 := by
            rw [← hpow]; nlinarith only [a.isLt, d.isLt]
          exact ZMod.val_cast_of_lt hlt
        rw [hcast, hsumR, Complex.ofReal_zero, mul_zero]
      rw [hΔ0, mul_zero, add_zero, normDft3_lift_eq (le_of_lt hj_lt)]
      split_ifs with hdvd
      · have hη_ne0 : ((ξ.val / 3 ^ (j2 - j1) : ℕ) : ZMod (3 ^ j1)) ≠ 0 := by
          intro h0
          have hdiv_dvd : 3 ^ j1 ∣ ξ.val / 3 ^ (j2 - j1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
          rcases hdvd with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (Nat.pow_pos (by decide))] at hdiv_dvd
          rcases hdiv_dvd with ⟨t, rfl⟩
          have hpow : 3 ^ j2 = 3 ^ (j2 - j1) * 3 ^ j1 := by rw [← pow_add]; congr 1; omega
          have hξ0 : ξ = 0 := by
            have hlt : ξ.val < 3 ^ j2 := ZMod.val_lt ξ
            rw [hq, ← mul_assoc, ← hpow] at hlt
            have ht0 : t = 0 := by
              by_contra hne
              have : 3 ^ j2 * 1 ≤ 3 ^ j2 * t := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hne)
              omega
            rw [ht0] at hq; simp at hq; exact hq
          exact hξ hξ0
        exact ih hη_ne0
      · rw [norm_zero]; positivity
    · -- Shell orthogonality Case 2 (`3 ∤ ξ`): lower-scale lift vanishes identically!
      have hndvd : ¬ (3 ^ (j2 - j1) ∣ ξ.val) := fun h =>
        h3 (dvd_trans (dvd_pow_self 3 (by omega)) h)
      rw [normDft3_lift_eq (le_of_lt hj_lt)]
      simp only [hndvd, ↓reduceIte, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε0]
      set B : ℝ := 40 * (9 / 10 : ℝ) ^ m₀ / (3 : ℝ) ^ j1
      have hB_nn : 0 ≤ B := by positivity
      have hv_bd : ∀ η : ZMod (3 ^ j2), ¬ (3 ∣ η.val) →
          ‖normDft3 j2 (twistedVecZMod L (ladderW L m₀ (k + 1)) (ladderR L m₀ (k + 1)) j2) η‖ ≤ B := by
        intro η hp
        have hs := hshell_succ k η hp
        exact (le_div_iff₀' (by positivity : (0 : ℝ) < (3 : ℝ) ^ j1)).mpr hs
      have hconv_bd := normDft3_mul_lift_le hj_lt hg_le1 hB_nn hv_bd h3
      have hcancel : (3 : ℝ) ^ j1 * B = 40 * (9 / 10 : ℝ) ^ m₀ := by
        dsimp only [B]; field_simp [show (3 : ℝ) ^ j1 ≠ 0 by positivity]
      rw [hcancel] at hconv_bd
      calc ε * ‖normDft3 j2 _ ξ‖ ≤ 1 * (40 * (9 / 10 : ℝ) ^ m₀) :=
            mul_le_mul hε_le1 hconv_bd (norm_nonneg _) zero_le_one
        _ = 40 * (9 / 10 : ℝ) ^ m₀ := one_mul _

/-! ### Full `K_2^m` Affine Lock & Master Wall-1 Barrier 11 Theorem -/

/-- Union bad set across all scales `r = 0..K` of `coldFrozenStack`. -/
noncomputable def coldBadSet (L m₀ V_max K : ℕ) : Finset (Fin (3 ^ ladderJ L m₀ K)) :=
  Finset.univ.filter fun t =>
    ∃ r ∈ Finset.range (K + 1),
      (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
        twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))

private theorem affineLocked_coldFrozenStack {ε : ℝ} {L m₀ V_max K : ℕ}
    (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) (t : Fin (3 ^ ladderJ L m₀ K))
    (ht : t ∉ coldBadSet L m₀ V_max K) :
    AffineLocked (coldFrozenStack ε L m₀ hL hm₀ K) V_max t := by
  intro v B hv hB
  have hgood_all : ∀ r ≤ K,
      (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
        twistedGoodSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1)) := by
    intro r hrK
    have hnot : (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∉
        twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1)) := fun hbad =>
      ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, r, Finset.mem_range.mpr (by omega), hbad⟩)
    have hlt := Nat.mod_lt (t.val % 3 ^ ladderJ L m₀ r) (Nat.pow_pos (by decide) : 0 < 3 ^ (ladderJ L m₀ r - 1))
    unfold twistedBadSet at hnot
    unfold twistedGoodSet
    rw [Finset.mem_filter] at hnot ⊢
    refine ⟨Finset.mem_range.mpr hlt, ?_⟩
    by_contra h
    exact hnot ⟨Finset.mem_range.mpr hlt, h⟩
  have hlock : ∀ r (hrK : r ≤ K),
      coldFrozenStack ε L m₀ hL hm₀ r
        ⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ ladderJ L m₀ r,
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      coldFrozenStack ε L m₀ hL hm₀ r
        ⟨t.val % 3 ^ ladderJ L m₀ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    intro r
    induction r with
    | zero =>
      intro hrK
      set j0 := ladderJ L m₀ 0
      have hdvd : 3 ^ j0 ∣ 3 ^ ladderJ L m₀ K := Nat.pow_dvd_pow 3 (ladderJ_mono hL hm₀ (Nat.zero_le K))
      have hmod_eq : ((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j0 =
          (2 ^ v * (t.val % 3 ^ j0) + B) % 3 ^ j0 := by
        rw [Nat.mod_mod_of_dvd _ hdvd]
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      change twistedMult ε L (ladderW L m₀ 0) (ladderR L m₀ 0) j0 _ =
        twistedMult ε L (ladderW L m₀ 0) (ladderR L m₀ 0) j0 _
      unfold twistedMult
      congr 2
      have hfin : (⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j0,
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ j0)) =
        ⟨(2 ^ v * (t.val % 3 ^ j0) + B) % 3 ^ j0, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
        Fin.ext hmod_eq
      rw [hfin]
      exact twistedVec_affine_lock (ladderJ_pos L m₀ 0 hL hm₀) hL (ladderR_ge_L L m₀ 0 hL hm₀)
        hv hB ⟨t.val % 3 ^ j0, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ (hgood_all 0 hrK)
    | succ r ih =>
      intro hrK
      set j2 := ladderJ L m₀ (r + 1)
      have hj12 : ladderJ L m₀ r ≤ j2 := le_of_lt (ladderJ_lt_succ L m₀ r hL hm₀)
      have hdvd : 3 ^ j2 ∣ 3 ^ ladderJ L m₀ K := Nat.pow_dvd_pow 3 (ladderJ_mono hL hm₀ hrK)
      have hprev_eq :
          taoLift hj12 (coldFrozenStack ε L m₀ hL hm₀ r)
            ⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
          taoLift hj12 (coldFrozenStack ε L m₀ hL hm₀ r)
            ⟨t.val % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        unfold taoLift
        have h1 : (((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2) % 3 ^ ladderJ L m₀ r =
            ((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ ladderJ L m₀ r :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hj12)
        have h2 : (t.val % 3 ^ j2) % 3 ^ ladderJ L m₀ r = t.val % 3 ^ ladderJ L m₀ r :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hj12)
        have hf1 : (⟨(((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2) % 3 ^ ladderJ L m₀ r,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ ladderJ L m₀ r)) =
          ⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ ladderJ L m₀ r,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext h1
        have hf2 : (⟨(t.val % 3 ^ j2) % 3 ^ ladderJ L m₀ r,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ ladderJ L m₀ r)) =
          ⟨t.val % 3 ^ ladderJ L m₀ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext h2
        rw [hf1, hf2]
        exact ih (by omega)
      have hM_eq :
          twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1)) j2
            ⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
          twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1)) j2
            ⟨t.val % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        have hmod_eq : ((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2 =
            (2 ^ v * (t.val % 3 ^ j2) + B) % 3 ^ j2 := by
          rw [Nat.mod_mod_of_dvd _ hdvd]
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        unfold twistedMult
        congr 2
        have hfin : (⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2,
            Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ j2)) =
          ⟨(2 ^ v * (t.val % 3 ^ j2) + B) % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
          Fin.ext hmod_eq
        rw [hfin]
        exact twistedVec_affine_lock (ladderJ_pos L m₀ (r + 1) hL hm₀) hL
          (ladderR_ge_L L m₀ (r + 1) hL hm₀) hv hB
          ⟨t.val % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ (hgood_all (r + 1) hrK)
      set prev1 := taoLift hj12 (coldFrozenStack ε L m₀ hL hm₀ r)
        ⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      set prev2 := taoLift hj12 (coldFrozenStack ε L m₀ hL hm₀ r)
        ⟨t.val % 3 ^ j2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      change (if prev1 ≤ 1 then prev1 * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1)) j2 _ else prev1) =
        (if prev2 ≤ 1 then prev2 * twistedMult ε L (ladderW L m₀ (r + 1)) (ladderR L m₀ (r + 1)) j2 _ else prev2)
      rw [hprev_eq, hM_eq]
  have hK := hlock K le_rfl
  have hf1 : (⟨((2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K) % 3 ^ ladderJ L m₀ K,
      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ ladderJ L m₀ K)) =
    ⟨(2 ^ v * t.val + B) % 3 ^ ladderJ L m₀ K, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
    Fin.ext (Nat.mod_mod _ _)
  have hf2 : (⟨t.val % 3 ^ ladderJ L m₀ K, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
      Fin (3 ^ ladderJ L m₀ K)) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  rw [hf1, hf2] at hK
  exact hK

private theorem coldBadSet_card_div_le {L m₀ V_max K : ℕ} (hL : 1 ≤ L) (hm₀ : 1 ≤ m₀) :
    ((coldBadSet L m₀ V_max K).card : ℝ) / ((3 ^ ladderJ L m₀ K : ℕ) : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) *
        ((V_max : ℝ) / (2 : ℝ) ^ L + (1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) := by
  set jK := ladderJ L m₀ K
  have hsub : coldBadSet L m₀ V_max K ⊆
      (Finset.range (K + 1)).biUnion fun r =>
        Finset.univ.filter fun t : Fin (3 ^ jK) =>
          (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
            twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htU, r, hr, hbad⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨htU, hbad⟩⟩
  have hcard_r : ∀ r ∈ Finset.range (K + 1),
      ((Finset.univ.filter fun t : Fin (3 ^ jK) =>
          (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
            twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ) /
          ((3 ^ jK : ℕ) : ℝ) =
      ((twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ) /
        ((3 ^ (ladderJ L m₀ r - 1) : ℕ) : ℝ) := by
    intro r hr
    have hrK : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set jr := ladderJ L m₀ r
    have hjr_pos : 1 ≤ jr := ladderJ_pos L m₀ r hL hm₀
    have hjr_le : jr - 1 ≤ jK := le_trans (Nat.sub_le jr 1) (ladderJ_mono hL hm₀ hrK)
    have hpow : 3 ^ (jr - 1) * 3 ^ (jK - (jr - 1)) = 3 ^ jK := by rw [← pow_add]; congr 1; omega
    have h3p : 0 < 3 ^ (jr - 1) := Nat.pow_pos (by decide)
    -- Exact bijection `t ↦ (t % 3^(jr - 1), t / 3^(jr - 1))`:
    let eS : Fin (3 ^ (jr - 1)) × Fin (3 ^ (jK - (jr - 1))) ≃ Fin (3 ^ jK) :=
      { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (jr - 1), by rw [← hpow]; nlinarith only [p.1.isLt, p.2.isLt]⟩
        invFun := fun t =>
          (⟨t.val % 3 ^ (jr - 1), Nat.mod_lt _ h3p⟩,
           ⟨t.val / 3 ^ (jr - 1), (Nat.div_lt_iff_lt_mul h3p).mpr (by rw [mul_comm, hpow]; exact t.isLt)⟩)
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
          · rw [Nat.add_mul_div_right _ _ h3p, Nat.div_eq_of_lt a.isLt, zero_add]
        right_inv := fun t => by
          apply Fin.ext; dsimp only
          rw [mul_comm, add_comm]; exact Nat.div_add_mod t.val (3 ^ (jr - 1)) }
    have hmod_simp : ∀ t : Fin (3 ^ jK),
        (t.val % 3 ^ jr) % 3 ^ (jr - 1) = t.val % 3 ^ (jr - 1) := fun t =>
      Nat.mod_mod_of_dvd t.val (Nat.pow_dvd_pow 3 (Nat.sub_le jr 1))
    set B := twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (jr - 1))
    have hcard_eq :
        (Finset.univ.filter fun t : Fin (3 ^ jK) => (t.val % 3 ^ jr) % 3 ^ (jr - 1) ∈ B).card =
        B.card * 3 ^ (jK - (jr - 1)) := by
      have h1 : (Finset.univ.filter fun t : Fin (3 ^ jK) => (t.val % 3 ^ jr) % 3 ^ (jr - 1) ∈ B).card =
          (Finset.univ.filter fun p : Fin (3 ^ (jr - 1)) × Fin (3 ^ (jK - (jr - 1))) =>
            p.1.val ∈ B).card := by
        refine Finset.card_bij (fun t _ => eS.symm t) ?_ ?_ ?_
        · intro t ht
          have hm := (Finset.mem_filter.mp ht).2
          rw [hmod_simp] at hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        · intro t₁ _ t₂ _ h; exact eS.symm.injective h
        · intro p hp
          refine ⟨eS p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.symm_apply_apply p⟩
          rw [hmod_simp]
          change (p.1.val + p.2.val * 3 ^ (jr - 1)) % 3 ^ (jr - 1) ∈ B
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
          exact (Finset.mem_filter.mp hp).2
      rw [h1]
      have h2 : (Finset.univ.filter fun p : Fin (3 ^ (jr - 1)) × Fin (3 ^ (jK - (jr - 1))) => p.1.val ∈ B) =
          (Finset.univ.filter fun a : Fin (3 ^ (jr - 1)) => a.val ∈ B) ×ˢ Finset.univ := by
        ext ⟨a, b⟩; simp
      rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      congr 1
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro n hn
        have hlt : n < 3 ^ (jr - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        exact ⟨⟨n, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [hcard_eq]
    have hpowR : ((3 ^ jK : ℕ) : ℝ) = ((3 ^ (jr - 1) : ℕ) : ℝ) * ((3 ^ (jK - (jr - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hpow.symm
    have hne1 : ((3 ^ (jr - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3p)
    have hne2 : ((3 ^ (jK - (jr - 1)) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    rw [hpowR]; push_cast; field_simp [hne1, hne2]
  have hterm_bd : ∀ r ∈ Finset.range (K + 1),
      ((twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ) /
        ((3 ^ (ladderJ L m₀ r - 1) : ℕ) : ℝ) ≤
      (V_max : ℝ) / (2 : ℝ) ^ L + (1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀ := by
    intro r _
    set R := ladderR L m₀ r
    have hLR : L ≤ R := ladderR_ge_L L m₀ r hL hm₀
    have hNp : 0 < 3 ^ (ladderJ L m₀ r - 1) := Nat.pow_pos (by decide)
    have hcop : Nat.Coprime 2 (3 ^ (ladderJ L m₀ r - 1)) := (by decide : Nat.Coprime 2 3).pow_right _
    have hbd := twistedBadSet_card_le (L := L) (W := ladderW L m₀ r) (R := R) (V_max := V_max) hLR hNp hcop
    have h1m2 := one_sub_inv_pow_le_half L hL
    have hR_ge_base : m₀ * (L * 2 ^ L) ≤ R := ladderR_ge_base L m₀ r hL
    have hR_ge_m : m₀ ≤ R := le_trans (Nat.le_mul_of_pos_right m₀ (Nat.mul_pos hL (Nat.two_pow_pos L))) hR_ge_base
    have hdiv_ge : m₀ * 2 ^ L ≤ R / L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      linarith only [hR_ge_base]
    have ht_late : (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L) ≤ (1 / 2 : ℝ) ^ m₀ := by
      have hnn : 0 ≤ 1 - ((2 : ℝ) ^ L)⁻¹ := by
        have : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        linarith only [this]
      calc (1 - ((2 : ℝ) ^ L)⁻¹) ^ (R / L)
          ≤ (1 - ((2 : ℝ) ^ L)⁻¹) ^ (m₀ * 2 ^ L) :=
            pow_le_pow_of_le_one hnn (by linarith only [show (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ by positivity]) hdiv_ge
        _ = ((1 - ((2 : ℝ) ^ L)⁻¹) ^ (2 ^ L)) ^ m₀ := by rw [mul_comm, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ m₀ := pow_le_pow_left₀ (pow_nonneg hnn _) h1m2 m₀
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (6 * R - 1) := by positivity
    have hpow3 : (3 : ℝ) ^ (6 * R) = 3 * (3 : ℝ) ^ (6 * R - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3R_le : (1 : ℝ) / (3 : ℝ) ^ (6 * R - 1) ≤ (1 / 2 : ℝ) ^ m₀ := by
      have hge : (2 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ (6 * R - 1) := by
        calc (2 : ℝ) ^ m₀ ≤ (3 : ℝ) ^ m₀ := pow_le_pow_left₀ (by norm_num) (by norm_num) m₀
          _ ≤ (3 : ℝ) ^ (6 * R - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) hge
    have ht_carry : ((V_max : ℝ) + 5 * (2 : ℝ) ^ (R + ladderW L m₀ r)) /
        ((3 ^ (ladderJ L m₀ r - 1) : ℕ) : ℝ) ≤ ((V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀ := by
      have hcast : ((3 ^ (ladderJ L m₀ r - 1) : ℕ) : ℝ) = (3 : ℝ) ^ (6 * R - 1) := by
        unfold ladderJ; push_cast; rfl
      have h3R : R + ladderW L m₀ r = 3 * R := by unfold ladderW; omega
      rw [hcast, h3R, add_div]
      have hV : (V_max : ℝ) / (3 : ℝ) ^ (6 * R - 1) ≤ (V_max : ℝ) * (1 / 2 : ℝ) ^ m₀ := by
        rw [div_eq_mul_inv]
        rw [one_div] at h3R_le
        exact mul_le_mul_of_nonneg_left h3R_le (Nat.cast_nonneg _)
      have h5 : 5 * (2 : ℝ) ^ (3 * R) / (3 : ℝ) ^ (6 * R - 1) ≤ 15 * (1 / 2 : ℝ) ^ m₀ := by
        have hrew : 5 * (2 : ℝ) ^ (3 * R) / (3 : ℝ) ^ (6 * R - 1) = 15 * (8 / 729 : ℝ) ^ R := by
          have h23 : (2 : ℝ) ^ (3 * R) = (8 : ℝ) ^ R := by rw [pow_mul]; norm_num
          have h36 : (3 : ℝ) ^ (6 * R) = (729 : ℝ) ^ R := by rw [pow_mul]; norm_num
          rw [h23, div_pow, ← h36, hpow3]; field_simp [ne_of_gt h3pos]; ring
        rw [hrew]
        have hle : (8 / 729 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ m₀ :=
          le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (8 / 729 : ℝ) ≤ 1 / 2) R)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR_ge_m)
        linarith only [hle]
      linarith only [hV, h5]
    linarith only [hbd, ht_late, ht_carry]
  have hcard_le : (coldBadSet L m₀ V_max K).card ≤
      ∑ r ∈ Finset.range (K + 1),
        (Finset.univ.filter fun t : Fin (3 ^ jK) =>
          (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
            twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hposK : (0 : ℝ) < ((3 ^ jK : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  calc ((coldBadSet L m₀ V_max K).card : ℝ) / ((3 ^ jK : ℕ) : ℝ)
      ≤ (∑ r ∈ Finset.range (K + 1),
          ((Finset.univ.filter fun t : Fin (3 ^ jK) =>
            (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
              twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ)) /
          ((3 ^ jK : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hposK)
    _ = ∑ r ∈ Finset.range (K + 1),
          ((Finset.univ.filter fun t : Fin (3 ^ jK) =>
            (t.val % 3 ^ ladderJ L m₀ r) % 3 ^ (ladderJ L m₀ r - 1) ∈
              twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ) /
            ((3 ^ jK : ℕ) : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    _ = ∑ r ∈ Finset.range (K + 1),
          ((twistedBadSet L (ladderW L m₀ r) (ladderR L m₀ r) V_max (3 ^ (ladderJ L m₀ r - 1))).card : ℝ) /
            ((3 ^ (ladderJ L m₀ r - 1) : ℕ) : ℝ) := Finset.sum_congr rfl hcard_r
    _ ≤ ∑ _ ∈ Finset.range (K + 1),
          ((V_max : ℝ) / (2 : ℝ) ^ L + (1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) :=
        Finset.sum_le_sum hterm_bd
    _ = ((K + 1 : ℕ) : ℝ) *
          ((V_max : ℝ) / (2 : ℝ) ^ L + (1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Abstract `K_2^m` negative-moment lower bound from a `Bad` set and `AffineLocked` on `Good`.
Kept polymorphic in `n : ℕ` so Lean never unfolds `3 ^ (ladderJ L m₀ K)`. -/
private theorem taoK2Iter_good_lower_bound {n m J : ℕ} {f : Fin (3 ^ n) → ℝ}
    {Bad : Finset (Fin (3 ^ n))} {q m_f M_f d_min γ α η : ℝ}
    (hq : 0 < q) (hm_f_pos : 0 < m_f) (hM_f_pos : 0 < M_f)
    (hγ_pos : 0 < γ) (h1mγ_pos : 0 < 1 - γ) (hα_pos : 0 < α)
    (h1pα_rpow : (1 + α) ^ (-q) = 1 - γ) (hγ_le_eta : γ ≤ η / 2)
    (hd_min_le : ∀ c : Fin (3 ^ m), d_min ≤ taoDensity (m + 1) c)
    (hJ_bd : (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * M_f ≤ α * d_min * m_f)
    (hf_bounds : ∀ x, m_f ≤ f x ∧ f x ≤ M_f)
    (hE_ge1 : 1 ≤ taoHaarAvg (fun x => (f x) ^ (-q)))
    (hbad_le : (Bad.card : ℝ) / ((3 ^ n : ℕ) : ℝ) ≤ γ * m_f ^ q)
    (hlock : ∀ t : Fin (3 ^ n), t ∉ Bad → AffineLocked f (2 * m * J) t) :
    (1 - η) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
      taoHaarAvg (fun x => (f x) ^ (-q)) ≤
      taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
  have hf_nn : ∀ x, 0 ≤ f x ∧ f x ≤ M_f := fun x =>
    ⟨le_trans (le_of_lt hm_f_pos) (hf_bounds x).1, (hf_bounds x).2⟩
  have hf_pos : ∀ x, 0 < f x := fun x => lt_of_lt_of_le hm_f_pos (hf_bounds x).1
  have hbad_contrib : (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Bad, (f t) ^ (-q) ≤
      γ * taoHaarAvg (fun x => (f x) ^ (-q)) := by
    have hpt : ∀ t ∈ Bad, (f t) ^ (-q) ≤ m_f ^ (-q) := by
      intro t _
      rw [Real.rpow_neg (le_of_lt (hf_pos t)), Real.rpow_neg (le_of_lt hm_f_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_f_pos q)
        (Real.rpow_le_rpow (le_of_lt hm_f_pos) (hf_bounds t).1 (le_of_lt hq))
    have hsum_le : ∑ t ∈ Bad, (f t) ^ (-q) ≤ (Bad.card : ℝ) * m_f ^ (-q) := by
      calc ∑ t ∈ Bad, (f t) ^ (-q) ≤ ∑ _ ∈ Bad, m_f ^ (-q) := Finset.sum_le_sum hpt
        _ = (Bad.card : ℝ) * m_f ^ (-q) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Bad, (f t) ^ (-q) ≤
        ((Bad.card : ℝ) / ((3 ^ n : ℕ) : ℝ)) * m_f ^ (-q) := by
      calc (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Bad, (f t) ^ (-q)
          ≤ (1 / ((3 ^ n : ℕ) : ℝ)) * ((Bad.card : ℝ) * m_f ^ (-q)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((Bad.card : ℝ) / ((3 ^ n : ℕ) : ℝ)) * m_f ^ (-q) := by ring
    have h2 : ((Bad.card : ℝ) / ((3 ^ n : ℕ) : ℝ)) * m_f ^ (-q) ≤ γ := by
      calc ((Bad.card : ℝ) / ((3 ^ n : ℕ) : ℝ)) * m_f ^ (-q)
          ≤ (γ * m_f ^ q) * m_f ^ (-q) :=
            mul_le_mul_of_nonneg_right hbad_le (Real.rpow_nonneg (le_of_lt hm_f_pos) _)
        _ = γ * (m_f ^ q * m_f ^ (-q)) := by ring
        _ = γ * 1 := by rw [← Real.rpow_add hm_f_pos, add_neg_cancel, Real.rpow_zero]
        _ = γ := mul_one _
    calc (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Bad, (f t) ^ (-q) ≤ γ := h1.trans h2
      _ ≤ γ * taoHaarAvg (fun x => (f x) ^ (-q)) := le_mul_of_one_le_right (le_of_lt hγ_pos) hE_ge1
  set Good := Finset.univ.filter (fun t : Fin (3 ^ n) => t ∉ Bad)
  have hgood_contrib : (1 - γ) * taoHaarAvg (fun x => (f x) ^ (-q)) ≤
      (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q) := by
    have hpart : ∑ t : Fin (3 ^ n), (f t) ^ (-q) =
        (∑ t ∈ Bad, (f t) ^ (-q)) + ∑ t ∈ Good, (f t) ^ (-q) := by
      have hBad_eq : Bad = Finset.univ.filter (fun t : Fin (3 ^ n) => t ∈ Bad) := by ext t; simp
      conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (3 ^ n) => t ∈ Bad)]
      rw [← hBad_eq]
    have havg : taoHaarAvg (fun x => (f x) ^ (-q)) =
        (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Bad, (f t) ^ (-q) +
        (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q) := by
      unfold taoHaarAvg; rw [hpart]; ring
    linarith only [havg, hbad_contrib]
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide : 0 < 3)
  let eNM : Fin (3 ^ n) × Fin (3 ^ m) ≃ Fin (3 ^ (n + m)) :=
    { toFun := fun p => ⟨3 ^ m * p.1.val + p.2.val, low_high_idx_lt p.1 p.2⟩
      invFun := fun y =>
        (⟨y.val / 3 ^ m, (Nat.div_lt_iff_lt_mul h3m_pos).mpr (by rw [← pow_add]; exact y.isLt)⟩,
         ⟨y.val % 3 ^ m, Nat.mod_lt _ h3m_pos⟩)
      left_inv := fun ⟨t, c⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.mul_add_div h3m_pos, Nat.div_eq_of_lt c.isLt, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      right_inv := fun y => Fin.ext (Nat.div_add_mod y.val (3 ^ m)) }
  have hpt_good : ∀ t ∈ Good, ∀ c : Fin (3 ^ m),
      (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) ≤
        (taoK2Iter m f (eNM (t, c))) ^ (-q) := by
    intro t ht c
    have ht_notBad : t ∉ Bad := (Finset.mem_filter.mp ht).2
    have hup := taoK2Iter_locked_le (le_of_lt hM_f_pos) hf_nn J m t (hlock t ht_notBad) c
    have hdens_pos : 0 < taoDensity (m + 1) c := taoDensity_pos (by omega : 1 ≤ m + 1) c
    have htarget_le : α * d_min * m_f ≤ α * taoDensity (m + 1) c * f t := by
      have h1 : d_min * m_f ≤ taoDensity (m + 1) c * f t :=
        mul_le_mul (hd_min_le c) (hf_bounds t).1 (le_of_lt hm_f_pos) (le_of_lt hdens_pos)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hα_pos)
      linarith only [h2]
    have hK2_mul : taoK2Iter m f (eNM (t, c)) ≤ (1 + α) * (taoDensity (m + 1) c * f t) := by
      change taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩ ≤ _
      linarith only [hup, hJ_bd, htarget_le]
    have hK2_pos : 0 < taoK2Iter m f (eNM (t, c)) := taoK2Iter_pos hf_pos m _
    have hft_pos : 0 < f t := hf_pos t
    have hrpow_le : ((1 + α) * (taoDensity (m + 1) c * f t)) ^ (-q) ≤
        (taoK2Iter m f (eNM (t, c))) ^ (-q) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hK2_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hK2_pos q)
        (Real.rpow_le_rpow (le_of_lt hK2_pos) hK2_mul (le_of_lt hq))
    have hsplit : ((1 + α) * (taoDensity (m + 1) c * f t)) ^ (-q) =
        (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) := by
      rw [Real.mul_rpow (by linarith only [hα_pos]) (by positivity),
        Real.mul_rpow (le_of_lt hdens_pos) (le_of_lt hft_pos), h1pα_rpow, mul_assoc]
    linarith only [hrpow_le, hsplit]
  have hsum_all :
      (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) ≤
        ∑ y : Fin (3 ^ (n + m)), (taoK2Iter m f y) ^ (-q) := by
    rw [← Equiv.sum_comp eNM, Fintype.sum_prod_type]
    have hdrop : ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (taoK2Iter m f (eNM (t, c))) ^ (-q) ≤
        ∑ t : Fin (3 ^ n), ∑ c : Fin (3 ^ m), (taoK2Iter m f (eNM (t, c))) ^ (-q) :=
      Finset.sum_le_univ_sum_of_nonneg fun t =>
        Finset.sum_nonneg fun c _ => Real.rpow_nonneg (le_of_lt (taoK2Iter_pos hf_pos m _)) _
    have hgood_sum :
        (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) ≤
          ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (taoK2Iter m f (eNM (t, c))) ^ (-q) := by
      have hfac :
          (1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q)) =
            ∑ t ∈ Good, ∑ c : Fin (3 ^ m), (1 - γ) * (taoDensity (m + 1) c) ^ (-q) * (f t) ^ (-q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun c _ => hpt_good t ht c
    exact hgood_sum.trans hdrop
  have havg_prod :
      (1 - γ) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
        ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q)) ≤
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
    unfold taoHaarAvg
    have hpow_nm : ((3 ^ (n + m) : ℕ) : ℝ) = ((3 ^ n : ℕ) : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
      rw [pow_add]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_left hsum_all
      (by positivity : 0 ≤ 1 / ((3 ^ (n + m) : ℕ) : ℝ))
    have hrew : (1 / ((3 ^ (n + m) : ℕ) : ℝ)) *
        ((1 - γ) * (∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) * (∑ t ∈ Good, (f t) ^ (-q))) =
        (1 - γ) * ((1 / ((3 ^ m : ℕ) : ℝ)) * ∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) *
          ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q)) := by
      rw [hpow_nm]; ring
    linarith only [hmul, hrew]
  have hZ_nn : 0 ≤ taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) := by
    unfold taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ =>
      Real.rpow_nonneg (le_of_lt (taoDensity_pos (by omega : 1 ≤ m + 1) c)) _)
  have hsq : 1 - η ≤ (1 - γ) * (1 - γ) := by
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith only [hγ_le_eta, hγ2]
  calc (1 - η) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
          taoHaarAvg (fun x => (f x) ^ (-q))
      ≤ ((1 - γ) * (1 - γ)) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
          taoHaarAvg (fun x => (f x) ^ (-q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hZ_nn) (by linarith only [hE_ge1])
    _ = (1 - γ) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
          ((1 - γ) * taoHaarAvg (fun x => (f x) ^ (-q))) := by ring
    _ ≤ (1 - γ) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
          ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ t ∈ Good, (f t) ^ (-q)) :=
        mul_le_mul_of_nonneg_left hgood_contrib (mul_nonneg (le_of_lt h1mγ_pos) hZ_nn)
    _ ≤ taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := havg_prod

/-- **WALL-1 BARRIER 11 — Full Refutation of `ℋ(c_min, c_max) ∩ {‖f‖_∞ ≤ 1 + δ} ∩ TaoProp117`
Across ALL `m ≥ 1`, ALL `q > 0`, and ALL Superpolynomial Fourier Exponents `A > 0` (`[BA1]` `#599`)**:
For EVERY Harnack cone `0 < c_min < 1 < c_max`, EVERY `L^∞` excess `δ > 0`, EVERY Fourier decay
exponent `A : ℝ`, EVERY iterate depth `m ≥ 1`, EVERY negative moment `q > 0`, EVERY height
threshold `M > 0`, and EVERY tolerance `η > 0`, there exist `n ≥ 1` and `f : Fin (3^n) → ℝ`
simultaneously satisfying ALL FIVE properties:
1. `InHarnackCone c_min c_max f` (exact `3`-adic Harnack cone and mean `1`),
2. `∀ x, f x ≤ 1 + δ` (uniform `L^∞` bound arbitrarily close to `1`),
3. `∀ ξ : ZMod (3^n), ξ ≠ 0 → ‖normDft3 n (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)) ξ‖ ≤ (n : ℝ)^(-A)`
   (full `TaoProp117` superpolynomial `3`-adic Fourier decay),
4. `M ≤ taoHaarAvg (fun x => (f x)^(-q))` (arbitrarily large negative moment), AND
5. `(1 - η) * Z_{m+1}(-q) * taoHaarAvg (fun x => (f x)^(-q)) ≤ taoHaarAvg (fun y => (taoK2Iter m f y)^(-q))`
   where `Z_{m+1}(-q) = taoHaarAvg (fun c => (taoDensity (m + 1) c)^(-q)) > 1` strictly! -/
theorem barrier11_harnack_linf_fourier_refutation
    {c_min c_max δ A q M η : ℝ} {m : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min < 1) (hc_hi : 1 < c_max)
    (hδ : 0 < δ) (hm : 1 ≤ m) (hq : 0 < q) (hη : 0 < η) :
    ∃ (n : ℕ) (f : Fin (3 ^ n) → ℝ),
      1 ≤ n ∧
      InHarnackCone c_min c_max f ∧
      (∀ x, f x ≤ 1 + δ) ∧
      (∀ ξ : ZMod (3 ^ n), ξ ≠ 0 →
        ‖normDft3 n (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)) ξ‖ ≤ (n : ℝ) ^ (-A)) ∧
      M ≤ taoHaarAvg (fun x => (f x) ^ (-q)) ∧
      (1 - η) * taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) *
        taoHaarAvg (fun x => (f x) ^ (-q)) ≤
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
  -- Step 1: Choose `ε := min (min ((1 - c_min) / 2) (c_max - 1)) δ > 0`:
  set ε : ℝ := min (min ((1 - c_min) / 2) (c_max - 1)) δ
  have hε0 : 0 < ε := lt_min (lt_min (by linarith only [hc_lo]) (by linarith only [hc_hi])) hδ
  have hlo : c_min ≤ 1 - 2 * ε := by
    have h1 := le_trans (min_le_left (min ((1 - c_min) / 2) (c_max - 1)) δ)
      (min_le_left ((1 - c_min) / 2) (c_max - 1))
    linarith only [h1]
  have hhi : 1 + ε ≤ c_max := by
    have h1 := le_trans (min_le_left (min ((1 - c_min) / 2) (c_max - 1)) δ)
      (min_le_right ((1 - c_min) / 2) (c_max - 1))
    linarith only [h1]
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  have hε2 : 2 * ε < 1 := by linarith only [hc_pos, hlo]
  have hψ_gt1 : 1 < cobHarnackPsi ε q := one_lt_cobHarnackPsi hε0 hε2 hq
  -- Step 2: Choose depth `K : ℕ` so `1 + (K + 1) * (ψ - 1) * (2 ε / 3) ≥ M`:
  set stepGain : ℝ := (cobHarnackPsi ε q - 1) * (2 * ε / 3)
  have hgain_pos : 0 < stepGain := mul_pos (by linarith only [hψ_gt1]) (by linarith only [hε0])
  obtain ⟨K, hK⟩ := exists_nat_gt ((M - 1) / stepGain)
  have hMK : M ≤ 1 + ((K + 1 : ℕ) : ℝ) * stepGain := by
    have h1 : M - 1 < (K : ℝ) * stepGain := (div_lt_iff₀ hgain_pos).mp hK
    push_cast
    linarith only [h1, hgain_pos]
  -- Step 3: Choose `γ, α, d_min, J, V_max` for the `m`-step `K_2^m` affine lock:
  set γ : ℝ := min (η / 2) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith only [hη]) (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_eta : γ ≤ η / 2 := min_le_left _ _
  have h1mγ_pos : 0 < 1 - γ := by linarith only [hγ_le_half]
  have h1mγ_lt1 : 1 - γ < 1 := by linarith only [hγ_pos]
  set α : ℝ := (1 - γ) ^ (-(1 / q)) - 1
  have hα_pos : 0 < α := by
    have hgt : (1 : ℝ) < (1 - γ) ^ (-(1 / q)) := by
      have h := Real.rpow_lt_rpow_of_exponent_gt h1mγ_pos h1mγ_lt1 (neg_lt_zero.mpr (one_div_pos.mpr hq))
      simpa [Real.rpow_zero] using h
    linarith only [hgt]
  have h1pα_rpow : (1 + α) ^ (-q) = 1 - γ := by
    have h1 : 1 + α = (1 - γ) ^ (-(1 / q)) := by dsimp only [α]; ring
    rw [h1, ← Real.rpow_mul (le_of_lt h1mγ_pos)]
    have hexp : -(1 / q) * (-q) = 1 := by field_simp [ne_of_gt hq]
    rw [hexp, Real.rpow_one]
  have hne_fin : (Finset.univ : Finset (Fin (3 ^ m))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  set d_min : ℝ := Finset.univ.inf' hne_fin (fun c : Fin (3 ^ m) => taoDensity (m + 1) c)
  have hd_min_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    exact fun c _ => taoDensity_pos (by omega : 1 ≤ m + 1) c
  have hd_min_le : ∀ c : Fin (3 ^ m), d_min ≤ taoDensity (m + 1) c :=
    fun c => Finset.inf'_le _ (Finset.mem_univ c)
  set M_f : ℝ := 1 + ε
  set m_f : ℝ := (1 - 2 * ε) ^ (K + 1)
  have hm_f_pos : 0 < m_f := pow_pos (by linarith only [hε2]) (K + 1)
  have hM_f_pos : 0 < M_f := by linarith only [hε0]
  have hJ_tend : Filter.Tendsto (fun J : ℕ => ((1 / 4 : ℝ) ^ J)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hJ_tend
  set J_tgt : ℝ := α * d_min * m_f / ((m : ℝ) * 2 ^ m * M_f)
  have hJ_tgt_pos : 0 < J_tgt := by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  rcases hJ_tend J_tgt hJ_tgt_pos with ⟨J, hJ⟩
  have hJ_bd : (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * M_f ≤ α * d_min * m_f := by
    have hd := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hmR : (0 : ℝ) < (m : ℝ) * 2 ^ m * M_f := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; positivity
    have hle := le_of_lt ((lt_div_iff₀ hmR).mp hd)
    linarith only [hle]
  set V_max : ℕ := 2 * m * J
  -- Step 4: Choose `L ≥ 1` so `(K + 1) * V_max / 2^L ≤ (γ / 2) * m_f^q`:
  set badTarget : ℝ := γ * m_f ^ q
  have hbadTarget_pos : 0 < badTarget := mul_pos hγ_pos (Real.rpow_pos_of_pos hm_f_pos q)
  have hL_tend : Filter.Tendsto (fun L : ℕ => ((1 / 2 : ℝ) ^ L)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hL_tend
  set L_tgt : ℝ := badTarget / (2 * ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) + 1))
  have hL_tgt_pos : 0 < L_tgt := by positivity
  rcases hL_tend L_tgt hL_tgt_pos with ⟨L₀, hL₀⟩
  set L : ℕ := max 1 L₀
  have hL1 : 1 ≤ L := le_max_left 1 L₀
  have hL_bd : ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) / (2 : ℝ) ^ L) ≤ badTarget / 2 := by
    have hd := hL₀ L (le_max_right 1 L₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hden : (0 : ℝ) < 2 * ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) + 1) := by positivity
    have h1 := le_of_lt ((lt_div_iff₀ hden).mp hd)
    have h2 : (1 / 2 : ℝ) ^ L = ((2 : ℝ) ^ L)⁻¹ := by rw [one_div, inv_pow]
    rw [h2] at h1
    have hV_le : (V_max : ℝ) ≤ (V_max : ℝ) + 1 := by linarith
    have hstep : ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) / (2 : ℝ) ^ L) ≤
        ((K + 1 : ℕ) : ℝ) * (((V_max : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV_le (by positivity)) (by positivity)
    linarith only [hstep, h1]
  -- Step 5: Choose `m₀ ≥ 1` simultaneously achieving BOTH bad-set bound AND `TaoProp117` Fourier decay!
  set C_lad : ℝ := ((6 * (6 * ladderFactor L) ^ K * (L * 2 ^ L) : ℕ) : ℝ)
  have hC_lad_pos : 0 < C_lad := by
    dsimp only [C_lad]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.pow_pos (Nat.mul_pos (by decide) (by have := ladderFactor_ge L hL1; omega))))
      (Nat.mul_pos hL1 (Nat.two_pow_pos L)))
  set m_tgt : ℝ := badTarget / (2 * ((K + 1 : ℕ) : ℝ) * (1 + (V_max : ℝ) + 15))
  have hm_tgt_pos : 0 < m_tgt := by positivity
  rcases hL_tend m_tgt hm_tgt_pos with ⟨m₀_bad, hm₀_bad⟩
  set kA : ℕ := Nat.ceil (max A 0)
  have hkA_ge_A : A ≤ (kA : ℝ) := le_trans (le_max_left A 0) (Nat.le_ceil _)
  have htendA : Filter.Tendsto (fun mm : ℕ => ((mm : ℝ) ^ kA) / ((10 / 9 : ℝ) ^ mm))
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt kA (by norm_num : (1 : ℝ) < 10 / 9)
  rw [Metric.tendsto_atTop] at htendA
  rcases htendA (1 / (40 * (max C_lad 1) ^ kA)) (by positivity) with ⟨N₁A, hN₁A⟩
  obtain ⟨N₂A, hN₂A⟩ := exists_nat_gt (1 / C_lad)
  set m₀ : ℕ := max 1 (max N₁A (max N₂A m₀_bad))
  have hm₀1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_bad_bd : ((K + 1 : ℕ) : ℝ) * ((1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) ≤ badTarget / 2 := by
    have hd := hm₀_bad m₀ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hden : (0 : ℝ) < 2 * ((K + 1 : ℕ) : ℝ) * (1 + (V_max : ℝ) + 15) := by positivity
    have h1 := le_of_lt ((lt_div_iff₀ hden).mp hd)
    linarith only [h1]
  have hm₀_four_bd : 40 * (9 / 10 : ℝ) ^ m₀ ≤ (C_lad * (m₀ : ℝ)) ^ (-A) := by
    have hmN1 : N₁A ≤ m₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmN2 : N₂A ≤ m₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hCm_ge1 : 1 ≤ C_lad * (m₀ : ℝ) := by
      have h1 : 1 / C_lad < (m₀ : ℝ) := lt_of_lt_of_le hN₂A (by exact_mod_cast hmN2)
      have := (div_lt_iff₀ hC_lad_pos).mp h1
      linarith only [this]
    have hCm_pos : 0 < C_lad * (m₀ : ℝ) := lt_of_lt_of_le zero_lt_one hCm_ge1
    have hdist := hN₁A m₀ hmN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have h109 : ((10 / 9 : ℝ) ^ m₀)⁻¹ = (9 / 10 : ℝ) ^ m₀ := by rw [← inv_pow]; norm_num
    have hmul : (m₀ : ℝ) ^ kA * (9 / 10 : ℝ) ^ m₀ ≤ 1 / (40 * (max C_lad 1) ^ kA) := by
      have hle := le_of_lt hdist
      rwa [div_eq_mul_inv, h109] at hle
    have hC_le : C_lad ^ kA ≤ (max C_lad 1) ^ kA :=
      pow_le_pow_left₀ (le_of_lt hC_lad_pos) (le_max_left C_lad 1) kA
    have hbound_k : 40 * (9 / 10 : ℝ) ^ m₀ * (C_lad * (m₀ : ℝ)) ^ kA ≤ 1 := by
      calc 40 * (9 / 10 : ℝ) ^ m₀ * (C_lad * (m₀ : ℝ)) ^ kA
          = (40 * C_lad ^ kA) * ((m₀ : ℝ) ^ kA * (9 / 10 : ℝ) ^ m₀) := by rw [mul_pow]; ring
        _ ≤ (40 * (max C_lad 1) ^ kA) * (1 / (40 * (max C_lad 1) ^ kA)) :=
            mul_le_mul (by linarith only [hC_le]) hmul (by positivity) (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hrpow_le : (C_lad * (m₀ : ℝ)) ^ A ≤ (C_lad * (m₀ : ℝ)) ^ kA := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hCm_ge1 hkA_ge_A
    rw [Real.rpow_neg (le_of_lt hCm_pos), ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hCm_pos A)]
    exact (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans hbound_k
  -- Step 6: Witness `n := ladderJ L m₀ K` and `f := coldFrozenStack ε L m₀ hL1 hm₀1 K`!
  set n := ladderJ L m₀ K
  set f := coldFrozenStack ε L m₀ hL1 hm₀1 K
  refine ⟨n, f, ladderJ_pos L m₀ K hL1 hm₀1,
    inHarnackCone_coldFrozenStack hL1 hm₀1 hc_pos (le_of_lt hε0) hlo hhi K, ?_, ?_, ?_, ?_⟩
  · intro x
    have hb := (coldFrozenStack_bounds hL1 hm₀1 (le_of_lt hε0) (le_of_lt hε2) K x).2
    linarith only [hb, hε_le_δ]
  · intro ξ hξ
    have hf_bd := normDft3_coldFrozenStack_le hL1 hm₀1 (le_of_lt hε0) (le_of_lt hε2) K hξ
    have hn_eq : (n : ℝ) = C_lad * (m₀ : ℝ) := by
      dsimp only [n, C_lad]
      rw [ladderJ_closed]
      push_cast; rfl
    rw [hn_eq]
    exact hf_bd.trans hm₀_four_bd
  · dsimp only [stepGain] at hMK
    linarith only [hMK, (taoHaarAvg_coldFrozenStack_rpow_neg_ge hL1 hm₀1 hε0 hε2 hq K).2]
  · have hbad_le : ((coldBadSet L m₀ V_max K).card : ℝ) / ((3 ^ n : ℕ) : ℝ) ≤ γ * m_f ^ q := by
      have h1 := coldBadSet_card_div_le (L := L) (m₀ := m₀) (V_max := V_max) (K := K) hL1 hm₀1
      have h2 : ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) / (2 : ℝ) ^ L + (1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) =
          ((K + 1 : ℕ) : ℝ) * ((V_max : ℝ) / (2 : ℝ) ^ L) +
          ((K + 1 : ℕ) : ℝ) * ((1 + (V_max : ℝ) + 15) * (1 / 2 : ℝ) ^ m₀) := by ring
      linarith only [h1, h2, hL_bd, hm₀_bad_bd]
    have hE_ge1 : 1 ≤ taoHaarAvg (fun x => (f x) ^ (-q)) := by
      have h := (taoHaarAvg_coldFrozenStack_rpow_neg_ge hL1 hm₀1 hε0 hε2 hq K).2
      have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) * (cobHarnackPsi ε q - 1) * (2 * ε / 3) := by
        have : 0 ≤ cobHarnackPsi ε q - 1 := by linarith only [hψ_gt1]
        positivity
      linarith only [h, hnn]
    exact taoK2Iter_good_lower_bound (n := n) (m := m) (J := J) (f := f)
      (Bad := coldBadSet L m₀ V_max K)
      hq hm_f_pos hM_f_pos hγ_pos h1mγ_pos hα_pos h1pα_rpow hγ_le_eta
      hd_min_le hJ_bd
      (coldFrozenStack_bounds hL1 hm₀1 (le_of_lt hε0) (le_of_lt hε2) K)
      hE_ge1 hbad_le
      (fun t ht => affineLocked_coldFrozenStack hL1 hm₀1 t ht)

/-- **Corollary — Refutation of ALL Foster–Lyapunov Contraction Inequalities on
`ℋ(c_min, c_max) ∩ {‖f‖_∞ ≤ 1 + δ} ∩ TaoProp117`**:
there exist NO `θ < 1` and `B : ℝ` such that `E[(K_2^m f)^(-q)] ≤ θ E[f^(-q)] + B` holds across
all `f ∈ ℋ(c_min, c_max)` with `‖f‖_∞ ≤ 1 + δ` and superpolynomial Fourier decay `≤ n^(-A)`! -/
theorem barrier11_refutes_harnack_linf_fourier_foster_lyapunov
    {c_min c_max δ A q θ B : ℝ} {m : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min < 1) (hc_hi : 1 < c_max)
    (hδ : 0 < δ) (hm : 1 ≤ m) (hq : 0 < q) (hθ : θ < 1) :
    ∃ (n : ℕ) (f : Fin (3 ^ n) → ℝ),
      1 ≤ n ∧
      InHarnackCone c_min c_max f ∧
      (∀ x, f x ≤ 1 + δ) ∧
      (∀ ξ : ZMod (3 ^ n), ξ ≠ 0 →
        ‖normDft3 n (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)) ξ‖ ≤ (n : ℝ) ^ (-A)) ∧
      θ * taoHaarAvg (fun x => (f x) ^ (-q)) + B <
        taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q)) := by
  have hZ_gt1 : 1 < taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q)) :=
    taoDensity_neg_moment_gt_one hm hq
  set Z := taoHaarAvg (fun c : Fin (3 ^ m) => (taoDensity (m + 1) c) ^ (-q))
  set η : ℝ := (Z - 1) / (2 * Z)
  have hZ_pos : 0 < Z := lt_trans zero_lt_one hZ_gt1
  have hη_pos : 0 < η := div_pos (by linarith only [hZ_gt1]) (by linarith only [hZ_pos])
  have h1mηZ : 1 < (1 - η) * Z := by
    have hrew : (1 - η) * Z = (Z + 1) / 2 := by dsimp only [η]; field_simp [ne_of_gt hZ_pos]; ring
    rw [hrew]; linarith only [hZ_gt1]
  set gap : ℝ := (1 - η) * Z - θ
  have hgap_pos : 0 < gap := by linarith only [h1mηZ, hθ]
  set M : ℝ := max 1 ((B + 1) / gap)
  obtain ⟨n, f, hn1, hcone, hlinf, hfour, hM, hK2⟩ :=
    barrier11_harnack_linf_fourier_refutation (A := A) (M := M) hc_pos hc_lo hc_hi hδ hm hq hη_pos
  refine ⟨n, f, hn1, hcone, hlinf, hfour, ?_⟩
  have hE_ge : (B + 1) / gap ≤ taoHaarAvg (fun x => (f x) ^ (-q)) :=
    le_trans (le_max_right _ _) hM
  have hgap_mul : B + 1 ≤ taoHaarAvg (fun x => (f x) ^ (-q)) * gap :=
    (div_le_iff₀ hgap_pos).mp hE_ge
  dsimp only [gap] at hgap_mul
  linarith only [hK2, hgap_mul]

end Wall1Barrier11

/-!
## Part 3. Exact Renewal Factorization of `K_2` and Zero-Loss Fixed-Point Convexity (`[BC1]`)

Writing `K_2 f (i) = h_2(i mod 3) · (R f)(i)` with exact `h_2 = (8/7, 2/7, 11/7)` strips out the
static one-step roughness `Z_2(-q) = E[h_2^(-q)] > 1` cleanly and yields exact convex-combination
renewal recurrences on the three residue classes mod `3`:
- `(R f)(3 q + 1) = (R f)(φ(3 q + 1))` (exact `mod 3 = 1` to `mod 3 = 0` bijection),
- `(R f)(3 q)     = (63 / 64) · M_0(f)(4 q mod 3^n) + (1 / 64) · (R f)(φ^3(3 q))`,
- `(R f)(3 q + 2) = (21 / 22) · f((2 q + 1) mod 3^n) + (1 / 22) · (R f)(φ^2(3 q + 2))`,
where `M_0(f)(y) := (2 / 3) · f(y) + (1 / 3) · f((2 y + 1) mod 3^n)`.

Averaging convexity of `t ↦ t^(-q)` (`q > 0`) cancels the self-feedback terms `(1 / 64) E_0` with
**zero loss**, reducing every negative moment `E[(K_2 f)^(-q)]` directly to `E[M_0(f)^(-q)]` and
`E[f^(-q)]`!
-/

section Wall1RenewalFactorization

/-- Elementary convexity of `t ↦ t^(-q)` on `(0, ∞)` for every `q > 0`, proved directly from
`Real.log_le_sub_one_of_pos` and `Real.add_one_le_exp`. -/
theorem rpow_neg_convex_le {q a b u v : ℝ} (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : 0 < u) (hv : 0 < v) :
    (a * u + b * v) ^ (-q) ≤ a * u ^ (-q) + b * v ^ (-q) := by
  have hc_pos : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith only [ha0, hab]
      rw [ha0, hb1, zero_mul, zero_add, one_mul]; exact hv
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * u := mul_pos ha_pos hu
      have h2 : 0 ≤ b * v := mul_nonneg hb (le_of_lt hv)
      linarith only [h1, h2]
  have htangent : ∀ t : ℝ, 0 < t → 1 - q * (t - 1) ≤ t ^ (-q) := by
    intro t ht
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
    have hmul : -q * (t - 1) ≤ -q * Real.log t := by nlinarith only [hq, hlog]
    have h1 : 1 - q * (t - 1) ≤ Real.exp (-q * (t - 1)) := by
      have := Real.add_one_le_exp (-q * (t - 1))
      linarith only [this]
    have h2 : Real.exp (-q * (t - 1)) ≤ Real.exp (-q * Real.log t) := Real.exp_le_exp.mpr hmul
    have h3 : Real.exp (-q * Real.log t) = t ^ (-q) := by
      rw [Real.rpow_def_of_pos ht, mul_comm]
    linarith only [h1, h2, h3]
  set c := a * u + b * v
  have htu := htangent (u / c) (div_pos hu hc_pos)
  have htv := htangent (v / c) (div_pos hv hc_pos)
  have hcomb : 1 ≤ a * (u / c) ^ (-q) + b * (v / c) ^ (-q) := by
    have h1 : a * (1 - q * (u / c - 1)) ≤ a * (u / c) ^ (-q) := mul_le_mul_of_nonneg_left htu ha
    have h2 : b * (1 - q * (v / c - 1)) ≤ b * (v / c) ^ (-q) := mul_le_mul_of_nonneg_left htv hb
    have hid : a * (1 - q * (u / c - 1)) + b * (1 - q * (v / c - 1)) = 1 := by
      have hcne : c ≠ 0 := ne_of_gt hc_pos
      have hsum : a * (u / c) + b * (v / c) = 1 := by
        calc a * (u / c) + b * (v / c) = (a * u + b * v) / c := by ring
          _ = c / c := rfl
          _ = 1 := div_self hcne
      calc a * (1 - q * (u / c - 1)) + b * (1 - q * (v / c - 1))
          = (a + b) - q * ((a * (u / c) + b * (v / c)) - (a + b)) := by ring
        _ = 1 - q * (1 - 1) := by rw [hab, hsum]
        _ = 1 := by ring
    linarith only [h1, h2, hid]
  have hcq_pos : 0 < c ^ (-q) := Real.rpow_pos_of_pos hc_pos (-q)
  have hmul_c := mul_le_mul_of_nonneg_left hcomb (le_of_lt hcq_pos)
  have hrew : ∀ x : ℝ, 0 < x → c ^ (-q) * (x / c) ^ (-q) = x ^ (-q) := by
    intro x hx
    rw [Real.div_rpow (le_of_lt hx) (le_of_lt hc_pos)]
    have hne : c ^ (-q) ≠ 0 := ne_of_gt hcq_pos
    field_simp [hne]
  rw [mul_one, mul_add] at hmul_c
  have ha_eq : c ^ (-q) * (a * (u / c) ^ (-q)) = a * u ^ (-q) := by
    rw [← mul_assoc, mul_comm (c ^ (-q)) a, mul_assoc, hrew u hu]
  have hb_eq : c ^ (-q) * (b * (v / c) ^ (-q)) = b * v ^ (-q) := by
    rw [← mul_assoc, mul_comm (c ^ (-q)) b, mul_assoc, hrew v hv]
  rw [ha_eq, hb_eq] at hmul_c
  exact hmul_c

/-- Exact level-2 Syracuse density weight `h_2(r mod 3) ∈ {8/7, 2/7, 11/7}`. -/
noncomputable def h2Weight (r : ℕ) : ℝ :=
  if r % 3 = 0 then 8 / 7
  else if r % 3 = 1 then 2 / 7
  else 11 / 7

theorem h2Weight_pos (r : ℕ) : 0 < h2Weight r := by
  unfold h2Weight
  split_ifs <;> norm_num

/-- Exact one-step `K_2` functional equation:
`K_2 f i = (1 / 4) * K_2 f (taoNext4 (n + 2) i) + B̃_2 f i`. -/
private theorem taoK2Step_spec {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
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

/-- Exact evaluation `taoDensity 2 c = h2Weight c.val` (`8/7, 2/7, 11/7`). -/
theorem taoDensity_two_eq_h2Weight (c : Fin (3 ^ 1)) :
    taoDensity 2 c = h2Weight c.val := by
  have hK2 : taoDensity 2 = taoK2Step (taoDensity 1) := (taoK2Step_taoDensity 0).symm
  have hs0 := taoK2Step_spec (taoDensity 1) ⟨0, by decide⟩
  have hs1 := taoK2Step_spec (taoDensity 1) ⟨1, by decide⟩
  have hs2 := taoK2Step_spec (taoDensity 1) ⟨2, by decide⟩
  have h1_const : ∀ x : Fin (3 ^ 0), taoDensity 1 x = 1 := taoDensity_one_eq_one
  have hn0 : taoNext4 2 ⟨0, by decide⟩ = ⟨2, by decide⟩ := by
    apply Fin.ext; unfold taoNext4 next4; decide
  have hn1 : taoNext4 2 ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
    apply Fin.ext; unfold taoNext4 next4; decide
  have hn2 : taoNext4 2 ⟨2, by decide⟩ = ⟨1, by decide⟩ := by
    apply Fin.ext; unfold taoNext4 next4; decide
  rw [hn0] at hs0
  rw [hn1] at hs1
  rw [hn2] at hs2
  simp only [h1_const, show (0 : ℕ) % 3 = 0 by decide, show (0 : ℕ) % 3 ≠ 2 by decide,
    show (1 : ℕ) % 3 ≠ 0 by decide, show (1 : ℕ) % 3 ≠ 2 by decide,
    show (2 : ℕ) % 3 ≠ 0 by decide, show (2 : ℕ) % 3 = 2 by decide, ↓reduceIte, mul_one,
    add_zero] at hs0 hs1 hs2
  have hg0 : taoK2Step (taoDensity 1) ⟨0, by decide⟩ = 8 / 7 := by linarith only [hs0, hs1, hs2]
  have hg1 : taoK2Step (taoDensity 1) ⟨1, by decide⟩ = 2 / 7 := by linarith only [hs0, hs1, hs2]
  have hg2 : taoK2Step (taoDensity 1) ⟨2, by decide⟩ = 11 / 7 := by linarith only [hs0, hs1, hs2]
  rw [hK2]
  fin_cases c
  · simpa [h2Weight] using hg0
  · simpa [h2Weight] using hg1
  · simpa [h2Weight] using hg2

/-- Stripped `K_2` renewal operator `R f i := (K_2 f i) / h_2(i mod 3)`. -/
noncomputable def taoRenewalOp {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  taoK2Step f i / h2Weight i.val

/-- Exact factorization `K_2 f i = h_2(i mod 3) · (R f)(i)`. -/
theorem taoK2Step_eq_h2Weight_mul_renewal {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    taoK2Step f i = h2Weight i.val * taoRenewalOp f i := by
  unfold taoRenewalOp
  exact (mul_div_cancel₀ _ (ne_of_gt (h2Weight_pos i.val))).symm

theorem taoRenewalOp_pos {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x)
    (i : Fin (3 ^ (n + 1))) : 0 < taoRenewalOp f i := by
  unfold taoRenewalOp
  exact div_pos (taoK2Iter_pos hf 1 i) (h2Weight_pos i.val)

/-- Reusable affine bijection `x ↦ (a * x + b) % 3^n` on `Fin (3^n)` for any `Nat.Coprime a 3`. -/
noncomputable def affineFin3Equiv (n a b : ℕ) (ha : Nat.Coprime a 3) :
    Fin (3 ^ n) ≃ Fin (3 ^ n) :=
  Equiv.ofBijective
    (fun x : Fin (3 ^ n) => ⟨(a * x.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
    (Finite.injective_iff_bijective.mp fun x y hxy => by
      have hmod : (a * x.val + b) % 3 ^ n = (a * y.val + b) % 3 ^ n := congrArg Fin.val hxy
      have hcop : Nat.Coprime a (3 ^ n) := ha.pow_right n
      have hcast : ((a * x.val + b : ℕ) : ZMod (3 ^ n)) = ((a * y.val + b : ℕ) : ZMod (3 ^ n)) := by
        rw [← ZMod.natCast_mod, hmod, ZMod.natCast_mod]
      push_cast at hcast
      have hmul : (a : ZMod (3 ^ n)) * (x.val : ZMod (3 ^ n)) =
          (a : ZMod (3 ^ n)) * (y.val : ZMod (3 ^ n)) := add_right_cancel hcast
      have hu : IsUnit (a : ZMod (3 ^ n)) := (ZMod.isUnit_iff_coprime a (3 ^ n)).mpr hcop
      have hxyZ : (x.val : ZMod (3 ^ n)) = (y.val : ZMod (3 ^ n)) := hu.mul_left_cancel hmul
      have hval := congrArg ZMod.val hxyZ
      rw [ZMod.val_cast_of_lt x.isLt, ZMod.val_cast_of_lt y.isLt] at hval
      exact Fin.ext hval)

/-- Canonical `y ↦ (2 * y + 1) % 3^n` bijection on `Fin (3^n)`. -/
noncomputable def shift2Add1Equiv (n : ℕ) : Fin (3 ^ n) ≃ Fin (3 ^ n) :=
  affineFin3Equiv n 2 1 (by decide)

theorem shift2Add1Equiv_val (n : ℕ) (y : Fin (3 ^ n)) :
    (shift2Add1Equiv n y).val = (2 * y.val + 1) % 3 ^ n := rfl

/-- Elementary two-point `(2/3, 1/3)` mixing operator along `y ↦ (2y + 1) % 3^n`:
`M_0(f)(y) := (2 / 3) * f y + (1 / 3) * f ((2 y + 1) % 3^n)`. -/
noncomputable def taoMix0 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ n)) : ℝ :=
  (2 / 3 : ℝ) * f y + (1 / 3 : ℝ) * f (shift2Add1Equiv n y)

theorem taoMix0_pos {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) (y : Fin (3 ^ n)) :
    0 < taoMix0 f y := by
  unfold taoMix0
  have h1 := hf y
  have h2 := hf (shift2Add1Equiv n y)
  linarith only [h1, h2]

theorem three_mul_add_lt {n : ℕ} (q : Fin (3 ^ n)) (r : Fin 3) :
    3 * q.val + r.val < 3 ^ (n + 1) := by
  rw [pow_succ']
  have hq := q.isLt
  have hr := r.isLt
  omega

/-- Conditional Haar average on the residue class `{i ≡ r (mod 3)} ⊆ Fin (3^(n + 1))`. -/
noncomputable def avgMod3 {n : ℕ} (r : Fin 3) (F : Fin (3 ^ (n + 1)) → ℝ) : ℝ :=
  taoHaarAvg (fun q : Fin (3 ^ n) => F ⟨3 * q.val + r.val, three_mul_add_lt q r⟩)

/-- Exact mod-3 partition of Haar expectation:
`E[F] = (1 / 3) * (E_0[F] + E_1[F] + E_2[F])`. -/
theorem taoHaarAvg_eq_avgMod3_sum {n : ℕ} (F : Fin (3 ^ (n + 1)) → ℝ) :
    taoHaarAvg F = (1 / 3 : ℝ) * (avgMod3 0 F + avgMod3 1 F + avgMod3 2 F) := by
  have hpow : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
  let eMod : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, three_mul_add_lt p.1 p.2⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> have := r.isLt <;> omega
      right_inv := fun i => by apply Fin.ext; dsimp only; omega }
  unfold avgMod3
  unfold taoHaarAvg
  rw [← Equiv.sum_comp eMod, Fintype.sum_prod_type]
  have hfin3 : ∀ q : Fin (3 ^ n),
      ∑ r : Fin 3, F (eMod (q, r)) =
        F ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ +
        F ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ +
        F ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ := fun q => by
    rw [Fin.sum_univ_three]; rfl
  simp_rw [hfin3, Finset.sum_add_distrib]
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow.symm
  rw [hpowR]; ring

/-- Modular arithmetic helper for `(3 * a + r) % (3 * M) = 3 * (a % M) + r` when `r < 3`. -/
private theorem three_mul_add_mod {a M r : ℕ} (hM : 0 < M) (hr : r < 3) :
    (3 * a + r) % (3 * M) = 3 * (a % M) + r := by
  have hdm : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
  have hlt : 3 * (a % M) + r < 3 * M := by
    have := Nat.mod_lt a hM; omega
  calc (3 * a + r) % (3 * M)
      = (3 * M * (a / M) + (3 * (a % M) + r)) % (3 * M) := by
        congr 1; (conv_lhs => rw [hdm]); ring
    _ = (3 * (a % M) + r) % (3 * M) := Nat.mul_add_mod _ _ _
    _ = 3 * (a % M) + r := Nat.mod_eq_of_lt hlt

private theorem taoNext4_mod3_zero {n : ℕ} (q : Fin (3 ^ n)) :
    taoNext4 (n + 2) ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ =
      ⟨3 * ((4 * q.val) % 3 ^ n) + (2 : Fin 3).val,
        three_mul_add_lt ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 2⟩ := by
  apply Fin.ext
  change (4 * (3 * q.val + (0 : Fin 3).val) + 2) % 3 ^ (n + 2 - 1) =
    3 * ((4 * q.val) % 3 ^ n) + (2 : Fin 3).val
  have hpow : 3 ^ (n + 2 - 1) = 3 * 3 ^ n := by rw [show n + 2 - 1 = n + 1 by omega, pow_succ']
  have hrew : 4 * (3 * q.val + (0 : Fin 3).val) + 2 = 3 * (4 * q.val) + 2 := by
    simp only [Fin.val_zero]; ring
  rw [hpow, hrew, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

private theorem taoNext4_mod3_one {n : ℕ} (q : Fin (3 ^ n)) :
    taoNext4 (n + 2) ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ =
      ⟨3 * ((4 * q.val + 2) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(4 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
  apply Fin.ext
  change (4 * (3 * q.val + (1 : Fin 3).val) + 2) % 3 ^ (n + 2 - 1) =
    3 * ((4 * q.val + 2) % 3 ^ n) + (0 : Fin 3).val
  have hpow : 3 ^ (n + 2 - 1) = 3 * 3 ^ n := by rw [show n + 2 - 1 = n + 1 by omega, pow_succ']
  have hrew : 4 * (3 * q.val + (1 : Fin 3).val) + 2 = 3 * (4 * q.val + 2) + 0 := by
    simp only [Fin.val_one]; ring
  rw [hpow, hrew, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

private theorem taoNext4_mod3_two {n : ℕ} (q : Fin (3 ^ n)) :
    taoNext4 (n + 2) ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ =
      ⟨3 * ((4 * q.val + 3) % 3 ^ n) + (1 : Fin 3).val,
        three_mul_add_lt ⟨(4 * q.val + 3) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 1⟩ := by
  apply Fin.ext
  change (4 * (3 * q.val + (2 : Fin 3).val) + 2) % 3 ^ (n + 2 - 1) =
    3 * ((4 * q.val + 3) % 3 ^ n) + (1 : Fin 3).val
  have hpow : 3 ^ (n + 2 - 1) = 3 * 3 ^ n := by rw [show n + 2 - 1 = n + 1 by omega, pow_succ']
  have hrew : 4 * (3 * q.val + (2 : Fin 3).val) + 2 = 3 * (4 * q.val + 3) + 1 := by
    simp only [Fin.val_two]; ring
  rw [hpow, hrew, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

/-- **Exact Renewal Identity (Class `1 mod 3`)**:
`(R f)(3 q + 1) = (R f)(3 · ((4 q + 2) mod 3^n))`! -/
theorem taoRenewalOp_mod3_eq_one {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : Fin (3 ^ n)) :
    taoRenewalOp f ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ =
      taoRenewalOp f ⟨3 * ((4 * q.val + 2) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(4 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
  have hs := taoK2Step_spec f ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩
  rw [taoNext4_mod3_one q] at hs
  have hm1 : (3 * q.val + (1 : Fin 3).val) % 3 = 1 := by simp only [Fin.val_one]; omega
  simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
    add_zero] at hs
  have hw1 : h2Weight (3 * q.val + (1 : Fin 3).val) = 2 / 7 := by
    unfold h2Weight; simp only [hm1]; norm_num
  have hm0 : (3 * ((4 * q.val + 2) % 3 ^ n) + (0 : Fin 3).val) % 3 = 0 := by
    simp only [Fin.val_zero]; omega
  have hw0 : h2Weight (3 * ((4 * q.val + 2) % 3 ^ n) + (0 : Fin 3).val) = 8 / 7 := by
    unfold h2Weight; simp only [hm0]; norm_num
  unfold taoRenewalOp
  rw [hw1, hw0, hs]
  ring

/-- **Exact `1 mod 3` = `0 mod 3` Distribution Identity**:
for EVERY observable `Φ : ℝ → ℝ`, `E_1[Φ ∘ R f] = E_0[Φ ∘ R f]`! -/
theorem avgMod3_one_renewal_eq_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) (Φ : ℝ → ℝ) :
    avgMod3 1 (fun i => Φ (taoRenewalOp f i)) = avgMod3 0 (fun i => Φ (taoRenewalOp f i)) := by
  unfold avgMod3 taoHaarAvg
  congr 1
  let e42 : Fin (3 ^ n) ≃ Fin (3 ^ n) := affineFin3Equiv n 4 2 (by decide)
  conv_rhs => rw [← Equiv.sum_comp e42]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [taoRenewalOp_mod3_eq_one f q]
  rfl

/-- **Exact Renewal Identity (Class `2 mod 3`)**:
`(R f)(3 q + 2) = (21 / 22) * f((2 q + 1) mod 3^n) + (1 / 22) * (R f)(3 · ((16 q + 14) mod 3^n))`! -/
theorem taoRenewalOp_mod3_eq_two {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : Fin (3 ^ n)) :
    taoRenewalOp f ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ =
      (21 / 22 : ℝ) * f (shift2Add1Equiv n q) +
      (1 / 22 : ℝ) * taoRenewalOp f ⟨3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
  have hs := taoK2Step_spec f ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩
  rw [taoNext4_mod3_two q] at hs
  have hm2 : (3 * q.val + (2 : Fin 3).val) % 3 = 2 := by simp only [Fin.val_two]; omega
  simp only [hm2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at hs
  have hr3 : (⟨r3 (n + 2) (3 * q.val + (2 : Fin 3).val), r3_lt (n + 2) _⟩ : Fin (3 ^ n)) =
      shift2Add1Equiv n q := by
    apply Fin.ext
    change (2 * ((3 * q.val + (2 : Fin 3).val) / 3) + 1) % 3 ^ (n + 2 - 2) = (2 * q.val + 1) % 3 ^ n
    have hdiv : (3 * q.val + (2 : Fin 3).val) / 3 = q.val := by simp only [Fin.val_two]; omega
    rw [hdiv, show n + 2 - 2 = n by omega]
  rw [hr3] at hs
  set q1 : Fin (3 ^ n) := ⟨(4 * q.val + 3) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hstep1 := taoRenewalOp_mod3_eq_one f q1
  have hmod16 : (4 * q1.val + 2) % 3 ^ n = (16 * q.val + 14) % 3 ^ n := by
    dsimp only [q1]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1; ring
  have hidx16 :
      (⟨3 * ((4 * q1.val + 2) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(4 * q1.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :
        Fin (3 ^ (n + 1))) =
      ⟨3 * ((16 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :=
    Fin.ext (by simp only [hmod16])
  rw [hidx16] at hstep1
  have hK2_q1 : taoK2Step f ⟨3 * q1.val + (1 : Fin 3).val, three_mul_add_lt q1 1⟩ =
      (2 / 7 : ℝ) * taoRenewalOp f ⟨3 * q1.val + (1 : Fin 3).val, three_mul_add_lt q1 1⟩ := by
    rw [taoK2Step_eq_h2Weight_mul_renewal]
    have hm1 : (3 * q1.val + (1 : Fin 3).val) % 3 = 1 := by simp only [Fin.val_one]; omega
    have hw1 : h2Weight (3 * q1.val + (1 : Fin 3).val) = 2 / 7 := by
      unfold h2Weight; simp only [hm1]; norm_num
    rw [hw1]
  have hw2 : h2Weight (3 * q.val + (2 : Fin 3).val) = 11 / 7 := by
    unfold h2Weight; simp only [hm2]; norm_num
  conv_lhs => unfold taoRenewalOp
  rw [hw2, hs, hK2_q1, hstep1]
  ring

/-- **Exact Renewal Identity (Class `0 mod 3`)**:
`(R f)(3 q) = (63 / 64) * M_0(f)((4 q) mod 3^n) + (1 / 64) * (R f)(3 · ((64 q + 14) mod 3^n))`! -/
theorem taoRenewalOp_mod3_eq_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : Fin (3 ^ n)) :
    taoRenewalOp f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ =
      (63 / 64 : ℝ) * taoMix0 f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
      (1 / 64 : ℝ) * taoRenewalOp f ⟨3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(64 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
  have hs := taoK2Step_spec f ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩
  rw [taoNext4_mod3_zero q] at hs
  have hm0 : (3 * q.val + (0 : Fin 3).val) % 3 = 0 := by simp only [Fin.val_zero]; omega
  simp only [hm0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at hs
  set y : Fin (3 ^ n) := ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hr1 : (⟨r1 (n + 2) (3 * q.val + (0 : Fin 3).val), r1_lt (n + 2) _⟩ : Fin (3 ^ n)) = y := by
    apply Fin.ext
    change (4 * ((3 * q.val + (0 : Fin 3).val) / 3)) % 3 ^ (n + 2 - 2) = (4 * q.val) % 3 ^ n
    have hdiv : (3 * q.val + (0 : Fin 3).val) / 3 = q.val := by simp only [Fin.val_zero]; omega
    rw [hdiv, show n + 2 - 2 = n by omega]
  rw [hr1] at hs
  have hstep2 := taoRenewalOp_mod3_eq_two f y
  have hmod64 : (16 * y.val + 14) % 3 ^ n = (64 * q.val + 14) % 3 ^ n := by
    dsimp only [y]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1; ring
  have hidx64 :
      (⟨3 * ((16 * y.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(16 * y.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :
        Fin (3 ^ (n + 1))) =
      ⟨3 * ((64 * q.val + 14) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(64 * q.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :=
    Fin.ext (by simp only [hmod64])
  rw [hidx64] at hstep2
  have hK2_y : taoK2Step f ⟨3 * y.val + (2 : Fin 3).val, three_mul_add_lt y 2⟩ =
      (11 / 7 : ℝ) * taoRenewalOp f ⟨3 * y.val + (2 : Fin 3).val, three_mul_add_lt y 2⟩ := by
    rw [taoK2Step_eq_h2Weight_mul_renewal]
    have hm2 : (3 * y.val + (2 : Fin 3).val) % 3 = 2 := by simp only [Fin.val_two]; omega
    have hw2 : h2Weight (3 * y.val + (2 : Fin 3).val) = 11 / 7 := by
      unfold h2Weight; simp only [hm2]; norm_num
    rw [hw2]
  have hw0 : h2Weight (3 * q.val + (0 : Fin 3).val) = 8 / 7 := by
    unfold h2Weight; simp only [hm0]; norm_num
  conv_lhs => unfold taoRenewalOp
  unfold taoMix0
  rw [hw0, hs, hK2_y, hstep2]
  ring

/-- **Zero-Loss Fixed-Point Convexity (`0 mod 3` Channel)**:
`E_0[(R f)^(-q)] ≤ E[M_0(f)^(-q)]` for EVERY `f > 0` and EVERY `q > 0`! -/
theorem avgMod3_zero_renewal_rpow_neg_le {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    avgMod3 0 (fun i => (taoRenewalOp f i) ^ (-q)) ≤ taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) := by
  let e4 : Fin (3 ^ n) ≃ Fin (3 ^ n) := affineFin3Equiv n 4 0 (by decide)
  let e64 : Fin (3 ^ n) ≃ Fin (3 ^ n) := affineFin3Equiv n 64 14 (by decide)
  have hpt : ∀ x : Fin (3 ^ n),
      (taoRenewalOp f ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩) ^ (-q) ≤
        (63 / 64 : ℝ) * (taoMix0 f (e4 x)) ^ (-q) +
        (1 / 64 : ℝ) * (taoRenewalOp f ⟨3 * (e64 x).val + (0 : Fin 3).val, three_mul_add_lt (e64 x) 0⟩) ^ (-q) := by
    intro x
    have hrec := taoRenewalOp_mod3_eq_zero f x
    have he4_eq : (⟨(4 * x.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n)) = e4 x :=
      Fin.ext (by dsimp only [e4, affineFin3Equiv]; simp)
    have he64_eq :
        (⟨3 * ((64 * x.val + 14) % 3 ^ n) + (0 : Fin 3).val,
          three_mul_add_lt ⟨(64 * x.val + 14) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ :
          Fin (3 ^ (n + 1))) =
        ⟨3 * (e64 x).val + (0 : Fin 3).val, three_mul_add_lt (e64 x) 0⟩ :=
      Fin.ext rfl
    rw [hrec, he4_eq, he64_eq]
    exact rpow_neg_convex_le hq (by norm_num) (by norm_num) (by norm_num)
      (taoMix0_pos hf (e4 x)) (taoRenewalOp_pos hf _)
  have hsum :
      avgMod3 0 (fun i => (taoRenewalOp f i) ^ (-q)) ≤
        (63 / 64 : ℝ) * taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) +
        (1 / 64 : ℝ) * avgMod3 0 (fun i => (taoRenewalOp f i) ^ (-q)) := by
    unfold avgMod3
    unfold taoHaarAvg
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have h1 : ∑ x : Fin (3 ^ n), (taoMix0 f (e4 x)) ^ (-q) =
        ∑ y : Fin (3 ^ n), (taoMix0 f y) ^ (-q) :=
      Equiv.sum_comp e4 (fun y => (taoMix0 f y) ^ (-q))
    have h2 : ∑ x : Fin (3 ^ n),
        (taoRenewalOp f ⟨3 * (e64 x).val + (0 : Fin 3).val, three_mul_add_lt (e64 x) 0⟩) ^ (-q) =
        ∑ y : Fin (3 ^ n),
          (taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q) :=
      Equiv.sum_comp e64 (fun y => (taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q))
    rw [h1, h2] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  linarith only [hsum]

/-- **Convexity Bound (`2 mod 3` Channel)**:
`E_2[(R f)^(-q)] ≤ (21 / 22) * E[f^(-q)] + (1 / 22) * E_0[(R f)^(-q)]`! -/
theorem avgMod3_two_renewal_rpow_neg_le {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    avgMod3 2 (fun i => (taoRenewalOp f i) ^ (-q)) ≤
      (21 / 22 : ℝ) * taoHaarAvg (fun x => (f x) ^ (-q)) +
      (1 / 22 : ℝ) * avgMod3 0 (fun i => (taoRenewalOp f i) ^ (-q)) := by
  let e16 : Fin (3 ^ n) ≃ Fin (3 ^ n) := affineFin3Equiv n 16 14 (by decide)
  have hpt : ∀ x : Fin (3 ^ n),
      (taoRenewalOp f ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ^ (-q) ≤
        (21 / 22 : ℝ) * (f (shift2Add1Equiv n x)) ^ (-q) +
        (1 / 22 : ℝ) * (taoRenewalOp f ⟨3 * (e16 x).val + (0 : Fin 3).val, three_mul_add_lt (e16 x) 0⟩) ^ (-q) := by
    intro x
    rw [taoRenewalOp_mod3_eq_two f x]
    exact rpow_neg_convex_le hq (by norm_num) (by norm_num) (by norm_num)
      (hf _) (taoRenewalOp_pos hf _)
  unfold avgMod3
  unfold taoHaarAvg
  have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have h1 : ∑ x : Fin (3 ^ n), (f (shift2Add1Equiv n x)) ^ (-q) =
      ∑ y : Fin (3 ^ n), (f y) ^ (-q) :=
    Equiv.sum_comp (shift2Add1Equiv n) (fun y => (f y) ^ (-q))
  have h2 : ∑ x : Fin (3 ^ n),
      (taoRenewalOp f ⟨3 * (e16 x).val + (0 : Fin 3).val, three_mul_add_lt (e16 x) 0⟩) ^ (-q) =
      ∑ y : Fin (3 ^ n),
        (taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q) :=
    Equiv.sum_comp e16 (fun y => (taoRenewalOp f ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q))
  rw [h1, h2] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
  linarith only [hmul]

/-- Basic Jensen contraction `E[M_0(f)^(-q)] ≤ E[f^(-q)]` for all `f > 0, q > 0`. -/
theorem taoHaarAvg_mix0_rpow_neg_le {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) ≤ taoHaarAvg (fun x => (f x) ^ (-q)) := by
  have hpt : ∀ y : Fin (3 ^ n),
      (taoMix0 f y) ^ (-q) ≤ (2 / 3 : ℝ) * (f y) ^ (-q) + (1 / 3 : ℝ) * (f (shift2Add1Equiv n y)) ^ (-q) :=
    fun y => rpow_neg_convex_le hq (by norm_num) (by norm_num) (by norm_num) (hf y) (hf _)
  unfold taoHaarAvg
  have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have hshift : ∑ y : Fin (3 ^ n), (f (shift2Add1Equiv n y)) ^ (-q) =
      ∑ y : Fin (3 ^ n), (f y) ^ (-q) :=
    Equiv.sum_comp (shift2Add1Equiv n) (fun y => (f y) ^ (-q))
  rw [hshift] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
  linarith only [hmul]

/-- Corollary: `E_2[(R f)^(-q)] ≤ E[f^(-q)]` for all `f > 0, q > 0`. -/
theorem avgMod3_two_renewal_rpow_neg_le_self {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    avgMod3 2 (fun i => (taoRenewalOp f i) ^ (-q)) ≤ taoHaarAvg (fun x => (f x) ^ (-q)) := by
  have h2 := avgMod3_two_renewal_rpow_neg_le hf hq
  have h0 := (avgMod3_zero_renewal_rpow_neg_le hf hq).trans (taoHaarAvg_mix0_rpow_neg_le hf hq)
  linarith only [h2, h0]

/-- Combined `{0, 1} mod 3` `h_2`-moment weight `w_{01}(q) := (1 / 3) * ((7 / 8)^q + (7 / 2)^q)`. -/
noncomputable def taoW01 (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((7 / 8 : ℝ) ^ q + (7 / 2 : ℝ) ^ q)

/-- `2 mod 3` `h_2`-moment weight `w_2(q) := (1 / 3) * (7 / 11)^q`. -/
noncomputable def taoW2 (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (7 / 11 : ℝ) ^ q

theorem taoW01_pos (q : ℝ) : 0 < taoW01 q := by
  unfold taoW01; positivity

theorem taoW2_pos (q : ℝ) : 0 < taoW2 q := by
  unfold taoW2; positivity

/-- Exact partition of `Z_2(-q)`: `w_{01}(q) + w_2(q) = E[h_2^(-q)]`. -/
theorem taoW01_add_taoW2_eq_Z2 (q : ℝ) :
    taoW01 q + taoW2 q = taoHaarAvg (fun c : Fin (3 ^ 1) => (taoDensity 2 c) ^ (-q)) := by
  unfold taoW01 taoW2 taoHaarAvg
  have hsum : ∑ c : Fin (3 ^ 1), (taoDensity 2 c) ^ (-q) =
      (taoDensity 2 ⟨0, by decide⟩) ^ (-q) + (taoDensity 2 ⟨1, by decide⟩) ^ (-q) +
        (taoDensity 2 ⟨2, by decide⟩) ^ (-q) := Fin.sum_univ_three _
  have hd0 : taoDensity 2 ⟨0, by decide⟩ = 8 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hd1 : taoDensity 2 ⟨1, by decide⟩ = 2 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hd2 : taoDensity 2 ⟨2, by decide⟩ = 11 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hinv : ∀ a b : ℝ, 0 < a → 0 < b → (a / b) ^ (-q) = (b / a) ^ q := by
    intro a b ha hb
    rw [Real.rpow_neg (div_nonneg (le_of_lt ha) (le_of_lt hb)), ← Real.inv_rpow (div_nonneg (le_of_lt ha) (le_of_lt hb)),
      inv_div]
  rw [hsum, hd0, hd1, hd2, hinv 8 7 (by norm_num) (by norm_num),
    hinv 2 7 (by norm_num) (by norm_num), hinv 11 7 (by norm_num) (by norm_num)]
  norm_num; ring

/-- Exact renewal decomposition of `E[(K_2 f)^(-q)]` into `E_0[(R f)^(-q)]` and `E_2[(R f)^(-q)]`:
`E[(K_2 f)^(-q)] = w_{01}(q) · E_0[(R f)^(-q)] + w_2(q) · E_2[(R f)^(-q)]`. -/
theorem taoK2Step_rpow_neg_eq_renewal_split {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 < f x) (q : ℝ) :
    taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) =
      taoW01 q * avgMod3 0 (fun i => (taoRenewalOp f i) ^ (-q)) +
      taoW2 q * avgMod3 2 (fun i => (taoRenewalOp f i) ^ (-q)) := by
  rw [taoHaarAvg_eq_avgMod3_sum]
  have hinv : ∀ a b : ℝ, 0 < a → 0 < b → (a / b) ^ (-q) = (b / a) ^ q := by
    intro a b ha hb
    rw [Real.rpow_neg (div_nonneg (le_of_lt ha) (le_of_lt hb)), ← Real.inv_rpow (div_nonneg (le_of_lt ha) (le_of_lt hb)),
      inv_div]
  have hpull : ∀ (r : Fin 3) (c : ℝ), 0 < c →
      (∀ m : ℕ, h2Weight (3 * m + r.val) = c) →
      avgMod3 r (fun i => (taoK2Step f i) ^ (-q)) =
        c ^ (-q) * avgMod3 r (fun i => (taoRenewalOp f i) ^ (-q)) := by
    intro r c hc hw
    unfold avgMod3 taoHaarAvg
    have hpt : ∀ x : Fin (3 ^ n),
        (taoK2Step f ⟨3 * x.val + r.val, three_mul_add_lt x r⟩) ^ (-q) =
          c ^ (-q) * (taoRenewalOp f ⟨3 * x.val + r.val, three_mul_add_lt x r⟩) ^ (-q) := by
      intro x
      rw [taoK2Step_eq_h2Weight_mul_renewal, hw x.val]
      exact Real.mul_rpow (le_of_lt hc) (le_of_lt (taoRenewalOp_pos hf _))
    simp_rw [hpt, ← Finset.mul_sum]; ring
  have h0 := hpull 0 (8 / 7) (by norm_num) (fun m => by
    unfold h2Weight; have : (3 * m + (0 : Fin 3).val) % 3 = 0 := by simp only [Fin.val_zero]; omega
    simp only [this, ↓reduceIte])
  have h1 := hpull 1 (2 / 7) (by norm_num) (fun m => by
    unfold h2Weight; have : (3 * m + (1 : Fin 3).val) % 3 = 1 := by simp only [Fin.val_one]; omega
    simp only [this, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte])
  have h2 := hpull 2 (11 / 7) (by norm_num) (fun m => by
    unfold h2Weight; have : (3 * m + (2 : Fin 3).val) % 3 = 2 := by simp only [Fin.val_two]; omega
    simp only [this, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte])
  rw [h0, h1, h2, avgMod3_one_renewal_eq_zero f (fun t => t ^ (-q)),
    hinv 8 7 (by norm_num) (by norm_num), hinv 2 7 (by norm_num) (by norm_num),
    hinv 11 7 (by norm_num) (by norm_num)]
  unfold taoW01 taoW2; ring

/-- **Master Renewal Reduction (`[BC1]`)**:
for EVERY `n : ℕ`, EVERY `f : Fin (3^n) → ℝ` with `f > 0`, and EVERY `q > 0`:
`E[(K_2 f)^(-q)] ≤ w_{01}(q) · E[M_0(f)^(-q)] + w_2(q) · E[f^(-q)]`! -/
theorem taoK2Step_rpow_neg_le_mix0_and_self {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) ≤
      taoW01 q * taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) +
      taoW2 q * taoHaarAvg (fun x => (f x) ^ (-q)) := by
  rw [taoK2Step_rpow_neg_eq_renewal_split hf q]
  have h0 := avgMod3_zero_renewal_rpow_neg_le hf hq
  have h2 := avgMod3_two_renewal_rpow_neg_le_self hf hq
  have hw01 := le_of_lt (taoW01_pos q)
  have hw2 := le_of_lt (taoW2_pos q)
  nlinarith only [h0, h2, hw01, hw2]

/-- **Sharpened Renewal Reduction**: keeps the `(1 / 22) * w_2(q)` renewal feedback inside the
contracting `M_0(f)` channel instead of bounding `E_2[(R f)^(-q)] ≤ E[f^(-q)]`:
`E[(K_2 f)^(-q)] ≤ (w_{01}(q) + (1 / 22) w_2(q)) · E[M_0(f)^(-q)] + (21 / 22) w_2(q) · E[f^(-q)]`. -/
theorem taoK2Step_rpow_neg_le_mix0_and_self_sharp {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) ≤
      (taoW01 q + (1 / 22 : ℝ) * taoW2 q) * taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) +
      (21 / 22 : ℝ) * taoW2 q * taoHaarAvg (fun x => (f x) ^ (-q)) := by
  rw [taoK2Step_rpow_neg_eq_renewal_split hf q]
  have h0 := avgMod3_zero_renewal_rpow_neg_le hf hq
  have h2 := avgMod3_two_renewal_rpow_neg_le hf hq
  have hw01 := le_of_lt (taoW01_pos q)
  have hw2 := le_of_lt (taoW2_pos q)
  nlinarith only [h0, h2, hw01, hw2]

end Wall1RenewalFactorization

/-!
## Part 4. The 2-Line Global AM-GM Hellinger–Parseval Wall-1 Closure Theorem (`[BC1]`, `[BD1]`)

Combining Part 3's zero-loss renewal reduction with the 2-line global AM-GM Hellinger inequality
`(p u + (1 - p) v)^(-q) ≤ (2 p - 1) u^(-q) + 2 (1 - p) (u v)^(-q / 2)` (`p ∈ [1/2, 1], q > 0`)
yields:
1. Exact unsplit Foster–Lyapunov Hellinger–Parseval bound with critical threshold
   `ρ_crit(1) = 239 / 770` and exact Barrier-11 escape limit `ρ_raw(h_2, 1) = 52 / 63 > 239 / 770`.
2. Exact multiplicative Dirichlet Parseval identity on `(ℤ / 3^n ℤ)^× ≃ Fin (2 · 3^(n - 1))`
   via Lifting-the-Exponent (`2` is a primitive root mod `3^n`), conjugating `y ↦ 2y + 1` to
   cyclic shift `t ↦ t + 1`:
   `1 - ρ_{⊥, 01}(f, q) = (2 ∑_{m ≠ 0} sin^2(π m / φ(3^n)) ‖Ĝ(m)‖^2) / ∑_{m ≠ 0} ‖Ĝ(m)‖^2`.
3. Exact `y mod 3`-split upgrade on stripped `r_k = R h_{k-1}` raising the critical threshold to
   `ρ_crit^{(r)}(1) = 1037 / 1694 > 61 / 100` (`q = 1`) and `80849 / 367598 > 21 / 100` (`q = 2`),
   plus exact `2 × 2` Lyapunov contraction even under worst-case `ρ_2 = 1` (`1861 / 8008 > 23 / 100`).
4. Four unconditional Wall-1 closure theorems (`sup_k E[h_k^(-q)] < ∞` and full `ρ_∞(T_2) = 1`).
-/

section Wall1HellingerParsevalClosure

/-! ### 4A. Exact 2-Line Global AM-GM Hellinger-Deficit Inequality -/

/-- **2-Line Global AM-GM Hellinger-Deficit Inequality (`[BC1]`)**:
for ALL `p ∈ [1 / 2, 1]`, ALL `q > 0`, and ALL `u, v > 0`:
`(p * u + (1 - p) * v) ^ (-q) ≤ (2 * p - 1) * u ^ (-q) + 2 * (1 - p) * (u ^ (-q / 2) * v ^ (-q / 2))`.
At `p = 2 / 3`, this gives the universal `q`-independent constant `c_*(2/3, q) = 1 / 3`! -/
theorem amgm_hellinger_rpow_neg_le {p q u v : ℝ}
    (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    (p * u + (1 - p) * v) ^ (-q) ≤
      (2 * p - 1) * u ^ (-q) + 2 * (1 - p) * (u ^ (-q / 2) * v ^ (-q / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hamgm : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
    have hu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
    have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
    have hmul : Real.sqrt (u * v) = Real.sqrt u * Real.sqrt v := Real.sqrt_mul (le_of_lt hu) v
    nlinarith only [hsq, hu_sq, hv_sq, hmul]
  have hw1 : 0 ≤ 2 * p - 1 := by linarith only [hp1]
  have hw2 : 0 ≤ 2 * (1 - p) := by linarith only [hp2]
  have hwsum : (2 * p - 1) + 2 * (1 - p) = 1 := by ring
  have hcomb_pos : 0 < (2 * p - 1) * u + 2 * (1 - p) * Real.sqrt (u * v) := by
    by_cases hp_eq : p = 1
    · rw [hp_eq]; norm_num; exact hu
    · have h1 : 0 ≤ (2 * p - 1) * u := mul_nonneg hw1 (le_of_lt hu)
      have h2 : 0 < 2 * (1 - p) * Real.sqrt (u * v) :=
        mul_pos (by linarith only [hp2, lt_of_le_of_ne hp2 hp_eq]) hsqrt_pos
      linarith only [h1, h2]
  have hlin_le : (2 * p - 1) * u + 2 * (1 - p) * Real.sqrt (u * v) ≤ p * u + (1 - p) * v := by
    have hsplit : p * u + (1 - p) * v = (2 * p - 1) * u + 2 * (1 - p) * ((u + v) / 2) := by ring
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hamgm hw2
    linarith only [this]
  have hstep1 : (p * u + (1 - p) * v) ^ (-q) ≤
      ((2 * p - 1) * u + 2 * (1 - p) * Real.sqrt (u * v)) ^ (-q) := by
    have hpu_pos : 0 < p * u + (1 - p) * v := lt_of_lt_of_le hcomb_pos hlin_le
    rw [Real.rpow_neg (le_of_lt hpu_pos), Real.rpow_neg (le_of_lt hcomb_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hcomb_pos q)
      (Real.rpow_le_rpow (le_of_lt hcomb_pos) hlin_le (le_of_lt hq))
  have hstep2 := rpow_neg_convex_le hq hw1 hw2 hwsum hu hsqrt_pos
  have hsqrt_pow : (Real.sqrt (u * v)) ^ (-q) = u ^ (-q / 2) * v ^ (-q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt (mul_pos hu hv)),
      show (1 / 2 : ℝ) * (-q) = -q / 2 by ring, Real.mul_rpow (le_of_lt hu) (le_of_lt hv)]
  rw [hsqrt_pow] at hstep2
  exact hstep1.trans hstep2

/-- Specialization to `p = 2 / 3` (`c_*(2 / 3, q) = 1 / 3` identically for ALL `q > 0`):
`((2 / 3) * u + (1 / 3) * v)^(-q) ≤ (1 / 3) * u^(-q) + (2 / 3) * (u^(-q/2) * v^(-q/2))`. -/
theorem mix0_hellinger_rpow_neg_le {q u v : ℝ} (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    ((2 / 3 : ℝ) * u + (1 / 3 : ℝ) * v) ^ (-q) ≤
      (1 / 3 : ℝ) * u ^ (-q) + (2 / 3 : ℝ) * (u ^ (-q / 2) * v ^ (-q / 2)) := by
  have h := amgm_hellinger_rpow_neg_le (p := 2 / 3) (by norm_num) (by norm_num) hq hu hv
  norm_num at h
  exact h

/-- Exact `q = 1` polynomial gap identity for the `p = 2 / 3` Hellinger inequality (`[BC1]`):
`(1 / 3) * u⁻¹ + (2 / 3) * (√u * √v)⁻¹ - ((2 / 3) * u + (1 / 3) * v)⁻¹ =
  (√v - √u)^2 * (√v + 4 * √u) / (3 * u * √v * (2 * u + v)) ≥ 0`! -/
theorem mix0_hellinger_q1_exact_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 / 3 : ℝ) * u⁻¹ + (2 / 3 : ℝ) * (Real.sqrt u * Real.sqrt v)⁻¹ -
        ((2 / 3 : ℝ) * u + (1 / 3 : ℝ) * v)⁻¹ =
      (Real.sqrt v - Real.sqrt u) ^ 2 * (Real.sqrt v + 4 * Real.sqrt u) /
        (3 * u * Real.sqrt v * (2 * u + v)) := by
  set a := Real.sqrt u
  set b := Real.sqrt v
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hv
  have ha2 : u = a ^ 2 := (Real.sq_sqrt (le_of_lt hu)).symm
  have hb2 : v = b ^ 2 := (Real.sq_sqrt (le_of_lt hv)).symm
  rw [ha2, hb2]
  have h1 : (2 : ℝ) * a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have h2 : (2 / 3 : ℝ) * a ^ 2 + (1 / 3 : ℝ) * b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [ne_of_gt ha, ne_of_gt hb, h1, h2]
  ring

/-! ### 4B. Shift Autocorrelation (`ρ_raw`, `ρ_⊥`), Dirichlet Form, and Exact `K_2` Hellinger Bound -/

/-- Half-power negative moment observable `g(y) := (f y)^(-q / 2)` (`g^2 = f^(-q)`). -/
noncomputable def halfNegPow {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) (y : Fin (3 ^ n)) : ℝ :=
  (f y) ^ (-q / 2)

/-- Haar mean `μ := E[f^(-q / 2)]`. -/
noncomputable def halfNegMean {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) : ℝ :=
  taoHaarAvg (halfNegPow f q)

/-- Haar variance `Var(f^(-q / 2)) = E[(f^(-q / 2) - μ)^2]`. -/
noncomputable def halfNegVar {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) : ℝ :=
  taoHaarAvg (fun y => (halfNegPow f q y - halfNegMean f q) ^ 2)

/-- Uncentered shift autocorrelation along `y ↦ (2y + 1) % 3^n`:
`ρ_raw(f, q) := E[f(y)^(-q / 2) · f(2y + 1)^(-q / 2)] / E[f^(-q)]`. -/
noncomputable def rhoRaw2y1 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) : ℝ :=
  taoHaarAvg (fun y => halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) /
    taoHaarAvg (fun y => (f y) ^ (-q))

/-- Centered (`1^⊥`) shift autocorrelation along `y ↦ (2y + 1) % 3^n`:
`ρ_⊥(f, q) := E[(g(y) - μ)(g(2y + 1) - μ)] / Var(g)` (set to `0` when `Var(g) = 0`). -/
noncomputable def rhoPerp2y1 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) : ℝ :=
  if halfNegVar f q = 0 then 0
  else
    taoHaarAvg (fun y =>
      (halfNegPow f q y - halfNegMean f q) *
        (halfNegPow f q (shift2Add1Equiv n y) - halfNegMean f q)) /
      halfNegVar f q

theorem halfNegPow_sq {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) (q : ℝ)
    (y : Fin (3 ^ n)) : (halfNegPow f q y) ^ 2 = (f y) ^ (-q) := by
  unfold halfNegPow
  rw [← Real.rpow_natCast ((f y) ^ (-q / 2)) 2, ← Real.rpow_mul (le_of_lt (hf y))]
  congr 1; push_cast; ring

theorem halfNegVar_nonneg {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) : 0 ≤ halfNegVar f q := by
  unfold halfNegVar taoHaarAvg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem halfNegVar_eq {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 < f x) (q : ℝ) :
    halfNegVar f q = taoHaarAvg (fun y => (f y) ^ (-q)) - (halfNegMean f q) ^ 2 := by
  unfold halfNegVar halfNegMean taoHaarAvg
  set N : ℝ := ((3 ^ n : ℕ) : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  set μ : ℝ := (1 / N) * ∑ y : Fin (3 ^ n), halfNegPow f q y
  have hsum_g : ∑ y : Fin (3 ^ n), halfNegPow f q y = N * μ := by
    dsimp only [μ]; field_simp [hN]
  have hexp : ∑ y : Fin (3 ^ n), (halfNegPow f q y - μ) ^ 2 =
      (∑ y : Fin (3 ^ n), (f y) ^ (-q)) - 2 * μ * (∑ y : Fin (3 ^ n), halfNegPow f q y) +
        N * μ ^ 2 := by
    have hpt : ∀ y : Fin (3 ^ n),
        (halfNegPow f q y - μ) ^ 2 = (f y) ^ (-q) - 2 * μ * halfNegPow f q y + μ ^ 2 := fun y => by
      rw [← halfNegPow_sq hf q y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [hexp, hsum_g]
  field_simp [hN]; ring

/-- Exact identity relating centered and uncentered shift inner products:
`E[g(y) g(2y + 1)] = ρ_⊥(f, q) * Var(g) + μ^2`. -/
theorem shift2Add1_inner_eq_rhoPerp {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) :
    taoHaarAvg (fun y => halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) =
      rhoPerp2y1 f q * halfNegVar f q + (halfNegMean f q) ^ 2 := by
  set g := halfNegPow f q
  set μ := halfNegMean f q
  have hshift_mean : taoHaarAvg (fun y => g (shift2Add1Equiv n y)) = μ := by
    unfold taoHaarAvg; dsimp only [μ, halfNegMean, taoHaarAvg]
    congr 1; exact Equiv.sum_comp (shift2Add1Equiv n) g
  have hcov :
      taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) =
        taoHaarAvg (fun y => g y * g (shift2Add1Equiv n y)) - μ ^ 2 := by
    have havg1 : taoHaarAvg g = μ := rfl
    unfold taoHaarAvg at havg1 hshift_mean ⊢
    set N : ℝ := ((3 ^ n : ℕ) : ℝ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    have hpt : ∀ y : Fin (3 ^ n),
        (g y - μ) * (g (shift2Add1Equiv n y) - μ) =
          g y * g (shift2Add1Equiv n y) - μ * g y - μ * g (shift2Add1Equiv n y) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ y : Fin (3 ^ n), g y = N * μ := by
      have := congrArg (N * ·) havg1; field_simp [hN] at this; linarith only [this]
    have h2 : ∑ y : Fin (3 ^ n), g (shift2Add1Equiv n y) = N * μ := by
      have := congrArg (N * ·) hshift_mean; field_simp [hN] at this; linarith only [this]
    rw [h1, h2]; field_simp [hN]; ring
  unfold rhoPerp2y1
  by_cases hv0 : halfNegVar f q = 0
  · simp only [hv0, ↓reduceIte, zero_mul, zero_add]
    have hconst : ∀ y : Fin (3 ^ n), g y = μ := by
      intro y
      have hsum0 : ∑ x : Fin (3 ^ n), (g x - μ) ^ 2 = 0 := by
        unfold halfNegVar taoHaarAvg at hv0
        have hpos : (0 : ℝ) < 1 / ((3 ^ n : ℕ) : ℝ) := by positivity
        rcases mul_eq_zero.mp hv0 with h0 | h0
        · linarith only [hpos, h0]
        · exact h0
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (g x - μ)).mp hsum0 y
        (Finset.mem_univ y)
      have hsub0 : g y - μ = 0 := sq_eq_zero_iff.mp hy0
      linarith only [hsub0]
    have hcov0 : taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) = 0 := by
      unfold taoHaarAvg
      simp_rw [hconst, sub_self, mul_zero, Finset.sum_const_zero, mul_zero]
    linarith only [hcov, hcov0]
  · simp only [hv0, ↓reduceIte]
    rw [div_mul_cancel₀ _ hv0]
    linarith only [hcov]

/-- **Exact Dirichlet Quadratic Form Identity**:
`E[(g(y) - g(2y + 1))^2] = 2 * (1 - ρ_⊥(f, q)) * Var(g)`! -/
theorem dirichlet_quad_form_2y1 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) :
    taoHaarAvg (fun y => (halfNegPow f q y - halfNegPow f q (shift2Add1Equiv n y)) ^ 2) =
      2 * (1 - rhoPerp2y1 f q) * halfNegVar f q := by
  set g := halfNegPow f q
  set μ := halfNegMean f q
  have hshift_var : taoHaarAvg (fun y => (g (shift2Add1Equiv n y) - μ) ^ 2) = halfNegVar f q := by
    unfold halfNegVar taoHaarAvg
    congr 1; exact Equiv.sum_comp (shift2Add1Equiv n) (fun y => (g y - μ) ^ 2)
  have hcov : taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) =
      rhoPerp2y1 f q * halfNegVar f q := by
    have h1 := shift2Add1_inner_eq_rhoPerp f q
    have hshift_mean : taoHaarAvg (fun y => g (shift2Add1Equiv n y)) = μ := by
      unfold taoHaarAvg; dsimp only [μ, halfNegMean, taoHaarAvg]
      congr 1; exact Equiv.sum_comp (shift2Add1Equiv n) g
    have havg1 : taoHaarAvg g = μ := rfl
    unfold taoHaarAvg at havg1 hshift_mean h1 ⊢
    set N : ℝ := ((3 ^ n : ℕ) : ℝ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    have hpt : ∀ y : Fin (3 ^ n),
        (g y - μ) * (g (shift2Add1Equiv n y) - μ) =
          g y * g (shift2Add1Equiv n y) - μ * g y - μ * g (shift2Add1Equiv n y) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs1 : ∑ y : Fin (3 ^ n), g y = N * μ := by
      have := congrArg (N * ·) havg1; field_simp [hN] at this; linarith only [this]
    have hs2 : ∑ y : Fin (3 ^ n), g (shift2Add1Equiv n y) = N * μ := by
      have := congrArg (N * ·) hshift_mean; field_simp [hN] at this; linarith only [this]
    rw [hs1, hs2]
    have hrew : (1 / N) * ((∑ y : Fin (3 ^ n), g y * g (shift2Add1Equiv n y)) -
        μ * (N * μ) - μ * (N * μ) + N * μ ^ 2) =
        (1 / N) * (∑ y : Fin (3 ^ n), g y * g (shift2Add1Equiv n y)) - μ ^ 2 := by
      field_simp [hN]; ring
    linarith only [hrew, h1]
  have hexpand :
      taoHaarAvg (fun y => (g y - g (shift2Add1Equiv n y)) ^ 2) =
        halfNegVar f q + taoHaarAvg (fun y => (g (shift2Add1Equiv n y) - μ) ^ 2) -
          2 * taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) := by
    unfold halfNegVar taoHaarAvg
    have hpt : ∀ y : Fin (3 ^ n),
        (g y - g (shift2Add1Equiv n y)) ^ 2 =
          (g y - μ) ^ 2 + (g (shift2Add1Equiv n y) - μ) ^ 2 -
            2 * ((g y - μ) * (g (shift2Add1Equiv n y) - μ)) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hexpand, hshift_var, hcov]
  ring

/-- Universal spectral bound `|ρ_⊥(f, q)| ≤ 1`. -/
theorem rhoPerp2y1_abs_le_one {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q : ℝ) :
    |rhoPerp2y1 f q| ≤ 1 := by
  by_cases hv0 : halfNegVar f q = 0
  · unfold rhoPerp2y1; simp [hv0]
  · have hv_pos : 0 < halfNegVar f q := lt_of_le_of_ne (halfNegVar_nonneg f q) (Ne.symm hv0)
    have hle1 : rhoPerp2y1 f q ≤ 1 := by
      have hnn : 0 ≤ 2 * (1 - rhoPerp2y1 f q) * halfNegVar f q := by
        rw [← dirichlet_quad_form_2y1]
        unfold taoHaarAvg
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith only [hnn, hv_pos]
    have hge_neg1 : -1 ≤ rhoPerp2y1 f q := by
      set g := halfNegPow f q
      set μ := halfNegMean f q
      have hshift_var : taoHaarAvg (fun y => (g (shift2Add1Equiv n y) - μ) ^ 2) = halfNegVar f q := by
        unfold halfNegVar taoHaarAvg
        congr 1; exact Equiv.sum_comp (shift2Add1Equiv n) (fun y => (g y - μ) ^ 2)
      have hplus_nn : 0 ≤ taoHaarAvg (fun y => ((g y - μ) + (g (shift2Add1Equiv n y) - μ)) ^ 2) := by
        unfold taoHaarAvg
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hplus_eq : taoHaarAvg (fun y => ((g y - μ) + (g (shift2Add1Equiv n y) - μ)) ^ 2) =
          2 * (1 + rhoPerp2y1 f q) * halfNegVar f q := by
        have hcov : taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) =
            rhoPerp2y1 f q * halfNegVar f q := by
          unfold rhoPerp2y1; simp only [hv0, ↓reduceIte]; exact (div_mul_cancel₀ _ hv0).symm
        have hexp : taoHaarAvg (fun y => ((g y - μ) + (g (shift2Add1Equiv n y) - μ)) ^ 2) =
            halfNegVar f q + taoHaarAvg (fun y => (g (shift2Add1Equiv n y) - μ) ^ 2) +
              2 * taoHaarAvg (fun y => (g y - μ) * (g (shift2Add1Equiv n y) - μ)) := by
          unfold halfNegVar taoHaarAvg
          have hpt : ∀ y : Fin (3 ^ n),
              ((g y - μ) + (g (shift2Add1Equiv n y) - μ)) ^ 2 =
                (g y - μ) ^ 2 + (g (shift2Add1Equiv n y) - μ) ^ 2 +
                  2 * ((g y - μ) * (g (shift2Add1Equiv n y) - μ)) := fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        rw [hexp, hshift_var, hcov]; ring
      rw [hplus_eq] at hplus_nn
      nlinarith only [hplus_nn, hv_pos]
    exact abs_le.mpr ⟨hge_neg1, hle1⟩

/-- **Uncentered `K_2` Hellinger–Parseval Contraction Bound (`[BC1]`)**:
for EVERY `n`, EVERY `f : Fin (3^n) → ℝ` with `f > 0`, and EVERY `q > 0`:
`E[(K_2 f)^(-q)] ≤ (w_{01}(q) · (1 / 3 + (2 / 3) · ρ_raw(f, q)) + w_2(q)) · E[f^(-q)]`! -/
theorem taoK2Step_hellinger_rhoRaw_bound {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) ≤
      (taoW01 q * (1 / 3 + (2 / 3) * rhoRaw2y1 f q) + taoW2 q) *
        taoHaarAvg (fun x => (f x) ^ (-q)) := by
  have hren := taoK2Step_rpow_neg_le_mix0_and_self hf hq
  have hmix : taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) ≤
      (1 / 3 : ℝ) * taoHaarAvg (fun x => (f x) ^ (-q)) +
      (2 / 3 : ℝ) * taoHaarAvg (fun y => halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) := by
    unfold taoHaarAvg
    have hpt : ∀ y : Fin (3 ^ n),
        (taoMix0 f y) ^ (-q) ≤
          (1 / 3 : ℝ) * (f y) ^ (-q) +
          (2 / 3 : ℝ) * (halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) :=
      fun y => mix0_hellinger_rpow_neg_le hq (hf y) (hf (shift2Add1Equiv n y))
    have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  have hE_pos : 0 < taoHaarAvg (fun x => (f x) ^ (-q)) := by
    unfold taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hf x) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  have hrho_mul : rhoRaw2y1 f q * taoHaarAvg (fun x => (f x) ^ (-q)) =
      taoHaarAvg (fun y => halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) :=
    div_mul_cancel₀ _ (ne_of_gt hE_pos)
  have hw01 := le_of_lt (taoW01_pos q)
  nlinarith only [hren, hmix, hrho_mul, hw01]

/-- **Centered (`1^⊥`) Foster–Lyapunov `K_2` Hellinger–Parseval Contraction Bound (`[BC1]`)**:
for EVERY `n`, EVERY `f : Fin (3^n) → ℝ` with `f > 0`, and EVERY `q > 0`:
`E[(K_2 f)^(-q)] ≤ (w_{01}(q) · (1 / 3 + (2 / 3) · ρ_⊥(f, q)) + w_2(q)) · E[f^(-q)]
                  + (2 / 3) · w_{01}(q) · (1 - ρ_⊥(f, q)) · (E[f^(-q / 2)])^2`! -/
theorem taoK2Step_hellinger_rhoPerp_bound {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) ≤
      (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 f q) + taoW2 q) *
        taoHaarAvg (fun x => (f x) ^ (-q)) +
      (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 f q) * (halfNegMean f q) ^ 2 := by
  have hren := taoK2Step_rpow_neg_le_mix0_and_self hf hq
  have hmix : taoHaarAvg (fun y => (taoMix0 f y) ^ (-q)) ≤
      (1 / 3 : ℝ) * taoHaarAvg (fun x => (f x) ^ (-q)) +
      (2 / 3 : ℝ) * taoHaarAvg (fun y => halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) := by
    unfold taoHaarAvg
    have hpt : ∀ y : Fin (3 ^ n),
        (taoMix0 f y) ^ (-q) ≤
          (1 / 3 : ℝ) * (f y) ^ (-q) +
          (2 / 3 : ℝ) * (halfNegPow f q y * halfNegPow f q (shift2Add1Equiv n y)) :=
      fun y => mix0_hellinger_rpow_neg_le hq (hf y) (hf (shift2Add1Equiv n y))
    have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  have hinner := shift2Add1_inner_eq_rhoPerp f q
  have hvar := halfNegVar_eq hf q
  rw [hinner, hvar] at hmix
  have hw01 := le_of_lt (taoW01_pos q)
  nlinarith only [hren, hmix, hw01]

/-- Exact critical shift-autocorrelation threshold `ρ_crit(q)` for unsplit `K_2` contraction:
`w_{01}(q) · (1 / 3 + (2 / 3) · ρ_crit(q)) + w_2(q) = 1`. -/
noncomputable def rhoCrit (q : ℝ) : ℝ :=
  (1 - (taoW01 q / 3 + taoW2 q)) / ((2 / 3 : ℝ) * taoW01 q)

theorem taoW01_one : taoW01 1 = 35 / 24 := by
  unfold taoW01; norm_num

theorem taoW2_one : taoW2 1 = 7 / 33 := by
  unfold taoW2; norm_num

theorem taoW01_div3_add_taoW2_one : taoW01 1 / 3 + taoW2 1 = 553 / 792 := by
  rw [taoW01_one, taoW2_one]; norm_num

/-- **Exact `q = 1` Unsplit Critical Threshold (`[BC1]`)**: `ρ_crit(1) = 239 / 770 > 31 / 100`! -/
theorem rhoCrit_one : rhoCrit 1 = 239 / 770 := by
  unfold rhoCrit
  rw [taoW01_one, taoW2_one]
  norm_num

/-- **Exact Barrier-11 Escape Limit (`[BC1]`)**:
on the level-2 density `h_2 = (8/7, 2/7, 11/7)`, the `q = 1` raw shift autocorrelation is
EXACTLY `ρ_raw(h_2, 1) = 52 / 63 > 239 / 770 = ρ_crit(1)`, quantitatively explaining why
Barrier-11 affine-locked cascades escape unsplit contraction! -/
theorem barrier11_escape_rhoRaw_h2 :
    rhoRaw2y1 (taoDensity 2) 1 = 52 / 63 ∧ rhoCrit 1 < rhoRaw2y1 (taoDensity 2) 1 := by
  have hd0 : taoDensity 2 ⟨0, by decide⟩ = 8 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hd1 : taoDensity 2 ⟨1, by decide⟩ = 2 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hd2 : taoDensity 2 ⟨2, by decide⟩ = 11 / 7 := by
    rw [taoDensity_two_eq_h2Weight]; unfold h2Weight; norm_num
  have hs0 : shift2Add1Equiv 1 ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
    apply Fin.ext; rw [shift2Add1Equiv_val]; decide
  have hs1 : shift2Add1Equiv 1 ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
    apply Fin.ext; rw [shift2Add1Equiv_val]; decide
  have hs2 : shift2Add1Equiv 1 ⟨2, by decide⟩ = ⟨2, by decide⟩ := by
    apply Fin.ext; rw [shift2Add1Equiv_val]; decide
  have hden : taoHaarAvg (fun c : Fin (3 ^ 1) => (taoDensity 2 c) ^ (-(1 : ℝ))) = 147 / 88 := by
    rw [← taoW01_add_taoW2_eq_Z2 1, taoW01_one, taoW2_one]; norm_num
  have hnum : taoHaarAvg (fun y : Fin (3 ^ 1) =>
      halfNegPow (taoDensity 2) 1 y * halfNegPow (taoDensity 2) 1 (shift2Add1Equiv 1 y)) =
      91 / 66 := by
    unfold taoHaarAvg halfNegPow
    have hsum : ∑ y : Fin (3 ^ 1),
        (taoDensity 2 y) ^ (-(1 : ℝ) / 2) * (taoDensity 2 (shift2Add1Equiv 1 y)) ^ (-(1 : ℝ) / 2) =
        (taoDensity 2 ⟨0, by decide⟩) ^ (-(1 : ℝ) / 2) *
          (taoDensity 2 (shift2Add1Equiv 1 ⟨0, by decide⟩)) ^ (-(1 : ℝ) / 2) +
        (taoDensity 2 ⟨1, by decide⟩) ^ (-(1 : ℝ) / 2) *
          (taoDensity 2 (shift2Add1Equiv 1 ⟨1, by decide⟩)) ^ (-(1 : ℝ) / 2) +
        (taoDensity 2 ⟨2, by decide⟩) ^ (-(1 : ℝ) / 2) *
          (taoDensity 2 (shift2Add1Equiv 1 ⟨2, by decide⟩)) ^ (-(1 : ℝ) / 2) :=
      Fin.sum_univ_three _
    rw [hsum, hs0, hs1, hs2, hd0, hd1, hd2]
    have h01 : (8 / 7 : ℝ) ^ (-(1 : ℝ) / 2) * (2 / 7 : ℝ) ^ (-(1 : ℝ) / 2) = 7 / 4 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        show (8 / 7 : ℝ) * (2 / 7) = (4 / 7) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num,
        Real.rpow_neg_one]; norm_num
    have h10 : (2 / 7 : ℝ) ^ (-(1 : ℝ) / 2) * (8 / 7 : ℝ) ^ (-(1 : ℝ) / 2) = 7 / 4 := by
      rw [mul_comm]; exact h01
    have h22 : (11 / 7 : ℝ) ^ (-(1 : ℝ) / 2) * (11 / 7 : ℝ) ^ (-(1 : ℝ) / 2) = 7 / 11 := by
      rw [← Real.rpow_add (by norm_num), show (-(1 : ℝ) / 2) + (-(1 : ℝ) / 2) = -1 by norm_num,
        Real.rpow_neg_one]; norm_num
    rw [h01, h10, h22]; norm_num
  have hval : rhoRaw2y1 (taoDensity 2) 1 = 52 / 63 := by
    unfold rhoRaw2y1
    rw [hnum, hden]; norm_num
  exact ⟨hval, by rw [hval, rhoCrit_one]; norm_num⟩

/-! ### 4C. Exact Multiplicative Dirichlet Parseval on `(ℤ / 3^n ℤ)^×` (`[BC1]`, `[BD1]`) -/

/-- **Lifting-the-Exponent (LTE) Lemma for `2` mod `3^n`**:
for every `n ≥ 1`, `2^(2 * 3^(n - 1)) = 1 + 3^n * u` with `3 ∤ u`. -/
theorem two_pow_syrPeriod_lte {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : ℕ, ¬ (3 ∣ u) ∧ 2 ^ (2 * 3 ^ (n - 1)) = 1 + 3 ^ n * u := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact ⟨1, by decide, by decide⟩
    · obtain ⟨u, hu, heq⟩ := ih (by omega)
      have hpow_exp : 2 * 3 ^ (k + 1 + 1 - 1) = (2 * 3 ^ (k + 1 - 1)) * 3 := by
        simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      rw [hpow_exp, pow_mul, heq]
      have h3pow : 3 ^ (k + 1) * 3 ^ (k + 1) = 3 * 3 ^ (2 * (k + 1) - 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      refine ⟨u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * (k + 1) - 1) * u ^ 3, ?_, ?_⟩
      · intro h3
        have hd1 : 3 ∣ 3 ^ (k + 1) * u ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have hd2 : 3 ∣ 3 ^ (2 * (k + 1) - 1) * u ^ 3 :=
          dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have hd12 : 3 ∣ 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * (k + 1) - 1) * u ^ 3 := dvd_add hd1 hd2
        rw [add_assoc] at h3
        exact hu ((Nat.dvd_add_left hd12).mp h3)
      · calc (1 + 3 ^ (k + 1) * u) ^ 3
            = 1 + 3 * 3 ^ (k + 1) * u + 3 * (3 ^ (k + 1) * 3 ^ (k + 1)) * u ^ 2 +
                (3 ^ (k + 1) * (3 ^ (k + 1) * 3 ^ (k + 1))) * u ^ 3 := by ring
          _ = 1 + 3 * 3 ^ (k + 1) * u + 3 * (3 ^ (k + 1) * 3 ^ (k + 1)) * u ^ 2 +
                (3 ^ (k + 1) * (3 * 3 ^ (2 * (k + 1) - 1))) * u ^ 3 := by rw [h3pow]
          _ = 1 + 3 ^ (k + 2) * (u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * (k + 1) - 1) * u ^ 3) := by
                rw [pow_succ']; ring

/-- **Primitive Root Theorem (`2` generates `(ℤ / 3^n ℤ)^×`)**:
for every `n ≥ 1`, `t ↦ (2^t) % 3^n` is injective on `Fin (2 * 3^(n - 1))`. -/
theorem two_pow_mod_three_pow_inj {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun t : Fin (2 * 3 ^ (n - 1)) => 2 ^ t.val % 3 ^ n) := by
  have hP_pos : 0 < 2 * 3 ^ (n - 1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h3n_gt1 : 1 < 3 ^ n := by
    calc 1 < 3 ^ 1 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hP_mod : 2 ^ (2 * 3 ^ (n - 1)) % 3 ^ n = 1 := by
    obtain ⟨u, _, heq⟩ := two_pow_syrPeriod_lte hn
    rw [heq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3n_gt1]
  have hex : ∃ d : ℕ, 0 < d ∧ 2 ^ d % 3 ^ n = 1 := ⟨2 * 3 ^ (n - 1), hP_pos, hP_mod⟩
  set d₀ : ℕ := Nat.find hex
  have hd₀_pos : 0 < d₀ := (Nat.find_spec hex).1
  have hd₀_mod : 2 ^ d₀ % 3 ^ n = 1 := (Nat.find_spec hex).2
  have hd₀_dvd : ∀ m : ℕ, 2 ^ m % 3 ^ n = 1 → d₀ ∣ m := by
    intro m hm
    have hrem_mod : 2 ^ (m % d₀) % 3 ^ n = 1 := by
      have hdm : m = d₀ * (m / d₀) + m % d₀ := (Nat.div_add_mod m d₀).symm
      have hpow_q : 2 ^ (d₀ * (m / d₀)) % 3 ^ n = 1 := by
        rw [pow_mul, Nat.pow_mod, hd₀_mod, one_pow, Nat.mod_eq_of_lt h3n_gt1]
      calc 2 ^ (m % d₀) % 3 ^ n
          = (1 * (2 ^ (m % d₀) % 3 ^ n)) % 3 ^ n := by rw [one_mul, Nat.mod_mod]
        _ = ((2 ^ (d₀ * (m / d₀)) % 3 ^ n) * (2 ^ (m % d₀) % 3 ^ n)) % 3 ^ n := by rw [hpow_q]
        _ = (2 ^ (d₀ * (m / d₀)) * 2 ^ (m % d₀)) % 3 ^ n := (Nat.mul_mod _ _ _).symm
        _ = 2 ^ m % 3 ^ n := by rw [← pow_add, ← hdm]
        _ = 1 := hm
    have hr_lt : m % d₀ < d₀ := Nat.mod_lt m hd₀_pos
    have hr0 : m % d₀ = 0 := by
      by_contra hne
      exact Nat.find_min hex hr_lt ⟨Nat.pos_of_ne_zero hne, hrem_mod⟩
    exact Nat.dvd_of_mod_eq_zero hr0
  have hd₀_eq : d₀ = 2 * 3 ^ (n - 1) := by
    rcases hd₀_dvd (2 * 3 ^ (n - 1)) hP_mod with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0; simp only [Nat.pos_iff_ne_zero, not_not] at h0; rw [h0, mul_zero] at hk; omega
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk; exact hk.symm
    · have hp_prime : (Nat.minFac k).Prime := Nat.minFac_prime hk1
      have hp_dvd_k : Nat.minFac k ∣ k := Nat.minFac_dvd k
      have hp_dvd_P : Nat.minFac k ∣ 2 * 3 ^ (n - 1) :=
        dvd_trans hp_dvd_k ⟨d₀, by linarith only [hk]⟩
      have hp_cases : Nat.minFac k = 2 ∨ Nat.minFac k = 3 := by
        rcases hp_prime.dvd_mul.mp hp_dvd_P with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2
        · right
          exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp
            (hp_prime.dvd_of_dvd_pow h3)
      rcases hp_cases with hp2 | hp3
      · -- `2 ∣ k`, so `d₀ ∣ 3^(n - 1)`, impossible mod `3`!
        rw [hp2] at hp_dvd_k
        rcases hp_dvd_k with ⟨k', rfl⟩
        have hdvd3 : d₀ ∣ 3 ^ (n - 1) :=
          ⟨k', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith only [hk])⟩
        rcases hdvd3 with ⟨t, ht⟩
        have h1_mod3n : 2 ^ (3 ^ (n - 1)) % 3 ^ n = 1 := by
          rw [ht, pow_mul, Nat.pow_mod, hd₀_mod, one_pow, Nat.mod_eq_of_lt h3n_gt1]
        have h1_mod3 : 2 ^ (3 ^ (n - 1)) % 3 = 1 := by
          rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : n ≠ 0)), h1_mod3n]
        have hodd : ∀ m : ℕ, 2 ^ (3 ^ m) % 3 = 2 := by
          intro m
          have h3odd : 3 ^ m % 2 = 1 := by
            induction m with
            | zero => decide
            | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
          have hdm : 3 ^ m = 2 * (3 ^ m / 2) + 1 := by omega
          rw [hdm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        rw [hodd] at h1_mod3; omega
      · -- `3 ∣ k`, so `n ≥ 2` and `d₀ ∣ 2 * 3^(n - 2)`, contradicting LTE at `n - 1`!
        rw [hp3] at hp_dvd_k
        rcases hp_dvd_k with ⟨k', rfl⟩
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          rw [hn1] at hk; norm_num at hk
          have h32 : 3 ∣ 2 := ⟨d₀ * k', by linarith only [hk]⟩
          exact absurd h32 (by decide)
        have hpow_split : 2 * 3 ^ (n - 1) = 3 * (2 * 3 ^ (n - 2)) := by
          have : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        have hdvd_prev : d₀ ∣ 2 * 3 ^ (n - 2) :=
          ⟨k', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [← hpow_split]; linarith only [hk])⟩
        rcases hdvd_prev with ⟨t, ht⟩
        have h1_mod3n : 2 ^ (2 * 3 ^ (n - 2)) % 3 ^ n = 1 := by
          rw [ht, pow_mul, Nat.pow_mod, hd₀_mod, one_pow, Nat.mod_eq_of_lt h3n_gt1]
        obtain ⟨u, hu, heq⟩ := two_pow_syrPeriod_lte (n := n - 1) (by omega)
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hsub] at heq
        rw [heq] at h1_mod3n
        have h3n_dvd : 3 ^ n ∣ 3 ^ (n - 1) * u := by
          have hsub1 : (1 + 3 ^ (n - 1) * u) % 3 ^ n = 1 := h1_mod3n
          have : 3 ^ (n - 1) * u % 3 ^ n = 0 := by
            have h1 : (1 + 3 ^ (n - 1) * u % 3 ^ n) % 3 ^ n = 1 := by
              rw [Nat.add_mod_mod]; exact hsub1
            have hlt : 3 ^ (n - 1) * u % 3 ^ n < 3 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
            by_cases h0 : 3 ^ (n - 1) * u % 3 ^ n = 0
            · exact h0
            · have hle : 1 + 3 ^ (n - 1) * u % 3 ^ n ≤ 3 ^ n := by omega
              rcases lt_or_eq_of_le hle with hlt' | heq'
              · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
              · rw [heq', Nat.mod_self] at h1; omega
          exact Nat.dvd_of_mod_eq_zero this
        have hpow_n : 3 ^ n = 3 ^ (n - 1) * 3 := by rw [← pow_succ]; congr 1; omega
        rw [hpow_n] at h3n_dvd
        exact absurd ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).mp h3n_dvd) hu
  have hlt_contra : ∀ s t : Fin (2 * 3 ^ (n - 1)),
      2 ^ s.val % 3 ^ n = 2 ^ t.val % 3 ^ n → s.val < t.val → False := by
    intro s t hst hlt
    have hdiff_pos : 0 < t.val - s.val := by omega
    have hdiff_lt : t.val - s.val < 2 * 3 ^ (n - 1) := by have := t.isLt; omega
    have hcast : ((2 ^ s.val : ℕ) : ZMod (3 ^ n)) = ((2 ^ t.val : ℕ) : ZMod (3 ^ n)) := by
      rw [← ZMod.natCast_mod, hst, ZMod.natCast_mod]
    have hts : t.val = s.val + (t.val - s.val) := by omega
    rw [hts, pow_add, Nat.cast_mul] at hcast
    have hu : IsUnit ((2 ^ s.val : ℕ) : ZMod (3 ^ n)) :=
      (ZMod.isUnit_iff_coprime (2 ^ s.val) (3 ^ n)).mpr (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
    have h1Z : ((2 ^ (t.val - s.val) : ℕ) : ZMod (3 ^ n)) = ((1 : ℕ) : ZMod (3 ^ n)) := by
      have hmul : ((2 ^ s.val : ℕ) : ZMod (3 ^ n)) * 1 =
          ((2 ^ s.val : ℕ) : ZMod (3 ^ n)) * ((2 ^ (t.val - s.val) : ℕ) : ZMod (3 ^ n)) := by
        rw [mul_one]; exact hcast
      simpa using (hu.mul_left_cancel hmul).symm
    have hmod1 : 2 ^ (t.val - s.val) % 3 ^ n = 1 := by
      have hval := congrArg ZMod.val h1Z
      rw [ZMod.val_natCast, ZMod.val_cast_of_lt h3n_gt1] at hval
      exact hval
    have hdvd := hd₀_dvd (t.val - s.val) hmod1
    rw [hd₀_eq] at hdvd
    have hge := Nat.le_of_dvd hdiff_pos hdvd
    omega
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_contra s t hst hlt
  · exact hlt_contra t s hst.symm hgt

/-- Exact cardinality of the unit shell `{y : Fin (3^n) // y.val % 3 ≠ 2}` (`= 2 * 3^(n - 1)`). -/
private theorem card_unitShell {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {y : Fin (3 ^ n) // y.val % 3 ≠ 2} = 2 * 3 ^ (n - 1) := by
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ n := by rw [← pow_succ']; congr 1; omega
  let e : Fin (3 ^ (n - 1)) × Fin 2 ≃ {y : Fin (3 ^ n) // y.val % 3 ≠ 2} :=
    { toFun := fun p =>
        ⟨⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩, by
          change (3 * p.1.val + p.2.val) % 3 ≠ 2; have := p.2.isLt; omega⟩
      invFun := fun y =>
        (⟨y.1.val / 3, by have := y.1.isLt; omega⟩,
         ⟨y.1.val % 3, by have := y.2; omega⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val; have := r.isLt; omega
        · change (3 * q.val + r.val) % 3 = r.val; have := r.isLt; omega
      right_inv := fun ⟨y, hy⟩ => by apply Subtype.ext; apply Fin.ext; change 3 * (y.val / 3) + y.val % 3 = y.val; omega }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **Exact Unit-Shell Bijection (`[BC1]`, `[BD1]`)**:
`t ↦ (2^t - 1) mod 3^n` is a bijection `Fin (2 * 3^(n - 1)) ≃ {y : Fin (3^n) // y.val % 3 ≠ 2}`
conjugating cyclic shift `t ↦ t + 1` to `y ↦ (2 y + 1) mod 3^n`! -/
noncomputable def unitShellEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin (2 * 3 ^ (n - 1)) ≃ {y : Fin (3 ^ n) // y.val % 3 ≠ 2} :=
  Equiv.ofBijective
    (fun t : Fin (2 * 3 ^ (n - 1)) =>
      ⟨⟨(2 ^ t.val + 3 ^ n - 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩, by
        have h3dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
        have hge1 : 1 ≤ 2 ^ t.val := Nat.one_le_two_pow
        have hmod3 : ((2 ^ t.val + 3 ^ n - 1) % 3 ^ n) % 3 = (2 ^ t.val + 3 ^ n - 1) % 3 :=
          Nat.mod_mod_of_dvd _ h3dvd
        rw [hmod3]
        have hadd : 2 ^ t.val + 3 ^ n - 1 + 1 = 2 ^ t.val + 3 ^ n := by omega
        have hnot0 : 2 ^ t.val % 3 ≠ 0 := by
          intro h0
          have h32 : 3 ∣ 2 ^ t.val := Nat.dvd_of_mod_eq_zero h0
          have hcop : Nat.Coprime 3 (2 ^ t.val) := (by decide : Nat.Coprime 3 2).pow_right _
          exact absurd (Nat.dvd_gcd dvd_rfl h32) (by rw [hcop.gcd_eq_one]; decide)
        have h3n0 : 3 ^ n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
        omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s t hst => by
      have hval : (2 ^ s.val + 3 ^ n - 1) % 3 ^ n = (2 ^ t.val + 3 ^ n - 1) % 3 ^ n :=
        congrArg (fun x => x.1.val) hst
      have hs1 : 1 ≤ 2 ^ s.val := Nat.one_le_two_pow
      have ht1 : 1 ≤ 2 ^ t.val := Nat.one_le_two_pow
      have hpow_eq : 2 ^ s.val % 3 ^ n = 2 ^ t.val % 3 ^ n := by
        have h1 : ((2 ^ s.val + 3 ^ n - 1) + 1) % 3 ^ n = ((2 ^ t.val + 3 ^ n - 1) + 1) % 3 ^ n := by
          rw [Nat.add_mod, hval, ← Nat.add_mod]
        have h2 : 2 ^ s.val + 3 ^ n - 1 + 1 = 2 ^ s.val + 3 ^ n := by omega
        have h3 : 2 ^ t.val + 3 ^ n - 1 + 1 = 2 ^ t.val + 3 ^ n := by omega
        rw [h2, h3, Nat.add_mod_right, Nat.add_mod_right] at h1
        exact h1
      exact two_pow_mod_three_pow_inj hn hpow_eq,
      by rw [Fintype.card_fin, card_unitShell hn]⟩)

/-- **Exact Shift Conjugacy on the Unit Shell**:
`shift2Add1Equiv n (unitShellEquiv hn t) = unitShellEquiv hn ((t + 1) mod φ(3^n))`! -/
theorem shift2Add1_unitShellEquiv {n : ℕ} (hn : 1 ≤ n) (t : Fin (2 * 3 ^ (n - 1))) :
    shift2Add1Equiv n (unitShellEquiv hn t).1 =
      (unitShellEquiv hn ⟨(t.val + 1) % (2 * 3 ^ (n - 1)),
        Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩).1 := by
  apply Fin.ext
  rw [shift2Add1Equiv_val]
  change (2 * ((2 ^ t.val + 3 ^ n - 1) % 3 ^ n) + 1) % 3 ^ n =
    (2 ^ ((t.val + 1) % (2 * 3 ^ (n - 1))) + 3 ^ n - 1) % 3 ^ n
  have h1 : (2 * ((2 ^ t.val + 3 ^ n - 1) % 3 ^ n) + 1) % 3 ^ n =
      (2 ^ (t.val + 1) + 3 ^ n - 1) % 3 ^ n := by
    have hge1 : 1 ≤ 2 ^ t.val := Nat.one_le_two_pow
    have hge2 : 1 ≤ 2 ^ (t.val + 1) := Nat.one_le_two_pow
    have h2 : (2 * ((2 ^ t.val + 3 ^ n - 1) % 3 ^ n) + 1) % 3 ^ n =
        (2 * (2 ^ t.val + 3 ^ n - 1) + 1) % 3 ^ n := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [h2]
    have hrew : 2 * (2 ^ t.val + 3 ^ n - 1) + 1 = (2 ^ (t.val + 1) + 3 ^ n - 1) + 3 ^ n := by
      rw [pow_succ']; omega
    rw [hrew, Nat.add_mod_right]
  rw [h1]
  have hP_pos : 0 < 2 * 3 ^ (n - 1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  by_cases hlt : t.val + 1 < 2 * 3 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : t.val + 1 = 2 * 3 ^ (n - 1) := by have := t.isLt; omega
    rw [heq, Nat.mod_self, pow_zero]
    obtain ⟨u, _, hu⟩ := two_pow_syrPeriod_lte hn
    rw [hu]
    have hrew : 1 + 3 ^ n * u + 3 ^ n - 1 = 3 ^ n * (u + 1) := by ring_nf; omega
    have hrew0 : 1 + 3 ^ n - 1 = 3 ^ n := by omega
    rw [hrew, hrew0, Nat.mul_mod_right, Nat.mod_self]

/-- Additive character `e_P(k) := exp(2πi k / P)` on `Fin P`. -/
noncomputable def expModP (P : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ))

/-- Normalized multiplicative Dirichlet DFT on `Fin P` (`P = 2 * 3^(n - 1)`):
`Ĝ(m) := (1 / P) * ∑_{t : Fin P} G(t) * exp(2πi m t / P)`. -/
noncomputable def dirichletDft (P : ℕ) (G : Fin P → ℝ) (m : Fin P) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ t : Fin P, (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))

private theorem expModP_add (P : ℕ) (a b : ℤ) :
    expModP P (a + b) = expModP P a * expModP P b := by
  unfold expModP
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem expModP_conj (P : ℕ) (k : ℤ) :
    starRingEnd ℂ (expModP P k) = expModP P (-k) := by
  unfold expModP
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private theorem expModP_orth {P : ℕ} (hP : 0 < P) (k : ℤ) :
    ∑ m : Fin P, expModP P ((m.val : ℤ) * k) = if (P : ℤ) ∣ k then (P : ℂ) else 0 := by
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hP)
  have hpow : ∀ m : Fin P, expModP P ((m.val : ℤ) * k) = (expModP P k) ^ m.val := by
    intro m; unfold expModP; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hdvd : (P : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have h1 : expModP P ((P : ℤ) * q) = 1 := by
      unfold expModP
      have harg : 2 * Real.pi * Complex.I * (((P : ℤ) * q : ℤ) : ℂ) / (P : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hP_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    set z := expModP P k
    have hz_ne1 : z ≠ 1 := by
      intro h1
      rw [show z = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : (k : ℂ) / (P : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (P : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := mul_comm _ _
      have hknC : (k : ℂ) = ((P : ℤ) * n : ℤ) := by
        have h := (div_eq_iff hP_ne).mp hdiv
        push_cast; rw [mul_comm]; exact h
      have hkn : k = (P : ℤ) * n := Int.cast_injective hknC
      exact hdvd ⟨n, hkn⟩
    have hzP : z ^ P = 1 := by
      dsimp only [z, expModP]
      rw [← Complex.exp_nat_mul]
      have harg : (P : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hP_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (z - 1) * ∑ m : Fin P, z ^ m.val = z ^ P - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => z ^ m) P, mul_comm]
      exact geom_sum_mul z P
    rw [hzP, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne1)

/-- **Exact Parseval Identity on `Fin P`**:
`∑ m : Fin P, ‖dirichletDft P G m‖^2 = (1 / P) * ∑ t : Fin P, (G t)^2`. -/
theorem dirichletDft_parseval {P : ℕ} (hP : 0 < P) (G : Fin P → ℝ) :
    ∑ m : Fin P, ‖dirichletDft P G m‖ ^ 2 = (1 / (P : ℝ)) * ∑ t : Fin P, (G t) ^ 2 := by
  have hC : ((∑ m : Fin P, ‖dirichletDft P G m‖ ^ 2 : ℝ) : ℂ) =
      (((1 / (P : ℝ)) * ∑ t : Fin P, (G t) ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ m : Fin P, ((‖dirichletDft P G m‖ ^ 2 : ℝ) : ℂ) =
        dirichletDft P G m * starRingEnd ℂ (dirichletDft P G m) := fun m => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    have hexp : ∑ m : Fin P, dirichletDft P G m * starRingEnd ℂ (dirichletDft P G m) =
        (((P : ℂ))⁻¹ * ((P : ℂ))⁻¹) * ∑ t : Fin P, ∑ s : Fin P,
          ((G t : ℂ) * (G s : ℂ)) * ∑ m : Fin P, expModP P ((m.val : ℤ) * ((t.val : ℤ) - (s.val : ℤ))) := by
      have hterm : ∀ m : Fin P,
          dirichletDft P G m * starRingEnd ℂ (dirichletDft P G m) =
            (((P : ℂ))⁻¹ * ((P : ℂ))⁻¹) * ∑ t : Fin P, ∑ s : Fin P,
              ((G t : ℂ) * (G s : ℂ)) * expModP P ((m.val : ℤ) * ((t.val : ℤ) - (s.val : ℤ))) := by
        intro m
        unfold dirichletDft
        rw [map_mul, map_inv₀, map_natCast, map_sum]
        have hconj_s : ∀ s : Fin P,
            starRingEnd ℂ ((G s : ℂ) * expModP P ((m.val : ℤ) * (s.val : ℤ))) =
              (G s : ℂ) * expModP P (-((m.val : ℤ) * (s.val : ℤ))) := fun s => by
          rw [map_mul, Complex.conj_ofReal, expModP_conj]
        simp_rw [hconj_s]
        have hprod : (∑ t : Fin P, (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))) *
            (∑ s : Fin P, (G s : ℂ) * expModP P (-((m.val : ℤ) * (s.val : ℤ)))) =
            ∑ t : Fin P, ∑ s : Fin P,
              ((G t : ℂ) * (G s : ℂ)) * expModP P ((m.val : ℤ) * ((t.val : ℤ) - (s.val : ℤ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hmul_e : expModP P ((m.val : ℤ) * (t.val : ℤ)) * expModP P (-((m.val : ℤ) * (s.val : ℤ))) =
              expModP P ((m.val : ℤ) * ((t.val : ℤ) - (s.val : ℤ))) := by
            rw [← expModP_add]; congr 1; ring
          calc (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ)) *
                ((G s : ℂ) * expModP P (-((m.val : ℤ) * (s.val : ℤ))))
              = ((G t : ℂ) * (G s : ℂ)) *
                  (expModP P ((m.val : ℤ) * (t.val : ℤ)) * expModP P (-((m.val : ℤ) * (s.val : ℤ)))) := by ring
            _ = _ := by rw [hmul_e]
        rw [show ((P : ℂ))⁻¹ * (∑ t : Fin P, (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))) *
              (((P : ℂ))⁻¹ * ∑ s : Fin P, (G s : ℂ) * expModP P (-((m.val : ℤ) * (s.val : ℤ)))) =
            (((P : ℂ))⁻¹ * ((P : ℂ))⁻¹) *
              ((∑ t : Fin P, (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))) *
               (∑ s : Fin P, (G s : ℂ) * expModP P (-((m.val : ℤ) * (s.val : ℤ))))) by ring, hprod]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    rw [hexp]
    have hdiag : ∀ t : Fin P, ∑ s : Fin P,
        ((G t : ℂ) * (G s : ℂ)) * ∑ m : Fin P, expModP P ((m.val : ℤ) * ((t.val : ℤ) - (s.val : ℤ))) =
        ((G t : ℂ) * (G t : ℂ)) * (P : ℂ) := by
      intro t
      rw [Finset.sum_eq_single t]
      · have h0 : expModP P 0 = 1 := by unfold expModP; simp
        simp [h0]
      · intro s _ hst
        rw [expModP_orth hP]
        have hndvd : ¬ ((P : ℤ) ∣ (t.val : ℤ) - (s.val : ℤ)) := by
          intro hd
          rcases hd with ⟨q, hq⟩
          have htlt : (t.val : ℤ) < P := Int.ofNat_lt.mpr t.isLt
          have hslt : (s.val : ℤ) < P := Int.ofNat_lt.mpr s.isLt
          have hq0 : q = 0 := by nlinarith only [hq, htlt, hslt, Int.natCast_nonneg t.val, Int.natCast_nonneg s.val]
          rw [hq0, mul_zero] at hq
          exact hst (Fin.ext (by omega)).symm
        simp [hndvd]
      · intro h; exact absurd (Finset.mem_univ t) h
    simp_rw [hdiag, ← Finset.sum_mul]
    have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hP)
    push_cast
    simp_rw [sq]
    field_simp [hPne]
  exact Complex.ofReal_injective hC

/-- **Exact Multiplicative Dirichlet Parseval Identity on the Unit Shell `(ℤ / 3^n ℤ)^×`**:
for `P = 2 * 3^(n - 1)` and ANY real observable `G : Fin P → ℝ`, letting `T(t) = (t + 1) mod P`:
`(1 / P) * ∑ t, (G t - G (T t))^2 = 4 * ∑ m : Fin P, sin^2(π m / P) * ‖dirichletDft P G m‖^2`!
Applying this to `G(t) = f(unitShellEquiv hn t)^(-q / 2)` expresses the unit-shell Dirichlet gap
`1 - ρ_{⊥, 01}(f, q)` directly as a weighted `sin^2(π m / φ(3^n))` Dirichlet-character average! -/
theorem dirichlet_parseval_shift_diff {P : ℕ} (hP : 0 < P) (G : Fin P → ℝ) :
    (1 / (P : ℝ)) * ∑ t : Fin P, (G t - G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩) ^ 2 =
      4 * ∑ m : Fin P, (Real.sin (Real.pi * (m.val : ℝ) / (P : ℝ))) ^ 2 *
        ‖dirichletDft P G m‖ ^ 2 := by
  let D : Fin P → ℝ := fun t => G t - G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩
  rw [← dirichletDft_parseval hP D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdft_shift : dirichletDft P (fun t => G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩) m =
      expModP P (-(m.val : ℤ)) * dirichletDft P G m := by
    let eShift : Fin P ≃ Fin P :=
      { toFun := fun t => ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩
        invFun := fun t => ⟨(t.val + P - 1) % P, Nat.mod_lt _ hP⟩
        left_inv := fun t => by
          apply Fin.ext; dsimp only
          by_cases hlt : t.val + 1 < P
          · rw [Nat.mod_eq_of_lt hlt, show t.val + 1 + P - 1 = t.val + P by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          · have heq : t.val + 1 = P := by have := t.isLt; omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : P - 1 < P)]; omega
        right_inv := fun t => by
          apply Fin.ext; dsimp only
          by_cases h0 : t.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : P - 1 < P),
              show P - 1 + 1 = P by omega, Nat.mod_self]
          · have htm1 : t.val - 1 < P := by have := t.isLt; omega
            rw [show t.val + P - 1 = (t.val - 1) + P by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt htm1, show t.val - 1 + 1 = t.val by omega,
              Nat.mod_eq_of_lt t.isLt] }
    unfold dirichletDft
    have hreidx : ∑ t : Fin P, (G (eShift t) : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ)) =
        expModP P (-(m.val : ℤ)) * ∑ u : Fin P, (G u : ℂ) * expModP P ((m.val : ℤ) * (u.val : ℤ)) := by
      rw [Finset.mul_sum]
      conv_rhs => rw [← Equiv.sum_comp eShift]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he_mod : expModP P (-(m.val : ℤ)) * expModP P ((m.val : ℤ) * ((eShift t).val : ℤ)) =
          expModP P ((m.val : ℤ) * (t.val : ℤ)) := by
        rw [← expModP_add]
        have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hP)
        have hdiff_dvd : (P : ℤ) ∣ (-(m.val : ℤ) + (m.val : ℤ) * ((eShift t).val : ℤ)) -
            (m.val : ℤ) * (t.val : ℤ) := by
          have hmod_rel : ((eShift t).val : ℤ) = ((t.val + 1 : ℕ) : ℤ) - (P : ℤ) * (((t.val + 1) / P : ℕ) : ℤ) := by
            have := Nat.div_add_mod (t.val + 1) P
            change (((t.val + 1) % P : ℕ) : ℤ) = _
            omega
          refine ⟨-((m.val : ℤ) * (((t.val + 1) / P : ℕ) : ℤ)), ?_⟩
          rw [hmod_rel]; push_cast; ring
        rcases hdiff_dvd with ⟨q, hq⟩
        have hsum_eq : -(m.val : ℤ) + (m.val : ℤ) * ((eShift t).val : ℤ) =
            (m.val : ℤ) * (t.val : ℤ) + (P : ℤ) * q := by linarith only [hq]
        rw [hsum_eq, expModP_add]
        have h1 : expModP P ((P : ℤ) * q) = 1 := by
          unfold expModP
          have harg : 2 * Real.pi * Complex.I * (((P : ℤ) * q : ℤ) : ℂ) / (P : ℂ) =
              (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hPne]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [h1, mul_one]
      calc (G (eShift t) : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))
          = (G (eShift t) : ℂ) * (expModP P (-(m.val : ℤ)) * expModP P ((m.val : ℤ) * ((eShift t).val : ℤ))) := by
              rw [he_mod]
        _ = expModP P (-(m.val : ℤ)) * ((G (eShift t) : ℂ) * expModP P ((m.val : ℤ) * ((eShift t).val : ℤ))) := by
              ring
    change ((P : ℂ))⁻¹ * ∑ t : Fin P, (G (eShift t) : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ)) = _
    rw [hreidx]; ring
  have hdft_D : dirichletDft P D m = (1 - expModP P (-(m.val : ℤ))) * dirichletDft P G m := by
    have hsub : dirichletDft P D m =
        dirichletDft P G m - dirichletDft P (fun t => G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩) m := by
      unfold dirichletDft D
      have hsum : ∑ t : Fin P, ((G t - G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩ : ℝ) : ℂ) *
            expModP P ((m.val : ℤ) * (t.val : ℤ)) =
          (∑ t : Fin P, (G t : ℂ) * expModP P ((m.val : ℤ) * (t.val : ℤ))) -
          (∑ t : Fin P, (G ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩ : ℂ) *
            expModP P ((m.val : ℤ) * (t.val : ℤ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      rw [hsum]; ring
    rw [hsub, hdft_shift]; ring
  have hnorm_fac : ‖1 - expModP P (-(m.val : ℤ))‖ ^ 2 =
      4 * (Real.sin (Real.pi * (m.val : ℝ) / (P : ℝ))) ^ 2 := by
    set θ : ℝ := 2 * Real.pi * (m.val : ℝ) / (P : ℝ)
    have hexp_eq : expModP P (-(m.val : ℤ)) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
      unfold expModP; dsimp only [θ]; push_cast; congr 1; ring
    rw [hexp_eq, Complex.exp_mul_I]
    have hrew : (1 : ℂ) - (Complex.cos (-(θ : ℝ) : ℂ) + Complex.sin (-(θ : ℝ) : ℂ) * Complex.I) =
        ((1 - Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hrew, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hhalf : θ = 2 * (Real.pi * (m.val : ℝ) / (P : ℝ)) := by dsimp only [θ]; ring
    have htrig := Real.sin_sq_add_cos_sq θ
    have hcos2 := Real.cos_two_mul (Real.pi * (m.val : ℝ) / (P : ℝ))
    have htrig_half := Real.sin_sq_add_cos_sq (Real.pi * (m.val : ℝ) / (P : ℝ))
    rw [← hhalf] at hcos2
    nlinarith only [htrig, hcos2, htrig_half]
  rw [hdft_D, norm_mul, mul_pow, hnorm_fac]; ring

/-! ### 4D. Exact `y mod 3`-Split Upgrade on Stripped `r = R f` (`[BC1]`, `[BD1]`) -/

/-- Exact `y ≡ 0 (mod 3)` cross-correlation coefficient `(1 / 3) * (7 / 6)^q * (2 / 9)`. -/
noncomputable def splitC0Cross (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (7 / 6 : ℝ) ^ q * (2 / 9 : ℝ)

/-- Exact `y ≡ 1 (mod 3)` cross-correlation coefficient `(1 / 3) * (7 / 4)^q * (2 / 3)`. -/
noncomputable def splitC1Cross (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (7 / 4 : ℝ) ^ q * (2 / 3 : ℝ)

/-- Exact `{0, 1} mod 3` diagonal renewal coefficient
`A_diag(q) := (1 / 3) * ((7 / 6)^q * (7 / 9) + (7 / 4)^q * (1 / 3))`. -/
noncomputable def splitADiag (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((7 / 6 : ℝ) ^ q * (7 / 9 : ℝ) + (7 / 4 : ℝ) ^ q * (1 / 3 : ℝ))

/-- Exact `{0, 1} mod 3` total cross-correlation coefficient `A_cross(q) := c_0(q) + c_1(q)`. -/
noncomputable def splitACross (q : ℝ) : ℝ :=
  splitC0Cross q + splitC1Cross q

/-- Exact `y mod 3`-split critical threshold `ρ_crit^(r)(q) := (1 - A_diag(q) - w_2(q)) / A_cross(q)`. -/
noncomputable def rhoCritSplit (q : ℝ) : ℝ :=
  (1 - splitADiag q - taoW2 q) / splitACross q

theorem splitC0Cross_pos (q : ℝ) : 0 < splitC0Cross q := by unfold splitC0Cross; positivity
theorem splitC1Cross_pos (q : ℝ) : 0 < splitC1Cross q := by unfold splitC1Cross; positivity
theorem splitADiag_pos (q : ℝ) : 0 < splitADiag q := by unfold splitADiag; positivity
theorem splitACross_pos (q : ℝ) : 0 < splitACross q := add_pos (splitC0Cross_pos q) (splitC1Cross_pos q)

theorem splitADiag_one : splitADiag 1 = 161 / 324 := by unfold splitADiag; norm_num
theorem splitACross_one : splitACross 1 = 77 / 162 := by
  unfold splitACross splitC0Cross splitC1Cross; norm_num

/-- **Exact `q = 1` Stripped-`r` Critical Threshold (`[BC1]`, `[BD1]`)**:
`ρ_crit^(r)(1) = 1037 / 1694 > 61 / 100` (nearly DOUBLE the unsplit `239 / 770 ≈ 0.310`)! -/
theorem rhoCritSplit_one :
    rhoCritSplit 1 = 1037 / 1694 ∧ (61 / 100 : ℝ) < rhoCritSplit 1 := by
  have hval : rhoCritSplit 1 = 1037 / 1694 := by
    unfold rhoCritSplit; rw [splitADiag_one, splitACross_one, taoW2_one]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

theorem splitADiag_two : splitADiag 2 = 2695 / 3888 := by unfold splitADiag; norm_num
theorem splitACross_two : splitACross 2 = 1519 / 1944 := by
  unfold splitACross splitC0Cross splitC1Cross; norm_num

/-- **Exact `q = 2` Stripped-`r` Critical Threshold (`[BD1]`)**:
`ρ_crit^(r)(2) = 80849 / 367598 > 21 / 100` (positive even at `q = 2` where unsplit fails)! -/
theorem rhoCritSplit_two :
    rhoCritSplit 2 = 80849 / 367598 ∧ (21 / 100 : ℝ) < rhoCritSplit 2 := by
  have hval : rhoCritSplit 2 = 80849 / 367598 := by
    unfold rhoCritSplit taoW2; rw [splitADiag_two, splitACross_two]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Residue-class cross-correlation `E_c[r(y)^(-q / 2) · r(2y + 1)^(-q / 2)]`. -/
noncomputable def crossMod3 {n : ℕ} (c : Fin 3) (r : Fin (3 ^ (n + 1)) → ℝ) (q : ℝ) : ℝ :=
  avgMod3 c (fun y => halfNegPow r q y * halfNegPow r q (shift2Add1Equiv (n + 1) y))

/-- Weighted `{0, 1} mod 3` unit-shell autocorrelation on stripped `r`:
`ρ_{raw, 01}^{wt}(r, q) := (c_0(q) · I_0(r, q) + c_1(q) · I_1(r, q)) / (A_cross(q) · E_0[r^(-q)])`. -/
noncomputable def rhoRawSplit01 {n : ℕ} (r : Fin (3 ^ (n + 1)) → ℝ) (q : ℝ) : ℝ :=
  (splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q) /
    (splitACross q * avgMod3 0 (fun y => (r y) ^ (-q)))

/-- `y ≡ 2 (mod 3)` channel raw autocorrelation on `r`:
`ρ_{raw, 2}(r, q) := I_2(r, q) / E_2[r^(-q)]`. -/
noncomputable def rhoRawMod3_2 {n : ℕ} (r : Fin (3 ^ (n + 1)) → ℝ) (q : ℝ) : ℝ :=
  crossMod3 2 r q / avgMod3 2 (fun y => (r y) ^ (-q))

private theorem shift2Add1_mod3_zero {n : ℕ} (q : Fin (3 ^ n)) :
    shift2Add1Equiv (n + 1) ⟨3 * q.val + (0 : Fin 3).val, three_mul_add_lt q 0⟩ =
      ⟨3 * ((2 * q.val) % 3 ^ n) + (1 : Fin 3).val,
        three_mul_add_lt ⟨(2 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 1⟩ := by
  apply Fin.ext
  rw [shift2Add1Equiv_val]
  change (2 * (3 * q.val + (0 : Fin 3).val) + 1) % 3 ^ (n + 1) =
    3 * ((2 * q.val) % 3 ^ n) + (1 : Fin 3).val
  rw [pow_succ', show 2 * (3 * q.val + (0 : Fin 3).val) + 1 = 3 * (2 * q.val) + 1 by
    simp only [Fin.val_zero]; ring, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

private theorem shift2Add1_mod3_one {n : ℕ} (q : Fin (3 ^ n)) :
    shift2Add1Equiv (n + 1) ⟨3 * q.val + (1 : Fin 3).val, three_mul_add_lt q 1⟩ =
      ⟨3 * ((2 * q.val + 1) % 3 ^ n) + (0 : Fin 3).val,
        three_mul_add_lt ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 0⟩ := by
  apply Fin.ext
  rw [shift2Add1Equiv_val]
  change (2 * (3 * q.val + (1 : Fin 3).val) + 1) % 3 ^ (n + 1) =
    3 * ((2 * q.val + 1) % 3 ^ n) + (0 : Fin 3).val
  rw [pow_succ', show 2 * (3 * q.val + (1 : Fin 3).val) + 1 = 3 * (2 * q.val + 1) + 0 by
    simp only [Fin.val_one]; ring, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

private theorem shift2Add1_mod3_two {n : ℕ} (q : Fin (3 ^ n)) :
    shift2Add1Equiv (n + 1) ⟨3 * q.val + (2 : Fin 3).val, three_mul_add_lt q 2⟩ =
      ⟨3 * ((2 * q.val + 1) % 3 ^ n) + (2 : Fin 3).val,
        three_mul_add_lt ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 2⟩ := by
  apply Fin.ext
  rw [shift2Add1Equiv_val]
  change (2 * (3 * q.val + (2 : Fin 3).val) + 1) % 3 ^ (n + 1) =
    3 * ((2 * q.val + 1) % 3 ^ n) + (2 : Fin 3).val
  rw [pow_succ', show 2 * (3 * q.val + (2 : Fin 3).val) + 1 = 3 * (2 * q.val + 1) + 2 by
    simp only [Fin.val_two]; ring, three_mul_add_mod (Nat.pow_pos (by decide)) (by decide)]
  rfl

/-- Exact bridge between the unit-shell multiplicative Dirichlet bijection `unitShellEquiv` and
the mod-3 cross-correlations:
`(1 / (2 · 3^n)) · ∑_{t : Fin (2 · 3^n)} G(t) · G((t + 1) mod 2·3^n) = (I_0(r, q) + I_1(r, q)) / 2`. -/
theorem unitShell_shift_avg_eq_half_cross01 {n : ℕ} (r : Fin (3 ^ (n + 1)) → ℝ) (q : ℝ) :
    let P := 2 * 3 ^ n
    let G : Fin P → ℝ := fun t => halfNegPow r q (unitShellEquiv (by omega : 1 ≤ n + 1) t).1
    (1 / (P : ℝ)) * ∑ t : Fin P, G t * G ⟨(t.val + 1) % P, Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩ =
      (crossMod3 0 r q + crossMod3 1 r q) / 2 := by
  intro P G
  let H : Fin (3 ^ (n + 1)) → ℝ := fun y => halfNegPow r q y * halfNegPow r q (shift2Add1Equiv (n + 1) y)
  have hG_eq : ∀ t : Fin P,
      G t * G ⟨(t.val + 1) % P, Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩ =
        H (unitShellEquiv (by omega : 1 ≤ n + 1) t).1 := by
    intro t
    dsimp only [G, H]
    congr 2
    exact (shift2Add1_unitShellEquiv (by omega : 1 ≤ n + 1) t).symm
  simp_rw [hG_eq]
  have hsum_u := Equiv.sum_comp (unitShellEquiv (by omega : 1 ≤ n + 1))
    (fun y : {y : Fin (3 ^ (n + 1)) // y.val % 3 ≠ 2} => H y.1)
  change (1 / (P : ℝ)) * (∑ x : Fin (2 * 3 ^ (n + 1 - 1)), H (unitShellEquiv (by omega : 1 ≤ n + 1) x).1) = _
  rw [hsum_u]
  let e01 : Fin (3 ^ n) × Fin 2 ≃ {y : Fin (3 ^ (n + 1)) // y.val % 3 ≠ 2} :=
    { toFun := fun p =>
        ⟨⟨3 * p.1.val + p.2.val, by
            rw [pow_succ']; have := p.1.isLt; have := p.2.isLt; omega⟩,
         by change (3 * p.1.val + p.2.val) % 3 ≠ 2; have := p.2.isLt; omega⟩
      invFun := fun y =>
        (⟨y.1.val / 3, by
            have hy : y.1.val < 3 * 3 ^ n := by rw [← pow_succ']; exact y.1.isLt
            omega⟩,
         ⟨y.1.val % 3, by have := y.2; omega⟩)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * a.val + b.val) / 3 = a.val; have := b.isLt; omega
        · change (3 * a.val + b.val) % 3 = b.val; have := b.isLt; omega
      right_inv := fun ⟨y, _⟩ => by
        apply Subtype.ext; apply Fin.ext; change 3 * (y.val / 3) + y.val % 3 = y.val; omega }
  rw [← Equiv.sum_comp e01, Fintype.sum_prod_type]
  have hfin2 : ∀ a : Fin (3 ^ n), ∑ b : Fin 2, H (e01 (a, b)).1 =
      H ⟨3 * a.val + (0 : Fin 3).val, three_mul_add_lt a 0⟩ +
      H ⟨3 * a.val + (1 : Fin 3).val, three_mul_add_lt a 1⟩ := fun a => by
    rw [Fin.sum_univ_two]; rfl
  simp_rw [hfin2, Finset.sum_add_distrib]
  unfold crossMod3 avgMod3 taoHaarAvg
  have hPR : (P : ℝ) = 2 * ((3 ^ n : ℕ) : ℝ) := by dsimp only [P]; push_cast; ring
  rw [hPR]; ring

/-- Universal Cauchy–Schwarz / AM-GM upper bound `ρ_{raw, 2}(r, q) ≤ 1` for EVERY `r > 0`. -/
theorem rhoRawMod3_2_le_one {n : ℕ} {r : Fin (3 ^ (n + 1)) → ℝ}
    (hr : ∀ i, 0 < r i) (q : ℝ) :
    rhoRawMod3_2 r q ≤ 1 := by
  have hE2_pos : 0 < avgMod3 2 (fun y => (r y) ^ (-q)) := by
    unfold avgMod3 taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hr _) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  unfold rhoRawMod3_2
  rw [div_le_one hE2_pos]
  unfold crossMod3 avgMod3 taoHaarAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpt : ∀ x : Fin (3 ^ n),
      halfNegPow r q ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩ *
        halfNegPow r q (shift2Add1Equiv (n + 1) ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ≤
      (1 / 2 : ℝ) * (r ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ^ (-q) +
      (1 / 2 : ℝ) * (r ⟨3 * (shift2Add1Equiv n x).val + (2 : Fin 3).val,
        three_mul_add_lt (shift2Add1Equiv n x) 2⟩) ^ (-q) := by
    intro x
    rw [shift2Add1_mod3_two x]
    set a := halfNegPow r q ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩
    set b := halfNegPow r q ⟨3 * ((2 * x.val + 1) % 3 ^ n) + (2 : Fin 3).val,
      three_mul_add_lt ⟨(2 * x.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ 2⟩
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have ha2 : a ^ 2 = (r ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ^ (-q) :=
      halfNegPow_sq hr q _
    have hb2 : b ^ 2 = (r ⟨3 * (shift2Add1Equiv n x).val + (2 : Fin 3).val,
        three_mul_add_lt (shift2Add1Equiv n x) 2⟩) ^ (-q) := by
      rw [halfNegPow_sq hr q _]; congr 2
    nlinarith only [hsq, ha2, hb2]
  have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have hbij : ∑ x : Fin (3 ^ n),
      (r ⟨3 * (shift2Add1Equiv n x).val + (2 : Fin 3).val,
        three_mul_add_lt (shift2Add1Equiv n x) 2⟩) ^ (-q) =
      ∑ y : Fin (3 ^ n), (r ⟨3 * y.val + (2 : Fin 3).val, three_mul_add_lt y 2⟩) ^ (-q) :=
    Equiv.sum_comp (shift2Add1Equiv n)
      (fun y => (r ⟨3 * y.val + (2 : Fin 3).val, three_mul_add_lt y 2⟩) ^ (-q))
  rw [hbij] at hle
  linarith only [hle]

/-- **Exact `y mod 3`-Split Mixing Bound on `h = K_2 f = h_2 · R f` (`[BC1]`, `[BD1]`)**:
for EVERY `f : Fin (3^n) → ℝ` with `f > 0` and EVERY `q > 0`, letting `h := K_2 f` and `r := R f`:
`E[M_0(h)^(-q)] ≤ (A_diag(q) + A_cross(q) · ρ_{raw, 01}^{wt}(r, q)) · E_0[r^(-q)]
                 + w_2(q) · (1 / 3 + (2 / 3) · ρ_{raw, 2}(r, q)) · E_2[r^(-q)]`! -/
theorem taoMix0_mod3_split_rpow_neg_le {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    let h := taoK2Step f
    let r := taoRenewalOp f
    taoHaarAvg (fun y => (taoMix0 h y) ^ (-q)) ≤
      (splitADiag q + splitACross q * rhoRawSplit01 r q) * avgMod3 0 (fun i => (r i) ^ (-q)) +
      taoW2 q * (1 / 3 + (2 / 3) * rhoRawMod3_2 r q) * avgMod3 2 (fun i => (r i) ^ (-q)) := by
  intro h r
  have hr : ∀ i, 0 < r i := taoRenewalOp_pos hf
  have hinv : ∀ a b : ℝ, 0 < a → 0 < b → (a / b) ^ (-q) = (b / a) ^ q := by
    intro a b ha hb
    rw [Real.rpow_neg (div_nonneg (le_of_lt ha) (le_of_lt hb)),
      ← Real.inv_rpow (div_nonneg (le_of_lt ha) (le_of_lt hb)), inv_div]
  have hw0 : ∀ x : Fin (3 ^ n), h2Weight (3 * x.val + (0 : Fin 3).val) = 8 / 7 := fun x => by
    unfold h2Weight
    have : (3 * x.val + (0 : Fin 3).val) % 3 = 0 := by simp only [Fin.val_zero]; omega
    simp only [this, ↓reduceIte]
  have hw1 : ∀ x : Fin (3 ^ n), h2Weight (3 * x.val + (1 : Fin 3).val) = 2 / 7 := fun x => by
    unfold h2Weight
    have : (3 * x.val + (1 : Fin 3).val) % 3 = 1 := by simp only [Fin.val_one]; omega
    simp only [this, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  have hw2 : ∀ x : Fin (3 ^ n), h2Weight (3 * x.val + (2 : Fin 3).val) = 11 / 7 := fun x => by
    unfold h2Weight
    have : (3 * x.val + (2 : Fin 3).val) % 3 = 2 := by simp only [Fin.val_two]; omega
    simp only [this, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  -- Shell `y ≡ 0 (mod 3)`: `(6 / 7) * ((8 / 9) r(y) + (1 / 9) r(T y))`
  have hshell0 : avgMod3 0 (fun y => (taoMix0 h y) ^ (-q)) ≤
      (7 / 6 : ℝ) ^ q * ((7 / 9 : ℝ) * avgMod3 0 (fun i => (r i) ^ (-q)) +
        (2 / 9 : ℝ) * crossMod3 0 r q) := by
    unfold crossMod3 avgMod3 taoHaarAvg
    have hpt : ∀ x : Fin (3 ^ n),
        (taoMix0 h ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩) ^ (-q) ≤
          (7 / 6 : ℝ) ^ q *
            ((7 / 9 : ℝ) * (r ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩) ^ (-q) +
             (2 / 9 : ℝ) * (halfNegPow r q ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩ *
               halfNegPow r q (shift2Add1Equiv (n + 1) ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩))) := by
      intro x
      set i0 : Fin (3 ^ (n + 1)) := ⟨3 * x.val + (0 : Fin 3).val, three_mul_add_lt x 0⟩
      set i1 : Fin (3 ^ (n + 1)) := shift2Add1Equiv (n + 1) i0
      have hi1_w : h2Weight i1.val = 2 / 7 := by
        dsimp only [i1, i0]; rw [shift2Add1_mod3_zero x]
        exact hw1 ⟨(2 * x.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hmix_eq : taoMix0 h i0 = (6 / 7 : ℝ) * ((8 / 9 : ℝ) * r i0 + (1 / 9 : ℝ) * r i1) := by
        unfold taoMix0
        change (2 / 3 : ℝ) * taoK2Step f i0 + (1 / 3 : ℝ) * taoK2Step f i1 = _
        rw [taoK2Step_eq_h2Weight_mul_renewal f i0, taoK2Step_eq_h2Weight_mul_renewal f i1,
          hw0 x, hi1_w]
        change (2 / 3 : ℝ) * ((8 / 7 : ℝ) * r i0) + (1 / 3 : ℝ) * ((2 / 7 : ℝ) * r i1) = _
        ring
      have hpos_in : 0 < (8 / 9 : ℝ) * r i0 + (1 / 9 : ℝ) * r i1 := by
        have := hr i0; have := hr i1; linarith only [this, hr i0]
      rw [hmix_eq, Real.mul_rpow (by norm_num) (le_of_lt hpos_in), hinv 6 7 (by norm_num) (by norm_num)]
      have ham := amgm_hellinger_rpow_neg_le (p := 8 / 9) (by norm_num) (by norm_num) hq (hr i0) (hr i1)
      norm_num at ham
      exact mul_le_mul_of_nonneg_left ham (by positivity)
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  -- Shell `y ≡ 1 (mod 3)`: `(4 / 7) * ((2 / 3) r(T y) + (1 / 3) r(y))`
  have hshell1 : avgMod3 1 (fun y => (taoMix0 h y) ^ (-q)) ≤
      (7 / 4 : ℝ) ^ q * ((1 / 3 : ℝ) * avgMod3 0 (fun i => (r i) ^ (-q)) +
        (2 / 3 : ℝ) * crossMod3 1 r q) := by
    unfold crossMod3 avgMod3 taoHaarAvg
    have hpt : ∀ x : Fin (3 ^ n),
        (taoMix0 h ⟨3 * x.val + (1 : Fin 3).val, three_mul_add_lt x 1⟩) ^ (-q) ≤
          (7 / 4 : ℝ) ^ q *
            ((1 / 3 : ℝ) * (r ⟨3 * (shift2Add1Equiv n x).val + (0 : Fin 3).val,
                three_mul_add_lt (shift2Add1Equiv n x) 0⟩) ^ (-q) +
             (2 / 3 : ℝ) * (halfNegPow r q ⟨3 * x.val + (1 : Fin 3).val, three_mul_add_lt x 1⟩ *
               halfNegPow r q (shift2Add1Equiv (n + 1) ⟨3 * x.val + (1 : Fin 3).val, three_mul_add_lt x 1⟩))) := by
      intro x
      set i1 : Fin (3 ^ (n + 1)) := ⟨3 * x.val + (1 : Fin 3).val, three_mul_add_lt x 1⟩
      set i0 : Fin (3 ^ (n + 1)) := shift2Add1Equiv (n + 1) i1
      have hi0_eq : i0 = ⟨3 * (shift2Add1Equiv n x).val + (0 : Fin 3).val,
          three_mul_add_lt (shift2Add1Equiv n x) 0⟩ := by
        dsimp only [i0, i1]; rw [shift2Add1_mod3_one x]; rfl
      have hi0_w : h2Weight i0.val = 8 / 7 := by rw [hi0_eq]; exact hw0 _
      have hmix_eq : taoMix0 h i1 = (4 / 7 : ℝ) * ((2 / 3 : ℝ) * r i0 + (1 / 3 : ℝ) * r i1) := by
        unfold taoMix0
        change (2 / 3 : ℝ) * taoK2Step f i1 + (1 / 3 : ℝ) * taoK2Step f i0 = _
        rw [taoK2Step_eq_h2Weight_mul_renewal f i1, taoK2Step_eq_h2Weight_mul_renewal f i0,
          hw1 x, hi0_w]
        change (2 / 3 : ℝ) * ((2 / 7 : ℝ) * r i1) + (1 / 3 : ℝ) * ((8 / 7 : ℝ) * r i0) = _
        ring
      have hpos_in : 0 < (2 / 3 : ℝ) * r i0 + (1 / 3 : ℝ) * r i1 := by
        have := hr i0; have := hr i1; linarith only [this, hr i0]
      rw [hmix_eq, Real.mul_rpow (by norm_num) (le_of_lt hpos_in), hinv 4 7 (by norm_num) (by norm_num)]
      have ham := mix0_hellinger_rpow_neg_le hq (hr i0) (hr i1)
      rw [hi0_eq] at ham
      rw [mul_comm (halfNegPow r q i1)]
      rw [hi0_eq]
      exact mul_le_mul_of_nonneg_left ham (by positivity)
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hbij : ∑ x : Fin (3 ^ n),
        (r ⟨3 * (shift2Add1Equiv n x).val + (0 : Fin 3).val,
          three_mul_add_lt (shift2Add1Equiv n x) 0⟩) ^ (-q) =
        ∑ y : Fin (3 ^ n), (r ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q) :=
      Equiv.sum_comp (shift2Add1Equiv n)
        (fun y => (r ⟨3 * y.val + (0 : Fin 3).val, three_mul_add_lt y 0⟩) ^ (-q))
    rw [hbij] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  -- Shell `y ≡ 2 (mod 3)`: `(11 / 7) * ((2 / 3) r(y) + (1 / 3) r(T y))`
  have hshell2 : avgMod3 2 (fun y => (taoMix0 h y) ^ (-q)) ≤
      (7 / 11 : ℝ) ^ q * ((1 / 3 : ℝ) * avgMod3 2 (fun i => (r i) ^ (-q)) +
        (2 / 3 : ℝ) * crossMod3 2 r q) := by
    unfold crossMod3 avgMod3 taoHaarAvg
    have hpt : ∀ x : Fin (3 ^ n),
        (taoMix0 h ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ^ (-q) ≤
          (7 / 11 : ℝ) ^ q *
            ((1 / 3 : ℝ) * (r ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩) ^ (-q) +
             (2 / 3 : ℝ) * (halfNegPow r q ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩ *
               halfNegPow r q (shift2Add1Equiv (n + 1) ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩))) := by
      intro x
      set i2 : Fin (3 ^ (n + 1)) := ⟨3 * x.val + (2 : Fin 3).val, three_mul_add_lt x 2⟩
      set i2' : Fin (3 ^ (n + 1)) := shift2Add1Equiv (n + 1) i2
      have hi2'_w : h2Weight i2'.val = 11 / 7 := by
        dsimp only [i2', i2]; rw [shift2Add1_mod3_two x]
        exact hw2 ⟨(2 * x.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hmix_eq : taoMix0 h i2 = (11 / 7 : ℝ) * ((2 / 3 : ℝ) * r i2 + (1 / 3 : ℝ) * r i2') := by
        unfold taoMix0
        change (2 / 3 : ℝ) * taoK2Step f i2 + (1 / 3 : ℝ) * taoK2Step f i2' = _
        rw [taoK2Step_eq_h2Weight_mul_renewal f i2, taoK2Step_eq_h2Weight_mul_renewal f i2',
          hw2 x, hi2'_w]
        change (2 / 3 : ℝ) * ((11 / 7 : ℝ) * r i2) + (1 / 3 : ℝ) * ((11 / 7 : ℝ) * r i2') = _
        ring
      have hpos_in : 0 < (2 / 3 : ℝ) * r i2 + (1 / 3 : ℝ) * r i2' := by
        have := hr i2; have := hr i2'; linarith only [this, hr i2]
      rw [hmix_eq, Real.mul_rpow (by norm_num) (le_of_lt hpos_in), hinv 11 7 (by norm_num) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (mix0_hellinger_rpow_neg_le hq (hr i2) (hr i2')) (by positivity)
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ n : ℕ) : ℝ))
    linarith only [hmul]
  have hE0_pos : 0 < avgMod3 0 (fun i => (r i) ^ (-q)) := by
    unfold avgMod3 taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hr _) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  have hE2_pos : 0 < avgMod3 2 (fun i => (r i) ^ (-q)) := by
    unfold avgMod3 taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (hr _) (-q))
      ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  have hcross01_eq : splitACross q * rhoRawSplit01 r q * avgMod3 0 (fun i => (r i) ^ (-q)) =
      splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q := by
    unfold rhoRawSplit01
    have hne : splitACross q * avgMod3 0 (fun i => (r i) ^ (-q)) ≠ 0 :=
      ne_of_gt (mul_pos (splitACross_pos q) hE0_pos)
    calc splitACross q * ((splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q) /
            (splitACross q * avgMod3 0 (fun i => (r i) ^ (-q)))) * avgMod3 0 (fun i => (r i) ^ (-q))
        = (splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q) /
            (splitACross q * avgMod3 0 (fun i => (r i) ^ (-q))) *
            (splitACross q * avgMod3 0 (fun i => (r i) ^ (-q))) := by ring
      _ = splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q := div_mul_cancel₀ _ hne
  have hcross2_eq : rhoRawMod3_2 r q * avgMod3 2 (fun i => (r i) ^ (-q)) = crossMod3 2 r q :=
    div_mul_cancel₀ _ (ne_of_gt hE2_pos)
  rw [taoHaarAvg_eq_avgMod3_sum]
  have hcomb : (1 / 3 : ℝ) * (avgMod3 0 (fun y => (taoMix0 h y) ^ (-q)) +
        avgMod3 1 (fun y => (taoMix0 h y) ^ (-q)) +
        avgMod3 2 (fun y => (taoMix0 h y) ^ (-q))) ≤
      splitADiag q * avgMod3 0 (fun i => (r i) ^ (-q)) +
      (splitC0Cross q * crossMod3 0 r q + splitC1Cross q * crossMod3 1 r q) +
      taoW2 q * ((1 / 3 : ℝ) * avgMod3 2 (fun i => (r i) ^ (-q)) + (2 / 3 : ℝ) * crossMod3 2 r q) := by
    unfold splitADiag splitC0Cross splitC1Cross taoW2
    linarith only [hshell0, hshell1, hshell2]
  rw [← hcross01_eq, ← hcross2_eq] at hcomb
  linarith only [hcomb]

/-- **Exact 1-Step `2 × 2` Renewal System for `(E_0[r_k^(-q)], E_2[r_k^(-q)])`**:
for EVERY `f > 0` and EVERY `q > 0`, letting `r := taoRenewalOp f` and `r' := taoRenewalOp (taoK2Step f)`:
1. `E_0[r'^(-q)] ≤ (A_diag(q) + A_cross(q) · ρ_{raw, 01}^{wt}(r, q)) · E_0[r^(-q)]
                   + w_2(q) · (1 / 3 + (2 / 3) · ρ_{raw, 2}(r, q)) · E_2[r^(-q)]`,
2. `E_2[r'^(-q)] ≤ w_{01}(q) · E_0[r^(-q)] + w_2(q) · E_2[r^(-q)]`! -/
theorem taoRenewalOp_split_system_step {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ}
    (hf : ∀ x, 0 < f x) (hq : 0 < q) :
    let r := taoRenewalOp f
    let r' := taoRenewalOp (taoK2Step f)
    avgMod3 0 (fun i => (r' i) ^ (-q)) ≤
      (splitADiag q + splitACross q * rhoRawSplit01 r q) * avgMod3 0 (fun i => (r i) ^ (-q)) +
      taoW2 q * (1 / 3 + (2 / 3) * rhoRawMod3_2 r q) * avgMod3 2 (fun i => (r i) ^ (-q)) ∧
    avgMod3 2 (fun i => (r' i) ^ (-q)) ≤
      taoW01 q * avgMod3 0 (fun i => (r i) ^ (-q)) +
      taoW2 q * avgMod3 2 (fun i => (r i) ^ (-q)) := by
  intro r r'
  have hh_pos : ∀ i, 0 < taoK2Step f i := taoK2Iter_pos hf 1
  constructor
  · exact (avgMod3_zero_renewal_rpow_neg_le hh_pos hq).trans (taoMix0_mod3_split_rpow_neg_le hf hq)
  · have h2 := avgMod3_two_renewal_rpow_neg_le_self hh_pos hq
    rwa [taoK2Step_rpow_neg_eq_renewal_split hf q] at h2

/-! ### 4E. Unconditional Wall-1 Closure Theorems & Full `ρ_∞(T_2) = 1` Spectral-Radius Bridge -/

/-- Elementary discrete Foster–Lyapunov boundedness lemma:
if `u (k + 1) ≤ θ * u k + B` with `0 ≤ θ < 1` and `0 ≤ B`, then `u k ≤ max (u 0) (B / (1 - θ))`
for EVERY `k : ℕ`! -/
private theorem bounded_of_foster_lyapunov {u : ℕ → ℝ} {θ B : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (_hB : 0 ≤ B)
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

/-- Elementary Young bound `C * X ^ β ≤ δ * X + C * (max 1 ((C / δ) ^ (1 / (1 - β)))) ^ β`
for `0 < β < 1`, `0 < δ`, `0 ≤ C`, `0 ≤ X`. -/
private theorem sublinear_young_bound {β δ C X : ℝ}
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

/-- **Wall-1 Closure Theorem 1 (`q / 2 → q` Moment-Doubling Bootstrap)**:
for ANY `q > 0`, if `sup_{k ≥ 1} E[h_k^(-q / 2)] ≤ M_half` AND `ρ_⊥(h_k, q) ≤ ρ_crit(q) - ε`
(`ε > 0`) for all `k ≥ 1`, then `sup_{k ≥ 1} E[h_k^(-q)] < ∞` unconditionally! -/
theorem wall1_closure_of_rhoPerp_and_half_moment {q ε M_half : ℝ}
    (hq : 0 < q) (hε : 0 < ε)
    (hhalf : ∀ k : ℕ, 1 ≤ k → halfNegMean (taoDensity k) q ≤ M_half)
    (hrho : ∀ k : ℕ, 1 ≤ k → rhoPerp2y1 (taoDensity k) q ≤ rhoCrit q - ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) ≤ B := by
  let u : ℕ → ℝ := fun m => taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ (-q))
  have hu0 : u 0 = 1 := by
    dsimp only [u]; unfold taoHaarAvg
    have hsum : ∑ i : Fin (3 ^ 0), (taoDensity 1 i) ^ (-q) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · rw [taoDensity_one_eq_one, Real.one_rpow]
      · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; norm_num
  set θ : ℝ := max 0 (1 - (2 / 3 : ℝ) * taoW01 q * ε)
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ < 1 := max_lt zero_lt_one (by
    have hpos : 0 < (2 / 3 : ℝ) * taoW01 q * ε := mul_pos (mul_pos (by norm_num) (taoW01_pos q)) hε
    linarith only [hpos])
  set C_add : ℝ := (4 / 3 : ℝ) * taoW01 q * M_half ^ 2
  have hC_nn : 0 ≤ C_add := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (taoW01_pos q))) (sq_nonneg _)
  have hstep : ∀ m : ℕ, u (m + 1) ≤ θ * u m + C_add := by
    intro m
    have hf : ∀ x, 0 < taoDensity (m + 1) x := taoDensity_pos (by omega : 1 ≤ m + 1)
    have hbd := taoK2Step_hellinger_rhoPerp_bound hf hq
    rw [taoK2Step_taoDensity m] at hbd
    have hrm := hrho (m + 1) (by omega)
    have hhm := hhalf (m + 1) (by omega)
    have hhm_nn : 0 ≤ halfNegMean (taoDensity (m + 1)) q := by
      unfold halfNegMean taoHaarAvg halfNegPow
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (le_of_lt (hf x)) _)
    have hhm_sq : (halfNegMean (taoDensity (m + 1)) q) ^ 2 ≤ M_half ^ 2 := by
      nlinarith only [hhm, hhm_nn]
    have hcoef_le : taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q ≤ θ := by
      have hw01 := taoW01_pos q
      have hcrit_id : taoW01 q * (1 / 3 + (2 / 3) * rhoCrit q) + taoW2 q = 1 := by
        unfold rhoCrit
        have hne : (2 / 3 : ℝ) * taoW01 q ≠ 0 := ne_of_gt (mul_pos (by norm_num) hw01)
        field_simp [hne]; ring
      have h1 : taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q ≤
          1 - (2 / 3 : ℝ) * taoW01 q * ε := by
        nlinarith only [hrm, hcrit_id, hw01]
      exact h1.trans (le_max_right _ _)
    have hu_nn : 0 ≤ u m := by
      dsimp only [u]; unfold taoHaarAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (le_of_lt (hf x)) _)
    have h1mrho : 1 - rhoPerp2y1 (taoDensity (m + 1)) q ≤ 2 := by
      have habs := rhoPerp2y1_abs_le_one (taoDensity (m + 1)) q
      linarith only [(abs_le.mp habs).1]
    have h1mrho_nn : 0 ≤ 1 - rhoPerp2y1 (taoDensity (m + 1)) q := by
      have habs := rhoPerp2y1_abs_le_one (taoDensity (m + 1)) q
      linarith only [(abs_le.mp habs).2]
    have hterm1 : (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q) * u m ≤
        θ * u m := mul_le_mul_of_nonneg_right hcoef_le hu_nn
    have hterm2 : (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 (taoDensity (m + 1)) q) *
        (halfNegMean (taoDensity (m + 1)) q) ^ 2 ≤ C_add := by
      have hw01 := le_of_lt (taoW01_pos q)
      have h1 : (1 - rhoPerp2y1 (taoDensity (m + 1)) q) * (halfNegMean (taoDensity (m + 1)) q) ^ 2 ≤
          2 * M_half ^ 2 := mul_le_mul h1mrho hhm_sq (sq_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hw01)
      dsimp only [C_add]; linarith only [h2]
    have hbd' : u (m + 1) ≤
        (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q) * u m +
        (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 (taoDensity (m + 1)) q) *
          (halfNegMean (taoDensity (m + 1)) q) ^ 2 := hbd
    linarith only [hbd', hterm1, hterm2]
  refine ⟨max 1 (C_add / (1 - θ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  have hsub : k = (k - 1) + 1 := by omega
  have hbound := bounded_of_foster_lyapunov hθ0 hθ1 hC_nn hstep (k - 1)
  rw [hu0] at hbound
  have heq : taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) = u (k - 1) := by
    dsimp only [u]
    cases k with
    | zero => omega
    | succ m => rfl
  rw [heq]; exact hbound

/-- **Wall-1 Closure Theorem 2 (Sublinear-Ratio Closure)**:
for ANY `q > 0`, `β ∈ (0, 1)`, `ε > 0`, `C ≥ 0`, if
`(E[h_k^(-q / 2)])^2 ≤ C · (E[h_k^(-q)])^β` AND `ρ_⊥(h_k, q) ≤ ρ_crit(q) - ε` for all `k ≥ 1`,
then `sup_{k ≥ 1} E[h_k^(-q)] < ∞` unconditionally! -/
theorem wall1_closure_of_rhoPerp_and_sublinear {q ε β C : ℝ}
    (hq : 0 < q) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hsub : ∀ k : ℕ, 1 ≤ k →
      (halfNegMean (taoDensity k) q) ^ 2 ≤ C * (taoHaarAvg (fun i => (taoDensity k i) ^ (-q))) ^ β)
    (hrho : ∀ k : ℕ, 1 ≤ k → rhoPerp2y1 (taoDensity k) q ≤ rhoCrit q - ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) ≤ B := by
  let u : ℕ → ℝ := fun m => taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ (-q))
  have hu0 : u 0 = 1 := by
    dsimp only [u]; unfold taoHaarAvg
    have hsum : ∑ i : Fin (3 ^ 0), (taoDensity 1 i) ^ (-q) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · rw [taoDensity_one_eq_one, Real.one_rpow]
      · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; norm_num
  set δ : ℝ := (1 / 3 : ℝ) * taoW01 q * ε
  have hδ : 0 < δ := mul_pos (mul_pos (by norm_num) (taoW01_pos q)) hε
  set θ₀ : ℝ := max 0 (1 - 2 * δ)
  set θ : ℝ := max 0 (1 - δ)
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ < 1 := max_lt zero_lt_one (by linarith only [hδ])
  set C₁ : ℝ := (4 / 3 : ℝ) * taoW01 q * C
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (taoW01_pos q))) hC
  set B_add : ℝ := C₁ * (max 1 ((C₁ / δ) ^ (1 / (1 - β)))) ^ β
  have hB_nn : 0 ≤ B_add := mul_nonneg hC₁ (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) β)
  have hstep : ∀ m : ℕ, u (m + 1) ≤ θ * u m + B_add := by
    intro m
    have hf : ∀ x, 0 < taoDensity (m + 1) x := taoDensity_pos (by omega : 1 ≤ m + 1)
    have hbd := taoK2Step_hellinger_rhoPerp_bound hf hq
    rw [taoK2Step_taoDensity m] at hbd
    have hrm := hrho (m + 1) (by omega)
    have hsm := hsub (m + 1) (by omega)
    have hu_nn : 0 ≤ u m := by
      dsimp only [u]; unfold taoHaarAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (le_of_lt (hf x)) _)
    have hcoef_le : taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q ≤ 1 - 2 * δ := by
      have hw01 := taoW01_pos q
      have hcrit_id : taoW01 q * (1 / 3 + (2 / 3) * rhoCrit q) + taoW2 q = 1 := by
        unfold rhoCrit
        have hne : (2 / 3 : ℝ) * taoW01 q ≠ 0 := ne_of_gt (mul_pos (by norm_num) hw01)
        field_simp [hne]; ring
      dsimp only [δ]
      nlinarith only [hrm, hcrit_id, hw01]
    have h1mrho : 1 - rhoPerp2y1 (taoDensity (m + 1)) q ≤ 2 := by
      have habs := rhoPerp2y1_abs_le_one (taoDensity (m + 1)) q
      linarith only [(abs_le.mp habs).1]
    have h1mrho_nn : 0 ≤ 1 - rhoPerp2y1 (taoDensity (m + 1)) q := by
      have habs := rhoPerp2y1_abs_le_one (taoDensity (m + 1)) q
      linarith only [(abs_le.mp habs).2]
    have hterm2 : (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 (taoDensity (m + 1)) q) *
        (halfNegMean (taoDensity (m + 1)) q) ^ 2 ≤ C₁ * (u m) ^ β := by
      have hw01 := le_of_lt (taoW01_pos q)
      have h1 : (1 - rhoPerp2y1 (taoDensity (m + 1)) q) * (halfNegMean (taoDensity (m + 1)) q) ^ 2 ≤
          2 * (C * (u m) ^ β) := mul_le_mul h1mrho hsm (sq_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hw01)
      dsimp only [C₁]; linarith only [h2]
    have hyoung := sublinear_young_bound hβ0 hβ1 hδ hC₁ hu_nn
    have hterm1 : (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q) * u m ≤
        (1 - 2 * δ) * u m := mul_le_mul_of_nonneg_right hcoef_le hu_nn
    have hth_ge : (1 - δ) * u m ≤ θ * u m := mul_le_mul_of_nonneg_right (le_max_right _ _) hu_nn
    have hbd' : u (m + 1) ≤
        (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 (taoDensity (m + 1)) q) + taoW2 q) * u m +
        (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 (taoDensity (m + 1)) q) *
          (halfNegMean (taoDensity (m + 1)) q) ^ 2 := hbd
    dsimp only [B_add]
    linarith only [hbd', hterm1, hterm2, hyoung, hth_ge]
  refine ⟨max 1 (B_add / (1 - θ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  have hbound := bounded_of_foster_lyapunov hθ0 hθ1 hB_nn hstep (k - 1)
  rw [hu0] at hbound
  have heq : taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) = u (k - 1) := by
    dsimp only [u]; cases k with | zero => omega | succ m => rfl
  rw [heq]; exact hbound

/-- **Wall-1 Closure Theorem 3 (Zero-Extra-Hypothesis `ρ_raw` Tail Closure)**:
for ANY `q > 0`, `ε > 0`, `M ≥ 0`, if EVERY large-moment level satisfies
`M ≤ E[h_k^(-q)] → ρ_raw(h_k, q) ≤ ρ_crit(q) - ε` (with NO half-moment or sublinearity hypothesis),
then `sup_{k ≥ 1} E[h_k^(-q)] < ∞` unconditionally! -/
theorem wall1_closure_of_rhoRaw_tail {q ε M : ℝ}
    (hq : 0 < q) (hε : 0 < ε) (hM : 0 ≤ M)
    (hrho : ∀ k : ℕ, 1 ≤ k →
      M ≤ taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) →
      rhoRaw2y1 (taoDensity k) q ≤ rhoCrit q - ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) ≤ B := by
  let u : ℕ → ℝ := fun m => taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ (-q))
  have hu0 : u 0 = 1 := by
    dsimp only [u]; unfold taoHaarAvg
    have hsum : ∑ i : Fin (3 ^ 0), (taoDensity 1 i) ^ (-q) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · rw [taoDensity_one_eq_one, Real.one_rpow]
      · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; norm_num
  set θ : ℝ := max 0 (1 - (2 / 3 : ℝ) * taoW01 q * ε)
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ < 1 := max_lt zero_lt_one (by
    have hpos : 0 < (2 / 3 : ℝ) * taoW01 q * ε := mul_pos (mul_pos (by norm_num) (taoW01_pos q)) hε
    linarith only [hpos])
  set Z : ℝ := taoW01 q + taoW2 q
  have hZ_pos : 0 < Z := add_pos (taoW01_pos q) (taoW2_pos q)
  set C_add : ℝ := Z * M
  have hC_nn : 0 ≤ C_add := mul_nonneg (le_of_lt hZ_pos) hM
  have hstep : ∀ m : ℕ, u (m + 1) ≤ θ * u m + C_add := by
    intro m
    have hf : ∀ x, 0 < taoDensity (m + 1) x := taoDensity_pos (by omega : 1 ≤ m + 1)
    have hu_nn : 0 ≤ u m := by
      dsimp only [u]; unfold taoHaarAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (le_of_lt (hf x)) _)
    by_cases hge : M ≤ u m
    · have hbd := taoK2Step_hellinger_rhoRaw_bound hf hq
      rw [taoK2Step_taoDensity m] at hbd
      have hrm := hrho (m + 1) (by omega) hge
      have hw01 := taoW01_pos q
      have hcrit_id : taoW01 q * (1 / 3 + (2 / 3) * rhoCrit q) + taoW2 q = 1 := by
        unfold rhoCrit
        have hne : (2 / 3 : ℝ) * taoW01 q ≠ 0 := ne_of_gt (mul_pos (by norm_num) hw01)
        field_simp [hne]; ring
      have hcoef : taoW01 q * (1 / 3 + (2 / 3) * rhoRaw2y1 (taoDensity (m + 1)) q) + taoW2 q ≤ θ :=
        le_trans (by nlinarith only [hrm, hcrit_id, hw01]) (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hcoef hu_nn
      have hbd' : u (m + 1) ≤
          (taoW01 q * (1 / 3 + (2 / 3) * rhoRaw2y1 (taoDensity (m + 1)) q) + taoW2 q) * u m := hbd
      linarith only [hbd', hmul, hC_nn]
    · have hlt : u m ≤ M := le_of_not_ge hge
      have hren := taoK2Step_rpow_neg_le_mix0_and_self hf hq
      rw [taoK2Step_taoDensity m] at hren
      have hmix := taoHaarAvg_mix0_rpow_neg_le hf hq
      have hw01 := le_of_lt (taoW01_pos q)
      have hren' : u (m + 1) ≤
          taoW01 q * taoHaarAvg (fun y => (taoMix0 (taoDensity (m + 1)) y) ^ (-q)) +
          taoW2 q * u m := hren
      have hmix' : taoHaarAvg (fun y => (taoMix0 (taoDensity (m + 1)) y) ^ (-q)) ≤ u m := hmix
      have hZ_step : u (m + 1) ≤ Z * u m := by dsimp only [Z]; nlinarith only [hren', hmix', hw01]
      have hZM : Z * u m ≤ C_add := mul_le_mul_of_nonneg_left hlt (le_of_lt hZ_pos)
      have hθu : 0 ≤ θ * u m := mul_nonneg hθ0 hu_nn
      linarith only [hZ_step, hZM, hθu]
  refine ⟨max 1 (C_add / (1 - θ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  have hbound := bounded_of_foster_lyapunov hθ0 hθ1 hC_nn hstep (k - 1)
  rw [hu0] at hbound
  have heq : taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) = u (k - 1) := by
    dsimp only [u]; cases k with | zero => omega | succ m => rfl
  rw [heq]; exact hbound

/-- **Wall-1 Closure Theorem 4 (Stripped `y mod 3`-Split `2 × 2` Lyapunov Closure)**:
for ANY `q > 0` with `taoW2 q < 1`, and ANY `A < 1`, `B ≥ 0` satisfying the exact `2 × 2`
spectral-radius-`< 1` criterion `(1 - A) * (1 - taoW2 q) > B * taoW01 q`, if every large-moment
level `k ≥ 1` (`M ≤ E[h_{k+1}^(-q)]`) satisfies:
- `splitADiag q + splitACross q * rhoRawSplit01 (taoRenewalOp (taoDensity k)) q ≤ A`, and
- `taoW2 q * (1 / 3 + (2 / 3) * rhoRawMod3_2 (taoRenewalOp (taoDensity k)) q) ≤ B`,
then `sup_{k ≥ 1} E[h_k^(-q)] < ∞` unconditionally! -/
theorem wall1_closure_of_split_2x2 {q A B M : ℝ}
    (hq : 0 < q) (hw2_lt1 : taoW2 q < 1) (hA_lt1 : A < 1) (hB_nn : 0 ≤ B) (hM : 0 ≤ M)
    (hspec : B * taoW01 q < (1 - A) * (1 - taoW2 q))
    (hstep_cond : ∀ k : ℕ, 1 ≤ k →
      M ≤ taoHaarAvg (fun i => (taoDensity (k + 1) i) ^ (-q)) →
      splitADiag q + splitACross q * rhoRawSplit01 (taoRenewalOp (taoDensity k)) q ≤ A ∧
      taoW2 q * (1 / 3 + (2 / 3) * rhoRawMod3_2 (taoRenewalOp (taoDensity k)) q) ≤ B) :
    ∃ M_out : ℝ, 0 < M_out ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) ≤ M_out := by
  have hw01_pos : 0 < taoW01 q := taoW01_pos q
  have hw2_pos : 0 < taoW2 q := taoW2_pos q
  have h1mw2_pos : 0 < 1 - taoW2 q := by linarith only [hw2_lt1]
  have h1mA_pos : 0 < 1 - A := by linarith only [hA_lt1]
  -- Choose positive Lyapunov weight `c` strictly between `B / (1 - w_2)` and `(1 - A) / w_{01}`:
  have hc_lo_lt_hi : B / (1 - taoW2 q) < (1 - A) / taoW01 q := by
    rw [div_lt_div_iff₀ h1mw2_pos hw01_pos]
    exact hspec
  set c : ℝ := (B / (1 - taoW2 q) + (1 - A) / taoW01 q) / 2
  have hc_pos : 0 < c := by
    have h1 : 0 ≤ B / (1 - taoW2 q) := div_nonneg hB_nn (le_of_lt h1mw2_pos)
    have h2 : 0 < (1 - A) / taoW01 q := div_pos h1mA_pos hw01_pos
    dsimp only [c]; linarith only [h1, h2]
  have hc_lt_hi : c < (1 - A) / taoW01 q := by dsimp only [c]; linarith only [hc_lo_lt_hi]
  have hc_gt_lo : B / (1 - taoW2 q) < c := by dsimp only [c]; linarith only [hc_lo_lt_hi]
  have hθ1_lt1 : A + c * taoW01 q < 1 := by
    have := (lt_div_iff₀ hw01_pos).mp hc_lt_hi
    linarith only [this]
  have hθ2_lt1 : (B + c * taoW2 q) / c < 1 := by
    rw [div_lt_one hc_pos]
    have := (div_lt_iff₀ h1mw2_pos).mp hc_gt_lo
    linarith only [this]
  set θ : ℝ := max 0 (max (A + c * taoW01 q) ((B + c * taoW2 q) / c))
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ < 1 := max_lt zero_lt_one (max_lt hθ1_lt1 hθ2_lt1)
  have hθ_A : A + c * taoW01 q ≤ θ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hθ_B : B + c * taoW2 q ≤ θ * c := by
    have h1 : (B + c * taoW2 q) / c ≤ θ := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (div_le_iff₀ hc_pos).mp h1
  -- Track `L m := E_0[r_{m+1}^(-q)] + c * E_2[r_{m+1}^(-q)]` where `r_{m+1} := taoRenewalOp (taoDensity (m + 1))`!
  let E0 : ℕ → ℝ := fun m => avgMod3 0 (fun i => (taoRenewalOp (taoDensity (m + 1)) i) ^ (-q))
  let E2 : ℕ → ℝ := fun m => avgMod3 2 (fun i => (taoRenewalOp (taoDensity (m + 1)) i) ^ (-q))
  let L : ℕ → ℝ := fun m => E0 m + c * E2 m
  have hE0_nn : ∀ m, 0 ≤ E0 m := fun m => by
    dsimp only [E0]; unfold avgMod3 taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Real.rpow_nonneg (le_of_lt (taoRenewalOp_pos (taoDensity_pos (by omega : 1 ≤ m + 1)) _)) _)
  have hE2_nn : ∀ m, 0 ≤ E2 m := fun m => by
    dsimp only [E2]; unfold avgMod3 taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Real.rpow_nonneg (le_of_lt (taoRenewalOp_pos (taoDensity_pos (by omega : 1 ≤ m + 1)) _)) _)
  have hEh_eq : ∀ m, taoHaarAvg (fun i : Fin (3 ^ (m + 1)) => (taoDensity (m + 2) i) ^ (-q)) =
      taoW01 q * E0 m + taoW2 q * E2 m := fun m => by
    rw [← taoK2Step_taoDensity m]
    exact taoK2Step_rpow_neg_eq_renewal_split (taoDensity_pos (by omega : 1 ≤ m + 1)) q
  set C_add : ℝ := (1 + c) * M
  have hC_nn : 0 ≤ C_add := mul_nonneg (by linarith only [hc_pos]) hM
  have hL_step : ∀ m : ℕ, L (m + 1) ≤ θ * L m + C_add := by
    intro m
    have hf := taoDensity_pos (by omega : 1 ≤ m + 1)
    have hsys := taoRenewalOp_split_system_step hf hq
    rw [taoK2Step_taoDensity m] at hsys
    have hE0_m := hE0_nn m
    have hE2_m := hE2_nn m
    by_cases hge : M ≤ taoHaarAvg (fun i : Fin (3 ^ (m + 1)) => (taoDensity (m + 2) i) ^ (-q))
    · obtain ⟨hA_bd, hB_bd⟩ := hstep_cond (m + 1) (by omega) hge
      have h0 : E0 (m + 1) ≤ A * E0 m + B * E2 m := by
        have hsys0 : E0 (m + 1) ≤
            (splitADiag q + splitACross q * rhoRawSplit01 (taoRenewalOp (taoDensity (m + 1))) q) * E0 m +
            taoW2 q * (1 / 3 + (2 / 3) * rhoRawMod3_2 (taoRenewalOp (taoDensity (m + 1))) q) * E2 m :=
          hsys.1
        have h1 := mul_le_mul_of_nonneg_right hA_bd hE0_m
        have h2 := mul_le_mul_of_nonneg_right hB_bd hE2_m
        linarith only [hsys0, h1, h2]
      have h2 : E2 (m + 1) ≤ taoW01 q * E0 m + taoW2 q * E2 m := hsys.2
      have hcomb : L (m + 1) ≤ (A + c * taoW01 q) * E0 m + (B + c * taoW2 q) * E2 m := by
        dsimp only [L]; nlinarith only [h0, h2, hc_pos]
      have hle_θ : (A + c * taoW01 q) * E0 m + (B + c * taoW2 q) * E2 m ≤ θ * L m := by
        have h1 := mul_le_mul_of_nonneg_right hθ_A hE0_m
        have h2 := mul_le_mul_of_nonneg_right hθ_B hE2_m
        dsimp only [L]; linarith only [h1, h2]
      linarith only [hcomb, hle_θ, hC_nn]
    · have hlt : taoHaarAvg (fun i : Fin (3 ^ (m + 1)) => (taoDensity (m + 2) i) ^ (-q)) ≤ M :=
        le_of_not_ge hge
      have hf2 := taoDensity_pos (by omega : 1 ≤ m + 2)
      have h0_le : E0 (m + 1) ≤ M :=
        le_trans (avgMod3_zero_renewal_rpow_neg_le hf2 hq)
          (le_trans (taoHaarAvg_mix0_rpow_neg_le hf2 hq) hlt)
      have h2_le : E2 (m + 1) ≤ M :=
        le_trans (avgMod3_two_renewal_rpow_neg_le_self hf2 hq) hlt
      have hL_nn : 0 ≤ L m := by dsimp only [L]; nlinarith only [hE0_m, hE2_m, hc_pos]
      have hθL : 0 ≤ θ * L m := mul_nonneg hθ0 hL_nn
      dsimp only [L, C_add]
      nlinarith only [h0_le, h2_le, hc_pos, hθL]
  set M_L : ℝ := max (L 0) (C_add / (1 - θ))
  have hL_bd : ∀ m, L m ≤ M_L := bounded_of_foster_lyapunov hθ0 hθ1 hC_nn hL_step
  set K_conv : ℝ := max (taoW01 q) (taoW2 q / c)
  have hK_pos : 0 < K_conv := lt_of_lt_of_le hw01_pos (le_max_left _ _)
  have hM_L_nn : 0 ≤ M_L := le_trans (by
    dsimp only [L]; have := hE0_nn 0; have := hE2_nn 0; nlinarith only [this, hE0_nn 0, hc_pos])
    (le_max_left _ _)
  refine ⟨max 1 (K_conv * M_L), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  rcases k with _ | k
  · omega
  · rcases k with _ | m
    · have h1 : taoHaarAvg (fun i : Fin (3 ^ 0) => (taoDensity 1 i) ^ (-q)) = 1 := by
        unfold taoHaarAvg
        have hsum : ∑ i : Fin (3 ^ 0), (taoDensity 1 i) ^ (-q) = 1 := by
          rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · rw [taoDensity_one_eq_one, Real.one_rpow]
          · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; norm_num
      rw [h1]; exact le_max_left _ _
    · change taoHaarAvg (fun i : Fin (3 ^ (m + 1)) => (taoDensity (m + 2) i) ^ (-q)) ≤ _
      rw [hEh_eq m]
      have h1 : taoW01 q * E0 m ≤ K_conv * E0 m :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hE0_nn m)
      have h2 : taoW2 q * E2 m ≤ K_conv * (c * E2 m) := by
        have hk2 : taoW2 q ≤ K_conv * c := (div_le_iff₀ hc_pos).mp (le_max_right _ _)
        have := mul_le_mul_of_nonneg_right hk2 (hE2_nn m)
        linarith only [this]
      have h3 : taoW01 q * E0 m + taoW2 q * E2 m ≤ K_conv * L m := by
        dsimp only [L]; linarith only [h1, h2]
      have h4 : K_conv * L m ≤ K_conv * M_L :=
        mul_le_mul_of_nonneg_left (hL_bd m) (le_of_lt hK_pos)
      exact le_trans (h3.trans h4) (le_max_right _ _)

/-- **Concrete `q = 1` Zero-`ρ_2`-Hypothesis Stripped Closure Corollary (`[BD1]`)**:
at `q = 1`, with ZERO hypothesis on the `y ≡ 2 (mod 3)` channel (`ρ_{raw, 2} ≤ 1` holds automatically),
requiring ONLY `ρ_{raw, 01}^{wt}(R h_k, 1) ≤ 1861 / 8008 - ε` (`≈ 0.2324 - ε`) on large-moment
levels unconditionally closes `sup_{k ≥ 1} E[h_k^(-1)] < ∞`! -/
theorem wall1_closure_q1_of_split_rho01_only {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hrho : ∀ k : ℕ, 1 ≤ k →
      M ≤ taoHaarAvg (fun i => (taoDensity (k + 1) i) ^ (-(1 : ℝ))) →
      rhoRawSplit01 (taoRenewalOp (taoDensity k)) 1 ≤ 1861 / 8008 - ε) :
    ∃ M_out : ℝ, 0 < M_out ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-(1 : ℝ))) ≤ M_out := by
  set A : ℝ := 379 / 624 - (77 / 162 : ℝ) * ε
  apply wall1_closure_of_split_2x2 (q := 1) (A := A) (B := 7 / 33) (M := M)
    zero_lt_one (by rw [taoW2_one]; norm_num) (by dsimp only [A]; linarith only [hε])
    (by norm_num) hM
  · rw [taoW01_one, taoW2_one]; dsimp only [A]; linarith only [hε]
  · intro k hk hge
    constructor
    · rw [splitADiag_one, splitACross_one]
      have h1 := hrho k hk hge
      dsimp only [A]; linarith only [h1]
    · rw [taoW2_one]
      have h2 := rhoRawMod3_2_le_one (taoRenewalOp_pos (taoDensity_pos hk)) 1
      linarith only [h2]

/-- **Concrete `q = 1` Stripped Closure under `ρ_2 ≤ 0`**:
threshold rises all the way to **`6271 / 8008 - ε > 78 / 100 - ε`**! -/
theorem wall1_closure_q1_of_split_rho01_and_rho2_nonpos {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hrho : ∀ k : ℕ, 1 ≤ k →
      M ≤ taoHaarAvg (fun i => (taoDensity (k + 1) i) ^ (-(1 : ℝ))) →
      rhoRawSplit01 (taoRenewalOp (taoDensity k)) 1 ≤ 6271 / 8008 - ε ∧
      rhoRawMod3_2 (taoRenewalOp (taoDensity k)) 1 ≤ 0) :
    ∃ M_out : ℝ, 0 < M_out ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-(1 : ℝ))) ≤ M_out := by
  set A : ℝ := 1627 / 1872 - (77 / 162 : ℝ) * ε
  apply wall1_closure_of_split_2x2 (q := 1) (A := A) (B := 7 / 99) (M := M)
    zero_lt_one (by rw [taoW2_one]; norm_num) (by dsimp only [A]; linarith only [hε])
    (by norm_num) hM
  · rw [taoW01_one, taoW2_one]; dsimp only [A]; linarith only [hε]
  · intro k hk hge
    obtain ⟨h1, h2⟩ := hrho k hk hge
    constructor
    · rw [splitADiag_one, splitACross_one]; dsimp only [A]; linarith only [h1]
    · rw [taoW2_one]; linarith only [h2]

/-- **Concrete `q = 2` Stripped Closure under `ρ_2 ≤ 0`**:
positive threshold **`396349 / 3815728 - ε > 1 / 10 - ε`** closes `sup_k E[h_k^(-2)] < ∞`! -/
theorem wall1_closure_q2_of_split_rho01_and_rho2_nonpos {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hrho : ∀ k : ℕ, 1 ≤ k →
      M ≤ taoHaarAvg (fun i => (taoDensity (k + 1) i) ^ (-(2 : ℝ))) →
      rhoRawSplit01 (taoRenewalOp (taoDensity k)) 2 ≤ 396349 / 3815728 - ε ∧
      rhoRawMod3_2 (taoRenewalOp (taoDensity k)) 2 ≤ 0) :
    ∃ M_out : ℝ, 0 < M_out ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i => (taoDensity k i) ^ (-(2 : ℝ))) ≤ M_out := by
  have hw01_2 : taoW01 2 = 833 / 192 := by unfold taoW01; norm_num
  have hw2_2 : taoW2 2 = 49 / 363 := by unfold taoW2; norm_num
  set A : ℝ := 140047 / 180864 - (1519 / 1944 : ℝ) * ε
  apply wall1_closure_of_split_2x2 (q := 2) (A := A) (B := 49 / 1089) (M := M)
    (by norm_num) (by rw [hw2_2]; norm_num) (by dsimp only [A]; linarith only [hε])
    (by norm_num) hM
  · rw [hw01_2, hw2_2]; dsimp only [A]; linarith only [hε]
  · intro k hk hge
    obtain ⟨h1, h2⟩ := hrho k hk hge
    constructor
    · rw [splitADiag_two, splitACross_two]; dsimp only [A]; linarith only [h1]
    · rw [hw2_2]; linarith only [h2]

/-- **Full Spectral-Radius-`1` Wall-1 Bridge (`ρ_∞(T_2) = 1`)**:
if for every `q > 0` there exist `ε > 0` and `M ≥ 0` such that
`M ≤ E[h_k^(-q)] → ρ_raw(h_k, q) ≤ ρ_crit(q) - ε` for all `k ≥ 1`, then unconditionally
`ρ_∞(T_2) = 1`, i.e., for EVERY `θ < 1` there exists a finite level `K ≥ 2` and strictly positive
`c : Fin (3^(K - 1)) → ℝ` with `θ * c ≤ taoMinOp hK c`! -/
theorem wall1_rho_two_eq_one_of_all_q_rhoRaw_tail
    (h : ∀ q : ℝ, 0 < q → ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧
      ∀ k : ℕ, 1 ≤ k →
        M ≤ taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) →
        rhoRaw2y1 (taoDensity k) q ≤ rhoCrit q - ε) :
    ∀ θ : ℝ, θ < 1 →
      ∃ (K : ℕ) (hK : 2 ≤ K) (c : Fin (3 ^ (K - 1)) → ℝ),
        (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ taoMinOp hK c i := by
  apply rho_two_eq_one_of_taoDensity_neg_moments
  intro s hs
  obtain ⟨ε, M, hε, hM, hrho⟩ := h s hs
  exact wall1_closure_of_rhoRaw_tail hs hε hM hrho

end Wall1HellingerParsevalClosure

/-!
## Part 5. Master Capstone (`wall1_barrier11_and_hellinger_closure_master`)

Unites the sharp static obstruction (Wall-1 Barrier 11 across `ℋ ∩ L^∞ ∩ TaoProp117`, Parts 1–2)
with the sharp positive dynamical reduction (exact `K_2` renewal factorization, 2-line global
AM-GM Hellinger–Parseval closure, multiplicative Dirichlet Parseval on `(ℤ/3^n ℤ)^×`, exact
rational thresholds `239/770 < 52/63`, `1037/1694 > 61/100`, `80849/367598 > 21/100`, `q = 1`
zero-`ρ_2`-assumption closure at `1861/8008`, and full `ρ_∞(T_2) = 1` spectral-radius bridge,
Parts 3–4).
-/

theorem wall1_barrier11_and_hellinger_closure_master :
    -- (1) Wall-1 Barrier 11: `ℋ(c_min, c_max) ∩ {‖f‖_∞ ≤ 1 + δ} ∩ TaoProp117` fails to contract `K_2^m`
    (∀ {c_min c_max δ A q θ B : ℝ} {m : ℕ},
      0 < c_min → c_min < 1 → 1 < c_max → 0 < δ → 1 ≤ m → 0 < q → θ < 1 →
      ∃ (n : ℕ) (f : Fin (3 ^ n) → ℝ),
        1 ≤ n ∧
        InHarnackCone c_min c_max f ∧
        (∀ x, f x ≤ 1 + δ) ∧
        (∀ ξ : ZMod (3 ^ n), ξ ≠ 0 →
          ‖normDft3 n (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)) ξ‖ ≤ (n : ℝ) ^ (-A)) ∧
        θ * taoHaarAvg (fun x => (f x) ^ (-q)) + B <
          taoHaarAvg (fun y => (taoK2Iter m f y) ^ (-q))) ∧
    -- (2) Exact Renewal Factorization & Global Centered Hellinger–Parseval Bound
    (∀ {n : ℕ} {f : Fin (3 ^ n) → ℝ} {q : ℝ},
      (∀ x, 0 < f x) → 0 < q →
      taoHaarAvg (fun i => (taoK2Step f i) ^ (-q)) ≤
        (taoW01 q * (1 / 3 + (2 / 3) * rhoPerp2y1 f q) + taoW2 q) *
          taoHaarAvg (fun x => (f x) ^ (-q)) +
        (2 / 3 : ℝ) * taoW01 q * (1 - rhoPerp2y1 f q) * (halfNegMean f q) ^ 2) ∧
    -- (3) Exact Rational Thresholds & Barrier-11 Escape Limit
    (rhoCrit 1 = 239 / 770 ∧
      rhoRaw2y1 (taoDensity 2) 1 = 52 / 63 ∧
      rhoCrit 1 < rhoRaw2y1 (taoDensity 2) 1 ∧
      rhoCritSplit 1 = 1037 / 1694 ∧
      (61 / 100 : ℝ) < rhoCritSplit 1 ∧
      rhoCritSplit 2 = 80849 / 367598 ∧
      (21 / 100 : ℝ) < rhoCritSplit 2) ∧
    -- (4) Exact Multiplicative Dirichlet Parseval on `(ℤ / 3^n ℤ)^×`
    (∀ {n : ℕ} (hn : 1 ≤ n) (G : Fin (2 * 3 ^ (n - 1)) → ℝ),
      (1 / ((2 * 3 ^ (n - 1) : ℕ) : ℝ)) *
        ∑ t : Fin (2 * 3 ^ (n - 1)),
          (G t - G ⟨(t.val + 1) % (2 * 3 ^ (n - 1)),
            Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩) ^ 2 =
        4 * ∑ m : Fin (2 * 3 ^ (n - 1)),
          (Real.sin (Real.pi * (m.val : ℝ) / ((2 * 3 ^ (n - 1) : ℕ) : ℝ))) ^ 2 *
            ‖dirichletDft (2 * 3 ^ (n - 1)) G m‖ ^ 2) ∧
    -- (5) Unconditional `q = 1` Zero-`ρ_2`-Hypothesis Stripped Closure (`1861 / 8008 - ε`)
    (∀ {ε M : ℝ}, 0 < ε → 0 ≤ M →
      (∀ k : ℕ, 1 ≤ k →
        M ≤ taoHaarAvg (fun i => (taoDensity (k + 1) i) ^ (-(1 : ℝ))) →
        rhoRawSplit01 (taoRenewalOp (taoDensity k)) 1 ≤ 1861 / 8008 - ε) →
      ∃ M_out : ℝ, 0 < M_out ∧ ∀ k : ℕ, 1 ≤ k →
        taoHaarAvg (fun i => (taoDensity k i) ^ (-(1 : ℝ))) ≤ M_out) ∧
    -- (6) Full `ρ_∞(T_2) = 1` Spectral-Radius Bridge from All-`q` `ρ_raw` Tail Contraction
    ((∀ q : ℝ, 0 < q → ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧
      ∀ k : ℕ, 1 ≤ k →
        M ≤ taoHaarAvg (fun i => (taoDensity k i) ^ (-q)) →
        rhoRaw2y1 (taoDensity k) q ≤ rhoCrit q - ε) →
      ∀ θ : ℝ, θ < 1 →
        ∃ (K : ℕ) (hK : 2 ≤ K) (c : Fin (3 ^ (K - 1)) → ℝ),
          (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ taoMinOp hK c i) :=
  ⟨fun hc_pos hc_lo hc_hi hδ hm hq hθ =>
      barrier11_refutes_harnack_linf_fourier_foster_lyapunov hc_pos hc_lo hc_hi hδ hm hq hθ,
   fun hf hq => taoK2Step_hellinger_rhoPerp_bound hf hq,
   ⟨rhoCrit_one, barrier11_escape_rhoRaw_h2.1, barrier11_escape_rhoRaw_h2.2,
      rhoCritSplit_one.1, rhoCritSplit_one.2, rhoCritSplit_two.1, rhoCritSplit_two.2⟩,
   fun hn G => dirichlet_parseval_shift_diff (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) G,
   fun hε hM hrho => wall1_closure_q1_of_split_rho01_only hε hM hrho,
   fun h => wall1_rho_two_eq_one_of_all_q_rhoRaw_tail h⟩

end
