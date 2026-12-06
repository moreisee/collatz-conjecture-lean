module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 3 — Exact Telescoping Multiplicative-Fourier Kernel (`[IS1A]`), Finite-Level `L^q` Minkowski-Perron Barrier (`[IT1A]`), Infinite Mersenne Resonance Tower (`[IU1A]`), & Exact `1/4`-Cone Lift-Annihilation / `2/3` `L^∞` Contraction at Critical `p = 1/2` (`[IU1B]`)

Pure deep Wall-1 operator & `3`-adic density theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 `[IS1A]` Exact `4^k`-Autocorrelation & Telescoping Multiplicative-Fourier Kernel Theorem
   (`∀ p ∈ (0, 1)`, BOTH `V ≥ 1` & `V ≥ 0`!)**:
   - Universal abstract 1-step Markov-`L^2` identity `markovStepL2_eq_multLog_dft` applying identically
     to BOTH `syrMeasureP p` (`V ≥ 1`) and `shiftedSyrMeasureP p` (`V ≥ 0`).
   - Exact projective marginal consistency `syrMeasureP_marginal` & `shiftedSyrMeasureP_marginal`,
     yielding `dft3_multLogVec_three_mul` and the exact telescoping multiplicative-Fourier equations
     **`shellL2P_telescoping_multLog_kernel`** and **`shiftedShellL2P_telescoping_multLog_kernel`**.
   - Exact Collatz `p = 1 / 2` specialization **`shellL2_telescoping_exact`**:
     `shellL2 (n + 1) - shellL2 n = ∑_{3 ∤ η} ‖r̂_{n+2}(η)‖^2 · 2(4 cos(2π η/3^{n+2}) - 1)/(17 - 8 cos(2π η/3^{n+2}))`
     and **`wall_one_iff_bounded_cone_excess`**, reducing Tao's Wall 1 directly to uniformly bounded
     positive-cone excess.
   - **Exact Discrete Negative-Mean Theorem for `K_{1/2}`**:
     `∑_{η : ZMod (3^m)} K_{1/2}(2π η / 3^m) = 2 · 3^m / (4^{3^m} - 1)`, hence for EVERY `m ≥ 1`,
     `∑_{3 ∤ η} K_{1/2}(2π η / 3^m) = 2·3^m/(4^{3^m} - 1) - 2·3^{m-1}/(4^{3^{m-1}} - 1) < 0` STRICTLY!

2. **§2 `[IT1A]` Finite-Level `L^q` Minkowski / Max-Perron Barrier Theorem (`∀ r ≥ 2, p ∈ (0, 1), q ∈ (1, ∞]`)**:
   - Proves unconditionally (via `q = 1` conservation + strict power-mean monotonicity + `3`-adic descent
     from `r - 1` down to `1`, ZERO matrix/Perron-Frobenius library!) that NO strictly positive weight `w > 0`
     on `(ZMod (3^r))^×` can ever satisfy `minkowskiCosetOp p r q w ≤ w` (for ANY `q > 1`) OR
     `maxCosetOp p r w ≤ w` (for `q = ∞`)!

3. **§3 `[IU1A]` Infinite Mersenne Resonance Tower (`|μ(2^k - 1)|^2 → 1`)**:
   - Exact elementary bound `‖mersenneResAvg k - 1‖ ≤ 2π / k` (`∀ k ≥ 1`) via exact telescoping
     `∑_{j < k} 2^j / (2^k - 1) = 1`, proving `1 - 4π / k ≤ ‖mersenneResAvg k‖^2` and
     `‖mersenneResAvg k‖^2 → 1`!

4. **§4 `[IU1B]` Exact `1/4`-Cone Lift-Annihilation Law & Unconditional `2`-Step `L^∞` Contraction
   (`≤ 2/3 < 1` at Critical `p = 1/2`, ALL `n : ℕ`!)**:
   - Proves for EVERY `n : ℕ`: every `t ∈ Q_n` has a UNIQUE lift `s ∈ Q_{n+1}` lying strictly in `(5/12, 7/12)`,
     whose `v = 1` shift `s + 1 ∉ Q_{n+1}` is `100%` annihilated, AND for every `v ≥ 1` at most `2` of the `3`
     lifts land in `Q_{n+1}`.
   - Proves **`quarterCone_consecutive_implies_proj_not_in`** (`s ∈ Q_{n+1} ∧ s + 1 ∈ Q_{n+1} → projShell n s ∉ Q_n`),
     yielding the **UNCONDITIONAL ALL-`n`, ALL-`p ∈ (0, 1)` `2`-STEP `L^∞` CONTRACTION**:
     `‖A_{n+1}^{(p)} Q_{n+1} A_n^{(p)} Q_n f‖_∞ ≤ (max 1 (2(1 - p)) / (2 - p)) · ‖f‖_∞`
     — specializing at **CRITICAL COLLATZ `p = 1/2`** to **`≤ (2 / 3) · ‖f‖_∞`** and exponential `2k`-step
     decay **`≤ (2 / 3)^k · ‖f‖_∞ → 0`**!
-/

namespace WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction

open scoped BigOperators
open Filter Topology
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
open WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase
open WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness

-- ============================================================================
-- §1. EXACT `4^k`-AUTOCORRELATION & TELESCOPING MULTIPLICATIVE-FOURIER KERNEL
--     (`∀ p ∈ (0, 1)`, BOTH `V ≥ 1` & `V ≥ 0`!) (`[IS1A]`)
-- ============================================================================

/-- Normalized `L^2` energy `c_m^{(p)} = 3^m ∑_x (μ_m^{(p)}(x))^2` of `syrMeasureP p m`. -/
noncomputable def syrL2P (p : ℝ) (m : ℕ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (syrMeasureP p m x) ^ 2

/-- Primitive shell `L^2` increment `shellL2P p m = c_{m+1}^{(p)} - c_m^{(p)}`. -/
noncomputable def shellL2P (p : ℝ) (m : ℕ) : ℝ :=
  syrL2P p (m + 1) - syrL2P p m

/-- Normalized `L^2` energy `c̃_m^{(p)} = 3^m ∑_x (μ̃_m^{(p)}(x))^2` of `shiftedSyrMeasureP p m`. -/
noncomputable def shiftedSyrL2P (p : ℝ) (m : ℕ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (shiftedSyrMeasureP p m x) ^ 2

/-- Primitive shell `L^2` increment `shiftedShellL2P p m = c̃_{m+1}^{(p)} - c̃_m^{(p)}`. -/
noncomputable def shiftedShellL2P (p : ℝ) (m : ℕ) : ℝ :=
  shiftedSyrL2P p (m + 1) - shiftedSyrL2P p m

/-- Multiplicative-log parametrization `a ↦ 4^a (mod 3^(m+1))` from `ZMod (3^m)` onto `{z ≡ 1 mod 3}`. -/
def fourPowMod (m : ℕ) (a : ZMod (3 ^ m)) : ZMod (3 ^ (m + 1)) :=
  (4 : ZMod (3 ^ (m + 1))) ^ a.val

/-- Multiplicative-log pullback `r_μ(a) = μ((4^a mod 3^(m+1)) / 3)` on `ZMod (3^m)`. -/
noncomputable def multLogVec (m : ℕ) (μ : ZMod (3 ^ m) → ℝ) (a : ZMod (3 ^ m)) : ℝ :=
  μ (((fourPowMod m a).val / 3 : ℕ) : ZMod (3 ^ m))

/-- Exact multiplicative-Fourier telescoping kernel `K_p(θ)`:
`K_p(θ) = (6 p (1 - p)^2 / (2 - p)) · (cos θ - (1 - p)^2) / (1 + (1 - p)^4 - 2 (1 - p)^2 cos θ)`.
At `p = 1/2`, `K_{1/2}(θ) = 2 (4 cos θ - 1) / (17 - 8 cos θ)`! -/
noncomputable def multLogKernel (p θ : ℝ) : ℝ :=
  (6 * p * (1 - p) ^ 2 / (2 - p)) *
    ((Real.cos θ - (1 - p) ^ 2) / (1 + (1 - p) ^ 4 - 2 * (1 - p) ^ 2 * Real.cos θ))

theorem multLogKernel_half (θ : ℝ) :
    multLogKernel (1 / 2) θ = 2 * (4 * Real.cos θ - 1) / (17 - 8 * Real.cos θ) := by
  unfold multLogKernel
  have h1 : 17 - 8 * Real.cos θ ≠ 0 := by linarith [Real.cos_le_one θ]
  have h2 : 1 + (1 - (1 / 2 : ℝ)) ^ 4 - 2 * (1 - (1 / 2 : ℝ)) ^ 2 * Real.cos θ ≠ 0 := by
    have : 1 + (1 - (1 / 2 : ℝ)) ^ 4 - 2 * (1 - (1 / 2 : ℝ)) ^ 2 * Real.cos θ =
        (17 - 8 * Real.cos θ) / 16 := by ring
    rw [this]; exact div_ne_zero h1 (by norm_num)
  field_simp [h1, h2]
  ring

private theorem four_pow_three_pow_zmod_one (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
  have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
    _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem two_pow_two_mul_three_pow_zmod (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h2 : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem add_mul_three_pow_succ_mod3 (m n c : ℕ) :
    (n + c * 3 ^ (m + 1)) % 3 = n % 3 := by
  rw [pow_succ' 3 m, show c * (3 * 3 ^ m) = 3 * (c * 3 ^ m) by ring, Nat.add_mul_mod_self_left]

private theorem add_mul_three_pow_succ_div3 (m n c : ℕ) :
    (n + c * 3 ^ (m + 1)) / 3 = n / 3 + c * 3 ^ m := by
  rw [pow_succ' 3 m, show c * (3 * 3 ^ m) = 3 * (c * 3 ^ m) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

private theorem fourPowMod_natCast (m k : ℕ) :
    fourPowMod m (k : ZMod (3 ^ m)) = (4 : ZMod (3 ^ (m + 1))) ^ k := by
  unfold fourPowMod
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (3 ^ m)]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))), pow_mul (4 : ZMod (3 ^ (m + 1))),
    four_pow_three_pow_zmod_one m, one_pow, one_mul]

private theorem fourPowMod_add (m : ℕ) (a b : ZMod (3 ^ m)) :
    fourPowMod m (a + b) = fourPowMod m a * fourPowMod m b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod (3 ^ m)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, fourPowMod_natCast, pow_add (4 : ZMod (3 ^ (m + 1))) a.val b.val]
  rfl

private theorem fourPowMod_val_mod3 (m : ℕ) (a : ZMod (3 ^ m)) :
    (fourPowMod m a).val % 3 = 1 := by
  unfold fourPowMod
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hcast : (4 : ZMod (3 ^ (m + 1))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  induction a.val with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem fourPowMod_injective (m : ℕ) : Function.Injective (fourPowMod m) := by
  intro a b h
  have h2a : twoPowMod m ((2 * a.val : ℕ) : ZMod (2 * 3 ^ m)) = fourPowMod m a := by
    rw [twoPowMod_natCast]
    unfold fourPowMod
    rw [pow_mul (2 : ZMod (3 ^ (m + 1))) 2 a.val]; norm_num
  have h2b : twoPowMod m ((2 * b.val : ℕ) : ZMod (2 * 3 ^ m)) = fourPowMod m b := by
    rw [twoPowMod_natCast]
    unfold fourPowMod
    rw [pow_mul (2 : ZMod (3 ^ (m + 1))) 2 b.val]; norm_num
  have h2eq : ((2 * a.val : ℕ) : ZMod (2 * 3 ^ m)) = ((2 * b.val : ℕ) : ZMod (2 * 3 ^ m)) :=
    twoPowMod_injective m (by rw [h2a, h2b, h])
  have hv := congrArg ZMod.val h2eq
  have ha_lt : 2 * a.val < 2 * 3 ^ m := by have := a.val_lt; omega
  have hb_lt : 2 * b.val < 2 * 3 ^ m := by have := b.val_lt; omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
  exact ZMod.val_injective (3 ^ m) (by omega)

private theorem fourPowMod_surj_mod3_one (m : ℕ) (z : ZMod (3 ^ (m + 1))) (hz : z.val % 3 = 1) :
    ∃ a : ZMod (3 ^ m), fourPowMod m a = z := by
  let S1 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 1)
  have hsub : Finset.image (fourPowMod m) Finset.univ ⊆ S1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fourPowMod_val_mod3 m a⟩
  have hcard_im : (Finset.image (fourPowMod m) Finset.univ).card = 3 ^ m := by
    rw [Finset.card_image_of_injective _ (fourPowMod_injective m), Finset.card_univ, ZMod.card]
  have hcard_S1 : S1.card = 3 ^ m := by
    have hbij : S1 = Finset.image (fun (j : ZMod (3 ^ m)) =>
        (3 : ZMod (3 ^ (m + 1))) * (j.val : ZMod (3 ^ (m + 1))) + 1) Finset.univ := by
      ext y
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        have hlt : y.val / 3 < 3 ^ m := by
          have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ m)), ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hd : 3 * (y.val / 3) + 1 = y.val := by omega
        have hc : ((3 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) = y := by
          rw [hd, ZMod.natCast_zmod_val]
        simpa using hc
      · rintro ⟨j, rfl⟩
        have hlt : 3 * j.val + 1 < 3 ^ (m + 1) := by
          have h := j.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (j.val : ZMod (3 ^ (m + 1))) + 1 =
            ((3 * j.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro j₁ j₂ h
      have hval : ∀ j : ZMod (3 ^ m),
          ((3 : ZMod (3 ^ (m + 1))) * (j.val : ZMod (3 ^ (m + 1))) + 1).val = 3 * j.val + 1 := by
        intro j
        have hlt : 3 * j.val + 1 < 3 ^ (m + 1) := by
          have h := j.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (j.val : ZMod (3 ^ (m + 1))) + 1 =
            ((3 * j.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval j₁, hval j₂] at hv
      exact ZMod.val_injective (3 ^ m) (by omega)
  have heq : Finset.image (fourPowMod m) Finset.univ = S1 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hcard_S1])
  have hz_im : z ∈ Finset.image (fourPowMod m) Finset.univ := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  rcases Finset.mem_image.mp hz_im with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

private theorem dft3_autocorr_real (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (k : ZMod (3 ^ m)) :
    ((∑ a : ZMod (3 ^ m), f a * f (a + k) : ℝ) : ℂ) =
      (((3 ^ m : ℕ) : ℂ)⁻¹) *
        ∑ η : ZMod (3 ^ m), ((‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) * e3 m (η * k) := by
  let fc : ZMod (3 ^ m) → ℂ := fun a => (f a : ℂ)
  have h3ne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hstar_dft : ∀ η : ZMod (3 ^ m),
      starRingEnd ℂ (dft3 m fc η) = dft3 m fc (-η) := by
    intro η
    unfold dft3
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_ofReal, e3_conj]
    congr 2; ring
  have hnorm_sq : ∀ η : ZMod (3 ^ m),
      ((‖dft3 m (fun a => (f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) = dft3 m fc (-η) * dft3 m fc η := by
    intro η
    change ((‖dft3 m fc η‖ ^ 2 : ℝ) : ℂ) = dft3 m fc (-η) * dft3 m fc η
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hstar_dft]
  simp_rw [hnorm_sq]
  have hinv_sum : ∀ x : ZMod (3 ^ m),
      ∑ η : ZMod (3 ^ m), e3 m (η * x) = if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [ZMod.card]
    · simp only [hx, ↓reduceIte]
      have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
      have hshift : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
        rw [Finset.mul_sum]
        let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
        refine Fintype.sum_equiv e _ _ fun η => ?_
        have he : e η = η + 1 := rfl
        rw [he, ← e3_add]; congr 1; ring
      have hfac : (e3 m x - 1) * ∑ η : ZMod (3 ^ m), e3 m (η * x) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  have hexpand :
      ∑ η : ZMod (3 ^ m), dft3 m fc (-η) * dft3 m fc η * e3 m (η * k) =
        ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
          fc a * fc b * ∑ η : ZMod (3 ^ m), e3 m (η * (b + k - a)) := by
    have hpt : ∀ η : ZMod (3 ^ m),
        dft3 m fc (-η) * dft3 m fc η * e3 m (η * k) =
          ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
            fc a * fc b * e3 m (η * (b + k - a)) := by
      intro η
      unfold dft3
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have he : e3 m (-η * a) * e3 m (η * b) * e3 m (η * k) = e3 m (η * (b + k - a)) := by
        rw [← e3_add, ← e3_add]; congr 1; ring
      calc fc a * e3 m (-η * a) * (fc b * e3 m (η * b)) * e3 m (η * k)
          = fc a * fc b * (e3 m (-η * a) * e3 m (η * b) * e3 m (η * k)) := by ring
        _ = fc a * fc b * e3 m (η * (b + k - a)) := by rw [he]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  simp_rw [hinv_sum]
  have hcollapse :
      ∑ a : ZMod (3 ^ m), ∑ b : ZMod (3 ^ m),
          fc a * fc b * (if b + k - a = 0 then ((3 ^ m : ℕ) : ℂ) else 0) =
        ((3 ^ m : ℕ) : ℂ) * ∑ a : ZMod (3 ^ m), fc a * fc (a - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (a - k)]
    · have h0 : (a - k) + k - a = 0 := by ring
      rw [h0]; simp; ring
    · intro b _ hne
      have hne0 : b + k - a ≠ 0 := fun h0 => hne (by linear_combination h0)
      simp [hne0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse, ← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
  have hsymm : ∑ a : ZMod (3 ^ m), fc a * fc (a - k) = ∑ a : ZMod (3 ^ m), fc a * fc (a + k) := by
    let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight (-k)
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have he : e a = a + (-k) := rfl
    rw [he, sub_eq_add_neg]
    have hadd : a + -k + k = a := by ring
    rw [hadd, mul_comm]
  rw [hsymm]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => by dsimp only [fc]; rw [Complex.ofReal_mul]

private theorem multLogKernel_eq_re_geom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (η : ZMod (3 ^ m)) :
    ((6 * (1 - p) / (2 - p) : ℝ) : ℂ) *
      ((1 - (1 - p) ^ (2 * 3 ^ m) : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (3 ^ m),
          ((p * (1 - p) ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
    ((6 * p * (1 - p) ^ 2 / (2 - p) : ℝ) : ℂ) *
      (e3 m η / (1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 m η)) := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let N := 3 ^ m
  have hr2N_ne : (1 - r ^ (2 * N) : ℝ) ≠ 0 := by
    have hlt : r ^ (2 * N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  have hr2N_neC : ((1 - r ^ (2 * N) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr2N_ne
  let z : ℂ := ((r ^ 2 : ℝ) : ℂ) * e3 m η
  have hz_norm_lt1 : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hr0), e3_norm, mul_one]
    nlinarith
  have hz_ne1 : z ≠ 1 := by
    intro h1; rw [h1, norm_one] at hz_norm_lt1; linarith
  have h1mz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
  have hzN : z ^ N = ((r ^ (2 * N) : ℝ) : ℂ) := by
    dsimp only [z]
    rw [mul_pow]
    have heN : (e3 m η) ^ N = 1 := by
      have hpow : ∀ t : ℕ, (e3 m η) ^ t = e3 m ((t : ZMod (3 ^ m)) * η) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
            rw [pow_succ, iht, ← e3_add]
            congr 1; push_cast; ring
      rw [hpow N]
      have hNz : (N : ZMod (3 ^ m)) = 0 := ZMod.natCast_self (3 ^ m)
      rw [hNz, zero_mul, e3_zero]
    rw [heN, mul_one, ← Complex.ofReal_pow, ← pow_mul]
  have hterm : ∀ k : ℕ,
      ((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
        ((p * r : ℝ) : ℂ) * e3 m η * z ^ k := by
    intro k
    have hek : e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) = e3 m η * (e3 m η) ^ k := by
      have hpow : ∀ t : ℕ, (e3 m η) ^ t = e3 m (η * (t : ZMod (3 ^ m))) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
            rw [pow_succ, iht, ← e3_add]; congr 1; push_cast; ring
      rw [hpow k, ← e3_add]; congr 1; push_cast; ring
    rw [hek]
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul, pow_succ r (2 * k)]
    push_cast; ring
  change ((6 * r / (2 - p) : ℝ) : ℂ) * ((1 - r ^ (2 * N) : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.range N, ((p * r ^ (2 * k + 1) : ℝ) : ℂ) *
        e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) = _
  simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hz_ne1, hzN]
  have hfrac : (((r ^ (2 * N) : ℝ) : ℂ) - 1) / (z - 1) =
      ((1 - r ^ (2 * N) : ℝ) : ℂ) / (1 - z) := by
    have hzne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    field_simp [hzne, h1mz_ne]
    push_cast; ring
  rw [hfrac]
  dsimp only [z, r, N]
  push_cast
  have h2p_ne : (2 : ℂ) - (p : ℂ) ≠ 0 := by
    have : (2 - p : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hr2N_neC' : (1 : ℂ) - (1 - (p : ℂ)) ^ (2 * 3 ^ m) ≠ 0 := by
    simpa [r, N] using hr2N_neC
  have h1mz_ne' : 1 - (1 - (p : ℂ)) ^ 2 * e3 m η ≠ 0 := by
    simpa [z, r] using h1mz_ne
  field_simp [h2p_ne, hr2N_neC', h1mz_ne']

private theorem re_e3_div_one_sub_mul_e3 (r : ℝ) (m : ℕ)
    (η : ZMod (3 ^ m)) :
    (e3 m η / (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η)).re =
      (Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) - r ^ 2) /
        (1 + r ^ 4 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) := by
  set θ : ℝ := 2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)
  have he : e3 m η = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hden_eq : 1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η =
      ((1 - r ^ 2 * Real.cos θ : ℝ) : ℂ) + ((-(r ^ 2 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [he]; push_cast; ring
  have hden_ns : Complex.normSq (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η) =
      1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ := by
    rw [hden_eq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    calc (1 - r ^ 2 * Real.cos θ) * (1 - r ^ 2 * Real.cos θ) +
          -(r ^ 2 * Real.sin θ) * -(r ^ 2 * Real.sin θ)
        = 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 1 + r ^ 4 - 2 * r ^ 2 * Real.cos θ := by rw [hsc]; ring
  have hdiv_re : (e3 m η / (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η)).re =
      (e3 m η * starRingEnd ℂ (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η)).re /
        Complex.normSq (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η) := by
    rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hdiv_re, hden_ns]
  congr 1
  rw [hden_eq, he]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- **UNIVERSAL 1-STEP MARKOV-`L^2` TO MULTIPLICATIVE-FOURIER KERNEL IDENTITY (`[IS1A]`)**:
For ANY `p ∈ (0, 1)`, ANY `m : ℕ`, ANY `μ_prev : ZMod (3^m) → ℝ`, and ANY `μ_next : ZMod (3^(m+1)) → ℝ`
satisfying `μ_next x = (1 - p) μ_next (2 x) + p · [x ≡ 1 mod 3] μ_prev (x / 3)`:
1. Exact `4^k`-autocorrelation formula in `ZMod (3^m)`, AND
2. Exact multiplicative-DFT formula:
   `3^(m+1) ∑ μ_next^2 - Λ(3, p) · 3^m ∑ μ_prev^2 = ∑ η : ZMod (3^m), ‖dft3 m (multLogVec m μ_prev) η‖^2 · multLogKernel p (2π η / 3^m)`! -/
theorem markovStepL2_eq_multLog_dft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ_prev : ZMod (3 ^ m) → ℝ) (μ_next : ZMod (3 ^ (m + 1)) → ℝ)
    (hstep : ∀ x : ZMod (3 ^ (m + 1)),
      μ_next x = (1 - p) * μ_next (2 * x) +
        p * if x.val % 3 = 1 then μ_prev ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) :
    (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2) -
      apCriticalityLambda 3 p * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2) =
    ∑ η : ZMod (3 ^ m),
      ‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 *
        multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  let L := 2 * 3 ^ m
  have hden_ne : 1 - r ^ L ≠ 0 := by
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  let g : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
    if z.val % 3 = 1 then μ_prev ((z.val / 3 : ℕ) : ZMod (3 ^ m)) else 0
  -- Step 1: Closed-form finite-sum expression for μ_next x!
  have hμ_eq : ∀ x : ZMod (3 ^ (m + 1)),
      μ_next x = (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L,
        p * r ^ j * g ((2 : ZMod (3 ^ (m + 1))) ^ j * x) := by
    have hiter : ∀ k : ℕ, ∀ x : ZMod (3 ^ (m + 1)),
        μ_next x = (∑ j ∈ Finset.range k, p * r ^ j * g ((2 : ZMod (3 ^ (m + 1))) ^ j * x)) +
          r ^ k * μ_next ((2 : ZMod (3 ^ (m + 1))) ^ k * x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
          intro x
          rw [Finset.sum_range_succ, add_assoc]
          have hs := hstep ((2 : ZMod (3 ^ (m + 1))) ^ k * x)
          have h2m : (2 : ZMod (3 ^ (m + 1))) * ((2 : ZMod (3 ^ (m + 1))) ^ k * x) =
              (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
            rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
          rw [h2m] at hs
          have hmul := congrArg (r ^ k * ·) hs
          have hrhs :
              r ^ k * (r * μ_next ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) +
                  p * g ((2 : ZMod (3 ^ (m + 1))) ^ k * x)) =
                p * r ^ k * g ((2 : ZMod (3 ^ (m + 1))) ^ k * x) +
                  r ^ (k + 1) * μ_next ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) := by
            rw [pow_succ r k]; ring
          change r ^ k * μ_next ((2 : ZMod (3 ^ (m + 1))) ^ k * x) =
              r ^ k * (r * μ_next ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) +
                p * g ((2 : ZMod (3 ^ (m + 1))) ^ k * x)) at hmul
          rw [hrhs] at hmul
          rw [← hmul]
          exact ih x
    intro x
    have hL := hiter L x
    rw [two_pow_two_mul_three_pow_zmod m, one_mul] at hL
    have hfac : (1 - r ^ L) * μ_next x =
        ∑ j ∈ Finset.range L, p * r ^ j * g ((2 : ZMod (3 ^ (m + 1))) ^ j * x) := by
      linarith
    calc μ_next x = (1 - r ^ L)⁻¹ * ((1 - r ^ L) * μ_next x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
      _ = (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, p * r ^ j * g ((2 : ZMod (3 ^ (m + 1))) ^ j * x) := by
            rw [hfac]
  -- Step 2: Square hstep and sum over ZMod (3^(m+1))!
  let eMul2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun x => 2 * x
      invFun := fun x => inv2ModThreePow (m + 1) * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
  have hsum2 : ∑ x : ZMod (3 ^ (m + 1)), (μ_next (2 * x)) ^ 2 =
      ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 :=
    Fintype.sum_equiv eMul2 _ _ fun _ => rfl
  have hsum_g2 : ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2 = ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2 := by
    have hfilt : ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2 =
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 1),
          (μ_prev ((x.val / 3 : ℕ) : ZMod (3 ^ m))) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [g]; split_ifs <;> simp
    rw [hfilt]
    refine (Finset.sum_bij (fun (y : ZMod (3 ^ m)) _ =>
        (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1) ?_ ?_ ?_ ?_).symm
    · intro y _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
        have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro y₁ _ y₂ _ h
      have hval : ∀ y : ZMod (3 ^ m),
          ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1).val = 3 * y.val + 1 := by
        intro y
        have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
          have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
            ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval y₁, hval y₂] at hv
      exact ZMod.val_injective (3 ^ m) (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlt : x.val / 3 < 3 ^ m := by
        have h := x.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (x.val / 3) + 1 = x.val := by omega
      have hc : ((3 * (x.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) = x := by
        rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro y _
      have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
        have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdiv : (3 * y.val + 1) / 3 = y.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
  have hsq_sum :
      ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 =
        r ^ 2 * ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 +
        p ^ 2 * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2 +
        2 * p * r * ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) := by
    have hpt : ∀ x : ZMod (3 ^ (m + 1)),
        (μ_next x) ^ 2 = r ^ 2 * (μ_next (2 * x)) ^ 2 + p ^ 2 * (g x) ^ 2 +
          2 * p * r * (g x * μ_next (2 * x)) := by
      intro x; rw [hstep x]; dsimp only [r, g]; ring
    calc ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2
        = ∑ x : ZMod (3 ^ (m + 1)),
            (r ^ 2 * (μ_next (2 * x)) ^ 2 + p ^ 2 * (g x) ^ 2 +
              2 * p * r * (g x * μ_next (2 * x))) := Finset.sum_congr rfl fun x _ => hpt x
      _ = r ^ 2 * ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 +
          p ^ 2 * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2 +
          2 * p * r * ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hsum2, hsum_g2]
  have hdiff_cross :
      (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2) -
        apCriticalityLambda 3 p * (((3 ^ m : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2) =
      (2 * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) := by
    unfold apCriticalityLambda
    have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    have h1mr2 : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
    have hden_p : p * (2 - p) ≠ 0 := mul_ne_zero hp0.ne' h2p_pos.ne'
    have hsolve : ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 =
        (p / (2 - p)) * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2 +
        (2 * r / (2 - p)) * ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) := by
      have h1 : (p * (2 - p)) * ∑ x : ZMod (3 ^ (m + 1)), (μ_next x) ^ 2 =
          p ^ 2 * ∑ y : ZMod (3 ^ m), (μ_prev y) ^ 2 +
          2 * p * r * ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) := by
        linarith [hsq_sum, h1mr2]
      field_simp [h2p_pos.ne']
      nlinarith
    rw [hsolve, h3p]; field_simp [h2p_pos.ne']; ring
  -- Step 3: Express ∑_x g x * μ_next (2 * x) as exact 4^k-autocorrelation sum on ZMod (3^m)!
  have hcross_autocorr :
      ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) =
        (1 - r ^ L)⁻¹ * ∑ k ∈ Finset.range (3 ^ m),
          p * r ^ (2 * k + 1) *
            ∑ a : ZMod (3 ^ m), multLogVec m μ_prev a * multLogVec m μ_prev (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) := by
    have hrew1 : ∑ x : ZMod (3 ^ (m + 1)), g x * μ_next (2 * x) =
        (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L,
          p * r ^ j * ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x) := by
      have hpt : ∀ x : ZMod (3 ^ (m + 1)),
          g x * μ_next (2 * x) =
            (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L,
              p * r ^ j * (g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x)) := by
        intro x
        rw [hμ_eq (2 * x), mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h2j : (2 : ZMod (3 ^ (m + 1))) ^ j * (2 * x) = (2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) j]; ring
        rw [h2j]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hrew1]
    congr 1
    -- Split range (2 * 3^m) into even j = 2*k (vanish since 2^(2k+1)*1 ≡ 2 mod 3 ≠ 1!) and odd j = 2*k + 1!
    have hpair : ∑ j ∈ Finset.range (2 * 3 ^ m),
          p * r ^ j * ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (j + 1) * x) =
        ∑ k ∈ Finset.range (3 ^ m),
          (p * r ^ (2 * k) * ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 1) * x) +
           p * r ^ (2 * k + 1) * ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 2) * x)) := by
      have hsum_even_odd : ∀ N : ℕ, ∀ f : ℕ → ℝ,
          ∑ j ∈ Finset.range (2 * N), f j = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
        intro N f
        induction N with
        | zero => simp
        | succ N ih =>
            rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      exact hsum_even_odd (3 ^ m) _
    rw [hpair]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heven_zero : ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 1) * x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      dsimp only [g]
      by_cases hx : x.val % 3 = 1
      · have h2p_all : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := by
          intro n
          induction n with
          | zero => decide
          | succ n ihn =>
              rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ihn]; norm_num
        have h2p : 2 ^ (2 * k + 1) % 3 = 2 := h2p_all k
        have hm : ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 1) * x).val % 3 = 2 := by
          have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          have hc : (2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 1) * x =
              ((2 ^ (2 * k + 1) * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, h2p, hx]
        have hne : ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 1) * x).val % 3 ≠ 1 := by omega
        simp [hx, hne]
      · simp [hx]
    rw [heven_zero, mul_zero, zero_add]
    congr 1
    -- Reindex x ≡ 1 mod 3 via a ↦ fourPowMod m a!
    have hfilt : ∑ x : ZMod (3 ^ (m + 1)), g x * g ((2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 2) * x) =
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 1),
          g x * g ((4 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h4k : (2 : ZMod (3 ^ (m + 1))) ^ (2 * k + 2) = (4 : ZMod (3 ^ (m + 1))) ^ (k + 1) := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul (2 : ZMod (3 ^ (m + 1))) 2 (k + 1)]
        norm_num
      rw [h4k]
      by_cases hx : x.val % 3 = 1
      · simp [hx]
      · simp [g, hx]
    rw [hfilt]
    refine (Finset.sum_bij (fun (a : ZMod (3 ^ m)) _ => fourPowMod m a) ?_ ?_ ?_ ?_).symm
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fourPowMod_val_mod3 m a⟩
    · intro a₁ _ a₂ _ h; exact fourPowMod_injective m h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨a, ha⟩ := fourPowMod_surj_mod3_one m x hx
      exact ⟨a, Finset.mem_univ a, ha⟩
    · intro a _
      have hmul : (4 : ZMod (3 ^ (m + 1))) ^ (k + 1) * fourPowMod m a =
          fourPowMod m (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) := by
        rw [fourPowMod_add, fourPowMod_natCast, mul_comm]
      rw [hmul]
      dsimp only [g, multLogVec]
      simp only [fourPowMod_val_mod3, ↓reduceIte]
  -- Step 4: Substitute dft3_autocorr_real and multLogKernel_eq_re_geom and take real part!
  rw [hdiff_cross, hcross_autocorr]
  have hC :
      ((((2 * r / (2 - p)) * ((3 ^ (m + 1) : ℕ) : ℝ) *
          ((1 - r ^ L)⁻¹ * ∑ k ∈ Finset.range (3 ^ m),
            p * r ^ (2 * k + 1) *
              ∑ a : ZMod (3 ^ m),
                multLogVec m μ_prev a * multLogVec m μ_prev (a + ((k + 1 : ℕ) : ZMod (3 ^ m)))) : ℝ) : ℂ)) =
      ∑ η : ZMod (3 ^ m),
        ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
          (((6 * p * r ^ 2 / (2 - p) : ℝ) : ℂ) *
            (e3 m η / (1 - ((r ^ 2 : ℝ) : ℂ) * e3 m η))) := by
    have h3p : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
      have h : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; exact_mod_cast h
    have h3ne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sum]
    have hinner : ∀ k ∈ Finset.range (3 ^ m),
        ((p * r ^ (2 * k + 1) *
            ∑ a : ZMod (3 ^ m),
              multLogVec m μ_prev a * multLogVec m μ_prev (a + ((k + 1 : ℕ) : ZMod (3 ^ m))) : ℝ) : ℂ) =
          (((3 ^ m : ℕ) : ℂ)⁻¹) * ∑ η : ZMod (3 ^ m),
            ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
              (((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))) := by
      intro k _
      rw [Complex.ofReal_mul, dft3_autocorr_real, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
    have hpull_coeff :
        ((2 * r / (2 - p) : ℝ) : ℂ) * ((3 ^ (m + 1) : ℕ) : ℂ) *
          (((1 - r ^ L : ℝ) : ℂ)⁻¹ * (((3 ^ m : ℕ) : ℂ)⁻¹ *
            ∑ η : ZMod (3 ^ m), ∑ k ∈ Finset.range (3 ^ m),
              ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
                (((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))))) =
        ∑ η : ZMod (3 ^ m),
          ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
            (((6 * r / (2 - p) : ℝ) : ℂ) * ((1 - r ^ L : ℝ) : ℂ)⁻¹ *
              ∑ k ∈ Finset.range (3 ^ m),
                ((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))) := by
      rw [h3p]
      have hsc : ((2 * r / (2 - p) : ℝ) : ℂ) * (3 * ((3 ^ m : ℕ) : ℂ)) *
          (((1 - r ^ L : ℝ) : ℂ)⁻¹ * ((3 ^ m : ℕ) : ℂ)⁻¹) =
          ((6 * r / (2 - p) : ℝ) : ℂ) * ((1 - r ^ L : ℝ) : ℂ)⁻¹ := by
        have h6 : ((2 * r / (2 - p) : ℝ) : ℂ) * 3 = ((6 * r / (2 - p) : ℝ) : ℂ) := by
          push_cast; ring
        calc ((2 * r / (2 - p) : ℝ) : ℂ) * (3 * ((3 ^ m : ℕ) : ℂ)) *
                (((1 - r ^ L : ℝ) : ℂ)⁻¹ * ((3 ^ m : ℕ) : ℂ)⁻¹)
            = (((2 * r / (2 - p) : ℝ) : ℂ) * 3) * ((1 - r ^ L : ℝ) : ℂ)⁻¹ *
                (((3 ^ m : ℕ) : ℂ) * ((3 ^ m : ℕ) : ℂ)⁻¹) := by ring
          _ = ((6 * r / (2 - p) : ℝ) : ℂ) * ((1 - r ^ L : ℝ) : ℂ)⁻¹ := by
                rw [h6, mul_inv_cancel₀ h3ne, mul_one]
      have hrearr :
          ((2 * r / (2 - p) : ℝ) : ℂ) * (3 * ((3 ^ m : ℕ) : ℂ)) *
            (((1 - r ^ L : ℝ) : ℂ)⁻¹ * (((3 ^ m : ℕ) : ℂ)⁻¹ *
              ∑ η : ZMod (3 ^ m), ∑ k ∈ Finset.range (3 ^ m),
                ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
                  (((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))))) =
          (((2 * r / (2 - p) : ℝ) : ℂ) * (3 * ((3 ^ m : ℕ) : ℂ)) *
            (((1 - r ^ L : ℝ) : ℂ)⁻¹ * ((3 ^ m : ℕ) : ℂ)⁻¹)) *
            ∑ η : ZMod (3 ^ m), ∑ k ∈ Finset.range (3 ^ m),
              ((‖dft3 m (fun a => (multLogVec m μ_prev a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
                (((p * r ^ (2 * k + 1) : ℝ) : ℂ) * e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m)))) := by ring
      rw [hrearr, hsc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [Complex.ofReal_natCast, hpull_coeff]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only [r, L]
    rw [multLogKernel_eq_re_geom hp0 hp1 m η]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_e3_div_one_sub_mul_e3 r m η]
  unfold multLogKernel; dsimp only [r]

/-- Exact 1-step `L^2` to multiplicative-Fourier identity for BOTH `syrMeasureP p` (`V ≥ 1`) AND
`shiftedSyrMeasureP p` (`V ≥ 0`) (`∀ p ∈ (0, 1), ∀ m : ℕ`)! -/
theorem syrL2P_and_shifted_step_eq_multLog_dft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (syrL2P p (m + 1) - apCriticalityLambda 3 p * syrL2P p m =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (multLogVec m (syrMeasureP p m) a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) ∧
    (shiftedSyrL2P p (m + 1) - apCriticalityLambda 3 p * shiftedSyrL2P p m =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (multLogVec m (shiftedSyrMeasureP p m) a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) := by
  refine ⟨?_, ?_⟩
  · -- Reduce syrMeasureP (V ≥ 1) to V ≥ 0 via the exact bijection y ↦ inv2 * y!
    let v : ZMod (3 ^ (m + 1)) → ℝ := fun y => syrMeasureP p (m + 1) (inv2ModThreePow (m + 1) * y)
    have hv_step : ∀ y : ZMod (3 ^ (m + 1)),
        v y = (1 - p) * v (2 * y) +
          p * if y.val % 3 = 1 then syrMeasureP p m ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
      intro y
      have hs := syrMeasureP_step_eq hp0 hp1 m (inv2ModThreePow (m + 1) * y)
      have h2i : (2 : ZMod (3 ^ (m + 1))) * (inv2ModThreePow (m + 1) * y) = y := by
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      have h2v : inv2ModThreePow (m + 1) * (2 * y) = y := by
        rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      dsimp only [v]
      rw [h2i] at hs
      rw [h2v]
      exact hs
    have hv_l2 : ∑ y : ZMod (3 ^ (m + 1)), (v y) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (syrMeasureP p (m + 1) x) ^ 2 := by
      let eInv2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
        { toFun := fun y => inv2ModThreePow (m + 1) * y
          invFun := fun x => 2 * x
          left_inv := fun y => by
            dsimp only
            rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
          right_inv := fun x => by
            dsimp only
            rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul] }
      exact Fintype.sum_equiv eInv2 _ _ fun _ => rfl
    have hmain := markovStepL2_eq_multLog_dft hp0 hp1 m (syrMeasureP p m) v hv_step
    rw [hv_l2] at hmain
    exact hmain
  · exact markovStepL2_eq_multLog_dft hp0 hp1 m (shiftedSyrMeasureP p m) (shiftedSyrMeasureP p (m + 1))
      (shiftedSyrMeasureP_step_eq hp0 hp1 m)

/-- Exact projective marginal consistency for ANY `V ≥ 1` or `V ≥ 0` `p`-Syracuse chain:
`∑_{c : Fin 3} μ_{m+1}(y.val + c · 3^m) = μ_m(y)`! -/
private theorem markov_marginal_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (μ₁ : ZMod (3 ^ (m + 1)) → ℝ) (μ₂ : ZMod (3 ^ (m + 2)) → ℝ)
    (μ₀ : ZMod (3 ^ m) → ℝ)
    (hstep1 : ∀ y : ZMod (3 ^ (m + 1)),
      μ₁ y = (1 - p) * μ₁ (2 * y) +
        p * if y.val % 3 = 1 then μ₀ ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0)
    (hstep2 : ∀ x : ZMod (3 ^ (m + 2)),
      μ₂ x = (1 - p) * μ₂ (2 * x) +
        p * if x.val % 3 = 1 then μ₁ ((x.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) else 0)
    (hmarg1 : ∀ y : ZMod (3 ^ m),
      ∑ c : Fin 3, μ₁ ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = μ₀ y) :
    ∀ y : ZMod (3 ^ (m + 1)),
      ∑ c : Fin 3, μ₂ ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = μ₁ y := by
  let M : ZMod (3 ^ (m + 1)) → ℝ := fun y =>
    ∑ c : Fin 3, μ₂ ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))
  have hM_step : ∀ y : ZMod (3 ^ (m + 1)),
      M y = (1 - p) * M (2 * y) +
        p * if y.val % 3 = 1 then μ₀ ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
    intro y
    dsimp only [M]
    have hpt : ∀ c : Fin 3,
        μ₂ ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
          (1 - p) * μ₂ (2 * ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))) +
          p * (if y.val % 3 = 1 then
            μ₁ (((y.val / 3 + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
          else 0) := by
      intro c
      have hlt : y.val + c.val * 3 ^ (m + 1) < 3 ^ (m + 2) := by
        have hy := y.val_lt; have hc := c.isLt
        have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        nlinarith
      have hval : ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))).val =
          y.val + c.val * 3 ^ (m + 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hmod : (y.val + c.val * 3 ^ (m + 1)) % 3 = y.val % 3 :=
        add_mul_three_pow_succ_mod3 m y.val c.val
      have hdiv : (y.val + c.val * 3 ^ (m + 1)) / 3 = y.val / 3 + c.val * 3 ^ m :=
        add_mul_three_pow_succ_div3 m y.val c.val
      have hs := hstep2 ((y.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))
      rw [hval, hmod, hdiv] at hs
      exact hs
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      -- Biject c ∈ Fin 3 via (2 * y).val + c' * 3^(m+1) = 2 * (y.val + c * 3^(m+1)) mod 3^(m+2)!
      have h2y_val : (2 * y).val = (2 * y.val) % 3 ^ (m + 1) := by
        have hc : 2 * y = ((2 * y.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      let q : ℕ := (2 * y.val) / 3 ^ (m + 1)
      have h2y_eq : 2 * y.val = (2 * y).val + q * 3 ^ (m + 1) := by
        rw [h2y_val]; dsimp only [q]; linarith [Nat.div_add_mod (2 * y.val) (3 ^ (m + 1))]
      let e3 : Fin 3 ≃ Fin 3 :=
        { toFun := fun c => ⟨(2 * c.val + q) % 3, Nat.mod_lt _ (by decide)⟩
          invFun := fun d => ⟨(2 * (d.val + 3 - q % 3)) % 3, Nat.mod_lt _ (by decide)⟩
          left_inv := fun c => by
            apply Fin.ext; dsimp only; have := c.isLt; omega
          right_inv := fun d => by
            apply Fin.ext; dsimp only; have := d.isLt; omega }
      refine Fintype.sum_equiv e3 _ _ fun c => ?_
      congr 1
      have hmod3 : ∃ t : ℕ, 2 * c.val + q = (e3 c).val + 3 * t := by
        refine ⟨(2 * c.val + q) / 3, ?_⟩
        dsimp only [e3, Equiv.coe_fn_mk]
        omega
      rcases hmod3 with ⟨t, ht⟩
      have hnat : 2 * (y.val + c.val * 3 ^ (m + 1)) =
          ((2 * y).val + (e3 c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by
        have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        calc 2 * (y.val + c.val * 3 ^ (m + 1))
            = 2 * y.val + 2 * c.val * 3 ^ (m + 1) := by ring
          _ = (2 * y).val + (2 * c.val + q) * 3 ^ (m + 1) := by rw [h2y_eq]; ring
          _ = (2 * y).val + ((e3 c).val + 3 * t) * 3 ^ (m + 1) := by rw [ht]
          _ = ((2 * y).val + (e3 c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by rw [h3p]; ring
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
      conv_rhs at hcast => rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 2)), mul_zero, add_zero]
      simpa [Nat.cast_mul] using hcast
    · congr 1
      by_cases hy : y.val % 3 = 1
      · simp only [hy, ↓reduceIte]
        have hdiv_lt : y.val / 3 < 3 ^ m := by
          have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hval_div : (((y.val / 3 : ℕ) : ZMod (3 ^ m)).val) = y.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        have hm := hmarg1 ((y.val / 3 : ℕ) : ZMod (3 ^ m))
        rw [hval_div] at hm
        exact hm
      · simp [hy]
  -- Uniqueness of d(y) = M y - μ₁ y satisfying d(y) = (1 - p) d(2 y)!
  let d : ZMod (3 ^ (m + 1)) → ℝ := fun y => M y - μ₁ y
  have hd_step : ∀ y, d y = (1 - p) * d (2 * y) := fun y => by
    dsimp only [d]; linarith [hM_step y, hstep1 y]
  have hd_pow : ∀ k : ℕ, ∀ y : ZMod (3 ^ (m + 1)),
      d y = (1 - p) ^ k * d ((2 : ZMod (3 ^ (m + 1))) ^ k * y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ihk =>
        intro y
        rw [hd_step y, ihk (2 * y), pow_succ' (1 - p) k]
        have h2m : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * y) = (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * y := by
          rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
        rw [h2m]; ring
  intro y
  have hper := hd_pow (2 * 3 ^ m) y
  rw [two_pow_two_mul_three_pow_zmod m, one_mul] at hper
  have hlt : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
  have h0 : d y = 0 := by nlinarith
  exact sub_eq_zero.mp h0

theorem syrMeasureP_marginal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (y : ZMod (3 ^ m)) :
    ∑ c : Fin 3, syrMeasureP p (m + 1) ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
      syrMeasureP p m y := by
  induction m with
  | zero =>
      have hy0 : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
      subst hy0
      have hval0 : (0 : ZMod (3 ^ 0)).val = 0 := rfl
      have hrhs : syrMeasureP p 0 0 = 1 := rfl
      rw [hval0, hrhs]
      have hsimp : ∑ c : Fin 3, syrMeasureP p 1 ((0 + c.val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) =
          ∑ c : Fin 3, syrMeasureP p 1 (c.val : ZMod (3 ^ 1)) :=
        Finset.sum_congr rfl fun c _ => by simp
      have hsum1 := syrMeasureP_sum_eq_one hp0 hp1 1
      have hbij : ∑ c : Fin 3, syrMeasureP p 1 (c.val : ZMod (3 ^ 1)) =
          ∑ x : ZMod (3 ^ 1), syrMeasureP p 1 x := by
        let e : Fin 3 ≃ ZMod (3 ^ 1) :=
          { toFun := fun c => (c.val : ZMod (3 ^ 1))
            invFun := fun x => ⟨x.val, x.val_lt⟩
            left_inv := fun c => by apply Fin.ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]
            right_inv := fun x => by simp }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hsimp, hbij, hsum1]
  | succ m ih =>
      -- Directly prove the exact V ≥ 1 marginal recurrence on ZMod (3^(m+1))!
      let M : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
        ∑ c : Fin 3, syrMeasureP p (m + 2) ((z.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))
      have hM_step : ∀ z : ZMod (3 ^ (m + 1)),
          M z = (1 - p) * M (2 * z) +
            p * if ((2 : ZMod (3 ^ (m + 1))) * z).val % 3 = 1 then
              syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * z).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0 := by
        intro z
        have h2z_val : (2 * z).val = (2 * z.val) % 3 ^ (m + 1) := by
          have hc : 2 * z = ((2 * z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        let q : ℕ := (2 * z.val) / 3 ^ (m + 1)
        have h2z_eq : 2 * z.val = (2 * z).val + q * 3 ^ (m + 1) := by
          rw [h2z_val]; dsimp only [q]; linarith [Nat.div_add_mod (2 * z.val) (3 ^ (m + 1))]
        let e3 : Fin 3 ≃ Fin 3 :=
          { toFun := fun c => ⟨(2 * c.val + q) % 3, Nat.mod_lt _ (by decide)⟩
            invFun := fun d => ⟨(2 * (d.val + 3 - q % 3)) % 3, Nat.mod_lt _ (by decide)⟩
            left_inv := fun c => by apply Fin.ext; dsimp only; have := c.isLt; omega
            right_inv := fun d => by apply Fin.ext; dsimp only; have := d.isLt; omega }
        have h2_lift : ∀ c : Fin 3,
            (2 : ZMod (3 ^ (m + 2))) * ((z.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
              (((2 * z).val + (e3 c).val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
          intro c
          have hmod3 : ∃ t : ℕ, 2 * c.val + q = (e3 c).val + 3 * t := by
            refine ⟨(2 * c.val + q) / 3, ?_⟩
            dsimp only [e3, Equiv.coe_fn_mk]; omega
          rcases hmod3 with ⟨t, ht⟩
          have hnat : 2 * (z.val + c.val * 3 ^ (m + 1)) =
              ((2 * z).val + (e3 c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by
            have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
            calc 2 * (z.val + c.val * 3 ^ (m + 1))
                = 2 * z.val + 2 * c.val * 3 ^ (m + 1) := by ring
              _ = (2 * z).val + (2 * c.val + q) * 3 ^ (m + 1) := by rw [h2z_eq]; ring
              _ = (2 * z).val + ((e3 c).val + 3 * t) * 3 ^ (m + 1) := by rw [ht]
              _ = ((2 * z).val + (e3 c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by rw [h3p]; ring
          have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
          conv_rhs at hcast => rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 2)), mul_zero, add_zero]
          simpa [Nat.cast_mul] using hcast
        dsimp only [M]
        have hpt : ∀ c : Fin 3,
            syrMeasureP p (m + 2) ((z.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
              (1 - p) * syrMeasureP p (m + 2) (((2 * z).val + (e3 c).val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) +
              p * (if (2 * z).val % 3 = 1 then
                syrMeasureP p (m + 1) ((((2 * z).val / 3 + (e3 c).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
              else 0) := by
          intro c
          have hs := syrMeasureP_step_eq hp0 hp1 (m + 1) ((z.val + c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))
          rw [h2_lift c] at hs
          have hlt : (2 * z).val + (e3 c).val * 3 ^ (m + 1) < 3 ^ (m + 2) := by
            have hy := (2 * z).val_lt; have hc := (e3 c).isLt
            have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); nlinarith
          have hval : (((2 * z).val + (e3 c).val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))).val =
              (2 * z).val + (e3 c).val * 3 ^ (m + 1) := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hmod : ((2 * z).val + (e3 c).val * 3 ^ (m + 1)) % 3 = (2 * z).val % 3 :=
            add_mul_three_pow_succ_mod3 m (2 * z).val (e3 c).val
          have hdiv : ((2 * z).val + (e3 c).val * 3 ^ (m + 1)) / 3 = (2 * z).val / 3 + (e3 c).val * 3 ^ m :=
            add_mul_three_pow_succ_div3 m (2 * z).val (e3 c).val
          rw [hval, hmod, hdiv] at hs
          exact hs
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1; exact Fintype.sum_equiv e3 _ _ fun _ => rfl
        · congr 1
          by_cases hz : (2 * z).val % 3 = 1
          · simp only [hz, ↓reduceIte]
            have hdiv_lt : (2 * z).val / 3 < 3 ^ m := by
              have h := (2 * z).val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
            have hval_div : ((((2 * z).val / 3 : ℕ) : ZMod (3 ^ m)).val) = (2 * z).val / 3 := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
            have hre := Fintype.sum_equiv e3
              (fun c => syrMeasureP p (m + 1) ((((2 * z).val / 3 + (e3 c).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))))
              (fun d => syrMeasureP p (m + 1) ((((2 * z).val / 3 + d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))))
              (fun _ => rfl)
            rw [hre]
            have hm := ih (((2 * z).val / 3 : ℕ) : ZMod (3 ^ m))
            rw [hval_div] at hm
            exact hm
          · simp [hz]
      let d : ZMod (3 ^ (m + 1)) → ℝ := fun z => M z - syrMeasureP p (m + 1) z
      have hd_step : ∀ z, d z = (1 - p) * d (2 * z) := fun z => by
        dsimp only [d]; linarith [hM_step z, syrMeasureP_step_eq hp0 hp1 m z]
      have hd_pow : ∀ k : ℕ, ∀ z : ZMod (3 ^ (m + 1)),
          d z = (1 - p) ^ k * d ((2 : ZMod (3 ^ (m + 1))) ^ k * z) := by
        intro k
        induction k with
        | zero => intro z; simp
        | succ k ihk =>
            intro z
            rw [hd_step z, ihk (2 * z), pow_succ' (1 - p) k]
            have h2m : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * z) = (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z := by
              rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
            rw [h2m]; ring
      have hper := hd_pow (2 * 3 ^ m) y
      rw [two_pow_two_mul_three_pow_zmod m, one_mul] at hper
      have hlt : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
      have h0 : d y = 0 := by nlinarith
      exact sub_eq_zero.mp h0

theorem shiftedSyrMeasureP_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∑ x : ZMod (3 ^ m), shiftedSyrMeasureP p m x = 1 := by
  induction m with
  | zero =>
      rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
      · simp [shiftedSyrMeasureP]
      · intro b _ hb; exact absurd (Subsingleton.elim (α := ZMod 1) b 0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
      let eMul2 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
        { toFun := fun x => 2 * x
          invFun := fun x => inv2ModThreePow (m + 1) * x
          left_inv := fun x => by
            dsimp only
            rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
          right_inv := fun x => by
            dsimp only
            rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
      have hsum2 : ∑ x : ZMod (3 ^ (m + 1)), shiftedSyrMeasureP p (m + 1) (2 * x) =
          ∑ x : ZMod (3 ^ (m + 1)), shiftedSyrMeasureP p (m + 1) x :=
        Fintype.sum_equiv eMul2 _ _ fun _ => rfl
      have hsum_g : ∑ x : ZMod (3 ^ (m + 1)),
            (if x.val % 3 = 1 then shiftedSyrMeasureP p m ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) =
          ∑ y : ZMod (3 ^ m), shiftedSyrMeasureP p m y := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (y : ZMod (3 ^ m)) _ =>
            (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1) ?_ ?_ ?_ ?_).symm
        · intro y _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
            have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
              ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro y₁ _ y₂ _ h
          have hval : ∀ y : ZMod (3 ^ m),
              ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1).val = 3 * y.val + 1 := by
            intro y
            have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
              have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
            have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
                ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
            rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hv := congrArg ZMod.val h
          rw [hval y₁, hval y₂] at hv
          exact ZMod.val_injective (3 ^ m) (by omega)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hlt : x.val / 3 < 3 ^ m := by
            have h := x.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hd : 3 * (x.val / 3) + 1 = x.val := by omega
          have hc : ((3 * (x.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) = x := by
            rw [hd, ZMod.natCast_zmod_val]
          simpa using hc
        · intro y _
          have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
            have h := y.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          have hc : (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) + 1 =
              ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; ring
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hdiv : (3 * y.val + 1) / 3 = y.val := by omega
          rw [hdiv, ZMod.natCast_zmod_val]
      have htot : ∑ x : ZMod (3 ^ (m + 1)), shiftedSyrMeasureP p (m + 1) x =
          (1 - p) * ∑ x : ZMod (3 ^ (m + 1)), shiftedSyrMeasureP p (m + 1) x +
          p * ∑ y : ZMod (3 ^ m), shiftedSyrMeasureP p m y := by
        conv_lhs =>
          refine Finset.sum_congr rfl fun x _ => shiftedSyrMeasureP_step_eq hp0 hp1 m x
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum2, hsum_g]
      rw [ih, mul_one] at htot
      nlinarith

theorem shiftedSyrMeasureP_marginal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (y : ZMod (3 ^ m)) :
    ∑ c : Fin 3, shiftedSyrMeasureP p (m + 1) ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
      shiftedSyrMeasureP p m y := by
  induction m with
  | zero =>
      have hy0 : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
      subst hy0
      have hval0 : (0 : ZMod (3 ^ 0)).val = 0 := rfl
      have hrhs : shiftedSyrMeasureP p 0 0 = 1 := rfl
      rw [hval0, hrhs]
      have hsimp : ∑ c : Fin 3, shiftedSyrMeasureP p 1 ((0 + c.val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) =
          ∑ c : Fin 3, shiftedSyrMeasureP p 1 (c.val : ZMod (3 ^ 1)) :=
        Finset.sum_congr rfl fun c _ => by simp
      have hsum1 := shiftedSyrMeasureP_sum_eq_one hp0 hp1 1
      have hbij : ∑ c : Fin 3, shiftedSyrMeasureP p 1 (c.val : ZMod (3 ^ 1)) =
          ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x := by
        let e : Fin 3 ≃ ZMod (3 ^ 1) :=
          { toFun := fun c => (c.val : ZMod (3 ^ 1))
            invFun := fun x => ⟨x.val, x.val_lt⟩
            left_inv := fun c => by apply Fin.ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]
            right_inv := fun x => by simp }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hsimp, hbij, hsum1]
  | succ m ih =>
      exact markov_marginal_step hp0 hp1 m (shiftedSyrMeasureP p (m + 1))
        (shiftedSyrMeasureP p (m + 2)) (shiftedSyrMeasureP p m)
        (shiftedSyrMeasureP_step_eq hp0 hp1 m) (shiftedSyrMeasureP_step_eq hp0 hp1 (m + 1)) ih y

/-- Projective marginal consistency of `dft3` of `multLogVec`:
whenever `μ₁` has marginal `μ₀`, `dft3 (m + 1) (multLogVec (m + 1) μ₁) (3 * ξ.val) = dft3 m (multLogVec m μ₀) ξ`! -/
private theorem dft3_multLogVec_three_mul (m : ℕ) (μ₀ : ZMod (3 ^ m) → ℝ) (μ₁ : ZMod (3 ^ (m + 1)) → ℝ)
    (hmarg : ∀ y : ZMod (3 ^ m),
      ∑ c : Fin 3, μ₁ ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = μ₀ y)
    (ξ : ZMod (3 ^ m)) :
    dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) (3 * (ξ.val : ZMod (3 ^ (m + 1)))) =
      dft3 m (fun a => (multLogVec m μ₀ a : ℂ)) ξ := by
  unfold dft3
  -- Partition a : ZMod (3^(m+1)) into (a0 : ZMod (3^m), c : Fin 3) via a = a0.val + c * 3^m!
  let eSplit : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun ac => ((ac.1.val + ac.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun a => (((a.val % 3 ^ m : ℕ) : ZMod (3 ^ m)),
        ⟨a.val / 3 ^ m, by
          have h := a.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          exact Nat.div_lt_of_lt_mul (by linarith)⟩)
      left_inv := fun ⟨a0, c⟩ => by
        have hlt : a0.val + c.val * 3 ^ m < 3 ^ (m + 1) := by
          have h1 := a0.val_lt; have h2 := c.isLt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; nlinarith
        apply Prod.ext
        · apply ZMod.val_injective; dsimp only
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt a0.val_lt, Nat.mod_eq_of_lt a0.val_lt]
        · apply Fin.ext; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt a0.val_lt, zero_add]
      right_inv := fun a => by
        dsimp only
        have hmod_lt : a.val % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
        have hd : a.val % 3 ^ m + a.val / 3 ^ m * 3 ^ m = a.val := by
          linarith [Nat.div_add_mod a.val (3 ^ m)]
        have hc : ((a.val % 3 ^ m + a.val / 3 ^ m * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = a := by
          rw [hd, ZMod.natCast_zmod_val]
        exact hc }
  rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  have he_const : ∀ c : Fin 3,
      e3 (m + 1) (3 * (ξ.val : ZMod (3 ^ (m + 1))) * eSplit (a0, c)) = e3 m (ξ * a0) := by
    intro c
    have hmul : 3 * (ξ.val : ZMod (3 ^ (m + 1))) * eSplit (a0, c) =
        3 * ((ξ.val : ZMod (3 ^ (m + 1))) * eSplit (a0, c)) := by ring
    rw [hmul, e3_three_mul, map_mul]
    congr 1
    have hp1 : projThree m (ξ.val : ZMod (3 ^ (m + 1))) = ξ := by
      unfold projThree; rw [map_natCast, ZMod.natCast_zmod_val]
    have hp2 : projThree m (eSplit (a0, c)) = a0 := by
      dsimp only [eSplit, Equiv.coe_fn_mk]
      unfold projThree
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ m), mul_zero, add_zero,
        ZMod.natCast_zmod_val]
    rw [hp1, hp2]
  simp_rw [he_const, ← Finset.sum_mul]
  congr 1
  -- Show ∑ c : Fin 3, multLogVec (m + 1) μ₁ (eSplit (a0, c)) = multLogVec m μ₀ a0!
  have hreal : ∑ c : Fin 3, multLogVec (m + 1) μ₁ (eSplit (a0, c)) = multLogVec m μ₀ a0 := by
    obtain ⟨k0, hk0, hmod0⟩ := four_pow_three_pow_lte m
    have h4step : ∀ c : Fin 3,
        fourPowMod (m + 1) (eSplit (a0, c)) =
          fourPowMod (m + 1) (a0.val : ZMod (3 ^ (m + 1))) +
            ((c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
      intro c
      have h4z : (4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m) = 1 + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
        have hcast : ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 2))) =
            ((1 + k0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := congrArg Nat.cast hk0
        have hdiv := Nat.div_add_mod k0 3
        rw [hmod0] at hdiv
        have hkeq : 1 + k0 * 3 ^ (m + 1) = 1 + 3 ^ (m + 1) + (k0 / 3) * 3 ^ (m + 2) := by
          have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
          calc 1 + k0 * 3 ^ (m + 1)
              = 1 + (3 * (k0 / 3) + 1) * 3 ^ (m + 1) := by rw [hdiv]
            _ = 1 + 3 ^ (m + 1) + (k0 / 3) * 3 ^ (m + 2) := by rw [h3p]; ring
        rw [hkeq] at hcast
        push_cast at hcast
        have h0 : ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := ZMod.natCast_self _
        rw [show (3 : ZMod (3 ^ (m + 2))) ^ (m + 2) = ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 2))) by push_cast; rfl,
          h0, mul_zero, add_zero] at hcast
        simpa using hcast
      have h4c : ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) ^ c.val =
          1 + ((c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
        have hgen : ∀ n : ℕ, ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) ^ n =
            1 + ((n * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
              rw [pow_succ ((4 : ZMod (3 ^ (m + 2))) ^ (3 ^ m)) n, ihn, h4z]
              have hsq : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) *
                  ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
                have hdvd : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * 3 ^ (m + 1) := by
                  rw [← pow_add]; exact pow_dvd_pow 3 (by omega)
                rcases hdvd with ⟨t, ht⟩
                have hc' : ((3 ^ (m + 1) * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
                  rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
                simpa [Nat.cast_mul] using hc'
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              linear_combination (n : ZMod (3 ^ (m + 2))) * hsq
        exact hgen c.val
      dsimp only [eSplit, Equiv.coe_fn_mk]
      rw [fourPowMod_natCast, fourPowMod_natCast, pow_add (4 : ZMod (3 ^ (m + 2))) a0.val (c.val * 3 ^ m),
        mul_comm c.val (3 ^ m), pow_mul (4 : ZMod (3 ^ (m + 2))) (3 ^ m) c.val, h4c, mul_add, mul_one]
      congr 1
      have h4a_mod3 : (4 ^ a0.val) % 3 = 1 := by
        have h := fourPowMod_val_mod3 m a0
        unfold fourPowMod at h
        have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hc : (4 : ZMod (3 ^ (m + 1))) ^ a0.val = ((4 ^ a0.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd] at h
        exact h
      have hdiv3 := Nat.div_add_mod (4 ^ a0.val) 3
      rw [h4a_mod3] at hdiv3
      have hnat : 4 ^ a0.val * (c.val * 3 ^ (m + 1)) =
          c.val * 3 ^ (m + 1) + (4 ^ a0.val / 3 * c.val) * 3 ^ (m + 2) := by
        have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        calc 4 ^ a0.val * (c.val * 3 ^ (m + 1))
            = (3 * (4 ^ a0.val / 3) + 1) * (c.val * 3 ^ (m + 1)) := by rw [hdiv3]
          _ = c.val * 3 ^ (m + 1) + (4 ^ a0.val / 3 * c.val) * 3 ^ (m + 2) := by rw [h3p]; ring
      have hc' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
      conv_rhs at hc' =>
        rw [Nat.cast_add, Nat.cast_mul (4 ^ a0.val / 3 * c.val) (3 ^ (m + 2)),
          ZMod.natCast_self (3 ^ (m + 2)), mul_zero, add_zero]
      simpa [Nat.cast_mul, Nat.cast_pow] using hc'
    -- Relate (fourPowMod (m+1) a0.val).val / 3 mod 3^m to (fourPowMod m a0).val / 3!
    let zBase : ZMod (3 ^ (m + 2)) := fourPowMod (m + 1) (a0.val : ZMod (3 ^ (m + 1)))
    have hzBase_mod3 : zBase.val % 3 = 1 := fourPowMod_val_mod3 (m + 1) _
    have hproj_z : zBase.val % 3 ^ (m + 1) = (fourPowMod m a0).val := by
      have h3dvd : 3 ^ (m + 1) ∣ 3 ^ (m + 2) := by rw [pow_succ]; exact dvd_mul_right _ 3
      dsimp only [zBase]
      rw [fourPowMod_natCast]
      unfold fourPowMod
      have hc1 : (4 : ZMod (3 ^ (m + 2))) ^ a0.val = ((4 ^ a0.val : ℕ) : ZMod (3 ^ (m + 2))) := by push_cast; rfl
      have hc2 : (4 : ZMod (3 ^ (m + 1))) ^ a0.val = ((4 ^ a0.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    let y0 : ZMod (3 ^ m) := (((fourPowMod m a0).val / 3 : ℕ) : ZMod (3 ^ m))
    have hy0_lt : (fourPowMod m a0).val / 3 < 3 ^ m := by
      have h := (fourPowMod m a0).val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
    have hy0_val : y0.val = (fourPowMod m a0).val / 3 := by
      dsimp only [y0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy0_lt]
    let q0 : ℕ := zBase.val / 3 ^ (m + 1)
    have hzBase_eq : zBase.val = (fourPowMod m a0).val + q0 * 3 ^ (m + 1) := by
      rw [← hproj_z]; dsimp only [q0]; linarith [Nat.div_add_mod zBase.val (3 ^ (m + 1))]
    let eC : Fin 3 ≃ Fin 3 :=
      { toFun := fun c => ⟨(c.val + q0) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun d => ⟨(d.val + 3 - q0 % 3) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun c => by apply Fin.ext; dsimp only; have := c.isLt; omega
        right_inv := fun d => by apply Fin.ext; dsimp only; have := d.isLt; omega }
    have hidx : ∀ c : Fin 3,
        (((fourPowMod (m + 1) (eSplit (a0, c))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((y0.val + (eC c).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
      intro c
      rw [h4step c]
      change (((zBase + ((c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) = _
      have hval_add : (zBase + ((c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val =
          (fourPowMod m a0).val + (eC c).val * 3 ^ (m + 1) := by
        have hlt : (fourPowMod m a0).val + (eC c).val * 3 ^ (m + 1) < 3 ^ (m + 2) := by
          have h1 := (fourPowMod m a0).val_lt; have h2 := (eC c).isLt
          have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); nlinarith
        have hmod3 : ∃ t : ℕ, c.val + q0 = (eC c).val + 3 * t := by
          refine ⟨(c.val + q0) / 3, ?_⟩
          dsimp only [eC, Equiv.coe_fn_mk]; omega
        rcases hmod3 with ⟨t, ht⟩
        have hnat : zBase.val + c.val * 3 ^ (m + 1) =
            ((fourPowMod m a0).val + (eC c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by
          have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
          calc zBase.val + c.val * 3 ^ (m + 1)
              = (fourPowMod m a0).val + (c.val + q0) * 3 ^ (m + 1) := by rw [hzBase_eq]; ring
            _ = (fourPowMod m a0).val + ((eC c).val + 3 * t) * 3 ^ (m + 1) := by rw [ht]
            _ = ((fourPowMod m a0).val + (eC c).val * 3 ^ (m + 1)) + t * 3 ^ (m + 2) := by rw [h3p]; ring
        have hzeq : zBase + ((c.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
            (((fourPowMod m a0).val + (eC c).val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
          have hc' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) hnat
          conv_rhs at hc' => rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self (3 ^ (m + 2)), mul_zero, add_zero]
          conv_lhs at hc' => rw [Nat.cast_add, ZMod.natCast_zmod_val]
          exact hc'
        rw [hzeq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval_add, hy0_val, add_mul_three_pow_succ_div3 m (fourPowMod m a0).val (eC c).val]
    unfold multLogVec
    simp_rw [hidx]
    have hre := Fintype.sum_equiv eC
      (fun c => μ₁ ((y0.val + (eC c).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
      (fun d => μ₁ ((y0.val + d.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
      (fun _ => rfl)
    rw [hre]
    exact hmarg y0
  rw [← Complex.ofReal_sum, hreal]

/-- **EXACT TELESCOPING MULTIPLICATIVE-FOURIER EQUATION FOR BOTH `V ≥ 1` & `V ≥ 0` (`[IS1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `m : ℕ`:
1. `shellL2P p (m + 1) - Λ(3, p) · shellL2P p m = ∑_{3 ∤ η : ZMod (3^(m+1))} ‖r̂_{m+1}^{(p)}(η)‖^2 · K_p(2π η / 3^(m+1))`,
2. **IDENTICAL EQUATION** for shifted `V ≥ 0`:
   `shiftedShellL2P p (m + 1) - Λ(3, p) · shiftedShellL2P p m = ∑_{3 ∤ η : ZMod (3^(m+1))} ‖r̃̂_{m+1}^{(p)}(η)‖^2 · K_p(2π η / 3^(m+1))`! -/
theorem shellL2P_and_shifted_telescoping_multLog_kernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    (shellL2P p (m + 1) - apCriticalityLambda 3 p * shellL2P p m =
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) (syrMeasureP p (m + 1)) a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) ∧
    (shiftedShellL2P p (m + 1) - apCriticalityLambda 3 p * shiftedShellL2P p m =
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) (shiftedSyrMeasureP p (m + 1)) a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) := by
  have hsplit_aux : ∀ (μ₀ : ZMod (3 ^ m) → ℝ) (μ₁ : ZMod (3 ^ (m + 1)) → ℝ),
      (∀ y : ZMod (3 ^ m), ∑ c : Fin 3, μ₁ ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = μ₀ y) →
      (∑ η : ZMod (3 ^ (m + 1)),
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η‖ ^ 2 *
            multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ))) -
      (∑ ξ : ZMod (3 ^ m),
          ‖dft3 m (fun a => (multLogVec m μ₀ a : ℂ)) ξ‖ ^ 2 *
            multLogKernel p (2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ))) =
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
        ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η‖ ^ 2 *
          multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) := by
    intro μ₀ μ₁ hmarg
    let S0 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 = 0)
    let Sp := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0)
    have hpart : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) = S0 ∪ Sp := by
      ext η; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact em _
    have hdisj : Disjoint S0 Sp := by
      rw [Finset.disjoint_left]; intro η h0 hp
      simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
    have hS0_eq :
        ∑ η ∈ S0,
          ‖dft3 (m + 1) (fun a => (multLogVec (m + 1) μ₁ a : ℂ)) η‖ ^ 2 *
            multLogKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) =
        ∑ ξ : ZMod (3 ^ m),
          ‖dft3 m (fun a => (multLogVec m μ₀ a : ℂ)) ξ‖ ^ 2 *
            multLogKernel p (2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
      refine (Finset.sum_bij (fun (ξ : ZMod (3 ^ m)) _ =>
          (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_).symm
      · intro ξ _
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
          have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
            ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · intro ξ₁ _ ξ₂ _ h
        have hval : ∀ ξ : ZMod (3 ^ m),
            ((3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1)))).val = 3 * ξ.val := by
          intro ξ
          have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
            have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
              ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hv := congrArg ZMod.val h
        rw [hval ξ₁, hval ξ₂] at hv
        exact ZMod.val_injective (3 ^ m) (by omega)
      · intro η hη
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hη
        have hlt : η.val / 3 < 3 ^ m := by
          have h := η.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        refine ⟨((η.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hd : 3 * (η.val / 3) = η.val := by omega
        have hc : ((3 * (η.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) = η := by
          rw [hd, ZMod.natCast_zmod_val]
        simpa using hc
      · intro ξ _
        rw [dft3_multLogVec_three_mul m μ₀ μ₁ hmarg ξ]
        congr 2
        have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
          have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
            ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; ring
        have h3ne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [h3p]; push_cast; field_simp [h3ne]
    conv_lhs => rw [hpart, Finset.sum_union hdisj, hS0_eq]
    ring
  refine ⟨?_, ?_⟩
  · have h1 := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 (m + 1)).1
    have h0 := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 m).1
    have hsub := hsplit_aux (syrMeasureP p m) (syrMeasureP p (m + 1)) (syrMeasureP_marginal hp0 hp1 m)
    unfold shellL2P
    linarith
  · have h1 := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 (m + 1)).2
    have h0 := (syrL2P_and_shifted_step_eq_multLog_dft hp0 hp1 m).2
    have hsub := hsplit_aux (shiftedSyrMeasureP p m) (shiftedSyrMeasureP p (m + 1))
      (shiftedSyrMeasureP_marginal hp0 hp1 m)
    unfold shiftedShellL2P
    linarith

/-- Exact identification `shellL2P (1 / 2) (n + 1) = shellL2 n` for EVERY `n : ℕ`! -/
theorem shellL2P_half_eq_shellL2 (n : ℕ) : shellL2P (1 / 2) (n + 1) = shellL2 n := by
  unfold shellL2P syrL2P shellL2
  simp_rw [syrMeasureP_half_eq_syrMeasure]
  have hP : ∀ k : ℕ, ((3 ^ k : ℕ) : ℝ) * ∑ x : ZMod (3 ^ k), (syrMeasure k x) ^ 2 =
      ∑ ξ : ZMod (3 ^ k), ‖syrCharFun k ξ‖ ^ 2 := by
    intro k
    have h := (dft3_plancherel k (fun x => (syrMeasure k x : ℂ))).symm
    refine Eq.trans ?_ h
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hP (n + 2), hP (n + 1)]
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun ξ => ξ.val % 3 = 0)
  let Sp := (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun ξ => ξ.val % 3 ≠ 0)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (n + 2)))) = S0 ∪ Sp := by
    ext ξ; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]; intro ξ h0 hp
    simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
  have hS0 : ∑ ξ ∈ S0, ‖syrCharFun (n + 2) ξ‖ ^ 2 = ∑ η : ZMod (3 ^ (n + 1)), ‖syrCharFun (n + 1) η‖ ^ 2 := by
    refine (Finset.sum_bij (fun (η : ZMod (3 ^ (n + 1))) _ =>
        (3 : ZMod (3 ^ (n + 2))) * (η.val : ZMod (3 ^ (n + 2)))) ?_ ?_ ?_ ?_).symm
    · intro η _
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * η.val < 3 ^ (n + 2) := by
        have h := η.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      have hc : (3 : ZMod (3 ^ (n + 2))) * (η.val : ZMod (3 ^ (n + 2))) =
          ((3 * η.val : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro η₁ _ η₂ _ h
      have hval : ∀ η : ZMod (3 ^ (n + 1)),
          ((3 : ZMod (3 ^ (n + 2))) * (η.val : ZMod (3 ^ (n + 2)))).val = 3 * η.val := by
        intro η
        have hlt : 3 * η.val < 3 ^ (n + 2) := by
          have h := η.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
        have hc : (3 : ZMod (3 ^ (n + 2))) * (η.val : ZMod (3 ^ (n + 2))) =
            ((3 * η.val : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval η₁, hval η₂] at hv
      exact ZMod.val_injective (3 ^ (n + 1)) (by omega)
    · intro ξ hξ
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      have hlt : ξ.val / 3 < 3 ^ (n + 1) := by
        have h := ξ.val_lt; have h3p : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ (n + 1))), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (ξ.val / 3) = ξ.val := by omega
      have hc : ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (n + 2))) = ξ := by
        rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro η _
      rw [syrCharFun_three_mul]
      congr 2
      unfold projThree
      rw [map_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hpart, Finset.sum_union hdisj, hS0]
  ring

/-- **EXACT COLLATZ `p = 1/2` TELESCOPING KERNEL & WALL-1 CONE-EXCESS EQUIVALENCE (`[IS1A]`)**:
1. For EVERY `n : ℕ`:
   `shellL2 (n + 1) - shellL2 n = ∑_{3 ∤ η : ZMod (3^(n+2))} ‖r̂_{n+2}(η)‖^2 · 2(4 cos(2π η/3^(n+2)) - 1)/(17 - 8 cos(2π η/3^(n+2)))`!
2. **Tao's Wall 1 (`∃ C, ∀ n, shellL2 n ≤ C`) holds IF AND ONLY IF the partial sums of this
   telescoping `K_{1/2}` cone-excess are uniformly bounded above!** -/
theorem shellL2_telescoping_exact_and_wall_one_iff :
    (∀ n : ℕ,
      shellL2 (n + 1) - shellL2 n =
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (n + 2) (fun a => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) η‖ ^ 2 *
            (2 * (4 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)) - 1) /
              (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ))))) ∧
    ((∃ C : ℝ, ∀ n : ℕ, shellL2 n ≤ C) ↔
      ∃ B : ℝ, ∀ N : ℕ,
        ∑ n ∈ Finset.range N,
          ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun η => η.val % 3 ≠ 0),
            ‖dft3 (n + 2) (fun a => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) η‖ ^ 2 *
              (2 * (4 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)) - 1) /
                (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)))) ≤ B) := by
  have htel : ∀ n : ℕ,
      shellL2 (n + 1) - shellL2 n =
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (n + 2) (fun a => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) η‖ ^ 2 *
            (2 * (4 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)) - 1) /
              (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)))) := by
    intro n
    have h := (shellL2P_and_shifted_telescoping_multLog_kernel (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (n + 1)).1
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam, one_mul, shellL2P_half_eq_shellL2 (n + 1), shellL2P_half_eq_shellL2 n] at h
    rw [h]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [multLogKernel_half]
    have hμ : (fun a : ZMod (3 ^ (n + 2)) => (multLogVec (n + 2) (syrMeasureP (1 / 2) (n + 2)) a : ℂ)) =
        (fun a : ZMod (3 ^ (n + 2)) => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) := by
      funext a; unfold multLogVec; rw [syrMeasureP_half_eq_syrMeasure]
    rw [hμ]
  refine ⟨htel, ?_⟩
  have hsum_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun η => η.val % 3 ≠ 0),
          ‖dft3 (n + 2) (fun a => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) η‖ ^ 2 *
            (2 * (4 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)) - 1) /
              (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)))) =
        shellL2 N - shellL2 0 := by
    intro N
    simp_rw [← htel]
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C - shellL2 0, fun N => ?_⟩
    rw [hsum_eq N]; linarith [hC N]
  · rintro ⟨B, hB⟩
    refine ⟨B + shellL2 0, fun N => ?_⟩
    have h := hB N
    rw [hsum_eq N] at h
    linarith

/-- **EXACT DISCRETE NEGATIVE-MEAN THEOREM FOR `K_{1/2}` OVER PRIMITIVE FREQUENCIES (`[IS1A]` Upgrade!)**:
1. Full sum over `ZMod (3^m)`: `∑ η, K_{1/2}(2π η / 3^m) = 2 · 3^m / (4^(3^m) - 1)`,
2. **Primitive sum (`3 ∤ η`, ∀ `m ≥ 1`)**:
   `∑_{3 ∤ η : ZMod (3^m)} K_{1/2}(2π η / 3^m) = 2 · 3^m / (4^(3^m) - 1) - 2 · 3^(m-1) / (4^(3^(m-1)) - 1) < 0`
   **STRICTLY NEGATIVE FOR EVERY `m ≥ 1`** (so a uniform `|r̂|^2` strictly contracts `shellL2`!)! -/
theorem sum_multLogKernel_half_exact_and_prim_neg :
    (∀ m : ℕ,
      ∑ η : ZMod (3 ^ m),
        multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
      2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1)) ∧
    (∀ m : ℕ,
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
        multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) =
        2 * ((3 ^ (m + 1) : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ (m + 1)) - 1) -
        2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) ∧
      ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
        multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) < 0) := by
  have hall : ∀ m : ℕ,
      ∑ η : ZMod (3 ^ m),
        multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
      2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) := by
    intro m
    have hinv_sum : ∀ x : ZMod (3 ^ m),
        ∑ η : ZMod (3 ^ m), e3 m (η * x) = if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [ZMod.card]
      · simp only [hx, ↓reduceIte]
        have hne1 : e3 m x ≠ 1 := e3_ne_one_of_ne_zero hx
        have hshift : e3 m x * ∑ η : ZMod (3 ^ m), e3 m (η * x) = ∑ η : ZMod (3 ^ m), e3 m (η * x) := by
          rw [Finset.mul_sum]
          let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
          refine Fintype.sum_equiv e _ _ fun η => ?_
          have he : e η = η + 1 := rfl
          rw [he, ← e3_add]; congr 1; ring
        have hfac : (e3 m x - 1) * ∑ η : ZMod (3 ^ m), e3 m (η * x) = 0 := by linear_combination hshift
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    have hC :
        ∑ η : ZMod (3 ^ m),
          ((6 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ 2 / (2 - 1 / 2 : ℝ) : ℝ) : ℂ) *
            (e3 m η / (1 - (((1 - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * e3 m η)) =
        ((2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) : ℝ) : ℂ) := by
      have hgeom : ∀ η : ZMod (3 ^ m),
          ((6 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ 2 / (2 - 1 / 2 : ℝ) : ℝ) : ℂ) *
            (e3 m η / (1 - (((1 - 1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * e3 m η)) =
          ((6 * (1 - 1 / 2 : ℝ) / (2 - 1 / 2 : ℝ) : ℝ) : ℂ) *
            ((1 - (1 - 1 / 2 : ℝ) ^ (2 * 3 ^ m) : ℝ) : ℂ)⁻¹ *
              ∑ k ∈ Finset.range (3 ^ m),
                ((1 / 2 * (1 - 1 / 2 : ℝ) ^ (2 * k + 1) : ℝ) : ℂ) *
                  e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) := fun η =>
        (multLogKernel_eq_re_geom (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) m η).symm
      simp_rw [hgeom, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range (3 ^ m),
          ∑ η : ZMod (3 ^ m),
            ((1 / 2 * (1 - 1 / 2 : ℝ) ^ (2 * k + 1) : ℝ) : ℂ) *
              e3 m (η * ((k + 1 : ℕ) : ZMod (3 ^ m))) =
          if k = 3 ^ m - 1 then
            ((1 / 2 * (1 - 1 / 2 : ℝ) ^ (2 * (3 ^ m - 1) + 1) : ℝ) : ℂ) * ((3 ^ m : ℕ) : ℂ)
          else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← Finset.mul_sum, hinv_sum]
        by_cases hlast : k = 3 ^ m - 1
        · subst hlast
          have h1 : 3 ^ m - 1 + 1 = 3 ^ m := Nat.sub_add_cancel (Nat.one_le_pow m 3 (by decide))
          rw [h1, ZMod.natCast_self]; simp
        · have hlt : k + 1 < 3 ^ m := by omega
          have hne0 : ((k + 1 : ℕ) : ZMod (3 ^ m)) ≠ 0 := by
            intro h0
            have hv := congrArg ZMod.val h0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
            omega
          simp only [hne0, ↓reduceIte, hlast, mul_zero]
      rw [Finset.sum_congr rfl hinner]
      have hmem : 3 ^ m - 1 ∈ Finset.range (3 ^ m) := by
        rw [Finset.mem_range]; have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega
      rw [Finset.sum_ite_eq' (Finset.range (3 ^ m)) (3 ^ m - 1)]
      simp only [hmem, ↓reduceIte]
      have hexp : 2 * (3 ^ m - 1) + 1 + 1 = 2 * 3 ^ m := by
        have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega
      have hreal_eq :
          (6 * (1 - 1 / 2 : ℝ) / (2 - 1 / 2 : ℝ)) * (1 - (1 - 1 / 2 : ℝ) ^ (2 * 3 ^ m))⁻¹ *
            ((1 / 2 * (1 - 1 / 2 : ℝ) ^ (2 * (3 ^ m - 1) + 1)) * ((3 ^ m : ℕ) : ℝ)) =
          2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) := by
        have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
        rw [h12]
        have h4 : ((4 : ℝ) ^ (3 ^ m)) * ((1 / 2 : ℝ) ^ (2 * 3 ^ m)) = 1 := by
          rw [pow_mul (1 / 2 : ℝ) 2 (3 ^ m), ← mul_pow]; norm_num
        have h4gt : (1 : ℝ) < (4 : ℝ) ^ (3 ^ m) := one_lt_pow₀ (by norm_num) (by positivity)
        have h4ne : (4 : ℝ) ^ (3 ^ m) - 1 ≠ 0 := by linarith
        have hden : (1 : ℝ) - (1 / 2 : ℝ) ^ (2 * 3 ^ m) ≠ 0 := by
          have hlt : (1 / 2 : ℝ) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
          linarith
        have hpow_comb : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * (3 ^ m - 1) + 1) = (1 / 2 : ℝ) ^ (2 * 3 ^ m) := by
          rw [← pow_succ' (1 / 2 : ℝ), show 2 * (3 ^ m - 1) + 1 + 1 = 2 * 3 ^ m from hexp]
        have hrew : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * (3 ^ m - 1) + 1) * ((3 ^ m : ℕ) : ℝ) =
            (1 / 2 : ℝ) ^ (2 * 3 ^ m) * ((3 ^ m : ℕ) : ℝ) := by rw [hpow_comb]
        rw [hrew]
        field_simp [h4ne, hden]
        nlinarith [h4]
      rw [← Complex.ofReal_natCast (3 ^ m), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal hreal_eq
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_e3_div_one_sub_mul_e3 (1 - 1 / 2) m η]
    unfold multLogKernel; rfl
  refine ⟨hall, fun m => ?_⟩
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 = 0)
  let Sp := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) = S0 ∪ Sp := by
    ext η; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]; intro η h0 hp
    simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
  have hS0 : ∑ η ∈ S0, multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) =
      ∑ ξ : ZMod (3 ^ m), multLogKernel (1 / 2) (2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
    refine (Finset.sum_bij (fun (ξ : ZMod (3 ^ m)) _ =>
        (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_).symm
    · intro ξ _
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
        have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
          ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro ξ₁ _ ξ₂ _ h
      have hval : ∀ ξ : ZMod (3 ^ m),
          ((3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1)))).val = 3 * ξ.val := by
        intro ξ
        have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
          have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
            ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval ξ₁, hval ξ₂] at hv
      exact ZMod.val_injective (3 ^ m) (by omega)
    · intro η hη
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      have hlt : η.val / 3 < 3 ^ m := by
        have h := η.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      refine ⟨((η.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : 3 * (η.val / 3) = η.val := by omega
      have hc : ((3 * (η.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) = η := by
        rw [hd, ZMod.natCast_zmod_val]
      simpa using hc
    · intro ξ _
      congr 1
      have hlt : 3 * ξ.val < 3 ^ (m + 1) := by
        have h := ξ.val_lt; have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      have hc : (3 : ZMod (3 ^ (m + 1))) * (ξ.val : ZMod (3 ^ (m + 1))) =
          ((3 * ξ.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      have h3ne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [h3p]; push_cast; field_simp [h3ne]
  have hprim_eq :
      ∑ η ∈ Sp, multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) =
        2 * ((3 ^ (m + 1) : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ (m + 1)) - 1) -
        2 * ((3 ^ m : ℕ) : ℝ) / ((4 : ℝ) ^ (3 ^ m) - 1) := by
    have h1 := hall (m + 1)
    have h0 := hall m
    rw [hpart, Finset.sum_union hdisj, hS0, h0] at h1
    linarith
  refine ⟨hprim_eq, ?_⟩
  rw [hprim_eq]
  -- Show 3 / (x^3 - 1) < 1 / (x - 1) for x = 4^(3^m) ≥ 4 > 1 (since x^2 + x + 1 ≥ 21 > 3)!
  let x : ℝ := (4 : ℝ) ^ (3 ^ m)
  have hx_ge4 : 4 ≤ x := by
    dsimp only [x]
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ (3 ^ m) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow m 3 (by decide))
  have hx3 : (4 : ℝ) ^ (3 ^ (m + 1)) = x ^ 3 := by
    dsimp only [x]; rw [pow_succ, pow_mul]
  have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  rw [hx3, h3p]
  have hden1 : 0 < x - 1 := by linarith
  have hx2 : 16 ≤ x ^ 2 := by nlinarith
  have hden3 : 0 < x ^ 3 - 1 := by nlinarith
  have hdiff :
      2 * (3 * ((3 ^ m : ℕ) : ℝ)) / (x ^ 3 - 1) - 2 * ((3 ^ m : ℕ) : ℝ) / (x - 1) =
        -(2 * ((3 ^ m : ℕ) : ℝ) * (x ^ 2 + x - 2) / (x ^ 3 - 1)) := by
    field_simp [hden1.ne', hden3.ne']; ring
  rw [hdiff]
  have hnum_pos : 0 < 2 * ((3 ^ m : ℕ) : ℝ) * (x ^ 2 + x - 2) := by nlinarith
  linarith [div_pos hnum_pos hden3]

-- ============================================================================
-- §2. FINITE-LEVEL `L^q` MINKOWSKI & MAX-PERRON BARRIER (`[IT1A]`)
--     (`∀ r ≥ 2, ∀ p ∈ (0, 1), ∀ q ∈ (1, ∞]` — ZERO PERRON-FROBENIUS LIBRARY!)
-- ============================================================================

/-- `L^q` coset mean over the `3` lifts `b, b + 3^(r-1), b + 2·3^(r-1)` in `ZMod (3^r)`. -/
noncomputable def cosetMeanQ (r : ℕ) (q : ℝ) (w : ZMod (3 ^ r) → ℝ)
    (b : ZMod (3 ^ (r - 1))) : ℝ :=
  (((w ((b.val : ℕ) : ZMod (3 ^ r))) ^ q +
    (w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) ^ q +
    (w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) ^ q) / 3) ^ (1 / q)

/-- `L^∞` coset maximum over the `3` lifts `b, b + 3^(r-1), b + 2·3^(r-1)` in `ZMod (3^r)`. -/
noncomputable def cosetMax (r : ℕ) (w : ZMod (3 ^ r) → ℝ)
    (b : ZMod (3 ^ (r - 1))) : ℝ :=
  max (w ((b.val : ℕ) : ZMod (3 ^ r)))
    (max (w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)))
         (w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))))

/-- Finite-level `L^q` Minkowski coset operator `T_r^{(q, p)}` on `ZMod (3^r)` (`r ≥ 2`):
unique solution `v` of `v(u) = (1 - p) v(2 u) + 3 p · [2u ≡ 1 mod 3 ∧ 3 ∤ (2u)/3] · cosetMeanQ r q w ((2u)/3)`. -/
noncomputable def minkowskiCosetOp (p : ℝ) (r : ℕ) (q : ℝ) (w : ZMod (3 ^ r) → ℝ)
    (u : ZMod (3 ^ r)) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ (r - 1)))⁻¹) *
    ∑ j ∈ Finset.range (2 * 3 ^ (r - 1)),
      3 * p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val % 3 = 1 ∧
            (((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val / 3) % 3 ≠ 0 then
          cosetMeanQ r q w
            (((((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val / 3 : ℕ) : ZMod (3 ^ (r - 1))))
        else 0)

/-- Finite-level `L^∞` Max-Perron coset operator `T_r^{(∞, p)}` on `ZMod (3^r)` (`r ≥ 2`). -/
noncomputable def maxCosetOp (p : ℝ) (r : ℕ) (w : ZMod (3 ^ r) → ℝ)
    (u : ZMod (3 ^ r)) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ (r - 1)))⁻¹) *
    ∑ j ∈ Finset.range (2 * 3 ^ (r - 1)),
      3 * p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val % 3 = 1 ∧
            (((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val / 3) % 3 ≠ 0 then
          cosetMax r w
            (((((2 : ZMod (3 ^ r)) * ((2 : ZMod (3 ^ r)) ^ j * u)).val / 3 : ℕ) : ZMod (3 ^ (r - 1))))
        else 0)

private theorem rpow_ge_one_add_mul_sub_one {u q : ℝ} (hu : 0 < u) (hq : 1 < q) :
    1 + q * (u - 1) ≤ u ^ q ∧ (u ≠ 1 → 1 + q * (u - 1) < u ^ q) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  let x : ℝ := (q - 1) * Real.log u
  let y : ℝ := -Real.log u
  have hexp_x : Real.exp x = u ^ q / u := by
    dsimp only [x]
    rw [Real.rpow_def_of_pos hu q, show (q - 1) * Real.log u = Real.log u * q - Real.log u by ring,
      Real.exp_sub, Real.exp_log hu]
  have hexp_y : Real.exp y = 1 / u := by
    dsimp only [y]
    rw [Real.exp_neg, Real.exp_log hu, one_div]
  have hx_le : x + 1 ≤ u ^ q / u := by rw [← hexp_x]; exact Real.add_one_le_exp x
  have hy_le : y + 1 ≤ 1 / u := by rw [← hexp_y]; exact Real.add_one_le_exp y
  have hw1 : 0 < 1 / q := div_pos zero_lt_one hq0
  have hw2 : 0 < (q - 1) / q := div_pos hqm1 hq0
  have hlhs : (1 / q) * (x + 1) + ((q - 1) / q) * (y + 1) = 1 := by
    dsimp only [x, y]; field_simp [hq0.ne']; ring
  have hrhs : (1 / q) * (u ^ q / u) + ((q - 1) / q) * (1 / u) = (u ^ q + (q - 1)) / (q * u) := by
    field_simp [hq0.ne', hu.ne']
  have hqu : 0 < q * u := mul_pos hq0 hu
  refine ⟨?_, ?_⟩
  · have h1 : (1 / q) * (x + 1) + ((q - 1) / q) * (y + 1) ≤
        (1 / q) * (u ^ q / u) + ((q - 1) / q) * (1 / u) :=
      add_le_add (mul_le_mul_of_nonneg_left hx_le hw1.le) (mul_le_mul_of_nonneg_left hy_le hw2.le)
    rw [hlhs, hrhs] at h1
    have h2 : q * u ≤ u ^ q + (q - 1) := by
      have := (le_div_iff₀ hqu).mp h1; linarith
    linarith
  · intro hne
    have hlog_ne : Real.log u ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · linarith
      · exact hne h
      · linarith
    have hy_ne : y ≠ 0 := neg_ne_zero.mpr hlog_ne
    have hy_lt : y + 1 < 1 / u := by rw [← hexp_y]; exact Real.add_one_lt_exp hy_ne
    have h1 : (1 / q) * (x + 1) + ((q - 1) / q) * (y + 1) <
        (1 / q) * (u ^ q / u) + ((q - 1) / q) * (1 / u) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx_le hw1.le)
        (mul_lt_mul_of_pos_left hy_lt hw2)
    rw [hlhs, hrhs] at h1
    have h2 : q * u < u ^ q + (q - 1) := by
      have := (lt_div_iff₀ hqu).mp h1; linarith
    linarith

private theorem cosetMeanQ_one_eq (r : ℕ) (w : ZMod (3 ^ r) → ℝ) (b : ZMod (3 ^ (r - 1))) :
    cosetMeanQ r 1 w b =
      (w ((b.val : ℕ) : ZMod (3 ^ r)) +
       w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) +
       w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) / 3 := by
  unfold cosetMeanQ
  simp only [Real.rpow_one, div_one]

private theorem cosetMeanQ_one_succ (k : ℕ) (w : ZMod (3 ^ (k + 2)) → ℝ) (b : ZMod (3 ^ (k + 1))) :
    cosetMeanQ (k + 2) 1 w b =
      (w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) +
       w ((b.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) +
       w ((b.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) / 3 :=
  cosetMeanQ_one_eq (k + 2) w b

private theorem cosetMeanQ_ge_one {r : ℕ} {q : ℝ} (hq : 1 < q)
    (w : ZMod (3 ^ r) → ℝ) (b : ZMod (3 ^ (r - 1)))
    (h0 : 0 < w ((b.val : ℕ) : ZMod (3 ^ r)))
    (h1 : 0 < w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)))
    (h2 : 0 < w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) :
    cosetMeanQ r 1 w b ≤ cosetMeanQ r q w b ∧
    (cosetMeanQ r q w b = cosetMeanQ r 1 w b →
      w ((b.val : ℕ) : ZMod (3 ^ r)) = w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) ∧
      w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) =
        w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) := by
  let a0 := w ((b.val : ℕ) : ZMod (3 ^ r))
  let a1 := w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))
  let a2 := w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))
  let m : ℝ := (a0 + a1 + a2) / 3
  have hm_pos : 0 < m := by dsimp only [m, a0, a1, a2]; linarith
  have hq0 : 0 < q := by linarith
  have hm_q_pos : 0 < m ^ q := Real.rpow_pos_of_pos hm_pos q
  have hu0 : 0 < a0 / m := div_pos h0 hm_pos
  have hu1 : 0 < a1 / m := div_pos h1 hm_pos
  have hu2 : 0 < a2 / m := div_pos h2 hm_pos
  have ht0 := rpow_ge_one_add_mul_sub_one hu0 hq
  have ht1 := rpow_ge_one_add_mul_sub_one hu1 hq
  have ht2 := rpow_ge_one_add_mul_sub_one hu2 hq
  have hsum_lin : (1 + q * (a0 / m - 1)) + (1 + q * (a1 / m - 1)) + (1 + q * (a2 / m - 1)) = 3 := by
    have hsum_u : a0 / m + a1 / m + a2 / m = 3 := by
      have hsum_ne : a0 + a1 + a2 ≠ 0 := by dsimp only [a0, a1, a2]; linarith
      dsimp only [m]; field_simp [hsum_ne]
    calc (1 + q * (a0 / m - 1)) + (1 + q * (a1 / m - 1)) + (1 + q * (a2 / m - 1))
        = 3 + q * (a0 / m + a1 / m + a2 / m - 3) := by ring
      _ = 3 := by rw [hsum_u]; ring
  have hsum_rpow : (a0 / m) ^ q + (a1 / m) ^ q + (a2 / m) ^ q = (a0 ^ q + a1 ^ q + a2 ^ q) / m ^ q := by
    rw [Real.div_rpow h0.le hm_pos.le, Real.div_rpow h1.le hm_pos.le, Real.div_rpow h2.le hm_pos.le]
    ring
  have hle_mq : m ^ q ≤ (a0 ^ q + a1 ^ q + a2 ^ q) / 3 := by
    have h3le : 3 ≤ (a0 ^ q + a1 ^ q + a2 ^ q) / m ^ q := by linarith [ht0.1, ht1.1, ht2.1]
    have hmul : 3 * m ^ q ≤ a0 ^ q + a1 ^ q + a2 ^ q := (le_div_iff₀ hm_q_pos).mp h3le
    linarith
  have hm_eq : (m ^ q) ^ (1 / q) = m := by
    rw [one_div]; exact Real.rpow_rpow_inv hm_pos.le hq0.ne'
  refine ⟨?_, ?_⟩
  · rw [cosetMeanQ_one_eq]; unfold cosetMeanQ
    change m ≤ ((a0 ^ q + a1 ^ q + a2 ^ q) / 3) ^ (1 / q)
    rw [← hm_eq]
    exact Real.rpow_le_rpow hm_q_pos.le hle_mq (div_pos zero_lt_one hq0).le
  · intro heq
    rw [cosetMeanQ_one_eq] at heq; unfold cosetMeanQ at heq
    change ((a0 ^ q + a1 ^ q + a2 ^ q) / 3) ^ (1 / q) = m at heq
    have hnot_lt : ¬ (m ^ q < (a0 ^ q + a1 ^ q + a2 ^ q) / 3) := by
      intro hlt
      have hstr := Real.rpow_lt_rpow hm_q_pos.le hlt (div_pos zero_lt_one hq0)
      rw [hm_eq, heq] at hstr
      exact lt_irrefl _ hstr
    have ha0_eq : a0 / m = 1 := by
      by_contra hne
      have h3lt : 3 < (a0 ^ q + a1 ^ q + a2 ^ q) / m ^ q := by linarith [ht0.2 hne, ht1.1, ht2.1]
      have hmul : 3 * m ^ q < a0 ^ q + a1 ^ q + a2 ^ q := (lt_div_iff₀ hm_q_pos).mp h3lt
      exact hnot_lt (by linarith)
    have ha1_eq : a1 / m = 1 := by
      by_contra hne
      have h3lt : 3 < (a0 ^ q + a1 ^ q + a2 ^ q) / m ^ q := by linarith [ht0.1, ht1.2 hne, ht2.1]
      have hmul : 3 * m ^ q < a0 ^ q + a1 ^ q + a2 ^ q := (lt_div_iff₀ hm_q_pos).mp h3lt
      exact hnot_lt (by linarith)
    have ha2_eq : a2 / m = 1 := by
      by_contra hne
      have h3lt : 3 < (a0 ^ q + a1 ^ q + a2 ^ q) / m ^ q := by linarith [ht0.1, ht1.1, ht2.2 hne]
      have hmul : 3 * m ^ q < a0 ^ q + a1 ^ q + a2 ^ q := (lt_div_iff₀ hm_q_pos).mp h3lt
      exact hnot_lt (by linarith)
    have e0 : a0 = m := (div_eq_one_iff_eq hm_pos.ne').mp ha0_eq
    have e1 : a1 = m := (div_eq_one_iff_eq hm_pos.ne').mp ha1_eq
    have e2 : a2 = m := (div_eq_one_iff_eq hm_pos.ne').mp ha2_eq
    exact ⟨e0.trans e1.symm, e1.trans e2.symm⟩

private theorem cosetMax_ge_one (r : ℕ) (w : ZMod (3 ^ r) → ℝ) (b : ZMod (3 ^ (r - 1))) :
    cosetMeanQ r 1 w b ≤ cosetMax r w b ∧
    (cosetMax r w b = cosetMeanQ r 1 w b →
      w ((b.val : ℕ) : ZMod (3 ^ r)) = w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) ∧
      w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) =
        w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) := by
  rw [cosetMeanQ_one_eq]; unfold cosetMax
  set a0 := w ((b.val : ℕ) : ZMod (3 ^ r))
  set a1 := w ((b.val + 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))
  set a2 := w ((b.val + 2 * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))
  have h0 : a0 ≤ max a0 (max a1 a2) := le_max_left _ _
  have h1 : a1 ≤ max a0 (max a1 a2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : a2 ≤ max a0 (max a1 a2) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨by linarith, fun heq => ⟨by linarith, by linarith⟩⟩

private theorem geomSolve2_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (src : ZMod (3 ^ (k + 2)) → ℝ) (u : ZMod (3 ^ (k + 2))) :
    let L := 2 * 3 ^ (k + 1)
    let v : ZMod (3 ^ (k + 2)) → ℝ := fun x =>
      ((1 - (1 - p) ^ L)⁻¹) *
        ∑ j ∈ Finset.range L, 3 * p * (1 - p) ^ j * src ((2 : ZMod (3 ^ (k + 2))) ^ j * x)
    v u = (1 - p) * v (2 * u) + 3 * p * src u := by
  intro L v
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_ne : 1 - r ^ L ≠ 0 := by
    have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    linarith
  let term : ℕ → ℝ := fun j => 3 * p * r ^ j * src ((2 : ZMod (3 ^ (k + 2))) ^ j * u)
  have hS2 :
      r * ∑ j ∈ Finset.range L, 3 * p * r ^ j * src ((2 : ZMod (3 ^ (k + 2))) ^ j * (2 * u)) =
        ∑ j ∈ Finset.range L, term (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    have h2 : (2 : ZMod (3 ^ (k + 2))) ^ j * (2 * u) = (2 : ZMod (3 ^ (k + 2))) ^ (j + 1) * u := by
      rw [pow_succ (2 : ZMod (3 ^ (k + 2))) j]; ring
    rw [h2, pow_succ' r j]; ring
  have htele : ∑ j ∈ Finset.range L, term j - ∑ j ∈ Finset.range L, term (j + 1) =
      term 0 - term L := by
    have h1 : ∑ j ∈ Finset.range (L + 1), term j = (∑ j ∈ Finset.range L, term (j + 1)) + term 0 :=
      Finset.sum_range_succ' term L
    have h2 : ∑ j ∈ Finset.range (L + 1), term j = (∑ j ∈ Finset.range L, term j) + term L :=
      Finset.sum_range_succ term L
    linarith
  have hdiff : term 0 - term L = (1 - r ^ L) * (3 * p * src u) := by
    dsimp only [term, L]
    rw [pow_zero r, mul_one, pow_zero (2 : ZMod (3 ^ (k + 2))), one_mul,
      two_pow_two_mul_three_pow_zmod (k + 1), one_mul]
    ring
  dsimp only [v]
  change (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, term j =
    r * ((1 - r ^ L)⁻¹ *
      ∑ j ∈ Finset.range L, 3 * p * r ^ j * src ((2 : ZMod (3 ^ (k + 2))) ^ j * (2 * u))) +
    3 * p * src u
  have hcalc : (1 - r ^ L)⁻¹ * (∑ j ∈ Finset.range L, term j - ∑ j ∈ Finset.range L, term (j + 1)) =
      3 * p * src u := by
    rw [htele, hdiff, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  rw [mul_left_comm, hS2]
  linarith [show (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, term j -
      (1 - r ^ L)⁻¹ * ∑ j ∈ Finset.range L, term (j + 1) = 3 * p * src u by linarith]

private theorem two_mul_val_mod3 (m : ℕ) (u : ZMod (3 ^ (m + 1))) :
    ((2 : ZMod (3 ^ (m + 1))) * u).val % 3 = (2 * u.val) % 3 := by
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hc : (2 : ZMod (3 ^ (m + 1))) * u = ((2 * u.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]

private theorem sum_minkowskiCosetOp_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (w : ZMod (3 ^ (k + 2)) → ℝ) :
    ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun u => u.val % 3 ≠ 0),
        minkowskiCosetOp p (k + 2) 1 w u =
      ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun u => u.val % 3 ≠ 0), w u := by
  let S := (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun u => u.val % 3 ≠ 0)
  let src : ZMod (3 ^ (k + 2)) → ℝ := fun u =>
    if ((2 : ZMod (3 ^ (k + 2))) * u).val % 3 = 1 ∧
        (((2 : ZMod (3 ^ (k + 2))) * u).val / 3) % 3 ≠ 0 then
      cosetMeanQ (k + 2) 1 w
        (((((2 : ZMod (3 ^ (k + 2))) * u).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
    else 0
  have hrec : ∀ u : ZMod (3 ^ (k + 2)),
      minkowskiCosetOp p (k + 2) 1 w u =
        (1 - p) * minkowskiCosetOp p (k + 2) 1 w (2 * u) + 3 * p * src u := fun u =>
    geomSolve2_recurrence hp0 hp1 k src u
  have hsum_2 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w (2 * u) =
      ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u := by
    refine Finset.sum_bij (fun u _ => (2 : ZMod (3 ^ (k + 2))) * u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [two_mul_val_mod3 (k + 1) u]; omega
    · intro u₁ _ u₂ _ h
      have := congrArg (inv2ModThreePow (k + 2) * ·) h
      rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow (k + 2)) 2,
        two_mul_inv2ModThreePow, one_mul, one_mul] at this
      exact this
    · intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨inv2ModThreePow (k + 2) * z, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 := two_mul_val_mod3 (k + 1) (inv2ModThreePow (k + 2) * z)
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] at h2
        omega
      · rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    · intro _ _; rfl
  have hsum_eq : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u = 3 * ∑ u ∈ S, src u := by
    have h1 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u =
        (1 - p) * ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u + 3 * p * ∑ u ∈ S, src u := by
      calc ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u
          = ∑ u ∈ S, ((1 - p) * minkowskiCosetOp p (k + 2) 1 w (2 * u) + 3 * p * src u) :=
              Finset.sum_congr rfl fun u _ => hrec u
        _ = (1 - p) * ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w (2 * u) + 3 * p * ∑ u ∈ S, src u := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - p) * ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u + 3 * p * ∑ u ∈ S, src u := by
              rw [hsum_2]
    nlinarith
  rw [hsum_eq]
  -- Evaluate 3 * ∑ u ∈ S, src u = ∑ b ∈ S_prev, 3 * cosetMeanQ 1 w b = ∑ u ∈ S, w u!
  let S_prev := (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun b => b.val % 3 ≠ 0)
  have h3src : 3 * ∑ u ∈ S, src u =
      ∑ b ∈ S_prev,
        (w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) +
         w ((b.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) +
         w ((b.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) := by
    rw [Finset.mul_sum]
    have hfilt : ∑ u ∈ S, 3 * src u =
        ∑ u ∈ S.filter (fun u => ((2 : ZMod (3 ^ (k + 2))) * u).val % 3 = 1 ∧
            (((2 : ZMod (3 ^ (k + 2))) * u).val / 3) % 3 ≠ 0),
          3 * cosetMeanQ (k + 2) 1 w
            (((((2 : ZMod (3 ^ (k + 2))) * u).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [src]; split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun u _ =>
        ((((2 : ZMod (3 ^ (k + 2))) * u).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, S_prev] at hu ⊢
      have hlt : ((2 : ZMod (3 ^ (k + 2))) * u).val / 3 < 3 ^ (k + 1) := by
        have h := ((2 : ZMod (3 ^ (k + 2))) * u).val_lt
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact hu.2.2
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hu₁ hu₂
      have hlt1 : ((2 : ZMod (3 ^ (k + 2))) * u₁).val / 3 < 3 ^ (k + 1) := by
        have h' := ((2 : ZMod (3 ^ (k + 2))) * u₁).val_lt
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have hlt2 : ((2 : ZMod (3 ^ (k + 2))) * u₂).val / 3 < 3 ^ (k + 1) := by
        have h' := ((2 : ZMod (3 ^ (k + 2))) * u₂).val_lt
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
      have h2eq : (2 : ZMod (3 ^ (k + 2))) * u₁ = (2 : ZMod (3 ^ (k + 2))) * u₂ := by
        apply ZMod.val_injective; omega
      have := congrArg (inv2ModThreePow (k + 2) * ·) h2eq
      rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow (k + 2)) 2,
        two_mul_inv2ModThreePow, one_mul, one_mul] at this
      exact this
    · intro b hb
      simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      let z : ZMod (3 ^ (k + 2)) := ((3 * b.val + 1 : ℕ) : ZMod (3 ^ (k + 2)))
      have hz_lt : 3 * b.val + 1 < 3 ^ (k + 2) := by
        have h := b.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have hz_val : z.val = 3 * b.val + 1 := by
        dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz_lt]
      refine ⟨inv2ModThreePow (k + 2) * z, ?_, ?_⟩
      · have h2u : (2 : ZMod (3 ^ (k + 2))) * (inv2ModThreePow (k + 2) * z) = z := by
          rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
        rw [h2u, hz_val]
        refine ⟨?_, by omega, by rw [show (3 * b.val + 1) / 3 = b.val by omega]; exact hb⟩
        have h2m := two_mul_val_mod3 (k + 1) (inv2ModThreePow (k + 2) * z)
        rw [h2u, hz_val] at h2m; omega
      · have h2u : (2 : ZMod (3 ^ (k + 2))) * (inv2ModThreePow (k + 2) * z) = z := by
          rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        rw [h2u, hz_val, show (3 * b.val + 1) / 3 = b.val by omega, ZMod.natCast_zmod_val]
    · intro u _
      rw [cosetMeanQ_one_succ]; ring
  rw [h3src]
  have hsum3 :
      ∑ b ∈ S_prev,
          (w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) +
           w ((b.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) +
           w ((b.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) =
        ∑ b ∈ S_prev, ∑ c : Fin 3, w ((b.val + c.val * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]
  rw [hsum3, ← Finset.sum_product']
  refine Finset.sum_bij (fun (bc : ZMod (3 ^ (k + 1)) × Fin 3) _ =>
      ((bc.1.val + bc.2.val * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) ?_ ?_ ?_ ?_
  · intro bc hbc
    simp only [Finset.mem_product, S_prev, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hbc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : bc.1.val + bc.2.val * 3 ^ (k + 1) < 3 ^ (k + 2) := by
      have h1 := bc.1.val_lt; have h2 := bc.2.isLt
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, add_mul_three_pow_succ_mod3 k bc.1.val bc.2.val]
    exact hbc
  · intro p₁ _ p₂ _ h
    have hlt1 : p₁.1.val + p₁.2.val * 3 ^ (k + 1) < 3 ^ (k + 2) := by
      have h1 := p₁.1.val_lt; have h2 := p₁.2.isLt
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
    have hlt2 : p₂.1.val + p₂.2.val * 3 ^ (k + 1) < 3 ^ (k + 2) := by
      have h1 := p₂.1.val_lt; have h2 := p₂.2.isLt
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
    have hdiv1 := Nat.add_mul_div_right p₁.1.val p₁.2.val (by positivity : 0 < 3 ^ (k + 1))
    have hdiv2 := Nat.add_mul_div_right p₂.1.val p₂.2.val (by positivity : 0 < 3 ^ (k + 1))
    rw [Nat.div_eq_of_lt p₁.1.val_lt, zero_add] at hdiv1
    rw [Nat.div_eq_of_lt p₂.1.val_lt, zero_add] at hdiv2
    have hc_eq : p₁.2 = p₂.2 := Fin.ext (by rw [← hdiv1, ← hdiv2, hv])
    have hb_eq : p₁.1 = p₂.1 := ZMod.val_injective _ (by rw [hc_eq] at hv; linarith)
    exact Prod.ext hb_eq hc_eq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hmod_lt : u.val % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
    have hdiv_lt : u.val / 3 ^ (k + 1) < 3 := by
      have h := u.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      exact Nat.div_lt_of_lt_mul (by linarith)
    refine ⟨(((u.val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))), ⟨u.val / 3 ^ (k + 1), hdiv_lt⟩), ?_, ?_⟩
    · simp only [Finset.mem_product, S_prev, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt, Nat.mod_mod_of_dvd _ h3dvd]
      exact hu
    · dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
      have hd : u.val % 3 ^ (k + 1) + u.val / 3 ^ (k + 1) * 3 ^ (k + 1) = u.val := by
        linarith [Nat.div_add_mod u.val (3 ^ (k + 1))]
      rw [hd, ZMod.natCast_zmod_val]
  · intro _ _; rfl

private theorem two_mul_mod_three_pow_eq_iff (j m : ℕ) (hj : j ≤ m)
    (u₁ u₂ : ZMod (3 ^ m))
    (h2 : ((2 : ZMod (3 ^ m)) * u₁).val % 3 ^ j = ((2 : ZMod (3 ^ m)) * u₂).val % 3 ^ j) :
    u₁.val % 3 ^ j = u₂.val % 3 ^ j := by
  have hdvd : 3 ^ j ∣ 3 ^ m := pow_dvd_pow 3 hj
  have h2m : ∀ u : ZMod (3 ^ m), ((2 : ZMod (3 ^ m)) * u).val % 3 ^ j = (2 * u.val) % 3 ^ j := by
    intro u
    have hc : (2 : ZMod (3 ^ m)) * u = ((2 * u.val : ℕ) : ZMod (3 ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
  rw [h2m u₁, h2m u₂] at h2
  have hz : ((2 * u₁.val : ℕ) : ZMod (3 ^ j)) = ((2 * u₂.val : ℕ) : ZMod (3 ^ j)) := by
    apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h2
  have hz2 : (2 : ZMod (3 ^ j)) * (u₁.val : ZMod (3 ^ j)) =
      (2 : ZMod (3 ^ j)) * (u₂.val : ZMod (3 ^ j)) := by
    simpa [Nat.cast_mul] using hz
  have hmul := congrArg (inv2ModThreePow j * ·) hz2
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv2ModThreePow j) 2,
    two_mul_inv2ModThreePow, one_mul, one_mul] at hmul
  have hv := congrArg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

private theorem coset_mean_one_fixed_point_absurd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (w : ZMod (3 ^ (k + 2)) → ℝ)
    (hw_pos : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ≠ 0 → 0 < w u)
    (hconst_top : ∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
      u₁.val % 3 ^ (k + 1) = u₂.val % 3 ^ (k + 1) → w u₁ = w u₂)
    (hfix : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ≠ 0 → minkowskiCosetOp p (k + 2) 1 w u = w u) :
    False := by
  let src : ZMod (3 ^ (k + 2)) → ℝ := fun u =>
    if ((2 : ZMod (3 ^ (k + 2))) * u).val % 3 = 1 ∧
        (((2 : ZMod (3 ^ (k + 2))) * u).val / 3) % 3 ≠ 0 then
      cosetMeanQ (k + 2) 1 w
        (((((2 : ZMod (3 ^ (k + 2))) * u).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
    else 0
  have hw_rec : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ≠ 0 →
      w u = (1 - p) * w (2 * u) + 3 * p * src u := by
    intro u hu
    have h2u : ((2 : ZMod (3 ^ (k + 2))) * u).val % 3 ≠ 0 := by
      rw [two_mul_val_mod3 (k + 1) u]; omega
    have h1 := geomSolve2_recurrence hp0 hp1 k src u
    change minkowskiCosetOp p (k + 2) 1 w u =
      (1 - p) * minkowskiCosetOp p (k + 2) 1 w (2 * u) + 3 * p * src u at h1
    rw [hfix u hu, hfix (2 * u) h2u] at h1
    exact h1
  -- 3-adic descent: if w is constant mod 3^(j+1) on coprime residues (1 ≤ j ≤ k), it is constant mod 3^j!
  have hdesc : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
        u₁.val % 3 ^ (j + 1) = u₂.val % 3 ^ (j + 1) → w u₁ = w u₂) →
      (∀ b₁ b₂ : ZMod (3 ^ (k + 2)), b₁.val % 3 ≠ 0 → b₂.val % 3 ≠ 0 →
        b₁.val % 3 ^ j = b₂.val % 3 ^ j → w b₁ = w b₂) := by
    intro j hj1 hjk hcj b₁ b₂ hb₁ hb₂ hmod
    have h3dvd_k1 : 3 ^ j ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
    have h3dvd_j1 : 3 ^ (j + 1) ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
    have h3dvd_k1' : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    let r1 : ℕ := b₁.val % 3 ^ (k + 1)
    let r2 : ℕ := b₂.val % 3 ^ (k + 1)
    have hr1_lt : r1 < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
    have hr2_lt : r2 < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
    let z₁ : ZMod (3 ^ (k + 2)) := ((3 * r1 + 1 : ℕ) : ZMod (3 ^ (k + 2)))
    let z₂ : ZMod (3 ^ (k + 2)) := ((3 * r2 + 1 : ℕ) : ZMod (3 ^ (k + 2)))
    have hz1_lt : 3 * r1 + 1 < 3 ^ (k + 2) := by
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
    have hz2_lt : 3 * r2 + 1 < 3 ^ (k + 2) := by
      have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
    have hz1_val : z₁.val = 3 * r1 + 1 := by dsimp only [z₁]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz1_lt]
    have hz2_val : z₂.val = 3 * r2 + 1 := by dsimp only [z₂]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz2_lt]
    let u₁ : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z₁
    let u₂ : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z₂
    have h2u1 : (2 : ZMod (3 ^ (k + 2))) * u₁ = z₁ := by
      dsimp only [u₁]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have h2u2 : (2 : ZMod (3 ^ (k + 2))) * u₂ = z₂ := by
      dsimp only [u₂]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have hu1_cop : u₁.val % 3 ≠ 0 := by
      have h := two_mul_val_mod3 (k + 1) u₁; rw [h2u1, hz1_val] at h; omega
    have hu2_cop : u₂.val % 3 ≠ 0 := by
      have h := two_mul_val_mod3 (k + 1) u₂; rw [h2u2, hz2_val] at h; omega
    have hz1_cop : z₁.val % 3 ≠ 0 := by rw [hz1_val]; omega
    have hz2_cop : z₂.val % 3 ≠ 0 := by rw [hz2_val]; omega
    -- Show z₁ ≡ z₂ (mod 3^(j+1)) and hence u₁ ≡ u₂ (mod 3^(j+1))!
    have hz_mod : z₁.val % 3 ^ (j + 1) = z₂.val % 3 ^ (j + 1) := by
      rw [hz1_val, hz2_val]
      have hr_mod : r1 % 3 ^ j = r2 % 3 ^ j := by
        dsimp only [r1, r2]; rw [Nat.mod_mod_of_dvd _ h3dvd_k1, Nat.mod_mod_of_dvd _ h3dvd_k1, hmod]
      have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := pow_succ' 3 j
      have hd1 := Nat.div_add_mod r1 (3 ^ j)
      have hd2 := Nat.div_add_mod r2 (3 ^ j)
      have hrem1 : 3 * (r1 % 3 ^ j) + 1 < 3 ^ (j + 1) := by
        have := Nat.mod_lt r1 (by positivity : 0 < 3 ^ j); omega
      have hrem2 : 3 * (r2 % 3 ^ j) + 1 < 3 ^ (j + 1) := by
        have := Nat.mod_lt r2 (by positivity : 0 < 3 ^ j); omega
      have heq1 : 3 * r1 + 1 = (3 * (r1 % 3 ^ j) + 1) + (r1 / 3 ^ j) * 3 ^ (j + 1) := by
        rw [h3p]; linarith
      have heq2 : 3 * r2 + 1 = (3 * (r2 % 3 ^ j) + 1) + (r2 / 3 ^ j) * 3 ^ (j + 1) := by
        rw [h3p]; linarith
      rw [heq1, heq2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hrem1, Nat.mod_eq_of_lt hrem2, hr_mod]
    have hu_mod : u₁.val % 3 ^ (j + 1) = u₂.val % 3 ^ (j + 1) :=
      two_mul_mod_three_pow_eq_iff (j + 1) (k + 2) (by omega) u₁ u₂ (by rw [h2u1, h2u2]; exact hz_mod)
    have hwu : w u₁ = w u₂ := hcj u₁ u₂ hu1_cop hu2_cop hu_mod
    have hwz : w z₁ = w z₂ := hcj z₁ z₂ hz1_cop hz2_cop hz_mod
    -- Show src u₁ = w b₁ and src u₂ = w b₂ (since w is constant mod 3^(k+1))!
    have hsrc_eq : ∀ (b : ZMod (3 ^ (k + 2))), b.val % 3 ≠ 0 →
        let r0 := b.val % 3 ^ (k + 1)
        let z0 : ZMod (3 ^ (k + 2)) := ((3 * r0 + 1 : ℕ) : ZMod (3 ^ (k + 2)))
        let u0 : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z0
        src u0 = w b := by
      intro b hb r0 z0 u0
      have hr0_lt : r0 < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
      have hz0_lt : 3 * r0 + 1 < 3 ^ (k + 2) := by
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have h2u0 : (2 : ZMod (3 ^ (k + 2))) * u0 = z0 := by
        dsimp only [u0]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      have hz0_val : z0.val = 3 * r0 + 1 := by dsimp only [z0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz0_lt]
      have hr0_cop : r0 % 3 ≠ 0 := by dsimp only [r0]; rw [Nat.mod_mod_of_dvd _ h3dvd_k1']; exact hb
      dsimp only [src]
      rw [h2u0, hz0_val, show (3 * r0 + 1) % 3 = 1 by omega, show (3 * r0 + 1) / 3 = r0 by omega]
      split_ifs with hc0
      · rw [cosetMeanQ_one_succ]
        have hbr_val : ((r0 : ZMod (3 ^ (k + 1))).val) = r0 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr0_lt]
        rw [hbr_val]
        have hlift : ∀ c : ℕ, c < 3 → w ((r0 + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) = w b := by
          intro c hc
          have hlt : r0 + c * 3 ^ (k + 1) < 3 ^ (k + 2) := by
            have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
          have hval : ((r0 + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))).val = r0 + c * 3 ^ (k + 1) := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hcop : ((r0 + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))).val % 3 ≠ 0 := by
            rw [hval, add_mul_three_pow_succ_mod3 k r0 c]; exact hr0_cop
          have hmod_top : ((r0 + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))).val % 3 ^ (k + 1) =
              b.val % 3 ^ (k + 1) := by
            rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0_lt]
          exact hconst_top _ b hcop hb hmod_top
        have e0 := hlift 0 (by decide)
        have e1 := hlift 1 (by decide)
        have e2 := hlift 2 (by decide)
        simp only [zero_mul, add_zero, one_mul] at e0 e1
        rw [e0, e1, e2]; ring
      · exact absurd ⟨rfl, hr0_cop⟩ hc0
    have hs1 : src u₁ = w b₁ := hsrc_eq b₁ hb₁
    have hs2 : src u₂ = w b₂ := hsrc_eq b₂ hb₂
    have hr1_eq := hw_rec u₁ hu1_cop
    have hr2_eq := hw_rec u₂ hu2_cop
    rw [h2u1, hs1] at hr1_eq
    rw [h2u2, hs2] at hr2_eq
    nlinarith
  -- Induct down from k + 1 to 1!
  have hconst_down : ∀ d : ℕ, d ≤ k →
      ∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
        u₁.val % 3 ^ (k + 1 - d) = u₂.val % 3 ^ (k + 1 - d) → w u₁ = w u₂ := by
    intro d
    induction d with
    | zero => intro _; simpa using hconst_top
    | succ d ihd =>
        intro hdk
        have hprev := ihd (by omega)
        have hj_eq : k + 1 - d = (k + 1 - (d + 1)) + 1 := by omega
        rw [hj_eq] at hprev
        exact hdesc (k + 1 - (d + 1)) (by omega) (by omega) hprev
  have hconst_mod3 : ∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
      u₁.val % 3 = u₂.val % 3 → w u₁ = w u₂ := by
    have h := hconst_down k le_rfl
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, pow_one] at h
    exact h
  -- Final contradiction at z₁ = 4 (4/3 = 1, 3 ∤ 1 → src > 0) vs z₂ = 1 (1/3 = 0, 3 ∣ 0 → src = 0)!
  have h9_le : 9 ≤ 3 ^ (k + 2) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  let z₁ : ZMod (3 ^ (k + 2)) := ((4 : ℕ) : ZMod (3 ^ (k + 2)))
  let z₂ : ZMod (3 ^ (k + 2)) := ((1 : ℕ) : ZMod (3 ^ (k + 2)))
  have hz1_val : z₁.val = 4 := by dsimp only [z₁]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hz2_val : z₂.val = 1 := by dsimp only [z₂]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let u₁ : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z₁
  let u₂ : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z₂
  have h2u1 : (2 : ZMod (3 ^ (k + 2))) * u₁ = z₁ := by
    dsimp only [u₁]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
  have h2u2 : (2 : ZMod (3 ^ (k + 2))) * u₂ = z₂ := by
    dsimp only [u₂]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
  have hu1_mod : u₁.val % 3 = 2 := by
    have h := two_mul_val_mod3 (k + 1) u₁; rw [h2u1, hz1_val] at h; omega
  have hu2_mod : u₂.val % 3 = 2 := by
    have h := two_mul_val_mod3 (k + 1) u₂; rw [h2u2, hz2_val] at h; omega
  have hwu : w u₁ = w u₂ := hconst_mod3 u₁ u₂ (by omega) (by omega) (by omega)
  have hwz : w z₁ = w z₂ := hconst_mod3 z₁ z₂ (by rw [hz1_val]; decide) (by rw [hz2_val]; decide)
    (by rw [hz1_val, hz2_val])
  have hsrc2_zero : src u₂ = 0 := by
    dsimp only [src]; rw [h2u2, hz2_val]
    split_ifs with hc
    · exfalso; exact (by decide : ¬ (1 % 3 = 1 ∧ (1 / 3) % 3 ≠ 0)) hc
    · rfl
  have hsrc1_pos : 0 < src u₁ := by
    dsimp only [src]
    rw [h2u1, hz1_val]
    split_ifs with hc
    · rw [cosetMeanQ_one_succ]
      have h1_lt : 1 < 3 ^ (k + 1) := by
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1val : (((4 / 3 : ℕ) : ZMod (3 ^ (k + 1))).val) = 1 := by
        rw [show 4 / 3 = 1 by decide, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
      rw [h1val]
      have hp : ∀ c : ℕ, c < 3 → 0 < w ((1 + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
        intro c hc
        apply hw_pos
        have hlt : 1 + c * 3 ^ (k + 1) < 3 ^ (k + 2) := by
          have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, add_mul_three_pow_succ_mod3 k 1 c]; decide
      have p0 := hp 0 (by decide)
      have p1 := hp 1 (by decide)
      have p2 := hp 2 (by decide)
      simp only [zero_mul, add_zero, one_mul] at p0 p1
      exact div_pos (add_pos (add_pos p0 p1) p2) (by norm_num)
    · exact absurd (by decide : 4 % 3 = 1 ∧ (4 / 3) % 3 ≠ 0) hc
  have hr1 := hw_rec u₁ (by omega)
  have hr2 := hw_rec u₂ (by omega)
  rw [h2u1] at hr1
  rw [h2u2, hsrc2_zero] at hr2
  nlinarith

/-- **FINITE-LEVEL `L^q` MINKOWSKI-PERRON BARRIER (`[IT1A]`, `∀ r ≥ 2, p ∈ (0, 1), q > 1`)**:
NO strictly positive weight `w > 0` on `(ZMod (3^r))^×` can EVER satisfy
`∀ u, 3 ∤ u → minkowskiCosetOp p r q w u ≤ w u`! -/
theorem finite_level_minkowski_perron_barrier {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < q)
    {r : ℕ} (hr : 2 ≤ r) (w : ZMod (3 ^ r) → ℝ)
    (hw_pos : ∀ u : ZMod (3 ^ r), u.val % 3 ≠ 0 → 0 < w u) :
    ¬ (∀ u : ZMod (3 ^ r), u.val % 3 ≠ 0 → minkowskiCosetOp p r q w u ≤ w u) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  intro hle
  let S := (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun u => u.val % 3 ≠ 0)
  have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ (k + 1)) := by
    have hlt : (1 - p) ^ (2 * 3 ^ (k + 1)) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
    linarith
  have hcm_ge : ∀ b : ZMod (3 ^ (k + 1)), b.val % 3 ≠ 0 →
      cosetMeanQ (k + 2) 1 w b ≤ cosetMeanQ (k + 2) q w b ∧
      (cosetMeanQ (k + 2) q w b = cosetMeanQ (k + 2) 1 w b →
        w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) = w ((b.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) ∧
        w ((b.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
          w ((b.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) := by
    intro b hb
    have hpos : ∀ c : ℕ, c < 3 → 0 < w ((b.val + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
      intro c hc
      apply hw_pos
      have hlt : b.val + c * 3 ^ (k + 1) < 3 ^ (k + 2) := by
        have h1 := b.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, add_mul_three_pow_succ_mod3 k b.val c]; exact hb
    have h0 := hpos 0 (by decide); simp only [zero_mul, add_zero] at h0
    have h1 := hpos 1 (by decide); simp only [one_mul] at h1
    have h2 := hpos 2 (by decide)
    exact cosetMeanQ_ge_one hq w b h0 h1 h2
  have hop_ge : ∀ u : ZMod (3 ^ (k + 2)),
      minkowskiCosetOp p (k + 2) 1 w u ≤ minkowskiCosetOp p (k + 2) q w u := by
    intro u
    unfold minkowskiCosetOp
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hden_pos.le)
    refine mul_le_mul_of_nonneg_left ?_ (by have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) j; positivity)
    split_ifs with hc
    · have hlt : ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u)).val / 3 < 3 ^ (k + 1) := by
        have h := ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u)).val_lt
        have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
      have hcop : ((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u)).val / 3 : ℕ) :
          ZMod (3 ^ (k + 1))).val % 3 ≠ 0 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hc.2
      exact (hcm_ge _ hcop).1
    · exact le_rfl
  -- Conservation of q = 1 forces equality T_1 w = T_q w = w on ALL of S!
  have hsum_1 := sum_minkowskiCosetOp_one hp0 hp1 k w
  have hsum_le1 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u ≤
      ∑ u ∈ S, minkowskiCosetOp p (k + 2) q w u := Finset.sum_le_sum fun u _ => hop_ge u
  have hsum_le2 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) q w u ≤ ∑ u ∈ S, w u :=
    Finset.sum_le_sum fun u hu => hle u (Finset.mem_filter.mp hu).2
  have heq_sum1 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u =
      ∑ u ∈ S, minkowskiCosetOp p (k + 2) q w u := le_antisymm hsum_le1 (hsum_le2.trans_eq hsum_1.symm)
  have heq_sum2 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) q w u = ∑ u ∈ S, w u :=
    le_antisymm hsum_le2 (by linarith)
  have hpt_1q : ∀ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u = minkowskiCosetOp p (k + 2) q w u := by
    have hdiff : ∑ u ∈ S, (minkowskiCosetOp p (k + 2) q w u - minkowskiCosetOp p (k + 2) 1 w u) = 0 := by
      rw [Finset.sum_sub_distrib, heq_sum1, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sub_nonneg.mpr (hop_ge u))).mp hdiff
    intro u hu; exact (sub_eq_zero.mp (h0 u hu)).symm
  have hpt_qw : ∀ u ∈ S, minkowskiCosetOp p (k + 2) q w u = w u := by
    have hdiff : ∑ u ∈ S, (w u - minkowskiCosetOp p (k + 2) q w u) = 0 := by
      rw [Finset.sum_sub_distrib, heq_sum2, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu =>
      sub_nonneg.mpr (hle u (Finset.mem_filter.mp hu).2))).mp hdiff
    intro u hu; exact (sub_eq_zero.mp (h0 u hu)).symm
  have hfix : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ≠ 0 → minkowskiCosetOp p (k + 2) 1 w u = w u := by
    intro u hu
    have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    exact (hpt_1q u hmem).trans (hpt_qw u hmem)
  -- Deduce cosetMeanQ q = cosetMeanQ 1 at every coprime b (via the j = 0 term!), so w is constant mod 3^(k+1)!
  have hcm_eq : ∀ b : ZMod (3 ^ (k + 1)), b.val % 3 ≠ 0 →
      cosetMeanQ (k + 2) q w b = cosetMeanQ (k + 2) 1 w b := by
    intro b hb
    let z : ZMod (3 ^ (k + 2)) := ((3 * b.val + 1 : ℕ) : ZMod (3 ^ (k + 2)))
    have hz_lt : 3 * b.val + 1 < 3 ^ (k + 2) := by
      have h := b.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
    have hz_val : z.val = 3 * b.val + 1 := by dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz_lt]
    let u0 : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z
    have h2u0 : (2 : ZMod (3 ^ (k + 2))) * u0 = z := by
      dsimp only [u0]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have hu0_cop : u0.val % 3 ≠ 0 := by
      have h := two_mul_val_mod3 (k + 1) u0; rw [h2u0, hz_val] at h; omega
    have hmem : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_cop⟩
    have heq_u0 := hpt_1q u0 hmem
    unfold minkowskiCosetOp at heq_u0
    let fq : ℕ → ℝ := fun j =>
      if ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val % 3 = 1 ∧
          (((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3) % 3 ≠ 0 then
        cosetMeanQ (k + 2) q w
          (((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
      else 0
    let f1 : ℕ → ℝ := fun j =>
      if ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val % 3 = 1 ∧
          (((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3) % 3 ≠ 0 then
        cosetMeanQ (k + 2) 1 w
          (((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
      else 0
    have hsum_eq' :
        ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * (fq j - f1 j) = 0 := by
      have hcancel : ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * f1 j =
          ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * fq j :=
        mul_left_cancel₀ (inv_ne_zero hden_pos.ne') heq_u0
      have hsub : ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)),
          (3 * p * (1 - p) ^ j * fq j - 3 * p * (1 - p) ^ j * f1 j) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      refine Eq.trans ?_ hsub
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn : ∀ j ∈ Finset.range (2 * 3 ^ (k + 1)),
        0 ≤ 3 * p * (1 - p) ^ j * (fq j - f1 j) := by
      intro j _
      refine mul_nonneg (by have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) j; positivity) ?_
      dsimp only [fq, f1]
      split_ifs with hc
      · have hlt : ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 < 3 ^ (k + 1) := by
          have h := ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val_lt
          have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
        have hcop : ((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 : ℕ) :
            ZMod (3 ^ (k + 1))).val % 3 ≠ 0 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hc.2
        exact sub_nonneg.mpr (hcm_ge _ hcop).1
      · simp
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq' 0
      (Finset.mem_range.mpr (by positivity))
    dsimp only [fq, f1] at hterm0
    rw [pow_zero (1 - p), mul_one, pow_zero (2 : ZMod (3 ^ (k + 2))), one_mul, h2u0, hz_val,
      show (3 * b.val + 1) % 3 = 1 by omega, show (3 * b.val + 1) / 3 = b.val by omega,
      ZMod.natCast_zmod_val] at hterm0
    split_ifs at hterm0 with hcb
    · have h3p_ne : 3 * p ≠ 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left h3p_ne)
    · exact absurd ⟨rfl, hb⟩ hcb
  have hconst_top : ∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
      u₁.val % 3 ^ (k + 1) = u₂.val % 3 ^ (k + 1) → w u₁ = w u₂ := by
    intro u₁ u₂ hu₁ _ hmod
    have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hlt : u₁.val % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
    let b : ZMod (3 ^ (k + 1)) := ((u₁.val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1)))
    have hb_val : b.val = u₁.val % 3 ^ (k + 1) := by
      dsimp only [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hb_cop : b.val % 3 ≠ 0 := by rw [hb_val, Nat.mod_mod_of_dvd _ h3dvd]; exact hu₁
    obtain ⟨e01, e12⟩ := (hcm_ge b hb_cop).2 (hcm_eq b hb_cop)
    have hlift_eq : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ^ (k + 1) = b.val →
        w u = w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) := by
      intro u hum
      have hdiv_lt : u.val / 3 ^ (k + 1) < 3 := by
        have h := u.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hu_eq : u = ((b.val + (u.val / 3 ^ (k + 1)) * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
        have hd : b.val + (u.val / 3 ^ (k + 1)) * 3 ^ (k + 1) = u.val := by
          rw [← hum]; linarith [Nat.div_add_mod u.val (3 ^ (k + 1))]
        rw [hd, ZMod.natCast_zmod_val]
      rw [hu_eq]
      have hc := hdiv_lt
      interval_cases (u.val / 3 ^ (k + 1))
      · simp
      · simp only [one_mul]; exact e01.symm
      · exact (e01.trans e12).symm
    rw [hlift_eq u₁ hb_val.symm, hlift_eq u₂ (hmod.symm.trans hb_val.symm)]
  exact coset_mean_one_fixed_point_absurd hp0 hp1 k w hw_pos hconst_top hfix

/-- **FINITE-LEVEL `L^∞` MAX-PERRON BARRIER (`[IT1A]`, `∀ r ≥ 2, p ∈ (0, 1)`)**:
NO strictly positive weight `w > 0` on `(ZMod (3^r))^×` can EVER satisfy
`∀ u, 3 ∤ u → maxCosetOp p r w u ≤ w u`! -/
theorem finite_level_max_perron_barrier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (hr : 2 ≤ r) (w : ZMod (3 ^ r) → ℝ)
    (hw_pos : ∀ u : ZMod (3 ^ r), u.val % 3 ≠ 0 → 0 < w u) :
    ¬ (∀ u : ZMod (3 ^ r), u.val % 3 ≠ 0 → maxCosetOp p r w u ≤ w u) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  intro hle
  let S := (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun u => u.val % 3 ≠ 0)
  have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ (k + 1)) := by
    have hlt : (1 - p) ^ (2 * 3 ^ (k + 1)) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
    linarith
  have hop_ge : ∀ u : ZMod (3 ^ (k + 2)),
      minkowskiCosetOp p (k + 2) 1 w u ≤ maxCosetOp p (k + 2) w u := by
    intro u
    unfold minkowskiCosetOp maxCosetOp
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hden_pos.le)
    refine mul_le_mul_of_nonneg_left ?_ (by have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) j; positivity)
    split_ifs
    · exact (cosetMax_ge_one (k + 2) w _).1
    · exact le_rfl
  have hsum_1 := sum_minkowskiCosetOp_one hp0 hp1 k w
  have hsum_le1 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u ≤ ∑ u ∈ S, maxCosetOp p (k + 2) w u :=
    Finset.sum_le_sum fun u _ => hop_ge u
  have hsum_le2 : ∑ u ∈ S, maxCosetOp p (k + 2) w u ≤ ∑ u ∈ S, w u :=
    Finset.sum_le_sum fun u hu => hle u (Finset.mem_filter.mp hu).2
  have heq_sum1 : ∑ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u = ∑ u ∈ S, maxCosetOp p (k + 2) w u :=
    le_antisymm hsum_le1 (hsum_le2.trans_eq hsum_1.symm)
  have heq_sum2 : ∑ u ∈ S, maxCosetOp p (k + 2) w u = ∑ u ∈ S, w u := le_antisymm hsum_le2 (by linarith)
  have hpt_1m : ∀ u ∈ S, minkowskiCosetOp p (k + 2) 1 w u = maxCosetOp p (k + 2) w u := by
    have hdiff : ∑ u ∈ S, (maxCosetOp p (k + 2) w u - minkowskiCosetOp p (k + 2) 1 w u) = 0 := by
      rw [Finset.sum_sub_distrib, heq_sum1, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sub_nonneg.mpr (hop_ge u))).mp hdiff
    intro u hu; exact (sub_eq_zero.mp (h0 u hu)).symm
  have hpt_mw : ∀ u ∈ S, maxCosetOp p (k + 2) w u = w u := by
    have hdiff : ∑ u ∈ S, (w u - maxCosetOp p (k + 2) w u) = 0 := by
      rw [Finset.sum_sub_distrib, heq_sum2, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu =>
      sub_nonneg.mpr (hle u (Finset.mem_filter.mp hu).2))).mp hdiff
    intro u hu; exact (sub_eq_zero.mp (h0 u hu)).symm
  have hfix : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ≠ 0 → minkowskiCosetOp p (k + 2) 1 w u = w u := by
    intro u hu
    have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    exact (hpt_1m u hmem).trans (hpt_mw u hmem)
  have hcm_eq : ∀ b : ZMod (3 ^ (k + 1)), b.val % 3 ≠ 0 →
      cosetMax (k + 2) w b = cosetMeanQ (k + 2) 1 w b := by
    intro b hb
    let z : ZMod (3 ^ (k + 2)) := ((3 * b.val + 1 : ℕ) : ZMod (3 ^ (k + 2)))
    have hz_lt : 3 * b.val + 1 < 3 ^ (k + 2) := by
      have h := b.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
    have hz_val : z.val = 3 * b.val + 1 := by dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz_lt]
    let u0 : ZMod (3 ^ (k + 2)) := inv2ModThreePow (k + 2) * z
    have h2u0 : (2 : ZMod (3 ^ (k + 2))) * u0 = z := by
      dsimp only [u0]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have hu0_cop : u0.val % 3 ≠ 0 := by
      have h := two_mul_val_mod3 (k + 1) u0; rw [h2u0, hz_val] at h; omega
    have heq_u0 := hpt_1m u0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_cop⟩)
    unfold minkowskiCosetOp maxCosetOp at heq_u0
    let fm : ℕ → ℝ := fun j =>
      if ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val % 3 = 1 ∧
          (((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3) % 3 ≠ 0 then
        cosetMax (k + 2) w
          (((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
      else 0
    let f1 : ℕ → ℝ := fun j =>
      if ((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val % 3 = 1 ∧
          (((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3) % 3 ≠ 0 then
        cosetMeanQ (k + 2) 1 w
          (((((2 : ZMod (3 ^ (k + 2))) * ((2 : ZMod (3 ^ (k + 2))) ^ j * u0)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))))
      else 0
    have hsum_eq' :
        ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * (fm j - f1 j) = 0 := by
      have hcancel : ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * f1 j =
          ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), 3 * p * (1 - p) ^ j * fm j :=
        mul_left_cancel₀ (inv_ne_zero hden_pos.ne') heq_u0
      have hsub : ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)),
          (3 * p * (1 - p) ^ j * fm j - 3 * p * (1 - p) ^ j * f1 j) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      refine Eq.trans ?_ hsub
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn : ∀ j ∈ Finset.range (2 * 3 ^ (k + 1)),
        0 ≤ 3 * p * (1 - p) ^ j * (fm j - f1 j) := by
      intro j _
      refine mul_nonneg (by have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) j; positivity) ?_
      dsimp only [fm, f1]
      split_ifs
      · exact sub_nonneg.mpr (cosetMax_ge_one (k + 2) w _).1
      · simp
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq' 0
      (Finset.mem_range.mpr (by positivity))
    dsimp only [fm, f1] at hterm0
    rw [pow_zero (1 - p), mul_one, pow_zero (2 : ZMod (3 ^ (k + 2))), one_mul, h2u0, hz_val,
      show (3 * b.val + 1) % 3 = 1 by omega, show (3 * b.val + 1) / 3 = b.val by omega,
      ZMod.natCast_zmod_val] at hterm0
    split_ifs at hterm0 with hcb
    · have h3p_ne : 3 * p ≠ 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left h3p_ne)
    · exact absurd ⟨rfl, hb⟩ hcb
  have hconst_top : ∀ u₁ u₂ : ZMod (3 ^ (k + 2)), u₁.val % 3 ≠ 0 → u₂.val % 3 ≠ 0 →
      u₁.val % 3 ^ (k + 1) = u₂.val % 3 ^ (k + 1) → w u₁ = w u₂ := by
    intro u₁ u₂ hu₁ _ hmod
    have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hlt : u₁.val % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
    let b : ZMod (3 ^ (k + 1)) := ((u₁.val % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1)))
    have hb_val : b.val = u₁.val % 3 ^ (k + 1) := by
      dsimp only [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hb_cop : b.val % 3 ≠ 0 := by rw [hb_val, Nat.mod_mod_of_dvd _ h3dvd]; exact hu₁
    obtain ⟨e01, e12⟩ := (cosetMax_ge_one (k + 2) w b).2 (hcm_eq b hb_cop)
    have hlift_eq : ∀ u : ZMod (3 ^ (k + 2)), u.val % 3 ^ (k + 1) = b.val →
        w u = w ((b.val : ℕ) : ZMod (3 ^ (k + 2))) := by
      intro u hum
      have hdiv_lt : u.val / 3 ^ (k + 1) < 3 := by
        have h := u.val_lt; have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hu_eq : u = ((b.val + (u.val / 3 ^ (k + 1)) * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
        have hd : b.val + (u.val / 3 ^ (k + 1)) * 3 ^ (k + 1) = u.val := by
          rw [← hum]; linarith [Nat.div_add_mod u.val (3 ^ (k + 1))]
        rw [hd, ZMod.natCast_zmod_val]
      rw [hu_eq]
      have hc := hdiv_lt
      interval_cases (u.val / 3 ^ (k + 1))
      · simp
      · simp only [one_mul]; exact e01.symm
      · exact (e01.trans e12).symm
    rw [hlift_eq u₁ hb_val.symm, hlift_eq u₂ (hmod.symm.trans hb_val.symm)]
  exact coset_mean_one_fixed_point_absurd hp0 hp1 k w hw_pos hconst_top hfix

-- ============================================================================
-- §3. INFINITE MERSENNE RESONANCE TOWER (`[IU1A]`, `|μ(2^k - 1)|^2 → 1`)
-- ============================================================================

/-- Mersenne-orbit Fourier average `μ(2^k - 1) = (1/k) ∑_{j=0}^{k-1} exp(-2π i · 2^j / (2^k - 1))`. -/
noncomputable def mersenneResAvg (k : ℕ) : ℂ :=
  ((k : ℂ)⁻¹) *
    ∑ j ∈ Finset.range k,
      Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I)

private theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have heq : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, heq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      linarith
    nlinarith
  have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]
    have hs := Real.sin_sq_le_sq (x := θ / 2)
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- Exact quantitative Mersenne resonance bound `‖μ(2^k - 1) - 1‖ ≤ 2π / k` (`∀ k ≥ 1`)! -/
theorem norm_mersenneResAvg_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    ‖mersenneResAvg k - 1‖ ≤ 2 * Real.pi / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hm_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hone : (1 : ℂ) = ((k : ℂ)⁻¹) * ∑ _j ∈ Finset.range k, (1 : ℂ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hkC_ne]
  have hdiff : mersenneResAvg k - 1 =
      ((k : ℂ)⁻¹) * ∑ j ∈ Finset.range k,
        (Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I) - 1) := by
    unfold mersenneResAvg
    conv_lhs => rw [hone]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ j ∈ Finset.range k,
          (Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I) - 1)‖ ≤
        ∑ j ∈ Finset.range k, 2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_exp_ofReal_mul_I_sub_one_le _).trans_eq ?_
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hgeom_nat : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
    clear hk hk_pos hkC_ne hpow_ge2 hm_pos hone hdiff hsum_le
    induction k with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        omega
  have hgeom_real : ∑ j ∈ Finset.range k, 2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) =
      2 * Real.pi := by
    have hfact : ∑ j ∈ Finset.range k, 2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) =
        (2 * Real.pi / ((2 ^ k - 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range k, ((2 ^ j : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfact, ← Nat.cast_sum, hgeom_nat]
    field_simp [hm_pos.ne']
  calc ((k : ℝ)⁻¹) *
        ‖∑ j ∈ Finset.range k,
          (Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I) - 1)‖
      ≤ ((k : ℝ)⁻¹) *
          ∑ j ∈ Finset.range k, 2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)
    _ = ((k : ℝ)⁻¹) * (2 * Real.pi) := by rw [hgeom_real]
    _ = 2 * Real.pi / (k : ℝ) := by ring

/-- **INFINITE MERSENNE RESONANCE TOWER THEOREM (`[IU1A]`)**:
1. For EVERY `k ≥ 1`, `1 - 4π / k ≤ ‖mersenneResAvg k‖ ^ 2 ≤ 1`,
2. `‖mersenneResAvg k‖ ^ 2 → 1` as `k → ∞` (explaining why single-step `L^2` cannot contract
   uniformly across the infinite Mersenne resonance tower `2^k - 1`)! -/
theorem mersenne_resonance_tower_tendsto_one :
    (∀ k : ℕ, 1 ≤ k → 1 - 4 * Real.pi / (k : ℝ) ≤ ‖mersenneResAvg k‖ ^ 2 ∧
      ‖mersenneResAvg k‖ ^ 2 ≤ 1) ∧
    Tendsto (fun k : ℕ => ‖mersenneResAvg k‖ ^ 2) atTop (nhds 1) := by
  have hbnd : ∀ k : ℕ, 1 ≤ k →
      1 - 4 * Real.pi / (k : ℝ) ≤ ‖mersenneResAvg k‖ ^ 2 ∧ ‖mersenneResAvg k‖ ^ 2 ≤ 1 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub := norm_mersenneResAvg_sub_one_le hk
    have hge1 : 1 - 2 * Real.pi / (k : ℝ) ≤ ‖mersenneResAvg k‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖mersenneResAvg k‖ ≤ ‖(1 : ℂ) - mersenneResAvg k‖ :=
        norm_sub_norm_le 1 (mersenneResAvg k)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hle1 : ‖mersenneResAvg k‖ ≤ 1 := by
      unfold mersenneResAvg
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ j ∈ Finset.range k,
          Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I)‖ ≤
          (k : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ j ∈ Finset.range k,
            ‖Complex.exp ((-(2 * Real.pi * ((2 ^ j : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) : ℝ) * Complex.I)‖ = 1 :=
          fun _ _ => Complex.norm_exp_ofReal_mul_I _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      calc ((k : ℝ)⁻¹) * _ ≤ ((k : ℝ)⁻¹) * (k : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hk_pos.le)
        _ = 1 := inv_mul_cancel₀ hk_pos.ne'
    refine ⟨?_, ?_⟩
    · have hident : ‖mersenneResAvg k‖ ^ 2 - (1 - 4 * Real.pi / (k : ℝ)) =
          (‖mersenneResAvg k‖ - 1) ^ 2 + 2 * (‖mersenneResAvg k‖ - (1 - 2 * Real.pi / (k : ℝ))) := by
        ring
      linarith [sq_nonneg (‖mersenneResAvg k‖ - 1)]
    · nlinarith [norm_nonneg (mersenneResAvg k)]
  refine ⟨hbnd, ?_⟩
  have hlow : Tendsto (fun k : ℕ => 1 - 4 * Real.pi / (k : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun k : ℕ => (4 * Real.pi) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    exact ⟨1, fun k hk => (hbnd k hk).1⟩
  · rw [Filter.eventually_atTop]
    exact ⟨1, fun k hk => (hbnd k hk).2⟩

-- ============================================================================
-- §4. EXACT `1/4`-CONE LIFT-ANNIHILATION LAW & UNCONDITIONAL `2`-STEP `L^∞`
--     CONTRACTION (`≤ 2/3 < 1` AT CRITICAL `p = 1/2`, ALL `n : ℕ`!) (`[IU1B]`)
-- ============================================================================

/-- The `1/4`-centered positive-kernel cone `Q_n = {t : 1/4 ≤ (2^t mod 3^(n+1)) / 3^(n+1) ≤ 3/4}`. -/
def quarterCone (n : ℕ) (t : ZMod (2 * 3 ^ n)) : Prop :=
  3 ^ (n + 1) ≤ 4 * (twoPowMod n t).val ∧ 4 * (twoPowMod n t).val ≤ 3 * 3 ^ (n + 1)

instance quarterCone_decidable (n : ℕ) (t : ZMod (2 * 3 ^ n)) : Decidable (quarterCone n t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Masking projection `Q_n` onto the `1/4`-cone `quarterCone n`. -/
def quarterConeMask (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ n)) : ℂ :=
  if quarterCone n t then f t else 0

/-- `k`-step iterated `1/4`-cone-restricted shell operator `(Q_{n+k} A_{n+k-1}^{(p)}) ⋯ (Q_{n+1} A_n^{(p)})`. -/
noncomputable def quarterConeIter (p : ℝ) (n : ℕ) :
    (k : ℕ) → (ZMod (2 * 3 ^ n) → ℂ) → (ZMod (2 * 3 ^ (n + k)) → ℂ)
  | 0, f => f
  | k + 1, f => quarterConeMask (n + k + 1) (shellOpP p (n + k) (quarterConeIter p n k f))

private theorem twoPowMod_succ_mod_three_pow (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1))) :
    (twoPowMod (n + 1) s).val % 3 ^ (n + 1) = (twoPowMod n (projShell n s)).val := by
  have h3dvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := by rw [pow_succ]; exact dvd_mul_right _ 3
  have hproj : projShell n s = (s.val : ZMod (2 * 3 ^ n)) := by
    unfold projShell
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast]
  rw [hproj, twoPowMod_natCast]
  unfold twoPowMod
  have hc1 : (2 : ZMod (3 ^ (n + 2))) ^ s.val = ((2 ^ s.val : ℕ) : ZMod (3 ^ (n + 2))) := by push_cast; rfl
  have hc2 : (2 : ZMod (3 ^ (n + 1))) ^ s.val = ((2 ^ s.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
  rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]

private theorem twoPowMod_val_coprime (n : ℕ) (t : ZMod (2 * 3 ^ n)) :
    (twoPowMod n t).val % 3 ≠ 0 := by
  unfold twoPowMod
  have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hc : (2 : ZMod (3 ^ (n + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
  rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  induction t.val with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod]; omega

private theorem twoPowMod_surj_coprime (n : ℕ) (z : ZMod (3 ^ (n + 1))) (hz : z.val % 3 ≠ 0) :
    ∃ t : ZMod (2 * 3 ^ n), twoPowMod n t = z := by
  let Sp := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 ≠ 0)
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun y => y.val % 3 = 0)
  have hsub : Finset.image (twoPowMod n) Finset.univ ⊆ Sp := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, twoPowMod_val_coprime n t⟩
  have hcard_im : (Finset.image (twoPowMod n) Finset.univ).card = 2 * 3 ^ n := by
    rw [Finset.card_image_of_injective _ (twoPowMod_injective n), Finset.card_univ, ZMod.card]
  have hcard_S0 : S0.card = 3 ^ n := by
    have hbij : S0 = Finset.image (fun (j : ZMod (3 ^ n)) =>
        (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1)))) Finset.univ := by
      ext y
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        have hlt : y.val / 3 < 3 ^ n := by
          have h := y.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
        refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ n)), ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hd : 3 * (y.val / 3) = y.val := by omega
        have hc : ((3 * (y.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) = y := by rw [hd, ZMod.natCast_zmod_val]
        simpa using hc
      · rintro ⟨j, rfl⟩
        have hlt : 3 * j.val < 3 ^ (n + 1) := by
          have h := j.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
        have hc : (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1))) =
            ((3 * j.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro j₁ j₂ h
      have hval : ∀ j : ZMod (3 ^ n),
          ((3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1)))).val = 3 * j.val := by
        intro j
        have hlt : 3 * j.val < 3 ^ (n + 1) := by
          have h := j.val_lt; have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
        have hc : (3 : ZMod (3 ^ (n + 1))) * (j.val : ZMod (3 ^ (n + 1))) =
            ((3 * j.val : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv := congrArg ZMod.val h
      rw [hval j₁, hval j₂] at hv
      exact ZMod.val_injective (3 ^ n) (by omega)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (n + 1)))) = S0 ∪ Sp := by
    ext y; simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]; intro y h0 hp
    simp only [S0, Sp, Finset.mem_filter] at h0 hp; exact hp.2 h0.2
  have hcard_Sp : Sp.card = 2 * 3 ^ n := by
    have htot : S0.card + Sp.card = 3 ^ (n + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, ZMod.card]
    have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    omega
  have heq : Finset.image (twoPowMod n) Finset.univ = Sp :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im, hcard_Sp])
  have hz_im : z ∈ Finset.image (twoPowMod n) Finset.univ := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  rcases Finset.mem_image.mp hz_im with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

private theorem four_not_dvd_three_pow (m : ℕ) : 3 ^ m % 4 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Nat.mul_mod]; omega

/-- **EXACT `1/4`-CONE UNIQUE-LIFT & `(5/12, 7/12)` PINNING THEOREM (`[IU1B]`, ALL `n : ℕ`)**:
For EVERY `n : ℕ` and EVERY `t ∈ Q_n`:
1. There exists a **UNIQUE** lift `s : ZMod (2 · 3^(n+1))` with `projShell n s = t` and `s ∈ Q_{n+1}`,
2. That unique lift lies strictly inside `(5/12, 7/12)`:
   `5 · 3^(n+2) < 12 · (twoPowMod (n+1) s).val < 7 · 3^(n+2)`! -/
theorem quarterCone_unique_lift_and_five_twelve (n : ℕ) (t : ZMod (2 * 3 ^ n))
    (ht : quarterCone n t) :
    (∃! s : ZMod (2 * 3 ^ (n + 1)), projShell n s = t ∧ quarterCone (n + 1) s) ∧
    ∀ s : ZMod (2 * 3 ^ (n + 1)), projShell n s = t → quarterCone (n + 1) s →
      5 * 3 ^ (n + 2) < 12 * (twoPowMod (n + 1) s).val ∧
      12 * (twoPowMod (n + 1) s).val < 7 * 3 ^ (n + 2) := by
  let M := 3 ^ (n + 1)
  have h3M : 3 ^ (n + 2) = 3 * M := pow_succ' 3 (n + 1)
  have hM_mod4 : M % 4 ≠ 0 := four_not_dvd_three_pow (n + 1)
  have h3M_mod4 : (3 * M) % 4 ≠ 0 := by omega
  let y := (twoPowMod n t).val
  have hy_lt : y < M := (twoPowMod n t).val_lt
  have hy_strict : M < 4 * y ∧ 4 * y < 3 * M := by
    have h1 := ht.1; have h2 := ht.2
    change M ≤ 4 * y at h1; change 4 * y ≤ 3 * M at h2
    omega
  -- Construct the q = 1 lift s1 with (twoPowMod (n+1) s1).val = y + M!
  have hyM_lt : y + M < 3 ^ (n + 2) := by omega
  let z1 : ZMod (3 ^ (n + 2)) := ((y + M : ℕ) : ZMod (3 ^ (n + 2)))
  have hz1_val : z1.val = y + M := by dsimp only [z1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hyM_lt]
  have hz1_cop : z1.val % 3 ≠ 0 := by
    rw [hz1_val]
    have h := add_mul_three_pow_succ_mod3 n y 1
    simp only [one_mul] at h
    rw [h]; exact twoPowMod_val_coprime n t
  obtain ⟨s1, hs1⟩ := twoPowMod_surj_coprime (n + 1) z1 hz1_cop
  have hs1_val : (twoPowMod (n + 1) s1).val = y + M := by rw [hs1, hz1_val]
  have hs1_proj : projShell n s1 = t := by
    apply twoPowMod_injective n
    apply ZMod.val_injective
    rw [← twoPowMod_succ_mod_three_pow n s1, hs1_val]
    change (y + M) % M = y
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
  have hs1_cone : quarterCone (n + 1) s1 := by
    unfold quarterCone; rw [hs1_val, h3M]; omega
  -- Any lift s of t in Q_{n+1} MUST have (twoPowMod (n+1) s).val = y + M!
  have huniq_val : ∀ s : ZMod (2 * 3 ^ (n + 1)), projShell n s = t → quarterCone (n + 1) s →
      (twoPowMod (n + 1) s).val = y + M := by
    intro s hsp hsc
    have hmod : (twoPowMod (n + 1) s).val % M = y := by
      have h := twoPowMod_succ_mod_three_pow n s
      rw [hsp] at h; exact h
    let q := (twoPowMod (n + 1) s).val / M
    have hq_lt : q < 3 := by
      have h := (twoPowMod (n + 1) s).val_lt
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hdecomp : (twoPowMod (n + 1) s).val = y + q * M := by
      dsimp only [q]; linarith [Nat.div_add_mod (twoPowMod (n + 1) s).val M]
    have hc1 := hsc.1; have hc2 := hsc.2
    rw [hdecomp, h3M] at hc1 hc2
    have hq_eq : q = 1 := by
      interval_cases q <;> omega
    rw [hdecomp, hq_eq, one_mul]
  refine ⟨⟨s1, ⟨hs1_proj, hs1_cone⟩, fun s ⟨hsp, hsc⟩ => ?_⟩, fun s hsp hsc => ?_⟩
  · apply twoPowMod_injective (n + 1)
    apply ZMod.val_injective
    rw [huniq_val s hsp hsc, hs1_val]
  · rw [huniq_val s hsp hsc, h3M]; omega

/-- **EXACT `100%` `v = 1` LIFT-ANNIHILATION LAW (`[IU1B]`, ALL `n : ℕ`)**:
For EVERY `n : ℕ` and EVERY `s : ZMod (2 · 3^(n+1))`, if BOTH `projShell n s ∈ Q_n` AND `s ∈ Q_{n+1}`,
then `s + 1 ∉ Q_{n+1}`! -/
theorem quarterCone_lift_v1_annihilation (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1)))
    (hp : quarterCone n (projShell n s)) (hs : quarterCone (n + 1) s) :
    ¬ quarterCone (n + 1) (s + 1) := by
  have h57 := (quarterCone_unique_lift_and_five_twelve n (projShell n s) hp).2 s rfl hs
  have h2val : (twoPowMod (n + 1) (s + 1)).val = (2 * (twoPowMod (n + 1) s).val) % 3 ^ (n + 2) := by
    have hadd : twoPowMod (n + 1) (s + 1) = (2 : ZMod (3 ^ (n + 2))) * twoPowMod (n + 1) s := by
      rw [twoPowMod_add]
      have h1 : twoPowMod (n + 1) 1 = 2 := by
        have hc : (1 : ZMod (2 * 3 ^ (n + 1))) = ((1 : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by simp
        rw [hc, twoPowMod_natCast, pow_one]
      rw [h1, mul_comm]
    rw [hadd]
    have hc : (2 : ZMod (3 ^ (n + 2))) * twoPowMod (n + 1) s =
        ((2 * (twoPowMod (n + 1) s).val : ℕ) : ZMod (3 ^ (n + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  intro hnext
  have h1 := hnext.1; have h2 := hnext.2
  rw [h2val] at h1 h2
  set x := (twoPowMod (n + 1) s).val
  set N := 3 ^ (n + 2)
  by_cases hlt : 2 * x < N
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hsub_lt : 2 * x - N < N := by omega
    have hmod_eq : (2 * x) % N = 2 * x - N := by
      have : 2 * x = (2 * x - N) + N := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod_eq] at h1; omega

/-- **ARBITRARY-SHIFT `≤ 2/3` LIFT BOUND (`[IU1B]`, ALL `n : ℕ, t, v`)**:
For EVERY `n : ℕ`, EVERY `t : ZMod (2 · 3^n)`, and EVERY shift `v : ZMod (2 · 3^(n+1))`,
at most `2` of the `3` lifts `s` of `t` satisfy `s + v ∈ Q_{n+1}`! -/
theorem quarterCone_arbitrary_shift_at_most_two_lifts (n : ℕ) (t : ZMod (2 * 3 ^ n))
    (v : ZMod (2 * 3 ^ (n + 1))) :
    ((Finset.univ : Finset (ZMod (2 * 3 ^ (n + 1)))).filter
      (fun s => projShell n s = t ∧ quarterCone (n + 1) (s + v))).card ≤ 2 := by
  let F := (Finset.univ : Finset (ZMod (2 * 3 ^ (n + 1)))).filter
    (fun s => projShell n s = t ∧ quarterCone (n + 1) (s + v))
  let M := 3 ^ (n + 1)
  have h3M : 3 ^ (n + 2) = 3 * M := pow_succ' 3 (n + 1)
  let y' := (twoPowMod n (t + projShell n v)).val
  have hy'_lt : y' < M := (twoPowMod n (t + projShell n v)).val_lt
  -- Map each s ∈ F injectively to q(s) = (twoPowMod (n+1) (s+v)).val / M ∈ Fin 3!
  let qMap : ZMod (2 * 3 ^ (n + 1)) → Fin 3 := fun s =>
    ⟨(twoPowMod (n + 1) (s + v)).val / M, by
      have h := (twoPowMod (n + 1) (s + v)).val_lt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
  have hmod_eq : ∀ s ∈ F, (twoPowMod (n + 1) (s + v)).val % M = y' := by
    intro s hs
    have hsp := (Finset.mem_filter.mp hs).2.1
    have h := twoPowMod_succ_mod_three_pow n (s + v)
    rw [map_add, hsp] at h
    exact h
  have hinj : Set.InjOn qMap F := by
    intro s₁ hs₁ s₂ hs₂ hq
    have hq_val : (twoPowMod (n + 1) (s₁ + v)).val / M = (twoPowMod (n + 1) (s₂ + v)).val / M :=
      congrArg Fin.val hq
    have hv_eq : (twoPowMod (n + 1) (s₁ + v)).val = (twoPowMod (n + 1) (s₂ + v)).val := by
      have d1 := Nat.div_add_mod (twoPowMod (n + 1) (s₁ + v)).val M
      have d2 := Nat.div_add_mod (twoPowMod (n + 1) (s₂ + v)).val M
      rw [hmod_eq s₁ hs₁] at d1
      rw [hmod_eq s₂ hs₂] at d2
      rw [hq_val] at d1
      linarith
    have hadd_eq : s₁ + v = s₂ + v := twoPowMod_injective (n + 1) (ZMod.val_injective _ hv_eq)
    exact add_right_cancel hadd_eq
  -- Cannot simultaneously hit both q = 0 and q = 2!
  have hnot_both : ¬ ((0 : Fin 3) ∈ Finset.image qMap F ∧ (2 : Fin 3) ∈ Finset.image qMap F) := by
    rintro ⟨h0, h2⟩
    rcases Finset.mem_image.mp h0 with ⟨s0, hs0, hq0⟩
    rcases Finset.mem_image.mp h2 with ⟨s2, hs2, hq2⟩
    have h0v : (twoPowMod (n + 1) (s0 + v)).val / M = 0 := congrArg Fin.val hq0
    have h2v : (twoPowMod (n + 1) (s2 + v)).val / M = 2 := congrArg Fin.val hq2
    have hv0 : (twoPowMod (n + 1) (s0 + v)).val = y' := by
      have d := Nat.div_add_mod (twoPowMod (n + 1) (s0 + v)).val M
      rw [h0v, hmod_eq s0 hs0] at d; linarith
    have hv2 : (twoPowMod (n + 1) (s2 + v)).val = y' + 2 * M := by
      have d := Nat.div_add_mod (twoPowMod (n + 1) (s2 + v)).val M
      rw [h2v, hmod_eq s2 hs2] at d; linarith
    have hc0 := (Finset.mem_filter.mp hs0).2.2.1
    have hc2 := (Finset.mem_filter.mp hs2).2.2.2
    rw [hv0, h3M] at hc0
    rw [hv2, h3M] at hc2
    omega
  have him_card : (Finset.image qMap F).card = F.card := Finset.card_image_of_injOn hinj
  rw [← him_card]
  by_cases h0 : (0 : Fin 3) ∈ Finset.image qMap F
  · have h2 : (2 : Fin 3) ∉ Finset.image qMap F := fun h => hnot_both ⟨h0, h⟩
    have hsub : Finset.image qMap F ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x
      · simp
      · simp
      · exact absurd hx h2
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : Finset.image qMap F ⊆ ({1, 2} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x
      · exact absurd hx h0
      · simp
      · simp
    exact (Finset.card_le_card hsub).trans (by decide)

/-- **CONSECUTIVE `1/4`-CONE EXCLUSION LAW**:
If BOTH `s ∈ Q_{n+1}` AND `s + 1 ∈ Q_{n+1}`, then `projShell n s ∉ Q_n`! -/
theorem quarterCone_consecutive_implies_proj_not_in (n : ℕ) (s : ZMod (2 * 3 ^ (n + 1)))
    (hs : quarterCone (n + 1) s) (hs1 : quarterCone (n + 1) (s + 1)) :
    ¬ quarterCone n (projShell n s) := fun hp =>
  quarterCone_lift_v1_annihilation n s hp hs hs1

/-- **UNCONDITIONAL ALL-`n`, ALL-`p ∈ (0, 1)` `2`-STEP `1/4`-CONE `L^∞` CONTRACTION THEOREM (`[IU1B]`+)**:
For EVERY `p ∈ (0, 1)`, EVERY `n : ℕ`, EVERY `C ≥ 0`, and EVERY `f : ZMod (2 · 3^n) → ℂ` with
`∀ t, ‖f t‖ ≤ C`:
`‖A_{n+1}^{(p)} Q_{n+1} A_n^{(p)} Q_n f‖_∞ ≤ (max 1 (2 · (1 - p)) / (2 - p)) · C`,
with contraction factor **`max 1 (2 · (1 - p)) / (2 - p) < 1` STRICTLY FOR ALL `p ∈ (0, 1)`**!
At **CRITICAL COLLATZ `p = 1/2`**, this yields an exact unconditional **`≤ 2 / 3 < 1`** `2`-step
`L^∞` contraction for EVERY `n : ℕ`! -/
theorem quarterCone_two_step_linf_contraction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (f : ZMod (2 * 3 ^ n) → ℂ) (hf : ∀ t, ‖f t‖ ≤ C) :
    (∀ y : ZMod (2 * 3 ^ (n + 2)),
      ‖shellOpP p (n + 1) (quarterConeMask (n + 1) (shellOpP p n (quarterConeMask n f))) y‖ ≤
        (max 1 (2 * (1 - p)) / (2 - p)) * C) ∧
    max 1 (2 * (1 - p)) / (2 - p) < 1 := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p_pos : 0 < 2 - p := by linarith
  refine ⟨fun y => ?_, ?_⟩
  · let u : ZMod (2 * 3 ^ (n + 1)) → ℂ := shellOpP p n (quarterConeMask n f)
    let g : ZMod (2 * 3 ^ (n + 1)) → ℂ := quarterConeMask (n + 1) u
    have hmf : ∀ t, ‖quarterConeMask n f t‖ ≤ C := by
      intro t; unfold quarterConeMask; split_ifs
      · exact hf t
      · rw [norm_zero]; exact hC
    have hu_le : ∀ s, ‖u s‖ ≤ C := fun s => shellOpP_norm_le_sup hp0 hp1 n _ hmf s
    have hg_le : ∀ s, ‖g s‖ ≤ C := by
      intro s; dsimp only [g]; unfold quarterConeMask; split_ifs
      · exact hu_le s
      · rw [norm_zero]; exact hC
    -- Key pairwise bound: ∀ s, ‖g (s + 1)‖ + r * ‖g s‖ ≤ max 1 (2 * r) * C!
    have hpair_le : ∀ s : ZMod (2 * 3 ^ (n + 1)),
        ‖g (s + 1)‖ + r * ‖g s‖ ≤ max 1 (2 * r) * C := by
      intro s
      by_cases hs1 : quarterCone (n + 1) (s + 1)
      · by_cases hs : quarterCone (n + 1) s
        · have hnot : ¬ quarterCone n (projShell n s) :=
            quarterCone_consecutive_implies_proj_not_in n s hs hs1
          have hlift0 : shellLift n (quarterConeMask n f) s = 0 := by
            unfold shellLift quarterConeMask; simp [hnot]
          have hrec := shellOpP_recurrence hp0 hp1.le n (quarterConeMask n f) s
          rw [hlift0, mul_zero] at hrec
          have hu_eq : u (s + 1) = (r : ℂ) * u s := by
            dsimp only [u, r]; exact sub_eq_zero.mp hrec
          have hg1 : g (s + 1) = u (s + 1) := by dsimp only [g]; unfold quarterConeMask; simp [hs1]
          have hg0 : g s = u s := by dsimp only [g]; unfold quarterConeMask; simp [hs]
          have hnorm1 : ‖g (s + 1)‖ = r * ‖g s‖ := by
            rw [hg1, hu_eq, hg0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
          rw [hnorm1]
          have h2r_le : 2 * r ≤ max 1 (2 * r) := le_max_right 1 (2 * r)
          have hgs := hg_le s
          calc r * ‖g s‖ + r * ‖g s‖ = (2 * r) * ‖g s‖ := by ring
            _ ≤ (2 * r) * C := mul_le_mul_of_nonneg_left hgs (by linarith)
            _ ≤ max 1 (2 * r) * C := mul_le_mul_of_nonneg_right h2r_le hC
        · have hg0 : g s = 0 := by dsimp only [g]; unfold quarterConeMask; simp [hs]
          rw [hg0, norm_zero, mul_zero, add_zero]
          calc ‖g (s + 1)‖ ≤ 1 * C := by rw [one_mul]; exact hg_le (s + 1)
            _ ≤ max 1 (2 * r) * C := mul_le_mul_of_nonneg_right (le_max_left 1 (2 * r)) hC
      · have hg1 : g (s + 1) = 0 := by dsimp only [g]; unfold quarterConeMask; simp [hs1]
        rw [hg1, norm_zero, zero_add]
        have hr_le : r ≤ max 1 (2 * r) := le_trans hr1.le (le_max_left 1 (2 * r))
        calc r * ‖g s‖ ≤ r * C := mul_le_mul_of_nonneg_left (hg_le s) hr0.le
          _ ≤ max 1 (2 * r) * C := mul_le_mul_of_nonneg_right hr_le hC
    -- Apply shellOpP_eq_conv at level n + 1 and pair consecutive terms (2k, 2k + 1)!
    let H := 3 ^ (n + 2)
    let L := 2 * H
    have hden_pos : 0 < 1 - r ^ L := by
      have hlt : r ^ L < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      linarith
    change ‖shellOpP p (n + 1) g y‖ ≤ _
    rw [shellOpP_eq_conv hp0 hp1 (n + 1) g y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hp0 hden_pos)]
    have hsum_even_odd : ∀ N : ℕ, ∀ φ : ℕ → ℝ,
        ∑ j ∈ Finset.range (2 * N), φ j = ∑ k ∈ Finset.range N, (φ (2 * k) + φ (2 * k + 1)) := by
      intro N φ
      induction N with
      | zero => simp
      | succ N ih =>
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
    have hsum_le :
        ‖∑ j ∈ Finset.range L, ((r ^ j : ℝ) : ℂ) *
            shellLift (n + 1) g (y - ((j + 1 : ℕ) : ZMod L))‖ ≤
          ∑ k ∈ Finset.range H, r ^ (2 * k) * (max 1 (2 * r) * C) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_norm : ∀ j : ℕ,
          ‖((r ^ j : ℝ) : ℂ) * shellLift (n + 1) g (y - ((j + 1 : ℕ) : ZMod L))‖ =
            r ^ j * ‖g (projShell (n + 1) (y - ((j + 1 : ℕ) : ZMod L)))‖ := by
        intro j
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 j)]
        unfold shellLift
        rw [norm_mul, e3_norm, one_mul]
      simp_rw [hterm_norm]
      dsimp only [L]
      rw [hsum_even_odd H]
      refine Finset.sum_le_sum fun k _ => ?_
      let s := projShell (n + 1) (y - ((2 * k + 2 : ℕ) : ZMod (2 * H)))
      have hs_succ : projShell (n + 1) (y - ((2 * k + 1 : ℕ) : ZMod (2 * H))) = s + 1 := by
        dsimp only [s]
        have heq : y - ((2 * k + 1 : ℕ) : ZMod (2 * H)) = (y - ((2 * k + 2 : ℕ) : ZMod (2 * H))) + 1 := by
          push_cast; ring
        rw [heq, map_add, map_one]
      rw [hs_succ, pow_succ r (2 * k)]
      have hlhs : r ^ (2 * k) * ‖g (s + 1)‖ + r ^ (2 * k) * r * ‖g s‖ =
          r ^ (2 * k) * (‖g (s + 1)‖ + r * ‖g s‖) := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left (hpair_le s) (pow_nonneg hr0.le (2 * k))
    have hgeom2 : ∑ k ∈ Finset.range H, r ^ (2 * k) = (1 - r ^ L) / (p * (2 - p)) := by
      have hr2_ne : r ^ 2 ≠ 1 := by
        have : r ^ 2 < 1 := by nlinarith
        linarith
      have hrew : ∑ k ∈ Finset.range H, r ^ (2 * k) = ∑ k ∈ Finset.range H, (r ^ 2) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [pow_mul]
      rw [hrew, geom_sum_eq hr2_ne, ← pow_mul]
      have h1mr2 : r ^ 2 - 1 = -(p * (2 - p)) := by dsimp only [r]; ring
      have hne1 : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
      have hne2 : p * (2 - p) ≠ 0 := mul_ne_zero hp0.ne' h2p_pos.ne'
      dsimp only [L]
      field_simp [hne1, hne2]
      linarith [h1mr2]
    calc (p / (1 - r ^ L)) *
            ‖∑ j ∈ Finset.range L, ((r ^ j : ℝ) : ℂ) *
              shellLift (n + 1) g (y - ((j + 1 : ℕ) : ZMod L))‖
        ≤ (p / (1 - r ^ L)) * ∑ k ∈ Finset.range H, r ^ (2 * k) * (max 1 (2 * r) * C) :=
            mul_le_mul_of_nonneg_left hsum_le (div_pos hp0 hden_pos).le
      _ = (p / (1 - r ^ L)) * (((1 - r ^ L) / (p * (2 - p))) * (max 1 (2 * r) * C)) := by
            rw [← Finset.sum_mul, hgeom2]
      _ = (max 1 (2 * r) / (2 - p)) * C := by
            field_simp [hp0.ne', hden_pos.ne', h2p_pos.ne']
  · rw [div_lt_one h2p_pos]
    exact max_lt (by linarith) (by linarith)

/-- **CRITICAL COLLATZ `p = 1/2` EXACT `2/3` CONTRACTION & EXPONENTIAL `L^∞` DECAY ON THE `1/4`-CONE (`[IU1B]`+)**:
For EVERY `n : ℕ`, EVERY `C ≥ 0`, and EVERY `f : ZMod (2 · 3^n) → ℂ` with `∀ t, ‖f t‖ ≤ C`:
1. Exact `2`-step `L^∞` contraction **`≤ (2 / 3) · C`** at CRITICAL `p = 1 / 2`,
2. Iterated `2k`-step exponential decay **`‖quarterConeIter (1/2) n (2 * k) (quarterConeMask n f) y‖ ≤ (2 / 3)^k · C`**,
3. Uniform convergence **`(2 / 3)^k · C → 0`** as `k → ∞`! -/
theorem quarterCone_critical_half_two_thirds_and_exponential_decay (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (f : ZMod (2 * 3 ^ n) → ℂ) (hf : ∀ t, ‖f t‖ ≤ C) :
    (∀ y : ZMod (2 * 3 ^ (n + 2)),
      ‖shellOpP (1 / 2) (n + 1) (quarterConeMask (n + 1) (shellOpP (1 / 2) n (quarterConeMask n f))) y‖ ≤
        (2 / 3 : ℝ) * C) ∧
    (∀ (k : ℕ) (y : ZMod (2 * 3 ^ (n + 2 * k))),
      ‖quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f) y‖ ≤ (2 / 3 : ℝ) ^ k * C) ∧
    Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k * C) atTop (nhds 0) := by
  have hfactor : max (1 : ℝ) (2 * (1 - 1 / 2)) / (2 - 1 / 2) = 2 / 3 := by norm_num
  have h2step : ∀ (m : ℕ) {B : ℝ}, 0 ≤ B → ∀ (g : ZMod (2 * 3 ^ m) → ℂ),
      (∀ t, ‖g t‖ ≤ B) → ∀ y : ZMod (2 * 3 ^ (m + 2)),
        ‖shellOpP (1 / 2) (m + 1) (quarterConeMask (m + 1) (shellOpP (1 / 2) m (quarterConeMask m g))) y‖ ≤
          (2 / 3 : ℝ) * B := by
    intro m B hB g hg y
    have h := (quarterCone_two_step_linf_contraction (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) m hB g hg).1 y
    rwa [hfactor] at h
  have hmask_idem : ∀ (m : ℕ) (g : ZMod (2 * 3 ^ m) → ℂ),
      quarterConeMask m (quarterConeMask m g) = quarterConeMask m g := by
    intro m g; funext t; unfold quarterConeMask; split_ifs <;> rfl
  have hmask_le : ∀ (m : ℕ) {B : ℝ}, 0 ≤ B → ∀ (g : ZMod (2 * 3 ^ m) → ℂ),
      (∀ t, ‖g t‖ ≤ B) → ∀ t, ‖quarterConeMask m g t‖ ≤ B := by
    intro m B hB g hg t; unfold quarterConeMask; split_ifs
    · exact hg t
    · rw [norm_zero]; exact hB
  have hiter : ∀ (k : ℕ),
      (∀ y : ZMod (2 * 3 ^ (n + 2 * k)),
        ‖quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f) y‖ ≤ (2 / 3 : ℝ) ^ k * C) ∧
      quarterConeMask (n + 2 * k) (quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f)) =
        quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun y => ?_, ?_⟩
        · simp only [pow_zero, one_mul, quarterConeIter]
          exact hmask_le n hC f hf y
        · simp only [quarterConeIter]
          exact hmask_idem n f
    | succ k ih =>
        have hstep_eq :
            quarterConeIter (1 / 2) n (2 * (k + 1)) (quarterConeMask n f) =
              quarterConeMask (n + 2 * k + 1 + 1)
                (shellOpP (1 / 2) (n + 2 * k + 1)
                  (quarterConeMask (n + 2 * k + 1)
                    (shellOpP (1 / 2) (n + 2 * k)
                      (quarterConeMask (n + 2 * k) (quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f)))))) := by
          rw [ih.2]
          rfl
        refine ⟨fun y => ?_, ?_⟩
        · have hB_nn : 0 ≤ (2 / 3 : ℝ) ^ k * C := by positivity
          have hsub := h2step (n + 2 * k) hB_nn _ ih.1 y
          have hmask := hmask_le (n + 2 * k + 2) (by positivity) _ (h2step (n + 2 * k) hB_nn _ ih.1) y
          have hexp : (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * C) = (2 / 3 : ℝ) ^ (k + 1) * C := by
            rw [pow_succ' (2 / 3 : ℝ) k]; ring
          rw [hexp] at hmask
          simpa only [hstep_eq] using hmask
        · rw [hstep_eq]
          exact hmask_idem (n + 2 * k + 2) _
  refine ⟨h2step n hC f hf, fun k y => (hiter k).1 y, ?_⟩
  have hpow0 : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow0.mul_const C

-- ============================================================================
-- §5. MASTER CAPSTONE — PHASE 25 PILLAR 1 WAVE 3
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 3 MASTER CAPSTONE**:
Unifies unconditionally across ALL `p ∈ (0, 1)`, ALL `m, n : ℕ`, ALL `r ≥ 2`, and ALL `q ∈ (1, ∞]`:
1. **`[IS1A]` Exact Telescoping Multiplicative-Fourier Kernel & Wall-1 Cone-Excess Equivalence**
   (for BOTH `V ≥ 1` & `V ≥ 0` + exact discrete negative mean `∑_{3 ∤ η} K_{1/2}(2π η / 3^(m+1)) < 0`!),
2. **`[IT1A]` Finite-Level `L^q` Minkowski & `L^∞` Max-Perron Barrier** (`∀ r ≥ 2, p ∈ (0, 1), q ∈ (1, ∞]`),
3. **`[IU1A]` Infinite Mersenne Resonance Tower** (`1 - 4π / k ≤ ‖μ(2^k - 1)‖^2 ≤ 1` & `→ 1`),
4. **`[IU1B]` Exact `1/4`-Cone Lift-Annihilation & Unconditional `2`-Step `L^∞` Contraction**
   (`≤ 2/3 < 1` at CRITICAL `p = 1/2`, exponential `2k`-step decay `(2/3)^k · C → 0`)! -/
theorem wall_one_telescoping_kernel_minkowski_barrier_and_quarter_cone_contraction_master :
    -- (1) Exact Collatz p = 1/2 telescoping kernel & Wall-1 equivalence + strict negative primitive mean
    ((∀ n : ℕ,
        shellL2 (n + 1) - shellL2 n =
          ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun η => η.val % 3 ≠ 0),
            ‖dft3 (n + 2) (fun a => (multLogVec (n + 2) (syrMeasure (n + 2)) a : ℂ)) η‖ ^ 2 *
              (2 * (4 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ)) - 1) /
                (17 - 8 * Real.cos (2 * Real.pi * (η.val : ℝ) / ((3 ^ (n + 2) : ℕ) : ℝ))))) ∧
      (∀ m : ℕ,
        ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun η => η.val % 3 ≠ 0),
          multLogKernel (1 / 2) (2 * Real.pi * (η.val : ℝ) / ((3 ^ (m + 1) : ℕ) : ℝ)) < 0)) ∧
    -- (2) Finite-level L^q Minkowski & L^∞ Max-Perron Barrier (∀ r ≥ 2, p ∈ (0,1), q ∈ (1,∞])
    ((∀ {p q : ℝ}, 0 < p → p < 1 → 1 < q → ∀ {r : ℕ}, 2 ≤ r → ∀ (w : ZMod (3 ^ r) → ℝ),
        (∀ u, u.val % 3 ≠ 0 → 0 < w u) →
        ¬ (∀ u, u.val % 3 ≠ 0 → minkowskiCosetOp p r q w u ≤ w u)) ∧
      (∀ {p : ℝ}, 0 < p → p < 1 → ∀ {r : ℕ}, 2 ≤ r → ∀ (w : ZMod (3 ^ r) → ℝ),
        (∀ u, u.val % 3 ≠ 0 → 0 < w u) →
        ¬ (∀ u, u.val % 3 ≠ 0 → maxCosetOp p r w u ≤ w u))) ∧
    -- (3) Infinite Mersenne Resonance Tower (|μ(2^k - 1)|^2 → 1)
    Tendsto (fun k : ℕ => ‖mersenneResAvg k‖ ^ 2) atTop (nhds 1) ∧
    -- (4) Exact 1/4-cone v=1 annihilation & critical p = 1/2 unconditional 2/3 L^∞ contraction
    ((∀ n s, quarterCone n (projShell n s) → quarterCone (n + 1) s → ¬ quarterCone (n + 1) (s + 1)) ∧
      (∀ (n : ℕ) {C : ℝ}, 0 ≤ C → ∀ (f : ZMod (2 * 3 ^ n) → ℂ), (∀ t, ‖f t‖ ≤ C) →
        ∀ (k : ℕ) (y : ZMod (2 * 3 ^ (n + 2 * k))),
          ‖quarterConeIter (1 / 2) n (2 * k) (quarterConeMask n f) y‖ ≤ (2 / 3 : ℝ) ^ k * C)) :=
  ⟨⟨shellL2_telescoping_exact_and_wall_one_iff.1,
      fun m => (sum_multLogKernel_half_exact_and_prim_neg.2 m).2⟩,
   ⟨fun {_ _} hp0 hp1 hq {_} hr w hw => finite_level_minkowski_perron_barrier hp0 hp1 hq hr w hw,
    fun {_} hp0 hp1 {_} hr w hw => finite_level_max_perron_barrier hp0 hp1 hr w hw⟩,
   mersenne_resonance_tower_tendsto_one.2,
   ⟨quarterCone_lift_v1_annihilation,
    fun n _ hC f hf k y => (quarterCone_critical_half_two_thirds_and_exponential_decay n hC f hf).2.1 k y⟩⟩

end WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction
end
