module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Collatz.WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder

@[expose] public section

/-!
# Phase 25 Pillar 1 — Complete `2`-Adic `L ≤ 4` Collision Classification, Universal `d = 2` Trace Factorization Barrier, & `p`-Parametric Subcritical/Supercritical Wall-1 Phase Transition

Pure deep Wall-1 theory (ZERO prime tables, ZERO witness ladders) advancing Tao's Wall 1
(`shellL2 n ≤ C`) directly past the 1-step unitary-shift Gram barrier (`Stage 448`):

1. **§1 Complete Unconditional `2`-Adic Classification of ALL `L ≤ 4` Affine-Map Collisions in `V ≥ 0`
   (`∀ u, v : List ℕ`, infinitely many words, not merely a finite box)**:
   - `affineCompose_eq_iff_sum_and_num`: `(∀ x : ℚ, affineCompose u x = affineCompose v x) ↔ u.sum = v.sum ∧ syrWordNum u = syrWordNum v`.
   - `shifted_v_ge_zero_len_one_injective`, `shifted_v_ge_zero_len_two_injective`,
     **`shifted_v_ge_zero_len_three_injective`**: ZERO `L ≤ 3` affine collisions in ALL of `ℕ^L`!
   - **`shifted_v_ge_zero_len_four_classification`**: For ALL `u, v : List ℕ` of length `4`,
     `affineCompose u = affineCompose v` holds **IF AND ONLY IF** `u = v`, OR `{u, v}` belongs to
     **Family 1** `{[a, 0, 4, b], [a + 1, 0, 1, b + 2]}`, OR **Family 2** `{[a, 0, 6, b], [a + 2, 1, 1, b + 2]}`!

2. **§2 Exact Closed-Form `32,921 / 32,768` `L = 4` Collision Law & `1.89×` Sharpened Exponential Blowup (`[IQ1]`)**:
   - `shifted_v_ge_zero_rational_collision_le_three_eq`: Exact `(1 - 4^{-B})^L → 1` for `L ∈ {1, 2, 3}`.
   - **`shifted_v_ge_zero_rational_collision_four_exact`** & **`shifted_v_ge_zero_rational_collision_four_tendsto`**:
     Exact closed-form finite-`B` (`B ≥ 7`) sum over diagonal + Family 1 + Family 2 converging to
     `1 + 9 / 2048 + 9 / 32768 = 32,921 / 32,768`!
   - **`shiftedSyrMeasure_l2_and_fourier_sharp_32921_blowup`**: Unconditional `1.89×` sharpened
     exponential `L^2` & Plancherel-Fourier blowup `≥ (32,921 / 32,768)^q → +∞` for `shiftedSyrMeasure (4 * q)`!

3. **§3 Universal Exact `d = 2` Trace Factorization & `2`-Step Gram-Trace Wall-1 Barrier (`∀ n, ∀ p ∈ (0, 1), ∀ shift k`)**:
   - Proves in the `dftL` basis:
     * `shellOpP_fourier_char_l2_const`: `‖A_{n+1}^{(p)} χ_j‖_2^2 = shellOpPGramTrace p (n + 1)` (constant diagonal of `\widehat{H}_{n+1}`),
     * `shellOpP_fourier_char_half_shift_orth`: `⟨A_{n+1}^{(p)} χ_j, A_{n+1}^{(p)} χ_{j + L₁/2}⟩ = 0` (exact vanishing of half-shift diagonal),
     * `shellOpP_cogram_dft_two_diagonal`: `\widehat{K}_n = \widehat{A_n^{(p)} A_n^{(p)*}}` is strictly supported on `{j₂ = j₁, j₂ = j₁ + L₁/2}` (from `4 ≡ 1 (mod 3)`!).
   - **`twoStepGramTraceP_exact_factorization`**:
     `twoStepGramTraceP p n k = shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) / (2 * 3^(n + 1))`
     **IDENTICALLY FOR EVERY `p ∈ (0, 1)`, EVERY `n : ℕ`, AND EVERY SHIFT `k : ZMod (2 * 3^(n + 1))`!**
   - **`twoStepGramTrace_true_eq_shifted`**: At `p = 1/2`, the `2`-step Frobenius norm / Gram trace
     of true Collatz `A_{n+1} A_n` equals that of the exponentially blowing-up `Ã_{n+1} Ã_n` to the
     last bit for EVERY `n : ℕ`, and is strictly `< 2 * 3^n`!
   - **`twoStepGramTraceP_subcritical_contraction`**: For EVERY subcritical `p ∈ (0, 1/2)`,
     `twoStepGramTraceP p n k / (2 * 3^n) < Λ(3, p)^2 = (3p/(2-p))^2 < 1` and converges to `Λ(3, p)^2`!

4. **§4 `p`-Parametric True `V ≥ 1` Syracuse Measure, Supercritical `L^2` Blowup, & `3`-Adic Wrap-Around Decomposition**:
   - Constructive finite-sum `syrMeasureP p m` (`p ∈ (0, 1)`) with `syrMeasureP_step_eq`,
     `syrMeasureP_sum_eq_one`, `syrMeasureP_ge_wordProbP_sum`.
   - **`syrMeasureP_l2_ge_diagonal_plus_wraparound`**: Exact separation of `3^m ∑_z (μ_m^{(p)}(z))^2`
     into the rational diagonal `(3p(1 - (1-p)^{2B})/(2-p))^m` PLUS the pure `3`-adic wrap-around
     collision sum `3^m ∑_{w₁ ≠ w₂, syrWordZMod m (w₁⁺) = syrWordZMod m (w₂⁺)} P_p(w₁) P_p(w₂)`!
   - **`syrMeasureP_supercritical_l2_and_fourier_blowup`**: For EVERY `p ∈ (0, 1)` and `m : ℕ`,
     `3^m ∑_z (syrMeasureP p m z)^2 = ∑_ξ ‖dft3 m (syrMeasureP p m) ξ‖^2 ≥ Λ(3, p)^m`, hence
     unconditional exponential blowup for EVERY supercritical `p ∈ (1/2, 1)`!
   - **`syrWordZMod_parity_lock_of_collision`**: Exact `2`-adic parity lock (`v₁ % 2 = v₂ % 2`)
     and recursive collision descent (`v₁ = v₂ → syrWordZMod m l₁ = syrWordZMod m l₂`) on EVERY
     `3`-adic wrap-around collision!
-/

namespace WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase

open scoped BigOperators Classical
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder

/-! ### §1. Complete Unconditional `2`-Adic Classification of ALL `L ≤ 4` Affine Collisions (`V ≥ 0`) -/

/-- Two equal-length words `u, v : List ℕ` define the identical affine map `ℚ → ℚ`
if and only if they have the same total exponent sum `u.sum = v.sum` and numerator `syrWordNum u = syrWordNum v`. -/
theorem affineCompose_eq_iff_sum_and_num {u v : List ℕ} (hlen : u.length = v.length) :
    (∀ x : ℚ, affineCompose u x = affineCompose v x) ↔
      u.sum = v.sum ∧ syrWordNum u = syrWordNum v := by
  constructor
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    rw [affineCompose_eq, affineCompose_eq] at h0 h1
    simp only [mul_zero, zero_div, zero_add, mul_one] at h0 h1
    rw [h0, hlen] at h1
    have hslope : (3 : ℚ) ^ v.length / (2 : ℚ) ^ u.sum = (3 : ℚ) ^ v.length / (2 : ℚ) ^ v.sum := by
      linarith
    have h3ne : (3 : ℚ) ^ v.length ≠ 0 := by positivity
    have h2u : (2 : ℚ) ^ u.sum ≠ 0 := by positivity
    have h2v : (2 : ℚ) ^ v.sum ≠ 0 := by positivity
    have hpowQ : (2 : ℚ) ^ u.sum = (2 : ℚ) ^ v.sum := by
      have hc := (div_eq_div_iff h2u h2v).mp hslope
      have hc' : (3 : ℚ) ^ v.length * (2 : ℚ) ^ v.sum = (3 : ℚ) ^ v.length * (2 : ℚ) ^ u.sum := by
        linarith
      exact (mul_left_cancel₀ h3ne hc').symm
    have hpowN : 2 ^ u.sum = 2 ^ v.sum := by exact_mod_cast hpowQ
    have hsum : u.sum = v.sum := Nat.pow_right_injective (by decide : 1 < 2) hpowN
    rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow, hsum] at h0
    have hnumQ : (syrWordNum u : ℚ) = (syrWordNum v : ℚ) := (div_left_inj₀ h2v).mp h0
    have hnumN : syrWordNum u = syrWordNum v := by exact_mod_cast hnumQ
    exact ⟨hsum, hnumN⟩
  · rintro ⟨hsum, hnum⟩ x
    rw [affineCompose_eq, affineCompose_eq, syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow,
      hlen, hsum, hnum]

private theorem two_pow_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective (by decide : 1 < 2) h

private theorem two_pow_mod_two {n : ℕ} (hn : 1 ≤ n) : 2 ^ n % 2 = 0 := by
  have h : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

private theorem two_pow_mod_four {n : ℕ} (hn : 2 ≤ n) : 2 ^ n % 4 = 0 := by
  have h : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ (2 + (n - 2)) := by rw [Nat.add_sub_cancel' hn]
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; norm_num
  omega

private theorem two_pow_mod_eight {n : ℕ} (hn : 3 ≤ n) : 2 ^ n % 8 = 0 := by
  have h : 2 ^ n = 8 * 2 ^ (n - 3) := by
    calc 2 ^ n = 2 ^ (3 + (n - 3)) := by rw [Nat.add_sub_cancel' hn]
      _ = 8 * 2 ^ (n - 3) := by rw [pow_add]; norm_num
  omega

private theorem eq_three_add_two_pow_iff {p q : ℕ} (h : 2 ^ p = 3 + 2 ^ q) :
    p = 2 ∧ q = 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    subst this; rw [pow_zero] at h; have := Nat.zero_le (2 ^ q); linarith
  have hp2 : 2 ≤ p := by
    by_contra h1
    have : p = 1 := by omega
    subst this; rw [pow_one] at h; have := Nat.zero_le (2 ^ q); linarith
  have hpeven : 2 ^ p % 2 = 0 := two_pow_mod_two hp1
  have hq0 : q = 0 := by
    by_contra hqne
    have hqeven : 2 ^ q % 2 = 0 := two_pow_mod_two (by omega)
    omega
  subst hq0
  have hp_eq : 2 ^ p = 2 ^ 2 := by simpa using h
  exact ⟨two_pow_inj hp_eq, rfl⟩

/-- Core `L = 3` `2`-adic equation: `3 · 2^{X₁} + 2^{Y₁} = 3 · 2^{X₂} + 2^{Y₂}` with `X₁ ≤ Y₁` and `X₂ ≤ Y₂`
has ZERO nontrivial solutions in `ℕ`! -/
private theorem three_mul_pow2_add_pow2_inj {X₁ Y₁ X₂ Y₂ : ℕ}
    (h1 : X₁ ≤ Y₁) (h2 : X₂ ≤ Y₂)
    (heq : 3 * 2 ^ X₁ + 2 ^ Y₁ = 3 * 2 ^ X₂ + 2 ^ Y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  have haux : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₁ ≤ y₁ → x₂ ≤ y₂ → x₁ ≤ x₂ →
      3 * 2 ^ x₁ + 2 ^ y₁ = 3 * 2 ^ x₂ + 2 ^ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hle1 hle2 hxx he
    have hfac : 2 ^ x₁ * (3 + 2 ^ (y₁ - x₁)) = 2 ^ x₁ * (3 * 2 ^ (x₂ - x₁) + 2 ^ (y₂ - x₁)) := by
      have hy1 : 2 ^ x₁ * 2 ^ (y₁ - x₁) = 2 ^ y₁ := by rw [← pow_add, Nat.add_sub_cancel' hle1]
      have hx2 : 2 ^ x₁ * 2 ^ (x₂ - x₁) = 2 ^ x₂ := by rw [← pow_add, Nat.add_sub_cancel' hxx]
      have hy2 : 2 ^ x₁ * 2 ^ (y₂ - x₁) = 2 ^ y₂ := by
        rw [← pow_add, Nat.add_sub_cancel' (le_trans hxx hle2)]
      calc 2 ^ x₁ * (3 + 2 ^ (y₁ - x₁)) = 3 * 2 ^ x₁ + 2 ^ x₁ * 2 ^ (y₁ - x₁) := by ring
        _ = 3 * 2 ^ x₁ + 2 ^ y₁ := by rw [hy1]
        _ = 3 * 2 ^ x₂ + 2 ^ y₂ := he
        _ = 3 * (2 ^ x₁ * 2 ^ (x₂ - x₁)) + 2 ^ x₁ * 2 ^ (y₂ - x₁) := by rw [hx2, hy2]
        _ = 2 ^ x₁ * (3 * 2 ^ (x₂ - x₁) + 2 ^ (y₂ - x₁)) := by ring
    have hred : 3 + 2 ^ (y₁ - x₁) = 3 * 2 ^ (x₂ - x₁) + 2 ^ (y₂ - x₁) :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hfac
    by_cases hd : x₂ - x₁ = 0
    · have hx : x₁ = x₂ := by omega
      subst hx
      simp only [Nat.sub_self, pow_zero, mul_one] at hred
      have hy : y₁ - x₁ = y₂ - x₁ := two_pow_inj (by omega)
      exact ⟨rfl, by omega⟩
    · have hd1 : 1 ≤ x₂ - x₁ := by omega
      have hq1 : 1 ≤ y₂ - x₁ := by omega
      have hr1 : 2 ^ (x₂ - x₁) % 2 = 0 := two_pow_mod_two hd1
      have hr2 : 2 ^ (y₂ - x₁) % 2 = 0 := two_pow_mod_two hq1
      have hp0 : y₁ - x₁ = 0 := by
        by_contra hpne
        have hp2 : 2 ^ (y₁ - x₁) % 2 = 0 := two_pow_mod_two (by omega)
        omega
      rw [hp0, pow_zero] at hred
      have hge : 2 ^ (x₂ - x₁) ≥ 2 := by
        calc 2 ^ (x₂ - x₁) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hd1
          _ = 2 := by norm_num
      have hnn : 0 ≤ 2 ^ (y₂ - x₁) := Nat.zero_le _
      linarith
  rcases le_total X₁ X₂ with hle | hle
  · exact haux h1 h2 hle heq
  · obtain ⟨hx, hy⟩ := haux h2 h1 hle heq.symm
    exact ⟨hx.symm, hy.symm⟩

/-- **ZERO `L = 1` AFFINE COLLISIONS IN `V ≥ 0` (`∀ u, v : List ℕ`)**. -/
theorem shifted_v_ge_zero_len_one_injective {u v : List ℕ}
    (hu : u.length = 1) (hv : v.length = 1)
    (heq : ∀ x : ℚ, affineCompose u x = affineCompose v x) : u = v := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv
  obtain ⟨hsum, _⟩ := (affineCompose_eq_iff_sum_and_num (u := [a]) (v := [b]) rfl).mp heq
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [hsum]

/-- **ZERO `L = 2` AFFINE COLLISIONS IN `V ≥ 0` (`∀ u, v : List ℕ`)**. -/
theorem shifted_v_ge_zero_len_two_injective {u v : List ℕ}
    (hu : u.length = 2) (hv : v.length = 2)
    (heq : ∀ x : ℚ, affineCompose u x = affineCompose v x) : u = v := by
  rcases u with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> simp at hu
  rcases v with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> simp at hv
  obtain ⟨hsum, hnum⟩ := (affineCompose_eq_iff_sum_and_num (u := [a₁, b₁]) (v := [a₂, b₂]) rfl).mp heq
  simp only [syrWordNum, List.length_cons, List.length_nil, pow_zero, mul_zero,
    add_zero, mul_one] at hnum
  have ha : a₁ = a₂ := two_pow_inj (by omega)
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  have hb : b₁ = b₂ := by omega
  rw [ha, hb]

/-- **ZERO `L = 3` AFFINE COLLISIONS IN `V ≥ 0` (`∀ u, v : List ℕ`)**:
complete unconditional `2`-adic proof across ALL of `ℕ^3`! -/
theorem shifted_v_ge_zero_len_three_injective {u v : List ℕ}
    (hu : u.length = 3) (hv : v.length = 3)
    (heq : ∀ x : ℚ, affineCompose u x = affineCompose v x) : u = v := by
  rcases u with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩ <;> simp at hu
  rcases v with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩ <;> simp at hv
  obtain ⟨hsum, hnum⟩ := (affineCompose_eq_iff_sum_and_num (u := [a₁, b₁, c₁]) (v := [a₂, b₂, c₂]) rfl).mp heq
  have hn1 : syrWordNum [a₁, b₁, c₁] = 9 + (3 * 2 ^ a₁ + 2 ^ (a₁ + b₁)) := by
    simp only [syrWordNum, List.length_cons, List.length_nil, pow_zero, pow_one, mul_zero,
      add_zero, mul_one, pow_add]
    ring
  have hn2 : syrWordNum [a₂, b₂, c₂] = 9 + (3 * 2 ^ a₂ + 2 ^ (a₂ + b₂)) := by
    simp only [syrWordNum, List.length_cons, List.length_nil, pow_zero, pow_one, mul_zero,
      add_zero, mul_one, pow_add]
    ring
  rw [hn1, hn2] at hnum
  obtain ⟨ha, hab⟩ := three_mul_pow2_add_pow2_inj (Nat.le_add_right a₁ b₁) (Nat.le_add_right a₂ b₂)
    (by omega)
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  have hb : b₁ = b₂ := by omega
  have hc : c₁ = c₂ := by omega
  rw [ha, hb, hc]

/-- Core `L = 4` `2`-adic Diophantine classification with `x₁ < x₂`:
`9 + 3 · 2^{y₁} + 2^{z₁} = 9 · 2^δ + 3 · 2^{y₂} + 2^{z₂}` (`y₁ ≤ z₁`, `1 ≤ δ ≤ y₂ ≤ z₂`)
has EXACTLY TWO solutions: `(δ, y₁, z₁, y₂, z₂) = (1, 0, 4, 1, 2)` and `(2, 0, 6, 3, 4)`! -/
private theorem len_four_reduced_classification {δ y₁ z₁ y₂ z₂ : ℕ}
    (hyz1 : y₁ ≤ z₁) (hδ1 : 1 ≤ δ) (hδy : δ ≤ y₂) (hyz2 : y₂ ≤ z₂)
    (heq : 9 + 3 * 2 ^ y₁ + 2 ^ z₁ = 9 * 2 ^ δ + 3 * 2 ^ y₂ + 2 ^ z₂) :
    (δ = 1 ∧ y₁ = 0 ∧ z₁ = 4 ∧ y₂ = 1 ∧ z₂ = 2) ∨
    (δ = 2 ∧ y₁ = 0 ∧ z₁ = 6 ∧ y₂ = 3 ∧ z₂ = 4) := by
  -- Step 1: Mod 2 forces `y₁ = 0` and `z₁ ≥ 1`!
  have hr_even : (9 * 2 ^ δ + 3 * 2 ^ y₂ + 2 ^ z₂) % 2 = 0 := by
    have h1 := two_pow_mod_two hδ1
    have h2 := two_pow_mod_two (le_trans hδ1 hδy)
    have h3 := two_pow_mod_two (le_trans (le_trans hδ1 hδy) hyz2)
    omega
  have hy1_zero : y₁ = 0 := by
    by_contra hne
    have h1 := two_pow_mod_two (by omega : 1 ≤ y₁)
    have h2 := two_pow_mod_two (by omega : 1 ≤ z₁)
    omega
  subst hy1_zero
  have hz1_pos : 1 ≤ z₁ := by
    by_contra h0
    have : z₁ = 0 := by omega
    subst this; norm_num at heq; omega
  simp only [pow_zero, mul_one] at heq
  -- Now `12 + 2 ^ z₁ = 9 * 2 ^ δ + 3 * 2 ^ y₂ + 2 ^ z₂`!
  by_cases hδ_eq1 : δ = 1
  · -- Subcase δ = 1: `2 ^ z₁ = 6 + 3 * 2 ^ y₂ + 2 ^ z₂` with `1 ≤ y₂ ≤ z₂`!
    subst hδ_eq1
    by_cases hy2_eq1 : y₂ = 1
    · subst hy2_eq1
      have h12 : 2 ^ z₁ = 12 + 2 ^ z₂ := by norm_num at heq; omega
      have hz1_ge4 : 4 ≤ z₁ := by
        by_contra hlt
        have hle3 : z₁ ≤ 3 := by omega
        have hle8 : 2 ^ z₁ ≤ 8 := by
          calc 2 ^ z₁ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle3
            _ = 8 := by norm_num
        have h0 : 0 ≤ 2 ^ z₂ := Nat.zero_le _
        linarith
      have hz2_ge2 : 2 ≤ z₂ := by
        by_contra hlt
        have : z₂ = 1 := by omega
        subst this
        have h4 := two_pow_mod_four (by omega : 2 ≤ z₁)
        norm_num at h12; omega
      have hdiv4 : 4 * 2 ^ (z₁ - 2) = 4 * (3 + 2 ^ (z₂ - 2)) := by
        have ha : 4 * 2 ^ (z₁ - 2) = 2 ^ z₁ := by
          calc 4 * 2 ^ (z₁ - 2) = 2 ^ 2 * 2 ^ (z₁ - 2) := by norm_num
            _ = 2 ^ (2 + (z₁ - 2)) := (pow_add 2 2 (z₁ - 2)).symm
            _ = 2 ^ z₁ := by rw [Nat.add_sub_cancel' (by omega : 2 ≤ z₁)]
        have hb : 4 * 2 ^ (z₂ - 2) = 2 ^ z₂ := by
          calc 4 * 2 ^ (z₂ - 2) = 2 ^ 2 * 2 ^ (z₂ - 2) := by norm_num
            _ = 2 ^ (2 + (z₂ - 2)) := (pow_add 2 2 (z₂ - 2)).symm
            _ = 2 ^ z₂ := by rw [Nat.add_sub_cancel' hz2_ge2]
        omega
      have hred : 2 ^ (z₁ - 2) = 3 + 2 ^ (z₂ - 2) := by omega
      obtain ⟨hz1', hz2'⟩ := eq_three_add_two_pow_iff hred
      exact Or.inl ⟨rfl, rfl, by omega, rfl, by omega⟩
    · -- y₂ ≥ 2 => RHS ≡ 6 ≡ 2 (mod 4), impossible since 2^z₁ > 6!
      have hy2_ge2 : 2 ≤ y₂ := by omega
      have hz2_ge2 : 2 ≤ z₂ := by omega
      have hmy := two_pow_mod_four hy2_ge2
      have hmz := two_pow_mod_four hz2_ge2
      have hz1_ge2 : 2 ≤ z₁ := by
        by_contra hlt
        have : z₁ = 1 := by omega
        subst this
        have h21 : 2 ^ 1 = 2 := rfl
        rw [h21] at heq
        have hy0 : 0 ≤ 2 ^ y₂ := Nat.zero_le _
        have hz0 : 0 ≤ 2 ^ z₂ := Nat.zero_le _
        linarith
      have hm1 := two_pow_mod_four hz1_ge2
      norm_num at heq; omega
  · by_cases hδ_eq2 : δ = 2
    · -- Subcase δ = 2: `2 ^ z₁ = 24 + 3 * 2 ^ y₂ + 2 ^ z₂` with `2 ≤ y₂ ≤ z₂`!
      subst hδ_eq2
      have h24 : 2 ^ z₁ = 24 + 3 * 2 ^ y₂ + 2 ^ z₂ := by norm_num at heq; omega
      have hz1_ge6 : 6 ≤ z₁ := by
        have hy2_p : 4 ≤ 2 ^ y₂ := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ y₂ := Nat.pow_le_pow_right (by decide) hδy
        have hz2_p : 4 ≤ 2 ^ z₂ := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ z₂ := Nat.pow_le_pow_right (by decide) (le_trans hδy hyz2)
        by_contra hlt
        have hle5 : z₁ ≤ 5 := by omega
        have hle32 : 2 ^ z₁ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hle5
        norm_num at hle32; omega
      by_cases hy2_eq2 : y₂ = 2
      · subst hy2_eq2
        have h36 : 2 ^ z₁ = 36 + 2 ^ z₂ := by norm_num at h24; omega
        have h8z1 := two_pow_mod_eight (by omega : 3 ≤ z₁)
        have hz2_eq2 : z₂ = 2 := by
          by_contra hne
          have h8z2 := two_pow_mod_eight (by omega : 3 ≤ z₂)
          omega
        subst hz2_eq2
        have h40 : 2 ^ z₁ = 40 := by norm_num at h36; exact h36
        have h16 : 2 ^ z₁ = 16 * 2 ^ (z₁ - 4) := by
          calc 2 ^ z₁ = 2 ^ (4 + (z₁ - 4)) := by rw [Nat.add_sub_cancel' (by omega)]
            _ = 16 * 2 ^ (z₁ - 4) := by rw [pow_add]; norm_num
        omega
      · by_cases hy2_eq3 : y₂ = 3
        · subst hy2_eq3
          have h48 : 2 ^ z₁ = 48 + 2 ^ z₂ := by norm_num at h24; omega
          have hz2_ge4 : 4 ≤ z₂ := by
            by_contra hlt
            have : z₂ = 3 := by omega
            subst this
            have h16 : 2 ^ z₁ = 16 * 2 ^ (z₁ - 4) := by
              calc 2 ^ z₁ = 2 ^ (4 + (z₁ - 4)) := by rw [Nat.add_sub_cancel' (by omega)]
                _ = 16 * 2 ^ (z₁ - 4) := by rw [pow_add]; norm_num
            norm_num at h48; omega
          have hdiv16 : 16 * 2 ^ (z₁ - 4) = 16 * (3 + 2 ^ (z₂ - 4)) := by
            have ha : 16 * 2 ^ (z₁ - 4) = 2 ^ z₁ := by
              calc 16 * 2 ^ (z₁ - 4) = 2 ^ 4 * 2 ^ (z₁ - 4) := by norm_num
                _ = 2 ^ (4 + (z₁ - 4)) := (pow_add 2 4 (z₁ - 4)).symm
                _ = 2 ^ z₁ := by rw [Nat.add_sub_cancel' (by omega)]
            have hb : 16 * 2 ^ (z₂ - 4) = 2 ^ z₂ := by
              calc 16 * 2 ^ (z₂ - 4) = 2 ^ 4 * 2 ^ (z₂ - 4) := by norm_num
                _ = 2 ^ (4 + (z₂ - 4)) := (pow_add 2 4 (z₂ - 4)).symm
                _ = 2 ^ z₂ := by rw [Nat.add_sub_cancel' hz2_ge4]
            omega
          have hred : 2 ^ (z₁ - 4) = 3 + 2 ^ (z₂ - 4) := by omega
          obtain ⟨hz1', hz2'⟩ := eq_three_add_two_pow_iff hred
          exact Or.inr ⟨rfl, rfl, by omega, rfl, by omega⟩
        · -- y₂ ≥ 4 => 3 * 2^y₂ + 2^z₂ ≡ 0 (mod 16), 24 ≡ 8 (mod 16), while 2^z₁ ≡ 0 (mod 16)!
          have hy2_ge4 : 4 ≤ y₂ := by omega
          have hz2_ge4 : 4 ≤ z₂ := by omega
          have ha : 2 ^ z₁ = 16 * 2 ^ (z₁ - 4) := by
            calc 2 ^ z₁ = 2 ^ (4 + (z₁ - 4)) := by rw [Nat.add_sub_cancel' (by omega)]
              _ = 16 * 2 ^ (z₁ - 4) := by rw [pow_add]; norm_num
          have hb : 2 ^ y₂ = 16 * 2 ^ (y₂ - 4) := by
            calc 2 ^ y₂ = 2 ^ (4 + (y₂ - 4)) := by rw [Nat.add_sub_cancel' hy2_ge4]
              _ = 16 * 2 ^ (y₂ - 4) := by rw [pow_add]; norm_num
          have hc : 2 ^ z₂ = 16 * 2 ^ (z₂ - 4) := by
            calc 2 ^ z₂ = 2 ^ (4 + (z₂ - 4)) := by rw [Nat.add_sub_cancel' hz2_ge4]
              _ = 16 * 2 ^ (z₂ - 4) := by rw [pow_add]; norm_num
          omega
    · -- Subcase δ ≥ 3: RHS ≡ 0 (mod 8), forcing 2^z₁ ≡ 4 (mod 8) => z₁ = 2 => 16 ≥ 9 * 8 = 72!
      have hδ3 : 3 ≤ δ := by omega
      have h8a := two_pow_mod_eight hδ3
      have h8b := two_pow_mod_eight (le_trans hδ3 hδy)
      have h8c := two_pow_mod_eight (le_trans (le_trans hδ3 hδy) hyz2)
      have hz1_lt3 : z₁ < 3 := by
        by_contra hge
        have h8z := two_pow_mod_eight (by omega : 3 ≤ z₁)
        omega
      have hz1_le4 : 2 ^ z₁ ≤ 4 := by
        have : z₁ ≤ 2 := by omega
        calc 2 ^ z₁ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) this
          _ = 4 := by norm_num
      have hδ_ge8 : 8 ≤ 2 ^ δ := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ3
      have hy0 : 0 ≤ 2 ^ y₂ := Nat.zero_le _
      have hz0 : 0 ≤ 2 ^ z₂ := Nat.zero_le _
      linarith

/-- **COMPLETE UNCONDITIONAL `2`-ADIC CLASSIFICATION OF ALL `L = 4` AFFINE COLLISIONS IN `V ≥ 0` (`[IQ1]` UPGRADED TO ALL OF `ℕ^4`)**:
For **EVERY** `u, v : List ℕ` of length `4`, `affineCompose u = affineCompose v` on `ℚ` holds
**IF AND ONLY IF** `u = v`, OR `{u, v}` belongs to one of EXACTLY TWO infinite `2`-parameter families:
- **Family 1**: `{[a, 0, 4, b], [a + 1, 0, 1, b + 2]}`,
- **Family 2**: `{[a, 0, 6, b], [a + 2, 1, 1, b + 2]}`! -/
theorem shifted_v_ge_zero_len_four_classification {u v : List ℕ}
    (hu : u.length = 4) (hv : v.length = 4) :
    (∀ x : ℚ, affineCompose u x = affineCompose v x) ↔
      u = v ∨
      (∃ a b : ℕ,
        (u = [a, 0, 4, b] ∧ v = [a + 1, 0, 1, b + 2]) ∨
        (u = [a + 1, 0, 1, b + 2] ∧ v = [a, 0, 4, b])) ∨
      (∃ a b : ℕ,
        (u = [a, 0, 6, b] ∧ v = [a + 2, 1, 1, b + 2]) ∨
        (u = [a + 2, 1, 1, b + 2] ∧ v = [a, 0, 6, b])) := by
  rcases u with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, _ | _⟩⟩⟩⟩ <;> simp at hu
  rcases v with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, _ | _⟩⟩⟩⟩ <;> simp at hv
  have hnum4 : ∀ a b c d : ℕ,
      syrWordNum [a, b, c, d] = 27 + 9 * 2 ^ a + 3 * 2 ^ (a + b) + 2 ^ (a + b + c) := by
    intro a b c d
    simp only [syrWordNum, List.length_cons, List.length_nil, pow_zero, pow_one, mul_zero,
      add_zero, mul_one, pow_add]
    ring
  rw [affineCompose_eq_iff_sum_and_num (u := [a₁, b₁, c₁, d₁]) (v := [a₂, b₂, c₂, d₂]) rfl, hnum4, hnum4]
  simp only [List.sum_cons, List.sum_nil, add_zero]
  constructor
  · rintro ⟨hsum, hnum⟩
    have hord : ∀ {p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℕ}, p₁ ≤ p₂ →
        p₁ + (q₁ + (r₁ + s₁)) = p₂ + (q₂ + (r₂ + s₂)) →
        27 + 9 * 2 ^ p₁ + 3 * 2 ^ (p₁ + q₁) + 2 ^ (p₁ + q₁ + r₁) =
          27 + 9 * 2 ^ p₂ + 3 * 2 ^ (p₂ + q₂) + 2 ^ (p₂ + q₂ + r₂) →
        [p₁, q₁, r₁, s₁] = [p₂, q₂, r₂, s₂] ∨
        ([p₁, q₁, r₁, s₁] = [p₁, 0, 4, s₁] ∧ [p₂, q₂, r₂, s₂] = [p₁ + 1, 0, 1, s₁ + 2]) ∨
        ([p₁, q₁, r₁, s₁] = [p₁, 0, 6, s₁] ∧ [p₂, q₂, r₂, s₂] = [p₁ + 2, 1, 1, s₁ + 2]) := by
      intro p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ hpp hs hn
      have hfac : 2 ^ p₁ * (9 + 3 * 2 ^ q₁ + 2 ^ (q₁ + r₁)) =
          2 ^ p₁ * (9 * 2 ^ (p₂ - p₁) + 3 * 2 ^ (p₂ - p₁ + q₂) + 2 ^ (p₂ - p₁ + q₂ + r₂)) := by
        have hp2 : 2 ^ p₁ * 2 ^ (p₂ - p₁) = 2 ^ p₂ := by rw [← pow_add, Nat.add_sub_cancel' hpp]
        have hq1 : 2 ^ p₁ * 2 ^ q₁ = 2 ^ (p₁ + q₁) := (pow_add 2 p₁ q₁).symm
        have hr1 : 2 ^ p₁ * 2 ^ (q₁ + r₁) = 2 ^ (p₁ + q₁ + r₁) := by
          rw [← pow_add, ← add_assoc]
        have hq2 : 2 ^ p₁ * 2 ^ (p₂ - p₁ + q₂) = 2 ^ (p₂ + q₂) := by
          rw [← pow_add, ← add_assoc, Nat.add_sub_cancel' hpp]
        have hr2 : 2 ^ p₁ * 2 ^ (p₂ - p₁ + q₂ + r₂) = 2 ^ (p₂ + q₂ + r₂) := by
          rw [← pow_add, ← add_assoc, ← add_assoc, Nat.add_sub_cancel' hpp]
        calc 2 ^ p₁ * (9 + 3 * 2 ^ q₁ + 2 ^ (q₁ + r₁))
            = 9 * 2 ^ p₁ + 3 * (2 ^ p₁ * 2 ^ q₁) + 2 ^ p₁ * 2 ^ (q₁ + r₁) := by ring
          _ = 9 * 2 ^ p₁ + 3 * 2 ^ (p₁ + q₁) + 2 ^ (p₁ + q₁ + r₁) := by rw [hq1, hr1]
          _ = 9 * 2 ^ p₂ + 3 * 2 ^ (p₂ + q₂) + 2 ^ (p₂ + q₂ + r₂) := by omega
          _ = 9 * (2 ^ p₁ * 2 ^ (p₂ - p₁)) + 3 * (2 ^ p₁ * 2 ^ (p₂ - p₁ + q₂)) +
                2 ^ p₁ * 2 ^ (p₂ - p₁ + q₂ + r₂) := by rw [hp2, hq2, hr2]
          _ = 2 ^ p₁ * (9 * 2 ^ (p₂ - p₁) + 3 * 2 ^ (p₂ - p₁ + q₂) + 2 ^ (p₂ - p₁ + q₂ + r₂)) := by
              ring
      have hred : 9 + 3 * 2 ^ q₁ + 2 ^ (q₁ + r₁) =
          9 * 2 ^ (p₂ - p₁) + 3 * 2 ^ (p₂ - p₁ + q₂) + 2 ^ (p₂ - p₁ + q₂ + r₂) :=
        Nat.eq_of_mul_eq_mul_left (by positivity) hfac
      by_cases hd0 : p₂ - p₁ = 0
      · have hp : p₁ = p₂ := by omega
        subst hp
        simp only [Nat.sub_self, pow_zero, mul_one, zero_add] at hred
        obtain ⟨hq, hqr⟩ := three_mul_pow2_add_pow2_inj
          (Nat.le_add_right q₁ r₁) (Nat.le_add_right q₂ r₂) (by omega)
        have hr : r₁ = r₂ := by omega
        have hs' : s₁ = s₂ := by omega
        exact Or.inl (by rw [hq, hr, hs'])
      · rcases len_four_reduced_classification
            (Nat.le_add_right q₁ r₁) (by omega) (Nat.le_add_right _ q₂)
            (Nat.le_add_right _ r₂) hred with
            ⟨hδ, hq1, hqr1, hq2, hqr2⟩ | ⟨hδ, hq1, hqr1, hq2, hqr2⟩
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · have hr1 : r₁ = 4 := by omega
            rw [hq1, hr1]
          · have hp2 : p₂ = p₁ + 1 := by omega
            have hq2' : q₂ = 0 := by omega
            have hr2' : r₂ = 1 := by omega
            have hs2' : s₂ = s₁ + 2 := by omega
            rw [hp2, hq2', hr2', hs2']
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · have hr1 : r₁ = 6 := by omega
            rw [hq1, hr1]
          · have hp2 : p₂ = p₁ + 2 := by omega
            have hq2' : q₂ = 1 := by omega
            have hr2' : r₂ = 1 := by omega
            have hs2' : s₂ = s₁ + 2 := by omega
            rw [hp2, hq2', hr2', hs2']
    rcases le_total a₁ a₂ with hle | hle
    · rcases hord hle hsum hnum with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl heq
      · exact Or.inr (Or.inl ⟨a₁, d₁, Or.inl ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨a₁, d₁, Or.inl ⟨h1, h2⟩⟩)
    · rcases hord hle hsum.symm hnum.symm with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inl ⟨a₂, d₂, Or.inr ⟨h2, h1⟩⟩)
      · exact Or.inr (Or.inr ⟨a₂, d₂, Or.inr ⟨h2, h1⟩⟩)
  · rintro (heq | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · injection heq with ha hrest; injection hrest with hb hrest2
      injection hrest2 with hc hrest3; injection hrest3 with hd _
      rw [ha, hb, hc, hd]; exact ⟨rfl, rfl⟩
    · injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
      injection h1''' with hd1 _
      injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
      injection h2''' with hd2 _
      rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      refine ⟨by omega, ?_⟩
      simp only [add_zero, pow_add]; ring
    · injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
      injection h1''' with hd1 _
      injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
      injection h2''' with hd2 _
      rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      refine ⟨by omega, ?_⟩
      simp only [add_zero, pow_add]; ring
    · injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
      injection h1''' with hd1 _
      injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
      injection h2''' with hd2 _
      rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      refine ⟨by omega, ?_⟩
      simp only [add_zero, pow_add]; ring
    · injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
      injection h1''' with hd1 _
      injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
      injection h2''' with hd2 _
      rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      refine ⟨by omega, ?_⟩
      simp only [add_zero, pow_add]; ring

/-! ### §2. Exact `32,921 / 32,768` `L = 4` Collision Law & `1.89×` Sharpened Exponential Blowup -/

private theorem wordToList_inj {n B : ℕ} :
    Function.Injective (wordToList (n := n) (B := B)) := by
  intro w₁ w₂ heq
  funext i
  have hi := congrArg (fun l => l.getD i.val 0) heq
  simp only [wordToList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta] at hi
  exact Fin.ext hi

private theorem wordToList_fin4 {B : ℕ} (w : Fin 4 → Fin B) :
    wordToList w = [(w 0).val, (w 1).val, (w 2).val, (w 3).val] := by
  simp [wordToList, List.ofFn_succ]

private theorem geom_sum_quarter (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_sq_wordProb_eq (n B : ℕ) :
    ∑ w : Fin n → Fin B, (wordProb w) ^ 2 = ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ n := by
  have h1 : ∀ w : Fin n → Fin B,
      (wordProb w) ^ 2 = ∏ i : Fin n, (1 / 4 : ℝ) ^ ((w i).val + 1) := by
    intro w
    unfold wordProb
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : Fin B) => (1 / 4 : ℝ) ^ (v.val + 1))]
  have hrow : ∑ v : Fin B, (1 / 4 : ℝ) ^ (v.val + 1) = (1 - (1 / 4 : ℝ) ^ B) / 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 4 : ℝ) ^ (k + 1))]
    have hmul : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := fun k => by
      rw [pow_succ']
    simp_rw [hmul, ← Finset.mul_sum, geom_sum_quarter]
    ring
  simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **EXACT `L ∈ {1, 2, 3}` RATIONAL COLLISION LAW FOR SHIFTED `V ≥ 0` (`∀ B : ℕ`)**:
because `V ≥ 0` has ZERO `L ≤ 3` affine collisions, `3^L · P_ℚ^{(B)}(affineCompose w₁ = affineCompose w₂) = (1 - 4^{-B})^L → 1`! -/
theorem shifted_v_ge_zero_rational_collision_le_three_eq {L : ℕ} (hL : L = 1 ∨ L = 2 ∨ L = 3)
    (B : ℕ) :
    ((3 ^ L : ℕ) : ℝ) *
      ∑ w₁ : Fin L → Fin B, ∑ w₂ : Fin L → Fin B,
        (if ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x then
          wordProb w₁ * wordProb w₂
        else 0) = (1 - (1 / 4 : ℝ) ^ B) ^ L := by
  have hiff : ∀ w₁ w₂ : Fin L → Fin B,
      (∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x) ↔ w₁ = w₂ := by
    intro w₁ w₂
    constructor
    · intro h
      have hlist : wordToList w₁ = wordToList w₂ := by
        rcases hL with rfl | rfl | rfl
        · exact shifted_v_ge_zero_len_one_injective (by simp [wordToList]) (by simp [wordToList]) h
        · exact shifted_v_ge_zero_len_two_injective (by simp [wordToList]) (by simp [wordToList]) h
        · exact shifted_v_ge_zero_len_three_injective (by simp [wordToList]) (by simp [wordToList]) h
      exact wordToList_inj hlist
    · rintro rfl _; rfl
  have hrow : ∀ w₁ : Fin L → Fin B,
      ∑ w₂ : Fin L → Fin B,
        (if ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x then
          wordProb w₁ * wordProb w₂
        else 0) = (wordProb w₁) ^ 2 := by
    intro w₁
    rw [Finset.sum_eq_single w₁]
    · simp [sq]
    · intro w₂ _ hne
      have hne' : ¬ (∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x) :=
        fun h => hne ((hiff w₁ w₂).mp h).symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ w₁) h
  simp_rw [hrow, sum_sq_wordProb_eq]
  rw [div_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
  field_simp [h3ne]

/-- Exact Family 1 & Family 2 parametric block constructors in `Fin 4 → Fin B` (`B ≥ 7`). -/
def fam1A {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 1)) (b : Fin (B - 2)) : Fin 4 → Fin B :=
  ![⟨a.val, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨b.val, by omega⟩]

def fam1B {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 1)) (b : Fin (B - 2)) : Fin 4 → Fin B :=
  ![⟨a.val + 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨b.val + 2, by omega⟩]

def fam2A {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 2)) (b : Fin (B - 2)) : Fin 4 → Fin B :=
  ![⟨a.val, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨b.val, by omega⟩]

def fam2B {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 2)) (b : Fin (B - 2)) : Fin 4 → Fin B :=
  ![⟨a.val + 2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨b.val + 2, by omega⟩]

private theorem wordProb_fam1 {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 1)) (b : Fin (B - 2)) :
    wordProb (fam1A hB a b) * wordProb (fam1B hB a b) =
      (1 / 65536 : ℝ) * (1 / 4 : ℝ) ^ a.val * (1 / 4 : ℝ) ^ b.val := by
  have hA : wordProb (fam1A hB a b) =
      (1 / 2 : ℝ) ^ (a.val + 1) * (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (b.val + 1) := by
    simp [wordProb, fam1A, Fin.prod_univ_four]; ring
  have hB' : wordProb (fam1B hB a b) =
      (1 / 2 : ℝ) ^ (a.val + 2) * (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (b.val + 3) := by
    simp [wordProb, fam1B, Fin.prod_univ_four]; ring
  rw [hA, hB']
  have hpa : (1 / 2 : ℝ) ^ a.val * (1 / 2 : ℝ) ^ a.val = (1 / 4 : ℝ) ^ a.val := by
    rw [← mul_pow]; norm_num
  have hpb : (1 / 2 : ℝ) ^ b.val * (1 / 2 : ℝ) ^ b.val = (1 / 4 : ℝ) ^ b.val := by
    rw [← mul_pow]; norm_num
  simp only [pow_add, pow_one]
  calc (1 / 2 : ℝ) ^ a.val * (1 / 2) * (1 / 2) * (1 / 2) ^ 5 * ((1 / 2) ^ b.val * (1 / 2)) *
        ((1 / 2) ^ a.val * (1 / 2) ^ 2 * (1 / 2) * (1 / 2) ^ 2 * ((1 / 2) ^ b.val * (1 / 2) ^ 3))
      = (1 / 2 : ℝ) ^ 16 * ((1 / 2) ^ a.val * (1 / 2) ^ a.val) * ((1 / 2) ^ b.val * (1 / 2) ^ b.val) := by
        ring
    _ = (1 / 65536 : ℝ) * (1 / 4 : ℝ) ^ a.val * (1 / 4 : ℝ) ^ b.val := by
        rw [hpa, hpb]; norm_num

private theorem wordProb_fam2 {B : ℕ} (hB : 7 ≤ B) (a : Fin (B - 2)) (b : Fin (B - 2)) :
    wordProb (fam2A hB a b) * wordProb (fam2B hB a b) =
      (1 / 1048576 : ℝ) * (1 / 4 : ℝ) ^ a.val * (1 / 4 : ℝ) ^ b.val := by
  have hA : wordProb (fam2A hB a b) =
      (1 / 2 : ℝ) ^ (a.val + 1) * (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 7 * (1 / 2 : ℝ) ^ (b.val + 1) := by
    simp [wordProb, fam2A, Fin.prod_univ_four]; ring
  have hB' : wordProb (fam2B hB a b) =
      (1 / 2 : ℝ) ^ (a.val + 3) * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (b.val + 3) := by
    simp [wordProb, fam2B, Fin.prod_univ_four]; ring
  rw [hA, hB']
  have hpa : (1 / 2 : ℝ) ^ a.val * (1 / 2 : ℝ) ^ a.val = (1 / 4 : ℝ) ^ a.val := by
    rw [← mul_pow]; norm_num
  have hpb : (1 / 2 : ℝ) ^ b.val * (1 / 2 : ℝ) ^ b.val = (1 / 4 : ℝ) ^ b.val := by
    rw [← mul_pow]; norm_num
  simp only [pow_add, pow_one]
  calc (1 / 2 : ℝ) ^ a.val * (1 / 2) * (1 / 2) * (1 / 2) ^ 7 * ((1 / 2) ^ b.val * (1 / 2)) *
        ((1 / 2) ^ a.val * (1 / 2) ^ 3 * (1 / 2) ^ 2 * (1 / 2) ^ 2 * ((1 / 2) ^ b.val * (1 / 2) ^ 3))
      = (1 / 2 : ℝ) ^ 20 * ((1 / 2) ^ a.val * (1 / 2) ^ a.val) * ((1 / 2) ^ b.val * (1 / 2) ^ b.val) := by
        ring
    _ = (1 / 1048576 : ℝ) * (1 / 4 : ℝ) ^ a.val * (1 / 4 : ℝ) ^ b.val := by
        rw [hpa, hpb]; norm_num

/-- **EXACT CLOSED-FORM `L = 4` RATIONAL COLLISION SUM FOR SHIFTED `V ≥ 0` (`∀ B ≥ 7`, `[IQ1]`)**:
summing over diagonal + BOTH infinite `2`-parameter families (Family 1 & Family 2) yields
the exact closed-form rational expression in `4^{-B}` whose `B → ∞` limit is **`32,921 / 32,768`**! -/
theorem shifted_v_ge_zero_rational_collision_four_exact {B : ℕ} (hB : 7 ≤ B) :
    ((3 ^ 4 : ℕ) : ℝ) *
      ∑ w₁ : Fin 4 → Fin B, ∑ w₂ : Fin 4 → Fin B,
        (if ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x then
          wordProb w₁ * wordProb w₂
        else 0) =
      (1 - (1 / 4 : ℝ) ^ B) ^ 4 +
      (9 / 2048 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) +
      (9 / 32768 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2 := by
  let Block := Fin 4 → Fin B
  let Pcoll : Block → Block → Prop :=
    fun w₁ w₂ => ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x
  let F1a : Block → Block → Prop :=
    fun w₁ w₂ => ∃ a : Fin (B - 1), ∃ b : Fin (B - 2), w₁ = fam1A hB a b ∧ w₂ = fam1B hB a b
  let F1b : Block → Block → Prop := fun w₁ w₂ => F1a w₂ w₁
  let F2a : Block → Block → Prop :=
    fun w₁ w₂ => ∃ a : Fin (B - 2), ∃ b : Fin (B - 2), w₁ = fam2A hB a b ∧ w₂ = fam2B hB a b
  let F2b : Block → Block → Prop := fun w₁ w₂ => F2a w₂ w₁
  have hPiff : ∀ w₁ w₂ : Block,
      Pcoll w₁ w₂ ↔ w₁ = w₂ ∨ F1a w₁ w₂ ∨ F1b w₁ w₂ ∨ F2a w₁ w₂ ∨ F2b w₁ w₂ := by
    intro w₁ w₂
    dsimp only [Pcoll, F1a, F1b, F2a, F2b]
    rw [shifted_v_ge_zero_len_four_classification (by simp [wordToList]) (by simp [wordToList])]
    constructor
    · rintro (heq | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · exact Or.inl (wordToList_inj heq)
      · rw [wordToList_fin4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 1 := by have := (w₂ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₂ 3).isLt; omega
        refine Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1A, ha1, hb1, hc1, hd1])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1B, ha2, hb2, hc2, hd2])
      · rw [wordToList_fin4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 1 := by have := (w₁ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₁ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1A, ha2, hb2, hc2, hd2])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam1B, ha1, hb1, hc1, hd1])
      · rw [wordToList_fin4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 2 := by have := (w₂ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₂ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2A, ha1, hb1, hc1, hd1])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2B, ha2, hb2, hc2, hd2])
      · rw [wordToList_fin4] at h1 h2
        injection h1 with ha1 h1'; injection h1' with hb1 h1''; injection h1'' with hc1 h1'''
        injection h1''' with hd1 _
        injection h2 with ha2 h2'; injection h2' with hb2 h2''; injection h2'' with hc2 h2'''
        injection h2''' with hd2 _
        have ha_lt : a < B - 2 := by have := (w₁ 0).isLt; omega
        have hb_lt : b < B - 2 := by have := (w₁ 3).isLt; omega
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨a, ha_lt⟩, ⟨b, hb_lt⟩, ?_, ?_⟩)))
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2A, ha2, hb2, hc2, hd2])
        · funext i; fin_cases i <;> exact Fin.ext (by simp [fam2B, ha1, hb1, hc1, hd1])
    · rintro (rfl | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a.val, b.val, Or.inl ⟨by simp [wordToList_fin4, fam1A], by simp [wordToList_fin4, fam1B]⟩⟩)
      · exact Or.inr (Or.inl ⟨a.val, b.val, Or.inr ⟨by simp [wordToList_fin4, fam1B], by simp [wordToList_fin4, fam1A]⟩⟩)
      · exact Or.inr (Or.inr ⟨a.val, b.val, Or.inl ⟨by simp [wordToList_fin4, fam2A], by simp [wordToList_fin4, fam2B]⟩⟩)
      · exact Or.inr (Or.inr ⟨a.val, b.val, Or.inr ⟨by simp [wordToList_fin4, fam2B], by simp [wordToList_fin4, fam2A]⟩⟩)
  -- The 5 predicates (`w₁ = w₂`, `F1a`, `F1b`, `F2a`, `F2b`) are pairwise disjoint by slot `2` (`4/1/6`)!
  have hsplit : ∀ w₁ w₂ : Block,
      (if Pcoll w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) =
        (if w₁ = w₂ then wordProb w₁ * wordProb w₂ else 0) +
        (if F1a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) +
        (if F1b w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) +
        (if F2a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) +
        (if F2b w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) := by
    intro w₁ w₂
    -- Check pairwise disjointness via slot `(w₁ 2).val` and `(w₂ 2).val`!
    have hdisj :
        (w₁ = w₂ → ¬ F1a w₁ w₂ ∧ ¬ F1b w₁ w₂ ∧ ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F1a w₁ w₂ → ¬ F1b w₁ w₂ ∧ ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F1b w₁ w₂ → ¬ F2a w₁ w₂ ∧ ¬ F2b w₁ w₂) ∧
        (F2a w₁ w₂ → ¬ F2b w₁ w₂) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨a, b, h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam1A, fam1B] at this
        · rintro ⟨a, b, h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam1A, fam1B] at this
        · rintro ⟨a, b, h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam2A, fam2B] at this
        · rintro ⟨a, b, h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) (h1.symm.trans h2); simp [fam2A, fam2B] at this
      · rintro ⟨a, b, rfl, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨a', b', h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) h2; simp [fam1A, fam1B] at this
        · rintro ⟨a', b', h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1A, fam2A] at this
        · rintro ⟨a', b', h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) h2; simp [fam1A, fam2B] at this
      · rintro ⟨a, b, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · rintro ⟨a', b', h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1B, fam2A] at this
        · rintro ⟨a', b', h1, h2⟩
          have := congrArg (fun f : Block => (f 2).val) h1; simp [fam1A, fam2A] at this
      · rintro ⟨a, b, rfl, rfl⟩ ⟨a', b', h1, h2⟩
        have := congrArg (fun f : Block => (f 2).val) h2
        simp [fam2A, fam2B] at this
    by_cases h0 : w₁ = w₂
    · subst h0
      have hp : Pcoll w₁ w₁ := (hPiff w₁ w₁).mpr (Or.inl rfl)
      obtain ⟨n1, n2, n3, n4⟩ := hdisj.1 rfl
      simp only [hp, n1, n2, n3, n4, ↓reduceIte, add_zero]
    · by_cases h1 : F1a w₁ w₂
      · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inl h1))
        obtain ⟨n2, n3, n4⟩ := hdisj.2.1 h1
        simp only [hp, h0, h1, n2, n3, n4, ↓reduceIte, zero_add, add_zero]
      · by_cases h2 : F1b w₁ w₂
        · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inl h2)))
          obtain ⟨n3, n4⟩ := hdisj.2.2.1 h2
          simp only [hp, h0, h1, h2, n3, n4, ↓reduceIte, zero_add, add_zero]
        · by_cases h3 : F2a w₁ w₂
          · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
            have n4 := hdisj.2.2.2 h3
            simp only [hp, h0, h1, h2, h3, n4, ↓reduceIte, zero_add, add_zero]
          · by_cases h4 : F2b w₁ w₂
            · have hp : Pcoll w₁ w₂ := (hPiff w₁ w₂).mpr (Or.inr (Or.inr (Or.inr (Or.inr h4))))
              simp only [hp, h0, h1, h2, h3, h4, ↓reduceIte, zero_add]
            · have hp : ¬ Pcoll w₁ w₂ := by
                intro h
                rcases (hPiff w₁ w₂).mp h with h | h | h | h | h
                · exact h0 h
                · exact h1 h
                · exact h2 h
                · exact h3 h
                · exact h4 h
              simp only [hp, h0, h1, h2, h3, h4, ↓reduceIte, add_zero]
  change ((3 ^ 4 : ℕ) : ℝ) * ∑ w₁ : Block, ∑ w₂ : Block, (if Pcoll w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) = _
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Evaluate each of the 5 sums!
  have hS0 : ∑ w₁ : Block, ∑ w₂ : Block, (if w₁ = w₂ then wordProb w₁ * wordProb w₂ else 0) =
      ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 := by
    have hi : ∀ w₁ : Block, ∑ w₂ : Block, (if w₁ = w₂ then wordProb w₁ * wordProb w₂ else 0) =
        (wordProb w₁) ^ 2 := fun w₁ => by
      rw [Finset.sum_eq_single w₁]
      · simp [sq]
      · intro w₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ w₁) h
    simp_rw [hi]
    exact sum_sq_wordProb_eq 4 B
  have hS1a : ∑ w₁ : Block, ∑ w₂ : Block, (if F1a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) =
      (1 / 36864 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) := by
    rw [← Fintype.sum_prod_type (fun p : Block × Block => if F1a p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)]
    rw [← Finset.sum_filter]
    have hbij :
        ∑ p ∈ (Finset.univ : Finset (Block × Block)).filter (fun p => F1a p.1 p.2),
            wordProb p.1 * wordProb p.2 =
          ∑ ab : Fin (B - 1) × Fin (B - 2), wordProb (fam1A hB ab.1 ab.2) * wordProb (fam1B hB ab.1 ab.2) := by
      refine (Finset.sum_bij (fun (ab : Fin (B - 1) × Fin (B - 2)) _ => (fam1A hB ab.1 ab.2, fam1B hB ab.1 ab.2))
        ?_ ?_ ?_ ?_).symm
      · intro ab _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab.1, ab.2, rfl, rfl⟩
      · intro ab₁ _ ab₂ _ heq
        have h1 := congrArg (fun p : Block × Block => (p.1 0).val) heq
        have h2 := congrArg (fun p : Block × Block => (p.1 3).val) heq
        simp only [fam1A, Matrix.cons_val_zero, Matrix.cons_val_three] at h1 h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨a, b, h1, h2⟩
        exact ⟨(a, b), Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · intro _ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [wordProb_fam1, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k => (1 / 4 : ℝ) ^ k), geom_sum_quarter]
    ring
  have hS1b : ∑ w₁ : Block, ∑ w₂ : Block, (if F1b w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) =
      (1 / 36864 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) := by
    rw [Finset.sum_comm]
    have hmul : ∀ w₁ w₂ : Block,
        (if F1b w₂ w₁ then wordProb w₂ * wordProb w₁ else 0) =
          (if F1a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) := fun w₁ w₂ => by
      dsimp only [F1b]; rw [mul_comm]
    simp_rw [hmul]; exact hS1a
  have hS2a : ∑ w₁ : Block, ∑ w₂ : Block, (if F2a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) =
      (1 / 589824 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : Block × Block => if F2a p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)]
    rw [← Finset.sum_filter]
    have hbij :
        ∑ p ∈ (Finset.univ : Finset (Block × Block)).filter (fun p => F2a p.1 p.2),
            wordProb p.1 * wordProb p.2 =
          ∑ ab : Fin (B - 2) × Fin (B - 2), wordProb (fam2A hB ab.1 ab.2) * wordProb (fam2B hB ab.1 ab.2) := by
      refine (Finset.sum_bij (fun (ab : Fin (B - 2) × Fin (B - 2)) _ => (fam2A hB ab.1 ab.2, fam2B hB ab.1 ab.2))
        ?_ ?_ ?_ ?_).symm
      · intro ab _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab.1, ab.2, rfl, rfl⟩
      · intro ab₁ _ ab₂ _ heq
        have h1 := congrArg (fun p : Block × Block => (p.1 0).val) heq
        have h2 := congrArg (fun p : Block × Block => (p.1 3).val) heq
        simp only [fam2A, Matrix.cons_val_zero, Matrix.cons_val_three] at h1 h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨a, b, h1, h2⟩
        exact ⟨(a, b), Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩
      · intro _ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [wordProb_fam2, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k => (1 / 4 : ℝ) ^ k), geom_sum_quarter]
    ring
  have hS2b : ∑ w₁ : Block, ∑ w₂ : Block, (if F2b w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) =
      (1 / 589824 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2 := by
    rw [Finset.sum_comm]
    have hmul : ∀ w₁ w₂ : Block,
        (if F2b w₂ w₁ then wordProb w₂ * wordProb w₁ else 0) =
          (if F2a w₁ w₂ then wordProb w₁ * wordProb w₂ else 0) := fun w₁ w₂ => by
      dsimp only [F2b]; rw [mul_comm]
    simp_rw [hmul]; exact hS2a
  rw [hS0, hS1a, hS1b, hS2a, hS2b]
  norm_num
  ring

/-- **EXACT `B → ∞` LIMIT `32,921 / 32,768 = 1 + 9/2048 + 9/32768` OF THE `L = 4` COLLISION LAW (`[IQ1]`)**! -/
theorem shifted_v_ge_zero_rational_collision_four_tendsto :
    Filter.Tendsto
      (fun B : ℕ =>
        ((3 ^ 4 : ℕ) : ℝ) *
          ∑ w₁ : Fin 4 → Fin B, ∑ w₂ : Fin 4 → Fin B,
            (if ∀ x : ℚ, affineCompose (wordToList w₁) x = affineCompose (wordToList w₂) x then
              wordProb w₁ * wordProb w₂
            else 0))
      Filter.atTop (nhds (32921 / 32768 : ℝ)) := by
  have hpow0 : Filter.Tendsto (fun B : ℕ => (1 / 4 : ℝ) ^ B) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow1 : Filter.Tendsto (fun B : ℕ => (1 / 4 : ℝ) ^ (B - 1)) Filter.atTop (nhds 0) :=
    hpow0.comp (Filter.tendsto_sub_atTop_nat 1)
  have hpow2 : Filter.Tendsto (fun B : ℕ => (1 / 4 : ℝ) ^ (B - 2)) Filter.atTop (nhds 0) :=
    hpow0.comp (Filter.tendsto_sub_atTop_nat 2)
  have hlim : Filter.Tendsto
      (fun B : ℕ =>
        (1 - (1 / 4 : ℝ) ^ B) ^ 4 +
        (9 / 2048 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) +
        (9 / 32768 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2)
      Filter.atTop (nhds (32921 / 32768 : ℝ)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).pow 4).add
      ((((tendsto_const_nhds (x := (9 / 2048 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2)))
    have h2 := h1.add ((tendsto_const_nhds (x := (9 / 32768 : ℝ))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2).pow 2))
    convert h2 using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 7] with B hB
  exact (shifted_v_ge_zero_rational_collision_four_exact hB).symm

/-- **SHARPENED `32,921 / 32,768` (`1.89×` SHARPER) UNCONDITIONAL EXPONENTIAL `L^2` & FOURIER BLOWUP FOR `V ≥ 0` (`[IQ1]`, ALL `q : ℕ`)**:
taking blockwise products of ALL `L = 4` rational collision pairs (diagonal + Family 1 + Family 2)
and sending `B → ∞` proves:
`3^{4q} ∑_z shiftedSyrMeasure (4q) z ^ 2 = ∑_ξ ‖shiftedSyrCharFun (4q) ξ‖^2 ≥ (32921 / 32768)^q → +∞`! -/
theorem shiftedSyrMeasure_l2_and_fourier_sharp_32921_blowup :
    (∀ q : ℕ,
      (32921 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2) ∧
    (∀ q : ℕ,
      (32921 / 32768 : ℝ) ^ q ≤
        ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2) ∧
    Filter.Tendsto
      (fun q : ℕ =>
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2)
      Filter.atTop Filter.atTop := by
  have htrunc : ∀ (q B : ℕ), 7 ≤ B →
      ((1 - (1 / 4 : ℝ) ^ B) ^ 4 +
        (9 / 2048 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) +
        (9 / 32768 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2) ^ q ≤
      ((3 ^ (4 * q) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
    intro q B hB
    -- Step 1: Finite-word collision sum ≤ ∑_z shiftedSyrMeasure (4*q) z ^ 2
    have hcoll_le :
        ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
          (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
            wordProb w₁ * wordProb w₂
          else 0) ≤
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
      have hsq_le : ∀ z : ZMod (3 ^ (4 * q)),
          (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
              (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 ≤
            (shiftedSyrMeasure (4 * q) z) ^ 2 := by
        intro z
        have h1 := shiftedSyrMeasure_ge_wordProb_sum (4 * q) B z
        have hnn : 0 ≤ ∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
            (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w :=
          Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun _ _ => by positivity
        nlinarith [shiftedSyrMeasure_nonneg (4 * q) z]
      have hsum_sq :
          ∑ z : ZMod (3 ^ (4 * q)),
            (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
                (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 =
          ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
            (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
              wordProb w₁ * wordProb w₂
            else 0) := by
        have hfib : ∀ z : ZMod (3 ^ (4 * q)),
            (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
                (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 =
            ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
              (if syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z then
                wordProb w₁ * wordProb w₂
              else 0) := by
          intro z
          rw [sq, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          by_cases h1 : syrWordZMod (4 * q) (wordToList w₁) = z <;>
            by_cases h2 : syrWordZMod (4 * q) (wordToList w₂) = z <;>
            simp [h1, h2]
        simp_rw [hfib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [Finset.sum_eq_single (syrWordZMod (4 * q) (wordToList w₁))]
        · by_cases h12 : syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂)
          · simp [h12]
          · have h21 : syrWordZMod (4 * q) (wordToList w₂) ≠ syrWordZMod (4 * q) (wordToList w₁) :=
              fun h => h12 h.symm
            simp [h12, h21]
        · intro z _ hzne
          have : ¬ (syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z) :=
            fun h => hzne h.1.symm
          simp [this]
        · intro hz; exact absurd (Finset.mem_univ _) hz
      rw [← hsum_sq]
      exact Finset.sum_le_sum fun z _ => hsq_le z
    -- Step 2: Blockwise product over ALL 4-step affine-map collisions!
    let Block := Fin 4 → Fin B
    let Pcoll : Block → Block → Prop :=
      fun b₁ b₂ => ∀ x : ℚ, affineCompose (wordToList b₁) x = affineCompose (wordToList b₂) x
    let eBlock : (Fin q → Block) ≃ (Fin (4 * q) → Fin B) :=
      { toFun := fun W idx =>
          W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩
        invFun := fun w i j =>
          w ⟨4 * i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩
        left_inv := fun W => by
          funext i j
          have hj := j.isLt
          have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
          have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
          simp [hdiv, hmod]
        right_inv := fun w => by
          funext idx
          have hrec : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod idx.val 4
          simp [hrec] }
    have hlist_blocks : ∀ (k : ℕ) (W : Fin k → Block),
        wordToList (fun idx : Fin (4 * k) =>
          W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩) =
        (List.ofFn fun i : Fin k => wordToList (W i)).flatten := by
      intro k
      induction k with
      | zero => intro W; simp [wordToList]
      | succ k ih =>
          intro W
          have hsplit_fl :
              (List.ofFn fun i : Fin (k + 1) => wordToList (W i)).flatten =
                (List.ofFn fun i : Fin k => wordToList (W i.castSucc)).flatten ++
                  wordToList (W (Fin.last k)) := by
            simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
              List.flatten_singleton]
          rw [hsplit_fl, ← ih (fun i => W i.castSucc)]
          refine List.ext_getElem (by simp [wordToList]) fun idx h1 h2 => ?_
          simp only [wordToList] at h1 h2 ⊢
          rw [List.getElem_ofFn]
          by_cases hlt : idx < 4 * k
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hdiv : idx / 4 = k := by simp only [List.length_ofFn] at h1; omega
            have hmod : idx % 4 = idx - 4 * k := by simp only [List.length_ofFn] at h1; omega
            simp [hdiv, hmod, Fin.last]
    have hcomp_coll : ∀ (k : ℕ) (W₁ W₂ : Fin k → Block),
        (∀ i : Fin k, Pcoll (W₁ i) (W₂ i)) →
        ∀ x : ℚ,
          affineCompose (List.ofFn fun i : Fin k => wordToList (W₁ i)).flatten x =
            affineCompose (List.ofFn fun i : Fin k => wordToList (W₂ i)).flatten x := by
      intro k
      induction k with
      | zero => intro _ _ _ x; simp
      | succ k ih =>
          intro W₁ W₂ hgood x
          simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
            List.flatten_singleton]
          rw [affineCompose_append, affineCompose_append,
            ih (fun i => W₁ i.castSucc) (fun i => W₂ i.castSucc) (fun i => hgood i.castSucc) x]
          exact hgood (Fin.last k) _
    have hprob_blocks : ∀ W : Fin q → Block, wordProb (eBlock W) = ∏ i : Fin q, wordProb (W i) := by
      intro W
      unfold wordProb
      let eFin : Fin q × Fin 4 ≃ Fin (4 * q) :=
        { toFun := fun p => ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
          invFun := fun idx =>
            (⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩,
              ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨i, j⟩ => by
            have hj := j.isLt
            apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
          right_inv := fun idx => by
            apply Fin.ext; dsimp only; exact Nat.div_add_mod idx.val 4 }
      rw [← Fintype.prod_equiv eFin _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [eBlock, eFin, Equiv.coe_fn_mk]
      have hj := j.isLt
      have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
      have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
      simp [hdiv, hmod]
    have h1block := shifted_v_ge_zero_rational_collision_four_exact hB
    have hprod_eq :
        (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q =
          ∑ W₁ : Fin q → Block, ∑ W₂ : Fin q → Block,
            (if ∀ i : Fin q, Pcoll (W₁ i) (W₂ i) then wordProb (eBlock W₁) * wordProb (eBlock W₂) else 0) := by
      have hpair_prod :
          (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q =
            ∑ P : Fin q → Block × Block,
              ∏ i : Fin q, (if Pcoll (P i).1 (P i).2 then wordProb (P i).1 * wordProb (P i).2 else 0) := by
        have h1 :
            ∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0) =
              ∑ p : Block × Block, (if Pcoll p.1 p.2 then wordProb p.1 * wordProb p.2 else 0) :=
          (Fintype.sum_prod_type (fun p : Block × Block =>
            if Pcoll p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)).symm
        rw [h1]
        have h2 := Fintype.prod_sum
          (fun (_ : Fin q) (p : Block × Block) =>
            if Pcoll p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)
        simpa [Finset.prod_const] using h2
      rw [hpair_prod]
      let ePair : (Fin q → Block) × (Fin q → Block) ≃ (Fin q → Block × Block) :=
        { toFun := fun W i => (W.1 i, W.2 i)
          invFun := fun P => (fun i => (P i).1, fun i => (P i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv ePair _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun W₁ _ => Finset.sum_congr rfl fun W₂ _ => ?_
      dsimp only [ePair, Equiv.coe_fn_mk]
      by_cases hall : ∀ i : Fin q, Pcoll (W₁ i) (W₂ i)
      · split_ifs
        rw [hprob_blocks, hprob_blocks, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          have hi := hall i; split_ifs; rfl
      · split_ifs
        obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have hzmod_of_rat : ∀ {l₁ l₂ : List ℕ}, syrWordRat l₁ = syrWordRat l₂ →
        syrWordZMod (4 * q) l₁ = syrWordZMod (4 * q) l₂ := by
      intro l₁ l₂ heq
      rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at heq
      have h2₁ : (2 : ℚ) ^ l₁.sum ≠ 0 := by positivity
      have h2₂ : (2 : ℚ) ^ l₂.sum ≠ 0 := by positivity
      have hcrossN : syrWordNum l₁ * 2 ^ l₂.sum = syrWordNum l₂ * 2 ^ l₁.sum := by
        exact_mod_cast (div_eq_div_iff h2₁ h2₂).mp heq
      have hcrossZ : ((syrWordNum l₁ * 2 ^ l₂.sum : ℕ) : ZMod (3 ^ (4 * q))) =
          ((syrWordNum l₂ * 2 ^ l₁.sum : ℕ) : ZMod (3 ^ (4 * q))) := by rw [hcrossN]
      push_cast at hcrossZ
      unfold syrWordZMod
      have hinv : ∀ k : ℕ, (2 : ZMod (3 ^ (4 * q))) ^ k * (inv2ModThreePow (4 * q)) ^ k = 1 := fun k => by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      calc (syrWordNum l₁ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₁.sum
          = (syrWordNum l₁ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₁.sum *
              ((2 : ZMod (3 ^ (4 * q))) ^ l₂.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by
              rw [hinv l₂.sum, mul_one]
        _ = ((syrWordNum l₁ : ZMod (3 ^ (4 * q))) * (2 : ZMod (3 ^ (4 * q))) ^ l₂.sum) *
              (inv2ModThreePow (4 * q) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by ring
        _ = ((syrWordNum l₂ : ZMod (3 ^ (4 * q))) * (2 : ZMod (3 ^ (4 * q))) ^ l₁.sum) *
              (inv2ModThreePow (4 * q) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₂.sum) := by rw [hcrossZ]
        _ = (syrWordNum l₂ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₂.sum *
              ((2 : ZMod (3 ^ (4 * q))) ^ l₁.sum * inv2ModThreePow (4 * q) ^ l₁.sum) := by ring
        _ = (syrWordNum l₂ : ZMod (3 ^ (4 * q))) * inv2ModThreePow (4 * q) ^ l₂.sum := by
              rw [hinv l₁.sum, mul_one]
    have hgood_le_coll :
        (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q ≤
          ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
            (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
              wordProb w₁ * wordProb w₂
            else 0) := by
      rw [hprod_eq, ← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun W₁ _ => ?_
      rw [← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun W₂ _ => ?_
      by_cases hall : ∀ i : Fin q, Pcoll (W₁ i) (W₂ i)
      · have hrat_eq : syrWordRat (wordToList (eBlock W₁)) = syrWordRat (wordToList (eBlock W₂)) := by
          have h1 := affineCompose_eq (wordToList (eBlock W₁)) 0
          have h2 := affineCompose_eq (wordToList (eBlock W₂)) 0
          simp only [mul_zero, zero_div, zero_add] at h1 h2
          rw [← h1, ← h2]
          dsimp only [eBlock, Equiv.coe_fn_mk]
          rw [hlist_blocks q W₁, hlist_blocks q W₂]
          exact hcomp_coll q W₁ W₂ hall 0
        have hz_eq := hzmod_of_rat hrat_eq
        split_ifs
        exact le_rfl
      · split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity)
        · exact le_rfl
    have hmul := mul_le_mul_of_nonneg_left (le_trans hgood_le_coll hcoll_le)
      (by positivity : (0 : ℝ) ≤ ((3 ^ (4 * q) : ℕ) : ℝ))
    have halg :
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          (∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q =
        (((3 ^ 4 : ℕ) : ℝ) *
          ∑ b₁ : Block, ∑ b₂ : Block, (if Pcoll b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_pow]; norm_num
    rw [halg, h1block] at hmul
    exact hmul
  have hl2_clean : ∀ q : ℕ,
      (32921 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) *
          ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
    intro q
    have hpow0 : Filter.Tendsto (fun B : ℕ => (1 / 4 : ℝ) ^ B) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow1 := hpow0.comp (Filter.tendsto_sub_atTop_nat 1)
    have hpow2 := hpow0.comp (Filter.tendsto_sub_atTop_nat 2)
    have hbase : Filter.Tendsto
        (fun B : ℕ =>
          (1 - (1 / 4 : ℝ) ^ B) ^ 4 +
          (9 / 2048 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 1)) * (1 - (1 / 4 : ℝ) ^ (B - 2)) +
          (9 / 32768 : ℝ) * (1 - (1 / 4 : ℝ) ^ (B - 2)) ^ 2)
        Filter.atTop (nhds (32921 / 32768 : ℝ)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).pow 4).add
        (((tendsto_const_nhds (x := (9 / 2048 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2))
      have h2 := h1.add ((tendsto_const_nhds (x := (9 / 32768 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2).pow 2))
      have hnum : (1 - (0 : ℝ)) ^ 4 + 9 / 2048 * (1 - 0) * (1 - 0) + 9 / 32768 * (1 - 0) ^ 2 =
          32921 / 32768 := by norm_num
      simpa only [Function.comp_def, hnum] using h2
    refine le_of_tendsto (hbase.pow q) ?_
    filter_upwards [Filter.eventually_ge_atTop 7] with B hB
    exact htrunc q B hB
  refine ⟨hl2_clean, fun q => ?_, ?_⟩
  · have hpl := dft3_plancherel (4 * q) (fun z => (shiftedSyrMeasure (4 * q) z : ℂ))
    have hnorm_sq : ∑ z : ZMod (3 ^ (4 * q)), ‖(shiftedSyrMeasure (4 * q) z : ℂ)‖ ^ 2 =
        ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq] at hpl
    change (32921 / 32768 : ℝ) ^ q ≤
      ∑ ξ : ZMod (3 ^ (4 * q)), ‖dft3 (4 * q) (fun z => (shiftedSyrMeasure (4 * q) z : ℂ)) ξ‖ ^ 2
    rw [hpl]
    exact hl2_clean q
  · exact Filter.tendsto_atTop_mono hl2_clean
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 32921 / 32768))

/-! ### §3. Universal Exact `d = 2` Trace Factorization & `2`-Step Gram-Trace Wall-1 Barrier -/

/-- Unitary cyclic shift `(shiftVec k g)(t) = g(t + k)` on `ZMod L`. -/
def shiftVec {L : ℕ} (k : ZMod L) (g : ZMod L → ℂ) (t : ZMod L) : ℂ :=
  g (t + k)

/-- Exact `2`-step Hermitian Gram trace `Tr((A_{n+1}^{(p)} T^k A_n^{(p)})^* (A_{n+1}^{(p)} T^k A_n^{(p)}))`
for ANY `p ∈ (0, 1)`, ANY level `n : ℕ`, and ANY unitary intermediate shift `k : ZMod (2 * 3^(n + 1))`. -/
noncomputable def twoStepGramTraceP (p : ℝ) (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))) : ℝ :=
  ∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 2)),
    ‖shellOpP p (n + 1) (shiftVec k (shellOpP p n (deltaMode n a))) t‖ ^ 2

/-- Pure Fourier character `fourierMode M j t = eL M (j * t)` on `ZMod M`. -/
noncomputable def fourierMode (M : ℕ) (j : ZMod M) (t : ZMod M) : ℂ :=
  eL M (j * t)

private theorem dftL_inner (M : ℕ) [NeZero M] (u v : ZMod M → ℂ) :
    (M : ℂ) * ∑ t : ZMod M, star (u t) * v t =
      ∑ k : ZMod M, star (dftL M u k) * dftL M v k := by
  have hexp : ∀ k : ZMod M,
      star (dftL M u k) * dftL M v k =
        ∑ t₁ : ZMod M, ∑ t₂ : ZMod M, star (u t₁) * v t₂ * eL M (k * (t₁ - t₂)) := by
    intro k
    unfold dftL
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [star_mul, Complex.star_def, eL_conj, neg_neg, ← Complex.star_def]
    calc eL M (k * t₁) * star (u t₁) * (v t₂ * eL M (-(k * t₂)))
        = star (u t₁) * v t₂ * (eL M (k * t₁) * eL M (-(k * t₂))) := by ring
      _ = star (u t₁) * v t₂ * eL M (k * (t₁ - t₂)) := by
          rw [← eL_add]; congr 2; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h1 : ∀ t₁ : ZMod M,
      ∑ k : ZMod M, ∑ t₂ : ZMod M, star (u t₁) * v t₂ * eL M (k * (t₁ - t₂)) =
        (M : ℂ) * (star (u t₁) * v t₁) := by
    intro t₁
    rw [Finset.sum_comm]
    have h2 : ∀ t₂ : ZMod M,
        ∑ k : ZMod M, star (u t₁) * v t₂ * eL M (k * (t₁ - t₂)) =
          star (u t₁) * v t₂ * if t₁ - t₂ = 0 then (M : ℂ) else 0 := by
      intro t₂
      rw [← Finset.mul_sum]
      congr 1
      have hcomm : ∀ k : ZMod M, eL M (k * (t₁ - t₂)) = eL M ((t₁ - t₂) * k) := fun k => by
        rw [mul_comm]
      simp_rw [hcomm]
      exact sum_eL_eq M (t₁ - t₂)
    simp_rw [h2]
    rw [Finset.sum_eq_single t₁]
    · simp [mul_comm]
    · intro t₂ _ hne
      have : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  simp_rw [h1, ← Finset.mul_sum]

private theorem dftL_shiftVec (M : ℕ) [NeZero M] (k : ZMod M) (g : ZMod M → ℂ) (j : ZMod M) :
    dftL M (shiftVec k g) j = eL M (j * k) * dftL M g j := by
  unfold dftL shiftVec
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun t => ?_
  dsimp only [Equiv.coe_addRight]
  have hsub : -(j * t) = j * k + -(j * (t + k)) := by ring
  rw [hsub, eL_add]; ring

private theorem shellOpP_linear_comb (p : ℝ) (n : ℕ) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) :
    shellOpP p n (fun x => ∑ i ∈ s, c i * f i x) t =
      ∑ i ∈ s, c i * shellOpP p n (f i) t := by
  unfold shellOpP
  have hdft : ∀ k : ZMod (2 * 3 ^ (n + 1)),
      dftL (2 * 3 ^ (n + 1)) (shellLift n (fun x => ∑ i ∈ s, c i * f i x)) k =
        ∑ i ∈ s, c i * dftL (2 * 3 ^ (n + 1)) (shellLift n (f i)) k := by
    intro k
    unfold dftL shellLift
    have hpt : ∀ u : ZMod (2 * 3 ^ (n + 1)),
        e3 (n + 2) (twoPowMod (n + 1) u) * (∑ i ∈ s, c i * f i (projShell n u)) *
          eL (2 * 3 ^ (n + 1)) (-(k * u)) =
        ∑ i ∈ s, c i * (e3 (n + 2) (twoPowMod (n + 1) u) * f i (projShell n u) *
          eL (2 * 3 ^ (n + 1)) (-(k * u))) := by
      intro u
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  simp_rw [hdft]
  have hterm : ∀ k : ZMod (2 * 3 ^ (n + 1)),
      ((p : ℂ) * (∑ i ∈ s, c i * dftL (2 * 3 ^ (n + 1)) (shellLift n (f i)) k) /
        (eL (2 * 3 ^ (n + 1)) k - ((1 - p : ℝ) : ℂ))) * eL (2 * 3 ^ (n + 1)) (k * t) =
      ∑ i ∈ s, c i * (((p : ℂ) * dftL (2 * 3 ^ (n + 1)) (shellLift n (f i)) k /
        (eL (2 * 3 ^ (n + 1)) k - ((1 - p : ℝ) : ℂ))) * eL (2 * 3 ^ (n + 1)) (k * t)) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; ring

private theorem eL_projShell_mul (n : ℕ) (j : ZMod (2 * 3 ^ n)) (t : ZMod (2 * 3 ^ (n + 1))) :
    eL (2 * 3 ^ n) (j * projShell n t) =
      eL (2 * 3 ^ (n + 1)) (((3 * j.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) * t) := by
  have hM : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ']; ring
  have hproj : projShell n t = ((t.val : ℕ) : ZMod (2 * 3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    exact map_natCast (projShell n) t.val
  have hlhs : j * projShell n t = ((j.val * t.val : ℕ) : ZMod (2 * 3 ^ n)) := by
    rw [hproj]
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    rw [Nat.cast_mul]
  have hrhs : ((3 * j.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) * t =
      ((3 * (j.val * t.val) : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    push_cast; ring
  rw [hlhs, hrhs, eL_natCast, eL_natCast]
  congr 1
  generalize j.val * t.val = k
  rw [hM]
  push_cast
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h2 : (2 : ℂ) * (3 : ℂ) ^ n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num))
  field_simp [h3, h2]

private theorem twoPowMod_val_mod3 (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    (twoPowMod m t).val % 3 = if t.val % 2 = 0 then 1 else 2 := by
  have h1 : twoPowMod m t = ((2 ^ t.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    unfold twoPowMod; push_cast; rfl
  have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
  have hmod : (twoPowMod m t).val % 3 = 2 ^ t.val % 3 := by
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  rw [hmod]
  have hp2 : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        rw [pow_succ]
        split_ifs at ih ⊢ <;> omega
  exact hp2 t.val

/-- Exact bijection of `twoPowMod m` onto the units `{x : ZMod (3^(m+1)) | x.val % 3 ≠ 0}`,
splitting even `t` onto `{x.val % 3 = 1}` and odd `t` onto `{x.val % 3 = 2}`! -/
private theorem sum_twoPowMod_even_and_odd (m : ℕ) (Δ : ZMod (3 ^ (m + 1))) :
    (∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0),
        e3 (m + 1) (twoPowMod m t * Δ)) =
      e3 (m + 1) Δ * ∑ y : ZMod (3 ^ m), e3 m (projThree m Δ * y) ∧
    (∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1),
        e3 (m + 1) (twoPowMod m t * Δ)) =
      e3 (m + 1) (2 * Δ) * ∑ y : ZMod (3 ^ m), e3 m (projThree m Δ * y) := by
  have hcard_ev :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0)).card = 3 ^ m := by
    have hbij : ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0)).card =
        (Finset.univ : Finset (Fin (3 ^ m))).card := by
      refine (Finset.card_bij (fun (k : Fin (3 ^ m)) _ => ((2 * k.val : ℕ) : ZMod (2 * 3 ^ m)))
        ?_ ?_ ?_).symm
      · intro k _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : 2 * k.val < 2 * 3 ^ m := by have := k.isLt; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro k₁ _ k₂ _ heq
        have h1 : 2 * k₁.val < 2 * 3 ^ m := by have := k₁.isLt; omega
        have h2 : 2 * k₂.val < 2 * 3 ^ m := by have := k₂.isLt; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        exact Fin.ext (by omega)
      · intro t ht
        have hm := (Finset.mem_filter.mp ht).2
        have hlt : t.val / 2 < 3 ^ m := by have := ZMod.val_lt t; omega
        refine ⟨⟨t.val / 2, hlt⟩, Finset.mem_univ _, ?_⟩
        have heq : 2 * (t.val / 2) = t.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_od :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1)).card = 3 ^ m := by
    have hbij : ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1)).card =
        (Finset.univ : Finset (Fin (3 ^ m))).card := by
      refine (Finset.card_bij (fun (k : Fin (3 ^ m)) _ => ((2 * k.val + 1 : ℕ) : ZMod (2 * 3 ^ m)))
        ?_ ?_ ?_).symm
      · intro k _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : 2 * k.val + 1 < 2 * 3 ^ m := by have := k.isLt; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro k₁ _ k₂ _ heq
        have h1 : 2 * k₁.val + 1 < 2 * 3 ^ m := by have := k₁.isLt; omega
        have h2 : 2 * k₂.val + 1 < 2 * 3 ^ m := by have := k₂.isLt; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        exact Fin.ext (by omega)
      · intro t ht
        have hm := (Finset.mem_filter.mp ht).2
        have hlt : t.val / 2 < 3 ^ m := by have := ZMod.val_lt t; omega
        refine ⟨⟨t.val / 2, hlt⟩, Finset.mem_univ _, ?_⟩
        have heq : 2 * (t.val / 2) + 1 = t.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_r1 :
      ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1)).card = 3 ^ m := by
    have hbij : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1)).card =
        (Finset.univ : Finset (ZMod (3 ^ m))).card := by
      refine (Finset.card_bij (fun (y : ZMod (3 ^ m)) _ => ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))))
        ?_ ?_ ?_).symm
      · intro y _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
          have := ZMod.val_lt y; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro y₁ _ y₂ _ heq
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have h1 : 3 * y₁.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; omega
        have h2 : 3 * y₂.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, show y₁.val = y₂.val by omega]
      · intro x hx
        have hm := (Finset.mem_filter.mp hx).2
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have hlt : x.val / 3 < 3 ^ m := by have := ZMod.val_lt x; omega
        refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 3 * (x.val / 3) + 1 = x.val by omega, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_univ, ZMod.card]
  have hcard_r2 :
      ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 2)).card = 3 ^ m := by
    have hbij : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 2)).card =
        (Finset.univ : Finset (ZMod (3 ^ m))).card := by
      refine (Finset.card_bij (fun (y : ZMod (3 ^ m)) _ => ((3 * y.val + 2 : ℕ) : ZMod (3 ^ (m + 1))))
        ?_ ?_ ?_).symm
      · intro y _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : 3 * y.val + 2 < 3 ^ (m + 1) := by
          have := ZMod.val_lt y; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro y₁ _ y₂ _ heq
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have h1 : 3 * y₁.val + 2 < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; omega
        have h2 : 3 * y₂.val + 2 < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, show y₁.val = y₂.val by omega]
      · intro x hx
        have hm := (Finset.mem_filter.mp hx).2
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have hlt : x.val / 3 < 3 ^ m := by have := ZMod.val_lt x; omega
        refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 3 * (x.val / 3) + 2 = x.val by omega, ZMod.natCast_zmod_val]
    rw [hbij, Finset.card_univ, ZMod.card]
  have him_ev :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0)).image (twoPowMod m) =
        (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have hm := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [twoPowMod_val_mod3, hm]; rfl
    · rw [Finset.card_image_of_injective _ (twoPowMod_injective m), hcard_ev, hcard_r1]
  have him_od :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1)).image (twoPowMod m) =
        (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 2) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have hm := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : t.val % 2 ≠ 0 := by omega
      simp only [twoPowMod_val_mod3, hne, ↓reduceIte]
    · rw [Finset.card_image_of_injective _ (twoPowMod_injective m), hcard_od, hcard_r2]
  constructor
  · calc ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0),
            e3 (m + 1) (twoPowMod m t * Δ)
        = ∑ x ∈ ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 0)).image (twoPowMod m),
            e3 (m + 1) (x * Δ) :=
          (Finset.sum_image (f := fun x => e3 (m + 1) (x * Δ)) (g := twoPowMod m)
            fun _ _ _ _ h => twoPowMod_injective m h).symm
      _ = ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 1),
            e3 (m + 1) (x * Δ) := by rw [him_ev]
      _ = ∑ y : ZMod (3 ^ m), e3 (m + 1) (((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * Δ) := by
          refine (Finset.sum_bij (fun (y : ZMod (3 ^ m)) _ => ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))))
            ?_ ?_ ?_ ?_).symm
          · intro y _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y; omega
            rw [ZMod.val_natCast_of_lt hlt]; omega
          · intro y₁ _ y₂ _ heq
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have h1 : 3 * y₁.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; omega
            have h2 : 3 * y₂.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; omega
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
            rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, show y₁.val = y₂.val by omega]
          · intro x hx
            have hm := (Finset.mem_filter.mp hx).2
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : x.val / 3 < 3 ^ m := by have := ZMod.val_lt x; omega
            refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt hlt, show 3 * (x.val / 3) + 1 = x.val by omega, ZMod.natCast_zmod_val]
          · intro _ _; rfl
      _ = e3 (m + 1) Δ * ∑ y : ZMod (3 ^ m), e3 m (projThree m Δ * y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          push_cast
          rw [add_mul, one_mul, add_comm ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) * Δ) Δ,
            e3_add,
            show (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) * Δ =
              3 * (Δ * (y.val : ZMod (3 ^ (m + 1)))) by ring,
            e3_three_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]
  · calc ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1),
            e3 (m + 1) (twoPowMod m t * Δ)
        = ∑ x ∈ ((Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter (fun t => t.val % 2 = 1)).image (twoPowMod m),
            e3 (m + 1) (x * Δ) :=
          (Finset.sum_image (f := fun x => e3 (m + 1) (x * Δ)) (g := twoPowMod m)
            fun _ _ _ _ h => twoPowMod_injective m h).symm
      _ = ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => x.val % 3 = 2),
            e3 (m + 1) (x * Δ) := by rw [him_od]
      _ = ∑ y : ZMod (3 ^ m), e3 (m + 1) (((3 * y.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) * Δ) := by
          refine (Finset.sum_bij (fun (y : ZMod (3 ^ m)) _ => ((3 * y.val + 2 : ℕ) : ZMod (3 ^ (m + 1))))
            ?_ ?_ ?_ ?_).symm
          · intro y _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : 3 * y.val + 2 < 3 ^ (m + 1) := by have := ZMod.val_lt y; omega
            rw [ZMod.val_natCast_of_lt hlt]; omega
          · intro y₁ _ y₂ _ heq
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have h1 : 3 * y₁.val + 2 < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; omega
            have h2 : 3 * y₂.val + 2 < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; omega
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
            rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, show y₁.val = y₂.val by omega]
          · intro x hx
            have hm := (Finset.mem_filter.mp hx).2
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : x.val / 3 < 3 ^ m := by have := ZMod.val_lt x; omega
            refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt hlt, show 3 * (x.val / 3) + 2 = x.val by omega, ZMod.natCast_zmod_val]
          · intro _ _; rfl
      _ = e3 (m + 1) (2 * Δ) * ∑ y : ZMod (3 ^ m), e3 m (projThree m Δ * y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          push_cast
          rw [add_mul, add_comm ((3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) * Δ) (2 * Δ),
            e3_add,
            show (3 : ZMod (3 ^ (m + 1))) * (y.val : ZMod (3 ^ (m + 1))) * Δ =
              3 * (Δ * (y.val : ZMod (3 ^ (m + 1)))) by ring,
            e3_three_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]

private theorem sum_e3_eq_zero_of_ne_zero (m : ℕ) {a : ZMod (3 ^ m)} (ha : a ≠ 0) :
    ∑ y : ZMod (3 ^ m), e3 m (a * y) = 0 := by
  have h1 : ∀ y : ZMod (3 ^ m), e3 m (a * y) = eL (3 ^ m) (a * y) := fun y => by
    unfold e3 eL; rfl
  simp_rw [h1]
  rw [sum_eL_eq (3 ^ m) a]
  simp [ha]

private theorem shellOpP_fourier_inner_kernel (p : ℝ) (n : ℕ)
    (j₁ j₂ : ZMod (2 * 3 ^ (n + 1))) :
    let M₂ := 2 * 3 ^ (n + 2)
    let K : ZMod M₂ → ℂ := fun d =>
      ∑ k : ZMod M₂,
        (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) * eL M₂ (-(k * d))
    (M₂ : ℂ) *
      ∑ t : ZMod M₂,
        star (shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁) t) *
          shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂) t =
      ∑ d : ZMod M₂,
        K d * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
          ∑ t₁ : ZMod M₂,
            e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
              eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁) := by
  intro M₂ K
  rw [dftL_inner M₂]
  have hmult : ∀ k : ZMod M₂,
      star (dftL M₂ (shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁)) k) *
        dftL M₂ (shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂)) k =
      (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
        (star (dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁)) k) *
          dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂)) k) := by
    intro k
    rw [dftL_shellOpP, dftL_shellOpP]
    set z : ℂ := eL M₂ k - ((1 - p : ℝ) : ℂ)
    set a : ℂ := dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁)) k
    set b : ℂ := dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂)) k
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change star ((p : ℂ) * a / z) * ((p : ℂ) * b / z) = (((p ^ 2 / ‖z‖ ^ 2 : ℝ) : ℂ)) * (star a * b)
    have hpstar : star (p : ℂ) = (p : ℂ) := Complex.conj_ofReal p
    rw [star_div₀, star_mul, Complex.ofReal_div, Complex.ofReal_pow, ← hzz, div_mul_div_comm,
      div_mul_eq_mul_div, hpstar]
    congr 1; ring
  simp_rw [hmult]
  have hprod_exp : ∀ k : ZMod M₂,
      star (dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁)) k) *
        dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂)) k =
      ∑ t₁ : ZMod M₂, ∑ d : ZMod M₂,
        eL M₂ (-(k * d)) * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
          (e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
            eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁)) := by
    intro k
    unfold dftL shellLift fourierMode
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft t₁) _ _ fun d => ?_).symm
    dsimp only [Equiv.coe_addLeft]
    rw [eL_projShell_mul (n + 1) j₁ t₁, eL_projShell_mul (n + 1) j₂ (t₁ + d)]
    rw [Complex.star_def, map_mul, map_mul, e3_conj, eL_conj, eL_conj, neg_neg]
    have he3 : e3 (n + 3) (-twoPowMod (n + 2) t₁) * e3 (n + 3) (twoPowMod (n + 2) (t₁ + d)) =
        e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) := by
      rw [← e3_add, twoPowMod_add]
      congr 1; ring
    have heL1 : eL M₂ (k * t₁) * eL M₂ (-(k * (t₁ + d))) = eL M₂ (-(k * d)) := by
      rw [← eL_add]; congr 1; ring
    have heL2 : eL M₂ (-(((3 * j₁.val : ℕ) : ZMod M₂) * t₁)) *
        eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * (t₁ + d)) =
        eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
          eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁) := by
      rw [← eL_add, ← eL_add]; congr 1; ring
    symm
    calc e3 (n + 3) (-twoPowMod (n + 2) t₁) * eL M₂ (-(((3 * j₁.val : ℕ) : ZMod M₂) * t₁)) *
          eL M₂ (k * t₁) *
          (e3 (n + 3) (twoPowMod (n + 2) (t₁ + d)) * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * (t₁ + d)) *
            eL M₂ (-(k * (t₁ + d))))
        = (eL M₂ (k * t₁) * eL M₂ (-(k * (t₁ + d)))) *
          (eL M₂ (-(((3 * j₁.val : ℕ) : ZMod M₂) * t₁)) *
            eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * (t₁ + d))) *
          (e3 (n + 3) (-twoPowMod (n + 2) t₁) * e3 (n + 3) (twoPowMod (n + 2) (t₁ + d))) := by ring
      _ = _ := by rw [heL1, heL2, he3]; ring
  have hL :
      ∑ k : ZMod M₂,
        (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
          (star (dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₁)) k) *
            dftL M₂ (shellLift (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j₂)) k) =
      ∑ k : ZMod M₂, ∑ t₁ : ZMod M₂, ∑ d : ZMod M₂,
        (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
          (eL M₂ (-(k * d)) * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
            (e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
              eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hprod_exp k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => by rw [Finset.mul_sum]
  rw [hL, Finset.sum_comm]
  have hswap :
      ∑ t₁ : ZMod M₂, ∑ k : ZMod M₂, ∑ d : ZMod M₂,
        (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
          (eL M₂ (-(k * d)) * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
            (e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
              eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁))) =
      ∑ d : ZMod M₂, K d * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
        ∑ t₁ : ZMod M₂,
          e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
            eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁) := by
    trans ∑ t₁ : ZMod M₂, ∑ d : ZMod M₂,
        K d * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) *
          (e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
            eL M₂ ((((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j₁.val : ℕ) : ZMod M₂)) * t₁))
    · refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [K]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
  exact hswap

/-- **CONSTANT DIAGONAL OF `\widehat{H}_{n+1}^{(p)}` IN THE DFT BASIS (`∀ p ∈ (0, 1), ∀ n, ∀ j`)**:
every pure Fourier mode `χ_j(t) = eL (2·3^(n+1)) (j * t)` has IDENTICAL `shellOpP` energy
`‖A_{n+1}^{(p)} χ_j‖_2^2 = shellOpPGramTrace p (n + 1)`! -/
theorem shellOpP_fourier_char_l2_const (p : ℝ) (n : ℕ)
    (j : ZMod (2 * 3 ^ (n + 1))) :
    ∑ t : ZMod (2 * 3 ^ (n + 2)),
        ‖shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j) t‖ ^ 2 =
      shellOpPGramTrace p (n + 1) := by
  let M₁ := 2 * 3 ^ (n + 1)
  let M₂ := 2 * 3 ^ (n + 2)
  have hconst : ∀ j₁ j₂ : ZMod M₁,
      ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j₁) t‖ ^ 2 =
        ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j₂) t‖ ^ 2 := by
    intro j₁ j₂
    have hC : ∀ j₀ : ZMod M₁,
        (M₂ : ℂ) * ((∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j₀) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ d : ZMod M₂,
          (∑ k : ZMod M₂, (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) * eL M₂ (-(k * d))) *
            (if projShell (n + 1) d = 0 then
              ∑ t₁ : ZMod M₂, e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1))
            else 0) := by
      intro j₀
      have hk := shellOpP_fourier_inner_kernel p n j₀ j₀
      have hnorm : ((∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j₀) t‖ ^ 2 : ℝ) : ℂ) =
          ∑ t : ZMod M₂, star (shellOpP p (n + 1) (fourierMode M₁ j₀) t) *
            shellOpP p (n + 1) (fourierMode M₁ j₀) t := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, hk]
      have heL0 : eL (2 * 3 ^ (n + 2)) 0 = 1 := by unfold eL; simp
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [sub_self, zero_mul, heL0, mul_one]
      by_cases hd : projShell (n + 1) d = 0
      · have he1 : eL M₂ (((3 * j₀.val : ℕ) : ZMod M₂) * d) = 1 := by
          rw [← eL_projShell_mul (n + 1) j₀ d, hd, mul_zero]
          unfold eL; simp
        dsimp only [M₂] at he1 ⊢
        rw [he1, mul_one]; simp only [hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte, mul_zero]
        have hΔ : projThree (n + 2) (twoPowMod (n + 2) d - 1) ≠ 0 := by
          rw [map_sub, map_one, projThree_twoPowMod]
          intro h0
          have h1 : twoPowMod (n + 1) (projShell (n + 1) d) = twoPowMod (n + 1) 0 := by
            have hz : twoPowMod (n + 1) 0 = 1 := by unfold twoPowMod; simp
            rw [hz]; exact sub_eq_zero.mp h0
          exact hd (twoPowMod_injective (n + 1) h1)
        have hev_od := sum_twoPowMod_even_and_odd (n + 2) (twoPowMod (n + 2) d - 1)
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (ZMod M₂)))
          (p := fun t => t.val % 2 = 0)
          (f := fun t => e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1)))).symm
        have hnot : (Finset.univ : Finset (ZMod M₂)).filter (fun t => ¬ t.val % 2 = 0) =
            (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hnot] at hpart
        have hzero : ∑ t₁ : ZMod M₂, e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) = 0 := by
          rw [hpart, hev_od.1, hev_od.2, sum_e3_eq_zero_of_ne_zero (n + 2) hΔ, mul_zero, mul_zero, add_zero]
        rw [hzero, mul_zero]
    have hM₂ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hEq := (hC j₁).trans (hC j₂).symm
    exact Complex.ofReal_injective (mul_left_cancel₀ hM₂ne hEq)
  -- Average over all `j' : ZMod M₁` using Parseval on the columns `s ↦ shellOpP p (n + 1) (deltaMode (n + 1) s) t`!
  have havg :
      ∑ j' : ZMod M₁, ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j') t‖ ^ 2 =
        (M₁ : ℝ) * shellOpPGramTrace p (n + 1) := by
    have hexp_f : ∀ (j' : ZMod M₁) (t : ZMod M₂),
        shellOpP p (n + 1) (fourierMode M₁ j') t =
          dftL M₁ (fun a => shellOpP p (n + 1) (deltaMode (n + 1) a) t) (-j') := by
      intro j' t
      have hdecomp : fourierMode M₁ j' = fun x => ∑ a : ZMod M₁, eL M₁ (j' * a) * deltaMode (n + 1) a x := by
        funext x
        rw [Finset.sum_eq_single x]
        · simp [fourierMode, deltaMode]
        · intro a _ hne; simp [deltaMode, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hdecomp, shellOpP_linear_comb]
      unfold dftL
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [neg_mul, neg_neg, mul_comm]
    simp_rw [hexp_f]
    rw [Finset.sum_comm]
    have hpl_t : ∀ t : ZMod M₂,
        ∑ j' : ZMod M₁, ‖dftL M₁ (fun a => shellOpP p (n + 1) (deltaMode (n + 1) a) t) (-j')‖ ^ 2 =
          (M₁ : ℝ) * ∑ a : ZMod M₁, ‖shellOpP p (n + 1) (deltaMode (n + 1) a) t‖ ^ 2 := by
      intro t
      refine (Fintype.sum_equiv (Equiv.neg (ZMod M₁))
        (fun j' => ‖dftL M₁ (fun a => shellOpP p (n + 1) (deltaMode (n + 1) a) t) (-j')‖ ^ 2)
        (fun j' => ‖dftL M₁ (fun a => shellOpP p (n + 1) (deltaMode (n + 1) a) t) j'‖ ^ 2)
        (fun _ => rfl)).trans (dftL_plancherel M₁ _)
    simp_rw [hpl_t, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    rfl
  have hsum_const :
      ∑ j' : ZMod M₁, ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j') t‖ ^ 2 =
        (M₁ : ℝ) * ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j) t‖ ^ 2 := by
    have heq : ∀ j' : ZMod M₁,
        ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j') t‖ ^ 2 =
          ∑ t : ZMod M₂, ‖shellOpP p (n + 1) (fourierMode M₁ j) t‖ ^ 2 := fun j' => hconst j' j
    simp_rw [heq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hM₁ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ hM₁ne (hsum_const.symm.trans havg)

/-- **EXACT VANISHING OF THE HALF-SHIFT DIAGONAL OF `\widehat{H}_{n+1}^{(p)}` (`∀ p ∈ (0, 1), ∀ n, ∀ j`)**:
`⟨A_{n+1}^{(p)} χ_j, A_{n+1}^{(p)} χ_{j + 3^(n+1)}⟩ = 0` IDENTICALLY! -/
theorem shellOpP_fourier_char_half_shift_orth (p : ℝ) (n : ℕ)
    (j : ZMod (2 * 3 ^ (n + 1))) :
    ∑ t : ZMod (2 * 3 ^ (n + 2)),
        star (shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) j) t) *
          shellOpP p (n + 1) (fourierMode (2 * 3 ^ (n + 1)) (j + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))))) t = 0 := by
  let M₁ := 2 * 3 ^ (n + 1)
  let M₂ := 2 * 3 ^ (n + 2)
  let j₂ : ZMod M₁ := j + ((3 ^ (n + 1) : ℕ) : ZMod M₁)
  let K : ZMod M₂ → ℂ := fun d =>
    ∑ k : ZMod M₂,
      (((p ^ 2 / ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) * eL M₂ (-(k * d))
  have hK_even : ∀ d : ZMod M₂, K (-d) = K d := by
    intro d
    dsimp only [K]
    refine Fintype.sum_equiv (Equiv.neg (ZMod M₂)) _ _ fun k => ?_
    change _ = (((p ^ 2 / ‖eL M₂ (-k) - ((1 - p : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) * eL M₂ (-((-k) * d))
    have hnorm : ‖eL M₂ (-k) - ((1 - p : ℝ) : ℂ)‖ = ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ := by
      calc ‖eL M₂ (-k) - ((1 - p : ℝ) : ℂ)‖
          = ‖(starRingEnd ℂ) (eL M₂ k - ((1 - p : ℝ) : ℂ))‖ := by
            rw [map_sub, eL_conj, Complex.conj_ofReal]
        _ = ‖eL M₂ k - ((1 - p : ℝ) : ℂ)‖ := Complex.norm_conj _
    rw [hnorm]
    congr 2; ring
  have hdiff_half : ((3 * j₂.val : ℕ) : ZMod M₂) - ((3 * j.val : ℕ) : ZMod M₂) =
      ((3 ^ (n + 2) : ℕ) : ZMod M₂) := by
    have hsub : (3 * j₂.val : ℤ) - (3 * j.val : ℤ) ≡ (3 ^ (n + 2) : ℤ) [ZMOD (M₂ : ℤ)] := by
      have hj2 : (j₂.val : ℤ) ≡ (j.val : ℤ) + (3 ^ (n + 1) : ℤ) [ZMOD (M₁ : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast [j₂]; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      obtain ⟨q, hq⟩ := Int.ModEq.dvd hj2.symm
      refine Int.modEq_iff_dvd.mpr ⟨-q, ?_⟩
      have hM : (M₂ : ℤ) = 3 * (M₁ : ℤ) := by dsimp only [M₁, M₂]; push_cast; rw [pow_succ']; ring
      have hp3 : (3 ^ (n + 2) : ℤ) = 3 * (3 ^ (n + 1) : ℤ) := by rw [pow_succ']
      rw [hM, hp3]; linarith
    have := (ZMod.intCast_eq_intCast_iff _ _ M₂).mpr hsub
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow] using this
  have hsign : ∀ t₁ : ZMod M₂,
      eL M₂ (((3 ^ (n + 2) : ℕ) : ZMod M₂) * t₁) = if t₁.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ) := by
    intro t₁
    have hlhs : ((3 ^ (n + 2) : ℕ) : ZMod M₂) * t₁ = ((3 ^ (n + 2) * t₁.val : ℕ) : ZMod M₂) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t₁]
      push_cast; rfl
    rw [hlhs, eL_natCast]
    have hexp : 2 * ↑Real.pi * Complex.I * ((3 ^ (n + 2) * t₁.val : ℕ) : ℂ) / ((M₂ : ℕ) : ℂ) =
        (t₁.val : ℂ) * (↑Real.pi * Complex.I) := by
      dsimp only [M₂]; push_cast
      have h3ne : (3 : ℂ) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) (by norm_num)
      field_simp [h3ne]
    rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    by_cases hpar : t₁.val % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have : Even t₁.val := Nat.even_iff.mpr hpar
      exact this.neg_one_pow
    · simp only [hpar, ↓reduceIte]
      have : Odd t₁.val := Nat.odd_iff.mpr (by omega)
      exact this.neg_one_pow
  -- Compute the inner sum `S_-(d)` and show `S_-(d) = 0` for `projShell (n+1) d ≠ 0` and `S_-(-d) = -S_-(d)` for `projShell (n+1) d = 0`!
  let Sminus : ZMod M₂ → ℂ := fun d =>
    ∑ t₁ : ZMod M₂,
      e3 (n + 3) (twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1)) *
        (if t₁.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ))
  have hS_zero : ∀ d : ZMod M₂, projShell (n + 1) d ≠ 0 → Sminus d = 0 := by
    intro d hd
    have hΔ : projThree (n + 2) (twoPowMod (n + 2) d - 1) ≠ 0 := by
      rw [map_sub, map_one, projThree_twoPowMod]
      intro h0
      have h1 : twoPowMod (n + 1) (projShell (n + 1) d) = twoPowMod (n + 1) 0 := by
        have hz : twoPowMod (n + 1) 0 = 1 := by unfold twoPowMod; simp
        rw [hz]; exact sub_eq_zero.mp h0
      exact hd (twoPowMod_injective (n + 1) h1)
    have hev_od := sum_twoPowMod_even_and_odd (n + 2) (twoPowMod (n + 2) d - 1)
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (ZMod M₂)))
      (p := fun t => t.val % 2 = 0)
      (f := fun t => e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1)) *
        (if t.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ)))).symm
    have hnot : (Finset.univ : Finset (ZMod M₂)).filter (fun t => ¬ t.val % 2 = 0) =
        (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hnot] at hpart
    dsimp only [Sminus]
    rw [hpart]
    have hA : ∑ t ∈ (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 0),
        e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1)) *
          (if t.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) = 0 := by
      trans ∑ t ∈ (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 0),
          e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1))
      · refine Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      · rw [hev_od.1, sum_e3_eq_zero_of_ne_zero (n + 2) hΔ, mul_zero]
    have hB : ∑ t ∈ (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 1),
        e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1)) *
          (if t.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) = 0 := by
      trans - ∑ t ∈ (Finset.univ : Finset (ZMod M₂)).filter (fun t => t.val % 2 = 1),
          e3 (n + 3) (twoPowMod (n + 2) t * (twoPowMod (n + 2) d - 1))
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht => by
          have hm := (Finset.mem_filter.mp ht).2
          have hne : t.val % 2 ≠ 0 := by omega
          simp [hne]
      · rw [hev_od.2, sum_e3_eq_zero_of_ne_zero (n + 2) hΔ, mul_zero, neg_zero]
    rw [hA, hB, add_zero]
  have hS_odd : ∀ d : ZMod M₂, projShell (n + 1) d = 0 → Sminus (-d) = - Sminus d := by
    intro d hd
    have hdeven : d.val % 2 = 0 := by
      have hdv : M₁ ∣ d.val := by
        have h1 : ((d.val : ℕ) : ZMod M₁) = 0 := by
          have hp : projShell (n + 1) d = ((d.val : ℕ) : ZMod M₁) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val d]
            exact map_natCast (projShell (n + 1)) d.val
          rwa [hp] at hd
        exact (ZMod.natCast_eq_zero_iff d.val M₁).mp h1
      have h2m : 2 ∣ M₁ := ⟨3 ^ (n + 1), rfl⟩
      have := dvd_trans h2m hdv
      omega
    have hhalf_odd : (3 ^ (n + 2)) % 2 = 1 := by
      have h : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      exact h (n + 2)
    let shift : ZMod M₂ := d - ((3 ^ (n + 2) : ℕ) : ZMod M₂)
    have hshift_odd : shift.val % 2 = 1 := by
      have h2dvd : 2 ∣ M₂ := ⟨3 ^ (n + 2), rfl⟩
      have hmod : (shift + ((3 ^ (n + 2) : ℕ) : ZMod M₂)).val % 2 = d.val % 2 := by
        dsimp only [shift]; rw [sub_add_cancel]
      have hadd : (shift + ((3 ^ (n + 2) : ℕ) : ZMod M₂)).val % 2 =
          (shift.val + 3 ^ (n + 2)) % 2 := by
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h2dvd]
        have hlt : 3 ^ (n + 2) < M₂ := by
          dsimp only [M₂]
          have : 0 < 3 ^ (n + 2) := by positivity
          omega
        rw [ZMod.val_natCast_of_lt hlt]
      omega
    dsimp only [Sminus]
    rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Equiv.addRight shift) _ _ fun t₁ => ?_).symm
    dsimp only [Equiv.coe_addRight]
    have hpar_flip : (t₁ + shift).val % 2 ≠ t₁.val % 2 := by
      have h2dvd : 2 ∣ M₂ := ⟨3 ^ (n + 2), rfl⟩
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h2dvd]
      omega
    have hsign_flip : (if (t₁ + shift).val % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) =
        - (if t₁.val % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) := by
      by_cases ht : t₁.val % 2 = 0
      · have : (t₁ + shift).val % 2 ≠ 0 := by omega
        simp [ht, this]
      · have : (t₁ + shift).val % 2 = 0 := by omega
        simp [ht, this]
    have htwo : twoPowMod (n + 2) (t₁ + shift) * (twoPowMod (n + 2) (-d) - 1) =
        twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1) := by
      have hneg1 : twoPowMod (n + 2) (((3 ^ (n + 2) : ℕ) : ZMod M₂)) = -1 := by
        rw [twoPowMod_natCast]
        exact two_pow_three_pow_eq_neg_one (n + 2)
      have hinv_d : twoPowMod (n + 2) d * twoPowMod (n + 2) (-d) = 1 := by
        rw [← twoPowMod_add, add_neg_cancel]
        unfold twoPowMod; simp
      have hhalf_neg : twoPowMod (n + 2) (-((3 ^ (n + 2) : ℕ) : ZMod M₂)) = -1 := by
        have h2h : ((3 ^ (n + 2) : ℕ) : ZMod M₂) + ((3 ^ (n + 2) : ℕ) : ZMod M₂) = 0 := by
          rw [← Nat.cast_add, show 3 ^ (n + 2) + 3 ^ (n + 2) = M₂ by dsimp only [M₂]; ring,
            ZMod.natCast_self]
        have heq : -((3 ^ (n + 2) : ℕ) : ZMod M₂) = ((3 ^ (n + 2) : ℕ) : ZMod M₂) :=
          neg_eq_of_add_eq_zero_right h2h
        rw [heq, hneg1]
      dsimp only [shift]
      rw [sub_eq_add_neg, twoPowMod_add, twoPowMod_add, hhalf_neg]
      calc twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d * (-1)) * (twoPowMod (n + 2) (-d) - 1)
          = twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - twoPowMod (n + 2) d * twoPowMod (n + 2) (-d)) := by
            ring
        _ = twoPowMod (n + 2) t₁ * (twoPowMod (n + 2) d - 1) := by rw [hinv_d]
    rw [htwo, hsign_flip]; ring
  -- Combine via `shellOpP_fourier_inner_kernel` and `I = -I => I = 0`!
  have hk := shellOpP_fourier_inner_kernel p n j j₂
  have hM₂ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hI_eq :
      (M₂ : ℂ) * ∑ t : ZMod M₂,
          star (shellOpP p (n + 1) (fourierMode M₁ j) t) *
            shellOpP p (n + 1) (fourierMode M₁ j₂) t =
        ∑ d : ZMod M₂, if projShell (n + 1) d = 0 then K d * Sminus d else 0 := by
    rw [hk]
    dsimp only [M₁, M₂] at hdiff_half hsign ⊢
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [hdiff_half, hsign]
    by_cases hd : projShell (n + 1) d = 0
    · have he1 : eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) = 1 := by
        rw [← eL_projShell_mul (n + 1) j₂ d, hd, mul_zero]
        unfold eL; simp
      dsimp only [M₂] at he1
      rw [he1, mul_one]
      change K d * Sminus d = if projShell (n + 1) d = 0 then K d * Sminus d else 0
      simp only [hd, ↓reduceIte]
    · change K d * eL M₂ (((3 * j₂.val : ℕ) : ZMod M₂) * d) * Sminus d =
        if projShell (n + 1) d = 0 then K d * Sminus d else 0
      simp only [hd, ↓reduceIte]; rw [hS_zero d hd, mul_zero]
  have hself_neg :
      (∑ d : ZMod M₂, if projShell (n + 1) d = 0 then K d * Sminus d else 0) =
        - (∑ d : ZMod M₂, if projShell (n + 1) d = 0 then K d * Sminus d else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod M₂)) _ _ fun d => ?_
    change (if projShell (n + 1) d = 0 then K d * Sminus d else 0) =
      - (if projShell (n + 1) (-d) = 0 then K (-d) * Sminus (-d) else 0)
    have hp_iff : projShell (n + 1) (-d) = 0 ↔ projShell (n + 1) d = 0 := by
      rw [map_neg, neg_eq_zero]
    by_cases hd : projShell (n + 1) d = 0
    · have hd' : projShell (n + 1) (-d) = 0 := hp_iff.mpr hd
      simp only [hd', hd, ↓reduceIte]; rw [hK_even d, hS_odd d hd]; ring
    · have hd' : projShell (n + 1) (-d) ≠ 0 := fun h => hd (hp_iff.mp h)
      simp only [hd', hd, ↓reduceIte, neg_zero]
  have hsum_zero : (∑ d : ZMod M₂, if projShell (n + 1) d = 0 then K d * Sminus d else 0) = 0 := by
    have h2 : (2 : ℂ) * (∑ d : ZMod M₂, if projShell (n + 1) d = 0 then K d * Sminus d else 0) = 0 := by
      linear_combination hself_neg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsum_zero] at hI_eq
  exact (mul_eq_zero.mp hI_eq).resolve_left hM₂ne

/-- **EXACT `2`-DIAGONAL SUPPORT OF `\widehat{K}_n = \widehat{A_n^{(p)} A_n^{(p)*}}` (`4 ≡ 1 mod 3`!)**:
whenever `j₂ ≠ j₁` AND `j₂ ≠ j₁ + 3^(n + 1)` in `ZMod (2 * 3^(n + 1))`,
`∑_a star (dftL (A_n^{(p)} δ_a) j₁) * dftL (A_n^{(p)} δ_a) j₂ = 0` IDENTICALLY! -/
theorem shellOpP_cogram_dft_two_diagonal (p : ℝ) (n : ℕ)
    {j₁ j₂ : ZMod (2 * 3 ^ (n + 1))}
    (hne1 : j₂ ≠ j₁)
    (hne2 : j₂ ≠ j₁ + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) :
    ∑ a : ZMod (2 * 3 ^ n),
        star (dftL (2 * 3 ^ (n + 1)) (shellOpP p n (deltaMode n a)) j₁) *
          dftL (2 * 3 ^ (n + 1)) (shellOpP p n (deltaMode n a)) j₂ = 0 := by
  let M₀ := 2 * 3 ^ n
  let M₁ := 2 * 3 ^ (n + 1)
  have hfactor : ∀ a : ZMod M₀,
      star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) *
        dftL M₁ (shellOpP p n (deltaMode n a)) j₂ =
      (star ((p : ℂ) / (eL M₁ j₁ - ((1 - p : ℝ) : ℂ))) *
        ((p : ℂ) / (eL M₁ j₂ - ((1 - p : ℝ) : ℂ)))) *
      (star (dftL M₁ (shellLift n (deltaMode n a)) j₁) *
        dftL M₁ (shellLift n (deltaMode n a)) j₂) := by
    intro a
    dsimp only [M₁]
    rw [dftL_shellOpP, dftL_shellOpP, star_div₀, star_mul, star_div₀]
    ring
  dsimp only [M₀, M₁] at hfactor ⊢
  simp_rw [hfactor, ← Finset.mul_sum]
  suffices hcore :
      ∑ a : ZMod M₀,
          star (dftL M₁ (shellLift n (deltaMode n a)) j₁) *
            dftL M₁ (shellLift n (deltaMode n a)) j₂ = 0 by
    rw [hcore, mul_zero]
  -- Expand `dftL` and collapse the sum over `a` into `projShell n t₁ = projShell n t₂` (`t₂ = t₁ + c * M₀`)!
  have hterm : ∀ a : ZMod M₀,
      star (dftL M₁ (shellLift n (deltaMode n a)) j₁) *
        dftL M₁ (shellLift n (deltaMode n a)) j₂ =
      ∑ t₁ : ZMod M₁, ∑ t₂ : ZMod M₁,
        if projShell n t₁ = a ∧ projShell n t₂ = a then
          e3 (n + 2) (twoPowMod (n + 1) t₂ - twoPowMod (n + 1) t₁) *
            eL M₁ (j₁ * t₁ - j₂ * t₂)
        else 0 := by
    intro a
    unfold dftL shellLift deltaMode
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    by_cases h1 : projShell n t₁ = a <;> by_cases h2 : projShell n t₂ = a
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one, Complex.star_def, map_mul, e3_conj, eL_conj, neg_neg]
      have he3 : e3 (n + 2) (-twoPowMod (n + 1) t₁) * e3 (n + 2) (twoPowMod (n + 1) t₂) =
          e3 (n + 2) (twoPowMod (n + 1) t₂ - twoPowMod (n + 1) t₁) := by
        rw [← e3_add]; congr 1; ring
      have heL : eL M₁ (j₁ * t₁) * eL M₁ (-(j₂ * t₂)) = eL M₁ (j₁ * t₁ - j₂ * t₂) := by
        rw [← eL_add]; congr 1; ring
      calc e3 (n + 2) (-twoPowMod (n + 1) t₁) * eL M₁ (j₁ * t₁) *
            (e3 (n + 2) (twoPowMod (n + 1) t₂) * eL M₁ (-(j₂ * t₂)))
          = (e3 (n + 2) (-twoPowMod (n + 1) t₁) * e3 (n + 2) (twoPowMod (n + 1) t₂)) *
            (eL M₁ (j₁ * t₁) * eL M₁ (-(j₂ * t₂))) := by ring
        _ = _ := by rw [he3, heL]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcollapse :
      ∑ t₁ : ZMod M₁, ∑ a : ZMod M₀, ∑ t₂ : ZMod M₁,
          (if projShell n t₁ = a ∧ projShell n t₂ = a then
            e3 (n + 2) (twoPowMod (n + 1) t₂ - twoPowMod (n + 1) t₁) *
              eL M₁ (j₁ * t₁ - j₂ * t₂)
          else 0) =
      ∑ c : Fin 3, eL M₁ (-(j₂ * ((c.val * M₀ : ℕ) : ZMod M₁))) *
        ∑ t₁ : ZMod M₁,
          e3 (n + 2) (twoPowMod (n + 1) t₁ * (twoPowMod (n + 1) ((c.val * M₀ : ℕ) : ZMod M₁) - 1)) *
            eL M₁ ((j₁ - j₂) * t₁) := by
    have h1 : ∀ t₁ : ZMod M₁,
        ∑ a : ZMod M₀, ∑ t₂ : ZMod M₁,
            (if projShell n t₁ = a ∧ projShell n t₂ = a then
              e3 (n + 2) (twoPowMod (n + 1) t₂ - twoPowMod (n + 1) t₁) *
                eL M₁ (j₁ * t₁ - j₂ * t₂)
            else 0) =
          ∑ c : Fin 3,
            eL M₁ (-(j₂ * ((c.val * M₀ : ℕ) : ZMod M₁))) *
              (e3 (n + 2) (twoPowMod (n + 1) t₁ * (twoPowMod (n + 1) ((c.val * M₀ : ℕ) : ZMod M₁) - 1)) *
                eL M₁ ((j₁ - j₂) * t₁)) := by
      intro t₁
      rw [Finset.sum_eq_single (projShell n t₁)]
      · simp only [true_and]
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun (c : Fin 3) _ => t₁ + ((c.val * M₀ : ℕ) : ZMod M₁))
          ?_ ?_ ?_ ?_).symm
        · intro c _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
        · intro c₁ _ c₂ _ heq
          have hsub : ((c₁.val * M₀ : ℕ) : ZMod M₁) = ((c₂.val * M₀ : ℕ) : ZMod M₁) :=
            add_left_cancel heq
          have hM : M₁ = 3 * M₀ := by dsimp only [M₀, M₁]; rw [pow_succ']; ring
          have hM0pos : 0 < M₀ := by dsimp only [M₀]; positivity
          have h1lt : c₁.val * M₀ < M₁ := by have := c₁.isLt; rw [hM]; nlinarith
          have h2lt : c₂.val * M₀ < M₁ := by have := c₂.isLt; rw [hM]; nlinarith
          have hv := congrArg ZMod.val hsub
          rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM0pos hv)
        · intro t₂ ht₂
          have hp := (Finset.mem_filter.mp ht₂).2
          have hdiff0 : projShell n (t₂ - t₁) = 0 := by rw [map_sub, hp, sub_self]
          have hdvd : M₀ ∣ (t₂ - t₁).val := by
            have hcast : (((t₂ - t₁).val : ℕ) : ZMod M₀) = 0 := by
              have : projShell n (t₂ - t₁) = (((t₂ - t₁).val : ℕ) : ZMod M₀) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val (t₂ - t₁)]
                exact map_natCast (projShell n) (t₂ - t₁).val
              rwa [this] at hdiff0
            exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
          obtain ⟨q, hq⟩ := hdvd
          have hM : M₁ = 3 * M₀ := by dsimp only [M₀, M₁]; rw [pow_succ']; ring
          have hqlt : q < 3 := by
            have hlt := ZMod.val_lt (t₂ - t₁)
            have hM0pos : 0 < M₀ := by dsimp only [M₀]; positivity
            rw [hq, hM] at hlt
            nlinarith
          refine ⟨⟨q, hqlt⟩, Finset.mem_univ _, ?_⟩
          have hcast : ((q * M₀ : ℕ) : ZMod M₁) = t₂ - t₁ := by
            rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
          rw [hcast, add_sub_cancel]
        · intro c _
          rw [twoPowMod_add]
          have h1' : twoPowMod (n + 1) t₁ * twoPowMod (n + 1) ((c.val * M₀ : ℕ) : ZMod M₁) -
              twoPowMod (n + 1) t₁ =
              twoPowMod (n + 1) t₁ * (twoPowMod (n + 1) ((c.val * M₀ : ℕ) : ZMod M₁) - 1) := by ring
          have h2' : eL M₁ (j₁ * t₁ - j₂ * (t₁ + ((c.val * M₀ : ℕ) : ZMod M₁))) =
              eL M₁ (-(j₂ * ((c.val * M₀ : ℕ) : ZMod M₁))) * eL M₁ ((j₁ - j₂) * t₁) := by
            rw [← eL_add]; congr 1; ring
          rw [h1', h2']; ring
      · intro a _ hne
        exact Finset.sum_eq_zero fun t₂ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum]
  rw [hcollapse]
  -- Now prove each inner sum over `t₁` vanishes by `t₁ ↦ t₁ + 2` (since `4 ≡ 1 mod 3` fixes `Δ`)!
  have h2ne : (2 : ZMod M₁) * (j₁ - j₂) ≠ 0 := by
    intro h0
    have hdvd : M₁ ∣ 2 * (j₁ - j₂).val := by
      have : ((2 * (j₁ - j₂).val : ℕ) : ZMod M₁) = 0 := by
        push_cast; rwa [ZMod.natCast_zmod_val]
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h3dvd : 3 ^ (n + 1) ∣ (j₁ - j₂).val := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have h2 : 2 * (j₁ - j₂).val = 2 * (3 ^ (n + 1) * q) := by
        dsimp only [M₁] at hq; rw [hq]; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
    obtain ⟨q, hq⟩ := h3dvd
    have hlt : (j₁ - j₂).val < 2 * 3 ^ (n + 1) := ZMod.val_lt (j₁ - j₂)
    have hq_cases : q = 0 ∨ q = 1 := by
      have hpos : 0 < 3 ^ (n + 1) := by positivity
      rw [hq] at hlt
      have hlt2 : q < 2 := by nlinarith
      omega
    rcases hq_cases with rfl | rfl
    · have hsub0 : j₁ - j₂ = 0 := by
        rw [← ZMod.natCast_zmod_val (j₁ - j₂), hq]; simp
      exact hne1 (sub_eq_zero.mp hsub0).symm
    · have hsub1 : j₁ - j₂ = ((3 ^ (n + 1) : ℕ) : ZMod M₁) := by
        rw [← ZMod.natCast_zmod_val (j₁ - j₂), hq, mul_one]
      have h2half : ((3 ^ (n + 1) : ℕ) : ZMod M₁) + ((3 ^ (n + 1) : ℕ) : ZMod M₁) = 0 := by
        rw [← Nat.cast_add, show 3 ^ (n + 1) + 3 ^ (n + 1) = M₁ by dsimp only [M₁]; ring,
          ZMod.natCast_self]
      have hj2_eq : j₂ = j₁ + ((3 ^ (n + 1) : ℕ) : ZMod M₁) := by
        linear_combination -h2half - hsub1
      exact hne2 hj2_eq
  have heL_ne1 : eL M₁ (2 * (j₁ - j₂)) ≠ 1 := eL_ne_one_of_ne_zero h2ne
  refine Finset.sum_eq_zero fun c _ => ?_
  set Δ : ZMod (3 ^ (n + 2)) := twoPowMod (n + 1) ((c.val * M₀ : ℕ) : ZMod M₁) - 1
  have hΔ4 : (4 : ZMod (3 ^ (n + 2))) * Δ = Δ := by
    have hproj0 : projThree (n + 1) Δ = 0 := by
      dsimp only [Δ]
      rw [map_sub, map_one, projThree_twoPowMod, map_natCast, Nat.cast_mul, ZMod.natCast_self,
        mul_zero]
      have : twoPowMod n 0 = 1 := by unfold twoPowMod; simp
      rw [this, sub_self]
    have hdvd : 3 ^ (n + 1) ∣ Δ.val := by
      have h1 : ((Δ.val : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
        have hp : projThree (n + 1) Δ = ((Δ.val : ℕ) : ZMod (3 ^ (n + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val Δ]
          exact map_natCast (projThree (n + 1)) Δ.val
        rwa [hp] at hproj0
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    obtain ⟨q, hq⟩ := hdvd
    have h3Δ : (3 : ZMod (3 ^ (n + 2))) * Δ = 0 := by
      rw [← ZMod.natCast_zmod_val Δ, hq]
      have hcast : (3 : ZMod (3 ^ (n + 2))) * ((3 ^ (n + 1) * q : ℕ) : ZMod (3 ^ (n + 2))) =
          ((3 ^ (n + 2) * q : ℕ) : ZMod (3 ^ (n + 2))) := by
        push_cast; rw [pow_succ' (3 : ZMod (3 ^ (n + 2))) (n + 1)]; ring
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc (4 : ZMod (3 ^ (n + 2))) * Δ = (3 : ZMod (3 ^ (n + 2))) * Δ + Δ := by ring
      _ = Δ := by rw [h3Δ, zero_add]
  set I : ℂ := ∑ t₁ : ZMod M₁, e3 (n + 2) (twoPowMod (n + 1) t₁ * Δ) * eL M₁ ((j₁ - j₂) * t₁)
  have hI_shift : I = eL M₁ (2 * (j₁ - j₂)) * I := by
    dsimp only [I]
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (2 : ZMod M₁)) _ _ fun t₁ => ?_).symm
    dsimp only [Equiv.coe_addRight]
    have h2two : twoPowMod (n + 1) (t₁ + 2) * Δ = twoPowMod (n + 1) t₁ * Δ := by
      rw [twoPowMod_add]
      have h2v : twoPowMod (n + 1) 2 = 4 := by
        have h : (2 : ZMod M₁) = ((2 : ℕ) : ZMod M₁) := rfl
        rw [h, twoPowMod_natCast]; norm_num
      rw [h2v, mul_assoc, hΔ4]
    have h2eL : eL M₁ ((j₁ - j₂) * (t₁ + 2)) = eL M₁ (2 * (j₁ - j₂)) * eL M₁ ((j₁ - j₂) * t₁) := by
      rw [← eL_add]; congr 1; ring
    rw [h2two, h2eL]; ring
  have hI0 : I = 0 := by
    have hmul : (1 - eL M₁ (2 * (j₁ - j₂))) * I = 0 := by linear_combination hI_shift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr heL_ne1.symm)
  rw [hI0, mul_zero]

/-- **UNIVERSAL EXACT `d = 2` TRACE FACTORIZATION & SHIFT-INVARIANCE THEOREM (`∀ p ∈ (0, 1), ∀ n : ℕ, ∀ shift k`)**:
for EVERY `p ∈ (0, 1)`, EVERY level `n : ℕ`, and EVERY intermediate unitary shift `k : ZMod (2 * 3^(n + 1))`:
`twoStepGramTraceP p n k = shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) / (2 * 3^(n + 1))`! -/
theorem twoStepGramTraceP_exact_factorization (p : ℝ) (n : ℕ)
    (k : ZMod (2 * 3 ^ (n + 1))) :
    twoStepGramTraceP p n k =
      shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ) := by
  let M₀ := 2 * 3 ^ n
  let M₁ := 2 * 3 ^ (n + 1)
  let M₂ := 2 * 3 ^ (n + 2)
  have hM₁pos : (0 : ℝ) < (M₁ : ℝ) := by dsimp only [M₁]; positivity
  have hM₁ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [M₁]; positivity)
  -- Expand each `g_a := shiftVec k (shellOpP p n (deltaMode n a))` in its `dftL` basis `fourierMode M₁ j`!
  have hcol : ∀ a : ZMod M₀,
      ((M₁ : ℂ) ^ 2) *
        ((∑ t : ZMod M₂, ‖shellOpP p (n + 1) (shiftVec k (shellOpP p n (deltaMode n a))) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j₁ : ZMod M₁, ∑ j₂ : ZMod M₁,
        (star (dftL M₁ (shiftVec k (shellOpP p n (deltaMode n a))) j₁) *
          dftL M₁ (shiftVec k (shellOpP p n (deltaMode n a))) j₂) *
        (∑ t : ZMod M₂,
          star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
            shellOpP p (n + 1) (fourierMode M₁ j₂) t) := by
    intro a
    set g : ZMod M₁ → ℂ := shiftVec k (shellOpP p n (deltaMode n a))
    have hinv : g = fun x => ∑ j : ZMod M₁, ((M₁ : ℂ)⁻¹ * dftL M₁ g j) * fourierMode M₁ j x := by
      funext x
      have hi := dftL_inversion M₁ g x
      calc g x = (M₁ : ℂ)⁻¹ * ∑ j : ZMod M₁, dftL M₁ g j * eL M₁ (j * x) := hi.symm
        _ = (M₁ : ℂ)⁻¹ * ∑ j : ZMod M₁, dftL M₁ g j * fourierMode M₁ j x := rfl
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hAt : ∀ t : ZMod M₂,
        (M₁ : ℂ) * shellOpP p (n + 1) g t =
          ∑ j : ZMod M₁, dftL M₁ g j * shellOpP p (n + 1) (fourierMode M₁ j) t := by
      intro t
      conv_lhs => rw [hinv]
      rw [shellOpP_linear_comb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM₁ne, one_mul]
    have hnorm : ((M₁ : ℂ) ^ 2) * ((∑ t : ZMod M₂, ‖shellOpP p (n + 1) g t‖ ^ 2 : ℝ) : ℂ) =
        ∑ t : ZMod M₂, star ((M₁ : ℂ) * shellOpP p (n + 1) g t) * ((M₁ : ℂ) * shellOpP p (n + 1) g t) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_natCast]
      have hns : (starRingEnd ℂ) (shellOpP p (n + 1) g t) * shellOpP p (n + 1) g t =
          ((‖shellOpP p (n + 1) g t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (M₁ : ℂ) ^ 2 * ((‖shellOpP p (n + 1) g t‖ ^ 2 : ℝ) : ℂ)
          = (M₁ : ℂ) ^ 2 * ((starRingEnd ℂ) (shellOpP p (n + 1) g t) * shellOpP p (n + 1) g t) := by
              rw [hns]
        _ = _ := by ring
    rw [hnorm]
    simp_rw [hAt]
    have hpt : ∀ t : ZMod M₂,
        star (∑ j : ZMod M₁, dftL M₁ g j * shellOpP p (n + 1) (fourierMode M₁ j) t) *
          (∑ j : ZMod M₁, dftL M₁ g j * shellOpP p (n + 1) (fourierMode M₁ j) t) =
        ∑ j₁ : ZMod M₁, ∑ j₂ : ZMod M₁,
          (star (dftL M₁ g j₁) * dftL M₁ g j₂) *
            (star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
              shellOpP p (n + 1) (fourierMode M₁ j₂) t) := by
      intro t
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by rw [star_mul]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => by rw [← Finset.mul_sum]
  -- Sum over `a : ZMod M₀` and apply `shellOpP_cogram_dft_two_diagonal`, `half_shift_orth`, & `l2_const`!
  have hsumC :
      ((M₁ : ℂ) ^ 2) * ((twoStepGramTraceP p n k : ℝ) : ℂ) =
        ((M₁ : ℂ) * ((shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) : ℝ) : ℂ)) := by
    unfold twoStepGramTraceP
    rw [Complex.ofReal_sum, Finset.mul_sum]
    dsimp only [M₀, M₁, M₂] at hcol ⊢
    simp_rw [hcol]
    rw [Finset.sum_comm]
    have hswap :
        ∑ j₁ : ZMod M₁, ∑ a : ZMod M₀, ∑ j₂ : ZMod M₁,
          (star (dftL M₁ (shiftVec k (shellOpP p n (deltaMode n a))) j₁) *
            dftL M₁ (shiftVec k (shellOpP p n (deltaMode n a))) j₂) *
          (∑ t : ZMod M₂,
            star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
              shellOpP p (n + 1) (fourierMode M₁ j₂) t) =
        ∑ j₁ : ZMod M₁, ∑ j₂ : ZMod M₁,
          (eL M₁ (k * (j₂ - j₁)) *
            ∑ a : ZMod M₀,
              star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) *
                dftL M₁ (shellOpP p n (deltaMode n a)) j₂) *
          (∑ t : ZMod M₂,
            star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
              shellOpP p (n + 1) (fourierMode M₁ j₂) t) := by
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dftL_shiftVec, dftL_shiftVec, star_mul, Complex.star_def, eL_conj, ← Complex.star_def]
      have he : eL M₁ (-(j₁ * k)) * eL M₁ (j₂ * k) = eL M₁ (k * (j₂ - j₁)) := by
        rw [← eL_add]; congr 1; ring
      calc star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) * eL M₁ (-(j₁ * k)) *
            (eL M₁ (j₂ * k) * dftL M₁ (shellOpP p n (deltaMode n a)) j₂)
          = (eL M₁ (-(j₁ * k)) * eL M₁ (j₂ * k)) *
            (star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) *
              dftL M₁ (shellOpP p n (deltaMode n a)) j₂) := by ring
        _ = _ := by rw [he]
    rw [hswap]
    have hdiag : ∀ j₁ : ZMod M₁,
        ∑ j₂ : ZMod M₁,
          (eL M₁ (k * (j₂ - j₁)) *
            ∑ a : ZMod M₀,
              star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) *
                dftL M₁ (shellOpP p n (deltaMode n a)) j₂) *
          (∑ t : ZMod M₂,
            star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
              shellOpP p (n + 1) (fourierMode M₁ j₂) t) =
        ((shellOpPGramTrace p (n + 1) : ℝ) : ℂ) *
          ∑ a : ZMod M₀, ((‖dftL M₁ (shellOpP p n (deltaMode n a)) j₁‖ ^ 2 : ℝ) : ℂ) := by
      intro j₁
      rw [Finset.sum_eq_single j₁]
      · have h0 : eL M₁ (k * (j₁ - j₁)) = 1 := by rw [sub_self, mul_zero]; unfold eL; simp
        have hH : ∑ t : ZMod M₂,
            star (shellOpP p (n + 1) (fourierMode M₁ j₁) t) *
              shellOpP p (n + 1) (fourierMode M₁ j₁) t =
            ((shellOpPGramTrace p (n + 1) : ℝ) : ℂ) := by
          rw [← shellOpP_fourier_char_l2_const p n j₁, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hA : ∑ a : ZMod M₀,
            star (dftL M₁ (shellOpP p n (deltaMode n a)) j₁) *
              dftL M₁ (shellOpP p n (deltaMode n a)) j₁ =
            ∑ a : ZMod M₀, ((‖dftL M₁ (shellOpP p n (deltaMode n a)) j₁‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h0, one_mul, hH, hA, mul_comm]
      · intro j₂ _ hne1
        by_cases hne2 : j₂ = j₁ + ((3 ^ (n + 1) : ℕ) : ZMod M₁)
        · subst hne2
          rw [shellOpP_fourier_char_half_shift_orth p n j₁, mul_zero]
        · rw [shellOpP_cogram_dft_two_diagonal p n hne1 hne2, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hdiag, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpl :
        ∑ a : ZMod M₀, ∑ j₁ : ZMod M₁,
            ((‖dftL M₁ (shellOpP p n (deltaMode n a)) j₁‖ ^ 2 : ℝ) : ℂ) =
          (M₁ : ℂ) * ((shellOpPGramTrace p n : ℝ) : ℂ) := by
      unfold shellOpPGramTrace
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := dftL_plancherel M₁ (shellOpP p n (deltaMode n a))
      exact_mod_cast h
    dsimp only [M₁] at hpl ⊢
    rw [hpl]; push_cast; ring
  have hsumR : (M₁ : ℝ) ^ 2 * twoStepGramTraceP p n k =
      (M₁ : ℝ) * (shellOpPGramTrace p n * shellOpPGramTrace p (n + 1)) := by
    exact_mod_cast hsumC
  have hM₁neR : (M₁ : ℝ) ≠ 0 := hM₁pos.ne'
  field_simp [hM₁neR]
  nlinarith

/-- **EXACT `2`-STEP GRAM-TRACE WALL-1 BARRIER (`p = 1/2`, ALL `n : ℕ`)**:
1. The `2`-step Gram trace of TRUE Collatz `A_{n+1} A_n` equals the `2`-step Gram trace of the
   exponentially blowing-up SHIFTED system `Ã_{n+1} Ã_n` (`k = 1`, AND every `k : ZMod (2·3^(n+1))`)
   **EXACTLY FOR EVERY `n : ℕ`**!
2. Both are strictly `< 2 * 3^n` (normalized trace `< 1`) and converge to `1` as `n → ∞`! -/
theorem twoStepGramTrace_true_eq_shifted (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))) :
    twoStepGramTraceP (1 / 2) n k = twoStepGramTraceP (1 / 2) n 0 ∧
    (∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 2)),
        ‖shiftedShellOp (n + 1) (shiftedShellOp n (deltaMode n a)) t‖ ^ 2) =
      (∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 2)),
        ‖shellOp (n + 1) (shellOp n (deltaMode n a)) t‖ ^ 2) ∧
    twoStepGramTraceP (1 / 2) n 0 < ((2 * 3 ^ n : ℕ) : ℝ) := by
  have hf_k := twoStepGramTraceP_exact_factorization (1 / 2) n k
  have hf_0 := twoStepGramTraceP_exact_factorization (1 / 2) n 0
  have hsame : twoStepGramTraceP (1 / 2) n k = twoStepGramTraceP (1 / 2) n 0 := hf_k.trans hf_0.symm
  have hshifted_eq :
      (∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 2)),
          ‖shiftedShellOp (n + 1) (shiftedShellOp n (deltaMode n a)) t‖ ^ 2) =
        twoStepGramTraceP (1 / 2) n 1 := by
    unfold twoStepGramTraceP
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : shiftedShellOp n (deltaMode n a) =
        shiftVec (1 : ZMod (2 * 3 ^ (n + 1))) (shellOpP (1 / 2) n (deltaMode n a)) := by
      funext s; unfold shiftedShellOp shiftVec; rw [shellOpP_half_eq_shellOp]
    rw [h1]
    have h2 := (shiftedShellOp_gram_indistinguishable (n + 1)).2.1
      (shiftVec 1 (shellOpP (1 / 2) n (deltaMode n a)))
    rw [h2]
    refine Finset.sum_congr rfl fun t _ => by rw [shellOpP_half_eq_shellOp (n + 1)]
  have htrue_eq :
      (∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 2)),
          ‖shellOp (n + 1) (shellOp n (deltaMode n a)) t‖ ^ 2) =
        twoStepGramTraceP (1 / 2) n 0 := by
    unfold twoStepGramTraceP
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    have hsh : shiftVec (0 : ZMod (2 * 3 ^ (n + 1))) (shellOpP (1 / 2) n (deltaMode n a)) =
        shellOp n (deltaMode n a) := by
      funext s; unfold shiftVec; rw [add_zero, shellOpP_half_eq_shellOp]
    rw [hsh, shellOpP_half_eq_shellOp]
  have hlt : twoStepGramTraceP (1 / 2) n 0 < ((2 * 3 ^ n : ℕ) : ℝ) := by
    have ht0 := (shellOpPGramTrace_closed_form (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) n).2
    have ht1 := (shellOpPGramTrace_closed_form (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (n + 1)).2
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam] at ht0 ht1
    have hL0 : (0 : ℝ) < ((2 * 3 ^ n : ℕ) : ℝ) := by positivity
    have hL1 : (0 : ℝ) < ((2 * 3 ^ (n + 1) : ℕ) : ℝ) := by positivity
    have htr0_lt : shellOpPGramTrace (1 / 2) n < ((2 * 3 ^ n : ℕ) : ℝ) := by
      rwa [div_lt_one hL0] at ht0
    have htr1_lt : shellOpPGramTrace (1 / 2) (n + 1) < ((2 * 3 ^ (n + 1) : ℕ) : ℝ) := by
      rwa [div_lt_one hL1] at ht1
    have htr0_nn : 0 ≤ shellOpPGramTrace (1 / 2) n :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have htr1_nn : 0 ≤ shellOpPGramTrace (1 / 2) (n + 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hf_0, div_lt_iff₀ hL1]
    nlinarith
  exact ⟨hsame, hshifted_eq.trans ((twoStepGramTraceP_exact_factorization (1 / 2) n 1).trans
    (hf_0.symm.trans htrue_eq.symm)), hlt⟩

/-- **EXACT `2`-STEP SUBCRITICAL CONTRACTION (`∀ p ∈ (0, 1/2)`, ALL `n : ℕ`, ALL SHIFTS `k`)**:
`twoStepGramTraceP p n k / (2 * 3^n) < Λ(3, p)^2 = (3p/(2-p))^2 < 1` strictly for every `n`,
and converges to `Λ(3, p)^2 < 1` as `n → ∞`! -/
theorem twoStepGramTraceP_subcritical_contraction {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    apCriticalityLambda 3 p ^ 2 < 1 ∧
    (∀ (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))),
      twoStepGramTraceP p n k / ((2 * 3 ^ n : ℕ) : ℝ) < apCriticalityLambda 3 p ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => twoStepGramTraceP p n 0 / ((2 * 3 ^ n : ℕ) : ℝ))
      Filter.atTop (nhds (apCriticalityLambda 3 p ^ 2)) := by
  have hp1 : p < 1 := by linarith
  have hlam_pos : 0 < apCriticalityLambda 3 p := by
    unfold apCriticalityLambda
    have hden : 0 < 2 - p := by linarith
    positivity
  have hlam_lt1 : apCriticalityLambda 3 p < 1 := by
    unfold apCriticalityLambda
    have hden : 0 < 2 - p := by linarith
    rw [div_lt_one hden]; linarith
  have hlam_sq : apCriticalityLambda 3 p ^ 2 < 1 := by nlinarith
  have hbound : ∀ (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))),
      twoStepGramTraceP p n k / ((2 * 3 ^ n : ℕ) : ℝ) < apCriticalityLambda 3 p ^ 2 := by
    intro n k
    rw [twoStepGramTraceP_exact_factorization p n k]
    have h0 := (shellOpPGramTrace_closed_form hp0 hp1 n).2
    have h1 := (shellOpPGramTrace_closed_form hp0 hp1 (n + 1)).2
    have htr0_nn : 0 ≤ shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have htr1_nn : 0 ≤ shellOpPGramTrace p (n + 1) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hrew :
        shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ) /
            ((2 * 3 ^ n : ℕ) : ℝ) =
          (shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ)) *
            (shellOpPGramTrace p (n + 1) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) := by ring
    rw [hrew, sq]
    nlinarith
  have htend : Filter.Tendsto (fun n : ℕ => twoStepGramTraceP p n 0 / ((2 * 3 ^ n : ℕ) : ℝ))
      Filter.atTop (nhds (apCriticalityLambda 3 p ^ 2)) := by
    have h1 := shellOpPGramTrace_tendsto_apCriticalityLambda hp0 hp1
    have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
    have hprod := h1.mul h2
    rw [← sq] at hprod
    refine hprod.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [twoStepGramTraceP_exact_factorization p n 0]
    ring
  exact ⟨hlam_sq, hbound, htend⟩

/-! ### §4. `p`-Parametric True `V ≥ 1` Syracuse Measure, Supercritical Blowup, & `3`-Adic Wrap-Around Decomposition -/

/-- Exact constructive finite-sum `p`-geometric `3`-adic Syracuse measure (`V ≥ 1`, `P(V = v) = p (1 - p)^{v - 1}`),
defined purely by a `2 · 3^m`-term finite sum (ZERO `tsum`, ZERO `MeasureTheory`)! -/
noncomputable def syrMeasureP (p : ℝ) : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0, _ => 1
  | m + 1, x =>
      (1 - (1 - p) ^ (2 * 3 ^ m))⁻¹ *
        ∑ k ∈ Finset.range (2 * 3 ^ m),
          p * (1 - p) ^ k *
            if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val % 3 = 1 then
              syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0

/-- Exact `p`-geometric finite-word weight `∏_{i < m} p · (1 - p)^{w_i}` on `Fin m → Fin B` (representing `V_i = w_i + 1 ≥ 1`). -/
noncomputable def wordProbP (p : ℝ) {m B : ℕ} (w : Fin m → Fin B) : ℝ :=
  ∏ i : Fin m, p * (1 - p) ^ (w i).val

theorem syrMeasureP_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (x : ZMod (3 ^ m)) :
    0 ≤ syrMeasureP p m x := by
  induction m with
  | zero => simp [syrMeasureP]
  | succ m ih =>
      unfold syrMeasureP
      have h1p0 : 0 < 1 - p := by linarith
      have h1p1 : 1 - p < 1 := by linarith
      have hden : 0 < 1 - (1 - p) ^ (2 * 3 ^ m) := by
        have hlt : (1 - p) ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ h1p0.le h1p1 (by positivity)
        linarith
      refine mul_nonneg (inv_nonneg.mpr hden.le) (Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact ih _
      · exact le_rfl

/-- Exact 1-step Markov recurrence of `syrMeasureP p` (`∀ p ∈ (0, 1), ∀ m, ∀ x`):
`μ_{m+1}^{(p)}(x) = (1 - p) μ_{m+1}^{(p)}(2 x) + p · [2x ≡ 1 mod 3] μ_m^{(p)}((2x)/3)`! -/
theorem syrMeasureP_step_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrMeasureP p (m + 1) x =
      (1 - p) * syrMeasureP p (m + 1) (2 * x) +
      p *
        if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
          syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
        else 0 := by
  let L := 2 * 3 ^ m
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hden_ne : 1 - (1 - p) ^ L ≠ 0 := by
    have hlt : (1 - p) ^ L < 1 := pow_lt_one₀ h1p0.le h1p1 (by positivity)
    linarith
  let g : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
    if z.val % 3 = 1 then syrMeasureP p m (((z.val / 3 : ℕ) : ZMod (3 ^ m))) else 0
  let f : ℕ → ℝ := fun k => p * (1 - p) ^ k * g ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x)
  have hcur : syrMeasureP p (m + 1) x = (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f k := rfl
  have hnext : (1 - p) * syrMeasureP p (m + 1) (2 * x) =
      (1 - (1 - p) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f (k + 1) := by
    change (1 - p) * ((1 - (1 - p) ^ L)⁻¹ *
      ∑ k ∈ Finset.range L, p * (1 - p) ^ k * g ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * (2 * x))) = _
    rw [← mul_assoc, mul_comm (1 - p), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    have h2p : (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * (2 * x) =
        (2 : ZMod (3 ^ (m + 1))) ^ (k + 1 + 1) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 1))) (k + 1)]; ring
    rw [h2p, pow_succ (1 - p) k]; ring
  have htele : (∑ k ∈ Finset.range L, f k) - (∑ k ∈ Finset.range L, f (k + 1)) = f 0 - f L := by
    have h1 := Finset.sum_range_succ f L
    have h2 := Finset.sum_range_succ' f L
    linarith
  have hper : (2 : ZMod (3 ^ (m + 1))) ^ (L + 1) = (2 : ZMod (3 ^ (m + 1))) := by
    rw [pow_succ (2 : ZMod (3 ^ (m + 1))) L, ← twoPowMod_natCast m L]
    have hL0 : ((L : ℕ) : ZMod (2 * 3 ^ m)) = 0 := ZMod.natCast_self (2 * 3 ^ m)
    rw [hL0]
    have hz : twoPowMod m 0 = 1 := by unfold twoPowMod; simp
    rw [hz, one_mul]
  have hfL : f L = (1 - p) ^ L * f 0 := by
    dsimp only [f]
    rw [hper, pow_zero, mul_one, zero_add, pow_one]; ring
  have hdiff : syrMeasureP p (m + 1) x - (1 - p) * syrMeasureP p (m + 1) (2 * x) = f 0 := by
    rw [hcur, hnext, ← mul_sub, htele, hfL]
    have hfac : f 0 - (1 - p) ^ L * f 0 = (1 - (1 - p) ^ L) * f 0 := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  have hf0 : f 0 = p * g (2 * x) := by dsimp only [f]; rw [pow_zero, mul_one, zero_add, pow_one]
  change syrMeasureP p (m + 1) x = (1 - p) * syrMeasureP p (m + 1) (2 * x) + p * g (2 * x)
  linarith

/-- Exact probability normalization `∑ x : ZMod (3^m), syrMeasureP p m x = 1` (`∀ p ∈ (0, 1), ∀ m`). -/
theorem syrMeasureP_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∑ x : ZMod (3 ^ m), syrMeasureP p m x = 1 := by
  induction m with
  | zero =>
      change ∑ x : Fin 1, syrMeasureP p 0 x = 1
      simp [syrMeasureP]
  | succ m ih =>
      let hmul2 : Equiv.Perm (ZMod (3 ^ (m + 1))) :=
        { toFun := fun x => 2 * x
          invFun := fun x => inv2ModThreePow (m + 1) * x
          left_inv := fun x => by
            dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
          right_inv := fun x => by
            dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul] }
      have hsum_step :
          ∑ x : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) x =
            (1 - p) * ∑ x : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) (2 * x) +
            p * ∑ x : ZMod (3 ^ (m + 1)),
              if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
                syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
              else 0 := by
        calc ∑ x : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) x
            = ∑ x : ZMod (3 ^ (m + 1)),
                ((1 - p) * syrMeasureP p (m + 1) (2 * x) +
                  p * if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
                    syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
                  else 0) := Finset.sum_congr rfl fun x _ => syrMeasureP_step_eq hp0 hp1 m x
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS1 : ∑ x : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) (2 * x) =
          ∑ y : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) y :=
        Fintype.sum_equiv hmul2 _ _ fun _ => rfl
      have hS2 : ∑ x : ZMod (3 ^ (m + 1)),
            (if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
              syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0) = 1 := by
        rw [Fintype.sum_equiv hmul2
          (fun x => if ((2 : ZMod (3 ^ (m + 1))) * x).val % 3 = 1 then
            syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) else 0)
          (fun y => if y.val % 3 = 1 then
            syrMeasureP p m (((y.val / 3 : ℕ) : ZMod (3 ^ m))) else 0)
          (fun _ => rfl)]
        rw [← Finset.sum_filter]
        have hbij :
            ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => y.val % 3 = 1),
                syrMeasureP p m (((y.val / 3 : ℕ) : ZMod (3 ^ m))) =
              ∑ j : ZMod (3 ^ m), syrMeasureP p m j := by
          refine (Finset.sum_bij (fun (j : ZMod (3 ^ m)) _ => ((3 * j.val + 1 : ℕ) : ZMod (3 ^ (m + 1))))
            ?_ ?_ ?_ ?_).symm
          · intro j _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : 3 * j.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt j; omega
            rw [ZMod.val_natCast_of_lt hlt]; omega
          · intro j₁ _ j₂ _ heq
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have h1 : 3 * j₁.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt j₁; omega
            have h2 : 3 * j₂.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt j₂; omega
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
            rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
          · intro y hy
            have hm := (Finset.mem_filter.mp hy).2
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : y.val / 3 < 3 ^ m := by have := ZMod.val_lt y; omega
            refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt hlt, show 3 * (y.val / 3) + 1 = y.val by omega, ZMod.natCast_zmod_val]
          · intro j _
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : 3 * j.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt j; omega
            rw [ZMod.val_natCast_of_lt hlt, show (3 * j.val + 1) / 3 = j.val by omega,
              ZMod.natCast_zmod_val]
        rw [hbij, ih]
      rw [hS1, hS2] at hsum_step
      have hmul : p * ∑ x : ZMod (3 ^ (m + 1)), syrMeasureP p (m + 1) x = p * 1 := by linarith
      exact mul_left_cancel₀ hp0.ne' hmul

private theorem syrWordZMod_append_singleton_p (m v : ℕ) (l : List ℕ) :
    syrWordZMod (m + 1) (l ++ [v]) = stepZMod m v (syrWordZMod m l) := by
  have hrat_app : syrWordRat (l ++ [v]) = (3 * syrWordRat l + 1) / (2 : ℚ) ^ v := by
    have h1 := affineCompose_eq (l ++ [v]) 0
    have h2 := affineCompose_append l [v] 0
    have h3 := affineCompose_eq l 0
    simp only [mul_zero, zero_div, zero_add] at h1 h3
    rw [← h1, h2, h3]; rfl
  have h2l : (2 : ℚ) ^ l.sum ≠ 0 := by positivity
  have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
  have hsum_app : (l ++ [v]).sum = l.sum + v := by simp
  rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at hrat_app
  have hnum_eq_Q : (syrWordNum (l ++ [v]) : ℚ) = 3 * (syrWordNum l : ℚ) + (2 : ℚ) ^ l.sum := by
    rw [hsum_app, pow_add] at hrat_app
    have h1 : (syrWordNum (l ++ [v]) : ℚ) / ((2 : ℚ) ^ l.sum * (2 : ℚ) ^ v) =
        (3 * (syrWordNum l : ℚ) + (2 : ℚ) ^ l.sum) / ((2 : ℚ) ^ l.sum * (2 : ℚ) ^ v) := by
      rw [hrat_app]; field_simp [h2l, h2v]
    exact (div_left_inj₀ (mul_ne_zero h2l h2v)).mp h1
  have hnum_eq_N : syrWordNum (l ++ [v]) = 3 * syrWordNum l + 2 ^ l.sum := by
    exact_mod_cast hnum_eq_Q
  have hproj : projThree m (syrWordZMod (m + 1) l) = syrWordZMod m l := by
    unfold syrWordZMod
    rw [map_mul, map_pow, map_natCast]
    congr 2
    have h2 : (2 : ZMod (3 ^ m)) * projThree m (inv2ModThreePow (m + 1)) = 1 := by
      have h := congrArg (projThree m) (two_mul_inv2ModThreePow (m + 1))
      simpa only [map_mul, map_ofNat, map_one] using h
    calc projThree m (inv2ModThreePow (m + 1))
        = inv2ModThreePow m * (2 * projThree m (inv2ModThreePow (m + 1))) := by
            rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
      _ = inv2ModThreePow m := by rw [h2, mul_one]
  have h3eq : (3 : ZMod (3 ^ (m + 1))) * ((syrWordZMod m l).val : ZMod (3 ^ (m + 1))) =
      3 * syrWordZMod (m + 1) l := by
    set y' := syrWordZMod (m + 1) l
    have hmod : y'.val % 3 ^ m = (syrWordZMod m l).val := by
      have h1 : projThree m y' = ((y'.val : ℕ) : ZMod (3 ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y']
        exact map_natCast (projThree m) y'.val
      rw [h1] at hproj
      have hv := congrArg ZMod.val hproj
      rwa [ZMod.val_natCast] at hv
    have hdiv : y'.val = 3 ^ m * (y'.val / 3 ^ m) + (syrWordZMod m l).val := by
      rw [← hmod]; exact (Nat.div_add_mod y'.val (3 ^ m)).symm
    have h3zero : ((3 * (3 ^ m * (y'.val / 3 ^ m)) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      generalize y'.val / 3 ^ m = k
      exact ⟨k, by rw [pow_succ' 3 m]; ring⟩
    have hcast : ((3 * y'.val : ℕ) : ZMod (3 ^ (m + 1))) =
        ((3 * (syrWordZMod m l).val : ℕ) : ZMod (3 ^ (m + 1))) := by
      conv_lhs => rw [hdiv, mul_add]
      rw [Nat.cast_add, h3zero, zero_add]
    push_cast at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  unfold stepZMod
  rw [h3eq]
  unfold syrWordZMod
  rw [hnum_eq_N, hsum_app, pow_add (inv2ModThreePow (m + 1)) l.sum v]
  have hinv_pow : (2 : ZMod (3 ^ (m + 1))) ^ l.sum * inv2ModThreePow (m + 1) ^ l.sum = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  push_cast
  calc (3 * (syrWordNum l : ZMod (3 ^ (m + 1))) + (2 : ZMod (3 ^ (m + 1))) ^ l.sum) *
        (inv2ModThreePow (m + 1) ^ l.sum * inv2ModThreePow (m + 1) ^ v)
      = inv2ModThreePow (m + 1) ^ v *
          (3 * ((syrWordNum l : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ l.sum) +
            (2 : ZMod (3 ^ (m + 1))) ^ l.sum * inv2ModThreePow (m + 1) ^ l.sum) := by ring
    _ = inv2ModThreePow (m + 1) ^ v *
          (3 * ((syrWordNum l : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ l.sum) + 1) := by
          rw [hinv_pow]

/-- Exact finite-word pushforward lower bound on `syrMeasureP p` (`∀ p ∈ (0, 1), ∀ m, B, z`):
`syrMeasureP p m z ≥ ∑_{w : Fin m → Fin B, syrWordZMod m (wordPlusOneList w) = z} wordProbP p w`! -/
theorem syrMeasureP_ge_wordProbP_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m B : ℕ) (z : ZMod (3 ^ m)) :
    ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
        (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w ≤
      syrMeasureP p m z := by
  have h1p0 : 0 < 1 - p := by linarith
  induction m with
  | zero =>
      have hz : z = 0 := Subsingleton.elim (α := ZMod 1) z 0
      subst hz
      have huniq : (Finset.univ : Finset (Fin 0 → Fin B)).filter
          (fun w => syrWordZMod 0 (wordPlusOneList w) = 0) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact i.elim0
        · rintro rfl; exact Subsingleton.elim (α := ZMod 1) _ _
      rw [huniq, Finset.sum_singleton]
      simp [wordProbP, syrMeasureP]
  | succ m ih =>
      have hunroll :
          ∑ v : Fin B, p * (1 - p) ^ v.val *
              (if ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val % 3 = 1 then
                syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m))
              else 0) ≤
            syrMeasureP p (m + 1) z := by
        have hstepN : ∀ N : ℕ,
            syrMeasureP p (m + 1) z =
              (1 - p) ^ N * syrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ N * z) +
              ∑ k ∈ Finset.range N, p * (1 - p) ^ k *
                if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z).val % 3 = 1 then
                  syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m))
                else 0 := by
          intro N
          induction N with
          | zero => simp
          | succ N ihN =>
              rw [Finset.sum_range_succ, ihN]
              have hst := syrMeasureP_step_eq hp0 hp1 m ((2 : ZMod (3 ^ (m + 1))) ^ N * z)
              have h2p : (2 : ZMod (3 ^ (m + 1))) * ((2 : ZMod (3 ^ (m + 1))) ^ N * z) =
                  (2 : ZMod (3 ^ (m + 1))) ^ (N + 1) * z := by
                rw [pow_succ' (2 : ZMod (3 ^ (m + 1))) N, mul_assoc]
              rw [h2p] at hst
              rw [hst, pow_succ (1 - p) N]
              ring
        have hB := hstepN B
        rw [Fin.sum_univ_eq_sum_range (fun k => p * (1 - p) ^ k *
          if ((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z).val % 3 = 1 then
            syrMeasureP p m ((((2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m))
          else 0)]
        have hnn : 0 ≤ (1 - p) ^ B * syrMeasureP p (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ B * z) :=
          mul_nonneg (by positivity) (syrMeasureP_nonneg hp0 hp1 _ _)
        linarith
      refine le_trans ?_ hunroll
      let eSnoc : (Fin m → Fin B) × Fin B ≃ (Fin (m + 1) → Fin B) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun w => (Fin.init w, w (Fin.last m))
          left_inv := fun ⟨w, v⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun w => Fin.snoc_init_self w }
      have hstep_iff : ∀ (v : Fin B) (y : ZMod (3 ^ m)),
          stepZMod m (v.val + 1) y = z ↔
            ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val % 3 = 1 ∧
            ((((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m)) = y := by
        intro v y
        have hinv : (2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * inv2ModThreePow (m + 1) ^ (v.val + 1) = 1 := by
          rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
        constructor
        · intro heq
          have h2z : (2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z =
              ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [← heq]; unfold stepZMod; rw [← mul_assoc, hinv, one_mul]; push_cast; rfl
          have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
            have := ZMod.val_lt y; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          have hval : ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val = 3 * y.val + 1 := by
            rw [h2z, ZMod.val_natCast_of_lt hlt]
          refine ⟨by rw [hval]; omega, ?_⟩
          rw [hval, show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]
        · rintro ⟨hmod, hdiv⟩
          have hlt : ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 < 3 ^ m := by
            have hz : ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val < 3 * 3 ^ m := by
              simpa [pow_succ'] using ZMod.val_lt ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z)
            omega
          have hyval : y.val = ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 := by
            rw [← hdiv, ZMod.val_natCast_of_lt hlt]
          have h2z : 3 * (y.val : ZMod (3 ^ (m + 1))) + 1 =
              (2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z := by
            have hnat : 3 * y.val + 1 = ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val := by omega
            have hcast : ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
                (2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z := by rw [hnat, ZMod.natCast_zmod_val]
            simpa [Nat.cast_add, Nat.cast_mul] using hcast
          unfold stepZMod
          rw [h2z, ← mul_assoc, mul_comm (inv2ModThreePow (m + 1) ^ (v.val + 1)), hinv, one_mul]
      have hlist_snoc : ∀ (w : Fin m → Fin B) (v : Fin B),
          wordPlusOneList (Fin.snoc w v) = wordPlusOneList w ++ [v.val + 1] := by
        intro w v
        unfold wordPlusOneList
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hprob_snoc : ∀ (w : Fin m → Fin B) (v : Fin B),
          wordProbP p (Fin.snoc w v) = p * (1 - p) ^ v.val * wordProbP p w := by
        intro w v
        unfold wordProbP
        rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      have hrew :
          ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
              (fun w => syrWordZMod (m + 1) (wordPlusOneList w) = z), wordProbP p w =
            ∑ v : Fin B, p * (1 - p) ^ v.val *
              if ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val % 3 = 1 then
                ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
                    (fun w => syrWordZMod m (wordPlusOneList w) =
                      ((((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m))),
                  wordProbP p w
              else 0 := by
        rw [Finset.sum_filter, ← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [eSnoc, Equiv.coe_fn_mk]
        simp_rw [hlist_snoc, syrWordZMod_append_singleton_p, hprob_snoc, hstep_iff v]
        by_cases hmod : ((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val % 3 = 1
        · simp only [hmod, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hcond : syrWordZMod m (wordPlusOneList w) =
              ((((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m))
          · rw [hcond]; simp only [↓reduceIte]
          · have hsym : ((((2 : ZMod (3 ^ (m + 1))) ^ (v.val + 1) * z).val / 3 : ℕ) : ZMod (3 ^ m)) ≠
                syrWordZMod m (wordPlusOneList w) := fun h => hcond h.symm
            simp only [hcond, hsym, ↓reduceIte, mul_zero]
        · simp only [hmod, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [hrew]
      refine Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · exact ih _
      · exact le_rfl

/-- **EXACT `3`-ADIC DIAGONAL + WRAP-AROUND COLLISION DECOMPOSITION OF `syrMeasureP p` (`∀ p ∈ (0, 1), ∀ m, B`)**:
splits the finite-word `L^2` collision energy into the EXACT rational diagonal `(3p(1 - (1-p)^{2B})/(2-p))^m`
PLUS the pure off-diagonal `3`-adic wrap-around collision sum (`w₁ ≠ w₂` with `syrWordZMod m w₁⁺ = syrWordZMod m w₂⁺`)! -/
theorem syrMeasureP_l2_ge_diagonal_plus_wraparound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m B : ℕ) :
    (3 * p * (1 - (1 - p) ^ (2 * B)) / (2 - p)) ^ m +
      ((3 ^ m : ℕ) : ℝ) *
        ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
          (if w₁ ≠ w₂ ∧ syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
            wordProbP p w₁ * wordProbP p w₂
          else 0) ≤
    ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2 := by
  have h1p0 : 0 < 1 - p := by linarith
  have hden_ne : 2 - p ≠ 0 := by linarith
  have hdiag_sum :
      ((3 ^ m : ℕ) : ℝ) * ∑ w : Fin m → Fin B, (wordProbP p w) ^ 2 =
        (3 * p * (1 - (1 - p) ^ (2 * B)) / (2 - p)) ^ m := by
    have hsq : ∀ w : Fin m → Fin B,
        (wordProbP p w) ^ 2 = ∏ i : Fin m, p ^ 2 * ((1 - p) ^ 2) ^ (w i).val := by
      intro w
      unfold wordProbP
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (w i).val 2, pow_mul]
    simp_rw [hsq]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Fin B) => p ^ 2 * ((1 - p) ^ 2) ^ v.val)]
    have hrow : ∑ v : Fin B, p ^ 2 * ((1 - p) ^ 2) ^ v.val =
        p * (1 - (1 - p) ^ (2 * B)) / (2 - p) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => p ^ 2 * ((1 - p) ^ 2) ^ k), ← Finset.mul_sum]
      have hgeom : ∀ N : ℕ,
          (1 - (1 - p) ^ 2) * ∑ k ∈ Finset.range N, ((1 - p) ^ 2) ^ k =
            1 - ((1 - p) ^ 2) ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      have h1sub : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
      have hne : 1 - (1 - p) ^ 2 ≠ 0 := by rw [h1sub]; exact mul_ne_zero hp0.ne' hden_ne
      have hgB := hgeom B
      have hsumB : ∑ k ∈ Finset.range B, ((1 - p) ^ 2) ^ k = (1 - (1 - p) ^ (2 * B)) / (p * (2 - p)) := by
        rw [← pow_mul] at hgB
        rw [h1sub] at hgB
        have hne' : p * (2 - p) ≠ 0 := mul_ne_zero hp0.ne' hden_ne
        exact (eq_div_iff hne').mpr (by linarith)
      rw [hsumB]
      field_simp [hp0.ne', hden_ne]
    simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    congr 1; ring
  have hcoll_le :
      ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
        (if syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
          wordProbP p w₁ * wordProbP p w₂
        else 0) ≤
      ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2 := by
    have hsq_le : ∀ z : ZMod (3 ^ m),
        (∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
            (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w) ^ 2 ≤
          (syrMeasureP p m z) ^ 2 := by
      intro z
      have h1 := syrMeasureP_ge_wordProbP_sum hp0 hp1 m B z
      have hnn : 0 ≤ ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
          (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w :=
        Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun _ _ => by positivity
      nlinarith [syrMeasureP_nonneg hp0 hp1 m z]
    have hsum_sq :
        ∑ z : ZMod (3 ^ m),
          (∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w) ^ 2 =
        ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
          (if syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
            wordProbP p w₁ * wordProbP p w₂
          else 0) := by
      have hfib : ∀ z : ZMod (3 ^ m),
          (∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
              (fun w => syrWordZMod m (wordPlusOneList w) = z), wordProbP p w) ^ 2 =
          ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
            (if syrWordZMod m (wordPlusOneList w₁) = z ∧ syrWordZMod m (wordPlusOneList w₂) = z then
              wordProbP p w₁ * wordProbP p w₂
            else 0) := by
        intro z
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases h1 : syrWordZMod m (wordPlusOneList w₁) = z <;>
          by_cases h2 : syrWordZMod m (wordPlusOneList w₂) = z <;>
          simp [h1, h2]
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [Finset.sum_eq_single (syrWordZMod m (wordPlusOneList w₁))]
      · by_cases h12 : syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂)
        · simp [h12]
        · have h21 : syrWordZMod m (wordPlusOneList w₂) ≠ syrWordZMod m (wordPlusOneList w₁) :=
            fun h => h12 h.symm
          simp [h12, h21]
      · intro z _ hzne
        have : ¬ (syrWordZMod m (wordPlusOneList w₁) = z ∧ syrWordZMod m (wordPlusOneList w₂) = z) :=
          fun h => hzne h.1.symm
        simp [this]
      · intro hz; exact absurd (Finset.mem_univ _) hz
    rw [← hsum_sq]
    exact Finset.sum_le_sum fun z _ => hsq_le z
  have hsplit :
      ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
        (if syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
          wordProbP p w₁ * wordProbP p w₂
        else 0) =
      (∑ w : Fin m → Fin B, (wordProbP p w) ^ 2) +
      ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
        (if w₁ ≠ w₂ ∧ syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
          wordProbP p w₁ * wordProbP p w₂
        else 0) := by
    have hpt : ∀ w₁ w₂ : Fin m → Fin B,
        (if syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
          wordProbP p w₁ * wordProbP p w₂
        else 0) =
        (if w₁ = w₂ then wordProbP p w₁ * wordProbP p w₂ else 0) +
        (if w₁ ≠ w₂ ∧ syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
          wordProbP p w₁ * wordProbP p w₂
        else 0) := by
      intro w₁ w₂
      by_cases h12 : w₁ = w₂
      · subst h12; simp
      · simp [h12]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_eq_single w₁]
    · simp [sq]
    · intro w₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit] at hcoll_le
  have hmul := mul_le_mul_of_nonneg_left hcoll_le (by positivity : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ))
  rw [mul_add, hdiag_sum] at hmul
  exact hmul

/-- **UNCONDITIONAL `p`-PARAMETRIC `L^2` PHASE-TRANSITION LOWER BOUND & SUPERCRITICAL BLOWUP (`∀ p ∈ (0, 1)`)**:
1. For EVERY `p ∈ (0, 1)` and EVERY `m : ℕ`:
   `Λ(3, p)^m = (3p/(2-p))^m ≤ 3^m ∑_z (syrMeasureP p m z)^2 = ∑_ξ ‖dft3 m (syrMeasureP p m) ξ‖^2`!
2. Hence for EVERY supercritical `p ∈ (1/2, 1)`, BOTH `3^m ∑_z (syrMeasureP p m z)^2` AND
   `∑_ξ ‖dft3 m (syrMeasureP p m) ξ‖^2` diverge **EXPONENTIALLY TO `+∞`**! -/
theorem syrMeasureP_supercritical_l2_and_fourier_blowup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ m : ℕ,
      apCriticalityLambda 3 p ^ m ≤
        ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2) ∧
    (∀ m : ℕ,
      apCriticalityLambda 3 p ^ m ≤
        ∑ ξ : ZMod (3 ^ m), ‖dft3 m (fun z => (syrMeasureP p m z : ℂ)) ξ‖ ^ 2) ∧
    (1 / 2 < p →
      Filter.Tendsto
        (fun m : ℕ => ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2)
        Filter.atTop Filter.atTop) := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hl2 : ∀ m : ℕ,
      apCriticalityLambda 3 p ^ m ≤
        ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2 := by
    intro m
    have hB_le : ∀ B : ℕ,
        (3 * p * (1 - (1 - p) ^ (2 * B)) / (2 - p)) ^ m ≤
          ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2 := by
      intro B
      have hwrap_nn :
          0 ≤ ((3 ^ m : ℕ) : ℝ) *
            ∑ w₁ : Fin m → Fin B, ∑ w₂ : Fin m → Fin B,
              (if w₁ ≠ w₂ ∧ syrWordZMod m (wordPlusOneList w₁) = syrWordZMod m (wordPlusOneList w₂) then
                wordProbP p w₁ * wordProbP p w₂
              else 0) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w₁ _ => Finset.sum_nonneg fun w₂ _ => ?_)
        split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity)
        · exact le_rfl
      linarith [syrMeasureP_l2_ge_diagonal_plus_wraparound hp0 hp1 m B]
    have hpow : Filter.Tendsto (fun B : ℕ => (1 - p) ^ (2 * B)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun B : ℕ => ((1 - p) ^ 2) ^ B) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
      simpa only [← pow_mul] using h2
    have hlim : Filter.Tendsto
        (fun B : ℕ => (3 * p * (1 - (1 - p) ^ (2 * B)) / (2 - p)) ^ m)
        Filter.atTop (nhds (apCriticalityLambda 3 p ^ m)) := by
      have hbase := (((tendsto_const_nhds (x := 3 * p)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)).div_const (2 - p)).pow m
      convert hbase using 2
      unfold apCriticalityLambda; ring
    exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hB_le
  refine ⟨hl2, fun m => ?_, fun hsup => ?_⟩
  · have hpl := dft3_plancherel m (fun z => (syrMeasureP p m z : ℂ))
    have hnorm_sq : ∑ z : ZMod (3 ^ m), ‖(syrMeasureP p m z : ℂ)‖ ^ 2 =
        ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq] at hpl
    rw [hpl]
    exact hl2 m
  · have hlam_gt1 : 1 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda
      have hden : 0 < 2 - p := by linarith
      rw [one_lt_div hden]; linarith
    exact Filter.tendsto_atTop_mono hl2 (tendsto_pow_atTop_atTop_of_one_lt hlam_gt1)

/-- **EXACT `2`-ADIC PARITY LOCK & RECURSIVE COLLISION DESCENT ON ALL `3`-ADIC WRAP-AROUND COLLISIONS**:
whenever two `(m + 1)`-step words collide modulo `3^(m + 1)`:
`syrWordZMod (m + 1) (l₁ ++ [v₁]) = syrWordZMod (m + 1) (l₂ ++ [v₂])`,
1. **EXACT PARITY LOCK**: necessarily **`v₁ % 2 = v₂ % 2`** (`50%` of all last-step pairs have ZERO
   `3`-adic collisions even mod `3`!), AND
2. **RECURSIVE COLLISION DESCENT**: if **`v₁ = v₂`**, then necessarily **`syrWordZMod m l₁ = syrWordZMod m l₂`**! -/
theorem syrWordZMod_parity_lock_of_collision (m v₁ v₂ : ℕ) (l₁ l₂ : List ℕ)
    (hcoll : syrWordZMod (m + 1) (l₁ ++ [v₁]) = syrWordZMod (m + 1) (l₂ ++ [v₂])) :
    v₁ % 2 = v₂ % 2 ∧ (v₁ = v₂ → syrWordZMod m l₁ = syrWordZMod m l₂) := by
  rw [syrWordZMod_append_singleton_p, syrWordZMod_append_singleton_p] at hcoll
  unfold stepZMod at hcoll
  set y₁ : ZMod (3 ^ m) := syrWordZMod m l₁
  set y₂ : ZMod (3 ^ m) := syrWordZMod m l₂
  have hinv : ∀ k : ℕ, (2 : ZMod (3 ^ (m + 1))) ^ k * inv2ModThreePow (m + 1) ^ k = 1 := fun k => by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  have hcross :
      (2 : ZMod (3 ^ (m + 1))) ^ v₂ * (3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1) =
        (2 : ZMod (3 ^ (m + 1))) ^ v₁ * (3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1) := by
    have hm := congrArg (fun x => (2 : ZMod (3 ^ (m + 1))) ^ v₁ * (2 : ZMod (3 ^ (m + 1))) ^ v₂ * x) hcoll
    calc (2 : ZMod (3 ^ (m + 1))) ^ v₂ * (3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1)
        = (2 : ZMod (3 ^ (m + 1))) ^ v₂ *
            (((2 : ZMod (3 ^ (m + 1))) ^ v₁ * inv2ModThreePow (m + 1) ^ v₁) *
              (3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1)) := by rw [hinv v₁, one_mul]
      _ = (2 : ZMod (3 ^ (m + 1))) ^ v₁ * (2 : ZMod (3 ^ (m + 1))) ^ v₂ *
            (inv2ModThreePow (m + 1) ^ v₁ * (3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1)) := by ring
      _ = (2 : ZMod (3 ^ (m + 1))) ^ v₁ * (2 : ZMod (3 ^ (m + 1))) ^ v₂ *
            (inv2ModThreePow (m + 1) ^ v₂ * (3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1)) := hm
      _ = (2 : ZMod (3 ^ (m + 1))) ^ v₁ *
            (((2 : ZMod (3 ^ (m + 1))) ^ v₂ * inv2ModThreePow (m + 1) ^ v₂) *
              (3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1)) := by ring
      _ = (2 : ZMod (3 ^ (m + 1))) ^ v₁ * (3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1) := by
            rw [hinv v₂, one_mul]
  constructor
  · -- Reduce `hcross` modulo `3`: `2^{v₂} ≡ 2^{v₁} (mod 3)` => `v₁ % 2 = v₂ % 2`!
    have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    let proj1 : ZMod (3 ^ (m + 1)) →+* ZMod 3 := ZMod.castHom h3dvd (ZMod 3)
    have hmod3 := congrArg proj1 hcross
    have h30 : (3 : ZMod 3) = 0 := rfl
    simp only [map_mul, map_add, map_pow, map_ofNat, map_one, h30, zero_mul, zero_add, mul_one] at hmod3
    have hpow3 : ∀ k : ℕ, ((2 : ZMod 3) ^ k).val = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          rw [pow_succ]
          have h1 : ((2 : ZMod 3) ^ k * 2).val = (((2 : ZMod 3) ^ k).val * 2) % 3 := by
            rw [ZMod.val_mul]; rfl
          rw [h1, ih]
          split_ifs <;> omega
    have hv := congrArg ZMod.val hmod3
    rw [hpow3 v₂, hpow3 v₁] at hv
    split_ifs at hv <;> omega
  · intro hv12
    subst hv12
    have h3eq : ((3 * y₁.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
        ((3 * y₂.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hm := congrArg (fun x => (2 : ZMod (3 ^ (m + 1))) ^ v₁ * x) hcoll
      have hl : (2 : ZMod (3 ^ (m + 1))) ^ v₁ *
          (inv2ModThreePow (m + 1) ^ v₁ * (3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1)) =
          3 * (y₁.val : ZMod (3 ^ (m + 1))) + 1 := by rw [← mul_assoc, hinv v₁, one_mul]
      have hr : (2 : ZMod (3 ^ (m + 1))) ^ v₁ *
          (inv2ModThreePow (m + 1) ^ v₁ * (3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1)) =
          3 * (y₂.val : ZMod (3 ^ (m + 1))) + 1 := by rw [← mul_assoc, hinv v₁, one_mul]
      rw [hl, hr] at hm
      simpa [Nat.cast_add, Nat.cast_mul] using hm
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hlt1 : 3 * y₁.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₁; omega
    have hlt2 : 3 * y₂.val + 1 < 3 ^ (m + 1) := by have := ZMod.val_lt y₂; omega
    have hv := congrArg ZMod.val h3eq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, show y₁.val = y₂.val by omega]

/-! ### §5. Master Capstone Theorem -/

/-- **PHASE 25 PILLAR 1 MASTER CAPSTONE**:
bundles the complete unconditional `2`-adic `L ≤ 4` collision classification (`0` collisions for `L ≤ 3`,
exact 2-family `32,921/32,768` jump at `L = 4` + `1.89×` sharpened exponential blowup), the universal
exact `d = 2` trace factorization (`Tr((A_{n+1}^{(p)} T^k A_n^{(p)})^* ...) = L_n · τ₁(p,n) · τ₁(p,n+1)`),
the `2`-step Gram-trace Wall-1 barrier (`p = 1/2`) & subcritical contraction (`p < 1/2`), and the
`p`-parametric `V ≥ 1` measure supercritical blowup (`p > 1/2`) + `3`-adic wrap-around parity lock! -/
theorem wall_one_two_adic_classification_two_step_trace_barrier_and_subcritical_phase_master :
    (∀ (u v : List ℕ), u.length = 3 → v.length = 3 →
      (∀ x : ℚ, affineCompose u x = affineCompose v x) → u = v) ∧
    (∀ (u v : List ℕ), u.length = 4 → v.length = 4 →
      ((∀ x : ℚ, affineCompose u x = affineCompose v x) ↔
        u = v ∨
        (∃ a b : ℕ, (u = [a, 0, 4, b] ∧ v = [a + 1, 0, 1, b + 2]) ∨
          (u = [a + 1, 0, 1, b + 2] ∧ v = [a, 0, 4, b])) ∨
        (∃ a b : ℕ, (u = [a, 0, 6, b] ∧ v = [a + 2, 1, 1, b + 2]) ∨
          (u = [a + 2, 1, 1, b + 2] ∧ v = [a, 0, 6, b])))) ∧
    (∀ q : ℕ,
      (32921 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 ∧
      (32921 / 32768 : ℝ) ^ q ≤
        ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))),
      twoStepGramTraceP p n k =
        shellOpPGramTrace p n * shellOpPGramTrace p (n + 1) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) ∧
    (∀ (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))),
      twoStepGramTraceP (1 / 2) n k = twoStepGramTraceP (1 / 2) n 0 ∧
      twoStepGramTraceP (1 / 2) n 0 < ((2 * 3 ^ n : ℕ) : ℝ)) ∧
    (∀ (p : ℝ), 1 / 2 < p → p < 1 →
      Filter.Tendsto
        (fun m : ℕ => ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), (syrMeasureP p m z) ^ 2)
        Filter.atTop Filter.atTop) ∧
    (∀ (m v₁ v₂ : ℕ) (l₁ l₂ : List ℕ),
      syrWordZMod (m + 1) (l₁ ++ [v₁]) = syrWordZMod (m + 1) (l₂ ++ [v₂]) →
      v₁ % 2 = v₂ % 2 ∧ (v₁ = v₂ → syrWordZMod m l₁ = syrWordZMod m l₂)) :=
  ⟨fun _ _ hu hv h => shifted_v_ge_zero_len_three_injective hu hv h,
   fun _ _ hu hv => shifted_v_ge_zero_len_four_classification hu hv,
   fun q => ⟨shiftedSyrMeasure_l2_and_fourier_sharp_32921_blowup.1 q,
     shiftedSyrMeasure_l2_and_fourier_sharp_32921_blowup.2.1 q⟩,
   fun p _ _ n k => twoStepGramTraceP_exact_factorization p n k,
   fun n k => ⟨(twoStepGramTrace_true_eq_shifted n k).1, (twoStepGramTrace_true_eq_shifted n k).2.2⟩,
   fun _ hsup hp1 => (syrMeasureP_supercritical_l2_and_fourier_blowup (by linarith) hp1).2.2 hsup,
   fun m v₁ v₂ l₁ l₂ h => syrWordZMod_parity_lock_of_collision m v₁ v₂ l₁ l₂ h⟩

end WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase

end
