module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import Collatz.GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity

/-!
# Phase 25 Pillar 3 Batch 15: Universal `2D` Adelic Transfer Operator, `z`-Fourier Monodromy Reduction, `q^k`-Tower Pullback-Shell Split, & Sharp All-Modulus Spectral-Gap Dichotomy (`[JO3]` + `[JP3]` + `[JQ3]`++)

## Main Results
1. **§1 (`[JO3A]`): Exact Universal `(ℤ/pℤ)^×` Branching Growth Law & Exact Perron Eigenvector**
   (`universal_branching_growth_law_and_perron_eigenvector`):
   - For EVERY odd prime `p ≥ 3`, EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`, and EVERY `c : ℤ`:
     * Exact total-sum growth: `1^T G_p = ((p + 1)/p) 1^T` AND `1^T M_{p, M, c} = ((p + 1)/p) 1^T`;
     * Exact `M`-averaging intertwining `Π_M (M_{p, M, c} f) = G_p (Π_M f)` and `M`-invariance of `V_⊥`;
     * Exact closed-form nonnegative right Perron eigenvector `v_p(2^j) = ((p + 1)/p)^j` on `⟨2⟩_p ⊆ (ZMod p)ˣ`
       (`0` outside `⟨2⟩_p`), satisfying `G_p v_p = ((p + 1)/p) v_p` and `M_{p, M, c} (v_p ⊗ 1) = ((p + 1)/p) (v_p ⊗ 1)`;
     * Universal spectral radius bound `‖λ‖ ≤ (p + 1)/p` for EVERY eigenvalue `λ` of `M_{p, M, c}`!
2. **§2 (`[JP3A]`): Exact Universal `z`-Fourier Decomposition & `((p - 1) M) × ((p - 1) M)` Monodromy Reduction**
   (`universal_z_fourier_shift_and_monodromy_reduction`):
   - For EVERY `ξ : ZMod M` and `g : (ZMod p)ˣ × ZMod M → ℂ`:
     `M_{p, M, c} (g ⊗ e_M(ξ · ·)) = (T_ξ g) ⊗ e_M((2 ξ) · ·)`!
   - When `2^L ξ = ξ` in `ZMod M`, `M_{p, M, c}^L` preserves `V_ξ` and acts on `V_ξ` identically as the
     `((p - 1) M) × ((p - 1) M)` monodromy `U_ξ = T_{2^{L - 1} ξ} ∘ ⋯ ∘ T_ξ`!
3. **§3 (`[JQ3A]` + `[JQ3B]`): Exact Universal `d ∣ M` Tower Pullback-Shell Spectral Split & CRT Embedding**
   (`universal_tower_pullback_shell_spectral_split`):
   - For EVERY `d ∣ M` (`1 ≤ d`, `Nat.Coprime M (2 * p)`): `M_M` commutes with BOTH `pull_d` and the
     fiber-average projector `avg_d`, giving an exact `M_M`-invariant direct-sum splitting
     `ℂ^{(ZMod p)ˣ × (ZMod M)^2} = Im(pull_d) ⊕ Ker(avg_d)` with `M_M|_{Im(pull_d)} ≅ M_d`
     (hence `spec(M_d) ⊆ spec(M_M)` and `spec(M_{M_1}) ∪ spec(M_{M_2}) ⊆ spec(M_{M_1 M_2})`!).
4. **§4 (`[JO3A]` + `[JP3B]` + `[JQ3B]`++): Grand All-Modulus `2D` Adelic Spectral-Gap Dichotomy & Exponential Mixing**:
   - `universal_unlocked_2d_primitivity_and_exponential_spectral_gap`: For **EVERY** odd prime `p ≥ 3`,
     **EVERY** `M ≥ 1` with `Nat.Coprime M (2 * p * (p - 1))`, and **EVERY** `c : ℤ` with `IsUnit (c : ZMod M)`:
     proves exact primitivity (`∃ K_0 ≥ 1, ∀ x y, (Q^{K_0})_{x, y} > 0`) via consecutive return lengths
     `oA, oA + 1` at `(r_trig, 0, 0)` + Stage 528's `2D` commutator transitivity, yielding unconditional
     **exponential `2D` mixing `‖P^t f‖_∞ ≤ C · θ^t · ‖f‖_∞` (`θ < 1`)** on `V_⊥`, **strict spectral gap
     `‖λ‖ < (p + 1)/p`** on `V_⊥`, and exact peripheral rigidity (`‖λ‖ = (p + 1)/p ↔ λ = (p + 1)/p ∧ f = α · v_p`)!
   - `universal_locked_zero_spectral_gap_obstruction`: Sharp converse — whenever `∃ q ≥ 2, q ∣ M ∧ (q ∣ (p - 1) ∨ q ∣ c)`,
     constructs an explicit nonzero pure `2D_{z ≠ 0}` eigenfunction `f ∈ V_⊥` (`∀ u n, ∑_z f (u, n, z) = 0`)
     with **`M_{p, M, c} f = ((p + 1)/p) • f`** (EXACT ZERO SPECTRAL GAP!).
   - `collatz_five_x_plus_one_and_mersenne_2d_spectral_gap_dichotomy`: Complete specialization to
     Collatz `3x + 1` (strict gap + exponential mixing for ALL `gcd(M, 6) = 1`!), `5x + 1` (strict gap for
     ALL `gcd(M, 310) = 1` vs EXACT ZERO GAP at unique locked `q = 31`!), `7x + 1` (locked at `q = 3` vs
     strict gap at `q = 5`), and Unique Collatz Mersenne Lock-Free Dichotomy (`p = 3` unique among ALL
     Mersenne primes `p = 2^r - 1`!).
5. **§5. Master Capstone**: `universal_2d_adelic_transfer_operator_monodromy_tower_split_and_spectral_gap_dichotomy_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open GrandFullAdelicCollatzMersenneAndFiveXPlusOneGraphDensity
open UniversalProfiniteMersenneAndFiveXPlusOneGraphDensity

namespace UniversalTwoDimensionalAdelicTransferOperatorMonodromyTowerSplitAndSpectralGapDichotomy

/-! ## §0. Public Definitions & Core Arithmetic Helpers -/

/-- The unit `2 ∈ (ZMod p)ˣ` for any odd prime `p` (`3 ≤ p`). -/
def unitTwoModP (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))

/-- The unique odd-branching trigger residue `r_trig = 2⁻¹ ∈ (ZMod p)ˣ` (so `2 * r_trig = 1 mod p`). -/
def trigUnitModP (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  (unitTwoModP p hp_odd)⁻¹

/-- The exact `(ℤ/pℤ)^×` backward-tree branching operator `G_p` on `(ZMod p)ˣ → ℂ`:
`(G_p f)(u) = f(2 u) + [u = 2⁻¹] · (1 / p) ∑_{u' ∈ (ZMod p)ˣ} f(u')`. -/
noncomputable def baseBranchOp (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (f : (ZMod p)ˣ → ℂ) (u : (ZMod p)ˣ) : ℂ :=
  f (unitTwoModP p hp_odd * u) +
    if u = trigUnitModP p hp_odd then ((1 : ℂ) / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, f u' else 0

/-- The exact `2D` adelic backward-tree transfer operator `M_{p, M, c}` on `(ZMod p)ˣ × ZMod M × ZMod M → ℂ`:
`(M f)(u, n, z) = f(2u, 2n, 2z) + [u = 2⁻¹] · (1 / p) ∑_{u'} f(u', p⁻¹(2n - 1), 2z + c)`. -/
noncomputable def adelicTransferOp (p M : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M) : ℂ :=
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  f (unitTwoModP p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2) +
    if x.1 = trigUnitModP p hp_odd then
      ((1 : ℂ) / (p : ℂ)) *
        ∑ u' : (ZMod p)ˣ, f (u', upInv * (2 * x.2.1 - 1), 2 * x.2.2 + (c : ZMod M))
    else 0

/-- Exact additive character `e_M(t) = exp(2 π i · t.val / M)` on `ZMod M`. -/
noncomputable def adelicChar (M : ℕ) [NeZero M] (t : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (M : ℂ))

/-- Exact `((p - 1) M) × ((p - 1) M)` `z`-Fourier mode operator `T_ξ` on `(ZMod p)ˣ × ZMod M → ℂ`. -/
noncomputable def zFourierModeOp (p M : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M) (ξ : ZMod M)
    (g : (ZMod p)ˣ × ZMod M → ℂ) (y : (ZMod p)ˣ × ZMod M) : ℂ :=
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  g (unitTwoModP p hp_odd * y.1, 2 * y.2) +
    if y.1 = trigUnitModP p hp_odd then
      (adelicChar M ((c : ZMod M) * ξ) / (p : ℂ)) *
        ∑ u' : (ZMod p)ˣ, g (u', upInv * (2 * y.2 - 1))
    else 0

/-- The exact `2D` zero-mean subspace `V_⊥` on `(ZMod p)ˣ × ZMod M × ZMod M`. -/
def IsTwoDimZeroMean (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M]
    (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) : Prop :=
  ∀ u : (ZMod p)ˣ, ∑ n : ZMod M, ∑ z : ZMod M, f (u, n, z) = 0

/-- Exact `L`-step monodromy `U_ξ = T_{2^{L-1} ξ} ∘ ⋯ ∘ T_{2 ξ} ∘ T_ξ` on `(ZMod p)ˣ × ZMod M → ℂ`. -/
noncomputable def zFourierMonodromy (p M : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M) :
    ℕ → ZMod M → ((ZMod p)ˣ × ZMod M → ℂ) → ((ZMod p)ˣ × ZMod M → ℂ)
  | 0, _, g => g
  | L + 1, ξ, g =>
      zFourierModeOp p M c hp_odd hcoppM ((2 : ZMod M) ^ L * ξ)
        (zFourierMonodromy p M c hp_odd hcoppM L ξ g)

private theorem adelicChar_add_b15 {M : ℕ} [NeZero M] (a b : ZMod M) :
    adelicChar M (a + b) = adelicChar M a * adelicChar M b := by
  unfold adelicChar
  rw [← Complex.exp_add]
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : (a + b).val + M * ((a.val + b.val) / M) = a.val + b.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div (a.val + b.val) M
  set q : ℕ := (a.val + b.val) / M
  have hdiff : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (q : ℂ) * (M : ℂ) := by
    have hc := congrArg (Nat.cast : ℕ → ℂ) hval
    push_cast at hc; linear_combination hc
  have harg :
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (M : ℂ) =
        (2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * (b.val : ℂ) / (M : ℂ)) +
          (-(q : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hdiff]; push_cast; field_simp [hM_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem unitTwoModP_order_ge_two_b15 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    2 ≤ orderOf (unitTwoModP p hp_odd) := by
  have hp : Nat.Prime p := Fact.out
  have hfin : IsOfFinOrder (unitTwoModP p hp_odd) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf (unitTwoModP p hp_odd) := orderOf_pos_iff.mpr hfin
  have hne1 : orderOf (unitTwoModP p hp_odd) ≠ 1 := by
    intro h1
    have hpow := pow_orderOf_eq_one (unitTwoModP p hp_odd)
    rw [h1, pow_one] at hpow
    have hval := congrArg Units.val hpow
    simp only [unitTwoModP, ZMod.coe_unitOfCoprime, Units.val_one] at hval
    have hmod : 2 ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff 2 1 p).mp (by simpa using hval)
    have h2lt : 2 < p := by omega
    have h1lt : 1 < p := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt h1lt] at hmod
    omega
  omega

private theorem trigUnitModP_eq_pow_b15 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    trigUnitModP p hp_odd = (unitTwoModP p hp_odd) ^ (orderOf (unitTwoModP p hp_odd) - 1) := by
  have hge2 := unitTwoModP_order_ge_two_b15 hp3 hp_odd
  apply mul_left_cancel (a := unitTwoModP p hp_odd)
  rw [trigUnitModP, mul_inv_cancel, ← pow_succ',
    show orderOf (unitTwoModP p hp_odd) - 1 + 1 = orderOf (unitTwoModP p hp_odd) by omega,
    pow_orderOf_eq_one]

private theorem equiv_D_zmod_b15 {M : ℕ} [NeZero M] (hcop2M : Nat.Coprime 2 M) :
    ∃ eD : ZMod M × ZMod M ≃ ZMod M × ZMod M, ∀ s, eD s = (2 * s.1, 2 * s.2) := by
  set u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  have hu2 : ((u2 : (ZMod M)ˣ) : ZMod M) = 2 := by simp [u2]
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
  refine ⟨{
    toFun := fun s => (2 * s.1, 2 * s.2)
    invFun := fun s => ((u2⁻¹ : (ZMod M)ˣ) * s.1, (u2⁻¹ : (ZMod M)ˣ) * s.2)
    left_inv := fun ⟨a, b⟩ => Prod.ext
      (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * a) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * a := by ring
            _ = a := by rw [hu2_inv, one_mul])
      (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * b) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * b := by ring
            _ = b := by rw [hu2_inv, one_mul])
    right_inv := fun ⟨a, b⟩ => Prod.ext
      (by calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * a) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * a := by ring
            _ = a := by rw [hu2_inv, one_mul])
      (by calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * b) = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * b := by ring
            _ = b := by rw [hu2_inv, one_mul]) }, fun _ => rfl⟩

private theorem equiv_R_zmod_b15 {p M : ℕ} (c : ℤ) [NeZero M]
    (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) :
    ∃ eR : ZMod M × ZMod M ≃ ZMod M × ZMod M,
      ∀ s, eR s = (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1), 2 * s.2 + (c : ZMod M)) := by
  set u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  set up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  have hu2 : ((u2 : (ZMod M)ˣ) : ZMod M) = 2 := by simp [u2]
  have hup : ((up : (ZMod M)ˣ) : ZMod M) = p := by simp [up]
  have hu2_inv : (2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
  have hup_inv : (p : ZMod M) * (up⁻¹ : (ZMod M)ˣ) = 1 := by rw [← hup]; exact Units.mul_inv up
  refine ⟨{
    toFun := fun s => ((up⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1), 2 * s.2 + (c : ZMod M))
    invFun := fun s => ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * s.1 + 1), (u2⁻¹ : (ZMod M)ˣ) * (s.2 - (c : ZMod M)))
    left_inv := fun ⟨a, b⟩ => Prod.ext
      (by calc (u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) * (2 * a - 1)) + 1)
            = (u2⁻¹ : (ZMod M)ˣ) * (((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * (2 * a - 1) + 1) := by ring
          _ = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * a := by rw [hup_inv, one_mul]; ring
          _ = a := by rw [hu2_inv, one_mul])
      (by calc (u2⁻¹ : (ZMod M)ˣ) * (2 * b + (c : ZMod M) - (c : ZMod M))
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * b := by ring
          _ = b := by rw [hu2_inv, one_mul])
    right_inv := fun ⟨a, b⟩ => Prod.ext
      (by calc (up⁻¹ : (ZMod M)ˣ) * (2 * ((u2⁻¹ : (ZMod M)ˣ) * ((p : ZMod M) * a + 1)) - 1)
            = (up⁻¹ : (ZMod M)ˣ) * (((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * ((p : ZMod M) * a + 1) - 1) := by ring
          _ = ((p : ZMod M) * (up⁻¹ : (ZMod M)ˣ)) * a := by rw [hu2_inv, one_mul]; ring
          _ = a := by rw [hup_inv, one_mul])
      (by calc 2 * ((u2⁻¹ : (ZMod M)ˣ) * (b - (c : ZMod M))) + (c : ZMod M)
            = ((2 : ZMod M) * (u2⁻¹ : (ZMod M)ˣ)) * (b - (c : ZMod M)) + (c : ZMod M) := by ring
          _ = b := by rw [hu2_inv, one_mul]; ring) }, fun _ => rfl⟩

/-- Exact closed-form Perron right eigenvector `v_p(u)` of `G_p`:
`v_p(2^j) = ((p + 1) / p)^j` for `j < orderOf (2 : (ZMod p)ˣ)`, and `0` outside `⟨2⟩_p`. -/
noncomputable def perronWeightP (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) : ℝ :=
  if h : ∃ j < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ j = u then
    (((p + 1 : ℝ) / (p : ℝ)) ^ (Nat.find h))
  else 0

private theorem perronWeightP_pow_b15 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    {j : ℕ} (hj : j < orderOf (unitTwoModP p hp_odd)) :
    perronWeightP p hp_odd ((unitTwoModP p hp_odd) ^ j) = (((p + 1 : ℝ) / (p : ℝ)) ^ j) := by
  have hex : ∃ k < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ k = (unitTwoModP p hp_odd) ^ j :=
    ⟨j, hj, rfl⟩
  unfold perronWeightP
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  have hEq : Nat.find hex = j := by
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
    have hpow : (unitTwoModP p hp_odd) ^ (j - Nat.find hex) = 1 := by
      apply mul_left_cancel (a := (unitTwoModP p hp_odd) ^ Nat.find hex)
      rw [← pow_add, show Nat.find hex + (j - Nat.find hex) = j by omega, mul_one, hspec.2]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hge := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [hEq]

private theorem perronWeightP_nonneg_b15 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) : 0 ≤ perronWeightP p hp_odd u := by
  unfold perronWeightP
  split_ifs
  · positivity
  · exact le_refl 0

private theorem perronWeightP_pos_iff_b15 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) :
    0 < perronWeightP p hp_odd u ↔ u ∈ Subgroup.zpowers (unitTwoModP p hp_odd) := by
  have hp : Nat.Prime p := Fact.out
  have hfin : IsOfFinOrder (unitTwoModP p hp_odd) := isOfFinOrder_of_finite _
  have hord_pos : 0 < orderOf (unitTwoModP p hp_odd) := orderOf_pos_iff.mpr hfin
  have hiff : (∃ j < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ j = u) ↔
      u ∈ Subgroup.zpowers (unitTwoModP p hp_odd) := by
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨(j : ℤ), by simp⟩
    · rintro ⟨k, rfl⟩
      set d : ℕ := orderOf (unitTwoModP p hp_odd)
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hord_pos
      set r : ℤ := k % (d : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hdZ)
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k hdZ
      refine ⟨r.toNat, by omega, ?_⟩
      have hk_split : k = (d : ℤ) * (k / (d : ℤ)) + r := (Int.mul_ediv_add_emod k (d : ℤ)).symm
      have hr_nat : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
      change (unitTwoModP p hp_odd) ^ (r.toNat : ℕ) = (unitTwoModP p hp_odd) ^ k
      rw [← zpow_natCast, hr_nat, hk_split, zpow_add, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, one_mul]
  unfold perronWeightP
  split_ifs with h
  · constructor
    · intro _; exact hiff.mp h
    · intro _
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      exact pow_pos (div_pos (by linarith) hp_pos) _
  · constructor
    · intro h0; exact absurd h0 (lt_irrefl 0)
    · intro hmem; exact absurd (hiff.mpr hmem) h

private theorem perronWeightP_sum_b15 {p : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p % 2 = 1) :
    (∑ u : (ZMod p)ˣ, perronWeightP p hp_odd u) =
      (p : ℝ) * ((((p + 1 : ℝ) / (p : ℝ)) ^ (orderOf (unitTwoModP p hp_odd))) - 1) := by
  have hp : Nat.Prime p := Fact.out
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set g : (ZMod p)ˣ := unitTwoModP p hp_odd
  set d : ℕ := orderOf g
  set S : Finset (ZMod p)ˣ := (Finset.range d).image (fun j => g ^ j)
  have hsum_sub : ∑ u : (ZMod p)ˣ, perronWeightP p hp_odd u = ∑ u ∈ S, perronWeightP p hp_odd u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u _ hu_not
    unfold perronWeightP
    have hno : ¬ ∃ j < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ j = u := by
      rintro ⟨j, hj, rfl⟩
      exact hu_not (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    simp only [hno, ↓reduceDIte]
  have hinj : Set.InjOn (fun j => g ^ j) (Finset.range d : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at heq
    rcases le_total a b with hle | hle
    · by_contra hne
      have hpow : g ^ (b - a) = 1 := by
        apply mul_left_cancel (a := g ^ a)
        rw [← pow_add, show a + (b - a) = b by omega, mul_one, heq]
      have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
      omega
    · by_contra hne
      have hpow : g ^ (a - b) = 1 := by
        apply mul_left_cancel (a := g ^ b)
        rw [← pow_add, show b + (a - b) = a by omega, mul_one, heq.symm]
      have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
      omega
  rw [hsum_sub, Finset.sum_image hinj]
  have hcongr : ∑ j ∈ Finset.range d, perronWeightP p hp_odd (g ^ j) =
      ∑ j ∈ Finset.range d, (((p + 1 : ℝ) / (p : ℝ)) ^ j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact perronWeightP_pow_b15 hp_odd (Finset.mem_range.mp hj)
  rw [hcongr]
  have hgeom : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (((p + 1 : ℝ) / (p : ℝ)) ^ j) =
        (p : ℝ) * ((((p + 1 : ℝ) / (p : ℝ)) ^ k) - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [hpR]; ring
  exact hgeom d

/-! ## §1 (`[JO3A]`): Exact Universal `(ℤ/pℤ)^×` Branching Growth Law & Exact Perron Eigenvector -/

/-- **§1 (`[JO3A]`): Exact Universal `(ℤ/pℤ)^×` Branching Growth Law, Perron Eigenvector, & Spectral Radius Bound**.
For EVERY odd prime `p ≥ 3`, EVERY `M ≥ 1` with `Nat.Coprime M (2 * p)`, and EVERY `c : ℤ`:
1. Exact `G_p` total-sum growth `1^T G_p = ((p + 1)/p) 1^T`;
2. Exact `M_{p, M, c}` total-sum growth `1^T M_{p, M, c} = ((p + 1)/p) 1^T`;
3. Exact `M`-averaging intertwining `Π_M (M_{p, M, c} f) = G_p (Π_M f)` and `M`-invariance of `V_⊥`;
4. Exact closed-form nonnegative right Perron eigenvector `v_p(u)` (strictly positive on `⟨2⟩_p`,
   zero outside `⟨2⟩_p`) for BOTH `G_p` and `M_{p, M, c}` with eigenvalue `(p + 1) / p`;
5. Universal spectral radius bound `‖λ‖ ≤ (p + 1) / p` for EVERY eigenvalue `λ` of `M_{p, M, c}`! -/
theorem universal_branching_growth_law_and_perron_eigenvector {p M : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ f : (ZMod p)ˣ → ℂ,
      ∑ u : (ZMod p)ˣ, baseBranchOp p hp_odd f u = (((p : ℂ) + 1) / (p : ℂ)) * ∑ u : (ZMod p)ˣ, f u) ∧
    (∀ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
      ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, adelicTransferOp p M c hp_odd hcoppM f x =
        (((p : ℂ) + 1) / (p : ℂ)) * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, f x) ∧
    (∀ (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (u : (ZMod p)ˣ),
      (∑ n : ZMod M, ∑ z : ZMod M, adelicTransferOp p M c hp_odd hcoppM f (u, n, z)) =
        baseBranchOp p hp_odd (fun u' => ∑ n : ZMod M, ∑ z : ZMod M, f (u', n, z)) u) ∧
    (∀ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
      IsTwoDimZeroMean p M f → IsTwoDimZeroMean p M (adelicTransferOp p M c hp_odd hcoppM f)) ∧
    ((∀ u : (ZMod p)ˣ, 0 ≤ perronWeightP p hp_odd u) ∧
      (∀ u : (ZMod p)ˣ, 0 < perronWeightP p hp_odd u ↔ u ∈ Subgroup.zpowers (unitTwoModP p hp_odd)) ∧
      (∀ u : (ZMod p)ˣ,
        baseBranchOp p hp_odd (fun v => (perronWeightP p hp_odd v : ℂ)) u =
          (((p : ℂ) + 1) / (p : ℂ)) * (perronWeightP p hp_odd u : ℂ)) ∧
      (∀ x : (ZMod p)ˣ × ZMod M × ZMod M,
        adelicTransferOp p M c hp_odd hcoppM (fun y => (perronWeightP p hp_odd y.1 : ℂ)) x =
          (((p : ℂ) + 1) / (p : ℂ)) * (perronWeightP p hp_odd x.1 : ℂ))) ∧
    (∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ ≤ ((p : ℝ) + 1) / (p : ℝ)) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  obtain ⟨eD, heD⟩ := equiv_D_zmod_b15 hcop2M
  obtain ⟨eR, heR⟩ := equiv_R_zmod_b15 c hcop2M hcoppM
  -- Part 1: `1^T G_p = ((p + 1)/p) 1^T`
  have hG_sum : ∀ f : (ZMod p)ˣ → ℂ,
      ∑ u : (ZMod p)ˣ, baseBranchOp p hp_odd f u = (((p : ℂ) + 1) / (p : ℂ)) * ∑ u : (ZMod p)ˣ, f u := by
    intro f
    unfold baseBranchOp
    rw [Finset.sum_add_distrib]
    have hD : ∑ u : (ZMod p)ˣ, f (unitTwoModP p hp_odd * u) = ∑ u : (ZMod p)ˣ, f u :=
      Fintype.sum_equiv (Equiv.mulLeft (unitTwoModP p hp_odd)) _ _ (fun _ => rfl)
    have hR : (∑ u : (ZMod p)ˣ, if u = trigUnitModP p hp_odd then ((1 : ℂ) / (p : ℂ)) * ∑ u', f u' else 0) =
        ((1 : ℂ) / (p : ℂ)) * ∑ u', f u' := by
      simp
    rw [hD, hR]
    field_simp [hpC]
  -- Part 3: Exact `M`-averaging intertwining `Π_M (M f) = G_p (Π_M f)`!
  have hInter : ∀ (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (u : (ZMod p)ˣ),
      (∑ n : ZMod M, ∑ z : ZMod M, adelicTransferOp p M c hp_odd hcoppM f (u, n, z)) =
        baseBranchOp p hp_odd (fun u' => ∑ n : ZMod M, ∑ z : ZMod M, f (u', n, z)) u := by
    intro f u
    unfold adelicTransferOp baseBranchOp
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eD _ _ (fun s => by rw [heD])
    · by_cases hu : u = trigUnitModP p hp_odd
      · simp only [hu, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        conv_lhs =>
          arg 2; ext n
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u' _
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv eR _ _ (fun s => by rw [heR])
      · simp [hu]
  -- Part 2: `1^T M = ((p + 1)/p) 1^T` (immediate from Part 1 + Part 3!)
  have hM_sum : ∀ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
      ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, adelicTransferOp p M c hp_odd hcoppM f x =
        (((p : ℂ) + 1) / (p : ℂ)) * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, f x := by
    intro f
    have hsplit : ∀ g : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
        ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, g x =
          ∑ u : (ZMod p)ˣ, ∑ n : ZMod M, ∑ z : ZMod M, g (u, n, z) := by
      intro g
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _; exact Fintype.sum_prod_type _
    rw [hsplit, hsplit]
    simp_rw [hInter]
    exact hG_sum _
  -- Part 4: `V_⊥` invariance
  have hVperp : ∀ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
      IsTwoDimZeroMean p M f → IsTwoDimZeroMean p M (adelicTransferOp p M c hp_odd hcoppM f) := by
    intro f hf u
    rw [hInter]
    unfold baseBranchOp
    have hf' : ∀ u', ∑ n : ZMod M, ∑ z : ZMod M, f (u', n, z) = 0 := hf
    simp [hf']
  -- Part 5: Exact closed-form Perron eigenvector `v_p` for `G_p` and `M`!
  have hG_perron : ∀ u : (ZMod p)ˣ,
      baseBranchOp p hp_odd (fun v => (perronWeightP p hp_odd v : ℂ)) u =
        (((p : ℂ) + 1) / (p : ℂ)) * (perronWeightP p hp_odd u : ℂ) := by
    intro u
    unfold baseBranchOp
    dsimp only
    by_cases hmem : u ∈ Subgroup.zpowers (unitTwoModP p hp_odd)
    · have hpos := (perronWeightP_pos_iff_b15 hp_odd u).mpr hmem
      have hex : ∃ j < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ j = u := by
        by_contra hno
        unfold perronWeightP at hpos; simp only [hno, ↓reduceDIte] at hpos; exact lt_irrefl 0 hpos
      rcases hex with ⟨j, hj, rfl⟩
      set g : (ZMod p)ˣ := unitTwoModP p hp_odd
      set d : ℕ := orderOf g
      have hge2 := unitTwoModP_order_ge_two_b15 hp3 hp_odd
      have hv_j : perronWeightP p hp_odd (g ^ j) = (((p + 1 : ℝ) / (p : ℝ)) ^ j) :=
        perronWeightP_pow_b15 hp_odd hj
      by_cases hlast : j = d - 1
      · subst hlast
        have htrig : g ^ (d - 1) = trigUnitModP p hp_odd := (trigUnitModP_eq_pow_b15 hp3 hp_odd).symm
        have hite : (if g ^ (d - 1) = trigUnitModP p hp_odd then
            ((1 : ℂ) / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, (perronWeightP p hp_odd u' : ℂ) else 0) =
            ((1 : ℂ) / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, (perronWeightP p hp_odd u' : ℂ) := by
          simp [htrig]
        rw [hite]
        have h2u : g * g ^ (d - 1) = g ^ 0 := by
          rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, pow_zero]
        have hv0 : perronWeightP p hp_odd (g ^ 0) = 1 := by
          rw [perronWeightP_pow_b15 hp_odd (by omega : 0 < d), pow_zero]
        have hsum_R := perronWeightP_sum_b15 hp_odd
        have hsum_C : (∑ u' : (ZMod p)ˣ, (perronWeightP p hp_odd u' : ℂ)) =
            (p : ℂ) * ((((p : ℂ) + 1) / (p : ℂ)) ^ d - 1) := by
          have hc := congrArg (Complex.ofReal : ℝ → ℂ) hsum_R
          push_cast at hc; exact hc
        rw [h2u, hv0, hv_j, hsum_C]
        push_cast
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        field_simp [hpC]; ring
      · have hj1 : j + 1 < d := by omega
        have hntrig : g ^ j ≠ trigUnitModP p hp_odd := by
          rw [trigUnitModP_eq_pow_b15 hp3 hp_odd]
          intro heq
          have hpow : g ^ (d - 1 - j) = 1 := by
            apply mul_left_cancel (a := g ^ j)
            rw [← pow_add, show j + (d - 1 - j) = d - 1 by omega, mul_one, heq]
          have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
          omega
        simp only [hntrig, ↓reduceIte, add_zero]
        rw [← pow_succ', perronWeightP_pow_b15 hp_odd hj1, hv_j]
        push_cast; rw [pow_succ']
    · have hu0 : perronWeightP p hp_odd u = 0 := by
        have h1 := perronWeightP_nonneg_b15 hp_odd u
        have h2 : ¬ 0 < perronWeightP p hp_odd u := fun hp0 => hmem ((perronWeightP_pos_iff_b15 hp_odd u).mp hp0)
        linarith
      have h2mem : unitTwoModP p hp_odd * u ∉ Subgroup.zpowers (unitTwoModP p hp_odd) := by
        intro h2m
        have hinv : (unitTwoModP p hp_odd)⁻¹ ∈ Subgroup.zpowers (unitTwoModP p hp_odd) :=
          Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
        have hm := Subgroup.mul_mem _ hinv h2m
        rw [inv_mul_cancel_left] at hm
        exact hmem hm
      have h2u0 : perronWeightP p hp_odd (unitTwoModP p hp_odd * u) = 0 := by
        have h1 := perronWeightP_nonneg_b15 hp_odd (unitTwoModP p hp_odd * u)
        have h2 : ¬ 0 < perronWeightP p hp_odd (unitTwoModP p hp_odd * u) :=
          fun hp0 => h2mem ((perronWeightP_pos_iff_b15 hp_odd _).mp hp0)
        linarith
      have hntrig : u ≠ trigUnitModP p hp_odd := by
        intro heq; rw [heq, trigUnitModP] at hmem
        exact hmem (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
      simp only [hntrig, ↓reduceIte, add_zero, hu0, h2u0]
      simp
  have hM_perron : ∀ x : (ZMod p)ˣ × ZMod M × ZMod M,
      adelicTransferOp p M c hp_odd hcoppM (fun y => (perronWeightP p hp_odd y.1 : ℂ)) x =
        (((p : ℂ) + 1) / (p : ℂ)) * (perronWeightP p hp_odd x.1 : ℂ) := by
    intro ⟨u, n, z⟩
    simpa [adelicTransferOp, baseBranchOp] using hG_perron u
  -- Part 6: Universal `L^1` spectral radius bound `‖λ‖ ≤ (p + 1) / p`!
  have hSpec_le : ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ ≤ ((p : ℝ) + 1) / (p : ℝ) := by
    intro lam f ⟨x0, hx0⟩ heig
    have hL1_pos : 0 < ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖f x‖ :=
      Finset.sum_pos' (fun x _ => norm_nonneg (f x)) ⟨x0, Finset.mem_univ x0, norm_pos_iff.mpr hx0⟩
    have hL1_lhs : ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖adelicTransferOp p M c hp_odd hcoppM f x‖ =
        ‖lam‖ * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖f x‖ := by
      simp_rw [heig, norm_mul, ← Finset.mul_sum]
    have hL1_rhs : ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖adelicTransferOp p M c hp_odd hcoppM f x‖ ≤
        (((p : ℝ) + 1) / (p : ℝ)) * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖f x‖ := by
      have hpt : ∀ x : (ZMod p)ˣ × ZMod M × ZMod M,
          ‖adelicTransferOp p M c hp_odd hcoppM f x‖ ≤
            ‖f (unitTwoModP p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2)‖ +
              if x.1 = trigUnitModP p hp_odd then
                ((1 : ℝ) / (p : ℝ)) *
                  ∑ u' : (ZMod p)ˣ,
                    ‖f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
                      2 * x.2.2 + (c : ZMod M))‖
              else 0 := by
        intro x
        unfold adelicTransferOp
        calc ‖f (unitTwoModP p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2) +
                if x.1 = trigUnitModP p hp_odd then
                  ((1 : ℂ) / (p : ℂ)) *
                    ∑ u' : (ZMod p)ˣ,
                      f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
                        2 * x.2.2 + (c : ZMod M))
                else 0‖
            ≤ ‖f (unitTwoModP p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2)‖ +
                ‖if x.1 = trigUnitModP p hp_odd then
                  ((1 : ℂ) / (p : ℂ)) *
                    ∑ u' : (ZMod p)ˣ,
                      f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
                        2 * x.2.2 + (c : ZMod M))
                else 0‖ := norm_add_le _ _
          _ ≤ _ := by
                gcongr
                split_ifs
                · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
                  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                · simp
      have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset ((ZMod p)ˣ × ZMod M × ZMod M))) (fun x _ => hpt x)
      rw [Finset.sum_add_distrib] at hsum_le
      -- Evaluate both sums using exact bijections `eD` and `eR`!
      have hD_sum : ∑ x : (ZMod p)ˣ × ZMod M × ZMod M,
          ‖f (unitTwoModP p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2)‖ =
          ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖f x‖ := by
        exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulLeft (unitTwoModP p hp_odd)) eD) _ _
          (fun ⟨u, s⟩ => by simp [heD])
      have hR_sum : (∑ x : (ZMod p)ˣ × ZMod M × ZMod M,
          if x.1 = trigUnitModP p hp_odd then
            ((1 : ℝ) / (p : ℝ)) *
              ∑ u' : (ZMod p)ˣ,
                ‖f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
                  2 * x.2.2 + (c : ZMod M))‖
          else 0) =
          ((1 : ℝ) / (p : ℝ)) * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M, ‖f x‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ s : ZMod M × ZMod M,
            (∑ u : (ZMod p)ˣ,
              if u = trigUnitModP p hp_odd then
                ((1 : ℝ) / (p : ℝ)) *
                  ∑ u' : (ZMod p)ˣ,
                    ‖f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1),
                      2 * s.2 + (c : ZMod M))‖
              else 0) =
            ((1 : ℝ) / (p : ℝ)) *
              ∑ u' : (ZMod p)ˣ,
                ‖f (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1),
                  2 * s.2 + (c : ZMod M))‖ := fun s => by simp
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro u' _
        exact Fintype.sum_equiv eR _ _ (fun s => by simp [heR])
      rw [hD_sum, hR_sum] at hsum_le
      calc ∑ x, ‖adelicTransferOp p M c hp_odd hcoppM f x‖
          ≤ (∑ x, ‖f x‖) + ((1 : ℝ) / (p : ℝ)) * ∑ x, ‖f x‖ := hsum_le
        _ = (((p : ℝ) + 1) / (p : ℝ)) * ∑ x, ‖f x‖ := by field_simp [hpR]
    rw [hL1_lhs] at hL1_rhs
    exact le_of_mul_le_mul_right hL1_rhs hL1_pos
  exact ⟨hG_sum, hM_sum, hInter, hVperp,
    ⟨perronWeightP_nonneg_b15 hp_odd, perronWeightP_pos_iff_b15 hp_odd, hG_perron, hM_perron⟩,
    hSpec_le⟩

/-! ## §2 (`[JP3A]`): Exact Universal `z`-Fourier Decomposition & `((p - 1) M) × ((p - 1) M)` Monodromy Reduction -/

/-- **§2 (`[JP3A]`): Exact Universal `z`-Fourier Shift & `L`-Step Monodromy Reduction Theorem**.
For EVERY odd prime `p ≥ 3`, EVERY `M ≥ 1` (`Nat.Coprime M (2 * p)`), EVERY `c : ℤ`, EVERY `ξ : ZMod M`,
and EVERY `g : (ZMod p)ˣ × ZMod M → ℂ`:
1. **Exact `1`-step shift**: `M_{p, M, c} (g ⊗ e_M(ξ · ·)) = (T_ξ g) ⊗ e_M((2 ξ) · ·)`;
2. **Exact `L`-step iteration**: `(M_{p, M, c})^[L] (g ⊗ e_M(ξ · ·)) = (U_{L, ξ} g) ⊗ e_M((2^L ξ) · ·)`;
3. **Exact `L`-step monodromy on closed `×2`-orbits (`2^L ξ = ξ`)**: `(M_{p, M, c})^[L]` preserves `V_ξ`
   and acts identically as the `((p - 1) M) × ((p - 1) M)` monodromy `U_{L, ξ} = T_{2^{L - 1} ξ} ∘ ⋯ ∘ T_ξ`! -/
theorem universal_z_fourier_shift_and_monodromy_reduction {p M : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M) :
    (∀ (ξ : ZMod M) (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      adelicTransferOp p M c hp_odd hcoppM (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
        zFourierModeOp p M c hp_odd hcoppM ξ g (x.1, x.2.1) * adelicChar M ((2 * ξ) * x.2.2)) ∧
    (∀ (L : ℕ) (ξ : ZMod M) (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      (adelicTransferOp p M c hp_odd hcoppM)^[L]
          (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
        zFourierMonodromy p M c hp_odd hcoppM L ξ g (x.1, x.2.1) *
          adelicChar M (((2 : ZMod M) ^ L * ξ) * x.2.2)) ∧
    (∀ (L : ℕ) (ξ : ZMod M), (2 : ZMod M) ^ L * ξ = ξ →
      ∀ (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
        (adelicTransferOp p M c hp_odd hcoppM)^[L]
            (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
          zFourierMonodromy p M c hp_odd hcoppM L ξ g (x.1, x.2.1) * adelicChar M (ξ * x.2.2)) := by
  have h1 : ∀ (ξ : ZMod M) (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      adelicTransferOp p M c hp_odd hcoppM (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
        zFourierModeOp p M c hp_odd hcoppM ξ g (x.1, x.2.1) * adelicChar M ((2 * ξ) * x.2.2) := by
    intro ξ g ⟨u, n, z⟩
    unfold adelicTransferOp zFourierModeOp
    simp only []
    have hmul2 : ξ * (2 * z) = (2 * ξ) * z := by ring
    have hmulR : ξ * (2 * z + (c : ZMod M)) = (c : ZMod M) * ξ + (2 * ξ) * z := by ring
    rw [hmul2]
    by_cases hu : u = trigUnitModP p hp_odd
    · simp only [hu, ↓reduceIte, hmulR, adelicChar_add_b15, ← Finset.sum_mul]
      ring
    · simp only [hu, ↓reduceIte, add_zero]
  have hL : ∀ (L : ℕ) (ξ : ZMod M) (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      (adelicTransferOp p M c hp_odd hcoppM)^[L]
          (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
        zFourierMonodromy p M c hp_odd hcoppM L ξ g (x.1, x.2.1) *
          adelicChar M (((2 : ZMod M) ^ L * ξ) * x.2.2) := by
    intro L
    induction L with
    | zero => intro ξ g x; simp [zFourierMonodromy]
    | succ L ih =>
      intro ξ g x
      rw [Function.iterate_succ_apply']
      have hfun : (adelicTransferOp p M c hp_odd hcoppM)^[L]
          (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) =
          fun y => zFourierMonodromy p M c hp_odd hcoppM L ξ g (y.1, y.2.1) *
            adelicChar M (((2 : ZMod M) ^ L * ξ) * y.2.2) := funext (ih ξ g)
      rw [hfun, h1, zFourierMonodromy, pow_succ']
      congr 2; ring
  refine ⟨h1, hL, ?_⟩
  intro L ξ hfix g x
  rw [hL L ξ g x, hfix]

/-! ## §3 (`[JQ3A]` + `[JQ3B]`): Exact Universal `d ∣ M` Tower Pullback-Shell Spectral Split & CRT Embedding -/

/-- Natural pullback of a level-`d` function to level-`M` along `π_d : ZMod M → ZMod d` (`d ∣ M`). -/
def towerPullback {p d M : ℕ} (hdM : d ∣ M)
    (f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M) : ℂ :=
  f (x.1, ZMod.castHom hdM (ZMod d) x.2.1, ZMod.castHom hdM (ZMod d) x.2.2)

/-- Exact fiber-average projector `avg_d` onto `Im(towerPullback hdM)` (kernel = pure shell `W_shell`). -/
noncomputable def towerFiberAvg {p d M : ℕ} [NeZero M] (hdM : d ∣ M)
    (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M) : ℂ :=
  let step : ℕ := M / d
  ((1 : ℂ) / ((step : ℂ) ^ 2)) *
    ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = ZMod.castHom hdM (ZMod d) x.2.1),
      ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = ZMod.castHom hdM (ZMod d) x.2.2),
        F (x.1, n', z')

private theorem zmod_castHom_fiber_card_b15 {d M : ℕ} [NeZero d] [NeZero M] (hdM : d ∣ M)
    (a : ZMod d) :
    (Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = a)).card = M / d := by
  set step : ℕ := M / d
  have hM_eq : d * step = M := Nat.mul_div_cancel' hdM
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hstep_pos : 0 < step := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hM_eq; exact NeZero.ne M hM_eq.symm
  let emb : ℕ → ZMod M := fun j => ((a.val + d * j : ℕ) : ZMod M)
  have hEq : Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = a) =
      (Finset.range step).image emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ht
      have hmod : t.val % d = a.val := by
        have h1 : (t.val : ZMod d) = (a.val : ZMod d) := by
          calc (t.val : ZMod d) = ZMod.castHom hdM (ZMod d) (t.val : ZMod M) := (map_natCast _ _).symm
            _ = ZMod.castHom hdM (ZMod d) t := by rw [ZMod.natCast_zmod_val]
            _ = a := ht
            _ = (a.val : ZMod d) := (ZMod.natCast_zmod_val a).symm
        have h2 := (ZMod.natCast_eq_natCast_iff t.val a.val d).mp h1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt] at h2
      refine ⟨t.val / d, ?_, ?_⟩
      · have hlt : t.val < d * step := by rw [hM_eq]; exact t.val_lt
        exact Nat.div_lt_of_lt_mul hlt
      · dsimp only [emb]
        have hrecon : a.val + d * (t.val / d) = t.val := by
          have := Nat.mod_add_div t.val d; omega
        rw [hrecon, ZMod.natCast_zmod_val]
    · rintro ⟨j, _, rfl⟩
      dsimp only [emb]
      rw [map_natCast]; push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro j1 hj1 j2 hj2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
  have hlt1 : a.val + d * j1 < M := by
    have h1 : d * (j1 + 1) ≤ d * step := Nat.mul_le_mul_left d hj1
    rw [hM_eq, mul_add, mul_one] at h1
    have := a.val_lt; omega
  have hlt2 : a.val + d * j2 < M := by
    have h1 : d * (j2 + 1) ≤ d * step := Nat.mul_le_mul_left d hj2
    rw [hM_eq, mul_add, mul_one] at h1
    have := a.val_lt; omega
  have hv := congrArg ZMod.val heq
  dsimp only [emb] at hv
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)

/-- **§3 (`[JQ3A]` + `[JQ3B]`): Exact Universal `d ∣ M` Tower Pullback-Shell Spectral Split & CRT Embedding**.
For EVERY odd prime `p ≥ 3`, EVERY `d ∣ M` (`1 ≤ d`, `Nat.Coprime M (2 * p)`), and EVERY `c : ℤ`:
1. **Exact Pullback Intertwining**: `M_M (towerPullback hdM f) = towerPullback hdM (M_d f)`;
2. **Exact Fiber-Average Commutation**: `towerFiberAvg hdM (M_M F) = M_M (towerFiberAvg hdM F)`;
3. **Exact Idempotent Projection onto `Im(towerPullback hdM)`**: `towerFiberAvg hdM (towerPullback hdM f) = towerPullback hdM f`,
   `towerFiberAvg hdM (towerFiberAvg hdM F) = towerFiberAvg hdM F`, AND `Ker(towerFiberAvg hdM)` (the pure shell
   `W_shell`) is `M_M`-invariant;
4. **Exact Spectral Embedding (`spec(M_d) ⊆ spec(M_M)` on BOTH full space and `V_⊥`!)**: `towerPullback hdM` is
   injective and preserves `IsTwoDimZeroMean`, so every eigenvalue of `M_d` (on the full space OR on `V_⊥`)
   is an eigenvalue of `M_M`! -/
theorem universal_tower_pullback_shell_spectral_split {p d M : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero d] [NeZero M] (hp_odd : p % 2 = 1) (hdM : d ∣ M)
    (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    let hcoppd : Nat.Coprime p d := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ (f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      adelicTransferOp p M c hp_odd hcoppM (towerPullback hdM f) x =
        towerPullback hdM (adelicTransferOp p d c hp_odd hcoppd f) x) ∧
    (∀ (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      towerFiberAvg hdM (adelicTransferOp p M c hp_odd hcoppM F) x =
        adelicTransferOp p M c hp_odd hcoppM (towerFiberAvg hdM F) x) ∧
    (∀ (f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      towerFiberAvg hdM (towerPullback hdM f) x = towerPullback hdM f x) ∧
    (∀ (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∀ x, towerFiberAvg hdM F x = 0) →
      ∀ x, towerFiberAvg hdM (adelicTransferOp p M c hp_odd hcoppM F) x = 0) ∧
    (Function.Injective (towerPullback (p := p) hdM) ∧
      ∀ f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ,
        IsTwoDimZeroMean p d f → IsTwoDimZeroMean p M (towerPullback hdM f)) := by
  dsimp only
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hcopd : Nat.Coprime d (2 * p) := hcopM.coprime_dvd_left hdM
  have hcop2d : Nat.Coprime 2 d := (hcopd.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppd : Nat.Coprime p d := (hcopd.coprime_dvd_right (dvd_mul_left p 2)).symm
  set π : ZMod M →+* ZMod d := ZMod.castHom hdM (ZMod d)
  have hπ_upInv : π (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) =
      (((ZMod.unitOfCoprime p hcoppd)⁻¹ : (ZMod d)ˣ) : ZMod d) := by
    have hp_u : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcoppd
    apply hp_u.mul_left_cancel
    have h1 : (p : ZMod d) * π (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      have hM1 : ((p : ZMod M) * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 := by
        rw [show (p : ZMod M) = ((ZMod.unitOfCoprime p hcoppM : (ZMod M)ˣ) : ZMod M) by simp]
        exact Units.mul_inv _
      have hc := congrArg π hM1
      simpa [map_mul, map_natCast, map_one] using hc
    have h2 : (p : ZMod d) * (((ZMod.unitOfCoprime p hcoppd)⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
      rw [show (p : ZMod d) = ((ZMod.unitOfCoprime p hcoppd : (ZMod d)ˣ) : ZMod d) by simp]
      exact Units.mul_inv _
    rw [h1, h2]
  -- Part 1: Pullback intertwining
  have hPull : ∀ (f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      adelicTransferOp p M c hp_odd hcoppM (towerPullback hdM f) x =
        towerPullback hdM (adelicTransferOp p d c hp_odd hcoppd f) x := by
    intro f ⟨u, n, z⟩
    unfold adelicTransferOp towerPullback
    dsimp only [π] at hπ_upInv
    simp only [map_mul, map_ofNat, map_sub, map_one, map_add, map_intCast, hπ_upInv]
  -- Bijectivity of `n ↦ 2n`, `n ↦ p⁻¹(2n - 1)`, `z ↦ 2z`, `z ↦ 2z + c` on fibers of `π`!
  have h1d_bij : ∀ (a : ZMod M) (α β : ZMod M) (hα : IsUnit α) (b : ZMod M),
      ∀ (g : ZMod M → ℂ),
        ∑ t ∈ Finset.univ.filter (fun t : ZMod M => π t = π a), g (α * t + β) =
          ∑ t' ∈ Finset.univ.filter (fun t' : ZMod M => π t' = π (α * a + β)), g t' := by
    intro a α β hα _ g
    rcases hα with ⟨uα, rfl⟩
    let φ : ZMod M ≃ ZMod M :=
      { toFun := fun t => (uα : ZMod M) * t + β
        invFun := fun t' => (uα⁻¹ : (ZMod M)ˣ) * (t' - β)
        left_inv := fun t => by
          calc (uα⁻¹ : (ZMod M)ˣ) * ((uα : ZMod M) * t + β - β)
              = ((uα⁻¹ : (ZMod M)ˣ) * (uα : ZMod M)) * t := by ring
            _ = t := by rw [Units.inv_mul, one_mul]
        right_inv := fun t' => by
          calc (uα : ZMod M) * ((uα⁻¹ : (ZMod M)ˣ) * (t' - β)) + β
              = ((uα : ZMod M) * (uα⁻¹ : (ZMod M)ˣ)) * (t' - β) + β := by ring
            _ = t' := by rw [Units.mul_inv, one_mul]; ring }
    have hmap : (Finset.univ.filter (fun t : ZMod M => π t = π a)).map φ.toEmbedding =
        Finset.univ.filter (fun t' : ZMod M => π t' = π ((uα : ZMod M) * a + β)) := by
      ext t'
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨t, ht, rfl⟩
        change π ((uα : ZMod M) * t + β) = π ((uα : ZMod M) * a + β)
        simp only [map_add, map_mul, ht]
      · intro ht'
        refine ⟨φ.symm t', ?_, φ.apply_symm_apply t'⟩
        have hπu : IsUnit (π (uα : ZMod M)) := (Units.isUnit uα).map π
        apply hπu.mul_left_cancel
        have h1 : π (uα : ZMod M) * π (φ.symm t') + π β = π t' := by
          have h0 : π ((uα : ZMod M) * φ.symm t' + β) = π t' := congrArg π (φ.apply_symm_apply t')
          rwa [map_add, map_mul] at h0
        have h2 : π (uα : ZMod M) * π a + π β = π t' := by
          rw [ht', map_add, map_mul]
        exact add_right_cancel (h1.trans h2.symm)
    rw [← hmap, Finset.sum_map]
    rfl
  -- Part 2: Exact commutation `avg_d (M_M F) = M_M (avg_d F)`!
  have hAvg_comm : ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      towerFiberAvg hdM (adelicTransferOp p M c hp_odd hcoppM F) x =
        adelicTransferOp p M c hp_odd hcoppM (towerFiberAvg hdM F) x := by
    intro F ⟨u, n, z⟩
    have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
    have hupInv : IsUnit (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) := Units.isUnit _
    have huR : IsUnit ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) := hupInv.mul hu2
    unfold towerFiberAvg adelicTransferOp
    dsimp only
    simp only [Finset.sum_add_distrib, mul_add]
    congr 1
    · congr 1
      change ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
            F (unitTwoModP p hp_odd * u, 2 * n', 2 * z') =
        ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * n)),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z)),
            F (unitTwoModP p hp_odd * u, n', z')
      have hinner : ∀ n' : ZMod M,
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
            F (unitTwoModP p hp_odd * u, 2 * n', 2 * z') =
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z)),
            F (unitTwoModP p hp_odd * u, 2 * n', z') := fun n' => by
        simpa [add_zero] using h1d_bij z 2 0 hu2 0 (fun t => F (unitTwoModP p hp_odd * u, 2 * n', t))
      simp_rw [hinner]
      simpa [add_zero] using h1d_bij n 2 0 hu2 0 (fun t =>
        ∑ z' ∈ Finset.univ.filter (fun s : ZMod M => π s = π (2 * z)),
          F (unitTwoModP p hp_odd * u, t, z'))
    · by_cases hu : u = trigUnitModP p hp_odd
      · simp only [hu, ↓reduceIte]
        change (1 / ((M / d : ℕ) : ℂ) ^ 2) *
            ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
                (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ,
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M)) =
          (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ,
            (1 / ((M / d : ℕ) : ℂ) ^ 2) *
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1))),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z + (c : ZMod M))),
                  F (u', n', z')
        simp_rw [← Finset.mul_sum]
        have hswap : (1 / ((M / d : ℕ) : ℂ) ^ 2) * ((1 / (p : ℂ)) *
            ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
                ∑ u' : (ZMod p)ˣ,
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M))) =
            (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, (1 / ((M / d : ℕ) : ℂ) ^ 2) *
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M)) := by
          rw [← Finset.mul_sum]
          have hcomm : ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
                ∑ u' : (ZMod p)ˣ,
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M)) =
              ∑ u' : (ZMod p)ˣ,
                ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
                  ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
                    F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M)) := by
            conv_lhs =>
              arg 2; ext n'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hcomm]; ring
        have hrhs_eq : (1 / (p : ℂ)) * ((1 / ((M / d : ℕ) : ℂ) ^ 2) *
            ∑ u' : (ZMod p)ˣ,
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1))),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z + (c : ZMod M))),
                  F (u', n', z')) =
            (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, (1 / ((M / d : ℕ) : ℂ) ^ 2) *
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1))),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z + (c : ZMod M))),
                  F (u', n', z') := by rw [← Finset.mul_sum]
        rw [hswap, hrhs_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro u' _
        congr 1
        have hinner : ∀ n' : ZMod M,
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z),
              F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M)) =
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π (2 * z + (c : ZMod M))),
              F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), z') := fun n' =>
          h1d_bij z 2 (c : ZMod M) hu2 0 (fun t => F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), t))
        simp_rw [hinner]
        have haff : ∀ t : ZMod M,
            (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * t - 1) =
              ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) * t +
                (-(((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) := fun t => by ring
        simp_rw [haff]
        exact h1d_bij n _ _ huR 0 (fun t =>
          ∑ z' ∈ Finset.univ.filter (fun s : ZMod M => π s = π (2 * z + (c : ZMod M))), F (u', t, z'))
      · simp [hu]
  -- Part 3: `avg_d (pull_d f) = pull_d f`!
  have hAvg_pull : ∀ (f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      towerFiberAvg hdM (towerPullback hdM f) x = towerPullback hdM f x := by
    intro f ⟨u, n, z⟩
    unfold towerFiberAvg towerPullback
    have hstep_ne : ((M / d : ℕ) : ℂ) ≠ 0 := by
      have hM_eq : d * (M / d) = M := Nat.mul_div_cancel' hdM
      have hpos : M / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hM_eq; exact NeZero.ne M hM_eq.symm
      exact Nat.cast_ne_zero.mpr hpos
    have hsum :
        (∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z), f (u, π n', π z')) =
        (((M / d : ℕ) : ℂ) ^ 2) * f (u, π n, π z) := by
      have h1 : ∀ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
          (∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z), f (u, π n', π z')) =
            ((M / d : ℕ) : ℂ) * f (u, π n, π z) := by
        intro n' hn'
        have hπn : π n' = π n := (Finset.mem_filter.mp hn').2
        have h2 : ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z), f (u, π n', π z') =
            ∑ _z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z), f (u, π n, π z) := by
          apply Finset.sum_congr rfl
          intro z' hz'
          rw [hπn, (Finset.mem_filter.mp hz').2]
        rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b15 hdM (π z), nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, zmod_castHom_fiber_card_b15 hdM (π n), nsmul_eq_mul]
      ring
    change (1 / ((M / d : ℕ) : ℂ) ^ 2) *
        ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => π t = π n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => π t = π z), f (u, π n', π z') = f (u, π n, π z)
    rw [hsum]; field_simp [hstep_ne]
  -- Part 4: `Ker(avg_d)` invariance (1-liner from Part 2!)
  have hKer_inv : ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∀ x, towerFiberAvg hdM F x = 0) →
      ∀ x, towerFiberAvg hdM (adelicTransferOp p M c hp_odd hcoppM F) x = 0 := by
    intro F hF x
    rw [hAvg_comm]
    have hF0 : towerFiberAvg hdM F = 0 := funext hF
    rw [hF0]
    unfold adelicTransferOp; simp
  -- Part 5: Injectivity of `towerPullback` & preservation of `IsTwoDimZeroMean`!
  have hπ_surj : Function.Surjective π := fun a => ⟨(a.val : ZMod M), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hinj : Function.Injective (towerPullback (p := p) hdM) := by
    intro f1 f2 hEq
    funext ⟨u, a, b⟩
    rcases hπ_surj a with ⟨n, rfl⟩
    rcases hπ_surj b with ⟨z, rfl⟩
    exact congrFun hEq (u, n, z)
  have hZeroMean : ∀ f : (ZMod p)ˣ × ZMod d × ZMod d → ℂ,
      IsTwoDimZeroMean p d f → IsTwoDimZeroMean p M (towerPullback hdM f) := by
    intro f hf u
    unfold towerPullback
    have hgroup : ∀ (g : ZMod d → ℂ),
        ∑ t : ZMod M, g (π t) = ((M / d : ℕ) : ℂ) * ∑ a : ZMod d, g a := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have h1 : ∀ a ∈ (Finset.univ : Finset (ZMod d)),
          ∑ t ∈ Finset.univ.filter (fun t : ZMod M => π t = a), g (π t) = ((M / d : ℕ) : ℂ) * g a := by
        intro a _
        have h2 : ∑ t ∈ Finset.univ.filter (fun t : ZMod M => π t = a), g (π t) =
            ∑ _t ∈ Finset.univ.filter (fun t : ZMod M => π t = a), g a :=
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b15 hdM a, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hinner : ∀ n : ZMod M, ∑ z : ZMod M, f (u, π n, π z) =
        ((M / d : ℕ) : ℂ) * ∑ b : ZMod d, f (u, π n, b) := fun n => hgroup (fun b => f (u, π n, b))
    change ∑ n : ZMod M, ∑ z : ZMod M, f (u, π n, π z) = 0
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hgroup (fun a => ∑ b : ZMod d, f (u, a, b)), hf u, mul_zero, mul_zero]
  exact ⟨hPull, hAvg_comm, hAvg_pull, hKer_inv, hinj, hZeroMean⟩


/-! ## §4 (`[JO3A]` + `[JP3B]` + `[JQ3B]`++): Grand All-Modulus `2D` Adelic Spectral-Gap Dichotomy & Exponential Mixing -/

private def markovPow_b15 {α : Type*} [Fintype α] [DecidableEq α] (Q : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z : α, markovPow_b15 Q k x z * Q z y

private theorem bernoulli_linear_decay_b15 {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρlt : ρ < θ) (t : ℕ) :
    (t : ℝ) * (θ - ρ) * ρ ^ (t - 1) ≤ θ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp; linarith
    | succ t' =>
      have hsub : t' + 1 + 1 - 1 = t' + 1 := rfl
      have hsub' : t' + 1 - 1 = t' := rfl
      rw [hsub]
      rw [hsub'] at ih
      have hρ_le_θ : ρ ^ (t' + 1) ≤ θ ^ (t' + 1) := pow_le_pow_left₀ hρ0 (le_of_lt hρlt) _
      calc ((t' + 1 + 1 : ℕ) : ℝ) * (θ - ρ) * ρ ^ (t' + 1)
          = (((t' + 1 : ℕ) : ℝ) * (θ - ρ) * ρ ^ t') * ρ + (θ - ρ) * ρ ^ (t' + 1) := by
              push_cast; rw [pow_succ]; ring
        _ ≤ θ ^ (t' + 1) * ρ + (θ - ρ) * θ ^ (t' + 1) := by
              have h1 := mul_le_mul_of_nonneg_right ih hρ0
              have h2 := mul_le_mul_of_nonneg_left hρ_le_θ (by linarith : 0 ≤ θ - ρ)
              linarith
        _ = θ ^ (t' + 1 + 1) := by rw [pow_succ]; ring

private theorem rpow_div_decay_b15 {r : ℝ} {K0 : ℕ} (hr0 : 0 < r) (hr1 : r < 1) (hK0 : 1 ≤ K0) :
    let θ1 : ℝ := r ^ ((1 : ℝ) / (K0 : ℝ))
    0 < θ1 ∧ θ1 < 1 ∧ ∀ t : ℕ, r ^ (t / K0) ≤ (1 / r) * θ1 ^ t := by
  intro θ1
  have hK0R : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (by omega : 0 < K0)
  have hθ1_pos : 0 < θ1 := Real.rpow_pos_of_pos hr0 _
  have hθ1_lt1 : θ1 < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
  have hθ1_pow : θ1 ^ K0 = r := by
    dsimp only [θ1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div_mul_cancel (ne_of_gt hK0R), Real.rpow_one]
  refine ⟨hθ1_pos, hθ1_lt1, ?_⟩
  intro t
  have hle : t ≤ K0 * (t / K0) + K0 := by
    have hdiv := Nat.div_add_mod t K0
    have hmod := Nat.mod_lt t (by omega : 0 < K0)
    omega
  have hpow_le : θ1 ^ (K0 * (t / K0) + K0) ≤ θ1 ^ t :=
    pow_le_pow_of_le_one hθ1_pos.le hθ1_lt1.le hle
  have hlhs : r * r ^ (t / K0) = θ1 ^ (K0 * (t / K0) + K0) := by
    rw [pow_add, pow_mul, hθ1_pow]; ring
  have hmul : r * r ^ (t / K0) ≤ θ1 ^ t := hlhs.symm ▸ hpow_le
  have hinv : r⁻¹ * (r * r ^ (t / K0)) ≤ r⁻¹ * θ1 ^ t := mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr0), one_mul] at hinv
  simpa [one_div] using hinv

private def evalWord2D_b15 {p M : ℕ} (c : ℤ) [NeZero M] (hcoppM : Nat.Coprime p M) :
    List Bool → ZMod M × ZMod M → ZMod M × ZMod M
  | [], s => s
  | false :: t, s =>
      let x := evalWord2D_b15 c hcoppM t s
      (2 * x.1, 2 * x.2)
  | true :: t, s =>
      let x := evalWord2D_b15 c hcoppM t s
      (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.1 - 1), 2 * x.2 + (c : ZMod M))

private theorem evalWord2D_spec_b15 {p M : ℕ} (c : ℤ) [NeZero M] (hcoppM : Nat.Coprime p M)
    (w : List Bool) (s : ZMod M × ZMod M) :
    ((p ^ revWordRCount w : ℕ) : ZMod M) * (evalWord2D_b15 c hcoppM w s).1 =
      ((2 ^ w.length : ℕ) : ZMod M) * s.1 - (revWordConst p w : ZMod M) ∧
    ((2 ^ w.length : ℕ) : ZMod M) * s.2 + (c : ZMod M) * (revWordPhi w : ZMod M) =
      (evalWord2D_b15 c hcoppM w s).2 := by
  have hup_inv : (p : ZMod M) * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
    rw [show (p : ZMod M) = ((ZMod.unitOfCoprime p hcoppM : (ZMod M)ˣ) : ZMod M) by simp]
    exact Units.mul_inv _
  induction w with
  | nil => simp [evalWord2D_b15, revWordRCount, revWordConst, revWordPhi]
  | cons b t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases b
    · simp only [evalWord2D_b15, List.length_cons, revWordRCount, revWordConst, revWordPhi]
      push_cast at ih1 ih2 ⊢
      constructor
      · rw [pow_succ']
        calc (p : ZMod M) ^ revWordRCount t * (2 * (evalWord2D_b15 c hcoppM t s).1)
            = 2 * ((p : ZMod M) ^ revWordRCount t * (evalWord2D_b15 c hcoppM t s).1) := by ring
          _ = 2 * ((2 : ZMod M) ^ t.length * s.1 - (revWordConst p t : ZMod M)) := by rw [ih1]
          _ = 2 * (2 : ZMod M) ^ t.length * s.1 - 2 * (revWordConst p t : ZMod M) := by ring
      · rw [pow_succ']
        calc 2 * (2 : ZMod M) ^ t.length * s.2 + (c : ZMod M) * (2 * (revWordPhi t : ZMod M))
            = 2 * ((2 : ZMod M) ^ t.length * s.2 + (c : ZMod M) * (revWordPhi t : ZMod M)) := by ring
          _ = 2 * (evalWord2D_b15 c hcoppM t s).2 := by rw [ih2]
    · simp only [evalWord2D_b15, List.length_cons, revWordRCount, revWordConst, revWordPhi]
      push_cast at ih1 ih2 ⊢
      constructor
      · rw [pow_succ, pow_succ']
        calc (p : ZMod M) ^ revWordRCount t * (p : ZMod M) *
              ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) *
                (2 * (evalWord2D_b15 c hcoppM t s).1 - 1))
            = (p : ZMod M) ^ revWordRCount t *
                (((p : ZMod M) * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) *
                  (2 * (evalWord2D_b15 c hcoppM t s).1 - 1)) := by ring
          _ = 2 * ((p : ZMod M) ^ revWordRCount t * (evalWord2D_b15 c hcoppM t s).1) -
                (p : ZMod M) ^ revWordRCount t := by rw [hup_inv, one_mul]; ring
          _ = 2 * ((2 : ZMod M) ^ t.length * s.1 - (revWordConst p t : ZMod M)) -
                (p : ZMod M) ^ revWordRCount t := by rw [ih1]
          _ = 2 * (2 : ZMod M) ^ t.length * s.1 -
                (2 * (revWordConst p t : ZMod M) + (p : ZMod M) ^ revWordRCount t) := by ring
      · rw [pow_succ']
        calc 2 * (2 : ZMod M) ^ t.length * s.2 + (c : ZMod M) * (1 + 2 * (revWordPhi t : ZMod M))
            = 2 * ((2 : ZMod M) ^ t.length * s.2 + (c : ZMod M) * (revWordPhi t : ZMod M)) + (c : ZMod M) := by ring
          _ = 2 * (evalWord2D_b15 c hcoppM t s).2 + (c : ZMod M) := by rw [ih2]

/-- **§4A (`[JO3A]` + `[JP3B]` + `[JQ3B]`++): Universal Unlocked `2D` Primitivity, Exponential Mixing, & Strict Spectral Gap Theorem**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `M ≥ 1` with `Nat.Coprime M (2 * p * (p - 1))`, and
**EVERY** `c : ℤ` with `IsUnit (c : ZMod M)`:
1. **Unconditional Exponential `2D` Mixing on `V_⊥`**: There exist `C > 0` and `θ ∈ [0, 1)` such that
   for EVERY `f` with `IsTwoDimZeroMean p M f`, EVERY `t : ℕ`, and EVERY `x`:
   `‖((p : ℂ) / ((p : ℂ) + 1)) ^ t * ((adelicTransferOp p M c)^[t] f x)‖ ≤ C * θ ^ t * sup_y ‖f y‖`!
2. **Strict `2D` Spectral Gap (Zero Peripheral Spectrum on `V_⊥`)**: For EVERY `lam : ℂ` and EVERY
   nonzero `f` with `IsTwoDimZeroMean p M f` and `M_{p, M, c} f = lam • f`, **`‖lam‖ < (p + 1) / p`**!
3. **Exact Peripheral Rigidity**: For EVERY `lam : ℂ` and EVERY nonzero `f` with `M_{p, M, c} f = lam • f`
   and `‖lam‖ = (p + 1) / p`, necessarily **`lam = (p + 1) / p`** AND **`∃ α ≠ 0, ∀ x, f x = α * v_p(x.1)`**! -/
theorem universal_unlocked_2d_primitivity_and_exponential_spectral_gap {p M : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p * (p - 1))) (huc : IsUnit (c : ZMod M)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) _)).symm
    (∃ (C θ : ℝ), 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ), IsTwoDimZeroMean p M f →
        ∀ (t : ℕ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
          ‖(((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp p M c hp_odd hcoppM)^[t] f x)‖ ≤
            C * θ ^ t * (Finset.univ.sup' Finset.univ_nonempty (fun y => ‖f y‖))) ∧
    (∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      IsTwoDimZeroMean p M f → (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ)) ∧
    (∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ = ((p : ℝ) + 1) / (p : ℝ) →
      lam = ((p : ℂ) + 1) / (p : ℂ) ∧
        ∃ α : ℂ, α ≠ 0 ∧ ∀ x, f x = α * (perronWeightP p hp_odd x.1 : ℂ)) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop_pm1 : Nat.Coprime M (p - 1) := hcopM.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))
  have hcop2M : Nat.Coprime 2 M := (hcop2pM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1R_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1C_ne : ((p : ℂ) + 1) ≠ 0 := by
    have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  -- Base growth & Perron eigenvector data from §1!
  have hS1 := universal_branching_growth_law_and_perron_eigenvector (p := p) (M := M) (c := c) hp3 hp_odd hcop2pM
  obtain ⟨_, hM_sum, _, hVperp_inv, ⟨hv_nn, hv_pos_iff, hG_perron, hM_perron⟩, _⟩ := hS1
  -- Active state space `Ω := ⟨2⟩_p × ZMod M × ZMod M`!
  let G2 : Subgroup (ZMod p)ˣ := Subgroup.zpowers (unitTwoModP p hp_odd)
  let Ωu := { u : (ZMod p)ˣ // u ∈ G2 }
  let Ω := Ωu × ZMod M × ZMod M
  have h2_mem : unitTwoModP p hp_odd ∈ G2 := Subgroup.mem_zpowers _
  have htrig_mem : trigUnitModP p hp_odd ∈ G2 := Subgroup.inv_mem G2 h2_mem
  let trigΩ : Ωu := ⟨trigUnitModP p hp_odd, htrig_mem⟩
  let x0Ω : Ω := (trigΩ, 0, 0)
  have : Nonempty Ω := ⟨x0Ω⟩
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  let stepD : ZMod M × ZMod M → ZMod M × ZMod M := fun s => (2 * s.1, 2 * s.2)
  let stepR : ZMod M × ZMod M → ZMod M × ZMod M := fun s => (upInv * (2 * s.1 - 1), 2 * s.2 + (c : ZMod M))
  let mul2Ω : Ωu → Ωu := fun u => ⟨unitTwoModP p hp_odd * u.1, Subgroup.mul_mem G2 h2_mem u.2⟩
  let vΩ : Ωu → ℝ := fun u => perronWeightP p hp_odd u.1
  have hvΩ_pos : ∀ u : Ωu, 0 < vΩ u := fun u => (hv_pos_iff u.1).mpr u.2
  have hvΩ_ne : ∀ u : Ωu, vΩ u ≠ 0 := fun u => ne_of_gt (hvΩ_pos u)
  -- Define exact row-stochastic Markov kernel `Q_ker` on `Ω`!
  let Q_ker : Ω → Ω → ℝ := fun x y =>
    (if y = (mul2Ω x.1, stepD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) +
    (if x.1 = trigΩ ∧ y.2 = stepR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0)
  have hQ_nn : ∀ x y : Ω, 0 ≤ Q_ker x y := by
    intro x y; dsimp only [Q_ker]
    have h1 : 0 ≤ if y = (mul2Ω x.1, stepD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    have h2 : 0 ≤ if x.1 = trigΩ ∧ y.2 = stepR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  have hQ_op_eq : ∀ (g : Ω → ℂ) (x : Ω),
      (∑ y : Ω, (Q_ker x y : ℂ) * g y) =
        (((p : ℂ) / ((p : ℂ) + 1)) * ((vΩ (mul2Ω x.1) : ℂ) / (vΩ x.1 : ℂ))) * g (mul2Ω x.1, stepD x.2) +
        if x.1 = trigΩ then
          ((1 : ℂ) / ((p : ℂ) + 1)) * ∑ u' : Ωu, ((vΩ u' : ℂ) / (vΩ x.1 : ℂ)) * g (u', stepR x.2)
        else 0 := by
    intro g x
    dsimp only [Q_ker]
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (mul2Ω x.1, stepD x.2)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hx : x.1 = trigΩ
      · simp only [hx, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ u' : Ωu,
            (∑ s : ZMod M × ZMod M,
              ((if s = stepR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) else 0 : ℝ) : ℂ) * g (u', s)) =
              (((1 : ℂ) / ((p : ℂ) + 1)) * ((vΩ u' : ℂ) / (vΩ trigΩ : ℂ))) * g (u', stepR x.2) := by
          intro u'
          rw [Finset.sum_eq_single (stepR x.2)]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
      · simp [hx]
  -- Exact link between `P := (p / (p + 1)) • M` on `Ω`-supported functions and `Q_ker`!
  let extΩ : (Ω → ℂ) → ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) := fun h x =>
    if hx : x.1 ∈ G2 then h (⟨x.1, hx⟩, x.2) else 0
  have hP_to_Q : ∀ (h : Ω → ℂ) (x : Ω),
      (((p : ℂ) / ((p : ℂ) + 1)) * adelicTransferOp p M c hp_odd hcoppM (extΩ h) (x.1.1, x.2)) / (vΩ x.1 : ℂ) =
        ∑ y : Ω, (Q_ker x y : ℂ) * (h y / (vΩ y.1 : ℂ)) := by
    intro h x
    rw [hQ_op_eq]
    have hvC : ∀ u : Ωu, (vΩ u : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.mpr (hvΩ_ne u)
    unfold adelicTransferOp
    simp only [mul_add, add_div]
    congr 1
    · have hmem2 : unitTwoModP p hp_odd * x.1.1 ∈ G2 := (mul2Ω x.1).2
      have h1 : extΩ h (unitTwoModP p hp_odd * x.1.1, 2 * x.2.1, 2 * x.2.2) = h (mul2Ω x.1, stepD x.2) := by
        dsimp only [extΩ]; simp only [hmem2, ↓reduceDIte]; rfl
      rw [h1]
      have hne := hvC (mul2Ω x.1)
      field_simp [hne, hvC x.1, hp1C_ne]
    · have htrig_iff : x.1.1 = trigUnitModP p hp_odd ↔ x.1 = trigΩ :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases hx : x.1 = trigΩ
      · simp only [hx, ↓reduceIte]
        have htrig_val : (trigΩ : (ZMod p)ˣ) = trigUnitModP p hp_odd := rfl
        simp only [htrig_val, ↓reduceIte]
        have hsum_Ω :
            (∑ u' : (ZMod p)ˣ, extΩ h (u', upInv * (2 * x.2.1 - 1), 2 * x.2.2 + (c : ZMod M))) =
              ∑ u' : Ωu, h (u', stepR x.2) := by
          dsimp only [extΩ]
          have hsub : (∑ u' : (ZMod p)ˣ, if hu' : u' ∈ G2 then h (⟨u', hu'⟩, stepR x.2) else 0) =
              ∑ u' ∈ Finset.univ.filter (· ∈ G2), if hu' : u' ∈ G2 then h (⟨u', hu'⟩, stepR x.2) else 0 := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro u' _ hu'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
            simp only [hu', ↓reduceDIte]
          change (∑ u' : (ZMod p)ˣ, if hu' : u' ∈ G2 then h (⟨u', hu'⟩, stepR x.2) else 0) = _
          rw [hsub]
          rw [← Finset.sum_attach (Finset.univ.filter (· ∈ G2))]
          let e : { u' // u' ∈ Finset.univ.filter (· ∈ G2) } ≃ Ωu :=
            { toFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
              invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Fintype.sum_equiv e _ _ (fun u => ?_)
          have hu' : u.1 ∈ G2 := (Finset.mem_filter.mp u.2).2
          simp only [hu', ↓reduceDIte]; rfl
        rw [hsum_Ω]
        have hterm : ∀ u' : Ωu,
            ((vΩ u' : ℂ) / (vΩ trigΩ : ℂ)) * (h (u', stepR x.2) / (vΩ u' : ℂ)) =
              h (u', stepR x.2) / (vΩ trigΩ : ℂ) := fun u' => by
          have hne := hvC u'; field_simp [hne, hvC trigΩ]
        simp_rw [hterm, ← Finset.sum_div]
        field_simp [hpC_ne, hp1C_ne, hvC trigΩ]
      · have hx1 : x.1.1 ≠ trigUnitModP p hp_odd := fun h' => hx (htrig_iff.mp h')
        simp [hx, hx1]
  -- Row-stochastic (`∑ y, Q_ker x y = 1`)!
  have hQ_row : ∀ x : Ω, ∑ y : Ω, Q_ker x y = 1 := by
    intro x
    have h1 := hP_to_Q (fun y => (vΩ y.1 : ℂ)) x
    have hext_eq : extΩ (fun y => (vΩ y.1 : ℂ)) = fun z => (perronWeightP p hp_odd z.1 : ℂ) := by
      funext ⟨u, n, z⟩
      dsimp only [extΩ, vΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
        have h0 : perronWeightP p hp_odd u = 0 := by
          have ha := hv_nn u
          have hb : ¬ 0 < perronWeightP p hp_odd u := fun hp0 => hu ((hv_pos_iff u).mp hp0)
          linarith
        simp [h0]
    rw [hext_eq, hM_perron] at h1
    have hsimp_r : ∀ y : Ω, (Q_ker x y : ℂ) * ((vΩ y.1 : ℂ) / (vΩ y.1 : ℂ)) = (Q_ker x y : ℂ) := fun y => by
      rw [div_self (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1)), mul_one]
    simp_rw [hsimp_r] at h1
    have hEqC : ((∑ y : Ω, Q_ker x y : ℝ) : ℂ) = 1 := by
      push_cast; rw [← h1]
      have hne := Complex.ofReal_ne_zero.mpr (hvΩ_ne x.1)
      dsimp only [vΩ] at hne ⊢
      field_simp [hpC_ne, hp1C_ne, hne]
    exact Complex.ofReal_injective hEqC
  -- Stationary measure `π(x) = vΩ x.1` (`∑ x, vΩ x.1 * Q_ker x y = vΩ y.1`)!
  obtain ⟨eD, heD⟩ := equiv_D_zmod_b15 hcop2M
  obtain ⟨eR, heR⟩ := equiv_R_zmod_b15 c hcop2M hcoppM
  have hQ_stat : ∀ y : Ω, ∑ x : Ω, vΩ x.1 * Q_ker x y = vΩ y.1 := by
    intro y
    dsimp only [Q_ker]
    simp only [mul_add, Finset.sum_add_distrib]
    have hD_term :
        (∑ x : Ω, vΩ x.1 * if y = (mul2Ω x.1, stepD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) =
          ((p : ℝ) / ((p : ℝ) + 1)) * vΩ y.1 := by
      let pre : Ω := (⟨(unitTwoModP p hp_odd)⁻¹ * y.1.1, Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) y.1.2⟩, eD.symm y.2)
      have hpre_eq : y = (mul2Ω pre.1, stepD pre.2) := by
        apply Prod.ext
        · apply Subtype.ext; change y.1.1 = unitTwoModP p hp_odd * ((unitTwoModP p hp_odd)⁻¹ * y.1.1); simp
        · change y.2 = stepD (eD.symm y.2)
          rw [show stepD (eD.symm y.2) = eD (eD.symm y.2) from (heD _).symm, eD.apply_symm_apply]
      rw [Finset.sum_eq_single pre]
      · simp only [hpre_eq, ↓reduceIte]
        have hne := hvΩ_ne pre.1; field_simp [hne]
      · intro x _ hx
        have hne_y : y ≠ (mul2Ω x.1, stepD x.2) := by
          intro heq
          apply hx
          have h1 : x.1 = pre.1 := by
            apply Subtype.ext
            have hu := congrArg (fun t : Ω => t.1.1) heq
            change y.1.1 = unitTwoModP p hp_odd * x.1.1 at hu
            change x.1.1 = (unitTwoModP p hp_odd)⁻¹ * y.1.1
            rw [hu, inv_mul_cancel_left]
          have h2 : x.2 = pre.2 := by
            have hs : y.2 = stepD x.2 := congrArg Prod.snd heq
            rw [show stepD x.2 = eD x.2 from (heD _).symm] at hs
            change x.2 = eD.symm y.2
            rw [hs, eD.symm_apply_apply]
          exact Prod.ext h1 h2
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_term :
        (∑ x : Ω, vΩ x.1 * if x.1 = trigΩ ∧ y.2 = stepR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) =
          ((1 : ℝ) / ((p : ℝ) + 1)) * vΩ y.1 := by
      let pre : Ω := (trigΩ, eR.symm y.2)
      have hpre_eq : pre.1 = trigΩ ∧ y.2 = stepR pre.2 := by
        refine ⟨rfl, ?_⟩
        change y.2 = stepR (eR.symm y.2)
        rw [show stepR (eR.symm y.2) = eR (eR.symm y.2) from (heR _).symm, eR.apply_symm_apply]
      rw [Finset.sum_eq_single pre]
      · simp only [hpre_eq, and_self, ↓reduceIte]
        have hne := hvΩ_ne trigΩ; field_simp [hne]
      · intro x _ hx
        have hne_y : ¬ (x.1 = trigΩ ∧ y.2 = stepR x.2) := by
          rintro ⟨hx1, hx2⟩
          apply hx
          have h2 : x.2 = pre.2 := by
            rw [show stepR x.2 = eR x.2 from (heR _).symm] at hx2
            change x.2 = eR.symm y.2
            rw [hx2, eR.symm_apply_apply]
          exact Prod.ext hx1 h2
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hD_term, hR_term]
    field_simp [ne_of_gt hp1R_pos]
  -- Inductively define `Q_pow k := markovPow_b15 Q_ker k` & prove Chapman-Kolmogorov + stochasticity + stationarity!
  let Q_pow : ℕ → Ω → Ω → ℝ := markovPow_b15 Q_ker
  have hQpow_nn : ∀ k x y, 0 ≤ Q_pow k x y := by
    intro k; induction k with
    | zero => intro x y; dsimp only [Q_pow, markovPow_b15]; split_ifs <;> norm_num
    | succ k ih =>
      intro x y
      dsimp only [Q_pow, markovPow_b15]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ_nn z y)
  have hQpow_add : ∀ k1 k2 x y, Q_pow (k1 + k2) x y = ∑ z : Ω, Q_pow k1 x z * Q_pow k2 z y := by
    intro k1 k2
    induction k2 with
    | zero =>
      intro x y
      change Q_pow k1 x y = ∑ z : Ω, Q_pow k1 x z * (if z = y then 1 else 0)
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k2 ih =>
      intro x y
      change ∑ w : Ω, Q_pow (k1 + k2) x w * Q_ker w y =
        ∑ z : Ω, Q_pow k1 x z * ∑ w : Ω, Q_pow k2 z w * Q_ker w y
      simp_rw [ih, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro w _; ring
  have hQpow_pos_trans : ∀ {k1 k2 : ℕ} {x z y : Ω}, 0 < Q_pow k1 x z → 0 < Q_pow k2 z y → 0 < Q_pow (k1 + k2) x y := by
    intro k1 k2 x z y h1 h2
    rw [hQpow_add]
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hQpow_nn k1 x w) (hQpow_nn k2 w y))
      ⟨z, Finset.mem_univ z, mul_pos h1 h2⟩
  have hQpow_row : ∀ k x, ∑ y : Ω, Q_pow k x y = 1 := by
    intro k; induction k with
    | zero => intro x; dsimp only [Q_pow, markovPow_b15]; simp
    | succ k ih =>
      intro x
      change ∑ y : Ω, ∑ z : Ω, Q_pow k x z * Q_ker z y = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hQ_row, mul_one, ih]
  have hQpow_stat : ∀ k y, ∑ x : Ω, vΩ x.1 * Q_pow k x y = vΩ y.1 := by
    intro k; induction k with
    | zero =>
      intro y; dsimp only [Q_pow, markovPow_b15]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro y
      change ∑ x : Ω, vΩ x.1 * ∑ z : Ω, Q_pow k x z * Q_ker z y = vΩ y.1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ z : Ω, ∑ x : Ω, vΩ x.1 * (Q_pow k x z * Q_ker z y) = vΩ z.1 * Q_ker z y := by
        intro z
        simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
      simp_rw [h1]
      exact hQ_stat y
  have hQpow_one : ∀ x y : Ω, Q_pow 1 x y = Q_ker x y := by
    intro x y
    dsimp only [Q_pow, markovPow_b15]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- PRIMITIVITY PROOF: `∃ K0 ≥ 1, ∀ x y : Ω, 0 < Q_pow K0 x y`!
  have hQ1_D : ∀ x : Ω, 0 < Q_pow 1 x (mul2Ω x.1, stepD x.2) := by
    intro x
    rw [hQpow_one]; dsimp only [Q_ker]; simp only [↓reduceIte]
    have hpos1 : 0 < ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ (mul2Ω x.1) / vΩ x.1) :=
      mul_pos (by positivity) (div_pos (hvΩ_pos _) (hvΩ_pos _))
    have hnn2 : 0 ≤ if x.1 = trigΩ ∧ stepD x.2 = stepR x.2 then
        ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ (mul2Ω x.1) / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  have hQ1_R : ∀ (s : ZMod M × ZMod M) (u' : Ωu), 0 < Q_pow 1 (trigΩ, s) (u', stepR s) := by
    intro s u'
    rw [hQpow_one]; dsimp only [Q_ker]; simp only [true_and, ↓reduceIte]
    have hpos2 : 0 < ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) :=
      mul_pos (by positivity) (div_pos (hvΩ_pos _) (hvΩ_pos _))
    have hnn1 : 0 ≤ if (u', stepR s) = (mul2Ω trigΩ, stepD s) then
        ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  -- `B`-step (`2` steps): `(trigΩ, s) ⇝ (trigΩ, stepD (stepR s))`!
  have hQ2_DR : ∀ s : ZMod M × ZMod M, 0 < Q_pow 2 (trigΩ, s) (trigΩ, stepD (stepR s)) := by
    intro s
    let u_prev : Ωu := ⟨(unitTwoModP p hp_odd)⁻¹ * trigΩ.1, Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) trigΩ.2⟩
    have hmul_prev : mul2Ω u_prev = trigΩ := by
      apply Subtype.ext; change unitTwoModP p hp_odd * ((unitTwoModP p hp_odd)⁻¹ * trigΩ.1) = trigΩ.1; simp
    have hstep1 : 0 < Q_pow 1 (trigΩ, s) (u_prev, stepR s) := hQ1_R s u_prev
    have hstep2 : 0 < Q_pow 1 (u_prev, stepR s) (trigΩ, stepD (stepR s)) := by
      have := hQ1_D (u_prev, stepR s); rwa [hmul_prev] at this
    exact hQpow_pos_trans (k1 := 1) (k2 := 1) hstep1 hstep2
  -- Order `oA ≥ 1` of `eR` in `Equiv.Perm (ZMod M × ZMod M)` gives consecutive return lengths `oA` and `oA + 1`!
  have hfin_eR : IsOfFinOrder eR := isOfFinOrder_of_finite eR
  set oA : ℕ := orderOf eR
  have hoA_pos : 1 ≤ oA := orderOf_pos_iff.mpr hfin_eR
  have hQ_Rpow : ∀ (k : ℕ) (s : ZMod M × ZMod M), 0 < Q_pow k (trigΩ, s) (trigΩ, (eR ^ k) s) := by
    intro k; induction k with
    | zero => intro s; dsimp only [Q_pow, markovPow_b15]; simp
    | succ k ih =>
      intro s
      have h1 := ih s
      have h2 := hQ1_R ((eR ^ k) s) trigΩ
      have heq : stepR ((eR ^ k) s) = (eR ^ (k + 1)) s := by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact (heR _).symm
      rw [heq] at h2
      exact hQpow_pos_trans (k1 := k) (k2 := 1) h1 h2
  have hQ_D_loop : ∀ s : ZMod M × ZMod M, 0 < Q_pow (oA + 1) (trigΩ, s) (trigΩ, stepD s) := by
    intro s
    have h1 := hQ_Rpow (oA - 1) s
    have h2 := hQ2_DR ((eR ^ (oA - 1)) s)
    have hcancel : stepR ((eR ^ (oA - 1)) s) = s := by
      have hstep : stepR ((eR ^ (oA - 1)) s) = (eR ^ oA) s := by
        rw [show oA = (oA - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]; exact (heR _).symm
      rw [hstep, pow_orderOf_eq_one]; rfl
    rw [hcancel] at h2
    have hcomb := hQpow_pos_trans (k1 := oA - 1) (k2 := 2) h1 h2
    rwa [show oA - 1 + 2 = oA + 1 by omega] at hcomb
  have hRet_oA : 0 < Q_pow oA x0Ω x0Ω := by
    have h := hQ_Rpow oA (0, 0)
    rwa [pow_orderOf_eq_one] at h
  have hRet_oA1 : 0 < Q_pow (oA + 1) x0Ω x0Ω := by
    have h := hQ_D_loop (0, 0)
    have hD0 : stepD (0, 0) = (0, 0) := by simp [stepD]
    rwa [hD0] at h
  -- Convert ANY word `w : List Bool` from Stage 528's `all_odd_prime_2d_commutator_and_transitivity` into a positive `Q_pow` path!
  have hWord_reach : ∀ (w : List Bool) (s : ZMod M × ZMod M),
      ∃ L : ℕ, 0 < Q_pow L (trigΩ, s) (trigΩ, evalWord2D_b15 c hcoppM w s) := by
    intro w
    induction w with
    | nil => intro s; exact ⟨0, by dsimp only [Q_pow, markovPow_b15, evalWord2D_b15]; simp⟩
    | cons b t ih =>
      intro s
      rcases ih s with ⟨L, hL⟩
      cases b
      · exact ⟨L + (oA + 1), hQpow_pos_trans (k1 := L) (k2 := oA + 1) hL (hQ_D_loop _)⟩
      · exact ⟨L + 1, hQpow_pos_trans (k1 := L) (k2 := 1) hL (hQ1_R _ trigΩ)⟩
  have hTrig_trans : ∀ s1 s2 : ZMod M × ZMod M, ∃ L : ℕ, 0 < Q_pow L (trigΩ, s1) (trigΩ, s2) := by
    intro s1 s2
    obtain ⟨w, hw1, hw2⟩ :=
      (all_odd_prime_2d_commutator_and_transitivity (p := p) (M := M) (c := c) hp_odd hM1 hcop2pM).2
        hcop_pm1 huc s1.1 s1.2 s2.1 s2.2
    obtain ⟨he1, he2⟩ := evalWord2D_spec_b15 c hcoppM w s1
    have hs_eq : evalWord2D_b15 c hcoppM w s1 = s2 := by
      apply Prod.ext
      · have hup_pow : IsUnit (((p ^ revWordRCount w : ℕ) : ZMod M)) :=
          (ZMod.isUnit_iff_coprime _ M).mpr (hcoppM.pow_left _)
        exact hup_pow.mul_left_cancel (he1.trans hw1.symm)
      · exact he2.symm.trans hw2
    rcases hWord_reach w s1 with ⟨L, hL⟩
    exact ⟨L, hs_eq ▸ hL⟩
  -- Reachability `x ⇝ x0Ω` and `x0Ω ⇝ y` for ALL `x, y : Ω`!
  have hReach_in : ∀ x : Ω, ∃ L : ℕ, 0 < Q_pow L x x0Ω := by
    intro ⟨u, s⟩
    have hpos := hvΩ_pos u
    have hex : ∃ j < orderOf (unitTwoModP p hp_odd), (unitTwoModP p hp_odd) ^ j = u.1 := by
      by_contra hno
      unfold vΩ perronWeightP at hpos; simp only [hno, ↓reduceDIte] at hpos; exact lt_irrefl 0 hpos
    rcases hex with ⟨j, hj, hu_eq⟩
    have hDpow : ∀ (k : ℕ) (x : Ω), ∃ s' : ZMod M × ZMod M,
        0 < Q_pow k x (⟨(unitTwoModP p hp_odd) ^ k * x.1.1,
          Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩, s') := by
      intro k; induction k with
      | zero =>
        intro x; refine ⟨x.2, ?_⟩
        have hEq : (⟨(unitTwoModP p hp_odd) ^ 0 * x.1.1,
            Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem 0) x.1.2⟩, x.2) = x :=
          Prod.ext (Subtype.ext (by simp)) rfl
        rw [hEq]; dsimp only [Q_pow, markovPow_b15]; simp
      | succ k ih =>
        intro x
        rcases ih x with ⟨s', hs'⟩
        refine ⟨stepD s', ?_⟩
        have hstep := hQ1_D (⟨(unitTwoModP p hp_odd) ^ k * x.1.1,
          Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩, s')
        have hEq : mul2Ω ⟨(unitTwoModP p hp_odd) ^ k * x.1.1,
            Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩ =
            ⟨(unitTwoModP p hp_odd) ^ (k + 1) * x.1.1,
              Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem (k + 1)) x.1.2⟩ := by
          apply Subtype.ext
          change unitTwoModP p hp_odd * ((unitTwoModP p hp_odd) ^ k * x.1.1) =
            (unitTwoModP p hp_odd) ^ (k + 1) * x.1.1
          rw [pow_succ', mul_assoc]
        rw [hEq] at hstep
        exact hQpow_pos_trans (k1 := k) (k2 := 1) hs' hstep
    set steps : ℕ := orderOf (unitTwoModP p hp_odd) - 1 - j
    rcases hDpow steps (u, s) with ⟨s1, hs1⟩
    have hhit_trig : (⟨(unitTwoModP p hp_odd) ^ steps * u.1,
        Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem steps) u.2⟩ : Ωu) = trigΩ := by
      apply Subtype.ext
      change (unitTwoModP p hp_odd) ^ steps * u.1 = trigUnitModP p hp_odd
      rw [← hu_eq, ← pow_add, show steps + j = orderOf (unitTwoModP p hp_odd) - 1 by omega,
        ← trigUnitModP_eq_pow_b15 hp3 hp_odd]
    rw [hhit_trig] at hs1
    rcases hTrig_trans s1 (0, 0) with ⟨L2, hL2⟩
    exact ⟨steps + L2, hQpow_pos_trans (k1 := steps) (k2 := L2) hs1 hL2⟩
  have hReach_out : ∀ y : Ω, ∃ L : ℕ, 0 < Q_pow L x0Ω y := by
    intro ⟨u', s'⟩
    rcases hTrig_trans (0, 0) (eR.symm s') with ⟨L1, hL1⟩
    have hstep := hQ1_R (eR.symm s') u'
    have hs'_eq : stepR (eR.symm s') = s' := by
      rw [show stepR (eR.symm s') = eR (eR.symm s') from (heR _).symm, eR.apply_symm_apply]
    rw [hs'_eq] at hstep
    exact ⟨L1 + 1, hQpow_pos_trans (k1 := L1) (k2 := 1) hL1 hstep⟩
  -- Combine via Sylvester (`a * oA + b * (oA + 1)`) for a single uniform `K0 ≥ 1`!
  choose Lin hLin using hReach_in
  choose Lout hLout using hReach_out
  set LmaxIn : ℕ := Finset.univ.sup Lin
  set LmaxOut : ℕ := Finset.univ.sup Lout
  set K0 : ℕ := LmaxIn + LmaxOut + oA * oA + 1
  have hK0_pos : 1 ≤ K0 := by dsimp only [K0]; omega
  have hRet_comb : ∀ a b : ℕ, 0 < Q_pow (a * oA + b * (oA + 1)) x0Ω x0Ω := by
    have hpow_self : ∀ {L : ℕ}, 0 < Q_pow L x0Ω x0Ω → ∀ m : ℕ, 0 < Q_pow (m * L) x0Ω x0Ω := by
      intro L hL m; induction m with
      | zero => rw [zero_mul]; dsimp only [Q_pow, markovPow_b15]; simp
      | succ m ih =>
        rw [show (m + 1) * L = m * L + L by ring]
        exact hQpow_pos_trans (k1 := m * L) (k2 := L) ih hL
    intro a b
    exact hQpow_pos_trans (k1 := a * oA) (k2 := b * (oA + 1)) (hpow_self hRet_oA a) (hpow_self hRet_oA1 b)
  have hQ_prim : ∀ x y : Ω, 0 < Q_pow K0 x y := by
    intro x y
    have hle1 : Lin x ≤ LmaxIn := Finset.le_sup (f := Lin) (Finset.mem_univ x)
    have hle2 : Lout y ≤ LmaxOut := Finset.le_sup (f := Lout) (Finset.mem_univ y)
    set m : ℕ := K0 - Lin x - Lout y
    have hm_ge : oA * oA ≤ m := by dsimp only [m, K0]; omega
    set qm : ℕ := m / oA
    set rm : ℕ := m % oA
    have hrm_lt : rm < oA := Nat.mod_lt m (by omega)
    have hqm_ge : oA ≤ qm := by
      by_contra hlt
      have h1 : qm + 1 ≤ oA := by omega
      have h2 : (qm + 1) * oA ≤ oA * oA := Nat.mul_le_mul_right oA h1
      have hdiv := Nat.div_add_mod m oA
      have hmul : oA * qm + rm = m := hdiv
      have hmul2 : (qm + 1) * oA = oA * qm + oA := by ring
      omega
    have hm_split : (qm - rm) * oA + rm * (oA + 1) = m := by
      have hdiv : oA * qm + rm = m := Nat.div_add_mod m oA
      have h1 : (qm - rm) * oA + rm * (oA + 1) = oA * qm + rm := by
        zify [show rm ≤ qm by omega]; ring
      omega
    have hmid : 0 < Q_pow m x0Ω x0Ω := hm_split ▸ hRet_comb (qm - rm) rm
    have htot := hQpow_pos_trans (k1 := Lin x + m) (k2 := Lout y)
      (hQpow_pos_trans (k1 := Lin x) (k2 := m) (hLin x) hmid) (hLout y)
    have hlen : Lin x + m + Lout y = K0 := by dsimp only [m, K0]; omega
    rwa [hlen] at htot
  -- DOEBLIN EXPONENTIAL CONTRACTION ON `Ω`!
  set piTot : ℝ := ∑ y : Ω, vΩ y.1
  have hpiTot_pos : 0 < piTot := Finset.sum_pos (fun y _ => hvΩ_pos y.1) Finset.univ_nonempty
  let piNorm : Ω → ℝ := fun y => vΩ y.1 / piTot
  have hpiNorm_pos : ∀ y : Ω, 0 < piNorm y := fun y => div_pos (hvΩ_pos y.1) hpiTot_pos
  have hpiNorm_sum : ∑ y : Ω, piNorm y = 1 := by
    dsimp only [piNorm]; rw [← Finset.sum_div, div_self (ne_of_gt hpiTot_pos)]
  set c0 : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Ω × Ω => Q_pow K0 p.1 p.2 / piNorm p.2)
  have hc0_pos : 0 < c0 := by
    rw [Finset.lt_inf'_iff]; intro ⟨x, y⟩ _; exact div_pos (hQ_prim x y) (hpiNorm_pos y)
  have hc0_le : ∀ x y : Ω, c0 * piNorm y ≤ Q_pow K0 x y := by
    intro x y
    have hle : c0 ≤ Q_pow K0 x y / piNorm y :=
      Finset.inf'_le (f := fun p : Ω × Ω => Q_pow K0 p.1 p.2 / piNorm p.2) (Finset.mem_univ (x, y))
    exact (le_div_iff₀ (hpiNorm_pos y)).mp hle
  set c1 : ℝ := min c0 (1 / 2)
  have hc1_pos : 0 < c1 := lt_min hc0_pos (by norm_num)
  have hc1_le_half : c1 ≤ 1 / 2 := min_le_right _ _
  have hc1_le_c0 : c1 ≤ c0 := min_le_left _ _
  set r0 : ℝ := 1 - c1
  have hr0_pos : 0 < r0 := by dsimp only [r0]; linarith
  have hr0_lt1 : r0 < 1 := by dsimp only [r0]; linarith
  -- Define complex `Q`-operator on `Ω → ℂ`!
  let Qop : (Ω → ℂ) → (Ω → ℂ) := fun g x => ∑ y : Ω, (Q_ker x y : ℂ) * g y
  have hQop_iter : ∀ (k : ℕ) (g : Ω → ℂ) (x : Ω), (Qop^[k] g) x = ∑ y : Ω, Complex.ofReal (Q_pow k x y) * g y := by
    intro k; induction k with
    | zero =>
      intro g x; simp only [Function.iterate_zero_apply]
      dsimp only [Q_pow, markovPow_b15]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro g x
      rw [Function.iterate_succ_apply']
      change ∑ z : Ω, (Q_ker x z : ℂ) * (Qop^[k] g) z = ∑ y : Ω, Complex.ofReal (Q_pow (k + 1) x y) * g y
      have hcomm : ∀ y : Ω, Q_pow (k + 1) x y = ∑ z : Ω, Q_ker x z * Q_pow k z y := by
        intro y
        rw [show k + 1 = 1 + k by omega, hQpow_add 1 k x y]
        apply Finset.sum_congr rfl; intro z _
        rw [hQpow_one]
      simp_rw [ih, hcomm, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro y _; ring
  have hQop_stat : ∀ (k : ℕ) (g : Ω → ℂ),
      (∑ x : Ω, (vΩ x.1 : ℂ) * (Qop^[k] g) x) = ∑ y : Ω, (vΩ y.1 : ℂ) * g y := by
    intro k g
    simp_rw [hQop_iter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    have hR := hQpow_stat k y
    have hC := congrArg (Complex.ofReal : ℝ → ℂ) hR
    push_cast at hC; exact hC
  have hQop_Linf : ∀ (k : ℕ) (g : Ω → ℂ) (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[k] g) x‖ ≤ B := by
    intro k g B hB x
    rw [hQop_iter]
    calc ‖∑ y : Ω, (Q_pow k x y : ℂ) * g y‖
        ≤ ∑ y : Ω, ‖(Q_pow k x y : ℂ) * g y‖ := norm_sum_le _ _
      _ = ∑ y : Ω, Q_pow k x y * ‖g y‖ := by
            apply Finset.sum_congr rfl; intro y _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQpow_nn k x y)]
      _ ≤ ∑ y : Ω, Q_pow k x y * B := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hQpow_nn k x y)
      _ = B := by rw [← Finset.sum_mul, hQpow_row, one_mul]
  have hDoeblin_step : ∀ (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[K0] g) x‖ ≤ r0 * B := by
    intro g hmean B hB x
    rw [hQop_iter]
    have hpi_zero : ∑ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y = 0 := by
      have h1 : ∀ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y = ((c1 / piTot : ℝ) : ℂ) * ((vΩ y.1 : ℂ) * g y) := by
        intro y; dsimp only [piNorm]; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum, hmean, mul_zero]
    have hrew : ∑ y : Ω, (Q_pow K0 x y : ℂ) * g y =
        ∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y := by
      have hdiff : ∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y =
          (∑ y : Ω, (Q_pow K0 x y : ℂ) * g y) - (∑ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y) := by
        simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hdiff, hpi_zero, sub_zero]
    rw [hrew]
    have hnn : ∀ y : Ω, 0 ≤ Q_pow K0 x y - c1 * piNorm y := fun y => by
      have h1 := hc0_le x y
      have h2 := mul_le_mul_of_nonneg_right hc1_le_c0 (hpiNorm_pos y).le
      linarith
    calc ‖∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y‖
        ≤ ∑ y : Ω, ‖((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y‖ := norm_sum_le _ _
      _ = ∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y) * ‖g y‖ := by
            apply Finset.sum_congr rfl; intro y _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)]
      _ ≤ ∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y) * B :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hnn y)
      _ = (∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y)) * B := (Finset.sum_mul _ _ _).symm
      _ = r0 * B := by
            rw [Finset.sum_sub_distrib, hQpow_row, ← Finset.mul_sum, hpiNorm_sum, mul_one]
  have hDoeblin_iter : ∀ (m : ℕ) (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[m * K0] g) x‖ ≤ r0 ^ m * B := by
    intro m; induction m with
    | zero => intro g _ B hB x; simpa using hB x
    | succ m ih =>
      intro g hmean B hB x
      rw [show (m + 1) * K0 = K0 + m * K0 by ring, Function.iterate_add_apply]
      have hmean_m : ∑ y : Ω, (vΩ y.1 : ℂ) * (Qop^[m * K0] g) y = 0 := by rw [hQop_stat, hmean]
      have h1 := hDoeblin_step (Qop^[m * K0] g) hmean_m (r0 ^ m * B) (ih g hmean B hB) x
      calc ‖(Qop^[K0]) ((Qop^[m * K0]) g) x‖ ≤ r0 * (r0 ^ m * B) := h1
        _ = r0 ^ (m + 1) * B := by rw [pow_succ']; ring
  have hDoeblin_all : ∀ (t : ℕ) (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[t] g) x‖ ≤ r0 ^ (t / K0) * B := by
    intro t g hmean B hB x
    have hsplit : t = t % K0 + (t / K0) * K0 := by
      have h := Nat.div_add_mod t K0
      rw [mul_comm] at h; omega
    conv_lhs => rw [hsplit, Function.iterate_add_apply]
    exact hQop_Linf (t % K0) _ (r0 ^ (t / K0) * B) (hDoeblin_iter (t / K0) g hmean B hB) x
  -- Lift Doeblin contraction back to `P_Ω` on `Ω`-supported functions `h : Ω → ℂ`!
  let Pop : ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) → ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) :=
    fun f x => ((p : ℂ) / ((p : ℂ) + 1)) * adelicTransferOp p M c hp_odd hcoppM f x
  have hPop_iter_eq : ∀ (t : ℕ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
      (Pop^[t] f) x = (((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp p M c hp_odd hcoppM)^[t] f x) := by
    have hM_lin : ∀ (α : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
        adelicTransferOp p M c hp_odd hcoppM (fun y => α * f y) x =
          α * adelicTransferOp p M c hp_odd hcoppM f x := by
      intro α f x; unfold adelicTransferOp
      by_cases hx : x.1 = trigUnitModP p hp_odd
      · simp [hx, ← Finset.mul_sum]; ring
      · simp [hx]
    intro t; induction t with
    | zero => intro f x; simp
    | succ t ih =>
      intro f x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : Pop^[t] f = fun y => (((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp p M c hp_odd hcoppM)^[t] f y) :=
        funext (ih f)
      dsimp only [Pop]
      rw [hfun, hM_lin, pow_succ']; ring
  -- `extΩ` is preserved by `Pop`, and intertwines with `Qop`!
  have hPop_extΩ : ∀ (h : Ω → ℂ),
      Pop (extΩ h) = extΩ (fun x => (vΩ x.1 : ℂ) * Qop (fun y => h y / (vΩ y.1 : ℂ)) x) := by
    intro h
    funext ⟨u, n, z⟩
    by_cases hu : u ∈ G2
    · dsimp only [extΩ]
      simp only [hu, ↓reduceDIte]
      have h1 := hP_to_Q h (⟨u, hu⟩, n, z)
      have hvC : (vΩ ⟨u, hu⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hvΩ_ne ⟨u, hu⟩)
      change Pop (extΩ h) (u, n, z) = (vΩ ⟨u, hu⟩ : ℂ) * ∑ y : Ω, (Q_ker (⟨u, hu⟩, n, z) y : ℂ) * (h y / (vΩ y.1 : ℂ))
      rw [← h1, mul_div_cancel₀ _ hvC]
    · dsimp only [extΩ, Pop, adelicTransferOp]
      simp only [hu, ↓reduceDIte]
      have h2u : unitTwoModP p hp_odd * u ∉ G2 := by
        intro h2m
        have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
        rw [inv_mul_cancel_left] at hm
        exact hu hm
      have hntrig : u ≠ trigUnitModP p hp_odd := fun heq => hu (heq ▸ htrig_mem)
      simp only [h2u, hntrig, ↓reduceDIte, ↓reduceIte, add_zero, mul_zero]
  have hPop_extΩ_iter : ∀ (t : ℕ) (h : Ω → ℂ),
      (Pop^[t]) (extΩ h) = extΩ (fun x => (vΩ x.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) x) := by
    intro t; induction t with
    | zero =>
      intro h; funext ⟨u, n, z⟩; simp only [Function.iterate_zero_apply]
      dsimp only [extΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne ⟨u, hu⟩))]
      · simp only [hu, ↓reduceDIte]
    | succ t ih =>
      intro h
      rw [Function.iterate_succ_apply', ih h]
      rw [hPop_extΩ (fun x => (vΩ x.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) x)]
      have hdiv : (fun y : Ω => (vΩ y.1 : ℂ) * (Qop^[t] (fun z => h z / (vΩ z.1 : ℂ))) y / (vΩ y.1 : ℂ)) =
          Qop^[t] (fun z => h z / (vΩ z.1 : ℂ)) := by
        funext y; exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1))
      have harg : (fun x => (vΩ x.1 : ℂ) * Qop (fun y => (vΩ y.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) y / (vΩ y.1 : ℂ)) x) =
          (fun x => (vΩ x.1 : ℂ) * (Qop^[t + 1] (fun y => h y / (vΩ y.1 : ℂ))) x) := by
        funext x; rw [hdiv, ← Function.iterate_succ_apply' Qop]
      rw [harg]
  -- Exponential decay parameters `(θ1, ρ, θ, C)`!
  set θ1 : ℝ := r0 ^ ((1 : ℝ) / (K0 : ℝ))
  obtain ⟨hθ1_pos, hθ1_lt1, hθ1_bound⟩ := rpow_div_decay_b15 hr0_pos hr0_lt1 hK0_pos
  set vMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun u : Ωu => vΩ u)
  set vMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : Ωu => vΩ u)
  have hvMin_pos : 0 < vMin := by rw [Finset.lt_inf'_iff]; intro u _; exact hvΩ_pos u
  have hvMax_pos : 0 < vMax := lt_of_lt_of_le (hvΩ_pos trigΩ) (Finset.le_sup' (f := vΩ) (Finset.mem_univ trigΩ))
  set C1 : ℝ := (vMax / vMin) * (1 / r0)
  have hC1_pos : 0 < C1 := by positivity
  have hPΩ_decay : ∀ (h : Ω → ℂ), (∑ y : Ω, h y = 0) →
      ∀ (B : ℝ), (∀ y, ‖h y‖ ≤ B) → ∀ (t : ℕ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
        ‖(Pop^[t]) (extΩ h) x‖ ≤ C1 * θ1 ^ t * B := by
    intro h hsum B hB t ⟨u, n, z⟩
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg (h x0Ω)) (hB x0Ω)
    rw [hPop_extΩ_iter]
    dsimp only [extΩ]
    by_cases hu : u ∈ G2
    · simp only [hu, ↓reduceDIte]
      let g : Ω → ℂ := fun y => h y / (vΩ y.1 : ℂ)
      have hg_mean : ∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0 := by
        have h1 : ∀ y : Ω, (vΩ y.1 : ℂ) * g y = h y := fun y =>
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1))
        simp_rw [h1]; exact hsum
      have hg_bound : ∀ y : Ω, ‖g y‖ ≤ B / vMin := fun y => by
        dsimp only [g]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hvΩ_pos y.1).le]
        have hle1 : vMin ≤ vΩ y.1 := Finset.inf'_le (f := vΩ) (Finset.mem_univ y.1)
        exact div_le_div₀ hB_nn (hB y) hvMin_pos hle1
      have hQ_dec := hDoeblin_all t g hg_mean (B / vMin) hg_bound (⟨u, hu⟩, n, z)
      have hv_le : vΩ ⟨u, hu⟩ ≤ vMax := Finset.le_sup' (f := vΩ) (Finset.mem_univ ⟨u, hu⟩)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hvΩ_pos _).le]
      calc vΩ ⟨u, hu⟩ * ‖(Qop^[t] g) (⟨u, hu⟩, n, z)‖
          ≤ vMax * (r0 ^ (t / K0) * (B / vMin)) :=
              mul_le_mul hv_le hQ_dec (norm_nonneg _) hvMax_pos.le
        _ ≤ vMax * (((1 / r0) * θ1 ^ t) * (B / vMin)) := by
              have h1 := hθ1_bound t
              have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hB_nn hvMin_pos.le)
              exact mul_le_mul_of_nonneg_left h2 hvMax_pos.le
        _ = C1 * θ1 ^ t * B := by dsimp only [C1]; ring
    · simp only [hu, ↓reduceDIte, norm_zero]; positivity
  -- Duhamel lift from `Ω`-supported functions to ALL `f` with `IsTwoDimZeroMean p M f`!
  set ρ : ℝ := max ((p : ℝ) / ((p : ℝ) + 1)) θ1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by rw [div_lt_one hp1R_pos]; linarith) hθ1_lt1
  set θ : ℝ := (1 + ρ) / 2
  have hρ_lt_θ : ρ < θ := by dsimp only [θ]; linarith
  have hθ_nn : 0 ≤ θ := by linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  set C : ℝ := max 1 (C1 + C1 / (θ - ρ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hExp_mix : ∀ (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ), IsTwoDimZeroMean p M f →
      ∀ (t : ℕ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
        ‖(((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp p M c hp_odd hcoppM)^[t] f x)‖ ≤
          C * θ ^ t * (Finset.univ.sup' Finset.univ_nonempty (fun y => ‖f y‖)) := by
    intro f hf t x
    rw [← hPop_iter_eq]
    set Mf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y => ‖f y‖)
    have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg (f (x0Ω.1.1, x0Ω.2))) (Finset.le_sup' (f := fun y => ‖f y‖) (Finset.mem_univ _))
    -- Split `f` into `Ω`-part and `Ω^c`-part!
    let projΩ : ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) → (Ω → ℂ) := fun F y => F (y.1.1, y.2)
    let projC : ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) → ((ZMod p)ˣ × ZMod M × ZMod M → ℂ) := fun F y =>
      if y.1 ∈ G2 then 0 else F y
    have hsplit_F : ∀ F y, F y = extΩ (projΩ F) y + projC F y := by
      intro F ⟨u, n, z⟩; dsimp only [extΩ, projΩ, projC]
      by_cases hu : u ∈ G2 <;> simp [hu]
    have hPop_add : ∀ F1 F2 y, Pop (fun z => F1 z + F2 z) y = Pop F1 y + Pop F2 y := by
      intro F1 F2 y; dsimp only [Pop, adelicTransferOp]
      split_ifs <;> simp [Finset.sum_add_distrib] <;> ring
    -- `Ω^c`-part decays as `(p / (p + 1))^t * Mf ≤ ρ^t * Mf`!
    have hC_decay : ∀ (k : ℕ) (y : (ZMod p)ˣ × ZMod M × ZMod M),
        y.1 ∉ G2 → ‖(Pop^[k] f) y‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ k * Mf := by
      intro k; induction k with
      | zero =>
        intro y _
        simp only [Function.iterate_zero_apply, pow_zero, one_mul]
        exact Finset.le_sup' (f := fun z => ‖f z‖) (Finset.mem_univ y)
      | succ k ih =>
        intro ⟨u, n, z⟩ hu
        rw [Function.iterate_succ_apply']
        have hntrig : u ≠ trigUnitModP p hp_odd := fun heq => hu (heq ▸ htrig_mem)
        have h2u : unitTwoModP p hp_odd * u ∉ G2 := by
          intro h2m
          have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
          rw [inv_mul_cancel_left] at hm
          exact hu hm
        dsimp only [Pop, adelicTransferOp]
        simp only [hntrig, ↓reduceIte, add_zero, norm_mul, norm_div, Complex.norm_natCast]
        have hnorm_p1 : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
          have : ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℂ)) := by push_cast; rfl
          rw [this, Complex.norm_natCast]; push_cast; rfl
        rw [hnorm_p1, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (unitTwoModP p hp_odd * u, 2 * n, 2 * z) h2u) (by positivity)
    -- If `x.1 ∉ G2`, done immediately!
    by_cases hxG : x.1 ∈ G2
    · -- Duhamel expansion on `Ω`!
      have hPop_zeroMean : ∀ k, IsTwoDimZeroMean p M (Pop^[k] f) := by
        intro k; induction k with
        | zero => exact hf
        | succ k ih =>
          intro u
          rw [Function.iterate_succ_apply']
          dsimp only [Pop]
          simp_rw [← Finset.mul_sum]
          rw [hVperp_inv _ ih u, mul_zero]
      -- Bound `(Pop (projC (Pop^[j] f)))` on `Ω`!
      have hcross_bound : ∀ j : ℕ, ∀ y : Ω,
          ‖projΩ (Pop (projC (Pop^[j] f))) y‖ ≤ ρ ^ j * Mf := by
        intro j ⟨⟨u, hu⟩, n, z⟩
        dsimp only [projΩ, Pop, adelicTransferOp, projC]
        have h2u : unitTwoModP p hp_odd * u ∈ G2 := Subgroup.mul_mem G2 h2_mem hu
        simp only [h2u, ↓reduceIte, zero_add]
        by_cases htr : u = trigUnitModP p hp_odd
        · simp only [htr, ↓reduceIte]
          have hnorm_p1 : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
            have : ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℂ)) := by push_cast; rfl
            rw [this, Complex.norm_natCast]; push_cast; rfl
          have hfac : ((p : ℂ) / ((p : ℂ) + 1)) * ((1 : ℂ) / (p : ℂ)) = 1 / ((p : ℂ) + 1) := by
            field_simp [hpC_ne, hp1C_ne]
          rw [← mul_assoc, hfac, norm_mul, norm_div, norm_one, hnorm_p1]
          have hsum_le : ‖∑ u' : (ZMod p)ˣ, if u' ∈ G2 then 0 else (Pop^[j] f) (u', upInv * (2 * n - 1), 2 * z + (c : ZMod M))‖ ≤
              (Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * Mf) := by
            calc ‖∑ u' : (ZMod p)ˣ, if u' ∈ G2 then 0 else (Pop^[j] f) (u', upInv * (2 * n - 1), 2 * z + (c : ZMod M))‖
                ≤ ∑ u' : (ZMod p)ˣ, ‖if u' ∈ G2 then 0 else (Pop^[j] f) (u', upInv * (2 * n - 1), 2 * z + (c : ZMod M))‖ :=
                    norm_sum_le _ _
              _ ≤ ∑ _u' : (ZMod p)ˣ, (((p : ℝ) / ((p : ℝ) + 1)) ^ j * Mf) := by
                    apply Finset.sum_le_sum; intro u' _
                    split_ifs with hu'
                    · rw [norm_zero]; positivity
                    · exact hC_decay j (u', upInv * (2 * n - 1), 2 * z + (c : ZMod M)) hu'
              _ = (Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * Mf) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_le : (Fintype.card (ZMod p)ˣ : ℝ) ≤ (p : ℝ) + 1 := by
            have hc : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
            rw [hc]; exact_mod_cast (by omega : p - 1 ≤ p + 1)
          have hrat_le : ((p : ℝ) / ((p : ℝ) + 1)) ^ j ≤ ρ ^ j :=
            pow_le_pow_left₀ (by positivity) (le_max_left _ _) j
          calc (1 / ((p : ℝ) + 1)) * ‖∑ u' : (ZMod p)ˣ, _‖
              ≤ (1 / ((p : ℝ) + 1)) * ((Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * Mf)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ ≤ (1 / ((p : ℝ) + 1)) * (((p : ℝ) + 1) * (ρ ^ j * Mf)) := by
                  have h1 := mul_le_mul_of_nonneg_right hrat_le hMf_nn
                  have h2 := mul_le_mul hcard_le h1 (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ρ ^ j * Mf := by field_simp [ne_of_gt hp1R_pos]
        · simp only [htr, ↓reduceIte, mul_zero, norm_zero]; positivity
      have hcross_sum : ∀ j : ℕ, ∑ y : Ω, projΩ (Pop (projC (Pop^[j] f))) y = 0 := by
        intro j
        have hpc_zm : IsTwoDimZeroMean p M (projC (Pop^[j] f)) := by
          intro u; dsimp only [projC]
          by_cases hu : u ∈ G2
          · simp [hu]
          · simp only [hu, ↓reduceIte]; exact hPop_zeroMean j u
        have hPop_zm : IsTwoDimZeroMean p M (Pop (projC (Pop^[j] f))) := by
          intro u; dsimp only [Pop]; simp_rw [← Finset.mul_sum]; rw [hVperp_inv _ hpc_zm u, mul_zero]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro u _
        rw [Fintype.sum_prod_type]
        exact hPop_zm u.1
      have hDuhamel : ∀ k : ℕ, ∀ y : (ZMod p)ˣ × ZMod M × ZMod M, y.1 ∈ G2 →
          (Pop^[k] f) y =
            (Pop^[k]) (extΩ (projΩ f)) y +
              ∑ j ∈ Finset.range k, (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) y := by
        intro k; induction k with
        | zero =>
          intro y hy; simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty, add_zero]
          dsimp only [extΩ, projΩ]; simp only [hy, ↓reduceDIte]
        | succ k ih =>
          intro y hy
          rw [Function.iterate_succ_apply']
          have hfun : Pop^[k] f = fun z => extΩ (projΩ (Pop^[k] f)) z + projC (Pop^[k] f) z :=
            funext (hsplit_F (Pop^[k] f))
          have hstep1 : Pop (Pop^[k] f) y =
              Pop (extΩ (projΩ (Pop^[k] f))) y + extΩ (projΩ (Pop (projC (Pop^[k] f)))) y := by
            conv_lhs => rw [hfun]
            rw [hPop_add]
            congr 1; dsimp only [extΩ, projΩ]; simp only [hy, ↓reduceDIte]
          have hlin_sum : ∀ (S : Finset ℕ) (F : ℕ → (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (z : (ZMod p)ˣ × ZMod M × ZMod M),
              Pop (fun w => ∑ j ∈ S, F j w) z = ∑ j ∈ S, Pop (F j) z := by
            intro S F z
            induction S using Finset.induction_on with
            | empty => dsimp only [Pop, adelicTransferOp]; simp
            | insert a S ha ihS =>
              simp only [Finset.sum_insert ha]
              rw [hPop_add, ihS]
          have hinner_eq : extΩ (projΩ (Pop^[k] f)) =
              fun z => (Pop^[k]) (extΩ (projΩ f)) z +
                ∑ j ∈ Finset.range k, (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) z := by
            funext z
            by_cases hz : z.1 ∈ G2
            · dsimp only [extΩ, projΩ]; simp only [hz, ↓reduceDIte]; exact ih z hz
            · dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              have h0a : (Pop^[k]) (extΩ (projΩ f)) z = 0 := by rw [hPop_extΩ_iter]; dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              have h0b : ∀ j ∈ Finset.range k,
                  (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) z = 0 := fun j _ => by
                rw [hPop_extΩ_iter]; dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              rw [h0a, Finset.sum_eq_zero h0b, add_zero]
          rw [hstep1, hinner_eq, hPop_add, hlin_sum, Finset.sum_range_succ, add_assoc]
          congr 1
          · rw [← Function.iterate_succ_apply' Pop]
          · congr 1
            · apply Finset.sum_congr rfl; intro j hj
              have hjlt : j < k := Finset.mem_range.mp hj
              rw [← Function.iterate_succ_apply' Pop, show (k - 1 - j).succ = k + 1 - 1 - j by omega]
            · simp
      rw [hDuhamel t x hxG]
      have hfΩ_sum : ∑ y : Ω, projΩ f y = 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro u _
        rw [Fintype.sum_prod_type]; exact hf u.1
      have hterm1 : ‖(Pop^[t]) (extΩ (projΩ f)) x‖ ≤ C1 * θ ^ t * Mf := by
        have h1 := hPΩ_decay (projΩ f) hfΩ_sum Mf
          (fun y => Finset.le_sup' (f := fun z => ‖f z‖) (Finset.mem_univ (y.1.1, y.2))) t x
        have hpow : θ1 ^ t ≤ θ ^ t := pow_le_pow_left₀ hθ1_pos.le (le_trans (le_max_right _ _) hρ_lt_θ.le) t
        calc ‖(Pop^[t]) (extΩ (projΩ f)) x‖ ≤ C1 * θ1 ^ t * Mf := h1
          _ ≤ C1 * θ ^ t * Mf := by
                have := mul_le_mul_of_nonneg_left hpow hC1_pos.le
                exact mul_le_mul_of_nonneg_right this hMf_nn
      have hterm2 : ‖∑ j ∈ Finset.range t, (Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) x‖ ≤
          (C1 / (θ - ρ)) * θ ^ t * Mf := by
        calc ‖∑ j ∈ Finset.range t, (Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) x‖
            ≤ ∑ j ∈ Finset.range t, ‖(Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) x‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range t, C1 * θ1 ^ (t - 1 - j) * (ρ ^ j * Mf) := by
                apply Finset.sum_le_sum; intro j _
                exact hPΩ_decay _ (hcross_sum j) (ρ ^ j * Mf) (hcross_bound j) (t - 1 - j) x
          _ ≤ ∑ _j ∈ Finset.range t, C1 * ρ ^ (t - 1) * Mf := by
                apply Finset.sum_le_sum; intro j hj
                have hjlt : j < t := Finset.mem_range.mp hj
                have hpow1 : θ1 ^ (t - 1 - j) ≤ ρ ^ (t - 1 - j) :=
                  pow_le_pow_left₀ hθ1_pos.le (le_max_right _ _) _
                have hmul : C1 * θ1 ^ (t - 1 - j) * (ρ ^ j * Mf) ≤ C1 * ρ ^ (t - 1 - j) * (ρ ^ j * Mf) := by
                  have h1 := mul_le_mul_of_nonneg_left hpow1 hC1_pos.le
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
                have hcomb : C1 * ρ ^ (t - 1 - j) * (ρ ^ j * Mf) = C1 * ρ ^ (t - 1) * Mf := by
                  have hexp : t - 1 - j + j = t - 1 := by omega
                  calc C1 * ρ ^ (t - 1 - j) * (ρ ^ j * Mf)
                      = C1 * (ρ ^ (t - 1 - j) * ρ ^ j) * Mf := by ring
                    _ = C1 * ρ ^ (t - 1 - j + j) * Mf := by rw [← pow_add]
                    _ = C1 * ρ ^ (t - 1) * Mf := by rw [hexp]
                linarith
          _ = C1 * ((t : ℝ) * ρ ^ (t - 1)) * Mf := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (C1 / (θ - ρ)) * θ ^ t * Mf := by
                have hbern := bernoulli_linear_decay_b15 hρ_pos.le hρ_lt_θ t
                have hdiff_pos : 0 < θ - ρ := by linarith
                have hdiv : (t : ℝ) * ρ ^ (t - 1) ≤ (1 / (θ - ρ)) * θ ^ t := by
                  have h1 : ((t : ℝ) * ρ ^ (t - 1)) * (θ - ρ) ≤ θ ^ t := by linarith
                  rw [one_div, mul_comm (θ - ρ)⁻¹, ← div_eq_mul_inv]
                  exact (le_div_iff₀ hdiff_pos).mpr h1
                have h2 := mul_le_mul_of_nonneg_left hdiv hC1_pos.le
                have h3 := mul_le_mul_of_nonneg_right h2 hMf_nn
                calc C1 * ((t : ℝ) * ρ ^ (t - 1)) * Mf ≤ C1 * ((1 / (θ - ρ)) * θ ^ t) * Mf := h3
                  _ = (C1 / (θ - ρ)) * θ ^ t * Mf := by ring
      have hC_ge : C1 + C1 / (θ - ρ) ≤ C := le_max_right _ _
      calc ‖(Pop^[t]) (extΩ (projΩ f)) x +
              ∑ j ∈ Finset.range t, (Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) x‖
          ≤ ‖(Pop^[t]) (extΩ (projΩ f)) x‖ +
              ‖∑ j ∈ Finset.range t, (Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] f))))) x‖ := norm_add_le _ _
        _ ≤ C1 * θ ^ t * Mf + (C1 / (θ - ρ)) * θ ^ t * Mf := add_le_add hterm1 hterm2
        _ = (C1 + C1 / (θ - ρ)) * (θ ^ t * Mf) := by ring
        _ ≤ C * (θ ^ t * Mf) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = C * θ ^ t * Mf := by ring
    · have h1 := hC_decay t x hxG
      have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ t ≤ θ ^ t :=
        pow_le_pow_left₀ (by positivity) (le_trans (le_max_left _ _) hρ_lt_θ.le) t
      have hC1 : 1 ≤ C := le_max_left _ _
      calc ‖(Pop^[t] f) x‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ t * Mf := h1
        _ ≤ 1 * (θ ^ t * Mf) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow hMf_nn
        _ ≤ C * (θ ^ t * Mf) := mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = C * θ ^ t * Mf := by ring
  -- Part 2: Strict spectral gap on `V_⊥` (immediate 8-line corollary of `hExp_mix`!)
  have hStrict_gap : ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      IsTwoDimZeroMean p M f → (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ) := by
    intro lam f hf ⟨x0, hx0⟩ heig
    have hiter : ∀ t : ℕ, ∀ x, (adelicTransferOp p M c hp_odd hcoppM)^[t] f x = lam ^ t * f x := by
      intro t; induction t with
      | zero => intro x; simp
      | succ t ih =>
        intro x
        rw [Function.iterate_succ_apply']
        have hfun : (adelicTransferOp p M c hp_odd hcoppM)^[t] f = fun y => lam ^ t * f y := funext ih
        have hM_lin : ∀ (α : ℂ) (g : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (y : (ZMod p)ˣ × ZMod M × ZMod M),
            adelicTransferOp p M c hp_odd hcoppM (fun z => α * g z) y =
              α * adelicTransferOp p M c hp_odd hcoppM g y := by
          intro α g y; unfold adelicTransferOp
          by_cases hy : y.1 = trigUnitModP p hp_odd
          · simp [hy, ← Finset.mul_sum]; ring
          · simp [hy]
        rw [hfun, hM_lin, heig, pow_succ]; ring
    by_contra hge
    push Not at hge
    set Mf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y => ‖f y‖)
    have hx0_pos : 0 < ‖f x0‖ := norm_pos_iff.mpr hx0
    have hMf_pos : 0 < Mf := lt_of_lt_of_le hx0_pos (Finset.le_sup' (f := fun y => ‖f y‖) (Finset.mem_univ x0))
    have hmul_ge1 : 1 ≤ ((p : ℝ) / ((p : ℝ) + 1)) * ‖lam‖ := by
      have h1 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1))
      have h2 : ((p : ℝ) / ((p : ℝ) + 1)) * (((p : ℝ) + 1) / (p : ℝ)) = 1 := by
        field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      linarith
    have hnorm_p1 : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
      have : ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.norm_natCast]; push_cast; rfl
    obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (div_pos hx0_pos (mul_pos hC_pos hMf_pos)) hθ_lt1
    have hbound := hExp_mix f hf t0 x0
    rw [hiter t0 x0, ← mul_assoc, ← mul_pow, norm_mul, norm_pow, norm_mul, norm_div, Complex.norm_natCast, hnorm_p1] at hbound
    have hlhs_ge : ‖f x0‖ ≤ (((p : ℝ) / ((p : ℝ) + 1)) * ‖lam‖) ^ t0 * ‖f x0‖ :=
      le_mul_of_one_le_left hx0_pos.le (one_le_pow₀ hmul_ge1)
    have hrhs_lt : C * θ ^ t0 * Mf < ‖f x0‖ := by
      have h1 : θ ^ t0 * (C * Mf) < ‖f x0‖ := (lt_div_iff₀ (mul_pos hC_pos hMf_pos)).mp ht0
      linarith
    linarith
  -- Part 3: Exact Peripheral Rigidity (`‖lam‖ = (p + 1)/p ⇒ lam = (p + 1)/p ∧ f = α • v_p`)!
  have hPeriph : ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
      (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
      ‖lam‖ = ((p : ℝ) + 1) / (p : ℝ) →
      lam = ((p : ℂ) + 1) / (p : ℂ) ∧
        ∃ α : ℂ, α ≠ 0 ∧ ∀ x, f x = α * (perronWeightP p hp_odd x.1 : ℂ) := by
    intro lam f ⟨x0, hx0⟩ heig hlam_norm
    -- First show `f` vanishes outside `Ω` (on `Ω^c`, `M` is a pure bijection so `‖lam‖ > 1` kills it!)
    have hf_out0 : ∀ u : (ZMod p)ˣ, u ∉ G2 → ∀ n z, f (u, n, z) = 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨u1, hu1, n1, z1, hne1⟩
      set Sc : Finset ((ZMod p)ˣ × ZMod M × ZMod M) := Finset.univ.filter (fun y => y.1 ∉ G2)
      have hSc_ne : Sc.Nonempty := ⟨(u1, n1, z1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
      set M_out : ℝ := Sc.sup' hSc_ne (fun y => ‖f y‖)
      obtain ⟨ym, hym_mem, hym_eq⟩ := Finset.exists_mem_eq_sup' hSc_ne (fun y => ‖f y‖)
      have hMout_pos : 0 < M_out := by
        have h1 : 0 < ‖f (u1, n1, z1)‖ := norm_pos_iff.mpr hne1
        exact lt_of_lt_of_le h1 (Finset.le_sup' (f := fun y => ‖f y‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩))
      have hym_not : ym.1 ∉ G2 := (Finset.mem_filter.mp hym_mem).2
      have hntrig : ym.1 ≠ trigUnitModP p hp_odd := fun heq => hym_not (heq ▸ htrig_mem)
      have h2not : unitTwoModP p hp_odd * ym.1 ∉ G2 := by
        intro h2m
        have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
        rw [inv_mul_cancel_left] at hm
        exact hym_not hm
      have heq_ym := heig ym
      unfold adelicTransferOp at heq_ym
      simp only [hntrig, ↓reduceIte, add_zero] at heq_ym
      have hnorm_eq := congrArg norm heq_ym
      rw [norm_mul, hlam_norm, ← hym_eq] at hnorm_eq
      have hle_next : ‖f (unitTwoModP p hp_odd * ym.1, 2 * ym.2.1, 2 * ym.2.2)‖ ≤ M_out :=
        Finset.le_sup' (f := fun y => ‖f y‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2not⟩)
      have hgt1 : 1 < ((p : ℝ) + 1) / (p : ℝ) := by rw [one_lt_div hpR_pos]; linarith
      have hstrict : M_out < (((p : ℝ) + 1) / (p : ℝ)) * M_out := lt_mul_of_one_lt_left hMout_pos hgt1
      linarith
    -- Now `f = extΩ (fun y => f (y.1.1, y.2))`!
    let hΩ : Ω → ℂ := fun y => f (y.1.1, y.2)
    have hf_eq_ext : f = extΩ hΩ := by
      funext ⟨u, n, z⟩; dsimp only [extΩ, hΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]; exact hf_out0 u hu n z
    -- Any `Ω`-supported eigenfunction with `∑ y : Ω, h y = 0` and `‖lam‖ = (p + 1)/p` must be `0`!
    have hzero_sum_kill : ∀ (h : Ω → ℂ), (∑ y : Ω, h y = 0) →
        (∀ x, adelicTransferOp p M c hp_odd hcoppM (extΩ h) x = lam * extΩ h x) →
        ∀ x, extΩ h x = 0 := by
      intro h hsum heig_h x
      by_contra hne
      have hiter_h : ∀ t : ℕ, ∀ z, (Pop^[t]) (extΩ h) z = (((p : ℂ) / ((p : ℂ) + 1)) * lam) ^ t * extΩ h z := by
        intro t; induction t with
        | zero => intro z; simp
        | succ t ih =>
          intro z
          rw [Function.iterate_succ_apply']
          have hfun : (Pop^[t]) (extΩ h) = fun w => (((p : ℂ) / ((p : ℂ) + 1)) * lam) ^ t * extΩ h w := funext ih
          have hPop_lin : ∀ (α : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (w : (ZMod p)ˣ × ZMod M × ZMod M),
              Pop (fun z => α * F z) w = α * Pop F w := by
            intro α F w; dsimp only [Pop, adelicTransferOp]
            by_cases hw : w.1 = trigUnitModP p hp_odd <;> simp [hw, ← Finset.mul_sum] <;> ring
          rw [hfun, hPop_lin]
          dsimp only [Pop]
          rw [heig_h z, pow_succ']; ring
      have hnorm_p1 : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
        have : ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_natCast]; push_cast; rfl
      have hmu_norm : ‖((p : ℂ) / ((p : ℂ) + 1)) * lam‖ = 1 := by
        rw [norm_mul, norm_div, Complex.norm_natCast, hnorm_p1, hlam_norm]
        field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      set Bh : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Ω => ‖h y‖)
      have hx_pos : 0 < ‖extΩ h x‖ := norm_pos_iff.mpr hne
      have hBh_pos : 0 < Bh := by
        by_cases hxG : x.1 ∈ G2
        · have h1 : extΩ h x = h (⟨x.1, hxG⟩, x.2) := by dsimp only [extΩ]; simp only [hxG, ↓reduceDIte]
          rw [h1] at hx_pos
          exact lt_of_lt_of_le hx_pos (Finset.le_sup' (f := fun y : Ω => ‖h y‖) (Finset.mem_univ (⟨x.1, hxG⟩, x.2)))
        · dsimp only [extΩ] at hne; simp only [hxG, ↓reduceDIte] at hne; exact absurd trivial hne
      obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (div_pos hx_pos (mul_pos hC1_pos hBh_pos)) hθ1_lt1
      have hdec := hPΩ_decay h hsum Bh (fun y => Finset.le_sup' (f := fun z : Ω => ‖h z‖) (Finset.mem_univ y)) t0 x
      rw [hiter_h t0 x, norm_mul, norm_pow, hmu_norm, one_pow, one_mul] at hdec
      have hrhs_lt : C1 * θ1 ^ t0 * Bh < ‖extΩ h x‖ := by
        have h1 : θ1 ^ t0 * (C1 * Bh) < ‖extΩ h x‖ := (lt_div_iff₀ (mul_pos hC1_pos hBh_pos)).mp ht0
        linarith
      linarith
    have hsum_ne : ∑ y : Ω, hΩ y ≠ 0 := by
      intro h0
      have hall0 := hzero_sum_kill hΩ h0 (by simpa [← hf_eq_ext] using heig)
      exact hx0 (by rw [hf_eq_ext]; exact hall0 x0)
    -- Total sum over `Ω` forces `lam = (p + 1) / p`!
    have hsum_tot_eq : ∑ y : Ω, hΩ y = ∑ z : (ZMod p)ˣ × ZMod M × ZMod M, f z := by
      rw [hf_eq_ext]
      have h1 : ∀ z : (ZMod p)ˣ × ZMod M × ZMod M, extΩ hΩ z = if hz : z.1 ∈ G2 then hΩ (⟨z.1, hz⟩, z.2) else 0 :=
        fun _ => rfl
      simp_rw [h1]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      symm
      have hsub : (∑ u : (ZMod p)ˣ, ∑ s : ZMod M × ZMod M, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0) =
          ∑ u ∈ Finset.univ.filter (· ∈ G2), ∑ s : ZMod M × ZMod M, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u _ hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      change (∑ u : (ZMod p)ˣ, ∑ s : ZMod M × ZMod M, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0) = _
      rw [hsub, ← Finset.sum_attach (Finset.univ.filter (· ∈ G2))]
      let e : { u // u ∈ Finset.univ.filter (· ∈ G2) } ≃ Ωu :=
        { toFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ (fun u => ?_)
      have hu : u.1 ∈ G2 := (Finset.mem_filter.mp u.2).2
      apply Finset.sum_congr rfl; intro s _; simp only [hu, ↓reduceDIte]; rfl
    have hMsum_f := hM_sum f
    have hMsum_lam : ∑ z : (ZMod p)ˣ × ZMod M × ZMod M, adelicTransferOp p M c hp_odd hcoppM f z =
        lam * ∑ z : (ZMod p)ˣ × ZMod M × ZMod M, f z := by
      simp_rw [heig, ← Finset.mul_sum]
    have hsum_f_ne : ∑ z : (ZMod p)ˣ × ZMod M × ZMod M, f z ≠ 0 := hsum_tot_eq ▸ hsum_ne
    have hlam_eq : lam = ((p : ℂ) + 1) / (p : ℂ) := by
      apply mul_right_cancel₀ hsum_f_ne
      rw [← hMsum_lam, hMsum_f]
    -- Now subtract `α • v_p` and kill the difference via `hzero_sum_kill`!
    set α : ℂ := (∑ y : Ω, hΩ y) / (piTot : ℂ)
    have hα_ne : α ≠ 0 := div_ne_zero hsum_ne (Complex.ofReal_ne_zero.mpr (ne_of_gt hpiTot_pos))
    let diffΩ : Ω → ℂ := fun y => hΩ y - α * (vΩ y.1 : ℂ)
    have hdiff_sum : ∑ y : Ω, diffΩ y = 0 := by
      dsimp only [diffΩ]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpiC : (∑ y : Ω, (vΩ y.1 : ℂ)) = (piTot : ℂ) := by
        dsimp only [piTot]; push_cast; rfl
      rw [hpiC]; dsimp only [α]
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpiTot_pos)), sub_self]
    have hdiff_ext : extΩ diffΩ = fun z => f z - α * (perronWeightP p hp_odd z.1 : ℂ) := by
      funext ⟨u, n, z⟩; dsimp only [extΩ, diffΩ, hΩ, vΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte, hf_out0 u hu n z]
        have h0 : perronWeightP p hp_odd u = 0 := by
          have ha := hv_nn u
          have hb : ¬ 0 < perronWeightP p hp_odd u := fun hp0 => hu ((hv_pos_iff u).mp hp0)
          linarith
        simp [h0]
    have hdiff_eig : ∀ x, adelicTransferOp p M c hp_odd hcoppM (extΩ diffΩ) x = lam * extΩ diffΩ x := by
      intro x
      have hM_sub : ∀ (F1 F2 : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (y : (ZMod p)ˣ × ZMod M × ZMod M),
          adelicTransferOp p M c hp_odd hcoppM (fun z => F1 z - F2 z) y =
            adelicTransferOp p M c hp_odd hcoppM F1 y - adelicTransferOp p M c hp_odd hcoppM F2 y := by
        intro F1 F2 y; unfold adelicTransferOp
        by_cases hy : y.1 = trigUnitModP p hp_odd
        · simp [hy, Finset.sum_sub_distrib]; ring
        · simp [hy]
      have hM_smul : ∀ (a : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (y : (ZMod p)ˣ × ZMod M × ZMod M),
          adelicTransferOp p M c hp_odd hcoppM (fun z => a * F z) y =
            a * adelicTransferOp p M c hp_odd hcoppM F y := by
        intro a F y; unfold adelicTransferOp
        by_cases hy : y.1 = trigUnitModP p hp_odd
        · simp [hy, ← Finset.mul_sum]; ring
        · simp [hy]
      rw [hdiff_ext, hM_sub, hM_smul, heig x, hM_perron x, hlam_eq]; ring
    have hall0 := hzero_sum_kill diffΩ hdiff_sum hdiff_eig
    refine ⟨hlam_eq, α, hα_ne, fun x => ?_⟩
    have hx0' := hall0 x
    rw [hdiff_ext] at hx0'
    exact sub_eq_zero.mp hx0'
  exact ⟨⟨C, θ, hC_pos, hθ_nn, hθ_lt1, hExp_mix⟩, hStrict_gap, hPeriph⟩

/-- **§4B (`[JO3A]` + `[JQ3B]`): Universal Locked Zero-Spectral-Gap Obstruction Theorem (Sharp Converse!)**.
For EVERY odd prime `p ≥ 3`, EVERY `M ≥ 2` with `Nat.Coprime M (2 * p)`, and EVERY `c : ℤ`:
1. **Mechanism A (`q ∣ M ∧ q ∣ (p - 1)`, `q ≥ 2` — e.g., `7x + 1` at `q = 3`, `31x + 1` at `q = 3, 5`)**:
   There exists a NONZERO pure `2D_{z ≠ 0}` eigenfunction `f` (`∀ u n, ∑ z, f (u, n, z) = 0`, hence
   `IsTwoDimZeroMean p M f`) with exact eigenvalue `(p + 1) / p` (`‖λ‖ = (p + 1)/p`, ZERO spectral gap)!
2. **Mechanism B (`q ∣ M ∧ q ∣ c`, `q ≥ 2` — e.g., `5x + 1` at `q = 31`, `B_3(-5)` at `q = 7`, `B_3(-17)` at `q = 23, 89`)**:
   There exists a NONZERO pure `2D_{z ≠ 0}` eigenfunction `f` (`∀ u n, ∑ z, f (u, n, z) = 0`, hence
   `IsTwoDimZeroMean p M f`) with exact eigenvalue `(p + 1) / p` (`‖λ‖ = (p + 1)/p`, ZERO spectral gap)! -/
theorem universal_locked_zero_spectral_gap_obstruction {p M : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ {q : ℕ}, 2 ≤ q → q ∣ M → q ∣ (p - 1) →
      ∃ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
        (∃ x, f x ≠ 0) ∧
        (∀ u n, ∑ z : ZMod M, f (u, n, z) = 0) ∧
        IsTwoDimZeroMean p M f ∧
        ∀ x, adelicTransferOp p M c hp_odd hcoppM f x = (((p : ℂ) + 1) / (p : ℂ)) * f x) ∧
    (∀ {q : ℕ}, 2 ≤ q → q ∣ M → (q : ℤ) ∣ c →
      ∃ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
        (∃ x, f x ≠ 0) ∧
        (∀ u n, ∑ z : ZMod M, f (u, n, z) = 0) ∧
        IsTwoDimZeroMean p M f ∧
        ∀ x, adelicTransferOp p M c hp_odd hcoppM f x = (((p : ℂ) + 1) / (p : ℂ)) * f x) := by
  dsimp only
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hS1 := universal_branching_growth_law_and_perron_eigenvector (p := p) (M := M) (c := c) hp3 hp_odd hcopM
  obtain ⟨_, _, _, _, ⟨_, hv_pos_iff, hG_perron, _⟩, _⟩ := hS1
  have hv1_pos : 0 < perronWeightP p hp_odd 1 := (hv_pos_iff 1).mpr (Subgroup.one_mem _)
  -- Unified builder: given ANY `q ≥ 2`, `hqM : q ∣ M`, and ANY linear invariant `g : ZMod q × ZMod q → ℂ`
  -- with `∀ a, ∑ b, g (a, b) = 0`, `∃ a b, g (a, b) ≠ 0`, and `g` invariant under BOTH `D_q` and `R_q`!
  have hBuild : ∀ {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hqM : q ∣ M)
      (g : ZMod q × ZMod q → ℂ),
      (∃ a b, g (a, b) ≠ 0) →
      (∀ a : ZMod q, ∑ b : ZMod q, g (a, b) = 0) →
      (∀ a b : ZMod q, g (2 * a, 2 * b) = g (a, b)) →
      (∀ a b : ZMod q,
        have hcoppq : Nat.Coprime p q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
        g (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) * (2 * a - 1), 2 * b + (c : ZMod q)) = g (a, b)) →
      ∃ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
        (∃ x, f x ≠ 0) ∧
        (∀ u n, ∑ z : ZMod M, f (u, n, z) = 0) ∧
        IsTwoDimZeroMean p M f ∧
        ∀ x, adelicTransferOp p M c hp_odd hcoppM f x = (((p : ℂ) + 1) / (p : ℂ)) * f x := by
    intro q _ hq2 hqM g ⟨a0, b0, hg_ne⟩ hg_zsum hg_D hg_R
    have hcoppq : Nat.Coprime p q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    let fq : (ZMod p)ˣ × ZMod q × ZMod q → ℂ := fun x => (perronWeightP p hp_odd x.1 : ℂ) * g x.2
    let f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ := towerPullback hqM fq
    have hS3 := universal_tower_pullback_shell_spectral_split (p := p) (d := q) (M := M) (c := c) hp_odd hqM hcopM
    have hfq_eig : ∀ x : (ZMod p)ˣ × ZMod q × ZMod q,
        adelicTransferOp p q c hp_odd hcoppq fq x = (((p : ℂ) + 1) / (p : ℂ)) * fq x := by
      intro ⟨u, a, b⟩
      unfold adelicTransferOp
      dsimp only [fq]
      rw [hg_D a b, hg_R a b]
      have hG := hG_perron u
      unfold baseBranchOp at hG
      by_cases hu : u = trigUnitModP p hp_odd
      · simp only [hu, ↓reduceIte] at hG ⊢
        rw [← Finset.sum_mul]
        linear_combination g (a, b) * hG
      · simp only [hu, ↓reduceIte, add_zero] at hG ⊢
        linear_combination g (a, b) * hG
    have hπ_surj : Function.Surjective (ZMod.castHom hqM (ZMod q)) :=
      fun a => ⟨(a.val : ZMod M), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    rcases hπ_surj a0 with ⟨n0, hn0⟩
    rcases hπ_surj b0 with ⟨z0, hz0⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · refine ⟨(1, n0, z0), ?_⟩
      dsimp only [f, towerPullback, fq]
      rw [hn0, hz0]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hv1_pos)) hg_ne
    · intro u n
      dsimp only [f, towerPullback, fq]
      rw [← Finset.mul_sum]
      set π := ZMod.castHom hqM (ZMod q)
      have hgroup : ∑ z : ZMod M, g (π n, π z) = ((M / q : ℕ) : ℂ) * ∑ b : ZMod q, g (π n, b) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have h1 : ∀ b ∈ (Finset.univ : Finset (ZMod q)),
            ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) = ((M / q : ℕ) : ℂ) * g (π n, b) := by
          intro b _
          have h2 : ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) =
              ∑ _z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, b) :=
            Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
          rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b15 hqM b, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      rw [hgroup, hg_zsum (π n), mul_zero, mul_zero]
    · intro u
      have h1 : ∀ n : ZMod M, ∑ z : ZMod M, f (u, n, z) = 0 := by
        intro n
        dsimp only [f, towerPullback, fq]
        rw [← Finset.mul_sum]
        set π := ZMod.castHom hqM (ZMod q)
        have hgroup : ∑ z : ZMod M, g (π n, π z) = ((M / q : ℕ) : ℂ) * ∑ b : ZMod q, g (π n, b) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          have h1' : ∀ b ∈ (Finset.univ : Finset (ZMod q)),
              ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) = ((M / q : ℕ) : ℂ) * g (π n, b) := by
            intro b _
            have h2' : ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) =
                ∑ _z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, b) :=
              Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
            rw [h2', Finset.sum_const, zmod_castHom_fiber_card_b15 hqM b, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1', ← Finset.mul_sum]
        rw [hgroup, hg_zsum (π n), mul_zero, mul_zero]
      simp [h1]
    · intro x
      dsimp only [f]
      rw [hS3.1 fq x]
      exact hfq_eig _
  -- Construct Mechanism A (`g(a, b) = [c * a + b = 0] - 1 / q`) & Mechanism B (`g(a, b) = [b = 0] - 1 / q`)!
  refine ⟨?_, ?_⟩
  · intro q hq2 hqM hq_pm1
    have : NeZero q := ⟨by omega⟩
    have hcop2q : Nat.Coprime 2 q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_right 2 p)).symm
    have hcoppq : Nat.Coprime p q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    have hp_eq1 : (p : ZMod q) = 1 := by
      have h1 : p - 1 + 1 = p := by omega
      have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_pm1
      have hc := congrArg (Nat.cast : ℕ → ZMod q) h1
      push_cast at hc; rw [h0, zero_add] at hc; exact hc.symm
    have hupInv_eq1 : (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      have h1 : (p : ZMod q) * (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [show (p : ZMod q) = ((ZMod.unitOfCoprime p hcoppq : (ZMod q)ˣ) : ZMod q) by simp]
        exact Units.mul_inv _
      rwa [hp_eq1, one_mul] at h1
    have hu2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
    let gA : ZMod q × ZMod q → ℂ := fun s => (if (c : ZMod q) * s.1 + s.2 = 0 then 1 else 0) - (1 : ℂ) / (q : ℂ)
    apply hBuild hq2 hqM gA
    · refine ⟨0, 0, ?_⟩
      dsimp only [gA]; simp only [mul_zero, add_zero, ↓reduceIte]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0
      have h1 : (1 : ℂ) = 1 / (q : ℂ) := sub_eq_zero.mp h0
      have h2 : (q : ℂ) = 1 := by field_simp [hqC] at h1; exact h1
      have h3 : q = 1 := by exact_mod_cast h2
      omega
    · intro a
      dsimp only [gA]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
      have h1 : ∑ b : ZMod q, (if (c : ZMod q) * a + b = 0 then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (-(c : ZMod q) * a)]
        · simp
        · intro b _ hb
          have hne : (c : ZMod q) * a + b ≠ 0 := fun h0 => hb (by linear_combination h0)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1]; field_simp [hqC]; ring
    · intro a b
      dsimp only [gA]
      have hiff : (c : ZMod q) * (2 * a) + 2 * b = 0 ↔ (c : ZMod q) * a + b = 0 := by
        have hrew : (c : ZMod q) * (2 * a) + 2 * b = 2 * ((c : ZMod q) * a + b) := by ring
        rw [hrew]; exact hu2q.mul_right_eq_zero
      simp [hiff]
    · intro a b
      dsimp only [gA]
      have hrew : (c : ZMod q) * ((((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 * a - 1)) +
          (2 * b + (c : ZMod q)) = 2 * ((c : ZMod q) * a + b) := by
        rw [hupInv_eq1]; ring
      have hiff : (c : ZMod q) * ((((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 * a - 1)) +
          (2 * b + (c : ZMod q)) = 0 ↔ (c : ZMod q) * a + b = 0 := by
        rw [hrew]; exact hu2q.mul_right_eq_zero
      simp [hiff]
  · intro q hq2 hqM hqc
    have : NeZero q := ⟨by omega⟩
    have hcop2q : Nat.Coprime 2 q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_right 2 p)).symm
    have hu2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
    have hc0 : (c : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr hqc
    let gB : ZMod q × ZMod q → ℂ := fun s => (if s.2 = 0 then 1 else 0) - (1 : ℂ) / (q : ℂ)
    apply hBuild hq2 hqM gB
    · refine ⟨0, 0, ?_⟩
      dsimp only [gB]; simp only [↓reduceIte]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0
      have h1 : (1 : ℂ) = 1 / (q : ℂ) := sub_eq_zero.mp h0
      have h2 : (q : ℂ) = 1 := by field_simp [hqC] at h1; exact h1
      have h3 : q = 1 := by exact_mod_cast h2
      omega
    · intro a
      dsimp only [gB]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
      have h1 : ∑ b : ZMod q, (if b = 0 then (1 : ℂ) else 0) = 1 := by simp
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1]; field_simp [hqC]; ring
    · intro a b
      dsimp only [gB]
      simp [hu2q.mul_right_eq_zero]
    · intro a b
      dsimp only [gB]
      rw [hc0, add_zero]
      simp [hu2q.mul_right_eq_zero]

/-- **§4C (`[JO3A]` + `[JP3B]` + `[JQ3B]`++): Collatz `3x + 1`, `5x + 1`, `7x + 1`, & Unique Mersenne Lock-Free `2D` Spectral-Gap Dichotomy**.
1. **Collatz `3x + 1` (`p = 3, c = 3`)**: STRICT `2D` spectral gap (`‖λ‖ < 4/3`) + exponential `2D` mixing
   on `V_⊥` for **EVERY `M ≥ 1` coprime to `6`** (ALL primes `q ≥ 5`, ALL prime powers `q^k`, ALL composites `35, 55, 77, ...`!)!
2. **`5x + 1` (`p = 5, c = 31`)**: STRICT `2D` spectral gap (`‖λ‖ < 6/5`) + exponential `2D` mixing on `V_⊥`
   for **EVERY `M ≥ 1` coprime to `310`**, CONTRASTED WITH exact ZERO spectral gap (`λ = 6/5`, pure `2D_{z ≠ 0}`
   eigenfunction) at the **UNIQUE locked prime `q = 31`**!
3. **Unique Collatz Mersenne Lock-Free Spectral Dichotomy**: For EVERY Mersenne prime `p = 2^r - 1` (`r ≥ 3`,
   e.g., `7x + 1`, `31x + 1`, `127x + 1`), `3 ∣ (p - 1)` forces an **EXACT ZERO-GAP `2D_{z ≠ 0}` eigenfunction
   `λ = (p + 1)/p` at `q = 3`**, whereas `7x + 1` at `q = 5` has a STRICT `2D` spectral gap (`‖λ‖ < 8/7`)! -/
theorem collatz_five_x_plus_one_and_mersenne_2d_spectral_gap_dichotomy :
    (∀ {M : ℕ} [NeZero M] (hcop6 : Nat.Coprime M 6),
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let hcop3M : Nat.Coprime 3 M := (hcop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      ∀ (lam : ℂ) (f : (ZMod 3)ˣ × ZMod M × ZMod M → ℂ),
        IsTwoDimZeroMean 3 M f → (∃ x, f x ≠ 0) →
        (∀ x, adelicTransferOp 3 M 3 (by decide) hcop3M f x = lam * f x) →
        ‖lam‖ < (4 : ℝ) / 3) ∧
    (∀ {M : ℕ} [NeZero M] (hcop310 : Nat.Coprime M 310),
      let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      let hcop5M : Nat.Coprime 5 M := (hcop310.coprime_dvd_right (by decide : 5 ∣ 310)).symm
      ∀ (lam : ℂ) (f : (ZMod 5)ˣ × ZMod M × ZMod M → ℂ),
        IsTwoDimZeroMean 5 M f → (∃ x, f x ≠ 0) →
        (∀ x, adelicTransferOp 5 M 31 (by decide) hcop5M f x = lam * f x) →
        ‖lam‖ < (6 : ℝ) / 5) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      ∃ f : (ZMod 5)ˣ × ZMod 31 × ZMod 31 → ℂ,
        (∃ x, f x ≠ 0) ∧
        (∀ u n, ∑ z : ZMod 31, f (u, n, z) = 0) ∧
        IsTwoDimZeroMean 5 31 f ∧
        ∀ x, adelicTransferOp 5 31 31 (by decide) (by decide) f x = ((6 : ℂ) / 5) * f x) ∧
    (∀ {r : ℕ} (hr : 3 ≤ r) (hp : Nat.Prime (2 ^ r - 1)),
      let p : ℕ := 2 ^ r - 1
      let _ : Fact (Nat.Prime p) := ⟨hp⟩
      have hp_odd : p % 2 = 1 := by
        rcases dvd_pow_self 2 (by omega : r ≠ 0) with ⟨m, hm⟩
        have h8 : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr)
        dsimp only [p]; omega
      have hcopp3 : Nat.Coprime p 3 := by
        have h3_dvd : 3 ∣ (p - 1) := by
          have h4_mod : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
            intro k; induction k with | zero => decide | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
          have h2_odd : r % 2 = 1 := by
            by_contra hev
            have hr2 : 2 ∣ r := by omega
            rcases hr2 with ⟨k, rfl⟩
            have hpow : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
            have hfac : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
              rw [hpow]
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
              have h2 : 1 ≤ (2 ^ k) ^ 2 := by nlinarith
              zify [h1, h2]; ring
            have hk2 : 2 ≤ k := by omega
            have hlt1 : 1 < 2 ^ k - 1 := by
              have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
              omega
            have hlt2 : 2 ^ k - 1 < 2 ^ (2 * k) - 1 := by
              have hpos : 0 < 2 ^ k - 1 := by omega
              have h2 : 1 < 2 ^ k + 1 := by omega
              rw [hfac]; exact lt_mul_of_one_lt_right hpos h2
            have hd : (2 ^ k - 1) ∣ (2 ^ (2 * k) - 1) := ⟨2 ^ k + 1, hfac⟩
            rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega
          have hsplit : 2 ^ r = 2 * 4 ^ (r / 2) := by
            conv_lhs => rw [show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul]
            ring
          have h8 : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr)
          have hmod : 2 ^ r % 3 = 2 := by rw [hsplit, Nat.mul_mod, h4_mod]
          dsimp only [p]; omega
        rw [Nat.coprime_comm]
        exact Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd => by
          have h1 : 3 ∣ 1 := by
            have h8 : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr)
            have hsub := Nat.dvd_sub hd h3_dvd
            rwa [show p - (p - 1) = 1 by dsimp only [p]; omega] at hsub
          exact absurd (Nat.le_of_dvd (by decide) h1) (by decide))
      ∃ f : (ZMod p)ˣ × ZMod 3 × ZMod 3 → ℂ,
        (∃ x, f x ≠ 0) ∧
        (∀ u n, ∑ z : ZMod 3, f (u, n, z) = 0) ∧
        IsTwoDimZeroMean p 3 f ∧
        ∀ x, adelicTransferOp p 3 (p : ℤ) hp_odd hcopp3 f x = (((p : ℂ) + 1) / (p : ℂ)) * f x) ∧
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      ∀ (lam : ℂ) (f : (ZMod 7)ˣ × ZMod 5 × ZMod 5 → ℂ),
        IsTwoDimZeroMean 7 5 f → (∃ x, f x ≠ 0) →
        (∀ x, adelicTransferOp 7 5 7 (by decide) (by decide) f x = lam * f x) →
        ‖lam‖ < (8 : ℝ) / 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ hcop6
    dsimp only
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcop2 : Nat.Coprime M 2 := hcop6.coprime_dvd_right (by decide)
    have hcop3 : Nat.Coprime M 3 := hcop6.coprime_dvd_right (by decide)
    have hcop12 : Nat.Coprime M (2 * 3 * (3 - 1)) := by
      have : 2 * 3 * (3 - 1) = (2 * 2) * 3 := by decide
      rw [this]; exact (hcop2.mul_right hcop2).mul_right hcop3
    have huc3 : IsUnit ((3 : ℤ) : ZMod M) := by simpa using (ZMod.isUnit_iff_coprime 3 M).mpr hcop3.symm
    have h := (universal_unlocked_2d_primitivity_and_exponential_spectral_gap (p := 3) (M := M) (c := 3)
      (by decide) (by decide) hcop12 huc3).2.1
    intro lam f hf hne heig
    have hlt := h lam f hf hne heig
    norm_num at hlt; exact hlt
  · intro M _ hcop310
    dsimp only
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hcop2 : Nat.Coprime M 2 := hcop310.coprime_dvd_right (by decide)
    have hcop5 : Nat.Coprime M 5 := hcop310.coprime_dvd_right (by decide)
    have hcop31 : Nat.Coprime M 31 := hcop310.coprime_dvd_right (by decide)
    have hcop40 : Nat.Coprime M (2 * 5 * (5 - 1)) := by
      have : 2 * 5 * (5 - 1) = (2 * (2 * 2)) * 5 := by decide
      rw [this]; exact (hcop2.mul_right (hcop2.mul_right hcop2)).mul_right hcop5
    have huc31 : IsUnit ((31 : ℤ) : ZMod M) := by simpa using (ZMod.isUnit_iff_coprime 31 M).mpr hcop31.symm
    have h := (universal_unlocked_2d_primitivity_and_exponential_spectral_gap (p := 5) (M := M) (c := 31)
      (by decide) (by decide) hcop40 huc31).2.1
    intro lam f hf hne heig
    have hlt := h lam f hf hne heig
    norm_num at hlt; exact hlt
  · dsimp only
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h := (universal_locked_zero_spectral_gap_obstruction (p := 5) (M := 31) (c := 31)
      (by decide) (by decide) (by decide)).2 (q := 31) (by decide) (dvd_refl 31) (dvd_refl 31)
    rcases h with ⟨f, h1, h2, h3, h4⟩
    refine ⟨f, h1, h2, h3, fun x => ?_⟩
    have hx := h4 x; norm_num at hx; exact hx
  · intro r hr hp
    dsimp only
    set p : ℕ := 2 ^ r - 1
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have h8 : 8 ≤ 2 ^ r := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have hp3 : 3 ≤ p := by dsimp only [p]; omega
    have hp_odd : p % 2 = 1 := by
      rcases dvd_pow_self 2 (by omega : r ≠ 0) with ⟨m, hm⟩
      dsimp only [p]; omega
    have h3_dvd : 3 ∣ (p - 1) := by
      have h4_mod : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
        intro k; induction k with | zero => decide | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      have h2_odd : r % 2 = 1 := by
        by_contra hev
        have hr2 : 2 ∣ r := by omega
        rcases hr2 with ⟨k, rfl⟩
        have hpow : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
        have hfac : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
          rw [hpow]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have h2 : 1 ≤ (2 ^ k) ^ 2 := by nlinarith
          zify [h1, h2]; ring
        have hk2 : 2 ≤ k := by omega
        have hlt1 : 1 < 2 ^ k - 1 := by
          have : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
          omega
        have hlt2 : 2 ^ k - 1 < 2 ^ (2 * k) - 1 := by
          have hpos : 0 < 2 ^ k - 1 := by omega
          have h2 : 1 < 2 ^ k + 1 := by omega
          rw [hfac]; exact lt_mul_of_one_lt_right hpos h2
        have hd : (2 ^ k - 1) ∣ (2 ^ (2 * k) - 1) := ⟨2 ^ k + 1, hfac⟩
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega
      have hsplit : 2 ^ r = 2 * 4 ^ (r / 2) := by
        conv_lhs => rw [show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul]
        ring
      have hmod : 2 ^ r % 3 = 2 := by rw [hsplit, Nat.mul_mod, h4_mod]
      dsimp only [p]; omega
    have hcop3p : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd => by
      have h1 : 3 ∣ 1 := by
        have hsub := Nat.dvd_sub hd h3_dvd
        rwa [show p - (p - 1) = 1 by omega] at hsub
      exact absurd (Nat.le_of_dvd (by decide) h1) (by decide))
    have hcop3_2p : Nat.Coprime 3 (2 * p) := (by decide : Nat.Coprime 3 2).mul_right hcop3p
    exact (universal_locked_zero_spectral_gap_obstruction (p := p) (M := 3) (c := (p : ℤ))
      hp3 hp_odd hcop3_2p).1 (q := 3) (by decide) (dvd_refl 3) h3_dvd
  · dsimp only
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have h := (universal_unlocked_2d_primitivity_and_exponential_spectral_gap (p := 7) (M := 5) (c := 7)
      (by decide) (by decide) (by decide) (by simpa using (ZMod.isUnit_iff_coprime 7 5).mpr (by decide))).2.1
    intro lam f hf hne heig
    have hlt := h lam f hf hne heig
    norm_num at hlt; exact hlt

private theorem eq_pow_of_only_prime_dvd_b15 {r : ℕ} (hr : Nat.Prime r) :
    ∀ n : ℕ, 1 ≤ n → (∀ q : ℕ, Nat.Prime q → q ∣ n → q = r) → ∃ k : ℕ, n = r ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn honly
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hn1
      have hqr : q = r := honly q hq_prime hq_dvd
      rw [hqr] at hq_dvd
      rcases hq_dvd with ⟨m, rfl⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hn
      have hm_lt : m < r * m := by
        have hr2 := hr.two_le
        nlinarith
      have hm_only : ∀ q', Nat.Prime q' → q' ∣ m → q' = r :=
        fun q' hq' hqm => honly q' hq' (dvd_mul_of_dvd_right hqm r)
      obtain ⟨k, hk⟩ := ih m hm_lt hm_pos hm_only
      exact ⟨k + 1, by rw [hk, pow_succ']⟩

/-- **§4D (`[JR3A]`): Unique Lock-Free `2D` Adelic Branching Tree Arithmetic Classification**.
For **EVERY** odd prime `p ≥ 3` and **EVERY** cycle length `L ≥ 2`:
`{q odd prime ≠ p : q ∣ (p - 1) · (2 ^ L - 1)} = ∅  ↔  (p, L) = (3, 2)`!
Elementary `mod 4` + `mod 8` proof (ZERO Zsigmondy, ZERO Catalan):
- If `p - 1` has no odd prime factor `≠ p`, then `p - 1 = 2 ^ k` (`k ≥ 1`).
- If `2 ^ L - 1` has no odd prime factor `≠ p`, then `2 ^ L - 1 = p ^ m` (`m ≥ 1`).
- For `k ≥ 2`, `p ≡ 1 (mod 4) ⇒ p ^ m ≡ 1 (mod 4) ≠ 3 ≡ 2 ^ L - 1 (mod 4)`, forcing `k = 1`, i.e., `p = 3`.
- For `p = 3` and `L ≥ 3`, `3 ^ m mod 8 ∈ {1, 3} ≠ 7 ≡ 2 ^ L - 1 (mod 8)`, forcing `L = 2`!
Consequently, **Collatz `3x + 1` on `B_3(1)` (`p = 3, L = 2`) is the UNIQUE lock-free `2D` adelic branching
tree among ALL odd primes `p ≥ 3` and ALL cycle lengths `L ≥ 2`**! -/
theorem unique_lock_free_2d_adelic_branching_tree_arithmetic_classification
    {p L : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) (hL2 : 2 ≤ L) :
    (∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → ¬ q ∣ (p - 1) * (2 ^ L - 1)) ↔ (p = 3 ∧ L = 2) := by
  constructor
  · intro hnone
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    -- Step 1: Every prime dividing `p - 1` equals `2`, so `p - 1 = 2 ^ k`.
    have hpm1_only2 : ∀ q : ℕ, Nat.Prime q → q ∣ (p - 1) → q = 2 := by
      intro q hq hqd
      by_contra hq2
      have hqp : q ≠ p := by
        have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqd
        omega
      exact hnone q hq hq2 hqp (dvd_mul_of_dvd_left hqd _)
    obtain ⟨k, hk⟩ := eq_pow_of_only_prime_dvd_b15 Nat.prime_two (p - 1) (by omega) hpm1_only2
    -- Step 2: Every prime dividing `2 ^ L - 1` equals `p`, so `2 ^ L - 1 = p ^ m`.
    have h4_le : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL2)
    have h2L_odd : (2 ^ L - 1) % 2 = 1 := by
      have hd2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      rcases hd2 with ⟨t, ht⟩; omega
    have h2Lm1_onlyp : ∀ q : ℕ, Nat.Prime q → q ∣ (2 ^ L - 1) → q = p := by
      intro q hq hqd
      by_contra hqp
      have hq2 : q ≠ 2 := by
        intro h2; subst h2
        rcases hqd with ⟨t, ht⟩; omega
      exact hnone q hq hq2 hqp (dvd_mul_of_dvd_right hqd _)
    obtain ⟨m, hm⟩ := eq_pow_of_only_prime_dvd_b15 hp (2 ^ L - 1) (by omega) h2Lm1_onlyp
    -- Step 3: `mod 4` forces `k = 1`, hence `p = 3`!
    have h2L_mod4 : (2 ^ L - 1) % 4 = 3 := by
      have hsplit : 2 ^ L = 4 * 2 ^ (L - 2) := by
        conv_lhs => rw [show L = 2 + (L - 2) by omega, pow_add]
        norm_num
      omega
    have hk_le1 : k ≤ 1 := by
      by_contra hk2
      have h4_dvd_pm1 : 4 ∣ (p - 1) := by
        rw [hk]
        have : 2 ^ k = 4 * 2 ^ (k - 2) := by
          conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]
          norm_num
        exact ⟨2 ^ (k - 2), this⟩
      have hp_mod4 : p % 4 = 1 := by rcases h4_dvd_pm1 with ⟨t, ht⟩; omega
      have hpm_mod4 : ∀ j : ℕ, (p ^ j) % 4 = 1 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hp_mod4]
      have hcontra := hpm_mod4 m
      rw [← hm] at hcontra
      omega
    have hk_ge1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hk; omega
    have hp_eq3 : p = 3 := by
      have : k = 1 := by omega
      subst this; norm_num at hk; omega
    -- Step 4: `mod 8` forces `L = 2`!
    have hL_le2 : L ≤ 2 := by
      by_contra hL3
      have h8_le : 8 ≤ 2 ^ L := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2L_mod8 : (2 ^ L - 1) % 8 = 7 := by
        have hsplit : 2 ^ L = 8 * 2 ^ (L - 3) := by
          conv_lhs => rw [show L = 3 + (L - 3) by omega, pow_add]
          norm_num
        omega
      have h3m_mod8 : ∀ j : ℕ, (3 ^ j) % 8 = 1 ∨ (3 ^ j) % 8 = 3 := by
        intro j
        induction j with
        | zero => left; decide
        | succ j ih =>
          rw [pow_succ, Nat.mul_mod]
          rcases ih with h1 | h3
          · right; simp [h1]
          · left; simp [h3]
      have hcontra := h3m_mod8 m
      rw [← hp_eq3, ← hm] at hcontra
      omega
    exact ⟨hp_eq3, by omega⟩
  · rintro ⟨rfl, rfl⟩ q hq hq2 hq3 hqd
    have h6 : (3 - 1) * (2 ^ 2 - 1) = 6 := by decide
    rw [h6] at hqd
    have hle : q ≤ 6 := Nat.le_of_dvd (by decide) hqd
    have hge2 : 2 ≤ q := hq.two_le
    interval_cases q
    · exact absurd rfl hq2
    · exact absurd rfl hq3
    · exact absurd hq (by decide)
    · exact absurd hqd (by decide)
    · exact absurd hq (by decide)

/-! ## §5. Master Capstone -/

/-- **Phase 25 Pillar 3 Batch 15 Master Theorem (`[JO3]` + `[JP3]` + `[JQ3]` + `[JR3A]`++)**:
Packages all six pillars of the Universal `2D` Adelic Transfer Operator Spectral Theory into one
unified statement:
1. Exact `(ℤ/pℤ)^×` branching growth law `1^T G_p = ((p + 1)/p) 1^T` & closed-form right Perron eigenvector;
2. Exact universal `z`-Fourier shift & `((p - 1) M) × ((p - 1) M)` `L`-step monodromy reduction;
3. Exact universal `d ∣ M` tower pullback-shell spectral split (`M_M` commutes with `pull_d` and `avg_d`);
4. Universal unlocked `2D` primitivity, exponential mixing on `V_⊥`, strict spectral gap `‖λ‖ < (p + 1)/p`,
   & exact peripheral rigidity for ALL `gcd(M, 2 p (p - 1)) = 1`, `IsUnit (c : ZMod M)`;
5. Universal locked zero-gap obstructions (`q ∣ (p - 1)` AND `q ∣ c`) + Collatz `3x + 1` / `5x + 1` /
   `7x + 1` / Unique Mersenne Lock-Free `2D` Spectral-Gap Dichotomy;
6. Unique Lock-Free `2D` Adelic Branching Tree Arithmetic Classification: `{q odd prime ≠ p : q ∣ (p - 1)(2^L - 1)} = ∅ ↔ (p, L) = (3, 2)`! -/
theorem universal_2d_adelic_transfer_operator_monodromy_tower_split_and_spectral_gap_dichotomy_master :
    (∀ {p M : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      (∀ f : (ZMod p)ˣ → ℂ,
        ∑ u : (ZMod p)ˣ, baseBranchOp p hp_odd f u = (((p : ℂ) + 1) / (p : ℂ)) * ∑ u : (ZMod p)ˣ, f u) ∧
      (∀ (L : ℕ) (ξ : ZMod M), (2 : ZMod M) ^ L * ξ = ξ →
        ∀ (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
          (adelicTransferOp p M c hp_odd hcoppM)^[L]
              (fun y => g (y.1, y.2.1) * adelicChar M (ξ * y.2.2)) x =
            zFourierMonodromy p M c hp_odd hcoppM L ξ g (x.1, x.2.1) * adelicChar M (ξ * x.2.2))) ∧
    (∀ {p d M : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero d] [NeZero M] (hp_odd : p % 2 = 1) (hdM : d ∣ M)
      (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M),
        towerFiberAvg hdM (adelicTransferOp p M c hp_odd hcoppM F) x =
          adelicTransferOp p M c hp_odd hcoppM (towerFiberAvg hdM F) x) ∧
    (∀ {p M : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p * (p - 1))), IsUnit (c : ZMod M) →
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) _)).symm
      ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ),
        IsTwoDimZeroMean p M f → (∃ x, f x ≠ 0) →
        (∀ x, adelicTransferOp p M c hp_odd hcoppM f x = lam * f x) →
        ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ)) ∧
    (∀ {p M : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∀ {q : ℕ}, 2 ≤ q → q ∣ M → (q ∣ (p - 1) ∨ (q : ℤ) ∣ c) →
        ∃ f : (ZMod p)ˣ × ZMod M × ZMod M → ℂ,
          (∃ x, f x ≠ 0) ∧
          (∀ u n, ∑ z : ZMod M, f (u, n, z) = 0) ∧
          IsTwoDimZeroMean p M f ∧
          ∀ x, adelicTransferOp p M c hp_odd hcoppM f x = (((p : ℂ) + 1) / (p : ℂ)) * f x) ∧
    (∀ {p L : ℕ}, Nat.Prime p → p % 2 = 1 → 2 ≤ L →
      ((∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → ¬ q ∣ (p - 1) * (2 ^ L - 1)) ↔ (p = 3 ∧ L = 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p M c _ _ hp3 hp_odd hcopM
    exact ⟨(universal_branching_growth_law_and_perron_eigenvector (c := c) hp3 hp_odd hcopM).1,
      (universal_z_fourier_shift_and_monodromy_reduction (c := c) hp_odd _).2.2⟩
  · intro p d M c _ _ _ hp_odd hdM hcopM
    exact (universal_tower_pullback_shell_spectral_split (c := c) hp_odd hdM hcopM).2.1
  · intro p M c _ _ hp3 hp_odd hcopM huc
    exact (universal_unlocked_2d_primitivity_and_exponential_spectral_gap hp3 hp_odd hcopM huc).2.1
  · intro p M c _ _ hp3 hp_odd hcopM
    dsimp only
    intro q hq2 hqM hlock
    rcases hlock with h1 | h2
    · exact (universal_locked_zero_spectral_gap_obstruction (c := c) hp3 hp_odd hcopM).1 hq2 hqM h1
    · exact (universal_locked_zero_spectral_gap_obstruction (c := c) hp3 hp_odd hcopM).2 hq2 hqM h2
  · intro p L hp hp_odd hL2
    exact unique_lock_free_2d_adelic_branching_tree_arithmetic_classification hp hp_odd hL2

end UniversalTwoDimensionalAdelicTransferOperatorMonodromyTowerSplitAndSpectralGapDichotomy

end
