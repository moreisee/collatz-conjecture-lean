module

public import Collatz.BernsteinTwoAdic
public import Collatz.CollatzKoopmanAndWalshSpectrum
public import Collatz.CollatzTransferOperatorAndRuelleZeta
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Exact `2`-Adic Volkenborn Integrals of `T^m`, `Φ⁻¹`, and `Φ`, Jacobsthal `v_2(V(T^m)) = -m` Valuation Rigidity, & The Master Unification `∫_{ℤ_2} P(Φ_{a, b}^{-1}(w)) dμ_{Volk}(w) == Λ_{a, b}(P)`

This standalone module develops the complete `2`-adic Volkenborn integration theory of the Collatz
dynamical system (`T^m`), the Bernstein–Lagarias conjugacy (`Φ`), and its nowhere-differentiable
inverse (`Φ_{a,b}⁻¹ = affPsi a b`) using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums, and zero integration library:

1. **Part 1 — Exact `2`-Adic Volkenborn Integral Engine & Classical Bernoulli Laws**:
   - Finite level-`k` Volkenborn Riemann sums `volkSum f k = (2^k)⁻¹ * ∑_{r < 2^k} f(r)` and limit
     predicate `HasVolkenbornIntegral f I`.
   - Exact linearity, uniqueness, even/odd dyadic splitting, shift-difference identity
     `volkSum (f (· + 1)) k - volkSum f k = (f (2^k) - f 0) / 2^k`, classical Volkenborn fundamental
     theorem (`HasDerivAt` at `0` ⇒ `∫ f(x + 1) = ∫ f(x) + f'(0)`), and exact classical Bernoulli
     evaluations `∫ 1 = 1` (`B_0`), `∫ x = -1/2` (`B_1`), `∫ x^2 = 1/6` (`B_2`).
2. **Part 2 — Exact Volkenborn Integrability & `v_2(V(T^m)) = -m` Valuation Rigidity of ALL `T^m`**:
   - Direct Jacobsthal odd-parity theorem (`∀ k ≥ 2, #{r < 2^k : Odd (compIter k r)} % 2 = 1`)
     bridged with `Collatz.CollatzKoopmanAndWalshSpectrum.card_odd_compIter_mod_two`, plus the exact
     `∑_{r < 2^m} 3^(compOddCount m r) = 4^m` identity.
   - Exact finite-level stabilization: for ALL `m : ℕ` and ALL `k ≥ m`,
     `volkSum (compStep2^[m]) k = volkCollatzIter m + 2^k / 2`, yielding
     `HasVolkenbornIntegral (compStep2^[m]) (volkCollatzIter m)` with explicit exact values
     `V(T^0) = -1/2, V(T^1) = 0, V(T^2) = 3/4, V(T^3) = 13/8, V(T^4) = 59/16`.
   - Exact increment formula `V(T^{m+1}) - V(T^m) = 1/4 + (1/4) * 2^(-m) * ∑_{r < 2^m} 3^{o_m(r)} (-1)^{T^m(r)}`
     and exact valuation rigidity `‖volkCollatzIter m‖ = 2^m` (`v_2(V(T^m)) = -m`) for ALL `m ≥ 2`!
3. **Part 3 — The Master Unification `∫_{ℤ_2} P(Φ_{a,b}^{-1}(w)) dμ_{Volk}(w) == Λ_{a,b}(P)`**:
   - Exact 10-line Riemann-sum ↔ transfer-operator identity: for EVERY odd `a ≥ 3`, odd `b`, EVERY
     polynomial `P ∈ ℚ[X]`, and EVERY `k : ℕ`,
     `volkSum (fun w => Polynomial.aeval (affPsi a b w : ℚ_[2]) P) k = (((polyTransfer a b)^[k] P).eval 0 : ℚ_[2])`.
   - Combining with `Collatz.CollatzTransferOperatorAndRuelleZeta.real_vs_twoAdic_spectral_duality`,
     EVERY polynomial of the NOWHERE-DIFFERENTIABLE conjugacy inverse `affPsi a b` is
     Volkenborn-integrable with exact integral `invFunctional a b P`!
   - Exact closed-form linear Riemann sum `V_k(Φ_{a,b}⁻¹) = (b/2) * (1 - ((a+1)/a)^k)` (Collatz
     `(1 - (4/3)^k) / 2`, quadratic increment norm `‖V_{k+1}(Φ⁻¹) - V_k(Φ⁻¹)‖ = (1/2)^(2k - 1)`),
     exact mean `+b/2` (`+1/2` for Collatz, opposite sign to `B_1 = -1/2`), quadratic moment
     `b^2 / (2(a^2 + 2))` (`1/22` for Collatz), and negative `2`-adic Volkenborn variance
     `-(ab)^2 / (4(a^2 + 2))` (`-9/44` for Collatz).
4. **Part 4 — Stark `Φ` vs `Φ⁻¹` Volkenborn Asymmetry & `1/2 + 2 ℤ_2` Confinement of `V_k(Φ)`**:
   - Exact difference identity `V_{k+1}(Φ) - V_k(Φ) = 2⁻¹ * ∑_{r < 2^k} (Φ(T^k(r + 2^k)) - Φ(T^k(r)))`,
     proving `‖V_{k+1}(Φ) - V_k(Φ)‖ ≤ 1/2` for ALL `k ≥ 1` and `‖V_k(Φ) - 1/2‖ ≤ 1/2` (`V_k(Φ) ∈ 1/2 + 2 ℤ_2`)
     for ALL `k ≥ 2`, plus the exact `mod 8` criterion `‖V_{k+1}(Φ) - V_k(Φ)‖ = 1/2 ↔ #{r < 2^(k+1) : T^k(r) % 4 = 1} % 2 = 1`
     (`k ≥ 2`), certifying `‖V_{k+1}(Φ) - V_k(Φ)‖ = 1/2` at `k ∈ {1, 3, 4, 5, 9, 10, 11}` in stark
     contrast to `Φ⁻¹`'s `2^{-(2k - 1)}` decay (`1/2` vs `2^{-21}` at `k = 11`).
5. **Part 5 — Master Capstone**: `two_adic_volkenborn_integrals_master`.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology Polynomial

/-!
## Part 1: Exact `2`-Adic Volkenborn Integral Engine & Classical Bernoulli Laws
-/

section Part1VolkenbornEngine

/-- Level-`k` `2`-adic Volkenborn Riemann sum `V_k(f) = 2^(-k) * ∑_{r < 2^k} f(r)` in `ℚ_[2]`. -/
noncomputable def volkSum (f : ℤ_[2] → ℚ_[2]) (k : ℕ) : ℚ_[2] :=
  ((2 : ℚ_[2]) ^ k)⁻¹ * ∑ r ∈ Finset.range (2 ^ k), f (r : ℤ_[2])

/-- A function `f : ℤ_[2] → ℚ_[2]` has `2`-adic Volkenborn integral `I ∈ ℚ_[2]` iff
`V_k(f) → I` in `ℚ_[2]` as `k → ∞`. -/
def HasVolkenbornIntegral (f : ℤ_[2] → ℚ_[2]) (I : ℚ_[2]) : Prop :=
  Tendsto (volkSum f) atTop (nhds I)

/-- Helper: `2 ≠ 0` in `ℚ_[2]`. -/
private theorem two_ne_zero_Q2 : (2 : ℚ_[2]) ≠ 0 := by
  exact_mod_cast (by decide : (2 : ℕ) ≠ 0)

/-- Helper: `‖(2 : ℚ_[2])‖ = 1 / 2`. -/
theorem norm_two_Q2 : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
  simpa only [Nat.cast_ofNat, one_div] using h

/-- Helper: `‖(2 : ℚ_[2]) ^ k‖ = (1 / 2 : ℝ) ^ k`. -/
theorem norm_two_pow_Q2 (k : ℕ) : ‖(2 : ℚ_[2]) ^ k‖ = (1 / 2 : ℝ) ^ k := by
  rw [norm_pow, norm_two_Q2]

/-- `(2 : ℚ_[2]) ^ k → 0` in `ℚ_[2]` as `k → ∞`. -/
theorem tendsto_two_pow_Q2_zero : Tendsto (fun k : ℕ => (2 : ℚ_[2]) ^ k) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_two_pow_Q2]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem volkSum_zero (f : ℤ_[2] → ℚ_[2]) : volkSum f 0 = f 0 := by
  unfold volkSum
  simp

theorem volkSum_add (f g : ℤ_[2] → ℚ_[2]) (k : ℕ) :
    volkSum (fun x => f x + g x) k = volkSum f k + volkSum g k := by
  unfold volkSum
  rw [Finset.sum_add_distrib, mul_add]

theorem volkSum_sub (f g : ℤ_[2] → ℚ_[2]) (k : ℕ) :
    volkSum (fun x => f x - g x) k = volkSum f k - volkSum g k := by
  unfold volkSum
  rw [Finset.sum_sub_distrib, mul_sub]

theorem volkSum_const_mul (c : ℚ_[2]) (f : ℤ_[2] → ℚ_[2]) (k : ℕ) :
    volkSum (fun x => c * f x) k = c * volkSum f k := by
  unfold volkSum
  rw [← Finset.mul_sum, mul_left_comm]

theorem volkSum_const (c : ℚ_[2]) (k : ℕ) :
    volkSum (fun _ => c) k = c := by
  unfold volkSum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k two_ne_zero_Q2), one_mul]

/-- Helper: splitting `∑_{r < 2 * n} g r` into even `2 * q` and odd `2 * q + 1`. -/
private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ r ∈ Finset.range (2 * n), g r =
      (∑ q ∈ Finset.range n, g (2 * q)) + ∑ q ∈ Finset.range n, g (2 * q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

/-- **Exact Dyadic Even/Odd Splitting Identity**:
`volkSum f (k + 1) = 2⁻¹ * (volkSum (fun x => f (2 * x)) k + volkSum (fun x => f (2 * x + 1)) k)`. -/
theorem volkSum_even_odd_split (f : ℤ_[2] → ℚ_[2]) (k : ℕ) :
    volkSum f (k + 1) =
      (2 : ℚ_[2])⁻¹ * (volkSum (fun x => f (2 * x)) k + volkSum (fun x => f (2 * x + 1)) k) := by
  unfold volkSum
  rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ'], sum_range_two_mul (2 ^ k)]
  have hev : ∑ q ∈ Finset.range (2 ^ k), f ((2 * q : ℕ) : ℤ_[2]) =
      ∑ q ∈ Finset.range (2 ^ k), f (2 * (q : ℤ_[2])) := by
    refine Finset.sum_congr rfl fun q _ => by push_cast; rfl
  have hodd : ∑ q ∈ Finset.range (2 ^ k), f ((2 * q + 1 : ℕ) : ℤ_[2]) =
      ∑ q ∈ Finset.range (2 ^ k), f (2 * (q : ℤ_[2]) + 1) := by
    refine Finset.sum_congr rfl fun q _ => by push_cast; rfl
  rw [hev, hodd, pow_succ', mul_inv, mul_add]
  ring

theorem HasVolkenbornIntegral.unique {f : ℤ_[2] → ℚ_[2]} {I J : ℚ_[2]}
    (hI : HasVolkenbornIntegral f I) (hJ : HasVolkenbornIntegral f J) : I = J :=
  tendsto_nhds_unique hI hJ

theorem HasVolkenbornIntegral.add {f g : ℤ_[2] → ℚ_[2]} {I J : ℚ_[2]}
    (hf : HasVolkenbornIntegral f I) (hg : HasVolkenbornIntegral g J) :
    HasVolkenbornIntegral (fun x => f x + g x) (I + J) := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun x => f x + g x) = fun k => volkSum f k + volkSum g k :=
    funext (volkSum_add f g)
  rw [heq]
  exact Filter.Tendsto.add hf hg

theorem HasVolkenbornIntegral.sub {f g : ℤ_[2] → ℚ_[2]} {I J : ℚ_[2]}
    (hf : HasVolkenbornIntegral f I) (hg : HasVolkenbornIntegral g J) :
    HasVolkenbornIntegral (fun x => f x - g x) (I - J) := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun x => f x - g x) = fun k => volkSum f k - volkSum g k :=
    funext (volkSum_sub f g)
  rw [heq]
  exact Filter.Tendsto.sub hf hg

theorem HasVolkenbornIntegral.const_mul {f : ℤ_[2] → ℚ_[2]} {I : ℚ_[2]} (c : ℚ_[2])
    (hf : HasVolkenbornIntegral f I) :
    HasVolkenbornIntegral (fun x => c * f x) (c * I) := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun x => c * f x) = fun k => c * volkSum f k :=
    funext (volkSum_const_mul c f)
  rw [heq]
  exact Filter.Tendsto.const_mul c hf

theorem HasVolkenbornIntegral.const (c : ℚ_[2]) :
    HasVolkenbornIntegral (fun _ => c) c := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun _ => c) = fun _ => c := funext (volkSum_const c)
  rw [heq]
  exact tendsto_const_nhds

/-- **Exact Shift-Difference Identity**:
`volkSum (fun x => f (x + 1)) k - volkSum f k = (f (2^k) - f 0) / 2^k`. -/
theorem volkSum_shift_sub (f : ℤ_[2] → ℚ_[2]) (k : ℕ) :
    volkSum (fun x => f (x + 1)) k - volkSum f k =
      (f ((2 : ℤ_[2]) ^ k) - f 0) / (2 : ℚ_[2]) ^ k := by
  unfold volkSum
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have htele : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, (f ((r : ℤ_[2]) + 1) - f (r : ℤ_[2])) = f (N : ℤ_[2]) - f 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htele (2 ^ k)]
  push_cast
  rw [div_eq_inv_mul]

/-- **Classical Volkenborn Fundamental Shift Theorem** (via `HasDerivAt` at `0`):
if `g : ℚ_[2] → ℚ_[2]` extends `f` on `ℤ_[2]` with `HasDerivAt g L 0`, and
`HasVolkenbornIntegral f I`, then `HasVolkenbornIntegral (fun x => f (x + 1)) (I + L)`! -/
theorem hasVolkenbornIntegral_shift_of_hasDerivAt {f : ℤ_[2] → ℚ_[2]} {g : ℚ_[2] → ℚ_[2]}
    {I L : ℚ_[2]} (hext : ∀ x : ℤ_[2], g (x : ℚ_[2]) = f x) (hderiv : HasDerivAt g L 0)
    (hI : HasVolkenbornIntegral f I) :
    HasVolkenbornIntegral (fun x => f (x + 1)) (I + L) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hpow_ne : ∀ k : ℕ, (2 : ℚ_[2]) ^ k ≠ 0 := fun k => pow_ne_zero k two_ne_zero_Q2
  have hnhds_ne : Tendsto (fun k : ℕ => (2 : ℚ_[2]) ^ k) atTop (nhdsWithin 0 {(0 : ℚ_[2])}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_two_pow_Q2_zero, Eventually.of_forall fun k => hpow_ne k⟩
  have hquot : Tendsto (fun k : ℕ => (f ((2 : ℤ_[2]) ^ k) - f 0) / (2 : ℚ_[2]) ^ k)
      atTop (nhds L) := by
    have hcomp := hslope.comp hnhds_ne
    refine hcomp.congr fun k => ?_
    change ((2 : ℚ_[2]) ^ k)⁻¹ • (g (0 + (2 : ℚ_[2]) ^ k) - g 0) =
      (f ((2 : ℤ_[2]) ^ k) - f 0) / (2 : ℚ_[2]) ^ k
    rw [zero_add, smul_eq_mul, ← div_eq_inv_mul]
    have h1 : g ((2 : ℚ_[2]) ^ k) = f ((2 : ℤ_[2]) ^ k) := by
      have hc : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ k := by
        rw [PadicInt.coe_pow]; rfl
      rw [← hc]; exact hext ((2 : ℤ_[2]) ^ k)
    have h0 : g 0 = f 0 := by
      simpa only [PadicInt.coe_zero] using hext 0
    rw [h1, h0]
  unfold HasVolkenbornIntegral
  have hsum : Tendsto (fun k => volkSum f k + (f ((2 : ℤ_[2]) ^ k) - f 0) / (2 : ℚ_[2]) ^ k)
      atTop (nhds (I + L)) := Filter.Tendsto.add hI hquot
  refine hsum.congr fun k => ?_
  have hs := volkSum_shift_sub f k
  linear_combination -hs

/-- Exact level-`k` Bernoulli-1 sum: `volkSum id k = ((2 : ℚ_[2]) ^ k - 1) / 2`. -/
theorem volkSum_id (k : ℕ) :
    volkSum (fun x : ℤ_[2] => (x : ℚ_[2])) k = ((2 : ℚ_[2]) ^ k - 1) / 2 := by
  have hsum : ∀ N : ℕ, 2 * ∑ r ∈ Finset.range N, (r : ℚ_[2]) = (N : ℚ_[2]) * ((N : ℚ_[2]) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  unfold volkSum
  have hcast : ∑ r ∈ Finset.range (2 ^ k), (((r : ℕ) : ℤ_[2]) : ℚ_[2]) =
      ∑ r ∈ Finset.range (2 ^ k), (r : ℚ_[2]) :=
    Finset.sum_congr rfl fun r _ => by simp
  rw [hcast]
  have h2k : 2 * ∑ r ∈ Finset.range (2 ^ k), (r : ℚ_[2]) =
      (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ k - 1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum (2 ^ k)
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  have hne2k : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k hne2
  field_simp [hne2, hne2k]
  linear_combination h2k

/-- Exact level-`k` Bernoulli-2 sum:
`volkSum (· ^ 2) k = (1 / 6) - (1 / 2) * 2^k + (1 / 3) * (2^k)^2`. -/
theorem volkSum_sq (k : ℕ) :
    volkSum (fun x : ℤ_[2] => (x : ℚ_[2]) ^ 2) k =
      (1 / 6 : ℚ_[2]) - (1 / 2 : ℚ_[2]) * (2 : ℚ_[2]) ^ k +
        (1 / 3 : ℚ_[2]) * ((2 : ℚ_[2]) ^ k) ^ 2 := by
  have hsum : ∀ N : ℕ,
      6 * ∑ r ∈ Finset.range N, (r : ℚ_[2]) ^ 2 =
        (N : ℚ_[2]) * ((N : ℚ_[2]) - 1) * (2 * (N : ℚ_[2]) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  unfold volkSum
  have hcast : ∑ r ∈ Finset.range (2 ^ k), (((r : ℕ) : ℤ_[2]) : ℚ_[2]) ^ 2 =
      ∑ r ∈ Finset.range (2 ^ k), (r : ℚ_[2]) ^ 2 :=
    Finset.sum_congr rfl fun r _ => by simp
  rw [hcast]
  have h2k : 6 * ∑ r ∈ Finset.range (2 ^ k), (r : ℚ_[2]) ^ 2 =
      (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ k - 1) * (2 * (2 : ℚ_[2]) ^ k - 1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum (2 ^ k)
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  have hne3 : (3 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (3 : ℕ) ≠ 0)
  have hne6 : (6 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (6 : ℕ) ≠ 0)
  have hne2k : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k hne2
  have hsum_eq : ∑ r ∈ Finset.range (2 ^ k), (r : ℚ_[2]) ^ 2 =
      (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ k - 1) * (2 * (2 : ℚ_[2]) ^ k - 1) / 6 := by
    rw [eq_div_iff hne6]; linear_combination h2k
  rw [hsum_eq]
  field_simp [hne2, hne3, hne6, hne2k]
  ring

/-- **Classical Bernoulli Volkenborn Evaluations** (`B_0 = 1`, `B_1 = -1/2`, `B_2 = 1/6`). -/
theorem hasVolkenbornIntegral_one : HasVolkenbornIntegral (fun _ => (1 : ℚ_[2])) 1 :=
  HasVolkenbornIntegral.const 1

theorem hasVolkenbornIntegral_id :
    HasVolkenbornIntegral (fun x : ℤ_[2] => (x : ℚ_[2])) (-(1 / 2 : ℚ_[2])) := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun x : ℤ_[2] => (x : ℚ_[2])) = fun k => ((2 : ℚ_[2]) ^ k - 1) / 2 :=
    funext volkSum_id
  rw [heq]
  have h := (tendsto_two_pow_Q2_zero.sub (tendsto_const_nhds (x := (1 : ℚ_[2])))).div_const (2 : ℚ_[2])
  simpa only [zero_sub, neg_div] using h

theorem hasVolkenbornIntegral_sq :
    HasVolkenbornIntegral (fun x : ℤ_[2] => (x : ℚ_[2]) ^ 2) (1 / 6 : ℚ_[2]) := by
  unfold HasVolkenbornIntegral
  have heq : volkSum (fun x : ℤ_[2] => (x : ℚ_[2]) ^ 2) = fun k =>
      (1 / 6 : ℚ_[2]) - (1 / 2 : ℚ_[2]) * (2 : ℚ_[2]) ^ k +
        (1 / 3 : ℚ_[2]) * ((2 : ℚ_[2]) ^ k) ^ 2 := funext volkSum_sq
  rw [heq]
  have h1 : Tendsto (fun k : ℕ => (1 / 6 : ℚ_[2]) - (1 / 2 : ℚ_[2]) * (2 : ℚ_[2]) ^ k +
      (1 / 3 : ℚ_[2]) * ((2 : ℚ_[2]) ^ k) ^ 2)
      atTop (nhds ((1 / 6 : ℚ_[2]) - (1 / 2 : ℚ_[2]) * 0 + (1 / 3 : ℚ_[2]) * (0 : ℚ_[2]) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_two_pow_Q2_zero.const_mul _)).add
      ((tendsto_two_pow_Q2_zero.pow 2).const_mul _)
  simpa only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h1

end Part1VolkenbornEngine

/-!
## Part 2: Exact Volkenborn Integrability & `v_2(V(T^m)) = -m` Valuation Rigidity of ALL `T^m`
-/

section Part2CollatzIterVolkenborn

/-- **Jacobsthal Odd-Parity Theorem** (`Odd` phrasing):
for EVERY `k ≥ 2`, the number of `r < 2^k` with `compIter k r` odd is itself odd! -/
theorem volk_card_odd_compIter_mod_two {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun r => Odd (compIter k r))).card % 2 = 1 := by
  have h := card_odd_compIter_mod_two hk
  have heq : (Finset.range (2 ^ k)).filter (fun r => Odd (compIter k r)) =
      (Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 1) := by
    ext r
    simp only [Finset.mem_filter, Nat.odd_iff]
  rw [heq]
  exact h

/-- Exact parity-flip identity across the half-period `2^m`:
`compIter m (r + 2^m) = compIter m r + 3^(compOddCount m r)`. -/
theorem compIter_add_two_pow (m r : ℕ) :
    compIter m (r + 2 ^ m) = compIter m r + 3 ^ compOddCount m r := by
  have h := compIter_add_pow_two m r 1
  simpa only [mul_one, compIter] using h

/-- Exact `compOddCount (m + 1) r` recurrence from the outer step `m`. -/
theorem compOddCount_succ_outer (m r : ℕ) :
    compOddCount (m + 1) r = compOddCount m r + (if compIter m r % 2 = 0 then 0 else 1) := by
  induction m generalizing r with
  | zero =>
    simp only [compOddCount, compIter, Function.iterate_zero, id_eq, zero_add, add_zero]
    rfl
  | succ m ih =>
    conv_lhs => rw [compOddCount]
    conv_rhs => rw [compOddCount, compIter_succ]
    rw [ih (compStep r)]
    omega

/-- **Exact `4^m` Sum Identity**:
for EVERY `m : ℕ`, `∑_{r < 2^m} 3^(compOddCount m r) = 4^m`! -/
theorem sum_three_pow_compOddCount (m : ℕ) :
    ∑ r ∈ Finset.range (2 ^ m), 3 ^ compOddCount m r = 4 ^ m := by
  induction m with
  | zero => simp [compOddCount]
  | succ m ih =>
    have hsplit : ∑ r ∈ Finset.range (2 ^ (m + 1)), 3 ^ compOddCount (m + 1) r =
        (∑ r ∈ Finset.range (2 ^ m), 3 ^ compOddCount (m + 1) r) +
        ∑ r ∈ Finset.range (2 ^ m), 3 ^ compOddCount (m + 1) (r + 2 ^ m) := by
      rw [pow_succ, mul_two, Finset.sum_range_add]
      refine congrArg _ (Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ m) r])
    rw [hsplit, ← Finset.sum_add_distrib]
    have hpair : ∀ r ∈ Finset.range (2 ^ m),
        3 ^ compOddCount (m + 1) r + 3 ^ compOddCount (m + 1) (r + 2 ^ m) =
          4 * 3 ^ compOddCount m r := by
      intro r _
      rw [compOddCount_succ_outer, compOddCount_succ_outer]
      have hodd_eq : compOddCount m (r + 2 ^ m) = compOddCount m r := by
        simpa only [mul_one] using compOddCount_add_pow_two m r 1
      rw [hodd_eq, compIter_add_two_pow]
      have h3odd : 3 ^ compOddCount m r % 2 = 1 := by
        have h : Odd (3 ^ compOddCount m r) := (by decide : Odd 3).pow
        exact Nat.odd_iff.mp h
      by_cases hev : compIter m r % 2 = 0
      · have hne : ¬ (compIter m r + 3 ^ compOddCount m r) % 2 = 0 := by omega
        simp only [hev, hne, ↓reduceIte, add_zero, pow_succ]
        ring
      · have hev' : (compIter m r + 3 ^ compOddCount m r) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte, add_zero, pow_succ]
        ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ih, pow_succ']

/-- Exact rational Volkenborn integral `V(T^m) = 𝔼_{< 2^m}[T^m] - 2^m / 2 ∈ ℤ[1/2]`. -/
def volkCollatzIterQ (m : ℕ) : ℚ :=
  (∑ r ∈ Finset.range (2 ^ m), (compIter m r : ℚ)) / (2 : ℚ) ^ m - (2 : ℚ) ^ m / 2

/-- `2`-adic Volkenborn integral `V(T^m) ∈ ℚ_[2]` of the `m`-th Collatz iterate `compStep2^[m]`. -/
noncomputable def volkCollatzIter (m : ℕ) : ℚ_[2] :=
  (volkCollatzIterQ m : ℚ_[2])

/-- Explicit small values: `V(T^0) = -1/2, V(T^1) = 0, V(T^2) = 3/4, V(T^3) = 13/8, V(T^4) = 59/16`. -/
theorem volkCollatzIterQ_small_values :
    volkCollatzIterQ 0 = -(1 / 2) ∧
    volkCollatzIterQ 1 = 0 ∧
    volkCollatzIterQ 2 = 3 / 4 ∧
    volkCollatzIterQ 3 = 13 / 8 ∧
    volkCollatzIterQ 4 = 59 / 16 := by
  refine ⟨by norm_num [volkCollatzIterQ, Finset.sum_range_succ, compIter, compStep],
    by norm_num [volkCollatzIterQ, Finset.sum_range_succ, compIter, compStep],
    by norm_num [volkCollatzIterQ, Finset.sum_range_succ, compIter, compStep],
    by norm_num [volkCollatzIterQ, Finset.sum_range_succ, compIter, compStep],
    by norm_num [volkCollatzIterQ, Finset.sum_range_succ, compIter, compStep]⟩

/-- Helper: double-sum decomposition of `∑_{n < a * b} g n` into `q < b` and `r < a`. -/
private theorem sum_range_mul_decomp {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℕ → M) :
    ∑ n ∈ Finset.range (a * b), g n =
      ∑ q ∈ Finset.range b, ∑ r ∈ Finset.range a, g (r + a * q) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [add_comm]

/-- **Exact Finite-Level Stabilization of `V_k(T^m)`**:
for EVERY `m : ℕ` and EVERY `k ≥ m`,
`volkSum (fun x => ((compStep2^[m]) x : ℚ_[2])) k = volkCollatzIter m + (2 : ℚ_[2]) ^ k / 2`! -/
theorem volkSum_compStep2_iter_eq {m k : ℕ} (hmk : m ≤ k) :
    volkSum (fun x => (((compStep2^[m]) x : ℤ_[2]) : ℚ_[2])) k =
      volkCollatzIter m + (2 : ℚ_[2]) ^ k / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  unfold volkSum volkCollatzIter volkCollatzIterQ
  have hcast_iter : ∀ n : ℕ, (((compStep2^[m]) (n : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = (compIter m n : ℚ_[2]) := by
    intro n
    rw [compStep2_iter_natCast]
    simp
  simp_rw [hcast_iter]
  rw [show (2 : ℕ) ^ (m + d) = 2 ^ m * 2 ^ d by rw [pow_add], sum_range_mul_decomp (2 ^ m) (2 ^ d)]
  have hinner : ∀ q ∈ Finset.range (2 ^ d),
      ∑ r ∈ Finset.range (2 ^ m), (compIter m (r + 2 ^ m * q) : ℚ_[2]) =
        (∑ r ∈ Finset.range (2 ^ m), (compIter m r : ℚ_[2])) +
          (q : ℚ_[2]) * (4 : ℚ_[2]) ^ m := by
    intro q _
    have hterm : ∀ r ∈ Finset.range (2 ^ m),
        (compIter m (r + 2 ^ m * q) : ℚ_[2]) =
          (compIter m r : ℚ_[2]) + (q : ℚ_[2]) * (3 : ℚ_[2]) ^ compOddCount m r := by
      intro r _
      have h := compIter_add_pow_two m r q
      change compIter m (r + 2 ^ m * q) = compIter m r + 3 ^ compOddCount m r * q at h
      rw [h]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 : ∑ r ∈ Finset.range (2 ^ m), (3 : ℚ_[2]) ^ compOddCount m r = (4 : ℚ_[2]) ^ m := by
      have hN := congrArg (Nat.cast (R := ℚ_[2])) (sum_three_pow_compOddCount m)
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hN
    rw [h4]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul]
  have hsum_q : 2 * ∑ q ∈ Finset.range (2 ^ d), (q : ℚ_[2]) =
      (2 : ℚ_[2]) ^ d * ((2 : ℚ_[2]) ^ d - 1) := by
    have hgen : ∀ N : ℕ, 2 * ∑ q ∈ Finset.range N, (q : ℚ_[2]) = (N : ℚ_[2]) * ((N : ℚ_[2]) - 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgen (2 ^ d)
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  have hne2m : (2 : ℚ_[2]) ^ m ≠ 0 := pow_ne_zero m hne2
  have hne2d : (2 : ℚ_[2]) ^ d ≠ 0 := pow_ne_zero d hne2
  have h4eq : (4 : ℚ_[2]) ^ m = (2 : ℚ_[2]) ^ m * (2 : ℚ_[2]) ^ m := by
    rw [← mul_pow]; norm_num
  push_cast
  rw [pow_add, h4eq]
  field_simp [hne2, hne2m, hne2d]
  linear_combination (2 : ℚ_[2]) ^ m * (2 : ℚ_[2]) ^ m * hsum_q

/-- Exact `2^(k - 1)` form of `volkSum_compStep2_iter_eq` for `k ≥ max m 1`. -/
theorem volkSum_compStep2_iter_eq_sub_one {m k : ℕ} (hmk : m ≤ k) (hk1 : 1 ≤ k) :
    volkSum (fun x => (((compStep2^[m]) x : ℤ_[2]) : ℚ_[2])) k =
      volkCollatzIter m + (2 : ℚ_[2]) ^ (k - 1) := by
  rw [volkSum_compStep2_iter_eq hmk]
  congr 1
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  have hsplit : (2 : ℚ_[2]) ^ k = (2 : ℚ_[2]) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  rw [hsplit, mul_div_cancel_right₀ _ hne2]

/-- **Unconditional Volkenborn Integrability of ALL Collatz Iterates `T^m`**:
for EVERY `m : ℕ`, `HasVolkenbornIntegral (fun x => ((compStep2^[m]) x : ℚ_[2])) (volkCollatzIter m)`! -/
theorem hasVolkenbornIntegral_compStep2_iter (m : ℕ) :
    HasVolkenbornIntegral (fun x => (((compStep2^[m]) x : ℤ_[2]) : ℚ_[2])) (volkCollatzIter m) := by
  unfold HasVolkenbornIntegral
  have hlim : Tendsto (fun k : ℕ => volkCollatzIter m + (2 : ℚ_[2]) ^ k / 2)
      atTop (nhds (volkCollatzIter m + 0 / 2)) :=
    tendsto_const_nhds.add (tendsto_two_pow_Q2_zero.div_const 2)
  rw [zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (volkSum_compStep2_iter_eq hk).symm

/-- **Exact Increment Formula for `V(T^m)`**:
`volkCollatzIterQ (m + 1) - volkCollatzIterQ m = 1/4 + (1 / (4 * 2^m)) * ∑_{r < 2^m} 3^(compOddCount m r) * (-1)^(compIter m r)`. -/
theorem volkCollatzIterQ_succ_sub (m : ℕ) :
    volkCollatzIterQ (m + 1) - volkCollatzIterQ m =
      (1 / 4 : ℚ) +
        (1 / (4 * (2 : ℚ) ^ m)) *
          ∑ r ∈ Finset.range (2 ^ m),
            (3 : ℚ) ^ compOddCount m r * (-1 : ℚ) ^ compIter m r := by
  unfold volkCollatzIterQ
  have hsplit : ∑ n ∈ Finset.range (2 ^ (m + 1)), (compIter (m + 1) n : ℚ) =
      ∑ r ∈ Finset.range (2 ^ m),
        ((compIter (m + 1) r : ℚ) + (compIter (m + 1) (r + 2 ^ m) : ℚ)) := by
    rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ m) r]
  have hpair : ∀ r ∈ Finset.range (2 ^ m),
      (compIter (m + 1) r : ℚ) + (compIter (m + 1) (r + 2 ^ m) : ℚ) =
        2 * (compIter m r : ℚ) + (3 : ℚ) ^ compOddCount m r + (1 / 2 : ℚ) +
          (1 / 2 : ℚ) * ((3 : ℚ) ^ compOddCount m r * (-1 : ℚ) ^ compIter m r) := by
    intro r _
    rw [compIter_succ', compIter_succ', compIter_add_two_pow]
    set x := compIter m r
    set p := 3 ^ compOddCount m r
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
    by_cases hx : x % 2 = 0
    · have hxp : (x + p) % 2 = 1 := by omega
      have h1 : compStep x = x / 2 := compStep_even hx
      have h2 : compStep (x + p) = (3 * (x + p) + 1) / 2 := compStep_odd hxp
      have hev : Even x := Nat.even_iff.mpr hx
      rw [h1, h2, Even.neg_one_pow hev, mul_one]
      have hnat : 2 * (x / 2) + 2 * ((3 * (x + p) + 1) / 2) = 4 * x + 3 * p + 1 := by omega
      have hQ : (2 : ℚ) * ((x / 2 : ℕ) : ℚ) + 2 * (((3 * (x + p) + 1) / 2 : ℕ) : ℚ) =
          4 * (x : ℚ) + 3 * (p : ℚ) + 1 := by
        exact_mod_cast hnat
      push_cast [p] at hQ ⊢
      linarith
    · have hx1 : x % 2 = 1 := by omega
      have hxp : (x + p) % 2 = 0 := by omega
      have h1 : compStep x = (3 * x + 1) / 2 := compStep_odd hx1
      have h2 : compStep (x + p) = (x + p) / 2 := compStep_even hxp
      have hodd : Odd x := Nat.odd_iff.mpr hx1
      rw [h1, h2, Odd.neg_one_pow hodd]
      have hnat : 2 * ((3 * x + 1) / 2) + 2 * ((x + p) / 2) = 4 * x + p + 1 := by omega
      have hQ : (2 : ℚ) * (((3 * x + 1) / 2 : ℕ) : ℚ) + 2 * (((x + p) / 2 : ℕ) : ℚ) =
          4 * (x : ℚ) + (p : ℚ) + 1 := by
        exact_mod_cast hnat
      push_cast [p] at hQ ⊢
      linarith
  rw [hsplit, Finset.sum_congr rfl hpair]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h4 : ∑ r ∈ Finset.range (2 ^ m), (3 : ℚ) ^ compOddCount m r = (4 : ℚ) ^ m := by
    have hN := congrArg (Nat.cast (R := ℚ)) (sum_three_pow_compOddCount m)
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hN
  rw [h4]
  have h4eq : (4 : ℚ) ^ m = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by rw [← mul_pow]; norm_num
  have h2m_ne : (2 : ℚ) ^ m ≠ 0 := by positivity
  rw [pow_succ, h4eq]
  push_cast
  field_simp [h2m_ne]
  ring

/-- Exact `2`-adic version of `volkCollatzIterQ_succ_sub`. -/
theorem volkCollatzIter_succ_sub (m : ℕ) :
    volkCollatzIter (m + 1) - volkCollatzIter m =
      (1 / 4 : ℚ_[2]) +
        (1 / (4 * (2 : ℚ_[2]) ^ m)) *
          ∑ r ∈ Finset.range (2 ^ m),
            (3 : ℚ_[2]) ^ compOddCount m r * (-1 : ℚ_[2]) ^ compIter m r := by
  unfold volkCollatzIter
  rw [← Rat.cast_sub, volkCollatzIterQ_succ_sub]
  push_cast
  rfl

/-- Exact `mod 4` congruence of the signed correlation sum for `m ≥ 2`:
`∑_{r < 2^m} 3^(compOddCount m r) * (-1)^(compIter m r) ≡ 2 (mod 4)`. -/
theorem sum_three_pow_mul_neg_one_pow_mod_four {m : ℕ} (hm : 2 ≤ m) :
    (∑ r ∈ Finset.range (2 ^ m),
      (3 : ℤ) ^ compOddCount m r * (-1 : ℤ) ^ compIter m r) % 4 = 2 := by
  have hterm : ∀ r : ℕ,
      ((3 : ℤ) ^ compOddCount m r * (-1 : ℤ) ^ compIter m r) % 4 =
        ((3 : ℤ) ^ compOddCount m r - 2 * ((compIter m r % 2 : ℕ) : ℤ)) % 4 := by
    intro r
    have h3odd : ((3 : ℤ) ^ compOddCount m r) % 2 = 1 := by
      have h : Odd (3 ^ compOddCount m r) := (by decide : Odd 3).pow
      have hN := Nat.odd_iff.mp h
      have hZ : (((3 ^ compOddCount m r : ℕ) : ℤ) % 2) = 1 := by exact_mod_cast hN
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hZ
    by_cases hx : compIter m r % 2 = 0
    · rw [Even.neg_one_pow (Nat.even_iff.mpr hx), hx]; simp
    · have hx1 : compIter m r % 2 = 1 := by omega
      rw [Odd.neg_one_pow (Nat.odd_iff.mpr hx1), hx1]
      omega
  have hdiff : (4 : ℤ) ∣
      ((∑ r ∈ Finset.range (2 ^ m), (3 : ℤ) ^ compOddCount m r * (-1 : ℤ) ^ compIter m r) -
        ((∑ r ∈ Finset.range (2 ^ m), (3 : ℤ) ^ compOddCount m r) -
          2 * ∑ r ∈ Finset.range (2 ^ m), ((compIter m r % 2 : ℕ) : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ => ?_
    have h := hterm r
    omega
  have h4m : ∑ r ∈ Finset.range (2 ^ m), (3 : ℤ) ^ compOddCount m r = (4 : ℤ) ^ m := by
    have hN := congrArg (Nat.cast (R := ℤ)) (sum_three_pow_compOddCount m)
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hN
  have hcard : ∑ r ∈ Finset.range (2 ^ m), (compIter m r % 2) =
      ((Finset.range (2 ^ m)).filter (fun r => compIter m r % 2 = 1)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
  have hcard_odd : (∑ r ∈ Finset.range (2 ^ m), ((compIter m r % 2 : ℕ) : ℤ)) % 2 = 1 := by
    have hN := card_odd_compIter_mod_two hm
    rw [← hcard] at hN
    have hcast : ∑ r ∈ Finset.range (2 ^ m), ((compIter m r % 2 : ℕ) : ℤ) =
        ((∑ r ∈ Finset.range (2 ^ m), compIter m r % 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    rw [hcast]
    omega
  have h4dvd : (4 : ℤ) ∣ (4 : ℤ) ^ m := dvd_pow_self (4 : ℤ) (by omega)
  rw [h4m] at hdiff
  rcases hdiff with ⟨q, hq⟩
  rcases h4dvd with ⟨t, ht⟩
  omega

/-- Helper: every odd integer `z : ℤ` has unit `2`-adic norm `‖(z : ℚ_[2])‖ = 1`. -/
theorem norm_odd_int_Q2 {z : ℤ} (hz : z % 2 = 1) : ‖(z : ℚ_[2])‖ = 1 := by
  have hodd : Odd z := ⟨(z - 1) / 2, by omega⟩
  have hu : IsUnit (z : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hodd)
  rcases hu with ⟨u, hu_eq⟩
  have hmul : (z : ℤ_[2]) * (u⁻¹ : (ℤ_[2])ˣ) = 1 := by rw [← hu_eq]; exact u.mul_inv
  have hnorm_mul : ‖(z : ℤ_[2])‖ * ‖((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have h1 : ‖(z : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ‖((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
  have hnn1 : 0 ≤ ‖(z : ℤ_[2])‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])‖ := norm_nonneg _
  have hnorm_eq : ‖(z : ℤ_[2])‖ = 1 := by nlinarith
  simpa only [PadicInt.norm_def, PadicInt.coe_intCast] using hnorm_eq

/-- **Exact Valuation Rigidity of `V(T^m)` (`norm_volkCollatzIter_eq`)**:
for EVERY `m ≥ 2`, `‖volkCollatzIter m‖ = (2 : ℝ) ^ m` (`v_2(V(T^m)) = -m` identically)!
Hence `‖V(T^m)‖_2 = 2^m → +∞` despite every `T^m` taking values inside the compact unit ball `ℤ_[2]`! -/
theorem norm_volkCollatzIter_eq {m : ℕ} (hm : 2 ≤ m) :
    ‖volkCollatzIter m‖ = (2 : ℝ) ^ m := by
  -- 2^m * volkCollatzIter m is an ODD integer N_m = (∑_{r < 2^m} compIter m r) - 2^(2*m - 1)!
  set N : ℤ := (∑ r ∈ Finset.range (2 ^ m), (compIter m r : ℤ)) - (2 : ℤ) ^ (2 * m - 1)
  have hmul : (2 : ℚ_[2]) ^ m * volkCollatzIter m = (N : ℚ_[2]) := by
    unfold volkCollatzIter volkCollatzIterQ
    have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
    have hne2m : (2 : ℚ_[2]) ^ m ≠ 0 := pow_ne_zero m hne2
    push_cast
    have hpow : (2 : ℚ_[2]) ^ m * (2 : ℚ_[2]) ^ m / 2 = (2 : ℚ_[2]) ^ (2 * m - 1) := by
      have h1 : (2 : ℚ_[2]) ^ m * (2 : ℚ_[2]) ^ m = (2 : ℚ_[2]) ^ (2 * m - 1) * 2 := by
        rw [← pow_add, ← pow_succ, show 2 * m - 1 + 1 = m + m by omega]
      rw [h1, mul_div_cancel_right₀ _ hne2]
    dsimp only [N]
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hne2m, ← mul_div_assoc, hpow]
  have hN_odd : N % 2 = 1 := by
    have hcard : ∑ r ∈ Finset.range (2 ^ m), (compIter m r % 2) =
        ((Finset.range (2 ^ m)).filter (fun r => compIter m r % 2 = 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
    have hsum_mod : (∑ r ∈ Finset.range (2 ^ m), compIter m r) % 2 =
        (∑ r ∈ Finset.range (2 ^ m), compIter m r % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    have hodd_sum : (∑ r ∈ Finset.range (2 ^ m), compIter m r) % 2 = 1 := by
      rw [hsum_mod, hcard]
      exact card_odd_compIter_mod_two hm
    have hpow_even : (2 : ℤ) ^ (2 * m - 1) % 2 = 0 := by
      have : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * m - 1) := dvd_pow_self (2 : ℤ) (by omega)
      omega
    have hcast : ∑ r ∈ Finset.range (2 ^ m), (compIter m r : ℤ) =
        ((∑ r ∈ Finset.range (2 ^ m), compIter m r : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
    dsimp only [N]
    rw [hcast]
    omega
  have hnorm1 : ‖(2 : ℚ_[2]) ^ m * volkCollatzIter m‖ = 1 := by
    rw [hmul]
    exact norm_odd_int_Q2 hN_odd
  rw [norm_mul, norm_two_pow_Q2] at hnorm1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [one_div_pow] at hnorm1
  have : ‖volkCollatzIter m‖ = (2 : ℝ) ^ m := by
    field_simp [h2m_pos.ne'] at hnorm1
    linarith
  exact this

end Part2CollatzIterVolkenborn

/-!
## Part 3: THE MASTER UNIFICATION — `∫_{ℤ_2} P(Φ_{a, b}^{-1}(w)) dμ_{Volk}(w) == Λ_{a, b}(P)`
-/

section Part3MasterUnificationAffPsi

/-- Helper: `2` does not divide `1` in `ℤ_[2]`. -/
private theorem not_two_dvd_one_padic : ¬ ((2 : ℤ_[2]) ∣ (1 : ℤ_[2])) := by
  rintro ⟨u, hu⟩
  have hnorm : ‖(1 : ℤ_[2])‖ = ‖(2 : ℤ_[2])‖ * ‖u‖ := by rw [hu, norm_mul]
  have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    rw [PadicInt.norm_def]
    exact norm_two_Q2
  have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u
  rw [norm_one, h2] at hnorm
  linarith

/-- `affPhi a b 0 = 0` for every odd `a, b : ℤ`. -/
theorem affPhi_zero {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    affPhi a b ha hb 0 = 0 := by
  have h2 : (2 : ℤ_[2]) ∣ (0 : ℤ_[2]) := dvd_zero _
  have hstep : affStep2 a b ha hb 0 = 0 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [affStep2_even ha hb h2, mul_zero]
  have hphi := affPhi_step_even ha hb h2
  rw [hstep] at hphi
  linear_combination -hphi

/-- `affPsi a b 0 = 0` for every odd `a, b : ℤ`. -/
theorem affPsi_zero {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    affPsi a b ha hb 0 = 0 := by
  conv_lhs => rw [← affPhi_zero ha hb]
  exact mwPadicConjInv_comp (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) 0

/-- Exact parity preservation: `(2 : ℤ_[2]) ∣ affPhi a b x ↔ (2 : ℤ_[2]) ∣ x`. -/
theorem affPhi_two_dvd_iff {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ affPhi a b ha hb x ↔ (2 : ℤ_[2]) ∣ x := by
  constructor
  · intro hphi
    by_contra hx
    have hodd := affPhi_step_odd ha hb hx
    rcases hphi with ⟨u, hu⟩
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) :=
      ⟨u - affPhi a b ha hb (affStep2 a b ha hb x), by linear_combination hu - hodd⟩
    exact not_two_dvd_one_padic h1
  · intro hx
    exact ⟨affPhi a b ha hb (affStep2 a b ha hb x), affPhi_step_even ha hb hx⟩

/-- Exact even-branch functional equation for `affPsi`: `Φ_{a,b}⁻¹(2 w) = 2 * Φ_{a,b}⁻¹(w)`. -/
theorem affPsi_two_mul {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    affPsi a b ha hb (2 * w) = 2 * affPsi a b ha hb w := by
  set x := affPsi a b ha hb (2 * w)
  have hpx : affPhi a b ha hb x = 2 * w :=
    mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) (2 * w)
  have hx2 : (2 : ℤ_[2]) ∣ x := (affPhi_two_dvd_iff ha hb x).mp ⟨w, hpx⟩
  have hev := affPhi_step_even ha hb hx2
  rw [hpx] at hev
  have hstep_phi : affPhi a b ha hb (affStep2 a b ha hb x) = w :=
    mul_left_cancel₀ two_ne_zero_padic hev.symm
  have hstep_eq : affStep2 a b ha hb x = affPsi a b ha hb w := by
    have := congrArg (affPsi a b ha hb) hstep_phi
    rw [show affPsi a b ha hb (affPhi a b ha hb (affStep2 a b ha hb x)) = affStep2 a b ha hb x from
      mwPadicConjInv_comp (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) _] at this
    exact this
  rw [← hstep_eq, affStep2_even ha hb hx2]

/-- Exact odd-branch functional equation for `affPsi` in `ℤ_[2]`:
`a * Φ_{a,b}⁻¹(2 w + 1) + b = 2 * Φ_{a,b}⁻¹(w)`. -/
theorem affPsi_two_mul_add_one {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    (a : ℤ_[2]) * affPsi a b ha hb (2 * w + 1) + (b : ℤ_[2]) = 2 * affPsi a b ha hb w := by
  set x := affPsi a b ha hb (2 * w + 1)
  have hpx : affPhi a b ha hb x = 2 * w + 1 :=
    mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) (2 * w + 1)
  have hx2 : ¬ (2 : ℤ_[2]) ∣ x := by
    intro hdvd
    rcases (affPhi_two_dvd_iff ha hb x).mpr hdvd with ⟨u, hu⟩
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := ⟨u - w, by linear_combination hu - hpx⟩
    exact not_two_dvd_one_padic h1
  have hodd := affPhi_step_odd ha hb hx2
  rw [hpx] at hodd
  have h2eq : 2 * w = 2 * affPhi a b ha hb (affStep2 a b ha hb x) := by linear_combination hodd
  have hstep_phi : affPhi a b ha hb (affStep2 a b ha hb x) = w :=
    mul_left_cancel₀ two_ne_zero_padic h2eq.symm
  have hstep_eq : affStep2 a b ha hb x = affPsi a b ha hb w := by
    have := congrArg (affPsi a b ha hb) hstep_phi
    rw [show affPsi a b ha hb (affPhi a b ha hb (affStep2 a b ha hb x)) = affStep2 a b ha hb x from
      mwPadicConjInv_comp (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) _] at this
    exact this
  rw [← hstep_eq, affStep2_odd ha hb hx2]

/-- Exact odd-branch functional equation for `affPsi` in `ℚ_[2]`:
`Φ_{a,b}⁻¹(2 w + 1) = (2 * Φ_{a,b}⁻¹(w) - b) / a`. -/
theorem affPsi_two_mul_add_one_Q2 {a b : ℤ} (ha : Odd a) (hb : Odd b) (w : ℤ_[2]) :
    (affPsi a b ha hb (2 * w + 1) : ℚ_[2]) =
      (2 * (affPsi a b ha hb w : ℚ_[2]) - (b : ℚ_[2])) / (a : ℚ_[2]) := by
  have ha_ne : (a : ℚ_[2]) ≠ 0 := by
    have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
    exact_mod_cast ha0
  have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (affPsi_two_mul_add_one ha hb w)
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast, h2c] at hZ
  rw [eq_div_iff ha_ne]
  linear_combination hZ

/-- Bridge: `Polynomial.aeval (x : ℚ_[2]) P = evalTwoAdic P x`. -/
theorem aeval_eq_evalTwoAdic (P : Polynomial ℚ) (x : ℤ_[2]) :
    Polynomial.aeval (x : ℚ_[2]) P = evalTwoAdic P x := rfl

/-- Helper: `Odd (a : ℕ) → Odd (a : ℤ)`. -/
theorem volk_odd_int_of_nat {a : ℕ} (ha : Odd a) : Odd (a : ℤ) := by
  rcases ha with ⟨k, rfl⟩
  exact ⟨k, by push_cast; ring⟩

/-- Bridge: `evalTwoAdic Q 0 = ((Q.eval 0 : ℚ) : ℚ_[2])`. -/
theorem evalTwoAdic_zero (Q : Polynomial ℚ) :
    evalTwoAdic Q 0 = ((Q.eval 0 : ℚ) : ℚ_[2]) := by
  unfold evalTwoAdic
  rw [PadicInt.coe_zero, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rfl

/-- Exact 1-step transfer-operator evaluation identity on `affPsi`:
`(L_{a,b} P)(Φ_{a,b}⁻¹(w)) = 2⁻¹ * (P(Φ_{a,b}⁻¹(2w)) + P(Φ_{a,b}⁻¹(2w + 1)))`. -/
theorem evalTwoAdic_polyTransfer_affPsi {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (P : Polynomial ℚ) (w : ℤ_[2]) :
    evalTwoAdic (polyTransfer (a : ℚ) (b : ℚ) P) (affPsi a b ha hb w) =
      (2 : ℚ_[2])⁻¹ *
        (evalTwoAdic P (affPsi a b ha hb (2 * w)) +
          evalTwoAdic P (affPsi a b ha hb (2 * w + 1))) := by
  have ha_ne : (a : ℚ_[2]) ≠ 0 := by
    have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
    exact_mod_cast ha0
  unfold polyTransfer evalTwoAdic
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_comp, Polynomial.eval₂_sub,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  have h12 : (algebraMap ℚ ℚ_[2]) (1 / 2 : ℚ) = (2 : ℚ_[2])⁻¹ := by simp
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
  have harg1 : (algebraMap ℚ ℚ_[2]) 2 * (affPsi a b ha hb w : ℚ_[2]) =
      (affPsi a b ha hb (2 * w) : ℚ_[2]) := by
    rw [affPsi_two_mul ha hb w, PadicInt.coe_mul, h2c]
    simp
  have harg2 : (algebraMap ℚ ℚ_[2]) (2 / (a : ℚ)) * (affPsi a b ha hb w : ℚ_[2]) -
      (algebraMap ℚ ℚ_[2]) ((b : ℚ) / (a : ℚ)) = (affPsi a b ha hb (2 * w + 1) : ℚ_[2]) := by
    rw [affPsi_two_mul_add_one_Q2 ha hb w]
    simp only [map_div₀, map_ofNat, map_intCast]
    field_simp [ha_ne]
  rw [h12, harg1, harg2]

/-- **THE 10-LINE MASTER RIEMANN-SUM ↔ TRANSFER-OPERATOR IDENTITY (`volkSum_poly_affPsi_eq`)**:
for EVERY odd `a, b : ℤ`, EVERY polynomial `P ∈ ℚ[X]`, and EVERY level `k : ℕ`,
`volkSum (fun w => Polynomial.aeval (affPsi a b w : ℚ_[2]) P) k = ((((polyTransfer a b)^[k] P).eval 0 : ℚ) : ℚ_[2])`! -/
theorem volkSum_poly_affPsi_eq {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (P : Polynomial ℚ) (k : ℕ) :
    volkSum (fun w => Polynomial.aeval (affPsi a b ha hb w : ℚ_[2]) P) k =
      ((((polyTransfer (a : ℚ) (b : ℚ))^[k] P).eval 0 : ℚ) : ℚ_[2]) := by
  induction k generalizing P with
  | zero =>
    rw [volkSum_zero, affPsi_zero ha hb, Function.iterate_zero, id_eq,
      aeval_eq_evalTwoAdic, evalTwoAdic_zero]
  | succ k ih =>
    rw [volkSum_even_odd_split, ← volkSum_add, ← volkSum_const_mul]
    have hstep : (fun x : ℤ_[2] =>
        (2 : ℚ_[2])⁻¹ *
          (Polynomial.aeval (affPsi a b ha hb (2 * x) : ℚ_[2]) P +
            Polynomial.aeval (affPsi a b ha hb (2 * x + 1) : ℚ_[2]) P)) =
        fun x : ℤ_[2] => Polynomial.aeval (affPsi a b ha hb x : ℚ_[2]) (polyTransfer (a : ℚ) (b : ℚ) P) := by
      funext x
      rw [aeval_eq_evalTwoAdic, aeval_eq_evalTwoAdic, aeval_eq_evalTwoAdic]
      exact (evalTwoAdic_polyTransfer_affPsi ha hb P x).symm
    rw [hstep, ih (polyTransfer (a : ℚ) (b : ℚ) P), Function.iterate_succ_apply]

/-- **THE MASTER UNIFICATION THEOREM (`hasVolkenbornIntegral_poly_affPsi`)**:
for EVERY odd `a : ℕ` with `3 ≤ a`, EVERY odd `b : ℤ`, and EVERY polynomial `P ∈ ℚ[X]`:
`∫_{ℤ_2} P(Φ_{a,b}^{-1}(w)) dμ_{Volk}(w) == Λ_{a,b}(P)` in `ℚ_[2]`,
**DESPITE `Φ_{a,b}^{-1}` being NOWHERE DIFFERENTIABLE on `ℤ_[2]`**! -/
theorem hasVolkenbornIntegral_poly_affPsi {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) (P : Polynomial ℚ) :
    HasVolkenbornIntegral
      (fun w => Polynomial.aeval (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) P)
      (invFunctional (by exact_mod_cast (by omega : 2 ≤ a) : (2 : ℚ) ≤ (a : ℚ)) (b : ℚ) P : ℚ_[2]) := by
  have ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  unfold HasVolkenbornIntegral
  have heq : volkSum
      (fun w => Polynomial.aeval (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) P) =
      fun k => evalTwoAdic ((polyTransfer (a : ℚ) (b : ℚ))^[k] P) 0 := by
    funext k
    rw [evalTwoAdic_zero]
    simpa only [Int.cast_natCast] using
      volkSum_poly_affPsi_eq (a := (a : ℤ)) (b := b) (volk_odd_int_of_nat ha) hb P k
  rw [heq]
  by_cases hdeg : 1 ≤ P.natDegree
  · rcases (real_vs_twoAdic_spectral_duality ha ha3 (b : ℚ) hdeg).2 with ⟨C, hC, hbound⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgap_pos : 0 < twoAdicSpectralGap a := twoAdicSpectralGap_pos a
    have hgap_lt1 : twoAdicSpectralGap a < 1 := twoAdicSpectralGap_lt_one a
    have hlim : Tendsto (fun k : ℕ => C * (twoAdicSpectralGap a) ^ k) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hgap_pos.le hgap_lt1).const_mul C
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hbound k 0) hlim
  · -- Constant polynomial P = c • 1
    have hdeg0 : P.natDegree = 0 := by omega
    set c : ℚ := P.coeff 0
    have hP : P = c • (1 : Polynomial ℚ) := by
      have hC : P = C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hC, Polynomial.smul_eq_C_mul, mul_one]
    have hiter : ∀ k : ℕ, (polyTransfer (a : ℚ) (b : ℚ))^[k] P = P := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hP, map_smul, polyTransfer_one]
    have hval : invFunctional ha2 (b : ℚ) P = c := by
      rw [hP, map_smul, invFunctional_one, smul_eq_mul, mul_one]
    have hconst : (fun k => evalTwoAdic ((polyTransfer (a : ℚ) (b : ℚ))^[k] P) 0) =
        fun _ => (invFunctional ha2 (b : ℚ) P : ℚ_[2]) := by
      funext k
      rw [hiter k, hval, hP, evalTwoAdic_smul, evalTwoAdic_one, mul_one]
    rw [hconst]
    exact tendsto_const_nhds

/-- Exact closed form for `((polyTransfer a b)^[k] X).eval 0`:
`((polyTransfer a b)^[k] X).eval 0 = (b / 2) * (1 - ((a + 1) / a)^k)`. -/
theorem polyTransfer_iter_X_eval_zero {a : ℚ} (ha : a ≠ 0) (b : ℚ) (k : ℕ) :
    ((polyTransfer a b)^[k] X).eval 0 = (b / 2) * (1 - ((a + 1) / a) ^ k) := by
  have heig : polyTransfer a b (X - C (b / 2)) = ((a + 1) / a) • (X - C (b / 2)) := by
    apply Polynomial.funext; intro x
    rw [polyTransfer_eval]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_smul, smul_eq_mul]
    field_simp [ha]
    ring
  have hiter_sub : ∀ n : ℕ,
      (polyTransfer a b)^[n] (X - C (b / 2)) = (((a + 1) / a) ^ n) • (X - C (b / 2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul, pow_succ]
  have hiter_C : ∀ n : ℕ, (polyTransfer a b)^[n] (C (b / 2)) = C (b / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih,
        show C (b / 2) = (b / 2) • (1 : Polynomial ℚ) by simp [Polynomial.smul_eq_C_mul],
        map_smul, polyTransfer_one]
  have hX : (polyTransfer a b)^[k] X =
      (polyTransfer a b)^[k] (X - C (b / 2)) + (polyTransfer a b)^[k] (C (b / 2)) := by
    have hlin : ∀ n : ℕ, ∀ P Q : Polynomial ℚ,
        (polyTransfer a b)^[n] (P + Q) = (polyTransfer a b)^[n] P + (polyTransfer a b)^[n] Q := by
      intro n P Q
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, map_add]
    rw [← hlin k, sub_add_cancel]
  rw [hX, hiter_sub, hiter_C]
  simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- **Exact Closed-Form Linear Riemann Sum of `Φ_{a,b}⁻¹`**:
`volkSum (affPsi a b) k = (b / 2) * (1 - ((a + 1) / a)^k)` identically for all `k : ℕ`! -/
theorem volkSum_affPsi_eq {a b : ℤ} (ha : Odd a) (hb : Odd b) (k : ℕ) :
    volkSum (fun w => (affPsi a b ha hb w : ℚ_[2])) k =
      ((b : ℚ_[2]) / 2) * (1 - (((a : ℚ_[2]) + 1) / (a : ℚ_[2])) ^ k) := by
  have ha_ne : (a : ℚ) ≠ 0 := by
    have ha0 : a ≠ 0 := by rcases ha with ⟨m, rfl⟩; omega
    exact_mod_cast ha0
  have h := volkSum_poly_affPsi_eq ha hb X k
  simp only [Polynomial.aeval_X] at h
  rw [h, polyTransfer_iter_X_eval_zero ha_ne (b : ℚ) k]
  push_cast
  rfl

/-- **Exact Closed-Form Collatz Linear Riemann Sum of `Φ⁻¹ = Psi`**:
`volkSum Psi k = (1 - (4 / 3)^k) / 2` identically for ALL `k : ℕ`! -/
theorem volkSum_Psi_eq (k : ℕ) :
    volkSum (fun w => (Psi w : ℚ_[2])) k = (1 - ((4 : ℚ_[2]) / 3) ^ k) / 2 := by
  have h := volkSum_affPsi_eq (a := 3) (b := 1) (by decide) (by decide) k
  rw [affPsi_three_one_eq_Psi] at h
  rw [h]
  norm_num
  ring

/-- **Exact Quadratic `2`-Adic Convergence Rate of `V_k(Φ⁻¹)`**:
for EVERY `k ≥ 1`,
`‖volkSum Psi (k + 1) - volkSum Psi k‖ = (1 / 2 : ℝ) ^ (2 * k - 1)` (`v_2 = 2k - 1 → +∞`)! -/
theorem norm_volkSum_Psi_succ_sub {k : ℕ} (hk : 1 ≤ k) :
    ‖volkSum (fun w => (Psi w : ℚ_[2])) (k + 1) - volkSum (fun w => (Psi w : ℚ_[2])) k‖ =
      (1 / 2 : ℝ) ^ (2 * k - 1) := by
  rw [volkSum_Psi_eq (k + 1), volkSum_Psi_eq k]
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  have hne3 : (3 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (3 : ℕ) ≠ 0)
  have hdiff : (1 - ((4 : ℚ_[2]) / 3) ^ (k + 1)) / 2 - (1 - ((4 : ℚ_[2]) / 3) ^ k) / 2 =
      -(((2 : ℚ_[2]) ^ (2 * k - 1)) / ((3 : ℚ_[2]) ^ (k + 1))) := by
    have h4pow : (4 : ℚ_[2]) ^ k = (2 : ℚ_[2]) ^ (2 * k - 1) * 2 := by
      rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_succ,
        show 2 * k - 1 + 1 = 2 * k by omega]
    rw [pow_succ, div_pow, h4pow]
    have h3pow : (3 : ℚ_[2]) ^ (k + 1) = (3 : ℚ_[2]) ^ k * 3 := pow_succ (3 : ℚ_[2]) k
    rw [h3pow]
    field_simp [hne2, hne3, pow_ne_zero k hne3]
    ring
  rw [hdiff, norm_neg, norm_div, norm_two_pow_Q2]
  have h3odd : ((3 : ℤ) ^ (k + 1)) % 2 = 1 := by
    have h : Odd ((3 : ℕ) ^ (k + 1)) := (by decide : Odd 3).pow
    have hN := Nat.odd_iff.mp h
    have hZ : (((3 ^ (k + 1) : ℕ) : ℤ) % 2) = 1 := by exact_mod_cast hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hZ
  have hnorm3 : ‖(3 : ℚ_[2]) ^ (k + 1)‖ = 1 := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using norm_odd_int_Q2 h3odd
  rw [hnorm3, div_one]

/-- **Exact Linear Volkenborn Integral of `Φ_{a,b}⁻¹`**:
`∫_{ℤ_2} Φ_{a,b}⁻¹(w) dμ_{Volk}(w) = +b / 2` (independent of odd `a ≥ 3`)! -/
theorem hasVolkenbornIntegral_affPsi {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) :
    HasVolkenbornIntegral
      (fun w => (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]))
      ((b : ℚ_[2]) / 2) := by
  have h := hasVolkenbornIntegral_poly_affPsi ha ha3 hb X
  rw [invFunctional_X] at h
  simpa only [Polynomial.aeval_X, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using h

/-- **Exact Collatz Sign-Flip Law**: `∫_{ℤ_2} Φ⁻¹(w) dμ_{Volk}(w) = +1 / 2` in `ℚ_[2]`
(exact sign flip of the classical Bernoulli integral `∫_{ℤ_2} x dμ_{Volk}(x) = -1 / 2`),
even though `Φ⁻¹ = Psi` is NOWHERE DIFFERENTIABLE on `ℤ_[2]`! -/
theorem hasVolkenbornIntegral_Psi :
    HasVolkenbornIntegral (fun w => (Psi w : ℚ_[2])) (1 / 2 : ℚ_[2]) ∧
      (∀ y : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (y : ℚ_[2])) := by
  refine ⟨?_, ?_⟩
  · have h := hasVolkenbornIntegral_affPsi (a := 3) (by decide) (by decide) (b := 1) (by decide)
    have hpsi : affPsi ((3 : ℕ) : ℤ) 1 (volk_odd_int_of_nat (by decide)) (by decide) = Psi :=
      affPsi_three_one_eq_Psi
    rw [hpsi] at h
    simpa only [Int.cast_one] using h
  · intro y
    rw [← affPsi_three_one_eq_Psi]
    exact affPsi_nowhere_differentiable (by decide) (by decide) (by decide) y

/-- **Exact Quadratic Volkenborn Moment of `Φ_{a,b}⁻¹`**:
`∫_{ℤ_2} (Φ_{a,b}⁻¹(w))^2 dμ_{Volk}(w) = b^2 / (2 * (a^2 + 2))` (`1 / 22` for Collatz `3x + 1`)! -/
theorem hasVolkenbornIntegral_affPsi_sq {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) :
    HasVolkenbornIntegral
      (fun w => (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ^ 2)
      ((b : ℚ_[2]) ^ 2 / (2 * ((a : ℚ_[2]) ^ 2 + 2))) := by
  have h := hasVolkenbornIntegral_poly_affPsi ha ha3 hb (X ^ 2)
  rw [invFunctional_X_sq] at h
  simpa only [map_pow, Polynomial.aeval_X, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem hasVolkenbornIntegral_Psi_sq :
    HasVolkenbornIntegral (fun w => (Psi w : ℚ_[2]) ^ 2) (1 / 22 : ℚ_[2]) := by
  have h := hasVolkenbornIntegral_affPsi_sq (a := 3) (by decide) (by decide) (b := 1) (by decide)
  have hpsi : affPsi ((3 : ℕ) : ℤ) 1 (volk_odd_int_of_nat (by decide)) (by decide) = Psi :=
    affPsi_three_one_eq_Psi
  rw [hpsi] at h
  have hval : ((1 : ℚ_[2]) ^ 2 / (2 * ((3 : ℚ_[2]) ^ 2 + 2))) = (1 / 22 : ℚ_[2]) := by norm_num
  simpa only [Int.cast_one, Nat.cast_ofNat, hval] using h

/-- **Exact Negative `2`-Adic Volkenborn Variance of `Φ_{a,b}⁻¹`**:
`∫_{ℤ_2} (Φ_{a,b}⁻¹(w) - b / 2)^2 dμ_{Volk}(w) = -(a * b)^2 / (4 * (a^2 + 2))`
(`-9 / 44 < 0` for Collatz `3x + 1`)! -/
theorem hasVolkenbornIntegral_affPsi_variance {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    {b : ℤ} (hb : Odd b) :
    HasVolkenbornIntegral
      (fun w => ((affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) - (b : ℚ_[2]) / 2) ^ 2)
      (-((a : ℚ_[2]) * (b : ℚ_[2])) ^ 2 / (4 * ((a : ℚ_[2]) ^ 2 + 2))) := by
  have h := hasVolkenbornIntegral_poly_affPsi ha ha3 hb ((X - C ((b : ℚ) / 2)) ^ 2)
  rw [invFunctional_variance_eq] at h
  have hf : (fun w => Polynomial.aeval
      (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) ((X - C ((b : ℚ) / 2)) ^ 2)) =
      fun w => ((affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) - (b : ℚ_[2]) / 2) ^ 2 := by
    funext w
    simp [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hf] at h
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat] using h

theorem hasVolkenbornIntegral_Psi_variance :
    HasVolkenbornIntegral (fun w => ((Psi w : ℚ_[2]) - 1 / 2) ^ 2) (-(9 / 44 : ℚ_[2])) := by
  have h := hasVolkenbornIntegral_affPsi_variance (a := 3) (by decide) (by decide) (b := 1) (by decide)
  have hpsi : affPsi ((3 : ℕ) : ℤ) 1 (volk_odd_int_of_nat (by decide)) (by decide) = Psi :=
    affPsi_three_one_eq_Psi
  rw [hpsi] at h
  have hval : (-((3 : ℚ_[2]) * (1 : ℚ_[2])) ^ 2 / (4 * ((3 : ℚ_[2]) ^ 2 + 2))) = -(9 / 44 : ℚ_[2]) := by
    norm_num
  simpa only [Int.cast_one, Nat.cast_ofNat, hval] using h

end Part3MasterUnificationAffPsi

/-!
## Part 4: Stark `Φ` vs `Φ⁻¹` Volkenborn Asymmetry & `1/2 + 2 ℤ_2` Confinement of `V_k(Φ)`
-/

section Part4PhiAsymmetryAndConfinement

/-- Exact `ℤ_[2]` difference sum `D_k = ∑_{r < 2^k} (Φ(T^k(r + 2^k)) - Φ(T^k(r)))`. -/
noncomputable def volkPhiDiffSum (k : ℕ) : ℤ_[2] :=
  ∑ r ∈ Finset.range (2 ^ k),
    (Phi (compIter k (r + 2 ^ k) : ℤ_[2]) - Phi (compIter k r : ℤ_[2]))

/-- Exact count `#{r < 2^(k + 1) : compIter k r % 4 = 1}` governing `D_k (mod 8)`. -/
def compIterMod4Count (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ (k + 1))).filter (fun r => compIter k r % 4 = 1)).card

/-- Fast binary divide-and-conquer parity tree (depth `d ≤ 12`) computing
`#{r < 2^d : compIter k (lo + r) % 4 = 1} % 2 == 1` with zero recursion-depth issues. -/
def compIterMod4OddTree (k : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (compIter k lo % 4 = 1)
  | d + 1, lo => xor (compIterMod4OddTree k d lo) (compIterMod4OddTree k d (lo + 2 ^ d))

private theorem compIterMod4OddTree_eq (k d lo : ℕ) :
    compIterMod4OddTree k d lo =
      decide (((Finset.range (2 ^ d)).filter (fun r => compIter k (lo + r) % 4 = 1)).card % 2 = 1) := by
  induction d generalizing lo with
  | zero =>
    simp only [compIterMod4OddTree, pow_zero, Finset.range_one, Finset.filter_singleton, add_zero]
    by_cases h : compIter k lo % 4 = 1 <;> simp [h]
  | succ d ih =>
    simp only [compIterMod4OddTree]
    rw [ih lo, ih (lo + 2 ^ d)]
    have hsplit : ((Finset.range (2 ^ (d + 1))).filter (fun r => compIter k (lo + r) % 4 = 1)).card =
        ((Finset.range (2 ^ d)).filter (fun r => compIter k (lo + r) % 4 = 1)).card +
        ((Finset.range (2 ^ d)).filter (fun r => compIter k (lo + 2 ^ d + r) % 4 = 1)).card := by
      simp only [Finset.card_filter, show (2 : ℕ) ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ, mul_two],
        Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [add_assoc]
    rw [hsplit]
    set a := ((Finset.range (2 ^ d)).filter (fun r => compIter k (lo + r) % 4 = 1)).card
    set b := ((Finset.range (2 ^ d)).filter (fun r => compIter k (lo + 2 ^ d + r) % 4 = 1)).card
    by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
    · have hab : (a + b) % 2 ≠ 1 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 1 := by omega
      simp [ha, hb, hab]

theorem compIterMod4Count_odd_iff_tree (k : ℕ) :
    compIterMod4Count k % 2 = 1 ↔ compIterMod4OddTree k (k + 1) 0 = true := by
  unfold compIterMod4Count
  have h := compIterMod4OddTree_eq k (k + 1) 0
  simp only [zero_add] at h
  rw [h, decide_eq_true_eq]

/-- **Exact Level-`k` Difference Formula for `V_{k+1}(Φ) - V_k(Φ)`**:
`volkSum Phi (k + 1) - volkSum Phi k = 2⁻¹ * (volkPhiDiffSum k : ℚ_[2])`. -/
theorem volkSum_Phi_succ_sub (k : ℕ) :
    volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k =
      (2 : ℚ_[2])⁻¹ * (volkPhiDiffSum k : ℚ_[2]) := by
  unfold volkSum volkPhiDiffSum
  rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ, mul_two], Finset.sum_range_add]
  have hrew : ((2 : ℚ_[2]) ^ (k + 1))⁻¹ *
        ((∑ r ∈ Finset.range (2 ^ k), (Phi (r : ℤ_[2]) : ℚ_[2])) +
          ∑ r ∈ Finset.range (2 ^ k), (Phi (((2 ^ k + r : ℕ) : ℤ_[2])) : ℚ_[2])) -
      ((2 : ℚ_[2]) ^ k)⁻¹ * ∑ r ∈ Finset.range (2 ^ k), (Phi (r : ℤ_[2]) : ℚ_[2]) =
      ((2 : ℚ_[2]) ^ (k + 1))⁻¹ *
        ∑ r ∈ Finset.range (2 ^ k),
          ((Phi (((r + 2 ^ k : ℕ) : ℤ_[2])) : ℚ_[2]) - (Phi (r : ℤ_[2]) : ℚ_[2])) := by
    have hcomm : ∑ r ∈ Finset.range (2 ^ k), (Phi (((2 ^ k + r : ℕ) : ℤ_[2])) : ℚ_[2]) =
        ∑ r ∈ Finset.range (2 ^ k), (Phi (((r + 2 ^ k : ℕ) : ℤ_[2])) : ℚ_[2]) :=
      Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ k) r]
    rw [hcomm, Finset.sum_sub_distrib, pow_succ', mul_inv]
    have h2ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
    have h2kne : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k h2ne
    field_simp [h2ne, h2kne]
    ring
  rw [hrew]
  -- Apply Phi_add_two_pow_mul + compStep2_iter_add_two_pow to pull out 2^k from each summand!
  have hterm : ∀ r ∈ Finset.range (2 ^ k),
      (Phi (((r + 2 ^ k : ℕ) : ℤ_[2])) : ℚ_[2]) - (Phi (r : ℤ_[2]) : ℚ_[2]) =
        (2 : ℚ_[2]) ^ k *
          ((Phi (compIter k (r + 2 ^ k) : ℤ_[2]) : ℚ_[2]) - (Phi (compIter k r : ℤ_[2]) : ℚ_[2])) := by
    intro r _
    have h1 := Phi_add_two_pow_mul k (r : ℤ_[2]) 1
    rw [mul_one, mul_one] at h1
    have h2 : (compStep2^[k]) ((r : ℤ_[2]) + (2 : ℤ_[2]) ^ k) =
        (compStep2^[k]) (r : ℤ_[2]) + (3 : ℤ_[2]) ^ oddCount2 (Phi (r : ℤ_[2])) k := by
      simpa only [mul_one] using compStep2_iter_add_two_pow k (r : ℤ_[2]) 1
    rw [← h2] at h1
    have hcast_r : ((r + 2 ^ k : ℕ) : ℤ_[2]) = (r : ℤ_[2]) + (2 : ℤ_[2]) ^ k := by push_cast; rfl
    rw [← hcast_r, compStep2_iter_natCast, compStep2_iter_natCast] at h1
    have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h1
    have h2k_c : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ k := by
      rw [PadicInt.coe_pow]; rfl
    simpa only [PadicInt.coe_sub, PadicInt.coe_mul, h2k_c] using hQ
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, pow_succ', mul_inv, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero k two_ne_zero_Q2)]
  congr 1
  rw [PadicInt.coe_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [PadicInt.coe_sub]

/-- Helper: `((n : ℤ_[2]).appr 2) = n % 4` for every `n : ℕ`. -/
private theorem padicInt_natCast_appr_two (n : ℕ) :
    ((n : ℤ_[2]).appr 2) = n % 4 := by
  have h1 := toZModPow_appr (n : ℤ_[2]) 2
  rw [map_natCast] at h1
  have h2 := (ZMod.natCast_eq_natCast_iff' ((n : ℤ_[2]).appr 2) n (2 ^ 2)).mp h1.symm
  have hlt : (n : ℤ_[2]).appr 2 < 4 := by simpa using PadicInt.appr_lt (n : ℤ_[2]) 2
  rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.mod_eq_of_lt hlt] at h2
  exact h2

/-- **Exact `mod 8` Congruence of `volkPhiDiffSum k`**:
for EVERY `k : ℕ`,
`(8 : ℤ_[2]) ∣ (volkPhiDiffSum k - (4 ^ k + 4 * compIterMod4Count k))`! -/
theorem volkPhiDiffSum_mod_eight (k : ℕ) :
    (8 : ℤ_[2]) ∣ (volkPhiDiffSum k - ((4 : ℤ_[2]) ^ k + 4 * (compIterMod4Count k : ℤ_[2]))) := by
  have hterm : ∀ r : ℕ,
      (8 : ℤ_[2]) ∣
        ((Phi (compIter k (r + 2 ^ k) : ℤ_[2]) - Phi (compIter k r : ℤ_[2])) -
          ((3 : ℤ_[2]) ^ compOddCount k r +
            4 * ((if compIter k (r + 2 ^ k) % 4 = 1 then (1 : ℤ_[2]) else 0) +
              (if compIter k r % 4 = 1 then (1 : ℤ_[2]) else 0)))) := by
    intro r
    have hA := Phi_mod_eight_formula (compIter k (r + 2 ^ k) : ℤ_[2])
    have hB := Phi_mod_eight_formula (compIter k r : ℤ_[2])
    rw [padicInt_natCast_appr_two] at hA hB
    have hsub := dvd_sub hA hB
    have hdiff_iter : (compIter k (r + 2 ^ k) : ℤ_[2]) - (compIter k r : ℤ_[2]) =
        (3 : ℤ_[2]) ^ compOddCount k r := by
      rw [compIter_add_two_pow]; push_cast; ring
    have hflip : (8 : ℤ_[2]) ∣
        (2 * (if compIter k r % 4 = 1 then (4 : ℤ_[2]) else 0)) := by
      by_cases h : compIter k r % 4 = 1
      · simp only [h, ↓reduceIte]; exact ⟨1, by ring⟩
      · simp only [h, ↓reduceIte, mul_zero]; exact dvd_zero _
    have hcomb := dvd_sub hsub hflip
    have hrew : (Phi (compIter k (r + 2 ^ k) : ℤ_[2]) - (compIter k (r + 2 ^ k) : ℤ_[2]) -
          (if compIter k (r + 2 ^ k) % 4 = 1 then (4 : ℤ_[2]) else 0)) -
        (Phi (compIter k r : ℤ_[2]) - (compIter k r : ℤ_[2]) -
          (if compIter k r % 4 = 1 then (4 : ℤ_[2]) else 0)) -
        2 * (if compIter k r % 4 = 1 then (4 : ℤ_[2]) else 0) =
        (Phi (compIter k (r + 2 ^ k) : ℤ_[2]) - Phi (compIter k r : ℤ_[2])) -
          ((3 : ℤ_[2]) ^ compOddCount k r +
            4 * ((if compIter k (r + 2 ^ k) % 4 = 1 then (1 : ℤ_[2]) else 0) +
              (if compIter k r % 4 = 1 then (1 : ℤ_[2]) else 0))) := by
      have hi1 : (if compIter k (r + 2 ^ k) % 4 = 1 then (4 : ℤ_[2]) else 0) =
          4 * (if compIter k (r + 2 ^ k) % 4 = 1 then (1 : ℤ_[2]) else 0) := by split_ifs <;> ring
      have hi2 : (if compIter k r % 4 = 1 then (4 : ℤ_[2]) else 0) =
          4 * (if compIter k r % 4 = 1 then (1 : ℤ_[2]) else 0) := by split_ifs <;> ring
      rw [hi1, hi2, ← hdiff_iter]; ring
    rw [hrew] at hcomb
    exact hcomb
  have hsum := Finset.dvd_sum (s := Finset.range (2 ^ k)) fun r _ => hterm r
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h4k : ∑ r ∈ Finset.range (2 ^ k), (3 : ℤ_[2]) ^ compOddCount k r = (4 : ℤ_[2]) ^ k := by
    have hN := congrArg (Nat.cast (R := ℤ_[2])) (sum_three_pow_compOddCount k)
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hN
  have hcnt : ∑ r ∈ Finset.range (2 ^ k),
      ((if compIter k (r + 2 ^ k) % 4 = 1 then (1 : ℤ_[2]) else 0) +
        (if compIter k r % 4 = 1 then (1 : ℤ_[2]) else 0)) = (compIterMod4Count k : ℤ_[2]) := by
    unfold compIterMod4Count
    rw [Finset.card_filter, Nat.cast_sum,
      show (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ, mul_two],
      Finset.sum_range_add, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ k) r]; split_ifs <;> simp
  rw [h4k, hcnt] at hsum
  exact hsum

/-- Exact `2 * ℤ_[2]` membership of `V_{k+1}(Φ) - V_k(Φ)` for ALL `k ≥ 1`. -/
theorem volkSum_Phi_succ_sub_mem_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : ℤ_[2],
      volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k =
        2 * (u : ℚ_[2]) := by
  have h8 := volkPhiDiffSum_mod_eight k
  have h4_8 : (4 : ℤ_[2]) ∣ (8 : ℤ_[2]) := ⟨2, by norm_num⟩
  have h4_diff : (4 : ℤ_[2]) ∣ (volkPhiDiffSum k - ((4 : ℤ_[2]) ^ k + 4 * (compIterMod4Count k : ℤ_[2]))) :=
    dvd_trans h4_8 h8
  have h4_rhs : (4 : ℤ_[2]) ∣ ((4 : ℤ_[2]) ^ k + 4 * (compIterMod4Count k : ℤ_[2])) :=
    dvd_add (dvd_pow_self (4 : ℤ_[2]) (by omega)) (dvd_mul_right _ _)
  have h4_D : (4 : ℤ_[2]) ∣ volkPhiDiffSum k := by
    have := dvd_add h4_diff h4_rhs
    simpa only [sub_add_cancel] using this
  rcases h4_D with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [volkSum_Phi_succ_sub, hu, PadicInt.coe_mul]
  have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = (4 : ℚ_[2]) := rfl
  rw [h4c]
  have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
  field_simp [hne2]
  ring

/-- **Universal `≤ 1 / 2` Increment Bound for `V_k(Φ)`**:
for EVERY `k ≥ 1`, `‖volkSum Phi (k + 1) - volkSum Phi k‖ ≤ 1 / 2`! -/
theorem norm_volkSum_Phi_succ_sub_le_half {k : ℕ} (hk : 1 ≤ k) :
    ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ ≤
      (1 / 2 : ℝ) := by
  rcases volkSum_Phi_succ_sub_mem_two_mul hk with ⟨u, hu⟩
  rw [hu, norm_mul, norm_two_Q2]
  have hu1 : ‖(u : ℚ_[2])‖ ≤ 1 := by
    rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one u
  linarith

/-- **Universal `1/2 + 2 ℤ_2` Confinement of `V_k(Φ)`**:
for EVERY `k ≥ 2`, `volkSum Phi k - 1 / 2 ∈ 2 * ℤ_[2]`, hence `‖volkSum Phi k - 1 / 2‖ ≤ 1 / 2`! -/
theorem volkSum_Phi_sub_half_mem_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ∃ u : ℤ_[2], volkSum (fun x => (Phi x : ℚ_[2])) k - (1 / 2 : ℚ_[2]) = 2 * (u : ℚ_[2]) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    -- Base case k = 2: Phi 0 + Phi 1 + Phi 2 + Phi 3 ≡ 0 + 5 + 2 + 3 = 10 ≡ 2 (mod 8)
    have h0 := Phi_mod_eight_formula (0 : ℤ_[2])
    have h1 := Phi_mod_eight_formula (1 : ℤ_[2])
    have h2 := Phi_mod_eight_formula (2 : ℤ_[2])
    have h3 := Phi_mod_eight_formula (3 : ℤ_[2])
    have ha0 : ((0 : ℕ) : ℤ_[2]).appr 2 = 0 := padicInt_natCast_appr_two 0
    have ha1 : ((1 : ℕ) : ℤ_[2]).appr 2 = 1 := padicInt_natCast_appr_two 1
    have ha2 : ((2 : ℕ) : ℤ_[2]).appr 2 = 2 := padicInt_natCast_appr_two 2
    have ha3 : ((3 : ℕ) : ℤ_[2]).appr 2 = 3 := padicInt_natCast_appr_two 3
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at ha0 ha1 ha2 ha3
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    simp only [show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at h0 h1 h2 h3
    have hsum8 : (8 : ℤ_[2]) ∣ (Phi 0 + Phi 1 + Phi 2 + Phi 3 - 2) := by
      have htot := dvd_add (dvd_add (dvd_add h0 h1) h2) h3
      have h8self : (8 : ℤ_[2]) ∣ (8 : ℤ_[2]) := dvd_refl _
      have hcomb := dvd_add htot h8self
      convert hcomb using 1; ring
    rcases hsum8 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    unfold volkSum
    simp only [add_zero, show (2 : ℕ) ^ 2 = 4 by decide, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hu
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
    have h8c : ((8 : ℤ_[2]) : ℚ_[2]) = (8 : ℚ_[2]) := rfl
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, h2c, h8c] at hQ
    have hne2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
    field_simp [hne2]
    linear_combination hQ
  | succ d ih =>
    rcases ih (by omega) with ⟨u, hu⟩
    rcases volkSum_Phi_succ_sub_mem_two_mul (k := 2 + d) (by omega) with ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, PadicInt.coe_add]
    linear_combination hu + hv

theorem norm_volkSum_Phi_sub_half_le_half {k : ℕ} (hk : 2 ≤ k) :
    ‖volkSum (fun x => (Phi x : ℚ_[2])) k - (1 / 2 : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
  rcases volkSum_Phi_sub_half_mem_two_mul hk with ⟨u, hu⟩
  rw [hu, norm_mul, norm_two_Q2]
  have hu1 : ‖(u : ℚ_[2])‖ ≤ 1 := by
    rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one u
  linarith

/-- Helper: for `u : ℤ_[2]`, `‖(u : ℚ_[2])‖ = 1 ↔ ¬ ((2 : ℤ_[2]) ∣ u)`. -/
private theorem padicInt_norm_eq_one_iff_not_two_dvd (u : ℤ_[2]) :
    ‖(u : ℚ_[2])‖ = 1 ↔ ¬ ((2 : ℤ_[2]) ∣ u) := by
  constructor
  · intro h1 hdvd
    rcases hdvd with ⟨v, rfl⟩
    rw [PadicInt.coe_mul] at h1
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
    rw [h2c, norm_mul, norm_two_Q2] at h1
    have hv1 : ‖(v : ℚ_[2])‖ ≤ 1 := by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one v
    linarith
  · intro hndvd
    have hodd : u.appr 1 = 1 := by
      have hne0 : u.appr 1 ≠ 0 := fun h0 => hndvd ((two_dvd_iff_appr_one u).mpr h0)
      have hlt2 : u.appr 1 < 2 := by simpa using PadicInt.appr_lt u 1
      omega
    -- u - 1 is divisible by 2 ⇒ ‖u - 1‖ ≤ 1/2 ⇒ ‖u‖ = 1 by ultrametric triangle inequality!
    have h2sub : (2 : ℤ_[2]) ∣ (u - 1) := by
      have h1 : (2 : ℤ_[2]) ^ 1 ∣ (u - 1) := by
        rw [two_pow_dvd_iff_toZModPow, toZModPow_appr, hodd, map_one, Nat.cast_one]
      simpa only [pow_one] using h1
    rcases h2sub with ⟨v, hv⟩
    have hu_eq : (u : ℚ_[2]) = 1 + 2 * (v : ℚ_[2]) := by
      have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hv
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := rfl
      simp only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, h2c] at hQ
      linear_combination hQ
    have hv1 : ‖(v : ℚ_[2])‖ ≤ 1 := by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one v
    have h2v_lt : ‖(2 : ℚ_[2]) * (v : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
      rw [norm_mul, norm_two_Q2, norm_one]; linarith
    have hu_le1 : ‖(u : ℚ_[2])‖ ≤ 1 := by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one u
    -- 1 = ‖(1 : ℚ_[2])‖ = ‖u - 2v‖ ≤ max ‖u‖ ‖2v‖; since ‖2v‖ < 1, must have ‖u‖ ≥ 1!
    have h1_le : (1 : ℝ) ≤ max ‖(u : ℚ_[2])‖ ‖(2 : ℚ_[2]) * (v : ℚ_[2])‖ := by
      have hsub_eq : (1 : ℚ_[2]) = (u : ℚ_[2]) - (2 : ℚ_[2]) * (v : ℚ_[2]) := by
        linear_combination -hu_eq
      rw [← norm_one (α := ℚ_[2]), hsub_eq, sub_eq_add_neg]
      have hultra := Padic.nonarchimedean (u : ℚ_[2]) (-((2 : ℚ_[2]) * (v : ℚ_[2])))
      simpa only [norm_neg] using hultra
    have hu_ge1 : (1 : ℝ) ≤ ‖(u : ℚ_[2])‖ := by
      rcases le_max_iff.mp h1_le with h | h
      · exact h
      · rw [norm_one] at h2v_lt; linarith
    linarith

/-- **Exact Sharp `= 1 / 2` Criterion for `V_{k+1}(Φ) - V_k(Φ)` (`k ≥ 2`)**:
for EVERY `k ≥ 2`,
`‖volkSum Phi (k + 1) - volkSum Phi k‖ = 1 / 2 ↔ compIterMod4Count k % 2 = 1`! -/
theorem norm_volkSum_Phi_succ_sub_eq_half_iff {k : ℕ} (hk : 2 ≤ k) :
    ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ = (1 / 2 : ℝ) ↔
      compIterMod4Count k % 2 = 1 := by
  have hk1 : 1 ≤ k := by omega
  rcases volkSum_Phi_succ_sub_mem_two_mul hk1 with ⟨u, hu⟩
  have hD_eq : volkPhiDiffSum k = 4 * u := by
    have h1 := volkSum_Phi_succ_sub k
    rw [hu] at h1
    have h2ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
    have hQ : (volkPhiDiffSum k : ℚ_[2]) = ((4 * u : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_mul]
      have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = (4 : ℚ_[2]) := rfl
      rw [h4c]
      field_simp [h2ne] at h1 ⊢
      linear_combination -h1
    exact Subtype.val_injective hQ
  have hnorm_iff : ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ = (1 / 2 : ℝ) ↔
      ¬ ((2 : ℤ_[2]) ∣ u) := by
    rw [hu, norm_mul, norm_two_Q2, ← padicInt_norm_eq_one_iff_not_two_dvd]
    constructor <;> intro h <;> linarith
  have h8_4k : (8 : ℤ_[2]) ∣ (4 : ℤ_[2]) ^ k := by
    have hsplit : (4 : ℤ_[2]) ^ k = 4 ^ 2 * 4 ^ (k - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hsplit]
    exact ⟨2 * 4 ^ (k - 2), by ring⟩
  have hmod8 := volkPhiDiffSum_mod_eight k
  rw [hD_eq] at hmod8
  have h8_sub : (8 : ℤ_[2]) ∣ (4 * u - 4 * (compIterMod4Count k : ℤ_[2])) := by
    have h := dvd_add hmod8 h8_4k
    convert h using 1; ring
  have h2_sub : (2 : ℤ_[2]) ∣ (u - (compIterMod4Count k : ℤ_[2])) := by
    rcases h8_sub with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h4ne : (4 : ℤ_[2]) ≠ 0 := by
      intro h0
      have h2 := mul_eq_zero.mp (show (2 : ℤ_[2]) * 2 = 0 by
        rw [show (2 : ℤ_[2]) * 2 = 4 by norm_num, h0])
      rcases h2 with h | h <;> exact two_ne_zero_padic h
    apply mul_left_cancel₀ h4ne
    linear_combination hq
  rw [hnorm_iff]
  have h2_iff : (2 : ℤ_[2]) ∣ u ↔ (2 : ℤ_[2]) ∣ (compIterMod4Count k : ℤ_[2]) := by
    constructor
    · intro hu2
      have := dvd_sub hu2 h2_sub
      simpa only [sub_sub_cancel] using this
    · intro hc2
      have := dvd_add h2_sub hc2
      simpa only [sub_add_cancel] using this
  have hnat_iff : (2 : ℤ_[2]) ∣ (compIterMod4Count k : ℤ_[2]) ↔ compIterMod4Count k % 2 = 0 := by
    rw [two_dvd_iff_appr_one]
    have happr : ((compIterMod4Count k : ℤ_[2]).appr 1) = compIterMod4Count k % 2 := by
      have h1 := toZModPow_appr (compIterMod4Count k : ℤ_[2]) 1
      rw [map_natCast] at h1
      have h2 := (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ 1)).mp h1.symm
      have hlt : (compIterMod4Count k : ℤ_[2]).appr 1 < 2 := by
        simpa using PadicInt.appr_lt (compIterMod4Count k : ℤ_[2]) 1
      rw [pow_one, Nat.mod_eq_of_lt hlt] at h2
      exact h2
    rw [happr]
  rw [h2_iff, hnat_iff]
  omega

/-- Exact `k = 1` jump norm: `‖volkSum Phi 2 - volkSum Phi 1‖ = 1 / 2`. -/
theorem norm_volkSum_Phi_two_sub_one :
    ‖volkSum (fun x => (Phi x : ℚ_[2])) 2 - volkSum (fun x => (Phi x : ℚ_[2])) 1‖ = (1 / 2 : ℝ) := by
  rcases volkSum_Phi_succ_sub_mem_two_mul (k := 1) le_rfl with ⟨u, hu⟩
  have hD_eq : volkPhiDiffSum 1 = 4 * u := by
    have h1 := volkSum_Phi_succ_sub 1
    rw [hu] at h1
    have h2ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero_Q2
    have hQ : (volkPhiDiffSum 1 : ℚ_[2]) = ((4 * u : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_mul]
      have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = (4 : ℚ_[2]) := rfl
      rw [h4c]; field_simp [h2ne] at h1 ⊢; linear_combination -h1
    exact Subtype.val_injective hQ
  have hcnt1 : compIterMod4Count 1 = 2 := by
    unfold compIterMod4Count; decide
  have hmod8 := volkPhiDiffSum_mod_eight 1
  rw [hD_eq, hcnt1, pow_one] at hmod8
  have hndvd : ¬ ((2 : ℤ_[2]) ∣ u) := by
    intro hu2
    rcases hu2 with ⟨v, rfl⟩
    rcases hmod8 with ⟨q, hq⟩
    have h4 : (8 : ℤ_[2]) ∣ (4 : ℤ_[2]) := ⟨v - q - 1, by linear_combination -hq⟩
    rcases h4 with ⟨w, hw⟩
    have h2w : (4 : ℤ_[2]) * (1 - 2 * w) = 0 := by linear_combination hw
    have h4ne : (4 : ℤ_[2]) ≠ 0 := by
      intro h0
      have h2 := mul_eq_zero.mp (show (2 : ℤ_[2]) * 2 = 0 by
        rw [show (2 : ℤ_[2]) * 2 = 4 by norm_num, h0])
      rcases h2 with h | h <;> exact two_ne_zero_padic h
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := ⟨w, by
      have := (mul_eq_zero.mp h2w).resolve_left h4ne
      linear_combination this⟩
    exact not_two_dvd_one_padic h1
  rw [hu, norm_mul, norm_two_Q2, (padicInt_norm_eq_one_iff_not_two_dvd u).mpr hndvd, mul_one]

private theorem compIterMod4Count_odd_3 : compIterMod4Count 3 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 3).mpr (by decide)

private theorem compIterMod4Count_odd_4 : compIterMod4Count 4 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 4).mpr (by decide)

private theorem compIterMod4Count_odd_5 : compIterMod4Count 5 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 5).mpr (by decide)

private theorem compIterMod4Count_odd_9 : compIterMod4Count 9 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 9).mpr (by decide)

private theorem compIterMod4Count_odd_10 : compIterMod4Count 10 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 10).mpr (by decide)

private theorem compIterMod4Count_odd_11 : compIterMod4Count 11 % 2 = 1 :=
  (compIterMod4Count_odd_iff_tree 11).mpr (by decide)

/-- Pure-kernel `decide` verification of `compIterMod4Count k % 2 = 1` for `k ∈ {3, 4, 5, 9, 10, 11}`. -/
private theorem compIterMod4Count_odd_witnesses :
    compIterMod4Count 3 % 2 = 1 ∧
    compIterMod4Count 4 % 2 = 1 ∧
    compIterMod4Count 5 % 2 = 1 ∧
    compIterMod4Count 9 % 2 = 1 ∧
    compIterMod4Count 10 % 2 = 1 ∧
    compIterMod4Count 11 % 2 = 1 :=
  ⟨compIterMod4Count_odd_3, compIterMod4Count_odd_4, compIterMod4Count_odd_5,
   compIterMod4Count_odd_9, compIterMod4Count_odd_10, compIterMod4Count_odd_11⟩

/-- **Stark `Φ` vs `Φ⁻¹` Volkenborn Asymmetry Certificate**:
for EVERY `k ∈ {1, 3, 4, 5, 9, 10, 11}`, the conjugacy `Φ` hits the maximum possible increment
`‖V_{k+1}(Φ) - V_k(Φ)‖ = 1 / 2`, whereas its inverse `Φ⁻¹ = Psi` decays quadratically with
`‖V_{k+1}(Φ⁻¹) - V_k(Φ⁻¹)‖ = (1 / 2)^(2k - 1)` (at `k = 11`: `1/2` vs `2^{-21}`)! -/
theorem volkSum_Phi_vs_Psi_asymmetry :
    (∀ k ∈ ({1, 3, 4, 5, 9, 10, 11} : Finset ℕ),
      ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ = (1 / 2 : ℝ) ∧
      ‖volkSum (fun w => (Psi w : ℚ_[2])) (k + 1) - volkSum (fun w => (Psi w : ℚ_[2])) k‖ =
        (1 / 2 : ℝ) ^ (2 * k - 1)) ∧
    (‖volkSum (fun x => (Phi x : ℚ_[2])) 12 - volkSum (fun x => (Phi x : ℚ_[2])) 11‖ = (1 / 2 : ℝ) ∧
     ‖volkSum (fun w => (Psi w : ℚ_[2])) 12 - volkSum (fun w => (Psi w : ℚ_[2])) 11‖ = (1 / 2 : ℝ) ^ 21) := by
  rcases compIterMod4Count_odd_witnesses with ⟨h3, h4, h5, h9, h10, h11⟩
  have h11_phi : ‖volkSum (fun x => (Phi x : ℚ_[2])) 12 - volkSum (fun x => (Phi x : ℚ_[2])) 11‖ = (1 / 2 : ℝ) := by
    rw [show (12 : ℕ) = 11 + 1 by decide]
    exact (norm_volkSum_Phi_succ_sub_eq_half_iff (k := 11) (by decide)).mpr h11
  have h11_psi : ‖volkSum (fun w => (Psi w : ℚ_[2])) 12 - volkSum (fun w => (Psi w : ℚ_[2])) 11‖ = (1 / 2 : ℝ) ^ 21 := by
    rw [show (12 : ℕ) = 11 + 1 by decide, show (21 : ℕ) = 2 * 11 - 1 by decide]
    exact norm_volkSum_Psi_succ_sub (k := 11) (by decide)
  refine ⟨?_, h11_phi, h11_psi⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨norm_volkSum_Phi_two_sub_one, norm_volkSum_Psi_succ_sub (k := 1) (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h3, norm_volkSum_Psi_succ_sub (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h4, norm_volkSum_Psi_succ_sub (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h5, norm_volkSum_Psi_succ_sub (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h9, norm_volkSum_Psi_succ_sub (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h10, norm_volkSum_Psi_succ_sub (by decide)⟩
  · exact ⟨(norm_volkSum_Phi_succ_sub_eq_half_iff (by decide)).mpr h11, norm_volkSum_Psi_succ_sub (by decide)⟩

end Part4PhiAsymmetryAndConfinement

/-!
## Part 5: Master Capstone — `2`-Adic Volkenborn Integrals of `T^m`, `Φ⁻¹`, and `Φ`
-/

section Part5MasterCapstone

/-- **Master Capstone (`two_adic_volkenborn_integrals_master`)**:
Unifies the complete `2`-adic Volkenborn integration theory of the Collatz dynamical system:
1. Classical Bernoulli Volkenborn evaluations (`∫ 1 = 1, ∫ x = -1/2, ∫ x^2 = 1/6`),
2. Exact Volkenborn integrability of ALL iterates `T^m` (`volkSum (T^m) k = V(T^m) + 2^(k - 1)`
   for `k ≥ max m 1`) with exact valuation rigidity `‖V(T^m)‖ = 2^m` (`v_2(V(T^m)) = -m`) for all `m ≥ 2`,
3. Master Unification: for EVERY odd `a ≥ 3`, odd `b`, and EVERY polynomial `P ∈ ℚ[X]`,
   `∫_{ℤ_2} P(Φ_{a,b}⁻¹(w)) dμ_{Volk}(w) = Λ_{a,b}(P)` despite `Φ_{a,b}⁻¹` being nowhere differentiable,
4. Exact Collatz `Φ⁻¹ = Psi` laws: `V_k(Φ⁻¹) = (1 - (4/3)^k) / 2`, quadratic increment norm
   `‖V_{k+1}(Φ⁻¹) - V_k(Φ⁻¹)‖ = (1/2)^(2k - 1)`, exact mean `+1/2` (sign-flip of `B_1 = -1/2`),
   second moment `1/22`, and negative `2`-adic variance `-9/44`,
5. Stark `Φ` vs `Φ⁻¹` asymmetry: `V_k(Φ) ∈ 1/2 + 2 ℤ_2` (`‖V_k(Φ) - 1/2‖ ≤ 1/2` for all `k ≥ 2`,
   `‖V_{k+1}(Φ) - V_k(Φ)‖ ≤ 1/2` for all `k ≥ 1`), yet hitting `‖V_{k+1}(Φ) - V_k(Φ)‖ = 1/2` at
   `k ∈ {1, 3, 4, 5, 9, 10, 11}` (`1/2` vs `2^{-21}` at `k = 11`). -/
theorem two_adic_volkenborn_integrals_master :
    (HasVolkenbornIntegral (fun _ => (1 : ℚ_[2])) 1 ∧
     HasVolkenbornIntegral (fun x : ℤ_[2] => (x : ℚ_[2])) (-(1 / 2 : ℚ_[2])) ∧
     HasVolkenbornIntegral (fun x : ℤ_[2] => (x : ℚ_[2]) ^ 2) (1 / 6 : ℚ_[2])) ∧
    ((∀ m : ℕ, HasVolkenbornIntegral (fun x => (((compStep2^[m]) x : ℤ_[2]) : ℚ_[2])) (volkCollatzIter m)) ∧
     (∀ m : ℕ, 2 ≤ m → ‖volkCollatzIter m‖ = (2 : ℝ) ^ m)) ∧
    (∀ (a : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (b : ℤ) (hb : Odd b) (P : Polynomial ℚ),
      HasVolkenbornIntegral
        (fun w => Polynomial.aeval (affPsi (a : ℤ) b (volk_odd_int_of_nat ha) hb w : ℚ_[2]) P)
        (invFunctional (by exact_mod_cast (by omega : 2 ≤ a) : (2 : ℚ) ≤ (a : ℚ)) (b : ℚ) P : ℚ_[2])) ∧
    ((∀ k : ℕ, volkSum (fun w => (Psi w : ℚ_[2])) k = (1 - ((4 : ℚ_[2]) / 3) ^ k) / 2) ∧
     HasVolkenbornIntegral (fun w => (Psi w : ℚ_[2])) (1 / 2 : ℚ_[2]) ∧
     HasVolkenbornIntegral (fun w => (Psi w : ℚ_[2]) ^ 2) (1 / 22 : ℚ_[2]) ∧
     HasVolkenbornIntegral (fun w => ((Psi w : ℚ_[2]) - 1 / 2) ^ 2) (-(9 / 44 : ℚ_[2])) ∧
     (∀ y : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (y : ℚ_[2]))) ∧
    ((∀ k : ℕ, 1 ≤ k →
        ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ ≤ (1 / 2 : ℝ)) ∧
     (∀ k : ℕ, 2 ≤ k →
        ‖volkSum (fun x => (Phi x : ℚ_[2])) k - (1 / 2 : ℚ_[2])‖ ≤ (1 / 2 : ℝ)) ∧
     (∀ k ∈ ({1, 3, 4, 5, 9, 10, 11} : Finset ℕ),
        ‖volkSum (fun x => (Phi x : ℚ_[2])) (k + 1) - volkSum (fun x => (Phi x : ℚ_[2])) k‖ = (1 / 2 : ℝ) ∧
        ‖volkSum (fun w => (Psi w : ℚ_[2])) (k + 1) - volkSum (fun w => (Psi w : ℚ_[2])) k‖ =
          (1 / 2 : ℝ) ^ (2 * k - 1))) :=
  ⟨⟨hasVolkenbornIntegral_one, hasVolkenbornIntegral_id, hasVolkenbornIntegral_sq⟩,
   ⟨hasVolkenbornIntegral_compStep2_iter, fun _ hm => norm_volkCollatzIter_eq hm⟩,
   fun _ ha ha3 _ hb P => hasVolkenbornIntegral_poly_affPsi ha ha3 hb P,
   ⟨volkSum_Psi_eq, hasVolkenbornIntegral_Psi.1, hasVolkenbornIntegral_Psi_sq,
    hasVolkenbornIntegral_Psi_variance, hasVolkenbornIntegral_Psi.2⟩,
   ⟨fun _ hk => norm_volkSum_Phi_succ_sub_le_half hk,
    fun _ hk => norm_volkSum_Phi_sub_half_le_half hk,
    volkSum_Phi_vs_Psi_asymmetry.1⟩⟩

end Part5MasterCapstone

end