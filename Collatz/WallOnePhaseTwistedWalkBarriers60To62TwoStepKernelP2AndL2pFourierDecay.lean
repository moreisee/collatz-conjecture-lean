module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Milestone Wave 34: Exact `1D` Closed Phase-Twisted Walk on `U_3(L) = ⟨2⟩`,
# Formal Barriers `#60`, `#61`, & `#62` (`[MQ3A / MR3A / MS3A]`), Exact Cramér Large-Deviation
# Phase-Wall Separation (`V ≥ 2` / `TRUE` vs `SHIFT`), Rigorous `2`-Step Phase-Grouped Kernel `P_2`,
# Exact All-`k` Convolution Power Parseval, & `ℓ^{2r}` Fourier Shell Decay (`[MP3A]`)

100% pure deep Wall-1 Fourier, phase-wall, and additive-convolution theory (ZERO `ℂ`, ZERO
measure-theoretic imports, ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated
pure Mathlib):

1. **Section 1 (`[MQ3A / MQ1]` Exact `1D` Closed Phase-Twisted Fourier Recursion, FORMAL BARRIER `#60`,
   & Exact Cramér Large-Deviation Phase-Wall Separation `V ≥ 2` / `TRUE` vs `SHIFT`)**:
   - Proves the exact pure-`ℝ` `1`-step phase-twisted difference equation on `ZMod (3 ^ (L + 1))`
     for EVERY `v_min : ℕ, p ∈ (0, 1), L : ℕ, f : ZMod (3 ^ L) → ℝ, ξ : ZMod (3 ^ (L + 1))`:
     `charCos3 (L + 1) (stepOp3V v_min p L f) ξ - (1 - p) * charCos3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ)
       = p * (cos θ · charCos3 L f η - sin θ · charSin3 L f η)` (and matching `charSin3` identity);
   - **FORMAL BARRIER `#60` (Zero-Phase Interior Triangle)**: proves that for EVERY `v_min : ℕ`,
     `p ∈ (0, 1)`, and `ε > 0`, `∃ M_0 L_0`, `∀ L ≥ L_0, ∀ M ≥ M_0`, `∃ ξ ∈ U_3(L + 1)` (`ξ = 2 ^ (v_min + M_0)`)
     with `1 - ε < phi1Cos v_min p L M ξ ≤ phi1Amp v_min p L M ξ ≤ 1`, ruling out ANY `L`-uniform
     `1`-step phase-cancellation constant `< 1` along `{2^k}`!
   - **Exact Cramér Large-Deviation Phase-Wall Separation (`V ≥ 2` vs `TRUE` vs `SHIFT`)**:
     * `V ≥ 2 (v_min = 2)`: `∀ k ≥ 1, ∀ w : Fin k → ℕ, (∀ i, 2 ≤ w i) → 3 ^ k < 2 ^ (∑ i, w i)` AND
       `∀ p ∈ (0, 1), ∀ ε > 0, ∃ lam ∈ (0, 1), cramerLDLam 2 p lam < ε` (`ρ_LD = 0`);
     * `TRUE (v_min = 1, p = 1/2)`: explicit `lam = 2 ^ (-1/4) ∈ (0, 1)` certifies
       `cramerLDLam 1 (1 / 2) lam < 97 / 100 < 1` (strict exponential phase-wall escape!);
     * `SHIFT (v_min = 0, p = 1/2)`: `∀ lam ∈ (0, 1], 1 ≤ cramerLDLam 0 (1 / 2) lam` (`ρ_LD ≡ 1`!).

2. **Section 2 (`[MR3A]` Rigorous `2`-Step Phase-Grouped Kernel `P_2` & FORMAL BARRIER `#61` —
   Exact `3`-Case Wrap-Back Lyapunov Obstruction on `U_3(L)`)**:
   - Constructs the exact pure-`ℝ` non-negative sub-stochastic `2`-step phase-grouped kernel `p2Weight`
     and operator `opP2`, proving exact sub-stochasticity `∑_{s < S} p2Weight ≤ 1` (`∀ v_min, p ∈ (0, 1), L, S, ξ`);
   - **FORMAL BARRIER `#61` (`3`-Case Wrap-Back Lyapunov Obstruction)**:
     * Case (A) Left-Decreasing Wrap-Back (`r = 0`): for ALL `L ≥ 1`, `inv2Three (L + 2) * 1 = 2 ^ (2 * 3^(L+1) - 1)`
       wraps from `r = 0` directly to the TOP of `U_3(L + 2)`;
     * Case (B) Bounded Right-Increasing Flattening (`1 ≤ Ψ ≤ C`): universal pigeonhole telescoping on
       zero-phase islands forces `∀ v_min, p ∈ (0, 1), C ≥ 1, ε > 0, ∃ S_0 L_0, ∀ L ≥ L_0, ∀ S ≥ S_0`,
       for EVERY `Ψ` non-decreasing in `[1, C]` along `{2^k}`, `∃ k`, `1 - ε < opP2 Ψ (2^k) / Ψ (2^k)`;
     * Case (C) Unbounded Right-Wall Wrap-Back (`ξ_L = 3^L + 2^{L + 1 + 2 v_min}`): for EVERY `L ≥ 5`
       (generalizing `499 = 3^5 + 2^8`!), `ξ_L` is an odd unit whose `2`-step preimage lands at
       `proj2Mod3 L (inv2^{2 v_min} ξ_L) = 2^{L + 1}` on `{2^k}`, forcing `p^2 * Ψ(2^{L+1}) ≤ opP2 Ψ ξ_L`
       (`→ ∞` for ANY unbounded `Ψ`, plus concrete `499 = 3^5 + 2^8`, `proj2Mod3 5 (inv2^2 * 499) = 2^6`!).

3. **Section 3 (`[MS3A]` FORMAL BARRIER `#62` — Exact `v_min`-Invariance of `P_2` & `3`-Line
   `ℓ^r` Island-Ray Obstruction `liminf ‖P_2‖_{ℓ^r → ℓ^r} ≥ 1` for ALL `r ∈ [1, ∞]`)**:
   - Proves exact `v_min`-invariance: `opP2 v2 p L S (x ∘ shiftIn) (shiftOut ξ) = opP2 v1 p L S x ξ`
     with `shiftIn`, `shiftOut` bijections on `unitSet3`, forcing `100%` identical `ℓ^r` norms across
     `SHIFT (0)`, `TRUE (1)`, and `V ≥ 2 (2)` for EVERY `L, S, p, r`!
   - Proves the `3`-line `ℓ^r` Island-Ray Obstruction: for EVERY `v_min : ℕ, p ∈ (0, 1), r : ℕ (1 ≤ r), ε > 0`,
     `∃ S_0 L_0 K : ℕ, ∀ L ≥ L_0, ∀ S ≥ S_0`, the explicit `{2^k : k < K}` indicator ray `rayInd L K`
     satisfies `1 - ε < (∑_{ξ ∈ U_3(L+2)} opP2 (rayInd L K) ξ ^ r) / (∑_{η ∈ U_3(L)} rayInd L K η ^ r)`!

4. **Section 4 (`[MP3A]` Exact Pure-`ℝ` All-`k` Convolution Power Parseval `‖μ^{(*k)}‖_2^2 = ∑ |μ̂|^{2k}`
   & `ℓ^{2r}` Fourier Shell Decay Inequality `S_{2r} ≤ M_∞^{2r - 2} S_2`)**:
   - Proves exact pure-`ℝ` additive Fourier Parseval `∑ fMagSq3 = meanSq3`, exact convolution theorem
     `fMagSq3 (conv3 f g) = fMagSq3 f * fMagSq3 g`, ALL-`k` (`k ≥ 1`) convolution power Parseval
     `meanSq3 N (convPow3 N k f) = ∑ ξ, fMagSq3 N f ξ ^ k`, AND exact `ℓ^{2r}` shell bound
     `∑_{U_3(N)} fMagSq3 ^ r ≤ M ^ (r - 1) * ∑_{U_3(N)} fMagSq3`!

5. **Section 5 (Unified Phase 25 Pillar 1 Milestone Wave 34 Master Capstone)**.
-/

@[expose] public section

namespace WallOnePhaseTwistedWalkBarriers60To62TwoStepKernelP2AndL2pFourierDecay

open scoped BigOperators

/-!
## Section 0: Self-Contained `3`-Adic Core & Pure-`ℝ` Additive Fourier Engine on `ZMod (3 ^ N)`
-/

/-- Exact `3`-adic projection `ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ N)) (ZMod (3 ^ N))

/-- Exact `2`-step `3`-adic projection `ZMod (3 ^ (N + 2)) →+* ZMod (3 ^ N)`. -/
def proj2Mod3 (N : ℕ) : ZMod (3 ^ (N + 2)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (pow_dvd_pow 3 (by omega : N ≤ N + 2)) (ZMod (3 ^ N))

/-- Exact inverse of `2` in `ZMod (3 ^ N)`: `(3 ^ N + 1) / 2`. -/
def inv2Three (N : ℕ) : ZMod (3 ^ N) := (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N))

/-- The affine `T_4` map `x ↦ 4 x + 1` on `ZMod (3 ^ N)`. -/
def t4Map3 (N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * x + 1

/-- The `n`-th iterate `T_4^[n]` on `ZMod (3 ^ N)`. -/
def t4Iter3 (N n : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := (t4Map3 N)^[n] x

/-- The unit group `U_3(N) = {u ∈ ZMod (3 ^ N) | u.val % 3 ≠ 0}`. -/
def unitSet3 (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun u : ZMod (3 ^ N) => u.val % 3 ≠ 0)

/-- Exact `q`-deformed `T_4`-resolvent `(I - q^2 T_4)^{-1} f` on `ZMod (3 ^ N)`. -/
noncomputable def resolventP3 (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r x)

/-- Exact `p`-deformed active-branch embedding `x ↦ 2^{-v_min} (3 x + 1)` on `ZMod (3 ^ (N + 1))`. -/
def branchEmbThree (v_min N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  (inv2Three (N + 1)) ^ v_min * (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))

/-- Exact `p`-deformed `2`-branch Syracuse lift `liftEP3 v_min p N U` from `ZMod (3 ^ N)` to `ZMod (3 ^ (N + 1))`. -/
noncomputable def liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 * p) * U ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 * p * (1 - p)) *
      U ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- General `v_min` `1`-step signed transfer operator `liftEP3 v_min p N ∘ resolventP3 (1 - p) N`. -/
noncomputable def stepOp3V (v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ZMod (3 ^ (N + 1)) → ℝ :=
  liftEP3 v_min p N (resolventP3 (1 - p) N f)

/-- Pure-`ℝ` additive Fourier cosine coefficient `Re(f̂(ξ))` on `ZMod (3 ^ N)`. -/
noncomputable def charCos3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) *
    ∑ x : ZMod (3 ^ N), f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))

/-- Pure-`ℝ` additive Fourier sine coefficient `Im(f̂(ξ))` on `ZMod (3 ^ N)`. -/
noncomputable def charSin3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) *
    ∑ x : ZMod (3 ^ N), f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))

/-- Pure-`ℝ` additive Fourier squared magnitude `|f̂(ξ)|^2 = charCos3^2 + charSin3^2`. -/
noncomputable def fMagSq3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) : ℝ :=
  charCos3 N f ξ ^ 2 + charSin3 N f ξ ^ 2

/-- Uniform `L^2` mean square `E_{ZMod (3 ^ N)}[f^2]`. -/
noncomputable def meanSq3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2

/-! ### Elementary `3`-Adic Unit, LTE Order, Projection, & Trigonometric Helpers -/

private lemma three_pow_odd (N : ℕ) : 3 ^ N % 2 = 1 := by
  induction N with
  | zero => decide
  | succ N ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_mul_inv2Three (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Three N = 1 := by
  unfold inv2Three
  have hodd := three_pow_odd N
  have h2 : 2 * ((3 ^ N + 1) / 2) = 3 ^ N + 1 := by omega
  calc (2 : ZMod (3 ^ N)) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N))
      = ((2 * ((3 ^ N + 1) / 2) : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    _ = ((3 ^ N + 1 : ℕ) : ZMod (3 ^ N)) := by rw [h2]
    _ = ((3 ^ N : ℕ) : ZMod (3 ^ N)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

private lemma inv2Three_mul_two (N : ℕ) : inv2Three N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm]; exact two_mul_inv2Three N

private lemma isUnit_two_zmod3 (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) :=
  ⟨⟨2, inv2Three N, two_mul_inv2Three N, inv2Three_mul_two N⟩, rfl⟩

private lemma isUnit_inv2Three (N : ℕ) : IsUnit (inv2Three N) :=
  ⟨⟨inv2Three N, 2, inv2Three_mul_two N, two_mul_inv2Three N⟩, rfl⟩

private lemma two_pow_mod3_ne_zero (m : ℕ) : (2 ^ m) % 3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Nat.mul_mod]; omega

private lemma four_pow_mod3 (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma four_pow_three_pow_lte (k : ℕ) :
    ∃ a : ℕ, 4 ^ (3 ^ k) = 1 + a * 3 ^ (k + 1) ∧ a % 3 ≠ 0 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨a, ha, hamod⟩
    refine ⟨a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1), ?_, ?_⟩
    · have hexp : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [hexp, ha]
      have h1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have h3 : (3 ^ (k + 1)) ^ 3 = 3 ^ (2 * k + 1) * 3 ^ (k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (1 + a * 3 ^ (k + 1)) ^ 3
          = 1 + a * (3 * 3 ^ (k + 1)) + a ^ 2 * 3 ^ (k + 1) * (3 * 3 ^ (k + 1)) +
              a ^ 3 * (3 ^ (k + 1)) ^ 3 := by ring
        _ = 1 + a * 3 ^ (k + 2) + a ^ 2 * 3 ^ (k + 1) * 3 ^ (k + 2) +
              a ^ 3 * (3 ^ (2 * k + 1) * 3 ^ (k + 2)) := by rw [← h1, h3]
        _ = 1 + (a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1)) * 3 ^ (k + 2) := by ring
    · have hd1 : 3 ^ (k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have hd2 : 3 ^ (2 * k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have h1 : (a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1)) % 3 = a % 3 := by
        rw [Nat.add_mod, Nat.add_mod a, Nat.mul_mod (a ^ 2), hd1, Nat.mul_mod (a ^ 3), hd2]; simp
      rw [h1]; exact hamod

private lemma two_pow_order_three_pow (L : ℕ) (hL : 1 ≤ L) :
    (2 : ZMod (3 ^ L)) ^ (2 * 3 ^ (L - 1)) = 1 := by
  rcases four_pow_three_pow_lte (L - 1) with ⟨a, ha, _⟩
  have h2N : (2 : ℕ) ^ (2 * 3 ^ (L - 1)) = 4 ^ (3 ^ (L - 1)) := by rw [pow_mul]; norm_num
  have hcast : (2 : ZMod (3 ^ L)) ^ (2 * 3 ^ (L - 1)) =
      ((2 ^ (2 * 3 ^ (L - 1)) : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
  have hL_eq : (L - 1) + 1 = L := by omega
  rw [hcast, h2N, ha, hL_eq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero]

private lemma two_pow_injOn_lt_pow (L K : ℕ) (_hL : 1 ≤ L) (hK : 2 ^ K ≤ 3 ^ L) :
    Set.InjOn (fun t : ℕ => (2 : ZMod (3 ^ L)) ^ t) (Finset.range K) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha_lt : 2 ^ a < 3 ^ L := lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) ha) hK
  have hb_lt : 2 ^ b < 3 ^ L := lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hb) hK
  have hv := congrArg ZMod.val hab
  have hca : (2 : ZMod (3 ^ L)) ^ a = ((2 ^ a : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
  have hcb : (2 : ZMod (3 ^ L)) ^ b = ((2 ^ b : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
  dsimp only at hv
  rw [hca, hcb, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hv

private lemma val_mod3_two_pow_mul (N e : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) ^ e * x).val % 3 = (2 ^ e * x.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) ^ e * x = ((2 ^ e * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma two_pow_mem_unitSet3 (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    (2 : ZMod (3 ^ N)) ^ k ∈ unitSet3 N := by
  unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcast : (2 : ZMod (3 ^ N)) ^ k = ((2 ^ k : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
  exact two_pow_mod3_ne_zero k

private lemma two_mul_mem_unitSet3 (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ N)) * u ∈ unitSet3 N ↔ u ∈ unitSet3 N := by
  unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hm : ((2 : ZMod (3 ^ N)) * u).val % 3 = (2 * u.val) % 3 := by
    simpa only [pow_one] using val_mod3_two_pow_mul N 1 hN u
  rw [hm]; omega

private lemma inv2Three_mul_mem_unitSet3 (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) :
    inv2Three N * u ∈ unitSet3 N ↔ u ∈ unitSet3 N := by
  rw [← two_mul_mem_unitSet3 N hN (inv2Three N * u), ← mul_assoc, two_mul_inv2Three, one_mul]

private lemma projMod3_inv2Three (N : ℕ) :
    projMod3 N (inv2Three (N + 1)) = inv2Three N := by
  apply (isUnit_two_zmod3 N).mul_left_cancel
  rw [two_mul_inv2Three]
  have h2 : (2 : ZMod (3 ^ N)) = projMod3 N 2 := (map_ofNat (projMod3 N) 2).symm
  rw [h2, ← map_mul, two_mul_inv2Three, map_one]

private lemma proj2Mod3_inv2Three (N : ℕ) :
    proj2Mod3 N (inv2Three (N + 2)) = inv2Three N := by
  apply (isUnit_two_zmod3 N).mul_left_cancel
  rw [two_mul_inv2Three]
  have h2 : (2 : ZMod (3 ^ N)) = proj2Mod3 N 2 := (map_ofNat (proj2Mod3 N) 2).symm
  rw [h2, ← map_mul, two_mul_inv2Three, map_one]

private lemma t4Iter3_closed_form (N n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N n x = (4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction n with
  | zero => unfold t4Iter3; simp
  | succ n ih =>
    have hstep : t4Iter3 N (n + 1) x = 4 * t4Iter3 N n x + 1 := by
      unfold t4Iter3 t4Map3; rw [Function.iterate_succ_apply']
    rw [hstep, ih]
    have hdiv : 3 ∣ (4 ^ n - 1) := by have := four_pow_mod3 n; omega
    have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    have hnat : 4 * ((4 ^ n - 1) / 3) + 1 = (4 ^ (n + 1) - 1) / 3 := by
      have h1 : 3 * ((4 ^ n - 1) / 3) = 4 ^ n - 1 := Nat.mul_div_cancel' hdiv
      have h2 : 4 ^ (n + 1) = 4 * 4 ^ n := pow_succ' 4 n
      omega
    rw [← hnat]; push_cast; rw [pow_succ' (4 : ZMod (3 ^ N)) n]; ring

private lemma t4Iter3_period (N : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N (3 ^ N) x = x := by
  rcases four_pow_three_pow_lte N with ⟨a, ha, _⟩
  have h4_eq1 : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hcast : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    rw [hcast, ha, pow_succ' 3 N, show a * (3 * 3 ^ N) = (a * 3) * 3 ^ N by ring,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have hdiv3 : (4 ^ (3 ^ N) - 1) / 3 = a * 3 ^ N := by
    rw [ha, Nat.add_sub_cancel_left, pow_succ' 3 N,
      show a * (3 * 3 ^ N) = 3 * (a * 3 ^ N) by ring, Nat.mul_div_right _ (by decide)]
  rw [t4Iter3_closed_form, h4_eq1, one_mul, hdiv3, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y hxy => ?_, rfl⟩
  unfold t4Map3 at hxy
  have hsub : (4 : ZMod (3 ^ N)) * (x - y) = 0 := by linear_combination hxy
  have h4u : IsUnit (4 : ZMod (3 ^ N)) := by
    have h := (isUnit_two_zmod3 N).pow 2; norm_num at h; exact h
  exact sub_eq_zero.mp (h4u.mul_left_cancel (by rw [mul_zero]; exact hsub))

private lemma resolventP3_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N f x - q ^ 2 * resolventP3 q N f (t4Map3 N x) = f x := by
  unfold resolventP3
  let M := 3 ^ N
  have hM : 0 < M := pow_pos (by decide) N
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hq2M_lt : (q ^ 2) ^ M < 1 := pow_lt_one₀ (by positivity) hq2_lt (by omega)
  have hden_ne : 1 - (q ^ 2) ^ M ≠ 0 := by linarith
  have hshift : q ^ 2 * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x)) =
      ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    have hstep : t4Iter3 N r (t4Map3 N x) = t4Iter3 N (r + 1) x := by
      unfold t4Iter3; rw [Function.iterate_succ_apply]
    rw [hstep, pow_succ']; ring
  have htele : ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
      ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) =
      (1 - (q ^ 2) ^ M) * f x := by
    have hsplit1 : ∑ r ∈ Finset.range (M + 1), (q ^ 2) ^ r * f (t4Iter3 N r x) =
        f x + ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) := by
      rw [Finset.sum_range_succ']; unfold t4Iter3; simp [add_comm]
    have hsplit2 : ∑ r ∈ Finset.range (M + 1), (q ^ 2) ^ r * f (t4Iter3 N r x) =
        ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) + (q ^ 2) ^ M * f x := by
      rw [Finset.sum_range_succ, t4Iter3_period]
    linarith
  calc (1 - (q ^ 2) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
        q ^ 2 * ((1 - (q ^ 2) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x)))
      = (1 - (q ^ 2) ^ M)⁻¹ * (∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
          q ^ 2 * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x))) := by ring
    _ = (1 - (q ^ 2) ^ M)⁻¹ * ((1 - (q ^ 2) ^ M) * f x) := by rw [hshift, htele]
    _ = f x := inv_mul_cancel_left₀ hden_ne (f x)

private lemma branchEmbThree_inj (v_min N : ℕ) : Function.Injective (branchEmbThree v_min N) := by
  intro x y hxy; unfold branchEmbThree at hxy
  have hunit : IsUnit ((inv2Three (N + 1)) ^ v_min) := (isUnit_inv2Three (N + 1)).pow v_min
  have hcast := hunit.mul_left_cancel hxy
  have hv := congrArg ZMod.val hcast
  have hx : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hy : 3 * y.val + 1 < 3 ^ (N + 1) := by have := y.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma branchEmbThree_image_eq_act (v_min N : ℕ) :
    Finset.univ.image (branchEmbThree v_min N) =
      Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1) := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩; unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        ((inv2Three (N + 1)) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [← val_mod3_two_pow_mul (N + 1) v_min (by omega), hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  · intro hact
    let z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1
    have hz_mod3 : z.val % 3 = 0 := by
      have hz1 : z + 1 = (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := sub_add_cancel _ _
      have h1 : (z + 1).val % 3 = (z.val + 1) % 3 := by
        have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          push_cast; rfl
        rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
      have h2 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by
        rw [val_mod3_two_pow_mul (N + 1) v_min (by omega) y, hact]
      rw [hz1] at h1; omega
    have hq_lt : z.val / 3 < 3 ^ N := by
      have := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
    refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩; unfold branchEmbThree
    have h3z : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]; omega
    rw [h3z]
    have hz_cast : ((z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) = (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]; exact sub_add_cancel _ _
    rw [hz_cast, ← mul_assoc, ← mul_pow, inv2Three_mul_two, one_pow, one_mul]

private lemma liftEP3_branchEmbThree_a0 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree v_min N x) = (3 * p) * U x := by
  have hmem : branchEmbThree v_min N x ∈ Finset.univ.image (branchEmbThree v_min N) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [branchEmbThree_image_eq_act] at hmem
  have hact : (2 ^ v_min * (branchEmbThree v_min N x).val) % 3 = 1 := (Finset.mem_filter.mp hmem).2
  have hne0 : (branchEmbThree v_min N x).val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact; omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmbThree v_min N x - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        ((inv2Three (N + 1)) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hne0, hact, ↓reduceIte, hpre]

private lemma liftEP3_branchEmbThree_a1 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree (v_min + 1) N x) = (3 * p * (1 - p)) * U x := by
  have hmem : branchEmbThree (v_min + 1) N x ∈ Finset.univ.image (branchEmbThree (v_min + 1) N) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [branchEmbThree_image_eq_act] at hmem
  have hact1 : (2 ^ (v_min + 1) * (branchEmbThree (v_min + 1) N x).val) % 3 = 1 :=
    (Finset.mem_filter.mp hmem).2
  have hne0 : (branchEmbThree (v_min + 1) N x).val % 3 ≠ 0 := by
    intro h0; rw [Nat.mul_mod, h0] at hact1; omega
  have hnot0 : (2 ^ v_min * (branchEmbThree (v_min + 1) N x).val) % 3 ≠ 1 := by
    intro h1
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * (branchEmbThree (v_min + 1) N x).val =
      (2 ^ v_min * (branchEmbThree (v_min + 1) N x).val) * 2 by ring, Nat.mul_mod, h1] at hact1
    omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) *
      branchEmbThree (v_min + 1) N x - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) *
        ((inv2Three (N + 1)) ^ (v_min + 1) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hne0, hnot0, ↓reduceIte, hpre]

private lemma cos_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.cos_add_int_mul_two_pi x m

private lemma sin_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.sin_add_int_mul_two_pi x m

private lemma cos_sin_zmod3_eq (N a b : ℕ)
    (h : ((a : ℕ) : ZMod (3 ^ N)) = ((b : ℕ) : ZMod (3 ^ N))) :
    Real.cos (2 * Real.pi * (a : ℝ) / (3 ^ N : ℝ)) = Real.cos (2 * Real.pi * (b : ℝ) / (3 ^ N : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (3 ^ N : ℝ)) = Real.sin (2 * Real.pi * (b : ℝ) / (3 ^ N : ℝ)) := by
  have hmod : a % 3 ^ N = b % 3 ^ N := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  have hred : ∀ n : ℕ,
      Real.cos (2 * Real.pi * (n : ℝ) / (3 ^ N : ℝ)) =
        Real.cos (2 * Real.pi * ((n % 3 ^ N : ℕ) : ℝ) / (3 ^ N : ℝ)) ∧
      Real.sin (2 * Real.pi * (n : ℝ) / (3 ^ N : ℝ)) =
        Real.sin (2 * Real.pi * ((n % 3 ^ N : ℕ) : ℝ) / (3 ^ N : ℝ)) := fun n => by
    have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
    have hdm : (n : ℝ) = ((n % 3 ^ N : ℕ) : ℝ) + ((n / 3 ^ N : ℕ) : ℝ) * (3 : ℝ) ^ N := by
      have h1 := Nat.div_add_mod n (3 ^ N)
      have h2 : (3 : ℝ) ^ N * ((n / 3 ^ N : ℕ) : ℝ) + ((n % 3 ^ N : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
      linarith
    have hq : (((n / 3 ^ N : ℕ) : ℤ) : ℝ) = ((n / 3 ^ N : ℕ) : ℝ) := Int.cast_natCast _
    have hang : 2 * Real.pi * (n : ℝ) / (3 ^ N : ℝ) =
        2 * Real.pi * ((n % 3 ^ N : ℕ) : ℝ) / (3 ^ N : ℝ) + (((n / 3 ^ N : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hq, hdm]; field_simp [h3ne]
    exact ⟨by rw [hang, cos_two_pi_int_mul_add], by rw [hang, sin_two_pi_int_mul_add]⟩
  exact ⟨by rw [(hred a).1, (hred b).1, hmod], by rw [(hred a).2, (hred b).2, hmod]⟩

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 := Real.cos_two_mul' (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  have h3 : 2 * (x / 2) = x := by ring
  rw [h3] at h1
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (x / 2))]
    rwa [sq_abs, sq_abs] at hsq
  linarith

private lemma sum_cos_shift_dirichlet (M : ℕ) (hM : 0 < M) (d : ℤ) (hnd : ¬ (M : ℤ) ∣ d) (φ : ℝ) :
    ∑ k ∈ Finset.range M, Real.cos (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) = 0 := by
  set θ := 2 * Real.pi * (d : ℝ) / (M : ℝ)
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨m, hm⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hMne : (M : ℝ) ≠ 0 := by positivity
    have hreal : (d : ℝ) = (m : ℝ) * (M : ℝ) := by
      dsimp only [θ] at hm
      have hdiv2 : 2 * Real.pi * (d : ℝ) / (M : ℝ) / 2 = Real.pi * (d : ℝ) / (M : ℝ) := by ring
      have h1 : Real.pi * (d : ℝ) / (M : ℝ) = (m : ℝ) * Real.pi := by linarith
      have h2 : Real.pi * (d : ℝ) = (m : ℝ) * Real.pi * (M : ℝ) := by
        rw [div_eq_iff hMne] at h1; exact h1
      have h3 : Real.pi * ((d : ℝ) - (m : ℝ) * (M : ℝ)) = 0 := by linarith
      have h4 := (mul_eq_zero.mp h3).resolve_left hpi
      linarith
    have hint : d = m * (M : ℤ) := by exact_mod_cast hreal
    exact hnd ⟨m, by rw [mul_comm]; exact hint⟩
  have htele_gen : ∀ K : ℕ, 2 * Real.sin (θ / 2) *
        ∑ k ∈ Finset.range K, Real.cos (φ + (k : ℝ) * θ) =
      Real.sin (φ + ((K : ℝ) - 1 / 2) * θ) - Real.sin (φ - θ / 2) := by
    intro K; rw [Finset.mul_sum]
    have hpt : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.cos (φ + (k : ℝ) * θ) =
        Real.sin (φ + ((k : ℝ) + 1 / 2) * θ) - Real.sin (φ + ((k : ℝ) - 1 / 2) * θ) := fun k => by
      have ha := Real.sin_add (φ + (k : ℝ) * θ) (θ / 2)
      have hb := Real.sin_sub (φ + (k : ℝ) * θ) (θ / 2)
      have e1 : φ + (k : ℝ) * θ + θ / 2 = φ + ((k : ℝ) + 1 / 2) * θ := by ring
      have e2 : φ + (k : ℝ) * θ - θ / 2 = φ + ((k : ℝ) - 1 / 2) * θ := by ring
      rw [e1] at ha; rw [e2] at hb; linarith
    rw [Finset.sum_congr rfl (fun k _ => hpt k)]
    induction K with
    | zero => simp; ring_nf
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 := by ring
      rw [h1]; ring
  have htele := htele_gen M
  have hper : Real.sin (φ + ((M : ℝ) - 1 / 2) * θ) = Real.sin (φ - θ / 2) := by
    have hMne : (M : ℝ) ≠ 0 := by positivity
    have hang : φ + ((M : ℝ) - 1 / 2) * θ = (φ - θ / 2) + (d : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hMne]; ring
    rw [hang, sin_two_pi_int_mul_add]
  have hsum_eq : ∑ k ∈ Finset.range M, Real.cos (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) =
      ∑ k ∈ Finset.range M, Real.cos (φ + (k : ℝ) * θ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; dsimp only [θ]; ring
  rw [hsum_eq]
  have hmul0 : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range M, Real.cos (φ + (k : ℝ) * θ) = 0 := by
    rw [htele, hper, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) hsin_ne)

private lemma bernoulli_pow_ge (x : ℝ) (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; push_cast
    have h1 : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 + (k : ℝ) * x) * (1 + x) = 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by ring
    have hnn : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith

private lemma exists_pow_lt_eps (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ q ^ M < ε := by
  have hq_inv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hpos_d : 0 < q⁻¹ - 1 := by linarith
  rcases exists_nat_gt (1 / (ε * (q⁻¹ - 1))) with ⟨N, hN⟩
  refine ⟨N + 1, by omega, ?_⟩
  have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (q⁻¹ - 1) ≤ (q⁻¹) ^ (N + 1) := by
    have := bernoulli_pow_ge (q⁻¹ - 1) (by linarith) (N + 1)
    simpa only [add_sub_cancel] using this
  have hgt : 1 / ε < (q ^ (N + 1))⁻¹ := by
    rw [← inv_pow]
    have h1 : 1 / ε < (N : ℝ) * (q⁻¹ - 1) := by
      have := (div_lt_iff₀ (mul_pos hε hpos_d)).mp hN
      rw [div_lt_iff₀ hε]; linarith
    have h2 : (N : ℝ) * (q⁻¹ - 1) < 1 + ((N + 1 : ℕ) : ℝ) * (q⁻¹ - 1) := by push_cast; nlinarith
    linarith
  have hqp : 0 < q ^ (N + 1) := pow_pos hq0 (N + 1)
  have h1 := mul_lt_mul_of_pos_right hgt hqp
  rw [inv_mul_cancel₀ (ne_of_gt hqp)] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hε
  have h3 : ε * (1 / ε * q ^ (N + 1)) = q ^ (N + 1) := by field_simp [ne_of_gt hε]
  linarith

private lemma nat_pow_two_lt_three_pow (n : ℕ) (hn : 1 ≤ n) : 2 ^ n < 3 ^ n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

/-!
## Section 1: `[MQ3A / MQ1]` Exact `1D` Closed Phase-Twisted Fourier Recursion,
## FORMAL BARRIER `#60` (Zero-Phase Interior Triangle), &
## Exact Cramér Large-Deviation Phase-Wall Separation (`V ≥ 2` / `TRUE` vs `SHIFT`)
-/

/-- Exact `1`-step phase-twist cosine sum on `U_3(L + 1)` over `M` steps of `2^{-1}`. -/
noncomputable def phi1Cos (v_min : ℕ) (p : ℝ) (L M : ℕ) (ξ : ZMod (3 ^ (L + 1))) : ℝ :=
  ∑ m ∈ Finset.range M,
    p * (1 - p) ^ m *
      Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ))

/-- Exact `1`-step phase-twist sine sum on `U_3(L + 1)` over `M` steps of `2^{-1}`. -/
noncomputable def phi1Sin (v_min : ℕ) (p : ℝ) (L M : ℕ) (ξ : ZMod (3 ^ (L + 1))) : ℝ :=
  ∑ m ∈ Finset.range M,
    p * (1 - p) ^ m *
      Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ))

/-- Exact `1`-step phase-twist amplitude `√(phi1Cos^2 + phi1Sin^2)`. -/
noncomputable def phi1Amp (v_min : ℕ) (p : ℝ) (L M : ℕ) (ξ : ZMod (3 ^ (L + 1))) : ℝ :=
  Real.sqrt (phi1Cos v_min p L M ξ ^ 2 + phi1Sin v_min p L M ξ ^ 2)

/-- Exact Cramér large-deviation functional `λ^{-log_2 3} · E[λ^{m_1}]` (`λ ∈ (0, 1]`). -/
noncomputable def cramerLDLam (v_min : ℕ) (p lam : ℝ) : ℝ :=
  lam ^ (-(Real.log 3 / Real.log 2)) * (p * lam ^ v_min / (1 - (1 - p) * lam))

private lemma char_liftEP3_eq (v_min : ℕ) (p : ℝ) (L : ℕ) (U : ZMod (3 ^ L) → ℝ)
    (ξ : ZMod (3 ^ (L + 1))) :
    charCos3 (L + 1) (liftEP3 v_min p L U) ξ =
      p * (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) -
           Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) +
      p * (1 - p) *
        (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)) -
         Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ))) ∧
    charSin3 (L + 1) (liftEP3 v_min p L U) ξ =
      p * (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) +
           Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) +
      p * (1 - p) *
        (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)) +
         Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ))) := by
  let A0 := Finset.univ.filter (fun y : ZMod (3 ^ (L + 1)) => (2 ^ v_min * y.val) % 3 = 1)
  let A1 := Finset.univ.filter (fun y : ZMod (3 ^ (L + 1)) => (2 ^ (v_min + 1) * y.val) % 3 = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have ha0 : (2 ^ v_min * y.val) % 3 = 1 := (Finset.mem_filter.mp h0).2
    have ha1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := (Finset.mem_filter.mp h1).2
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, ha0] at ha1; omega
  have hout : ∀ y : ZMod (3 ^ (L + 1)), y ∉ A0 ∪ A1 → liftEP3 v_min p L U y = 0 := by
    intro y hy
    have hy0 : y.val % 3 = 0 := by
      by_contra hne
      have h2ne := two_pow_mod3_ne_zero v_min
      have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
        intro h0
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
        · exact h2ne (Nat.mod_eq_zero_of_dvd hd)
        · exact hne (Nat.mod_eq_zero_of_dvd hd)
      by_cases h1 : (2 ^ v_min * y.val) % 3 = 1
      · exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · have h2 : (2 ^ v_min * y.val) % 3 = 2 := by omega
        have h1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
          rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
            Nat.mul_mod, h2]
        exact hy (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩))
    unfold liftEP3; simp only [hy0, ↓reduceIte]
  have hangle : ∀ (e : ℕ) (x : ZMod (3 ^ L)),
      Real.cos (2 * Real.pi * ((ξ.val * (branchEmbThree e L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ e * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ) +
          2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ e * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) ∧
      Real.sin (2 * Real.pi * ((ξ.val * (branchEmbThree e L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ e * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ) +
          2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ e * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) := by
    intro e x
    let ζ : ZMod (3 ^ (L + 1)) := (inv2Three (L + 1)) ^ e * ξ
    let η : ZMod (3 ^ L) := projMod3 L ζ
    have hη_val : η.val = ζ.val % 3 ^ L := by
      dsimp only [η]; unfold projMod3
      conv_lhs => rw [← ZMod.natCast_zmod_val ζ]
      rw [map_natCast, ZMod.val_natCast]
    have hmod_z : ((ξ.val * (branchEmbThree e L x).val : ℕ) : ZMod (3 ^ (L + 1))) =
        ((ζ.val + 3 * (η.val * x.val) : ℕ) : ZMod (3 ^ (L + 1))) := by
      have hL_cast : ((ξ.val * (branchEmbThree e L x).val : ℕ) : ZMod (3 ^ (L + 1))) =
          ξ * branchEmbThree e L x := by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have h1 : ξ * branchEmbThree e L x = ζ * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
        unfold branchEmbThree; dsimp only [ζ]; ring
      have h2 : ζ * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))) =
          ((ζ.val * (3 * x.val + 1) : ℕ) : ZMod (3 ^ (L + 1))) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      have hdm : ζ.val = 3 ^ L * (ζ.val / 3 ^ L) + η.val := by
        rw [hη_val]; exact (Nat.div_add_mod ζ.val (3 ^ L)).symm
      have hnat : ζ.val * (3 * x.val + 1) =
          3 ^ (L + 1) * ((ζ.val / 3 ^ L) * x.val) + (ζ.val + 3 * (η.val * x.val)) := by
        have h3 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
        have hstep : ζ.val * (3 * x.val + 1) = ζ.val + 3 * (ζ.val * x.val) := by ring
        have hstep2 : 3 * (ζ.val * x.val) = 3 * ((3 ^ L * (ζ.val / 3 ^ L) + η.val) * x.val) := by
          rw [← hdm]
        have hmul : 3 * ((3 ^ L * (ζ.val / 3 ^ L) + η.val) * x.val) =
            (3 * 3 ^ L) * ((ζ.val / 3 ^ L) * x.val) + 3 * (η.val * x.val) := by ring
        rw [hstep, hstep2, hmul, ← h3]; ring
      rw [hL_cast, h1, h2, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hcs := cos_sin_zmod3_eq (L + 1) (ξ.val * (branchEmbThree e L x).val) (ζ.val + 3 * (η.val * x.val)) hmod_z
    have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
    have hsplit : 2 * Real.pi * ((ζ.val + 3 * (η.val * x.val) : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) =
        2 * Real.pi * (ζ.val : ℝ) / (3 ^ (L + 1) : ℝ) +
          2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ) := by
      rw [pow_succ' (3 : ℝ) L]; push_cast; field_simp [h3ne]
    exact ⟨by rw [hcs.1, hsplit], by rw [hcs.2, hsplit]⟩
  have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
  constructor
  · have hA0 : ∑ y ∈ A0,
          liftEP3 v_min p L U y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        (3 * p) * (3 ^ L : ℝ) *
          (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) -
           Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) := by
      dsimp only [A0]
      rw [← branchEmbThree_image_eq_act v_min L,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min L h)]
      have hpt : ∀ x : ZMod (3 ^ L),
          liftEP3 v_min p L U (branchEmbThree v_min L x) *
            Real.cos (2 * Real.pi * ((ξ.val * (branchEmbThree v_min L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          (3 * p) * (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.cos (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) -
            Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.sin (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a0, (hangle v_min x).1, Real.cos_add]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      unfold charCos3 charSin3; field_simp [h3ne]
    have hA1 : ∑ y ∈ A1,
          liftEP3 v_min p L U y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        (3 * p * (1 - p)) * (3 ^ L : ℝ) *
          (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)) -
           Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ))) := by
      dsimp only [A1]
      rw [← branchEmbThree_image_eq_act (v_min + 1) L,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) L h)]
      have hpt : ∀ x : ZMod (3 ^ L),
          liftEP3 v_min p L U (branchEmbThree (v_min + 1) L x) *
            Real.cos (2 * Real.pi * ((ξ.val * (branchEmbThree (v_min + 1) L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          (3 * p * (1 - p)) *
            (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.cos (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) -
            Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.sin (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a1, (hangle (v_min + 1) x).1, Real.cos_add]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      unfold charCos3 charSin3; field_simp [h3ne]
    have hsum : ∑ y : ZMod (3 ^ (L + 1)),
          liftEP3 v_min p L U y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        ∑ y ∈ A0 ∪ A1,
          liftEP3 v_min p L U y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy; rw [hout y hy, zero_mul]
    change ((3 ^ (L + 1) : ℝ)⁻¹) *
        ∑ y : ZMod (3 ^ (L + 1)),
          liftEP3 v_min p L U y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) = _
    rw [hsum, Finset.sum_union hdisj, hA0, hA1, pow_succ' (3 : ℝ) L]; field_simp [h3ne]
  · have hA0 : ∑ y ∈ A0,
          liftEP3 v_min p L U y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        (3 * p) * (3 ^ L : ℝ) *
          (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) +
           Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) := by
      dsimp only [A0]
      rw [← branchEmbThree_image_eq_act v_min L,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min L h)]
      have hpt : ∀ x : ZMod (3 ^ L),
          liftEP3 v_min p L U (branchEmbThree v_min L x) *
            Real.sin (2 * Real.pi * ((ξ.val * (branchEmbThree v_min L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          (3 * p) * (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.cos (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) +
            Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.sin (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a0, (hangle v_min x).2, Real.sin_add]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      unfold charCos3 charSin3; field_simp [h3ne]
    have hA1 : ∑ y ∈ A1,
          liftEP3 v_min p L U y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        (3 * p * (1 - p)) * (3 ^ L : ℝ) *
          (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)) +
           Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L U (projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ))) := by
      dsimp only [A1]
      rw [← branchEmbThree_image_eq_act (v_min + 1) L,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) L h)]
      have hpt : ∀ x : ZMod (3 ^ L),
          liftEP3 v_min p L U (branchEmbThree (v_min + 1) L x) *
            Real.sin (2 * Real.pi * ((ξ.val * (branchEmbThree (v_min + 1) L x).val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          (3 * p * (1 - p)) *
            (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.cos (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) +
            Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + 1) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              (U x * Real.sin (2 * Real.pi * (((projMod3 L ((inv2Three (L + 1)) ^ (v_min + 1) * ξ)).val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a1, (hangle (v_min + 1) x).2, Real.sin_add]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      unfold charCos3 charSin3; field_simp [h3ne]
    have hsum : ∑ y : ZMod (3 ^ (L + 1)),
          liftEP3 v_min p L U y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
        ∑ y ∈ A0 ∪ A1,
          liftEP3 v_min p L U y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy; rw [hout y hy, zero_mul]
    change ((3 ^ (L + 1) : ℝ)⁻¹) *
        ∑ y : ZMod (3 ^ (L + 1)),
          liftEP3 v_min p L U y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) = _
    rw [hsum, Finset.sum_union hdisj, hA0, hA1, pow_succ' (3 : ℝ) L]; field_simp [h3ne]

private lemma char_t4Map3_eq (L : ℕ) (U : ZMod (3 ^ L) → ℝ) (η : ZMod (3 ^ L)) :
    charCos3 L (fun x => U (t4Map3 L x)) η =
      Real.cos (2 * Real.pi * ((inv2Three L ^ 2 * η).val : ℝ) / (3 ^ L : ℝ)) *
        charCos3 L U (inv2Three L ^ 2 * η) +
      Real.sin (2 * Real.pi * ((inv2Three L ^ 2 * η).val : ℝ) / (3 ^ L : ℝ)) *
        charSin3 L U (inv2Three L ^ 2 * η) ∧
    charSin3 L (fun x => U (t4Map3 L x)) η =
      Real.cos (2 * Real.pi * ((inv2Three L ^ 2 * η).val : ℝ) / (3 ^ L : ℝ)) *
        charSin3 L U (inv2Three L ^ 2 * η) -
      Real.sin (2 * Real.pi * ((inv2Three L ^ 2 * η).val : ℝ) / (3 ^ L : ℝ)) *
        charCos3 L U (inv2Three L ^ 2 * η) := by
  let μ : ZMod (3 ^ L) := inv2Three L ^ 2 * η
  have h4μ : (4 : ZMod (3 ^ L)) * μ = η := by
    dsimp only [μ]
    calc (4 : ZMod (3 ^ L)) * (inv2Three L ^ 2 * η)
        = (2 * inv2Three L) ^ 2 * η := by ring
      _ = η := by rw [two_mul_inv2Three, one_pow, one_mul]
  have hang : ∀ x : ZMod (3 ^ L),
      Real.cos (2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        Real.cos (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ) -
          2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) ∧
      Real.sin (2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        Real.sin (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ) -
          2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) := by
    intro x
    have hmod : ((η.val * x.val + μ.val : ℕ) : ZMod (3 ^ L)) =
        ((μ.val * (t4Map3 L x).val : ℕ) : ZMod (3 ^ L)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      unfold t4Map3; rw [← h4μ]; ring
    have hcs := cos_sin_zmod3_eq L (η.val * x.val + μ.val) (μ.val * (t4Map3 L x).val) hmod
    have hdiff : 2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ) =
        2 * Real.pi * ((η.val * x.val + μ.val : ℕ) : ℝ) / (3 ^ L : ℝ) -
          2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ) := by push_cast; ring
    have h1 := hcs.1; have h2 := hcs.2
    constructor
    · rw [hdiff, Real.cos_sub, h1, h2, ← Real.cos_sub]
    · rw [hdiff, Real.sin_sub, h1, h2, ← Real.sin_sub]
  constructor
  · unfold charCos3
    have hpt : ∀ x : ZMod (3 ^ L),
        U (t4Map3 L x) * Real.cos (2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        Real.cos (2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) *
          (U (t4Map3 L x) * Real.cos (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ))) +
        Real.sin (2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) *
          (U (t4Map3 L x) * Real.sin (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ))) := fun x => by
      rw [(hang x).1, Real.cos_sub]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb1 := Fintype.sum_bijective (t4Map3 L) (t4Map3_bijective L)
      (fun x => U (t4Map3 L x) * Real.cos (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ)))
      (fun y => U y * Real.cos (2 * Real.pi * ((μ.val * y.val : ℕ) : ℝ) / (3 ^ L : ℝ))) (fun _ => rfl)
    have hb2 := Fintype.sum_bijective (t4Map3 L) (t4Map3_bijective L)
      (fun x => U (t4Map3 L x) * Real.sin (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ)))
      (fun y => U y * Real.sin (2 * Real.pi * ((μ.val * y.val : ℕ) : ℝ) / (3 ^ L : ℝ))) (fun _ => rfl)
    rw [hb1, hb2]; unfold charSin3; ring
  · unfold charSin3
    have hpt : ∀ x : ZMod (3 ^ L),
        U (t4Map3 L x) * Real.sin (2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        Real.cos (2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) *
          (U (t4Map3 L x) * Real.sin (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ))) -
        Real.sin (2 * Real.pi * (μ.val : ℝ) / (3 ^ L : ℝ)) *
          (U (t4Map3 L x) * Real.cos (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ))) := fun x => by
      rw [(hang x).2, Real.sin_sub]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb1 := Fintype.sum_bijective (t4Map3 L) (t4Map3_bijective L)
      (fun x => U (t4Map3 L x) * Real.sin (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ)))
      (fun y => U y * Real.sin (2 * Real.pi * ((μ.val * y.val : ℕ) : ℝ) / (3 ^ L : ℝ))) (fun _ => rfl)
    have hb2 := Fintype.sum_bijective (t4Map3 L) (t4Map3_bijective L)
      (fun x => U (t4Map3 L x) * Real.cos (2 * Real.pi * ((μ.val * (t4Map3 L x).val : ℕ) : ℝ) / (3 ^ L : ℝ)))
      (fun y => U y * Real.cos (2 * Real.pi * ((μ.val * y.val : ℕ) : ℝ) / (3 ^ L : ℝ))) (fun _ => rfl)
    rw [hb1, hb2]; unfold charCos3; ring

private lemma char_stepOp3V_diff_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))) :
    charCos3 (L + 1) (stepOp3V v_min p L f) ξ -
        (1 - p) * charCos3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ) =
      p * (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) -
           Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) ∧
    charSin3 (L + 1) (stepOp3V v_min p L f) ξ -
        (1 - p) * charSin3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ) =
      p * (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charCos3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) +
           Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
            charSin3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) := by
  let q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let U := resolventP3 q L f
  let ζ0 : ZMod (3 ^ (L + 1)) := (inv2Three (L + 1)) ^ v_min * ξ
  let ζ2 : ZMod (3 ^ (L + 1)) := (inv2Three (L + 1)) ^ (v_min + 2) * ξ
  let η0 : ZMod (3 ^ L) := projMod3 L ζ0
  let η2 : ZMod (3 ^ L) := projMod3 L ζ2
  have hη2_eq : η2 = inv2Three L ^ 2 * η0 := by
    dsimp only [η2, η0, ζ2, ζ0]
    have hpow : (inv2Three (L + 1)) ^ (v_min + 2) * ξ = (inv2Three (L + 1)) ^ 2 * ((inv2Three (L + 1)) ^ v_min * ξ) := by
      rw [pow_add (inv2Three (L + 1))]; ring
    rw [hpow, map_mul, map_pow, projMod3_inv2Three]
  have hang_diff : Real.cos (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ) -
        2 * Real.pi * (η2.val : ℝ) / (3 ^ L : ℝ)) =
      Real.cos (2 * Real.pi * (ζ2.val : ℝ) / (3 ^ (L + 1) : ℝ)) ∧
      Real.sin (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ) -
        2 * Real.pi * (η2.val : ℝ) / (3 ^ L : ℝ)) =
      Real.sin (2 * Real.pi * (ζ2.val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
    have h4ζ2 : (4 : ZMod (3 ^ (L + 1))) * ζ2 = ζ0 := by
      dsimp only [ζ2, ζ0]
      have h1 : (4 : ZMod (3 ^ (L + 1))) * ((inv2Three (L + 1)) ^ (v_min + 2) * ξ) =
          (2 * inv2Three (L + 1)) ^ 2 * ((inv2Three (L + 1)) ^ v_min * ξ) := by
        rw [pow_add (inv2Three (L + 1))]; ring
      rw [h1, two_mul_inv2Three, one_pow, one_mul]
    have hη2_val : η2.val = ζ2.val % 3 ^ L := by
      dsimp only [η2]; unfold projMod3
      conv_lhs => rw [← ZMod.natCast_zmod_val ζ2]
      rw [map_natCast, ZMod.val_natCast]
    have hmod : ((ζ0.val : ℕ) : ZMod (3 ^ (L + 1))) =
        ((ζ2.val + 3 * η2.val : ℕ) : ZMod (3 ^ (L + 1))) := by
      rw [ZMod.natCast_zmod_val]
      have hdm : ζ2.val = 3 ^ L * (ζ2.val / 3 ^ L) + η2.val := by
        rw [hη2_val]; exact (Nat.div_add_mod ζ2.val (3 ^ L)).symm
      have hnat : 4 * ζ2.val = 3 ^ (L + 1) * (ζ2.val / 3 ^ L) + (ζ2.val + 3 * η2.val) := by
        have h3 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
        have hstep1 : 4 * ζ2.val = ζ2.val + 3 * ζ2.val := by ring
        have hstep2 : 3 * ζ2.val = 3 * (3 ^ L * (ζ2.val / 3 ^ L) + η2.val) := by rw [← hdm]
        have hmul : 3 * (3 ^ L * (ζ2.val / 3 ^ L) + η2.val) =
            (3 * 3 ^ L) * (ζ2.val / 3 ^ L) + 3 * η2.val := by ring
        rw [hstep1, hstep2, hmul, ← h3]; ring
      calc ζ0 = 4 * ζ2 := h4ζ2.symm
        _ = ((4 * ζ2.val : ℕ) : ZMod (3 ^ (L + 1))) := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]; norm_num
        _ = ((ζ2.val + 3 * η2.val : ℕ) : ZMod (3 ^ (L + 1))) := by
            rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hcs := cos_sin_zmod3_eq (L + 1) ζ0.val (ζ2.val + 3 * η2.val) hmod
    have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
    have hsplit : 2 * Real.pi * ((ζ2.val + 3 * η2.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) -
          2 * Real.pi * (η2.val : ℝ) / (3 ^ L : ℝ) =
        2 * Real.pi * (ζ2.val : ℝ) / (3 ^ (L + 1) : ℝ) := by
      rw [pow_succ' (3 : ℝ) L]; push_cast; field_simp [h3ne]; ring
    have h1 := hcs.1; have h2 := hcs.2
    constructor
    · rw [Real.cos_sub, h1, h2, ← Real.cos_sub, hsplit]
    · rw [Real.sin_sub, h1, h2, ← Real.sin_sub, hsplit]
  have hU_cos : charCos3 L f η0 = charCos3 L U η0 - q ^ 2 * charCos3 L (fun x => U (t4Map3 L x)) η0 := by
    unfold charCos3
    have hpt : ∀ x : ZMod (3 ^ L),
        f x * Real.cos (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        U x * Real.cos (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) -
        q ^ 2 * (U (t4Map3 L x) * Real.cos (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) := fun x => by
      have hres := resolventP3_eq q hq0 hq1 L f x
      change U x - q ^ 2 * U (t4Map3 L x) = f x at hres
      linear_combination -(Real.cos (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) * hres
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hU_sin : charSin3 L f η0 = charSin3 L U η0 - q ^ 2 * charSin3 L (fun x => U (t4Map3 L x)) η0 := by
    unfold charSin3
    have hpt : ∀ x : ZMod (3 ^ L),
        f x * Real.sin (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) =
        U x * Real.sin (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ)) -
        q ^ 2 * (U (t4Map3 L x) * Real.sin (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) := fun x => by
      have hres := resolventP3_eq q hq0 hq1 L f x
      change U x - q ^ 2 * U (t4Map3 L x) = f x at hres
      linear_combination -(Real.sin (2 * Real.pi * ((η0.val * x.val : ℕ) : ℝ) / (3 ^ L : ℝ))) * hres
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have ht4 := char_t4Map3_eq L U η0
  rw [← hη2_eq] at ht4
  have h1 := char_liftEP3_eq v_min p L U ξ
  have h2 := char_liftEP3_eq v_min p L U (inv2Three (L + 1) * ξ)
  have hshift1 : (inv2Three (L + 1)) ^ v_min * (inv2Three (L + 1) * ξ) =
      (inv2Three (L + 1)) ^ (v_min + 1) * ξ := by rw [pow_succ (inv2Three (L + 1))]; ring
  have hshift2 : (inv2Three (L + 1)) ^ (v_min + 1) * (inv2Three (L + 1) * ξ) = ζ2 := by
    dsimp only [ζ2]; rw [pow_succ (inv2Three (L + 1)) (v_min + 1)]; ring
  rw [hshift1, hshift2] at h2
  have hcos_sub := Real.cos_sub (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ))
    (2 * Real.pi * (η2.val : ℝ) / (3 ^ L : ℝ))
  have hsin_sub := Real.sin_sub (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ))
    (2 * Real.pi * (η2.val : ℝ) / (3 ^ L : ℝ))
  rw [hang_diff.1] at hcos_sub; rw [hang_diff.2] at hsin_sub
  unfold stepOp3V
  change charCos3 (L + 1) (liftEP3 v_min p L U) ξ -
      (1 - p) * charCos3 (L + 1) (liftEP3 v_min p L U) (inv2Three (L + 1) * ξ) = _ ∧
    charSin3 (L + 1) (liftEP3 v_min p L U) ξ -
      (1 - p) * charSin3 (L + 1) (liftEP3 v_min p L U) (inv2Three (L + 1) * ξ) = _
  rw [h1.1, h2.1, h1.2, h2.2]
  change _ = p * (Real.cos (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ)) * charCos3 L f η0 -
      Real.sin (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ)) * charSin3 L f η0) ∧
    _ = p * (Real.sin (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ)) * charCos3 L f η0 +
      Real.cos (2 * Real.pi * (ζ0.val : ℝ) / (3 ^ (L + 1) : ℝ)) * charSin3 L f η0)
  rw [hU_cos, hU_sin, ht4.1, ht4.2]
  dsimp only [q]
  constructor
  · linear_combination
      -(p * (1 - p) ^ 2 * charCos3 L U η2) * hcos_sub +
       (p * (1 - p) ^ 2 * charSin3 L U η2) * hsin_sub
  · linear_combination
      -(p * (1 - p) ^ 2 * charCos3 L U η2) * hsin_sub -
       (p * (1 - p) ^ 2 * charSin3 L U η2) * hcos_sub

private lemma geom_sum_exact (q : ℝ) (M : ℕ) :
    (1 - q) * ∑ m ∈ Finset.range M, q ^ m = 1 - q ^ M := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma phi1Amp_le_one (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L M : ℕ) (ξ : ZMod (3 ^ (L + 1))) :
    phi1Cos v_min p L M ξ ≤ phi1Amp v_min p L M ξ ∧
    phi1Amp v_min p L M ξ ≤ 1 := by
  have h1 : phi1Cos v_min p L M ξ ≤ phi1Amp v_min p L M ξ := by
    unfold phi1Amp
    calc phi1Cos v_min p L M ξ ≤ |phi1Cos v_min p L M ξ| := le_abs_self _
      _ = Real.sqrt (phi1Cos v_min p L M ξ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (phi1Cos v_min p L M ξ ^ 2 + phi1Sin v_min p L M ξ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (phi1Sin v_min p L M ξ)])
  refine ⟨h1, ?_⟩
  unfold phi1Amp
  rw [Real.sqrt_le_one]
  let w : ℕ → ℝ := fun m => p * (1 - p) ^ m
  let θ : ℕ → ℝ := fun m => 2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)
  have hw_nn : ∀ m, 0 ≤ w m := fun m => mul_nonneg (le_of_lt hp0) (pow_nonneg (by linarith) m)
  have hcsq : phi1Cos v_min p L M ξ ^ 2 + phi1Sin v_min p L M ξ ^ 2 =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b * Real.cos (θ a - θ b) := by
    unfold phi1Cos phi1Sin
    have hc : (∑ a ∈ Finset.range M, w a * Real.cos (θ a)) ^ 2 =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b * (Real.cos (θ a) * Real.cos (θ b)) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
    have hs : (∑ a ∈ Finset.range M, w a * Real.sin (θ a)) ^ 2 =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b * (Real.sin (θ a) * Real.sin (θ b)) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
    change (∑ a ∈ Finset.range M, w a * Real.cos (θ a)) ^ 2 +
        (∑ a ∈ Finset.range M, w a * Real.sin (θ a)) ^ 2 = _
    rw [hc, hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Real.cos_sub]; ring
  rw [hcsq]
  have hle1 : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b * Real.cos (θ a - θ b) ≤
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b := by
    refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
    have hnn : 0 ≤ w a * w b := mul_nonneg (hw_nn a) (hw_nn b)
    have hcos := Real.cos_le_one (θ a - θ b)
    nlinarith
  have hsum_w : ∑ a ∈ Finset.range M, w a ≤ 1 := by
    dsimp only [w]; rw [← Finset.mul_sum]
    have hg := geom_sum_exact (1 - p) M
    have hp_eq : 1 - (1 - p) = p := by ring
    rw [hp_eq] at hg; rw [hg]
    have hqnn : 0 ≤ (1 - p) ^ M := pow_nonneg (by linarith) M
    linarith
  have hprod : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, w a * w b = (∑ a ∈ Finset.range M, w a) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.range M, w a := Finset.sum_nonneg (fun a _ => hw_nn a)
  rw [hprod] at hle1; nlinarith

/-- **Theorem 1.1 (`[MQ3A / MQ1]` Exact `1D` Closed Phase-Twisted Fourier Recursion, FORMAL
BARRIER `#60`, & Exact Cramér Large-Deviation Phase-Wall Separation `V ≥ 2` / `TRUE` vs `SHIFT`)**. -/
theorem exact_1d_phase_twisted_walk_formal_barrier_60_and_cramer_ld_separation :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))),
      charCos3 (L + 1) (stepOp3V v_min p L f) ξ -
          (1 - p) * charCos3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ) =
        p * (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charCos3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) -
             Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charSin3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ))) ∧
      charSin3 (L + 1) (stepOp3V v_min p L f) ξ -
          (1 - p) * charSin3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ) =
        p * (Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charCos3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) +
             Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charSin3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)))) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (ε : ℝ), 0 < ε →
      ∃ M0 L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ M : ℕ, M0 ≤ M →
        ∃ ξ ∈ unitSet3 (L + 1),
          1 - ε < phi1Cos v_min p L M ξ ∧
          phi1Cos v_min p L M ξ ≤ phi1Amp v_min p L M ξ ∧
          phi1Amp v_min p L M ξ ≤ 1) ∧
    ((∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ), (∀ i, 2 ≤ w i) → 3 ^ k < 2 ^ (∑ i : Fin k, w i)) ∧
     (∀ (p : ℝ), 0 < p → p < 1 → ∀ (ε : ℝ), 0 < ε →
        ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ cramerLDLam 2 p lam < ε) ∧
     (0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 ∧
        cramerLDLam 1 (1 / 2) ((2 : ℝ) ^ (-(1 / 4 : ℝ))) < 97 / 100) ∧
     (∀ (lam : ℝ), 0 < lam → lam ≤ 1 → 1 ≤ cramerLDLam 0 (1 / 2) lam)) := by
  refine ⟨char_stepOp3V_diff_eq, ?_, ?_, ?_, ?_, ?_⟩
  · -- FORMAL BARRIER #60: Zero-Phase Interior Triangle
    intro v_min p hp0 hp1 ε hε
    let q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    rcases exists_pow_lt_eps q hq0 hq1 (ε / 3) (by linarith) with ⟨M0, hM0_ge, hqM0⟩
    rcases exists_nat_gt (6 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ε) with ⟨B, hB⟩
    refine ⟨M0, max M0 (B + 1), fun L hL M hM => ?_⟩
    have hLM0 : M0 ≤ L := le_trans (le_max_left M0 _) hL
    have hLB : B + 1 ≤ L := le_trans (le_max_right M0 _) hL
    let ξ : ZMod (3 ^ (L + 1)) := (2 : ZMod (3 ^ (L + 1))) ^ (v_min + M0)
    have hξ_mem : ξ ∈ unitSet3 (L + 1) := two_pow_mem_unitSet3 (L + 1) (by omega) (v_min + M0)
    refine ⟨ξ, hξ_mem, ?_, phi1Amp_le_one v_min p hp0 hp1 L M ξ⟩
    have hsplit : phi1Cos v_min p L M ξ =
        ∑ m ∈ Finset.range M0, p * q ^ m *
          Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) +
        ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), p * q ^ m *
          Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
      unfold phi1Cos
      have hunion : Finset.range M = Finset.range M0 ∪ (Finset.range M).filter (fun m => M0 ≤ m) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range M0) ((Finset.range M).filter (fun m => M0 ≤ m)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_range, Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
    have htail_ge : - q ^ M0 ≤
        ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), p * q ^ m *
          Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
      have hle : ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), (-(p * q ^ m)) ≤
          ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), p * q ^ m *
            Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        have hnn : 0 ≤ p * q ^ m := mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m)
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ))
        nlinarith
      have htail_sum : ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), p * q ^ m = q ^ M0 - q ^ M := by
        have hunion : Finset.range M = Finset.range M0 ∪ (Finset.range M).filter (fun m => M0 ≤ m) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
        have hdisj : Disjoint (Finset.range M0) ((Finset.range M).filter (fun m => M0 ≤ m)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_range, Finset.mem_filter] at h1 h2; omega
        have hM_sum : ∑ m ∈ Finset.range M, p * q ^ m = 1 - q ^ M := by
          rw [← Finset.mul_sum]; have := geom_sum_exact q M; dsimp only [q] at this ⊢; linarith
        have hM0_sum : ∑ m ∈ Finset.range M0, p * q ^ m = 1 - q ^ M0 := by
          rw [← Finset.mul_sum]; have := geom_sum_exact q M0; dsimp only [q] at this ⊢; linarith
        have hsp : ∑ m ∈ Finset.range M, p * q ^ m =
            ∑ m ∈ Finset.range M0, p * q ^ m + ∑ m ∈ (Finset.range M).filter (fun m => M0 ≤ m), p * q ^ m := by
          conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj]
        linarith
      rw [Finset.sum_neg_distrib, htail_sum] at hle
      have hqM_nn : 0 ≤ q ^ M := pow_nonneg (le_of_lt hq0) M
      linarith
    have hhead_ge : (1 - q ^ M0) * (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ((3 : ℝ) ^ (L + 1)) ^ 2) ≤
        ∑ m ∈ Finset.range M0, p * q ^ m *
          Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
      have hpt : ∀ m ∈ Finset.range M0,
          p * q ^ m * (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ((3 : ℝ) ^ (L + 1)) ^ 2) ≤
          p * q ^ m * Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) := by
        intro m hm
        have hm_lt : m < M0 := Finset.mem_range.mp hm
        have hval : ((inv2Three (L + 1)) ^ (v_min + m) * ξ).val = 2 ^ (M0 - m) := by
          have heq : (inv2Three (L + 1)) ^ (v_min + m) * ξ = (2 : ZMod (3 ^ (L + 1))) ^ (M0 - m) := by
            dsimp only [ξ]
            rw [show v_min + M0 = (v_min + m) + (M0 - m) by omega,
              pow_add (2 : ZMod (3 ^ (L + 1))), ← mul_assoc, ← mul_pow,
              inv2Three_mul_two, one_pow, one_mul]
          have hcast : (2 : ZMod (3 ^ (L + 1))) ^ (M0 - m) = ((2 ^ (M0 - m) : ℕ) : ZMod (3 ^ (L + 1))) := by
            push_cast; rfl
          have hlt : 2 ^ (M0 - m) < 3 ^ (L + 1) := by
            have h1 : 2 ^ (M0 - m) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact lt_of_le_of_lt h1 (nat_pow_two_lt_three_pow (L + 1) (by omega))
          rw [heq, hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hval]
        have h2le : ((2 ^ (M0 - m) : ℕ) : ℝ) ≤ (2 : ℝ) ^ M0 := by
          have : 2 ^ (M0 - m) ≤ 2 ^ M0 := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast this
        have hcos := cos_ge_one_sub_sq_div_two (2 * Real.pi * ((2 ^ (M0 - m) : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
        have hsq_le : (2 * Real.pi * ((2 ^ (M0 - m) : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) ^ 2 / 2 ≤
            2 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ((3 : ℝ) ^ (L + 1)) ^ 2 := by
          have hnum : ((2 ^ (M0 - m) : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ M0) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (M0 - m))]
          have hden : 0 < ((3 : ℝ) ^ (L + 1)) ^ 2 := by positivity
          rw [div_pow, div_div, show (2 * Real.pi * ((2 ^ (M0 - m) : ℕ) : ℝ)) ^ 2 / (((3 : ℝ) ^ (L + 1)) ^ 2 * 2) =
            (2 * Real.pi ^ 2 * ((2 ^ (M0 - m) : ℕ) : ℝ) ^ 2) / ((3 : ℝ) ^ (L + 1)) ^ 2 by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (le_of_lt hden)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m))
      have hsum_le := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul] at hsum_le
      have hM0_sum : ∑ m ∈ Finset.range M0, p * q ^ m = 1 - q ^ M0 := by
        rw [← Finset.mul_sum]; have := geom_sum_exact q M0; dsimp only [q] at this ⊢; linarith
      rwa [hM0_sum] at hsum_le
    have herr_lt : 2 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ((3 : ℝ) ^ (L + 1)) ^ 2 < ε / 3 := by
      have hB_lt : (B : ℝ) < ((3 : ℝ) ^ (L + 1)) ^ 2 := by
        have hnat : ∀ n : ℕ, n < 3 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ k ih => rw [pow_succ' 3 k]; omega
        have h1 : B < 3 ^ (L + 1) := lt_of_lt_of_le (by omega) (le_of_lt (hnat (L + 1)))
        have h1R : (B : ℝ) < (3 : ℝ) ^ (L + 1) := by exact_mod_cast h1
        have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.one_le_pow (L + 1) 3 (by decide)
        nlinarith
      have hgt := lt_trans hB hB_lt
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((3 : ℝ) ^ (L + 1)) ^ 2)]
      linarith
    have hqM0_nn : 0 ≤ q ^ M0 := pow_nonneg (le_of_lt hq0) M0
    have hqM0_le1 : q ^ M0 ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
    have herr_nn : 0 ≤ 2 * Real.pi ^ 2 * ((2 : ℝ) ^ M0) ^ 2 / ((3 : ℝ) ^ (L + 1)) ^ 2 := by positivity
    rw [hsplit]
    nlinarith
  · -- V ≥ 2: 3 ^ k < 2 ^ (∑ w)
    intro k hk w hw
    have hsum : 2 * k ≤ ∑ i : Fin k, w i := by
      calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin k, w i := Finset.sum_le_sum (fun i _ => hw i)
    calc 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (∑ i : Fin k, w i) := Nat.pow_le_pow_right (by decide) hsum
  · -- V ≥ 2: inf cramerLDLam 2 p lam = 0
    intro p hp0 hp1 ε hε
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ratio : Real.log 3 / Real.log 2 < 5 / 3 := by
      rw [div_lt_iff₀ hlog2]
      have h27 : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
      have hl := Real.log_lt_log (by positivity) h27
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
    let δ := min (1 / 2 : ℝ) ((ε / 2) ^ 3)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_le_eps : δ ≤ (ε / 2) ^ 3 := min_le_right _ _
    refine ⟨δ, hδ0, hδ1, ?_⟩
    unfold cramerLDLam
    have hexp_combine : δ ^ (-(Real.log 3 / Real.log 2)) * (p * δ ^ 2 / (1 - (1 - p) * δ)) =
        δ ^ (2 - Real.log 3 / Real.log 2) * (p / (1 - (1 - p) * δ)) := by
      have h2 : δ ^ (2 : ℕ) = δ ^ (2 : ℝ) := (Real.rpow_natCast δ 2).symm
      rw [h2, mul_div_assoc', ← mul_assoc, mul_comm (δ ^ (-(Real.log 3 / Real.log 2))) p, mul_assoc,
        ← Real.rpow_add hδ0, show -(Real.log 3 / Real.log 2) + 2 = 2 - Real.log 3 / Real.log 2 by ring]
      ring
    rw [hexp_combine]
    have hpow_le : δ ^ (2 - Real.log 3 / Real.log 2) ≤ δ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 (le_of_lt hδ1) (by linarith)
    have hcub : δ ^ (1 / 3 : ℝ) ≤ ε / 2 := by
      have h1 : δ ^ (1 / 3 : ℝ) ≤ ((ε / 2) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hδ0) hδ_le_eps (by norm_num)
      have h2 : ((ε / 2) ^ 3) ^ (1 / 3 : ℝ) = ε / 2 := by
        rw [← Real.rpow_natCast (ε / 2) 3, ← Real.rpow_mul (by positivity : 0 ≤ ε / 2)]
        norm_num
      linarith
    have hfrac_le : p / (1 - (1 - p) * δ) ≤ 1 := by
      have hden : 0 < 1 - (1 - p) * δ := by nlinarith
      rw [div_le_one hden]; nlinarith
    have hnn : 0 ≤ δ ^ (2 - Real.log 3 / Real.log 2) := Real.rpow_nonneg (le_of_lt hδ0) _
    have hmul : δ ^ (2 - Real.log 3 / Real.log 2) * (p / (1 - (1 - p) * δ)) ≤
        δ ^ (2 - Real.log 3 / Real.log 2) * 1 := mul_le_mul_of_nonneg_left hfrac_le hnn
    linarith
  · -- TRUE (v_min = 1, p = 1/2): explicit lam = 2^(-1/4) certifies cramerLDLam < 97 / 100
    let lam : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hlam0 : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
    have hlam1 : lam < 1 := by
      dsimp only [lam]
      calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 1 := Real.rpow_zero 2
    refine ⟨hlam0, hlam1, ?_⟩
    unfold cramerLDLam
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hpow3 : lam ^ (-(Real.log 3 / Real.log 2)) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [lam]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -(1 / 4 : ℝ) * -(Real.log 3 / Real.log 2) = Real.log 3 / Real.log 2 * (1 / 4) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h23 : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2_ne, Real.exp_log (by norm_num)]
      rw [h23]
    rw [hpow3, pow_one]
    let u : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
    have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
    have hu_inv : lam = u⁻¹ := by dsimp only [lam, u]; rw [Real.rpow_neg (by norm_num)]
    have hu_gt : (118 / 100 : ℝ) < u := by
      have h4 : ((118 / 100 : ℝ) ^ (4 : ℕ)) < u ^ (4 : ℕ) := by
        have hu4 : u ^ (4 : ℕ) = 2 := by
          dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [hu4]; norm_num
      by_contra hle
      have hle' : u ≤ 118 / 100 := le_of_not_gt hle
      have : u ^ 4 ≤ (118 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hu0) hle' 4
      linarith
    have hfrac : (1 / 2 : ℝ) * lam / (1 - (1 - 1 / 2) * lam) = (2 * u - 1)⁻¹ := by
      rw [hu_inv]
      have hune : u ≠ 0 := ne_of_gt hu0
      have hdne : 2 * u - 1 ≠ 0 := by linarith
      have h1 : 1 - (1 - (1 / 2 : ℝ)) * u⁻¹ = (2 * u - 1) / (2 * u) := by
        field_simp [hune]; ring
      rw [h1]; field_simp [hune, hdne]
    rw [hfrac]
    have h2u_pos : 0 < 2 * u - 1 := by linarith
    rw [← div_eq_mul_inv, div_lt_iff₀ h2u_pos]
    have h3_lt : (3 : ℝ) ^ (1 / 4 : ℝ) < (97 / 100 : ℝ) * (2 * u - 1) := by
      have h4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < ((97 / 100 : ℝ) * (2 * u - 1)) ^ (4 : ℕ) := by
        have h34 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        rw [h34]
        have hbase : (136 / 100 : ℝ) < 2 * u - 1 := by linarith
        have hmul_gt : (97 / 100 : ℝ) * (136 / 100 : ℝ) < (97 / 100 : ℝ) * (2 * u - 1) := by linarith
        have hpow_gt : ((97 / 100 : ℝ) * (136 / 100 : ℝ)) ^ 4 < ((97 / 100 : ℝ) * (2 * u - 1)) ^ 4 :=
          pow_lt_pow_left₀ hmul_gt (by norm_num) (by decide)
        have hnum : (3 : ℝ) < ((97 / 100 : ℝ) * (136 / 100 : ℝ)) ^ 4 := by norm_num
        linarith
      by_contra hle
      have hle' : (97 / 100 : ℝ) * (2 * u - 1) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := le_of_not_gt hle
      have : ((97 / 100 : ℝ) * (2 * u - 1)) ^ 4 ≤ ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hle' 4
      linarith
    exact h3_lt
  · -- SHIFT (v_min = 0, p = 1/2): ∀ lam ∈ (0, 1], 1 ≤ cramerLDLam 0 (1/2) lam
    intro lam hlam0 hlam1
    unfold cramerLDLam
    rw [pow_zero, mul_one]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : 1 ≤ Real.log 3 / Real.log 2 := by
      rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) (by norm_num)
    have hpow_ge : lam ^ (-1 : ℝ) ≤ lam ^ (-(Real.log 3 / Real.log 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by linarith)
    rw [Real.rpow_neg_one] at hpow_ge
    have hden : 0 < 1 - (1 - 1 / 2 : ℝ) * lam := by linarith
    have hfrac_pos : 0 < (1 / 2 : ℝ) / (1 - (1 - 1 / 2 : ℝ) * lam) := div_pos (by norm_num) hden
    have hstep : lam⁻¹ * ((1 / 2 : ℝ) / (1 - (1 - 1 / 2 : ℝ) * lam)) ≤
        lam ^ (-(Real.log 3 / Real.log 2)) * ((1 / 2 : ℝ) / (1 - (1 - 1 / 2 : ℝ) * lam)) :=
      mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hfrac_pos)
    have hge1 : 1 ≤ lam⁻¹ * ((1 / 2 : ℝ) / (1 - (1 - 1 / 2 : ℝ) * lam)) := by
      have hlne : lam ≠ 0 := ne_of_gt hlam0
      have hdne : 1 - (1 - 1 / 2 : ℝ) * lam ≠ 0 := ne_of_gt hden
      rw [show lam⁻¹ * ((1 / 2 : ℝ) / (1 - (1 - 1 / 2 : ℝ) * lam)) =
          1 / (lam * (2 - lam)) by field_simp [hlne, hdne]; ring]
      rw [one_le_div (by nlinarith)]
      nlinarith [sq_nonneg (1 - lam)]
    linarith



/-!
## Section 2: `[MR3A]` Rigorous `2`-Step Phase-Grouped Kernel `P_2` &
## FORMAL BARRIER `#61` (`3`-Case Wrap-Back Lyapunov Obstruction on `U_3(L)`)
-/

/-- Pure-`ℝ` `2`-step phase-grouped inner amplitude
`|∑_{m = 0}^s e^{2 π i (2^{-(v_min + m)} ξ mod 3^{L+2}) / 3^{L+2}}|` (`[MR3A]`). -/
noncomputable def phaseGroupAmp (v_min L : ℕ) (ξ : ZMod (3 ^ (L + 2))) (s : ℕ) : ℝ :=
  Real.sqrt
    ((∑ m ∈ Finset.range (s + 1),
        Real.cos (2 * Real.pi * (((inv2Three (L + 2)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 2) : ℝ))) ^ 2 +
     (∑ m ∈ Finset.range (s + 1),
        Real.sin (2 * Real.pi * (((inv2Three (L + 2)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 2) : ℝ))) ^ 2)

/-- Rigorous non-negative `2`-step phase-grouped kernel entry `A_2(ξ, s) = p^2 (1 - p)^s |∑ e^{...}|`. -/
noncomputable def p2Weight (v_min : ℕ) (p : ℝ) (L : ℕ) (ξ : ZMod (3 ^ (L + 2))) (s : ℕ) : ℝ :=
  p ^ 2 * (1 - p) ^ s * phaseGroupAmp v_min L ξ s

/-- Exact `S`-term truncated `2`-step phase-grouped operator `(P_2 x)(ξ)` (`L → L + 2`). -/
noncomputable def opP2 (v_min : ℕ) (p : ℝ) (L S : ℕ) (x : ZMod (3 ^ L) → ℝ)
    (ξ : ZMod (3 ^ (L + 2))) : ℝ :=
  ∑ s ∈ Finset.range S,
    p2Weight v_min p L ξ s * x (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * ξ))

private lemma phaseGroupAmp_bounds (v_min L : ℕ) (ξ : ZMod (3 ^ (L + 2))) (s : ℕ) :
    0 ≤ phaseGroupAmp v_min L ξ s ∧
    (∑ m ∈ Finset.range (s + 1),
      Real.cos (2 * Real.pi * (((inv2Three (L + 2)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 2) : ℝ))) ≤
      phaseGroupAmp v_min L ξ s ∧
    phaseGroupAmp v_min L ξ s ≤ ((s + 1 : ℕ) : ℝ) := by
  let θ : ℕ → ℝ := fun m =>
    2 * Real.pi * (((inv2Three (L + 2)) ^ (v_min + m) * ξ).val : ℝ) / (3 ^ (L + 2) : ℝ)
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · unfold phaseGroupAmp
    calc ∑ m ∈ Finset.range (s + 1), Real.cos (θ m)
        ≤ |∑ m ∈ Finset.range (s + 1), Real.cos (θ m)| := le_abs_self _
      _ = Real.sqrt ((∑ m ∈ Finset.range (s + 1), Real.cos (θ m)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ m ∈ Finset.range (s + 1), Real.cos (θ m)) ^ 2 +
            (∑ m ∈ Finset.range (s + 1), Real.sin (θ m)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (∑ m ∈ Finset.range (s + 1), Real.sin (θ m))])
  · unfold phaseGroupAmp
    have hnn : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_le_left hnn]
    have hcsq : (∑ a ∈ Finset.range (s + 1), Real.cos (θ a)) ^ 2 +
          (∑ a ∈ Finset.range (s + 1), Real.sin (θ a)) ^ 2 =
        ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1), Real.cos (θ a - θ b) := by
      have hc : (∑ a ∈ Finset.range (s + 1), Real.cos (θ a)) ^ 2 =
          ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1), Real.cos (θ a) * Real.cos (θ b) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
      have hs : (∑ a ∈ Finset.range (s + 1), Real.sin (θ a)) ^ 2 =
          ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1), Real.sin (θ a) * Real.sin (θ b) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
      rw [hc, hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => by rw [Real.cos_sub])
    rw [hcsq]
    calc ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1), Real.cos (θ a - θ b)
        ≤ ∑ _a ∈ Finset.range (s + 1), ∑ _b ∈ Finset.range (s + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => Real.cos_le_one _))
      _ = ((s + 1 : ℕ) : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring

private lemma phaseGroupAmp_zero (v_min L : ℕ) (ξ : ZMod (3 ^ (L + 2))) :
    phaseGroupAmp v_min L ξ 0 = 1 := by
  unfold phaseGroupAmp
  rw [Finset.sum_range_one, Finset.sum_range_one, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

private lemma p2_binom_sum_exact (p : ℝ) (S : ℕ) :
    ∑ s ∈ Finset.range S, p ^ 2 * (1 - p) ^ s * ((s + 1 : ℕ) : ℝ) =
      1 - (1 - p) ^ S * (1 + (S : ℝ) * p) := by
  induction S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; rw [pow_succ' (1 - p) k]; ring

private lemma p2_substochastic (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L S : ℕ) (ξ : ZMod (3 ^ (L + 2))) :
    (∀ s, 0 ≤ p2Weight v_min p L ξ s) ∧
    ∑ s ∈ Finset.range S, p2Weight v_min p L ξ s ≤ 1 := by
  have hnn : ∀ s, 0 ≤ p2Weight v_min p L ξ s := fun s => by
    unfold p2Weight
    exact mul_nonneg (mul_nonneg (sq_nonneg p) (pow_nonneg (by linarith) s))
      (phaseGroupAmp_bounds v_min L ξ s).1
  refine ⟨hnn, ?_⟩
  have hle : ∑ s ∈ Finset.range S, p2Weight v_min p L ξ s ≤
      ∑ s ∈ Finset.range S, p ^ 2 * (1 - p) ^ s * ((s + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum (fun s _ => ?_)
    unfold p2Weight
    exact mul_le_mul_of_nonneg_left (phaseGroupAmp_bounds v_min L ξ s).2.2
      (mul_nonneg (sq_nonneg p) (pow_nonneg (by linarith) s))
  rw [p2_binom_sum_exact] at hle
  have htail_nn : 0 ≤ (1 - p) ^ S * (1 + (S : ℝ) * p) :=
    mul_nonneg (pow_nonneg (by linarith) S) (by positivity)
  linarith

private lemma exists_p2_tail_lt_eps (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S0 : ℕ, 1 ≤ S0 ∧ (1 - p) ^ S0 * (1 + (S0 : ℝ) * p) < δ := by
  let q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hc0 : 0 < q⁻¹ - 1 := by
    have : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1; linarith
  -- Elementary quadratic binomial lower bound: ∀ n ≥ 2, (n * (n - 1) / 2) * c^2 ≤ (1 + c)^n
  have hquad : ∀ (c : ℝ), 0 ≤ c → ∀ n : ℕ,
      1 + (n : ℝ) * c + ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2 ≤ (1 + c) ^ n := by
    intro c hc n; induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : (1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2) * (1 + c) ≤
          (1 + c) ^ k * (1 + c) := mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 + ((k + 1 : ℕ) : ℝ) * c + (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * c ^ 2 ≤
          (1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2) * (1 + c) := by
        push_cast
        have hcubic : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 3 := by
          cases k with
          | zero => simp
          | succ m =>
            have h1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
            rw [h1]; positivity
        linarith
      exact le_trans h2 h1
  rcases exists_nat_gt (4 / (δ * (q⁻¹ - 1) ^ 2)) with ⟨N, hN⟩
  refine ⟨N + 2, by omega, ?_⟩
  have hS_ge2 : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hqb := hquad (q⁻¹ - 1) (le_of_lt hc0) (N + 2)
  have h1c : 1 + (q⁻¹ - 1) = q⁻¹ := by ring
  rw [h1c, inv_pow] at hqb
  have hqS_pos : 0 < q ^ (N + 2) := pow_pos hq0 (N + 2)
  have hden_gt : (1 + ((N + 2 : ℕ) : ℝ) * p) / δ < (q ^ (N + 2))⁻¹ := by
    have h1 : 1 + ((N + 2 : ℕ) : ℝ) * p ≤ 2 * ((N + 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2 : (4 / (δ * (q⁻¹ - 1) ^ 2)) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : 4 / δ < ((N + 1 : ℕ) : ℝ) * (q⁻¹ - 1) ^ 2 := by
      have := (div_lt_iff₀ (mul_pos hδ (sq_pos_of_pos hc0))).mp h2
      rw [div_lt_iff₀ hδ]; linarith
    have h4 : 2 * ((N + 2 : ℕ) : ℝ) / δ <
        (((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) / 2) * (q⁻¹ - 1) ^ 2 := by
      have heq : (((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) / 2) * (q⁻¹ - 1) ^ 2 =
          ((N + 2 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * (q⁻¹ - 1) ^ 2) / 2 := by push_cast; ring
      rw [heq]
      have hposS : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left h3 hposS
      have hl : ((N + 2 : ℕ) : ℝ) * (4 / δ) / 2 = 2 * ((N + 2 : ℕ) : ℝ) / δ := by ring
      linarith
    have h5 : (1 + ((N + 2 : ℕ) : ℝ) * p) / δ ≤ 2 * ((N + 2 : ℕ) : ℝ) / δ :=
      div_le_div_of_nonneg_right h1 (le_of_lt hδ)
    have hpos_lin : 0 < 1 + ((N + 2 : ℕ) : ℝ) * (q⁻¹ - 1) := by positivity
    linarith
  have hmul := mul_lt_mul_of_pos_left hden_gt hqS_pos
  rw [mul_inv_cancel₀ (ne_of_gt hqS_pos)] at hmul
  have hmul2 := mul_lt_mul_of_pos_right hmul hδ
  have hsimp : q ^ (N + 2) * ((1 + ((N + 2 : ℕ) : ℝ) * p) / δ) * δ =
      q ^ (N + 2) * (1 + ((N + 2 : ℕ) : ℝ) * p) := by field_simp [ne_of_gt hδ]
  dsimp only [q] at hsimp hmul2 ⊢; linarith

/-- Shared interior zero-phase lower bound on `p2Weight` along `{2^k : v_min + s ≤ k ≤ K}`. -/
private lemma p2Weight_interior_lower (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L K k s : ℕ) (hKL : K ≤ L + 1) (hk_lo : v_min + s ≤ k) (hk_hi : k ≤ K) :
    p ^ 2 * (1 - p) ^ s * ((s + 1 : ℕ) : ℝ) *
      (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) ≤
    p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s := by
  unfold p2Weight
  have hcoeff_nn : 0 ≤ p ^ 2 * (1 - p) ^ s := mul_nonneg (sq_nonneg p) (pow_nonneg (by linarith) s)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hcoeff_nn
  refine le_trans ?_ (phaseGroupAmp_bounds v_min L ((2 : ZMod (3 ^ (L + 2))) ^ k) s).2.1
  have hpt : ∀ m ∈ Finset.range (s + 1),
      1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 ≤
      Real.cos (2 * Real.pi * (((inv2Three (L + 2)) ^ (v_min + m) * (2 : ZMod (3 ^ (L + 2))) ^ k).val : ℝ) /
        (3 ^ (L + 2) : ℝ)) := by
    intro m hm
    have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hval : ((inv2Three (L + 2)) ^ (v_min + m) * (2 : ZMod (3 ^ (L + 2))) ^ k).val = 2 ^ (k - (v_min + m)) := by
      have heq : (inv2Three (L + 2)) ^ (v_min + m) * (2 : ZMod (3 ^ (L + 2))) ^ k =
          (2 : ZMod (3 ^ (L + 2))) ^ (k - (v_min + m)) := by
        conv_lhs => rw [show k = (v_min + m) + (k - (v_min + m)) by omega]
        rw [pow_add (2 : ZMod (3 ^ (L + 2))), ← mul_assoc, ← mul_pow, inv2Three_mul_two, one_pow, one_mul]
      have hcast : (2 : ZMod (3 ^ (L + 2))) ^ (k - (v_min + m)) =
          ((2 ^ (k - (v_min + m)) : ℕ) : ZMod (3 ^ (L + 2))) := by push_cast; rfl
      have hlt : 2 ^ (k - (v_min + m)) < 3 ^ (L + 2) := by
        have h1 : 2 ^ (k - (v_min + m)) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt h1 (nat_pow_two_lt_three_pow (L + 2) (by omega))
      rw [heq, hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]
    have h2le : ((2 ^ (k - (v_min + m)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
      have : 2 ^ (k - (v_min + m)) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hcos := cos_ge_one_sub_sq_div_two (2 * Real.pi * ((2 ^ (k - (v_min + m)) : ℕ) : ℝ) / (3 ^ (L + 2) : ℝ))
    have hsq_le : (2 * Real.pi * ((2 ^ (k - (v_min + m)) : ℕ) : ℝ) / (3 ^ (L + 2) : ℝ)) ^ 2 / 2 ≤
        2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 := by
      have hnum : ((2 ^ (k - (v_min + m)) : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (k - (v_min + m)))]
      have hden : 0 < ((3 : ℝ) ^ (L + 2)) ^ 2 := by positivity
      rw [div_pow, div_div, show (2 * Real.pi * ((2 ^ (k - (v_min + m)) : ℕ) : ℝ)) ^ 2 / (((3 : ℝ) ^ (L + 2)) ^ 2 * 2) =
        (2 * Real.pi ^ 2 * ((2 ^ (k - (v_min + m)) : ℕ) : ℝ) ^ 2) / ((3 : ℝ) ^ (L + 2)) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (le_of_lt hden)
    linarith
  have hsum := Finset.sum_le_sum hpt
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

private lemma exists_pigeonhole_ratio_ge (C : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (a : ℕ → ℝ) (ha_lo : ∀ i, i ≤ t → 1 ≤ a i) (ha_hi : ∀ i, i ≤ t → a i ≤ C)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : C * ρ ^ t < 1) :
    ∃ i < t, ρ * a (i + 1) ≤ a i := by
  by_contra h
  have hall : ∀ i < t, a i < ρ * a (i + 1) := fun i hi => by
    by_contra hge; exact h ⟨i, hi, le_of_not_gt hge⟩
  have hchain : ∀ j ≤ t, a 0 ≤ ρ ^ j * a j := fun j hj => by
    induction j with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < t := by omega
      have hstep := ih (by omega)
      have h1 := hall m hm_lt
      have h2 : ρ ^ m * a m ≤ ρ ^ m * (ρ * a (m + 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt h1) (pow_nonneg (le_of_lt hρ0) m)
      have h3 : ρ ^ m * (ρ * a (m + 1)) = ρ ^ (m + 1) * a (m + 1) := by rw [pow_succ]; ring
      linarith
  have ht_le := hchain t (le_refl t)
  have ha0 : 1 ≤ a 0 := ha_lo 0 (by omega)
  have hat : a t ≤ C := ha_hi t (le_refl t)
  have hmul : ρ ^ t * a t ≤ ρ ^ t * C := mul_le_mul_of_nonneg_left hat (pow_nonneg (le_of_lt hρ0) t)
  linarith

/-- **Theorem 2.1 (`[MR3A]` Rigorous `2`-Step Phase-Grouped Kernel `P_2` & FORMAL BARRIER `#61` —
Exact `3`-Case Wrap-Back Lyapunov Obstruction on `U_3(L)`)**:
1. **Exact Sub-Stochasticity (`∀ v_min, p ∈ (0, 1), L, S, ξ`)**:
   `0 ≤ p2Weight v_min p L ξ s` AND `∑ s ∈ Finset.range S, p2Weight v_min p L ξ s ≤ 1`;
2. **Case (A) Left-Decreasing Wrap-Back (`r = 0`)**:
   For EVERY `L ≥ 1`, `inv2Three (L + 2) * 1 = (2 : ZMod (3 ^ (L + 2))) ^ (2 * 3 ^ (L + 1) - 1)`
   wraps directly from `r = 0` to the top of `U_3(L + 2)`;
3. **Case (B) Bounded Right-Increasing Flattening (`1 ≤ Ψ ≤ C`)**:
   For EVERY `v_min : ℕ, p ∈ (0, 1), C ≥ 1, ε > 0`, `∃ S0 L0 : ℕ, ∀ L ≥ L0, ∀ S ≥ S0`,
   for EVERY non-negative `Ψ : ZMod (3 ^ L) → ℝ` satisfying `1 ≤ Ψ (2^k) ≤ C` and non-decreasing along `k ≤ L`:
   `∃ k ≤ L, 1 - ε < opP2 v_min p L S Ψ ((2 : ZMod (3 ^ (L + 2))) ^ k) / Ψ ((2 : ZMod (3 ^ L)) ^ k)`;
4. **Case (C) Unbounded Right-Wall Wrap-Back (`ξ_L = 3^L + 2^{L + 1 + 2 v_min}`)**:
   For EVERY `v_min : ℕ, p ∈ (0, 1), L ≥ 4 * v_min + 1, S ≥ 1`, and EVERY non-negative `Ψ : ZMod (3 ^ L) → ℝ`:
   `ξ_L := ((3 ^ L + 2 ^ (L + 1 + 2 * v_min) : ℕ) : ZMod (3 ^ (L + 2)))` belongs to `unitSet3 (L + 2)`,
   has ODD residue `ξ_L.val % 2 = 1`, maps under `2`-step preimage to `proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min) * ξ_L) = (2 : ZMod (3 ^ L)) ^ (L + 1)`,
   AND satisfies **`p ^ 2 * Ψ ((2 : ZMod (3 ^ L)) ^ (L + 1)) ≤ opP2 v_min p L S Ψ ξ_L`** — PLUS concrete
   `[MR3A]` verification `3 ^ 5 + 2 ^ 8 = 499` and `proj2Mod3 5 ((inv2Three 7) ^ 2 * 499) = (2 : ZMod (3 ^ 5)) ^ 6`! -/
theorem two_step_phase_grouped_kernel_p2_and_formal_barrier_61 :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L S : ℕ) (ξ : ZMod (3 ^ (L + 2))),
      (∀ s, 0 ≤ p2Weight v_min p L ξ s) ∧ ∑ s ∈ Finset.range S, p2Weight v_min p L ξ s ≤ 1) ∧
    (∀ (L : ℕ), 1 ≤ L →
      inv2Three (L + 2) * (1 : ZMod (3 ^ (L + 2))) =
        (2 : ZMod (3 ^ (L + 2))) ^ (2 * 3 ^ (L + 1) - 1)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (C : ℝ), 1 ≤ C → ∀ (ε : ℝ), 0 < ε →
      ∃ S0 L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ S : ℕ, S0 ≤ S →
        ∀ (Ψ : ZMod (3 ^ L) → ℝ), (∀ η, 0 ≤ Ψ η) →
          (∀ k ≤ L, 1 ≤ Ψ ((2 : ZMod (3 ^ L)) ^ k) ∧ Ψ ((2 : ZMod (3 ^ L)) ^ k) ≤ C) →
          (∀ k1 k2, k1 ≤ k2 → k2 ≤ L → Ψ ((2 : ZMod (3 ^ L)) ^ k1) ≤ Ψ ((2 : ZMod (3 ^ L)) ^ k2)) →
          ∃ k : ℕ, k ≤ L ∧
            1 - ε < opP2 v_min p L S Ψ ((2 : ZMod (3 ^ (L + 2))) ^ k) / Ψ ((2 : ZMod (3 ^ L)) ^ k)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ), 4 * v_min + 1 ≤ L → ∀ (S : ℕ), 1 ≤ S →
      ∀ (Ψ : ZMod (3 ^ L) → ℝ), (∀ η, 0 ≤ Ψ η) →
        let ξL : ZMod (3 ^ (L + 2)) := ((3 ^ L + 2 ^ (L + 1 + 2 * v_min) : ℕ) : ZMod (3 ^ (L + 2)))
        ξL ∈ unitSet3 (L + 2) ∧
        ξL.val % 2 = 1 ∧
        proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min) * ξL) = (2 : ZMod (3 ^ L)) ^ (L + 1) ∧
        p ^ 2 * Ψ ((2 : ZMod (3 ^ L)) ^ (L + 1)) ≤ opP2 v_min p L S Ψ ξL) ∧
    (3 ^ 5 + 2 ^ 8 = 499 ∧
      proj2Mod3 5 ((inv2Three 7) ^ 2 * (499 : ZMod (3 ^ 7))) = (2 : ZMod (3 ^ 5)) ^ 6) := by
  refine ⟨p2_substochastic, ?_, ?_, ?_, ?_⟩
  · -- Case (A): Left-Decreasing Wrap-Back at r = 0
    intro L hL
    rw [mul_one]
    apply (isUnit_two_zmod3 (L + 2)).mul_left_cancel
    rw [two_mul_inv2Three, ← pow_succ']
    have hpos : 1 ≤ 2 * 3 ^ (L + 1) := by have := pow_pos (by decide : 0 < 3) (L + 1); omega
    rw [Nat.sub_add_cancel hpos]
    have hord := two_pow_order_three_pow (L + 2) (by omega)
    rw [show L + 2 - 1 = L + 1 by omega] at hord
    exact hord.symm
  · -- Case (B): Bounded Right-Increasing Flattening (1 ≤ Ψ ≤ C)
    intro v_min p hp0 hp1 C hC ε hε
    let δ := min (ε / 4) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    rcases exists_p2_tail_lt_eps p hp0 hp1 δ hδ0 with ⟨S0, hS0_ge, htail⟩
    rcases exists_pow_lt_eps (1 - δ) (by linarith) (by linarith) (1 / C) (by positivity) with ⟨t, ht_ge, ht_pow⟩
    let step := S0 + 2 * v_min
    let K := t * step
    rcases exists_nat_gt (2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / δ) with ⟨B, hB⟩
    refine ⟨S0, max K (B + 1), fun L hL S hS Ψ hΨ_nn hΨ_bd hΨ_mono => ?_⟩
    have hKL : K ≤ L := le_trans (le_max_left K _) hL
    have hLB : B + 1 ≤ L := le_trans (le_max_right K _) hL
    have hCpow : C * (1 - δ) ^ t < 1 := by
      have h1 := mul_lt_mul_of_pos_left ht_pow (by linarith : 0 < C)
      rwa [mul_one_div_cancel (by linarith : C ≠ 0)] at h1
    rcases exists_pigeonhole_ratio_ge C t ht_ge (fun i => Ψ ((2 : ZMod (3 ^ L)) ^ (i * step)))
      (fun i hi => (hΨ_bd (i * step) (le_trans (Nat.mul_le_mul_right step hi) hKL)).1)
      (fun i hi => (hΨ_bd (i * step) (le_trans (Nat.mul_le_mul_right step hi) hKL)).2)
      (1 - δ) (by linarith) hCpow with ⟨i, hi_lt, hratio⟩
    let k := (i + 1) * step
    have hk_le_K : k ≤ K := Nat.mul_le_mul_right step (by omega)
    have hk_le_L : k ≤ L := le_trans hk_le_K hKL
    refine ⟨k, hk_le_L, ?_⟩
    have hΨk_pos : 0 < Ψ ((2 : ZMod (3 ^ L)) ^ k) := by linarith [(hΨ_bd k hk_le_L).1]
    rw [lt_div_iff₀ hΨk_pos]
    -- Restrict opP2 sum from range S to range S0 (all terms ≥ 0)
    have hsub : Finset.range S0 ⊆ Finset.range S := Finset.range_mono hS
    have hop_ge : ∑ s ∈ Finset.range S0,
          p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s *
            Ψ (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k)) ≤
        opP2 v_min p L S Ψ ((2 : ZMod (3 ^ (L + 2))) ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ =>
        mul_nonneg ((p2_substochastic v_min p hp0 hp1 L S _).1 s) (hΨ_nn _))
    -- For every s < S0, proj2Mod3 L (inv2^(2*v_min+s) * 2^k) = 2^(k - (2*v_min+s)) with Ψ ≥ (1 - δ) Ψ(2^k)
    have hterm_ge : ∀ s ∈ Finset.range S0,
        (p ^ 2 * (1 - p) ^ s * ((s + 1 : ℕ) : ℝ)) *
          ((1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) *
            ((1 - δ) * Ψ ((2 : ZMod (3 ^ L)) ^ k))) ≤
        p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s *
          Ψ (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k)) := by
      intro s hs
      have hs_lt : s < S0 := Finset.mem_range.mp hs
      have hstep_le : 2 * v_min + s ≤ step := by dsimp only [step]; omega
      have hge_i : i * step ≤ k - (2 * v_min + s) := by
        dsimp only [k]; rw [Nat.succ_mul]; omega
      have hpre_eq : proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k) =
          (2 : ZMod (3 ^ L)) ^ (k - (2 * v_min + s)) := by
        have hk_split : k = (2 * v_min + s) + (k - (2 * v_min + s)) := by
          have hk_ge_step : step ≤ k := by dsimp only [k]; rw [Nat.succ_mul]; omega
          omega
        have h1 : (inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k =
            (2 : ZMod (3 ^ (L + 2))) ^ (k - (2 * v_min + s)) := by
          conv_lhs => rw [hk_split]
          rw [pow_add (2 : ZMod (3 ^ (L + 2))), ← mul_assoc, ← mul_pow, inv2Three_mul_two, one_pow, one_mul]
        rw [h1, map_pow]; congr 1; exact map_ofNat (proj2Mod3 L) 2
      rw [hpre_eq]
      have hΨ_ge : (1 - δ) * Ψ ((2 : ZMod (3 ^ L)) ^ k) ≤ Ψ ((2 : ZMod (3 ^ L)) ^ (k - (2 * v_min + s))) :=
        le_trans hratio (hΨ_mono (i * step) (k - (2 * v_min + s)) hge_i (by omega))
      have hw_ge := p2Weight_interior_lower v_min p hp0 hp1 L K k s (by omega) (by dsimp only [k]; rw [Nat.succ_mul]; dsimp only [step]; omega) hk_le_K
      have hΨ_nn' : 0 ≤ (1 - δ) * Ψ ((2 : ZMod (3 ^ L)) ^ k) := mul_nonneg (by linarith) (le_of_lt hΨk_pos)
      have hw_nn' : 0 ≤ p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s := (p2_substochastic v_min p hp0 hp1 L S _).1 s
      have h1 := mul_le_mul_of_nonneg_left hΨ_ge hw_nn'
      have h2 := mul_le_mul_of_nonneg_right hw_ge hΨ_nn'
      linarith
    have hsum_ge := Finset.sum_le_sum hterm_ge
    rw [← Finset.sum_mul, p2_binom_sum_exact] at hsum_ge
    have herr_lt : 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 < δ := by
      have hB_lt : (B : ℝ) < ((3 : ℝ) ^ (L + 2)) ^ 2 := by
        have hnat : ∀ n : ℕ, n < 3 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ m ih => rw [pow_succ' 3 m]; omega
        have h1 : B < 3 ^ (L + 2) := lt_of_lt_of_le (by omega) (le_of_lt (hnat (L + 2)))
        have h1R : (B : ℝ) < (3 : ℝ) ^ (L + 2) := by exact_mod_cast h1
        have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (L + 2) := by exact_mod_cast Nat.one_le_pow (L + 2) 3 (by decide)
        nlinarith
      have hgt := lt_trans hB hB_lt
      have hmul := (div_lt_iff₀ hδ0).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((3 : ℝ) ^ (L + 2)) ^ 2)]
      linarith
    -- Product of three factors > (1 - δ)^3 ≥ 1 - 3 δ > 1 - ε!
    have hf1 : 1 - δ < 1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p) := by linarith
    have hf2 : 1 - δ < 1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 := by linarith
    have hprod1 : (1 - δ) ^ 2 < (1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p)) *
        (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) := by
      nlinarith
    have hprod2 : (1 - δ) ^ 3 < (1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p)) *
        ((1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) * (1 - δ)) := by
      nlinarith
    have hcube : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      have : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
      nlinarith [sq_nonneg δ]
    have hfin : (1 - ε) * Ψ ((2 : ZMod (3 ^ L)) ^ k) <
        (1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p)) *
          ((1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) *
            ((1 - δ) * Ψ ((2 : ZMod (3 ^ L)) ^ k))) := by
      have hcoef : 1 - ε < (1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p)) *
          ((1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) * (1 - δ)) := by linarith
      have hm := mul_lt_mul_of_pos_right hcoef hΨk_pos
      linarith
    linarith
  · -- Case (C): Unbounded Right-Wall Wrap-Back at ξ_L = 3^L + 2^(L + 1 + 2 * v_min)
    intro v_min p hp0 hp1 L hL S hS Ψ hΨ_nn
    dsimp only
    let ξL : ZMod (3 ^ (L + 2)) := ((3 ^ L + 2 ^ (L + 1 + 2 * v_min) : ℕ) : ZMod (3 ^ (L + 2)))
    -- Prove 3^L + 2^(L + 1 + 2*v_min) < 3^(L + 2) = 9 * 3^L (⇔ 2^(L + 1 + 2*v_min) < 8 * 3^L)
    have hlt_mod : 3 ^ L + 2 ^ (L + 1 + 2 * v_min) < 3 ^ (L + 2) := by
      have h9 : 3 ^ (L + 2) = 9 * 3 ^ L := by rw [pow_add]; ring
      have h8 : 2 ^ (L + 1 + 2 * v_min) < 8 * 3 ^ L := by
        -- Compare 2^(L - 2 + 2*v_min) < 3^L: since L ≥ 4*v_min + 1, 2^(L + 1 + 2*v_min) = 8 * 2^(L - 2 + 2*v_min)
        -- Actually 4 * (2^4) = 64 < 81 = 3^4, so 2^(2*v_min) < 3^(4*v_min) / 2^(4*v_min)? Check: 4^v_min * 2^(L+1) < 8 * 3^L!
        -- Wait: 2^(L + 1 + 2*v_min) = 2^3 * 2^(L - 2 + 2*v_min); wait if L = 1, v_min = 0: 2^2 = 4 < 24 = 8 * 3!
        -- Better: 2^(L + 1 + 2*v_min) = 2 * 2^L * 4^v_min, while 8 * 3^L = 8 * 3^(L - 4*v_min) * 81^v_min!
        -- Since L ≥ 4*v_min + 1: 2^L * 4^v_min = 2^(L - 4*v_min) * 64^v_min < 3^(L - 4*v_min) * 81^v_min = 3^L!
        have hsplit2 : 2 ^ (L + 1 + 2 * v_min) = 2 * (2 ^ (L - 4 * v_min) * 64 ^ v_min) := by
          have h1 : 64 ^ v_min = 2 ^ (6 * v_min) := by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
          rw [h1, ← pow_add, ← pow_succ']; congr 1; omega
        have hsplit3 : 3 ^ L = 3 ^ (L - 4 * v_min) * 81 ^ v_min := by
          have h1 : 81 ^ v_min = 3 ^ (4 * v_min) := by rw [show (81 : ℕ) = 3 ^ 4 by decide, ← pow_mul]
          rw [h1, ← pow_add]; congr 1; omega
        have ha : 2 ^ (L - 4 * v_min) < 3 ^ (L - 4 * v_min) := nat_pow_two_lt_three_pow (L - 4 * v_min) (by omega)
        have hb : 64 ^ v_min ≤ 81 ^ v_min := Nat.pow_le_pow_left (by decide) v_min
        have hprod : 2 ^ (L - 4 * v_min) * 64 ^ v_min < 3 ^ (L - 4 * v_min) * 81 ^ v_min :=
          Nat.mul_lt_mul_of_lt_of_le ha hb (by positivity)
        rw [hsplit2, hsplit3]; omega
      omega
    have hval_eq : ξL.val = 3 ^ L + 2 ^ (L + 1 + 2 * v_min) := by
      dsimp only [ξL]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_mod]
    have hmem : ξL ∈ unitSet3 (L + 2) := by
      unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hval_eq]
      have h3L : 3 ^ L % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      rw [Nat.add_mod, h3L, zero_add, Nat.mod_mod]
      exact two_pow_mod3_ne_zero _
    have hodd : ξL.val % 2 = 1 := by
      rw [hval_eq, Nat.add_mod, three_pow_odd L]
      have heven : 2 ^ (L + 1 + 2 * v_min) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      rw [heven]
    have hpre : proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min) * ξL) = (2 : ZMod (3 ^ L)) ^ (L + 1) := by
      rw [map_mul, map_pow, proj2Mod3_inv2Three]
      have hξ_proj : proj2Mod3 L ξL = (2 : ZMod (3 ^ L)) ^ (L + 1 + 2 * v_min) := by
        dsimp only [ξL]; unfold proj2Mod3
        rw [map_natCast, Nat.cast_add, ZMod.natCast_self, zero_add]; push_cast; rfl
      rw [hξ_proj, add_comm (L + 1) (2 * v_min), pow_add (2 : ZMod (3 ^ L)), ← mul_assoc, ← mul_pow,
        inv2Three_mul_two, one_pow, one_mul]
    refine ⟨hmem, hodd, hpre, ?_⟩
    -- Single s = 0 term lower bound
    have h0mem : (0 : ℕ) ∈ Finset.range S := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun s => p2Weight v_min p L ξL s * Ψ (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * ξL)))
      (fun s _ => mul_nonneg ((p2_substochastic v_min p hp0 hp1 L S ξL).1 s) (hΨ_nn _)) h0mem
    have h0eq : p2Weight v_min p L ξL 0 * Ψ (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + 0) * ξL)) =
        p ^ 2 * Ψ ((2 : ZMod (3 ^ L)) ^ (L + 1)) := by
      unfold p2Weight; rw [pow_zero, mul_one, phaseGroupAmp_zero, mul_one, add_zero, hpre]
    rw [h0eq] at hsingle
    exact hsingle
  · -- Concrete [MR3A] L = 5 witness: 3^5 + 2^8 = 499, proj2Mod3 5 (inv2^2 * 499) = 2^6
    refine ⟨by decide, ?_⟩
    rw [map_mul, map_pow, proj2Mod3_inv2Three]
    apply (isUnit_two_zmod3 5 |>.pow 2).mul_left_cancel
    rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
    decide



/-!
## Section 3: `[MS3A]` FORMAL BARRIER `#62` — Exact `v_min`-Invariance of `P_2` &
## `3`-Line `ℓ^r` Island-Ray Obstruction (`liminf_{L → ∞} ‖P_2‖_{ℓ^r → ℓ^r} ≥ 1`, `∀ r ≥ 1`)
-/

/-- Exact `2`-power shift bijection `u ↦ 2^a · 2^{-b} · u` on `ZMod (3 ^ N)`. -/
def shiftU3 (N a b : ℕ) (u : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  (2 : ZMod (3 ^ N)) ^ a * (inv2Three N) ^ b * u

/-- Explicit `{2^k : k < K}` island-ray indicator on `ZMod (3 ^ L)` (`[MS3A]`). -/
noncomputable def rayInd (L K : ℕ) (η : ZMod (3 ^ L)) : ℝ :=
  if η ∈ (Finset.range K).image (fun k => (2 : ZMod (3 ^ L)) ^ k) then 1 else 0

private lemma shiftU3_inv (N a b : ℕ) (u : ZMod (3 ^ N)) :
    shiftU3 N b a (shiftU3 N a b u) = u := by
  unfold shiftU3
  calc (2 : ZMod (3 ^ N)) ^ b * inv2Three N ^ a * ((2 : ZMod (3 ^ N)) ^ a * inv2Three N ^ b * u)
      = ((2 : ZMod (3 ^ N)) * inv2Three N) ^ a * ((2 : ZMod (3 ^ N)) * inv2Three N) ^ b * u := by
        rw [mul_pow, mul_pow]; ring
    _ = u := by rw [two_mul_inv2Three, one_pow, one_pow, one_mul, one_mul]

private lemma shiftU3_mem_unitSet3 (N a b : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) :
    shiftU3 N a b u ∈ unitSet3 N ↔ u ∈ unitSet3 N := by
  unfold shiftU3
  have hpow2 : ∀ k (z : ZMod (3 ^ N)), (2 : ZMod (3 ^ N)) ^ k * z ∈ unitSet3 N ↔ z ∈ unitSet3 N := fun k => by
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [pow_succ', mul_assoc, two_mul_mem_unitSet3 N hN, ih]
  have hpowi : ∀ k (z : ZMod (3 ^ N)), (inv2Three N) ^ k * z ∈ unitSet3 N ↔ z ∈ unitSet3 N := fun k => by
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [pow_succ', mul_assoc, inv2Three_mul_mem_unitSet3 N hN, ih]
  rw [mul_assoc, hpow2 a, hpowi b]

private lemma sum_unitSet3_shiftU3 (N a b : ℕ) (hN : 1 ≤ N) (g : ZMod (3 ^ N) → ℝ) :
    ∑ u ∈ unitSet3 N, g (shiftU3 N a b u) = ∑ u ∈ unitSet3 N, g u := by
  have himg : (unitSet3 N).image (shiftU3 N a b) = unitSet3 N := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (shiftU3_mem_unitSet3 N a b hN u).mpr hu
    · intro hy; refine ⟨shiftU3 N b a y, (shiftU3_mem_unitSet3 N b a hN y).mpr hy, shiftU3_inv N b a y⟩
  have hinj : Set.InjOn (shiftU3 N a b) (unitSet3 N) := fun x _ y _ hxy => by
    have := congrArg (shiftU3 N b a) hxy
    rwa [shiftU3_inv, shiftU3_inv] at this
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]

private lemma opP2_v_min_shift (v1 v2 : ℕ) (p : ℝ) (L S : ℕ)
    (x : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 2))) :
    opP2 v2 p L S (fun η => x (shiftU3 L v2 v1 η)) (shiftU3 (L + 2) v2 v1 ξ) =
      opP2 v1 p L S x ξ := by
  unfold opP2
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hamp : phaseGroupAmp v2 L (shiftU3 (L + 2) v2 v1 ξ) s = phaseGroupAmp v1 L ξ s := by
    unfold phaseGroupAmp
    have harg : ∀ m : ℕ, (inv2Three (L + 2)) ^ (v2 + m) * shiftU3 (L + 2) v2 v1 ξ =
        (inv2Three (L + 2)) ^ (v1 + m) * ξ := fun m => by
      unfold shiftU3
      calc (inv2Three (L + 2)) ^ (v2 + m) * ((2 : ZMod (3 ^ (L + 2))) ^ v2 * (inv2Three (L + 2)) ^ v1 * ξ)
          = ((2 : ZMod (3 ^ (L + 2))) * inv2Three (L + 2)) ^ v2 * ((inv2Three (L + 2)) ^ (v1 + m) * ξ) := by
            rw [mul_pow, pow_add (inv2Three (L + 2)), pow_add (inv2Three (L + 2))]; ring
        _ = (inv2Three (L + 2)) ^ (v1 + m) * ξ := by rw [two_mul_inv2Three, one_pow, one_mul]
    congr 1; congr 1
    · congr 1; refine Finset.sum_congr rfl (fun m _ => by rw [harg m])
    · congr 1; refine Finset.sum_congr rfl (fun m _ => by rw [harg m])
  have harg_x : shiftU3 L v2 v1 (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v2 + s) * shiftU3 (L + 2) v2 v1 ξ)) =
      proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v1 + s) * ξ) := by
    unfold shiftU3
    have h2proj : proj2Mod3 L (2 : ZMod (3 ^ (L + 2))) = (2 : ZMod (3 ^ L)) := map_ofNat (proj2Mod3 L) 2
    simp only [map_mul, map_pow, proj2Mod3_inv2Three, h2proj]
    calc (2 : ZMod (3 ^ L)) ^ v2 * inv2Three L ^ v1 *
          (inv2Three L ^ (2 * v2 + s) * ((2 : ZMod (3 ^ L)) ^ v2 * inv2Three L ^ v1 * proj2Mod3 L ξ))
        = ((2 : ZMod (3 ^ L)) * inv2Three L) ^ (2 * v2) * (inv2Three L ^ (2 * v1 + s) * proj2Mod3 L ξ) := by
          rw [mul_pow, show 2 * v2 = v2 + v2 by omega, show 2 * v1 = v1 + v1 by omega]
          simp only [pow_add (2 : ZMod (3 ^ L)), pow_add (inv2Three L)]; ring
      _ = inv2Three L ^ (2 * v1 + s) * proj2Mod3 L ξ := by rw [two_mul_inv2Three, one_pow, one_mul]
  unfold p2Weight; dsimp only; rw [hamp, harg_x]

/-- **Theorem 3.1 (`[MS3A]` FORMAL BARRIER `#62` — Exact `v_min`-Invariance of `P_2` &
`3`-Line `ℓ^r` Island-Ray Obstruction `liminf_{L → ∞} ‖P_2‖_{ℓ^r → ℓ^r} ≥ 1` for ALL `r ≥ 1`)**:
1. **Exact `v_min`-Invariance (`∀ v1 v2, p, L ≥ 1, S, r, x`)**:
   Shifting `x` by the exact unit-group bijection `shiftU3 L v2 v1` preserves BOTH the input `ℓ^r`
   norm AND the output `ℓ^r` norm of `opP2` identically across `SHIFT (0)`, `TRUE (1)`, and `V ≥ 2 (2)`:
   `∑_{η ∈ U_3(L)} |x (shiftU3 L v2 v1 η)| ^ r = ∑_{η ∈ U_3(L)} |x η| ^ r` AND
   `∑_{ξ ∈ U_3(L+2)} |opP2 v2 p L S (x ∘ shiftU3 L v2 v1) ξ| ^ r = ∑_{ξ ∈ U_3(L+2)} |opP2 v1 p L S x ξ| ^ r`;
2. **Exact `3`-Line `ℓ^r` Island-Ray Obstruction (`∀ v_min, p ∈ (0, 1), r ≥ 1, ε > 0`)**:
   `∃ S0 L0 K : ℕ, ∀ L ≥ L0, ∀ S ≥ S0`, the explicit `{2^k : k < K}` ray indicator `rayInd L K`
   satisfies `∑_{η ∈ U_3(L)} rayInd L K η ^ r = (K : ℝ) > 0` AND
   `1 - ε < (∑_{ξ ∈ U_3(L+2)} opP2 v_min p L S (rayInd L K) ξ ^ r) / (∑_{η ∈ U_3(L)} rayInd L K η ^ r)`! -/
theorem formal_barrier_62_p2_v_min_invariance_and_lr_island_ray_obstruction :
    (∀ (v1 v2 : ℕ) (p : ℝ) (L : ℕ), 1 ≤ L → ∀ (S r : ℕ) (x : ZMod (3 ^ L) → ℝ),
      ∑ η ∈ unitSet3 L, |x (shiftU3 L v2 v1 η)| ^ r = ∑ η ∈ unitSet3 L, |x η| ^ r ∧
      ∑ ξ ∈ unitSet3 (L + 2), |opP2 v2 p L S (fun η => x (shiftU3 L v2 v1 η)) ξ| ^ r =
        ∑ ξ ∈ unitSet3 (L + 2), |opP2 v1 p L S x ξ| ^ r) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (r : ℕ), 1 ≤ r → ∀ (ε : ℝ), 0 < ε →
      ∃ S0 L0 K : ℕ, 1 ≤ K ∧ ∀ L : ℕ, L0 ≤ L → ∀ S : ℕ, S0 ≤ S →
        ∑ η ∈ unitSet3 L, rayInd L K η ^ r = (K : ℝ) ∧
        1 - ε < (∑ ξ ∈ unitSet3 (L + 2), opP2 v_min p L S (rayInd L K) ξ ^ r) /
          (∑ η ∈ unitSet3 L, rayInd L K η ^ r)) := by
  constructor
  · -- Part 1: Exact v_min-Invariance
    intro v1 v2 p L hL S r x
    refine ⟨sum_unitSet3_shiftU3 L v2 v1 hL (fun η => |x η| ^ r), ?_⟩
    rw [← sum_unitSet3_shiftU3 (L + 2) v2 v1 (by omega)
      (fun ξ => |opP2 v2 p L S (fun η => x (shiftU3 L v2 v1 η)) ξ| ^ r)]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [opP2_v_min_shift]
  · -- Part 2: 3-Line ℓ^r Island-Ray Obstruction
    intro v_min p hp0 hp1 r hr ε hε
    let δ := min (ε / (4 * (r : ℝ) + 4)) (1 / (4 * (r : ℝ) + 4))
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le_r : δ ≤ 1 / (4 * (r : ℝ) + 4) := min_le_right _ _
    have hδ_le_q : δ ≤ 1 / 4 := le_trans hδ_le_r (by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ) + 4)]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith)
    have hδ_le_eps : δ ≤ ε / (4 * (r : ℝ) + 4) := min_le_left _ _
    rcases exists_p2_tail_lt_eps p hp0 hp1 δ hδ0 with ⟨S0, hS0_ge, htail⟩
    let pad := S0 + 2 * v_min
    rcases exists_nat_gt ((pad : ℝ) / δ) with ⟨K0, hK0⟩
    let K := max (pad + 1) (K0 + 1)
    have hK_ge1 : 1 ≤ K := le_trans (by omega : 1 ≤ pad + 1) (le_max_left _ _)
    have hpad_lt_K : pad < K := lt_of_lt_of_le (by omega) (le_max_left _ _)
    have hK0_lt_K : K0 < K := lt_of_lt_of_le (by omega) (le_max_right _ _)
    rcases exists_nat_gt (2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / δ) with ⟨B, hB⟩
    refine ⟨S0, max K (B + 1), K, hK_ge1, fun L hL S hS => ?_⟩
    have hKL : K ≤ L := le_trans (le_max_left K _) hL
    have hLB : B + 1 ≤ L := le_trans (le_max_right K _) hL
    have hL1 : 1 ≤ L := le_trans hK_ge1 hKL
    have h2K_le : 2 ^ K ≤ 3 ^ L :=
      le_trans (Nat.pow_le_pow_right (by decide) hKL) (le_of_lt (nat_pow_two_lt_three_pow L hL1))
    have hinjL := two_pow_injOn_lt_pow L K hL1 h2K_le
    have h2K_le2 : 2 ^ K ≤ 3 ^ (L + 2) :=
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (le_of_lt (nat_pow_two_lt_three_pow (L + 2) (by omega)))
    have hinjL2 := two_pow_injOn_lt_pow (L + 2) K (by omega) h2K_le2
    -- Input ℓ^r sum = K
    have hray_sum : ∑ η ∈ unitSet3 L, rayInd L K η ^ r = (K : ℝ) := by
      let img := (Finset.range K).image (fun k => (2 : ZMod (3 ^ L)) ^ k)
      have hsub : img ⊆ unitSet3 L := by
        intro η hη; rcases Finset.mem_image.mp hη with ⟨k, _, rfl⟩
        exact two_pow_mem_unitSet3 L hL1 k
      have h1 : ∑ η ∈ unitSet3 L, rayInd L K η ^ r = ∑ η ∈ img, rayInd L K η ^ r := by
        symm; apply Finset.sum_subset hsub
        intro η _ hnot; unfold rayInd; dsimp only [img] at hnot
        simp only [hnot, ↓reduceIte, zero_pow (by omega : r ≠ 0)]
      rw [h1]
      have hpt : ∀ η ∈ img, rayInd L K η ^ r = 1 := fun η hη => by
        unfold rayInd; dsimp only [img] at hη; simp only [hη, ↓reduceIte, one_pow]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : img.card = K := by
        dsimp only [img]; rw [Finset.card_image_of_injOn hinjL, Finset.card_range]
      rw [hcard]
    refine ⟨hray_sum, ?_⟩
    rw [hray_sum]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    rw [lt_div_iff₀ hKpos]
    -- Restrict output sum to the (K - pad) distinct interior points {2^k : pad ≤ k < K} ⊆ unitSet3 (L + 2)
    let intIdx := (Finset.range K).filter (fun k => pad ≤ k)
    let intImg := intIdx.image (fun k => (2 : ZMod (3 ^ (L + 2))) ^ k)
    have hint_sub : intImg ⊆ unitSet3 (L + 2) := by
      intro ξ hξ; rcases Finset.mem_image.mp hξ with ⟨k, _, rfl⟩
      exact two_pow_mem_unitSet3 (L + 2) (by omega) k
    have hop_nn : ∀ ξ : ZMod (3 ^ (L + 2)), 0 ≤ opP2 v_min p L S (rayInd L K) ξ := fun ξ => by
      unfold opP2
      refine Finset.sum_nonneg (fun s _ => mul_nonneg ((p2_substochastic v_min p hp0 hp1 L S ξ).1 s) ?_)
      unfold rayInd; split_ifs <;> norm_num
    have hsum_sub : ∑ ξ ∈ intImg, opP2 v_min p L S (rayInd L K) ξ ^ r ≤
        ∑ ξ ∈ unitSet3 (L + 2), opP2 v_min p L S (rayInd L K) ξ ^ r :=
      Finset.sum_le_sum_of_subset_of_nonneg hint_sub (fun ξ _ _ => pow_nonneg (hop_nn ξ) r)
    have hint_inj : Set.InjOn (fun k : ℕ => (2 : ZMod (3 ^ (L + 2))) ^ k) intIdx :=
      hinjL2.mono (by intro k hk; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1)
    rw [Finset.sum_image (fun a ha b hb h => hint_inj ha hb h)] at hsum_sub
    have herr_lt : 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 < δ := by
      have hB_lt : (B : ℝ) < ((3 : ℝ) ^ (L + 2)) ^ 2 := by
        have hnat : ∀ n : ℕ, n < 3 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ m ih => rw [pow_succ' 3 m]; omega
        have h1 : B < 3 ^ (L + 2) := lt_of_lt_of_le (by omega) (le_of_lt (hnat (L + 2)))
        have h1R : (B : ℝ) < (3 : ℝ) ^ (L + 2) := by exact_mod_cast h1
        have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (L + 2) := by exact_mod_cast Nat.one_le_pow (L + 2) 3 (by decide)
        nlinarith
      have hgt := lt_trans hB hB_lt
      have hmul := (div_lt_iff₀ hδ0).mp hgt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((3 : ℝ) ^ (L + 2)) ^ 2)]
      linarith
    -- On every k ∈ intIdx, opP2 (rayInd L K) (2^k) ≥ 1 - 2 * δ, so ^ r ≥ 1 - 2 * r * δ
    have hpt_ge : ∀ k ∈ intIdx,
        1 - 2 * (r : ℝ) * δ ≤ opP2 v_min p L S (rayInd L K) ((2 : ZMod (3 ^ (L + 2))) ^ k) ^ r := by
      intro k hk
      have hk_lt : k < K := (Finset.mem_filter.mp hk).1 |> Finset.mem_range.mp
      have hk_ge : pad ≤ k := (Finset.mem_filter.mp hk).2
      have hop_ge1 : 1 - 2 * δ ≤ opP2 v_min p L S (rayInd L K) ((2 : ZMod (3 ^ (L + 2))) ^ k) := by
        have hsubS : Finset.range S0 ⊆ Finset.range S := Finset.range_mono hS
        have h1 : ∑ s ∈ Finset.range S0,
              p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s *
                rayInd L K (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k)) ≤
            opP2 v_min p L S (rayInd L K) ((2 : ZMod (3 ^ (L + 2))) ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubS (fun s _ _ =>
            mul_nonneg ((p2_substochastic v_min p hp0 hp1 L S _).1 s) (by unfold rayInd; split_ifs <;> norm_num))
        have hterm : ∀ s ∈ Finset.range S0,
            p ^ 2 * (1 - p) ^ s * ((s + 1 : ℕ) : ℝ) *
              (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) ≤
            p2Weight v_min p L ((2 : ZMod (3 ^ (L + 2))) ^ k) s *
              rayInd L K (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k)) := by
          intro s hs
          have hs_lt : s < S0 := Finset.mem_range.mp hs
          have hpre : proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k) =
              (2 : ZMod (3 ^ L)) ^ (k - (2 * v_min + s)) := by
            have h2 : (inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k =
                (2 : ZMod (3 ^ (L + 2))) ^ (k - (2 * v_min + s)) := by
              conv_lhs => rw [show k = (2 * v_min + s) + (k - (2 * v_min + s)) by dsimp only [pad] at hk_ge; omega]
              rw [pow_add (2 : ZMod (3 ^ (L + 2))), ← mul_assoc, ← mul_pow, inv2Three_mul_two, one_pow, one_mul]
            rw [h2, map_pow]; congr 1; exact map_ofNat (proj2Mod3 L) 2
          have hmem : (2 : ZMod (3 ^ L)) ^ (k - (2 * v_min + s)) ∈
              (Finset.range K).image (fun j => (2 : ZMod (3 ^ L)) ^ j) :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
          have hray1 : rayInd L K (proj2Mod3 L ((inv2Three (L + 2)) ^ (2 * v_min + s) * (2 : ZMod (3 ^ (L + 2))) ^ k)) = 1 := by
            rw [hpre]; unfold rayInd; simp only [hmem, ↓reduceIte]
          rw [hray1, mul_one]
          exact p2Weight_interior_lower v_min p hp0 hp1 L K k s (by omega) (by dsimp only [pad] at hk_ge; omega) (by omega)
        have hsum := Finset.sum_le_sum hterm
        rw [← Finset.sum_mul, p2_binom_sum_exact] at hsum
        have hf1 : 1 - δ < 1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p) := by linarith
        have hf2 : 1 - δ < 1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2 := by linarith
        have hprod : (1 - δ) ^ 2 < (1 - (1 - p) ^ S0 * (1 + (S0 : ℝ) * p)) *
            (1 - 2 * Real.pi ^ 2 * ((2 : ℝ) ^ K) ^ 2 / ((3 : ℝ) ^ (L + 2)) ^ 2) := by nlinarith
        nlinarith [sq_nonneg δ]
      have hbern : 1 - 2 * (r : ℝ) * δ ≤ (1 - 2 * δ) ^ r := by
        have := bernoulli_pow_ge (-2 * δ) (by linarith) r
        have heq1 : 1 + -2 * δ = 1 - 2 * δ := by ring
        have heq2 : 1 + (r : ℝ) * (-2 * δ) = 1 - 2 * (r : ℝ) * δ := by ring
        rw [heq1, heq2] at this; exact this
      exact le_trans hbern (pow_le_pow_left₀ (by linarith) hop_ge1 r)
    have hint_card : intIdx.card = K - pad := by
      have hbij : intIdx = (Finset.range (K - pad)).image (fun t => t + pad) := by
        ext k; simp only [intIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk1, hk2⟩; exact ⟨k - pad, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hsum_int : ((K - pad : ℕ) : ℝ) * (1 - 2 * (r : ℝ) * δ) ≤
        ∑ k ∈ intIdx, opP2 v_min p L S (rayInd L K) ((2 : ZMod (3 ^ (L + 2))) ^ k) ^ r := by
      have h1 := Finset.sum_le_sum hpt_ge
      simpa only [Finset.sum_const, hint_card, nsmul_eq_mul] using h1
    have hpad_lt_δK : (pad : ℝ) < δ * (K : ℝ) := by
      have h1 : (pad : ℝ) / δ < (K : ℝ) := lt_trans hK0 (by exact_mod_cast hK0_lt_K)
      have h2 := (div_lt_iff₀ hδ0).mp h1; linarith
    have hKsub : ((K - pad : ℕ) : ℝ) = (K : ℝ) - (pad : ℝ) := Nat.cast_sub (le_of_lt hpad_lt_K)
    have h2rδ_le : 2 * (r : ℝ) * δ ≤ 1 / 2 := by
      have h1 : 2 * (r : ℝ) * δ ≤ 2 * (r : ℝ) * (1 / (4 * (r : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left hδ_le_r (by positivity)
      have h2 : 2 * (r : ℝ) * (1 / (4 * (r : ℝ) + 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ) + 4)]
        linarith
      linarith
    have hK_ge : (1 - δ) * (K : ℝ) < ((K - pad : ℕ) : ℝ) := by rw [hKsub]; linarith
    have hmul_lt : (1 - δ) * (K : ℝ) * (1 - 2 * (r : ℝ) * δ) <
        ((K - pad : ℕ) : ℝ) * (1 - 2 * (r : ℝ) * δ) :=
      mul_lt_mul_of_pos_right hK_ge (by linarith)
    have hfinal_c : 1 - ε ≤ (1 - δ) * (1 - 2 * (r : ℝ) * δ) := by
      have h1 : (2 * (r : ℝ) + 1) * δ ≤ ε := by
        have ha := mul_le_mul_of_nonneg_left hδ_le_eps (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) + 1)
        have hb : (2 * (r : ℝ) + 1) * (ε / (4 * (r : ℝ) + 4)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ) + 4)]
          have hle : 2 * (r : ℝ) + 1 ≤ 4 * (r : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) r]
          have := mul_le_mul_of_nonneg_right hle (le_of_lt hε)
          linarith
        linarith
      have hnn : 0 ≤ 2 * (r : ℝ) * δ ^ 2 := by positivity
      have hexp : (1 - δ) * (1 - 2 * (r : ℝ) * δ) =
          1 - (2 * (r : ℝ) + 1) * δ + 2 * (r : ℝ) * δ ^ 2 := by ring
      linarith
    have hmul_fin : (1 - ε) * (K : ℝ) ≤ (1 - δ) * (K : ℝ) * (1 - 2 * (r : ℝ) * δ) := by
      have := mul_le_mul_of_nonneg_right hfinal_c (le_of_lt hKpos)
      linarith
    linarith



/-!
## Section 4: `[MP3A]` Exact Pure-`ℝ` Additive Parseval, All-`k` Convolution Power Parseval
## (`‖μ^{(*k)}‖_2^2 = ∑ |μ̂|^{2k}`), & `ℓ^{2r}` Fourier Shell Decay Inequality (`S_{2r} ≤ M_∞^{2r-2} S_2`)
-/

/-- Exact discrete additive convolution `(f * g)(z) = (3^N)⁻¹ ∑_x f(x) g(z - x)` on `ZMod (3 ^ N)`. -/
noncomputable def conv3 (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (z : ZMod (3 ^ N)) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * g (z - x)

/-- Exact `k`-fold additive convolution power `f^{(*k)}` on `ZMod (3 ^ N)` (`k ≥ 1`; `k = 0` is Dirac unit). -/
noncomputable def convPow3 (N : ℕ) : ℕ → (ZMod (3 ^ N) → ℝ) → (ZMod (3 ^ N) → ℝ)
  | 0, _ => fun z => if z = 0 then (3 ^ N : ℝ) else 0
  | 1, f => f
  | k + 2, f => conv3 N f (convPow3 N (k + 1) f)

/-- Exact unit-shell `ℓ^{2r}` Fourier energy `S_{2r}(N, f) = ∑_{ξ ∈ U_3(N)} |f̂(ξ)|^{2r}`. -/
noncomputable def shellL2r3 (N r : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ ξ ∈ unitSet3 N, fMagSq3 N f ξ ^ r

private lemma sum_zmod_eq_sum_range (N : ℕ) (g : ZMod (3 ^ N) → ℝ) :
    ∑ ξ : ZMod (3 ^ N), g ξ = ∑ k ∈ Finset.range (3 ^ N), g ((k : ℕ) : ZMod (3 ^ N)) := by
  have hbij : Finset.univ = (Finset.range (3 ^ N)).image (fun k : ℕ => ((k : ℕ) : ZMod (3 ^ N))) := by
    ext ξ; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact ⟨ξ.val, ξ.val_lt, ZMod.natCast_zmod_val ξ⟩
  have hinj : Set.InjOn (fun k : ℕ => ((k : ℕ) : ZMod (3 ^ N))) (Finset.range (3 ^ N)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  conv_lhs => rw [hbij]
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]

/-- Exact pure-`ℝ` additive Fourier Parseval identity on `ZMod (3 ^ N)`: `∑_ξ |f̂(ξ)|^2 = meanSq3 N f`. -/
private lemma additive_parseval_zmod3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ∑ ξ : ZMod (3 ^ N), fMagSq3 N f ξ = meanSq3 N f := by
  have hMpos : 0 < 3 ^ N := pow_pos (by decide) N
  have hMne : (3 : ℝ) ^ N ≠ 0 := by positivity
  have hterm : ∀ ξ : ZMod (3 ^ N),
      fMagSq3 N f ξ = ((3 ^ N : ℝ)⁻¹) ^ 2 *
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (3 ^ N : ℝ)) := by
    intro ξ; unfold fMagSq3 charCos3 charSin3
    have hcsq : (∑ x : ZMod (3 ^ N), f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) ^ 2 =
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), f x * f y *
          (Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
            Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have hssq : (∑ x : ZMod (3 ^ N), f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) ^ 2 =
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), f x * f y *
          (Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
            Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [mul_pow, mul_pow, ← mul_add, hcsq, hssq, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun y _ => ?_)
    have hdiff : 2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ) -
          2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ) =
        2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (3 ^ N : ℝ) := by
      push_cast; ring
    have hcs := Real.cos_sub (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))
      (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))
    rw [hdiff] at hcs; linear_combination -(f x * f y) * hcs
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ), ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : ZMod (3 ^ N),
      ∑ ξ : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
        f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (3 ^ N : ℝ)) =
      (3 ^ N : ℝ) * f x ^ 2 := by
    intro x; rw [Finset.sum_comm]
    have hxy : ∀ y : ZMod (3 ^ N),
        ∑ ξ : ZMod (3 ^ N),
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (3 ^ N : ℝ)) =
        if y = x then (3 ^ N : ℝ) * f x ^ 2 else 0 := by
      intro y; rw [← Finset.mul_sum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        push_cast; ring
      · simp only [hyx, ↓reduceIte]
        have hnd : ¬ ((3 ^ N : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
          rintro ⟨c, hc⟩
          have hxZ : (x.val : ℤ) < ((3 ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr x.val_lt
          have hyZ : (y.val : ℤ) < ((3 ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr y.val_lt
          have hposZ : (0 : ℤ) < ((3 ^ N : ℕ) : ℤ) := by exact_mod_cast hMpos
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc
          exact hyx (ZMod.val_injective (3 ^ N) (by omega))
        rw [sum_zmod_eq_sum_range]
        have hpt : ∀ k ∈ Finset.range (3 ^ N),
            Real.cos (2 * Real.pi * ((((k : ℕ) : ZMod (3 ^ N)).val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (3 ^ N : ℝ)) =
            Real.cos (0 + 2 * Real.pi * ((k : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / ((3 ^ N : ℕ) : ℝ)) := fun k hk => by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk), zero_add]; push_cast; rfl
        rw [Finset.sum_congr rfl hpt, sum_cos_shift_dirichlet (3 ^ N) hMpos ((x.val : ℤ) - (y.val : ℤ)) hnd 0, mul_zero]
    rw [Finset.sum_congr rfl (fun y _ => hxy y)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum]
  unfold meanSq3; field_simp [hMne]

/-- Exact pure-`ℝ` additive convolution theorem: `fMagSq3 N (conv3 N f g) ξ = fMagSq3 N f ξ * fMagSq3 N g ξ`. -/
private lemma fMagSq3_conv3_eq (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) :
    charCos3 N (conv3 N f g) ξ = charCos3 N f ξ * charCos3 N g ξ - charSin3 N f ξ * charSin3 N g ξ ∧
    charSin3 N (conv3 N f g) ξ = charSin3 N f ξ * charCos3 N g ξ + charCos3 N f ξ * charSin3 N g ξ ∧
    fMagSq3 N (conv3 N f g) ξ = fMagSq3 N f ξ * fMagSq3 N g ξ := by
  have hshift : ∀ x : ZMod (3 ^ N), Function.Bijective (fun y : ZMod (3 ^ N) => x + y) := fun x =>
    ⟨fun a b h => add_left_cancel h, fun z => ⟨z - x, add_sub_cancel x z⟩⟩
  have hangle : ∀ x y : ZMod (3 ^ N),
      Real.cos (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ)) -
        Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ)) ∧
      Real.sin (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ)) +
        Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := by
    intro x y
    have hmod : ((ξ.val * (x + y).val : ℕ) : ZMod (3 ^ N)) =
        ((ξ.val * x.val + ξ.val * y.val : ℕ) : ZMod (3 ^ N)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hcs := cos_sin_zmod3_eq N (ξ.val * (x + y).val) (ξ.val * x.val + ξ.val * y.val) hmod
    have hadd : 2 * Real.pi * ((ξ.val * x.val + ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ) =
        2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ) +
        2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ) := by push_cast; ring
    exact ⟨by rw [hcs.1, hadd, Real.cos_add], by rw [hcs.2, hadd, Real.sin_add]⟩
  have hcos : charCos3 N (conv3 N f g) ξ =
      charCos3 N f ξ * charCos3 N g ξ - charSin3 N f ξ * charSin3 N g ξ := by
    unfold charCos3 conv3
    have h1 : ∑ z : ZMod (3 ^ N), (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * g (z - x)) *
          Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N),
          f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := by
      have hpt : ∀ z : ZMod (3 ^ N),
          (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * g (z - x)) *
            Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
          ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N),
            f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := fun z => by
        rw [mul_assoc, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    have hinner : ∀ x : ZMod (3 ^ N),
        ∑ z : ZMod (3 ^ N), f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
          (∑ y : ZMod (3 ^ N), g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) -
        (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
          (∑ y : ZMod (3 ^ N), g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := by
      intro x
      rw [← Fintype.sum_bijective (fun y => x + y) (hshift x) _ _ (fun _ => rfl)]
      have hpt : ∀ y : ZMod (3 ^ N),
          f x * g (x + y - x) * Real.cos (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
          (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
            (g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) -
          (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
            (g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := fun y => by
        rw [add_sub_cancel_left, (hangle x y).1]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    unfold charSin3; ring
  have hsin : charSin3 N (conv3 N f g) ξ =
      charSin3 N f ξ * charCos3 N g ξ + charCos3 N f ξ * charSin3 N g ξ := by
    unfold charSin3 conv3
    have h1 : ∑ z : ZMod (3 ^ N), (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * g (z - x)) *
          Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N),
          f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := by
      have hpt : ∀ z : ZMod (3 ^ N),
          (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * g (z - x)) *
            Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
          ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N),
            f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := fun z => by
        rw [mul_assoc, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    have hinner : ∀ x : ZMod (3 ^ N),
        ∑ z : ZMod (3 ^ N), f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
          (∑ y : ZMod (3 ^ N), g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) +
        (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
          (∑ y : ZMod (3 ^ N), g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := by
      intro x
      rw [← Fintype.sum_bijective (fun y => x + y) (hshift x) _ _ (fun _ => rfl)]
      have hpt : ∀ y : ZMod (3 ^ N),
          f x * g (x + y - x) * Real.sin (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
          (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
            (g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) +
          (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) *
            (g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := fun y => by
        rw [add_sub_cancel_left, (hangle x y).2]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    unfold charCos3; ring
  refine ⟨hcos, hsin, ?_⟩
  unfold fMagSq3; rw [hcos, hsin]; ring

private lemma fMagSq3_convPow3 (N k : ℕ) (hk : 1 ≤ k) (f : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) :
    fMagSq3 N (convPow3 N k f) ξ = fMagSq3 N f ξ ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [convPow3]
    | succ j =>
      change fMagSq3 N (conv3 N f (convPow3 N (j + 1) f)) ξ = fMagSq3 N f ξ ^ (j + 2)
      rw [(fMagSq3_conv3_eq N f (convPow3 N (j + 1) f) ξ).2.2, ih (by omega), ← pow_succ']

/-- **Theorem 4.1 (`[MP3A]` Exact Pure-`ℝ` Additive Parseval, All-`k` Convolution Power Parseval
`‖μ^{(*k)}‖_2^2 = ∑ |μ̂|^{2k}`, & Exact `ℓ^{2r}` Fourier Shell Decay Inequality)**:
1. **Exact Additive Parseval (`∀ N, f`)**: `∑ ξ : ZMod (3^N), fMagSq3 N f ξ = meanSq3 N f`;
2. **Exact Pure-`ℝ` Convolution Theorem**: `fMagSq3 N (conv3 N f g) ξ = fMagSq3 N f ξ * fMagSq3 N g ξ`;
3. **Exact All-`k` Convolution Power Parseval (`∀ N, k ≥ 1, f`)**:
   `fMagSq3 N (convPow3 N k f) ξ = fMagSq3 N f ξ ^ k` AND
   `meanSq3 N (convPow3 N k f) = ∑ ξ : ZMod (3 ^ N), fMagSq3 N f ξ ^ k`
   (covering `k = 2` Bourgain–Gamburd `∑ |μ̂|^4`, `k = 3` `∑ |μ̂|^6`, `k = 4` `∑ |μ̂|^8`, and ALL `k ≥ 1`!);
4. **Exact `[MP3A]` `ℓ^{2r}` Fourier Shell Decay Inequality (`∀ N, r ≥ 1, f, M`)**:
   Whenever `∀ ξ ∈ unitSet3 N, fMagSq3 N f ξ ≤ M`,
   `shellL2r3 N r f ≤ M ^ (r - 1) * shellL2r3 N 1 f`! -/
theorem exact_all_k_convolution_power_parseval_and_l2r_fourier_shell_decay :
    (∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ), ∑ ξ : ZMod (3 ^ N), fMagSq3 N f ξ = meanSq3 N f) ∧
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)),
      fMagSq3 N (conv3 N f g) ξ = fMagSq3 N f ξ * fMagSq3 N g ξ) ∧
    (∀ (N k : ℕ), 1 ≤ k → ∀ (f : ZMod (3 ^ N) → ℝ),
      (∀ ξ : ZMod (3 ^ N), fMagSq3 N (convPow3 N k f) ξ = fMagSq3 N f ξ ^ k) ∧
      meanSq3 N (convPow3 N k f) = ∑ ξ : ZMod (3 ^ N), fMagSq3 N f ξ ^ k) ∧
    (∀ (N r : ℕ), 1 ≤ r → ∀ (f : ZMod (3 ^ N) → ℝ) (M : ℝ),
      (∀ ξ ∈ unitSet3 N, fMagSq3 N f ξ ≤ M) →
      shellL2r3 N r f ≤ M ^ (r - 1) * shellL2r3 N 1 f) := by
  refine ⟨additive_parseval_zmod3, fun N f g ξ => (fMagSq3_conv3_eq N f g ξ).2.2, ?_, ?_⟩
  · intro N k hk f
    refine ⟨fun ξ => fMagSq3_convPow3 N k hk f ξ, ?_⟩
    rw [← additive_parseval_zmod3 N (convPow3 N k f)]
    exact Finset.sum_congr rfl (fun ξ _ => fMagSq3_convPow3 N k hk f ξ)
  · intro N r hr f M hM
    unfold shellL2r3
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ξ hξ => ?_)
    have hnn : 0 ≤ fMagSq3 N f ξ := by unfold fMagSq3; positivity
    have hpow : fMagSq3 N f ξ ^ r = fMagSq3 N f ξ ^ (r - 1) * fMagSq3 N f ξ := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    rw [hpow, pow_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn (hM ξ hξ) (r - 1)) hnn


/-!
## Section 5: Unified Phase 25 Pillar 1 Milestone Wave 34 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Milestone Wave 34 — Exact `1D` Closed Phase-Twisted Walk,
Formal Barriers `#60`, `#61`, & `#62` `[MQ3A / MR3A / MS3A]`, Exact Cramér Large-Deviation
Phase-Wall Separation, Rigorous `2`-Step Phase-Grouped Kernel `P_2`, Exact All-`k` Convolution
Power Parseval, & `ℓ^{2r}` Fourier Shell Decay `[MP3A]`)**:
Unifies ALL four flagship theorems of Wave 34 in a single self-contained pure-`ℝ` module (`0` `ℂ`,
`0` measure theory, `0` `Collatz/` deps, `0` finite tables, `0` linter overrides). -/
theorem wall_one_wave34_phase_twisted_walk_barriers_60_to_62_p2_and_l2p_master :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))),
      charCos3 (L + 1) (stepOp3V v_min p L f) ξ -
          (1 - p) * charCos3 (L + 1) (stepOp3V v_min p L f) (inv2Three (L + 1) * ξ) =
        p * (Real.cos (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charCos3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)) -
             Real.sin (2 * Real.pi * (((inv2Three (L + 1)) ^ v_min * ξ).val : ℝ) / (3 ^ (L + 1) : ℝ)) *
              charSin3 L f (projMod3 L ((inv2Three (L + 1)) ^ v_min * ξ)))) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (ε : ℝ), 0 < ε →
      ∃ M0 L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ M : ℕ, M0 ≤ M →
        ∃ ξ ∈ unitSet3 (L + 1), 1 - ε < phi1Amp v_min p L M ξ ∧ phi1Amp v_min p L M ξ ≤ 1) ∧
    ((∀ (p : ℝ), 0 < p → p < 1 → ∀ (ε : ℝ), 0 < ε →
        ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ cramerLDLam 2 p lam < ε) ∧
     cramerLDLam 1 (1 / 2) ((2 : ℝ) ^ (-(1 / 4 : ℝ))) < 97 / 100 ∧
     (∀ (lam : ℝ), 0 < lam → lam ≤ 1 → 1 ≤ cramerLDLam 0 (1 / 2) lam)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ), 4 * v_min + 1 ≤ L → ∀ (S : ℕ), 1 ≤ S →
      ∀ (Ψ : ZMod (3 ^ L) → ℝ), (∀ η, 0 ≤ Ψ η) →
        p ^ 2 * Ψ ((2 : ZMod (3 ^ L)) ^ (L + 1)) ≤
          opP2 v_min p L S Ψ (((3 ^ L + 2 ^ (L + 1 + 2 * v_min) : ℕ) : ZMod (3 ^ (L + 2))))) ∧
    (∀ (v1 v2 : ℕ) (p : ℝ) (L : ℕ), 1 ≤ L → ∀ (S r : ℕ) (x : ZMod (3 ^ L) → ℝ),
      ∑ ξ ∈ unitSet3 (L + 2), |opP2 v2 p L S (fun η => x (shiftU3 L v2 v1 η)) ξ| ^ r =
        ∑ ξ ∈ unitSet3 (L + 2), |opP2 v1 p L S x ξ| ^ r) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (r : ℕ), 1 ≤ r → ∀ (ε : ℝ), 0 < ε →
      ∃ S0 L0 K : ℕ, 1 ≤ K ∧ ∀ L : ℕ, L0 ≤ L → ∀ S : ℕ, S0 ≤ S →
        1 - ε < (∑ ξ ∈ unitSet3 (L + 2), opP2 v_min p L S (rayInd L K) ξ ^ r) /
          (∑ η ∈ unitSet3 L, rayInd L K η ^ r)) ∧
    (∀ (N k : ℕ), 1 ≤ k → ∀ (f : ZMod (3 ^ N) → ℝ),
      meanSq3 N (convPow3 N k f) = ∑ ξ : ZMod (3 ^ N), fMagSq3 N f ξ ^ k) ∧
    (∀ (N r : ℕ), 1 ≤ r → ∀ (f : ZMod (3 ^ N) → ℝ) (M : ℝ),
      (∀ ξ ∈ unitSet3 N, fMagSq3 N f ξ ≤ M) →
      shellL2r3 N r f ≤ M ^ (r - 1) * shellL2r3 N 1 f) := by
  have h1 := exact_1d_phase_twisted_walk_formal_barrier_60_and_cramer_ld_separation
  have h2 := two_step_phase_grouped_kernel_p2_and_formal_barrier_61
  have h3 := formal_barrier_62_p2_v_min_invariance_and_lr_island_ray_obstruction
  have h4 := exact_all_k_convolution_power_parseval_and_l2r_fourier_shell_decay
  refine ⟨fun v p hp0 hp1 L f ξ => (h1.1 v p hp0 hp1 L f ξ).1, ?_,
    ⟨h1.2.2.2.1, h1.2.2.2.2.1.2.2, h1.2.2.2.2.2⟩,
    fun v p hp0 hp1 L hL S hS Ψ hΨ => (h2.2.2.2.1 v p hp0 hp1 L hL S hS Ψ hΨ).2.2.2,
    fun v1 v2 p L hL S r x => (h3.1 v1 v2 p L hL S r x).2, ?_,
    fun N k hk f => (h4.2.2.1 N k hk f).2, h4.2.2.2⟩
  · intro v_min p hp0 hp1 ε hε
    rcases h1.2.1 v_min p hp0 hp1 ε hε with ⟨M0, L0, h⟩
    refine ⟨M0, L0, fun L hL M hM => ?_⟩
    rcases h L hL M hM with ⟨ξ, hξ, hlt, hle, hle1⟩
    exact ⟨ξ, hξ, lt_of_lt_of_le hlt hle, hle1⟩
  · intro v_min p hp0 hp1 r hr ε hε
    rcases h3.2 v_min p hp0 hp1 r hr ε hε with ⟨S0, L0, K, hK, h⟩
    exact ⟨S0, L0, K, hK, fun L hL S hS => (h L hL S hS).2⟩

end WallOnePhaseTwistedWalkBarriers60To62TwoStepKernelP2AndL2pFourierDecay

end
