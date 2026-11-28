module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Function-Field Collatz Global Termination on `𝔽_2[t]`, Non-Linear `t`-Adic Conjugacy, `𝔽_3[t]` Cycle Contrasts, and Cyclotomic `ℤ[ζ_8]` Conjugate Pell-Unit Collatz with Rigorous Multi-Embedding Lyapunov No-Go

This self-contained module develops both the function-field Collatz theory over `𝔽_2[t]` and
`𝔽_3[t]` (Report BR `[BR3]`) and the 4-dimensional cyclotomic ring `ℤ[ζ_8]` conjugate
Pell-unit Collatz dynamical system `T_{1 - √2}` (Report BQ `[BQ3]`) using strictly standard
Lean foundations (`{propext, Classical.choice, Quot.sound}`), purely finite constructions, and
default compiler limits:

1. **Part 1 — Exact Global Termination Theorem on `𝔽_2[t]` (`m(t) = t + 1`, Hicks–Mullen–Yucas–Zavislak)**:
   - Compressed function-field Collatz map `f2CollatzStep` on `Polynomial (ZMod 2)`:
     `T(f) = f.divX` if `f(0) = 0`, else `((X + 1) * f + 1).divX`.
   - Exact odd-step identity `T(1 + g) = 1 + (X + 1) * g.divX` preserving `natDegree` while
     dropping the `X`-adic valuation `polyValX g` by EXACTLY `1`, forcing an even degree drop
     `natDegree (T^[r + 1] f) = d - 1` after `r = polyValX (f + 1) ≤ d` odd steps.
   - **Global Termination Theorem**: for EVERY nonzero `f : Polynomial (ZMod 2)`,
     `∃ k ≤ f.natDegree * (f.natDegree + 3) / 2, (f2CollatzStep^[k]) f = 1`, with `{1}` the
     unique nonzero cycle, sharp maximal consecutive odd run `= d` attained by `X^d + 1`, and
     exact certified maximal stopping times for `d = 0..8` (`0, 2, 4, 7, 9, 13, 15, 18, 21`)
     via the exact bit-vector isomorphism `f2PolyOfNat` ↔ `natOfF2Poly`.
2. **Part 2 — Exact `t`-Adic Conjugacy `Φ_{𝔽_2}` (Bijective Isometry Yet Strictly Non-Linear!) & Phase Contrasts**:
   - The `k`-step parity map `f2ParityWord k : (Fin k → ZMod 2) → (Fin k → ZMod 2)` is a
     **bijection** preserving exact `t`-adic valuation (`∀ j < k, f.coeff j = g.coeff j ↔ f2ParityWord k f = f2ParityWord k g`),
     YET is **strictly non-`𝔽_2`-linear** for ALL `k ≥ 3` (`Φ_k(1 + X) ≠ Φ_k(1) + Φ_k(X)`!).
   - **Phase Contrasts**:
     * On `𝔽_2[t]` with degree-`2` multiplier `X^2 + X + 1`, certified `4`-cycle `[1, 1 + X, X^2, X]`
       and disjoint `8`-cycle starting at `1 + X^2` (completely disjoint from `{0, 1}`).
     * On `𝔽_3[t]` (`Polynomial (ZMod 3)`), because `1 + 1 = 2 ≠ 0` breaks the `𝔽_2` drop,
       certified period-`3` (`1 + X^2`) and period-`9` (`1 + X^6`) cycles for `m(t) = t + 1`,
       and period-`2` (`1`), period-`6` (`1 + X^2`), and period-`18` (`1 + X^6`) cycles for
       `m(t) = 2 t + 1`!
3. **Part 3 — Cyclotomic Ring `ℤ[ζ_8]` (`ζ_8^4 = -1`), Ramified Prime `π = 1 - ζ_8`, & Conjugate Pell-Unit Collatz `T_{1 - √2}`**:
   - Concrete `CommRing` `Zeta8`, exact algebraic norm `normZ8`, exact two Archimedean
     embeddings `emb0Sq, emb1Sq, emb0, emb1 : Zeta8 → ℝ` (`emb0Sq * emb1Sq = normZ8`),
     Pell units `pellUnit = 1 + √2` & `pellConj = 1 - √2` (`pellUnit * pellConj = -1`),
     ramified prime `piZ8 = 1 - ζ_8` (`normZ8 piZ8 = 2`, `piZ8 ∣ x ↔ parityZ8 x = 0`), and
     exact division `divPi`.
   - **Exact Fixed-Point Miracle**: `piZ8 - pellConj = -zeta8^3` (root of unity!) ⇒
     `z8CollatzStep pellConj zeta8 = zeta8`, exact balanced embedding contraction product
     `emb0Sq (1/π) * emb0Sq ((1-√2)/π) = 1/2 = emb1Sq (1/π) * emb1Sq ((1-√2)/π)`, and all
     **4 exact periodic orbits** of lengths `[1, 1, 2, 3]`.
4. **Part 4 — Rigorous Multi-Embedding Lyapunov No-Go Theorem for `T_{1 - √2}`**:
   - Unconditional proofs for all three adversarial families (`pellUnit^m * piZ8^k`,
     `zeta8 + pellConj^m * piZ8^k`, and `pellUnit^m`), ruling out EVERY fixed-horizon `k`-step
     Archimedean (`|σ_0|`, `|σ_1|`, `max`, `L^p` for all `p > 0`, clamped product) and
     algebraic-norm Lyapunov termination certificate outside ANY finite box!
5. **Part 5 — Master Capstone**: `function_field_and_cyclotomic_collatz_master`.
-/

@[expose] public section

namespace FunctionFieldAndCyclotomicCollatz

open scoped Classical
open Polynomial

/-!
===============================================================================
PART 1: EXACT GLOBAL TERMINATION THEOREM ON `𝔽_2[t]` (`m(t) = t + 1`)
===============================================================================
-/

section Part1F2GlobalTermination

/-- Compressed function-field Collatz map on `𝔽_2[t] = Polynomial (ZMod 2)` with general
multiplier `m` (`m(0) = 1`): `T_m(f) = f / t` if `f(0) = 0`, else `(m * f + 1) / t`. -/
noncomputable def f2CollatzStepM (m f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  if f.coeff 0 = 0 then f.divX else (m * f + 1).divX

/-- Standard Hicks–Mullen–Yucas–Zavislak function-field Collatz map on `𝔽_2[t]` (`m(t) = t + 1`):
`T(f) = f / t` if `f(0) = 0`, else `((t + 1) * f + 1) / t`. -/
noncomputable def f2CollatzStep (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  f2CollatzStepM (X + 1) f

/-- `X`-adic valuation `v_t(f)` of a polynomial `f : Polynomial R`:
least `k : ℕ` with `f.coeff k ≠ 0` when `f ≠ 0`, and `0` when `f = 0`. -/
noncomputable def polyValX {R : Type*} [Semiring R] (f : Polynomial R) : ℕ :=
  if h : f ≠ 0 then
    Nat.find (show ∃ k : ℕ, f.coeff k ≠ 0 from ⟨f.natDegree, Polynomial.leadingCoeff_ne_zero.mpr h⟩)
  else 0

theorem polyValX_zero {R : Type*} [Semiring R] : polyValX (0 : Polynomial R) = 0 := by
  unfold polyValX
  simp

theorem coeff_polyValX_ne_zero {R : Type*} [Semiring R] {f : Polynomial R} (hf : f ≠ 0) :
    f.coeff (polyValX f) ≠ 0 := by
  unfold polyValX
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  exact Nat.find_spec (show ∃ k : ℕ, f.coeff k ≠ 0 from ⟨f.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hf⟩)

theorem coeff_eq_zero_of_lt_polyValX {R : Type*} [Semiring R] {f : Polynomial R}
    {j : ℕ} (hj : j < polyValX f) : f.coeff j = 0 := by
  by_cases hf : f ≠ 0
  · unfold polyValX at hj
    rw [dite_eq_left_of_eq_true (eq_true hf)] at hj
    by_contra hne
    exact Nat.find_min _ hj hne
  · push Not at hf; subst hf; simp

theorem polyValX_le_natDegree {R : Type*} [Semiring R] {f : Polynomial R} (hf : f ≠ 0) :
    polyValX f ≤ f.natDegree := by
  unfold polyValX
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  exact Nat.find_min' _ (Polynomial.leadingCoeff_ne_zero.mpr hf)

theorem polyValX_eq_of_coeff {R : Type*} [Semiring R] {f : Polynomial R} {v : ℕ}
    (hv : f.coeff v ≠ 0) (hmin : ∀ j < v, f.coeff j = 0) : polyValX f = v := by
  have hf : f ≠ 0 := fun h0 => hv (by rw [h0, Polynomial.coeff_zero])
  unfold polyValX
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  refine le_antisymm (Nat.find_min' _ hv) ?_
  by_contra hlt
  exact Nat.find_spec (show ∃ k : ℕ, f.coeff k ≠ 0 from ⟨f.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hf⟩)
    (hmin _ (by omega))

theorem one_le_polyValX_of_coeff_zero {R : Type*} [Semiring R] {f : Polynomial R}
    (hf : f ≠ 0) (h0 : f.coeff 0 = 0) : 1 ≤ polyValX f := by
  by_contra hlt
  have hv0 : polyValX f = 0 := by omega
  have hne := coeff_polyValX_ne_zero hf
  rw [hv0] at hne
  exact hne h0

/-- Exact `divX` properties for polynomials with `f.coeff 0 = 0` and `f ≠ 0`. -/
theorem divX_spec_of_coeff_zero {R : Type*} [CommSemiring R] {f : Polynomial R}
    (hf : f ≠ 0) (h0 : f.coeff 0 = 0) :
    X * f.divX = f ∧
    f.divX ≠ 0 ∧
    1 ≤ f.natDegree ∧
    f.divX.natDegree = f.natDegree - 1 ∧
    polyValX f.divX = polyValX f - 1 := by
  have hmul : X * f.divX = f := by
    have h := Polynomial.divX_mul_X_add f
    rw [h0, map_zero, add_zero] at h
    rw [mul_comm]
    exact h
  have hdiv_ne : f.divX ≠ 0 := by
    intro h0'; rw [h0', mul_zero] at hmul; exact hf hmul.symm
  have hdeg1 : 1 ≤ f.natDegree := by
    by_contra hlt
    have hd0 : f.natDegree = 0 := by omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hf
    rw [Polynomial.leadingCoeff, hd0] at hlc
    exact hlc h0
  have hdeg_div : f.divX.natDegree = f.natDegree - 1 := by
    have hle1 : f.divX.natDegree ≤ f.natDegree - 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hge1 : f.natDegree - 1 ≤ f.divX.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_divX, Nat.sub_add_cancel hdeg1]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf
    exact le_antisymm hle1 hge1
  have hv1 : 1 ≤ polyValX f := one_le_polyValX_of_coeff_zero hf h0
  have hval : polyValX f.divX = polyValX f - 1 := by
    apply polyValX_eq_of_coeff
    · rw [Polynomial.coeff_divX, Nat.sub_add_cancel hv1]
      exact coeff_polyValX_ne_zero hf
    · intro j hj
      rw [Polynomial.coeff_divX]
      exact coeff_eq_zero_of_lt_polyValX (by omega)
  exact ⟨hmul, hdiv_ne, hdeg1, hdeg_div, hval⟩

private theorem divX_X_mul {R : Type*} [Semiring R] (h : Polynomial R) :
    (X * h).divX = h := by
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- Multiplication by `X + 1` increases `natDegree` by `1` and preserves `polyValX`! -/
theorem mul_X_add_one_natDegree_and_val {h : Polynomial (ZMod 2)} (hh : h ≠ 0) :
    (X + 1) * h ≠ 0 ∧
    ((X + 1) * h).natDegree = h.natDegree + 1 ∧
    polyValX ((X + 1) * h) = polyValX h := by
  have hXp1_monic : (X + 1 : Polynomial (ZMod 2)).Monic := Polynomial.monic_X_add_C 1
  have hlc_ne : (X + 1 : Polynomial (ZMod 2)).leadingCoeff * h.leadingCoeff ≠ 0 := by
    rw [hXp1_monic.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hh
  have hne : (X + 1) * h ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (by rw [Polynomial.leadingCoeff_mul' hlc_ne]; exact hlc_ne)
  have hdeg1 : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
  have hdeg : ((X + 1) * h).natDegree = h.natDegree + 1 := by
    rw [Polynomial.natDegree_mul' hlc_ne, hdeg1, add_comm]
  have hval : polyValX ((X + 1) * h) = polyValX h := by
    apply polyValX_eq_of_coeff
    · rw [add_mul, one_mul, Polynomial.coeff_add]
      by_cases hv0 : polyValX h = 0
      · rw [hv0, Polynomial.coeff_X_mul_zero, zero_add]
        exact hv0 ▸ coeff_polyValX_ne_zero hh
      · obtain ⟨u, hu⟩ : ∃ u, polyValX h = u + 1 := ⟨polyValX h - 1, by omega⟩
        rw [hu, Polynomial.coeff_X_mul, coeff_eq_zero_of_lt_polyValX (by omega), zero_add]
        exact hu ▸ coeff_polyValX_ne_zero hh
    · intro j hj
      rw [add_mul, one_mul, Polynomial.coeff_add, coeff_eq_zero_of_lt_polyValX hj, add_zero]
      cases j with
      | zero => exact Polynomial.coeff_X_mul_zero h
      | succ j =>
        rw [Polynomial.coeff_X_mul]
        exact coeff_eq_zero_of_lt_polyValX (by omega)
  exact ⟨hne, hdeg, hval⟩

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private theorem f2Poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n; rw [Polynomial.coeff_add, Polynomial.coeff_zero]; exact zmod2_add_self _

theorem f2CollatzStep_zero : f2CollatzStep 0 = 0 := by
  simp [f2CollatzStep, f2CollatzStepM]

theorem f2CollatzStep_one : f2CollatzStep 1 = 1 := by
  unfold f2CollatzStep f2CollatzStepM
  have h1 : (1 : Polynomial (ZMod 2)).coeff 0 ≠ 0 := by simp
  simp only [h1, ↓reduceIte]
  have heq : (X + 1 : Polynomial (ZMod 2)) * 1 + 1 = X * 1 := by
    rw [mul_one, mul_one, add_assoc]
    have h2 : (1 : Polynomial (ZMod 2)) + 1 = 0 := f2Poly_add_self 1
    rw [h2, add_zero]
  rw [heq, divX_X_mul]

/-- **Core 1-Line Odd-Step Identity on `𝔽_2[t]`**:
for ANY `f` with `f(0) ≠ 0` (`f(0) = 1`), writing `g := f + 1` (`g(0) = 0`),
`T(f) = 1 + (X + 1) * g.divX`! -/
theorem f2CollatzStep_odd_eq {f : Polynomial (ZMod 2)} (hf0 : f.coeff 0 ≠ 0) :
    f2CollatzStep f = 1 + (X + 1) * (f + 1).divX := by
  unfold f2CollatzStep f2CollatzStepM
  simp only [hf0, ↓reduceIte]
  have hg0 : (f + 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, zmod2_eq_one_of_ne_zero hf0]
    decide
  have hXg : X * (f + 1).divX = f + 1 := by
    have h := Polynomial.divX_mul_X_add (f + 1)
    rw [hg0, map_zero, add_zero, mul_comm] at h
    exact h
  have hf_eq : f = 1 + X * (f + 1).divX := by
    rw [hXg, show 1 + (f + 1) = f + (1 + 1) by ring, f2Poly_add_self 1, add_zero]
  have hexp : (X + 1) * f + 1 = X * (1 + (X + 1) * (f + 1).divX) := by
    conv_lhs => rw [hf_eq]
    have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := f2Poly_add_self 1
    calc (X + 1) * (1 + X * (f + 1).divX) + 1
        = X + (1 + 1) + X * ((X + 1) * (f + 1).divX) := by ring
      _ = X + 0 + X * ((X + 1) * (f + 1).divX) := by rw [h11]
      _ = X * (1 + (X + 1) * (f + 1).divX) := by ring
  rw [hexp, divX_X_mul]

/-- Exact 1-step valuation drop on odd `f ≠ 1`:
`natDegree (T f) = natDegree f` AND `polyValX (T f + 1) = polyValX (f + 1) - 1`! -/
theorem f2CollatzStep_odd_drop {f : Polynomial (ZMod 2)} (hf0 : f.coeff 0 ≠ 0) (hf1 : f ≠ 1) :
    let g := f + 1
    g ≠ 0 ∧ g.coeff 0 = 0 ∧ 1 ≤ polyValX g ∧ polyValX g ≤ f.natDegree ∧
    f2CollatzStep f + 1 = (X + 1) * g.divX ∧
    f2CollatzStep f ≠ 0 ∧
    (f2CollatzStep f).natDegree = f.natDegree ∧
    polyValX (f2CollatzStep f + 1) = polyValX g - 1 := by
  intro g
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hf1
    have : f = g + 1 := by dsimp only [g]; rw [add_assoc, f2Poly_add_self 1, add_zero]
    rw [this, h0, zero_add]
  have hg0 : g.coeff 0 = 0 := by
    dsimp only [g]
    rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, zmod2_eq_one_of_ne_zero hf0]
    decide
  have ⟨_, hdiv_ne, hg_deg1, hdiv_deg, hdiv_val⟩ := divX_spec_of_coeff_zero hg_ne hg0
  have hdeg_fg : g.natDegree = f.natDegree := by
    have h1 : f = g + 1 := by dsimp only [g]; rw [add_assoc, f2Poly_add_self 1, add_zero]
    symm
    rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    rw [Polynomial.natDegree_one]; omega
  have hv_ge1 : 1 ≤ polyValX g := one_le_polyValX_of_coeff_zero hg_ne hg0
  have hv_le : polyValX g ≤ f.natDegree := hdeg_fg ▸ polyValX_le_natDegree hg_ne
  have hT_add1 : f2CollatzStep f + 1 = (X + 1) * g.divX := by
    rw [f2CollatzStep_odd_eq hf0]
    calc 1 + (X + 1) * g.divX + 1 = (1 + 1) + (X + 1) * g.divX := by ring
      _ = 0 + (X + 1) * g.divX := by rw [f2Poly_add_self 1]
      _ = (X + 1) * g.divX := zero_add _
  have ⟨hXg_ne, hXg_deg, hXg_val⟩ := mul_X_add_one_natDegree_and_val hdiv_ne
  have hXg_deg' : ((X + 1) * g.divX).natDegree = f.natDegree := by
    rw [hXg_deg, hdiv_deg, hdeg_fg]; omega
  have hT_deg : (f2CollatzStep f).natDegree = f.natDegree := by
    have hT_eq : f2CollatzStep f = (X + 1) * g.divX + 1 := by
      rw [f2CollatzStep_odd_eq hf0, add_comm]
    rw [hT_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hXg_deg'
    · rw [Polynomial.natDegree_one, hXg_deg']; omega
  have hT_ne : f2CollatzStep f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hT_deg
    omega
  have hT_val : polyValX (f2CollatzStep f + 1) = polyValX g - 1 := by
    rw [hT_add1, hXg_val, hdiv_val]
  exact ⟨hg_ne, hg0, hv_ge1, hv_le, hT_add1, hT_ne, hT_deg, hT_val⟩

/-- Exact degree non-increase of `f2CollatzStep`: `natDegree (T f) ≤ natDegree f` for ALL `f`. -/
theorem f2CollatzStep_natDegree_le (f : Polynomial (ZMod 2)) :
    (f2CollatzStep f).natDegree ≤ f.natDegree := by
  by_cases hf0 : f.coeff 0 = 0
  · by_cases hfz : f = 0
    · subst hfz; simp [f2CollatzStep_zero]
    · unfold f2CollatzStep f2CollatzStepM
      simp only [hf0, ↓reduceIte]
      have h := (divX_spec_of_coeff_zero hfz hf0).2.2.2.1
      omega
  · by_cases hf1 : f = 1
    · subst hf1; simp [f2CollatzStep_one]
    · exact (f2CollatzStep_odd_drop hf0 hf1).2.2.2.2.2.2.1.le

/-- **Exact `r`-Step Odd-Run & Even-Drop Theorem on `𝔽_2[t]`**:
for ANY odd `f ≠ 1` with `d := f.natDegree ≥ 1` and `r := polyValX (f + 1)` (`1 ≤ r ≤ d`):
1. For EVERY `j < r`: `(T^[j] f).coeff 0 ≠ 0`, `(T^[j] f).natDegree = d`, and `polyValX (T^[j] f + 1) = r - j`,
2. At `j = r`: `(T^[r] f).coeff 0 = 0`, `T^[r] f ≠ 0`, and `(T^[r] f).natDegree = d`,
3. At `j = r + 1`: `T^[r + 1] f ≠ 0` AND **`(T^[r + 1] f).natDegree = d - 1`**! -/
theorem f2CollatzStep_odd_run_and_drop {f : Polynomial (ZMod 2)} (hf0 : f.coeff 0 ≠ 0) (hf1 : f ≠ 1) :
    let r := polyValX (f + 1)
    1 ≤ r ∧ r ≤ f.natDegree ∧
    (∀ j < r, ((f2CollatzStep^[j]) f).coeff 0 ≠ 0 ∧
      ((f2CollatzStep^[j]) f).natDegree = f.natDegree ∧
      polyValX ((f2CollatzStep^[j]) f + 1) = r - j) ∧
    ((f2CollatzStep^[r]) f).coeff 0 = 0 ∧
    (f2CollatzStep^[r]) f ≠ 0 ∧
    ((f2CollatzStep^[r]) f).natDegree = f.natDegree ∧
    (f2CollatzStep^[r + 1]) f ≠ 0 ∧
    ((f2CollatzStep^[r + 1]) f).natDegree = f.natDegree - 1 := by
  intro r
  have h1 := f2CollatzStep_odd_drop hf0 hf1
  have hr1 : 1 ≤ r := h1.2.2.1
  have hrd : r ≤ f.natDegree := h1.2.2.2.1
  have hrun : ∀ j ≤ r,
      (f2CollatzStep^[j]) f ≠ 0 ∧
      ((f2CollatzStep^[j]) f).natDegree = f.natDegree ∧
      polyValX ((f2CollatzStep^[j]) f + 1) = r - j ∧
      (j < r → ((f2CollatzStep^[j]) f).coeff 0 ≠ 0) ∧
      (j = r → ((f2CollatzStep^[j]) f).coeff 0 = 0) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun h0 => hf0 (by simp only [Function.iterate_zero, id_eq] at h0; rw [h0, Polynomial.coeff_zero]),
        rfl, by simp only [Function.iterate_zero, id_eq, Nat.sub_zero]; rfl,
        fun _ => hf0, fun h => by omega⟩
    | succ j ih =>
      have hprev := ih (by omega)
      have hp_odd : ((f2CollatzStep^[j]) f).coeff 0 ≠ 0 := hprev.2.2.2.1 (by omega)
      have hp_ne1 : (f2CollatzStep^[j]) f ≠ 1 := by
        intro h1'
        have hdeg0 : ((f2CollatzStep^[j]) f).natDegree = 0 := by rw [h1', Polynomial.natDegree_one]
        omega
      have hstep := f2CollatzStep_odd_drop hp_odd hp_ne1
      rw [Function.iterate_succ_apply']
      have hval_eq : polyValX (f2CollatzStep ((f2CollatzStep^[j]) f) + 1) = r - (j + 1) := by
        rw [hstep.2.2.2.2.2.2.2, hprev.2.2.1]; omega
      refine ⟨hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1.trans hprev.2.1, hval_eq, ?_, ?_⟩
      · intro hj1
        have hval_pos : 0 < polyValX (f2CollatzStep ((f2CollatzStep^[j]) f) + 1) := by omega
        have h0_add : (f2CollatzStep ((f2CollatzStep^[j]) f) + 1).coeff 0 = 0 :=
          coeff_eq_zero_of_lt_polyValX hval_pos
        rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero] at h0_add
        intro hc0; rw [hc0, zero_add] at h0_add; exact one_ne_zero h0_add
      · intro hjr
        have hval0 : polyValX (f2CollatzStep ((f2CollatzStep^[j]) f) + 1) = 0 := by omega
        have hadd_ne : f2CollatzStep ((f2CollatzStep^[j]) f) + 1 ≠ 0 := by
          rw [hstep.2.2.2.2.1]
          exact (mul_X_add_one_natDegree_and_val (divX_spec_of_coeff_zero hstep.1 hstep.2.1).2.1).1
        have hc_ne : (f2CollatzStep ((f2CollatzStep^[j]) f) + 1).coeff 0 ≠ 0 := by
          rw [← hval0]; exact coeff_polyValX_ne_zero hadd_ne
        have hc1 : (f2CollatzStep ((f2CollatzStep^[j]) f) + 1).coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc_ne
        rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero] at hc1
        by_contra hne0
        rw [zmod2_eq_one_of_ne_zero hne0] at hc1
        exact absurd hc1 (by decide)
  have hfinal := hrun r le_rfl
  have hr_even : ((f2CollatzStep^[r]) f).coeff 0 = 0 := hfinal.2.2.2.2 rfl
  have hdrop_step : (f2CollatzStep^[r + 1]) f = ((f2CollatzStep^[r]) f).divX := by
    rw [Function.iterate_succ_apply']
    have hev : ∀ g : Polynomial (ZMod 2), g.coeff 0 = 0 → f2CollatzStep g = g.divX := by
      intro g hg; unfold f2CollatzStep f2CollatzStepM; simp only [hg, ↓reduceIte]
    exact hev _ hr_even
  have hdiv := divX_spec_of_coeff_zero hfinal.1 hr_even
  refine ⟨hr1, hrd, fun j hj => ⟨(hrun j hj.le).2.2.2.1 hj, (hrun j hj.le).2.1, (hrun j hj.le).2.2.1⟩,
    hr_even, hfinal.1, hfinal.2.1, hdrop_step ▸ hdiv.2.1, ?_⟩
  rw [hdrop_step, hdiv.2.2.2.1, hfinal.2.1]

/-- **HEADLINE THEOREM (`f2Collatz_global_termination`, Hicks–Mullen–Yucas–Zavislak)**:
for EVERY nonzero `f : Polynomial (ZMod 2)`:
1. `∃ k ≤ f.natDegree * (f.natDegree + 3) / 2, (f2CollatzStep^[k]) f = 1`,
2. **Unique Nonzero Cycle**: if `p ≥ 1` and `(f2CollatzStep^[p]) f = f`, then `f = 1`! -/
theorem f2Collatz_global_termination {f : Polynomial (ZMod 2)} (hf : f ≠ 0) :
    (∃ k : ℕ, k ≤ f.natDegree * (f.natDegree + 3) / 2 ∧ (f2CollatzStep^[k]) f = 1) ∧
    (∀ p : ℕ, 1 ≤ p → (f2CollatzStep^[p]) f = f → f = 1) := by
  have hterm : ∀ d : ℕ, ∀ g : Polynomial (ZMod 2), g ≠ 0 → g.natDegree = d →
      ∃ k : ℕ, k ≤ d * (d + 3) / 2 ∧ (f2CollatzStep^[k]) g = 1 := by
    intro d
    induction d with
    | zero =>
      intro g hg hdeg0
      have hg1 : g = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc_ne : g.coeff 0 ≠ 0 := by
          intro h0; apply hg; rw [hC, h0, map_zero]
        rw [hC, zmod2_eq_one_of_ne_zero hc_ne, map_one]
      exact ⟨0, by decide, by simpa using hg1⟩
    | succ d ih =>
      intro g hg hdeg
      have hquad : (d + 2) + d * (d + 3) / 2 = (d + 1) * (d + 1 + 3) / 2 := by
        have hev1 : 2 ∣ d * (d + 3) := by
          rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 3), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 2), by ring⟩
        have hev2 : 2 ∣ (d + 1) * (d + 1 + 3) := by
          rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + m + 1) * (m + 2), by ring⟩
          · exact ⟨(m + 1) * (2 * m + 5), by ring⟩
        rcases hev1 with ⟨q1, hq1⟩
        rcases hev2 with ⟨q2, hq2⟩
        have hq : d + 2 + q1 = q2 := by nlinarith
        omega
      by_cases hg0 : g.coeff 0 = 0
      · have hT : f2CollatzStep g = g.divX := by
          unfold f2CollatzStep f2CollatzStepM; simp only [hg0, ↓reduceIte]
        have hdiv := divX_spec_of_coeff_zero hg hg0
        rcases ih (f2CollatzStep g) (hT ▸ hdiv.2.1) (by rw [hT, hdiv.2.2.2.1, hdeg]; omega) with
          ⟨k, hk, h1⟩
        refine ⟨k + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, h1]
      · have hg_ne1 : g ≠ 1 := by
          intro h1'; rw [h1', Polynomial.natDegree_one] at hdeg; omega
        have hrun := f2CollatzStep_odd_run_and_drop hg0 hg_ne1
        set r := polyValX (g + 1)
        have hr_le : r ≤ d + 1 := by
          have := hrun.2.1; omega
        rcases ih ((f2CollatzStep^[r + 1]) g) hrun.2.2.2.2.2.2.1
            (by rw [hrun.2.2.2.2.2.2.2, hdeg]; omega) with ⟨k, hk, h1⟩
        refine ⟨k + (r + 1), by omega, ?_⟩
        rw [Function.iterate_add_apply, h1]
  have hreach := hterm f.natDegree f hf rfl
  refine ⟨hreach, fun p hp hper => ?_⟩
  rcases hreach with ⟨k, _, hk1⟩
  have hfix : ∀ n : ℕ, (f2CollatzStep^[n]) 1 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, f2CollatzStep_one]
  have hper_mul : ∀ m : ℕ, (f2CollatzStep^[m * p]) f = f := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have heq : (f2CollatzStep^[k * p]) f = 1 := by
    rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply, hk1, hfix]
  rw [hper_mul k] at heq
  exact heq

/-- **Sharp Maximal Consecutive Odd Run Theorem (`= d`, Attained Uniquely at `X^d + 1`)**:
1. No degree-`d` polynomial (`d ≥ 1`) has `d + 1` consecutive odd steps (every odd `f ≠ 1` hits
   an even polynomial within `≤ f.natDegree` steps).
2. For EVERY `d ≥ 1`, `X^d + 1` stays odd for all `j < d`, turns even at step `d`, and drops
   to degree `d - 1` at step `d + 1`! -/
theorem f2Collatz_sharp_max_odd_run {d : ℕ} (hd : 1 ≤ d) :
    (∀ f : Polynomial (ZMod 2), f.natDegree = d → f.coeff 0 ≠ 0 →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ ((f2CollatzStep^[r]) f).coeff 0 = 0) ∧
    (let f : Polynomial (ZMod 2) := X ^ d + 1;
      f.natDegree = d ∧
      (∀ j < d, ((f2CollatzStep^[j]) f).coeff 0 ≠ 0) ∧
      ((f2CollatzStep^[d]) f).coeff 0 = 0 ∧
      ((f2CollatzStep^[d + 1]) f).natDegree = d - 1) := by
  refine ⟨fun f hdeg hf0 => ?_, ?_⟩
  · have hf1 : f ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hdeg; omega
    have hrun := f2CollatzStep_odd_run_and_drop hf0 hf1
    exact ⟨polyValX (f + 1), hrun.1, hdeg ▸ hrun.2.1, hrun.2.2.2.1⟩
  · dsimp only
    set f : Polynomial (ZMod 2) := X ^ d + 1
    have hdeg : f.natDegree = d := by
      dsimp only [f]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow d
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
    have hf0 : f.coeff 0 ≠ 0 := by
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_one_zero]
      simp [show 0 ≠ d by omega]
    have hf1 : f ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hdeg; omega
    have hadd1 : f + 1 = X ^ d := by
      dsimp only [f]; rw [add_assoc, f2Poly_add_self 1, add_zero]
    have hval : polyValX (f + 1) = d := by
      rw [hadd1]
      apply polyValX_eq_of_coeff
      · rw [Polynomial.coeff_X_pow]; simp
      · intro j hj; rw [Polynomial.coeff_X_pow]; simp [show j ≠ d by omega]
    have hrun := f2CollatzStep_odd_run_and_drop hf0 hf1
    rw [hval, hdeg] at hrun
    exact ⟨hdeg, fun j hj => (hrun.2.2.1 j hj).1, hrun.2.2.2.1, hrun.2.2.2.2.2.2.2⟩

/-! ### Exact Bit-Vector Isomorphism `ℕ ≃ Polynomial (ZMod 2)` & Sharp Max Stopping Times (`d = 0..8`) -/

/-- Canonical bit-vector decoding `ℕ → Polynomial (ZMod 2)` (`∑_i bit_i(n) * X^i`). -/
noncomputable def f2PolyOfNat (n : ℕ) : Polynomial (ZMod 2) :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * f2PolyOfNat (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

theorem f2PolyOfNat_zero : f2PolyOfNat 0 = 0 := by
  unfold f2PolyOfNat; simp

theorem f2PolyOfNat_eq_add_X_mul (n : ℕ) :
    f2PolyOfNat n = Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * f2PolyOfNat (n / 2) := by
  by_cases h0 : n = 0
  · subst h0; simp [f2PolyOfNat_zero]
  · conv_lhs => unfold f2PolyOfNat
    simp only [h0, ↓reduceDIte]

theorem f2PolyOfNat_coeff (n k : ℕ) :
    (f2PolyOfNat n).coeff k = (((n / 2 ^ k) % 2 : ℕ) : ZMod 2) := by
  induction k generalizing n with
  | zero =>
    rw [f2PolyOfNat_eq_add_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, add_zero, pow_zero, Nat.div_one]
  | succ k ih =>
    rw [f2PolyOfNat_eq_add_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, ih (n / 2), Nat.div_div_eq_div_mul, ← pow_succ']

theorem f2PolyOfNat_injective : Function.Injective f2PolyOfNat := by
  intro a b hab
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · exact hb0.symm
      · exfalso
        have hmsb := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (Nat.log 2 b)) hab
        rw [f2PolyOfNat_zero, Polynomial.coeff_zero, f2PolyOfNat_coeff] at hmsb
        have hq1 : b / 2 ^ Nat.log 2 b = 1 := by
          have h1 : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 hb0
          have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
          have hpos : 0 < 2 ^ Nat.log 2 b := Nat.pow_pos (by decide)
          have hge1 : 1 ≤ b / 2 ^ Nat.log 2 b := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
          have hlt2 : b / 2 ^ Nat.log 2 b < 2 := by
            rw [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']; exact h2
          omega
        rw [hq1] at hmsb
        exact absurd hmsb (by decide)
    · have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hab
      rw [f2PolyOfNat_coeff, f2PolyOfNat_coeff, pow_zero, Nat.div_one, Nat.div_one] at hc0
      have hmod_eq : a % 2 = b % 2 := by
        have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · omega
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · omega
      have hdiv_eq : f2PolyOfNat (a / 2) = f2PolyOfNat (b / 2) := by
        ext k
        have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (k + 1)) hab
        rw [f2PolyOfNat_coeff, f2PolyOfNat_coeff, pow_succ', ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, ← f2PolyOfNat_coeff, ← f2PolyOfNat_coeff] at hc
        exact hc
      have hq := ih (a / 2) (by omega) hdiv_eq
      omega

/-- Exact inverse encoding `Polynomial (ZMod 2) → ℕ`. -/
noncomputable def natOfF2Poly (f : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).val * 2 ^ i

theorem f2PolyOfNat_natOfF2Poly (f : Polynomial (ZMod 2)) :
    f2PolyOfNat (natOfF2Poly f) = f := by
  ext k
  rw [f2PolyOfNat_coeff]
  have hbit : (natOfF2Poly f / 2 ^ k) % 2 = (f.coeff k).val := by
    -- Express `natOfF2Poly f` up to `N = max (f.natDegree + 1) (k + 1)`.
    set N : ℕ := max (f.natDegree + 1) (k + 1)
    have hsum_eq : natOfF2Poly f = ∑ i ∈ Finset.range N, (f.coeff i).val * 2 ^ i := by
      unfold natOfF2Poly
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hnot => ?_
      have hgt : f.natDegree < i := by simp only [Finset.mem_range] at hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
    rw [hsum_eq]
    have hsplit : ∑ i ∈ Finset.range N, (f.coeff i).val * 2 ^ i =
        (∑ i ∈ Finset.range k, (f.coeff i).val * 2 ^ i) +
        (f.coeff k).val * 2 ^ k +
        2 ^ (k + 1) * ∑ j ∈ Finset.range (N - (k + 1)), (f.coeff (j + (k + 1))).val * 2 ^ j := by
      have hkN : k + 1 ≤ N := le_max_right _ _
      have h1 := Finset.sum_range_add (fun i => (f.coeff i).val * 2 ^ i) (k + 1) (N - (k + 1))
      rw [Nat.add_sub_cancel' hkN, Finset.sum_range_succ] at h1
      rw [h1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = j + (k + 1) by omega, pow_add]; ring
    have hlow_all : ∀ m : ℕ, ∑ i ∈ Finset.range m, (f.coeff i).val * 2 ^ i < 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ']
        have hc_le : (f.coeff m).val ≤ 1 := by
          have := ZMod.val_lt (f.coeff m); omega
        have : (f.coeff m).val * 2 ^ m ≤ 2 ^ m := by
          simpa using Nat.mul_le_mul_right (2 ^ m) hc_le
        omega
    have hlow_lt := hlow_all k
    rw [hsplit]
    have hrew : (∑ i ∈ Finset.range k, (f.coeff i).val * 2 ^ i) + (f.coeff k).val * 2 ^ k +
          2 ^ (k + 1) * ∑ j ∈ Finset.range (N - (k + 1)), (f.coeff (j + (k + 1))).val * 2 ^ j =
        (∑ i ∈ Finset.range k, (f.coeff i).val * 2 ^ i) +
          2 ^ k * ((f.coeff k).val + 2 * ∑ j ∈ Finset.range (N - (k + 1)), (f.coeff (j + (k + 1))).val * 2 ^ j) := by
      rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlow_lt, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (ZMod.val_lt (f.coeff k))]
  rw [hbit, ZMod.natCast_zmod_val]

theorem f2PolyOfNat_bijective : Function.Bijective f2PolyOfNat :=
  ⟨f2PolyOfNat_injective, fun f => ⟨natOfF2Poly f, f2PolyOfNat_natOfF2Poly f⟩⟩

theorem f2PolyOfNat_natDegree {n : ℕ} (hn : n ≠ 0) :
    (f2PolyOfNat n).natDegree = Nat.log 2 n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hle : (f2PolyOfNat n).natDegree ≤ Nat.log 2 n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [f2PolyOfNat_coeff]
    have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega : n < 2 ^ k)]; simp
  have hge : Nat.log 2 n ≤ (f2PolyOfNat n).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [f2PolyOfNat_coeff]
    have hpos : 0 < 2 ^ Nat.log 2 n := Nat.pow_pos (by decide)
    have hq1 : n / 2 ^ Nat.log 2 n = 1 := by
      have hge1 : 1 ≤ n / 2 ^ Nat.log 2 n := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
      have hlt2 : n / 2 ^ Nat.log 2 n < 2 := by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']; exact h2
      omega
    rw [hq1]; decide
  exact le_antisymm hle hge

/-- Exact bit-vector Collatz step on `ℕ` (`T(n) = n / 2` if `n` even, else `(n ^^^ (n <<< 1) ^^^ 1) >>> 1`). -/
def f2CollatzBit (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n) ^^^ 1) / 2

theorem f2PolyOfNat_xor (a b : ℕ) :
    f2PolyOfNat (a ^^^ b) = f2PolyOfNat a + f2PolyOfNat b := by
  ext k
  rw [Polynomial.coeff_add, f2PolyOfNat_coeff, f2PolyOfNat_coeff, f2PolyOfNat_coeff]
  have hbit : ∀ x : ℕ, (x / 2 ^ k) % 2 = if x.testBit k then 1 else 0 := fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (x / 2 ^ k) % 2 = 1
    · simp [h1]
    · simp [h1]; omega
  rw [hbit (a ^^^ b), hbit a, hbit b, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem f2PolyOfNat_two_mul (n : ℕ) :
    f2PolyOfNat (2 * n) = Polynomial.X * f2PolyOfNat n := by
  rw [f2PolyOfNat_eq_add_X_mul (2 * n), Nat.mul_mod_right, Nat.mul_div_cancel_left n (by decide)]
  simp

theorem f2PolyOfNat_one : f2PolyOfNat 1 = 1 := by
  rw [f2PolyOfNat_eq_add_X_mul 1]; simp [f2PolyOfNat_zero]

/-- Exact conjugacy between `f2CollatzBit` on `ℕ` and `f2CollatzStep` on `Polynomial (ZMod 2)`! -/
theorem f2PolyOfNat_f2CollatzBit (n : ℕ) :
    f2PolyOfNat (f2CollatzBit n) = f2CollatzStep (f2PolyOfNat n) := by
  unfold f2CollatzBit f2CollatzStep f2CollatzStepM
  have hc0 : (f2PolyOfNat n).coeff 0 = ((n % 2 : ℕ) : ZMod 2) := by
    rw [f2PolyOfNat_coeff, pow_zero, Nat.div_one]
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte, hc0, Nat.cast_zero]
    rw [f2PolyOfNat_eq_add_X_mul n, hn, Nat.cast_zero, map_zero, zero_add, divX_X_mul]
  · have hmod1 : n % 2 = 1 := by omega
    have hne : (f2PolyOfNat n).coeff 0 ≠ 0 := by rw [hc0, hmod1]; decide
    simp only [hn, hne, ↓reduceIte]
    have hxor_poly : f2PolyOfNat (n ^^^ (2 * n) ^^^ 1) = (X + 1) * f2PolyOfNat n + 1 := by
      rw [f2PolyOfNat_xor, f2PolyOfNat_xor, f2PolyOfNat_two_mul, f2PolyOfNat_one]
      ring
    have hxor_even : (n ^^^ (2 * n) ^^^ 1) % 2 = 0 := by
      have h0 : ∀ x : ℕ, x % 2 = if x.testBit 0 then 1 else 0 := fun x => by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
        by_cases h1 : x % 2 = 1
        · simp [h1]
        · simp [h1]; omega
      rw [h0, Nat.testBit_xor, Nat.testBit_xor]
      have ha0 : n.testBit 0 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, hmod1]; decide
      have h2n0 : (2 * n).testBit 0 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mul_mod_right]; decide
      have h10 : (1 : ℕ).testBit 0 = true := by decide
      rw [ha0, h2n0, h10]; decide
    rw [← hxor_poly, f2PolyOfNat_eq_add_X_mul (n ^^^ (2 * n) ^^^ 1), hxor_even,
      Nat.cast_zero, map_zero, zero_add, divX_X_mul]

theorem f2PolyOfNat_f2CollatzBit_iter (k n : ℕ) :
    f2PolyOfNat ((f2CollatzBit^[k]) n) = (f2CollatzStep^[k]) (f2PolyOfNat n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f2PolyOfNat_f2CollatzBit]

/-- Exact total stopping time of bit-vector `n` under `f2CollatzBit` (bounded by `fuel`). -/
def f2StopTimeFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + f2StopTimeFuel fuel (f2CollatzBit n)

theorem f2StopTimeFuel_spec (fuel n : ℕ) (hreach : (f2CollatzBit^[f2StopTimeFuel fuel n]) n = 1) :
    (f2CollatzStep^[f2StopTimeFuel fuel n]) (f2PolyOfNat n) = 1 := by
  rw [← f2PolyOfNat_f2CollatzBit_iter, hreach, f2PolyOfNat_one]

/-- Depth-`d` balanced binary-tree checker over `[base, base + 2^d)` (recursion depth = `d`!). -/
private def checkPow2Range : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, P => P base
  | d + 1, base, P => checkPow2Range d base P && checkPow2Range d (base + 2 ^ d) P

private theorem checkPow2Range_spec (d base : ℕ) (P : ℕ → Bool)
    (h : checkPow2Range d base P = true) : ∀ i < 2 ^ d, P (base + i) = true := by
  induction d generalizing base with
  | zero =>
    intro i hi
    simp only [pow_zero] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [checkPow2Range] using h
  | succ d ih =>
    unfold checkPow2Range at h
    rw [Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < 2 ^ d
    · exact ih base h.1 i hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hsub : i - 2 ^ d < 2 ^ d := by omega
      have hres := ih (base + 2 ^ d) h.2 (i - 2 ^ d) hsub
      rwa [show base + 2 ^ d + (i - 2 ^ d) = base + i by omega] at hres

/-- Fast single-pass checker: does `n` reach `1` in `≤ m` steps under `f2CollatzBit`? -/
private def f2ReachesOneWithin : ℕ → ℕ → Bool
  | 0, n => n == 1
  | m + 1, n => (n == 1) || f2ReachesOneWithin m (f2CollatzBit n)

private theorem f2ReachesOneWithin_spec (m n : ℕ) (h : f2ReachesOneWithin m n = true) :
    ∃ k ≤ m, (f2CollatzBit^[k]) n = 1 := by
  induction m generalizing n with
  | zero =>
    unfold f2ReachesOneWithin at h
    exact ⟨0, le_rfl, by simpa using beq_iff_eq.mp h⟩
  | succ m ih =>
    unfold f2ReachesOneWithin at h
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrec
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · rcases ih (f2CollatzBit n) hrec with ⟨k, hk, h1⟩
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- Fast single-pass exact stopping-time witness check: `n` does NOT hit `1` in `< m` steps and hits `1` at `m`! -/
private def f2ExactStopCheck : ℕ → ℕ → Bool
  | 0, n => n == 1
  | m + 1, n => (n != 1) && f2ExactStopCheck m (f2CollatzBit n)

private theorem f2ExactStopCheck_spec (m n : ℕ) (h : f2ExactStopCheck m n = true) :
    (f2CollatzBit^[m]) n = 1 ∧ ∀ j < m, (f2CollatzBit^[j]) n ≠ 1 := by
  induction m generalizing n with
  | zero =>
    unfold f2ExactStopCheck at h
    exact ⟨by simpa using beq_iff_eq.mp h, fun j hj => by omega⟩
  | succ m ih =>
    unfold f2ExactStopCheck at h
    rw [Bool.and_eq_true, bne_iff_ne] at h
    have ⟨hreach, hprev⟩ := ih (f2CollatzBit n) h.2
    refine ⟨by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j => rw [Function.iterate_succ_apply]; exact hprev j (by omega)

private theorem f2MaxStopTime_of_balanced_check {d m w : ℕ}
    (hall : checkPow2Range d (2 ^ d) (f2ReachesOneWithin m) = true)
    (hw_lo : 2 ^ d ≤ w) (hw_hi : w < 2 ^ (d + 1))
    (hw_ex : f2ExactStopCheck m w = true) :
    (∀ f : Polynomial (ZMod 2), f ≠ 0 → f.natDegree = d →
      ∃ k ≤ m, (f2CollatzStep^[k]) f = 1) ∧
    (∃ f : Polynomial (ZMod 2), f ≠ 0 ∧ f.natDegree = d ∧
      (f2CollatzStep^[m]) f = 1 ∧ ∀ j < m, (f2CollatzStep^[j]) f ≠ 1) := by
  have hall' := checkPow2Range_spec d (2 ^ d) (f2ReachesOneWithin m) hall
  refine ⟨fun f hf hdeg => ?_, ?_⟩
  · set n := natOfF2Poly f
    have hfn : f2PolyOfNat n = f := f2PolyOfNat_natOfF2Poly f
    have hn0 : n ≠ 0 := fun h0 => hf (by rw [← hfn, h0, f2PolyOfNat_zero])
    have hlog : Nat.log 2 n = d := by rw [← f2PolyOfNat_natDegree hn0, hfn, hdeg]
    have hlo : 2 ^ d ≤ n := hlog ▸ Nat.pow_log_le_self 2 hn0
    have hhi : n < 2 ^ (d + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) n
    have hsub_lt : n - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hhi; omega
    have hchk := hall' (n - 2 ^ d) hsub_lt
    rw [Nat.add_sub_cancel' hlo] at hchk
    rcases f2ReachesOneWithin_spec m n hchk with ⟨k, hk, h1⟩
    exact ⟨k, hk, by rw [← hfn, ← f2PolyOfNat_f2CollatzBit_iter, h1, f2PolyOfNat_one]⟩
  · have hw0 : w ≠ 0 := by have := Nat.pow_pos (a := 2) (n := d) (by decide); omega
    have hlog : Nat.log 2 w = d := by
      have h1 : d ≤ Nat.log 2 w := (Nat.le_log_iff_pow_le (by decide) hw0).mpr hw_lo
      have h2 : Nat.log 2 w < d + 1 := (Nat.log_lt_iff_lt_pow (by decide) hw0).mpr hw_hi
      omega
    have ⟨hreach, hne⟩ := f2ExactStopCheck_spec m w hw_ex
    refine ⟨f2PolyOfNat w, fun h0 => hw0 (f2PolyOfNat_injective (h0.trans f2PolyOfNat_zero.symm)),
      by rw [f2PolyOfNat_natDegree hw0, hlog],
      by rw [← f2PolyOfNat_f2CollatzBit_iter, hreach, f2PolyOfNat_one],
      fun j hj h1 => ?_⟩
    rw [← f2PolyOfNat_f2CollatzBit_iter, ← f2PolyOfNat_one] at h1
    exact hne j hj (f2PolyOfNat_injective h1)

/-- **Certified Sharp Maximal Stopping Times on `𝔽_2[t]` for ALL Degrees `d = 0..8`**:
exact sequence `0, 2, 4, 7, 9, 13, 15, 18, 21` (matching Report BR `[BR3]`)! -/
theorem f2Collatz_sharp_max_stopping_times_deg0_to_8 :
    let exactMax (d m : ℕ) : Prop :=
      (∀ f : Polynomial (ZMod 2), f ≠ 0 → f.natDegree = d → ∃ k ≤ m, (f2CollatzStep^[k]) f = 1) ∧
      (∃ f : Polynomial (ZMod 2), f ≠ 0 ∧ f.natDegree = d ∧
        (f2CollatzStep^[m]) f = 1 ∧ ∀ j < m, (f2CollatzStep^[j]) f ≠ 1)
    exactMax 0 0 ∧ exactMax 1 2 ∧ exactMax 2 4 ∧ exactMax 3 7 ∧ exactMax 4 9 ∧
    exactMax 5 13 ∧ exactMax 6 15 ∧ exactMax 7 18 ∧ exactMax 8 21 :=
  ⟨f2MaxStopTime_of_balanced_check (w := 1) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 3) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 5) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 9) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 29) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 33) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 113) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 201) (by decide) (by decide) (by decide) (by decide),
   f2MaxStopTime_of_balanced_check (w := 489) (by decide) (by decide) (by decide) (by decide)⟩

end Part1F2GlobalTermination

/-!
===============================================================================
PART 2: EXACT `t`-ADIC CONJUGACY `Φ_{𝔽_2}` (METRIC-PRESERVING BIJECTION YET
        STRICTLY NON-LINEAR!) & `𝔽_2[t]` / `𝔽_3[t]` PHASE CONTRASTS
===============================================================================
-/

section Part2F2ConjugacyAndPhaseContrasts

/-- `k`-step `𝔽_2[t]` parity word `Φ_k(f) : Fin k → ZMod 2` recording `((T^[i] f).coeff 0)`. -/
noncomputable def f2ParityWord (k : ℕ) (f : Polynomial (ZMod 2)) : Fin k → ZMod 2 :=
  fun i => ((f2CollatzStep^[i.val]) f).coeff 0

/-- Canonical polynomial representative `∑_{i < k} v i * X^i` of a residue class in `𝔽_2[t] / (t^k)`. -/
noncomputable def polyOfF2Vec (k : ℕ) (v : Fin k → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin k, Polynomial.C (v i) * Polynomial.X ^ i.val

theorem coeff_polyOfF2Vec (k : ℕ) (v : Fin k → ZMod 2) (j : ℕ) :
    (polyOfF2Vec k v).coeff j = if h : j < k then v ⟨j, h⟩ else 0 := by
  unfold polyOfF2Vec
  change (Polynomial.lcoeff (ZMod 2) j) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hne; simp [show j ≠ b.val from fun h => hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    simp [show j ≠ b.val by have := b.isLt; omega]

/-- **Exact `t`-Adic Valuation-Preservation Equivalence for `Φ_k`**:
for ALL `k : ℕ` and ALL `f, g : Polynomial (ZMod 2)`:
`f ≡ g (mod X^k)` (`∀ j < k, f.coeff j = g.coeff j`) **IFF** `f2ParityWord k f = f2ParityWord k g`! -/
theorem f2ParityWord_eq_iff_coeff_eq (k : ℕ) (f g : Polynomial (ZMod 2)) :
    f2ParityWord k f = f2ParityWord k g ↔ ∀ j < k, f.coeff j = g.coeff j := by
  induction k generalizing f g with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    have hsplit : f2ParityWord (k + 1) f = f2ParityWord (k + 1) g ↔
        f.coeff 0 = g.coeff 0 ∧ f2ParityWord k (f2CollatzStep f) = f2ParityWord k (f2CollatzStep g) := by
      constructor
      · intro h
        refine ⟨by simpa [f2ParityWord] using congrFun h ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
        funext i
        have hi := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa only [f2ParityWord, Function.iterate_succ_apply] using hi
      · rintro ⟨h0, htail⟩
        funext i
        cases i using Fin.cases with
        | zero => simpa [f2ParityWord] using h0
        | succ i =>
          have hi := congrFun htail i
          simpa only [f2ParityWord, Fin.val_succ, Function.iterate_succ_apply] using hi
    rw [hsplit, ih (f2CollatzStep f) (f2CollatzStep g)]
    constructor
    · rintro ⟨h0, hstep⟩ j hj
      by_cases hj0 : j = 0
      · subst hj0; exact h0
      · by_cases hf0 : f.coeff 0 = 0
        · have hg0 : g.coeff 0 = 0 := h0.symm.trans hf0
          have hTf : f2CollatzStep f = f.divX := by unfold f2CollatzStep f2CollatzStepM; simp [hf0]
          have hTg : f2CollatzStep g = g.divX := by unfold f2CollatzStep f2CollatzStepM; simp [hg0]
          have h := hstep (j - 1) (by omega)
          rw [hTf, hTg, Polynomial.coeff_divX, Polynomial.coeff_divX, Nat.sub_add_cancel (by omega)] at h
          exact h
        · have hg0 : g.coeff 0 ≠ 0 := by rwa [← h0]
          have hTf : f2CollatzStep f = ((X + 1) * f + 1).divX := by
            unfold f2CollatzStep f2CollatzStepM; simp [hf0]
          have hTg : f2CollatzStep g = ((X + 1) * g + 1).divX := by
            unfold f2CollatzStep f2CollatzStepM; simp [hg0]
          -- By strong induction on `j < k + 1`: `f.coeff j = g.coeff j` from `((X + 1) * f + 1).divX`!
          have hall : ∀ m : ℕ, m < k + 1 → f.coeff m = g.coeff m := by
            intro m
            induction m with
            | zero => intro _; exact h0
            | succ m ihm =>
              intro hm
              have hprev := ihm (by omega)
              have hs := hstep m (by omega)
              rw [hTf, hTg, Polynomial.coeff_divX, Polynomial.coeff_divX,
                Polynomial.coeff_add, Polynomial.coeff_add,
                Polynomial.coeff_one,
                add_mul, one_mul, add_mul, one_mul,
                Polynomial.coeff_add, Polynomial.coeff_add,
                Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, hprev] at hs
              simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero] at hs
              exact add_left_cancel hs
          exact hall j hj
    · intro hall
      have h0 : f.coeff 0 = g.coeff 0 := hall 0 (Nat.zero_lt_succ k)
      refine ⟨h0, fun j hj => ?_⟩
      by_cases hf0 : f.coeff 0 = 0
      · have hg0 : g.coeff 0 = 0 := h0.symm.trans hf0
        have hTf : f2CollatzStep f = f.divX := by unfold f2CollatzStep f2CollatzStepM; simp [hf0]
        have hTg : f2CollatzStep g = g.divX := by unfold f2CollatzStep f2CollatzStepM; simp [hg0]
        rw [hTf, hTg, Polynomial.coeff_divX, Polynomial.coeff_divX]
        exact hall (j + 1) (by omega)
      · have hg0 : g.coeff 0 ≠ 0 := by rwa [← h0]
        have hTf : f2CollatzStep f = ((X + 1) * f + 1).divX := by
          unfold f2CollatzStep f2CollatzStepM; simp [hf0]
        have hTg : f2CollatzStep g = ((X + 1) * g + 1).divX := by
          unfold f2CollatzStep f2CollatzStepM; simp [hg0]
        rw [hTf, hTg, Polynomial.coeff_divX, Polynomial.coeff_divX,
          Polynomial.coeff_add, Polynomial.coeff_add,
          add_mul, one_mul, add_mul, one_mul,
          Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          hall j (by omega), hall (j + 1) (by omega)]

/-- **Exact `t`-Adic Conjugacy Bijection & Strict Non-`𝔽_2`-Linearity (`[BR3]` Part 2)**:
1. `v ↦ f2ParityWord k (polyOfF2Vec k v)` is a **bijection** on `(Fin k → ZMod 2) ≅ 𝔽_2[t]/(t^k)`
   for EVERY `k : ℕ`,
2. Exact valuation preservation: for all `f ≠ g`, `f2ParityWord k f = f2ParityWord k g ↔ k ≤ polyValX (f - g)`,
3. **STRICT NON-LINEARITY TRAP**: for ALL `k ≥ 3`,
   `f2ParityWord k (1 + X) ≠ f2ParityWord k 1 + f2ParityWord k X`! -/
theorem f2ParityWord_bijective_and_nonlinear :
    (∀ k : ℕ, Function.Bijective (fun v : Fin k → ZMod 2 => f2ParityWord k (polyOfF2Vec k v))) ∧
    (∀ (k : ℕ) (f g : Polynomial (ZMod 2)), f ≠ g →
      (f2ParityWord k f = f2ParityWord k g ↔ k ≤ polyValX (f - g))) ∧
    (∀ k : ℕ, 3 ≤ k → f2ParityWord k (1 + X) ≠ f2ParityWord k 1 + f2ParityWord k X) := by
  refine ⟨fun k => ?_, fun k f g hfg => ?_, fun k hk => ?_⟩
  · rw [← Finite.injective_iff_bijective]
    intro v₁ v₂ heq
    have hcoeff := (f2ParityWord_eq_iff_coeff_eq k _ _).mp heq
    funext i
    have hi := hcoeff i.val i.isLt
    simp only [coeff_polyOfF2Vec, i.isLt, ↓reduceDIte] at hi
    exact hi
  · rw [f2ParityWord_eq_iff_coeff_eq]
    have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
    constructor
    · intro hall
      by_contra hlt
      have hv_lt : polyValX (f - g) < k := by omega
      have hne := coeff_polyValX_ne_zero hsub_ne
      rw [Polynomial.coeff_sub, hall _ hv_lt, sub_self] at hne
      exact hne rfl
    · intro hle j hj
      have h0 : (f - g).coeff j = 0 := coeff_eq_zero_of_lt_polyValX (by omega)
      rw [Polynomial.coeff_sub, sub_eq_zero] at h0
      exact h0
  · -- Evaluate coordinate `⟨2, hk⟩`: `Φ_k(1) 2 = 1`, `Φ_k(X) 2 = 1`, `Φ_k(1 + X) 2 = 1`,
    -- while `1 + 1 = 0 ≠ 1` in `ZMod 2`!
    have hTX : f2CollatzStep X = 1 := by
      unfold f2CollatzStep f2CollatzStepM
      have h0 : (X : Polynomial (ZMod 2)).coeff 0 = 0 := Polynomial.coeff_X_zero
      simp only [h0, ↓reduceIte]
      simpa using divX_X_mul (1 : Polynomial (ZMod 2))
    have hT1X : f2CollatzStep (1 + X) = X := by
      have h1 : (1 + X : Polynomial (ZMod 2)).coeff 0 ≠ 0 := by simp
      rw [f2CollatzStep_odd_eq h1]
      have hadd : (1 + X : Polynomial (ZMod 2)) + 1 = X * 1 := by
        rw [mul_one, show (1 + X : Polynomial (ZMod 2)) + 1 = X + (1 + 1) by ring,
          f2Poly_add_self 1, add_zero]
      rw [hadd, divX_X_mul, mul_one, show 1 + (X + 1 : Polynomial (ZMod 2)) = X + (1 + 1) by ring,
        f2Poly_add_self 1, add_zero]
    intro hlin
    have h2 := congrFun hlin ⟨2, by omega⟩
    simp only [Pi.add_apply, f2ParityWord] at h2
    change ((f2CollatzStep^[2]) (1 + X)).coeff 0 =
      ((f2CollatzStep^[2]) 1).coeff 0 + ((f2CollatzStep^[2]) X).coeff 0 at h2
    have hlhs : (f2CollatzStep^[2]) (1 + X) = 1 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, hT1X, hTX]
    have hrhs1 : (f2CollatzStep^[2]) 1 = 1 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, f2CollatzStep_one, f2CollatzStep_one]
    have hrhs2 : (f2CollatzStep^[2]) X = 1 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, hTX, f2CollatzStep_one]
    rw [hlhs, hrhs1, hrhs2, AddMonoidAlgebra.coeff_one_zero] at h2
    exact absurd h2 (by decide)

/-! ### Phase Contrast 1: `𝔽_2[t]` with Degree-`2` Multiplier `m(t) = t^2 + t + 1` -/

/-- Bit-vector evaluation of `f2CollatzStepM (X^2 + X + 1)` on `ℕ`. -/
def f2Deg2Bit (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1) / 2

theorem f2PolyOfNat_f2Deg2Bit (n : ℕ) :
    f2PolyOfNat (f2Deg2Bit n) = f2CollatzStepM (X ^ 2 + X + 1) (f2PolyOfNat n) := by
  unfold f2Deg2Bit f2CollatzStepM
  have hc0 : (f2PolyOfNat n).coeff 0 = ((n % 2 : ℕ) : ZMod 2) := by
    rw [f2PolyOfNat_coeff, pow_zero, Nat.div_one]
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte, hc0, Nat.cast_zero]
    rw [f2PolyOfNat_eq_add_X_mul n, hn, Nat.cast_zero, map_zero, zero_add, divX_X_mul]
  · have hmod1 : n % 2 = 1 := by omega
    have hne : (f2PolyOfNat n).coeff 0 ≠ 0 := by rw [hc0, hmod1]; decide
    simp only [hn, hne, ↓reduceIte]
    have h4n : f2PolyOfNat (4 * n) = X ^ 2 * f2PolyOfNat n := by
      rw [show 4 * n = 2 * (2 * n) by ring, f2PolyOfNat_two_mul, f2PolyOfNat_two_mul]; ring
    have hxor_poly : f2PolyOfNat (n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1) =
        (X ^ 2 + X + 1) * f2PolyOfNat n + 1 := by
      rw [f2PolyOfNat_xor, f2PolyOfNat_xor, f2PolyOfNat_xor, f2PolyOfNat_two_mul, h4n, f2PolyOfNat_one]
      ring
    have hxor_even : (n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1) % 2 = 0 := by
      have h0 : ∀ x : ℕ, x % 2 = if x.testBit 0 then 1 else 0 := fun x => by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
        by_cases h1 : x % 2 = 1
        · simp [h1]
        · simp [h1]; omega
      rw [h0, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
      have ha0 : n.testBit 0 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, hmod1]; decide
      have h2n0 : (2 * n).testBit 0 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mul_mod_right]; decide
      have h4n0 : (4 * n).testBit 0 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
          show 4 * n = 2 * (2 * n) by ring, Nat.mul_mod_right]; decide
      have h10 : (1 : ℕ).testBit 0 = true := by decide
      rw [ha0, h2n0, h4n0, h10]; decide
    rw [← hxor_poly, f2PolyOfNat_eq_add_X_mul (n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1), hxor_even,
      Nat.cast_zero, map_zero, zero_add, divX_X_mul]

theorem f2PolyOfNat_f2Deg2Bit_iter (k n : ℕ) :
    f2PolyOfNat ((f2Deg2Bit^[k]) n) = ((f2CollatzStepM (X ^ 2 + X + 1))^[k]) (f2PolyOfNat n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f2PolyOfNat_f2Deg2Bit]

/-- **Phase Contrast 1 (`𝔽_2[t]` with `m(t) = t^2 + t + 1`)**:
global termination to `{1}` FAILS:
1. `1` lies in a period-`4` cycle `[1, 1 + X, X^2, X]` (so `1` is NOT a fixed point!),
2. `1 + X^2` (`= f2PolyOfNat 5`) lies in an **exact period-`8` cycle** completely disjoint from `{0, 1}`! -/
theorem f2_deg2_mult_nontrivial_cycles :
    let T := f2CollatzStepM (X ^ 2 + X + 1)
    ((T^[4]) 1 = 1 ∧ T 1 ≠ 1 ∧ (T^[2]) 1 ≠ 1) ∧
    (let w := (1 + X ^ 2 : Polynomial (ZMod 2));
      (T^[8]) w = w ∧
      (∀ j < 8, (T^[j]) w ≠ 0 ∧ (T^[j]) w ≠ 1) ∧
      (∀ j : ℕ, 1 ≤ j → j < 8 → (T^[j]) w ≠ w)) := by
  intro T
  have h5_eq : f2PolyOfNat 5 = (1 + X ^ 2 : Polynomial (ZMod 2)) := by
    have h4 : f2PolyOfNat 4 = X ^ 2 := by
      rw [show 4 = 2 * (2 * 1) by decide, f2PolyOfNat_two_mul, f2PolyOfNat_two_mul, f2PolyOfNat_one]
      ring
    rw [show 5 = 1 ^^^ 4 by decide, f2PolyOfNat_xor, f2PolyOfNat_one, h4]
  have hcheck4 : (f2Deg2Bit^[4]) 1 = 1 ∧ f2Deg2Bit 1 ≠ 1 ∧ (f2Deg2Bit^[2]) 1 ≠ 1 := by decide
  have hcheck8 : (f2Deg2Bit^[8]) 5 = 5 ∧
      (∀ j : Fin 8, (f2Deg2Bit^[j.val]) 5 ≠ 0 ∧ (f2Deg2Bit^[j.val]) 5 ≠ 1) ∧
      (∀ j : Fin 8, 1 ≤ j.val → (f2Deg2Bit^[j.val]) 5 ≠ 5) := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← f2PolyOfNat_one, ← f2PolyOfNat_f2Deg2Bit_iter, hcheck4.1]
  · have hT1 : T (f2PolyOfNat 1) = f2PolyOfNat (f2Deg2Bit 1) := (f2PolyOfNat_f2Deg2Bit 1).symm
    rw [← f2PolyOfNat_one, hT1]
    exact fun h => hcheck4.2.1 (f2PolyOfNat_injective h)
  · rw [← f2PolyOfNat_one, ← f2PolyOfNat_f2Deg2Bit_iter]
    exact fun h => hcheck4.2.2 (f2PolyOfNat_injective h)
  · dsimp only
    set w := (1 + X ^ 2 : Polynomial (ZMod 2))
    have hw : w = f2PolyOfNat 5 := h5_eq.symm
    refine ⟨by rw [hw, ← f2PolyOfNat_f2Deg2Bit_iter, hcheck8.1], fun j hj => ?_, fun j hj1 hj8 => ?_⟩
    · have h := hcheck8.2.1 ⟨j, hj⟩
      rw [hw, ← f2PolyOfNat_f2Deg2Bit_iter]
      exact ⟨fun h0 => h.1 (f2PolyOfNat_injective (h0.trans f2PolyOfNat_zero.symm)),
        fun h1 => h.2 (f2PolyOfNat_injective (h1.trans f2PolyOfNat_one.symm))⟩
    · have h := hcheck8.2.2 ⟨j, hj8⟩ hj1
      rw [hw, ← f2PolyOfNat_f2Deg2Bit_iter]
      exact fun heq => h (f2PolyOfNat_injective heq)

/-! ### Phase Contrast 2: `𝔽_3[t]` (`Polynomial (ZMod 3)`) Breaks `𝔽_2` Termination (`1 + 1 = 2 ≠ 0`)! -/

/-- Compressed function-field Collatz map on `𝔽_3[t] = Polynomial (ZMod 3)` for linear multiplier
`a₁ * X + a₀` (`a₀ ≠ 0`): `T(f) = f / X` if `f(0) = 0`, else `((a₁ X + a₀) f - a₀ f(0)) / X`. -/
noncomputable def f3CollatzStep (a₁ a₀ : ZMod 3) (f : Polynomial (ZMod 3)) : Polynomial (ZMod 3) :=
  if f.coeff 0 = 0 then f.divX
  else ((Polynomial.C a₁ * X + Polynomial.C a₀) * f - Polynomial.C (a₀ * f.coeff 0)).divX

/-- Exact base-`3` polynomial encoding `ℕ → Polynomial (ZMod 3)`. -/
noncomputable def f3PolyOfNat (n : ℕ) : Polynomial (ZMod 3) :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 3 : ℕ) : ZMod 3) + Polynomial.X * f3PolyOfNat (n / 3)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

theorem f3PolyOfNat_zero : f3PolyOfNat 0 = 0 := by
  unfold f3PolyOfNat; simp

theorem f3PolyOfNat_eq_add_X_mul (n : ℕ) :
    f3PolyOfNat n = Polynomial.C ((n % 3 : ℕ) : ZMod 3) + Polynomial.X * f3PolyOfNat (n / 3) := by
  by_cases h0 : n = 0
  · subst h0; simp [f3PolyOfNat_zero]
  · conv_lhs => unfold f3PolyOfNat
    simp only [h0, ↓reduceDIte]

theorem f3PolyOfNat_coeff (n k : ℕ) :
    (f3PolyOfNat n).coeff k = (((n / 3 ^ k) % 3 : ℕ) : ZMod 3) := by
  induction k generalizing n with
  | zero =>
    rw [f3PolyOfNat_eq_add_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, add_zero, pow_zero, Nat.div_one]
  | succ k ih =>
    rw [f3PolyOfNat_eq_add_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, ih (n / 3), Nat.div_div_eq_div_mul, ← pow_succ']

theorem f3PolyOfNat_injective : Function.Injective f3PolyOfNat := by
  intro a b hab
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · exact hb0.symm
      · exfalso
        have hmsb := congrArg (fun p : Polynomial (ZMod 3) => p.coeff (Nat.log 3 b)) hab
        rw [f3PolyOfNat_zero, Polynomial.coeff_zero, f3PolyOfNat_coeff] at hmsb
        have hpos : 0 < 3 ^ Nat.log 3 b := Nat.pow_pos (by decide)
        have h1 : 3 ^ Nat.log 3 b ≤ b := Nat.pow_log_le_self 3 hb0
        have h2 : b < 3 ^ (Nat.log 3 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
        have hge1 : 1 ≤ b / 3 ^ Nat.log 3 b := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
        have hlt3 : b / 3 ^ Nat.log 3 b < 3 := by rw [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']; exact h2
        have hq : b / 3 ^ Nat.log 3 b = 1 ∨ b / 3 ^ Nat.log 3 b = 2 := by omega
        rcases hq with hq | hq <;> rw [hq] at hmsb <;> exact absurd hmsb (by decide)
    · have hc0 := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) hab
      rw [f3PolyOfNat_coeff, f3PolyOfNat_coeff, pow_zero, Nat.div_one, Nat.div_one] at hc0
      have hmod_eq : a % 3 = b % 3 := by
        have h1 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        have h2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · omega
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · omega
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · rw [h1, h2] at hc0; exact absurd hc0 (by decide)
        · omega
      have hdiv_eq : f3PolyOfNat (a / 3) = f3PolyOfNat (b / 3) := by
        ext k
        have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff (k + 1)) hab
        rw [f3PolyOfNat_coeff, f3PolyOfNat_coeff, pow_succ', ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, ← f3PolyOfNat_coeff, ← f3PolyOfNat_coeff] at hc
        exact hc
      have hq := ih (a / 3) (by omega) hdiv_eq
      omega

/-- Structurally recursive fueled base-`3` step (reduces cleanly in kernel `decide`). -/
def f3StepFuel (a₁ a₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else ((a₁ * (n % 3) + a₀ * ((n / 3) % 3)) % 3) + 3 * f3StepFuel a₁ a₀ fuel (n / 3)

/-- Exact base-`3` computational step for `f3CollatzStep (a₁ : ℕ) (a₀ : ℕ)`. -/
def f3StepAux (a₁ a₀ n : ℕ) : ℕ :=
  f3StepFuel a₁ a₀ n n

def f3CollatzNat (a₁ a₀ n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else f3StepAux a₁ a₀ n

private theorem f3PolyOfNat_f3StepAux (a₁ a₀ n : ℕ) :
    f3PolyOfNat (f3StepAux a₁ a₀ n) =
      ((Polynomial.C (a₁ : ZMod 3) * X + Polynomial.C (a₀ : ZMod 3)) * f3PolyOfNat n -
        Polynomial.C ((a₀ : ZMod 3) * (f3PolyOfNat n).coeff 0)).divX := by
  ext k
  rw [f3PolyOfNat_coeff, Polynomial.coeff_divX, Polynomial.coeff_sub,
    Polynomial.coeff_C_succ, sub_zero, add_mul, mul_assoc,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, f3PolyOfNat_coeff, f3PolyOfNat_coeff]
  have haux : ∀ (k fuel n : ℕ), n ≤ fuel → ((f3StepFuel a₁ a₀ fuel n) / 3 ^ k) % 3 =
      (a₁ * ((n / 3 ^ k) % 3) + a₀ * ((n / 3 ^ (k + 1)) % 3)) % 3 := by
    intro k
    induction k with
    | zero =>
      intro fuel n hle
      simp only [pow_zero, Nat.div_one, zero_add, pow_one]
      cases fuel with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; simp [f3StepFuel]
      | succ fuel =>
        by_cases h0 : n = 0
        · subst h0; simp [f3StepFuel]
        · simp only [f3StepFuel, h0, ↓reduceIte, Nat.add_mul_mod_self_left, Nat.mod_mod]
    | succ k ih =>
      intro fuel n hle
      cases fuel with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; simp [f3StepFuel]
      | succ fuel =>
        by_cases h0 : n = 0
        · subst h0; simp [f3StepFuel]
        · simp only [f3StepFuel, h0, ↓reduceIte]
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (by decide : 0 < 3),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 3)), zero_add,
            ih fuel (n / 3) (by omega),
            Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ']
  rw [f3StepAux, haux k n n le_rfl]
  simp [ZMod.natCast_mod]

theorem f3PolyOfNat_f3CollatzNat (a₁ a₀ n : ℕ) :
    f3PolyOfNat (f3CollatzNat a₁ a₀ n) =
      f3CollatzStep (a₁ : ZMod 3) (a₀ : ZMod 3) (f3PolyOfNat n) := by
  unfold f3CollatzNat f3CollatzStep
  have hc0 : (f3PolyOfNat n).coeff 0 = ((n % 3 : ℕ) : ZMod 3) := by
    rw [f3PolyOfNat_coeff, pow_zero, Nat.div_one]
  by_cases hn : n % 3 = 0
  · simp only [hn, ↓reduceIte, hc0, Nat.cast_zero]
    rw [f3PolyOfNat_eq_add_X_mul n, hn, Nat.cast_zero, map_zero, zero_add, divX_X_mul]
  · have hne : (f3PolyOfNat n).coeff 0 ≠ 0 := by
      rw [hc0]
      have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h12 with h | h <;> rw [h] <;> decide
    simp only [hn, hne, ↓reduceIte]
    exact f3PolyOfNat_f3StepAux a₁ a₀ n

theorem f3PolyOfNat_f3CollatzNat_iter (a₁ a₀ k n : ℕ) :
    f3PolyOfNat (((f3CollatzNat a₁ a₀)^[k]) n) =
      ((f3CollatzStep (a₁ : ZMod 3) (a₀ : ZMod 3))^[k]) (f3PolyOfNat n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f3PolyOfNat_f3CollatzNat]

/-- **Phase Contrast 2 (`𝔽_3[t]` Breaks `𝔽_2[t]` Global Termination via `1 + 1 = 2 ≠ 0`)**:
1. For `m(t) = t + 1` on `𝔽_3[t]`:
   - `1 + X^2` (`= f3PolyOfNat 10`) has **exact minimal period `3`** (`1 + X^2 → 1 + X + X^2 → 2 + 2 X + X^2 → 1 + X^2`),
   - `1 + X^6` (`= f3PolyOfNat 730`) has **exact minimal period `9`**!
2. For `m(t) = 2 t + 1` on `𝔽_3[t]`:
   - `1` has **exact minimal period `2`** (`1 ↔ 2`),
   - `1 + X^2` has **exact minimal period `6`**,
   - `1 + X^6` has **exact minimal period `18`**!
Hence global termination to `{1}` FAILS over `𝔽_3[t]`! -/
theorem f3_collatz_nontrivial_cycles :
    let T1 := f3CollatzStep 1 1
    let T2 := f3CollatzStep 2 1
    -- (1) `m(t) = t + 1`: period-3 cycle `1 + X^2` and period-9 cycle `1 + X^6`
    ((T1^[3]) (1 + X ^ 2) = 1 + X ^ 2 ∧
      (∀ j : ℕ, 1 ≤ j → j < 3 → (T1^[j]) (1 + X ^ 2) ≠ 1 + X ^ 2) ∧
      (∀ j : ℕ, (T1^[j]) (1 + X ^ 2) ≠ 1)) ∧
    ((T1^[9]) (1 + X ^ 6) = 1 + X ^ 6 ∧
      (∀ j : ℕ, 1 ≤ j → j < 9 → (T1^[j]) (1 + X ^ 6) ≠ 1 + X ^ 6)) ∧
    -- (2) `m(t) = 2t + 1`: period-2 (`1`), period-6 (`1 + X^2`), period-18 (`1 + X^6`)
    ((T2^[2]) 1 = 1 ∧ T2 1 = 2 ∧ (1 : Polynomial (ZMod 3)) ≠ 2) ∧
    ((T2^[6]) (1 + X ^ 2) = 1 + X ^ 2 ∧
      (∀ j : ℕ, 1 ≤ j → j < 6 → (T2^[j]) (1 + X ^ 2) ≠ 1 + X ^ 2)) ∧
    ((T2^[18]) (1 + X ^ 6) = 1 + X ^ 6 ∧
      (∀ j : ℕ, 1 ≤ j → j < 18 → (T2^[j]) (1 + X ^ 6) ≠ 1 + X ^ 6)) := by
  intro T1 T2
  have h1_eq : f3PolyOfNat 1 = 1 := by
    rw [f3PolyOfNat_eq_add_X_mul 1]; simp [f3PolyOfNat_zero]
  have h2_eq : f3PolyOfNat 2 = 2 := by
    rw [f3PolyOfNat_eq_add_X_mul 2]
    simp only [show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) / 3 = 0 by decide,
      f3PolyOfNat_zero, mul_zero, add_zero, Nat.cast_ofNat, map_ofNat]
  have h10_eq : f3PolyOfNat 10 = 1 + X ^ 2 := by
    ext k
    rw [f3PolyOfNat_coeff, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have hpow : 27 ≤ 3 ^ (k + 3) := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega : 10 < 3 ^ (k + 3))]
      simp
  have h730_eq : f3PolyOfNat 730 = 1 + X ^ 6 := by
    ext k
    rw [f3PolyOfNat_coeff, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | k + 7 =>
      have hpow : 2187 ≤ 3 ^ (k + 7) := by
        calc 2187 = 3 ^ 7 := by decide
          _ ≤ 3 ^ (k + 7) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega : 730 < 3 ^ (k + 7))]
      simp
  have hc1_3 : ((f3CollatzNat 1 1)^[3]) 10 = 10 ∧
      (∀ j : Fin 3, 1 ≤ j.val → ((f3CollatzNat 1 1)^[j.val]) 10 ≠ 10) ∧
      (∀ j : Fin 3, ((f3CollatzNat 1 1)^[j.val]) 10 ≠ 1) := by decide
  have hc1_9 : ((f3CollatzNat 1 1)^[9]) 730 = 730 ∧
      (∀ j : Fin 9, 1 ≤ j.val → ((f3CollatzNat 1 1)^[j.val]) 730 ≠ 730) := by decide
  have hc2_2 : ((f3CollatzNat 2 1)^[2]) 1 = 1 ∧ f3CollatzNat 2 1 1 = 2 := by decide
  have hc2_6 : ((f3CollatzNat 2 1)^[6]) 10 = 10 ∧
      (∀ j : Fin 6, 1 ≤ j.val → ((f3CollatzNat 2 1)^[j.val]) 10 ≠ 10) := by decide
  have hc2_18 : ((f3CollatzNat 2 1)^[18]) 730 = 730 ∧
      (∀ j : Fin 18, 1 ≤ j.val → ((f3CollatzNat 2 1)^[j.val]) 730 ≠ 730) := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← h10_eq, show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter, hc1_3.1]
  · intro j hj1 hj3 h
    rw [← h10_eq, show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter] at h
    exact hc1_3.2.1 ⟨j, hj3⟩ hj1 (f3PolyOfNat_injective h)
  · intro j h
    have hmod : (T1^[j]) (1 + X ^ 2) = (T1^[j % 3]) (1 + X ^ 2) := by
      have hper : ∀ q : ℕ, (T1^[3 * q]) (1 + X ^ 2) = 1 + X ^ 2 := by
        intro q; induction q with
        | zero => rfl
        | succ q ih =>
          rw [show 3 * (q + 1) = 3 * q + 3 by omega, Function.iterate_add_apply]
          have h3 : (T1^[3]) (1 + X ^ 2) = 1 + X ^ 2 := by
            rw [← h10_eq, show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
              ← f3PolyOfNat_f3CollatzNat_iter, hc1_3.1]
          rw [h3, ih]
      conv_lhs => rw [← Nat.mod_add_div j 3, Function.iterate_add_apply, hper]
    rw [hmod, ← h10_eq, ← h1_eq,
      show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter] at h
    exact hc1_3.2.2 ⟨j % 3, Nat.mod_lt j (by decide)⟩ (f3PolyOfNat_injective h)
  · rw [← h730_eq, show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter, hc1_9.1]
  · intro j hj1 hj9 h
    rw [← h730_eq, show T1 = f3CollatzStep ((1 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter] at h
    exact hc1_9.2 ⟨j, hj9⟩ hj1 (f3PolyOfNat_injective h)
  · rw [← h1_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter, hc2_2.1]
  · rw [← h1_eq, ← h2_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat, hc2_2.2]
  · intro h
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) h
    rw [AddMonoidAlgebra.coeff_one_zero,
      show (2 : Polynomial (ZMod 3)).coeff 0 = 2 by simp] at hc
    exact absurd hc (by decide)
  · rw [← h10_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter, hc2_6.1]
  · intro j hj1 hj6 h
    rw [← h10_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter] at h
    exact hc2_6.2 ⟨j, hj6⟩ hj1 (f3PolyOfNat_injective h)
  · rw [← h730_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter, hc2_18.1]
  · intro j hj1 hj18 h
    rw [← h730_eq, show T2 = f3CollatzStep ((2 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) from rfl,
      ← f3PolyOfNat_f3CollatzNat_iter] at h
    exact hc2_18.2 ⟨j, hj18⟩ hj1 (f3PolyOfNat_injective h)

end Part2F2ConjugacyAndPhaseContrasts

/-!
===============================================================================
PART 3: CYCLOTOMIC RING `ℤ[ζ_8]` (`ζ_8^4 = -1`), RAMIFIED PRIME `π = 1 - ζ_8`,
        AND CONJUGATE PELL-UNIT COLLATZ `T_{1 - √2}`
===============================================================================
-/

section Part3CyclotomicZeta8Collatz

/-- Concrete 4-coordinate model of the cyclotomic ring `ℤ[ζ_8]` (`ζ_8^4 = -1`),
representing `a0 + a1 * ζ_8 + a2 * ζ_8^2 + a3 * ζ_8^3`. -/
@[ext]
structure Zeta8 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  deriving DecidableEq, Repr

namespace Zeta8

instance : Zero Zeta8 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Zeta8 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Zeta8 := ⟨fun x y => ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩⟩
instance : Neg Zeta8 := ⟨fun x => ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩⟩
instance : Sub Zeta8 := ⟨fun x y => ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩⟩
instance : Mul Zeta8 :=
  ⟨fun x y =>
    ⟨x.a0 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 - x.a3 * y.a1,
     x.a0 * y.a1 + x.a1 * y.a0 - x.a2 * y.a3 - x.a3 * y.a2,
     x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 - x.a3 * y.a3,
     x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0⟩⟩

@[simp] theorem zero_a0 : (0 : Zeta8).a0 = 0 := rfl
@[simp] theorem zero_a1 : (0 : Zeta8).a1 = 0 := rfl
@[simp] theorem zero_a2 : (0 : Zeta8).a2 = 0 := rfl
@[simp] theorem zero_a3 : (0 : Zeta8).a3 = 0 := rfl

@[simp] theorem one_a0 : (1 : Zeta8).a0 = 1 := rfl
@[simp] theorem one_a1 : (1 : Zeta8).a1 = 0 := rfl
@[simp] theorem one_a2 : (1 : Zeta8).a2 = 0 := rfl
@[simp] theorem one_a3 : (1 : Zeta8).a3 = 0 := rfl

@[simp] theorem add_a0 (x y : Zeta8) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] theorem add_a1 (x y : Zeta8) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] theorem add_a2 (x y : Zeta8) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] theorem add_a3 (x y : Zeta8) : (x + y).a3 = x.a3 + y.a3 := rfl

@[simp] theorem neg_a0 (x : Zeta8) : (-x).a0 = -x.a0 := rfl
@[simp] theorem neg_a1 (x : Zeta8) : (-x).a1 = -x.a1 := rfl
@[simp] theorem neg_a2 (x : Zeta8) : (-x).a2 = -x.a2 := rfl
@[simp] theorem neg_a3 (x : Zeta8) : (-x).a3 = -x.a3 := rfl

@[simp] theorem sub_a0 (x y : Zeta8) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] theorem sub_a1 (x y : Zeta8) : (x - y).a1 = x.a1 - y.a1 := rfl
@[simp] theorem sub_a2 (x y : Zeta8) : (x - y).a2 = x.a2 - y.a2 := rfl
@[simp] theorem sub_a3 (x y : Zeta8) : (x - y).a3 = x.a3 - y.a3 := rfl

@[simp] theorem mul_a0 (x y : Zeta8) :
    (x * y).a0 = x.a0 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 - x.a3 * y.a1 := rfl
@[simp] theorem mul_a1 (x y : Zeta8) :
    (x * y).a1 = x.a0 * y.a1 + x.a1 * y.a0 - x.a2 * y.a3 - x.a3 * y.a2 := rfl
@[simp] theorem mul_a2 (x y : Zeta8) :
    (x * y).a2 = x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 - x.a3 * y.a3 := rfl
@[simp] theorem mul_a3 (x y : Zeta8) :
    (x * y).a3 = x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 := rfl

instance : CommRing Zeta8 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨(n : ℤ), 0, 0, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z, 0, 0, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n, 0, 0, 0⟩ : Zeta8) = -⟨((n + 1 : ℕ) : ℤ), 0, 0, 0⟩
    ext <;> simp [Int.negSucc_eq]

instance : Nontrivial Zeta8 := ⟨⟨0, 1, by decide⟩⟩

end Zeta8

/-- Primitive 8th root of unity `ζ_8 = ⟨0, 1, 0, 0⟩`. -/
def zeta8 : Zeta8 := ⟨0, 1, 0, 0⟩

/-- `√2 = ζ_8 - ζ_8^3 = ⟨0, 1, 0, -1⟩` inside `ℤ[ζ_8]`. -/
def sqrt2Z8 : Zeta8 := ⟨0, 1, 0, -1⟩

/-- Fundamental Pell unit `ε = 1 + √2 = ⟨1, 1, 0, -1⟩` inside `ℤ[ζ_8]`. -/
def pellUnit : Zeta8 := ⟨1, 1, 0, -1⟩

/-- Conjugate Pell unit `ε̄ = 1 - √2 = ⟨1, -1, 0, 1⟩` inside `ℤ[ζ_8]`. -/
def pellConj : Zeta8 := ⟨1, -1, 0, 1⟩

/-- Ramified prime `π = 1 - ζ_8 = ⟨1, -1, 0, 0⟩` above `2` (`N(π) = 2`). -/
def piZ8 : Zeta8 := ⟨1, -1, 0, 0⟩

/-- Cofactor `1 + ζ_8 + ζ_8^2 + ζ_8^3 = ⟨1, 1, 1, 1⟩` satisfying `π * piCofactor = 2`. -/
def piCofactor : Zeta8 := ⟨1, 1, 1, 1⟩

theorem z8_fundamental_identities :
    zeta8 ^ 4 = -1 ∧
    zeta8 ^ 8 = 1 ∧
    sqrt2Z8 ^ 2 = 2 ∧
    pellUnit = 1 + sqrt2Z8 ∧
    pellConj = 1 - sqrt2Z8 ∧
    pellUnit * pellConj = -1 ∧
    piZ8 = 1 - zeta8 ∧
    piZ8 * piCofactor = 2 := by
  decide

/-- Coordinate sum `a0 + a1 + a2 + a3`, whose mod-`2` residue is the ring homomorphism
`ℤ[ζ_8] → ℤ[ζ_8]/(π) ≅ 𝔽_2`. -/
def coordSumZ8 (x : Zeta8) : ℤ := x.a0 + x.a1 + x.a2 + x.a3

/-- Mod-`π` parity bit (`0` iff `π ∣ x`, `1` iff `π ∤ x`). -/
def parityZ8 (x : Zeta8) : ℤ := coordSumZ8 x % 2

theorem parityZ8_zero_or_one (x : Zeta8) : parityZ8 x = 0 ∨ parityZ8 x = 1 := by
  unfold parityZ8; omega

theorem coordSumZ8_add (x y : Zeta8) :
    coordSumZ8 (x + y) = coordSumZ8 x + coordSumZ8 y := by
  unfold coordSumZ8; simp; ring

theorem coordSumZ8_mul (x y : Zeta8) :
    coordSumZ8 (x * y) =
      coordSumZ8 x * coordSumZ8 y -
        2 * (x.a1 * y.a3 + x.a2 * (y.a2 + y.a3) + x.a3 * (y.a1 + y.a2 + y.a3)) := by
  unfold coordSumZ8; simp; ring

theorem parityZ8_add (x y : Zeta8) :
    parityZ8 (x + y) = (parityZ8 x + parityZ8 y) % 2 := by
  unfold parityZ8
  rw [coordSumZ8_add]
  omega

theorem parityZ8_mul (x y : Zeta8) :
    parityZ8 (x * y) = (parityZ8 x * parityZ8 y) % 2 := by
  unfold parityZ8
  rw [coordSumZ8_mul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, Int.mul_emod]

theorem parityZ8_one : parityZ8 1 = 1 := by decide
theorem parityZ8_zeta8 : parityZ8 zeta8 = 1 := by decide
theorem parityZ8_pellUnit : parityZ8 pellUnit = 1 := by decide
theorem parityZ8_pellConj : parityZ8 pellConj = 1 := by decide
theorem parityZ8_piZ8 : parityZ8 piZ8 = 0 := by decide

theorem parityZ8_pow_of_odd {x : Zeta8} (hx : parityZ8 x = 1) (n : ℕ) :
    parityZ8 (x ^ n) = 1 := by
  induction n with
  | zero => exact parityZ8_one
  | succ n ih =>
    rw [pow_succ, parityZ8_mul, ih, hx]; decide

theorem parityZ8_mul_piZ8 (x : Zeta8) : parityZ8 (x * piZ8) = 0 := by
  rw [parityZ8_mul, parityZ8_piZ8]; simp

theorem parityZ8_piZ8_mul (x : Zeta8) : parityZ8 (piZ8 * x) = 0 := by
  rw [mul_comm]; exact parityZ8_mul_piZ8 x

/-- Exact division by `π = 1 - ζ_8` via `(x * (1 + ζ_8 + ζ_8^2 + ζ_8^3)) / 2`. -/
def divPi (x : Zeta8) : Zeta8 :=
  let y := x * piCofactor
  ⟨y.a0 / 2, y.a1 / 2, y.a2 / 2, y.a3 / 2⟩

theorem divPi_piZ8_mul (q : Zeta8) : divPi (piZ8 * q) = q := by
  unfold divPi
  have hmul : (piZ8 * q) * piCofactor = ⟨2 * q.a0, 2 * q.a1, 2 * q.a2, 2 * q.a3⟩ := by
    ext <;> simp [piZ8, piCofactor] <;> ring
  rw [hmul]
  ext <;> simp

theorem divPi_mul_piZ8 (q : Zeta8) : divPi (q * piZ8) = q := by
  rw [mul_comm]; exact divPi_piZ8_mul q

theorem piZ8_mul_divPi {x : Zeta8} (hx : parityZ8 x = 0) :
    piZ8 * divPi x = x := by
  unfold parityZ8 coordSumZ8 at hx
  set y := x * piCofactor
  have hy0 : y.a0 = x.a0 - x.a1 - x.a2 - x.a3 := by simp [y, piCofactor]
  have hy1 : y.a1 = x.a0 + x.a1 - x.a2 - x.a3 := by simp [y, piCofactor]
  have hy2 : y.a2 = x.a0 + x.a1 + x.a2 - x.a3 := by simp [y, piCofactor]
  have hy3 : y.a3 = x.a0 + x.a1 + x.a2 + x.a3 := by simp [y, piCofactor]
  have hd0 : 2 * (y.a0 / 2) = y.a0 := by omega
  have hd1 : 2 * (y.a1 / 2) = y.a1 := by omega
  have hd2 : 2 * (y.a2 / 2) = y.a2 := by omega
  have hd3 : 2 * (y.a3 / 2) = y.a3 := by omega
  change piZ8 * ⟨y.a0 / 2, y.a1 / 2, y.a2 / 2, y.a3 / 2⟩ = x
  ext <;> simp [piZ8] <;> omega

/-- Exact characterization of `π`-divisibility in `ℤ[ζ_8]`: `π ∣ x ↔ parityZ8 x = 0`. -/
theorem piZ8_dvd_iff_parityZ8_eq_zero (x : Zeta8) :
    piZ8 ∣ x ↔ parityZ8 x = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact parityZ8_piZ8_mul q
  · intro hx
    exact ⟨divPi x, (piZ8_mul_divPi hx).symm⟩

/-- Compressed cyclotomic Collatz map `T_a` on `ℤ[ζ_8]` with odd multiplier `a`:
`T_a(x) = x / π` if `π ∣ x`, else `(a * x + 1) / π`. -/
def z8CollatzStep (a x : Zeta8) : Zeta8 :=
  if parityZ8 x = 0 then divPi x else divPi (a * x + 1)

/-- Conjugate Pell-unit Collatz map `T_{1 - √2}` on `ℤ[ζ_8]` (`a = pellConj = 1 - √2`). -/
def z8PellStep (x : Zeta8) : Zeta8 :=
  z8CollatzStep pellConj x

theorem z8PellStep_even {x : Zeta8} (hx : parityZ8 x = 0) :
    z8PellStep x = divPi x := by
  unfold z8PellStep z8CollatzStep
  simp only [hx, ↓reduceIte]

theorem z8PellStep_odd {x : Zeta8} (hx : parityZ8 x ≠ 0) :
    z8PellStep x = divPi (pellConj * x + 1) := by
  unfold z8PellStep z8CollatzStep
  simp only [hx, ↓reduceIte]

theorem piZ8_mul_z8PellStep_odd {x : Zeta8} (hx : parityZ8 x ≠ 0) :
    piZ8 * z8PellStep x = pellConj * x + 1 := by
  rw [z8PellStep_odd hx]
  apply piZ8_mul_divPi
  have hx1 : parityZ8 x = 1 := by
    rcases parityZ8_zero_or_one x with h | h
    · exact absurd h hx
    · exact h
  rw [parityZ8_add, parityZ8_mul, parityZ8_pellConj, hx1, parityZ8_one]
  decide

/-! ### Exact Algebraic Norm & Both Archimedean Embeddings on `ℤ[ζ_8]` -/

/-- Even quadratic invariant `A(x) = a0^2 + a1^2 + a2^2 + a3^2`. -/
def quadA (x : Zeta8) : ℤ :=
  x.a0 ^ 2 + x.a1 ^ 2 + x.a2 ^ 2 + x.a3 ^ 2

/-- Cross quadratic invariant `B(x) = a0 a1 + a1 a2 + a2 a3 - a3 a0`. -/
def quadB (x : Zeta8) : ℤ :=
  x.a0 * x.a1 + x.a1 * x.a2 + x.a2 * x.a3 - x.a3 * x.a0

/-- Exact algebraic field norm `N_{ℚ(ζ_8)/ℚ}(x) = A(x)^2 - 2 B(x)^2 = |σ_0(x)|^2 |σ_1(x)|^2`. -/
def normZ8 (x : Zeta8) : ℤ :=
  quadA x ^ 2 - 2 * quadB x ^ 2

/-- Real part of the primary embedding `σ_0 : ℤ[ζ_8] → ℂ` (`ζ_8 ↦ e^{iπ/4}`). -/
noncomputable def re0 (x : Zeta8) : ℝ :=
  (x.a0 : ℝ) + ((x.a1 - x.a3 : ℤ) : ℝ) * Real.sqrt 2 / 2

/-- Imaginary part of the primary embedding `σ_0 : ℤ[ζ_8] → ℂ` (`ζ_8 ↦ e^{iπ/4}`). -/
noncomputable def im0 (x : Zeta8) : ℝ :=
  (x.a2 : ℝ) + ((x.a1 + x.a3 : ℤ) : ℝ) * Real.sqrt 2 / 2

/-- Real part of the conjugate embedding `σ_1 : ℤ[ζ_8] → ℂ` (`ζ_8 ↦ e^{-3iπ/4}`). -/
noncomputable def re1 (x : Zeta8) : ℝ :=
  (x.a0 : ℝ) - ((x.a1 - x.a3 : ℤ) : ℝ) * Real.sqrt 2 / 2

/-- Imaginary part of the conjugate embedding `σ_1 : ℤ[ζ_8] → ℂ` (`ζ_8 ↦ e^{-3iπ/4}`). -/
noncomputable def im1 (x : Zeta8) : ℝ :=
  (x.a2 : ℝ) - ((x.a1 + x.a3 : ℤ) : ℝ) * Real.sqrt 2 / 2

/-- Exact squared modulus `|σ_0(x)|^2 = A(x) + √2 B(x)`. -/
noncomputable def emb0Sq (x : Zeta8) : ℝ :=
  (quadA x : ℝ) + Real.sqrt 2 * (quadB x : ℝ)

/-- Exact squared modulus `|σ_1(x)|^2 = A(x) - √2 B(x)`. -/
noncomputable def emb1Sq (x : Zeta8) : ℝ :=
  (quadA x : ℝ) - Real.sqrt 2 * (quadB x : ℝ)

/-- Exact primary Archimedean modulus `|σ_0(x)| = √(|σ_0(x)|^2)`. -/
noncomputable def emb0 (x : Zeta8) : ℝ := Real.sqrt (emb0Sq x)

/-- Exact conjugate Archimedean modulus `|σ_1(x)| = √(|σ_1(x)|^2)`. -/
noncomputable def emb1 (x : Zeta8) : ℝ := Real.sqrt (emb1Sq x)

private theorem sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem emb0Sq_eq_re0_sq_add_im0_sq (x : Zeta8) :
    emb0Sq x = re0 x ^ 2 + im0 x ^ 2 := by
  have hdiff : emb0Sq x - (re0 x ^ 2 + im0 x ^ 2) =
      ((x.a1 : ℝ) ^ 2 + (x.a3 : ℝ) ^ 2) * (2 - Real.sqrt 2 ^ 2) / 2 := by
    unfold emb0Sq quadA quadB re0 im0; push_cast; ring
  rw [sq_sqrt2] at hdiff
  linarith

theorem emb1Sq_eq_re1_sq_add_im1_sq (x : Zeta8) :
    emb1Sq x = re1 x ^ 2 + im1 x ^ 2 := by
  have hdiff : emb1Sq x - (re1 x ^ 2 + im1 x ^ 2) =
      ((x.a1 : ℝ) ^ 2 + (x.a3 : ℝ) ^ 2) * (2 - Real.sqrt 2 ^ 2) / 2 := by
    unfold emb1Sq quadA quadB re1 im1; push_cast; ring
  rw [sq_sqrt2] at hdiff
  linarith

theorem emb0Sq_nonneg (x : Zeta8) : 0 ≤ emb0Sq x := by
  rw [emb0Sq_eq_re0_sq_add_im0_sq]; positivity

theorem emb1Sq_nonneg (x : Zeta8) : 0 ≤ emb1Sq x := by
  rw [emb1Sq_eq_re1_sq_add_im1_sq]; positivity

theorem emb0_nonneg (x : Zeta8) : 0 ≤ emb0 x := Real.sqrt_nonneg _
theorem emb1_nonneg (x : Zeta8) : 0 ≤ emb1 x := Real.sqrt_nonneg _

theorem emb0_sq (x : Zeta8) : emb0 x ^ 2 = emb0Sq x :=
  Real.sq_sqrt (emb0Sq_nonneg x)

theorem emb1_sq (x : Zeta8) : emb1 x ^ 2 = emb1Sq x :=
  Real.sq_sqrt (emb1Sq_nonneg x)

theorem re0_add (x y : Zeta8) : re0 (x + y) = re0 x + re0 y := by
  unfold re0; simp; ring

theorem im0_add (x y : Zeta8) : im0 (x + y) = im0 x + im0 y := by
  unfold im0; simp; ring

theorem re1_add (x y : Zeta8) : re1 (x + y) = re1 x + re1 y := by
  unfold re1; simp; ring

theorem im1_add (x y : Zeta8) : im1 (x + y) = im1 x + im1 y := by
  unfold im1; simp; ring

theorem re0_mul (x y : Zeta8) :
    re0 (x * y) = re0 x * re0 y - im0 x * im0 y := by
  unfold re0 im0
  simp only [Zeta8.mul_a0, Zeta8.mul_a1, Zeta8.mul_a3,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf
  rw [sq_sqrt2]
  ring

theorem im0_mul (x y : Zeta8) :
    im0 (x * y) = re0 x * im0 y + im0 x * re0 y := by
  unfold re0 im0
  simp only [Zeta8.mul_a1, Zeta8.mul_a2, Zeta8.mul_a3,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf
  rw [sq_sqrt2]
  ring

theorem re1_mul (x y : Zeta8) :
    re1 (x * y) = re1 x * re1 y - im1 x * im1 y := by
  unfold re1 im1
  simp only [Zeta8.mul_a0, Zeta8.mul_a1, Zeta8.mul_a3,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf
  rw [sq_sqrt2]
  ring

theorem im1_mul (x y : Zeta8) :
    im1 (x * y) = re1 x * im1 y + im1 x * re1 y := by
  unfold re1 im1
  simp only [Zeta8.mul_a1, Zeta8.mul_a2, Zeta8.mul_a3,
    Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf
  rw [sq_sqrt2]
  ring

theorem emb0Sq_mul (x y : Zeta8) : emb0Sq (x * y) = emb0Sq x * emb0Sq y := by
  rw [emb0Sq_eq_re0_sq_add_im0_sq, emb0Sq_eq_re0_sq_add_im0_sq, emb0Sq_eq_re0_sq_add_im0_sq,
    re0_mul, im0_mul]
  ring

theorem emb1Sq_mul (x y : Zeta8) : emb1Sq (x * y) = emb1Sq x * emb1Sq y := by
  rw [emb1Sq_eq_re1_sq_add_im1_sq, emb1Sq_eq_re1_sq_add_im1_sq, emb1Sq_eq_re1_sq_add_im1_sq,
    re1_mul, im1_mul]
  ring

theorem emb0_mul (x y : Zeta8) : emb0 (x * y) = emb0 x * emb0 y := by
  unfold emb0; rw [emb0Sq_mul, Real.sqrt_mul (emb0Sq_nonneg x)]

theorem emb1_mul (x y : Zeta8) : emb1 (x * y) = emb1 x * emb1 y := by
  unfold emb1; rw [emb1Sq_mul, Real.sqrt_mul (emb1Sq_nonneg x)]

theorem emb0_one : emb0 1 = 1 := by
  unfold emb0 emb0Sq quadA quadB; norm_num

theorem emb1_one : emb1 1 = 1 := by
  unfold emb1 emb1Sq quadA quadB; norm_num

theorem emb0_neg (x : Zeta8) : emb0 (-x) = emb0 x := by
  unfold emb0 emb0Sq quadA quadB
  congr 1; simp

theorem emb1_neg (x : Zeta8) : emb1 (-x) = emb1 x := by
  unfold emb1 emb1Sq quadA quadB
  congr 1; simp

theorem emb0_pow (x : Zeta8) (n : ℕ) : emb0 (x ^ n) = emb0 x ^ n := by
  induction n with
  | zero => simp [emb0_one]
  | succ n ih => rw [pow_succ, pow_succ, emb0_mul, ih]

theorem emb1_pow (x : Zeta8) (n : ℕ) : emb1 (x ^ n) = emb1 x ^ n := by
  induction n with
  | zero => simp [emb1_one]
  | succ n ih => rw [pow_succ, pow_succ, emb1_mul, ih]

/-- Exact norm factorization: `|σ_0(x)|^2 * |σ_1(x)|^2 = N_{ℚ(ζ_8)/ℚ}(x)`. -/
theorem emb0Sq_mul_emb1Sq (x : Zeta8) :
    emb0Sq x * emb1Sq x = (normZ8 x : ℝ) := by
  have hdiff : emb0Sq x * emb1Sq x - (normZ8 x : ℝ) =
      (quadB x : ℝ) ^ 2 * (2 - Real.sqrt 2 ^ 2) := by
    unfold emb0Sq emb1Sq normZ8; push_cast; ring
  rw [sq_sqrt2] at hdiff
  linarith

theorem normZ8_nonneg (x : Zeta8) : 0 ≤ normZ8 x := by
  have hr : (0 : ℝ) ≤ (normZ8 x : ℝ) := by
    rw [← emb0Sq_mul_emb1Sq]
    exact mul_nonneg (emb0Sq_nonneg x) (emb1Sq_nonneg x)
  exact_mod_cast hr

theorem normZ8_mul (x y : Zeta8) : normZ8 (x * y) = normZ8 x * normZ8 y := by
  have hr : (normZ8 (x * y) : ℝ) = (normZ8 x : ℝ) * (normZ8 y : ℝ) := by
    rw [← emb0Sq_mul_emb1Sq, emb0Sq_mul, emb1Sq_mul, ← emb0Sq_mul_emb1Sq, ← emb0Sq_mul_emb1Sq]
    ring
  exact_mod_cast hr

theorem normZ8_one : normZ8 1 = 1 := by decide

theorem normZ8_pow (x : Zeta8) (n : ℕ) : normZ8 (x ^ n) = normZ8 x ^ n := by
  induction n with
  | zero => simp [normZ8_one]
  | succ n ih => rw [pow_succ, pow_succ, normZ8_mul, ih]

private theorem euclid_tri (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hcd : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hrhs : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul hab]
    have hsq : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      have : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 := by
        ring
      nlinarith [sq_nonneg (a * d - b * c)]
    exact Real.le_sqrt_of_sq_le hsq
  have hsq1 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab
  have hsq2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hcd
  nlinarith

theorem emb0_add_le (x y : Zeta8) : emb0 (x + y) ≤ emb0 x + emb0 y := by
  unfold emb0
  rw [emb0Sq_eq_re0_sq_add_im0_sq, emb0Sq_eq_re0_sq_add_im0_sq, emb0Sq_eq_re0_sq_add_im0_sq,
    re0_add, im0_add]
  exact euclid_tri (re0 x) (im0 x) (re0 y) (im0 y)

theorem emb1_add_le (x y : Zeta8) : emb1 (x + y) ≤ emb1 x + emb1 y := by
  unfold emb1
  rw [emb1Sq_eq_re1_sq_add_im1_sq, emb1Sq_eq_re1_sq_add_im1_sq, emb1Sq_eq_re1_sq_add_im1_sq,
    re1_add, im1_add]
  exact euclid_tri (re1 x) (im1 x) (re1 y) (im1 y)

theorem emb0_sub_le_add (x y : Zeta8) : emb0 x - emb0 y ≤ emb0 (x + y) := by
  have h := emb0_add_le (x + y) (-y)
  rw [add_neg_cancel_right, emb0_neg] at h
  linarith

theorem emb1_sub_le_add (x y : Zeta8) : emb1 x - emb1 y ≤ emb1 (x + y) := by
  have h := emb1_add_le (x + y) (-y)
  rw [add_neg_cancel_right, emb1_neg] at h
  linarith

theorem emb0_sub_le_sub (x y : Zeta8) : emb0 x - emb0 y ≤ emb0 (x - y) := by
  have h := emb0_sub_le_add x (-y)
  rw [emb0_neg, ← sub_eq_add_neg] at h
  exact h

theorem emb1_sub_le_sub (x y : Zeta8) : emb1 x - emb1 y ≤ emb1 (x - y) := by
  have h := emb1_sub_le_add x (-y)
  rw [emb1_neg, ← sub_eq_add_neg] at h
  exact h

/-! ### Exact Embeddings, Balanced Contraction Product, Fixed-Point Miracle & 4 Exact Cycles -/

theorem normZ8_special_values :
    normZ8 piZ8 = 2 ∧ normZ8 pellUnit = 1 ∧ normZ8 pellConj = 1 ∧ normZ8 zeta8 = 1 := by
  decide

theorem emb_special_values :
    emb0Sq piZ8 = 2 - Real.sqrt 2 ∧
    emb1Sq piZ8 = 2 + Real.sqrt 2 ∧
    emb0 pellUnit = 1 + Real.sqrt 2 ∧
    emb1 pellUnit = Real.sqrt 2 - 1 ∧
    emb0 pellConj = Real.sqrt 2 - 1 ∧
    emb1 pellConj = 1 + Real.sqrt 2 ∧
    emb0 zeta8 = 1 ∧
    emb1 zeta8 = 1 := by
  have hs_lo : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi0 : emb0Sq piZ8 = 2 - Real.sqrt 2 := by
    unfold emb0Sq quadA quadB piZ8; norm_num; ring
  have hpi1 : emb1Sq piZ8 = 2 + Real.sqrt 2 := by
    unfold emb1Sq quadA quadB piZ8; norm_num
  have hpu0sq : emb0Sq pellUnit = (1 + Real.sqrt 2) ^ 2 := by
    have : emb0Sq pellUnit = 3 + 2 * Real.sqrt 2 := by
      unfold emb0Sq quadA quadB pellUnit; norm_num; ring
    rw [this]; nlinarith [sq_sqrt2]
  have hpu1sq : emb1Sq pellUnit = (Real.sqrt 2 - 1) ^ 2 := by
    have : emb1Sq pellUnit = 3 - 2 * Real.sqrt 2 := by
      unfold emb1Sq quadA quadB pellUnit; norm_num; ring
    rw [this]; nlinarith [sq_sqrt2]
  have hpc0sq : emb0Sq pellConj = (Real.sqrt 2 - 1) ^ 2 := by
    have : emb0Sq pellConj = 3 - 2 * Real.sqrt 2 := by
      unfold emb0Sq quadA quadB pellConj; norm_num; ring
    rw [this]; nlinarith [sq_sqrt2]
  have hpc1sq : emb1Sq pellConj = (1 + Real.sqrt 2) ^ 2 := by
    have : emb1Sq pellConj = 3 + 2 * Real.sqrt 2 := by
      unfold emb1Sq quadA quadB pellConj; norm_num; ring
    rw [this]; nlinarith [sq_sqrt2]
  have hz0 : emb0 zeta8 = 1 := by
    unfold emb0 emb0Sq quadA quadB zeta8; norm_num
  have hz1 : emb1 zeta8 = 1 := by
    unfold emb1 emb1Sq quadA quadB zeta8; norm_num
  refine ⟨hpi0, hpi1, ?_, ?_, ?_, ?_, hz0, hz1⟩
  · unfold emb0; rw [hpu0sq, Real.sqrt_sq (by linarith)]
  · unfold emb1; rw [hpu1sq, Real.sqrt_sq (by linarith)]
  · unfold emb0; rw [hpc0sq, Real.sqrt_sq (by linarith)]
  · unfold emb1; rw [hpc1sq, Real.sqrt_sq (by linarith)]

/-- **Exact Fixed-Point Miracle & Balanced Embedding Contraction Product (`1/2`, `1/√2` in modulus)**:
1. `piZ8 - pellConj = -zeta8 ^ 3` (a root of unity!), forcing `pellConj * zeta8 + 1 = piZ8 * zeta8`,
   so the `π`-adic odd fixed point `x_* = 1 / (π - (1 - √2)) = ζ_8` lies in `ℤ[ζ_8]` itself and
   satisfies `z8PellStep zeta8 = zeta8`!
2. In BOTH Archimedean embeddings simultaneously, the product of the even-branch factor `1 / |σ_i(π)|`
   and the odd-branch factor `|σ_i(1 - √2)| / |σ_i(π)|` equals **EXACTLY `1 / √2 < 1`** (squared `= 1/2`),
   making `T_{1 - √2}` contract on average in ALL embeddings! -/
theorem z8_fixed_point_miracle_and_balanced_contraction :
    (piZ8 - pellConj = -zeta8 ^ 3 ∧
      pellConj * zeta8 + 1 = piZ8 * zeta8 ∧
      z8PellStep zeta8 = zeta8) ∧
    ((1 / emb0Sq piZ8) * (emb0Sq pellConj / emb0Sq piZ8) = 1 / 2 ∧
      (1 / emb1Sq piZ8) * (emb1Sq pellConj / emb1Sq piZ8) = 1 / 2 ∧
      (1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8) = 1 / Real.sqrt 2 ∧
      (1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8) = 1 / Real.sqrt 2) := by
  have hmir : piZ8 - pellConj = -zeta8 ^ 3 ∧
      pellConj * zeta8 + 1 = piZ8 * zeta8 ∧ z8PellStep zeta8 = zeta8 := by decide
  have hs_lo : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsp := emb_special_values
  have hpi0_pos : 0 < emb0Sq piZ8 := by rw [hsp.1]; linarith
  have hpi1_pos : 0 < emb1Sq piZ8 := by rw [hsp.2.1]; linarith
  have hpc0_eq : emb0Sq pellConj = 3 - 2 * Real.sqrt 2 := by
    rw [← emb0_sq, hsp.2.2.2.2.1]; nlinarith [sq_sqrt2]
  have hpc1_eq : emb1Sq pellConj = 3 + 2 * Real.sqrt 2 := by
    rw [← emb1_sq, hsp.2.2.2.2.2.1]; nlinarith [sq_sqrt2]
  have hsq0 : (1 / emb0Sq piZ8) * (emb0Sq pellConj / emb0Sq piZ8) = 1 / 2 := by
    have hne : emb0Sq piZ8 ≠ 0 := hpi0_pos.ne'
    field_simp
    rw [hsp.1, hpc0_eq]
    nlinarith [sq_sqrt2]
  have hsq1 : (1 / emb1Sq piZ8) * (emb1Sq pellConj / emb1Sq piZ8) = 1 / 2 := by
    have hne : emb1Sq piZ8 ≠ 0 := hpi1_pos.ne'
    field_simp
    rw [hsp.2.1, hpc1_eq]
    nlinarith [sq_sqrt2]
  have hmod0 : (1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8) = 1 / Real.sqrt 2 := by
    have h0_pos : 0 < emb0 piZ8 := Real.sqrt_pos.mpr hpi0_pos
    have hpc0_pos : 0 < emb0 pellConj := by rw [hsp.2.2.2.2.1]; linarith
    have hlhs_nn : 0 ≤ (1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8) := by positivity
    have hrhs_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hsq_eq : ((1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      have : ((1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8)) ^ 2 =
          (1 / emb0 piZ8 ^ 2) * (emb0 pellConj ^ 2 / emb0 piZ8 ^ 2) := by ring
      rw [this, emb0_sq, emb0_sq, hsq0, div_pow, one_pow, sq_sqrt2]
    nlinarith [sq_nonneg ((1 / emb0 piZ8) * (emb0 pellConj / emb0 piZ8) - 1 / Real.sqrt 2)]
  have hmod1 : (1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8) = 1 / Real.sqrt 2 := by
    have h1_pos : 0 < emb1 piZ8 := Real.sqrt_pos.mpr hpi1_pos
    have hpc1_pos : 0 < emb1 pellConj := by rw [hsp.2.2.2.2.2.1]; linarith
    have hlhs_nn : 0 ≤ (1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8) := by positivity
    have hrhs_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hsq_eq : ((1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      have : ((1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8)) ^ 2 =
          (1 / emb1 piZ8 ^ 2) * (emb1 pellConj ^ 2 / emb1 piZ8 ^ 2) := by ring
      rw [this, emb1_sq, emb1_sq, hsq1, div_pow, one_pow, sq_sqrt2]
    nlinarith [sq_nonneg ((1 / emb1 piZ8) * (emb1 pellConj / emb1 piZ8) - 1 / Real.sqrt 2)]
  exact ⟨hmir, hsq0, hsq1, hmod0, hmod1⟩

/-- **Certification of All 4 Exact Periodic Orbits of `T_{1 - √2}` (Lengths `[1, 1, 2, 3]`)**:
1. Period `1`: `⟨0, 0, 0, 0⟩`
2. Period `1`: `⟨0, 1, 0, 0⟩ = ζ_8`
3. Period `2`: `⟨0, 1, 1, 1⟩ ↔ ⟨1, 1, 0, 0⟩`
4. Period `3`: `⟨-2, -2, -1, 1⟩ → ⟨0, -2, -3, -2⟩ → ⟨-1, 0, 1, 2⟩ → ⟨-2, -2, -1, 1⟩`
All 7 cycle states are pairwise distinct! -/
theorem z8_four_exact_periodic_orbits :
    let c0 : Zeta8 := ⟨0, 0, 0, 0⟩
    let c1 : Zeta8 := ⟨0, 1, 0, 0⟩
    let c2a : Zeta8 := ⟨0, 1, 1, 1⟩
    let c2b : Zeta8 := ⟨1, 1, 0, 0⟩
    let c3a : Zeta8 := ⟨-2, -2, -1, 1⟩
    let c3b : Zeta8 := ⟨0, -2, -3, -2⟩
    let c3c : Zeta8 := ⟨-1, 0, 1, 2⟩
    z8PellStep c0 = c0 ∧
    z8PellStep c1 = c1 ∧
    (z8PellStep c2a = c2b ∧ z8PellStep c2b = c2a) ∧
    (z8PellStep c3a = c3b ∧ z8PellStep c3b = c3c ∧ z8PellStep c3c = c3a) ∧
    ([c0, c1, c2a, c2b, c3a, c3b, c3c] : List Zeta8).Nodup := by
  decide

end Part3CyclotomicZeta8Collatz

/-!
===============================================================================
PART 4: RIGOROUS MULTI-EMBEDDING LYAPUNOV NO-GO THEOREM FOR `T_{1 - √2}`
===============================================================================
-/

section Part4MultiEmbeddingLyapunovNoGo

/-- **Adversarial Family 1 (Pure-Even Growth)**: `x = pellUnit ^ m * piZ8 ^ k` takes `k`
consecutive EVEN steps and lands at `pellUnit ^ m`, multiplying `|σ_0|` by
`1 / |σ_0(π)|^k = (2 - √2)^{-k/2} > 1`. -/
theorem z8PellStep_even_family (m k : ℕ) :
    (∀ j < k, parityZ8 ((z8PellStep^[j]) (pellUnit ^ m * piZ8 ^ k)) = 0) ∧
    (z8PellStep^[k]) (pellUnit ^ m * piZ8 ^ k) = pellUnit ^ m := by
  induction k with
  | zero =>
    refine ⟨fun j hj => by omega, ?_⟩
    simp
  | succ k ih =>
    have hstep : z8PellStep (pellUnit ^ m * piZ8 ^ (k + 1)) = pellUnit ^ m * piZ8 ^ k := by
      have hrew : pellUnit ^ m * piZ8 ^ (k + 1) = (pellUnit ^ m * piZ8 ^ k) * piZ8 := by
        rw [pow_succ, mul_assoc]
      rw [hrew, z8PellStep_even (parityZ8_mul_piZ8 _), divPi_mul_piZ8]
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero =>
        simp only [Function.iterate_zero, id_eq, pow_succ, ← mul_assoc]
        exact parityZ8_mul_piZ8 _
      | succ j =>
        rw [Function.iterate_succ_apply, hstep]
        exact ih.1 j (by omega)
    · rw [Function.iterate_succ_apply, hstep]
      exact ih.2

/-- **Adversarial Family 2 (Pure-Odd Growth)**: `y = zeta8 + pellConj ^ m * piZ8 ^ k` takes `k`
consecutive ODD steps and lands at `zeta8 + pellConj ^ (m + k)`, expanding `|σ_1|` by
`→ (2 - √2)^{-k/2} > 1`! -/
theorem z8PellStep_odd_family (m k : ℕ) :
    (∀ j < k, parityZ8 ((z8PellStep^[j]) (zeta8 + pellConj ^ m * piZ8 ^ k)) = 1) ∧
    (z8PellStep^[k]) (zeta8 + pellConj ^ m * piZ8 ^ k) = zeta8 + pellConj ^ (m + k) := by
  induction k generalizing m with
  | zero =>
    refine ⟨fun j hj => by omega, ?_⟩
    simp
  | succ k ih =>
    have hpar : parityZ8 (zeta8 + pellConj ^ m * piZ8 ^ (k + 1)) = 1 := by
      rw [parityZ8_add, parityZ8_zeta8, pow_succ, ← mul_assoc, parityZ8_mul_piZ8]; decide
    have hstep : z8PellStep (zeta8 + pellConj ^ m * piZ8 ^ (k + 1)) =
        zeta8 + pellConj ^ (m + 1) * piZ8 ^ k := by
      rw [z8PellStep_odd (by rw [hpar]; decide)]
      have hmir : pellConj * zeta8 + 1 = piZ8 * zeta8 :=
        z8_fixed_point_miracle_and_balanced_contraction.1.2.1
      have harg : pellConj * (zeta8 + pellConj ^ m * piZ8 ^ (k + 1)) + 1 =
          piZ8 * (zeta8 + pellConj ^ (m + 1) * piZ8 ^ k) := by
        calc pellConj * (zeta8 + pellConj ^ m * piZ8 ^ (k + 1)) + 1
            = (pellConj * zeta8 + 1) + (pellConj * pellConj ^ m) * (piZ8 * piZ8 ^ k) := by
              rw [pow_succ']; ring
          _ = piZ8 * zeta8 + piZ8 * (pellConj ^ (m + 1) * piZ8 ^ k) := by
              rw [hmir, ← pow_succ']; ring
          _ = piZ8 * (zeta8 + pellConj ^ (m + 1) * piZ8 ^ k) := by ring
      rw [harg, divPi_piZ8_mul]
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => simpa using hpar
      | succ j =>
        rw [Function.iterate_succ_apply, hstep]
        exact (ih (m + 1)).1 j (by omega)
    · rw [Function.iterate_succ_apply, hstep, (ih (m + 1)).2, show m + 1 + k = m + (k + 1) by omega]

/-- **Adversarial Family 3 (Pure-Unit 1-Step Algebraic Norm Explosion)**:
For `m ≥ 1`, `pellUnit ^ m` has `normZ8 = 1` yet satisfies
`piZ8 * z8PellStep (pellUnit ^ m) = 1 - pellUnit ^ (m - 1)`, forcing
`2 * normZ8 (z8PellStep (pellUnit ^ m)) = normZ8 (1 - pellUnit ^ (m - 1)) → ∞`!
Concrete witness at `m = 10`: `normZ8 (pellUnit ^ 10) = 1 → normZ8 (T(pellUnit ^ 10)) = 3,880,898`! -/
theorem z8PellStep_unit_norm_identity {m : ℕ} (hm : 1 ≤ m) :
    normZ8 (pellUnit ^ m) = 1 ∧
    piZ8 * z8PellStep (pellUnit ^ m) = 1 - pellUnit ^ (m - 1) ∧
    2 * normZ8 (z8PellStep (pellUnit ^ m)) = normZ8 (1 - pellUnit ^ (m - 1)) := by
  have hnorm1 : normZ8 (pellUnit ^ m) = 1 := by
    rw [normZ8_pow, normZ8_special_values.2.1, one_pow]
  have hodd : parityZ8 (pellUnit ^ m) ≠ 0 := by
    rw [parityZ8_pow_of_odd parityZ8_pellUnit m]; decide
  have hpi : piZ8 * z8PellStep (pellUnit ^ m) = 1 - pellUnit ^ (m - 1) := by
    rw [piZ8_mul_z8PellStep_odd hodd]
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ', ← mul_assoc, mul_comm pellConj pellUnit,
      z8_fundamental_identities.2.2.2.2.2.1]
    ring
  have h2n : 2 * normZ8 (z8PellStep (pellUnit ^ m)) = normZ8 (1 - pellUnit ^ (m - 1)) := by
    rw [← hpi, normZ8_mul, normZ8_special_values.1]
  exact ⟨hnorm1, hpi, h2n⟩

theorem z8PellStep_unit_norm_m10 :
    normZ8 (pellUnit ^ 10) = 1 ∧ normZ8 (z8PellStep (pellUnit ^ 10)) = 3880898 := by
  decide

private theorem emb0_piZ8_lt_one_and_pos : 0 < emb0 piZ8 ∧ emb0 piZ8 < 1 := by
  have hs_lo : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : emb0Sq piZ8 = 2 - Real.sqrt 2 := emb_special_values.1
  constructor
  · unfold emb0; exact Real.sqrt_pos.mpr (by rw [hsq]; linarith)
  · unfold emb0; rw [Real.sqrt_lt' (by norm_num), hsq]; linarith

private theorem emb1_piZ8_pos : 0 < emb1 piZ8 := by
  have hs_lo : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold emb1; rw [emb_special_values.2.1]; exact Real.sqrt_pos.mpr (by linarith)

private theorem emb1_pellConj_div_piZ8_eq :
    emb1 pellConj / emb1 piZ8 = 1 / emb0 piZ8 := by
  have h0_pos := emb0_piZ8_lt_one_and_pos.1
  have h1_pos := emb1_piZ8_pos
  have hpc_pos : 0 < emb1 pellConj := by
    rw [emb_special_values.2.2.2.2.2.1]
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hsq_eq : (emb1 pellConj / emb1 piZ8) ^ 2 = (1 / emb0 piZ8) ^ 2 := by
    rw [div_pow, div_pow, one_pow, emb1_sq, emb1_sq, emb0_sq]
    have hpi0 : emb0Sq piZ8 = 2 - Real.sqrt 2 := emb_special_values.1
    have hpi1 : emb1Sq piZ8 = 2 + Real.sqrt 2 := emb_special_values.2.1
    have hpc1 : emb1Sq pellConj = 3 + 2 * Real.sqrt 2 := by
      rw [← emb1_sq, emb_special_values.2.2.2.2.2.1]; nlinarith [sq_sqrt2]
    have hpi0_ne : emb0Sq piZ8 ≠ 0 := (pow_pos h0_pos 2).ne' |> fun h => by rwa [emb0_sq] at h
    have hpi1_ne : emb1Sq piZ8 ≠ 0 := (pow_pos h1_pos 2).ne' |> fun h => by rwa [emb1_sq] at h
    field_simp
    rw [hpi0, hpi1, hpc1]
    nlinarith [sq_sqrt2]
  have hlhs_nn : 0 ≤ emb1 pellConj / emb1 piZ8 := by positivity
  have hrhs_nn : 0 ≤ 1 / emb0 piZ8 := by positivity
  nlinarith [sq_nonneg (emb1 pellConj / emb1 piZ8 - 1 / emb0 piZ8)]

private theorem exists_pow_two_gt (B : ℝ) : ∃ m : ℕ, B < (2 : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨m, lt_of_lt_of_le hm ?_⟩
  have hnat : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  exact_mod_cast hnat

/-- **HEADLINE THEOREM (`z8_multi_embedding_lyapunov_nogo`)**:
For EVERY fixed horizon `k ≥ 1`, EVERY finite-box radius `R > 0`, EVERY `L^p` exponent `p > 0`,
and EVERY clamp threshold `C > 0`, NO fixed-horizon Lyapunov termination certificate exists
outside the box `{x : |σ_i(x)| ≤ R}` for ANY of the standard Archimedean or algebraic-norm
potentials:
1. **Simultaneous Archimedean Expansion (`|σ_0|`, `max(|σ_0|, |σ_1|)`, `L^p`, clamped product)**:
   there exists `x ∈ ℤ[ζ_8]` with `|σ_0(x)| > R` taking `k` consecutive EVEN steps such that
   `T^[k] x` STRICTLY INCREASES all four of `|σ_0|`, `max(|σ_0|, |σ_1|)`, `(|σ_0|^p + |σ_1|^p)^{1/p}`,
   and `max(|σ_0|, C) * max(|σ_1|, C)`!
2. **Conjugate-Embedding `|σ_1|` Pure-Odd Expansion**:
   there exists `y ∈ ℤ[ζ_8]` with `|σ_1(y)| > R` taking `k` consecutive ODD steps such that
   `|σ_1(T^[k] y)| > |σ_1(y)|`!
3. **Unbounded 1-Step Algebraic-Norm Explosion**:
   for EVERY `M : ℤ`, there exists a unit `u ∈ ℤ[ζ_8]` (`normZ8 u = 1`, `|σ_0(u)| > R`) whose
   single step satisfies `normZ8 (T(u)) > M` (concrete witness `m = 10`: `1 → 3,880,898`)! -/
theorem z8_multi_embedding_lyapunov_nogo {k : ℕ} (hk : 1 ≤ k)
    {R p C : ℝ} (hR : 0 < R) (hp : 0 < p) (hC : 0 < C) :
    -- (1) Simultaneous expansion of |σ_0|, max, L^p, and clamped product
    (∃ x : Zeta8, R < emb0 x ∧
      (∀ j < k, parityZ8 ((z8PellStep^[j]) x) = 0) ∧
      emb0 x < emb0 ((z8PellStep^[k]) x) ∧
      max (emb0 x) (emb1 x) < max (emb0 ((z8PellStep^[k]) x)) (emb1 ((z8PellStep^[k]) x)) ∧
      (emb0 x ^ p + emb1 x ^ p) ^ (1 / p) <
        (emb0 ((z8PellStep^[k]) x) ^ p + emb1 ((z8PellStep^[k]) x) ^ p) ^ (1 / p) ∧
      max (emb0 x) C * max (emb1 x) C <
        max (emb0 ((z8PellStep^[k]) x)) C * max (emb1 ((z8PellStep^[k]) x)) C) ∧
    -- (2) Pure-odd expansion of conjugate embedding |σ_1|
    (∃ y : Zeta8, R < emb1 y ∧
      (∀ j < k, parityZ8 ((z8PellStep^[j]) y) = 1) ∧
      emb1 y < emb1 ((z8PellStep^[k]) y)) ∧
    -- (3) Unbounded 1-step algebraic norm explosion from units (normZ8 = 1)
    (∀ M : ℤ, ∃ u : Zeta8, normZ8 u = 1 ∧ R < emb0 u ∧ M < normZ8 (z8PellStep u)) ∧
    -- (4) Concrete 1-step unit norm explosion witness (m = 10)
    (normZ8 (pellUnit ^ 10) = 1 ∧ normZ8 (z8PellStep (pellUnit ^ 10)) = 3880898) := by
  have hs_lo : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi0_pos := emb0_piZ8_lt_one_and_pos.1
  have hpi0_lt1 := emb0_piZ8_lt_one_and_pos.2
  have hpi1_pos := emb1_piZ8_pos
  set lam : ℝ := 1 / emb0 piZ8
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]; rw [lt_div_iff₀ hpi0_pos, one_mul]; exact hpi0_lt1
  have hlamk_gt1 : 1 < lam ^ k := one_lt_pow₀ hlam_gt1 (by omega)
  have hlamk_pos : 0 < lam ^ k := by linarith
  have hpu0_gt2 : (2 : ℝ) < emb0 pellUnit := by rw [emb_special_values.2.2.1]; linarith
  have hpu1_pos : 0 < emb1 pellUnit := by rw [emb_special_values.2.2.2.1]; linarith
  have hpu1_lt_half : emb1 pellUnit < 1 / 2 := by rw [emb_special_values.2.2.2.1]; linarith
  have hpc1_gt2 : (2 : ℝ) < emb1 pellConj := by rw [emb_special_values.2.2.2.2.2.1]; linarith
  refine ⟨?_, ?_, ?_, z8PellStep_unit_norm_m10⟩
  · -- Part (1): Family 1 `x = pellUnit ^ m * piZ8 ^ k`
    have hlamkp_gt1 : 1 < (lam ^ k) ^ p := Real.one_lt_rpow hlamk_gt1 hp
    set δ : ℝ := (lam ^ k) ^ p - 1
    have hδ_pos : 0 < δ := by linarith
    set B1 : ℝ := emb1 piZ8 ^ k
    have hB1_pos : 0 < B1 := pow_pos hpi1_pos k
    set Bp : ℝ := B1 ^ p
    have hBp_pos : 0 < Bp := Real.rpow_pos_of_pos hB1_pos p
    set target0 : ℝ := max (max R C) (max B1 ((Bp / δ + 1) ^ (1 / p)))
    have hpi0k_pos : 0 < emb0 piZ8 ^ k := pow_pos hpi0_pos k
    obtain ⟨m1, hm1⟩ := exists_pow_two_gt (target0 / emb0 piZ8 ^ k)
    obtain ⟨m2, hm2⟩ := exists_pow_two_gt (B1 / C)
    set m : ℕ := max m1 m2
    have h2m_1 : target0 / emb0 piZ8 ^ k < (2 : ℝ) ^ m :=
      lt_of_lt_of_le hm1 (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
    have h2m_2 : B1 / C < (2 : ℝ) ^ m :=
      lt_of_lt_of_le hm2 (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    set x : Zeta8 := pellUnit ^ m * piZ8 ^ k
    have horb := z8PellStep_even_family m k
    have he0_x : emb0 x = emb0 pellUnit ^ m * emb0 piZ8 ^ k := by
      dsimp only [x]; rw [emb0_mul, emb0_pow, emb0_pow]
    have he1_x : emb1 x = emb1 pellUnit ^ m * B1 := by
      dsimp only [x, B1]; rw [emb1_mul, emb1_pow, emb1_pow]
    have he0_Tx : emb0 ((z8PellStep^[k]) x) = lam ^ k * emb0 x := by
      rw [horb.2, emb0_pow, he0_x]
      dsimp only [lam]
      have hne : emb0 piZ8 ^ k ≠ 0 := hpi0k_pos.ne'
      rw [one_div, inv_pow]
      field_simp
    have he1_Tx : emb1 ((z8PellStep^[k]) x) = emb1 pellUnit ^ m := by
      rw [horb.2, emb1_pow]
    have h2_le_pu : (2 : ℝ) ^ m ≤ emb0 pellUnit ^ m :=
      pow_le_pow_left₀ (by norm_num) hpu0_gt2.le m
    have he0_gt_target : target0 < emb0 x := by
      rw [he0_x]
      have h1 : target0 < (2 : ℝ) ^ m * emb0 piZ8 ^ k := (div_lt_iff₀ hpi0k_pos).mp h2m_1
      nlinarith [hpi0k_pos]
    have he0_gt_R : R < emb0 x :=
      lt_of_le_of_lt (le_trans (le_max_left R C) (le_max_left _ _)) he0_gt_target
    have he0_gt_C : C < emb0 x :=
      lt_of_le_of_lt (le_trans (le_max_right R C) (le_max_left _ _)) he0_gt_target
    have he0_gt_B1 : B1 < emb0 x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) he0_gt_target
    have he0_gt_rpow : (Bp / δ + 1) ^ (1 / p) < emb0 x :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) he0_gt_target
    have he0_pos : 0 < emb0 x := lt_trans hR he0_gt_R
    have he0_strict : emb0 x < emb0 ((z8PellStep^[k]) x) := by
      rw [he0_Tx]; nlinarith
    have hpu1m_le_half : emb1 pellUnit ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ hpu1_pos.le hpu1_lt_half.le m
    have hpu1m_le1 : emb1 pellUnit ^ m ≤ 1 := by
      calc emb1 pellUnit ^ m ≤ (1 / 2 : ℝ) ^ m := hpu1m_le_half
        _ ≤ 1 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        _ = 1 := one_pow m
    have he1_le_B1 : emb1 x ≤ B1 := by
      rw [he1_x]; nlinarith
    have he1_lt_C : emb1 x < C := by
      rw [he1_x]
      have hhalf_eq : (1 / 2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by rw [one_div, inv_pow, one_div]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hB1_lt : B1 < C * (2 : ℝ) ^ m := (div_lt_iff₀ hC).mp h2m_2 |> fun h => by linarith
      calc emb1 pellUnit ^ m * B1 ≤ (1 / 2 : ℝ) ^ m * B1 :=
            mul_le_mul_of_nonneg_right hpu1m_le_half hB1_pos.le
        _ = B1 / (2 : ℝ) ^ m := by rw [hhalf_eq]; ring
        _ < C := (div_lt_iff₀ h2m_pos).mpr (by linarith)
    have hpi1_gt1 : 1 < emb1 piZ8 := by
      unfold emb1; rw [emb_special_values.2.1, Real.lt_sqrt (by norm_num)]; linarith
    have hB1_ge1 : 1 ≤ B1 := one_le_pow₀ hpi1_gt1.le
    have he1_Tx_lt_C : emb1 ((z8PellStep^[k]) x) < C := by
      rw [he1_Tx]
      calc emb1 pellUnit ^ m ≤ emb1 pellUnit ^ m * B1 := by nlinarith [pow_nonneg hpu1_pos.le m]
        _ = emb1 x := he1_x.symm
        _ < C := he1_lt_C
    have hmax_strict : max (emb0 x) (emb1 x) <
        max (emb0 ((z8PellStep^[k]) x)) (emb1 ((z8PellStep^[k]) x)) := by
      have h1 : emb1 x ≤ emb0 x := le_of_lt (lt_of_le_of_lt he1_le_B1 he0_gt_B1)
      have h2 : emb1 ((z8PellStep^[k]) x) ≤ emb0 ((z8PellStep^[k]) x) :=
        le_trans (le_of_lt he1_Tx_lt_C) (le_of_lt (lt_trans he0_gt_C he0_strict))
      rw [max_eq_left h1, max_eq_left h2]
      exact he0_strict
    have hlp_strict : (emb0 x ^ p + emb1 x ^ p) ^ (1 / p) <
        (emb0 ((z8PellStep^[k]) x) ^ p + emb1 ((z8PellStep^[k]) x) ^ p) ^ (1 / p) := by
      have hbase_pos : 0 < Bp / δ + 1 := by positivity
      have he0p_gt : Bp / δ + 1 < emb0 x ^ p := by
        have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) he0_gt_rpow hp
        rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hlt
        exact hlt
      have he1p_le : emb1 x ^ p ≤ Bp :=
        Real.rpow_le_rpow (emb1_nonneg x) he1_le_B1 hp.le
      have hδe0 : Bp < δ * emb0 x ^ p := by
        have h1 : Bp / δ < emb0 x ^ p := by linarith
        exact (div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith
      have hTxp : emb0 ((z8PellStep^[k]) x) ^ p = (lam ^ k) ^ p * emb0 x ^ p := by
        rw [he0_Tx, Real.mul_rpow hlamk_pos.le he0_pos.le]
      have hsum_strict : emb0 x ^ p + emb1 x ^ p <
          emb0 ((z8PellStep^[k]) x) ^ p + emb1 ((z8PellStep^[k]) x) ^ p := by
        have he1Txp_nn : 0 ≤ emb1 ((z8PellStep^[k]) x) ^ p :=
          Real.rpow_nonneg (emb1_nonneg _) p
        have hlam_split : (lam ^ k) ^ p * emb0 x ^ p = emb0 x ^ p + δ * emb0 x ^ p := by
          dsimp only [δ]; ring
        rw [hTxp, hlam_split]
        linarith
      have hsum_nn : 0 ≤ emb0 x ^ p + emb1 x ^ p :=
        add_nonneg (Real.rpow_nonneg (emb0_nonneg x) p) (Real.rpow_nonneg (emb1_nonneg x) p)
      exact Real.rpow_lt_rpow hsum_nn hsum_strict (by positivity)
    have hclamp_strict : max (emb0 x) C * max (emb1 x) C <
        max (emb0 ((z8PellStep^[k]) x)) C * max (emb1 ((z8PellStep^[k]) x)) C := by
      rw [max_eq_left he0_gt_C.le, max_eq_left (lt_trans he0_gt_C he0_strict).le,
        max_eq_right he1_lt_C.le, max_eq_right he1_Tx_lt_C.le]
      exact mul_lt_mul_of_pos_right he0_strict hC
    exact ⟨x, he0_gt_R, horb.1, he0_strict, hmax_strict, hlp_strict, hclamp_strict⟩
  · -- Part (2): Family 2 `y = zeta8 + pellConj ^ m * piZ8 ^ k`
    set B1 : ℝ := emb1 piZ8 ^ k
    have hB1_pos : 0 < B1 := pow_pos hpi1_pos k
    set targetA : ℝ := max (R + 1) (2 / (lam ^ k - 1) + 1)
    obtain ⟨m, hm⟩ := exists_pow_two_gt (targetA / B1)
    set y : Zeta8 := zeta8 + pellConj ^ m * piZ8 ^ k
    have horb := z8PellStep_odd_family m k
    set A : ℝ := emb1 (pellConj ^ m * piZ8 ^ k)
    have hA_eq : A = emb1 pellConj ^ m * B1 := by
      dsimp only [A, B1]; rw [emb1_mul, emb1_pow, emb1_pow]
    have h2_le_pc : (2 : ℝ) ^ m ≤ emb1 pellConj ^ m :=
      pow_le_pow_left₀ (by norm_num) hpc1_gt2.le m
    have hA_gt : targetA < A := by
      rw [hA_eq]
      have h1 : targetA < (2 : ℝ) ^ m * B1 := (div_lt_iff₀ hB1_pos).mp hm
      nlinarith
    have hA_gt_R1 : R + 1 < A := lt_of_le_of_lt (le_max_left _ _) hA_gt
    have hA_gt_gap : 2 / (lam ^ k - 1) < A :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hA_gt.le)
    have hA'_eq : emb1 (pellConj ^ (m + k)) = lam ^ k * A := by
      rw [emb1_pow, pow_add, hA_eq]
      have hrat : emb1 pellConj = lam * emb1 piZ8 := by
        have h := emb1_pellConj_div_piZ8_eq
        dsimp only [lam]
        exact (div_eq_iff hpi1_pos.ne').mp h
      rw [hrat, mul_pow]
      dsimp only [B1]; ring
    have hy_lo : A - 1 ≤ emb1 y := by
      have h := emb1_sub_le_add (pellConj ^ m * piZ8 ^ k) zeta8
      rw [add_comm, emb_special_values.2.2.2.2.2.2.2] at h
      exact h
    have hy_hi : emb1 y ≤ A + 1 := by
      have h := emb1_add_le zeta8 (pellConj ^ m * piZ8 ^ k)
      rw [emb_special_values.2.2.2.2.2.2.2] at h
      linarith
    have hTy_lo : lam ^ k * A - 1 ≤ emb1 ((z8PellStep^[k]) y) := by
      rw [horb.2]
      have h := emb1_sub_le_add (pellConj ^ (m + k)) zeta8
      rw [add_comm (pellConj ^ (m + k)) zeta8, emb_special_values.2.2.2.2.2.2.2, hA'_eq] at h
      exact h
    have hgap : 2 < (lam ^ k - 1) * A := by
      have hpos : 0 < lam ^ k - 1 := by linarith
      exact (div_lt_iff₀ hpos).mp hA_gt_gap |> fun h => by linarith
    refine ⟨y, by linarith, horb.1, by linarith⟩
  · -- Part (3): Family 3 `u = pellUnit ^ m` (unbounded 1-step normZ8 explosion)
    intro M
    obtain ⟨m0, hm0⟩ := exists_pow_two_gt (max R (max (M : ℝ) 0 + 9))
    set m : ℕ := m0 + 2
    set u : Zeta8 := pellUnit ^ m
    have hm1 : 1 ≤ m := by omega
    have hid := z8PellStep_unit_norm_identity hm1
    have h2m_gt_R : R < (2 : ℝ) ^ m := by
      have h1 : R < (2 : ℝ) ^ m0 := lt_of_le_of_lt (le_max_left _ _) hm0
      have h2 : (2 : ℝ) ^ m0 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have he0_u : R < emb0 u := by
      dsimp only [u]; rw [emb0_pow]
      have hle : (2 : ℝ) ^ m ≤ emb0 pellUnit ^ m :=
        pow_le_pow_left₀ (by norm_num) hpu0_gt2.le m
      linarith
    have h2mm1_gt : max (M : ℝ) 0 + 9 < (2 : ℝ) ^ (m - 1) := by
      have h1 : max (M : ℝ) 0 + 9 < (2 : ℝ) ^ m0 := lt_of_le_of_lt (le_max_right _ _) hm0
      have h2 : (2 : ℝ) ^ m0 ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have he0_diff : (2 : ℝ) ^ (m - 1) - 1 ≤ emb0 (1 - pellUnit ^ (m - 1)) := by
      have hneg : emb0 (1 - pellUnit ^ (m - 1)) = emb0 (pellUnit ^ (m - 1) - 1) := by
        rw [← emb0_neg]; congr 1; ring
      rw [hneg]
      have hrev := emb0_sub_le_sub (pellUnit ^ (m - 1)) 1
      rw [emb0_pow, emb0_one] at hrev
      have hle : (2 : ℝ) ^ (m - 1) ≤ emb0 pellUnit ^ (m - 1) :=
        pow_le_pow_left₀ (by norm_num) hpu0_gt2.le (m - 1)
      linarith
    have he1_diff : (1 / 2 : ℝ) ≤ emb1 (1 - pellUnit ^ (m - 1)) := by
      have hrev := emb1_sub_le_sub 1 (pellUnit ^ (m - 1))
      rw [emb1_one, emb1_pow] at hrev
      have hle1 : emb1 pellUnit ^ (m - 1) ≤ (1 / 2 : ℝ) ^ (m - 1) :=
        pow_le_pow_left₀ hpu1_pos.le hpu1_lt_half.le (m - 1)
      have hle2 : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 / 2 := by
        have hpow : (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simpa using hpow
      linarith
    have hnorm_real : (M : ℝ) < (normZ8 (z8PellStep u) : ℝ) := by
      have h2n : 2 * (normZ8 (z8PellStep u) : ℝ) = (normZ8 (1 - pellUnit ^ (m - 1)) : ℝ) := by
        exact_mod_cast hid.2.2
      rw [← emb0Sq_mul_emb1Sq (1 - pellUnit ^ (m - 1)), ← emb0_sq, ← emb1_sq] at h2n
      set t : ℝ := (2 : ℝ) ^ (m - 1) - 1
      have ht_ge8 : 8 < t := by
        have : (0 : ℝ) ≤ max (M : ℝ) 0 := le_max_right _ _
        linarith
      have ht_gt_M : (M : ℝ) + 8 < t := by
        have : (M : ℝ) ≤ max (M : ℝ) 0 := le_max_left _ _
        linarith
      have ht_nn : 0 ≤ t := by linarith
      have hsq0 : t ^ 2 ≤ emb0 (1 - pellUnit ^ (m - 1)) ^ 2 :=
        pow_le_pow_left₀ ht_nn he0_diff 2
      have hsq1 : (1 / 4 : ℝ) ≤ emb1 (1 - pellUnit ^ (m - 1)) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) he1_diff 2
        linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      have hprod : t ^ 2 / 4 ≤ emb0 (1 - pellUnit ^ (m - 1)) ^ 2 *
          emb1 (1 - pellUnit ^ (m - 1)) ^ 2 := by
        have := mul_le_mul hsq0 hsq1 (by norm_num) (sq_nonneg _)
        linarith
      have ht2_gt : 8 * (M : ℝ) < t ^ 2 := by
        have h1 : 8 * t < t * t := mul_lt_mul_of_pos_right ht_ge8 (by linarith)
        have h2 : 8 * (M : ℝ) < 8 * t := by linarith
        linarith [show t ^ 2 = t * t by ring]
      linarith
    exact ⟨u, hid.1, he0_u, by exact_mod_cast hnorm_real⟩

end Part4MultiEmbeddingLyapunovNoGo

/-!
===============================================================================
PART 5: MASTER CAPSTONE
===============================================================================
-/

/-- **MASTER CAPSTONE (`function_field_and_cyclotomic_collatz_master`)**:
Unifies all four unconditional pillars of Report BQ `[BQ3]` & Report BR `[BR3]`:
1. **Exact Global Termination on `𝔽_2[t]` (`m(t) = t + 1`)**: every nonzero `f : Polynomial (ZMod 2)`
   reaches `1` in `≤ d(d + 3)/2` steps, `{1}` is the unique nonzero cycle, the sharp max consecutive
   odd run is `d` (attained at `X^d + 1`), and exact maximal stopping times for `d = 0..8` are
   `0, 2, 4, 7, 9, 13, 15, 18, 21`.
2. **Exact Non-Linear `t`-Adic Conjugacy & Phase Contrasts**: `f2ParityWord k` is a bijection on
   `(Fin k → ZMod 2)` preserving exact `t`-adic valuation yet strictly non-`𝔽_2`-linear for all
   `k ≥ 3`; `𝔽_2[t]` with `X^2 + X + 1` has `4`- and disjoint `8`-cycles; `𝔽_3[t]` breaks
   termination with period-`3`/`9` (`t + 1`) and period-`2`/`6`/`18` (`2t + 1`) cycles.
3. **Cyclotomic `ℤ[ζ_8]` Conjugate Pell-Unit Collatz `T_{1 - √2}`**: exact `π`-divisibility,
   fixed-point miracle `T_{1 - √2}(ζ_8) = ζ_8`, balanced embedding contraction product `= 1/2`
   (`1/√2` in modulus) in both embeddings, and all 4 exact periodic orbits `[1, 1, 2, 3]`.
4. **Rigorous Multi-Embedding Lyapunov No-Go Theorem**: rules out EVERY fixed-horizon `k`-step
   Archimedean (`|σ_0|`, `|σ_1|`, `max`, `L^p` for all `p > 0`, clamped product) and algebraic-norm
   Lyapunov termination certificate outside any finite box! -/
theorem function_field_and_cyclotomic_collatz_master :
    -- (1) Exact Global Termination on 𝔽_2[t] + Sharp Odd Runs + Exact Max Stopping Times d = 0..8
    ((∀ f : Polynomial (ZMod 2), f ≠ 0 →
        (∃ k : ℕ, k ≤ f.natDegree * (f.natDegree + 3) / 2 ∧ (f2CollatzStep^[k]) f = 1) ∧
        (∀ p : ℕ, 1 ≤ p → (f2CollatzStep^[p]) f = f → f = 1)) ∧
      (∀ d : ℕ, 1 ≤ d →
        (∀ f : Polynomial (ZMod 2), f.natDegree = d → f.coeff 0 ≠ 0 →
          ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ ((f2CollatzStep^[r]) f).coeff 0 = 0) ∧
        ((f2CollatzStep^[d]) (X ^ d + 1)).coeff 0 = 0 ∧
        ((f2CollatzStep^[d + 1]) (X ^ d + 1)).natDegree = d - 1) ∧
      (∀ f : Polynomial (ZMod 2), f ≠ 0 → f.natDegree = 8 →
        ∃ k ≤ 21, (f2CollatzStep^[k]) f = 1) ∧
      (∃ f : Polynomial (ZMod 2), f ≠ 0 ∧ f.natDegree = 8 ∧
        (f2CollatzStep^[21]) f = 1 ∧ ∀ j < 21, (f2CollatzStep^[j]) f ≠ 1)) ∧
    -- (2) Exact Bijective Non-Linear t-Adic Conjugacy + 𝔽_2(deg 2) & 𝔽_3 Phase Contrasts
    ((∀ k : ℕ, Function.Bijective (fun v : Fin k → ZMod 2 => f2ParityWord k (polyOfF2Vec k v))) ∧
      (∀ k : ℕ, 3 ≤ k →
        f2ParityWord k (1 + X) ≠ f2ParityWord k 1 + f2ParityWord k X) ∧
      (((f2CollatzStepM (X ^ 2 + X + 1))^[4]) 1 = 1 ∧
        ((f2CollatzStepM (X ^ 2 + X + 1))^[8]) (1 + X ^ 2) = 1 + X ^ 2) ∧
      (((f3CollatzStep 1 1)^[3]) (1 + X ^ 2) = 1 + X ^ 2 ∧
        ((f3CollatzStep 1 1)^[9]) (1 + X ^ 6) = 1 + X ^ 6 ∧
        ((f3CollatzStep 2 1)^[2]) 1 = 1 ∧
        ((f3CollatzStep 2 1)^[6]) (1 + X ^ 2) = 1 + X ^ 2 ∧
        ((f3CollatzStep 2 1)^[18]) (1 + X ^ 6) = 1 + X ^ 6)) ∧
    -- (3) Cyclotomic ℤ[ζ_8] Fixed-Point Miracle, Balanced Contraction 1/2, & 4 Exact Cycles
    ((∀ x : Zeta8, piZ8 ∣ x ↔ parityZ8 x = 0) ∧
      z8PellStep zeta8 = zeta8 ∧
      (1 / emb0Sq piZ8) * (emb0Sq pellConj / emb0Sq piZ8) = 1 / 2 ∧
      (1 / emb1Sq piZ8) * (emb1Sq pellConj / emb1Sq piZ8) = 1 / 2 ∧
      (z8PellStep 0 = 0 ∧ z8PellStep ⟨0, 1, 1, 1⟩ = ⟨1, 1, 0, 0⟩ ∧
        z8PellStep ⟨1, 1, 0, 0⟩ = ⟨0, 1, 1, 1⟩ ∧
        z8PellStep ⟨-2, -2, -1, 1⟩ = ⟨0, -2, -3, -2⟩ ∧
        z8PellStep ⟨0, -2, -3, -2⟩ = ⟨-1, 0, 1, 2⟩ ∧
        z8PellStep ⟨-1, 0, 1, 2⟩ = ⟨-2, -2, -1, 1⟩)) ∧
    -- (4) Multi-Embedding Lyapunov No-Go Barrier for ALL k ≥ 1, R > 0, p > 0, C > 0
    (∀ (k : ℕ) (_hk : 1 ≤ k) (R p C : ℝ) (_hR : 0 < R) (_hp : 0 < p) (_hC : 0 < C),
      (∃ x : Zeta8, R < emb0 x ∧
        emb0 x < emb0 ((z8PellStep^[k]) x) ∧
        max (emb0 x) (emb1 x) < max (emb0 ((z8PellStep^[k]) x)) (emb1 ((z8PellStep^[k]) x)) ∧
        (emb0 x ^ p + emb1 x ^ p) ^ (1 / p) <
          (emb0 ((z8PellStep^[k]) x) ^ p + emb1 ((z8PellStep^[k]) x) ^ p) ^ (1 / p) ∧
        max (emb0 x) C * max (emb1 x) C <
          max (emb0 ((z8PellStep^[k]) x)) C * max (emb1 ((z8PellStep^[k]) x)) C) ∧
      (∃ y : Zeta8, R < emb1 y ∧ emb1 y < emb1 ((z8PellStep^[k]) y)) ∧
      (∀ M : ℤ, ∃ u : Zeta8, normZ8 u = 1 ∧ R < emb0 u ∧ M < normZ8 (z8PellStep u))) := by
  have hstop := f2Collatz_sharp_max_stopping_times_deg0_to_8
  have hbij := f2ParityWord_bijective_and_nonlinear
  have hdeg2 := f2_deg2_mult_nontrivial_cycles
  have hf3 := f3_collatz_nontrivial_cycles
  have hmir := z8_fixed_point_miracle_and_balanced_contraction
  have hcyc := z8_four_exact_periodic_orbits
  refine ⟨⟨fun f hf => f2Collatz_global_termination hf,
      fun d hd => ⟨(f2Collatz_sharp_max_odd_run hd).1,
        (f2Collatz_sharp_max_odd_run hd).2.2.2.1, (f2Collatz_sharp_max_odd_run hd).2.2.2.2⟩,
      hstop.2.2.2.2.2.2.2.2.1, hstop.2.2.2.2.2.2.2.2.2⟩,
    ⟨hbij.1, hbij.2.2,
      ⟨hdeg2.1.1, hdeg2.2.1⟩,
      ⟨hf3.1.1, hf3.2.1.1, hf3.2.2.1.1, hf3.2.2.2.1.1, hf3.2.2.2.2.1⟩⟩,
    ⟨piZ8_dvd_iff_parityZ8_eq_zero, hmir.1.2.2, hmir.2.1, hmir.2.2.1,
      ⟨hcyc.1, hcyc.2.2.1.1, hcyc.2.2.1.2, hcyc.2.2.2.1.1, hcyc.2.2.2.1.2.1, hcyc.2.2.2.1.2.2⟩⟩,
    fun k hk R p C hR hp hC => ?_⟩
  have hng := z8_multi_embedding_lyapunov_nogo hk hR hp hC
  rcases hng.1 with ⟨x, hxR, _, hx0, hxm, hxlp, hxcl⟩
  rcases hng.2.1 with ⟨y, hyR, _, hy1⟩
  exact ⟨⟨x, hxR, hx0, hxm, hxlp, hxcl⟩, ⟨y, hyR, hy1⟩, hng.2.2.1⟩

end FunctionFieldAndCyclotomicCollatz

end
