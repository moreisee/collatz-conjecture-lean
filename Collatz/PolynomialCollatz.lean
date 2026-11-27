module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Collatz Dynamics over Finite Fields (`𝔽₂[X]`, `K[X]`, and Higher-Degree Multipliers)

This standalone module formalizes the polynomial and function-field Collatz theory of
Hicks–Mullen–Yucas–Zavislak (2008) and Snapp–Tracy (2008), contrasting the completely resolved
carry-free `𝔽₂[X]` problem with the emergence of arbitrarily large non-constant cycles over
odd-characteristic finite fields (`𝔽₃[X]`) and both infinite cycle families and provably
divergent orbits for higher-degree `𝔽₂[X]` multipliers:

1. **Part 1 — Exact Carry-Free `𝔽₂[X]` Collatz Conjecture (`ZMod 2`)**:
   - `polyCollatzStepF2`, `polyCollatzIterF2`, exact Gray-code compressed step
     `polyCollatzIterF2_two_odd`, and exact `X^m`-block transport
     `polyCollatzIterF2_two_mul_one_add_X_pow`.
   - `polyCollatz_conjecture_F2` and sharp quadratic upper bound
     `polyCollatz_conjecture_F2_bound` (`≤ d^2 + 2d`).
   - Complete classification `no_nontrivial_cycles_F2` (the unique nonzero cycle is `{1, X}`)
     and universal degree boundedness `no_divergent_orbits_F2`.
   - Exact first-hitting-time sharpness families `X^(2^r) + 1` (exact stopping time `3 * 2^r`)
     and `X^(2^r + 1) + 1` (exact stopping time `5 * 2^r + 1`).
2. **Part 2 — General Finite-Field `K[X]` Dynamics, Frobenius Semiconjugacy, & `𝔽₃[X]` Cycles**:
   - `polyCollatzStep` and `polyCollatzIter` over any `[Field K] [DecidableEq K]`, agreeing with
     `polyCollatzStepF2` over `ZMod 2`.
   - Universal degree bound `polyCollatzIter_natDegree_le` (`≤ f.natDegree + 1`) and
     `polyCollatz_eventually_periodic` over every finite field `[Fintype K] [Field K]`.
   - Constant-degree `2`-cycles `{C c, C c * X}` for every nonzero `c : K`.
   - Exact characteristic-`p` Frobenius semiconjugacy (`polyCollatzIter_expand_even`,
     `polyCollatzIter_expand_odd`, and exact minimal-period scaling `polyCollatz_expand_period`).
   - Concrete `𝔽₃[X]` non-constant `6`-cycles (`X^2 + X + 1` and `X^2 + 2*X + 2`) and the
     infinite family `X^(2 * 3^m) + X^(3^m) + 1` of degree `2 * 3^m` and exact minimal period
     `6 * 3^m`.
3. **Part 3 — Higher-Degree `𝔽₂[X]` Multipliers: Infinite Cycle Families & Explicit Divergence**:
   - `polyGenStepF2`, `polyGenIterF2`, and exact `q`-linearization `polyGenIterF2_two_mul_q`.
   - Infinite families of non-constant cycles of arbitrarily large degree and exact minimal period
     for `g = X^2 + X + 1` (`f_r = (X + 1)^(2^r - 2)`, degree `2^r - 2`, exact period `3 * 2^r`,
     including concrete `X^2 + 1` of exact period `12`) and `g = X^3 + X^2 + 1`
     (`f_r = (X + 1)^(2^r - 3)`, degree `2^r - 3`, exact period `4 * 2^r`, including concrete
     `X + 1` of exact period `16`).
   - Algebraic obstruction `no_periodic_valuation_divergence_F2` ruling out fixed-valuation
     periodic divergence.
   - Explicit infinite family of provably divergent orbits `polyDivStateA h` (`h ≠ 0`) for the
     minimal degree-`2` multiplier `g = X^2 + 1`, yielding the headline explicit divergent orbit
     `f₀ = X^4 + X + 1` (`polyGenIterF2_explicit_divergent_orbit`).
-/

@[expose] public section

open Polynomial

/-!
## Part 1: Exact Carry-Free `𝔽₂[X]` Collatz Conjecture
-/

section Part1F2Collatz

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

/-- Carry-free Collatz step on `𝔽₂[X]`: divide by `X` if the constant term vanishes,
otherwise map `f ↦ (X + 1) * f + 1`. -/
noncomputable def polyCollatzStepF2 (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  if f.coeff 0 = 0 then f.divX else (Polynomial.X + 1) * f + 1

/-- `k`-th iterate of `polyCollatzStepF2` on `𝔽₂[X]`. -/
noncomputable def polyCollatzIterF2 (k : ℕ) (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  polyCollatzStepF2^[k] f

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

private lemma zmod2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext n
  simp only [coeff_add, coeff_zero]
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc p.coeff n + p.coeff n = (2 : ZMod 2) * p.coeff n := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_add_cancel_left (p q : Polynomial (ZMod 2)) : p + (p + q) = q := by
  rw [← add_assoc, zmod2_add_self, zero_add]

private lemma zmod2_add_cancel_right (p q : Polynomial (ZMod 2)) : p + q + q = p := by
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma divX_X_mul {R : Type*} [Semiring R] (g : Polynomial R) :
    (Polynomial.X * g).divX = g := by
  ext n
  simp [coeff_divX, coeff_X_mul]

private lemma divX_add_X_mul {R : Type*} [Semiring R] (c : R) (g : Polynomial R) :
    (Polynomial.C c + Polynomial.X * g).divX = g := by
  ext n
  simp [coeff_divX, coeff_X_mul]

private lemma divX_one_add_X_mul {R : Type*} [Semiring R] (g : Polynomial R) :
    (1 + Polynomial.X * g).divX = g := by
  simpa using divX_add_X_mul (1 : R) g

private lemma monic_X_add_one {R : Type*} [Semiring R] :
    (Polynomial.X + 1 : Polynomial R).Monic := by
  simpa using monic_X_add_C (1 : R)

private lemma natDegree_X_add_one_pow {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    ((Polynomial.X + 1 : Polynomial R) ^ n).natDegree = n := by
  have h1 : (Polynomial.X + 1 : Polynomial R).natDegree = 1 := by simp
  rw [monic_X_add_one.natDegree_pow, h1, mul_one]

private lemma natDegree_divX_of_coeff_zero_eq_zero {R : Type*} [Semiring R] [NoZeroDivisors R]
    [Nontrivial R] {f : Polynomial R} (hf : f ≠ 0) (h0 : f.coeff 0 = 0) :
    f.divX ≠ 0 ∧ f.divX.natDegree + 1 = f.natDegree := by
  have hmul : Polynomial.X * f.divX = f := by
    have h := Polynomial.X_mul_divX_add f
    rw [h0, map_zero, add_zero] at h
    exact h
  have hdiv_ne : f.divX ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hf hmul.symm
  refine ⟨hdiv_ne, ?_⟩
  have hdeg := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := R)) hdiv_ne
  rw [hmul, Polynomial.natDegree_X] at hdeg
  omega

theorem polyCollatzStepF2_zero : polyCollatzStepF2 0 = 0 := by
  simp [polyCollatzStepF2]

theorem polyCollatzStepF2_even {f : Polynomial (ZMod 2)} (hf : f.coeff 0 = 0) :
    polyCollatzStepF2 f = f.divX := by
  simp [polyCollatzStepF2, hf]

theorem polyCollatzStepF2_odd {f : Polynomial (ZMod 2)} (hf : f.coeff 0 ≠ 0) :
    polyCollatzStepF2 f = (Polynomial.X + 1) * f + 1 := by
  simp [polyCollatzStepF2, hf]

theorem polyCollatzStepF2_one : polyCollatzStepF2 1 = Polynomial.X := by
  have h1 : ((1 : Polynomial (ZMod 2)).coeff 0) ≠ 0 := by simp
  rw [polyCollatzStepF2_odd h1]
  have h2 : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_add_self 1
  calc (Polynomial.X + 1) * 1 + 1 = Polynomial.X + (1 + 1) := by ring
    _ = Polynomial.X := by rw [h2, add_zero]

theorem polyCollatzStepF2_X : polyCollatzStepF2 Polynomial.X = 1 := by
  rw [polyCollatzStepF2_even (by simp)]
  simpa using divX_X_mul (1 : Polynomial (ZMod 2))

theorem polyCollatzStepF2_X_mul (g : Polynomial (ZMod 2)) :
    polyCollatzStepF2 (Polynomial.X * g) = g := by
  rw [polyCollatzStepF2_even (by simp)]
  exact divX_X_mul g

@[simp]
theorem polyCollatzIterF2_zero (f : Polynomial (ZMod 2)) : polyCollatzIterF2 0 f = f := rfl

theorem polyCollatzIterF2_succ (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyCollatzIterF2 (k + 1) f = polyCollatzStepF2 (polyCollatzIterF2 k f) :=
  Function.iterate_succ_apply' polyCollatzStepF2 k f

theorem polyCollatzIterF2_succ' (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyCollatzIterF2 (k + 1) f = polyCollatzIterF2 k (polyCollatzStepF2 f) :=
  Function.iterate_succ_apply polyCollatzStepF2 k f

theorem polyCollatzIterF2_add (a b : ℕ) (f : Polynomial (ZMod 2)) :
    polyCollatzIterF2 (a + b) f = polyCollatzIterF2 a (polyCollatzIterF2 b f) :=
  Function.iterate_add_apply polyCollatzStepF2 a b f

theorem polyCollatzIterF2_zero_poly (k : ℕ) : polyCollatzIterF2 k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyCollatzIterF2_succ, ih, polyCollatzStepF2_zero]

theorem polyCollatzIterF2_X_pow_mul (k : ℕ) (g : Polynomial (ZMod 2)) :
    polyCollatzIterF2 k (Polynomial.X ^ k * g) = g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyCollatzIterF2_succ', pow_succ', mul_assoc, polyCollatzStepF2_X_mul, ih]

theorem polyCollatzIterF2_X_pow (k : ℕ) : polyCollatzIterF2 k (Polynomial.X ^ k) = 1 := by
  simpa using polyCollatzIterF2_X_pow_mul k 1

theorem polyCollatzIterF2_one_eq (k : ℕ) :
    polyCollatzIterF2 k 1 = if Even k then 1 else Polynomial.X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyCollatzIterF2_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk1, polyCollatzStepF2_one]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk1, polyCollatzStepF2_X]

/-- Exact carry-free Gray-code compressed step on odd `f ∈ 𝔽₂[X]`:
two raw steps send `f` to `f + f.divX`. -/
theorem polyCollatzIterF2_two_odd {f : Polynomial (ZMod 2)} (hf : f.coeff 0 ≠ 0) :
    polyCollatzIterF2 2 f = f + f.divX := by
  have h1 : f.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hf
  have hstep1 : polyCollatzStepF2 f = (Polynomial.X + 1) * f + 1 := polyCollatzStepF2_odd hf
  have hsplit : Polynomial.X * f.divX + 1 = f := by
    have h := Polynomial.X_mul_divX_add f
    rw [h1, map_one] at h
    exact h
  have hfactor : (Polynomial.X + 1) * f + 1 = Polynomial.X * (f + f.divX) := by
    calc (Polynomial.X + 1) * f + 1
        = Polynomial.X * f + (f + 1) := by ring
      _ = Polynomial.X * f + (Polynomial.X * f.divX + 1 + 1) := by rw [hsplit]
      _ = Polynomial.X * f + Polynomial.X * f.divX := by rw [zmod2_add_cancel_right]
      _ = Polynomial.X * (f + f.divX) := by ring
  rw [polyCollatzIterF2_succ', polyCollatzIterF2_succ', polyCollatzIterF2_zero,
    hstep1, hfactor, polyCollatzStepF2_X_mul]

/-- Exact `X^m`-block transport in `𝔽₂[X]`: `2k` steps advance `1 + X^m * h` to
`1 + X^(m - k) * (X + 1)^k * h` for every `k ≤ m`. -/
theorem polyCollatzIterF2_two_mul_one_add_X_pow (m k : ℕ) (h : Polynomial (ZMod 2)) (hk : k ≤ m) :
    polyCollatzIterF2 (2 * k) (1 + Polynomial.X ^ m * h) =
      1 + Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ k * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, polyCollatzIterF2_add, ih hkm]
    set q : Polynomial (ZMod 2) :=
      Polynomial.X ^ (m - (k + 1)) * (Polynomial.X + 1) ^ k * h
    have hrew : 1 + Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ k * h =
        1 + Polynomial.X * q := by
      rw [hsub, pow_succ']
      dsimp [q]
      ring
    rw [hrew]
    have hodd : (1 + Polynomial.X * q).coeff 0 ≠ 0 := by
      simp
    rw [polyCollatzIterF2_two_odd hodd, divX_one_add_X_mul]
    dsimp [q]
    rw [pow_succ]
    ring

/-- Every polynomial `f ∈ 𝔽₂[X]` of positive degree strictly drops in degree within
at most `2 * f.natDegree + 1` steps. -/
theorem polyCollatzIterF2_degree_drop {f : Polynomial (ZMod 2)} (hf : f ≠ 0)
    (hd : 1 ≤ f.natDegree) :
    ∃ k ≤ 2 * f.natDegree + 1,
      polyCollatzIterF2 k f ≠ 0 ∧ (polyCollatzIterF2 k f).natDegree < f.natDegree := by
  by_cases h0 : f.coeff 0 = 0
  · refine ⟨1, by omega, ?_⟩
    rw [polyCollatzIterF2_succ', polyCollatzIterF2_zero, polyCollatzStepF2_even h0]
    have ⟨hne, hdeg⟩ := natDegree_divX_of_coeff_zero_eq_zero hf h0
    exact ⟨hne, by omega⟩
  · have hcoeff1 : f.coeff 0 = 1 := zmod2_eq_one_of_ne_zero h0
    have hf1_ne : f + 1 ≠ 0 := by
      intro hzero
      have hfeq : f = 1 := by
        calc f = f + 1 + 1 := (zmod2_add_cancel_right f 1).symm
          _ = 1 := by rw [hzero, zero_add]
      rw [hfeq, natDegree_one] at hd
      omega
    set m : ℕ := (f + 1).natTrailingDegree
    have hf1_c0 : (f + 1).coeff 0 = 0 := by
      simp [hcoeff1]
      rfl
    have hm_pos : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      have hne0 : (f + 1).coeff m ≠ 0 := coeff_natTrailingDegree_eq_zero.not.mpr hf1_ne
      rw [hm0] at hne0
      exact hne0 hf1_c0
    have hf1_deg : (f + 1).natDegree = f.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      rw [natDegree_one]
      omega
    have hm_le : m ≤ f.natDegree := by
      rw [← hf1_deg]
      exact natTrailingDegree_le_natDegree (f + 1)
    have hdvd : Polynomial.X ^ m ∣ f + 1 := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd'
      exact coeff_eq_zero_of_lt_natTrailingDegree hd'
    rcases hdvd with ⟨h, hh⟩
    have hh_ne : h ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hh
      exact hf1_ne hh
    have hh_c0 : h.coeff 0 = 1 := by
      apply zmod2_eq_one_of_ne_zero
      intro hc0
      have hne0 : (f + 1).coeff m ≠ 0 := coeff_natTrailingDegree_eq_zero.not.mpr hf1_ne
      rw [hh] at hne0
      have hcm : (Polynomial.X ^ m * h).coeff m = h.coeff 0 := by
        simpa using Polynomial.coeff_X_pow_mul h m 0
      rw [hcm] at hne0
      exact hne0 hc0
    have hf_eq : f = 1 + Polynomial.X ^ m * h := by
      calc f = 1 + (f + 1) := by rw [add_comm f 1, zmod2_add_cancel_left]
        _ = 1 + Polynomial.X ^ m * h := by rw [hh]
    have hdeg_sum : m + h.natDegree = f.natDegree := by
      have hdeg_mul := Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_ne_zero (R := ZMod 2))) hh_ne
      rw [← hh, hf1_deg, natDegree_X_pow] at hdeg_mul
      exact hdeg_mul.symm
    set g : Polynomial (ZMod 2) := 1 + (Polynomial.X + 1) ^ m * h
    have hstep2m : polyCollatzIterF2 (2 * m) f = g := by
      rw [hf_eq, polyCollatzIterF2_two_mul_one_add_X_pow m m h le_rfl]
      simp [g]
    have hg_c0 : g.coeff 0 = 0 := by
      have hX1 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_one, zero_add,
          one_pow]
      show (1 + (Polynomial.X + 1) ^ m * h).coeff 0 = 0
      rw [coeff_add, mul_coeff_zero, hX1, hh_c0, mul_one]
      simp
      rfl
    have hmonic : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m).Monic :=
      monic_X_add_one.pow m
    have hprod_ne : (Polynomial.X + 1) ^ m * h ≠ 0 :=
      mul_ne_zero hmonic.ne_zero hh_ne
    have hprod_deg : ((Polynomial.X + 1) ^ m * h).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_mul hmonic.ne_zero hh_ne, natDegree_X_add_one_pow, hdeg_sum]
    have hg_deg : g.natDegree = f.natDegree := by
      dsimp [g]
      rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
      · exact hprod_deg
      · rw [natDegree_one, hprod_deg]; omega
    have hg_ne : g ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hg_deg
      omega
    refine ⟨2 * m + 1, by omega, ?_⟩
    rw [polyCollatzIterF2_succ, hstep2m, polyCollatzStepF2_even hg_c0]
    have ⟨hne, hdeg⟩ := natDegree_divX_of_coeff_zero_eq_zero hg_ne hg_c0
    exact ⟨hne, by omega⟩

/-- Sharp quadratic stopping-time bound for the `𝔽₂[X]` Collatz conjecture: every nonzero
`f ∈ 𝔽₂[X]` reaches `1` in at most `f.natDegree ^ 2 + 2 * f.natDegree` steps. -/
theorem polyCollatz_conjecture_F2_bound (f : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree, polyCollatzIterF2 k f = 1 := by
  suffices h : ∀ d : ℕ, ∀ f : Polynomial (ZMod 2), f ≠ 0 → f.natDegree ≤ d →
      ∃ k ≤ d ^ 2 + 2 * d, polyCollatzIterF2 k f = 1 from
    h f.natDegree f hf le_rfl
  intro d
  induction d with
  | zero =>
    intro f hf hd0
    have hfeq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0)
    have hc0 : f.coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hfeq
      exact hf hfeq
    have h1 : f = 1 := by
      rw [hfeq, zmod2_eq_one_of_ne_zero hc0, map_one]
    exact ⟨0, by omega, h1⟩
  | succ d ih =>
    intro f hf hd
    by_cases hle : f.natDegree ≤ d
    · rcases ih f hf hle with ⟨k, hk, h1⟩
      refine ⟨k, ?_, h1⟩
      nlinarith
    · have hd_eq : f.natDegree = d + 1 := by omega
      rcases polyCollatzIterF2_degree_drop hf (by omega) with ⟨k₁, hk₁, hg_ne, hg_lt⟩
      rcases ih (polyCollatzIterF2 k₁ f) hg_ne (by omega) with ⟨k₂, hk₂, h1⟩
      refine ⟨k₂ + k₁, ?_, ?_⟩
      · nlinarith
      · rw [polyCollatzIterF2_add, h1]

/-- **Carry-free `𝔽₂[X]` Collatz Conjecture** (Hicks–Mullen–Yucas–Zavislak 2008):
every nonzero polynomial in `𝔽₂[X]` eventually reaches `1`. -/
theorem polyCollatz_conjecture_F2 (f : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    ∃ k : ℕ, polyCollatzIterF2 k f = 1 := by
  rcases polyCollatz_conjecture_F2_bound f hf with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- Universal degree invariant for `polyCollatzIterF2`: along every orbit, `natDegree` never
exceeds `f.natDegree + 1`. -/
theorem polyCollatzIterF2_natDegree_le (k : ℕ) (f : Polynomial (ZMod 2)) :
    (polyCollatzIterF2 k f).natDegree ≤ f.natDegree + 1 := by
  suffices h : (polyCollatzIterF2 k f).natDegree ≤ f.natDegree ∨
      ((polyCollatzIterF2 k f).coeff 0 = 0 ∧ (polyCollatzIterF2 k f).natDegree ≤ f.natDegree + 1) by
    rcases h with h1 | ⟨_, h2⟩ <;> omega
  induction k with
  | zero => exact Or.inl le_rfl
  | succ k ih =>
    rw [polyCollatzIterF2_succ]
    set g := polyCollatzIterF2 k f
    by_cases h0 : g.coeff 0 = 0
    · rw [polyCollatzStepF2_even h0]
      by_cases hg : g = 0
      · left; simp [hg]
      · have ⟨_, hdeg⟩ := natDegree_divX_of_coeff_zero_eq_zero hg h0
        left
        rcases ih with h1 | ⟨_, h2⟩ <;> omega
    · have h1 : g.natDegree ≤ f.natDegree := by
        rcases ih with hle | ⟨hc, _⟩
        · exact hle
        · exact (h0 hc).elim
      rw [polyCollatzStepF2_odd h0]
      right
      refine ⟨?_, ?_⟩
      · have hg1 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero h0
        simp [mul_coeff_zero, hg1]
        rfl
      · have hdeg_mul : ((Polynomial.X + 1) * g).natDegree ≤ g.natDegree + 1 := by
          have hX1_deg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
          calc ((Polynomial.X + 1) * g).natDegree
              ≤ (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree + g.natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 + g.natDegree := by rw [hX1_deg]
            _ = g.natDegree + 1 := by omega
        calc ((Polynomial.X + 1) * g + 1).natDegree
            ≤ max ((Polynomial.X + 1) * g).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ f.natDegree + 1 := by
            rw [natDegree_one]
            omega

/-- No divergent orbits exist in `𝔽₂[X]`. -/
theorem no_divergent_orbits_F2 (f : Polynomial (ZMod 2)) :
    ∃ B : ℕ, ∀ k : ℕ, (polyCollatzIterF2 k f).natDegree ≤ B :=
  ⟨f.natDegree + 1, fun k => polyCollatzIterF2_natDegree_le k f⟩

private lemma polyCollatzIterF2_mul_period {f : Polynomial (ZMod 2)} {p : ℕ}
    (hp : polyCollatzIterF2 p f = f) (m : ℕ) :
    polyCollatzIterF2 (m * p) f = f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, polyCollatzIterF2_add, hp, ih]

/-- Complete classification of nonzero cycles in `𝔽₂[X]`: the unique nonzero cycle is `{1, X}`. -/
theorem no_nontrivial_cycles_F2 {f : Polynomial (ZMod 2)} {p : ℕ} (hf : f ≠ 0) (hp : 0 < p)
    (hcyc : polyCollatzIterF2 p f = f) :
    f = 1 ∨ f = Polynomial.X := by
  rcases polyCollatz_conjecture_F2 f hf with ⟨k, hk⟩
  have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have heq : f = polyCollatzIterF2 (k * p - k) 1 := by
    calc f = polyCollatzIterF2 (k * p) f := (polyCollatzIterF2_mul_period hcyc k).symm
      _ = polyCollatzIterF2 ((k * p - k) + k) f := by rw [Nat.sub_add_cancel hle]
      _ = polyCollatzIterF2 (k * p - k) (polyCollatzIterF2 k f) := polyCollatzIterF2_add _ _ _
      _ = polyCollatzIterF2 (k * p - k) 1 := by rw [hk]
  rw [heq, polyCollatzIterF2_one_eq]
  split_ifs <;> simp

private lemma X_add_one_pow_two_pow_F2 (r : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r) = Polynomial.X ^ (2 ^ r) + 1 := by
  simpa using add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 r

/-- Exact stopping time of `X^(2^r) + 1` in `𝔽₂[X]`: it reaches `1` in `3 * 2^r` steps. -/
theorem polyCollatzIterF2_X_pow_two_pow_add_one (r : ℕ) :
    polyCollatzIterF2 (3 * 2 ^ r) (Polynomial.X ^ (2 ^ r) + 1) = 1 := by
  have h2r : polyCollatzIterF2 (2 * 2 ^ r) (Polynomial.X ^ (2 ^ r) + 1) =
      Polynomial.X ^ (2 ^ r) := by
    rw [add_comm, show Polynomial.X ^ (2 ^ r) = Polynomial.X ^ (2 ^ r) * (1 : Polynomial (ZMod 2))
      by simp, polyCollatzIterF2_two_mul_one_add_X_pow (2 ^ r) (2 ^ r) 1 le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, X_add_one_pow_two_pow_F2]
    rw [add_comm (Polynomial.X ^ (2 ^ r)) 1, zmod2_add_cancel_left]
  rw [show 3 * 2 ^ r = 2 ^ r + 2 * 2 ^ r by omega, polyCollatzIterF2_add, h2r,
    polyCollatzIterF2_X_pow]

/-- Exact minimality of the stopping time `3 * 2^r` for `X^(2^r) + 1`. -/
theorem polyCollatzIterF2_X_pow_two_pow_add_one_exact (r j : ℕ) (hj : j < 3 * 2 ^ r) :
    polyCollatzIterF2 j (Polynomial.X ^ (2 ^ r) + 1) ≠ 1 := by
  have h2pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  by_cases hlt : j < 2 * 2 ^ r
  · set q := j / 2
    have hq_lt : q < 2 ^ r := by omega
    have h2q : polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1) =
        1 + Polynomial.X ^ (2 ^ r - q) * (Polynomial.X + 1) ^ q := by
      rw [add_comm, show Polynomial.X ^ (2 ^ r) = Polynomial.X ^ (2 ^ r) * (1 : Polynomial (ZMod 2))
        by simp, polyCollatzIterF2_two_mul_one_add_X_pow (2 ^ r) q 1 (by omega)]
      simp
    have hmonic : (Polynomial.X ^ (2 ^ r - q) * (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ q).Monic :=
      (monic_X_pow (2 ^ r - q)).mul ((monic_X_add_C 1).pow q)
    have hdeg_prod : (Polynomial.X ^ (2 ^ r - q) *
        (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ q).natDegree = 2 ^ r := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
          (monic_X_add_one.pow q).ne_zero,
        natDegree_X_pow, natDegree_X_add_one_pow]
      omega
    have hdeg_2q : (polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1)).natDegree = 2 ^ r := by
      rw [h2q, add_comm, natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_prod
      · rw [natDegree_one, hdeg_prod]; omega
    by_cases hpar : j = 2 * q
    · rw [hpar]
      intro h1
      rw [h1, natDegree_one] at hdeg_2q
      omega
    · have hj_eq : j = 2 * q + 1 := by omega
      rw [hj_eq, polyCollatzIterF2_succ]
      have hodd : (polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1)).coeff 0 ≠ 0 := by
        rw [h2q]
        have hsub : 2 ^ r - q = (2 ^ r - q - 1) + 1 := by omega
        rw [hsub, pow_succ', mul_assoc]
        simp
      rw [polyCollatzStepF2_odd hodd]
      have hg_ne : polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1) ≠ 0 := by
        intro hz
        rw [hz, natDegree_zero] at hdeg_2q
        omega
      have hdeg_mul : ((Polynomial.X + 1) *
          polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1)).natDegree = 2 ^ r + 1 := by
        have hX1_deg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
        rw [Polynomial.natDegree_mul monic_X_add_one.ne_zero hg_ne, hX1_deg, hdeg_2q]
        omega
      have hdeg_step : ((Polynomial.X + 1) *
          polyCollatzIterF2 (2 * q) (Polynomial.X ^ (2 ^ r) + 1) + 1).natDegree = 2 ^ r + 1 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact hdeg_mul
        · rw [natDegree_one, hdeg_mul]; omega
      intro h1
      rw [h1, natDegree_one] at hdeg_step
      omega
  · have h2r : polyCollatzIterF2 (2 * 2 ^ r) (Polynomial.X ^ (2 ^ r) + 1) =
        Polynomial.X ^ (2 ^ r) := by
      rw [add_comm, show Polynomial.X ^ (2 ^ r) = Polynomial.X ^ (2 ^ r) * (1 : Polynomial (ZMod 2))
        by simp, polyCollatzIterF2_two_mul_one_add_X_pow (2 ^ r) (2 ^ r) 1 le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, X_add_one_pow_two_pow_F2]
      rw [add_comm (Polynomial.X ^ (2 ^ r)) 1, zmod2_add_cancel_left]
    set t := j - 2 * 2 ^ r
    have hj_eq : j = t + 2 * 2 ^ r := by omega
    have ht_lt : t < 2 ^ r := by omega
    rw [hj_eq, polyCollatzIterF2_add, h2r,
      show Polynomial.X ^ (2 ^ r) = Polynomial.X ^ t * (Polynomial.X ^ (2 ^ r - t) : Polynomial (ZMod 2))
        by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      polyCollatzIterF2_X_pow_mul]
    intro h1
    have hdeg := congrArg Polynomial.natDegree h1
    rw [natDegree_X_pow, natDegree_one] at hdeg
    omega

/-- Exact stopping time of `X^(2^r + 1) + 1` in `𝔽₂[X]`: it reaches `1` in `5 * 2^r + 1` steps,
exceeding `5 * deg - 4` for arbitrarily large degree `d = 2^r + 1`. -/
theorem polyCollatzIterF2_X_pow_two_pow_succ_add_one (r : ℕ) :
    polyCollatzIterF2 (5 * 2 ^ r + 1) (Polynomial.X ^ (2 ^ r + 1) + 1) = 1 := by
  cases r with
  | zero =>
    simpa using polyCollatzIterF2_X_pow_two_pow_add_one 1
  | succ r =>
    set N : ℕ := 2 ^ (r + 1)
    have hN2 : 2 ≤ N := by
      change 2 ≤ 2 ^ (r + 1)
      exact Nat.le_self_pow (Nat.succ_ne_zero r) (2 : ℕ)
    have hstep1 : polyCollatzIterF2 (2 * N) (Polynomial.X ^ (N + 1) + 1) =
        1 + Polynomial.X + Polynomial.X ^ (N + 1) := by
      have hrew : (Polynomial.X ^ (N + 1) + 1 : Polynomial (ZMod 2)) =
          1 + Polynomial.X ^ N * Polynomial.X := by
        rw [pow_succ]; ring
      rw [hrew, polyCollatzIterF2_two_mul_one_add_X_pow N N Polynomial.X le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [X_add_one_pow_two_pow_F2]
      rw [pow_succ]; ring
    have hstep2 : polyCollatzIterF2 3 (1 + Polynomial.X + Polynomial.X ^ (N + 1)) =
        1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1) := by
      have hodd : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)).coeff 0 ≠ 0 := by
        have hrew : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)) =
            1 + Polynomial.X * (1 + Polynomial.X ^ N) := by rw [pow_succ']; ring
        rw [hrew]
        simp
      have h2 : polyCollatzIterF2 2 (1 + Polynomial.X + Polynomial.X ^ (N + 1)) =
          Polynomial.X * (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) := by
        rw [polyCollatzIterF2_two_odd hodd]
        have hrew : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)) =
            1 + Polynomial.X * (1 + Polynomial.X ^ N) := by rw [pow_succ']; ring
        rw [hrew, divX_one_add_X_mul]
        have hN : N = (N - 1) + 1 := by omega
        calc 1 + Polynomial.X * (1 + Polynomial.X ^ N) + (1 + Polynomial.X ^ N)
            = (1 + 1) + Polynomial.X + Polynomial.X ^ N + Polynomial.X ^ (N + 1) := by
              rw [pow_succ']; ring
          _ = Polynomial.X + Polynomial.X ^ ((N - 1) + 1) + Polynomial.X ^ ((N - 1) + 1 + 1) := by
              rw [zmod2_add_self, zero_add, ← hN]
          _ = Polynomial.X * (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) := by
              rw [pow_succ, pow_succ]; ring
      rw [show (3 : ℕ) = 1 + 2 by rfl, polyCollatzIterF2_add, h2,
        polyCollatzIterF2_succ', polyCollatzIterF2_zero, polyCollatzStepF2_X_mul]
    have hstep3 : polyCollatzIterF2 (2 * (N - 1)) (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) =
        Polynomial.X ^ N := by
      rw [polyCollatzIterF2_two_mul_one_add_X_pow (N - 1) (N - 1) (Polynomial.X + 1) le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [← pow_succ, Nat.sub_add_cancel (by omega), X_add_one_pow_two_pow_F2,
        add_comm (Polynomial.X ^ N) 1, zmod2_add_cancel_left]
    have htot : 5 * N + 1 = N + (2 * (N - 1) + (3 + 2 * N)) := by omega
    rw [htot, polyCollatzIterF2_add, polyCollatzIterF2_add, polyCollatzIterF2_add,
      hstep1, hstep2, hstep3, polyCollatzIterF2_X_pow]

/-- Exact minimality of the stopping time `5 * 2^r + 1` for `X^(2^r + 1) + 1`. -/
theorem polyCollatzIterF2_X_pow_two_pow_succ_add_one_exact (r j : ℕ) (hj : j < 5 * 2 ^ r + 1) :
    polyCollatzIterF2 j (Polynomial.X ^ (2 ^ r + 1) + 1) ≠ 1 := by
  cases r with
  | zero =>
    simpa using polyCollatzIterF2_X_pow_two_pow_add_one_exact 1 j (by omega)
  | succ r =>
    set N : ℕ := 2 ^ (r + 1)
    have hN2 : 2 ≤ N := by
      change 2 ≤ 2 ^ (r + 1)
      exact Nat.le_self_pow (Nat.succ_ne_zero r) (2 : ℕ)
    have hrew0 : Polynomial.X ^ (N + 1) + 1 =
        (1 : Polynomial (ZMod 2)) + Polynomial.X ^ N * Polynomial.X := by
      rw [pow_succ]; ring
    have hstep1 : polyCollatzIterF2 (2 * N) (Polynomial.X ^ (N + 1) + 1) =
        1 + Polynomial.X + Polynomial.X ^ (N + 1) := by
      rw [hrew0, polyCollatzIterF2_two_mul_one_add_X_pow N N Polynomial.X le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [X_add_one_pow_two_pow_F2, pow_succ]; ring
    have hodd_mid : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)).coeff 0 ≠ 0 := by
      have hrew : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)) =
          1 + Polynomial.X * (1 + Polynomial.X ^ N) := by rw [pow_succ']; ring
      rw [hrew]
      simp
    have hmid2 : polyCollatzIterF2 2 (1 + Polynomial.X + Polynomial.X ^ (N + 1)) =
        Polynomial.X * (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) := by
      rw [polyCollatzIterF2_two_odd hodd_mid]
      have hrew : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)) =
          1 + Polynomial.X * (1 + Polynomial.X ^ N) := by rw [pow_succ']; ring
      rw [hrew, divX_one_add_X_mul]
      have hN : N = (N - 1) + 1 := by omega
      calc 1 + Polynomial.X * (1 + Polynomial.X ^ N) + (1 + Polynomial.X ^ N)
          = (1 + 1) + Polynomial.X + Polynomial.X ^ N + Polynomial.X ^ (N + 1) := by
            rw [pow_succ']; ring
        _ = Polynomial.X + Polynomial.X ^ ((N - 1) + 1) + Polynomial.X ^ ((N - 1) + 1 + 1) := by
            rw [zmod2_add_self, zero_add, ← hN]
        _ = Polynomial.X * (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) := by
            rw [pow_succ, pow_succ]; ring
    have hstep2 : polyCollatzIterF2 (2 * N + 3) (Polynomial.X ^ (N + 1) + 1) =
        1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1) := by
      rw [show 2 * N + 3 = 1 + (2 + 2 * N) by omega, polyCollatzIterF2_add,
        polyCollatzIterF2_add, hstep1, hmid2,
        polyCollatzIterF2_succ', polyCollatzIterF2_zero, polyCollatzStepF2_X_mul]
    have hstep3 : polyCollatzIterF2 (4 * N + 1) (Polynomial.X ^ (N + 1) + 1) =
        Polynomial.X ^ N := by
      rw [show 4 * N + 1 = 2 * (N - 1) + (2 * N + 3) by omega, polyCollatzIterF2_add, hstep2,
        polyCollatzIterF2_two_mul_one_add_X_pow (N - 1) (N - 1) (Polynomial.X + 1) le_rfl]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [← pow_succ, Nat.sub_add_cancel (by omega), X_add_one_pow_two_pow_F2,
        add_comm (Polynomial.X ^ N) 1, zmod2_add_cancel_left]
    by_cases h1 : j < 2 * N
    · set q := j / 2
      have hq_lt : q < N := by omega
      have h2q : polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1) =
          1 + Polynomial.X ^ (N - q) * (Polynomial.X + 1) ^ q * Polynomial.X := by
        rw [hrew0, polyCollatzIterF2_two_mul_one_add_X_pow N q Polynomial.X (by omega)]
      have hmonic : (Polynomial.X ^ (N - q) * (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ q *
          Polynomial.X).Monic :=
        ((monic_X_pow (N - q)).mul ((monic_X_add_C 1).pow q)).mul monic_X
      have hdeg_prod : (Polynomial.X ^ (N - q) * (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ q *
          Polynomial.X).natDegree = N + 1 := by
        rw [Polynomial.natDegree_mul
            ((monic_X_pow (N - q)).mul (monic_X_add_one.pow q)).ne_zero
            Polynomial.X_ne_zero,
          Polynomial.natDegree_mul (monic_X_pow (N - q)).ne_zero
            (monic_X_add_one.pow q).ne_zero,
          natDegree_X_pow, natDegree_X_add_one_pow, natDegree_X]
        omega
      have hdeg_2q : (polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1)).natDegree = N + 1 := by
        rw [h2q, add_comm, natDegree_add_eq_left_of_natDegree_lt]
        · exact hdeg_prod
        · rw [natDegree_one, hdeg_prod]; omega
      by_cases hpar : j = 2 * q
      · rw [hpar]; intro heq; rw [heq, natDegree_one] at hdeg_2q; omega
      · have hj_eq : j = 2 * q + 1 := by omega
        rw [hj_eq, polyCollatzIterF2_succ]
        have hodd : (polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1)).coeff 0 ≠ 0 := by
          rw [h2q]
          have hsub : N - q = (N - q - 1) + 1 := by omega
          rw [hsub, pow_succ', mul_assoc, mul_assoc]
          simp
        rw [polyCollatzStepF2_odd hodd]
        have hg_ne : polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1) ≠ 0 := by
          intro hz; rw [hz, natDegree_zero] at hdeg_2q; omega
        have hdeg_step : ((Polynomial.X + 1) *
            polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1) + 1).natDegree = N + 2 := by
          have hdm : ((Polynomial.X + 1) *
              polyCollatzIterF2 (2 * q) (Polynomial.X ^ (N + 1) + 1)).natDegree = N + 2 := by
            have hX1_deg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
            rw [Polynomial.natDegree_mul monic_X_add_one.ne_zero hg_ne, hX1_deg, hdeg_2q]
            omega
          rw [natDegree_add_eq_left_of_natDegree_lt]
          · exact hdm
          · rw [natDegree_one, hdm]; omega
        intro heq; rw [heq, natDegree_one] at hdeg_step; omega
    · by_cases h2 : j < 2 * N + 3
      · have hcases : j = 2 * N ∨ j = 2 * N + 1 ∨ j = 2 * N + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [hstep1]
          intro heq
          have hdeg : (1 + Polynomial.X + Polynomial.X ^ (N + 1) : Polynomial (ZMod 2)).natDegree =
              N + 1 := by
            rw [add_comm (1 + Polynomial.X), natDegree_add_eq_left_of_natDegree_lt]
            · exact natDegree_X_pow (N + 1)
            · have hle : (1 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 1 := by
                rw [add_comm]; simp
              rw [natDegree_X_pow, hle]; omega
          rw [heq, natDegree_one] at hdeg; omega
        · rw [polyCollatzIterF2_succ, hstep1, polyCollatzStepF2_odd hodd_mid]
          intro heq
          have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) heq
          rw [coeff_add, mul_coeff_zero, coeff_add, coeff_X_zero] at hc0
          simp at hc0
        · rw [show 2 * N + 2 = 2 + 2 * N by omega, polyCollatzIterF2_add, hstep1, hmid2]
          intro heq
          have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) heq
          simp at hc0
      · by_cases h3 : j < 4 * N + 1
        · set s := j - (2 * N + 3)
          have hs_lt : s < 2 * (N - 1) := by omega
          set q := s / 2
          have hq_lt : q < N - 1 := by omega
          have h2q : polyCollatzIterF2 (2 * q) (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) =
              1 + Polynomial.X ^ (N - 1 - q) * (Polynomial.X + 1) ^ (q + 1) := by
            rw [polyCollatzIterF2_two_mul_one_add_X_pow (N - 1) q (Polynomial.X + 1) (by omega),
              mul_assoc, ← pow_succ]
          have hdeg_prod : (Polynomial.X ^ (N - 1 - q) *
              (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (q + 1)).natDegree = N := by
            rw [Polynomial.natDegree_mul (monic_X_pow (N - 1 - q)).ne_zero
                (monic_X_add_one.pow (q + 1)).ne_zero,
              natDegree_X_pow, natDegree_X_add_one_pow]
            omega
          have hdeg_2q : (polyCollatzIterF2 (2 * q)
              (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1))).natDegree = N := by
            rw [h2q, add_comm, natDegree_add_eq_left_of_natDegree_lt]
            · exact hdeg_prod
            · rw [natDegree_one, hdeg_prod]; omega
          have hj_rew : polyCollatzIterF2 j (Polynomial.X ^ (N + 1) + 1) =
              polyCollatzIterF2 s (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1)) := by
            rw [show j = s + (2 * N + 3) by omega, polyCollatzIterF2_add, hstep2]
          rw [hj_rew]
          by_cases hpar : s = 2 * q
          · rw [hpar]; intro heq; rw [heq, natDegree_one] at hdeg_2q; omega
          · have hs_eq : s = 2 * q + 1 := by omega
            rw [hs_eq, polyCollatzIterF2_succ]
            have hodd : (polyCollatzIterF2 (2 * q)
                (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1))).coeff 0 ≠ 0 := by
              rw [h2q]
              have hsub : N - 1 - q = (N - 1 - q - 1) + 1 := by omega
              rw [hsub, pow_succ', mul_assoc]
              simp
            rw [polyCollatzStepF2_odd hodd]
            intro heq
            have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) heq
            have h1c : (polyCollatzIterF2 (2 * q)
                (1 + Polynomial.X ^ (N - 1) * (Polynomial.X + 1))).coeff 0 = 1 :=
              zmod2_eq_one_of_ne_zero hodd
            rw [coeff_add, mul_coeff_zero, coeff_add, coeff_X_zero] at hc0
            simp [h1c] at hc0
        · set t := j - (4 * N + 1)
          have ht_lt : t < N := by omega
          rw [show j = t + (4 * N + 1) by omega, polyCollatzIterF2_add, hstep3,
            show Polynomial.X ^ N = Polynomial.X ^ t * (Polynomial.X ^ (N - t) : Polynomial (ZMod 2))
              by rw [← pow_add, Nat.add_sub_of_le (by omega)],
            polyCollatzIterF2_X_pow_mul]
          intro heq
          have hdeg := congrArg Polynomial.natDegree heq
          rw [natDegree_X_pow, natDegree_one] at hdeg
          omega

end Part1F2Collatz

/-!
## Part 2: General Finite-Field `K[X]` Dynamics, Frobenius Semiconjugacy, & `𝔽₃[X]` Cycles
-/

section Part2GeneralFieldCollatz

/-- General field polynomial Collatz step over `K[X]`: divide by `X` if `f.coeff 0 = 0`,
otherwise map `f ↦ (X + 1) * f - C (f.coeff 0)` (which eliminates the constant term). -/
noncomputable def polyCollatzStep {K : Type*} [Field K] [DecidableEq K]
    (f : Polynomial K) : Polynomial K :=
  if f.coeff 0 = 0 then f.divX else (Polynomial.X + 1) * f - Polynomial.C (f.coeff 0)

/-- `k`-th iterate of `polyCollatzStep` on `K[X]`. -/
noncomputable def polyCollatzIter {K : Type*} [Field K] [DecidableEq K]
    (k : ℕ) (f : Polynomial K) : Polynomial K :=
  polyCollatzStep^[k] f

theorem polyCollatzStep_zero {K : Type*} [Field K] [DecidableEq K] :
    polyCollatzStep (0 : Polynomial K) = 0 := by
  simp [polyCollatzStep]

theorem polyCollatzStep_even {K : Type*} [Field K] [DecidableEq K] {f : Polynomial K}
    (hf : f.coeff 0 = 0) :
    polyCollatzStep f = f.divX := by
  simp [polyCollatzStep, hf]

theorem polyCollatzStep_odd {K : Type*} [Field K] [DecidableEq K] {f : Polynomial K}
    (hf : f.coeff 0 ≠ 0) :
    polyCollatzStep f = (Polynomial.X + 1) * f - Polynomial.C (f.coeff 0) := by
  simp [polyCollatzStep, hf]

theorem polyCollatzStep_X_mul {K : Type*} [Field K] [DecidableEq K] (g : Polynomial K) :
    polyCollatzStep (Polynomial.X * g) = g := by
  rw [polyCollatzStep_even (by simp)]
  exact divX_X_mul g

@[simp]
theorem polyCollatzIter_zero {K : Type*} [Field K] [DecidableEq K] (f : Polynomial K) :
    polyCollatzIter 0 f = f := rfl

theorem polyCollatzIter_succ {K : Type*} [Field K] [DecidableEq K] (k : ℕ) (f : Polynomial K) :
    polyCollatzIter (k + 1) f = polyCollatzStep (polyCollatzIter k f) :=
  Function.iterate_succ_apply' polyCollatzStep k f

theorem polyCollatzIter_succ' {K : Type*} [Field K] [DecidableEq K] (k : ℕ) (f : Polynomial K) :
    polyCollatzIter (k + 1) f = polyCollatzIter k (polyCollatzStep f) :=
  Function.iterate_succ_apply polyCollatzStep k f

theorem polyCollatzIter_add {K : Type*} [Field K] [DecidableEq K] (a b : ℕ) (f : Polynomial K) :
    polyCollatzIter (a + b) f = polyCollatzIter a (polyCollatzIter b f) :=
  Function.iterate_add_apply polyCollatzStep a b f

theorem polyCollatzIter_X_pow_mul {K : Type*} [Field K] [DecidableEq K]
    (k : ℕ) (g : Polynomial K) :
    polyCollatzIter k (Polynomial.X ^ k * g) = g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyCollatzIter_succ', pow_succ', mul_assoc, polyCollatzStep_X_mul, ih]

/-- Over `ZMod 2`, the general field map `polyCollatzStep` agrees identically with `polyCollatzStepF2`. -/
theorem polyCollatzStep_ZMod2_eq (f : Polynomial (ZMod 2)) :
    polyCollatzStep f = polyCollatzStepF2 f := by
  by_cases h0 : f.coeff 0 = 0
  · rw [polyCollatzStep_even h0, polyCollatzStepF2_even h0]
  · have h1 : f.coeff 0 = 1 := zmod2_eq_one_of_ne_zero h0
    rw [polyCollatzStep_odd h0, polyCollatzStepF2_odd h0, h1, map_one]
    have hneg : (-1 : Polynomial (ZMod 2)) = 1 := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp
      · simp
    rw [sub_eq_add_neg, hneg]

theorem polyCollatzIter_ZMod2_eq (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyCollatzIter k f = polyCollatzIterF2 k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyCollatzIter_succ, polyCollatzIterF2_succ, ih, polyCollatzStep_ZMod2_eq]

/-- Exact compressed odd step over any field `K`: two raw steps send an odd `f ∈ K[X]`
to `C (f.coeff 0) + (X + 1) * f.divX`. -/
theorem polyCollatzIter_two_odd {K : Type*} [Field K] [DecidableEq K] {f : Polynomial K}
    (hf : f.coeff 0 ≠ 0) :
    polyCollatzIter 2 f = Polynomial.C (f.coeff 0) + (Polynomial.X + 1) * f.divX := by
  have hfactor : (Polynomial.X + 1) * f - Polynomial.C (f.coeff 0) =
      Polynomial.X * (Polynomial.C (f.coeff 0) + (Polynomial.X + 1) * f.divX) := by
    have hsplit := Polynomial.X_mul_divX_add f
    calc (Polynomial.X + 1) * f - Polynomial.C (f.coeff 0)
        = (Polynomial.X + 1) * (Polynomial.X * f.divX + Polynomial.C (f.coeff 0)) -
            Polynomial.C (f.coeff 0) := by rw [hsplit]
      _ = Polynomial.X * (Polynomial.C (f.coeff 0) + (Polynomial.X + 1) * f.divX) := by ring
  rw [polyCollatzIter_succ', polyCollatzIter_succ', polyCollatzIter_zero,
    polyCollatzStep_odd hf, hfactor, polyCollatzStep_X_mul]

/-- Universal degree invariant over ANY field `K` (finite or infinite):
along every orbit of `polyCollatzStep`, `natDegree` never exceeds `f.natDegree + 1`. -/
theorem polyCollatzIter_natDegree_le {K : Type*} [Field K] [DecidableEq K]
    (k : ℕ) (f : Polynomial K) :
    (polyCollatzIter k f).natDegree ≤ f.natDegree + 1 := by
  suffices h : (polyCollatzIter k f).natDegree ≤ f.natDegree ∨
      ((polyCollatzIter k f).coeff 0 = 0 ∧ (polyCollatzIter k f).natDegree ≤ f.natDegree + 1) by
    rcases h with h1 | ⟨_, h2⟩ <;> omega
  induction k with
  | zero => exact Or.inl le_rfl
  | succ k ih =>
    rw [polyCollatzIter_succ]
    set g := polyCollatzIter k f
    by_cases h0 : g.coeff 0 = 0
    · rw [polyCollatzStep_even h0]
      by_cases hg : g = 0
      · left; simp [hg]
      · have ⟨_, hdeg⟩ := natDegree_divX_of_coeff_zero_eq_zero hg h0
        left
        rcases ih with h1 | ⟨_, h2⟩ <;> omega
    · have h1 : g.natDegree ≤ f.natDegree := by
        rcases ih with hle | ⟨hc, _⟩
        · exact hle
        · exact (h0 hc).elim
      rw [polyCollatzStep_odd h0]
      right
      refine ⟨?_, ?_⟩
      · simp [mul_coeff_zero]
      · have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := by simp
        have hdeg_mul : ((Polynomial.X + 1) * g).natDegree ≤ g.natDegree + 1 := by
          calc ((Polynomial.X + 1) * g).natDegree
              ≤ (Polynomial.X + 1 : Polynomial K).natDegree + g.natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 + g.natDegree := by rw [hX1_deg]
            _ = g.natDegree + 1 := by omega
        calc ((Polynomial.X + 1) * g - Polynomial.C (g.coeff 0)).natDegree
            ≤ max ((Polynomial.X + 1) * g).natDegree (Polynomial.C (g.coeff 0)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ f.natDegree + 1 := by
            rw [natDegree_C]
            omega

/-- No divergent orbits exist for `polyCollatzStep` over any field `K`. -/
theorem polyCollatz_no_divergent_orbits_field {K : Type*} [Field K] [DecidableEq K]
    (f : Polynomial K) :
    ∃ B : ℕ, ∀ k : ℕ, (polyCollatzIter k f).natDegree ≤ B :=
  ⟨f.natDegree + 1, fun k => polyCollatzIter_natDegree_le k f⟩

private lemma finite_poly_natDegree_le {K : Type*} [Semiring K] [Finite K] (N : ℕ) :
    Finite {g : Polynomial K // g.natDegree ≤ N} := by
  let φ : {g : Polynomial K // g.natDegree ≤ N} → (Fin (N + 1) → K) :=
    fun g i => g.1.coeff i.1
  have hφ : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    ext n
    by_cases hn : n ≤ N
    · exact congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
    · have h1 : g₁.1.natDegree < n := by have := g₁.2; omega
      have h2 : g₂.1.natDegree < n := by have := g₂.2; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
  exact Finite.of_injective φ hφ

/-- Over EVERY finite field `K`, every polynomial orbit of `polyCollatzStep` is eventually periodic. -/
theorem polyCollatz_eventually_periodic {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : Polynomial K) :
    ∃ m p : ℕ, 0 < p ∧ polyCollatzIter (m + p) f = polyCollatzIter m f := by
  have : Finite {g : Polynomial K // g.natDegree ≤ f.natDegree + 1} :=
    finite_poly_natDegree_le (f.natDegree + 1)
  let seq : ℕ → {g : Polynomial K // g.natDegree ≤ f.natDegree + 1} :=
    fun k => ⟨polyCollatzIter k f, polyCollatzIter_natDegree_le k f⟩
  rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨i, j, hne, heq⟩
  have hval : polyCollatzIter i f = polyCollatzIter j f := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨i, j - i, by omega, ?_⟩
    rw [Nat.add_sub_of_le (le_of_lt hij), hval.symm]
  · refine ⟨j, i - j, by omega, ?_⟩
    rw [Nat.add_sub_of_le (le_of_lt hji), hval]

/-- Every nonzero constant `c ∈ K` steps to `C c * X`. -/
theorem polyCollatzStep_C {K : Type*} [Field K] [DecidableEq K] {c : K} (hc : c ≠ 0) :
    polyCollatzStep (Polynomial.C c) = Polynomial.C c * Polynomial.X := by
  rw [polyCollatzStep_odd (by simpa using hc)]
  simp only [coeff_C_zero]
  ring

/-- `C c * X` steps back to `C c`. -/
theorem polyCollatzStep_C_mul_X {K : Type*} [Field K] [DecidableEq K] (c : K) :
    polyCollatzStep (Polynomial.C c * Polynomial.X) = Polynomial.C c := by
  rw [mul_comm, polyCollatzStep_X_mul]

/-- Exact `2`-cycle `{C c, C c * X}` for every nonzero constant `c ∈ K`. -/
theorem polyCollatzIter_C_eq {K : Type*} [Field K] [DecidableEq K] {c : K} (hc : c ≠ 0) (k : ℕ) :
    polyCollatzIter k (Polynomial.C c) = if Even k then Polynomial.C c else Polynomial.C c * Polynomial.X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyCollatzIter_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk1, polyCollatzStep_C hc]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk1, polyCollatzStep_C_mul_X]

/-- Every nonzero constant `c ∈ K` has exact minimal period `2` (`C c ≠ C c * X`). -/
theorem polyCollatzIter_two_C {K : Type*} [Field K] [DecidableEq K] {c : K} (hc : c ≠ 0) :
    polyCollatzIter 2 (Polynomial.C c) = Polynomial.C c ∧
      polyCollatzStep (Polynomial.C c) ≠ Polynomial.C c := by
  refine ⟨by simpa using polyCollatzIter_C_eq hc 2, ?_⟩
  rw [polyCollatzStep_C hc]
  intro heq
  have h1 := congrArg (fun p : Polynomial K => p.coeff 1) heq
  simp [coeff_C, hc] at h1

/-- Distinct nonzero constants `c₁ ≠ c₂` in `K` generate completely disjoint `2`-cycles
(giving `|K| - 1` distinct constant-degree `2`-cycles over every finite field `K`). -/
theorem polyCollatz_constant_cycles_disjoint {K : Type*} [Field K] [DecidableEq K]
    {c₁ c₂ : K} (h₁ : c₁ ≠ 0) (hne : c₁ ≠ c₂) (k : ℕ) :
    polyCollatzIter k (Polynomial.C c₁) ≠ Polynomial.C c₂ := by
  rw [polyCollatzIter_C_eq h₁ k]
  split_ifs
  · intro h
    exact hne (Polynomial.C_injective h)
  · intro h
    have h0 := congrArg (fun p : Polynomial K => p.coeff 1) h
    simp [coeff_C, h₁] at h0

/-- Exact `X^m`-block transport over any field `K`: `2k` steps send `C c + X^m * g` (`c ≠ 0`)
to `C c + X^(m - k) * (X + 1)^k * g` for all `k ≤ m`. -/
theorem polyCollatzIter_two_mul_C_add_X_pow {K : Type*} [Field K] [DecidableEq K]
    {c : K} (hc : c ≠ 0) (m k : ℕ) (g : Polynomial K) (hk : k ≤ m) :
    polyCollatzIter (2 * k) (Polynomial.C c + Polynomial.X ^ m * g) =
      Polynomial.C c + Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ k * g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, polyCollatzIter_add, ih hkm]
    set q : Polynomial K := Polynomial.X ^ (m - (k + 1)) * (Polynomial.X + 1) ^ k * g
    have hrew : Polynomial.C c + Polynomial.X ^ (m - k) * (Polynomial.X + 1) ^ k * g =
        Polynomial.C c + Polynomial.X * q := by
      rw [hsub, pow_succ']
      dsimp [q]
      ring
    rw [hrew]
    have hc0 : (Polynomial.C c + Polynomial.X * q).coeff 0 = c := by simp
    have hodd : (Polynomial.C c + Polynomial.X * q).coeff 0 ≠ 0 := by rw [hc0]; exact hc
    rw [polyCollatzIter_two_odd hodd, hc0, divX_add_X_mul]
    dsimp [q]
    rw [pow_succ]
    ring

/-- **Frobenius Semiconjugacy (Even Case)** in any prime characteristic `p`:
`p` steps on `expand K p f` equal `expand K p (polyCollatzStep f)` when `f.coeff 0 = 0`. -/
theorem polyCollatzIter_expand_even {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] {f : Polynomial K} (hf : f.coeff 0 = 0) :
    polyCollatzIter p (Polynomial.expand K p f) = Polynomial.expand K p (polyCollatzStep f) := by
  have hmul : f = Polynomial.X * f.divX := by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, map_zero, add_zero] at h
    exact h.symm
  rw [polyCollatzStep_even hf]
  conv_lhs => rw [hmul]
  rw [map_mul, Polynomial.expand_X, polyCollatzIter_X_pow_mul]

/-- **Frobenius Semiconjugacy (Odd Case)** in any prime characteristic `p`:
`2 * p` steps on `expand K p f` equal `expand K p (polyCollatzIter 2 f)` when `f.coeff 0 ≠ 0`. -/
theorem polyCollatzIter_expand_odd {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {f : Polynomial K} (hf : f.coeff 0 ≠ 0) :
    polyCollatzIter (2 * p) (Polynomial.expand K p f) =
      Polynomial.expand K p (polyCollatzIter 2 f) := by
  have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
    rw [add_comm]
    exact (Polynomial.X_mul_divX_add f).symm
  have hexp : Polynomial.expand K p f =
      Polynomial.C (f.coeff 0) + Polynomial.X ^ p * Polynomial.expand K p f.divX := by
    conv_lhs => rw [hsplit]
    rw [map_add, Polynomial.expand_C, map_mul, Polynomial.expand_X]
  rw [hexp, polyCollatzIter_two_mul_C_add_X_pow hf p p (Polynomial.expand K p f.divX) le_rfl]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hfrob : (Polynomial.X + 1 : Polynomial K) ^ p = Polynomial.X ^ p + 1 := by
    simpa using add_pow_char (Polynomial.X : Polynomial K) 1 p
  rw [hfrob, polyCollatzIter_two_odd hf, map_add, Polynomial.expand_C, map_mul, map_add,
    Polynomial.expand_X, map_one]

/-- Block-aligned Frobenius semiconjugacy: whenever `polyCollatzIter m h` has nonzero constant
term, `p * m` steps on `expand K p h` equal `expand K p (polyCollatzIter m h)`. -/
theorem polyCollatzIter_expand_of_end_odd {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ m : ℕ, ∀ h : Polynomial K, (polyCollatzIter m h).coeff 0 ≠ 0 →
      polyCollatzIter (p * m) (Polynomial.expand K p h) =
        Polynomial.expand K p (polyCollatzIter m h) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h hm_odd
    cases m with
    | zero => simp
    | succ m' =>
      by_cases h0 : h.coeff 0 = 0
      · have hrew : p * (m' + 1) = p * m' + p := by ring
        rw [hrew, polyCollatzIter_add, polyCollatzIter_expand_even p h0, polyCollatzIter_succ']
        apply ih m' (Nat.lt_succ_self m') (polyCollatzStep h)
        rwa [← polyCollatzIter_succ']
      · cases m' with
        | zero =>
          exfalso
          rw [polyCollatzIter_succ', polyCollatzIter_zero, polyCollatzStep_odd h0] at hm_odd
          simp [mul_coeff_zero] at hm_odd
        | succ m'' =>
          have hrew : p * (m'' + 2) = p * m'' + 2 * p := by ring
          have hit2 : polyCollatzIter (m'' + 2) h = polyCollatzIter m'' (polyCollatzIter 2 h) :=
            polyCollatzIter_add m'' 2 h
          rw [hrew, polyCollatzIter_add, polyCollatzIter_expand_odd p h0, hit2]
          apply ih m'' (by omega) (polyCollatzIter 2 h)
          rwa [← hit2]

private lemma polyCollatzIter_mul_period_field {K : Type*} [Field K] [DecidableEq K]
    {f : Polynomial K} {n : ℕ} (hn : polyCollatzIter n f = f) (m : ℕ) :
    polyCollatzIter (m * n) f = f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, polyCollatzIter_add, hn, ih]

private lemma expand_odd_interior_ne_expand {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [hp : Fact p.Prime] {c : K} (g f : Polynomial K) (hg : g ≠ 0)
    {q : ℕ} (hq0 : 0 < q) (hqp : q < p) :
    Polynomial.C c + Polynomial.X ^ (p - q) * (Polynomial.X + 1) ^ q *
      Polynomial.expand K p g ≠ Polynomial.expand K p f := by
  intro heq
  set d := g.natTrailingDegree
  have hdvd : Polynomial.X ^ d ∣ g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    exact coeff_eq_zero_of_lt_natTrailingDegree hi
  rcases hdvd with ⟨u, hu⟩
  have hu0 : u.coeff 0 ≠ 0 := by
    intro h0
    have hne : g.coeff d ≠ 0 := coeff_natTrailingDegree_eq_zero.not.mpr hg
    rw [hu] at hne
    have hcm : (Polynomial.X ^ d * u).coeff d = u.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul u d 0
    rw [hcm] at hne
    exact hne h0
  set idx := p * d + (p - q)
  have hidx_pos : 0 < idx := by omega
  have hndvd : ¬ p ∣ idx := by
    intro hd_p
    have hdiv_sub : p ∣ (p - q) := by
      have hsub := Nat.dvd_sub hd_p (Nat.dvd_mul_right p d)
      simpa [idx] using hsub
    have hle := Nat.le_of_dvd (by omega) hdiv_sub
    omega
  have hrhs : (Polynomial.expand K p f).coeff idx = 0 := by
    rw [Polynomial.coeff_expand hp.out.pos]
    simp [hndvd]
  have hexp_g : Polynomial.expand K p g = Polynomial.X ^ (p * d) * Polynomial.expand K p u := by
    rw [hu, map_mul, map_pow, Polynomial.expand_X, ← pow_mul]
  have hlhs_rew : Polynomial.X ^ (p - q) * (Polynomial.X + 1) ^ q * Polynomial.expand K p g =
      Polynomial.X ^ idx * ((Polynomial.X + 1) ^ q * Polynomial.expand K p u) := by
    rw [hexp_g]
    have hpow : Polynomial.X ^ idx = (Polynomial.X : Polynomial K) ^ (p * d) * Polynomial.X ^ (p - q) := by
      rw [← pow_add]
    rw [hpow]
    ring
  have hlhs : (Polynomial.C c + Polynomial.X ^ (p - q) * (Polynomial.X + 1) ^ q *
      Polynomial.expand K p g).coeff idx = u.coeff 0 := by
    rw [hlhs_rew, coeff_add, coeff_C_of_ne_zero hidx_pos.ne', zero_add]
    have hcm := Polynomial.coeff_X_pow_mul ((Polynomial.X + 1) ^ q * Polynomial.expand K p u) idx 0
    rw [zero_add] at hcm
    rw [hcm, mul_coeff_zero]
    have hX1 : ((Polynomial.X + 1 : Polynomial K) ^ q).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_one, zero_add,
        one_pow]
    have hu_exp : (Polynomial.expand K p u).coeff 0 = u.coeff 0 := by
      rw [Polynomial.coeff_expand hp.out.pos]
      simp
    rw [hX1, hu_exp, one_mul]
  have hcoeff := congrArg (fun P : Polynomial K => P.coeff idx) heq
  rw [hlhs, hrhs] at hcoeff
  exact hu0 hcoeff

private lemma polyCollatzIter_expand_hits_only_multiples {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (f : Polynomial K) (hf_odd : f.coeff 0 ≠ 0) :
    ∀ m : ℕ, ∀ h : Polynomial K,
      (polyCollatzIter m h).coeff 0 ≠ 0 →
      (∀ t < m, (polyCollatzIter t h).coeff 0 ≠ 0 → (polyCollatzIter t h).divX ≠ 0) →
      ∀ r < p * m, polyCollatzIter r (Polynomial.expand K p h) = Polynomial.expand K p f →
        p ∣ r ∧ polyCollatzIter (r / p) h = f := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h hm_odd hdiv r hr hhit
    cases m with
    | zero => omega
    | succ m' =>
      by_cases h0 : h.coeff 0 = 0
      · by_cases hrp : r < p
        · exfalso
          have hmul : h = Polynomial.X * h.divX := by
            have hx := Polynomial.X_mul_divX_add h
            rw [h0, map_zero, add_zero] at hx
            exact hx.symm
          have hexp_h : Polynomial.expand K p h =
              Polynomial.X ^ r * (Polynomial.X ^ (p - r) * Polynomial.expand K p h.divX) := by
            conv_lhs => rw [hmul]
            rw [map_mul, Polynomial.expand_X, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hrp)]
          rw [hexp_h, polyCollatzIter_X_pow_mul] at hhit
          have hc0 := congrArg (fun P : Polynomial K => P.coeff 0) hhit
          have hsub : p - r = (p - r - 1) + 1 := by omega
          rw [hsub, pow_succ', mul_assoc, coeff_X_mul_zero] at hc0
          have hf0 : (Polynomial.expand K p f).coeff 0 = f.coeff 0 := by
            rw [Polynomial.coeff_expand hp.out.pos]; simp
          rw [hf0] at hc0
          exact hf_odd hc0.symm
        · have hstep_hit : polyCollatzIter (r - p) (Polynomial.expand K p (polyCollatzStep h)) =
              Polynomial.expand K p f := by
            rw [← polyCollatzIter_expand_even p h0, ← polyCollatzIter_add,
              Nat.sub_add_cancel (by omega)]
            exact hhit
          have hdiv' : ∀ t < m', (polyCollatzIter t (polyCollatzStep h)).coeff 0 ≠ 0 →
              (polyCollatzIter t (polyCollatzStep h)).divX ≠ 0 := by
            intro t ht hto
            rw [← polyCollatzIter_succ'] at hto ⊢
            exact hdiv (t + 1) (by omega) hto
          have hm'_odd : (polyCollatzIter m' (polyCollatzStep h)).coeff 0 ≠ 0 := by
            rwa [← polyCollatzIter_succ']
          have hsub_lt : r - p < p * m' := by
            have : p * (m' + 1) = p * m' + p := by ring
            omega
          rcases ih m' (Nat.lt_succ_self m') (polyCollatzStep h) hm'_odd hdiv' (r - p) hsub_lt
              hstep_hit with ⟨hdvd, hiter⟩
          refine ⟨?_, ?_⟩
          · rw [← Nat.sub_add_cancel (show p ≤ r by omega)]
            exact dvd_add hdvd (dvd_refl p)
          · have hdiv_eq : r / p = (r - p) / p + 1 :=
              Nat.div_eq_sub_div hp.out.pos (by omega)
            rw [hdiv_eq, polyCollatzIter_succ']
            exact hiter
      · cases m' with
        | zero =>
          exfalso
          rw [polyCollatzIter_succ', polyCollatzIter_zero, polyCollatzStep_odd h0] at hm_odd
          simp [mul_coeff_zero] at hm_odd
        | succ m'' =>
          by_cases hr0 : r = 0
          · subst hr0
            refine ⟨dvd_zero p, ?_⟩
            simp only [Nat.zero_div, polyCollatzIter_zero] at hhit ⊢
            exact Polynomial.expand_injective hp.out.pos hhit
          · by_cases hr2p : r < 2 * p
            · exfalso
              have hdiv_h : h.divX ≠ 0 := hdiv 0 (by omega) (by simpa using h0)
              have hsplit : h = Polynomial.C (h.coeff 0) + Polynomial.X * h.divX := by
                rw [add_comm]; exact (Polynomial.X_mul_divX_add h).symm
              have hexp_h : Polynomial.expand K p h =
                  Polynomial.C (h.coeff 0) + Polynomial.X ^ p * Polynomial.expand K p h.divX := by
                conv_lhs => rw [hsplit]
                rw [map_add, Polynomial.expand_C, map_mul, Polynomial.expand_X]
              set q := r / 2
              have hq_lt : q < p := by omega
              have h2q : polyCollatzIter (2 * q) (Polynomial.expand K p h) =
                  Polynomial.C (h.coeff 0) +
                    Polynomial.X ^ (p - q) * (Polynomial.X + 1) ^ q *
                      Polynomial.expand K p h.divX := by
                rw [hexp_h]
                exact polyCollatzIter_two_mul_C_add_X_pow h0 p q (Polynomial.expand K p h.divX)
                  (le_of_lt hq_lt)
              by_cases hpar : r = 2 * q
              · rw [hpar, h2q] at hhit
                exact expand_odd_interior_ne_expand p h.divX f hdiv_h (by omega) hq_lt hhit
              · have hr_eq : r = 2 * q + 1 := by omega
                rw [hr_eq, polyCollatzIter_succ, h2q] at hhit
                have h2q_odd : (Polynomial.C (h.coeff 0) +
                    Polynomial.X ^ (p - q) * (Polynomial.X + 1) ^ q *
                      Polynomial.expand K p h.divX).coeff 0 ≠ 0 := by
                  have hsub : p - q = (p - q - 1) + 1 := by omega
                  rw [hsub, pow_succ', mul_assoc, mul_assoc]
                  simp [h0]
                rw [polyCollatzStep_odd h2q_odd] at hhit
                have hc0 := congrArg (fun P : Polynomial K => P.coeff 0) hhit
                have hf0 : (Polynomial.expand K p f).coeff 0 = f.coeff 0 := by
                  rw [Polynomial.coeff_expand hp.out.pos]; simp
                rw [hf0] at hc0
                simp [mul_coeff_zero] at hc0
                exact hf_odd hc0.symm
            · have hstep_hit : polyCollatzIter (r - 2 * p)
                  (Polynomial.expand K p (polyCollatzIter 2 h)) = Polynomial.expand K p f := by
                rw [← polyCollatzIter_expand_odd p h0, ← polyCollatzIter_add,
                  Nat.sub_add_cancel (by omega)]
                exact hhit
              have hdiv' : ∀ t < m'', (polyCollatzIter t (polyCollatzIter 2 h)).coeff 0 ≠ 0 →
                  (polyCollatzIter t (polyCollatzIter 2 h)).divX ≠ 0 := by
                intro t ht hto
                rw [← polyCollatzIter_add] at hto ⊢
                exact hdiv (t + 2) (by omega) hto
              have hm''_odd : (polyCollatzIter m'' (polyCollatzIter 2 h)).coeff 0 ≠ 0 := by
                rwa [← polyCollatzIter_add]
              have hsub_lt : r - 2 * p < p * m'' := by
                have hmul_eq : p * (m'' + 1 + 1) = p * m'' + 2 * p := by ring
                omega
              rcases ih m'' (by omega) (polyCollatzIter 2 h) hm''_odd hdiv' (r - 2 * p) hsub_lt
                  hstep_hit with ⟨hdvd, hiter⟩
              refine ⟨?_, ?_⟩
              · rw [← Nat.sub_add_cancel (show 2 * p ≤ r by omega)]
                exact dvd_add hdvd (dvd_mul_left p 2)
              · have hdiv_eq : r / p = (r - 2 * p) / p + 2 := by
                  have h1 : (r - 2 * p) + p * 2 = r := by omega
                  conv_lhs => rw [← h1]
                  exact Nat.add_mul_div_left (r - 2 * p) 2 hp.out.pos
                rw [hdiv_eq, polyCollatzIter_add]
                exact hiter

/-- **Frobenius Exact Minimal-Period Scaling Theorem** in prime characteristic `p`:
if `f ∈ K[X]` has `f.coeff 0 ≠ 0`, `2 ≤ f.natDegree`, and exact minimal period `n > 0`,
then `expand K p f` has degree `f.natDegree * p` and **exact minimal period `p * n`**. -/
theorem polyCollatz_expand_cycle_minimal_period {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {f : Polynomial K} {n : ℕ}
    (hf_odd : f.coeff 0 ≠ 0) (hf_deg : 2 ≤ f.natDegree) (hn_pos : 0 < n)
    (hcyc : polyCollatzIter n f = f)
    (hmin : ∀ j, 0 < j → j < n → polyCollatzIter j f ≠ f) :
    (Polynomial.expand K p f).coeff 0 ≠ 0 ∧
      2 ≤ (Polynomial.expand K p f).natDegree ∧
      polyCollatzIter (p * n) (Polynomial.expand K p f) = Polynomial.expand K p f ∧
      ∀ r, 0 < r → r < p * n → polyCollatzIter r (Polynomial.expand K p f) ≠
        Polynomial.expand K p f := by
  have hexp_odd : (Polynomial.expand K p f).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_expand hp.out.pos]
    simpa using hf_odd
  have hexp_deg : 2 ≤ (Polynomial.expand K p f).natDegree := by
    rw [Polynomial.natDegree_expand]
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  have hexp_cyc : polyCollatzIter (p * n) (Polynomial.expand K p f) = Polynomial.expand K p f := by
    rw [polyCollatzIter_expand_of_end_odd p n f (by rwa [hcyc]), hcyc]
  have hdiv_nonzero : ∀ t < n, (polyCollatzIter t f).coeff 0 ≠ 0 → (polyCollatzIter t f).divX ≠ 0 := by
    intro t _ ht_odd hdiv0
    set g := polyCollatzIter t f
    have hg_eq : g = Polynomial.C (g.coeff 0) := by
      have hx := Polynomial.X_mul_divX_add g
      rw [hdiv0, mul_zero, zero_add] at hx
      exact hx.symm
    have hle : t ≤ t * n := Nat.le_mul_of_pos_right t hn_pos
    have hf_orb : f = polyCollatzIter (t * n - t) g := by
      calc f = polyCollatzIter (t * n) f := (polyCollatzIter_mul_period_field hcyc t).symm
        _ = polyCollatzIter ((t * n - t) + t) f := by rw [Nat.sub_add_cancel hle]
        _ = polyCollatzIter (t * n - t) g := polyCollatzIter_add _ _ _
    rw [hg_eq, polyCollatzIter_C_eq ht_odd] at hf_orb
    split_ifs at hf_orb
    · rw [hf_orb, natDegree_C] at hf_deg
      omega
    · have hdeg1 : (Polynomial.C (g.coeff 0) * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C (g.coeff 0) * Polynomial.X).natDegree
            ≤ (Polynomial.C (g.coeff 0)).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 := by simp
      rw [hf_orb] at hf_deg
      omega
  refine ⟨hexp_odd, hexp_deg, hexp_cyc, ?_⟩
  intro r hr0 hrlt hhit
  rcases polyCollatzIter_expand_hits_only_multiples p f hf_odd n f (by rwa [hcyc])
      hdiv_nonzero r hrlt hhit with ⟨hdvd, hback⟩
  rcases hdvd with ⟨q, rfl⟩
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have hq_lt : q < n := by
    have hp_pos := hp.out.pos
    nlinarith
  have hdiv_q : p * q / p = q := Nat.mul_div_cancel_left q hp.out.pos
  rw [hdiv_q] at hback
  exact hmin q hq_pos hq_lt hback

/-!
### Concrete `𝔽₃[X]` Non-Constant `6`-Cycles & Infinite Arbitrarily Large Cycle Family
-/

private lemma fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
attribute [local instance] fact_prime_three

/-- Base non-constant `6`-cycle polynomial in `𝔽₃[X]`: `X^2 + X + 1`. -/
noncomputable def polyCycleF3Base : Polynomial (ZMod 3) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- Infinite Frobenius family of non-constant cycles in `𝔽₃[X]`:
`f_m = X^(2 * 3^m) + X^(3^m) + 1`, of degree `2 * 3^m` and exact minimal period `6 * 3^m`. -/
noncomputable def polyCycleF3 (m : ℕ) : Polynomial (ZMod 3) :=
  Polynomial.X ^ (2 * 3 ^ m) + Polynomial.X ^ (3 ^ m) + 1

theorem polyCycleF3_zero : polyCycleF3 0 = polyCycleF3Base := by
  simp [polyCycleF3, polyCycleF3Base]

theorem polyCycleF3_succ (m : ℕ) :
    polyCycleF3 (m + 1) = Polynomial.expand (ZMod 3) 3 (polyCycleF3 m) := by
  simp only [polyCycleF3, map_add, map_pow, Polynomial.expand_X, map_one, ← pow_mul]
  congr 1
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma polyCycleF3Base_orbit_steps :
    polyCollatzStep (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 3)) =
      Polynomial.X * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
    polyCollatzStep (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)) =
      Polynomial.X * (Polynomial.X ^ 2 + 1) ∧
    polyCollatzStep (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hc0 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 3)).coeff 0 = 1 := by
      simp [coeff_X_pow]
    rw [polyCollatzStep_odd (by rw [hc0]; decide), hc0, map_one]
    have h2 : (2 : Polynomial (ZMod 3)) = 1 + 1 := by ring
    ring
  · have hc0 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)).coeff 0 = 2 := by
      simp [coeff_X_pow]
    rw [polyCollatzStep_odd (by rw [hc0]; decide), hc0]
    have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp; decide
      · simp [hn]
    have hC2 : Polynomial.C (2 : ZMod 3) = (2 : Polynomial (ZMod 3)) :=
      map_ofNat Polynomial.C 2
    rw [hC2]
    calc (Polynomial.X + 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) - (2 : Polynomial (ZMod 3))
        = Polynomial.X * (Polynomial.X ^ 2 + 1) +
            3 * (Polynomial.X ^ 2 + Polynomial.X) := by ring
      _ = Polynomial.X * (Polynomial.X ^ 2 + 1) := by rw [h3, zero_mul, add_zero]
  · have hc0 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).coeff 0 = 1 := by
      simp [coeff_X_pow]
    rw [polyCollatzStep_odd (by rw [hc0]; decide), hc0, map_one]
    ring

/-- Explicit non-constant `6`-cycle in `𝔽₃[X]` starting at `X^2 + X + 1`, with exact minimal
period `6`. -/
theorem polyCollatz_F3_six_cycle_base :
    polyCollatzIter 6 polyCycleF3Base = polyCycleF3Base ∧
      ∀ j, 0 < j → j < 6 → polyCollatzIter j polyCycleF3Base ≠ polyCycleF3Base := by
  have ⟨h1, h2, h3⟩ := polyCycleF3Base_orbit_steps
  have hi1 : polyCollatzIter 1 polyCycleF3Base =
      Polynomial.X * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) := by
    rw [polyCollatzIter_succ', polyCollatzIter_zero]; exact h1
  have hi2 : polyCollatzIter 2 polyCycleF3Base = Polynomial.X ^ 2 + 2 * Polynomial.X + 2 := by
    rw [polyCollatzIter_succ, hi1, polyCollatzStep_X_mul]
  have hi3 : polyCollatzIter 3 polyCycleF3Base = Polynomial.X * (Polynomial.X ^ 2 + 1) := by
    rw [polyCollatzIter_succ, hi2]; exact h2
  have hi4 : polyCollatzIter 4 polyCycleF3Base = Polynomial.X ^ 2 + 1 := by
    rw [polyCollatzIter_succ, hi3, polyCollatzStep_X_mul]
  have hi5 : polyCollatzIter 5 polyCycleF3Base = Polynomial.X * polyCycleF3Base := by
    rw [polyCollatzIter_succ, hi4]; exact h3
  have hi6 : polyCollatzIter 6 polyCycleF3Base = polyCycleF3Base := by
    rw [polyCollatzIter_succ, hi5, polyCollatzStep_X_mul]
  refine ⟨hi6, ?_⟩
  intro j hj0 hj6
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [hi1]; intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) heq
    simp [polyCycleF3Base, coeff_X_pow] at hc
  · rw [hi2]; intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) heq
    simp [polyCycleF3Base, coeff_X_pow] at hc
    exact absurd hc (by decide)
  · rw [hi3]; intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) heq
    simp [polyCycleF3Base, coeff_X_pow] at hc
  · rw [hi4]; intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 1) heq
    simp [polyCycleF3Base, coeff_X_pow] at hc
  · rw [hi5]; intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 0) heq
    simp [polyCycleF3Base, coeff_X_pow] at hc

/-- Explicit non-constant `6`-cycle in `𝔽₃[X]` starting at `X^2 + 2 * X + 2`, with exact minimal
period `6`. -/
theorem polyCollatz_F3_six_cycle_two :
    polyCollatzIter 6 (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)) =
        Polynomial.X ^ 2 + 2 * Polynomial.X + 2 ∧
      ∀ j, 0 < j → j < 6 →
        polyCollatzIter j (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)) ≠
          Polynomial.X ^ 2 + 2 * Polynomial.X + 2 := by
  have ⟨h1, h2, h3⟩ := polyCycleF3Base_orbit_steps
  set f2 : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 2 * Polynomial.X + 2
  have hfrom : polyCollatzIter 2 polyCycleF3Base = f2 := by
    rw [polyCollatzIter_succ', polyCollatzIter_succ', polyCollatzIter_zero]
    dsimp [polyCycleF3Base]
    rw [h1, polyCollatzStep_X_mul]
  have hback : polyCollatzIter 4 f2 = polyCycleF3Base := by
    rw [← hfrom, ← polyCollatzIter_add]
    exact polyCollatz_F3_six_cycle_base.1
  have h6 : polyCollatzIter 6 f2 = f2 := by
    rw [show (6 : ℕ) = 2 + 4 by rfl, polyCollatzIter_add, hback, hfrom]
  refine ⟨h6, ?_⟩
  intro j hj0 hj6 heq
  have heq_base : polyCollatzIter j polyCycleF3Base = polyCycleF3Base := by
    calc polyCollatzIter j polyCycleF3Base
        = polyCollatzIter j (polyCollatzIter 4 f2) := by rw [hback]
      _ = polyCollatzIter (j + 4) f2 := (polyCollatzIter_add j 4 f2).symm
      _ = polyCollatzIter (4 + j) f2 := by rw [add_comm]
      _ = polyCollatzIter 4 (polyCollatzIter j f2) := polyCollatzIter_add 4 j f2
      _ = polyCollatzIter 4 f2 := by rw [heq]
      _ = polyCycleF3Base := hback
  exact polyCollatz_F3_six_cycle_base.2 j hj0 hj6 heq_base

/-- **Infinite Family of Non-Constant Cycles in `𝔽₃[X]`**: for every `m : ℕ`,
`polyCycleF3 m = X^(2 * 3^m) + X^(3^m) + 1` has degree `2 * 3^m` and **exact minimal period
`6 * 3^m`**. -/
theorem polyCollatz_F3_infinite_cycle_family (m : ℕ) :
    (polyCycleF3 m).natDegree = 2 * 3 ^ m ∧
      polyCollatzIter (6 * 3 ^ m) (polyCycleF3 m) = polyCycleF3 m ∧
      ∀ j, 0 < j → j < 6 * 3 ^ m → polyCollatzIter j (polyCycleF3 m) ≠ polyCycleF3 m := by
  have hmain : (polyCycleF3 m).coeff 0 ≠ 0 ∧
      (polyCycleF3 m).natDegree = 2 * 3 ^ m ∧
      polyCollatzIter (6 * 3 ^ m) (polyCycleF3 m) = polyCycleF3 m ∧
      ∀ j, 0 < j → j < 6 * 3 ^ m → polyCollatzIter j (polyCycleF3 m) ≠ polyCycleF3 m := by
    induction m with
    | zero =>
      rw [polyCycleF3_zero]
      have hc0 : polyCycleF3Base.coeff 0 ≠ 0 := by
        simp [polyCycleF3Base, coeff_X_pow]
      have hdeg : polyCycleF3Base.natDegree = 2 := by
        dsimp [polyCycleF3Base]
        rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · have h1 : (Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree = 1 := by simp
          rw [h1, natDegree_X_pow]; omega
      exact ⟨hc0, hdeg, polyCollatz_F3_six_cycle_base.1, polyCollatz_F3_six_cycle_base.2⟩
    | succ m ih =>
      rcases ih with ⟨hodd, hdeg, hcyc, hmin⟩
      have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have hdeg2 : 2 ≤ (polyCycleF3 m).natDegree := by omega
      have hscaled := polyCollatz_expand_cycle_minimal_period 3 hodd hdeg2 (by omega) hcyc hmin
      rw [← polyCycleF3_succ m] at hscaled
      have hdeg_succ : (polyCycleF3 (m + 1)).natDegree = 2 * 3 ^ (m + 1) := by
        rw [polyCycleF3_succ, Polynomial.natDegree_expand, hdeg, pow_succ]
        ring
      have hper : 3 * (6 * 3 ^ m) = 6 * 3 ^ (m + 1) := by rw [pow_succ]; ring
      rw [hper] at hscaled
      exact ⟨hscaled.1, hdeg_succ, hscaled.2.2.1, hscaled.2.2.2⟩
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- The `𝔽₃[X]` cycles `polyCycleF3 m` (`m : ℕ`) are pairwise disjoint (infinitely many distinct
non-constant cycles of arbitrarily large degree and period over `𝔽₃[X]`). -/
theorem polyCollatz_F3_cycles_pairwise_disjoint {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (k : ℕ) :
    polyCollatzIter k (polyCycleF3 m₁) ≠ polyCycleF3 m₂ := by
  intro hhit
  wlog hlt : m₁ < m₂ generalizing m₁ m₂ k
  · have hgt : m₂ < m₁ := by omega
    have ⟨_, hper1, _⟩ := polyCollatz_F3_infinite_cycle_family m₁
    set P1 := 6 * 3 ^ m₁
    have hP1_pos : 0 < P1 := by positivity
    have hle : k ≤ k * P1 := Nat.le_mul_of_pos_right k hP1_pos
    have hrev : polyCollatzIter (k * P1 - k) (polyCycleF3 m₂) = polyCycleF3 m₁ := by
      calc polyCollatzIter (k * P1 - k) (polyCycleF3 m₂)
          = polyCollatzIter (k * P1 - k) (polyCollatzIter k (polyCycleF3 m₁)) := by rw [hhit]
        _ = polyCollatzIter ((k * P1 - k) + k) (polyCycleF3 m₁) := (polyCollatzIter_add _ _ _).symm
        _ = polyCollatzIter (k * P1) (polyCycleF3 m₁) := by rw [Nat.sub_add_cancel hle]
        _ = polyCycleF3 m₁ := polyCollatzIter_mul_period_field hper1 k
    exact this hne.symm (k * P1 - k) hrev hgt
  · have ⟨_, hper1, _⟩ := polyCollatz_F3_infinite_cycle_family m₁
    have ⟨_, _, hmin2⟩ := polyCollatz_F3_infinite_cycle_family m₂
    have hP1_pos : 0 < 6 * 3 ^ m₁ := by positivity
    have hP1_lt : 6 * 3 ^ m₁ < 6 * 3 ^ m₂ := by
      have hpow : 3 ^ m₁ < 3 ^ m₂ := Nat.pow_lt_pow_right (by decide) hlt
      omega
    have hper2_small : polyCollatzIter (6 * 3 ^ m₁) (polyCycleF3 m₂) = polyCycleF3 m₂ := by
      calc polyCollatzIter (6 * 3 ^ m₁) (polyCycleF3 m₂)
          = polyCollatzIter (6 * 3 ^ m₁) (polyCollatzIter k (polyCycleF3 m₁)) := by rw [hhit]
        _ = polyCollatzIter (6 * 3 ^ m₁ + k) (polyCycleF3 m₁) := (polyCollatzIter_add _ _ _).symm
        _ = polyCollatzIter (k + 6 * 3 ^ m₁) (polyCycleF3 m₁) := by rw [add_comm]
        _ = polyCollatzIter k (polyCollatzIter (6 * 3 ^ m₁) (polyCycleF3 m₁)) :=
            polyCollatzIter_add _ _ _
        _ = polyCollatzIter k (polyCycleF3 m₁) := by rw [hper1]
        _ = polyCycleF3 m₂ := hhit
    exact hmin2 (6 * 3 ^ m₁) hP1_pos hP1_lt hper2_small

end Part2GeneralFieldCollatz

/-!
## Part 3: Higher-Degree `𝔽₂[X]` Multipliers — Infinite Cycle Families & Explicit Divergence
-/

section Part3HigherDegreeF2

attribute [local instance] fact_prime_two

/-- Generalized `𝔽₂[X]` Collatz step with multiplier `g ∈ 𝔽₂[X]`:
divide by `X` if `f.coeff 0 = 0`, otherwise map `f ↦ g * f + 1`. -/
noncomputable def polyGenStepF2 (g f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  if f.coeff 0 = 0 then f.divX else g * f + 1

/-- `k`-th iterate of `polyGenStepF2 g` on `𝔽₂[X]`. -/
noncomputable def polyGenIterF2 (g : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) :
    Polynomial (ZMod 2) :=
  (polyGenStepF2 g)^[k] f

theorem polyGenStepF2_zero (g : Polynomial (ZMod 2)) : polyGenStepF2 g 0 = 0 := by
  simp [polyGenStepF2]

theorem polyGenStepF2_even {g f : Polynomial (ZMod 2)} (hf : f.coeff 0 = 0) :
    polyGenStepF2 g f = f.divX := by
  simp [polyGenStepF2, hf]

theorem polyGenStepF2_odd {g f : Polynomial (ZMod 2)} (hf : f.coeff 0 ≠ 0) :
    polyGenStepF2 g f = g * f + 1 := by
  simp [polyGenStepF2, hf]

theorem polyGenStepF2_X_mul (g h : Polynomial (ZMod 2)) :
    polyGenStepF2 g (Polynomial.X * h) = h := by
  rw [polyGenStepF2_even (by simp)]
  exact divX_X_mul h

theorem polyGenStepF2_X_add_one : polyGenStepF2 (Polynomial.X + 1) = polyCollatzStepF2 := rfl

@[simp]
theorem polyGenIterF2_zero (g f : Polynomial (ZMod 2)) : polyGenIterF2 g 0 f = f := rfl

theorem polyGenIterF2_succ (g : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyGenIterF2 g (k + 1) f = polyGenStepF2 g (polyGenIterF2 g k f) :=
  Function.iterate_succ_apply' (polyGenStepF2 g) k f

theorem polyGenIterF2_succ' (g : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyGenIterF2 g (k + 1) f = polyGenIterF2 g k (polyGenStepF2 g f) :=
  Function.iterate_succ_apply (polyGenStepF2 g) k f

theorem polyGenIterF2_add (g : Polynomial (ZMod 2)) (a b : ℕ) (f : Polynomial (ZMod 2)) :
    polyGenIterF2 g (a + b) f = polyGenIterF2 g a (polyGenIterF2 g b f) :=
  Function.iterate_add_apply (polyGenStepF2 g) a b f

theorem polyGenIterF2_X_pow_mul (g : Polynomial (ZMod 2)) (k : ℕ) (h : Polynomial (ZMod 2)) :
    polyGenIterF2 g k (Polynomial.X ^ k * h) = h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyGenIterF2_succ', pow_succ', mul_assoc, polyGenStepF2_X_mul, ih]

theorem polyGenIterF2_X_add_one (k : ℕ) (f : Polynomial (ZMod 2)) :
    polyGenIterF2 (Polynomial.X + 1) k f = polyCollatzIterF2 k f := rfl

private lemma polyGenIterF2_mul_period {g f : Polynomial (ZMod 2)} {p : ℕ}
    (hp : polyGenIterF2 g p f = f) (m : ℕ) :
    polyGenIterF2 g (m * p) f = f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, polyGenIterF2_add, hp, ih]

/-- Exact `q`-linearization identity for `polyGenStepF2 g`: whenever `g.coeff 0 = 1` and
`f.coeff 0 = 1`, `((g + X) * f' + 1) * X = g * ((g + X) * f + 1)` for `f' = polyGenIterF2 g 2 f`. -/
theorem polyGenIterF2_two_q {g f : Polynomial (ZMod 2)} (hg : g.coeff 0 = 1) (hf : f.coeff 0 = 1) :
    ((g + Polynomial.X) * polyGenIterF2 g 2 f + 1) * Polynomial.X =
      g * ((g + Polynomial.X) * f + 1) := by
  have hf_ne : f.coeff 0 ≠ 0 := by rw [hf]; exact one_ne_zero
  have hy_c0 : (g * f + 1).coeff 0 = 0 := by
    rw [coeff_add, mul_coeff_zero, hg, hf, mul_one]
    simp
    rfl
  have hf2 : polyGenIterF2 g 2 f = (g * f + 1).divX := by
    rw [polyGenIterF2_succ', polyGenIterF2_succ', polyGenIterF2_zero,
      polyGenStepF2_odd hf_ne, polyGenStepF2_even hy_c0]
  have hmul : Polynomial.X * (g * f + 1).divX = g * f + 1 := by
    have h := Polynomial.X_mul_divX_add (g * f + 1)
    rw [hy_c0, map_zero, add_zero] at h
    exact h
  have h2X : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 := zmod2_add_self _
  rw [hf2]
  calc ((g + Polynomial.X) * (g * f + 1).divX + 1) * Polynomial.X
      = (g + Polynomial.X) * (Polynomial.X * (g * f + 1).divX) + Polynomial.X := by ring
    _ = (g + Polynomial.X) * (g * f + 1) + Polynomial.X := by rw [hmul]
    _ = g * ((g + Polynomial.X) * f + 1) + (Polynomial.X + Polynomial.X) := by ring
    _ = g * ((g + Polynomial.X) * f + 1) := by rw [h2X, add_zero]

/-- Multi-step `q`-transport for `polyGenIterF2 g`: if `g.coeff 0 = 1` and
`(g + X) * f + 1 = X^m * r`, then for every `k ≤ m`:
`(g + X) * polyGenIterF2 g (2 * k) f + 1 = X^(m - k) * g^k * r`,
and every intermediate even index `2 * j` (`j < m`) has constant term `1`. -/
theorem polyGenIterF2_two_mul_q {g f r : Polynomial (ZMod 2)} {m : ℕ}
    (hg : g.coeff 0 = 1) (hq : (g + Polynomial.X) * f + 1 = Polynomial.X ^ m * r) :
    ∀ k ≤ m,
      (g + Polynomial.X) * polyGenIterF2 g (2 * k) f + 1 = Polynomial.X ^ (m - k) * g ^ k * r := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hq
  | succ k ih =>
    intro hk
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    have ihk := ih hkm
    set fk := polyGenIterF2 g (2 * k) f
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hfk_c0 : fk.coeff 0 = 1 := by
      have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) ihk
      rw [hsub, pow_succ', mul_assoc, mul_assoc, coeff_X_mul_zero] at hc0
      rw [coeff_add, mul_coeff_zero, coeff_add, hg, coeff_X_zero, add_zero, one_mul] at hc0
      simp only [AddMonoidAlgebra.coeff_one_zero] at hc0
      apply zmod2_eq_one_of_ne_zero
      intro hz
      rw [hz, zero_add] at hc0
      exact one_ne_zero hc0
    have hstep := polyGenIterF2_two_q hg hfk_c0
    have hiter_eq : polyGenIterF2 g (2 * (k + 1)) f = polyGenIterF2 g 2 fk := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, polyGenIterF2_add]
    rw [hiter_eq]
    apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    rw [hstep, ihk, hsub, pow_succ', pow_succ]
    ring

/-!
### Infinite Non-Constant Cycle Families for `g = X^2 + X + 1` and `g = X^3 + X^2 + 1`
-/

/-- Infinite family of non-constant cycles for `g = X^2 + X + 1`:
`f_r = (X + 1)^(2^r - 2)` (`r ≥ 2`), of degree `2^r - 2` and exact minimal period `3 * 2^r`. -/
noncomputable def polyGenCycleDeg2 (r : ℕ) : Polynomial (ZMod 2) :=
  (Polynomial.X + 1) ^ (2 ^ r - 2)

/-- Infinite family of non-constant cycles for `g = X^3 + X^2 + 1`:
`f_r = (X + 1)^(2^r - 3)` (`r ≥ 2`), of degree `2^r - 3` and exact minimal period `4 * 2^r`. -/
noncomputable def polyGenCycleDeg3 (r : ℕ) : Polynomial (ZMod 2) :=
  (Polynomial.X + 1) ^ (2 ^ r - 3)

private lemma poly_pow_two_pow_add_F2 (p q : Polynomial (ZMod 2)) (r : ℕ) :
    (p + q) ^ (2 ^ r) = p ^ (2 ^ r) + q ^ (2 ^ r) :=
  add_pow_char_pow p q 2 r

/-- **Infinite Cycle Family for Degree-`2` Multiplier `g = X^2 + X + 1`**:
for every `r ≥ 2`, `polyGenCycleDeg2 r = (X + 1)^(2^r - 2)` has degree `2^r - 2` and
**exact minimal period `3 * 2^r`** under `polyGenStepF2 (X^2 + X + 1)`. -/
theorem polyGenIterF2_deg2_infinite_cycles (r : ℕ) (hr : 2 ≤ r) :
    (polyGenCycleDeg2 r).natDegree = 2 ^ r - 2 ∧
      polyGenIterF2 (Polynomial.X ^ 2 + Polynomial.X + 1) (3 * 2 ^ r) (polyGenCycleDeg2 r) =
        polyGenCycleDeg2 r ∧
      ∀ j, 0 < j → j < 3 * 2 ^ r →
        polyGenIterF2 (Polynomial.X ^ 2 + Polynomial.X + 1) j (polyGenCycleDeg2 r) ≠
          polyGenCycleDeg2 r := by
  set g : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  set N : ℕ := 2 ^ r
  have hN4 : 4 ≤ N := by
    change 4 ≤ 2 ^ r
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hg_c0 : g.coeff 0 = 1 := by
    simp [g, coeff_X_pow]
  have hg_add_X : g + Polynomial.X = (Polynomial.X + 1) ^ 2 := by
    dsimp [g]
    have h2X : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 := zmod2_add_self _
    calc Polynomial.X ^ 2 + Polynomial.X + 1 + Polynomial.X
        = Polynomial.X ^ 2 + 1 + (Polynomial.X + Polynomial.X) := by ring
      _ = Polynomial.X ^ 2 + 1 := by rw [h2X, add_zero]
      _ = Polynomial.X ^ 2 + (Polynomial.X + Polynomial.X) + 1 := by rw [h2X, add_zero]
      _ = (Polynomial.X + 1) ^ 2 := by ring
  have hq0 : (g + Polynomial.X) * polyGenCycleDeg2 r + 1 = Polynomial.X ^ N * 1 := by
    rw [hg_add_X, polyGenCycleDeg2, ← pow_add, Nat.add_sub_of_le (by omega),
      X_add_one_pow_two_pow_F2, mul_one, zmod2_add_cancel_right]
  have htrans := polyGenIterF2_two_mul_q hg_c0 hq0
  have h2N : polyGenIterF2 g (2 * N) (polyGenCycleDeg2 r) =
      Polynomial.X ^ N * polyGenCycleDeg2 r := by
    have h2Nq := htrans N le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one] at h2Nq
    have hgN : g ^ N = Polynomial.X ^ (2 * N) + Polynomial.X ^ N + 1 := by
      dsimp [g, N]
      rw [poly_pow_two_pow_add_F2, poly_pow_two_pow_add_F2, one_pow, ← pow_mul]
    rw [hgN] at h2Nq
    have hmul_eq : (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg2 r) =
        (g + Polynomial.X) * (Polynomial.X ^ N * polyGenCycleDeg2 r) := by
      have h1 : (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg2 r) =
          Polynomial.X ^ (2 * N) + Polynomial.X ^ N := by
        calc (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg2 r)
            = ((g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg2 r) + 1) + 1 :=
              (zmod2_add_cancel_right _ 1).symm
          _ = (Polynomial.X ^ (2 * N) + Polynomial.X ^ N + 1) + 1 := by rw [h2Nq]
          _ = Polynomial.X ^ (2 * N) + Polynomial.X ^ N := zmod2_add_cancel_right _ 1
      have h2 : (g + Polynomial.X) * (Polynomial.X ^ N * polyGenCycleDeg2 r) =
          Polynomial.X ^ (2 * N) + Polynomial.X ^ N := by
        rw [mul_left_comm, hg_add_X, polyGenCycleDeg2, ← pow_add, Nat.add_sub_of_le (by omega),
          X_add_one_pow_two_pow_F2, mul_add, mul_one, ← pow_add, show N + N = 2 * N by omega]
      rw [h1, h2]
    have hQ_ne : g + Polynomial.X ≠ 0 := by
      rw [hg_add_X]
      exact (monic_X_add_one.pow 2).ne_zero
    exact mul_left_cancel₀ hQ_ne hmul_eq
  have hcyc : polyGenIterF2 g (3 * N) (polyGenCycleDeg2 r) = polyGenCycleDeg2 r := by
    rw [show 3 * N = N + 2 * N by omega, polyGenIterF2_add, h2N, polyGenIterF2_X_pow_mul]
  have hf_c0 : (polyGenCycleDeg2 r).coeff 0 = 1 := by
    rw [polyGenCycleDeg2, Polynomial.coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X,
      eval_one, zero_add, one_pow]
  refine ⟨natDegree_X_add_one_pow (N - 2), hcyc, ?_⟩
  intro j hj0 hjlt heq
  by_cases hlt : j < 2 * N
  · set q := j / 2
    have hq_lt : q < N := by omega
    have h2q := htrans q (by omega)
    rw [mul_one] at h2q
    by_cases hpar : j = 2 * q
    · rw [hpar] at heq
      have hq_pos : 0 < q := by omega
      rw [heq, hq0, mul_one] at h2q
      have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (N - q)) h2q
      have hcm := Polynomial.coeff_X_pow_mul (g ^ q) (N - q) 0
      rw [zero_add] at hcm
      rw [hcm] at hc
      have hgq0 : (g ^ q).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
          hg_c0, one_pow]
      rw [hgq0, coeff_X_pow] at hc
      simp [show N - q ≠ N by omega] at hc
    · have hj_eq : j = 2 * q + 1 := by omega
      have hsub : N - q = (N - q - 1) + 1 := by omega
      have h2q_c0 : (polyGenIterF2 g (2 * q) (polyGenCycleDeg2 r)).coeff 0 = 1 := by
        have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) h2q
        rw [hsub, pow_succ', mul_assoc, coeff_X_mul_zero] at hc0
        rw [coeff_add, mul_coeff_zero, coeff_add, hg_c0, coeff_X_zero, add_zero, one_mul] at hc0
        simp only [AddMonoidAlgebra.coeff_one_zero] at hc0
        apply zmod2_eq_one_of_ne_zero
        intro hz; rw [hz, zero_add] at hc0; exact one_ne_zero hc0
      rw [hj_eq, polyGenIterF2_succ, polyGenStepF2_odd (by rw [h2q_c0]; exact one_ne_zero)] at heq
      have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) heq
      rw [coeff_add, mul_coeff_zero, hg_c0, h2q_c0, mul_one, hf_c0] at hc0
      simp only [AddMonoidAlgebra.coeff_one_zero] at hc0
      exact absurd hc0 (by decide)
  · set t := j - 2 * N
    have ht_lt : t < N := by omega
    rw [show j = t + 2 * N by omega, polyGenIterF2_add, h2N,
      show Polynomial.X ^ N * polyGenCycleDeg2 r =
        Polynomial.X ^ t * (Polynomial.X ^ (N - t) * polyGenCycleDeg2 r) by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)],
      polyGenIterF2_X_pow_mul] at heq
    have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) heq
    have hsub : N - t = (N - t - 1) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc, coeff_X_mul_zero, hf_c0] at hc0
    exact one_ne_zero hc0.symm

/-- Concrete degree-`2` non-constant cycle for `g = X^2 + X + 1`: `X^2 + 1` has **exact minimal
period `12`** (distinct from the trivial `{1, X}` cycle). -/
theorem polyGenIterF2_deg2_concrete_12_cycle :
    polyGenIterF2 (Polynomial.X ^ 2 + Polynomial.X + 1) 12 (Polynomial.X ^ 2 + 1) =
        Polynomial.X ^ 2 + 1 ∧
      ∀ j, 0 < j → j < 12 →
        polyGenIterF2 (Polynomial.X ^ 2 + Polynomial.X + 1) j (Polynomial.X ^ 2 + 1) ≠
          Polynomial.X ^ 2 + 1 := by
  have h := polyGenIterF2_deg2_infinite_cycles 2 le_rfl
  have hpoly : polyGenCycleDeg2 2 = Polynomial.X ^ 2 + 1 := by
    dsimp [polyGenCycleDeg2]
    simpa using X_add_one_pow_two_pow_F2 1
  rw [hpoly] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The cycles `polyGenCycleDeg2 r` (`r ≥ 2`) for `g = X^2 + X + 1` are pairwise disjoint. -/
theorem polyGenIterF2_deg2_cycles_pairwise_disjoint {r₁ r₂ : ℕ} (h1 : 2 ≤ r₁) (h2 : 2 ≤ r₂)
    (hne : r₁ ≠ r₂) (k : ℕ) :
    polyGenIterF2 (Polynomial.X ^ 2 + Polynomial.X + 1) k (polyGenCycleDeg2 r₁) ≠
      polyGenCycleDeg2 r₂ := by
  set g : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  intro hhit
  wlog hlt : r₁ < r₂ generalizing r₁ r₂ k
  · have hgt : r₂ < r₁ := by omega
    have ⟨_, hper1, _⟩ := polyGenIterF2_deg2_infinite_cycles r₁ h1
    set P1 := 3 * 2 ^ r₁
    have hP1_pos : 0 < P1 := by positivity
    have hle : k ≤ k * P1 := Nat.le_mul_of_pos_right k hP1_pos
    have hrev : polyGenIterF2 g (k * P1 - k) (polyGenCycleDeg2 r₂) = polyGenCycleDeg2 r₁ := by
      calc polyGenIterF2 g (k * P1 - k) (polyGenCycleDeg2 r₂)
          = polyGenIterF2 g (k * P1 - k) (polyGenIterF2 g k (polyGenCycleDeg2 r₁)) := by rw [hhit]
        _ = polyGenIterF2 g ((k * P1 - k) + k) (polyGenCycleDeg2 r₁) :=
            (polyGenIterF2_add _ _ _ _).symm
        _ = polyGenIterF2 g (k * P1) (polyGenCycleDeg2 r₁) := by rw [Nat.sub_add_cancel hle]
        _ = polyGenCycleDeg2 r₁ := polyGenIterF2_mul_period hper1 k
    exact this h2 h1 hne.symm (k * P1 - k) hrev hgt
  · have ⟨_, hper1, _⟩ := polyGenIterF2_deg2_infinite_cycles r₁ h1
    have ⟨_, _, hmin2⟩ := polyGenIterF2_deg2_infinite_cycles r₂ h2
    have hP1_pos : 0 < 3 * 2 ^ r₁ := by positivity
    have hP1_lt : 3 * 2 ^ r₁ < 3 * 2 ^ r₂ := by
      have hpow : 2 ^ r₁ < 2 ^ r₂ := Nat.pow_lt_pow_right (by decide) hlt
      omega
    have hper2_small : polyGenIterF2 g (3 * 2 ^ r₁) (polyGenCycleDeg2 r₂) = polyGenCycleDeg2 r₂ := by
      calc polyGenIterF2 g (3 * 2 ^ r₁) (polyGenCycleDeg2 r₂)
          = polyGenIterF2 g (3 * 2 ^ r₁) (polyGenIterF2 g k (polyGenCycleDeg2 r₁)) := by rw [hhit]
        _ = polyGenIterF2 g (3 * 2 ^ r₁ + k) (polyGenCycleDeg2 r₁) :=
            (polyGenIterF2_add _ _ _ _).symm
        _ = polyGenIterF2 g (k + 3 * 2 ^ r₁) (polyGenCycleDeg2 r₁) := by rw [add_comm]
        _ = polyGenIterF2 g k (polyGenIterF2 g (3 * 2 ^ r₁) (polyGenCycleDeg2 r₁)) :=
            polyGenIterF2_add _ _ _ _
        _ = polyGenIterF2 g k (polyGenCycleDeg2 r₁) := by rw [hper1]
        _ = polyGenCycleDeg2 r₂ := hhit
    exact hmin2 (3 * 2 ^ r₁) hP1_pos hP1_lt hper2_small

/-- **Infinite Cycle Family for Degree-`3` Multiplier `g = X^3 + X^2 + 1`**:
for every `r ≥ 2`, `polyGenCycleDeg3 r = (X + 1)^(2^r - 3)` has degree `2^r - 3` and
**exact minimal period `4 * 2^r`** under `polyGenStepF2 (X^3 + X^2 + 1)`. -/
theorem polyGenIterF2_deg3_infinite_cycles (r : ℕ) (hr : 2 ≤ r) :
    (polyGenCycleDeg3 r).natDegree = 2 ^ r - 3 ∧
      polyGenIterF2 (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) (4 * 2 ^ r) (polyGenCycleDeg3 r) =
        polyGenCycleDeg3 r ∧
      ∀ j, 0 < j → j < 4 * 2 ^ r →
        polyGenIterF2 (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) j (polyGenCycleDeg3 r) ≠
          polyGenCycleDeg3 r := by
  set g : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  set N : ℕ := 2 ^ r
  have hN4 : 4 ≤ N := by
    change 4 ≤ 2 ^ r
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hg_c0 : g.coeff 0 = 1 := by
    simp [g, coeff_X_pow]
  have hg_add_X : g + Polynomial.X = (Polynomial.X + 1) ^ 3 := by
    dsimp [g]
    have h2X : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 := zmod2_add_self _
    have h2X2 : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) + Polynomial.X ^ 2 = 0 := zmod2_add_self _
    calc Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 + Polynomial.X
        = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 +
            (Polynomial.X ^ 2 + Polynomial.X ^ 2) + (Polynomial.X + Polynomial.X) := by
          rw [h2X2, h2X, add_zero, add_zero]; ring
      _ = (Polynomial.X + 1) ^ 3 := by ring
  have hq0 : (g + Polynomial.X) * polyGenCycleDeg3 r + 1 = Polynomial.X ^ N * 1 := by
    rw [hg_add_X, polyGenCycleDeg3, ← pow_add, Nat.add_sub_of_le (by omega),
      X_add_one_pow_two_pow_F2, mul_one, zmod2_add_cancel_right]
  have htrans := polyGenIterF2_two_mul_q hg_c0 hq0
  have h2N : polyGenIterF2 g (2 * N) (polyGenCycleDeg3 r) =
      Polynomial.X ^ (2 * N) * polyGenCycleDeg3 r := by
    have h2Nq := htrans N le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one] at h2Nq
    have hgN : g ^ N = Polynomial.X ^ (3 * N) + Polynomial.X ^ (2 * N) + 1 := by
      dsimp [g, N]
      rw [poly_pow_two_pow_add_F2, poly_pow_two_pow_add_F2, one_pow, ← pow_mul, ← pow_mul]
    rw [hgN] at h2Nq
    have hmul_eq : (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg3 r) =
        (g + Polynomial.X) * (Polynomial.X ^ (2 * N) * polyGenCycleDeg3 r) := by
      have h1 : (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg3 r) =
          Polynomial.X ^ (3 * N) + Polynomial.X ^ (2 * N) := by
        calc (g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg3 r)
            = ((g + Polynomial.X) * polyGenIterF2 g (2 * N) (polyGenCycleDeg3 r) + 1) + 1 :=
              (zmod2_add_cancel_right _ 1).symm
          _ = (Polynomial.X ^ (3 * N) + Polynomial.X ^ (2 * N) + 1) + 1 := by rw [h2Nq]
          _ = Polynomial.X ^ (3 * N) + Polynomial.X ^ (2 * N) := zmod2_add_cancel_right _ 1
      have h2 : (g + Polynomial.X) * (Polynomial.X ^ (2 * N) * polyGenCycleDeg3 r) =
          Polynomial.X ^ (3 * N) + Polynomial.X ^ (2 * N) := by
        rw [mul_left_comm, hg_add_X, polyGenCycleDeg3, ← pow_add, Nat.add_sub_of_le (by omega),
          X_add_one_pow_two_pow_F2, mul_add, mul_one, ← pow_add, show 2 * N + N = 3 * N by omega]
      rw [h1, h2]
    have hQ_ne : g + Polynomial.X ≠ 0 := by
      rw [hg_add_X]
      exact (monic_X_add_one.pow 3).ne_zero
    exact mul_left_cancel₀ hQ_ne hmul_eq
  have hcyc : polyGenIterF2 g (4 * N) (polyGenCycleDeg3 r) = polyGenCycleDeg3 r := by
    rw [show 4 * N = 2 * N + 2 * N by omega, polyGenIterF2_add, h2N, polyGenIterF2_X_pow_mul]
  have hf_c0 : (polyGenCycleDeg3 r).coeff 0 = 1 := by
    rw [polyGenCycleDeg3, Polynomial.coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X,
      eval_one, zero_add, one_pow]
  refine ⟨natDegree_X_add_one_pow (N - 3), hcyc, ?_⟩
  intro j hj0 hjlt heq
  by_cases hlt : j < 2 * N
  · set q := j / 2
    have hq_lt : q < N := by omega
    have h2q := htrans q (by omega)
    rw [mul_one] at h2q
    by_cases hpar : j = 2 * q
    · rw [hpar] at heq
      have hq_pos : 0 < q := by omega
      rw [heq, hq0, mul_one] at h2q
      have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (N - q)) h2q
      have hcm := Polynomial.coeff_X_pow_mul (g ^ q) (N - q) 0
      rw [zero_add] at hcm
      rw [hcm] at hc
      have hgq0 : (g ^ q).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
          hg_c0, one_pow]
      rw [hgq0, coeff_X_pow] at hc
      simp [show N - q ≠ N by omega] at hc
    · have hj_eq : j = 2 * q + 1 := by omega
      have hsub : N - q = (N - q - 1) + 1 := by omega
      have h2q_c0 : (polyGenIterF2 g (2 * q) (polyGenCycleDeg3 r)).coeff 0 = 1 := by
        have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) h2q
        rw [hsub, pow_succ', mul_assoc, coeff_X_mul_zero] at hc0
        rw [coeff_add, mul_coeff_zero, coeff_add, hg_c0, coeff_X_zero, add_zero, one_mul] at hc0
        simp only [AddMonoidAlgebra.coeff_one_zero] at hc0
        apply zmod2_eq_one_of_ne_zero
        intro hz; rw [hz, zero_add] at hc0; exact one_ne_zero hc0
      rw [hj_eq, polyGenIterF2_succ, polyGenStepF2_odd (by rw [h2q_c0]; exact one_ne_zero)] at heq
      have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) heq
      rw [coeff_add, mul_coeff_zero, hg_c0, h2q_c0, mul_one, hf_c0] at hc0
      simp only [AddMonoidAlgebra.coeff_one_zero] at hc0
      exact absurd hc0 (by decide)
  · set t := j - 2 * N
    have ht_lt : t < 2 * N := by omega
    rw [show j = t + 2 * N by omega, polyGenIterF2_add, h2N,
      show Polynomial.X ^ (2 * N) * polyGenCycleDeg3 r =
        Polynomial.X ^ t * (Polynomial.X ^ (2 * N - t) * polyGenCycleDeg3 r) by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)],
      polyGenIterF2_X_pow_mul] at heq
    have hc0 := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0) heq
    have hsub : 2 * N - t = (2 * N - t - 1) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc, coeff_X_mul_zero, hf_c0] at hc0
    exact one_ne_zero hc0.symm

/-- Concrete degree-`1` non-constant cycle for `g = X^3 + X^2 + 1`: `X + 1` has **exact minimal
period `16`**. -/
theorem polyGenIterF2_deg3_concrete_16_cycle :
    polyGenIterF2 (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) 16 (Polynomial.X + 1) =
        Polynomial.X + 1 ∧
      ∀ j, 0 < j → j < 16 →
        polyGenIterF2 (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) j (Polynomial.X + 1) ≠
          Polynomial.X + 1 := by
  have h := polyGenIterF2_deg3_infinite_cycles 2 le_rfl
  have hpoly : polyGenCycleDeg3 2 = Polynomial.X + 1 := by
    simp [polyGenCycleDeg3]
  rw [hpoly] at h
  exact ⟨h.2.1, h.2.2⟩

/-!
### Structural Obstruction to Periodic-Valuation Divergence & Explicit Divergence for `g = X^2 + 1`
-/

/-- **Algebraic No-Go Theorem for Periodic-Valuation Divergence in `𝔽₂[X]`**:
if `g.coeff 0 = 1`, `1 ≤ S`, and a sequence `seq : ℕ → 𝔽₂[X]` satisfies a fixed affine
block recurrence `X^S * seq (k + 1) = g^r * seq k + C` for all `k`, then `seq` MUST be
constant (`∀ k, seq k = seq 0`). Thus no orbit of `polyGenStepF2 g` can diverge via a pure
periodic valuation pattern. -/
theorem no_periodic_valuation_divergence_F2 {g C : Polynomial (ZMod 2)} {r S : ℕ}
    (hg : g.coeff 0 = 1) (hS : 1 ≤ S) (seq : ℕ → Polynomial (ZMod 2))
    (hrec : ∀ k, Polynomial.X ^ S * seq (k + 1) = g ^ r * seq k + C) :
    ∀ k, seq k = seq 0 := by
  set Q : Polynomial (ZMod 2) := g ^ r + Polynomial.X ^ S
  have hQ_c0 : Q.coeff 0 = 1 := by
    have hgr0 : (g ^ r).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
        hg, one_pow]
    have hXS0 : (Polynomial.X ^ S : Polynomial (ZMod 2)).coeff 0 = 0 := by
      simp [coeff_X_pow]
      omega
    rw [show Q = g ^ r + Polynomial.X ^ S from rfl, coeff_add, hgr0, hXS0, add_zero]
  have hQ_ne : Q ≠ 0 := by
    intro hz; rw [hz, coeff_zero] at hQ_c0; exact one_ne_zero hQ_c0.symm
  let u : ℕ → Polynomial (ZMod 2) := fun k => Q * seq k + C
  have hu_step : ∀ k, Polynomial.X ^ S * u (k + 1) = g ^ r * u k := by
    intro k
    dsimp [u]
    have hQC : Q * C + Polynomial.X ^ S * C = g ^ r * C := by
      dsimp [Q]
      calc (g ^ r + Polynomial.X ^ S) * C + Polynomial.X ^ S * C
          = g ^ r * C + (Polynomial.X ^ S * C + Polynomial.X ^ S * C) := by ring
        _ = g ^ r * C := by rw [zmod2_add_self, add_zero]
    calc Polynomial.X ^ S * (Q * seq (k + 1) + C)
        = Q * (Polynomial.X ^ S * seq (k + 1)) + Polynomial.X ^ S * C := by ring
      _ = Q * (g ^ r * seq k + C) + Polynomial.X ^ S * C := by rw [hrec k]
      _ = g ^ r * Q * seq k + (Q * C + Polynomial.X ^ S * C) := by ring
      _ = g ^ r * Q * seq k + g ^ r * C := by rw [hQC]
      _ = g ^ r * (Q * seq k + C) := by ring
  have hu_pow : ∀ k, Polynomial.X ^ (k * S) * u k = g ^ (k * r) * u 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Polynomial.X ^ ((k + 1) * S) * u (k + 1)
          = Polynomial.X ^ (k * S) * (Polynomial.X ^ S * u (k + 1)) := by
            rw [Nat.succ_mul, pow_add, mul_assoc]
        _ = Polynomial.X ^ (k * S) * (g ^ r * u k) := by rw [hu_step k]
        _ = g ^ r * (Polynomial.X ^ (k * S) * u k) := by ring
        _ = g ^ r * (g ^ (k * r) * u 0) := by rw [ih]
        _ = g ^ ((k + 1) * r) * u 0 := by rw [Nat.succ_mul, pow_add]; ring
  have hu0 : u 0 = 0 := by
    by_contra hne
    set t := (u 0).natTrailingDegree
    set k := t + 1
    have ht_lt : t < k * S := by
      have : k ≤ k * S := Nat.le_mul_of_pos_right k hS
      omega
    have hdvd : Polynomial.X ^ t ∣ u 0 := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact coeff_eq_zero_of_lt_natTrailingDegree hd
    rcases hdvd with ⟨w, hw⟩
    have hw0 : w.coeff 0 ≠ 0 := by
      intro hc
      have ht_ne : (u 0).coeff t ≠ 0 := coeff_natTrailingDegree_eq_zero.not.mpr hne
      rw [hw] at ht_ne
      have hcm := Polynomial.coeff_X_pow_mul w t 0
      rw [zero_add] at hcm
      rw [hcm] at ht_ne
      exact ht_ne hc
    have hcoeff := congrArg (fun P : Polynomial (ZMod 2) => P.coeff t) (hu_pow k)
    have hlhs : (Polynomial.X ^ (k * S) * u k).coeff t = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ k * S ≤ t by omega]
    have hrhs : (g ^ (k * r) * u 0).coeff t = w.coeff 0 := by
      rw [hw, ← mul_assoc, mul_comm (g ^ (k * r)) (Polynomial.X ^ t), mul_assoc]
      have hcm := Polynomial.coeff_X_pow_mul (g ^ (k * r) * w) t 0
      rw [zero_add] at hcm
      rw [hcm, mul_coeff_zero]
      have hgk : (g ^ (k * r)).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
          hg, one_pow]
      rw [hgk, one_mul]
    rw [hlhs, hrhs] at hcoeff
    exact hw0 hcoeff.symm
  have huk : ∀ k, u k = 0 := by
    intro k
    have hmul := hu_pow k
    rw [hu0, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  intro k
  have heq : Q * seq k = Q * seq 0 := by
    have hk0 : Q * seq k + C = 0 := huk k
    have h00 : Q * seq 0 + C = 0 := hu0
    calc Q * seq k = (Q * seq k + C) + C := (zmod2_add_cancel_right _ C).symm
      _ = C := by rw [hk0, zero_add]
      _ = (Q * seq 0 + C) + C := by rw [h00, zero_add]
      _ = Q * seq 0 := zmod2_add_cancel_right _ C
  exact mul_left_cancel₀ hQ_ne heq

/-- State A of the exact `expand 2` invariant family for the minimal degree-`2` multiplier
`g = X^2 + 1`: `polyDivStateA h = 1 + X * (X^3 + 1) * h(X^2)`. -/
noncomputable def polyDivStateA (h : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  1 + Polynomial.X * (Polynomial.X ^ 3 + 1) * Polynomial.expand (ZMod 2) 2 h

/-- State B of the exact `expand 2` invariant family for `g = X^2 + 1`:
`polyDivStateB a = X + (X^3 + 1) * a(X^2)`. -/
noncomputable def polyDivStateB (a : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  Polynomial.X + (Polynomial.X ^ 3 + 1) * Polynomial.expand (ZMod 2) 2 a

theorem polyDivStateA_one : polyDivStateA 1 = Polynomial.X ^ 4 + Polynomial.X + 1 := by
  simp only [polyDivStateA, map_one, mul_one]
  ring

theorem polyDivStateA_natDegree {h : Polynomial (ZMod 2)} (hh : h ≠ 0) :
    (polyDivStateA h).natDegree = 2 * h.natDegree + 4 := by
  have hX3 : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 3
    · rw [natDegree_one, natDegree_X_pow]; omega
  have hX3_ne : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro hz; rw [hz, natDegree_zero] at hX3; omega
  have hexp_ne : Polynomial.expand (ZMod 2) 2 h ≠ 0 := by
    intro hz
    have h0 : Polynomial.expand (ZMod 2) 2 (0 : Polynomial (ZMod 2)) = 0 := map_zero _
    exact hh (Polynomial.expand_injective (by decide : 0 < 2) (hz.trans h0.symm))
  have hmul1_ne : Polynomial.X * (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero hX3_ne
  have hdeg_prod : (Polynomial.X * (Polynomial.X ^ 3 + 1) *
      Polynomial.expand (ZMod 2) 2 h).natDegree = 2 * h.natDegree + 4 := by
    rw [Polynomial.natDegree_mul hmul1_ne hexp_ne,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hX3_ne,
      natDegree_X, hX3, Polynomial.natDegree_expand]
    omega
  rw [polyDivStateA, add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · exact hdeg_prod
  · rw [natDegree_one, hdeg_prod]; omega

/-- State A (even `h`): `3` steps of `polyGenStepF2 (X^2 + 1)` preserve State A, preserve
`natDegree`, and map `h ↦ (X + 1) * h.divX` (strictly reducing `natTrailingDegree` by `1`). -/
theorem polyGenIterF2_divStateA_even {h : Polynomial (ZMod 2)} (he : h.coeff 0 = 0) :
    polyGenIterF2 (Polynomial.X ^ 2 + 1) 3 (polyDivStateA h) =
      polyDivStateA ((Polynomial.X + 1) * h.divX) := by
  have hodd : (polyDivStateA h).coeff 0 ≠ 0 := by
    rw [polyDivStateA, mul_assoc]
    simp
  have hsplit : h = Polynomial.X * h.divX := by
    have hx := Polynomial.X_mul_divX_add h
    rw [he, map_zero, add_zero] at hx
    exact hx.symm
  have hexp_h : Polynomial.expand (ZMod 2) 2 h =
      Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 2 h.divX := by
    conv_lhs => rw [hsplit]
    rw [map_mul, Polynomial.expand_X]
  have hexp_next : Polynomial.expand (ZMod 2) 2 ((Polynomial.X + 1) * h.divX) =
      (Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h.divX := by
    rw [map_mul, map_add, Polynomial.expand_X, map_one]
  have h2one : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_add_self 1
  have hfactor : (Polynomial.X ^ 2 + 1) * polyDivStateA h + 1 =
      Polynomial.X ^ 2 * polyDivStateA ((Polynomial.X + 1) * h.divX) := by
    rw [polyDivStateA, polyDivStateA, hexp_h, hexp_next]
    calc (Polynomial.X ^ 2 + 1) *
          (1 + Polynomial.X * (Polynomial.X ^ 3 + 1) *
            (Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 2 h.divX)) + 1
        = Polynomial.X ^ 2 *
            (1 + Polynomial.X * (Polynomial.X ^ 3 + 1) *
              ((Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h.divX)) + (1 + 1) := by ring
      _ = Polynomial.X ^ 2 *
            (1 + Polynomial.X * (Polynomial.X ^ 3 + 1) *
              ((Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h.divX)) := by
          rw [h2one, add_zero]
  rw [polyGenIterF2_succ', polyGenStepF2_odd hodd, hfactor, polyGenIterF2_X_pow_mul]

/-- State A (odd `h`): `2` steps of `polyGenStepF2 (X^2 + 1)` transition to State B with
`a = (X + 1) * h` (increasing `natDegree` by `1`). -/
theorem polyGenIterF2_divStateA_odd {h : Polynomial (ZMod 2)} (ho : h.coeff 0 = 1) :
    polyGenIterF2 (Polynomial.X ^ 2 + 1) 2 (polyDivStateA h) =
      polyDivStateB ((Polynomial.X + 1) * h) := by
  have _ := ho
  have hodd : (polyDivStateA h).coeff 0 ≠ 0 := by
    rw [polyDivStateA, mul_assoc]
    simp
  have hexp_next : Polynomial.expand (ZMod 2) 2 ((Polynomial.X + 1) * h) =
      (Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h := by
    rw [map_mul, map_add, Polynomial.expand_X, map_one]
  have h2one : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_add_self 1
  have hfactor : (Polynomial.X ^ 2 + 1) * polyDivStateA h + 1 =
      Polynomial.X * polyDivStateB ((Polynomial.X + 1) * h) := by
    rw [polyDivStateA, polyDivStateB, hexp_next]
    calc (Polynomial.X ^ 2 + 1) *
          (1 + Polynomial.X * (Polynomial.X ^ 3 + 1) * Polynomial.expand (ZMod 2) 2 h) + 1
        = Polynomial.X *
            (Polynomial.X + (Polynomial.X ^ 3 + 1) *
              ((Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h)) + (1 + 1) := by ring
      _ = Polynomial.X *
            (Polynomial.X + (Polynomial.X ^ 3 + 1) *
              ((Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 h)) := by
          rw [h2one, add_zero]
  rw [polyGenIterF2_succ', polyGenIterF2_succ', polyGenIterF2_zero,
    polyGenStepF2_odd hodd, hfactor, polyGenStepF2_X_mul]

/-- State B (odd `a`): `2` steps of `polyGenStepF2 (X^2 + 1)` return to State A with
`h' = ((X + 1) * a + 1).divX` (preserving `natDegree` whenever `1 ≤ a.natDegree`). -/
theorem polyGenIterF2_divStateB {a : Polynomial (ZMod 2)} (ha : a.coeff 0 = 1) :
    polyGenIterF2 (Polynomial.X ^ 2 + 1) 2 (polyDivStateB a) =
      polyDivStateA (((Polynomial.X + 1) * a + 1).divX) := by
  have ha_exp0 : (Polynomial.expand (ZMod 2) 2 a).coeff 0 = 1 := by
    rw [Polynomial.coeff_expand (by decide : 0 < 2)]
    simpa using ha
  have hodd : (polyDivStateB a).coeff 0 ≠ 0 := by
    rw [polyDivStateB, coeff_add, coeff_X_zero, zero_add, mul_coeff_zero, ha_exp0, mul_one]
    simp [coeff_X_pow]
  have hq_c0 : ((Polynomial.X + 1) * a + 1).coeff 0 = 0 := by
    rw [coeff_add, mul_coeff_zero, coeff_add, coeff_X_zero]
    simp [ha]
    rfl
  set H : Polynomial (ZMod 2) := ((Polynomial.X + 1) * a + 1).divX
  have hq_split : (Polynomial.X + 1) * a + 1 = Polynomial.X * H := by
    have hx := Polynomial.X_mul_divX_add ((Polynomial.X + 1) * a + 1)
    rw [hq_c0, map_zero, add_zero] at hx
    exact hx.symm
  have hexp_q : (Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 a + 1 =
      Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 2 H := by
    have h1 := congrArg (Polynomial.expand (ZMod 2) 2) hq_split
    simp only [map_add, map_mul, Polynomial.expand_X, map_one] at h1
    exact h1
  have hfactor : (Polynomial.X ^ 2 + 1) * polyDivStateB a + 1 =
      Polynomial.X * polyDivStateA H := by
    rw [polyDivStateB, polyDivStateA]
    calc (Polynomial.X ^ 2 + 1) *
          (Polynomial.X + (Polynomial.X ^ 3 + 1) * Polynomial.expand (ZMod 2) 2 a) + 1
        = Polynomial.X + (Polynomial.X ^ 3 + 1) *
            ((Polynomial.X ^ 2 + 1) * Polynomial.expand (ZMod 2) 2 a + 1) := by ring
      _ = Polynomial.X + (Polynomial.X ^ 3 + 1) *
            (Polynomial.X ^ 2 * Polynomial.expand (ZMod 2) 2 H) := by rw [hexp_q]
      _ = Polynomial.X * (1 + Polynomial.X * (Polynomial.X ^ 3 + 1) *
            Polynomial.expand (ZMod 2) 2 H) := by ring
  rw [polyGenIterF2_succ', polyGenIterF2_succ', polyGenIterF2_zero,
    polyGenStepF2_odd hodd, hfactor, polyGenStepF2_X_mul]

/-- Every nonzero `h ∈ 𝔽₂[X]` advances `polyDivStateA h` in finitely many steps to
`polyDivStateA h'` with `h' ≠ 0` and `h'.natDegree = h.natDegree + 1`. -/
theorem polyGenIterF2_divStateA_inc (h : Polynomial (ZMod 2)) (hh : h ≠ 0) :
    ∃ k : ℕ, ∃ h' : Polynomial (ZMod 2),
      h' ≠ 0 ∧ h'.natDegree = h.natDegree + 1 ∧
        polyGenIterF2 (Polynomial.X ^ 2 + 1) k (polyDivStateA h) = polyDivStateA h' := by
  suffices hmain : ∀ t : ℕ, ∀ h : Polynomial (ZMod 2), h ≠ 0 → h.natTrailingDegree = t →
      ∃ k : ℕ, ∃ h' : Polynomial (ZMod 2),
        h' ≠ 0 ∧ h'.natDegree = h.natDegree + 1 ∧
          polyGenIterF2 (Polynomial.X ^ 2 + 1) k (polyDivStateA h) = polyDivStateA h' from
    hmain h.natTrailingDegree h hh rfl
  intro t
  induction t with
  | zero =>
    intro h hh ht0
    have hc0 : h.coeff 0 = 1 := by
      apply zmod2_eq_one_of_ne_zero
      have hne : h.coeff h.natTrailingDegree ≠ 0 := coeff_natTrailingDegree_eq_zero.not.mpr hh
      rwa [ht0] at hne
    set a : Polynomial (ZMod 2) := (Polynomial.X + 1) * h
    have ha_c0 : a.coeff 0 = 1 := by
      dsimp [a]
      rw [mul_coeff_zero, coeff_add, coeff_X_zero]
      simp [hc0]
    have ha_ne : a ≠ 0 := mul_ne_zero monic_X_add_one.ne_zero hh
    have ha_deg : a.natDegree = h.natDegree + 1 := by
      dsimp [a]
      have hX1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
      rw [Polynomial.natDegree_mul monic_X_add_one.ne_zero hh, hX1]
      omega
    set q : Polynomial (ZMod 2) := (Polynomial.X + 1) * a + 1
    have hq_c0 : q.coeff 0 = 0 := by
      show ((Polynomial.X + 1) * a + 1).coeff 0 = 0
      rw [coeff_add, mul_coeff_zero, coeff_add, coeff_X_zero]
      simp [ha_c0]
      rfl
    have hprod_deg : ((Polynomial.X + 1) * a).natDegree = h.natDegree + 2 := by
      have hX1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
      rw [Polynomial.natDegree_mul monic_X_add_one.ne_zero ha_ne, hX1, ha_deg]
      omega
    have hq_deg : q.natDegree = h.natDegree + 2 := by
      dsimp [q]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact hprod_deg
      · rw [natDegree_one, hprod_deg]; omega
    have hq_ne : q ≠ 0 := by
      intro hz; rw [hz, natDegree_zero] at hq_deg; omega
    have ⟨h'_ne, h'_deg⟩ := natDegree_divX_of_coeff_zero_eq_zero hq_ne hq_c0
    refine ⟨4, q.divX, h'_ne, by omega, ?_⟩
    rw [show (4 : ℕ) = 2 + 2 by rfl, polyGenIterF2_add,
      polyGenIterF2_divStateA_odd hc0, polyGenIterF2_divStateB ha_c0]
  | succ t ih =>
    intro h hh ht
    have hc0 : h.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    have ⟨hdiv_ne, hdiv_deg⟩ := natDegree_divX_of_coeff_zero_eq_zero hh hc0
    have hsplit : Polynomial.X * h.divX = h := by
      have hx := Polynomial.X_mul_divX_add h
      rw [hc0, map_zero, add_zero] at hx
      exact hx
    have hdiv_trail : h.divX.natTrailingDegree = t := by
      have hmul_t := Polynomial.natTrailingDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hdiv_ne
      rw [hsplit, ht, natTrailingDegree_X] at hmul_t
      omega
    set h₁ : Polynomial (ZMod 2) := (Polynomial.X + 1) * h.divX
    have h₁_ne : h₁ ≠ 0 := mul_ne_zero monic_X_add_one.ne_zero hdiv_ne
    have h₁_deg : h₁.natDegree = h.natDegree := by
      dsimp [h₁]
      have hX1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by simp
      rw [Polynomial.natDegree_mul monic_X_add_one.ne_zero hdiv_ne, hX1]
      omega
    have hX1_trail : (Polynomial.X + 1 : Polynomial (ZMod 2)).natTrailingDegree = 0 := by
      apply Polynomial.natTrailingDegree_eq_zero.mpr
      right
      simp
    have h₁_trail : h₁.natTrailingDegree = t := by
      dsimp [h₁]
      rw [Polynomial.natTrailingDegree_mul monic_X_add_one.ne_zero hdiv_ne, hX1_trail,
        zero_add, hdiv_trail]
    rcases ih h₁ h₁_ne h₁_trail with ⟨k, h', h'_ne, h'_deg, hstep⟩
    refine ⟨k + 3, h', h'_ne, by omega, ?_⟩
    rw [polyGenIterF2_add, polyGenIterF2_divStateA_even hc0, hstep]

/-- **Infinite Family of Provably Divergent Orbits for `g = X^2 + 1`**:
for EVERY nonzero `h ∈ 𝔽₂[X]`, the orbit of `polyDivStateA h` under `polyGenStepF2 (X^2 + 1)`
has unbounded `natDegree`. -/
theorem polyGenIterF2_divStateA_diverges (h : Polynomial (ZMod 2)) (hh : h ≠ 0) :
    ∀ M : ℕ, ∃ k : ℕ,
      M < (polyGenIterF2 (Polynomial.X ^ 2 + 1) k (polyDivStateA h)).natDegree := by
  have hreach : ∀ n : ℕ, ∃ k : ℕ, ∃ h' : Polynomial (ZMod 2),
      h' ≠ 0 ∧ h'.natDegree = h.natDegree + n ∧
        polyGenIterF2 (Polynomial.X ^ 2 + 1) k (polyDivStateA h) = polyDivStateA h' := by
    intro n
    induction n with
    | zero => exact ⟨0, h, hh, by omega, rfl⟩
    | succ n ih =>
      rcases ih with ⟨k₁, h₁, h₁_ne, h₁_deg, hk₁⟩
      rcases polyGenIterF2_divStateA_inc h₁ h₁_ne with ⟨k₂, h₂, h₂_ne, h₂_deg, hk₂⟩
      refine ⟨k₂ + k₁, h₂, h₂_ne, by omega, ?_⟩
      rw [polyGenIterF2_add, hk₁, hk₂]
  intro M
  rcases hreach M with ⟨k, h', h'_ne, h'_deg, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, polyDivStateA_natDegree h'_ne, h'_deg]
  omega

/-- **Headline Explicit Provably Divergent Orbit in `𝔽₂[X]` for Minimal Degree-`2` Multiplier**:
for `g = X^2 + 1` (`deg g = 2`, `g.coeff 0 = 1`) and `f₀ = X^4 + X + 1`, the orbit of `f₀`
under `polyGenStepF2 g` diverges to arbitrarily large polynomial degree. -/
theorem polyGenIterF2_explicit_divergent_orbit :
    ∀ M : ℕ, ∃ k : ℕ,
      M < (polyGenIterF2 (Polynomial.X ^ 2 + 1) k (Polynomial.X ^ 4 + Polynomial.X + 1)).natDegree := by
  rw [← polyDivStateA_one]
  exact polyGenIterF2_divStateA_diverges 1 one_ne_zero

/-- Bundled sharp degree-`2` divergence theorem over `𝔽₂[X]`: there exist `g, f₀ ∈ 𝔽₂[X]` with
`g.natDegree = 2` and `g.coeff 0 = 1` whose `polyGenIterF2 g` orbit has unbounded degree. -/
theorem exists_deg2_divergent_orbit_F2 :
    ∃ g f₀ : Polynomial (ZMod 2),
      g.natDegree = 2 ∧ g.coeff 0 = 1 ∧
        ∀ M : ℕ, ∃ k : ℕ, M < (polyGenIterF2 g k f₀).natDegree := by
  refine ⟨Polynomial.X ^ 2 + 1, Polynomial.X ^ 4 + Polynomial.X + 1, ?_, ?_,
    polyGenIterF2_explicit_divergent_orbit⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_one, natDegree_X_pow]; omega
  · simp [coeff_X_pow]

/-- The explicit divergent orbit of `f₀ = X^4 + X + 1` under `polyGenStepF2 (X^2 + 1)` is never
eventually periodic (and in particular never reaches `1` or any cycle). -/
theorem polyGenIterF2_explicit_divergent_not_eventually_periodic :
    ¬ ∃ m p : ℕ, 0 < p ∧
      polyGenIterF2 (Polynomial.X ^ 2 + 1) (m + p) (Polynomial.X ^ 4 + Polynomial.X + 1) =
        polyGenIterF2 (Polynomial.X ^ 2 + 1) m (Polynomial.X ^ 4 + Polynomial.X + 1) := by
  rintro ⟨m, p, hp, hper⟩
  set g : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
  set f₀ : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
  have hshift : ∀ t : ℕ, polyGenIterF2 g (t + m) f₀ = polyGenIterF2 g (t % p + m) f₀ := by
    intro t
    have hmod : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
    have hmul_per : ∀ q : ℕ, polyGenIterF2 g (q * p + m) f₀ = polyGenIterF2 g m f₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        calc polyGenIterF2 g ((q + 1) * p + m) f₀
            = polyGenIterF2 g (q * p + (m + p)) f₀ := by congr 1; ring
          _ = polyGenIterF2 g (q * p) (polyGenIterF2 g (m + p) f₀) := polyGenIterF2_add _ _ _ _
          _ = polyGenIterF2 g (q * p) (polyGenIterF2 g m f₀) := by rw [hper]
          _ = polyGenIterF2 g (q * p + m) f₀ := (polyGenIterF2_add _ _ _ _).symm
          _ = polyGenIterF2 g m f₀ := ih
    calc polyGenIterF2 g (t + m) f₀
        = polyGenIterF2 g (t % p + ((t / p) * p + m)) f₀ := by
          congr 1
          rw [mul_comm (t / p) p]
          omega
      _ = polyGenIterF2 g (t % p) (polyGenIterF2 g ((t / p) * p + m) f₀) :=
          polyGenIterF2_add _ _ _ _
      _ = polyGenIterF2 g (t % p) (polyGenIterF2 g m f₀) := by rw [hmul_per (t / p)]
      _ = polyGenIterF2 g (t % p + m) f₀ := (polyGenIterF2_add _ _ _ _).symm
  let B := ((Finset.range (m + p)).image (fun i => (polyGenIterF2 g i f₀).natDegree)).sup id
  have hbound : ∀ k : ℕ, (polyGenIterF2 g k f₀).natDegree ≤ B := by
    intro k
    by_cases hk : k < m + p
    · exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    · set t := k - m
      have hkt : k = t + m := by omega
      rw [hkt, hshift t]
      have hlt : t % p + m < m + p := by
        have := Nat.mod_lt t hp
        omega
      exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨t % p + m, Finset.mem_range.mpr hlt, rfl⟩)
  rcases polyGenIterF2_explicit_divergent_orbit B with ⟨k, hk⟩
  exact absurd (hbound k) (not_le.mpr hk)

end Part3HigherDegreeF2
