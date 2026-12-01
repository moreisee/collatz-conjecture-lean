module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Collatz.QuadraticIntegerCollatz
public import Collatz.EuclideanImaginaryQuadraticCollatz
public import Collatz.FifthEuclideanSplitComplexAndPrimeFieldCollatz
public import Collatz.QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC

/-!
# Complete Stark–Heegner Class-Number-1 Lattice & Prime-Splitting Collatz Duality

This standalone module unifies ALL NINE class-number-`1` imaginary quadratic fields (`d ∈ {1, 2}`
plus the complete seven-member odd half-integer Stark–Heegner lattice `O_{-d} = ℤ[(1 + √-d)/2]` for
`d ∈ {3, 7, 11, 19, 43, 67, 163}`), classifying how rational primes `2` and `3` split, ramify, or
remain inert and determining the resulting Collatz dynamics on strictly standard Lean foundations:

1. **§1. Universal Odd Stark–Heegner Arithmetic & Exact `mod 2` / `mod 3` Splitting Laws**:
   - Universal ring multiplication `heegMul d` (`w² = w - (1 + d)/4`) and field norm
     `heegNorm d x y := x² + x y + ((1 + d)/4) y²` (`d % 4 = 3`), with exact norm multiplicativity,
     exact quadratic Cauchy–Schwarz identity, and universal non-integer lower bound `(1 + d)/4 ≤ N(x, y)`
     whenever `y ≠ 0`.
   - **Exact `mod 2` Splitting Dichotomy (`↔`)**: `2` stays **inert** (`2 ∣ N(x, y) → 2 ∣ x ∧ 2 ∣ y`,
     `4 ∣ N(x, y)`, `𝔽_4` quotient) iff **`d ≡ 3 (mod 8)`** (`d ∈ {3, 11, 19, 43, 67, 163}`), vs
     **split** iff **`d ≡ 7 (mod 8)`** (`d = 7`, norm-`2` primes `w` and `1 - w`).
   - **Exact `mod 3` Splitting Trichotomy (`↔`)**: `3` stays **inert** (`3 ∣ N(x, y) → 3 ∣ x ∧ 3 ∣ y`,
     `9 ∣ N(x, y)`, `𝔽_9` quotient) iff **`d ≡ 1 (mod 3)`** (`d ∈ {7, 19, 43, 67, 163}`), **splits**
     when `d ≡ 2 (mod 3)` (`d = 11`: `(3) = (w)(1 - w)`), and **ramifies** when `3 ∣ d` (`d = 3`:
     `(2w - 1)² = -3`).

2. **§2. Per-Ring Collatz Dynamics Across `d = 163`, `d = 11`, `d = 7`, and `d = 3`**:
   - **`d = 163` (`w² - w + 41 = 0`, Euler Prime-Generating Floor `41`)**: proves `heegNorm 163 x 1 =
     x² + x + 41 ≥ 41`, NO non-integer element has norm `< 41`, and NO rational prime `p < 41` is
     represented; establishes global `mod 2` unit contraction for `N ≥ 42` (`17`-point `ball41`:
     `u = -1 → {0}` uniquely in `≤ N(z) + 4` steps, `u = +1 → {0, -1, -w, w - 1}` in `≤ N(z) + 3`
     steps) vs supercritical `u = w` (`N(w) = 41 > 4`) universal non-dividing growth & `60`-step
     escape (`N > 3 × 10^{36}`), plus certified `2`/`5`-cycles (`u = 3`) and `3`/`16`/`19`-cycles (`u = -3`).
   - **`d = 11` (`w² - w + 3 = 0`)**: proves `d = 11` is the UNIQUE odd Stark–Heegner ring with inert
     `2` + split `3`, and the FINAL inert-`2` Heegner field possessing non-integer elements `< 4`
     (`3 < 4`, enabling the `4` norm-`3` global `mod 2` champions, vs `{19, 43, 67, 163}` having
     `min_non_ℤ ≥ 5 > 4` and inert `3` threshold `11 < nCritUniformMod3 < 13`).
   - **`d = 3` (`ℤ[ω]` `C_6` unit symmetry) & `d = 7` (`ℤ[(1+√-7)/2]` split-`2` conjugate duality)**:
     proves exact `C_6` unit closure & ring isomorphism `O_{-3} ≃ EisenInt`, and proves split-`2`
     conjugate reduction `z7StepConj` (`π' = 1 - w`) alongside `z7Step` (`π = w`), bridging to
     global unit convergence and exact `N = 4` zero-drift `126`/`52`/`226`-cycles.

3. **§3. Master Stark–Heegner Complete Lattice Capstone (`stark_heegner_complete_lattice_and_prime_splitting_master`)**.
-/

@[expose] public section

namespace StarkHeegnerCompleteLatticeAndPrimeSplittingDuality

/-!
## §1. Universal Odd Stark–Heegner Arithmetic (`O_{-d} = ℤ[(1 + √-d)/2]`) & `mod 2, 3` Splitting Laws
-/

section StarkHeegnerSplitting

/-- Addition in the universal half-integer quadratic order `ℤ[(1 + √-d)/2]` (`d % 4 = 3`). -/
def heegAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)

/-- Exact multiplication in `ℤ[(1 + √-d)/2]` (`w² = w - (1 + d)/4`). -/
def heegMul (d : ℤ) (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - ((1 + d) / 4) * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)

/-- Algebraic norm `N(x + y w) = x² + x y + ((1 + d)/4) y²` on `ℤ[(1 + √-d)/2]`. -/
def heegNorm (d x y : ℤ) : ℤ :=
  x ^ 2 + x * y + ((1 + d) / 4) * y ^ 2

/-- The complete seven-member list of odd Stark–Heegner discriminants (`h(-d) = 1`). -/
def oddHeegnerDiscs : List ℤ := [3, 7, 11, 19, 43, 67, 163]

/-- Exact quadratic identity `4 N(x, y) = (2 x + y)² + d y²` whenever `d % 4 = 3`. -/
theorem four_mul_heegNorm {d : ℤ} (hd : d % 4 = 3) (x y : ℤ) :
    4 * heegNorm d x y = (2 * x + y) ^ 2 + d * y ^ 2 := by
  have hk : 4 * ((1 + d) / 4) = 1 + d := by omega
  unfold heegNorm
  nlinarith [hk]

/-- `heegNorm d x y ≥ 0` for all `0 ≤ d` with `d % 4 = 3`. -/
theorem heegNorm_nonneg {d : ℤ} (hd0 : 0 ≤ d) (hd : d % 4 = 3) (x y : ℤ) :
    0 ≤ heegNorm d x y := by
  have h4 := four_mul_heegNorm hd x y
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

/-- `heegNorm d x y = 0 ↔ x = 0 ∧ y = 0` for all `0 < d` with `d % 4 = 3`. -/
theorem heegNorm_eq_zero_iff {d : ℤ} (hd0 : 0 < d) (hd : d % 4 = 3) (x y : ℤ) :
    heegNorm d x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h4 := four_mul_heegNorm hd x y
    rw [h] at h4
    have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    subst hy0
    have hx0 : x = 0 := by nlinarith [sq_nonneg x]
    exact ⟨hx0, rfl⟩
  · rintro ⟨rfl, rfl⟩
    unfold heegNorm
    ring

/-- Universal norm multiplicativity `N(z * w) = N(z) * N(w)` for `heegMul d`. -/
theorem heegNorm_mul (d : ℤ) (z w : ℤ × ℤ) :
    heegNorm d (heegMul d z w).1 (heegMul d z w).2 =
      heegNorm d z.1 z.2 * heegNorm d w.1 w.2 := by
  unfold heegNorm heegMul
  dsimp only
  ring

/-- Universal quadratic Cauchy–Schwarz identity for `heegNorm d` (`d % 4 = 3`):
`4 N(z) N(w) - (N(z + w) - N(z) - N(w))² = d (z₁ w₂ - z₂ w₁)²`. -/
theorem heegNorm_cauchy_schwarz {d : ℤ} (hd : d % 4 = 3) (z w : ℤ × ℤ) :
    4 * heegNorm d z.1 z.2 * heegNorm d w.1 w.2 -
      (heegNorm d (z.1 + w.1) (z.2 + w.2) - heegNorm d z.1 z.2 - heegNorm d w.1 w.2) ^ 2 =
      d * (z.1 * w.2 - z.2 * w.1) ^ 2 := by
  unfold heegNorm
  set K := (1 + d) / 4
  have hdk : d = 4 * K - 1 := by omega
  conv_rhs => rw [hdk]
  ring

/-- **Universal Non-Integer Minimum Norm Floor**:
for EVERY `0 < d` (`d % 4 = 3`) and ANY element `(x, y)` outside `ℤ` (`y ≠ 0`),
`(1 + d) / 4 ≤ heegNorm d x y`. -/
theorem heegNorm_non_int_ge {d x y : ℤ} (hd0 : 0 < d) (hd : d % 4 = 3) (hy : y ≠ 0) :
    (1 + d) / 4 ≤ heegNorm d x y := by
  have hy1 : 1 ≤ y ^ 2 := by
    have hyn : y ≤ -1 ∨ 1 ≤ y := by omega
    rcases hyn with h | h <;> nlinarith
  have h4 := four_mul_heegNorm hd x y
  have hge : d ≤ 4 * heegNorm d x y := by nlinarith [sq_nonneg (2 * x + y)]
  omega

/-- Halving an even element divides `heegNorm d` by `4 = N(2)`. -/
theorem four_mul_heegNorm_div2 (d : ℤ) {x y : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 0) :
    4 * heegNorm d (x / 2) (y / 2) = heegNorm d x y := by
  have h1 : 2 * (x / 2) = x := by omega
  have h2 : 2 * (y / 2) = y := by omega
  unfold heegNorm
  calc
    4 * ((x / 2) ^ 2 + (x / 2) * (y / 2) + ((1 + d) / 4) * (y / 2) ^ 2)
        = (2 * (x / 2)) ^ 2 + (2 * (x / 2)) * (2 * (y / 2)) +
          ((1 + d) / 4) * (2 * (y / 2)) ^ 2 := by ring
    _ = x ^ 2 + x * y + ((1 + d) / 4) * y ^ 2 := by rw [h1, h2]

/-- Dividing an element divisible by `3` divides `heegNorm d` by `9 = N(3)`. -/
theorem nine_mul_heegNorm_div3 (d : ℤ) {x y : ℤ} (hx : x % 3 = 0) (hy : y % 3 = 0) :
    9 * heegNorm d (x / 3) (y / 3) = heegNorm d x y := by
  have h1 : 3 * (x / 3) = x := by omega
  have h2 : 3 * (y / 3) = y := by omega
  unfold heegNorm
  calc
    9 * ((x / 3) ^ 2 + (x / 3) * (y / 3) + ((1 + d) / 4) * (y / 3) ^ 2)
        = (3 * (x / 3)) ^ 2 + (3 * (x / 3)) * (3 * (y / 3)) +
          ((1 + d) / 4) * (3 * (y / 3)) ^ 2 := by ring
    _ = x ^ 2 + x * y + ((1 + d) / 4) * y ^ 2 := by rw [h1, h2]

private theorem heegNorm_mod2_eq (d x y : ℤ) :
    (heegNorm d x y - ((x % 2) ^ 2 + (x % 2) * (y % 2) + (((1 + d) / 4) % 2) * (y % 2) ^ 2)) % 2 = 0 := by
  unfold heegNorm
  set rx := x % 2
  set ry := y % 2
  set rk := ((1 + d) / 4) % 2
  have hx : x = 2 * (x / 2) + rx := by omega
  have hy : y = 2 * (y / 2) + ry := by omega
  have hk : (1 + d) / 4 = 2 * (((1 + d) / 4) / 2) + rk := by omega
  have hexp :
      x ^ 2 + x * y + ((1 + d) / 4) * y ^ 2 - (rx ^ 2 + rx * ry + rk * ry ^ 2) =
        2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * rx + (x / 2) * (2 * (y / 2) + ry) +
          rx * (y / 2) + (((1 + d) / 4) / 2) * (2 * (y / 2) + ry) ^ 2 +
          rk * (2 * (y / 2) ^ 2 + 2 * (y / 2) * ry)) := by
    conv_lhs => rw [hx, hy, hk]
    ring
  rw [hexp]
  omega

/-- **Exact `mod 2` Inertness Dichotomy**:
for ANY `d % 4 = 3`, `2` is **inert** in `ℤ[(1 + √-d)/2]` (every norm divisible by `2` has
`2 ∣ x ∧ 2 ∣ y`, forcing `4 ∣ N(x, y)`) iff **`d ≡ 3 (mod 8)`**. -/
theorem heeg_mod2_inert_iff {d : ℤ} (hd : d % 4 = 3) :
    (∀ x y : ℤ, heegNorm d x y % 2 = 0 → 2 ∣ x ∧ 2 ∣ y) ↔ d % 8 = 3 := by
  constructor
  · intro h
    have hd8 : d % 8 = 3 ∨ d % 8 = 7 := by omega
    rcases hd8 with h3 | h7
    · exact h3
    · have hk : ((1 + d) / 4) % 2 = 0 := by omega
      have h01 : heegNorm d 0 1 % 2 = 0 := by
        unfold heegNorm
        have hcalc : (0 : ℤ) ^ 2 + 0 * 1 + ((1 + d) / 4) * 1 ^ 2 = (1 + d) / 4 := by ring
        rw [hcalc]
        exact hk
      have hdvd := h 0 1 h01
      omega
  · intro h3 x y hxy
    have hk : ((1 + d) / 4) % 2 = 1 := by omega
    have hmod := heegNorm_mod2_eq d x y
    rw [hk] at hmod
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact ⟨Int.dvd_of_emod_eq_zero hx0, Int.dvd_of_emod_eq_zero hy0⟩
    · exfalso; rw [hx0, hy1] at hmod; omega
    · exfalso; rw [hx1, hy0] at hmod; omega
    · exfalso; rw [hx1, hy1] at hmod; omega

/-- When `d % 8 = 3`, `2 ∣ heegNorm d x y → 4 ∣ heegNorm d x y` (`𝔽_4` inertia). -/
theorem heeg_mod2_norm_div_four {d : ℤ} (hd : d % 8 = 3) {x y : ℤ} (hxy : heegNorm d x y % 2 = 0) :
    4 ∣ heegNorm d x y := by
  have hd4 : d % 4 = 3 := by omega
  obtain ⟨⟨qx, rfl⟩, ⟨qy, rfl⟩⟩ := (heeg_mod2_inert_iff hd4).mpr hd x y hxy
  refine ⟨heegNorm d qx qy, ?_⟩
  have h4 := four_mul_heegNorm_div2 d (x := 2 * qx) (y := 2 * qy) (by omega) (by omega)
  have hqx : (2 * qx) / 2 = qx := by omega
  have hqy : (2 * qy) / 2 = qy := by omega
  rw [hqx, hqy] at h4
  exact h4.symm

/-- **Exact `mod 2` Splitting Dichotomy**:
for ANY `d % 4 = 3`, `2` **splits** (there exists `(x, y)` with `2 ∣ N(x, y)` while `¬(2 ∣ x ∧ 2 ∣ y)`)
iff **`d ≡ 7 (mod 8)`**. -/
theorem heeg_mod2_split_iff {d : ℤ} (hd : d % 4 = 3) :
    (∃ x y : ℤ, heegNorm d x y % 2 = 0 ∧ ¬ (2 ∣ x ∧ 2 ∣ y)) ↔ d % 8 = 7 := by
  constructor
  · rintro ⟨x, y, hxy, hnd⟩
    have hd8 : d % 8 = 3 ∨ d % 8 = 7 := by omega
    rcases hd8 with h3 | h7
    · exact absurd ((heeg_mod2_inert_iff hd).mpr h3 x y hxy) hnd
    · exact h7
  · intro h7
    refine ⟨0, 1, ?_, by omega⟩
    unfold heegNorm
    have hcalc : (0 : ℤ) ^ 2 + 0 * 1 + ((1 + d) / 4) * 1 ^ 2 = (1 + d) / 4 := by ring
    rw [hcalc]
    omega

private theorem heegNorm_mod3_eq (d x y : ℤ) :
    (heegNorm d x y - ((x % 3) ^ 2 + (x % 3) * (y % 3) + (((1 + d) / 4) % 3) * (y % 3) ^ 2)) % 3 = 0 := by
  unfold heegNorm
  set rx := x % 3
  set ry := y % 3
  set rk := ((1 + d) / 4) % 3
  have hx : x = 3 * (x / 3) + rx := by omega
  have hy : y = 3 * (y / 3) + ry := by omega
  have hk : (1 + d) / 4 = 3 * (((1 + d) / 4) / 3) + rk := by omega
  have hexp :
      x ^ 2 + x * y + ((1 + d) / 4) * y ^ 2 - (rx ^ 2 + rx * ry + rk * ry ^ 2) =
        3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * rx + (x / 3) * (3 * (y / 3) + ry) +
          rx * (y / 3) + (((1 + d) / 4) / 3) * (3 * (y / 3) + ry) ^ 2 +
          rk * (3 * (y / 3) ^ 2 + 2 * (y / 3) * ry)) := by
    conv_lhs => rw [hx, hy, hk]
    ring
  rw [hexp]
  omega

/-- **Exact `mod 3` Inertness Characterization (`↔`)**:
for ANY `d % 4 = 3`, `3` is **inert** in `ℤ[(1 + √-d)/2]` (`3 ∣ N(x, y) → 3 ∣ x ∧ 3 ∣ y`)
iff **`d ≡ 1 (mod 3)`**. -/
theorem heeg_mod3_inert_iff {d : ℤ} (hd : d % 4 = 3) :
    (∀ x y : ℤ, heegNorm d x y % 3 = 0 → 3 ∣ x ∧ 3 ∣ y) ↔ d % 3 = 1 := by
  constructor
  · intro h
    have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hd3 with h0 | h1 | h2
    · have h4 := four_mul_heegNorm hd (-1) 2
      have hk : heegNorm d (-1) 2 = d := by omega
      have hm : heegNorm d (-1) 2 % 3 = 0 := by rw [hk]; exact h0
      have hdvd := h (-1) 2 hm
      omega
    · exact h1
    · have hk : ((1 + d) / 4) % 3 = 0 := by omega
      have h01 : heegNorm d 0 1 % 3 = 0 := by
        unfold heegNorm
        have hcalc : (0 : ℤ) ^ 2 + 0 * 1 + ((1 + d) / 4) * 1 ^ 2 = (1 + d) / 4 := by ring
        rw [hcalc]
        exact hk
      have hdvd := h 0 1 h01
      omega
  · intro h1 x y hxy
    have hk : ((1 + d) / 4) % 3 = 2 := by omega
    have hmod := heegNorm_mod3_eq d x y
    rw [hk] at hmod
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2
    · exact ⟨Int.dvd_of_emod_eq_zero hx0, Int.dvd_of_emod_eq_zero hy0⟩
    · exfalso; rw [hx0, hy1] at hmod; omega
    · exfalso; rw [hx0, hy2] at hmod; omega
    · exfalso; rw [hx1, hy0] at hmod; omega
    · exfalso; rw [hx1, hy1] at hmod; omega
    · exfalso; rw [hx1, hy2] at hmod; omega
    · exfalso; rw [hx2, hy0] at hmod; omega
    · exfalso; rw [hx2, hy1] at hmod; omega
    · exfalso; rw [hx2, hy2] at hmod; omega

/-- When `d % 4 = 3` and `d % 3 = 1`, `3 ∣ heegNorm d x y → 9 ∣ heegNorm d x y` (`𝔽_9` inertia). -/
theorem heeg_mod3_norm_div_nine {d : ℤ} (hd : d % 4 = 3) (hd3 : d % 3 = 1)
    {x y : ℤ} (hxy : heegNorm d x y % 3 = 0) : 9 ∣ heegNorm d x y := by
  obtain ⟨⟨qx, rfl⟩, ⟨qy, rfl⟩⟩ := (heeg_mod3_inert_iff hd).mpr hd3 x y hxy
  refine ⟨heegNorm d qx qy, ?_⟩
  have h9 := nine_mul_heegNorm_div3 d (x := 3 * qx) (y := 3 * qy) (by omega) (by omega)
  have hqx : (3 * qx) / 3 = qx := by omega
  have hqy : (3 * qy) / 3 = qy := by omega
  rw [hqx, hqy] at h9
  exact h9.symm

/-- **Complete Odd Stark–Heegner `h = 1` Splitting Atlas (`d ∈ {3, 7, 11, 19, 43, 67, 163}`)**:
1. Every `d ∈ oddHeegnerDiscs` has `0 < d ∧ d % 4 = 3`, minimum non-ℤ norm `(1 + d)/4 ∈ {1, 2, 3, 5, 11, 17, 41}`;
2. **`mod 2` dichotomy**: `d = 7` uniquely splits (`(2) = w (1 - w)`, `N(w) = N(1 - w) = 2`), while
   ALL `d ∈ [3, 11, 19, 43, 67, 163]` have `2` inert (`𝔽_4`, `4 ∣ N(z)`, `∀ x y, heegNorm d x y ≠ 2`);
3. **`mod 3` trichotomy**:
   - `d = 3` **ramifies**: `heegNorm 3 (-1) 2 = 3` and `(2 w - 1)² = -3` (`heegMul 3 (-1, 2) (-1, 2) = (-3, 0)`);
   - `d = 11` **splits**: `heegNorm 11 0 1 = 3`, `heegNorm 11 (-1) 1 = 3`, `(w)(1 - w) = 3` (`heegMul 11 (0, 1) (1, -1) = (3, 0)`);
   - ALL `d ∈ [7, 19, 43, 67, 163]` have `3` **inert** (`𝔽_9`, `9 ∣ N(z)` whenever `3 ∣ N(z)`). -/
theorem stark_heegner_seven_discs_splitting_classification :
    (oddHeegnerDiscs.length = 7 ∧
      oddHeegnerDiscs.map (fun d => (1 + d) / 4) = [1, 2, 3, 5, 11, 17, 41] ∧
      ∀ d ∈ oddHeegnerDiscs, 0 < d ∧ d % 4 = 3 ∧
        ∀ x y : ℤ, y ≠ 0 → (1 + d) / 4 ≤ heegNorm d x y) ∧
    (heegNorm 7 0 1 = 2 ∧ heegNorm 7 (-1) 1 = 2 ∧ heegMul 7 (0, 1) (1, -1) = (2, 0) ∧
      ∀ d ∈ ([3, 11, 19, 43, 67, 163] : List ℤ),
        (∀ x y : ℤ, heegNorm d x y % 2 = 0 → 2 ∣ x ∧ 2 ∣ y) ∧
        (∀ x y : ℤ, heegNorm d x y % 2 = 0 → 4 ∣ heegNorm d x y) ∧
        (∀ x y : ℤ, heegNorm d x y ≠ 2)) ∧
    ((heegNorm 3 (-1) 2 = 3 ∧ heegMul 3 (-1, 2) (-1, 2) = (-3, 0)) ∧
      (heegNorm 11 0 1 = 3 ∧ heegNorm 11 (-1) 1 = 3 ∧ heegMul 11 (0, 1) (1, -1) = (3, 0)) ∧
      ∀ d ∈ ([7, 19, 43, 67, 163] : List ℤ),
        (∀ x y : ℤ, heegNorm d x y % 3 = 0 → 3 ∣ x ∧ 3 ∣ y) ∧
        (∀ x y : ℤ, heegNorm d x y % 3 = 0 → 9 ∣ heegNorm d x y)) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  · intro d hd
    simp only [oddHeegnerDiscs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num, fun x y hy => heegNorm_non_int_ge (by norm_num) (by norm_num) hy⟩
  · intro d hd
    have hd3 : d % 8 = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hd4 : d % 4 = 3 := by omega
    refine ⟨(heeg_mod2_inert_iff hd4).mpr hd3, fun x y h => heeg_mod2_norm_div_four hd3 h, ?_⟩
    intro x y h2
    have h4 := heeg_mod2_norm_div_four hd3 (show heegNorm d x y % 2 = 0 by omega)
    omega
  · intro d hd
    have hd4 : d % 4 = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hd3 : d % 3 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨(heeg_mod3_inert_iff hd4).mpr hd3, fun x y h => heeg_mod3_norm_div_nine hd4 hd3 h⟩

end StarkHeegnerSplitting

/-!
## §2. Per-Ring Collatz Dynamics Across `d = 163`, `d = 11`, `d = 7`, and `d = 3`
-/

section PerRingDynamics

/-! ### Part 2A: `d = 163` (`w² - w + 41 = 0`, Euler Prime-Generating Floor `41`) -/

/-- **Euler Prime-Generating Floor in `O_{-163}`**:
- `heegNorm 163 x 1 = x² + x + 41` and EVERY non-integer element `(x, y)` (`y ≠ 0`) has
  `41 ≤ heegNorm 163 x y`;
- Consequently NO prime `p < 41` (`[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]`) is the norm of ANY
  element in `O_{-163}`! -/
theorem euler_163_norm_ge_41 :
    (∀ x : ℤ, heegNorm 163 x 1 = x ^ 2 + x + 41 ∧ 41 ≤ heegNorm 163 x 1) ∧
    (∀ x y : ℤ, y ≠ 0 → 41 ≤ heegNorm 163 x y) ∧
    (∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℤ),
      ∀ x y : ℤ, heegNorm 163 x y ≠ p) := by
  have hge : ∀ x y : ℤ, y ≠ 0 → 41 ≤ heegNorm 163 x y := by
    intro x y hy
    simpa using heegNorm_non_int_ge (d := 163) (by norm_num) (by norm_num) hy
  refine ⟨fun x => ⟨?_, hge x 1 (by omega)⟩, hge, ?_⟩
  · unfold heegNorm
    ring
  · intro p hp x y hnp
    by_cases hy : y = 0
    · subst hy
      have hx2 : x ^ 2 = p := by
        unfold heegNorm at hnp
        linarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hxp : x ^ 2 < 40 := by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hxlo : -6 ≤ x := by nlinarith
      have hxhi : x ≤ 6 := by nlinarith
      interval_cases x <;>
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have h41 := hge x y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Lexicographically minimal `mod 2` coset representative in `O_{-163}` (`N(r) ≤ 41`). -/
def repHeeg163Mod2 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (0, 0)
  else if z.1 % 2 = 1 ∧ z.2 % 2 = 0 then (-1, 0)
  else if z.1 % 2 = 0 ∧ z.2 % 2 = 1 then (0, -1)
  else (-1, 1)

theorem repHeeg163Mod2_div (z : ℤ × ℤ) :
    (z.1 + (repHeeg163Mod2 z).1) % 2 = 0 ∧ (z.2 + (repHeeg163Mod2 z).2) % 2 = 0 := by
  unfold repHeeg163Mod2
  split_ifs <;> dsimp only <;> constructor <;> omega

theorem repHeeg163Mod2_norm_le_41 (z : ℤ × ℤ) :
    heegNorm 163 (repHeeg163Mod2 z).1 (repHeeg163Mod2 z).2 ≤ 41 := by
  unfold repHeeg163Mod2
  split_ifs <;> decide

theorem repHeeg163Mod2_minimal_norm (x r : ℤ × ℤ)
    (hdiv : 2 ∣ (x.1 + r.1) ∧ 2 ∣ (x.2 + r.2)) :
    heegNorm 163 (repHeeg163Mod2 x).1 (repHeeg163Mod2 x).2 ≤ heegNorm 163 r.1 r.2 := by
  have hr_nonneg : 0 ≤ heegNorm 163 r.1 r.2 := heegNorm_nonneg (by norm_num) (by norm_num) r.1 r.2
  unfold repHeeg163Mod2
  split_ifs with h00 h10 h01
  · simp only [heegNorm]; norm_num; exact hr_nonneg
  · have hnorm_rep : heegNorm 163 (-1) 0 = 1 := rfl
    rw [hnorm_rep]
    have hr1 : r.1 % 2 = 1 := by omega
    have hr0 : r.1 ≠ 0 := by omega
    by_cases hry : r.2 = 0
    · unfold heegNorm
      rw [hry]
      have h1 : r.1 ≤ -1 ∨ 1 ≤ r.1 := by omega
      rcases h1 with h | h <;> nlinarith
    · have h41 := euler_163_norm_ge_41.2.1 r.1 r.2 hry
      omega
  · have hnorm_rep : heegNorm 163 0 (-1) = 41 := rfl
    rw [hnorm_rep]
    have hry : r.2 ≠ 0 := by omega
    exact euler_163_norm_ge_41.2.1 r.1 r.2 hry
  · have hnorm_rep : heegNorm 163 (-1) 1 = 41 := rfl
    rw [hnorm_rep]
    have hry : r.2 ≠ 0 := by omega
    exact euler_163_norm_ge_41.2.1 r.1 r.2 hry

/-- Natural-number field norm `N(z)` on `O_{-163}`. -/
def heegNorm163N (z : ℤ × ℤ) : ℕ :=
  (heegNorm 163 z.1 z.2).natAbs

theorem heegNorm163N_cast (z : ℤ × ℤ) :
    (heegNorm163N z : ℤ) = heegNorm 163 z.1 z.2 := by
  unfold heegNorm163N
  exact Int.natAbs_of_nonneg (heegNorm_nonneg (by norm_num) (by norm_num) z.1 z.2)

/-- Exact `mod 2` Collatz step in `O_{-163} = ℤ[(1 + √-163)/2]` (`2` inert, `N(2) = 4`). -/
def heegStep163Mod2 (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (z.1 / 2, z.2 / 2)
  else
    let uz := heegMul 163 u z
    let r := repHeeg163Mod2 uz
    ((uz.1 + r.1) / 2, (uz.2 + r.2) / 2)

/-- **Universal 1-Step Strict Contraction for `O_{-163}` Units (`u = ±1`, `N(z) ≥ 42`)**:
since `(3 N - 41)² > 164 N ⇔ (N - 41)(9 N - 41) > 0`, EVERY `z` with `42 ≤ heegNorm163N z` strictly
contracts in `1` step! -/
theorem heegStep163Mod2_unit_norm_lt {u : ℤ × ℤ} (hu : u = (1, 0) ∨ u = (-1, 0)) (z : ℤ × ℤ)
    (h42 : 42 ≤ heegNorm163N z) :
    heegNorm163N (heegStep163Mod2 u z) < heegNorm163N z := by
  have hnu : heegNorm 163 u.1 u.2 = 1 := by rcases hu with rfl | rfl <;> rfl
  unfold heegStep163Mod2
  split_ifs with h2
  · have h4z : 4 * (heegNorm163N (z.1 / 2, z.2 / 2) : ℤ) = (heegNorm163N z : ℤ) := by
      rw [heegNorm163N_cast, heegNorm163N_cast]
      exact four_mul_heegNorm_div2 163 h2.1 h2.2
    omega
  · dsimp only
    set uz := heegMul 163 u z
    set r := repHeeg163Mod2 uz
    have hdiv2 := repHeeg163Mod2_div uz
    have hdiv4 : 4 * heegNorm 163 ((uz.1 + r.1) / 2) ((uz.2 + r.2) / 2) =
        heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) :=
      four_mul_heegNorm_div2 163 hdiv2.1 hdiv2.2
    have huz : heegNorm 163 uz.1 uz.2 = heegNorm 163 z.1 z.2 := by
      rw [heegNorm_mul, hnu, one_mul]
    have hr_nn : 0 ≤ heegNorm 163 r.1 r.2 := heegNorm_nonneg (by norm_num) (by norm_num) r.1 r.2
    have hr_le : heegNorm 163 r.1 r.2 ≤ 41 := repHeeg163Mod2_norm_le_41 uz
    have hcs := heegNorm_cauchy_schwarz (d := 163) (by norm_num) uz r
    rw [huz] at hcs
    have hnz : (heegNorm163N z : ℤ) = heegNorm 163 z.1 z.2 := heegNorm163N_cast z
    have hnt : (heegNorm163N ((uz.1 + r.1) / 2, (uz.2 + r.2) / 2) : ℤ) =
        heegNorm 163 ((uz.1 + r.1) / 2) ((uz.2 + r.2) / 2) := heegNorm163N_cast _
    by_contra hge
    have hZ : 4 * heegNorm 163 z.1 z.2 ≤ heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) := by
      rw [← hdiv4, ← hnz, ← hnt]; omega
    have h42Z : (42 : ℤ) ≤ heegNorm 163 z.1 z.2 := by rw [← hnz]; exact_mod_cast h42
    have hdiff : 3 * heegNorm 163 z.1 z.2 - 41 ≤
        heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) - heegNorm 163 z.1 z.2 - heegNorm 163 r.1 r.2 := by
      linarith
    have hsq : (3 * heegNorm 163 z.1 z.2 - 41) ^ 2 ≤
        (heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) - heegNorm 163 z.1 z.2 - heegNorm 163 r.1 r.2) ^ 2 := by
      nlinarith
    have hcs' : (heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) - heegNorm 163 z.1 z.2 -
        heegNorm 163 r.1 r.2) ^ 2 ≤ 164 * heegNorm 163 z.1 z.2 := by
      nlinarith [sq_nonneg (uz.1 * r.2 - uz.2 * r.1)]
    nlinarith

/-- Exact `17`-point norm ball `{z : heegNorm163N z ≤ 41}` in `O_{-163}` (`|x| ≤ 6`, `|y| ≤ 1`). -/
def heeg163Ball41 : List (ℤ × ℤ) :=
  (List.range 13).flatMap fun ia =>
    (List.range 3).filterMap fun ib =>
      let z : ℤ × ℤ := ((ia : ℤ) - 6, (ib : ℤ) - 1)
      if heegNorm 163 z.1 z.2 ≤ 41 then some z else none

theorem heeg163Ball41_length : heeg163Ball41.length = 17 := rfl

private def checkHeeg163Ball41 (u : ℤ × ℤ) (steps : ℕ) (pred : ℤ × ℤ → Bool) : Bool :=
  (List.range 13).all fun ia =>
    (List.range 3).all fun ib =>
      let z : ℤ × ℤ := ((ia : ℤ) - 6, (ib : ℤ) - 1)
      if heegNorm 163 z.1 z.2 ≤ 41 then pred ((heegStep163Mod2 u)^[steps] z) else true

private theorem checkHeeg163Ball41_sound (u : ℤ × ℤ) (steps : ℕ) (pred : ℤ × ℤ → Bool)
    (hcert : checkHeeg163Ball41 u steps pred = true) {z : ℤ × ℤ} (hz : heegNorm163N z ≤ 41) :
    pred ((heegStep163Mod2 u)^[steps] z) = true := by
  have hzZ : heegNorm 163 z.1 z.2 ≤ 41 := by rw [← heegNorm163N_cast]; exact_mod_cast hz
  have h4 := four_mul_heegNorm (d := 163) (by norm_num) z.1 z.2
  have hbound : (2 * z.1 + z.2) ^ 2 + 163 * z.2 ^ 2 ≤ 164 := by linarith
  have hy_bd : -1 ≤ z.2 ∧ z.2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * z.1 + z.2)]
  have h2xy_bd : -12 ≤ 2 * z.1 + z.2 ∧ 2 * z.1 + z.2 ≤ 12 := by
    constructor <;> nlinarith [sq_nonneg z.2]
  have hx_bd : -6 ≤ z.1 ∧ z.1 ≤ 6 := by omega
  let ia : ℕ := (z.1 + 6).toNat
  let ib : ℕ := (z.2 + 1).toNat
  have hia : ia < 13 := by dsimp only [ia]; omega
  have hib : ib < 3 := by dsimp only [ib]; omega
  have hia_eq : (ia : ℤ) - 6 = z.1 := by dsimp only [ia]; omega
  have hib_eq : (ib : ℤ) - 1 = z.2 := by dsimp only [ib]; omega
  have hall := List.all_eq_true.mp hcert ia (List.mem_range.mpr hia)
  have hcell := List.all_eq_true.mp hall ib (List.mem_range.mpr hib)
  dsimp only at hcell
  simp only [hia_eq, hib_eq, Prod.mk.eta, hzZ, ↓reduceIte] at hcell
  exact hcell

private def pred163Zero (z : ℤ × ℤ) : Bool := decide (z = (0, 0))
private def pred163Fixed4 (z : ℤ × ℤ) : Bool :=
  decide (z = (0, 0) ∨ z = (-1, 0) ∨ z = (0, -1) ∨ z = (-1, 1))

private theorem cert_163_um1 : checkHeeg163Ball41 (-1, 0) 4 pred163Zero = true := rfl
private theorem cert_163_up1 : checkHeeg163Ball41 (1, 0) 3 pred163Fixed4 = true := rfl

/-- **Complete Global Classification of Unit Multipliers `u = ±1` in `O_{-163} mod 2`**:
- `u = -1`: EVERY `z ∈ O_{-163}` terminates at the **UNIQUE global fixed point `(0, 0)`** in
  `≤ heegNorm163N z + 4` steps!
- `u = +1`: EVERY `z ∈ O_{-163}` terminates in `≤ heegNorm163N z + 3` steps at the **exact `4` global
  fixed points `{(0, 0), (-1, 0), (0, -1), (-1, 1)}`**! -/
theorem heeg163_units_global_classification :
    heeg163Ball41.length = 17 ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ heegNorm163N z + 4 ∧ (heegStep163Mod2 (-1, 0))^[k] z = (0, 0)) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ heegNorm163N z + 3 ∧
      let w := (heegStep163Mod2 (1, 0))^[k] z
      (w = (0, 0) ∨ w = (-1, 0) ∨ w = (0, -1) ∨ w = (-1, 1)) ∧ heegStep163Mod2 (1, 0) w = w) := by
  refine ⟨heeg163Ball41_length, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, h41⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (heegStep163Mod2 (-1, 0)) heegNorm163N 41
      (fun w hw => heegStep163Mod2_unit_norm_lt (Or.inr rfl) w hw) z
    have hc := checkHeeg163Ball41_sound (-1, 0) 4 pred163Zero cert_163_um1 h41
    unfold pred163Zero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨4 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h41⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (heegStep163Mod2 (1, 0)) heegNorm163N 41
      (fun w hw => heegStep163Mod2_unit_norm_lt (Or.inl rfl) w hw) z
    have hc := checkHeeg163Ball41_sound (1, 0) 3 pred163Fixed4 cert_163_up1 h41
    unfold pred163Fixed4 at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨3 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hc, ?_⟩
    rcases hc with h | h | h | h <;> rw [h] <;> rfl

/-- **Supercritical `u = w` (`N(w) = 41 > 4 = N(2)`) Expansion & `60`-Step `O_{-163}` Escape**:
1. For EVERY `z` with `1 ≤ N(z)`, `w z + 1` strictly expands norm past `4 N(z)` (`4 N(z) < N(w z + 1)`);
2. On `heegStep163Mod2 (0, 1)`, EVERY `2`-indivisible element with `5 ≤ N(z)` (hence every `z ∉ ℤ`)
   strictly grows in `1` step (`heegNorm163N z < heegNorm163N (heegStep163Mod2 (0, 1) z)`);
3. Explicitly certifies `(heegStep163Mod2 (0, 1))^[60] (0, 1) = (-803235893314605869, -236881342041318767)`
   with `10^{36} < N(T^{60}(0, 1))`! -/
theorem heegStep163Mod2_w_supercritical_escape :
    (∀ z : ℤ × ℤ, 1 ≤ heegNorm 163 z.1 z.2 →
      4 * heegNorm 163 z.1 z.2 <
        heegNorm 163 ((heegMul 163 (0, 1) z).1 + 1) (heegMul 163 (0, 1) z).2) ∧
    (∀ z : ℤ × ℤ, ¬ (z.1 % 2 = 0 ∧ z.2 % 2 = 0) → 5 ≤ heegNorm163N z →
      heegNorm163N z < heegNorm163N (heegStep163Mod2 (0, 1) z)) ∧
    ((heegStep163Mod2 (0, 1))^[60] (0, 1) = (-803235893314605869, -236881342041318767) ∧
      (10 : ℤ) ^ 36 < heegNorm 163 (-803235893314605869) (-236881342041318767)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz1
    set wz := heegMul 163 (0, 1) z
    have hwz : heegNorm 163 wz.1 wz.2 = 41 * heegNorm 163 z.1 z.2 := by
      rw [heegNorm_mul]; rfl
    have hcs := heegNorm_cauchy_schwarz (d := 163) (by norm_num) wz (1, 0)
    rw [hwz] at hcs
    have hone : heegNorm 163 1 0 = 1 := rfl
    rw [hone] at hcs
    have hnz : (heegNorm 163 (wz.1 + 1) (wz.2 + 0) : ℤ) = heegNorm 163 (wz.1 + 1) wz.2 := by
      simp only [add_zero]
    rw [hnz] at hcs
    by_contra hle
    have hdiff : 37 * heegNorm 163 z.1 z.2 + 1 ≤
        41 * heegNorm 163 z.1 z.2 + 1 - heegNorm 163 (wz.1 + 1) wz.2 := by omega
    have hsq : (37 * heegNorm 163 z.1 z.2 + 1) ^ 2 ≤
        (41 * heegNorm 163 z.1 z.2 + 1 - heegNorm 163 (wz.1 + 1) wz.2) ^ 2 := by
      nlinarith
    have hcs' : (41 * heegNorm 163 z.1 z.2 + 1 - heegNorm 163 (wz.1 + 1) wz.2) ^ 2 ≤
        164 * heegNorm 163 z.1 z.2 := by
      nlinarith [sq_nonneg (wz.1 * 0 - wz.2 * 1)]
    nlinarith
  · intro z hndiv h5
    unfold heegStep163Mod2
    simp only [hndiv, ↓reduceIte]
    set uz := heegMul 163 (0, 1) z
    set r := repHeeg163Mod2 uz
    have hdiv2 := repHeeg163Mod2_div uz
    have hdiv4 : 4 * heegNorm 163 ((uz.1 + r.1) / 2) ((uz.2 + r.2) / 2) =
        heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) :=
      four_mul_heegNorm_div2 163 hdiv2.1 hdiv2.2
    have huz : heegNorm 163 uz.1 uz.2 = 41 * heegNorm 163 z.1 z.2 := by
      rw [heegNorm_mul]; rfl
    have hr_nn : 0 ≤ heegNorm 163 r.1 r.2 := heegNorm_nonneg (by norm_num) (by norm_num) r.1 r.2
    have hr_le : heegNorm 163 r.1 r.2 ≤ 41 := repHeeg163Mod2_norm_le_41 uz
    have hcs := heegNorm_cauchy_schwarz (d := 163) (by norm_num) uz r
    rw [huz] at hcs
    have hnz : (heegNorm163N z : ℤ) = heegNorm 163 z.1 z.2 := heegNorm163N_cast z
    have hnt : (heegNorm163N ((uz.1 + r.1) / 2, (uz.2 + r.2) / 2) : ℤ) =
        heegNorm 163 ((uz.1 + r.1) / 2) ((uz.2 + r.2) / 2) := heegNorm163N_cast _
    by_contra hle
    have hZ : heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) ≤ 4 * heegNorm 163 z.1 z.2 := by
      rw [← hdiv4, ← hnz, ← hnt]; omega
    have h5Z : (5 : ℤ) ≤ heegNorm 163 z.1 z.2 := by rw [← hnz]; exact_mod_cast h5
    have hdiff : 37 * heegNorm 163 z.1 z.2 ≤
        41 * heegNorm 163 z.1 z.2 + heegNorm 163 r.1 r.2 - heegNorm 163 (uz.1 + r.1) (uz.2 + r.2) := by
      linarith
    have hsq : (37 * heegNorm 163 z.1 z.2) ^ 2 ≤
        (41 * heegNorm 163 z.1 z.2 + heegNorm 163 r.1 r.2 - heegNorm 163 (uz.1 + r.1) (uz.2 + r.2)) ^ 2 := by
      nlinarith
    have hcs' : (41 * heegNorm 163 z.1 z.2 + heegNorm 163 r.1 r.2 -
        heegNorm 163 (uz.1 + r.1) (uz.2 + r.2)) ^ 2 ≤ 6724 * heegNorm 163 z.1 z.2 := by
      nlinarith [sq_nonneg (uz.1 * r.2 - uz.2 * r.1)]
    nlinarith
  · have h20 : (heegStep163Mod2 (0, 1))^[20] (0, 1) = (-1197969, -44107) := by decide
    have h40 : (heegStep163Mod2 (0, 1))^[20] (-1197969, -44107) =
        (177158290704850, -56626082046898) := by decide
    have h60 : (heegStep163Mod2 (0, 1))^[20] (177158290704850, -56626082046898) =
        (-803235893314605869, -236881342041318767) := by decide
    have horb : (heegStep163Mod2 (0, 1))^[60] (0, 1) = (-803235893314605869, -236881342041318767) := by
      rw [show (60 : ℕ) = 20 + (20 + 20) by rfl,
        Function.iterate_add_apply, Function.iterate_add_apply, h20, h40, h60]
    exact ⟨horb, by decide⟩

private theorem cert_163_p3_2 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (heegStep163Mod2 (3, 0)) (-2, 0)
      1 1 0 (heegStep163Mod2 (3, 0) (-2, 0)) = true := rfl

private theorem cert_163_p3_5 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (heegStep163Mod2 (3, 0)) (-3, 1)
      4 1 0 (heegStep163Mod2 (3, 0) (-3, 1)) = true := rfl

private theorem cert_163_m3_3 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (heegStep163Mod2 (-3, 0)) (1, 0)
      2 1 0 (heegStep163Mod2 (-3, 0) (1, 0)) = true := rfl

private theorem cert_163_m3_16 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (heegStep163Mod2 (-3, 0)) (3, -2)
      5 3 0 (heegStep163Mod2 (-3, 0) (3, -2)) = true := rfl

private theorem cert_163_m3_19 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (heegStep163Mod2 (-3, 0)) (7, 3)
      6 3 0 (heegStep163Mod2 (-3, 0) (7, 3)) = true := rfl

/-- **Certified Finite Primitive Cycles in `O_{-163} mod 2`** (`u = ±3`, `N = 9 > 4`):
- `u = +3`: exact primitive `2`-cycle `(-2, 0)` & `5`-cycle `(-3, 1)`;
- `u = -3`: exact primitive `3`-cycle `(1, 0)`, `16`-cycle `(3, -2)`, & `19`-cycle `(7, 3)`. -/
theorem heeg163_certified_cycles :
    EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (3, 0)) (-2, 0) 2 ∧
    EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (3, 0)) (-3, 1) 5 ∧
    EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (-3, 0)) (1, 0) 3 ∧
    EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (-3, 0)) (3, -2) 16 ∧
    EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (-3, 0)) (7, 3) 19 :=
  ⟨EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
      (heegStep163Mod2 (3, 0)) (-2, 0) 1 1 0 cert_163_p3_2,
   EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
      (heegStep163Mod2 (3, 0)) (-3, 1) 4 1 0 cert_163_p3_5,
   EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
      (heegStep163Mod2 (-3, 0)) (1, 0) 2 1 0 cert_163_m3_3,
   EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
      (heegStep163Mod2 (-3, 0)) (3, -2) 5 3 0 cert_163_m3_16,
   EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
      (heegStep163Mod2 (-3, 0)) (7, 3) 6 3 0 cert_163_m3_19⟩

/-! ### Part 2B: `d = 11` (`w² - w + 3 = 0`) Unique Inert-`2` + Split-`3` & Last Euclidean Threshold -/

/-- Exact isomorphism between `(heegMul 11, heegNorm 11)` and `Z11Int`. -/
def heeg11ToZ11 (z : ℤ × ℤ) : FifthEuclideanSplitComplexAndPrimeFieldCollatz.Z11Int :=
  ⟨z.1, z.2⟩

theorem heeg11_ring_bridge (z w : ℤ × ℤ) :
    heegNorm 11 z.1 z.2 =
      (FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Norm (heeg11ToZ11 z) : ℤ) ∧
    heeg11ToZ11 (heegMul 11 z w) =
      FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Mul (heeg11ToZ11 z) (heeg11ToZ11 w) := by
  constructor
  · rw [FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Norm_cast]
    unfold heegNorm heeg11ToZ11
    ring
  · unfold heegMul FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Mul heeg11ToZ11
    refine FifthEuclideanSplitComplexAndPrimeFieldCollatz.Z11Int.ext ?_ rfl
    dsimp only; ring

/-- **Unique Split-`3` + Inert-`2` Heegner Field (`d = 11`) & Final Inert-`2` Norm-`< 4` Champion**:
1. Among ALL `7` odd Stark–Heegner discriminants `[3, 7, 11, 19, 43, 67, 163]`, **`d = 11`** is the
   UNIQUE discriminant where `2` is inert (`d % 8 = 3`) AND `3` splits (`d % 3 = 2`, `(3) = (w)(1 - w)`);
2. **Euclidean / `mod 2` Threshold Contrast**: in `O_{-11}`, `min_{y ≠ 0} N = 3 < 4`, enabling ALL `4`
   norm-`3` primes `u ∈ {ω, -ω, 1 - ω, ω - 1}` to contract EVERY `z` to `(0, 0)` under `mod 2`
   (`z11StepB`, `N = 4`), whereas EVERY inert-`3` Heegner ring `d ∈ {19, 43, 67, 163}` has
   `min_{y ≠ 0} N ≥ 5 > 4` (ZERO contracting non-ℤ multipliers `mod 2`!) and relies on inert-`3`
   (`N(3) = 9`, `11 < nCritUniformMod3 < 13`);
3. **Split-`3` `mod π` (`N = 3`) vs Inert-`3` (`N = 9`) Regimes**: under `z11StepA` (dividing by
   norm-`3` prime `ω`), units `u = ±1` uniquely reach `(0, 0)`, while `N(u) ∈ {3, 4, 5}` already yield
   minimal `2`-, `5`-, `10`-cycles and fixed points `±1`! -/
theorem heeg11_unique_inert2_split3_and_contrast :
    (∀ d ∈ oddHeegnerDiscs, (d % 8 = 3 ∧ d % 3 = 2) ↔ d = 11) ∧
    (heegNorm 11 0 1 < 4 ∧
      ∀ d ∈ ([19, 43, 67, 163] : List ℤ), ∀ x y : ℤ, y ≠ 0 → 4 < heegNorm d x y) ∧
    ((11 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (13 : ℝ)) ∧
    ((∀ u, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) →
        (∀ z, ∃ k ≤ 16 * Nat.log 2 (FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Norm z + 1) + 2,
          FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterA u k z = ⟨0, 0⟩) ∧
        (∀ z p, p ≥ 1 → FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterA u p z = z → z = ⟨0, 0⟩)) ∧
      (∀ u, (u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩) →
        (∀ z, ∃ k ≤ 16 * Nat.log 2 (FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11Norm z + 1) + 45,
          FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterB u k z = ⟨0, 0⟩) ∧
        (∀ z p, p ≥ 1 → FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterB u p z = z → z = ⟨0, 0⟩)) ∧
      (FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterA ⟨-2, 0⟩ 10 ⟨-3, 1⟩ = ⟨-3, 1⟩ ∧
        ∀ k, 0 < k → k < 10 → FifthEuclideanSplitComplexAndPrimeFieldCollatz.z11IterA ⟨-2, 0⟩ k ⟨-3, 1⟩ ≠ ⟨-3, 1⟩)) := by
  have hm := FifthEuclideanSplitComplexAndPrimeFieldCollatz.fifth_euclidean_split_complex_and_prime_field_collatz_master
  have hnc := QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_certified_values
  refine ⟨?_, ⟨by decide, ?_⟩, ⟨hnc.2.2.1, hnc.2.2.2⟩,
    ⟨hm.1.1, hm.1.2.1.2, hm.1.2.2.2⟩⟩
  · intro d hd
    simp only [oddHeegnerDiscs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro d hd x y hy
    have h4 : 0 < d ∧ d % 4 = 3 ∧ 5 ≤ (1 + d) / 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have hge := heegNorm_non_int_ge (x := x) h4.1 h4.2.1 hy
    omega

/-! ### Part 2C: `d = 3` (`ℤ[ω]` `C_6` Symmetry) & `d = 7` (`ℤ[(1+√-7)/2]` Split-`2` Conjugate Duality) -/

/-- Exact `C_6` unit classification in `O_{-3} = ℤ[(1 + √-3)/2]`:
`heegNorm 3 x y = 1 ↔ (x, y) ∈ [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]`. -/
theorem heegNorm_3_eq_one_iff (x y : ℤ) :
    heegNorm 3 x y = 1 ↔
      (x, y) = (1, 0) ∨ (x, y) = (0, 1) ∨ (x, y) = (-1, 1) ∨
      (x, y) = (-1, 0) ∨ (x, y) = (0, -1) ∨ (x, y) = (1, -1) := by
  constructor
  · intro h1
    have h4 := four_mul_heegNorm (d := 3) (by norm_num) x y
    rw [h1] at h4
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * x + y)]
    have hx2y : -2 ≤ 2 * x + y ∧ 2 * x + y ≤ 2 := by constructor <;> nlinarith [sq_nonneg y]
    have hxlo : -1 ≤ x := by omega
    have hxhi : x ≤ 1 := by omega
    have hylo : -1 ≤ y := hy.1
    have hyhi : y ≤ 1 := hy.2
    interval_cases x <;> interval_cases y <;> unfold heegNorm at h1 <;>
      first | (exfalso; omega) | simp
  · rintro (h | h | h | h | h | h) <;> cases h <;> rfl

/-- Ring isomorphism `O_{-3} ≃ EisenInt` (`w ↦ 1 + ω`, preserving `+`, `heegMul 3 ↔ eisenMul`, `heegNorm 3 ↔ eisenNorm`). -/
def heeg3ToEisen (z : ℤ × ℤ) : EisenInt := ⟨z.1 + z.2, z.2⟩

/-- Inverse isomorphism `EisenInt ≃ O_{-3}`. -/
def eisenToHeeg3 (w : EisenInt) : ℤ × ℤ := (w.a - w.b, w.b)

/-- **`d = 3` `C_6` Unit Orbit Closure, Ring Isomorphism, & Eisenstein Global Classification**:
- Multiplying by the primitive `6`th root `w₃ = (0, 1)` cycles ALL `6` units in `O_{-3}` (`w₃^3 = -1`,
  `w₃^6 = 1`) and preserves `heegNorm 3` (`C_6` invariance);
- `heeg3ToEisen` / `eisenToHeeg3` is a norm- and multiplication-preserving bijection onto `EisenInt`;
- Bridges directly to `eisenModelB_all_six_units_global_classification` (ALL `6` units global
  classification, `3` of which converge uniquely to `{0}`) and `eisenCollatz_cycle_classification`. -/
theorem heeg3_C6_eisenstein_bridge :
    ((heegMul 3 (0, 1) (1, 0) = (0, 1) ∧ heegMul 3 (0, 1) (0, 1) = (-1, 1) ∧
      heegMul 3 (0, 1) (-1, 1) = (-1, 0) ∧ heegMul 3 (0, 1) (-1, 0) = (0, -1) ∧
      heegMul 3 (0, 1) (0, -1) = (1, -1) ∧ heegMul 3 (0, 1) (1, -1) = (1, 0)) ∧
      (∀ u z : ℤ × ℤ, heegNorm 3 u.1 u.2 = 1 →
        heegNorm 3 (heegMul 3 u z).1 (heegMul 3 u z).2 = heegNorm 3 z.1 z.2)) ∧
    (∀ z w : ℤ × ℤ,
      eisenToHeeg3 (heeg3ToEisen z) = z ∧
      heeg3ToEisen (eisenToHeeg3 (⟨z.1, z.2⟩)) = ⟨z.1, z.2⟩ ∧
      heegNorm 3 z.1 z.2 = (eisenNorm (heeg3ToEisen z) : ℤ) ∧
      heeg3ToEisen (heegMul 3 z w) = eisenMul (heeg3ToEisen z) (heeg3ToEisen w)) ∧
    ((∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧
        (EuclideanImaginaryQuadraticCollatz.eisenModelBStep ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EisenInt, ∀ p : ℕ, 0 < p → eisenCollatzIter p z = z → IsEisenFixedPoint z)) := by
  have heB := EuclideanImaginaryQuadraticCollatz.eisenModelB_all_six_units_global_classification
  have heA := eisenCollatz_cycle_classification
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun u z hu => by rw [heegNorm_mul, hu, one_mul]⟩, ?_, ⟨heB.1, heA.2⟩⟩
  intro z w
  refine ⟨by unfold eisenToHeeg3 heeg3ToEisen; ext <;> dsimp; omega,
    by unfold heeg3ToEisen eisenToHeeg3; ext <;> dsimp; omega, ?_, ?_⟩
  · rw [eisenNorm_cast]
    unfold heegNorm heeg3ToEisen
    dsimp only
    ring
  · unfold heeg3ToEisen heegMul eisenMul
    ext <;> dsimp only <;> ring

/-- Isomorphism between `(heegMul 7, heegNorm 7)` and `Z7Int`. -/
def heeg7ToZ7 (z : ℤ × ℤ) : EuclideanImaginaryQuadraticCollatz.Z7Int := ⟨z.1, z.2⟩

theorem heeg7_ring_bridge (z w : ℤ × ℤ) :
    heegNorm 7 z.1 z.2 =
      (EuclideanImaginaryQuadraticCollatz.z7Norm (heeg7ToZ7 z) : ℤ) ∧
    heeg7ToZ7 (heegMul 7 z w) =
      EuclideanImaginaryQuadraticCollatz.z7Mul (heeg7ToZ7 z) (heeg7ToZ7 w) := by
  constructor
  · rw [EuclideanImaginaryQuadraticCollatz.z7Norm_cast]
    unfold heegNorm heeg7ToZ7
    ring
  · unfold heegMul EuclideanImaginaryQuadraticCollatz.z7Mul heeg7ToZ7
    refine EuclideanImaginaryQuadraticCollatz.Z7Int.ext ?_ rfl
    dsimp only; ring

/-- Exact conjugate split-`2` prime divisibility in `ℤ[(1 + √-7)/2]`: `(1 - π) ∣ z ↔ 2 ∣ (z.a + z.b)`. -/
theorem z7PiConj_dvd_iff (z : EuclideanImaginaryQuadraticCollatz.Z7Int) :
    (∃ q : EuclideanImaginaryQuadraticCollatz.Z7Int,
      EuclideanImaginaryQuadraticCollatz.z7Mul ⟨1, -1⟩ q = z) ↔ (z.a + z.b) % 2 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    unfold EuclideanImaginaryQuadraticCollatz.z7Mul
    dsimp only
    omega
  · intro h
    refine ⟨⟨-z.b, (z.a + z.b) / 2⟩, ?_⟩
    unfold EuclideanImaginaryQuadraticCollatz.z7Mul
    ext <;> dsimp only <;> omega

/-- Conjugate split-`2` Collatz step dividing by `π' = 1 - π` (`N(π') = 2`) on `ℤ[(1 + √-7)/2]`. -/
def z7StepConj (u z : EuclideanImaginaryQuadraticCollatz.Z7Int) :
    EuclideanImaginaryQuadraticCollatz.Z7Int :=
  if (z.a + z.b) % 2 = 0 then ⟨-z.b, (z.a + z.b) / 2⟩
  else
    let w := EuclideanImaginaryQuadraticCollatz.z7Add
      (EuclideanImaginaryQuadraticCollatz.z7Mul u z)
      EuclideanImaginaryQuadraticCollatz.z7One
    ⟨-w.b, (w.a + w.b) / 2⟩

/-- Exact halving of norm when dividing by `π' = 1 - π`. -/
theorem two_mul_z7Norm_conjDiv {w : EuclideanImaginaryQuadraticCollatz.Z7Int}
    (h : (w.a + w.b) % 2 = 0) :
    2 * EuclideanImaginaryQuadraticCollatz.z7Norm ⟨-w.b, (w.a + w.b) / 2⟩ =
      EuclideanImaginaryQuadraticCollatz.z7Norm w := by
  zify
  rw [EuclideanImaginaryQuadraticCollatz.z7Norm_cast, EuclideanImaginaryQuadraticCollatz.z7Norm_cast]
  dsimp only
  have hdiv : 2 * ((w.a + w.b) / 2) = w.a + w.b := by omega
  have hid : 4 * ((-w.b) ^ 2 + (-w.b) * ((w.a + w.b) / 2) + 2 * ((w.a + w.b) / 2) ^ 2) =
      4 * w.b ^ 2 - 2 * w.b * (2 * ((w.a + w.b) / 2)) + 2 * (2 * ((w.a + w.b) / 2)) ^ 2 := by
    ring
  rw [hdiv] at hid
  linarith

theorem z7StepConj_mul {u : EuclideanImaginaryQuadraticCollatz.Z7Int} (hu : (u.a + u.b) % 2 ≠ 0)
    (z : EuclideanImaginaryQuadraticCollatz.Z7Int) :
    EuclideanImaginaryQuadraticCollatz.z7Mul ⟨1, -1⟩ (z7StepConj u z) =
      if (z.a + z.b) % 2 = 0 then z
      else EuclideanImaginaryQuadraticCollatz.z7Add
        (EuclideanImaginaryQuadraticCollatz.z7Mul u z)
        EuclideanImaginaryQuadraticCollatz.z7One := by
  unfold z7StepConj EuclideanImaginaryQuadraticCollatz.z7Mul
    EuclideanImaginaryQuadraticCollatz.z7Add EuclideanImaginaryQuadraticCollatz.z7One
  by_cases hz : (z.a + z.b) % 2 = 0
  · simp only [hz, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [hz, ↓reduceIte]
    have hsum : (u.a * z.a - 2 * u.b * z.b + 1 + (u.a * z.b + u.b * z.a + u.b * z.b)) % 2 = 0 := by
      have hfac : u.a * z.a - 2 * u.b * z.b + 1 + (u.a * z.b + u.b * z.a + u.b * z.b) =
          (u.a + u.b) * (z.a + z.b) - 2 * (u.b * z.b) + 1 := by ring
      rw [hfac]
      have hu1 : (u.a + u.b) % 2 = 1 := by omega
      have hz1 : (z.a + z.b) % 2 = 1 := by omega
      have hm : ((u.a + u.b) * (z.a + z.b)) % 2 = 1 := by rw [Int.mul_emod, hu1, hz1]; rfl
      omega
    ext <;> dsimp only <;> omega

theorem z7StepConj_unit_norm_lt {u z : EuclideanImaginaryQuadraticCollatz.Z7Int}
    (hu : EuclideanImaginaryQuadraticCollatz.z7Norm u = 1)
    (hz : 6 ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z) :
    EuclideanImaginaryQuadraticCollatz.z7Norm (z7StepConj u z) <
      EuclideanImaginaryQuadraticCollatz.z7Norm z := by
  have hucases : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ :=
    (EuclideanImaginaryQuadraticCollatz.z7Norm_eq_one_iff u).mp hu
  have hu_odd : (u.a + u.b) % 2 ≠ 0 := by rcases hucases with rfl | rfl <;> decide
  unfold z7StepConj
  by_cases hpar : (z.a + z.b) % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have h2 := two_mul_z7Norm_conjDiv hpar
    omega
  · simp only [hpar, ↓reduceIte]
    set w := EuclideanImaginaryQuadraticCollatz.z7Add
      (EuclideanImaginaryQuadraticCollatz.z7Mul u z)
      EuclideanImaginaryQuadraticCollatz.z7One
    have hmul := z7StepConj_mul hu_odd z
    simp only [hpar, ↓reduceIte] at hmul
    have hsum : (w.a + w.b) % 2 = 0 := (z7PiConj_dvd_iff w).mp ⟨z7StepConj u z, hmul⟩
    have h2 : 2 * EuclideanImaginaryQuadraticCollatz.z7Norm ⟨-w.b, (w.a + w.b) / 2⟩ =
        EuclideanImaginaryQuadraticCollatz.z7Norm w := two_mul_z7Norm_conjDiv hsum
    have hcs := EuclideanImaginaryQuadraticCollatz.z7Norm_add_sq_le
      (EuclideanImaginaryQuadraticCollatz.z7Mul u z)
      EuclideanImaginaryQuadraticCollatz.z7One
    have huz : EuclideanImaginaryQuadraticCollatz.z7Norm
        (EuclideanImaginaryQuadraticCollatz.z7Mul u z) =
        EuclideanImaginaryQuadraticCollatz.z7Norm z := by
      rw [EuclideanImaginaryQuadraticCollatz.z7Norm_mul, hu, one_mul]
    have hone : EuclideanImaginaryQuadraticCollatz.z7Norm
        EuclideanImaginaryQuadraticCollatz.z7One = 1 := rfl
    change 4 * (EuclideanImaginaryQuadraticCollatz.z7Norm
        (EuclideanImaginaryQuadraticCollatz.z7Mul u z) : ℤ) *
        (EuclideanImaginaryQuadraticCollatz.z7Norm
          EuclideanImaginaryQuadraticCollatz.z7One : ℤ) ≥
      ((EuclideanImaginaryQuadraticCollatz.z7Norm w : ℤ) -
        (EuclideanImaginaryQuadraticCollatz.z7Norm
          (EuclideanImaginaryQuadraticCollatz.z7Mul u z) : ℤ) -
        (EuclideanImaginaryQuadraticCollatz.z7Norm
          EuclideanImaginaryQuadraticCollatz.z7One : ℤ)) ^ 2 at hcs
    rw [huz, hone] at hcs
    simp only [Nat.cast_one, mul_one] at hcs
    by_contra hge
    have hzZ : (6 : ℤ) ≤ (EuclideanImaginaryQuadraticCollatz.z7Norm z : ℤ) := by omega
    have hdiff : (EuclideanImaginaryQuadraticCollatz.z7Norm z : ℤ) - 1 ≤
        (EuclideanImaginaryQuadraticCollatz.z7Norm w : ℤ) -
          (EuclideanImaginaryQuadraticCollatz.z7Norm z : ℤ) - 1 := by omega
    have hsq : ((EuclideanImaginaryQuadraticCollatz.z7Norm z : ℤ) - 1) ^ 2 ≤
        ((EuclideanImaginaryQuadraticCollatz.z7Norm w : ℤ) -
          (EuclideanImaginaryQuadraticCollatz.z7Norm z : ℤ) - 1) ^ 2 := by
      nlinarith only [hdiff, hzZ]
    nlinarith only [hsq, hcs, hzZ]

private def checkZ7Ball5Conj (u : EuclideanImaginaryQuadraticCollatz.Z7Int) (steps : ℕ) : Bool :=
  (List.range 5).all fun i =>
    (List.range 3).all fun j =>
      let z : EuclideanImaginaryQuadraticCollatz.Z7Int := ⟨(i : ℤ) - 2, (j : ℤ) - 1⟩
      if EuclideanImaginaryQuadraticCollatz.z7Norm z ≤ 5 then
        decide ((z7StepConj u)^[steps] z = ⟨0, 0⟩)
      else true

private theorem checkZ7Ball5Conj_sound (u : EuclideanImaginaryQuadraticCollatz.Z7Int) (steps : ℕ)
    (hcert : checkZ7Ball5Conj u steps = true)
    {z : EuclideanImaginaryQuadraticCollatz.Z7Int}
    (hz : EuclideanImaginaryQuadraticCollatz.z7Norm z ≤ 5) :
    (z7StepConj u)^[steps] z = ⟨0, 0⟩ := by
  obtain ⟨hb, ha⟩ := EuclideanImaginaryQuadraticCollatz.z7_coord_sq_le z
  have ha_bd : -2 ≤ z.a ∧ z.a ≤ 2 := by constructor <;> nlinarith
  have hb_bd : -1 ≤ z.b ∧ z.b ≤ 1 := by constructor <;> nlinarith
  let i : ℕ := (z.a + 2).toNat
  let j : ℕ := (z.b + 1).toNat
  have hi : i < 5 := by dsimp only [i]; omega
  have hj : j < 3 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 2, (j : ℤ) - 1⟩ : EuclideanImaginaryQuadraticCollatz.Z7Int) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp hcert i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte, decide_eq_true_eq] at hcell
  exact hcell

private theorem cert_z7conj_u1 : checkZ7Ball5Conj ⟨1, 0⟩ 10 = true := rfl
private theorem cert_z7conj_um1 : checkZ7Ball5Conj ⟨-1, 0⟩ 10 = true := rfl

/-- **`d = 7` Split-`2` Kleinian Dual Theorem**:
unifies `(2) = (w)(1 - w)`, BOTH norm-`2` steps `z7Step` (`π = w`) and conjugate `z7StepConj`
(`π' = 1 - w`) collapsing units `u = ±1` uniquely to `(0, 0)` across all of `ℤ[(1 + √-7)/2]`,
and exact `N = 4 = N(π)²` zero-drift criticality (`126`-, `52`-, `226`-cycles). -/
theorem heeg7_split2_dual_atlas :
    (EuclideanImaginaryQuadraticCollatz.z7Mul
        EuclideanImaginaryQuadraticCollatz.z7Pi ⟨1, -1⟩ = ⟨2, 0⟩ ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 6 ∧
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 6 ∧
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 10 ∧
        (z7StepConj ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 10 ∧
        (z7StepConj ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩)) ∧
    ((∀ u : ℤ, u % 2 ≠ 0 → u ^ 2 ≠ 4) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨1, 1⟩) ⟨11, -26⟩ 126 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨-1, -1⟩) ⟨5, 0⟩ 52 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 226) := by
  have hu := EuclideanImaginaryQuadraticCollatz.z7_unit_global_classification
  have hc := EuclideanImaginaryQuadraticCollatz.z7_critical_norm4_giant_cycles
  have hz := EuclideanImaginaryQuadraticCollatz.z7_exact_zero_drift_criticality_vs_int
  refine ⟨⟨EuclideanImaginaryQuadraticCollatz.z7_two_splits, hu.2.1, hu.2.2, ?_, ?_⟩,
    ⟨hz.1, hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (z7StepConj ⟨1, 0⟩) EuclideanImaginaryQuadraticCollatz.z7Norm 5
      (fun w hw => z7StepConj_unit_norm_lt rfl (by omega)) z
    exact ⟨10 + k, by omega, by
      rw [Function.iterate_add_apply]
      exact checkZ7Ball5Conj_sound ⟨1, 0⟩ 10 cert_z7conj_u1 h5⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (z7StepConj ⟨-1, 0⟩) EuclideanImaginaryQuadraticCollatz.z7Norm 5
      (fun w hw => z7StepConj_unit_norm_lt rfl (by omega)) z
    exact ⟨10 + k, by omega, by
      rw [Function.iterate_add_apply]
      exact checkZ7Ball5Conj_sound ⟨-1, 0⟩ 10 cert_z7conj_um1 h5⟩

end PerRingDynamics

/-!
## §3. Master Stark–Heegner Complete Lattice & Prime-Splitting Capstone
-/

section MasterCapstone

/-- **Master Capstone Theorem (`stark_heegner_complete_lattice_and_prime_splitting_master`)**:
Unifies ALL NINE class-number-`1` imaginary quadratic fields on strictly standard Lean foundations:
1. **`d = 1` (`ℤ[i]`) & `d = 2` (`ℤ[√-2]`)**: `2` ramifies (`N = 2`), `3` inert in `ℤ[i]` (`∀ z, gaussNorm z ≠ 3`),
   contractive `(1+i)/2` vs expansive `(1+2i)/(1+i)` Terras density-`1` escape, plus `ℤ[√-2]` unit
   global classification, chiral `13`- vs `3`-cycle asymmetry, & `(√-2)`-adic Terras density `1`;
2. **Complete Odd Stark–Heegner Splitting Lattice (`d ∈ {3, 7, 11, 19, 43, 67, 163}`)**: exact `mod 2`
   inertness (`↔ d % 8 = 3`) vs split (`↔ d % 8 = 7`, `d = 7`), exact `mod 3` inertness (`↔ d % 3 = 1`,
   `d ∈ {7, 19, 43, 67, 163}`) vs split (`d = 11`) vs ramified (`d = 3`), and universal minimum
   non-integer norms `{1, 2, 3, 5, 11, 17, 41}`;
3. **`d = 3`, `d = 7`, `d = 11`, and `d = 163` Dynamics**:
   - `d = 3`: `C_6` unit orbit closure & `O_{-3} ≃ EisenInt` global classification;
   - `d = 7`: split-`2` dual `z7Step` & `z7StepConj` global unit collapse + `N = 4` zero-drift `126`/`52`/`226`-cycles;
   - `d = 11`: unique inert-`2` + split-`3` field (`min_non_ℤ = 3 < 4` vs `> 4` for `{19, 43, 67, 163}`),
     Model A (`π = ω`, `N = 3`) vs Model B (`π = 2`, `4` norm-`3` champions) & `11 < nCritUniformMod3 < 13`;
   - `d = 163`: Euler floor `41` (zero prime norms `< 41`), global `mod 2` unit classification on the
     `17`-point `ball41`, supercritical `u = w` (`N = 41 > 4`) universal growth & `60`-step escape (`N > 10^{36}`),
     and certified `2`/`5`/`3`/`16`/`19`-cycles (`u = ±3`). -/
theorem stark_heegner_complete_lattice_and_prime_splitting_master :
    -- 1. d = 1 (Z[i]) & d = 2 (Z[sqrt(-2)])
    ((∀ z : GaussInt, gaussNorm z ≠ 3) ∧
      gaussNorm gaussPi = 2 ∧
      (∀ z : GaussInt, ∃ k : ℕ, k ≤ 3 * Nat.log 2 (gaussNorm z + 1) + 18 ∧
        (gaussContractiveIter k z = ⟨0, 0⟩ ∨ gaussContractiveIter k z = ⟨0, 1⟩) ∧
        gaussNorm (gaussContractiveIter k z) ≤ 2) ∧
      (∀ k : ℕ, Function.Bijective (fun idx : Fin (2 ^ k) => gaussExpWord k (gaussRes k idx))) ∧
      sn2Norm ⟨0, 1⟩ = 2 ∧
      (∀ z : SqrtNeg2Int, ∃ k : ℕ, k ≤ sn2Norm z + 5 ∧
        (EuclideanImaginaryQuadraticCollatz.sn2Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.sn2Step ⟨1, 1⟩) ⟨7, -4⟩ 13 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.sn2Step ⟨1, -1⟩) ⟨1, 0⟩ 3) ∧
    -- 2. Universal odd Stark-Heegner splitting laws mod 2 & mod 3
    ((∀ d : ℤ, d % 4 = 3 → ((∀ x y : ℤ, heegNorm d x y % 2 = 0 → 2 ∣ x ∧ 2 ∣ y) ↔ d % 8 = 3)) ∧
      (∀ d : ℤ, d % 4 = 3 → ((∀ x y : ℤ, heegNorm d x y % 3 = 0 → 3 ∣ x ∧ 3 ∣ y) ↔ d % 3 = 1)) ∧
      oddHeegnerDiscs.map (fun d => (1 + d) / 4) = [1, 2, 3, 5, 11, 17, 41] ∧
      heegNorm 7 0 1 = 2 ∧
      (heegNorm 3 (-1) 2 = 3 ∧ heegMul 3 (-1, 2) (-1, 2) = (-3, 0)) ∧
      (heegNorm 11 0 1 = 3 ∧ heegNorm 11 (-1) 1 = 3 ∧ heegMul 11 (0, 1) (1, -1) = (3, 0))) ∧
    -- 3. d = 3, 7, 11, 163 Collatz dynamics
    ((∀ z w : ℤ × ℤ, heegNorm 3 z.1 z.2 = (eisenNorm (heeg3ToEisen z) : ℤ) ∧
        heeg3ToEisen (heegMul 3 z w) = eisenMul (heeg3ToEisen z) (heeg3ToEisen w)) ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 6 ∧
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EuclideanImaginaryQuadraticCollatz.Z7Int, ∃ k,
        k ≤ EuclideanImaginaryQuadraticCollatz.z7Norm z + 10 ∧
        (z7StepConj ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle
        (EuclideanImaginaryQuadraticCollatz.z7Step ⟨1, 1⟩) ⟨11, -26⟩ 126 ∧
      (∀ d ∈ oddHeegnerDiscs, (d % 8 = 3 ∧ d % 3 = 2) ↔ d = 11) ∧
      (∀ d ∈ ([19, 43, 67, 163] : List ℤ), ∀ x y : ℤ, y ≠ 0 → 4 < heegNorm d x y) ∧
      (∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℤ),
        ∀ x y : ℤ, heegNorm 163 x y ≠ p) ∧
      (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ heegNorm163N z + 4 ∧ (heegStep163Mod2 (-1, 0))^[k] z = (0, 0)) ∧
      ((heegStep163Mod2 (0, 1))^[60] (0, 1) = (-803235893314605869, -236881342041318767) ∧
        (10 : ℤ) ^ 36 < heegNorm 163 (-803235893314605869) (-236881342041318767)) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (heegStep163Mod2 (-3, 0)) (7, 3) 19) := by
  have hq := quadratic_integer_collatz_trichotomy
  have heu := EuclideanImaginaryQuadraticCollatz.euclidean_imaginary_quadratic_collatz_atlas_master
  have hs := stark_heegner_seven_discs_splitting_classification
  refine ⟨⟨hq.2.2.2.1, rfl, hq.2.2.2.2.1, hq.2.2.2.2.2.1, rfl,
      heu.2.1.2.1, heu.2.1.2.2.2.2.1, heu.2.1.2.2.2.2.2.1⟩,
    ⟨fun _ hd => heeg_mod2_inert_iff hd, fun _ hd => heeg_mod3_inert_iff hd,
      hs.1.2.1, rfl, hs.2.2.1, hs.2.2.2.1⟩,
    ⟨fun z w => ⟨(heeg3_C6_eisenstein_bridge.2.1 z w).2.2.1,
        (heeg3_C6_eisenstein_bridge.2.1 z w).2.2.2⟩,
      heeg7_split2_dual_atlas.1.2.1, heeg7_split2_dual_atlas.1.2.2.2.1,
      heeg7_split2_dual_atlas.2.2.1,
      heeg11_unique_inert2_split3_and_contrast.1,
      heeg11_unique_inert2_split3_and_contrast.2.1.2,
      euler_163_norm_ge_41.2.2,
      heeg163_units_global_classification.2.1,
      heegStep163Mod2_w_supercritical_escape.2.2,
      heeg163_certified_cycles.2.2.2.2⟩⟩

end MasterCapstone

end StarkHeegnerCompleteLatticeAndPrimeSplittingDuality
end
