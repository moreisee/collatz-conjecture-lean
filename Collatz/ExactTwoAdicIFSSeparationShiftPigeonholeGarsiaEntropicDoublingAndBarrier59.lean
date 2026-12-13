module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Collatz.WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
public import Collatz.UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase 25 Pillar 3 — Batch 35 (`100%` Pure Theory, ZERO Finite Tables, ZERO Measure Theory,
# ZERO Calculus, ZERO `ℂ`!): Exact `2`-Adic IFS Separation Theorem (`[MO3B]`), `1`-Line `v_min = 1`
# Entropy Inequality & `5x + 1`/`7x + 1` Garsia Singularity, `SHIFT` Single-Generator Collision
# Taxonomy & `3`-Line Pigeonhole Garsia Collapse (`[MP3B/MQ3B]`), Exact `2`-Line Entropic
# Additive-Doubling & Ruzsa-Difference Reduction of Stage `647` (`[MP3A/MT3/MU3A]`), &
# Unconditional All-`r` Pure-Wavelet `L^∞` Non-Contraction Formal Barrier `#59` (`[MO3A]`)

This module (`100%` pure theory, ZERO finite tables, ZERO measure theory, ZERO calculus, ZERO `ℂ`)
establishes four Pillar 3 theorems with `0%` overlap with Pillar 1 Milestone Wave 34:

1. **`§1` (`[MO3B] + [MP3B] + [MQ3B]` Exact `2`-Adic IFS Separation, Geometric Entropy Inequality,
   `5x + 1`/`7x + 1` Garsia Singularity, & `3`-Line Pigeonhole Garsia Collapse of `SHIFT`)**:
   - **Exact `2`-Adic IFS Separation Theorem**: For EVERY odd `q`, EVERY `k : ℕ`, and EVERY `v_min ≥ 1`
     (`TRUE` & `V ≥ 2`), even the `ℚ`-translation map `v ↦ ifsWordTrans q v = ifsWordNum q v / 2^(ifsWordSum v)`
     is **100% INJECTIVE** (`0` overlaps!) via pure-`ℕ` iterative `2`-adic parity extraction;
   - **Exact `1`-Line `v_min = 1` Entropy Inequality & Zero-Calculus Strict Monotonicity**:
     `geomEntropy p = (1/p) log(1/p) - (1/p - 1) log(1/p - 1) ≤ (1/p) log 2` (strict `<` for `p ≠ 1/2`,
     unique equality `2 log 2` at `p = 1/2`), strictly decreasing on `(0, 1)`, giving the `+26.2%`
     `3x + 1` super-entropic surplus `geomEntropy (pWeightQ 3 γ) ≥ 2 log 2 > log 3` for ALL `γ ≤ 1`;
   - **Exact `5x + 1` `4`-Threshold Phase Diagram & `5x + 1`/`7x + 1` Garsia Singularity**:
     Exact closed forms `1 / pWeightQ q γ = 1 + q^(1 - γ)` and `(1 - pWeightQ q γ) / pWeightQ q γ = q^(1 - γ)`,
     strict `5x + 1` ordering `gammaLInfQ 5 < gammaCritQ 5 < 4/5 < 81/100 < gammaNyquistQ 5` with
     `geomEntropy (pWeightQ 5 (4/5)) > log 5 > geomEntropy (pWeightQ 5 γ)` for ALL `γ ≥ 81/100`,
     `7x + 1` bracket `geomEntropy (pWeightQ 7 (3/5)) > log 7 > geomEntropy (pWeightQ 7 γ)` for ALL `γ ≥ 5/8`,
     and universal `γ = 1` singularity `2 log 2 / log q < 1` for EVERY `q ≥ 5`;
   - **`SHIFT` (`v_min = 0`) Sharp Collision Taxonomy, Exponential Multiplicity, & `3`-Line Pigeonhole
     Garsia Collapse**: ZERO `SHIFT` translation collisions for `k ≤ 2` and ZERO full-map collisions for
     `k ≤ 3` (all `v ∈ ℕ^k`!), sharp `k = 3` translation family `(c, 4, 0) ~ (c + 2, 1, 0)` (`t = 7 / 2^(c+2)`),
     sharp `k = 4` full-map family `(c, 4, 0, d) ~ (c + 2, 1, 0, d + 1)` (`S = c + d + 4, N = 28 · 2^d + 27`),
     exponential fiber multiplicity `≥ 2^m` at length `4 m`, exact `3`-line Pigeonhole Numerator Bound
     `(q - 2) * ifsWordNum q v ≤ 2^M * (q^k - 2^k)`, map-count & Shannon-entropy collapse `≤ log q`,
     and universal `SHIFT` Nyquist threshold `gammaShiftNyquistQ q = 1 - log(log_2 q) / log q`!

2. **`§2` (`[MP3A / MO3B(2) / MT3 / MU3A]` Pure-`ℝ` Discrete Fourier Convolution `L^2`-Flattening &
   Exact `2`-Line Entropic Additive-Doubling / Ruzsa-Difference Reduction of Stage `647`)**:
   - Pure-`ℝ` DFT `(dftCos, dftSin, dftMagSq)` on `ZMod N` (ZERO `ℂ`!), exact character orthogonality,
     exact Parseval, exact convolution-multiplication for BOTH `convAdd` (`X + X'`) and symmetric
     `convSub` (`X - X'`, non-negative real spectrum `dftCos = dftMagSq ≥ 0, dftSin = 0`), and
     4-line Rényi-2 / Jensen bound `discKLUnif N ν ≤ Real.log (N * ∑ ν(x)^2)`;
   - Exact `3`-fiber martingale invariance of `muZ γ L`, giving the exact Bourgain–Gamburd shell identity
     `(3 ^ L) * ∑ z, (convAdd (3^L) (muZ γ L) (muZ γ L) z)^2 = 1 + ∑_{j=1}^L primFourierShell4 j (muZ γ j)`
     (and identically for `convSub`);
   - **Exact `2`-Line Entropic Additive-Doubling & Ruzsa-Difference Reduction of Stage `647`**:
     `shannonH γ L + log(3/2) = entropicDoubling3 γ L + D_KL(μ_L * μ_L ∥ U_L) ≤ entropicDoubling3 γ L + log(1 + ∑_{j=1}^L S_4(j))`
     and `shannonH γ L + log(3/2) = ruzsaDist3 γ L + D_KL(μ_L * μ̃_L ∥ U_L) ≤ ruzsaDist3 γ L + log(1 + ∑_{j=1}^L S_4(j))`,
     exact `[MU3A]` fiber increment `H(X_{L+1}) - H(X_L) = log 3 - fwdKL γ (L + 1)`, AND direct wiring
     into Stage `647`'s `one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges`
     (bounded entropic doubling OR Ruzsa distance + Bourgain–Gamburd `∑ S_4(j) ≤ C_4` ⇒ `kappaQ → +∞`!).

3. **`§3` (`[MO3A]` FORMAL BARRIER `#59` — Unconditional All-`r`, All-`p ∈ (0, 1)` Pure-Wavelet `L^∞`
   Non-Contraction, Powered Directly by `§1`'s Exact `2`-Adic IFS Separation Theorem!)**:
   - Exact adjoint `(stepAdjP3, iterAdjP3)` of `(syrStepLP3, syrIterP3)` and exact `3`-point dual
     variational pure-wavelet `L^∞` norm formula `fiberSpread3 L W = sup_{f ∈ W_L, ‖f‖_∞ ≤ 1} |⟨W, f⟩|`;
   - Exact universal `r = 1` formula `syrStepLP3 1 p L (indU3 L) 2 = 3 p (1 + (1 - p)^2) / (1 - (1 - p)^6) > 1`
     for EVERY `p ∈ (0, 1)` and EVERY `L ≥ 1` (`= 4800/3367 > 142/100` at `p = 1/4`, `γ = 0.00`!);
   - Exact `3`-line pigeonhole `‖T^r(1_{U_3})‖_∞ ≥ 2 / (2 - p) > 1` for ALL `r ≥ 1, p ∈ (0, 1), L ≥ 1`;
   - **UNCONDITIONAL ALL-`r`, ALL-`p ∈ (0, 1)` BARRIER `#59`**: combining `§1`'s Exact `2`-Adic IFS
     Separation Theorem with the `D`-truncated backward-tree union bound, proves for EVERY `r ≥ 1`,
     EVERY `p ∈ (0, 1)` (even `γ = 0.00` where `3 p = 3/4 < 1`!), and EVERY `ε > 0`, for ALL
     sufficiently large `L`, there exist `u ∈ U_3(L + r)` and a pure level-`L` wavelet `f ∈ W_L`
     (`‖f‖_∞ ≤ 1`) with `2 / (2 - p) - ε ≤ (syrIterP3 1 p L r f) u` (in particular strictly `> 1`)!

4. **`§4`**: Grand Capstone Master Theorem unifying `§§1–3`.
-/

namespace ExactTwoAdicIFSSeparationShiftPigeonholeGarsiaEntropicDoublingAndBarrier59

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
open WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
open UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals

/-! ============================================================================================
    §0. Public Definitions
    ============================================================================================ -/

/-- Total valuation sum `S_k(v) = ∑_{i < k} v_i` of a `k`-step IFS word `v : Fin k → ℕ`. -/
def ifsWordSum : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => ifsWordSum (fun i => v i.castSucc) + v (Fin.last _)

/-- Exact `k`-step odd-`q` IFS affine translation numerator `N_k^{(q)}(v) = ∑_{j < k} q^j 2^{S_k - S_{j+1}}`. -/
def ifsWordNum (q : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, v => 2 ^ (v (Fin.last k)) * ifsWordNum q (fun i => v i.castSucc) + q ^ k

/-- Exact `ℚ`-valued `k`-step odd-`q` IFS affine translation `t_q(v) = N_k^{(q)}(v) / 2^{S_k(v)}`. -/
def ifsWordTrans (q : ℕ) {k : ℕ} (v : Fin k → ℕ) : ℚ :=
  (ifsWordNum q v : ℚ) / (2 : ℚ) ^ (ifsWordSum v)

/-- Tail sum `S_k - S_{j+1} = ∑_{i > j} v_i` of a `k`-step IFS word `v : Fin k → ℕ`. -/
def ifsTailSum {k : ℕ} (v : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i : Fin k, if j.val < i.val then v i else 0

/-- Geometric symbol entropy `H(v_1) = (-p log p - (1 - p) log(1 - p)) / p` for `p ∈ (0, 1)`. -/
noncomputable def geomEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / p

/-- Universal odd-`q` `L^∞` criticality threshold `1 - log(q - 1) / log q`. -/
noncomputable def gammaLInfQ (q : ℕ) : ℝ :=
  1 - Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)

/-- Universal odd-`q` `v_min = 1` Nyquist drift threshold `1 - log(log_2 q - 1) / log q` (`q ≥ 5`). -/
noncomputable def gammaNyquistQ (q : ℕ) : ℝ :=
  1 - Real.log (Real.log (q : ℝ) / Real.log 2 - 1) / Real.log (q : ℝ)

/-- Universal odd-`q` `SHIFT` (`v_min = 0`) Nyquist threshold `g_S(q) = 1 - log(log_2 q) / log q`. -/
noncomputable def gammaShiftNyquistQ (q : ℕ) : ℝ :=
  1 - Real.log (Real.log (q : ℝ) / Real.log 2) / Real.log (q : ℝ)

/-- Pure-`ℝ` discrete Fourier cosine coefficient on `ZMod N`. -/
noncomputable def dftCos (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  ∑ x : ZMod N, f x * Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))

/-- Pure-`ℝ` discrete Fourier sine coefficient on `ZMod N`. -/
noncomputable def dftSin (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  ∑ x : ZMod N, f x * Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))

/-- Pure-`ℝ` discrete Fourier squared magnitude `|f̂(ξ)|^2 = dftCos^2 + dftSin^2` on `ZMod N`. -/
noncomputable def dftMagSq (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  (dftCos N f ξ) ^ 2 + (dftSin N f ξ) ^ 2

/-- Additive self/cross-convolution `(f * g)(z) = ∑_x f(x) g(z - x)` (`Law(X + Y)`) on `ZMod N`. -/
noncomputable def convAdd (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x : ZMod N, f x * g (z - x)

/-- Difference convolution `(f * g̃)(z) = ∑_x f(x) g(x - z)` (`Law(X - Y)`) on `ZMod N`. -/
noncomputable def convSub (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x : ZMod N, f x * g (x - z)

/-- Discrete Shannon entropy `H(ν) = -∑_x ν(x) log ν(x)` on `ZMod N`. -/
noncomputable def discEntropy (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) : ℝ :=
  -∑ x : ZMod N, if ν x = 0 then 0 else ν x * Real.log (ν x)

/-- Discrete KL divergence `D_KL(ν ∥ U_N) = log N - H(ν)` to uniform on `ZMod N`. -/
noncomputable def discKLUnif (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) : ℝ :=
  Real.log (N : ℝ) - discEntropy N ν

/-- Level-`L` Perron probability measure `μ_L` on `ZMod (3 ^ L)` (`0` on `3 ∣ x`, `piZ γ L x.val` on `U_3(L)`). -/
noncomputable def muZ (γ : ℝ) (L : ℕ) (x : ZMod (3 ^ L)) : ℝ :=
  if x.val % 3 = 0 then 0 else piZ γ L x.val

/-- Level-`j` primitive `ℓ^4` Fourier shell energy `S_4(j) = ∑_{3 ∤ ξ} |μ̂_j(ξ)|^4` on `ZMod (3 ^ j)`. -/
noncomputable def primFourierShell4 (j : ℕ) (μ : ZMod (3 ^ j) → ℝ) : ℝ :=
  ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ j))).filter (fun ξ => ξ.val % 3 ≠ 0),
    (dftMagSq (3 ^ j) μ ξ) ^ 2

/-- Entropic additive-doubling gap `Δ_dbl(γ, L) = H(X_L + X'_L) - H(X_L)` on `ZMod (3 ^ L)`. -/
noncomputable def entropicDoubling3 (γ : ℝ) (L : ℕ) : ℝ :=
  discEntropy (3 ^ L) (convAdd (3 ^ L) (muZ γ L) (muZ γ L)) - discEntropy (3 ^ L) (muZ γ L)

/-- Entropic Ruzsa difference distance `d_R(γ, L) = H(X_L - X'_L) - H(X_L)` on `ZMod (3 ^ L)`. -/
noncomputable def ruzsaDist3 (γ : ℝ) (L : ℕ) : ℝ :=
  discEntropy (3 ^ L) (convSub (3 ^ L) (muZ γ L) (muZ γ L)) - discEntropy (3 ^ L) (muZ γ L)

/-- Unit-set indicator `1_{U_3(L)}` on `ZMod (3 ^ L)`. -/
noncomputable def indU3 (L : ℕ) (x : ZMod (3 ^ L)) : ℝ :=
  if x.val % 3 = 0 then 0 else 1

/-- `r`-step iterated `p`-deformed Syracuse transfer operator `T^r` from `ZMod (3 ^ L)` to `ZMod (3 ^ (L + r))`. -/
noncomputable def syrIterP3 (v_min : ℕ) (p : ℝ) (L : ℕ) :
    (r : ℕ) → (ZMod (3 ^ L) → ℝ) → (ZMod (3 ^ (L + r)) → ℝ)
  | 0, f => f
  | r + 1, f => syrStepLP3 v_min p (L + r) (syrIterP3 v_min p L r f)

/-- Exact transpose adjoint `T^*` of `syrStepLP3 v_min p k`. -/
noncomputable def stepAdjP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (w : ZMod (3 ^ (k + 1)) → ℝ)
    (x : ZMod (3 ^ k)) : ℝ :=
  ∑ y : ZMod (3 ^ (k + 1)), w y * syrStepLP3 v_min p k (fun z => if z = x then 1 else 0) y

/-- Exact `r`-step transpose adjoint `(T^r)^*` of `syrIterP3 v_min p L r`. -/
noncomputable def iterAdjP3 (v_min : ℕ) (p : ℝ) (L : ℕ) :
    (r : ℕ) → (ZMod (3 ^ (L + r)) → ℝ) → (ZMod (3 ^ L) → ℝ)
  | 0, w => w
  | r + 1, w => iterAdjP3 v_min p L r (stepAdjP3 v_min p (L + r) w)

/-- Pure level-`L` wavelet predicate `W_L`: supported on `U_3(L)` with zero sum on every `3`-fiber. -/
def IsPureWavelet3 (L : ℕ) (f : ZMod (3 ^ L) → ℝ) : Prop :=
  (∀ x : ZMod (3 ^ L), x.val % 3 = 0 → f x = 0) ∧
  (∀ w : ZMod (3 ^ (L - 1)),
    ∑ j ∈ Finset.range 3, f (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) = 0)

/-- Exact dual variational pure-wavelet `L^∞` norm functional `∑_{rad ∈ U_3(L-1)} (max_j W - min_j W)`. -/
noncomputable def fiberSpread3 (L : ℕ) (W : ZMod (3 ^ L) → ℝ) : ℝ :=
  ∑ w : ZMod (3 ^ (L - 1)),
    if w.val % 3 = 0 then 0
    else
      let a := W (((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)))
      let b := W (((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)))
      let c := W (((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)))
      max a (max b c) - min a (min b c)

/-! ============================================================================================
    §1. `[MO3B / MP3B / MQ3B]` Exact `2`-Adic IFS Separation Theorem, Geometric Entropy
        Inequality, `5x + 1`/`7x + 1` Garsia Singularity, & `3`-Line Pigeonhole Garsia Collapse
    ============================================================================================ -/

private lemma odd_mul_two_pow_eq_b35 {a b c d : ℕ}
    (ha : a % 2 = 1) (hc : c % 2 = 1) (h : a * 2 ^ b = c * 2 ^ d) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ d = 2 ^ (d - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      have h' : a * 2 ^ b = (c * 2 ^ (d - b)) * 2 ^ b := by rw [h, hpow, mul_assoc]
      have heq : a = c * 2 ^ (d - b) := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) b) h'
      have h2dvd : 2 ∣ 2 ^ (d - b) := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨t, ht⟩
      have hev : a = 2 * (c * t) := by rw [ht] at heq; linarith only [heq]
      omega
    · have hpow : 2 ^ b = 2 ^ (b - d) * 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
      have h' : (a * 2 ^ (b - d)) * 2 ^ d = c * 2 ^ d := by rw [← h, hpow, mul_assoc]
      have heq : a * 2 ^ (b - d) = c := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) d) h'
      have h2dvd : 2 ∣ 2 ^ (b - d) := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨t, ht⟩
      have hev : c = 2 * (a * t) := by rw [ht] at heq; linarith only [heq]
      omega
  subst hbd
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) b) h, rfl⟩

private lemma ifsWordNum_odd_b35 {q : ℕ} (hq : q % 2 = 1) :
    ∀ {k : ℕ} (v : Fin (k + 1) → ℕ), (∀ i, 1 ≤ v i) → ifsWordNum q v % 2 = 1 := by
  have hqpow : ∀ n : ℕ, q ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  intro k v hv
  unfold ifsWordNum
  have h2dvd : 2 ∣ 2 ^ (v (Fin.last k)) := dvd_pow_self 2 (by have := hv (Fin.last k); omega)
  rcases h2dvd with ⟨t, ht⟩
  have hev : 2 ^ v (Fin.last k) * ifsWordNum q (fun i => v i.castSucc) =
      2 * (t * ifsWordNum q (fun i => v i.castSucc)) := by rw [ht]; ring
  rw [hev, Nat.add_mod, hqpow k]; omega

private lemma ifsWordTrans_inj_b35 {q : ℕ} (hq : q % 2 = 1) :
    ∀ {k : ℕ} (v w : Fin k → ℕ), (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) →
      ifsWordTrans q v = ifsWordTrans q w → v = w := by
  intro k
  induction k with
  | zero =>
    intro v w _ _ _
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro v w hv hw htr
    unfold ifsWordTrans at htr
    have h2v : ((2 : ℚ) ^ ifsWordSum v) ≠ 0 := by positivity
    have h2w : ((2 : ℚ) ^ ifsWordSum w) ≠ 0 := by positivity
    rw [div_eq_div_iff h2v h2w] at htr
    have hnat : ifsWordNum q v * 2 ^ ifsWordSum w = ifsWordNum q w * 2 ^ ifsWordSum v := by
      exact_mod_cast htr
    obtain ⟨hnum, hsum⟩ := odd_mul_two_pow_eq_b35 (ifsWordNum_odd_b35 hq v hv)
      (ifsWordNum_odd_b35 hq w hw) hnat
    -- Wait: `odd_mul_two_pow_eq_b35` gave `hnum : N v = N w` and `hsum : S w = S v`!
    cases k with
    | zero =>
      have hlast : v (Fin.last 0) = w (Fin.last 0) := by
        simp only [ifsWordSum, zero_add] at hsum; exact hsum.symm
      funext i
      have hi : i = Fin.last 0 := by ext; simp
      rw [hi]; exact hlast
    | succ m =>
      set v' : Fin (m + 1) → ℕ := fun i => v i.castSucc
      set w' : Fin (m + 1) → ℕ := fun i => w i.castSucc
      have hv' : ∀ i, 1 ≤ v' i := fun i => hv i.castSucc
      have hw' : ∀ i, 1 ≤ w' i := fun i => hw i.castSucc
      have hnum' : 2 ^ v (Fin.last (m + 1)) * ifsWordNum q v' =
          2 ^ w (Fin.last (m + 1)) * ifsWordNum q w' := Nat.add_right_cancel hnum
      rw [mul_comm (2 ^ v (Fin.last (m + 1))), mul_comm (2 ^ w (Fin.last (m + 1)))] at hnum'
      obtain ⟨hNp, hlast⟩ := odd_mul_two_pow_eq_b35 (ifsWordNum_odd_b35 hq v' hv')
        (ifsWordNum_odd_b35 hq w' hw') hnum'
      have hSp : ifsWordSum v' = ifsWordSum w' := by
        simp only [ifsWordSum] at hsum
        change ifsWordSum w' + w (Fin.last (m + 1)) = ifsWordSum v' + v (Fin.last (m + 1)) at hsum
        omega
      have htr' : ifsWordTrans q v' = ifsWordTrans q w' := by
        unfold ifsWordTrans; rw [hNp, hSp]
      have hprev : v' = w' := ih v' w' hv' hw' htr'
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j; exact congrFun hprev j

private lemma ifsWordSum_cons_b35 {k : ℕ} (a : ℕ) (v : Fin k → ℕ) :
    ifsWordSum (Fin.cons a v) = a + ifsWordSum v := by
  induction k with
  | zero =>
    simp [ifsWordSum, Fin.last]
  | succ k ih =>
    have hinit : (fun i : Fin (k + 1) => (Fin.cons a v : Fin (k + 2) → ℕ) i.castSucc) =
        (Fin.cons a (fun i : Fin k => v i.castSucc) : Fin (k + 1) → ℕ) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hlast : (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = v (Fin.last k) := by
      change (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last k).succ = v (Fin.last k)
      simp
    change ifsWordSum (fun i : Fin (k + 1) => (Fin.cons a v : Fin (k + 2) → ℕ) i.castSucc) +
      (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last (k + 1)) =
      a + (ifsWordSum (fun i : Fin k => v i.castSucc) + v (Fin.last k))
    rw [hinit, hlast, ih]; ring

private lemma ifsWordNum_cons_b35 (q : ℕ) {k : ℕ} (a : ℕ) (v : Fin k → ℕ) :
    ifsWordNum q (Fin.cons a v) = 2 ^ ifsWordSum v + q * ifsWordNum q v := by
  induction k with
  | zero =>
    simp [ifsWordNum, ifsWordSum]
  | succ k ih =>
    have hinit : (fun i : Fin (k + 1) => (Fin.cons a v : Fin (k + 2) → ℕ) i.castSucc) =
        (Fin.cons a (fun i : Fin k => v i.castSucc) : Fin (k + 1) → ℕ) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hlast : (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = v (Fin.last k) := by
      change (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last k).succ = v (Fin.last k)
      simp
    change 2 ^ (Fin.cons a v : Fin (k + 2) → ℕ) (Fin.last (k + 1)) *
        ifsWordNum q (fun i : Fin (k + 1) => (Fin.cons a v : Fin (k + 2) → ℕ) i.castSucc) + q ^ (k + 1) =
      2 ^ (ifsWordSum (fun i : Fin k => v i.castSucc) + v (Fin.last k)) +
        q * (2 ^ v (Fin.last k) * ifsWordNum q (fun i : Fin k => v i.castSucc) + q ^ k)
    rw [hinit, hlast, ih, pow_add, pow_succ']; ring

private lemma ifsWordNum_eq_tailSum_b35 (q : ℕ) :
    ∀ {k : ℕ} (v : Fin k → ℕ), ifsWordNum q v = ∑ j : Fin k, q ^ j.val * 2 ^ (ifsTailSum v j) := by
  intro k
  induction k with
  | zero => intro v; simp [ifsWordNum]
  | succ k ih =>
    intro v
    rw [Fin.sum_univ_castSucc]
    have hlast_tail : ifsTailSum v (Fin.last k) = 0 := by
      unfold ifsTailSum
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ¬ ((Fin.last k).val < i.val) := by
        simp only [Fin.val_last]; have := i.isLt; omega
      simp only [hi, ↓reduceIte]
    have hcast_tail : ∀ j : Fin k,
        ifsTailSum v j.castSucc = ifsTailSum (fun i : Fin k => v i.castSucc) j + v (Fin.last k) := by
      intro j
      unfold ifsTailSum
      rw [Fin.sum_univ_castSucc]
      have hjlt : j.castSucc.val < (Fin.last k).val := by simp [j.isLt]
      simp only [hjlt, ↓reduceIte]
      rfl
    rw [hlast_tail, pow_zero, mul_one]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsum : ∑ j : Fin k, q ^ j.val * 2 ^ ifsTailSum v j.castSucc =
        2 ^ v (Fin.last k) * ∑ j : Fin k, q ^ j.val * 2 ^ ifsTailSum (fun i : Fin k => v i.castSucc) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcast_tail j, pow_add]; ring
    rw [hsum, ← ih (fun i : Fin k => v i.castSucc)]
    rfl

private lemma geom_sum_q_two_b35 {q : ℕ} (hq : 3 ≤ q) :
    ∀ k : ℕ, 1 ≤ k → (q - 2) * ∑ j ∈ Finset.range k, q ^ j * 2 ^ (k - 1 - j) = q ^ k - 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ]
      have hsub : n + 1 + 1 - 1 - (n + 1) = 0 := by omega
      rw [hsub, pow_zero, mul_one]
      have hshift : ∑ j ∈ Finset.range (n + 1), q ^ j * 2 ^ (n + 1 + 1 - 1 - j) =
          2 * ∑ j ∈ Finset.range (n + 1), q ^ j * 2 ^ (n + 1 - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < n + 1 := Finset.mem_range.mp hj
        have hexp : n + 1 + 1 - 1 - j = (n + 1 - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm (q - 2) 2, mul_assoc, ih (by omega)]
      have hpow_le : 2 ^ (n + 1) ≤ q ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
      have hpow_le2 : 2 ^ (n + 1 + 1) ≤ q ^ (n + 1 + 1) := Nat.pow_le_pow_left (by omega) _
      have hq2 : 2 ≤ q := by omega
      zify [hq2, hpow_le, hpow_le2]
      rw [pow_succ (q : ℤ), pow_succ (2 : ℤ)]; ring

private lemma pigeonhole_ifsWordNum_bound_b35 {q k M : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (v : Fin k → ℕ) (hM : ∀ j : Fin k, ifsTailSum v j ≤ (k - 1 - j.val) + M) :
    (q - 2) * ifsWordNum q v ≤ 2 ^ M * (q ^ k - 2 ^ k) := by
  rw [ifsWordNum_eq_tailSum_b35]
  have hle : ∑ j : Fin k, q ^ j.val * 2 ^ ifsTailSum v j ≤
      2 ^ M * ∑ j ∈ Finset.range k, q ^ j * 2 ^ (k - 1 - j) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => 2 ^ M * (q ^ j * 2 ^ (k - 1 - j))) k]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp : 2 ^ ifsTailSum v j ≤ 2 ^ ((k - 1 - j.val) + M) := Nat.pow_le_pow_right (by decide) (hM j)
    rw [pow_add] at hp
    calc q ^ j.val * 2 ^ ifsTailSum v j
        ≤ q ^ j.val * (2 ^ (k - 1 - j.val) * 2 ^ M) := Nat.mul_le_mul_left _ hp
      _ = 2 ^ M * (q ^ j.val * 2 ^ (k - 1 - j.val)) := by ring
  calc (q - 2) * ∑ j : Fin k, q ^ j.val * 2 ^ ifsTailSum v j
      ≤ (q - 2) * (2 ^ M * ∑ j ∈ Finset.range k, q ^ j * 2 ^ (k - 1 - j)) := Nat.mul_le_mul_left _ hle
    _ = 2 ^ M * ((q - 2) * ∑ j ∈ Finset.range k, q ^ j * 2 ^ (k - 1 - j)) := by ring
    _ = 2 ^ M * (q ^ k - 2 ^ k) := by rw [geom_sum_q_two_b35 hq k hk]

private lemma pigeonhole_image_card_b35 {q k B M : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (W : Finset (Fin k → ℕ))
    (hB : ∀ v ∈ W, ifsWordSum v ≤ B)
    (hM : ∀ v ∈ W, ∀ j : Fin k, ifsTailSum v j ≤ (k - 1 - j.val) + M) :
    (W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card ≤
      (B + 1) * (2 ^ M * (q ^ k - 2 ^ k) / (q - 2) + 1) := by
  set Nmax := 2 ^ M * (q ^ k - 2 ^ k) / (q - 2)
  have hsub : W.image (fun v => (ifsWordSum v, ifsWordNum q v)) ⊆
      Finset.range (B + 1) ×ˢ Finset.range (Nmax + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (hB v hv), Nat.lt_succ_of_le ?_⟩
    have hnum := pigeonhole_ifsWordNum_bound_b35 hq hk v (hM v hv)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q - 2)).mpr (by rw [mul_comm]; exact hnum)
  calc (W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card
      ≤ (Finset.range (B + 1) ×ˢ Finset.range (Nmax + 1)).card := Finset.card_le_card hsub
    _ = (B + 1) * (Nmax + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

private lemma finset_shannon_entropy_le_log_card_b35 {α : Type*} [DecidableEq α]
    (S : Finset α) (μ : α → ℝ) (hnn : ∀ x ∈ S, 0 ≤ μ x) (hsum : ∑ x ∈ S, μ x = 1) :
    (-∑ x ∈ S, if μ x = 0 then 0 else μ x * Real.log (μ x)) ≤ Real.log (S.card : ℝ) := by
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum; norm_num at hsum
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hpt : ∀ x ∈ S, (if μ x = 0 then 0 else μ x * Real.log ((1 / (S.card : ℝ)) / μ x)) ≤
      (1 / (S.card : ℝ)) - μ x := by
    intro x hx
    by_cases hz : μ x = 0
    · simp only [hz, ↓reduceIte, sub_zero]; positivity
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < μ x := lt_of_le_of_ne (hnn x hx) (Ne.symm hz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hcard_pos) hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : μ x * (1 / (S.card : ℝ) / μ x - 1) = 1 / (S.card : ℝ) - μ x := by
        field_simp [ne_of_gt hpos, ne_of_gt hcard_pos]
      linarith only [hmul, hsimp]
  have htot := Finset.sum_le_sum hpt
  have hrhs : ∑ x ∈ S, ((1 / (S.card : ℝ)) - μ x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp [ne_of_gt hcard_pos]; ring
  have hlhs : ∑ x ∈ S, (if μ x = 0 then 0 else μ x * Real.log ((1 / (S.card : ℝ)) / μ x)) =
      -Real.log (S.card : ℝ) - ∑ x ∈ S, (if μ x = 0 then 0 else μ x * Real.log (μ x)) := by
    have hsplit : ∀ x ∈ S, (if μ x = 0 then 0 else μ x * Real.log ((1 / (S.card : ℝ)) / μ x)) =
        μ x * (-Real.log (S.card : ℝ)) - (if μ x = 0 then 0 else μ x * Real.log (μ x)) := by
      intro x hx
      by_cases hz : μ x = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        have hpos : 0 < μ x := lt_of_le_of_ne (hnn x hx) (Ne.symm hz)
        rw [Real.log_div (ne_of_gt (one_div_pos.mpr hcard_pos)) (ne_of_gt hpos),
          one_div, Real.log_inv]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith only [htot, hrhs, hlhs]

private lemma ifsWordSum_append_b35 {a b : ℕ} (v : Fin a → ℕ) (w : Fin b → ℕ) :
    ifsWordSum (Fin.append v w) = ifsWordSum v + ifsWordSum w := by
  induction b with
  | zero =>
    have heq : Fin.append v w = v := by
      funext i; change Fin.append v w (Fin.castAdd 0 i) = v i; exact Fin.append_left v w i
    simp [ifsWordSum, heq]
  | succ b ih =>
    change ifsWordSum (fun i : Fin (a + b) => Fin.append v w i.castSucc) +
        Fin.append v w (Fin.last (a + b)) =
      ifsWordSum v + (ifsWordSum (fun i : Fin b => w i.castSucc) + w (Fin.last b))
    have hinit : (fun i : Fin (a + b) => Fin.append v w i.castSucc) =
        Fin.append v (fun i : Fin b => w i.castSucc) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [Fin.append, Fin.addCases, Fin.castSucc_castAdd]
      · intro j; simp [Fin.append, Fin.addCases, Fin.castSucc_natAdd]
    have hlast : Fin.append v w (Fin.last (a + b)) = w (Fin.last b) := by
      have h1 : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := by ext; simp
      rw [h1]; exact Fin.append_right v w (Fin.last b)
    rw [hinit, hlast, ih]; ring

private lemma ifsWordNum_append_b35 (q : ℕ) {a b : ℕ} (v : Fin a → ℕ) (w : Fin b → ℕ) :
    ifsWordNum q (Fin.append v w) =
      2 ^ ifsWordSum w * ifsWordNum q v + q ^ a * ifsWordNum q w := by
  induction b with
  | zero =>
    have heq : Fin.append v w = v := by
      funext i; change Fin.append v w (Fin.castAdd 0 i) = v i; exact Fin.append_left v w i
    simp [ifsWordNum, ifsWordSum, heq]
  | succ b ih =>
    change 2 ^ Fin.append v w (Fin.last (a + b)) *
        ifsWordNum q (fun i : Fin (a + b) => Fin.append v w i.castSucc) + q ^ (a + b) =
      2 ^ (ifsWordSum (fun i : Fin b => w i.castSucc) + w (Fin.last b)) * ifsWordNum q v +
        q ^ a * (2 ^ w (Fin.last b) * ifsWordNum q (fun i : Fin b => w i.castSucc) + q ^ b)
    have hinit : (fun i : Fin (a + b) => Fin.append v w i.castSucc) =
        Fin.append v (fun i : Fin b => w i.castSucc) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [Fin.append, Fin.addCases, Fin.castSucc_castAdd]
      · intro j; simp [Fin.append, Fin.addCases, Fin.castSucc_natAdd]
    have hlast : Fin.append v w (Fin.last (a + b)) = w (Fin.last b) := by
      have h1 : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := by ext; simp
      rw [h1]; exact Fin.append_right v w (Fin.last b)
    rw [hinit, hlast, ih, pow_add, pow_add]; ring

private lemma shift_collision_taxonomy_and_exp_fiber_b35 :
    -- (1) Zero SHIFT translation collisions for k = 2 (unbounded ℕ!)
    (∀ v w : Fin 2 → ℕ, ifsWordTrans 3 v = ifsWordTrans 3 w → v = w) ∧
    -- (2) Zero SHIFT full-map collisions for k = 3 (unbounded ℕ!)
    (∀ v w : Fin 3 → ℕ, ifsWordSum v = ifsWordSum w → ifsWordNum 3 v = ifsWordNum 3 w → v = w) ∧
    -- (3) Sharp k = 3 SHIFT translation collision family `(c, 4, 0) ~ (c + 2, 1, 0)`
    (∀ c : ℕ,
      (![c, 4, 0] : Fin 3 → ℕ) ≠ ![c + 2, 1, 0] ∧
      ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = ifsWordTrans 3 (![c + 2, 1, 0] : Fin 3 → ℕ) ∧
      ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = 7 / (2 : ℚ) ^ (c + 2)) ∧
    -- (4) Sharp k = 4 SHIFT full-map collision family `(c, 4, 0, d) ~ (c + 2, 1, 0, d + 1)`
    (∀ c d : ℕ,
      (![c, 4, 0, d] : Fin 4 → ℕ) ≠ ![c + 2, 1, 0, d + 1] ∧
      ifsWordSum (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordSum (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
      ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordNum 3 (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
      ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = 28 * 2 ^ d + 27) ∧
    -- (5) Exponential SHIFT exact-map fiber multiplicity `≥ 2 ^ m` at length `4 * m`
    (∀ m : ℕ, ∃ S : Finset (Fin (4 * m) → ℕ), S.card = 2 ^ m ∧
      ∃ Sm Nm : ℕ, ∀ v ∈ S, ifsWordSum v = Sm ∧ ifsWordNum 3 v = Nm) := by
  have h2_inj : ∀ v w : Fin 2 → ℕ, ifsWordTrans 3 v = ifsWordTrans 3 w → v = w := by
    intro v w htr
    unfold ifsWordTrans at htr
    have h2v : ((2 : ℚ) ^ ifsWordSum v) ≠ 0 := by positivity
    have h2w : ((2 : ℚ) ^ ifsWordSum w) ≠ 0 := by positivity
    rw [div_eq_div_iff h2v h2w] at htr
    have hnat : ifsWordNum 3 v * 2 ^ ifsWordSum w = ifsWordNum 3 w * 2 ^ ifsWordSum v := by
      exact_mod_cast htr
    have hSv : ifsWordSum v = v 0 + v 1 := by simp [ifsWordSum, Fin.last]
    have hSw : ifsWordSum w = w 0 + w 1 := by simp [ifsWordSum, Fin.last]
    have hNv : ifsWordNum 3 v = 2 ^ v 1 + 3 := by simp [ifsWordNum, Fin.last]
    have hNw : ifsWordNum 3 w = 2 ^ w 1 + 3 := by simp [ifsWordNum, Fin.last]
    rw [hSv, hSw, hNv, hNw] at hnat
    have h1_eq : v 1 = w 1 ∧ v 0 = w 0 := by
      by_cases hv1 : v 1 = 0
      · by_cases hw1 : w 1 = 0
        · rw [hv1, hw1] at hnat
          simp only [pow_zero, add_zero] at hnat
          have hpow : 2 ^ w 0 = 2 ^ v 0 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hnat
          exact ⟨by omega, (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow).symm⟩
        · have hodd_w : (2 ^ w 1 + 3) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ w 1 := dvd_pow_self 2 hw1
            rcases h2d with ⟨t, ht⟩; rw [ht]; omega
          rw [hv1] at hnat
          simp only [pow_zero, add_zero] at hnat
          have hrew : (1 : ℕ) * 2 ^ (w 0 + w 1 + 2) = (2 ^ w 1 + 3) * 2 ^ v 0 := by
            rw [pow_add, one_mul, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]; exact hnat
          obtain ⟨h1, _⟩ := odd_mul_two_pow_eq_b35 (by decide) hodd_w hrew
          have hpos := Nat.one_le_pow (w 1) 2 (by decide)
          exfalso; omega
      · by_cases hw1 : w 1 = 0
        · have hodd_v : (2 ^ v 1 + 3) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ v 1 := dvd_pow_self 2 hv1
            rcases h2d with ⟨t, ht⟩; rw [ht]; omega
          rw [hw1] at hnat
          simp only [pow_zero, add_zero] at hnat
          have hrew : (2 ^ v 1 + 3) * 2 ^ w 0 = (1 : ℕ) * 2 ^ (v 0 + v 1 + 2) := by
            rw [pow_add, one_mul, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm (2 ^ (v 0 + v 1))]; exact hnat
          obtain ⟨h1, _⟩ := odd_mul_two_pow_eq_b35 hodd_v (by decide) hrew
          have hpos := Nat.one_le_pow (v 1) 2 (by decide)
          exfalso; omega
        · have hodd_v : (2 ^ v 1 + 3) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ v 1 := dvd_pow_self 2 hv1
            rcases h2d with ⟨t, ht⟩; rw [ht]; omega
          have hodd_w : (2 ^ w 1 + 3) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ w 1 := dvd_pow_self 2 hw1
            rcases h2d with ⟨t, ht⟩; rw [ht]; omega
          obtain ⟨hnum, hsum⟩ := odd_mul_two_pow_eq_b35 hodd_v hodd_w hnat
          have hp_eq : 2 ^ v 1 = 2 ^ w 1 := Nat.add_right_cancel hnum
          have hv1w1 : v 1 = w 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) hp_eq
          exact ⟨hv1w1, by omega⟩
    funext i; fin_cases i
    · exact h1_eq.2
    · exact h1_eq.1
  have h3_map_inj : ∀ v w : Fin 3 → ℕ,
      ifsWordSum v = ifsWordSum w → ifsWordNum 3 v = ifsWordNum 3 w → v = w := by
    intro v w hS hN
    have hSv : ifsWordSum v = v 0 + v 1 + v 2 := by simp [ifsWordSum, Fin.last]
    have hSw : ifsWordSum w = w 0 + w 1 + w 2 := by simp [ifsWordSum, Fin.last]
    have hNv : ifsWordNum 3 v = 2 ^ v 2 * (2 ^ v 1 + 3) + 9 := by simp [ifsWordNum, Fin.last]
    have hNw : ifsWordNum 3 w = 2 ^ w 2 * (2 ^ w 1 + 3) + 9 := by simp [ifsWordNum, Fin.last]
    rw [hSv, hSw] at hS; rw [hNv, hNw] at hN
    have hprod : (2 ^ v 1 + 3) * 2 ^ v 2 = (2 ^ w 1 + 3) * 2 ^ w 2 := by
      have h1 := Nat.add_right_cancel hN; linarith only [h1]
    have h12 : v 1 = w 1 ∧ v 2 = w 2 := by
      by_cases hv1 : v 1 = 0
      · by_cases hw1 : w 1 = 0
        · rw [hv1, hw1] at hprod; simp only [pow_zero] at hprod
          have hp := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hprod
          exact ⟨by omega, Nat.pow_right_injective (by decide : 2 ≤ 2) hp⟩
        · have hodd_w : (2 ^ w 1 + 3) % 2 = 1 := by
            rcases dvd_pow_self 2 hw1 with ⟨t, ht⟩; rw [ht]; omega
          rw [hv1] at hprod; simp only [pow_zero] at hprod
          have hrew : (1 : ℕ) * 2 ^ (v 2 + 2) = (2 ^ w 1 + 3) * 2 ^ w 2 := by
            rw [pow_add, one_mul, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]; exact hprod
          obtain ⟨h1, _⟩ := odd_mul_two_pow_eq_b35 (by decide) hodd_w hrew
          have hpos := Nat.one_le_pow (w 1) 2 (by decide)
          exfalso; omega
      · by_cases hw1 : w 1 = 0
        · have hodd_v : (2 ^ v 1 + 3) % 2 = 1 := by
            rcases dvd_pow_self 2 hv1 with ⟨t, ht⟩; rw [ht]; omega
          rw [hw1] at hprod; simp only [pow_zero] at hprod
          have hrew : (2 ^ v 1 + 3) * 2 ^ v 2 = (1 : ℕ) * 2 ^ (w 2 + 2) := by
            rw [pow_add, one_mul, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm (2 ^ w 2)]; exact hprod
          obtain ⟨h1, _⟩ := odd_mul_two_pow_eq_b35 hodd_v (by decide) hrew
          have hpos := Nat.one_le_pow (v 1) 2 (by decide)
          exfalso; omega
        · have hodd_v : (2 ^ v 1 + 3) % 2 = 1 := by
            rcases dvd_pow_self 2 hv1 with ⟨t, ht⟩; rw [ht]; omega
          have hodd_w : (2 ^ w 1 + 3) % 2 = 1 := by
            rcases dvd_pow_self 2 hw1 with ⟨t, ht⟩; rw [ht]; omega
          obtain ⟨h1, h2⟩ := odd_mul_two_pow_eq_b35 hodd_v hodd_w hprod
          exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_right_cancel h1), h2⟩
    funext i; fin_cases i
    · have h0 : v 0 = w 0 := by omega
      exact h0
    · exact h12.1
    · exact h12.2
  have hk3_fam : ∀ c : ℕ,
      (![c, 4, 0] : Fin 3 → ℕ) ≠ ![c + 2, 1, 0] ∧
      ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = ifsWordTrans 3 (![c + 2, 1, 0] : Fin 3 → ℕ) ∧
      ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = 7 / (2 : ℚ) ^ (c + 2) := by
    intro c
    have hne : (![c, 4, 0] : Fin 3 → ℕ) ≠ ![c + 2, 1, 0] := by
      intro h; have h0 := congrFun h 0; simp at h0
    have h1 : ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = 7 / (2 : ℚ) ^ (c + 2) := by
      unfold ifsWordTrans
      have hS : ifsWordSum (![c, 4, 0] : Fin 3 → ℕ) = c + 4 := by simp [ifsWordSum, Fin.last]
      have hN : ifsWordNum 3 (![c, 4, 0] : Fin 3 → ℕ) = 28 := by simp [ifsWordNum, Fin.last]
      rw [hS, hN, show c + 4 = (c + 2) + 2 by omega, pow_add]; push_cast; ring
    have h2 : ifsWordTrans 3 (![c + 2, 1, 0] : Fin 3 → ℕ) = 7 / (2 : ℚ) ^ (c + 2) := by
      unfold ifsWordTrans
      have hS : ifsWordSum (![c + 2, 1, 0] : Fin 3 → ℕ) = c + 3 := by simp [ifsWordSum, Fin.last]
      have hN : ifsWordNum 3 (![c + 2, 1, 0] : Fin 3 → ℕ) = 14 := by simp [ifsWordNum, Fin.last]
      rw [hS, hN, show c + 3 = (c + 2) + 1 by omega, pow_add]; push_cast; ring
    exact ⟨hne, by rw [h1, h2], h1⟩
  have hk4_fam : ∀ c d : ℕ,
      (![c, 4, 0, d] : Fin 4 → ℕ) ≠ ![c + 2, 1, 0, d + 1] ∧
      ifsWordSum (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordSum (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
      ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordNum 3 (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
      ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = 28 * 2 ^ d + 27 := by
    intro c d
    have hne : (![c, 4, 0, d] : Fin 4 → ℕ) ≠ ![c + 2, 1, 0, d + 1] := by
      intro h; have h0 := congrFun h 0; simp at h0
    have hS1 : ifsWordSum (![c, 4, 0, d] : Fin 4 → ℕ) = c + 4 + d := by
      simp [ifsWordSum, Fin.last]
    have hS2 : ifsWordSum (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) = c + 4 + d := by
      simp [ifsWordSum, Fin.last]; omega
    have hN1 : ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = 28 * 2 ^ d + 27 := by
      simp [ifsWordNum, Fin.last]; ring
    have hN2 : ifsWordNum 3 (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) = 28 * 2 ^ d + 27 := by
      simp [ifsWordNum, Fin.last, pow_succ]; ring
    exact ⟨hne, by rw [hS1, hS2], by rw [hN1, hN2], hN1⟩
  have hexp : ∀ m : ℕ, ∃ S : Finset (Fin (4 * m) → ℕ), S.card = 2 ^ m ∧
      ∃ Sm Nm : ℕ, ∀ v ∈ S, ifsWordSum v = Sm ∧ ifsWordNum 3 v = Nm := by
    intro m
    set b0 : Fin 4 → ℕ := ![0, 4, 0, 0]
    set b1 : Fin 4 → ℕ := ![2, 1, 0, 1]
    have hbS : ifsWordSum b0 = 4 ∧ ifsWordSum b1 = 4 := by
      constructor <;> simp [b0, b1, ifsWordSum, Fin.last]
    have hbN : ifsWordNum 3 b0 = 55 ∧ ifsWordNum 3 b1 = 55 := by
      constructor <;> simp [b0, b1, ifsWordNum, Fin.last]
    -- Build the injective encoding `enc : (Fin m → Bool) → (Fin (4 * m) → ℕ)` inductively
    have hrec : ∀ n : ℕ, ∃ (enc : (Fin n → Bool) → (Fin (4 * n) → ℕ)) (Sn Nn : ℕ),
        Function.Injective enc ∧ ∀ bits, ifsWordSum (enc bits) = Sn ∧ ifsWordNum 3 (enc bits) = Nn := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ => Fin.elim0, 0, 0, ?_, fun _ => ⟨rfl, rfl⟩⟩
        intro a b _; funext i; exact Fin.elim0 i
      | succ n ih =>
        obtain ⟨enc, Sn, Nn, hinj, hSN⟩ := ih
        set enc' : (Fin (n + 1) → Bool) → (Fin (4 * (n + 1)) → ℕ) := fun bits =>
          Fin.append (enc (fun i : Fin n => bits i.castSucc))
            (if bits (Fin.last n) then b1 else b0)
        refine ⟨enc', Sn + 4, 2 ^ 4 * Nn + 3 ^ (4 * n) * 55, ?_, ?_⟩
        · intro x y hxy
          have hlast : x (Fin.last n) = y (Fin.last n) := by
            have h0 := congrFun hxy (Fin.natAdd (4 * n) (0 : Fin 4))
            dsimp only [enc'] at h0
            have h0x := Fin.append_right (enc (fun i : Fin n => x i.castSucc))
              (if x (Fin.last n) then b1 else b0) (0 : Fin 4)
            have h0y := Fin.append_right (enc (fun i : Fin n => y i.castSucc))
              (if y (Fin.last n) then b1 else b0) (0 : Fin 4)
            have h0' : (if x (Fin.last n) then b1 else b0) (0 : Fin 4) =
                (if y (Fin.last n) then b1 else b0) (0 : Fin 4) := h0x.symm.trans (h0.trans h0y)
            cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n)
            · rfl
            · rw [hx, hy] at h0'; simp [b0, b1] at h0'
            · rw [hx, hy] at h0'; simp [b0, b1] at h0'
            · rfl
          have hinit_eq : enc (fun i : Fin n => x i.castSucc) = enc (fun i : Fin n => y i.castSucc) := by
            funext j
            have hj := congrFun hxy (Fin.castAdd 4 j)
            dsimp only [enc'] at hj
            have hjx := Fin.append_left (enc (fun i : Fin n => x i.castSucc))
              (if x (Fin.last n) then b1 else b0) j
            have hjy := Fin.append_left (enc (fun i : Fin n => y i.castSucc))
              (if y (Fin.last n) then b1 else b0) j
            exact hjx.symm.trans (hj.trans hjy)
          have hinit := hinj hinit_eq
          funext i
          refine Fin.lastCases hlast (fun j => congrFun hinit j) i
        · intro bits
          dsimp only [enc']
          rw [ifsWordSum_append_b35, ifsWordNum_append_b35, (hSN _).1, (hSN _).2]
          cases bits (Fin.last n) <;> simp [hbS.1, hbS.2, hbN.1, hbN.2]
    obtain ⟨enc, Sm, Nm, hinj, hSN⟩ := hrec m
    refine ⟨Finset.univ.image enc, ?_, Sm, Nm, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨bits, _, rfl⟩
      exact hSN bits
  exact ⟨h2_inj, h3_map_inj, hk3_fam, hk4_fam, hexp⟩

private lemma geomEntropy_eq_mu_form_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomEntropy p = (1 / p) * Real.log (1 / p) - (1 / p - 1) * Real.log (1 / p - 1) := by
  unfold geomEntropy
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hmu : 1 / p - 1 = (1 - p) / p := by field_simp [ne_of_gt hp0]
  rw [hmu, one_div, Real.log_inv, Real.log_div (ne_of_gt h1p) (ne_of_gt hp0)]
  field_simp [ne_of_gt hp0]; ring

private lemma geomEntropy_le_inv_mul_log2_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomEntropy p ≤ (1 / p) * Real.log 2 ∧
    (p ≠ 1 / 2 → geomEntropy p < (1 / p) * Real.log 2) ∧
    geomEntropy (1 / 2) = 2 * Real.log 2 := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hkey : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) =
      p * (geomEntropy p - (1 / p) * Real.log 2) := by
    unfold geomEntropy
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp0),
      one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1p)]
    field_simp [ne_of_gt hp0]; ring
  have hle1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
  have hle2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
  have hsum_le : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left hle1 (le_of_lt hp0)
    have hb := mul_le_mul_of_nonneg_left hle2 (le_of_lt h1p)
    have hsimp : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
      field_simp [ne_of_gt hp0, ne_of_gt h1p]; ring
    linarith only [ha, hb, hsimp]
  refine ⟨?_, ?_, ?_⟩
  · have hpm : p * (geomEntropy p - (1 / p) * Real.log 2) ≤ 0 := by linarith only [hkey, hsum_le]
    nlinarith only [hp0, hpm]
  · intro hne
    have h1ne : 1 / (2 * p) ≠ 1 := by
      intro heq; apply hne
      have : 2 * p = 1 := by field_simp [ne_of_gt hp0] at heq; linarith only [heq]
      linarith only [this]
    have hlt1 := Real.log_lt_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity) h1ne
    have ha := mul_lt_mul_of_pos_left hlt1 hp0
    have hb := mul_le_mul_of_nonneg_left hle2 (le_of_lt h1p)
    have hsimp : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
      field_simp [ne_of_gt hp0, ne_of_gt h1p]; ring
    have hpm : p * (geomEntropy p - (1 / p) * Real.log 2) < 0 := by linarith only [hkey, ha, hb, hsimp]
    nlinarith only [hp0, hpm]
  · unfold geomEntropy
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring

private lemma t_mul_log_secant_bounds_b35 {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (y - x) * (Real.log x + 1) < y * Real.log y - x * Real.log x ∧
    y * Real.log y - x * Real.log x < (y - x) * (Real.log y + 1) := by
  have hy : 0 < y := lt_trans hx hxy
  have h1 : x / y ≠ 1 := by
    intro h; have : x = y := by field_simp [ne_of_gt hy] at h; linarith only [h]
    linarith only [hxy, this]
  have h2 : y / x ≠ 1 := by
    intro h; have : y = x := by field_simp [ne_of_gt hx] at h; linarith only [h]
    linarith only [hxy, this]
  have hlt1 := Real.log_lt_sub_one_of_pos (div_pos hx hy) h1
  have hlt2 := Real.log_lt_sub_one_of_pos (div_pos hy hx) h2
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at hlt1
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at hlt2
  have hm1 := mul_lt_mul_of_pos_left hlt1 hy
  have hm2 := mul_lt_mul_of_pos_left hlt2 hx
  have hs1 : y * (x / y - 1) = x - y := by field_simp [ne_of_gt hy]
  have hs2 : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx]
  constructor
  · nlinarith only [hm1, hs1]
  · nlinarith only [hm2, hs2]

private lemma geomEntropy_strictAnti_b35 {p1 p2 : ℝ} (hp1 : 0 < p1) (h12 : p1 < p2) (hp2 : p2 < 1) :
    geomEntropy p2 < geomEntropy p1 := by
  have hp2_0 : 0 < p2 := lt_trans hp1 h12
  have hp1_1 : p1 < 1 := lt_trans h12 hp2
  rw [geomEntropy_eq_mu_form_b35 hp1 hp1_1, geomEntropy_eq_mu_form_b35 hp2_0 hp2]
  set b := 1 / p1
  set a := 1 / p2
  have ha1 : 1 < a := by rw [one_lt_div hp2_0]; exact hp2
  have hab : a < b := one_div_lt_one_div_of_lt hp1 h12
  have ha0 : 0 < a - 1 := by linarith only [ha1]
  have hb0 : 0 < b - 1 := by linarith only [ha1, hab]
  have ha_pos : 0 < a := by linarith only [ha1]
  have hb_pos : 0 < b := by linarith only [ha1, hab]
  by_cases hmid : a ≤ b - 1
  · have hL := (t_mul_log_secant_bounds_b35 ha0 (show a - 1 < a by linarith)).2
    have hR := (t_mul_log_secant_bounds_b35 hb0 (show b - 1 < b by linarith)).1
    have hlog : Real.log a ≤ Real.log (b - 1) := Real.log_le_log ha_pos hmid
    linarith only [hL, hR, hlog]
  · have hlt : b - 1 < a := lt_of_not_ge hmid
    have hL := (t_mul_log_secant_bounds_b35 ha0 (show a - 1 < b - 1 by linarith)).2
    have hR := (t_mul_log_secant_bounds_b35 ha_pos hab).1
    have hlog : Real.log (b - 1) < Real.log a := Real.log_lt_log hb0 hlt
    have hba : 0 < b - a := by linarith only [hab]
    have hdiff_eq : (b - 1) - (a - 1) = b - a := by ring
    rw [hdiff_eq] at hL
    nlinarith only [hL, hR, hlog, hba]

private lemma pWeightQ_exact_inv_b35 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    1 / pWeightQ q γ = 1 + (q : ℝ) ^ (1 - γ) ∧
    (1 - pWeightQ q γ) / pWeightQ q γ = (q : ℝ) ^ (1 - γ) ∧
    0 < pWeightQ q γ ∧ pWeightQ q γ < 1 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h20 : (0 : ℝ) < 2 := by norm_num
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos h20 _
  have hpowq : (0 : ℝ) < (q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hq0 _
  have hfac : ((q : ℝ) / 2) ^ γ / (q : ℝ) = (2 : ℝ) ^ (-γ) / (q : ℝ) ^ (1 - γ) := by
    rw [Real.div_rpow (le_of_lt hq0) (le_of_lt h20), Real.rpow_neg (le_of_lt h20),
      Real.rpow_sub hq0, Real.rpow_one]
    field_simp [ne_of_gt hq0, ne_of_gt (Real.rpow_pos_of_pos h20 γ), ne_of_gt (Real.rpow_pos_of_pos hq0 γ)]
  have hp_eq : pWeightQ q γ = 1 / (1 + (q : ℝ) ^ (1 - γ)) := by
    unfold pWeightQ hValQ
    rw [hfac]
    have hden1 : (2 : ℝ) ^ (-γ) + (2 : ℝ) ^ (-γ) / (q : ℝ) ^ (1 - γ) ≠ 0 := by positivity
    have hden2 : 1 + (q : ℝ) ^ (1 - γ) ≠ 0 := by positivity
    field_simp [ne_of_gt hpow2, ne_of_gt hpowq, hden1, hden2]; ring
  rw [hp_eq]
  have hden : (0 : ℝ) < 1 + (q : ℝ) ^ (1 - γ) := by positivity
  refine ⟨by field_simp [ne_of_gt hden], by field_simp [ne_of_gt hden]; ring,
    by positivity, by rw [div_lt_one hden]; linarith only [hpowq]⟩

private lemma pWeightQ_strictMono_b35 {q : ℕ} (hq : 3 ≤ q) {γ1 γ2 : ℝ} (h12 : γ1 < γ2) :
    pWeightQ q γ1 < pWeightQ q γ2 := by
  have h1 := pWeightQ_exact_inv_b35 hq γ1
  have h2 := pWeightQ_exact_inv_b35 hq γ2
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hrpow : (q : ℝ) ^ (1 - γ2) < (q : ℝ) ^ (1 - γ1) :=
    Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith only [h12])
  have hinv : 1 / pWeightQ q γ2 < 1 / pWeightQ q γ1 := by linarith only [h1.1, h2.1, hrpow]
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hinv h1.2.2.1) h2.2.2.1
  have hs1 : pWeightQ q γ2 * (pWeightQ q γ1 * (1 / pWeightQ q γ2)) = pWeightQ q γ1 := by
    field_simp [ne_of_gt h2.2.2.1]
  have hs2 : pWeightQ q γ2 * (pWeightQ q γ1 * (1 / pWeightQ q γ1)) = pWeightQ q γ2 := by
    field_simp [ne_of_gt h1.2.2.1]
  linarith only [hmul, hs1, hs2]

private lemma geomEntropy_rat_lt_log_iff_b35 {a b q : ℕ} (ha : 0 < a) (hab : a < b) (hq : 2 ≤ q) :
    (geomEntropy ((a : ℝ) / (b : ℝ)) < Real.log (q : ℝ) ↔
      b ^ b < q ^ a * a ^ a * (b - a) ^ (b - a)) ∧
    (Real.log (q : ℝ) < geomEntropy ((a : ℝ) / (b : ℝ)) ↔
      q ^ a * a ^ a * (b - a) ^ (b - a) < b ^ b) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_trans ha hab)
  have hbaR : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hsub : (1 : ℝ) - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hab)]; field_simp [ne_of_gt hbR]
  have hge : (a : ℝ) * geomEntropy ((a : ℝ) / (b : ℝ)) =
      Real.log ((b : ℝ) ^ b / ((a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a))) := by
    unfold geomEntropy
    rw [hsub, Real.log_div (ne_of_gt haR) (ne_of_gt hbR),
      Real.log_div (ne_of_gt hbaR) (ne_of_gt hbR),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt hab)]
    field_simp [ne_of_gt haR, ne_of_gt hbR]; ring
  have hqa : (a : ℝ) * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ a) := by rw [Real.log_pow]
  have hposL : (0 : ℝ) < (b : ℝ) ^ b / ((a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a)) := by positivity
  have hposR : (0 : ℝ) < (q : ℝ) ^ a := by positivity
  have hden : (0 : ℝ) < (a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a) := by positivity
  constructor
  · constructor
    · intro hlt
      have hm : (a : ℝ) * geomEntropy ((a : ℝ) / (b : ℝ)) < (a : ℝ) * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_left hlt haR
      rw [hge, hqa, Real.log_lt_log_iff hposL hposR, div_lt_iff₀ hden] at hm
      have hm' : ((b ^ b : ℕ) : ℝ) < ((q ^ a * a ^ a * (b - a) ^ (b - a) : ℕ) : ℝ) := by
        push_cast; linarith only [hm]
      exact_mod_cast hm'
    · intro hlt
      have hm' : ((b ^ b : ℕ) : ℝ) < ((q ^ a * a ^ a * (b - a) ^ (b - a) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have hm : Real.log ((b : ℝ) ^ b / ((a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a))) <
          Real.log ((q : ℝ) ^ a) := by
        rw [Real.log_lt_log_iff hposL hposR, div_lt_iff₀ hden]; push_cast at hm'; linarith only [hm']
      rw [← hge, ← hqa] at hm
      exact lt_of_mul_lt_mul_left hm (le_of_lt haR)
  · constructor
    · intro hlt
      have hm : (a : ℝ) * Real.log (q : ℝ) < (a : ℝ) * geomEntropy ((a : ℝ) / (b : ℝ)) :=
        mul_lt_mul_of_pos_left hlt haR
      rw [hge, hqa, Real.log_lt_log_iff hposR hposL, lt_div_iff₀ hden] at hm
      have hm' : ((q ^ a * a ^ a * (b - a) ^ (b - a) : ℕ) : ℝ) < ((b ^ b : ℕ) : ℝ) := by
        push_cast; linarith only [hm]
      exact_mod_cast hm'
    · intro hlt
      have hm' : ((q ^ a * a ^ a * (b - a) ^ (b - a) : ℕ) : ℝ) < ((b ^ b : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have hm : Real.log ((q : ℝ) ^ a) <
          Real.log ((b : ℝ) ^ b / ((a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a))) := by
        rw [Real.log_lt_log_iff hposR hposL, lt_div_iff₀ hden]; push_cast at hm'; linarith only [hm']
      rw [← hge, ← hqa] at hm
      exact lt_of_mul_lt_mul_left hm (le_of_lt haR)

private lemma rpow_rat_lt_rat_of_nat_b35 {q m n a b : ℕ} (hq : 0 < q) (hn : 0 < n) (hb : 0 < b)
    (h : q ^ m * b ^ n < a ^ n) :
    (q : ℝ) ^ ((m : ℝ) / (n : ℝ)) < (a : ℝ) / (b : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow (by omega)] at h; omega
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hnatR : (q : ℝ) ^ m * (b : ℝ) ^ n < (a : ℝ) ^ n := by exact_mod_cast h
  have hdiv : (q : ℝ) ^ m < ((a : ℝ) / (b : ℝ)) ^ n := by
    rw [div_pow, lt_div_iff₀ (pow_pos hbR n)]; exact hnatR
  have hrpow : ((q : ℝ) ^ ((m : ℝ) / (n : ℝ))) ^ n = (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hqR),
      div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  rw [← hrpow] at hdiv
  by_contra hge
  have hle : (a : ℝ) / (b : ℝ) ≤ (q : ℝ) ^ ((m : ℝ) / (n : ℝ)) := le_of_not_gt hge
  have hpow := pow_le_pow_left₀ (by positivity) hle n
  linarith only [hdiv, hpow]

private lemma rat_lt_rpow_rat_of_nat_b35 {q m n a b : ℕ} (hq : 0 < q) (hn : 0 < n) (hb : 0 < b)
    (h : a ^ n < q ^ m * b ^ n) :
    (a : ℝ) / (b : ℝ) < (q : ℝ) ^ ((m : ℝ) / (n : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hnatR : (a : ℝ) ^ n < (q : ℝ) ^ m * (b : ℝ) ^ n := by exact_mod_cast h
  have hdiv : ((a : ℝ) / (b : ℝ)) ^ n < (q : ℝ) ^ m := by
    rw [div_pow, div_lt_iff₀ (pow_pos hbR n)]; exact hnatR
  have hrpow : ((q : ℝ) ^ ((m : ℝ) / (n : ℝ))) ^ n = (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hqR),
      div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  rw [← hrpow] at hdiv
  by_contra hge
  have hle : (q : ℝ) ^ ((m : ℝ) / (n : ℝ)) ≤ (a : ℝ) / (b : ℝ) := le_of_not_gt hge
  have hpow := pow_le_pow_left₀ (by positivity) hle n
  linarith only [hdiv, hpow]

private lemma log_ratio_lt_rat_b35 {q a b : ℕ} (hq : 2 ≤ q) (hb : 0 < b) (h : q ^ b < 2 ^ a) :
    Real.log (q : ℝ) / Real.log 2 < (a : ℝ) / (b : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ hlog2 hbR]
  have hR : (q : ℝ) ^ b < (2 : ℝ) ^ a := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith only [hlog]

private lemma rat_lt_log_ratio_b35 {q a b : ℕ} (_hq : 2 ≤ q) (hb : 0 < b) (h : 2 ^ a < q ^ b) :
    (a : ℝ) / (b : ℝ) < Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ hbR hlog2]
  have hR : (2 : ℝ) ^ a < (q : ℝ) ^ b := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith only [hlog]

private lemma shift_nyquist_iff_b35 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    (1 - pWeightQ q γ) / pWeightQ q γ < Real.log (q : ℝ) / Real.log 2 ↔
      gammaShiftNyquistQ q < γ := by
  have hinv := (pWeightQ_exact_inv_b35 hq γ).2.1
  rw [hinv]
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlr : 0 < Real.log (q : ℝ) / Real.log 2 := div_pos hlogq hlog2
  unfold gammaShiftNyquistQ
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) hlr,
    Real.log_rpow (by positivity)]
  constructor
  · intro h
    have h1 : 1 - γ < Real.log (Real.log (q : ℝ) / Real.log 2) / Real.log (q : ℝ) :=
      (lt_div_iff₀ hlogq).mpr h
    linarith only [h1]
  · intro h
    have h1 : 1 - γ < Real.log (Real.log (q : ℝ) / Real.log 2) / Real.log (q : ℝ) := by
      linarith only [h]
    exact (lt_div_iff₀ hlogq).mp h1

private lemma garsia_phase_diagrams_and_shift_thresholds_b35 :
    -- (1) `3x + 1` super-entropic surplus for ALL `γ ≤ 1`
    (∀ γ : ℝ, γ ≤ 1 → Real.log 3 < geomEntropy (pWeightQ 3 γ) ∧
      2 * Real.log 2 ≤ geomEntropy (pWeightQ 3 γ)) ∧
    -- (2) `5x + 1` exact 4-threshold phase diagram & unconditional Garsia singularity `∀ γ ≥ 81/100`
    (gammaLInfQ 5 < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 5 : ℝ) ∧
      (81 / 100 : ℝ) < gammaNyquistQ 5 ∧
      Real.log 5 < geomEntropy (pWeightQ 5 (4 / 5)) ∧
      (∀ γ : ℝ, (81 / 100 : ℝ) ≤ γ → geomEntropy (pWeightQ 5 γ) < Real.log 5)) ∧
    -- (3) `7x + 1` Garsia singularity `∀ γ ≥ 5/8` & universal `γ = 1` singularity `∀ q ≥ 5`
    (Real.log 7 < geomEntropy (pWeightQ 7 (3 / 5)) ∧
      (∀ γ : ℝ, (5 / 8 : ℝ) ≤ γ → geomEntropy (pWeightQ 7 γ) < Real.log 7) ∧
      (∀ q : ℕ, 5 ≤ q → geomEntropy (pWeightQ q 1) / Real.log (q : ℝ) < 1)) ∧
    -- (4) Universal `SHIFT` Nyquist threshold `g_S(q)` characterization & brackets for `q = 3, 5, 7`
    ((∀ (q : ℕ) (γ : ℝ), 3 ≤ q →
        ((1 - pWeightQ q γ) / pWeightQ q γ < Real.log (q : ℝ) / Real.log 2 ↔
          gammaShiftNyquistQ q < γ)) ∧
      (11 / 20 : ℝ) < gammaShiftNyquistQ 3 ∧ gammaShiftNyquistQ 3 < 3 / 5 ∧
      (9 / 20 : ℝ) < gammaShiftNyquistQ 5 ∧ gammaShiftNyquistQ 5 < 1 / 2 ∧
      (9 / 20 : ℝ) < gammaShiftNyquistQ 7 ∧ gammaShiftNyquistQ 7 < 1 / 2) := by
  have hp1_eq : ∀ q : ℕ, 3 ≤ q → pWeightQ q 1 = 1 / 2 := by
    intro q hq
    have hinv := (pWeightQ_exact_inv_b35 hq 1).1
    rw [sub_self, Real.rpow_zero] at hinv
    have hp0 := (pWeightQ_exact_inv_b35 hq 1).2.2.1
    field_simp [ne_of_gt hp0] at hinv; linarith only [hinv]
  have h3_surplus : ∀ γ : ℝ, γ ≤ 1 → Real.log 3 < geomEntropy (pWeightQ 3 γ) ∧
      2 * Real.log 2 ≤ geomEntropy (pWeightQ 3 γ) := by
    intro γ hγ
    have h2l2 : geomEntropy (1 / 2) = 2 * Real.log 2 :=
      (geomEntropy_le_inv_mul_log2_b35 (p := 1 / 2) (by norm_num) (by norm_num)).2.2
    have hge : 2 * Real.log 2 ≤ geomEntropy (pWeightQ 3 γ) := by
      rw [← h2l2, ← hp1_eq 3 (by decide)]
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (geomEntropy_strictAnti_b35 (pWeightQ_exact_inv_b35 (by decide) γ).2.2.1
          (pWeightQ_strictMono_b35 (by decide) hlt) (pWeightQ_exact_inv_b35 (by decide) 1).2.2.2)
    have h34 : Real.log 3 < 2 * Real.log 2 := by
      have h : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; norm_num at h; exact h
    exact ⟨lt_of_lt_of_le h34 hge, hge⟩
  have h5_diag : gammaLInfQ 5 < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 5 : ℝ) ∧
      (81 / 100 : ℝ) < gammaNyquistQ 5 ∧
      Real.log 5 < geomEntropy (pWeightQ 5 (4 / 5)) ∧
      (∀ γ : ℝ, (81 / 100 : ℝ) ≤ γ → geomEntropy (pWeightQ 5 γ) < Real.log 5) := by
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hinf_crit : gammaLInfQ 5 < gammaCritQ 5 := by
      unfold gammaLInfQ gammaCritQ
      have h24 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      have h4 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
      have h2 : (4 : ℝ) / 2 = 2 := by norm_num
      rw [h4, h2]
      have hdiv := div_lt_div_of_pos_right h24 hlog5
      linarith only [hdiv]
    have hcrit_45 : gammaCritQ 5 < (4 / 5 : ℝ) := by
      unfold gammaCritQ
      have h2 : (((5 : ℕ) : ℝ) - 1) / 2 = 2 := by norm_num
      rw [h2]
      have h532 : Real.log 5 < 5 * Real.log 2 := by
        have h : Real.log (5 : ℝ) < Real.log ((2 : ℝ) ^ 5) := Real.log_lt_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at h; norm_num at h; exact h
      have hdiv : (1 / 5 : ℝ) < Real.log 2 / Real.log 5 := by
        rw [div_lt_div_iff₀ (by norm_num) hlog5]; linarith only [h532]
      linarith only [hdiv]
    have h81_nyq : (81 / 100 : ℝ) < gammaNyquistQ 5 := by
      unfold gammaNyquistQ
      have hlog52_lt : Real.log 5 / Real.log 2 < (7 : ℝ) / 3 :=
        log_ratio_lt_rat_b35 (by decide) (by decide) (by norm_num)
      have hlog52_gt : (2 : ℝ) < Real.log 5 / Real.log 2 := by
        have h := rat_lt_log_ratio_b35 (q := 5) (a := 2) (b := 1) (by decide) (by decide) (by norm_num)
        simpa using h
      have hpos_sub : 0 < Real.log 5 / Real.log 2 - 1 := by linarith only [hlog52_gt]
      have hrpow_gt : (4 : ℝ) / 3 < (5 : ℝ) ^ ((19 : ℝ) / 100) :=
        rat_lt_rpow_rat_of_nat_b35 (by decide) (by decide) (by decide) (by norm_num)
      have hlt_rpow : Real.log 5 / Real.log 2 - 1 < (5 : ℝ) ^ ((19 : ℝ) / 100) := by
        linarith only [hlog52_lt, hrpow_gt]
      have hlog_lt := Real.log_lt_log hpos_sub hlt_rpow
      rw [Real.log_rpow (by norm_num)] at hlog_lt
      have hdiv : Real.log (Real.log 5 / Real.log 2 - 1) / Real.log 5 < 19 / 100 := by
        rw [div_lt_iff₀ hlog5]; linarith only [hlog_lt]
      linarith only [hdiv]
    have h5_lo : Real.log 5 < geomEntropy (pWeightQ 5 (4 / 5)) := by
      have hr : (11 : ℝ) / 8 < (5 : ℝ) ^ ((1 : ℝ) / 5) := by
        simpa using rat_lt_rpow_rat_of_nat_b35 (q := 5) (m := 1) (n := 5) (a := 11) (b := 8)
          (by decide) (by decide) (by decide) (by norm_num)
      have hinv := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) (4 / 5)).1
      rw [show (1 : ℝ) - 4 / 5 = (1 : ℝ) / 5 by norm_num] at hinv
      have hp_lt : pWeightQ 5 (4 / 5) < (8 : ℝ) / 19 := by
        have hp0 := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) (4 / 5)).2.2.1
        have h1 : (19 : ℝ) / 8 < 1 / pWeightQ 5 (4 / 5) := by linarith only [hinv, hr]
        have hm := mul_lt_mul_of_pos_left h1 hp0
        have hs : pWeightQ 5 (4 / 5) * (1 / pWeightQ 5 (4 / 5)) = 1 := by field_simp [ne_of_gt hp0]
        linarith only [hm, hs]
      have hH_gt : Real.log 5 < geomEntropy ((8 : ℝ) / 19) :=
        ((geomEntropy_rat_lt_log_iff_b35 (by decide) (by decide) (by decide)).2).mpr (by norm_num)
      have hmono := geomEntropy_strictAnti_b35 (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) (4 / 5)).2.2.1
        hp_lt (by norm_num)
      linarith only [hH_gt, hmono]
    have h5_hi : ∀ γ : ℝ, (81 / 100 : ℝ) ≤ γ → geomEntropy (pWeightQ 5 γ) < Real.log 5 := by
      intro γ hγ
      have hr : (5 : ℝ) ^ ((19 : ℝ) / 100) < (34 : ℝ) / 25 :=
        rpow_rat_lt_rat_of_nat_b35 (by decide) (by decide) (by decide) (by norm_num)
      have hinv := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) (81 / 100)).1
      rw [show (1 : ℝ) - 81 / 100 = (19 : ℝ) / 100 by norm_num] at hinv
      have hp_gt : (25 : ℝ) / 59 < pWeightQ 5 (81 / 100) := by
        have hp0 := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) (81 / 100)).2.2.1
        have h1 : 1 / pWeightQ 5 (81 / 100) < (59 : ℝ) / 25 := by linarith only [hinv, hr]
        have hm := mul_lt_mul_of_pos_left h1 hp0
        have hs : pWeightQ 5 (81 / 100) * (1 / pWeightQ 5 (81 / 100)) = 1 := by field_simp [ne_of_gt hp0]
        linarith only [hm, hs]
      have hH_lt : geomEntropy ((25 : ℝ) / 59) < Real.log 5 :=
        ((geomEntropy_rat_lt_log_iff_b35 (by decide) (by decide) (by decide)).1).mpr (by norm_num)
      have hp_le : pWeightQ 5 (81 / 100) ≤ pWeightQ 5 γ := by
        rcases eq_or_lt_of_le hγ with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pWeightQ_strictMono_b35 (by decide) hlt)
      have hmono := geomEntropy_strictAnti_b35 (by norm_num : (0 : ℝ) < 25 / 59)
        (lt_of_lt_of_le hp_gt hp_le) (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 5) γ).2.2.2
      linarith only [hH_lt, hmono]
    exact ⟨hinf_crit, hcrit_45, h81_nyq, h5_lo, h5_hi⟩
  have h7_diag : Real.log 7 < geomEntropy (pWeightQ 7 (3 / 5)) ∧
      (∀ γ : ℝ, (5 / 8 : ℝ) ≤ γ → geomEntropy (pWeightQ 7 γ) < Real.log 7) ∧
      (∀ q : ℕ, 5 ≤ q → geomEntropy (pWeightQ q 1) / Real.log (q : ℝ) < 1) := by
    have h7_lo : Real.log 7 < geomEntropy (pWeightQ 7 (3 / 5)) := by
      have hr : (13 : ℝ) / 6 < (7 : ℝ) ^ ((2 : ℝ) / 5) :=
        rat_lt_rpow_rat_of_nat_b35 (by decide) (by decide) (by decide) (by norm_num)
      have hinv := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) (3 / 5)).1
      rw [show (1 : ℝ) - 3 / 5 = (2 : ℝ) / 5 by norm_num] at hinv
      have hp_lt : pWeightQ 7 (3 / 5) < (6 : ℝ) / 19 := by
        have hp0 := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) (3 / 5)).2.2.1
        have h1 : (19 : ℝ) / 6 < 1 / pWeightQ 7 (3 / 5) := by linarith only [hinv, hr]
        have hm := mul_lt_mul_of_pos_left h1 hp0
        have hs : pWeightQ 7 (3 / 5) * (1 / pWeightQ 7 (3 / 5)) = 1 := by field_simp [ne_of_gt hp0]
        linarith only [hm, hs]
      have hH_gt : Real.log 7 < geomEntropy ((6 : ℝ) / 19) :=
        ((geomEntropy_rat_lt_log_iff_b35 (by decide) (by decide) (by decide)).2).mpr (by norm_num)
      have hmono := geomEntropy_strictAnti_b35 (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) (3 / 5)).2.2.1
        hp_lt (by norm_num)
      linarith only [hH_gt, hmono]
    have h7_hi : ∀ γ : ℝ, (5 / 8 : ℝ) ≤ γ → geomEntropy (pWeightQ 7 γ) < Real.log 7 := by
      intro γ hγ
      have hr : (7 : ℝ) ^ ((3 : ℝ) / 8) < (25 : ℝ) / 12 :=
        rpow_rat_lt_rat_of_nat_b35 (by decide) (by decide) (by decide) (by norm_num)
      have hinv := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) (5 / 8)).1
      rw [show (1 : ℝ) - 5 / 8 = (3 : ℝ) / 8 by norm_num] at hinv
      have hp_gt : (12 : ℝ) / 37 < pWeightQ 7 (5 / 8) := by
        have hp0 := (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) (5 / 8)).2.2.1
        have h1 : 1 / pWeightQ 7 (5 / 8) < (37 : ℝ) / 12 := by linarith only [hinv, hr]
        have hm := mul_lt_mul_of_pos_left h1 hp0
        have hs : pWeightQ 7 (5 / 8) * (1 / pWeightQ 7 (5 / 8)) = 1 := by field_simp [ne_of_gt hp0]
        linarith only [hm, hs]
      have hH_lt : geomEntropy ((12 : ℝ) / 37) < Real.log 7 :=
        ((geomEntropy_rat_lt_log_iff_b35 (by decide) (by decide) (by decide)).1).mpr (by norm_num)
      have hp_le : pWeightQ 7 (5 / 8) ≤ pWeightQ 7 γ := by
        rcases eq_or_lt_of_le hγ with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pWeightQ_strictMono_b35 (by decide) hlt)
      have hmono := geomEntropy_strictAnti_b35 (by norm_num : (0 : ℝ) < 12 / 37)
        (lt_of_lt_of_le hp_gt hp_le) (pWeightQ_exact_inv_b35 (by decide : 3 ≤ 7) γ).2.2.2
      linarith only [hH_lt, hmono]
    have hq_all : ∀ q : ℕ, 5 ≤ q → geomEntropy (pWeightQ q 1) / Real.log (q : ℝ) < 1 := by
      intro q hq
      rw [hp1_eq q (by omega), (geomEntropy_le_inv_mul_log2_b35 (p := 1 / 2) (by norm_num) (by norm_num)).2.2]
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      rw [div_lt_one hlogq]
      have h4q : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
      have h : Real.log ((2 : ℝ) ^ 2) < Real.log (q : ℝ) := Real.log_lt_log (by norm_num) (by linarith)
      rw [Real.log_pow] at h; norm_num at h; exact h
    exact ⟨h7_lo, h7_hi, hq_all⟩
  have hshift_br : (11 / 20 : ℝ) < gammaShiftNyquistQ 3 ∧ gammaShiftNyquistQ 3 < 3 / 5 ∧
      (9 / 20 : ℝ) < gammaShiftNyquistQ 5 ∧ gammaShiftNyquistQ 5 < 1 / 2 ∧
      (9 / 20 : ℝ) < gammaShiftNyquistQ 7 ∧ gammaShiftNyquistQ 7 < 1 / 2 := by
    have hbr : ∀ (q : ℕ) (γ : ℝ), 3 ≤ q →
        (Real.log (q : ℝ) / Real.log 2 < (q : ℝ) ^ (1 - γ) → γ < gammaShiftNyquistQ q) ∧
        ((q : ℝ) ^ (1 - γ) < Real.log (q : ℝ) / Real.log 2 → gammaShiftNyquistQ q < γ) := by
      intro q γ hq
      have hinv := (pWeightQ_exact_inv_b35 hq γ).2.1
      have hiff := shift_nyquist_iff_b35 hq γ
      rw [hinv] at hiff
      refine ⟨fun hgt => ?_, fun hlt => hiff.mp hlt⟩
      by_contra hle
      have hge : gammaShiftNyquistQ q ≤ γ := le_of_not_gt hle
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlr : 0 < Real.log (q : ℝ) / Real.log 2 := div_pos hlogq hlog2
      have h1 := Real.log_lt_log hlr hgt
      rw [Real.log_rpow (by positivity)] at h1
      unfold gammaShiftNyquistQ at hge
      have h2 : Real.log (Real.log (q : ℝ) / Real.log 2) / Real.log (q : ℝ) < 1 - γ :=
        (div_lt_iff₀ hlogq).mpr h1
      linarith only [hge, h2]
    refine ⟨(hbr 3 (11 / 20) (by decide)).1 ?_, (hbr 3 (3 / 5) (by decide)).2 ?_,
      (hbr 5 (9 / 20) (by decide)).1 ?_, (hbr 5 (1 / 2) (by decide)).2 ?_,
      (hbr 7 (9 / 20) (by decide)).1 ?_, (hbr 7 (1 / 2) (by decide)).2 ?_⟩
    · rw [show (1 : ℝ) - 11 / 20 = (9 : ℝ) / 20 by norm_num]
      exact lt_trans (log_ratio_lt_rat_b35 (q := 3) (a := 8) (b := 5) (by decide) (by decide) (by norm_num))
        (rat_lt_rpow_rat_of_nat_b35 (q := 3) (m := 9) (n := 20) (a := 8) (b := 5) (by decide) (by decide) (by decide) (by norm_num))
    · rw [show (1 : ℝ) - 3 / 5 = (2 : ℝ) / 5 by norm_num]
      exact lt_trans (rpow_rat_lt_rat_of_nat_b35 (q := 3) (m := 2) (n := 5) (a := 11) (b := 7) (by decide) (by decide) (by decide) (by norm_num))
        (rat_lt_log_ratio_b35 (q := 3) (a := 11) (b := 7) (by decide) (by decide) (by norm_num))
    · rw [show (1 : ℝ) - 9 / 20 = (11 : ℝ) / 20 by norm_num]
      exact lt_trans (log_ratio_lt_rat_b35 (q := 5) (a := 7) (b := 3) (by decide) (by decide) (by norm_num))
        (rat_lt_rpow_rat_of_nat_b35 (q := 5) (m := 11) (n := 20) (a := 7) (b := 3) (by decide) (by decide) (by decide) (by norm_num))
    · rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num]
      exact lt_trans (by simpa using rpow_rat_lt_rat_of_nat_b35 (q := 5) (m := 1) (n := 2) (a := 9) (b := 4) (by decide) (by decide) (by decide) (by norm_num))
        (rat_lt_log_ratio_b35 (q := 5) (a := 9) (b := 4) (by decide) (by decide) (by norm_num))
    · rw [show (1 : ℝ) - 9 / 20 = (11 : ℝ) / 20 by norm_num]
      exact lt_trans (log_ratio_lt_rat_b35 (q := 7) (a := 17) (b := 6) (by decide) (by decide) (by norm_num))
        (rat_lt_rpow_rat_of_nat_b35 (q := 7) (m := 11) (n := 20) (a := 17) (b := 6) (by decide) (by decide) (by decide) (by norm_num))
    · rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num]
      exact lt_trans (by simpa using rpow_rat_lt_rat_of_nat_b35 (q := 7) (m := 1) (n := 2) (a := 11) (b := 4) (by decide) (by decide) (by decide) (by norm_num))
        (rat_lt_log_ratio_b35 (q := 7) (a := 11) (b := 4) (by decide) (by decide) (by norm_num))
  exact ⟨h3_surplus, h5_diag, h7_diag, ⟨fun q γ hq => shift_nyquist_iff_b35 hq γ, hshift_br⟩⟩

/-- **Theorem 1 (`§1`, `[MO3B] + [MP3B] + [MQ3B]` Exact `2`-Adic IFS Separation Theorem,
`1`-Line `v_min = 1` Entropy Inequality, `5x + 1`/`7x + 1` Garsia Singularity & `4`-Threshold Phase
Diagram, and `SHIFT` Collision Taxonomy + `3`-Line Pigeonhole Garsia Collapse)**. -/
theorem exact_two_adic_ifs_separation_garsia_singularity_and_shift_pigeonhole_collapse :
    -- (1) Exact 2-Adic IFS Separation (`∀ odd q, k, v_min ≥ 1`, ZERO translation or map overlaps!)
    (∀ (q k : ℕ), q % 2 = 1 → ∀ (v w : Fin k → ℕ),
      (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) → ifsWordTrans q v = ifsWordTrans q w → v = w) ∧
    -- (2) Exact 1-line `v_min = 1` entropy inequality `H(v_1) ≤ (1/p) log 2` & strict monotonicity
    ((∀ p : ℝ, 0 < p → p < 1 →
        geomEntropy p = (1 / p) * Real.log (1 / p) - (1 / p - 1) * Real.log (1 / p - 1) ∧
        geomEntropy p ≤ (1 / p) * Real.log 2 ∧
        (p ≠ 1 / 2 → geomEntropy p < (1 / p) * Real.log 2)) ∧
      geomEntropy (1 / 2) = 2 * Real.log 2 ∧
      (∀ p1 p2 : ℝ, 0 < p1 → p1 < p2 → p2 < 1 → geomEntropy p2 < geomEntropy p1)) ∧
    -- (3) `3x + 1` super-entropic surplus, `5x + 1` 4-threshold diagram, `7x + 1` & universal `q ≥ 5` singularity, & `g_S(q)`
    ((∀ γ : ℝ, γ ≤ 1 → Real.log 3 < geomEntropy (pWeightQ 3 γ) ∧
        2 * Real.log 2 ≤ geomEntropy (pWeightQ 3 γ)) ∧
      (gammaLInfQ 5 < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 5 : ℝ) ∧
        (81 / 100 : ℝ) < gammaNyquistQ 5 ∧
        Real.log 5 < geomEntropy (pWeightQ 5 (4 / 5)) ∧
        (∀ γ : ℝ, (81 / 100 : ℝ) ≤ γ → geomEntropy (pWeightQ 5 γ) < Real.log 5)) ∧
      (Real.log 7 < geomEntropy (pWeightQ 7 (3 / 5)) ∧
        (∀ γ : ℝ, (5 / 8 : ℝ) ≤ γ → geomEntropy (pWeightQ 7 γ) < Real.log 7) ∧
        (∀ q : ℕ, 5 ≤ q → geomEntropy (pWeightQ q 1) / Real.log (q : ℝ) < 1)) ∧
      ((∀ (q : ℕ) (γ : ℝ), 3 ≤ q →
          ((1 - pWeightQ q γ) / pWeightQ q γ < Real.log (q : ℝ) / Real.log 2 ↔
            gammaShiftNyquistQ q < γ)) ∧
        (11 / 20 : ℝ) < gammaShiftNyquistQ 3 ∧ gammaShiftNyquistQ 3 < 3 / 5 ∧
        (9 / 20 : ℝ) < gammaShiftNyquistQ 5 ∧ gammaShiftNyquistQ 5 < 1 / 2 ∧
        (9 / 20 : ℝ) < gammaShiftNyquistQ 7 ∧ gammaShiftNyquistQ 7 < 1 / 2)) ∧
    -- (4) `SHIFT` exact collision taxonomy & exponential multiplicity `≥ 2^m`
    ((∀ v w : Fin 2 → ℕ, ifsWordTrans 3 v = ifsWordTrans 3 w → v = w) ∧
      (∀ v w : Fin 3 → ℕ, ifsWordSum v = ifsWordSum w → ifsWordNum 3 v = ifsWordNum 3 w → v = w) ∧
      (∀ c : ℕ, (![c, 4, 0] : Fin 3 → ℕ) ≠ ![c + 2, 1, 0] ∧
        ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = ifsWordTrans 3 (![c + 2, 1, 0] : Fin 3 → ℕ) ∧
        ifsWordTrans 3 (![c, 4, 0] : Fin 3 → ℕ) = 7 / (2 : ℚ) ^ (c + 2)) ∧
      (∀ c d : ℕ, (![c, 4, 0, d] : Fin 4 → ℕ) ≠ ![c + 2, 1, 0, d + 1] ∧
        ifsWordSum (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordSum (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
        ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = ifsWordNum 3 (![c + 2, 1, 0, d + 1] : Fin 4 → ℕ) ∧
        ifsWordNum 3 (![c, 4, 0, d] : Fin 4 → ℕ) = 28 * 2 ^ d + 27) ∧
      (∀ m : ℕ, ∃ S : Finset (Fin (4 * m) → ℕ), S.card = 2 ^ m ∧
        ∃ Sm Nm : ℕ, ∀ v ∈ S, ifsWordSum v = Sm ∧ ifsWordNum 3 v = Nm)) ∧
    -- (5) 3-line Pigeonhole Garsia Numerator, Map-Count, & Shannon-Entropy Collapse Bounds
    ((∀ (q k M : ℕ), 3 ≤ q → 1 ≤ k → ∀ v : Fin k → ℕ,
        (∀ j : Fin k, ifsTailSum v j ≤ (k - 1 - j.val) + M) →
        (q - 2) * ifsWordNum q v ≤ 2 ^ M * (q ^ k - 2 ^ k)) ∧
      (∀ (q k B M : ℕ), 3 ≤ q → 1 ≤ k → ∀ W : Finset (Fin k → ℕ),
        (∀ v ∈ W, ifsWordSum v ≤ B) →
        (∀ v ∈ W, ∀ j : Fin k, ifsTailSum v j ≤ (k - 1 - j.val) + M) →
        (W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card ≤
          (B + 1) * (2 ^ M * (q ^ k - 2 ^ k) / (q - 2) + 1) ∧
        (∀ μ : ℕ × ℕ → ℝ,
          (∀ p ∈ W.image (fun v => (ifsWordSum v, ifsWordNum q v)), 0 ≤ μ p) →
          (∑ p ∈ W.image (fun v => (ifsWordSum v, ifsWordNum q v)), μ p = 1) →
          (-∑ p ∈ W.image (fun v => (ifsWordSum v, ifsWordNum q v)),
              if μ p = 0 then 0 else μ p * Real.log (μ p)) ≤
            Real.log (((B + 1) * (2 ^ M * (q ^ k - 2 ^ k) / (q - 2) + 1) : ℕ) : ℝ)))) := by
  refine ⟨fun q _ hq v w hv hw htr => ifsWordTrans_inj_b35 hq v w hv hw htr,
    ⟨fun p hp0 hp1 => ⟨geomEntropy_eq_mu_form_b35 hp0 hp1,
        (geomEntropy_le_inv_mul_log2_b35 hp0 hp1).1,
        (geomEntropy_le_inv_mul_log2_b35 hp0 hp1).2.1⟩,
      (geomEntropy_le_inv_mul_log2_b35 (p := 1 / 2) (by norm_num) (by norm_num)).2.2,
      fun p1 p2 hp1 h12 hp2 => geomEntropy_strictAnti_b35 hp1 h12 hp2⟩,
    garsia_phase_diagrams_and_shift_thresholds_b35,
    shift_collision_taxonomy_and_exp_fiber_b35,
    ⟨fun q k M hq hk v hM => pigeonhole_ifsWordNum_bound_b35 hq hk v hM, ?_⟩⟩
  intro q k B M hq hk W hB hM
  have hcard := pigeonhole_image_card_b35 (q := q) hq hk W hB hM
  refine ⟨hcard, fun μ hnn hsum => ?_⟩
  have hent := finset_shannon_entropy_le_log_card_b35
    (W.image (fun v => (ifsWordSum v, ifsWordNum q v))) μ hnn hsum
  have hpos : (0 : ℝ) < ((W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card : ℝ) := by
    by_contra h0
    have hc0 : (W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card = 0 := by
      have : ((W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card : ℝ) ≤ 0 := le_of_not_gt h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum; norm_num at hsum
  have hle : ((W.image (fun v => (ifsWordSum v, ifsWordNum q v))).card : ℝ) ≤
      (((B + 1) * (2 ^ M * (q ^ k - 2 ^ k) / (q - 2) + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
  exact le_trans hent (Real.log_le_log hpos hle)

/-! ============================================================================================
    §2. `[MP3A / MO3B(2) / MT3 / MU3A]` Pure-`ℝ` Discrete Fourier Convolution `L^2`-Flattening &
        Exact `2`-Line Entropic Additive-Doubling / Ruzsa-Difference Reduction of Stage `647`
    ============================================================================================ -/

private lemma cos_two_pi_div_nat_mod_b35 {N : ℕ} (hN : 1 ≤ N) (a : ℕ) :
    Real.cos (2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have hdiv : (a : ℝ) = (a % N : ℕ) + (a / N : ℕ) * (N : ℝ) := by
    have h := Nat.div_add_mod a N
    have h' : a = a % N + a / N * N := by linarith [mul_comm N (a / N)]
    exact_mod_cast h'
  rw [hdiv]
  have harg : 2 * Real.pi * (((a % N : ℕ) : ℝ) + ((a / N : ℕ) : ℝ) * (N : ℝ)) / (N : ℝ) =
      2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) + ((a / N : ℕ) : ℝ) * (2 * Real.pi) := by
    field_simp [hNR]
  rw [harg, Real.cos_add_nat_mul_two_pi]

private lemma sin_two_pi_div_nat_mod_b35 {N : ℕ} (hN : 1 ≤ N) (a : ℕ) :
    Real.sin (2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * (a : ℝ) / (N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have hdiv : (a : ℝ) = (a % N : ℕ) + (a / N : ℕ) * (N : ℝ) := by
    have h := Nat.div_add_mod a N
    have h' : a = a % N + a / N * N := by linarith [mul_comm N (a / N)]
    exact_mod_cast h'
  rw [hdiv]
  have harg : 2 * Real.pi * (((a % N : ℕ) : ℝ) + ((a / N : ℕ) : ℝ) * (N : ℝ)) / (N : ℝ) =
      2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) + ((a / N : ℕ) : ℝ) * (2 * Real.pi) := by
    field_simp [hNR]
  rw [harg, Real.sin_add_nat_mul_two_pi]

private lemma cos_zmod_mul_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.cos (2 * Real.pi * ((a * b).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / (N : ℝ)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ZMod.val_mul, cos_two_pi_div_nat_mod_b35 hN]

private lemma sin_zmod_mul_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.sin (2 * Real.pi * ((a * b).val : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / (N : ℝ)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ZMod.val_mul, sin_two_pi_div_nat_mod_b35 hN]

private lemma cos_zmod_add_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.cos (2 * Real.pi * ((a + b).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / (N : ℝ) + 2 * Real.pi * (b.val : ℝ) / (N : ℝ)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ZMod.val_add, cos_two_pi_div_nat_mod_b35 hN]
  push_cast; ring_nf

private lemma sin_zmod_add_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.sin (2 * Real.pi * ((a + b).val : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * (a.val : ℝ) / (N : ℝ) + 2 * Real.pi * (b.val : ℝ) / (N : ℝ)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ZMod.val_add, sin_two_pi_div_nat_mod_b35 hN]
  push_cast; ring_nf

private lemma zmod_neg_trig_b35 {N : ℕ} [NeZero N] (b : ZMod N) :
    Real.cos (2 * Real.pi * ((-b).val : ℝ) / (N : ℝ)) =
      Real.cos (-(2 * Real.pi * (b.val : ℝ) / (N : ℝ))) ∧
    Real.sin (2 * Real.pi * ((-b).val : ℝ) / (N : ℝ)) =
      Real.sin (-(2 * Real.pi * (b.val : ℝ) / (N : ℝ))) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hlt : b.val < N := ZMod.val_lt b
    have hbp : 0 < b.val := Nat.pos_of_ne_zero fun h => hb ((ZMod.val_eq_zero b).mp h)
    have hval : (-b).val = N - b.val := by
      have hcast : (-b : ZMod N) = ((N - b.val : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [hval, Nat.cast_sub (le_of_lt hlt)]
    have harg : 2 * Real.pi * ((N : ℝ) - (b.val : ℝ)) / (N : ℝ) =
        -(2 * Real.pi * (b.val : ℝ) / (N : ℝ)) + 2 * Real.pi := by field_simp [hNR]; ring
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨rfl, rfl⟩

private lemma cos_zmod_sub_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.cos (2 * Real.pi * ((a - b).val : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / (N : ℝ) - 2 * Real.pi * (b.val : ℝ) / (N : ℝ)) := by
  have h1 := cos_zmod_add_eq_b35 a (-b)
  have hneg := zmod_neg_trig_b35 b
  rw [sub_eq_add_neg, h1, Real.cos_add, Real.cos_sub, hneg.1, hneg.2, Real.cos_neg, Real.sin_neg]
  ring

private lemma sin_zmod_sub_eq_b35 {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.sin (2 * Real.pi * ((a - b).val : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * (a.val : ℝ) / (N : ℝ) - 2 * Real.pi * (b.val : ℝ) / (N : ℝ)) := by
  have h1 := sin_zmod_add_eq_b35 a (-b)
  have hneg := zmod_neg_trig_b35 b
  rw [sub_eq_add_neg, h1, Real.sin_add, Real.sin_sub, hneg.1, hneg.2, Real.cos_neg, Real.sin_neg]
  ring

private lemma zmod_cos_orthogonality_b35 {N : ℕ} [NeZero N] (d : ZMod N) :
    ∑ ξ : ZMod N, Real.cos (2 * Real.pi * ((ξ * d).val : ℝ) / (N : ℝ)) =
      if d = 0 then (N : ℝ) else 0 := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hd : d = 0
  · subst hd
    simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h => hd ((ZMod.val_eq_zero d).mp h)
    have hd_lt : d.val < N := ZMod.val_lt d
    set θ : ℝ := 2 * Real.pi * (d.val : ℝ) / (N : ℝ)
    have hθ_pos : 0 < θ / 2 := by
      have : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr hd_pos
      have : (0 : ℝ) < (N : ℝ) := by positivity
      have := Real.pi_pos
      dsimp only [θ]; positivity
    have hθ_lt : θ / 2 < Real.pi := by
      have hNR : (0 : ℝ) < (N : ℝ) := by positivity
      have hdR : (d.val : ℝ) < (N : ℝ) := by exact_mod_cast hd_lt
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [θ]
      have h1 : 2 * Real.pi * (d.val : ℝ) / (N : ℝ) / 2 = Real.pi * ((d.val : ℝ) / (N : ℝ)) := by ring
      rw [h1]
      have h2 : (d.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR).mpr hdR
      nlinarith only [hpi, h2]
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hsum_range : ∑ ξ : ZMod N, Real.cos (2 * Real.pi * ((ξ * d).val : ℝ) / (N : ℝ)) =
        ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * θ) := by
      have h1 : ∀ ξ : ZMod N, Real.cos (2 * Real.pi * ((ξ * d).val : ℝ) / (N : ℝ)) =
          Real.cos ((ξ.val : ℝ) * θ) := by
        intro ξ; rw [cos_zmod_mul_eq_b35]; push_cast; dsimp only [θ]; ring_nf
      rw [Finset.sum_congr rfl fun ξ _ => h1 ξ]
      refine Finset.sum_nbij (fun ξ : ZMod N => ξ.val)
        (fun ξ _ => Finset.mem_range.mpr (ZMod.val_lt ξ))
        (fun a _ b _ h => ZMod.val_injective N h)
        (fun k hk => ⟨(k : ZMod N), Finset.mem_coe.mpr (Finset.mem_univ _),
          by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩)
        (fun _ _ => rfl)
    rw [hsum_range]
    have htele : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * θ) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((k : ℝ) * θ) =
          Real.sin ((((k + 1 : ℕ) : ℝ) - 1 / 2) * θ) - Real.sin (((k : ℝ) - 1 / 2) * θ) := by
        intro k
        have h1 : (((k + 1 : ℕ) : ℝ) - 1 / 2) * θ = (k : ℝ) * θ + θ / 2 := by push_cast; ring
        have h2 : ((k : ℝ) - 1 / 2) * θ = (k : ℝ) * θ - θ / 2 := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      rw [Finset.sum_congr rfl fun k _ => hterm k,
        Finset.sum_range_sub (fun k : ℕ => Real.sin (((k : ℝ) - 1 / 2) * θ)) N]
      have hNR : (N : ℝ) ≠ 0 := by positivity
      have hNθ : ((N : ℝ) - 1 / 2) * θ = ((0 : ℝ) - 1 / 2) * θ + (d.val : ℕ) * (2 * Real.pi) := by
        dsimp only [θ]; field_simp [hNR]; ring
      rw [Nat.cast_zero, hNθ, Real.sin_add_nat_mul_two_pi, sub_self]
    exact (mul_eq_zero.mp htele).resolve_left (by linarith only [hsin_pos])

private lemma dft_parseval_b35 {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, dftMagSq N f ξ = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
  have hexp : ∀ ξ : ZMod N, dftMagSq N f ξ =
      ∑ x : ZMod N, ∑ y : ZMod N, f x * f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) := by
    intro ξ
    unfold dftMagSq dftCos dftSin
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_sub, cos_zmod_sub_eq_b35, Real.cos_sub]; ring
  rw [Finset.sum_congr rfl fun ξ _ => hexp ξ, Finset.sum_comm]
  have hswap : ∀ x : ZMod N,
      ∑ ξ : ZMod N, ∑ y : ZMod N, f x * f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
      (N : ℝ) * (f x) ^ 2 := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : ZMod N,
        ∑ ξ : ZMod N, f x * f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
        if y = x then (N : ℝ) * (f x) ^ 2 else 0 := by
      intro y
      rw [← Finset.mul_sum, zmod_cos_orthogonality_b35]
      by_cases hyx : y = x
      · subst hyx; simp only [sub_self, ↓reduceIte]; ring
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        simp only [hne, hyx, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun y _ => hinner y, Finset.sum_ite_eq' Finset.univ x]
    simp
  rw [Finset.sum_congr rfl fun x _ => hswap x, ← Finset.mul_sum]

private lemma dft_convAdd_and_convSub_b35 {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (ξ : ZMod N) :
    (dftCos N (convAdd N f g) ξ = dftCos N f ξ * dftCos N g ξ - dftSin N f ξ * dftSin N g ξ ∧
      dftSin N (convAdd N f g) ξ = dftCos N f ξ * dftSin N g ξ + dftSin N f ξ * dftCos N g ξ ∧
      dftMagSq N (convAdd N f g) ξ = dftMagSq N f ξ * dftMagSq N g ξ) ∧
    (dftCos N (convSub N f f) ξ = dftMagSq N f ξ ∧
      dftSin N (convSub N f f) ξ = 0 ∧
      dftMagSq N (convSub N f f) ξ = (dftMagSq N f ξ) ^ 2) := by
  have hshift_add : ∀ (x : ZMod N) (F : ZMod N → ℝ),
      ∑ z : ZMod N, g (z - x) * F z = ∑ y : ZMod N, g y * F (x + y) := by
    intro x F
    refine Finset.sum_nbij (fun z => z - x) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by linear_combination h)
      (fun y _ => ⟨x + y, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
      (fun z _ => by congr 1; congr 1; ring)
  have hshift_sub : ∀ (x : ZMod N) (F : ZMod N → ℝ),
      ∑ z : ZMod N, f (x - z) * F z = ∑ y : ZMod N, f y * F (x - y) := by
    intro x F
    refine Finset.sum_nbij (fun z => x - z) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by linear_combination -h)
      (fun y _ => ⟨x - y, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
      (fun z _ => by congr 1; congr 1; ring)
  have hadd_cos : dftCos N (convAdd N f g) ξ =
      dftCos N f ξ * dftCos N g ξ - dftSin N f ξ * dftSin N g ξ := by
    unfold dftCos dftSin convAdd
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ * z).val : ℝ) / (N : ℝ)) =
        f x * ∑ y : ZMod N, g y * Real.cos (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) := by
      intro x
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hshift_add x]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    have h2 : ∀ x : ZMod N,
        f x * ∑ y : ZMod N, g y * Real.cos (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) =
        (f x * Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, g y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) -
        (f x * Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, g y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
      intro x
      have hterm : ∀ y : ZMod N, g y * Real.cos (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (g y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) -
          Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (g y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
        intro y; rw [mul_add, cos_zmod_add_eq_b35, Real.cos_add]; ring
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hadd_sin : dftSin N (convAdd N f g) ξ =
      dftCos N f ξ * dftSin N g ξ + dftSin N f ξ * dftCos N g ξ := by
    unfold dftCos dftSin convAdd
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ * z).val : ℝ) / (N : ℝ)) =
        f x * ∑ y : ZMod N, g y * Real.sin (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) := by
      intro x
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hshift_add x]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    have h2 : ∀ x : ZMod N,
        f x * ∑ y : ZMod N, g y * Real.sin (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) =
        (f x * Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, g y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) +
        (f x * Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, g y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
      intro x
      have hterm : ∀ y : ZMod N, g y * Real.sin (2 * Real.pi * ((ξ * (x + y)).val : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (g y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) +
          Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (g y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
        intro y; rw [mul_add, sin_zmod_add_eq_b35, Real.sin_add]; ring
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hsub_cos : dftCos N (convSub N f f) ξ = dftMagSq N f ξ := by
    unfold dftMagSq dftCos dftSin convSub
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * f (x - z) * Real.cos (2 * Real.pi * ((ξ * z).val : ℝ) / (N : ℝ)) =
        f x * ∑ y : ZMod N, f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) := by
      intro x; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hshift_sub x]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    have h2 : ∀ x : ZMod N,
        f x * ∑ y : ZMod N, f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
        (f x * Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, f y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) +
        (f x * Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, f y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
      intro x
      have hterm : ∀ y : ZMod N, f y * Real.cos (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (f y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) +
          Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (f y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
        intro y; rw [mul_sub, cos_zmod_sub_eq_b35, Real.cos_sub]; ring
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hsub_sin : dftSin N (convSub N f f) ξ = 0 := by
    unfold dftSin convSub
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * f (x - z) * Real.sin (2 * Real.pi * ((ξ * z).val : ℝ) / (N : ℝ)) =
        f x * ∑ y : ZMod N, f y * Real.sin (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) := by
      intro x; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hshift_sub x]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    have h2 : ∀ x : ZMod N,
        f x * ∑ y : ZMod N, f y * Real.sin (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
        (f x * Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, f y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) -
        (f x * Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ))) *
          (∑ y : ZMod N, f y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
      intro x
      have hterm : ∀ y : ZMod N, f y * Real.sin (2 * Real.pi * ((ξ * (x - y)).val : ℝ) / (N : ℝ)) =
          Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (f y * Real.cos (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) -
          Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / (N : ℝ)) *
            (f y * Real.sin (2 * Real.pi * ((ξ * y).val : ℝ) / (N : ℝ))) := by
        intro y; rw [mul_sub, sin_zmod_sub_eq_b35, Real.sin_sub]; ring
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  refine ⟨⟨hadd_cos, hadd_sin, ?_⟩, ⟨hsub_cos, hsub_sin, ?_⟩⟩
  · unfold dftMagSq; rw [hadd_cos, hadd_sin]; ring
  · change (dftCos N (convSub N f f) ξ) ^ 2 + (dftSin N (convSub N f f) ξ) ^ 2 = (dftMagSq N f ξ) ^ 2
    rw [hsub_cos, hsub_sin]; ring

private lemma discKLUnif_le_log_renyi2_b35 {N : ℕ} [NeZero N] (ν : ZMod N → ℝ)
    (hnn : ∀ x, 0 ≤ ν x) (hsum : ∑ x : ZMod N, ν x = 1) :
    discKLUnif N ν ≤ Real.log ((N : ℝ) * ∑ x : ZMod N, (ν x) ^ 2) := by
  set E : ℝ := (N : ℝ) * ∑ x : ZMod N, (ν x) ^ 2
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hE_ge1 : 1 ≤ E := by
    have hsq_nn : 0 ≤ ∑ x : ZMod N, ((N : ℝ) * ν x - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x : ZMod N, ((N : ℝ) * ν x - 1) ^ 2 =
        (N : ℝ) * E - (N : ℝ) := by
      have ht : ∀ x : ZMod N, ((N : ℝ) * ν x - 1) ^ 2 =
          (N : ℝ) ^ 2 * (ν x) ^ 2 - 2 * (N : ℝ) * ν x + 1 := fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      dsimp only [E]; ring
    nlinarith only [hsq_nn, hexp, hNR]
  have hE_pos : 0 < E := by linarith only [hE_ge1]
  have hpt : ∀ x : ZMod N,
      (if ν x = 0 then 0 else ν x * Real.log ((N : ℝ) * ν x / E)) ≤
        (N : ℝ) * (ν x) ^ 2 / E - ν x := by
    intro x
    by_cases hz : ν x = 0
    · simp only [hz, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_self, le_rfl]
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < ν x := lt_of_le_of_ne (hnn x) (Ne.symm hz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hNR hpos) hE_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : ν x * ((N : ℝ) * ν x / E - 1) = (N : ℝ) * (ν x) ^ 2 / E - ν x := by ring
      linarith only [hmul, hsimp]
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  have hrhs : ∑ x : ZMod N, ((N : ℝ) * (ν x) ^ 2 / E - ν x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum]
    change E / E - 1 = 0
    rw [div_self (ne_of_gt hE_pos), sub_self]
  have hlhs : ∑ x : ZMod N, (if ν x = 0 then 0 else ν x * Real.log ((N : ℝ) * ν x / E)) =
      discKLUnif N ν - Real.log E := by
    have hterm : ∀ x : ZMod N,
        (if ν x = 0 then 0 else ν x * Real.log ((N : ℝ) * ν x / E)) =
          ν x * (Real.log (N : ℝ) - Real.log E) + (if ν x = 0 then 0 else ν x * Real.log (ν x)) := by
      intro x
      by_cases hz : ν x = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        have hpos : 0 < ν x := lt_of_le_of_ne (hnn x) (Ne.symm hz)
        rw [Real.log_div (ne_of_gt (mul_pos hNR hpos)) (ne_of_gt hE_pos),
          Real.log_mul (ne_of_gt hNR) (ne_of_gt hpos)]
        ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    unfold discKLUnif discEntropy; ring
  linarith only [htot, hrhs, hlhs]

private lemma card_U3_eq_b35 {L : ℕ} (hL : 1 ≤ L) :
    (U3 L).card = 2 * 3 ^ (L - 1) := by
  have hsplit : (Finset.range (3 ^ L)).card =
      ((Finset.range (3 ^ L)).filter (fun u => u % 3 ≠ 0)).card +
      ((Finset.range (3 ^ L)).filter (fun u => ¬ (u % 3 ≠ 0))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hmul3 : ((Finset.range (3 ^ L)).filter (fun u => ¬ (u % 3 ≠ 0))).card = 3 ^ (L - 1) := by
    have hbij : (Finset.range (3 ^ L)).filter (fun u => ¬ (u % 3 ≠ 0)) =
        (Finset.range (3 ^ (L - 1))).image (fun m => 3 * m) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_not]
      constructor
      · rintro ⟨hlt, hm⟩
        refine ⟨u / 3, ?_, by omega⟩
        have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
          cases L with | zero => omega | succ m => simp [pow_succ']
        omega
      · rintro ⟨m, hm, rfl⟩
        have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
          cases L with | zero => omega | succ k => simp [pow_succ']
        exact ⟨by omega, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hU3 : U3 L = (Finset.range (3 ^ L)).filter (fun u => u % 3 ≠ 0) := by
    unfold U3 Um; rfl
  rw [Finset.card_range, ← hU3, hmul3] at hsplit
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    cases L with | zero => omega | succ m => simp [pow_succ']
  omega

private lemma muZ_prob_and_martingale_b35 (γ : ℝ) :
    (∀ L : ℕ, 1 ≤ L → (∀ x : ZMod (3 ^ L), 0 ≤ muZ γ L x) ∧
      ∑ x : ZMod (3 ^ L), muZ γ L x = 1) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ x : ZMod (3 ^ L),
      ∑ j ∈ Finset.range 3, muZ γ (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) =
        muZ γ L x) := by
  have hmean1 : (1 / ((U3 1).card : ℝ)) * ∑ u ∈ U3 1, perronZ γ 1 u = 1 := by
    have hU : U3 1 = {1, 2} := by decide
    rw [hU]
    simp only [Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.card_singleton, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    have h1 : perronZ γ 1 1 = 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) := by
      unfold perronZ; simp only [show (1 : ℕ) % 3 = 1 from rfl, ↓reduceIte]
    have h2 : perronZ γ 1 2 = 2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ) := by
      unfold perronZ; simp only [show ¬ ((2 : ℕ) % 3 = 1) by omega, ↓reduceIte]
    have hh3 : 0 < h3 γ := by
      unfold h3 hGen
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
      have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
      norm_num; positivity
    have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
      linarith only [h1, hh3]
    rw [h1, h2]; field_simp [hden]; ring
  have hmean_all : ∀ L : ℕ, 1 ≤ L → (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u = 1 := by
    intro L hL
    by_cases h1 : L = 1
    · subst h1; exact hmean1
    · exact (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ (by omega)).2.1
  have hsum_U3_eq : ∀ (L : ℕ) (g : ℕ → ℝ),
      ∑ x : ZMod (3 ^ L), (if x.val % 3 = 0 then 0 else g x.val) = ∑ u ∈ U3 L, g u := by
    intro L g
    have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) L)⟩
    have hfilt : ∑ x : ZMod (3 ^ L), (if x.val % 3 = 0 then 0 else g x.val) =
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ L))).filter (fun x => x.val % 3 ≠ 0), g x.val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.val % 3 = 0 <;> simp [hx]
    rw [hfilt]
    refine Finset.sum_nbij (fun x : ZMod (3 ^ L) => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx]
    · intro a _ b _ h; exact ZMod.val_injective (3 ^ L) h
    · intro u hu
      have hu' : u < 3 ^ L ∧ u % 3 ≠ 0 := by
        have h := Finset.mem_coe.mp hu
        unfold U3 Um at h; simpa [Finset.mem_filter, Finset.mem_range] using h
      refine ⟨(u : ZMod (3 ^ L)), ?_, by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]; exact hu'.2
  refine ⟨fun L hL => ⟨?_, ?_⟩, ?_⟩
  · intro x
    unfold muZ
    by_cases hx : x.val % 3 = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hxU : x.val ∈ U3 L := by
        unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx]
      unfold piZ
      have hpos := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1 L γ hL x.val hxU
      have hcard : (0 : ℝ) < ((U3 L).card : ℝ) := by rw [card_U3_eq_b35 hL]; positivity
      exact le_of_lt (div_pos hpos hcard)
  · unfold muZ
    rw [hsum_U3_eq L (piZ γ L)]
    unfold piZ
    rw [← Finset.sum_div]
    have hm := hmean_all L hL
    have hcard : ((U3 L).card : ℝ) ≠ 0 := by rw [card_U3_eq_b35 hL]; positivity
    rw [one_div_mul_eq_div] at hm; exact hm
  · intro L hL x
    have hval_j : ∀ j ∈ Finset.range 3,
        (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val = x.val + j * 3 ^ L := by
      intro j hj
      have hj3 : j < 3 := Finset.mem_range.mp hj
      have hxlt : x.val < 3 ^ L := ZMod.val_lt x
      have hlt : x.val + j * 3 ^ L < 3 ^ (L + 1) := by
        rw [pow_succ']
        have : j * 3 ^ L ≤ 2 * 3 ^ L := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h3dvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
    have hmod3 : ∀ j ∈ Finset.range 3, (x.val + j * 3 ^ L) % 3 = x.val % 3 := by
      intro j _
      rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
    by_cases hx0 : x.val % 3 = 0
    · unfold muZ
      simp only [hx0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hval_j j hj, hmod3 j hj, hx0]; simp
    · have hxU : x.val ∈ U3 L := by
        unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx0]
      have hcp := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 (L + 1) γ (by omega)).2.2.1 x.val hxU
      unfold coarseProj at hcp
      simp only [Nat.add_sub_cancel, Nat.mod_eq_of_lt (ZMod.val_lt x)] at hcp
      have hcardL : ((U3 L).card : ℝ) = (2 * 3 ^ (L - 1) : ℕ) := by rw [card_U3_eq_b35 hL]
      have hcardL1 : ((U3 (L + 1)).card : ℝ) = 3 * ((U3 L).card : ℝ) := by
        rw [card_U3_eq_b35 (by omega), card_U3_eq_b35 hL]
        have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
          cases L with | zero => omega | succ m => simp [pow_succ']
        simp only [Nat.add_sub_cancel]; rw [hpow]; push_cast; ring
      unfold muZ
      simp only [hx0, ↓reduceIte]
      have hterm : ∀ j ∈ Finset.range 3,
          (if (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 = 0 then 0
           else piZ γ (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val) =
          perronZ γ (L + 1) (x.val + j * 3 ^ L) / (3 * ((U3 L).card : ℝ)) := by
        intro j hj
        rw [hval_j j hj, hmod3 j hj]
        simp only [hx0, ↓reduceIte]
        unfold piZ; rw [hcardL1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      unfold piZ
      have hsum3 : ∑ j ∈ Finset.range 3, perronZ γ (L + 1) (x.val + j * 3 ^ L) =
          3 * perronZ γ L x.val := by linarith only [hcp]
      rw [hsum3]
      have hcne : ((U3 L).card : ℝ) ≠ 0 := by rw [card_U3_eq_b35 hL]; positivity
      field_simp [hcne]

private lemma dft_martingale_step_b35 (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ξ : ZMod (3 ^ L)) :
    dftCos (3 ^ (L + 1)) (muZ γ (L + 1)) ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftCos (3 ^ L) (muZ γ L) ξ ∧
    dftSin (3 ^ (L + 1)) (muZ γ (L + 1)) ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftSin (3 ^ L) (muZ γ L) ξ ∧
    dftMagSq (3 ^ (L + 1)) (muZ γ (L + 1)) ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftMagSq (3 ^ L) (muZ γ L) ξ := by
  have h3ξ_val : (((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1)))).val = 3 * ξ.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt ξ) (by decide)
  have hsplit_sum : ∀ F : ZMod (3 ^ (L + 1)) → ℝ,
      ∑ y : ZMod (3 ^ (L + 1)), F y =
        ∑ x : ZMod (3 ^ L), ∑ j ∈ Finset.range 3, F (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) := by
    intro F
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p : ZMod (3 ^ L) × ℕ => ((p.1.val + p.2 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro p1 hp1 p2 hp2 heq
      have hp1' := (Finset.mem_product.mp hp1).2
      have hp2' := (Finset.mem_product.mp hp2).2
      have hlt1 : p1.1.val + p1.2 * 3 ^ L < 3 ^ (L + 1) := by
        rw [pow_succ']; have := ZMod.val_lt p1.1; have := Finset.mem_range.mp hp1'; nlinarith
      have hlt2 : p2.1.val + p2.2 * 3 ^ L < 3 ^ (L + 1) := by
        rw [pow_succ']; have := ZMod.val_lt p2.1; have := Finset.mem_range.mp hp2'; nlinarith
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
      have h1lt := ZMod.val_lt p1.1; have h2lt := ZMod.val_lt p2.1
      have hq : p1.2 = p2.2 := by
        have hd1 := congrArg (· / 3 ^ L) hv
        rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) L),
          Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) L),
          Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt, zero_add, zero_add] at hd1
        exact hd1
      have hr : p1.1.val = p2.1.val := by rw [hq] at hv; omega
      exact Prod.ext (ZMod.val_injective (3 ^ L) hr) hq
    · intro y _
      have hy_lt : y.val < 3 * 3 ^ L := by simpa [pow_succ'] using ZMod.val_lt y
      have hq_lt : y.val / 3 ^ L < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      refine ⟨(((y.val % 3 ^ L : ℕ) : ZMod (3 ^ L)), y.val / 3 ^ L), ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hq_lt⟩)
      · dsimp only
        have hmod_lt : y.val % 3 ^ L < 3 ^ L := Nat.mod_lt _ (pow_pos (by decide : 0 < 3) L)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
        have hdiv := Nat.div_add_mod y.val (3 ^ L)
        have hre : y.val % 3 ^ L + y.val / 3 ^ L * 3 ^ L = y.val := by linarith [mul_comm (3 ^ L) (y.val / 3 ^ L)]
        rw [hre, ZMod.natCast_zmod_val]
  have harg_trig : ∀ (x : ZMod (3 ^ L)) (j : ℕ), j ∈ Finset.range 3 →
      Real.cos (2 * Real.pi * ((((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) *
          ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℝ) / ((3 ^ (L + 1) : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / ((3 ^ L : ℕ) : ℝ)) ∧
      Real.sin (2 * Real.pi * ((((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) *
          ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℝ) / ((3 ^ (L + 1) : ℕ) : ℝ)) =
        Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / ((3 ^ L : ℕ) : ℝ)) := by
    intro x j hj
    have hlt : x.val + j * 3 ^ L < 3 ^ (L + 1) := by
      rw [pow_succ']; have := ZMod.val_lt x; have := Finset.mem_range.mp hj; nlinarith
    have h1 := cos_zmod_mul_eq_b35 ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1)))
      ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))
    have h2 := sin_zmod_mul_eq_b35 ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1)))
      ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))
    have h1r := cos_zmod_mul_eq_b35 ξ x
    have h2r := sin_zmod_mul_eq_b35 ξ x
    rw [h3ξ_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h1 h2
    have hpowR : ((3 ^ (L + 1) : ℕ) : ℝ) = 3 * ((3 ^ L : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; rfl
    have h3L_ne : ((3 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : 2 * Real.pi * (((3 * ξ.val * (x.val + j * 3 ^ L) : ℕ) : ℝ)) / ((3 ^ (L + 1) : ℕ) : ℝ) =
        2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / ((3 ^ L : ℕ) : ℝ) + ((ξ.val * j : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hpowR]; push_cast; field_simp [h3L_ne]
    rw [h1, h1r, h2, h2r, harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact ⟨rfl, rfl⟩
  have hcos : dftCos (3 ^ (L + 1)) (muZ γ (L + 1)) ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftCos (3 ^ L) (muZ γ L) ξ := by
    unfold dftCos
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∑ j ∈ Finset.range 3,
        muZ γ (L + 1) ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) *
          Real.cos (2 * Real.pi * ((((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) *
            ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℝ) / ((3 ^ (L + 1) : ℕ) : ℝ)) =
        (∑ j ∈ Finset.range 3, muZ γ (L + 1) ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.cos (2 * Real.pi * ((ξ * x).val : ℝ) / ((3 ^ L : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => by rw [(harg_trig x j hj).1]
    rw [hinner, (muZ_prob_and_martingale_b35 γ).2 L hL x]
  have hsin : dftSin (3 ^ (L + 1)) (muZ γ (L + 1)) ((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftSin (3 ^ L) (muZ γ L) ξ := by
    unfold dftSin
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∑ j ∈ Finset.range 3,
        muZ γ (L + 1) ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) *
          Real.sin (2 * Real.pi * ((((3 * ξ.val : ℕ) : ZMod (3 ^ (L + 1))) *
            ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℝ) / ((3 ^ (L + 1) : ℕ) : ℝ)) =
        (∑ j ∈ Finset.range 3, muZ γ (L + 1) ((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.sin (2 * Real.pi * ((ξ * x).val : ℝ) / ((3 ^ L : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => by rw [(harg_trig x j hj).2]
    rw [hinner, (muZ_prob_and_martingale_b35 γ).2 L hL x]
  refine ⟨hcos, hsin, ?_⟩
  unfold dftMagSq; rw [hcos, hsin]

private lemma dft_l4_shell_sum_b35 (γ : ℝ) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ ξ : ZMod (3 ^ L), (dftMagSq (3 ^ L) (muZ γ L) ξ) ^ 2 =
        1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j) := by
  intro L hL
  induction L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h0 : dftMagSq (3 ^ 1) (muZ γ 1) 0 = 1 := by
        unfold dftMagSq dftCos dftSin
        simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
          Real.sin_zero, mul_one, mul_zero, Finset.sum_const_zero, (muZ_prob_and_martingale_b35 γ).1 1 le_rfl |>.2]
        norm_num
      have hsplit : ∑ ξ : ZMod (3 ^ 1), (dftMagSq (3 ^ 1) (muZ γ 1) ξ) ^ 2 =
          (dftMagSq (3 ^ 1) (muZ γ 1) 0) ^ 2 + primFourierShell4 1 (muZ γ 1) := by
        unfold primFourierShell4
        have hfilt : (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun ξ => ξ.val % 3 ≠ 0) =
            Finset.univ.erase (0 : ZMod (3 ^ 1)) := by
          ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          have hlt : ξ.val < 3 := ZMod.val_lt ξ
          constructor
          · intro hne h0'; subst h0'; exact hne rfl
          · intro hne hm; apply hne
            have hv0 : ξ.val = 0 := by omega
            exact (ZMod.val_eq_zero ξ).mp hv0
        rw [hfilt]
        exact (Finset.add_sum_erase Finset.univ (fun ξ : ZMod (3 ^ 1) => (dftMagSq (3 ^ 1) (muZ γ 1) ξ) ^ 2)
          (Finset.mem_univ (0 : ZMod (3 ^ 1)))).symm
      rw [hsplit, h0, one_pow, Finset.Icc_self, Finset.sum_singleton]
    | succ k =>
      have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have hpart : ∑ ξ : ZMod (3 ^ (k + 2)), (dftMagSq (3 ^ (k + 2)) (muZ γ (k + 2)) ξ) ^ 2 =
          (∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun ξ => ξ.val % 3 = 0),
              (dftMagSq (3 ^ (k + 2)) (muZ γ (k + 2)) ξ) ^ 2) +
            primFourierShell4 (k + 2) (muZ γ (k + 2)) := by
        unfold primFourierShell4
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ (k + 2))))
          (fun ξ => ξ.val % 3 = 0)]
      have hmul3 : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 2)))).filter (fun ξ => ξ.val % 3 = 0),
            (dftMagSq (3 ^ (k + 2)) (muZ γ (k + 2)) ξ) ^ 2 =
          ∑ η : ZMod (3 ^ (k + 1)), (dftMagSq (3 ^ (k + 1)) (muZ γ (k + 1)) η) ^ 2 := by
        symm
        refine Finset.sum_nbij (fun η : ZMod (3 ^ (k + 1)) => ((3 * η.val : ℕ) : ZMod (3 ^ (k + 2))))
          ?_ ?_ ?_ (fun η _ => by rw [(dft_martingale_step_b35 γ (by omega) η).2.2])
        · intro η _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * η.val < 3 ^ (k + 2) := by
            have := ZMod.val_lt η; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro a _ b _ heq
          have ha : 3 * a.val < 3 ^ (k + 2) := by
            have := ZMod.val_lt a; omega
          have hb : 3 * b.val < 3 ^ (k + 2) := by
            have := ZMod.val_lt b; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at hv
          exact ZMod.val_injective (3 ^ (k + 1)) (by omega)
        · intro ξ hξ
          have hξ' : ξ.val % 3 = 0 := by
            have h := Finset.mem_coe.mp hξ
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
          have hqlt : ξ.val / 3 < 3 ^ (k + 1) := by
            have h := ZMod.val_lt ξ; omega
          refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ (k + 1))), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt, show 3 * (ξ.val / 3) = ξ.val by omega,
            ZMod.natCast_zmod_val]
      rw [hpart, hmul3, ih (by omega), show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_assoc, add_comm (primFourierShell4 (k + 2) _)]

private lemma shannonH_eq_discKLUnif_b35 (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    shannonH γ L + Real.log (3 / 2) = discKLUnif (3 ^ L) (muZ γ L) := by
  have hcard : ((U3 L).card : ℝ) = (2 * 3 ^ (L - 1) : ℕ) := by rw [card_U3_eq_b35 hL]
  have hcard_pos : (0 : ℝ) < ((U3 L).card : ℝ) := by rw [hcard]; positivity
  have hsum_pi : ∑ u ∈ U3 L, piZ γ L u = 1 := by
    have h1 := (muZ_prob_and_martingale_b35 γ).1 L hL |>.2
    have h2 : ∑ x : ZMod (3 ^ L), muZ γ L x = ∑ u ∈ U3 L, piZ γ L u := by
      unfold muZ
      have hfilt : ∑ x : ZMod (3 ^ L), (if x.val % 3 = 0 then 0 else piZ γ L x.val) =
          ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ L))).filter (fun x => x.val % 3 ≠ 0), piZ γ L x.val := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => by by_cases hx : x.val % 3 = 0 <;> simp [hx]
      rw [hfilt]
      refine Finset.sum_nbij (fun x : ZMod (3 ^ L) => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx]
      · intro a _ b _ h; exact ZMod.val_injective (3 ^ L) h
      · intro u hu
        have hu' : u < 3 ^ L ∧ u % 3 ≠ 0 := by
          have h := Finset.mem_coe.mp hu; unfold U3 Um at h; simpa [Finset.mem_filter, Finset.mem_range] using h
        refine ⟨(u : ZMod (3 ^ L)), ?_, by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]; exact hu'.2
    linarith only [h1, h2]
  have hent_eq : discEntropy (3 ^ L) (muZ γ L) = -∑ u ∈ U3 L, piZ γ L u * Real.log (piZ γ L u) := by
    unfold discEntropy
    congr 1
    have hfilt : ∑ x : ZMod (3 ^ L), (if muZ γ L x = 0 then 0 else muZ γ L x * Real.log (muZ γ L x)) =
        ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ L))).filter (fun x => x.val % 3 ≠ 0),
          piZ γ L x.val * Real.log (piZ γ L x.val) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.val % 3 = 0
      · unfold muZ; simp [hx]
      · have hxU : x.val ∈ U3 L := by
          unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx]
        have hpos : 0 < piZ γ L x.val := by
          unfold piZ
          exact div_pos
            (universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1 L γ hL x.val hxU)
            hcard_pos
        unfold muZ; simp [hx, ne_of_gt hpos]
    rw [hfilt]
    refine Finset.sum_nbij (fun x : ZMod (3 ^ L) => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx]
    · intro a _ b _ h; exact ZMod.val_injective (3 ^ L) h
    · intro u hu
      have hu' : u < 3 ^ L ∧ u % 3 ≠ 0 := by
        have h := Finset.mem_coe.mp hu; unfold U3 Um at h; simpa [Finset.mem_filter, Finset.mem_range] using h
      refine ⟨(u : ZMod (3 ^ L)), ?_, by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]; exact hu'.2
  have hsh : shannonH γ L = Real.log ((U3 L).card : ℝ) - discEntropy (3 ^ L) (muZ γ L) := by
    rw [hent_eq]
    unfold shannonH
    rw [Finset.mul_sum]
    have hterm : ∀ u ∈ U3 L,
        (1 / ((U3 L).card : ℝ)) * (perronZ γ L u * Real.log (perronZ γ L u)) =
          piZ γ L u * Real.log ((U3 L).card : ℝ) + piZ γ L u * Real.log (piZ γ L u) := by
      intro u hu
      have hzpos := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1 L γ hL u hu
      unfold piZ
      rw [Real.log_div (ne_of_gt hzpos) (ne_of_gt hcard_pos)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pi, one_mul]
    ring
  have hlog_add : Real.log ((U3 L).card : ℝ) + Real.log (3 / 2) = Real.log ((3 ^ L : ℕ) : ℝ) := by
    rw [← Real.log_mul (ne_of_gt hcard_pos) (by norm_num), hcard]
    congr 1
    have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
      cases L with | zero => omega | succ m => simp [pow_succ']
    rw [hpow]; push_cast; ring
  unfold discKLUnif
  linarith only [hsh, hlog_add]

private lemma conv_prob_b35 {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hnn : ∀ x, 0 ≤ μ x) (hsum : ∑ x : ZMod N, μ x = 1) :
    (∀ z, 0 ≤ convAdd N μ μ z) ∧ (∑ z : ZMod N, convAdd N μ μ z = 1) ∧
    (∀ z, 0 ≤ convSub N μ μ z) ∧ (∑ z : ZMod N, convSub N μ μ z = 1) := by
  refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (hnn (z - x)), ?_,
    fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (hnn (x - z)), ?_⟩
  · unfold convAdd
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N, ∑ z : ZMod N, μ x * μ (z - x) = μ x := by
      intro x; rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod N, μ (z - x) = ∑ y : ZMod N, μ y :=
        Finset.sum_nbij (fun z => z - x) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by linear_combination h)
          (fun y _ => ⟨y + x, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
          (fun _ _ => rfl)
      rw [hshift, hsum, mul_one]
    rw [Finset.sum_congr rfl fun x _ => h1 x, hsum]
  · unfold convSub
    rw [Finset.sum_comm]
    have h1 : ∀ x : ZMod N, ∑ z : ZMod N, μ x * μ (x - z) = μ x := by
      intro x; rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod N, μ (x - z) = ∑ y : ZMod N, μ y :=
        Finset.sum_nbij (fun z => x - z) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by linear_combination -h)
          (fun y _ => ⟨x - y, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
          (fun _ _ => rfl)
      rw [hshift, hsum, mul_one]
    rw [Finset.sum_congr rfl fun x _ => h1 x, hsum]

/-- **Theorem 2 (`§2`, `[MP3A / MO3B(2) / MT3 / MU3A]` Pure-`ℝ` Discrete Fourier Convolution
`L^2`-Flattening & Exact `2`-Line Entropic Additive-Doubling / Ruzsa-Difference Reduction of Stage `647`)**. -/
theorem exact_entropic_doubling_ruzsa_fourier_l2_flattening_and_stage647_knockout :
    -- (1) Pure-ℝ DFT Parseval, Convolution-Multiplication (Add & Symmetric Diff), & Rényi-2 Bound
    (∀ (N : ℕ) [NeZero N] (f g : ZMod N → ℝ),
      (∑ ξ : ZMod N, dftMagSq N f ξ = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2) ∧
      (∀ ξ : ZMod N, dftMagSq N (convAdd N f g) ξ = dftMagSq N f ξ * dftMagSq N g ξ ∧
        dftCos N (convSub N f f) ξ = dftMagSq N f ξ ∧
        dftSin N (convSub N f f) ξ = 0 ∧
        dftMagSq N (convSub N f f) ξ = (dftMagSq N f ξ) ^ 2) ∧
      ((∀ x, 0 ≤ f x) → (∑ x : ZMod N, f x = 1) →
        discKLUnif N f ≤ Real.log ((N : ℝ) * ∑ x : ZMod N, (f x) ^ 2))) ∧
    -- (2) Exact Bourgain-Gamburd `L^2`-Flattening Shell Identity (`‖μ*μ‖_2^2 = ‖μ*μ̃‖_2^2 = 1 + ∑ S_4(j)`)
    (∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
      ((3 ^ L : ℝ) * ∑ z : ZMod (3 ^ L), (convAdd (3 ^ L) (muZ γ L) (muZ γ L) z) ^ 2 =
        1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      ((3 ^ L : ℝ) * ∑ z : ZMod (3 ^ L), (convSub (3 ^ L) (muZ γ L) (muZ γ L) z) ^ 2 =
        1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j))) ∧
    -- (3) Exact 2-Line Entropic Doubling & Ruzsa Reduction of `shannonH` + `[MU3A]` Fiber Increment
    (∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
      shannonH γ L + Real.log (3 / 2) =
        entropicDoubling3 γ L + discKLUnif (3 ^ L) (convAdd (3 ^ L) (muZ γ L) (muZ γ L)) ∧
      shannonH γ L + Real.log (3 / 2) =
        ruzsaDist3 γ L + discKLUnif (3 ^ L) (convSub (3 ^ L) (muZ γ L) (muZ γ L)) ∧
      shannonH γ L + Real.log (3 / 2) ≤
        entropicDoubling3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      shannonH γ L + Real.log (3 / 2) ≤
        ruzsaDist3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      discEntropy (3 ^ (L + 1)) (muZ γ (L + 1)) - discEntropy (3 ^ L) (muZ γ L) =
        Real.log 3 - fwdKL γ (L + 1)) ∧
    -- (4) Direct Stage 647 Global Descent Knockout from Entropic Doubling / Ruzsa + `L^2`-Flattening!
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ((∃ CD : ℝ, ∀ L : ℕ, 2 ≤ L → entropicDoubling3 γ L ≤ CD) ∨
       (∃ CR : ℝ, ∀ L : ℕ, 2 ≤ L → ruzsaDist3 γ L ≤ CR)) →
      (∃ C4 : ℝ, ∀ L : ℕ, 2 ≤ L → ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j) ≤ C4) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hL2_flat : ∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
      ((3 ^ L : ℝ) * ∑ z : ZMod (3 ^ L), (convAdd (3 ^ L) (muZ γ L) (muZ γ L) z) ^ 2 =
        1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      ((3 ^ L : ℝ) * ∑ z : ZMod (3 ^ L), (convSub (3 ^ L) (muZ γ L) (muZ γ L) z) ^ 2 =
        1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) := by
    intro γ L hL
    have hPadd := dft_parseval_b35 (convAdd (3 ^ L) (muZ γ L) (muZ γ L))
    have hPsub := dft_parseval_b35 (convSub (3 ^ L) (muZ γ L) (muZ γ L))
    have hC := fun ξ => dft_convAdd_and_convSub_b35 (muZ γ L) (muZ γ L) ξ
    have hsh := dft_l4_shell_sum_b35 γ L hL
    have hpowC : ((3 ^ L : ℕ) : ℝ) = (3 ^ L : ℝ) := by push_cast; rfl
    rw [hpowC] at hPadd hPsub
    constructor
    · rw [← hPadd]
      have heq : ∑ ξ : ZMod (3 ^ L), dftMagSq (3 ^ L) (convAdd (3 ^ L) (muZ γ L) (muZ γ L)) ξ =
          ∑ ξ : ZMod (3 ^ L), (dftMagSq (3 ^ L) (muZ γ L) ξ) ^ 2 :=
        Finset.sum_congr rfl fun ξ _ => by rw [(hC ξ).1.2.2, sq]
      rw [heq, hsh]
    · rw [← hPsub]
      have heq : ∑ ξ : ZMod (3 ^ L), dftMagSq (3 ^ L) (convSub (3 ^ L) (muZ γ L) (muZ γ L)) ξ =
          ∑ ξ : ZMod (3 ^ L), (dftMagSq (3 ^ L) (muZ γ L) ξ) ^ 2 :=
        Finset.sum_congr rfl fun ξ _ => (hC ξ).2.2.2
      rw [heq, hsh]
  have hsplit : ∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
      shannonH γ L + Real.log (3 / 2) =
        entropicDoubling3 γ L + discKLUnif (3 ^ L) (convAdd (3 ^ L) (muZ γ L) (muZ γ L)) ∧
      shannonH γ L + Real.log (3 / 2) =
        ruzsaDist3 γ L + discKLUnif (3 ^ L) (convSub (3 ^ L) (muZ γ L) (muZ γ L)) ∧
      shannonH γ L + Real.log (3 / 2) ≤
        entropicDoubling3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      shannonH γ L + Real.log (3 / 2) ≤
        ruzsaDist3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
      discEntropy (3 ^ (L + 1)) (muZ γ (L + 1)) - discEntropy (3 ^ L) (muZ γ L) =
        Real.log 3 - fwdKL γ (L + 1) := by
    intro γ L hL
    have hsh := shannonH_eq_discKLUnif_b35 γ hL
    have hprob := (muZ_prob_and_martingale_b35 γ).1 L hL
    have hcp := conv_prob_b35 (muZ γ L) hprob.1 hprob.2
    have hkl_add := discKLUnif_le_log_renyi2_b35 _ hcp.1 hcp.2.1
    have hkl_sub := discKLUnif_le_log_renyi2_b35 _ hcp.2.2.1 hcp.2.2.2
    have hpowC : ((3 ^ L : ℕ) : ℝ) = (3 ^ L : ℝ) := by push_cast; rfl
    rw [hpowC, (hL2_flat γ L hL).1] at hkl_add
    rw [hpowC, (hL2_flat γ L hL).2] at hkl_sub
    have heq1 : shannonH γ L + Real.log (3 / 2) =
        entropicDoubling3 γ L + discKLUnif (3 ^ L) (convAdd (3 ^ L) (muZ γ L) (muZ γ L)) := by
      rw [hsh]; unfold entropicDoubling3 discKLUnif; ring
    have heq2 : shannonH γ L + Real.log (3 / 2) =
        ruzsaDist3 γ L + discKLUnif (3 ^ L) (convSub (3 ^ L) (muZ γ L) (muZ γ L)) := by
      rw [hsh]; unfold ruzsaDist3 discKLUnif; ring
    have hfib : discEntropy (3 ^ (L + 1)) (muZ γ (L + 1)) - discEntropy (3 ^ L) (muZ γ L) =
        Real.log 3 - fwdKL γ (L + 1) := by
      have hsh1 := shannonH_eq_discKLUnif_b35 γ (L := L + 1) (by omega)
      have hfwd := (exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1
        (L + 1) γ (by omega)).2.1
      simp only [Nat.add_sub_cancel] at hfwd
      unfold discKLUnif at hsh hsh1
      have hlogpow : Real.log ((3 ^ (L + 1) : ℕ) : ℝ) - Real.log ((3 ^ L : ℕ) : ℝ) = Real.log 3 := by
        rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      linarith only [hsh, hsh1, hfwd, hlogpow]
    exact ⟨heq1, heq2, by linarith only [heq1, hkl_add], by linarith only [heq2, hkl_sub], hfib⟩
  refine ⟨fun N _ f g => ⟨dft_parseval_b35 f,
      fun ξ => ⟨(dft_convAdd_and_convSub_b35 f g ξ).1.2.2,
        (dft_convAdd_and_convSub_b35 f g ξ).2.1,
        (dft_convAdd_and_convSub_b35 f g ξ).2.2.1,
        (dft_convAdd_and_convSub_b35 f g ξ).2.2.2⟩,
      fun hnn hsum => discKLUnif_le_log_renyi2_b35 f hnn hsum⟩,
    hL2_flat, hsplit, ?_⟩
  intro γ hγ0 hγ1 hDR ⟨C4, hC4⟩
  apply one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges.1 γ hγ0 hγ1
  have hS4_nn : ∀ L : ℕ, 2 ≤ L → 0 ≤ ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j) := by
    intro L _
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ξ _ => sq_nonneg _
  have h1C4_pos : 0 < 1 + max C4 0 := by linarith [le_max_right C4 0]
  have hlog_le : ∀ L : ℕ, 2 ≤ L →
      Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ≤ Real.log (1 + max C4 0) := by
    intro L hL
    exact Real.log_le_log (by linarith [hS4_nn L hL]) (by linarith [hC4 L hL, le_max_left C4 0])
  rcases hDR with ⟨CD, hCD⟩ | ⟨CR, hCR⟩
  · refine ⟨CD + Real.log (1 + max C4 0) - Real.log (3 / 2), fun L hL => ?_⟩
    have h1 := (hsplit γ L (by omega)).2.2.1
    linarith only [h1, hCD L hL, hlog_le L hL]
  · refine ⟨CR + Real.log (1 + max C4 0) - Real.log (3 / 2), fun L hL => ?_⟩
    have h1 := (hsplit γ L (by omega)).2.2.2.1
    linarith only [h1, hCR L hL, hlog_le L hL]

/-! ============================================================================================
    §3. `[MO3A]` FORMAL BARRIER `#59` — Exact Adjoint, Dual Variational Wavelet `L^∞` Formula,
        & Unconditional All-`r`, All-`p ∈ (0, 1)` Pure-Wavelet `L^∞` Non-Contraction
    ============================================================================================ -/

private noncomputable def resolventTruncP3_b35 (q : ℝ) (D k : ℕ) (f : ZMod (3 ^ k) → ℝ)
    (x : ZMod (3 ^ k)) : ℝ :=
  ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x)

private noncomputable def syrStepTruncP3_b35 (v_min : ℕ) (p : ℝ) (D k : ℕ) (f : ZMod (3 ^ k) → ℝ) :
    ZMod (3 ^ (k + 1)) → ℝ :=
  liftEP3 v_min p k (resolventTruncP3_b35 (1 - p) D k f)

private noncomputable def syrIterTruncP3_b35 (v_min : ℕ) (p : ℝ) (D L : ℕ) :
    (r : ℕ) → (ZMod (3 ^ L) → ℝ) → (ZMod (3 ^ (L + r)) → ℝ)
  | 0, f => f
  | r + 1, f => syrStepTruncP3_b35 v_min p D (L + r) (syrIterTruncP3_b35 v_min p D L r f)

private noncomputable def stepAdjTruncP3_b35 (v_min : ℕ) (p : ℝ) (D k : ℕ)
    (w : ZMod (3 ^ (k + 1)) → ℝ) (x : ZMod (3 ^ k)) : ℝ :=
  ∑ y : ZMod (3 ^ (k + 1)), w y * syrStepTruncP3_b35 v_min p D k (fun z => if z = x then 1 else 0) y

private noncomputable def iterAdjTruncP3_b35 (v_min : ℕ) (p : ℝ) (D L : ℕ) :
    (r : ℕ) → (ZMod (3 ^ (L + r)) → ℝ) → (ZMod (3 ^ L) → ℝ)
  | 0, w => w
  | r + 1, w => iterAdjTruncP3_b35 v_min p D L r (stepAdjTruncP3_b35 v_min p D (L + r) w)

private lemma syrStepLP3_linear_delta_b35 (v_min : ℕ) (p : ℝ) (k : ℕ) (f : ZMod (3 ^ k) → ℝ)
    (y : ZMod (3 ^ (k + 1))) :
    syrStepLP3 v_min p k f y =
      ∑ x : ZMod (3 ^ k), f x * syrStepLP3 v_min p k (fun z => if z = x then 1 else 0) y := by
  have hres_lin : ∀ z : ZMod (3 ^ k),
      resolventP3 (1 - p) k f z =
        ∑ x : ZMod (3 ^ k), f x * resolventP3 (1 - p) k (fun u => if u = x then 1 else 0) z := by
    intro z; unfold resolventP3
    simp_rw [mul_left_comm (f _) ((1 - ((1 - p) ^ 2) ^ (3 ^ k))⁻¹), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdelta : ∑ x : ZMod (3 ^ k), f x * (((1 - p) ^ 2) ^ r * (if (t4Map3 k)^[r] z = x then (1 : ℝ) else 0)) =
        ((1 - p) ^ 2) ^ r * f ((t4Map3 k)^[r] z) := by
      rw [Finset.sum_eq_single ((t4Map3 k)^[r] z)]
      · simp [mul_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hdelta.symm
  unfold syrStepLP3 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp [hy0]
  · simp only [hy0, ↓reduceIte]
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · simp only [hact, ↓reduceIte, hres_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [hact, ↓reduceIte, hres_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring

private lemma syrStepTruncP3_linear_delta_b35 (v_min : ℕ) (p : ℝ) (D k : ℕ) (f : ZMod (3 ^ k) → ℝ)
    (y : ZMod (3 ^ (k + 1))) :
    syrStepTruncP3_b35 v_min p D k f y =
      ∑ x : ZMod (3 ^ k), f x * syrStepTruncP3_b35 v_min p D k (fun z => if z = x then 1 else 0) y := by
  have hres_lin : ∀ z : ZMod (3 ^ k),
      resolventTruncP3_b35 (1 - p) D k f z =
        ∑ x : ZMod (3 ^ k), f x * resolventTruncP3_b35 (1 - p) D k (fun u => if u = x then 1 else 0) z := by
    intro z; unfold resolventTruncP3_b35
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single ((t4Map3 k)^[r] z)]
    · simp [mul_comm]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold syrStepTruncP3_b35 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp [hy0]
  · simp only [hy0, ↓reduceIte]
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · simp only [hact, ↓reduceIte, hres_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [hact, ↓reduceIte, hres_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring

private lemma iterAdjP3_adjoint_b35 (v_min : ℕ) (p : ℝ) (L : ℕ) :
    ∀ (r : ℕ) (w : ZMod (3 ^ (L + r)) → ℝ) (f : ZMod (3 ^ L) → ℝ),
      ∑ y : ZMod (3 ^ (L + r)), w y * syrIterP3 v_min p L r f y =
        ∑ x : ZMod (3 ^ L), iterAdjP3 v_min p L r w x * f x := by
  intro r
  induction r with
  | zero =>
    intro w f; unfold syrIterP3 iterAdjP3; refine Finset.sum_congr rfl fun _ _ => rfl
  | succ r ih =>
    intro w f
    have h1step : ∑ y : ZMod (3 ^ (L + r + 1)), w y * syrStepLP3 v_min p (L + r) (syrIterP3 v_min p L r f) y =
        ∑ z : ZMod (3 ^ (L + r)), stepAdjP3 v_min p (L + r) w z * syrIterP3 v_min p L r f z := by
      calc ∑ y : ZMod (3 ^ (L + r + 1)), w y * syrStepLP3 v_min p (L + r) (syrIterP3 v_min p L r f) y
          = ∑ y : ZMod (3 ^ (L + r + 1)), ∑ z : ZMod (3 ^ (L + r)),
              w y * (syrIterP3 v_min p L r f z * syrStepLP3 v_min p (L + r) (fun t => if t = z then 1 else 0) y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [syrStepLP3_linear_delta_b35, Finset.mul_sum]
        _ = ∑ z : ZMod (3 ^ (L + r)), stepAdjP3 v_min p (L + r) w z * syrIterP3 v_min p L r f z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold stepAdjP3; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
    exact h1step.trans (ih (stepAdjP3 v_min p (L + r) w) f)

private lemma iterAdjTruncP3_adjoint_b35 (v_min : ℕ) (p : ℝ) (D L : ℕ) :
    ∀ (r : ℕ) (w : ZMod (3 ^ (L + r)) → ℝ) (f : ZMod (3 ^ L) → ℝ),
      ∑ y : ZMod (3 ^ (L + r)), w y * syrIterTruncP3_b35 v_min p D L r f y =
        ∑ x : ZMod (3 ^ L), iterAdjTruncP3_b35 v_min p D L r w x * f x := by
  intro r
  induction r with
  | zero => intro w f; unfold syrIterTruncP3_b35 iterAdjTruncP3_b35; refine Finset.sum_congr rfl fun _ _ => rfl
  | succ r ih =>
    intro w f
    have h1step : ∑ y : ZMod (3 ^ (L + r + 1)),
          w y * syrStepTruncP3_b35 v_min p D (L + r) (syrIterTruncP3_b35 v_min p D L r f) y =
        ∑ z : ZMod (3 ^ (L + r)),
          stepAdjTruncP3_b35 v_min p D (L + r) w z * syrIterTruncP3_b35 v_min p D L r f z := by
      calc ∑ y : ZMod (3 ^ (L + r + 1)),
            w y * syrStepTruncP3_b35 v_min p D (L + r) (syrIterTruncP3_b35 v_min p D L r f) y
          = ∑ y : ZMod (3 ^ (L + r + 1)), ∑ z : ZMod (3 ^ (L + r)),
              w y * (syrIterTruncP3_b35 v_min p D L r f z *
                syrStepTruncP3_b35 v_min p D (L + r) (fun t => if t = z then 1 else 0) y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [syrStepTruncP3_linear_delta_b35, Finset.mul_sum]
        _ = ∑ z : ZMod (3 ^ (L + r)),
            stepAdjTruncP3_b35 v_min p D (L + r) w z * syrIterTruncP3_b35 v_min p D L r f z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold stepAdjTruncP3_b35; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
    exact h1step.trans (ih (stepAdjTruncP3_b35 v_min p D (L + r) w) f)

private lemma three_pt_variational_b35 (a b c : ℝ) :
    (∀ f0 f1 f2 : ℝ, f0 + f1 + f2 = 0 → |f0| ≤ 1 → |f1| ≤ 1 → |f2| ≤ 1 →
      |a * f0 + b * f1 + c * f2| ≤ max a (max b c) - min a (min b c)) ∧
    (∃ f0 f1 f2 : ℝ, f0 + f1 + f2 = 0 ∧ |f0| ≤ 1 ∧ |f1| ≤ 1 ∧ |f2| ≤ 1 ∧
      a * f0 + b * f1 + c * f2 = max a (max b c) - min a (min b c)) := by
  have hle : ∀ x y z f0 f1 f2 : ℝ, z ≤ y → y ≤ x →
      f0 + f1 + f2 = 0 → |f0| ≤ 1 → |f1| ≤ 1 → |f2| ≤ 1 →
      |x * f0 + y * f1 + z * f2| ≤ x - z := by
    intro x y z f0 f1 f2 hzy hyx hsum hf0 _ hf2
    have hrew : x * f0 + y * f1 + z * f2 = (x - y) * f0 + (z - y) * f2 := by
      have : f1 = -f0 - f2 := by linarith only [hsum]
      rw [this]; ring
    rw [hrew]
    have h1 := abs_add_le ((x - y) * f0) ((z - y) * f2)
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x - y by linarith only [hyx]),
      abs_of_nonpos (show z - y ≤ 0 by linarith only [hzy])] at h1
    have h2 : (x - y) * |f0| ≤ x - y := by nlinarith only [hf0, hyx]
    have h3 : -(z - y) * |f2| ≤ -(z - y) := by nlinarith only [hf2, hzy]
    linarith only [h1, h2, h3]
  constructor
  · intro f0 f1 f2 hsum hf0 hf1 hf2
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · have hM : max a (max b c) = c := by simp [max_eq_right hbc, max_eq_right (le_trans hab hbc)]
        have hm : min a (min b c) = a := by simp [min_eq_left hbc, min_eq_left hab]
        rw [hM, hm, show a * f0 + b * f1 + c * f2 = c * f2 + b * f1 + a * f0 by ring]
        exact hle c b a f2 f1 f0 hab hbc (by linarith only [hsum]) hf2 hf1 hf0
      · rcases le_total a c with hac | hca
        · have hM : max a (max b c) = b := by simp [max_eq_left hcb, max_eq_right hab]
          have hm : min a (min b c) = a := by simp [min_eq_right hcb, min_eq_left hac]
          rw [hM, hm, show a * f0 + b * f1 + c * f2 = b * f1 + c * f2 + a * f0 by ring]
          exact hle b c a f1 f2 f0 hac hcb (by linarith only [hsum]) hf1 hf2 hf0
        · have hM : max a (max b c) = b := by simp [max_eq_left hcb, max_eq_right hab]
          have hm : min a (min b c) = c := by simp [min_eq_right hcb, min_eq_right hca]
          rw [hM, hm, show a * f0 + b * f1 + c * f2 = b * f1 + a * f0 + c * f2 by ring]
          exact hle b a c f1 f0 f2 hca hab (by linarith only [hsum]) hf1 hf0 hf2
    · rcases le_total a c with hac | hca
      · have hM : max a (max b c) = c := by simp [max_eq_right (le_trans hba hac), max_eq_right hac]
        have hm : min a (min b c) = b := by simp [min_eq_left (le_trans hba hac), min_eq_right hba]
        rw [hM, hm, show a * f0 + b * f1 + c * f2 = c * f2 + a * f0 + b * f1 by ring]
        exact hle c a b f2 f0 f1 hba hac (by linarith only [hsum]) hf2 hf0 hf1
      · rcases le_total b c with hbc | hcb
        · have hM : max a (max b c) = a := by simp [max_eq_right hbc, max_eq_left hca]
          have hm : min a (min b c) = b := by simp [min_eq_left hbc, min_eq_right hba]
          rw [hM, hm, show a * f0 + b * f1 + c * f2 = a * f0 + c * f2 + b * f1 by ring]
          exact hle a c b f0 f2 f1 hbc hca (by linarith only [hsum]) hf0 hf2 hf1
        · have hM : max a (max b c) = a := by simp [max_eq_left hcb, max_eq_left hba]
          have hm : min a (min b c) = c := by simp [min_eq_right hcb, min_eq_right hca]
          rw [hM, hm]
          exact hle a b c f0 f1 f2 hcb hba hsum hf0 hf1 hf2
  · rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · refine ⟨-1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        simp [max_eq_right hbc, max_eq_right (le_trans hab hbc), min_eq_left hbc, min_eq_left hab]; ring
      · rcases le_total a c with hac | hca
        · refine ⟨-1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          simp [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_left hac]; ring
        · refine ⟨0, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          simp [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_right hca]; ring
    · rcases le_total a c with hac | hca
      · refine ⟨0, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        simp [max_eq_right (le_trans hba hac), max_eq_right hac, min_eq_left (le_trans hba hac), min_eq_right hba]; ring
      · rcases le_total b c with hbc | hcb
        · refine ⟨1, -1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          simp [max_eq_right hbc, max_eq_left hca, min_eq_left hbc, min_eq_right hba]; ring
        · refine ⟨1, 0, -1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          simp [max_eq_left hcb, max_eq_left hba, min_eq_right hcb, min_eq_right hca]; ring

private lemma zmod_fiber_sum_b35 {L : ℕ} (hL : 1 ≤ L) (F : ZMod (3 ^ L) → ℝ) :
    ∑ x : ZMod (3 ^ L), F x =
      ∑ w : ZMod (3 ^ (L - 1)), ∑ j ∈ Finset.range 3,
        F (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) := by
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    cases L with | zero => omega | succ m => simp [pow_succ']
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ZMod (3 ^ (L - 1)) × ℕ => ((p.1.val + p.2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro p1 hp1 p2 hp2 heq
    have hp1' := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hp2' := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    have hlt1 : p1.1.val + p1.2 * 3 ^ (L - 1) < 3 ^ L := by
      have := ZMod.val_lt p1.1; nlinarith
    have hlt2 : p2.1.val + p2.2 * 3 ^ (L - 1) < 3 ^ L := by
      have := ZMod.val_lt p2.1; nlinarith
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
    have h1lt := ZMod.val_lt p1.1; have h2lt := ZMod.val_lt p2.1
    have hq : p1.2 = p2.2 := by
      have hd1 := congrArg (· / 3 ^ (L - 1)) hv
      rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) (L - 1)),
        Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) (L - 1)),
        Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt, zero_add, zero_add] at hd1
      exact hd1
    have hr : p1.1.val = p2.1.val := by rw [hq] at hv; omega
    exact Prod.ext (ZMod.val_injective (3 ^ (L - 1)) hr) hq
  · intro x _
    have hx_lt : x.val < 3 * 3 ^ (L - 1) := by have := ZMod.val_lt x; omega
    have hq_lt : x.val / 3 ^ (L - 1) < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    refine ⟨(((x.val % 3 ^ (L - 1) : ℕ) : ZMod (3 ^ (L - 1))), x.val / 3 ^ (L - 1)), ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hq_lt⟩)
    · dsimp only
      have hmod_lt : x.val % 3 ^ (L - 1) < 3 ^ (L - 1) := Nat.mod_lt _ (pow_pos (by decide : 0 < 3) (L - 1))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
      have hdiv := Nat.div_add_mod x.val (3 ^ (L - 1))
      have hre : x.val % 3 ^ (L - 1) + x.val / 3 ^ (L - 1) * 3 ^ (L - 1) = x.val := by
        linarith [mul_comm (3 ^ (L - 1)) (x.val / 3 ^ (L - 1))]
      rw [hre, ZMod.natCast_zmod_val]

private lemma fiberSpread3_variational_b35 {L : ℕ} (hL : 2 ≤ L) (W : ZMod (3 ^ L) → ℝ) :
    (∀ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f → (∀ x, |f x| ≤ 1) →
      |∑ x : ZMod (3 ^ L), W x * f x| ≤ fiberSpread3 L W) ∧
    (∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
      ∑ x : ZMod (3 ^ L), W x * f x = fiberSpread3 L W) := by
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    cases L with | zero => omega | succ m => simp [pow_succ']
  have h3dvd : 3 ∣ 3 ^ (L - 1) := dvd_pow_self 3 (by omega)
  have hval_j : ∀ (w : ZMod (3 ^ (L - 1))) (j : ℕ), j < 3 →
      (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val = w.val + j * 3 ^ (L - 1) := by
    intro w j hj
    have hlt : w.val + j * 3 ^ (L - 1) < 3 ^ L := by have := ZMod.val_lt w; nlinarith
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hmod3 : ∀ (w : ZMod (3 ^ (L - 1))) (j : ℕ), j < 3 →
      (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val % 3 = w.val % 3 := by
    intro w j hj
    rw [hval_j w j hj, Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd,
      mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
  constructor
  · intro f hf hbd
    rw [zmod_fiber_sum_b35 (by omega : 1 ≤ L)]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    unfold fiberSpread3
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    by_cases hw : w.val % 3 = 0
    · simp only [hw, ↓reduceIte]
      have h0 : f (((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) = 0 :=
        hf.1 _ (by rw [hmod3 w 0 (by decide), hw])
      have h1 : f (((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) = 0 :=
        hf.1 _ (by rw [hmod3 w 1 (by decide), hw])
      have h2 : f (((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) = 0 :=
        hf.1 _ (by rw [hmod3 w 2 (by decide), hw])
      rw [h0, h1, h2]; simp
    · simp only [hw, ↓reduceIte]
      have hsumw := hf.2 w
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsumw
      exact (three_pt_variational_b35 _ _ _).1 _ _ _ hsumw (hbd _) (hbd _) (hbd _)
  · -- Construct explicit achieving pure wavelet `f` on each fiber using `Classical.choose`
    have hch : ∀ w : ZMod (3 ^ (L - 1)), ∃ g : Fin 3 → ℝ,
        g 0 + g 1 + g 2 = 0 ∧ (∀ j : Fin 3, |g j| ≤ 1) ∧
        W (((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) * g 0 +
          W (((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) * g 1 +
          W (((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) * g 2 =
        max (W (((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))
            (max (W (((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))
                 (W (((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))) -
          min (W (((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))
            (min (W (((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))
                 (W (((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))))) := by
      intro w
      obtain ⟨f0, f1, f2, hs, h0, h1, h2, heq⟩ := (three_pt_variational_b35 _ _ _).2
      refine ⟨![f0, f1, f2], hs, fun j => by fin_cases j <;> assumption, heq⟩
    choose g hg_sum hg_bd hg_eq using hch
    set f : ZMod (3 ^ L) → ℝ := fun x =>
      if x.val % 3 = 0 then 0
      else
        let w : ZMod (3 ^ (L - 1)) := ((x.val % 3 ^ (L - 1) : ℕ) : ZMod (3 ^ (L - 1)))
        let j : Fin 3 := ⟨x.val / 3 ^ (L - 1),
          Nat.div_lt_of_lt_mul (by have hx := ZMod.val_lt x; rw [mul_comm]; omega)⟩
        g w j
    have hf_eval : ∀ (w : ZMod (3 ^ (L - 1))) (j : Fin 3),
        f (((w.val + j.val * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))) =
          if w.val % 3 = 0 then 0 else g w j := by
      intro w j
      dsimp only [f]
      rw [hmod3 w j.val j.isLt]
      by_cases hw : w.val % 3 = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte]
        have hv := hval_j w j.val j.isLt
        have hwlt : w.val < 3 ^ (L - 1) := ZMod.val_lt w
        have hrem : (w.val + j.val * 3 ^ (L - 1)) % 3 ^ (L - 1) = w.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwlt]
        have hquo : (w.val + j.val * 3 ^ (L - 1)) / 3 ^ (L - 1) = j.val := by
          rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) (L - 1)),
            Nat.div_eq_of_lt hwlt, zero_add]
        have hw_eq : ((((w.val + j.val * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)).val % 3 ^ (L - 1) : ℕ) :
            ZMod (3 ^ (L - 1))) = w := by
          rw [hv, hrem, ZMod.natCast_zmod_val]
        have hj_eq : (⟨((w.val + j.val * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)).val / 3 ^ (L - 1),
            Nat.div_lt_of_lt_mul (by
              have hx := ZMod.val_lt (((w.val + j.val * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L)))
              linarith only [hx, hpow])⟩ : Fin 3) = j := by
          ext; dsimp only; rw [hv, hquo]
        rw [hw_eq, hj_eq]
    refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx; dsimp only [f]; simp [hx]
    · intro w
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0 := hf_eval w 0; have h1 := hf_eval w 1; have h2 := hf_eval w 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0, h1, h2]
      by_cases hw : w.val % 3 = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte]; exact hg_sum w
    · intro x; dsimp only [f]
      by_cases hx : x.val % 3 = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]; exact hg_bd _ _
    · rw [zmod_fiber_sum_b35 (by omega : 1 ≤ L)]
      unfold fiberSpread3
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0 := hf_eval w 0; have h1 := hf_eval w 1; have h2 := hf_eval w 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0, h1, h2]
      by_cases hw : w.val % 3 = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte]; exact hg_eq w

private lemma syrStepLP3_r1_at_two_exact_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {L : ℕ} (hL : 1 ≤ L) :
    syrStepLP3 1 p L (indU3 L) (2 : ZMod (3 ^ (L + 1))) =
      3 * p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 6) ∧
    1 < 3 * p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 6) := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  have hgt1 : 1 < 3 * p * (1 + q ^ 2) / (1 - q ^ 6) := by
    have hden : 0 < 1 - q ^ 6 := by
      have : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
      linarith only [this]
    rw [one_lt_div hden]
    have hpq : p = 1 - q := by dsimp only [q]; ring
    rw [hpq]
    have hfac : 3 * (1 - q) * (1 + q ^ 2) - (1 - q ^ 6) =
        (1 - q) ^ 2 * (2 + q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) := by ring
    have hpos : 0 < (1 - q) ^ 2 * (2 + q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) := by
      have h1 : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith only [hq1])
      have h2 : 0 < 2 + q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4 := by positivity
      exact mul_pos h1 h2
    linarith only [hfac, hpos]
  refine ⟨?_, hgt1⟩
  have h2lt : 2 < 3 ^ (L + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2val : ((2 : ZMod (3 ^ (L + 1)))).val = 2 := by
    change ((2 : ℕ) : ZMod (3 ^ (L + 1))).val = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
  have harg : ((((2 : ZMod (3 ^ (L + 1))) ^ 1 * (2 : ZMod (3 ^ (L + 1))) - 1).val / 3 : ℕ) : ZMod (3 ^ L)) = 1 := by
    have h3lt : 3 < 3 ^ (L + 1) := by
      have : 3 ^ 2 ≤ 3 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3 : ((2 : ZMod (3 ^ (L + 1))) ^ 1 * (2 : ZMod (3 ^ (L + 1))) - 1) = ((3 : ℕ) : ZMod (3 ^ (L + 1))) := by
      norm_num
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt h3lt]
    norm_num
  unfold syrStepLP3 liftEP3
  rw [h2val]
  simp only [show ¬ (2 % 3 = 0) by decide, show (2 ^ 1 * 2) % 3 = 1 by decide, ↓reduceIte, harg]
  -- Evaluate `resolventP3 q L (indU3 L) 1`
  unfold resolventP3
  have ht4_mod3 : ∀ d : ℕ, (((t4Map3 L)^[d] (1 : ZMod (3 ^ L)))).val % 3 = (d + 1) % 3 := by
    intro d
    induction d with
    | zero =>
      simp only [Function.iterate_zero, id_eq, zero_add]
      have h1lt : 1 < 3 ^ L := by
        have : 3 ^ 1 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL; omega
      rw [show (1 : ZMod (3 ^ L)) = ((1 : ℕ) : ZMod (3 ^ L)) from Nat.cast_one.symm,
        ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [t4Map3]
      have h3dvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
      have hc : (4 * (t4Map3 L)^[d] (1 : ZMod (3 ^ L)) + 1) =
          (((4 * ((t4Map3 L)^[d] (1 : ZMod (3 ^ L))).val + 1 : ℕ) : ZMod (3 ^ L))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      omega
  have hind_d : ∀ d : ℕ, indU3 L ((t4Map3 L)^[d] (1 : ZMod (3 ^ L))) = if d % 3 = 2 then 0 else 1 := by
    intro d; unfold indU3; rw [ht4_mod3 d]
    by_cases h : d % 3 = 2
    · have hm : (d + 1) % 3 = 0 := by omega
      simp [h, hm]
    · have hm : (d + 1) % 3 ≠ 0 := by omega
      simp [h, hm]
  have hsum_blk : ∑ r ∈ Finset.range (3 ^ L), (q ^ 2) ^ r * indU3 L ((t4Map3 L)^[r] 1) =
      (1 + q ^ 2) * ∑ m ∈ Finset.range (3 ^ (L - 1)), (q ^ 6) ^ m := by
    have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
      cases L with | zero => omega | succ m => simp [pow_succ']
    have hblock : ∀ M : ℕ, ∑ r ∈ Finset.range (3 * M), (q ^ 2) ^ r * (if r % 3 = 2 then (0 : ℝ) else 1) =
        (1 + q ^ 2) * ∑ m ∈ Finset.range M, (q ^ 6) ^ m := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 3 * (M + 1) = 3 * M + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hm0 : (3 * M) % 3 ≠ 2 := by omega
        have hm1 : (3 * M + 1) % 3 ≠ 2 := by omega
        have hm2 : (3 * M + 2) % 3 = 2 := by omega
        simp only [hm0, hm1, hm2, ↓reduceIte, mul_zero, mul_one, add_zero]
        have hp1' : (q ^ 2) ^ (3 * M) = (q ^ 6) ^ M := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hp2' : (q ^ 2) ^ (3 * M + 1) = q ^ 2 * (q ^ 6) ^ M := by
          rw [pow_succ, hp1']; ring
        rw [hp1', hp2']; ring
    rw [Finset.sum_congr rfl fun r _ => by rw [hind_d r], hpow]
    exact hblock (3 ^ (L - 1))
  have hgeom : ∑ m ∈ Finset.range (3 ^ (L - 1)), (q ^ 6) ^ m =
      (1 - (q ^ 2) ^ (3 ^ L)) / (1 - q ^ 6) := by
    have hq6_ne : q ^ 6 ≠ 1 := ne_of_lt (pow_lt_one₀ (le_of_lt hq0) hq1 (by decide))
    rw [geom_sum_eq hq6_ne]
    have hpow : (q ^ 6) ^ (3 ^ (L - 1)) = (q ^ 2) ^ (3 ^ L) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := by
        cases L with | zero => omega | succ m => simp [pow_succ']
      rw [h3L]; ring
    rw [hpow]
    have hden1 : q ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hq6_ne
    have hden2 : 1 - q ^ 6 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq6_ne)
    field_simp [hden1, hden2]; ring
  have hqL_ne : 1 - (q ^ 2) ^ (3 ^ L) ≠ 0 := by
    have hlt : (q ^ 2) ^ (3 ^ L) < 1 :=
      pow_lt_one₀ (by positivity) (by nlinarith only [hq0, hq1]) (ne_of_gt (pow_pos (by decide : 0 < 3) L))
    linarith only [hlt]
  have hq6_ne : 1 - q ^ 6 ≠ 0 := by
    have hlt : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
    linarith only [hlt]
  change (3 * p) * ((1 - (q ^ 2) ^ (3 ^ L))⁻¹ *
      ∑ r ∈ Finset.range (3 ^ L), (q ^ 2) ^ r * indU3 L ((t4Map3 L)^[r] 1)) = _
  rw [hsum_blk, hgeom]
  field_simp [hqL_ne, hq6_ne]

private lemma syrStepLP3_trunc_bounds_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {D k : ℕ}
    (hD : D ≤ 3 ^ k) (f : ZMod (3 ^ k) → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    (∀ y, 0 ≤ syrStepTruncP3_b35 1 p D k f y) ∧
    (∀ y, syrStepTruncP3_b35 1 p D k f y ≤ syrStepLP3 1 p k f y) ∧
    (∀ y, syrStepLP3 1 p k f y ≤ (3 / (2 - p)) * M) ∧
    (∀ y, syrStepLP3 1 p k f y - syrStepTruncP3_b35 1 p D k f y ≤
      (3 / (2 - p)) * ((1 - p) ^ 2) ^ D * M) := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  have hq2_lt : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
  have h1q2_pos : 0 < 1 - q ^ 2 := by linarith only [hq2_lt]
  have h1qN_pos : 0 < 1 - (q ^ 2) ^ (3 ^ k) := by
    have hlt : (q ^ 2) ^ (3 ^ k) < 1 :=
      pow_lt_one₀ (by positivity) hq2_lt (ne_of_gt (pow_pos (by decide : 0 < 3) k))
    linarith only [hlt]
  have hinv_ge1 : 1 ≤ (1 - (q ^ 2) ^ (3 ^ k))⁻¹ := by
    rw [one_le_inv₀ h1qN_pos]
    have : 0 ≤ (q ^ 2) ^ (3 ^ k) := by positivity
    linarith only [this]
  have hgeom_full : (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d =
      1 / (1 - q ^ 2) := by
    have hne : q ^ 2 ≠ 1 := ne_of_lt hq2_lt
    rw [geom_sum_eq hne]
    have hd1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hd2 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1q2_pos
    have hd3 : 1 - (q ^ 2) ^ (3 ^ k) ≠ 0 := ne_of_gt h1qN_pos
    field_simp [hd1, hd2, hd3]; ring
  have hgeom_D : ∑ d ∈ Finset.range D, (q ^ 2) ^ d = (1 - (q ^ 2) ^ D) / (1 - q ^ 2) := by
    have hne : q ^ 2 ≠ 1 := ne_of_lt hq2_lt
    rw [geom_sum_eq hne]
    have hd1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hd2 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1q2_pos
    field_simp [hd1, hd2]; ring
  have h3p_id : 3 * p / (1 - q ^ 2) = 3 / (2 - p) := by
    have h1 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
    have h2 : 2 - p ≠ 0 := by linarith only [hp1]
    rw [h1]; field_simp [ne_of_gt hp0, h2]
  have hres_props : ∀ x : ZMod (3 ^ k),
      0 ≤ resolventTruncP3_b35 q D k f x ∧
      resolventTruncP3_b35 q D k f x ≤ resolventP3 q k f x ∧
      resolventP3 q k f x ≤ M / (1 - q ^ 2) ∧
      resolventP3 q k f x - resolventTruncP3_b35 q D k f x ≤ (q ^ 2) ^ D / (1 - q ^ 2) * M := by
    intro x
    have hTnn : 0 ≤ resolventTruncP3_b35 q D k f x :=
      Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (hf0 _)
    have hTle : resolventTruncP3_b35 q D k f x ≤ resolventP3 q k f x := by
      unfold resolventTruncP3_b35 resolventP3
      have hsub : ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) ≤
          ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hD)
          fun d _ _ => mul_nonneg (by positivity) (hf0 _)
      have hnn_full : 0 ≤ ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) :=
        Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (hf0 _)
      nlinarith only [hsub, hinv_ge1, hnn_full]
    have hRle : resolventP3 q k f x ≤ M / (1 - q ^ 2) := by
      unfold resolventP3
      have hs : ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) ≤
          (∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hfM _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt h1qN_pos))
      calc (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x)
          ≤ (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ((∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d) * M) := hm
        _ = ((1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d) * M := by ring
        _ = M / (1 - q ^ 2) := by rw [hgeom_full]; ring
    have hdiff : resolventP3 q k f x - resolventTruncP3_b35 q D k f x ≤ (q ^ 2) ^ D / (1 - q ^ 2) * M := by
      unfold resolventP3 resolventTruncP3_b35
      have hsplit : ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) =
          (∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x)) +
          (∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x)) := by
        rw [← Finset.sum_range_add_sum_Ico _ hD]
      have hsplit1 : ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d =
          (∑ d ∈ Finset.range D, (q ^ 2) ^ d) + (∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d) := by
        rw [← Finset.sum_range_add_sum_Ico _ hD]
      have hrew : (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) -
            ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) =
          ((1 - (q ^ 2) ^ (3 ^ k))⁻¹ - 1) * ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) +
          (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) := by
        rw [hsplit]; ring
      have hb1 : ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) ≤
          (∑ d ∈ Finset.range D, (q ^ 2) ^ d) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hfM _) (by positivity)
      have hb2 : ∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) ≤
          (∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hfM _) (by positivity)
      have hcomb : ((1 - (q ^ 2) ^ (3 ^ k))⁻¹ - 1) * ∑ d ∈ Finset.range D, (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) +
          (1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.Ico D (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) ≤
          (((1 - (q ^ 2) ^ (3 ^ k))⁻¹ * ∑ d ∈ Finset.range (3 ^ k), (q ^ 2) ^ d) -
            ∑ d ∈ Finset.range D, (q ^ 2) ^ d) * M := by
        have hm1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ (1 - (q ^ 2) ^ (3 ^ k))⁻¹ - 1 by linarith only [hinv_ge1])
        have hm2 := mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr (le_of_lt h1qN_pos))
        rw [hsplit1]; linarith only [hm1, hm2]
      rw [hrew]
      rw [hgeom_full, hgeom_D] at hcomb
      have hsub_eq : (1 / (1 - q ^ 2) - (1 - (q ^ 2) ^ D) / (1 - q ^ 2)) * M = (q ^ 2) ^ D / (1 - q ^ 2) * M := by
        field_simp [ne_of_gt h1q2_pos]; ring
      linarith only [hcomb, hsub_eq]
    exact ⟨hTnn, hTle, hRle, hdiff⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y; unfold syrStepTruncP3_b35 liftEP3
    by_cases hy : y.val % 3 = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      by_cases hact : (2 ^ 1 * y.val) % 3 = 1
      · simp only [hact, ↓reduceIte]; exact mul_nonneg (by positivity) (hres_props _).1
      · simp only [hact, ↓reduceIte]; exact mul_nonneg (by positivity) (hres_props _).1
  · intro y; unfold syrStepTruncP3_b35 syrStepLP3 liftEP3
    by_cases hy : y.val % 3 = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      by_cases hact : (2 ^ 1 * y.val) % 3 = 1
      · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres_props _).2.1 (by positivity)
      · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres_props _).2.1 (by positivity)
  · intro y; unfold syrStepLP3 liftEP3
    by_cases hy : y.val % 3 = 0
    · simp only [hy, ↓reduceIte]
      have h2p : 0 < 2 - p := by linarith only [hp1]
      positivity
    · simp only [hy, ↓reduceIte]
      by_cases hact : (2 ^ 1 * y.val) % 3 = 1
      · simp only [hact, ↓reduceIte]
        have h1 := mul_le_mul_of_nonneg_left
          (hres_props ((((2 : ZMod (3 ^ (k + 1))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k))).2.2.1
          (show 0 ≤ 3 * p by positivity)
        have h2 : 3 * p * (M / (1 - q ^ 2)) = (3 / (2 - p)) * M := by
          rw [← h3p_id]; ring
        linarith only [h1, h2]
      · simp only [hact, ↓reduceIte]
        have h1 := mul_le_mul_of_nonneg_left
          (hres_props ((((2 : ZMod (3 ^ (k + 1))) ^ 2 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k))).2.2.1
          (show 0 ≤ 3 * p * q by positivity)
        have h2 : 3 * p * q * (M / (1 - q ^ 2)) ≤ 3 * p * (M / (1 - q ^ 2)) := by
          have hnn : 0 ≤ 3 * p * (M / (1 - q ^ 2)) := by positivity
          nlinarith only [hq1, hnn]
        have h3 : 3 * p * (M / (1 - q ^ 2)) = (3 / (2 - p)) * M := by rw [← h3p_id]; ring
        linarith only [h1, h2, h3]
  · intro y; unfold syrStepLP3 syrStepTruncP3_b35 liftEP3
    by_cases hy : y.val % 3 = 0
    · simp only [hy, ↓reduceIte, sub_self]
      have h2p : 0 < 2 - p := by linarith only [hp1]
      positivity
    · simp only [hy, ↓reduceIte]
      by_cases hact : (2 ^ 1 * y.val) % 3 = 1
      · simp only [hact, ↓reduceIte, ← mul_sub]
        have h1 := mul_le_mul_of_nonneg_left
          (hres_props ((((2 : ZMod (3 ^ (k + 1))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k))).2.2.2
          (show 0 ≤ 3 * p by positivity)
        have h2 : 3 * p * ((q ^ 2) ^ D / (1 - q ^ 2) * M) = (3 / (2 - p)) * (q ^ 2) ^ D * M := by
          rw [← h3p_id]; ring
        linarith only [h1, h2]
      · simp only [hact, ↓reduceIte, ← mul_sub]
        have h1 := mul_le_mul_of_nonneg_left
          (hres_props ((((2 : ZMod (3 ^ (k + 1))) ^ 2 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k))).2.2.2
          (show 0 ≤ 3 * p * q by positivity)
        have h2 : 3 * p * q * ((q ^ 2) ^ D / (1 - q ^ 2) * M) ≤ 3 * p * ((q ^ 2) ^ D / (1 - q ^ 2) * M) := by
          have hnn : 0 ≤ 3 * p * ((q ^ 2) ^ D / (1 - q ^ 2) * M) := by positivity
          nlinarith only [hq1, hnn]
        have h3 : 3 * p * ((q ^ 2) ^ D / (1 - q ^ 2) * M) = (3 / (2 - p)) * (q ^ 2) ^ D * M := by
          rw [← h3p_id]; ring
        linarith only [h1, h2, h3]

private lemma syrStepLP3_mono_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ}
    {f g : ZMod (3 ^ k) → ℝ} (hfg : ∀ x, f x ≤ g x) (y : ZMod (3 ^ (k + 1))) :
    syrStepLP3 1 p k f y ≤ syrStepLP3 1 p k g y := by
  have hq0 : 0 < 1 - p := by linarith only [hp1]
  have hq2 : (1 - p) ^ 2 < 1 := by nlinarith only [hp0, hp1]
  have hden : 0 < 1 - ((1 - p) ^ 2) ^ (3 ^ k) := by
    have : ((1 - p) ^ 2) ^ (3 ^ k) < 1 :=
      pow_lt_one₀ (by positivity) hq2 (ne_of_gt (pow_pos (by decide : 0 < 3) k))
    linarith only [this]
  have hres : ∀ x, resolventP3 (1 - p) k f x ≤ resolventP3 (1 - p) k g x := by
    intro x; unfold resolventP3
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hfg _) (by positivity))
      (inv_nonneg.mpr (le_of_lt hden))
  unfold syrStepLP3 liftEP3
  by_cases hy : y.val % 3 = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    by_cases hact : (2 ^ 1 * y.val) % 3 = 1
    · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres _) (by positivity)
    · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres _) (by positivity)

private lemma syrStepLP3_sub_b35 (p : ℝ) (k : ℕ) (f g : ZMod (3 ^ k) → ℝ) (y : ZMod (3 ^ (k + 1))) :
    syrStepLP3 1 p k f y - syrStepLP3 1 p k g y = syrStepLP3 1 p k (fun x => f x - g x) y := by
  have hres : ∀ x, resolventP3 (1 - p) k f x - resolventP3 (1 - p) k g x =
      resolventP3 (1 - p) k (fun z => f z - g z) x := by
    intro x; unfold resolventP3
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun d _ => by ring
  unfold syrStepLP3 liftEP3
  by_cases hy : y.val % 3 = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    by_cases hact : (2 ^ 1 * y.val) % 3 = 1
    · simp only [hact, ↓reduceIte, ← mul_sub, hres]
    · simp only [hact, ↓reduceIte, ← mul_sub, hres]

private lemma syrIterP3_trunc_bounds_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {D L : ℕ}
    (hD : D ≤ 3 ^ L) (r : ℕ) :
    (∀ y, 0 ≤ syrIterTruncP3_b35 1 p D L r (indU3 L) y) ∧
    (∀ y, syrIterTruncP3_b35 1 p D L r (indU3 L) y ≤ syrIterP3 1 p L r (indU3 L) y) ∧
    (∀ y, syrIterP3 1 p L r (indU3 L) y ≤ (3 / (2 - p)) ^ r) ∧
    (∀ y, syrIterP3 1 p L r (indU3 L) y - syrIterTruncP3_b35 1 p D L r (indU3 L) y ≤
      (r : ℝ) * (3 / (2 - p)) ^ r * ((1 - p) ^ 2) ^ D) := by
  have h2p_pos : 0 < 2 - p := by linarith only [hp1]
  have h32p_nn : 0 ≤ 3 / (2 - p) := by positivity
  induction r with
  | zero =>
    refine ⟨fun x => by unfold syrIterTruncP3_b35 indU3; split_ifs <;> norm_num,
      fun _ => le_rfl,
      fun x => by unfold syrIterP3 indU3; rw [pow_zero]; split_ifs <;> norm_num,
      fun _ => by simp [syrIterP3, syrIterTruncP3_b35]⟩
  | succ r ih =>
    have hDr : D ≤ 3 ^ (L + r) := le_trans hD (Nat.pow_le_pow_right (by decide) (by omega))
    have hstep_full := syrStepLP3_trunc_bounds_b35 hp0 hp1 hDr (syrIterP3 1 p L r (indU3 L))
      ((3 / (2 - p)) ^ r) (pow_nonneg h32p_nn r)
      (fun x => le_trans (ih.1 x) (ih.2.1 x)) ih.2.2.1
    have hstep_trunc := syrStepLP3_trunc_bounds_b35 hp0 hp1 hDr (syrIterTruncP3_b35 1 p D L r (indU3 L))
      ((3 / (2 - p)) ^ r) (pow_nonneg h32p_nn r)
      ih.1 (fun x => le_trans (ih.2.1 x) (ih.2.2.1 x))
    have hmono_trunc : ∀ y, syrStepTruncP3_b35 1 p D (L + r) (syrIterTruncP3_b35 1 p D L r (indU3 L)) y ≤
        syrStepTruncP3_b35 1 p D (L + r) (syrIterP3 1 p L r (indU3 L)) y := by
      intro y
      have hres_m : ∀ x, resolventTruncP3_b35 (1 - p) D (L + r) (syrIterTruncP3_b35 1 p D L r (indU3 L)) x ≤
          resolventTruncP3_b35 (1 - p) D (L + r) (syrIterP3 1 p L r (indU3 L)) x := by
        intro x; unfold resolventTruncP3_b35
        exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih.2.1 _) (by positivity)
      unfold syrStepTruncP3_b35 liftEP3
      by_cases hy : y.val % 3 = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        by_cases hact : (2 ^ 1 * y.val) % 3 = 1
        · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres_m _) (by positivity)
        · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hres_m _) (by positivity)
    refine ⟨hstep_trunc.1,
      fun y => le_trans (hmono_trunc y) (hstep_full.2.1 y),
      fun y => by rw [pow_succ']; exact hstep_full.2.2.1 y, ?_⟩
    intro y
    -- Split `T(F) - T_D(G) = (T(F) - T(G)) + (T(G) - T_D(G))`
    have hsplit : syrIterP3 1 p L (r + 1) (indU3 L) y - syrIterTruncP3_b35 1 p D L (r + 1) (indU3 L) y =
        (syrStepLP3 1 p (L + r) (syrIterP3 1 p L r (indU3 L)) y -
          syrStepLP3 1 p (L + r) (syrIterTruncP3_b35 1 p D L r (indU3 L)) y) +
        (syrStepLP3 1 p (L + r) (syrIterTruncP3_b35 1 p D L r (indU3 L)) y -
          syrStepTruncP3_b35 1 p D (L + r) (syrIterTruncP3_b35 1 p D L r (indU3 L)) y) := by
      change syrStepLP3 1 p (L + r) _ y - syrStepTruncP3_b35 1 p D (L + r) _ y = _; ring
    have hdiff_bd := (syrStepLP3_trunc_bounds_b35 hp0 hp1 hDr
      (fun x => syrIterP3 1 p L r (indU3 L) x - syrIterTruncP3_b35 1 p D L r (indU3 L) x)
      ((r : ℝ) * (3 / (2 - p)) ^ r * ((1 - p) ^ 2) ^ D) (by positivity)
      (fun x => sub_nonneg.mpr (ih.2.1 x)) ih.2.2.2).2.2.1 y
    rw [← syrStepLP3_sub_b35] at hdiff_bd
    have h2 := hstep_trunc.2.2.2 y
    rw [hsplit, Nat.cast_add, Nat.cast_one, pow_succ']
    linarith only [hdiff_bd, h2]

private lemma syrIterP3_pigeonhole_mod3_eq2_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) :
    ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun y => y.val % 3 = 2),
        syrIterP3 1 p L r (indU3 L) y =
      (2 / (2 - p)) * (3 ^ (L + r - 1) : ℝ) := by
  have hstep_sums : ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ),
      (∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 2),
          syrStepLP3 1 p k f y = (3 / (2 - p)) * ∑ x : ZMod (3 ^ k), f x) ∧
      (∑ y : ZMod (3 ^ (k + 1)), syrStepLP3 1 p k f y = 3 * ∑ x : ZMod (3 ^ k), f x) := by
    intro k f
    set q := 1 - p
    have hq0 : 0 < q := by linarith only [hp1]
    have hq2_lt : q ^ 2 < 1 := by nlinarith only [hp0, hp1]
    have h1q2_ne : 1 - q ^ 2 ≠ 0 := by linarith only [hq2_lt]
    have h1qN_ne : 1 - (q ^ 2) ^ (3 ^ k) ≠ 0 := by
      have : (q ^ 2) ^ (3 ^ k) < 1 :=
        pow_lt_one₀ (by positivity) hq2_lt (ne_of_gt (pow_pos (by decide : 0 < 3) k))
      linarith only [this]
    -- `∑ x, resolventP3 q k f x = (1 - q^2)⁻¹ * ∑ x, f x`
    have ht4_bij : Function.Bijective (t4Map3 k) := by
      have hinj : Function.Injective (t4Map3 k) := by
        intro a b hab
        unfold t4Map3 at hab
        have h4 : (4 : ZMod (3 ^ k)) * (a - b) = 0 := by linear_combination hab
        have hcop : Nat.Coprime 4 (3 ^ k) := by
          have : Nat.Coprime 4 3 := by decide
          exact this.pow_right k
        have hu : IsUnit (4 : ZMod (3 ^ k)) := (ZMod.isUnit_iff_coprime 4 (3 ^ k)).mpr hcop
        rcases hu with ⟨u, hu⟩
        have h0 : a - b = 0 := by
          have h1 := congrArg (fun z : ZMod (3 ^ k) => ((u⁻¹ : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * z) h4
          rw [← hu, mul_zero] at h1
          simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
        exact sub_eq_zero.mp h0
      exact Finite.injective_iff_bijective.mp hinj
    have hres_sum : ∑ x : ZMod (3 ^ k), resolventP3 q k f x = (1 - q ^ 2)⁻¹ * ∑ x : ZMod (3 ^ k), f x := by
      unfold resolventP3
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hterm : ∀ d ∈ Finset.range (3 ^ k),
          ∑ x : ZMod (3 ^ k), (q ^ 2) ^ d * f ((t4Map3 k)^[d] x) =
            (q ^ 2) ^ d * ∑ x : ZMod (3 ^ k), f x := by
        intro d _
        rw [← Finset.mul_sum]
        congr 1
        have hbij_d := Function.Bijective.iterate ht4_bij d
        exact Fintype.sum_bijective _ hbij_d _ _ fun _ => rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_eq (ne_of_lt hq2_lt)]
      have hne1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq2_lt)
      field_simp [h1q2_ne, h1qN_ne, hne1]; ring
    -- Bijections `y % 3 = 2 ≃ ZMod (3^k)` via `y ↦ (2y - 1)/3` and `y % 3 = 1 ≃ ZMod (3^k)` via `y ↦ (4y - 1)/3`
    have hbij_a : ∀ (a r0 : ℕ), (a = 1 ∧ r0 = 2) ∨ (a = 2 ∧ r0 = 1) →
        ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = r0),
            resolventP3 q k f ((((2 : ZMod (3 ^ (k + 1))) ^ a * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) =
          ∑ x : ZMod (3 ^ k), resolventP3 q k f x := by
      intro a r0 ha
      have h2a_cop : Nat.Coprime (2 ^ a) (3 ^ (k + 1)) :=
        ((by decide : Nat.Coprime 2 3).pow_left a).pow_right (k + 1)
      have h2a_unit : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ a) := by
        have h := (ZMod.isUnit_iff_coprime (2 ^ a) (3 ^ (k + 1))).mpr h2a_cop
        simpa [Nat.cast_pow] using h
      rcases h2a_unit with ⟨u2, hu2⟩
      have hpowk : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      refine Finset.sum_nbij (fun y => ((((2 : ZMod (3 ^ (k + 1))) ^ a * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        have h1ge : 1 ≤ 3 ^ (k + 1) := pow_pos (by decide : 0 < 3) (k + 1)
        have h3mod : 3 ^ (k + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
        have hdiv1 : (((2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1).val) % 3 = 0 := by
          have hc : (2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1 =
              (((2 ^ a * y1.val + (3 ^ (k + 1) - 1) : ℕ) : ZMod (3 ^ (k + 1)))) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              Nat.cast_sub h1ge, ZMod.natCast_self, Nat.cast_one]; ring
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by decide] <;> omega
        have hdiv2 : (((2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1).val) % 3 = 0 := by
          have hc : (2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1 =
              (((2 ^ a * y2.val + (3 ^ (k + 1) - 1) : ℕ) : ZMod (3 ^ (k + 1)))) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              Nat.cast_sub h1ge, ZMod.natCast_self, Nat.cast_one]; ring
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by decide] <;> omega
        have hlt1 : ((2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1).val / 3 < 3 ^ k := by
          have h := ZMod.val_lt ((2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1); omega
        have hlt2 : ((2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1).val / 3 < 3 ^ k := by
          have h := ZMod.val_lt ((2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1); omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
        have hveq : ((2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1).val =
            ((2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1).val := by omega
        have hzeq : (2 : ZMod (3 ^ (k + 1))) ^ a * y1 - 1 = (2 : ZMod (3 ^ (k + 1))) ^ a * y2 - 1 :=
          ZMod.val_injective (3 ^ (k + 1)) hveq
        have hmul : (2 : ZMod (3 ^ (k + 1))) ^ a * y1 = (2 : ZMod (3 ^ (k + 1))) ^ a * y2 := by
          linear_combination hzeq
        have hcancel := congrArg (fun z : ZMod (3 ^ (k + 1)) =>
          ((u2⁻¹ : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * z) hmul
        rw [← hu2] at hcancel
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using hcancel
      · intro x _
        set y : ZMod (3 ^ (k + 1)) :=
          ((u2⁻¹ : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 1))))
        have h2y : (2 : ZMod (3 ^ (k + 1))) ^ a * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
          dsimp only [y]; rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
        have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        have hy_mod : y.val % 3 = r0 := by
          have hv := congrArg (fun z : ZMod (3 ^ (k + 1)) => z.val % 3) h2y
          have hl : ((2 : ZMod (3 ^ (k + 1))) ^ a * y).val % 3 = (2 ^ a * y.val) % 3 := by
            have hc : (2 : ZMod (3 ^ (k + 1))) ^ a * y = (((2 ^ a * y.val : ℕ) : ZMod (3 ^ (k + 1)))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
          have hr' : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 1 := by
            rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
          rw [hl, hr'] at hv
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by decide] at hv <;> omega
        refine ⟨y, by simp [hy_mod], ?_⟩
        dsimp only
        have hsub : (2 : ZMod (3 ^ (k + 1))) ^ a * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [h2y]; push_cast; ring
        have h3xlt : 3 * x.val < 3 ^ (k + 1) := by
          have := ZMod.val_lt x; omega
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt h3xlt, Nat.mul_div_right _ (by decide : 0 < 3),
          ZMod.natCast_zmod_val]
    have hsum2 : ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 2),
        syrStepLP3 1 p k f y = (3 / (2 - p)) * ∑ x : ZMod (3 ^ k), f x := by
      have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 2),
          syrStepLP3 1 p k f y = (3 * p) * resolventP3 q k f
            ((((2 : ZMod (3 ^ (k + 1))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) := by
        intro y hy
        have hy2 : y.val % 3 = 2 := (Finset.mem_filter.mp hy).2
        unfold syrStepLP3 liftEP3
        simp only [show ¬ (y.val % 3 = 0) by omega, show (2 ^ 1 * y.val) % 3 = 1 by omega, ↓reduceIte]
        rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbij_a 1 2 (Or.inl ⟨rfl, rfl⟩), hres_sum]
      have h1 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
      have h2 : 2 - p ≠ 0 := by linarith only [hp1]
      rw [h1]; field_simp [ne_of_gt hp0, h2]
    have hsum1 : ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 1),
        syrStepLP3 1 p k f y = (3 * (1 - p) / (2 - p)) * ∑ x : ZMod (3 ^ k), f x := by
      have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 1),
          syrStepLP3 1 p k f y = (3 * p * q) * resolventP3 q k f
            ((((2 : ZMod (3 ^ (k + 1))) ^ 2 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) := by
        intro y hy
        have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp hy).2
        unfold syrStepLP3 liftEP3
        simp only [show ¬ (y.val % 3 = 0) by omega, show ¬ ((2 ^ 1 * y.val) % 3 = 1) by omega, ↓reduceIte]
        rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbij_a 2 1 (Or.inr ⟨rfl, rfl⟩), hres_sum]
      have h1 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
      have h2 : 2 - p ≠ 0 := by linarith only [hp1]
      rw [h1]; dsimp only [q]; field_simp [ne_of_gt hp0, h2]
    have hsum_all : ∑ y : ZMod (3 ^ (k + 1)), syrStepLP3 1 p k f y = 3 * ∑ x : ZMod (3 ^ k), f x := by
      set S1 := (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 1)
      set S2 := (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun y => y.val % 3 = 2)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro y h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hsplit : ∑ y : ZMod (3 ^ (k + 1)), syrStepLP3 1 p k f y =
          (∑ y ∈ S1, syrStepLP3 1 p k f y) + (∑ y ∈ S2, syrStepLP3 1 p k f y) := by
        rw [← Finset.sum_union hdisj]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
        simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        have hy0 : y.val % 3 = 0 := by omega
        unfold syrStepLP3 liftEP3; simp [hy0]
      rw [hsplit, hsum1, hsum2]
      have h2 : 2 - p ≠ 0 := by linarith only [hp1]
      field_simp [h2]; ring
    exact ⟨hsum2, hsum_all⟩
  have hsum_iter : ∀ m : ℕ, ∑ x : ZMod (3 ^ (L + m)), syrIterP3 1 p L m (indU3 L) x =
      (2 : ℝ) * (3 ^ (L + m - 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, syrIterP3]
      have hfilt : ∑ x : ZMod (3 ^ L), indU3 L x =
          (((Finset.univ : Finset (ZMod (3 ^ L))).filter (fun x => x.val % 3 ≠ 0)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold indU3; by_cases hx : x.val % 3 = 0 <;> simp [hx]
      have hcard : ((Finset.univ : Finset (ZMod (3 ^ L))).filter (fun x => x.val % 3 ≠ 0)).card = (U3 L).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ (fun a _ b _ h => ZMod.val_injective (3 ^ L) h) ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          unfold U3 Um; simp [Finset.mem_filter, Finset.mem_range, ZMod.val_lt x, hx']
        · intro u hu
          have hu' : u < 3 ^ L ∧ u % 3 ≠ 0 := by
            unfold U3 Um at hu; simpa [Finset.mem_filter, Finset.mem_range] using hu
          refine ⟨(u : ZMod (3 ^ L)), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1]⟩
          simp [Finset.mem_filter, ZMod.val_natCast, Nat.mod_eq_of_lt hu'.1, hu'.2]
      exact hfilt.trans (by rw [hcard, card_U3_eq_b35 hL]; push_cast; rfl)
    | succ m ih =>
      change ∑ y : ZMod (3 ^ (L + m + 1)), syrStepLP3 1 p (L + m) (syrIterP3 1 p L m (indU3 L)) y = _
      rw [(hstep_sums (L + m) _).2, ih]
      have hexp : L + (m + 1) - 1 = (L + m - 1) + 1 := by omega
      rw [hexp, pow_succ']; ring
  rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
  change ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ (L + m + 1)))).filter (fun y => y.val % 3 = 2),
      syrStepLP3 1 p (L + m) (syrIterP3 1 p L m (indU3 L)) y = _
  rw [(hstep_sums (L + m) _).1, hsum_iter m]
  have hexp : L + (m + 1) - 1 = (L + m - 1) + 1 := by omega
  rw [hexp, pow_succ']; ring

private lemma stepAdjTruncP3_support_eq_b35 {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) {D k : ℕ}
    {y : ZMod (3 ^ (k + 1))} {x : ZMod (3 ^ k)}
    (hne : syrStepTruncP3_b35 1 p D k (fun z => if z = x then 1 else 0) y ≠ 0) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ 2 * D ∧
      (3 : ZMod (3 ^ (k + 1))) * (x.val : ZMod (3 ^ (k + 1))) =
        (2 : ZMod (3 ^ (k + 1))) ^ v * y - 1 := by
  have hpowk : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have ht4_lift : ∀ (d : ℕ) (x0 : ZMod (3 ^ k)),
      (3 : ZMod (3 ^ (k + 1))) * (((t4Map3 k)^[d] x0).val : ZMod (3 ^ (k + 1))) =
        (4 : ZMod (3 ^ (k + 1))) ^ d * ((3 : ZMod (3 ^ (k + 1))) * (x0.val : ZMod (3 ^ (k + 1))) + 1) - 1 := by
    intro d
    induction d with
    | zero => intro x0; simp
    | succ d ih =>
      intro x0
      rw [Function.iterate_succ_apply']
      have h1step : ∀ z : ZMod (3 ^ k),
          (3 : ZMod (3 ^ (k + 1))) * ((t4Map3 k z).val : ZMod (3 ^ (k + 1))) =
            4 * ((3 : ZMod (3 ^ (k + 1))) * (z.val : ZMod (3 ^ (k + 1)))) + 3 := by
        intro z
        unfold t4Map3
        have hmod : (4 * z + 1 : ZMod (3 ^ k)).val = (4 * z.val + 1) % 3 ^ k := by
          have hc : (4 * z + 1 : ZMod (3 ^ k)) = ((4 * z.val + 1 : ℕ) : ZMod (3 ^ k)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        have hdiv := Nat.div_add_mod (4 * z.val + 1) (3 ^ k)
        have h3eq : 3 * ((4 * z.val + 1) % 3 ^ k) + 3 ^ (k + 1) * ((4 * z.val + 1) / 3 ^ k) =
            3 * (4 * z.val + 1) := by
          calc 3 * ((4 * z.val + 1) % 3 ^ k) + 3 ^ (k + 1) * ((4 * z.val + 1) / 3 ^ k)
              = 3 * ((4 * z.val + 1) % 3 ^ k) + (3 * 3 ^ k) * ((4 * z.val + 1) / 3 ^ k) := by rw [hpowk]
            _ = 3 * (3 ^ k * ((4 * z.val + 1) / 3 ^ k) + (4 * z.val + 1) % 3 ^ k) := by ring
            _ = 3 * (4 * z.val + 1) := by rw [hdiv]
        have hcast : ((3 * ((4 * z.val + 1) % 3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) =
            ((3 * (4 * z.val + 1) : ℕ) : ZMod (3 ^ (k + 1))) := by
          have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (k + 1)))) h3eq
          rw [Nat.cast_add, Nat.cast_mul (3 ^ (k + 1)), ZMod.natCast_self, zero_mul, add_zero] at h
          exact h
        rw [hmod]; push_cast at hcast; linear_combination hcast
      rw [h1step, ih x0, pow_succ']; ring
  have hdiv3_cancel : ∀ (a : ℕ), a = 1 ∨ a = 2 →
      ((2 ^ a * y.val) % 3 = 1) →
      (3 : ZMod (3 ^ (k + 1))) * (((((2 : ZMod (3 ^ (k + 1))) ^ a * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)).val :
        ZMod (3 ^ (k + 1))) = (2 : ZMod (3 ^ (k + 1))) ^ a * y - 1 := by
    intro a _ h1
    set z := (2 : ZMod (3 ^ (k + 1))) ^ a * y - 1
    have hlt : z.val / 3 < 3 ^ k := by have h := ZMod.val_lt z; omega
    have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
    have h1ge : 1 ≤ 3 ^ (k + 1) := pow_pos (by decide : 0 < 3) (k + 1)
    have h3mod : 3 ^ (k + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
    have hz0 : z.val % 3 = 0 := by
      have hc : z = (((2 ^ a * y.val + (3 ^ (k + 1) - 1) : ℕ) : ZMod (3 ^ (k + 1)))) := by
        dsimp only [z]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
          Nat.cast_sub h1ge, ZMod.natCast_self, Nat.cast_one]; ring
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hmul : 3 * (z.val / 3) = z.val := by omega
    have hcast : ((3 * (z.val / 3) : ℕ) : ZMod (3 ^ (k + 1))) = z := by rw [hmul, ZMod.natCast_zmod_val]
    push_cast at hcast; exact hcast
  unfold syrStepTruncP3_b35 liftEP3 resolventTruncP3_b35 at hne
  by_cases hy0 : y.val % 3 = 0
  · simp [hy0] at hne
  · simp only [hy0, ↓reduceIte] at hne
    by_cases hact : (2 ^ 1 * y.val) % 3 = 1
    · simp only [hact, ↓reduceIte] at hne
      have hsum_ne : ∑ d ∈ Finset.range D, ((1 - p) ^ 2) ^ d *
          (if (t4Map3 k)^[d] ((((2 : ZMod (3 ^ (k + 1))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) = x then (1 : ℝ) else 0) ≠ 0 := by
        intro hz; apply hne; rw [hz, mul_zero]
      obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hdlt : d < D := Finset.mem_range.mp hd
      have hxeq : (t4Map3 k)^[d] ((((2 : ZMod (3 ^ (k + 1))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) = x := by
        by_contra hne'; simp only [hne', ↓reduceIte, mul_zero] at hterm; exact hterm rfl
      refine ⟨2 * d + 1, by omega, by omega, ?_⟩
      rw [← hxeq, ht4_lift d, hdiv3_cancel 1 (Or.inl rfl) hact]
      have h4eq : (4 : ZMod (3 ^ (k + 1))) ^ d = (2 : ZMod (3 ^ (k + 1))) ^ (2 * d) := by
        rw [pow_mul]; norm_num
      have h2p : (2 : ZMod (3 ^ (k + 1))) ^ (2 * d + 1) = (2 : ZMod (3 ^ (k + 1))) ^ (2 * d) * 2 :=
        pow_succ _ _
      rw [h4eq, h2p, pow_one]; ring
    · simp only [hact, ↓reduceIte] at hne
      have hact2 : (2 ^ 2 * y.val) % 3 = 1 := by omega
      have hsum_ne : ∑ d ∈ Finset.range D, ((1 - p) ^ 2) ^ d *
          (if (t4Map3 k)^[d] ((((2 : ZMod (3 ^ (k + 1))) ^ 2 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) = x then (1 : ℝ) else 0) ≠ 0 := by
        intro hz; apply hne; rw [hz, mul_zero]
      obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hdlt : d < D := Finset.mem_range.mp hd
      have hxeq : (t4Map3 k)^[d] ((((2 : ZMod (3 ^ (k + 1))) ^ 2 * y - 1).val / 3 : ℕ) : ZMod (3 ^ k)) = x := by
        by_contra hne'; simp only [hne', ↓reduceIte, mul_zero] at hterm; exact hterm rfl
      refine ⟨2 * d + 2, by omega, by omega, ?_⟩
      rw [← hxeq, ht4_lift d, hdiv3_cancel 2 (Or.inr rfl) hact2]
      have h4eq : (4 : ZMod (3 ^ (k + 1))) ^ d = (2 : ZMod (3 ^ (k + 1))) ^ (2 * d) := by
        rw [pow_mul]; norm_num
      have h2p : (2 : ZMod (3 ^ (k + 1))) ^ (2 * d + 2) =
          (2 : ZMod (3 ^ (k + 1))) ^ (2 * d) * (2 : ZMod (3 ^ (k + 1))) ^ 2 := pow_add _ _ _
      rw [h4eq, h2p]; ring

private lemma iterAdjTruncP3_support_word_b35 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (D L : ℕ) :
    ∀ (r : ℕ) (u : ZMod (3 ^ (L + r))) (x : ZMod (3 ^ L)),
      iterAdjTruncP3_b35 1 p D L r (fun z => if z = u then 1 else 0) x ≠ 0 →
      ∃ v : Fin r → ℕ, (∀ i, 1 ≤ v i ∧ v i ≤ 2 * D) ∧
        (3 : ZMod (3 ^ (L + r))) ^ r * (x.val : ZMod (3 ^ (L + r))) =
          (2 : ZMod (3 ^ (L + r))) ^ (ifsWordSum v) * u - (ifsWordNum 3 v : ZMod (3 ^ (L + r))) := by
  intro r
  induction r with
  | zero =>
    intro u x hne
    have hxu : x = u := by
      unfold iterAdjTruncP3_b35 at hne
      by_contra h; simp [h] at hne
    subst hxu
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp [ifsWordSum, ifsWordNum]
  | succ r ih =>
    intro u x hne
    -- Express `iterAdjTruncP3 ... (r+1) δ_u x` via linearity as `∑ y, stepAdjTrunc δ_u y * iterAdjTrunc r δ_y x`
    have hstep_delta : ∀ y : ZMod (3 ^ (L + r)),
        stepAdjTruncP3_b35 1 p D (L + r) (fun z => if z = u then 1 else 0) y =
          syrStepTruncP3_b35 1 p D (L + r) (fun z => if z = y then 1 else 0) u := by
      intro y; unfold stepAdjTruncP3_b35
      refine (Finset.sum_eq_single (a := (u : ZMod (3 ^ (L + r + 1)))) ?_ ?_).trans (by simp)
      · intro z _ hzu; simp [hzu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlin : ∀ (w : ZMod (3 ^ (L + r)) → ℝ),
        iterAdjTruncP3_b35 1 p D L r w x =
          ∑ y : ZMod (3 ^ (L + r)), w y * iterAdjTruncP3_b35 1 p D L r (fun z => if z = y then 1 else 0) x := by
      intro w
      have h1 := iterAdjTruncP3_adjoint_b35 1 p D L r w (fun z => if z = x then 1 else 0)
      have hL1 : ∑ z : ZMod (3 ^ L), iterAdjTruncP3_b35 1 p D L r w z * (if z = x then (1 : ℝ) else 0) =
          iterAdjTruncP3_b35 1 p D L r w x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hL1] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have h2 := iterAdjTruncP3_adjoint_b35 1 p D L r (fun z => if z = y then 1 else 0)
        (fun z => if z = x then 1 else 0)
      have hL2 : ∑ z : ZMod (3 ^ (L + r)), (if z = y then (1 : ℝ) else 0) *
          syrIterTruncP3_b35 1 p D L r (fun z => if z = x then 1 else 0) z =
          syrIterTruncP3_b35 1 p D L r (fun z => if z = x then 1 else 0) y := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy; simp [hzy]
        · intro h; exact absurd (Finset.mem_univ y) h
      have hR2 : ∑ z : ZMod (3 ^ L), iterAdjTruncP3_b35 1 p D L r (fun t => if t = y then 1 else 0) z *
          (if z = x then (1 : ℝ) else 0) =
          iterAdjTruncP3_b35 1 p D L r (fun t => if t = y then 1 else 0) x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hL2, hR2] at h2; exact h2
    change iterAdjTruncP3_b35 1 p D L r (stepAdjTruncP3_b35 1 p D (L + r) (fun z => if z = u then 1 else 0)) x ≠ 0 at hne
    rw [hlin] at hne
    obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hstep_ne : syrStepTruncP3_b35 1 p D (L + r) (fun z => if z = y then 1 else 0) u ≠ 0 := by
      rw [← hstep_delta y]; exact left_ne_zero_of_mul hy_ne
    have hrec_ne : iterAdjTruncP3_b35 1 p D L r (fun z => if z = y then 1 else 0) x ≠ 0 :=
      right_ne_zero_of_mul hy_ne
    obtain ⟨a, ha1, ha2, hstep_eq⟩ := stepAdjTruncP3_support_eq_b35 hp0 hp1 hstep_ne
    obtain ⟨v, hv_bd, hv_eq⟩ := ih y x hrec_ne
    refine ⟨Fin.cons a v, ?_, ?_⟩
    · intro i; refine Fin.cases ⟨ha1, ha2⟩ (fun j => hv_bd j) i
    · -- Lift `hv_eq` from `ZMod (3^(L+r))` to `ZMod (3^(L+r+1))` by multiplying by `3`!
      have hlift : ∀ (A B : ℕ), (A : ZMod (3 ^ (L + r))) = (B : ZMod (3 ^ (L + r))) →
          ((3 * A : ℕ) : ZMod (3 ^ (L + r + 1))) = ((3 * B : ℕ) : ZMod (3 ^ (L + r + 1))) := by
        intro A B hAB
        rw [ZMod.natCast_eq_natCast_iff'] at hAB ⊢
        rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hAB]
      have hAB : (((3 ^ r * x.val + ifsWordNum 3 v : ℕ) : ZMod (3 ^ (L + r)))) =
          (((2 ^ ifsWordSum v * y.val : ℕ) : ZMod (3 ^ (L + r)))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hv_eq
      have hL3 := hlift _ _ hAB
      push_cast at hL3
      have hmul : (3 : ZMod (3 ^ (L + r + 1))) ^ (r + 1) * (x.val : ZMod (3 ^ (L + r + 1))) +
          3 * (ifsWordNum 3 v : ZMod (3 ^ (L + r + 1))) =
          (2 : ZMod (3 ^ (L + r + 1))) ^ ifsWordSum v *
            ((3 : ZMod (3 ^ (L + r + 1))) * (y.val : ZMod (3 ^ (L + r + 1)))) := by
        have h3p : (3 : ZMod (3 ^ (L + r + 1))) ^ (r + 1) =
            3 * (3 : ZMod (3 ^ (L + r + 1))) ^ r := pow_succ' _ _
        rw [h3p]; linear_combination hL3
      rw [hstep_eq] at hmul
      rw [ifsWordSum_cons_b35, ifsWordNum_cons_b35]
      have h2p : (2 : ZMod (3 ^ (L + r + 1))) ^ (a + ifsWordSum v) =
          (2 : ZMod (3 ^ (L + r + 1))) ^ a * (2 : ZMod (3 ^ (L + r + 1))) ^ ifsWordSum v :=
        pow_add _ _ _
      rw [h2p]; push_cast
      linear_combination hmul

private lemma count_congr_solutions_b35 {M K A C : ℕ} [NeZero K] (hM : 1 ≤ M) (hKM : M ∣ K)
    (hA : 1 ≤ A) (_hAM : A ≤ M) :
    ((Finset.univ : Finset (ZMod K)).filter (fun u =>
      ((A : ZMod M) * (u.val : ZMod M) = (C : ZMod M)))).card ≤ (K / M) * A := by
  -- Actually for `M = 3 ^ (L + r - 1)`, `K = 3 ^ (L + r)`, `K / M = 3`!
  -- General elementary bound: write `A = g * A'` where `g = Nat.gcd A M` (`g ≤ A`).
  -- Any two solutions `u1, u2` satisfy `M / g ∣ (u1.val - u2.val)` in `ℤ`, so `u.val % (M / g)` is CONSTANT!
  set S := (Finset.univ : Finset (ZMod K)).filter (fun u => (A : ZMod M) * (u.val : ZMod M) = (C : ZMod M))
  by_cases hempty : S.Nonempty
  · obtain ⟨u0, hu0⟩ := hempty
    have hu0_eq : (A : ZMod M) * (u0.val : ZMod M) = (C : ZMod M) := (Finset.mem_filter.mp hu0).2
    set g := Nat.gcd A M
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M hA
    have hg_le : g ≤ A := Nat.gcd_le_left M hA
    have hg_dvd_A : g ∣ A := Nat.gcd_dvd_left A M
    have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right A M
    set M' := M / g
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM hg_dvd_M) hg_pos
    have hM_eq : g * M' = M := Nat.mul_div_cancel' hg_dvd_M
    have hK_eq : K = (K / M * g) * M' := by
      calc K = K / M * M := (Nat.div_mul_cancel hKM).symm
        _ = K / M * (g * M') := by rw [hM_eq]
        _ = (K / M * g) * M' := by ring
    have hmod_const : ∀ u ∈ S, u.val % M' = u0.val % M' := by
      intro u hu
      have hu_eq : (A : ZMod M) * (u.val : ZMod M) = (C : ZMod M) := (Finset.mem_filter.mp hu).2
      have hdiff : ((A : ZMod M) * ((u.val : ZMod M) - (u0.val : ZMod M))) = 0 := by
        linear_combination hu_eq - hu0_eq
      have hdvdZ : (M : ℤ) ∣ (A : ℤ) * ((u.val : ℤ) - (u0.val : ℤ)) := by
        have h1 : (((A : ℤ) * ((u.val : ℤ) - (u0.val : ℤ)) : ℤ) : ZMod M) = 0 := by
          push_cast; exact hdiff
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h1
      have hcop : Nat.Coprime (A / g) M' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hA_eq : g * (A / g) = A := Nat.mul_div_cancel' hg_dvd_A
      have hdvdZ' : (M' : ℤ) ∣ ((A / g : ℕ) : ℤ) * ((u.val : ℤ) - (u0.val : ℤ)) := by
        rcases hdvdZ with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hgZ : (g : ℤ) ≠ 0 := by positivity
        have h1 : (g : ℤ) * (((A / g : ℕ) : ℤ) * ((u.val : ℤ) - (u0.val : ℤ))) =
            (g : ℤ) * ((M' : ℤ) * t) := by
          have hAZ : (g : ℤ) * ((A / g : ℕ) : ℤ) = (A : ℤ) := by exact_mod_cast hA_eq
          have hMZ : (g : ℤ) * (M' : ℤ) = (M : ℤ) := by exact_mod_cast hM_eq
          calc (g : ℤ) * (((A / g : ℕ) : ℤ) * ((u.val : ℤ) - (u0.val : ℤ)))
              = ((g : ℤ) * ((A / g : ℕ) : ℤ)) * ((u.val : ℤ) - (u0.val : ℤ)) := by ring
            _ = (A : ℤ) * ((u.val : ℤ) - (u0.val : ℤ)) := by rw [hAZ]
            _ = (M : ℤ) * t := ht
            _ = ((g : ℤ) * (M' : ℤ)) * t := by rw [hMZ]
            _ = (g : ℤ) * ((M' : ℤ) * t) := by ring
        exact mul_left_cancel₀ hgZ h1
      have hdiff_nat : ∀ a b : ℕ, b ≤ a → (M' : ℤ) ∣ ((A / g : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) →
          a % M' = b % M' := by
        intro a b hba hd
        have hdN : M' ∣ (A / g) * (a - b) := by
          have : (M' : ℤ) ∣ (((A / g) * (a - b) : ℕ) : ℤ) := by
            push_cast [hba]; exact hd
          exact Int.ofNat_dvd.mp this
        have hM'd : M' ∣ (a - b) := hcop.symm.dvd_of_dvd_mul_left hdN
        rcases hM'd with ⟨t, ht⟩
        have ha : a = b + M' * t := by omega
        rw [ha, Nat.add_mul_mod_self_left]
      rcases le_total u0.val u.val with hle | hle
      · exact hdiff_nat u.val u0.val hle hdvdZ'
      · have hd' : (M' : ℤ) ∣ ((A / g : ℕ) : ℤ) * ((u0.val : ℤ) - (u.val : ℤ)) := by
          rcases hdvdZ' with ⟨t, ht⟩
          exact ⟨-t, by linarith only [ht]⟩
        exact (hdiff_nat u0.val u.val hle hd').symm
    -- Inject `S` into `Finset.range (K / M * g)` via `u ↦ u.val / M'`!
    have hinj : S.card ≤ (Finset.range (K / M * g)).card := by
      refine Finset.card_le_card_of_injOn (fun u : ZMod K => u.val / M') ?_ ?_
      · intro u _
        simp only [Finset.mem_coe, Finset.mem_range]
        have hlt : u.val < (K / M * g) * M' := by have := ZMod.val_lt u; omega
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · intro u1 hu1 u2 hu2 hq
        dsimp only at hq
        have hr1 := hmod_const u1 (Finset.mem_coe.mp hu1)
        have hr2 := hmod_const u2 (Finset.mem_coe.mp hu2)
        have hd1 := Nat.div_add_mod u1.val M'
        have hd2 := Nat.div_add_mod u2.val M'
        exact ZMod.val_injective K (by rw [← hd1, ← hd2, hq, hr1, hr2])
    rw [Finset.card_range] at hinj
    exact le_trans hinj (Nat.mul_le_mul_left _ hg_le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

private lemma barrier59_all_r_pure_wavelet_b35 (r : ℕ) (hr : 1 ≤ r)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
      ∃ u : ZMod (3 ^ (L + r)), u.val % 3 = 2 ∧
        ∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
          2 / (2 - p) - ε ≤ syrIterP3 1 p L r f u := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  have hq2_lt : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
  have h2p_pos : 0 < 2 - p := by linarith only [hp1]
  have hC0_pos : 0 < 2 * (r : ℝ) * (3 / (2 - p)) ^ r := by positivity
  -- Step 1: Choose `D ≥ 1` so `2 * r * (3/(2-p))^r * (q^2)^D ≤ ε / 2`
  have hD_ex : ∃ D : ℕ, 1 ≤ D ∧ 2 * (r : ℝ) * (3 / (2 - p)) ^ r * (q ^ 2) ^ D ≤ ε / 2 := by
    have htend := exists_pow_lt_of_lt_one (div_pos (show 0 < ε / 2 by linarith only [hε]) hC0_pos) hq2_lt
    obtain ⟨D, hDlt⟩ := htend
    refine ⟨D + 1, by omega, ?_⟩
    have hle : (q ^ 2) ^ (D + 1) ≤ (q ^ 2) ^ D := by
      rw [pow_succ]; nlinarith only [hq2_lt, pow_nonneg (show 0 ≤ q ^ 2 by positivity) D]
    have h1 : (q ^ 2) ^ (D + 1) < (ε / 2) / (2 * (r : ℝ) * (3 / (2 - p)) ^ r) :=
      lt_of_le_of_lt hle hDlt
    have h2 := (lt_div_iff₀ hC0_pos).mp h1
    linarith only [h2]
  obtain ⟨D, hD1, hD_tail⟩ := hD_ex
  -- Step 2: Fixed bound `B_bad = (2 * D)^(2 * r) * (3 * 2^(2 * r * D))` independent of `L`!
  set B_bad : ℕ := (2 * D) ^ (2 * r) * (3 * 2 ^ (2 * r * D))
  -- Choose `L0 ≥ 2` large enough that:
  -- (a) `D ≤ 3 ^ L0`,
  -- (b) `2 ^ (2 * r * D) * 3 ^ r < 3 ^ (L0 + r - 1)`,
  -- (c) `(B_bad : ℝ) * (3 / (2 - p)) ^ r ≤ (ε / 2) * (3 ^ (L0 + r - 1) : ℝ)`!
  have hL0_ex : ∃ L0 : ℕ, 2 ≤ L0 ∧ D ≤ 3 ^ L0 ∧
      B_bad < 3 ^ (L0 + r - 1) ∧
      2 ^ (2 * r * D) * 3 ^ r < 3 ^ (L0 + r - 1) ∧
      (B_bad : ℝ) * (3 / (2 - p)) ^ r < (ε / 2) * (3 ^ (L0 + r - 1) : ℝ) := by
    have hgrow : ∀ M : ℕ, ∃ n : ℕ, M < 3 ^ n := by
      intro M; refine ⟨M + 1, ?_⟩
      have h1 : M + 1 ≤ 2 ^ (M + 1) := le_of_lt (Nat.lt_two_pow_self)
      have h2 : 2 ^ (M + 1) ≤ 3 ^ (M + 1) := Nat.pow_le_pow_left (by decide) _
      omega
    obtain ⟨n1, hn1⟩ := hgrow D
    obtain ⟨n2, hn2⟩ := hgrow (2 ^ (2 * r * D) * 3 ^ r)
    obtain ⟨n3, hn3⟩ := hgrow (Nat.ceil (((B_bad : ℝ) * (3 / (2 - p)) ^ r) / (ε / 2)) + 1)
    obtain ⟨n4, hn4⟩ := hgrow B_bad
    set L0 := max 2 (max n1 (max n2 (max n3 n4))) + 1
    refine ⟨L0, by omega, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_of_lt hn1) (Nat.pow_le_pow_right (by decide) (by omega))
    · exact lt_of_lt_of_le hn4 (Nat.pow_le_pow_right (by decide) (by omega))
    · exact lt_of_lt_of_le hn2 (Nat.pow_le_pow_right (by decide) (by omega))
    · have h3le : 3 ^ n3 ≤ 3 ^ (L0 + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3gt : (((B_bad : ℝ) * (3 / (2 - p)) ^ r) / (ε / 2)) < (3 ^ (L0 + r - 1) : ℝ) := by
        have hceil := Nat.le_ceil (((B_bad : ℝ) * (3 / (2 - p)) ^ r) / (ε / 2))
        have hnat : Nat.ceil (((B_bad : ℝ) * (3 / (2 - p)) ^ r) / (ε / 2)) + 1 < 3 ^ (L0 + r - 1) :=
          lt_of_lt_of_le hn3 h3le
        have hnatR : ((Nat.ceil (((B_bad : ℝ) * (3 / (2 - p)) ^ r) / (ε / 2)) + 1 : ℕ) : ℝ) <
            (3 ^ (L0 + r - 1) : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR; linarith only [hceil, hnatR]
      have hmul := (div_lt_iff₀ (show 0 < ε / 2 by linarith only [hε])).mp h3gt
      linarith only [hmul]
  obtain ⟨L0, hL0_2, hL0_D, hL0_B, hL0_sep, hL0_bad⟩ := hL0_ex
  refine ⟨L0, hL0_2, fun L hLL0 => ?_⟩
  have hL2 : 2 ≤ L := by omega
  have hDL : D ≤ 3 ^ L := le_trans hL0_D (Nat.pow_le_pow_right (by decide) hLL0)
  have hBL : B_bad < 3 ^ (L + r - 1) :=
    lt_of_lt_of_le hL0_B (Nat.pow_le_pow_right (by decide) (by omega))
  have hsepL : 2 ^ (2 * r * D) * 3 ^ r < 3 ^ (L + r - 1) :=
    lt_of_lt_of_le hL0_sep (Nat.pow_le_pow_right (by decide) (by omega))
  have hbadL : (B_bad : ℝ) * (3 / (2 - p)) ^ r < (ε / 2) * (3 ^ (L + r - 1) : ℝ) := by
    have hpow : (3 ^ (L0 + r - 1) : ℝ) ≤ (3 ^ (L + r - 1) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : L0 + r - 1 ≤ L + r - 1)
    nlinarith only [hL0_bad, hpow, hε]
  -- Define the "bad" set of `u ∈ ZMod (3^(L+r))` where two distinct `D`-truncated support points share a `mod 3^(L-1)` fiber!
  set W_trunc : ZMod (3 ^ (L + r)) → ZMod (3 ^ L) → ℝ := fun u =>
    iterAdjTruncP3_b35 1 p D L r (fun z => if z = u then 1 else 0)
  set Bad : Finset (ZMod (3 ^ (L + r))) :=
    Finset.univ.filter (fun u =>
      ∃ x1 x2 : ZMod (3 ^ L), x1 ≠ x2 ∧
        W_trunc u x1 ≠ 0 ∧ W_trunc u x2 ≠ 0 ∧
        x1.val % 3 ^ (L - 1) = x2.val % 3 ^ (L - 1))
  -- Step 3: Prove `Bad.card ≤ B_bad` using `§1` Exact `2`-Adic IFS Separation Theorem!
  have hBad_card : Bad.card ≤ B_bad := by
    set Box : Finset (Fin r → Fin (2 * D)) := Finset.univ
    set toWord : (Fin r → Fin (2 * D)) → (Fin r → ℕ) := fun f i => (f i).val + 1
    set Sol : (Fin r → Fin (2 * D)) × (Fin r → Fin (2 * D)) → Finset (ZMod (3 ^ (L + r))) :=
      fun vw =>
        if toWord vw.1 = toWord vw.2 then ∅
        else Finset.univ.filter (fun u =>
          ((2 : ZMod (3 ^ (L + r - 1))) ^ (ifsWordSum (toWord vw.1)) -
            (2 : ZMod (3 ^ (L + r - 1))) ^ (ifsWordSum (toWord vw.2))) *
              (u.val : ZMod (3 ^ (L + r - 1))) =
          (ifsWordNum 3 (toWord vw.1) : ZMod (3 ^ (L + r - 1))) -
            (ifsWordNum 3 (toWord vw.2) : ZMod (3 ^ (L + r - 1))))
    have hBad_sub : Bad ⊆ (Box ×ˢ Box).biUnion Sol := by
      intro u hu
      obtain ⟨x1, x2, hxne, hw1, hw2, hfib⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨v1, hv1_bd, hv1_eq⟩ := iterAdjTruncP3_support_word_b35 hp0 hp1 D L r u x1 hw1
      obtain ⟨v2, hv2_bd, hv2_eq⟩ := iterAdjTruncP3_support_word_b35 hp0 hp1 D L r u x2 hw2
      have hv_ne : v1 ≠ v2 := by
        intro heq; subst heq
        have h3eq : (3 : ZMod (3 ^ (L + r))) ^ r * (x1.val : ZMod (3 ^ (L + r))) =
            (3 : ZMod (3 ^ (L + r))) ^ r * (x2.val : ZMod (3 ^ (L + r))) := by
          rw [hv1_eq, hv2_eq]
        have hcast : ((3 ^ r * x1.val : ℕ) : ZMod (3 ^ (L + r))) =
            ((3 ^ r * x2.val : ℕ) : ZMod (3 ^ (L + r))) := by push_cast; exact h3eq
        rw [ZMod.natCast_eq_natCast_iff'] at hcast
        have hpow : 3 ^ (L + r) = 3 ^ r * 3 ^ L := by rw [← pow_add, add_comm]
        rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcast
        have hmod : x1.val % 3 ^ L = x2.val % 3 ^ L :=
          Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) r) hcast
        rw [Nat.mod_eq_of_lt (ZMod.val_lt x1), Nat.mod_eq_of_lt (ZMod.val_lt x2)] at hmod
        exact hxne (ZMod.val_injective (3 ^ L) hmod)
      set f1 : Fin r → Fin (2 * D) := fun i => ⟨v1 i - 1, by have := hv1_bd i; omega⟩
      set f2 : Fin r → Fin (2 * D) := fun i => ⟨v2 i - 1, by have := hv2_bd i; omega⟩
      have hf1 : toWord f1 = v1 := by funext i; dsimp only [toWord, f1]; have := hv1_bd i; omega
      have hf2 : toWord f2 = v2 := by funext i; dsimp only [toWord, f2]; have := hv2_bd i; omega
      rw [Finset.mem_biUnion]
      refine ⟨(f1, f2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      dsimp only [Sol]
      rw [hf1, hf2]
      simp only [hv_ne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      -- Project `hv1_eq` and `hv2_eq` modulo `3 ^ (L + r - 1)`!
      have hdvd : 3 ^ (L + r - 1) ∣ 3 ^ (L + r) := Nat.pow_dvd_pow 3 (by omega)
      set castH := ZMod.castHom hdvd (ZMod (3 ^ (L + r - 1)))
      have hp1' := congrArg castH hv1_eq
      have hp2' := congrArg castH hv2_eq
      simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat] at hp1' hp2'
      have hu_cast : castH u = (u.val : ZMod (3 ^ (L + r - 1))) := by
        rw [← map_natCast castH, ZMod.natCast_zmod_val]
      have hx_cast : (3 : ZMod (3 ^ (L + r - 1))) ^ r * (x1.val : ZMod (3 ^ (L + r - 1))) =
          (3 : ZMod (3 ^ (L + r - 1))) ^ r * (x2.val : ZMod (3 ^ (L + r - 1))) := by
        have hnat : ((3 ^ r * x1.val : ℕ) : ZMod (3 ^ (L + r - 1))) =
            ((3 ^ r * x2.val : ℕ) : ZMod (3 ^ (L + r - 1))) := by
          rw [ZMod.natCast_eq_natCast_iff']
          have hpow : 3 ^ (L + r - 1) = 3 ^ r * 3 ^ (L - 1) := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hfib]
        push_cast at hnat; exact hnat
      rw [hu_cast] at hp1' hp2'
      linear_combination hx_cast - hp1' + hp2'
    have hSol_card : ∀ vw ∈ Box ×ˢ Box, (Sol vw).card ≤ 3 * 2 ^ (2 * r * D) := by
      intro vw _
      dsimp only [Sol]
      by_cases heq : toWord vw.1 = toWord vw.2
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        set v1 := toWord vw.1
        set v2 := toWord vw.2
        have hv1_ge : ∀ i, 1 ≤ v1 i := fun i => by dsimp only [v1, toWord]; omega
        have hv2_ge : ∀ i, 1 ≤ v2 i := fun i => by dsimp only [v2, toWord]; omega
        have hv1_le : ∀ i, v1 i ≤ 2 * D := fun i => by dsimp only [v1, toWord]; have := (vw.1 i).isLt; omega
        have hv2_le : ∀ i, v2 i ≤ 2 * D := fun i => by dsimp only [v2, toWord]; have := (vw.2 i).isLt; omega
        have hS_le : ∀ (w : Fin r → ℕ), (∀ i, w i ≤ 2 * D) → ifsWordSum w ≤ 2 * r * D := by
          intro w hw
          have hgen : ∀ {m : ℕ} (w : Fin m → ℕ), (∀ i, w i ≤ 2 * D) → ifsWordSum w ≤ m * (2 * D) := by
            intro m; induction m with
            | zero => intro _ _; simp [ifsWordSum]
            | succ m ihm =>
              intro w hw; unfold ifsWordSum
              have h1 := ihm (fun i => w i.castSucc) (fun i => hw i.castSucc)
              have h2 := hw (Fin.last m)
              nlinarith
          have h := hgen w hw; linarith only [h]
        have hN_le : ∀ (w : Fin r → ℕ), (∀ i, w i ≤ 2 * D) → ifsWordNum 3 w < 2 ^ (2 * r * D) * 3 ^ r := by
          intro w hw
          rw [ifsWordNum_eq_tailSum_b35]
          have htail : ∀ j : Fin r, ifsTailSum w j ≤ 2 * r * D := by
            intro j; unfold ifsTailSum
            calc ∑ i : Fin r, (if j.val < i.val then w i else 0)
                ≤ ∑ _i : Fin r, (2 * D) := Finset.sum_le_sum fun i _ => by split_ifs <;> [exact hw i; omega]
              _ = r * (2 * D) := by simp
              _ = 2 * r * D := by ring
          have hsum3 : ∑ j : Fin r, 3 ^ j.val < 3 ^ r := by
            rw [Fin.sum_univ_eq_sum_range (fun j => 3 ^ j) r]
            have h2 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, 3 ^ j = 3 ^ n - 1 := by
              intro n; induction n with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
                have : 1 ≤ 3 ^ m := pow_pos (by decide : 0 < 3) m; omega
            have h2r := h2 r
            have : 1 ≤ 3 ^ r := pow_pos (by decide : 0 < 3) r; omega
          calc ∑ j : Fin r, 3 ^ j.val * 2 ^ ifsTailSum w j
              ≤ ∑ j : Fin r, 3 ^ j.val * 2 ^ (2 * r * D) :=
                Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (htail j))
            _ = (∑ j : Fin r, 3 ^ j.val) * 2 ^ (2 * r * D) := by rw [← Finset.sum_mul]
            _ < 3 ^ r * 2 ^ (2 * r * D) := Nat.mul_lt_mul_of_pos_right hsum3 (pow_pos (by decide) _)
            _ = 2 ^ (2 * r * D) * 3 ^ r := by ring
        by_cases hSeq : ifsWordSum v1 = ifsWordSum v2
        · -- Case 1: `S1 = S2` ⇒ by §1 Exact 2-Adic IFS Separation, `N1 ≠ N2`, and both `< 3^(L+r-1)`, so `0` solutions!
          have hN_ne : ifsWordNum 3 v1 ≠ ifsWordNum 3 v2 := by
            intro hNeq
            apply heq
            exact ifsWordTrans_inj_b35 (q := 3) (by decide) v1 v2 hv1_ge hv2_ge
              (by unfold ifsWordTrans; rw [hSeq, hNeq])
          have hN1_lt : ifsWordNum 3 v1 < 3 ^ (L + r - 1) := lt_trans (hN_le v1 hv1_le) hsepL
          have hN2_lt : ifsWordNum 3 v2 < 3 ^ (L + r - 1) := lt_trans (hN_le v2 hv2_le) hsepL
          have hdiff_ne : (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) -
              (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1))) ≠ 0 := by
            intro h0
            have hcast : (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) =
                (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1))) := sub_eq_zero.mp h0
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hN1_lt, Nat.mod_eq_of_lt hN2_lt] at hcast
            exact hN_ne hcast
          have hempty : (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u =>
              ((2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v1 - (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v2) *
                (u.val : ZMod (3 ^ (L + r - 1))) =
              (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1)))) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rw [hSeq, sub_self, zero_mul]; exact Ne.symm hdiff_ne
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · -- Case 2: `S1 ≠ S2` ⇒ linear congruence with coefficient `A = |2^S1 - 2^S2| ≤ 2^(2*r*D)`!
          have hKM : 3 ^ (L + r - 1) ∣ 3 ^ (L + r) := Nat.pow_dvd_pow 3 (by omega)
          have hdiv3 : 3 ^ (L + r) / 3 ^ (L + r - 1) = 3 := by
            have hp : 3 ^ (L + r) = 3 ^ (L + r - 1) * 3 := by rw [← pow_succ]; congr 1; omega
            rw [hp, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 3) _)]
          rcases Nat.lt_or_gt_of_ne hSeq with hlt | hgt
          · set A := 2 ^ ifsWordSum v2 - 2 ^ ifsWordSum v1
            have hA1 : 1 ≤ A := by
              have : 2 ^ ifsWordSum v1 < 2 ^ ifsWordSum v2 := Nat.pow_lt_pow_right (by decide) hlt
              omega
            have hA_le : A ≤ 2 ^ (2 * r * D) := by
              have h1 : 2 ^ ifsWordSum v2 ≤ 2 ^ (2 * r * D) := Nat.pow_le_pow_right (by decide) (hS_le v2 hv2_le)
              exact le_trans (Nat.sub_le _ _) h1
            have hAM : A ≤ 3 ^ (L + r - 1) := by
              have h3r : 1 ≤ 3 ^ r := pow_pos (by decide : 0 < 3) r
              have hle : 2 ^ (2 * r * D) ≤ 2 ^ (2 * r * D) * 3 ^ r := Nat.le_mul_of_pos_right _ h3r
              exact le_trans hA_le (le_trans hle (le_of_lt hsepL))
            set C := ((ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1)))).val
            have hC : (C : ZMod (3 ^ (L + r - 1))) =
                (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) :=
              ZMod.natCast_zmod_val _
            have hA_cast : (A : ZMod (3 ^ (L + r - 1))) =
                (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v2 - (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v1 := by
              have hle : 2 ^ ifsWordSum v1 ≤ 2 ^ ifsWordSum v2 := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
              dsimp only [A]; rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]; norm_num
            have hfeq : (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u =>
                ((2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v1 - (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v2) *
                  (u.val : ZMod (3 ^ (L + r - 1))) =
                (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1)))) =
              (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u =>
                (A : ZMod (3 ^ (L + r - 1))) * (u.val : ZMod (3 ^ (L + r - 1))) = (C : ZMod (3 ^ (L + r - 1)))) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA_cast, hC]
              constructor <;> intro h <;> linear_combination -h
            rw [hfeq]
            have hbd := count_congr_solutions_b35 (M := 3 ^ (L + r - 1)) (K := 3 ^ (L + r)) (A := A) (C := C)
              (pow_pos (by decide : 0 < 3) _) hKM hA1 hAM
            rw [hdiv3] at hbd
            exact le_trans hbd (Nat.mul_le_mul_left 3 hA_le)
          · set A := 2 ^ ifsWordSum v1 - 2 ^ ifsWordSum v2
            have hA1 : 1 ≤ A := by
              have : 2 ^ ifsWordSum v2 < 2 ^ ifsWordSum v1 := Nat.pow_lt_pow_right (by decide) hgt
              omega
            have hA_le : A ≤ 2 ^ (2 * r * D) := by
              have h1 : 2 ^ ifsWordSum v1 ≤ 2 ^ (2 * r * D) := Nat.pow_le_pow_right (by decide) (hS_le v1 hv1_le)
              exact le_trans (Nat.sub_le _ _) h1
            have hAM : A ≤ 3 ^ (L + r - 1) := by
              have h3r : 1 ≤ 3 ^ r := pow_pos (by decide : 0 < 3) r
              have hle : 2 ^ (2 * r * D) ≤ 2 ^ (2 * r * D) * 3 ^ r := Nat.le_mul_of_pos_right _ h3r
              exact le_trans hA_le (le_trans hle (le_of_lt hsepL))
            set C := ((ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1)))).val
            have hC : (C : ZMod (3 ^ (L + r - 1))) =
                (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1))) :=
              ZMod.natCast_zmod_val _
            have hA_cast : (A : ZMod (3 ^ (L + r - 1))) =
                (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v1 - (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v2 := by
              have hle : 2 ^ ifsWordSum v2 ≤ 2 ^ ifsWordSum v1 := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
              dsimp only [A]; rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]; norm_num
            have hfeq : (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u =>
                ((2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v1 - (2 : ZMod (3 ^ (L + r - 1))) ^ ifsWordSum v2) *
                  (u.val : ZMod (3 ^ (L + r - 1))) =
                (ifsWordNum 3 v1 : ZMod (3 ^ (L + r - 1))) - (ifsWordNum 3 v2 : ZMod (3 ^ (L + r - 1)))) =
              (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u =>
                (A : ZMod (3 ^ (L + r - 1))) * (u.val : ZMod (3 ^ (L + r - 1))) = (C : ZMod (3 ^ (L + r - 1)))) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA_cast, hC]
            rw [hfeq]
            have hbd := count_congr_solutions_b35 (M := 3 ^ (L + r - 1)) (K := 3 ^ (L + r)) (A := A) (C := C)
              (pow_pos (by decide : 0 < 3) _) hKM hA1 hAM
            rw [hdiv3] at hbd
            exact le_trans hbd (Nat.mul_le_mul_left 3 hA_le)
    calc Bad.card
        ≤ ((Box ×ˢ Box).biUnion Sol).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ vw ∈ Box ×ˢ Box, (Sol vw).card := Finset.card_biUnion_le
      _ ≤ ∑ _vw ∈ Box ×ˢ Box, (3 * 2 ^ (2 * r * D)) := Finset.sum_le_sum hSol_card
      _ = (Box ×ˢ Box).card * (3 * 2 ^ (2 * r * D)) := by simp
      _ = B_bad := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        dsimp only [B_bad]
        rw [← pow_add, show r + r = 2 * r by omega]
  -- Step 4: Pigeonhole over `Good2 = {u : u.val % 3 = 2} \ Bad` to get `u_*` with `T^r(1)(u_*) ≥ 2/(2-p) - ε/2`!
  set S2 := (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u => u.val % 3 = 2)
  set Good2 := S2 \ Bad
  have hS2_card : S2.card = 3 ^ (L + r - 1) := by
    have hpow : 3 ^ (L + r) = 3 * 3 ^ (L + r - 1) := by
      have : L + r = (L + r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [← Finset.card_range (3 ^ (L + r - 1))]
    refine Finset.card_bij (fun u _ => u.val / 3) ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_range]; have h := ZMod.val_lt u; omega
    · intro u1 hu1 u2 hu2 hq
      have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
      exact ZMod.val_injective _ (by omega)
    · intro m hm
      have hmlt : m < 3 ^ (L + r - 1) := Finset.mem_range.mp hm
      have hlt : 3 * m + 2 < 3 ^ (L + r) := by omega
      refine ⟨((3 * m + 2 : ℕ) : ZMod (3 ^ (L + r))), ?_, ?_⟩
      · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
  have hGood_sum : (2 / (2 - p) - ε / 2) * (3 ^ (L + r - 1) : ℝ) <
      ∑ u ∈ Good2, syrIterP3 1 p L r (indU3 L) u := by
    have htot := syrIterP3_pigeonhole_mod3_eq2_b35 hp0 hp1 (by omega : 1 ≤ L) hr
    have hsplit : ∑ u ∈ S2, syrIterP3 1 p L r (indU3 L) u =
        (∑ u ∈ Good2, syrIterP3 1 p L r (indU3 L) u) +
        (∑ u ∈ S2 ∩ Bad, syrIterP3 1 p L r (indU3 L) u) := by
      rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
        Finset.sdiff_union_inter]
    have hbad_sum : ∑ u ∈ S2 ∩ Bad, syrIterP3 1 p L r (indU3 L) u ≤ (B_bad : ℝ) * (3 / (2 - p)) ^ r := by
      have h1 : ∑ u ∈ S2 ∩ Bad, syrIterP3 1 p L r (indU3 L) u ≤
          ∑ _u ∈ S2 ∩ Bad, (3 / (2 - p)) ^ r :=
        Finset.sum_le_sum fun u _ => (syrIterP3_trunc_bounds_b35 hp0 hp1 hDL r).2.2.1 u
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc : ((S2 ∩ Bad).card : ℝ) ≤ (B_bad : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hBad_card
      exact le_trans h1 (mul_le_mul_of_nonneg_right hc (by positivity))
    linarith only [htot, hsplit, hbad_sum, hbadL]
  have hGood_ne : Good2.Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 : S2.card - Bad.card ≤ Good2.card := Finset.le_card_sdiff Bad S2
    omega
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image Good2 (fun y => syrIterP3 1 p L r (indU3 L) y) hGood_ne
  have hu_S2 : u ∈ S2 := (Finset.mem_sdiff.mp hu_mem).1
  have hu_notBad : u ∉ Bad := (Finset.mem_sdiff.mp hu_mem).2
  have hu_mod3 : u.val % 3 = 2 := (Finset.mem_filter.mp hu_S2).2
  have hu_val_nn : 0 ≤ syrIterP3 1 p L r (indU3 L) u :=
    le_trans ((syrIterP3_trunc_bounds_b35 hp0 hp1 hDL r).1 u) ((syrIterP3_trunc_bounds_b35 hp0 hp1 hDL r).2.1 u)
  have hu_ge : 2 / (2 - p) - ε / 2 ≤ syrIterP3 1 p L r (indU3 L) u := by
    have hsum_le : ∑ y ∈ Good2, syrIterP3 1 p L r (indU3 L) y ≤
        (3 ^ (L + r - 1) : ℝ) * syrIterP3 1 p L r (indU3 L) u := by
      have h1 : ∑ y ∈ Good2, syrIterP3 1 p L r (indU3 L) y ≤
          (Good2.card : ℝ) * syrIterP3 1 p L r (indU3 L) u := by
        calc ∑ y ∈ Good2, syrIterP3 1 p L r (indU3 L) y
            ≤ ∑ _y ∈ Good2, syrIterP3 1 p L r (indU3 L) u := Finset.sum_le_sum hu_max
          _ = (Good2.card : ℝ) * syrIterP3 1 p L r (indU3 L) u := by simp
      have hcard_le : (Good2.card : ℝ) ≤ (3 ^ (L + r - 1) : ℝ) := by
        have hc : Good2.card ≤ 3 ^ (L + r - 1) := by
          rw [← hS2_card]; exact Finset.card_le_card Finset.sdiff_subset
        exact_mod_cast hc
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le hu_val_nn)
    have hpos : (0 : ℝ) < (3 ^ (L + r - 1) : ℝ) := by positivity
    nlinarith only [hGood_sum, hsum_le, hpos]
  -- Step 5: `W_full ≥ W_trunc ≥ 0` pointwise, and since `u ∉ Bad`, `fiberSpread3 (W_trunc u) = syrIterTruncP3 (indU3 L) u`!
  set W_full : ZMod (3 ^ L) → ℝ := iterAdjP3 1 p L r (fun z => if z = u then 1 else 0)
  have hW_props : ∀ x : ZMod (3 ^ L), 0 ≤ W_trunc u x ∧ W_trunc u x ≤ W_full x := by
    have hgen : ∀ (m : ℕ) (g : ZMod (3 ^ L) → ℝ), (∀ z, 0 ≤ g z) →
        (∀ y, 0 ≤ syrIterTruncP3_b35 1 p D L m g y ∧
          syrIterTruncP3_b35 1 p D L m g y ≤ syrIterP3 1 p L m g y) := by
      intro m g hg0
      induction m with
      | zero => intro y; exact ⟨hg0 y, le_rfl⟩
      | succ m ihm =>
        have hDm : D ≤ 3 ^ (L + m) := le_trans hDL (Nat.pow_le_pow_right (by decide) (by omega))
        have hmono_t : ∀ y, syrStepTruncP3_b35 1 p D (L + m) (syrIterTruncP3_b35 1 p D L m g) y ≤
            syrStepTruncP3_b35 1 p D (L + m) (syrIterP3 1 p L m g) y := by
          intro y
          have hrm : ∀ x, resolventTruncP3_b35 (1 - p) D (L + m) (syrIterTruncP3_b35 1 p D L m g) x ≤
              resolventTruncP3_b35 (1 - p) D (L + m) (syrIterP3 1 p L m g) x := by
            intro x; unfold resolventTruncP3_b35
            exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ihm _).2 (by positivity)
          unfold syrStepTruncP3_b35 liftEP3
          by_cases hy : y.val % 3 = 0
          · simp [hy]
          · simp only [hy, ↓reduceIte]
            by_cases hact : (2 ^ 1 * y.val) % 3 = 1
            · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hrm _) (by positivity)
            · simp only [hact, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hrm _) (by positivity)
        have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, syrIterP3 1 p L m g x ≤ M := by
          refine ⟨∑ x : ZMod (3 ^ (L + m)), syrIterP3 1 p L m g x,
            Finset.sum_nonneg fun x _ => le_trans (ihm x).1 (ihm x).2, fun x =>
            Finset.single_le_sum (fun z _ => le_trans (ihm z).1 (ihm z).2) (Finset.mem_univ x)⟩
        obtain ⟨M, hM0, hMb⟩ := hM_ex
        have hsb := syrStepLP3_trunc_bounds_b35 hp0 hp1 hDm (syrIterP3 1 p L m g) M hM0
          (fun x => le_trans (ihm x).1 (ihm x).2) hMb
        have hst := syrStepLP3_trunc_bounds_b35 hp0 hp1 hDm (syrIterTruncP3_b35 1 p D L m g) M hM0
          (fun x => (ihm x).1) (fun x => le_trans (ihm x).2 (hMb x))
        exact fun y => ⟨hst.1 y, le_trans (hmono_t y) (hsb.2.1 y)⟩
    intro x
    have hdx_nn : ∀ z : ZMod (3 ^ L), 0 ≤ (if z = x then (1 : ℝ) else 0) := by
      intro z; split_ifs <;> norm_num
    have hwt : W_trunc u x = syrIterTruncP3_b35 1 p D L r (fun z => if z = x then 1 else 0) u := by
      have h := iterAdjTruncP3_adjoint_b35 1 p D L r (fun z => if z = u then 1 else 0)
        (fun z => if z = x then 1 else 0)
      have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) *
          syrIterTruncP3_b35 1 p D L r (fun z => if z = x then 1 else 0) y =
          syrIterTruncP3_b35 1 p D L r (fun z => if z = x then 1 else 0) u := by
        rw [Finset.sum_eq_single u]; · simp
        · intro y _ hyu; simp [hyu]
        · intro hm; exact absurd (Finset.mem_univ u) hm
      have hR1 : ∑ z : ZMod (3 ^ L), W_trunc u z * (if z = x then (1 : ℝ) else 0) = W_trunc u x := by
        rw [Finset.sum_eq_single x]; · simp
        · intro z _ hzx; simp [hzx]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      rw [hL1] at h; change _ = ∑ z : ZMod (3 ^ L), W_trunc u z * (if z = x then (1 : ℝ) else 0) at h
      rw [hR1] at h; exact h.symm
    have hwf : W_full x = syrIterP3 1 p L r (fun z => if z = x then 1 else 0) u := by
      have h := iterAdjP3_adjoint_b35 1 p L r (fun z => if z = u then 1 else 0)
        (fun z => if z = x then 1 else 0)
      have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) *
          syrIterP3 1 p L r (fun z => if z = x then 1 else 0) y =
          syrIterP3 1 p L r (fun z => if z = x then 1 else 0) u := by
        rw [Finset.sum_eq_single u]; · simp
        · intro y _ hyu; simp [hyu]
        · intro hm; exact absurd (Finset.mem_univ u) hm
      have hR1 : ∑ z : ZMod (3 ^ L), W_full z * (if z = x then (1 : ℝ) else 0) = W_full x := by
        rw [Finset.sum_eq_single x]; · simp
        · intro z _ hzx; simp [hzx]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      rw [hL1] at h; change _ = ∑ z : ZMod (3 ^ L), W_full z * (if z = x then (1 : ℝ) else 0) at h
      rw [hR1] at h; exact h.symm
    rw [hwt, hwf]; exact hgen r _ hdx_nn u
  have hspread_eq : fiberSpread3 L (W_trunc u) = syrIterTruncP3_b35 1 p D L r (indU3 L) u := by
    have h1 := iterAdjTruncP3_adjoint_b35 1 p D L r (fun z => if z = u then 1 else 0) (indU3 L)
    have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) *
        syrIterTruncP3_b35 1 p D L r (indU3 L) y = syrIterTruncP3_b35 1 p D L r (indU3 L) u := by
      rw [Finset.sum_eq_single u]; · simp
      · intro y _ hyu; simp [hyu]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    rw [hL1] at h1
    change syrIterTruncP3_b35 1 p D L r (indU3 L) u = ∑ x : ZMod (3 ^ L), W_trunc u x * indU3 L x at h1
    rw [h1, zmod_fiber_sum_b35 (by omega : 1 ≤ L)]
    unfold fiberSpread3
    have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
      cases L with | zero => omega | succ m => simp [pow_succ']
    have h3dvd : 3 ∣ 3 ^ (L - 1) := dvd_pow_self 3 (by omega)
    refine Finset.sum_congr rfl fun w _ => ?_
    have hval_j : ∀ j : ℕ, j < 3 →
        (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val = w.val + j * 3 ^ (L - 1) := by
      intro j hj
      have hlt : w.val + j * 3 ^ (L - 1) < 3 ^ L := by have := ZMod.val_lt w; nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hmod3 : ∀ j : ℕ, j < 3 →
        (((w.val + j * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val % 3 = w.val % 3 := by
      intro j hj
      rw [hval_j j hj, Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd,
        mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    by_cases hw : w.val % 3 = 0
    · simp only [hw, ↓reduceIte]
      unfold indU3
      rw [hmod3 0 (by decide), hmod3 1 (by decide), hmod3 2 (by decide), hw]; simp
    · simp only [hw, ↓reduceIte]
      unfold indU3
      rw [hmod3 0 (by decide), hmod3 1 (by decide), hmod3 2 (by decide)]
      simp only [hw, ↓reduceIte, mul_one]
      set x0 : ZMod (3 ^ L) := ((w.val + 0 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))
      set x1 : ZMod (3 ^ L) := ((w.val + 1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))
      set x2 : ZMod (3 ^ L) := ((w.val + 2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))
      have hne01 : x0 ≠ x1 := by
        intro h; have hv := congrArg ZMod.val h
        rw [hval_j 0 (by decide), hval_j 1 (by decide)] at hv
        have : 0 < 3 ^ (L - 1) := pow_pos (by decide) _; omega
      have hne02 : x0 ≠ x2 := by
        intro h; have hv := congrArg ZMod.val h
        rw [hval_j 0 (by decide), hval_j 2 (by decide)] at hv
        have : 0 < 3 ^ (L - 1) := pow_pos (by decide) _; omega
      have hne12 : x1 ≠ x2 := by
        intro h; have hv := congrArg ZMod.val h
        rw [hval_j 1 (by decide), hval_j 2 (by decide)] at hv
        have : 0 < 3 ^ (L - 1) := pow_pos (by decide) _; omega
      have hfib_eq : ∀ j1 j2 : ℕ, j1 < 3 → j2 < 3 →
          (((w.val + j1 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val % 3 ^ (L - 1) =
          (((w.val + j2 * 3 ^ (L - 1) : ℕ) : ZMod (3 ^ L))).val % 3 ^ (L - 1) := by
        intro j1 j2 h1 h2
        rw [hval_j j1 h1, hval_j j2 h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
      have hatmost1 : ∀ a b : ZMod (3 ^ L), a ≠ b → a.val % 3 ^ (L - 1) = b.val % 3 ^ (L - 1) →
          W_trunc u a = 0 ∨ W_trunc u b = 0 := by
        intro a b hab hf
        by_contra hboth
        rw [not_or] at hboth
        apply hu_notBad
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, a, b, hab, hboth.1, hboth.2, hf⟩
      have h01 := hatmost1 x0 x1 hne01 (hfib_eq 0 1 (by decide) (by decide))
      have h02 := hatmost1 x0 x2 hne02 (hfib_eq 0 2 (by decide) (by decide))
      have h12 := hatmost1 x1 x2 hne12 (hfib_eq 1 2 (by decide) (by decide))
      have ha0 := (hW_props x0).1; have hb0 := (hW_props x1).1; have hc0 := (hW_props x2).1
      rcases h01 with hz0 | hz1
      · rcases h12 with hz1' | hz2
        · rw [hz0, hz1']; simp [max_eq_right hc0, min_eq_left hc0]
        · rw [hz0, hz2]; simp [max_eq_left hb0, max_eq_right hb0, min_eq_right hb0]
      · rcases h02 with hz0' | hz2
        · rw [hz0', hz1]; simp [max_eq_right hc0, min_eq_left hc0]
        · rw [hz1, hz2]; simp [max_eq_left ha0, min_eq_right ha0]
  obtain ⟨f, hfW, hf1, hf_eq⟩ := (fiberSpread3_variational_b35 hL2 (W_trunc u)).2
  refine ⟨u, hu_mod3, f, hfW, hf1, ?_⟩
  have hTf_eq : syrIterP3 1 p L r f u = ∑ x : ZMod (3 ^ L), W_full x * f x := by
    have h := iterAdjP3_adjoint_b35 1 p L r (fun z => if z = u then 1 else 0) f
    have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) * syrIterP3 1 p L r f y =
        syrIterP3 1 p L r f u := by
      rw [Finset.sum_eq_single u]; · simp
      · intro y _ hyu; simp [hyu]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    rw [hL1] at h; exact h
  have hT1_eq : syrIterP3 1 p L r (indU3 L) u = ∑ x : ZMod (3 ^ L), W_full x * indU3 L x := by
    have h := iterAdjP3_adjoint_b35 1 p L r (fun z => if z = u then 1 else 0) (indU3 L)
    have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) * syrIterP3 1 p L r (indU3 L) y =
        syrIterP3 1 p L r (indU3 L) u := by
      rw [Finset.sum_eq_single u]; · simp
      · intro y _ hyu; simp [hyu]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    rw [hL1] at h; exact h
  have hTd1_eq : syrIterTruncP3_b35 1 p D L r (indU3 L) u = ∑ x : ZMod (3 ^ L), W_trunc u x * indU3 L x := by
    have h := iterAdjTruncP3_adjoint_b35 1 p D L r (fun z => if z = u then 1 else 0) (indU3 L)
    have hL1 : ∑ y : ZMod (3 ^ (L + r)), (if y = u then (1 : ℝ) else 0) *
        syrIterTruncP3_b35 1 p D L r (indU3 L) y = syrIterTruncP3_b35 1 p D L r (indU3 L) u := by
      rw [Finset.sum_eq_single u]; · simp
      · intro y _ hyu; simp [hyu]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    rw [hL1] at h; exact h
  have htail_ge : -(syrIterP3 1 p L r (indU3 L) u - syrIterTruncP3_b35 1 p D L r (indU3 L) u) ≤
      ∑ x : ZMod (3 ^ L), (W_full x - W_trunc u x) * f x := by
    rw [hT1_eq, hTd1_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : 0 ≤ W_full x - W_trunc u x := sub_nonneg.mpr (hW_props x).2
    by_cases hx : x.val % 3 = 0
    · rw [hfW.1 x hx]; unfold indU3; simp [hx]
    · unfold indU3; simp only [hx, ↓reduceIte, mul_one]
      have hf_lo : -1 ≤ f x := (abs_le.mp (hf1 x)).1
      nlinarith only [hnn, hf_lo]
  have hsplit_f : syrIterP3 1 p L r f u =
      (∑ x : ZMod (3 ^ L), W_trunc u x * f x) + ∑ x : ZMod (3 ^ L), (W_full x - W_trunc u x) * f x := by
    rw [hTf_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have htail_bd := (syrIterP3_trunc_bounds_b35 hp0 hp1 hDL r).2.2.2 u
  rw [hsplit_f, hf_eq, hspread_eq]
  linarith only [hu_ge, htail_ge, htail_bd, hD_tail]

/-- **Theorem 3 (`§3`, `[MO3A]` FORMAL BARRIER `#59` — Exact Adjoint, Dual Variational Wavelet
`L^∞` Formula, Universal `r = 1` Witness, & Unconditional All-`r`, All-`p ∈ (0, 1)` Pure-Wavelet
`L^∞` Non-Contraction)**. -/
theorem formal_barrier_59_all_r_pure_wavelet_linf_non_contraction :
    -- (1) Exact Adjoint `(T^r)^*` Identity & Dual Variational Pure-Wavelet `L^∞` Norm Formula
    (∀ (v_min : ℕ) (p : ℝ) (L r : ℕ) (w : ZMod (3 ^ (L + r)) → ℝ) (f : ZMod (3 ^ L) → ℝ),
      ∑ y : ZMod (3 ^ (L + r)), w y * syrIterP3 v_min p L r f y =
        ∑ x : ZMod (3 ^ L), iterAdjP3 v_min p L r w x * f x) ∧
    (∀ (L : ℕ) (W : ZMod (3 ^ L) → ℝ), 2 ≤ L →
      (∀ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f → (∀ x, |f x| ≤ 1) →
        |∑ x : ZMod (3 ^ L), W x * f x| ≤ fiberSpread3 L W) ∧
      (∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
        ∑ x : ZMod (3 ^ L), W x * f x = fiberSpread3 L W)) ∧
    -- (2) Exact Universal `r = 1` Formula (`> 1` ∀ `p ∈ (0, 1)`, `4800/3367 > 142/100` at `γ = 0`)
    ((∀ (p : ℝ) (L : ℕ), 0 < p → p < 1 → 1 ≤ L →
        syrStepLP3 1 p L (indU3 L) (2 : ZMod (3 ^ (L + 1))) =
          3 * p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 6) ∧
        1 < 3 * p * (1 + (1 - p) ^ 2) / (1 - (1 - p) ^ 6)) ∧
      (∀ L : ℕ, 1 ≤ L →
        syrStepLP3 1 (1 / 4 : ℝ) L (indU3 L) (2 : ZMod (3 ^ (L + 1))) = 4800 / 3367 ∧
        (142 / 100 : ℝ) < syrStepLP3 1 (1 / 4 : ℝ) L (indU3 L) (2 : ZMod (3 ^ (L + 1))))) ∧
    -- (3) Universal All-`r` `‖T^r(1_{U_3})‖_∞ ≥ 2 / (2 - p) > 1` Pigeonhole Lower Bound
    (∀ (r : ℕ) (p : ℝ) (L : ℕ), 1 ≤ r → 0 < p → p < 1 → 1 ≤ L →
      ∃ u : ZMod (3 ^ (L + r)), u.val % 3 = 2 ∧ 2 / (2 - p) ≤ syrIterP3 1 p L r (indU3 L) u) ∧
    -- (4) UNCONDITIONAL ALL-`r`, ALL-`p ∈ (0, 1)` PURE-WAVELET `L^∞` NON-CONTRACTION (BARRIER `#59`!)
    (∀ (r : ℕ) (p : ℝ) (ε : ℝ), 1 ≤ r → 0 < p → p < 1 → 0 < ε →
      ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ u : ZMod (3 ^ (L + r)), u.val % 3 = 2 ∧
          ∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
            2 / (2 - p) - ε ≤ syrIterP3 1 p L r f u) ∧
    (∀ (r : ℕ) (p : ℝ), 1 ≤ r → 0 < p → p < 1 →
      ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ u : ZMod (3 ^ (L + r)), u.val % 3 = 2 ∧
          ∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
            1 + p / (2 * (2 - p)) ≤ syrIterP3 1 p L r f u ∧
            1 < syrIterP3 1 p L r f u) := by
  refine ⟨iterAdjP3_adjoint_b35, fun L W hL => fiberSpread3_variational_b35 hL W,
    ⟨fun p L hp0 hp1 hL => syrStepLP3_r1_at_two_exact_b35 hp0 hp1 hL, ?_⟩,
    ?_, fun r p ε hr hp0 hp1 hε => barrier59_all_r_pure_wavelet_b35 r hr hp0 hp1 hε, ?_⟩
  · intro L hL
    have h := (syrStepLP3_r1_at_two_exact_b35 (p := 1 / 4) (by norm_num) (by norm_num) hL).1
    rw [h]; constructor <;> norm_num
  · intro r p L hr hp0 hp1 hL
    have hsum := syrIterP3_pigeonhole_mod3_eq2_b35 hp0 hp1 hL hr
    set S2 := (Finset.univ : Finset (ZMod (3 ^ (L + r)))).filter (fun u => u.val % 3 = 2)
    have hS2_card : S2.card = 3 ^ (L + r - 1) := by
      have hpow : 3 ^ (L + r) = 3 * 3 ^ (L + r - 1) := by
        have : L + r = (L + r - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [← Finset.card_range (3 ^ (L + r - 1))]
      refine Finset.card_bij (fun u _ => u.val / 3) ?_ ?_ ?_
      · intro u _; simp only [Finset.mem_range]; have h := ZMod.val_lt u; omega
      · intro u1 hu1 u2 hu2 hq
        have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
        exact ZMod.val_injective _ (by omega)
      · intro m hm
        have hmlt : m < 3 ^ (L + r - 1) := Finset.mem_range.mp hm
        have hlt : 3 * m + 2 < 3 ^ (L + r) := by omega
        refine ⟨((3 * m + 2 : ℕ) : ZMod (3 ^ (L + r))), ?_, ?_⟩
        · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    have hne : S2.Nonempty := Finset.card_pos.mp (by rw [hS2_card]; exact pow_pos (by decide) _)
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S2 (fun y => syrIterP3 1 p L r (indU3 L) y) hne
    refine ⟨u, (Finset.mem_filter.mp hu).2, ?_⟩
    have hle : ∑ y ∈ S2, syrIterP3 1 p L r (indU3 L) y ≤ (S2.card : ℝ) * syrIterP3 1 p L r (indU3 L) u := by
      calc ∑ y ∈ S2, syrIterP3 1 p L r (indU3 L) y
          ≤ ∑ _y ∈ S2, syrIterP3 1 p L r (indU3 L) u := Finset.sum_le_sum hmax
        _ = (S2.card : ℝ) * syrIterP3 1 p L r (indU3 L) u := by simp
    rw [hsum, hS2_card] at hle
    have hpos : (0 : ℝ) < (3 ^ (L + r - 1) : ℝ) := by positivity
    push_cast at hle
    nlinarith only [hle, hpos]
  · intro r p hr hp0 hp1
    have h2p : 0 < 2 - p := by linarith only [hp1]
    have hε : 0 < p / (2 * (2 - p)) := by positivity
    obtain ⟨L0, hL0, hall⟩ := barrier59_all_r_pure_wavelet_b35 r hr hp0 hp1 hε
    refine ⟨L0, hL0, fun L hL => ?_⟩
    obtain ⟨u, hu, f, hfW, hf1, hge⟩ := hall L hL
    have heq : 2 / (2 - p) - p / (2 * (2 - p)) = 1 + p / (2 * (2 - p)) := by
      field_simp [ne_of_gt h2p]; ring
    rw [heq] at hge
    exact ⟨u, hu, f, hfW, hf1, hge, by linarith only [hge, hε]⟩

/-! ============================================================================================
    §4. Grand Capstone Master Theorem
    ============================================================================================ -/

/-- **Grand Capstone Master Theorem (`Batch 35`, `100%` Pure Theory, ZERO Finite Tables, ZERO
Measure Theory, ZERO Calculus, ZERO `ℂ`)**: unifies `§1` Exact `2`-Adic IFS Separation, `1`-Line
`v_min = 1` Entropy Inequality, `5x + 1`/`7x + 1` Garsia Singularity, & `SHIFT` Pigeonhole Garsia
Collapse, `§2` Pure-`ℝ` DFT Convolution `L^2`-Flattening & `2`-Line Entropic Additive-Doubling /
Ruzsa-Difference Reduction of Stage `647`, and `§3` Unconditional All-`r`, All-`p ∈ (0, 1)`
Pure-Wavelet `L^∞` Non-Contraction Formal Barrier `#59`! -/
theorem exact_two_adic_ifs_separation_shift_pigeonhole_garsia_entropic_doubling_and_barrier59_master :
    -- §1: Exact 2-Adic IFS Separation + Entropy + 5x+1/7x+1 Singularity + SHIFT Pigeonhole Collapse
    ((∀ (q k : ℕ), q % 2 = 1 → ∀ (v w : Fin k → ℕ),
        (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) → ifsWordTrans q v = ifsWordTrans q w → v = w) ∧
      (∀ p : ℝ, 0 < p → p < 1 → geomEntropy p ≤ (1 / p) * Real.log 2) ∧
      (∀ γ : ℝ, γ ≤ 1 → Real.log 3 < geomEntropy (pWeightQ 3 γ)) ∧
      (gammaLInfQ 5 < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 5 : ℝ) ∧
        (81 / 100 : ℝ) < gammaNyquistQ 5 ∧
        (∀ γ : ℝ, (81 / 100 : ℝ) ≤ γ → geomEntropy (pWeightQ 5 γ) < Real.log 5)) ∧
      (∀ q : ℕ, 5 ≤ q → geomEntropy (pWeightQ q 1) / Real.log (q : ℝ) < 1) ∧
      (∀ m : ℕ, ∃ S : Finset (Fin (4 * m) → ℕ), S.card = 2 ^ m ∧
        ∃ Sm Nm : ℕ, ∀ v ∈ S, ifsWordSum v = Sm ∧ ifsWordNum 3 v = Nm) ∧
      (∀ (q k M : ℕ), 3 ≤ q → 1 ≤ k → ∀ v : Fin k → ℕ,
        (∀ j : Fin k, ifsTailSum v j ≤ (k - 1 - j.val) + M) →
        (q - 2) * ifsWordNum q v ≤ 2 ^ M * (q ^ k - 2 ^ k))) ∧
    -- §2: Pure-ℝ DFT `L^2`-Flattening + 2-Line Entropic Doubling / Ruzsa Reduction of Stage 647
    ((∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
        shannonH γ L + Real.log (3 / 2) ≤
          entropicDoubling3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j)) ∧
        shannonH γ L + Real.log (3 / 2) ≤
          ruzsaDist3 γ L + Real.log (1 + ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j))) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        ((∃ CD : ℝ, ∀ L : ℕ, 2 ≤ L → entropicDoubling3 γ L ≤ CD) ∨
         (∃ CR : ℝ, ∀ L : ℕ, 2 ≤ L → ruzsaDist3 γ L ≤ CR)) →
        (∃ C4 : ℝ, ∀ L : ℕ, 2 ≤ L → ∑ j ∈ Finset.Icc 1 L, primFourierShell4 j (muZ γ j) ≤ C4) →
        ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    -- §3: Unconditional All-`r`, All-`p ∈ (0, 1)` Pure-Wavelet `L^∞` Non-Contraction (Barrier `#59`)
    (∀ (r : ℕ) (p : ℝ), 1 ≤ r → 0 < p → p < 1 →
      ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ u : ZMod (3 ^ (L + r)), u.val % 3 = 2 ∧
          ∃ f : ZMod (3 ^ L) → ℝ, IsPureWavelet3 L f ∧ (∀ x, |f x| ≤ 1) ∧
            1 + p / (2 * (2 - p)) ≤ syrIterP3 1 p L r f u ∧
            1 < syrIterP3 1 p L r f u) := by
  have h1 := exact_two_adic_ifs_separation_garsia_singularity_and_shift_pigeonhole_collapse
  have h2 := exact_entropic_doubling_ruzsa_fourier_l2_flattening_and_stage647_knockout
  have h3 := formal_barrier_59_all_r_pure_wavelet_linf_non_contraction
  exact ⟨⟨h1.1, fun p hp0 hp1 => (h1.2.1.1 p hp0 hp1).2.1,
      fun γ hγ => (h1.2.2.1.1 γ hγ).1,
      ⟨h1.2.2.1.2.1.1, h1.2.2.1.2.1.2.1, h1.2.2.1.2.1.2.2.1, h1.2.2.1.2.1.2.2.2.2⟩,
      h1.2.2.1.2.2.1.2.2, h1.2.2.2.1.2.2.2.2, h1.2.2.2.2.1⟩,
    ⟨fun γ L hL => ⟨(h2.2.2.1 γ L hL).2.2.1, (h2.2.2.1 γ L hL).2.2.2.1⟩, h2.2.2.2⟩,
    h3.2.2.2.2.2⟩

end ExactTwoAdicIFSSeparationShiftPigeonholeGarsiaEntropicDoublingAndBarrier59
end
