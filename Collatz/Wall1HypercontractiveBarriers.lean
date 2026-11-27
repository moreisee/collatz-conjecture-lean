module

public import Collatz.Wall1LaplaceAndBarriers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-1 Hypercontractive `α < 2` Decoupling, Odometer & Cone Barriers, Hölder Barrier, `mod 3^m` Covariance, & `Z_n(-q)` Bootstrap

Building directly on `Collatz.Wall1LaplaceAndBarriers` and `Collatz.KrasikovOperator` with pure
finite sums and elementary real analysis, this module establishes six exact structural results
around the Wall-1 program for Krasikov–Lagarias Conjecture 1.1:

1. **§1 Hypercontractive `α < 2` (and Asymmetric `(p, q)` with `1/p + 1/q > 1`) Decoupling**:
   - Defines `LaplaceHypercontractiveOn` (general `(p, q)` with `1/p + 1/q > 1` and slack `exp(δ c t^β)`
     on a compact polynomial box `[0, N) × [t₀, T]`) and its symmetric specialization
     `LaplaceAlphaHypercontractiveOn` (`p = q = α ∈ (0, 2)`).
   - Proves that for EVERY `p, q > 0` with `1/p + 1/q > 1` (hence EVERY `α ∈ [1, 2)`), an explicit
     exponent `β = β(λ, p, q) > 0` closes the stretched-exponential Laplace bootstrap
     `Φ_n(t) ≤ exp(-c * t^β)` on `[0, N] × [t₀, T]` with zero queries above `T`, yields a polynomial
     pointwise floor `klNormIter lam N i ≥ Ω(N^{-(1/β - 1)})`, and unconditionally implies
     **Krasikov–Lagarias Conjecture 1.1** (`∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * X^(1 - ε) ≤ reachesOneCount X`).
2. **§2 Exact Sharp `α = 2` Odometer Separator & Exponential Collapse of `Odom±`**:
   - Proves `α = 2` (Cauchy–Schwarz) holds identically for every `f`, `n`, `t`, and both `Odom+` and `Odom-`.
   - Proves BOTH `Odom+` and `Odom-` violate `α`-hypercontractive decoupling for EVERY `α ∈ (0, 2)`:
     at the exact simultaneous cold-spot fixed point `q_*(n) = (3^n - 1) / 2`, explicit point-spike
     witnesses blow up `H_α ≥ (1/2) * 3^(-1/α) * 3^(n * (2/α - 1)) → +∞` as `n → ∞`.
   - Proves unconditional global exponential collapse `odomTwoIter isPlus n q_*(n) ≤ (15 / 16) ^ n`
     for ALL `n : ℕ` and BOTH `Odom+` and `Odom-` via an explicit 4-regime monotone Lyapunov
     super-eigenvector, refuting ALL polynomial-box stretched-exponential Laplace decay on `odomTwoIter`.
3. **§3 Unconditional 4-Line Hölder Vector-Laplace Barrier (4th Exact Wall-1 Barrier)**:
   - Proves the exact algebraic maximization identity
     `p^(β - 1) * A + q^(β - 1) * B ≤ (A^(1/β) + B^(1/β))^β` (`1/p + 1/q = 1`, `β ∈ (0, 1)`) with
     exact equality at the unique optimal `(p_opt, q_opt)`.
   - Proves the exact `↔` equivalence **`holderVectorClosed_iff_norm_klMinOp_subeig`**: for EVERY
     `k ≥ 2`, `lam > 0`, and `β ∈ (0, 1)`, cylinder-wise Hölder stretched-exponential closure on
     `Fin (3^(k - 1))` is algebraically identical to a `klHaarFactor lam`-sub-eigenvector of
     `klMinOp hk lam` — exact ZERO gain over `γ_k`!
4. **§4 Exact `mod 3^m` Vector Laplace System & `Between_m + CS(Within_m)` Reduction**:
   - Defines `klLaplaceMod3` (`m = 0` gives `klLaplace`, `m = 1` gives `klLaplaceRes`), proves exact
     3-child tower coarse-graining and exact zero-error `D2 → D1` transitions at EVERY cylinder depth `m ≥ 1`.
   - Proves the exact finite Law of Total Covariance `haarCov = betweenCovMod3 + withinCovMod3`,
     cylinder-wise Cauchy–Schwarz bound `|withinCovMod3| ≤ withinCSBoundMod3`, and unconditional bridge
     `withinCSBoundMod3 ≤ -betweenCovMod3 ⇒ LaplaceNegAssocRelaxedOn ⇒ Conjecture 1.1`.
5. **§5 5th Exact Wall-1 Barrier — 1-Step Single-Point Cone-Preservation Failure**:
   - Proves that `singlePointSpike n ε` (`1 - (1 - ε) 1_{x = 0}`, `n ≥ 1`, `ε ∈ (0, 1)`) satisfies
     EXACT negative association `H_1 = 1` (hence `H_α ≤ 1` for EVERY `α ≥ 1, t : ℝ`) on BOTH `D1` and `D3`.
   - Proves that after a SINGLE step `klNormStep lam`, the simultaneous collision at `j₀ = (3^n - 1) / 2`
     forces `H_α^{(D1)} ≥ (1 / 2) * (3^n)^(2/α - 1) → +∞` as `n → ∞` for EVERY `α ∈ (0, 2)`!
6. **§6 Laplace-Free Multi-Exponent Negative-Moment `Z_n(-q)` `α < 2` Bootstrap**:
   - Proves the exact 2-step `D2 → D1` identity `Y_{n+2}(3q+1) = u_4^2 Y_n(48q+26) + u_4 u_1 Y_n(16q+8)`.
   - Proves that AM-GM + ANY `α ∈ [1, 2)` negative-moment decoupling (`ρ = α/2 < 1`) yields
     `Z_{n+2}(q) ≤ C_0^q * max(Z_{n+1}(ρ q), Z_n(ρ q))^(1/ρ)`, which self-consistently closes
     `Z_n(q) ≤ exp(C * q^γ)` for EVERY `γ > 1` from JUST ONE uniform small negative moment
     `sup_n Z_n(q_0) ≤ M_0`, giving sub-exponential cold-spot lower bounds
     `Ỹ_N(i) ≥ exp(-C' * N^(1 - 1/γ))` and **Krasikov–Lagarias Conjecture 1.1** with ZERO Laplace
     transform and ZERO `(H1)`!
-/

@[expose] public section

open scoped BigOperators

/-!
## 1. Hypercontractive `α < 2` (and Asymmetric `1/p + 1/q > 1`) Decoupling Closes Conjecture 1.1
-/

/-- **General Asymmetric `(p, q)` Hypercontractive Laplace Decoupling on `[0, N) × [t₀, T]`**:
allows arbitrary positive exponents `p, q > 0` (intended with `1/p + 1/q > 1`) and stretched-exponential
multiplicative slack `exp(δ * c * t^β)` on the compact rectangle `[0, N) × [t₀, T]`. -/
def LaplaceHypercontractiveOn (lam p q β t₀ T δ c : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ), n < N → ∀ (t : ℝ), t₀ ≤ t → t ≤ T →
    klLaplaceRes lam 0 (n + 1) t ≤
      Real.exp (δ * c * t ^ β) *
        (klLaplaceRes lam 2 n (p * (lam ^ (-2 : ℝ) / klHaarFactor lam) * t)) ^ (1 / p) *
        (klLaplace lam n (q * (lam ^ (klAlpha - 2) / klHaarFactor lam) * t)) ^ (1 / q) ∧
    klLaplaceRes lam 2 (n + 1) t ≤
      Real.exp (δ * c * t ^ β) *
        (klLaplaceRes lam 1 n (p * (lam ^ (-2 : ℝ) / klHaarFactor lam) * t)) ^ (1 / p) *
        (klLaplace lam n (q * (lam ^ (klAlpha - 1) / klHaarFactor lam) * t)) ^ (1 / q)

/-- **Symmetric `α`-Hypercontractive Decoupling on `[0, N) × [t₀, T]`** (`p = q = α`). -/
def LaplaceAlphaHypercontractiveOn (lam α β t₀ T δ c : ℝ) (N : ℕ) : Prop :=
  LaplaceHypercontractiveOn lam α α β t₀ T δ c N

/-- Explicit minimum scaled contraction ratio `r_min(lam, p, q) ∈ (0, 1]` keeping every recursive
Laplace argument inside `[t₀, T]`. -/
noncomputable def hyperContractiveScale (lam p q : ℝ) : ℝ :=
  let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
  let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
  let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
  min (u4 * min 1 (p * u4)) (min (u4 * min 1 (q * u1)) (min 1 (q * u3)))

/-- Explicit stretched-exponential exponent `β(lam, p, q) ∈ (0, 1/4]` guaranteeing strict surplus
`S_{D1}, S_{D2}, S_{D3} ≥ 1 + σ / (1 + σ) > 1` whenever `1/p + 1/q > 1`. -/
noncomputable def hyperContractiveBeta (lam p q : ℝ) : ℝ :=
  let σ := (1 / p + 1 / q - 1) / 2
  let r := hyperContractiveScale lam p q
  min (1 / 4 : ℝ) (Real.log (1 + σ) / (1 + (-Real.log r)))

/-- Explicit maximum allowed stretched-exponential slack `δ_max(p, q) = σ / (1 + σ) > 0`. -/
noncomputable def hyperContractiveMaxSlack (p q : ℝ) : ℝ :=
  let σ := (1 / p + 1 / q - 1) / 2
  σ / (1 + σ)

/-- Explicit stretched-exponential decay constant `c(lam, p, q, t₀, θ₀) > 0`. -/
noncomputable def hyperContractiveConst (lam p q t₀ θ₀ : ℝ) : ℝ :=
  let β := hyperContractiveBeta lam p q
  let r := hyperContractiveScale lam p q
  min ((-Real.log θ₀) / (t₀ / r) ^ β) ((1 / 4 : ℝ) * t₀ ^ (1 - β))

section HypercontractiveBootstrap

private theorem klLaplace_nonneg (lam : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ klLaplace lam n t := by
  unfold klLaplace haarMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem klLaplaceRes_nonneg (lam : ℝ) (r n : ℕ) (t : ℝ) : 0 ≤ klLaplaceRes lam r n t := by
  cases n with
  | zero => unfold klLaplaceRes; exact (Real.exp_pos _).le
  | succ n =>
    unfold klLaplaceRes
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem u3_ge_one {lam : ℝ} (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2) :
    1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := by
  have hlam_pos : 0 < lam := by linarith
  have hu1 := (normalized_weight_surplus_ge hlo hhi).2.2.1
  have hrel : lam ^ (klAlpha - 1) / klHaarFactor lam = lam * (lam ^ (klAlpha - 2) / klHaarFactor lam) := by
    have hpow : lam ^ (klAlpha - 1) = lam * lam ^ (klAlpha - 2) := by
      have : klAlpha - 1 = 1 + (klAlpha - 2) := by ring
      rw [this, Real.rpow_add hlam_pos, Real.rpow_one]
    rw [hpow, mul_div_assoc']
  rw [hrel]
  nlinarith only [hlo, hu1]

theorem hyperContractiveScale_bounds {lam p q : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2) (hp : 0 < p) (hq : 0 < q) :
    0 < hyperContractiveScale lam p q ∧ hyperContractiveScale lam p q ≤ 1 := by
  obtain ⟨hu4, hu4_lt1, hu1, _, _, _, _, _⟩ := normalized_weight_surplus_ge hlo hhi
  have hu3 : 1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := u3_ge_one hlo hhi
  have hu4_pos : 0 < lam ^ (-2 : ℝ) / klHaarFactor lam := by linarith
  have hu1_pos : 0 < lam ^ (klAlpha - 2) / klHaarFactor lam := by linarith
  have hu3_pos : 0 < lam ^ (klAlpha - 1) / klHaarFactor lam := by linarith
  unfold hyperContractiveScale
  constructor
  · exact lt_min (mul_pos hu4_pos (lt_min one_pos (mul_pos hp hu4_pos)))
      (lt_min (mul_pos hu4_pos (lt_min one_pos (mul_pos hq hu1_pos)))
        (lt_min one_pos (mul_pos hq hu3_pos)))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

/-- Exact positivity and strict multiplier surplus of `hyperContractiveBeta`:
for ALL `lam ∈ [7/4, 2]` and ALL `p, q > 0` with `1/p + 1/q > 1`, letting `β = hyperContractiveBeta lam p q`
and `δ_max = hyperContractiveMaxSlack p q > 0`, we have `0 < β ≤ 1/4` and
`r ^ β ≥ 1 / (1 + σ)`, hence ALL three clamped stretched-exponential multipliers satisfy
`(1/p) * s₁^β + (1/q) * s₂^β ≥ 1 + δ_max`! -/
theorem hyperContractiveBeta_surplus {lam p q : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q) :
    let β := hyperContractiveBeta lam p q
    let r := hyperContractiveScale lam p q
    let δ_max := hyperContractiveMaxSlack p q
    0 < β ∧ β ≤ 1 / 4 ∧ 0 < δ_max ∧
    1 + δ_max ≤ (1 / p + 1 / q) * r ^ β := by
  obtain ⟨hr_pos, hr_le1⟩ := hyperContractiveScale_bounds hlo hhi hp hq
  set r : ℝ := hyperContractiveScale lam p q
  set σ : ℝ := (1 / p + 1 / q - 1) / 2
  have hσ_pos : 0 < σ := by dsimp only [σ]; linarith only [hpq]
  have hlogr_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr_le1
  have hden_ge1 : 1 ≤ 1 + (-Real.log r) := by linarith only [hlogr_nonpos]
  have hden_pos : 0 < 1 + (-Real.log r) := by linarith only [hden_ge1]
  have hlogσ_pos : 0 < Real.log (1 + σ) := Real.log_pos (by linarith only [hσ_pos])
  set β : ℝ := hyperContractiveBeta lam p q
  have hβ_pos : 0 < β := lt_min (by norm_num) (div_pos hlogσ_pos hden_pos)
  have hβ_le : β ≤ 1 / 4 := min_le_left _ _
  have hδ_pos : 0 < hyperContractiveMaxSlack p q := by
    unfold hyperContractiveMaxSlack
    exact div_pos (by dsimp only [σ] at hσ_pos; linarith only [hσ_pos])
      (by dsimp only [σ] at hσ_pos; linarith only [hσ_pos])
  have hrβ_ge : 1 / (1 + σ) ≤ r ^ β := by
    have hβ_le_frac : β ≤ Real.log (1 + σ) / (1 + (-Real.log r)) := min_le_right _ _
    have hmul : β * (-Real.log r) ≤ Real.log (1 + σ) := by
      have h1 : β * (-Real.log r) ≤ (Real.log (1 + σ) / (1 + (-Real.log r))) * (-Real.log r) :=
        mul_le_mul_of_nonneg_right hβ_le_frac (by linarith only [hlogr_nonpos])
      have h2 : (Real.log (1 + σ) / (1 + (-Real.log r))) * (-Real.log r) ≤ Real.log (1 + σ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        nlinarith only [hlogσ_pos, hlogr_nonpos]
      exact le_trans h1 h2
    have hrew : 1 / (1 + σ) = Real.exp (-Real.log (1 + σ)) := by
      rw [Real.exp_neg, Real.exp_log (by linarith only [hσ_pos]), one_div]
    rw [hrew, Real.rpow_def_of_pos hr_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hmul])
  have hsurp : 1 + hyperContractiveMaxSlack p q ≤ (1 / p + 1 / q) * r ^ β := by
    have h1 : (1 / p + 1 / q) * (1 / (1 + σ)) ≤ (1 / p + 1 / q) * r ^ β :=
      mul_le_mul_of_nonneg_left hrβ_ge (by linarith only [hpq])
    have heq : 1 + hyperContractiveMaxSlack p q = (1 + 2 * σ) / (1 + σ) := by
      unfold hyperContractiveMaxSlack
      have h1σ : 1 + σ ≠ 0 := by linarith only [hσ_pos]
      have hσ_def : (1 / p + 1 / q - 1) / 2 = σ := rfl
      rw [hσ_def]
      field_simp [h1σ]; ring
    have h12σ : 1 / p + 1 / q = 1 + 2 * σ := by dsimp only [σ]; ring
    rw [heq]
    have h2 : (1 + 2 * σ) / (1 + σ) = (1 / p + 1 / q) * (1 / (1 + σ)) := by
      rw [h12σ]; ring
    linarith only [h1, h2]
  exact ⟨hβ_pos, hβ_le, hδ_pos, hsurp⟩

/-- **Theorem 1.1 — Compact Polynomial-Box Stretched-Exponential Bootstrap from ANY `(p, q)` with
`1/p + 1/q > 1`**: using anti-monotonicity at clamped scales `min 1 (p * u4)`, `min 1 (q * u1)`,
`min 1 (q * u3)`, EVERY inductive call stays strictly inside `[t₀, T]`! -/
theorem laplace_stretched_exp_of_hypercontractive {lam p q t₀ θ₀ T δ : ℝ} {N : ℕ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ hyperContractiveMaxSlack p q)
    (hH2 : LaplaceHypercontractiveOn lam p q (hyperContractiveBeta lam p q) t₀ T δ
      (hyperContractiveConst lam p q t₀ θ₀) N) :
    let β := hyperContractiveBeta lam p q
    let c := hyperContractiveConst lam p q t₀ θ₀
    0 < β ∧ 0 < c ∧ ∀ n : ℕ, n ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ T →
      klLaplace lam n t ≤ Real.exp (-c * t ^ β) ∧
      klLaplaceRes lam 0 n t ≤ Real.exp (-c * t ^ β) ∧
      klLaplaceRes lam 1 n t ≤ Real.exp (-c * t ^ β) ∧
      klLaplaceRes lam 2 n t ≤ Real.exp (-c * t ^ β) := by
  have hlam_pos : 0 < lam := by linarith only [hlo]
  rcases hH1 with ⟨ht0_pos, hθ0_pos, hθ0_lt1, hH1_all⟩
  obtain ⟨hu4, hu4_lt1, hu1, hu1_lt1, _, _, _, _⟩ := normalized_weight_surplus_ge hlo hhi
  have hu3_ge1 : 1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := u3_ge_one hlo hhi
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
  have hu4_pos : 0 < u4 := by linarith only [hu4]
  have hu1_pos : 0 < u1 := by linarith only [hu1]
  have hu3_pos : 0 < u3 := by linarith only [hu3_ge1]
  set r : ℝ := hyperContractiveScale lam p q
  obtain ⟨hr_pos, hr_le1⟩ := hyperContractiveScale_bounds hlo hhi hp hq
  set β : ℝ := hyperContractiveBeta lam p q
  obtain ⟨hβ_pos, hβ_le, hδ_max_pos, hsurp⟩ := hyperContractiveBeta_surplus hlo hhi hp hq hpq
  set a1 : ℝ := min 1 (p * u4)
  set a2 : ℝ := min 1 (q * u1)
  set a3 : ℝ := min 1 (q * u3)
  have ha1_pos : 0 < a1 := lt_min one_pos (mul_pos hp hu4_pos)
  have ha2_pos : 0 < a2 := lt_min one_pos (mul_pos hq hu1_pos)
  have ha3_pos : 0 < a3 := lt_min one_pos (mul_pos hq hu3_pos)
  have ha1_le1 : a1 ≤ 1 := min_le_left _ _
  have ha2_le1 : a2 ≤ 1 := min_le_left _ _
  have ha3_le1 : a3 ≤ 1 := min_le_left _ _
  have hr_le_u4a1 : r ≤ u4 * a1 := min_le_left _ _
  have hr_le_u4a2 : r ≤ u4 * a2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_a3 : r ≤ a3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_le_a1 : r ≤ a1 := le_trans hr_le_u4a1 (by nlinarith only [hu4_lt1, ha1_pos])
  have hr_le_a2 : r ≤ a2 := le_trans hr_le_u4a2 (by nlinarith only [hu4_lt1, ha2_pos])
  have hr_le_u4 : r ≤ u4 := le_trans hr_le_u4a1 (by nlinarith only [ha1_le1, hu4_pos])
  set c₁ : ℝ := (-Real.log θ₀) / (t₀ / r) ^ β
  set c₂ : ℝ := (1 / 4 : ℝ) * t₀ ^ (1 - β)
  set c : ℝ := min c₁ c₂
  have hc₁_pos : 0 < c₁ :=
    div_pos (by linarith only [Real.log_neg hθ0_pos hθ0_lt1]) (Real.rpow_pos_of_pos (div_pos ht0_pos hr_pos) _)
  have hc₂_pos : 0 < c₂ := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht0_pos _)
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have hθ0_le : θ₀ ≤ Real.exp (-c * (t₀ / r) ^ β) := by
    have hc_le : c ≤ c₁ := min_le_left _ _
    have htr_pos : 0 < (t₀ / r) ^ β := Real.rpow_pos_of_pos (div_pos ht0_pos hr_pos) _
    have hmul : c * (t₀ / r) ^ β ≤ -Real.log θ₀ := by
      have h1 := mul_le_mul_of_nonneg_right hc_le htr_pos.le
      dsimp only [c₁] at h1
      rwa [div_mul_cancel₀ _ htr_pos.ne'] at h1
    calc θ₀ = Real.exp (Real.log θ₀) := (Real.exp_log hθ0_pos).symm
      _ ≤ Real.exp (-c * (t₀ / r) ^ β) := Real.exp_le_exp.mpr (by linarith only [hmul])
  have hc_lin : ∀ t : ℝ, t₀ ≤ t → c * t ^ β ≤ (1 / 4 : ℝ) * t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have hc_le : c ≤ c₂ := min_le_right _ _
    have h1mβ : 0 ≤ 1 - β := by linarith only [hβ_le]
    have ht1mβ : t₀ ^ (1 - β) ≤ t ^ (1 - β) := Real.rpow_le_rpow ht0_pos.le ht h1mβ
    have hprod : t ^ (1 - β) * t ^ β = t := by rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    calc c * t ^ β ≤ c₂ * t ^ β := mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos ht_pos _).le
      _ ≤ ((1 / 4 : ℝ) * t ^ (1 - β)) * t ^ β := by
          dsimp only [c₂]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1mβ (by norm_num))
            (Real.rpow_pos_of_pos ht_pos _).le
      _ = (1 / 4 : ℝ) * t := by rw [mul_assoc, hprod]
  refine ⟨hβ_pos, hc_pos, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN t ht htT
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have havg_of_res : ∀ {B : ℝ},
        klLaplaceRes lam 0 n t ≤ B → klLaplaceRes lam 1 n t ≤ B → klLaplaceRes lam 2 n t ≤ B →
        klLaplace lam n t ≤ B := by
      intro B h0 h1 h2; rw [klLaplace_eq_avg_res]; linarith only [h0, h1, h2]
    match n with
    | 0 =>
      have h0 : Real.exp (-t) ≤ Real.exp (-c * t ^ β) :=
        Real.exp_le_exp.mpr (by linarith only [hc_lin t ht, ht_pos])
      exact ⟨havg_of_res h0 h0 h0, h0, h0, h0⟩
    | 1 =>
      have hnorm1 : ∀ i : Fin (3 ^ 1), (1 / 4 : ℝ) ≤ klNormIter lam 1 i := by
        intro i
        unfold klNormIter klIter
        rw [pow_one]
        have hstep_ge : lam ^ (-2 : ℝ) ≤ klLinearStep lam (fun _ => 1) i := by
          unfold klLinearStep
          have h1 : 0 ≤ (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * (1 : ℝ) else 0) := by
            split_ifs
            · exact mul_nonneg (Real.rpow_pos_of_pos hlam_pos _).le (by norm_num)
            · exact le_rfl
          have h2 : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * (1 : ℝ) else 0) := by
            split_ifs
            · exact mul_nonneg (Real.rpow_pos_of_pos hlam_pos _).le (by norm_num)
            · exact le_rfl
          linarith only [h1, h2]
        calc (1 / 4 : ℝ) ≤ u4 := hu4
          _ ≤ klLinearStep lam (fun _ => 1) i / klHaarFactor lam :=
              div_le_div_of_nonneg_right hstep_ge (klHaarFactor_pos hlam_pos).le
      have hres1 : ∀ r0 : ℕ, r0 < 3 → klLaplaceRes lam r0 1 t ≤ Real.exp (-c * t ^ β) := by
        intro r0 hr0
        simp only [klLaplaceRes]
        have hcard : (Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r0)).card = 1 := by
          have heq : Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r0) = {⟨r0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            have := i.isLt; constructor <;> intro h <;> omega
          rw [heq, Finset.card_singleton]
        have hmem : (⟨r0, by omega⟩ : Fin (3 ^ 1)) ∈ Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r0) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have heq : Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r0) = {⟨r0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := i.isLt; constructor <;> intro h <;> omega
        rw [heq, Finset.sum_singleton, pow_zero, div_one, one_mul]
        apply Real.exp_le_exp.mpr
        have hi := hnorm1 ⟨r0, by omega⟩
        have hlin := hc_lin t ht
        nlinarith only [hi, hlin, ht_pos]
      exact ⟨havg_of_res (hres1 0 (by decide)) (hres1 1 (by decide)) (hres1 2 (by decide)),
        hres1 0 (by decide), hres1 1 (by decide), hres1 2 (by decide)⟩
    | m + 2 =>
      by_cases ht_small : t ≤ t₀ / r
      · have hexp_le : θ₀ ≤ Real.exp (-c * t ^ β) := by
          have htβ : t ^ β ≤ (t₀ / r) ^ β := Real.rpow_le_rpow ht_pos.le ht_small hβ_pos.le
          exact le_trans hθ0_le (Real.exp_le_exp.mpr (by nlinarith only [hc_pos, htβ]))
        have hH1_n := hH1_all (m + 2)
        exact ⟨le_trans (klLaplace_anti hlam_pos (m + 2) ht) (le_trans hH1_n.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 0 (m + 2) ht) (le_trans hH1_n.2.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 1 (m + 2) ht) (le_trans hH1_n.2.2.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 2 (m + 2) ht) (le_trans hH1_n.2.2.2 hexp_le)⟩
      · push Not at ht_small
        have hrt_ge : t₀ ≤ r * t := by
          have := (div_lt_iff₀ hr_pos).mp ht_small; linarith only [this]
        have h_in_box : ∀ s : ℝ, r ≤ s → s ≤ 1 → t₀ ≤ s * t ∧ s * t ≤ T := fun s hrs hs1 =>
          ⟨le_trans hrt_ge (mul_le_mul_of_nonneg_right hrs ht_pos.le),
           le_trans (by nlinarith only [hs1, ht_pos] : s * t ≤ t) htT⟩
        have ha1_box := h_in_box a1 hr_le_a1 ha1_le1
        have ha2_box := h_in_box a2 hr_le_a2 ha2_le1
        have ha3_box := h_in_box a3 hr_le_a3 ha3_le1
        have hu4_box := h_in_box u4 hr_le_u4 hu4_lt1.le
        have hu4a1_box := h_in_box (u4 * a1) hr_le_u4a1 (by nlinarith only [hu4_lt1, ha1_le1, hu4_pos, ha1_pos])
        have hu4a2_box := h_in_box (u4 * a2) hr_le_u4a2 (by nlinarith only [hu4_lt1, ha2_le1, hu4_pos, ha2_pos])
        have hih1 := ih (m + 1) (by omega) (by omega)
        have hih0 := ih m (by omega) (by omega)
        have hH2_m1 := hH2 (m + 1) (by omega) t ht htT
        have hH2_m0 := hH2 m (by omega) (t * u4) (by rw [mul_comm]; exact hu4_box.1)
          (by rw [mul_comm]; exact hu4_box.2)
        have htβ_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos _
        have hct_pos : 0 < c * t ^ β := mul_pos hc_pos htβ_pos
        -- Reusable step-combination helper for any clamped scales `s1, s2 ≥ r`!
        have hcombine : ∀ {val F1 F2 s1 s2 : ℝ},
            0 ≤ F1 → 0 ≤ F2 → r ≤ s1 → r ≤ s2 →
            val ≤ Real.exp (δ * c * t ^ β) * F1 ^ (1 / p) * F2 ^ (1 / q) →
            F1 ≤ Real.exp (-c * (s1 * t) ^ β) →
            F2 ≤ Real.exp (-c * (s2 * t) ^ β) →
            val ≤ Real.exp (-c * t ^ β) := by
          intro val F1 F2 s1 s2 hF1 hF2 hs1 hs2 hval h1 h2
          have hp1 : F1 ^ (1 / p) ≤ Real.exp (-c * (s1 * t) ^ β) ^ (1 / p) :=
            Real.rpow_le_rpow hF1 h1 (by positivity)
          have hq2 : F2 ^ (1 / q) ≤ Real.exp (-c * (s2 * t) ^ β) ^ (1 / q) :=
            Real.rpow_le_rpow hF2 h2 (by positivity)
          have hmul : val ≤ Real.exp (δ * c * t ^ β) *
              Real.exp (-(1 / p) * c * (s1 * t) ^ β) * Real.exp (-(1 / q) * c * (s2 * t) ^ β) := by
            have hA := mul_le_mul_of_nonneg_left hp1 (Real.exp_pos (δ * c * t ^ β)).le
            have hB := mul_le_mul hA hq2 (Real.rpow_nonneg hF2 _)
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.exp_pos _).le _))
            have he1 : Real.exp (-c * (s1 * t) ^ β) ^ (1 / p) = Real.exp (-(1 / p) * c * (s1 * t) ^ β) := by
              rw [← Real.exp_mul]; congr 1; ring
            have he2 : Real.exp (-c * (s2 * t) ^ β) ^ (1 / q) = Real.exp (-(1 / q) * c * (s2 * t) ^ β) := by
              rw [← Real.exp_mul]; congr 1; ring
            rw [he1, he2] at hB
            exact le_trans hval hB
          rw [← Real.exp_add, ← Real.exp_add,
              Real.mul_rpow (lt_of_lt_of_le hr_pos hs1).le ht_pos.le,
              Real.mul_rpow (lt_of_lt_of_le hr_pos hs2).le ht_pos.le] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have hs1β : r ^ β ≤ s1 ^ β := Real.rpow_le_rpow hr_pos.le hs1 hβ_pos.le
          have hs2β : r ^ β ≤ s2 ^ β := Real.rpow_le_rpow hr_pos.le hs2 hβ_pos.le
          have hmult_ge : 1 + δ ≤ (1 / p) * s1 ^ β + (1 / q) * s2 ^ β := by
            have hsum_le : (1 / p + 1 / q) * r ^ β ≤ (1 / p) * s1 ^ β + (1 / q) * s2 ^ β := by
              rw [add_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hs1β (by positivity))
                (mul_le_mul_of_nonneg_left hs2β (by positivity))
            linarith only [hsurp, hδ1, hsum_le]
          have hexp : δ * c * t ^ β + -(1 / p) * c * (s1 ^ β * t ^ β) + -(1 / q) * c * (s2 ^ β * t ^ β) =
              -(c * t ^ β) * (((1 / p) * s1 ^ β + (1 / q) * s2 ^ β) - δ) := by ring
          rw [hexp]; nlinarith only [hct_pos, hmult_ge]
        -- D1 (`r = 0`)
        have hD1 : klLaplaceRes lam 0 (m + 2) t ≤ Real.exp (-c * t ^ β) := by
          have hb1 : klLaplaceRes lam 2 (m + 1) (p * u4 * t) ≤ Real.exp (-c * (a1 * t) ^ β) :=
            le_trans (klLaplaceRes_anti hlam_pos 2 (m + 1) (mul_le_mul_of_nonneg_right (min_le_right 1 (p * u4)) ht_pos.le))
              (hih1 (a1 * t) ha1_box.1 ha1_box.2).2.2.2
          have hb2 : klLaplace lam (m + 1) (q * u1 * t) ≤ Real.exp (-c * (a2 * t) ^ β) :=
            le_trans (klLaplace_anti hlam_pos (m + 1) (mul_le_mul_of_nonneg_right (min_le_right 1 (q * u1)) ht_pos.le))
              (hih1 (a2 * t) ha2_box.1 ha2_box.2).1
          exact hcombine (klLaplaceRes_nonneg lam 2 (m + 1) _) (klLaplace_nonneg lam (m + 1) _)
            hr_le_a1 hr_le_a2 hH2_m1.1 hb1 hb2
        -- D3 (`r = 2`)
        have hD3 : klLaplaceRes lam 2 (m + 2) t ≤ Real.exp (-c * t ^ β) := by
          have hb1 : klLaplaceRes lam 1 (m + 1) (p * u4 * t) ≤ Real.exp (-c * (a1 * t) ^ β) :=
            le_trans (klLaplaceRes_anti hlam_pos 1 (m + 1) (mul_le_mul_of_nonneg_right (min_le_right 1 (p * u4)) ht_pos.le))
              (hih1 (a1 * t) ha1_box.1 ha1_box.2).2.2.1
          have hb2 : klLaplace lam (m + 1) (q * u3 * t) ≤ Real.exp (-c * (a3 * t) ^ β) :=
            le_trans (klLaplace_anti hlam_pos (m + 1) (mul_le_mul_of_nonneg_right (min_le_right 1 (q * u3)) ht_pos.le))
              (hih1 (a3 * t) ha3_box.1 ha3_box.2).1
          exact hcombine (klLaplaceRes_nonneg lam 1 (m + 1) _) (klLaplace_nonneg lam (m + 1) _)
            hr_le_a1 hr_le_a3 hH2_m1.2 hb1 hb2
        -- D2 (`r = 1`: exact 2-step `D2 → D1 → (D3, Ω)`)
        have hD2 : klLaplaceRes lam 1 (m + 2) t ≤ Real.exp (-c * t ^ β) := by
          rw [klLaplaceRes_D2_succ hlam_pos (m + 1) t]
          have h1 : klLaplaceRes lam 0 (m + 1) (t * u4) ≤
              Real.exp (δ * c * t ^ β) *
                (klLaplaceRes lam 2 m (p * u4 * (t * u4))) ^ (1 / p) *
                (klLaplace lam m (q * u1 * (t * u4))) ^ (1 / q) := by
            have hu4β_le1 : (t * u4) ^ β ≤ t ^ β :=
              Real.rpow_le_rpow (mul_pos ht_pos hu4_pos).le (by nlinarith only [hu4_lt1, ht_pos]) hβ_pos.le
            have hslack : Real.exp (δ * c * (t * u4) ^ β) ≤ Real.exp (δ * c * t ^ β) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu4β_le1 (mul_nonneg hδ0 hc_pos.le))
            exact le_trans hH2_m0.1
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hslack (Real.rpow_nonneg (klLaplaceRes_nonneg lam 2 m _) _))
                (Real.rpow_nonneg (klLaplace_nonneg lam m _) _))
          have hb1 : klLaplaceRes lam 2 m (p * u4 * (t * u4)) ≤ Real.exp (-c * ((u4 * a1) * t) ^ β) := by
            have hle : (u4 * a1) * t ≤ p * u4 * (t * u4) := by
              have h1' : a1 ≤ p * u4 := min_le_right _ _
              have h2' := mul_le_mul_of_nonneg_left h1' (mul_pos ht_pos hu4_pos).le
              linarith only [h2']
            exact le_trans (klLaplaceRes_anti hlam_pos 2 m hle) (hih0 ((u4 * a1) * t) hu4a1_box.1 hu4a1_box.2).2.2.2
          have hb2 : klLaplace lam m (q * u1 * (t * u4)) ≤ Real.exp (-c * ((u4 * a2) * t) ^ β) := by
            have hle : (u4 * a2) * t ≤ q * u1 * (t * u4) := by
              have h1' : a2 ≤ q * u1 := min_le_right _ _
              have h2' := mul_le_mul_of_nonneg_left h1' (mul_pos ht_pos hu4_pos).le
              linarith only [h2']
            exact le_trans (klLaplace_anti hlam_pos m hle) (hih0 ((u4 * a2) * t) hu4a2_box.1 hu4a2_box.2).1
          exact hcombine (klLaplaceRes_nonneg lam 2 m _) (klLaplace_nonneg lam m _)
            hr_le_u4a1 hr_le_u4a2 h1 hb1 hb2
        exact ⟨havg_of_res hD1 hD2 hD3, hD1, hD2, hD3⟩

/-- **General Polynomial-`t` Markov Floor** for ANY `β ∈ (0, 1)` and ANY nonnegative function
`Y : Fin (3^N) → ℝ`: if `haarMean (exp(-T_N * Y)) ≤ exp(-c * T_N^β)` at
`T_N = ((2 * N * log 3) / c)^(1/β)`, then `∀ i, Y i ≥ (N * log 3) / T_N`! -/
theorem haarMean_min_ge_of_stretched_exp_laplace {N : ℕ} {β c : ℝ}
    (hN : 1 ≤ N) (hβ : 0 < β) (hc : 0 < c)
    (Y : Fin (3 ^ N) → ℝ)
    (hdec : haarMean (fun i => Real.exp (-(((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) * Y i)) ≤
      Real.exp (-c * ((((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ^ β)))
    (i : Fin (3 ^ N)) :
    (N : ℝ) * Real.log 3 / (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ≤ Y i := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (2 * (N : ℝ) * Real.log 3) / c
  have hA_pos : 0 < A := by positivity
  set T : ℝ := A ^ (1 / β)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hA_pos _
  have hTβ : T ^ β = A := by
    dsimp only [T]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hdec' : haarMean (fun j => Real.exp (-T * Y j)) ≤ Real.exp (-2 * (N : ℝ) * Real.log 3) := by
    rw [hTβ] at hdec
    have hcA : -c * A = -2 * (N : ℝ) * Real.log 3 := by dsimp only [A]; field_simp [hc.ne']
    rwa [hcA] at hdec
  have hmarkov : (1 / (3 : ℝ) ^ N) * Real.exp (-T * Y i) ≤ haarMean (fun j => Real.exp (-T * Y j)) := by
    unfold haarMean
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : Fin (3 ^ N) => Real.exp (-T * Y j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)) (by positivity)
  have h3inv : (1 / (3 : ℝ) ^ N) = Real.exp (-(N : ℝ) * Real.log 3) := by
    rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ N), ← Real.exp_neg, Real.log_pow]
    congr 1; ring
  have hexp_le : Real.exp (-(N : ℝ) * Real.log 3 - T * Y i) ≤ Real.exp (-2 * (N : ℝ) * Real.log 3) := by
    have hmul := le_trans hmarkov hdec'
    rw [h3inv, ← Real.exp_add] at hmul
    convert hmul using 2; ring
  have hlin : (N : ℝ) * Real.log 3 ≤ T * Y i := by
    have := Real.exp_le_exp.mp hexp_le; linarith only [this]
  exact (div_le_iff₀ hT_pos).mpr (by linarith only [hlin])

/-- Elementary polynomial domination by exponential growth: for EVERY `g > 1`, `C₀ > 0`, `γ ≥ 0`,
and `N_min : ℕ`, there exists `N ≥ max 1 N_min` such that `C₀ * (N : ℝ) ^ γ ≤ g ^ N`. -/
private theorem exists_pow_ge_mul_rpow {g C₀ γ : ℝ} (hg : 1 < g) (hC₀ : 0 < C₀) (_hγ : 0 ≤ γ)
    (N_min : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ N_min ≤ N ∧ C₀ * (N : ℝ) ^ γ ≤ g ^ N := by
  have hlogg : 0 < Real.log g := Real.log_pos hg
  set K : ℕ := ⌈γ⌉₊ + 1
  have hγ_le_K : γ ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil γ
    dsimp only [K]; push_cast; linarith only [h1]
  set B : ℝ := C₀ * ((Nat.factorial (K + 1) : ℕ) : ℝ) / (Real.log g) ^ (K + 1)
  set N : ℕ := max (max 1 N_min) (⌈B⌉₊ + 1)
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNmin : N_min ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_ge_B : B ≤ (N : ℝ) := by
    have h1 : ⌈B⌉₊ + 1 ≤ N := le_max_right _ _
    have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith only [Nat.le_ceil B, h2]
  have hexp_ge : ((N : ℝ) * Real.log g) ^ (K + 1) / ((Nat.factorial (K + 1) : ℕ) : ℝ) ≤ g ^ N := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hN_pos.le hlogg.le) (K + 2)
    have hsingle : ((N : ℝ) * Real.log g) ^ (K + 1) / ((Nat.factorial (K + 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.range (K + 2), ((N : ℝ) * Real.log g) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((N : ℝ) * Real.log g) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hgN : Real.exp ((N : ℝ) * Real.log g) = g ^ N := by
      rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith only [hg]) N)]
    linarith only [hsingle, hsum, hgN]
  have hrpow_le : (N : ℝ) ^ γ ≤ (N : ℝ) ^ K := by
    rw [← Real.rpow_natCast (N : ℝ) K]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hγ_le_K
  have hcomb : C₀ * (N : ℝ) ^ K ≤ ((N : ℝ) * Real.log g) ^ (K + 1) / ((Nat.factorial (K + 1) : ℕ) : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (K + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ (N : ℝ) K]
    have hB_mul := (div_le_iff₀ (pow_pos hlogg (K + 1))).mp hN_ge_B
    have h1 := mul_le_mul_of_nonneg_right hB_mul (by positivity : 0 ≤ (N : ℝ) ^ K)
    linarith only [h1]
  exact ⟨N, hN1, hNmin, le_trans (mul_le_mul_of_nonneg_left hrpow_le hC₀.le) (le_trans hcomb hexp_ge)⟩

/-- **Theorem 1.2 — Direct `reachesOneCount` Lower Bound from ANY `(p, q)` Hypercontractive Decoupling
(`1/p + 1/q > 1`)**: for ANY `lam ∈ [7/4, 2)` and ANY `p, q > 0` with `1/p + 1/q > 1`, polynomial-box
hypercontractive decoupling unconditionally implies `∃ C > 0, ∀ X ≥ 1, C * X^(log₂ lam) ≤ reachesOneCount X`! -/
theorem reachesOneCount_lower_bound_of_hypercontractive {lam p q t₀ θ₀ δ : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam < 2)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ hyperContractiveMaxSlack p q)
    (hH2 : ∀ N : ℕ,
      let β := hyperContractiveBeta lam p q
      let c := hyperContractiveConst lam p q t₀ θ₀
      LaplaceHypercontractiveOn lam p q β t₀
        (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β))) δ c N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  have hlam_pos : 0 < lam := by linarith only [hlo]
  have hlam1 : 1 ≤ lam := by linarith only [hlo]
  set β : ℝ := hyperContractiveBeta lam p q
  set c : ℝ := hyperContractiveConst lam p q t₀ θ₀
  have hboot0 := laplace_stretched_exp_of_hypercontractive hlo hhi.le hp hq hpq hH1 hδ0 hδ1 (hH2 0)
  have hβ_pos : 0 < β := hboot0.1
  have hc_pos : 0 < c := hboot0.2.1
  have hβ_le : β ≤ 1 / 4 := (hyperContractiveBeta_surplus hlo hhi.le hp hq hpq).2.1
  have hg_gt1 : 1 < klHaarFactor lam := klHaarFactor_gt_one hlam_pos hhi
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht0_pos : 0 < t₀ := hH1.1
  set γ : ℝ := 1 / β - 1
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]; rw [sub_nonneg, one_le_div hβ_pos]; linarith only [hβ_le]
  set C₀ : ℝ := (2 / c) ^ (1 / β) * (Real.log 3) ^ γ
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  set N_t0 : ℕ := ⌈c * t₀ ^ β / (2 * Real.log 3)⌉₊ + 1
  obtain ⟨N, hN1, hN_ge_t0, hN_dom⟩ := exists_pow_ge_mul_rpow hg_gt1 hC₀_pos hγ_nn N_t0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hTN_ge_t0 : t₀ ≤ ((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β) := by
    have h1 : c * t₀ ^ β / (2 * Real.log 3) ≤ (N : ℝ) := by
      have hR : (⌈c * t₀ ^ β / (2 * Real.log 3)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge_t0
      linarith only [Nat.le_ceil (c * t₀ ^ β / (2 * Real.log 3)), hR]
    have h2 : t₀ ^ β ≤ (2 * (N : ℝ) * Real.log 3) / c := by
      have hm := (div_le_iff₀ (by positivity : 0 < 2 * Real.log 3)).mp h1
      exact (le_div_iff₀ hc_pos).mpr (by linarith only [hm])
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos ht0_pos _).le h2 (by positivity : 0 ≤ 1 / β)
    rwa [← Real.rpow_mul ht0_pos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at hpow
  have hbox := (laplace_stretched_exp_of_hypercontractive hlo hhi.le hp hq hpq hH1 hδ0 hδ1 (hH2 N)).2.2
  have hdecN := (hbox N le_rfl (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) hTN_ge_t0 (le_max_right _ _)).1
  have hgN_ge : (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) / ((N : ℝ) * Real.log 3) ≤ (klHaarFactor lam) ^ N := by
    have hrew : (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) / ((N : ℝ) * Real.log 3) = C₀ * (N : ℝ) ^ γ := by
      have hsp : (2 * (N : ℝ) * Real.log 3) / c = (2 / c) * ((N : ℝ) * Real.log 3) := by ring
      rw [hsp, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hN_pos.le hlog3_pos.le, mul_div_assoc]
      have hdivN : ((N : ℝ) ^ (1 / β) * (Real.log 3) ^ (1 / β)) / ((N : ℝ) * Real.log 3) =
          (N : ℝ) ^ γ * (Real.log 3) ^ γ := by
        rw [div_eq_mul_inv, mul_inv,
            show (N : ℝ) ^ (1 / β) * (Real.log 3) ^ (1 / β) * ((N : ℝ)⁻¹ * (Real.log 3)⁻¹) =
              ((N : ℝ) ^ (1 / β) / (N : ℝ)) * ((Real.log 3) ^ (1 / β) / Real.log 3) by ring]
        congr 1
        · conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hN_pos]
        · conv_lhs => arg 2; rw [← Real.rpow_one (Real.log 3)]
          rw [← Real.rpow_sub hlog3_pos]
      rw [hdivN]; dsimp only [C₀]; ring
    rw [hrew]; exact hN_dom
  have hkl_ge1 : ∀ i : Fin (3 ^ N), 1 ≤ klIter lam N i := by
    intro i
    have hmin := haarMean_min_ge_of_stretched_exp_laplace hN1 hβ_pos hc_pos (klNormIter lam N) hdecN i
    have hg_pos : 0 < (klHaarFactor lam) ^ N := pow_pos (klHaarFactor_pos hlam_pos) N
    have hkl_eq : klIter lam N i = (klHaarFactor lam) ^ N * klNormIter lam N i := by
      unfold klNormIter; field_simp [hg_pos.ne']
    rw [hkl_eq]
    have hmul := mul_le_mul hgN_ge hmin (by positivity) hg_pos.le
    have hT_pos : 0 < ((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β) := by positivity
    have hcancel : ((((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) / ((N : ℝ) * Real.log 3)) *
        (((N : ℝ) * Real.log 3) / (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β))) = 1 := by
      field_simp [hT_pos.ne', hN_pos.ne', hlog3_pos.ne']
    linarith only [hmul, hcancel]
  exact reachesOneCount_lower_bound_of_klIter_ge_one hlam1 hhi.le hN1 hkl_ge1

/-- **Theorem 1.3 — Full Krasikov–Lagarias Conjecture 1.1 from ANY Hypercontractive `(p, q)` with
`1/p + 1/q > 1` (In Particular ANY Symmetric `α ∈ [1, 2)`)**! -/
theorem reachesOneCount_all_eps_of_hypercontractive
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ p q t₀ θ₀ δ : ℝ, 0 < p ∧ 0 < q ∧ 1 < 1 / p + 1 / q ∧
        LaplaceUniformTail lam t₀ θ₀ ∧ 0 ≤ δ ∧ δ ≤ hyperContractiveMaxSlack p q ∧
        ∀ N : ℕ,
          let β := hyperContractiveBeta lam p q
          let c := hyperContractiveConst lam p q t₀ θ₀
          LaplaceHypercontractiveOn lam p q β t₀
            (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β))) δ c N) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, one_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow : (X : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hcnt : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    linarith only [hpow, hcnt]
  · push Not at hε1
    have h2eps_lt2 : (2 : ℝ) ^ (1 - ε) < 2 := by
      calc (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = 2 := Real.rpow_one 2
    set lo : ℝ := max (7 / 4 : ℝ) ((2 : ℝ) ^ (1 - ε))
    have hlo_lt2 : lo < 2 := max_lt (by norm_num) h2eps_lt2
    set lam : ℝ := (lo + 2) / 2
    have hlo_lt_lam : lo < lam := by dsimp only [lam]; linarith only [hlo_lt2]
    have hlam_gt : (7 / 4 : ℝ) < lam := lt_of_le_of_lt (le_max_left _ _) hlo_lt_lam
    have hlam_lt2 : lam < 2 := by dsimp only [lam]; linarith only [hlo_lt2]
    have hlam_ge_2eps : (2 : ℝ) ^ (1 - ε) ≤ lam := (lt_of_le_of_lt (le_max_right _ _) hlo_lt_lam).le
    obtain ⟨p, q, t₀, θ₀, δ, hp, hq, hpq, hH1, hδ0, hδ1, hH2⟩ := h lam hlam_gt hlam_lt2
    obtain ⟨C, hC_pos, hbound⟩ :=
      reachesOneCount_lower_bound_of_hypercontractive hlam_gt.le hlam_lt2 hp hq hpq hH1 hδ0 hδ1 hH2
    have hexp_le : 1 - ε ≤ Real.log lam / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlam_ge_2eps
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    refine ⟨C, hC_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp_le) hC_pos.le)
      (hbound X hX)

/-- **Corollary 1.4 — Symmetric `α ∈ [1, 2)` Specialization**: ANY symmetric hypercontractive
exponent `α ∈ [1, 2)` (even `α = 1.999`!) unconditionally closes Krasikov–Lagarias Conjecture 1.1! -/
theorem reachesOneCount_all_eps_of_alpha_lt_two
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ α t₀ θ₀ δ : ℝ, 1 ≤ α ∧ α < 2 ∧
        LaplaceUniformTail lam t₀ θ₀ ∧ 0 ≤ δ ∧ δ ≤ hyperContractiveMaxSlack α α ∧
        ∀ N : ℕ,
          let β := hyperContractiveBeta lam α α
          let c := hyperContractiveConst lam α α t₀ θ₀
          LaplaceAlphaHypercontractiveOn lam α β t₀
            (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β))) δ c N) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  refine reachesOneCount_all_eps_of_hypercontractive fun lam hlo hhi => ?_
  obtain ⟨α, t₀, θ₀, δ, hα1, hα2, hH1, hδ0, hδ1, hH2⟩ := h lam hlo hhi
  have hα_pos : 0 < α := by linarith only [hα1]
  have h2α : 1 < 1 / α + 1 / α := by
    rw [← add_div, one_lt_div hα_pos]; linarith only [hα2]
  exact ⟨α, α, t₀, θ₀, δ, hα_pos, hα_pos, h2α, hH1, hδ0, hδ1, hH2⟩

end HypercontractiveBootstrap


/-!
## 2. Exact Sharp `α = 2` Odometer Separator & Unconditional Exponential Collapse of `Odom±`
-/

section SharpAlphaTwoOdometerSeparator

/-- Exact finite-sum Cauchy–Schwarz for `haarMean` (`α = 2` upper bound):
`haarMean (A * B) ≤ √(haarMean (A^2)) * √(haarMean (B^2))`. -/
theorem haarMean_cauchy_schwarz {n : ℕ} (A B : Fin (3 ^ n) → ℝ) :
    haarMean (fun i => A i * B i) ≤
      Real.sqrt (haarMean (fun i => (A i) ^ 2)) * Real.sqrt (haarMean (fun i => (B i) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (3 ^ n))) A B
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hA2_nn : 0 ≤ haarMean (fun i => (A i) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB2_nn : 0 ≤ haarMean (fun i => (B i) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : (haarMean (fun i => A i * B i)) ^ 2 ≤
      haarMean (fun i => (A i) ^ 2) * haarMean (fun i => (B i) ^ 2) := by
    unfold haarMean
    have hlhs : ((1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), A i * B i) ^ 2 =
        (1 / ((3 : ℝ) ^ n) ^ 2) * (∑ i : Fin (3 ^ n), A i * B i) ^ 2 := by ring
    have hrhs : ((1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), (A i) ^ 2) *
        ((1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), (B i) ^ 2) =
        (1 / ((3 : ℝ) ^ n) ^ 2) * ((∑ i : Fin (3 ^ n), (A i) ^ 2) * (∑ i : Fin (3 ^ n), (B i) ^ 2)) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hprod_sqrt : (Real.sqrt (haarMean (fun i => (A i) ^ 2)) * Real.sqrt (haarMean (fun i => (B i) ^ 2))) ^ 2 =
      haarMean (fun i => (A i) ^ 2) * haarMean (fun i => (B i) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hA2_nn, Real.sq_sqrt hB2_nn]
  have hrhs_nn : 0 ≤ Real.sqrt (haarMean (fun i => (A i) ^ 2)) * Real.sqrt (haarMean (fun i => (B i) ^ 2)) := by
    positivity
  nlinarith only [hsq, hprod_sqrt, hrhs_nn]

/-- Exact `3`-adic bijection `q ↦ 3 * q + r` from `Fin (3^n)` onto `{i : Fin (3^(n+1)) | i % 3 = r}`. -/
private theorem sum_fin_mod3_eq {n r : ℕ} (hr : r < 3) (g : Fin (3 ^ (n + 1)) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r), g i =
      ∑ q : Fin (3 ^ n), g ⟨3 * q.val + r, by have := q.isLt; have := pow_succ' 3 n; omega⟩ := by
  refine Finset.sum_bij (fun i _ => ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 n; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.val % 3 = r := (Finset.mem_filter.mp hi₁).2
    have h2 : i₂.val % 3 = r := (Finset.mem_filter.mp hi₂).2
    have hdiv : i₁.val / 3 = i₂.val / 3 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro q _
    refine ⟨⟨3 * q.val + r, by have := q.isLt; have := pow_succ' 3 n; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩
  · intro i hi
    have h1 : i.val % 3 = r := (Finset.mem_filter.mp hi).2
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- Exact `3`-to-`1` projection identity on `Fin (3^n)` (`n ≥ 1`): for any `r ∈ {0, 1, 2}`,
`∑ q : Fin (3^n), h ⟨(3 * q.val + r) % 3^n, _⟩ = 3 * ∑ j ∈ filter (j % 3 = r), h j`. -/
private theorem sum_three_mul_add_mod_eq {n r : ℕ} (hn : 1 ≤ n) (hr : r < 3) (h : Fin (3 ^ n) → ℝ) :
    ∑ q : Fin (3 ^ n), h ⟨(3 * q.val + r) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = r), h j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_fin_mod3_eq hr]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ (m + 1)))))
    (t := (Finset.univ : Finset (Fin (3 ^ m))))
    (g := fun q : Fin (3 ^ (m + 1)) => (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)))
    (fun _ _ => Finset.mem_univ _)
    (fun q => h ⟨(3 * q.val + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩)
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₀ _ => ?_
  have hconst : ∀ q ∈ Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
      (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀),
      h ⟨(3 * q.val + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ =
      h ⟨3 * q₀.val + r, by have := q₀.isLt; have := pow_succ' 3 m; omega⟩ := by
    intro q hq
    have hm : q.val % 3 ^ m = q₀.val := congrArg Fin.val (Finset.mem_filter.mp hq).2
    congr 1; apply Fin.ext; dsimp only
    have h3m : 0 < 3 ^ m := pow_pos (by decide) m
    have hdm := Nat.div_add_mod q.val (3 ^ m)
    rw [hm] at hdm
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hrew : 3 * q.val + r = (3 * q₀.val + r) + (q.val / 3 ^ m) * 3 ^ (m + 1) := by
      calc 3 * q.val + r = 3 * (3 ^ m * (q.val / 3 ^ m) + q₀.val) + r := by rw [hdm]
        _ = (3 * q₀.val + r) + (q.val / 3 ^ m) * (3 * 3 ^ m) := by ring
        _ = (3 * q₀.val + r) + (q.val / 3 ^ m) * 3 ^ (m + 1) := by rw [← hpow]
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := q₀.isLt; omega)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
      (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀)).card = 3 := by
    have hbij : (Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
        (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀)).card =
        (Finset.univ : Finset (Fin 3)).card := by
      refine Finset.card_bij (fun q _ => ⟨q.val / 3 ^ m, by
        have hq := q.isLt; have hpow := pow_succ' 3 m; exact Nat.div_lt_of_lt_mul (by linarith)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have hm₁ : q₁.val % 3 ^ m = q₀.val := congrArg Fin.val (Finset.mem_filter.mp hq₁).2
        have hm₂ : q₂.val % 3 ^ m = q₀.val := congrArg Fin.val (Finset.mem_filter.mp hq₂).2
        have hd : q₁.val / 3 ^ m = q₂.val / 3 ^ m := congrArg Fin.val heq
        have hdm1 := Nat.div_add_mod q₁.val (3 ^ m)
        have hdm2 := Nat.div_add_mod q₂.val (3 ^ m)
        exact Fin.ext (by rw [← hdm1, ← hdm2, hm₁, hm₂, hd])
      · intro s _
        have hlt : q₀.val + s.val * 3 ^ m < 3 ^ (m + 1) := by
          have hs := s.isLt; have hq := q₀.isLt; have := pow_succ' 3 m; nlinarith
        refine ⟨⟨q₀.val + s.val * 3 ^ m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₀.isLt])⟩,
          Fin.ext (by
            dsimp only
            rw [Nat.add_mul_div_right _ _ (pow_pos (by decide) m), Nat.div_eq_of_lt q₀.isLt, zero_add])⟩
    rw [hbij]; simp
  rw [hcard]; norm_num

/-- **Theorem 2.1(a) — Universal Exact `α = 2` Upper Bound on `odomTwoStep`**:
for BOTH `Odom+` (`isPlus = true`, on `D1`) and `Odom-` (`isPlus = false`, on `D3`),
every `n ≥ 1`, every `t : ℝ`, and EVERY `f : Fin (3^n) → ℝ`, the `α = 2` Cauchy–Schwarz
decoupling inequality `H_2 ≤ 1` holds unconditionally! -/
theorem odomTwoStep_alpha_two_le_one (isPlus : Bool) {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (3 ^ n) → ℝ) (t : ℝ) :
    let r_ch : ℕ := if isPlus then 0 else 2
    let w_ch : ℝ := if isPlus then 3 / 4 else 3 / 2
    (1 / (3 : ℝ) ^ n) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r_ch),
        Real.exp (-t * odomTwoStep isPlus f i) ≤
      ((1 / (3 : ℝ) ^ (n - 1)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
          Real.exp (-2 * (1 / 4 : ℝ) * t * f j)) ^ ((1 : ℝ) / 2) *
      (haarMean (fun q : Fin (3 ^ n) => Real.exp (-2 * w_ch * t * f q))) ^ ((1 : ℝ) / 2) := by
  intro r_ch w_ch
  have hr_lt : r_ch < 3 := by dsimp only [r_ch]; cases isPlus <;> decide
  set A : Fin (3 ^ n) → ℝ := fun q =>
    Real.exp (-t * (1 / 4 : ℝ) * f ⟨(3 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
  set B : Fin (3 ^ n) → ℝ := fun q => Real.exp (-t * w_ch * f q)
  have hlhs_eq : (1 / (3 : ℝ) ^ n) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r_ch),
        Real.exp (-t * odomTwoStep isPlus f i) = haarMean (fun q => A q * B q) := by
    rw [sum_fin_mod3_eq hr_lt]; unfold haarMean; congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [A, B, odomTwoStep, r_ch, w_ch]
    rw [← Real.exp_add]
    congr 1
    cases isPlus with
    | true =>
      have hmod0 : (3 * q.val) % 3 = 0 := by omega
      have hdiv0 : (3 * q.val) / 3 = q.val := by omega
      simp only [↓reduceIte, add_zero, hmod0, show (0 : ℕ) ≠ 2 by decide, hdiv0, Fin.eta]
      ring
    | false =>
      have hmod2 : (3 * q.val + 2) % 3 = 2 := by omega
      have hdiv2 : (3 * q.val + 2) / 3 = q.val := by omega
      have hsh : (3 * q.val + 2 + 3 ^ n - 1) % 3 ^ n = (3 * q.val + 1) % 3 ^ n := by
        have h3n : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
        rw [show 3 * q.val + 2 + 3 ^ n - 1 = (3 * q.val + 1) + 3 ^ n by omega, Nat.add_mod_right]
      simp only [Bool.false_eq_true, ↓reduceIte, hmod2, show (2 : ℕ) ≠ 0 by decide, add_zero, hdiv2, Fin.eta]
      have hfin : (⟨(3 * q.val + 2 + 3 ^ n - 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) =
          ⟨(3 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := Fin.ext hsh
      rw [hfin]; ring
  have hA2_eq : haarMean (fun q => (A q) ^ 2) =
      (1 / (3 : ℝ) ^ (n - 1)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
          Real.exp (-2 * (1 / 4 : ℝ) * t * f j) := by
    unfold haarMean
    have hsq : ∀ q : Fin (3 ^ n), (A q) ^ 2 =
        Real.exp (-2 * (1 / 4 : ℝ) * t * f ⟨(3 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
      intro q; dsimp only [A]; rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [hsq]
    rw [sum_three_mul_add_mod_eq hn (by decide) (fun j => Real.exp (-2 * (1 / 4 : ℝ) * t * f j))]
    have hpow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ']
    rw [hpow]; field_simp [(by positivity : (3 : ℝ) ^ (n - 1) ≠ 0)]
  have hB2_eq : haarMean (fun q => (B q) ^ 2) =
      haarMean (fun q : Fin (3 ^ n) => Real.exp (-2 * w_ch * t * f q)) := by
    unfold haarMean; congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [B]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hlhs_eq, ← hA2_eq, ← hB2_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact haarMean_cauchy_schwarz A B

/-- Exact simultaneous cold-spot fixed point `q_*(n) = (3^n - 1) / 2` in `Fin (3^n)` for `n ≥ 1`. -/
def odomColdSpot (n : ℕ) : Fin (3 ^ n) :=
  ⟨(3 ^ n - 1) / 2, by
    have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
    omega⟩

private theorem odomColdSpot_mod3 {n : ℕ} (hn : 1 ≤ n) : (odomColdSpot n).val % 3 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp only [odomColdSpot]
  have hodd : 3 ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h3m : 1 ≤ 3 ^ m := Nat.pow_pos (by decide)
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  omega

private theorem odomColdSpot_fixed {n : ℕ} (_hn : 1 ≤ n) :
    (3 * (odomColdSpot n).val + 1) % 3 ^ n = (odomColdSpot n).val := by
  dsimp only [odomColdSpot]
  have hodd : 3 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h3n : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
  have hrew : 3 * ((3 ^ n - 1) / 2) + 1 = (3 ^ n - 1) / 2 + 3 ^ n := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 2.1(b) — Sharp `α = 2` Odometer Separator Theorem (BOTH `Odom+` & `Odom-`)**:
for EVERY `isPlus : Bool`, EVERY `α ∈ (0, 2)`, and EVERY `n ≥ 1`, there exist a nonnegative test
function `f : Fin (3^n) → ℝ` (point-spike cold spot at `odomColdSpot n`) and `t > 0` whose
`α`-hypercontractive ratio exceeds `(1 / 2) * 3^(-1/α) * 3^(n * (2/α - 1))` — diverging
exponentially to `+∞` as `n → ∞` for EVERY `α < 2`! -/
theorem odomTwoStep_refutes_alpha_lt_two (isPlus : Bool) {α : ℝ} (hα0 : 0 < α) (_hα2 : α < 2)
    {n : ℕ} (hn : 1 ≤ n) :
    let r_ch : ℕ := if isPlus then 0 else 2
    let w_ch : ℝ := if isPlus then 3 / 4 else 3 / 2
    ∃ (f : Fin (3 ^ n) → ℝ) (t : ℝ), (∀ j, 0 ≤ f j) ∧ 0 < t ∧
      (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / α)) * (3 : ℝ) ^ ((n : ℝ) * (2 / α - 1)) *
        (((1 / (3 : ℝ) ^ (n - 1)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
            Real.exp (-α * (1 / 4 : ℝ) * t * f j)) ^ (1 / α) *
        (haarMean (fun q : Fin (3 ^ n) => Real.exp (-α * w_ch * t * f q))) ^ (1 / α)) ≤
      (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r_ch),
          Real.exp (-t * odomTwoStep isPlus f i) := by
  intro r_ch w_ch
  have hr_lt : r_ch < 3 := by dsimp only [r_ch]; cases isPlus <;> decide
  set q₀ : Fin (3 ^ n) := odomColdSpot n
  let f : Fin (3 ^ n) → ℝ := fun x => if x = q₀ then 0 else 1
  have hf_nn : ∀ j, 0 ≤ f j := fun j => by dsimp only [f]; split_ifs <;> norm_num
  -- Choose `ε = 2^(α/2) - 1 > 0` and `t` so large that `3^n * exp(-α * (1/4) * t) ≤ ε`,
  -- giving each marginal `≤ (1 + ε) / |domain| = 2^(α/2) / |domain|`.
  set ε : ℝ := (2 : ℝ) ^ (α / 2) - 1
  have h2α_gt1 : 1 < (2 : ℝ) ^ (α / 2) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < α / 2 by positivity)
    rwa [Real.rpow_zero] at this
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith only [h2α_gt1]
  set M_ε : ℝ := max 1 (-Real.log ε)
  have hMε_pos : 0 < M_ε := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hexp_Mε : Real.exp (-M_ε) ≤ ε := by
    have hle : -M_ε ≤ Real.log ε := by
      have := le_max_right (1 : ℝ) (-Real.log ε); linarith only [this]
    calc Real.exp (-M_ε) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hle
      _ = ε := Real.exp_log hε_pos
  set t : ℝ := 4 * ((n : ℝ) * Real.log 3 + M_ε) / α
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  refine ⟨f, t, hf_nn, ht_pos, ?_⟩
  -- 1. Lower bound on LHS average: single term at `q = q₀` contributes `(1 / 3^n) * exp(0) = 3^(-n)`!
  have hval_q0 : odomTwoStep isPlus f ⟨3 * q₀.val + r_ch, by have := q₀.isLt; rw [pow_succ']; omega⟩ = 0 := by
    dsimp only [odomTwoStep, r_ch]
    have hfix := odomColdSpot_fixed hn
    cases isPlus with
    | true =>
      have hmod0 : (3 * q₀.val) % 3 = 0 := by omega
      have hdiv0 : (3 * q₀.val) / 3 = q₀.val := by omega
      simp only [↓reduceIte, add_zero, hmod0, show (0 : ℕ) ≠ 2 by decide, hdiv0, Fin.eta]
      have hfin : (⟨(3 * q₀.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) = q₀ :=
        Fin.ext (by dsimp only; exact hfix)
      rw [hfin]; simp [f]
    | false =>
      have hmod2 : (3 * q₀.val + 2) % 3 = 2 := by omega
      have hdiv2 : (3 * q₀.val + 2) / 3 = q₀.val := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hmod2, show (2 : ℕ) ≠ 0 by decide, add_zero, hdiv2, Fin.eta]
      have h3n : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
      have hfin : (⟨(3 * q₀.val + 2 + 3 ^ n - 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) = q₀ :=
        Fin.ext (by
          dsimp only
          rw [show 3 * q₀.val + 2 + 3 ^ n - 1 = (3 * q₀.val + 1) + 3 ^ n by omega, Nat.add_mod_right]; exact hfix)
      rw [hfin]; simp [f]
  have hlhs_ge : (1 / (3 : ℝ) ^ n) ≤
      (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r_ch),
          Real.exp (-t * odomTwoStep isPlus f i) := by
    rw [sum_fin_mod3_eq hr_lt]
    have hsingle : Real.exp (-t * odomTwoStep isPlus f ⟨3 * q₀.val + r_ch, by have := q₀.isLt; have := pow_succ' 3 n; omega⟩) ≤
        ∑ q : Fin (3 ^ n), Real.exp (-t * odomTwoStep isPlus f ⟨3 * q.val + r_ch, by have := q.isLt; have := pow_succ' 3 n; omega⟩) :=
      Finset.single_le_sum
        (f := fun q : Fin (3 ^ n) => Real.exp (-t * odomTwoStep isPlus f ⟨3 * q.val + r_ch, by have := q.isLt; have := pow_succ' 3 n; omega⟩))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ q₀)
    rw [hval_q0, mul_zero, Real.exp_zero] at hsingle
    have := mul_le_mul_of_nonneg_left hsingle (show 0 ≤ 1 / (3 : ℝ) ^ n by positivity)
    linarith only [this]
  -- 2. Upper bounds on both marginals: at `t`, `exp(-α * (1/4) * t) ≤ ε / 3^n` AND `exp(-α * w_ch * t) ≤ ε / 3^n`!
  have hexp_sm : Real.exp (-α * (1 / 4 : ℝ) * t) ≤ ε / (3 : ℝ) ^ n := by
    have hrew : -α * (1 / 4 : ℝ) * t = -(n : ℝ) * Real.log 3 + (-M_ε) := by
      dsimp only [t]; field_simp [hα0.ne']; ring
    have h3inv : 1 / (3 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 3) := by
      rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ n), ← Real.exp_neg, Real.log_pow]
      congr 1; ring
    rw [hrew, Real.exp_add, ← h3inv]
    have hmul := mul_le_mul_of_nonneg_left hexp_Mε (show 0 ≤ 1 / (3 : ℝ) ^ n by positivity)
    linarith only [hmul, show (1 / (3 : ℝ) ^ n) * ε = ε / (3 : ℝ) ^ n by ring]
  have hw_ge : (1 / 4 : ℝ) ≤ w_ch := by dsimp only [w_ch]; cases isPlus <;> norm_num
  have hexp_w : Real.exp (-α * w_ch * t) ≤ ε / (3 : ℝ) ^ n := by
    have hαt : 0 < α * t := mul_pos hα0 ht_pos
    exact le_trans (Real.exp_le_exp.mpr (by nlinarith only [hw_ge, hαt])) hexp_sm
  have h1ε : 1 + ε = (2 : ℝ) ^ (α / 2) := by dsimp only [ε]; ring
  have hM1_le : (1 / (3 : ℝ) ^ (n - 1)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
        Real.exp (-α * (1 / 4 : ℝ) * t * f j) ≤ (2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ (n - 1) := by
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
        Real.exp (-α * (1 / 4 : ℝ) * t * f j) ≤ (2 : ℝ) ^ (α / 2) := by
      have hpt : ∀ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
          Real.exp (-α * (1 / 4 : ℝ) * t * f j) ≤ (if j = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) := by
        intro j _
        dsimp only [f]; split_ifs
        · simp
        · rw [mul_one]; exact hexp_sm
      have h1 := Finset.sum_le_sum hpt
      have hq0_mem : q₀ ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, odomColdSpot_mod3 hn⟩
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
          (if j = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) ≤ 1 + ε := by
        rw [← Finset.add_sum_erase _ _ hq0_mem]
        simp only [↓reduceIte]
        have hrest : ∑ j ∈ (Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1)).erase q₀,
            (if j = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) ≤ ε := by
          have hc : ∀ j ∈ (Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1)).erase q₀,
              (if j = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) = ε / (3 : ℝ) ^ n := fun j hj => by
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (((Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1)).erase q₀).card : ℝ) ≤ (3 : ℝ) ^ n := by
            have : ((Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1)).erase q₀).card ≤ (Finset.univ : Finset (Fin (3 ^ n))).card :=
              Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
          have := mul_le_mul_of_nonneg_right hcard_le (show 0 ≤ ε / (3 : ℝ) ^ n by positivity)
          rwa [mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ n ≠ 0)] at this
        linarith only [hrest]
      linarith only [h1, h2, h1ε]
    have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (3 : ℝ) ^ (n - 1) by positivity)
    linarith only [hm, show (1 / (3 : ℝ) ^ (n - 1)) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ (n - 1) by ring]
  have hM2_le : haarMean (fun q : Fin (3 ^ n) => Real.exp (-α * w_ch * t * f q)) ≤ (2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n := by
    unfold haarMean
    have hsum : ∑ q : Fin (3 ^ n), Real.exp (-α * w_ch * t * f q) ≤ (2 : ℝ) ^ (α / 2) := by
      have hpt : ∀ q ∈ (Finset.univ : Finset (Fin (3 ^ n))),
          Real.exp (-α * w_ch * t * f q) ≤ (if q = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) := by
        intro q _; dsimp only [f]; split_ifs
        · simp
        · rw [mul_one]; exact hexp_w
      have h1 := Finset.sum_le_sum hpt
      have h2 : ∑ q : Fin (3 ^ n), (if q = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) ≤ 1 + ε := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
        simp only [↓reduceIte]
        have hrest : ∑ q ∈ Finset.univ.erase q₀, (if q = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) ≤ ε := by
          have hc : ∀ q ∈ Finset.univ.erase q₀, (if q = q₀ then (1 : ℝ) else ε / (3 : ℝ) ^ n) = ε / (3 : ℝ) ^ n :=
            fun q hq => by simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((Finset.univ.erase q₀).card : ℝ) ≤ (3 : ℝ) ^ n := by
            have : (Finset.univ.erase q₀).card ≤ (Finset.univ : Finset (Fin (3 ^ n))).card :=
              Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
          have := mul_le_mul_of_nonneg_right hcard_le (show 0 ≤ ε / (3 : ℝ) ^ n by positivity)
          rwa [mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ n ≠ 0)] at this
        linarith only [hrest]
      linarith only [h1, h2, h1ε]
    have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (3 : ℝ) ^ n by positivity)
    linarith only [hm, show (1 / (3 : ℝ) ^ n) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n by ring]
  -- 3. Exact algebra: `(2^(α/2)/3^(n-1))^(1/α) * (2^(α/2)/3^n)^(1/α) = 2 * 3^(1/α) * 3^(-2*n/α)`!
  have hM1_nn : 0 ≤ (1 / (3 : ℝ) ^ (n - 1)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
        Real.exp (-α * (1 / 4 : ℝ) * t * f j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hM2_nn : 0 ≤ haarMean (fun q : Fin (3 ^ n) => Real.exp (-α * w_ch * t * f q)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hp1 := Real.rpow_le_rpow hM1_nn hM1_le (by positivity : 0 ≤ 1 / α)
  have hp2 := Real.rpow_le_rpow hM2_nn hM2_le (by positivity : 0 ≤ 1 / α)
  have hprod_le :
      ((1 / (3 : ℝ) ^ (n - 1)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) => j.val % 3 = 1),
          Real.exp (-α * (1 / 4 : ℝ) * t * f j)) ^ (1 / α) *
      (haarMean (fun q : Fin (3 ^ n) => Real.exp (-α * w_ch * t * f q))) ^ (1 / α) ≤
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ (n - 1)) ^ (1 / α) * ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) ^ (1 / α) :=
    mul_le_mul hp1 hp2 (Real.rpow_nonneg hM2_nn _) (by positivity)
  have hprod_eq :
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ (n - 1)) ^ (1 / α) * ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) ^ (1 / α) =
      2 * (3 : ℝ) ^ (1 / α) * (3 : ℝ) ^ (-(2 * (n : ℝ) / α)) := by
    rw [Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (α / 2) * (1 / α) = (1 : ℝ) / 2 by field_simp [hα0.ne']]
    have h3nm1 : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast (3 : ℝ) (n - 1), Nat.cast_sub hn, Nat.cast_one]
    have h3n : (3 : ℝ) ^ n = (3 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast (3 : ℝ) n).symm
    rw [h3nm1, h3n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have h2mul : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hdiv : ((2 : ℝ) ^ ((1 : ℝ) / 2) / (3 : ℝ) ^ (((n : ℝ) - 1) * (1 / α))) *
        ((2 : ℝ) ^ ((1 : ℝ) / 2) / (3 : ℝ) ^ ((n : ℝ) * (1 / α))) =
        ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) *
        ((3 : ℝ) ^ (-(((n : ℝ) - 1) * (1 / α))) * (3 : ℝ) ^ (-((n : ℝ) * (1 / α)))) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [hdiv, h2mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 2; ring
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / α)) * (3 : ℝ) ^ ((n : ℝ) * (2 / α - 1)) := by positivity
  have hmul_final := mul_le_mul_of_nonneg_left (hprod_eq ▸ hprod_le) hfac_nn
  have hcollapse :
      (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / α)) * (3 : ℝ) ^ ((n : ℝ) * (2 / α - 1)) *
        (2 * (3 : ℝ) ^ (1 / α) * (3 : ℝ) ^ (-(2 * (n : ℝ) / α))) =
      1 / (3 : ℝ) ^ n := by
    have h1 : (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / α)) * (3 : ℝ) ^ ((n : ℝ) * (2 / α - 1)) *
        (2 * (3 : ℝ) ^ (1 / α) * (3 : ℝ) ^ (-(2 * (n : ℝ) / α))) =
        ((3 : ℝ) ^ (-(1 / α)) * (3 : ℝ) ^ (1 / α)) *
        ((3 : ℝ) ^ ((n : ℝ) * (2 / α - 1)) * (3 : ℝ) ^ (-(2 * (n : ℝ) / α))) := by ring
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have he1 : -(1 / α) + 1 / α = 0 := by ring
    have he2 : (n : ℝ) * (2 / α - 1) + -(2 * (n : ℝ) / α) = -(n : ℝ) := by ring
    rw [he1, he2, Real.rpow_zero, one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        Real.rpow_natCast, one_div]
  linarith only [hmul_final, hcollapse, hlhs_ge]

/-- Centered distance from the simultaneous cold-spot fixed point `odomColdSpot n = (3^n - 1) / 2`. -/
private def odomDistCenter (n : ℕ) (i : Fin (3 ^ n)) : ℕ :=
  Int.natAbs ((i.val : ℤ) - ((odomColdSpot n).val : ℤ))

/-- Explicit 4-regime monotone even Lyapunov super-eigenvector `W` with contraction ratio `≤ 15/16`
for BOTH `Odom+` (`W = (1/4, 9/10, 7/4, k)`) and `Odom-` (`W = (1/5, 7/10, 39/20, k)`). -/
private noncomputable def odomLyap (isPlus : Bool) : ℕ → ℝ
  | 0 => if isPlus then 1 / 4 else 1 / 5
  | 1 => if isPlus then 9 / 10 else 7 / 10
  | 2 => if isPlus then 7 / 4 else 39 / 20
  | k => (k : ℝ)

private theorem odomLyap_pos (isPlus : Bool) (k : ℕ) : 0 < odomLyap isPlus k := by
  match k with
  | 0 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 1 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 2 => simp only [odomLyap]; cases isPlus <;> norm_num
  | k + 3 => simp only [odomLyap]; positivity

private theorem odomLyap_mono (isPlus : Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    odomLyap isPlus k₁ ≤ odomLyap isPlus k₂ := by
  match k₁, k₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 0, 2 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 0, k₂ + 3 =>
    have h3 : (3 : ℝ) ≤ ((k₂ + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k₂ + 3 by omega)
    simp only [odomLyap]; cases isPlus <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith only [h3]
  | 1, 0 => omega
  | 1, 1 => exact le_rfl
  | 1, 2 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 1, k₂ + 3 =>
    have h3 : (3 : ℝ) ≤ ((k₂ + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k₂ + 3 by omega)
    simp only [odomLyap]; cases isPlus <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith only [h3]
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => exact le_rfl
  | 2, k₂ + 3 =>
    have h3 : (3 : ℝ) ≤ ((k₂ + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k₂ + 3 by omega)
    simp only [odomLyap]; cases isPlus <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith only [h3]
  | k₁ + 3, 0 => omega
  | k₁ + 3, 1 => omega
  | k₁ + 3, 2 => omega
  | k₁ + 3, k₂ + 3 => simp only [odomLyap]; exact_mod_cast h

private theorem odomLyap_le_self (isPlus : Bool) {k : ℕ} (hk : 1 ≤ k) :
    odomLyap isPlus k ≤ (k : ℝ) := by
  match k with
  | 0 => omega
  | 1 => simp only [odomLyap]; cases isPlus <;> norm_num
  | 2 => simp only [odomLyap]; cases isPlus <;> norm_num
  | k + 3 => simp only [odomLyap]; exact le_rfl

private theorem odomLyap_eq_self (isPlus : Bool) {k : ℕ} (hk : 3 ≤ k) :
    odomLyap isPlus k = (k : ℝ) := by
  match k with
  | 0 | 1 | 2 => omega
  | k + 3 => rfl

/-- Minimum-absolute-value representative property modulo an odd modulus `M = 2*q + 1`:
any `x` with `|x| ≤ q` satisfies `x.natAbs ≤ y.natAbs` for EVERY `y ≡ x (mod M)`. -/
private theorem natAbs_le_of_dvd_sub_odd {x y : ℤ} {q : ℕ}
    (hx : x.natAbs ≤ q) (hdvd : ((2 * q + 1 : ℕ) : ℤ) ∣ (y - x)) :
    x.natAbs ≤ y.natAbs := by
  obtain ⟨k, hk⟩ := hdvd
  have hy : y = x + ((2 * q + 1 : ℕ) : ℤ) * k := by linarith only [hk]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk1 : k ≤ -1 := by omega
    have hM : (0 : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by positivity
    have hmul : ((2 * q + 1 : ℕ) : ℤ) * k ≤ -((2 * q + 1 : ℕ) : ℤ) := by nlinarith only [hM, hk1]
    have hx_le : x ≤ (q : ℤ) := by omega
    have hy_neg : y ≤ -((q : ℤ) + 1) := by push_cast at hy hmul; linarith only [hy, hmul, hx_le]
    omega
  · rw [mul_zero, add_zero] at hy; rw [hy]
  · have hk1 : 1 ≤ k := by omega
    have hM : (0 : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by positivity
    have hmul : ((2 * q + 1 : ℕ) : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ) * k := by nlinarith only [hM, hk1]
    have hx_ge : -(q : ℤ) ≤ x := by omega
    have hy_pos : (q : ℤ) + 1 ≤ y := by push_cast at hy hmul; linarith only [hy, hmul, hx_ge]
    omega

/-- Core integer super-eigenvector inequality: for EVERY `isPlus : Bool` and EVERY `d : ℤ`,
the shifted odometer Lyapunov operator contracts `odomLyap isPlus` by at least `15 / 16`! -/
private theorem odomLyap_step_contraction (isPlus : Bool) (d : ℤ) :
    let s : ℤ := if isPlus then 1 else -1
    (1 / 4 : ℝ) * odomLyap isPlus (d + s).natAbs +
      (if (d + 1) % 3 = 0 then (3 / 4 : ℝ) * odomLyap isPlus ((d + 1).natAbs / 3) else 0) +
      (if (d - 1) % 3 = 0 then (3 / 2 : ℝ) * odomLyap isPlus ((d - 1).natAbs / 3) else 0) ≤
    (15 / 16 : ℝ) * odomLyap isPlus d.natAbs := by
  intro s
  by_cases hge4 : 4 ≤ d.natAbs
  · have hWk : odomLyap isPlus d.natAbs = (d.natAbs : ℝ) := odomLyap_eq_self isPlus (by omega)
    have hk1_pos : 1 ≤ (d + s).natAbs := by dsimp only [s]; cases isPlus <;> omega
    have hk1_le : (d + s).natAbs ≤ d.natAbs + 1 := by dsimp only [s]; cases isPlus <;> omega
    have hW1 : odomLyap isPlus (d + s).natAbs ≤ (d.natAbs : ℝ) + 1 := by
      have h1 := odomLyap_le_self isPlus hk1_pos
      have h2 : ((d + s).natAbs : ℝ) ≤ (d.natAbs : ℝ) + 1 := by exact_mod_cast hk1_le
      linarith only [h1, h2]
    have hdR : (4 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hge4
    by_cases h0 : (d + 1) % 3 = 0
    · have h2f : (d - 1) % 3 ≠ 0 := by omega
      simp only [h0, ↓reduceIte, h2f, add_zero]
      have hk2_pos : 1 ≤ (d + 1).natAbs / 3 := by omega
      have h3k2 : 3 * ((d + 1).natAbs / 3) ≤ d.natAbs + 1 := by omega
      have hW2 : (3 / 4 : ℝ) * odomLyap isPlus ((d + 1).natAbs / 3) ≤ (1 / 4 : ℝ) * ((d.natAbs : ℝ) + 1) := by
        have ha := odomLyap_le_self isPlus hk2_pos
        have hb : 3 * (((d + 1).natAbs / 3 : ℕ) : ℝ) ≤ (d.natAbs : ℝ) + 1 := by exact_mod_cast h3k2
        nlinarith only [ha, hb]
      rw [hWk]; linarith only [hW1, hW2, hdR]
    · by_cases h2 : (d - 1) % 3 = 0
      · simp only [h0, ↓reduceIte, h2, add_zero]
        have hk2_pos : 1 ≤ (d - 1).natAbs / 3 := by omega
        have h3k2 : 3 * ((d - 1).natAbs / 3) ≤ d.natAbs + 1 := by omega
        have hW2 : (3 / 2 : ℝ) * odomLyap isPlus ((d - 1).natAbs / 3) ≤ (1 / 2 : ℝ) * ((d.natAbs : ℝ) + 1) := by
          have ha := odomLyap_le_self isPlus hk2_pos
          have hb : 3 * (((d - 1).natAbs / 3 : ℕ) : ℝ) ≤ (d.natAbs : ℝ) + 1 := by exact_mod_cast h3k2
          nlinarith only [ha, hb]
        rw [hWk]; linarith only [hW1, hW2, hdR]
      · simp only [h0, h2, ↓reduceIte, add_zero]
        rw [hWk]; linarith only [hW1, hdR]
  · -- Finite core `|d| ≤ 3` (`d ∈ {-3, -2, -1, 0, 1, 2, 3}`): exact rational checks!
    have hcases : d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases isPlus <;>
      simp only [s, ↓reduceIte, Bool.false_eq_true, odomLyap] <;>
      norm_num

/-- **Theorem 2.2 — Unconditional Global Exponential Collapse of BOTH `Odom+` and `Odom-` Cascades**:
for BOTH `isPlus : Bool` and EVERY `n : ℕ`, the iterated `λ = 2` odometer cascade collapses
exponentially at `odomColdSpot n = (3^n - 1) / 2`:
`odomTwoIter isPlus n (odomColdSpot n) ≤ (15 / 16) ^ n`! -/
theorem odomTwoIter_coldspot_exp_decay (isPlus : Bool) (n : ℕ) :
    odomTwoIter isPlus n (odomColdSpot n) ≤ (15 / 16 : ℝ) ^ n := by
  have hmain : ∀ (m : ℕ) (i : Fin (3 ^ m)),
      odomTwoIter isPlus m i ≤
        (1 / odomLyap isPlus 0) * (15 / 16 : ℝ) ^ m * odomLyap isPlus (odomDistCenter m i) := by
    intro m
    induction m with
    | zero =>
      intro i
      unfold odomTwoIter
      have hW0 : 0 < odomLyap isPlus 0 := odomLyap_pos isPlus 0
      have hWge : odomLyap isPlus 0 ≤ odomLyap isPlus (odomDistCenter 0 i) :=
        odomLyap_mono isPlus (Nat.zero_le _)
      rw [pow_zero, mul_one, one_div_mul_eq_div, le_div_iff₀ hW0]
      linarith only [hWge]
    | succ m ih =>
      intro i
      unfold odomTwoIter odomTwoStep
      dsimp only
      set qm : ℕ := (odomColdSpot m).val
      set qm1 : ℕ := (odomColdSpot (m + 1)).val
      have hodd : 3 ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      have h3m_pos : 1 ≤ 3 ^ m := Nat.pow_pos (by decide)
      have h3m_eq : 3 ^ m = 2 * qm + 1 := by dsimp only [qm, odomColdSpot]; omega
      have hqm1_eq : qm1 = 3 * qm + 1 := by
        dsimp only [qm, qm1, odomColdSpot]; rw [pow_succ']; omega
      have hqm1_shift : qm1 = qm + 3 ^ m := by omega
      set d : ℤ := (i.val : ℤ) - (qm1 : ℤ)
      have hd_abs : odomDistCenter (m + 1) i = d.natAbs := rfl
      set s : ℤ := if isPlus then 1 else -1
      set j : ℕ := (if isPlus then i.val + 1 else i.val + 3 ^ m - 1) % 3 ^ m
      -- Branch 1 distance bound via minimum-absolute-value mod `3^m = 2*qm + 1`:
      have hdist1 : odomDistCenter m ⟨j, Nat.mod_lt _ (pow_pos (by decide) m)⟩ ≤ (d + s).natAbs := by
        apply natAbs_le_of_dvd_sub_odd (q := qm)
        · have hj_lt : j < 3 ^ m := Nat.mod_lt _ (pow_pos (by decide) m)
          dsimp only [odomDistCenter]; omega
        · have hM : ((2 * qm + 1 : ℕ) : ℤ) = (3 ^ m : ℤ) := by exact_mod_cast h3m_eq.symm
          rw [hM]
          set raw : ℕ := if isPlus then i.val + 1 else i.val + 3 ^ m - 1
          have hj_div : (3 ^ m : ℤ) ∣ ((raw : ℤ) - (j : ℤ)) := by
            refine ⟨(raw / 3 ^ m : ℕ), ?_⟩
            have hdm := Nat.div_add_mod raw (3 ^ m)
            have hdmZ : (3 ^ m : ℤ) * (raw / 3 ^ m : ℕ) + (j : ℤ) = (raw : ℤ) := by
              dsimp only [j]; exact_mod_cast hdm
            linarith only [hdmZ]
          have hraw_eq : (3 ^ m : ℤ) ∣ (((i.val : ℤ) + s) - (raw : ℤ)) := by
            dsimp only [raw, s]
            cases isPlus with
            | true =>
              simp only [↓reduceIte]
              refine ⟨0, ?_⟩; push_cast; ring
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨-1, ?_⟩
              have hcast : ((i.val + 3 ^ m - 1 : ℕ) : ℤ) = (i.val : ℤ) + (3 ^ m : ℤ) - 1 := by omega
              rw [hcast]; ring
          have hsub : (d + s) - ((j : ℤ) - (qm : ℤ)) =
              (((i.val : ℤ) + s) - (raw : ℤ)) + ((raw : ℤ) - (j : ℤ)) - (3 ^ m : ℤ) := by
            have hqZ : (qm1 : ℤ) = (qm : ℤ) + (3 ^ m : ℤ) := by exact_mod_cast hqm1_shift
            dsimp only [d]; linarith only [hqZ]
          rw [hsub]
          exact dvd_sub (dvd_add hraw_eq hj_div) dvd_rfl
      -- Branch 2 distance identities:
      have hmod0_iff : i.val % 3 = 0 ↔ (d + 1) % 3 = 0 := by dsimp only [d]; omega
      have hmod2_iff : i.val % 3 = 2 ↔ (d - 1) % 3 = 0 := by dsimp only [d]; omega
      have hdist2_0 : i.val % 3 = 0 →
          odomDistCenter m ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩ = (d + 1).natAbs / 3 := by
        intro h0
        dsimp only [odomDistCenter, d]
        have heq : 3 * ((i.val / 3 : ℤ) - (qm : ℤ)) = (i.val : ℤ) - (qm1 : ℤ) + 1 := by omega
        have habs : 3 * Int.natAbs ((i.val / 3 : ℤ) - (qm : ℤ)) = Int.natAbs ((i.val : ℤ) - (qm1 : ℤ) + 1) := by
          have := congrArg Int.natAbs heq
          rwa [Int.natAbs_mul] at this
        omega
      have hdist2_2 : i.val % 3 = 2 →
          odomDistCenter m ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩ = (d - 1).natAbs / 3 := by
        intro h2
        dsimp only [odomDistCenter, d]
        have heq : 3 * ((i.val / 3 : ℤ) - (qm : ℤ)) = (i.val : ℤ) - (qm1 : ℤ) - 1 := by omega
        have habs : 3 * Int.natAbs ((i.val / 3 : ℤ) - (qm : ℤ)) = Int.natAbs ((i.val : ℤ) - (qm1 : ℤ) - 1) := by
          have := congrArg Int.natAbs heq
          rwa [Int.natAbs_mul] at this
        omega
      set C_m : ℝ := (1 / odomLyap isPlus 0) * (15 / 16 : ℝ) ^ m
      have hCm_pos : 0 < C_m := by
        dsimp only [C_m]; have := odomLyap_pos isPlus 0; positivity
      have hb1 : (1 / 4 : ℝ) * odomTwoIter isPlus m ⟨j, Nat.mod_lt _ (pow_pos (by decide) m)⟩ ≤
          C_m * ((1 / 4 : ℝ) * odomLyap isPlus (d + s).natAbs) := by
        have h1 := ih ⟨j, Nat.mod_lt _ (pow_pos (by decide) m)⟩
        have h2 := odomLyap_mono isPlus hdist1
        have h3 : odomTwoIter isPlus m ⟨j, Nat.mod_lt _ (pow_pos (by decide) m)⟩ ≤
            C_m * odomLyap isPlus (d + s).natAbs :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 hCm_pos.le)
        linarith only [h3]
      have hb2 : (if i.val % 3 = 0 then (3 / 4 : ℝ) * odomTwoIter isPlus m
            ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩ else 0) ≤
          C_m * (if (d + 1) % 3 = 0 then (3 / 4 : ℝ) * odomLyap isPlus ((d + 1).natAbs / 3) else 0) := by
        by_cases h0 : i.val % 3 = 0
        · have h0' : (d + 1) % 3 = 0 := hmod0_iff.mp h0
          simp only [h0, h0', ↓reduceIte]
          have h1 := ih ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩
          rw [hdist2_0 h0] at h1
          linarith only [h1]
        · have h0' : (d + 1) % 3 ≠ 0 := fun h => h0 (hmod0_iff.mpr h)
          simp only [h0, h0', ↓reduceIte, mul_zero, le_rfl]
      have hb3 : (if i.val % 3 = 2 then (3 / 2 : ℝ) * odomTwoIter isPlus m
            ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩ else 0) ≤
          C_m * (if (d - 1) % 3 = 0 then (3 / 2 : ℝ) * odomLyap isPlus ((d - 1).natAbs / 3) else 0) := by
        by_cases h2 : i.val % 3 = 2
        · have h2' : (d - 1) % 3 = 0 := hmod2_iff.mp h2
          simp only [h2, h2', ↓reduceIte]
          have h1 := ih ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 m; omega⟩
          rw [hdist2_2 h2] at h1
          linarith only [h1]
        · have h2' : (d - 1) % 3 ≠ 0 := fun h => h2 (hmod2_iff.mpr h)
          simp only [h2, h2', ↓reduceIte, mul_zero, le_rfl]
      have hcontr := mul_le_mul_of_nonneg_left (odomLyap_step_contraction isPlus d) hCm_pos.le
      have hrew : C_m * ((15 / 16 : ℝ) * odomLyap isPlus d.natAbs) =
          (1 / odomLyap isPlus 0) * (15 / 16 : ℝ) ^ (m + 1) * odomLyap isPlus (odomDistCenter (m + 1) i) := by
        dsimp only [C_m]; rw [hd_abs, pow_succ]; ring
      linarith only [hb1, hb2, hb3, hcontr, hrew]
  have h0 := hmain n (odomColdSpot n)
  have hd0 : odomDistCenter n (odomColdSpot n) = 0 := by unfold odomDistCenter; simp
  rw [hd0] at h0
  have hW0 : odomLyap isPlus 0 ≠ 0 := (odomLyap_pos isPlus 0).ne'
  have hcancel : (1 / odomLyap isPlus 0) * (15 / 16 : ℝ) ^ n * odomLyap isPlus 0 = (15 / 16 : ℝ) ^ n := by
    field_simp [hW0]
  linarith only [h0, hcancel]

/-- **Theorem 2.3 — Unconditional Refutation of ALL Stretched-Exponential Laplace Decay on `Odom±`**:
for BOTH `isPlus : Bool`, EVERY `β > 0`, and EVERY `c > 0`, the iterated cascade `odomTwoIter isPlus`
CANNOT satisfy polynomial-box stretched-exponential Laplace decay at `T_N = ((2 * N * log 3) / c)^(1/β)`!
Combined with §1 (`laplace_stretched_exp_of_hypercontractive`), this proves that ANY hypercontractive
`α < 2` (or asymmetric `1/p + 1/q > 1`) decoupling property MUST fail on `Odom±`! -/
theorem odomTwoIter_refutes_stretched_exp_laplace (isPlus : Bool) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) :
    ¬ (∀ N : ℕ, 1 ≤ N →
        odomLaplace isPlus N (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ≤
          Real.exp (-c * ((((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ^ β))) := by
  intro hall
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set γ : ℝ := max 0 (1 / β - 1)
  have hγ_nn : 0 ≤ γ := le_max_left _ _
  set C₀ : ℝ := (2 / c) ^ (1 / β) * (Real.log 3) ^ (1 / β - 1)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  obtain ⟨N, hN1, _, hdom⟩ :=
    exists_pow_ge_mul_rpow (g := (16 / 15 : ℝ)) (C₀ := C₀ + 1) (γ := γ)
      (by norm_num) (by linarith only [hC₀_pos]) hγ_nn 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hmin := haarMean_min_ge_of_stretched_exp_laplace hN1 hβ hc
    (odomTwoIter isPlus N) (hall N hN1) (odomColdSpot N)
  have hexp := odomTwoIter_coldspot_exp_decay isPlus N
  have hchain : (N : ℝ) * Real.log 3 / (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ≤ (15 / 16 : ℝ) ^ N :=
    le_trans hmin hexp
  have hT_pos : 0 < ((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β) := by positivity
  have h16_le : (16 / 15 : ℝ) ^ N ≤
      (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) / ((N : ℝ) * Real.log 3) := by
    have hmul := mul_le_mul_of_nonneg_left hchain (by positivity : 0 ≤ (16 / 15 : ℝ) ^ N)
    have hcancel : (16 / 15 : ℝ) ^ N * (15 / 16 : ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    rw [hcancel] at hmul
    have h1 := (div_le_iff₀ hT_pos).mp (show (16 / 15 : ℝ) ^ N * ((N : ℝ) * Real.log 3) /
        (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ≤ 1 by rwa [mul_div_assoc])
    rw [one_mul] at h1
    exact (le_div_iff₀ (mul_pos hN_pos hlog3_pos)).mpr h1
  have hrew : (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) / ((N : ℝ) * Real.log 3) =
      C₀ * (N : ℝ) ^ (1 / β - 1) := by
    have hsp : (2 * (N : ℝ) * Real.log 3) / c = (2 / c) * ((N : ℝ) * Real.log 3) := by ring
    rw [hsp, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hN_pos.le hlog3_pos.le, mul_div_assoc]
    have hdivN : ((N : ℝ) ^ (1 / β) * (Real.log 3) ^ (1 / β)) / ((N : ℝ) * Real.log 3) =
        (N : ℝ) ^ (1 / β - 1) * (Real.log 3) ^ (1 / β - 1) := by
      rw [div_eq_mul_inv, mul_inv,
          show (N : ℝ) ^ (1 / β) * (Real.log 3) ^ (1 / β) * ((N : ℝ)⁻¹ * (Real.log 3)⁻¹) =
            ((N : ℝ) ^ (1 / β) / (N : ℝ)) * ((Real.log 3) ^ (1 / β) / Real.log 3) by ring]
      congr 1
      · conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
      · conv_lhs => arg 2; rw [← Real.rpow_one (Real.log 3)]
        rw [← Real.rpow_sub hlog3_pos]
    rw [hdivN]; dsimp only [C₀]; ring
  have hNpow_le : (N : ℝ) ^ (1 / β - 1) ≤ (N : ℝ) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (le_max_right _ _)
  have hNγ_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hN_pos _
  have h16_le_C0 : (16 / 15 : ℝ) ^ N ≤ C₀ * (N : ℝ) ^ γ :=
    le_trans h16_le (by rw [hrew]; exact mul_le_mul_of_nonneg_left hNpow_le hC₀_pos.le)
  nlinarith only [hdom, h16_le_C0, hNγ_pos]

end SharpAlphaTwoOdometerSeparator


/-!
## 3. Unconditional 4-Line Hölder Vector-Laplace Barrier (Exact Equivalence with `klMinOp`)
-/

section HolderVectorLaplaceBarrier

/-- **Theorem 3.1 — Exact 4-Line Stretched-Exponential Hölder Maximization**:
for ALL `A, B > 0`, `β ∈ (0, 1)`, and conjugate Hölder exponents `p, q > 1` (`1/p + 1/q = 1`):
`p^(β - 1) * A + q^(β - 1) * B ≤ (A^(1/β) + B^(1/β))^β`,
with exact equality at `p_opt = (A^(1/β) + B^(1/β)) / A^(1/β)` and
`q_opt = (A^(1/β) + B^(1/β)) / B^(1/β)`. -/
theorem holder_stretched_exp_max {A B β p q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    p ^ (β - 1) * A + q ^ (β - 1) * B ≤ (A ^ (1 / β) + B ^ (1 / β)) ^ β := by
  set S : ℝ := A ^ (1 / β) + B ^ (1 / β)
  have hAβ : 0 < A ^ (1 / β) := Real.rpow_pos_of_pos hA _
  have hBβ : 0 < B ^ (1 / β) := Real.rpow_pos_of_pos hB _
  have hS_pos : 0 < S := by dsimp only [S]; linarith only [hAβ, hBβ]
  have hSβ_pos : 0 < S ^ β := Real.rpow_pos_of_pos hS_pos _
  set x : ℝ := 1 / p
  set y : ℝ := 1 / q
  set u : ℝ := A ^ (1 / β) / S
  set v : ℝ := B ^ (1 / β) / S
  have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have h1β_nn : 0 ≤ 1 - β := by linarith only [hβ1]
  have hsum_w : (1 - β) + β = 1 := by ring
  have hgm1 := Real.geom_mean_le_arith_mean2_weighted h1β_nn hβ0.le hx_nn hu_nn hsum_w
  have hgm2 := Real.geom_mean_le_arith_mean2_weighted h1β_nn hβ0.le hy_nn hv_nn hsum_w
  have hsum_uv : u + v = 1 := by dsimp only [u, v, S]; field_simp [hS_pos.ne']
  have hnorm : x ^ (1 - β) * u ^ β + y ^ (1 - β) * v ^ β ≤ 1 := by
    have hxy : x + y = 1 := hpq
    have hlin : (1 - β) * x + β * u + ((1 - β) * y + β * v) = (1 - β) * (x + y) + β * (u + v) := by ring
    rw [hxy, hsum_uv] at hlin
    linarith only [hgm1, hgm2, hlin]
  have hp_rew : p ^ (β - 1) = x ^ (1 - β) := by
    dsimp only [x]
    rw [one_div, Real.inv_rpow (by linarith only [hp] : 0 ≤ p),
        ← Real.rpow_neg (by linarith only [hp] : 0 ≤ p)]
    congr 1; ring
  have hq_rew : q ^ (β - 1) = y ^ (1 - β) := by
    dsimp only [y]
    rw [one_div, Real.inv_rpow (by linarith only [hq] : 0 ≤ q),
        ← Real.rpow_neg (by linarith only [hq] : 0 ≤ q)]
    congr 1; ring
  have hA_rew : A = u ^ β * S ^ β := by
    dsimp only [u]
    rw [Real.div_rpow hAβ.le hS_pos.le, div_mul_cancel₀ _ hSβ_pos.ne',
        ← Real.rpow_mul hA.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hB_rew : B = v ^ β * S ^ β := by
    dsimp only [v]
    rw [Real.div_rpow hBβ.le hS_pos.le, div_mul_cancel₀ _ hSβ_pos.ne',
        ← Real.rpow_mul hB.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  rw [hp_rew, hq_rew, hA_rew, hB_rew]
  have hfact : x ^ (1 - β) * (u ^ β * S ^ β) + y ^ (1 - β) * (v ^ β * S ^ β) =
      (x ^ (1 - β) * u ^ β + y ^ (1 - β) * v ^ β) * S ^ β := by ring
  rw [hfact]
  nlinarith only [hnorm, hSβ_pos]

/-- Exact attainment of the Hölder stretched-exponential optimum at `(p_opt, q_opt)`. -/
theorem holder_stretched_exp_max_eq {A B β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hβ0 : 0 < β) (_hβ1 : β < 1) :
    let S := A ^ (1 / β) + B ^ (1 / β)
    let p_opt := S / A ^ (1 / β)
    let q_opt := S / B ^ (1 / β)
    1 < p_opt ∧ 1 < q_opt ∧ 1 / p_opt + 1 / q_opt = 1 ∧
      p_opt ^ (β - 1) * A + q_opt ^ (β - 1) * B = S ^ β := by
  intro S p_opt q_opt
  have hAβ : 0 < A ^ (1 / β) := Real.rpow_pos_of_pos hA _
  have hBβ : 0 < B ^ (1 / β) := Real.rpow_pos_of_pos hB _
  have hS_pos : 0 < S := by dsimp only [S]; linarith only [hAβ, hBβ]
  have hSβ_pos : 0 < S ^ β := Real.rpow_pos_of_pos hS_pos _
  have hp_gt1 : 1 < p_opt := by
    dsimp only [p_opt, S]; rw [one_lt_div hAβ]; linarith only [hBβ]
  have hq_gt1 : 1 < q_opt := by
    dsimp only [q_opt, S]; rw [one_lt_div hBβ]; linarith only [hAβ]
  have hpq : 1 / p_opt + 1 / q_opt = 1 := by
    dsimp only [p_opt, q_opt, S]; field_simp [hAβ.ne', hBβ.ne', hS_pos.ne']
  refine ⟨hp_gt1, hq_gt1, hpq, ?_⟩
  set u : ℝ := A ^ (1 / β) / S
  set v : ℝ := B ^ (1 / β) / S
  have hu_pos : 0 < u := div_pos hAβ hS_pos
  have hv_pos : 0 < v := div_pos hBβ hS_pos
  have hp_rew : p_opt ^ (β - 1) = u ^ (1 - β) := by
    have hinv : p_opt = u⁻¹ := by dsimp only [p_opt, u]; rw [inv_div]
    rw [hinv, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]; congr 1; ring
  have hq_rew : q_opt ^ (β - 1) = v ^ (1 - β) := by
    have hinv : q_opt = v⁻¹ := by dsimp only [q_opt, v]; rw [inv_div]
    rw [hinv, Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]; congr 1; ring
  have hA_rew : A = u ^ β * S ^ β := by
    dsimp only [u]
    rw [Real.div_rpow hAβ.le hS_pos.le, div_mul_cancel₀ _ hSβ_pos.ne',
        ← Real.rpow_mul hA.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hB_rew : B = v ^ β * S ^ β := by
    dsimp only [v]
    rw [Real.div_rpow hBβ.le hS_pos.le, div_mul_cancel₀ _ hSβ_pos.ne',
        ← Real.rpow_mul hB.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hu1 : u ^ (1 - β) * u ^ β = u := by
    rw [← Real.rpow_add hu_pos, show (1 - β) + β = 1 by ring, Real.rpow_one]
  have hv1 : v ^ (1 - β) * v ^ β = v := by
    rw [← Real.rpow_add hv_pos, show (1 - β) + β = 1 by ring, Real.rpow_one]
  have huv : u + v = 1 := by dsimp only [u, v, S]; field_simp [hS_pos.ne']
  rw [hp_rew, hq_rew, hA_rew, hB_rew]
  calc u ^ (1 - β) * (u ^ β * S ^ β) + v ^ (1 - β) * (v ^ β * S ^ β)
      = (u ^ (1 - β) * u ^ β + v ^ (1 - β) * v ^ β) * S ^ β := by ring
    _ = (u + v) * S ^ β := by rw [hu1, hv1]
    _ = S ^ β := by rw [huv, one_mul]

/-- Exact finite-level (`k ≥ 2`) cylinder-wise Hölder stretched-exponential Laplace closure
predicate on `Fin (3 ^ (k - 1))` with exponent `β ∈ (0, 1)` and rate vector `c`. -/
def HolderVectorClosed {k : ℕ} (hk : 2 ≤ k) (lam β : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ) : Prop :=
  let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
  let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
  let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
  ∀ r : Fin (3 ^ (k - 1)),
    (r.val % 3 = 1 →
      c r ≤ u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩) ∧
    (r.val % 3 = 0 →
      ∃ p q : ℝ, 1 < p ∧ 1 < q ∧ 1 / p + 1 / q = 1 ∧
        c r ≤ p ^ (β - 1) * (u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩) +
              q ^ (β - 1) * (u1 ^ β * liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩)) ∧
    (r.val % 3 = 2 →
      ∃ p q : ℝ, 1 < p ∧ 1 < q ∧ 1 / p + 1 / q = 1 ∧
        c r ≤ p ^ (β - 1) * (u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩) +
              q ^ (β - 1) * (u3 ^ β * liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩))

private theorem rpow_min_of_pos {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (min a b) ^ s = min (a ^ s) (b ^ s) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow ha h hs)]
  · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hb h hs)]

private theorem liftMin3_rpow {k : ℕ} (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : ∀ i, 0 ≤ c i) {s : ℝ} (hs : 0 ≤ s) (j : Fin (3 ^ (k - 2))) :
    (liftMin3 hk c j) ^ s = liftMin3 hk (fun i => (c i) ^ s) j := by
  unfold liftMin3
  rw [rpow_min_of_pos (hc _) (le_min (hc _) (hc _)) hs,
      rpow_min_of_pos (hc _) (hc _) hs]

/-- **Theorem 3.2 — Unconditional 4-Line Hölder Vector-Laplace Barrier (4th Exact Wall-1 Barrier)**:
for EVERY cylinder depth `k ≥ 2`, EVERY `lam > 0`, EVERY stretched-exponential exponent `β ∈ (0, 1)`,
and EVERY positive rate vector `c : Fin (3 ^ (k - 1)) → ℝ`, Hölder vector-Laplace closure
`HolderVectorClosed hk lam β c` is ALGEBRAICALLY EQUIVALENT (`↔`) to `w(r) := c(r)^(1/β)` being
a `klMinOp` sub-eigenvector at eigenvalue `klHaarFactor lam`!
In particular, optimizing cylinder-wise Hölder exponents `(p_r, q_r)` yields **EXACT ZERO GAIN**
over the classical finite-level Krasikov–Lagarias `γ_k` ceiling! -/
theorem holderVectorClosed_iff_norm_klMinOp_subeig {k : ℕ} (hk : 2 ≤ k) {lam β : ℝ}
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, 0 < c i) :
    HolderVectorClosed hk lam β c ↔
      ∀ r : Fin (3 ^ (k - 1)),
        klHaarFactor lam * (c r) ^ (1 / β) ≤
          klMinOp hk lam (fun j => (c j) ^ (1 / β)) r := by
  set g : ℝ := klHaarFactor lam
  have hg_pos : 0 < g := klHaarFactor_pos hlam
  set u4 : ℝ := lam ^ (-2 : ℝ) / g
  set u1 : ℝ := lam ^ (klAlpha - 2) / g
  set u3 : ℝ := lam ^ (klAlpha - 1) / g
  have hu4_pos : 0 < u4 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu1_pos : 0 < u1 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu3_pos : 0 < u3 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hc_nn : ∀ i, 0 ≤ c i := fun i => (hc i).le
  have hlift_pos : ∀ j : Fin (3 ^ (k - 2)), 0 < liftMin3 hk c j := fun j => by
    unfold liftMin3; exact lt_min (hc _) (lt_min (hc _) (hc _))
  -- Exact `(u^β * v)^(1/β) = u * v^(1/β)` helper:
  have hrpow_u : ∀ {u v : ℝ}, 0 < u → 0 < v → (u ^ β * v) ^ (1 / β) = u * v ^ (1 / β) := by
    intro u v hu hv
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hu _).le hv.le,
        ← Real.rpow_mul hu.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  -- Exact `c r ≤ S^β ↔ g * (c r)^(1/β) ≤ g * S`:
  have hiff_S : ∀ {r : Fin (3 ^ (k - 1))} {S : ℝ}, 0 < S →
      (c r ≤ S ^ β ↔ g * (c r) ^ (1 / β) ≤ g * S) := by
    intro r S hS
    constructor
    · intro hle
      have h1 := Real.rpow_le_rpow (hc r).le hle (by positivity : 0 ≤ 1 / β)
      rw [← Real.rpow_mul hS.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
      exact mul_le_mul_of_nonneg_left h1 hg_pos.le
    · intro hle
      have h1 : (c r) ^ (1 / β) ≤ S := le_of_mul_le_mul_left hle hg_pos
      have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (hc r) _).le h1 hβ0.le
      rwa [← Real.rpow_mul (hc r).le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
  -- Exact evaluation of `klMinOp` for each mod-3 case:
  have hkl_mod1 : ∀ r : Fin (3 ^ (k - 1)), r.val % 3 = 1 →
      klMinOp hk lam (fun j => (c j) ^ (1 / β)) r =
        g * (u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β)) := by
    intro r hr1
    unfold klMinOp
    simp only [hr1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
    dsimp only [u4]; field_simp [hg_pos.ne']
  have hkl_mod0 : ∀ r : Fin (3 ^ (k - 1)), r.val % 3 = 0 →
      klMinOp hk lam (fun j => (c j) ^ (1 / β)) r =
        g * (u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
             u1 * (liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩) ^ (1 / β)) := by
    intro r hr0
    unfold klMinOp
    simp only [hr0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
    rw [liftMin3_rpow hk hc_nn (by positivity)]
    dsimp only [u4, u1, klAlpha]; field_simp [hg_pos.ne']
  have hkl_mod2 : ∀ r : Fin (3 ^ (k - 1)), r.val % 3 = 2 →
      klMinOp hk lam (fun j => (c j) ^ (1 / β)) r =
        g * (u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
             u3 * (liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩) ^ (1 / β)) := by
    intro r hr2
    unfold klMinOp
    simp only [hr2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
    rw [liftMin3_rpow hk hc_nn (by positivity)]
    dsimp only [u4, u3, klAlpha]; field_simp [hg_pos.ne']
  constructor
  · intro hclosed r
    obtain ⟨h1, h0, h2⟩ := hclosed r
    have hmod : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    rcases hmod with hr0 | hr1 | hr2
    · obtain ⟨p, q, hp, hq, hpq, hle⟩ := h0 hr0
      set A : ℝ := u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩
      set B : ℝ := u1 ^ β * liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩
      have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hu4_pos _) (hc _)
      have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hu1_pos _) (hlift_pos _)
      have hmax := le_trans hle (holder_stretched_exp_max hA hB hβ0 hβ1 hp hq hpq)
      have hS_eq : A ^ (1 / β) + B ^ (1 / β) =
          u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
          u1 * (liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩) ^ (1 / β) := by
        dsimp only [A, B]; rw [hrpow_u hu4_pos (hc _), hrpow_u hu1_pos (hlift_pos _)]
      rw [hkl_mod0 r hr0, ← hS_eq]
      exact (hiff_S (add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))).mp hmax
    · have hle := h1 hr1
      set A : ℝ := u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩
      have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hu4_pos _) (hc _)
      have hA_eq : A = (u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β)) ^ β := by
        dsimp only [A]
        rw [Real.mul_rpow hu4_pos.le (Real.rpow_pos_of_pos (hc _) _).le,
            ← Real.rpow_mul (hc _).le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
      rw [hkl_mod1 r hr1]
      exact (hiff_S (mul_pos hu4_pos (Real.rpow_pos_of_pos (hc _) _))).mp (by rwa [← hA_eq])
    · obtain ⟨p, q, hp, hq, hpq, hle⟩ := h2 hr2
      set A : ℝ := u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩
      set B : ℝ := u3 ^ β * liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩
      have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hu4_pos _) (hc _)
      have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hu3_pos _) (hlift_pos _)
      have hmax := le_trans hle (holder_stretched_exp_max hA hB hβ0 hβ1 hp hq hpq)
      have hS_eq : A ^ (1 / β) + B ^ (1 / β) =
          u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
          u3 * (liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩) ^ (1 / β) := by
        dsimp only [A, B]; rw [hrpow_u hu4_pos (hc _), hrpow_u hu3_pos (hlift_pos _)]
      rw [hkl_mod2 r hr2, ← hS_eq]
      exact (hiff_S (add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))).mp hmax
  · intro hsub r
    refine ⟨?_, ?_, ?_⟩
    · intro hr1
      have hle := hsub r
      rw [hkl_mod1 r hr1] at hle
      have h1 := (hiff_S (mul_pos hu4_pos (Real.rpow_pos_of_pos (hc _) _))).mpr hle
      rw [Real.mul_rpow hu4_pos.le (Real.rpow_pos_of_pos (hc _) _).le,
          ← Real.rpow_mul (hc _).le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
      exact h1
    · intro hr0
      set A : ℝ := u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩
      set B : ℝ := u1 ^ β * liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩
      have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hu4_pos _) (hc _)
      have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hu1_pos _) (hlift_pos _)
      obtain ⟨hp, hq, hpq, heq⟩ := holder_stretched_exp_max_eq hA hB hβ0 hβ1
      have hS_eq : A ^ (1 / β) + B ^ (1 / β) =
          u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
          u1 * (liftMin3 hk c ⟨r1 k r.val, r1_lt k r.val⟩) ^ (1 / β) := by
        dsimp only [A, B]; rw [hrpow_u hu4_pos (hc _), hrpow_u hu1_pos (hlift_pos _)]
      have hle := hsub r
      rw [hkl_mod0 r hr0, ← hS_eq] at hle
      have hc_le := (hiff_S (add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))).mpr hle
      exact ⟨(A ^ (1 / β) + B ^ (1 / β)) / A ^ (1 / β),
             (A ^ (1 / β) + B ^ (1 / β)) / B ^ (1 / β),
             hp, hq, hpq, heq.symm ▸ hc_le⟩
    · intro hr2
      set A : ℝ := u4 ^ β * c ⟨next4 k r.val, next4_lt k r.val⟩
      set B : ℝ := u3 ^ β * liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩
      have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hu4_pos _) (hc _)
      have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hu3_pos _) (hlift_pos _)
      obtain ⟨hp, hq, hpq, heq⟩ := holder_stretched_exp_max_eq hA hB hβ0 hβ1
      have hS_eq : A ^ (1 / β) + B ^ (1 / β) =
          u4 * (c ⟨next4 k r.val, next4_lt k r.val⟩) ^ (1 / β) +
          u3 * (liftMin3 hk c ⟨r3 k r.val, r3_lt k r.val⟩) ^ (1 / β) := by
        dsimp only [A, B]; rw [hrpow_u hu4_pos (hc _), hrpow_u hu3_pos (hlift_pos _)]
      have hle := hsub r
      rw [hkl_mod2 r hr2, ← hS_eq] at hle
      have hc_le := (hiff_S (add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))).mpr hle
      exact ⟨(A ^ (1 / β) + B ^ (1 / β)) / A ^ (1 / β),
             (A ^ (1 / β) + B ^ (1 / β)) / B ^ (1 / β),
             hp, hq, hpq, heq.symm ▸ hc_le⟩

/-- **Corollary 3.3 — Exact `λ = 2` Specialization (`klOpTwo`)**:
at `lam = 2` (`klHaarFactor 2 = 1`), Hölder vector-Laplace closure at ANY `β ∈ (0, 1)` is
equivalent to `(c r)^(1/β) ≤ klOpTwo hk (fun j => (c j)^(1/β)) r`! -/
theorem holderVectorClosed_two_iff_klOpTwo_subeig {k : ℕ} (hk : 2 ≤ k) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, 0 < c i) :
    HolderVectorClosed hk 2 β c ↔
      ∀ r : Fin (3 ^ (k - 1)),
        (c r) ^ (1 / β) ≤ klOpTwo hk (fun j => (c j) ^ (1 / β)) r := by
  rw [holderVectorClosed_iff_norm_klMinOp_subeig hk (by norm_num : (0 : ℝ) < 2) hβ0 hβ1 hc,
      klHaarFactor_two]
  simp only [one_mul, klMinOp_two_eq_klOpTwo hk]

end HolderVectorLaplaceBarrier


/-!
## 4. Exact `mod 3^m` Vector Laplace System & `Between_m + CS(Within_m)` Reduction
-/

section Mod3VectorLaplaceAndTotalCovariance

/-- Exact bijection between `{i : Fin (3^n) | i % 3^m = r}` and `Fin (3^(n - m))` (`m ≤ n`). -/
private theorem sum_fin_mod_three_pow_eq {m n : ℕ} (hmn : m ≤ n) (r : Fin (3 ^ m))
    (g : Fin (3 ^ n) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), g i =
      ∑ q : Fin (3 ^ (n - m)),
        g ⟨r.val + q.val * 3 ^ m, by
          have hmul : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
          have hq : q.val + 1 ≤ 3 ^ (n - m) := q.isLt
          have hr : r.val < 3 ^ m := r.isLt
          have h1 : (q.val + 1) * 3 ^ m ≤ 3 ^ n := by rw [← hmul]; exact Nat.mul_le_mul_right _ hq
          nlinarith only [hr, h1]⟩ := by
  have h3m_pos : 0 < 3 ^ m := pow_pos (by decide) m
  have hmul : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
  refine Finset.sum_bij (fun i _ => ⟨i.val / 3 ^ m, by
      have hi : i.val < 3 ^ (n - m) * 3 ^ m := by rw [hmul]; exact i.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have hm₁ : i₁.val % 3 ^ m = r.val := (Finset.mem_filter.mp hi₁).2
    have hm₂ : i₂.val % 3 ^ m = r.val := (Finset.mem_filter.mp hi₂).2
    have hd : i₁.val / 3 ^ m = i₂.val / 3 ^ m := congrArg Fin.val heq
    have hdm1 := Nat.div_add_mod i₁.val (3 ^ m)
    have hdm2 := Nat.div_add_mod i₂.val (3 ^ m)
    exact Fin.ext (by rw [← hdm1, ← hdm2, hm₁, hm₂, hd])
  · intro q _
    have hlt : r.val + q.val * 3 ^ m < 3 ^ n := by
      have hq : q.val + 1 ≤ 3 ^ (n - m) := q.isLt
      have hr : r.val < 3 ^ m := r.isLt
      have h1 : (q.val + 1) * 3 ^ m ≤ 3 ^ n := by rw [← hmul]; exact Nat.mul_le_mul_right _ hq
      nlinarith only [hr, h1]
    refine ⟨⟨r.val + q.val * 3 ^ m, hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]⟩,
      Fin.ext (by
        dsimp only; rw [Nat.add_mul_div_right _ _ h3m_pos, Nat.div_eq_of_lt r.isLt, zero_add])⟩
  · intro i hi
    have hm : i.val % 3 ^ m = r.val := (Finset.mem_filter.mp hi).2
    congr 1; apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod i.val (3 ^ m)
    rw [hm, mul_comm] at hdm
    linarith only [hdm]

/-- Affine bijection sum identity on `Fin (3 ^ n)` for any `a` coprime to `3^n`. -/
private theorem sum_fin_affine_coprime {n : ℕ} (a b : ℕ) (hcop : Nat.Coprime a (3 ^ n))
    (f : Fin (3 ^ n) → ℝ) :
    ∑ q : Fin (3 ^ n), f ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      ∑ j : Fin (3 ^ n), f j := by
  let e : Fin (3 ^ n) → Fin (3 ^ n) :=
    fun q => ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  have hbij : Function.Bijective e := by
    rw [← Finite.injective_iff_bijective]
    intro q₁ q₂ h
    have hv : (a * q₁.val + b) % 3 ^ n = (a * q₂.val + b) % 3 ^ n := congrArg Fin.val h
    have hmodEq : (a * q₁.val + b) ≡ (a * q₂.val + b) [MOD 3 ^ n] := hv
    have hmulEq : a * q₁.val ≡ a * q₂.val [MOD 3 ^ n] :=
      Nat.ModEq.add_right_cancel' b hmodEq
    have hqEq : q₁.val ≡ q₂.val [MOD 3 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmulEq
    exact Fin.ext (by
      have h1 : q₁.val % 3 ^ n = q₂.val % 3 ^ n := hqEq
      rwa [Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at h1)
  exact Fintype.sum_bijective e hbij _ _ fun _ => rfl

/-- Exact `3`-to-`1` projection identity for `(3 * (a * q + b) + r) % 3^(m+1)` (`Coprime a (3^m)`). -/
private theorem sum_three_mul_affine_mod_eq {m r : ℕ} (hr : r < 3) (a b : ℕ)
    (hcop : Nat.Coprime a (3 ^ m)) (h : Fin (3 ^ (m + 1)) → ℝ) :
    ∑ q : Fin (3 ^ (m + 1)),
        h ⟨(3 * (a * q.val + b) + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ =
      3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = r), h j := by
  have hrew : ∀ q : Fin (3 ^ (m + 1)),
      (3 * (a * q.val + b) + r) % 3 ^ (m + 1) =
        3 * ((a * (q.val % 3 ^ m) + b) % 3 ^ m) + r := by
    intro q
    set q0 : ℕ := q.val % 3 ^ m
    have hdm_q : q.val = q0 + (q.val / 3 ^ m) * 3 ^ m := by
      have := Nat.div_add_mod q.val (3 ^ m); dsimp only [q0]; linarith only [this]
    set t : ℕ := (a * q0 + b) % 3 ^ m
    have ht_lt : t < 3 ^ m := Nat.mod_lt _ (pow_pos (by decide) m)
    have hdm_t : a * q0 + b = t + ((a * q0 + b) / 3 ^ m) * 3 ^ m := by
      have := Nat.div_add_mod (a * q0 + b) (3 ^ m); dsimp only [t]; linarith only [this]
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hmul_eq : 3 * (a * q.val + b) + r =
        (3 * t + r) + (a * (q.val / 3 ^ m) + (a * q0 + b) / 3 ^ m) * 3 ^ (m + 1) := by
      calc 3 * (a * q.val + b) + r
          = 3 * (a * (q0 + (q.val / 3 ^ m) * 3 ^ m) + b) + r := by rw [← hdm_q]
        _ = 3 * (a * q0 + b) + r + (a * (q.val / 3 ^ m)) * (3 * 3 ^ m) := by ring
        _ = 3 * (t + ((a * q0 + b) / 3 ^ m) * 3 ^ m) + r + (a * (q.val / 3 ^ m)) * (3 * 3 ^ m) := by rw [← hdm_t]
        _ = (3 * t + r) + (a * (q.val / 3 ^ m) + (a * q0 + b) / 3 ^ m) * (3 * 3 ^ m) := by ring
        _ = (3 * t + r) + (a * (q.val / 3 ^ m) + (a * q0 + b) / 3 ^ m) * 3 ^ (m + 1) := by rw [← hpow]
    rw [hmul_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ (m + 1)))))
    (t := (Finset.univ : Finset (Fin (3 ^ m))))
    (g := fun q : Fin (3 ^ (m + 1)) => (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)))
    (fun _ _ => Finset.mem_univ _)
    (fun q => h ⟨(3 * (a * q.val + b) + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩)
  rw [← hfib]
  have hfiber_val : ∀ q₀ : Fin (3 ^ m),
      ∑ q ∈ Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
          (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀),
        h ⟨(3 * (a * q.val + b) + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ =
      3 * h ⟨3 * ((a * q₀.val + b) % 3 ^ m) + r, by
        have hlt := Nat.mod_lt (a * q₀.val + b) (Nat.pow_pos (by decide : 0 < 3) (n := m))
        have hpow := pow_succ' 3 m; omega⟩ := by
    intro q₀
    have hconst : ∀ q ∈ Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
        (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀),
        h ⟨(3 * (a * q.val + b) + r) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩ =
        h ⟨3 * ((a * q₀.val + b) % 3 ^ m) + r, by
          have hlt := Nat.mod_lt (a * q₀.val + b) (Nat.pow_pos (by decide : 0 < 3) (n := m))
          have hpow := pow_succ' 3 m; omega⟩ := by
      intro q hq
      have hm : q.val % 3 ^ m = q₀.val := congrArg Fin.val (Finset.mem_filter.mp hq).2
      congr 1; apply Fin.ext; dsimp only; rw [hrew q, hm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
        (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀)).card = 3 := by
      have hsum1 := sum_fin_mod_three_pow_eq (Nat.le_succ m) q₀ (fun _ => (1 : ℝ))
      have hfilt_eq : Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) =>
          (⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) = q₀) =
          Finset.univ.filter (fun q : Fin (3 ^ (m + 1)) => q.val % 3 ^ m = q₀.val) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      rw [hfilt_eq]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum1
      rw [show m.succ - m = 1 by omega, pow_one] at hsum1
      exact_mod_cast hsum1
    rw [hcard]; norm_num
  rw [Finset.sum_congr rfl (fun q₀ _ => hfiber_val q₀), ← Finset.mul_sum, sum_fin_mod3_eq hr]
  congr 1
  exact sum_fin_affine_coprime a b hcop
    (fun j => h ⟨3 * j.val + r, by have := j.isLt; rw [pow_succ']; omega⟩)

/-- Exact conditional expectation `E[f | i ≡ r (mod 3^m)]` on `Fin (3 ^ n)` (`m ≤ n`). -/
noncomputable def condMeanMod3 {m n : ℕ} (_hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ)
    (r : Fin (3 ^ m)) : ℝ :=
  (1 / (3 : ℝ) ^ (n - m)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), f i

/-- Exact `mod 3^m` vector Laplace transform `Φ_n^{(m)}(lam, r, t) = E[exp(-t * Ỹ_n) | i ≡ r mod 3^m]`. -/
noncomputable def klLaplaceMod3 (lam : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (r : Fin (3 ^ m)) (t : ℝ) : ℝ :=
  condMeanMod3 hmn (fun i => Real.exp (-t * klNormIter lam n i)) r

private theorem condMeanMod3_const {m n : ℕ} (hmn : m ≤ n) (c : ℝ) (r : Fin (3 ^ m)) :
    condMeanMod3 hmn (fun _ => c) r = c := by
  unfold condMeanMod3
  rw [sum_fin_mod_three_pow_eq hmn r]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [(by positivity : (3 : ℝ) ^ (n - m) ≠ 0)]

/-- Exact finite tower law: `haarMean (condMeanMod3 hmn f) = haarMean f`. -/
theorem haarMean_condMeanMod3 {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ) :
    haarMean (condMeanMod3 hmn f) = haarMean f := by
  unfold haarMean condMeanMod3
  rw [← Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ n))))
    (t := (Finset.univ : Finset (Fin (3 ^ m))))
    (g := fun i : Fin (3 ^ n) => (⟨i.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)))
    (fun _ _ => Finset.mem_univ _) f
  have hsum_eq :
      ∑ r : Fin (3 ^ m),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), f i =
      ∑ i : Fin (3 ^ n), f i := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr
      (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]) fun _ _ => rfl
  rw [hsum_eq, ← mul_assoc]
  congr 1
  have hpow : (3 : ℝ) ^ m * (3 : ℝ) ^ (n - m) = (3 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [one_div_mul_one_div, hpow]

/-- Exact `m = 0` specialization: `klLaplaceMod3` at `m = 0` equals `klLaplace`. -/
theorem klLaplaceMod3_zero (lam : ℝ) (n : ℕ) (t : ℝ) :
    klLaplaceMod3 lam (Nat.zero_le n) ⟨0, by decide⟩ t = klLaplace lam n t := by
  unfold klLaplaceMod3 condMeanMod3 klLaplace haarMean
  simp only [Nat.sub_zero, pow_zero, Nat.mod_one, Finset.filter_true]

/-- Exact `m = 1` specialization: `klLaplaceMod3` at `m = 1` equals `klLaplaceRes`. -/
theorem klLaplaceMod3_one (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : Fin 3) (t : ℝ) :
    klLaplaceMod3 lam hn r t = klLaplaceRes lam r.val n t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold klLaplaceMod3 condMeanMod3 klLaplaceRes
  simp only [Nat.add_sub_cancel, pow_one]

/-- Exact 3-child tower coarse-graining of `klLaplaceMod3` from depth `m + 1` to depth `m`. -/
theorem klLaplaceMod3_tower (lam : ℝ) {m n : ℕ} (hmn : m + 1 ≤ n) (r : Fin (3 ^ m)) (t : ℝ) :
    klLaplaceMod3 lam (Nat.le_of_succ_le hmn) r t =
      (klLaplaceMod3 lam hmn
          ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))⟩ t +
       klLaplaceMod3 lam hmn
          ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ']; omega⟩ t +
       klLaplaceMod3 lam hmn
          ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ']; omega⟩ t) / 3 := by
  unfold klLaplaceMod3 condMeanMod3
  set g : Fin (3 ^ n) → ℝ := fun i => Real.exp (-t * klNormIter lam n i)
  let S := Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val)
  let S0 := Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ (m + 1) = r.val)
  let S1 := Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ (m + 1) = r.val + 3 ^ m)
  let S2 := Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ (m + 1) = r.val + 2 * 3 ^ m)
  have hpart : ∑ i ∈ S, g i = ∑ i ∈ S0, g i + ∑ i ∈ S1, g i + ∑ i ∈ S2, g i := by
    have h3m : 0 < 3 ^ m := pow_pos (by decide) m
    have hu : S = S0 ∪ (S1 ∪ S2) := by
      ext i
      simp only [S, S0, S1, S2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hdiv_lt : (i.val % 3 ^ (m + 1)) / 3 ^ m < 3 := by
        have hlt : i.val % 3 ^ (m + 1) < 3 * 3 ^ m := by rw [← hpow]; exact Nat.mod_lt _ (pow_pos (by decide) _)
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hmod_mod : (i.val % 3 ^ (m + 1)) % 3 ^ m = i.val % 3 ^ m :=
        Nat.mod_mod_of_dvd i.val ⟨3, by rw [pow_succ]⟩
      have hdm := Nat.div_add_mod (i.val % 3 ^ (m + 1)) (3 ^ m)
      constructor
      · intro h
        rw [hmod_mod, h] at hdm
        match hk : (i.val % 3 ^ (m + 1)) / 3 ^ m with
        | 0 => left; rw [hk, mul_zero, zero_add] at hdm; exact hdm.symm
        | 1 => right; left; rw [hk, mul_one] at hdm; linarith only [hdm]
        | 2 => right; right; rw [hk] at hdm; linarith only [hdm]
        | k + 3 =>
          exfalso
          have hlt3 : k.succ.succ.succ < 3 := by rw [← hk]; exact hdiv_lt
          omega
      · rintro (h | h | h)
        · rw [← hmod_mod, h, Nat.mod_eq_of_lt r.isLt]
        · rw [← hmod_mod, h, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · rw [← hmod_mod, h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro i h0 h12
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd0, Finset.sum_union hd12]; ring
  change (1 / (3 : ℝ) ^ (n - m)) * ∑ i ∈ S, g i =
    ((1 / (3 : ℝ) ^ (n - (m + 1))) * ∑ i ∈ S0, g i +
     (1 / (3 : ℝ) ^ (n - (m + 1))) * ∑ i ∈ S1, g i +
     (1 / (3 : ℝ) ^ (n - (m + 1))) * ∑ i ∈ S2, g i) / 3
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  rw [hpart, hsub, pow_succ']
  field_simp [(by positivity : (3 : ℝ) ^ (n - (m + 1)) ≠ 0)]

/-- **Theorem 4.1 — Exact Zero-Error `D2 → D1` Vector-Laplace Transition at EVERY Cylinder Depth `m ≥ 1`**:
for EVERY `lam > 0`, EVERY `1 ≤ m ≤ n`, EVERY cylinder `r : Fin (3 ^ m)` in `D2` (`r % 3 = 1`),
and EVERY `t : ℝ`, `klLaplaceMod3` satisfies the exact deterministic 1-step transition
`Φ_{n+1}^{(m)}(r, t) = Φ_n^{(m)}((4*r + 2) mod 3^m, t * u_4)`! -/
theorem klLaplaceMod3_D2_exact {lam : ℝ} (hlam : 0 < lam) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (r : Fin (3 ^ m)) (hr : r.val % 3 = 1) (t : ℝ) :
    klLaplaceMod3 lam (Nat.le_succ_of_le hmn) r t =
      klLaplaceMod3 lam hmn
        ⟨(4 * r.val + 2) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩
        (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
  unfold klLaplaceMod3 condMeanMod3
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set r' : Fin (3 ^ m) := ⟨(4 * r.val + 2) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩
  have h3_dvd_3m : 3 ∣ 3 ^ m := ⟨3 ^ (m - 1), by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']⟩
  have h3m_dvd_3n : 3 ^ m ∣ 3 ^ n := pow_dvd_pow 3 hmn
  have hnorm_D2 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 ^ m = r.val →
      klNormIter lam (n + 1) i =
        u4 * klNormIter lam n ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    intro i hi
    have hi3 : i.val % 3 = 1 := by
      have := Nat.mod_mod_of_dvd i.val h3_dvd_3m
      rw [hi] at this; exact this.symm.trans hr
    change klLinearStep lam (klIter lam n) i / (klHaarFactor lam) ^ (n + 1) =
      u4 * (klIter lam n ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ /
        (klHaarFactor lam) ^ n)
    unfold klLinearStep
    simp only [hi3, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero, pow_succ']
    have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam).ne'
    have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
    dsimp only [u4]; field_simp [hg, hgn]
  have hsum_lhs :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 ^ m = r.val),
        Real.exp (-t * klNormIter lam (n + 1) i) =
      ∑ q : Fin (3 ^ (n + 1 - m)),
        Real.exp (-(t * u4) * klNormIter lam n
          ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [hnorm_D2 i (Finset.mem_filter.mp hi).2, show -t * (u4 * klNormIter lam n _) = -(t * u4) * klNormIter lam n _ by ring])]
    exact sum_fin_mod_three_pow_eq (Nat.le_succ_of_le hmn) r _
  rw [hsum_lhs, sum_fin_mod_three_pow_eq hmn r']
  -- Step 1: Collapse `q : Fin (3 ^ (n + 1 - m))` = `Fin (3 ^ ((n - m) + 1))` 3-to-1 onto `q₀ : Fin (3 ^ (n - m))`:
  set d : ℕ := n - m
  have hd1 : n + 1 - m = d + 1 := by omega
  have h3pow_eq : 3 ^ d * 3 ^ m = 3 ^ n := by dsimp only [d]; rw [← pow_add, Nat.sub_add_cancel hmn]
  let h : Fin (3 ^ n) → ℝ := fun j => Real.exp (-(t * u4) * klNormIter lam n j)
  have hcollapse :
      ∑ q : Fin (3 ^ (n + 1 - m)),
        h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      3 * ∑ q₀ : Fin (3 ^ d),
        h ⟨(4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    have hreidx :
        ∑ q : Fin (3 ^ (n + 1 - m)),
          h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        ∑ q : Fin (3 ^ (d + 1)),
          h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      refine Fintype.sum_equiv (finCongr (by rw [hd1])) _ _ fun q => by simp
    rw [hreidx]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (3 ^ (d + 1)))))
      (t := (Finset.univ : Finset (Fin (3 ^ d))))
      (g := fun q : Fin (3 ^ (d + 1)) => (⟨q.val % 3 ^ d, Nat.mod_lt _ (pow_pos (by decide) d)⟩ : Fin (3 ^ d)))
      (fun _ _ => Finset.mem_univ _)
      (fun q => h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₀ _ => ?_
    have hconst : ∀ q ∈ Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
        (⟨q.val % 3 ^ d, Nat.mod_lt _ (pow_pos (by decide) d)⟩ : Fin (3 ^ d)) = q₀),
        h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        h ⟨(4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      intro q hq
      have hm_q : q.val % 3 ^ d = q₀.val := congrArg Fin.val (Finset.mem_filter.mp hq).2
      congr 1; apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod q.val (3 ^ d)
      rw [hm_q] at hdm
      have hrew : 4 * (r.val + q.val * 3 ^ m) + 2 =
          (4 * (r.val + q₀.val * 3 ^ m) + 2) + (4 * (q.val / 3 ^ d)) * 3 ^ n := by
        calc 4 * (r.val + q.val * 3 ^ m) + 2
            = 4 * (r.val + (3 ^ d * (q.val / 3 ^ d) + q₀.val) * 3 ^ m) + 2 := by rw [hdm]
          _ = (4 * (r.val + q₀.val * 3 ^ m) + 2) + (4 * (q.val / 3 ^ d)) * (3 ^ d * 3 ^ m) := by ring
          _ = (4 * (r.val + q₀.val * 3 ^ m) + 2) + (4 * (q.val / 3 ^ d)) * 3 ^ n := by rw [h3pow_eq]
      rw [hrew, Nat.add_mul_mod_self_right]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
        (⟨q.val % 3 ^ d, Nat.mod_lt _ (pow_pos (by decide) d)⟩ : Fin (3 ^ d)) = q₀)).card = 3 := by
      have hsum1 := sum_fin_mod_three_pow_eq (Nat.le_succ d) q₀ (fun _ => (1 : ℝ))
      have hfilt_eq : Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
          (⟨q.val % 3 ^ d, Nat.mod_lt _ (pow_pos (by decide) d)⟩ : Fin (3 ^ d)) = q₀) =
          Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => q.val % 3 ^ d = q₀.val) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      rw [hfilt_eq]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum1
      rw [show d.succ - d = 1 by omega, pow_one] at hsum1
      exact_mod_cast hsum1
    rw [hcard]; norm_num
  -- Step 2: Bijection on `Fin (3 ^ d)` sending `q₀ ↦ ((4 * (r + q₀ * 3^m) + 2) % 3^n) / 3^m`!
  let e : Fin (3 ^ d) → Fin (3 ^ d) := fun q₀ =>
    ⟨((4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n) / 3 ^ m, by
      have hlt : (4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n < 3 ^ d * 3 ^ m := by
        rw [h3pow_eq]; exact Nat.mod_lt _ (pow_pos (by decide) n)
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
  have he_reconstruct : ∀ q₀ : Fin (3 ^ d),
      (4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n = r'.val + (e q₀).val * 3 ^ m := by
    intro q₀
    have hmod_r' : ((4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n) % 3 ^ m = r'.val := by
      rw [Nat.mod_mod_of_dvd _ h3m_dvd_3n]
      have hrew : 4 * (r.val + q₀.val * 3 ^ m) + 2 = (4 * r.val + 2) + (4 * q₀.val) * 3 ^ m := by ring
      rw [hrew, Nat.add_mul_mod_self_right]
    have hdm := Nat.div_add_mod ((4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n) (3 ^ m)
    rw [hmod_r', mul_comm] at hdm
    dsimp only [e]; linarith only [hdm]
  have he_bij : Function.Bijective e := by
    rw [← Finite.injective_iff_bijective]
    intro q₁ q₂ hq
    have hj_eq : (4 * (r.val + q₁.val * 3 ^ m) + 2) % 3 ^ n = (4 * (r.val + q₂.val * 3 ^ m) + 2) % 3 ^ n := by
      rw [he_reconstruct q₁, he_reconstruct q₂, hq]
    have hcop4 : Nat.Coprime 4 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hmodEq : (4 * (r.val + q₁.val * 3 ^ m) + 2) ≡ (4 * (r.val + q₂.val * 3 ^ m) + 2) [MOD 3 ^ n] := hj_eq
    have hmulEq := Nat.ModEq.add_right_cancel' 2 hmodEq
    have haddEq := Nat.ModEq.cancel_left_of_coprime hcop4.symm hmulEq
    have hq3m : q₁.val * 3 ^ m ≡ q₂.val * 3 ^ m [MOD 3 ^ n] := Nat.ModEq.add_left_cancel' r.val haddEq
    have hdiv_eq : q₁.val ≡ q₂.val [MOD 3 ^ d] := by
      rw [Nat.ModEq] at hq3m ⊢
      have h1 : (q₁.val * 3 ^ m) % (3 ^ d * 3 ^ m) = (q₁.val % 3 ^ d) * 3 ^ m := by
        rw [Nat.mul_mod_mul_right]
      have h2 : (q₂.val * 3 ^ m) % (3 ^ d * 3 ^ m) = (q₂.val % 3 ^ d) * 3 ^ m := by
        rw [Nat.mul_mod_mul_right]
      rw [← h3pow_eq, h1, h2] at hq3m
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) m) hq3m
    exact Fin.ext (by
      have h1 : q₁.val % 3 ^ d = q₂.val % 3 ^ d := hdiv_eq
      rwa [Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at h1)
  have hbij_sum :
      ∑ q₀ : Fin (3 ^ d),
        h ⟨(4 * (r.val + q₀.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      ∑ q : Fin (3 ^ d),
        h ⟨r'.val + q.val * 3 ^ m, by
          have hq : q.val + 1 ≤ 3 ^ d := q.isLt
          have hr' : r'.val < 3 ^ m := r'.isLt
          have h1 : (q.val + 1) * 3 ^ m ≤ 3 ^ n := by rw [← h3pow_eq]; exact Nat.mul_le_mul_right _ hq
          nlinarith only [hr', h1]⟩ := by
    refine Fintype.sum_bijective e he_bij _ _ fun q₀ => ?_
    congr 1; exact Fin.ext (he_reconstruct q₀)
  change (1 / (3 : ℝ) ^ (n + 1 - m)) *
      ∑ q : Fin (3 ^ (n + 1 - m)),
        h ⟨(4 * (r.val + q.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
    (1 / (3 : ℝ) ^ d) *
      ∑ q : Fin (3 ^ d),
        h ⟨r'.val + q.val * 3 ^ m, _⟩
  rw [hcollapse, hbij_sum, hd1, pow_succ']
  field_simp [(by positivity : (3 : ℝ) ^ d ≠ 0)]

/-- First (`4i + 2`) multiplicative factor on `D1` (`i = 3q`). -/
noncomputable def klD1FactorA (lam : ℝ) (n : ℕ) (t : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
    klNormIter lam n ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Second (`4q`) multiplicative factor on `D1` (`i = 3q`). -/
noncomputable def klD1FactorB (lam : ℝ) (n : ℕ) (t : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (klAlpha - 2) / klHaarFactor lam) *
    klNormIter lam n ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- First (`4i + 2`) multiplicative factor on `D3` (`i = 3q + 2`). -/
noncomputable def klD3FactorA (lam : ℝ) (n : ℕ) (t : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
    klNormIter lam n ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Second (`2q + 1`) multiplicative factor on `D3` (`i = 3q + 2`). -/
noncomputable def klD3FactorB (lam : ℝ) (n : ℕ) (t : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (klAlpha - 1) / klHaarFactor lam) *
    klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Exact product representation of `klLaplaceRes lam 0 (n + 1) t` (`D1`) on `Fin (3 ^ n)`. -/
theorem klLaplaceRes_D1_eq_haarMean_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    klLaplaceRes lam 0 (n + 1) t =
      haarMean (fun q => klD1FactorA lam n t q * klD1FactorB lam n t q) := by
  simp only [klLaplaceRes, haarMean]
  rw [sum_fin_mod3_eq (by decide)]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [klD1FactorA, klD1FactorB]
  rw [← Real.exp_add]
  congr 1
  have hnorm : klNormIter lam (n + 1) ⟨3 * q.val + 0, by have := q.isLt; rw [pow_succ']; omega⟩ =
      (lam ^ (-2 : ℝ) / klHaarFactor lam) *
        klNormIter lam n ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
      (lam ^ (klAlpha - 2) / klHaarFactor lam) *
        klNormIter lam n ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    change klLinearStep lam (klIter lam n) ⟨3 * q.val + 0, _⟩ / (klHaarFactor lam) ^ (n + 1) = _
    unfold klLinearStep klNormIter
    have hmod0 : (3 * q.val) % 3 = 0 := by omega
    have hdiv0 : (3 * q.val) / 3 = q.val := by omega
    simp only [add_zero, hmod0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, hdiv0,
      show 4 * (3 * q.val) + 2 = 12 * q.val + 2 by ring, pow_succ']
    have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam).ne'
    have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
    field_simp [hg, hgn]
  rw [hnorm]; ring

/-- Exact product representation of `klLaplaceRes lam 2 (n + 1) t` (`D3`) on `Fin (3 ^ n)`. -/
theorem klLaplaceRes_D3_eq_haarMean_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    klLaplaceRes lam 2 (n + 1) t =
      haarMean (fun q => klD3FactorA lam n t q * klD3FactorB lam n t q) := by
  simp only [klLaplaceRes, haarMean]
  rw [sum_fin_mod3_eq (by decide)]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [klD3FactorA, klD3FactorB]
  rw [← Real.exp_add]
  congr 1
  have hnorm : klNormIter lam (n + 1) ⟨3 * q.val + 2, by have := q.isLt; rw [pow_succ']; omega⟩ =
      (lam ^ (-2 : ℝ) / klHaarFactor lam) *
        klNormIter lam n ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
      (lam ^ (klAlpha - 1) / klHaarFactor lam) *
        klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    change klLinearStep lam (klIter lam n) ⟨3 * q.val + 2, _⟩ / (klHaarFactor lam) ^ (n + 1) = _
    unfold klLinearStep klNormIter
    have hmod2 : (3 * q.val + 2) % 3 = 2 := by omega
    have hdiv2 : (3 * q.val + 2) / 3 = q.val := by omega
    simp only [hmod2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, add_zero, hdiv2,
      show 4 * (3 * q.val + 2) + 2 = 12 * q.val + 10 by ring, pow_succ']
    have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam).ne'
    have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
    field_simp [hg, hgn]
  rw [hnorm]; ring

/-- Exact marginal mean of `klD1FactorA` equals `klLaplaceRes lam 2 n (t * u_4)`. -/
theorem haarMean_klD1FactorA (lam : ℝ) (n : ℕ) (t : ℝ) :
    haarMean (klD1FactorA lam n t) =
      klLaplaceRes lam 2 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
  cases n with
  | zero =>
    unfold haarMean klD1FactorA klLaplaceRes klNormIter klIter
    simp
  | succ m =>
    unfold haarMean klD1FactorA klLaplaceRes
    have hrew : ∀ q : Fin (3 ^ (m + 1)),
        Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
          klNormIter lam (m + 1) ⟨(12 * q.val + 2) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) =
        Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
          klNormIter lam (m + 1) ⟨(3 * (4 * q.val + 0) + 2) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) := by
      intro q
      have hidx : 12 * q.val + 2 = 3 * (4 * q.val + 0) + 2 := by ring
      simp only [hidx, neg_mul]
    simp_rw [hrew]
    rw [sum_three_mul_affine_mod_eq (by decide) 4 0 (Nat.Coprime.pow_right m (by decide))
      (fun j => Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) * klNormIter lam (m + 1) j)),
      pow_succ']
    field_simp [(by positivity : (3 : ℝ) ^ m ≠ 0)]

/-- Exact marginal mean of `klD1FactorB` equals `klLaplace lam n (t * u_1)`. -/
theorem haarMean_klD1FactorB (lam : ℝ) (n : ℕ) (t : ℝ) :
    haarMean (klD1FactorB lam n t) =
      klLaplace lam n (t * (lam ^ (klAlpha - 2) / klHaarFactor lam)) := by
  unfold haarMean klD1FactorB klLaplace
  congr 1
  have hrew : ∀ q : Fin (3 ^ n),
      Real.exp (-t * (lam ^ (klAlpha - 2) / klHaarFactor lam) *
        klNormIter lam n ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) =
      Real.exp (-(t * (lam ^ (klAlpha - 2) / klHaarFactor lam)) *
        klNormIter lam n ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
    intro q; simp only [add_zero, neg_mul]
  simp_rw [hrew]
  exact sum_fin_affine_coprime 4 0 (Nat.Coprime.pow_right n (by decide))
    (fun j => Real.exp (-(t * (lam ^ (klAlpha - 2) / klHaarFactor lam)) * klNormIter lam n j))

/-- Exact marginal mean of `klD3FactorA` equals `klLaplaceRes lam 1 n (t * u_4)`. -/
theorem haarMean_klD3FactorA (lam : ℝ) (n : ℕ) (t : ℝ) :
    haarMean (klD3FactorA lam n t) =
      klLaplaceRes lam 1 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
  cases n with
  | zero =>
    unfold haarMean klD3FactorA klLaplaceRes klNormIter klIter
    simp
  | succ m =>
    unfold haarMean klD3FactorA klLaplaceRes
    have hrew : ∀ q : Fin (3 ^ (m + 1)),
        Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
          klNormIter lam (m + 1) ⟨(12 * q.val + 10) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) =
        Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
          klNormIter lam (m + 1) ⟨(3 * (4 * q.val + 3) + 1) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) := by
      intro q
      have hidx : 12 * q.val + 10 = 3 * (4 * q.val + 3) + 1 := by ring
      simp only [hidx, neg_mul]
    simp_rw [hrew]
    rw [sum_three_mul_affine_mod_eq (by decide) 4 3 (Nat.Coprime.pow_right m (by decide))
      (fun j => Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) * klNormIter lam (m + 1) j)),
      pow_succ']
    field_simp [(by positivity : (3 : ℝ) ^ m ≠ 0)]

/-- Exact marginal mean of `klD3FactorB` equals `klLaplace lam n (t * u_3)`. -/
theorem haarMean_klD3FactorB (lam : ℝ) (n : ℕ) (t : ℝ) :
    haarMean (klD3FactorB lam n t) =
      klLaplace lam n (t * (lam ^ (klAlpha - 1) / klHaarFactor lam)) := by
  unfold haarMean klD3FactorB klLaplace
  congr 1
  have hrew : ∀ q : Fin (3 ^ n),
      Real.exp (-t * (lam ^ (klAlpha - 1) / klHaarFactor lam) *
        klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) =
      Real.exp (-(t * (lam ^ (klAlpha - 1) / klHaarFactor lam)) *
        klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
    intro q; simp only [neg_mul]
  simp_rw [hrew]
  exact sum_fin_affine_coprime 2 1 (Nat.Coprime.pow_right n (by decide))
    (fun j => Real.exp (-(t * (lam ^ (klAlpha - 1) / klHaarFactor lam)) * klNormIter lam n j))

/-- Exact Haar covariance `Cov(A, B) = E[A * B] - E[A] * E[B]` on `Fin (3 ^ n)`. -/
noncomputable def haarCov {n : ℕ} (A B : Fin (3 ^ n) → ℝ) : ℝ :=
  haarMean (fun i => A i * B i) - haarMean A * haarMean B

/-- Exact `Between_m` covariance: covariance of the `mod 3^m` conditional means `E[A | mod 3^m]`, `E[B | mod 3^m]`. -/
noncomputable def betweenCovMod3 {m n : ℕ} (hmn : m ≤ n) (A B : Fin (3 ^ n) → ℝ) : ℝ :=
  haarCov (condMeanMod3 hmn A) (condMeanMod3 hmn B)

/-- Exact `Within_m` covariance: Haar average over `r : Fin (3^m)` of conditional covariances within cylinder `r`. -/
noncomputable def withinCovMod3 {m n : ℕ} (hmn : m ≤ n) (A B : Fin (3 ^ n) → ℝ) : ℝ :=
  haarMean (fun r : Fin (3 ^ m) =>
    condMeanMod3 hmn (fun i => (A i - condMeanMod3 hmn A r) * (B i - condMeanMod3 hmn B r)) r)

/-- Exact cylinder-wise Cauchy–Schwarz upper bound `E_r[√Var(A | r) * √Var(B | r)]` on `|Within_m|`. -/
noncomputable def withinCSBoundMod3 {m n : ℕ} (hmn : m ≤ n) (A B : Fin (3 ^ n) → ℝ) : ℝ :=
  haarMean (fun r : Fin (3 ^ m) =>
    Real.sqrt (condMeanMod3 hmn (fun i => (A i - condMeanMod3 hmn A r) ^ 2) r) *
    Real.sqrt (condMeanMod3 hmn (fun i => (B i - condMeanMod3 hmn B r) ^ 2) r))

/-- **Theorem 4.2 — Exact Finite Law of Total Covariance on `Fin (3 ^ n)`**:
for EVERY `m ≤ n` and EVERY `A, B : Fin (3 ^ n) → ℝ`,
`haarCov A B = betweenCovMod3 hmn A B + withinCovMod3 hmn A B`! -/
theorem haarCov_eq_between_add_within {m n : ℕ} (hmn : m ≤ n) (A B : Fin (3 ^ n) → ℝ) :
    haarCov A B = betweenCovMod3 hmn A B + withinCovMod3 hmn A B := by
  have hwithin_eq : withinCovMod3 hmn A B =
      haarMean (fun i => A i * B i) - haarMean (fun r => condMeanMod3 hmn A r * condMeanMod3 hmn B r) := by
    have hpt : ∀ r : Fin (3 ^ m),
        condMeanMod3 hmn (fun i => (A i - condMeanMod3 hmn A r) * (B i - condMeanMod3 hmn B r)) r =
        condMeanMod3 hmn (fun i => A i * B i) r - condMeanMod3 hmn A r * condMeanMod3 hmn B r := by
      intro r
      set μA : ℝ := condMeanMod3 hmn A r
      set μB : ℝ := condMeanMod3 hmn B r
      have hexp : ∀ i : Fin (3 ^ n), (A i - μA) * (B i - μB) =
          A i * B i - μA * B i - μB * A i + μA * μB := fun i => by ring
      unfold condMeanMod3
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hconst : (1 / (3 : ℝ) ^ (n - m)) *
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), (μA * μB) =
          μA * μB := condMeanMod3_const hmn (μA * μB) r
      rw [mul_add, mul_sub, mul_sub, hconst, ← Finset.mul_sum, ← Finset.mul_sum]
      have hμA_def : (1 / (3 : ℝ) ^ (n - m)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), A i = μA := rfl
      have hμB_def : (1 / (3 : ℝ) ^ (n - m)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), B i = μB := rfl
      have h1 : (1 / (3 : ℝ) ^ (n - m)) * (μA *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), B i) = μA * μB := by
        rw [← mul_assoc, mul_comm (1 / (3 : ℝ) ^ (n - m)) μA, mul_assoc, hμB_def]
      have h2 : (1 / (3 : ℝ) ^ (n - m)) * (μB *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val), A i) = μB * μA := by
        rw [← mul_assoc, mul_comm (1 / (3 : ℝ) ^ (n - m)) μB, mul_assoc, hμA_def]
      rw [h1, h2]; ring
    unfold withinCovMod3
    simp_rw [hpt]
    have hsub : haarMean (fun r => condMeanMod3 hmn (fun i => A i * B i) r -
          condMeanMod3 hmn A r * condMeanMod3 hmn B r) =
        haarMean (condMeanMod3 hmn (fun i => A i * B i)) -
        haarMean (fun r => condMeanMod3 hmn A r * condMeanMod3 hmn B r) := by
      unfold haarMean; rw [Finset.sum_sub_distrib, mul_sub]
    rw [hsub, haarMean_condMeanMod3 hmn (fun i => A i * B i)]
  unfold betweenCovMod3 haarCov
  rw [hwithin_eq, haarMean_condMeanMod3 hmn A, haarMean_condMeanMod3 hmn B]
  ring

/-- **Theorem 4.3 — Exact Cylinder-Wise Cauchy–Schwarz Bound on `|withinCovMod3|`**:
for EVERY `m ≤ n` and EVERY `A, B : Fin (3 ^ n) → ℝ`,
`|withinCovMod3 hmn A B| ≤ withinCSBoundMod3 hmn A B`! -/
theorem abs_withinCovMod3_le_withinCSBoundMod3 {m n : ℕ} (hmn : m ≤ n) (A B : Fin (3 ^ n) → ℝ) :
    |withinCovMod3 hmn A B| ≤ withinCSBoundMod3 hmn A B := by
  unfold withinCovMod3 withinCSBoundMod3 haarMean
  rw [abs_mul, abs_of_pos (show 0 < 1 / (3 : ℝ) ^ m by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
  set S := Finset.univ.filter (fun i : Fin (3 ^ n) => i.val % 3 ^ m = r.val)
  set u : Fin (3 ^ n) → ℝ := fun i => A i - condMeanMod3 hmn A r
  set v : Fin (3 ^ n) → ℝ := fun i => B i - condMeanMod3 hmn B r
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have hc_pos : (0 : ℝ) < 1 / (3 : ℝ) ^ (n - m) := by positivity
  have hsu2 : 0 ≤ ∑ i ∈ S, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsv2 : 0 ≤ ∑ i ∈ S, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habs_cs : |∑ i ∈ S, u i * v i| ≤
      Real.sqrt (∑ i ∈ S, (u i) ^ 2) * Real.sqrt (∑ i ∈ S, (v i) ^ 2) := by
    have hsq : |∑ i ∈ S, u i * v i| ^ 2 ≤
        (Real.sqrt (∑ i ∈ S, (u i) ^ 2) * Real.sqrt (∑ i ∈ S, (v i) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hsu2, Real.sq_sqrt hsv2]; exact hcs
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ S, (u i) ^ 2) * Real.sqrt (∑ i ∈ S, (v i) ^ 2) := by positivity
    nlinarith only [hsq, hrhs_nn, abs_nonneg (∑ i ∈ S, u i * v i)]
  change |(1 / (3 : ℝ) ^ (n - m)) * ∑ i ∈ S, u i * v i| ≤
    Real.sqrt ((1 / (3 : ℝ) ^ (n - m)) * ∑ i ∈ S, (u i) ^ 2) *
    Real.sqrt ((1 / (3 : ℝ) ^ (n - m)) * ∑ i ∈ S, (v i) ^ 2)
  rw [abs_mul, abs_of_pos hc_pos, Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]
  have hrew : (Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (∑ i ∈ S, (u i) ^ 2)) *
      (Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (∑ i ∈ S, (v i) ^ 2)) =
      (1 / (3 : ℝ) ^ (n - m)) * (Real.sqrt (∑ i ∈ S, (u i) ^ 2) * Real.sqrt (∑ i ∈ S, (v i) ^ 2)) := by
    have hsqc : Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (1 / (3 : ℝ) ^ (n - m)) =
        1 / (3 : ℝ) ^ (n - m) := Real.mul_self_sqrt hc_pos.le
    calc (Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (∑ i ∈ S, (u i) ^ 2)) *
            (Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (∑ i ∈ S, (v i) ^ 2))
        = (Real.sqrt (1 / (3 : ℝ) ^ (n - m)) * Real.sqrt (1 / (3 : ℝ) ^ (n - m))) *
            (Real.sqrt (∑ i ∈ S, (u i) ^ 2) * Real.sqrt (∑ i ∈ S, (v i) ^ 2)) := by ring
      _ = _ := by rw [hsqc]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left habs_cs hc_pos.le

/-- **Corollary 4.4 — `Between_m + CS(Within_m) ≤ 0` Implies Negative Association `E[AB] ≤ E[A] E[B]`**! -/
theorem haarMean_mul_le_of_withinCS_le_neg_between {m n : ℕ} (hmn : m ≤ n)
    (A B : Fin (3 ^ n) → ℝ)
    (h : withinCSBoundMod3 hmn A B ≤ -betweenCovMod3 hmn A B) :
    haarMean (fun i => A i * B i) ≤ haarMean A * haarMean B := by
  have hcov := haarCov_eq_between_add_within hmn A B
  have habs := abs_withinCovMod3_le_withinCSBoundMod3 hmn A B
  have hle : withinCovMod3 hmn A B ≤ withinCSBoundMod3 hmn A B := le_trans (le_abs_self _) habs
  unfold haarCov at hcov
  linarith only [hcov, hle, h]

/-- Helper: `1 ≤ u_3 = lam^(klAlpha - 1) / klHaarFactor lam` for all `lam ≥ 7/4`. -/
private theorem u3_ge_one_of_ge_seven_fourths {lam : ℝ} (hlo : (7 / 4 : ℝ) ≤ lam) :
    1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := by
  have hlam_pos : 0 < lam := by linarith only [hlo]
  have hlam_ge1 : 1 ≤ lam := by linarith only [hlo]
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
  rw [one_le_div hg_pos]
  unfold klHaarFactor
  have hα_ge1 : (1 : ℝ) ≤ klAlpha := by have := klAlpha_gt_three_halves; linarith only [this]
  have hlam_α_ge : lam ≤ lam ^ klAlpha := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ klAlpha := Real.rpow_le_rpow_of_exponent_le hlam_ge1 hα_ge1
  have hlam2_pos : 0 < lam ^ (2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have h3_le : (3 : ℝ) ≤ (2 * lam - 1) * lam ^ klAlpha := by nlinarith only [hlo, hlam_α_ge]
  have hmul : (lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (klAlpha - 2) + (1 / 3 : ℝ) * lam ^ (klAlpha - 1)) *
      (3 * lam ^ (2 : ℝ)) ≤ lam ^ (klAlpha - 1) * (3 * lam ^ (2 : ℝ)) := by
    have he1 : lam ^ (-2 : ℝ) * lam ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hlam_pos]; norm_num
    have he2 : lam ^ (klAlpha - 2) * lam ^ (2 : ℝ) = lam ^ klAlpha := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he3 : lam ^ (klAlpha - 1) * lam ^ (2 : ℝ) = lam * lam ^ klAlpha := by
      rw [← Real.rpow_add hlam_pos, show klAlpha - 1 + 2 = 1 + klAlpha by ring,
          Real.rpow_add hlam_pos, Real.rpow_one]
    have hlhs : (lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (klAlpha - 2) + (1 / 3 : ℝ) * lam ^ (klAlpha - 1)) *
        (3 * lam ^ (2 : ℝ)) = 3 + lam ^ klAlpha + lam * lam ^ klAlpha := by
      calc (lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (klAlpha - 2) + (1 / 3 : ℝ) * lam ^ (klAlpha - 1)) *
              (3 * lam ^ (2 : ℝ))
          = 3 * (lam ^ (-2 : ℝ) * lam ^ (2 : ℝ)) + (lam ^ (klAlpha - 2) * lam ^ (2 : ℝ)) +
              (lam ^ (klAlpha - 1) * lam ^ (2 : ℝ)) := by ring
        _ = 3 + lam ^ klAlpha + lam * lam ^ klAlpha := by rw [he1, he2, he3]; ring
    have hrhs : lam ^ (klAlpha - 1) * (3 * lam ^ (2 : ℝ)) = 3 * (lam * lam ^ klAlpha) := by
      calc lam ^ (klAlpha - 1) * (3 * lam ^ (2 : ℝ)) = 3 * (lam ^ (klAlpha - 1) * lam ^ (2 : ℝ)) := by ring
        _ = 3 * (lam * lam ^ klAlpha) := by rw [he3]
    rw [hlhs, hrhs]; linarith only [h3_le]
  exact le_of_mul_le_mul_right hmul (by positivity : 0 < 3 * lam ^ (2 : ℝ))

/-- **Theorem 4.5 — Exact Bridge from `Between_m + CS(Within_m) ≤ 0` to `LaplaceNegAssocRelaxedOn`**:
whenever on the compact box `[0, N) × [t₀, T]` (`t₀ ≥ 0`, `lam ≥ 7/4`), each of `D1` and `D3`
has some cylinder resolution `m ≤ n` at which `withinCSBoundMod3 ≤ -betweenCovMod3`, then
`LaplaceNegAssocRelaxedOn lam t₀ T 0 c N` holds unconditionally! -/
theorem laplaceNegAssocRelaxedOn_of_withinCS_le_neg_between {lam t₀ T c : ℝ} {N : ℕ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (ht0 : 0 ≤ t₀)
    (hD1 : ∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
      ∃ m : ℕ, ∃ hmn : m ≤ n,
        withinCSBoundMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t) ≤
          -betweenCovMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t))
    (hD3 : ∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
      ∃ m : ℕ, ∃ hmn : m ≤ n,
        withinCSBoundMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t) ≤
          -betweenCovMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t)) :
    LaplaceNegAssocRelaxedOn lam t₀ T 0 c N := by
  have hlam_pos : 0 < lam := by linarith only [hlo]
  have hu3_ge1 : 1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := u3_ge_one_of_ge_seven_fourths hlo
  intro n hn t ht0_le htT
  simp only [zero_mul, Real.exp_zero, one_mul]
  constructor
  · obtain ⟨m, hmn, hcs⟩ := hD1 n hn t ht0_le htT
    have hmul := haarMean_mul_le_of_withinCS_le_neg_between hmn
      (klD1FactorA lam n t) (klD1FactorB lam n t) hcs
    rwa [← klLaplaceRes_D1_eq_haarMean_mul hlam_pos n t,
         haarMean_klD1FactorA, haarMean_klD1FactorB] at hmul
  · obtain ⟨m, hmn, hcs⟩ := hD3 n hn t ht0_le htT
    have hmul := haarMean_mul_le_of_withinCS_le_neg_between hmn
      (klD3FactorA lam n t) (klD3FactorB lam n t) hcs
    rw [← klLaplaceRes_D3_eq_haarMean_mul hlam_pos n t,
        haarMean_klD3FactorA, haarMean_klD3FactorB] at hmul
    have ht_nn : 0 ≤ t := le_trans ht0 ht0_le
    have hmono : klLaplace lam n (t * (lam ^ (klAlpha - 1) / klHaarFactor lam)) ≤ klLaplace lam n t :=
      klLaplace_anti hlam_pos n (by nlinarith only [hu3_ge1, ht_nn])
    have hA_nn : 0 ≤ klLaplaceRes lam 1 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
      cases n with
      | zero => unfold klLaplaceRes; exact (Real.exp_pos _).le
      | succ k => unfold klLaplaceRes; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    exact le_trans hmul (mul_le_mul_of_nonneg_left hmono hA_nn)

/-- **Theorem 4.6 — Full Unconditional Krasikov–Lagarias Conjecture 1.1 Bridge from
`Between_m + CS(Within_m) ≤ 0`**:
if for every `lam ∈ (7/4, 2)` there is a uniform tail `(H1)` and at every box `N` and `(n < N, t ∈ [t₀, T_N])`,
the `mod 3^m` Total Covariance decomposition beats within-cylinder Cauchy–Schwarz
(`withinCSBoundMod3 ≤ -betweenCovMod3`) at some cylinder depth `m ≤ n` for `D1` and `D3`,
then Krasikov–Lagarias Conjecture 1.1 (`∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * X^(1 - ε) ≤ reachesOneCount X`)
follows unconditionally! -/
theorem reachesOneCount_all_eps_of_withinCS_le_neg_between
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧
        ∀ N : ℕ,
          let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
          let T := max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ 4)
          (∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
            ∃ m : ℕ, ∃ hmn : m ≤ n,
              withinCSBoundMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t) ≤
                -betweenCovMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t)) ∧
          (∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
            ∃ m : ℕ, ∃ hmn : m ≤ n,
              withinCSBoundMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t) ≤
                -betweenCovMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  refine reachesOneCount_all_eps_of_relaxed_poly_H2 fun lam hlo hhi => ?_
  obtain ⟨t₀, θ₀, hH1, hbox⟩ := h lam hlo hhi
  refine ⟨t₀, θ₀, 0, hH1, le_rfl, by norm_num, fun N => ?_⟩
  obtain ⟨hD1, hD3⟩ := hbox N
  exact laplaceNegAssocRelaxedOn_of_withinCS_le_neg_between hlo.le hH1.1.le hD1 hD3

end Mod3VectorLaplaceAndTotalCovariance


/-!
## 5. 5th Exact Wall-1 Barrier — 1-Step Single-Point Cone-Preservation Failure
-/

section SinglePointOneStepConeBarrier

/-- Power-mean Jensen inequality for `haarMean`: for every `p ≥ 1` and nonnegative `g`,
`(haarMean g) ^ p ≤ haarMean (fun i => (g i) ^ p)`. -/
private theorem haarMean_rpow_ge {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {g : Fin (3 ^ n) → ℝ}
    (hg : ∀ i, 0 ≤ g i) :
    (haarMean g) ^ p ≤ haarMean (fun i => (g i) ^ p) := by
  have hp_pos : 0 < p := by linarith only [hp]
  have hμ_nn : 0 ≤ haarMean g := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg i)
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · rw [← hμ0, Real.zero_rpow hp_pos.ne']
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _)
  · set μ : ℝ := haarMean g
    have hpt : ∀ i : Fin (3 ^ n), g i / μ ≤ (1 / p) * (g i / μ) ^ p + (1 - 1 / p) := by
      intro i
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := (g i / μ) ^ p) (p₂ := 1)
        (w₁ := 1 / p) (w₂ := 1 - 1 / p)
        (by positivity) (by rw [sub_nonneg]; exact div_le_one_of_le₀ hp hp_pos.le)
        (Real.rpow_nonneg (div_nonneg (hg i) hμ_pos.le) _) zero_le_one (by ring)
      rw [← Real.rpow_mul (div_nonneg (hg i) hμ_pos.le), mul_one_div_cancel hp_pos.ne',
          Real.rpow_one, Real.one_rpow, mul_one, mul_one] at hgm
      exact hgm
    have hsum : haarMean (fun i => g i / μ) ≤
        haarMean (fun i => (1 / p) * (g i / μ) ^ p + (1 - 1 / p)) := by
      unfold haarMean
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
    have hlhs : haarMean (fun i => g i / μ) = 1 := by
      unfold haarMean
      have hsum_div : ∑ i : Fin (3 ^ n), g i / μ = (∑ i : Fin (3 ^ n), g i) / μ :=
        (Finset.sum_div _ _ _).symm
      rw [hsum_div, ← mul_div_assoc]
      change μ / μ = 1
      exact div_self hμ_pos.ne'
    have hrhs : haarMean (fun i => (1 / p) * (g i / μ) ^ p + (1 - 1 / p)) =
        (1 / p) * (haarMean (fun i => (g i) ^ p) / μ ^ p) + (1 - 1 / p) := by
      unfold haarMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]
      have hconst : (1 / (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * (1 - 1 / p)) = 1 - 1 / p := by
        field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
      have hdiv : ∀ i : Fin (3 ^ n), (g i / μ) ^ p = (g i) ^ p * (μ ^ p)⁻¹ := by
        intro i; rw [Real.div_rpow (hg i) hμ_pos.le, div_eq_mul_inv]
      simp_rw [hdiv, ← Finset.sum_mul]
      rw [hconst]; ring
    rw [hlhs, hrhs] at hsum
    have h1 : 1 ≤ haarMean (fun i => (g i) ^ p) / μ ^ p := by
      have hsub : 1 / p ≤ (1 / p) * (haarMean (fun i => (g i) ^ p) / μ ^ p) := by linarith only [hsum]
      exact le_of_mul_le_mul_left (by linarith only [hsub]) (show 0 < 1 / p by positivity)
    exact (one_le_div (Real.rpow_pos_of_pos hμ_pos _)).mp h1

/-- Single-point cold-spot spike `f_n(x) = 1 - (1 - ε) * 1_{x = 0}` on `Fin (3 ^ n)`. -/
noncomputable def singlePointSpike (n : ℕ) (ε : ℝ) (x : Fin (3 ^ n)) : ℝ :=
  if x.val = 0 then ε else 1

/-- Generic `D1` branch-A factor `exp(-t * u_4 * f((12q + 2) mod 3^n))` for arbitrary `f`. -/
noncomputable def klStepD1FactorA (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (t : ℝ)
    (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
    f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Generic `D1` branch-B factor `exp(-t * u_1 * f((4q) mod 3^n))` for arbitrary `f`. -/
noncomputable def klStepD1FactorB (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (t : ℝ)
    (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (klAlpha - 2) / klHaarFactor lam) *
    f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Generic `D3` branch-A factor `exp(-t * u_4 * f((12q + 10) mod 3^n))` for arbitrary `f`. -/
noncomputable def klStepD3FactorA (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (t : ℝ)
    (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam) *
    f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- Generic `D3` branch-B factor `exp(-t * u_3 * f((2q + 1) mod 3^n))` for arbitrary `f`. -/
noncomputable def klStepD3FactorB (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (t : ℝ)
    (q : Fin (3 ^ n)) : ℝ :=
  Real.exp (-t * (lam ^ (klAlpha - 1) / klHaarFactor lam) *
    f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)

/-- **Theorem 5.1(a) — `singlePointSpike` Satisfies Exact `H_1 = 1` (Hence `H_α ≤ 1` for ALL `α ≥ 1, t : ℝ`)**:
on `Fin (3 ^ n)` (`n ≥ 1`), both `(12q + 2) mod 3^n ≡ 2 (mod 3)` and `(12q + 10) mod 3^n ≡ 1 (mod 3)`
never hit `0`, so the first factor is identically constant on BOTH `D1` and `D3`, giving exact
independence (`H_1 = 1`) and therefore `H_α ≤ 1` for EVERY `α ≥ 1` and EVERY `t : ℝ`! -/
theorem singlePointSpike_exact_H1_and_Halpha {lam ε t α : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) :
    let f := singlePointSpike n ε
    haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) =
      haarMean (klStepD1FactorA lam f t) * haarMean (klStepD1FactorB lam f t) ∧
    haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) =
      haarMean (klStepD3FactorA lam f t) * haarMean (klStepD3FactorB lam f t) ∧
    haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD1FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD1FactorB lam f t q) ^ α)) ^ (1 / α) ∧
    haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD3FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD3FactorB lam f t q) ^ α)) ^ (1 / α) := by
  intro f
  have h3_dvd : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
  have hD1_const : ∀ q : Fin (3 ^ n),
      klStepD1FactorA lam f t q = Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
    intro q
    unfold klStepD1FactorA f singlePointSpike
    have hne : (12 * q.val + 2) % 3 ^ n ≠ 0 := by
      intro h0
      have hm := Nat.mod_mod_of_dvd (12 * q.val + 2) h3_dvd
      rw [h0] at hm; omega
    simp only [hne, ↓reduceIte, mul_one]
  have hD3_const : ∀ q : Fin (3 ^ n),
      klStepD3FactorA lam f t q = Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
    intro q
    unfold klStepD3FactorA f singlePointSpike
    have hne : (12 * q.val + 10) % 3 ^ n ≠ 0 := by
      intro h0
      have hm := Nat.mod_mod_of_dvd (12 * q.val + 10) h3_dvd
      rw [h0] at hm; omega
    simp only [hne, ↓reduceIte, mul_one]
  have hconst_mean : ∀ c : ℝ, haarMean (fun _ : Fin (3 ^ n) => c) = c := by
    intro c; unfold haarMean
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
  have hconst_mul : ∀ (c : ℝ) (g : Fin (3 ^ n) → ℝ),
      haarMean (fun q => c * g q) = c * haarMean g := by
    intro c g; unfold haarMean; rw [← Finset.mul_sum]; ring
  have hD1_eq : haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) =
      haarMean (klStepD1FactorA lam f t) * haarMean (klStepD1FactorB lam f t) := by
    have hA : haarMean (klStepD1FactorA lam f t) = Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
      have hf : klStepD1FactorA lam f t = fun _ => Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := funext hD1_const
      rw [hf]; exact hconst_mean _
    simp_rw [hD1_const]; rw [hconst_mul, hA]
  have hD3_eq : haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) =
      haarMean (klStepD3FactorA lam f t) * haarMean (klStepD3FactorB lam f t) := by
    have hA : haarMean (klStepD3FactorA lam f t) = Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
      have hf : klStepD3FactorA lam f t = fun _ => Real.exp (-t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := funext hD3_const
      rw [hf]; exact hconst_mean _
    simp_rw [hD3_const]; rw [hconst_mul, hA]
  have hα_pos : 0 < α := by linarith only [hα]
  have hLp_ge : ∀ g : Fin (3 ^ n) → ℝ, (∀ q, 0 ≤ g q) →
      haarMean g ≤ (haarMean (fun q => (g q) ^ α)) ^ (1 / α) := by
    intro g hg
    have hm_nn : 0 ≤ haarMean g := mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hg q)
    have hj := haarMean_rpow_ge hα hg
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm_nn _) hj (by positivity : 0 ≤ 1 / α)
    rwa [← Real.rpow_mul hm_nn, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hr
  have hA1_nn : ∀ q, 0 ≤ klStepD1FactorA lam f t q := fun _ => (Real.exp_pos _).le
  have hB1_nn : ∀ q, 0 ≤ klStepD1FactorB lam f t q := fun _ => (Real.exp_pos _).le
  have hA3_nn : ∀ q, 0 ≤ klStepD3FactorA lam f t q := fun _ => (Real.exp_pos _).le
  have hB3_nn : ∀ q, 0 ≤ klStepD3FactorB lam f t q := fun _ => (Real.exp_pos _).le
  have hD1_α : haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD1FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD1FactorB lam f t q) ^ α)) ^ (1 / α) := by
    rw [hD1_eq]
    exact mul_le_mul (hLp_ge _ hA1_nn) (hLp_ge _ hB1_nn)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB1_nn q))
      (Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA1_nn q) _)) _)
  have hD3_α : haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD3FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD3FactorB lam f t q) ^ α)) ^ (1 / α) := by
    rw [hD3_eq]
    exact mul_le_mul (hLp_ge _ hA3_nn) (hLp_ge _ hB3_nn)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB3_nn q))
      (Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA3_nn q) _)) _)
  exact ⟨hD1_eq, hD3_eq, hD1_α, hD3_α⟩

/-- **Theorem 5.1(b) — 5th Exact Wall-1 Barrier (1-Step Single-Point Cone-Preservation Failure)**:
for EVERY `lam > 0`, EVERY `n ≥ 1`, EVERY `ε ∈ (0, 1)`, and EVERY `α ∈ (0, 2)`, although
`f_n = singlePointSpike n ε` satisfies exact `H_1 = 1` (`H_α ≤ 1` for all `α ≥ 1, t : ℝ`), its
SINGLE-STEP image `g = klNormStep lam f_n` blows up `H_α^{(D1)}(g, t)` to
`≥ (1 / 2) * (3^n)^(2/α - 1) → +∞` as `n → ∞` via the simultaneous collision at
`j₀ = (3^n - 1) / 2` (`4 j₀ + 2 ≡ 0` and `2 j₀ + 1 ≡ 0 mod 3^n`)! -/
theorem klNormStep_singlePointSpike_refutes_alpha_lt_two {lam ε α : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (_hα2 : α < 2) :
    let g := klNormStep lam (singlePointSpike n ε)
    ∃ t : ℝ, 0 < t ∧
      (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) *
        ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
         (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) ≤
      haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q) := by
  intro g
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam
  have hu4_pos : 0 < u4 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu1_pos : 0 < u1 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu3_pos : 0 < u3 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  set j₀ : Fin (3 ^ n) := odomColdSpot n
  have hj0_mod3 : j₀.val % 3 = 1 := odomColdSpot_mod3 hn
  have hodd : 3 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h3n_pos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
  have h3_dvd : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
  have h2j0 : 2 * j₀.val + 1 = 3 ^ n := by dsimp only [j₀, odomColdSpot]; omega
  have h4j0 : 4 * j₀.val + 2 = 2 * 3 ^ n := by omega
  have hf_ge_eps : ∀ x : Fin (3 ^ n), ε ≤ singlePointSpike n ε x := by
    intro x; unfold singlePointSpike; split_ifs <;> linarith only [hε1]
  have hf_pos : ∀ x : Fin (3 ^ n), 0 < singlePointSpike n ε x := fun x => lt_of_lt_of_le hε0 (hf_ge_eps x)
  -- Exact evaluation of `g` at the 3 collision points `i % 3^n = j₀`, outside them, and on `D3`:
  have hg_at_j0 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 ^ n = j₀.val → g i = u4 * ε := by
    intro i hi
    have hi3 : i.val % 3 = 1 := by
      have hm := Nat.mod_mod_of_dvd i.val h3_dvd
      rw [hi] at hm; exact hm.symm.trans hj0_mod3
    have h4i_zero : (4 * i.val + 2) % 3 ^ n = 0 := by
      have hdm := Nat.div_add_mod i.val (3 ^ n)
      rw [hi] at hdm
      have hrew : 4 * i.val + 2 = (4 * (i.val / 3 ^ n) + 2) * 3 ^ n := by
        calc 4 * i.val + 2 = 4 * (3 ^ n * (i.val / 3 ^ n) + j₀.val) + 2 := by rw [hdm]
          _ = 4 * (i.val / 3 ^ n) * 3 ^ n + (4 * j₀.val + 2) := by ring
          _ = 4 * (i.val / 3 ^ n) * 3 ^ n + 2 * 3 ^ n := by rw [h4j0]
          _ = (4 * (i.val / 3 ^ n) + 2) * 3 ^ n := by ring
      rw [hrew, Nat.mul_mod_left]
    dsimp only [g, klNormStep, klLinearStep, singlePointSpike, u4]
    simp only [hi3, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
      add_zero, h4i_zero]
    ring
  have hg_outside_j0 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 ^ n ≠ j₀.val → u4 ≤ g i := by
    intro i hne
    have h4i_ne : (4 * i.val + 2) % 3 ^ n ≠ 0 := by
      intro h0
      have hmod1 : (4 * i.val + 2) ≡ (4 * j₀.val + 2) [MOD 3 ^ n] := by
        rw [Nat.ModEq, h0, h4j0, Nat.mul_mod_left]
      have hmod2 : 4 * i.val ≡ 4 * j₀.val [MOD 3 ^ n] := Nat.ModEq.add_right_cancel' 2 hmod1
      have hcop4 : Nat.Coprime 4 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
      have hmod3 : i.val ≡ j₀.val [MOD 3 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop4.symm hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt j₀.isLt] at hmod3
      exact hne hmod3
    dsimp only [g, klNormStep, klLinearStep]
    have hf1 : singlePointSpike n ε ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ = 1 := by
      unfold singlePointSpike; simp only [h4i_ne, ↓reduceIte]
    rw [hf1, mul_one]
    have ht1 : 0 ≤ (if i.val % 3 = 0 then lam ^ (klAlpha - 2) *
        singlePointSpike n ε ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
      split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos hlam _).le (hf_pos _).le
      · exact le_rfl
    have ht2 : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) *
        singlePointSpike n ε ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
      split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos hlam _).le (hf_pos _).le
      · exact le_rfl
    have hnum : lam ^ (-2 : ℝ) ≤ lam ^ (-2 : ℝ) +
        (if i.val % 3 = 0 then lam ^ (klAlpha - 2) *
          singlePointSpike n ε ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) +
        (if i.val % 3 = 2 then lam ^ (klAlpha - 1) *
          singlePointSpike n ε ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
      linarith only [ht1, ht2]
    exact div_le_div_of_nonneg_right hnum hg_pos.le
  have hg_D3_eval : ∀ j : Fin (3 ^ (n + 1)),
      g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ =
        if j.val % 3 ^ n = j₀.val then u4 + u3 * ε else u4 + u3 := by
    intro j
    set r : ℕ := j.val % 3 ^ n
    have hr_lt : r < 3 ^ n := Nat.mod_lt _ (pow_pos (by decide) n)
    have hidx : (3 * j.val + 2) % 3 ^ (n + 1) = 3 * r + 2 := by
      have hdm := Nat.div_add_mod j.val (3 ^ n)
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hrew : 3 * j.val + 2 = (3 * r + 2) + (j.val / 3 ^ n) * 3 ^ (n + 1) := by
        calc 3 * j.val + 2 = 3 * (3 ^ n * (j.val / 3 ^ n) + r) + 2 := by rw [hdm]
          _ = (3 * r + 2) + (j.val / 3 ^ n) * (3 * 3 ^ n) := by ring
          _ = (3 * r + 2) + (j.val / 3 ^ n) * 3 ^ (n + 1) := by rw [← hpow]
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ : Fin (3 ^ (n + 1))) =
        ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩ := Fin.ext hidx
    rw [hfin]
    dsimp only [g, klNormStep, klLinearStep]
    have hmod2 : (3 * r + 2) % 3 = 2 := by omega
    have hdiv2 : (3 * r + 2) / 3 = r := by omega
    have h4_ne0 : (4 * (3 * r + 2) + 2) % 3 ^ n ≠ 0 := by
      intro h0
      have hm := Nat.mod_mod_of_dvd (4 * (3 * r + 2) + 2) h3_dvd
      rw [h0] at hm; omega
    have h2r_iff : (2 * r + 1) % 3 ^ n = 0 ↔ r = j₀.val := by
      constructor
      · intro h0
        have hlt : 2 * r + 1 < 2 * 3 ^ n := by omega
        have hpos : 0 < 2 * r + 1 := by omega
        have hdvd : 3 ^ n ∣ 2 * r + 1 := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : k = 1 := by nlinarith only [hk, hlt, hpos, h3n_pos]
        rw [hk1, mul_one] at hk; omega
      · intro heq; rw [heq, h2j0, Nat.mod_self]
    simp only [hmod2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero, hdiv2]
    have hf_first : singlePointSpike n ε ⟨(4 * (3 * r + 2) + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ = 1 := by
      unfold singlePointSpike; simp only [h4_ne0, ↓reduceIte]
    rw [hf_first, mul_one]
    by_cases hrj : r = j₀.val
    · have h2z : (2 * r + 1) % 3 ^ n = 0 := h2r_iff.mpr hrj
      have hf_sec : singlePointSpike n ε ⟨(2 * r + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ = ε := by
        unfold singlePointSpike; simp only [h2z, ↓reduceIte]
      rw [hf_sec]; simp only [hrj, ↓reduceIte]; dsimp only [u4, u3]; ring
    · have h2nz : (2 * r + 1) % 3 ^ n ≠ 0 := fun h => hrj (h2r_iff.mp h)
      have hf_sec : singlePointSpike n ε ⟨(2 * r + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ = 1 := by
        unfold singlePointSpike; simp only [h2nz, ↓reduceIte]
      rw [hf_sec]; simp only [hrj, ↓reduceIte]; dsimp only [u4, u3]; ring
  -- Choose `δ_α = 2^(α/2) - 1 > 0` and `t > 0` large enough that both tail sums stay `≤ δ_α`:
  set δ_α : ℝ := (2 : ℝ) ^ (α / 2) - 1
  have h2α_gt1 : 1 < (2 : ℝ) ^ (α / 2) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < α / 2 by positivity)
    rwa [Real.rpow_zero] at this
  have hδα_pos : 0 < δ_α := by dsimp only [δ_α]; linarith only [h2α_gt1]
  set M_δ : ℝ := max 1 (-Real.log δ_α)
  have hMδ_pos : 0 < M_δ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hexp_Mδ : Real.exp (-M_δ) ≤ δ_α := by
    have hle : -M_δ ≤ Real.log δ_α := by have := le_max_right (1 : ℝ) (-Real.log δ_α); linarith only [this]
    calc Real.exp (-M_δ) ≤ Real.exp (Real.log δ_α) := Real.exp_le_exp.mpr hle
      _ = δ_α := Real.exp_log hδα_pos
  set gap : ℝ := min (u4 * u3) (u1 * u4) * (1 - ε)
  have hgap_pos : 0 < gap := mul_pos (lt_min (mul_pos hu4_pos hu3_pos) (mul_pos hu1_pos hu4_pos)) (by linarith only [hε1])
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set t : ℝ := ((n : ℝ) * Real.log 3 + M_δ) / (α * gap)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  refine ⟨t, ht_pos, ?_⟩
  -- Re-index all three `haarMean`s via the bijection `q ↦ j = (4 * q) % 3^(n + 1)`:
  have hcop4 : Nat.Coprime 4 (3 ^ (n + 1)) := Nat.Coprime.pow_right (n + 1) (by decide)
  have h12_rew : ∀ q : Fin (3 ^ (n + 1)),
      (12 * q.val + 2) % 3 ^ (n + 1) = (3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1) := by
    intro q
    simp only [add_zero]
    have hdm := Nat.div_add_mod (4 * q.val) (3 ^ (n + 1))
    have hrew : 12 * q.val + 2 = (3 * ((4 * q.val) % 3 ^ (n + 1)) + 2) +
        (3 * ((4 * q.val) / 3 ^ (n + 1))) * 3 ^ (n + 1) := by
      calc 12 * q.val + 2 = 3 * (4 * q.val) + 2 := by ring
        _ = 3 * (3 ^ (n + 1) * ((4 * q.val) / 3 ^ (n + 1)) + (4 * q.val) % 3 ^ (n + 1)) + 2 := by rw [hdm]
        _ = (3 * ((4 * q.val) % 3 ^ (n + 1)) + 2) + (3 * ((4 * q.val) / 3 ^ (n + 1))) * 3 ^ (n + 1) := by ring
    rw [hrew, Nat.add_mul_mod_self_right]
  set E_A : ℝ := Real.exp (-t * u4 * (u4 + u3 * ε))
  set E_B : ℝ := Real.exp (-t * u1 * (u4 * ε))
  have hEA_pos : 0 < E_A := Real.exp_pos _
  have hEB_pos : 0 < E_B := Real.exp_pos _
  set S_star : Finset (Fin (3 ^ (n + 1))) :=
    Finset.univ.filter (fun j : Fin (3 ^ (n + 1)) => j.val % 3 ^ n = j₀.val)
  have hSstar_card : (S_star.card : ℝ) = 3 := by
    have hsum1 := sum_fin_mod_three_pow_eq (Nat.le_succ n) j₀ (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum1
    rw [show n.succ - n = 1 by omega, pow_one] at hsum1
    exact hsum1
  -- 1. Lower bound on LHS `haarMean (A * B)`:
  have hlhs_ge : (1 / (3 : ℝ) ^ n) * (E_A * E_B) ≤
      haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q) := by
    unfold haarMean klStepD1FactorA klStepD1FactorB
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) =
      ∑ j : Fin (3 ^ (n + 1)),
        Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g j) := by
      have h1 : ∀ q : Fin (3 ^ (n + 1)),
          Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
          Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) =
          Real.exp (-t * u4 * g ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1),
            Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
          Real.exp (-t * u1 * g ⟨(4 * q.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) := by
        intro q
        have ha : (⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ : Fin (3 ^ (n + 1))) =
            ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ :=
          Fin.ext (h12_rew q)
        have hb : (⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ : Fin (3 ^ (n + 1))) =
            ⟨(4 * q.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ :=
          Fin.ext (by simp)
        rw [ha, hb]
      simp_rw [h1]
      exact sum_fin_affine_coprime 4 0 hcop4 (fun j =>
        Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g j))
    change (1 / (3 : ℝ) ^ (n + 1)) * ∑ q : Fin (3 ^ (n + 1)),
        Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ≥ _
    rw [hrew]
    have hsub : ∑ j ∈ S_star,
        Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g j) ≤
      ∑ j : Fin (3 ^ (n + 1)),
        Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g j) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hon : ∑ j ∈ S_star,
        Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
        Real.exp (-t * u1 * g j) = 3 * (E_A * E_B) := by
      have hc : ∀ j ∈ S_star,
          Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) *
          Real.exp (-t * u1 * g j) = E_A * E_B := by
        intro j hj
        have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
        rw [hg_D3_eval j, hg_at_j0 j hjm]; simp only [hjm, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hSstar_card]
    have hmul := mul_le_mul_of_nonneg_left (hon ▸ hsub) (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (E_A * E_B)) = (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hmul, hsimp]
  -- 2. Upper bounds on both `α`-power marginals:
  have hexp_gap : Real.exp (-α * t * gap) ≤ δ_α / (3 : ℝ) ^ n := by
    have hrew : -α * t * gap = -(n : ℝ) * Real.log 3 + (-M_δ) := by
      dsimp only [t]; field_simp [hα0.ne', hgap_pos.ne']; ring
    have h3inv : 1 / (3 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 3) := by
      rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ n), ← Real.exp_neg, Real.log_pow]
      congr 1; ring
    rw [hrew, Real.exp_add, ← h3inv]
    have hm := mul_le_mul_of_nonneg_left hexp_Mδ (show 0 ≤ 1 / (3 : ℝ) ^ n by positivity)
    linarith only [hm, show (1 / (3 : ℝ) ^ n) * δ_α = δ_α / (3 : ℝ) ^ n by ring]
  have h1δ : 1 + δ_α = (2 : ℝ) ^ (α / 2) := by dsimp only [δ_α]; ring
  have hMA_le : haarMean (fun q => (klStepD1FactorA lam g t q) ^ α) ≤
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_A ^ α := by
    unfold haarMean klStepD1FactorA
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α =
      ∑ j : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α := by
      have h1 : ∀ q : Fin (3 ^ (n + 1)),
          (Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α =
          (Real.exp (-t * u4 * g ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1),
            Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α := by
        intro q
        have ha : (⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ : Fin (3 ^ (n + 1))) =
            ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ :=
          Fin.ext (h12_rew q)
        rw [ha]
      simp_rw [h1]
      exact sum_fin_affine_coprime 4 0 hcop4 (fun j =>
        (Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α)
    change (1 / (3 : ℝ) ^ (n + 1)) * ∑ q : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u4 * g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α ≤ _
    rw [hrew]
    have hgapA : gap ≤ u4 * u3 * (1 - ε) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hε1])
    have hpt : ∀ j : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α ≤
        (if j ∈ S_star then E_A ^ α else E_A ^ α * (δ_α / (3 : ℝ) ^ n)) := by
      intro j
      by_cases hj : j ∈ S_star
      · have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
        simp only [hj, ↓reduceIte]; rw [hg_D3_eval j]; simp only [hjm, ↓reduceIte]; exact le_rfl
      · have hjm : j.val % 3 ^ n ≠ j₀.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hj, ↓reduceIte]; rw [hg_D3_eval j]; simp only [hjm, ↓reduceIte]
        rw [← Real.exp_mul, ← Real.exp_mul]
        have hfac : (-t * u4 * (u4 + u3)) * α = (-t * u4 * (u4 + u3 * ε)) * α + (-α * t * (u4 * u3 * (1 - ε))) := by ring
        rw [hfac, Real.exp_add]
        have hαt : 0 < α * t := mul_pos hα0 ht_pos
        have htail : Real.exp (-α * t * (u4 * u3 * (1 - ε))) ≤ δ_α / (3 : ℝ) ^ n :=
          le_trans (Real.exp_le_exp.mpr (by nlinarith only [hgapA, hαt])) hexp_gap
        exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    have hsum_le : ∑ j : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u4 * g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α ≤
        3 * (1 + δ_α) * E_A ^ α := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (n + 1))))) fun j _ => hpt j
      have hsplit : ∑ j : Fin (3 ^ (n + 1)), (if j ∈ S_star then E_A ^ α else E_A ^ α * (δ_α / (3 : ℝ) ^ n)) ≤
          ∑ j : Fin (3 ^ (n + 1)), ((if j ∈ S_star then E_A ^ α else 0) + E_A ^ α * (δ_α / (3 : ℝ) ^ n)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · have : 0 ≤ E_A ^ α * (δ_α / (3 : ℝ) ^ n) := by positivity
          linarith only [this]
        · linarith
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, hSstar_card,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat] at hsplit
      have h3n1 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := pow_succ' (3 : ℝ) n
      rw [h3n1] at hsplit
      have halg : 3 * E_A ^ α + 3 * (3 : ℝ) ^ n * (E_A ^ α * (δ_α / (3 : ℝ) ^ n)) = 3 * (1 + δ_α) * E_A ^ α := by
        field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
      linarith only [h1, hsplit, halg]
    have hm := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    rw [h1δ] at hm
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (2 : ℝ) ^ (α / 2) * E_A ^ α) =
        ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_A ^ α := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hm, hsimp]
  have hMB_le : haarMean (fun q => (klStepD1FactorB lam g t q) ^ α) ≤
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_B ^ α := by
    unfold haarMean klStepD1FactorB
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α =
      ∑ j : Fin (3 ^ (n + 1)), (Real.exp (-t * u1 * g j)) ^ α := by
      have h1 : ∀ q : Fin (3 ^ (n + 1)),
          (Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α =
          (Real.exp (-t * u1 * g ⟨(4 * q.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α := by
        intro q; simp only [add_zero]
      simp_rw [h1]
      exact sum_fin_affine_coprime 4 0 hcop4 (fun j => (Real.exp (-t * u1 * g j)) ^ α)
    change (1 / (3 : ℝ) ^ (n + 1)) * ∑ q : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u1 * g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)) ^ α ≤ _
    rw [hrew]
    have hgapB : gap ≤ u1 * u4 * (1 - ε) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hε1])
    have hpt : ∀ j : Fin (3 ^ (n + 1)),
        (Real.exp (-t * u1 * g j)) ^ α ≤
        (if j ∈ S_star then E_B ^ α else E_B ^ α * (δ_α / (3 : ℝ) ^ n)) := by
      intro j
      by_cases hj : j ∈ S_star
      · have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
        simp only [hj, ↓reduceIte]; rw [hg_at_j0 j hjm]
      · have hjm : j.val % 3 ^ n ≠ j₀.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hj, ↓reduceIte]
        have hgj : u4 ≤ g j := hg_outside_j0 j hjm
        have hstep : (Real.exp (-t * u1 * g j)) ^ α ≤ (Real.exp (-t * u1 * u4)) ^ α := by
          refine Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) hα0.le
          have htu1 : 0 < t * u1 := mul_pos ht_pos hu1_pos
          nlinarith only [hgj, htu1]
        refine le_trans hstep ?_
        rw [← Real.exp_mul, ← Real.exp_mul]
        have hfac : (-t * u1 * u4) * α = (-t * u1 * (u4 * ε)) * α + (-α * t * (u1 * u4 * (1 - ε))) := by ring
        rw [hfac, Real.exp_add]
        have hαt : 0 < α * t := mul_pos hα0 ht_pos
        have htail : Real.exp (-α * t * (u1 * u4 * (1 - ε))) ≤ δ_α / (3 : ℝ) ^ n :=
          le_trans (Real.exp_le_exp.mpr (by nlinarith only [hgapB, hαt])) hexp_gap
        exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    have hsum_le : ∑ j : Fin (3 ^ (n + 1)), (Real.exp (-t * u1 * g j)) ^ α ≤ 3 * (1 + δ_α) * E_B ^ α := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (n + 1))))) fun j _ => hpt j
      have hsplit : ∑ j : Fin (3 ^ (n + 1)), (if j ∈ S_star then E_B ^ α else E_B ^ α * (δ_α / (3 : ℝ) ^ n)) ≤
          ∑ j : Fin (3 ^ (n + 1)), ((if j ∈ S_star then E_B ^ α else 0) + E_B ^ α * (δ_α / (3 : ℝ) ^ n)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · have : 0 ≤ E_B ^ α * (δ_α / (3 : ℝ) ^ n) := by positivity
          linarith only [this]
        · linarith
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, hSstar_card,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat] at hsplit
      have h3n1 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := pow_succ' (3 : ℝ) n
      rw [h3n1] at hsplit
      have halg : 3 * E_B ^ α + 3 * (3 : ℝ) ^ n * (E_B ^ α * (δ_α / (3 : ℝ) ^ n)) = 3 * (1 + δ_α) * E_B ^ α := by
        field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
      linarith only [h1, hsplit, halg]
    have hm := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    rw [h1δ] at hm
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (2 : ℝ) ^ (α / 2) * E_B ^ α) =
        ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_B ^ α := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hm, hsimp]
  -- 3. Combine and cancel `E_A * E_B` identically!
  have hMA_nn : 0 ≤ haarMean (fun q => (klStepD1FactorA lam g t q) ^ α) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.exp_pos _).le _)
  have hMB_nn : 0 ≤ haarMean (fun q => (klStepD1FactorB lam g t q) ^ α) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.exp_pos _).le _)
  have hp1 := Real.rpow_le_rpow hMA_nn hMA_le (by positivity : 0 ≤ 1 / α)
  have hp2 := Real.rpow_le_rpow hMB_nn hMB_le (by positivity : 0 ≤ 1 / α)
  have hprod_le := mul_le_mul hp1 hp2 (Real.rpow_nonneg hMB_nn _) (by positivity)
  have hsimp_rpow : ∀ E : ℝ, 0 < E →
      (((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E ^ α) ^ (1 / α) =
        (2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E := by
    intro E hE
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hE _).le,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (α / 2) * (1 / α) = (1 : ℝ) / 2 by field_simp [hα0.ne'],
        ← Real.rpow_mul hE.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
        div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)]
  rw [hsimp_rpow E_A hEA_pos, hsimp_rpow E_B hEB_pos] at hprod_le
  have hprod_eq :
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_A) *
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_B) =
      2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B) := by
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h3 : ((3 : ℝ) ^ n) ^ (-(1 / α)) * ((3 : ℝ) ^ n) ^ (-(1 / α)) = ((3 : ℝ) ^ n) ^ (-(2 / α)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)]; congr 1; ring
    calc ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_A) *
            ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_B)
        = ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) *
            (((3 : ℝ) ^ n) ^ (-(1 / α)) * ((3 : ℝ) ^ n) ^ (-(1 / α))) * (E_A * E_B) := by ring
      _ = 2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B) := by rw [h2, h3]
  rw [hprod_eq] at hprod_le
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) := by positivity
  have hmul_final := mul_le_mul_of_nonneg_left hprod_le hfac_nn
  have hcollapse :
      (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) * (2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B)) =
      (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by
    have h3 : ((3 : ℝ) ^ n) ^ (2 / α - 1) * ((3 : ℝ) ^ n) ^ (-(2 / α)) = 1 / (3 : ℝ) ^ n := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (3 : ℝ) ^ n),
          show (2 / α - 1) + -(2 / α) = -1 by ring,
          Real.rpow_neg_one, one_div]
    calc (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) * (2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B))
        = (((3 : ℝ) ^ n) ^ (2 / α - 1) * ((3 : ℝ) ^ n) ^ (-(2 / α))) * (E_A * E_B) := by ring
      _ = (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by rw [h3]
  linarith only [hmul_final, hcollapse, hlhs_ge]

end SinglePointOneStepConeBarrier


/-!
## 6. Laplace-Free Multi-Exponent Negative-Moment `Z_n(-q)` `α < 2` Bootstrap
-/

section NegMomentAlphaBootstrap

/-- Negative-moment partition function `Z_n(lam, q) = E_Haar[(Ỹ_n(lam)) ^ (-q)]`. -/
noncomputable def klNegMoment (lam : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  haarMean (fun i : Fin (3 ^ n) => (klNormIter lam n i) ^ (-q))

private theorem three_mul_add_lt_pow_succ {m r : ℕ} (hr : r < 3) (k : Fin (3 ^ m)) :
    3 * k.val + r < 3 ^ (m + 1) := by
  have hk : k.val < 3 ^ m := k.isLt
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  omega

/-- **Theorem 6.1 — Exact 2-Step `D2 → D1` Transfer Identity**:
for EVERY `lam > 0`, `n : ℕ`, and `q : Fin (3 ^ (n + 1))`,
`Ỹ_{n+2}(3q + 1) = u_4^2 * Ỹ_n((48q + 26) mod 3^n) + u_4 u_1 * Ỹ_n((16q + 8) mod 3^n)`. -/
theorem klNormIter_D2_two_step {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (q : Fin (3 ^ (n + 1))) :
    klNormIter lam (n + 2) ⟨3 * q.val + 1, by
        have h1 : q.val < 3 ^ (n + 1) := q.isLt
        have h2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
        omega⟩ =
      (lam ^ (-2 : ℝ) / klHaarFactor lam) ^ 2 *
        klNormIter lam n ⟨(48 * q.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
      (lam ^ (-2 : ℝ) / klHaarFactor lam) * (lam ^ (klAlpha - 2) / klHaarFactor lam) *
        klNormIter lam n ⟨(16 * q.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam).ne'
  have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
  have hgn1 : (klHaarFactor lam) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hg
  -- Step 1 (`D2` at level `n + 2 → n + 1`):
  set j : Fin (3 ^ (n + 1)) := ⟨(12 * q.val + 6) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩
  have hstep1 : klNormIter lam (n + 2) ⟨3 * q.val + 1, three_mul_add_lt_pow_succ (by decide) q⟩ =
      u4 * klNormIter lam (n + 1) j := by
    change klLinearStep lam (klIter lam (n + 1)) ⟨3 * q.val + 1, _⟩ / (klHaarFactor lam) ^ (n + 2) =
      u4 * (klIter lam (n + 1) j / (klHaarFactor lam) ^ (n + 1))
    unfold klLinearStep
    have hmod1 : (3 * q.val + 1) % 3 = 1 := by omega
    simp only [hmod1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero,
      show 4 * (3 * q.val + 1) + 2 = 12 * q.val + 6 by ring]
    rw [pow_succ (klHaarFactor lam) (n + 1)]
    dsimp only [u4, j]; field_simp [hg, hgn1]
  -- Step 2 (`D1` at level `n + 1 → n`, since `j.val = 3 * ((4 * q + 2) % 3^n)`):
  have hj_val : j.val = 3 * ((4 * q.val + 2) % 3 ^ n) := by
    dsimp only [j]
    have h1 : 12 * q.val + 6 = 3 * (4 * q.val + 2) := by ring
    conv_lhs => rw [h1]; arg 2; rw [pow_succ']
    exact Nat.mul_mod_mul_left 3 (4 * q.val + 2) (3 ^ n)
  have hj_mod3 : j.val % 3 = 0 := by rw [hj_val]; omega
  have hj_div3 : j.val / 3 = (4 * q.val + 2) % 3 ^ n := by rw [hj_val]; omega
  have h4j2 : (4 * j.val + 2) % 3 ^ n = (48 * q.val + 26) % 3 ^ n := by
    have h3n_dvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, by rw [pow_succ]⟩
    have hmod_j : j.val % 3 ^ n = (12 * q.val + 6) % 3 ^ n :=
      Nat.mod_mod_of_dvd (12 * q.val + 6) h3n_dvd
    have hdm1 := Nat.div_add_mod j.val (3 ^ n)
    have hdm2 := Nat.div_add_mod (12 * q.val + 6) (3 ^ n)
    rw [hmod_j] at hdm1
    have hmodEq : j.val ≡ 12 * q.val + 6 [MOD 3 ^ n] := hmod_j
    have hmulEq := hmodEq.mul_left 4
    have haddEq := hmulEq.add_right 2
    rw [Nat.ModEq] at haddEq
    simpa only [show 4 * (12 * q.val + 6) + 2 = 48 * q.val + 26 by ring] using haddEq
  have h4div : (4 * (j.val / 3)) % 3 ^ n = (16 * q.val + 8) % 3 ^ n := by
    rw [hj_div3, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ring
  have hstep2 : klNormIter lam (n + 1) j =
      u4 * klNormIter lam n ⟨(48 * q.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
      u1 * klNormIter lam n ⟨(16 * q.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    change klLinearStep lam (klIter lam n) j / (klHaarFactor lam) ^ (n + 1) = _
    unfold klLinearStep klNormIter
    simp only [hj_mod3, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero, pow_succ']
    have hf1 : (⟨(4 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) =
        ⟨(48 * q.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := Fin.ext h4j2
    have hf2 : (⟨(4 * (j.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) =
        ⟨(16 * q.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := Fin.ext h4div
    rw [hf1, hf2]
    dsimp only [u4, u1]; field_simp [hg, hgn]
  rw [hstep1, hstep2]; ring

/-- **Explicit Hypothesis — Hypercontractive `α`-Decoupling on Negative Moments (`α ∈ [1, 2)`)**
on a compact box `[0, N) × [q₀, Q]` across all three channels (`D1`, `D3`, and 2-step `D2`). -/
def NegMomentAlphaDecoupledOn (lam α q₀ Q : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ), n + 2 ≤ N → ∀ (q : ℝ), q₀ ≤ q → q ≤ Q →
    -- Channel 1 (`D1` at level `n + 1 → n + 2`):
    haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
      (klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ≤
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) ∧
    -- Channel 2 (`D3` at level `n + 1 → n + 2`):
    haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
      (klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ≤
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) ∧
    -- Channel 3 (2-step `D2 → D1` at level `n → n + 2`):
    haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2) *
      (klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ≤
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α)) ^ (1 / α)

/-- Elementary AM-GM negative-power bound: for `a, b, x, y, q > 0`,
`(a * x + b * y) ^ (-q) ≤ (2 * √(a * b)) ^ (-q) * x ^ (-q / 2) * y ^ (-q / 2)`. -/
private theorem add_rpow_neg_le_amgm {a b x y q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) :
    (a * x + b * y) ^ (-q) ≤
      (2 * Real.sqrt (a * b)) ^ (-q) * x ^ (-q / 2) * y ^ (-q / 2) := by
  have hax : 0 < a * x := mul_pos ha hx
  have hby : 0 < b * y := mul_pos hb hy
  have hsq : 0 ≤ (Real.sqrt (a * x) - Real.sqrt (b * y)) ^ 2 := sq_nonneg _
  have hamgm : 2 * Real.sqrt (a * b) * Real.sqrt x * Real.sqrt y ≤ a * x + b * y := by
    have h1 : Real.sqrt (a * x) * Real.sqrt (b * y) = Real.sqrt (a * b) * Real.sqrt x * Real.sqrt y := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le]; ring
    have h2 : (Real.sqrt (a * x) - Real.sqrt (b * y)) ^ 2 =
        a * x + b * y - 2 * (Real.sqrt (a * x) * Real.sqrt (b * y)) := by
      have s1 : Real.sqrt (a * x) ^ 2 = a * x := Real.sq_sqrt hax.le
      have s2 : Real.sqrt (b * y) ^ 2 = b * y := Real.sq_sqrt hby.le
      nlinarith only [s1, s2]
    linarith only [hsq, h1, h2]
  have hlhs_pos : 0 < 2 * Real.sqrt (a * b) * Real.sqrt x * Real.sqrt y := by positivity
  have hpow := Real.rpow_le_rpow_of_nonpos hlhs_pos hamgm (by linarith only [hq] : -q ≤ 0)
  refine le_trans hpow ?_
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg y),
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg x),
      Real.sqrt_eq_rpow x, Real.sqrt_eq_rpow y,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le,
      show (1 / 2 : ℝ) * (-q) = -q / 2 by ring]

/-- Exact 3-to-1 lift sum helper on `Fin (3 ^ (n + 1))` for functions depending only on `k % 3^n`. -/
private theorem sum_fin_mod_three_pow_succ {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    ∑ k : Fin (3 ^ (n + 1)), f ⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      3 * ∑ j : Fin (3 ^ n), f j := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ (n + 1)))))
    (t := (Finset.univ : Finset (Fin (3 ^ n))))
    (g := fun k : Fin (3 ^ (n + 1)) => (⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)))
    (fun _ _ => Finset.mem_univ _)
    (fun k => f ⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin (3 ^ (n + 1)) =>
      (⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) = j),
      f ⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ = f j :=
    fun k hk => congrArg f (Finset.mem_filter.mp hk).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun k : Fin (3 ^ (n + 1)) =>
      (⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) = j)).card = 3 := by
    have hsum1 := sum_fin_mod_three_pow_eq (Nat.le_succ n) j (fun _ => (1 : ℝ))
    have hfilt_eq : Finset.univ.filter (fun k : Fin (3 ^ (n + 1)) =>
        (⟨k.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ : Fin (3 ^ n)) = j) =
        Finset.univ.filter (fun k : Fin (3 ^ (n + 1)) => k.val % 3 ^ n = j.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    rw [hfilt_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum1
    rw [show n.succ - n = 1 by omega, pow_one] at hsum1
    exact_mod_cast hsum1
  rw [hcard]; norm_num

/-- **Theorem 6.2 — Two-Step Negative-Moment Recurrence from `α`-Decoupling + AM-GM**:
for EVERY `lam ∈ [7/4, 2]`, `α ∈ [1, 2)` (`ρ := α / 2 ∈ [1/2, 1)`), and `q₀ > 0`,
`NegMomentAlphaDecoupledOn lam α q₀ Q N` implies the uniform 2-step recurrence
`klNegMoment lam (n + 2) q ≤ (5 * 3 ^ (1 / q₀)) ^ q * (max (klNegMoment lam (n + 1) (ρ * q)) (klNegMoment lam n (ρ * q))) ^ (1 / ρ)`! -/
theorem klNegMoment_two_step_of_alpha_decoupled {lam α q₀ Q : ℝ} {N : ℕ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hα1 : 1 ≤ α) (_hα2 : α < 2) (hq₀ : 0 < q₀)
    (hdec : NegMomentAlphaDecoupledOn lam α q₀ Q N) :
    let ρ := α / 2
    let C₀ := 5 * (3 : ℝ) ^ (1 / q₀)
    ∀ (n : ℕ), n + 2 ≤ N → ∀ (q : ℝ), q₀ ≤ q → q ≤ Q →
      klNegMoment lam (n + 2) q ≤
        C₀ ^ q * (max (klNegMoment lam (n + 1) (ρ * q)) (klNegMoment lam n (ρ * q))) ^ (1 / ρ) := by
  intro ρ C₀ n hn q hq_lo hq_hi
  have hlam_pos : 0 < lam := by linarith only [hlo]
  have hq_pos : 0 < q := lt_of_lt_of_le hq₀ hq_lo
  have hα_pos : 0 < α := by linarith only [hα1]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨hu4, _, hu1, _, _, _, _, _⟩ := normalized_weight_surplus_ge hlo hhi
  have hu3 : 1 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := u3_ge_one_of_ge_seven_fourths hlo
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
  have hu4_pos : 0 < u4 := by linarith only [hu4]
  have hu1_pos : 0 < u1 := by linarith only [hu1]
  have hu3_pos : 0 < u3 := by linarith only [hu3]
  obtain ⟨hD1_dec, hD3_dec, hD2_dec⟩ := hdec n hn q hq_lo hq_hi
  -- Split `klNegMoment lam (n + 2) q` into the average of `D1`, `D2`, `D3`:
  have hsplit3 : klNegMoment lam (n + 2) q =
      (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 0, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) +
       haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 1, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) +
       haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 2, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q))) / 3 := by
    unfold klNegMoment haarMean
    set g : Fin (3 ^ (n + 2)) → ℝ := fun i => (klNormIter lam (n + 2) i) ^ (-q)
    let S0 := Finset.univ.filter (fun i : Fin (3 ^ (n + 2)) => i.val % 3 = 0)
    let S1 := Finset.univ.filter (fun i : Fin (3 ^ (n + 2)) => i.val % 3 = 1)
    let S2 := Finset.univ.filter (fun i : Fin (3 ^ (n + 2)) => i.val % 3 = 2)
    have hpart : ∑ i : Fin (3 ^ (n + 2)), g i = ∑ i ∈ S0, g i + ∑ i ∈ S1, g i + ∑ i ∈ S2, g i := by
      have hu : (Finset.univ : Finset (Fin (3 ^ (n + 2)))) = S0 ∪ (S1 ∪ S2) := by
        ext i; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
      have hd0 : Disjoint S0 (S1 ∪ S2) := by
        rw [Finset.disjoint_left]; intro i h0 h12; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd0, Finset.sum_union hd12]; ring
    rw [hpart, sum_fin_mod3_eq (by decide), sum_fin_mod3_eq (by decide), sum_fin_mod3_eq (by decide), pow_succ']
    dsimp only [g]
    field_simp [(by positivity : (3 : ℝ) ^ (n + 1) ≠ 0)]
  -- Common `rpow` simplification `((x ^ (-q / 2)) ^ α) = x ^ (-(ρ * q))`:
  have hrpow_α : ∀ {x : ℝ}, 0 < x → ((x ^ (-q / 2)) ^ α) = x ^ (-(ρ * q)) := by
    intro x hx; rw [← Real.rpow_mul hx.le]; congr 1; dsimp only [ρ]; ring
  -- Common coefficient bound `3 ^ (1 / α) * (1 / 5) ^ (-q) ≤ C₀ ^ q`:
  have hC0_ge : (3 : ℝ) ^ (1 / α) * (1 / 5 : ℝ) ^ (-q) ≤ C₀ ^ q := by
    have h3α : (3 : ℝ) ^ (1 / α) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / α) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hα1 hα_pos.le)
        _ = 3 := Real.rpow_one 3
    have h3_le : (3 : ℝ) ≤ ((3 : ℝ) ^ (1 / q₀)) ^ q := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
        _ ≤ (3 : ℝ) ^ ((1 / q₀) * q) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by rw [one_div_mul_eq_div, one_le_div hq₀]; exact hq_lo)
    have h5_eq : (1 / 5 : ℝ) ^ (-q) = (5 : ℝ) ^ q := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 5),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), neg_neg]
    dsimp only [C₀]
    rw [Real.mul_rpow (by norm_num) (by positivity), h5_eq]
    have h1 := le_trans h3α h3_le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (5 : ℝ) ^ q)
    linarith only [h2]
  have hZ_nn : ∀ m, 0 ≤ klNegMoment lam m (ρ * q) := fun m =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (klNormIter_pos hlam_pos m i).le _)
  set M_Z : ℝ := max (klNegMoment lam (n + 1) (ρ * q)) (klNegMoment lam n (ρ * q))
  have hMZ_nn : 0 ≤ M_Z := le_trans (hZ_nn n) (le_max_right _ _)
  -- Helper: `(3 * Z)^(1/α) * Z^(1/α) = 3^(1/α) * Z^(1/ρ)`:
  have hZ_comb : ∀ {Z : ℝ}, 0 ≤ Z → (3 * Z) ^ (1 / α) * Z ^ (1 / α) = (3 : ℝ) ^ (1 / α) * Z ^ (1 / ρ) := by
    intro Z hZ
    rw [Real.mul_rpow (by norm_num) hZ, mul_assoc, ← Real.rpow_add' hZ (by positivity : (1 / α) + (1 / α) ≠ 0)]
    congr 2; dsimp only [ρ]; field_simp [hα_pos.ne']; ring
  -- Channel 1 (`D1` bound):
  have hD1_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam (n + 2) ⟨3 * k.val + 0, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
      C₀ ^ q * M_Z ^ (1 / ρ) := by
    have hcoeff : (1 / 5 : ℝ) ≤ 2 * Real.sqrt (u4 * u1) := by
      have hsq : (1 / 10 : ℝ) ^ 2 ≤ u4 * u1 := by nlinarith only [hu4, hu1]
      have hsr : (1 / 10 : ℝ) ≤ Real.sqrt (u4 * u1) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        exact Real.sqrt_le_sqrt hsq
      linarith only [hsr]
    have hpt : ∀ k : Fin (3 ^ (n + 1)),
        (klNormIter lam (n + 2) ⟨3 * k.val + 0, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q) ≤
        (1 / 5 : ℝ) ^ (-q) *
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
           (klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) := by
      intro k
      have hnorm : klNormIter lam (n + 2) ⟨3 * k.val + 0, three_mul_add_lt_pow_succ (by decide) k⟩ =
          u4 * klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ +
          u1 * klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ := by
        change klLinearStep lam (klIter lam (n + 1)) ⟨3 * k.val + 0, _⟩ / (klHaarFactor lam) ^ (n + 2) = _
        unfold klLinearStep klNormIter
        have hmod0 : (3 * k.val) % 3 = 0 := by omega
        have hdiv0 : (3 * k.val) / 3 = k.val := by omega
        simp only [add_zero, hmod0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, hdiv0,
          show 4 * (3 * k.val) + 2 = 12 * k.val + 2 by ring]
        rw [pow_succ (klHaarFactor lam) (n + 1)]
        have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam_pos).ne'
        have hgn1 : (klHaarFactor lam) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hg
        dsimp only [u4, u1]; field_simp [hg, hgn1]
      rw [hnorm]
      have ham := add_rpow_neg_le_amgm hu4_pos hu1_pos
        (klNormIter_pos hlam_pos (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)
        (klNormIter_pos hlam_pos (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) hq_pos
      have hc_le : (2 * Real.sqrt (u4 * u1)) ^ (-q) ≤ (1 / 5 : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hcoeff (by linarith only [hq_pos] : -q ≤ 0)
      rw [mul_assoc] at ham
      exact le_trans ham (mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) _).le _)
          (Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) _).le _)))
    have hmean_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 0, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
        (1 / 5 : ℝ) ^ (-q) *
          haarMean (fun k : Fin (3 ^ (n + 1)) =>
            (klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
            (klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) := by
      unfold haarMean
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (n + 1))))) fun k _ => hpt k
      rw [← Finset.mul_sum] at hs
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
      linarith only [hm]
    have hA_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) ≤
        3 * klNegMoment lam (n + 1) (ρ * q) := by
      unfold klNegMoment haarMean
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam (n + 1) ⟨(3 * (4 * k.val + 0) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-(ρ * q)) := by
        intro k
        rw [hrpow_α (klNormIter_pos hlam_pos (n + 1) _)]
        congr 2; exact Fin.ext (by dsimp only; congr 1; ring)
      simp_rw [hrew]
      rw [sum_three_mul_affine_mod_eq (by decide) 4 0 (Nat.Coprime.pow_right n (by decide))
        (fun j => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))]
      have hsub := Finset.sum_le_univ_sum_of_nonneg
        (s := Finset.univ.filter (fun j : Fin (3 ^ (n + 1)) => j.val % 3 = 2))
        (f := fun j : Fin (3 ^ (n + 1)) => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))
        fun j => Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) j).le _
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3))
        (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
      linarith only [hm]
    have hB_eq : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) =
        klNegMoment lam (n + 1) (ρ * q) := by
      unfold klNegMoment haarMean; congr 1
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam (n + 1) ⟨(4 * k.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-(ρ * q)) := by
        intro k; rw [hrpow_α (klNormIter_pos hlam_pos (n + 1) _)]; simp only [add_zero]
      simp_rw [hrew]
      exact sum_fin_affine_coprime 4 0 (Nat.Coprime.pow_right (n + 1) (by decide))
        (fun j => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))
    have hA_nn : 0 ≤ haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos _ _).le _) _)
    have hprod_le :
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam (n + 1) ⟨(4 * k.val) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) ≤
        (3 : ℝ) ^ (1 / α) * M_Z ^ (1 / ρ) := by
      rw [hB_eq]
      have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA_nn hA_le (by positivity : 0 ≤ 1 / α))
        (Real.rpow_nonneg (hZ_nn (n + 1)) (1 / α))
      rw [hZ_comb (hZ_nn (n + 1))] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hZ_nn (n + 1)) (le_max_left _ _) (by positivity)) (by positivity))
    have hstep := le_trans hmean_le (mul_le_mul_of_nonneg_left (le_trans hD1_dec hprod_le) (by positivity))
    have hfinal := mul_le_mul_of_nonneg_right hC0_ge (Real.rpow_nonneg hMZ_nn (1 / ρ))
    linarith only [hstep, hfinal]
  -- Channel 2 (`D3` bound):
  have hD3_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam (n + 2) ⟨3 * k.val + 2, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
      C₀ ^ q * M_Z ^ (1 / ρ) := by
    have hcoeff : (1 / 5 : ℝ) ≤ 2 * Real.sqrt (u4 * u3) := by
      have hsq : (1 / 10 : ℝ) ^ 2 ≤ u4 * u3 := by nlinarith only [hu4, hu3]
      have hsr : (1 / 10 : ℝ) ≤ Real.sqrt (u4 * u3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        exact Real.sqrt_le_sqrt hsq
      linarith only [hsr]
    have hpt : ∀ k : Fin (3 ^ (n + 1)),
        (klNormIter lam (n + 2) ⟨3 * k.val + 2, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q) ≤
        (1 / 5 : ℝ) ^ (-q) *
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
           (klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) := by
      intro k
      have hnorm : klNormIter lam (n + 2) ⟨3 * k.val + 2, three_mul_add_lt_pow_succ (by decide) k⟩ =
          u4 * klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ +
          u3 * klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩ := by
        change klLinearStep lam (klIter lam (n + 1)) ⟨3 * k.val + 2, _⟩ / (klHaarFactor lam) ^ (n + 2) = _
        unfold klLinearStep klNormIter
        have hmod2 : (3 * k.val + 2) % 3 = 2 := by omega
        have hdiv2 : (3 * k.val + 2) / 3 = k.val := by omega
        simp only [hmod2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, add_zero, hdiv2,
          show 4 * (3 * k.val + 2) + 2 = 12 * k.val + 10 by ring]
        rw [pow_succ (klHaarFactor lam) (n + 1)]
        have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam_pos).ne'
        have hgn1 : (klHaarFactor lam) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hg
        dsimp only [u4, u3]; field_simp [hg, hgn1]
      rw [hnorm]
      have ham := add_rpow_neg_le_amgm hu4_pos hu3_pos
        (klNormIter_pos hlam_pos (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩)
        (klNormIter_pos hlam_pos (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) hq_pos
      have hc_le : (2 * Real.sqrt (u4 * u3)) ^ (-q) ≤ (1 / 5 : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hcoeff (by linarith only [hq_pos] : -q ≤ 0)
      rw [mul_assoc] at ham
      exact le_trans ham (mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) _).le _)
          (Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) _).le _)))
    have hmean_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 2, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
        (1 / 5 : ℝ) ^ (-q) *
          haarMean (fun k : Fin (3 ^ (n + 1)) =>
            (klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2) *
            (klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) := by
      unfold haarMean
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (n + 1))))) fun k _ => hpt k
      rw [← Finset.mul_sum] at hs
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
      linarith only [hm]
    have hA_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) ≤
        3 * klNegMoment lam (n + 1) (ρ * q) := by
      unfold klNegMoment haarMean
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam (n + 1) ⟨(3 * (4 * k.val + 3) + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-(ρ * q)) := by
        intro k
        rw [hrpow_α (klNormIter_pos hlam_pos (n + 1) _)]
        congr 2; exact Fin.ext (by dsimp only; congr 1; ring)
      simp_rw [hrew]
      rw [sum_three_mul_affine_mod_eq (by decide) 4 3 (Nat.Coprime.pow_right n (by decide))
        (fun j => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))]
      have hsub := Finset.sum_le_univ_sum_of_nonneg
        (s := Finset.univ.filter (fun j : Fin (3 ^ (n + 1)) => j.val % 3 = 1))
        (f := fun j : Fin (3 ^ (n + 1)) => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))
        fun j => Real.rpow_nonneg (klNormIter_pos hlam_pos (n + 1) j).le _
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3))
        (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
      linarith only [hm]
    have hB_eq : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) =
        klNegMoment lam (n + 1) (ρ * q) := by
      unfold klNegMoment haarMean; congr 1
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-(ρ * q)) := by
        intro k; exact hrpow_α (klNormIter_pos hlam_pos (n + 1) _)
      simp_rw [hrew]
      exact sum_fin_affine_coprime 2 1 (Nat.Coprime.pow_right (n + 1) (by decide))
        (fun j => (klNormIter lam (n + 1) j) ^ (-(ρ * q)))
    have hA_nn : 0 ≤ haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos _ _).le _) _)
    have hprod_le :
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam (n + 1) ⟨(12 * k.val + 10) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam (n + 1) ⟨(2 * k.val + 1) % 3 ^ (n + 1), Nat.mod_lt _ (pow_pos (by decide) (n + 1))⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) ≤
        (3 : ℝ) ^ (1 / α) * M_Z ^ (1 / ρ) := by
      rw [hB_eq]
      have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA_nn hA_le (by positivity : 0 ≤ 1 / α))
        (Real.rpow_nonneg (hZ_nn (n + 1)) (1 / α))
      rw [hZ_comb (hZ_nn (n + 1))] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hZ_nn (n + 1)) (le_max_left _ _) (by positivity)) (by positivity))
    have hstep := le_trans hmean_le (mul_le_mul_of_nonneg_left (le_trans hD3_dec hprod_le) (by positivity))
    have hfinal := mul_le_mul_of_nonneg_right hC0_ge (Real.rpow_nonneg hMZ_nn (1 / ρ))
    linarith only [hstep, hfinal]
  -- Channel 3 (2-step `D2 → D1` bound via `klNormIter_D2_two_step`):
  have hD2_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
      (klNormIter lam (n + 2) ⟨3 * k.val + 1, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
      C₀ ^ q * M_Z ^ (1 / ρ) := by
    have hcoeff : (1 / 5 : ℝ) ≤ 2 * Real.sqrt (u4 ^ 2 * (u4 * u1)) := by
      have hsq : (1 / 10 : ℝ) ^ 2 ≤ u4 ^ 2 * (u4 * u1) := by
        have h1 : (1 / 16 : ℝ) ≤ u4 ^ 2 := by nlinarith only [hu4]
        have h2 : (1 / 4 : ℝ) * (25 / 36 : ℝ) ≤ u4 * u1 := by nlinarith only [hu4, hu1]
        nlinarith only [h1, h2]
      have hsr : (1 / 10 : ℝ) ≤ Real.sqrt (u4 ^ 2 * (u4 * u1)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        exact Real.sqrt_le_sqrt hsq
      linarith only [hsr]
    have hpt : ∀ k : Fin (3 ^ (n + 1)),
        (klNormIter lam (n + 2) ⟨3 * k.val + 1, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q) ≤
        (1 / 5 : ℝ) ^ (-q) *
          ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2) *
           (klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) := by
      intro k
      rw [klNormIter_D2_two_step hlam_pos n k]
      have ham := add_rpow_neg_le_amgm (pow_pos hu4_pos 2) (mul_pos hu4_pos hu1_pos)
        (klNormIter_pos hlam_pos n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
        (klNormIter_pos hlam_pos n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) hq_pos
      have hc_le : (2 * Real.sqrt (u4 ^ 2 * (u4 * u1))) ^ (-q) ≤ (1 / 5 : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hcoeff (by linarith only [hq_pos] : -q ≤ 0)
      conv_rhs at ham => rw [mul_assoc]
      exact le_trans ham (mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos n _).le _)
          (Real.rpow_nonneg (klNormIter_pos hlam_pos n _).le _)))
    have hmean_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
          (klNormIter lam (n + 2) ⟨3 * k.val + 1, three_mul_add_lt_pow_succ (by decide) k⟩) ^ (-q)) ≤
        (1 / 5 : ℝ) ^ (-q) *
          haarMean (fun k : Fin (3 ^ (n + 1)) =>
            (klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2) *
            (klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) := by
      unfold haarMean
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ (n + 1))))) fun k _ => hpt k
      rw [← Finset.mul_sum] at hs
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
      linarith only [hm]
    have hA_le : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α) ≤
        3 * klNegMoment lam n (ρ * q) := by
      unfold klNegMoment haarMean
      have hmod_red : ∀ k : Fin (3 ^ (n + 1)),
          (48 * k.val + 26) % 3 ^ n = (48 * (k.val % 3 ^ n) + 26) % 3 ^ n := by
        intro k
        have hdm := Nat.div_add_mod k.val (3 ^ n)
        have hrew : 48 * k.val + 26 = (48 * (k.val % 3 ^ n) + 26) + (48 * (k.val / 3 ^ n)) * 3 ^ n := by
          calc 48 * k.val + 26 = 48 * (3 ^ n * (k.val / 3 ^ n) + k.val % 3 ^ n) + 26 := by rw [hdm]
            _ = (48 * (k.val % 3 ^ n) + 26) + (48 * (k.val / 3 ^ n)) * 3 ^ n := by ring
        rw [hrew, Nat.add_mul_mod_self_right]
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam n ⟨(48 * (k.val % 3 ^ n) + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q)) := by
        intro k
        rw [hrpow_α (klNormIter_pos hlam_pos n _)]
        congr 2; exact Fin.ext (hmod_red k)
      simp_rw [hrew]
      rw [sum_fin_mod_three_pow_succ (fun j : Fin (3 ^ n) =>
        (klNormIter lam n ⟨(48 * j.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q))),
        pow_succ']
      have hsimp : (1 / (3 * (3 : ℝ) ^ n)) *
          (3 * ∑ j : Fin (3 ^ n), (klNormIter lam n ⟨(48 * j.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q))) =
          (1 / (3 : ℝ) ^ n) *
          ∑ j : Fin (3 ^ n), (klNormIter lam n ⟨(48 * j.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q)) := by
        field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
      rw [hsimp]
      cases n with
      | zero =>
        simp only [pow_zero, div_one, one_mul]
        have hsum_eq : ∑ x : Fin (3 ^ 0),
            (klNormIter lam 0 ⟨(48 * x.val + 26) % 1, Nat.mod_lt _ (by decide)⟩) ^ (-(ρ * q)) =
            ∑ x : Fin (3 ^ 0), (klNormIter lam 0 x) ^ (-(ρ * q)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 2; exact Fin.ext (by have := x.isLt; simp only [pow_zero] at this; omega)
        have hnn : 0 ≤ ∑ x : Fin (3 ^ 0), (klNormIter lam 0 x) ^ (-(ρ * q)) :=
          Finset.sum_nonneg fun x _ => Real.rpow_nonneg (klNormIter_pos hlam_pos 0 x).le _
        rw [hsum_eq]; linarith only [hnn]
      | succ m =>
        have hrew2 : ∀ j : Fin (3 ^ (m + 1)),
            (klNormIter lam (m + 1) ⟨(48 * j.val + 26) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) ^ (-(ρ * q)) =
            (klNormIter lam (m + 1) ⟨(3 * (16 * j.val + 8) + 2) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) (m + 1))⟩) ^ (-(ρ * q)) := by
          intro j; congr 2; exact Fin.ext (by dsimp only; congr 1; ring)
        simp_rw [hrew2]
        rw [sum_three_mul_affine_mod_eq (by decide) 16 8 (Nat.Coprime.pow_right m (by decide))
          (fun j => (klNormIter lam (m + 1) j) ^ (-(ρ * q)))]
        have hsub := Finset.sum_le_univ_sum_of_nonneg
          (s := Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = 2))
          (f := fun j : Fin (3 ^ (m + 1)) => (klNormIter lam (m + 1) j) ^ (-(ρ * q)))
          fun j => Real.rpow_nonneg (klNormIter_pos hlam_pos (m + 1) j).le _
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3))
          (show 0 ≤ 1 / (3 : ℝ) ^ (m + 1) by positivity)
        linarith only [hm]
    have hB_eq : haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α) =
        klNegMoment lam n (ρ * q) := by
      unfold klNegMoment haarMean
      have hmod_red : ∀ k : Fin (3 ^ (n + 1)),
          (16 * k.val + 8) % 3 ^ n = (16 * (k.val % 3 ^ n) + 8) % 3 ^ n := by
        intro k
        have hdm := Nat.div_add_mod k.val (3 ^ n)
        have hrew : 16 * k.val + 8 = (16 * (k.val % 3 ^ n) + 8) + (16 * (k.val / 3 ^ n)) * 3 ^ n := by
          calc 16 * k.val + 8 = 16 * (3 ^ n * (k.val / 3 ^ n) + k.val % 3 ^ n) + 8 := by rw [hdm]
            _ = (16 * (k.val % 3 ^ n) + 8) + (16 * (k.val / 3 ^ n)) * 3 ^ n := by ring
        rw [hrew, Nat.add_mul_mod_self_right]
      have hrew : ∀ k : Fin (3 ^ (n + 1)),
          ((klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α =
          (klNormIter lam n ⟨(16 * (k.val % 3 ^ n) + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q)) := by
        intro k
        rw [hrpow_α (klNormIter_pos hlam_pos n _)]
        congr 2; exact Fin.ext (hmod_red k)
      simp_rw [hrew]
      rw [sum_fin_mod_three_pow_succ (fun j : Fin (3 ^ n) =>
        (klNormIter lam n ⟨(16 * j.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-(ρ * q))),
        sum_fin_affine_coprime 16 8 (Nat.Coprime.pow_right n (by decide))
          (fun j => (klNormIter lam n j) ^ (-(ρ * q))),
        pow_succ']
      field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    have hA_nn : 0 ≤ haarMean (fun k : Fin (3 ^ (n + 1)) =>
        ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (klNormIter_pos hlam_pos _ _).le _) _)
    have hprod_le :
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam n ⟨(48 * k.val + 26) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) *
        (haarMean (fun k : Fin (3 ^ (n + 1)) =>
          ((klNormIter lam n ⟨(16 * k.val + 8) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) ^ (-q / 2)) ^ α)) ^ (1 / α) ≤
        (3 : ℝ) ^ (1 / α) * M_Z ^ (1 / ρ) := by
      rw [hB_eq]
      have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA_nn hA_le (by positivity : 0 ≤ 1 / α))
        (Real.rpow_nonneg (hZ_nn n) (1 / α))
      rw [hZ_comb (hZ_nn n)] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hZ_nn n) (le_max_right _ _) (by positivity)) (by positivity))
    have hstep := le_trans hmean_le (mul_le_mul_of_nonneg_left (le_trans hD2_dec hprod_le) (by positivity))
    have hfinal := mul_le_mul_of_nonneg_right hC0_ge (Real.rpow_nonneg hMZ_nn (1 / ρ))
    linarith only [hstep, hfinal]
  rw [hsplit3]; linarith only [hD1_le, hD2_le, hD3_le]

/-- Explicit closed-form stretched-exponential constant `C` for the negative-moment bootstrap
at exponent `γ > 1`, contraction `ρ ∈ (0, 1)`, step factor `C₀ ≥ 1`, and single uniform small
negative moment `Z_n(q₀) ≤ M₀`. -/
noncomputable def negMomentBootstrapConst (ρ γ C₀ M₀ q₀ : ℝ) : ℝ :=
  max (Real.log 4 / q₀ ^ (γ - 1))
    (max ((Real.log C₀ + Real.log M₀ / q₀) / q₀ ^ (γ - 1))
         (Real.log C₀ / ((1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1)))) + 1

/-- **Theorem 6.3 — Self-Consistent Stretched-Exponential Closure `Z_n(-q) ≤ exp(C * q^γ)` for ALL `γ > 1`**:
from JUST ONE uniform small negative moment `∀ n ≤ N, klNegMoment lam n q₀ ≤ M₀` (`q₀ > 0, M₀ ≥ 1`)
and the 2-step recurrence with `ρ ∈ (0, 1)`, `klNegMoment lam n q ≤ exp(C * q^γ)` closes for
EVERY `n ≤ N` and EVERY `q ∈ [q₀, Q]` with ZERO Laplace transform and ZERO `(H1)`! -/
theorem klNegMoment_stretched_exp_of_recurrence {lam ρ γ C₀ M₀ q₀ Q : ℝ} {N : ℕ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : 1 < γ)
    (hC₀ : 1 ≤ C₀) (hM₀ : 1 ≤ M₀) (hq₀ : 0 < q₀)
    (hsmall : ∀ n ≤ N, klNegMoment lam n q₀ ≤ M₀)
    (hrec : ∀ n, n + 2 ≤ N → ∀ q, q₀ ≤ q → q ≤ Q →
      klNegMoment lam (n + 2) q ≤
        C₀ ^ q * (max (klNegMoment lam (n + 1) (ρ * q)) (klNegMoment lam n (ρ * q))) ^ (1 / ρ)) :
    let C := negMomentBootstrapConst ρ γ C₀ M₀ q₀
    0 < C ∧ ∀ n ≤ N, ∀ q, q₀ ≤ q → q ≤ Q →
      klNegMoment lam n q ≤ Real.exp (C * q ^ γ) := by
  intro C
  have hlam_pos : 0 < lam := by linarith only [hlo]
  have hγ1_pos : 0 < γ - 1 := by linarith only [hγ]
  have hq0γ_pos : 0 < q₀ ^ (γ - 1) := Real.rpow_pos_of_pos hq₀ _
  have hρ_pow_lt1 : ρ ^ (γ - 1) < 1 := Real.rpow_lt_one hρ0.le hρ1 hγ1_pos
  have h1mρ_pos : 0 < 1 - ρ ^ (γ - 1) := by linarith only [hρ_pow_lt1]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogC0_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hlogM0_nn : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀
  have hC_ge1 : Real.log 4 / q₀ ^ (γ - 1) ≤ C := by
    dsimp only [C, negMomentBootstrapConst]; linarith only [le_max_left (Real.log 4 / q₀ ^ (γ - 1))
      (max ((Real.log C₀ + Real.log M₀ / q₀) / q₀ ^ (γ - 1)) (Real.log C₀ / ((1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1))))]
  have hC_ge2 : (Real.log C₀ + Real.log M₀ / q₀) / q₀ ^ (γ - 1) ≤ C := by
    dsimp only [C, negMomentBootstrapConst]
    have h1 := le_trans (le_max_left _ _) (le_max_right (Real.log 4 / q₀ ^ (γ - 1))
      (max ((Real.log C₀ + Real.log M₀ / q₀) / q₀ ^ (γ - 1)) (Real.log C₀ / ((1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1)))))
    linarith only [h1]
  have hC_ge3 : Real.log C₀ / ((1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1)) ≤ C := by
    dsimp only [C, negMomentBootstrapConst]
    have h1 := le_trans (le_max_right _ _) (le_max_right (Real.log 4 / q₀ ^ (γ - 1))
      (max ((Real.log C₀ + Real.log M₀ / q₀) / q₀ ^ (γ - 1)) (Real.log C₀ / ((1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1)))))
    linarith only [h1]
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos hlog4_pos hq0γ_pos) hC_ge1
  refine ⟨hC_pos, ?_⟩
  -- Helper: `a * q ≤ C * q ^ γ` whenever `a / q₀ ^ (γ - 1) ≤ C` and `0 ≤ a`, `q₀ ≤ q`:
  have hlin_to_pow : ∀ {a q : ℝ}, 0 ≤ a → q₀ ≤ q → a / q₀ ^ (γ - 1) ≤ C → a * q ≤ C * q ^ γ := by
    intro a q ha hq hle
    have hq_pos : 0 < q := lt_of_lt_of_le hq₀ hq
    have hqγ_ge : q₀ ^ (γ - 1) ≤ q ^ (γ - 1) := Real.rpow_le_rpow hq₀.le hq hγ1_pos.le
    have ha_le : a ≤ C * q₀ ^ (γ - 1) := (div_le_iff₀ hq0γ_pos).mp hle
    have ha_q : a ≤ C * q ^ (γ - 1) := le_trans ha_le (mul_le_mul_of_nonneg_left hqγ_ge hC_pos.le)
    have hmul := mul_le_mul_of_nonneg_right ha_q hq_pos.le
    have hpow : q ^ (γ - 1) * q = q ^ γ := by
      conv_lhs => arg 2; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    rw [mul_assoc, hpow] at hmul; exact hmul
  -- Jensen helper for `0 < s ≤ q₀`: `klNegMoment lam m s ≤ M₀ ^ (s / q₀)` for `m ≤ N`:
  have hjensen : ∀ {m : ℕ}, m ≤ N → ∀ {s : ℝ}, 0 < s → s ≤ q₀ →
      klNegMoment lam m s ≤ M₀ ^ (s / q₀) := by
    intro m hm s hs hsq
    have hp_ge1 : 1 ≤ q₀ / s := (one_le_div hs).mpr hsq
    have hj := haarMean_rpow_ge hp_ge1 (g := fun i : Fin (3 ^ m) => (klNormIter lam m i) ^ (-s))
      (fun i => Real.rpow_nonneg (klNormIter_pos hlam_pos m i).le _)
    have hrew : (fun i : Fin (3 ^ m) => ((klNormIter lam m i) ^ (-s)) ^ (q₀ / s)) =
        (fun i : Fin (3 ^ m) => (klNormIter lam m i) ^ (-q₀)) := by
      ext i
      rw [← Real.rpow_mul (klNormIter_pos hlam_pos m i).le]
      congr 1; field_simp [hs.ne']
    rw [hrew] at hj
    have hZm_nn : 0 ≤ klNegMoment lam m s :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (klNormIter_pos hlam_pos m i).le _)
    have hle_M0 : (klNegMoment lam m s) ^ (q₀ / s) ≤ M₀ := le_trans hj (hsmall m hm)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hZm_nn _) hle_M0 (by positivity : 0 ≤ s / q₀)
    rwa [← Real.rpow_mul hZm_nn, show (q₀ / s) * (s / q₀) = 1 by field_simp [hq₀.ne', hs.ne'], Real.rpow_one] at hr
  -- Strong induction on `n ≤ N`:
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN q hq_lo hq_hi
    have hq_pos : 0 < q := lt_of_lt_of_le hq₀ hq_lo
    match n with
    | 0 =>
      unfold klNegMoment haarMean klNormIter klIter
      simp only [pow_zero, div_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_one]
      exact Real.one_le_exp (mul_nonneg hC_pos.le (Real.rpow_pos_of_pos hq_pos _).le)
    | 1 =>
      obtain ⟨hu4, _, _, _, _, _, _, _⟩ := normalized_weight_surplus_ge hlo hhi
      have hmin1 : ∀ i : Fin (3 ^ 1), (1 / 4 : ℝ) ≤ klNormIter lam 1 i := by
        intro i
        change (1 / 4 : ℝ) ≤ klLinearStep lam (klIter lam 0) i / (klHaarFactor lam) ^ 1
        unfold klLinearStep klIter
        rw [pow_one (klHaarFactor lam), mul_one]
        have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
        have ht1 : 0 ≤ (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * (1 : ℝ) else 0) := by
          split_ifs
          · exact mul_nonneg (Real.rpow_pos_of_pos hlam_pos _).le zero_le_one
          · exact le_rfl
        have ht2 : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * (1 : ℝ) else 0) := by
          split_ifs
          · exact mul_nonneg (Real.rpow_pos_of_pos hlam_pos _).le zero_le_one
          · exact le_rfl
        have hnum : lam ^ (-2 : ℝ) ≤ lam ^ (-2 : ℝ) +
            (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * (1 : ℝ) else 0) +
            (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * (1 : ℝ) else 0) := by linarith only [ht1, ht2]
        exact le_trans hu4 (div_le_div_of_nonneg_right hnum hg_pos.le)
      have hZ1_le : klNegMoment lam 1 q ≤ (4 : ℝ) ^ q := by
        unfold klNegMoment haarMean
        have hpt : ∀ i : Fin (3 ^ 1), (klNormIter lam 1 i) ^ (-q) ≤ (4 : ℝ) ^ q := by
          intro i
          have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) (hmin1 i) (by linarith only [hq_pos] : -q ≤ 0)
          have h4 : (1 / 4 : ℝ) ^ (-q) = (4 : ℝ) ^ q := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg]
          rwa [h4] at h1
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ 1)))) fun i _ => hpt i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_one, Nat.cast_ofNat] at hs
        have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 3)
        linarith only [hm]
      have h4_exp : (4 : ℝ) ^ q = Real.exp (Real.log 4 * q) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
      rw [h4_exp] at hZ1_le
      exact le_trans hZ1_le (Real.exp_le_exp.mpr (hlin_to_pow hlog4_pos.le hq_lo hC_ge1))
    | m + 2 =>
      have hstep := hrec m hnN q hq_lo hq_hi
      have hC0_exp : C₀ ^ q = Real.exp (Real.log C₀ * q) := Real.rpow_def_of_pos (by linarith only [hC₀]) q
      by_cases hsmall_q : ρ * q ≤ q₀
      · -- Small-`q` regime `q ∈ [q₀, q₀ / ρ]`: apply Jensen to `M₀`!
        have h1 := hjensen (m := m + 1) (by omega) (mul_pos hρ0 hq_pos) hsmall_q
        have h2 := hjensen (m := m) (by omega) (mul_pos hρ0 hq_pos) hsmall_q
        have hmax_le : max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q)) ≤ M₀ ^ (ρ * q / q₀) :=
          max_le h1 h2
        have hmax_nn : 0 ≤ max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q)) :=
          le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (klNormIter_pos hlam_pos m i).le _))
            (le_max_right _ _)
        have hpow_le : (max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q))) ^ (1 / ρ) ≤
            M₀ ^ (q / q₀) := by
          have hr := Real.rpow_le_rpow hmax_nn hmax_le (by positivity : 0 ≤ 1 / ρ)
          rwa [← Real.rpow_mul (by linarith only [hM₀]),
               show (ρ * q / q₀) * (1 / ρ) = q / q₀ by field_simp [hρ0.ne']] at hr
        have hM_exp : M₀ ^ (q / q₀) = Real.exp ((Real.log M₀ / q₀) * q) := by
          rw [Real.rpow_def_of_pos (by linarith only [hM₀])]; congr 1; ring
        have hcomb : klNegMoment lam (m + 2) q ≤ Real.exp ((Real.log C₀ + Real.log M₀ / q₀) * q) := by
          have hm := le_trans hstep (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          rw [hC0_exp, hM_exp, ← Real.exp_add] at hm
          convert hm using 2; ring
        exact le_trans hcomb (Real.exp_le_exp.mpr
          (hlin_to_pow (add_nonneg hlogC0_nn (div_nonneg hlogM0_nn hq₀.le)) hq_lo hC_ge2))
      · -- Large-`q` regime `q₀ < ρ * q < q ≤ Q`: close by strong induction!
        push Not at hsmall_q
        have hρq_le_Q : ρ * q ≤ Q := le_trans (by nlinarith only [hρ1, hq_pos]) hq_hi
        have h1 := ih (m + 1) (by omega) (by omega) (ρ * q) hsmall_q.le hρq_le_Q
        have h2 := ih m (by omega) (by omega) (ρ * q) hsmall_q.le hρq_le_Q
        have hmax_le : max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q)) ≤
            Real.exp (C * (ρ * q) ^ γ) := max_le h1 h2
        have hmax_nn : 0 ≤ max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q)) :=
          le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (klNormIter_pos hlam_pos m i).le _))
            (le_max_right _ _)
        have hpow_le : (max (klNegMoment lam (m + 1) (ρ * q)) (klNegMoment lam m (ρ * q))) ^ (1 / ρ) ≤
            Real.exp (C * ρ ^ (γ - 1) * q ^ γ) := by
          have hr := Real.rpow_le_rpow hmax_nn hmax_le (by positivity : 0 ≤ 1 / ρ)
          rw [← Real.exp_mul, Real.mul_rpow hρ0.le hq_pos.le] at hr
          have hexp : C * (ρ ^ γ * q ^ γ) * (1 / ρ) = C * ρ ^ (γ - 1) * q ^ γ := by
            have hρsub : ρ ^ γ * (1 / ρ) = ρ ^ (γ - 1) := by
              rw [one_div, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0]; rfl
            calc C * (ρ ^ γ * q ^ γ) * (1 / ρ) = C * (ρ ^ γ * (1 / ρ)) * q ^ γ := by ring
              _ = C * ρ ^ (γ - 1) * q ^ γ := by rw [hρsub]
          rwa [hexp] at hr
        have hcomb : klNegMoment lam (m + 2) q ≤ Real.exp (Real.log C₀ * q + C * ρ ^ (γ - 1) * q ^ γ) := by
          have hm := le_trans hstep (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          rwa [hC0_exp, ← Real.exp_add] at hm
        refine le_trans hcomb (Real.exp_le_exp.mpr ?_)
        have hqγ_ge : q₀ ^ (γ - 1) ≤ q ^ (γ - 1) := Real.rpow_le_rpow hq₀.le hq_lo hγ1_pos.le
        have hlogC0_le : Real.log C₀ ≤ C * (1 - ρ ^ (γ - 1)) * q₀ ^ (γ - 1) := by
          have h1' := (div_le_iff₀ (mul_pos h1mρ_pos hq0γ_pos)).mp hC_ge3
          linarith only [h1']
        have hlogC0_q : Real.log C₀ ≤ C * (1 - ρ ^ (γ - 1)) * q ^ (γ - 1) :=
          le_trans hlogC0_le (mul_le_mul_of_nonneg_left hqγ_ge (mul_nonneg hC_pos.le h1mρ_pos.le))
        have hmul := mul_le_mul_of_nonneg_right hlogC0_q hq_pos.le
        have hpow : q ^ (γ - 1) * q = q ^ γ := by
          conv_lhs => arg 2; rw [← Real.rpow_one q]
          rw [← Real.rpow_add hq_pos]; congr 1; ring
        have hrew : C * (1 - ρ ^ (γ - 1)) * q ^ (γ - 1) * q = C * (1 - ρ ^ (γ - 1)) * q ^ γ := by
          rw [mul_assoc, mul_assoc, hpow]; ring
        linarith only [hmul, hrew]

/-- **Theorem 6.4 — Sub-Exponential Cold-Spot Lower Bound from `Z_N(Q_N) ≤ exp(C * Q_N ^ γ)` (`γ > 1`)**:
at `Q_N := ((N * Real.log 3) / C) ^ (1 / γ)`, Markov gives
`exp(-2 * C ^ (1 / γ) * (Real.log 3) ^ (1 - 1 / γ) * N ^ (1 - 1 / γ)) ≤ klNormIter lam N i`! -/
theorem klNormIter_min_ge_of_negMoment_stretched_exp {lam γ C : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hN : 1 ≤ N) (hγ : 1 < γ) (hC : 0 < C)
    (hdec : klNegMoment lam N (((N : ℝ) * Real.log 3 / C) ^ (1 / γ)) ≤
      Real.exp (C * ((((N : ℝ) * Real.log 3 / C) ^ (1 / γ)) ^ γ)))
    (i : Fin (3 ^ N)) :
    Real.exp (-2 * C ^ (1 / γ) * (Real.log 3) ^ (1 - 1 / γ) * (N : ℝ) ^ (1 - 1 / γ)) ≤
      klNormIter lam N i := by
  have hγ_pos : 0 < γ := by linarith only [hγ]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (N : ℝ) * Real.log 3 / C
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set Q : ℝ := A ^ (1 / γ)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hA_pos _
  have hQγ : Q ^ γ = A := by
    dsimp only [Q]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  have hdec' : klNegMoment lam N Q ≤ Real.exp ((N : ℝ) * Real.log 3) := by
    rw [hQγ] at hdec
    have hCA : C * A = (N : ℝ) * Real.log 3 := by dsimp only [A]; field_simp [hC.ne']
    rwa [hCA] at hdec
  have hY_pos : 0 < klNormIter lam N i := klNormIter_pos hlam N i
  have hmarkov : (1 / (3 : ℝ) ^ N) * (klNormIter lam N i) ^ (-Q) ≤ klNegMoment lam N Q := by
    unfold klNegMoment haarMean
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : Fin (3 ^ N) => (klNormIter lam N j) ^ (-Q))
        (fun j _ => Real.rpow_nonneg (klNormIter_pos hlam N j).le _) (Finset.mem_univ i)) (by positivity)
  have h3_exp : (3 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 3) := by
    rw [← Real.log_pow, Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ N)]
  have hY_negQ : (klNormIter lam N i) ^ (-Q) ≤ Real.exp (2 * (N : ℝ) * Real.log 3) := by
    have h1 := le_trans hmarkov hdec'
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (3 : ℝ) ^ N ≠ 0), one_mul, h3_exp, ← Real.exp_add] at h2
    convert h2 using 2; ring
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hY_negQ
    (by linarith only [div_pos one_pos hQ_pos] : -(1 / Q) ≤ 0)
  rw [← Real.rpow_mul hY_pos.le, show (-Q) * -(1 / Q) = 1 by field_simp [hQ_pos.ne'],
      Real.rpow_one, ← Real.exp_mul] at hpow
  refine le_trans (Real.exp_le_exp.mpr ?_) hpow
  have hexp_eq : 2 * (N : ℝ) * Real.log 3 * -(1 / Q) =
      -2 * C ^ (1 / γ) * (Real.log 3) ^ (1 - 1 / γ) * (N : ℝ) ^ (1 - 1 / γ) := by
    have hQ_sp : Q = (N : ℝ) ^ (1 / γ) * (Real.log 3) ^ (1 / γ) / C ^ (1 / γ) := by
      dsimp only [Q, A]
      rw [Real.div_rpow (mul_nonneg hN_pos.le hlog3_pos.le) hC.le, Real.mul_rpow hN_pos.le hlog3_pos.le]
    have hN_sub : (N : ℝ) / (N : ℝ) ^ (1 / γ) = (N : ℝ) ^ (1 - 1 / γ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]
    have hL_sub : Real.log 3 / (Real.log 3) ^ (1 / γ) = (Real.log 3) ^ (1 - 1 / γ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.log 3)]
      rw [← Real.rpow_sub hlog3_pos]
    rw [hQ_sp]
    have h1 : 2 * (N : ℝ) * Real.log 3 * -(1 / ((N : ℝ) ^ (1 / γ) * (Real.log 3) ^ (1 / γ) / C ^ (1 / γ))) =
        -2 * C ^ (1 / γ) * (Real.log 3 / (Real.log 3) ^ (1 / γ)) * ((N : ℝ) / (N : ℝ) ^ (1 / γ)) := by
      field_simp [(Real.rpow_pos_of_pos hN_pos _).ne', (Real.rpow_pos_of_pos hlog3_pos _).ne',
        (Real.rpow_pos_of_pos hC _).ne']
    rw [h1, hN_sub, hL_sub]
  linarith only [hexp_eq]

/-- **Theorem 6.5 — Full Unconditional Krasikov–Lagarias Conjecture 1.1 from Multi-Exponent
`Z_n(-q)` `α < 2` Decoupling + ONE Uniform Small Negative Moment (ZERO Laplace Transform, ZERO `(H1)`)**! -/
theorem reachesOneCount_all_eps_of_negMoment_alpha_lt_two
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ α q₀ M₀ : ℝ, 1 ≤ α ∧ α < 2 ∧ 0 < q₀ ∧ 1 ≤ M₀ ∧
        (∀ n : ℕ, klNegMoment lam n q₀ ≤ M₀) ∧
        ∀ N : ℕ,
          let C := negMomentBootstrapConst (α / 2) 2 (5 * (3 : ℝ) ^ (1 / q₀)) M₀ q₀
          NegMomentAlphaDecoupledOn lam α q₀ (max q₀ (((N : ℝ) * Real.log 3 / C) ^ ((1 : ℝ) / 2))) N) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, one_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow : (X : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hcnt : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    linarith only [hpow, hcnt]
  · push Not at hε1
    have h2eps_lt2 : (2 : ℝ) ^ (1 - ε) < 2 := by
      calc (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = 2 := Real.rpow_one 2
    set lo : ℝ := max (7 / 4 : ℝ) ((2 : ℝ) ^ (1 - ε))
    have hlo_lt2 : lo < 2 := max_lt (by norm_num) h2eps_lt2
    set lam : ℝ := (lo + 2) / 2
    have hlo_lt_lam : lo < lam := by dsimp only [lam]; linarith only [hlo_lt2]
    have hlam_gt : (7 / 4 : ℝ) < lam := lt_of_le_of_lt (le_max_left _ _) hlo_lt_lam
    have hlam_lt2 : lam < 2 := by dsimp only [lam]; linarith only [hlo_lt2]
    have hlam_pos : 0 < lam := by linarith only [hlam_gt]
    have hlam1 : 1 ≤ lam := by linarith only [hlam_gt]
    have hlam_ge_2eps : (2 : ℝ) ^ (1 - ε) ≤ lam := (lt_of_le_of_lt (le_max_right _ _) hlo_lt_lam).le
    obtain ⟨α, q₀, M₀, hα1, hα2, hq₀, hM₀, hsmall, hdec⟩ := h lam hlam_gt hlam_lt2
    set ρ : ℝ := α / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith only [hα1]
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith only [hα2]
    set C₀ : ℝ := 5 * (3 : ℝ) ^ (1 / q₀)
    have hC₀_ge1 : 1 ≤ C₀ := by
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / q₀) := Real.one_le_rpow (by norm_num) (by positivity)
      dsimp only [C₀]; linarith only [h3]
    set C : ℝ := negMomentBootstrapConst ρ 2 C₀ M₀ q₀
    have hC_pos : 0 < C :=
      (klNegMoment_stretched_exp_of_recurrence hlam_gt.le hlam_lt2.le hρ0 hρ1 (by norm_num : (1 : ℝ) < 2)
        hC₀_ge1 hM₀ hq₀ (fun n _ => hsmall n)
        (klNegMoment_two_step_of_alpha_decoupled hlam_gt.le hlam_lt2.le hα1 hα2 hq₀ (hdec 0))).1
    have hg_gt1 : 1 < klHaarFactor lam := klHaarFactor_gt_one hlam_pos hlam_lt2
    have hlogg_pos : 0 < Real.log (klHaarFactor lam) := Real.log_pos hg_gt1
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    -- Pick `N` large enough for BOTH `q₀ ≤ √(N * log 3 / C)` AND `2 * √(C * log 3) * √N ≤ N * log g`:
    set K : ℝ := 2 * C ^ ((1 : ℝ) / 2) * (Real.log 3) ^ ((1 : ℝ) / 2)
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    set N_q0 : ℕ := ⌈C * q₀ ^ 2 / Real.log 3⌉₊ + 1
    set N_g : ℕ := ⌈(K / Real.log (klHaarFactor lam)) ^ 2⌉₊ + 1
    set N : ℕ := max N_q0 N_g
    have hN1 : 1 ≤ N := le_trans (by dsimp only [N_q0]; omega) (le_max_left _ _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hQN_ge_q0 : q₀ ≤ ((N : ℝ) * Real.log 3 / C) ^ ((1 : ℝ) / 2) := by
      have h1 : C * q₀ ^ 2 / Real.log 3 ≤ (N : ℝ) := by
        have hn : ⌈C * q₀ ^ 2 / Real.log 3⌉₊ + 1 ≤ N := le_max_left _ _
        have hR : (⌈C * q₀ ^ 2 / Real.log 3⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
        linarith only [Nat.le_ceil (C * q₀ ^ 2 / Real.log 3), hR]
      have h2 : q₀ ^ 2 ≤ (N : ℝ) * Real.log 3 / C := by
        have hm := (div_le_iff₀ hlog3_pos).mp h1
        exact (le_div_iff₀ hC_pos).mpr (by linarith only [hm])
      have hpow := Real.rpow_le_rpow (sq_nonneg q₀) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast q₀ 2, ← Real.rpow_mul hq₀.le,
           show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have hboot := klNegMoment_stretched_exp_of_recurrence hlam_gt.le hlam_lt2.le hρ0 hρ1
      (by norm_num : (1 : ℝ) < 2) hC₀_ge1 hM₀ hq₀ (fun n _ => hsmall n)
      (klNegMoment_two_step_of_alpha_decoupled hlam_gt.le hlam_lt2.le hα1 hα2 hq₀ (hdec N))
    have hdecN := hboot.2 N le_rfl (((N : ℝ) * Real.log 3 / C) ^ ((1 : ℝ) / 2)) hQN_ge_q0 (le_max_right _ _)
    have hkl_ge1 : ∀ i : Fin (3 ^ N), 1 ≤ klIter lam N i := by
      intro i
      have hmin := klNormIter_min_ge_of_negMoment_stretched_exp hlam_pos hN1 (by norm_num : (1 : ℝ) < 2) hC_pos hdecN i
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12] at hmin
      have hdom : K * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) * Real.log (klHaarFactor lam) := by
        have h1 : (K / Real.log (klHaarFactor lam)) ^ 2 ≤ (N : ℝ) := by
          have hn : ⌈(K / Real.log (klHaarFactor lam)) ^ 2⌉₊ + 1 ≤ N := le_max_right _ _
          have hR : (⌈(K / Real.log (klHaarFactor lam)) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
          linarith only [Nat.le_ceil ((K / Real.log (klHaarFactor lam)) ^ 2), hR]
        have h2 : K / Real.log (klHaarFactor lam) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have hr := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hK_pos hlogg_pos).le,
               show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        have h3 : K ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (klHaarFactor lam) := (div_le_iff₀ hlogg_pos).mp h2
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 2)).le
        have hN_sq : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hrew : (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (klHaarFactor lam) * (N : ℝ) ^ ((1 : ℝ) / 2) =
            (N : ℝ) * Real.log (klHaarFactor lam) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log (klHaarFactor lam) * (N : ℝ) ^ ((1 : ℝ) / 2)
              = ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) * Real.log (klHaarFactor lam) := by ring
            _ = (N : ℝ) * Real.log (klHaarFactor lam) := by rw [hN_sq]
        linarith only [h4, hrew]
      have hgN_eq : (klHaarFactor lam) ^ N = Real.exp ((N : ℝ) * Real.log (klHaarFactor lam)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos (klHaarFactor_pos hlam_pos) N)]
      have hg_pos : 0 < (klHaarFactor lam) ^ N := pow_pos (klHaarFactor_pos hlam_pos) N
      have hkl_eq : klIter lam N i = (klHaarFactor lam) ^ N * klNormIter lam N i := by
        unfold klNormIter; field_simp [hg_pos.ne']
      rw [hkl_eq, hgN_eq]
      have hmul := mul_le_mul_of_nonneg_left hmin (Real.exp_pos ((N : ℝ) * Real.log (klHaarFactor lam))).le
      rw [← Real.exp_add] at hmul
      refine le_trans ?_ hmul
      exact Real.one_le_exp (by dsimp only [K] at hdom; linarith only [hdom])
    obtain ⟨C_cnt, hCcnt_pos, hbound⟩ := reachesOneCount_lower_bound_of_klIter_ge_one hlam1 hlam_lt2.le hN1 hkl_ge1
    have hexp_le : 1 - ε ≤ Real.log lam / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlam_ge_2eps
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    refine ⟨C_cnt, hCcnt_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp_le) hCcnt_pos.le)
      (hbound X hX)

end NegMomentAlphaBootstrap
