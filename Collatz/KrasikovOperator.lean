module

public import Collatz.KrasikovLagarias

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Policy-Free `3`-Adic Transfer Operator `L_λ`, Spectral Criteria, and Conditional Laplace Reduction

This module formalizes §3 of `research/novel_descent_techniques.md` directly on top of
`Collatz.KrasikovLagarias` (`krasikov_lagarias_thm21`), using purely elementary finite sums
(zero `MeasureTheory`) and strictly standard Lean foundations (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Policy-Free Linear Transfer Operator `klLinearStep` & Exact Finite-Level `klMinOp` Bridge**:
   - `klLinearStep lam` maps functions on `Fin (3 ^ n)` (locally constant mod `3 ^ (n + 1)` on
     `Ω = 2 + 3ℤ_3`) to `Fin (3 ^ (n + 1))`, with exact rational specialization `klTwoStep` at
     `lam = 2` (`weights = (1/4, 3/4, 3/2)`).
   - `klMinOp hk lam` is the finite-level nonlinear Krasikov–Lagarias operator (definitionally
     matching `krasikov_lagarias_thm21`, and specializing to `klOpTwo` at `lam = 2`).
   - `klMinOp_eq_min_klLinearStep` (Theorem 3.1(1)): exact identification of `(T_λ^{(k)} c)_i`
     with the minimum of `klLinearStep lam c` over the 3 lifts `i + s * 3^(k-1)` (`s ∈ {0, 1, 2}`).
   - `klMinOp_lift_eq_klLinearStep`: for `k ≥ m + 2`, `klMinOp hk lam (lift f) = lift (klLinearStep lam f)`.

2. **Exact Haar Expectation, Critical `L^2 = 1`, Subcritical `L^{3/2} < 1`, and `λ`-Comparison**:
   - `haarMean_klLinearStep`: `haarMean (klLinearStep lam f) = klHaarFactor lam * haarMean f`.
   - `klHaarFactor_two : klHaarFactor 2 = 1` and `klHaarFactor_gt_one : 1 < klHaarFactor lam` for
     every `lam ∈ [1, 2)` (proved via 2-line AM–GM from `3^3 = 27 < 32 = 2^5`).
   - `klTwo_branching_L2_eq_one` (`= 1`) and `klTwo_branching_L32_lt_one` (`< 1`).
   - `klOpTwo_ge_mul_klMinOp` (proving `lim γ_k = 1 → ρ_∞(2) = 1`) and
     `klMinOp_ge_weighted_klOpTwo_add_next4` (`p * klOpTwo + q * (c ∘ next4) ≤ klMinOp lam` with
     `p + q > 1` for every `lam ∈ (1, 2)`).

3. **Direct `ReachesOne` Bridge & Cesàro Divergence Criterion (Corollary 3.2)**:
   - `reachesOneCount_lower_bound_of_klMinOp_subeig` & `reachesOneCount_lower_bound_of_klIter_ge_one`:
     any positive sub-eigenvector of `klMinOp hk lam` — or any depth `n ≥ 1` with `1 ≤ klIter lam n`
     — unconditionally yields `∃ C > 0, ∀ X ≥ 1, C * X^(log_2 lam) ≤ reachesOneCount X` via
     `KrasikovLagarias.krasikov_lagarias_thm21`.
   - `klTwoCesaro_spectral_lower_bound` & `rho_two_eq_one_of_cesaro_divergence`: if
     `∀ B, ∃ n ≥ 1, ∀ i, B ≤ klCesaroSum 2 n i`, then `ρ_∞(2) = 1` (both sub-eigenvector and
     iterated-infimum forms).

4. **All-Negative-Moments Criterion (Corollary 3.3)**:
   - `rho_two_eq_one_of_all_neg_moments`: uniform boundedness of all negative moments of `klTwoIter n`
     implies `ρ_∞(2) = 1`.
   - `reachesOneCount_lower_bound_of_norm_neg_moment` & `reachesOneCount_all_eps_of_norm_all_neg_moments`:
     for `lam ∈ (1, 2)`, bounding EVEN ONE negative moment `s > log 3 / log (klHaarFactor lam)` of
     the normalized cascade `klNormIter lam n = klIter lam n / (klHaarFactor lam)^n` unconditionally
     forces `min_i (klIter lam n i) → +∞` and yields `reachesOneCount X ≥ C * X^(log_2 lam)` (and
     hence `∀ ε > 0, reachesOneCount X ≥ C * X^(1 - ε)` with zero flat-plateau gap!).

5. **Conditional Laplace Negative-Association Reduction (Theorem 3.4 — Explicit Hypotheses)**:
   - Explicit parameter predicates `LaplaceUniformTail` `(H1)` and `LaplaceNegAssoc` `(H2)` on
     `klNormIter lam n` (specializing to `klTwoIter n` at `lam = 2`).
   - `laplace_stretched_exp_decay_of_H1_H2`: strong induction on `n` at `β = 1/4` proving
     `klLaplace lam n t ≤ exp(-c * t^(1/4))` uniformly for all `lam ∈ [7/4, 2]`, `n ≥ 0`, `t ≥ t₀`.
   - `neg_moments_bounded_of_stretched_exp_laplace`: purely finite-sum dyadic bound proving uniform
     boundedness of ALL negative moments `haarMean ((klNormIter lam n)^(-s)) ≤ M` (zero `Gamma`!).
   - `rho_two_eq_one_of_laplace_H1_H2`, `reachesOneCount_lower_bound_of_laplace_H1_H2`, and
     `reachesOneCount_all_eps_of_laplace_H1_H2`: end-to-end conditional reduction from `(H1) ∧ (H2)`
     to `∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * (X : ℝ)^(1 - ε) ≤ (reachesOneCount X : ℝ)`.

> **Epistemic Note**: While `lim_{k → ∞} γ_k = 1 → ρ_∞(2) = 1` is proved unconditionally in 3 lines,
> passing from `ρ_∞(2) = 1` back to `∀ lam < 2, ρ_∞(lam) > 1` requires ruling out a flat plateau
> `ρ_∞(lam) = 1` on `[lam_∞, 2]`. Formulating Corollaries 3.2–3.3 and Theorem 3.4 on both `lam = 2`
> (yielding `ρ_∞(2) = 1`) and the normalized cascade `klNormIter lam` for `lam ∈ [7/4, 2)` (where
> `klHaarFactor lam > 1` strictly) eliminates that subtlety completely and yields a 100% gap-free
> machine-checked reduction to `reachesOneCount X ≥ C * X^(1 - ε)`.
-/

@[expose] public section

/-!
## 1. Policy-Free Linear Transfer Operator `klLinearStep` and Finite-Level `klMinOp` Bridge
-/

/-- The exact exponent `α = log_2 3 = Real.log 3 / Real.log 2`. -/
noncomputable def klAlpha : ℝ :=
  Real.log 3 / Real.log 2

/-- The finite-level nonlinear Krasikov–Lagarias operator `T_λ^{(k)}` on `Fin (3 ^ (k - 1)) → ℝ`,
definitionally identical to the right-hand side of `KrasikovLagarias.krasikov_lagarias_thm21`. -/
noncomputable def klMinOp {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
  (if i.val % 3 = 0 then
    lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
  else 0) +
  (if i.val % 3 = 2 then
    lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
  else 0)

/-- The policy-free `3`-adic linear transfer operator `L_λ` mapping a locally constant function on
`Fin (3 ^ n)` (`mod 3 ^ (n + 1)`) to `Fin (3 ^ (n + 1))` (`mod 3 ^ (n + 2)`). -/
noncomputable def klLinearStep (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (n + 1))) : ℝ :=
  lam ^ (-2 : ℝ) * f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
  (if i.val % 3 = 0 then
    lam ^ (klAlpha - 2) * f ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  else 0) +
  (if i.val % 3 = 2 then
    lam ^ (klAlpha - 1) * f ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  else 0)

/-- Exact rational-weight specialization of `klLinearStep` at `lam = 2` (`weights = 1/4, 3/4, 3/2`). -/
noncomputable def klTwoStep {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  (1 / 4 : ℝ) * f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ +
  (if i.val % 3 = 0 then
    (3 / 4 : ℝ) * f ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  else 0) +
  (if i.val % 3 = 2 then
    (3 / 2 : ℝ) * f ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  else 0)

/-- Natural `3`-adic lift of a locally constant function from `Fin (3 ^ m)` to `Fin (3 ^ n)` (`m ≤ n`). -/
def liftFun {m n : ℕ} (_hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ) (i : Fin (3 ^ n)) : ℝ :=
  f ⟨i.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩

/-- Iterated linear transfer operator `L_λ^n 1` on `Fin (3 ^ n)`. -/
noncomputable def klIter (lam : ℝ) : (n : ℕ) → (Fin (3 ^ n) → ℝ)
  | 0 => fun _ => 1
  | n + 1 => klLinearStep lam (klIter lam n)

/-- Exact rational iterated `λ = 2` cascade `X_n = L_2^n 1` on `Fin (3 ^ n)`. -/
noncomputable def klTwoIter : (n : ℕ) → (Fin (3 ^ n) → ℝ)
  | 0 => fun _ => 1
  | n + 1 => klTwoStep (klTwoIter n)

/-- Cesàro cumulative sum `F_{n+1}(λ) = ∑_{j=0}^n L_λ^j 1` on `Fin (3 ^ n)`, defined recursively by
`F_1 = 1`, `F_{n+2} = 1 + L_λ F_{n+1}`. -/
noncomputable def klCesaroSum (lam : ℝ) : (n : ℕ) → (Fin (3 ^ n) → ℝ)
  | 0 => fun _ => 1
  | n + 1 => fun i => 1 + klLinearStep lam (klCesaroSum lam n) i

/-- Exact Haar expectation on `Fin (3 ^ n)` (normalized uniform probability measure on `Ω / 3^(n+1)`). -/
noncomputable def haarMean {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  (1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), f i

/-- Exact Haar eigenvalue factor `g(λ) = λ^{-2} + (1/3) λ^{α-2} + (1/3) λ^{α-1}` of `L_λ`. -/
noncomputable def klHaarFactor (lam : ℝ) : ℝ :=
  lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (klAlpha - 2) + (1 / 3 : ℝ) * lam ^ (klAlpha - 1)

/-- Normalized mean-`1` multiplicative cascade `Ỹ_n(λ) = (L_λ^n 1) / g(λ)^n` on `Fin (3 ^ n)`. -/
noncomputable def klNormIter (lam : ℝ) (n : ℕ) (i : Fin (3 ^ n)) : ℝ :=
  klIter lam n i / (klHaarFactor lam) ^ n

section TransferOperatorCore

theorem klAlpha_gt_three_halves : (3 / 2 : ℝ) < klAlpha := by
  unfold klAlpha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2]
  have hpow : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem klAlpha_lt_five_thirds : klAlpha < (5 / 3 : ℝ) := by
  unfold klAlpha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem klAlpha_gt_one : (1 : ℝ) < klAlpha :=
  lt_trans (by norm_num) klAlpha_gt_three_halves

theorem klAlpha_lt_two : klAlpha < 2 :=
  lt_trans klAlpha_lt_five_thirds (by norm_num)

theorem two_rpow_klAlpha : (2 : ℝ) ^ klAlpha = 3 := by
  unfold klAlpha
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hmul : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := mul_div_cancel₀ _ hlog2
  rw [hmul, Real.exp_log (by norm_num)]

theorem two_rpow_neg_two : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem two_rpow_klAlpha_sub_two : (2 : ℝ) ^ (klAlpha - 2) = 3 / 4 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_klAlpha]
  norm_num

theorem two_rpow_klAlpha_sub_one : (2 : ℝ) ^ (klAlpha - 1) = 3 / 2 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_klAlpha, Real.rpow_one]

theorem klMinOp_two_eq_klOpTwo {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) :
    klMinOp hk 2 c = klOpTwo hk c := by
  funext i
  unfold klMinOp klOpTwo
  have h1 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := two_rpow_neg_two
  have h2 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 2) = 3 / 4 := two_rpow_klAlpha_sub_two
  have h3 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 1) = 3 / 2 := two_rpow_klAlpha_sub_one
  rw [h1, h2, h3]

theorem klLinearStep_two_eq_klTwoStep {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    klLinearStep 2 f = klTwoStep f := by
  funext i
  unfold klLinearStep klTwoStep
  rw [two_rpow_neg_two, two_rpow_klAlpha_sub_two, two_rpow_klAlpha_sub_one]

theorem klIter_two_eq_klTwoIter (n : ℕ) : klIter 2 n = klTwoIter n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [klIter, klTwoIter, ih, klLinearStep_two_eq_klTwoStep]

theorem klLinearStep_mono {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {f g : Fin (3 ^ n) → ℝ}
    (hfg : ∀ i, f i ≤ g i) (i : Fin (3 ^ (n + 1))) :
    klLinearStep lam f i ≤ klLinearStep lam g i := by
  unfold klLinearStep
  have hw4 : 0 ≤ lam ^ (-2 : ℝ) := le_of_lt (Real.rpow_pos_of_pos hlam _)
  have hw1 : 0 ≤ lam ^ (klAlpha - 2) := le_of_lt (Real.rpow_pos_of_pos hlam _)
  have hw3 : 0 ≤ lam ^ (klAlpha - 1) := le_of_lt (Real.rpow_pos_of_pos hlam _)
  have h1 := mul_le_mul_of_nonneg_left
    (hfg ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) hw4
  have h2 :
      (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * f ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) ≤
      (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * g ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg _) hw1
    · exact le_rfl
  have h3 :
      (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * f ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) ≤
      (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * g ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg _) hw3
    · exact le_rfl
  linarith

theorem klLinearStep_add (lam : ℝ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klLinearStep lam (fun j => f j + g j) i = klLinearStep lam f i + klLinearStep lam g i := by
  unfold klLinearStep
  split_ifs <;> ring

theorem klLinearStep_const_mul (lam c : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klLinearStep lam (fun j => c * f j) i = c * klLinearStep lam f i := by
  unfold klLinearStep
  split_ifs <;> ring

theorem klLinearStep_liftFun (lam : ℝ) {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ)
    (i : Fin (3 ^ (n + 1))) :
    klLinearStep lam (liftFun hmn f) i =
      liftFun (Nat.add_le_add_right hmn 1) (klLinearStep lam f) i := by
  unfold klLinearStep liftFun
  have hdvd : 3 ^ m ∣ 3 ^ n := Nat.pow_dvd_pow 3 hmn
  have hdvd1 : 3 ^ (m + 1) ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (Nat.add_le_add_right hmn 1)
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hmod3 : (i.val % 3 ^ (m + 1)) % 3 = i.val % 3 := Nat.mod_mod_of_dvd i.val h3dvd
  have hdiv3 : (i.val % 3 ^ (m + 1)) / 3 = (i.val / 3) % 3 ^ m := by
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
    rw [hpow]
    have hsplit : i.val = 3 * (i.val / (3 * 3 ^ m) * 3 ^ m) + i.val % (3 * 3 ^ m) := by
      have h1 := Nat.div_add_mod i.val (3 * 3 ^ m)
      nlinarith
    have hdiv_i : i.val / 3 = i.val / (3 * 3 ^ m) * 3 ^ m + (i.val % (3 * 3 ^ m)) / 3 := by
      conv_lhs => rw [hsplit]
      rw [Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv_i, Nat.mul_add_mod_self_right]
    symm
    apply Nat.mod_eq_of_lt
    have hlt : i.val % (3 * 3 ^ m) < 3 * 3 ^ m := Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by linarith)
  have hnext : ((4 * i.val + 2) % 3 ^ n) % 3 ^ m = (4 * (i.val % 3 ^ (m + 1)) + 2) % 3 ^ m := by
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hpow : 3 ^ m ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ m)
    have hmodm : (i.val % 3 ^ (m + 1)) % 3 ^ m = i.val % 3 ^ m := Nat.mod_mod_of_dvd _ hpow
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (i.val % 3 ^ (m + 1))), Nat.mul_mod 4, hmodm]
  have hr1 : ((4 * (i.val / 3)) % 3 ^ n) % 3 ^ m = (4 * ((i.val % 3 ^ (m + 1)) / 3)) % 3 ^ m := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.mul_mod, Nat.mul_mod 4 ((i.val / 3) % 3 ^ m),
        Nat.mod_mod]
  have hr3 : ((2 * (i.val / 3) + 1) % 3 ^ n) % 3 ^ m =
      (2 * ((i.val % 3 ^ (m + 1)) / 3) + 1) % 3 ^ m := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.add_mod, Nat.mul_mod,
        Nat.add_mod (2 * ((i.val / 3) % 3 ^ m)), Nat.mul_mod 2, Nat.mod_mod]
  have hf_next : (⟨((4 * i.val + 2) % 3 ^ n) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) =
      ⟨(4 * (i.val % 3 ^ (m + 1)) + 2) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ := Fin.ext hnext
  have hf_r1 : (⟨((4 * (i.val / 3)) % 3 ^ n) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) =
      ⟨(4 * ((i.val % 3 ^ (m + 1)) / 3)) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ := Fin.ext hr1
  have hf_r3 : (⟨((2 * (i.val / 3) + 1) % 3 ^ n) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ : Fin (3 ^ m)) =
      ⟨(2 * ((i.val % 3 ^ (m + 1)) / 3) + 1) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ := Fin.ext hr3
  simp only [hmod3, hf_next, hf_r1, hf_r3]

theorem klIter_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin (3 ^ n)) :
    0 < klIter lam n i := by
  induction n with
  | zero => simp [klIter]
  | succ n ih =>
    unfold klIter klLinearStep
    have hw4 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hw1 : 0 < lam ^ (klAlpha - 2) := Real.rpow_pos_of_pos hlam _
    have hw3 : 0 < lam ^ (klAlpha - 1) := Real.rpow_pos_of_pos hlam _
    have h0 : 0 < lam ^ (-2 : ℝ) * klIter lam n ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ :=
      mul_pos hw4 (ih _)
    have h1 : 0 ≤ (if i.val % 3 = 0 then lam ^ (klAlpha - 2) * klIter lam n ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
      split_ifs
      · exact le_of_lt (mul_pos hw1 (ih _))
      · exact le_rfl
    have h2 : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * klIter lam n ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ else 0) := by
      split_ifs
      · exact le_of_lt (mul_pos hw3 (ih _))
      · exact le_rfl
    linarith

theorem klCesaroSum_ge_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin (3 ^ n)) :
    1 ≤ klCesaroSum lam n i := by
  induction n with
  | zero => simp [klCesaroSum]
  | succ n ih =>
    unfold klCesaroSum
    have hstep_nn : 0 ≤ klLinearStep lam (klCesaroSum lam n) i := by
      have h0 : ∀ j, (0 : ℝ) ≤ klCesaroSum lam n j := fun j => le_trans zero_le_one (ih j)
      have hmono := klLinearStep_mono hlam h0 i
      have hzero : klLinearStep lam (fun _ => (0 : ℝ)) i = 0 := by
        unfold klLinearStep; simp
      linarith
    linarith

/-- Exact Cesàro telescoping recurrence: `L_λ F_{n+1} = lift F_{n+1} - 1 + L_λ^{n+1} 1`. -/
theorem klCesaroSum_recurrence (lam : ℝ) (n : ℕ) (i : Fin (3 ^ (n + 1))) :
    klLinearStep lam (klCesaroSum lam n) i =
      liftFun (Nat.le_succ n) (klCesaroSum lam n) i - 1 + klIter lam (n + 1) i := by
  induction n with
  | zero =>
    have h0 : klCesaroSum lam 0 = klIter lam 0 := rfl
    have hlift : liftFun (Nat.le_succ 0) (klCesaroSum lam 0) i = 1 := rfl
    rw [hlift, h0]
    simp only [klIter]
    ring
  | succ n ih =>
    have hrec : klCesaroSum lam (n + 1) =
        fun j => (1 : ℝ) + klLinearStep lam (klCesaroSum lam n) j := rfl
    have hstep1 : klLinearStep lam (klCesaroSum lam (n + 1)) i =
        klLinearStep lam (fun _ => (1 : ℝ)) i +
          klLinearStep lam (klLinearStep lam (klCesaroSum lam n)) i := by
      rw [hrec]
      exact klLinearStep_add lam (fun _ => (1 : ℝ)) (klLinearStep lam (klCesaroSum lam n)) i
    have hinner :
        klLinearStep lam (klLinearStep lam (klCesaroSum lam n)) i =
          klLinearStep lam (fun j => liftFun (Nat.le_succ n) (klCesaroSum lam n) j +
            (klIter lam (n + 1) j - 1)) i := by
      congr 1; funext j; linarith [ih j]
    have hsplit2 :
        klLinearStep lam (fun j => liftFun (Nat.le_succ n) (klCesaroSum lam n) j +
            (klIter lam (n + 1) j - 1)) i =
          klLinearStep lam (liftFun (Nat.le_succ n) (klCesaroSum lam n)) i +
            klLinearStep lam (fun j => klIter lam (n + 1) j + (-1 : ℝ)) i := by
      have hsub : (fun j => liftFun (Nat.le_succ n) (klCesaroSum lam n) j + (klIter lam (n + 1) j - 1)) =
          (fun j => liftFun (Nat.le_succ n) (klCesaroSum lam n) j + (klIter lam (n + 1) j + (-1 : ℝ))) := by
        funext j; ring
      rw [hsub]
      exact klLinearStep_add lam _ _ i
    have hsplit3 :
        klLinearStep lam (fun j => klIter lam (n + 1) j + (-1 : ℝ)) i =
          klLinearStep lam (klIter lam (n + 1)) i + (-1 : ℝ) * klLinearStep lam (fun _ => (1 : ℝ)) i := by
      rw [klLinearStep_add]
      congr 1
      have hneg : (fun _ : Fin (3 ^ (n + 1)) => (-1 : ℝ)) = fun _ => (-1 : ℝ) * (1 : ℝ) := by
        funext _; ring
      rw [hneg, klLinearStep_const_mul]
    have hlift_cs :
        klLinearStep lam (liftFun (Nat.le_succ n) (klCesaroSum lam n)) i =
          liftFun (Nat.le_succ (n + 1)) (klCesaroSum lam (n + 1)) i - 1 := by
      rw [klLinearStep_liftFun]
      dsimp only [liftFun, klCesaroSum]
      ring
    have hiter_succ : klLinearStep lam (klIter lam (n + 1)) i = klIter lam (n + 2) i := rfl
    linarith

/-- Exact 3-lift modular bijection for `D1` (`r1`): as `s ∈ {0, 1, 2}` varies,
`(4 * ((i + s * 3^(k-1)) / 3)) % 3^(k-1)` visits the exact 3 lifts `{r1 k i + t * 3^(k-2)}`. -/
private theorem liftMin3_eq_min_r1_lifts {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) (_hi0 : i.val % 3 = 0) :
    liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ =
      min (c ⟨(4 * (i.val / 3)) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)
        (min (c ⟨(4 * ((i.val + 3 ^ (k - 1)) / 3)) % 3 ^ (k - 1),
                Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)
             (c ⟨(4 * ((i.val + 2 * 3 ^ (k - 1)) / 3)) % 3 ^ (k - 1),
                Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)) := by
  set M := 3 ^ (k - 2)
  have hpow : 3 * M = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hM_pos : 0 < M := pow_pos (by decide) (k - 2)
  set r := r1 k i.val
  have hr_lt : r < M := r1_lt k i.val
  set x0 := (4 * (i.val / 3)) % (3 * M)
  have hx0_mod : x0 % M = r := by
    dsimp only [x0, r, r1, M]
    exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ 3)
  set t0 := x0 / M
  have ht0_lt : t0 < 3 := by
    have hx0_lt : x0 < 3 * M := Nat.mod_lt _ (by omega)
    exact (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
  have hx0_eq : x0 = r + t0 * M := by
    have hdm := Nat.div_add_mod x0 M
    rw [hx0_mod, Nat.mul_comm, Nat.add_comm] at hdm
    exact hdm.symm
  have ht0_cases : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht0_lt) with h1 | h2
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h0 | h1'
      · exact Or.inl (Nat.lt_one_iff.mp h0)
      · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr h2)
  have hdiv1 : (i.val + 3 ^ (k - 1)) / 3 = i.val / 3 + M := by
    conv_lhs => arg 1; arg 2; rw [← hpow]
    exact Nat.add_mul_div_left _ _ (by decide : 0 < 3)
  have hdiv2 : (i.val + 2 * 3 ^ (k - 1)) / 3 = i.val / 3 + 2 * M := by
    conv_lhs => arg 1; arg 2; arg 2; rw [← hpow]
    rw [show 2 * (3 * M) = 3 * (2 * M) by omega]
    exact Nat.add_mul_div_left _ _ (by decide : 0 < 3)
  have hshift1 : (4 * ((i.val + 3 ^ (k - 1)) / 3)) % (3 * M) = r + ((t0 + 1) % 3) * M := by
    rw [hdiv1, Nat.mul_add]
    have hmod : (4 * (i.val / 3) + 4 * M) % (3 * M) = (x0 + M) % (3 * M) := by
      rw [show 4 * (i.val / 3) + 4 * M = (4 * (i.val / 3) + M) + 3 * M by omega,
          Nat.add_mod_right, Nat.add_mod (4 * (i.val / 3)),
          show (4 * (i.val / 3)) % (3 * M) = x0 from rfl,
          Nat.mod_eq_of_lt (by omega : M < 3 * M)]
    rw [hmod, hx0_eq]
    rcases ht0_cases with h | h | h <;> rw [h]
    · simp only [zero_mul, add_zero, zero_add, Nat.mod_eq_of_lt (by decide : 1 < 3), one_mul]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [one_mul, Nat.mod_eq_of_lt (by decide : 2 < 3)]
      rw [show r + M + M = r + 2 * M by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [Nat.mod_self, zero_mul, add_zero]
      rw [show r + 2 * M + M = r + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hshift2 : (4 * ((i.val + 2 * 3 ^ (k - 1)) / 3)) % (3 * M) = r + ((t0 + 2) % 3) * M := by
    rw [hdiv2, Nat.mul_add]
    have hmod : (4 * (i.val / 3) + 4 * (2 * M)) % (3 * M) = (x0 + 2 * M) % (3 * M) := by
      rw [show 4 * (i.val / 3) + 4 * (2 * M) = (4 * (i.val / 3) + 2 * M) + 2 * (3 * M) by omega,
          Nat.add_mul_mod_self_right, Nat.add_mod (4 * (i.val / 3)),
          show (4 * (i.val / 3)) % (3 * M) = x0 from rfl,
          Nat.mod_eq_of_lt (by omega : 2 * M < 3 * M)]
    rw [hmod, hx0_eq]
    rcases ht0_cases with h | h | h <;> rw [h]
    · simp only [zero_mul, add_zero, zero_add, Nat.mod_eq_of_lt (by decide : 2 < 3)]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [one_mul, Nat.mod_self, zero_mul, add_zero]
      rw [show r + M + 2 * M = r + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [show (2 + 2) % 3 = 1 by decide, one_mul]
      rw [show r + 2 * M + 2 * M = (r + M) + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have ht0_mul_lt : ∀ u : ℕ, u < 3 → r + u * M < 3 ^ (k - 1) := by
    intro u hu
    have h1 : u * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
    omega
  have h0_fin : (⟨(4 * (i.val / 3)) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ :
      Fin (3 ^ (k - 1))) = ⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hx0_eq
  have h1_fin : (⟨(4 * ((i.val + 3 ^ (k - 1)) / 3)) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hshift1
  have h2_fin : (⟨(4 * ((i.val + 2 * 3 ^ (k - 1)) / 3)) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hshift2
  rw [h0_fin, h1_fin, h2_fin]
  have hlm : liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ =
      min (c ⟨r, by omega⟩) (min (c ⟨r + M, by omega⟩) (c ⟨r + 2 * M, by omega⟩)) := rfl
  rw [hlm]
  rcases ht0_cases with h | h | h
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h]; simp)
    have hb : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + M, by omega⟩ := Fin.ext (by dsimp only; rw [h]; simp)
    have hc : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + 2 * M, by omega⟩ := Fin.ext (by dsimp only; rw [h])
    rw [ha, hb, hc]
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r + M, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h]; simp)
    have hb : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + 2 * M, by omega⟩ := Fin.ext (by dsimp only; rw [h])
    have hc : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    rw [ha, hb, hc]; ac_rfl
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r + 2 * M, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h])
    have hb : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    have hc : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + M, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    rw [ha, hb, hc]; ac_rfl

/-- Exact 3-lift modular bijection for `D3` (`r3`): as `s ∈ {0, 1, 2}` varies,
`(2 * ((i + s * 3^(k-1)) / 3) + 1) % 3^(k-1)` visits the exact 3 lifts `{r3 k i + t * 3^(k-2)}`. -/
private theorem liftMin3_eq_min_r3_lifts {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ =
      min (c ⟨(2 * (i.val / 3) + 1) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)
        (min (c ⟨(2 * ((i.val + 3 ^ (k - 1)) / 3) + 1) % 3 ^ (k - 1),
                Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)
             (c ⟨(2 * ((i.val + 2 * 3 ^ (k - 1)) / 3) + 1) % 3 ^ (k - 1),
                Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩)) := by
  set M := 3 ^ (k - 2)
  have hpow : 3 * M = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hM_pos : 0 < M := pow_pos (by decide) (k - 2)
  set r := r3 k i.val
  have hr_lt : r < M := r3_lt k i.val
  set x0 := (2 * (i.val / 3) + 1) % (3 * M)
  have hx0_mod : x0 % M = r := by
    dsimp only [x0, r, r3, M]
    exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ 3)
  set t0 := x0 / M
  have ht0_lt : t0 < 3 := by
    have hx0_lt : x0 < 3 * M := Nat.mod_lt _ (by omega)
    exact (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
  have hx0_eq : x0 = r + t0 * M := by
    have hdm := Nat.div_add_mod x0 M
    rw [hx0_mod, Nat.mul_comm, Nat.add_comm] at hdm
    exact hdm.symm
  have ht0_cases : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht0_lt) with h1 | h2
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h0 | h1'
      · exact Or.inl (Nat.lt_one_iff.mp h0)
      · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr h2)
  have hdiv1 : (i.val + 3 ^ (k - 1)) / 3 = i.val / 3 + M := by
    conv_lhs => arg 1; arg 2; rw [← hpow]
    exact Nat.add_mul_div_left _ _ (by decide : 0 < 3)
  have hdiv2 : (i.val + 2 * 3 ^ (k - 1)) / 3 = i.val / 3 + 2 * M := by
    conv_lhs => arg 1; arg 2; arg 2; rw [← hpow]
    rw [show 2 * (3 * M) = 3 * (2 * M) by omega]
    exact Nat.add_mul_div_left _ _ (by decide : 0 < 3)
  have hshift1 : (2 * ((i.val + 3 ^ (k - 1)) / 3) + 1) % (3 * M) = r + ((t0 + 2) % 3) * M := by
    rw [hdiv1]
    have hmod : (2 * (i.val / 3 + M) + 1) % (3 * M) = (x0 + 2 * M) % (3 * M) := by
      rw [show 2 * (i.val / 3 + M) + 1 = (2 * (i.val / 3) + 1) + 2 * M by omega,
          Nat.add_mod (2 * (i.val / 3) + 1),
          show (2 * (i.val / 3) + 1) % (3 * M) = x0 from rfl,
          Nat.mod_eq_of_lt (by omega : 2 * M < 3 * M)]
    rw [hmod, hx0_eq]
    rcases ht0_cases with h | h | h <;> rw [h]
    · simp only [zero_mul, add_zero, zero_add, Nat.mod_eq_of_lt (by decide : 2 < 3)]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [one_mul, Nat.mod_self, zero_mul, add_zero]
      rw [show r + M + 2 * M = r + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [show (2 + 2) % 3 = 1 by decide, one_mul]
      rw [show r + 2 * M + 2 * M = (r + M) + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hshift2 : (2 * ((i.val + 2 * 3 ^ (k - 1)) / 3) + 1) % (3 * M) = r + ((t0 + 1) % 3) * M := by
    rw [hdiv2]
    have hmod : (2 * (i.val / 3 + 2 * M) + 1) % (3 * M) = (x0 + M) % (3 * M) := by
      rw [show 2 * (i.val / 3 + 2 * M) + 1 = ((2 * (i.val / 3) + 1) + M) + 3 * M by omega,
          Nat.add_mod_right, Nat.add_mod (2 * (i.val / 3) + 1),
          show (2 * (i.val / 3) + 1) % (3 * M) = x0 from rfl,
          Nat.mod_eq_of_lt (by omega : M < 3 * M)]
    rw [hmod, hx0_eq]
    rcases ht0_cases with h | h | h <;> rw [h]
    · simp only [zero_mul, add_zero, zero_add, Nat.mod_eq_of_lt (by decide : 1 < 3), one_mul]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [one_mul, Nat.mod_eq_of_lt (by decide : 2 < 3)]
      rw [show r + M + M = r + 2 * M by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [Nat.mod_self, zero_mul, add_zero]
      rw [show r + 2 * M + M = r + 3 * M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have ht0_mul_lt : ∀ u : ℕ, u < 3 → r + u * M < 3 ^ (k - 1) := by
    intro u hu
    have h1 : u * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
    omega
  have h0_fin : (⟨(2 * (i.val / 3) + 1) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ :
      Fin (3 ^ (k - 1))) = ⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hx0_eq
  have h1_fin : (⟨(2 * ((i.val + 3 ^ (k - 1)) / 3) + 1) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hshift1
  have h2_fin : (⟨(2 * ((i.val + 2 * 3 ^ (k - 1)) / 3) + 1) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ := by
    apply Fin.ext; dsimp only; conv_lhs => arg 2; rw [← hpow]
    exact hshift2
  rw [h0_fin, h1_fin, h2_fin]
  have hlm : liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ =
      min (c ⟨r, by omega⟩) (min (c ⟨r + M, by omega⟩) (c ⟨r + 2 * M, by omega⟩)) := rfl
  rw [hlm]
  rcases ht0_cases with h | h | h
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h]; simp)
    have hb : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + 2 * M, by omega⟩ := Fin.ext (by dsimp only; rw [h])
    have hc : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + M, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    rw [ha, hb, hc]; ac_rfl
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r + M, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h]; simp)
    have hb : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    have hc : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + 2 * M, by omega⟩ := Fin.ext (by dsimp only; rw [h])
    rw [ha, hb, hc]; ac_rfl
  · have ha : (⟨r + t0 * M, ht0_mul_lt t0 ht0_lt⟩ : Fin (3 ^ (k - 1))) = ⟨r + 2 * M, by omega⟩ :=
      Fin.ext (by dsimp only; rw [h])
    have hb : (⟨r + ((t0 + 2) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r + M, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    have hc : (⟨r + ((t0 + 1) % 3) * M, ht0_mul_lt _ (Nat.mod_lt _ (by decide))⟩ : Fin (3 ^ (k - 1))) =
        ⟨r, by omega⟩ := Fin.ext (by dsimp only; rw [h]; norm_num)
    rw [ha, hb, hc]; ac_rfl

/-- **Theorem 3.1(1) — Exact Finite-Level Identification of `klMinOp` with `klLinearStep`**:
for EVERY `k ≥ 2`, `lam > 0`, `c : Fin (3^(k-1)) → ℝ`, and `i : Fin (3^(k-1))`,
`(T_λ^{(k)} c)_i = min_{s ∈ {0, 1, 2}} (L_λ c)(i + s * 3^(k-1))`. -/
theorem klMinOp_eq_min_klLinearStep {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    klMinOp hk lam c i =
      min (klLinearStep lam c ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩)
        (min (klLinearStep lam c ⟨i.val + 3 ^ (k - 1), by
                have := pow_succ' 3 (k - 1); omega⟩)
             (klLinearStep lam c ⟨i.val + 2 * 3 ^ (k - 1), by
                have := pow_succ' 3 (k - 1); omega⟩)) := by
  have h3dvd : 3 ∣ 3 ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
  have hmod1 : (i.val + 3 ^ (k - 1)) % 3 = i.val % 3 := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd, add_zero, Nat.mod_mod]
  have hmod2 : (i.val + 2 * 3 ^ (k - 1)) % 3 = i.val % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd, mul_zero, Nat.zero_mod,
        add_zero, Nat.mod_mod]
  have hnext1 : (4 * (i.val + 3 ^ (k - 1)) + 2) % 3 ^ (k - 1) = next4 k i.val := by
    unfold next4
    rw [show 4 * (i.val + 3 ^ (k - 1)) + 2 = (4 * i.val + 2) + 4 * 3 ^ (k - 1) by ring,
        Nat.add_mul_mod_self_right]
  have hnext2 : (4 * (i.val + 2 * 3 ^ (k - 1)) + 2) % 3 ^ (k - 1) = next4 k i.val := by
    unfold next4
    rw [show 4 * (i.val + 2 * 3 ^ (k - 1)) + 2 = (4 * i.val + 2) + 8 * 3 ^ (k - 1) by ring,
        Nat.add_mul_mod_self_right]
  have hnext0 : (4 * i.val + 2) % 3 ^ (k - 1) = next4 k i.val := rfl
  have hw1_nn : 0 ≤ lam ^ (klAlpha - 2) := le_of_lt (Real.rpow_pos_of_pos hlam _)
  have hw3_nn : 0 ≤ lam ^ (klAlpha - 1) := le_of_lt (Real.rpow_pos_of_pos hlam _)
  have hfin1 : (⟨(4 * (i.val + 3 ^ (k - 1)) + 2) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨next4 k i.val, next4_lt k i.val⟩ := Fin.ext hnext1
  have hfin2 : (⟨(4 * (i.val + 2 * 3 ^ (k - 1)) + 2) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨next4 k i.val, next4_lt k i.val⟩ := Fin.ext hnext2
  have hfin0 : (⟨(4 * i.val + 2) % 3 ^ (k - 1),
      Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) =
      ⟨next4 k i.val, next4_lt k i.val⟩ := Fin.ext hnext0
  have hmod_cases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod_cases with h0 | h1 | h2
  · -- Branch D1 (`i % 3 = 0`)
    unfold klMinOp klLinearStep
    simp only [hmod1, hmod2, h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero, hfin0, hfin1, hfin2]
    change lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        lam ^ (klAlpha - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ = _
    rw [liftMin3_eq_min_r1_lifts hk c i h0, mul_min_of_nonneg _ _ hw1_nn,
        mul_min_of_nonneg _ _ hw1_nn, add_min, add_min]
  · -- Branch D2 (`i % 3 = 1`)
    unfold klMinOp klLinearStep
    simp only [hmod1, hmod2, h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
      ↓reduceIte, add_zero, hfin0, hfin1, hfin2, min_self]
  · -- Branch D3 (`i % 3 = 2`)
    unfold klMinOp klLinearStep
    simp only [hmod1, hmod2, h2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero, hfin0, hfin1, hfin2]
    change lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        lam ^ (klAlpha - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ = _
    rw [liftMin3_eq_min_r3_lifts hk c i, mul_min_of_nonneg _ _ hw3_nn,
        mul_min_of_nonneg _ _ hw3_nn, add_min, add_min]

/-- **Exact Lift Collapse (`k ≥ m + 2`)**: for any locally constant function `f` on `Fin (3 ^ m)`
and any level `k ≥ m + 2`, the nonlinear operator `klMinOp hk lam` acting on `liftFun _ f`
collapses identically to the policy-free linear operator `klLinearStep lam f`! -/
theorem klMinOp_lift_eq_klLinearStep {m k : ℕ} (hmk : m + 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (f : Fin (3 ^ m) → ℝ) :
    klMinOp (by omega : 2 ≤ k) lam (liftFun (by omega : m ≤ k - 1) f) =
      liftFun (by omega : m + 1 ≤ k - 1) (klLinearStep lam f) := by
  funext i
  rw [klMinOp_eq_min_klLinearStep (by omega) hlam]
  have hdvd : 3 ^ (m + 1) ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
  have h1 : klLinearStep lam (liftFun (by omega : m ≤ k - 1) f)
      ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ =
      liftFun (by omega : m + 1 ≤ k - 1) (klLinearStep lam f) i := by
    rw [klLinearStep_liftFun]
    rfl
  have h2 : klLinearStep lam (liftFun (by omega : m ≤ k - 1) f)
      ⟨i.val + 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ =
      liftFun (by omega : m + 1 ≤ k - 1) (klLinearStep lam f) i := by
    rw [klLinearStep_liftFun]
    unfold liftFun
    congr 1; apply Fin.ext
    rcases hdvd with ⟨q, hq⟩
    simp only [hq, Nat.add_mul_mod_self_left]
  have h3 : klLinearStep lam (liftFun (by omega : m ≤ k - 1) f)
      ⟨i.val + 2 * 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ =
      liftFun (by omega : m + 1 ≤ k - 1) (klLinearStep lam f) i := by
    rw [klLinearStep_liftFun]
    unfold liftFun
    congr 1; apply Fin.ext
    rcases hdvd with ⟨q, hq⟩
    simp only [hq, show 2 * (3 ^ (m + 1) * q) = 3 ^ (m + 1) * (2 * q) by ring,
      Nat.add_mul_mod_self_left]
  rw [h1, h2, h3, min_self, min_self]

/-- Lifting any pointwise lower bound on `klLinearStep lam c` down to `klMinOp hk lam c`. -/
theorem klMinOp_ge_of_klLinearStep_ge {k : ℕ} (hk : 2 ≤ k) {lam θ : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → ℝ)
    (hstep : ∀ i : Fin (3 ^ (k - 1 + 1)), θ * liftFun (Nat.le_succ (k - 1)) c i ≤ klLinearStep lam c i) :
    ∀ i : Fin (3 ^ (k - 1)), θ * c i ≤ klMinOp hk lam c i := by
  intro i
  rw [klMinOp_eq_min_klLinearStep hk hlam]
  have hmod0 : i.val % 3 ^ (k - 1) = i.val := Nat.mod_eq_of_lt i.isLt
  have hmod1 : (i.val + 3 ^ (k - 1)) % 3 ^ (k - 1) = i.val := by
    rw [Nat.add_mod_right, hmod0]
  have hmod2 : (i.val + 2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = i.val := by
    rw [Nat.add_mul_mod_self_right, hmod0]
  have h0 := hstep ⟨i.val, lt_trans i.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩
  have h1 := hstep ⟨i.val + 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩
  have h2 := hstep ⟨i.val + 2 * 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩
  unfold liftFun at h0 h1 h2
  have hf0 : (⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) = i :=
    Fin.ext hmod0
  have hf1 : (⟨(i.val + 3 ^ (k - 1)) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) = i :=
    Fin.ext hmod1
  have hf2 : (⟨(i.val + 2 * 3 ^ (k - 1)) % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) = i :=
    Fin.ext hmod2
  rw [hf0] at h0
  rw [hf1] at h1
  rw [hf2] at h2
  exact le_min h0 (le_min h1 h2)

end TransferOperatorCore

/-!
## 2. Exact Haar Expectation, Critical `L^2 = 1`, Subcritical `L^{3/2} < 1`, and `λ`-Comparison
-/

section HaarAndMoments

private theorem sum_fin_mod_three_pow_succ {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    ∑ i : Fin (3 ^ (n + 1)), f ⟨i.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      3 * ∑ j : Fin (3 ^ n), f j := by
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
  let e : Fin 3 × Fin (3 ^ n) ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun p => ⟨p.2.val + p.1.val * 3 ^ n, by
        have h1 : p.1.val ≤ 2 := by omega
        have h2 : p.2.val < 3 ^ n := p.2.isLt
        nlinarith [hpow]⟩
      invFun := fun i => (⟨i.val / 3 ^ n, by
        have hpos : 0 < 3 ^ n := pow_pos (by decide) n
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact i.isLt)⟩,
        ⟨i.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hpos : 0 < 3 ^ n := pow_pos (by decide) n
        ext
        · dsimp only
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt b.isLt, zero_add]
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun i => by
        ext
        dsimp only
        have := Nat.div_add_mod i.val (3 ^ n)
        rw [Nat.mul_comm] at this
        omega }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 3,
      ∑ b : Fin (3 ^ n), f ⟨(e (a, b)).val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        ∑ j : Fin (3 ^ n), f j := by
    intro a
    apply Finset.sum_congr rfl
    intro b _
    congr 1; apply Fin.ext
    change (b.val + a.val * 3 ^ n) % 3 ^ n = b.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  simp_rw [hinner]
  simp

theorem haarMean_liftFun_succ {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean (liftFun (Nat.le_succ n) f) = haarMean f := by
  unfold haarMean liftFun
  rw [sum_fin_mod_three_pow_succ, pow_succ']
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3n]

theorem haarMean_liftFun {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ) :
    haarMean (liftFun hmn f) = haarMean f := by
  induction n, hmn using Nat.le_induction with
  | base =>
    unfold haarMean liftFun
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  | succ k hmk ih =>
    have hcomp : liftFun (Nat.le_succ_of_le hmk) f =
        liftFun (Nat.le_succ k) (liftFun hmk f) := by
      funext i
      unfold liftFun
      congr 1; exact Fin.ext (Nat.mod_mod_of_dvd i.val (Nat.pow_dvd_pow 3 hmk)).symm
    rw [hcomp, haarMean_liftFun_succ, ih]

private theorem sum_fin_affine_bijective {n : ℕ} (a b : ℕ) (hcop : Nat.Coprime a (3 ^ n))
    (f : Fin (3 ^ n) → ℝ) :
    ∑ q : Fin (3 ^ n), f ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      ∑ j : Fin (3 ^ n), f j := by
  let g : Fin (3 ^ n) → Fin (3 ^ n) := fun q =>
    ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  have hinj : Function.Injective g := by
    intro q₁ q₂ h
    have hmod : (a * q₁.val + b) % 3 ^ n = (a * q₂.val + b) % 3 ^ n := congrArg Fin.val h
    rcases le_total q₁.val q₂.val with hle | hle
    · have hdvd : 3 ^ n ∣ a * (q₂.val - q₁.val) := by
        have h1 : (a * q₁.val + b) % 3 ^ n = (a * q₂.val + b) % 3 ^ n := hmod
        have hsub : a * (q₂.val - q₁.val) = (a * q₂.val + b) - (a * q₁.val + b) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hsub]
        exact (Nat.modEq_iff_dvd' (n := 3 ^ n) (show a * q₁.val + b ≤ a * q₂.val + b by nlinarith)).mp h1
      have hdvd2 : 3 ^ n ∣ q₂.val - q₁.val := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hzero : q₂.val - q₁.val = 0 := by
        rcases hdvd2 with ⟨t, ht⟩
        have hlt : q₂.val - q₁.val < 3 ^ n := by omega
        rcases t with _ | t
        · omega
        · have : 3 ^ n ≤ 3 ^ n * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      exact Fin.ext (by omega)
    · have hdvd : 3 ^ n ∣ a * (q₁.val - q₂.val) := by
        have hsub : a * (q₁.val - q₂.val) = (a * q₁.val + b) - (a * q₂.val + b) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hsub]
        exact (Nat.modEq_iff_dvd' (n := 3 ^ n) (show a * q₂.val + b ≤ a * q₁.val + b by nlinarith)).mp hmod.symm
      have hdvd2 : 3 ^ n ∣ q₁.val - q₂.val := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hzero : q₁.val - q₂.val = 0 := by
        rcases hdvd2 with ⟨t, ht⟩
        have hlt : q₁.val - q₂.val < 3 ^ n := by omega
        rcases t with _ | t
        · omega
        · have : 3 ^ n ≤ 3 ^ n * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hinj
  exact Fintype.sum_bijective g hbij _ _ (fun _ => rfl)

private theorem sum_fin_mod3_filter {n : ℕ} (r : ℕ) (hr : r < 3) (g : Fin (3 ^ (n + 1)) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r), g i =
      ∑ q : Fin (3 ^ n), g ⟨3 * q.val + r, by have := pow_succ' 3 n; omega⟩ := by
  symm
  refine Finset.sum_nbij (fun q : Fin (3 ^ n) => (⟨3 * q.val + r, by
      have := pow_succ' 3 n; omega⟩ : Fin (3 ^ (n + 1)))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · intro q₁ _ q₂ _ h
    have hv : 3 * q₁.val + r = 3 * q₂.val + r := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hq_lt : i.val / 3 < 3 ^ n := by
      have := pow_succ' 3 n
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
    refine ⟨⟨i.val / 3, hq_lt⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

/-- **Exact Haar Eigenvalue Identity**: `haarMean (klLinearStep lam f) = klHaarFactor lam * haarMean f`. -/
theorem haarMean_klLinearStep (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean (klLinearStep lam f) = klHaarFactor lam * haarMean f := by
  unfold haarMean klLinearStep klHaarFactor
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]
  -- Term 1: `next4` is 3-to-1 onto `Fin (3^n)`.
  have hT1 :
      ∑ i : Fin (3 ^ (n + 1)),
        f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      3 * ∑ j : Fin (3 ^ n), f j := by
    let g4 : Fin (3 ^ n) → ℝ := fun j =>
      f ⟨(4 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
    have hrew :
        ∑ i : Fin (3 ^ (n + 1)),
          f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        ∑ i : Fin (3 ^ (n + 1)),
          g4 ⟨i.val % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g4]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (i.val % 3 ^ n)), Nat.mul_mod 4, Nat.mod_mod]
    rw [hrew, sum_fin_mod_three_pow_succ g4]
    congr 1
    exact sum_fin_affine_bijective 4 2 ((by decide : Nat.Coprime 4 3).pow_right n) f
  -- Term 2: `D1` (`i = 3 * q`) maps bijectively onto `Fin (3^n)` via `q ↦ 4q mod 3^n`.
  have hT2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 0),
        f ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      ∑ j : Fin (3 ^ n), f j := by
    rw [sum_fin_mod3_filter 0 (by decide)]
    have hrew :
        ∑ q : Fin (3 ^ n),
          f ⟨(4 * ((3 * q.val + 0) / 3)) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        ∑ q : Fin (3 ^ n),
          f ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1; apply Fin.ext
      simp [Nat.mul_div_right _ (by decide : 0 < 3)]
    rw [hrew]
    exact sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) f
  -- Term 3: `D3` (`i = 3 * q + 2`) maps bijectively onto `Fin (3^n)` via `q ↦ 2q + 1 mod 3^n`.
  have hT3 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 2),
        f ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
      ∑ j : Fin (3 ^ n), f j := by
    rw [sum_fin_mod3_filter 2 (by decide)]
    have hrew :
        ∑ q : Fin (3 ^ n),
          f ⟨(2 * ((3 * q.val + 2) / 3) + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ =
        ∑ q : Fin (3 ^ n),
          f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1; apply Fin.ext
      have hdiv : (3 * q.val + 2) / 3 = q.val := by omega
      rw [hdiv]
    rw [hrew]
    exact sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) f
  rw [hT1, hT2, hT3, pow_succ']
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3n]

theorem haarMean_klIter (lam : ℝ) (n : ℕ) :
    haarMean (klIter lam n) = (klHaarFactor lam) ^ n := by
  induction n with
  | zero => simp [haarMean, klIter]
  | succ n ih =>
    simp only [klIter, haarMean_klLinearStep, ih, pow_succ']

theorem klHaarFactor_two : klHaarFactor 2 = 1 := by
  unfold klHaarFactor
  rw [two_rpow_neg_two, two_rpow_klAlpha_sub_two, two_rpow_klAlpha_sub_one]
  norm_num

theorem haarMean_klTwoIter (n : ℕ) : haarMean (klTwoIter n) = 1 := by
  rw [← klIter_two_eq_klTwoIter, haarMean_klIter, klHaarFactor_two, one_pow]

theorem klHaarFactor_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klHaarFactor lam := by
  unfold klHaarFactor
  have h1 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
  have h2 : 0 < lam ^ (klAlpha - 2) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 < lam ^ (klAlpha - 1) := Real.rpow_pos_of_pos hlam _
  positivity

theorem haarMean_klNormIter {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    haarMean (klNormIter lam n) = 1 := by
  unfold klNormIter haarMean
  rw [← Finset.sum_div, ← mul_div_assoc]
  have hbase := haarMean_klIter lam n
  unfold haarMean at hbase
  rw [hbase]
  exact div_self (ne_of_gt (pow_pos (klHaarFactor_pos hlam) n))

theorem klNormIter_two_eq_klTwoIter (n : ℕ) : klNormIter 2 n = klTwoIter n := by
  funext i
  unfold klNormIter
  rw [klIter_two_eq_klTwoIter, klHaarFactor_two, one_pow, div_one]

/-- Strict AM–GM helper: for `0 < u < 1`, `1 < (1/4) * u^(-2) + (3/4) * u^(klAlpha - 1)`. -/
private theorem one_lt_quarter_inv_sq_add_three_quarters_rpow {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 : ℝ) < (1 / 4 : ℝ) * u ^ (-2 : ℝ) + (3 / 4 : ℝ) * u ^ (klAlpha - 1) := by
  have halpha_lt : klAlpha - 1 < 2 / 3 := by linarith [klAlpha_lt_five_thirds]
  have hpow_gt : u ^ (2 / 3 : ℝ) < u ^ (klAlpha - 1) :=
    Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 halpha_lt
  set t : ℝ := u ^ ((1 : ℝ) / 3)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hu0 _
  have ht1 : t < 1 := Real.rpow_lt_one (le_of_lt hu0) hu1 (by norm_num)
  have ht2 : u ^ (2 / 3 : ℝ) = t ^ 2 := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu0)]
    norm_num
  have htm6 : u ^ (-2 : ℝ) = (t ^ 6)⁻¹ := by
    dsimp only [t]
    rw [Real.rpow_neg (le_of_lt hu0), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu0)]
    norm_num
  have hamgm : (1 : ℝ) < (1 / 4 : ℝ) * (t ^ 6)⁻¹ + (3 / 4 : ℝ) * t ^ 2 := by
    have ht6_pos : 0 < t ^ 6 := pow_pos ht0 6
    -- Equivalent to `4 t^6 < 1 + 3 t^8`, i.e., `(1 - t^2)^2 * (1 + 2 t^2 + 3 t^4) > 0`!
    have hpoly : 4 * t ^ 6 < 1 + 3 * t ^ 8 := by
      have hfac : 1 + 3 * t ^ 8 - 4 * t ^ 6 = (1 - t ^ 2) ^ 2 * (1 + 2 * t ^ 2 + 3 * t ^ 4) := by
        ring
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith
      have hpos : 0 < (1 - t ^ 2) ^ 2 * (1 + 2 * t ^ 2 + 3 * t ^ 4) := by positivity
      linarith
    have hmul := (lt_div_iff₀ ht6_pos).mpr (by linarith : 4 * t ^ 6 < 1 + 3 * t ^ 8)
    have hrew : (1 + 3 * t ^ 8) / t ^ 6 = (t ^ 6)⁻¹ + 3 * t ^ 2 := by
      field_simp [ne_of_gt ht6_pos]
    rw [hrew] at hmul
    linarith
  rw [ht2] at hpow_gt
  rw [htm6]
  linarith

/-- **Strict Haar Growth for ALL `lam ∈ (0, 2)`**: `1 < klHaarFactor lam` (proved in 4 lines via
strict AM–GM and `3^3 = 27 < 32 = 2^5`). -/
theorem klHaarFactor_gt_one {lam : ℝ} (h1 : 0 < lam) (h2 : lam < 2) :
    (1 : ℝ) < klHaarFactor lam := by
  set u : ℝ := lam / 2
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hlam_eq : lam = 2 * u := by dsimp only [u]; ring
  have hw4 : lam ^ (-2 : ℝ) = (1 / 4 : ℝ) * u ^ (-2 : ℝ) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), two_rpow_neg_two]
  have hw1 : lam ^ (klAlpha - 2) = (3 / 4 : ℝ) * u ^ (klAlpha - 2) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), two_rpow_klAlpha_sub_two]
  have hw3 : lam ^ (klAlpha - 1) = (3 / 2 : ℝ) * u ^ (klAlpha - 1) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), two_rpow_klAlpha_sub_one]
  have hu_cmp : u ^ (klAlpha - 1) ≤ u ^ (klAlpha - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 (le_of_lt hu1) (by linarith)
  have hmain := one_lt_quarter_inv_sq_add_three_quarters_rpow hu0 hu1
  unfold klHaarFactor
  rw [hw4, hw1, hw3]
  linarith

/-- **Exact Critical `L^2 = 1` Branching-Moment Identity** for `L_2` (§3.5). -/
theorem klTwo_branching_L2_eq_one :
    (1 / 3 : ℝ) * ((1 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 +
      (1 / 4 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2) = 1 := by
  norm_num

/-- **Exact Subcritical `L^{3/2} < 1` Branching-Moment Inequality** for `L_2` (§3.5). -/
theorem klTwo_branching_L32_lt_one :
    (1 / 3 : ℝ) * ((1 / 4 : ℝ) ^ ((3 : ℝ) / 2) + (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) +
      (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) + (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) +
      (3 / 2 : ℝ) ^ ((3 : ℝ) / 2)) < 1 := by
  have h14 : (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 8 := by
    have h : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h34 : (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) < 65 / 100 := by
    have hsq : ((3 / 4 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < (65 / 100 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) ((3 : ℝ) / 2)]
  have h32 : (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) < 185 / 100 := by
    have hsq : ((3 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < (185 / 100 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) ((3 : ℝ) / 2)]
  rw [h14]
  linarith

/-- **One-Way Spectral Monotonicity (`lim γ_k = 1 → ρ_∞(2) = 1`)**:
for every `k ≥ 2`, `lam ∈ (0, 2]`, and nonnegative `c`, `(lam / 2)^2 * klMinOp hk lam c ≤ klOpTwo hk c`. -/
theorem klOpTwo_ge_mul_klMinOp {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (h1 : 0 < lam) (h2 : lam ≤ 2)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc : ∀ i, 0 ≤ c i) (i : Fin (3 ^ (k - 1))) :
    (lam / 2) ^ 2 * klMinOp hk lam c i ≤ klOpTwo hk c i := by
  set u : ℝ := lam / 2
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hlam_eq : lam = 2 * u := by dsimp only [u]; ring
  have hw4 : (lam / 2) ^ 2 * lam ^ (-2 : ℝ) = 1 / 4 := by
    rw [show lam / 2 = u from rfl, hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0),
        two_rpow_neg_two, Real.rpow_neg (le_of_lt hu0)]
    have hu2 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_natCast u 2
    rw [hu2]
    field_simp [ne_of_gt hu0]
  have h2a2 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 2) = 3 / 4 := two_rpow_klAlpha_sub_two
  have h2a1 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 1) = 3 / 2 := two_rpow_klAlpha_sub_one
  have hw1 : (lam / 2) ^ 2 * lam ^ (Real.log 3 / Real.log 2 - 2) ≤ 3 / 4 := by
    have heq : (lam / 2) ^ 2 * lam ^ (Real.log 3 / Real.log 2 - 2) = (3 / 4 : ℝ) * u ^ klAlpha := by
      rw [show lam / 2 = u from rfl, hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), h2a2]
      have hmul : u ^ 2 * u ^ (klAlpha - 2) = u ^ klAlpha := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
        congr 1; norm_num
      change u ^ 2 * ((3 / 4 : ℝ) * u ^ (klAlpha - 2)) = (3 / 4 : ℝ) * u ^ klAlpha
      linarith
    rw [heq]
    have hle1 : u ^ klAlpha ≤ 1 := Real.rpow_le_one (le_of_lt hu0) hu1 (le_of_lt (lt_trans zero_lt_one klAlpha_gt_one))
    linarith
  have hw3 : (lam / 2) ^ 2 * lam ^ (Real.log 3 / Real.log 2 - 1) ≤ 3 / 2 := by
    have heq : (lam / 2) ^ 2 * lam ^ (Real.log 3 / Real.log 2 - 1) = (3 / 2 : ℝ) * u ^ (klAlpha + 1) := by
      rw [show lam / 2 = u from rfl, hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), h2a1]
      have hmul : u ^ 2 * u ^ (klAlpha - 1) = u ^ (klAlpha + 1) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
        congr 1; ring
      change u ^ 2 * ((3 / 2 : ℝ) * u ^ (klAlpha - 1)) = (3 / 2 : ℝ) * u ^ (klAlpha + 1)
      linarith
    rw [heq]
    have hle1 : u ^ (klAlpha + 1) ≤ 1 := Real.rpow_le_one (le_of_lt hu0) hu1 (by linarith [klAlpha_gt_one])
    linarith
  have hm1 : 0 ≤ liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ := liftMin3_nonneg hk hc _
  have hm3 : 0 ≤ liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ := liftMin3_nonneg hk hc _
  unfold klMinOp klOpTwo
  rw [mul_add, mul_add, ← mul_assoc, hw4]
  have h1_le :
      (lam / 2) ^ 2 *
        (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 0 then (3 / 4 : ℝ) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    split_ifs
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw1 hm1
    · simp
  have h3_le :
      (lam / 2) ^ 2 *
        (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 2 then (3 / 2 : ℝ) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    split_ifs
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw3 hm3
    · simp
  dsimp only [u] at *
  linarith

/-- **Pointwise `L_λ` Decomposition Beyond `L_2`**:
for every `lam ∈ (0, 2)` and nonnegative `c`, there exist `p, q > 0` with `1 < p + q` such that
`p * klOpTwo hk c i + q * c (next4 k i) ≤ klMinOp hk lam c i` for all `i`. -/
theorem klMinOp_ge_weighted_klOpTwo_add_next4 {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (h1 : 0 < lam) (h2 : lam < 2) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ 1 < p + q ∧
      ∀ (c : Fin (3 ^ (k - 1)) → ℝ), (∀ i, 0 ≤ c i) → ∀ i : Fin (3 ^ (k - 1)),
        p * klOpTwo hk c i + q * c ⟨next4 k i.val, next4_lt k i.val⟩ ≤ klMinOp hk lam c i := by
  set u : ℝ := lam / 2
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hlam_eq : lam = 2 * u := by dsimp only [u]; ring
  set p : ℝ := u ^ (klAlpha - 1)
  set q : ℝ := (1 / 4 : ℝ) * (u ^ (-2 : ℝ) - u ^ (klAlpha - 1))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hu0 _
  have hu_lt : u ^ (klAlpha - 1) < u ^ (-2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 (by linarith [klAlpha_gt_one])
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hpq : 1 < p + q := by
    have hsum : p + q = (1 / 4 : ℝ) * u ^ (-2 : ℝ) + (3 / 4 : ℝ) * u ^ (klAlpha - 1) := by
      dsimp only [p, q]; ring
    rw [hsum]
    exact one_lt_quarter_inv_sq_add_three_quarters_rpow hu0 hu1
  refine ⟨p, q, hp_pos, hq_pos, hpq, fun c hc i => ?_⟩
  have hw4 : p * (1 / 4 : ℝ) + q = lam ^ (-2 : ℝ) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), two_rpow_neg_two]
    dsimp only [p, q]; ring
  have h2a2 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 2) = 3 / 4 := two_rpow_klAlpha_sub_two
  have h2a1 : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 1) = 3 / 2 := two_rpow_klAlpha_sub_one
  have hw1 : p * (3 / 4 : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), h2a2]
    have hle : u ^ (klAlpha - 1) ≤ u ^ (klAlpha - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 (le_of_lt hu1) (by linarith)
    dsimp only [p]
    change u ^ (klAlpha - 1) * (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) * u ^ (klAlpha - 2)
    linarith
  have hw3 : p * (3 / 2 : ℝ) = lam ^ (Real.log 3 / Real.log 2 - 1) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), h2a1]
    dsimp only [p]
    change u ^ (klAlpha - 1) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * u ^ (klAlpha - 1)
    ring
  have hm1 : 0 ≤ liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ := liftMin3_nonneg hk hc _
  have hm3 : 0 ≤ liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ := liftMin3_nonneg hk hc _
  unfold klOpTwo klMinOp
  have hrew :
      p * ((1 / 4 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
          (if i.val % 3 = 0 then (3 / 4 : ℝ) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
          (if i.val % 3 = 2 then (3 / 2 : ℝ) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0)) +
        q * c ⟨next4 k i.val, next4_lt k i.val⟩ =
      (p * (1 / 4 : ℝ) + q) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then (p * (3 / 4 : ℝ)) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
        (if i.val % 3 = 2 then (p * (3 / 2 : ℝ)) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    split_ifs <;> ring
  rw [hrew, hw4, hw3]
  have h1_le :
      (if i.val % 3 = 0 then (p * (3 / 4 : ℝ)) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right hw1 hm1
    · exact le_rfl
  linarith

end HaarAndMoments

/-!
## 3. Direct Engine-B `ReachesOne` Bridge and Cesàro Divergence Criterion (Corollary 3.2)
-/

section EngineBBridgeAndCesaro

/-- **Direct Sub-Eigenvector Bridge to `reachesOneCount` (Unconditional via Engine B)**:
any strictly positive sub-eigenvector `c ≤ klMinOp hk lam c` at any finite level `k ≥ 2` and any
`lam ∈ [1, 2]` immediately yields `∃ C > 0, ∀ X ≥ 1, C * X ^ (log_2 lam) ≤ reachesOneCount X`! -/
theorem reachesOneCount_lower_bound_of_klMinOp_subeig {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_pos : ∀ i, 0 < c i)
    (hsub : ∀ i, c i ≤ klMinOp hk lam c i) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  have h3k1_ge3 : 3 ≤ 3 ^ (k - 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3k_ge9 : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hne : (Finset.univ : Finset (Fin (3 ^ (k - 1)))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne c
  have hc_le : ∀ i, c i ≤ C_max := fun i => Finset.le_sup' c (Finset.mem_univ i)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le (hc_pos ⟨0, by omega⟩) (hc_le ⟨0, by omega⟩)
  have hthm21 := krasikov_lagarias_thm21 hk hlam1 hlam2 hC_max_pos c hc_le hsub
  set γ : ℝ := Real.log lam / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_nn : 0 ≤ γ := div_nonneg (Real.log_nonneg hlam1) (le_of_lt hlog2)
  have hγ_le1 : γ ≤ 1 := (div_le_one hlog2).mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one hlam1) hlam2)
  let i2 : Fin (3 ^ (k - 1)) := ⟨2, by omega⟩
  have hci2_pos : 0 < c i2 := hc_pos i2
  set C : ℝ := min (1 / 8) ((1 / (4 * C_max)) * c i2 / 8)
  have hC_pos : 0 < C := lt_min (by norm_num) (by positivity)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  by_cases hX8 : 8 ≤ X
  · have h8_reach : ReachesOne 8 := by simpa using reachesOne_pow_two 3
    have hX_ge8 : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
    set y : ℝ := Real.log ((X : ℝ) / 8) / Real.log 2
    have hy_nn : 0 ≤ y := by
      have hge1 : (1 : ℝ) ≤ (X : ℝ) / 8 := (one_le_div (by norm_num)).mpr hX_ge8
      exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2)
    have hphi := hthm21 i2 y hy_nn
    have h8_mem : 8 ∈ convergentClass k 2 := by
      unfold convergentClass
      refine ⟨by decide, ?_, h8_reach⟩
      exact Nat.mod_eq_of_lt (by omega)
    have hphi_le : (phiK k 2 y : ℝ) ≤ (piStar 8 ((2 : ℝ) ^ y * (8 : ℝ)) : ℝ) :=
      Nat.cast_le.mpr (phiK_le_piStar h8_mem y)
    have h2y_eq : (2 : ℝ) ^ y = (X : ℝ) / 8 := by
      dsimp only [y]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by linarith)]
    have h82y : (2 : ℝ) ^ y * (8 : ℝ) = (X : ℝ) := by rw [h2y_eq]; ring
    rw [h82y] at hphi_le
    have hpi_le : (piStar 8 (X : ℝ) : ℝ) ≤ (reachesOneCount X : ℝ) :=
      Nat.cast_le.mpr (piStar_le_reachesOneCount h8_reach)
    have hlamy : lam ^ y = ((X : ℝ) / 8) ^ γ := by
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
      dsimp only [y, γ]
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos (by linarith : 0 < (X : ℝ) / 8)]
      congr 1; ring
    rw [hlamy] at hphi
    have h8γ : (8 : ℝ) ^ γ ≤ 8 := by
      calc (8 : ℝ) ^ γ ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
        _ = 8 := Real.rpow_one 8
    have hdiv_rpow : (X : ℝ) ^ γ / 8 ≤ ((X : ℝ) / 8) ^ γ := by
      rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) ≤ 8)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        (Real.rpow_pos_of_pos (by norm_num) _) h8γ
    have hC_le : C ≤ (1 / (4 * C_max)) * c i2 / 8 := min_le_right _ _
    have hstep1 : C * (X : ℝ) ^ γ ≤ (1 / (4 * C_max)) * c i2 * ((X : ℝ) ^ γ / 8) := by
      have hmul := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (Nat.cast_nonneg X) γ)
      linarith
    have hstep2 : (1 / (4 * C_max)) * c i2 * ((X : ℝ) ^ γ / 8) ≤
        (1 / (4 * C_max)) * c i2 * ((X : ℝ) / 8) ^ γ :=
      mul_le_mul_of_nonneg_left hdiv_rpow (by positivity)
    exact le_trans hstep1 (le_trans hstep2 (le_trans hphi (le_trans hphi_le hpi_le)))
  · have hcnt1 : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    have hX_le7 : (X : ℝ) ≤ 7 := by exact_mod_cast (by omega : X ≤ 7)
    have hXrpow : (X : ℝ) ^ γ ≤ 7 := by
      calc (X : ℝ) ^ γ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hγ_le1
        _ = (X : ℝ) := Real.rpow_one _
        _ ≤ 7 := hX_le7
    have hC_le : C ≤ 1 / 8 := min_le_left _ _
    have hprod : C * (X : ℝ) ^ γ ≤ 7 / 8 := by
      calc C * (X : ℝ) ^ γ ≤ (1 / 8) * (X : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        _ ≤ (1 / 8) * 7 := by linarith
        _ = 7 / 8 := by ring
    linarith

/-- **Direct `L_λ^n 1 ≥ 1` Bridge to `reachesOneCount`**:
if for ANY `lam ∈ [1, 2]` and ANY depth `n ≥ 1`, `∀ i : Fin (3 ^ n), 1 ≤ klIter lam n i`, then
`klCesaroSum lam (n - 1)` (lifted to `k ≥ 2`) is a positive sub-eigenvector of `klMinOp`, giving
`∃ C > 0, ∀ X ≥ 1, C * X ^ (log_2 lam) ≤ reachesOneCount X`! -/
theorem reachesOneCount_lower_bound_of_klIter_ge_one {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) {n : ℕ} (hn : 1 ≤ n)
    (hge : ∀ i : Fin (3 ^ n), 1 ≤ klIter lam n i) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  -- Lift to `m ≥ 1` so `k := m + 1 ≥ 2`.
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∀ i : Fin (3 ^ (m + 1)), 1 ≤ klIter lam (m + 1) i := by
    cases n with
    | zero => omega
    | succ m =>
      by_cases hm1 : 1 ≤ m
      · exact ⟨m, hm1, hge⟩
      · have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨1, le_rfl, fun i => ?_⟩
        have h1 : ∀ j : Fin (3 ^ 1), liftFun (Nat.zero_le 1) (klIter lam 0) j ≤ klIter lam 1 j := by
          intro j; exact hge j
        have hmono := klLinearStep_mono hlam_pos h1 i
        rw [klLinearStep_liftFun] at hmono
        have hge1 : 1 ≤ liftFun (Nat.le_succ 1) (klLinearStep lam (klIter lam 0)) i := hge _
        exact le_trans hge1 hmono
  rcases hex_m with ⟨m, hm1, hm_ge⟩
  set k : ℕ := m + 1
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkm : k - 1 = m := by dsimp only [k]; omega
  let c : Fin (3 ^ (k - 1)) → ℝ := fun i => klCesaroSum lam m ⟨i.val, by rw [← hkm]; exact i.isLt⟩
  have hc_pos : ∀ i, 0 < c i := fun i => lt_of_lt_of_le zero_lt_one (klCesaroSum_ge_one hlam_pos m _)
  have hsub : ∀ i, c i ≤ klMinOp hk2 lam c i := by
    have hstep : ∀ j : Fin (3 ^ (k - 1 + 1)),
        1 * liftFun (Nat.le_succ (k - 1)) c j ≤ klLinearStep lam c j := by
      intro j
      rw [one_mul]
      have hj_lt : j.val < 3 ^ (m + 1) := by rw [← hkm]; exact j.isLt
      have hrec := klCesaroSum_recurrence lam m ⟨j.val, hj_lt⟩
      have hiter := hm_ge ⟨j.val, hj_lt⟩
      have hlin_eq : klLinearStep lam c j = klLinearStep lam (klCesaroSum lam m) ⟨j.val, hj_lt⟩ := by
        unfold klLinearStep c
        simp only [hkm]
      have hlift_eq : liftFun (Nat.le_succ (k - 1)) c j =
          liftFun (Nat.le_succ m) (klCesaroSum lam m) ⟨j.val, hj_lt⟩ := by
        unfold liftFun c
        simp only [hkm]
      rw [hlin_eq, hlift_eq, hrec]
      linarith
    intro i
    simpa only [one_mul] using klMinOp_ge_of_klLinearStep_ge hk2 hlam_pos c hstep i
  exact reachesOneCount_lower_bound_of_klMinOp_subeig hk2 hlam1 hlam2 c hc_pos hsub

/-- **Corollary 3.2(a) — Finite-Level Cesàro Spectral Lower Bound at `λ = 2`**:
for every `n ≥ 1` and `B > 0` with `∀ i, B ≤ klCesaroSum 2 n i`, the Cesàro function
`c = klCesaroSum 2 n` satisfies `(1 - 1 / B) * c i ≤ klOpTwo (by omega) c i` for all `i`. -/
theorem klTwoCesaro_spectral_lower_bound {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    (hge : ∀ i : Fin (3 ^ n), B ≤ klCesaroSum 2 n i) :
    ∀ i : Fin (3 ^ (n + 1 - 1)),
      (1 - 1 / B) * klCesaroSum 2 n i ≤ klOpTwo (by omega : 2 ≤ n + 1) (klCesaroSum 2 n) i := by
  have hk2 : 2 ≤ n + 1 := by omega
  rw [← klMinOp_two_eq_klOpTwo hk2]
  apply klMinOp_ge_of_klLinearStep_ge hk2 (by norm_num : (0 : ℝ) < 2) (klCesaroSum 2 n)
  intro j
  rw [klCesaroSum_recurrence 2 n j]
  have hiter_nn : 0 ≤ klIter 2 (n + 1) j := le_of_lt (klIter_pos (by norm_num) (n + 1) j)
  have hlift_ge : B ≤ liftFun (Nat.le_succ n) (klCesaroSum 2 n) j := hge _
  have h1_le : 1 ≤ (1 / B) * liftFun (Nat.le_succ n) (klCesaroSum 2 n) j := by
    have := mul_le_mul_of_nonneg_left hlift_ge (one_div_nonneg.mpr (le_of_lt hB))
    rwa [one_div_mul_cancel (ne_of_gt hB)] at this
  linarith

private noncomputable def klTwoIterFrom {m : ℕ} (c : Fin (3 ^ m) → ℝ) :
    (n : ℕ) → (Fin (3 ^ (m + n)) → ℝ)
  | 0 => c
  | n + 1 => klLinearStep 2 (klTwoIterFrom c n)

/-- **Sub-Eigenvector Propagation to Iterated Infimum (`klTwoIter`)**:
if `c > 0` satisfies `θ * c ≤ klOpTwo hk c`, then `∀ n, (c_min / c_max) * θ^n ≤ klTwoIter n i`. -/
theorem klTwoIter_ge_of_klOpTwo_subeig {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_pos : ∀ i, 0 < c i)
    (hsub : ∀ i, θ * c i ≤ klOpTwo hk c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (i : Fin (3 ^ n)), δ * θ ^ n ≤ klTwoIter n i := by
  have hne : (Finset.univ : Finset (Fin (3 ^ (k - 1)))).Nonempty :=
    ⟨⟨0, pow_pos (by decide) (k - 1)⟩, Finset.mem_univ _⟩
  let c_min : ℝ := Finset.univ.inf' hne c
  let c_max : ℝ := Finset.univ.sup' hne c
  have hc_min_le : ∀ i, c_min ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  have hc_le_max : ∀ i, c i ≤ c_max := fun i => Finset.le_sup' c (Finset.mem_univ i)
  have hc_min_pos : 0 < c_min := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne c
    change 0 < Finset.univ.inf' hne c
    rw [hi₀]; exact hc_pos i₀
  have hc_max_pos : 0 < c_max :=
    lt_of_lt_of_le hc_min_pos
      (le_trans (hc_min_le ⟨0, pow_pos (by decide) (k - 1)⟩)
        (hc_le_max ⟨0, pow_pos (by decide) (k - 1)⟩))
  -- Lift `c` step by step: `θ * lift c ≤ klLinearStep 2 c` on `Fin (3 ^ k)`.
  have hstep1 : ∀ j : Fin (3 ^ (k - 1 + 1)),
      θ * liftFun (Nat.le_succ (k - 1)) c j ≤ klLinearStep 2 c j := by
    intro j
    have hq_lt : j.val / 3 ^ (k - 1) < 3 := by
      have hpos : 0 < 3 ^ (k - 1) := pow_pos (by decide) (k - 1)
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← pow_succ']; exact j.isLt)
    set i0 : Fin (3 ^ (k - 1)) := ⟨j.val % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩
    have hmin_eq := klMinOp_eq_min_klLinearStep hk (by norm_num : (0 : ℝ) < 2) c i0
    rw [klMinOp_two_eq_klOpTwo hk c] at hmin_eq
    have hle_min : θ * c i0 ≤ klOpTwo hk c i0 := hsub i0
    rw [hmin_eq] at hle_min
    have hdiv_mod : j.val = i0.val + (j.val / 3 ^ (k - 1)) * 3 ^ (k - 1) := by
      have := Nat.div_add_mod j.val (3 ^ (k - 1))
      dsimp only [i0]; rw [Nat.mul_comm] at this; omega
    have hcases : j.val / 3 ^ (k - 1) = 0 ∨ j.val / 3 ^ (k - 1) = 1 ∨ j.val / 3 ^ (k - 1) = 2 := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq_lt) with h1 | h2
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h0 | h1'
        · exact Or.inl (Nat.lt_one_iff.mp h0)
        · exact Or.inr (Or.inl h1')
      · exact Or.inr (Or.inr h2)
    have hlift_eq : liftFun (Nat.le_succ (k - 1)) c j = c i0 := rfl
    rw [hlift_eq]
    rcases hcases with h | h | h
    · have hj_eq : j = ⟨i0.val, lt_trans i0.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ :=
        Fin.ext (by dsimp only; rw [hdiv_mod, h]; ring)
      rw [hj_eq]
      exact le_trans hle_min (min_le_left _ _)
    · have hj_eq : j = ⟨i0.val + 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ :=
        Fin.ext (by dsimp only; rw [hdiv_mod, h]; ring)
      rw [hj_eq]
      exact le_trans hle_min (le_trans (min_le_right _ _) (min_le_left _ _))
    · have hj_eq : j = ⟨i0.val + 2 * 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ :=
        Fin.ext (by dsimp only; rw [hdiv_mod, h])
      rw [hj_eq]
      exact le_trans hle_min (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Prove by induction on `n`: `θ^n * lift c ≤ klTwoIterFrom c n ≤ c_max * lift (klTwoIter n)`.
  have hiterC_lb : ∀ (n : ℕ) (j : Fin (3 ^ (k - 1 + n))),
      θ ^ n * liftFun (Nat.le_add_right (k - 1) n) c j ≤ klTwoIterFrom c n j := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [pow_zero, one_mul, klTwoIterFrom, liftFun]
      have : (⟨j.val % 3 ^ (k - 1), Nat.mod_lt _ (pow_pos (by decide) (k - 1))⟩ : Fin (3 ^ (k - 1))) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [this]
    | succ n ih =>
      intro j
      dsimp only [klTwoIterFrom]
      have h1 := klLinearStep_mono (by norm_num : (0 : ℝ) < 2) ih j
      rw [klLinearStep_const_mul, klLinearStep_liftFun] at h1
      have h2 := hstep1 ⟨j.val % 3 ^ (k - 1 + 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩
      have h2_mul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hθ) n)
      have hlift_eq :
          liftFun (Nat.le_succ (k - 1)) c ⟨j.val % 3 ^ (k - 1 + 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩ =
          liftFun (Nat.le_add_right (k - 1) (n + 1)) c j := by
        unfold liftFun
        congr 1; exact Fin.ext (Nat.mod_mod_of_dvd j.val (Nat.pow_dvd_pow 3 (Nat.le_succ (k - 1))))
      rw [hlift_eq] at h2_mul
      have hpow_eq : θ ^ (n + 1) * liftFun (Nat.le_add_right (k - 1) (n + 1)) c j =
          θ ^ n * (θ * liftFun (Nat.le_add_right (k - 1) (n + 1)) c j) := by rw [pow_succ]; ring
      rw [hpow_eq]
      exact le_trans h2_mul h1
  have hiterC_ub : ∀ (n : ℕ) (j : Fin (3 ^ (k - 1 + n))),
      klTwoIterFrom c n j ≤ c_max * liftFun (Nat.le_add_left n (k - 1)) (klTwoIter n) j := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [klTwoIterFrom, liftFun, klTwoIter, mul_one]
      exact hc_le_max j
    | succ n ih =>
      intro j
      dsimp only [klTwoIterFrom]
      have h1 := klLinearStep_mono (by norm_num : (0 : ℝ) < 2) ih j
      have hstep : klLinearStep 2 (klTwoIter n) = klTwoIter (n + 1) :=
        klLinearStep_two_eq_klTwoStep (klTwoIter n)
      rw [klLinearStep_const_mul, klLinearStep_liftFun, hstep] at h1
      exact h1
  refine ⟨c_min / c_max, div_pos hc_min_pos hc_max_pos, fun n i => ?_⟩
  let j : Fin (3 ^ (k - 1 + n)) :=
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n (k - 1)))⟩
  have hlb := hiterC_lb n j
  have hub := hiterC_ub n j
  have hlift_i : liftFun (Nat.le_add_left n (k - 1)) (klTwoIter n) j = klTwoIter n i := by
    unfold liftFun; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hlift_i] at hub
  have hc_lb : c_min * θ ^ n ≤ θ ^ n * liftFun (Nat.le_add_right (k - 1) n) c j := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hc_min_le _) (pow_nonneg (le_of_lt hθ) n)
  have hcomb : c_min * θ ^ n ≤ c_max * klTwoIter n i := le_trans hc_lb (le_trans hlb hub)
  rw [div_mul_eq_mul_div, div_le_iff₀ hc_max_pos]
  linarith

/-- **Corollary 3.2(b) — Cesàro Divergence Implies `ρ_∞(2) = 1`**:
if `inf_i (klCesaroSum 2 n i) → +∞`, then:
1. For every `θ < 1`, some finite level `k ≥ 2` has a positive sub-eigenvector `θ * c ≤ klOpTwo hk c`, and
2. For every `θ ∈ [0, 1)`, eventually `θ^n ≤ klTwoIter n i` uniformly across all `i : Fin (3 ^ n)`. -/
theorem rho_two_eq_one_of_cesaro_divergence
    (hdiv : ∀ B : ℝ, ∃ n : ℕ, 1 ≤ n ∧ ∀ i : Fin (3 ^ n), B ≤ klCesaroSum 2 n i) :
    (∀ θ : ℝ, θ < 1 → ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : Fin (3 ^ n), θ ^ n ≤ klTwoIter n i) := by
  have hpart1 : ∀ θ : ℝ, θ < 1 → ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i := by
    intro θ hθ
    set B : ℝ := 1 / (1 - θ) + 1
    have hB_pos : 0 < B := by
      have h1mθ : 0 < 1 - θ := by linarith
      dsimp only [B]; positivity
    obtain ⟨n, hn1, hge⟩ := hdiv B
    refine ⟨n + 1, by omega, klCesaroSum 2 n, fun i => lt_of_lt_of_le zero_lt_one
      (klCesaroSum_ge_one (by norm_num) n i), fun i => ?_⟩
    have hspec := klTwoCesaro_spectral_lower_bound hn1 hB_pos hge i
    have hθ_le : θ ≤ 1 - 1 / B := by
      have h1mθ : 0 < 1 - θ := by linarith
      have hinv : 1 / B ≤ 1 - θ := by
        rw [div_le_iff₀ hB_pos]
        have h1 : 1 / (1 - θ) * (1 - θ) = 1 := one_div_mul_cancel (ne_of_gt h1mθ)
        dsimp only [B]; nlinarith
      linarith
    have hpos_c : 0 ≤ klCesaroSum 2 n i := le_trans zero_le_one (klCesaroSum_ge_one (by norm_num) n i)
    exact le_trans (mul_le_mul_of_nonneg_right hθ_le hpos_c) hspec
  refine ⟨hpart1, fun θ hθ0 hθ => ?_⟩
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · refine ⟨1, fun n hn i => ?_⟩
    rw [zero_pow (by omega : n ≠ 0)]
    have hpos := klIter_pos (by norm_num : (0 : ℝ) < 2) n i
    rw [klIter_two_eq_klTwoIter] at hpos
    exact le_of_lt hpos
  · set θ' : ℝ := (θ + 1) / 2
    have hθ'_lt1 : θ' < 1 := by dsimp only [θ']; linarith
    have hθ_lt : θ < θ' := by dsimp only [θ']; linarith
    have hθ'_pos : 0 < θ' := by linarith
    obtain ⟨k, hk, c, hc_pos, hsub⟩ := hpart1 θ' hθ'_lt1
    obtain ⟨δ, hδ_pos, hiter⟩ := klTwoIter_ge_of_klOpTwo_subeig hk hθ'_pos c hc_pos hsub
    have hrat : 1 < θ' / θ := (one_lt_div hθ_pos).mpr hθ_lt
    have htend : Filter.Tendsto (fun n : ℕ => (θ' / θ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hrat
    obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp htend) (1 / δ)
    refine ⟨n₀, fun n hn i => ?_⟩
    have h1 : 1 / δ ≤ (θ' / θ) ^ n := hn₀ n hn
    rw [div_pow, div_le_div_iff₀ hδ_pos (pow_pos hθ_pos n)] at h1
    have h2 : θ ^ n ≤ δ * θ' ^ n := by linarith
    exact le_trans h2 (hiter n i)

/-- **Master `∀ ε > 0` Reduction from `klIter lam` Reaching `1`**:
if for every `lam ∈ (1, 2)` there is a finite depth `n ≥ 1` where `1 ≤ klIter lam n` everywhere,
then `∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * X ^ (1 - ε) ≤ reachesOneCount X`! -/
theorem reachesOneCount_all_eps_of_klIter_lam_ge_one
    (h : ∃ lam₀ : ℝ, lam₀ < 2 ∧ ∀ lam : ℝ, lam₀ < lam → lam < 2 →
      ∃ n : ℕ, 1 ≤ n ∧ ∀ i : Fin (3 ^ n), 1 ≤ klIter lam n i) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  rcases h with ⟨lam₀, hlam₀_lt2, hlam⟩
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, by norm_num, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow : (X : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hcnt : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    linarith
  · push Not at hε1
    -- Pick `lam ∈ (max (max 1 lam₀) (2 ^ (1 - ε)), 2)` so `1 - ε ≤ Real.log lam / Real.log 2`.
    have h2eps_lt2 : (2 : ℝ) ^ (1 - ε) < 2 := by
      calc (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = 2 := Real.rpow_one 2
    set lo : ℝ := max (max 1 lam₀) ((2 : ℝ) ^ (1 - ε))
    have hlo_lt2 : lo < 2 := max_lt (max_lt (by norm_num) hlam₀_lt2) h2eps_lt2
    set lam : ℝ := (lo + 2) / 2
    have hlam_gt_lo : lo < lam := by dsimp only [lam]; linarith
    have hlam_lt2 : lam < 2 := by dsimp only [lam]; linarith
    have hlam1 : 1 ≤ lam := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left 1 lam₀) (le_max_left _ _)) hlam_gt_lo)
    have hlam_gt0 : lam₀ < lam := lt_of_le_of_lt (le_trans (le_max_right 1 lam₀) (le_max_left _ _)) hlam_gt_lo
    have hlam_ge_2eps : (2 : ℝ) ^ (1 - ε) ≤ lam :=
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlam_gt_lo)
    obtain ⟨n, hn1, hge⟩ := hlam lam hlam_gt0 hlam_lt2
    obtain ⟨C, hC_pos, hbound⟩ := reachesOneCount_lower_bound_of_klIter_ge_one hlam1 (le_of_lt hlam_lt2) hn1 hge
    have hexp_le : 1 - ε ≤ Real.log lam / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlam_ge_2eps
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    refine ⟨C, hC_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
    exact le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hC_pos)) (hbound X hX)

end EngineBBridgeAndCesaro

/-!
## 4. All-Negative-Moments Criterion (Corollary 3.3)
-/

section NegativeMomentsCriterion

theorem klNormIter_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin (3 ^ n)) :
    0 < klNormIter lam n i :=
  div_pos (klIter_pos hlam n i) (pow_pos (klHaarFactor_pos hlam) n)

/-- Pointwise lower bound on `klNormIter lam n` from its `-s`-th Haar moment (`s > 0`):
`((3^n) * E[Ỹ_n^{-s}])^(-1/s) ≤ Ỹ_n(i)`. -/
theorem min_klNormIter_ge_of_neg_moment {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (n : ℕ) (i : Fin (3 ^ n)) :
    ((3 : ℝ) ^ n * haarMean (fun j => (klNormIter lam n j) ^ (-s))) ^ (-(1 / s)) ≤
      klNormIter lam n i := by
  have hi_pos : 0 < klNormIter lam n i := klNormIter_pos hlam n i
  have hsingle : (klNormIter lam n i) ^ (-s) ≤
      (3 : ℝ) ^ n * haarMean (fun j => (klNormIter lam n j) ^ (-s)) := by
    unfold haarMean
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel h3n, one_mul]
    exact Finset.single_le_sum (fun j _ => le_of_lt (Real.rpow_pos_of_pos (klNormIter_pos hlam n j) _))
      (Finset.mem_univ i)
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hi_pos (-s)) hsingle
    (by have : 0 < 1 / s := one_div_pos.mpr hs; linarith : -(1 / s) ≤ 0)
  have hcancel : ((klNormIter lam n i) ^ (-s)) ^ (-(1 / s)) = klNormIter lam n i := by
    rw [← Real.rpow_mul (le_of_lt hi_pos)]
    have : (-s) * (-(1 / s)) = 1 := by field_simp [ne_of_gt hs]
    rw [this, Real.rpow_one]
  rwa [hcancel] at hpow

private noncomputable def klWeightedCesaro (θ : ℝ) : (j : ℕ) → (Fin (3 ^ j) → ℝ)
  | 0 => fun _ => 1
  | j + 1 => fun i => 1 + θ⁻¹ * klLinearStep 2 (klWeightedCesaro θ j) i

/-- **Corollary 3.3(a) — All Negative Moments at `λ = 2` Imply `ρ_∞(2) = 1`**:
if `∀ s > 0, ∃ M > 0, ∀ n, haarMean ((klTwoIter n)^(-s)) ≤ M`, then `ρ_∞(2) = 1` (both iterated
infimum and finite-level sub-eigenvector forms!). -/
theorem rho_two_eq_one_of_all_neg_moments
    (hmom : ∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, haarMean (fun j => (klTwoIter n j) ^ (-s)) ≤ M) :
    (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : Fin (3 ^ n), θ ^ n ≤ klTwoIter n i) ∧
    (∀ θ : ℝ, θ < 1 → ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i) := by
  have hinf : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : Fin (3 ^ n), θ ^ n ≤ klTwoIter n i := by
    intro θ hθ0 hθ1
    set θ' : ℝ := (θ + 1) / 2
    have hθ'_lt1 : θ' < 1 := by dsimp only [θ']; linarith
    have hθ_lt : θ < θ' := by dsimp only [θ']; linarith
    have hθ'_pos : 0 < θ' := by linarith
    have hneglog : 0 < -Real.log θ' := by linarith [Real.log_neg hθ'_pos hθ'_lt1]
    set s : ℝ := Real.log 3 / (-Real.log θ') + 1
    have hs_pos : 0 < s := by
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      dsimp only [s]; positivity
    have h3s_gt : θ' < (3 : ℝ) ^ (-(1 / s)) := by
      have hlog : Real.log θ' < -(1 / s) * Real.log 3 := by
        have h1 : Real.log 3 / s < -Real.log θ' := by
          rw [div_lt_iff₀ hs_pos]
          have h2 : Real.log 3 / (-Real.log θ') * (-Real.log θ') = Real.log 3 :=
            div_mul_cancel₀ _ (ne_of_gt hneglog)
          dsimp only [s]; nlinarith
        have h2 : -(1 / s) * Real.log 3 = -(Real.log 3 / s) := by ring
        linarith
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
      exact (Real.log_lt_log_iff hθ'_pos (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog
    obtain ⟨M, hM_pos, hM⟩ := hmom s hs_pos
    have hrat : 1 < (3 : ℝ) ^ (-(1 / s)) / θ := (one_lt_div hθ0).mpr (lt_trans hθ_lt h3s_gt)
    have htend := tendsto_pow_atTop_atTop_of_one_lt hrat
    obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp htend) (M ^ (1 / s))
    refine ⟨n₀, fun n hn i => ?_⟩
    have hmin := min_klNormIter_ge_of_neg_moment (lam := 2) (by norm_num) hs_pos n i
    simp only [klNormIter_two_eq_klTwoIter] at hmin
    have hmom_n : (3 : ℝ) ^ n * haarMean (fun j => (klTwoIter n j) ^ (-s)) ≤ (3 : ℝ) ^ n * M :=
      mul_le_mul_of_nonneg_left (hM n) (by positivity)
    have hmom_pos : 0 < (3 : ℝ) ^ n * haarMean (fun j => (klTwoIter n j) ^ (-s)) := by
      have hpos_j : 0 < (klTwoIter n i) ^ (-s) := by
        have := klIter_pos (by norm_num : (0 : ℝ) < 2) n i
        rw [klIter_two_eq_klTwoIter] at this
        exact Real.rpow_pos_of_pos this _
      have hmean_pos : 0 < haarMean (fun j => (klTwoIter n j) ^ (-s)) := by
        unfold haarMean
        apply mul_pos (by positivity)
        exact lt_of_lt_of_le hpos_j (Finset.single_le_sum
          (fun j _ => le_of_lt (Real.rpow_pos_of_pos (by rw [← klIter_two_eq_klTwoIter]; exact klIter_pos (by norm_num) n j) _))
          (Finset.mem_univ i))
      positivity
    have hlb := Real.rpow_le_rpow_of_nonpos hmom_pos hmom_n
      (by have : 0 < 1 / s := one_div_pos.mpr hs_pos; linarith : -(1 / s) ≤ 0)
    have h3pow : ((3 : ℝ) ^ n * M) ^ (-(1 / s)) = ((3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hM_pos), ← Real.rpow_natCast (3 : ℝ) n,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (n : ℝ),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
          Real.rpow_neg (le_of_lt hM_pos)]
    rw [h3pow] at hlb
    have hn_le : M ^ (1 / s) ≤ ((3 : ℝ) ^ (-(1 / s)) / θ) ^ n := hn₀ n hn
    rw [div_pow, le_div_iff₀ (pow_pos hθ0 n)] at hn_le
    have hMpow_pos : 0 < M ^ (1 / s) := Real.rpow_pos_of_pos hM_pos _
    have hθ_le : θ ^ n ≤ ((3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hMpow_pos]
      linarith
    exact le_trans hθ_le (le_trans hlb hmin)
  -- Construct a sub-eigenvector `c := ∑_{j=0}^{m-1} θ^{-j} L_2^j 1` from `θ^m ≤ L_2^m 1`!
  have hsub_of_inf : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
        (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i := by
    intro θ hθ0 hθ1
    obtain ⟨n₀, hn₀⟩ := hinf θ hθ0 hθ1
    set m : ℕ := max n₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_ge : ∀ i : Fin (3 ^ (m + 1)), θ ^ (m + 1) ≤ klTwoIter (m + 1) i :=
      hn₀ (m + 1) (by omega)
    -- Use `klWeightedCesaro θ j = ∑_{t=0}^j θ^{-t} L_2^t 1`.
    have hwCes_ge1 : ∀ (j : ℕ) (i : Fin (3 ^ j)), 1 ≤ klWeightedCesaro θ j i := by
      intro j
      induction j with
      | zero => intro i; simp [klWeightedCesaro]
      | succ j ih =>
        intro i
        dsimp only [klWeightedCesaro]
        have hnn : 0 ≤ klLinearStep 2 (klWeightedCesaro θ j) i := by
          have h0 : ∀ t, (0 : ℝ) ≤ klWeightedCesaro θ j t := fun t => le_trans zero_le_one (ih t)
          have hm := klLinearStep_mono (by norm_num : (0 : ℝ) < 2) h0 i
          have hz : klLinearStep 2 (fun _ => (0 : ℝ)) i = 0 := by unfold klLinearStep; simp
          linarith
        have : 0 ≤ θ⁻¹ * klLinearStep 2 (klWeightedCesaro θ j) i :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hθ0)) hnn
        linarith
    have hwCes_rec : ∀ (j : ℕ) (i : Fin (3 ^ (j + 1))),
        klLinearStep 2 (klWeightedCesaro θ j) i =
          θ * (liftFun (Nat.le_succ j) (klWeightedCesaro θ j) i - 1) +
            θ ^ (- (j : ℤ)) * klTwoIter (j + 1) i := by
      intro j
      induction j with
      | zero =>
        intro i
        have h0 : klWeightedCesaro θ 0 = klIter 2 0 := rfl
        have hlift : liftFun (Nat.le_succ 0) (klWeightedCesaro θ 0) i = 1 := rfl
        rw [hlift, h0]
        simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, sub_self, mul_zero, zero_add,
          ← klIter_two_eq_klTwoIter, klIter]
      | succ j ih =>
        intro i
        have hrec : klWeightedCesaro θ (j + 1) =
            fun t => (1 : ℝ) + θ⁻¹ * klLinearStep 2 (klWeightedCesaro θ j) t := rfl
        have h1 : klLinearStep 2 (klWeightedCesaro θ (j + 1)) i =
            klLinearStep 2 (fun _ => (1 : ℝ)) i +
              θ⁻¹ * klLinearStep 2 (klLinearStep 2 (klWeightedCesaro θ j)) i := by
          rw [hrec, klLinearStep_add, klLinearStep_const_mul]
        have h2 : klLinearStep 2 (klLinearStep 2 (klWeightedCesaro θ j)) i =
            klLinearStep 2 (fun t => θ * liftFun (Nat.le_succ j) (klWeightedCesaro θ j) t +
              ((-θ) * (1 : ℝ) + θ ^ (-(j : ℤ)) * klTwoIter (j + 1) t)) i := by
          congr 1; funext t; linarith [ih t]
        have h3 :
            klLinearStep 2 (fun t => θ * liftFun (Nat.le_succ j) (klWeightedCesaro θ j) t +
              ((-θ) * (1 : ℝ) + θ ^ (-(j : ℤ)) * klTwoIter (j + 1) t)) i =
            θ * klLinearStep 2 (liftFun (Nat.le_succ j) (klWeightedCesaro θ j)) i +
              ((-θ) * klLinearStep 2 (fun _ => (1 : ℝ)) i +
                θ ^ (-(j : ℤ)) * klTwoIter (j + 2) i) := by
          have hstep : klLinearStep 2 (klTwoIter (j + 1)) = klTwoIter (j + 2) :=
            klLinearStep_two_eq_klTwoStep (klTwoIter (j + 1))
          rw [klLinearStep_add, klLinearStep_const_mul, klLinearStep_add, klLinearStep_const_mul,
              klLinearStep_const_mul, hstep]
        have hlift_eq :
            klLinearStep 2 (liftFun (Nat.le_succ j) (klWeightedCesaro θ j)) i =
              θ * (liftFun (Nat.le_succ (j + 1)) (klWeightedCesaro θ (j + 1)) i - 1) := by
          rw [klLinearStep_liftFun]
          dsimp only [liftFun, klWeightedCesaro]
          have hne : θ ≠ 0 := ne_of_gt hθ0
          field_simp [hne]
          ring
        rw [h1, h2, h3, hlift_eq]
        have hne : θ ≠ 0 := ne_of_gt hθ0
        have hzpow : θ⁻¹ * θ ^ (-(j : ℤ)) = θ ^ (-((j + 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hne, zpow_neg_one, mul_comm]
        calc
          klLinearStep 2 (fun _ => (1 : ℝ)) i +
              θ⁻¹ * (θ * (θ * (liftFun (Nat.le_succ (j + 1)) (klWeightedCesaro θ (j + 1)) i - 1)) +
                (-θ * klLinearStep 2 (fun _ => (1 : ℝ)) i + θ ^ (-(j : ℤ)) * klTwoIter (j + 2) i))
              = (1 - θ⁻¹ * θ) * klLinearStep 2 (fun _ => (1 : ℝ)) i +
                  (θ⁻¹ * θ) * (θ * (liftFun (Nat.le_succ (j + 1)) (klWeightedCesaro θ (j + 1)) i - 1)) +
                  (θ⁻¹ * θ ^ (-(j : ℤ))) * klTwoIter (j + 2) i := by ring
          _ = θ * (liftFun (Nat.le_succ (j + 1)) (klWeightedCesaro θ (j + 1)) i - 1) +
                θ ^ (-((j + 1 : ℕ) : ℤ)) * klTwoIter (j + 2) i := by
              rw [inv_mul_cancel₀ hne, hzpow]; ring
    refine ⟨m + 1, by omega, klWeightedCesaro θ m,
      fun i => lt_of_lt_of_le zero_lt_one (hwCes_ge1 m i), ?_⟩
    rw [← klMinOp_two_eq_klOpTwo (by omega : 2 ≤ m + 1)]
    apply klMinOp_ge_of_klLinearStep_ge (by omega : 2 ≤ m + 1) (by norm_num : (0 : ℝ) < 2)
      (klWeightedCesaro θ m)
    intro j
    rw [hwCes_rec m j]
    have hmul : θ ≤ θ ^ (-(m : ℤ)) * klTwoIter (m + 1) j := by
      have hne : θ ≠ 0 := ne_of_gt hθ0
      have hz : θ ^ (-(m : ℤ)) * θ ^ (m + 1) = θ := by
        rw [zpow_neg, zpow_natCast, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hne),
            one_mul]
      calc θ = θ ^ (-(m : ℤ)) * θ ^ (m + 1) := hz.symm
        _ ≤ θ ^ (-(m : ℤ)) * klTwoIter (m + 1) j :=
            mul_le_mul_of_nonneg_left (hm_ge j) (zpow_nonneg (le_of_lt hθ0) _)
    linarith
  refine ⟨fun θ hθ0 hθ => ?_, fun θ hθ => ?_⟩
  · rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · refine ⟨1, fun n hn i => ?_⟩
      rw [zero_pow (by omega : n ≠ 0)]
      have hpos := klIter_pos (by norm_num : (0 : ℝ) < 2) n i
      rw [klIter_two_eq_klTwoIter] at hpos
      exact le_of_lt hpos
    · exact hinf θ hθ_pos hθ
  · by_cases hθ0 : 0 < θ
    · exact hsub_of_inf θ hθ0 hθ
    · obtain ⟨k, hk, c, hc_pos, hsub⟩ := hsub_of_inf (1 / 2) (by norm_num) (by norm_num)
      refine ⟨k, hk, c, hc_pos, fun i => ?_⟩
      have hle : θ * c i ≤ (1 / 2 : ℝ) * c i :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hc_pos i))
      exact le_trans hle (hsub i)

/-- **Corollary 3.3(b) — Single Negative Moment on `klNormIter lam` (`lam ∈ (1, 2)`) Gives `X^(log_2 lam)`
with ZERO Flat-Plateau Gap**:
for ANY `lam ∈ (1, 2)`, if there exist `s > Real.log 3 / Real.log (klHaarFactor lam)` and `M > 0`
such that `∀ n, haarMean ((klNormIter lam n)^(-s)) ≤ M`, then `∃ n ≥ 1, ∀ i, 1 ≤ klIter lam n i`,
and unconditionally `∃ C > 0, ∀ X ≥ 1, C * X ^ (Real.log lam / Real.log 2) ≤ reachesOneCount X`! -/
theorem reachesOneCount_lower_bound_of_norm_neg_moment {lam s M : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hs : 0 < s)
    (hs_gt : Real.log 3 / Real.log (klHaarFactor lam) < s)
    (hM_pos : 0 < M)
    (hmom : ∀ n : ℕ, haarMean (fun j => (klNormIter lam n j) ^ (-s)) ≤ M) :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ i : Fin (3 ^ n), 1 ≤ klIter lam n i) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ)) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  set g : ℝ := klHaarFactor lam
  have hg_gt1 : 1 < g := klHaarFactor_gt_one hlam_pos hlam2
  have hg_pos : 0 < g := lt_trans zero_lt_one hg_gt1
  have hlogg_pos : 0 < Real.log g := Real.log_pos hg_gt1
  have hbase_gt1 : 1 < g * (3 : ℝ) ^ (-(1 / s)) := by
    have hlog_pos : 0 < Real.log (g * (3 : ℝ) ^ (-(1 / s))) := by
      rw [Real.log_mul (ne_of_gt hg_pos) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
          Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
      have h1 : Real.log 3 < s * Real.log g := by
        have := (div_lt_iff₀ hlogg_pos).mp hs_gt; linarith
      have h2 : Real.log 3 / s < Real.log g := (div_lt_iff₀ hs).mpr (by linarith)
      have h3 : -(1 / s) * Real.log 3 = -(Real.log 3 / s) := by ring
      linarith
    exact (Real.log_pos_iff (by positivity)).mp hlog_pos
  have htend := tendsto_pow_atTop_atTop_of_one_lt hbase_gt1
  obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp htend) (M ^ (1 / s))
  set n : ℕ := max n₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hge_one : ∀ i : Fin (3 ^ n), 1 ≤ klIter lam n i := by
    intro i
    have hmin := min_klNormIter_ge_of_neg_moment hlam_pos hs n i
    have hmom_n : (3 : ℝ) ^ n * haarMean (fun j => (klNormIter lam n j) ^ (-s)) ≤ (3 : ℝ) ^ n * M :=
      mul_le_mul_of_nonneg_left (hmom n) (by positivity)
    have hmom_pos : 0 < (3 : ℝ) ^ n * haarMean (fun j => (klNormIter lam n j) ^ (-s)) := by
      have hpos_i : 0 < (klNormIter lam n i) ^ (-s) := Real.rpow_pos_of_pos (klNormIter_pos hlam_pos n i) _
      have hmean_pos : 0 < haarMean (fun j => (klNormIter lam n j) ^ (-s)) := by
        unfold haarMean
        apply mul_pos (by positivity)
        exact lt_of_lt_of_le hpos_i (Finset.single_le_sum
          (fun j _ => le_of_lt (Real.rpow_pos_of_pos (klNormIter_pos hlam_pos n j) _))
          (Finset.mem_univ i))
      positivity
    have hlb := Real.rpow_le_rpow_of_nonpos hmom_pos hmom_n
      (by have : 0 < 1 / s := one_div_pos.mpr hs; linarith : -(1 / s) ≤ 0)
    have h3pow : ((3 : ℝ) ^ n * M) ^ (-(1 / s)) = ((3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hM_pos), ← Real.rpow_natCast (3 : ℝ) n,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (n : ℝ),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
          Real.rpow_neg (le_of_lt hM_pos)]
    rw [h3pow] at hlb
    have hnorm_ge : ((3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ ≤ klNormIter lam n i :=
      le_trans hlb hmin
    have hiter_eq : klIter lam n i = g ^ n * klNormIter lam n i := by
      unfold klNormIter
      exact (mul_div_cancel₀ _ (ne_of_gt (pow_pos hg_pos n))).symm
    rw [hiter_eq]
    have hstep : (g * (3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ ≤ g ^ n * klNormIter lam n i := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm_ge (pow_nonneg (le_of_lt hg_pos) n)
    have hMpow_pos : 0 < M ^ (1 / s) := Real.rpow_pos_of_pos hM_pos _
    have h1 : 1 ≤ (g * (3 : ℝ) ^ (-(1 / s))) ^ n * (M ^ (1 / s))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hMpow_pos]
      exact hn₀ n (le_max_left n₀ 1)
    exact le_trans h1 hstep
  exact ⟨⟨n, hn1, hge_one⟩,
    reachesOneCount_lower_bound_of_klIter_ge_one hlam1 (le_of_lt hlam2) hn1 hge_one⟩

/-- **Corollary 3.3(c) — Uniform Negative Moments on `klNormIter lam` Near `2` Imply
`∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * X^(1 - ε) ≤ reachesOneCount X`**! -/
theorem reachesOneCount_all_eps_of_norm_all_neg_moments
    (hmom : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ lam₀ < 2 ∧
      ∀ lam : ℝ, lam₀ < lam → lam < 2 →
        ∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
          ∀ n : ℕ, haarMean (fun j => (klNormIter lam n j) ^ (-s)) ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  rcases hmom with ⟨lam₀, hlam₀1, hlam₀2, hall⟩
  apply reachesOneCount_all_eps_of_klIter_lam_ge_one
  refine ⟨lam₀, hlam₀2, fun lam hgt hlt => ?_⟩
  have hlam1 : 1 ≤ lam := le_of_lt (lt_of_le_of_lt hlam₀1 hgt)
  have hg_gt1 : 1 < klHaarFactor lam := klHaarFactor_gt_one (by linarith) hlt
  set s : ℝ := Real.log 3 / Real.log (klHaarFactor lam) + 1
  have hs_pos : 0 < s := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : 0 < Real.log (klHaarFactor lam) := Real.log_pos hg_gt1
    dsimp only [s]; positivity
  obtain ⟨M, hM_pos, hM⟩ := hall lam hgt hlt s hs_pos
  exact (reachesOneCount_lower_bound_of_norm_neg_moment hlam1 hlt hs_pos (by dsimp only [s]; linarith)
    hM_pos hM).1

end NegativeMomentsCriterion

/-!
## 5. Conditional Laplace Negative-Association Reduction (Theorem 3.4 — Explicit Parameters)
-/

section LaplaceNegativeAssociation

/-- Global Laplace transform `Φ_n(lam, t) = E_Haar[exp(-t * Ỹ_n(lam))]`. -/
noncomputable def klLaplace (lam : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  haarMean (fun i => Real.exp (-t * klNormIter lam n i))

/-- Conditional Laplace transform `Φ_n^{(r)}(lam, t)` on residue class `r ∈ {0 (D1), 1 (D2), 2 (D3)}`
(and `exp(-t)` at `n = 0`, where `Ỹ_0 ≡ 1`). -/
noncomputable def klLaplaceRes (lam : ℝ) (r : ℕ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-t)
  | n + 1, t =>
      (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r),
          Real.exp (-t * klNormIter lam (n + 1) i)

/-- **Explicit Hypothesis (H1 — Uniform Lower Tail)** (explicit theorem parameter):
there exist `t₀ > 0` and `θ₀ ∈ (0, 1)` such that all four Laplace transforms at `t = t₀` stay `≤ θ₀`
uniformly in `n`. -/
def LaplaceUniformTail (lam t₀ θ₀ : ℝ) : Prop :=
  0 < t₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧
  ∀ n : ℕ,
    klLaplace lam n t₀ ≤ θ₀ ∧
    klLaplaceRes lam 0 n t₀ ≤ θ₀ ∧
    klLaplaceRes lam 1 n t₀ ≤ θ₀ ∧
    klLaplaceRes lam 2 n t₀ ≤ θ₀

/-- **Explicit Hypothesis (H2 — `3`-Adic Laplace Negative Association for `t ≥ t₀`)** (explicit
theorem parameter): exact Theorem 3.4 inequalities on `D1` (`r = 0`) and `D3` (`r = 2`). -/
def LaplaceNegAssoc (lam t₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℝ), t₀ ≤ t →
    klLaplaceRes lam 0 (n + 1) t ≤
      klLaplaceRes lam 2 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
        klLaplace lam n (t * (lam ^ (klAlpha - 2) / klHaarFactor lam)) ∧
    klLaplaceRes lam 2 (n + 1) t ≤
      klLaplaceRes lam 1 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
        klLaplace lam n (t * (lam ^ (klAlpha - 1) / klHaarFactor lam))

theorem klLaplace_eq_avg_res (lam : ℝ) (n : ℕ) (t : ℝ) :
    klLaplace lam n t =
      (klLaplaceRes lam 0 n t + klLaplaceRes lam 1 n t + klLaplaceRes lam 2 n t) / 3 := by
  cases n with
  | zero =>
    unfold klLaplace klLaplaceRes haarMean klNormIter klIter
    simp; ring
  | succ n =>
    unfold klLaplace klLaplaceRes haarMean
    let g : Fin (3 ^ (n + 1)) → ℝ := fun i => Real.exp (-t * klNormIter lam (n + 1) i)
    let S0 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 0)
    let S1 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 1)
    let S2 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 2)
    have hpart : ∑ i : Fin (3 ^ (n + 1)), g i = ∑ i ∈ S0, g i + ∑ i ∈ S1, g i + ∑ i ∈ S2, g i := by
      have hu : (Finset.univ : Finset (Fin (3 ^ (n + 1)))) = S0 ∪ (S1 ∪ S2) := by
        ext i; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        have : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
        tauto
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
      have hd0 : Disjoint S0 (S1 ∪ S2) := by
        rw [Finset.disjoint_left]; intro i h0 h12
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd0, Finset.sum_union hd12]
      ring
    change (1 / (3 : ℝ) ^ (n + 1)) * ∑ i : Fin (3 ^ (n + 1)), g i =
      ((1 / (3 : ℝ) ^ n) * ∑ i ∈ S0, g i + (1 / (3 : ℝ) ^ n) * ∑ i ∈ S1, g i +
        (1 / (3 : ℝ) ^ n) * ∑ i ∈ S2, g i) / 3
    rw [hpart, pow_succ']
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h3n]

theorem klLaplace_anti {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    klLaplace lam n t₂ ≤ klLaplace lam n t₁ := by
  unfold klLaplace haarMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have hpos := klNormIter_pos hlam n i
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem klLaplaceRes_anti {lam : ℝ} (hlam : 0 < lam) (r n : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    klLaplaceRes lam r n t₂ ≤ klLaplaceRes lam r n t₁ := by
  cases n with
  | zero =>
    unfold klLaplaceRes
    exact Real.exp_le_exp.mpr (by linarith)
  | succ n =>
    unfold klLaplaceRes
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hpos := klNormIter_pos hlam (n + 1) i
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- Exact 1-step deterministic `D2 → D1` Laplace identity:
`Φ_{n+1}^{(D2)}(t) = Φ_n^{(D1)}(t * (lam^(-2) / klHaarFactor lam))` for ALL `n ≥ 0`. -/
theorem klLaplaceRes_D2_succ {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    klLaplaceRes lam 1 (n + 1) t =
      klLaplaceRes lam 0 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) := by
  have hnorm_D2 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 = 1 →
      klNormIter lam (n + 1) i =
        (lam ^ (-2 : ℝ) / klHaarFactor lam) *
          klNormIter lam n ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    intro i hi1
    change klLinearStep lam (klIter lam n) i / (klHaarFactor lam) ^ (n + 1) =
      (lam ^ (-2 : ℝ) / klHaarFactor lam) *
        (klIter lam n ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ /
          (klHaarFactor lam) ^ n)
    unfold klLinearStep
    simp only [hi1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero,
      pow_succ']
    have hg : klHaarFactor lam ≠ 0 := ne_of_gt (klHaarFactor_pos hlam)
    have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
    field_simp [hg, hgn]
  cases n with
  | zero =>
    simp only [klLaplaceRes]
    have hfilt : (Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = 1)) = {⟨1, by decide⟩} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton, pow_zero, div_one, one_mul]
    rw [hnorm_D2 ⟨1, by decide⟩ rfl]
    unfold klNormIter klIter
    simp only [pow_zero, div_one, mul_one]
    congr 1; ring
  | succ m =>
    simp only [klLaplaceRes]
    have hrew :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 2)) => i.val % 3 = 1),
          Real.exp (-t * klNormIter lam (m + 2) i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 2)) => i.val % 3 = 1),
          Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
            klNormIter lam (m + 1) ⟨(4 * i.val + 2) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi1 : i.val % 3 = 1 := (Finset.mem_filter.mp hi).2
      rw [hnorm_D2 i hi1]
      congr 1; ring
    rw [hrew]
    -- Re-index `i = 3 * q + 1` (`q < 3^(m+1)`) and split `q = q₀ + s * 3^m` (`s ∈ {0, 1, 2}`).
    rw [sum_fin_mod3_filter 1 (by decide)]
    have h4mod : ∀ q : Fin (3 ^ (m + 1)),
        (4 * (3 * q.val + 1) + 2) % 3 ^ (m + 1) = 3 * ((4 * q.val + 2) % 3 ^ m) := by
      intro q
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      conv_lhs => arg 2; rw [hpow]
      rw [show 4 * (3 * q.val + 1) + 2 = 3 * (4 * q.val + 2) by ring, Nat.mul_mod_mul_left]
    let f0 : Fin (3 ^ m) → ℝ := fun r =>
      Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
        klNormIter lam (m + 1) ⟨3 * r.val, by have := pow_succ' 3 m; omega⟩)
    let g4 : Fin (3 ^ m) → ℝ := fun r =>
      f0 ⟨(4 * r.val + 2) % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩
    have hsum_q :
        ∑ q : Fin (3 ^ (m + 1)),
          Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
            klNormIter lam (m + 1)
              ⟨(4 * (3 * q.val + 1) + 2) % 3 ^ (m + 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) =
        ∑ q : Fin (3 ^ (m + 1)),
          g4 ⟨q.val % 3 ^ m, Nat.mod_lt _ (pow_pos (by decide) m)⟩ := by
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [g4, f0]
      congr 3; apply Fin.ext; dsimp only
      rw [h4mod q]
      congr 1
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (q.val % 3 ^ m)), Nat.mul_mod 4, Nat.mod_mod]
    rw [hsum_q, sum_fin_mod_three_pow_succ g4,
        sum_fin_affine_bijective 4 2 ((by decide : Nat.Coprime 4 3).pow_right m) f0]
    have hsum_D1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = 0),
          Real.exp (-(t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) * klNormIter lam (m + 1) j) =
        ∑ r : Fin (3 ^ m), f0 r := by
      rw [sum_fin_mod3_filter 0 (by decide)]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [f0]
      simp
    rw [hsum_D1, pow_succ']
    have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h3m]

/-- Normalized weight bounds for all `lam ∈ [7/4, 2]`:
`u4 ≥ 5/24`, `u1 ≥ 5/8`, `u3 ≥ 35/32`, and all three `β = 1/4` exponent sums are `> 1`! -/
private theorem normalized_weight_bounds {lam : ℝ} (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2) :
    let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
    (5 / 24 : ℝ) ≤ u4 ∧ (5 / 8 : ℝ) ≤ u1 ∧ (35 / 32 : ℝ) ≤ u3 ∧
    (1 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) + u1 ^ ((1 : ℝ) / 4) ∧
    (1 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) + u3 ^ ((1 : ℝ) / 4) ∧
    (1 : ℝ) ≤ (u4 * u4) ^ ((1 : ℝ) / 4) + (u4 * u1) ^ ((1 : ℝ) / 4) ∧
    (1 / 25 : ℝ) ≤ u4 * u4 := by
  intro u4 u1 u3
  have hlam_pos : 0 < lam := by linarith
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hw4_lo : (1 / 4 : ℝ) ≤ lam ^ (-2 : ℝ) := by
    rw [← two_rpow_neg_two]
    exact Real.rpow_le_rpow_of_nonpos hlam_pos hhi (by norm_num)
  have hw4_hi : lam ^ (-2 : ℝ) ≤ 16 / 49 := by
    have h : ((7 / 4 : ℝ)) ^ (-2 : ℝ) = 16 / 49 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7 / 4)]; norm_num
    rw [← h]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (by norm_num)
  have hw1_lo : (3 / 4 : ℝ) ≤ lam ^ (klAlpha - 2) := by
    rw [← two_rpow_klAlpha_sub_two]
    exact Real.rpow_le_rpow_of_nonpos hlam_pos hhi (by linarith [klAlpha_lt_two])
  have hw1_hi : lam ^ (klAlpha - 2) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hlam_ge1 (show klAlpha - 2 ≤ 0 by linarith [klAlpha_lt_two])
    rwa [Real.rpow_zero] at h
  have hw3_lo : (21 / 16 : ℝ) ≤ lam ^ (klAlpha - 1) := by
    have h1 : (7 / 4 : ℝ) ^ (klAlpha - 1) ≤ lam ^ (klAlpha - 1) :=
      Real.rpow_le_rpow (by norm_num) hlo (by linarith [klAlpha_gt_one])
    have h2 : (7 / 8 : ℝ) * (3 / 2 : ℝ) ≤ (7 / 4 : ℝ) ^ (klAlpha - 1) := by
      have heq : (7 / 4 : ℝ) = 2 * (7 / 8 : ℝ) := by norm_num
      rw [heq, Real.mul_rpow (by norm_num) (by norm_num), two_rpow_klAlpha_sub_one]
      have hle : (7 / 8 : ℝ) ≤ (7 / 8 : ℝ) ^ (klAlpha - 1) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 7 / 8)
          (by norm_num : (7 / 8 : ℝ) ≤ 1) (show klAlpha - 1 ≤ 1 by linarith [klAlpha_lt_two])
        rwa [Real.rpow_one] at this
      linarith
    linarith
  have hw3_hi : lam ^ (klAlpha - 1) ≤ 3 / 2 := by
    rw [← two_rpow_klAlpha_sub_one]
    exact Real.rpow_le_rpow (le_of_lt hlam_pos) hhi (by linarith [klAlpha_gt_one])
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
  have hg_le : klHaarFactor lam ≤ 6 / 5 := by
    unfold klHaarFactor; linarith
  have hu4 : (5 / 24 : ℝ) ≤ u4 := by
    dsimp only [u4]
    calc (5 / 24 : ℝ) = (1 / 4 : ℝ) / (6 / 5 : ℝ) := by norm_num
      _ ≤ lam ^ (-2 : ℝ) / (6 / 5 : ℝ) := div_le_div_of_nonneg_right hw4_lo (by norm_num)
      _ ≤ lam ^ (-2 : ℝ) / klHaarFactor lam := div_le_div_of_nonneg_left (by linarith) hg_pos hg_le
  have hu1 : (5 / 8 : ℝ) ≤ u1 := by
    dsimp only [u1]
    calc (5 / 8 : ℝ) = (3 / 4 : ℝ) / (6 / 5 : ℝ) := by norm_num
      _ ≤ lam ^ (klAlpha - 2) / (6 / 5 : ℝ) := div_le_div_of_nonneg_right hw1_lo (by norm_num)
      _ ≤ lam ^ (klAlpha - 2) / klHaarFactor lam := div_le_div_of_nonneg_left (by linarith) hg_pos hg_le
  have hu3 : (35 / 32 : ℝ) ≤ u3 := by
    dsimp only [u3]
    calc (35 / 32 : ℝ) = (21 / 16 : ℝ) / (6 / 5 : ℝ) := by norm_num
      _ ≤ lam ^ (klAlpha - 1) / (6 / 5 : ℝ) := div_le_div_of_nonneg_right hw3_lo (by norm_num)
      _ ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := div_le_div_of_nonneg_left (by linarith) hg_pos hg_le
  have h14_lo : ∀ {a x : ℝ}, 0 ≤ a → a ^ 4 ≤ x → a ≤ x ^ ((1 : ℝ) / 4) := by
    intro a x ha hax
    have hr := Real.rpow_le_rpow (by positivity) hax (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcancel : (a ^ 4) ^ ((1 : ℝ) / 4) = a := by
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]; norm_num
    rwa [hcancel] at hr
  have hu44 : (25 / 576 : ℝ) ≤ u4 * u4 := by nlinarith
  have hu41 : (25 / 192 : ℝ) ≤ u4 * u1 := by nlinarith
  have ha1 : (45 / 100 : ℝ) ≤ (u4 * u4) ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (45 / 100 : ℝ) ^ 4 ≤ 25 / 576 by norm_num])
  have ha2 : (56 / 100 : ℝ) ≤ (u4 * u1) ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (56 / 100 : ℝ) ^ 4 ≤ 25 / 192 by norm_num])
  have hb1 : (6 / 10 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (6 / 10 : ℝ) ^ 4 ≤ 5 / 24 by norm_num])
  have hb2 : (8 / 10 : ℝ) ≤ u1 ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (8 / 10 : ℝ) ^ 4 ≤ 5 / 8 by norm_num])
  have hb3 : (1 : ℝ) ≤ u3 ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (1 : ℝ) ^ 4 ≤ 35 / 32 by norm_num])
  refine ⟨hu4, hu1, hu3, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 3.4(1) — Strong-Induction Stretched-Exponential Laplace Decay (`β = 1/4`)**:
for EVERY `lam ∈ [7/4, 2]`, `(H1)` and `(H2)` imply `∃ c > 0` such that
`klLaplace lam n t ≤ Real.exp (-c * t^(1/4))` (and same for `D1, D2, D3`) for ALL `n ≥ 0` and
ALL `t ≥ t₀`! -/
theorem laplace_stretched_exp_decay_of_H1_H2 {lam t₀ θ₀ : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hH2 : LaplaceNegAssoc lam t₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (t : ℝ), t₀ ≤ t →
      klLaplace lam n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 0 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 1 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 2 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
  have hlam_pos : 0 < lam := by linarith
  rcases hH1 with ⟨ht0_pos, hθ0_pos, hθ0_lt1, hH1_all⟩
  obtain ⟨hu4, hu1, hu3, hsumD1, hsumD3, hsumD2, hu44_ge⟩ := normalized_weight_bounds hlo hhi
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
  have hu4_pos : 0 < u4 := by linarith
  have hu1_pos : 0 < u1 := by linarith
  have hu3_pos : 0 < u3 := by linarith
  -- Choose `c > 0` small enough for base cases `n = 0, 1` and the range `[t₀, 25 * t₀]`.
  set c₁ : ℝ := (-Real.log θ₀) / (25 * t₀) ^ ((1 : ℝ) / 4)
  set c₂ : ℝ := (5 / 24 : ℝ) * t₀ ^ ((3 : ℝ) / 4)
  set c : ℝ := min c₁ c₂
  have hc₁_pos : 0 < c₁ :=
    div_pos (by linarith [Real.log_neg hθ0_pos hθ0_lt1]) (Real.rpow_pos_of_pos (by positivity) _)
  have hc₂_pos : 0 < c₂ := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht0_pos _)
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have hθ0_le : θ₀ ≤ Real.exp (-c * (25 * t₀) ^ ((1 : ℝ) / 4)) := by
    have hc_le : c ≤ c₁ := min_le_left _ _
    have hmul : c * (25 * t₀) ^ ((1 : ℝ) / 4) ≤ -Real.log θ₀ := by
      have h25_pos : 0 < (25 * t₀) ^ ((1 : ℝ) / 4) :=
        Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 25 * t₀) ((1 : ℝ) / 4)
      have hle := mul_le_mul_of_nonneg_right hc_le (le_of_lt h25_pos)
      dsimp only [c₁] at hle
      rwa [div_mul_cancel₀ _ (ne_of_gt h25_pos)] at hle
    calc θ₀ = Real.exp (Real.log θ₀) := (Real.exp_log hθ0_pos).symm
      _ ≤ Real.exp (-c * (25 * t₀) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith)
  have hc_lin : ∀ t : ℝ, t₀ ≤ t → c * t ^ ((1 : ℝ) / 4) ≤ (5 / 24 : ℝ) * t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have hc_le : c ≤ c₂ := min_le_right _ _
    have ht34 : t₀ ^ ((3 : ℝ) / 4) ≤ t ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (le_of_lt ht0_pos) ht (by norm_num)
    have hprod : t ^ ((3 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) = t := by
      rw [← Real.rpow_add ht_pos]; norm_num
    calc c * t ^ ((1 : ℝ) / 4)
        ≤ c₂ * t ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hc_le (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      _ ≤ ((5 / 24 : ℝ) * t ^ ((3 : ℝ) / 4)) * t ^ ((1 : ℝ) / 4) := by
          dsimp only [c₂]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht34 (by norm_num))
            (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      _ = (5 / 24 : ℝ) * t := by rw [mul_assoc, hprod]
  -- Strong induction on `n`.
  refine ⟨c, hc_pos, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    -- Helper: once `D1, D2, D3` are bounded by `B`, `klLaplace` is also `≤ B` by averaging.
    have havg_of_res : ∀ {B : ℝ},
        klLaplaceRes lam 0 n t ≤ B → klLaplaceRes lam 1 n t ≤ B → klLaplaceRes lam 2 n t ≤ B →
        klLaplace lam n t ≤ B := by
      intro B h0 h1 h2
      rw [klLaplace_eq_avg_res]; linarith
    match n with
    | 0 =>
      have h0 : Real.exp (-t) ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
        apply Real.exp_le_exp.mpr
        have := hc_lin t ht
        linarith
      have hr : ∀ r, klLaplaceRes lam r 0 t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := fun _ => h0
      exact ⟨havg_of_res (hr 0) (hr 1) (hr 2), hr 0, hr 1, hr 2⟩
    | 1 =>
      -- Every `klNormIter lam 1 i ≥ u4 ≥ 5 / 24`.
      have hY1_ge : ∀ i : Fin (3 ^ 1), (5 / 24 : ℝ) ≤ klNormIter lam 1 i := by
        intro i
        have hu4_le : u4 ≤ klNormIter lam 1 i := by
          unfold klNormIter klIter klLinearStep
          simp only [pow_one]
          have h1_nn : 0 ≤ (if i.val % 3 = 0 then lam ^ (klAlpha - 2) else 0) := by
            split_ifs
            · exact le_of_lt (Real.rpow_pos_of_pos hlam_pos _)
            · exact le_rfl
          have h3_nn : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) else 0) := by
            split_ifs
            · exact le_of_lt (Real.rpow_pos_of_pos hlam_pos _)
            · exact le_rfl
          have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
          dsimp only [u4]
          apply div_le_div_of_nonneg_right _ (le_of_lt hg_pos)
          simp only [klIter, mul_one]
          linarith
        exact le_trans hu4 hu4_le
      have hres_le : ∀ r : ℕ, r < 3 → klLaplaceRes lam r 1 t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
        intro r hr
        simp only [klLaplaceRes, pow_zero, div_one, one_mul]
        have hfilt_card : (Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r)).card = 1 := by
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r),
              Real.exp (-t * klNormIter lam 1 i)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (3 ^ 1) => i.val % 3 = r),
                  Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
                apply Finset.sum_le_sum
                intro i _
                apply Real.exp_le_exp.mpr
                have h1 := hY1_ge i
                have h2 := hc_lin t ht
                nlinarith
          _ = Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
                rw [Finset.sum_const, hfilt_card, one_nsmul]
      exact ⟨havg_of_res (hres_le 0 (by decide)) (hres_le 1 (by decide)) (hres_le 2 (by decide)),
        hres_le 0 (by decide), hres_le 1 (by decide), hres_le 2 (by decide)⟩
    | m + 2 =>
      by_cases ht25 : t ≤ 25 * t₀
      · -- Low-`t` regime `t ∈ [t₀, 25 * t₀]`: use `(H1)` and monotonicity!
        have hexp_mono : Real.exp (-c * (25 * t₀) ^ ((1 : ℝ) / 4)) ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          apply Real.exp_le_exp.mpr
          have hpow := Real.rpow_le_rpow (le_of_lt ht_pos) ht25 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          nlinarith
        have hH1_m := hH1_all (m + 2)
        have h0 : klLaplaceRes lam 0 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) :=
          le_trans (klLaplaceRes_anti hlam_pos 0 (m + 2) ht) (le_trans hH1_m.2.1 (le_trans hθ0_le hexp_mono))
        have h1 : klLaplaceRes lam 1 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) :=
          le_trans (klLaplaceRes_anti hlam_pos 1 (m + 2) ht) (le_trans hH1_m.2.2.1 (le_trans hθ0_le hexp_mono))
        have h2 : klLaplaceRes lam 2 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) :=
          le_trans (klLaplaceRes_anti hlam_pos 2 (m + 2) ht) (le_trans hH1_m.2.2.2 (le_trans hθ0_le hexp_mono))
        exact ⟨havg_of_res h0 h1 h2, h0, h1, h2⟩
      · -- High-`t` regime `t > 25 * t₀`: ALL five rescaled arguments are `≥ t₀`!
        push Not at ht25
        have ht_u4 : t₀ ≤ t * u4 := by nlinarith
        have ht_u1 : t₀ ≤ t * u1 := by nlinarith
        have ht_u3 : t₀ ≤ t * u3 := by nlinarith
        have ht_u44 : t₀ ≤ t * u4 * u4 := by
          have : t * u4 * u4 = t * (u4 * u4) := by ring
          rw [this]; nlinarith
        have ht_u41 : t₀ ≤ t * u4 * u1 := by
          have : (1 / 25 : ℝ) ≤ u4 * u1 := by nlinarith
          have heq : t * u4 * u1 = t * (u4 * u1) := by ring
          rw [heq]; nlinarith
        have hih1 := ih (m + 1) (by omega)
        have hih0 := ih m (by omega)
        have hH2_m1 := hH2 (m + 1) t ht
        have hH2_m0 := hH2 m (t * u4) ht_u4
        -- D1 (`r = 0`)
        have hD1 : klLaplaceRes lam 0 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          have hb1 := (hih1 (t * u4) ht_u4).2.2.2
          have hb2 := (hih1 (t * u1) ht_u1).1
          have hmul : klLaplaceRes lam 0 (m + 2) t ≤
              Real.exp (-c * (t * u4) ^ ((1 : ℝ) / 4)) * Real.exp (-c * (t * u1) ^ ((1 : ℝ) / 4)) :=
            le_trans hH2_m1.1 (mul_le_mul hb1 hb2 (by
              unfold klLaplace haarMean
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _)))
          rw [← Real.exp_add, Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu4_pos),
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu1_pos)] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have ht14 : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ht_pos _
          calc -c * (t ^ ((1 : ℝ) / 4) * u4 ^ ((1 : ℝ) / 4)) +
                  -c * (t ^ ((1 : ℝ) / 4) * u1 ^ ((1 : ℝ) / 4))
              = -(c * t ^ ((1 : ℝ) / 4)) * (u4 ^ ((1 : ℝ) / 4) + u1 ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ -(c * t ^ ((1 : ℝ) / 4)) * 1 := by
                have hct : 0 < c * t ^ ((1 : ℝ) / 4) := mul_pos hc_pos ht14
                nlinarith only [hct, hsumD1]
            _ = -c * t ^ ((1 : ℝ) / 4) := by ring
        -- D3 (`r = 2`)
        have hD3 : klLaplaceRes lam 2 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          have hb1 := (hih1 (t * u4) ht_u4).2.2.1
          have hb2 := (hih1 (t * u3) ht_u3).1
          have hmul : klLaplaceRes lam 2 (m + 2) t ≤
              Real.exp (-c * (t * u4) ^ ((1 : ℝ) / 4)) * Real.exp (-c * (t * u3) ^ ((1 : ℝ) / 4)) :=
            le_trans hH2_m1.2 (mul_le_mul hb1 hb2 (by
              unfold klLaplace haarMean
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _)))
          rw [← Real.exp_add, Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu4_pos),
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu3_pos)] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have ht14 : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ht_pos _
          calc -c * (t ^ ((1 : ℝ) / 4) * u4 ^ ((1 : ℝ) / 4)) +
                  -c * (t ^ ((1 : ℝ) / 4) * u3 ^ ((1 : ℝ) / 4))
              = -(c * t ^ ((1 : ℝ) / 4)) * (u4 ^ ((1 : ℝ) / 4) + u3 ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ -(c * t ^ ((1 : ℝ) / 4)) * 1 := by
                have hct : 0 < c * t ^ ((1 : ℝ) / 4) := mul_pos hc_pos ht14
                nlinarith only [hct, hsumD3]
            _ = -c * t ^ ((1 : ℝ) / 4) := by ring
        -- D2 (`r = 1`): 2-step `D2 → D1 → (D3, Ω)`!
        have hD2 : klLaplaceRes lam 1 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          rw [klLaplaceRes_D2_succ hlam_pos (m + 1) t]
          have hb1 := (hih0 (t * u4 * u4) ht_u44).2.2.2
          have hb2 := (hih0 (t * u4 * u1) ht_u41).1
          have hmul : klLaplaceRes lam 0 (m + 1) (t * u4) ≤
              Real.exp (-c * (t * u4 * u4) ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u4 * u1) ^ ((1 : ℝ) / 4)) :=
            le_trans hH2_m0.1 (mul_le_mul hb1 hb2 (by
              unfold klLaplace haarMean
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _)))
          have heq1 : t * u4 * u4 = t * (u4 * u4) := by ring
          have heq2 : t * u4 * u1 = t * (u4 * u1) := by ring
          rw [heq1, heq2, ← Real.exp_add,
              Real.mul_rpow (le_of_lt ht_pos) (mul_nonneg (le_of_lt hu4_pos) (le_of_lt hu4_pos)),
              Real.mul_rpow (le_of_lt ht_pos) (mul_nonneg (le_of_lt hu4_pos) (le_of_lt hu1_pos))] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have ht14 : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ht_pos _
          calc -c * (t ^ ((1 : ℝ) / 4) * (u4 * u4) ^ ((1 : ℝ) / 4)) +
                  -c * (t ^ ((1 : ℝ) / 4) * (u4 * u1) ^ ((1 : ℝ) / 4))
              = -(c * t ^ ((1 : ℝ) / 4)) * ((u4 * u4) ^ ((1 : ℝ) / 4) + (u4 * u1) ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ -(c * t ^ ((1 : ℝ) / 4)) * 1 := by
                have hct : 0 < c * t ^ ((1 : ℝ) / 4) := mul_pos hc_pos ht14
                nlinarith only [hct, hsumD2]
            _ = -c * t ^ ((1 : ℝ) / 4) := by ring
        exact ⟨havg_of_res hD1 hD2 hD3, hD1, hD2, hD3⟩

/-- **Theorem 3.4(2) — Purely Finite-Sum Dyadic Moment Bound (Zero `MeasureTheory`, Zero `Gamma`)**:
uniform stretched-exponential Laplace decay `klLaplace lam n t ≤ exp(-c * t^(1/4))` for all `t ≥ t₀`
implies uniform boundedness of EVERY negative moment `haarMean ((klNormIter lam n)^(-s)) ≤ M`! -/
theorem neg_moments_bounded_of_stretched_exp_laplace {lam t₀ c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c)
    (hdec : ∀ (n : ℕ) (t : ℝ), t₀ ≤ t → klLaplace lam n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)))
    {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, haarMean (fun i => (klNormIter lam n i) ^ (-s)) ≤ M := by
  -- Choose `K_lo : ℕ` with `t₀ ≤ 2 ^ K_lo`.
  have hex_lo : ∃ K : ℕ, t₀ ≤ (2 : ℝ) ^ K := by
    have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp htend) t₀
    exact ⟨K, hK K le_rfl⟩
  rcases hex_lo with ⟨K_lo, hK_lo⟩
  -- Choose `K₁ ≥ K_lo` such that for all `k ≥ K₁`, `((2 : ℝ)^k)^s * exp(-c * ((2:ℝ)^k)^(1/4)) ≤ (1/2)^k`.
  -- Equivalently, `c * (2^(1/4))^k ≥ (s + 1) * k * Real.log 2`!
  have hex_K1 : ∃ K₁ : ℕ, K_lo ≤ K₁ ∧
      ∀ k : ℕ, K₁ ≤ k →
        ((2 : ℝ) ^ k) ^ s * Real.exp (-c * ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4)) ≤ (1 / 2 : ℝ) ^ k := by
    -- Use `r := 2^(1/4) > 1` and `(r - 1)^2 * k * (k - 1) / 2 ≤ r^k` (Bernoulli quadratic)!
    set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
    have hr_gt1 : 1 < r := by
      dsimp only [r]
      calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
        _ < (2 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
              (by norm_num : (0 : ℝ) < 1 / 4)
    set δ : ℝ := r - 1
    have hδ_pos : 0 < δ := by linarith
    have hr_eq : r = 1 + δ := by dsimp only [δ]; ring
    have hr_lin : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        push_cast
        have hkd2 : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
        calc 1 + ((k : ℝ) + 1) * δ
            ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by nlinarith only [hkd2]
          _ = (1 + (k : ℝ) * δ) * r := by rw [← hr_eq]
          _ ≤ r ^ k * r := mul_le_mul_of_nonneg_right ihk (by linarith)
          _ = r ^ (k + 1) := (pow_succ r k).symm
    -- For all `k`, `r^k = (1 + δ)^k ≥ k * (k - 1) / 2 * δ^2` (easy induction!).
    have hr_quad : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hlin : 1 + (k : ℝ) * δ ≤ r ^ k := hr_lin k
        push_cast
        calc ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2 * δ ^ 2
            = (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 + (k : ℝ) * δ * δ := by ring
          _ ≤ r ^ k + (1 + (k : ℝ) * δ) * δ := by nlinarith only [ih, hδ_pos]
          _ ≤ r ^ k + r ^ k * δ := by nlinarith only [hlin, hδ_pos]
          _ = r ^ k * (1 + δ) := by ring
          _ = r ^ (k + 1) := by rw [← hr_eq, pow_succ]
    -- Pick `K₁ ≥ max K_lo 2` large enough that `c * ((K₁ - 1) / 2 * δ^2) ≥ (s + 1) * Real.log 2`.
    set A : ℝ := (s + 1) * Real.log 2
    have hA_pos : 0 < A := mul_pos (by linarith) (Real.log_pos (by norm_num))
    set K₁ : ℕ := max (max K_lo 2) (⌈2 * A / (c * δ ^ 2)⌉₊ + 2)
    refine ⟨K₁, le_trans (le_max_left K_lo 2) (le_max_left _ _), fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right K_lo 2) (le_max_left _ _)) hk
    have hk_big : 2 * A / (c * δ ^ 2) + 1 ≤ (k : ℝ) - 1 := by
      have h1 : ⌈2 * A / (c * δ ^ 2)⌉₊ + 2 ≤ k := le_trans (le_max_right _ _) hk
      have hcast : (⌈2 * A / (c * δ ^ 2)⌉₊ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * A / (c * δ ^ 2))]
    have hquad := hr_quad k
    have hlin_k : A * (k : ℝ) ≤ c * r ^ k := by
      have h1 : A ≤ c * (((k : ℝ) - 1) / 2 * δ ^ 2) := by
        have hcd_pos : 0 < c * δ ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left (show 2 * A / (c * δ ^ 2) ≤ (k : ℝ) - 1 by linarith)
          (le_of_lt hcd_pos)
        rw [mul_div_cancel₀ _ (ne_of_gt hcd_pos)] at hmul
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)
      have h3 := mul_le_mul_of_nonneg_left hquad (le_of_lt hc)
      linarith
    have hrk_eq : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4) = r ^ k := by
      dsimp only [r]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrk_eq]
    have hexp_le : Real.exp (-c * r ^ k) ≤ Real.exp (-(A * (k : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2ks : ((2 : ℝ) ^ k) ^ s = Real.exp (s * (k : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1; ring
    have hhalf_k : (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
          ← Real.exp_neg, Real.log_pow]
      congr 1; ring
    rw [h2ks, hhalf_k]
    calc Real.exp (s * (k : ℝ) * Real.log 2) * Real.exp (-c * r ^ k)
        ≤ Real.exp (s * (k : ℝ) * Real.log 2) * Real.exp (-(A * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(k : ℝ) * Real.log 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [A]; ring
  rcases hex_K1 with ⟨K₁, hKlo_K1, hK1_tail⟩
  -- Explicit uniform bound `M` (independent of `n`!).
  set M : ℝ := ((2 : ℝ) ^ K_lo) ^ s +
    (2 : ℝ) ^ s * Real.exp 1 * ((∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s) + 2)
  have hM_pos : 0 < M := by
    have h1 : 0 < ((2 : ℝ) ^ K_lo) ^ s := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    have h4 : 0 ≤ ∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by positivity) _
    dsimp only [M]; positivity
  refine ⟨M, hM_pos, fun n => ?_⟩
  -- For this fixed `n`, pick `K_hi ≥ K₁` with `∀ i, 1 / klNormIter lam n i ≤ 2 ^ K_hi`.
  have hne : (Finset.univ : Finset (Fin (3 ^ n))).Nonempty :=
    ⟨⟨0, pow_pos (by decide) n⟩, Finset.mem_univ _⟩
  let invMax : ℝ := Finset.univ.sup' hne (fun i => 1 / klNormIter lam n i)
  have hinv_le : ∀ i, 1 / klNormIter lam n i ≤ invMax :=
    fun i => Finset.le_sup' (f := fun j => 1 / klNormIter lam n j) (Finset.mem_univ i)
  have hex_hi : ∃ K : ℕ, K₁ ≤ K ∧ invMax ≤ (2 : ℝ) ^ K := by
    have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp htend) invMax
    exact ⟨max K K₁, le_max_right _ _, hK (max K K₁) (le_max_left _ _)⟩
  rcases hex_hi with ⟨K_hi, hK1_Khi, hKhi⟩
  -- Pointwise dyadic upper bound for every `i : Fin (3 ^ n)`.
  have hpt : ∀ i : Fin (3 ^ n),
      (klNormIter lam n i) ^ (-s) ≤
        ((2 : ℝ) ^ K_lo) ^ s +
          (2 : ℝ) ^ s * Real.exp 1 *
            ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i) := by
    intro i
    set x : ℝ := klNormIter lam n i
    have hx_pos : 0 < x := klNormIter_pos hlam n i
    have hsum_nn :
        0 ≤ (2 : ℝ) ^ s * Real.exp 1 *
          ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * x) := by
      have h1 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
      have h2 : 0 < Real.exp 1 := Real.exp_pos 1
      have h3 : 0 ≤ ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * x) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))
      positivity
    by_cases hge : 1 / (2 : ℝ) ^ K_lo ≤ x
    · have hpow : x ^ (-s) ≤ ((2 : ℝ) ^ K_lo) ^ s := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ K_lo) hge
          (by linarith : -s ≤ 0)
        have h2 : (1 / (2 : ℝ) ^ K_lo) ^ (-s) = ((2 : ℝ) ^ K_lo) ^ s := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
        rwa [h2] at h1
      linarith
    · push Not at hge
      have h1x_gt : (2 : ℝ) ^ K_lo < 1 / x := by
        rw [lt_div_iff₀ hx_pos]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ K_lo := by positivity
        have hmul := (lt_div_iff₀ h2p).mp hge
        linarith
      have h1x_le : 1 / x ≤ (2 : ℝ) ^ K_hi := le_trans (hinv_le i) hKhi
      -- Find minimal `k ∈ [K_lo, K_hi]` with `1 / x ≤ 2 ^ (k + 1)` (actually `1 / x ≤ 2 ^ k` for `k ≥ K_lo + 1`).
      have hex_k : ∃ k : ℕ, K_lo ≤ k ∧ 1 / x ≤ (2 : ℝ) ^ (k + 1) :=
        ⟨K_hi, le_trans hKlo_K1 hK1_Khi, le_trans h1x_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K_hi))⟩
      let k0 : ℕ := Nat.find hex_k
      have hk0_spec : K_lo ≤ k0 ∧ 1 / x ≤ (2 : ℝ) ^ (k0 + 1) := Nat.find_spec hex_k
      have hk0_le_hi : k0 ≤ K_hi := by
        by_contra hgt; push Not at hgt
        exact Nat.find_min hex_k hgt ⟨le_trans hKlo_K1 hK1_Khi,
          le_trans h1x_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K_hi))⟩
      have hk0_lb : (2 : ℝ) ^ k0 ≤ 1 / x := by
        by_cases heq : k0 = K_lo
        · rw [heq]; exact le_of_lt h1x_gt
        · have hprev := Nat.find_min hex_k (show k0 - 1 < k0 by omega)
          push Not at hprev
          have hlt := hprev (by omega)
          rw [show k0 - 1 + 1 = k0 by omega] at hlt
          exact le_of_lt hlt
      have h2kx_le1 : (2 : ℝ) ^ k0 * x ≤ 1 := (le_div_iff₀ hx_pos).mp hk0_lb
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-((2 : ℝ) ^ k0) * x) := by
        rw [← Real.exp_add]
        have hnn : 0 ≤ 1 + -((2 : ℝ) ^ k0) * x := by linarith
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr hnn
      have hxs_le : x ^ (-s) ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s := by
        have h1 : x ^ (-s) = (1 / x) ^ s := by
          rw [one_div, Real.inv_rpow (le_of_lt hx_pos), ← Real.rpow_neg (le_of_lt hx_pos)]
        rw [h1]
        calc (1 / x) ^ s ≤ ((2 : ℝ) ^ (k0 + 1)) ^ s :=
              Real.rpow_le_rpow (by positivity) hk0_spec.2 (le_of_lt hs)
          _ = (2 * (2 : ℝ) ^ k0) ^ s := by rw [pow_succ']
          _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s := Real.mul_rpow (by norm_num) (by positivity)
      have hterm : x ^ (-s) ≤
          (2 : ℝ) ^ s * Real.exp 1 * (((2 : ℝ) ^ k0) ^ s * Real.exp (-((2 : ℝ) ^ k0) * x)) := by
        have h1 : x ^ (-s) ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s * (Real.exp 1 * Real.exp (-((2 : ℝ) ^ k0) * x)) := by
          calc x ^ (-s) ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s := hxs_le
            _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ k0) ^ s * (Real.exp 1 * Real.exp (-((2 : ℝ) ^ k0) * x)) :=
                mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (Real.rpow_nonneg (by positivity) _))
        linarith
      have hmem : k0 ∈ Finset.Icc K_lo K_hi := Finset.mem_Icc.mpr ⟨hk0_spec.1, hk0_le_hi⟩
      have hsingle := Finset.single_le_sum
        (f := fun k => ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * x))
        (fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _)))
        hmem
      have hmul_sum := mul_le_mul_of_nonneg_left hsingle
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s) (le_of_lt (Real.exp_pos 1)))
      have h0_nn : 0 ≤ ((2 : ℝ) ^ K_lo) ^ s := Real.rpow_nonneg (by positivity) _
      linarith
  -- Average `hpt` over `i : Fin (3 ^ n)` and swap the two finite sums!
  have havg : haarMean (fun i => (klNormIter lam n i) ^ (-s)) ≤
      ((2 : ℝ) ^ K_lo) ^ s +
        (2 : ℝ) ^ s * Real.exp 1 *
          ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) := by
    unfold haarMean klLaplace
    have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hsum_le :
        ∑ i : Fin (3 ^ n), (klNormIter lam n i) ^ (-s) ≤
          ∑ i : Fin (3 ^ n),
            (((2 : ℝ) ^ K_lo) ^ s +
              (2 : ℝ) ^ s * Real.exp 1 *
                ∑ k ∈ Finset.Icc K_lo K_hi,
                  ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i)) :=
      Finset.sum_le_sum fun i _ => hpt i
    have hswap :
        (1 / (3 : ℝ) ^ n) *
          ∑ i : Fin (3 ^ n),
            (((2 : ℝ) ^ K_lo) ^ s +
              (2 : ℝ) ^ s * Real.exp 1 *
                ∑ k ∈ Finset.Icc K_lo K_hi,
                  ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i)) =
        ((2 : ℝ) ^ K_lo) ^ s +
          (2 : ℝ) ^ s * Real.exp 1 *
            ∑ k ∈ Finset.Icc K_lo K_hi,
              ((2 : ℝ) ^ k) ^ s *
                ((1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.Icc K_lo K_hi,
          ∑ i : Fin (3 ^ n), ((2 : ℝ) ^ k) ^ s * Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i) =
            ((2 : ℝ) ^ k) ^ s * ∑ i : Fin (3 ^ n), Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i) :=
        fun k _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hinner, mul_add]
      congr 1
      · push_cast; field_simp [ne_of_gt h3n_pos]
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _; ring
    calc
      (1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), (klNormIter lam n i) ^ (-s)
          ≤ (1 / (3 : ℝ) ^ n) * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := hswap
  -- Split `Finset.Icc K_lo K_hi` at `K₁` and bound the tail by geometric sum `≤ 2`!
  have hsum_k_le :
      ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) ≤
        (∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s) + 2 := by
    have hsplit : Finset.Icc K_lo K_hi ⊆ Finset.range K₁ ∪ Finset.Icc K₁ K_hi := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hk ⊢
      omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Icc K₁ K_hi) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hsub :
        ∑ k ∈ Finset.Icc K_lo K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) ≤
          (∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k)) +
            ∑ k ∈ Finset.Icc K₁ K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) := by
      rw [← Finset.sum_union hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsplit
      intro k _ _
      have hnn : 0 ≤ klLaplace lam n ((2 : ℝ) ^ k) := by
        unfold klLaplace haarMean
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hnn
    have hhead :
        ∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) ≤
          ∑ k ∈ Finset.range K₁, ((2 : ℝ) ^ k) ^ s := by
      apply Finset.sum_le_sum
      intro k _
      have hle1 : klLaplace lam n ((2 : ℝ) ^ k) ≤ 1 := by
        unfold klLaplace haarMean
        have h1 : ∑ i : Fin (3 ^ n), Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i) ≤
            ∑ _i : Fin (3 ^ n), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hpos := klNormIter_pos hlam n i
          have hneg : -((2 : ℝ) ^ k) * klNormIter lam n i ≤ 0 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
          simpa [Real.exp_zero] using Real.exp_le_exp.mpr hneg
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
        push_cast at h1
        have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        calc (1 / (3 : ℝ) ^ n) * ∑ i : Fin (3 ^ n), Real.exp (-((2 : ℝ) ^ k) * klNormIter lam n i)
            ≤ (1 / (3 : ℝ) ^ n) * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := one_div_mul_cancel (ne_of_gt h3n_pos)
      calc ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k)
          ≤ ((2 : ℝ) ^ k) ^ s * 1 := mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (by positivity) _)
        _ = ((2 : ℝ) ^ k) ^ s := mul_one _
    have htail :
        ∑ k ∈ Finset.Icc K₁ K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) ≤ 2 := by
      have h1 :
          ∑ k ∈ Finset.Icc K₁ K_hi, ((2 : ℝ) ^ k) ^ s * klLaplace lam n ((2 : ℝ) ^ k) ≤
            ∑ k ∈ Finset.Icc K₁ K_hi, (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : K₁ ≤ k := (Finset.mem_Icc.mp hk).1
        have ht_ge : t₀ ≤ (2 : ℝ) ^ k :=
          le_trans hK_lo (pow_le_pow_right₀ (by norm_num) (le_trans hKlo_K1 hk1))
        have hd := hdec n ((2 : ℝ) ^ k) ht_ge
        exact le_trans (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg (by positivity) _)) (hK1_tail k hk1)
      have h2 : ∑ k ∈ Finset.Icc K₁ K_hi, (1 / 2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range (K_hi + 1), (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
        · intro k _ _; positivity
      have h3 : ∑ k ∈ Finset.range (K_hi + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
        have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (K_hi + 1)
        rw [hgeom]
        have hrew : ((1 / 2 : ℝ) ^ (K_hi + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (K_hi + 1) := by
          ring
        rw [hrew]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K_hi + 1) := by positivity
        linarith
      linarith
    linarith
  have hmul_pos : 0 ≤ (2 : ℝ) ^ s * Real.exp 1 :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt (Real.exp_pos 1))
  have hfin := mul_le_mul_of_nonneg_left hsum_k_le hmul_pos
  dsimp only [M]
  linarith

/-- **Theorem 3.4(a) — `(H1) ∧ (H2)` at `λ = 2` Unconditionally Implies Stretched-Exponential
Laplace Decay, All Negative Moments Bounded, and `ρ_∞(2) = 1`**! -/
theorem rho_two_eq_one_of_laplace_H1_H2 {t₀ θ₀ : ℝ}
    (hH1 : LaplaceUniformTail 2 t₀ θ₀)
    (hH2 : LaplaceNegAssoc 2 t₀) :
    (∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, haarMean (fun j => (klTwoIter n j) ^ (-s)) ≤ M) ∧
    (∀ θ : ℝ, θ < 1 → ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i) := by
  obtain ⟨c, hc_pos, hdec⟩ := laplace_stretched_exp_decay_of_H1_H2 (by norm_num) le_rfl hH1 hH2
  have hmom : ∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, haarMean (fun j => (klTwoIter n j) ^ (-s)) ≤ M := by
    intro s hs
    obtain ⟨M, hM_pos, hM⟩ := neg_moments_bounded_of_stretched_exp_laplace
      (by norm_num : (0 : ℝ) < 2) hc_pos (fun n t ht => (hdec n t ht).1) hs
    refine ⟨M, hM_pos, fun n => ?_⟩
    simpa only [klNormIter_two_eq_klTwoIter] using hM n
  exact ⟨hmom, (rho_two_eq_one_of_all_neg_moments hmom).2⟩

/-- **Theorem 3.4(b) — `(H1) ∧ (H2)` at Any `lam ∈ [7/4, 2)` Unconditionally Gives
`reachesOneCount X ≥ C * X ^ (Real.log lam / Real.log 2)` (Zero Gap!)**! -/
theorem reachesOneCount_lower_bound_of_laplace_H1_H2 {lam t₀ θ₀ : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam < 2)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hH2 : LaplaceNegAssoc lam t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  obtain ⟨c, hc_pos, hdec⟩ :=
    laplace_stretched_exp_decay_of_H1_H2 hlo (le_of_lt hhi) hH1 hH2
  have hlam_pos : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hg_gt1 : 1 < klHaarFactor lam := klHaarFactor_gt_one hlam_pos hhi
  set s : ℝ := Real.log 3 / Real.log (klHaarFactor lam) + 1
  have hs_pos : 0 < s := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : 0 < Real.log (klHaarFactor lam) := Real.log_pos hg_gt1
    dsimp only [s]; positivity
  obtain ⟨M, hM_pos, hM⟩ := neg_moments_bounded_of_stretched_exp_laplace
    hlam_pos hc_pos (fun n t ht => (hdec n t ht).1) hs_pos
  exact (reachesOneCount_lower_bound_of_norm_neg_moment hlam1 hhi hs_pos
    (by dsimp only [s]; linarith) hM_pos hM).2

/-- **Theorem 3.4(c) — Full End-to-End Conditional Breakthrough Reduction**:
if `(H1)` and `(H2)` hold for every `lam ∈ [7/4, 2)`, then unconditionally (via `KrasikovLagarias.krasikov_lagarias_thm21`):
`∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ)`! -/
theorem reachesOneCount_all_eps_of_laplace_H1_H2
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧ LaplaceNegAssoc lam t₀) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  apply reachesOneCount_all_eps_of_norm_all_neg_moments
  refine ⟨7 / 4, by norm_num, by norm_num, fun lam hgt hlt s hs => ?_⟩
  obtain ⟨t₀, θ₀, hH1, hH2⟩ := h lam hgt hlt
  obtain ⟨c, hc_pos, hdec⟩ :=
    laplace_stretched_exp_decay_of_H1_H2 (le_of_lt hgt) (le_of_lt hlt) hH1 hH2
  exact neg_moments_bounded_of_stretched_exp_laplace
    (by linarith) hc_pos (fun n t ht => (hdec n t ht).1) hs

end LaplaceNegativeAssociation

end
