module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Wall 1 — Exact Stage-`647` Tail-Sum Conservation, Discrete Concavity & Universal Log-Thermometer (`1 / (2 ln 2)`), Forced Carry-Takeover, Formal Barrier `#69`, and Unconditional Zero-Fourier `3x + 1` Shannon Carry Floor & Fourier-Variance Antenna Bridge

Self-contained (`0` `Collatz/` dependencies, `0` measure-theoretic imports, `0` finite lookup tables,
`100%` pure `ℝ`/`ℕ`/`ℤ`) formalization of Phase 25 Wall-1 / Pillar-3 Reports `[NO3A + NP3A + NQ3A]`:

- **Section 0**: Self-contained pure-`ℝ` probability, Shannon entropy, KL divergence, Bayes entropy
  symmetry (`H(S) + H(X | S) = H(X) + H(S | X)`, `I(X; S) = H(X) - H(X | S) = H(S) - H(S | X) ≥ 0`),
  projective base-`q` digit-extension chain rule, exact conditional-KL representation of incremental
  Shannon deficits `δ_{L+1} = F(L+1) - F(L) ∈ [0, log q]`, and unconditional deficit monotonicity.
- **Section 1 (`[NQ3A + NP3A]`) — Flagship Theorem 1**: Exact `3`-way conditional mutual information
  identity `I(X_{k+m}; S_m | X_m) = I(X_{k+m}; S_m) - I(X_m; S_m) = H(S_m | X_m) - H(S_m | X_{k+m}) ≥ 0`,
  exact Stage-`647` tail-sum conservation identity
  `∑_{j=k+1}^{k+m} δ_j = F(m) - I(X_{k+m}; S_m | X_m) - Δ_carry(k, m)`, exact discrete-concavity
  `m · δ_{2m}` squeeze and limit equivalence `δ_L → 0 ↔ F(L)/L → 0`, and the **Universal
  Log-Thermometer** `T(m) := m · δ_{2m} / (F(2m) - F(m))` (`T ≡ 1` on constant `δ`, exact sandwich
  `1/(2 log 2) ≤ T_log(m) ≤ 1/(2 log((2m+1)/(m+1)))` on harmonic `c/j`, exact `1/2` benchmark on
  `c/j^2`, and unconditional finite-total-KL convergence criterion `T(2^k) ≤ θ < 1/2 ⇒ F(2^J) < ∞`).
- **Section 2 (`[NO3A + NP3A]`) — Flagship Theorem 2**: Universal `5`-line geometric-MaxEnt bound
  `H(w) ≤ log(1 + B) + 1` for every finitely supported `ℕ`-distribution of mean `≤ B`, universal
  logarithmic ceiling `I(X_{2m}; S_m | X_m) ≤ I(X_{2m}; S_m) ≤ H(S_m) ≤ log(1 + C m) + 1`, exact
  Fekete ratio split `ρ(m) = ρ_info(m) + ρ_carry(m)`, unconditional **Forced Carry-Takeover** under
  either sub-`1` dimension (`F(m) ≥ c m`) or Scale-Forgetting (`I(X_{2m}; S_m) ≤ B, F(m) → ∞`), and
  pure carry-convolution dimension-`1` sufficiency (`∑ Δ_carry(2^{j+1}, 2^j)/F(2^j) = ∞ ⇒ F(2^J)/2^J → 0`).
- **Section 3 (`[NO3A + NP3A + NQ3A]` — FORMAL BARRIER `#69`) — Flagship Theorem 3**: Exact `3`-line
  dyadic dissipation conservation law `F(2^J)/2^J + ∑_{j<J} D_j / 2^{j+1} = F(1)`, exact dimension-`1`
  dissipation saturation equivalence, closed-form geometric & arithmetico-geometric identities,
  universal discretely-concave constant-dissipation sub-`1` witness `F(L) = α L + c_0`, universal
  logarithmic-dissipation sub-`1` ceiling (`0 ≤ D_j ≤ A j + B` with `A + B < F(1)` forces
  `F(2^J)/2^J > F(1) - (A + B) > 0`), and linear-tail necessity (`F(2^J)/2^J ≥ α > 0 ⇒ ∑ D_j/F(2^j) ≤ 2 F(1)/α`).
- **Section 4 (`[NO3A + NQ3A]`) — Flagship Theorem 4**: Pure-algebra `8`-line Hellinger–Pinsker
  inequality `KL(p ‖ q) ≥ ∑ (√p - √q)^2 ≥ TV(p, q)^2` with zero-KL rigidity, exact mixture-KL
  convolution identity `H(μ * κ) - H(μ) = ∑_c κ(c) KL(τ_c μ ‖ μ * κ)`, exact zero-gain rigidity,
  pairwise TV-squared lower bound, **FIRST unconditional all-`k` zero-Fourier Shannon-entropy carry
  floor on `3x + 1`**: for every `k ≥ 1` and every `3ℤ`-void `μ` on `ZMod (3^k)`,
  `H(μ * κ) - H(μ) ≥ (1/16)(1 - Coll(proj_3(κ)))` and `Δ_carry(k, m) ≥ (1/16)(1 - E[Coll_1(C_m)])`,
  plus the exact pure-`ℝ` Fourier-variance Parseval-collision identity and **Soliton Antenna
  Mutual-Information Lower Bound** `I(X; S) ≥ (1/(4M)) ∑_ξ V_2(X; S; ξ)`.
- **Section 5**: Unified Wave 40 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneTailSumConservationDiscreteConcavityScaleForgettingAndCarryTakeover

open scoped BigOperators

/-!
## Section 0: Pure-`ℝ` Information Theory, Bayes Symmetry, & Projective Base-`q` Deficit Increments
-/

/-- Predicate asserting that `μ : α → ℝ` is a probability distribution on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Shannon entropy `H(μ) = -∑_a μ(a) log μ(a)` in nats (with `0 log 0 = 0` via `Real.log 0 = 0`). -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, -(μ a * Real.log (μ a))

/-- Shannon entropy of a distribution `(S, w)` supported on a finite set `S : Finset ℕ`. -/
noncomputable def shannonEntOn (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ S, -(w n * Real.log (w n))

/-- Kullback–Leibler divergence `KL(μ ‖ ν) = ∑_a μ(a) log(μ(a) / ν(a))`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  ∑ a : α, μ a * Real.log (μ a / ν a)

/-- Collision probability `Coll(μ) = ∑_a μ(a)^2`. -/
def collProb {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, (μ a) ^ 2

/-- Total variation distance `TV(μ, ν) = (1/2) ∑_a |μ(a) - ν(a)|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |μ a - ν a|

/-- Shannon deficit `F(q, L, μ) := L * log q - H(μ)` on `ZMod (q^L)`. -/
noncomputable def shannonDeficit (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) - shannonEnt μ

/-- Marginal law `μ_X(x) = ∑_s w(s) ν(s, x)` of a channel `ν : σ → α → ℝ` driven by `w : σ → ℝ`. -/
def margDist {σ α : Type*} [Fintype σ] (w : σ → ℝ) (ν : σ → α → ℝ) (x : α) : ℝ :=
  ∑ s : σ, w s * ν s x

/-- Conditional entropy `H(X | S) = ∑_s w(s) H(ν s)`. -/
noncomputable def condEnt {σ α : Type*} [Fintype σ] [Fintype α] (w : σ → ℝ) (ν : σ → α → ℝ) : ℝ :=
  ∑ s : σ, w s * shannonEnt (ν s)

/-- Mutual information `I(X; S) = H(margDist w ν) - condEnt w ν`. -/
noncomputable def mutualInfo {σ α : Type*} [Fintype σ] [Fintype α] (w : σ → ℝ) (ν : σ → α → ℝ) : ℝ :=
  shannonEnt (margDist w ν) - condEnt w ν

/-- Posterior law `P(S = s | X = x) = w(s) ν(s, x) / μ_X(x)` (defaulting to `w` when `μ_X(x) = 0`). -/
noncomputable def postDist {σ α : Type*} [Fintype σ] (w : σ → ℝ) (ν : σ → α → ℝ) (x : α) (s : σ) : ℝ :=
  if margDist w ν x = 0 then w s else w s * ν s x / margDist w ν x

/-- Conditional entropy of `S` given `X`: `H(S | X) = ∑_x μ_X(x) H(postDist w ν x)`. -/
noncomputable def postCondEnt {σ α : Type*} [Fintype σ] [Fintype α] (w : σ → ℝ) (ν : σ → α → ℝ) : ℝ :=
  ∑ x : α, margDist w ν x * shannonEnt (postDist w ν x)

/-- Additive convolution `(μ * κ)(x) = ∑_y μ(y) κ(x - y)` on `ZMod M`. -/
def probConv (M : ℕ) [NeZero M] (μ κ : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  ∑ y : ZMod M, μ y * κ (x - y)

/-- Additive translate `(τ_c μ)(x) = μ(x - c)` on `ZMod M`. -/
def transDist (M : ℕ) [NeZero M] (c : ZMod M) (μ : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  μ (x - c)

/-- One-step coarse base-`q` projection `ZMod (q^{L+1}) → ZMod (q^L)`. -/
def projStep (q L : ℕ) [NeZero q] (μ : ZMod (q ^ (L + 1)) → ℝ) (y : ZMod (q ^ L)) : ℝ :=
  ∑ d : Fin q, μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))

/-- Conditional next-digit distribution `D_{L+1} | (X_L = y)` on `Fin q`. -/
noncomputable def digitKernel (q L : ℕ) [NeZero q] (μ : ZMod (q ^ (L + 1)) → ℝ)
    (y : ZMod (q ^ L)) (d : Fin q) : ℝ :=
  if projStep q L μ y = 0 then (if d.val = 0 then 1 else 0)
  else μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) / projStep q L μ y

/-- Canonical `4`-line Cauchy–Schwarz inequality on a `Finset`. -/
private lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ a ∈ s, f a * g a) ^ 2 ≤ (∑ a ∈ s, (f a) ^ 2) * (∑ a ∈ s, (g a) ^ 2) := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 =
      2 * ((∑ a ∈ s, (f a) ^ 2) * (∑ b ∈ s, (g b) ^ 2) - (∑ a ∈ s, f a * g a) ^ 2) := by
    have hterm : ∀ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 =
        (f a) ^ 2 * (∑ b ∈ s, (g b) ^ 2) - 2 * (f a * g a) * (∑ b ∈ s, f b * g b) +
        (g a) ^ 2 * (∑ b ∈ s, (f b) ^ 2) := fun a _ => by
      have h1 : ∀ b ∈ s, (f a * g b - f b * g a) ^ 2 =
          (f a) ^ 2 * (g b) ^ 2 - 2 * (f a * g a) * (f b * g b) + (g a) ^ 2 * (f b) ^ 2 :=
        fun b _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ a ∈ s, 2 * (f a * g a) = 2 * ∑ a ∈ s, f a * g a := (Finset.mul_sum ..).symm
    rw [h2]; ring
  linarith

private lemma sum_sq_le_sq_sum_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hih := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    nlinarith

private lemma shannonEnt_nonneg {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) :
    0 ≤ shannonEnt μ := by
  unfold shannonEnt
  refine Finset.sum_nonneg (fun a _ => ?_)
  by_cases ha : μ a = 0
  · simp [ha]
  · have hpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm ha)
    have hle1 : μ a ≤ 1 := by
      rw [← hμ.2]
      exact Finset.single_le_sum (f := μ) (fun b _ => hμ.1 b) (Finset.mem_univ a)
    have hlog : Real.log (μ a) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
    nlinarith

private lemma shannonEnt_bijective {α β : Type*} [Fintype α] [Fintype β]
    (e : α → β) (he : Function.Bijective e) (μ : β → ℝ) :
    shannonEnt (fun a => μ (e a)) = shannonEnt μ := by
  unfold shannonEnt
  exact Fintype.sum_bijective e he _ _ (fun _ => rfl)

/-- **Pure-Algebra `8`-Line Hellinger–Pinsker Inequality**:
For EVERY `IsProbDist μ`, `IsProbDist ν` with `ν a = 0 → μ a = 0`,
`TV(μ, ν)^2 ≤ ∑_a (√(μ a) - √(ν a))^2 ≤ KL(μ ‖ ν)` (and `0 ≤ KL(μ ‖ ν)` + `KL = 0 ↔ μ = ν`)! -/
private lemma hellinger_pinsker_kl {α : Type*} [Fintype α] {μ ν : α → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (habs : ∀ a, ν a = 0 → μ a = 0) :
    (tvDist μ ν) ^ 2 ≤ ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ∧
    ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ≤ klDiv μ ν ∧
    0 ≤ klDiv μ ν ∧
    (klDiv μ ν = 0 ↔ μ = ν) := by
  -- Step 1: ∑ (√μ - √ν)^2 ≤ KL(μ ‖ ν) via -log t = -2 log(√t) ≥ 2(1 - √t)!
  have hkl_ge_hell : ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ≤ klDiv μ ν := by
    have hterm : ∀ a : α, 2 * μ a - 2 * Real.sqrt (μ a * ν a) ≤ μ a * Real.log (μ a / ν a) := fun a => by
      by_cases ha : μ a = 0
      · simp [ha]
      · have hμpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm ha)
        have hνne : ν a ≠ 0 := fun h0 => ha (habs a h0)
        have hνpos : 0 < ν a := lt_of_le_of_ne (hν.1 a) (Ne.symm hνne)
        have hr_pos : 0 < Real.sqrt (ν a / μ a) := Real.sqrt_pos.mpr (div_pos hνpos hμpos)
        have hlog := Real.log_le_sub_one_of_pos hr_pos
        have hlog_eq : Real.log (μ a / ν a) = -2 * Real.log (Real.sqrt (ν a / μ a)) := by
          have hsq : Real.sqrt (ν a / μ a) * Real.sqrt (ν a / μ a) = ν a / μ a :=
            Real.mul_self_sqrt (le_of_lt (div_pos hνpos hμpos))
          have h1 : Real.log (ν a / μ a) = 2 * Real.log (Real.sqrt (ν a / μ a)) := by
            conv_lhs => rw [← hsq]
            rw [Real.log_mul (ne_of_gt hr_pos) (ne_of_gt hr_pos)]; ring
          have h2 : μ a / ν a = (ν a / μ a)⁻¹ := by field_simp
          rw [h2, Real.log_inv, h1]; ring
        have hmul_sqrt : μ a * Real.sqrt (ν a / μ a) = Real.sqrt (μ a * ν a) := by
          rw [Real.sqrt_div (le_of_lt hνpos), mul_div_assoc',
            show μ a * Real.sqrt (ν a) / Real.sqrt (μ a) =
              Real.sqrt (μ a) * Real.sqrt (ν a) by
              have hs_ne : Real.sqrt (μ a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμpos)
              rw [div_eq_iff hs_ne]
              calc μ a * Real.sqrt (ν a) = (Real.sqrt (μ a) * Real.sqrt (μ a)) * Real.sqrt (ν a) := by
                    rw [Real.mul_self_sqrt (le_of_lt hμpos)]
                _ = Real.sqrt (μ a) * Real.sqrt (ν a) * Real.sqrt (μ a) := by ring,
            ← Real.sqrt_mul (le_of_lt hμpos)]
        have h3 := mul_le_mul_of_nonneg_left hlog (le_of_lt hμpos)
        rw [hlog_eq]
        nlinarith [hmul_sqrt]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
    have hhell_eq : ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 =
        ∑ a : α, (2 * μ a - 2 * Real.sqrt (μ a * ν a)) := by
      have h1 : ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 =
          ∑ a : α, (μ a + ν a - 2 * Real.sqrt (μ a * ν a)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [sub_sq, Real.sq_sqrt (hμ.1 a), Real.sq_sqrt (hν.1 a), Real.sqrt_mul (hμ.1 a)]; ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hμ.2, hν.2,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2]; ring
    unfold klDiv; linarith
  -- Step 2: TV(μ, ν)^2 ≤ ∑ (√μ - √ν)^2 via Cauchy-Schwarz!
  have htv_le_hell : (tvDist μ ν) ^ 2 ≤ ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 := by
    have habs_eq : ∀ a : α, |μ a - ν a| =
        |Real.sqrt (μ a) - Real.sqrt (ν a)| * (Real.sqrt (μ a) + Real.sqrt (ν a)) := fun a => by
      have hnn : 0 ≤ Real.sqrt (μ a) + Real.sqrt (ν a) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← abs_of_nonneg hnn, ← abs_mul]
      congr 1
      have h1 : (Real.sqrt (μ a) - Real.sqrt (ν a)) * (Real.sqrt (μ a) + Real.sqrt (ν a)) =
          (Real.sqrt (μ a)) ^ 2 - (Real.sqrt (ν a)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (hμ.1 a), Real.sq_sqrt (hν.1 a)]
    have hcs := finset_cauchy_schwarz Finset.univ
      (fun a : α => |Real.sqrt (μ a) - Real.sqrt (ν a)|)
      (fun a : α => Real.sqrt (μ a) + Real.sqrt (ν a))
    have hsq_abs : ∑ a : α, |Real.sqrt (μ a) - Real.sqrt (ν a)| ^ 2 =
        ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 :=
      Finset.sum_congr rfl (fun a _ => sq_abs _)
    have hsum_plus : ∑ a : α, (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2 ≤ 4 := by
      have hle : ∀ a : α, (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2 ≤ 2 * (μ a + ν a) := fun a => by
        have hsq := sq_nonneg (Real.sqrt (μ a) - Real.sqrt (ν a))
        have h1 : (Real.sqrt (μ a) + Real.sqrt (ν a)) ^ 2 + (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 =
            2 * ((Real.sqrt (μ a)) ^ 2 + (Real.sqrt (ν a)) ^ 2) := by ring
        rw [Real.sq_sqrt (hμ.1 a), Real.sq_sqrt (hν.1 a)] at h1
        linarith
      have htot := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hle a)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hμ.2, hν.2] at htot
      linarith
    have hhell_nn : 0 ≤ ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 :=
      Finset.sum_nonneg (fun a _ => sq_nonneg _)
    unfold tvDist
    rw [Finset.sum_congr rfl (fun a _ => habs_eq a)]
    rw [hsq_abs] at hcs
    rw [mul_pow]
    nlinarith
  have hkl_nn : 0 ≤ klDiv μ ν := le_trans (sq_nonneg _) (le_trans htv_le_hell hkl_ge_hell)
  refine ⟨htv_le_hell, hkl_ge_hell, hkl_nn, ?_⟩
  constructor
  · intro h0
    have hhell0 : ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 = 0 :=
      le_antisymm (h0 ▸ hkl_ge_hell) (Finset.sum_nonneg (fun a _ => sq_nonneg _))
    funext a
    have ha0 : (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun b : α => (Real.sqrt (μ b) - Real.sqrt (ν b)) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      linarith [sq_nonneg (Real.sqrt (μ a) - Real.sqrt (ν a))]
    have hseq : Real.sqrt (μ a) = Real.sqrt (ν a) := sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    have hsq := congrArg (· ^ 2) hseq
    rwa [Real.sq_sqrt (hμ.1 a), Real.sq_sqrt (hν.1 a)] at hsq
  · intro heq; subst heq; unfold klDiv
    refine Finset.sum_eq_zero (fun a _ => ?_)
    by_cases ha : μ a = 0
    · simp [ha]
    · rw [div_self ha, Real.log_one, mul_zero]

private lemma klDiv_nonneg {α : Type*} [Fintype α] {μ ν : α → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (habs : ∀ a, ν a = 0 → μ a = 0) :
    0 ≤ klDiv μ ν :=
  (hellinger_pinsker_kl hμ hν habs).2.2.1

private lemma shannonEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α] {μ : α → ℝ}
    (hμ : IsProbDist μ) :
    shannonEnt μ ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let unif : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
  have hunif : IsProbDist unif := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [unif, Finset.sum_const, nsmul_eq_mul, hcard_ne]
  have hkl := klDiv_nonneg hμ hunif (fun a h0 => by
    exfalso; dsimp only [unif] at h0
    have hpos : 0 < 1 / (Fintype.card α : ℝ) := by positivity
    linarith)
  have hkl_eq : klDiv μ unif = Real.log (Fintype.card α : ℝ) - shannonEnt μ := by
    unfold klDiv shannonEnt
    have hterm : ∀ a : α, μ a * Real.log (μ a / unif a) =
        μ a * Real.log (μ a) + μ a * Real.log (Fintype.card α : ℝ) := fun a => by
      by_cases ha : μ a = 0
      · simp [ha]
      · dsimp only [unif]
        rw [show μ a / (1 / (Fintype.card α : ℝ)) = μ a * (Fintype.card α : ℝ) by field_simp,
          Real.log_mul ha hcard_ne]; ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    simp only [Finset.sum_neg_distrib]; ring
  linarith

private lemma margDist_isProbDist {σ α : Type*} [Fintype σ] [Fintype α]
    {w : σ → ℝ} {ν : σ → α → ℝ} (hw : IsProbDist w) (hν : ∀ s, w s ≠ 0 → IsProbDist (ν s)) :
    IsProbDist (margDist w ν) := by
  refine ⟨fun x => Finset.sum_nonneg (fun s _ => ?_), ?_⟩
  · by_cases hs : w s = 0
    · simp [hs]
    · exact mul_nonneg (hw.1 s) ((hν s hs).1 x)
  · unfold margDist
    rw [Finset.sum_comm]
    have h1 : ∀ s : σ, ∑ x : α, w s * ν s x = w s := fun s => by
      rw [← Finset.mul_sum]
      by_cases hs : w s = 0
      · simp [hs]
      · rw [(hν s hs).2, mul_one]
    rw [Finset.sum_congr rfl (fun s _ => h1 s), hw.2]

private lemma postDist_isProbDist {σ α : Type*} [Fintype σ] [Fintype α]
    {w : σ → ℝ} {ν : σ → α → ℝ} (hw : IsProbDist w) (hν : ∀ s, w s ≠ 0 → IsProbDist (ν s))
    (x : α) : IsProbDist (postDist w ν x) := by
  have hmarg := margDist_isProbDist hw hν
  unfold postDist
  by_cases hx : margDist w ν x = 0
  · simp only [hx, ↓reduceIte]; exact hw
  · have hxpos : 0 < margDist w ν x := lt_of_le_of_ne (hmarg.1 x) (Ne.symm hx)
    simp only [hx, ↓reduceIte]
    refine ⟨fun s => div_nonneg ?_ (le_of_lt hxpos), ?_⟩
    · by_cases hs : w s = 0
      · simp [hs]
      · exact mul_nonneg (hw.1 s) ((hν s hs).1 x)
    · dsimp only
      rw [Finset.sum_congr rfl (fun s _ => div_eq_mul_inv (w s * ν s x) (margDist w ν x)),
        ← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self hx

/-- **Exact Mixture-KL & Bayes Symmetry Theorem**:
`I(X; S) = H(X) - H(X | S) = ∑_s w(s) KL(ν_s ‖ μ_X) = H(S) - H(S | X) ≥ 0`,
`0 ≤ H(S | X) ≤ H(S)`, and `0 ≤ I(X; S) ≤ min(H(X), H(S))`! -/
private lemma mutualInfo_bayes_symmetry {σ α : Type*} [Fintype σ] [Fintype α]
    {w : σ → ℝ} {ν : σ → α → ℝ} (hw : IsProbDist w) (hν : ∀ s, w s ≠ 0 → IsProbDist (ν s)) :
    IsProbDist (margDist w ν) ∧
    mutualInfo w ν = ∑ s : σ, w s * klDiv (ν s) (margDist w ν) ∧
    0 ≤ mutualInfo w ν ∧
    shannonEnt w + condEnt w ν = shannonEnt (margDist w ν) + postCondEnt w ν ∧
    mutualInfo w ν = shannonEnt w - postCondEnt w ν ∧
    0 ≤ postCondEnt w ν ∧ postCondEnt w ν ≤ shannonEnt w ∧
    mutualInfo w ν ≤ shannonEnt (margDist w ν) ∧ mutualInfo w ν ≤ shannonEnt w := by
  have hμ := margDist_isProbDist hw hν
  have habs : ∀ s : σ, w s ≠ 0 → ∀ x : α, margDist w ν x = 0 → ν s x = 0 := fun s hs x hx0 => by
    have hws_pos : 0 < w s := lt_of_le_of_ne (hw.1 s) (Ne.symm hs)
    have hle : w s * ν s x ≤ margDist w ν x :=
      Finset.single_le_sum (f := fun t => w t * ν t x) (fun t _ => by
        by_cases ht : w t = 0
        · simp [ht]
        · exact mul_nonneg (hw.1 t) ((hν t ht).1 x)) (Finset.mem_univ s)
    have hnn : 0 ≤ ν s x := (hν s hs).1 x
    nlinarith
  have hmix_kl : mutualInfo w ν = ∑ s : σ, w s * klDiv (ν s) (margDist w ν) := by
    unfold mutualInfo condEnt klDiv shannonEnt
    have hterm : ∀ s : σ, w s * ∑ x : α, ν s x * Real.log (ν s x / margDist w ν x) =
        ∑ x : α, w s * ν s x * Real.log (ν s x) - ∑ x : α, w s * ν s x * Real.log (margDist w ν x) := fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hνx : ν s x = 0
        · simp [hνx]
        · have hμne : margDist w ν x ≠ 0 := fun h0 => hνx (habs s hs x h0)
          rw [Real.log_div hνx hμne]; ring
    rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib]
    have h2 : ∑ s : σ, ∑ x : α, w s * ν s x * Real.log (margDist w ν x) =
        ∑ x : α, margDist w ν x * Real.log (margDist w ν x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_mul]; rfl
    have h1 : ∑ s : σ, ∑ x : α, w s * ν s x * Real.log (ν s x) =
        -(∑ s : σ, w s * ∑ x : α, -(ν s x * Real.log (ν s x))) := by
      simp only [Finset.sum_neg_distrib, mul_neg]
      rw [neg_neg]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h1, h2]; simp only [Finset.sum_neg_distrib]; ring
  have hmi_nn : 0 ≤ mutualInfo w ν := by
    rw [hmix_kl]
    refine Finset.sum_nonneg (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · exact mul_nonneg (hw.1 s) (klDiv_nonneg (hν s hs) hμ (habs s hs))
  -- Exact Bayes chain rule via the joint entropy ∑_s ∑_x -(w s * ν s x) log(w s * ν s x):
  have hjoint_fwd : ∑ s : σ, ∑ x : α, -(w s * ν s x * Real.log (w s * ν s x)) =
      shannonEnt w + condEnt w ν := by
    unfold shannonEnt condEnt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · have hterm : ∀ x : α, -(w s * ν s x * Real.log (w s * ν s x)) =
          -(w s * Real.log (w s)) * ν s x + w s * -(ν s x * Real.log (ν s x)) := fun x => by
        by_cases hνx : ν s x = 0
        · simp [hνx]
        · rw [Real.log_mul hs hνx]; ring
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, (hν s hs).2, mul_one]; rfl
  have hjoint_rev : ∑ x : α, ∑ s : σ, -(w s * ν s x * Real.log (w s * ν s x)) =
      shannonEnt (margDist w ν) + postCondEnt w ν := by
    unfold shannonEnt postCondEnt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : margDist w ν x = 0
    · have hzero : ∀ s : σ, w s * ν s x = 0 := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · rw [habs s hs x hx, mul_zero]
      simp [hx, hzero]
    · have hfac : ∀ s : σ, w s * ν s x = margDist w ν x * postDist w ν x s := fun s => by
        unfold postDist; simp only [hx, ↓reduceIte]; field_simp
      have hterm : ∀ s : σ, -(w s * ν s x * Real.log (w s * ν s x)) =
          -(margDist w ν x * Real.log (margDist w ν x)) * postDist w ν x s +
          margDist w ν x * -(postDist w ν x s * Real.log (postDist w ν x s)) := fun s => by
        rw [hfac s]
        by_cases hp : postDist w ν x s = 0
        · simp [hp]
        · rw [Real.log_mul hx hp]; ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, (postDist_isProbDist hw hν x).2, mul_one]; rfl
  have hbayes : shannonEnt w + condEnt w ν = shannonEnt (margDist w ν) + postCondEnt w ν := by
    rw [← hjoint_fwd, ← hjoint_rev, Finset.sum_comm]
  have hmi_sym : mutualInfo w ν = shannonEnt w - postCondEnt w ν := by
    unfold mutualInfo; linarith
  have hpost_nn : 0 ≤ postCondEnt w ν :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (shannonEnt_nonneg (postDist_isProbDist hw hν x)))
  have hcond_nn : 0 ≤ condEnt w ν :=
    Finset.sum_nonneg (fun s _ => by
      by_cases hs : w s = 0
      · simp [hs]
      · exact mul_nonneg (hw.1 s) (shannonEnt_nonneg (hν s hs)))
  exact ⟨hμ, hmix_kl, hmi_nn, hbayes, hmi_sym, hpost_nn, by linarith,
    by unfold mutualInfo; linarith, by linarith⟩

/-! ### Projective Base-`q` Digit Extension & Incremental Deficit `δ_{L+1}` -/

private lemma fiber_sum_zmod_q_step {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    (F : ZMod (q ^ (L + 1)) → ℝ) :
    ∑ x : ZMod (q ^ (L + 1)), F x =
      ∑ y : ZMod (q ^ L), ∑ d : Fin q, F ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) := by
  let e : ZMod (q ^ L) × Fin q → ZMod (q ^ (L + 1)) :=
    fun p => ((p.1.val + p.2.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))
  have he_val : ∀ p : ZMod (q ^ L) × Fin q, (e p).val = p.1.val + p.2.val * q ^ L := fun p => by
    dsimp only [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hy := p.1.val_lt; have hd := p.2.isLt
    have hp : q ^ (L + 1) = q * q ^ L := pow_succ' q L
    have hmul : (p.2.val + 1) * q ^ L ≤ q * q ^ L := Nat.mul_le_mul_right _ hd
    nlinarith
  have he_inj : Function.Injective e := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [he_val a, he_val b] at hv
    have hmod := congrArg (· % q ^ L) hv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] at hmod
    have h1 : a.1 = b.1 := ZMod.val_injective (q ^ L) hmod
    have h2 : a.2 = b.2 := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := q) (n := L) (by omega)) (by omega))
    exact Prod.ext h1 h2
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨he_inj, by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ZMod.card, pow_succ]⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective e he_bij _ F (fun _ => rfl)).symm

private lemma projStep_isProbDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    {μ : ZMod (q ^ (L + 1)) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (projStep q L μ) := by
  refine ⟨fun y => Finset.sum_nonneg (fun d _ => hμ.1 _), ?_⟩
  unfold projStep
  rw [← fiber_sum_zmod_q_step hq L μ, hμ.2]

private lemma digitKernel_isProbDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    {μ : ZMod (q ^ (L + 1)) → ℝ} (hμ : IsProbDist μ) (y : ZMod (q ^ L)) :
    IsProbDist (digitKernel q L μ y) := by
  unfold digitKernel
  by_cases h0 : projStep q L μ y = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨fun d => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin q) (fun d hd => by
      have hne : d.val ≠ 0 := fun h => hd (Fin.ext h)
      simp [hne])]
    simp
  · have hpos : 0 < projStep q L μ y :=
      lt_of_le_of_ne ((projStep_isProbDist hq L hμ).1 y) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    refine ⟨fun d => div_nonneg (hμ.1 _) (le_of_lt hpos), ?_⟩
    dsimp only
    rw [Finset.sum_congr rfl (fun d _ => div_eq_mul_inv _ (projStep q L μ y)),
      ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self h0

/-- **Exact Base-`q` Projective-Tower Step-Entropy & Conditional-KL Incremental Deficit Identity**:
For ANY `q ≥ 2`, ANY `L`, and ANY probability distribution `μ` on `ZMod (q^{L+1})`:
- `H(μ) = H(projStep q L μ) + ∑_y (projStep q L μ y) · H(digitKernel q L μ y)`,
- `shannonDeficit q (L + 1) μ - shannonDeficit q L (projStep q L μ) = ∑_y (projStep q L μ y) · KL(digitKernel q L μ y ‖ Unif(Fin q)) ∈ [0, log q]`,
- `0 ≤ shannonDeficit q L (projStep q L μ) ≤ shannonDeficit q (L + 1) μ ≤ (L + 1) log q`! -/
private lemma projective_step_deficit_kl_identity {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    {μ : ZMod (q ^ (L + 1)) → ℝ} (hμ : IsProbDist μ) :
    let μ_lo := projStep q L μ
    let unif_q : Fin q → ℝ := fun _ => 1 / (q : ℝ)
    shannonEnt μ = shannonEnt μ_lo + ∑ y : ZMod (q ^ L), μ_lo y * shannonEnt (digitKernel q L μ y) ∧
    shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo =
      ∑ y : ZMod (q ^ L), μ_lo y * klDiv (digitKernel q L μ y) unif_q ∧
    0 ≤ shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo ∧
    shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo ≤ Real.log (q : ℝ) ∧
    0 ≤ shannonDeficit q L μ_lo ∧
    shannonDeficit q L μ_lo ≤ shannonDeficit q (L + 1) μ := by
  intro μ_lo unif_q
  have hμ_lo := projStep_isProbDist hq L hμ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hchain : shannonEnt μ = shannonEnt μ_lo +
      ∑ y : ZMod (q ^ L), μ_lo y * shannonEnt (digitKernel q L μ y) := by
    unfold shannonEnt
    rw [fiber_sum_zmod_q_step hq L, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    by_cases hy : μ_lo y = 0
    · have hzero : ∀ d : Fin q, μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) = 0 := fun d => by
        have hle : μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) ≤ μ_lo y :=
          Finset.single_le_sum (f := fun d' : Fin q => μ ((y.val + d'.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))))
            (fun _ _ => hμ.1 _) (Finset.mem_univ d)
        linarith [hμ.1 ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))]
      rw [hy, zero_mul, neg_zero, zero_add]
      trans (0 : ℝ)
      · exact Finset.sum_eq_zero (fun d _ => by rw [hzero d]; simp)
      · symm; exact Finset.sum_eq_zero (fun d _ => by simp)
    · have hfac : ∀ d : Fin q, μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) =
          μ_lo y * digitKernel q L μ y d := fun d => by
        have hne : projStep q L μ y ≠ 0 := hy
        unfold digitKernel; dsimp only [μ_lo]
        simp only [hne, ↓reduceIte]; field_simp [hne]
      have hterm : ∀ d : Fin q,
          -(μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))) *
            Real.log (μ ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1))))) =
          -(μ_lo y * Real.log (μ_lo y)) * digitKernel q L μ y d +
          μ_lo y * -(digitKernel q L μ y d * Real.log (digitKernel q L μ y d)) := fun d => by
        rw [hfac d]
        by_cases hd : digitKernel q L μ y d = 0
        · simp [hd]
        · rw [Real.log_mul hy hd]; ring
      rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_add_distrib, ← Finset.mul_sum,
        (digitKernel_isProbDist hq L hμ y).2, mul_one]
  have hkl_id : ∀ y : ZMod (q ^ L), klDiv (digitKernel q L μ y) unif_q =
      Real.log (q : ℝ) - shannonEnt (digitKernel q L μ y) := fun y => by
    have hk := digitKernel_isProbDist hq L hμ y
    unfold klDiv shannonEnt
    have hterm : ∀ d : Fin q, digitKernel q L μ y d * Real.log (digitKernel q L μ y d / unif_q d) =
        digitKernel q L μ y d * Real.log (digitKernel q L μ y d) +
        digitKernel q L μ y d * Real.log (q : ℝ) := fun d => by
      by_cases hd : digitKernel q L μ y d = 0
      · simp [hd]
      · dsimp only [unif_q]
        rw [show digitKernel q L μ y d / (1 / (q : ℝ)) = digitKernel q L μ y d * (q : ℝ) by field_simp,
          Real.log_mul hd hq_ne]; ring
    rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_add_distrib, ← Finset.sum_mul, hk.2, one_mul]
    simp only [Finset.sum_neg_distrib]; ring
  have hdiff_kl : shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo =
      ∑ y : ZMod (q ^ L), μ_lo y * klDiv (digitKernel q L μ y) unif_q := by
    unfold shannonDeficit
    rw [hchain, show ∑ y : ZMod (q ^ L), μ_lo y * klDiv (digitKernel q L μ y) unif_q =
      ∑ y : ZMod (q ^ L), μ_lo y * (Real.log (q : ℝ) - shannonEnt (digitKernel q L μ y)) from
      Finset.sum_congr rfl (fun y _ => by rw [hkl_id y])]
    have hexp : ∑ y : ZMod (q ^ L), μ_lo y * (Real.log (q : ℝ) - shannonEnt (digitKernel q L μ y)) =
        Real.log (q : ℝ) - ∑ y : ZMod (q ^ L), μ_lo y * shannonEnt (digitKernel q L μ y) := by
      have h1 : ∀ y : ZMod (q ^ L), μ_lo y * (Real.log (q : ℝ) - shannonEnt (digitKernel q L μ y)) =
          μ_lo y * Real.log (q : ℝ) - μ_lo y * shannonEnt (digitKernel q L μ y) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_lo.2, one_mul]
    rw [hexp, Nat.cast_add, Nat.cast_one]; ring
  have hunif_prob : IsProbDist unif_q := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [unif_q, Finset.sum_const, nsmul_eq_mul, hq_ne]
  have hdiff_nn : 0 ≤ shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo := by
    rw [hdiff_kl]
    refine Finset.sum_nonneg (fun y _ => mul_nonneg (hμ_lo.1 y) (klDiv_nonneg (digitKernel_isProbDist hq L hμ y)
      hunif_prob (fun d h0 => by
        exfalso; dsimp only [unif_q] at h0
        have hpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
        linarith)))
  have hdiff_le : shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo ≤ Real.log (q : ℝ) := by
    unfold shannonDeficit
    rw [hchain, Nat.cast_add, Nat.cast_one]
    have hcond_nn : 0 ≤ ∑ y : ZMod (q ^ L), μ_lo y * shannonEnt (digitKernel q L μ y) :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (hμ_lo.1 y) (shannonEnt_nonneg (digitKernel_isProbDist hq L hμ y)))
    linarith
  have hF_lo_nn : 0 ≤ shannonDeficit q L μ_lo := by
    unfold shannonDeficit
    have hle := shannonEnt_le_log_card hμ_lo
    rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hle; linarith
  exact ⟨hchain, hdiff_kl, hdiff_nn, hdiff_le, hF_lo_nn, by linarith⟩


/-!
## Section 1 (`[NQ3A + NP3A]`): Exact Stage-`647` Tail-Sum Conservation, Discrete Concavity `m · δ_{2m}` Squeeze, & Universal Log-Thermometer (`1 / (2 log 2)`)
-/

/-- Canonical base-`q` scale-splitting map `(r, c) ↦ r + q^m · c` from `ZMod (q^m) × ZMod (q^k)` to `ZMod (q^{k+m})`. -/
def splitLift (q k m : ℕ) [NeZero q] (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) : ZMod (q ^ (k + m)) :=
  ((r.val + q ^ m * c.val : ℕ) : ZMod (q ^ (k + m)))

/-- Low-`m`-digit residue projection `ZMod (q^{k+m}) → ZMod (q^m)`. -/
def splitLow (q k m : ℕ) [NeZero q] (x : ZMod (q ^ (k + m))) : ZMod (q ^ m) :=
  ((x.val % q ^ m : ℕ) : ZMod (q ^ m))

/-- High-`k`-digit carry quotient projection `ZMod (q^{k+m}) → ZMod (q^k)`. -/
def splitHigh (q k m : ℕ) [NeZero q] (x : ZMod (q ^ (k + m))) : ZMod (q ^ k) :=
  ((x.val / q ^ m : ℕ) : ZMod (q ^ k))

/-- Low-digit marginal `lowDigitLaw q k m β r = ∑_c β(r + q^m c)` on `ZMod (q^m)`. -/
def lowDigitLaw (q k m : ℕ) [NeZero q] (β : ZMod (q ^ (k + m)) → ℝ) (r : ZMod (q ^ m)) : ℝ :=
  ∑ c : ZMod (q ^ k), β (splitLift q k m r c)

/-- Conditional carry kernel `κ_r(c) = β(r + q^m c) / lowDigitLaw β r` on `ZMod (q^k)`. -/
noncomputable def carryKernel (q k m : ℕ) [NeZero q] (β : ZMod (q ^ (k + m)) → ℝ)
    (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) : ℝ :=
  if lowDigitLaw q k m β r = 0 then (if c = 0 then 1 else 0)
  else β (splitLift q k m r c) / lowDigitLaw q k m β r

/-- Conditional affine-splitting law `Law(q^m X_k + B_m mod q^{k+m})`. -/
def affineSplitLaw (q k m : ℕ) [NeZero q] (μ_k : ZMod (q ^ k) → ℝ) (β : ZMod (q ^ (k + m)) → ℝ)
    (x : ZMod (q ^ (k + m))) : ℝ :=
  ∑ y : ZMod (q ^ k), μ_k y * β (x - ((q ^ m * y.val : ℕ) : ZMod (q ^ (k + m))))

/-- Pure nonlinear carry-convolution entropy gain `Δ_carry(k, m)`. -/
noncomputable def deltaCarryEnt {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) : ℝ :=
  ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
    lowDigitLaw q k m (β s) r *
      (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k)

/-- Incremental deficit sequence `δ_j := F(j) - F(j - 1)` for `j ≥ 1`. -/
def deficitInc (F : ℕ → ℝ) (j : ℕ) : ℝ := F j - F (j - 1)

/-- Universal Log-Thermometer `T(F, m) := m · δ_{2m} / (F(2m) - F(m))` (`[NQ3A]`). -/
noncomputable def logThermometer (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * deficitInc F (2 * m) / (F (2 * m) - F m)

private lemma splitLift_val {q : ℕ} [NeZero q] (k m : ℕ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    (splitLift q k m r c).val = r.val + q ^ m * c.val := by
  unfold splitLift; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hr := r.val_lt; have hc := c.val_lt
  have hp : q ^ (k + m) = q ^ m * q ^ k := by rw [add_comm, pow_add]
  have h1 : q ^ m * c.val + q ^ m ≤ q ^ m * q ^ k := by
    calc q ^ m * c.val + q ^ m = q ^ m * (c.val + 1) := by ring
      _ ≤ q ^ m * q ^ k := Nat.mul_le_mul_left _ hc
  omega

private lemma splitLift_bijective (q k m : ℕ) [NeZero q] :
    Function.Bijective (fun p : ZMod (q ^ m) × ZMod (q ^ k) => splitLift q k m p.1 p.2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (splitLow q k m x, splitHigh q k m x), ?_, ?_⟩
  · rintro ⟨r, c⟩
    have hqm_pos : 0 < q ^ m := Nat.pow_pos (NeZero.pos q)
    apply Prod.ext
    · unfold splitLow; dsimp only; apply ZMod.val_injective
      rw [splitLift_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt,
        ZMod.val_natCast, Nat.mod_eq_of_lt r.val_lt]
    · unfold splitHigh; dsimp only; apply ZMod.val_injective
      rw [splitLift_val, Nat.add_mul_div_left _ _ hqm_pos, Nat.div_eq_of_lt r.val_lt, zero_add,
        ZMod.val_natCast, Nat.mod_eq_of_lt c.val_lt]
  · intro x
    apply ZMod.val_injective
    have hqm_pos : 0 < q ^ m := Nat.pow_pos (NeZero.pos q)
    have hlt_low : x.val % q ^ m < q ^ m := Nat.mod_lt _ hqm_pos
    have hlt_high : x.val / q ^ m < q ^ k := by
      have hx := x.val_lt
      have hp : q ^ (k + m) = q ^ m * q ^ k := by rw [add_comm, pow_add]
      exact Nat.div_lt_of_lt_mul (by linarith)
    rw [splitLift_val]; unfold splitLow splitHigh
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_low, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_high]
    have hdm := Nat.div_add_mod x.val (q ^ m); omega

private lemma probConv_isProbDist {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) : IsProbDist (probConv M μ κ) := by
  refine ⟨fun x => Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 y) (hκ.1 _)), ?_⟩
  unfold probConv
  rw [Finset.sum_comm]
  have h1 : ∀ y : ZMod M, ∑ x : ZMod M, μ y * κ (x - y) = μ y := fun y => by
    rw [← Finset.mul_sum]
    have hbij : Function.Bijective (fun x : ZMod M => x - y) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z + y, fun x => sub_add_cancel x y, fun z => add_sub_cancel_right z y⟩
    rw [Fintype.sum_bijective _ hbij _ κ (fun _ => rfl), hκ.2, mul_one]
  rw [Finset.sum_congr rfl (fun y _ => h1 y), hμ.2]

private lemma probConv_eq_margDist_trans {M : ℕ} [NeZero M] (μ κ : ZMod M → ℝ) :
    probConv M μ κ = margDist κ (fun c => transDist M c μ) := by
  funext x; unfold probConv margDist transDist
  have hbij : Function.Bijective (fun y : ZMod M => x - y) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun c => x - c, fun y => sub_sub_cancel x y, fun c => sub_sub_cancel x c⟩
  exact Fintype.sum_bijective (fun y => x - y) hbij _ (fun c => κ c * μ (x - c))
    (fun y => by rw [sub_sub_cancel, mul_comm])

private lemma transDist_isProbDist {M : ℕ} [NeZero M] (c : ZMod M) {μ : ZMod M → ℝ}
    (hμ : IsProbDist μ) : IsProbDist (transDist M c μ) := by
  refine ⟨fun x => hμ.1 (x - c), ?_⟩
  unfold transDist
  have hbij : Function.Bijective (fun x : ZMod M => x - c) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun z => z + c, fun x => sub_add_cancel x c, fun z => add_sub_cancel_right z c⟩
  exact (Fintype.sum_bijective _ hbij _ μ (fun _ => rfl)).trans hμ.2

private lemma shannonEnt_transDist {M : ℕ} [NeZero M] (c : ZMod M) (μ : ZMod M → ℝ) :
    shannonEnt (transDist M c μ) = shannonEnt μ := by
  have hbij : Function.Bijective (fun x : ZMod M => x - c) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun z => z + c, fun x => sub_add_cancel x c, fun z => add_sub_cancel_right z c⟩
  exact shannonEnt_bijective (fun x => x - c) hbij μ

/-- **Exact Mixture-KL Representation of Convolution Entropy Gain**:
`H(μ * κ) - H(μ) = ∑_c κ(c) · KL(τ_c μ ‖ μ * κ) ≥ 0`! -/
private lemma shannonEnt_probConv_sub_eq_kl {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) :
    shannonEnt (probConv M μ κ) - shannonEnt μ =
      ∑ c : ZMod M, κ c * klDiv (transDist M c μ) (probConv M μ κ) ∧
    0 ≤ shannonEnt (probConv M μ κ) - shannonEnt μ := by
  have hmix := mutualInfo_bayes_symmetry hκ (fun c _ => transDist_isProbDist c hμ)
  have hcond_eq : condEnt κ (fun c => transDist M c μ) = shannonEnt μ := by
    unfold condEnt
    rw [Finset.sum_congr rfl (fun c _ => by rw [shannonEnt_transDist c μ]), ← Finset.sum_mul, hκ.2, one_mul]
  have hmi_eq : mutualInfo κ (fun c => transDist M c μ) = shannonEnt (probConv M μ κ) - shannonEnt μ := by
    unfold mutualInfo; rw [← probConv_eq_margDist_trans μ κ, hcond_eq]
  rw [← hmi_eq, probConv_eq_margDist_trans μ κ]
  exact ⟨hmix.2.1, hmix.2.2.1⟩

private lemma lowDigitLaw_isProbDist {q : ℕ} [NeZero q] (k m : ℕ) {β : ZMod (q ^ (k + m)) → ℝ}
    (hβ : IsProbDist β) : IsProbDist (lowDigitLaw q k m β) := by
  refine ⟨fun r => Finset.sum_nonneg (fun c _ => hβ.1 _), ?_⟩
  unfold lowDigitLaw
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ (splitLift_bijective q k m) _ β (fun _ => rfl)).trans hβ.2

private lemma carryKernel_isProbDist {q : ℕ} [NeZero q] (k m : ℕ) {β : ZMod (q ^ (k + m)) → ℝ}
    (hβ : IsProbDist β) (r : ZMod (q ^ m)) : IsProbDist (carryKernel q k m β r) := by
  unfold carryKernel
  by_cases h0 : lowDigitLaw q k m β r = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨fun c => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_eq_single 0 (fun c hc => by simp [hc])]; simp
  · have hpos : 0 < lowDigitLaw q k m β r :=
      lt_of_le_of_ne ((lowDigitLaw_isProbDist k m hβ).1 r) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    refine ⟨fun c => div_nonneg (hβ.1 _) (le_of_lt hpos), ?_⟩
    dsimp only
    rw [Finset.sum_congr rfl (fun c _ => div_eq_mul_inv (β (splitLift q k m r c)) (lowDigitLaw q k m β r)),
      ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self h0

private lemma affineSplitLaw_splitLift {q : ℕ} [NeZero q] (k m : ℕ)
    (μ_k : ZMod (q ^ k) → ℝ) {β : ZMod (q ^ (k + m)) → ℝ} (hβ : IsProbDist β)
    (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    affineSplitLaw q k m μ_k β (splitLift q k m r c) =
      lowDigitLaw q k m β r * probConv (q ^ k) μ_k (carryKernel q k m β r) c := by
  have hsub : ∀ y : ZMod (q ^ k),
      splitLift q k m r c - ((q ^ m * y.val : ℕ) : ZMod (q ^ (k + m))) =
      splitLift q k m r (c - y) := fun y => by
    unfold splitLift
    have hcy : ((q ^ m * (c - y).val : ℕ) : ZMod (q ^ (k + m))) =
        ((q ^ m * c.val : ℕ) : ZMod (q ^ (k + m))) - ((q ^ m * y.val : ℕ) : ZMod (q ^ (k + m))) := by
      have h1 : (c - y).val = (c.val + q ^ k - y.val) % q ^ k := by
        have hc_eq : c - y = ((c.val + q ^ k - y.val : ℕ) : ZMod (q ^ k)) := by
          have hy_le : y.val ≤ c.val + q ^ k := by have := y.val_lt; omega
          rw [Nat.cast_sub hy_le, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
            ZMod.natCast_self, add_zero]
        rw [hc_eq, ZMod.val_natCast]
      rw [h1]
      have hdm := Nat.div_add_mod (c.val + q ^ k - y.val) (q ^ k)
      have hp : q ^ (k + m) = q ^ m * q ^ k := by rw [add_comm, pow_add]
      have hy_le : y.val ≤ c.val + q ^ k := by have := y.val_lt; omega
      have hmul_eq : q ^ m * ((c.val + q ^ k - y.val) % q ^ k) +
          q ^ (k + m) * ((c.val + q ^ k - y.val) / q ^ k) + q ^ m * y.val =
          q ^ m * c.val + q ^ (k + m) := by
        calc q ^ m * ((c.val + q ^ k - y.val) % q ^ k) +
              q ^ (k + m) * ((c.val + q ^ k - y.val) / q ^ k) + q ^ m * y.val
            = q ^ m * (q ^ k * ((c.val + q ^ k - y.val) / q ^ k) +
                (c.val + q ^ k - y.val) % q ^ k) + q ^ m * y.val := by rw [hp]; ring
          _ = q ^ m * (c.val + q ^ k - y.val) + q ^ m * y.val := by rw [hdm]
          _ = q ^ m * ((c.val + q ^ k - y.val) + y.val) := by ring
          _ = q ^ m * (c.val + q ^ k) := by rw [Nat.sub_add_cancel hy_le]
          _ = q ^ m * c.val + q ^ (k + m) := by rw [hp]; ring
      have hc := congrArg (fun n : ℕ => (n : ZMod (q ^ (k + m)))) hmul_eq
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      linear_combination hc
    rw [Nat.cast_add, Nat.cast_add, hcy]; ring
  unfold affineSplitLaw probConv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hsub y]; unfold carryKernel
  by_cases h0 : lowDigitLaw q k m β r = 0
  · have hβ0 : β (splitLift q k m r (c - y)) = 0 := by
      have hle : β (splitLift q k m r (c - y)) ≤ lowDigitLaw q k m β r :=
        Finset.single_le_sum (f := fun t => β (splitLift q k m r t)) (fun t _ => hβ.1 _) (Finset.mem_univ (c - y))
      linarith [hβ.1 (splitLift q k m r (c - y))]
    rw [h0, hβ0, mul_zero, zero_mul]
  · simp only [h0, ↓reduceIte]; field_simp

private lemma shannonEnt_affineSplitLaw {q : ℕ} [NeZero q] (k m : ℕ)
    {μ_k : ZMod (q ^ k) → ℝ} {β : ZMod (q ^ (k + m)) → ℝ}
    (hμ : IsProbDist μ_k) (hβ : IsProbDist β) :
    IsProbDist (affineSplitLaw q k m μ_k β) ∧
    shannonEnt (affineSplitLaw q k m μ_k β) =
      shannonEnt (lowDigitLaw q k m β) +
      ∑ r : ZMod (q ^ m), lowDigitLaw q k m β r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m β r)) := by
  have hr_prob := lowDigitLaw_isProbDist k m hβ
  have hprob : IsProbDist (affineSplitLaw q k m μ_k β) := by
    refine ⟨fun x => Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 y) (hβ.1 _)), ?_⟩
    rw [← Fintype.sum_bijective _ (splitLift_bijective q k m) _ (affineSplitLaw q k m μ_k β) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ r : ZMod (q ^ m), ∑ c : ZMod (q ^ k), affineSplitLaw q k m μ_k β (splitLift q k m r c) =
        lowDigitLaw q k m β r := fun r => by
      rw [Finset.sum_congr rfl (fun c _ => affineSplitLaw_splitLift k m μ_k hβ r c),
        ← Finset.mul_sum, (probConv_isProbDist hμ (carryKernel_isProbDist k m hβ r)).2, mul_one]
    rw [Finset.sum_congr rfl (fun r _ => hinner r), hr_prob.2]
  refine ⟨hprob, ?_⟩
  rw [← shannonEnt_bijective _ (splitLift_bijective q k m) (affineSplitLaw q k m μ_k β)]
  unfold shannonEnt
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  by_cases hr0 : lowDigitLaw q k m β r = 0
  · have hzero : ∀ c : ZMod (q ^ k), affineSplitLaw q k m μ_k β (splitLift q k m r c) = 0 := fun c => by
      rw [affineSplitLaw_splitLift k m μ_k hβ r c, hr0, zero_mul]
    simp [hr0, hzero]
  · have hterm : ∀ c : ZMod (q ^ k),
        -(affineSplitLaw q k m μ_k β (splitLift q k m r c) *
          Real.log (affineSplitLaw q k m μ_k β (splitLift q k m r c))) =
        -(lowDigitLaw q k m β r * Real.log (lowDigitLaw q k m β r)) *
          probConv (q ^ k) μ_k (carryKernel q k m β r) c +
        lowDigitLaw q k m β r *
          -(probConv (q ^ k) μ_k (carryKernel q k m β r) c *
            Real.log (probConv (q ^ k) μ_k (carryKernel q k m β r) c)) := fun c => by
      rw [affineSplitLaw_splitLift k m μ_k hβ r c]
      by_cases hp0 : probConv (q ^ k) μ_k (carryKernel q k m β r) c = 0
      · simp [hp0]
      · rw [Real.log_mul hr0 hp0]; ring
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
      (probConv_isProbDist hμ (carryKernel_isProbDist k m hβ r)).2, mul_one]

/-- **Exact `3`-Way Conditional Mutual Information & Carry-Convolution Fekete Identity (`[NP3A + NQ3A]`)**:
Proves BOTH the `X`-side AND `S`-side forms of `I(X_{k+m}; S_m | X_m)` (`I(X_{k+m}; S_m) - I(X_m; S_m)
= H(S_m | X_m) - H(S_m | X_{k+m}) ≥ 0`), `0 ≤ Δ_carry`, AND the exact Fekete identity
`F(k+m) + I_cond + Δ_carry = F(k) + F(m)`! -/
private lemma affineSplit_fekete_and_cond_mi {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (k m : ℕ)
    {w : σ → ℝ} {μ_k : ZMod (q ^ k) → ℝ} {β : σ → ZMod (q ^ (k + m)) → ℝ}
    (hw : IsProbDist w) (hμ : IsProbDist μ_k) (hβ : ∀ s, w s ≠ 0 → IsProbDist (β s)) :
    let ν_tot : σ → ZMod (q ^ (k + m)) → ℝ := fun s => affineSplitLaw q k m μ_k (β s)
    let ν_low : σ → ZMod (q ^ m) → ℝ := fun s => lowDigitLaw q k m (β s)
    let μ_tot := margDist w ν_tot
    let μ_low := margDist w ν_low
    let I_tot := mutualInfo w ν_tot
    let I_low := mutualInfo w ν_low
    let I_cond := I_tot - I_low
    let Δ_c := deltaCarryEnt q k m w μ_k β
    IsProbDist μ_tot ∧ IsProbDist μ_low ∧
    I_cond = postCondEnt w ν_low - postCondEnt w ν_tot ∧
    0 ≤ I_cond ∧ 0 ≤ Δ_c ∧
    shannonDeficit q (k + m) μ_tot + I_cond + Δ_c =
      shannonDeficit q k μ_k + shannonDeficit q m μ_low := by
  intro ν_tot ν_low μ_tot μ_low I_tot I_low I_cond Δ_c
  have hν_tot : ∀ s, w s ≠ 0 → IsProbDist (ν_tot s) := fun s hs => (shannonEnt_affineSplitLaw k m hμ (hβ s hs)).1
  have hν_low : ∀ s, w s ≠ 0 → IsProbDist (ν_low s) := fun s hs => lowDigitLaw_isProbDist k m (hβ s hs)
  have hsym_tot := mutualInfo_bayes_symmetry hw hν_tot
  have hsym_low := mutualInfo_bayes_symmetry hw hν_low
  have hI_S_side : I_cond = postCondEnt w ν_low - postCondEnt w ν_tot := by
    dsimp only [I_cond, I_tot, I_low]
    rw [hsym_tot.2.2.2.2.1, hsym_low.2.2.2.2.1]; ring
  have hΔ_nn : 0 ≤ Δ_c := by
    dsimp only [Δ_c]; unfold deltaCarryEnt
    refine Finset.sum_nonneg (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · exact mul_nonneg (hw.1 s) (Finset.sum_nonneg (fun r _ =>
        mul_nonneg ((hν_low s hs).1 r) (shannonEnt_probConv_sub_eq_kl hμ (carryKernel_isProbDist k m (hβ s hs) r)).2))
  -- Prove 0 ≤ I_cond by chain rule on μ_tot in split coordinates (r, c) + mixture concavity!
  let totHigh : ZMod (q ^ m) → ZMod (q ^ k) → ℝ := fun r c =>
    if μ_low r = 0 then (if c = 0 then 1 else 0)
    else μ_tot (splitLift q k m r c) / μ_low r
  have htot_eq : ∀ r c, μ_tot (splitLift q k m r c) =
      ∑ s : σ, w s * (ν_low s r * probConv (q ^ k) μ_k (carryKernel q k m (β s) r) c) := fun r c => by
    dsimp only [μ_tot, margDist, ν_tot, ν_low]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · rw [affineSplitLaw_splitLift k m μ_k (hβ s hs) r c]
  have htot_sum_c : ∀ r, ∑ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = μ_low r := fun r => by
    rw [Finset.sum_congr rfl (fun c _ => htot_eq r c), Finset.sum_comm]
    dsimp only [μ_low, margDist, ν_low]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum]
    by_cases hs : w s = 0
    · simp [hs]
    · rw [← Finset.mul_sum, (probConv_isProbDist hμ (carryKernel_isProbDist k m (hβ s hs) r)).2, mul_one]
  have htotHigh_prob : ∀ r, IsProbDist (totHigh r) := fun r => by
    dsimp only [totHigh]
    by_cases hr0 : μ_low r = 0
    · simp only [hr0, ↓reduceIte]
      refine ⟨fun c => by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Fintype.sum_eq_single 0 (fun c hc => by simp [hc])]; simp
    · have hrpos : 0 < μ_low r := lt_of_le_of_ne (hsym_low.1.1 r) (Ne.symm hr0)
      simp only [hr0, ↓reduceIte]
      refine ⟨fun c => div_nonneg (hsym_tot.1.1 _) (le_of_lt hrpos), ?_⟩
      dsimp only
      rw [Finset.sum_congr rfl (fun c _ => div_eq_mul_inv (μ_tot (splitLift q k m r c)) (μ_low r)),
        ← Finset.sum_mul, ← div_eq_mul_inv, htot_sum_c r, div_self hr0]
  have hchain_tot : shannonEnt μ_tot =
      shannonEnt μ_low + ∑ r : ZMod (q ^ m), μ_low r * shannonEnt (totHigh r) := by
    rw [← shannonEnt_bijective _ (splitLift_bijective q k m) μ_tot]
    unfold shannonEnt
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    by_cases hr0 : μ_low r = 0
    · have hzero : ∀ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = 0 := fun c => by
        have hle : μ_tot (splitLift q k m r c) ≤ ∑ c' : ZMod (q ^ k), μ_tot (splitLift q k m r c') :=
          Finset.single_le_sum (f := fun c' => μ_tot (splitLift q k m r c')) (fun _ _ => hsym_tot.1.1 _) (Finset.mem_univ c)
        rw [htot_sum_c r, hr0] at hle; linarith [hsym_tot.1.1 (splitLift q k m r c)]
      simp [hr0, hzero]
    · have hfac : ∀ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = μ_low r * totHigh r c := fun c => by
        dsimp only [totHigh]; simp only [hr0, ↓reduceIte]; field_simp
      have hterm : ∀ c : ZMod (q ^ k),
          -(μ_tot (splitLift q k m r c) * Real.log (μ_tot (splitLift q k m r c))) =
          -(μ_low r * Real.log (μ_low r)) * totHigh r c +
          μ_low r * -(totHigh r c * Real.log (totHigh r c)) := fun c => by
        rw [hfac c]
        by_cases hc : totHigh r c = 0
        · simp [hc]
        · rw [Real.log_mul hr0 hc]; ring
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
        (htotHigh_prob r).2, mul_one]
  have hchain_cond : condEnt w ν_tot = condEnt w ν_low +
      ∑ r : ZMod (q ^ m), ∑ s : σ, w s * ν_low s r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := by
    unfold condEnt
    have h1 : ∀ s : σ, w s * shannonEnt (ν_tot s) =
        w s * shannonEnt (ν_low s) +
        ∑ r : ZMod (q ^ m), w s * ν_low s r *
          shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · dsimp only [ν_tot, ν_low]
        rw [(shannonEnt_affineSplitLaw k m hμ (hβ s hs)).2, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_add_distrib, Finset.sum_comm]
  have hper_r : ∀ r : ZMod (q ^ m),
      ∑ s : σ, w s * ν_low s r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) ≤
      μ_low r * shannonEnt (totHigh r) := fun r => by
    by_cases hr0 : μ_low r = 0
    · have hws0 : ∀ s : σ, w s * ν_low s r = 0 := fun s => by
        have hle : w s * ν_low s r ≤ μ_low r :=
          Finset.single_le_sum (f := fun t => w t * ν_low t r) (fun t _ => by
            by_cases ht : w t = 0
            · simp [ht]
            · exact mul_nonneg (hw.1 t) ((hν_low t ht).1 r)) (Finset.mem_univ s)
        have hnn : 0 ≤ w s * ν_low s r := by
          by_cases hs : w s = 0
          · simp [hs]
          · exact mul_nonneg (hw.1 s) ((hν_low s hs).1 r)
        linarith
      simp [hr0, hws0]
    · have hrpos : 0 < μ_low r := lt_of_le_of_ne (hsym_low.1.1 r) (Ne.symm hr0)
      let wr : σ → ℝ := fun s => w s * ν_low s r / μ_low r
      have hwr : IsProbDist wr := by
        refine ⟨fun s => div_nonneg ?_ (le_of_lt hrpos), ?_⟩
        · by_cases hs : w s = 0
          · simp [hs]
          · exact mul_nonneg (hw.1 s) ((hν_low s hs).1 r)
        · dsimp only [wr]
          rw [Finset.sum_congr rfl (fun s _ => div_eq_mul_inv (w s * ν_low s r) (μ_low r)),
            ← Finset.sum_mul, ← div_eq_mul_inv]
          exact div_self hr0
      have hmix := mutualInfo_bayes_symmetry hwr
        (ν := fun s => probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) (fun s hs => by
          have hws : w s ≠ 0 := fun h0 => hs (by dsimp only [wr]; simp [h0])
          exact probConv_isProbDist hμ (carryKernel_isProbDist k m (hβ s hws) r))
      have hmarg_eq : margDist wr (fun s => probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) = totHigh r := by
        funext c; unfold margDist; dsimp only [wr, totHigh]; simp only [hr0, ↓reduceIte]
        rw [htot_eq r c, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      have hmi_nn := hmix.2.2.1
      unfold mutualInfo condEnt at hmi_nn
      rw [hmarg_eq] at hmi_nn
      have hmul := mul_le_mul_of_nonneg_left hmi_nn (le_of_lt hrpos)
      rw [mul_zero, mul_sub, Finset.mul_sum] at hmul
      have hcancel : ∑ s : σ, μ_low r * (wr s * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) =
          ∑ s : σ, w s * ν_low s r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp only [wr]; field_simp
      linarith
  have hI_cond_nn : 0 ≤ I_cond := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hper_r r)
    dsimp only [I_cond, I_tot, I_low]; unfold mutualInfo
    rw [hchain_tot, hchain_cond]; linarith
  have hΔ_eq : Δ_c = condEnt w ν_tot - condEnt w ν_low - shannonEnt μ_k := by
    dsimp only [Δ_c]; unfold deltaCarryEnt
    have h1 : ∀ s : σ, w s * ∑ r : ZMod (q ^ m), ν_low s r *
          (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
        (∑ r : ZMod (q ^ m), w s * ν_low s r *
          shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) -
        w s * shannonEnt μ_k := fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · have hsub : ∀ r : ZMod (q ^ m), ν_low s r *
            (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
          ν_low s r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) -
          ν_low s r * shannonEnt μ_k := fun r => by ring
        rw [Finset.sum_congr rfl (fun r _ => hsub r), Finset.sum_sub_distrib, ← Finset.sum_mul,
          (hν_low s hs).2, one_mul, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul,
      Finset.sum_comm]
    linarith [hchain_cond]
  have hfek : shannonDeficit q (k + m) μ_tot + I_cond + Δ_c =
      shannonDeficit q k μ_k + shannonDeficit q m μ_low := by
    unfold shannonDeficit
    dsimp only [I_cond, I_tot, I_low]; unfold mutualInfo
    rw [Nat.cast_add, hΔ_eq]; ring
  exact ⟨hsym_tot.1, hsym_low.1, hI_S_side, hI_cond_nn, hΔ_nn, hfek⟩

/-! ### Exact Stage-`647` Tail-Sum Telescoping, Discrete Concavity, & Universal Log-Thermometer -/

private lemma deficitInc_sum_Icc (F : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, deficitInc F j = F b - F a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ n ih =>
    by_cases hle : a ≤ n
    · have hsplit : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc (a + 1) n := by simp
      rw [hsplit, Finset.sum_insert hnot, ih hle]
      unfold deficitInc; simp only [Nat.add_sub_cancel]; ring
    · have heq : a = n + 1 := by omega
      subst heq
      have hemp : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, sub_self]

/-- Exact discrete-concavity limit equivalence: for ANY nonnegative nonincreasing sequence `δ`,
`δ_L → 0 ↔ F(L)/L → 0` (where `F(L) = ∑_{j=1}^L δ_j`)! -/
private lemma concave_inc_tendsto_zero_iff {F : ℕ → ℝ} (hF0 : F 0 = 0)
    (hnn : ∀ j, 1 ≤ j → 0 ≤ deficitInc F j)
    (hdec : ∀ j, 1 ≤ j → deficitInc F (j + 1) ≤ deficitInc F j) :
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → deficitInc F b ≤ deficitInc F a) ∧
    (∀ k m : ℕ, 1 ≤ m →
      (m : ℝ) * deficitInc F (k + m) ≤ F (k + m) - F k ∧
      F (k + m) - F k ≤ (m : ℝ) * deficitInc F (k + 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → deficitInc F L < ε) ↔
     (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → F L / (L : ℝ) < ε)) := by
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → deficitInc F b ≤ deficitInc F a := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ n ih =>
      by_cases heq : a = n + 1
      · subst heq; exact le_refl _
      · exact le_trans (hdec n (by omega)) (ih (by omega))
  have hsqz : ∀ k m : ℕ, 1 ≤ m →
      (m : ℝ) * deficitInc F (k + m) ≤ F (k + m) - F k ∧
      F (k + m) - F k ≤ (m : ℝ) * deficitInc F (k + 1) := by
    intro k m hm
    rw [← deficitInc_sum_Icc F k (k + m) (by omega)]
    have hcard : (Finset.Icc (k + 1) (k + m)).card = m := by rw [Nat.card_Icc]; omega
    constructor
    · have h1 : (m : ℝ) * deficitInc F (k + m) = ∑ _j ∈ Finset.Icc (k + 1) (k + m), deficitInc F (k + m) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [h1]
      exact Finset.sum_le_sum (fun j hj => hmono j (k + m) (by have := (Finset.mem_Icc.mp hj).1; omega)
        (Finset.mem_Icc.mp hj).2)
    · have h1 : (m : ℝ) * deficitInc F (k + 1) = ∑ _j ∈ Finset.Icc (k + 1) (k + m), deficitInc F (k + 1) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [h1]
      exact Finset.sum_le_sum (fun j hj => hmono (k + 1) j (by omega) (Finset.mem_Icc.mp hj).1)
  refine ⟨hmono, hsqz, ?_, ?_⟩
  · intro hδ ε hε
    rcases hδ (ε / 2) (by linarith) with ⟨K, hK1, hK⟩
    have hFK_nn : 0 ≤ F K := by
      have := (hsqz 0 K hK1).1
      rw [zero_add, hF0, sub_zero] at this
      exact le_trans (mul_nonneg (Nat.cast_nonneg K) (hnn K hK1)) this
    rcases exists_nat_gt (2 * F K / ε) with ⟨M1, hM1⟩
    set L0 := max (K + 1) (max 1 M1)
    refine ⟨L0, le_trans (le_max_left 1 M1) (le_max_right _ _), fun L hL => ?_⟩
    have hKL : K + 1 ≤ L := le_trans (le_max_left _ _) hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1_le : (M1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 M1) (le_trans (le_max_right _ _) hL))
    have hFK_div : F K / (L : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hL_pos]
      have h1 : 2 * F K / ε < (L : ℝ) := lt_of_lt_of_le hM1 hM1_le
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have htail := (hsqz K (L - K) (by omega)).2
    rw [Nat.add_sub_cancel' (by omega : K ≤ L)] at htail
    have hδK : deficitInc F (K + 1) < ε / 2 := hK (K + 1) (by omega)
    have htail_lt : F L - F K < (L : ℝ) * (ε / 2) := by
      have h1 : ((L - K : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L K)
      have h2 : ((L - K : ℕ) : ℝ) * deficitInc F (K + 1) < (L : ℝ) * (ε / 2) := by
        have hpos : (0 : ℝ) < ((L - K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        calc ((L - K : ℕ) : ℝ) * deficitInc F (K + 1) < ((L - K : ℕ) : ℝ) * (ε / 2) :=
              mul_lt_mul_of_pos_left hδK hpos
          _ ≤ (L : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
    rw [div_lt_iff₀ hL_pos]
    have hFK_lt : F K < (L : ℝ) * (ε / 2) := by
      have := (div_lt_iff₀ hL_pos).mp hFK_div; linarith
    linarith
  · intro hF ε hε
    rcases hF ε hε with ⟨L0, hL0, hL⟩
    refine ⟨L0, hL0, fun L hL1 => ?_⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := (hsqz 0 L (by omega)).1
    rw [zero_add, hF0, sub_zero] at h1
    have h2 : deficitInc F L ≤ F L / (L : ℝ) := (le_div_iff₀ hL_pos).mpr (by linarith)
    exact lt_of_le_of_lt h2 (hL L hL1)

/-- **Exact Analytic Two-Sided Sandwich for the Harmonic Log-Thermometer (`δ_j = c / j`)**:
For EVERY `c > 0` and EVERY `m ≥ 1`,
`1 / (2 log 2) ≤ logThermometer (fun L => c * ∑_{j ∈ Icc 1 L} 1/j) m ≤ 1 / (2 log((2m+1)/(m+1)))`! -/
private lemma harmonic_logThermometer_sandwich {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    let F_log : ℕ → ℝ := fun L => c * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ)
    1 / (2 * Real.log 2) ≤ logThermometer F_log m ∧
    logThermometer F_log m ≤ 1 / (2 * Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  intro F_log
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinc : ∀ L : ℕ, 1 ≤ L → deficitInc F_log L = c / (L : ℝ) := fun L hL => by
    unfold deficitInc; dsimp only [F_log]
    have hsplit : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L ∉ Finset.Icc 1 (L - 1) := by simp; omega
    rw [hsplit, Finset.sum_insert hnot]; ring
  have hdiff : F_log (2 * m) - F_log m = c * ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ) := by
    rw [← deficitInc_sum_Icc F_log m (2 * m) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hinc j (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring
  -- Lower bound: ∑_{j=m+1}^{2m} 1/j ≥ log((2m+1)/(m+1)) via log(1 + 1/j) ≤ 1/j!
  have hsum_ge : Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc (m + 1) (2 * m),
        Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := fun j hj => by
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (by positivity) (ne_of_gt hj_pos)] at hlog
      have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (1 : ℝ) / (j : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      linarith
    have htel : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have htel_aux : ∀ a b : ℕ, a ≤ b →
          ∑ j ∈ Finset.Icc (a + 1) b, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
          Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; simp
        | succ n ih =>
          by_cases hle : a ≤ n
          · have hsplit : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : n + 1 ∉ Finset.Icc (a + 1) n := by simp
            rw [hsplit, Finset.sum_insert hnot, ih hle]; ring
          · have heq : a = n + 1 := by omega
            subst heq
            have hemp : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := by ext j; simp
            rw [hemp, Finset.sum_empty, sub_self]
      rw [htel_aux m (2 * m) (by omega), Real.log_div (by positivity) (by positivity)]
    rw [← htel]
    exact Finset.sum_le_sum hterm
  -- Upper bound: ∑_{j=m+1}^{2m} 1/j ≤ log 2 via log(1 - 1/j) ≤ -1/j!
  have hsum_le : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ) ≤ Real.log 2 := by
    have hterm : ∀ j ∈ Finset.Icc (m + 1) (2 * m),
        (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := fun j hj => by
      have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / (j : ℝ) := div_pos hjm1_pos hj_pos
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (ne_of_gt hjm1_pos) (ne_of_gt hj_pos)] at hlog
      have hsub : ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 = -((1 : ℝ) / (j : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; field_simp; ring
      linarith
    have htel : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) = Real.log 2 := by
      have htel_aux := deficitInc_sum_Icc (fun n => Real.log (n : ℝ)) m (2 * m) (by omega)
      unfold deficitInc at htel_aux
      rw [htel_aux, ← Real.log_div (by positivity) (ne_of_gt hm_pos)]
      congr 1; push_cast; field_simp
    rw [← htel]
    exact Finset.sum_le_sum hterm
  have hlog_lo_pos : 0 < Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    exact_mod_cast (by omega : m + 1 < 2 * m + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ) :=
    lt_of_lt_of_le hlog_lo_pos hsum_ge
  have hnum_eq : (m : ℝ) * deficitInc F_log (2 * m) = c / 2 := by
    rw [hinc (2 * m) (by omega)]; push_cast; field_simp
  unfold logThermometer
  rw [hnum_eq, hdiff]
  have hsimp : c / 2 / (c * ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ)) =
      1 / (2 * ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ)) := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hs_ne : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / (j : ℝ) ≠ 0 := ne_of_gt hsum_pos
    field_simp
  rw [hsimp]
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Exact Inverse-Square Finite-KL Benchmark for the Universal Log-Thermometer (`δ_j = c / j^2`)**:
For EVERY `c > 0` and EVERY `m ≥ 1`,
`1/2 ≤ logThermometer F_{sq} m ≤ ((m + 1) * (2m + 1)) / (4 m^2)` (converging to `1/2 < 1/(2 log 2)`!) -/
private lemma inv_sq_logThermometer_sandwich {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) :
    let F_sq : ℕ → ℝ := fun L => c * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / ((j : ℝ) ^ 2)
    (1 / 2 : ℝ) ≤ logThermometer F_sq m ∧
    logThermometer F_sq m ≤ ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) / (4 * (m : ℝ) ^ 2) := by
  intro F_sq
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinc : ∀ L : ℕ, 1 ≤ L → deficitInc F_sq L = c / ((L : ℝ) ^ 2) := fun L hL => by
    unfold deficitInc; dsimp only [F_sq]
    have hsplit : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L ∉ Finset.Icc 1 (L - 1) := by simp; omega
    rw [hsplit, Finset.sum_insert hnot]; ring
  have hdiff : F_sq (2 * m) - F_sq m = c * ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2) := by
    rw [← deficitInc_sum_Icc F_sq m (2 * m) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hinc j (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring
  -- Upper bound: ∑_{j=m+1}^{2m} 1/j^2 ≤ ∑ 1/((j-1)j) = 1/m - 1/(2m) = 1/(2m)
  have hsum_le : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
    have hterm : ∀ j ∈ Finset.Icc (m + 1) (2 * m),
        (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := fun j hj => by
      have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq : 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) = 1 / (((j - 1 : ℕ) : ℝ) * (j : ℝ)) := by
        have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
          linarith
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; field_simp; ring
      rw [heq]
      refine one_div_le_one_div_of_le (mul_pos hjm1_pos hj_pos) ?_
      have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.sub_le j 1)
      nlinarith
    have htel : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) = 1 / (2 * (m : ℝ)) := by
      have h1 := deficitInc_sum_Icc (fun n => -(1 / (n : ℝ))) m (2 * m) (by omega)
      unfold deficitInc at h1
      have h2 : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
          ∑ j ∈ Finset.Icc (m + 1) (2 * m), (-(1 / (j : ℝ)) - -(1 / ((j - 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, h1]; push_cast; field_simp; ring
    rw [← htel]
    exact Finset.sum_le_sum hterm
  -- Lower bound: ∑_{j=m+1}^{2m} 1/j^2 ≥ ∑ 1/(j(j+1)) = 1/(m+1) - 1/(2m+1) = m/((m+1)(2m+1))
  have hsum_ge : (m : ℝ) / ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) ≤
      ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2) := by
    have hterm : ∀ j ∈ Finset.Icc (m + 1) (2 * m),
        1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((j : ℝ) ^ 2) := fun j hj => by
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjp1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have heq : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      rw [heq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have htel : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
        (m : ℝ) / ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) := by
      have htel_aux : ∀ a b : ℕ, a ≤ b →
          ∑ j ∈ Finset.Icc (a + 1) b, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
          1 / ((a + 1 : ℕ) : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; simp
        | succ n ih =>
          by_cases hle : a ≤ n
          · have hsplit : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : n + 1 ∉ Finset.Icc (a + 1) n := by simp
            rw [hsplit, Finset.sum_insert hnot, ih hle]; ring
          · have heq : a = n + 1 := by omega
            subst heq
            have hemp : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := by ext j; simp
            rw [hemp, Finset.sum_empty, sub_self]
      rw [htel_aux m (2 * m) (by omega)]
      push_cast; field_simp; ring
    rw [← htel]
    exact Finset.sum_le_sum hterm
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2) :=
    lt_of_lt_of_le (by positivity) hsum_ge
  have hnum_eq : (m : ℝ) * deficitInc F_sq (2 * m) = c / (4 * (m : ℝ)) := by
    rw [hinc (2 * m) (by omega)]; push_cast; field_simp; ring
  unfold logThermometer
  rw [hnum_eq, hdiff]
  have hsimp : c / (4 * (m : ℝ)) / (c * ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2)) =
      (1 / (4 * (m : ℝ))) / (∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2)) := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hs_ne : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (1 : ℝ) / ((j : ℝ) ^ 2) ≠ 0 := ne_of_gt hsum_pos
    field_simp
  rw [hsimp]
  constructor
  · rw [le_div_iff₀ hsum_pos]
    have hhalf : (1 / 2 : ℝ) * (1 / (2 * (m : ℝ))) = 1 / (4 * (m : ℝ)) := by ring
    linarith
  · rw [div_le_iff₀ hsum_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) / (4 * (m : ℝ) ^ 2))
    have hcancel : ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) / (4 * (m : ℝ) ^ 2) *
        ((m : ℝ) / ((m + 1 : ℝ) * (2 * (m : ℝ) + 1))) = 1 / (4 * (m : ℝ)) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
    linarith

/-- **Unconditional Sub-`1/2` Log-Thermometer Finite-Total-KL Criterion**:
For EVERY positive nonincreasing `δ_j = F(j) - F(j-1)` (`F 0 = 0`), the dyadic blocks
`B_k := F(2^{k+1}) - F(2^k)` satisfy `B_{k+1} ≤ 2 · logThermometer F (2^k) · B_k` identically!
Hence if `∃ K0, ∀ k ≥ K0, logThermometer F (2^k) ≤ θ < 1/2`, then `F(2^J)` is **UNIFORMLY BOUNDED**
for ALL `J` (`F(2^J) ≤ F(2^{K0}) + B_{K0} / (1 - 2 θ) < ∞`, finite total KL divergence)! -/
private lemma logThermometer_block_contraction_and_finite_kl {F : ℕ → ℝ} (hF0 : F 0 = 0)
    (hpos : ∀ j, 1 ≤ j → 0 < deficitInc F j)
    (hdec : ∀ j, 1 ≤ j → deficitInc F (j + 1) ≤ deficitInc F j) :
    (∀ m : ℕ, 1 ≤ m → 0 < logThermometer F m ∧ logThermometer F m ≤ 1) ∧
    (∀ k : ℕ, F (2 ^ (k + 2)) - F (2 ^ (k + 1)) ≤
      2 * logThermometer F (2 ^ k) * (F (2 ^ (k + 1)) - F (2 ^ k))) ∧
    (∀ (θ : ℝ) (K0 : ℕ), 0 ≤ θ → θ < 1 / 2 →
      (∀ k : ℕ, K0 ≤ k → logThermometer F (2 ^ k) ≤ θ) →
      ∀ J : ℕ, F (2 ^ J) ≤ F (2 ^ K0) + (F (2 ^ (K0 + 1)) - F (2 ^ K0)) / (1 - 2 * θ)) := by
  have hconc := concave_inc_tendsto_zero_iff hF0 (fun j hj => le_of_lt (hpos j hj)) hdec
  have htr_bds : ∀ m : ℕ, 1 ≤ m → 0 < logThermometer F m ∧ logThermometer F m ≤ 1 := fun m hm => by
    have hsq := hconc.2.1 m m hm
    rw [show m + m = 2 * m by omega] at hsq
    have hnum_pos : 0 < (m : ℝ) * deficitInc F (2 * m) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (hpos (2 * m) (by omega))
    have hden_pos : 0 < F (2 * m) - F m := lt_of_lt_of_le hnum_pos hsq.1
    unfold logThermometer
    exact ⟨div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr hsq.1⟩
  have hblock : ∀ k : ℕ, F (2 ^ (k + 2)) - F (2 ^ (k + 1)) ≤
      2 * logThermometer F (2 ^ k) * (F (2 ^ (k + 1)) - F (2 ^ k)) := fun k => by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2kp1_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
    have hsq_hi := (hconc.2.1 (2 ^ (k + 1)) (2 ^ (k + 1)) h2kp1_pos).2
    rw [show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by ring] at hsq_hi
    have hstep : deficitInc F (2 ^ (k + 1) + 1) ≤ deficitInc F (2 ^ (k + 1)) :=
      hdec (2 ^ (k + 1)) h2kp1_pos
    have hsq_lo := (hconc.2.1 (2 ^ k) (2 ^ k) h2k_pos).1
    rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring] at hsq_lo
    have hBk_pos : 0 < F (2 ^ (k + 1)) - F (2 ^ k) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) (hpos (2 ^ (k + 1)) h2kp1_pos)) hsq_lo
    have hBk_ne : F (2 ^ (k + 1)) - F (2 ^ k) ≠ 0 := ne_of_gt hBk_pos
    have hrhs_eq : 2 * logThermometer F (2 ^ k) * (F (2 ^ (k + 1)) - F (2 ^ k)) =
        ((2 ^ (k + 1) : ℕ) : ℝ) * deficitInc F (2 ^ (k + 1)) := by
      unfold logThermometer
      rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
      push_cast; field_simp; ring
    rw [hrhs_eq]
    exact le_trans hsq_hi (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
  refine ⟨htr_bds, hblock, fun θ K0 hθ0 hθhalf hT J => ?_⟩
  set B : ℕ → ℝ := fun k => F (2 ^ (k + 1)) - F (2 ^ k)
  have hB_nn : ∀ k, 0 ≤ B k := fun k => by
    dsimp only [B]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hsq := (hconc.2.1 (2 ^ k) (2 ^ k) h2k).1
    rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring] at hsq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos _ (by omega)))) hsq
  have hF_mono : ∀ a b : ℕ, a ≤ b → F a ≤ F b := fun a b hab => by
    have h := deficitInc_sum_Icc F a b hab
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc (a + 1) b, deficitInc F j :=
      Finset.sum_nonneg (fun j hj => le_of_lt (hpos j (by have := (Finset.mem_Icc.mp hj).1; omega)))
    linarith
  have h1m : 0 < 1 - 2 * θ := by linarith
  by_cases hJ : J ≤ K0
  · have hle : F (2 ^ J) ≤ F (2 ^ K0) := hF_mono _ _ (Nat.pow_le_pow_right (by omega) hJ)
    have hnn : 0 ≤ B K0 / (1 - 2 * θ) := div_nonneg (hB_nn K0) (le_of_lt h1m)
    linarith
  · have hgeom : ∀ t : ℕ, B (K0 + t) ≤ (2 * θ) ^ t * B K0 := by
      intro t
      induction t with
      | zero => simp
      | succ n ih =>
        have hstep := hblock (K0 + n)
        have hTle : logThermometer F (2 ^ (K0 + n)) ≤ θ := hT (K0 + n) (by omega)
        have h2T : 2 * logThermometer F (2 ^ (K0 + n)) * B (K0 + n) ≤ (2 * θ) * B (K0 + n) :=
          mul_le_mul_of_nonneg_right (by linarith) (hB_nn (K0 + n))
        have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 2 * θ)
        rw [show K0 + (n + 1) = (K0 + n) + 1 by omega]
        calc B ((K0 + n) + 1) ≤ (2 * θ) * B (K0 + n) := le_trans hstep h2T
          _ ≤ (2 * θ) * ((2 * θ) ^ n * B K0) := hmul
          _ = (2 * θ) ^ (n + 1) * B K0 := by rw [pow_succ']; ring
    have htel : ∀ d : ℕ, F (2 ^ (K0 + d)) - F (2 ^ K0) = ∑ t ∈ Finset.range d, B (K0 + t) := by
      intro d
      induction d with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]; dsimp only [B]
        rw [show K0 + (n + 1) = (K0 + n) + 1 by omega]; ring
    have hgsum : ∀ d : ℕ, ∑ t ∈ Finset.range d, (2 * θ) ^ t ≤ 1 / (1 - 2 * θ) := by
      intro d
      have hmul_id : (1 - 2 * θ) * ∑ t ∈ Finset.range d, (2 * θ) ^ t = 1 - (2 * θ) ^ d := by
        induction d with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      have hpow_nn : 0 ≤ (2 * θ) ^ d := pow_nonneg (by linarith) d
      rw [le_div_iff₀ h1m]; linarith
    have hd_eq : J = K0 + (J - K0) := by omega
    rw [hd_eq]
    have h1 := htel (J - K0)
    have h2 : ∑ t ∈ Finset.range (J - K0), B (K0 + t) ≤
        (∑ t ∈ Finset.range (J - K0), (2 * θ) ^ t) * B K0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun t _ => hgeom t)
    have h3 : (∑ t ∈ Finset.range (J - K0), (2 * θ) ^ t) * B K0 ≤ B K0 / (1 - 2 * θ) := by
      have := mul_le_mul_of_nonneg_right (hgsum (J - K0)) (hB_nn K0)
      rwa [one_div_mul_eq_div] at this
    linarith

/-- **Flagship Theorem 1 (`[NQ3A + NP3A]` — Exact Stage-`647` Tail-Sum Conservation Identity,
Discrete Concavity `m · δ_{2m}` Squeeze & Limit Equivalence, & Universal Log-Thermometer `1 / (2 log 2)`)**. -/
theorem wall_one_exact_stage647_tail_sum_conservation_discrete_concavity_and_log_thermometer :
    -- (1) Exact Bayes symmetry & projective base-q step conditional-KL deficit representation:
    (∀ {σ α : Type*} [Fintype σ] [Fintype α] (w : σ → ℝ) (ν : σ → α → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (ν s)) →
      mutualInfo w ν = shannonEnt w - postCondEnt w ν ∧
      0 ≤ mutualInfo w ν ∧ mutualInfo w ν ≤ shannonEnt w) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (μ : ZMod (q ^ (L + 1)) → ℝ), IsProbDist μ →
      let μ_lo := projStep q L μ
      shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo =
        ∑ y : ZMod (q ^ L), μ_lo y * klDiv (digitKernel q L μ y) (fun _ => 1 / (q : ℝ)) ∧
      0 ≤ shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo ∧
      shannonDeficit q (L + 1) μ - shannonDeficit q L μ_lo ≤ Real.log (q : ℝ)) ∧
    -- (2) Exact 3-way S-side conditional mutual information & Stage-647 tail-sum conservation identity:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) (F : ℕ → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      F k = shannonDeficit q k μ_k →
      F m = shannonDeficit q m (margDist w (fun s => lowDigitLaw q k m (β s))) →
      F (k + m) = shannonDeficit q (k + m) (margDist w (fun s => affineSplitLaw q k m μ_k (β s))) →
      let I_cond := mutualInfo w (fun s => affineSplitLaw q k m μ_k (β s)) -
        mutualInfo w (fun s => lowDigitLaw q k m (β s))
      let Δ_c := deltaCarryEnt q k m w μ_k β
      I_cond = postCondEnt w (fun s => lowDigitLaw q k m (β s)) -
        postCondEnt w (fun s => affineSplitLaw q k m μ_k (β s)) ∧
      0 ≤ I_cond ∧ 0 ≤ Δ_c ∧
      ∑ j ∈ Finset.Icc (k + 1) (k + m), deficitInc F j = F m - I_cond - Δ_c) ∧
    -- (3) Exact discrete-concavity m·δ_{2m} squeeze & δ_L → 0 ↔ F(L)/L → 0 equivalence:
    (∀ (F : ℕ → ℝ), F 0 = 0 →
      (∀ j, 1 ≤ j → 0 ≤ deficitInc F j) →
      (∀ j, 1 ≤ j → deficitInc F (j + 1) ≤ deficitInc F j) →
      (∀ k m : ℕ, 1 ≤ m →
        (m : ℝ) * deficitInc F (k + m) ≤ F (k + m) - F k ∧
        F (k + m) - F k ≤ (m : ℝ) * deficitInc F (k + 1)) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → deficitInc F L < ε) ↔
       (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → F L / (L : ℝ) < ε))) ∧
    -- (4) Universal Log-Thermometer: exact 1/(2 log 2) critical line, 1/2 finite-KL benchmark, & sub-1/2 finite-KL criterion:
    (∀ (c : ℝ), 0 < c → ∀ (m : ℕ), 1 ≤ m →
      let F_log : ℕ → ℝ := fun L => c * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ)
      let F_sq : ℕ → ℝ := fun L => c * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / ((j : ℝ) ^ 2)
      1 / (2 * Real.log 2) ≤ logThermometer F_log m ∧
      logThermometer F_log m ≤ 1 / (2 * Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ∧
      (1 / 2 : ℝ) ≤ logThermometer F_sq m ∧
      logThermometer F_sq m ≤ ((m + 1 : ℝ) * (2 * (m : ℝ) + 1)) / (4 * (m : ℝ) ^ 2)) ∧
    (∀ (F : ℕ → ℝ), F 0 = 0 →
      (∀ j, 1 ≤ j → 0 < deficitInc F j) →
      (∀ j, 1 ≤ j → deficitInc F (j + 1) ≤ deficitInc F j) →
      (∀ m : ℕ, 1 ≤ m → 0 < logThermometer F m ∧ logThermometer F m ≤ 1) ∧
      (∀ k : ℕ, F (2 ^ (k + 2)) - F (2 ^ (k + 1)) ≤
        2 * logThermometer F (2 ^ k) * (F (2 ^ (k + 1)) - F (2 ^ k))) ∧
      (∀ (θ : ℝ) (K0 : ℕ), 0 ≤ θ → θ < 1 / 2 →
        (∀ k : ℕ, K0 ≤ k → logThermometer F (2 ^ k) ≤ θ) →
        ∀ J : ℕ, F (2 ^ J) ≤ F (2 ^ K0) + (F (2 ^ (K0 + 1)) - F (2 ^ K0)) / (1 - 2 * θ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ α _ _ w ν hw hν
    rcases mutualInfo_bayes_symmetry hw hν with ⟨_, _, hnn, _, hsym, _, _, _, hle⟩
    exact ⟨hsym, hnn, hle⟩
  · intro q _ hq L μ hμ
    rcases projective_step_deficit_kl_identity hq L hμ with ⟨_, hkl, hnn, hle, _, _⟩
    exact ⟨hkl, hnn, hle⟩
  · intro σ _ q _ k m w μ_k β F hw hμ hβ hFk hFm hFkm
    rcases affineSplit_fekete_and_cond_mi k m hw hμ hβ with ⟨_, _, hS, hIc_nn, hDc_nn, hfek⟩
    refine ⟨hS, hIc_nn, hDc_nn, ?_⟩
    rw [deficitInc_sum_Icc F k (k + m) (by omega), hFkm, hFk, hFm]; linarith
  · intro F hF0 hnn hdec
    exact (concave_inc_tendsto_zero_iff hF0 hnn hdec).2
  · intro c hc m hm
    rcases harmonic_logThermometer_sandwich hc m hm with ⟨h1, h2⟩
    rcases inv_sq_logThermometer_sandwich hc m hm with ⟨h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro F hF0 hpos hdec
    exact logThermometer_block_contraction_and_finite_kl hF0 hpos hdec


/-!
## Section 2 (`[NO3A + NP3A]`): Universal `5`-Line Geometric-MaxEnt Ceiling on `I(X_{2m}; S_m | X_m)` & Forced Carry-Takeover Theorem
-/

private lemma geom_sum_le_one {p : ℝ} (hp1 : p < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, p * (1 - p) ^ n ≤ 1 := by
  have hid : ∑ n ∈ Finset.range N, p * (1 - p) ^ n = 1 - (1 - p) ^ N := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hpow_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith) N
  linarith

/-- **Universal `5`-Line Geometric-MaxEnt Entropy Bound on `ℕ`**:
For EVERY finite `S : Finset ℕ`, EVERY probability distribution `w` on `S` with mean
`E := ∑_{n ∈ S} w n * n`:
1. `∀ p ∈ (0, 1)`, `shannonEntOn S w ≤ -Real.log p - E * Real.log (1 - p)`;
2. `∀ B > 0`, `E ≤ B → shannonEntOn S w ≤ Real.log (1 + B) + 1`! -/
private lemma shannonEntOn_le_geom_maxent {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ n ∈ S, 0 ≤ w n) (hw_sum : ∑ n ∈ S, w n = 1) :
    let E : ℝ := ∑ n ∈ S, w n * (n : ℝ)
    (∀ p : ℝ, 0 < p → p < 1 → shannonEntOn S w ≤ -Real.log p - E * Real.log (1 - p)) ∧
    (∀ B : ℝ, 0 < B → E ≤ B → shannonEntOn S w ≤ Real.log (1 + B) + 1) := by
  intro E
  have hgen : ∀ p : ℝ, 0 < p → p < 1 → shannonEntOn S w ≤ -Real.log p - E * Real.log (1 - p) := by
    intro p hp0 hp1
    let g : ℕ → ℝ := fun n => p * (1 - p) ^ n
    have hg_pos : ∀ n : ℕ, 0 < g n := fun n => mul_pos hp0 (pow_pos (by linarith) n)
    have hg_sum_le : ∑ n ∈ S, g n ≤ 1 := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · set N := S.sup id + 1
        have hsub : S ⊆ Finset.range N := fun n hn =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => le_of_lt (hg_pos n)))
          (geom_sum_le_one hp1 N)
    have hterm : ∀ n ∈ S, w n * Real.log (g n) - w n * Real.log (w n) ≤ g n - w n := fun n hn => by
      by_cases h0 : w n = 0
      · simp [h0]; exact le_of_lt (hg_pos n)
      · have hw_pos : 0 < w n := lt_of_le_of_ne (hw_nn n hn) (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hg_pos n) hw_pos)
        rw [Real.log_div (ne_of_gt (hg_pos n)) h0] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hw_pos)
        have hcancel : w n * (g n / w n - 1) = g n - w n := by field_simp
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw_sum] at hsum
    have hg_log : ∑ n ∈ S, w n * Real.log (g n) = Real.log p + E * Real.log (1 - p) := by
      have h1 : ∀ n ∈ S, w n * Real.log (g n) =
          w n * Real.log p + (w n * (n : ℝ)) * Real.log (1 - p) := fun n _ => by
        dsimp only [g]
        rw [Real.log_mul (ne_of_gt hp0) (ne_of_gt (pow_pos (by linarith) n)), Real.log_pow]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hw_sum, one_mul]
    unfold shannonEntOn
    simp only [Finset.sum_neg_distrib]
    linarith
  refine ⟨hgen, fun B hB hEB => ?_⟩
  have h1B_pos : 0 < 1 + B := by linarith
  have hp0 : 0 < 1 / (1 + B) := by positivity
  have hp1 : 1 / (1 + B) < 1 := by rw [div_lt_one h1B_pos]; linarith
  have h1 := hgen (1 / (1 + B)) hp0 hp1
  have hlogp : -Real.log (1 / (1 + B)) = Real.log (1 + B) := by
    rw [one_div, Real.log_inv, neg_neg]
  have h1mp : 1 - 1 / (1 + B) = B / (1 + B) := by field_simp; ring
  have hlog1mp : -Real.log (1 - 1 / (1 + B)) ≤ 1 / B := by
    rw [h1mp, ← Real.log_inv, inv_div]
    have hpos : 0 < (1 + B) / B := div_pos h1B_pos hB
    have hle := Real.log_le_sub_one_of_pos hpos
    have hsub : (1 + B) / B - 1 = 1 / B := by field_simp; ring
    linarith
  have hE_nn : 0 ≤ E := Finset.sum_nonneg (fun n hn => mul_nonneg (hw_nn n hn) (Nat.cast_nonneg n))
  have hmul_le : E * (-Real.log (1 - 1 / (1 + B))) ≤ 1 := by
    calc E * (-Real.log (1 - 1 / (1 + B))) ≤ E * (1 / B) := mul_le_mul_of_nonneg_left hlog1mp hE_nn
      _ ≤ B * (1 / B) := mul_le_mul_of_nonneg_right hEB (by positivity)
      _ = 1 := by field_simp
  linarith

private lemma shannonEnt_subtype_eq_shannonEntOn (S : Finset ℕ) (w : ℕ → ℝ) :
    shannonEnt (fun s : {n // n ∈ S} => w s.1) = shannonEntOn S w := by
  unfold shannonEnt shannonEntOn
  exact Finset.sum_coe_sort S (fun n => -(w n * Real.log (w n)))

/-- **Pure Carry-Convolution Dimension-`1` Sufficiency (ZERO `I_cond` Required!)**:
If `F(2^{j+1}) ≤ 2 F(2^j) - Δ_j` (`F(2^j) > 0`, `0 ≤ Δ_j ≤ F(2^j)`) and `∑_j Δ_j / F(2^j) = ∞`,
then `F(2^J) / 2^J → 0` unconditionally! -/
private lemma pure_carry_divergence_implies_dim_one {F Δ : ℕ → ℝ}
    (hF_pos : ∀ j, 0 < F (2 ^ j))
    (hΔ : ∀ j, 0 ≤ Δ j ∧ Δ j ≤ F (2 ^ j))
    (hrec : ∀ j, F (2 ^ (j + 1)) ≤ 2 * F (2 ^ j) - Δ j)
    (hdiv : ∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) :
    ∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε := by
  have hup : ∀ J : ℕ, F (2 ^ J) / (2 ^ J : ℝ) ≤
      F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) := by
    intro J
    induction J with
    | zero => simp
    | succ k ih =>
      have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hFk_pos : 0 < F (2 ^ k) := hF_pos k
      have hstep : F (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ) ≤
          (1 - (1 / 2 : ℝ) * (Δ k / F (2 ^ k))) * (F (2 ^ k) / (2 ^ k : ℝ)) := by
        have h1 : F (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ) ≤ (2 * F (2 ^ k) - Δ k) / (2 * (2 ^ k : ℝ)) := by
          have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ']
          rw [hpow]
          exact div_le_div_of_nonneg_right (hrec k) (by positivity)
        have h2 : (2 * F (2 ^ k) - Δ k) / (2 * (2 ^ k : ℝ)) =
            (1 - (1 / 2 : ℝ) * (Δ k / F (2 ^ k))) * (F (2 ^ k) / (2 ^ k : ℝ)) := by
          have hFk_ne : F (2 ^ k) ≠ 0 := ne_of_gt hFk_pos
          have h2k_ne : (2 ^ k : ℝ) ≠ 0 := ne_of_gt h2k_pos
          field_simp
        linarith
      have hexp1 : 1 - (1 / 2 : ℝ) * (Δ k / F (2 ^ k)) ≤ Real.exp (-(1 / 2 : ℝ) * (Δ k / F (2 ^ k))) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ) * (Δ k / F (2 ^ k))); linarith
      have hFk_div_nn : 0 ≤ F (2 ^ k) / (2 ^ k : ℝ) := div_nonneg (le_of_lt hFk_pos) (le_of_lt h2k_pos)
      rw [Finset.sum_range_succ]
      calc F (2 ^ (k + 1)) / (2 ^ (k + 1) : ℝ)
          ≤ (1 - (1 / 2 : ℝ) * (Δ k / F (2 ^ k))) * (F (2 ^ k) / (2 ^ k : ℝ)) := hstep
        _ ≤ Real.exp (-(1 / 2 : ℝ) * (Δ k / F (2 ^ k))) *
            (F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range k, Δ j / F (2 ^ j))) :=
            mul_le_mul hexp1 ih hFk_div_nn (le_of_lt (Real.exp_pos _))
        _ = F 1 * Real.exp (-(1 / 2 : ℝ) * (∑ j ∈ Finset.range k, Δ j / F (2 ^ j) + Δ k / F (2 ^ k))) := by
            rw [show -(1 / 2 : ℝ) * (∑ j ∈ Finset.range k, Δ j / F (2 ^ j) + Δ k / F (2 ^ k)) =
              -(1 / 2 : ℝ) * (Δ k / F (2 ^ k)) + -(1 / 2 : ℝ) * ∑ j ∈ Finset.range k, Δ j / F (2 ^ j) by ring,
              Real.exp_add]; ring
  intro ε hε
  have hF1_pos : 0 < F 1 := by simpa using hF_pos 0
  rcases hdiv (2 * Real.log (F 1 / ε) + 2) with ⟨J0, hJ0⟩
  refine ⟨J0, fun J hJ => ?_⟩
  have hmono : ∑ j ∈ Finset.range J0, Δ j / F (2 ^ j) ≤ ∑ j ∈ Finset.range J, Δ j / F (2 ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ)
      (fun j _ _ => div_nonneg (hΔ j).1 (le_of_lt (hF_pos j)))
  have hbig : Real.log (F 1 / ε) < (1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j) := by linarith
  have hexp_lt : F 1 / ε < Real.exp ((1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) := by
    have h1 := Real.exp_lt_exp.mpr hbig
    rwa [Real.exp_log (div_pos hF1_pos hε)] at h1
  have hbd : F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) < ε := by
    rw [show -(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j) =
      -((1 / 2 : ℝ) * ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h2 := (div_lt_iff₀ hε).mp hexp_lt; linarith
  exact lt_of_le_of_lt (hup J) hbd

/-- **Flagship Theorem 2 (`[NO3A + NP3A]` — Universal Geometric-MaxEnt Logarithmic Ceiling on
`I(X_{2m}; S_m | X_m)`, Forced Carry-Takeover Under Sub-`1` Dimension or Scale-Forgetting,
& Pure Carry-Convolution Dimension-`1` Sufficiency)**. -/
theorem wall_one_universal_maxent_logarithmic_ceiling_on_I_cond_and_forced_carry_takeover :
    -- (1) Universal 5-line geometric-MaxEnt ceiling on ANY finitely supported ℕ-distribution:
    (∀ (S : Finset ℕ) (w : ℕ → ℝ) (B : ℝ),
      (∀ n ∈ S, 0 ≤ w n) → ∑ n ∈ S, w n = 1 →
      0 < B → ∑ n ∈ S, w n * (n : ℝ) ≤ B →
      shannonEntOn S w ≤ Real.log (1 + B) + 1) ∧
    -- (2) Universal O(log m) ceiling on I(X_{k+m}; S_m | X_m) for ANY linear-mean S_m (E[S_m] ≤ C·m):
    (∀ (q : ℕ) [NeZero q] (k m : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C : ℝ)
      (μ_k : ZMod (q ^ k) → ℝ) (β : {n // n ∈ S} → ZMod (q ^ (k + m)) → ℝ),
      1 ≤ m → 0 < C →
      (∀ n ∈ S, 0 ≤ w n) → ∑ n ∈ S, w n = 1 → ∑ n ∈ S, w n * (n : ℝ) ≤ C * (m : ℝ) →
      IsProbDist μ_k → (∀ s : {n // n ∈ S}, w s.1 ≠ 0 → IsProbDist (β s)) →
      let w' : {n // n ∈ S} → ℝ := fun s => w s.1
      let I_tot := mutualInfo w' (fun s => affineSplitLaw q k m μ_k (β s))
      let I_low := mutualInfo w' (fun s => lowDigitLaw q k m (β s))
      0 ≤ I_tot - I_low ∧ I_tot - I_low ≤ I_tot ∧ I_tot ≤ shannonEntOn S w ∧
      shannonEntOn S w ≤ Real.log (1 + C * (m : ℝ)) + 1) ∧
    -- (3) Forced Carry-Takeover under sub-1 dimension (F(m) ≥ c·m) with O(log m) I_cond:
    (∀ (F I_c Δ_c : ℕ → ℝ) (c C : ℝ), 0 < c → 0 < C →
      (∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ≤ F m) →
      (∀ m : ℕ, 1 ≤ m → 0 ≤ I_c m ∧ I_c m ≤ Real.log (1 + C * (m : ℝ)) + 1) →
      (∀ m : ℕ, 1 ≤ m → 0 ≤ Δ_c m ∧ I_c m + Δ_c m ≤ F m) →
      ∀ ε : ℝ, 0 < ε → ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
        I_c m / F m < ε ∧
        ((I_c m + Δ_c m) / F m - Δ_c m / F m) < ε) ∧
    -- (4) Forced Carry-Takeover under Scale-Forgetting (I_cond(m) ≤ B, F(m) → ∞):
    (∀ (F I_c Δ_c : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ m : ℕ, 1 ≤ m → 0 ≤ I_c m ∧ I_c m ≤ B) →
      (∀ M : ℝ, ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m → M < F m) →
      ∀ ε : ℝ, 0 < ε → ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
        I_c m / F m < ε ∧ ((I_c m + Δ_c m) / F m - Δ_c m / F m) < ε) ∧
    -- (5) Pure Carry-Convolution Dimension-1 Sufficiency (ZERO I_cond required!):
    (∀ (F Δ : ℕ → ℝ),
      (∀ j, 0 < F (2 ^ j)) →
      (∀ j, 0 ≤ Δ j ∧ Δ j ≤ F (2 ^ j)) →
      (∀ j, F (2 ^ (j + 1)) ≤ 2 * F (2 ^ j) - Δ j) →
      (∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) →
      ∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε) := by
  refine ⟨fun S w B hnn hsum hB hE => (shannonEntOn_le_geom_maxent hnn hsum).2 B hB hE,
    ?_, ?_, ?_, fun F Δ hFp hΔ hrec hdiv => pure_carry_divergence_implies_dim_one hFp hΔ hrec hdiv⟩
  · intro q _ k m S w C μ_k β hm hC hnn hsum hmean hμ hβ
    let w' : {n // n ∈ S} → ℝ := fun s => w s.1
    have hw' : IsProbDist w' := ⟨fun s => hnn s.1 s.2, by
      dsimp only [w']; rw [Finset.sum_coe_sort S w, hsum]⟩
    have hfek := affineSplit_fekete_and_cond_mi k m hw' hμ hβ
    have hν_tot : ∀ s : {n // n ∈ S}, w' s ≠ 0 → IsProbDist (affineSplitLaw q k m μ_k (β s)) :=
      fun s hs => (shannonEnt_affineSplitLaw k m hμ (hβ s hs)).1
    have hν_low : ∀ s : {n // n ∈ S}, w' s ≠ 0 → IsProbDist (lowDigitLaw q k m (β s)) :=
      fun s hs => lowDigitLaw_isProbDist k m (hβ s hs)
    have hsym_tot := mutualInfo_bayes_symmetry hw' hν_tot
    have hsym_low := mutualInfo_bayes_symmetry hw' hν_low
    have hI_le : mutualInfo w' (fun s => affineSplitLaw q k m μ_k (β s)) ≤ shannonEntOn S w := by
      rw [← shannonEnt_subtype_eq_shannonEntOn S w]; exact hsym_tot.2.2.2.2.2.2.2.2
    have hCm_pos : 0 < C * (m : ℝ) := mul_pos hC (Nat.cast_pos.mpr (by omega))
    have hmax := (shannonEntOn_le_geom_maxent hnn hsum).2 (C * (m : ℝ)) hCm_pos hmean
    exact ⟨hfek.2.2.2.1, by linarith [hsym_low.2.2.1], hI_le, hmax⟩
  · intro F I_c Δ_c c C hc hC hF_lo hIc_bd hΔ_bd ε hε
    -- Use elementary bound log(1 + C m) = 2 log(√(1 + C m)) ≤ 2 √(1 + C m) so (log(1+Cm)+1)/(cm) → 0!
    have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx => by
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have h1 := Real.log_le_sub_one_of_pos hs_pos
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        conv_lhs => rw [show x = Real.sqrt x * Real.sqrt x from (Real.mul_self_sqrt (le_of_lt hx)).symm]
        rw [Real.log_mul (ne_of_gt hs_pos) (ne_of_gt hs_pos)]; ring
      linarith
    rcases exists_nat_gt ((2 * Real.sqrt (1 + C) + 1) / (c * ε)) with ⟨K, hK⟩
    set M0 := max 1 (K * K + 1)
    refine ⟨M0, le_max_left _ _, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hFm_pos : 0 < F m := lt_of_lt_of_le (mul_pos hc hm_pos) (hF_lo m hm1)
    have h1Cm_le : 1 + C * (m : ℝ) ≤ (1 + C) * (m : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hsqrt_le : Real.sqrt (1 + C * (m : ℝ)) ≤ Real.sqrt (1 + C) * Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + C)]
      exact Real.sqrt_le_sqrt h1Cm_le
    have hsm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
    have hnum_le : Real.log (1 + C * (m : ℝ)) + 1 ≤ (2 * Real.sqrt (1 + C) + 1) * Real.sqrt (m : ℝ) := by
      have h1 := hlog_sqrt (1 + C * (m : ℝ)) (by positivity)
      nlinarith
    have hK_lt_sm : (K : ℝ) < Real.sqrt (m : ℝ) := by
      have hKK : K * K < m := by have := le_trans (le_max_right 1 (K * K + 1)) hm; omega
      have hKKR : (K : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast (by simpa [sq] using hKK : K ^ 2 < m)
      rw [← Real.sqrt_sq (Nat.cast_nonneg K)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hKKR
    have hdiv_lt : (2 * Real.sqrt (1 + C) + 1) * Real.sqrt (m : ℝ) / (c * (m : ℝ)) < ε := by
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hm_eq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt (le_of_lt hm_pos)).symm
      rw [div_lt_iff₀ (mul_pos hc hm_pos)]
      have h1 : (2 * Real.sqrt (1 + C) + 1) / (c * ε) < Real.sqrt (m : ℝ) := lt_trans hK hK_lt_sm
      have h2 := (div_lt_iff₀ (mul_pos hc hε)).mp h1
      have h3 := mul_lt_mul_of_pos_right h2 hsm_pos
      have h4 : Real.sqrt (m : ℝ) * (c * ε) * Real.sqrt (m : ℝ) = ε * (c * (m : ℝ)) := by
        calc Real.sqrt (m : ℝ) * (c * ε) * Real.sqrt (m : ℝ)
            = ε * (c * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
          _ = ε * (c * (m : ℝ)) := by rw [← hm_eq]
      linarith
    have hIc_div : I_c m / F m < ε := by
      calc I_c m / F m ≤ (Real.log (1 + C * (m : ℝ)) + 1) / F m :=
            div_le_div_of_nonneg_right (hIc_bd m hm1).2 (le_of_lt hFm_pos)
        _ ≤ (Real.log (1 + C * (m : ℝ)) + 1) / (c * (m : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith [(hIc_bd m hm1).1, (hIc_bd m hm1).2])
              (mul_pos hc hm_pos) (hF_lo m hm1)
        _ ≤ (2 * Real.sqrt (1 + C) + 1) * Real.sqrt (m : ℝ) / (c * (m : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hc hm_pos))
        _ < ε := hdiv_lt
    have hdiff_eq : (I_c m + Δ_c m) / F m - Δ_c m / F m = I_c m / F m := by
      have hne : F m ≠ 0 := ne_of_gt hFm_pos; field_simp; ring
    exact ⟨hIc_div, by rw [hdiff_eq]; exact hIc_div⟩
  · intro F I_c Δ_c B hB hIc hF_inf ε hε
    rcases hF_inf (max 0 (B / ε)) with ⟨M0, hM0, hM⟩
    refine ⟨M0, hM0, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans hM0 hm
    have hFm_gt : max 0 (B / ε) < F m := hM m hm
    have hFm_pos : 0 < F m := lt_of_le_of_lt (le_max_left _ _) hFm_gt
    have hB_div_lt : B / ε < F m := lt_of_le_of_lt (le_max_right _ _) hFm_gt
    have hIc_div : I_c m / F m < ε := by
      rw [div_lt_iff₀ hFm_pos]
      have h1 := (div_lt_iff₀ hε).mp hB_div_lt
      linarith [(hIc m hm1).2]
    have hdiff_eq : (I_c m + Δ_c m) / F m - Δ_c m / F m = I_c m / F m := by
      have hne : F m ≠ 0 := ne_of_gt hFm_pos; field_simp; ring
    exact ⟨hIc_div, by rw [hdiff_eq]; exact hIc_div⟩


/-!
## Section 3 (`[NO3A + NP3A + NQ3A]` — FORMAL BARRIER `#69`): Exact Dyadic Dissipation Conservation Law, Constant & Logarithmic Dissipation Sub-`1` Ceilings, & Linear-Tail Necessity
-/

/-- Universal constant-dissipation discretely-concave witness `F_const(α, c0, 0) = 0`, `F_const(α, c0, L) = α L + c0` (`L ≥ 1`). -/
def constDissipWitness (α c0 : ℝ) (L : ℕ) : ℝ :=
  if L = 0 then 0 else α * (L : ℝ) + c0

private lemma dyadic_dissipation_conservation {F D : ℕ → ℝ}
    (hrec : ∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) (J : ℕ) :
    F (2 ^ J) / (2 ^ J : ℝ) + ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) = F 1 := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, hrec k]
    have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
    have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ']
    rw [hpow]
    have hsplit : (2 * F (2 ^ k) - D k) / (2 * (2 ^ k : ℝ)) + D k / (2 * (2 ^ k : ℝ)) =
        F (2 ^ k) / (2 ^ k : ℝ) := by field_simp; ring
    linarith

private lemma geom_half_sum_exact (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / (2 ^ (j + 1) : ℝ) = 1 - 1 / (2 ^ J : ℝ) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
    field_simp; ring

private lemma arith_geom_half_sum_exact (J : ℕ) :
    ∑ j ∈ Finset.range J, (j : ℝ) / (2 ^ (j + 1) : ℝ) = 1 - ((J : ℝ) + 1) / (2 ^ J : ℝ) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ', Nat.cast_add, Nat.cast_one]
    have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
    field_simp; ring

/-- **Flagship Theorem 3 (`[NO3A + NP3A + NQ3A]` — FORMAL BARRIER `#69`: Exact `3`-Line Dyadic
Dissipation Conservation Law, Dimension-`1` Dissipation Saturation Equivalence, Universal
Constant & Logarithmic Dissipation Sub-`1` Dimension Ceilings, & Linear-Tail Necessity)**. -/
theorem formal_barrier_69_exact_dyadic_dissipation_conservation_and_sublinear_dissipation_ceiling :
    -- (1) Exact 3-line dyadic dissipation conservation law & dimension-1 saturation equivalence:
    (∀ (F D : ℕ → ℝ), (∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) →
      (∀ J : ℕ, F (2 ^ J) / (2 ^ J : ℝ) + ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) = F 1) ∧
      ((∀ J : ℕ, 0 ≤ F (2 ^ J)) →
        (∀ J : ℕ, ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) ≤ F 1) ∧
        ((∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε) ↔
         (∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F 1 - ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) < ε)))) ∧
    -- (2) Exact closed-form geometric & arithmetico-geometric half-series identities:
    (∀ J : ℕ,
      ∑ j ∈ Finset.range J, (1 : ℝ) / (2 ^ (j + 1) : ℝ) = 1 - 1 / (2 ^ J : ℝ) ∧
      ∑ j ∈ Finset.range J, (j : ℝ) / (2 ^ (j + 1) : ℝ) = 1 - ((J : ℝ) + 1) / (2 ^ J : ℝ)) ∧
    -- (3) FORMAL BARRIER #69A: Universal discretely-concave constant-dissipation sub-1 witness:
    (∀ (α c0 : ℝ), 0 < α → 0 ≤ c0 →
      constDissipWitness α c0 0 = 0 ∧
      (∀ j : ℕ, 1 ≤ j → 0 < deficitInc (constDissipWitness α c0) j) ∧
      (∀ j : ℕ, 1 ≤ j → deficitInc (constDissipWitness α c0) (j + 1) ≤ deficitInc (constDissipWitness α c0) j) ∧
      (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        constDissipWitness α c0 k + constDissipWitness α c0 m - constDissipWitness α c0 (k + m) = c0) ∧
      (∀ L : ℕ, 1 ≤ L → α ≤ constDissipWitness α c0 L / (L : ℝ))) ∧
    -- (4) FORMAL BARRIER #69B: Universal logarithmic-dissipation sub-1 ceiling (covering ALL O(log m) I_cond!):
    (∀ (F D : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B → A + B < F 1 →
      (∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) →
      (∀ j : ℕ, D j ≤ A * (j : ℝ) + B) →
      0 < F 1 - (A + B) ∧
      ∀ J : ℕ, F 1 - (A + B) ≤ F (2 ^ J) / (2 ^ J : ℝ)) ∧
    -- (5) Exact linear-tail necessity under any persistent sub-1 dimension F(2^J)/2^J ≥ α > 0:
    (∀ (F D : ℕ → ℝ) (α : ℝ), 0 < α →
      (∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) →
      (∀ j : ℕ, 0 ≤ D j) →
      (∀ J : ℕ, α ≤ F (2 ^ J) / (2 ^ J : ℝ)) →
      ∀ J : ℕ, ∑ j ∈ Finset.range J, D j / F (2 ^ j) ≤ 2 * F 1 / α) := by
  refine ⟨?_, fun J => ⟨geom_half_sum_exact J, arith_geom_half_sum_exact J⟩, ?_, ?_, ?_⟩
  · intro F D hrec
    refine ⟨fun J => dyadic_dissipation_conservation hrec J, fun hnn => ⟨?_, ?_, ?_⟩⟩
    · intro J
      have h1 := dyadic_dissipation_conservation hrec J
      have hdiv_nn : 0 ≤ F (2 ^ J) / (2 ^ J : ℝ) := div_nonneg (hnn J) (by positivity)
      linarith
    · intro hlim ε hε
      rcases hlim ε hε with ⟨J0, hJ0⟩
      refine ⟨J0, fun J hJ => ?_⟩
      have h1 := dyadic_dissipation_conservation hrec J
      linarith [hJ0 J hJ]
    · intro hsat ε hε
      rcases hsat ε hε with ⟨J0, hJ0⟩
      refine ⟨J0, fun J hJ => ?_⟩
      have h1 := dyadic_dissipation_conservation hrec J
      linarith [hJ0 J hJ]
  · intro α c0 hα hc0
    have h0 : constDissipWitness α c0 0 = 0 := by simp [constDissipWitness]
    have hinc1 : deficitInc (constDissipWitness α c0) 1 = α + c0 := by
      unfold deficitInc constDissipWitness; simp
    have hinc2 : ∀ j : ℕ, 2 ≤ j → deficitInc (constDissipWitness α c0) j = α := fun j hj => by
      unfold deficitInc constDissipWitness
      have hj0 : j ≠ 0 := by omega
      have hjm1 : j - 1 ≠ 0 := by omega
      simp only [iff_false_intro hj0, iff_false_intro hjm1, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hj1 : j = 1
      · subst hj1; rw [hinc1]; linarith
      · rw [hinc2 j (by omega)]; exact hα
    · intro j hj
      rw [hinc2 (j + 1) (by omega)]
      by_cases hj1 : j = 1
      · subst hj1; rw [hinc1]; linarith
      · rw [hinc2 j (by omega)]
    · intro k m hk hm
      unfold constDissipWitness
      have hk0 : k ≠ 0 := by omega
      have hm0 : m ≠ 0 := by omega
      have hkm0 : k + m ≠ 0 := by omega
      simp only [iff_false_intro hk0, iff_false_intro hm0, iff_false_intro hkm0, ↓reduceIte]
      rw [Nat.cast_add]; ring
    · intro L hL
      unfold constDissipWitness
      have hL0 : L ≠ 0 := by omega
      simp only [iff_false_intro hL0, ↓reduceIte]
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hL_pos]; linarith
  · intro F D A B hA hB hAB hrec hD_le
    refine ⟨by linarith, fun J => ?_⟩
    have hcons := dyadic_dissipation_conservation hrec J
    have hsum_le : ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) ≤ A + B := by
      have h1 : ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) ≤
          ∑ j ∈ Finset.range J, (A * ((j : ℝ) / (2 ^ (j + 1) : ℝ)) + B * ((1 : ℝ) / (2 ^ (j + 1) : ℝ))) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have h2p : (0 : ℝ) < (2 ^ (j + 1) : ℝ) := by positivity
        have hrew : A * ((j : ℝ) / (2 ^ (j + 1) : ℝ)) + B * ((1 : ℝ) / (2 ^ (j + 1) : ℝ)) =
            (A * (j : ℝ) + B) / (2 ^ (j + 1) : ℝ) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (hD_le j) (le_of_lt h2p)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        arith_geom_half_sum_exact J, geom_half_sum_exact J] at h1
      have hrem1 : 0 ≤ ((J : ℝ) + 1) / (2 ^ J : ℝ) := by positivity
      have hrem2 : 0 ≤ (1 : ℝ) / (2 ^ J : ℝ) := by positivity
      nlinarith
    linarith
  · intro F D α hα hrec hD_nn hF_lo J
    have hF_pos : ∀ j : ℕ, α * (2 ^ j : ℝ) ≤ F (2 ^ j) := fun j => by
      have h2p : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
      exact (le_div_iff₀ h2p).mp (hF_lo j)
    have hterm : ∀ j : ℕ, D j / F (2 ^ j) ≤ (2 / α) * (D j / (2 ^ (j + 1) : ℝ)) := fun j => by
      have h2p : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
      have hden_pos : 0 < α * (2 ^ j : ℝ) := mul_pos hα h2p
      have h1 : D j / F (2 ^ j) ≤ D j / (α * (2 ^ j : ℝ)) :=
        div_le_div_of_nonneg_left (hD_nn j) hden_pos (hF_pos j)
      have h2 : (2 / α) * (D j / (2 ^ (j + 1) : ℝ)) = D j / (α * (2 ^ j : ℝ)) := by
        rw [pow_succ']
        have hα_ne : α ≠ 0 := ne_of_gt hα
        have h2j_ne : (2 ^ j : ℝ) ≠ 0 := ne_of_gt h2p
        field_simp
      linarith
    have hsum_le : ∑ j ∈ Finset.range J, D j / F (2 ^ j) ≤
        (2 / α) * ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hterm j)
    have hcons := dyadic_dissipation_conservation hrec J
    have hF_nn : 0 ≤ F (2 ^ J) / (2 ^ J : ℝ) := le_trans (le_of_lt hα) (hF_lo J)
    have hsum_bd : ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) ≤ F 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℝ) ≤ 2 / α)
    have heq : (2 / α) * F 1 = 2 * F 1 / α := by ring
    linarith


/-!
## Section 4 (`[NO3A + NQ3A + NS3A]`): Pure-Algebra Hellinger–Pinsker Zero-Fourier `3x + 1` Shannon Carry Floor & Fourier-Variance Soliton Antenna Bridge
-/

/-- Mod-`3` coarse projection of a distribution `κ` on `ZMod (3^k)` onto `ZMod 3`. -/
def projMod3 (k : ℕ) (κ : ZMod (3 ^ k) → ℝ) (r : ZMod 3) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r.val), κ x

/-! ### Minimal Pure-`ℝ` 2D Pair Arithmetic & Modular DFT (Zero `ℂ`) -/

/-- Pure-`ℝ` 2D pair addition. -/
def cAdd (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 + w.1, z.2 + w.2)

/-- Pure-`ℝ` 2D pair subtraction. -/
def cSub (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 - w.1, z.2 - w.2)

/-- Pure-`ℝ` scalar multiplication on `ℝ × ℝ`. -/
def cSmul (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (c * z.1, c * z.2)

/-- Pure-`ℝ` 2D pair multiplication. -/
def cMul (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Pure-`ℝ` 2D pair conjugation. -/
def cConj (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

/-- Pure-`ℝ` squared Euclidean norm `a^2 + b^2`. -/
def cNormSq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Pure-`ℝ` unit-circle phase `θ ↦ (cos θ, sin θ)`. -/
noncomputable def cExp (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Pure-`ℝ` finite sum over `ℝ × ℝ`. -/
def cSum {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) : ℝ × ℝ :=
  (∑ a ∈ s, (f a).1, ∑ a ∈ s, (f a).2)

/-- Modular additive character `e_M(-ξ · x)` on `ZMod M` in pure `ℝ × ℝ`. -/
noncomputable def charMod (M : ℕ) (ξ x : ZMod M) : ℝ × ℝ :=
  cExp (-2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ))

/-- Pure-`ℝ` DFT `μ̂(ξ) = ∑_x μ(x) charMod M ξ x` on `ZMod M`. -/
noncomputable def dftProb (M : ℕ) [NeZero M] (μ : ZMod M → ℝ) (ξ : ZMod M) : ℝ × ℝ :=
  cSum Finset.univ (fun x => cSmul (μ x) (charMod M ξ x))

/-- Exact pure-`ℝ` Fourier Variance `V_2(w, ν; ξ) = ∑_s w(s) |ν̂_s(ξ) - μ̂(ξ)|^2` (`[NQ3A + NS3A]`). -/
noncomputable def fourierVar {σ : Type*} [Fintype σ] (M : ℕ) [NeZero M]
    (w : σ → ℝ) (ν : σ → ZMod M → ℝ) (ξ : ZMod M) : ℝ :=
  ∑ s : σ, w s * cNormSq (cSub (dftProb M (ν s) ξ) (dftProb M (margDist w ν) ξ))

/-! ### Exact Zero-Gain Rigidity, Pairwise TV-Squared Carry Floor, & Unconditional All-`k` `3x + 1` Shannon Floor -/

private lemma tvDist_nonneg {α : Type*} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private lemma tvDist_symm {α : Type*} [Fintype α] (μ ν : α → ℝ) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist; congr 1; exact Finset.sum_congr rfl (fun a _ => abs_sub_comm _ _)

private lemma tvDist_triangle {α : Type*} [Fintype α] (μ ρ ν : α → ℝ) :
    tvDist μ ν ≤ tvDist μ ρ + tvDist ρ ν := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => abs_sub_le (μ a) (ρ a) (ν a))) (by positivity)

private lemma tvDist_transDist_eq {M : ℕ} [NeZero M] (c c' : ZMod M) (μ : ZMod M → ℝ) :
    tvDist (transDist M c μ) (transDist M c' μ) = tvDist (transDist M (c - c') μ) μ := by
  unfold tvDist transDist; congr 1
  have hbij : Function.Bijective (fun x : ZMod M => x - c') :=
    Function.bijective_iff_has_inverse.mpr ⟨fun y => y + c', fun x => sub_add_cancel x c', fun y => add_sub_cancel_right y c'⟩
  exact Fintype.sum_bijective (fun x => x - c') hbij _ (fun y => |μ (y - (c - c')) - μ y|)
    (fun x => by rw [show x - c' - (c - c') = x - c by ring])

/-- **Exact Zero-Gain Rigidity & Pairwise TV-Squared Lower Bound for Additive Convolution**:
1. `H(μ * κ) = H(μ) ↔ ∀ c c', 0 < κ c → 0 < κ c' → τ_c μ = τ_{c'} μ`;
2. `(1/4) ∑_{c, c'} κ(c) κ(c') TV(τ_c μ, τ_{c'} μ)^2 ≤ H(μ * κ) - H(μ)`! -/
private lemma shannonEnt_probConv_rigidity_and_tv_floor {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) :
    (shannonEnt (probConv M μ κ) = shannonEnt μ ↔
      ∀ c c' : ZMod M, 0 < κ c → 0 < κ c' → transDist M c μ = transDist M c' μ) ∧
    (1 / 4 : ℝ) * ∑ c : ZMod M, ∑ c' : ZMod M,
        κ c * κ c' * (tvDist (transDist M c μ) (transDist M c' μ)) ^ 2 ≤
      shannonEnt (probConv M μ κ) - shannonEnt μ := by
  have hconv := probConv_isProbDist hμ hκ
  have hkl_id := (shannonEnt_probConv_sub_eq_kl hμ hκ).1
  have habs : ∀ c : ZMod M, κ c ≠ 0 → ∀ x : ZMod M, probConv M μ κ x = 0 → transDist M c μ x = 0 := by
    intro c hc x hx0
    have hpos : 0 < κ c := lt_of_le_of_ne (hκ.1 c) (Ne.symm hc)
    have hrew := congrFun (probConv_eq_margDist_trans μ κ) x
    rw [hrew] at hx0
    have hle : κ c * transDist M c μ x ≤ margDist κ (fun d => transDist M d μ) x :=
      Finset.single_le_sum (f := fun d => κ d * transDist M d μ x)
        (fun d _ => mul_nonneg (hκ.1 d) ((transDist_isProbDist d hμ).1 x)) (Finset.mem_univ c)
    nlinarith [(transDist_isProbDist c hμ).1 x]
  constructor
  · constructor
    · intro heq c c' hc hc'
      have hsum0 : ∑ d : ZMod M, κ d * klDiv (transDist M d μ) (probConv M μ κ) = 0 := by linarith
      have hzero_of_pos : ∀ d : ZMod M, 0 < κ d → transDist M d μ = probConv M μ κ := fun d hd => by
        have hle := Finset.single_le_sum (f := fun t => κ t * klDiv (transDist M t μ) (probConv M μ κ))
          (fun t _ => by
            by_cases ht : κ t = 0
            · simp [ht]
            · exact mul_nonneg (hκ.1 t) (klDiv_nonneg (transDist_isProbDist t hμ) hconv (habs t ht)))
          (Finset.mem_univ d)
        have hkl_nn := klDiv_nonneg (transDist_isProbDist d hμ) hconv (habs d (ne_of_gt hd))
        have hkl0 : klDiv (transDist M d μ) (probConv M μ κ) = 0 := by nlinarith
        exact (hellinger_pinsker_kl (transDist_isProbDist d hμ) hconv (habs d (ne_of_gt hd))).2.2.2.mp hkl0
      rw [hzero_of_pos c hc, hzero_of_pos c' hc']
    · intro hall
      have hex : ∃ c0 : ZMod M, 0 < κ c0 := by
        by_contra hnone
        have hall0 : ∀ c : ZMod M, κ c = 0 := fun c => by
          have hle : ¬ (0 < κ c) := fun h => hnone ⟨c, h⟩
          linarith [hκ.1 c]
        have hsum0 : ∑ c : ZMod M, κ c = 0 := Finset.sum_eq_zero (fun c _ => hall0 c)
        linarith [hκ.2]
      rcases hex with ⟨c0, hc0⟩
      have hconv_eq : probConv M μ κ = transDist M c0 μ := by
        rw [probConv_eq_margDist_trans μ κ]
        funext x; unfold margDist
        have hterm : ∀ c : ZMod M, κ c * transDist M c μ x = κ c * transDist M c0 μ x := fun c => by
          by_cases hc : κ c = 0
          · simp [hc]
          · rw [hall c c0 (lt_of_le_of_ne (hκ.1 c) (Ne.symm hc)) hc0]
        rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.sum_mul, hκ.2, one_mul]
      rw [hconv_eq, shannonEnt_transDist c0 μ]
  · -- Pairwise TV-squared bound via triangle + (x+y)^2 ≤ 2x^2 + 2y^2 + Hellinger-Pinsker!
    have hpair_le : ∀ c c' : ZMod M,
        κ c * κ c' * (tvDist (transDist M c μ) (transDist M c' μ)) ^ 2 ≤
        2 * κ c * κ c' * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 +
        2 * κ c * κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 := fun c c' => by
      have htri := tvDist_triangle (transDist M c μ) (probConv M μ κ) (transDist M c' μ)
      rw [tvDist_symm (probConv M μ κ) (transDist M c' μ)] at htri
      have hnn := tvDist_nonneg (transDist M c μ) (transDist M c' μ)
      have hsq : (tvDist (transDist M c μ) (transDist M c' μ)) ^ 2 ≤
          2 * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 +
          2 * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 := by
        have h1 : (tvDist (transDist M c μ) (transDist M c' μ)) ^ 2 ≤
            (tvDist (transDist M c μ) (probConv M μ κ) + tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 :=
          pow_le_pow_left₀ hnn htri 2
        nlinarith [sq_nonneg (tvDist (transDist M c μ) (probConv M μ κ) - tvDist (transDist M c' μ) (probConv M μ κ))]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hκ.1 c) (hκ.1 c'))
      linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun c' _ => hpair_le c c'))
    have hrhs_eval : ∑ c : ZMod M, ∑ c' : ZMod M,
        (2 * κ c * κ c' * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 +
         2 * κ c * κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2) =
        4 * ∑ c : ZMod M, κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 := by
      have h1 : ∀ c : ZMod M, ∑ c' : ZMod M,
          (2 * κ c * κ c' * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 +
           2 * κ c * κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2) =
          2 * κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 +
          2 * κ c * ∑ c' : ZMod M, κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 := fun c => by
        rw [Finset.sum_add_distrib]
        have ha : ∑ c' : ZMod M, 2 * κ c * κ c' * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 =
            2 * κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 := by
          have : ∑ c' : ZMod M, 2 * κ c * κ c' * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 =
              (2 * κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2) * ∑ c' : ZMod M, κ c' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c' _ => by ring)
          rw [this, hκ.2, mul_one]
        have hb : ∑ c' : ZMod M, 2 * κ c * κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 =
            2 * κ c * ∑ c' : ZMod M, κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c' _ => by ring)
        rw [ha, hb]
      rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_add_distrib]
      have hA : ∑ c : ZMod M, 2 * κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 =
          2 * ∑ c : ZMod M, κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by ring)
      have hB : ∑ c : ZMod M, 2 * κ c * (∑ c' : ZMod M, κ c' * (tvDist (transDist M c' μ) (probConv M μ κ)) ^ 2) =
          2 * ∑ c : ZMod M, κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 := by
        rw [← Finset.sum_mul, show ∑ c : ZMod M, 2 * κ c = 2 * ∑ c : ZMod M, κ c from (Finset.mul_sum ..).symm,
          hκ.2, mul_one]
      rw [hA, hB]; ring
    have htv_kl : ∑ c : ZMod M, κ c * (tvDist (transDist M c μ) (probConv M μ κ)) ^ 2 ≤
        ∑ c : ZMod M, κ c * klDiv (transDist M c μ) (probConv M μ κ) := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      by_cases hc : κ c = 0
      · simp [hc]
      · have hp := hellinger_pinsker_kl (transDist_isProbDist c hμ) hconv (habs c hc)
        exact mul_le_mul_of_nonneg_left (le_trans hp.1 hp.2.1) (hκ.1 c)
    rw [hkl_id]; linarith

/-- **Unconditional All-`k` `3ℤ`-Void Translation-Separation Lemma (`3x + 1`)**:
For EVERY `k ≥ 1`, EVERY probability distribution `μ` on `ZMod (3^k)` vanishing on multiples of `3`,
and EVERY `c, c' : ZMod (3^k)` with `c.val % 3 ≠ c'.val % 3`:
`TV(τ_c μ, τ_{c'} μ) ≥ 1 / 2`! -/
private lemma three_adic_void_tv_ge_half {k : ℕ} (hk : 1 ≤ k) {μ : ZMod (3 ^ k) → ℝ}
    (hμ : IsProbDist μ) (hvoid : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ x = 0)
    {c c' : ZMod (3 ^ k)} (hne : c.val % 3 ≠ c'.val % 3) :
    (1 / 2 : ℝ) ≤ tvDist (transDist (3 ^ k) c μ) (transDist (3 ^ k) c' μ) := by
  have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hadd_mod3 : ∀ x y : ZMod (3 ^ k), (x + y).val % 3 = (x.val + y.val) % 3 := fun x y => by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd3]
  set d : ZMod (3 ^ k) := c - c'
  have hd_ne0 : d.val % 3 ≠ 0 := by
    have h1 := hadd_mod3 d c'
    rw [sub_add_cancel] at h1; omega
  rw [tvDist_transDist_eq c c' μ]
  set S0 : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = 0)
  set Sd : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = d.val % 3)
  set Sother : Finset (ZMod (3 ^ k)) :=
    Finset.univ.filter (fun y : ZMod (3 ^ k) => y.val % 3 ≠ 0 ∧ y.val % 3 ≠ d.val % 3)
  have hdisj : Disjoint S0 Sd := by
    rw [Finset.disjoint_filter]
    intro x _ h0 hd; omega
  have hsum_ge : ∑ x ∈ S0, |transDist (3 ^ k) d μ x - μ x| + ∑ x ∈ Sd, |transDist (3 ^ k) d μ x - μ x| ≤
      ∑ x : ZMod (3 ^ k), |transDist (3 ^ k) d μ x - μ x| := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  -- On S0: μ x = 0, so |μ(x - d) - μ x| = μ(x - d); biject S0 onto Sother via x ↦ x - d!
  have hS0_eq : ∑ x ∈ S0, |transDist (3 ^ k) d μ x - μ x| = ∑ y ∈ Sother, μ y := by
    have h1 : ∑ x ∈ S0, |transDist (3 ^ k) d μ x - μ x| = ∑ x ∈ S0, μ (x - d) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
      unfold transDist
      rw [hvoid x hx0, sub_zero, abs_of_nonneg (hμ.1 _)]
    rw [h1]
    refine Finset.sum_bij (fun x _ => x - d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
      have hadd := hadd_mod3 (x - d) d
      rw [sub_add_cancel] at hadd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    · intro a _ b _ hab; exact sub_left_inj.mp hab
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hyd⟩
      refine ⟨y + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y d⟩
      rw [hadd_mod3]; omega
  -- On Sd: (x - d).val % 3 = 0 so μ(x - d) = 0, hence |μ(x - d) - μ x| = μ x!
  have hSd_eq : ∑ x ∈ Sd, |transDist (3 ^ k) d μ x - μ x| = ∑ x ∈ Sd, μ x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxd : x.val % 3 = d.val % 3 := (Finset.mem_filter.mp hx).2
    have hsub0 : (x - d).val % 3 = 0 := by
      have hadd := hadd_mod3 (x - d) d
      rw [sub_add_cancel] at hadd; omega
    unfold transDist
    rw [hvoid (x - d) hsub0, zero_sub, abs_neg, abs_of_nonneg (hμ.1 x)]
  -- Sother ∪ Sd = {y : y.val % 3 ≠ 0} and μ vanishes on S0, so ∑ Sother + ∑ Sd = 1!
  have hdisj2 : Disjoint Sother Sd := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2; exact h1.2 h2
  have htot1 : ∑ y ∈ Sother, μ y + ∑ y ∈ Sd, μ y = 1 := by
    rw [← Finset.sum_union hdisj2, ← hμ.2]
    refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
    by_cases hy0 : y.val % 3 = 0
    · exact hvoid y hy0
    · exfalso
      by_cases hyd : y.val % 3 = d.val % 3
      · exact hy (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyd⟩))
      · exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hyd⟩))
  unfold tvDist
  linarith

/-- **FIRST UNCONDITIONAL ALL-`k` ZERO-FOURIER SHANNON-ENTROPY CARRY FLOOR ON `3x + 1`**:
For EVERY `k ≥ 1`, EVERY `3ℤ`-void probability distribution `μ` on `ZMod (3^k)`, and EVERY
carry kernel `κ` on `ZMod (3^k)`:
`(1 / 16) * (1 - Coll(projMod3 k κ)) ≤ H(μ * κ) - H(μ)`! -/
private lemma shannonEnt_probConv_three_adic_carry_floor {k : ℕ} (hk : 1 ≤ k)
    {μ κ : ZMod (3 ^ k) → ℝ} (hμ : IsProbDist μ) (hκ : IsProbDist κ)
    (hvoid : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ x = 0) :
    (1 / 16 : ℝ) * (1 - collProb (projMod3 k κ)) ≤ shannonEnt (probConv (3 ^ k) μ κ) - shannonEnt μ := by
  have hpair := (shannonEnt_probConv_rigidity_and_tv_floor hμ hκ).2
  have hlow : (1 / 4 : ℝ) * ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k),
        (if c.val % 3 ≠ c'.val % 3 then κ c * κ c' else 0) ≤
      ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k),
        κ c * κ c' * (tvDist (transDist (3 ^ k) c μ) (transDist (3 ^ k) c' μ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun c' _ => ?_)
    by_cases hne : c.val % 3 ≠ c'.val % 3
    · simp only [iff_true_intro hne, ↓reduceIte]
      have htv := three_adic_void_tv_ge_half hk hμ hvoid hne
      have hsq : (1 / 4 : ℝ) ≤ (tvDist (transDist (3 ^ k) c μ) (transDist (3 ^ k) c' μ)) ^ 2 := by
        nlinarith [tvDist_nonneg (transDist (3 ^ k) c μ) (transDist (3 ^ k) c' μ)]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hκ.1 c) (hκ.1 c'))
      linarith
    · simp only [iff_false_intro hne, ↓reduceIte, mul_zero]
      exact mul_nonneg (mul_nonneg (hκ.1 c) (hκ.1 c')) (sq_nonneg _)
  -- Exact identity: ∑_{c, c'} (if c%3 ≠ c'%3 then κ c * κ c' else 0) = 1 - collProb (projMod3 k κ)!
  have hcoll_id : ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k),
      (if c.val % 3 ≠ c'.val % 3 then κ c * κ c' else 0) = 1 - collProb (projMod3 k κ) := by
    have htot : (1 : ℝ) = ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k), κ c * κ c' := by
      have : ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k), κ c * κ c' =
          (∑ c : ZMod (3 ^ k), κ c) * (∑ c' : ZMod (3 ^ k), κ c') := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun c _ => (Finset.mul_sum ..).symm)
      rw [this, hκ.2, mul_one]
    have hdiag : collProb (projMod3 k κ) =
        ∑ c : ZMod (3 ^ k), ∑ c' : ZMod (3 ^ k), (if c.val % 3 = c'.val % 3 then κ c * κ c' else 0) := by
      unfold collProb projMod3
      have hsq : ∀ r : ZMod 3,
          (∑ c ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r.val), κ c) ^ 2 =
          ∑ c ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r.val),
            ∑ c' : ZMod (3 ^ k), (if c.val % 3 = c'.val % 3 then κ c * κ c' else 0) := fun r => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have hcr : c.val % 3 = r.val := (Finset.mem_filter.mp hc).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [Finset.sum_congr rfl (fun r _ => hsq r)]
      have hmap : ∀ r : ZMod 3,
          Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r.val) =
          Finset.univ.filter (fun x : ZMod (3 ^ k) => ((x.val % 3 : ℕ) : ZMod 3) = r) := fun r => by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), h]
        · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at this
      rw [Finset.sum_congr rfl (fun r _ => by rw [hmap r])]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [htot, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun c' _ => by by_cases h : c.val % 3 = c'.val % 3 <;> simp [h])
  linarith

/-! ### Exact Pure-`ℝ` Fourier-Variance Identity & Soliton Antenna Mutual-Information Lower Bound (`[NQ3A + NS3A]`) -/

private lemma cNormSq_nonneg (z : ℝ × ℝ) : 0 ≤ cNormSq z := by
  unfold cNormSq; positivity

private lemma cMul_cConj_self (z : ℝ × ℝ) : cMul z (cConj z) = (cNormSq z, 0) := by
  rcases z with ⟨a, b⟩; unfold cMul cConj cNormSq; dsimp only; ext <;> ring

private lemma cExp_zero : cExp 0 = (1, 0) := by
  unfold cExp; simp

private lemma cExp_add (θ φ : ℝ) : cExp (θ + φ) = cMul (cExp θ) (cExp φ) := by
  unfold cExp cMul; dsimp only
  ext
  · exact Real.cos_add θ φ
  · rw [Real.sin_add θ φ]; ring

private lemma cExp_neg (θ : ℝ) : cExp (-θ) = cConj (cExp θ) := by
  unfold cExp cConj; dsimp only; ext <;> simp

private lemma cExp_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    cExp (θ + (k : ℝ) * (2 * Real.pi)) = cExp θ := by
  unfold cExp; ext
  · exact Real.cos_add_int_mul_two_pi θ k
  · exact Real.sin_add_int_mul_two_pi θ k

private lemma cSum_congr {α : Type*} {s t : Finset α} (h : s = t) {f g : α → ℝ × ℝ}
    (hf : ∀ a ∈ t, f a = g a) : cSum s f = cSum t g := by
  subst h; ext
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.fst (hf a ha))
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.snd (hf a ha))

private lemma cSum_cMul {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) (w : ℝ × ℝ) :
    cMul (cSum s f) w = cSum s (fun a => cMul (f a) w) := by
  rcases w with ⟨c, d⟩; ext
  · simp [cMul, cSum, Finset.sum_mul, Finset.sum_sub_distrib]
  · simp [cMul, cSum, Finset.sum_mul, Finset.sum_add_distrib]

private lemma cMul_cSum {α : Type*} (z : ℝ × ℝ) (s : Finset α) (f : α → ℝ × ℝ) :
    cMul z (cSum s f) = cSum s (fun a => cMul z (f a)) := by
  rcases z with ⟨a, b⟩; ext
  · simp [cMul, cSum, Finset.mul_sum, Finset.sum_sub_distrib]
  · simp [cMul, cSum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma charMod_zero_left {M : ℕ} [NeZero M] (x : ZMod M) : charMod M 0 x = (1, 0) := by
  unfold charMod; simp [cExp_zero]

private lemma charMod_sub_right {M : ℕ} [NeZero M] (ξ x y : ZMod M) :
    cMul (charMod M ξ x) (cConj (charMod M ξ y)) = charMod M ξ (x - y) := by
  unfold charMod
  rw [← cExp_neg, ← cExp_add]
  have hM_pos : 0 < M := NeZero.pos M
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : ((x - y).val : ℤ) ≡ (x.val : ℤ) - (y.val : ℤ) [ZMOD (M : ℤ)] := by
    have h1 : (x - y) + y = x := sub_add_cancel x y
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_add] at h2
    have h3 : ((x - y).val + y.val : ℕ) % M = x.val % M := by rw [h2, Nat.mod_eq_of_lt x.val_lt]
    have h4 := Nat.div_add_mod ((x - y).val + y.val) M
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd : (M : ℤ) ∣ (((x - y).val : ℤ) - ((x.val : ℤ) - (y.val : ℤ))) := by
      refine ⟨(((x - y).val + y.val) / M : ℕ), ?_⟩
      have h4Z : (M : ℤ) * (((x - y).val + y.val) / M : ℕ) + (((x - y).val + y.val) % M : ℕ) =
          ((x - y).val : ℤ) + (y.val : ℤ) := by exact_mod_cast h4
      have h3Z : ((((x - y).val + y.val) % M : ℕ) : ℤ) = (x.val : ℤ) := by
        exact_mod_cast (by rw [h3, Nat.mod_eq_of_lt x.val_lt] : ((x - y).val + y.val) % M = x.val)
      linarith
    exact Int.emod_eq_zero_of_dvd hdvd
  rcases Int.ModEq.symm hmod |> Int.modEq_iff_dvd.mp with ⟨q, hq⟩
  have hξ_int : ((ξ.val * x.val : ℕ) : ℝ) - ((ξ.val * y.val : ℕ) : ℝ) =
      ((ξ.val * (x - y).val : ℕ) : ℝ) - (ξ.val : ℝ) * (q : ℝ) * (M : ℝ) := by
    have hqR : ((x - y).val : ℝ) - ((x.val : ℝ) - (y.val : ℝ)) = (M : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    push_cast; nlinarith
  have harg : -2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ) +
      -(-2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (M : ℝ)) =
      -2 * Real.pi * ((ξ.val * (x - y).val : ℕ) : ℝ) / (M : ℝ) +
      (((ξ.val : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
    have h1 : -2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ) +
        -(-2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (M : ℝ)) =
        -2 * Real.pi * (((ξ.val * x.val : ℕ) : ℝ) - ((ξ.val * y.val : ℕ) : ℝ)) / (M : ℝ) := by ring
    rw [h1, hξ_int]; push_cast; field_simp; ring
  rw [harg, cExp_add_int_mul_two_pi]

private lemma charMod_add_left {M : ℕ} [NeZero M] (ξ η x : ZMod M) :
    charMod M (ξ + η) x = cMul (charMod M ξ x) (charMod M η x) := by
  unfold charMod; rw [← cExp_add]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdm := Nat.div_add_mod (ξ.val + η.val) M
  have hv : (ξ + η).val = (ξ.val + η.val) % M := ZMod.val_add ξ η
  have hmul : (((ξ + η).val * x.val : ℕ) : ℝ) =
      ((ξ.val * x.val : ℕ) : ℝ) + ((η.val * x.val : ℕ) : ℝ) -
      (((ξ.val + η.val) / M * x.val : ℕ) : ℝ) * (M : ℝ) := by
    have h1 : ((ξ + η).val : ℝ) + (M : ℝ) * (((ξ.val + η.val) / M : ℕ) : ℝ) =
        (ξ.val : ℝ) + (η.val : ℝ) := by
      have : (ξ + η).val + M * ((ξ.val + η.val) / M) = ξ.val + η.val := by omega
      exact_mod_cast this
    push_cast; nlinarith
  have harg : -2 * Real.pi * (((ξ + η).val * x.val : ℕ) : ℝ) / (M : ℝ) =
      (-2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ) +
       -2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / (M : ℝ)) +
      ((((ξ.val + η.val) / M * x.val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hq_cast : ((((ξ.val + η.val) / M * x.val : ℕ) : ℤ) : ℝ) =
        (((ξ.val + η.val) / M * x.val : ℕ) : ℝ) := by norm_cast
    rw [hmul, hq_cast]; field_simp; ring
  rw [harg, cExp_add_int_mul_two_pi]

private lemma charMod_orthogonality {M : ℕ} [NeZero M] (x : ZMod M) :
    cSum Finset.univ (fun ξ : ZMod M => charMod M ξ x) = if x = 0 then ((M : ℝ), 0) else (0, 0) := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    have h1 : ∀ ξ : ZMod M, charMod M ξ 0 = (1, 0) := fun ξ => by unfold charMod; simp [cExp_zero]
    rw [cSum_congr rfl (fun ξ _ => h1 ξ)]
    ext <;> simp [cSum, ZMod.card]
  · simp only [iff_false_intro hx, ↓reduceIte]
    have hshift : cMul (charMod M 1 x) (cSum Finset.univ (fun ξ : ZMod M => charMod M ξ x)) =
        cSum Finset.univ (fun ξ : ZMod M => charMod M ξ x) := by
      rw [cMul_cSum]
      have h1 : ∀ ξ : ZMod M, cMul (charMod M 1 x) (charMod M ξ x) = charMod M (1 + ξ) x :=
        fun ξ => (charMod_add_left 1 ξ x).symm
      rw [cSum_congr rfl (fun ξ _ => h1 ξ)]
      have hbij : Function.Bijective (fun ξ : ZMod M => (1 : ZMod M) + ξ) :=
        Function.bijective_iff_has_inverse.mpr ⟨fun η => η - 1, fun ξ => add_sub_cancel_left 1 ξ, fun η => add_sub_cancel 1 η⟩
      ext
      · exact Fintype.sum_bijective _ hbij _ (fun η => (charMod M η x).1) (fun _ => rfl)
      · exact Fintype.sum_bijective _ hbij _ (fun η => (charMod M η x).2) (fun _ => rfl)
    have hne1 : charMod M 1 x ≠ (1, 0) := by
      intro h1
      have hcos : Real.cos (-2 * Real.pi * (((1 : ZMod M).val * x.val : ℕ) : ℝ) / (M : ℝ)) = 1 :=
        congrArg Prod.fst h1
      have hMgt1 : 1 < M := by
        by_contra hle
        have hM1 : M = 1 := by have := NeZero.pos M; omega
        subst hM1; exact hx (Subsingleton.elim x 0)
      have h1val : (1 : ZMod M).val = 1 := by
        rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) from Nat.cast_one.symm, ZMod.val_natCast, Nat.mod_eq_of_lt hMgt1]
      have hx_pos : 0 < x.val := by
        have h0 : x.val ≠ 0 := fun h => hx (ZMod.val_injective M (by simpa using h))
        omega
      have hx_lt : x.val < M := x.val_lt
      have hθ : -2 * Real.pi * (((1 : ZMod M).val * x.val : ℕ) : ℝ) / (M : ℝ) =
          -(2 * Real.pi * (x.val : ℝ) / (M : ℝ)) := by rw [h1val, one_mul]; ring
      rw [hθ, Real.cos_neg] at hcos
      set φ := 2 * Real.pi * (x.val : ℝ) / (M : ℝ)
      have hφ_pos : 0 < φ := by
        dsimp only [φ]; have hpi := Real.pi_pos; positivity
      have hφ_lt : φ < 2 * Real.pi := by
        dsimp only [φ]; have hpi := Real.pi_pos
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
        have hxR : (x.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hx_lt
        nlinarith
      have hlt1 : Real.cos φ < 1 := by
        by_cases hle : φ ≤ Real.pi
        · have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
            ⟨le_of_lt hφ_pos, hle⟩ hφ_pos
          rwa [Real.cos_zero] at h
        · have h2pi : 0 < 2 * Real.pi - φ := by linarith
          have h2pi_le : 2 * Real.pi - φ ≤ Real.pi := by linarith
          have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
            ⟨le_of_lt h2pi, h2pi_le⟩ h2pi
          rw [Real.cos_two_pi_sub, Real.cos_zero] at h
          exact h
      linarith
    set S := cSum Finset.univ (fun ξ : ZMod M => charMod M ξ x)
    set z := charMod M 1 x
    have hS1 : (z.1 - 1) * S.1 - z.2 * S.2 = 0 := by
      have h1 := congrArg Prod.fst hshift; unfold cMul at h1; dsimp only at h1; linarith
    have hS2 : z.2 * S.1 + (z.1 - 1) * S.2 = 0 := by
      have h2 := congrArg Prod.snd hshift; unfold cMul at h2; dsimp only at h2; linarith
    have hdet : (z.1 - 1) ^ 2 + z.2 ^ 2 > 0 := by
      by_contra hle
      have h0 : (z.1 - 1) ^ 2 + z.2 ^ 2 = 0 := by nlinarith [sq_nonneg (z.1 - 1), sq_nonneg z.2]
      have hz1 : z.1 = 1 := by nlinarith [sq_nonneg (z.1 - 1), sq_nonneg z.2]
      have hz2 : z.2 = 0 := by nlinarith [sq_nonneg (z.1 - 1), sq_nonneg z.2]
      exact hne1 (Prod.ext hz1 hz2)
    have h1 : ((z.1 - 1) ^ 2 + z.2 ^ 2) * S.1 = 0 := by
      linear_combination (z.1 - 1) * hS1 + z.2 * hS2
    have h2 : ((z.1 - 1) ^ 2 + z.2 ^ 2) * S.2 = 0 := by
      linear_combination -z.2 * hS1 + (z.1 - 1) * hS2
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (ne_of_gt hdet))
      ((mul_eq_zero.mp h2).resolve_left (ne_of_gt hdet))

private lemma l2_eq_parseval {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    ∑ ξ : ZMod M, cNormSq (dftProb M f ξ) = (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2 := by
  have h1 : (∑ ξ : ZMod M, cNormSq (dftProb M f ξ), (0 : ℝ)) =
      cSum Finset.univ (fun ξ : ZMod M => cMul (dftProb M f ξ) (cConj (dftProb M f ξ))) := by
    ext
    · exact Finset.sum_congr rfl (fun ξ _ => by dsimp only; rw [cMul_cConj_self])
    · symm; refine Finset.sum_eq_zero (fun ξ _ => by dsimp only; rw [cMul_cConj_self])
  have h2 : cSum Finset.univ (fun ξ : ZMod M => cMul (dftProb M f ξ) (cConj (dftProb M f ξ))) =
      cSum Finset.univ (fun x : ZMod M => cSum Finset.univ (fun y : ZMod M =>
        cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M ξ (x - y))))) := by
    have hinner : ∀ ξ : ZMod M, cMul (dftProb M f ξ) (cConj (dftProb M f ξ)) =
        cSum Finset.univ (fun x : ZMod M => cSum Finset.univ (fun y : ZMod M =>
          cSmul (f x * f y) (charMod M ξ (x - y)))) := fun ξ => by
      unfold dftProb
      have hconj : cConj (cSum Finset.univ (fun y : ZMod M => cSmul (f y) (charMod M ξ y))) =
          cSum Finset.univ (fun y : ZMod M => cSmul (f y) (cConj (charMod M ξ y))) := by
        ext <;> simp [cConj, cSmul, cSum, Finset.sum_neg_distrib]
      rw [hconj, cSum_cMul]
      refine cSum_congr rfl (fun x _ => ?_)
      rw [cMul_cSum]
      refine cSum_congr rfl (fun y _ => ?_)
      rw [← charMod_sub_right]
      ext <;> unfold cMul cSmul <;> dsimp only <;> ring
    rw [cSum_congr rfl (fun ξ _ => hinner ξ)]
    ext
    · dsimp only [cSum, cSmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun y _ => (Finset.mul_sum ..).symm)
    · dsimp only [cSum, cSmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun y _ => (Finset.mul_sum ..).symm)
  have h3 : (cSum Finset.univ (fun x : ZMod M => cSum Finset.univ (fun y : ZMod M =>
      cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M ξ (x - y)))))).1 =
      (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2 := by
    change ∑ x : ZMod M, ∑ y : ZMod M,
        (cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M ξ (x - y)))).1 =
      (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hdiag : ∀ y : ZMod M, (cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M ξ (x - y)))).1 =
        if y = x then (M : ℝ) * (f x) ^ 2 else 0 := fun y => by
      rw [charMod_orthogonality (x - y)]
      by_cases hy : y = x
      · subst hy; simp [cSmul, sq]; ring
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [iff_false_intro hy, iff_false_intro hne, cSmul]
    rw [Finset.sum_congr rfl (fun y _ => hdiag y), Finset.sum_ite_eq' Finset.univ x]
    simp
  have hf := congrArg Prod.fst (h1.trans h2)
  linarith

/-- **Exact Pure-`ℝ` Fourier-Variance Identity, Parseval-Collision Law (`[NS3A]`), & Soliton Antenna
Mutual-Information Lower Bound (`[NQ3A + NS3A]`)**:
For ANY finite channel `(w, ν)` into `ZMod M`:
1. `fourierVar M w ν 0 = 0`;
2. `fourierVar M w ν ξ = (∑ s, w s * |ν̂_s(ξ)|^2) - |μ̂(ξ)|^2 ≥ 0`;
3. `∑ ξ, fourierVar M w ν ξ = M * (∑ s, w s * ∑ x, (ν s x - μ x)^2) = M * ((∑ s, w s * Coll(ν s)) - Coll(μ))`;
4. `(1 / (4 * M)) * ∑ ξ, fourierVar M w ν ξ ≤ mutualInfo w ν` (and for EVERY subset `Ω ⊆ ZMod M`,
   `(1 / (4 * M)) * ∑ ξ ∈ Ω, fourierVar M w ν ξ ≤ mutualInfo w ν`)! -/
private lemma fourierVar_parseval_and_soliton_antenna_bound {σ : Type*} [Fintype σ] {M : ℕ} [NeZero M]
    {w : σ → ℝ} {ν : σ → ZMod M → ℝ} (hw : IsProbDist w) (hν : ∀ s, w s ≠ 0 → IsProbDist (ν s)) :
    let μ := margDist w ν
    fourierVar M w ν 0 = 0 ∧
    (∀ ξ : ZMod M, 0 ≤ fourierVar M w ν ξ ∧
      fourierVar M w ν ξ = (∑ s : σ, w s * cNormSq (dftProb M (ν s) ξ)) - cNormSq (dftProb M μ ξ)) ∧
    ∑ ξ : ZMod M, fourierVar M w ν ξ = (M : ℝ) * ∑ s : σ, w s * ∑ x : ZMod M, (ν s x - μ x) ^ 2 ∧
    ∑ ξ : ZMod M, fourierVar M w ν ξ = (M : ℝ) * ((∑ s : σ, w s * collProb (ν s)) - collProb μ) ∧
    (1 / (4 * (M : ℝ))) * ∑ ξ : ZMod M, fourierVar M w ν ξ ≤ mutualInfo w ν ∧
    (∀ Ω : Finset (ZMod M), (1 / (4 * (M : ℝ))) * ∑ ξ ∈ Ω, fourierVar M w ν ξ ≤ mutualInfo w ν) := by
  intro μ
  have hμ := margDist_isProbDist hw hν
  have hdft_lin : ∀ ξ : ZMod M, dftProb M μ ξ = cSum Finset.univ (fun s : σ => cSmul (w s) (dftProb M (ν s) ξ)) := fun ξ => by
    unfold dftProb; dsimp only [μ]; unfold margDist
    ext
    · dsimp only [cSum, cSmul]
      have h1 : ∀ x : ZMod M, (∑ s : σ, w s * ν s x) * (charMod M ξ x).1 =
          ∑ s : σ, w s * (ν s x * (charMod M ξ x).1) := fun x => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
    · dsimp only [cSum, cSmul]
      have h1 : ∀ x : ZMod M, (∑ s : σ, w s * ν s x) * (charMod M ξ x).2 =
          ∑ s : σ, w s * (ν s x * (charMod M ξ x).2) := fun x => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
  have hdft_sub : ∀ (s : σ) (ξ : ZMod M),
      cSub (dftProb M (ν s) ξ) (dftProb M μ ξ) = dftProb M (fun x => ν s x - μ x) ξ := fun s ξ => by
    unfold dftProb cSub cSum cSmul; ext
    · dsimp only; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)
    · dsimp only; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have hdft_zero : ∀ f : ZMod M → ℝ, IsProbDist f → dftProb M f 0 = (1, 0) := fun f hf => by
    unfold dftProb
    have h1 : ∀ x : ZMod M, cSmul (f x) (charMod M 0 x) = (f x, 0) := fun x => by
      rw [charMod_zero_left]; unfold cSmul; dsimp only; ext <;> ring
    rw [cSum_congr rfl (fun x _ => h1 x)]
    ext
    · dsimp only [cSum]; exact hf.2
    · dsimp only [cSum]; simp
  have hv0 : fourierVar M w ν 0 = 0 := by
    unfold fourierVar
    refine Finset.sum_eq_zero (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · rw [hdft_zero (ν s) (hν s hs), hdft_zero μ hμ]; unfold cSub cNormSq; simp
  have hv_all : ∀ ξ : ZMod M, 0 ≤ fourierVar M w ν ξ ∧
      fourierVar M w ν ξ = (∑ s : σ, w s * cNormSq (dftProb M (ν s) ξ)) - cNormSq (dftProb M μ ξ) := fun ξ => by
    have hnn : 0 ≤ fourierVar M w ν ξ :=
      Finset.sum_nonneg (fun s _ => mul_nonneg (hw.1 s) (cNormSq_nonneg _))
    refine ⟨hnn, ?_⟩
    unfold fourierVar cNormSq cSub
    set m1 := (dftProb M μ ξ).1
    set m2 := (dftProb M μ ξ).2
    have hm1 : m1 = ∑ s : σ, w s * (dftProb M (ν s) ξ).1 := congrArg Prod.fst (hdft_lin ξ)
    have hm2 : m2 = ∑ s : σ, w s * (dftProb M (ν s) ξ).2 := congrArg Prod.snd (hdft_lin ξ)
    have hexp : ∀ s : σ, w s * (((dftProb M (ν s) ξ).1 - m1) ^ 2 + ((dftProb M (ν s) ξ).2 - m2) ^ 2) =
        w s * ((dftProb M (ν s) ξ).1 ^ 2 + (dftProb M (ν s) ξ).2 ^ 2) -
        2 * m1 * (w s * (dftProb M (ν s) ξ).1) - 2 * m2 * (w s * (dftProb M (ν s) ξ).2) +
        w s * (m1 ^ 2 + m2 ^ 2) := fun s => by ring
    dsimp only
    rw [Finset.sum_congr rfl (fun s _ => hexp s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      ← hm1, ← hm2, hw.2, one_mul]
    ring
  have hpars_l2 : ∑ ξ : ZMod M, fourierVar M w ν ξ =
      (M : ℝ) * ∑ s : σ, w s * ∑ x : ZMod M, (ν s x - μ x) ^ 2 := by
    unfold fourierVar
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_congr rfl (fun ξ _ => by rw [hdft_sub s ξ]), l2_eq_parseval]; ring
  have hpars_coll : ∑ ξ : ZMod M, fourierVar M w ν ξ =
      (M : ℝ) * ((∑ s : σ, w s * collProb (ν s)) - collProb μ) := by
    rw [Finset.sum_congr rfl (fun ξ _ => (hv_all ξ).2), Finset.sum_sub_distrib, Finset.sum_comm,
      l2_eq_parseval μ, mul_sub]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum, l2_eq_parseval (ν s)]; unfold collProb; ring
  have hmi_bd : (1 / (4 * (M : ℝ))) * ∑ ξ : ZMod M, fourierVar M w ν ξ ≤ mutualInfo w ν := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    rw [hpars_l2]
    have hsimp : (1 / (4 * (M : ℝ))) * ((M : ℝ) * ∑ s : σ, w s * ∑ x : ZMod M, (ν s x - μ x) ^ 2) =
        ∑ s : σ, w s * ((1 / 4 : ℝ) * ∑ x : ZMod M, (ν s x - μ x) ^ 2) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      field_simp
    rw [hsimp, (mutualInfo_bayes_symmetry hw hν).2.1]
    refine Finset.sum_le_sum (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · refine mul_le_mul_of_nonneg_left ?_ (hw.1 s)
      have habs : ∀ x : ZMod M, μ x = 0 → ν s x = 0 := fun x hx0 => by
        have hpos : 0 < w s := lt_of_le_of_ne (hw.1 s) (Ne.symm hs)
        have hle : w s * ν s x ≤ μ x :=
          Finset.single_le_sum (f := fun t => w t * ν t x) (fun t _ => by
            by_cases ht : w t = 0
            · simp [ht]
            · exact mul_nonneg (hw.1 t) ((hν t ht).1 x)) (Finset.mem_univ s)
        nlinarith [(hν s hs).1 x]
      have hp := hellinger_pinsker_kl (hν s hs) hμ habs
      have htv_sq : (1 / 4 : ℝ) * ∑ x : ZMod M, (ν s x - μ x) ^ 2 ≤ (tvDist (ν s) μ) ^ 2 := by
        unfold tvDist
        rw [mul_pow]
        have hsq : ∑ x : ZMod M, (ν s x - μ x) ^ 2 = ∑ x : ZMod M, |ν s x - μ x| ^ 2 :=
          Finset.sum_congr rfl (fun x _ => (sq_abs _).symm)
        rw [hsq]
        have hle := sum_sq_le_sq_sum_nonneg Finset.univ (fun x _ => abs_nonneg (ν s x - μ x))
        linarith
      exact le_trans htv_sq (le_trans hp.1 hp.2.1)
  refine ⟨hv0, hv_all, hpars_l2, hpars_coll, hmi_bd, fun Ω => ?_⟩
  have hsub : ∑ ξ ∈ Ω, fourierVar M w ν ξ ≤ ∑ ξ : ZMod M, fourierVar M w ν ξ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) (fun ξ _ _ => (hv_all ξ).1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  exact le_trans (mul_le_mul_of_nonneg_left hsub (by positivity)) hmi_bd

/-- **Flagship Theorem 4 (`[NO3A + NQ3A + NS3A]` — Pure-Algebra Hellinger–Pinsker Inequality,
Exact Convolution Zero-Gain Rigidity, FIRST Unconditional All-`k` Zero-Fourier `3x + 1` Shannon
Carry Floor, & Exact Fourier-Variance Soliton Antenna Mutual-Information Bridge)**. -/
theorem wall_one_exact_hellinger_pinsker_shannon_carry_floor_and_fourier_variance_antenna_bridge :
    -- (1) Pure-algebra 8-line Hellinger-Pinsker inequality & zero-KL rigidity:
    (∀ {α : Type*} [Fintype α] (μ ν : α → ℝ),
      IsProbDist μ → IsProbDist ν → (∀ a, ν a = 0 → μ a = 0) →
      (tvDist μ ν) ^ 2 ≤ ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ∧
      ∑ a : α, (Real.sqrt (μ a) - Real.sqrt (ν a)) ^ 2 ≤ klDiv μ ν ∧
      (klDiv μ ν = 0 ↔ μ = ν)) ∧
    -- (2) Exact mixture-KL convolution identity, zero-gain rigidity, & pairwise TV-squared floor:
    (∀ (M : ℕ) [NeZero M] (μ κ : ZMod M → ℝ), IsProbDist μ → IsProbDist κ →
      shannonEnt (probConv M μ κ) - shannonEnt μ =
        ∑ c : ZMod M, κ c * klDiv (transDist M c μ) (probConv M μ κ) ∧
      (shannonEnt (probConv M μ κ) = shannonEnt μ ↔
        ∀ c c' : ZMod M, 0 < κ c → 0 < κ c' → transDist M c μ = transDist M c' μ) ∧
      (1 / 4 : ℝ) * ∑ c : ZMod M, ∑ c' : ZMod M,
          κ c * κ c' * (tvDist (transDist M c μ) (transDist M c' μ)) ^ 2 ≤
        shannonEnt (probConv M μ κ) - shannonEnt μ) ∧
    -- (3) FIRST unconditional all-k zero-Fourier 3x+1 Shannon carry floor (pointwise & mixture Δ_carry!):
    (∀ (k : ℕ), 1 ≤ k → ∀ (μ κ : ZMod (3 ^ k) → ℝ),
      IsProbDist μ → IsProbDist κ → (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ x = 0) →
      (1 / 16 : ℝ) * (1 - collProb (projMod3 k κ)) ≤ shannonEnt (probConv (3 ^ k) μ κ) - shannonEnt μ) ∧
    (∀ {σ : Type*} [Fintype σ] (k m : ℕ), 1 ≤ k →
      ∀ (w : σ → ℝ) (μ_k : ZMod (3 ^ k) → ℝ) (β : σ → ZMod (3 ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ_k x = 0) →
      (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      let E_coll1 := ∑ s : σ, w s * ∑ r : ZMod (3 ^ m),
        lowDigitLaw 3 k m (β s) r * collProb (projMod3 k (carryKernel 3 k m (β s) r))
      (1 / 16 : ℝ) * (1 - E_coll1) ≤ deltaCarryEnt 3 k m w μ_k β) ∧
    -- (4) Exact pure-ℝ Fourier-variance Parseval-collision identity & Soliton Antenna MI lower bound:
    (∀ {σ : Type*} [Fintype σ] (M : ℕ) [NeZero M] (w : σ → ℝ) (ν : σ → ZMod M → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (ν s)) →
      fourierVar M w ν 0 = 0 ∧
      ∑ ξ : ZMod M, fourierVar M w ν ξ = (M : ℝ) * ((∑ s : σ, w s * collProb (ν s)) - collProb (margDist w ν)) ∧
      (1 / (4 * (M : ℝ))) * ∑ ξ : ZMod M, fourierVar M w ν ξ ≤ mutualInfo w ν ∧
      (∀ Ω : Finset (ZMod M), (1 / (4 * (M : ℝ))) * ∑ ξ ∈ Ω, fourierVar M w ν ξ ≤ mutualInfo w ν)) := by
  refine ⟨?_, ?_, fun k hk μ κ hμ hκ hv => shannonEnt_probConv_three_adic_carry_floor hk hμ hκ hv, ?_, ?_⟩
  · intro α _ μ ν hμ hν habs
    rcases hellinger_pinsker_kl hμ hν habs with ⟨h1, h2, _, h3⟩
    exact ⟨h1, h2, h3⟩
  · intro M _ μ κ hμ hκ
    have h1 := (shannonEnt_probConv_sub_eq_kl hμ hκ).1
    rcases shannonEnt_probConv_rigidity_and_tv_floor hμ hκ with ⟨h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · intro σ _ k m hk w μ_k β hw hμ hvoid hβ
    have h1_eq : (1 : ℝ) = ∑ s : σ, w s * ∑ r : ZMod (3 ^ m), lowDigitLaw 3 k m (β s) r := by
      have hi : ∀ s : σ, w s * ∑ r : ZMod (3 ^ m), lowDigitLaw 3 k m (β s) r = w s := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · rw [(lowDigitLaw_isProbDist k m (hβ s hs)).2, mul_one]
      rw [Finset.sum_congr rfl (fun s _ => hi s), hw.2]
    have hsub_eq : (1 / 16 : ℝ) * (1 - ∑ s : σ, w s * ∑ r : ZMod (3 ^ m),
          lowDigitLaw 3 k m (β s) r * collProb (projMod3 k (carryKernel 3 k m (β s) r))) =
        ∑ s : σ, w s * ∑ r : ZMod (3 ^ m), lowDigitLaw 3 k m (β s) r *
          ((1 / 16 : ℝ) * (1 - collProb (projMod3 k (carryKernel 3 k m (β s) r)))) := by
      conv_lhs => arg 2; arg 1; rw [h1_eq]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (1 / 16 : ℝ) (w s), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl (fun r _ => by ring)
    intro E_coll1; dsimp only [E_coll1]
    rw [hsub_eq]; unfold deltaCarryEnt
    refine Finset.sum_le_sum (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (hw.1 s)
      exact mul_le_mul_of_nonneg_left
        (shannonEnt_probConv_three_adic_carry_floor hk hμ (carryKernel_isProbDist k m (hβ s hs) r) hvoid)
        ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r)
  · intro σ _ M _ w ν hw hν
    rcases fourierVar_parseval_and_soliton_antenna_bound hw hν with ⟨h0, _, _, hcoll, hmi, hΩ⟩
    exact ⟨h0, hcoll, hmi, hΩ⟩


/-!
## Section 5: Unified Wave 40 Grand Master Capstone
-/

/-- **Wall-1 Wave 40 Grand Master Capstone (`[NO3A + NP3A + NQ3A + NR3A + NS3A]`)**:
Unifies all four Wave 40 flagship pure-theory theorems (exact Stage-`647` tail-sum conservation,
discrete concavity & Universal Log-Thermometer `1 / (2 log 2)`, geometric-MaxEnt `O(log m)` ceiling
& Forced Carry-Takeover, **Formal Barrier `#69`** dyadic dissipation conservation & sublinear
dissipation ceiling, and the **FIRST unconditional all-`k` zero-Fourier `3x + 1` Shannon carry floor
`(1/16)(1 - E[Coll_1]) ≤ Δ_carry`** + Fourier-Variance Soliton Antenna MI lower bound) into one
self-contained (`0` `Collatz/` deps, `0` `ℂ`, `0` measure-theoretic imports, `0` tables) statement. -/
theorem wall_one_wave40_tail_sum_conservation_carry_takeover_barrier_69_and_shannon_floor_master :
    -- (1) Exact Stage-647 tail-sum conservation & S-side conditional MI identity:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) (F : ℕ → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      F k = shannonDeficit q k μ_k →
      F m = shannonDeficit q m (margDist w (fun s => lowDigitLaw q k m (β s))) →
      F (k + m) = shannonDeficit q (k + m) (margDist w (fun s => affineSplitLaw q k m μ_k (β s))) →
      let I_cond := mutualInfo w (fun s => affineSplitLaw q k m μ_k (β s)) -
        mutualInfo w (fun s => lowDigitLaw q k m (β s))
      I_cond = postCondEnt w (fun s => lowDigitLaw q k m (β s)) -
        postCondEnt w (fun s => affineSplitLaw q k m μ_k (β s)) ∧
      ∑ j ∈ Finset.Icc (k + 1) (k + m), deficitInc F j = F m - I_cond - deltaCarryEnt q k m w μ_k β) ∧
    -- (2) Universal Log-Thermometer 1/(2 log 2) critical line & sub-1/2 finite-KL criterion:
    (∀ (c : ℝ), 0 < c → ∀ (m : ℕ), 1 ≤ m →
      let F_log : ℕ → ℝ := fun L => c * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ)
      1 / (2 * Real.log 2) ≤ logThermometer F_log m ∧
      logThermometer F_log m ≤ 1 / (2 * Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) ∧
    (∀ (F : ℕ → ℝ), F 0 = 0 →
      (∀ j, 1 ≤ j → 0 < deficitInc F j) →
      (∀ j, 1 ≤ j → deficitInc F (j + 1) ≤ deficitInc F j) →
      ∀ (θ : ℝ) (K0 : ℕ), 0 ≤ θ → θ < 1 / 2 →
        (∀ k : ℕ, K0 ≤ k → logThermometer F (2 ^ k) ≤ θ) →
        ∀ J : ℕ, F (2 ^ J) ≤ F (2 ^ K0) + (F (2 ^ (K0 + 1)) - F (2 ^ K0)) / (1 - 2 * θ)) ∧
    -- (3) Universal geometric-MaxEnt ceiling & pure carry-convolution dimension-1 sufficiency:
    (∀ (S : Finset ℕ) (w : ℕ → ℝ) (B : ℝ),
      (∀ n ∈ S, 0 ≤ w n) → ∑ n ∈ S, w n = 1 →
      0 < B → ∑ n ∈ S, w n * (n : ℝ) ≤ B →
      shannonEntOn S w ≤ Real.log (1 + B) + 1) ∧
    (∀ (F Δ : ℕ → ℝ),
      (∀ j, 0 < F (2 ^ j)) → (∀ j, 0 ≤ Δ j ∧ Δ j ≤ F (2 ^ j)) →
      (∀ j, F (2 ^ (j + 1)) ≤ 2 * F (2 ^ j) - Δ j) →
      (∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, Δ j / F (2 ^ j)) →
      ∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε) ∧
    -- (4) FORMAL BARRIER #69 (exact dyadic conservation & logarithmic-dissipation sub-1 ceiling):
    (∀ (F D : ℕ → ℝ), (∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) →
      ∀ J : ℕ, F (2 ^ J) / (2 ^ J : ℝ) + ∑ j ∈ Finset.range J, D j / (2 ^ (j + 1) : ℝ) = F 1) ∧
    (∀ (F D : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B → A + B < F 1 →
      (∀ j : ℕ, F (2 ^ (j + 1)) = 2 * F (2 ^ j) - D j) →
      (∀ j : ℕ, D j ≤ A * (j : ℝ) + B) →
      0 < F 1 - (A + B) ∧ ∀ J : ℕ, F 1 - (A + B) ≤ F (2 ^ J) / (2 ^ J : ℝ)) ∧
    -- (5) Unconditional all-k zero-Fourier 3x+1 Shannon carry floor & Soliton Antenna MI bound:
    (∀ {σ : Type*} [Fintype σ] (k m : ℕ), 1 ≤ k →
      ∀ (w : σ → ℝ) (μ_k : ZMod (3 ^ k) → ℝ) (β : σ → ZMod (3 ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ_k x = 0) →
      (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      (1 / 16 : ℝ) * (1 - ∑ s : σ, w s * ∑ r : ZMod (3 ^ m),
        lowDigitLaw 3 k m (β s) r * collProb (projMod3 k (carryKernel 3 k m (β s) r))) ≤
        deltaCarryEnt 3 k m w μ_k β) ∧
    (∀ {σ : Type*} [Fintype σ] (M : ℕ) [NeZero M] (w : σ → ℝ) (ν : σ → ZMod M → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (ν s)) →
      ∑ ξ : ZMod M, fourierVar M w ν ξ = (M : ℝ) * ((∑ s : σ, w s * collProb (ν s)) - collProb (margDist w ν)) ∧
      (1 / (4 * (M : ℝ))) * ∑ ξ : ZMod M, fourierVar M w ν ξ ≤ mutualInfo w ν) := by
  rcases wall_one_exact_stage647_tail_sum_conservation_discrete_concavity_and_log_thermometer.{0, 0, _} with
    ⟨_, _, h1c, _, h1e, h1f⟩
  rcases wall_one_universal_maxent_logarithmic_ceiling_on_I_cond_and_forced_carry_takeover with
    ⟨h2a, _, _, _, h2e⟩
  rcases formal_barrier_69_exact_dyadic_dissipation_conservation_and_sublinear_dissipation_ceiling with
    ⟨h3a, _, _, h3d, _⟩
  rcases wall_one_exact_hellinger_pinsker_shannon_carry_floor_and_fourier_variance_antenna_bridge.{0, _, _} with
    ⟨_, _, _, h4d, h4e⟩
  refine ⟨?_, ?_, ?_, h2a, h2e, fun F D hrec => (h3a F D hrec).1, h3d, h4d, ?_⟩
  · intro σ _ q _ k m w μ_k β F hw hμ hβ hFk hFm hFkm
    rcases h1c q k m w μ_k β F hw hμ hβ hFk hFm hFkm with ⟨hS, _, _, htail⟩
    exact ⟨hS, htail⟩
  · intro c hc m hm
    rcases h1e c hc m hm with ⟨h1, h2, _, _⟩
    exact ⟨h1, h2⟩
  · intro F hF0 hpos hdec
    exact (h1f F hF0 hpos hdec).2.2
  · intro σ _ M _ w ν hw hν
    rcases h4e M w ν hw hν with ⟨_, hcoll, hmi, _⟩
    exact ⟨hcoll, hmi⟩

end WallOneTailSumConservationDiscreteConcavityScaleForgettingAndCarryTakeover

end
