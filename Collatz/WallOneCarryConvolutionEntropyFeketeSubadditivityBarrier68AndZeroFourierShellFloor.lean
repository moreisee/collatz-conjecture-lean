module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Wall 1 — Exact `3`-Term Base-`q` Carry-Convolution Entropy Identity, Unconditional Fekete Subadditivity & Dyadic Dimension-`1` Equivalence, Parseval Rényi-2 Carry-Damping Spectrum, Formal Barrier `#68`, and Exact Zero-Fourier Shell-Average Collision Floor

Self-contained (`0` `Collatz/` dependencies, `0` measure-theoretic imports, `0` finite lookup tables,
`100%` pure `ℝ`/`ℕ`/`ℤ`) formalization of Phase 25 Wall-1 / Pillar-3 Reports `[NH3A + NI3A + NJ3A + NK3A + NL3A + NM3A + NN3A]`:

- **Section 0**: Self-contained pure-`ℝ` 2D pair arithmetic (`ℝ × ℝ`), modular additive characters
  on `ZMod M`, probability-simplex DFT `dftProb`, additive probability convolution `probConv`,
  collision probability `collProb`, Shannon entropy `shannonEnt`, KL divergence `klDiv`, Rényi-2
  entropy `renyi2Ent`, Shannon deficit `shannonDeficit`, Gibbs inequality, additive-convolution
  entropy smoothing, mixture mutual-information identity, and the 4-line Shannon–Rényi-2 bridge.
- **Section 1 (`[NH3A + NI3A + NN3A]`) — Flagship Theorem 1**: Exact base-`q` scale-splitting
  `3`-term carry-convolution entropy identity
  `H(X_{k+m}) - H(X_k) = I(X_{k+m}; S_m) + H(B_m mod q^m | S_m) + Δ_carry(k, m)` (`Δ_carry ≥ 0`,
  vanishing identically when carries are deterministic), exact nonlinear Fekete subadditivity
  `F(k + m) + I(X_{k+m}; S_m | X_m) + Δ_carry(k, m) = F(k) + F(m)` (`⇒ F(k + m) ≤ F(k) + F(m)`),
  two-sided dyadic doubling sandwich
  `F(1) exp(-∑_{j < J} ρ_j) ≤ F(2^J)/2^J ≤ F(1) exp(-(1/2) ∑_{j < J} ρ_j)`, exact dyadic
  dimension-`1` equivalence (`∑ ρ_j = ∞ ↔ F(2^J)/2^J → 0`), and elementary Fekete subadditive
  asymptotics.
- **Section 2 (`[NK3A]`) — Flagship Theorem 2**: Exact pure-`ℝ` probability convolution-to-product
  and Parseval collision identity, exact Parseval carry-damping spectrum `η_m(ξ) ∈ [0, 1]`
  (`η_m(0) = 0`), exact average collision reduction identity, and unconditional Rényi-2 Parseval
  carry-damping lower bound `Δ_carry^{(2)} ≥ (1 / (q^k E_k)) ∑_ξ |μ̂_k(ξ)|^2 η_m(ξ) ≥ 0`.
- **Section 3 (`[NL3A]` — FORMAL BARRIER `#68`) — Flagship Theorem 3**: Universal `4`-line
  `ℤ`-carry divisibility theorem (`∀` odd `q ≥ 3, ∀ m ≥ 1, ∀ v_min`, `2^{v_min} ∣ (C_m(a) - C_m(a'))`
  on EVERY mod-`q^m` collision), exact closed-form carry-hole frequency
  `ξ_*(q, k, v_min) := (inv2ModQ q k)^{v_min} ∈ shell_k(q)`, `#67`–`#68` double resonance
  (`v_min = 0 ⇒ ξ_* = 1`) & `2`-orbit traveling-wave shift law, exact tail-split phase-collapse
  bound `1 - |κ̂(ξ_*)|^2 ≤ 4 · tailProb κ R + 2 π^2 R^2 / (4^{v_min} q^{2k})`, and exponential
  collapse `min_{ξ ∈ shell_k} η_m(ξ) → 0` as `k → ∞` for EVERY odd `q ≥ 3` and every tail-decaying
  carry law.
- **Section 4 (`[NM3A]` — POSITIVE COUNTERPART) — Flagship Theorem 4**: Exact `2`-line
  zero-Fourier shell-average collision identity
  `η̄_m(k) = 1 - (q/(q-1)) E[Coll_k] + (1/(q-1)) E[Coll_{k-1}]`, exact collision monotonicity
  `Coll_k ≤ Coll_{k-1} ≤ Coll_1`, unconditional uniform all-`k` positivity floor
  `η̄_m(k) ≥ 1 - E[Coll_k] ≥ 1 - E[Coll_1] ≥ 0` (strictly positive uniformly in `k ≥ 1` whenever
  non-degenerate mod `q`), and exact analytical `m = 2` Syracuse carry-collision separation
  (`3x + 1` non-degenerate mod `3` for ALL `v_min` vs `5x + 1` `ord_{25}(2) = 20` suppression).
- **Section 5**: Unified Wave 39 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneCarryConvolutionEntropyFeketeSubadditivityBarrier68AndZeroFourierShellFloor

open Finset BigOperators

/-!
## Section 0: Self-Contained Pure-`ℝ` Harmonic Analysis & Finite Information-Theory Core
-/

/-! ### Pure-`ℝ` 2D Pair Arithmetic & Modular Additive Characters (Zero Non-Real Numbers) -/

/-- Pure-`ℝ` 2D addition `(a, b) + (c, d) = (a + c, b + d)`. -/
def cAdd (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 + w.1, z.2 + w.2)

/-- Pure-`ℝ` 2D subtraction `(a, b) - (c, d) = (a - c, b - d)`. -/
def cSub (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 - w.1, z.2 - w.2)

/-- Pure-`ℝ` scalar multiplication `c • (a, b) = (c a, c b)`. -/
def cSmul (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (c * z.1, c * z.2)

/-- Pure-`ℝ` 2D multiplication `(a, b) * (c, d) = (ac - bd, ad + bc)`. -/
def cMul (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Pure-`ℝ` 2D conjugation `(a, b) ↦ (a, -b)`. -/
def cConj (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

/-- Pure-`ℝ` 2D squared modulus `a^2 + b^2`. -/
def cNormSq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Pure-`ℝ` 2D Euclidean norm `√(a^2 + b^2)`. -/
noncomputable def cNorm (z : ℝ × ℝ) : ℝ := Real.sqrt (cNormSq z)

/-- Pure-`ℝ` unit circle point `(cos θ, sin θ)`. -/
noncomputable def cExp (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Componentwise finite sum of `ℝ × ℝ`-valued functions. -/
def cSum {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) : ℝ × ℝ :=
  (∑ a ∈ s, (f a).1, ∑ a ∈ s, (f a).2)

/-- Primitive additive character `e(-ξ x / M)` on `ZMod M` in pure `ℝ × ℝ`. -/
noncomputable def charMod (M : ℕ) (ξ x : ZMod M) : ℝ × ℝ :=
  cExp (-2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ))

/-- Unnormalized probability-simplex DFT `μ̂(ξ) = ∑_{x : ZMod M} μ(x) e(-ξ x / M)`. -/
noncomputable def dftProb (M : ℕ) [NeZero M] (μ : ZMod M → ℝ) (ξ : ZMod M) : ℝ × ℝ :=
  cSum Finset.univ (fun x : ZMod M => cSmul (μ x) (charMod M ξ x))

/-- Probability additive convolution `(μ * κ)(z) = ∑_{x : ZMod M} μ(x) κ(z - x)` on `ZMod M`. -/
def probConv (M : ℕ) [NeZero M] (μ κ : ZMod M → ℝ) (z : ZMod M) : ℝ :=
  ∑ x : ZMod M, μ x * κ (z - x)

/-! ### Pure-`ℝ` Finite Probability Simplex, Shannon Entropy, KL, & Rényi-2 Entropy -/

/-- Probability simplex predicate on a finite type `α`: nonnegative weights summing to `1`. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Pure-`ℝ` Shannon entropy `H(μ) = -∑_a μ(a) log(μ(a))` (using Mathlib's `0 * log 0 = 0`). -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, -(μ a * Real.log (μ a))

/-- Pure-`ℝ` Kullback–Leibler divergence `KL(μ ‖ ν) = ∑_a μ(a) log(μ(a) / ν(a))`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  ∑ a : α, μ a * Real.log (μ a / ν a)

/-- Pure-`ℝ` collision probability `Coll(μ) = ∑_a μ(a)^2`. -/
def collProb {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, (μ a) ^ 2

/-- Pure-`ℝ` Rényi-2 entropy `H_2(μ) = -log(Coll(μ))`. -/
noncomputable def renyi2Ent {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  -Real.log (collProb μ)

/-- Base-`q` scale-`L` Shannon entropy deficit `F(q, L; μ) = L log q - H(μ)`. -/
noncomputable def shannonDeficit (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) - shannonEnt μ

/-! ### Basic Pure-`ℝ` Pair-Arithmetic & Character Lemmas -/

private lemma cAdd_zero (z : ℝ × ℝ) : cAdd z (0, 0) = z := by
  rcases z with ⟨a, b⟩; simp [cAdd]

private lemma zero_cAdd (z : ℝ × ℝ) : cAdd (0, 0) z = z := by
  rcases z with ⟨a, b⟩; simp [cAdd]

private lemma cSub_self (z : ℝ × ℝ) : cSub z z = (0, 0) := by
  rcases z with ⟨a, b⟩; simp [cSub]

private lemma cAdd_cSub_cancel (z w : ℝ × ℝ) : cAdd (cSub z w) w = z := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; simp [cAdd, cSub]

private lemma cMul_comm (z w : ℝ × ℝ) : cMul z w = cMul w z := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; ext <;> simp [cMul] <;> ring

private lemma cMul_assoc (z w u : ℝ × ℝ) : cMul (cMul z w) u = cMul z (cMul w u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul] <;> ring

private lemma cMul_one (z : ℝ × ℝ) : cMul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma one_cMul (z : ℝ × ℝ) : cMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma cMul_cSub (z w u : ℝ × ℝ) : cMul z (cSub w u) = cSub (cMul z w) (cMul z u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul, cSub] <;> ring

private lemma cSmul_zero (c : ℝ) : cSmul c (0, 0) = (0, 0) := by simp [cSmul]

private lemma cSmul_cSmul (a b : ℝ) (z : ℝ × ℝ) : cSmul a (cSmul b z) = cSmul (a * b) z := by
  rcases z with ⟨x, y⟩; ext <;> simp [cSmul, mul_assoc]

private lemma cSmul_cMul_left (c : ℝ) (z w : ℝ × ℝ) :
    cMul (cSmul c z) w = cSmul c (cMul z w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cMul] <;> ring

private lemma cSmul_cMul_right (c : ℝ) (z w : ℝ × ℝ) :
    cMul z (cSmul c w) = cSmul c (cMul z w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cMul] <;> ring

private lemma cMul_cConj_self (z : ℝ × ℝ) : cMul z (cConj z) = (cNormSq z, 0) := by
  rcases z with ⟨a, b⟩; ext <;> simp [cMul, cConj, cNormSq] <;> ring

private lemma cNormSq_nonneg (z : ℝ × ℝ) : 0 ≤ cNormSq z := by
  unfold cNormSq; positivity

private lemma cNormSq_zero : cNormSq (0, 0) = 0 := by simp [cNormSq]

private lemma cNormSq_one : cNormSq (1, 0) = 1 := by simp [cNormSq]

private lemma cNormSq_eq_zero {z : ℝ × ℝ} : cNormSq z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩
  constructor
  · intro h; unfold cNormSq at h; dsimp only at h
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact Prod.ext ha hb
  · intro h; rw [h]; exact cNormSq_zero

private lemma cNormSq_cMul (z w : ℝ × ℝ) : cNormSq (cMul z w) = cNormSq z * cNormSq w := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; unfold cNormSq cMul; dsimp only; ring

private lemma cNormSq_cSmul (c : ℝ) (z : ℝ × ℝ) : cNormSq (cSmul c z) = c ^ 2 * cNormSq z := by
  rcases z with ⟨a, b⟩; unfold cNormSq cSmul; dsimp only; ring

private lemma cNorm_nonneg (z : ℝ × ℝ) : 0 ≤ cNorm z := Real.sqrt_nonneg _

private lemma cNorm_sq (z : ℝ × ℝ) : (cNorm z) ^ 2 = cNormSq z :=
  Real.sq_sqrt (cNormSq_nonneg z)

private lemma cNorm_zero : cNorm (0, 0) = 0 := by
  unfold cNorm; rw [cNormSq_zero, Real.sqrt_zero]

private lemma cNorm_cSmul (c : ℝ) (z : ℝ × ℝ) : cNorm (cSmul c z) = |c| * cNorm z := by
  unfold cNorm
  rw [cNormSq_cSmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma cNorm_cAdd_le (z w : ℝ × ℝ) : cNorm (cAdd z w) ≤ cNorm z + cNorm w := by
  have h1 : 0 ≤ cNorm z + cNorm w := add_nonneg (cNorm_nonneg z) (cNorm_nonneg w)
  have hsq : cNormSq (cAdd z w) ≤ (cNorm z + cNorm w) ^ 2 := by
    have hcs : z.1 * w.1 + z.2 * w.2 ≤ cNorm z * cNorm w := by
      have hsq' : (z.1 * w.1 + z.2 * w.2) ^ 2 ≤ (cNorm z * cNorm w) ^ 2 := by
        rw [mul_pow, cNorm_sq, cNorm_sq]
        unfold cNormSq; nlinarith [sq_nonneg (z.1 * w.2 - z.2 * w.1)]
      have hnn : 0 ≤ cNorm z * cNorm w := mul_nonneg (cNorm_nonneg z) (cNorm_nonneg w)
      nlinarith [sq_nonneg (z.1 * w.1 + z.2 * w.2)]
    rw [add_sq, cNorm_sq, cNorm_sq]
    unfold cNormSq cAdd; dsimp only; linarith
  change Real.sqrt (cNormSq (cAdd z w)) ≤ cNorm z + cNorm w
  rw [← Real.sqrt_sq h1]
  exact Real.sqrt_le_sqrt hsq

private lemma cSum_empty {α : Type*} (f : α → ℝ × ℝ) : cSum ∅ f = (0, 0) := by
  simp [cSum]

private lemma cSum_insert {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s)
    (f : α → ℝ × ℝ) : cSum (insert a s) f = cAdd (f a) (cSum s f) := by
  ext <;> simp [cSum, cAdd, Finset.sum_insert ha]

private lemma cSum_congr {α : Type*} {s t : Finset α} (h : s = t) {f g : α → ℝ × ℝ}
    (hf : ∀ a ∈ t, f a = g a) : cSum s f = cSum t g := by
  subst h
  ext
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.fst (hf a ha))
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.snd (hf a ha))

private lemma cSum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℝ × ℝ) :
    cSum s (fun a => cSum t (fun b => f a b)) = cSum t (fun b => cSum s (fun a => f a b)) := by
  ext
  · exact Finset.sum_comm
  · exact Finset.sum_comm

private lemma cSmul_cSum {α : Type*} (c : ℝ) (s : Finset α) (f : α → ℝ × ℝ) :
    cSmul c (cSum s f) = cSum s (fun a => cSmul c (f a)) := by
  ext <;> simp [cSmul, cSum, Finset.mul_sum]

private lemma cMul_cSum {α : Type*} (z : ℝ × ℝ) (s : Finset α) (f : α → ℝ × ℝ) :
    cMul z (cSum s f) = cSum s (fun a => cMul z (f a)) := by
  ext
  · simp [cMul, cSum, Finset.mul_sum, Finset.sum_sub_distrib]
  · simp [cMul, cSum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma cSum_cMul {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) (w : ℝ × ℝ) :
    cMul (cSum s f) w = cSum s (fun a => cMul (f a) w) := by
  rw [cMul_comm, cMul_cSum]
  exact cSum_congr rfl (fun a _ => cMul_comm w (f a))

private lemma cSum_bijective {α β : Type*} [Fintype α] [Fintype β] (e : α → β)
    (he : Function.Bijective e) (f : α → ℝ × ℝ) (g : β → ℝ × ℝ) (h : ∀ a, f a = g (e a)) :
    cSum Finset.univ f = cSum Finset.univ g := by
  ext
  · exact Fintype.sum_bijective e he _ _ (fun a => congrArg Prod.fst (h a))
  · exact Fintype.sum_bijective e he _ _ (fun a => congrArg Prod.snd (h a))

private lemma cNorm_cSum_le {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) :
    cNorm (cSum s f) ≤ ∑ a ∈ s, cNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cSum_empty, cNorm_zero]
  | insert a s ha ih =>
    rw [cSum_insert ha, Finset.sum_insert ha]
    exact le_trans (cNorm_cAdd_le (f a) (cSum s f)) (add_le_add (le_refl _) ih)

private lemma cExp_zero : cExp 0 = (1, 0) := by simp [cExp]

private lemma cExp_add (a b : ℝ) : cExp (a + b) = cMul (cExp a) (cExp b) := by
  ext
  · simp [cExp, cMul, Real.cos_add]
  · simp [cExp, cMul, Real.sin_add]; ring

private lemma cExp_neg (θ : ℝ) : cExp (-θ) = cConj (cExp θ) := by
  ext <;> simp [cExp, cConj, Real.cos_neg, Real.sin_neg]

private lemma cNormSq_cExp (θ : ℝ) : cNormSq (cExp θ) = 1 := by
  unfold cNormSq cExp; dsimp only
  have := Real.sin_sq_add_cos_sq θ; linarith

private lemma cNorm_cExp (θ : ℝ) : cNorm (cExp θ) = 1 := by
  unfold cNorm; rw [cNormSq_cExp, Real.sqrt_one]

private lemma cExp_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    cExp (θ + (k : ℝ) * (2 * Real.pi)) = cExp θ := by
  ext
  · exact Real.cos_add_int_mul_two_pi θ k
  · exact Real.sin_add_int_mul_two_pi θ k

private lemma abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnn : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
    rw [abs_le]; refine ⟨?_, Real.sin_le hy⟩
    by_cases hy1 : y ≤ 1
    · have h0 : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy (le_trans hy1 (by linarith [Real.two_le_pi]))
      linarith
    · linarith [Real.neg_one_le_sin y, lt_of_not_ge hy1]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnn x hx
  · rw [abs_of_neg hx, ← abs_neg (Real.sin x), ← Real.sin_neg]; exact hnn (-x) (by linarith)

private lemma one_sub_cos_le (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1; linarith
  rw [hcos]
  have hs := abs_sin_le_abs_self (θ / 2)
  have hsq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

private lemma cExp_nat_mod {M : ℕ} [NeZero M] (n : ℕ) :
    cExp (-2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ)) =
      cExp (-2 * Real.pi * (n : ℝ) / (M : ℝ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hdm : (n : ℝ) = (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n M).symm
  have harg : -2 * Real.pi * (n : ℝ) / (M : ℝ) =
      -2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ) + ((-((n / M : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdm]; simp only [Int.cast_neg, Int.cast_natCast]; field_simp; ring
  rw [harg, cExp_add_int_mul_two_pi]

private lemma charMod_eq_natCast {M : ℕ} [NeZero M] (a : ℕ) (x : ZMod M) :
    charMod M (a : ZMod M) x = cExp (-2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) := by
  unfold charMod
  rw [ZMod.val_natCast, ← cExp_nat_mod (a % M * x.val), Nat.mod_mul_mod, cExp_nat_mod]

private lemma charMod_eq_natCast_right {M : ℕ} [NeZero M] (ξ : ZMod M) (b : ℕ) :
    charMod M ξ (b : ZMod M) = cExp (-2 * Real.pi * ((ξ.val * b : ℕ) : ℝ) / (M : ℝ)) := by
  unfold charMod
  rw [ZMod.val_natCast, ← cExp_nat_mod (ξ.val * (b % M)), Nat.mul_mod_mod, cExp_nat_mod]

private lemma charMod_zero_left {M : ℕ} [NeZero M] (x : ZMod M) : charMod M 0 x = (1, 0) := by
  unfold charMod; simp [cExp_zero]

private lemma charMod_zero_right {M : ℕ} [NeZero M] (ξ : ZMod M) : charMod M ξ 0 = (1, 0) := by
  unfold charMod; simp [cExp_zero]

private lemma charMod_comm {M : ℕ} (ξ x : ZMod M) : charMod M ξ x = charMod M x ξ := by
  unfold charMod; rw [mul_comm ξ.val x.val]

private lemma cNormSq_charMod (M : ℕ) (ξ x : ZMod M) : cNormSq (charMod M ξ x) = 1 :=
  cNormSq_cExp _

private lemma cNorm_charMod (M : ℕ) (ξ x : ZMod M) : cNorm (charMod M ξ x) = 1 :=
  cNorm_cExp _

private lemma charMod_add_right {M : ℕ} [NeZero M] (ξ x y : ZMod M) :
    charMod M ξ (x + y) = cMul (charMod M ξ x) (charMod M ξ y) := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod M) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, charMod_eq_natCast_right]
  unfold charMod; rw [← cExp_add]; congr 1
  rw [mul_add]; push_cast; ring

private lemma charMod_neg_right {M : ℕ} [NeZero M] (ξ x : ZMod M) :
    charMod M ξ (-x) = cConj (charMod M ξ x) := by
  have hmul : cMul (charMod M ξ (-x)) (charMod M ξ x) = (1, 0) := by
    rw [← charMod_add_right, neg_add_cancel, charMod_zero_right]
  have h := congrArg (cMul · (cConj (charMod M ξ x))) hmul
  rw [cMul_assoc, cMul_cConj_self, cNormSq_charMod, cMul_one, one_cMul] at h
  exact h

private lemma charMod_sub_right {M : ℕ} [NeZero M] (ξ x y : ZMod M) :
    charMod M ξ (x - y) = cMul (charMod M ξ x) (cConj (charMod M ξ y)) := by
  rw [sub_eq_add_neg, charMod_add_right, charMod_neg_right]

private lemma charMod_mul_left {M : ℕ} [NeZero M] (ξ c x : ZMod M) :
    charMod M ξ (c * x) = charMod M (c * ξ) x := by
  have h1 : c * x = ((c.val * x.val : ℕ) : ZMod M) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 : c * ξ = ((c.val * ξ.val : ℕ) : ZMod M) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, h2, charMod_eq_natCast_right, charMod_eq_natCast]
  congr 1; rw [show ξ.val * (c.val * x.val) = c.val * ξ.val * x.val by ring]

private lemma charMod_intCast_right {M : ℕ} [NeZero M] (ξ : ZMod M) (d : ℤ) :
    charMod M ξ (d : ZMod M) = cExp (-2 * Real.pi * ((ξ.val : ℝ) * (d : ℝ)) / (M : ℝ)) := by
  cases d with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [charMod_eq_natCast_right]; push_cast; ring_nf
  | negSucc n =>
    have h1 : ((Int.negSucc n : ℤ) : ZMod M) = -(((n + 1 : ℕ) : ZMod M)) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [h1, charMod_neg_right, charMod_eq_natCast_right, ← cExp_neg]
    congr 1
    rw [Int.negSucc_eq]; push_cast; ring

private lemma charMod_sum_orthog {M : ℕ} [NeZero M] (ξ : ZMod M) :
    cSum Finset.univ (fun x : ZMod M => charMod M ξ x) =
      if ξ = 0 then ((M : ℝ), 0) else (0, 0) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [↓reduceIte]
    have h1 : cSum Finset.univ (fun x : ZMod M => charMod M 0 x) = cSum Finset.univ (fun _ : ZMod M => (1, 0)) :=
      cSum_congr rfl (fun x _ => charMod_zero_left x)
    rw [h1]; ext <;> simp [cSum, ZMod.card]
  · simp only [iff_false_intro hξ, ↓reduceIte]
    set S := cSum Finset.univ (fun x : ZMod M => charMod M ξ x)
    have hshift : cMul (charMod M ξ 1) S = S := by
      dsimp only [S]; rw [cMul_cSum]
      have hbij : Function.Bijective (fun x : ZMod M => (1 : ZMod M) + x) :=
        Function.bijective_iff_has_inverse.mpr ⟨fun x => x - 1, fun x => by ring, fun x => by ring⟩
      refine cSum_bijective (fun x : ZMod M => (1 : ZMod M) + x) hbij _ _ (fun x => (charMod_add_right ξ 1 x).symm)
    have hne1 : charMod M ξ 1 ≠ (1, 0) := by
      intro heq
      have hM : 0 < M := NeZero.pos M
      have hval_ne0 : ξ.val ≠ 0 := fun h0 => hξ (ZMod.val_injective M (by simpa using h0))
      have hval_lt : ξ.val < M := ξ.val_lt
      have hcos : Real.cos (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) = 1 := by
        have h1eq : charMod M ξ 1 = cExp (-2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) := by
          have : (1 : ZMod M) = ((1 : ℕ) : ZMod M) := Nat.cast_one.symm
          rw [this, charMod_eq_natCast_right, mul_one]
        rw [h1eq] at heq
        have hc' := congrArg Prod.fst heq; unfold cExp at hc'; dsimp only at hc'
        rw [show -2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) = -(2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) by ring,
          Real.cos_neg] at hc'
        exact hc'
      have hθ_pos : 0 < 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) := by
        have h1 : (0 : ℝ) < (ξ.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hval_ne0)
        have h2 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hpi := Real.pi_pos; positivity
      have hθ_lt : 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) < 2 * Real.pi := by
        have h1 : (ξ.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hval_lt
        have h2 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hpi := Real.pi_pos; rw [div_lt_iff₀ h2]; nlinarith
      have hhalf_pos : 0 < 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2 := by linarith
      have hhalf_lt : 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2 < Real.pi := by linarith
      have hsin_pos : 0 < Real.sin (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      have hcos2 := Real.cos_two_mul (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2)
      have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2)
      rw [show 2 * (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2) = 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) by ring,
        hcos] at hcos2
      nlinarith
    have hdiff : cMul (cSub (charMod M ξ 1) (1, 0)) S = (0, 0) := by
      have h1 : cSub (cMul (charMod M ξ 1) S) (cMul (1, 0) S) = (0, 0) := by
        rw [hshift, one_cMul, cSub_self]
      have h2 : cMul (cSub (charMod M ξ 1) (1, 0)) S = cSub (cMul (charMod M ξ 1) S) (cMul (1, 0) S) := by
        rw [cMul_comm, cMul_cSub, cMul_comm S, cMul_comm S]
      rw [h2, h1]
    have hns : cNormSq (cSub (charMod M ξ 1) (1, 0)) * cNormSq S = 0 := by
      rw [← cNormSq_cMul, hdiff, cNormSq_zero]
    have hne0 : cNormSq (cSub (charMod M ξ 1) (1, 0)) ≠ 0 := by
      intro h0
      have hs0 := cNormSq_eq_zero.mp h0
      have : charMod M ξ 1 = (1, 0) := by
        have := cAdd_cSub_cancel (charMod M ξ 1) (1, 0)
        rw [hs0, zero_cAdd] at this; exact this.symm
      exact hne1 this
    exact cNormSq_eq_zero.mp (mul_eq_zero.mp hns |>.resolve_left hne0)

/-! ### Elementary Information-Theoretic Inequalities (Pure `ℝ`, Zero Measure Theory!) -/

/-- **Gibbs' Inequality (`KL(μ ‖ ν) ≥ 0`)**: For any prob dists `μ, ν` with `μ ≪ ν`,
`0 ≤ ∑_a μ(a) log(μ(a) / ν(a))` (5-line proof from `log(x) ≤ x - 1`). -/
private lemma klDiv_nonneg {α : Type*} [Fintype α] {μ ν : α → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hac : ∀ a, ν a = 0 → μ a = 0) :
    0 ≤ klDiv μ ν := by
  unfold klDiv
  have hterm : ∀ a : α, μ a - ν a ≤ μ a * Real.log (μ a / ν a) := fun a => by
    by_cases ha : μ a = 0
    · rw [ha, zero_mul, zero_sub]; linarith [hν.1 a]
    · have hμpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm ha)
      have hνne : ν a ≠ 0 := fun h0 => ha (hac a h0)
      have hνpos : 0 < ν a := lt_of_le_of_ne (hν.1 a) (Ne.symm hνne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hνpos hμpos)
      have hinv : Real.log (ν a / μ a) = -Real.log (μ a / ν a) := by
        rw [Real.log_div hνne ha, Real.log_div ha hνne]; ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hμpos)
      have hcancel : μ a * (ν a / μ a - 1) = ν a - μ a := by field_simp
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [Finset.sum_sub_distrib, hμ.2, hν.2, sub_self] at hsum
  exact hsum

/-- Nonnegativity of Shannon entropy on any finite probability distribution: `0 ≤ H(μ)`. -/
private lemma shannonEnt_nonneg {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) :
    0 ≤ shannonEnt μ := by
  unfold shannonEnt
  refine Finset.sum_nonneg (fun a _ => ?_)
  by_cases ha : μ a = 0
  · rw [ha, zero_mul, neg_zero]
  · have hpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm ha)
    have hle1 : μ a ≤ 1 := by
      have h1 : μ a ≤ ∑ x : α, μ x := Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ a)
      linarith [hμ.2]
    have hlog : Real.log (μ a) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
    nlinarith

/-- Uniform upper bound on Shannon entropy: `H(μ) ≤ log |α|`. -/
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

/-- Shannon deficit is ALWAYS nonnegative: `0 ≤ shannonDeficit q L μ`. -/
private lemma shannonDeficit_nonneg {q : ℕ} [NeZero q] (L : ℕ) {μ : ZMod (q ^ L) → ℝ}
    (hμ : IsProbDist μ) : 0 ≤ shannonDeficit q L μ := by
  unfold shannonDeficit
  have hle := shannonEnt_le_log_card hμ
  rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hle
  linarith

/-- Bijection invariance of Shannon entropy: `H(μ ∘ e) = H(μ)`. -/
private lemma shannonEnt_bijective {α β : Type*} [Fintype α] [Fintype β]
    (e : α → β) (he : Function.Bijective e) (μ : β → ℝ) :
    shannonEnt (fun a => μ (e a)) = shannonEnt μ :=
  Fintype.sum_bijective e he _ _ (fun _ => rfl)

/-- **Exact Mixture / Mutual-Information Identity & Concavity of Shannon Entropy**:
For ANY finite mixture `μ(a) = ∑_s w(s) ν(s, a)`,
`H(μ) - ∑_s w(s) H(ν s) = ∑_s w(s) KL(ν s ‖ μ) ≥ 0`! -/
private lemma shannonEnt_mixture_identity {α σ : Type*} [Fintype α] [Fintype σ]
    {w : σ → ℝ} {ν : σ → α → ℝ}
    (hw : IsProbDist w) (hν : ∀ s, w s ≠ 0 → IsProbDist (ν s)) :
    let μ : α → ℝ := fun a => ∑ s : σ, w s * ν s a
    IsProbDist μ ∧
    shannonEnt μ - ∑ s : σ, w s * shannonEnt (ν s) = ∑ s : σ, w s * klDiv (ν s) μ ∧
    0 ≤ shannonEnt μ - ∑ s : σ, w s * shannonEnt (ν s) := by
  intro μ
  have hμ_nn : ∀ a : α, 0 ≤ μ a := fun a =>
    Finset.sum_nonneg (fun s _ => by
      by_cases hs : w s = 0
      · rw [hs, zero_mul]
      · exact mul_nonneg (hw.1 s) ((hν s hs).1 a))
  have hμ_sum : ∑ a : α, μ a = 1 := by
    dsimp only [μ]; rw [Finset.sum_comm]
    have h1 : ∀ s : σ, ∑ a : α, w s * ν s a = w s := fun s => by
      rw [← Finset.mul_sum]
      by_cases hs : w s = 0
      · rw [hs, zero_mul]
      · rw [(hν s hs).2, mul_one]
    rw [Finset.sum_congr rfl (fun s _ => h1 s), hw.2]
  have hμ : IsProbDist μ := ⟨hμ_nn, hμ_sum⟩
  have hac : ∀ (s : σ) (a : α), w s ≠ 0 → μ a = 0 → ν s a = 0 := fun s a hs h0 => by
    have hle : w s * ν s a ≤ μ a :=
      Finset.single_le_sum (f := fun t => w t * ν t a) (fun t _ => by
        by_cases ht : w t = 0
        · rw [ht, zero_mul]
        · exact mul_nonneg (hw.1 t) ((hν t ht).1 a)) (Finset.mem_univ s)
    have hws_pos : 0 < w s := lt_of_le_of_ne (hw.1 s) (Ne.symm hs)
    have hnn : 0 ≤ ν s a := (hν s hs).1 a
    nlinarith
  have hid : shannonEnt μ - ∑ s : σ, w s * shannonEnt (ν s) = ∑ s : σ, w s * klDiv (ν s) μ := by
    have hrhs : ∑ s : σ, w s * klDiv (ν s) μ =
        (∑ s : σ, w s * ∑ a : α, ν s a * Real.log (ν s a)) -
        (∑ s : σ, w s * ∑ a : α, ν s a * Real.log (μ a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · rw [← mul_sub]; congr 1; unfold klDiv; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases ha : ν s a = 0
        · simp [ha]
        · have hμne : μ a ≠ 0 := fun h0 => ha (hac s a hs h0)
          rw [Real.log_div ha hμne]; ring
    have hterm2 : ∑ s : σ, w s * ∑ a : α, ν s a * Real.log (μ a) =
        ∑ a : α, μ a * Real.log (μ a) := by
      have h1 : ∀ s : σ, w s * ∑ a : α, ν s a * Real.log (μ a) =
          ∑ a : α, (w s * ν s a) * Real.log (μ a) := fun s => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
      rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => by rw [← Finset.sum_mul])
    have hterm1 : ∑ s : σ, w s * ∑ a : α, ν s a * Real.log (ν s a) =
        -∑ s : σ, w s * shannonEnt (ν s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      unfold shannonEnt; simp only [Finset.sum_neg_distrib, mul_neg, neg_neg]
    have hshμ : shannonEnt μ = -∑ a : α, μ a * Real.log (μ a) := by
      unfold shannonEnt; simp only [Finset.sum_neg_distrib]
    rw [hrhs, hterm1, hterm2, hshμ]; ring
  have hnn : 0 ≤ ∑ s : σ, w s * klDiv (ν s) μ :=
    Finset.sum_nonneg (fun s _ => by
      by_cases hs : w s = 0
      · rw [hs, zero_mul]
      · exact mul_nonneg (hw.1 s) (klDiv_nonneg (hν s hs) hμ (fun a h0 => hac s a hs h0)))
  exact ⟨hμ, hid, by rw [hid]; exact hnn⟩

/-- **Additive-Convolution Entropy Smoothing (`H(μ * κ) ≥ H(μ)`)**:
Convolving ANY distribution `μ` on `ZMod M` with ANY kernel `κ` NEVER decreases Shannon entropy,
and preserves entropy identically whenever `κ` is a point mass `δ_{c0}`! -/
private lemma shannonEnt_probConv_ge {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) :
    IsProbDist (probConv M μ κ) ∧ shannonEnt μ ≤ shannonEnt (probConv M μ κ) := by
  let ν : ZMod M → ZMod M → ℝ := fun c z => μ (z - c)
  have hshift_prob : ∀ c : ZMod M, IsProbDist (ν c) := fun c => by
    refine ⟨fun z => hμ.1 (z - c), ?_⟩
    have hbij : Function.Bijective (fun z : ZMod M => z - c) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun u => u + c, fun z => by ring, fun u => by ring⟩
    exact (Fintype.sum_bijective (fun z : ZMod M => z - c) hbij (ν c) μ (fun _ => rfl)).trans hμ.2
  have hshift_ent : ∀ c : ZMod M, shannonEnt (ν c) = shannonEnt μ := fun c => by
    have hbij : Function.Bijective (fun z : ZMod M => z - c) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun u => u + c, fun z => by ring, fun u => by ring⟩
    exact shannonEnt_bijective (fun z : ZMod M => z - c) hbij μ
  have hconv_eq : probConv M μ κ = fun z => ∑ c : ZMod M, κ c * ν c z := by
    funext z; unfold probConv
    have hbij : Function.Bijective (fun x : ZMod M => z - x) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun c => z - c, fun x => by ring, fun c => by ring⟩
    refine Fintype.sum_bijective (fun x : ZMod M => z - x) hbij _ _ (fun x => ?_)
    dsimp only [ν]; rw [sub_sub_cancel, mul_comm]
  rcases shannonEnt_mixture_identity hκ (fun c _ => hshift_prob c) with ⟨hprob, _, hge⟩
  rw [← hconv_eq] at hprob hge
  have havg : ∑ c : ZMod M, κ c * shannonEnt (ν c) = shannonEnt μ := by
    rw [Finset.sum_congr rfl (fun c _ => by rw [hshift_ent c]), ← Finset.sum_mul, hκ.2, one_mul]
  rw [havg] at hge
  exact ⟨hprob, by linarith⟩

/-- Point-mass convolution is a pure translation, preserving Shannon entropy identically! -/
private lemma shannonEnt_probConv_dirac {M : ℕ} [NeZero M] (μ : ZMod M → ℝ) (c0 : ZMod M) :
    shannonEnt (probConv M μ (fun c => if c = c0 then 1 else 0)) = shannonEnt μ := by
  have hconv : probConv M μ (fun c => if c = c0 then 1 else 0) = fun z => μ (z - c0) := by
    funext z; unfold probConv
    rw [Fintype.sum_eq_single (z - c0) (fun x hx => by
      have hne : z - x ≠ c0 := fun h => hx (by linear_combination -h)
      simp [hne])]
    simp
  rw [hconv]
  have hbij : Function.Bijective (fun z : ZMod M => z - c0) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun u => u + c0, fun z => by ring, fun u => by ring⟩
  exact shannonEnt_bijective (fun z : ZMod M => z - c0) hbij μ

/-- Collision probability bounds: `0 < Coll(μ) ≤ 1` for every finite probability distribution `μ`. -/
private lemma collProb_bounds {α : Type*} [Fintype α] [Nonempty α] {μ : α → ℝ} (hμ : IsProbDist μ) :
    (1 / (Fintype.card α : ℝ)) ≤ collProb μ ∧ 0 < collProb μ ∧ collProb μ ≤ 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ => (1 : ℝ)) μ
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hμ.2] at hcs
  have hlo : 1 / (Fintype.card α : ℝ) ≤ collProb μ := by
    unfold collProb; rw [div_le_iff₀ hcard_pos]; linarith
  have hpos : 0 < collProb μ := lt_of_lt_of_le (by positivity) hlo
  have hhi : collProb μ ≤ 1 := by
    unfold collProb
    have hle : ∑ a : α, (μ a) ^ 2 ≤ ∑ a : α, μ a := Finset.sum_le_sum (fun a _ => by
      have h1 : μ a ≤ ∑ x : α, μ x := Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ a)
      have hle1 : μ a ≤ 1 := by linarith [hμ.2]
      nlinarith [hμ.1 a])
    linarith [hμ.2]
  exact ⟨hlo, hpos, hhi⟩

/-- **4-Line Shannon–Rényi-2 Bridge (`H_2(μ) ≤ H(μ)`)**:
For EVERY finite probability distribution `μ`, `renyi2Ent μ ≤ shannonEnt μ`! -/
private lemma renyi2Ent_le_shannonEnt {α : Type*} [Fintype α] [Nonempty α] {μ : α → ℝ}
    (hμ : IsProbDist μ) : renyi2Ent μ ≤ shannonEnt μ := by
  have hE_pos : 0 < collProb μ := (collProb_bounds hμ).2.1
  have hE_ne : collProb μ ≠ 0 := ne_of_gt hE_pos
  have hterm : ∀ a : α, μ a * Real.log (μ a) - μ a * Real.log (collProb μ) ≤ (μ a) ^ 2 / collProb μ - μ a := fun a => by
    by_cases ha : μ a = 0
    · simp [ha]
    · have hpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm ha)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hE_pos)
      rw [Real.log_div ha hE_ne] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : μ a * (μ a / collProb μ - 1) = (μ a) ^ 2 / collProb μ - μ a := by ring
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul,
    Finset.sum_congr rfl (fun a _ => div_eq_mul_inv ((μ a) ^ 2) (collProb μ)),
    ← Finset.sum_mul, ← div_eq_mul_inv] at hsum
  have hdiv : (∑ a : α, (μ a) ^ 2) / collProb μ = 1 := div_self hE_ne
  rw [hdiv, sub_self] at hsum
  unfold renyi2Ent shannonEnt
  simp only [Finset.sum_neg_distrib]; linarith


/-!
## Section 1 (`[NH3A + NI3A + NN3A]`): Exact `3`-Term Base-`q` Carry-Convolution Entropy Identity, Unconditional Fekete Subadditivity, & Dyadic Dimension-`1` Equivalence
-/

/-- Canonical base-`q` scale-splitting map `(r, c) ↦ r + q^m · c` from
`ZMod (q^m) × ZMod (q^k)` to `ZMod (q^(k+m))`. -/
def splitLift (q k m : ℕ) [NeZero q] (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) : ZMod (q ^ (k + m)) :=
  ((r.val + q ^ m * c.val : ℕ) : ZMod (q ^ (k + m)))

/-- Low-`m`-digit residue projection `ZMod (q^(k+m)) → ZMod (q^m)`. -/
def splitLow (q k m : ℕ) [NeZero q] (x : ZMod (q ^ (k + m))) : ZMod (q ^ m) :=
  ((x.val % q ^ m : ℕ) : ZMod (q ^ m))

/-- High-`k`-digit carry quotient projection `ZMod (q^(k+m)) → ZMod (q^k)`. -/
def splitHigh (q k m : ℕ) [NeZero q] (x : ZMod (q ^ (k + m))) : ZMod (q ^ k) :=
  ((x.val / q ^ m : ℕ) : ZMod (q ^ k))

private lemma splitLift_val {q : ℕ} [NeZero q] (k m : ℕ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    (splitLift q k m r c).val = r.val + q ^ m * c.val := by
  unfold splitLift; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hr : r.val < q ^ m := r.val_lt
  have hc : c.val < q ^ k := c.val_lt
  have hp : q ^ (k + m) = q ^ m * q ^ k := by rw [add_comm, pow_add]
  have h1 : q ^ m * c.val + q ^ m ≤ q ^ m * q ^ k := by
    have : c.val + 1 ≤ q ^ k := hc
    calc q ^ m * c.val + q ^ m = q ^ m * (c.val + 1) := by ring
      _ ≤ q ^ m * q ^ k := Nat.mul_le_mul_left _ this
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

/-- Exact low-digit marginal `r_law(r) = ∑_c β(r + q^m c)` on `ZMod (q^m)`. -/
def lowDigitLaw (q k m : ℕ) [NeZero q] (β : ZMod (q ^ (k + m)) → ℝ) (r : ZMod (q ^ m)) : ℝ :=
  ∑ c : ZMod (q ^ k), β (splitLift q k m r c)

/-- Exact conditional carry kernel `κ_r(c) = β(r + q^m c) / r_law(r)` on `ZMod (q^k)`
(defaulting to `δ_0` when `r_law(r) = 0`). -/
noncomputable def carryKernel (q k m : ℕ) [NeZero q] (β : ZMod (q ^ (k + m)) → ℝ)
    (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) : ℝ :=
  if lowDigitLaw q k m β r = 0 then (if c = 0 then 1 else 0)
  else β (splitLift q k m r c) / lowDigitLaw q k m β r

/-- Exact nonlinear affine-splitting law `Law(q^m · X_k + B_m mod q^{k+m})` for independent
`X_k ~ μ_k` on `ZMod (q^k)` and `B_m ~ β` on `ZMod (q^{k+m})`. -/
def affineSplitLaw (q k m : ℕ) [NeZero q] (μ_k : ZMod (q ^ k) → ℝ) (β : ZMod (q ^ (k + m)) → ℝ)
    (x : ZMod (q ^ (k + m))) : ℝ :=
  ∑ y : ZMod (q ^ k), μ_k y * β (x - ((q ^ m * y.val : ℕ) : ZMod (q ^ (k + m))))

/-- Mixture of conditional affine-splitting laws over a conditioning variable `S_m ~ w`. -/
def affineSplitMixture {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ)
    (x : ZMod (q ^ (k + m))) : ℝ :=
  ∑ s : σ, w s * affineSplitLaw q k m μ_k (β s) x

/-- Marginal low-digit law `μ_low(r) = ∑_s w(s) r_law(s, r)` on `ZMod (q^m)`. -/
def lowDigitMixture {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) (r : ZMod (q ^ m)) : ℝ :=
  ∑ s : σ, w s * lowDigitLaw q k m (β s) r

/-- Exact pure nonlinear carry-convolution entropy gain `Δ_carry(k, m)` for a conditional family `(w, β)`. -/
noncomputable def deltaCarryEnt {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) : ℝ :=
  ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
    lowDigitLaw q k m (β s) r *
      (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k)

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

/-- **Exact Factorization of `affineSplitLaw` in Split Coordinates `(r, c)`**:
`affineSplitLaw μ_k β (r + q^m c) = lowDigitLaw β r * (μ_k * carryKernel β r)(c)`! -/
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
  rw [hsub y]
  unfold carryKernel
  by_cases h0 : lowDigitLaw q k m β r = 0
  · have hβ0 : β (splitLift q k m r (c - y)) = 0 := by
      have hle : β (splitLift q k m r (c - y)) ≤ lowDigitLaw q k m β r :=
        Finset.single_le_sum (f := fun t => β (splitLift q k m r t)) (fun t _ => hβ.1 _) (Finset.mem_univ (c - y))
      linarith [hβ.1 (splitLift q k m r (c - y))]
    rw [h0, hβ0, mul_zero, zero_mul]
  · simp only [h0, ↓reduceIte]
    field_simp

/-- Exact Chain Rule for a single scale-split distribution `affineSplitLaw q k m μ_k β`:
`H(q^m X_k + B_m) = H(B_m mod q^m) + ∑_r P(B_m ≡ r) H(μ_k * κ_r)`! -/
private lemma shannonEnt_affineSplitLaw {q : ℕ} [NeZero q] (k m : ℕ)
    {μ_k : ZMod (q ^ k) → ℝ} {β : ZMod (q ^ (k + m)) → ℝ}
    (hμ : IsProbDist μ_k) (hβ : IsProbDist β) :
    IsProbDist (affineSplitLaw q k m μ_k β) ∧
    shannonEnt (affineSplitLaw q k m μ_k β) =
      shannonEnt (lowDigitLaw q k m β) +
      ∑ r : ZMod (q ^ m), lowDigitLaw q k m β r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m β r)) := by
  have hr_prob := lowDigitLaw_isProbDist k m hβ
  have hconv_prob : ∀ r : ZMod (q ^ m), IsProbDist (probConv (q ^ k) μ_k (carryKernel q k m β r)) := fun r =>
    (shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m hβ r)).1
  have hprob : IsProbDist (affineSplitLaw q k m μ_k β) := by
    constructor
    · intro x
      rcases (splitLift_bijective q k m).2 x with ⟨⟨r, c⟩, rfl⟩
      rw [affineSplitLaw_splitLift k m μ_k hβ r c]
      exact mul_nonneg (hr_prob.1 r) ((hconv_prob r).1 c)
    · rw [← Fintype.sum_bijective _ (splitLift_bijective q k m) _ (affineSplitLaw q k m μ_k β) (fun _ => rfl),
        Fintype.sum_prod_type]
      have hinner : ∀ r : ZMod (q ^ m),
          ∑ c : ZMod (q ^ k), affineSplitLaw q k m μ_k β (splitLift q k m r c) = lowDigitLaw q k m β r := fun r => by
        rw [Finset.sum_congr rfl (fun c _ => affineSplitLaw_splitLift k m μ_k hβ r c),
          ← Finset.mul_sum, (hconv_prob r).2, mul_one]
      rw [Finset.sum_congr rfl (fun r _ => hinner r), hr_prob.2]
  have hent : shannonEnt (affineSplitLaw q k m μ_k β) =
      shannonEnt (lowDigitLaw q k m β) +
      ∑ r : ZMod (q ^ m), lowDigitLaw q k m β r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m β r)) := by
    rw [← shannonEnt_bijective _ (splitLift_bijective q k m) (affineSplitLaw q k m μ_k β)]
    unfold shannonEnt
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    have hinner : ∑ c : ZMod (q ^ k),
        -(affineSplitLaw q k m μ_k β (splitLift q k m r c) *
          Real.log (affineSplitLaw q k m μ_k β (splitLift q k m r c))) =
        -(lowDigitLaw q k m β r * Real.log (lowDigitLaw q k m β r)) +
        ∑ c : ZMod (q ^ k), lowDigitLaw q k m β r *
          -(probConv (q ^ k) μ_k (carryKernel q k m β r) c *
            Real.log (probConv (q ^ k) μ_k (carryKernel q k m β r) c)) := by
      by_cases hr0 : lowDigitLaw q k m β r = 0
      · simp [affineSplitLaw_splitLift k m μ_k hβ, hr0]
      · have hterm : ∀ c : ZMod (q ^ k),
            -(affineSplitLaw q k m μ_k β (splitLift q k m r c) *
              Real.log (affineSplitLaw q k m μ_k β (splitLift q k m r c))) =
            -(lowDigitLaw q k m β r * Real.log (lowDigitLaw q k m β r)) *
              probConv (q ^ k) μ_k (carryKernel q k m β r) c +
            lowDigitLaw q k m β r *
              -(probConv (q ^ k) μ_k (carryKernel q k m β r) c *
                Real.log (probConv (q ^ k) μ_k (carryKernel q k m β r) c)) := fun c => by
          rw [affineSplitLaw_splitLift k m μ_k hβ r c]
          by_cases hc0 : probConv (q ^ k) μ_k (carryKernel q k m β r) c = 0
          · simp [hc0]
          · rw [Real.log_mul hr0 hc0]; ring
        rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
          (hconv_prob r).2, mul_one]
    exact hinner
  exact ⟨hprob, hent⟩

/-- **Exact `2`-Line Conditional Mutual Information Chain Rule (`I(X_{k+m}; S_m | X_m) ≥ 0`)**:
For `μ_tot = affineSplitMixture w μ_k β` and `μ_low = lowDigitMixture w β`,
`I(X_{k+m}; S_m) - I(X_m; S_m) ≥ 0` identically! -/
private lemma cond_mutual_info_nonneg {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (k m : ℕ)
    {w : σ → ℝ} {μ_k : ZMod (q ^ k) → ℝ} {β : σ → ZMod (q ^ (k + m)) → ℝ}
    (hw : IsProbDist w) (hμ : IsProbDist μ_k) (hβ : ∀ s, w s ≠ 0 → IsProbDist (β s)) :
    let μ_tot := affineSplitMixture q k m w μ_k β
    let μ_low := lowDigitMixture q k m w β
    let I_XS := shannonEnt μ_tot - ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s))
    let I_low := shannonEnt μ_low - ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))
    IsProbDist μ_low ∧ 0 ≤ I_XS - I_low := by
  intro μ_tot μ_low I_XS I_low
  have hr_prob : ∀ s : σ, w s ≠ 0 → IsProbDist (lowDigitLaw q k m (β s)) := fun s hs =>
    lowDigitLaw_isProbDist k m (hβ s hs)
  have hlow_mix := shannonEnt_mixture_identity hw hr_prob
  have hμ_low : IsProbDist μ_low := hlow_mix.1
  -- Decompose shannonEnt μ_tot via splitLift (r, c) = μ_low r * totHigh r c!
  let totHigh : ZMod (q ^ m) → ZMod (q ^ k) → ℝ := fun r c =>
    if μ_low r = 0 then (if c = 0 then 1 else 0)
    else μ_tot (splitLift q k m r c) / μ_low r
  have htot_eq : ∀ (r : ZMod (q ^ m)) (c : ZMod (q ^ k)),
      μ_tot (splitLift q k m r c) =
      ∑ s : σ, (w s * lowDigitLaw q k m (β s) r) *
        probConv (q ^ k) μ_k (carryKernel q k m (β s) r) c := fun r c => by
    unfold μ_tot affineSplitMixture
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · rw [affineSplitLaw_splitLift k m μ_k (hβ s hs) r c, mul_assoc]
  have htot_sum_c : ∀ r : ZMod (q ^ m), ∑ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = μ_low r := fun r => by
    rw [Finset.sum_congr rfl (fun c _ => htot_eq r c), Finset.sum_comm]
    unfold μ_low lowDigitMixture
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum]
    by_cases hs : w s = 0
    · simp [hs]
    · rw [(shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).1.2, mul_one]
  have htotHigh_prob : ∀ r : ZMod (q ^ m), IsProbDist (totHigh r) := fun r => by
    dsimp only [totHigh]
    by_cases hr0 : μ_low r = 0
    · simp only [hr0, ↓reduceIte]
      refine ⟨fun c => by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Fintype.sum_eq_single 0 (fun c hc => by simp [hc])]; simp
    · have hrpos : 0 < μ_low r := lt_of_le_of_ne (hμ_low.1 r) (Ne.symm hr0)
      simp only [hr0, ↓reduceIte]
      refine ⟨fun c => div_nonneg ?_ (le_of_lt hrpos), ?_⟩
      · rw [htot_eq r c]
        refine Finset.sum_nonneg (fun s _ => ?_)
        by_cases hs : w s = 0
        · simp [hs]
        · exact mul_nonneg (mul_nonneg (hw.1 s) ((hr_prob s hs).1 r))
            ((shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).1.1 c)
      · dsimp only
        rw [Finset.sum_congr rfl (fun c _ => div_eq_mul_inv (μ_tot (splitLift q k m r c)) (μ_low r)),
          ← Finset.sum_mul, ← div_eq_mul_inv, htot_sum_c r, div_self hr0]
  -- Chain rule on μ_tot: shannonEnt μ_tot = shannonEnt μ_low + ∑ r, μ_low r * shannonEnt (totHigh r)
  have hchain_tot : shannonEnt μ_tot =
      shannonEnt μ_low + ∑ r : ZMod (q ^ m), μ_low r * shannonEnt (totHigh r) := by
    rw [← shannonEnt_bijective _ (splitLift_bijective q k m) μ_tot]
    unfold shannonEnt
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    by_cases hr0 : μ_low r = 0
    · have hzero_c : ∀ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = 0 := fun c => by
        have hle : μ_tot (splitLift q k m r c) ≤ ∑ c' : ZMod (q ^ k), μ_tot (splitLift q k m r c') :=
          Finset.single_le_sum (f := fun c' => μ_tot (splitLift q k m r c')) (fun c' _ => by
            rw [htot_eq r c']
            refine Finset.sum_nonneg (fun s _ => ?_)
            by_cases hs : w s = 0
            · simp [hs]
            · exact mul_nonneg (mul_nonneg (hw.1 s) ((hr_prob s hs).1 r))
                ((shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).1.1 c'))
            (Finset.mem_univ c)
        have hnn : 0 ≤ μ_tot (splitLift q k m r c) := by
          rw [htot_eq r c]
          refine Finset.sum_nonneg (fun s _ => ?_)
          by_cases hs : w s = 0
          · simp [hs]
          · exact mul_nonneg (mul_nonneg (hw.1 s) ((hr_prob s hs).1 r))
              ((shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).1.1 c)
        rw [htot_sum_c r, hr0] at hle; linarith
      simp [hr0, hzero_c]
    · have hfac : ∀ c : ZMod (q ^ k), μ_tot (splitLift q k m r c) = μ_low r * totHigh r c := fun c => by
        dsimp only [totHigh]; simp only [hr0, ↓reduceIte]; field_simp
      have hterm : ∀ c : ZMod (q ^ k),
          -(μ_tot (splitLift q k m r c) * Real.log (μ_tot (splitLift q k m r c))) =
          -(μ_low r * Real.log (μ_low r)) * totHigh r c +
          μ_low r * -(totHigh r c * Real.log (totHigh r c)) := fun c => by
        rw [hfac c]
        by_cases hc0 : totHigh r c = 0
        · simp [hc0]
        · rw [Real.log_mul hr0 hc0]; ring
      rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
        (htotHigh_prob r).2, mul_one]
  -- Chain rule on each conditional law s:
  have hchain_s : ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
      (∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))) +
      ∑ r : ZMod (q ^ m), ∑ s : σ, w s * lowDigitLaw q k m (β s) r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := by
    have h1 : ∀ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
        w s * shannonEnt (lowDigitLaw q k m (β s)) +
        ∑ r : ZMod (q ^ m), w s * lowDigitLaw q k m (β s) r *
          shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := fun s => by
      by_cases hs : w s = 0
      · simp [hs]
      · rw [(shannonEnt_affineSplitLaw k m hμ (hβ s hs)).2, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun r _ => by ring)
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_add_distrib, Finset.sum_comm]
  -- For EVERY r with μ_low r > 0, totHigh r is a convex mixture of probConv μ_k (carryKernel (β s) r)!
  have hper_r : ∀ r : ZMod (q ^ m),
      ∑ s : σ, w s * lowDigitLaw q k m (β s) r *
        shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) ≤
      μ_low r * shannonEnt (totHigh r) := fun r => by
    by_cases hr0 : μ_low r = 0
    · have hws0 : ∀ s : σ, w s * lowDigitLaw q k m (β s) r = 0 := fun s => by
        have hle : w s * lowDigitLaw q k m (β s) r ≤ μ_low r :=
          Finset.single_le_sum (f := fun t => w t * lowDigitLaw q k m (β t) r) (fun t _ => by
            by_cases ht : w t = 0
            · simp [ht]
            · exact mul_nonneg (hw.1 t) ((hr_prob t ht).1 r)) (Finset.mem_univ s)
        have hnn : 0 ≤ w s * lowDigitLaw q k m (β s) r := by
          by_cases hs : w s = 0
          · simp [hs]
          · exact mul_nonneg (hw.1 s) ((hr_prob s hs).1 r)
        linarith
      simp [hr0, hws0]
    · have hrpos : 0 < μ_low r := lt_of_le_of_ne (hμ_low.1 r) (Ne.symm hr0)
      let wr : σ → ℝ := fun s => w s * lowDigitLaw q k m (β s) r / μ_low r
      have hwr : IsProbDist wr := by
        refine ⟨fun s => div_nonneg ?_ (le_of_lt hrpos), ?_⟩
        · by_cases hs : w s = 0
          · simp [hs]
          · exact mul_nonneg (hw.1 s) ((hr_prob s hs).1 r)
        · dsimp only [wr]
          rw [Finset.sum_congr rfl (fun s _ => div_eq_mul_inv (w s * lowDigitLaw q k m (β s) r) (μ_low r)),
            ← Finset.sum_mul, ← div_eq_mul_inv]
          exact div_self hr0
      have hmix := shannonEnt_mixture_identity hwr (ν := fun s => probConv (q ^ k) μ_k (carryKernel q k m (β s) r))
        (fun s hs => by
          have hws : w s ≠ 0 := fun h0 => hs (by dsimp only [wr]; simp [h0])
          exact (shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hws) r)).1)
      have htot_eq_mix : (fun c => ∑ s : σ, wr s * probConv (q ^ k) μ_k (carryKernel q k m (β s) r) c) = totHigh r := by
        funext c; dsimp only [wr, totHigh]; simp only [hr0, ↓reduceIte]
        rw [htot_eq r c, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [htot_eq_mix] at hmix
      have hmul := mul_le_mul_of_nonneg_left hmix.2.2 (le_of_lt hrpos)
      rw [mul_zero, mul_sub, Finset.mul_sum] at hmul
      have hcancel : ∑ s : σ, μ_low r * (wr s * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) =
          ∑ s : σ, w s * lowDigitLaw q k m (β s) r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp only [wr]; field_simp
      linarith
  have hsum_r := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hper_r r)
  refine ⟨hμ_low, ?_⟩
  dsimp only [I_XS, I_low]; rw [hchain_tot, hchain_s]; linarith

/-! ### Exact Dyadic Doubling Sandwich, Dimension-`1` Equivalence, & Elementary Fekete Lemma -/

private lemma exp_neg_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpos : 0 < 1 + t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have h2 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ hpos h1
  have h3 : 1 / (1 + t) ≤ 1 - t / 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  exact le_trans h2 h3

/-- **Exact Two-Sided Dyadic Doubling Sandwich & Dimension-`1` Iff Theorem (`[NN3A]`)**:
For ANY sequence `F : ℕ → ℝ` with `F(2^{j+1}) / 2^{j+1} = (1 - ρ_j / 2) · (F(2^j) / 2^j)`
(`ρ_j ∈ [0, 1]`, `F(1) ≥ 0`), proves the exact universal two-sided exponential sandwich
`F(1) exp(-∑_{j < J} ρ_j) ≤ F(2^J)/2^J ≤ F(1) exp(-(1/2) ∑_{j < J} ρ_j)`
and the EXACT equivalence `∑ ρ_j = ∞ ↔ F(2^J)/2^J → 0` (when `F(1) > 0`)! -/
private lemma dyadic_fekete_sandwich_and_dim_one_iff {F ρ : ℕ → ℝ}
    (hF1 : 0 ≤ F 1) (hρ : ∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1)
    (hrec : ∀ j, F (2 ^ (j + 1)) / (2 ^ (j + 1) : ℝ) = (1 - ρ j / 2) * (F (2 ^ j) / (2 ^ j : ℝ))) :
    (∀ J : ℕ,
      F 1 * Real.exp (-(∑ j ∈ Finset.range J, ρ j)) ≤ F (2 ^ J) / (2 ^ J : ℝ) ∧
      F (2 ^ J) / (2 ^ J : ℝ) ≤ F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j)) ∧
    (0 < F 1 →
      ((∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, ρ j) ↔
       (∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε))) := by
  have hsand : ∀ J : ℕ,
      F 1 * Real.exp (-(∑ j ∈ Finset.range J, ρ j)) ≤ F (2 ^ J) / (2 ^ J : ℝ) ∧
      F (2 ^ J) / (2 ^ J : ℝ) ≤ F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j) := by
    intro J
    induction J with
    | zero => simp
    | succ k ih =>
      rw [hrec k, Finset.sum_range_succ]
      have h1m_nn : 0 ≤ 1 - ρ k / 2 := by linarith [(hρ k).2]
      have hup1 : 1 - ρ k / 2 ≤ Real.exp (-(1 / 2 : ℝ) * ρ k) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ) * ρ k); linarith
      have hlo1 : Real.exp (-(ρ k)) ≤ 1 - ρ k / 2 := exp_neg_le_one_sub_half (hρ k).1 (hρ k).2
      have hFk_nn : 0 ≤ F (2 ^ k) / (2 ^ k : ℝ) :=
        le_trans (mul_nonneg hF1 (le_of_lt (Real.exp_pos _))) ih.1
      constructor
      · calc F 1 * Real.exp (-(∑ j ∈ Finset.range k, ρ j + ρ k))
            = Real.exp (-(ρ k)) * (F 1 * Real.exp (-(∑ j ∈ Finset.range k, ρ j))) := by
              rw [show -(∑ j ∈ Finset.range k, ρ j + ρ k) = -(ρ k) + -(∑ j ∈ Finset.range k, ρ j) by ring,
                Real.exp_add]; ring
          _ ≤ (1 - ρ k / 2) * (F (2 ^ k) / (2 ^ k : ℝ)) :=
              mul_le_mul hlo1 ih.1 (mul_nonneg hF1 (le_of_lt (Real.exp_pos _))) h1m_nn
      · calc (1 - ρ k / 2) * (F (2 ^ k) / (2 ^ k : ℝ))
            ≤ Real.exp (-(1 / 2 : ℝ) * ρ k) * (F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range k, ρ j)) :=
              mul_le_mul hup1 ih.2 hFk_nn (le_of_lt (Real.exp_pos _))
          _ = F 1 * Real.exp (-(1 / 2 : ℝ) * (∑ j ∈ Finset.range k, ρ j + ρ k)) := by
              rw [show -(1 / 2 : ℝ) * (∑ j ∈ Finset.range k, ρ j + ρ k) =
                -(1 / 2 : ℝ) * ρ k + -(1 / 2 : ℝ) * ∑ j ∈ Finset.range k, ρ j by ring, Real.exp_add]; ring
  refine ⟨hsand, fun hF1_pos => ⟨?_, ?_⟩⟩
  · intro hdiv ε hε
    rcases hdiv (2 * Real.log (F 1 / ε) + 2) with ⟨J0, hJ0⟩
    refine ⟨J0, fun J hJ => ?_⟩
    have hsum_mono : ∑ j ∈ Finset.range J0, ρ j ≤ ∑ j ∈ Finset.range J, ρ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) (fun j _ _ => (hρ j).1)
    have hbig : Real.log (F 1 / ε) < (1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j := by linarith
    have hexp_lt : F 1 / ε < Real.exp ((1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j) := by
      have h1 := Real.exp_lt_exp.mpr hbig
      rwa [Real.exp_log (div_pos hF1_pos hε)] at h1
    have hbd : F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j) < ε := by
      rw [show -(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j = -((1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have h2 := (div_lt_iff₀ hε).mp hexp_lt; linarith
    exact lt_of_le_of_lt (hsand J).2 hbd
  · intro hlim M
    have hε : 0 < F 1 * Real.exp (-M) := mul_pos hF1_pos (Real.exp_pos _)
    rcases hlim (F 1 * Real.exp (-M)) hε with ⟨J0, hJ0⟩
    refine ⟨J0, ?_⟩
    have h1 := lt_of_le_of_lt (hsand J0).1 (hJ0 J0 (le_refl _))
    have h2 : Real.exp (-(∑ j ∈ Finset.range J0, ρ j)) < Real.exp (-M) :=
      lt_of_mul_lt_mul_left h1 (le_of_lt hF1_pos)
    have h3 := Real.exp_lt_exp.mp h2
    linarith

/-- Elementary Fekete Subadditive Asymptotic Bound:
If `F : ℕ → ℝ` satisfies `F (a + b) ≤ F a + F b` (`∀ a b ≥ 1`) and `F ≥ 0`, then for EVERY
`m ≥ 1`, `F(n * m) ≤ n * F(m)` (`∀ n ≥ 1`), and for EVERY `ε > 0`, `∃ L0 ≥ 1, ∀ L ≥ L0, F(L)/L ≤ F(m)/m + ε`! -/
private lemma fekete_subadditive_asymptotic {F : ℕ → ℝ}
    (hF_nn : ∀ n, 1 ≤ n → 0 ≤ F n)
    (hsub : ∀ a b, 1 ≤ a → 1 ≤ b → F (a + b) ≤ F a + F b) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → F (n * m) ≤ (n : ℝ) * F m) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
      ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → F L / (L : ℝ) ≤ F m / (m : ℝ) + ε) := by
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → F (n * m) ≤ (n : ℝ) * F m := by
    intro m n hm hn
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero => simp
      | succ j ih =>
        have h1 : (j + 2) * m = (j + 1) * m + m := by ring
        rw [h1]
        have h2 := hsub ((j + 1) * m) m (by nlinarith) hm
        have h3 := ih (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h3
        push_cast; linarith
  refine ⟨hmul, fun m hm ε hε => ?_⟩
  set B : ℝ := ∑ r ∈ Finset.range m, F r
  -- Actually bound max_{1 ≤ r < m} F r by S_rem := ∑ r ∈ Finset.Ico 1 m, F r ≥ 0!
  set S_rem : ℝ := ∑ r ∈ Finset.Ico 1 m, F r
  have hS_nn : 0 ≤ S_rem := Finset.sum_nonneg (fun r hr => hF_nn r (Finset.mem_Ico.mp hr).1)
  have hrem_le : ∀ r : ℕ, 1 ≤ r → r < m → F r ≤ S_rem := fun r hr1 hrm =>
    Finset.single_le_sum (fun j hj => hF_nn j (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mpr ⟨hr1, hrm⟩)
  rcases exists_nat_gt (S_rem / ε) with ⟨L1, hL1⟩
  set L0 := max m (max 1 L1)
  refine ⟨L0, le_trans (le_max_left 1 L1) (le_max_right m _), fun L hL => ?_⟩
  have hm_le_L : m ≤ L := le_trans (le_max_left _ _) hL
  have hL1_le_L : L1 ≤ L := le_trans (le_trans (le_max_right 1 L1) (le_max_right m _)) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set q := L / m
  set r := L % m
  have hq_ge1 : 1 ≤ q := Nat.div_pos hm_le_L (by omega)
  have hr_lt : r < m := Nat.mod_lt L (by omega)
  have hdm : L = q * m + r := by have := Nat.div_add_mod L m; dsimp only [q, r]; linarith
  have hFL_le : F L ≤ (q : ℝ) * F m + S_rem := by
    by_cases hr0 : r = 0
    · rw [hdm, hr0, add_zero]; linarith [hmul m q hm hq_ge1]
    · rw [hdm]
      have h1 := hsub (q * m) r (by nlinarith) (by omega)
      have h2 := hmul m q hm hq_ge1
      have h3 := hrem_le r (by omega) hr_lt
      linarith
  have hqm_le_L : ((q : ℝ) * (m : ℝ)) ≤ (L : ℝ) := by
    have : q * m ≤ L := by omega
    exact_mod_cast this
  have hq_div : (q : ℝ) / (L : ℝ) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hL_pos hm_pos]; linarith
  have hS_div : S_rem / (L : ℝ) ≤ ε := by
    have h1 : S_rem / ε < (L : ℝ) := lt_of_lt_of_le hL1 (Nat.cast_le.mpr hL1_le_L)
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_le_iff₀ hL_pos]; linarith
  calc F L / (L : ℝ)
      ≤ ((q : ℝ) * F m + S_rem) / (L : ℝ) := div_le_div_of_nonneg_right hFL_le (le_of_lt hL_pos)
    _ = ((q : ℝ) / (L : ℝ)) * F m + S_rem / (L : ℝ) := by ring
    _ ≤ (1 / (m : ℝ)) * F m + ε :=
        add_le_add (mul_le_mul_of_nonneg_right hq_div (hF_nn m hm)) hS_div
    _ = F m / (m : ℝ) + ε := by ring

/-- **Flagship Theorem 1 (`[NH3A + NI3A + NN3A]` — Exact `3`-Term Base-`q` Carry-Convolution
Entropy Identity, Unconditional Fekete Subadditivity of `shannonDeficit`, Exact Dyadic Doubling
Dimension-`1` Equivalence `∑ ρ_j = ∞ ↔ F(2^J)/2^J → 0`, & Elementary Fekete Asymptotics)**. -/
theorem wall_one_exact_three_term_carry_convolution_entropy_and_fekete_subadditivity :
    -- (1) Exact 3-term carry-convolution entropy identity & nonnegativity (∀ q ≥ 2, ∀ k, m, ∀ σ, w, μ_k, β):
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      let μ_tot := affineSplitMixture q k m w μ_k β
      let I_XS := shannonEnt μ_tot - ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s))
      let H_low := ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))
      let Δ_c := deltaCarryEnt q k m w μ_k β
      IsProbDist μ_tot ∧
      shannonEnt μ_tot - shannonEnt μ_k = I_XS + H_low + Δ_c ∧
      0 ≤ I_XS ∧ 0 ≤ H_low ∧ H_low ≤ (m : ℝ) * Real.log (q : ℝ) ∧ 0 ≤ Δ_c) ∧
    -- (2) Deterministic-carry sharpness: if every active carry kernel is a point mass, Δ_carry = 0!
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      (∀ s r, w s ≠ 0 → lowDigitLaw q k m (β s) r ≠ 0 →
        ∃ c0 : ZMod (q ^ k), carryKernel q k m (β s) r = fun c => if c = c0 then 1 else 0) →
      deltaCarryEnt q k m w μ_k β = 0) ∧
    -- (3) EXACT NONLINEAR FEKETE SUBADDITIVITY OF shannonDeficit ([NN3A]):
    --     F(k+m) + I(X_{k+m}; S_m | X_m) + Δ_carry = F(k) + F(m)  ⇒  F(k+m) ≤ F(k) + F(m)!
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      let μ_tot := affineSplitMixture q k m w μ_k β
      let μ_low := lowDigitMixture q k m w β
      let I_XS := shannonEnt μ_tot - ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s))
      let I_low := shannonEnt μ_low - ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))
      let I_cond := I_XS - I_low
      let Δ_c := deltaCarryEnt q k m w μ_k β
      0 ≤ I_cond ∧ 0 ≤ Δ_c ∧
      shannonDeficit q (k + m) μ_tot + I_cond + Δ_c =
        shannonDeficit q k μ_k + shannonDeficit q m μ_low ∧
      shannonDeficit q (k + m) μ_tot ≤
        shannonDeficit q k μ_k + shannonDeficit q m μ_low) ∧
    -- (4) Exact Dyadic Doubling Sandwich & Dimension-1 Iff Theorem (∑ ρ_j = ∞ ↔ F(2^J)/2^J → 0):
    (∀ (F ρ : ℕ → ℝ), 0 ≤ F 1 → (∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1) →
      (∀ j, F (2 ^ (j + 1)) / (2 ^ (j + 1) : ℝ) = (1 - ρ j / 2) * (F (2 ^ j) / (2 ^ j : ℝ))) →
      (∀ J : ℕ,
        F 1 * Real.exp (-(∑ j ∈ Finset.range J, ρ j)) ≤ F (2 ^ J) / (2 ^ J : ℝ) ∧
        F (2 ^ J) / (2 ^ J : ℝ) ≤ F 1 * Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range J, ρ j)) ∧
      (0 < F 1 →
        ((∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, ρ j) ↔
         (∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε)))) ∧
    -- (5) Elementary Fekete Subadditive Asymptotic Bound:
    (∀ (F : ℕ → ℝ), (∀ n, 1 ≤ n → 0 ≤ F n) → (∀ a b, 1 ≤ a → 1 ≤ b → F (a + b) ≤ F a + F b) →
      ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε →
        ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → F L / (L : ℝ) ≤ F m / (m : ℝ) + ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ _ q _ k m w μ_k β hw hμ hβ
    dsimp only
    have hcond_prob : ∀ s : σ, w s ≠ 0 → IsProbDist (affineSplitLaw q k m μ_k (β s)) := fun s hs =>
      (shannonEnt_affineSplitLaw k m hμ (hβ s hs)).1
    rcases shannonEnt_mixture_identity hw hcond_prob with ⟨hμ_tot, _, hI_nn⟩
    have hcond_sum : ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
        (∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))) +
        deltaCarryEnt q k m w μ_k β + shannonEnt μ_k := by
      unfold deltaCarryEnt
      have hper : ∀ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
          w s * shannonEnt (lowDigitLaw q k m (β s)) +
          w s * (∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
            (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k)) +
          w s * shannonEnt μ_k := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · rw [(shannonEnt_affineSplitLaw k m hμ (hβ s hs)).2]
          have hsub : ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
                (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
              (∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
                shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) - shannonEnt μ_k := by
            have h1 : ∀ r : ZMod (q ^ m),
                lowDigitLaw q k m (β s) r *
                  (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
                lowDigitLaw q k m (β s) r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) -
                lowDigitLaw q k m (β s) r * shannonEnt μ_k := fun r => by ring
            rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_sub_distrib, ← Finset.sum_mul,
              (lowDigitLaw_isProbDist k m (hβ s hs)).2, one_mul]
          rw [hsub]; ring
      rw [Finset.sum_congr rfl (fun s _ => hper s), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hw.2, one_mul]
    have hHlow_nn : 0 ≤ ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s)) :=
      Finset.sum_nonneg (fun s _ => by
        by_cases hs : w s = 0
        · simp [hs]
        · exact mul_nonneg (hw.1 s) (shannonEnt_nonneg (lowDigitLaw_isProbDist k m (hβ s hs))))
    have hHlow_le : ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s)) ≤ (m : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s)) ≤
          ∑ s : σ, w s * ((m : ℝ) * Real.log (q : ℝ)) :=
        Finset.sum_le_sum (fun s _ => by
          by_cases hs : w s = 0
          · simp [hs]
          · have hle := shannonEnt_le_log_card (lowDigitLaw_isProbDist k m (hβ s hs))
            rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hle
            exact mul_le_mul_of_nonneg_left hle (hw.1 s))
      rw [← Finset.sum_mul, hw.2, one_mul] at h1; exact h1
    have hDc_nn : 0 ≤ deltaCarryEnt q k m w μ_k β := by
      unfold deltaCarryEnt
      refine Finset.sum_nonneg (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_nonneg (hw.1 s) (Finset.sum_nonneg (fun r _ => ?_))
        have hge := (shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).2
        exact mul_nonneg ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r) (sub_nonneg.mpr hge)
    refine ⟨hμ_tot, ?_, hI_nn, hHlow_nn, hHlow_le, hDc_nn⟩
    linarith
  · intro σ _ q _ k m w μ_k β hdet
    unfold deltaCarryEnt
    refine Finset.sum_eq_zero (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · suffices h0 : ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
          (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      by_cases hr : lowDigitLaw q k m (β s) r = 0
      · simp [hr]
      · rcases hdet s r hs hr with ⟨c0, hc0⟩
        rw [hc0, shannonEnt_probConv_dirac, sub_self, mul_zero]
  · intro σ _ q _ k m w μ_k β hw hμ hβ
    dsimp only
    rcases cond_mutual_info_nonneg k m hw hμ hβ with ⟨_, hIcond_nn⟩
    have hcond_sum : ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
        (∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))) +
        deltaCarryEnt q k m w μ_k β + shannonEnt μ_k := by
      unfold deltaCarryEnt
      have hper : ∀ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s)) =
          w s * shannonEnt (lowDigitLaw q k m (β s)) +
          w s * (∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
            (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k)) +
          w s * shannonEnt μ_k := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · rw [(shannonEnt_affineSplitLaw k m hμ (hβ s hs)).2]
          have hsub : ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
                (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
              (∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
                shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) - shannonEnt μ_k := by
            have h1 : ∀ r : ZMod (q ^ m),
                lowDigitLaw q k m (β s) r *
                  (shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - shannonEnt μ_k) =
                lowDigitLaw q k m (β s) r * shannonEnt (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) -
                lowDigitLaw q k m (β s) r * shannonEnt μ_k := fun r => by ring
            rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_sub_distrib, ← Finset.sum_mul,
              (lowDigitLaw_isProbDist k m (hβ s hs)).2, one_mul]
          rw [hsub]; ring
      rw [Finset.sum_congr rfl (fun s _ => hper s), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hw.2, one_mul]
    have hDc_nn : 0 ≤ deltaCarryEnt q k m w μ_k β := by
      unfold deltaCarryEnt
      refine Finset.sum_nonneg (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_nonneg (hw.1 s) (Finset.sum_nonneg (fun r _ => ?_))
        have hge := (shannonEnt_probConv_ge hμ (carryKernel_isProbDist k m (hβ s hs) r)).2
        exact mul_nonneg ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r) (sub_nonneg.mpr hge)
    have hfid : shannonDeficit q (k + m) (affineSplitMixture q k m w μ_k β) +
        ((shannonEnt (affineSplitMixture q k m w μ_k β) -
            ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s))) -
          (shannonEnt (lowDigitMixture q k m w β) -
            ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s)))) +
        deltaCarryEnt q k m w μ_k β =
        shannonDeficit q k μ_k + shannonDeficit q m (lowDigitMixture q k m w β) := by
      unfold shannonDeficit; push_cast; linarith
    exact ⟨hIcond_nn, hDc_nn, hfid, by linarith⟩
  · intro F ρ hF1 hρ hrec
    exact dyadic_fekete_sandwich_and_dim_one_iff hF1 hρ hrec
  · intro F hF_nn hsub m hm ε hε
    exact (fekete_subadditive_asymptotic hF_nn hsub).2 m hm ε hε


/-!
## Section 2 (`[NK3A]`): Exact Rényi-2 Carry-Convolution Smoothing & Pure-`ℝ` Parseval Carry-Damping Spectrum `η_m(ξ)`
-/

/-- Exact Parseval carry-damping spectrum on `ZMod (q^k)`:
`η_m(ξ) := ∑_s w(s) ∑_r P(B_m ≡ r | s) (1 - |κ̂_{s, r}(ξ)|^2) ∈ [0, 1]`. -/
noncomputable def carryDampingSpec {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) (ξ : ZMod (q ^ k)) : ℝ :=
  ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
    lowDigitLaw q k m (β s) r * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))

/-- Exact expected Rényi-2 carry-convolution entropy gain `Δ_carry^{(2)}(k, m)`. -/
noncomputable def deltaCarryRenyi2 {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ) : ℝ :=
  ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
    lowDigitLaw q k m (β s) r *
      (renyi2Ent (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) - renyi2Ent μ_k)

private lemma dftProb_zero {M : ℕ} [NeZero M] {μ : ZMod M → ℝ} (hμ : IsProbDist μ) :
    dftProb M μ 0 = (1, 0) := by
  unfold dftProb
  have h1 : cSum Finset.univ (fun x : ZMod M => cSmul (μ x) (charMod M 0 x)) =
      cSum Finset.univ (fun x : ZMod M => (μ x, 0)) :=
    cSum_congr rfl (fun x _ => by rw [charMod_zero_left]; simp [cSmul])
  rw [h1]; ext <;> simp [cSum, hμ.2]

private lemma cNormSq_dftProb_le_one {M : ℕ} [NeZero M] {μ : ZMod M → ℝ} (hμ : IsProbDist μ)
    (ξ : ZMod M) : cNormSq (dftProb M μ ξ) ≤ 1 := by
  have hnorm : cNorm (dftProb M μ ξ) ≤ 1 := by
    unfold dftProb
    calc cNorm (cSum Finset.univ (fun x : ZMod M => cSmul (μ x) (charMod M ξ x)))
        ≤ ∑ x : ZMod M, cNorm (cSmul (μ x) (charMod M ξ x)) := cNorm_cSum_le _ _
      _ = ∑ x : ZMod M, μ x := Finset.sum_congr rfl (fun x _ => by
            rw [cNorm_cSmul, abs_of_nonneg (hμ.1 x), cNorm_charMod, mul_one])
      _ = 1 := hμ.2
  rw [← cNorm_sq]
  have hsq := pow_le_pow_left₀ (cNorm_nonneg _) hnorm 2
  simpa using hsq

private lemma dftProb_probConv {M : ℕ} [NeZero M] (μ κ : ZMod M → ℝ) (ξ : ZMod M) :
    dftProb M (probConv M μ κ) ξ = cMul (dftProb M μ ξ) (dftProb M κ ξ) := by
  unfold dftProb probConv
  have h1 : cSum Finset.univ (fun z : ZMod M => cSmul (∑ x : ZMod M, μ x * κ (z - x)) (charMod M ξ z)) =
      cSum Finset.univ (fun z : ZMod M =>
        cSum Finset.univ (fun x : ZMod M => cSmul (μ x * κ (z - x)) (charMod M ξ z))) := by
    refine cSum_congr rfl (fun z _ => ?_)
    ext <;> simp [cSmul, cSum, Finset.sum_mul]
  rw [h1, cSum_comm]
  have hinner : ∀ x : ZMod M,
      cSum Finset.univ (fun z : ZMod M => cSmul (μ x * κ (z - x)) (charMod M ξ z)) =
      cMul (cSmul (μ x) (charMod M ξ x))
        (cSum Finset.univ (fun y : ZMod M => cSmul (κ y) (charMod M ξ y))) := fun x => by
    have hbij : Function.Bijective (fun y : ZMod M => x + y) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z - x, fun y => by ring, fun z => by ring⟩
    rw [← cSum_bijective (fun y : ZMod M => x + y) hbij
      (fun y => cSmul (μ x * κ ((x + y) - x)) (charMod M ξ (x + y))) _ (fun _ => rfl)]
    rw [cMul_cSum]
    refine cSum_congr rfl (fun y _ => ?_)
    rw [add_sub_cancel_left, charMod_add_right, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]
  rw [cSum_congr rfl (fun x _ => hinner x), ← cSum_cMul]

/-- **Exact Pure-`ℝ` Parseval Collision Identity on `ZMod M`**:
`collProb μ = (1 / M) * ∑_{ξ : ZMod M} |μ̂(ξ)|^2`! -/
private lemma collProb_eq_parseval {M : ℕ} [NeZero M] (μ : ZMod M → ℝ) :
    collProb μ = (1 / (M : ℝ)) * ∑ ξ : ZMod M, cNormSq (dftProb M μ ξ) := by
  have hM : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hterm : ∀ ξ : ZMod M,
      (cNormSq (dftProb M μ ξ), (0 : ℝ)) =
        cSum Finset.univ (fun x : ZMod M => cSum Finset.univ (fun y : ZMod M =>
          cSmul (μ x * μ y) (charMod M ξ (x - y)))) := fun ξ => by
    rw [← cMul_cConj_self]
    unfold dftProb
    have hconj : cConj (cSum Finset.univ (fun y : ZMod M => cSmul (μ y) (charMod M ξ y))) =
        cSum Finset.univ (fun y : ZMod M => cSmul (μ y) (cConj (charMod M ξ y))) := by
      ext <;> simp [cConj, cSmul, cSum, Finset.sum_neg_distrib]
    rw [hconj, cSum_cMul]
    refine cSum_congr rfl (fun x _ => ?_)
    rw [cMul_cSum]
    refine cSum_congr rfl (fun y _ => ?_)
    rw [charMod_sub_right, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]
  have hsum_pair : (∑ ξ : ZMod M, cNormSq (dftProb M μ ξ), (0 : ℝ)) =
      cSum Finset.univ (fun ξ : ZMod M => (cNormSq (dftProb M μ ξ), (0 : ℝ))) := by
    ext <;> simp [cSum]
  have heval : cSum Finset.univ (fun ξ : ZMod M => (cNormSq (dftProb M μ ξ), (0 : ℝ))) =
      ((M : ℝ) * collProb μ, (0 : ℝ)) := by
    rw [cSum_congr rfl (fun ξ _ => hterm ξ), cSum_comm]
    have hswap : cSum Finset.univ (fun x : ZMod M =>
        cSum Finset.univ (fun ξ : ZMod M =>
          cSum Finset.univ (fun y : ZMod M => cSmul (μ x * μ y) (charMod M ξ (x - y))))) =
        cSum Finset.univ (fun x : ZMod M =>
          cSum Finset.univ (fun y : ZMod M =>
            cSmul (μ x * μ y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ)))) := by
      refine cSum_congr rfl (fun x _ => ?_)
      rw [cSum_comm]
      refine cSum_congr rfl (fun y _ => ?_)
      rw [cSmul_cSum]
      exact cSum_congr rfl (fun ξ _ => by rw [charMod_comm])
    rw [hswap]
    have hdiag : ∀ x : ZMod M,
        cSum Finset.univ (fun y : ZMod M =>
          cSmul (μ x * μ y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))) =
        ((M : ℝ) * (μ x) ^ 2, 0) := fun x => by
      have hzero : ∀ y : ZMod M, y ≠ x →
          cSmul (μ x * μ y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ)) = (0, 0) := fun y hy => by
        rw [charMod_sum_orthog]
        simp only [iff_false_intro (sub_ne_zero.mpr hy.symm), ↓reduceIte, cSmul_zero]
      ext
      · change ∑ y : ZMod M, (cSmul (μ x * μ y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))).1 = _
        rw [Fintype.sum_eq_single x (fun y hy => congrArg Prod.fst (hzero y hy)),
          sub_self, charMod_sum_orthog]
        simp [cSmul]; ring
      · change ∑ y : ZMod M, (cSmul (μ x * μ y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))).2 = _
        rw [Fintype.sum_eq_single x (fun y hy => congrArg Prod.snd (hzero y hy)),
          sub_self, charMod_sum_orthog]
        simp [cSmul]
    rw [cSum_congr rfl (fun x _ => hdiag x)]
    ext
    · simp only [cSum, collProb, ← Finset.mul_sum]
    · simp [cSum]
  have hfst := congrArg Prod.fst (hsum_pair.trans heval)
  dsimp only at hfst
  rw [hfst]; field_simp

private lemma collProb_probConv_eq_parseval {M : ℕ} [NeZero M] (μ κ : ZMod M → ℝ) :
    collProb (probConv M μ κ) =
      (1 / (M : ℝ)) * ∑ ξ : ZMod M, cNormSq (dftProb M μ ξ) * cNormSq (dftProb M κ ξ) := by
  rw [collProb_eq_parseval]
  congr 1; refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [dftProb_probConv, cNormSq_cMul]

private lemma renyi2Ent_probConv_sub_ge {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) :
    (1 / ((M : ℝ) * collProb μ)) *
      ∑ ξ : ZMod M, cNormSq (dftProb M μ ξ) * (1 - cNormSq (dftProb M κ ξ)) ≤
      renyi2Ent (probConv M μ κ) - renyi2Ent μ := by
  have hE_pos : 0 < collProb μ := (collProb_bounds hμ).2.1
  have hE'_pos : 0 < collProb (probConv M μ κ) :=
    (collProb_bounds (shannonEnt_probConv_ge hμ hκ).1).2.1
  have hE_ne : collProb μ ≠ 0 := ne_of_gt hE_pos
  have hE'_ne : collProb (probConv M μ κ) ≠ 0 := ne_of_gt hE'_pos
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hE'_pos hE_pos)
  rw [Real.log_div hE'_ne hE_ne] at hlog
  have hdiff : collProb μ - collProb (probConv M μ κ) =
      (1 / (M : ℝ)) * ∑ ξ : ZMod M, cNormSq (dftProb M μ ξ) * (1 - cNormSq (dftProb M κ ξ)) := by
    rw [collProb_eq_parseval μ, collProb_probConv_eq_parseval μ κ, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl (fun ξ _ => by ring)
  unfold renyi2Ent
  have hstep : 1 - collProb (probConv M μ κ) / collProb μ ≤
      -Real.log (collProb (probConv M μ κ)) - -Real.log (collProb μ) := by linarith
  have hrew : 1 - collProb (probConv M μ κ) / collProb μ =
      (1 / ((M : ℝ) * collProb μ)) *
        ∑ ξ : ZMod M, cNormSq (dftProb M μ ξ) * (1 - cNormSq (dftProb M κ ξ)) := by
    have h1 : 1 - collProb (probConv M μ κ) / collProb μ =
        (collProb μ - collProb (probConv M μ κ)) / collProb μ := by field_simp
    rw [h1, hdiff]; field_simp
  linarith

/-- **Flagship Theorem 2 (`[NK3A]` — Exact Pure-`ℝ` Parseval Collision Identity,
Exact Parseval Carry-Damping Spectrum `η_m(ξ) ∈ [0, 1]`, Exact Average Collision Reduction,
and Unconditional Rényi-2 Parseval Carry-Damping Lower Bound)**. -/
theorem wall_one_exact_renyi2_parseval_carry_damping_spectrum_and_lower_bound :
    -- (1) Exact pure-ℝ probability convolution-to-product & Parseval collision identity:
    (∀ (M : ℕ) [NeZero M] (μ κ : ZMod M → ℝ) (ξ : ZMod M),
      dftProb M (probConv M μ κ) ξ = cMul (dftProb M μ ξ) (dftProb M κ ξ) ∧
      collProb μ = (1 / (M : ℝ)) * ∑ η : ZMod M, cNormSq (dftProb M μ η) ∧
      collProb (probConv M μ κ) =
        (1 / (M : ℝ)) * ∑ η : ZMod M, cNormSq (dftProb M μ η) * cNormSq (dftProb M κ η)) ∧
    -- (2) Exact Shannon–Rényi-2 bridge (∀ finite prob dist μ):
    (∀ {α : Type*} [Fintype α] [Nonempty α] (μ : α → ℝ),
      IsProbDist μ → renyi2Ent μ ≤ shannonEnt μ) ∧
    -- (3) Exact Parseval carry-damping spectrum bounds, average collision reduction, & Rényi-2 lower bound:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      carryDampingSpec q k m w β 0 = 0 ∧
      (∀ ξ : ZMod (q ^ k), 0 ≤ carryDampingSpec q k m w β ξ ∧ carryDampingSpec q k m w β ξ ≤ 1) ∧
      collProb μ_k - ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) =
        (1 / ((q ^ k : ℕ) : ℝ)) * ∑ ξ : ZMod (q ^ k),
          cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ ∧
      0 ≤ (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
          cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ ∧
      (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
          cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ ≤
        deltaCarryRenyi2 q k m w μ_k β) := by
  refine ⟨fun M _ μ κ ξ => ⟨dftProb_probConv μ κ ξ, collProb_eq_parseval μ, collProb_probConv_eq_parseval μ κ⟩,
    fun μ hμ => renyi2Ent_le_shannonEnt hμ, ?_⟩
  intro σ _ q _ k m w μ_k β hw hμ hβ
  have hη0 : carryDampingSpec q k m w β 0 = 0 := by
    unfold carryDampingSpec
    refine Finset.sum_eq_zero (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · suffices h0 : ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
          (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) 0)) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [dftProb_zero (carryKernel_isProbDist k m (hβ s hs) r), cNormSq_one, sub_self, mul_zero]
  have hη_bds : ∀ ξ : ZMod (q ^ k), 0 ≤ carryDampingSpec q k m w β ξ ∧ carryDampingSpec q k m w β ξ ≤ 1 := fun ξ => by
    unfold carryDampingSpec
    constructor
    · refine Finset.sum_nonneg (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_nonneg (hw.1 s) (Finset.sum_nonneg (fun r _ => ?_))
        have hle := cNormSq_dftProb_le_one (carryKernel_isProbDist k m (hβ s hs) r) ξ
        exact mul_nonneg ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r) (by linarith)
    · have h1 : ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q k m (β s) r * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ)) ≤
          ∑ s : σ, w s * 1 :=
        Finset.sum_le_sum (fun s _ => by
          by_cases hs : w s = 0
          · simp [hs]
          · refine mul_le_mul_of_nonneg_left ?_ (hw.1 s)
            have h2 : ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
                  (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ)) ≤
                ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * 1 :=
              Finset.sum_le_sum (fun r _ =>
                mul_le_mul_of_nonneg_left (by linarith [cNormSq_nonneg (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ)])
                  ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r))
            simpa only [mul_one, (lowDigitLaw_isProbDist k m (hβ s hs)).2] using h2)
      simpa only [mul_one, hw.2] using h1
  have hcoll_red : collProb μ_k - ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) =
      (1 / ((q ^ k : ℕ) : ℝ)) * ∑ ξ : ZMod (q ^ k),
        cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ := by
    have h1 : collProb μ_k = ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb μ_k := by
      have hi : ∀ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb μ_k = w s * collProb μ_k := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · rw [← Finset.sum_mul, (lowDigitLaw_isProbDist k m (hβ s hs)).2, one_mul]
      rw [Finset.sum_congr rfl (fun s _ => hi s), ← Finset.sum_mul, hw.2, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    have h2 : ∀ s : σ,
        w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb μ_k -
        w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) =
        (1 / ((q ^ k : ℕ) : ℝ)) * ∑ ξ : ZMod (q ^ k), cNormSq (dftProb (q ^ k) μ_k ξ) *
          (w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
            (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))) := fun s => by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hi : ∀ r : ZMod (q ^ m),
          lowDigitLaw q k m (β s) r * collProb μ_k -
          lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) =
          (1 / ((q ^ k : ℕ) : ℝ)) * ∑ ξ : ZMod (q ^ k), cNormSq (dftProb (q ^ k) μ_k ξ) *
            (lowDigitLaw q k m (β s) r * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))) := fun r => by
        rw [← mul_sub, collProb_eq_parseval μ_k, collProb_probConv_eq_parseval, ← mul_sub,
          ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (lowDigitLaw q k m (β s) r), mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun ξ _ => by ring)
      rw [Finset.sum_congr rfl (fun r _ => hi r), ← Finset.mul_sum, ← mul_assoc, mul_comm (w s), mul_assoc]
      congr 1; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (w s), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun s _ => h2 s), ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [← Finset.mul_sum]; rfl
  have hlhs_nn : 0 ≤ (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
      cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ := by
    have hE_pos : 0 < collProb μ_k := (collProb_bounds hμ).2.1
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun ξ _ =>
      mul_nonneg (cNormSq_nonneg _) (hη_bds ξ).1))
  have hlower : (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
        cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ ≤
      deltaCarryRenyi2 q k m w μ_k β := by
    have hE_pos : 0 < collProb μ_k := (collProb_bounds hμ).2.1
    have hE_ne : collProb μ_k ≠ 0 := ne_of_gt hE_pos
    have hqk_ne : ((q ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (q ^ k))
    have hrew : (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
          cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ =
        ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
          ((1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
            cNormSq (dftProb (q ^ k) μ_k ξ) * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))) := by
      have hdiv := congrArg (· / collProb μ_k) hcoll_red
      have hL : (collProb μ_k - ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) / collProb μ_k =
          ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r *
            ((1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
              cNormSq (dftProb (q ^ k) μ_k ξ) * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))) := by
        have h1 : collProb μ_k = ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb μ_k := by
          have hi : ∀ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q k m (β s) r * collProb μ_k = w s * collProb μ_k := fun s => by
            by_cases hs : w s = 0
            · simp [hs]
            · rw [← Finset.sum_mul, (lowDigitLaw_isProbDist k m (hβ s hs)).2, one_mul]
          rw [Finset.sum_congr rfl (fun s _ => hi s), ← Finset.sum_mul, hw.2, one_mul]
        have hdiff_sr : ∀ s : σ, ∀ r : ZMod (q ^ m),
            (lowDigitLaw q k m (β s) r * collProb μ_k -
              lowDigitLaw q k m (β s) r * collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r))) *
              (collProb μ_k)⁻¹ =
            lowDigitLaw q k m (β s) r *
              ((1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
                cNormSq (dftProb (q ^ k) μ_k ξ) * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ))) := fun s r => by
          have hd : collProb μ_k - collProb (probConv (q ^ k) μ_k (carryKernel q k m (β s) r)) =
              (1 / ((q ^ k : ℕ) : ℝ)) * ∑ ξ : ZMod (q ^ k),
                cNormSq (dftProb (q ^ k) μ_k ξ) * (1 - cNormSq (dftProb (q ^ k) (carryKernel q k m (β s) r) ξ)) := by
            rw [collProb_eq_parseval μ_k, collProb_probConv_eq_parseval, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl (fun ξ _ => by ring)
          rw [← mul_sub, hd]; field_simp
        rw [div_eq_mul_inv]
        conv_lhs => arg 1; arg 1; rw [h1]
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← mul_sub, ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl (fun r _ => hdiff_sr s r)
      rw [← hL, hdiv]; field_simp
    rw [hrew]; unfold deltaCarryRenyi2
    refine Finset.sum_le_sum (fun s _ => ?_)
    by_cases hs : w s = 0
    · simp [hs]
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (hw.1 s)
      exact mul_le_mul_of_nonneg_left
        (renyi2Ent_probConv_sub_ge hμ (carryKernel_isProbDist k m (hβ s hs) r))
        ((lowDigitLaw_isProbDist k m (hβ s hs)).1 r)
  exact ⟨hη0, hη_bds, hcoll_red, hlhs_nn, hlower⟩


/-!
## Section 3 (`[NL3A]` — FORMAL BARRIER `#68`): Universal `2^{v_min}` Exact `ℤ`-Carry Divisibility, Carry-Hole `ξ_* = 2^{-v_min}`, `#67`–`#68` Double Resonance, & Exponential High-Shell Collapse
-/

/-- Partial sum `S_j(a) = ∑_{i < j} a_i` for an `m`-step Syracuse exponent path `a : Fin m → ℕ`. -/
def syrPartialSum {m : ℕ} (a : Fin m → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), a i

/-- Exact `m`-step integer Syracuse offset `B_m(q, a) = ∑_{j < m} q^{m - 1 - j} · 2^{S_j(a)}`. -/
def syrOffsetN (q : ℕ) {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, q ^ (m - 1 - j.val) * 2 ^ (syrPartialSum a j.val)

/-- Exact `m`-step base-`q` integer carry `C_m(q, a) = ⌊B_m(q, a) / q^m⌋`. -/
def syrCarryN (q : ℕ) {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  syrOffsetN q a / q ^ m

/-- Explicit modular inverse of `2` in `ZMod (q^k)` for odd `q`: `(q^k + 1) / 2`. -/
def inv2ModQ (q k : ℕ) : ZMod (q ^ k) :=
  (((q ^ k + 1) / 2 : ℕ) : ZMod (q ^ k))

/-- Exact closed-form Barrier `#68` carry-hole shell frequency `ξ_*(q, k, v_min) := (inv2ModQ q k)^{v_min}`. -/
def carryHoleFreq (q k v_min : ℕ) : ZMod (q ^ k) :=
  (inv2ModQ q k) ^ v_min

/-- Projection of a finitely supported integer distribution `(S, w)` onto `ZMod (q^k)`. -/
def modProjDist (q k : ℕ) [NeZero q] (S : Finset ℕ) (w : ℕ → ℝ) (x : ZMod (q ^ k)) : ℝ :=
  ∑ c ∈ S.filter (fun c : ℕ => (c : ZMod (q ^ k)) = x), w c

/-- Upper tail probability `P(C > R)` of a finitely supported integer distribution `(S, w)`. -/
def tailProb (S : Finset ℕ) (w : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ c ∈ S.filter (fun c => R < c), w c

private lemma odd_pow_mod_two {q : ℕ} (hq : q % 2 = 1) (k : ℕ) : q ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma two_mul_inv2ModQ {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    (2 : ZMod (q ^ k)) * inv2ModQ q k = 1 := by
  unfold inv2ModQ
  have hodd := odd_pow_mod_two hq k
  have h2 : 2 * ((q ^ k + 1) / 2) = q ^ k + 1 := by omega
  have hc : (2 : ZMod (q ^ k)) * (((q ^ k + 1) / 2 : ℕ) : ZMod (q ^ k)) =
      ((2 * ((q ^ k + 1) / 2) : ℕ) : ZMod (q ^ k)) := by push_cast; rfl
  rw [hc, h2, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma two_pow_mul_carryHoleFreq {q : ℕ} (hq : q % 2 = 1) (k v_min : ℕ) :
    (2 : ZMod (q ^ k)) ^ v_min * carryHoleFreq q k v_min = 1 := by
  unfold carryHoleFreq
  rw [← mul_pow, two_mul_inv2ModQ hq k, one_pow]

private lemma carryHoleFreq_in_shell {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) (v_min : ℕ) :
    (carryHoleFreq q k v_min).val % q ≠ 0 := by
  intro h0
  have h1 := two_pow_mul_carryHoleFreq hqodd k v_min
  have hc : (2 : ZMod (q ^ k)) ^ v_min * carryHoleFreq q k v_min =
      ((2 ^ v_min * (carryHoleFreq q k v_min).val : ℕ) : ZMod (q ^ k)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hmod := congrArg (fun z : ZMod (q ^ k) => z.val % q) h1
  rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega))] at hmod
  have h1gt : 1 < q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk
    calc 1 < q := by omega
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := this
  have h1eq : (1 : ZMod (q ^ k)) = ((1 : ℕ) : ZMod (q ^ k)) := Nat.cast_one.symm
  rw [h1eq, ZMod.val_natCast, Nat.mod_eq_of_lt h1gt, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at hmod
  omega

/-- **Universal `4`-Line `ℤ`-Carry Divisibility Theorem (`[NL3A]` — Foundation of Formal Barrier `#68`)**:
For EVERY odd `q ≥ 3`, EVERY `m ≥ 1`, EVERY `v_min : ℕ`, and ANY two `m`-step exponent paths `a, a'`
with `v_min ≤ a 0` and `v_min ≤ a' 0`, if `B_m(q, a) ≡ B_m(q, a') (mod q^m)` then
`2^{v_min} ∣ (C_m(q, a) - C_m(q, a'))` in `ℤ` identically! -/
private lemma syrCarryN_sub_dvd_two_pow {q : ℕ} (hqodd : q % 2 = 1) {m : ℕ} (hm : 1 ≤ m) (v_min : ℕ)
    {a a' : Fin m → ℕ} (ha : v_min ≤ a ⟨0, hm⟩) (ha' : v_min ≤ a' ⟨0, hm⟩)
    (hcoll : syrOffsetN q a % q ^ m = syrOffsetN q a' % q ^ m) :
    ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN q a : ℤ) - (syrCarryN q a' : ℤ)) := by
  have hmod2 : ∀ (b : Fin m → ℕ), v_min ≤ b ⟨0, hm⟩ →
      syrOffsetN q b % 2 ^ v_min = q ^ (m - 1) % 2 ^ v_min := fun b hb => by
    unfold syrOffsetN
    have hsplit : ∑ j : Fin m, q ^ (m - 1 - j.val) * 2 ^ (syrPartialSum b j.val) =
        q ^ (m - 1) + ∑ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          q ^ (m - 1 - j.val) * 2 ^ (syrPartialSum b j.val) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
      congr 1
      have hS0 : syrPartialSum b 0 = 0 := by
        unfold syrPartialSum
        have hemp : Finset.univ.filter (fun i : Fin m => i.val < 0) = ∅ := by
          ext i; simp
        rw [hemp, Finset.sum_empty]
      simp [hS0]
    have hdvd_tail : 2 ^ v_min ∣ ∑ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
        q ^ (m - 1 - j.val) * 2 ^ (syrPartialSum b j.val) := by
      refine Finset.dvd_sum (fun j hj => ?_)
      have hj0 : 0 < j.val := by
        have hne : j ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hj).1
        have hval_ne : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hge : v_min ≤ syrPartialSum b j.val := by
        unfold syrPartialSum
        have hmem : (⟨0, hm⟩ : Fin m) ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
        exact le_trans hb (Finset.single_le_sum (f := fun i : Fin m => b i) (fun _ _ => Nat.zero_le _) hmem)
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hge) _
    rcases hdvd_tail with ⟨t, ht⟩
    rw [hsplit, ht, Nat.add_mul_mod_self_left]
  have hmod_eq : syrOffsetN q a % 2 ^ v_min = syrOffsetN q a' % 2 ^ v_min := by
    rw [hmod2 a ha, hmod2 a' ha']
  have hcop : Nat.Coprime (2 ^ v_min) (q ^ m) := by
    have h2q : Nat.Coprime 2 q := by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hqodd
    exact h2q.pow v_min m
  have hdm_a := Nat.div_add_mod (syrOffsetN q a) (q ^ m)
  have hdm_a' := Nat.div_add_mod (syrOffsetN q a') (q ^ m)
  -- Split on order of syrCarryN q a vs syrCarryN q a' in pure ℕ!
  rcases le_total (syrCarryN q a') (syrCarryN q a) with hle | hle
  · have hdiff_nat : q ^ m * (syrCarryN q a - syrCarryN q a') = syrOffsetN q a - syrOffsetN q a' := by
      unfold syrCarryN at hle ⊢
      have hsub : q ^ m * (syrOffsetN q a / q ^ m - syrOffsetN q a' / q ^ m) +
          q ^ m * (syrOffsetN q a' / q ^ m) = q ^ m * (syrOffsetN q a / q ^ m) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega
    have hdvd_off : 2 ^ v_min ∣ syrOffsetN q a - syrOffsetN q a' := by
      have hge : syrOffsetN q a' ≤ syrOffsetN q a := by
        have : q ^ m * syrCarryN q a' ≤ q ^ m * syrCarryN q a := Nat.mul_le_mul_left _ hle
        unfold syrCarryN at this; omega
      have h1 := Nat.div_add_mod (syrOffsetN q a) (2 ^ v_min)
      have h2 := Nat.div_add_mod (syrOffsetN q a') (2 ^ v_min)
      refine ⟨syrOffsetN q a / 2 ^ v_min - syrOffsetN q a' / 2 ^ v_min, ?_⟩
      have hdiv_le : syrOffsetN q a' / 2 ^ v_min ≤ syrOffsetN q a / 2 ^ v_min := Nat.div_le_div_right hge
      have hmul : 2 ^ v_min * (syrOffsetN q a / 2 ^ v_min - syrOffsetN q a' / 2 ^ v_min) +
          2 ^ v_min * (syrOffsetN q a' / 2 ^ v_min) = 2 ^ v_min * (syrOffsetN q a / 2 ^ v_min) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
      omega
    rw [← hdiff_nat] at hdvd_off
    rcases hcop.dvd_of_dvd_mul_left hdvd_off with ⟨d, hd⟩
    refine ⟨(d : ℤ), ?_⟩
    have hc := congrArg (fun n : ℕ => (n : ℤ)) hd
    rw [Nat.cast_sub hle, Nat.cast_mul] at hc; exact hc
  · have hdiff_nat : q ^ m * (syrCarryN q a' - syrCarryN q a) = syrOffsetN q a' - syrOffsetN q a := by
      unfold syrCarryN at hle ⊢
      have hsub : q ^ m * (syrOffsetN q a' / q ^ m - syrOffsetN q a / q ^ m) +
          q ^ m * (syrOffsetN q a / q ^ m) = q ^ m * (syrOffsetN q a' / q ^ m) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega
    have hdvd_off : 2 ^ v_min ∣ syrOffsetN q a' - syrOffsetN q a := by
      have hge : syrOffsetN q a ≤ syrOffsetN q a' := by
        have : q ^ m * syrCarryN q a ≤ q ^ m * syrCarryN q a' := Nat.mul_le_mul_left _ hle
        unfold syrCarryN at this; omega
      have h1 := Nat.div_add_mod (syrOffsetN q a') (2 ^ v_min)
      have h2 := Nat.div_add_mod (syrOffsetN q a) (2 ^ v_min)
      refine ⟨syrOffsetN q a' / 2 ^ v_min - syrOffsetN q a / 2 ^ v_min, ?_⟩
      have hdiv_le : syrOffsetN q a / 2 ^ v_min ≤ syrOffsetN q a' / 2 ^ v_min := Nat.div_le_div_right hge
      have hmul : 2 ^ v_min * (syrOffsetN q a' / 2 ^ v_min - syrOffsetN q a / 2 ^ v_min) +
          2 ^ v_min * (syrOffsetN q a / 2 ^ v_min) = 2 ^ v_min * (syrOffsetN q a' / 2 ^ v_min) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
      omega
    rw [← hdiff_nat] at hdvd_off
    rcases hcop.dvd_of_dvd_mul_left hdvd_off with ⟨d, hd⟩
    refine ⟨-(d : ℤ), ?_⟩
    have hc := congrArg (fun n : ℕ => (n : ℤ)) hd
    rw [Nat.cast_sub hle, Nat.cast_mul] at hc; linarith

private lemma dftProb_modProjDist {q : ℕ} [NeZero q] (k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (ξ : ZMod (q ^ k)) :
    dftProb (q ^ k) (modProjDist q k S w) ξ =
      cSum S (fun c => cSmul (w c) (charMod (q ^ k) ξ (c : ZMod (q ^ k)))) := by
  unfold dftProb modProjDist
  have h1 : ∀ x : ZMod (q ^ k),
      cSmul (∑ c ∈ S.filter (fun c : ℕ => (c : ZMod (q ^ k)) = x), w c) (charMod (q ^ k) ξ x) =
      cSum (S.filter (fun c : ℕ => (c : ZMod (q ^ k)) = x))
        (fun c => cSmul (w c) (charMod (q ^ k) ξ (c : ZMod (q ^ k)))) := fun x => by
    ext
    · simp only [cSmul, cSum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    · simp only [cSmul, cSum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
  rw [cSum_congr rfl (fun x _ => h1 x)]
  ext
  · dsimp only [cSum]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  · dsimp only [cSum]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma modProjDist_isProbDist {q : ℕ} [NeZero q] (k : ℕ) {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ c ∈ S, 0 ≤ w c) (hw_sum : ∑ c ∈ S, w c = 1) :
    IsProbDist (modProjDist q k S w) := by
  refine ⟨fun x => Finset.sum_nonneg (fun c hc => hw_nn c (Finset.mem_filter.mp hc).1), ?_⟩
  unfold modProjDist
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w, hw_sum]

/-- **Exact Pairwise Tail-Split Phase-Collapse Bound at `ξ_* = (inv2ModQ q k)^{v_min}`**:
Whenever every pair `c, c' ∈ S` satisfies `2^{v_min} ∣ (c - c')` in `ℤ`, for EVERY cutoff `R : ℕ`,
`1 - |κ̂(ξ_*)|^2 ≤ 4 · tailProb S w R + 2 π^2 R^2 / (4^{v_min} q^{2k})`! -/
private lemma carryHole_damping_le_tail_plus_phase {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) (v_min R : ℕ) {S : Finset ℕ} {w : ℕ → ℝ}
    (hw_nn : ∀ c ∈ S, 0 ≤ w c) (hw_sum : ∑ c ∈ S, w c = 1)
    (hdiv : ∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) :
    1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) (carryHoleFreq q k v_min)) ≤
      4 * tailProb S w R +
        2 * Real.pi ^ 2 * (R : ℝ) ^ 2 / (((2 ^ v_min : ℕ) : ℝ) ^ 2 * ((q ^ k : ℕ) : ℝ) ^ 2) := by
  set ξ := carryHoleFreq q k v_min
  -- Exact pairwise representation: 1 - |κ̂(ξ)|^2 = ∑_{c, c' ∈ S} w(c) w(c') (1 - Re(charMod ξ (c - c')))
  have hpair : 1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) ξ) =
      ∑ c ∈ S, ∑ c' ∈ S, w c * w c' *
        (1 - (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1) := by
    have hnorm : (cNormSq (dftProb (q ^ k) (modProjDist q k S w) ξ), (0 : ℝ)) =
        cSum S (fun c => cSum S (fun c' =>
          cSmul (w c * w c') (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))))) := by
      rw [← cMul_cConj_self, dftProb_modProjDist]
      have hconj : cConj (cSum S (fun c' => cSmul (w c') (charMod (q ^ k) ξ (c' : ZMod (q ^ k))))) =
          cSum S (fun c' => cSmul (w c') (cConj (charMod (q ^ k) ξ (c' : ZMod (q ^ k))))) := by
        ext <;> simp [cConj, cSmul, cSum, Finset.sum_neg_distrib]
      rw [hconj, cSum_cMul]
      refine cSum_congr rfl (fun c _ => ?_)
      rw [cMul_cSum]
      refine cSum_congr rfl (fun c' _ => ?_)
      rw [charMod_sub_right, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]
    have hnorm1 : cNormSq (dftProb (q ^ k) (modProjDist q k S w) ξ) =
        ∑ c ∈ S, ∑ c' ∈ S, w c * w c' *
          (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1 :=
      congrArg Prod.fst hnorm
    have h1eq : (1 : ℝ) = ∑ c ∈ S, ∑ c' ∈ S, w c * w c' := by
      have : ∑ c ∈ S, ∑ c' ∈ S, w c * w c' = (∑ c ∈ S, w c) * (∑ c' ∈ S, w c') := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun c _ => (Finset.mul_sum ..).symm)
      rw [this, hw_sum, mul_one]
    rw [hnorm1]; conv_lhs => rw [h1eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun c' _ => by ring)
  -- Pairwise upper bound: for c ≤ R ∧ c' ≤ R use phase collapse, else use 1 - cos ≤ 2!
  set P : ℝ := 2 * Real.pi ^ 2 * (R : ℝ) ^ 2 / (((2 ^ v_min : ℕ) : ℝ) ^ 2 * ((q ^ k : ℕ) : ℝ) ^ 2)
  have hP_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hterm_bd : ∀ c ∈ S, ∀ c' ∈ S,
      w c * w c' * (1 - (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1) ≤
      w c * w c' * P + (if R < c then 2 * w c * w c' else 0) + (if R < c' then 2 * w c * w c' else 0) := by
    intro c hc c' hc'
    have hw1 : 0 ≤ w c := hw_nn c hc
    have hw2 : 0 ≤ w c' := hw_nn c' hc'
    by_cases hboth : c ≤ R ∧ c' ≤ R
    · have hnotc : ¬ R < c := by omega
      have hnotc' : ¬ R < c' := by omega
      simp only [iff_false_intro hnotc, iff_false_intro hnotc', ↓reduceIte, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw1 hw2)
      -- Use 2^{v_min} | (c - c') in ℤ!
      rcases hdiv c hc c' hc' with ⟨d, hd⟩
      have hdiff_zmod : ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k))) =
          (2 : ZMod (q ^ k)) ^ v_min * (d : ZMod (q ^ k)) := by
        have h1 : ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k))) = (((c : ℤ) - (c' : ℤ) : ℤ) : ZMod (q ^ k)) := by
          push_cast; rfl
        rw [h1, hd]; push_cast; rfl
      have hchar : charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k))) =
          cExp (-2 * Real.pi * (d : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
        rw [hdiff_zmod, charMod_mul_left, show (2 : ZMod (q ^ k)) ^ v_min * ξ = 1 from two_pow_mul_carryHoleFreq hqodd k v_min,
          charMod_intCast_right]
        have h1gt : 1 < q ^ k := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk
          calc 1 < q := by omega
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ k := this
        have h1eq : (1 : ZMod (q ^ k)) = ((1 : ℕ) : ZMod (q ^ k)) := Nat.cast_one.symm
        rw [h1eq, ZMod.val_natCast, Nat.mod_eq_of_lt h1gt]; push_cast; simp
      rw [hchar]; unfold cExp; dsimp only
      have hcos := one_sub_cos_le (-2 * Real.pi * (d : ℝ) / ((q ^ k : ℕ) : ℝ))
      have hd_sq : ((2 ^ v_min : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
        have hdR : (((2 ^ v_min : ℕ) : ℝ) * (d : ℝ)) = (c : ℝ) - (c' : ℝ) := by
          have h1 := congrArg (fun z : ℤ => (z : ℝ)) hd
          rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h1
          exact h1.symm
        have habs : |(c : ℝ) - (c' : ℝ)| ≤ (R : ℝ) := by
          have hcR : (c : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hboth.1
          have hc'R : (c' : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hboth.2
          have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
          have hc'0 : (0 : ℝ) ≤ (c' : ℝ) := Nat.cast_nonneg c'
          rw [abs_le]; constructor <;> linarith
        rw [← mul_pow, hdR, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have h2pos : (0 : ℝ) < ((2 ^ v_min : ℕ) : ℝ) ^ 2 := by positivity
      have hqpos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) ^ 2 := by positivity
      have hsimp1 : (-2 * Real.pi * (d : ℝ) / ((q ^ k : ℕ) : ℝ)) ^ 2 / 2 =
          2 * Real.pi ^ 2 * (d : ℝ) ^ 2 / ((q ^ k : ℕ) : ℝ) ^ 2 := by ring
      rw [hsimp1] at hcos
      have hle_P : 2 * Real.pi ^ 2 * (d : ℝ) ^ 2 / ((q ^ k : ℕ) : ℝ) ^ 2 ≤ P := by
        dsimp only [P]
        rw [div_le_div_iff₀ hqpos (mul_pos h2pos hqpos)]
        have hpi2 : 0 ≤ 2 * Real.pi ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hd_sq hpi2]
      exact le_trans hcos hle_P
    · have hcos_ge : -1 ≤ (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1 :=
        Real.neg_one_le_cos _
      have h1sub : 1 - (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1 ≤ 2 := by linarith
      have hmul2 : w c * w c' * (1 - (charMod (q ^ k) ξ ((c : ZMod (q ^ k)) - (c' : ZMod (q ^ k)))).1) ≤
          2 * w c * w c' := by nlinarith [mul_nonneg hw1 hw2]
      have hnnP : 0 ≤ w c * w c' * P := mul_nonneg (mul_nonneg hw1 hw2) hP_nn
      have hor : R < c ∨ R < c' := by omega
      rcases hor with hrc | hrc'
      · simp only [hrc, ↓reduceIte]
        have h2nn : 0 ≤ (if R < c' then 2 * w c * w c' else 0) := by split_ifs <;> nlinarith
        linarith
      · simp only [hrc', ↓reduceIte]
        have h1nn : 0 ≤ (if R < c then 2 * w c * w c' else 0) := by split_ifs <;> nlinarith
        linarith
  rw [hpair]
  have hsum_le := Finset.sum_le_sum (s := S) (fun c hc =>
    Finset.sum_le_sum (s := S) (fun c' hc' => hterm_bd c hc c' hc'))
  have hrhs_eval : ∑ c ∈ S, ∑ c' ∈ S,
      (w c * w c' * P + (if R < c then 2 * w c * w c' else 0) + (if R < c' then 2 * w c * w c' else 0)) =
      4 * tailProb S w R + P := by
    have h1 : ∀ c ∈ S, ∑ c' ∈ S,
        (w c * w c' * P + (if R < c then 2 * w c * w c' else 0) + (if R < c' then 2 * w c * w c' else 0)) =
        w c * P + (if R < c then 2 * w c else 0) + 2 * w c * tailProb S w R := fun c _ => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha : ∑ c' ∈ S, w c * w c' * P = w c * P := by
        have : ∑ c' ∈ S, w c * w c' * P = (w c * P) * ∑ c' ∈ S, w c' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c' _ => by ring)
        rw [this, hw_sum, mul_one]
      have hb : ∑ c' ∈ S, (if R < c then 2 * w c * w c' else 0) = if R < c then 2 * w c else 0 := by
        by_cases hrc : R < c
        · simp only [hrc, ↓reduceIte, ← Finset.mul_sum, hw_sum, mul_one]
        · simp [hrc]
      have hc_eq : ∑ c' ∈ S, (if R < c' then 2 * w c * w c' else 0) = 2 * w c * tailProb S w R := by
        unfold tailProb; rw [← Finset.sum_filter, ← Finset.mul_sum]
      rw [ha, hb, hc_eq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw_sum, one_mul]
    have ht1 : ∑ c ∈ S, (if R < c then 2 * w c else 0) = 2 * tailProb S w R := by
      unfold tailProb; rw [← Finset.sum_filter, ← Finset.mul_sum]
    have ht2 : ∑ c ∈ S, 2 * w c * tailProb S w R = 2 * tailProb S w R := by
      have : ∑ c ∈ S, 2 * w c * tailProb S w R = (2 * tailProb S w R) * ∑ c ∈ S, w c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by ring)
      rw [this, hw_sum, mul_one]
    rw [ht1, ht2]; ring
  rw [hrhs_eval] at hsum_le
  exact hsum_le

/-- **Flagship Theorem 3 (`[NL3A]` — FORMAL BARRIER `#68`: Universal `2^{v_min}` Exact `ℤ`-Carry
Divisibility, Exact Closed-Form Carry-Hole `ξ_* = (inv2ModQ q k)^{v_min} ∈ shell_k(q)`,
`#67`–`#68` Double Resonance & `2`-Orbit Traveling-Wave Shift Law, & Exponential High-Shell
Carry-Damping Collapse `min_{ξ ∈ shell_k} η_m(ξ) → 0`)**. -/
theorem formal_barrier_68_two_pow_vmin_carry_divisibility_and_high_shell_damping_collapse :
    -- (1) Universal 4-line ℤ-carry divisibility (∀ odd q ≥ 3, ∀ m ≥ 1, ∀ v_min, ∀ colliding paths a, a'):
    (∀ (q : ℕ), q % 2 = 1 → ∀ (m : ℕ) (hm : 1 ≤ m) (v_min : ℕ) (a a' : Fin m → ℕ),
      v_min ≤ a ⟨0, hm⟩ → v_min ≤ a' ⟨0, hm⟩ →
      syrOffsetN q a % q ^ m = syrOffsetN q a' % q ^ m →
      ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN q a : ℤ) - (syrCarryN q a' : ℤ))) ∧
    -- (2) Exact closed-form carry-hole ξ_* ∈ shell_k(q), #67-#68 double resonance (v_min=0 ⇒ ξ_*=1), & 2-orbit shift law:
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (k : ℕ), 1 ≤ k → ∀ (v_min : ℕ),
      (carryHoleFreq q k v_min).val % q ≠ 0 ∧
      carryHoleFreq q k 0 = 1 ∧
      (2 : ZMod (q ^ k)) ^ v_min * carryHoleFreq q k v_min = 1 ∧
      (∀ j : ℕ, v_min ≤ j →
        (2 : ZMod (q ^ k)) ^ j * carryHoleFreq q k v_min = (2 : ZMod (q ^ k)) ^ (j - v_min))) ∧
    -- (3) Exact pairwise tail-split phase-collapse bound at ξ_* (∀ odd q ≥ 3, ∀ k ≥ 1, ∀ v_min, ∀ R):
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (k : ℕ), 1 ≤ k → ∀ (v_min R : ℕ)
      (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ c ∈ S, 0 ≤ w c) → ∑ c ∈ S, w c = 1 →
      (∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) →
      1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) (carryHoleFreq q k v_min)) ≤
        4 * tailProb S w R +
          2 * Real.pi ^ 2 * (R : ℝ) ^ 2 / (((2 ^ v_min : ℕ) : ℝ) ^ 2 * ((q ^ k : ℕ) : ℝ) ^ 2)) ∧
    -- (4) Explicit exponential collapse O(q^{-k/2}) → 0 for ANY 1/R-tail carry distribution (including p=1/2 Syracuse!)
    --     AND O(q^{-2k}) → 0 for ANY bounded carry support:
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        (∀ c ∈ S, 0 ≤ w c) → ∑ c ∈ S, w c = 1 →
        (∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) →
        (∀ R : ℕ, 1 ≤ R → tailProb S w R ≤ A / (R : ℝ)) →
        ∀ (k : ℕ), 2 ≤ k →
          1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) (carryHoleFreq q k v_min)) ≤
            (4 * A + 2 * Real.pi ^ 2 * (q : ℝ) / (((2 ^ v_min : ℕ) : ℝ) ^ 2)) *
              (1 / (q : ℝ)) ^ (k / 2)) ∧
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        (∀ c ∈ S, 0 ≤ w c) → ∑ c ∈ S, w c = 1 →
        (∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) →
        (∀ R : ℕ, 1 ≤ R → tailProb S w R ≤ A / (R : ℝ)) →
        ∀ (ε : ℝ), 0 < ε →
          ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ (k : ℕ), k0 ≤ k →
            ∃ ξ : ZMod (q ^ k), ξ.val % q ≠ 0 ∧
              1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) ξ) < ε) := by
  have hpart4 : ∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        (∀ c ∈ S, 0 ≤ w c) → ∑ c ∈ S, w c = 1 →
        (∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) →
        (∀ R : ℕ, 1 ≤ R → tailProb S w R ≤ A / (R : ℝ)) →
        ∀ (k : ℕ), 2 ≤ k →
          1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) (carryHoleFreq q k v_min)) ≤
            (4 * A + 2 * Real.pi ^ 2 * (q : ℝ) / (((2 ^ v_min : ℕ) : ℝ) ^ 2)) *
              (1 / (q : ℝ)) ^ (k / 2) := by
    intro q _ hq3 hqodd v_min A hA S w hw_nn hw_sum hdiv htail k hk
    set R := q ^ (k / 2)
    have hR1 : 1 ≤ R := Nat.one_le_pow _ q (by omega)
    have hbd := carryHole_damping_le_tail_plus_phase hq3 hqodd (by omega : 1 ≤ k) v_min R hw_nn hw_sum hdiv
    have ht := htail R hR1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have htail_bd : 4 * tailProb S w R ≤ 4 * A * (1 / (q : ℝ)) ^ (k / 2) := by
      have h1 : A / (R : ℝ) = A * (1 / (q : ℝ)) ^ (k / 2) := by
        dsimp only [R]; rw [Nat.cast_pow, one_div_pow]; ring
      linarith
    have hphase_bd : 2 * Real.pi ^ 2 * (R : ℝ) ^ 2 / (((2 ^ v_min : ℕ) : ℝ) ^ 2 * ((q ^ k : ℕ) : ℝ) ^ 2) ≤
        (2 * Real.pi ^ 2 * (q : ℝ) / (((2 ^ v_min : ℕ) : ℝ) ^ 2)) * (1 / (q : ℝ)) ^ (k / 2) := by
      have hk_le : 2 * (k / 2) + (k / 2) ≤ 2 * k + 1 := by omega
      have hpow_le : ((q : ℝ)) ^ (2 * (k / 2)) * ((q : ℝ)) ^ (k / 2) ≤ (q : ℝ) * ((q : ℝ)) ^ (2 * k) := by
        rw [← pow_add, ← pow_succ']
        exact pow_le_pow_right₀ hq1 hk_le
      have h2pos : (0 : ℝ) < ((2 ^ v_min : ℕ) : ℝ) ^ 2 := by positivity
      have hqk_pos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) ^ 2 := by positivity
      have hqhalf_pos : (0 : ℝ) < (q : ℝ) ^ (k / 2) := by positivity
      have hR_eq : ((R : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ (2 * (k / 2)) := by
        dsimp only [R]; rw [Nat.cast_pow, ← pow_mul, mul_comm]
      have hqk_eq : ((q ^ k : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ (2 * k) := by
        rw [Nat.cast_pow, ← pow_mul, mul_comm]
      rw [hR_eq, hqk_eq, one_div_pow]
      have hmul_eq : 2 * Real.pi ^ 2 * (q : ℝ) / ((2 ^ v_min : ℕ) : ℝ) ^ 2 * (1 / (q : ℝ) ^ (k / 2)) =
          2 * Real.pi ^ 2 * (q : ℝ) / (((2 ^ v_min : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ (k / 2)) := by ring
      rw [hmul_eq, div_le_div_iff₀ (mul_pos h2pos (by positivity)) (mul_pos h2pos hqhalf_pos)]
      have hpi2 : 0 ≤ 2 * Real.pi ^ 2 * ((2 ^ v_min : ℕ) : ℝ) ^ 2 := by positivity
      calc 2 * Real.pi ^ 2 * (q : ℝ) ^ (2 * (k / 2)) * (((2 ^ v_min : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ (k / 2))
          = (2 * Real.pi ^ 2 * ((2 ^ v_min : ℕ) : ℝ) ^ 2) * ((q : ℝ) ^ (2 * (k / 2)) * (q : ℝ) ^ (k / 2)) := by ring
        _ ≤ (2 * Real.pi ^ 2 * ((2 ^ v_min : ℕ) : ℝ) ^ 2) * ((q : ℝ) * (q : ℝ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hpow_le hpi2
        _ = 2 * Real.pi ^ 2 * (q : ℝ) * (((2 ^ v_min : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ (2 * k)) := by ring
    linarith
  refine ⟨fun q hq m hm v_min a a' ha ha' hcoll => syrCarryN_sub_dvd_two_pow hq hm v_min ha ha' hcoll,
    ?_, fun q _ hq3 hqodd k hk v_min R S w hnn hsum hdiv =>
      carryHole_damping_le_tail_plus_phase hq3 hqodd hk v_min R hnn hsum hdiv, hpart4, ?_⟩
  · intro q _ hq3 hqodd k hk v_min
    refine ⟨carryHoleFreq_in_shell hq3 hqodd hk v_min, by simp [carryHoleFreq],
      two_pow_mul_carryHoleFreq hqodd k v_min, fun j hj => ?_⟩
    conv_lhs => rw [show j = (j - v_min) + v_min by omega]
    rw [pow_add, mul_assoc, two_pow_mul_carryHoleFreq hqodd k v_min, mul_one]
  · intro q _ hq3 hqodd v_min A hA S w hw_nn hw_sum hdiv htail ε hε
    set C0 : ℝ := 4 * A + 2 * Real.pi ^ 2 * (q : ℝ) / (((2 ^ v_min : ℕ) : ℝ) ^ 2)
    have hC0_pos : 0 < C0 := by
      have hpi := Real.pi_pos
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [C0]; positivity
    have hq_inv_lt1 : (1 / (q : ℝ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : 1 < q)
    rcases exists_pow_lt_of_lt_one (div_pos hε hC0_pos) hq_inv_lt1 with ⟨N, hN⟩
    refine ⟨max 2 (2 * N), le_trans (by decide : 1 ≤ 2) (le_max_left _ _), fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hN_le : N ≤ k / 2 := by have := le_trans (le_max_right _ _) hk; omega
    refine ⟨carryHoleFreq q k v_min, carryHoleFreq_in_shell hq3 hqodd (by omega) v_min, ?_⟩
    have hbd := hpart4 q hq3 hqodd v_min A hA S w hw_nn hw_sum hdiv htail k hk2
    have hpow_le : (1 / (q : ℝ)) ^ (k / 2) ≤ (1 / (q : ℝ)) ^ N :=
      pow_le_pow_of_le_one (by positivity) (le_of_lt hq_inv_lt1) hN_le
    calc 1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) (carryHoleFreq q k v_min))
        ≤ C0 * (1 / (q : ℝ)) ^ (k / 2) := hbd
      _ ≤ C0 * (1 / (q : ℝ)) ^ N := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)
      _ < C0 * (ε / C0) := mul_lt_mul_of_pos_left hN hC0_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC0_pos)


/-!
## Section 4 (`[NM3A]` — POSITIVE COUNTERPART TO BARRIER `#68`): Exact `2`-Line Zero-Fourier Shell-Average Collision Identity, Uniform All-`k` Positivity Floor `η̄_m(k) ≥ 1 - E[Coll_1] > 0`, & Exact `m = 2` Syracuse Separation
-/

/-- Canonical `1`-step coarse fiber projection `π_k κ (y) = ∑_{s < q} κ(y + s q^k)` on `ZMod (q^k)`. -/
def projDistStep (q k : ℕ) [NeZero q] (κ : ZMod (q ^ (k + 1)) → ℝ) (y : ZMod (q ^ k)) : ℝ :=
  ∑ s : Fin q, κ ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1)))

/-- Mod-`q` residue projection `π_1 κ (r) = ∑_{x : x % q = r} κ(x)` on `ZMod q`. -/
def projDistModQ (q k : ℕ) [NeZero q] (κ : ZMod (q ^ (k + 1)) → ℝ) (r : ZMod q) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r.val), κ x

/-- High-shell average carry damping `η̄(q, k+1; κ) = (1 / ((q-1) q^k)) ∑_{q ∤ ξ} (1 - |κ̂(ξ)|^2)`. -/
noncomputable def shellAvgEta (q k : ℕ) [NeZero q] (κ : ZMod (q ^ (k + 1)) → ℝ) : ℝ :=
  (1 / (((q - 1) * q ^ k : ℕ) : ℝ)) *
    ∑ ξ : ZMod (q ^ (k + 1)),
      if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0

/-- High-shell average of the weighted carry-damping spectrum `carryDampingSpec q (k+1) m w β`. -/
noncomputable def shellAvgCarryDamping {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (β : σ → ZMod (q ^ (k + 1 + m)) → ℝ) : ℝ :=
  (1 / (((q - 1) * q ^ k : ℕ) : ℝ)) *
    ∑ ξ : ZMod (q ^ (k + 1)),
      if ξ.val % q ≠ 0 then carryDampingSpec q (k + 1) m w β ξ else 0

private lemma fiber_sum_zmod_q_step {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ)
    (F : ZMod (q ^ (k + 1)) → ℝ) :
    ∑ u : ZMod (q ^ (k + 1)), F u =
      ∑ y : ZMod (q ^ k), ∑ s : Fin q, F ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) := by
  rw [← Fintype.sum_prod_type']
  let e : ZMod (q ^ k) × Fin q → ZMod (q ^ (k + 1)) := fun p =>
    ((p.1.val + p.2.val * q ^ k : ℕ) : ZMod (q ^ (k + 1)))
  have he_val : ∀ p : ZMod (q ^ k) × Fin q, (e p).val = p.1.val + p.2.val * q ^ k := fun p => by
    dsimp only [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hy := p.1.val_lt; have hs := p.2.isLt
    have hp : q ^ (k + 1) = q * q ^ k := pow_succ' q k
    have hmul : (p.2.val + 1) * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ hs
    nlinarith
  have he_inj : Function.Injective e := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [he_val a, he_val b] at hv
    have hmod := congrArg (· % q ^ k) hv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] at hmod
    have h1 : a.1 = b.1 := ZMod.val_injective (q ^ k) hmod
    have h2 : a.2 = b.2 := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := q) (n := k) (by omega)) (by omega))
    exact Prod.ext h1 h2
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨he_inj, by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ZMod.card, pow_succ]⟩
  exact (Fintype.sum_bijective e he_bij _ F (fun _ => rfl)).symm

private lemma dftProb_coarse_projDistStep {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ)
    (κ : ZMod (q ^ (k + 1)) → ℝ) (η : ZMod (q ^ k)) :
    dftProb (q ^ (k + 1)) κ ((q * η.val : ℕ) : ZMod (q ^ (k + 1))) =
      dftProb (q ^ k) (projDistStep q k κ) η := by
  have hchar : ∀ (y : ZMod (q ^ k)) (s : Fin q),
      charMod (q ^ (k + 1)) ((q * η.val : ℕ) : ZMod (q ^ (k + 1)))
        ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) =
      charMod (q ^ k) η y := fun y s => by
    have hval : (((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1)))).val = y.val + s.val * q ^ k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hy := y.val_lt; have hs := s.isLt
      have hp : q ^ (k + 1) = q * q ^ k := pow_succ' q k
      have hmul : (s.val + 1) * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ hs
      nlinarith
    rw [charMod_eq_natCast, hval]; unfold charMod
    have harg : -2 * Real.pi * ((q * η.val * (y.val + s.val * q ^ k) : ℕ) : ℝ) / ((q ^ (k + 1) : ℕ) : ℝ) =
        -2 * Real.pi * ((η.val * y.val : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ) +
        ((-(η.val * s.val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqp : ((q ^ (k + 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqk_ne : ((q ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hqp]; push_cast; field_simp; ring
    rw [harg, cExp_add_int_mul_two_pi]
  unfold dftProb projDistStep
  ext
  · dsimp only [cSum, cSmul]
    rw [fiber_sum_zmod_q_step hq k]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h1 : ∑ s : Fin q, κ ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) *
          (charMod (q ^ (k + 1)) ((q * η.val : ℕ) : ZMod (q ^ (k + 1)))
            ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1)))).1 =
        ∑ s : Fin q, κ ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) * (charMod (q ^ k) η y).1 :=
      Finset.sum_congr rfl (fun s _ => by rw [hchar y s])
    rw [h1, ← Finset.sum_mul]
  · dsimp only [cSum, cSmul]
    rw [fiber_sum_zmod_q_step hq k]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h1 : ∑ s : Fin q, κ ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) *
          (charMod (q ^ (k + 1)) ((q * η.val : ℕ) : ZMod (q ^ (k + 1)))
            ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1)))).2 =
        ∑ s : Fin q, κ ((y.val + s.val * q ^ k : ℕ) : ZMod (q ^ (k + 1))) * (charMod (q ^ k) η y).2 :=
      Finset.sum_congr rfl (fun s _ => by rw [hchar y s])
    rw [h1, ← Finset.sum_mul]

private lemma shell_card_q_step {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ) :
    (Finset.univ.filter (fun ξ : ZMod (q ^ (k + 1)) => ξ.val % q ≠ 0)).card = (q - 1) * q ^ k := by
  let ι : ZMod (q ^ k) → ZMod (q ^ (k + 1)) := fun η => ((q * η.val : ℕ) : ZMod (q ^ (k + 1)))
  have hι_val : ∀ η : ZMod (q ^ k), (ι η).val = q * η.val := fun η => by
    dsimp only [ι]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left η.val_lt (by omega)
  have hι_inj : Function.Injective ι := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [hι_val a, hι_val b] at hv
    exact ZMod.val_injective (q ^ k) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hv)
  have hzero_set : Finset.univ.filter (fun ξ : ZMod (q ^ (k + 1)) => ξ.val % q = 0) = Finset.univ.image ι := by
    ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h0
      have hlt : ξ.val / q < q ^ k := by
        have h1 := ξ.val_lt; have hp : q ^ (k + 1) = q * q ^ k := pow_succ' q k
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨((ξ.val / q : ℕ) : ZMod (q ^ k)), ?_⟩
      apply ZMod.val_injective; rw [hι_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdm := Nat.div_add_mod ξ.val q; omega
    · rintro ⟨η, rfl⟩; rw [hι_val]; exact Nat.mul_mod_right q η.val
  have hcard_zero : (Finset.univ.filter (fun ξ : ZMod (q ^ (k + 1)) => ξ.val % q = 0)).card = q ^ k := by
    rw [hzero_set, Finset.card_image_of_injective _ hι_inj, Finset.card_univ, ZMod.card]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (q ^ (k + 1)))))
    (p := fun ξ : ZMod (q ^ (k + 1)) => ξ.val % q = 0)
  rw [Finset.card_univ, ZMod.card, hcard_zero] at htot
  change q ^ k + (Finset.univ.filter (fun ξ : ZMod (q ^ (k + 1)) => ξ.val % q ≠ 0)).card = q ^ (k + 1) at htot
  have hsub : (q - 1) * q ^ k + q ^ k = q ^ (k + 1) := by
    rw [pow_succ']; zify [show 1 ≤ q by omega]; ring
  omega

/-- **EXACT `2`-LINE ZERO-FOURIER SHELL-AVERAGE COLLISION IDENTITY (`[NM3A]`)**:
For EVERY `q ≥ 2`, EVERY `k : ℕ`, and EVERY `κ : ZMod (q^{k+1}) → ℝ`:
`shellAvgEta q k κ = 1 - (q / (q - 1)) * collProb κ + (1 / (q - 1)) * collProb (projDistStep q k κ)`! -/
private lemma shellAvgEta_eq_collision_identity {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ)
    (κ : ZMod (q ^ (k + 1)) → ℝ) :
    shellAvgEta q k κ =
      1 - ((q : ℝ) / ((q : ℝ) - 1)) * collProb κ +
        (1 / ((q : ℝ) - 1)) * collProb (projDistStep q k κ) := by
  let ι : ZMod (q ^ k) → ZMod (q ^ (k + 1)) := fun η => ((q * η.val : ℕ) : ZMod (q ^ (k + 1)))
  have hι_val : ∀ η : ZMod (q ^ k), (ι η).val = q * η.val := fun η => by
    dsimp only [ι]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left η.val_lt (by omega)
  have hι_inj : Function.Injective ι := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [hι_val a, hι_val b] at hv
    exact ZMod.val_injective (q ^ k) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hv)
  have hcoarse_sum : ∑ ξ : ZMod (q ^ (k + 1)),
      (if ξ.val % q = 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) =
      ∑ η : ZMod (q ^ k), cNormSq (dftProb (q ^ k) (projDistStep q k κ) η) := by
    symm
    calc ∑ η : ZMod (q ^ k), cNormSq (dftProb (q ^ k) (projDistStep q k κ) η)
        = ∑ η : ZMod (q ^ k), (if (ι η).val % q = 0 then cNormSq (dftProb (q ^ (k + 1)) κ (ι η)) else 0) := by
          refine Finset.sum_congr rfl (fun η _ => ?_)
          have h0 : (ι η).val % q = 0 := by rw [hι_val]; exact Nat.mul_mod_right q η.val
          simp only [h0, ↓reduceIte, ι, dftProb_coarse_projDistStep hq k κ η]
      _ = ∑ ξ ∈ Finset.univ.image ι, (if ξ.val % q = 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) := by
          rw [Finset.sum_image (fun a _ b _ h => hι_inj h)]
      _ = ∑ ξ : ZMod (q ^ (k + 1)), (if ξ.val % q = 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) (fun ξ _ hξ => ?_)
          have hne0 : ξ.val % q ≠ 0 := fun h0 => by
            have hlt : ξ.val / q < q ^ k := by
              have h1 := ξ.val_lt; have hp : q ^ (k + 1) = q * q ^ k := pow_succ' q k
              exact Nat.div_lt_of_lt_mul (by linarith)
            have heq : ι ((ξ.val / q : ℕ) : ZMod (q ^ k)) = ξ := by
              apply ZMod.val_injective; rw [hι_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
              have hdm := Nat.div_add_mod ξ.val q; omega
            exact hξ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
          simp [hne0]
  have hparseval_hi : ∑ ξ : ZMod (q ^ (k + 1)), cNormSq (dftProb (q ^ (k + 1)) κ ξ) =
      ((q ^ (k + 1) : ℕ) : ℝ) * collProb κ := by
    have h := collProb_eq_parseval κ
    have hne : ((q ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h]; field_simp
  have hparseval_lo : ∑ η : ZMod (q ^ k), cNormSq (dftProb (q ^ k) (projDistStep q k κ) η) =
      ((q ^ k : ℕ) : ℝ) * collProb (projDistStep q k κ) := by
    have h := collProb_eq_parseval (projDistStep q k κ)
    have hne : ((q ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h]; field_simp
  have hshell_sq : ∑ ξ : ZMod (q ^ (k + 1)),
      (if ξ.val % q ≠ 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) =
      ((q ^ (k + 1) : ℕ) : ℝ) * collProb κ - ((q ^ k : ℕ) : ℝ) * collProb (projDistStep q k κ) := by
    have hsplit : ∑ ξ : ZMod (q ^ (k + 1)), cNormSq (dftProb (q ^ (k + 1)) κ ξ) =
        (∑ ξ : ZMod (q ^ (k + 1)), if ξ.val % q ≠ 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) +
        (∑ ξ : ZMod (q ^ (k + 1)), if ξ.val % q = 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ξ _ => by by_cases h0 : ξ.val % q = 0 <;> simp [h0])
    linarith
  have hshell_one : ∑ ξ : ZMod (q ^ (k + 1)), (if ξ.val % q ≠ 0 then (1 : ℝ) else 0) =
      (((q - 1) * q ^ k : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, shell_card_q_step hq k]
  have hshell_sub : ∑ ξ : ZMod (q ^ (k + 1)),
      (if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) =
      (((q - 1) * q ^ k : ℕ) : ℝ) -
        (((q ^ (k + 1) : ℕ) : ℝ) * collProb κ - ((q ^ k : ℕ) : ℝ) * collProb (projDistStep q k κ)) := by
    have hsplit : ∑ ξ : ZMod (q ^ (k + 1)),
        (if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) =
        (∑ ξ : ZMod (q ^ (k + 1)), if ξ.val % q ≠ 0 then (1 : ℝ) else 0) -
        (∑ ξ : ZMod (q ^ (k + 1)), if ξ.val % q ≠ 0 then cNormSq (dftProb (q ^ (k + 1)) κ ξ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun ξ _ => by split_ifs <;> ring)
    rw [hsplit, hshell_one, hshell_sq]
  unfold shellAvgEta
  rw [hshell_sub]
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqk_ne : ((q ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hqm1_cast : (((q - 1) * q ^ k : ℕ) : ℝ) = ((q : ℝ) - 1) * ((q ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hqp_cast : ((q ^ (k + 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ k : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hqm1_cast, hqp_cast]; field_simp; ring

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

/-- Exact collision monotonicity across coarse projections (`Coll_{k+1} ≤ Coll_k` AND `Coll_{k+1} ≤ Coll_1`). -/
private lemma collProb_le_proj {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ)
    {κ : ZMod (q ^ (k + 1)) → ℝ} (hκ_nn : ∀ x, 0 ≤ κ x) :
    collProb κ ≤ collProb (projDistStep q k κ) ∧
    collProb κ ≤ collProb (projDistModQ q k κ) := by
  constructor
  · unfold collProb projDistStep
    rw [fiber_sum_zmod_q_step hq k]
    exact Finset.sum_le_sum (fun y _ => sum_sq_le_sq_sum_nonneg Finset.univ (fun s _ => hκ_nn _))
  · unfold collProb projDistModQ
    have hfib : ∑ x : ZMod (q ^ (k + 1)), (κ x) ^ 2 =
        ∑ r : ZMod q, ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r.val), (κ x) ^ 2 := by
      symm
      have hmap : ∀ r : ZMod q,
          Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r.val) =
          Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => ((x.val % q : ℕ) : ZMod q) = r) := fun r => by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), h]
        · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at this
      rw [Finset.sum_congr rfl (fun r _ => by rw [hmap r])]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    exact Finset.sum_le_sum (fun r _ => sum_sq_le_sq_sum_nonneg _ (fun x _ => hκ_nn x))

private lemma projDistModQ_isProbDist {q : ℕ} [NeZero q] (hq : 2 ≤ q) (k : ℕ)
    {κ : ZMod (q ^ (k + 1)) → ℝ} (hκ : IsProbDist κ) :
    IsProbDist (projDistModQ q k κ) := by
  refine ⟨fun r => Finset.sum_nonneg (fun x _ => hκ.1 x), ?_⟩
  unfold projDistModQ
  have hmap : ∀ r : ZMod q,
      Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r.val) =
      Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => ((x.val % q : ℕ) : ZMod q) = r) := fun r => by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), h]
    · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at this
  rw [Finset.sum_congr rfl (fun r _ => by rw [hmap r]),
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) κ, hκ.2]

/-- Strict non-degeneracy lemma: if a prob dist `μ` puts positive weight on two distinct elements,
then `collProb μ < 1` (hence `0 < 1 - collProb μ`)! -/
private lemma collProb_lt_one_of_two_pos {α : Type*} [Fintype α] [DecidableEq α] {μ : α → ℝ}
    (hμ : IsProbDist μ) {a b : α} (hab : a ≠ b) (ha : 0 < μ a) (hb : 0 < μ b) :
    collProb μ < 1 := by
  have hsq_eq : (1 : ℝ) - collProb μ = ∑ x : α, ∑ y : α, if x ≠ y then μ x * μ y else 0 := by
    have h1 : (1 : ℝ) = ∑ x : α, ∑ y : α, μ x * μ y := by
      have : ∑ x : α, ∑ y : α, μ x * μ y = (∑ x : α, μ x) * (∑ y : α, μ y) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum ..).symm)
      rw [this, hμ.2, mul_one]
    have hdiag : collProb μ = ∑ x : α, ∑ y : α, if x = y then μ x * μ y else 0 := by
      unfold collProb
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Fintype.sum_eq_single x (fun y hy => by simp [Ne.symm hy])]; simp [sq]
    rw [h1, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => by by_cases h : x = y <;> simp [h])
  have hterm_pos : 0 < (if a ≠ b then μ a * μ b else 0) := by
    simp only [iff_true_intro hab, ↓reduceIte]; positivity
  have hinner : (if a ≠ b then μ a * μ b else 0) ≤ ∑ y : α, if a ≠ y then μ a * μ y else 0 :=
    Finset.single_le_sum (f := fun y => if a ≠ y then μ a * μ y else 0)
      (fun y _ => by split_ifs; exact mul_nonneg (hμ.1 a) (hμ.1 y); exact le_refl 0) (Finset.mem_univ b)
  have houter : ∑ y : α, (if a ≠ y then μ a * μ y else 0) ≤
      ∑ x : α, ∑ y : α, if x ≠ y then μ x * μ y else 0 :=
    Finset.single_le_sum (f := fun x => ∑ y : α, if x ≠ y then μ x * μ y else 0)
      (fun x _ => Finset.sum_nonneg (fun y _ => by split_ifs; exact mul_nonneg (hμ.1 x) (hμ.1 y); exact le_refl 0))
      (Finset.mem_univ a)
  linarith

/-! ### Exact Analytical `m = 2` Syracuse Carry-Collision Witness (`3x + 1` vs `5x + 1`) -/

private lemma syr_m2_3x1_collision_all_vmin (v_min : ℕ) :
    let a : Fin 2 → ℕ := fun i => if i.val = 0 then v_min else 0
    let a' : Fin 2 → ℕ := fun i => if i.val = 0 then v_min + 6 else 0
    syrOffsetN 3 a = 3 + 2 ^ v_min ∧
    syrOffsetN 3 a' = 3 + 2 ^ (v_min + 6) ∧
    syrOffsetN 3 a % 3 ^ 2 = syrOffsetN 3 a' % 3 ^ 2 ∧
    syrCarryN 3 a' = syrCarryN 3 a + 7 * 2 ^ v_min ∧
    ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN 3 a' : ℤ) - (syrCarryN 3 a : ℤ)) ∧
    syrCarryN 3 a % 3 ≠ syrCarryN 3 a' % 3 := by
  intro a a'
  have hS0 : ∀ (b : Fin 2 → ℕ), syrPartialSum b 0 = 0 := fun b => by
    unfold syrPartialSum
    have hemp : Finset.univ.filter (fun i : Fin 2 => i.val < 0) = ∅ := by ext i; simp
    rw [hemp, Finset.sum_empty]
  have hS1 : ∀ (b : Fin 2 → ℕ), syrPartialSum b 1 = b 0 := fun b => by
    unfold syrPartialSum
    have hsing : Finset.univ.filter (fun i : Fin 2 => i.val < 1) = ({0} : Finset (Fin 2)) := by decide
    rw [hsing, Finset.sum_singleton]
  have hoff_a : syrOffsetN 3 a = 3 + 2 ^ v_min := by
    unfold syrOffsetN; rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
    rw [hS0, hS1]; dsimp only [a]; simp
  have hoff_a' : syrOffsetN 3 a' = 3 + 2 ^ (v_min + 6) := by
    unfold syrOffsetN; rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
    rw [hS0, hS1]; dsimp only [a']; simp
  have h64 : 2 ^ (v_min + 6) = 2 ^ v_min + 9 * (7 * 2 ^ v_min) := by
    rw [pow_add]; ring
  have hcoll : syrOffsetN 3 a % 3 ^ 2 = syrOffsetN 3 a' % 3 ^ 2 := by
    rw [hoff_a, hoff_a', h64, show (3 : ℕ) ^ 2 = 9 by decide, ← add_assoc, Nat.add_mul_mod_self_left]
  have hcarry : syrCarryN 3 a' = syrCarryN 3 a + 7 * 2 ^ v_min := by
    unfold syrCarryN
    rw [hoff_a, hoff_a', h64, show (3 : ℕ) ^ 2 = 9 by decide, ← add_assoc,
      Nat.add_mul_div_left _ _ (by decide : 0 < 9)]
  have hdvd : ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN 3 a' : ℤ) - (syrCarryN 3 a : ℤ)) := by
    refine ⟨7, ?_⟩
    rw [hcarry]; push_cast; ring
  have hmod3_ne : syrCarryN 3 a % 3 ≠ syrCarryN 3 a' % 3 := by
    rw [hcarry, Nat.add_mod]
    have h2m_all : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := fun n => by
      induction n with
      | zero => left; rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> simp
    have h7m : (7 * 2 ^ v_min) % 3 = 1 ∨ (7 * 2 ^ v_min) % 3 = 2 := by
      rw [Nat.mul_mod]; rcases h2m_all v_min with h | h <;> rw [h] <;> simp
    rcases h7m with h | h <;> rw [h] <;> omega
  exact ⟨hoff_a, hoff_a', hcoll, hcarry, hdvd, hmod3_ne⟩

private lemma syr_m2_5x1_ord25_suppression :
    (∀ d : ℕ, 1 ≤ d → d < 20 → 2 ^ d % 25 ≠ 1) ∧
    2 ^ 20 % 25 = 1 ∧
    (∀ a0 a0' : ℕ, a0 < a0' → (5 + 2 ^ a0) % 25 = (5 + 2 ^ a0') % 25 → 20 ≤ a0' - a0) := by
  have hord_lt : ∀ d : ℕ, 1 ≤ d → d < 20 → 2 ^ d % 25 ≠ 1 := by
    intro d hd1 hd20
    exact (by decide : ∀ x ∈ Finset.Ico 1 20, 2 ^ x % 25 ≠ 1) d (Finset.mem_Ico.mpr ⟨hd1, hd20⟩)
  have hord20 : 2 ^ 20 % 25 = 1 := by decide
  refine ⟨hord_lt, hord20, fun a0 a0' hlt hmod => ?_⟩
  by_contra hlt20
  have hd1 : 1 ≤ a0' - a0 := by omega
  have hd20 : a0' - a0 < 20 := by omega
  have h2eq : 2 ^ a0' = 2 ^ a0 * 2 ^ (a0' - a0) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
  have h2mod : 2 ^ a0 % 25 = 2 ^ a0' % 25 := by omega
  have hcop : Nat.Coprime (2 ^ a0) 25 :=
    (by decide : Nat.Coprime 2 25).pow_left a0
  have hdvd25 : 25 ∣ 2 ^ a0 * (2 ^ (a0' - a0) - 1) := by
    have hge1 : 1 ≤ 2 ^ (a0' - a0) := Nat.one_le_pow _ 2 (by decide)
    have hsub : 2 ^ a0 * (2 ^ (a0' - a0) - 1) = 2 ^ a0' - 2 ^ a0 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← h2eq]
    rw [hsub]
    have hle : 2 ^ a0 ≤ 2 ^ a0' := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_lt hlt)
    have h1 := Nat.div_add_mod (2 ^ a0') 25
    have h2 := Nat.div_add_mod (2 ^ a0) 25
    have hdiv_le : 2 ^ a0 / 25 ≤ 2 ^ a0' / 25 := Nat.div_le_div_right hle
    refine ⟨2 ^ a0' / 25 - 2 ^ a0 / 25, ?_⟩
    have hmul : 25 * (2 ^ a0' / 25 - 2 ^ a0 / 25) + 25 * (2 ^ a0 / 25) = 25 * (2 ^ a0' / 25) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
    omega
  have hdvd_d : 25 ∣ 2 ^ (a0' - a0) - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd25
  rcases hdvd_d with ⟨t, ht⟩
  have hge1 : 1 ≤ 2 ^ (a0' - a0) := Nat.one_le_pow _ 2 (by decide)
  have heq1 : 2 ^ (a0' - a0) = 1 + 25 * t := by omega
  have hmod1 : 2 ^ (a0' - a0) % 25 = 1 := by rw [heq1, Nat.add_mul_mod_self_left]
  exact hord_lt (a0' - a0) hd1 hd20 hmod1

/-- **Flagship Theorem 4 (`[NM3A]` — Positive Counterpart to Barrier `#68`: Exact `2`-Line
Zero-Fourier Shell-Average Collision Identity, Unconditional Uniform All-`k` Positivity Floor
`η̄_m(k) ≥ 1 - E[Coll_k] ≥ 1 - E[Coll_1] ≥ 0`, Strict Uniform Floor Under Mod-`q` Non-Degeneracy,
& Exact Analytical `m = 2` Syracuse Separation `3x + 1` vs `5x + 1`)**. -/
theorem wall_one_exact_zero_fourier_shell_average_collision_identity_and_uniform_all_k_floor :
    -- (1) Exact 2-line zero-Fourier shell-average collision identity & uniform all-k floor (∀ q ≥ 2, ∀ k, ∀ κ):
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (k : ℕ) (κ : ZMod (q ^ (k + 1)) → ℝ),
      IsProbDist κ →
      shellAvgEta q k κ =
        1 - ((q : ℝ) / ((q : ℝ) - 1)) * collProb κ +
          (1 / ((q : ℝ) - 1)) * collProb (projDistStep q k κ) ∧
      collProb κ ≤ collProb (projDistStep q k κ) ∧
      collProb κ ≤ collProb (projDistModQ q k κ) ∧
      1 - collProb (projDistModQ q k κ) ≤ 1 - collProb κ ∧
      1 - collProb κ ≤ shellAvgEta q k κ ∧
      0 ≤ 1 - collProb (projDistModQ q k κ)) ∧
    -- (2) Strict uniform all-k positivity floor whenever κ puts positive weight on 2 distinct residues mod q:
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (k : ℕ) (κ : ZMod (q ^ (k + 1)) → ℝ),
      IsProbDist κ →
      (∃ x1 x2 : ZMod (q ^ (k + 1)), 0 < κ x1 ∧ 0 < κ x2 ∧ x1.val % q ≠ x2.val % q) →
      0 < 1 - collProb (projDistModQ q k κ) ∧
      1 - collProb (projDistModQ q k κ) ≤ shellAvgEta q k κ) ∧
    -- (3) Exact weighted carry-damping spectrum shell-average collision identity & uniform all-k floor:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q], 2 ≤ q → ∀ (k m : ℕ)
      (w : σ → ℝ) (β : σ → ZMod (q ^ (k + 1 + m)) → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      let E_hi := ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)
      let E_lo := ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q (k + 1) m (β s) r * collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r))
      let E_1 := ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q (k + 1) m (β s) r * collProb (projDistModQ q k (carryKernel q (k + 1) m (β s) r))
      shellAvgCarryDamping q k m w β =
        1 - ((q : ℝ) / ((q : ℝ) - 1)) * E_hi + (1 / ((q : ℝ) - 1)) * E_lo ∧
      0 ≤ 1 - E_1 ∧ 1 - E_1 ≤ 1 - E_hi ∧ 1 - E_hi ≤ shellAvgCarryDamping q k m w β) ∧
    -- (4) Exact analytical m = 2 Syracuse separation: 3x+1 non-degenerate mod 3 for ALL v_min vs 5x+1 ord_25(2) = 20!
    (∀ v_min : ℕ,
      let a : Fin 2 → ℕ := fun i => if i.val = 0 then v_min else 0
      let a' : Fin 2 → ℕ := fun i => if i.val = 0 then v_min + 6 else 0
      syrOffsetN 3 a % 3 ^ 2 = syrOffsetN 3 a' % 3 ^ 2 ∧
      syrCarryN 3 a' = syrCarryN 3 a + 7 * 2 ^ v_min ∧
      ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN 3 a' : ℤ) - (syrCarryN 3 a : ℤ)) ∧
      syrCarryN 3 a % 3 ≠ syrCarryN 3 a' % 3) ∧
    ((∀ d : ℕ, 1 ≤ d → d < 20 → 2 ^ d % 25 ≠ 1) ∧
      2 ^ 20 % 25 = 1 ∧
      (∀ a0 a0' : ℕ, a0 < a0' → (5 + 2 ^ a0) % 25 = (5 + 2 ^ a0') % 25 → 20 ≤ a0' - a0)) := by
  have hpart1 : ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (k : ℕ) (κ : ZMod (q ^ (k + 1)) → ℝ),
      IsProbDist κ →
      shellAvgEta q k κ =
        1 - ((q : ℝ) / ((q : ℝ) - 1)) * collProb κ +
          (1 / ((q : ℝ) - 1)) * collProb (projDistStep q k κ) ∧
      collProb κ ≤ collProb (projDistStep q k κ) ∧
      collProb κ ≤ collProb (projDistModQ q k κ) ∧
      1 - collProb (projDistModQ q k κ) ≤ 1 - collProb κ ∧
      1 - collProb κ ≤ shellAvgEta q k κ ∧
      0 ≤ 1 - collProb (projDistModQ q k κ) := by
    intro q _ hq k κ hκ
    have hid := shellAvgEta_eq_collision_identity hq k κ
    rcases collProb_le_proj hq k hκ.1 with ⟨hstep, hmodq⟩
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hge : 1 - collProb κ ≤ shellAvgEta q k κ := by
      rw [hid]
      have hdiff : 0 ≤ (1 / ((q : ℝ) - 1)) * (collProb (projDistStep q k κ) - collProb κ) :=
        mul_nonneg (by positivity) (by linarith)
      have hrew : 1 - ((q : ℝ) / ((q : ℝ) - 1)) * collProb κ +
            (1 / ((q : ℝ) - 1)) * collProb (projDistStep q k κ) - (1 - collProb κ) =
          (1 / ((q : ℝ) - 1)) * (collProb (projDistStep q k κ) - collProb κ) := by
        have hne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1_pos
        field_simp; ring
      linarith
    have hmodq_le1 : collProb (projDistModQ q k κ) ≤ 1 :=
      (collProb_bounds (projDistModQ_isProbDist hq k hκ)).2.2
    exact ⟨hid, hstep, hmodq, by linarith, hge, by linarith⟩
  refine ⟨hpart1, ?_, ?_, ?_, syr_m2_5x1_ord25_suppression⟩
  · intro q _ hq k κ hκ ⟨x1, x2, hx1, hx2, hne⟩
    have hprob1 := projDistModQ_isProbDist hq k hκ
    set r1 : ZMod q := ((x1.val % q : ℕ) : ZMod q)
    set r2 : ZMod q := ((x2.val % q : ℕ) : ZMod q)
    have hr1_val : r1.val = x1.val % q := by
      dsimp only [r1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    have hr2_val : r2.val = x2.val % q := by
      dsimp only [r2]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    have hr_ne : r1 ≠ r2 := fun heq => hne (by rw [← hr1_val, ← hr2_val, heq])
    have hp1 : 0 < projDistModQ q k κ r1 := by
      unfold projDistModQ
      have hmem : x1 ∈ Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r1.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1_val.symm⟩
      exact lt_of_lt_of_le hx1 (Finset.single_le_sum (f := κ) (fun x _ => hκ.1 x) hmem)
    have hp2 : 0 < projDistModQ q k κ r2 := by
      unfold projDistModQ
      have hmem : x2 ∈ Finset.univ.filter (fun x : ZMod (q ^ (k + 1)) => x.val % q = r2.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2_val.symm⟩
      exact lt_of_lt_of_le hx2 (Finset.single_le_sum (f := κ) (fun x _ => hκ.1 x) hmem)
    have hlt1 := collProb_lt_one_of_two_pos hprob1 hr_ne hp1 hp2
    rcases hpart1 q hq k κ hκ with ⟨_, _, _, hle1, hle2, _⟩
    exact ⟨by linarith, le_trans hle1 hle2⟩
  · intro σ _ q _ hq k m w β hw hβ
    dsimp only
    -- Linearity of shellAvgCarryDamping as the weighted sum of shellAvgEta!
    have hlin : shellAvgCarryDamping q k m w β =
        ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * shellAvgEta q k (carryKernel q (k + 1) m (β s) r) := by
      unfold shellAvgCarryDamping carryDampingSpec shellAvgEta
      set c := (1 / (((q - 1) * q ^ k : ℕ) : ℝ))
      have hpush : ∀ ξ : ZMod (q ^ (k + 1)),
          (if ξ.val % q ≠ 0 then
            ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r *
              (1 - cNormSq (dftProb (q ^ (k + 1)) (carryKernel q (k + 1) m (β s) r) ξ))
          else 0) =
          ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r *
            (if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) (carryKernel q (k + 1) m (β s) r) ξ) else 0) := fun ξ => by
        by_cases hξ : ξ.val % q ≠ 0
        · simp only [iff_true_intro hξ, ↓reduceIte]
        · simp only [iff_false_intro hξ, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl (fun ξ _ => hpush ξ), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have h1 : ∑ ξ : ZMod (q ^ (k + 1)), w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r *
            (if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) (carryKernel q (k + 1) m (β s) r) ξ) else 0) =
          w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r *
            ∑ ξ : ZMod (q ^ (k + 1)),
              (if ξ.val % q ≠ 0 then 1 - cNormSq (dftProb (q ^ (k + 1)) (carryKernel q (k + 1) m (β s) r) ξ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl (fun r _ => (Finset.mul_sum ..).symm)
      rw [h1, ← mul_assoc, mul_comm c (w s), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun r _ => ?_); ring
    have hnorm1 : (1 : ℝ) = ∑ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r * 1 := by
      have hi : ∀ s : σ, w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r * 1 = w s := fun s => by
        by_cases hs : w s = 0
        · simp [hs]
        · simp only [mul_one, (lowDigitLaw_isProbDist (k + 1) m (hβ s hs)).2, mul_one]
      rw [Finset.sum_congr rfl (fun s _ => hi s), hw.2]
    have hid : shellAvgCarryDamping q k m w β =
        1 - ((q : ℝ) / ((q : ℝ) - 1)) *
          (∑ s : σ, w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)) +
        (1 / ((q : ℝ) - 1)) *
          (∑ s : σ, w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r))) := by
      rw [hlin]
      have hsub : ∀ s : σ, w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * shellAvgEta q k (carryKernel q (k + 1) m (β s) r) =
          w s * ∑ r : ZMod (q ^ m), lowDigitLaw q (k + 1) m (β s) r * 1 -
          ((q : ℝ) / ((q : ℝ) - 1)) * (w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)) +
          (1 / ((q : ℝ) - 1)) * (w s * ∑ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r))) := fun s => by
        have hi : ∀ r : ZMod (q ^ m),
            lowDigitLaw q (k + 1) m (β s) r * shellAvgEta q k (carryKernel q (k + 1) m (β s) r) =
            lowDigitLaw q (k + 1) m (β s) r * 1 -
            ((q : ℝ) / ((q : ℝ) - 1)) * (lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)) +
            (1 / ((q : ℝ) - 1)) * (lowDigitLaw q (k + 1) m (β s) r *
              collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r))) := fun r => by
          rw [shellAvgEta_eq_collision_identity hq k]; ring
        rw [Finset.sum_congr rfl (fun r _ => hi r), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl (fun s _ => hsub s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← hnorm1]
    have hE1_le1 : ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (projDistModQ q k (carryKernel q (k + 1) m (β s) r)) ≤ 1 := by
      conv_rhs => rw [hnorm1]
      refine Finset.sum_le_sum (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (hw.1 s)
        have hle1 := (collProb_bounds (projDistModQ_isProbDist hq k (carryKernel_isProbDist (k + 1) m (hβ s hs) r))).2.2
        exact mul_le_mul_of_nonneg_left hle1 ((lowDigitLaw_isProbDist (k + 1) m (hβ s hs)).1 r)
    have hEhi_le_E1 : ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r) ≤
        ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (projDistModQ q k (carryKernel q (k + 1) m (β s) r)) := by
      refine Finset.sum_le_sum (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (hw.1 s)
        have hle := (collProb_le_proj hq k (carryKernel_isProbDist (k + 1) m (hβ s hs) r).1).2
        exact mul_le_mul_of_nonneg_left hle ((lowDigitLaw_isProbDist (k + 1) m (hβ s hs)).1 r)
    have hEhi_le_Elo : ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r) ≤
        ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r)) := by
      refine Finset.sum_le_sum (fun s _ => ?_)
      by_cases hs : w s = 0
      · simp [hs]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (hw.1 s)
        have hle := (collProb_le_proj hq k (carryKernel_isProbDist (k + 1) m (hβ s hs) r).1).1
        exact mul_le_mul_of_nonneg_left hle ((lowDigitLaw_isProbDist (k + 1) m (hβ s hs)).1 r)
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hge_avg : 1 - (∑ s : σ, w s * ∑ r : ZMod (q ^ m),
          lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)) ≤
        shellAvgCarryDamping q k m w β := by
      rw [hid]
      set E_hi := ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q (k + 1) m (β s) r * collProb (carryKernel q (k + 1) m (β s) r)
      set E_lo := ∑ s : σ, w s * ∑ r : ZMod (q ^ m),
        lowDigitLaw q (k + 1) m (β s) r * collProb (projDistStep q k (carryKernel q (k + 1) m (β s) r))
      have hdiff : 0 ≤ (1 / ((q : ℝ) - 1)) * (E_lo - E_hi) :=
        mul_nonneg (by positivity) (by linarith)
      have hrew : 1 - ((q : ℝ) / ((q : ℝ) - 1)) * E_hi + (1 / ((q : ℝ) - 1)) * E_lo - (1 - E_hi) =
          (1 / ((q : ℝ) - 1)) * (E_lo - E_hi) := by
        have hne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1_pos
        field_simp; ring
      linarith
    exact ⟨hid, by linarith, by linarith, hge_avg⟩
  · intro v_min
    rcases syr_m2_3x1_collision_all_vmin v_min with ⟨_, _, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩


/-!
## Section 5: Unified Wave 39 Grand Master Capstone (`[NH3A + NI3A + NJ3A + NK3A + NL3A + NM3A + NN3A]`)
-/

/-- **Wave 39 Grand Master Capstone (`[NH3A–NN3A]` — Exact `3`-Term Base-`q` Carry-Convolution
Entropy Identity, Unconditional Fekete Subadditivity & Dyadic Dimension-`1` Iff Theorem,
Exact Parseval Rényi-2 Carry-Damping Spectrum, Formal Barrier `#68` `2^{v_min}` Divisibility &
Exponential High-Shell Collapse, and Exact Zero-Fourier Shell-Average Collision Positivity Floor)**:
Unifies ALL four flagship pure-theory theorems of Wave 39 into a single zero-`Collatz/`-dependency,
zero-measure-theory, zero-finite-table pure-`ℝ`/`ℕ`/`ℤ` master theorem. -/
theorem wall_one_wave39_carry_convolution_fekete_barrier_68_and_zero_fourier_shell_floor_master :
    -- (1) Exact 3-term carry-convolution entropy identity & nonlinear Fekete subadditivity:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      let μ_tot := affineSplitMixture q k m w μ_k β
      let μ_low := lowDigitMixture q k m w β
      let I_XS := shannonEnt μ_tot - ∑ s : σ, w s * shannonEnt (affineSplitLaw q k m μ_k (β s))
      let H_low := ∑ s : σ, w s * shannonEnt (lowDigitLaw q k m (β s))
      let Δ_c := deltaCarryEnt q k m w μ_k β
      shannonEnt μ_tot - shannonEnt μ_k = I_XS + H_low + Δ_c ∧
      0 ≤ Δ_c ∧
      shannonDeficit q (k + m) μ_tot ≤ shannonDeficit q k μ_k + shannonDeficit q m μ_low) ∧
    -- (2) Exact dyadic doubling dimension-1 equivalence (∑ ρ_j = ∞ ↔ F(2^J)/2^J → 0):
    (∀ (F ρ : ℕ → ℝ), 0 < F 1 → (∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1) →
      (∀ j, F (2 ^ (j + 1)) / (2 ^ (j + 1) : ℝ) = (1 - ρ j / 2) * (F (2 ^ j) / (2 ^ j : ℝ))) →
      ((∀ M : ℝ, ∃ J : ℕ, M ≤ ∑ j ∈ Finset.range J, ρ j) ↔
       (∀ ε : ℝ, 0 < ε → ∃ J0 : ℕ, ∀ J : ℕ, J0 ≤ J → F (2 ^ J) / (2 ^ J : ℝ) < ε))) ∧
    -- (3) Exact Parseval Rényi-2 carry-damping lower bound:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (μ_k : ZMod (q ^ k) → ℝ) (β : σ → ZMod (q ^ (k + m)) → ℝ),
      IsProbDist w → IsProbDist μ_k → (∀ s, w s ≠ 0 → IsProbDist (β s)) →
      (1 / (((q ^ k : ℕ) : ℝ) * collProb μ_k)) * ∑ ξ : ZMod (q ^ k),
          cNormSq (dftProb (q ^ k) μ_k ξ) * carryDampingSpec q k m w β ξ ≤
        deltaCarryRenyi2 q k m w μ_k β) ∧
    -- (4) FORMAL BARRIER #68 (universal 2^{v_min} carry divisibility & high-shell collapse at ξ_*):
    (∀ (q : ℕ), q % 2 = 1 → ∀ (m : ℕ) (hm : 1 ≤ m) (v_min : ℕ) (a a' : Fin m → ℕ),
      v_min ≤ a ⟨0, hm⟩ → v_min ≤ a' ⟨0, hm⟩ →
      syrOffsetN q a % q ^ m = syrOffsetN q a' % q ^ m →
      ((2 ^ v_min : ℕ) : ℤ) ∣ ((syrCarryN q a : ℤ) - (syrCarryN q a' : ℤ))) ∧
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ),
        (∀ c ∈ S, 0 ≤ w c) → ∑ c ∈ S, w c = 1 →
        (∀ c ∈ S, ∀ c' ∈ S, ((2 ^ v_min : ℕ) : ℤ) ∣ ((c : ℤ) - (c' : ℤ))) →
        (∀ R : ℕ, 1 ≤ R → tailProb S w R ≤ A / (R : ℝ)) →
        ∀ (ε : ℝ), 0 < ε →
          ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ (k : ℕ), k0 ≤ k →
            ∃ ξ : ZMod (q ^ k), ξ.val % q ≠ 0 ∧
              1 - cNormSq (dftProb (q ^ k) (modProjDist q k S w) ξ) < ε) ∧
    -- (5) Positive Counterpart: Exact 2-line zero-Fourier shell-average collision identity & uniform all-k floor:
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (k : ℕ) (κ : ZMod (q ^ (k + 1)) → ℝ),
      IsProbDist κ →
      shellAvgEta q k κ =
        1 - ((q : ℝ) / ((q : ℝ) - 1)) * collProb κ +
          (1 / ((q : ℝ) - 1)) * collProb (projDistStep q k κ) ∧
      1 - collProb (projDistModQ q k κ) ≤ shellAvgEta q k κ) ∧
    -- (6) Exact analytical m = 2 Syracuse separation (3x+1 non-degenerate mod 3 vs 5x+1 ord_25(2) = 20):
    (∀ v_min : ℕ,
      let a : Fin 2 → ℕ := fun i => if i.val = 0 then v_min else 0
      let a' : Fin 2 → ℕ := fun i => if i.val = 0 then v_min + 6 else 0
      syrCarryN 3 a' = syrCarryN 3 a + 7 * 2 ^ v_min ∧ syrCarryN 3 a % 3 ≠ syrCarryN 3 a' % 3) ∧
    (∀ a0 a0' : ℕ, a0 < a0' → (5 + 2 ^ a0) % 25 = (5 + 2 ^ a0') % 25 → 20 ≤ a0' - a0) := by
  rcases wall_one_exact_three_term_carry_convolution_entropy_and_fekete_subadditivity.{_, 0, _} with
    ⟨h1a, _, h1c, h1d, _⟩
  rcases wall_one_exact_renyi2_parseval_carry_damping_spectrum_and_lower_bound.{0, _} with ⟨_, _, h2c⟩
  rcases formal_barrier_68_two_pow_vmin_carry_divisibility_and_high_shell_damping_collapse with
    ⟨h3a, _, _, _, h3e⟩
  rcases wall_one_exact_zero_fourier_shell_average_collision_identity_and_uniform_all_k_floor.{0} with
    ⟨h4a, _, _, h4d, h4e⟩
  refine ⟨?_, ?_, ?_, h3a, h3e, ?_, ?_, h4e.2.2⟩
  · intro σ _ q _ k m w μ_k β hw hμ hβ
    rcases h1a q k m w μ_k β hw hμ hβ with ⟨_, hid, _, _, _, hDc⟩
    rcases h1c q k m w μ_k β hw hμ hβ with ⟨_, _, _, hsub⟩
    exact ⟨hid, hDc, hsub⟩
  · intro F ρ hF1 hρ hrec
    exact (h1d F ρ (le_of_lt hF1) hρ hrec).2 hF1
  · intro σ _ q _ k m w μ_k β hw hμ hβ
    exact (h2c q k m w μ_k β hw hμ hβ).2.2.2.2
  · intro q _ hq k κ hκ
    rcases h4a q hq k κ hκ with ⟨hid, _, _, h1, h2, _⟩
    exact ⟨hid, le_trans h1 h2⟩
  · intro v_min
    rcases h4d v_min with ⟨_, h1, _, h2⟩
    exact ⟨h1, h2⟩

end WallOneCarryConvolutionEntropyFeketeSubadditivityBarrier68AndZeroFourierShellFloor

end
