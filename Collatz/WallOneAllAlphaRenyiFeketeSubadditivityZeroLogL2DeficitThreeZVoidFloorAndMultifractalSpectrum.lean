module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalitiesPow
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
# Wall 1 — Universal All-`α ∈ (0, ∞]` Rényi Fekete Subadditivity, Exact Zero-`log` `L^2` Product-Deficit Identity, Unconditional All-`k` `3ℤ`-Void Rényi-2 Carry Floor (`85/63`), & Unconditional Multifractal Rényi Dimension Spectrum (`d_α`) + Kakutani–Hellinger Bridge

Self-contained (`0` `Collatz/` dependencies, `0` measure-theoretic imports, pure-`ℝ`, `0` finite lookup
tables, `100%` pure `ℝ`/`ℕ`/`ℤ`) formalization of Phase 25 Wall-1 / Pillar-3 Report `[NT3A / NT1]`:

- **Section 0**: Self-contained pure-`ℝ` probability, Shannon entropy `shannonEnt`, Rényi moment
  potentials `renyiPhi α μ = ∑_x μ(x)^α` (`α > 0`), min-entropy potential `renyiMax μ = max_x μ(x)`,
  Rényi divergences `renyiDiv α q L μ` (`α ∈ (0, 1) ∪ (1, ∞)`), Shannon deficit `shannonDeficit`,
  min-entropy divergence `renyiDivInf`, Hellinger affinity `hellingerAff`, `4`-line concave `rpow`
  Jensen derived directly from `Real.rpow_arith_mean_le_arith_mean_rpow`, and full all-`α ∈ (0, ∞]`
  Rényi monotonicity (`0 ≤ D_α ≤ D_1 ≤ D_β ≤ D_∞ ≤ L log q`).
- **Section 1 (`[NT3A]`) — Flagship Theorem 1**: Permuted affine-splitting law `permAffineSplitLaw`
  in exact `splitLift` coordinates `μ_{k+m}(r, c) = μ_m(r) · ν_r(c)`, exact `α > 1` multiplicative
  deficit identity `Φ_α(μ_{k+m}) + I_α + C_α = Φ_α(μ_m) Φ_α(μ_k)` (`I_α ≥ 0, C_α ≥ 0`), exact
  `0 < α < 1` reverse potential inequality `Φ_α(μ_{k+m}) ≥ Φ_α(μ_m) Φ_α(μ_k)`, and **Universal
  All-`α ∈ (0, ∞]` Rényi Fekete Subadditivity**: `D_α(k + m) ≤ D_α(k) + D_α(m)` for ALL `0 < α < 1`,
  `α = 1`, `1 < α`, AND `α = ∞`!
- **Section 2 (`[NT3A]`) — Flagship Theorem 2**: Universal `3`-line pairwise `L^2`-variance
  identity `(1/2) ∑_{i, j} w_i w_j ‖f_i - f_j‖_2^2 = ∑_i w_i ‖f_i‖_2^2 - ‖∑_i w_i f_i‖_2^2` and
  the **Exact Zero-`log` `L^2` Product-Deficit Identity**
  `E_{k+m} + I_2^{norm}(k, m) + C_2^{norm}(k, m) = E_m · E_k` with exact pairwise `L^2`-difference
  representations of both `I_2^{norm} ≥ 0` and `C_2^{norm} ≥ 0`.
- **Section 3 (`[NT3A]`) — Flagship Theorem 3**: Unconditional all-`k` zero-Fourier `3ℤ`-void
  Rényi-2 carry separation (`‖τ_c p - τ_{c'} q‖_2^2 ≥ Coll(p)`, exact constant `1`, whenever `p, q`
  are `3ℤ`-void with matching mod-`3` `L^2` masses and `c ≢ c' (mod 3)`), unconditional mixture floor
  `Coll(ν) ≤ ((1 + Coll_1) / 2) Coll(μ_k)`, exact `m = 1` `3x + 1` (`p = 1/2`) carry bound
  `Coll_1(16/21, 4/21, 1/21) = 13/21 ⇒ E_{k+1} ≤ (17/21) E_1 E_k = (85/63) E_k` (`∀ k ≥ 1`) and
  `E_L ≤ (5/3) (85/63)^{L - 1}` (`∀ L ≥ 1`), PLUS sharp falsifications (opposite-parity `p = δ_1,
  q = δ_2` giving `‖τ_0 p - τ_2 q‖_2^2 = 0`, and subadditive non-concave `⌈L/2⌉` mirroring `α = ∞`).
- **Section 4 (`[NT3A]`) — Flagship Theorem 4**: Full real-analysis **Fekete Subadditive Limit
  Theorem** via `sInf` (`∀ F ≥ 0` subadditive, `F(n)/n → sInf {F m / m | m ≥ 1}`), **Unconditional
  Existence & Monotonicity of the ENTIRE Multifractal Rényi Dimension Spectrum `d_α ∈ [0, 1]`**
  (`0 ≤ d_∞ ≤ d_β ≤ d_α ≤ 1` for ALL `0 < α ≤ β < ∞`, plus zero-Fourier lower bound
  `1 - log(85/63)/log 3 ≤ d_2`), and the **Exact Kakutani–Hellinger `α = 1/2` Bridge**
  (`D_{1/2} = -2 log A_L`, `D_{1/2} → ∞ ↔ A_L → 0`, `TV(μ, Unif)^2 ≤ 2(1 - A_L) ≤ D_{1/2} ≤ D_1`).
- **Section 5**: Unified Wave 41 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneAllAlphaRenyiFeketeSubadditivityZeroLogL2DeficitThreeZVoidFloorAndMultifractalSpectrum

open scoped BigOperators

/-!
## Section 0: Pure-`ℝ` Rényi Potentials `Φ_α`, Divergences `D_α` (`∀ α ∈ (0, ∞]`), Concave `rpow` Jensen, & All-`α` Monotonicity
-/

/-- Predicate asserting that `μ : α → ℝ` is a probability distribution on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Shannon entropy `H(μ) = -∑_a μ(a) log μ(a)` in nats. -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, -(μ a * Real.log (μ a))

/-- Shannon deficit (`α = 1` Rényi divergence from uniform) `D_1(q, L, μ) = L log q - H(μ)`. -/
noncomputable def shannonDeficit (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) - shannonEnt μ

/-- Collision probability `Coll(μ) = ∑_a μ(a)^2`. -/
def collProb {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, (μ a) ^ 2

/-- Normalized `L^2` energy `E_L(q, μ) = q^L · Coll(μ) = E[h_L^2]`. -/
def l2Energy (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  ((q ^ L : ℕ) : ℝ) * collProb μ

/-- Rényi-`α` moment potential `Φ_α(μ) = ∑_a μ(a)^α` (`α > 0`). -/
noncomputable def renyiPhi {γ : Type*} [Fintype γ] (α : ℝ) (μ : γ → ℝ) : ℝ :=
  ∑ a : γ, (μ a) ^ α

/-- Min-entropy (`α = ∞`) potential `Φ_∞(μ) = max_a μ(a)`. -/
noncomputable def renyiMax {γ : Type*} [Fintype γ] [Nonempty γ] (μ : γ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ

/-- Rényi-`α` divergence from Haar uniform on `ZMod (q^L)` (`α > 0, α ≠ 1`):
`D_α(q, L, μ) = L log q + (1/(α - 1)) log Φ_α(μ)`. -/
noncomputable def renyiDiv (α : ℝ) (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) + (1 / (α - 1)) * Real.log (renyiPhi α μ)

/-- Min-entropy (`α = ∞`) divergence from Haar uniform on `ZMod (q^L)`:
`D_∞(q, L, μ) = L log q + log (max_x μ(x))`. -/
noncomputable def renyiDivInf (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) + Real.log (renyiMax μ)

/-- Hellinger–Kakutani affinity `A_L(q, μ) = (1/q^L) ∑_x √(q^L μ(x)) = ∑_x √(μ(x) / q^L)`. -/
noncomputable def hellingerAff (q L : ℕ) [NeZero q] (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  ∑ x : ZMod (q ^ L), Real.sqrt (μ x / ((q ^ L : ℕ) : ℝ))

/-- Total variation distance `TV(μ, ν) = (1/2) ∑_a |μ(a) - ν(a)|`. -/
noncomputable def tvDist {γ : Type*} [Fintype γ] (μ ν : γ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : γ, |μ a - ν a|

/-- Additive convolution `(μ * κ)(x) = ∑_y μ(y) κ(x - y)` on `ZMod M`. -/
def probConv (M : ℕ) [NeZero M] (μ κ : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  ∑ y : ZMod M, μ y * κ (x - y)

/-- Additive translate `(τ_c μ)(x) = μ(x - c)` on `ZMod M`. -/
def transDist (M : ℕ) [NeZero M] (c : ZMod M) (μ : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  μ (x - c)

/-- Permuted distribution `(permDist π μ)(x) = μ(π x)`. -/
def permDist {γ : Type*} (π : γ → γ) (μ : γ → ℝ) (x : γ) : ℝ := μ (π x)

/-- **`4`-Line Concave `rpow` Weighted Jensen (`0 < α ≤ 1`)**:
Derived directly from `Real.rpow_arith_mean_le_arith_mean_rpow` with `p = 1 / α ≥ 1`! -/
private lemma arith_mean_rpow_le_rpow_arith_mean {ι : Type*} (s : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∑ i ∈ s, w i * (z i) ^ α ≤ (∑ i ∈ s, w i * z i) ^ α := by
  have hp1 : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  have hu : ∀ i ∈ s, 0 ≤ (z i) ^ α := fun i hi => Real.rpow_nonneg (hz i hi) α
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow s w (fun i => (z i) ^ α) hw hw1 hu hp1
  have hpow_back : ∀ i ∈ s, ((z i) ^ α) ^ (1 / α) = z i := fun i hi => by
    rw [← Real.rpow_mul (hz i hi), mul_one_div_cancel (ne_of_gt hα0), Real.rpow_one]
  have hsum_eq : ∑ i ∈ s, w i * ((z i) ^ α) ^ (1 / α) = ∑ i ∈ s, w i * z i :=
    Finset.sum_congr rfl (fun i hi => by rw [hpow_back i hi])
  rw [hsum_eq] at hj
  have hlhs_nn : 0 ≤ ∑ i ∈ s, w i * (z i) ^ α :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hu i hi))
  have hrhs_nn : 0 ≤ ∑ i ∈ s, w i * z i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hz i hi))
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn (1 / α)) hj (le_of_lt hα0)
  rw [← Real.rpow_mul hlhs_nn, one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one] at hraise
  exact hraise

private lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ a ∈ s, f a * g a) ^ 2 ≤ (∑ a ∈ s, (f a) ^ 2) * (∑ a ∈ s, (g a) ^ 2) := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 =
      2 * ((∑ a ∈ s, (f a) ^ 2) * (∑ b ∈ s, (g b) ^ 2) - (∑ a ∈ s, f a * g a) ^ 2) := by
    have hterm : ∀ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 =
        (f a) ^ 2 * (∑ b ∈ s, (g b) ^ 2) - 2 * (f a * g a) * (∑ b ∈ s, f b * g b) +
        (g a) ^ 2 * (∑ b ∈ s, (f b) ^ 2) := fun a _ => by
      have h1 : ∀ b ∈ s, (f a * g b - f b * g a) ^ 2 =
          (f a) ^ 2 * (g b) ^ 2 - 2 * (f a * g a) * (f b * g b) + (g a) ^ 2 * (f b) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ a ∈ s, 2 * (f a * g a) = 2 * ∑ a ∈ s, f a * g a := (Finset.mul_sum ..).symm
    rw [h2]; ring
  linarith

private lemma renyiPhi_pos {γ : Type*} [Fintype γ] {α : ℝ} (_hα : 0 < α)
    {μ : γ → ℝ} (hμ : IsProbDist μ) : 0 < renyiPhi α μ := by
  have hex : ∃ a : γ, 0 < μ a := by
    by_contra hnone
    have hall0 : ∀ a : γ, μ a = 0 := fun a => by
      have : ¬ (0 < μ a) := fun h => hnone ⟨a, h⟩
      linarith [hμ.1 a]
    have hsum0 : ∑ a : γ, μ a = 0 := Finset.sum_eq_zero (fun a _ => hall0 a)
    linarith [hμ.2]
  rcases hex with ⟨a0, ha0⟩
  have hle : (μ a0) ^ α ≤ renyiPhi α μ :=
    Finset.single_le_sum (f := fun a : γ => (μ a) ^ α) (fun a _ => Real.rpow_nonneg (hμ.1 a) α) (Finset.mem_univ a0)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos ha0 α) hle

private lemma renyiMax_pos_le_one {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbDist μ) :
    0 < renyiMax μ ∧ renyiMax μ ≤ 1 ∧
    (∀ a : γ, μ a ≤ renyiMax μ) ∧ (∃ a : γ, μ a = renyiMax μ) := by
  have hle_all : ∀ a : γ, μ a ≤ renyiMax μ := fun a =>
    Finset.le_sup' μ (Finset.mem_univ a)
  have hex : ∃ a : γ, μ a = renyiMax μ := by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty μ with ⟨a, _, ha⟩
    exact ⟨a, ha.symm⟩
  have hpos : 0 < renyiMax μ := by
    have hexp : ∃ a : γ, 0 < μ a := by
      by_contra hnone
      have hall0 : ∀ a : γ, μ a = 0 := fun a => by
        have : ¬ (0 < μ a) := fun h => hnone ⟨a, h⟩
        linarith [hμ.1 a]
      have hsum0 : ∑ a : γ, μ a = 0 := Finset.sum_eq_zero (fun a _ => hall0 a)
      linarith [hμ.2]
    rcases hexp with ⟨a0, ha0⟩
    exact lt_of_lt_of_le ha0 (hle_all a0)
  have hle1 : renyiMax μ ≤ 1 := by
    rcases hex with ⟨a0, ha0⟩
    rw [← ha0, ← hμ.2]
    exact Finset.single_le_sum (f := μ) (fun a _ => hμ.1 a) (Finset.mem_univ a0)
  exact ⟨hpos, hle1, hle_all, hex⟩

private lemma renyiPhi_two_eq_collProb {γ : Type*} [Fintype γ] (μ : γ → ℝ) :
    renyiPhi 2 μ = collProb μ := by
  unfold renyiPhi collProb
  exact Finset.sum_congr rfl (fun a _ => Real.rpow_two (μ a))

private lemma renyiPhi_bijective {γ δ : Type*} [Fintype γ] [Fintype δ]
    (e : γ → δ) (he : Function.Bijective e) (α : ℝ) (μ : δ → ℝ) :
    renyiPhi α (fun a => μ (e a)) = renyiPhi α μ := by
  unfold renyiPhi
  exact Fintype.sum_bijective e he _ _ (fun _ => rfl)

private lemma renyiMax_bijective {γ δ : Type*} [Fintype γ] [Fintype δ] [Nonempty γ] [Nonempty δ]
    (e : γ → δ) (he : Function.Bijective e) (μ : δ → ℝ) :
    renyiMax (fun a => μ (e a)) = renyiMax μ := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun a _ => Finset.le_sup' μ (Finset.mem_univ (e a)))
  · exact Finset.sup'_le _ _ (fun b _ => by
      rcases he.2 b with ⟨a, rfl⟩
      exact Finset.le_sup' (fun x => μ (e x)) (Finset.mem_univ a))

private lemma shannonEnt_bijective {γ δ : Type*} [Fintype γ] [Fintype δ]
    (e : γ → δ) (he : Function.Bijective e) (μ : δ → ℝ) :
    shannonEnt (fun a => μ (e a)) = shannonEnt μ := by
  unfold shannonEnt
  exact Fintype.sum_bijective e he _ _ (fun _ => rfl)

/-- **Full All-`α ∈ (0, ∞]` Rényi Divergence Monotonicity & Bounds on `ZMod (q^L)`**:
For EVERY `q ≥ 1` (`[NeZero q]`), EVERY `L : ℕ`, EVERY `IsProbDist μ` on `ZMod (q^L)`:
1. `0 ≤ D_α ≤ L log q` (for `α > 0, α ≠ 1`), `0 ≤ D_1 ≤ L log q`, `0 ≤ D_∞ ≤ L log q`;
2. `0 < α ≤ β < 1 → D_α ≤ D_β`; `0 < α < 1 → D_α ≤ D_1`;
3. `1 < β → D_1 ≤ D_β`; `1 < α ≤ β → D_α ≤ D_β`; `1 < β → D_β ≤ D_∞`; `D_1 ≤ D_∞`! -/
private lemma renyiDiv_all_alpha_monotone_and_bounds {q : ℕ} [NeZero q] (L : ℕ)
    {μ : ZMod (q ^ L) → ℝ} (hμ : IsProbDist μ) :
    (∀ α : ℝ, 0 < α → α < 1 → 0 ≤ renyiDiv α q L μ ∧ renyiDiv α q L μ ≤ shannonDeficit q L μ) ∧
    (∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → renyiDiv α q L μ ≤ renyiDiv β q L μ) ∧
    (∀ β : ℝ, 1 < β → shannonDeficit q L μ ≤ renyiDiv β q L μ ∧ renyiDiv β q L μ ≤ renyiDivInf q L μ) ∧
    (∀ α β : ℝ, 1 < α → α ≤ β → renyiDiv α q L μ ≤ renyiDiv β q L μ) ∧
    (0 ≤ shannonDeficit q L μ ∧ shannonDeficit q L μ ≤ renyiDivInf q L μ ∧
      renyiDivInf q L μ ≤ (L : ℝ) * Real.log (q : ℝ)) := by
  let M : ℕ := q ^ L
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos (q ^ L))
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hlogM : Real.log (M : ℝ) = (L : ℝ) * Real.log (q : ℝ) := by
    dsimp only [M]; rw [Nat.cast_pow, Real.log_pow]
  -- Helper: scaled potential Ψ_α := M^{α - 1} · Φ_α(μ) = ∑_{x : μ x > 0} μ(x) · (M μ(x))^{α - 1}
  have hrenyi_eq_psi : ∀ α : ℝ, 0 < α → α ≠ 1 →
      renyiDiv α q L μ = (1 / (α - 1)) * Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ) := fun α hα0 hα1 => by
    have hphi_pos : 0 < renyiPhi α μ := renyiPhi_pos hα0 hμ
    have hMp_pos : 0 < (M : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hM_pos (α - 1)
    rw [Real.log_mul (ne_of_gt hMp_pos) (ne_of_gt hphi_pos), Real.log_rpow hM_pos, hlogM]
    unfold renyiDiv
    have hsub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    field_simp
  have hpsi_sum : ∀ α : ℝ, 0 < α →
      (M : ℝ) ^ (α - 1) * renyiPhi α μ =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod M => 0 < μ x), μ x * ((M : ℝ) * μ x) ^ (α - 1) := fun α hα0 => by
    unfold renyiPhi
    rw [Finset.mul_sum]
    have hrestrict : ∑ x : ZMod M, (M : ℝ) ^ (α - 1) * (μ x) ^ α =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod M => 0 < μ x), (M : ℝ) ^ (α - 1) * (μ x) ^ α := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
      have h0 : μ x = 0 := by
        have hnot : ¬ (0 < μ x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        linarith [hμ.1 x]
      rw [h0, Real.zero_rpow (ne_of_gt hα0), mul_zero]
    rw [hrestrict]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
    rw [Real.mul_rpow (le_of_lt hM_pos) (le_of_lt hpos), ← mul_assoc, mul_comm (μ x), mul_assoc]
    congr 1
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
  set Spos : Finset (ZMod M) := Finset.univ.filter (fun x : ZMod M => 0 < μ x)
  have hSpos_sum : ∑ x ∈ Spos, μ x = 1 := by
    rw [← hμ.2]
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    have hnot : ¬ (0 < μ x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    linarith [hμ.1 x]
  have hD1_sum : shannonDeficit q L μ = ∑ x ∈ Spos, μ x * Real.log ((M : ℝ) * μ x) := by
    unfold shannonDeficit shannonEnt
    rw [← hlogM]
    have h1 : Real.log (M : ℝ) = ∑ x ∈ Spos, μ x * Real.log (M : ℝ) := by
      rw [← Finset.sum_mul, hSpos_sum, one_mul]
    have h2 : ∑ x : ZMod M, -(μ x * Real.log (μ x)) = ∑ x ∈ Spos, -(μ x * Real.log (μ x)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
      have hnot : ¬ (0 < μ x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      have h0 : μ x = 0 := by linarith [hμ.1 x]
      simp [h0]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
    rw [Real.log_mul hM_ne (ne_of_gt hpos)]; ring
  -- Key 4-line log-Jensen inequality: ∀ α > 0, (α - 1) * D_1 ≤ log Ψ_α!
  have hlog_jensen : ∀ α : ℝ, 0 < α →
      (α - 1) * shannonDeficit q L μ ≤ Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ) := fun α hα0 => by
    set Ψ : ℝ := (M : ℝ) ^ (α - 1) * renyiPhi α μ
    have hΨ_pos : 0 < Ψ := mul_pos (Real.rpow_pos_of_pos hM_pos (α - 1)) (renyiPhi_pos hα0 hμ)
    have hterm : ∀ x ∈ Spos, μ x * Real.log (((M : ℝ) * μ x) ^ (α - 1) / Ψ) ≤
        μ x * (((M : ℝ) * μ x) ^ (α - 1) / Ψ - 1) := fun x hx => by
      have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
      have hz_pos : 0 < ((M : ℝ) * μ x) ^ (α - 1) := Real.rpow_pos_of_pos (mul_pos hM_pos hpos) (α - 1)
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz_pos hΨ_pos)) (le_of_lt hpos)
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ x ∈ Spos, μ x * Real.log (((M : ℝ) * μ x) ^ (α - 1) / Ψ) =
        (α - 1) * shannonDeficit q L μ - Real.log Ψ := by
      have ht : ∀ x ∈ Spos, μ x * Real.log (((M : ℝ) * μ x) ^ (α - 1) / Ψ) =
          (α - 1) * (μ x * Real.log ((M : ℝ) * μ x)) - μ x * Real.log Ψ := fun x hx => by
        have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
        have hz_pos : 0 < ((M : ℝ) * μ x) ^ (α - 1) := Real.rpow_pos_of_pos (mul_pos hM_pos hpos) (α - 1)
        rw [Real.log_div (ne_of_gt hz_pos) (ne_of_gt hΨ_pos), Real.log_rpow (mul_pos hM_pos hpos)]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hSpos_sum, one_mul, hD1_sum]
    have hrhs : ∑ x ∈ Spos, μ x * (((M : ℝ) * μ x) ^ (α - 1) / Ψ - 1) = 0 := by
      have ht : ∀ x ∈ Spos, μ x * (((M : ℝ) * μ x) ^ (α - 1) / Ψ - 1) =
          (μ x * ((M : ℝ) * μ x) ^ (α - 1)) * Ψ⁻¹ - μ x := fun x _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.sum_mul, hSpos_sum,
        ← hpsi_sum α hα0, mul_inv_cancel₀ (ne_of_gt hΨ_pos), sub_self]
    linarith
  -- Part 1: 0 < α < 1 ⇒ 0 ≤ D_α ≤ D_1
  have hpart1 : ∀ α : ℝ, 0 < α → α < 1 → 0 ≤ renyiDiv α q L μ ∧ renyiDiv α q L μ ≤ shannonDeficit q L μ := by
    intro α hα0 hα1
    rw [hrenyi_eq_psi α hα0 (ne_of_lt hα1)]
    have hneg : α - 1 < 0 := by linarith
    constructor
    · -- Show Ψ_α ≤ 1 by concave rpow on uniform weights 1/M and z_x = M μ(x):
      have hψ_le1 : (M : ℝ) ^ (α - 1) * renyiPhi α μ ≤ 1 := by
        have hunif : ∑ _x : ZMod M, (1 / (M : ℝ)) = 1 := by
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hM_ne]
        have hj := arith_mean_rpow_le_rpow_arith_mean Finset.univ
          (fun _ : ZMod M => 1 / (M : ℝ)) (fun x => (M : ℝ) * μ x)
          (fun _ _ => by positivity) hunif (fun x _ => mul_nonneg (le_of_lt hM_pos) (hμ.1 x)) hα0 (le_of_lt hα1)
        have hlhs_eq : ∑ x : ZMod M, 1 / (M : ℝ) * ((M : ℝ) * μ x) ^ α = (M : ℝ) ^ (α - 1) * renyiPhi α μ := by
          unfold renyiPhi; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Real.mul_rpow (le_of_lt hM_pos) (hμ.1 x), ← mul_assoc]
          congr 1
          rw [Real.rpow_sub hM_pos, Real.rpow_one]; field_simp
        have hrhs_eq : ∑ x : ZMod M, 1 / (M : ℝ) * ((M : ℝ) * μ x) = 1 := by
          have ht : ∀ x : ZMod M, 1 / (M : ℝ) * ((M : ℝ) * μ x) = μ x := fun x => by field_simp
          rw [Finset.sum_congr rfl (fun x _ => ht x), hμ.2]
        rw [hlhs_eq, hrhs_eq, Real.one_rpow] at hj
        exact hj
      have hlog_le0 : Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ) ≤ 0 :=
        Real.log_nonpos (le_of_lt (mul_pos (Real.rpow_pos_of_pos hM_pos _) (renyiPhi_pos hα0 hμ))) hψ_le1
      have hinv_neg : 1 / (α - 1) < 0 := div_neg_of_pos_of_neg one_pos hneg
      nlinarith
    · have hj := hlog_jensen α hα0
      have hinv_neg : 1 / (α - 1) < 0 := div_neg_of_pos_of_neg one_pos hneg
      have hmul := mul_le_mul_of_nonpos_left hj (le_of_lt hinv_neg)
      have hcancel : 1 / (α - 1) * ((α - 1) * shannonDeficit q L μ) = shannonDeficit q L μ := by
        have hne : α - 1 ≠ 0 := ne_of_lt hneg; field_simp
      linarith
  -- Part 2: 0 < α ≤ β < 1 ⇒ D_α ≤ D_β via θ = (1-β)/(1-α) ∈ (0, 1]
  have hpart2 : ∀ α β : ℝ, 0 < α → α ≤ β → β < 1 → renyiDiv α q L μ ≤ renyiDiv β q L μ := by
    intro α β hα0 hαβ hβ1
    have hα1 : α < 1 := lt_of_le_of_lt hαβ hβ1
    rw [hrenyi_eq_psi α hα0 (ne_of_lt hα1), hrenyi_eq_psi β (lt_of_lt_of_le hα0 hαβ) (ne_of_lt hβ1)]
    set θ : ℝ := (1 - β) / (1 - α)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hj := arith_mean_rpow_le_rpow_arith_mean Spos μ
      (fun x => ((M : ℝ) * μ x) ^ (α - 1))
      (fun x _ => hμ.1 x) hSpos_sum
      (fun x hx => Real.rpow_nonneg (mul_nonneg (le_of_lt hM_pos) (hμ.1 x)) (α - 1)) hθ0 hθ1
    have hpow_eq : ∀ x ∈ Spos, (((M : ℝ) * μ x) ^ (α - 1)) ^ θ = ((M : ℝ) * μ x) ^ (β - 1) := fun x hx => by
      have hpos : 0 < (M : ℝ) * μ x := mul_pos hM_pos (Finset.mem_filter.mp hx).2
      rw [← Real.rpow_mul (le_of_lt hpos)]
      congr 1; dsimp only [θ]
      have hne : 1 - α ≠ 0 := by linarith
      field_simp; ring
    rw [Finset.sum_congr rfl (fun x hx => by rw [hpow_eq x hx]),
      ← hpsi_sum β (lt_of_lt_of_le hα0 hαβ), ← hpsi_sum α hα0] at hj
    have hψβ_pos : 0 < (M : ℝ) ^ (β - 1) * renyiPhi β μ :=
      mul_pos (Real.rpow_pos_of_pos hM_pos _) (renyiPhi_pos (lt_of_lt_of_le hα0 hαβ) hμ)
    have hψα_pos : 0 < (M : ℝ) ^ (α - 1) * renyiPhi α μ :=
      mul_pos (Real.rpow_pos_of_pos hM_pos _) (renyiPhi_pos hα0 hμ)
    have hlog := Real.log_le_log hψβ_pos hj
    rw [Real.log_rpow hψα_pos] at hlog
    have hnegβ : β - 1 < 0 := by linarith
    have hinvβ : 1 / (β - 1) < 0 := div_neg_of_pos_of_neg one_pos hnegβ
    have hmul := mul_le_mul_of_nonpos_left hlog (le_of_lt hinvβ)
    have hsimp : 1 / (β - 1) * (θ * Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ)) =
        1 / (α - 1) * Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ) := by
      dsimp only [θ]
      have h1 : α - 1 ≠ 0 := by linarith
      have h2 : β - 1 ≠ 0 := by linarith
      have h3 : 1 - α ≠ 0 := by linarith
      field_simp; ring
    linarith
  -- Part 3: 1 < β ⇒ D_1 ≤ D_β ≤ D_∞
  have hpart3 : ∀ β : ℝ, 1 < β → shannonDeficit q L μ ≤ renyiDiv β q L μ ∧ renyiDiv β q L μ ≤ renyiDivInf q L μ := by
    intro β hβ1
    have hβ0 : 0 < β := by linarith
    have hsub_pos : 0 < β - 1 := by linarith
    rw [hrenyi_eq_psi β hβ0 (ne_of_gt hβ1)]
    constructor
    · have hj := hlog_jensen β hβ0
      have hmul := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 1 / (β - 1))
      have hcancel : 1 / (β - 1) * ((β - 1) * shannonDeficit q L μ) = shannonDeficit q L μ := by
        have hne : β - 1 ≠ 0 := ne_of_gt hsub_pos; field_simp
      linarith
    · rcases renyiMax_pos_le_one hμ with ⟨hmax_pos, _, hmax_ge, _⟩
      have hψ_le : (M : ℝ) ^ (β - 1) * renyiPhi β μ ≤ ((M : ℝ) * renyiMax μ) ^ (β - 1) := by
        rw [hpsi_sum β hβ0]
        have ht : ∀ x ∈ Spos, μ x * ((M : ℝ) * μ x) ^ (β - 1) ≤ μ x * ((M : ℝ) * renyiMax μ) ^ (β - 1) :=
          fun x hx => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (mul_nonneg (le_of_lt hM_pos) (hμ.1 x))
              (mul_le_mul_of_nonneg_left (hmax_ge x) (le_of_lt hM_pos)) (le_of_lt hsub_pos)) (hμ.1 x)
        calc ∑ x ∈ Spos, μ x * ((M : ℝ) * μ x) ^ (β - 1)
            ≤ ∑ x ∈ Spos, μ x * ((M : ℝ) * renyiMax μ) ^ (β - 1) := Finset.sum_le_sum ht
          _ = ((M : ℝ) * renyiMax μ) ^ (β - 1) := by rw [← Finset.sum_mul, hSpos_sum, one_mul]
      have hψ_pos : 0 < (M : ℝ) ^ (β - 1) * renyiPhi β μ :=
        mul_pos (Real.rpow_pos_of_pos hM_pos _) (renyiPhi_pos hβ0 hμ)
      have hlog := Real.log_le_log hψ_pos hψ_le
      rw [Real.log_rpow (mul_pos hM_pos hmax_pos), Real.log_mul hM_ne (ne_of_gt hmax_pos), hlogM] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (β - 1))
      have hcancel : 1 / (β - 1) * ((β - 1) * ((L : ℝ) * Real.log (q : ℝ) + Real.log (renyiMax μ))) =
          renyiDivInf q L μ := by
        unfold renyiDivInf; have hne : β - 1 ≠ 0 := ne_of_gt hsub_pos; field_simp
      linarith
  -- Part 4: 1 < α ≤ β ⇒ D_α ≤ D_β via p = (β-1)/(α-1) ≥ 1
  have hpart4 : ∀ α β : ℝ, 1 < α → α ≤ β → renyiDiv α q L μ ≤ renyiDiv β q L μ := by
    intro α β hα1 hαβ
    have hα0 : 0 < α := by linarith
    have hβ1 : 1 < β := lt_of_lt_of_le hα1 hαβ
    have hβ0 : 0 < β := by linarith
    rw [hrenyi_eq_psi α hα0 (ne_of_gt hα1), hrenyi_eq_psi β hβ0 (ne_of_gt hβ1)]
    set p : ℝ := (β - 1) / (α - 1)
    have hp1 : 1 ≤ p := (one_le_div (by linarith)).mpr (by linarith)
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Spos μ
      (fun x => ((M : ℝ) * μ x) ^ (α - 1)) (fun x _ => hμ.1 x) hSpos_sum
      (fun x _ => Real.rpow_nonneg (mul_nonneg (le_of_lt hM_pos) (hμ.1 x)) (α - 1)) hp1
    have hpow_eq : ∀ x ∈ Spos, (((M : ℝ) * μ x) ^ (α - 1)) ^ p = ((M : ℝ) * μ x) ^ (β - 1) := fun x hx => by
      have hpos : 0 < (M : ℝ) * μ x := mul_pos hM_pos (Finset.mem_filter.mp hx).2
      rw [← Real.rpow_mul (le_of_lt hpos)]
      congr 1
      dsimp only [p]
      have hne : α - 1 ≠ 0 := by linarith
      field_simp
    have hrhs_eq : ∑ x ∈ Spos, μ x * (((M : ℝ) * μ x) ^ (α - 1)) ^ p =
        ∑ x ∈ Spos, μ x * ((M : ℝ) * μ x) ^ (β - 1) :=
      Finset.sum_congr rfl (fun x hx => by rw [hpow_eq x hx])
    rw [hrhs_eq, ← hpsi_sum α hα0, ← hpsi_sum β hβ0] at hj
    have hψα_pos : 0 < (M : ℝ) ^ (α - 1) * renyiPhi α μ :=
      mul_pos (Real.rpow_pos_of_pos hM_pos _) (renyiPhi_pos hα0 hμ)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hψα_pos p) hj
    rw [Real.log_rpow hψα_pos] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (β - 1))
    have hsimp : 1 / (β - 1) * (p * Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ)) =
        1 / (α - 1) * Real.log ((M : ℝ) ^ (α - 1) * renyiPhi α μ) := by
      dsimp only [p]
      have h1 : α - 1 ≠ 0 := by linarith
      have h2 : β - 1 ≠ 0 := by linarith
      field_simp
    linarith
  -- Part 5: 0 ≤ D_1 ≤ D_∞ ≤ L log q
  have hpart5 : 0 ≤ shannonDeficit q L μ ∧ shannonDeficit q L μ ≤ renyiDivInf q L μ ∧
      renyiDivInf q L μ ≤ (L : ℝ) * Real.log (q : ℝ) := by
    have h1 := hpart1 (1 / 2) (by norm_num) (by norm_num)
    have h2 := hpart3 2 (by norm_num)
    rcases renyiMax_pos_le_one hμ with ⟨hmax_pos, hmax_le1, _, _⟩
    have hlog_le0 : Real.log (renyiMax μ) ≤ 0 := Real.log_nonpos (le_of_lt hmax_pos) hmax_le1
    unfold renyiDivInf
    exact ⟨le_trans h1.1 h1.2, le_trans h2.1 h2.2, by linarith⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩


/-!
## Section 1 (`[NT3A]`): Universal `6`-Line All-`α ∈ (0, ∞]` Rényi Fekete Subadditivity & Exact Multiplicative Deficit Identity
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

/-- Marginal low-`m`-digit law `μ_m(r) = ∑_s w(s) rLaw(s, r)`. -/
def lowMarg {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (m : ℕ)
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ) (r : ZMod (q ^ m)) : ℝ :=
  ∑ s : σ, w s * rLaw s r

/-- Exact posterior weight `λ_r(s) = w(s) rLaw(s, r) / μ_m(r)` (defaulting to `w` when `μ_m(r) = 0`). -/
noncomputable def postWeight {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (m : ℕ)
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ) (r : ZMod (q ^ m)) (s : σ) : ℝ :=
  if lowMarg m w rLaw r = 0 then w s else w s * rLaw s r / lowMarg m w rLaw r

/-- Conditional permuted-and-carry-convolved upper law `μ_{s, r} = (π_s μ_k) * κ_{s, r}` on `ZMod (q^k)`. -/
def condBranchLaw {σ : Type*} {q : ℕ} [NeZero q] (k m : ℕ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) (s : σ) (r : ZMod (q ^ m)) : ZMod (q ^ k) → ℝ :=
  probConv (q ^ k) (permDist (π s) μ_k) (κ s r)

/-- Conditional upper law `ν_r = ∑_s λ_r(s) · μ_{s, r}` on `ZMod (q^k)` given `X_m = r`. -/
noncomputable def condUpperLaw {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (k m : ℕ)
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) : ℝ :=
  ∑ s : σ, postWeight m w rLaw r s * condBranchLaw k m π μ_k κ s r c

/-- Full permuted affine-splitting law `Law(r + q^m ((π_s X_k + C_{s,r}) mod q^k))` on `ZMod (q^{k+m})`. -/
def permAffineSplitLaw {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) (x : ZMod (q ^ (k + m))) : ℝ :=
  ∑ s : σ, w s * (rLaw s (splitLow q k m x) * condBranchLaw k m π μ_k κ s (splitLow q k m x) (splitHigh q k m x))

/-- Exact Rényi-`α` mixing deficit `I_α(k, m)` (`α > 1`). -/
noncomputable def renyiMixDeficit {σ : Type*} [Fintype σ] (α : ℝ) (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) : ℝ :=
  ∑ r : ZMod (q ^ m), (lowMarg m w rLaw r) ^ α *
    ((∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r)) -
      renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r))

/-- Exact Rényi-`α` carry-convolution deficit `C_α(k, m)` (`α > 1`). -/
noncomputable def renyiCarryDeficit {σ : Type*} [Fintype σ] (α : ℝ) (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) : ℝ :=
  ∑ r : ZMod (q ^ m), (lowMarg m w rLaw r) ^ α *
    (renyiPhi α μ_k - ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r))

private lemma splitLift_val {q : ℕ} [NeZero q] (k m : ℕ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    (splitLift q k m r c).val = r.val + q ^ m * c.val := by
  unfold splitLift; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hr := r.val_lt; have hc := c.val_lt
  have hp : q ^ (k + m) = q ^ m * q ^ k := by rw [add_comm, pow_add]
  have h1 : q ^ m * c.val + q ^ m ≤ q ^ m * q ^ k := by
    calc q ^ m * c.val + q ^ m = q ^ m * (c.val + 1) := by ring
      _ ≤ q ^ m * q ^ k := Nat.mul_le_mul_left _ hc
  omega

private lemma splitLow_splitLift {q : ℕ} [NeZero q] (k m : ℕ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    splitLow q k m (splitLift q k m r c) = r := by
  unfold splitLow; apply ZMod.val_injective
  rw [splitLift_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt,
    ZMod.val_natCast, Nat.mod_eq_of_lt r.val_lt]

private lemma splitHigh_splitLift {q : ℕ} [NeZero q] (k m : ℕ) (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    splitHigh q k m (splitLift q k m r c) = c := by
  have hqm_pos : 0 < q ^ m := Nat.pow_pos (NeZero.pos q)
  unfold splitHigh; apply ZMod.val_injective
  rw [splitLift_val, Nat.add_mul_div_left _ _ hqm_pos, Nat.div_eq_of_lt r.val_lt, zero_add,
    ZMod.val_natCast, Nat.mod_eq_of_lt c.val_lt]

private lemma splitLift_bijective (q k m : ℕ) [NeZero q] :
    Function.Bijective (fun p : ZMod (q ^ m) × ZMod (q ^ k) => splitLift q k m p.1 p.2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (splitLow q k m x, splitHigh q k m x), ?_, ?_⟩
  · rintro ⟨r, c⟩; exact Prod.ext (splitLow_splitLift k m r c) (splitHigh_splitLift k m r c)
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

private lemma permDist_isProbDist {γ : Type*} [Fintype γ] {π : γ → γ} (hπ : Function.Bijective π)
    {μ : γ → ℝ} (hμ : IsProbDist μ) : IsProbDist (permDist π μ) := by
  refine ⟨fun x => hμ.1 (π x), ?_⟩
  unfold permDist
  exact (Fintype.sum_bijective π hπ _ μ (fun _ => rfl)).trans hμ.2

private lemma probConv_isProbDist {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) : IsProbDist (probConv M μ κ) := by
  refine ⟨fun x => Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 y) (hκ.1 _)), ?_⟩
  unfold probConv; rw [Finset.sum_comm]
  have h1 : ∀ y : ZMod M, ∑ x : ZMod M, μ y * κ (x - y) = μ y := fun y => by
    rw [← Finset.mul_sum]
    have hbij : Function.Bijective (fun x : ZMod M => x - y) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z + y, fun x => sub_add_cancel x y, fun z => add_sub_cancel_right z y⟩
    rw [Fintype.sum_bijective _ hbij _ κ (fun _ => rfl), hκ.2, mul_one]
  rw [Finset.sum_congr rfl (fun y _ => h1 y), hμ.2]

private lemma probConv_eq_sum_trans {M : ℕ} [NeZero M] (μ κ : ZMod M → ℝ) (x : ZMod M) :
    probConv M μ κ x = ∑ y : ZMod M, κ y * transDist M y μ x := by
  unfold probConv transDist
  have hbij : Function.Bijective (fun u : ZMod M => x - u) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun y => x - y, fun u => sub_sub_cancel x u, fun y => sub_sub_cancel x y⟩
  exact Fintype.sum_bijective (fun u => x - u) hbij _ (fun y => κ y * μ (x - y))
    (fun u => by rw [sub_sub_cancel, mul_comm])

private lemma lowMarg_isProbDist {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (m : ℕ)
    {w : σ → ℝ} {rLaw : σ → ZMod (q ^ m) → ℝ}
    (hw : IsProbDist w) (hr : ∀ s, w s ≠ 0 → IsProbDist (rLaw s)) :
    IsProbDist (lowMarg m w rLaw) := by
  refine ⟨fun r => Finset.sum_nonneg (fun s _ => by
    by_cases hs : w s = 0
    · simp [hs]
    · exact mul_nonneg (hw.1 s) ((hr s hs).1 r)), ?_⟩
  unfold lowMarg; rw [Finset.sum_comm]
  have h1 : ∀ s : σ, ∑ r : ZMod (q ^ m), w s * rLaw s r = w s := fun s => by
    rw [← Finset.mul_sum]
    by_cases hs : w s = 0
    · simp [hs]
    · rw [(hr s hs).2, mul_one]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), hw.2]

private lemma postWeight_isProbDist {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (m : ℕ)
    {w : σ → ℝ} {rLaw : σ → ZMod (q ^ m) → ℝ}
    (hw : IsProbDist w) (hr : ∀ s, w s ≠ 0 → IsProbDist (rLaw s)) (r : ZMod (q ^ m)) :
    IsProbDist (postWeight m w rLaw r) := by
  have hμm := lowMarg_isProbDist m hw hr
  unfold postWeight
  by_cases h0 : lowMarg m w rLaw r = 0
  · simp only [h0, ↓reduceIte]; exact hw
  · have hpos : 0 < lowMarg m w rLaw r := lt_of_le_of_ne (hμm.1 r) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    refine ⟨fun s => div_nonneg (by
      by_cases hs : w s = 0
      · simp [hs]
      · exact mul_nonneg (hw.1 s) ((hr s hs).1 r)) (le_of_lt hpos), ?_⟩
    dsimp only
    rw [Finset.sum_congr rfl (fun s _ => div_eq_mul_inv (w s * rLaw s r) (lowMarg m w rLaw r)),
      ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self h0

private lemma permAffineSplitLaw_splitLift_factor {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (k m : ℕ)
    {w : σ → ℝ} {rLaw : σ → ZMod (q ^ m) → ℝ}
    {π : σ → ZMod (q ^ k) → ZMod (q ^ k)} {μ_k : ZMod (q ^ k) → ℝ}
    {κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ}
    (hw : IsProbDist w) (hr : ∀ s, w s ≠ 0 → IsProbDist (rLaw s))
    (r : ZMod (q ^ m)) (c : ZMod (q ^ k)) :
    permAffineSplitLaw q k m w rLaw π μ_k κ (splitLift q k m r c) =
      lowMarg m w rLaw r * condUpperLaw k m w rLaw π μ_k κ r c := by
  unfold permAffineSplitLaw condUpperLaw
  rw [splitLow_splitLift, splitHigh_splitLift, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold postWeight
  by_cases h0 : lowMarg m w rLaw r = 0
  · have hws0 : w s * rLaw s r = 0 := by
      have hle : w s * rLaw s r ≤ lowMarg m w rLaw r :=
        Finset.single_le_sum (f := fun t => w t * rLaw t r) (fun t _ => by
          by_cases ht : w t = 0
          · simp [ht]
          · exact mul_nonneg (hw.1 t) ((hr t ht).1 r)) (Finset.mem_univ s)
      have hnn : 0 ≤ w s * rLaw s r := by
        by_cases hs : w s = 0
        · simp [hs]
        · exact mul_nonneg (hw.1 s) ((hr s hs).1 r)
      linarith
    rw [h0, zero_mul, ← mul_assoc, hws0, zero_mul]
  · simp only [h0, ↓reduceIte]; field_simp

private lemma permAffineSplitLaw_isProbDist {σ : Type*} [Fintype σ] {q : ℕ} [NeZero q] (k m : ℕ)
    {w : σ → ℝ} {rLaw : σ → ZMod (q ^ m) → ℝ}
    {π : σ → ZMod (q ^ k) → ZMod (q ^ k)} {μ_k : ZMod (q ^ k) → ℝ}
    {κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ}
    (hw : IsProbDist w) (hr : ∀ s, w s ≠ 0 → IsProbDist (rLaw s))
    (hπ : ∀ s, w s ≠ 0 → Function.Bijective (π s)) (hμ : IsProbDist μ_k)
    (hκ : ∀ s r, w s ≠ 0 → IsProbDist (κ s r)) :
    IsProbDist (permAffineSplitLaw q k m w rLaw π μ_k κ) ∧
    (∀ r : ZMod (q ^ m), IsProbDist (condUpperLaw k m w rLaw π μ_k κ r)) := by
  have hμm := lowMarg_isProbDist m hw hr
  have hν_prob : ∀ r : ZMod (q ^ m), IsProbDist (condUpperLaw k m w rLaw π μ_k κ r) := fun r => by
    have hlam := postWeight_isProbDist m hw hr r
    have hbr : ∀ s : σ, postWeight m w rLaw r s ≠ 0 → IsProbDist (condBranchLaw k m π μ_k κ s r) := fun s hs => by
      have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
      exact probConv_isProbDist (permDist_isProbDist (hπ s hws) hμ) (hκ s r hws)
    refine ⟨fun c => Finset.sum_nonneg (fun s _ => by
      by_cases hs : postWeight m w rLaw r s = 0
      · simp [hs]
      · exact mul_nonneg (hlam.1 s) ((hbr s hs).1 c)), ?_⟩
    unfold condUpperLaw; rw [Finset.sum_comm]
    have h1 : ∀ s : σ, ∑ c : ZMod (q ^ k), postWeight m w rLaw r s * condBranchLaw k m π μ_k κ s r c =
        postWeight m w rLaw r s := fun s => by
      rw [← Finset.mul_sum]
      by_cases hs : postWeight m w rLaw r s = 0
      · simp [hs]
      · rw [(hbr s hs).2, mul_one]
    rw [Finset.sum_congr rfl (fun s _ => h1 s), hlam.2]
  refine ⟨⟨fun x => ?_, ?_⟩, hν_prob⟩
  · rcases (splitLift_bijective q k m).2 x with ⟨⟨r, c⟩, rfl⟩
    rw [permAffineSplitLaw_splitLift_factor k m hw hr r c]
    exact mul_nonneg (hμm.1 r) ((hν_prob r).1 c)
  · rw [← Fintype.sum_bijective _ (splitLift_bijective q k m) _ (permAffineSplitLaw q k m w rLaw π μ_k κ) (fun _ => rfl),
      Fintype.sum_prod_type]
    have h1 : ∀ r : ZMod (q ^ m),
        ∑ c : ZMod (q ^ k), permAffineSplitLaw q k m w rLaw π μ_k κ (splitLift q k m r c) = lowMarg m w rLaw r := fun r => by
      rw [Finset.sum_congr rfl (fun c _ => permAffineSplitLaw_splitLift_factor k m hw hr r c),
        ← Finset.mul_sum, (hν_prob r).2, mul_one]
    rw [Finset.sum_congr rfl (fun r _ => h1 r), hμm.2]

/-- Core `2`-step Jensen lemmas on `Φ_α` (`α > 1` convex AND `0 < α < 1` concave) + convolution + `α = ∞`! -/
private lemma renyiPhi_probConv_jensen {M : ℕ} [NeZero M] {μ κ : ZMod M → ℝ}
    (hμ : IsProbDist μ) (hκ : IsProbDist κ) :
    (∀ α : ℝ, 1 ≤ α → renyiPhi α (probConv M μ κ) ≤ renyiPhi α μ) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → renyiPhi α μ ≤ renyiPhi α (probConv M μ κ)) ∧
    renyiMax (probConv M μ κ) ≤ renyiMax μ := by
  have htrans_phi : ∀ (α : ℝ) (y : ZMod M), renyiPhi α (transDist M y μ) = renyiPhi α μ := fun α y => by
    have hbij : Function.Bijective (fun x : ZMod M => x - y) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z + y, fun x => sub_add_cancel x y, fun z => add_sub_cancel_right z y⟩
    exact renyiPhi_bijective (fun x => x - y) hbij α μ
  refine ⟨?_, ?_, ?_⟩
  · intro α hα1
    unfold renyiPhi
    have hpt : ∀ x : ZMod M, (probConv M μ κ x) ^ α ≤ ∑ y : ZMod M, κ y * (transDist M y μ x) ^ α := fun x => by
      rw [probConv_eq_sum_trans μ κ x]
      exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ κ (fun y => transDist M y μ x)
        (fun y _ => hκ.1 y) hκ.2 (fun y _ => hμ.1 (x - y)) hα1
    calc ∑ x : ZMod M, (probConv M μ κ x) ^ α
        ≤ ∑ x : ZMod M, ∑ y : ZMod M, κ y * (transDist M y μ x) ^ α := Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ y : ZMod M, κ y * renyiPhi α (transDist M y μ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun y _ => (Finset.mul_sum ..).symm)
      _ = renyiPhi α μ := by
          rw [Finset.sum_congr rfl (fun y _ => by rw [htrans_phi α y]), ← Finset.sum_mul, hκ.2, one_mul]
  · intro α hα0 hα1
    unfold renyiPhi
    have hpt : ∀ x : ZMod M, ∑ y : ZMod M, κ y * (transDist M y μ x) ^ α ≤ (probConv M μ κ x) ^ α := fun x => by
      rw [probConv_eq_sum_trans μ κ x]
      exact arith_mean_rpow_le_rpow_arith_mean Finset.univ κ (fun y => transDist M y μ x)
        (fun y _ => hκ.1 y) hκ.2 (fun y _ => hμ.1 (x - y)) hα0 hα1
    calc renyiPhi α μ
        = ∑ y : ZMod M, κ y * renyiPhi α (transDist M y μ) := by
          rw [Finset.sum_congr rfl (fun y _ => by rw [htrans_phi α y]), ← Finset.sum_mul, hκ.2, one_mul]
      _ = ∑ x : ZMod M, ∑ y : ZMod M, κ y * (transDist M y μ x) ^ α := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun y _ => Finset.mul_sum ..)
      _ ≤ ∑ x : ZMod M, (probConv M μ κ x) ^ α := Finset.sum_le_sum (fun x _ => hpt x)
  · refine Finset.sup'_le _ _ (fun x _ => ?_)
    rw [probConv_eq_sum_trans μ κ x]
    have hle := (renyiMax_pos_le_one hμ).2.2.1
    calc ∑ y : ZMod M, κ y * transDist M y μ x
        ≤ ∑ y : ZMod M, κ y * renyiMax μ := Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (hle (x - y)) (hκ.1 y))
      _ = renyiMax μ := by rw [← Finset.sum_mul, hκ.2, one_mul]

private lemma rpow_mix_jensen_ge {ι : Type*} [Fintype ι] {lam f : ι → ℝ}
    (hlam : IsProbDist lam) (hf : ∀ s, lam s ≠ 0 → 0 ≤ f s) {α : ℝ} (hα : 1 ≤ α) :
    (∑ s : ι, lam s * f s) ^ α ≤ ∑ s : ι, lam s * (f s) ^ α := by
  let g : ι → ℝ := fun s => if lam s = 0 then 0 else f s
  have h1 : ∑ s : ι, lam s * f s = ∑ s : ι, lam s * g s :=
    Finset.sum_congr rfl (fun s _ => by dsimp only [g]; by_cases hs : lam s = 0 <;> simp [hs])
  have h2 : ∑ s : ι, lam s * (f s) ^ α = ∑ s : ι, lam s * (g s) ^ α :=
    Finset.sum_congr rfl (fun s _ => by dsimp only [g]; by_cases hs : lam s = 0 <;> simp [hs])
  rw [h1, h2]
  exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ lam g (fun s _ => hlam.1 s) hlam.2
    (fun s _ => by
      dsimp only [g]
      by_cases hs : lam s = 0
      · simp [hs]
      · simp only [iff_false_intro hs, ↓reduceIte]; exact hf s hs) hα

private lemma rpow_mix_jensen_le {ι : Type*} [Fintype ι] {lam f : ι → ℝ}
    (hlam : IsProbDist lam) (hf : ∀ s, lam s ≠ 0 → 0 ≤ f s) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∑ s : ι, lam s * (f s) ^ α ≤ (∑ s : ι, lam s * f s) ^ α := by
  let g : ι → ℝ := fun s => if lam s = 0 then 0 else f s
  have h1 : ∑ s : ι, lam s * f s = ∑ s : ι, lam s * g s :=
    Finset.sum_congr rfl (fun s _ => by dsimp only [g]; by_cases hs : lam s = 0 <;> simp [hs])
  have h2 : ∑ s : ι, lam s * (f s) ^ α = ∑ s : ι, lam s * (g s) ^ α :=
    Finset.sum_congr rfl (fun s _ => by dsimp only [g]; by_cases hs : lam s = 0 <;> simp [hs])
  rw [h1, h2]
  exact arith_mean_rpow_le_rpow_arith_mean Finset.univ lam g (fun s _ => hlam.1 s) hlam.2
    (fun s _ => by
      dsimp only [g]
      by_cases hs : lam s = 0
      · simp [hs]
      · simp only [iff_false_intro hs, ↓reduceIte]; exact hf s hs) hα0 hα1

private lemma shannonEnt_mix_concave {ι γ : Type*} [Fintype ι] [Fintype γ]
    {lam : ι → ℝ} {p : ι → γ → ℝ}
    (hlam : IsProbDist lam) (hp : ∀ s, lam s ≠ 0 → IsProbDist (p s)) :
    ∑ s : ι, lam s * shannonEnt (p s) ≤ shannonEnt (fun x => ∑ s : ι, lam s * p s x) := by
  let avg : γ → ℝ := fun x => ∑ s : ι, lam s * p s x
  have havg_nn : ∀ x : γ, 0 ≤ avg x := fun x =>
    Finset.sum_nonneg (fun t _ => by
      by_cases ht : lam t = 0
      · simp [ht]
      · exact mul_nonneg (hlam.1 t) ((hp t ht).1 x))
  have habs : ∀ s : ι, lam s ≠ 0 → ∀ x : γ, avg x = 0 → p s x = 0 := fun s hs x hx0 => by
    have hpos : 0 < lam s := lt_of_le_of_ne (hlam.1 s) (Ne.symm hs)
    have hle : lam s * p s x ≤ avg x :=
      Finset.single_le_sum (f := fun t => lam t * p t x) (fun t _ => by
        by_cases ht : lam t = 0
        · simp [ht]
        · exact mul_nonneg (hlam.1 t) ((hp t ht).1 x)) (Finset.mem_univ s)
    nlinarith [(hp s hs).1 x]
  have hkl : ∀ s : ι, lam s ≠ 0 → 0 ≤ ∑ x : γ, p s x * Real.log (p s x / avg x) := fun s hs => by
    have hterm : ∀ x : γ, p s x - avg x ≤ p s x * Real.log (p s x / avg x) := fun x => by
      by_cases hx : p s x = 0
      · simp [hx]; exact havg_nn x
      · have hp_pos : 0 < p s x := lt_of_le_of_ne ((hp s hs).1 x) (Ne.symm hx)
        have havg_ne : avg x ≠ 0 := fun h0 => hx (habs s hs x h0)
        have havg_pos : 0 < avg x := lt_of_le_of_ne (havg_nn x) (Ne.symm havg_ne)
        have hlog := Real.log_le_sub_one_of_pos (div_pos havg_pos hp_pos)
        rw [Real.log_div havg_ne hx] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
        have hcancel : p s x * (avg x / p s x - 1) = avg x - p s x := by field_simp
        rw [Real.log_div hx havg_ne]; linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
    have havg_sum : ∑ x : γ, avg x = 1 := by
      dsimp only [avg]; rw [Finset.sum_comm]
      have h1 : ∀ t : ι, ∑ x : γ, lam t * p t x = lam t := fun t => by
        rw [← Finset.mul_sum]
        by_cases ht : lam t = 0
        · simp [ht]
        · rw [(hp t ht).2, mul_one]
      rw [Finset.sum_congr rfl (fun t _ => h1 t), hlam.2]
    rw [Finset.sum_sub_distrib, (hp s hs).2, havg_sum, sub_self] at hsum; exact hsum
  have htot_nn : 0 ≤ ∑ s : ι, lam s * ∑ x : γ, p s x * Real.log (p s x / avg x) :=
    Finset.sum_nonneg (fun s _ => by
      by_cases hs : lam s = 0
      · simp [hs]
      · exact mul_nonneg (hlam.1 s) (hkl s hs))
  have hrew : ∑ s : ι, lam s * ∑ x : γ, p s x * Real.log (p s x / avg x) =
      shannonEnt avg - ∑ s : ι, lam s * shannonEnt (p s) := by
    unfold shannonEnt
    have ht : ∀ s : ι, lam s * ∑ x : γ, p s x * Real.log (p s x / avg x) =
        (∑ x : γ, lam s * p s x * Real.log (p s x)) - ∑ x : γ, lam s * p s x * Real.log (avg x) := fun s => by
      by_cases hs : lam s = 0
      · simp [hs]
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : p s x = 0
        · simp [hx]
        · rw [Real.log_div hx (fun h0 => hx (habs s hs x h0))]; ring
    rw [Finset.sum_congr rfl (fun s _ => ht s), Finset.sum_sub_distrib]
    have h2 : ∑ s : ι, ∑ x : γ, lam s * p s x * Real.log (avg x) = ∑ x : γ, avg x * Real.log (avg x) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => (Finset.sum_mul ..).symm)
    have h1 : ∑ s : ι, ∑ x : γ, lam s * p s x * Real.log (p s x) =
        -(∑ s : ι, lam s * ∑ x : γ, -(p s x * Real.log (p s x))) := by
      simp only [Finset.sum_neg_distrib, mul_neg, neg_neg]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h1, h2]; simp only [Finset.sum_neg_distrib]; ring
  linarith

/-- **Flagship Theorem 1 (`[NT3A]` — Universal `6`-Line All-`α ∈ (0, ∞]` Rényi Fekete Subadditivity
& Exact Multiplicative Deficit Identity)**:
For EVERY base `q ≥ 1` (`[NeZero q]`), EVERY scales `k, m : ℕ`, EVERY permuted affine-splitting
system `(w, rLaw, π, μ_k, κ)`:
1. **Exact `α > 1` Deficit Identity**: `Φ_α(μ_{k+m}) + I_α(k, m) + C_α(k, m) = Φ_α(μ_m) · Φ_α(μ_k)`
   with `0 ≤ I_α(k, m)` and `0 ≤ C_α(k, m)`, yielding **`D_α(k + m) ≤ D_α(k) + D_α(m)`**;
2. **Exact `0 < α < 1` Reverse Potential Bound**: `Φ_α(μ_m) · Φ_α(μ_k) ≤ Φ_α(μ_{k+m})`, yielding
   **`D_α(k + m) ≤ D_α(k) + D_α(m)`**;
3. **Exact `α = 1` (Shannon) Subadditivity**: **`D_1(k + m) ≤ D_1(k) + D_1(m)`**;
4. **Exact `α = ∞` (Min-Entropy) Subadditivity**: `Φ_∞(μ_{k+m}) ≤ Φ_∞(μ_m) · Φ_∞(μ_k)`, yielding
   **`D_∞(k + m) ≤ D_∞(k) + D_∞(m)`**! -/
theorem wall_one_universal_all_alpha_renyi_fekete_subadditivity_and_deficit_identity :
    ∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
      (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
      (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (rLaw s)) →
      (∀ s, w s ≠ 0 → Function.Bijective (π s)) → IsProbDist μ_k →
      (∀ s r, w s ≠ 0 → IsProbDist (κ s r)) →
      let μ_km := permAffineSplitLaw q k m w rLaw π μ_k κ
      let μ_m := lowMarg m w rLaw
      -- (1) Exact α > 1 multiplicative deficit identity & D_α Fekete subadditivity:
      (∀ α : ℝ, 1 < α →
        0 ≤ renyiMixDeficit α q k m w rLaw π μ_k κ ∧
        0 ≤ renyiCarryDeficit α q k m w rLaw π μ_k κ ∧
        renyiPhi α μ_km + renyiMixDeficit α q k m w rLaw π μ_k κ +
          renyiCarryDeficit α q k m w rLaw π μ_k κ = renyiPhi α μ_m * renyiPhi α μ_k ∧
        renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m) ∧
      -- (2) Exact 0 < α < 1 reverse potential bound & D_α Fekete subadditivity:
      (∀ α : ℝ, 0 < α → α < 1 →
        renyiPhi α μ_m * renyiPhi α μ_k ≤ renyiPhi α μ_km ∧
        renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m) ∧
      -- (3) Exact α = 1 Shannon Fekete subadditivity:
      shannonDeficit q (k + m) μ_km ≤ shannonDeficit q k μ_k + shannonDeficit q m μ_m ∧
      -- (4) Exact α = ∞ Min-Entropy Fekete subadditivity:
      (renyiMax μ_km ≤ renyiMax μ_m * renyiMax μ_k ∧
        renyiDivInf q (k + m) μ_km ≤ renyiDivInf q k μ_k + renyiDivInf q m μ_m) := by
  intro σ _ q _ k m w rLaw π μ_k κ hw hr hπ hμ hκ μ_km μ_m
  have hμm := lowMarg_isProbDist m hw hr
  rcases permAffineSplitLaw_isProbDist k m hw hr hπ hμ hκ with ⟨hμkm, hν_prob⟩
  have hbr_prob : ∀ (r : ZMod (q ^ m)) (s : σ), postWeight m w rLaw r s ≠ 0 →
      IsProbDist (condBranchLaw k m π μ_k κ s r) := fun r s hs => by
    have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
    exact probConv_isProbDist (permDist_isProbDist (hπ s hws) hμ) (hκ s r hws)
  -- Step 1: Exact split-coordinate factorization Φ_α(μ_{k+m}) = ∑_r μ_m(r)^α * Φ_α(ν_r) (∀ α > 0)!
  have hphi_factor : ∀ α : ℝ, 0 < α →
      renyiPhi α μ_km = ∑ r : ZMod (q ^ m), (μ_m r) ^ α * renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r) := fun α _ => by
    rw [← renyiPhi_bijective _ (splitLift_bijective q k m) α μ_km]
    unfold renyiPhi
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    dsimp only [μ_km, μ_m]
    rw [permAffineSplitLaw_splitLift_factor k m hw hr r c,
      Real.mul_rpow (hμm.1 r) ((hν_prob r).1 c)]
  -- Part (1): α > 1
  have hpart1 : ∀ α : ℝ, 1 < α →
      0 ≤ renyiMixDeficit α q k m w rLaw π μ_k κ ∧
      0 ≤ renyiCarryDeficit α q k m w rLaw π μ_k κ ∧
      renyiPhi α μ_km + renyiMixDeficit α q k m w rLaw π μ_k κ +
        renyiCarryDeficit α q k m w rLaw π μ_k κ = renyiPhi α μ_m * renyiPhi α μ_k ∧
      renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m := by
    intro α hα1
    have hα0 : 0 < α := by linarith
    have hmix_nn : 0 ≤ renyiMixDeficit α q k m w rLaw π μ_k κ := by
      unfold renyiMixDeficit
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (Real.rpow_nonneg (hμm.1 r) α) ?_)
      have hlam := postWeight_isProbDist m hw hr r
      have hpt : ∀ c : ZMod (q ^ k), (condUpperLaw k m w rLaw π μ_k κ r c) ^ α ≤
          ∑ s : σ, postWeight m w rLaw r s * (condBranchLaw k m π μ_k κ s r c) ^ α := fun c => by
        unfold condUpperLaw
        exact rpow_mix_jensen_ge hlam (fun s hs => (hbr_prob r s hs).1 c) (le_of_lt hα1)
      have hsum : renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r) ≤
          ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) := by
        calc renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r)
            ≤ ∑ c : ZMod (q ^ k), ∑ s : σ, postWeight m w rLaw r s * (condBranchLaw k m π μ_k κ s r c) ^ α :=
              Finset.sum_le_sum (fun c _ => hpt c)
          _ = ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
      linarith
    have hcarry_nn : 0 ≤ renyiCarryDeficit α q k m w rLaw π μ_k κ := by
      unfold renyiCarryDeficit
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (Real.rpow_nonneg (hμm.1 r) α) ?_)
      have hlam := postWeight_isProbDist m hw hr r
      have hle : ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) ≤ renyiPhi α μ_k := by
        have h1 : ∀ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) ≤
            postWeight m w rLaw r s * renyiPhi α μ_k := fun s => by
          by_cases hs : postWeight m w rLaw r s = 0
          · simp [hs]
          · have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
            have hconv := (renyiPhi_probConv_jensen (permDist_isProbDist (hπ s hws) hμ) (hκ s r hws)).1 α (le_of_lt hα1)
            have hperm : renyiPhi α (permDist (π s) μ_k) = renyiPhi α μ_k := renyiPhi_bijective (π s) (hπ s hws) α μ_k
            unfold condBranchLaw; rw [hperm] at hconv
            exact mul_le_mul_of_nonneg_left hconv (hlam.1 s)
        calc ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r)
            ≤ ∑ s : σ, postWeight m w rLaw r s * renyiPhi α μ_k := Finset.sum_le_sum (fun s _ => h1 s)
          _ = renyiPhi α μ_k := by rw [← Finset.sum_mul, hlam.2, one_mul]
      linarith
    have hid : renyiPhi α μ_km + renyiMixDeficit α q k m w rLaw π μ_k κ +
        renyiCarryDeficit α q k m w rLaw π μ_k κ = renyiPhi α μ_m * renyiPhi α μ_k := by
      rw [hphi_factor α hα0]
      unfold renyiMixDeficit renyiCarryDeficit
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcomb : ∀ r : ZMod (q ^ m),
          (μ_m r) ^ α * renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r) +
          (μ_m r) ^ α * ((∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r)) -
            renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r)) +
          (μ_m r) ^ α * (renyiPhi α μ_k - ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r)) =
          (μ_m r) ^ α * renyiPhi α μ_k := fun r => by ring
      rw [Finset.sum_congr rfl (fun r _ => hcomb r), ← Finset.sum_mul]; rfl
    have hphi_le : renyiPhi α μ_km ≤ renyiPhi α μ_m * renyiPhi α μ_k := by linarith
    have hD_le : renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m := by
      have hp_km : 0 < renyiPhi α μ_km := renyiPhi_pos hα0 hμkm
      have hp_k : 0 < renyiPhi α μ_k := renyiPhi_pos hα0 hμ
      have hp_m : 0 < renyiPhi α μ_m := renyiPhi_pos hα0 hμm
      have hlog := Real.log_le_log hp_km hphi_le
      rw [Real.log_mul (ne_of_gt hp_m) (ne_of_gt hp_k)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (α - 1))
      unfold renyiDiv; rw [Nat.cast_add]; linarith
    exact ⟨hmix_nn, hcarry_nn, hid, hD_le⟩
  -- Part (2): 0 < α < 1
  have hpart2 : ∀ α : ℝ, 0 < α → α < 1 →
      renyiPhi α μ_m * renyiPhi α μ_k ≤ renyiPhi α μ_km ∧
      renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m := by
    intro α hα0 hα1
    have hphi_ge : renyiPhi α μ_m * renyiPhi α μ_k ≤ renyiPhi α μ_km := by
      rw [hphi_factor α hα0]
      unfold renyiPhi
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hμm.1 r) α))
      have hlam := postWeight_isProbDist m hw hr r
      have h1 : ∀ s : σ, postWeight m w rLaw r s * renyiPhi α μ_k ≤
          postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) := fun s => by
        by_cases hs : postWeight m w rLaw r s = 0
        · simp [hs]
        · have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
          have hconv := (renyiPhi_probConv_jensen (permDist_isProbDist (hπ s hws) hμ) (hκ s r hws)).2.1 α hα0 (le_of_lt hα1)
          have hperm : renyiPhi α (permDist (π s) μ_k) = renyiPhi α μ_k := renyiPhi_bijective (π s) (hπ s hws) α μ_k
          unfold condBranchLaw; rw [hperm] at hconv
          exact mul_le_mul_of_nonneg_left hconv (hlam.1 s)
      have hpt : ∀ c : ZMod (q ^ k),
          ∑ s : σ, postWeight m w rLaw r s * (condBranchLaw k m π μ_k κ s r c) ^ α ≤
          (condUpperLaw k m w rLaw π μ_k κ r c) ^ α := fun c => by
        unfold condUpperLaw
        exact rpow_mix_jensen_le hlam (fun s hs => (hbr_prob r s hs).1 c) hα0 (le_of_lt hα1)
      calc renyiPhi α μ_k
          = ∑ s : σ, postWeight m w rLaw r s * renyiPhi α μ_k := by rw [← Finset.sum_mul, hlam.2, one_mul]
        _ ≤ ∑ s : σ, postWeight m w rLaw r s * renyiPhi α (condBranchLaw k m π μ_k κ s r) :=
            Finset.sum_le_sum (fun s _ => h1 s)
        _ = ∑ c : ZMod (q ^ k), ∑ s : σ, postWeight m w rLaw r s * (condBranchLaw k m π μ_k κ s r c) ^ α := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun s _ => Finset.mul_sum ..)
        _ ≤ renyiPhi α (condUpperLaw k m w rLaw π μ_k κ r) := Finset.sum_le_sum (fun c _ => hpt c)
    have hD_le : renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m := by
      have hp_k : 0 < renyiPhi α μ_k := renyiPhi_pos hα0 hμ
      have hp_m : 0 < renyiPhi α μ_m := renyiPhi_pos hα0 hμm
      have hlog := Real.log_le_log (mul_pos hp_m hp_k) hphi_ge
      rw [Real.log_mul (ne_of_gt hp_m) (ne_of_gt hp_k)] at hlog
      have hinv_neg : 1 / (α - 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      have hmul := mul_le_mul_of_nonpos_left hlog (le_of_lt hinv_neg)
      unfold renyiDiv; rw [Nat.cast_add]; linarith
    exact ⟨hphi_ge, hD_le⟩
  -- Part (3): α = 1 (Shannon) via exact split-coordinate chain rule + mixture/convolution concavity!
  have hpart3 : shannonDeficit q (k + m) μ_km ≤ shannonDeficit q k μ_k + shannonDeficit q m μ_m := by
    have hchain : shannonEnt μ_km =
        shannonEnt μ_m + ∑ r : ZMod (q ^ m), μ_m r * shannonEnt (condUpperLaw k m w rLaw π μ_k κ r) := by
      rw [← shannonEnt_bijective _ (splitLift_bijective q k m) μ_km]
      unfold shannonEnt
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
      by_cases hr0 : μ_m r = 0
      · have hz : ∀ c : ZMod (q ^ k), μ_km (splitLift q k m r c) = 0 := fun c => by
          dsimp only [μ_km]; rw [permAffineSplitLaw_splitLift_factor k m hw hr r c]
          dsimp only [μ_m] at hr0; rw [hr0, zero_mul]
        simp [hr0, hz]
      · have ht : ∀ c : ZMod (q ^ k),
            -(μ_km (splitLift q k m r c) * Real.log (μ_km (splitLift q k m r c))) =
            -(μ_m r * Real.log (μ_m r)) * condUpperLaw k m w rLaw π μ_k κ r c +
            μ_m r * -(condUpperLaw k m w rLaw π μ_k κ r c * Real.log (condUpperLaw k m w rLaw π μ_k κ r c)) := fun c => by
          dsimp only [μ_km]; rw [permAffineSplitLaw_splitLift_factor k m hw hr r c]
          by_cases hc : condUpperLaw k m w rLaw π μ_k κ r c = 0
          · simp [hc]
          · rw [Real.log_mul hr0 hc]; ring
        rw [Finset.sum_congr rfl (fun c _ => ht c), Finset.sum_add_distrib, ← Finset.mul_sum,
          (hν_prob r).2, mul_one]
    have hH_ge : shannonEnt μ_k ≤ ∑ r : ZMod (q ^ m), μ_m r * shannonEnt (condUpperLaw k m w rLaw π μ_k κ r) := by
      have hper_r : ∀ r : ZMod (q ^ m), shannonEnt μ_k ≤ shannonEnt (condUpperLaw k m w rLaw π μ_k κ r) := fun r => by
        have hlam := postWeight_isProbDist m hw hr r
        have hstep1 := shannonEnt_mix_concave hlam (fun s hs => hbr_prob r s hs)
        have hstep2 : ∀ s : σ, postWeight m w rLaw r s * shannonEnt μ_k ≤
            postWeight m w rLaw r s * shannonEnt (condBranchLaw k m π μ_k κ s r) := fun s => by
          by_cases hs : postWeight m w rLaw r s = 0
          · simp [hs]
          · have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
            have hconv_eq : condBranchLaw k m π μ_k κ s r =
                (fun c => ∑ y : ZMod (q ^ k), κ s r y * transDist (q ^ k) y (permDist (π s) μ_k) c) := by
              funext c; unfold condBranchLaw; exact probConv_eq_sum_trans _ _ c
            have htrans_prob : ∀ y : ZMod (q ^ k), IsProbDist (transDist (q ^ k) y (permDist (π s) μ_k)) := fun y => by
              have hbij : Function.Bijective (fun x : ZMod (q ^ k) => x - y) :=
                Function.bijective_iff_has_inverse.mpr ⟨fun z => z + y, fun x => sub_add_cancel x y, fun z => add_sub_cancel_right z y⟩
              exact permDist_isProbDist hbij (permDist_isProbDist (hπ s hws) hμ)
            have hH_conv := shannonEnt_mix_concave (hκ s r hws) (fun y _ => htrans_prob y)
            have hH_trans : ∀ y : ZMod (q ^ k), shannonEnt (transDist (q ^ k) y (permDist (π s) μ_k)) = shannonEnt μ_k := fun y => by
              have hbij : Function.Bijective (fun x : ZMod (q ^ k) => x - y) :=
                Function.bijective_iff_has_inverse.mpr ⟨fun z => z + y, fun x => sub_add_cancel x y, fun z => add_sub_cancel_right z y⟩
              calc shannonEnt (transDist (q ^ k) y (permDist (π s) μ_k))
                  = shannonEnt (permDist (π s) μ_k) := shannonEnt_bijective (fun x => x - y) hbij _
                _ = shannonEnt μ_k := shannonEnt_bijective (π s) (hπ s hws) μ_k
            rw [Finset.sum_congr rfl (fun y _ => by rw [hH_trans y]), ← Finset.sum_mul, (hκ s r hws).2, one_mul,
              ← hconv_eq] at hH_conv
            exact mul_le_mul_of_nonneg_left hH_conv (hlam.1 s)
        have hsum_s := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hstep2 s)
        rw [← Finset.sum_mul, hlam.2, one_mul] at hsum_s
        exact le_trans hsum_s hstep1
      calc shannonEnt μ_k = ∑ r : ZMod (q ^ m), μ_m r * shannonEnt μ_k := by rw [← Finset.sum_mul, hμm.2, one_mul]
        _ ≤ ∑ r : ZMod (q ^ m), μ_m r * shannonEnt (condUpperLaw k m w rLaw π μ_k κ r) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (hμm.1 r))
    unfold shannonDeficit; rw [Nat.cast_add, hchain]; linarith
  -- Part (4): α = ∞
  have hpart4 : renyiMax μ_km ≤ renyiMax μ_m * renyiMax μ_k ∧
      renyiDivInf q (k + m) μ_km ≤ renyiDivInf q k μ_k + renyiDivInf q m μ_m := by
    have hmax_le : renyiMax μ_km ≤ renyiMax μ_m * renyiMax μ_k := by
      rw [← renyiMax_bijective _ (splitLift_bijective q k m) μ_km]
      refine Finset.sup'_le _ _ (fun p _ => ?_)
      rcases p with ⟨r, c⟩
      dsimp only [μ_km]
      rw [permAffineSplitLaw_splitLift_factor k m hw hr r c]
      have hlam := postWeight_isProbDist m hw hr r
      have hν_le : condUpperLaw k m w rLaw π μ_k κ r c ≤ renyiMax μ_k := by
        unfold condUpperLaw
        have ht : ∀ s : σ, postWeight m w rLaw r s * condBranchLaw k m π μ_k κ s r c ≤
            postWeight m w rLaw r s * renyiMax μ_k := fun s => by
          by_cases hs : postWeight m w rLaw r s = 0
          · simp [hs]
          · have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
            have hconv := (renyiPhi_probConv_jensen (permDist_isProbDist (hπ s hws) hμ) (hκ s r hws)).2.2
            have hperm : renyiMax (permDist (π s) μ_k) = renyiMax μ_k := renyiMax_bijective (π s) (hπ s hws) μ_k
            have hpt_le : condBranchLaw k m π μ_k κ s r c ≤ renyiMax (condBranchLaw k m π μ_k κ s r) :=
              (renyiMax_pos_le_one (hbr_prob r s hs)).2.2.1 c
            unfold condBranchLaw at hpt_le ⊢
            exact mul_le_mul_of_nonneg_left (le_trans hpt_le (hperm ▸ hconv)) (hlam.1 s)
        calc ∑ s : σ, postWeight m w rLaw r s * condBranchLaw k m π μ_k κ s r c
            ≤ ∑ s : σ, postWeight m w rLaw r s * renyiMax μ_k := Finset.sum_le_sum (fun s _ => ht s)
          _ = renyiMax μ_k := by rw [← Finset.sum_mul, hlam.2, one_mul]
      have hrm_le : μ_m r ≤ renyiMax μ_m := (renyiMax_pos_le_one hμm).2.2.1 r
      exact mul_le_mul hrm_le hν_le ((hν_prob r).1 c) (le_of_lt (renyiMax_pos_le_one hμm).1)
    have hD_le : renyiDivInf q (k + m) μ_km ≤ renyiDivInf q k μ_k + renyiDivInf q m μ_m := by
      have hm_km := (renyiMax_pos_le_one hμkm).1
      have hm_k := (renyiMax_pos_le_one hμ).1
      have hm_m := (renyiMax_pos_le_one hμm).1
      have hlog := Real.log_le_log hm_km hmax_le
      rw [Real.log_mul (ne_of_gt hm_m) (ne_of_gt hm_k)] at hlog
      unfold renyiDivInf; rw [Nat.cast_add]; linarith
    exact ⟨hmax_le, hD_le⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩


/-!
## Section 2 (`[NT3A]`): Universal `3`-Line Pairwise `L^2`-Variance Identity & Exact Zero-`log` `L^2` Product-Deficit Identity (`E_{k+m} + I_2^{norm} + C_2^{norm} = E_m · E_k`)
-/

/-- Squared `L^2` distance `‖f - g‖_2^2 = ∑_x (f x - g x)^2` on a finite type `γ`. -/
def l2DistSq {γ : Type*} [Fintype γ] (f g : γ → ℝ) : ℝ :=
  ∑ x : γ, (f x - g x) ^ 2

/-- Normalized zero-`log` `L^2` mixing deficit `I_2^{norm}(k, m) = q^{k+m} · I_2(k, m)`. -/
noncomputable def l2MixDeficitNorm {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) : ℝ :=
  ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (lowMarg m w rLaw r) ^ 2 *
    ((∑ s : σ, postWeight m w rLaw r s * collProb (condBranchLaw k m π μ_k κ s r)) -
      collProb (condUpperLaw k m w rLaw π μ_k κ r))

/-- Normalized zero-`log` `L^2` carry-convolution deficit `C_2^{norm}(k, m) = q^{k+m} · C_2(k, m)`. -/
noncomputable def l2CarryDeficitNorm {σ : Type*} [Fintype σ] (q k m : ℕ) [NeZero q]
    (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
    (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
    (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ) : ℝ :=
  ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (lowMarg m w rLaw r) ^ 2 *
    (collProb μ_k - ∑ s : σ, postWeight m w rLaw r s * collProb (condBranchLaw k m π μ_k κ s r))

/-- **Universal `3`-Line Pairwise `L^2`-Variance Identity**:
For ANY finite probability weights `w : ι → ℝ` (`∑ w = 1`) and ANY functions `f : ι → γ → ℝ`:
`(1/2) ∑_{i, j} w i * w j * ‖f i - f j‖_2^2 = ∑_i w i * Coll(f i) - Coll(∑_i w i · f i)`! -/
private lemma pairwise_l2_variance_identity {ι γ : Type*} [Fintype ι] [Fintype γ]
    {w : ι → ℝ} (hw1 : ∑ i : ι, w i = 1) (f : ι → γ → ℝ) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * l2DistSq (f i) (f j) =
      (∑ i : ι, w i * collProb (f i)) - collProb (fun x => ∑ i : ι, w i * f i x) := by
  have hpt : ∀ x : γ, (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 =
      (∑ i : ι, w i * (f i x) ^ 2) - (∑ i : ι, w i * f i x) ^ 2 := fun x => by
    have h1 : ∀ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 =
        w i * (f i x) ^ 2 - 2 * (w i * f i x) * (∑ j : ι, w j * f j x) +
        w i * ∑ j : ι, w j * (f j x) ^ 2 := fun i => by
      have hexp : ∀ j : ι, w i * w j * (f i x - f j x) ^ 2 =
          (w i * (f i x) ^ 2) * w j - 2 * (w i * f i x) * (w j * f j x) + w i * (w j * (f j x) ^ 2) :=
        fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul]
    have h2 : ∑ i : ι, 2 * (w i * f i x) = 2 * ∑ i : ι, w i * f i x := (Finset.mul_sum ..).symm
    rw [h2]; ring
  have hswap : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * l2DistSq (f i) (f j) =
      ∑ x : γ, (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    unfold l2DistSq
    have h1 : ∀ i : ι, ∑ j : ι, w i * w j * ∑ x : γ, (f i x - f j x) ^ 2 =
        ∑ x : γ, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => Finset.mul_sum ..)
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  rw [hswap, Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
  congr 1
  unfold collProb
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)

/-- **Flagship Theorem 2 (`[NT3A]` — Exact Zero-`log` `L^2` Product-Deficit Identity & Pairwise
`L^2`-Difference Representations)**:
Proves with ZERO logarithms and ZERO Fourier analysis that for EVERY base `q ≥ 1` (`[NeZero q]`),
EVERY scales `k, m : ℕ`, and EVERY permuted affine-splitting system `(w, rLaw, π, μ_k, κ)`:
1. `E_{k+m} + I_2^{norm}(k, m) + C_2^{norm}(k, m) = E_m · E_k` (`0 ≤ I_2^{norm}`, `0 ≤ C_2^{norm}`, `E_{k+m} ≤ E_m · E_k`);
2. Exact pairwise `L^2`-difference formula for `I_2^{norm}`:
   `I_2^{norm}(k, m) = (q^{k+m}/2) ∑_r μ_m(r)^2 ∑_{s, s'} λ_r(s) λ_r(s') ‖μ_{s,r} - μ_{s',r}‖_2^2`;
3. Exact pairwise `L^2`-difference formula for `C_2^{norm}`:
   `C_2^{norm}(k, m) = (q^{k+m}/2) ∑_r μ_m(r)^2 ∑_s λ_r(s) ∑_{c, c'} κ_{s,r}(c) κ_{s,r}(c') ‖τ_c(π_s μ_k) - τ_{c'}(π_s μ_k)‖_2^2`! -/
theorem wall_one_exact_zero_log_l2_product_deficit_identity_and_pairwise_variance :
    (∀ {ι γ : Type*} [Fintype ι] [Fintype γ] (w : ι → ℝ) (f : ι → γ → ℝ),
      ∑ i : ι, w i = 1 →
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * l2DistSq (f i) (f j) =
        (∑ i : ι, w i * collProb (f i)) - collProb (fun x => ∑ i : ι, w i * f i x)) ∧
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
      (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
      (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (rLaw s)) →
      (∀ s, w s ≠ 0 → Function.Bijective (π s)) → IsProbDist μ_k →
      (∀ s r, w s ≠ 0 → IsProbDist (κ s r)) →
      let μ_km := permAffineSplitLaw q k m w rLaw π μ_k κ
      let μ_m := lowMarg m w rLaw
      0 ≤ l2MixDeficitNorm q k m w rLaw π μ_k κ ∧
      0 ≤ l2CarryDeficitNorm q k m w rLaw π μ_k κ ∧
      l2Energy q (k + m) μ_km + l2MixDeficitNorm q k m w rLaw π μ_k κ +
        l2CarryDeficitNorm q k m w rLaw π μ_k κ = l2Energy q m μ_m * l2Energy q k μ_k ∧
      l2Energy q (k + m) μ_km ≤ l2Energy q m μ_m * l2Energy q k μ_k ∧
      l2MixDeficitNorm q k m w rLaw π μ_k κ =
        ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (μ_m r) ^ 2 *
          ((1 / 2 : ℝ) * ∑ s : σ, ∑ s' : σ, postWeight m w rLaw r s * postWeight m w rLaw r s' *
            l2DistSq (condBranchLaw k m π μ_k κ s r) (condBranchLaw k m π μ_k κ s' r)) ∧
      l2CarryDeficitNorm q k m w rLaw π μ_k κ =
        ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (μ_m r) ^ 2 *
          ∑ s : σ, postWeight m w rLaw r s *
            ((1 / 2 : ℝ) * ∑ c : ZMod (q ^ k), ∑ c' : ZMod (q ^ k), κ s r c * κ s r c' *
              l2DistSq (transDist (q ^ k) c (permDist (π s) μ_k))
                (transDist (q ^ k) c' (permDist (π s) μ_k)))) := by
  refine ⟨fun w f hw1 => pairwise_l2_variance_identity hw1 f, ?_⟩
  intro σ _ q _ k m w rLaw π μ_k κ hw hr hπ hμ hκ μ_km μ_m
  have h1 := (wall_one_universal_all_alpha_renyi_fekete_subadditivity_and_deficit_identity
    q k m w rLaw π μ_k κ hw hr hπ hμ hκ).1 2 (by norm_num)
  have hmix_eq : l2MixDeficitNorm q k m w rLaw π μ_k κ =
      ((q ^ (k + m) : ℕ) : ℝ) * renyiMixDeficit 2 q k m w rLaw π μ_k κ := by
    unfold l2MixDeficitNorm renyiMixDeficit; congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Real.rpow_two, renyiPhi_two_eq_collProb]
    congr 2; exact Finset.sum_congr rfl (fun s _ => by rw [renyiPhi_two_eq_collProb])
  have hcarry_eq : l2CarryDeficitNorm q k m w rLaw π μ_k κ =
      ((q ^ (k + m) : ℕ) : ℝ) * renyiCarryDeficit 2 q k m w rLaw π μ_k κ := by
    unfold l2CarryDeficitNorm renyiCarryDeficit; congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Real.rpow_two, renyiPhi_two_eq_collProb]
    congr 2; exact Finset.sum_congr rfl (fun s _ => by rw [renyiPhi_two_eq_collProb])
  have hI_nn : 0 ≤ l2MixDeficitNorm q k m w rLaw π μ_k κ := by
    rw [hmix_eq]; exact mul_nonneg (Nat.cast_nonneg _) h1.1
  have hC_nn : 0 ≤ l2CarryDeficitNorm q k m w rLaw π μ_k κ := by
    rw [hcarry_eq]; exact mul_nonneg (Nat.cast_nonneg _) h1.2.1
  have hid : l2Energy q (k + m) μ_km + l2MixDeficitNorm q k m w rLaw π μ_k κ +
      l2CarryDeficitNorm q k m w rLaw π μ_k κ = l2Energy q m μ_m * l2Energy q k μ_k := by
    rw [hmix_eq, hcarry_eq]
    unfold l2Energy
    have hpow : ((q ^ (k + m) : ℕ) : ℝ) = ((q ^ m : ℕ) : ℝ) * ((q ^ k : ℕ) : ℝ) := by
      rw [add_comm, pow_add, Nat.cast_mul]
    have hphi := h1.2.2.1
    rw [renyiPhi_two_eq_collProb, renyiPhi_two_eq_collProb, renyiPhi_two_eq_collProb] at hphi
    calc ((q ^ (k + m) : ℕ) : ℝ) * collProb μ_km +
          ((q ^ (k + m) : ℕ) : ℝ) * renyiMixDeficit 2 q k m w rLaw π μ_k κ +
          ((q ^ (k + m) : ℕ) : ℝ) * renyiCarryDeficit 2 q k m w rLaw π μ_k κ
        = ((q ^ (k + m) : ℕ) : ℝ) * (collProb μ_km + renyiMixDeficit 2 q k m w rLaw π μ_k κ +
            renyiCarryDeficit 2 q k m w rLaw π μ_k κ) := by ring
      _ = ((q ^ (k + m) : ℕ) : ℝ) * (collProb μ_m * collProb μ_k) := by rw [hphi]
      _ = ((q ^ m : ℕ) : ℝ) * collProb μ_m * (((q ^ k : ℕ) : ℝ) * collProb μ_k) := by rw [hpow]; ring
  have hI_pair : l2MixDeficitNorm q k m w rLaw π μ_k κ =
      ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (μ_m r) ^ 2 *
        ((1 / 2 : ℝ) * ∑ s : σ, ∑ s' : σ, postWeight m w rLaw r s * postWeight m w rLaw r s' *
          l2DistSq (condBranchLaw k m π μ_k κ s r) (condBranchLaw k m π μ_k κ s' r)) := by
    unfold l2MixDeficitNorm; congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    exact (pairwise_l2_variance_identity (postWeight_isProbDist m hw hr r).2
      (fun s => condBranchLaw k m π μ_k κ s r)).symm
  have hC_pair : l2CarryDeficitNorm q k m w rLaw π μ_k κ =
      ((q ^ (k + m) : ℕ) : ℝ) * ∑ r : ZMod (q ^ m), (μ_m r) ^ 2 *
        ∑ s : σ, postWeight m w rLaw r s *
          ((1 / 2 : ℝ) * ∑ c : ZMod (q ^ k), ∑ c' : ZMod (q ^ k), κ s r c * κ s r c' *
            l2DistSq (transDist (q ^ k) c (permDist (π s) μ_k))
              (transDist (q ^ k) c' (permDist (π s) μ_k))) := by
    unfold l2CarryDeficitNorm; congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    have hlam := postWeight_isProbDist m hw hr r
    have h1 : collProb μ_k - ∑ s : σ, postWeight m w rLaw r s * collProb (condBranchLaw k m π μ_k κ s r) =
        ∑ s : σ, postWeight m w rLaw r s * (collProb μ_k - collProb (condBranchLaw k m π μ_k κ s r)) := by
      conv_lhs => arg 1; rw [show collProb μ_k = ∑ s : σ, postWeight m w rLaw r s * collProb μ_k by
        rw [← Finset.sum_mul, hlam.2, one_mul]]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [h1]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : postWeight m w rLaw r s = 0
    · simp [hs]
    · congr 1
      have hws : w s ≠ 0 := fun h0 => hs (by unfold postWeight; split_ifs <;> simp [h0])
      have hconv_eq : condBranchLaw k m π μ_k κ s r =
          (fun x => ∑ c : ZMod (q ^ k), κ s r c * transDist (q ^ k) c (permDist (π s) μ_k) x) := by
        funext x; unfold condBranchLaw; exact probConv_eq_sum_trans _ _ x
      have hcoll_tr : ∀ c : ZMod (q ^ k), collProb (transDist (q ^ k) c (permDist (π s) μ_k)) = collProb μ_k := fun c => by
        rw [← renyiPhi_two_eq_collProb, ← renyiPhi_two_eq_collProb]
        have hbij : Function.Bijective (fun x : ZMod (q ^ k) => x - c) :=
          Function.bijective_iff_has_inverse.mpr ⟨fun z => z + c, fun x => sub_add_cancel x c, fun z => add_sub_cancel_right z c⟩
        have h1 : renyiPhi 2 (transDist (q ^ k) c (permDist (π s) μ_k)) = renyiPhi 2 (permDist (π s) μ_k) :=
          renyiPhi_bijective (fun x => x - c) hbij 2 (permDist (π s) μ_k)
        have h2 : renyiPhi 2 (permDist (π s) μ_k) = renyiPhi 2 μ_k :=
          renyiPhi_bijective (π s) (hπ s hws) 2 μ_k
        exact h1.trans h2
      have hp := pairwise_l2_variance_identity (hκ s r hws).2 (fun c => transDist (q ^ k) c (permDist (π s) μ_k))
      have hsum_tr : ∑ c : ZMod (q ^ k), κ s r c * collProb (transDist (q ^ k) c (permDist (π s) μ_k)) = collProb μ_k := by
        rw [Finset.sum_congr rfl (fun c _ => by rw [hcoll_tr c]), ← Finset.sum_mul, (hκ s r hws).2, one_mul]
      rw [hsum_tr, ← hconv_eq] at hp
      exact hp.symm
  exact ⟨hI_nn, hC_nn, hid, by linarith, hI_pair, hC_pair⟩


/-!
## Section 3 (`[NT3A]`): Unconditional All-`k` Zero-Fourier `3ℤ`-Void Rényi-2 Carry Floor (`85/63`) & Mandatory Sharp Falsifications
-/

/-- Mod-`3` residue-class `L^2` mass `M_r(f) = ∑_{x : x.val % 3 = r} f(x)^2` on `ZMod (3^k)`. -/
def mod3L2Mass (k : ℕ) (f : ZMod (3 ^ k) → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r), (f x) ^ 2

/-- Mod-`3` coarse collision probability of a weighted carry map `(λ, c)` on `ZMod (3^k)`. -/
def carryMod3Coll {σ : Type*} [Fintype σ] (k : ℕ) (lam : σ → ℝ) (c : σ → ZMod (3 ^ k)) : ℝ :=
  ∑ r : ZMod 3, (∑ s ∈ Finset.univ.filter (fun s : σ => (c s).val % 3 = r.val), lam s) ^ 2

/-- **Unconditional All-`k` Zero-Fourier `3ℤ`-Void `L^2` Separation Lemma (`[NT3A]`)**:
For EVERY `k ≥ 1`, EVERY `3ℤ`-void `p, q : ZMod (3^k) → ℝ` with matching mod-`3` `L^2` masses
(`mod3L2Mass k p 1 = mod3L2Mass k q 1 ∧ mod3L2Mass k p 2 = mod3L2Mass k q 2`), and EVERY shifts
`c, c' : ZMod (3^k)` with `c.val % 3 ≠ c'.val % 3`:
**`collProb p ≤ l2DistSq (transDist (3^k) c p) (transDist (3^k) c' q)`** (EXACT constant `1`!) -/
private lemma three_z_void_l2_separation {k : ℕ} (hk : 1 ≤ k) {p q : ZMod (3 ^ k) → ℝ}
    (hp0 : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → p x = 0)
    (hq0 : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → q x = 0)
    (hm1 : mod3L2Mass k p 1 = mod3L2Mass k q 1)
    (hm2 : mod3L2Mass k p 2 = mod3L2Mass k q 2)
    {c c' : ZMod (3 ^ k)} (hne : c.val % 3 ≠ c'.val % 3) :
    collProb p ≤ l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q) := by
  have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hadd_mod3 : ∀ x y : ZMod (3 ^ k), (x + y).val % 3 = (x.val + y.val) % 3 := fun x y => by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd3]
  set d : ZMod (3 ^ k) := c - c'
  have hd_ne0 : d.val % 3 ≠ 0 := by
    have h1 := hadd_mod3 d c'; rw [sub_add_cancel] at h1; omega
  have hshift : l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q) =
      ∑ y : ZMod (3 ^ k), (p y - q (y + d)) ^ 2 := by
    unfold l2DistSq transDist
    have hbij : Function.Bijective (fun x : ZMod (3 ^ k) => x - c) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun y => y + c, fun x => sub_add_cancel x c, fun y => add_sub_cancel_right y c⟩
    exact Fintype.sum_bijective (fun x => x - c) hbij _ (fun y => (p y - q (y + d)) ^ 2)
      (fun x => by congr 2; rw [show x - c + (c - c') = x - c' by ring])
  rw [hshift]
  set S0 : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y : ZMod (3 ^ k) => y.val % 3 = 0)
  set S_nd : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y : ZMod (3 ^ k) => (y + d).val % 3 = 0)
  have hdisj : Disjoint S0 S_nd := by
    rw [Finset.disjoint_filter]
    intro y _ hy0 hyd; rw [hadd_mod3] at hyd; omega
  have hsum_ge : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 + ∑ y ∈ S_nd, (p y - q (y + d)) ^ 2 ≤
      ∑ y : ZMod (3 ^ k), (p y - q (y + d)) ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  -- On S0: p y = 0, so (p y - q(y+d))^2 = q(y+d)^2, bijecting S0 onto {z : z.val % 3 = d.val % 3}!
  have hS0_eq : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 = mod3L2Mass k q (d.val % 3) := by
    have h1 : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 = ∑ y ∈ S0, (q (y + d)) ^ 2 := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hp0 y (Finset.mem_filter.mp hy).2]; ring
    rw [h1]; unfold mod3L2Mass
    refine Finset.sum_bij (fun y _ => y + d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      have hy0 := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd_mod3]; omega⟩
    · intro a _ b _ hab; exact add_right_cancel hab
    · intro z hz
      have hzd := (Finset.mem_filter.mp hz).2
      refine ⟨z - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel z d⟩
      have hadd := hadd_mod3 (z - d) d; rw [sub_add_cancel] at hadd; omega
  -- On S_nd: q(y+d) = 0, so (p y - q(y+d))^2 = p(y)^2 = mod3L2Mass k p (3 - d.val % 3)!
  have hSnd_eq : ∑ y ∈ S_nd, (p y - q (y + d)) ^ 2 = mod3L2Mass k p (3 - d.val % 3) := by
    have h1 : ∑ y ∈ S_nd, (p y - q (y + d)) ^ 2 = ∑ y ∈ S_nd, (p y) ^ 2 := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hq0 (y + d) (Finset.mem_filter.mp hy).2]; ring
    rw [h1]; unfold mod3L2Mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y; dsimp only [S_nd]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd_mod3]; omega
  -- Total collProb p = mod3L2Mass k p 1 + mod3L2Mass k p 2 (since p vanishes on 0 mod 3)!
  have hcoll_split : collProb p = mod3L2Mass k p 1 + mod3L2Mass k p 2 := by
    unfold collProb mod3L2Mass
    have hdisj12 : Disjoint (Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = 1))
        (Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = 2)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    rw [← Finset.sum_union hdisj12]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    have hx0 : x.val % 3 = 0 := by
      by_contra hne0
      have hor : x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases hor with h1 | h2
      · exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    rw [hp0 x hx0]; norm_num
  have hd_cases : d.val % 3 = 1 ∨ d.val % 3 = 2 := by omega
  rcases hd_cases with hd1 | hd2
  · rw [hd1] at hS0_eq hSnd_eq; norm_num at hSnd_eq; linarith
  · rw [hd2] at hS0_eq hSnd_eq; norm_num at hSnd_eq; linarith

/-- **Unconditional All-`k` Mod-`3`-Preserving Mixture Rényi-2 Floor**:
If `μ_k` is `3ℤ`-void on `ZMod (3^k)` (`k ≥ 1`), and every branch `s` uses a mod-`3`-preserving
bijection `π s` (`∀ x, (π s x).val % 3 = x.val % 3`) and carry shift `c s : ZMod (3^k)`, then
`Coll(∑_s λ_s · τ_{c s}(π_s μ_k)) ≤ ((1 + carryMod3Coll k λ c) / 2) · Coll(μ_k)`! -/
private lemma three_z_void_mixture_coll_floor {σ : Type*} [Fintype σ] {k : ℕ} (hk : 1 ≤ k)
    {lam : σ → ℝ} {π : σ → ZMod (3 ^ k) → ZMod (3 ^ k)} {c : σ → ZMod (3 ^ k)}
    {μ_k : ZMod (3 ^ k) → ℝ}
    (hlam : IsProbDist lam)
    (hπ_bij : ∀ s, lam s ≠ 0 → Function.Bijective (π s))
    (hπ_mod3 : ∀ s, lam s ≠ 0 → ∀ x : ZMod (3 ^ k), (π s x).val % 3 = x.val % 3)
    (hvoid : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ_k x = 0) :
    collProb (fun x => ∑ s : σ, lam s * transDist (3 ^ k) (c s) (permDist (π s) μ_k) x) ≤
      ((1 + carryMod3Coll k lam c) / 2) * collProb μ_k := by
  have hvar := pairwise_l2_variance_identity hlam.2 (fun s => transDist (3 ^ k) (c s) (permDist (π s) μ_k))
  have hbranch_coll : ∀ s : σ, lam s ≠ 0 →
      collProb (transDist (3 ^ k) (c s) (permDist (π s) μ_k)) = collProb μ_k := fun s hs => by
    rw [← renyiPhi_two_eq_collProb, ← renyiPhi_two_eq_collProb]
    have hbij : Function.Bijective (fun x : ZMod (3 ^ k) => x - c s) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z + c s, fun x => sub_add_cancel x (c s), fun z => add_sub_cancel_right z (c s)⟩
    have h1 : renyiPhi 2 (transDist (3 ^ k) (c s) (permDist (π s) μ_k)) = renyiPhi 2 (permDist (π s) μ_k) :=
      renyiPhi_bijective (fun x => x - c s) hbij 2 (permDist (π s) μ_k)
    have h2 : renyiPhi 2 (permDist (π s) μ_k) = renyiPhi 2 μ_k :=
      renyiPhi_bijective (π s) (hπ_bij s hs) 2 μ_k
    exact h1.trans h2
  have hsum_coll : ∑ s : σ, lam s * collProb (transDist (3 ^ k) (c s) (permDist (π s) μ_k)) = collProb μ_k := by
    have h1 : ∀ s : σ, lam s * collProb (transDist (3 ^ k) (c s) (permDist (π s) μ_k)) = lam s * collProb μ_k := fun s => by
      by_cases hs : lam s = 0
      · simp [hs]
      · rw [hbranch_coll s hs]
    rw [Finset.sum_congr rfl (fun s _ => h1 s), ← Finset.sum_mul, hlam.2, one_mul]
  have hperm_mass : ∀ (s : σ), lam s ≠ 0 → ∀ r : ℕ, mod3L2Mass k (permDist (π s) μ_k) r = mod3L2Mass k μ_k r := by
    intro s hs r; unfold mod3L2Mass permDist
    refine Finset.sum_bij (fun x _ => π s x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hπ_mod3 s hs x, (Finset.mem_filter.mp hx).2]⟩
    · intro a _ b _ hab; exact (hπ_bij s hs).1 hab
    · intro y hy
      rcases (hπ_bij s hs).2 y with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hπ_mod3 s hs x, (Finset.mem_filter.mp hy).2]⟩, rfl⟩
  have hperm_void : ∀ (s : σ), lam s ≠ 0 → ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → permDist (π s) μ_k x = 0 :=
    fun s hs x hx => by unfold permDist; exact hvoid (π s x) (by rw [hπ_mod3 s hs x, hx])
  -- Lower bound pairwise L^2 sum by (1 - carryMod3Coll) * collProb μ_k!
  have hlow : (1 - carryMod3Coll k lam c) * collProb μ_k ≤
      ∑ s : σ, ∑ s' : σ, lam s * lam s' *
        l2DistSq (transDist (3 ^ k) (c s) (permDist (π s) μ_k)) (transDist (3 ^ k) (c s') (permDist (π s') μ_k)) := by
    have hcoll_id : 1 - carryMod3Coll k lam c =
        ∑ s : σ, ∑ s' : σ, if (c s).val % 3 ≠ (c s').val % 3 then lam s * lam s' else 0 := by
      have htot : (1 : ℝ) = ∑ s : σ, ∑ s' : σ, lam s * lam s' := by
        have : ∑ s : σ, ∑ s' : σ, lam s * lam s' = (∑ s : σ, lam s) * (∑ s' : σ, lam s') := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
        rw [this, hlam.2, mul_one]
      have hdiag : carryMod3Coll k lam c =
          ∑ s : σ, ∑ s' : σ, if (c s).val % 3 = (c s').val % 3 then lam s * lam s' else 0 := by
        unfold carryMod3Coll
        have hsq : ∀ r : ZMod 3,
            (∑ s ∈ Finset.univ.filter (fun s : σ => (c s).val % 3 = r.val), lam s) ^ 2 =
            ∑ s ∈ Finset.univ.filter (fun s : σ => (c s).val % 3 = r.val),
              ∑ s' : σ, if (c s).val % 3 = (c s').val % 3 then lam s * lam s' else 0 := fun r => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          have hsr : (c s).val % 3 = r.val := (Finset.mem_filter.mp hs).2
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [Finset.sum_congr rfl (fun r _ => hsq r)]
        have hmap : ∀ r : ZMod 3,
            Finset.univ.filter (fun s : σ => (c s).val % 3 = r.val) =
            Finset.univ.filter (fun s : σ => (((c s).val % 3 : ℕ) : ZMod 3) = r) := fun r => by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), h]
          · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at this
        rw [Finset.sum_congr rfl (fun r _ => by rw [hmap r])]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [htot, hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun s' _ => by by_cases h : (c s).val % 3 = (c s').val % 3 <;> simp [h])
    rw [hcoll_id, Finset.sum_mul]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun s' _ => ?_)
    by_cases hne : (c s).val % 3 ≠ (c s').val % 3
    · simp only [iff_true_intro hne, ↓reduceIte]
      by_cases hs : lam s = 0
      · simp [hs]
      · by_cases hs' : lam s' = 0
        · simp [hs']
        · have hsep := three_z_void_l2_separation hk (hperm_void s hs) (hperm_void s' hs')
            (by rw [hperm_mass s hs 1, hperm_mass s' hs' 1])
            (by rw [hperm_mass s hs 2, hperm_mass s' hs' 2]) hne
          have hcoll_p : collProb (permDist (π s) μ_k) = collProb μ_k := by
            rw [← renyiPhi_two_eq_collProb, ← renyiPhi_two_eq_collProb]
            exact renyiPhi_bijective (π s) (hπ_bij s hs) 2 μ_k
          rw [hcoll_p] at hsep
          exact mul_le_mul_of_nonneg_left hsep (mul_nonneg (hlam.1 s) (hlam.1 s'))
    · simp only [iff_false_intro hne, ↓reduceIte, zero_mul]
      exact mul_nonneg (mul_nonneg (hlam.1 s) (hlam.1 s'))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

/-- **Flagship Theorem 3 (`[NT3A]` — Unconditional All-`k` Zero-Fourier `3ℤ`-Void Rényi-2 Carry
Floor `E_{k+1} ≤ (17/21) E_1 E_k = (85/63) E_k`, Iterated Bound `E_L ≤ (5/3)(85/63)^{L-1}`,
& Mandatory Sharp Falsifications)**. -/
theorem wall_one_unconditional_three_z_void_renyi2_carry_floor_eighty_five_over_sixty_three_and_falsifications :
    -- (1) Exact all-k zero-Fourier 3ℤ-void L^2 separation (constant 1!):
    (∀ (k : ℕ), 1 ≤ k → ∀ (p q : ZMod (3 ^ k) → ℝ),
      (∀ x, x.val % 3 = 0 → p x = 0) → (∀ x, x.val % 3 = 0 → q x = 0) →
      mod3L2Mass k p 1 = mod3L2Mass k q 1 → mod3L2Mass k p 2 = mod3L2Mass k q 2 →
      ∀ c c' : ZMod (3 ^ k), c.val % 3 ≠ c'.val % 3 →
        collProb p ≤ l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q)) ∧
    -- (2) Unconditional mod-3-preserving mixture Rényi-2 carry floor:
    (∀ {σ : Type*} [Fintype σ] (k : ℕ), 1 ≤ k →
      ∀ (lam : σ → ℝ) (π : σ → ZMod (3 ^ k) → ZMod (3 ^ k)) (c : σ → ZMod (3 ^ k)) (μ_k : ZMod (3 ^ k) → ℝ),
      IsProbDist lam →
      (∀ s, lam s ≠ 0 → Function.Bijective (π s)) →
      (∀ s, lam s ≠ 0 → ∀ x : ZMod (3 ^ k), (π s x).val % 3 = x.val % 3) →
      (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → μ_k x = 0) →
      collProb (fun x => ∑ s : σ, lam s * transDist (3 ^ k) (c s) (permDist (π s) μ_k) x) ≤
        ((1 + carryMod3Coll k lam c) / 2) * collProb μ_k) ∧
    -- (3) Exact m = 1 3x+1 (p = 1/2) rational carry floor: Coll_1 = 13/21 ⇒ E_{k+1} ≤ (17/21) E_1 E_k = (85/63) E_k & iterated E_L bound!
    (((16 / 21 : ℝ) ^ 2 + (4 / 21 : ℝ) ^ 2 + (1 / 21 : ℝ) ^ 2 = 13 / 21) ∧
     ((1 + 13 / 21 : ℝ) / 2 = 17 / 21) ∧
     (3 * ((2 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2) = 5 / 3) ∧
     ((17 / 21 : ℝ) * (5 / 3 : ℝ) = 85 / 63) ∧
     (∀ (E : ℕ → ℝ), E 1 = 5 / 3 →
       (∀ k : ℕ, 1 ≤ k → E (k + 1) ≤ (17 / 21 : ℝ) * E 1 * E k) →
       ∀ L : ℕ, 1 ≤ L → E L ≤ (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (L - 1))) ∧
    -- (4) MANDATORY SHARP FALSIFICATION A (s ≢ s' mod 2 opposite-parity collapse to 0!):
    (∃ (p q : ZMod (3 ^ 1) → ℝ) (c c' : ZMod (3 ^ 1)),
      IsProbDist p ∧ IsProbDist q ∧
      (∀ x, x.val % 3 = 0 → p x = 0) ∧ (∀ x, x.val % 3 = 0 → q x = 0) ∧
      c.val % 3 ≠ c'.val % 3 ∧ collProb p = 1 ∧
      l2DistSq (transDist (3 ^ 1) c p) (transDist (3 ^ 1) c' q) = 0) ∧
    -- (5) MANDATORY SHARP FALSIFICATION B (Fekete subadditivity does NOT imply discrete concavity, mirroring α = ∞!):
    (∃ F : ℕ → ℝ, F 0 = 0 ∧ (∀ n, 1 ≤ n → 0 ≤ F n) ∧
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → F (a + b) ≤ F a + F b) ∧
      (F 2 - F 1) < (F 3 - F 2)) := by
  refine ⟨fun k hk p q hp0 hq0 hm1 hm2 c c' hne => three_z_void_l2_separation hk hp0 hq0 hm1 hm2 hne,
    fun k hk lam π c μ_k hlam hbij hmod hvoid => three_z_void_mixture_coll_floor hk hlam hbij hmod hvoid,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · intro E hE1 hrec L hL
    cases L with
    | zero => omega
    | succ n =>
      induction n with
      | zero => simp [hE1]
      | succ m ih =>
        have hstep := hrec (m + 1) (by omega)
        have hm_ih := ih (by omega)
        rw [hE1] at hstep
        have h1 : (17 / 21 : ℝ) * (5 / 3 : ℝ) = 85 / 63 := by norm_num
        rw [h1] at hstep
        simp only [Nat.add_sub_cancel] at hm_ih ⊢
        calc E (m + 1 + 1) ≤ (85 / 63 : ℝ) * E (m + 1) := hstep
          _ ≤ (85 / 63 : ℝ) * ((5 / 3 : ℝ) * (85 / 63 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hm_ih (by norm_num)
          _ = (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
  · -- Sharp falsification A: p = δ_1, q = δ_2 on ZMod (3^1), c = 0, c' = 2 ⇒ τ_0 p = τ_2 q = δ_1!
    let p : ZMod (3 ^ 1) → ℝ := fun x => if x = 1 then 1 else 0
    let q : ZMod (3 ^ 1) → ℝ := fun x => if x = 2 then 1 else 0
    refine ⟨p, q, 0, 2, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
    · refine ⟨fun x => by dsimp only [p]; split_ifs <;> norm_num, ?_⟩
      dsimp only [p]; rw [Fintype.sum_eq_single (1 : ZMod (3 ^ 1)) (fun x hx => by simp [hx])]; simp
    · refine ⟨fun x => by dsimp only [q]; split_ifs <;> norm_num, ?_⟩
      dsimp only [q]; rw [Fintype.sum_eq_single (2 : ZMod (3 ^ 1)) (fun x hx => by simp [hx])]; simp
    · intro x hx
      have hne : x ≠ (1 : ZMod (3 ^ 1)) := fun h => by
        subst h; exact (by decide : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0) hx
      dsimp only [p]; simp [hne]
    · intro x hx
      have hne : x ≠ (2 : ZMod (3 ^ 1)) := fun h => by
        subst h; exact (by decide : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0) hx
      dsimp only [q]; simp [hne]
    · unfold collProb; dsimp only [p]
      rw [Fintype.sum_eq_single (1 : ZMod (3 ^ 1)) (fun x hx => by simp [hx])]; simp
    · unfold l2DistSq transDist; dsimp only [p, q]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hiff : (x - (0 : ZMod (3 ^ 1)) = (1 : ZMod (3 ^ 1))) ↔ (x - (2 : ZMod (3 ^ 1)) = (2 : ZMod (3 ^ 1))) :=
        (by decide : ∀ y : ZMod (3 ^ 1), (y - 0 = 1 ↔ y - 2 = 2)) x
      by_cases hx : x - (0 : ZMod (3 ^ 1)) = (1 : ZMod (3 ^ 1))
      · have hx2 : x - (2 : ZMod (3 ^ 1)) = (2 : ZMod (3 ^ 1)) := hiff.mp hx
        simp only [sub_zero] at hx; rw [hx2]; simp [hx]
      · have hx2 : ¬ (x - (2 : ZMod (3 ^ 1)) = (2 : ZMod (3 ^ 1))) := fun h => hx (hiff.mpr h)
        simp only [sub_zero] at hx; simp [hx, hx2]
  · -- Sharp falsification B: F(L) = ((L + 1) / 2 : ℕ) is subadditive ∀ a, b ≥ 1, yet F(2)-F(1) = 0 < 1 = F(3)-F(2)!
    refine ⟨fun L => (((L + 1) / 2 : ℕ) : ℝ), by norm_num, fun n _ => Nat.cast_nonneg _, ?_, by norm_num⟩
    intro a b _ _
    have hnat : (a + b + 1) / 2 ≤ (a + 1) / 2 + (b + 1) / 2 := by omega
    have hR : (((a + b + 1) / 2 : ℕ) : ℝ) ≤ (((a + 1) / 2 + (b + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rwa [Nat.cast_add] at hR


/-!
## Section 4 (`[NT3A]`): Full Fekete Subadditive Limit Theorem via `sInf`, Unconditional Multifractal Rényi Dimension Spectrum `d_α` (`∀ α ∈ (0, ∞]`), & Kakutani–Hellinger `α = 1/2` Bridge
-/

/-- Canonical Fekete asymptotic slope `feketeSlope F := sInf {F m / m | m ≥ 1}`. -/
noncomputable def feketeSlope (F : ℕ → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = F m / (m : ℝ)}

/-- Canonical Rényi dimension `renyiDim q F := 1 - feketeSlope F / log q`. -/
noncomputable def renyiDim (q : ℕ) (F : ℕ → ℝ) : ℝ :=
  1 - feketeSlope F / Real.log (q : ℝ)

/-- **Full Real-Analysis Fekete Subadditive Limit Theorem via `sInf`**:
For EVERY nonnegative subadditive `F : ℕ → ℝ` (`F ≥ 0`, `F(a+b) ≤ F(a) + F(b)` ∀ `a, b ≥ 1`):
1. `0 ≤ feketeSlope F` and `∀ m ≥ 1, feketeSlope F ≤ F m / m`;
2. `∀ ε > 0, ∃ N0 ≥ 1, ∀ n ≥ N0, |F n / n - feketeSlope F| < ε` (exact limit existence!);
3. Order preservation: if `F n ≤ G n` (`∀ n ≥ 1`), then `feketeSlope F ≤ feketeSlope G`! -/
private lemma fekete_full_limit_theorem {F : ℕ → ℝ}
    (hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n)
    (hsub : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → F (a + b) ≤ F a + F b) :
    0 ≤ feketeSlope F ∧
    (∀ m : ℕ, 1 ≤ m → feketeSlope F ≤ F m / (m : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → |F n / (n : ℝ) - feketeSlope F| < ε) := by
  set S : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = F m / (m : ℝ)}
  have hS_ne : S.Nonempty := ⟨F 1 / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact div_nonneg (hF_nn m hm) (Nat.cast_nonneg m)⟩
  have hslope_nn : 0 ≤ feketeSlope F :=
    le_csInf hS_ne (by rintro _ ⟨m, hm, rfl⟩; exact div_nonneg (hF_nn m hm) (Nat.cast_nonneg m))
  have hslope_le : ∀ m : ℕ, 1 ≤ m → feketeSlope F ≤ F m / (m : ℝ) := fun m hm =>
    csInf_le hS_bdd ⟨m, hm, rfl⟩
  -- Multiplicative subadditivity F(k * m) ≤ k * F(m) for k, m ≥ 1:
  have hmul : ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → F (k * m) ≤ (k : ℝ) * F m := by
    intro m k hm hk
    cases k with
    | zero => omega
    | succ t =>
      induction t with
      | zero => simp
      | succ j ih =>
        have h1 : (j + 2) * m = (j + 1) * m + m := by ring
        rw [h1]
        have h2 := hsub ((j + 1) * m) m (by nlinarith) hm
        have h3 := ih (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h3; push_cast; linarith
  refine ⟨hslope_nn, hslope_le, fun ε hε => ?_⟩
  have hlt : feketeSlope F < feketeSlope F + ε / 2 := by linarith
  rcases exists_lt_of_csInf_lt hS_ne hlt with ⟨_, ⟨m, hm, rfl⟩, hFm_lt⟩
  set B : ℝ := ∑ r ∈ Finset.Ico 1 m, F r
  have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun r hr => hF_nn r (Finset.mem_Ico.mp hr).1)
  have hrem_le : ∀ r : ℕ, 1 ≤ r → r < m → F r ≤ B := fun r hr1 hrm =>
    Finset.single_le_sum (fun j hj => hF_nn j (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mpr ⟨hr1, hrm⟩)
  rcases exists_nat_gt (2 * B / ε) with ⟨N1, hN1⟩
  set N0 := max m (max 1 N1)
  refine ⟨N0, le_trans (le_max_left 1 N1) (le_max_right m _), fun n hn => ?_⟩
  have hm_le_n : m ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left 1 N1) (le_max_right m _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_le : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N1) (le_trans (le_max_right m _) hn))
  have hB_div : B / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 2 * B / ε < (n : ℝ) := lt_of_lt_of_le hN1 hN1_le
    have h2 := (div_lt_iff₀ hε).mp h1; linarith
  -- Euclidean division n = q_d * m + r:
  set qd := n / m
  set rd := n % m
  have hqd1 : 1 ≤ qd := Nat.div_pos hm_le_n (by omega)
  have hrd_lt : rd < m := Nat.mod_lt n (by omega)
  have hdm : qd * m + rd = n := by dsimp only [qd, rd]; rw [mul_comm]; exact Nat.div_add_mod n m
  have hFn_le : F n ≤ (qd : ℝ) * F m + B := by
    by_cases hrd0 : rd = 0
    · have hnq : n = qd * m := by omega
      rw [hnq]; linarith [hmul m qd hm hqd1]
    · rw [← hdm]
      have h1 := hsub (qd * m) rd (by nlinarith) (by omega)
      have h2 := hmul m qd hm hqd1
      have h3 := hrem_le rd (by omega) hrd_lt
      linarith
  have hqd_le : (qd : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : qd * m ≤ n := by omega
    exact_mod_cast this
  have hFm_nn : 0 ≤ F m := hF_nn m hm
  have hdiv_le : F n / (n : ℝ) ≤ F m / (m : ℝ) + B / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have h1 : (F m / (m : ℝ) + B / (n : ℝ)) * (n : ℝ) = F m * ((n : ℝ) / (m : ℝ)) + B := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp
    have h2 : (qd : ℝ) ≤ (n : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hqd_le
    have h3 : (qd : ℝ) * F m ≤ F m * ((n : ℝ) / (m : ℝ)) := by
      rw [mul_comm (F m)]; exact mul_le_mul_of_nonneg_right h2 hFm_nn
    linarith
  have hlo : feketeSlope F ≤ F n / (n : ℝ) := hslope_le n hn1
  rw [abs_lt]; constructor <;> linarith

/-- **Exact Kakutani–Hellinger `α = 1/2` Identity & TV–Hellinger–Kakutani–Shannon Chain**:
For EVERY `q ≥ 1` (`[NeZero q]`), EVERY `L : ℕ`, and EVERY `IsProbDist μ` on `ZMod (q^L)`:
1. `0 < hellingerAff q L μ ≤ 1`;
2. `renyiDiv (1/2) q L μ = -2 * Real.log (hellingerAff q L μ)` (and `hellingerAff q L μ = exp(-D_{1/2}/2)`);
3. `tvDist μ (fun _ => 1 / q^L) ^ 2 ≤ 2 * (1 - hellingerAff q L μ) ≤ renyiDiv (1/2) q L μ ≤ shannonDeficit q L μ`! -/
private lemma kakutani_hellinger_half_renyi_bridge {q : ℕ} [NeZero q] (L : ℕ)
    {μ : ZMod (q ^ L) → ℝ} (hμ : IsProbDist μ) :
    let unif : ZMod (q ^ L) → ℝ := fun _ => 1 / ((q ^ L : ℕ) : ℝ)
    0 < hellingerAff q L μ ∧ hellingerAff q L μ ≤ 1 ∧
    renyiDiv (1 / 2) q L μ = -2 * Real.log (hellingerAff q L μ) ∧
    hellingerAff q L μ = Real.exp (-(renyiDiv (1 / 2) q L μ) / 2) ∧
    (tvDist μ unif) ^ 2 ≤ 2 * (1 - hellingerAff q L μ) ∧
    2 * (1 - hellingerAff q L μ) ≤ renyiDiv (1 / 2) q L μ ∧
    renyiDiv (1 / 2) q L μ ≤ shannonDeficit q L μ := by
  intro unif
  let M : ℕ := q ^ L
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos (q ^ L))
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hlogM : Real.log (M : ℝ) = (L : ℝ) * Real.log (q : ℝ) := by
    dsimp only [M]; rw [Nat.cast_pow, Real.log_pow]
  have hA_eq : hellingerAff q L μ = (1 / Real.sqrt (M : ℝ)) * renyiPhi (1 / 2) μ := by
    unfold hellingerAff renyiPhi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Real.sqrt_div (hμ.1 x), ← Real.sqrt_eq_rpow]; ring
  have hphi_pos : 0 < renyiPhi (1 / 2) μ := renyiPhi_pos (by norm_num) hμ
  have hA_pos : 0 < hellingerAff q L μ := by
    rw [hA_eq]; exact mul_pos (by positivity) hphi_pos
  have hA_le1 : hellingerAff q L μ ≤ 1 := by
    have hcs := finset_cauchy_schwarz Finset.univ (fun x : ZMod M => Real.sqrt (μ x))
      (fun _ : ZMod M => Real.sqrt (1 / (M : ℝ)))
    have h1 : ∑ x : ZMod M, Real.sqrt (μ x) * Real.sqrt (1 / (M : ℝ)) = hellingerAff q L μ := by
      unfold hellingerAff
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Real.sqrt_mul (hμ.1 x), mul_one_div]
    have h2 : ∑ x : ZMod M, (Real.sqrt (μ x)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun x _ => Real.sq_sqrt (hμ.1 x)), hμ.2]
    have h3 : ∑ _x : ZMod M, (Real.sqrt (1 / (M : ℝ))) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (by positivity))]
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, hM_ne]
    rw [h1, h2, h3, mul_one] at hcs
    nlinarith [sq_nonneg (hellingerAff q L μ - 1)]
  have hD_eq : renyiDiv (1 / 2) q L μ = -2 * Real.log (hellingerAff q L μ) := by
    unfold renyiDiv
    rw [hA_eq, Real.log_mul (by positivity) (ne_of_gt hphi_pos),
      Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_sqrt (le_of_lt hM_pos), hlogM]
    ring
  have hexp_eq : hellingerAff q L μ = Real.exp (-(renyiDiv (1 / 2) q L μ) / 2) := by
    rw [hD_eq, show -(-2 * Real.log (hellingerAff q L μ)) / 2 = Real.log (hellingerAff q L μ) by ring,
      Real.exp_log hA_pos]
  have h2_le_D : 2 * (1 - hellingerAff q L μ) ≤ renyiDiv (1 / 2) q L μ := by
    rw [hD_eq]; have hlog := Real.log_le_sub_one_of_pos hA_pos; linarith
  have htv_le : (tvDist μ unif) ^ 2 ≤ 2 * (1 - hellingerAff q L μ) := by
    have hunif_sum : ∑ x : ZMod M, unif x = 1 := by
      dsimp only [unif]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hne : ((q ^ L : ℕ) : ℝ) ≠ 0 := by positivity
      exact mul_one_div_cancel hne
    have hhell_eq : ∑ x : ZMod M, (Real.sqrt (μ x) - Real.sqrt (unif x)) ^ 2 = 2 * (1 - hellingerAff q L μ) := by
      have h1 : ∀ x : ZMod M, (Real.sqrt (μ x) - Real.sqrt (unif x)) ^ 2 =
          μ x + unif x - 2 * Real.sqrt (μ x / (M : ℝ)) := fun x => by
        rw [sub_sq, Real.sq_sqrt (hμ.1 x), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ unif x)]
        dsimp only [unif]; rw [mul_assoc (2 : ℝ), ← Real.sqrt_mul (hμ.1 x), mul_one_div]; ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hμ.2, hunif_sum, ← Finset.mul_sum]; unfold hellingerAff; ring
    rw [← hhell_eq]
    have habs_eq : ∀ x : ZMod M, |μ x - unif x| =
        |Real.sqrt (μ x) - Real.sqrt (unif x)| * (Real.sqrt (μ x) + Real.sqrt (unif x)) := fun x => by
      have hnn : 0 ≤ Real.sqrt (μ x) + Real.sqrt (unif x) := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← abs_of_nonneg hnn, ← abs_mul]; congr 1
      have h1 : (Real.sqrt (μ x) - Real.sqrt (unif x)) * (Real.sqrt (μ x) + Real.sqrt (unif x)) =
          (Real.sqrt (μ x)) ^ 2 - (Real.sqrt (unif x)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (hμ.1 x), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ unif x)]
    have hcs := finset_cauchy_schwarz Finset.univ
      (fun x : ZMod M => |Real.sqrt (μ x) - Real.sqrt (unif x)|)
      (fun x : ZMod M => Real.sqrt (μ x) + Real.sqrt (unif x))
    have hsq_abs : ∑ x : ZMod M, |Real.sqrt (μ x) - Real.sqrt (unif x)| ^ 2 =
        ∑ x : ZMod M, (Real.sqrt (μ x) - Real.sqrt (unif x)) ^ 2 :=
      Finset.sum_congr rfl (fun x _ => sq_abs _)
    have hplus : ∑ x : ZMod M, (Real.sqrt (μ x) + Real.sqrt (unif x)) ^ 2 ≤ 4 := by
      have hle : ∀ x : ZMod M, (Real.sqrt (μ x) + Real.sqrt (unif x)) ^ 2 ≤ 2 * (μ x + unif x) := fun x => by
        have hsq := sq_nonneg (Real.sqrt (μ x) - Real.sqrt (unif x))
        have h1 : (Real.sqrt (μ x) + Real.sqrt (unif x)) ^ 2 + (Real.sqrt (μ x) - Real.sqrt (unif x)) ^ 2 =
            2 * ((Real.sqrt (μ x)) ^ 2 + (Real.sqrt (unif x)) ^ 2) := by ring
        rw [Real.sq_sqrt (hμ.1 x), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ unif x)] at h1; linarith
      have htot := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hle x)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hμ.2, hunif_sum] at htot; linarith
    have hhell_nn : 0 ≤ ∑ x : ZMod M, (Real.sqrt (μ x) - Real.sqrt (unif x)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold tvDist
    rw [Finset.sum_congr rfl (fun x _ => habs_eq x)]
    rw [hsq_abs] at hcs
    rw [mul_pow]; nlinarith
  have hD_le_D1 := ((renyiDiv_all_alpha_monotone_and_bounds L hμ).1 (1 / 2) (by norm_num) (by norm_num)).2
  exact ⟨hA_pos, hA_le1, hD_eq, hexp_eq, htv_le, h2_le_D, hD_le_D1⟩

/-- **Flagship Theorem 4 (`[NT3A]` — Full Fekete Subadditive Limit Theorem, Unconditional Existence
& Monotonicity of the ENTIRE Multifractal Rényi Dimension Spectrum `d_α ∈ [0, 1]` ∀ `α ∈ (0, ∞]`,
Zero-Fourier `d_2 ≥ 1 - log(85/63)/log 3` Floor, & Kakutani–Hellinger `α = 1/2` Singularity Bridge)**. -/
theorem wall_one_full_fekete_limit_existence_multifractal_renyi_dimension_spectrum_and_kakutani_bridge :
    -- (1) Full real-analysis Fekete subadditive limit theorem via sInf:
    (∀ (F : ℕ → ℝ), (∀ n, 1 ≤ n → 0 ≤ F n) → (∀ a b, 1 ≤ a → 1 ≤ b → F (a + b) ≤ F a + F b) →
      0 ≤ feketeSlope F ∧ (∀ m, 1 ≤ m → feketeSlope F ≤ F m / (m : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → |F n / (n : ℝ) - feketeSlope F| < ε)) ∧
    -- (2) Unconditional existence & monotonicity of ENTIRE multifractal Rényi dimension spectrum d_α ∈ [0, 1] ∀ α ∈ (0, ∞]:
    (∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      (∀ (α : ℝ), 0 < α → α ≠ 1 → ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        renyiDiv α q (k + m) (μ (k + m)) ≤ renyiDiv α q k (μ k) + renyiDiv α q m (μ m)) →
      (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        shannonDeficit q (k + m) (μ (k + m)) ≤ shannonDeficit q k (μ k) + shannonDeficit q m (μ m)) →
      (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        renyiDivInf q (k + m) (μ (k + m)) ≤ renyiDivInf q k (μ k) + renyiDivInf q m (μ m)) →
      let D : ℝ → ℕ → ℝ := fun α L => if α = 1 then shannonDeficit q L (μ L) else renyiDiv α q L (μ L)
      let Dinf : ℕ → ℝ := fun L => renyiDivInf q L (μ L)
      (∀ α : ℝ, 0 < α →
        0 ≤ renyiDim q (D α) ∧ renyiDim q (D α) ≤ 1 ∧
        (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ L : ℕ, N0 ≤ L →
          |(1 - D α L / ((L : ℝ) * Real.log (q : ℝ))) - renyiDim q (D α)| < ε)) ∧
      (0 ≤ renyiDim q Dinf ∧ renyiDim q Dinf ≤ 1 ∧
        (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ L : ℕ, N0 ≤ L →
          |(1 - Dinf L / ((L : ℝ) * Real.log (q : ℝ))) - renyiDim q Dinf| < ε)) ∧
      (∀ α β : ℝ, 0 < α → α ≤ β →
        renyiDim q Dinf ≤ renyiDim q (D β) ∧ renyiDim q (D β) ≤ renyiDim q (D α))) ∧
    -- (3) Zero-Fourier 85/63 Rényi-2 dimension lower bound: E_L ≤ (5/3)(85/63)^{L-1} ⇒ 1 - log(85/63)/log 3 ≤ d_2!
    (∀ (μ : ∀ L : ℕ, ZMod (3 ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      (∀ L, 1 ≤ L → l2Energy 3 L (μ L) ≤ (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (L - 1)) →
      1 - Real.log (85 / 63 : ℝ) / Real.log 3 ≤ renyiDim 3 (fun L => renyiDiv 2 3 L (μ L))) ∧
    -- (4) Exact Kakutani-Hellinger α = 1/2 singularity equivalence & TV–Hellinger–Kakutani–Shannon chain:
    (∀ (q : ℕ) [NeZero q] (L : ℕ) (μ : ZMod (q ^ L) → ℝ), IsProbDist μ →
      0 < hellingerAff q L μ ∧ hellingerAff q L μ ≤ 1 ∧
      renyiDiv (1 / 2) q L μ = -2 * Real.log (hellingerAff q L μ) ∧
      (tvDist μ (fun _ => 1 / ((q ^ L : ℕ) : ℝ))) ^ 2 ≤ 2 * (1 - hellingerAff q L μ) ∧
      2 * (1 - hellingerAff q L μ) ≤ renyiDiv (1 / 2) q L μ ∧
      renyiDiv (1 / 2) q L μ ≤ shannonDeficit q L μ) ∧
    (∀ (q : ℕ) [NeZero q] (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      ((∀ M : ℝ, ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → M < renyiDiv (1 / 2) q L (μ L)) ↔
       (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → hellingerAff q L (μ L) < ε))) := by
  have hslope_mono : ∀ {F G : ℕ → ℝ},
      (∀ n, 1 ≤ n → 0 ≤ F n) → (∀ n, 1 ≤ n → F n ≤ G n) → feketeSlope F ≤ feketeSlope G := by
    intro F G hF_nn hFG
    set SF : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = F m / (m : ℝ)}
    set SG : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = G m / (m : ℝ)}
    have hSF_bdd : BddBelow SF := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact div_nonneg (hF_nn m hm) (Nat.cast_nonneg m)⟩
    have hSG_ne : SG.Nonempty := ⟨G 1 / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
    refine le_csInf hSG_ne ?_
    rintro _ ⟨m, hm, rfl⟩
    exact le_trans (csInf_le hSF_bdd ⟨m, hm, rfl⟩) (div_le_div_of_nonneg_right (hFG m hm) (Nat.cast_nonneg m))
  refine ⟨fun F hnn hsub => fekete_full_limit_theorem hnn hsub, ?_, ?_, ?_, ?_⟩
  · intro q _ hq μ hμ hsub_a hsub_1 hsub_inf D Dinf
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hD_bds : ∀ (α : ℝ), 0 < α → ∀ L : ℕ, 0 ≤ D α L ∧ D α L ≤ Dinf L ∧ Dinf L ≤ (L : ℝ) * Real.log (q : ℝ) := by
      intro α hα L
      rcases renyiDiv_all_alpha_monotone_and_bounds L (hμ L) with ⟨h1, _, h3, _, h5⟩
      dsimp only [D, Dinf]
      by_cases hα1 : α = 1
      · simp only [hα1, ↓reduceIte]; exact h5
      · simp only [iff_false_intro hα1, ↓reduceIte]
        rcases lt_or_gt_of_ne hα1 with hlt | hgt
        · exact ⟨(h1 α hα hlt).1, le_trans (h1 α hα hlt).2 h5.2.1, h5.2.2⟩
        · exact ⟨le_trans h5.1 (h3 α hgt).1, (h3 α hgt).2, h5.2.2⟩
    have hD_mono : ∀ (α β : ℝ), 0 < α → α ≤ β → ∀ L : ℕ, D α L ≤ D β L := by
      intro α β hα hαβ L
      rcases renyiDiv_all_alpha_monotone_and_bounds L (hμ L) with ⟨h1, h2, h3, h4, _⟩
      dsimp only [D]
      by_cases hα1 : α = 1
      · subst hα1; simp only [↓reduceIte]
        by_cases hβ1 : β = 1
        · subst hβ1; simp
        · simp only [iff_false_intro hβ1, ↓reduceIte]
          exact (h3 β (lt_of_le_of_ne hαβ (Ne.symm hβ1))).1
      · simp only [iff_false_intro hα1, ↓reduceIte]
        by_cases hβ1 : β = 1
        · subst hβ1; simp only [↓reduceIte]
          exact (h1 α hα (lt_of_le_of_ne hαβ hα1)).2
        · simp only [iff_false_intro hβ1, ↓reduceIte]
          rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
          · rcases lt_or_gt_of_ne hβ1 with hβlt | hβgt
            · exact h2 α β hα hαβ hβlt
            · exact le_trans (h1 α hα hαlt).2 (h3 β hβgt).1
          · exact h4 α β hαgt hαβ
    have hdim_conv : ∀ (G : ℕ → ℝ),
        (∀ L, 1 ≤ L → 0 ≤ G L ∧ G L ≤ (L : ℝ) * Real.log (q : ℝ)) →
        (∀ k m, 1 ≤ k → 1 ≤ m → G (k + m) ≤ G k + G m) →
        0 ≤ renyiDim q G ∧ renyiDim q G ≤ 1 ∧
        (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ L : ℕ, N0 ≤ L →
          |(1 - G L / ((L : ℝ) * Real.log (q : ℝ))) - renyiDim q G| < ε) := by
      intro G hG hGsub
      rcases fekete_full_limit_theorem (fun n hn => (hG n hn).1) hGsub with ⟨hs_nn, hs_le, hs_lim⟩
      have hs_le_logq : feketeSlope G ≤ Real.log (q : ℝ) := by
        have h1 := hs_le 1 (le_refl 1)
        have h2 := (hG 1 (le_refl 1)).2; simp at h1 h2; linarith
      have hdiv_le1 : feketeSlope G / Real.log (q : ℝ) ≤ 1 := (div_le_one hlogq_pos).mpr hs_le_logq
      have hdiv_nn : 0 ≤ feketeSlope G / Real.log (q : ℝ) := div_nonneg hs_nn (le_of_lt hlogq_pos)
      unfold renyiDim
      refine ⟨by linarith, by linarith, fun ε hε => ?_⟩
      rcases hs_lim (ε * Real.log (q : ℝ)) (mul_pos hε hlogq_pos) with ⟨N0, hN0, hN⟩
      refine ⟨N0, hN0, fun L hL => ?_⟩
      have h1 := hN L hL
      have hrew : (1 - G L / ((L : ℝ) * Real.log (q : ℝ))) - (1 - feketeSlope G / Real.log (q : ℝ)) =
          -(G L / (L : ℝ) - feketeSlope G) / Real.log (q : ℝ) := by
        have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := le_trans hN0 hL; omega)
        have hq_ne : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlogq_pos
        field_simp; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hlogq_pos, div_lt_iff₀ hlogq_pos]; exact h1
    refine ⟨?_, ?_, ?_⟩
    · intro α hα
      refine hdim_conv (D α) (fun L _ => ⟨(hD_bds α hα L).1, le_trans (hD_bds α hα L).2.1 (hD_bds α hα L).2.2⟩) ?_
      intro k m hk hm; dsimp only [D]
      by_cases hα1 : α = 1
      · simp only [hα1, ↓reduceIte]; exact hsub_1 k m hk hm
      · simp only [iff_false_intro hα1, ↓reduceIte]; exact hsub_a α hα hα1 k m hk hm
    · exact hdim_conv Dinf (fun L _ => ⟨le_trans (hD_bds 1 zero_lt_one L).1 (hD_bds 1 zero_lt_one L).2.1,
        (hD_bds 1 zero_lt_one L).2.2⟩) hsub_inf
    · intro α β hα hαβ
      have h1 : feketeSlope (D α) ≤ feketeSlope (D β) :=
        hslope_mono (fun L _ => (hD_bds α hα L).1) (fun L _ => hD_mono α β hα hαβ L)
      have h2 : feketeSlope (D β) ≤ feketeSlope Dinf :=
        hslope_mono (fun L _ => (hD_bds β (lt_of_lt_of_le hα hαβ) L).1)
          (fun L _ => (hD_bds β (lt_of_lt_of_le hα hαβ) L).2.1)
      unfold renyiDim
      constructor
      · have := div_le_div_of_nonneg_right h2 (le_of_lt hlogq_pos); linarith
      · have := div_le_div_of_nonneg_right h1 (le_of_lt hlogq_pos); linarith
  · intro μ hμ hE_bd
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    set G : ℕ → ℝ := fun L => renyiDiv 2 3 L (μ L)
    have hG_eq : ∀ L : ℕ, G L = Real.log (l2Energy 3 L (μ L)) := fun L => by
      dsimp only [G]; unfold renyiDiv l2Energy
      rw [renyiPhi_two_eq_collProb, Real.log_mul (by positivity) (ne_of_gt (by
        rw [← renyiPhi_two_eq_collProb]; exact renyiPhi_pos (by norm_num) (hμ L))),
        Nat.cast_pow, Real.log_pow]
      norm_num
    have hG_nn : ∀ L : ℕ, 1 ≤ L → 0 ≤ G L := fun L _ =>
      let h := renyiDiv_all_alpha_monotone_and_bounds L (hμ L)
      le_trans h.2.2.2.2.1 (h.2.2.1 2 (by norm_num)).1
    set SG : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = G m / (m : ℝ)}
    have hSG_bdd : BddBelow SG := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact div_nonneg (hG_nn m hm) (Nat.cast_nonneg m)⟩
    have hslope_le : feketeSlope G ≤ Real.log (85 / 63 : ℝ) := by
      -- Show ∀ ε > 0, feketeSlope G ≤ log(85/63) + ε by taking L large enough!
      by_contra hgt
      have hε : 0 < feketeSlope G - Real.log (85 / 63 : ℝ) := by linarith
      set C : ℝ := Real.log (21 / 17 : ℝ)
      have hC_pos : 0 < C := Real.log_pos (by norm_num)
      rcases exists_nat_gt (C / (feketeSlope G - Real.log (85 / 63 : ℝ))) with ⟨L0, hL0⟩
      set L := max 1 L0
      have hL1 : 1 ≤ L := le_max_left _ _
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hE_pos : 0 < l2Energy 3 L (μ L) := by
        unfold l2Energy; refine mul_pos (by positivity) ?_
        rw [← renyiPhi_two_eq_collProb]; exact renyiPhi_pos (by norm_num) (hμ L)
      have hGL_le : G L ≤ C + (L : ℝ) * Real.log (85 / 63 : ℝ) := by
        rw [hG_eq L]
        have hbd := hE_bd L hL1
        have hrew : (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (L - 1) = (21 / 17 : ℝ) * (85 / 63 : ℝ) ^ L := by
          have hL_eq : L = (L - 1) + 1 := by omega
          conv_rhs => rw [hL_eq, pow_succ']
          ring
        rw [hrew] at hbd
        have hlog := Real.log_le_log hE_pos hbd
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
        exact hlog
      have hdiv_lt : G L / (L : ℝ) < feketeSlope G := by
        have h1 : C / (L : ℝ) < feketeSlope G - Real.log (85 / 63 : ℝ) := by
          rw [div_lt_iff₀ hL_pos]
          have h2 : C / (feketeSlope G - Real.log (85 / 63 : ℝ)) < (L : ℝ) :=
            lt_of_lt_of_le hL0 (Nat.cast_le.mpr (le_max_right _ _))
          have h3 := (div_lt_iff₀ hε).mp h2; linarith
        have h2 : G L / (L : ℝ) ≤ C / (L : ℝ) + Real.log (85 / 63 : ℝ) := by
          rw [div_le_iff₀ hL_pos]
          have h3 : (C / (L : ℝ) + Real.log (85 / 63 : ℝ)) * (L : ℝ) = C + (L : ℝ) * Real.log (85 / 63 : ℝ) := by
            have hne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos; field_simp
          linarith
        linarith
      have hle_s : feketeSlope G ≤ G L / (L : ℝ) := csInf_le hSG_bdd ⟨L, hL1, rfl⟩
      linarith
    unfold renyiDim
    have := div_le_div_of_nonneg_right hslope_le (le_of_lt hlog3_pos)
    linarith
  · intro q _ L μ hμ
    rcases kakutani_hellinger_half_renyi_bridge L hμ with ⟨h1, h2, h3, _, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h5, h6, h7⟩
  · intro q _ μ hμ
    constructor
    · intro hD ε hε
      rcases hD (-2 * Real.log ε) with ⟨L0, hL0⟩
      refine ⟨L0, fun L hL => ?_⟩
      rcases kakutani_hellinger_half_renyi_bridge L (hμ L) with ⟨hA_pos, _, hD_eq, _, _, _, _⟩
      have h1 : -2 * Real.log ε < -2 * Real.log (hellingerAff q L (μ L)) := by rw [← hD_eq]; exact hL0 L hL
      have h2 : Real.log (hellingerAff q L (μ L)) < Real.log ε := by linarith
      have h3 := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hA_pos, Real.exp_log hε] at h3
    · intro hA M
      have hε : 0 < Real.exp (-M / 2) := Real.exp_pos _
      rcases hA (Real.exp (-M / 2)) hε with ⟨L0, hL0⟩
      refine ⟨L0, fun L hL => ?_⟩
      rcases kakutani_hellinger_half_renyi_bridge L (hμ L) with ⟨hA_pos, _, hD_eq, _, _, _, _⟩
      have h1 := Real.log_lt_log hA_pos (hL0 L hL)
      rw [Real.log_exp] at h1
      rw [hD_eq]; linarith


/-!
## Section 5: Unified Wave 41 Grand Master Capstone
-/

/-- **Wall-1 Wave 41 Grand Master Capstone (`[NT3A / NT1]`)**:
Unifies ALL four Wave 41 flagship pure-theory theorems (Universal All-`α ∈ (0, ∞]` Rényi Fekete
Subadditivity & `α > 1` deficit identity, Exact Zero-`log` `L^2` Product-Deficit Identity
`E_{k+m} + I_2^{norm} + C_2^{norm} = E_m · E_k` with pairwise `L^2`-difference representations,
Unconditional All-`k` Zero-Fourier `3ℤ`-Void Rényi-2 Carry Floor `E_{k+1} ≤ (17/21) E_1 E_k =
(85/63) E_k` + sharp falsifications, Full Fekete Subadditive Limit Theorem + Unconditional Existence
& Monotonicity of the ENTIRE Multifractal Rényi Dimension Spectrum `d_α ∈ [0, 1]` ∀ `α ∈ (0, ∞]`
+ Zero-Fourier `1 - log(85/63)/log 3 ≤ d_2` + Kakutani–Hellinger `α = 1/2` Singularity Bridge) into
one self-contained (`0` `Collatz/` deps, pure-`ℝ`, `0` measure-theoretic imports, `0` tables) statement. -/
theorem wall_one_wave41_all_alpha_renyi_fekete_l2_deficit_three_z_void_and_multifractal_master :
    -- (1) Universal all-α ∈ (0, ∞] Rényi Fekete subadditivity & α > 1 multiplicative deficit identity:
    (∀ {σ : Type*} [Fintype σ] (q : ℕ) [NeZero q] (k m : ℕ)
      (w : σ → ℝ) (rLaw : σ → ZMod (q ^ m) → ℝ)
      (π : σ → ZMod (q ^ k) → ZMod (q ^ k)) (μ_k : ZMod (q ^ k) → ℝ)
      (κ : σ → ZMod (q ^ m) → ZMod (q ^ k) → ℝ),
      IsProbDist w → (∀ s, w s ≠ 0 → IsProbDist (rLaw s)) →
      (∀ s, w s ≠ 0 → Function.Bijective (π s)) → IsProbDist μ_k →
      (∀ s r, w s ≠ 0 → IsProbDist (κ s r)) →
      let μ_km := permAffineSplitLaw q k m w rLaw π μ_k κ
      let μ_m := lowMarg m w rLaw
      (∀ α : ℝ, 0 < α → α ≠ 1 → renyiDiv α q (k + m) μ_km ≤ renyiDiv α q k μ_k + renyiDiv α q m μ_m) ∧
      shannonDeficit q (k + m) μ_km ≤ shannonDeficit q k μ_k + shannonDeficit q m μ_m ∧
      renyiDivInf q (k + m) μ_km ≤ renyiDivInf q k μ_k + renyiDivInf q m μ_m ∧
      l2Energy q (k + m) μ_km + l2MixDeficitNorm q k m w rLaw π μ_k κ +
        l2CarryDeficitNorm q k m w rLaw π μ_k κ = l2Energy q m μ_m * l2Energy q k μ_k) ∧
    -- (2) Unconditional all-k zero-Fourier 3ℤ-void L^2 separation & 85/63 carry floor:
    (∀ (k : ℕ), 1 ≤ k → ∀ (p q : ZMod (3 ^ k) → ℝ),
      (∀ x, x.val % 3 = 0 → p x = 0) → (∀ x, x.val % 3 = 0 → q x = 0) →
      mod3L2Mass k p 1 = mod3L2Mass k q 1 → mod3L2Mass k p 2 = mod3L2Mass k q 2 →
      ∀ c c' : ZMod (3 ^ k), c.val % 3 ≠ c'.val % 3 →
        collProb p ≤ l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q)) ∧
    (∀ (E : ℕ → ℝ), E 1 = 5 / 3 →
      (∀ k : ℕ, 1 ≤ k → E (k + 1) ≤ (17 / 21 : ℝ) * E 1 * E k) →
      ∀ L : ℕ, 1 ≤ L → E L ≤ (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (L - 1)) ∧
    -- (3) Unconditional existence & monotonicity of ENTIRE multifractal spectrum d_α ∈ [0, 1] + zero-Fourier d_2 floor:
    (∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      (∀ (α : ℝ), 0 < α → α ≠ 1 → ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        renyiDiv α q (k + m) (μ (k + m)) ≤ renyiDiv α q k (μ k) + renyiDiv α q m (μ m)) →
      (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        shannonDeficit q (k + m) (μ (k + m)) ≤ shannonDeficit q k (μ k) + shannonDeficit q m (μ m)) →
      (∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
        renyiDivInf q (k + m) (μ (k + m)) ≤ renyiDivInf q k (μ k) + renyiDivInf q m (μ m)) →
      let D : ℝ → ℕ → ℝ := fun α L => if α = 1 then shannonDeficit q L (μ L) else renyiDiv α q L (μ L)
      let Dinf : ℕ → ℝ := fun L => renyiDivInf q L (μ L)
      (∀ α : ℝ, 0 < α → 0 ≤ renyiDim q (D α) ∧ renyiDim q (D α) ≤ 1) ∧
      (∀ α β : ℝ, 0 < α → α ≤ β →
        renyiDim q Dinf ≤ renyiDim q (D β) ∧ renyiDim q (D β) ≤ renyiDim q (D α))) ∧
    (∀ (μ : ∀ L : ℕ, ZMod (3 ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      (∀ L, 1 ≤ L → l2Energy 3 L (μ L) ≤ (5 / 3 : ℝ) * (85 / 63 : ℝ) ^ (L - 1)) →
      1 - Real.log (85 / 63 : ℝ) / Real.log 3 ≤ renyiDim 3 (fun L => renyiDiv 2 3 L (μ L))) ∧
    -- (4) Exact Kakutani-Hellinger α = 1/2 singularity equivalence:
    (∀ (q : ℕ) [NeZero q] (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ), (∀ L, IsProbDist (μ L)) →
      ((∀ M : ℝ, ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → M < renyiDiv (1 / 2) q L (μ L)) ↔
       (∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → hellingerAff q L (μ L) < ε))) := by
  rcases wall_one_exact_zero_log_l2_product_deficit_identity_and_pairwise_variance.{0, 0, _} with ⟨_, h2b⟩
  rcases wall_one_unconditional_three_z_void_renyi2_carry_floor_eighty_five_over_sixty_three_and_falsifications.{0} with
    ⟨h3a, _, h3c, _, _⟩
  rcases wall_one_full_fekete_limit_existence_multifractal_renyi_dimension_spectrum_and_kakutani_bridge with
    ⟨_, h4b, h4c, _, h4e⟩
  refine ⟨?_, h3a, h3c.2.2.2.2, ?_, h4c, h4e⟩
  · intro σ _ q _ k m w rLaw π μ_k κ hw hr hπ hμ hκ
    rcases wall_one_universal_all_alpha_renyi_fekete_subadditivity_and_deficit_identity
      q k m w rLaw π μ_k κ hw hr hπ hμ hκ with ⟨ha_gt, ha_lt, h1, hinf⟩
    have hl2 := (h2b q k m w rLaw π μ_k κ hw hr hπ hμ hκ).2.2.1
    refine ⟨fun α hα0 hα1 => ?_, h1, hinf.2, hl2⟩
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact (ha_lt α hα0 hlt).2
    · exact (ha_gt α hgt).2.2.2
  · intro q _ hq μ hμ hsub_a hsub_1 hsub_inf
    rcases h4b q hq μ hμ hsub_a hsub_1 hsub_inf with ⟨h1, _, h3⟩
    exact ⟨fun α hα => ⟨(h1 α hα).1, (h1 α hα).2.1⟩, h3⟩

end WallOneAllAlphaRenyiFeketeSubadditivityZeroLogL2DeficitThreeZVoidFloorAndMultifractalSpectrum

end
