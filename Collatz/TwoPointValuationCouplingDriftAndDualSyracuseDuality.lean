module

public import Collatz.EliahouCycleTheory

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Two-Point `2`-Adic Valuation Coupling, Conditional-vs-Diagonal Haar Drift Separation, and Dual Backward Syracuse `mod 3` Parity-Nilpotency Duality

This standalone module formalizes three structural pillars from Reports `DL`, `DM`, `EG`, `EH`,
and `EI` (`[DL1]`, `[DM3]`, `[EG3]`, `[EH2]`, `[EI1]`), building cleanly on committed
`Collatz.EliahouCycleTheory` with strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), zero compiler options, zero banned tokens,
zero infinite sums or measure-theoretic integrals, and default compiler heartbeats:

1. **§1 — Exact 2-Point `2`-Adic Ultrametric Gap Trichotomy & `r`-Step Valuation Coupling (`[EI1] + [EH2]`)**:
   - Exact single-step gap law `a * x + s = 2^v * x'`, `a * y + s = 2^v * y' ⟹ 2^v * (y' - x') = a * (y - x)`
     and iterated `r`-step coupling **`2^V * (y_r - x_r) = a^r * (y_0 - x_0)`** (`V = vs.sum`,
     `r = vs.length`) with contraction equivalence **`|y_r - x_r| < |y_0 - x_0| ↔ a^r < 2^V`** and
     exact `2`-adic divisibility `2^V ∣ (y_0 - x_0)` for odd `a`.
   - Complete **3-way Ultrametric Gap Trichotomy** (`two_adic_gap_trichotomy`) for odd `a` and
     `a * x + s = 2^v * u` (`u` odd):
     1. *Lock-and-drop (`v_2(y - x) > v`)*: preserves exact `2`-adic valuation `v` on `a * y + s`
        and drops `v_2(y - x)` cleanly by `v` (`k ↦ k - v`);
     2. *Deterministic Split Gate `G_±` (`v_2(y - x) = v`)*: forces `(2 : ℤ)^(v + 1) ∣ (a * y + s)`;
     3. *Strict-reversal regime (`v_2(y - x) < v`, `k < v`)*: forces exact `2^k ∥ (a * y + s)`.

2. **§2 — Compressed Parity Haar Drift `(1/2) ln(a/4)` vs Syracuse Haar Drift `ln(a/4)` vs Diagonal Stay Drift `ln a - (4/3) ln 2` (`[EI1]`)**:
   - Closed-form finite-level expectation identities (purely finite sums) for both unconditioned Syracuse
     weights (`2^{-v}`, expectation `2 - (N + 2)/2^N → 2`) and diagonal equal-valuation
     weights (`3 · 4^{-v}`, expectation `4/3 - (3N + 4)/(3 · 4^N) → 4/3`), plus finite truncation
     error bounds converging cleanly to `syrHaarDrift a` and `diagCondDrift a`.
   - Sharp sign thresholds: `parityHaarDrift a < 0 ↔ syrHaarDrift a < 0 ↔ a ≤ 3`, whereas
     **`diagCondDrift a < 0 ↔ a^3 < 16 ↔ a ≤ 2`** (so **`diagCondDrift 3 > 0`** since `27 > 16`!).
   - Certified numerical `[EI1]` stay-drift brackets: **`-0.144 < parityHaarDrift 3 < -0.143`**
     (`(1/2) ln(3/4) ≈ -0.14384`) and **`+0.111 < parityHaarDrift 5 < +0.112`**
     (`(1/2) ln(5/4) ≈ +0.11157`).

3. **§3 — Backward Syracuse `mod 3` Preimage Parity Lock, Dual `±1` Conjugacy, & `3^m`-Nilpotency (`[DL1] + [DM3] + [EG3]`)**:
   - `no_syracuse_preimage_three_dvd`: `3 * x ± 1 = 2^v * y ⟹ ¬(3 ∣ y)`.
   - Exact `2`-adic-to-`3`-adic parity lock for BOTH signs:
     * `3x + 1`: `y ≡ 1 [ZMOD 3] ↔ Even v` and `y ≡ 2 [ZMOD 3] ↔ Odd v`;
     * `3x - 1`: `y ≡ 2 [ZMOD 3] ↔ Even v` and `y ≡ 1 [ZMOD 3] ↔ Odd v`;
     * Exact dual negation bridge `3 * x + 1 = 2^v * y ↔ 3 * (-x) - 1 = 2^v * (-y)` and compatibility
       with `EliahouCycleTheory.syracuseStep_mod_three_eq_one_iff_even_val`.
   - Universal `a^m`-nilpotency `(a : ZMod (a^m))^m = 0` (`(3 : ZMod (3^m))^m = 0`), proving
     `k`-step backward preimage congruences modulo `3^m` become independent of `x` once `m ≤ k`.

4. **§4 — Master Capstone Theorem (`two_point_valuation_coupling_drift_and_dual_syracuse_master`)**.
-/

@[expose] public section

namespace TwoPointValuationCouplingDriftAndDualSyracuseDuality

open scoped BigOperators

/-!
## §1. Exact 2-Point `2`-Adic Ultrametric Gap Trichotomy & `r`-Step Valuation Coupling (`[EI1] + [EH2]`)
-/

section TwoPointValuationCoupling

/-- Exact single-step integer gap law (`[EI1] + [EH2]`):
if `a * x + s = 2^v * x'` and `a * y + s = 2^v * y'`, then `2^v * (y' - x') = a * (y - x)`. -/
theorem syracuse_one_step_gap_eq {a s x x' y y' : ℤ} {v : ℕ}
    (hx : a * x + s = (2 : ℤ) ^ v * x')
    (hy : a * y + s = (2 : ℤ) ^ v * y') :
    (2 : ℤ) ^ v * (y' - x') = a * (y - x) := by
  calc (2 : ℤ) ^ v * (y' - x')
      = (2 : ℤ) ^ v * y' - (2 : ℤ) ^ v * x' := by ring
    _ = (a * y + s) - (a * x + s) := by rw [← hy, ← hx]
    _ = a * (y - x) := by ring

/-- Exact multi-step integer Syracuse valuation sequence relation:
`SyrStepSeq a s vs x₀ x_r` records `r = vs.length` consecutive `a * x_i + s = 2^(v_i) * x_{i+1}`
transitions along the `2`-adic valuation vector `vs : List ℕ`. -/
inductive SyrStepSeq (a s : ℤ) : List ℕ → ℤ → ℤ → Prop
  | nil (x : ℤ) : SyrStepSeq a s [] x x
  | cons {v : ℕ} {vs : List ℕ} {x x1 xr : ℤ}
      (hstep : a * x + s = (2 : ℤ) ^ v * x1)
      (htail : SyrStepSeq a s vs x1 xr) :
      SyrStepSeq a s (v :: vs) x xr

/-- **Exact `r`-Step Valuation Coupling Identity (`[EI1] + [EH2]`)**:
If `x_0 → x_r` and `y_0 → y_r` match along the same valuation vector `vs : List ℕ` (`V = vs.sum`,
`r = vs.length`), then **`2^V * (y_r - x_r) = a^r * (y_0 - x_0)`**. -/
theorem syrStepSeq_gap_eq {a s : ℤ} :
    ∀ {vs : List ℕ} {x₀ x_r y₀ y_r : ℤ},
      SyrStepSeq a s vs x₀ x_r → SyrStepSeq a s vs y₀ y_r →
      (2 : ℤ) ^ vs.sum * (y_r - x_r) = a ^ vs.length * (y₀ - x₀) := by
  intro vs
  induction vs with
  | nil =>
    intro x₀ x_r y₀ y_r hx hy
    cases hx
    cases hy
    simp
  | cons v vs ih =>
    intro x₀ x_r y₀ y_r hx hy
    cases hx with
    | cons hxstep hxtail =>
      rename_i x₁
      cases hy with
      | cons hystep hytail =>
        rename_i y₁
        have hih := ih hxtail hytail
        simp only [List.sum_cons, List.length_cons]
        calc (2 : ℤ) ^ (v + vs.sum) * (y_r - x_r)
            = (2 : ℤ) ^ v * ((2 : ℤ) ^ vs.sum * (y_r - x_r)) := by
                rw [pow_add, mul_assoc]
          _ = (2 : ℤ) ^ v * (a ^ vs.length * (y₁ - x₁)) := by rw [hih]
          _ = a ^ vs.length * ((2 : ℤ) ^ v * y₁ - (2 : ℤ) ^ v * x₁) := by ring
          _ = a ^ vs.length * ((a * y₀ + s) - (a * x₀ + s)) := by rw [← hystep, ← hxstep]
          _ = a ^ (vs.length + 1) * (y₀ - x₀) := by rw [pow_succ']; ring

/-- **Exact `r`-Step Gap Contraction / Expansion Equivalence (`|y_r - x_r| < |y_0 - x_0| ↔ a^r < 2^V`)**:
Along any matched valuation sequence `vs` (`0 < a`, `y₀ ≠ x₀`):
- `(2 : ℤ) ^ vs.sum * |y_r - x_r| = a ^ vs.length * |y_0 - x_0|`,
- `|y_r - x_r| < |y_0 - x_0| ↔ a ^ vs.length < (2 : ℤ) ^ vs.sum`,
- `|y_0 - x_0| < |y_r - x_r| ↔ (2 : ℤ) ^ vs.sum < a ^ vs.length`. -/
theorem syrStepSeq_abs_gap_contraction_iff {a s : ℤ} (ha : 0 < a)
    {vs : List ℕ} {x₀ x_r y₀ y_r : ℤ} (hne : y₀ ≠ x₀)
    (hx : SyrStepSeq a s vs x₀ x_r) (hy : SyrStepSeq a s vs y₀ y_r) :
    ((2 : ℤ) ^ vs.sum * |y_r - x_r| = a ^ vs.length * |y₀ - x₀|) ∧
    (|y_r - x_r| < |y₀ - x₀| ↔ a ^ vs.length < (2 : ℤ) ^ vs.sum) ∧
    (|y₀ - x₀| < |y_r - x_r| ↔ (2 : ℤ) ^ vs.sum < a ^ vs.length) := by
  have hgap := syrStepSeq_gap_eq hx hy
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ vs.sum := by positivity
  have hapos : (0 : ℤ) < a ^ vs.length := by positivity
  have hdpos : 0 < |y₀ - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs : (2 : ℤ) ^ vs.sum * |y_r - x_r| = a ^ vs.length * |y₀ - x₀| := by
    have h1 := congrArg abs hgap
    rw [abs_mul, abs_mul, abs_of_pos h2pos, abs_of_pos hapos] at h1
    exact h1
  refine ⟨habs, ?_, ?_⟩
  · constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_left hlt h2pos
      rw [habs] at hm
      nlinarith
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt hdpos
      nlinarith
  · constructor
    · intro hlt
      have hm := mul_lt_mul_of_pos_left hlt h2pos
      rw [habs] at hm
      nlinarith
    · intro hlt
      have hm := mul_lt_mul_of_pos_right hlt hdpos
      nlinarith

/-- **Exact `2`-Adic Divisibility Forcing (`2^V ∣ y₀ - x₀`)**:
For every odd integer `a` (`a % 2 = 1`), any matched `r`-step valuation sequence `vs` with
`V = vs.sum` forces `(2 : ℤ) ^ vs.sum ∣ (y₀ - x₀)` (explaining why `[EH2]`/`[EI1]` `o₀ = o₁`
coalescence requires `2`-adic alignment across all `V` steps!). -/
theorem syrStepSeq_pow_two_dvd {a s : ℤ} (ha : a % 2 = 1)
    {vs : List ℕ} {x₀ x_r y₀ y_r : ℤ}
    (hx : SyrStepSeq a s vs x₀ x_r) (hy : SyrStepSeq a s vs y₀ y_r) :
    (2 : ℤ) ^ vs.sum ∣ (y₀ - x₀) := by
  have hgap := syrStepSeq_gap_eq hx hy
  have ha_odd : ∃ t : ℤ, a = 2 * t + 1 := ⟨a / 2, by omega⟩
  rcases ha_odd with ⟨t, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
  have hcop_pow : IsCoprime ((2 : ℤ) ^ vs.sum) ((2 * t + 1) ^ vs.length) := hcop2.pow
  have hdvd : (2 : ℤ) ^ vs.sum ∣ (2 * t + 1) ^ vs.length * (y₀ - x₀) := ⟨y_r - x_r, hgap.symm⟩
  exact hcop_pow.dvd_of_dvd_mul_left hdvd

/-- **Exact 3-Way Ultrametric Gap Trichotomy (`[EI1] + [EH2]`)**:
Fix odd `a : ℤ`, `s : ℤ`, `v : ℕ`, odd `u : ℤ`, and `x : ℤ` with `a * x + s = 2^v * u`.
For ANY partner point `y : ℤ`, the `2`-adic valuation `v_2(y - x)` splits exhaustively into:
1. **Lock-and-drop (`v_2(y - x) > v`)**: if `y - x = 2^(v+1) * q`, then `a * y + s = 2^v * u'`
   with `u'` odd (exact same `v`); furthermore if `y - x = 2^k * w` (`v < k`, `w` odd), then
   `u' - u = 2^(k - v) * (a * w)` with `a * w` odd (`v_2` of the difference drops cleanly by `v`)!
2. **Deterministic Split Gate `G_±` (`v_2(y - x) = v`)**: if `y - x = 2^v * w` (`w` odd), then
   `u + a * w` is ALWAYS even and `(2 : ℤ)^(v + 1) ∣ (a * y + s)` (strict valuation jump ≥ `1`)!
3. **Strict-reversal regime (`v_2(y - x) < v`)**: if `y - x = 2^k * w` (`k < v`, `w` odd), then
   `a * y + s = 2^k * u'` with `u'` odd, hence `(2 : ℤ)^k ∣ (a * y + s)` and `¬ ((2 : ℤ)^(k + 1) ∣ (a * y + s))`
   (`v_2(a * y + s) = k` deterministically!). -/
theorem two_adic_gap_trichotomy {a s x y u : ℤ} {v : ℕ}
    (ha : a % 2 = 1) (hu : u % 2 = 1) (hx : a * x + s = (2 : ℤ) ^ v * u) :
    -- (1a) Lock (`2^(v+1) ∣ y - x`): same valuation v and odd quotient u'
    (∀ {q : ℤ}, y - x = (2 : ℤ) ^ (v + 1) * q →
      ∃ u' : ℤ, u' % 2 = 1 ∧ a * y + s = (2 : ℤ) ^ v * u' ∧
        (2 : ℤ) ^ v * (u' - u) = a * (y - x)) ∧
    -- (1b) Lock-and-drop (`y - x = 2^k * w`, v < k, w odd): difference valuation drops by v to k - v
    (∀ {k : ℕ} {w : ℤ}, v < k → w % 2 = 1 → y - x = (2 : ℤ) ^ k * w →
      ∃ u' : ℤ, u' % 2 = 1 ∧ a * y + s = (2 : ℤ) ^ v * u' ∧
        u' - u = (2 : ℤ) ^ (k - v) * (a * w) ∧ (a * w) % 2 = 1) ∧
    -- (2) Deterministic Split Gate (`y - x = 2^v * w`, w odd): 2^(v+1) ∣ (a * y + s)
    (∀ {w : ℤ}, w % 2 = 1 → y - x = (2 : ℤ) ^ v * w →
      (2 : ℤ) ^ (v + 1) ∣ a * y + s) ∧
    -- (3) Strict-reversal (`y - x = 2^k * w`, k < v, w odd): exact valuation collapse 2^k ∥ (a * y + s)
    (∀ {k : ℕ} {w : ℤ}, k < v → w % 2 = 1 → y - x = (2 : ℤ) ^ k * w →
      ∃ u' : ℤ, u' % 2 = 1 ∧ a * y + s = (2 : ℤ) ^ k * u' ∧
        (2 : ℤ) ^ k ∣ a * y + s ∧ ¬ ((2 : ℤ) ^ (k + 1) ∣ a * y + s)) := by
  have hy_decomp : a * y + s = (2 : ℤ) ^ v * u + a * (y - x) := by
    calc a * y + s = (a * x + s) + a * (y - x) := by ring
      _ = (2 : ℤ) ^ v * u + a * (y - x) := by rw [hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨u + 2 * (a * q), by omega, ?_, ?_⟩
    · rw [hy_decomp, hq, pow_succ']
      ring
    · rw [hq, pow_succ']
      ring
  · intro k w hvk hw hkw
    have haw : (a * w) % 2 = 1 := by
      rw [Int.mul_emod, ha, hw]
      norm_num
    have hkv1 : 1 ≤ k - v := by omega
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k - v) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨d, hd⟩
    refine ⟨u + (2 : ℤ) ^ (k - v) * (a * w), ?_, ?_, by ring, haw⟩
    · rw [hd, mul_assoc]; omega
    · rw [hy_decomp, hkw]
      have hk_eq : k = v + (k - v) := by omega
      conv_lhs => rhs; rhs; rw [hk_eq, pow_add]
      ring
  · intro w hw hvw
    have haw : (a * w) % 2 = 1 := by
      rw [Int.mul_emod, ha, hw]
      norm_num
    have hev : ∃ t : ℤ, u + a * w = 2 * t := ⟨(u + a * w) / 2, by omega⟩
    rcases hev with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy_decomp, hvw]
    calc (2 : ℤ) ^ v * u + a * ((2 : ℤ) ^ v * w)
        = (2 : ℤ) ^ v * (u + a * w) := by ring
      _ = (2 : ℤ) ^ v * (2 * t) := by rw [ht]
      _ = (2 : ℤ) ^ (v + 1) * t := by rw [pow_succ']; ring
  · intro k w hkv hw hkw
    have haw : (a * w) % 2 = 1 := by
      rw [Int.mul_emod, ha, hw]
      norm_num
    have hvk1 : 1 ≤ v - k := by omega
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (v - k) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨d, hd⟩
    let u' : ℤ := (2 : ℤ) ^ (v - k) * u + a * w
    have hu' : u' % 2 = 1 := by
      dsimp only [u']
      rw [hd, mul_assoc]
      omega
    have heq : a * y + s = (2 : ℤ) ^ k * u' := by
      dsimp only [u']
      rw [hy_decomp, hkw]
      have hv_eq : v = k + (v - k) := by omega
      conv_lhs => lhs; lhs; rw [hv_eq, pow_add]
      ring
    refine ⟨u', hu', heq, ⟨u', heq⟩, ?_⟩
    intro hdvd1
    rcases hdvd1 with ⟨q, hq⟩
    have hmul : (2 : ℤ) ^ k * u' = (2 : ℤ) ^ k * (2 * q) := by
      rw [← heq, hq, pow_succ']
      ring
    have h2ne : (2 : ℤ) ^ k ≠ 0 := by positivity
    have hcancel := mul_left_cancel₀ h2ne hmul
    omega

end TwoPointValuationCoupling

/-!
## §2. Compressed Parity Drift `(1/2) ln(a/4)` vs Syracuse Drift `ln(a/4)` vs Diagonal Stay Drift `ln a - (4/3) ln 2` (`[EI1]`)
-/

section HaarVsDiagonalDrift

/-- Exact compressed parity Haar log-drift `(1/2) * log (a / 4)` matching `[EI1]` stay steps
`o₀ == o₁` (`-0.14384` for `a = 3`, `+0.11157` for `a = 5`). -/
noncomputable def parityHaarDrift (a : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((a : ℝ) / 4)

/-- Exact unconditioned Syracuse Haar log-drift `log (a / 4) = log a - 2 log 2` (`𝔼[v] = 2`). -/
noncomputable def syrHaarDrift (a : ℕ) : ℝ :=
  Real.log ((a : ℝ) / 4)

/-- Exact diagonal equal-valuation (`v_0 = v_1`, weights `3 * 4^{-v}`) conditional stay drift
`log a - (4 / 3) * log 2 = (1 / 3) * log (a^3 / 16)`. -/
noncomputable def diagCondDrift (a : ℕ) : ℝ :=
  Real.log (a : ℝ) - (4 / 3 : ℝ) * Real.log 2

/-- **Exact Closed-Form Finite Unconditioned Syracuse Weights (`2^{-v}`)** & Diagonal Weights (`3 · 4^{-v}`)
over `Finset.range N`:
1. `∑_{v < N} 1 / 2^(v + 1) = 1 - 1 / 2^N`,
2. `∑_{v < N} (v + 1) / 2^(v + 1) = 2 - (N + 2) / 2^N` (`→ 2`),
3. `∑_{v < N} 3 / 4^(v + 1) = 1 - 1 / 4^N`,
4. `∑_{v < N} 3 * (v + 1) / 4^(v + 1) = 4 / 3 - (3 * N + 4) / (3 * 4^N)` (`→ 4 / 3`). -/
theorem finite_haar_and_diag_valuation_sums (N : ℕ) :
    (∑ v ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ (v + 1) = 1 - 1 / (2 : ℝ) ^ N) ∧
    (∑ v ∈ Finset.range N, ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (v + 1) =
      2 - ((N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
    (∑ v ∈ Finset.range N, (3 : ℝ) / (4 : ℝ) ^ (v + 1) = 1 - 1 / (4 : ℝ) ^ N) ∧
    (∑ v ∈ Finset.range N, (3 : ℝ) * ((v + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (v + 1) =
      (4 / 3 : ℝ) - ((3 * N + 4 : ℕ) : ℝ) / (3 * (4 : ℝ) ^ N)) := by
  induction N with
  | zero =>
    norm_num
  | succ N ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
    have h4ne : (4 : ℝ) ^ N ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, ih1, pow_succ']
      field_simp [h2ne]
      ring
    · rw [Finset.sum_range_succ, ih2, pow_succ']
      push_cast
      field_simp [h2ne]
      ring
    · rw [Finset.sum_range_succ, ih3, pow_succ']
      field_simp [h4ne]
      ring
    · rw [Finset.sum_range_succ, ih4, pow_succ']
      push_cast
      field_simp [h4ne]
      ring

/-- **Finite-Truncation Convergence to `syrHaarDrift a` and `diagCondDrift a`**:
For every `a ≥ 1` and every `N : ℕ`, the `N`-truncated Syracuse drift and diagonal stay drift
satisfy exact remainder identities tending geometrically (`2^{-N}` and `4^{-N}`) to
`syrHaarDrift a` and `diagCondDrift a`. -/
theorem finite_drift_truncations_exact {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    ((∑ v ∈ Finset.range N, ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) *
        (Real.log (a : ℝ) - ((v + 1 : ℕ) : ℝ) * Real.log 2)) - syrHaarDrift a =
      (((N + 2 : ℕ) : ℝ) * Real.log 2 - Real.log (a : ℝ)) / (2 : ℝ) ^ N) ∧
    ((∑ v ∈ Finset.range N, ((3 : ℝ) / (4 : ℝ) ^ (v + 1)) *
        (Real.log (a : ℝ) - ((v + 1 : ℕ) : ℝ) * Real.log 2)) - diagCondDrift a =
      (((3 * N + 4 : ℕ) : ℝ) * Real.log 2 / 3 - Real.log (a : ℝ)) / (4 : ℝ) ^ N) := by
  rcases finite_haar_and_diag_valuation_sums N with ⟨hs1, hs2, hd1, hd2⟩
  have haR : (0 : ℝ) < (a : ℝ) := by positivity
  have hsyr_rew : syrHaarDrift a = Real.log (a : ℝ) - 2 * Real.log 2 := by
    unfold syrHaarDrift
    rw [Real.log_div haR.ne' (by norm_num)]
    have h4 : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  have hexpand : ∀ (w : ℕ → ℝ),
      (∑ v ∈ Finset.range N, w v * (Real.log (a : ℝ) - ((v + 1 : ℕ) : ℝ) * Real.log 2)) =
        (∑ v ∈ Finset.range N, w v) * Real.log (a : ℝ) -
          (∑ v ∈ Finset.range N, w v * ((v + 1 : ℕ) : ℝ)) * Real.log 2 := by
    intro w
    calc ∑ v ∈ Finset.range N, w v * (Real.log (a : ℝ) - ((v + 1 : ℕ) : ℝ) * Real.log 2)
        = ∑ v ∈ Finset.range N, (w v * Real.log (a : ℝ) - w v * ((v + 1 : ℕ) : ℝ) * Real.log 2) := by
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ v ∈ Finset.range N, w v * Real.log (a : ℝ)) -
            ∑ v ∈ Finset.range N, w v * ((v + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ v ∈ Finset.range N, w v) * Real.log (a : ℝ) -
            (∑ v ∈ Finset.range N, w v * ((v + 1 : ℕ) : ℝ)) * Real.log 2 := by
            rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · have h1 := hexpand (fun v => (1 : ℝ) / (2 : ℝ) ^ (v + 1))
    have h1' : (∑ v ∈ Finset.range N, ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) * ((v + 1 : ℕ) : ℝ)) =
        ∑ v ∈ Finset.range N, ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (v + 1) := by
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, h1', hs1, hs2, hsyr_rew]
    ring
  · have h2 := hexpand (fun v => (3 : ℝ) / (4 : ℝ) ^ (v + 1))
    have h2' : (∑ v ∈ Finset.range N, ((3 : ℝ) / (4 : ℝ) ^ (v + 1)) * ((v + 1 : ℕ) : ℝ)) =
        ∑ v ∈ Finset.range N, (3 : ℝ) * ((v + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (v + 1) := by
      refine Finset.sum_congr rfl fun v _ => by ring
    unfold diagCondDrift
    rw [h2, h2', hd1, hd2]
    ring

/-- **Sharp Sign Dichotomy Separating `parityHaarDrift` / `syrHaarDrift` (`a ≤ 3`) vs `diagCondDrift` (`a ≤ 2`, Expanding at `a = 3`!)**:
For EVERY `a ≥ 1`:
- `syrHaarDrift a = 2 * parityHaarDrift a`,
- `parityHaarDrift a < 0 ↔ a ≤ 3` and `syrHaarDrift a < 0 ↔ a ≤ 3` (and `> 0 ↔ 5 ≤ a`),
- `diagCondDrift a = (1 / 3) * Real.log (a^3 / 16)`, so **`diagCondDrift a < 0 ↔ a ≤ 2`** and
  **`0 < diagCondDrift a ↔ 3 ≤ a`** (`3^3 = 27 > 16`, proving that equal-valuation conditioning
  strictly expands even at `a = 3`!). -/
theorem drift_sign_dichotomies {a : ℕ} (ha : 1 ≤ a) :
    (syrHaarDrift a = 2 * parityHaarDrift a) ∧
    (parityHaarDrift a < 0 ↔ a ≤ 3) ∧
    (0 < parityHaarDrift a ↔ 5 ≤ a) ∧
    (syrHaarDrift a < 0 ↔ a ≤ 3) ∧
    (0 < syrHaarDrift a ↔ 5 ≤ a) ∧
    (diagCondDrift a = (1 / 3 : ℝ) * Real.log ((a : ℝ) ^ 3 / 16)) ∧
    (diagCondDrift a < 0 ↔ a ≤ 2) ∧
    (0 < diagCondDrift a ↔ 3 ≤ a) := by
  have haR : (0 : ℝ) < (a : ℝ) := by positivity
  have hsyr_eq : syrHaarDrift a = 2 * parityHaarDrift a := by
    unfold syrHaarDrift parityHaarDrift; ring
  have hsyr_neg : syrHaarDrift a < 0 ↔ a ≤ 3 := by
    unfold syrHaarDrift
    have hpos_div : (0 : ℝ) < (a : ℝ) / 4 := by positivity
    constructor
    · intro hneg
      by_contra h4
      have ha4 : 4 ≤ a := by omega
      have hge1 : 1 ≤ (a : ℝ) / 4 := by
        have : (4 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha4
        linarith
      have hnn := Real.log_nonneg hge1
      linarith
    · intro hle3
      have hlt1 : (a : ℝ) / 4 < 1 := by
        have : (a : ℝ) ≤ 3 := Nat.cast_le.mpr hle3
        linarith
      exact Real.log_neg hpos_div hlt1
  have hsyr_pos : 0 < syrHaarDrift a ↔ 5 ≤ a := by
    unfold syrHaarDrift
    constructor
    · intro hpos
      by_contra h4
      have hle4 : a ≤ 4 := by omega
      have hle1 : (a : ℝ) / 4 ≤ 1 := by
        have : (a : ℝ) ≤ 4 := Nat.cast_le.mpr hle4
        linarith
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · linarith [Real.log_neg (by positivity : (0 : ℝ) < (a : ℝ) / 4) hlt1]
      · rw [heq1, Real.log_one] at hpos; linarith
    · intro hge5
      have h1lt : 1 < (a : ℝ) / 4 := by
        have : (5 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hge5
        linarith
      exact Real.log_pos h1lt
  have hdiag_eq : diagCondDrift a = (1 / 3 : ℝ) * Real.log ((a : ℝ) ^ 3 / 16) := by
    unfold diagCondDrift
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [Real.log_div (by positivity) (by norm_num), h16, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hdiag_neg : diagCondDrift a < 0 ↔ a ≤ 2 := by
    have hthird_neg : (1 / 3 : ℝ) * Real.log ((a : ℝ) ^ 3 / 16) < 0 ↔
        Real.log ((a : ℝ) ^ 3 / 16) < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [hdiag_eq, hthird_neg]
    have hpos_div : (0 : ℝ) < (a : ℝ) ^ 3 / 16 := by positivity
    constructor
    · intro hneg
      by_contra h3
      have ha3 : 3 ≤ a := by omega
      have ha3_pow : (16 : ℝ) < (a : ℝ) ^ 3 := by
        have h1 : (27 : ℕ) ≤ a ^ 3 := by
          calc (27 : ℕ) = 3 ^ 3 := by norm_num
            _ ≤ a ^ 3 := Nat.pow_le_pow_left ha3 3
        have h1R : (27 : ℝ) ≤ (a : ℝ) ^ 3 := by exact_mod_cast h1
        linarith
      have hgt0 := Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 16)).mpr ha3_pow)
      linarith
    · intro hle2
      have hlt1 : (a : ℝ) ^ 3 / 16 < 1 := by
        have h1 : a ^ 3 ≤ 8 := by
          calc a ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hle2 3
            _ = 8 := by norm_num
        have h1R : (a : ℝ) ^ 3 ≤ 8 := by exact_mod_cast h1
        linarith
      exact Real.log_neg hpos_div hlt1
  have hdiag_pos : 0 < diagCondDrift a ↔ 3 ≤ a := by
    have hthird_pos : 0 < (1 / 3 : ℝ) * Real.log ((a : ℝ) ^ 3 / 16) ↔
        0 < Real.log ((a : ℝ) ^ 3 / 16) := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [hdiag_eq, hthird_pos]
    constructor
    · intro hpos
      by_contra h2
      have hle2 : a ≤ 2 := by omega
      have hneg := hdiag_neg.mpr hle2
      rw [hdiag_eq] at hneg
      linarith
    · intro ha3
      have ha3_pow : (16 : ℝ) < (a : ℝ) ^ 3 := by
        have h1 : (27 : ℕ) ≤ a ^ 3 := by
          calc (27 : ℕ) = 3 ^ 3 := by norm_num
            _ ≤ a ^ 3 := Nat.pow_le_pow_left ha3 3
        have h1R : (27 : ℝ) ≤ (a : ℝ) ^ 3 := by exact_mod_cast h1
        linarith
      exact Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 16)).mpr ha3_pow)
  refine ⟨hsyr_eq, ?_, ?_, hsyr_neg, hsyr_pos, hdiag_eq, hdiag_neg, hdiag_pos⟩
  · rw [← hsyr_neg, hsyr_eq]; constructor <;> intro h <;> linarith
  · rw [← hsyr_pos, hsyr_eq]; constructor <;> intro h <;> linarith

theorem parityHaarDrift_lt_zero_iff (a : ℕ) :
    parityHaarDrift a < 0 ↔ 0 < a ∧ a < 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold parityHaarDrift
    simp
  · have h := (drift_sign_dichotomies ha).2.1
    rw [h]
    constructor <;> intro h' <;> omega

theorem syrHaarDrift_lt_zero_iff (a : ℕ) :
    syrHaarDrift a < 0 ↔ 0 < a ∧ a < 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold syrHaarDrift
    simp
  · have h := (drift_sign_dichotomies ha).2.2.2.1
    rw [h]
    constructor <;> intro h' <;> omega

theorem diagCondDrift_lt_zero_iff {a : ℕ} (ha : 0 < a) :
    diagCondDrift a < 0 ↔ 0 < a ∧ a ^ 3 < 16 := by
  have h := (drift_sign_dichotomies ha).2.2.2.2.2.2.1
  constructor
  · intro hneg
    have hle2 := h.mp hneg
    have hpow : a ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hle2 3
    omega
  · rintro ⟨_, h16⟩
    apply h.mpr
    by_contra h3
    have ha3 : 3 ≤ a := by omega
    have hpow : 3 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha3 3
    omega

private theorem exp_le_one_div_one_sub_lt1 {t : ℝ} (ht : t < 1) :
    Real.exp t ≤ 1 / (1 - t) := by
  have hpos1 : 0 < 1 - t := sub_pos.mpr ht
  have hle : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg] at hle
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hle hexp_pos.le
    simpa [inv_mul_cancel₀ hexp_pos.ne'] using h1
  exact (le_div_iff₀ hpos1).mpr (by linarith)

private theorem exp_two_mul_le_sq {a u v : ℝ} (ha : 0 < Real.exp a)
    (h1 : Real.exp a ≤ u) (h2 : u * u ≤ v) :
    Real.exp (2 * a) ≤ v := by
  rw [show 2 * a = a + a by ring, Real.exp_add]
  exact le_trans (mul_le_mul h1 h1 ha.le (ha.le.trans h1)) h2

/-- **Certified `[EI1]` Stay-Drift Brackets (`-0.14384` vs `+0.11157`) & `diagCondDrift 3 > 0`**:
Certifies:
1. `-(144 : ℝ) / 1000 < parityHaarDrift 3 ∧ parityHaarDrift 3 < -(143 : ℝ) / 1000`,
2. `(111 : ℝ) / 1000 < parityHaarDrift 5 ∧ parityHaarDrift 5 < (112 : ℝ) / 1000`,
3. `0 < diagCondDrift 3` (equal-valuation expansion `27 > 16` vs compressed contraction `3 < 4`). -/
theorem parityHaarDrift_ei1_brackets :
    (-(144 : ℝ) / 1000 < parityHaarDrift 3 ∧ parityHaarDrift 3 < -(143 : ℝ) / 1000) ∧
    ((111 : ℝ) / 1000 < parityHaarDrift 5 ∧ parityHaarDrift 5 < (112 : ℝ) / 1000) ∧
    (0 < diagCondDrift 3) := by
  have exp_286_lt : Real.exp ((286 : ℝ) / 1000) < (4 : ℝ) / 3 := by
    have e0 : Real.exp (((286 : ℝ) / 1000) / 256) ≤ (128000 : ℝ) / 127857 := by
      have h := exp_le_one_div_one_sub_lt1 (by norm_num : ((286 : ℝ) / 1000) / 256 < 1)
      norm_num at h ⊢
      exact h
    have e1 := exp_two_mul_le_sq (Real.exp_pos _) e0 (by norm_num : ((128000 : ℝ) / 127857) * (128000 / 127857) ≤ 100223813 / 100000000)
    have e2 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e1) (by norm_num : ((100223813 : ℝ) / 100000000) * (100223813 / 100000000) ≤ 100448127 / 100000000)
    have e3 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e2) (by norm_num : ((100448127 : ℝ) / 100000000) * (100448127 / 100000000) ≤ 100898263 / 100000000)
    have e4 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e3) (by norm_num : ((100898263 : ℝ) / 100000000) * (100898263 / 100000000) ≤ 20360919 / 20000000)
    have e5 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e4) (by norm_num : ((20360919 : ℝ) / 20000000) * (20360919 / 20000000) ≤ 25910439 / 25000000)
    have e6 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e5) (by norm_num : ((25910439 : ℝ) / 25000000) * (25910439 / 25000000) ≤ 13427017 / 12500000)
    have e7 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e6) (by norm_num : ((13427017 : ℝ) / 12500000) * (13427017 / 12500000) ≤ 115382263 / 100000000)
    have e8 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e7) (by norm_num : ((115382263 : ℝ) / 100000000) * (115382263 / 100000000) ≤ 133130667 / 100000000)
    have h8' : Real.exp ((286 : ℝ) / 1000) ≤ 133130667 / 100000000 := by
      convert e8 using 2
      norm_num
    linarith
  have exp_288_gt : (4 : ℝ) / 3 < Real.exp ((288 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (288 : ℝ) / 1000) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, pow_one] at hsum
    norm_num at hsum ⊢
    linarith
  have hinv34 : Real.log ((3 : ℝ) / 4) = -Real.log ((4 : ℝ) / 3) := by
    rw [← Real.log_inv]; norm_num
  have hp3_lo : -(144 : ℝ) / 1000 < parityHaarDrift 3 := by
    unfold parityHaarDrift
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) exp_288_gt
    rw [Real.log_exp] at hlog
    norm_num
    rw [hinv34]
    linarith
  have hp3_hi : parityHaarDrift 3 < -(143 : ℝ) / 1000 := by
    unfold parityHaarDrift
    have hlog := Real.log_lt_log (Real.exp_pos _) exp_286_lt
    rw [Real.log_exp] at hlog
    norm_num
    rw [hinv34]
    linarith
  have exp_222_lt : Real.exp ((222 : ℝ) / 1000) < (5 : ℝ) / 4 := by
    have e0 : Real.exp (((222 : ℝ) / 1000) / 256) ≤ (128000 : ℝ) / 127889 := by
      have h := exp_le_one_div_one_sub_lt1 (by norm_num : ((222 : ℝ) / 1000) / 256 < 1)
      norm_num at h ⊢
      exact h
    have e1 := exp_two_mul_le_sq (Real.exp_pos _) e0 (by norm_num : ((128000 : ℝ) / 127889) * (128000 / 127889) ≤ 3130427 / 3125000)
    have e2 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e1) (by norm_num : ((3130427 : ℝ) / 3125000) * (3130427 / 3125000) ≤ 10034763 / 10000000)
    have e3 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e2) (by norm_num : ((10034763 : ℝ) / 10000000) * (10034763 / 10000000) ≤ 100696469 / 100000000)
    have e4 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e3) (by norm_num : ((100696469 : ℝ) / 100000000) * (100696469 / 100000000) ≤ 101397789 / 100000000)
    have e5 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e4) (by norm_num : ((101397789 : ℝ) / 100000000) * (101397789 / 100000000) ≤ 102815117 / 100000000)
    have e6 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e5) (by norm_num : ((102815117 : ℝ) / 100000000) * (102815117 / 100000000) ≤ 105709483 / 100000000)
    have e7 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e6) (by norm_num : ((105709483 : ℝ) / 100000000) * (105709483 / 100000000) ≤ 27936237 / 25000000)
    have e8 := exp_two_mul_le_sq (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e7) (by norm_num : ((27936237 : ℝ) / 25000000) * (27936237 / 25000000) ≤ 24973867 / 20000000)
    have h8' : Real.exp ((222 : ℝ) / 1000) ≤ 24973867 / 20000000 := by
      convert e8 using 2
      norm_num
    linarith
  have exp_224_gt : (5 : ℝ) / 4 < Real.exp ((224 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (224 : ℝ) / 1000) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, pow_one] at hsum
    norm_num at hsum ⊢
    linarith
  have hp5_lo : (111 : ℝ) / 1000 < parityHaarDrift 5 := by
    unfold parityHaarDrift
    have hlog := Real.log_lt_log (Real.exp_pos _) exp_222_lt
    rw [Real.log_exp] at hlog
    norm_num
    linarith
  have hp5_hi : parityHaarDrift 5 < (112 : ℝ) / 1000 := by
    unfold parityHaarDrift
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 4) exp_224_gt
    rw [Real.log_exp] at hlog
    norm_num
    linarith
  have hdiag3 : 0 < diagCondDrift 3 := ((drift_sign_dichotomies (by decide)).2.2.2.2.2.2.2).mpr (by decide)
  exact ⟨⟨hp3_lo, hp3_hi⟩, ⟨hp5_lo, hp5_hi⟩, hdiag3⟩

end HaarVsDiagonalDrift

/-!
## §3. Backward Syracuse `mod 3` Preimage Parity Lock, Dual `±1` Conjugacy, & `3^m`-Nilpotency (`[DL1] + [DM3] + [EG3]`)
-/

section BackwardSyracuseParityAndNilpotency

private theorem two_pow_int_mod_three_even {v : ℕ} (hv : Even v) : (2 : ℤ) ^ v % 3 = 1 := by
  rcases hv with ⟨t, rfl⟩
  rw [← two_mul, pow_mul]
  induction t with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private theorem two_pow_int_mod_three_odd {v : ℕ} (hv : Odd v) : (2 : ℤ) ^ v % 3 = 2 := by
  rcases hv with ⟨t, rfl⟩
  rw [pow_succ, Int.mul_emod, two_pow_int_mod_three_even ⟨t, by omega⟩]
  norm_num

/-- **No Backward Preimage Divisible by `3` (`3x ± 1`, `[DL1] + [EG3]`)**:
If `3 * x + s = 2^v * y` with `s ∈ {1, -1}` (in `ℤ`), then `¬ ((3 : ℤ) ∣ y)`.
Includes the `ℕ` specializations for `3 * x + 1 = 2^v * y` and `3 * x = 2^v * y + 1`. -/
theorem no_syracuse_preimage_three_dvd {x y s : ℤ} {v : ℕ} (hs : s = 1 ∨ s = -1)
    (heq : 3 * x + s = (2 : ℤ) ^ v * y) : ¬ ((3 : ℤ) ∣ y) := by
  intro ⟨q, hq⟩
  subst hq
  have hmul : (2 : ℤ) ^ v * (3 * q) = 3 * ((2 : ℤ) ^ v * q) := by ring
  rw [hmul] at heq
  rcases hs with rfl | rfl <;> omega

theorem no_syracuse_preimage_three_dvd_nat {x y v : ℕ}
    (h : 3 * x + 1 = 2 ^ v * y ∨ 3 * x = 2 ^ v * y + 1) : ¬ (3 ∣ y) := by
  rcases h with hplus | hminus
  · have hZ : (3 : ℤ) * (x : ℤ) + 1 = (2 : ℤ) ^ v * (y : ℤ) := by exact_mod_cast hplus
    intro hdvd
    exact no_syracuse_preimage_three_dvd (Or.inl rfl) hZ (by exact_mod_cast hdvd)
  · have hZ : (3 : ℤ) * (x : ℤ) + (-1) = (2 : ℤ) ^ v * (y : ℤ) := by
      have hcast : (3 : ℤ) * (x : ℤ) = (2 : ℤ) ^ v * (y : ℤ) + 1 := by exact_mod_cast hminus
      linarith
    intro hdvd
    exact no_syracuse_preimage_three_dvd (Or.inr rfl) hZ (by exact_mod_cast hdvd)

/-- **Exact `2`-Adic-to-`3`-Adic Backward Parity Lock for `3x + 1`**:
For ALL integers `x, y : ℤ` and `v : ℕ` satisfying `3 * x + 1 = 2^v * y`:
- `y ≡ 1 [ZMOD 3] ↔ Even v`,
- `y ≡ 2 [ZMOD 3] ↔ Odd v`,
- `¬ ((3 : ℤ) ∣ y)`, and `(y : ZMod 3) = 1 ↔ Even v`, `(y : ZMod 3) = 2 ↔ Odd v`. -/
theorem backward_syr_plus_mod3_parity_lock {x y : ℤ} {v : ℕ}
    (heq : 3 * x + 1 = (2 : ℤ) ^ v * y) :
    (y ≡ 1 [ZMOD 3] ↔ Even v) ∧
    (y ≡ 2 [ZMOD 3] ↔ Odd v) ∧
    ¬ ((3 : ℤ) ∣ y) := by
  have hnot3 := no_syracuse_preimage_three_dvd (Or.inl rfl) heq
  have hmod : ((2 : ℤ) ^ v * y) % 3 = 1 := by rw [← heq]; omega
  rw [Int.mul_emod] at hmod
  have hy_lt : y % 3 < 3 := Int.emod_lt_of_pos y (by norm_num)
  have hy_nn : 0 ≤ y % 3 := Int.emod_nonneg y (by norm_num)
  have h1 : y ≡ 1 [ZMOD 3] ↔ Even v := by
    rw [Int.ModEq]
    norm_num
    constructor
    · intro hy1
      by_contra hnot
      have hodd := Nat.not_even_iff_odd.mp hnot
      rw [two_pow_int_mod_three_odd hodd, hy1] at hmod
      norm_num at hmod
    · intro hev
      rw [two_pow_int_mod_three_even hev] at hmod
      omega
  have h2 : y ≡ 2 [ZMOD 3] ↔ Odd v := by
    rw [Int.ModEq]
    norm_num
    constructor
    · intro hy2
      by_contra hnot
      have hev := Nat.not_odd_iff_even.mp hnot
      rw [two_pow_int_mod_three_even hev, hy2] at hmod
      norm_num at hmod
    · intro hodd
      rw [two_pow_int_mod_three_odd hodd] at hmod
      omega
  exact ⟨h1, h2, hnot3⟩

/-- **Exact Dual Backward Parity Lock for `3x - 1`**:
For ALL integers `x, y : ℤ` and `v : ℕ` satisfying `3 * x - 1 = 2^v * y`:
- `y ≡ 2 [ZMOD 3] ↔ Even v` (`3x - 1` flips `1 ↔ 2` relative to `3x + 1`!),
- `y ≡ 1 [ZMOD 3] ↔ Odd v`,
- `¬ ((3 : ℤ) ∣ y)`, and exact conjugation `3 * x + 1 = 2^v * y ↔ 3 * (-x) - 1 = 2^v * (-y)`. -/
theorem backward_syr_minus_mod3_parity_lock {x y : ℤ} {v : ℕ}
    (heq : 3 * x - 1 = (2 : ℤ) ^ v * y) :
    (y ≡ 2 [ZMOD 3] ↔ Even v) ∧
    (y ≡ 1 [ZMOD 3] ↔ Odd v) ∧
    ¬ ((3 : ℤ) ∣ y) := by
  have heq_neg : 3 * (-x) + 1 = (2 : ℤ) ^ v * (-y) := by linarith
  rcases backward_syr_plus_mod3_parity_lock heq_neg with ⟨h1, h2, hnot3⟩
  have heq1 : y ≡ 2 [ZMOD 3] ↔ -y ≡ 1 [ZMOD 3] := by
    rw [Int.ModEq, Int.ModEq]
    norm_num
    omega
  have heq2 : y ≡ 1 [ZMOD 3] ↔ -y ≡ 2 [ZMOD 3] := by
    rw [Int.ModEq, Int.ModEq]
    norm_num
    omega
  refine ⟨heq1.trans h1, heq2.trans h2, fun hdvd => hnot3 (dvd_neg.mpr hdvd)⟩

/-- **Universal `x ↔ -x` Dual Syracuse Conjugacy (`3x + 1` vs `3x - 1`)** & Forward Syracuse Compatibility:
1. `3 * x + 1 = 2^v * y ↔ 3 * (-x) - 1 = 2^v * (-y)` (in `ℤ`),
2. Forward `syracuseStep n` matches `backward_syr_plus_mod3_parity_lock` directly on `(n, syracuseStep n, syracuseVal n)`. -/
theorem dual_syracuse_conjugation_and_forward_lock :
    (∀ (x y : ℤ) (v : ℕ), 3 * x + 1 = (2 : ℤ) ^ v * y ↔ 3 * (-x) - 1 = (2 : ℤ) ^ v * (-y)) ∧
    (∀ (n : ℕ),
      (syracuseStep n % 3 = 1 ↔ Even (syracuseVal n)) ∧
      (syracuseStep n % 3 = 2 ↔ Odd (syracuseVal n)) ∧
      ¬ (3 ∣ syracuseStep n)) := by
  constructor
  · intro x y v; constructor <;> intro h <;> linarith
  · intro n
    have hmul := syracuseVal_mul_syracuseStep n
    have hZ : (3 : ℤ) * (n : ℤ) + 1 = (2 : ℤ) ^ syracuseVal n * (syracuseStep n : ℤ) := by
      exact_mod_cast hmul.symm
    rcases backward_syr_plus_mod3_parity_lock hZ with ⟨h1, h2, hnot3⟩
    have hm1 : syracuseStep n % 3 = 1 ↔ (syracuseStep n : ℤ) ≡ 1 [ZMOD 3] := by
      rw [Int.ModEq]; norm_num; omega
    have hm2 : syracuseStep n % 3 = 2 ↔ (syracuseStep n : ℤ) ≡ 2 [ZMOD 3] := by
      rw [Int.ModEq]; norm_num; omega
    exact ⟨hm1.trans h1, hm2.trans h2, fun hd => hnot3 (by exact_mod_cast hd)⟩

/-- Exact nilpotency `(3 : ZMod (3^m))^m = 0` for all `m : ℕ` (`[DL1] + [EG3]`). -/
theorem three_pow_nilpotent_zmod (m : ℕ) : (3 : ZMod (3 ^ m)) ^ m = 0 := by
  have h : (3 : ZMod (3 ^ m)) ^ m = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
    push_cast; rfl
  rw [h, ZMod.natCast_self]

/-- **Universal `a^m`-Nilpotency (`[DL1] + [DM3] + [EG3]`)**:
For EVERY modulus `a : ℕ` and depth `m : ℕ`:
1. `(a : ZMod (a ^ m)) ^ m = 0` (`(3 : ZMod (3 ^ m)) ^ m = 0`),
2. For ANY `k ≥ m` and ANY integer shift `c` and inputs `x₁, x₂ : ℤ`,
   `((a ^ k * x₁ + c : ℤ) : ZMod (a ^ m)) = ((a ^ k * x₂ + c : ℤ) : ZMod (a ^ m))`
   — so every `k`-step backward preimage congruence modulo `a^m` decouples completely from `x`
   in `m` steps (`Rank-1 + Nilpotent(m)` backward collapse!). -/
theorem pow_nilpotent_and_backward_decoupling :
    (∀ a m : ℕ, (a : ZMod (a ^ m)) ^ m = 0) ∧
    (∀ m : ℕ, (3 : ZMod (3 ^ m)) ^ m = 0) ∧
    (∀ {a k m : ℕ}, m ≤ k → ∀ (x₁ x₂ c : ℤ),
      ((a ^ k * x₁ + c : ℤ) : ZMod (a ^ m)) = ((a ^ k * x₂ + c : ℤ) : ZMod (a ^ m))) ∧
    (∀ {k m : ℕ}, m ≤ k → ∀ (x₁ x₂ c : ℤ) {y₁ y₂ : ℤ} {V₁ V₂ : ℕ},
      (3 : ℤ) ^ k * x₁ + c = (2 : ℤ) ^ V₁ * y₁ →
      (3 : ℤ) ^ k * x₂ + c = (2 : ℤ) ^ V₂ * y₂ →
      (((2 : ℤ) ^ V₁ * y₁ : ℤ) : ZMod (3 ^ m)) = (((2 : ℤ) ^ V₂ * y₂ : ℤ) : ZMod (3 ^ m))) := by
  have hnil : ∀ a m : ℕ, (a : ZMod (a ^ m)) ^ m = 0 := by
    intro a m
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnil3 : ∀ m : ℕ, (3 : ZMod (3 ^ m)) ^ m = 0 := fun m => hnil 3 m
  have hdec : ∀ {a k m : ℕ}, m ≤ k → ∀ (x₁ x₂ c : ℤ),
      ((a ^ k * x₁ + c : ℤ) : ZMod (a ^ m)) = ((a ^ k * x₂ + c : ℤ) : ZMod (a ^ m)) := by
    intro a k m hmk x₁ x₂ c
    have hk_eq : k = m + (k - m) := by omega
    have hak : ((a : ZMod (a ^ m)) ^ k) = 0 := by
      rw [hk_eq, pow_add, hnil a m, zero_mul]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hak, zero_mul, zero_add]
  refine ⟨hnil, hnil3, @hdec, ?_⟩
  intro k m hmk x₁ x₂ c y₁ y₂ V₁ V₂ hy₁ hy₂
  rw [← hy₁, ← hy₂]
  exact hdec hmk x₁ x₂ c

end BackwardSyracuseParityAndNilpotency

/-!
## §4. Master Capstone Theorem
-/

section MasterCapstone

/-- **Master Capstone Theorem (`two_point_valuation_coupling_drift_and_dual_syracuse_master`)**:
Unifies all three structural pillars:
1. Exact `r`-step valuation coupling `2^V * (y_r - x_r) = a^r * (y_0 - x_0)` (`|y_r - x_r| < |y_0 - x_0| ↔ a^r < 2^V`,
   `2^V ∣ y_0 - x_0`) and complete **3-way `2`-adic ultrametric gap trichotomy** (`v_2(y - x) > v`, `= v`, `< v`).
2. Finite-level `2^{-v}` & `3 · 4^{-v}` expectation identities, sharp sign separation
   (`parityHaarDrift a < 0 ↔ a ≤ 3` vs `diagCondDrift a < 0 ↔ a ≤ 2`, with `diagCondDrift 3 > 0`),
   and `[EI1]` brackets `-0.144 < parityHaarDrift 3 < -0.143` & `+0.111 < parityHaarDrift 5 < +0.112`.
3. Backward Syracuse non-divisibility by `3` (`3x ± 1`), exact `mod 3` parity locks
   (`y ≡ 1 [ZMOD 3] ↔ Even v` for `3x+1`, swapped `y ≡ 2 [ZMOD 3] ↔ Even v` for `3x-1`),
   `3x + 1 ↔ 3(-x) - 1` dual conjugacy, and universal `(3 : ZMod (3^m))^m = 0` nilpotent decoupling. -/
theorem two_point_valuation_coupling_drift_and_dual_syracuse_master :
    -- (1) r-step valuation coupling, contraction iff a^r < 2^V, 2^V ∣ (y₀ - x₀), & 3-way gap trichotomy
    ((∀ {a s : ℤ}, 0 < a → ∀ {vs : List ℕ} {x₀ x_r y₀ y_r : ℤ}, y₀ ≠ x₀ →
        SyrStepSeq a s vs x₀ x_r → SyrStepSeq a s vs y₀ y_r →
        (2 : ℤ) ^ vs.sum * (y_r - x_r) = a ^ vs.length * (y₀ - x₀) ∧
        (|y_r - x_r| < |y₀ - x₀| ↔ a ^ vs.length < (2 : ℤ) ^ vs.sum)) ∧
      (∀ {a s : ℤ}, a % 2 = 1 → ∀ {vs : List ℕ} {x₀ x_r y₀ y_r : ℤ},
        SyrStepSeq a s vs x₀ x_r → SyrStepSeq a s vs y₀ y_r → (2 : ℤ) ^ vs.sum ∣ (y₀ - x₀)) ∧
      (∀ {a s x y u : ℤ} {v : ℕ}, a % 2 = 1 → u % 2 = 1 → a * x + s = (2 : ℤ) ^ v * u →
        (∀ {k : ℕ} {w : ℤ}, v < k → w % 2 = 1 → y - x = (2 : ℤ) ^ k * w →
          ∃ u' : ℤ, u' % 2 = 1 ∧ a * y + s = (2 : ℤ) ^ v * u' ∧ u' - u = (2 : ℤ) ^ (k - v) * (a * w)) ∧
        (∀ {w : ℤ}, w % 2 = 1 → y - x = (2 : ℤ) ^ v * w → (2 : ℤ) ^ (v + 1) ∣ a * y + s) ∧
        (∀ {k : ℕ} {w : ℤ}, k < v → w % 2 = 1 → y - x = (2 : ℤ) ^ k * w →
          (2 : ℤ) ^ k ∣ a * y + s ∧ ¬ ((2 : ℤ) ^ (k + 1) ∣ a * y + s)))) ∧
    -- (2) Finite valuation expectations, parityHaarDrift vs diagCondDrift dichotomy & [EI1] brackets
    ((∀ N : ℕ,
        ∑ v ∈ Finset.range N, (3 : ℝ) * ((v + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (v + 1) =
          (4 / 3 : ℝ) - ((3 * N + 4 : ℕ) : ℝ) / (3 * (4 : ℝ) ^ N)) ∧
      (∀ {a : ℕ}, 1 ≤ a →
        (parityHaarDrift a < 0 ↔ a ≤ 3) ∧
        (diagCondDrift a < 0 ↔ a ≤ 2) ∧
        (0 < diagCondDrift a ↔ 3 ≤ a)) ∧
      (-(144 : ℝ) / 1000 < parityHaarDrift 3 ∧ parityHaarDrift 3 < -(143 : ℝ) / 1000 ∧
        (111 : ℝ) / 1000 < parityHaarDrift 5 ∧ parityHaarDrift 5 < (112 : ℝ) / 1000 ∧
        0 < diagCondDrift 3)) ∧
    -- (3) Backward 3x ± 1 non-divisibility, mod 3 parity lock, dual conjugacy & 3^m nilpotency
    ((∀ {x y : ℤ} {v : ℕ}, 3 * x + 1 = (2 : ℤ) ^ v * y →
        (y ≡ 1 [ZMOD 3] ↔ Even v) ∧ (y ≡ 2 [ZMOD 3] ↔ Odd v) ∧ ¬ ((3 : ℤ) ∣ y)) ∧
      (∀ {x y : ℤ} {v : ℕ}, 3 * x - 1 = (2 : ℤ) ^ v * y →
        (y ≡ 2 [ZMOD 3] ↔ Even v) ∧ (y ≡ 1 [ZMOD 3] ↔ Odd v) ∧ ¬ ((3 : ℤ) ∣ y)) ∧
      (∀ m : ℕ, (3 : ZMod (3 ^ m)) ^ m = 0) ∧
      (∀ {k m : ℕ}, m ≤ k → ∀ (x₁ x₂ c : ℤ) {y₁ y₂ : ℤ} {V₁ V₂ : ℕ},
        (3 : ℤ) ^ k * x₁ + c = (2 : ℤ) ^ V₁ * y₁ →
        (3 : ℤ) ^ k * x₂ + c = (2 : ℤ) ^ V₂ * y₂ →
        (((2 : ℤ) ^ V₁ * y₁ : ℤ) : ZMod (3 ^ m)) = (((2 : ℤ) ^ V₂ * y₂ : ℤ) : ZMod (3 ^ m)))) := by
  rcases parityHaarDrift_ei1_brackets with ⟨⟨h3l, h3h⟩, ⟨h5l, h5h⟩, hd3⟩
  rcases pow_nilpotent_and_backward_decoupling with ⟨_, hnil3, _, hdec3⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, h3l, h3h, h5l, h5h, hd3⟩,
      ⟨fun h => backward_syr_plus_mod3_parity_lock h,
        fun h => backward_syr_minus_mod3_parity_lock h, hnil3, hdec3⟩⟩
  · intro a s ha vs x₀ x_r y₀ y_r hne hx hy
    exact ⟨syrStepSeq_gap_eq hx hy, (syrStepSeq_abs_gap_contraction_iff ha hne hx hy).2.1⟩
  · intro a s ha vs x₀ x_r y₀ y_r hx hy
    exact syrStepSeq_pow_two_dvd ha hx hy
  · intro a s x y u v ha hu hx
    rcases two_adic_gap_trichotomy ha hu hx with ⟨_, hdrop, hgate, hrev⟩
    refine ⟨?_, @hgate, ?_⟩
    · intro k w hvk hw hkw
      rcases hdrop hvk hw hkw with ⟨u', hu', hstep, hdiff, _⟩
      exact ⟨u', hu', hstep, hdiff⟩
    · intro k w hkv hw hkw
      rcases hrev hkv hw hkw with ⟨u', _, _, hd1, hd2⟩
      exact ⟨hd1, hd2⟩
  · intro N
    exact (finite_haar_and_diag_valuation_sums N).2.2.2
  · intro a ha
    rcases drift_sign_dichotomies ha with ⟨_, hp, _, _, _, _, hdn, hdp⟩
    exact ⟨hp, hdn, hdp⟩

end MasterCapstone

end TwoPointValuationCouplingDriftAndDualSyracuseDuality

end
