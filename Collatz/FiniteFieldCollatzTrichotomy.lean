module

public import Collatz.MatthewsWattsMaps
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete `𝔽_p[X]` Finite-Field Polynomial Collatz Trichotomy

Self-contained Lean 4 formalization on strictly standard foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§1 — Unified `X`-Adic Polynomial Collatz Dynamics & Universal `X`-Adic Bijection**:
   - Compressed polynomial Collatz map `ffCollatzStep m f` over `Polynomial (ZMod p)` for any
     prime `p` and multiplier `m` with `m.coeff 0 ≠ 0`.
   - Exact degree-step laws (`-1` when `f.coeff 0 = 0`, `+(m.natDegree - 1)` when `f.coeff 0 ≠ 0`),
     exact `X^k`-shift transport `ffCollatzIter_add_X_pow_mul`, and the **Universal `X`-Adic
     Trajectory Bijection** `ffCollatzPerm m hm0 k : Equiv.Perm (Fin k → ZMod p)`.
2. **§2 — Subcritical `r = 1` (`m = X + 1`): Unified Lucas-Theorem Cycle Gap Law & Exact
   `p = 2` vs `p ≥ 3` Cycle Dichotomy**:
   - Universal degree non-increase (`deg(T f) ≤ deg f`) and eventual periodicity over every `𝔽_p[X]`.
   - Exact Pascal-shift operator `pascalShift f = f + f.divX` and binomial coefficient formula
     `((pascalShift^[k] f).coeff n) = ∑_{j ≤ k} C(k, j) * f.coeff (n + j)`.
   - **Unified Lucas-Theorem Cycle Gap Law (`polyCollatz_lucas_cycle_gap`)**: for EVERY prime `p`,
     EVERY `e : ℕ`, and EVERY degree `d` with `p^e ≤ d < 2 * p^e`, ZERO periodic cycles of degree
     `d` exist in `𝔽_p[X]`.
   - **Exact `p = 2` vs `p ≥ 3` Dichotomy**: global convergence to `1` over `𝔽_2[X]` in 4 lines
     (`ffCollatz_F2_global_convergence`), vs existence of an explicit degree-`2` minimal-period-`p`
     cycle `X^2 + C c` over EVERY odd prime `p ≥ 3` (`ffCollatz_odd_prime_deg2_cycle`), plus
     concrete certifications over `𝔽_3[X]` (`d ∈ {1,3,4,5}` gap, `X^2 + 1` len-`3`, `X^6 + 1` len-`9`)
     and `𝔽_5[X]` (`d ∈ {1,5,6,7,8,9}` gap, `X^2 + 1` len-`5`).
3. **§3 — Exact Critical Zero-Drift `r = 2, p = 2` on `𝔽_2[X]` (`m = X^2 + X + 1` & `m = X^2 + 1`)**:
   - Exact symmetric Binomial degree-change distribution (`card = 2^(d - k) * Nat.choose k s`) and
     exact zero mean drift `0` — directly contrasting `mw_no_coprime_critical` over `ℤ`.
   - Concrete minimal-period cycle certifications: `1` (len `4`) & `X^2 + 1` (len `8`) for
     `X^2 + X + 1`; `1` (len `2`) & `X^2 + X + 1` (len `4`) for `X^2 + 1`.
4. **§4 — Expansive `r = 2, p ≥ 3` (`𝔽_p[X]`, Drift `(p - 2)/p > 0`) & Power-Saving Degree Escape**:
   - Exact Binomial degree-change count `(p - 1) * p^(d - k) * Nat.choose k s * (p - 1)^s` for
     every odd prime `p ≥ 3` and every degree-`2` multiplier `m` with `m.coeff 0 ≠ 0`.
   - **Unconditional Power-Saving Expansive Escape (`polyCollatz_expansive_escape_power_saving`)**:
     for every `0 < c < (p - 2 : ℝ) / p`, elementary KL-Chernoff bound `≤ (p : ℝ)^(-δ * k)` for
     all `k` and `d ≥ k`, bundled in `finite_field_collatz_trichotomy_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open Polynomial

/-!
## §1. Unified `X`-Adic Polynomial Collatz Dynamics & Universal `X`-Adic Bijection
-/

section XAdicPolynomialCollatz

/-- Compressed polynomial Collatz map over `𝔽_p[X]` for multiplier `m : Polynomial (ZMod p)`:
divides by `X` if `f.coeff 0 = 0`, else returns `(m * f - C (m.coeff 0 * f.coeff 0)).divX`. -/
noncomputable def ffCollatzStep {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  if f.coeff 0 = 0 then f.divX
  else (m * f - Polynomial.C (m.coeff 0 * f.coeff 0)).divX

/-- `k`-th iterate of `ffCollatzStep m`. -/
noncomputable def ffCollatzIter {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  (ffCollatzStep m)^[k] f

/-- Number of nonzero-constant-term (`"odd"`) steps among the first `k` iterates of `ffCollatzStep m`. -/
noncomputable def ffCollatzOddCount {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) : ℕ :=
  ((Finset.range k).filter (fun j => (ffCollatzIter m j f).coeff 0 ≠ 0)).card

/-- Length-`k` constant-term trajectory code `j ↦ (ffCollatzIter m j f).coeff 0`. -/
noncomputable def ffCollatzCode {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) : Fin k → ZMod p :=
  fun j => (ffCollatzIter m j.val f).coeff 0

/-- Polynomial `∑_{j < k} C (v j) * X^j` of degree `< k` with coefficient vector `v : Fin k → ZMod p`. -/
noncomputable def ffPolyOfVec {p : ℕ} [Fact p.Prime] (k : ℕ) (v : Fin k → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ j : Fin k, Polynomial.C (v j) * Polynomial.X ^ j.val

theorem ffPolyOfVec_coeff {p : ℕ} [Fact p.Prime] (k : ℕ) (v : Fin k → ZMod p) (n : ℕ) :
    (ffPolyOfVec k v).coeff n = if h : n < k then v ⟨n, h⟩ else 0 := by
  unfold ffPolyOfVec
  rw [← Polynomial.lcoeff_apply, map_sum]
  by_cases hn : n < k
  · simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hne
      have hval : j.val ≠ n := fun h => hne (Fin.ext h)
      simp [Polynomial.lcoeff_apply, Ne.symm hval]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hn, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hval : n ≠ j.val := by have := j.isLt; omega
    simp [Polynomial.lcoeff_apply, hval]

theorem ffCollatzStep_zero {p : ℕ} [Fact p.Prime] (m : Polynomial (ZMod p)) :
    ffCollatzStep m 0 = 0 := by
  simp [ffCollatzStep]

theorem ffCollatzStep_of_coeff_zero_eq {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) (hf0 : f.coeff 0 = 0) :
    ffCollatzStep m f = f.divX := by
  unfold ffCollatzStep
  simp only [hf0, ↓reduceIte]

theorem ffCollatzStep_of_coeff_zero_ne {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) (hf0 : f.coeff 0 ≠ 0) :
    ffCollatzStep m f = (m * f - Polynomial.C (m.coeff 0 * f.coeff 0)).divX := by
  unfold ffCollatzStep
  simp only [hf0, ↓reduceIte]

theorem ffCollatzIter_zero {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) : ffCollatzIter m 0 f = f := rfl

theorem ffCollatzIter_succ {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) :
    ffCollatzIter m (k + 1) f = ffCollatzStep m (ffCollatzIter m k f) := by
  simp [ffCollatzIter, Function.iterate_succ_apply']

theorem ffCollatzIter_succ' {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) :
    ffCollatzIter m (k + 1) f = ffCollatzIter m k (ffCollatzStep m f) := by
  simp [ffCollatzIter, Function.iterate_succ_apply]

theorem ffCollatzIter_add {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (a b : ℕ) (f : Polynomial (ZMod p)) :
    ffCollatzIter m (a + b) f = ffCollatzIter m a (ffCollatzIter m b f) := by
  simp [ffCollatzIter, Function.iterate_add_apply]

theorem ffCollatzOddCount_zero {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) : ffCollatzOddCount m 0 f = 0 := by
  simp [ffCollatzOddCount]

theorem ffCollatzOddCount_succ {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) :
    ffCollatzOddCount m (k + 1) f =
      ffCollatzOddCount m k f + (if (ffCollatzIter m k f).coeff 0 ≠ 0 then 1 else 0) := by
  unfold ffCollatzOddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter]
  · simp

theorem ffCollatzOddCount_succ' {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f : Polynomial (ZMod p)) :
    ffCollatzOddCount m (k + 1) f =
      (if f.coeff 0 ≠ 0 then 1 else 0) + ffCollatzOddCount m k (ffCollatzStep m f) := by
  induction k with
  | zero =>
    rw [ffCollatzOddCount_succ, ffCollatzOddCount_zero, ffCollatzOddCount_zero, ffCollatzIter_zero]
    omega
  | succ k ih =>
    rw [ffCollatzOddCount_succ, ih, ffCollatzOddCount_succ, ffCollatzIter_succ']
    omega

private lemma X_mul_divX_of_coeff_zero {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg0 : g.coeff 0 = 0) :
    Polynomial.X * g.divX = g := by
  ext n
  cases n with
  | zero => simp [hg0]
  | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]

private lemma divX_add_X_mul {p : ℕ} [Fact p.Prime]
    (f g : Polynomial (ZMod p)) :
    (f + Polynomial.X * g).divX = f.divX + g := by
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- Exact `X`-multiplication identity on the even branch (`f.coeff 0 = 0`). -/
theorem ffCollatzStep_even_ne_zero_and_deg {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) (hf : f ≠ 0) (hf0 : f.coeff 0 = 0) :
    ffCollatzStep m f ≠ 0 ∧ 1 ≤ f.natDegree ∧
      (ffCollatzStep m f).natDegree = f.natDegree - 1 := by
  rw [ffCollatzStep_of_coeff_zero_eq m f hf0]
  have hmul : Polynomial.X * f.divX = f := X_mul_divX_of_coeff_zero hf0
  have hdiv_ne : f.divX ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hf hmul.symm
  have hdeg_pos : 1 ≤ f.natDegree := by
    by_contra hlt
    have hd0 : f.natDegree = 0 := by omega
    have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hf0, map_zero] at hC
    exact hf hC
  exact ⟨hdiv_ne, hdeg_pos, Polynomial.natDegree_divX_eq_natDegree_tsub_one⟩

/-- Exact degree-step law on the odd branch (`f.coeff 0 ≠ 0`): for any multiplier `m` with
`m.natDegree ≥ 1`, `ffCollatzStep m f ≠ 0` and
`(ffCollatzStep m f).natDegree = f.natDegree + m.natDegree - 1`. -/
theorem ffCollatzStep_odd_ne_zero_and_deg {p : ℕ} [Fact p.Prime]
    (m f : Polynomial (ZMod p)) (hmdeg : 1 ≤ m.natDegree) (hf0 : f.coeff 0 ≠ 0) :
    ffCollatzStep m f ≠ 0 ∧
      (ffCollatzStep m f).natDegree = f.natDegree + m.natDegree - 1 := by
  rw [ffCollatzStep_of_coeff_zero_ne m f hf0]
  have hf_ne : f ≠ 0 := fun h => hf0 (by simp [h])
  have hm_ne : m ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmdeg; omega
  have hmf_ne : m * f ≠ 0 := mul_ne_zero hm_ne hf_ne
  have hmf_deg : (m * f).natDegree = m.natDegree + f.natDegree :=
    Polynomial.natDegree_mul hm_ne hf_ne
  set q := m * f - Polynomial.C (m.coeff 0 * f.coeff 0)
  have hq0 : q.coeff 0 = 0 := by
    simp [q, Polynomial.mul_coeff_zero]
  have hq_deg : q.natDegree = m.natDegree + f.natDegree := by
    have hlt : (Polynomial.C (m.coeff 0 * f.coeff 0)).natDegree < (m * f).natDegree := by
      rw [Polynomial.natDegree_C, hmf_deg]
      omega
    have hsub := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    simpa [q, hmf_deg] using hsub
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    omega
  have hmul : Polynomial.X * q.divX = q := X_mul_divX_of_coeff_zero hq0
  have hdiv_ne : q.divX ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hq_ne hmul.symm
  refine ⟨hdiv_ne, ?_⟩
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hq_deg]
  omega

/-- Every nonzero polynomial stays nonzero under `ffCollatzIter m k` (when `m.natDegree ≥ 1`). -/
theorem ffCollatzIter_ne_zero {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hmdeg : 1 ≤ m.natDegree) (k : ℕ)
    (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    ffCollatzIter m k f ≠ 0 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [ffCollatzIter_succ]
    by_cases h0 : (ffCollatzIter m k f).coeff 0 = 0
    · exact (ffCollatzStep_even_ne_zero_and_deg m _ ih h0).1
    · exact (ffCollatzStep_odd_ne_zero_and_deg m _ hmdeg h0).1

/-- Exact 1-step `X`-shift transport identity. -/
theorem ffCollatzStep_add_X_mul {p : ℕ} [Fact p.Prime]
    (m f g : Polynomial (ZMod p)) :
    ffCollatzStep m (f + Polynomial.X * g) =
      ffCollatzStep m f + (if f.coeff 0 = 0 then g else m * g) := by
  have hcoeff : (f + Polynomial.X * g).coeff 0 = f.coeff 0 := by
    simp
  by_cases h0 : f.coeff 0 = 0
  · rw [ffCollatzStep_of_coeff_zero_eq m _ (by rw [hcoeff, h0]),
        ffCollatzStep_of_coeff_zero_eq m f h0]
    simp only [h0, ↓reduceIte]
    exact divX_add_X_mul f g
  · rw [ffCollatzStep_of_coeff_zero_ne m _ (by rw [hcoeff]; exact h0),
        ffCollatzStep_of_coeff_zero_ne m f h0]
    simp only [h0, ↓reduceIte]
    have halg : m * (f + Polynomial.X * g) - Polynomial.C (m.coeff 0 * (f + Polynomial.X * g).coeff 0) =
        (m * f - Polynomial.C (m.coeff 0 * f.coeff 0)) + Polynomial.X * (m * g) := by
      rw [hcoeff]
      ring
    rw [halg]
    exact divX_add_X_mul _ _

/-- Exact `k`-step `X^k`-shift transport identity: shifting `f` by `X^k * g` shifts the `k`-th
iterate by `m ^ (ffCollatzOddCount m k f) * g`. -/
theorem ffCollatzIter_add_X_pow_mul {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f g : Polynomial (ZMod p)) :
    ffCollatzIter m k (f + Polynomial.X ^ k * g) =
      ffCollatzIter m k f + m ^ (ffCollatzOddCount m k f) * g := by
  induction k generalizing f g with
  | zero => simp [ffCollatzIter_zero, ffCollatzOddCount_zero]
  | succ k ih =>
    rw [ffCollatzIter_succ', ffCollatzIter_succ']
    have hsplit : f + Polynomial.X ^ (k + 1) * g = f + Polynomial.X * (Polynomial.X ^ k * g) := by
      rw [pow_succ']
      ring
    rw [hsplit, ffCollatzStep_add_X_mul]
    by_cases h0 : f.coeff 0 = 0
    · simp only [h0, ↓reduceIte]
      rw [ih (ffCollatzStep m f) g, ffCollatzOddCount_succ']
      simp [h0]
    · simp only [h0, ↓reduceIte]
      have hre : ffCollatzStep m f + m * (Polynomial.X ^ k * g) =
          ffCollatzStep m f + Polynomial.X ^ k * (m * g) := by ring
      rw [hre, ih (ffCollatzStep m f) (m * g), ffCollatzOddCount_succ']
      simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, pow_add, pow_one]
      ring

/-- `X`-adic invariance: adding any multiple of `X^k` leaves the length-`k` constant-term
trajectory code `ffCollatzCode m k` completely unchanged. -/
theorem ffCollatzCode_add_X_pow_mul {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (k : ℕ) (f g : Polynomial (ZMod p)) :
    ffCollatzCode m k (f + Polynomial.X ^ k * g) = ffCollatzCode m k f := by
  funext j
  unfold ffCollatzCode
  have hjk : j.val < k := j.isLt
  have hpow : Polynomial.X ^ k * g =
      Polynomial.X ^ j.val * (Polynomial.X ^ (k - j.val) * g) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
  rw [hpow, ffCollatzIter_add_X_pow_mul]
  have hkj : 1 ≤ k - j.val := by omega
  have hX_zero : (m ^ ffCollatzOddCount m j.val f * (Polynomial.X ^ (k - j.val) * g)).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow]
    have : 0 ≠ k - j.val := by omega
    simp [this]
  rw [Polynomial.coeff_add, hX_zero, add_zero]

private lemma X_pow_dvd_of_X_pow_dvd_mul {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) :
    ∀ k : ℕ, ∀ h : Polynomial (ZMod p), Polynomial.X ^ k ∣ m * h → Polynomial.X ^ k ∣ h := by
  intro k
  induction k with
  | zero => intro h _; simp
  | succ k ih =>
    intro h hdvd
    have hX : Polynomial.X ∣ m * h := dvd_trans (dvd_pow_self Polynomial.X (by omega)) hdvd
    have hm_h0 : (m * h).coeff 0 = 0 := by
      obtain ⟨q, hq⟩ := hX
      rw [hq, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.mul_coeff_zero] at hm_h0
    have hh0 : h.coeff 0 = 0 := (mul_eq_zero.mp hm_h0).resolve_left hm0
    have hh_eq : Polynomial.X * h.divX = h := X_mul_divX_of_coeff_zero hh0
    obtain ⟨q, hq⟩ := hdvd
    have hmul : Polynomial.X * (m * h.divX) = Polynomial.X * (Polynomial.X ^ k * q) := by
      calc Polynomial.X * (m * h.divX) = m * (Polynomial.X * h.divX) := by ring
        _ = m * h := by rw [hh_eq]
        _ = Polynomial.X ^ (k + 1) * q := hq
        _ = Polynomial.X * (Polynomial.X ^ k * q) := by rw [pow_succ']; ring
    have hcancel : m * h.divX = Polynomial.X ^ k * q :=
      mul_left_cancel₀ Polynomial.X_ne_zero hmul
    obtain ⟨r, hr⟩ := ih h.divX ⟨q, hcancel⟩
    refine ⟨r, ?_⟩
    rw [← hh_eq, hr, pow_succ', mul_assoc]

/-- `X`-adic injectivity: two polynomials sharing the same length-`k` trajectory code
`ffCollatzCode m k` satisfy `X ^ k ∣ (f - g)` (whenever `m.coeff 0 ≠ 0`). -/
theorem ffCollatzCode_eq_imp_X_pow_dvd {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ) :
    ∀ f g : Polynomial (ZMod p),
      ffCollatzCode m k f = ffCollatzCode m k g → Polynomial.X ^ k ∣ (f - g) := by
  induction k with
  | zero => intro f g _; simp
  | succ k ih =>
    intro f g hcode
    have h0 : f.coeff 0 = g.coeff 0 := by
      have := congrFun hcode 0
      simpa [ffCollatzCode, ffCollatzIter_zero] using this
    have hsub0 : (f - g).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, h0, sub_self]
    set h := (f - g).divX
    have hf_eq : f = g + Polynomial.X * h := by
      have := X_mul_divX_of_coeff_zero hsub0
      linear_combination -this
    have hstep_code : ffCollatzCode m k (ffCollatzStep m f) =
        ffCollatzCode m k (ffCollatzStep m g) := by
      funext j
      have := congrFun hcode j.succ
      simpa [ffCollatzCode, ffCollatzIter_succ'] using this
    have hdvd_step : Polynomial.X ^ k ∣ (ffCollatzStep m f - ffCollatzStep m g) :=
      ih (ffCollatzStep m f) (ffCollatzStep m g) hstep_code
    rw [hf_eq, ffCollatzStep_add_X_mul, add_sub_cancel_left] at hdvd_step
    have hdvd_h : Polynomial.X ^ k ∣ h := by
      by_cases hg0 : g.coeff 0 = 0
      · simpa [hg0] using hdvd_step
      · simp only [hg0, ↓reduceIte] at hdvd_step
        exact X_pow_dvd_of_X_pow_dvd_mul m hm0 k h hdvd_step
    obtain ⟨r, hr⟩ := hdvd_h
    refine ⟨r, ?_⟩
    calc f - g = Polynomial.X * h := by linear_combination hf_eq
      _ = Polynomial.X * (Polynomial.X ^ k * r) := by rw [hr]
      _ = Polynomial.X ^ (k + 1) * r := by rw [pow_succ']; ring

/-- **Universal `X`-Adic Trajectory Bijection**: for EVERY prime `p`, EVERY multiplier
`m : Polynomial (ZMod p)` with `m.coeff 0 ≠ 0`, and EVERY `k : ℕ`, the finite-level trajectory
map `v ↦ ffCollatzCode m k (ffPolyOfVec k v)` is a permutation of `Fin k → ZMod p`. -/
noncomputable def ffCollatzPerm {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ) :
    Equiv.Perm (Fin k → ZMod p) :=
  Equiv.ofBijective (fun v : Fin k → ZMod p => ffCollatzCode m k (ffPolyOfVec k v))
    (Finite.injective_iff_bijective.mp fun v w h => by
      obtain ⟨r, hr⟩ := ffCollatzCode_eq_imp_X_pow_dvd m hm0 k (ffPolyOfVec k v) (ffPolyOfVec k w) h
      funext j
      have hcoeff := congrArg (fun q : Polynomial (ZMod p) => q.coeff j.val) hr
      rw [Polynomial.coeff_sub, ffPolyOfVec_coeff, ffPolyOfVec_coeff,
        Polynomial.coeff_X_pow_mul'] at hcoeff
      have hlt : j.val < k := j.isLt
      have hnotge : ¬ (k ≤ j.val) := by omega
      simp only [hlt, ↓reduceDIte, hnotge, ↓reduceIte] at hcoeff
      exact sub_eq_zero.mp hcoeff)

theorem ffCollatzPerm_apply {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ) (v : Fin k → ZMod p) :
    ffCollatzPerm m hm0 k v = ffCollatzCode m k (ffPolyOfVec k v) := rfl

theorem ffCollatzPerm_bijective {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ) :
    Function.Bijective (ffCollatzPerm m hm0 k) :=
  (ffCollatzPerm m hm0 k).bijective

end XAdicPolynomialCollatz

/-!
## §2. Subcritical `r = 1` (`m = X + 1`): Unified Lucas-Theorem Cycle Gap Law & Exact `p = 2` vs `p ≥ 3` Dichotomy
-/

section SubcriticalLucasGapAndDichotomy

private lemma X_add_one_coeff_zero {p : ℕ} [Fact p.Prime] :
    ((Polynomial.X + 1 : Polynomial (ZMod p))).coeff 0 = 1 := by
  simp

private lemma X_add_one_natDegree {p : ℕ} [Fact p.Prime] :
    ((Polynomial.X + 1 : Polynomial (ZMod p))).natDegree = 1 :=
  Polynomial.natDegree_X_add_C 1

/-- Universal degree non-increase for `m = X + 1`: `(ffCollatzStep (X + 1) f).natDegree ≤ f.natDegree`. -/
theorem ffCollatzStep_X_add_one_natDegree_le {p : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) :
    (ffCollatzStep (Polynomial.X + 1) f).natDegree ≤ f.natDegree := by
  by_cases hf : f = 0
  · rw [hf, ffCollatzStep_zero]
  · by_cases h0 : f.coeff 0 = 0
    · have h := (ffCollatzStep_even_ne_zero_and_deg (Polynomial.X + 1) f hf h0).2.2
      omega
    · have hdeg : (Polynomial.X + 1 : Polynomial (ZMod p)).natDegree = 1 := X_add_one_natDegree
      have h := (ffCollatzStep_odd_ne_zero_and_deg (Polynomial.X + 1) f (by omega) h0).2
      omega

theorem ffCollatzIter_X_add_one_natDegree_le {p : ℕ} [Fact p.Prime]
    (k : ℕ) (f : Polynomial (ZMod p)) :
    (ffCollatzIter (Polynomial.X + 1) k f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [ffCollatzIter_succ]
    exact le_trans (ffCollatzStep_X_add_one_natDegree_le _) ih

/-- Every orbit under `m = X + 1` over ANY finite field `𝔽_p[X]` is eventually periodic
(zero divergent orbits). -/
theorem ffCollatz_X_add_one_eventually_periodic {p : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) :
    ∃ N₀ L : ℕ, 1 ≤ L ∧ ∀ n ≥ N₀,
      ffCollatzIter (Polynomial.X + 1) (n + L) f = ffCollatzIter (Polynomial.X + 1) n f := by
  let d := f.natDegree
  let toVec : ℕ → (Fin (d + 1) → ZMod p) :=
    fun n j => (ffCollatzIter (Polynomial.X + 1) n f).coeff j.val
  obtain ⟨n₁, n₂, hne, hveq⟩ := Finite.exists_ne_map_eq_of_infinite toVec
  have hpoly_eq : ffCollatzIter (Polynomial.X + 1) n₁ f = ffCollatzIter (Polynomial.X + 1) n₂ f := by
    ext j
    by_cases hj : j < d + 1
    · exact congrFun hveq ⟨j, hj⟩
    · have h1 := ffCollatzIter_X_add_one_natDegree_le n₁ f
      have h2 := ffCollatzIter_X_add_one_natDegree_le n₂ f
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hex : ∃ N₀ L : ℕ, 1 ≤ L ∧
      ffCollatzIter (Polynomial.X + 1) (N₀ + L) f = ffCollatzIter (Polynomial.X + 1) N₀ f := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨n₁, n₂ - n₁, by omega, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hpoly_eq.symm⟩
    · exact ⟨n₂, n₁ - n₂, by omega, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact hpoly_eq⟩
  obtain ⟨N₀, L, hL, hbase⟩ := hex
  refine ⟨N₀, L, hL, fun n hn => ?_⟩
  have hsplit : n = (n - N₀) + N₀ := by omega
  have hsplitL : n + L = (n - N₀) + (N₀ + L) := by omega
  rw [hsplitL, ffCollatzIter_add, hbase, ← ffCollatzIter_add, ← hsplit]

/-- The linear Pascal-shift operator `L(f) = f + f.divX` on `𝔽_p[X]`. -/
noncomputable def pascalShift {p : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  f + f.divX

theorem pascalShift_coeff {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℕ) :
    (pascalShift f).coeff n = f.coeff n + f.coeff (n + 1) := by
  simp [pascalShift, Polynomial.coeff_divX]

/-- On any polynomial with `f.coeff 0 ≠ 0`, `ffCollatzStep (X + 1)` coincides with `pascalShift`. -/
theorem ffCollatzStep_X_add_one_eq_pascalShift {p : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) (hf0 : f.coeff 0 ≠ 0) :
    ffCollatzStep (Polynomial.X + 1) f = pascalShift f := by
  rw [ffCollatzStep_of_coeff_zero_ne (Polynomial.X + 1) f hf0]
  ext n
  rw [Polynomial.coeff_divX, pascalShift_coeff]
  have hmul : (Polynomial.X + 1) * f = Polynomial.X * f + f := by ring
  rw [Polynomial.coeff_sub, hmul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_succ, sub_zero, add_comm]

/-- Exact binomial coefficient formula for the `k`-th iterate of `pascalShift`:
`((pascalShift^[k] f).coeff n) = ∑_{j ≤ k} C(k, j) * f.coeff (n + j)`. -/
theorem pascalShift_iter_coeff {p : ℕ} [Fact p.Prime]
    (k : ℕ) (f : Polynomial (ZMod p)) (n : ℕ) :
    ((pascalShift^[k] f).coeff n) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * f.coeff (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pascalShift_coeff, ih n, ih (n + 1)]
    rw [Finset.sum_range_succ' _ (k + 1)]
    have hsplit_left :
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * f.coeff (n + j) =
          f.coeff n +
          ∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ZMod p) * f.coeff (n + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit_right :
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * f.coeff (n + 1 + j) =
          (∑ j ∈ Finset.range k, (Nat.choose k j : ZMod p) * f.coeff (n + (j + 1))) +
          f.coeff (n + (k + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show n + 1 + j = n + (j + 1) by omega]
      · rw [show n + 1 + k = n + (k + 1) by omega]
    have hRHS :
        ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) (j + 1) : ZMod p) * f.coeff (n + (j + 1)) =
          (∑ j ∈ Finset.range k,
            ((Nat.choose k j : ZMod p) + (Nat.choose k (j + 1) : ZMod p)) *
              f.coeff (n + (j + 1))) +
          f.coeff (n + (k + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
    rw [hsplit_left, hsplit_right, hRHS]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    have hsum_add :
        ∑ j ∈ Finset.range k,
            ((Nat.choose k j : ZMod p) + (Nat.choose k (j + 1) : ZMod p)) *
              f.coeff (n + (j + 1)) =
        (∑ j ∈ Finset.range k, (Nat.choose k j : ZMod p) * f.coeff (n + (j + 1))) +
        (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ZMod p) * f.coeff (n + (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_add]
    ring

/-- Fixed-degree constant-term formula for `pascalShift^[k] f`: when `f.natDegree ≤ d`,
`(pascalShift^[k] f).coeff 0 = ∑_{j ≤ d} C(k, j) * f.coeff j` for EVERY `k : ℕ`. -/
theorem pascalShift_iter_coeff_zero {p : ℕ} [Fact p.Prime]
    (k d : ℕ) (f : Polynomial (ZMod p)) (hdeg : f.natDegree ≤ d) :
    (pascalShift^[k] f).coeff 0 =
      ∑ j ∈ Finset.range (d + 1), (Nat.choose k j : ZMod p) * f.coeff j := by
  rw [pascalShift_iter_coeff]
  simp only [zero_add]
  let M := max k d
  have h1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * f.coeff j =
      ∑ j ∈ Finset.range (M + 1), (Nat.choose k j : ZMod p) * f.coeff j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have h2 : ∑ j ∈ Finset.range (d + 1), (Nat.choose k j : ZMod p) * f.coeff j =
      ∑ j ∈ Finset.range (M + 1), (Nat.choose k j : ZMod p) * f.coeff j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h1, ← h2]

/-- On any periodic cycle of degree `≥ 1` under `ffCollatzStep (X + 1)`, every iterate has
nonzero constant term and equals the linear Pascal shift `pascalShift^[k] f`. -/
theorem ffCollatz_X_add_one_cycle_eq_pascalShift {p : ℕ} [Fact p.Prime]
    (f : Polynomial (ZMod p)) (hfdeg : 1 ≤ f.natDegree) (L : ℕ) (hL : 1 ≤ L)
    (hcyc : ffCollatzIter (Polynomial.X + 1) L f = f) (k : ℕ) :
    (ffCollatzIter (Polynomial.X + 1) k f).coeff 0 ≠ 0 ∧
    ffCollatzIter (Polynomial.X + 1) k f = pascalShift^[k] f := by
  have hper_mul : ∀ m : ℕ, ffCollatzIter (Polynomial.X + 1) (m * L) f = f := by
    intro m
    induction m with
    | zero => simp [ffCollatzIter_zero]
    | succ m ih =>
      rw [show (m + 1) * L = L + m * L by ring, ffCollatzIter_add, ih, hcyc]
  have hdeg_const : ∀ t : ℕ, (ffCollatzIter (Polynomial.X + 1) t f).natDegree = f.natDegree := by
    intro t
    have hle1 := ffCollatzIter_X_add_one_natDegree_le t f
    have hle2 : f.natDegree ≤ (ffCollatzIter (Polynomial.X + 1) t f).natDegree := by
      have htm : t ≤ (t + 1) * L := by nlinarith
      have h := ffCollatzIter_X_add_one_natDegree_le ((t + 1) * L - t)
        (ffCollatzIter (Polynomial.X + 1) t f)
      rw [← ffCollatzIter_add, Nat.sub_add_cancel htm, hper_mul (t + 1)] at h
      exact h
    omega
  have hcoeff_ne : ∀ t : ℕ, (ffCollatzIter (Polynomial.X + 1) t f).coeff 0 ≠ 0 := by
    intro t h0
    have hfne : f ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hfdeg; omega
    have htne : ffCollatzIter (Polynomial.X + 1) t f ≠ 0 :=
      ffCollatzIter_ne_zero (Polynomial.X + 1) (by rw [X_add_one_natDegree]) t f hfne
    have hdrop := (ffCollatzStep_even_ne_zero_and_deg (Polynomial.X + 1) _ htne h0).2.2
    rw [← ffCollatzIter_succ, hdeg_const (t + 1), hdeg_const t] at hdrop
    omega
  refine ⟨hcoeff_ne k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ffCollatzIter_succ, Function.iterate_succ_apply',
      ffCollatzStep_X_add_one_eq_pascalShift _ (hcoeff_ne k), ih]

/-- Iterated Lucas theorem modulo a prime `p`: for every `e n j : ℕ`,
`n.choose j ≡ (n % p^e).choose (j % p^e) * (n / p^e).choose (j / p^e) [MOD p]`. -/
theorem choose_modEq_prime_pow {p : ℕ} [Fact p.Prime] (e : ℕ) :
    ∀ n j : ℕ,
      n.choose j ≡ (n % p ^ e).choose (j % p ^ e) * (n / p ^ e).choose (j / p ^ e) [MOD p] := by
  induction e with
  | zero =>
    intro n j
    simp only [pow_zero, Nat.mod_one, Nat.choose_self, Nat.div_one, one_mul]
    rfl
  | succ e ih =>
    intro n j
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
    have h1 : n.choose j ≡ (n % p).choose (j % p) * (n / p).choose (j / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have h2 : (n / p).choose (j / p) ≡
        ((n / p) % p ^ e).choose ((j / p) % p ^ e) *
        ((n / p) / p ^ e).choose ((j / p) / p ^ e) [MOD p] :=
      ih (n / p) (j / p)
    have h3 : n.choose j ≡
        ((n % p).choose (j % p) * ((n / p) % p ^ e).choose ((j / p) % p ^ e)) *
        ((n / p) / p ^ e).choose ((j / p) / p ^ e) [MOD p] := by
      have hmul := Nat.ModEq.mul_left ((n % p).choose (j % p)) h2
      rw [← mul_assoc] at hmul
      exact h1.trans hmul
    have hmod_n : (n % p ^ (e + 1)) % p = n % p := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hmod_j : (j % p ^ (e + 1)) % p = j % p := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hdiv_n : (n % p ^ (e + 1)) / p = (n / p) % p ^ e := by
      rw [pow_succ, Nat.mod_mul_left_div_self]
    have hdiv_j : (j % p ^ (e + 1)) / p = (j / p) % p ^ e := by
      rw [pow_succ, Nat.mod_mul_left_div_self]
    have hlucas_rem : (n % p ^ (e + 1)).choose (j % p ^ (e + 1)) ≡
        (n % p).choose (j % p) * ((n / p) % p ^ e).choose ((j / p) % p ^ e) [MOD p] := by
      have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n % p ^ (e + 1)) (j % p ^ (e + 1)) p _
      rwa [hmod_n, hmod_j, hdiv_n, hdiv_j] at h
    have hdiv_pow_n : (n / p) / p ^ e = n / p ^ (e + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hdiv_pow_j : (j / p) / p ^ e = j / p ^ (e + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hdiv_pow_n, hdiv_pow_j] at h3
    exact h3.trans (Nat.ModEq.mul_right _ hlucas_rem.symm)

/-- Key Lucas-band root existence: for EVERY prime `p`, EVERY `e : ℕ`, and EVERY polynomial `f`
with `p^e ≤ f.natDegree < 2 * p^e`, there exists `k < p^(e + 1)` with
`(pascalShift^[k] f).coeff 0 = 0`. -/
theorem pascalShift_hits_zero_in_lucas_band {p : ℕ} [Fact p.Prime] (e : ℕ)
    (f : Polynomial (ZMod p)) (hlo : p ^ e ≤ f.natDegree) (hhi : f.natDegree < 2 * p ^ e) :
    ∃ k < p ^ (e + 1), (pascalShift^[k] f).coeff 0 = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  set d := f.natDegree
  set q := p ^ e
  have hq_pos : 0 < q := pow_pos hp_pos e
  set m := d - q
  have hm_lt : m < q := by omega
  let B : ℕ → ZMod p := fun r =>
    ∑ i ∈ Finset.range (m + 1), (Nat.choose r i : ZMod p) * f.coeff (q + i)
  have hex_r : ∃ r ≤ m, B r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcoeff_zero : ∀ r ≤ m, f.coeff (q + r) = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hrm
        have hBr : B r = 0 := hall r hrm
        have hsum_single : B r = f.coeff (q + r) := by
          dsimp only [B]
          rw [Finset.sum_eq_single r]
          · simp
          · intro i hi hne
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [ih i hlt (by omega), mul_zero]
            · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
          · intro hrnot; exact (hrnot (Finset.mem_range.mpr (by omega))).elim
        rw [← hsum_single]
        exact hBr
    have htop_zero : f.coeff d = 0 := by
      have hqm : q + m = d := by omega
      rw [← hqm]
      exact hcoeff_zero m le_rfl
    have hf_ne : f ≠ 0 := fun h0 => by
      have : d = 0 := by dsimp only [d]; rw [h0, Polynomial.natDegree_zero]
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne htop_zero
  obtain ⟨r, hrm, hBr_ne⟩ := hex_r
  have hr_lt : r < q := by omega
  let A : ZMod p := ∑ j ∈ Finset.range q, (Nat.choose r j : ZMod p) * f.coeff j
  let aZ : ZMod p := (-A) * (B r)⁻¹
  let a : ℕ := aZ.val
  have ha_lt : a < p := ZMod.val_lt aZ
  let k : ℕ := r + a * q
  have hk_lt : k < p ^ (e + 1) := by
    have hpow : p ^ (e + 1) = p * q := pow_succ' p e
    calc k = r + a * q := rfl
      _ < q + a * q := Nat.add_lt_add_right hr_lt _
      _ = (a + 1) * q := by ring
      _ ≤ p * q := Nat.mul_le_mul_right q ha_lt
      _ = p ^ (e + 1) := hpow.symm
  refine ⟨k, hk_lt, ?_⟩
  rw [pascalShift_iter_coeff_zero k d f le_rfl]
  have hk_mod : k % q = r := by
    dsimp only [k]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hk_div : k / q = a := by
    dsimp only [k]
    rw [Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hr_lt, zero_add]
  have hchoose_zmod : ∀ j : ℕ, (Nat.choose k j : ZMod p) =
      (Nat.choose r (j % q) : ZMod p) * (Nat.choose a (j / q) : ZMod p) := by
    intro j
    have hmod := choose_modEq_prime_pow (p := p) e k j
    rw [hk_mod, hk_div] at hmod
    have hcast : ((k.choose j : ℕ) : ZMod p) =
        (((r.choose (j % q) * a.choose (j / q) : ℕ) : ZMod p)) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).2 hmod
    simpa [Nat.cast_mul] using hcast
  have hsplit :
      ∑ j ∈ Finset.range (d + 1), (Nat.choose k j : ZMod p) * f.coeff j =
        (∑ j ∈ Finset.range q, (Nat.choose k j : ZMod p) * f.coeff j) +
        (∑ i ∈ Finset.range (m + 1), (Nat.choose k (q + i) : ZMod p) * f.coeff (q + i)) := by
    have hdm : d + 1 = q + (m + 1) := by omega
    rw [hdm, Finset.sum_range_add]
  rw [hsplit]
  have hpart1 : ∑ j ∈ Finset.range q, (Nat.choose k j : ZMod p) * f.coeff j = A := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjq : j < q := Finset.mem_range.mp hj
    rw [hchoose_zmod j, Nat.mod_eq_of_lt hjq, Nat.div_eq_of_lt hjq]
    simp
  have hpart2 :
      ∑ i ∈ Finset.range (m + 1), (Nat.choose k (q + i) : ZMod p) * f.coeff (q + i) =
        aZ * B r := by
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (Nat.choose k (q + i) : ZMod p) * f.coeff (q + i) =
          aZ * ((Nat.choose r i : ZMod p) * f.coeff (q + i)) := by
      intro i hi
      have hiq : i < q := by have := Finset.mem_range.mp hi; omega
      have hmod_qi : (q + i) % q = i := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hiq]
      have hdiv_qi : (q + i) / q = 1 := by
        rw [Nat.add_div_left _ hq_pos, Nat.div_eq_of_lt hiq]
      rw [hchoose_zmod (q + i), hmod_qi, hdiv_qi, Nat.choose_one_right, ZMod.natCast_zmod_val]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [hpart1, hpart2]
  dsimp only [aZ]
  rw [mul_assoc, inv_mul_cancel₀ hBr_ne, mul_one, add_neg_cancel]

/-- **Unified Lucas-Theorem Cycle Gap Law (`polyCollatz_lucas_cycle_gap`)**:
for EVERY prime `p`, EVERY `e : ℕ`, and EVERY polynomial `f ∈ 𝔽_p[X]` whose degree `d` lies in
the Lucas band `p^e ≤ d < 2 * p^e`, **ZERO periodic cycles of degree `d` exist** under
`ffCollatzStep (X + 1)`. -/
theorem polyCollatz_lucas_cycle_gap {p : ℕ} [Fact p.Prime] (e : ℕ)
    (f : Polynomial (ZMod p)) (hlo : p ^ e ≤ f.natDegree) (hhi : f.natDegree < 2 * p ^ e)
    (L : ℕ) (hL : 1 ≤ L) :
    ffCollatzIter (Polynomial.X + 1) L f ≠ f := by
  intro hcyc
  have hdeg_pos : 1 ≤ f.natDegree :=
    le_trans (Nat.one_le_pow e p (Fact.out : p.Prime).pos) hlo
  obtain ⟨k, _, hk0⟩ := pascalShift_hits_zero_in_lucas_band e f hlo hhi
  have hstep := ffCollatz_X_add_one_cycle_eq_pascalShift f hdeg_pos L hL hcyc k
  rw [hstep.2] at hstep
  exact hstep.1 hk0

/-- Over `𝔽_2[X]`, EVERY degree `d ≥ 1` lies in a Lucas gap band `[2^e, 2^{e+1})`, so
ZERO non-constant cycles exist. -/
theorem ffCollatz_F2_no_nontrivial_cycles (f : Polynomial (ZMod 2))
    (hfdeg : 1 ≤ f.natDegree) (L : ℕ) (hL : 1 ≤ L) :
    ffCollatzIter (Polynomial.X + 1) L f ≠ f := by
  let e := Nat.log 2 f.natDegree
  have hlo : 2 ^ e ≤ f.natDegree := Nat.pow_log_le_self 2 (by omega)
  have hhi : f.natDegree < 2 * 2 ^ e := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) f.natDegree
    rw [pow_succ'] at this
    exact this
  exact polyCollatz_lucas_cycle_gap e f hlo hhi L hL

/-- **Global Convergence over `𝔽_2[X]`**: every nonzero polynomial `f ∈ 𝔽_2[X]` reaches `1`
under `ffCollatzIter (X + 1)`. -/
theorem ffCollatz_F2_global_convergence (f : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    ∃ k : ℕ, ffCollatzIter (Polynomial.X + 1) k f = 1 := by
  suffices h : ∀ d : ℕ, ∀ g : Polynomial (ZMod 2), g ≠ 0 → g.natDegree ≤ d →
      ∃ k : ℕ, ffCollatzIter (Polynomial.X + 1) k g = 1 from h f.natDegree f hf le_rfl
  intro d
  induction d with
  | zero =>
    intro g hg hdeg
    have hd0 : g.natDegree = 0 := by omega
    have hC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc : g.coeff 0 = 1 := by
      have hne : g.coeff 0 ≠ 0 := fun h0 => hg (by rw [hC, h0, map_zero])
      have hor : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by intro x; fin_cases x <;> first | (left; rfl) | (right; rfl)
      rcases hor (g.coeff 0) with h0 | h1
      · exact (hne h0).elim
      · exact h1
    exact ⟨0, by rw [ffCollatzIter_zero, hC, hc, map_one]⟩
  | succ d ih =>
    intro g hg hdeg
    by_cases hle : g.natDegree ≤ d
    · exact ih g hg hle
    · have hd_eq : g.natDegree = d + 1 := by omega
      let e := Nat.log 2 g.natDegree
      have hlo : 2 ^ e ≤ g.natDegree := Nat.pow_log_le_self 2 (by omega)
      have hhi : g.natDegree < 2 * 2 ^ e := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) g.natDegree
        rw [pow_succ'] at this
        exact this
      obtain ⟨k₀, _, hk₀⟩ := pascalShift_hits_zero_in_lucas_band e g hlo hhi
      have hex_hit : ∃ t : ℕ, (ffCollatzIter (Polynomial.X + 1) t g).coeff 0 = 0 := by
        by_contra hnone
        push Not at hnone
        have heq_pascal : ∀ t : ℕ, ffCollatzIter (Polynomial.X + 1) t g = pascalShift^[t] g := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [ffCollatzIter_succ, Function.iterate_succ_apply',
              ffCollatzStep_X_add_one_eq_pascalShift _ (hnone t), iht]
        have := hnone k₀
        rw [heq_pascal k₀] at this
        exact this hk₀
      obtain ⟨t, ht⟩ := hex_hit
      have ht_ne : ffCollatzIter (Polynomial.X + 1) t g ≠ 0 :=
        ffCollatzIter_ne_zero (Polynomial.X + 1) (by rw [X_add_one_natDegree]) t g hg
      have hstep := ffCollatzStep_even_ne_zero_and_deg (Polynomial.X + 1) _ ht_ne ht
      have hdeg_drop : (ffCollatzIter (Polynomial.X + 1) (t + 1) g).natDegree ≤ d := by
        rw [ffCollatzIter_succ, hstep.2.2]
        have := ffCollatzIter_X_add_one_natDegree_le t g
        omega
      obtain ⟨k₁, hk₁⟩ := ih (ffCollatzIter (Polynomial.X + 1) (t + 1) g)
        (by rw [ffCollatzIter_succ]; exact hstep.1) hdeg_drop
      exact ⟨k₁ + (t + 1), by rw [ffCollatzIter_add, hk₁]⟩

/-- Helper lemma: for any odd prime `p ≥ 3`, `p ∣ p.choose 2`. -/
private lemma prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  have h2 : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ p * (p - 1) := by
      have hp_ge : 3 ≤ p := by have := hp.two_le; omega
      have hodd : p % 2 = 1 := by
        have := hp.eq_two_or_odd
        omega
      set m := (p - 1) / 2
      have hm : p - 1 = 2 * m := by omega
      exact ⟨p * m, by rw [hm]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hdvd : p ∣ 2 * p.choose 2 := ⟨p - 1, h2⟩
  have hcop : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).2 (by
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Universal Odd-Prime Degree-`2` Cycle Theorem**: for EVERY odd prime `p ≥ 3`, there exists
`c : ZMod p` such that `f = X^2 + C c` has degree `2`, never hits constant term `0`, and forms a
cycle of exact minimal period `p` under `ffCollatzStep (X + 1)`. -/
theorem ffCollatz_odd_prime_deg2_cycle {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ c : ZMod p,
      let f : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C c
      f.natDegree = 2 ∧
      ffCollatzIter (Polynomial.X + 1) p f = f ∧
      ∀ k : ℕ, 0 < k → k < p → ffCollatzIter (Polynomial.X + 1) k f ≠ f := by
  have hp : p.Prime := Fact.out
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  -- `g x = x * (x - 1) * 2⁻¹` satisfies `g 0 = g 1`, so `g` is not injective, hence not surjective
  let g : ZMod p → ZMod p := fun x => x * (x - 1) * (2 : ZMod p)⁻¹
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have h01 : g 0 = g 1 := by simp [g]
    have : (0 : ZMod p) = 1 := hinj h01
    exact zero_ne_one this
  have hnot_surj : ¬ Function.Surjective g := fun hsurj =>
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨y, hy⟩ := hnot_surj
  refine ⟨-y, ?_⟩
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C (-y)
  have hf_deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hchoose2_eq : ∀ k : ℕ, (Nat.choose k 2 : ZMod p) = g (k : ZMod p) := by
    intro k
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
      exact Nat.mul_div_cancel' heven
    have hcast : (2 : ZMod p) * (k.choose 2 : ZMod p) = (k : ZMod p) * ((k : ZMod p) - 1) := by
      cases k with
      | zero => simp
      | succ k =>
        have hnat' : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using hnat
        have h1 : ((2 * (k + 1).choose 2 : ℕ) : ZMod p) = (((k + 1) * k : ℕ) : ZMod p) :=
          congrArg (Nat.cast (R := ZMod p)) hnat'
        push_cast at h1
        simpa [add_sub_cancel_right] using h1
    dsimp only [g]
    rw [← hcast]
    field_simp [htwo_ne]
  have hcoeff_f : ∀ j : ℕ, f.coeff j =
      if j = 0 then -y else if j = 2 then 1 else 0 := by
    intro j
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases hj0 : j = 0
    · simp [hj0]
    · by_cases hj2 : j = 2
      · simp [hj2]
      · simp [hj0, hj2]
  have hpascal_coeff0 : ∀ k : ℕ, (pascalShift^[k] f).coeff 0 = g (k : ZMod p) - y := by
    intro k
    rw [pascalShift_iter_coeff_zero k 2 f (le_of_eq hf_deg)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hcoeff_f, hchoose2_eq]
    simp
    ring
  have hpascal_ne0 : ∀ k : ℕ, (pascalShift^[k] f).coeff 0 ≠ 0 := by
    intro k h0
    rw [hpascal_coeff0 k, sub_eq_zero] at h0
    exact hy (k : ZMod p) h0
  have hiter_eq : ∀ k : ℕ, ffCollatzIter (Polynomial.X + 1) k f = pascalShift^[k] f := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ffCollatzIter_succ, Function.iterate_succ_apply', ih,
        ffCollatzStep_X_add_one_eq_pascalShift _ (hpascal_ne0 k)]
  refine ⟨hf_deg, ?_, ?_⟩
  · -- Period `p`
    rw [hiter_eq p]
    ext n
    rw [pascalShift_iter_coeff]
    by_cases hn : n ≤ 2
    · interval_cases n
      · rw [← pascalShift_iter_coeff, hpascal_coeff0 p]
        simp [g]
      · have h2le : 2 ≤ p := hp.two_le
        rw [Finset.sum_eq_single 1]
        · simp [hcoeff_f]
        · intro j _ hne
          have h12 : 1 + j ≠ 2 := by omega
          simp [hcoeff_f, h12]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · rw [Finset.sum_eq_single 0]
        · simp [hcoeff_f]
        · intro j _ hne
          simp [hcoeff_f, hne]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [hcoeff_f n]
      have hne0 : n ≠ 0 := by omega
      have hne2 : n ≠ 2 := by omega
      simp only [hne0, hne2, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 : n + j ≠ 2 := by omega
      simp [hcoeff_f, hne0, h2]
  · -- Minimal period: for `0 < k < p`, `coeff 1 = (k : ZMod p) ≠ 0 = f.coeff 1`
    intro k hk0 hkp heq
    rw [hiter_eq k] at heq
    have hc1 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 1) heq
    rw [pascalShift_iter_coeff] at hc1
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod p) * f.coeff (1 + j) =
        (k : ZMod p) := by
      rw [Finset.sum_eq_single 1]
      · simp [hcoeff_f]
      · intro j _ hne
        have h12 : 1 + j ≠ 2 := by omega
        simp [hcoeff_f, h12]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hsum1, hcoeff_f 1] at hc1
    simp at hc1
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hc1
    have hle := Nat.le_of_dvd hk0 hdvd
    omega

/-- **Exact `p = 2` vs `p ≥ 3` Cycle Dichotomy**: a non-constant periodic cycle under
`ffCollatzStep (X + 1)` exists in `𝔽_p[X]` if and only if `p ≠ 2`. -/
theorem ffCollatz_X_add_one_cycle_dichotomy {p : ℕ} [Fact p.Prime] :
    (∃ f : Polynomial (ZMod p), 1 ≤ f.natDegree ∧
      ∃ L : ℕ, 1 ≤ L ∧ ffCollatzIter (Polynomial.X + 1) L f = f) ↔ p ≠ 2 := by
  constructor
  · rintro ⟨f, hfdeg, L, hL, hcyc⟩ hp2
    subst hp2
    exact ffCollatz_F2_no_nontrivial_cycles f hfdeg L hL hcyc
  · intro hp2
    obtain ⟨c, hfdeg, hper, _⟩ := ffCollatz_odd_prime_deg2_cycle (p := p) hp2
    exact ⟨Polynomial.X ^ 2 + Polynomial.C c, by omega, p, (Fact.out : p.Prime).pos, hper⟩

/-! ### Explicit Concrete Certifications over `𝔽_3[X]` and `𝔽_5[X]` -/

/-- `5` is prime (for `ZMod 5` polynomial instances). -/
instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `𝔽_3[X]`, ZERO periodic cycles exist at degrees `d ∈ {1, 3, 4, 5}`. -/
theorem ffCollatz_F3_gap_degs (f : Polynomial (ZMod 3))
    (hd : f.natDegree = 1 ∨ f.natDegree = 3 ∨ f.natDegree = 4 ∨ f.natDegree = 5)
    (L : ℕ) (hL : 1 ≤ L) :
    ffCollatzIter (Polynomial.X + 1) L f ≠ f := by
  rcases hd with h1 | h3 | h4 | h5
  · exact polyCollatz_lucas_cycle_gap 0 f (by omega) (by omega) L hL
  · exact polyCollatz_lucas_cycle_gap 1 f (by omega) (by omega) L hL
  · exact polyCollatz_lucas_cycle_gap 1 f (by omega) (by omega) L hL
  · exact polyCollatz_lucas_cycle_gap 1 f (by omega) (by omega) L hL

/-- Over `𝔽_5[X]`, ZERO periodic cycles exist at degrees `d ∈ {1, 5, 6, 7, 8, 9}`. -/
theorem ffCollatz_F5_gap_degs (f : Polynomial (ZMod 5))
    (hd : f.natDegree = 1 ∨ (5 ≤ f.natDegree ∧ f.natDegree ≤ 9))
    (L : ℕ) (hL : 1 ≤ L) :
    ffCollatzIter (Polynomial.X + 1) L f ≠ f := by
  rcases hd with h1 | ⟨h5, h9⟩
  · exact polyCollatz_lucas_cycle_gap 0 f (by omega) (by omega) L hL
  · exact polyCollatz_lucas_cycle_gap 1 f (by omega) (by omega) L hL

/-- Explicit `𝔽_3[X]` degree-`2` minimal-period-`3` cycle:
`X^2 + 1 → X^2 + X + 1 → X^2 + 2*X + 2 → X^2 + 1`. -/
theorem ffCollatz_F3_deg2_cycle_explicit :
    let f₀ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
    let f₁ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
    let f₂ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    ffCollatzStep (Polynomial.X + 1) f₀ = f₁ ∧
    ffCollatzStep (Polynomial.X + 1) f₁ = f₂ ∧
    ffCollatzStep (Polynomial.X + 1) f₂ = f₀ ∧
    ffCollatzIter (Polynomial.X + 1) 3 f₀ = f₀ ∧
    (∀ k : ℕ, 0 < k → k < 3 → ffCollatzIter (Polynomial.X + 1) k f₀ ≠ f₀) := by
  dsimp only
  set f₀ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  set f₁ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
  set f₂ : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have hcf0 : ∀ n : ℕ, f₀.coeff n = if n = 2 then 1 else if n = 0 then 1 else 0 := by
    intro n
    simp only [f₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h2 : n = 2
    · simp [h2]
    · by_cases h0 : n = 0
      · simp [h0]
      · simp [h2, h0]
  have hcf1 : ∀ n : ℕ, f₁.coeff n = if n = 2 then 1 else if n = 1 then 1 else if n = 0 then 1 else 0 := by
    intro n
    simp only [f₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    by_cases h2 : n = 2
    · simp [h2]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h0 : n = 0
        · simp [h0]
        · simp [h2, h1, h0, Ne.symm h1]
  have hcf2 : ∀ n : ℕ, f₂.coeff n = if n = 2 then 1 else if n = 1 then 2 else if n = 0 then 2 else 0 := by
    intro n
    simp only [f₂, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases h2 : n = 2
    · simp [h2]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h0 : n = 0
        · simp [h0]
        · simp [h2, h1, h0, Ne.symm h1]
  have hc0 : f₀.coeff 0 ≠ 0 := by rw [hcf0]; decide
  have hc1 : f₁.coeff 0 ≠ 0 := by rw [hcf1]; decide
  have hc2 : f₂.coeff 0 ≠ 0 := by rw [hcf2]; decide
  have hs0 : ffCollatzStep (Polynomial.X + 1) f₀ = f₁ := by
    rw [ffCollatzStep_X_add_one_eq_pascalShift _ hc0]
    ext n; rw [pascalShift_coeff, hcf0, hcf0, hcf1]
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> decide
    · have h1 : n ≠ 2 := by omega
      have h2 : n + 1 ≠ 2 := by omega
      have h3 : n ≠ 1 := by omega
      have h4 : n ≠ 0 := by omega
      simp [h1, h2, h3, h4]
  have hs1 : ffCollatzStep (Polynomial.X + 1) f₁ = f₂ := by
    rw [ffCollatzStep_X_add_one_eq_pascalShift _ hc1]
    ext n; rw [pascalShift_coeff, hcf1, hcf1, hcf2]
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> decide
    · have h1 : n ≠ 2 := by omega
      have h2 : n + 1 ≠ 2 := by omega
      have h3 : n ≠ 1 := by omega
      have h5 : n ≠ 0 := by omega
      simp [h1, h2, h3, h5]
  have hs2 : ffCollatzStep (Polynomial.X + 1) f₂ = f₀ := by
    rw [ffCollatzStep_X_add_one_eq_pascalShift _ hc2]
    ext n; rw [pascalShift_coeff, hcf2, hcf2, hcf0]
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> decide
    · have h1 : n ≠ 2 := by omega
      have h2 : n + 1 ≠ 2 := by omega
      have h3 : n ≠ 1 := by omega
      have h5 : n ≠ 0 := by omega
      simp [h1, h2, h3, h5]
  have hper : ffCollatzIter (Polynomial.X + 1) 3 f₀ = f₀ := by
    rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero,
      hs0, hs1, hs2]
  refine ⟨hs0, hs1, hs2, hper, fun k hk0 hk3 => ?_⟩
  interval_cases k
  · rw [ffCollatzIter_succ, ffCollatzIter_zero, hs0]
    intro heq
    have := congrArg (fun q : Polynomial (ZMod 3) => q.coeff 1) heq
    rw [hcf1, hcf0] at this
    revert this; decide
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, hs0, hs1]
    intro heq
    have := congrArg (fun q : Polynomial (ZMod 3) => q.coeff 1) heq
    rw [hcf2, hcf0] at this
    revert this; decide

/-- Explicit `𝔽_3[X]` degree-`6` minimal-period-`9` cycle: `X^6 + 1`. -/
theorem ffCollatz_F3_deg6_cycle_explicit :
    let f : Polynomial (ZMod 3) := Polynomial.X ^ 6 + 1
    f.natDegree = 6 ∧
    ffCollatzIter (Polynomial.X + 1) 9 f = f ∧
    ∀ k : ℕ, 0 < k → k < 9 → ffCollatzIter (Polynomial.X + 1) k f ≠ f := by
  dsimp only
  set f : Polynomial (ZMod 3) := Polynomial.X ^ 6 + 1
  have hdeg : f.natDegree = 6 := Polynomial.natDegree_X_pow_add_C
  have hcf : ∀ j : ℕ, f.coeff j = if j = 0 ∨ j = 6 then 1 else 0 := by
    intro j
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h0 : j = 0
    · simp [h0]
    · by_cases h6 : j = 6
      · simp [h6]
      · simp [h0, h6]
  have hp0 : ∀ k : ℕ, (pascalShift^[k] f).coeff 0 = 1 + (Nat.choose k 6 : ZMod 3) := by
    intro k
    rw [pascalShift_iter_coeff_zero k 6 f (le_of_eq hdeg)]
    have hsplit : ∑ j ∈ Finset.range 7, (Nat.choose k j : ZMod 3) * f.coeff j =
        (Nat.choose k 0 : ZMod 3) * f.coeff 0 + (Nat.choose k 6 : ZMod 3) * f.coeff 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [hcf]
    rw [hsplit]
    simp [hcf]
  have hne0_lt9 : ∀ k < 9, (pascalShift^[k] f).coeff 0 ≠ 0 := by
    intro k hk
    rw [hp0 k]
    interval_cases k <;> decide
  have hiter_le9 : ∀ k ≤ 9, ffCollatzIter (Polynomial.X + 1) k f = pascalShift^[k] f := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ffCollatzIter_succ, Function.iterate_succ_apply', ih (by omega),
        ffCollatzStep_X_add_one_eq_pascalShift _ (hne0_lt9 k (by omega))]
  have hper9 : pascalShift^[9] f = f := by
    ext n
    rw [pascalShift_iter_coeff]
    rcases lt_or_ge n 7 with hn | hn
    · interval_cases n <;>
        (simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcf]; decide)
    · rw [hcf n]
      have hne0 : ¬ (n = 0 ∨ n = 6) := by omega
      simp only [hne0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnj : ¬ (n + j = 0 ∨ n + j = 6) := by omega
      simp only [hcf, hnj, ↓reduceIte, mul_zero]
  refine ⟨hdeg, by rw [hiter_le9 9 le_rfl, hper9], fun k hk0 hk9 heq => ?_⟩
  rw [hiter_le9 k (le_of_lt hk9)] at heq
  interval_cases k
  all_goals
    first
    | (have := congrArg (fun q : Polynomial (ZMod 3) => q.coeff 5) heq
       rw [pascalShift_iter_coeff] at this
       simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcf] at this
       revert this; decide)
    | (have := congrArg (fun q : Polynomial (ZMod 3) => q.coeff 3) heq
       rw [pascalShift_iter_coeff] at this
       simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcf] at this
       revert this; decide)

/-- Explicit `𝔽_5[X]` degree-`2` minimal-period-`5` cycle: `X^2 + 1`. -/
theorem ffCollatz_F5_deg2_cycle_explicit :
    let f : Polynomial (ZMod 5) := Polynomial.X ^ 2 + 1
    f.natDegree = 2 ∧
    ffCollatzIter (Polynomial.X + 1) 5 f = f ∧
    ∀ k : ℕ, 0 < k → k < 5 → ffCollatzIter (Polynomial.X + 1) k f ≠ f := by
  dsimp only
  set f : Polynomial (ZMod 5) := Polynomial.X ^ 2 + 1
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hcf : ∀ j : ℕ, f.coeff j = if j = 0 ∨ j = 2 then 1 else 0 := by
    intro j
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h0 : j = 0
    · simp [h0]
    · by_cases h2 : j = 2
      · simp [h2]
      · simp [h0, h2]
  have hp0 : ∀ k : ℕ, (pascalShift^[k] f).coeff 0 = 1 + (Nat.choose k 2 : ZMod 5) := by
    intro k
    rw [pascalShift_iter_coeff_zero k 2 f (le_of_eq hdeg)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hcf]
  have hne0_lt5 : ∀ k < 5, (pascalShift^[k] f).coeff 0 ≠ 0 := by
    intro k hk
    rw [hp0 k]
    interval_cases k <;> decide
  have hiter_le5 : ∀ k ≤ 5, ffCollatzIter (Polynomial.X + 1) k f = pascalShift^[k] f := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ffCollatzIter_succ, Function.iterate_succ_apply', ih (by omega),
        ffCollatzStep_X_add_one_eq_pascalShift _ (hne0_lt5 k (by omega))]
  have hper5 : pascalShift^[5] f = f := by
    ext n
    rw [pascalShift_iter_coeff]
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;>
        (simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcf]; decide)
    · rw [hcf n]
      have hne0 : ¬ (n = 0 ∨ n = 2) := by omega
      simp only [hne0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnj : ¬ (n + j = 0 ∨ n + j = 2) := by omega
      simp only [hcf, hnj, ↓reduceIte, mul_zero]
  refine ⟨hdeg, by rw [hiter_le5 5 le_rfl, hper5], fun k hk0 hk5 heq => ?_⟩
  rw [hiter_le5 k (le_of_lt hk5)] at heq
  interval_cases k <;>
    (have := congrArg (fun q : Polynomial (ZMod 5) => q.coeff 1) heq
     rw [pascalShift_iter_coeff] at this
     simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcf] at this
     revert this; decide)

end SubcriticalLucasGapAndDichotomy

/-!
## §3. Exact Degree-`2` Binomial Law & Critical Zero-Drift `r = 2, p = 2` on `𝔽_2[X]`
-/

section CriticalZeroDriftAndBinomialLaw

/-- Finite set of coefficient vectors representing all exact degree-`d` polynomials over `𝔽_p[X]`. -/
noncomputable def ffDegPolyVec (p d : ℕ) [Fact p.Prime] : Finset (Fin (d + 1) → ZMod p) :=
  Finset.univ.filter (fun v => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)

theorem ffPolyOfVec_ne_zero_and_natDegree {p d : ℕ} [Fact p.Prime]
    (v : Fin (d + 1) → ZMod p) (hv : v ∈ ffDegPolyVec p d) :
    ffPolyOfVec (d + 1) v ≠ 0 ∧ (ffPolyOfVec (d + 1) v).natDegree = d := by
  have htop : v ⟨d, Nat.lt_succ_self d⟩ ≠ 0 := (Finset.mem_filter.mp hv).2
  have hcd : (ffPolyOfVec (d + 1) v).coeff d ≠ 0 := by
    rw [ffPolyOfVec_coeff]
    simpa [Nat.lt_succ_self d] using htop
  have hne : ffPolyOfVec (d + 1) v ≠ 0 := fun h0 => hcd (by simp [h0])
  have hle : (ffPolyOfVec (d + 1) v).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [ffPolyOfVec_coeff]
    have hnot : ¬ (n < d + 1) := by omega
    simp only [hnot, ↓reduceDIte]
  have hge : d ≤ (ffPolyOfVec (d + 1) v).natDegree := Polynomial.le_natDegree_of_ne_zero hcd
  exact ⟨hne, by omega⟩

/-- Exact cardinality `#(ffDegPolyVec p d) = (p - 1) * p ^ d`. -/
theorem ffDegPolyVec_card (p d : ℕ) [Fact p.Prime] :
    (ffDegPolyVec p d).card = (p - 1) * p ^ d := by
  let S_hi : Finset (ZMod p) := Finset.univ.erase 0
  let S_lo : Finset (Fin d → ZMod p) := Finset.univ
  have hbij : (ffDegPolyVec p d).card = (S_hi ×ˢ S_lo).card := by
    refine Finset.card_bij
      (fun v _ => (v ⟨d, Nat.lt_succ_self d⟩, fun j : Fin d => v j.castSucc)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_product]
      refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ heq
      have hhi : v₁ ⟨d, Nat.lt_succ_self d⟩ = v₂ ⟨d, Nat.lt_succ_self d⟩ := congrArg Prod.fst heq
      have hlo : (fun j : Fin d => v₁ j.castSucc) = (fun j : Fin d => v₂ j.castSucc) :=
        congrArg Prod.snd heq
      funext j
      by_cases hjd : j.val < d
      · have := congrFun hlo ⟨j.val, hjd⟩
        simpa [Fin.castSucc] using this
      · have hj_eq : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hj_eq]
        exact hhi
    · intro x hx
      rw [Finset.mem_product] at hx
      let v : Fin (d + 1) → ZMod p := fun j =>
        if h : j.val < d then x.2 ⟨j.val, h⟩ else x.1
      refine ⟨v, ?_, ?_⟩
      · rw [ffDegPolyVec, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [v]
        simp only [lt_irrefl, ↓reduceDIte]
        exact (Finset.mem_erase.mp hx.1).1
      · apply Prod.ext
        · dsimp only [v]; simp
        · funext j; dsimp only [v]; simp [Fin.castSucc, j.isLt]
  rw [hbij, Finset.card_product]
  dsimp only [S_hi, S_lo]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card p]

/-- Exact `k`-step degree identity for ANY degree-`2` multiplier `m` and ANY nonzero `f`:
`(ffCollatzIter m k f).natDegree + k = f.natDegree + 2 * ffCollatzOddCount m k f`. -/
theorem ffCollatzIter_deg2_natDegree {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hmdeg : m.natDegree = 2) (k : ℕ)
    (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    (ffCollatzIter m k f).natDegree + k = f.natDegree + 2 * ffCollatzOddCount m k f := by
  induction k with
  | zero => simp [ffCollatzIter_zero, ffCollatzOddCount_zero]
  | succ k ih =>
    rw [ffCollatzIter_succ, ffCollatzOddCount_succ]
    have hkne : ffCollatzIter m k f ≠ 0 := ffCollatzIter_ne_zero m (by omega) k f hf
    by_cases h0 : (ffCollatzIter m k f).coeff 0 = 0
    · have heven := ffCollatzStep_even_ne_zero_and_deg m _ hkne h0
      simp only [ne_eq, h0, not_true_eq_false, ↓reduceIte, add_zero]
      omega
    · have hodd := ffCollatzStep_odd_ne_zero_and_deg m _ (by omega) h0
      simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
      omega

/-- Exact count of length-`k` vectors over `ZMod p` with Hamming weight `s`:
`Nat.choose k s * (p - 1) ^ s`. -/
private lemma zmod_hamming_weight_card (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∀ s : ℕ,
      (Finset.univ.filter (fun c : Fin k → ZMod p =>
        (Finset.univ.filter (fun j : Fin k => c j ≠ 0)).card = s)).card =
      Nat.choose k s * (p - 1) ^ s := by
  induction k with
  | zero =>
    intro s
    cases s with
    | zero =>
      have hall : Finset.univ.filter (fun c : Fin 0 → ZMod p =>
          (Finset.univ.filter (fun j : Fin 0 => c j ≠ 0)).card = 0) = Finset.univ := by
        ext c; simp
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ s =>
      have hempty : Finset.univ.filter (fun c : Fin 0 → ZMod p =>
          (Finset.univ.filter (fun j : Fin 0 => c j ≠ 0)).card = s + 1) = ∅ := by
        ext c; simp
      rw [hempty, Finset.card_empty, Nat.choose_zero_succ, zero_mul]
  | succ k ih =>
    intro s
    let wt : ∀ n : ℕ, (Fin n → ZMod p) → ℕ :=
      fun n c => (Finset.univ.filter (fun j : Fin n => c j ≠ 0)).card
    have hwt_split : ∀ c : Fin (k + 1) → ZMod p,
        wt (k + 1) c = (if c 0 ≠ 0 then 1 else 0) + wt k (fun j : Fin k => c j.succ) := by
      intro c
      dsimp only [wt]
      let S := Finset.univ.filter (fun j : Fin (k + 1) => c j ≠ 0)
      let T := Finset.univ.filter (fun j : Fin k => c j.succ ≠ 0)
      have hEq : S = (if c 0 ≠ 0 then {0} else ∅) ∪ T.image Fin.succ := by
        ext j
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        cases j using Fin.cases with
        | zero =>
          by_cases h0 : c 0 ≠ 0 <;> simp [h0]
        | succ j =>
          by_cases h0 : c 0 ≠ 0 <;> simp [h0, Fin.succ_ne_zero]
      have hdisj : Disjoint (if c 0 ≠ 0 then ({0} : Finset (Fin (k + 1))) else ∅)
          (T.image Fin.succ) := by
        split_ifs with h0
        · rw [Finset.disjoint_singleton_left, Finset.mem_image]
          rintro ⟨j, _, hj⟩
          exact Fin.succ_ne_zero j hj
        · exact Finset.disjoint_empty_left _
      change S.card = (if c 0 ≠ 0 then 1 else 0) + T.card
      rw [hEq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.succ_injective k)]
      by_cases h0 : c 0 ≠ 0 <;> simp [h0]
    let full := Finset.univ.filter (fun c : Fin (k + 1) → ZMod p => wt (k + 1) c = s)
    let part0 := full.filter (fun c => c 0 = 0)
    let part1 := full.filter (fun c => c 0 ≠ 0)
    have hpart_split : part0.card + part1.card = full.card :=
      Finset.card_filter_add_card_filter_not (s := full) (p := fun c => c 0 = 0)
    have hcard0 : part0.card = Nat.choose k s * (p - 1) ^ s := by
      rw [← ih s]
      refine Finset.card_bij (fun c _ => fun j : Fin k => c j.succ) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc
        have hc_full : wt (k + 1) c = s := (Finset.mem_filter.mp hc.1).2
        have hsplit := hwt_split c
        simp only [ne_eq, hc.2, not_true_eq_false, ↓reduceIte, zero_add] at hsplit
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change wt k _ = s; omega⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        funext j
        cases j using Fin.cases with
        | zero => rw [h1, h2]
        | succ j => exact congrFun heq j
      · intro t ht
        let c : Fin (k + 1) → ZMod p := Fin.cases 0 t
        refine ⟨c, ?_, by funext j; simp [c]⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [c]⟩
        have hsplit := hwt_split c
        have ht_wt : wt k t = s := (Finset.mem_filter.mp ht).2
        have htail : (fun j : Fin k => c j.succ) = t := by funext j; simp [c]
        have hc0 : c 0 = 0 := by simp [c]
        simp only [ne_eq, hc0, not_true_eq_false, ↓reduceIte, zero_add] at hsplit
        rw [hsplit, htail, ht_wt]
    cases s with
    | zero =>
      have hcard1 : part1.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hne
        have hwt0 : wt (k + 1) c = 0 := (Finset.mem_filter.mp hc).2
        have hsplit := hwt_split c
        split_ifs at hsplit
        omega
      change full.card = Nat.choose (k + 1) 0 * (p - 1) ^ 0
      rw [← hpart_split, hcard0, hcard1]
      simp
    | succ s =>
      let NZ : Finset (ZMod p) := Finset.univ.erase 0
      let Ts : Finset (Fin k → ZMod p) := Finset.univ.filter (fun t => wt k t = s)
      have hcard1 : part1.card = (NZ ×ˢ Ts).card := by
        refine Finset.card_bij (fun c _ => (c 0, fun j : Fin k => c j.succ)) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc
          have hwt := (Finset.mem_filter.mp hc.1).2
          have hsplit := hwt_split c
          split_ifs at hsplit
          · rw [Finset.mem_product]
            exact ⟨Finset.mem_erase.mpr ⟨hc.2, Finset.mem_univ _⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change wt k (fun j => c j.succ) = s; omega⟩⟩
          · exact absurd hc.2 ‹_›
        · intro c₁ _ c₂ _ heq
          funext j
          cases j using Fin.cases with
          | zero => exact congrArg Prod.fst heq
          | succ j => exact congrFun (congrArg Prod.snd heq) j
        · intro x hx
          rw [Finset.mem_product] at hx
          let c : Fin (k + 1) → ZMod p := Fin.cases x.1 x.2
          have hx1 : x.1 ≠ 0 := (Finset.mem_erase.mp hx.1).1
          have hx2 : wt k x.2 = s := (Finset.mem_filter.mp hx.2).2
          refine ⟨c, ?_, by apply Prod.ext <;> [simp [c]; (funext j; simp [c])]⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simpa [c] using hx1⟩
          have hsplit := hwt_split c
          have hc0 : c 0 ≠ 0 := by simpa [c] using hx1
          have htail : (fun j : Fin k => c j.succ) = x.2 := by funext j; simp [c]
          split_ifs at hsplit
          rw [hsplit, htail, hx2]; omega
      have hNZ_card : NZ.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
      have hTs_card : Ts.card = Nat.choose k s * (p - 1) ^ s := ih s
      change full.card = Nat.choose (k + 1) (s + 1) * (p - 1) ^ (s + 1)
      rw [← hpart_split, hcard0, hcard1, Finset.card_product, hNZ_card, hTs_card,
        Nat.choose_succ_succ, pow_succ]
      ring

/-- **Unified Exact Binomial Degree-Change Theorem (ALL primes `p`, ALL degree-`2` multipliers)**:
for every prime `p`, every multiplier `m` with `m.coeff 0 ≠ 0` and `m.natDegree = 2`, every
`k ≤ d`, and every `s : ℕ`, the number of exact degree-`d` polynomials over `𝔽_p[X]` whose
`k`-step degree shift satisfies `deg(T^k f) + k = d + 2 * s` equals
`(p - 1) * p^(d - k) * Nat.choose k s * (p - 1)^s`. -/
theorem ffCollatz_deg2_binomial_count {p : ℕ} [Fact p.Prime]
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (hmdeg : m.natDegree = 2)
    (k d s : ℕ) (hkd : k ≤ d) :
    ((ffDegPolyVec p d).filter (fun v =>
        (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s)).card =
      (p - 1) * p ^ (d - k) * Nat.choose k s * (p - 1) ^ s := by
  let wt : (Fin k → ZMod p) → ℕ :=
    fun c => (Finset.univ.filter (fun j : Fin k => c j ≠ 0)).card
  have hodd_eq_wt : ∀ f : Polynomial (ZMod p),
      ffCollatzOddCount m k f = wt (ffCollatzCode m k f) := by
    intro f
    unfold ffCollatzOddCount
    dsimp only [wt, ffCollatzCode]
    refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
      ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq
      exact congrArg Fin.val heq
    · intro j hj
      refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
        (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
  let S_lo : Finset (Fin k → ZMod p) :=
    Finset.univ.filter (fun v_lo => wt (ffCollatzPerm m hm0 k v_lo) = s)
  let S_hi : Finset (Fin (d - k + 1) → ZMod p) := ffDegPolyVec p (d - k)
  have hsplit_poly : ∀ v : Fin (d + 1) → ZMod p,
      let v_lo : Fin k → ZMod p := fun j => v ⟨j.val, by omega⟩
      let v_hi : Fin (d - k + 1) → ZMod p := fun i => v ⟨k + i.val, by omega⟩
      ffPolyOfVec (d + 1) v =
        ffPolyOfVec k v_lo + Polynomial.X ^ k * ffPolyOfVec (d - k + 1) v_hi := by
    intro v
    dsimp only
    ext n
    rw [Polynomial.coeff_add, ffPolyOfVec_coeff, ffPolyOfVec_coeff, Polynomial.coeff_X_pow_mul']
    by_cases hnk : n < k
    · have hnd : n < d + 1 := by omega
      have hnotge : ¬ (k ≤ n) := by omega
      simp only [hnd, hnk, hnotge, ↓reduceDIte, ↓reduceIte, add_zero]
    · have hge : k ≤ n := by omega
      simp only [hnk, hge, ↓reduceDIte, ↓reduceIte, zero_add]
      rw [ffPolyOfVec_coeff]
      by_cases hnd : n < d + 1
      · have hsub : n - k < d - k + 1 := by omega
        simp only [hnd, hsub, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp
        omega
      · have hsub : ¬ (n - k < d - k + 1) := by omega
        simp only [hnd, hsub, ↓reduceDIte]
  have hbij : ((ffDegPolyVec p d).filter (fun v =>
      (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s)).card =
      (S_lo ×ˢ S_hi).card := by
    refine Finset.card_bij
      (fun v _ => (fun j : Fin k => v ⟨j.val, by omega⟩,
                   fun i : Fin (d - k + 1) => v ⟨k + i.val, by omega⟩))
      ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv.1
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      have hodd_s : ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s := by omega
      rw [hodd_eq_wt, hsplit_poly v, ffCollatzCode_add_X_pow_mul] at hodd_s
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd_s⟩, ?_⟩
      dsimp only [S_hi]
      rw [ffDegPolyVec, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have htop := (Finset.mem_filter.mp hv.1).2
      have hidx : (⟨k + (d - k), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rwa [hidx]
    · intro v₁ _ v₂ _ heq
      have hlo := congrArg Prod.fst heq
      have hhi := congrArg Prod.snd heq
      funext j
      by_cases hjk : j.val < k
      · exact congrFun hlo ⟨j.val, hjk⟩
      · have hsub : j.val - k < d - k + 1 := by have := j.isLt; omega
        have hstep : v₁ ⟨k + (j.val - k), by omega⟩ = v₂ ⟨k + (j.val - k), by omega⟩ :=
          congrFun hhi ⟨j.val - k, hsub⟩
        have hidx : (⟨k + (j.val - k), by omega⟩ : Fin (d + 1)) = j := Fin.ext (by dsimp; omega)
        rwa [hidx] at hstep
    · intro x hx
      rw [Finset.mem_product] at hx
      let v : Fin (d + 1) → ZMod p := fun j =>
        if h : j.val < k then x.1 ⟨j.val, h⟩ else x.2 ⟨j.val - k, by have := j.isLt; omega⟩
      have hv_lo : (fun j : Fin k => v ⟨j.val, by omega⟩) = x.1 := by
        funext j; dsimp only [v]; simp [j.isLt]
      have hv_hi : (fun i : Fin (d - k + 1) => v ⟨k + i.val, by omega⟩) = x.2 := by
        funext i
        dsimp only [v]
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg x.2 (Fin.ext (by dsimp; omega))
      have hv_mem : v ∈ ffDegPolyVec p d := by
        rw [ffDegPolyVec, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have htop := (Finset.mem_filter.mp hx.2).2
        have hnot : ¬ (d < k) := by omega
        dsimp only [v]
        simp only [hnot, ↓reduceDIte]
        exact htop
      refine ⟨v, ?_, Prod.ext hv_lo hv_hi⟩
      rw [Finset.mem_filter]
      refine ⟨hv_mem, ?_⟩
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv_mem
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      have hodd_s : ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s := by
        rw [hodd_eq_wt, hsplit_poly v, ffCollatzCode_add_X_pow_mul, hv_lo]
        exact (Finset.mem_filter.mp hx.1).2
      omega
  have hSlo_card : S_lo.card = Nat.choose k s * (p - 1) ^ s := by
    rw [← zmod_hamming_weight_card p k s]
    refine Finset.card_bij (fun v_lo _ => ffCollatzPerm m hm0 k v_lo) ?_ ?_ ?_
    · intro v_lo hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ heq
      exact (ffCollatzPerm m hm0 k).injective heq
    · intro c hc
      refine ⟨(ffCollatzPerm m hm0 k).symm c, ?_, (ffCollatzPerm m hm0 k).apply_symm_apply c⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(ffCollatzPerm m hm0 k).apply_symm_apply c]
      exact (Finset.mem_filter.mp hc).2
  rw [hbij, Finset.card_product, hSlo_card, ffDegPolyVec_card]
  ring

/-- **Critical Zero-Drift Binomial Distribution over `𝔽_2[X]`**: for EVERY degree-`2` multiplier
`m` with `m.coeff 0 ≠ 0` (in particular both `X^2 + X + 1` and `X^2 + 1`), the `k`-step degree
change among exact degree-`d` polynomials (`k ≤ d`) is exact symmetric Binomial
`2^(d - k) * Nat.choose k s`. -/
theorem ffCollatz_F2_critical_binomial_count
    (m : Polynomial (ZMod 2)) (hm0 : m.coeff 0 ≠ 0) (hmdeg : m.natDegree = 2)
    (k d s : ℕ) (hkd : k ≤ d) :
    ((ffDegPolyVec 2 d).filter (fun v =>
        (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s)).card =
      2 ^ (d - k) * Nat.choose k s := by
  have h := ffCollatz_deg2_binomial_count (p := 2) m hm0 hmdeg k d s hkd
  simpa using h

/-- **Exact Zero Mean Drift over `𝔽_2[X]`**: for EVERY degree-`2` multiplier `m` with
`m.coeff 0 ≠ 0` and EVERY `k ≤ d`, the total `k`-step degree shift summed over all `2^d`
exact degree-`d` polynomials over `𝔽_2[X]` is identically `0`! -/
theorem ffCollatz_F2_critical_zero_drift
    (m : Polynomial (ZMod 2)) (hm0 : m.coeff 0 ≠ 0) (hmdeg : m.natDegree = 2)
    (k d : ℕ) (hkd : k ≤ d) :
    ∑ v ∈ ffDegPolyVec 2 d,
      (((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) - (d : ℤ)) = 0 := by
  let fiberMap : (Fin (d + 1) → ZMod 2) → ℕ :=
    fun v => ffCollatzOddCount m k (ffPolyOfVec (d + 1) v)
  have hmaps : ∀ v ∈ ffDegPolyVec 2 d, fiberMap v ∈ Finset.range (k + 1) := by
    intro v _
    rw [Finset.mem_range]
    dsimp only [fiberMap]
    have hle : ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) ≤ k := by
      unfold ffCollatzOddCount
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_sum : ∀ s ∈ Finset.range (k + 1),
      ∑ v ∈ (ffDegPolyVec 2 d).filter (fun v => fiberMap v = s),
        (((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) - (d : ℤ)) =
      ((2 ^ (d - k) * Nat.choose k s : ℕ) : ℤ) * (2 * (s : ℤ) - (k : ℤ)) := by
    intro s _
    have hconst : ∀ v ∈ (ffDegPolyVec 2 d).filter (fun v => fiberMap v = s),
        (((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) - (d : ℤ)) =
          2 * (s : ℤ) - (k : ℤ) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv.1
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      have hs : ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s := hv.2
      rw [hs] at hdeg_id
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt_eq : (ffDegPolyVec 2 d).filter (fun v => fiberMap v = s) =
        (ffDegPolyVec 2 d).filter (fun v =>
          (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hfs⟩
        have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv
        have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
        rw [hv_deg.2] at hdeg_id
        refine ⟨hv, ?_⟩
        change ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s at hfs
        omega
      · rintro ⟨hv, hds⟩
        have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv
        have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
        rw [hv_deg.2] at hdeg_id
        refine ⟨hv, ?_⟩
        change ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s
        omega
    rw [hfilt_eq, ffCollatz_F2_critical_binomial_count m hm0 hmdeg k d s hkd]
  rw [Finset.sum_congr rfl hfiber_sum]
  have hsym : ∑ s ∈ Finset.range (k + 1),
      (Nat.choose k s : ℤ) * (2 * (s : ℤ) - (k : ℤ)) = 0 := by
    let S : ℤ := ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℤ) * (2 * (s : ℤ) - (k : ℤ))
    have href : S = -S := by
      dsimp only [S]
      conv_lhs => rw [← Finset.sum_range_reflect (fun s => (Nat.choose k s : ℤ) * (2 * (s : ℤ) - (k : ℤ))) (k + 1)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : k + 1 - 1 - s = k - s := by omega
      rw [hsub, Nat.choose_symm hsk]
      have hcast : ((k - s : ℕ) : ℤ) = (k : ℤ) - (s : ℤ) := by exact_mod_cast (Int.ofNat_sub hsk)
      rw [hcast]
      ring
    linarith
  have hpull : ∑ s ∈ Finset.range (k + 1),
      ((2 ^ (d - k) * Nat.choose k s : ℕ) : ℤ) * (2 * (s : ℤ) - (k : ℤ)) =
      ((2 ^ (d - k) : ℕ) : ℤ) *
        ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℤ) * (2 * (s : ℤ) - (k : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [hpull, hsym, mul_zero]

/-- Explicit `𝔽_2[X]` critical contrast against `MatthewsWattsMaps.mw_no_coprime_critical`:
both `m = X^2 + X + 1` and `m = X^2 + 1` achieve exact zero mean drift over `𝔽_2[X]`, whereas
no coprime Matthews–Watts map over `ℤ` can be critical (`∏ |m_i| ≠ d^d`). -/
theorem ffCollatz_F2_critical_vs_integer_mw :
    (∀ k d : ℕ, k ≤ d →
      ∑ v ∈ ffDegPolyVec 2 d,
        (((ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1) k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) -
          (d : ℤ)) = 0) ∧
    (∀ k d : ℕ, k ≤ d →
      ∑ v ∈ ffDegPolyVec 2 d,
        (((ffCollatzIter (Polynomial.X ^ 2 + 1) k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) -
          (d : ℤ)) = 0) ∧
    (∀ M : MatthewsWattsMap, M.IsCoprime → ∏ i : Fin M.d, (M.m i).natAbs ≠ M.d ^ M.d) := by
  have hm1_0 : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).coeff 0 ≠ 0 := by simp
  have hm1_deg : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).natDegree = 2 := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
        (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      rw [X_add_one_natDegree, Polynomial.natDegree_X_pow]; omega
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hm2_0 : ((Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2))).coeff 0 ≠ 0 := by simp
  have hm2_deg : ((Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2))).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  exact ⟨fun k d hkd => ffCollatz_F2_critical_zero_drift _ hm1_0 hm1_deg k d hkd,
         fun k d hkd => ffCollatz_F2_critical_zero_drift _ hm2_0 hm2_deg k d hkd,
         fun M hcop => mw_no_coprime_critical M hcop⟩

/-! ### Concrete Minimal-Period Cycles in the Critical `r = 2, p = 2` Regime -/

private lemma ffCollatzStep_X_mul_eq {p : ℕ} [Fact p.Prime]
    (m g : Polynomial (ZMod p)) :
    ffCollatzStep m (Polynomial.X * g) = g := by
  rw [ffCollatzStep_of_coeff_zero_eq m _ (by simp)]
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

private lemma ffCollatzStep_F2_odd_of_mul_sub_one
    (m f r : Polynomial (ZMod 2)) (hm0 : m.coeff 0 = 1) (hf0 : f.coeff 0 = 1)
    (heq : m * f - 1 = Polynomial.X * r) :
    ffCollatzStep m f = r := by
  rw [ffCollatzStep_of_coeff_zero_ne m f (by rw [hf0]; decide), hm0, hf0, mul_one, map_one, heq]
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

private lemma ZMod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  have h1 : (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) := by
    rw [map_ofNat]
  rw [h1, show (2 : ZMod 2) = 0 by decide, map_zero]

/-- Concrete critical cycle for `m = X^2 + X + 1` over `𝔽_2[X]`: `1` has exact minimal period `4`
(`1 → X + 1 → X^2 → X → 1`). -/
theorem ffCollatz_F2_m111_cycle_one :
    let m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    ffCollatzIter m 4 1 = 1 ∧
    ∀ k : ℕ, 0 < k → k < 4 → ffCollatzIter m k 1 ≠ 1 := by
  dsimp only
  set m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hm0 : m.coeff 0 = 1 := by simp [m]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := ZMod2_two_eq_zero
  have s1 : ffCollatzStep m 1 = Polynomial.X + 1 :=
    ffCollatzStep_F2_odd_of_mul_sub_one m 1 (Polynomial.X + 1) hm0 (by simp) (by
      dsimp only [m]; ring)
  have s2 : ffCollatzStep m (Polynomial.X + 1) = Polynomial.X ^ 2 :=
    ffCollatzStep_F2_odd_of_mul_sub_one m (Polynomial.X + 1) (Polynomial.X ^ 2) hm0 (by simp) (by
      dsimp only [m]; linear_combination (Polynomial.X ^ 2 + Polynomial.X) * h2)
  have s3 : ffCollatzStep m (Polynomial.X ^ 2) = Polynomial.X := by
    rw [show (Polynomial.X : Polynomial (ZMod 2)) ^ 2 = Polynomial.X * Polynomial.X by ring,
      ffCollatzStep_X_mul_eq]
  have s4 : ffCollatzStep m Polynomial.X = 1 := by
    rw [show (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X * 1 by ring,
      ffCollatzStep_X_mul_eq]
  refine ⟨by rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_zero, s1, s2, s3, s4], fun k hk0 hk4 heq => ?_⟩
  interval_cases k
  · rw [ffCollatzIter_succ, ffCollatzIter_zero, s1] at heq
    have := congrArg Polynomial.natDegree heq
    rw [X_add_one_natDegree, Polynomial.natDegree_one] at this; omega
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, s1, s2] at heq
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this; omega
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero,
      s1, s2, s3] at heq
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X, Polynomial.natDegree_one] at this; omega

/-- Concrete critical cycle for `m = X^2 + X + 1` over `𝔽_2[X]`: `X^2 + 1` has exact minimal
period `8`. -/
theorem ffCollatz_F2_m111_cycle_X2_add_one :
    let m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    let f₀ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
    ffCollatzIter m 8 f₀ = f₀ ∧
    ∀ k : ℕ, 0 < k → k < 8 → ffCollatzIter m k f₀ ≠ f₀ := by
  dsimp only
  set m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  set f₀ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
  set f₁ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  set f₂ : Polynomial (ZMod 2) := Polynomial.X ^ 4 + 1
  set f₃ : Polynomial (ZMod 2) :=
    Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1
  set f₄ : Polynomial (ZMod 2) := Polynomial.X ^ 6 + Polynomial.X ^ 4
  set f₅ : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 3
  set f₆ : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X ^ 2
  set f₇ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X
  have hm0 : m.coeff 0 = 1 := by simp [m]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := ZMod2_two_eq_zero
  have s1 : ffCollatzStep m f₀ = f₁ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₀ f₁ hm0 (by simp [f₀]) (by
      dsimp only [m, f₀, f₁]; linear_combination Polynomial.X ^ 2 * h2)
  have s2 : ffCollatzStep m f₁ = f₂ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₁ f₂ hm0 (by simp [f₁]) (by
      dsimp only [m, f₁, f₂]
      linear_combination (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2)
  have s3 : ffCollatzStep m f₂ = f₃ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₂ f₃ hm0 (by simp [f₂]) (by
      dsimp only [m, f₂, f₃]; ring)
  have s4 : ffCollatzStep m f₃ = f₄ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₃ f₄ hm0 (by simp [f₃]) (by
      dsimp only [m, f₃, f₄]
      linear_combination
        (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
         Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) * h2)
  have s5 : ffCollatzStep m f₄ = f₅ := by
    rw [show f₄ = Polynomial.X * f₅ by dsimp only [f₄, f₅]; ring, ffCollatzStep_X_mul_eq]
  have s6 : ffCollatzStep m f₅ = f₆ := by
    rw [show f₅ = Polynomial.X * f₆ by dsimp only [f₅, f₆]; ring, ffCollatzStep_X_mul_eq]
  have s7 : ffCollatzStep m f₆ = f₇ := by
    rw [show f₆ = Polynomial.X * f₇ by dsimp only [f₆, f₇]; ring, ffCollatzStep_X_mul_eq]
  have s8 : ffCollatzStep m f₇ = f₀ := by
    rw [show f₇ = Polynomial.X * f₀ by dsimp only [f₇, f₀]; ring, ffCollatzStep_X_mul_eq]
  have hper : ffCollatzIter m 8 f₀ = f₀ := by
    rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_zero, s1, s2, s3, s4, s5, s6, s7, s8]
  refine ⟨hper, fun k hk0 hk8 heq => ?_⟩
  interval_cases k
  · rw [ffCollatzIter_succ, ffCollatzIter_zero, s1] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 3) heq
    simp [f₀, f₁, Polynomial.coeff_one] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, s1, s2] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 4) heq
    simp [f₀, f₂, Polynomial.coeff_one] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero,
      s1, s2, s3] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 5) heq
    simp [f₀, f₃, Polynomial.coeff_one, Polynomial.coeff_X] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_zero, s1, s2, s3, s4] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 6) heq
    simp [f₀, f₄, Polynomial.coeff_one] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_succ, ffCollatzIter_zero, s1, s2, s3, s4, s5] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 5) heq
    simp [f₀, f₅, Polynomial.coeff_one] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, s1, s2, s3, s4, s5, s6] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 4) heq
    simp [f₀, f₆, Polynomial.coeff_one] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero,
      s1, s2, s3, s4, s5, s6, s7] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 3) heq
    simp [f₀, f₇, Polynomial.coeff_one, Polynomial.coeff_X] at this

/-- Concrete critical cycle for `m = X^2 + 1` over `𝔽_2[X]`: `1` has exact minimal period `2`
(`1 → X → 1`). -/
theorem ffCollatz_F2_m101_cycle_one :
    let m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
    ffCollatzIter m 2 1 = 1 ∧
    ∀ k : ℕ, 0 < k → k < 2 → ffCollatzIter m k 1 ≠ 1 := by
  dsimp only
  set m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
  have hm0 : m.coeff 0 = 1 := by simp [m]
  have s1 : ffCollatzStep m 1 = Polynomial.X :=
    ffCollatzStep_F2_odd_of_mul_sub_one m 1 Polynomial.X hm0 (by simp) (by dsimp only [m]; ring)
  have s2 : ffCollatzStep m Polynomial.X = 1 := by
    rw [show (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X * 1 by ring,
      ffCollatzStep_X_mul_eq]
  refine ⟨by rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, s1, s2],
    fun k hk0 hk2 heq => ?_⟩
  interval_cases k
  rw [ffCollatzIter_succ, ffCollatzIter_zero, s1] at heq
  have := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_X, Polynomial.natDegree_one] at this; omega

/-- Concrete critical cycle for `m = X^2 + 1` over `𝔽_2[X]`: `X^2 + X + 1` has exact minimal
period `4`. -/
theorem ffCollatz_F2_m101_cycle_X2_add_X_add_one :
    let m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
    let f₀ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    ffCollatzIter m 4 f₀ = f₀ ∧
    ∀ k : ℕ, 0 < k → k < 4 → ffCollatzIter m k f₀ ≠ f₀ := by
  dsimp only
  set m : Polynomial (ZMod 2) := Polynomial.X ^ 2 + 1
  set f₀ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  set f₁ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  set f₂ : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2
  set f₃ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X
  have hm0 : m.coeff 0 = 1 := by simp [m]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := ZMod2_two_eq_zero
  have s1 : ffCollatzStep m f₀ = f₁ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₀ f₁ hm0 (by simp [f₀]) (by
      dsimp only [m, f₀, f₁]; linear_combination Polynomial.X ^ 2 * h2)
  have s2 : ffCollatzStep m f₁ = f₂ :=
    ffCollatzStep_F2_odd_of_mul_sub_one m f₁ f₂ hm0 (by simp [f₁]) (by
      dsimp only [m, f₁, f₂]; linear_combination Polynomial.X ^ 2 * h2)
  have s3 : ffCollatzStep m f₂ = f₃ := by
    rw [show f₂ = Polynomial.X * f₃ by dsimp only [f₂, f₃]; ring, ffCollatzStep_X_mul_eq]
  have s4 : ffCollatzStep m f₃ = f₀ := by
    rw [show f₃ = Polynomial.X * f₀ by dsimp only [f₃, f₀]; ring, ffCollatzStep_X_mul_eq]
  refine ⟨by rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ,
      ffCollatzIter_zero, s1, s2, s3, s4], fun k hk0 hk4 heq => ?_⟩
  interval_cases k
  · rw [ffCollatzIter_succ, ffCollatzIter_zero, s1] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 3) heq
    simp [f₀, f₁, Polynomial.coeff_one, Polynomial.coeff_X] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero, s1, s2] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 4) heq
    simp [f₀, f₂, Polynomial.coeff_one, Polynomial.coeff_X] at this
  · rw [ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_succ, ffCollatzIter_zero,
      s1, s2, s3] at heq
    have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 3) heq
    simp [f₀, f₃, Polynomial.coeff_one, Polynomial.coeff_X] at this

end CriticalZeroDriftAndBinomialLaw

/-!
## §4. Expansive `r = 2, p ≥ 3` (`𝔽_p[X]`, Drift `(p - 2)/p > 0`) & Power-Saving Degree Escape
-/

section ExpansiveBinomialEscape

/-- Exact Binomial degree-change count for EVERY odd prime `p ≥ 3` and EVERY degree-`2`
multiplier `m` with `m.coeff 0 ≠ 0`. -/
theorem ffCollatz_expansive_binomial_count {p : ℕ} [Fact p.Prime] (_hp3 : 3 ≤ p)
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (hmdeg : m.natDegree = 2)
    (k d s : ℕ) (hkd : k ≤ d) :
    ((ffDegPolyVec p d).filter (fun v =>
        (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s)).card =
      (p - 1) * p ^ (d - k) * Nat.choose k s * (p - 1) ^ s :=
  ffCollatz_deg2_binomial_count m hm0 hmdeg k d s hkd

/-- **Unconditional Power-Saving Expansive Degree Escape (`polyCollatz_expansive_escape_power_saving`)**:
for EVERY odd prime `p ≥ 3`, EVERY degree-`2` multiplier `m` with `m.coeff 0 ≠ 0`, and EVERY
sub-drift threshold `0 < c < (p - 2 : ℝ) / p`, there exists `δ > 0` such that for ALL `k` and
ALL `d ≥ k`, the fraction of exact degree-`d` polynomials over `𝔽_p[X]` with
`deg(T^k f) ≤ d + c * k` is at most `(p : ℝ) ^ (-δ * k)`! -/
theorem polyCollatz_expansive_escape_power_saving {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (hmdeg : m.natDegree = 2)
    (c : ℝ) (hc0 : 0 < c) (hc : c < ((p : ℝ) - 2) / (p : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k d : ℕ, k ≤ d →
      (((ffDegPolyVec p d).filter (fun v =>
          ((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℝ) ≤
            (d : ℝ) + c * (k : ℝ))).card : ℝ) /
        ((ffDegPolyVec p d).card : ℝ) ≤
        (p : ℝ) ^ (-δ * (k : ℝ)) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by linarith
  let q_prob : ℝ := ((p : ℝ) - 1) / (p : ℝ)
  let θ : ℝ := (1 + c) / 2
  have hθ_gt_half : 1 / 2 < θ := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt_q : θ < q_prob := by
    dsimp only [θ, q_prob]
    have h1 : ((p : ℝ) - 2) / (p : ℝ) = 2 * (((p : ℝ) - 1) / (p : ℝ)) - 1 := by
      field_simp; ring
    linarith
  have hq_lt1 : q_prob < 1 := by
    dsimp only [q_prob]
    rw [div_lt_one hp_pos]
    linarith
  have hθ_lt1 : θ < 1 := lt_trans hθ_lt_q hq_lt1
  have h1θ_pos : 0 < 1 - θ := by linarith
  -- Exact KL-optimal Chernoff tilting parameter `t ∈ (0, 1)`
  let t : ℝ := θ / ((1 - θ) * ((p : ℝ) - 1))
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by positivity)]
    have hmul := (lt_div_iff₀ hp_pos).mp hθ_lt_q
    nlinarith
  -- MGF factor `M = (1 / p + q_prob * t) / t ^ θ = (1 / (p * (1 - θ))) / t ^ θ < 1`
  let M : ℝ := (1 / (p : ℝ) + q_prob * t) / t ^ θ
  have hmgf_simp : 1 / (p : ℝ) + q_prob * t = 1 / ((p : ℝ) * (1 - θ)) := by
    dsimp only [q_prob, t]
    field_simp
    ring
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [hmgf_simp]
    positivity
  have hlogM_neg : Real.log M < 0 := by
    have hM_eq : M = (1 / ((p : ℝ) * (1 - θ))) / t ^ θ := by
      dsimp only [M]; rw [hmgf_simp]
    rw [hM_eq, Real.log_div (by positivity) (by positivity), Real.log_rpow ht_pos]
    let x₁ : ℝ := (1 / (p : ℝ)) / (1 - θ)
    let x₂ : ℝ := (((p : ℝ) - 1) / (p : ℝ)) / θ
    have hx1_pos : 0 < x₁ := by positivity
    have hx2_pos : 0 < x₂ := by positivity
    have hx1_ne : x₁ ≠ 1 := by
      intro h1
      dsimp only [x₁] at h1
      have : 1 - θ = 1 / (p : ℝ) := by
        have := (div_eq_one_iff_eq (ne_of_gt h1θ_pos)).mp h1
        exact this.symm
      have : θ = q_prob := by dsimp only [q_prob]; field_simp at this ⊢; linarith
      linarith
    have hx2_ne : x₂ ≠ 1 := by
      intro h1
      dsimp only [x₂] at h1
      have : θ = q_prob := ((div_eq_one_iff_eq (ne_of_gt hθ_pos)).mp h1).symm
      linarith
    have hkl_id : Real.log (1 / ((p : ℝ) * (1 - θ))) - θ * Real.log t =
        (1 - θ) * Real.log x₁ + θ * Real.log x₂ := by
      have h1 : Real.log x₁ = Real.log (1 / ((p : ℝ) * (1 - θ))) := by
        congr 1; dsimp only [x₁]; field_simp
      have h2 : Real.log t = Real.log x₁ - Real.log x₂ := by
        rw [← Real.log_div (ne_of_gt hx1_pos) (ne_of_gt hx2_pos)]
        congr 1
        dsimp only [t, x₁, x₂]
        field_simp
      rw [← h1, h2]
      ring
    rw [hkl_id]
    have hlt1 : Real.log x₁ < x₁ - 1 := Real.log_lt_sub_one_of_pos hx1_pos hx1_ne
    have hlt2 : Real.log x₂ < x₂ - 1 := Real.log_lt_sub_one_of_pos hx2_pos hx2_ne
    have hsum_zero : (1 - θ) * (x₁ - 1) + θ * (x₂ - 1) = 0 := by
      dsimp only [x₁, x₂]
      field_simp
      ring
    have h1 := mul_lt_mul_of_pos_left hlt1 h1θ_pos
    have h2 := mul_lt_mul_of_pos_left hlt2 hθ_pos
    linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  let δ : ℝ := -Real.log M / Real.log (p : ℝ)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hlogM_neg) hlogp_pos
  refine ⟨δ, hδ_pos, fun k d hkd => ?_⟩
  -- Rewrite `(p : ℝ) ^ (-δ * k) = M ^ k`
  have hRHS_eq : (p : ℝ) ^ (-δ * (k : ℝ)) = M ^ k := by
    rw [Real.rpow_def_of_pos hp_pos]
    have hexp : Real.log (p : ℝ) * (-δ * (k : ℝ)) = (k : ℝ) * Real.log M := by
      dsimp only [δ]
      field_simp
    rw [hexp, Real.exp_nat_mul, Real.exp_log hM_pos]
  rw [hRHS_eq]
  -- Partition the bad set by `s = ffCollatzOddCount m k`
  let Bad := (ffDegPolyVec p d).filter (fun v =>
    ((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℝ) ≤ (d : ℝ) + c * (k : ℝ))
  let Sbad : Finset ℕ := (Finset.range (k + 1)).filter (fun s : ℕ => (s : ℝ) ≤ θ * (k : ℝ))
  have hcard_bad : Bad.card =
      ∑ s ∈ Sbad, ((ffDegPolyVec p d).filter (fun v =>
        (ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree + k = d + 2 * s)).card := by
    let fiberMap : (Fin (d + 1) → ZMod p) → ℕ :=
      fun v => ffCollatzOddCount m k (ffPolyOfVec (d + 1) v)
    have hmaps : ∀ v ∈ Bad, fiberMap v ∈ Sbad := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv.1
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      have hle_k : fiberMap v ≤ k := by
        dsimp only [fiberMap]; unfold ffCollatzOddCount
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hcast : ((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℝ) + (k : ℝ) =
          (d : ℝ) + 2 * (fiberMap v : ℝ) := by
        exact_mod_cast hdeg_id
      dsimp only [θ]
      linarith [hv.2]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.card_eq_sum_ones]
    congr 1
    ext v
    simp only [Bad, Finset.mem_filter]
    have hs_le : (s : ℝ) ≤ θ * (k : ℝ) := (Finset.mem_filter.mp hs).2
    constructor
    · rintro ⟨⟨hv, _⟩, hfs⟩
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      change ffCollatzOddCount m k (ffPolyOfVec (d + 1) v) = s at hfs
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, hds⟩
      have hv_deg := ffPolyOfVec_ne_zero_and_natDegree v hv
      have hdeg_id := ffCollatzIter_deg2_natDegree m hmdeg k (ffPolyOfVec (d + 1) v) hv_deg.1
      rw [hv_deg.2] at hdeg_id
      have hfs : fiberMap v = s := by
        dsimp only [fiberMap]; omega
      have hcast : ((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℝ) + (k : ℝ) =
          (d : ℝ) + 2 * (s : ℝ) := by exact_mod_cast hds
      refine ⟨⟨hv, ?_⟩, hfs⟩
      dsimp only [θ] at hs_le
      linarith
  -- Express `Bad.card / (ffDegPolyVec p d).card` as the exact Binomial tail sum
  have hfrac_eq : (Bad.card : ℝ) / ((ffDegPolyVec p d).card : ℝ) =
      ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s) := by
    rw [hcard_bad, ffDegPolyVec_card, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← div_eq_mul_inv]
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
    rw [ffCollatz_deg2_binomial_count m hm0 hmdeg k d s hkd]
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    have hpow_d : (p : ℝ) ^ d = (p : ℝ) ^ (d - k) * (p : ℝ) ^ s * (p : ℝ) ^ (k - s) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    push_cast
    rw [hp_cast, hpow_d]
    dsimp only [q_prob]
    rw [div_pow, div_pow, one_pow]
    field_simp
  rw [hfrac_eq]
  -- Elementary Chernoff-Markov bound via `0 < t < 1` and `add_pow`
  have hterm_le : ∀ s ∈ Sbad,
      (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s) ≤
      (t ^ (-(θ * (k : ℝ)))) *
        ((Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s)) := by
    intro s hs
    have hs_le : (s : ℝ) ≤ θ * (k : ℝ) := (Finset.mem_filter.mp hs).2
    have h1_le : 1 ≤ t ^ (-(θ * (k : ℝ))) * t ^ s := by
      rw [← Real.rpow_natCast t s, ← Real.rpow_add ht_pos]
      have hexp : -(θ * (k : ℝ)) + (s : ℝ) ≤ 0 := by linarith
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos (le_of_lt ht_lt1) hexp
    have hnonneg : 0 ≤ (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s) := by
      dsimp only [q_prob]; positivity
    calc (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s)
        = 1 * ((Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s)) := (one_mul _).symm
      _ ≤ (t ^ (-(θ * (k : ℝ))) * t ^ s) *
            ((Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s)) :=
          mul_le_mul_of_nonneg_right h1_le hnonneg
      _ = t ^ (-(θ * (k : ℝ))) *
            ((Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s)) := by
          rw [mul_pow]; ring
  have hsum_le1 :
      ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s) ≤
      t ^ (-(θ * (k : ℝ))) *
        ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hsum_le2 :
      ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) ≤
      ∑ s ∈ Finset.range (k + 1),
        (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => ?_
    dsimp only [q_prob]; positivity
  have hbinom :
      ∑ s ∈ Finset.range (k + 1),
        (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) =
      (1 / (p : ℝ) + q_prob * t) ^ k := by
    rw [add_comm (1 / (p : ℝ)) (q_prob * t), add_pow]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hMk_eq : t ^ (-(θ * (k : ℝ))) * (1 / (p : ℝ) + q_prob * t) ^ k = M ^ k := by
    dsimp only [M]
    rw [div_pow, Real.rpow_neg (le_of_lt ht_pos), ← Real.rpow_natCast (t ^ θ) k,
      ← Real.rpow_mul (le_of_lt ht_pos)]
    ring
  calc ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * q_prob ^ s * (1 / (p : ℝ)) ^ (k - s)
      ≤ t ^ (-(θ * (k : ℝ))) *
          ∑ s ∈ Sbad, (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) := hsum_le1
    _ ≤ t ^ (-(θ * (k : ℝ))) *
          ∑ s ∈ Finset.range (k + 1),
            (Nat.choose k s : ℝ) * (q_prob * t) ^ s * (1 / (p : ℝ)) ^ (k - s) :=
        mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
    _ = t ^ (-(θ * (k : ℝ))) * (1 / (p : ℝ) + q_prob * t) ^ k := by rw [hbinom]
    _ = M ^ k := hMk_eq

/-- **Capstone Synthesis (`finite_field_collatz_trichotomy_master`)**:
unifies all four pillars of the complete `𝔽_p[X]` finite-field polynomial Collatz trichotomy:
1. Universal `X`-adic trajectory bijection `ffCollatzPerm_bijective` for all primes `p` and
   multipliers `m` with `m.coeff 0 ≠ 0`.
2. Subcritical `r = 1` (`m = X + 1`): Unified Lucas-Theorem Cycle Gap Law
   (`polyCollatz_lucas_cycle_gap`) and exact `p = 2` vs `p ≥ 3` cycle dichotomy
   (`ffCollatz_F2_global_convergence` & `ffCollatz_X_add_one_cycle_dichotomy`).
3. Critical `r = 2, p = 2`: exact symmetric Binomial law and zero mean drift for both
   `X^2 + X + 1` and `X^2 + 1`, directly contrasting `mw_no_coprime_critical` over `ℤ`.
4. Expansive `r = 2, p ≥ 3`: exact Binomial degree-change law and unconditional power-saving
   degree escape (`polyCollatz_expansive_escape_power_saving`). -/
theorem finite_field_collatz_trichotomy_master :
    (∀ (p : ℕ) [Fact p.Prime] (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ),
      Function.Bijective (ffCollatzPerm m hm0 k)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (e : ℕ) (f : Polynomial (ZMod p)),
      p ^ e ≤ f.natDegree → f.natDegree < 2 * p ^ e → ∀ L ≥ 1,
        ffCollatzIter (Polynomial.X + 1) L f ≠ f) ∧
    (∀ f : Polynomial (ZMod 2), f ≠ 0 → ∃ k : ℕ, ffCollatzIter (Polynomial.X + 1) k f = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (∃ f : Polynomial (ZMod p), 1 ≤ f.natDegree ∧
        ∃ L ≥ 1, ffCollatzIter (Polynomial.X + 1) L f = f) ↔ p ≠ 2) ∧
    (∀ k d : ℕ, k ≤ d →
      ∑ v ∈ ffDegPolyVec 2 d,
        (((ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1) k (ffPolyOfVec (d + 1) v)).natDegree : ℤ) -
          (d : ℤ)) = 0) ∧
    (∀ M : MatthewsWattsMap, M.IsCoprime → ∏ i : Fin M.d, (M.m i).natAbs ≠ M.d ^ M.d) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m : Polynomial (ZMod p)),
      m.coeff 0 ≠ 0 → m.natDegree = 2 → ∀ c : ℝ, 0 < c → c < ((p : ℝ) - 2) / (p : ℝ) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ k d : ℕ, k ≤ d →
          (((ffDegPolyVec p d).filter (fun v =>
              ((ffCollatzIter m k (ffPolyOfVec (d + 1) v)).natDegree : ℝ) ≤
                (d : ℝ) + c * (k : ℝ))).card : ℝ) /
            ((ffDegPolyVec p d).card : ℝ) ≤
            (p : ℝ) ^ (-δ * (k : ℝ))) :=
  ⟨fun _ _ m hm0 k => ffCollatzPerm_bijective m hm0 k,
   fun _ _ e f hlo hhi L hL => polyCollatz_lucas_cycle_gap e f hlo hhi L hL,
   ffCollatz_F2_global_convergence,
   fun _ _ => ffCollatz_X_add_one_cycle_dichotomy,
   ffCollatz_F2_critical_vs_integer_mw.1,
   ffCollatz_F2_critical_vs_integer_mw.2.2,
   fun _ _ hp3 m hm0 hmdeg c hc0 hc =>
     polyCollatz_expansive_escape_power_saving hp3 m hm0 hmdeg c hc0 hc⟩

end ExpansiveBinomialEscape


